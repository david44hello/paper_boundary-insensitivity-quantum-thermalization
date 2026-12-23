-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Core.PairEstimates
import QuantumThermalization.Proofs.SpinAlgebraProps
import QuantumThermalization.Proofs.MatrixTraceProps
import QuantumThermalization.Proofs.SitewiseWiring
import QuantumThermalization.Proofs.SemigroupDuhamel
import QuantumThermalization.Proofs.Theorem72
import QuantumThermalization.Proofs.EntropyPath.NormFacts
import QuantumThermalization.Proofs.EntropyPath.PairForm

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The splitting of the second transport into pairs, with the strength of the jumps

The matrices (C.4) of Chen, Ding and Lu (arXiv:2610.31571v2) at one site are put into one family
with the index `Fin (2 * 4 ^ q)`. The splitting is the pair form of the generator, and the
strength of the family is bounded by their Lemma C.5.
-/

public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

variable {d q : ℕ} {Λ : Finset (Site d)}

/-- The jump matrices of all sites in one family: the index `j` stands for the part `r` (real or
imaginary) and the Pauli matrix `u`; the matrix is zero for `u = 0` and for sites outside `Λ`. -/
private noncomputable def jumpFamily (D : Op d q Λ) (y : Site d) (j : Fin (2 * 4 ^ q)) :
    ℝ → Op d q Λ :=
  if hy : y ∈ Λ then
    if (finProdFinEquiv.symm j).2 = 0 then fun _ => 0
    else ckgPairJump D (onSitePauli hy (finProdFinEquiv.symm j).2) (finProdFinEquiv.symm j).1
  else fun _ => 0

private lemma jumpFamily_cases (D : Op d q Λ) {y : Site d} (hy : y ∈ Λ) (j : Fin (2 * 4 ^ q)) :
    jumpFamily D y j = (fun _ => 0) ∨
      ∃ (u : Fin (4 ^ q)) (r : Fin 2), jumpFamily D y j = ckgPairJump D (onSitePauli hy u) r := by
  unfold jumpFamily
  rw [dite_eq_left hy]
  split_ifs with h
  · exact Or.inl rfl
  · exact Or.inr ⟨_, _, rfl⟩

/-- A sum over the family at one site is the sum over the nonzero Pauli matrices and both parts. -/
private lemma sum_jumpFamily {M : Type*} [AddCommMonoid M] (D : Op d q Λ) {y : Site d}
    (hy : y ∈ Λ) (G : (ℝ → Op d q Λ) → M) (hG : G (fun _ => 0) = 0) :
    ∑ j : Fin (2 * 4 ^ q), G (jumpFamily D y j) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0), ∑ r : Fin 2,
        G (ckgPairJump D (onSitePauli hy u) r) := by
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type_right, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : u = 0
  · simp [jumpFamily, hy, hu, hG]
  · simp [jumpFamily, hy, hu]

private lemma jumpFamily_props {D : Op d q Λ} (hD : D.IsHermitian) {y : Site d} (hy : y ∈ Λ)
    (j : Fin (2 * 4 ^ q)) :
    Continuous (jumpFamily D y j) ∧ (∀ ω, (jumpFamily D y j ω).IsHermitian) ∧
      MeasureTheory.Integrable (fun ω : ℝ => (opNorm (jumpFamily D y j ω)) ^ 2) := by
  rcases jumpFamily_cases D hy j with h | ⟨u, r, h⟩
  · rw [h]
    refine ⟨continuous_const, fun _ => Matrix.isHermitian_zero, ?_⟩
    simp [opNorm]
  · rw [h]
    have hp := ckgPairJump_props hD (onSitePauli_isHermitian hy u) r
    exact ⟨hp.2.1, hp.1, hp.2.2.2⟩

private lemma quasilocalNorm_weightedCommOp_zero (p : ℝ) {y : Site d} (hy : y ∈ Λ)
    (σ : Op d q Λ) : quasilocalNorm p y (weightedCommOp σ 0) = 0 := by
  obtain ⟨M, _, hM⟩ := (continuous_quasilocalNorm_weightedCommOp p hy σ).2
  refine le_antisymm ?_ (quasilocalNorm_nonneg _ _ _)
  simpa [opNorm] using hM 0

/-- Square integrability passes from the operator norm to the quasi-local norm. -/
private lemma integrable_sq_quasilocalNorm (p : ℝ) {y : Site d} (hy : y ∈ Λ) (σ : Op d q Λ)
    {L : ℝ → Op d q Λ} (hL : Continuous L)
    (hi : MeasureTheory.Integrable (fun ω : ℝ => (opNorm (L ω)) ^ 2)) :
    MeasureTheory.Integrable
      (fun ω : ℝ => (quasilocalNorm p y (weightedCommOp σ (L ω))) ^ 2) := by
  obtain ⟨hcont, M, hM0, hM⟩ := continuous_quasilocalNorm_weightedCommOp p hy σ
  refine MeasureTheory.Integrable.mono' (hi.const_mul (M ^ 2))
    ((hcont.comp hL).pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
  exact pow_le_pow_left₀ (quasilocalNorm_nonneg _ _ _) (hM (L ω)) 2

theorem cdl_lem_c2_c5_decomp_proved {d q r₀ : ℕ} {J : ℝ} (h5 : CDLJumpBound d q r₀ J) :
    ∀ (p : ℝ), 0 < p →
    ∃ (K_ckg : ℕ) (C_c5 : ℝ), 0 < C_c5 ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)) (z : Site d), z ∈ Λ →
        ∀ (s₀ : ℝ), s₀ ∈ Set.Icc (0 : ℝ) 1 →
          let D₀ := partialInsertionHam I Λ z s₀
          let σ₀ := gibbsState D₀
          ∃ L : Site d → Fin K_ckg → ℝ → Op d q Λ,
            (∀ y ∈ Λ, ∀ j, Continuous (fun ω : ℝ => L y j ω)) ∧
            (∀ y ∈ Λ, ∀ j ω, (L y j ω).IsHermitian) ∧
            (∀ y ∈ Λ, ∀ j, MeasureTheory.Integrable (fun ω : ℝ => (opNorm (L y j ω)) ^ 2)) ∧
            (∀ y ∈ Λ, ∀ j, MeasureTheory.Integrable
              (fun ω : ℝ => (quasilocalNorm p y (weightedCommOp σ₀ (L y j ω))) ^ 2)) ∧
            (∀ y ∈ Λ, ∑ j : Fin K_ckg, ∫ ω : ℝ,
              (quasilocalNorm p y (weightedCommOp σ₀ (L y j ω))) ^ 2 ≤ C_c5) ∧
            (∀ (W f : Op d q Λ), Wᴴ = -W → f.IsHermitian →
              ∃ W' : Op d q Λ, W'ᴴ = -W' ∧
                ∀ Z : Op d q Λ,
                  secondTransportGen D₀ W f Z = commOp W' Z +
                    ∑ y ∈ Λ, ∑ j : Fin K_ckg, ∫ ω : ℝ,
                      let C_op := L y j ω * f - f * L y j ω
                      (L y j ω * Z * C_op - C_op * Z * L y j ω)) := by
  intro p hp
  obtain ⟨C, hC, hbound⟩ := h5 p hp
  refine ⟨2 * 4 ^ q, C, hC, ?_⟩
  intro I Λ z hz s₀ hs₀ D₀ σ₀
  have hD : D₀.IsHermitian := partialInsertionHam_isHermitian I Λ z s₀
  refine ⟨jumpFamily D₀, fun y hy j => (jumpFamily_props hD hy j).1,
    fun y hy j => (jumpFamily_props hD hy j).2.1, fun y hy j => (jumpFamily_props hD hy j).2.2,
    fun y hy j => integrable_sq_quasilocalNorm p hy σ₀ (jumpFamily_props hD hy j).1
      (jumpFamily_props hD hy j).2.2, ?_, ?_⟩
  · intro y hy
    have h := hbound (scaleIncidentInteraction I z s₀ hs₀) Λ y hy
    rw [inducedHam_scaleIncidentInteraction] at h
    rw [sum_jumpFamily D₀ hy
      (fun L => ∫ ω : ℝ, (quasilocalNorm p y (weightedCommOp σ₀ (L ω))) ^ 2)
      (by simp [quasilocalNorm_weightedCommOp_zero p hy σ₀])]
    exact h
  · intro W f hW hf
    obtain ⟨W', hW', hform⟩ := secondTransportGen_pair_form hD hW hf
    refine ⟨W', hW', fun Z => ?_⟩
    rw [hform Z, ← Finset.sum_attach Λ]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    exact (sum_jumpFamily D₀ x.2 (fun L => ∫ ω : ℝ,
      (L ω * Z * (L ω * f - f * L ω) - (L ω * f - f * L ω) * Z * L ω)) (by simp)).symm

end QuantumThermalization
