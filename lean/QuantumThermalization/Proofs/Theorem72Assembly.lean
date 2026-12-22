-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Core.FactPackages
public import QuantumThermalization.Proofs.Theorem72
public import QuantumThermalization.Proofs.PauliTwirl
import QuantumThermalization.Proofs.LatticeCore
import QuantumThermalization.Proofs.SpinAlgebraProps
import QuantumThermalization.Proofs.GibbsBounds
import QuantumThermalization.Proofs.MatrixTraceProps
import QuantumThermalization.Proofs.SitewiseWiring
import QuantumThermalization.Proofs.SuperOpNorms
import QuantumThermalization.Proofs.SuperTwirl
import QuantumThermalization.Proofs.ExteriorCut
import QuantumThermalization.Proofs.CKGIntegralRep
import QuantumThermalization.Proofs.SemigroupDuhamel
import QuantumThermalization.Proofs.Lemma12
import QuantumThermalization.Proofs.Lemma31
import QuantumThermalization.Proofs.Theorem33

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 7.2, Section 6 of the proof: tools for the second-transport generator

Continues `Proofs/Theorem72.lean` (Sections 1–5). The generator itself is constructed in
`Proofs/Theorem72Sec6End.lean` (`second_transport_local_generator_exists`), and the proof of Theorem 7.2 ends in
`Proofs/Theorem72Final.lean`. This file contains:
- `restrictInteraction` and its Hamiltonians;
- continuity of `adFunc`, `ckgLHeis`, `ckgParent` and `evolveHeis` along continuous Hermitian paths;
- the Poisson equation (`ckgLHeis_poisson_integral`) and a uniform bound for its solution
  (`opNorm_poisson_le_of_exp_tails`);
- Lieb–Robinson localization of `adFunc D sechFn`, `adFunc D gEffFn` and `adFunc D wFn` by `seqTwirl`;
- Hilbert–Schmidt bounds, ball cuts and support of `ckgParentSite`;
- `secondTransportGen_embedOp_eq_liftSuperOp`, and the stretched-exponential localization of `f` (`f_ball_approx_from_P`).
-/

@[expose] public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### Section 6: Subregion Restriction, Continuity, Poisson Equation, and Second-Transport Localization -/

section SecondTransportLocalGen

/-- Restriction of an interaction `I` to terms supported inside a subregion `A`. -/
noncomputable def restrictInteraction {d q r₀ : ℕ} {J : ℝ}
    (I : Interaction d q r₀ J) (A : Finset (Site d)) : Interaction d q r₀ J where
  hq := I.hq
  hJ := I.hJ
  term Z := if Z ⊆ A then I.term Z else 0
  term_herm Z := by
    split_ifs
    · exact I.term_herm Z
    · exact Matrix.isHermitian_zero
  term_empty := by simp [I.term_empty]
  term_range Z hZ := by
    split_ifs
    · exact I.term_range Z hZ
    · rfl
  strength_bound Λ x := by
    refine le_trans (Finset.sum_le_sum fun Z _ => ?_) (I.strength_bound Λ x)
    split_ifs
    · exact le_rfl
    · change ‖(0 : Op d q Z)‖ ≤ opNorm (I.term Z)
      rw [norm_zero]; exact opNorm_nonneg _

lemma inducedHam_restrictInteraction {d q r₀ : ℕ} {J : ℝ}
    (I : Interaction d q r₀ J) {A Λ : Finset (Site d)} (hA : A ⊆ Λ) :
    inducedHam (restrictInteraction I A) Λ = embedOp hA (inducedHam I A) := by
  unfold inducedHam restrictInteraction
  dsimp only
  let embL : Op d q A →ₗ[ℂ] Op d q Λ :=
    { toFun := embedOp hA, map_add' := embedOp_add hA, map_smul' := embedOp_smul hA }
  change ∑ Z ∈ Λ.powerset.attach, embedOp (Finset.mem_powerset.mp Z.2)
      (if Z.1 ⊆ A then I.term Z.1 else 0) =
    embL (∑ Z ∈ A.powerset.attach, embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1))
  rw [map_sum]
  let f : Finset (Site d) → Op d q Λ := fun Z =>
    if hZA : Z ⊆ A then embedOp (hZA.trans hA) (I.term Z) else 0
  have hL : ∑ Z ∈ Λ.powerset.attach, embedOp (Finset.mem_powerset.mp Z.2)
      (if Z.1 ⊆ A then I.term Z.1 else 0) = ∑ Z ∈ Λ.powerset, f Z := by
    rw [← Finset.sum_attach (s := Λ.powerset) (f := f)]
    apply Finset.sum_congr rfl; intro Z _
    dsimp only [f]
    by_cases hZA : Z.1 ⊆ A
    · simp only [hZA, ↓reduceIte, ↓reduceDIte]
    · simp only [hZA, ↓reduceIte, ↓reduceDIte, embedOp_zero]
  have hR : ∑ Z ∈ A.powerset.attach, embL (embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1)) =
      ∑ Z ∈ A.powerset, f Z := by
    rw [← Finset.sum_attach (s := A.powerset) (f := f)]
    apply Finset.sum_congr rfl; intro Z _
    have hZA : Z.1 ⊆ A := Finset.mem_powerset.mp Z.2
    simp only [f, hZA, ↓reduceDIte, embL, LinearMap.coe_mk, AddHom.coe_mk]
    exact (embedOp_trans hZA hA (I.term Z.1)).symm
  rw [hL, hR]
  symm
  apply Finset.sum_subset (Finset.powerset_mono.mpr hA)
  intro Z _ hZnot
  have hnot : ¬ Z ⊆ A := fun h => hZnot (Finset.mem_powerset.mpr h)
  simp [f, hnot]

lemma incidentTerms_restrictInteraction {d q r₀ : ℕ} {J : ℝ}
    (I : Interaction d q r₀ J) {A Λ : Finset (Site d)} (hA : A ⊆ Λ) {z : Site d} :
    incidentTerms (restrictInteraction I A) Λ z = embedOp hA (incidentTerms I A z) := by
  unfold incidentTerms restrictInteraction
  dsimp only
  let embL : Op d q A →ₗ[ℂ] Op d q Λ :=
    { toFun := embedOp hA, map_add' := embedOp_add hA, map_smul' := embedOp_smul hA }
  change ∑ Z ∈ (Λ.powerset.filter (fun Z => z ∈ Z)).attach,
      embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1)
        (if Z.1 ⊆ A then I.term Z.1 else 0) =
    embL (∑ Z ∈ (A.powerset.filter (fun Z => z ∈ Z)).attach,
      embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1))
  rw [map_sum]
  let f : Finset (Site d) → Op d q Λ := fun Z =>
    if hZA : Z ⊆ A then embedOp (hZA.trans hA) (I.term Z) else 0
  have hL : ∑ Z ∈ (Λ.powerset.filter (fun Z => z ∈ Z)).attach,
      embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1)
        (if Z.1 ⊆ A then I.term Z.1 else 0) =
      ∑ Z ∈ Λ.powerset.filter (fun Z => z ∈ Z), f Z := by
    rw [← Finset.sum_attach (s := Λ.powerset.filter (fun Z => z ∈ Z)) (f := f)]
    apply Finset.sum_congr rfl; intro Z _
    dsimp only [f]
    by_cases hZA : Z.1 ⊆ A
    · simp only [hZA, ↓reduceIte, ↓reduceDIte]
    · simp only [hZA, ↓reduceIte, ↓reduceDIte, embedOp_zero]
  have hR : ∑ Z ∈ (A.powerset.filter (fun Z => z ∈ Z)).attach,
      embL (embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1)) =
      ∑ Z ∈ A.powerset.filter (fun Z => z ∈ Z), f Z := by
    rw [← Finset.sum_attach (s := A.powerset.filter (fun Z => z ∈ Z)) (f := f)]
    apply Finset.sum_congr rfl; intro Z _
    have hZA : Z.1 ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1
    simp only [f, hZA, ↓reduceDIte, embL, LinearMap.coe_mk, AddHom.coe_mk]
    exact (embedOp_trans hZA hA (I.term Z.1)).symm
  rw [hL, hR]
  symm
  apply Finset.sum_subset (Finset.filter_subset_filter _ (Finset.powerset_mono.mpr hA))
  intro Z hZ hZnot
  have hnot : ¬ Z ⊆ A := fun h => hZnot (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h, (Finset.mem_filter.mp hZ).2⟩)
  simp [f, hnot]

lemma partialInsertionHam_restrictInteraction {d q r₀ : ℕ} {J : ℝ}
    (I : Interaction d q r₀ J) {A Λ : Finset (Site d)} (hA : A ⊆ Λ) (z : Site d) (s : ℝ) :
    partialInsertionHam (restrictInteraction I A) Λ z s =
      embedOp hA (partialInsertionHam I A z s) := by
  unfold partialInsertionHam
  rw [inducedHam_restrictInteraction I hA, incidentTerms_restrictInteraction I hA]
  have hsub : embedOp hA (inducedHam I A - ((1 - s : ℝ) : ℂ) • incidentTerms I A z) =
      embedOp hA (inducedHam I A) - ((1 - s : ℝ) : ℂ) • embedOp hA (incidentTerms I A z) := by
    have hneg : ∀ M : Op d q A, embedOp hA (-M) = -embedOp hA M := fun M => by
      simpa using embedOp_smul hA (-1 : ℂ) M
    rw [sub_eq_add_neg, embedOp_add, hneg, embedOp_smul, ← sub_eq_add_neg]
  exact hsub.symm

lemma opNorm_incidentTerms_le {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    (Λ : Finset (Site d)) (z : Site d) : opNorm (incidentTerms I Λ z) ≤ J := by
  unfold incidentTerms
  calc opNorm (∑ Z ∈ (Λ.powerset.filter (fun Z => z ∈ Z)).attach,
          embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1))
      ≤ ∑ Z ∈ (Λ.powerset.filter (fun Z => z ∈ Z)).attach,
          opNorm (embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1)) :=
        norm_sum_le _ _
    _ ≤ ∑ Z ∈ (Λ.powerset.filter (fun Z => z ∈ Z)).attach, opNorm (I.term Z.1) :=
        Finset.sum_le_sum fun Z _ => opNorm_embedOp_le _ _
    _ = ∑ Z ∈ Λ.powerset.filter (fun Z => z ∈ Z), opNorm (I.term Z) :=
        Finset.sum_attach (Λ.powerset.filter (fun Z => z ∈ Z)) (fun Z => opNorm (I.term Z))
    _ ≤ J := I.strength_bound Λ z

lemma incidentTerms_supported_ball {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    (Λ : Finset (Site d)) (z : Site d) :
    ∃ V_loc : Op d q (ball Λ z r₀),
      incidentTerms I Λ z = embedOp (Finset.filter_subset _ _) V_loc ∧
      opNorm V_loc ≤ J ∧ V_loc.IsHermitian := by
  let B := ball Λ z r₀
  let hB : B ⊆ Λ := Finset.filter_subset _ _
  let V_loc : Op d q B := incidentTerms I B z
  refine ⟨V_loc, ?_, opNorm_incidentTerms_le I B z, incidentTerms_isHermitian I B z⟩
  unfold V_loc incidentTerms
  let embL : Op d q B →ₗ[ℂ] Op d q Λ :=
    { toFun := embedOp hB, map_add' := embedOp_add hB, map_smul' := embedOp_smul hB }
  change ∑ Z ∈ (Λ.powerset.filter (fun Z => z ∈ Z)).attach, _ =
    embL (∑ Z ∈ (B.powerset.filter (fun Z => z ∈ Z)).attach, _)
  rw [map_sum]
  let f : Finset (Site d) → Op d q Λ := fun Z =>
    if hZ : Z ⊆ Λ then embedOp hZ (I.term Z) else 0
  have hL : ∑ Z ∈ (Λ.powerset.filter (fun Z => z ∈ Z)).attach,
      embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1) =
      ∑ Z ∈ Λ.powerset.filter (fun Z => z ∈ Z), f Z := by
    rw [← Finset.sum_attach (s := Λ.powerset.filter (fun Z => z ∈ Z)) (f := f)]
    apply Finset.sum_congr rfl; intro Z _
    simp [f, Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1]
  have hR : ∑ Z ∈ (B.powerset.filter (fun Z => z ∈ Z)).attach,
      embL (embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1)) =
      ∑ Z ∈ B.powerset.filter (fun Z => z ∈ Z), f Z := by
    rw [← Finset.sum_attach (s := B.powerset.filter (fun Z => z ∈ Z)) (f := f)]
    apply Finset.sum_congr rfl; intro Z _
    have hZB : Z.1 ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1
    simp only [f, hZB.trans hB, ↓reduceDIte, embL, LinearMap.coe_mk, AddHom.coe_mk]
    exact (embedOp_trans hZB hB (I.term Z.1)).symm
  rw [hL, hR]
  symm
  apply Finset.sum_subset (Finset.filter_subset_filter _ (Finset.powerset_mono.mpr hB))
  intro Z hZ hZnot
  have hZΛ : Z ⊆ Λ := Finset.mem_powerset.mp (Finset.mem_filter.mp hZ).1
  have hzZ : z ∈ Z := (Finset.mem_filter.mp hZ).2
  have hnotB : ¬ Z ⊆ B := fun h => hZnot (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h, hzZ⟩)
  have hdiam : r₀ < diam Z := by
    by_contra hle; push Not at hle
    apply hnotB; intro u hu
    refine Finset.mem_filter.mpr ⟨hZΛ hu, ?_⟩
    have hduz : l1Dist z u ≤ diam Z := by
      unfold diam
      have hmem : (z, u) ∈ Z ×ˢ Z := Finset.mem_product.mpr ⟨hzZ, hu⟩
      exact Finset.le_sup (f := fun p : Site d × Site d => l1Dist p.1 p.2) hmem
    exact le_trans hduz hle
  simp [f, hZΛ, I.term_range Z hdiam, embedOp_zero]

lemma partialInsertionHam_eq_linear {d q r₀ : ℕ} {J : ℝ}
    (I : Interaction d q r₀ J) (Λ : Finset (Site d)) (z : Site d) (s : ℝ) :
    partialInsertionHam I Λ z s =
      (inducedHam I Λ - incidentTerms I Λ z) + (s : ℂ) • incidentTerms I Λ z := by
  unfold partialInsertionHam
  ext i j; simp [Complex.ofReal_sub]; ring

/-! #### Continuity of `adFunc`, `ckgLHeis`, `ckgParent`, `evolveHeis` along continuous Hermitian paths -/

lemma continuousOn_alphaConj_imag_var {n : Type*} [Fintype n] [DecidableEq n]
    {D A : ℝ → Matrix n n ℂ} {S : Set ℝ}
    (hD : ContinuousOn D S) (hA : ContinuousOn A S) (u : ℝ) :
    ContinuousOn (fun s => alphaConj (D s) (Complex.I * (u : ℂ)) (A s)) S := by
  unfold alphaConj
  have h1 : ContinuousOn (fun s => matExp ((Complex.I * (u : ℂ)) • D s)) S :=
    matExp_continuous.comp_continuousOn (hD.const_smul (Complex.I * (u : ℂ)))
  have h2 : ContinuousOn (fun s => matExp ((-(Complex.I * (u : ℂ))) • D s)) S :=
    matExp_continuous.comp_continuousOn (hD.const_smul (-(Complex.I * (u : ℂ))))
  exact (h1.mul hA).mul h2

lemma continuousOn_adFunc_sech {n : Type*} [Fintype n] [DecidableEq n]
    (FA : HyperbolicFourierFacts) {D A : ℝ → Matrix n n ℂ}
    (hD : ContinuousOn D (Set.Icc (0 : ℝ) 1)) (hDh : ∀ s ∈ Set.Icc (0 : ℝ) 1, (D s).IsHermitian)
    (hA : ContinuousOn A (Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun s => adFunc (D s) sechFn (A s)) (Set.Icc (0 : ℝ) 1) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  let F : ℝ → ℝ → Matrix n n ℂ := fun s v =>
    (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) • alphaConj (D s) (Complex.I * (v : ℂ)) (A s)
  have hcont_int : ContinuousOn (fun s => ∫ v : ℝ, F s v) (Set.Icc (0 : ℝ) 1) := by
    refine MeasureTheory.continuousOn_of_dominated (bound := fun v => (Real.cosh (2 * Real.pi * v))⁻¹ * M) ?_ ?_
      (integrable_inv_cosh_two_pi.mul_const M) ?_
    · intro s _
      have hc : Continuous (F s) := by
        have h1 : Continuous (fun v : ℝ => (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).inv₀
            (fun v => (Real.cosh_pos _).ne'))
        exact h1.smul (continuous_alphaConj_imag (D s) (A s))
      exact hc.aestronglyMeasurable
    · intro s hs
      refine Filter.Eventually.of_forall fun v => ?_
      dsimp only [F]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
      exact mul_le_mul_of_nonneg_left
        (le_trans (opNorm_alphaConj_imag_le (hDh s hs) v (A s)) (hM s hs))
        (inv_nonneg.mpr (Real.cosh_pos _).le)
    · refine Filter.Eventually.of_forall fun v => ?_
      exact (continuousOn_alphaConj_imag_var hD hA v).const_smul (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ)
  have h2 := hcont_int.const_smul (2 : ℂ)
  exact h2.congr fun s hs => adFunc_sech_eq_integral FA (hDh s hs) (A s)

lemma continuousOn_intervalIntegral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → ℝ → E} {a b M : ℝ} (hab : a ≤ b)
    (hcont_u : ∀ s ∈ Set.Icc (0 : ℝ) 1, Continuous (f s))
    (hcont_s : ∀ u : ℝ, ContinuousOn (fun s => f s u) (Set.Icc (0 : ℝ) 1))
    (hbd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Ioc a b, ‖f s u‖ ≤ M) :
    ContinuousOn (fun s => ∫ u in a..b, f s u) (Set.Icc (0 : ℝ) 1) := by
  have heq : ∀ s, ∫ u in a..b, f s u = ∫ u in Set.Ioc a b, f s u := fun s =>
    intervalIntegral.integral_of_le hab
  simp_rw [heq]
  refine MeasureTheory.continuousOn_of_dominated (bound := fun _ => M) ?_ ?_
    (MeasureTheory.integrableOn_const (by simp)) ?_
  · intro s hs; exact (hcont_u s hs).aestronglyMeasurable
  · intro s hs
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
    exact hbd s hs u hu
  · exact Filter.Eventually.of_forall hcont_s

lemma continuousOn_adFunc_gEff {n : Type*} [Fintype n] [DecidableEq n]
    (FA : HyperbolicFourierFacts) {D A : ℝ → Matrix n n ℂ}
    (hD : ContinuousOn D (Set.Icc (0 : ℝ) 1)) (hDh : ∀ s ∈ Set.Icc (0 : ℝ) 1, (D s).IsHermitian)
    (hA : ContinuousOn A (Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun s => adFunc (D s) gEffFn (A s)) (Set.Icc (0 : ℝ) 1) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  let F : ℝ → ℝ → Matrix n n ℂ := fun s t =>
    (((Real.sinh (2 * Real.pi * t))⁻¹ : ℝ) : ℂ) •
      ∫ u in (-t)..t, alphaConj (D s) (Complex.I * (u : ℂ)) (A s)
  have hcont_int : ContinuousOn (fun s => ∫ t in Set.Ioi (0 : ℝ), F s t) (Set.Icc (0 : ℝ) 1) := by
    refine MeasureTheory.continuousOn_of_dominated
      (bound := fun t => t * (Real.sinh (2 * Real.pi * t))⁻¹ * (2 * M)) ?_ ?_
      (integrableOn_mul_inv_sinh_two_pi.mul_const (2 * M)) ?_
    · intro s _
      have h0 : Continuous (fun t : ℝ => ∫ u in (0 : ℝ)..t, alphaConj (D s) (Complex.I * (u : ℂ)) (A s)) :=
        continuous_iff_continuousAt.mpr fun t =>
          (intervalIntegral.integral_hasDerivAt_right
            ((continuous_alphaConj_imag (D s) (A s)).intervalIntegrable 0 t)
            ((continuous_alphaConj_imag (D s) (A s)).stronglyMeasurableAtFilter MeasureTheory.volume (nhds t))
            (continuous_alphaConj_imag (D s) (A s)).continuousAt).continuousAt
      have hinner_c : Continuous (fun t : ℝ => ∫ u in (-t)..t, alphaConj (D s) (Complex.I * (u : ℂ)) (A s)) := by
        have heq : (fun t : ℝ => ∫ u in (-t)..t, alphaConj (D s) (Complex.I * (u : ℂ)) (A s)) =
            fun t => (∫ u in (0 : ℝ)..t, alphaConj (D s) (Complex.I * (u : ℂ)) (A s)) -
              (∫ u in (0 : ℝ)..(-t), alphaConj (D s) (Complex.I * (u : ℂ)) (A s)) := by
          funext t
          have h1 := intervalIntegral.integral_add_adjacent_intervals
            ((continuous_alphaConj_imag (D s) (A s)).intervalIntegrable (μ := MeasureTheory.volume) (-t) 0)
            ((continuous_alphaConj_imag (D s) (A s)).intervalIntegrable (μ := MeasureTheory.volume) 0 t)
          rw [intervalIntegral.integral_symm 0 (-t)] at h1
          rw [sub_eq_add_neg, add_comm]; exact h1.symm
        rw [heq]; exact h0.sub (h0.comp continuous_neg)
      have h1 : ContinuousOn (fun t : ℝ => (((Real.sinh (2 * Real.pi * t))⁻¹ : ℝ) : ℂ)) (Set.Ioi 0) :=
        Complex.continuous_ofReal.continuousOn.comp
          (ContinuousOn.inv₀ (by fun_prop) fun t ht =>
            (lt_of_lt_of_le (mul_pos Real.pi_pos ht) (sinh_two_pi_ge_linear (le_of_lt ht))).ne')
          (fun _ _ => Set.mem_univ _)
      exact (h1.smul hinner_c.continuousOn).aestronglyMeasurable measurableSet_Ioi
    · intro s hs
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      have hsh := lt_of_lt_of_le (mul_pos Real.pi_pos ht0) (sinh_two_pi_ge_linear ht0.le)
      dsimp only [F]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsh)]
      have hinner : ‖∫ u in (-t)..t, alphaConj (D s) (Complex.I * (u : ℂ)) (A s)‖ ≤ 2 * t * M := by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -t) (b := t)
          (f := fun u => alphaConj (D s) (Complex.I * (u : ℂ)) (A s))
          (C := M) fun u _ => le_trans (opNorm_alphaConj_imag_le (hDh s hs) u (A s)) (hM s hs)
        have habs : |t - -t| = 2 * t := by rw [show t - -t = 2 * t by ring, abs_of_pos (by linarith)]
        rw [habs] at h1; linarith
      calc (Real.sinh (2 * Real.pi * t))⁻¹ * ‖∫ u in (-t)..t, _‖
          ≤ (Real.sinh (2 * Real.pi * t))⁻¹ * (2 * t * M) :=
            mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr hsh.le)
        _ = t * (Real.sinh (2 * Real.pi * t))⁻¹ * (2 * M) := by ring
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      exact (continuousOn_intervalIntegral_le (a := -t) (b := t) (by linarith)
        (fun s _ => continuous_alphaConj_imag (D s) (A s))
        (fun u => continuousOn_alphaConj_imag_var hD hA u)
        (fun s hs u _ => le_trans (opNorm_alphaConj_imag_le (hDh s hs) u (A s)) (hM s hs))).const_smul
          (((Real.sinh (2 * Real.pi * t))⁻¹ : ℝ) : ℂ)
  have h8 := hcont_int.const_smul (8 : ℂ)
  exact h8.congr fun s hs => adFunc_gEff_eq_integral FA (hDh s hs) (A s)

lemma continuousOn_adFunc_wFn {n : Type*} [Fintype n] [DecidableEq n]
    (FA : HyperbolicFourierFacts) {D A : ℝ → Matrix n n ℂ}
    (hD : ContinuousOn D (Set.Icc (0 : ℝ) 1)) (hDh : ∀ s ∈ Set.Icc (0 : ℝ) 1, (D s).IsHermitian)
    (hA : ContinuousOn A (Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun s => adFunc (D s) wFn (A s)) (Set.Icc (0 : ℝ) 1) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  let subFn : ℝ → ℝ → Matrix n n ℂ := fun s u =>
    alphaConj (D s) (Complex.I * (u : ℂ)) (A s) - alphaConj (D s) (-(Complex.I * (u : ℂ))) (A s)
  have hsub_cont_u : ∀ s, Continuous (subFn s) := fun s => by
    have ha := continuous_alphaConj_imag (D s) (A s)
    have hb : Continuous (fun u : ℝ => alphaConj (D s) (-(Complex.I * (u : ℂ))) (A s)) := by
      have heq : (fun u : ℝ => alphaConj (D s) (-(Complex.I * (u : ℂ))) (A s)) =
          fun u => alphaConj (D s) (Complex.I * ((-u : ℝ) : ℂ)) (A s) := by funext u; congr 1; push_cast; ring
      rw [heq]; exact ha.comp continuous_neg
    exact ha.sub hb
  have hsub_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u : ℝ, ‖subFn s u‖ ≤ 2 * M := fun s hs u => by
    dsimp only [subFn]
    have hneg : alphaConj (D s) (-(Complex.I * (u : ℂ))) (A s) =
        alphaConj (D s) (Complex.I * ((-u : ℝ) : ℂ)) (A s) := by congr 1; push_cast; ring
    rw [hneg]
    calc opNorm _ ≤ opNorm (alphaConj (D s) (Complex.I * (u : ℂ)) (A s)) +
            opNorm (alphaConj (D s) (Complex.I * ((-u : ℝ) : ℂ)) (A s)) := opNorm_sub_le _ _
      _ ≤ M + M := add_le_add
          (le_trans (opNorm_alphaConj_imag_le (hDh s hs) u (A s)) (hM s hs))
          (le_trans (opNorm_alphaConj_imag_le (hDh s hs) (-u) (A s)) (hM s hs))
      _ = 2 * M := by ring
  let F : ℝ → ℝ → Matrix n n ℂ := fun s v =>
    (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) • ∫ u in (0 : ℝ)..v, subFn s u
  have hcont_int : ContinuousOn (fun s => ∫ v in Set.Ioi (0 : ℝ), F s v) (Set.Icc (0 : ℝ) 1) := by
    refine MeasureTheory.continuousOn_of_dominated
      (bound := fun v => v * (Real.cosh (2 * Real.pi * v))⁻¹ * (2 * M)) ?_ ?_
      (integrableOn_mul_inv_cosh_two_pi.mul_const (2 * M)) ?_
    · intro s _
      have hinner_c : Continuous (fun v : ℝ => ∫ u in (0 : ℝ)..v, subFn s u) :=
        continuous_iff_continuousAt.mpr fun v =>
          (intervalIntegral.integral_hasDerivAt_right
            ((hsub_cont_u s).intervalIntegrable 0 v)
            ((hsub_cont_u s).stronglyMeasurableAtFilter MeasureTheory.volume (nhds v))
            (hsub_cont_u s).continuousAt).continuousAt
      have h1 : Continuous (fun v : ℝ => (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).inv₀
          (fun v => (Real.cosh_pos _).ne'))
      exact (h1.smul hinner_c).aestronglyMeasurable
    · intro s hs
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with v hv
      have hv0 : 0 < v := hv
      dsimp only [F]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
      have hinner : ‖∫ u in (0 : ℝ)..v, subFn s u‖ ≤ v * (2 * M) := by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := v)
          (f := subFn s) (C := 2 * M) fun u _ => hsub_bd s hs u
        simpa [sub_zero, abs_of_pos hv0, mul_comm] using h1
      calc (Real.cosh (2 * Real.pi * v))⁻¹ * ‖∫ u in (0 : ℝ)..v, subFn s u‖
          ≤ (Real.cosh (2 * Real.pi * v))⁻¹ * (v * (2 * M)) :=
            mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr (Real.cosh_pos _).le)
        _ = v * (Real.cosh (2 * Real.pi * v))⁻¹ * (2 * M) := by ring
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with v hv
      have hsub_s : ∀ u : ℝ, ContinuousOn (fun s => subFn s u) (Set.Icc (0 : ℝ) 1) := fun u => by
        dsimp only [subFn]
        have hneg : ∀ s, alphaConj (D s) (-(Complex.I * (u : ℂ))) (A s) =
            alphaConj (D s) (Complex.I * ((-u : ℝ) : ℂ)) (A s) := fun s => by congr 1; push_cast; ring
        simp_rw [hneg]
        exact (continuousOn_alphaConj_imag_var hD hA u).sub (continuousOn_alphaConj_imag_var hD hA (-u))
      exact (continuousOn_intervalIntegral_le (a := (0 : ℝ)) (b := v) (le_of_lt hv)
        (fun s _ => hsub_cont_u s) hsub_s (fun s hs u _ => hsub_bd s hs u)).const_smul
          (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ)
  have h2i := hcont_int.const_smul (2 * Complex.I)
  exact h2i.congr fun s hs => adFunc_wFn_eq_integral FA (hDh s hs) (A s)

lemma continuousOn_adFunc_ckgFilter {n : Type*} [Fintype n] [DecidableEq n]
    {D : ℝ → Matrix n n ℂ} (hD : ContinuousOn D (Set.Icc (0 : ℝ) 1))
    (hDh : ∀ s ∈ Set.Icc (0 : ℝ) 1, (D s).IsHermitian) (u : Matrix n n ℂ) (z : ℝ) :
    ContinuousOn (fun s => adFunc (D s) (fun k => ckgFilter ckgFilterConst k z) u) (Set.Icc (0 : ℝ) 1) := by
  let F : ℝ → ℝ → Matrix n n ℂ := fun s t =>
    Complex.exp (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ)) •
      alphaConj (D s) (Complex.I * (t : ℂ)) u
  have hdom : MeasureTheory.Integrable (fun t : ℝ => Real.exp (-(t ^ 2)) * opNorm u) := by
    have hg : MeasureTheory.Integrable (fun t : ℝ => Real.exp (-1 * t ^ 2)) :=
      integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
    simpa using hg.mul_const (opNorm u)
  have hcont_int : ContinuousOn (fun s => ∫ t : ℝ, F s t) (Set.Icc (0 : ℝ) 1) := by
    refine MeasureTheory.continuousOn_of_dominated (bound := fun t => Real.exp (-(t ^ 2)) * opNorm u)
      ?_ ?_ hdom ?_
    · intro s _
      have hc : Continuous (F s) := by
        have h1 : Continuous (fun t : ℝ => Complex.exp (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ))) := by fun_prop
        exact h1.smul (continuous_alphaConj_imag (D s) u)
      exact hc.aestronglyMeasurable
    · intro s hs
      refine Filter.Eventually.of_forall fun t => ?_
      dsimp only [F]
      rw [norm_smul, Complex.norm_exp]
      have hre : (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ)).re = -(t ^ 2) := by
        simp [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, sq]
      rw [hre]
      exact mul_le_mul_of_nonneg_left (opNorm_alphaConj_imag_le (hDh s hs) t u) (Real.exp_pos _).le
    · refine Filter.Eventually.of_forall fun t => ?_
      exact (continuousOn_alphaConj_imag_var hD continuousOn_const t).const_smul
        (Complex.exp (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ)))
  have hsm := hcont_int.const_smul ((ckgFilterConst / Real.sqrt Real.pi : ℝ) : ℂ)
  refine hsm.congr fun s hs => ?_
  have h := alphaConj_adFunc_ckgFilter_eq_integral (hDh s hs) u 0 z
  simpa [alphaConj_zero_time] using h

lemma continuousOn_ckgJumpHeisMap {n : Type*} [Fintype n] [DecidableEq n]
    {D : ℝ → Matrix n n ℂ} (hD : ContinuousOn D (Set.Icc (0 : ℝ) 1))
    (hDh : ∀ s ∈ Set.Icc (0 : ℝ) 1, (D s).IsHermitian) (u O : Matrix n n ℂ) :
    ContinuousOn (fun s => ckgJumpHeisMap (D s) u O) (Set.Icc (0 : ℝ) 1) := by
  have hgamma_int : MeasureTheory.Integrable ckgGamma := by
    unfold ckgGamma
    have h1 : (fun z : ℝ => Real.exp (-(z + 1) ^ 2 / 2)) =
        fun z : ℝ => Real.exp (-(1 / 2 : ℝ) * (z - (-1)) ^ 2) := by funext z; congr 1; ring
    rw [h1]
    exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right (-1)
  let F : ℝ → ℝ → Matrix n n ℂ := fun s z =>
    (ckgGamma z : ℂ) •
      ((adFunc (D s) (fun k => ckgFilter ckgFilterConst k z) u)ᴴ * O *
        adFunc (D s) (fun k => ckgFilter ckgFilterConst k z) u)
  have hcont_int : ContinuousOn (fun s => ∫ z : ℝ, F s z) (Set.Icc (0 : ℝ) 1) := by
    refine MeasureTheory.continuousOn_of_dominated
      (bound := fun z => ckgGamma z * ((ckgFilterConst * opNorm u) ^ 2 * opNorm O)) ?_ ?_
      (hgamma_int.mul_const _) ?_
    · intro s hs
      have hJz_cont : Continuous (fun z : ℝ => adFunc (D s) (fun k => ckgFilter ckgFilterConst k z) u) := by
        unfold adFunc; simp only [hDh s hs, ↓reduceDIte]
        have hM : Continuous (fun z : ℝ => Matrix.of fun i j =>
            (ckgFilter ckgFilterConst ((hDh s hs).eigenvalues i - (hDh s hs).eigenvalues j) z : ℂ) *
            (((hDh s hs).eigenvectorUnitary : Matrix n n ℂ)ᴴ * u * ((hDh s hs).eigenvectorUnitary : Matrix n n ℂ)) i j) := by
          refine continuous_matrix fun i j => ?_
          unfold ckgFilter; fun_prop
        exact (continuous_const.mul hM).mul continuous_const
      have hg : Continuous (fun z : ℝ => (ckgGamma z : ℂ)) := by unfold ckgGamma; fun_prop
      have hJz_star : Continuous (fun z : ℝ => (adFunc (D s) (fun k => ckgFilter ckgFilterConst k z) u)ᴴ) := by
        simpa [Matrix.star_eq_conjTranspose] using hJz_cont.star
      exact (hg.smul ((hJz_star.mul continuous_const).mul hJz_cont)).aestronglyMeasurable
    · intro s hs
      refine Filter.Eventually.of_forall fun z => ?_
      dsimp only [F]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ckgGamma_pos z)]
      apply mul_le_mul_of_nonneg_left _ (ckgGamma_pos z).le
      have hJnorm : opNorm (adFunc (D s) (fun k => ckgFilter ckgFilterConst k z) u) ≤
          ckgFilterConst * opNorm u := by
        simpa [alphaConj_zero_time] using opNorm_alphaConj_ckgFilter_le (hDh s hs) u 0 z
      calc opNorm _ ≤ (opNorm (adFunc (D s) (fun k => ckgFilter ckgFilterConst k z) u)ᴴ * opNorm O) *
              opNorm (adFunc (D s) (fun k => ckgFilter ckgFilterConst k z) u) :=
            le_trans (opNorm_mul_le _ _) (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _))
        _ = opNorm (adFunc (D s) (fun k => ckgFilter ckgFilterConst k z) u) *
            opNorm (adFunc (D s) (fun k => ckgFilter ckgFilterConst k z) u) * opNorm O := by
            rw [opNorm_conjTranspose]; ring
        _ ≤ (ckgFilterConst * opNorm u) * (ckgFilterConst * opNorm u) * opNorm O :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hJnorm hJnorm (opNorm_nonneg _)
                (mul_nonneg ckgFilterConst_pos.le (opNorm_nonneg _))) (opNorm_nonneg O)
        _ = (ckgFilterConst * opNorm u) ^ 2 * opNorm O := by ring
    · refine Filter.Eventually.of_forall fun z => ?_
      have hc := continuousOn_adFunc_ckgFilter hD hDh u z
      have hcs : ContinuousOn (fun s => (adFunc (D s) (fun k => ckgFilter ckgFilterConst k z) u)ᴴ) (Set.Icc 0 1) := by
        simpa [Matrix.star_eq_conjTranspose] using hc.star
      exact ((hcs.mul continuousOn_const).mul hc).const_smul (ckgGamma z : ℂ)
  exact hcont_int.congr fun s hs => ckgJumpHeisMap_eq_integral (hDh s hs) u O

lemma continuousOn_ckgHc_op {n : Type*} [Fintype n] [DecidableEq n]
    (FA : HyperbolicFourierFacts) {D : ℝ → Matrix n n ℂ}
    (hD : ContinuousOn D (Set.Icc (0 : ℝ) 1)) (hDh : ∀ s ∈ Set.Icc (0 : ℝ) 1, (D s).IsHermitian)
    (u : Matrix n n ℂ) :
    ContinuousOn (fun s => ckgHc_op (D s) u) (Set.Icc (0 : ℝ) 1) := by
  have hR_cont : ContinuousOn (fun s => ckgR_op (D s) u) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_ckgJumpHeisMap hD hDh u 1
  obtain ⟨M_D, hMD⟩ := isCompact_Icc.exists_bound_of_continuousOn hD
  obtain ⟨M_R, hMR⟩ := isCompact_Icc.exists_bound_of_continuousOn hR_cont
  have hMD_nn : 0 ≤ M_D := le_trans (norm_nonneg _) (hMD 0 ⟨le_rfl, zero_le_one⟩)
  have hMR_nn : 0 ≤ M_R := le_trans (norm_nonneg _) (hMR 0 ⟨le_rfl, zero_le_one⟩)
  let F : ℝ → ℝ → Matrix n n ℂ := fun s t =>
    (((Real.sinh (2 * Real.pi * t))⁻¹ : ℝ) : ℂ) •
      (alphaConj (D s) (Complex.I * (t : ℂ)) (ckgR_op (D s) u) -
        alphaConj (D s) (-(Complex.I * (t : ℂ))) (ckgR_op (D s) u))
  let boundFn : ℝ → ℝ := fun t =>
    if t ≤ 1 then 4 * M_D * M_R / Real.pi else 8 * M_R * Real.exp (-(2 * Real.pi) * t)
  have hbound_int : MeasureTheory.IntegrableOn boundFn (Set.Ioi (0 : ℝ)) := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro ht; by_cases h1 : t ≤ 1
        · exact Or.inl ⟨ht, h1⟩
        · exact Or.inr (lt_of_not_ge h1)
      · rintro (⟨h1, _⟩ | h1) <;> linarith
    rw [hunion]
    apply MeasureTheory.IntegrableOn.union
    · have h1 : MeasureTheory.IntegrableOn (fun _ : ℝ => 4 * M_D * M_R / Real.pi) (Set.Ioc (0 : ℝ) 1) :=
        MeasureTheory.integrableOn_const (by simp)
      exact h1.congr_fun (fun t ht => by simp [boundFn, ht.2]) measurableSet_Ioc
    · have h2 : MeasureTheory.IntegrableOn (fun t : ℝ => 8 * M_R * Real.exp (-(2 * Real.pi) * t)) (Set.Ioi (1 : ℝ)) :=
        (integrableOn_exp_mul_Ioi (a := -(2 * Real.pi)) (by linarith [Real.pi_pos]) 1).const_mul (8 * M_R)
      exact h2.congr_fun (fun t ht => by have hgt : ¬ t ≤ 1 := not_le.mpr ht; simp [boundFn, hgt]) measurableSet_Ioi
  have hcont_int : ContinuousOn (fun s => ∫ t in Set.Ioi (0 : ℝ), F s t) (Set.Icc (0 : ℝ) 1) := by
    refine MeasureTheory.continuousOn_of_dominated (bound := boundFn) ?_ ?_ hbound_int ?_
    · intro s hs
      have h1 : MeasureTheory.IntegrableOn (F s) (Set.Ioi (0 : ℝ)) :=
        (ckgHc_integrable_time (hDh s hs) (ckgR_op (D s) u)).congr_fun
          (fun t _ => by dsimp only [F]; rw [Complex.ofReal_inv]) measurableSet_Ioi
      exact h1.aestronglyMeasurable
    · intro s hs
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      dsimp only [F, boundFn]
      by_cases ht1 : t ≤ 1
      · rw [ite_eq_left_iff.mpr fun h => absurd ht1 h]
        have hsh := lt_of_lt_of_le (mul_pos Real.pi_pos ht0) (sinh_two_pi_ge_linear ht0.le)
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsh)]
        have hcomm_bd : opNorm (D s * ckgR_op (D s) u - ckgR_op (D s) u * D s) ≤ 2 * M_D * M_R := by
          calc opNorm _ ≤ opNorm (D s * ckgR_op (D s) u) + opNorm (ckgR_op (D s) u * D s) := opNorm_sub_le _ _
            _ ≤ opNorm (D s) * opNorm (ckgR_op (D s) u) + opNorm (ckgR_op (D s) u) * opNorm (D s) :=
                add_le_add (opNorm_mul_le _ _) (opNorm_mul_le _ _)
            _ ≤ M_D * M_R + M_R * M_D :=
                add_le_add (mul_le_mul (hMD s hs) (hMR s hs) (opNorm_nonneg _) hMD_nn)
                  (mul_le_mul (hMR s hs) (hMD s hs) (opNorm_nonneg _) hMR_nn)
            _ = 2 * M_D * M_R := by ring
        have hdiff_le : opNorm (alphaConj (D s) (Complex.I * (t : ℂ)) (ckgR_op (D s) u) -
            alphaConj (D s) (-(Complex.I * (t : ℂ))) (ckgR_op (D s) u)) ≤ 4 * t * M_D * M_R := by
          have hpos_t := opNorm_alphaConj_sub_le_duhamel (hDh s hs) Matrix.isHermitian_zero (ckgR_op (D s) u) t
            (2 * M_D * M_R) (by positivity) (fun _ _ => by simpa [alphaConj, matExp] using hcomm_bd)
          have hneg_t := opNorm_alphaConj_sub_le_duhamel (hDh s hs) Matrix.isHermitian_zero (ckgR_op (D s) u) (-t)
            (2 * M_D * M_R) (by positivity) (fun _ _ => by simpa [alphaConj, matExp] using hcomm_bd)
          have h0 : ∀ r : ℝ, alphaConj (0 : Matrix n n ℂ) (Complex.I * (r : ℂ)) (ckgR_op (D s) u) = ckgR_op (D s) u :=
            fun r => by simp [alphaConj, matExp]
          rw [h0 t, abs_of_pos ht0] at hpos_t
          rw [h0 (-t), abs_neg, abs_of_pos ht0] at hneg_t
          have hneg_eq : alphaConj (D s) (-(Complex.I * (t : ℂ))) (ckgR_op (D s) u) =
              alphaConj (D s) (Complex.I * ((-t : ℝ) : ℂ)) (ckgR_op (D s) u) := by congr 1; push_cast; ring
          rw [hneg_eq, show alphaConj (D s) (Complex.I * (t : ℂ)) (ckgR_op (D s) u) -
              alphaConj (D s) (Complex.I * ((-t : ℝ) : ℂ)) (ckgR_op (D s) u) =
              (alphaConj (D s) (Complex.I * (t : ℂ)) (ckgR_op (D s) u) - ckgR_op (D s) u) -
              (alphaConj (D s) (Complex.I * ((-t : ℝ) : ℂ)) (ckgR_op (D s) u) - ckgR_op (D s) u) by abel]
          calc opNorm _ ≤ opNorm (alphaConj (D s) (Complex.I * (t : ℂ)) (ckgR_op (D s) u) - ckgR_op (D s) u) +
                  opNorm (alphaConj (D s) (Complex.I * ((-t : ℝ) : ℂ)) (ckgR_op (D s) u) - ckgR_op (D s) u) :=
                opNorm_sub_le _ _
            _ ≤ t * (2 * M_D * M_R) + t * (2 * M_D * M_R) := add_le_add hpos_t hneg_t
            _ = 4 * t * M_D * M_R := by ring
        have hinv := inv_anti₀ (mul_pos Real.pi_pos ht0) (sinh_two_pi_ge_linear ht0.le)
        calc (Real.sinh (2 * Real.pi * t))⁻¹ * opNorm _
            ≤ (Real.pi * t)⁻¹ * (4 * t * M_D * M_R) :=
              mul_le_mul hinv hdiff_le (opNorm_nonneg _) (by positivity)
          _ = 4 * M_D * M_R / Real.pi := by field_simp [Real.pi_pos.ne', ht0.ne']
      · rw [ite_eq_right_iff.mpr fun h => absurd h ht1]
        have h1t : 1 ≤ t := le_of_lt (not_le.mp ht1)
        have hsh := lt_of_lt_of_le (by positivity) (sinh_two_pi_ge_exp h1t)
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsh)]
        have hinv : (Real.sinh (2 * Real.pi * t))⁻¹ ≤ 4 * Real.exp (-(2 * Real.pi) * t) := by
          have h1 := inv_anti₀ (by positivity) (sinh_two_pi_ge_exp h1t)
          have heq : ((1 / 4 : ℝ) * Real.exp (2 * Real.pi * t))⁻¹ = 4 * Real.exp (-(2 * Real.pi) * t) := by
            rw [mul_inv, inv_div, div_one, ← Real.exp_neg]; congr 2; ring
          rwa [heq] at h1
        have hdiff_le : opNorm (alphaConj (D s) (Complex.I * (t : ℂ)) (ckgR_op (D s) u) -
            alphaConj (D s) (-(Complex.I * (t : ℂ))) (ckgR_op (D s) u)) ≤ 2 * M_R := by
          have hneg_eq : alphaConj (D s) (-(Complex.I * (t : ℂ))) (ckgR_op (D s) u) =
              alphaConj (D s) (Complex.I * ((-t : ℝ) : ℂ)) (ckgR_op (D s) u) := by congr 1; push_cast; ring
          rw [hneg_eq]
          calc opNorm _ ≤ opNorm (alphaConj (D s) (Complex.I * (t : ℂ)) (ckgR_op (D s) u)) +
                  opNorm (alphaConj (D s) (Complex.I * ((-t : ℝ) : ℂ)) (ckgR_op (D s) u)) := opNorm_sub_le _ _
            _ ≤ M_R + M_R := add_le_add
                (le_trans (opNorm_alphaConj_imag_le (hDh s hs) t _) (hMR s hs))
                (le_trans (opNorm_alphaConj_imag_le (hDh s hs) (-t) _) (hMR s hs))
            _ = 2 * M_R := by ring
        calc (Real.sinh (2 * Real.pi * t))⁻¹ * opNorm _
            ≤ (4 * Real.exp (-(2 * Real.pi) * t)) * (2 * M_R) :=
              mul_le_mul hinv hdiff_le (opNorm_nonneg _) (by positivity)
          _ = 8 * M_R * Real.exp (-(2 * Real.pi) * t) := by ring
    · refine Filter.Eventually.of_forall fun t => ?_
      have hneg : ∀ s, alphaConj (D s) (-(Complex.I * (t : ℂ))) (ckgR_op (D s) u) =
          alphaConj (D s) (Complex.I * ((-t : ℝ) : ℂ)) (ckgR_op (D s) u) := fun s => by
        congr 1; push_cast; ring
      dsimp only [F]; simp_rw [hneg]
      exact ((continuousOn_alphaConj_imag_var hD hR_cont t).sub
        (continuousOn_alphaConj_imag_var hD hR_cont (-t))).const_smul (((Real.sinh (2 * Real.pi * t))⁻¹ : ℝ) : ℂ)
  refine hcont_int.congr fun s hs => ?_
  unfold ckgHc_op
  simpa only [F, Complex.ofReal_inv] using adFunc_tanh_eq_integral FA (hDh s hs) (ckgR_op (D s) u)

lemma continuousOn_ckgLHeisCoupling {n : Type*} [Fintype n] [DecidableEq n]
    (FA : HyperbolicFourierFacts) {D : ℝ → Matrix n n ℂ}
    (hD : ContinuousOn D (Set.Icc (0 : ℝ) 1)) (hDh : ∀ s ∈ Set.Icc (0 : ℝ) 1, (D s).IsHermitian)
    (u O : Matrix n n ℂ) :
    ContinuousOn (fun s => ckgLHeisCoupling (D s) u O) (Set.Icc (0 : ℝ) 1) := by
  have hHc := continuousOn_ckgHc_op FA hD hDh u
  have hR := continuousOn_ckgJumpHeisMap hD hDh u 1
  have hJ := continuousOn_ckgJumpHeisMap hD hDh u O
  unfold ckgLHeisCoupling
  simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact ((((hHc.mul continuousOn_const).sub (continuousOn_const.mul hHc)).const_smul Complex.I).add hJ).add
    (((hR.mul continuousOn_const).add (continuousOn_const.mul hR)).const_smul (-(1 / 2 : ℂ)))

lemma continuousOn_ckgLHeisSite {d q : ℕ} {Λ : Finset (Site d)}
    (FA : HyperbolicFourierFacts) {D : ℝ → Op d q Λ}
    (hD : ContinuousOn D (Set.Icc (0 : ℝ) 1)) (hDh : ∀ s ∈ Set.Icc (0 : ℝ) 1, (D s).IsHermitian)
    {x : Site d} (hx : x ∈ Λ) (O : Op d q Λ) :
    ContinuousOn (fun s => ckgLHeisSite (D s) hx O) (Set.Icc (0 : ℝ) 1) := by
  unfold ckgLHeisSite
  simp only [LinearMap.sum_apply]
  exact continuousOn_finset_sum _ fun u _ => continuousOn_ckgLHeisCoupling FA hD hDh (onSitePauli hx u) O

lemma continuousOn_ckgLHeis {d q : ℕ} {Λ : Finset (Site d)}
    (FA : HyperbolicFourierFacts) {D : ℝ → Op d q Λ}
    (hD : ContinuousOn D (Set.Icc (0 : ℝ) 1)) (hDh : ∀ s ∈ Set.Icc (0 : ℝ) 1, (D s).IsHermitian)
    (O : Op d q Λ) :
    ContinuousOn (fun s => ckgLHeis (D s) O) (Set.Icc (0 : ℝ) 1) := by
  unfold ckgLHeis
  simp only [LinearMap.sum_apply]
  exact continuousOn_finset_sum _ fun x _ => continuousOn_ckgLHeisSite FA hD hDh x.2 O

lemma gibbsState_rpow_eq_smul_matExp {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {D : Matrix n n ℂ} (hD : D.IsHermitian) (p : ℝ) :
    cfc (fun t : ℝ => t ^ p) (gibbsState D) =
      (((Complex.re (matExp (-D)).trace) ^ (-p) : ℝ) : ℂ) • matExp ((-(p : ℂ)) • D) := by
  obtain ⟨Z, hZpos, hZeq, hσ⟩ := gibbsState_eq_cfc hD
  have hZre : Complex.re (matExp (-D)).trace = Z := by rw [hZeq, Complex.ofReal_re]
  have hd_pos : ∀ i : n, 0 < Z⁻¹ * Real.exp (-hD.eigenvalues i) := fun i =>
    mul_pos (inv_pos.mpr hZpos) (Real.exp_pos _)
  have hcont : ContinuousOn (fun t : ℝ => t ^ p) (Set.range fun i : n => Z⁻¹ * Real.exp (-hD.eigenvalues i)) := by
    intro x hx; rcases Set.mem_range.mp hx with ⟨i, rfl⟩
    exact (Real.continuousAt_rpow_const _ _ (Or.inl (hd_pos i).ne')).continuousWithinAt
  rw [cfc_gibbsState_eq_fromEig hD Z hσ _ hcont, hZre, matExp_smul_eq_fromEig hD]
  have hsm_from : ∀ (c : ℂ) (M : Matrix n n ℂ), c • fromEig hD M = fromEig hD (c • M) := fun c M => by
    unfold fromEig; dsimp only; rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [hsm_from]
  congr 1; ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
    rw [Real.mul_rpow (inv_nonneg.mpr hZpos.le) (Real.exp_pos _).le, Real.inv_rpow hZpos.le,
      ← Real.rpow_neg hZpos.le, ← Real.exp_mul, Complex.ofReal_mul, Complex.ofReal_exp]
    congr 2; push_cast; ring
  · simp [hij]

lemma continuousOn_gibbsState_rpow {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {D : ℝ → Matrix n n ℂ} (hD : ContinuousOn D (Set.Icc (0 : ℝ) 1))
    (hDh : ∀ s ∈ Set.Icc (0 : ℝ) 1, (D s).IsHermitian) (p : ℝ) :
    ContinuousOn (fun s => cfc (fun t : ℝ => t ^ p) (gibbsState (D s))) (Set.Icc (0 : ℝ) 1) := by
  have hZ_cont : ContinuousOn (fun s => Complex.re (matExp (-(D s))).trace) (Set.Icc (0 : ℝ) 1) := by
    let trReCLM : Matrix n n ℂ →L[ℝ] ℝ :=
      ({ toFun := fun M => Complex.re M.trace
         map_add' := fun A B => by rw [Matrix.trace_add, Complex.add_re]
         map_smul' := fun r A => by
           change Complex.re (((r : ℂ) • A).trace) = r * Complex.re A.trace
           rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
             zero_mul, sub_zero] } : Matrix n n ℂ →ₗ[ℝ] ℝ).toContinuousLinearMap
    exact trReCLM.continuous.comp_continuousOn (matExp_continuous.comp_continuousOn hD.neg)
  have hZ_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, Complex.re (matExp (-(D s))).trace ≠ 0 := fun s hs => by
    obtain ⟨Z, hZpos, hZeq, _⟩ := gibbsState_eq_cfc (hDh s hs)
    rw [hZeq, Complex.ofReal_re]; exact hZpos.ne'
  have hsc : ContinuousOn (fun s => (((Complex.re (matExp (-(D s))).trace) ^ (-p) : ℝ) : ℂ)) (Set.Icc (0 : ℝ) 1) :=
    Complex.continuous_ofReal.comp_continuousOn (hZ_cont.rpow_const fun s hs => Or.inl (hZ_ne s hs))
  have hexp : ContinuousOn (fun s => matExp ((-(p : ℂ)) • D s)) (Set.Icc (0 : ℝ) 1) :=
    matExp_continuous.comp_continuousOn (hD.const_smul (-(p : ℂ)))
  exact (hsc.smul hexp).congr fun s hs => gibbsState_rpow_eq_smul_matExp (hDh s hs) p

lemma continuousOn_linearMap_apply {n : Type*} [Fintype n] [DecidableEq n]
    {Φ : ℝ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {Y : ℝ → Matrix n n ℂ} {S : Set ℝ}
    (hΦ : ∀ X, ContinuousOn (fun s => Φ s X) S) (hY : ContinuousOn Y S) :
    ContinuousOn (fun s => Φ s (Y s)) S := by
  let E : n → n → Matrix n n ℂ := fun i j => Matrix.of fun a b => if a = i ∧ b = j then 1 else 0
  have hdecomp : ∀ M : Matrix n n ℂ, M = ∑ i : n, ∑ j : n, M i j • E i j := fun M => by
    ext a b; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E, Matrix.of_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]; · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro hm; exact absurd (Finset.mem_univ b) hm
    · intro i _ hi; apply Finset.sum_eq_zero; intro j _; simp [Ne.symm hi]
    · intro hm; exact absurd (Finset.mem_univ a) hm
  have heq : (fun s => Φ s (Y s)) = fun s => ∑ i : n, ∑ j : n, Y s i j • Φ s (E i j) := by
    funext s; conv_lhs => rw [hdecomp (Y s)]; simp [map_sum, map_smul]
  rw [heq]
  refine continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ => ?_
  have hcoord : ContinuousOn (fun s => Y s i j) S :=
    (continuous_apply_apply i j).comp_continuousOn hY
  exact hcoord.smul (hΦ (E i j))

lemma continuousOn_ckgParentCoupling {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (FA : HyperbolicFourierFacts) {D : ℝ → Matrix n n ℂ}
    (hD : ContinuousOn D (Set.Icc (0 : ℝ) 1)) (hDh : ∀ s ∈ Set.Icc (0 : ℝ) 1, (D s).IsHermitian)
    (u Y : Matrix n n ℂ) :
    ContinuousOn (fun s => ckgParentCoupling (D s) u Y) (Set.Icc (0 : ℝ) 1) := by
  have hsPos := continuousOn_gibbsState_rpow hD hDh (1 / 4 : ℝ)
  have hsNeg := continuousOn_gibbsState_rpow hD hDh (-1 / 4 : ℝ)
  have hinner : ContinuousOn (fun s =>
      cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) (gibbsState (D s)) * Y *
        cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) (gibbsState (D s))) (Set.Icc (0 : ℝ) 1) :=
    (hsNeg.mul continuousOn_const).mul hsNeg
  have hL := continuousOn_linearMap_apply (fun X => continuousOn_ckgLHeisCoupling FA hD hDh u X) hinner
  unfold ckgParentCoupling
  simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact ((hsPos.mul hL).mul hsPos).neg

lemma continuousOn_ckgParent {d q : ℕ} {Λ : Finset (Site d)}
    (FA : HyperbolicFourierFacts) {D : ℝ → Op d q Λ}
    (hD : ContinuousOn D (Set.Icc (0 : ℝ) 1)) (hDh : ∀ s ∈ Set.Icc (0 : ℝ) 1, (D s).IsHermitian)
    (Y : Op d q Λ) :
    ContinuousOn (fun s => ckgParent (D s) Y) (Set.Icc (0 : ℝ) 1) := by
  haveI : Nonempty (Config d q Λ) := ⟨fun _ => ⟨0, by positivity⟩⟩
  have heq : (fun s => ckgParent (D s) Y) =
      fun s => ∑ x ∈ Λ.attach, ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
        ckgParentCoupling (D s) (onSitePauli x.2 u) Y := by
    funext s; rw [ckgParent_eq_sum_couplings]; simp only [LinearMap.sum_apply]
  rw [heq]
  exact continuousOn_finset_sum _ fun x _ => continuousOn_finset_sum _ fun u _ =>
    continuousOn_ckgParentCoupling FA hD hDh (onSitePauli x.2 u) Y

lemma continuousOn_evolveHeis {d q : ℕ} {Λ : Finset (Site d)}
    (FA : HyperbolicFourierFacts) {D O : ℝ → Op d q Λ}
    (hD : ContinuousOn D (Set.Icc (0 : ℝ) 1)) (hDh : ∀ s ∈ Set.Icc (0 : ℝ) 1, (D s).IsHermitian)
    (hO : ContinuousOn O (Set.Icc (0 : ℝ) 1)) (t : ℝ) :
    ContinuousOn (fun s => evolveHeis (D s) t (O s)) (Set.Icc (0 : ℝ) 1) := by
  -- Express `s ↦ LinearMap.toContinuousLinearMap (ckgLHeis (D s))` as continuous into CLM space!
  let E : Config d q Λ → Config d q Λ → Op d q Λ := fun i j =>
    Matrix.of fun a b => if a = i ∧ b = j then 1 else 0
  let coordCLM : Config d q Λ → Config d q Λ → (Op d q Λ →L[ℂ] ℂ) := fun i j =>
    ({ toFun := fun M => M i j
       map_add' := fun A B => rfl
       map_smul' := fun c A => rfl } : Op d q Λ →ₗ[ℂ] ℂ).toContinuousLinearMap
  have hclm_eq : ∀ s : ℝ, LinearMap.toContinuousLinearMap (ckgLHeis (D s)) =
      ∑ i : Config d q Λ, ∑ j : Config d q Λ,
        (coordCLM i j).smulRight (ckgLHeis (D s) (E i j)) := by
    intro s; ext X a b
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      coordCLM, LinearMap.coe_mk, AddHom.coe_mk]
    have hX : X = ∑ i : Config d q Λ, ∑ j : Config d q Λ, X i j • E i j := by
      ext u v; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E, Matrix.of_apply]
      rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single v]; · simp
        · intro j _ hj; simp [Ne.symm hj]
        · intro hm; exact absurd (Finset.mem_univ v) hm
      · intro i _ hi; apply Finset.sum_eq_zero; intro j _; simp [Ne.symm hi]
      · intro hm; exact absurd (Finset.mem_univ u) hm
    conv_lhs => rw [hX]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rfl
  have hL_cont : ContinuousOn (fun s => LinearMap.toContinuousLinearMap (ckgLHeis (D s))) (Set.Icc (0 : ℝ) 1) := by
    simp_rw [hclm_eq]
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    exact (ContinuousLinearMap.smulRightL ℂ (Op d q Λ) (Op d q Λ) (coordCLM i j)).continuous.comp_continuousOn
      (continuousOn_ckgLHeis FA hD hDh (E i j))
  have hexp_cont : ContinuousOn
      (fun s => NormedSpace.exp ((t : ℂ) • LinearMap.toContinuousLinearMap (ckgLHeis (D s))))
      (Set.Icc (0 : ℝ) 1) := by
    letI : NormedAlgebra ℚ (Op d q Λ →L[ℂ] Op d q Λ) :=
      NormedAlgebra.restrictScalars ℚ ℂ (Op d q Λ →L[ℂ] Op d q Λ)
    have hsm : ContinuousOn (fun s => (t : ℂ) • LinearMap.toContinuousLinearMap (ckgLHeis (D s))) (Set.Icc (0 : ℝ) 1) :=
      hL_cont.const_smul (t : ℂ)
    exact continuousOn_iff_continuous_restrict.mpr
      ((NormedSpace.exp_continuous (𝔸 := Op d q Λ →L[ℂ] Op d q Λ)).comp
        (continuousOn_iff_continuous_restrict.mp hsm))
  exact ContinuousOn.clm_apply hexp_cont hO

/-! #### Hermiticity of `ckgLHeis`, `evolveHeis`, and the Poisson equation `L P = -X` -/

lemma gibbsState_rpow_mul_neg_rpow {d q : ℕ} {Λ : Finset (Site d)} {D : Op d q Λ}
    (hD : D.IsHermitian) (α : ℝ) :
    cfc (fun t : ℝ => t ^ α) (gibbsState D) * cfc (fun t : ℝ => t ^ (-α)) (gibbsState D) = 1 := by
  haveI : Nonempty (Config d q Λ) := ⟨fun _ => ⟨0, by positivity⟩⟩
  rw [gibbsState_rpow_eq_smul_matExp hD α, gibbsState_rpow_eq_smul_matExp hD (-α)]
  obtain ⟨Z, hZpos, hZeq, _⟩ := gibbsState_eq_cfc hD
  rw [hZeq, Complex.ofReal_re, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hsc : (((Z ^ (-α) : ℝ) : ℂ) * ((Z ^ (-(-α)) : ℝ) : ℂ)) = 1 := by
    have hR : Z ^ (-α) * Z ^ (-(-α)) = 1 := by
      rw [← Real.rpow_add hZpos]; simp
    exact_mod_cast hR
  rw [hsc, one_smul]
  have hcomm : Commute ((-(α : ℂ)) • D) ((-((-α : ℝ) : ℂ)) • D) := by
    change _ * _ = _ * _; simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
  unfold matExp
  letI : NormedAlgebra ℚ (Op d q Λ) := NormedAlgebra.restrictScalars ℚ ℂ (Op d q Λ)
  rw [← NormedSpace.exp_add_of_commute (𝔸 := Op d q Λ) hcomm, ← add_smul]
  have h0 : -(α : ℂ) + -((-α : ℝ) : ℂ) = 0 := by push_cast; ring
  rw [h0, zero_smul, NormedSpace.exp_zero]

lemma ckgLHeis_preservesHermitian {d q : ℕ} {Λ : Finset (Site d)} {D : Op d q Λ}
    (hD : D.IsHermitian) : PreservesHermitian (ckgLHeis D) := by
  haveI : Nonempty (Config d q Λ) := ⟨fun _ => ⟨0, by positivity⟩⟩
  let sPos : Op d q Λ := cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) (gibbsState D)
  let sNeg : Op d q Λ := cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) (gibbsState D)
  have hrpow_herm : ∀ α : ℝ, (cfc (fun t : ℝ => t ^ α) (gibbsState D)).IsHermitian := fun α => by
    rw [gibbsState_rpow_eq_smul_matExp hD α, matExp_smul_eq_fromEig hD, Matrix.IsHermitian,
      Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    congr 1
    unfold fromEig
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Pi.star_apply, Complex.star_def, ← Complex.exp_conj]
      congr 1; simp
    · simp [hij]
  have hsPos_h : sPos.IsHermitian := hrpow_herm (1 / 4)
  have hsNeg_h : sNeg.IsHermitian := hrpow_herm (-1 / 4)
  have hinv_LR : sNeg * sPos = 1 := by
    have h1 := gibbsState_rpow_mul_neg_rpow hD (-1 / 4)
    have hneg : (fun t : ℝ => t ^ (-(-1 / 4 : ℝ))) = (fun t : ℝ => t ^ (1 / 4 : ℝ)) := by
      funext t; congr 1; norm_num
    rw [hneg] at h1; exact h1
  have hinv_RL : sPos * sNeg = 1 := by
    have h1 := gibbsState_rpow_mul_neg_rpow hD (1 / 4)
    have hneg : (fun t : ℝ => t ^ (-(1 / 4 : ℝ))) = (fun t : ℝ => t ^ (-1 / 4 : ℝ)) := by
      funext t; congr 1; norm_num
    rw [hneg] at h1; exact h1
  have hL_eq : ∀ O : Op d q Λ, ckgLHeis D O = -(sNeg * ckgParent D (sPos * O * sPos) * sNeg) := fun O => by
    have hP_def : ckgParent D (sPos * O * sPos) = -(sPos * ckgLHeis D (sNeg * (sPos * O * sPos) * sNeg) * sPos) := rfl
    rw [hP_def]
    have hc1 : sNeg * (sPos * O * sPos) * sNeg = O := by
      calc sNeg * (sPos * O * sPos) * sNeg = (sNeg * sPos) * O * (sPos * sNeg) := by simp only [Matrix.mul_assoc]
        _ = O := by rw [hinv_LR, hinv_RL, Matrix.one_mul, Matrix.mul_one]
    rw [hc1, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    calc ckgLHeis D O = 1 * ckgLHeis D O * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (sNeg * sPos) * ckgLHeis D O * (sPos * sNeg) := by rw [hinv_LR, hinv_RL]
      _ = sNeg * (sPos * ckgLHeis D O * sPos) * sNeg := by simp only [Matrix.mul_assoc]
  intro O
  rw [hL_eq Oᴴ, hL_eq O]
  rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hsNeg_h.eq, Matrix.mul_assoc]
  have hM : (sPos * O * sPos)ᴴ = sPos * Oᴴ * sPos := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hsPos_h.eq, Matrix.mul_assoc]
  have hP := ckgParent_preservesHermitian hD (sPos * O * sPos)
  rw [hM] at hP
  rw [hP]

lemma evolveHeis_preservesHermitian {d q : ℕ} {Λ : Finset (Site d)} {D : Op d q Λ}
    (hD : D.IsHermitian) (t : ℝ) : PreservesHermitian (expSuperOp (ckgLHeis D) t) := by
  intro O
  let F : Op d q Λ →L[ℂ] Op d q Λ := LinearMap.toContinuousLinearMap (ckgLHeis D)
  letI : NormedAlgebra ℚ (Op d q Λ →L[ℂ] Op d q Λ) :=
    NormedAlgebra.restrictScalars ℚ ℂ (Op d q Λ →L[ℂ] Op d q Λ)
  have hF_herm : ∀ M : Op d q Λ, F (Mᴴ) = (F M)ᴴ := fun M => by
    change ckgLHeis D (Mᴴ) = (ckgLHeis D M)ᴴ
    exact ckgLHeis_preservesHermitian hD M
  have hpow_herm : ∀ (n : ℕ) (M : Op d q Λ), (((t : ℂ) • F) ^ n) (Mᴴ) = ((((t : ℂ) • F) ^ n) M)ᴴ := by
    intro n; induction n with
    | zero => intro M; rfl
    | succ n ih =>
      intro M
      rw [pow_succ']
      change ((t : ℂ) • F) ((((t : ℂ) • F) ^ n) (Mᴴ)) = (((t : ℂ) • F) ((((t : ℂ) • F) ^ n) M))ᴴ
      rw [ih M]
      change (t : ℂ) • F (((((t : ℂ) • F) ^ n) M)ᴴ) = ((t : ℂ) • F ((((t : ℂ) • F) ^ n) M))ᴴ
      rw [hF_herm, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  let starCLM : Op d q Λ →L[ℝ] Op d q Λ :=
    LinearMap.mkContinuous
      { toFun := Matrix.conjTranspose
        map_add' := Matrix.conjTranspose_add
        map_smul' := fun r A => by ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul] } 1
      fun A => by rw [one_mul]; exact (opNorm_conjTranspose A).le
  let evalCLM : Op d q Λ → ((Op d q Λ →L[ℂ] Op d q Λ) →L[ℝ] Op d q Λ) := fun X =>
    LinearMap.mkContinuous
      { toFun := fun A => A X
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } (opNorm X)
      fun A => by rw [mul_comm]; exact ContinuousLinearMap.le_opNorm A X
  have hsumm : Summable (fun n : ℕ => ((n.factorial : ℂ)⁻¹ • (((t : ℂ) • F) ^ n))) :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) ((t : ℂ) • F)
  have hexp_eq : NormedSpace.exp ((t : ℂ) • F) =
      ∑' n : ℕ, ((n.factorial : ℂ)⁻¹ • (((t : ℂ) • F) ^ n)) :=
    congr_fun (NormedSpace.exp_eq_tsum (𝕂 := ℂ)) ((t : ℂ) • F)
  change (NormedSpace.exp ((t : ℂ) • F)) (Oᴴ) = ((NormedSpace.exp ((t : ℂ) • F)) O)ᴴ
  rw [hexp_eq]
  change (evalCLM (Oᴴ)) (∑' n : ℕ, _) = starCLM ((evalCLM O) (∑' n : ℕ, _))
  rw [(evalCLM (Oᴴ)).map_tsum hsumm, (evalCLM O).map_tsum hsumm,
    starCLM.map_tsum ((evalCLM O).summable hsumm)]
  congr 1; funext n
  change ((n.factorial : ℂ)⁻¹ • (((t : ℂ) • F) ^ n)) (Oᴴ) =
    (((n.factorial : ℂ)⁻¹ • (((t : ℂ) • F) ^ n)) O)ᴴ
  change ((n.factorial : ℂ)⁻¹) • ((((t : ℂ) • F) ^ n) (Oᴴ)) =
    (((n.factorial : ℂ)⁻¹) • ((((t : ℂ) • F) ^ n) O))ᴴ
  rw [hpow_herm n O, Matrix.conjTranspose_smul, Complex.star_def, map_inv₀, Complex.conj_natCast]

/-- Poisson equation `ckgLHeis D (∫_{t ≥ 0} evolveHeis D t X) = -X` whenever `t ↦ evolveHeis D t X`
is integrable on `[0, ∞)` and tends to `0` as `t → ∞`. -/
lemma ckgLHeis_poisson_integral {d q : ℕ} {Λ : Finset (Site d)} (D X : Op d q Λ)
    (hint : MeasureTheory.IntegrableOn (fun t : ℝ => evolveHeis D t X) (Set.Ici (0 : ℝ)))
    (htend : Filter.Tendsto (fun T : ℝ => evolveHeis D T X) Filter.atTop (nhds 0)) :
    ckgLHeis D (∫ t in Set.Ici (0 : ℝ), evolveHeis D t X) = -X := by
  let Lclm : Op d q Λ →L[ℂ] Op d q Λ := LinearMap.toContinuousLinearMap (ckgLHeis D)
  have hcomm : ckgLHeis D (∫ t in Set.Ici (0 : ℝ), evolveHeis D t X) =
      ∫ t in Set.Ici (0 : ℝ), ckgLHeis D (evolveHeis D t X) :=
    (Lclm.integral_comp_comm hint).symm
  rw [hcomm]
  have hintL_Ici : MeasureTheory.IntegrableOn (fun t : ℝ => ckgLHeis D (evolveHeis D t X)) (Set.Ici (0 : ℝ)) :=
    Lclm.integrable_comp hint
  have hintL : MeasureTheory.IntegrableOn (fun t : ℝ => ckgLHeis D (evolveHeis D t X)) (Set.Ioi (0 : ℝ)) :=
    hintL_Ici.mono_set Set.Ioi_subset_Ici_self
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
  have hlim1 : Filter.Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, ckgLHeis D (evolveHeis D t X))
      Filter.atTop (nhds (∫ t in Set.Ioi (0 : ℝ), ckgLHeis D (evolveHeis D t X))) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hintL Filter.tendsto_id
  have hftc : ∀ T : ℝ, ∫ t in (0 : ℝ)..T, ckgLHeis D (evolveHeis D t X) = evolveHeis D T X - X := fun T => by
    have hcont : Continuous (fun t : ℝ => ckgLHeis D (evolveHeis D t X)) :=
      Lclm.continuous.comp ((expSuperOp_hasDerivAt (ckgLHeis D) · X) |> fun h =>
        continuous_iff_continuousAt.mpr fun t => (h t).continuousAt)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := T)
      (fun t _ => expSuperOp_hasDerivAt (ckgLHeis D) t X) (hcont.intervalIntegrable 0 T)
    simpa [evolveHeis, expSuperOp_zero] using h
  have hlim2 : Filter.Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, ckgLHeis D (evolveHeis D t X))
      Filter.atTop (nhds (-X)) := by
    simp_rw [hftc]
    simpa using htend.sub tendsto_const_nhds
  exact tendsto_nhds_unique hlim1 hlim2

/-! #### `seqTwirl` helper lemmas and Lieb–Robinson tail bounds -/

lemma twirlOp_singleton_preservesHermitian {d q : ℕ} {Λ : Finset (Site d)} {x : Site d} (hx : x ∈ Λ)
    (M : Op d q Λ) : (twirlOp ({x} : Finset (Site d)) M)ᴴ = twirlOp ({x} : Finset (Site d)) Mᴴ := by
  rw [twirlOp_singleton_eq_pauli_avg hx, twirlOp_singleton_eq_pauli_avg hx]
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have hsc : star ((((4 : ℂ) ^ q)⁻¹)) = ((4 : ℂ) ^ q)⁻¹ := by simp
  rw [hsc]
  congr 1
  apply Finset.sum_congr rfl; intro u _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (onSitePauli_isHermitian hx u).eq,
    Matrix.mul_assoc]

lemma seqTwirl_conjTranspose {d q : ℕ} {Λ : Finset (Site d)} :
    ∀ (xs : List (Site d)) (_hxs : ∀ x ∈ xs, x ∈ Λ) (M : Op d q Λ),
      (seqTwirl xs M)ᴴ = seqTwirl xs Mᴴ
  | [], _, _ => rfl
  | x :: xs, hxs, M => by
    have hx : x ∈ Λ := hxs x (List.mem_cons_self ..)
    have hxs' : ∀ z ∈ xs, z ∈ Λ := fun z hz => hxs z (List.mem_cons_of_mem x hz)
    dsimp only [seqTwirl]
    rw [twirlOp_singleton_preservesHermitian hx, seqTwirl_conjTranspose xs hxs' M]

lemma seqTwirl_add {d q : ℕ} {Λ : Finset (Site d)} :
    ∀ (xs : List (Site d)) (_hxs : ∀ x ∈ xs, x ∈ Λ) (A B : Op d q Λ),
      seqTwirl xs (A + B) = seqTwirl xs A + seqTwirl xs B
  | [], _, _, _ => rfl
  | x :: xs, hxs, A, B => by
    have hx : x ∈ Λ := hxs x (List.mem_cons_self ..)
    have hxs' : ∀ z ∈ xs, z ∈ Λ := fun z hz => hxs z (List.mem_cons_of_mem x hz)
    dsimp only [seqTwirl]
    rw [seqTwirl_add xs hxs' A B, twirlOp_singleton_eq_pauli_avg hx,
      twirlOp_singleton_eq_pauli_avg hx, twirlOp_singleton_eq_pauli_avg hx, ← smul_add,
      ← Finset.sum_add_distrib]
    congr 1; apply Finset.sum_congr rfl; intro u _
    rw [Matrix.mul_add, Matrix.add_mul]

lemma seqTwirl_smul {d q : ℕ} {Λ : Finset (Site d)} :
    ∀ (xs : List (Site d)) (_hxs : ∀ x ∈ xs, x ∈ Λ) (c : ℂ) (A : Op d q Λ),
      seqTwirl xs (c • A) = c • seqTwirl xs A
  | [], _, _, _ => rfl
  | x :: xs, hxs, c, A => by
    have hx : x ∈ Λ := hxs x (List.mem_cons_self ..)
    have hxs' : ∀ z ∈ xs, z ∈ Λ := fun z hz => hxs z (List.mem_cons_of_mem x hz)
    dsimp only [seqTwirl]
    rw [seqTwirl_smul xs hxs' c A, twirlOp_singleton_eq_pauli_avg hx,
      twirlOp_singleton_eq_pauli_avg hx]
    rw [smul_comm]
    congr 1
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl; intro u _
    simp [Matrix.mul_smul, Matrix.smul_mul]

lemma seqTwirl_sub {d q : ℕ} {Λ : Finset (Site d)} (xs : List (Site d))
    (hxs : ∀ x ∈ xs, x ∈ Λ) (A B : Op d q Λ) :
    seqTwirl xs (A - B) = seqTwirl xs A - seqTwirl xs B := by
  rw [sub_eq_add_neg, seqTwirl_add xs hxs, sub_eq_add_neg]
  congr 1; simpa using seqTwirl_smul xs hxs (-1 : ℂ) B

lemma seqTwirl_continuousOn {d q : ℕ} {Λ : Finset (Site d)} (xs : List (Site d))
    (hxs : ∀ x ∈ xs, x ∈ Λ) {M : ℝ → Op d q Λ} {S : Set ℝ} (hM : ContinuousOn M S) :
    ContinuousOn (fun s => seqTwirl xs (M s)) S := by
  let L : Op d q Λ →L[ℂ] Op d q Λ :=
    ({ toFun := seqTwirl xs
       map_add' := seqTwirl_add xs hxs
       map_smul' := seqTwirl_smul xs hxs } : Op d q Λ →ₗ[ℂ] Op d q Λ).toContinuousLinearMap
  exact L.continuous.comp_continuousOn hM

lemma seqTwirl_fixes_embedOp {d q : ℕ} {B Λ : Finset (Site d)} (hB : B ⊆ Λ) :
    ∀ (xs : List (Site d)) (_hxs : ∀ x ∈ xs, x ∈ Λ) (_hdisj : ∀ x ∈ xs, x ∉ B) (M₀ : Op d q B),
      seqTwirl xs (embedOp hB M₀) = embedOp hB M₀
  | [], _, _, _ => rfl
  | x :: xs, hxs, hdisj, M₀ => by
    have hx : x ∈ Λ := hxs x (List.mem_cons_self ..)
    have hxs' : ∀ z ∈ xs, z ∈ Λ := fun z hz => hxs z (List.mem_cons_of_mem x hz)
    have hxB : x ∉ B := hdisj x (List.mem_cons_self ..)
    have hdisj' : ∀ z ∈ xs, z ∉ B := fun z hz => hdisj z (List.mem_cons_of_mem x hz)
    dsimp only [seqTwirl]
    rw [seqTwirl_fixes_embedOp hB xs hxs' hdisj' M₀, twirlOp_singleton_eq_pauli_avg hx]
    have hterm : ∀ u : Fin (4 ^ q),
        onSitePauli hx u * embedOp hB M₀ * onSitePauli hx u = embedOp hB M₀ := fun u => by
      have hcomm : onSitePauli hx u * embedOp hB M₀ = embedOp hB M₀ * onSitePauli hx u := by
        rw [onSitePauli_eq_embedOp hx u]
        exact embedOp_comm_of_disjoint (Finset.singleton_subset_iff.mpr hx) hB
          (Finset.disjoint_singleton_left.mpr hxB) (pauliAtSingleton x u) M₀
      rw [hcomm, Matrix.mul_assoc, onSitePauli_mul_self hx u, Matrix.mul_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have h1 : (((4 : ℂ) ^ q)⁻¹) * ((4 ^ q : ℕ) : ℂ) = 1 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel₀ (pow_ne_zero q (by norm_num))]
    rw [h1, one_smul]

lemma opNorm_sub_seqTwirl_le_two {d q : ℕ} {Λ : Finset (Site d)}
    (xs : List (Site d)) (hxs : ∀ x ∈ xs, x ∈ Λ) (M : Op d q Λ) :
    opNorm (M - seqTwirl xs M) ≤ 2 * opNorm M := by
  calc opNorm (M - seqTwirl xs M) ≤ opNorm M + opNorm (seqTwirl xs M) := opNorm_sub_le _ _
    _ ≤ opNorm M + opNorm M := add_le_add le_rfl (opNorm_seqTwirl_le xs hxs M)
    _ = 2 * opNorm M := by ring

lemma opNorm_sub_seqTwirl_le_two_mul {d q : ℕ} {B Λ : Finset (Site d)} (hB : B ⊆ Λ)
    (M : Op d q Λ) (M₀ : Op d q B) :
    opNorm (M - seqTwirl (Λ \ B).toList M) ≤ 2 * opNorm (M - embedOp hB M₀) := by
  let xs := (Λ \ B).toList
  have hxs : ∀ x ∈ xs, x ∈ Λ := fun x hx => (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).1
  have hdisj : ∀ x ∈ xs, x ∉ B := fun x hx => (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).2
  have hfix := seqTwirl_fixes_embedOp hB xs hxs hdisj M₀
  have hsplit : M - seqTwirl xs M = (M - embedOp hB M₀) - seqTwirl xs (M - embedOp hB M₀) := by
    rw [seqTwirl_sub xs hxs, hfix]; abel
  rw [hsplit]
  calc opNorm _ ≤ opNorm (M - embedOp hB M₀) + opNorm (seqTwirl xs (M - embedOp hB M₀)) := opNorm_sub_le _ _
    _ ≤ opNorm (M - embedOp hB M₀) + opNorm (M - embedOp hB M₀) :=
        add_le_add le_rfl (opNorm_seqTwirl_le xs hxs _)
    _ = 2 * opNorm (M - embedOp hB M₀) := by ring

/-! #### Lieb–Robinson localization for `alphaConj`, `adFunc sechFn`, `adFunc gEffFn`, `adFunc wFn` -/

lemma exp_neg_half_le_rpow_inv {d : ℕ} {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℕ, Real.exp (-(c / 2) * (r : ℝ)) ≤ K * (1 + (r : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) := by
  let m : ℕ := d + 2
  let K : ℝ := (2 : ℝ) ^ m * (Nat.factorial m : ℝ) / (c / 2) ^ m + 1
  refine ⟨K, by positivity, fun r => ?_⟩
  by_cases hr : r = 0
  · subst hr; simp only [Nat.cast_zero, mul_zero, Real.exp_zero, add_zero, Real.one_rpow, mul_one]
    dsimp only [K]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m * (Nat.factorial m : ℝ) / (c / 2) ^ m by positivity]
  · have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
    have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
    have h1r : (1 + (r : ℝ)) ^ m ≤ (2 : ℝ) ^ m * (r : ℝ) ^ m := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) m
    have htaylor : ((c / 2) * (r : ℝ)) ^ m / (Nat.factorial m : ℝ) ≤ Real.exp ((c / 2) * (r : ℝ)) := by
      have hu : 0 ≤ (c / 2) * (r : ℝ) := by positivity
      exact le_trans (Finset.single_le_sum (fun j _ => div_nonneg (pow_nonneg hu j) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self m))) (Real.sum_le_exp_of_nonneg hu (m + 1))
    have hexp : Real.exp (-(c / 2) * (r : ℝ)) ≤ (Nat.factorial m : ℝ) / ((c / 2) ^ m * (r : ℝ) ^ m) := by
      rw [show -(c / 2) * (r : ℝ) = -((c / 2) * (r : ℝ)) by ring, Real.exp_neg]
      have hinv := inv_anti₀ (by positivity) htaylor
      rwa [inv_div, mul_pow] at hinv
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc Real.exp (-(c / 2) * (r : ℝ)) * (1 + (r : ℝ)) ^ m
        ≤ ((Nat.factorial m : ℝ) / ((c / 2) ^ m * (r : ℝ) ^ m)) * ((2 : ℝ) ^ m * (r : ℝ) ^ m) :=
          mul_le_mul hexp h1r (by positivity) (by positivity)
      _ = (2 : ℝ) ^ m * (Nat.factorial m : ℝ) / (c / 2) ^ m := by
          have hrn : (r : ℝ) ^ m ≠ 0 := (pow_pos hr_pos m).ne'
          have hcn : (c / 2) ^ m ≠ 0 := (pow_pos (by positivity) m).ne'
          field_simp [hrn, hcn]
      _ ≤ K := by dsimp only [K]; linarith

/-- Uniform Lieb–Robinson `seqTwirl` tail bound for `alphaConj (inducedHam I A) (i v) (embedOp _ O)`. -/
theorem lr_twirl_tail_of_alphaConj {d q r₀ : ℕ} {J : ℝ} (LR : PropagationFacts d q r₀ J) :
    ∃ C_lr_tail : ℝ, 0 < C_lr_tail ∧
      ∀ (I : Interaction d q r₀ J) (A : Finset (Site d)) (z : Site d)
        (R₁ R₂ : ℕ), R₁ ≤ R₂ →
        ∀ (O : Op d q (ball A z R₁)) (v : ℝ),
          let D := inducedHam I A
          let Oe := alphaConj D (Complex.I * (v : ℂ)) (embedOp (Finset.filter_subset _ _) O)
          opNorm (Oe - seqTwirl (A \ ball A z R₂).toList Oe) ≤
            C_lr_tail * ((2 * R₁ + 1) ^ d : ℝ) * opNorm O *
              Real.exp (LR.v_lr * |v| - (LR.c_lr / 2) * ((R₂ - R₁ : ℕ) : ℝ)) := by
  obtain ⟨S_lat, hS_lat, hlat⟩ := proof_core_lattice_and_coloring.2.2.2.2.2 d
  obtain ⟨K_exp, hK_exp, hexp_rpow⟩ := exp_neg_half_le_rpow_inv (d := d) LR.hc_lr
  refine ⟨LR.C_lr * K_exp * S_lat, mul_pos (mul_pos LR.hC_lr hK_exp) hS_lat, ?_⟩
  intro I A z R₁ R₂ hR O v D Oe
  let xs := (A \ ball A z R₂).toList
  have hnodup : xs.Nodup := Finset.nodup_toList _
  have hxs : ∀ y ∈ xs, y ∈ A := fun y hy => (Finset.mem_sdiff.mp (Finset.mem_toList.mp hy)).1
  have htoFin : xs.toFinset = A \ ball A z R₂ := by ext y; simp [xs]
  have htw := opNorm_sub_seqTwirl_le xs hnodup hxs Oe
  refine le_trans htw ?_
  have hterm : ∀ y : { y // y ∈ xs.toFinset },
      ((4 : ℝ) ^ q)⁻¹ * ∑ u : Fin (4 ^ q),
        opNorm (Oe * onSitePauli (hxs y.1 (List.mem_toFinset.mp y.2)) u -
          onSitePauli (hxs y.1 (List.mem_toFinset.mp y.2)) u * Oe) ≤
      LR.C_lr * opNorm O * ∑ w ∈ ball A z R₁,
        Real.exp (LR.v_lr * |v| - LR.c_lr * (l1Dist w y.1 : ℝ)) := fun y => by
    have hyA : y.1 ∈ A := hxs y.1 (List.mem_toFinset.mp y.2)
    have havg : ∀ u : Fin (4 ^ q),
        opNorm (Oe * onSitePauli hyA u - onSitePauli hyA u * Oe) ≤
        LR.C_lr * opNorm O * ∑ w ∈ ball A z R₁,
          Real.exp (LR.v_lr * |v| - LR.c_lr * (l1Dist w y.1 : ℝ)) := fun u => by
      rw [onSitePauli_eq_embedOp hyA u]
      exact LR.hamiltonian_lr_comm I A (ball A z R₁) (Finset.filter_subset _ _) O y.1 hyA
        (pauliAtSingleton y.1 u) v (pauliAtSingleton_isUnitaryMat y.1 u)
    calc ((4 : ℝ) ^ q)⁻¹ * ∑ u : Fin (4 ^ q),
            opNorm (Oe * onSitePauli hyA u - onSitePauli hyA u * Oe)
        ≤ ((4 : ℝ) ^ q)⁻¹ * ∑ _u : Fin (4 ^ q),
            (LR.C_lr * opNorm O * ∑ w ∈ ball A z R₁,
              Real.exp (LR.v_lr * |v| - LR.c_lr * (l1Dist w y.1 : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => havg u) (by positivity)
      _ = LR.C_lr * opNorm O * ∑ w ∈ ball A z R₁,
            Real.exp (LR.v_lr * |v| - LR.c_lr * (l1Dist w y.1 : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
          have h1 : ((4 : ℝ) ^ q)⁻¹ * ((4 ^ q : ℕ) : ℝ) = 1 := by
            rw [Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel₀ (by positivity)]
          rw [h1, one_mul]
  refine le_trans (Finset.sum_le_sum fun y _ => hterm y) ?_
  rw [Finset.sum_attach (s := xs.toFinset)
    (f := fun y => LR.C_lr * opNorm O * ∑ w ∈ ball A z R₁,
      Real.exp (LR.v_lr * |v| - LR.c_lr * (l1Dist w y : ℝ)))]
  rw [htoFin, ← Finset.mul_sum, Finset.sum_comm]
  have hinner_bd : ∀ w ∈ ball A z R₁,
      ∑ y ∈ A \ ball A z R₂, Real.exp (LR.v_lr * |v| - LR.c_lr * (l1Dist w y : ℝ)) ≤
        K_exp * S_lat * Real.exp (LR.v_lr * |v| - (LR.c_lr / 2) * ((R₂ - R₁ : ℕ) : ℝ)) := by
    intro w hw
    have hwR₁ : l1Dist w z ≤ R₁ := by
      rw [(proof_core_lattice_and_coloring.1 d w z z).2.1]
      exact (Finset.mem_filter.mp hw).2
    have hle_each : ∀ y ∈ A \ ball A z R₂,
        Real.exp (LR.v_lr * |v| - LR.c_lr * (l1Dist w y : ℝ)) ≤
          Real.exp (LR.v_lr * |v| - (LR.c_lr / 2) * ((R₂ - R₁ : ℕ) : ℝ)) *
            (K_exp * (1 + (l1Dist y w : ℝ)) ^ (-((d + 2 : ℕ) : ℝ))) := fun y hy => by
      have hyA : y ∈ A := (Finset.mem_sdiff.mp hy).1
      have hy_out : R₂ < l1Dist y z := by
        have hnot := (Finset.mem_sdiff.mp hy).2
        by_contra hle; push Not at hle
        rw [(proof_core_lattice_and_coloring.1 d y z z).2.1] at hle
        exact hnot (Finset.mem_filter.mpr ⟨hyA, hle⟩)
      have htri := (proof_core_lattice_and_coloring.1 d y w z).2.2.1
      have hsym := (proof_core_lattice_and_coloring.1 d w y z).2.1
      have hdist_ge : R₂ - R₁ ≤ l1Dist w y := by omega
      have hdist_geR : ((R₂ - R₁ : ℕ) : ℝ) ≤ (l1Dist w y : ℝ) := by exact_mod_cast hdist_ge
      have hsplit : Real.exp (LR.v_lr * |v| - LR.c_lr * (l1Dist w y : ℝ)) =
          Real.exp (LR.v_lr * |v| - (LR.c_lr / 2) * (l1Dist w y : ℝ)) *
            Real.exp (-(LR.c_lr / 2) * (l1Dist w y : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit]
      have h1 : Real.exp (LR.v_lr * |v| - (LR.c_lr / 2) * (l1Dist w y : ℝ)) ≤
          Real.exp (LR.v_lr * |v| - (LR.c_lr / 2) * ((R₂ - R₁ : ℕ) : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith [LR.hc_lr])
      have h2 := hexp_rpow (l1Dist w y)
      rw [hsym] at h2 ⊢
      exact mul_le_mul (by rwa [← hsym]) h2 (Real.exp_pos _).le (Real.exp_pos _).le
    calc ∑ y ∈ A \ ball A z R₂, Real.exp (LR.v_lr * |v| - LR.c_lr * (l1Dist w y : ℝ))
        ≤ ∑ y ∈ A \ ball A z R₂,
            Real.exp (LR.v_lr * |v| - (LR.c_lr / 2) * ((R₂ - R₁ : ℕ) : ℝ)) *
              (K_exp * (1 + (l1Dist y w : ℝ)) ^ (-((d + 2 : ℕ) : ℝ))) :=
          Finset.sum_le_sum hle_each
      _ ≤ ∑ y ∈ A,
            Real.exp (LR.v_lr * |v| - (LR.c_lr / 2) * ((R₂ - R₁ : ℕ) : ℝ)) *
              (K_exp * (1 + (l1Dist y w : ℝ)) ^ (-((d + 2 : ℕ) : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => by positivity
      _ = Real.exp (LR.v_lr * |v| - (LR.c_lr / 2) * ((R₂ - R₁ : ℕ) : ℝ)) *
            (K_exp * ∑ y ∈ A, (1 + (l1Dist y w : ℝ)) ^ (-((d + 2 : ℕ) : ℝ))) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ Real.exp (LR.v_lr * |v| - (LR.c_lr / 2) * ((R₂ - R₁ : ℕ) : ℝ)) * (K_exp * S_lat) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hlat A w) hK_exp.le) (Real.exp_pos _).le
      _ = K_exp * S_lat * Real.exp (LR.v_lr * |v| - (LR.c_lr / 2) * ((R₂ - R₁ : ℕ) : ℝ)) := by ring
  have hcard : ((ball A z R₁).card : ℝ) ≤ ((2 * R₁ + 1) ^ d : ℝ) := by
    exact_mod_cast proof_core_lattice_and_coloring.2.2.1 d A z R₁
  calc LR.C_lr * opNorm O * ∑ w ∈ ball A z R₁,
          ∑ y ∈ A \ ball A z R₂, Real.exp (LR.v_lr * |v| - LR.c_lr * (l1Dist w y : ℝ))
      ≤ LR.C_lr * opNorm O * ∑ _w ∈ ball A z R₁,
          (K_exp * S_lat * Real.exp (LR.v_lr * |v| - (LR.c_lr / 2) * ((R₂ - R₁ : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner_bd) (mul_nonneg LR.hC_lr.le (opNorm_nonneg O))
    _ = LR.C_lr * opNorm O * ((ball A z R₁).card : ℝ) *
          (K_exp * S_lat * Real.exp (LR.v_lr * |v| - (LR.c_lr / 2) * ((R₂ - R₁ : ℕ) : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ LR.C_lr * opNorm O * ((2 * R₁ + 1) ^ d : ℝ) *
          (K_exp * S_lat * Real.exp (LR.v_lr * |v| - (LR.c_lr / 2) * ((R₂ - R₁ : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcard (mul_nonneg LR.hC_lr.le (opNorm_nonneg O))) (by positivity)
    _ = LR.C_lr * K_exp * S_lat * ((2 * R₁ + 1) ^ d : ℝ) * opNorm O *
          Real.exp (LR.v_lr * |v| - (LR.c_lr / 2) * ((R₂ - R₁ : ℕ) : ℝ)) := by ring

/-- Helper: exponential tail integral `∫_{t > T} exp(-α t) dt = α⁻¹ exp(-α T)` for `α > 0`. -/
lemma integral_exp_neg_mul_Ioi {α T : ℝ} (hα : 0 < α) :
    ∫ t in Set.Ioi T, Real.exp (-α * t) = α⁻¹ * Real.exp (-α * T) := by
  have h1 := integral_exp_mul_Ioi (a := -α) (by linarith) T
  rw [h1]
  have hne : α ≠ 0 := hα.ne'
  field_simp [hne]

set_option maxHeartbeats 600000 in
/-- Uniform exponential tail for `adFunc (inducedHam I A) sechFn (embedOp _ O)` via `lr_twirl_tail_of_alphaConj`. -/
theorem opNorm_sub_seqTwirl_adFunc_sech {d q r₀ : ℕ} {J : ℝ}
    (LR : PropagationFacts d q r₀ J) (FA : HyperbolicFourierFacts) :
    ∃ C_s c_s : ℝ, 0 < C_s ∧ 0 < c_s ∧
      ∀ (I : Interaction d q r₀ J) (A : Finset (Site d)) (z : Site d)
        (R₁ R₂ : ℕ), R₁ ≤ R₂ →
        ∀ (O : Op d q (ball A z R₁)),
          let D := inducedHam I A
          let M := adFunc D sechFn (embedOp (Finset.filter_subset _ _) O)
          opNorm (M - seqTwirl (A \ ball A z R₂).toList M) ≤
            C_s * ((2 * R₁ + 1) ^ d : ℝ) * opNorm O * Real.exp (-c_s * ((R₂ - R₁ : ℕ) : ℝ)) := by
  have hclr := LR.hc_lr; have hvlr := LR.hv_lr
  obtain ⟨C_lr_tail, hClrt, hlr⟩ := lr_twirl_tail_of_alphaConj LR
  let c_s : ℝ := min (LR.c_lr / 4) (2 * Real.pi * (LR.c_lr / (4 * LR.v_lr)))
  have hc_s : 0 < c_s := lt_min (by positivity) (by positivity)
  let C_s : ℝ := C_lr_tail + 16 / (2 * Real.pi)
  refine ⟨C_s, c_s, by positivity, hc_s, ?_⟩
  intro I A z R₁ R₂ hR O D M
  have hD : D.IsHermitian := inducedHam_isHermitian I A
  let xs := (A \ ball A z R₂).toList
  have hxs : ∀ y ∈ xs, y ∈ A := fun y hy => (Finset.mem_sdiff.mp (Finset.mem_toList.mp hy)).1
  let L_sub : Op d q A →L[ℂ] Op d q A :=
    ({ toFun := fun X => X - seqTwirl xs X
       map_add' := fun X Y => by rw [seqTwirl_add xs hxs]; abel
       map_smul' := fun c X => by rw [seqTwirl_smul xs hxs, smul_sub]; rfl } :
      Op d q A →ₗ[ℂ] Op d q A).toContinuousLinearMap
  have hint : MeasureTheory.Integrable (fun v : ℝ =>
      (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) •
        alphaConj D (Complex.I * (v : ℂ)) (embedOp (Finset.filter_subset _ _) O)) := by
    have hcont : Continuous (fun v : ℝ =>
        (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) •
          alphaConj D (Complex.I * (v : ℂ)) (embedOp (Finset.filter_subset _ _) O)) := by
      have h1 : Continuous (fun v : ℝ => (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).inv₀
          (fun v => (Real.cosh_pos _).ne'))
      exact h1.smul (continuous_alphaConj_imag D _)
    refine (integrable_inv_cosh_two_pi.mul_const (opNorm O)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
    exact mul_le_mul_of_nonneg_left
      (le_trans (opNorm_alphaConj_imag_le hD v _) (opNorm_embedOp_le _ O))
      (inv_nonneg.mpr (Real.cosh_pos _).le)
  have hL_eval : ∀ X : Op d q A, L_sub X = X - seqTwirl xs X := fun X => by
    simp only [L_sub, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  have hM_sub : M - seqTwirl xs M =
      (2 : ℂ) • ∫ v : ℝ, (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) •
        (alphaConj D (Complex.I * (v : ℂ)) (embedOp (Finset.filter_subset _ _) O) -
          seqTwirl xs (alphaConj D (Complex.I * (v : ℂ)) (embedOp (Finset.filter_subset _ _) O))) := by
    rw [← hL_eval M]
    dsimp only [M]
    rw [adFunc_sech_eq_integral FA hD, map_smul, ← L_sub.integral_comp_comm hint]
    congr 2; funext v; rw [map_smul, hL_eval]
  rw [hM_sub, opNorm_smul]
  have h2C : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2C]
  let T : ℝ := (LR.c_lr / (4 * LR.v_lr)) * ((R₂ - R₁ : ℕ) : ℝ)
  have hT_nn : 0 ≤ T := by positivity
  let tail2 : ℝ → ℝ := ({ v : ℝ | T < |v| }).indicator (fun v => 2 * Real.exp (-(2 * Real.pi) * |v|) * (2 * opNorm O))
  have htail2_int : MeasureTheory.Integrable tail2 := by
    have hpos : MeasureTheory.IntegrableOn (fun v : ℝ => 2 * Real.exp (-(2 * Real.pi) * v)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) 0).const_mul 2
    have hneg : MeasureTheory.IntegrableOn (fun v : ℝ => 2 * Real.exp (2 * Real.pi * v)) (Set.Iic 0) :=
      (integrableOn_exp_mul_Iic (by linarith [Real.pi_pos]) 0).const_mul 2
    have hall : MeasureTheory.Integrable (fun v : ℝ => 2 * Real.exp (-(2 * Real.pi) * |v|) * (2 * opNorm O)) := by
      have h1 : MeasureTheory.Integrable (fun v : ℝ => 2 * Real.exp (-(2 * Real.pi) * |v|)) := by
        rw [← MeasureTheory.integrableOn_univ, ← Set.Iic_union_Ioi]
        exact (hneg.congr_fun (fun v hv => by rw [abs_of_nonpos hv]; ring_nf) measurableSet_Iic).union
          (hpos.congr_fun (fun v hv => by rw [abs_of_pos hv]) measurableSet_Ioi)
      exact h1.mul_const _
    have hmeas : MeasurableSet { v : ℝ | T < |v| } :=
      (isOpen_lt continuous_const continuous_abs).measurableSet
    exact hall.indicator hmeas
  let piece1 : ℝ → ℝ := fun v =>
    (Real.cosh (2 * Real.pi * v))⁻¹ *
      (C_lr_tail * ((2 * R₁ + 1) ^ d : ℝ) * opNorm O * Real.exp (-(LR.c_lr / 4) * ((R₂ - R₁ : ℕ) : ℝ)))
  have hpiece1_int : MeasureTheory.Integrable piece1 := integrable_inv_cosh_two_pi.mul_const _
  have hpt_le : ∀ v : ℝ,
      ‖(((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) •
        (alphaConj D (Complex.I * (v : ℂ)) (embedOp (Finset.filter_subset _ _) O) -
          seqTwirl xs (alphaConj D (Complex.I * (v : ℂ)) (embedOp (Finset.filter_subset _ _) O)))‖ ≤
      piece1 v + tail2 v := fun v => by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
    by_cases hv : |v| ≤ T
    · have hnot : v ∉ { v : ℝ | T < |v| } := not_lt.mpr hv
      rw [show tail2 v = 0 from Set.indicator_of_notMem hnot _, add_zero]
      dsimp only [piece1]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.cosh_pos _).le)
      refine le_trans (hlr I A z R₁ R₂ hR O v) ?_
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _)
        (mul_nonneg (mul_nonneg hClrt.le (by positivity)) (opNorm_nonneg O))
      have h1 : LR.v_lr * |v| ≤ (LR.c_lr / 4) * ((R₂ - R₁ : ℕ) : ℝ) := by
        calc LR.v_lr * |v| ≤ LR.v_lr * T := mul_le_mul_of_nonneg_left hv LR.hv_lr.le
          _ = (LR.c_lr / 4) * ((R₂ - R₁ : ℕ) : ℝ) := by
            dsimp only [T]; have hvne : LR.v_lr ≠ 0 := LR.hv_lr.ne'; field_simp [hvne]
      linarith
    · have hmem : v ∈ { v : ℝ | T < |v| } := not_le.mp hv
      rw [show tail2 v = 2 * Real.exp (-(2 * Real.pi) * |v|) * (2 * opNorm O) from Set.indicator_of_mem hmem _]
      have hcosh : (Real.cosh (2 * Real.pi * v))⁻¹ ≤ 2 * Real.exp (-(2 * Real.pi) * |v|) := by
        have h1 := inv_anti₀ (by positivity) (cosh_two_pi_ge_exp v)
        have heq : ((1 / 2 : ℝ) * Real.exp (2 * Real.pi * |v|))⁻¹ = 2 * Real.exp (-(2 * Real.pi) * |v|) := by
          rw [mul_inv, inv_div, div_one, ← Real.exp_neg]; congr 2; ring
        rwa [heq] at h1
      have htriv : opNorm (alphaConj D (Complex.I * (v : ℂ)) (embedOp (Finset.filter_subset _ _) O) -
            seqTwirl xs (alphaConj D (Complex.I * (v : ℂ)) (embedOp (Finset.filter_subset _ _) O))) ≤
          2 * opNorm O :=
        le_trans (opNorm_sub_seqTwirl_le_two xs hxs _)
          (mul_le_mul_of_nonneg_left (le_trans (opNorm_alphaConj_imag_le hD v _) (opNorm_embedOp_le _ O)) zero_le_two)
      have hp1_nn : 0 ≤ piece1 v := mul_nonneg (inv_nonneg.mpr (Real.cosh_pos _).le)
        (mul_nonneg (mul_nonneg (by positivity) (opNorm_nonneg O)) (Real.exp_pos _).le)
      exact le_trans (mul_le_mul hcosh htriv (opNorm_nonneg _) (by positivity)) (le_add_of_nonneg_left hp1_nn)
  have hint_norm : MeasureTheory.Integrable (fun v : ℝ =>
      ‖(((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) •
        (alphaConj D (Complex.I * (v : ℂ)) (embedOp (Finset.filter_subset _ _) O) -
          seqTwirl xs (alphaConj D (Complex.I * (v : ℂ)) (embedOp (Finset.filter_subset _ _) O)))‖) :=
    (L_sub.integrable_comp hint).norm.congr (Filter.Eventually.of_forall fun v => by dsimp only; rw [map_smul, hL_eval])
  have hint_tot := le_trans (MeasureTheory.norm_integral_le_integral_norm _)
    (MeasureTheory.integral_mono hint_norm (hpiece1_int.add htail2_int) hpt_le)
  have h1_int_val : 2 * ∫ v : ℝ, (Real.cosh (2 * Real.pi * v))⁻¹ = 1 := by
    have h0 := FA.sech_fourier_integral 0
    simp only [zero_div, Real.cosh_zero, inv_one, zero_mul, Real.cos_zero, mul_one] at h0
    exact h0.symm
  have htail2_bd : ∫ v : ℝ, tail2 v ≤ (8 / (2 * Real.pi)) * opNorm O * Real.exp (-(2 * Real.pi) * T) := by
    have hsplit : (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 := Set.Iic_union_Ioi.symm
    have h_u : ∫ v in Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ), tail2 v =
        (∫ v in Set.Iic (0 : ℝ), tail2 v) + ∫ v in Set.Ioi (0 : ℝ), tail2 v :=
      MeasureTheory.setIntegral_union (Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h1 h2)
        measurableSet_Ioi htail2_int.integrableOn htail2_int.integrableOn
    rw [← MeasureTheory.setIntegral_univ, hsplit, h_u]
    have hneg_eq : ∫ v in Set.Iic (0 : ℝ), tail2 v = ∫ v in Set.Ioi (0 : ℝ), tail2 v := by
      rw [MeasureTheory.integral_Iic_eq_integral_Iio, ← MeasureTheory.integral_indicator measurableSet_Iio,
        ← MeasureTheory.integral_indicator measurableSet_Ioi]
      rw [← MeasureTheory.integral_neg_eq_self (fun x : ℝ => (Set.Iio (0 : ℝ)).indicator tail2 x) MeasureTheory.volume]
      congr 1; funext x
      by_cases hx : 0 < x
      · have hnx : -x ∈ Set.Iio (0 : ℝ) := by simp [hx]
        rw [Set.indicator_of_mem hnx, Set.indicator_of_mem (Set.mem_Ioi.mpr hx)]
        dsimp only [tail2]
        by_cases hT : T < |x|
        · have hTn : -x ∈ { v : ℝ | T < |v| } := by simpa using hT
          rw [Set.indicator_of_mem hTn, Set.indicator_of_mem (show x ∈ { v : ℝ | T < |v| } from hT)]; simp
        · have hTn : -x ∉ { v : ℝ | T < |v| } := by simpa using hT
          rw [Set.indicator_of_notMem hTn, Set.indicator_of_notMem (show x ∉ { v : ℝ | T < |v| } from hT)]
      · have hnx : -x ∉ Set.Iio (0 : ℝ) := by simp; linarith
        rw [Set.indicator_of_notMem hnx, Set.indicator_of_notMem (show x ∉ Set.Ioi (0 : ℝ) from hx)]
    rw [hneg_eq]
    have hIoi_eq : ∫ v in Set.Ioi (0 : ℝ), tail2 v =
        (4 * opNorm O) * ∫ v in Set.Ioi T, Real.exp (-(2 * Real.pi) * v) := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_indicator measurableSet_Ioi, ← MeasureTheory.integral_const_mul]
      congr 1; funext v
      by_cases hv : T < v
      · have hv0 : 0 < v := lt_of_le_of_lt hT_nn hv
        have hmem : v ∈ { v : ℝ | T < |v| } := by change T < |v|; rwa [abs_of_pos hv0]
        rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hv0), Set.indicator_of_mem (Set.mem_Ioi.mpr hv)]
        dsimp only [tail2]; rw [Set.indicator_of_mem hmem, abs_of_pos hv0]; ring
      · rw [Set.indicator_of_notMem (show v ∉ Set.Ioi T from hv), mul_zero]
        by_cases hv0 : 0 < v
        · have hnot : v ∉ { v : ℝ | T < |v| } := by change ¬ T < |v|; rwa [abs_of_pos hv0]
          rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hv0)]; exact Set.indicator_of_notMem hnot _
        · rw [Set.indicator_of_notMem (show v ∉ Set.Ioi (0 : ℝ) from hv0)]
    rw [hIoi_eq, integral_exp_neg_mul_Ioi (by positivity : 0 < 2 * Real.pi)]
    have hle : (4 * opNorm O) * ((2 * Real.pi)⁻¹ * Real.exp (-(2 * Real.pi) * T)) +
        (4 * opNorm O) * ((2 * Real.pi)⁻¹ * Real.exp (-(2 * Real.pi) * T)) =
        (8 / (2 * Real.pi)) * opNorm O * Real.exp (-(2 * Real.pi) * T) := by ring
    linarith
  change _ ≤ ∫ x : ℝ, piece1 x + tail2 x at hint_tot
  rw [MeasureTheory.integral_add hpiece1_int htail2_int] at hint_tot
  dsimp only [piece1] at hint_tot
  rw [MeasureTheory.integral_mul_const] at hint_tot
  have hexp1 : Real.exp (-(LR.c_lr / 4) * ((R₂ - R₁ : ℕ) : ℝ)) ≤ Real.exp (-c_s * ((R₂ - R₁ : ℕ) : ℝ)) :=
    Real.exp_le_exp.mpr (by
      have hc1 : c_s ≤ LR.c_lr / 4 := min_le_left _ _
      nlinarith [Nat.cast_nonneg (α := ℝ) (R₂ - R₁)])
  have hexp2 : Real.exp (-(2 * Real.pi) * T) ≤ Real.exp (-c_s * ((R₂ - R₁ : ℕ) : ℝ)) :=
    Real.exp_le_exp.mpr (by
      have hc2 : c_s ≤ 2 * Real.pi * (LR.c_lr / (4 * LR.v_lr)) := min_le_right _ _
      dsimp only [T]
      nlinarith [Nat.cast_nonneg (α := ℝ) (R₂ - R₁)])
  have h1_le_pow : (1 : ℝ) ≤ ((2 * R₁ + 1) ^ d : ℝ) := by
    exact_mod_cast Nat.one_le_pow d (2 * R₁ + 1) (by omega)
  calc 2 * opNorm (∫ v : ℝ, _)
      ≤ 2 * ((∫ v : ℝ, (Real.cosh (2 * Real.pi * v))⁻¹) *
          (C_lr_tail * ((2 * R₁ + 1) ^ d : ℝ) * opNorm O * Real.exp (-(LR.c_lr / 4) * ((R₂ - R₁ : ℕ) : ℝ))) +
          ∫ v : ℝ, tail2 v) := mul_le_mul_of_nonneg_left hint_tot zero_le_two
    _ = (2 * ∫ v : ℝ, (Real.cosh (2 * Real.pi * v))⁻¹) *
          (C_lr_tail * ((2 * R₁ + 1) ^ d : ℝ) * opNorm O * Real.exp (-(LR.c_lr / 4) * ((R₂ - R₁ : ℕ) : ℝ))) +
          2 * ∫ v : ℝ, tail2 v := by ring
    _ ≤ 1 * (C_lr_tail * ((2 * R₁ + 1) ^ d : ℝ) * opNorm O * Real.exp (-c_s * ((R₂ - R₁ : ℕ) : ℝ))) +
          2 * ((8 / (2 * Real.pi)) * opNorm O * Real.exp (-c_s * ((R₂ - R₁ : ℕ) : ℝ))) := by
        rw [h1_int_val]
        apply add_le_add
        · rw [one_mul, one_mul]
          exact mul_le_mul_of_nonneg_left hexp1 (mul_nonneg (mul_nonneg hClrt.le (by positivity)) (opNorm_nonneg O))
        · refine mul_le_mul_of_nonneg_left (le_trans htail2_bd ?_) zero_le_two
          exact mul_le_mul_of_nonneg_left hexp2 (mul_nonneg (by positivity) (opNorm_nonneg O))
    _ ≤ C_lr_tail * ((2 * R₁ + 1) ^ d : ℝ) * opNorm O * Real.exp (-c_s * ((R₂ - R₁ : ℕ) : ℝ)) +
          (16 / (2 * Real.pi)) * ((2 * R₁ + 1) ^ d : ℝ) * opNorm O * Real.exp (-c_s * ((R₂ - R₁ : ℕ) : ℝ)) := by
        rw [one_mul]; apply add_le_add le_rfl
        have hnn : 0 ≤ (16 / (2 * Real.pi)) * opNorm O * Real.exp (-c_s * ((R₂ - R₁ : ℕ) : ℝ)) := by
          exact mul_nonneg (mul_nonneg (by positivity) (opNorm_nonneg O)) (Real.exp_pos _).le
        calc 2 * ((8 / (2 * Real.pi)) * opNorm O * Real.exp (-c_s * ((R₂ - R₁ : ℕ) : ℝ)))
            = 1 * ((16 / (2 * Real.pi)) * opNorm O * Real.exp (-c_s * ((R₂ - R₁ : ℕ) : ℝ))) := by ring
          _ ≤ ((2 * R₁ + 1) ^ d : ℝ) * ((16 / (2 * Real.pi)) * opNorm O * Real.exp (-c_s * ((R₂ - R₁ : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_right h1_le_pow hnn
          _ = _ := by ring
    _ = C_s * ((2 * R₁ + 1) ^ d : ℝ) * opNorm O * Real.exp (-c_s * ((R₂ - R₁ : ℕ) : ℝ)) := by
        dsimp only [C_s]; ring

lemma mul_inv_sinh_two_pi_le_exp {t : ℝ} (ht : 0 < t) :
    t * (Real.sinh (2 * Real.pi * t))⁻¹ ≤ (4 + Real.pi⁻¹ * Real.exp Real.pi) * Real.exp (-Real.pi * t) := by
  by_cases h1 : t ≤ 1
  · have hinv := inv_anti₀ (mul_pos Real.pi_pos ht) (sinh_two_pi_ge_linear ht.le)
    have hlt : t * (Real.sinh (2 * Real.pi * t))⁻¹ ≤ Real.pi⁻¹ := by
      calc t * (Real.sinh (2 * Real.pi * t))⁻¹ ≤ t * (Real.pi * t)⁻¹ := mul_le_mul_of_nonneg_left hinv ht.le
        _ = Real.pi⁻¹ := by field_simp [Real.pi_pos.ne', ht.ne']
    have hexp : 1 ≤ Real.exp Real.pi * Real.exp (-Real.pi * t) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [Real.pi_pos])
    calc t * (Real.sinh (2 * Real.pi * t))⁻¹
        ≤ Real.pi⁻¹ * 1 := by linarith
      _ ≤ Real.pi⁻¹ * (Real.exp Real.pi * Real.exp (-Real.pi * t)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (Real.pi⁻¹ * Real.exp Real.pi) * Real.exp (-Real.pi * t) := by ring
      _ ≤ (4 + Real.pi⁻¹ * Real.exp Real.pi) * Real.exp (-Real.pi * t) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  · have ht1 : 1 ≤ t := le_of_lt (not_le.mp h1)
    have hsh := lt_of_lt_of_le (by positivity) (sinh_two_pi_ge_exp ht1)
    have hinv : (Real.sinh (2 * Real.pi * t))⁻¹ ≤ 4 * Real.exp (-(2 * Real.pi) * t) := by
      have h' := inv_anti₀ (by positivity) (sinh_two_pi_ge_exp ht1)
      have heq : ((1 / 4 : ℝ) * Real.exp (2 * Real.pi * t))⁻¹ = 4 * Real.exp (-(2 * Real.pi) * t) := by
        rw [mul_inv, inv_div, div_one, ← Real.exp_neg]; congr 2; ring
      rwa [heq] at h'
    have ht_le : t ≤ Real.exp (Real.pi * t) := by
      have h' := Real.add_one_le_exp (Real.pi * t)
      have hpi : (1 : ℝ) ≤ Real.pi := le_of_lt (lt_trans (by norm_num) Real.pi_gt_three)
      nlinarith
    calc t * (Real.sinh (2 * Real.pi * t))⁻¹
        ≤ Real.exp (Real.pi * t) * (4 * Real.exp (-(2 * Real.pi) * t)) :=
          mul_le_mul ht_le hinv (inv_nonneg.mpr hsh.le) (Real.exp_pos _).le
      _ = 4 * Real.exp (-Real.pi * t) := by rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ (4 + Real.pi⁻¹ * Real.exp Real.pi) * Real.exp (-Real.pi * t) :=
          mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) ≤ Real.pi⁻¹ * Real.exp Real.pi by positivity]) (Real.exp_pos _).le

lemma mul_inv_cosh_two_pi_le_exp {v : ℝ} (hv : 0 < v) :
    v * (Real.cosh (2 * Real.pi * v))⁻¹ ≤ 2 * Real.exp (-Real.pi * v) := by
  have hge := cosh_two_pi_ge_exp v
  rw [abs_of_pos hv] at hge
  have hinv : (Real.cosh (2 * Real.pi * v))⁻¹ ≤ 2 * Real.exp (-(2 * Real.pi) * v) := by
    have h1 := inv_anti₀ (by positivity) hge
    have heq : ((1 / 2 : ℝ) * Real.exp (2 * Real.pi * v))⁻¹ = 2 * Real.exp (-(2 * Real.pi) * v) := by
      rw [mul_inv, inv_div, div_one, ← Real.exp_neg]; congr 2; ring
    rwa [heq] at h1
  have hv_le : v ≤ Real.exp (Real.pi * v) := by
    have h1 := Real.add_one_le_exp (Real.pi * v)
    have hpi : (1 : ℝ) ≤ Real.pi := le_of_lt (lt_trans (by norm_num) Real.pi_gt_three)
    nlinarith
  calc v * (Real.cosh (2 * Real.pi * v))⁻¹
      ≤ Real.exp (Real.pi * v) * (2 * Real.exp (-(2 * Real.pi) * v)) :=
        mul_le_mul hv_le hinv (inv_nonneg.mpr (Real.cosh_pos _).le) (Real.exp_pos _).le
    _ = 2 * Real.exp (-Real.pi * v) := by rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; congr 2; ring

set_option maxHeartbeats 600000 in
/-- Uniform exponential tail for `adFunc (inducedHam I A) gEffFn (embedOp _ O)`. -/
theorem opNorm_sub_seqTwirl_adFunc_gEff {d q r₀ : ℕ} {J : ℝ}
    (LR : PropagationFacts d q r₀ J) (FA : HyperbolicFourierFacts) :
    ∃ C_g c_g : ℝ, 0 < C_g ∧ 0 < c_g ∧
      ∀ (I : Interaction d q r₀ J) (A : Finset (Site d)) (z : Site d)
        (R₁ R₂ : ℕ), R₁ ≤ R₂ →
        ∀ (O : Op d q (ball A z R₁)),
          let D := inducedHam I A
          let M := adFunc D gEffFn (embedOp (Finset.filter_subset _ _) O)
          opNorm (M - seqTwirl (A \ ball A z R₂).toList M) ≤
            C_g * ((2 * R₁ + 1) ^ d : ℝ) * opNorm O * Real.exp (-c_g * ((R₂ - R₁ : ℕ) : ℝ)) := by
  have hclr := LR.hc_lr; have hvlr := LR.hv_lr
  obtain ⟨C_lr_tail, hClrt, hlr⟩ := lr_twirl_tail_of_alphaConj LR
  let c_g : ℝ := min (LR.c_lr / 4) (Real.pi * (LR.c_lr / (4 * LR.v_lr)))
  have hc_g : 0 < c_g := lt_min (by positivity) (by positivity)
  let K_sh : ℝ := 4 + Real.pi⁻¹ * Real.exp Real.pi
  let C_g : ℝ := C_lr_tail + 32 * K_sh / Real.pi
  refine ⟨C_g, c_g, by positivity, hc_g, ?_⟩
  intro I A z R₁ R₂ hR O D M
  have hD : D.IsHermitian := inducedHam_isHermitian I A
  let xs := (A \ ball A z R₂).toList
  have hxs : ∀ y ∈ xs, y ∈ A := fun y hy => (Finset.mem_sdiff.mp (Finset.mem_toList.mp hy)).1
  let L_sub : Op d q A →L[ℂ] Op d q A :=
    ({ toFun := fun X => X - seqTwirl xs X
       map_add' := fun X Y => by rw [seqTwirl_add xs hxs]; abel
       map_smul' := fun c X => by rw [seqTwirl_smul xs hxs, smul_sub]; rfl } :
      Op d q A →ₗ[ℂ] Op d q A).toContinuousLinearMap
  have hint : MeasureTheory.IntegrableOn (fun t : ℝ =>
      (((Real.sinh (2 * Real.pi * t))⁻¹ : ℝ) : ℂ) •
        ∫ u in (-t)..t, alphaConj D (Complex.I * (u : ℂ)) (embedOp (Finset.filter_subset _ _) O))
      (Set.Ioi (0 : ℝ)) := by
    have h0 : Continuous (fun t : ℝ => ∫ u in (0 : ℝ)..t, alphaConj D (Complex.I * (u : ℂ)) (embedOp (Finset.filter_subset _ _) O)) :=
      continuous_iff_continuousAt.mpr fun t =>
        (intervalIntegral.integral_hasDerivAt_right
          ((continuous_alphaConj_imag D _).intervalIntegrable (μ := MeasureTheory.volume) 0 t)
          ((continuous_alphaConj_imag D _).stronglyMeasurableAtFilter MeasureTheory.volume (nhds t))
          (continuous_alphaConj_imag D _).continuousAt).continuousAt
    have hcont_inner : Continuous (fun t : ℝ => ∫ u in (-t)..t, alphaConj D (Complex.I * (u : ℂ)) (embedOp (Finset.filter_subset _ _) O)) := by
      have heq : (fun t : ℝ => ∫ u in (-t)..t, alphaConj D (Complex.I * (u : ℂ)) (embedOp (Finset.filter_subset _ _) O)) =
          fun t => (∫ u in (0 : ℝ)..t, alphaConj D (Complex.I * (u : ℂ)) (embedOp (Finset.filter_subset _ _) O)) -
            (∫ u in (0 : ℝ)..(-t), alphaConj D (Complex.I * (u : ℂ)) (embedOp (Finset.filter_subset _ _) O)) := by
        funext t
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          ((continuous_alphaConj_imag D (embedOp (Finset.filter_subset _ _) O)).intervalIntegrable (μ := MeasureTheory.volume) (-t) 0)
          ((continuous_alphaConj_imag D (embedOp (Finset.filter_subset _ _) O)).intervalIntegrable (μ := MeasureTheory.volume) 0 t)
        rw [intervalIntegral.integral_symm 0 (-t)] at h1
        simpa [sub_eq_add_neg, add_comm] using h1.symm
      rw [heq]; exact h0.sub (h0.comp continuous_neg)
    have h1 : ContinuousOn (fun t : ℝ => (((Real.sinh (2 * Real.pi * t))⁻¹ : ℝ) : ℂ)) (Set.Ioi 0) :=
      Complex.continuous_ofReal.continuousOn.comp
        (ContinuousOn.inv₀ (by fun_prop) fun t ht =>
          (lt_of_lt_of_le (mul_pos Real.pi_pos ht) (sinh_two_pi_ge_linear (le_of_lt ht))).ne')
        (fun _ _ => Set.mem_univ _)
    refine (integrableOn_mul_inv_sinh_two_pi.mul_const (2 * opNorm O)).mono'
      ((h1.smul hcont_inner.continuousOn).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hsh := lt_of_lt_of_le (mul_pos Real.pi_pos ht0) (sinh_two_pi_ge_linear ht0.le)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsh)]
    have hinner : ‖∫ u in (-t)..t, alphaConj D (Complex.I * (u : ℂ)) (embedOp (Finset.filter_subset _ _) O)‖ ≤ 2 * t * opNorm O := by
      have h' := intervalIntegral.norm_integral_le_of_norm_le_const (a := -t) (b := t)
        (f := fun u => alphaConj D (Complex.I * (u : ℂ)) (embedOp (Finset.filter_subset _ _) O))
        (C := opNorm O) fun u _ => le_trans (opNorm_alphaConj_imag_le hD u _) (opNorm_embedOp_le _ O)
      have habs : |t - -t| = 2 * t := by rw [show t - -t = 2 * t by ring, abs_of_pos (by linarith)]
      rw [habs] at h'; linarith
    calc (Real.sinh (2 * Real.pi * t))⁻¹ * ‖∫ u in (-t)..t, _‖
        ≤ (Real.sinh (2 * Real.pi * t))⁻¹ * (2 * t * opNorm O) := mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr hsh.le)
      _ = t * (Real.sinh (2 * Real.pi * t))⁻¹ * (2 * opNorm O) := by ring
  have hL_eval : ∀ X : Op d q A, L_sub X = X - seqTwirl xs X := fun X => by
    simp only [L_sub, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  have hM_sub : M - seqTwirl xs M =
      (8 : ℂ) • ∫ t in Set.Ioi (0 : ℝ), (((Real.sinh (2 * Real.pi * t))⁻¹ : ℝ) : ℂ) •
        ∫ u in (-t)..t, (alphaConj D (Complex.I * (u : ℂ)) (embedOp (Finset.filter_subset _ _) O) -
          seqTwirl xs (alphaConj D (Complex.I * (u : ℂ)) (embedOp (Finset.filter_subset _ _) O))) := by
    rw [← hL_eval M]
    dsimp only [M]
    rw [adFunc_gEff_eq_integral FA hD, map_smul, ← L_sub.integral_comp_comm hint]
    congr 2; funext t
    rw [map_smul, ← L_sub.intervalIntegral_comp_comm ((continuous_alphaConj_imag D _).intervalIntegrable (-t) t)]
    simp_rw [hL_eval]
  rw [hM_sub, opNorm_smul]
  have h8C : ‖(8 : ℂ)‖ = 8 := by norm_num
  rw [h8C]
  let T : ℝ := (LR.c_lr / (4 * LR.v_lr)) * ((R₂ - R₁ : ℕ) : ℝ)
  have hT_nn : 0 ≤ T := by positivity
  let tail2 : ℝ → ℝ := ({ t : ℝ | T < t }).indicator (fun t => K_sh * Real.exp (-Real.pi * t) * (4 * opNorm O))
  have htail2_int : MeasureTheory.IntegrableOn tail2 (Set.Ioi (0 : ℝ)) := by
    have hdom : MeasureTheory.IntegrableOn (fun t : ℝ => K_sh * Real.exp (-Real.pi * t) * (4 * opNorm O)) (Set.Ioi (0 : ℝ)) :=
      ((integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) 0).const_mul K_sh).mul_const (4 * opNorm O)
    exact hdom.indicator (isOpen_lt continuous_const continuous_id).measurableSet
  let dom : ℝ → ℝ := fun t =>
    t * (Real.sinh (2 * Real.pi * t))⁻¹ *
      (2 * C_lr_tail * ((2 * R₁ + 1) ^ d : ℝ) * opNorm O * Real.exp (-(LR.c_lr / 4) * ((R₂ - R₁ : ℕ) : ℝ))) +
    tail2 t
  have hdom_int : MeasureTheory.IntegrableOn dom (Set.Ioi (0 : ℝ)) :=
    (integrableOn_mul_inv_sinh_two_pi.mul_const _).add htail2_int
  have hint_norm : MeasureTheory.IntegrableOn (fun t : ℝ =>
      ‖(((Real.sinh (2 * Real.pi * t))⁻¹ : ℝ) : ℂ) •
        ∫ u in (-t)..t, (alphaConj D (Complex.I * (u : ℂ)) (embedOp (Finset.filter_subset _ _) O) -
          seqTwirl xs (alphaConj D (Complex.I * (u : ℂ)) (embedOp (Finset.filter_subset _ _) O)))‖)
      (Set.Ioi (0 : ℝ)) := by
    refine (L_sub.integrable_comp hint).norm.congr (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [map_smul, ← L_sub.intervalIntegral_comp_comm ((continuous_alphaConj_imag D _).intervalIntegrable (-t) t)]
    simp_rw [hL_eval]
  have hpt_le : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
      ‖(((Real.sinh (2 * Real.pi * t))⁻¹ : ℝ) : ℂ) •
        ∫ u in (-t)..t, (alphaConj D (Complex.I * (u : ℂ)) (embedOp (Finset.filter_subset _ _) O) -
          seqTwirl xs (alphaConj D (Complex.I * (u : ℂ)) (embedOp (Finset.filter_subset _ _) O)))‖ ≤ dom t := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hsh := lt_of_lt_of_le (mul_pos Real.pi_pos ht0) (sinh_two_pi_ge_linear ht0.le)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsh)]
    dsimp only [dom]
    by_cases htT : t ≤ T
    · have hnot : t ∉ { t : ℝ | T < t } := not_lt.mpr htT
      rw [show tail2 t = 0 from Set.indicator_of_notMem hnot _, add_zero]
      have hinner : ‖∫ u in (-t)..t, (alphaConj D (Complex.I * (u : ℂ)) (embedOp (Finset.filter_subset _ _) O) -
            seqTwirl xs (alphaConj D (Complex.I * (u : ℂ)) (embedOp (Finset.filter_subset _ _) O)))‖ ≤
          2 * t * (C_lr_tail * ((2 * R₁ + 1) ^ d : ℝ) * opNorm O * Real.exp (-(LR.c_lr / 4) * ((R₂ - R₁ : ℕ) : ℝ))) := by
        have h' := intervalIntegral.norm_integral_le_of_norm_le_const (a := -t) (b := t)
          (f := fun u => alphaConj D (Complex.I * (u : ℂ)) (embedOp (Finset.filter_subset _ _) O) -
            seqTwirl xs (alphaConj D (Complex.I * (u : ℂ)) (embedOp (Finset.filter_subset _ _) O)))
          (C := C_lr_tail * ((2 * R₁ + 1) ^ d : ℝ) * opNorm O * Real.exp (-(LR.c_lr / 4) * ((R₂ - R₁ : ℕ) : ℝ)))
          fun u hu => by
            have hu_abs : |u| ≤ t := by
              rw [Set.uIoc_of_le (by linarith : -t ≤ t)] at hu
              exact abs_le.mpr ⟨le_of_lt hu.1, hu.2⟩
            refine le_trans (hlr I A z R₁ R₂ hR O u) ?_
            apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _)
              (mul_nonneg (mul_nonneg hClrt.le (by positivity)) (opNorm_nonneg O))
            have hv1 : LR.v_lr * |u| ≤ (LR.c_lr / 4) * ((R₂ - R₁ : ℕ) : ℝ) := by
              calc LR.v_lr * |u| ≤ LR.v_lr * T := mul_le_mul_of_nonneg_left (le_trans hu_abs htT) LR.hv_lr.le
                _ = (LR.c_lr / 4) * ((R₂ - R₁ : ℕ) : ℝ) := by
                  dsimp only [T]; have hvne : LR.v_lr ≠ 0 := LR.hv_lr.ne'; field_simp [hvne]
            linarith
        have habs : |t - -t| = 2 * t := by rw [show t - -t = 2 * t by ring, abs_of_pos (by linarith)]
        rw [habs] at h'; linarith
      calc (Real.sinh (2 * Real.pi * t))⁻¹ * ‖∫ u in (-t)..t, _‖
          ≤ (Real.sinh (2 * Real.pi * t))⁻¹ *
              (2 * t * (C_lr_tail * ((2 * R₁ + 1) ^ d : ℝ) * opNorm O * Real.exp (-(LR.c_lr / 4) * ((R₂ - R₁ : ℕ) : ℝ)))) :=
            mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr hsh.le)
        _ = t * (Real.sinh (2 * Real.pi * t))⁻¹ *
              (2 * C_lr_tail * ((2 * R₁ + 1) ^ d : ℝ) * opNorm O * Real.exp (-(LR.c_lr / 4) * ((R₂ - R₁ : ℕ) : ℝ))) := by ring
    · have hmem : t ∈ { t : ℝ | T < t } := not_le.mp htT
      rw [show tail2 t = K_sh * Real.exp (-Real.pi * t) * (4 * opNorm O) from Set.indicator_of_mem hmem _]
      have hinner : ‖∫ u in (-t)..t, (alphaConj D (Complex.I * (u : ℂ)) (embedOp (Finset.filter_subset _ _) O) -
            seqTwirl xs (alphaConj D (Complex.I * (u : ℂ)) (embedOp (Finset.filter_subset _ _) O)))‖ ≤
          4 * t * opNorm O := by
        have h' := intervalIntegral.norm_integral_le_of_norm_le_const (a := -t) (b := t)
          (f := fun u => alphaConj D (Complex.I * (u : ℂ)) (embedOp (Finset.filter_subset _ _) O) -
            seqTwirl xs (alphaConj D (Complex.I * (u : ℂ)) (embedOp (Finset.filter_subset _ _) O)))
          (C := 2 * opNorm O) fun u _ =>
            le_trans (opNorm_sub_seqTwirl_le_two xs hxs _)
              (mul_le_mul_of_nonneg_left (le_trans (opNorm_alphaConj_imag_le hD u _) (opNorm_embedOp_le _ O)) zero_le_two)
        have habs : |t - -t| = 2 * t := by rw [show t - -t = 2 * t by ring, abs_of_pos (by linarith)]
        rw [habs] at h'; linarith
      have hbd2 : (Real.sinh (2 * Real.pi * t))⁻¹ * (4 * t * opNorm O) ≤
          K_sh * Real.exp (-Real.pi * t) * (4 * opNorm O) := by
        have h' := mul_inv_sinh_two_pi_le_exp ht0
        calc (Real.sinh (2 * Real.pi * t))⁻¹ * (4 * t * opNorm O)
            = (t * (Real.sinh (2 * Real.pi * t))⁻¹) * (4 * opNorm O) := by ring
          _ ≤ (K_sh * Real.exp (-Real.pi * t)) * (4 * opNorm O) :=
              mul_le_mul_of_nonneg_right h' (mul_nonneg (by norm_num) (opNorm_nonneg O))
      refine le_trans (mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr hsh.le))
        (le_trans hbd2 (le_add_of_nonneg_left ?_))
      exact mul_nonneg (mul_nonneg ht0.le (inv_nonneg.mpr hsh.le))
        (mul_nonneg (mul_nonneg (by positivity) (opNorm_nonneg O)) (Real.exp_pos _).le)
  have hle_int := le_trans (MeasureTheory.norm_integral_le_integral_norm _)
    (MeasureTheory.integral_mono_ae hint_norm hdom_int hpt_le)
  rw [MeasureTheory.integral_add (integrableOn_mul_inv_sinh_two_pi.mul_const _) htail2_int,
    MeasureTheory.integral_mul_const] at hle_int
  have htail2_eval : ∫ t in Set.Ioi (0 : ℝ), tail2 t = (4 * K_sh / Real.pi) * opNorm O * Real.exp (-Real.pi * T) := by
    have h1 : ∫ t in Set.Ioi (0 : ℝ), tail2 t = (4 * K_sh * opNorm O) * ∫ t in Set.Ioi T, Real.exp (-Real.pi * t) := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_indicator measurableSet_Ioi, ← MeasureTheory.integral_const_mul]
      congr 1; funext t
      by_cases ht : T < t
      · have ht0 : 0 < t := lt_of_le_of_lt hT_nn ht
        rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht0), Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]
        dsimp only [tail2]; rw [Set.indicator_of_mem (show t ∈ { t : ℝ | T < t } from ht)]; ring
      · rw [Set.indicator_of_notMem (show ¬ t ∈ Set.Ioi T from ht), mul_zero]
        by_cases ht0 : 0 < t
        · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht0)]; exact Set.indicator_of_notMem ht _
        · rw [Set.indicator_of_notMem (show ¬ t ∈ Set.Ioi (0 : ℝ) from ht0)]
    rw [h1, integral_exp_neg_mul_Ioi Real.pi_pos]; ring
  have hexp1 : Real.exp (-(LR.c_lr / 4) * ((R₂ - R₁ : ℕ) : ℝ)) ≤ Real.exp (-c_g * ((R₂ - R₁ : ℕ) : ℝ)) :=
    Real.exp_le_exp.mpr (by have := min_le_left (LR.c_lr / 4) (Real.pi * (LR.c_lr / (4 * LR.v_lr))); nlinarith [Nat.cast_nonneg (α := ℝ) (R₂ - R₁)])
  have hexp2 : Real.exp (-Real.pi * T) ≤ Real.exp (-c_g * ((R₂ - R₁ : ℕ) : ℝ)) :=
    Real.exp_le_exp.mpr (by have := min_le_right (LR.c_lr / 4) (Real.pi * (LR.c_lr / (4 * LR.v_lr))); dsimp only [T]; nlinarith [Nat.cast_nonneg (α := ℝ) (R₂ - R₁)])
  have h1_le_pow : (1 : ℝ) ≤ ((2 * R₁ + 1) ^ d : ℝ) := by
    exact_mod_cast Nat.one_le_pow d (2 * R₁ + 1) (by omega)
  have h16 := sixteen_integral_t_div_sinh_eq_one FA
  rw [htail2_eval] at hle_int
  calc 8 * opNorm (∫ t in Set.Ioi (0 : ℝ), _)
      ≤ 8 * ((∫ t in Set.Ioi (0 : ℝ), t * (Real.sinh (2 * Real.pi * t))⁻¹) *
          (2 * C_lr_tail * ((2 * R₁ + 1) ^ d : ℝ) * opNorm O * Real.exp (-(LR.c_lr / 4) * ((R₂ - R₁ : ℕ) : ℝ))) +
          (4 * K_sh / Real.pi) * opNorm O * Real.exp (-Real.pi * T)) :=
        mul_le_mul_of_nonneg_left hle_int (by norm_num)
    _ = (16 * ∫ t in Set.Ioi (0 : ℝ), t * (Real.sinh (2 * Real.pi * t))⁻¹) *
          (C_lr_tail * ((2 * R₁ + 1) ^ d : ℝ) * opNorm O * Real.exp (-(LR.c_lr / 4) * ((R₂ - R₁ : ℕ) : ℝ))) +
          (32 * K_sh / Real.pi) * opNorm O * Real.exp (-Real.pi * T) := by ring
    _ ≤ 1 * (C_lr_tail * ((2 * R₁ + 1) ^ d : ℝ) * opNorm O * Real.exp (-c_g * ((R₂ - R₁ : ℕ) : ℝ))) +
          (32 * K_sh / Real.pi) * ((2 * R₁ + 1) ^ d : ℝ) * opNorm O * Real.exp (-c_g * ((R₂ - R₁ : ℕ) : ℝ)) := by
        rw [h16]
        apply add_le_add
        · rw [one_mul, one_mul]
          exact mul_le_mul_of_nonneg_left hexp1 (mul_nonneg (mul_nonneg hClrt.le (by positivity)) (opNorm_nonneg O))
        · have hnn : 0 ≤ (32 * K_sh / Real.pi) * opNorm O * Real.exp (-c_g * ((R₂ - R₁ : ℕ) : ℝ)) :=
            mul_nonneg (mul_nonneg (by positivity) (opNorm_nonneg O)) (Real.exp_pos _).le
          calc (32 * K_sh / Real.pi) * opNorm O * Real.exp (-Real.pi * T)
              ≤ (32 * K_sh / Real.pi) * opNorm O * Real.exp (-c_g * ((R₂ - R₁ : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hexp2 (mul_nonneg (by positivity) (opNorm_nonneg O))
            _ = 1 * ((32 * K_sh / Real.pi) * opNorm O * Real.exp (-c_g * ((R₂ - R₁ : ℕ) : ℝ))) := by ring
            _ ≤ ((2 * R₁ + 1) ^ d : ℝ) * ((32 * K_sh / Real.pi) * opNorm O * Real.exp (-c_g * ((R₂ - R₁ : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_right h1_le_pow hnn
            _ = _ := by ring
    _ = C_g * ((2 * R₁ + 1) ^ d : ℝ) * opNorm O * Real.exp (-c_g * ((R₂ - R₁ : ℕ) : ℝ)) := by
        dsimp only [C_g]; ring

set_option maxHeartbeats 600000 in
/-- Uniform exponential tail for `adFunc (inducedHam I A) wFn (embedOp _ O)`. -/
theorem opNorm_sub_seqTwirl_adFunc_wFn {d q r₀ : ℕ} {J : ℝ}
    (LR : PropagationFacts d q r₀ J) (FA : HyperbolicFourierFacts) :
    ∃ C_w c_w : ℝ, 0 < C_w ∧ 0 < c_w ∧
      ∀ (I : Interaction d q r₀ J) (A : Finset (Site d)) (z : Site d)
        (R₁ R₂ : ℕ), R₁ ≤ R₂ →
        ∀ (O : Op d q (ball A z R₁)),
          let D := inducedHam I A
          let M := adFunc D wFn (embedOp (Finset.filter_subset _ _) O)
          opNorm (M - seqTwirl (A \ ball A z R₂).toList M) ≤
            C_w * ((2 * R₁ + 1) ^ d : ℝ) * opNorm O * Real.exp (-c_w * ((R₂ - R₁ : ℕ) : ℝ)) := by
  have hclr := LR.hc_lr; have hvlr := LR.hv_lr
  obtain ⟨C_lr_tail, hClrt, hlr⟩ := lr_twirl_tail_of_alphaConj LR
  let c_w : ℝ := min (LR.c_lr / 4) (Real.pi * (LR.c_lr / (4 * LR.v_lr)))
  have hc_w : 0 < c_w := lt_min (by positivity) (by positivity)
  let I_w : ℝ := ∫ v in Set.Ioi (0 : ℝ), v * (Real.cosh (2 * Real.pi * v))⁻¹
  have hIw_nn : 0 ≤ I_w := MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun v hv =>
    mul_nonneg (le_of_lt hv) (inv_nonneg.mpr (Real.cosh_pos _).le)
  let C_w : ℝ := 4 * I_w * C_lr_tail + 16 / Real.pi + 1
  refine ⟨C_w, c_w, by positivity, hc_w, ?_⟩
  intro I A z R₁ R₂ hR O D M
  have hD : D.IsHermitian := inducedHam_isHermitian I A
  let xs := (A \ ball A z R₂).toList
  have hxs : ∀ y ∈ xs, y ∈ A := fun y hy => (Finset.mem_sdiff.mp (Finset.mem_toList.mp hy)).1
  let L_sub : Op d q A →L[ℂ] Op d q A :=
    ({ toFun := fun X => X - seqTwirl xs X
       map_add' := fun X Y => by rw [seqTwirl_add xs hxs]; abel
       map_smul' := fun c X => by rw [seqTwirl_smul xs hxs, smul_sub]; rfl } :
      Op d q A →ₗ[ℂ] Op d q A).toContinuousLinearMap
  let subFn : ℝ → Op d q A := fun u =>
    alphaConj D (Complex.I * (u : ℂ)) (embedOp (Finset.filter_subset _ _) O) -
      alphaConj D (-(Complex.I * (u : ℂ))) (embedOp (Finset.filter_subset _ _) O)
  have hcont_sub : Continuous subFn := by
    have ha := continuous_alphaConj_imag D (embedOp (Finset.filter_subset _ _) O)
    have hb : Continuous (fun u : ℝ => alphaConj D (-(Complex.I * (u : ℂ))) (embedOp (Finset.filter_subset _ _) O)) := by
      have heq : (fun u : ℝ => alphaConj D (-(Complex.I * (u : ℂ))) (embedOp (Finset.filter_subset _ _) O)) =
          fun u => alphaConj D (Complex.I * ((-u : ℝ) : ℂ)) (embedOp (Finset.filter_subset _ _) O) := by
        funext u; congr 1; push_cast; ring
      rw [heq]; exact ha.comp continuous_neg
    exact ha.sub hb
  have hint : MeasureTheory.IntegrableOn (fun v : ℝ =>
      (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) • ∫ u in (0 : ℝ)..v, subFn u) (Set.Ioi (0 : ℝ)) := by
    have hcont_inner : Continuous (fun v : ℝ => ∫ u in (0 : ℝ)..v, subFn u) :=
      continuous_iff_continuousAt.mpr fun v =>
        (intervalIntegral.integral_hasDerivAt_right
          (hcont_sub.intervalIntegrable 0 v)
          (hcont_sub.stronglyMeasurableAtFilter _ _) hcont_sub.continuousAt).continuousAt
    have h1 : Continuous (fun v : ℝ => (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).inv₀
        (fun v => (Real.cosh_pos _).ne'))
    refine (integrableOn_mul_inv_cosh_two_pi.mul_const (2 * opNorm O)).mono' (h1.smul hcont_inner).aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with v hv
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
    have hinner : ‖∫ u in (0 : ℝ)..v, subFn u‖ ≤ v * (2 * opNorm O) := by
      have h' := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := v)
        (f := subFn) (C := 2 * opNorm O) fun u _ => by
          dsimp only [subFn]
          have hneg : alphaConj D (-(Complex.I * (u : ℂ))) (embedOp (Finset.filter_subset _ _) O) =
              alphaConj D (Complex.I * ((-u : ℝ) : ℂ)) (embedOp (Finset.filter_subset _ _) O) := by
            congr 1; push_cast; ring
          rw [hneg]
          calc opNorm _ ≤ opNorm (alphaConj D (Complex.I * (u : ℂ)) (embedOp (Finset.filter_subset _ _) O)) +
                  opNorm (alphaConj D (Complex.I * ((-u : ℝ) : ℂ)) (embedOp (Finset.filter_subset _ _) O)) := opNorm_sub_le _ _
            _ ≤ opNorm O + opNorm O := add_le_add
                (le_trans (opNorm_alphaConj_imag_le hD u _) (opNorm_embedOp_le _ O))
                (le_trans (opNorm_alphaConj_imag_le hD (-u) _) (opNorm_embedOp_le _ O))
            _ = 2 * opNorm O := by ring
      simpa [sub_zero, abs_of_pos hv, mul_comm] using h'
    calc (Real.cosh (2 * Real.pi * v))⁻¹ * ‖∫ u in (0 : ℝ)..v, subFn u‖
        ≤ (Real.cosh (2 * Real.pi * v))⁻¹ * (v * (2 * opNorm O)) := mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr (Real.cosh_pos _).le)
      _ = v * (Real.cosh (2 * Real.pi * v))⁻¹ * (2 * opNorm O) := by ring
  have hL_eval : ∀ X : Op d q A, L_sub X = X - seqTwirl xs X := fun X => by
    simp only [L_sub, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  have hM_sub : M - seqTwirl xs M =
      (2 * Complex.I) • ∫ v in Set.Ioi (0 : ℝ), (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) •
        ∫ u in (0 : ℝ)..v, (subFn u - seqTwirl xs (subFn u)) := by
    rw [← hL_eval M]
    dsimp only [M]
    rw [adFunc_wFn_eq_integral FA hD, map_smul, ← L_sub.integral_comp_comm hint]
    congr 2; funext v
    rw [map_smul, ← L_sub.intervalIntegral_comp_comm (hcont_sub.intervalIntegrable 0 v)]
    simp_rw [hL_eval]
  rw [hM_sub, opNorm_smul]
  have h2I : ‖2 * Complex.I‖ = 2 := by rw [norm_mul, Complex.norm_I, mul_one]; norm_num
  rw [h2I]
  let T : ℝ := (LR.c_lr / (4 * LR.v_lr)) * ((R₂ - R₁ : ℕ) : ℝ)
  have hT_nn : 0 ≤ T := by positivity
  let tail2 : ℝ → ℝ := ({ v : ℝ | T < v }).indicator (fun v => 2 * Real.exp (-Real.pi * v) * (4 * opNorm O))
  have htail2_int : MeasureTheory.IntegrableOn tail2 (Set.Ioi (0 : ℝ)) := by
    have hdom : MeasureTheory.IntegrableOn (fun v : ℝ => 2 * Real.exp (-Real.pi * v) * (4 * opNorm O)) (Set.Ioi (0 : ℝ)) :=
      ((integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) 0).const_mul 2).mul_const (4 * opNorm O)
    exact hdom.indicator (isOpen_lt continuous_const continuous_id).measurableSet
  let dom : ℝ → ℝ := fun v =>
    v * (Real.cosh (2 * Real.pi * v))⁻¹ *
      (2 * C_lr_tail * ((2 * R₁ + 1) ^ d : ℝ) * opNorm O * Real.exp (-(LR.c_lr / 4) * ((R₂ - R₁ : ℕ) : ℝ))) +
    tail2 v
  have hdom_int : MeasureTheory.IntegrableOn dom (Set.Ioi (0 : ℝ)) :=
    (integrableOn_mul_inv_cosh_two_pi.mul_const _).add htail2_int
  have hint_norm : MeasureTheory.IntegrableOn (fun v : ℝ =>
      ‖(((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) • ∫ u in (0 : ℝ)..v, (subFn u - seqTwirl xs (subFn u))‖)
      (Set.Ioi (0 : ℝ)) := by
    refine (L_sub.integrable_comp hint).norm.congr (Filter.Eventually.of_forall fun v => ?_)
    dsimp only
    rw [map_smul, ← L_sub.intervalIntegral_comp_comm (hcont_sub.intervalIntegrable 0 v)]
    simp_rw [hL_eval]
  have hpt_le : ∀ᵐ v ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
      ‖(((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) • ∫ u in (0 : ℝ)..v, (subFn u - seqTwirl xs (subFn u))‖ ≤ dom v := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with v hv
    have hv0 : 0 < v := hv
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
    dsimp only [dom]
    by_cases hvT : v ≤ T
    · have hnot : v ∉ { v : ℝ | T < v } := not_lt.mpr hvT
      rw [show tail2 v = 0 from Set.indicator_of_notMem hnot _, add_zero]
      have hinner : ‖∫ u in (0 : ℝ)..v, (subFn u - seqTwirl xs (subFn u))‖ ≤
          v * (2 * C_lr_tail * ((2 * R₁ + 1) ^ d : ℝ) * opNorm O * Real.exp (-(LR.c_lr / 4) * ((R₂ - R₁ : ℕ) : ℝ))) := by
        have h' := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := v)
          (f := fun u => subFn u - seqTwirl xs (subFn u))
          (C := 2 * C_lr_tail * ((2 * R₁ + 1) ^ d : ℝ) * opNorm O * Real.exp (-(LR.c_lr / 4) * ((R₂ - R₁ : ℕ) : ℝ)))
          fun u hu => by
            have hu_abs : |u| ≤ v := by
              rw [Set.uIoc_of_le hv0.le] at hu
              rw [abs_of_pos hu.1]; exact hu.2
            dsimp only [subFn]
            have hneg : alphaConj D (-(Complex.I * (u : ℂ))) (embedOp (Finset.filter_subset _ _) O) =
                alphaConj D (Complex.I * ((-u : ℝ) : ℂ)) (embedOp (Finset.filter_subset _ _) O) := by
              congr 1; push_cast; ring
            rw [hneg, seqTwirl_sub xs hxs]
            have hrew : (alphaConj D (Complex.I * (u : ℂ)) (embedOp (Finset.filter_subset _ _) O) -
                  alphaConj D (Complex.I * ((-u : ℝ) : ℂ)) (embedOp (Finset.filter_subset _ _) O)) -
                (seqTwirl xs (alphaConj D (Complex.I * (u : ℂ)) (embedOp (Finset.filter_subset _ _) O)) -
                  seqTwirl xs (alphaConj D (Complex.I * ((-u : ℝ) : ℂ)) (embedOp (Finset.filter_subset _ _) O))) =
                (alphaConj D (Complex.I * (u : ℂ)) (embedOp (Finset.filter_subset _ _) O) -
                  seqTwirl xs (alphaConj D (Complex.I * (u : ℂ)) (embedOp (Finset.filter_subset _ _) O))) -
                (alphaConj D (Complex.I * ((-u : ℝ) : ℂ)) (embedOp (Finset.filter_subset _ _) O) -
                  seqTwirl xs (alphaConj D (Complex.I * ((-u : ℝ) : ℂ)) (embedOp (Finset.filter_subset _ _) O))) := by abel
            rw [hrew]
            have h1 := hlr I A z R₁ R₂ hR O u
            have h2 := hlr I A z R₁ R₂ hR O (-u)
            rw [abs_neg] at h2
            have hexp_u : Real.exp (LR.v_lr * |u| - (LR.c_lr / 2) * ((R₂ - R₁ : ℕ) : ℝ)) ≤
                Real.exp (-(LR.c_lr / 4) * ((R₂ - R₁ : ℕ) : ℝ)) := by
              apply Real.exp_le_exp.mpr
              have hv1 : LR.v_lr * |u| ≤ (LR.c_lr / 4) * ((R₂ - R₁ : ℕ) : ℝ) := by
                calc LR.v_lr * |u| ≤ LR.v_lr * T := mul_le_mul_of_nonneg_left (le_trans hu_abs hvT) LR.hv_lr.le
                  _ = (LR.c_lr / 4) * ((R₂ - R₁ : ℕ) : ℝ) := by
                    dsimp only [T]; have hvne : LR.v_lr ≠ 0 := LR.hv_lr.ne'; field_simp [hvne]
              linarith
            have hnn := mul_nonneg (mul_nonneg hClrt.le (by positivity : (0 : ℝ) ≤ ((2 * R₁ + 1) ^ d : ℝ))) (opNorm_nonneg O)
            calc opNorm _
                ≤ opNorm (alphaConj D (Complex.I * (u : ℂ)) (embedOp (Finset.filter_subset _ _) O) -
                    seqTwirl xs (alphaConj D (Complex.I * (u : ℂ)) (embedOp (Finset.filter_subset _ _) O))) +
                  opNorm (alphaConj D (Complex.I * ((-u : ℝ) : ℂ)) (embedOp (Finset.filter_subset _ _) O) -
                    seqTwirl xs (alphaConj D (Complex.I * ((-u : ℝ) : ℂ)) (embedOp (Finset.filter_subset _ _) O))) :=
                  opNorm_sub_le _ _
              _ ≤ C_lr_tail * ((2 * R₁ + 1) ^ d : ℝ) * opNorm O * Real.exp (-(LR.c_lr / 4) * ((R₂ - R₁ : ℕ) : ℝ)) +
                  C_lr_tail * ((2 * R₁ + 1) ^ d : ℝ) * opNorm O * Real.exp (-(LR.c_lr / 4) * ((R₂ - R₁ : ℕ) : ℝ)) :=
                  add_le_add (le_trans h1 (mul_le_mul_of_nonneg_left hexp_u hnn))
                    (le_trans h2 (mul_le_mul_of_nonneg_left hexp_u hnn))
              _ = _ := by ring
        simpa [sub_zero, abs_of_pos hv0, mul_comm] using h'
      calc (Real.cosh (2 * Real.pi * v))⁻¹ * ‖∫ u in (0 : ℝ)..v, (subFn u - seqTwirl xs (subFn u))‖
          ≤ (Real.cosh (2 * Real.pi * v))⁻¹ *
              (v * (2 * C_lr_tail * ((2 * R₁ + 1) ^ d : ℝ) * opNorm O * Real.exp (-(LR.c_lr / 4) * ((R₂ - R₁ : ℕ) : ℝ)))) :=
            mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr (Real.cosh_pos _).le)
        _ = v * (Real.cosh (2 * Real.pi * v))⁻¹ *
              (2 * C_lr_tail * ((2 * R₁ + 1) ^ d : ℝ) * opNorm O * Real.exp (-(LR.c_lr / 4) * ((R₂ - R₁ : ℕ) : ℝ))) := by ring
    · have hmem : v ∈ { v : ℝ | T < v } := not_le.mp hvT
      rw [show tail2 v = 2 * Real.exp (-Real.pi * v) * (4 * opNorm O) from Set.indicator_of_mem hmem _]
      have hinner : ‖∫ u in (0 : ℝ)..v, (subFn u - seqTwirl xs (subFn u))‖ ≤ v * (4 * opNorm O) := by
        have h' := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := v)
          (f := fun u => subFn u - seqTwirl xs (subFn u)) (C := 4 * opNorm O) fun u _ => by
            dsimp only [subFn]
            have hneg : alphaConj D (-(Complex.I * (u : ℂ))) (embedOp (Finset.filter_subset _ _) O) =
                alphaConj D (Complex.I * ((-u : ℝ) : ℂ)) (embedOp (Finset.filter_subset _ _) O) := by
              congr 1; push_cast; ring
            rw [hneg]
            have hsub_le : opNorm (alphaConj D (Complex.I * (u : ℂ)) (embedOp (Finset.filter_subset _ _) O) -
                alphaConj D (Complex.I * ((-u : ℝ) : ℂ)) (embedOp (Finset.filter_subset _ _) O)) ≤ 2 * opNorm O := by
              have h1 := le_trans (opNorm_alphaConj_imag_le hD u (embedOp (Finset.filter_subset _ _) O)) (opNorm_embedOp_le _ O)
              have h2 := le_trans (opNorm_alphaConj_imag_le hD (-u) (embedOp (Finset.filter_subset _ _) O)) (opNorm_embedOp_le _ O)
              linarith [opNorm_sub_le (alphaConj D (Complex.I * (u : ℂ)) (embedOp (Finset.filter_subset _ _) O))
                (alphaConj D (Complex.I * ((-u : ℝ) : ℂ)) (embedOp (Finset.filter_subset _ _) O))]
            exact le_trans (opNorm_sub_seqTwirl_le_two xs hxs _) (by linarith)
        simpa [sub_zero, abs_of_pos hv0, mul_comm] using h'
      have hbd2 : (Real.cosh (2 * Real.pi * v))⁻¹ * (v * (4 * opNorm O)) ≤
          2 * Real.exp (-Real.pi * v) * (4 * opNorm O) := by
        calc (Real.cosh (2 * Real.pi * v))⁻¹ * (v * (4 * opNorm O))
            = (v * (Real.cosh (2 * Real.pi * v))⁻¹) * (4 * opNorm O) := by ring
          _ ≤ (2 * Real.exp (-Real.pi * v)) * (4 * opNorm O) :=
              mul_le_mul_of_nonneg_right (mul_inv_cosh_two_pi_le_exp hv0) (mul_nonneg (by norm_num) (opNorm_nonneg O))
      refine le_trans (mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr (Real.cosh_pos _).le))
        (le_trans hbd2 (le_add_of_nonneg_left ?_))
      exact mul_nonneg (mul_nonneg hv0.le (inv_nonneg.mpr (Real.cosh_pos _).le))
        (mul_nonneg (mul_nonneg (by positivity) (opNorm_nonneg O)) (Real.exp_pos _).le)
  have hle_int := le_trans (MeasureTheory.norm_integral_le_integral_norm _)
    (MeasureTheory.integral_mono_ae hint_norm hdom_int hpt_le)
  rw [MeasureTheory.integral_add (integrableOn_mul_inv_cosh_two_pi.mul_const _) htail2_int,
    MeasureTheory.integral_mul_const] at hle_int
  have htail2_eval : ∫ v in Set.Ioi (0 : ℝ), tail2 v = (8 / Real.pi) * opNorm O * Real.exp (-Real.pi * T) := by
    have h1 : ∫ v in Set.Ioi (0 : ℝ), tail2 v = (8 * opNorm O) * ∫ v in Set.Ioi T, Real.exp (-Real.pi * v) := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_indicator measurableSet_Ioi, ← MeasureTheory.integral_const_mul]
      congr 1; funext v
      by_cases hv : T < v
      · have hv0 : 0 < v := lt_of_le_of_lt hT_nn hv
        rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hv0), Set.indicator_of_mem (Set.mem_Ioi.mpr hv)]
        dsimp only [tail2]; rw [Set.indicator_of_mem (show v ∈ { v : ℝ | T < v } from hv)]; ring
      · rw [Set.indicator_of_notMem (show ¬ v ∈ Set.Ioi T from hv), mul_zero]
        by_cases hv0 : 0 < v
        · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hv0)]; exact Set.indicator_of_notMem hv _
        · rw [Set.indicator_of_notMem (show ¬ v ∈ Set.Ioi (0 : ℝ) from hv0)]
    rw [h1, integral_exp_neg_mul_Ioi Real.pi_pos]; ring
  have hexp1 : Real.exp (-(LR.c_lr / 4) * ((R₂ - R₁ : ℕ) : ℝ)) ≤ Real.exp (-c_w * ((R₂ - R₁ : ℕ) : ℝ)) :=
    Real.exp_le_exp.mpr (by have := min_le_left (LR.c_lr / 4) (Real.pi * (LR.c_lr / (4 * LR.v_lr))); nlinarith [Nat.cast_nonneg (α := ℝ) (R₂ - R₁)])
  have hexp2 : Real.exp (-Real.pi * T) ≤ Real.exp (-c_w * ((R₂ - R₁ : ℕ) : ℝ)) :=
    Real.exp_le_exp.mpr (by have := min_le_right (LR.c_lr / 4) (Real.pi * (LR.c_lr / (4 * LR.v_lr))); dsimp only [T]; nlinarith [Nat.cast_nonneg (α := ℝ) (R₂ - R₁)])
  have h1_le_pow : (1 : ℝ) ≤ ((2 * R₁ + 1) ^ d : ℝ) := by
    exact_mod_cast Nat.one_le_pow d (2 * R₁ + 1) (by omega)
  rw [htail2_eval] at hle_int
  calc 2 * opNorm (∫ v in Set.Ioi (0 : ℝ), _)
      ≤ 2 * (I_w * (2 * C_lr_tail * ((2 * R₁ + 1) ^ d : ℝ) * opNorm O * Real.exp (-(LR.c_lr / 4) * ((R₂ - R₁ : ℕ) : ℝ))) +
          (8 / Real.pi) * opNorm O * Real.exp (-Real.pi * T)) :=
        mul_le_mul_of_nonneg_left hle_int zero_le_two
    _ = (4 * I_w * C_lr_tail) * ((2 * R₁ + 1) ^ d : ℝ) * opNorm O * Real.exp (-(LR.c_lr / 4) * ((R₂ - R₁ : ℕ) : ℝ)) +
          (16 / Real.pi) * opNorm O * Real.exp (-Real.pi * T) := by ring
    _ ≤ (4 * I_w * C_lr_tail) * ((2 * R₁ + 1) ^ d : ℝ) * opNorm O * Real.exp (-c_w * ((R₂ - R₁ : ℕ) : ℝ)) +
          (16 / Real.pi) * ((2 * R₁ + 1) ^ d : ℝ) * opNorm O * Real.exp (-c_w * ((R₂ - R₁ : ℕ) : ℝ)) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hexp1 (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (opNorm_nonneg O))
        · have hnn : 0 ≤ (16 / Real.pi) * opNorm O * Real.exp (-c_w * ((R₂ - R₁ : ℕ) : ℝ)) :=
            mul_nonneg (mul_nonneg (by positivity) (opNorm_nonneg O)) (Real.exp_pos _).le
          calc (16 / Real.pi) * opNorm O * Real.exp (-Real.pi * T)
              ≤ (16 / Real.pi) * opNorm O * Real.exp (-c_w * ((R₂ - R₁ : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hexp2 (mul_nonneg (by positivity) (opNorm_nonneg O))
            _ = 1 * ((16 / Real.pi) * opNorm O * Real.exp (-c_w * ((R₂ - R₁ : ℕ) : ℝ))) := by ring
            _ ≤ ((2 * R₁ + 1) ^ d : ℝ) * ((16 / Real.pi) * opNorm O * Real.exp (-c_w * ((R₂ - R₁ : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_right h1_le_pow hnn
            _ = _ := by ring
    _ ≤ C_w * ((2 * R₁ + 1) ^ d : ℝ) * opNorm O * Real.exp (-c_w * ((R₂ - R₁ : ℕ) : ℝ)) := by
        have hnn : 0 ≤ ((2 * R₁ + 1) ^ d : ℝ) * opNorm O * Real.exp (-c_w * ((R₂ - R₁ : ℕ) : ℝ)) :=
          mul_nonneg (mul_nonneg (by positivity) (opNorm_nonneg O)) (Real.exp_pos _).le
        have hC : 4 * I_w * C_lr_tail + 16 / Real.pi ≤ C_w := by dsimp only [C_w]; linarith
        calc _ = (4 * I_w * C_lr_tail + 16 / Real.pi) * (((2 * R₁ + 1) ^ d : ℝ) * opNorm O * Real.exp (-c_w * ((R₂ - R₁ : ℕ) : ℝ))) := by ring
          _ ≤ C_w * (((2 * R₁ + 1) ^ d : ℝ) * opNorm O * Real.exp (-c_w * ((R₂ - R₁ : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_right hC hnn
          _ = _ := by ring

/-! #### Sitewise `ckgParentSite` HS norm, ball-cut bound, support, and `liftSuperOp` compatibility -/

/-- Sitewise KMS-weighted parent operator `A_x[D] = ∑_{u ≠ 0} ckgParentCoupling D (onSitePauli hx u)`. -/
noncomputable def ckgParentSite {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ)
    {x : Site d} (hx : x ∈ Λ) : SuperOp d q Λ :=
  ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
    ckgParentCoupling D (onSitePauli hx u)

lemma ckgParent_eq_sum_sites {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ) :
    ckgParent D = ∑ x ∈ Λ.attach, ckgParentSite D x.2 :=
  ckgParent_eq_sum_couplings D

lemma ckgParentSite_selfAdjoint {d q : ℕ} {Λ : Finset (Site d)} {D : Op d q Λ}
    (hD : D.IsHermitian) {x : Site d} (hx : x ∈ Λ) (X Y : Op d q Λ) :
    hsInner X (ckgParentSite D hx Y) = hsInner (ckgParentSite D hx X) Y := by
  unfold ckgParentSite
  simp only [LinearMap.sum_apply]
  have h1 : ∀ (s : Finset (Fin (4 ^ q))) (f : Fin (4 ^ q) → Op d q Λ),
      hsInner X (∑ u ∈ s, f u) = ∑ u ∈ s, hsInner X (f u) := fun s f => by
    unfold hsInner; rw [Matrix.mul_sum, Matrix.trace_sum]
  have h2 : ∀ (s : Finset (Fin (4 ^ q))) (f : Fin (4 ^ q) → Op d q Λ),
      hsInner (∑ u ∈ s, f u) Y = ∑ u ∈ s, hsInner (f u) Y := fun s f => by
    unfold hsInner; rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum]
  rw [h1, h2]
  apply Finset.sum_congr rfl; intro u _
  exact (proof_core_sitewise_ckg_stationarity_and_detailed_balance D (onSitePauli hx u)
    hD (onSitePauli_isHermitian hx u)).2.2.1 X Y

lemma continuousOn_ckgParentSite {d q : ℕ} {Λ : Finset (Site d)}
    (FA : HyperbolicFourierFacts) {D : ℝ → Op d q Λ}
    (hD : ContinuousOn D (Set.Icc (0 : ℝ) 1)) (hDh : ∀ s ∈ Set.Icc (0 : ℝ) 1, (D s).IsHermitian)
    {x : Site d} (hx : x ∈ Λ) (Y : Op d q Λ) :
    ContinuousOn (fun s => ckgParentSite (D s) hx Y) (Set.Icc (0 : ℝ) 1) := by
  haveI : Nonempty (Config d q Λ) := ⟨fun _ => ⟨0, by positivity⟩⟩
  unfold ckgParentSite
  simp only [LinearMap.sum_apply]
  exact continuousOn_finset_sum _ fun u _ =>
    continuousOn_ckgParentCoupling FA hD hDh (onSitePauli hx u) Y

/-- Polarization bound: if `T` is HS-self-adjoint and `|Re ⟨Y, T Y⟩| ≤ M ‖Y‖₂²` for all `Y`,
then `superOpHSNorm T ≤ 2 * M`. -/
lemma superOpHSNorm_le_of_selfAdjoint_quad {n : Type*} [Fintype n] [DecidableEq n]
    {T : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hsa : ∀ X Y, hsInner X (T Y) = hsInner (T X) Y)
    (hquad : ∀ Y, |Complex.re (hsInner Y (T Y))| ≤ M * (hsNorm Y) ^ 2) :
    superOpHSNorm T ≤ 2 * M := by
  refine superOpHSNorm_le_of_bound T (by linarith) fun Y => ?_
  by_cases hTY : hsNorm (T Y) = 0
  · rw [hTY]; exact mul_nonneg (by linarith) (hsNorm_nonneg_mat Y)
  have hTY_pos : 0 < hsNorm (T Y) := lt_of_le_of_ne (hsNorm_nonneg_mat _) (Ne.symm hTY)
  by_cases hY0 : hsNorm Y = 0
  · have hYe : Y = 0 := by
      ext i j
      have hsq : ∑ a : n, ∑ b : n, ‖Y a b‖ ^ 2 = 0 := by
        rw [← hsNorm_sq_eq_sum_mat, hY0]; norm_num
      have hge : ∀ a ∈ (Finset.univ : Finset n), 0 ≤ ∑ b : n, ‖Y a b‖ ^ 2 :=
        fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hi := (Finset.sum_eq_zero_iff_of_nonneg hge).mp hsq i (Finset.mem_univ i)
      have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hi j (Finset.mem_univ j)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
    rw [hYe, map_zero, hsNorm_zero, mul_zero]
  have hY_pos : 0 < hsNorm Y := lt_of_le_of_ne (hsNorm_nonneg_mat _) (Ne.symm hY0)
  let X : Matrix n n ℂ := (((hsNorm Y / hsNorm (T Y) : ℝ) : ℂ)) • T Y
  have hX_norm : hsNorm X = hsNorm Y := by
    dsimp only [X]
    rw [hsNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hY_pos hTY_pos),
      div_mul_cancel₀ _ hTY_pos.ne']
  have hpol : 4 * Complex.re (hsInner X (T Y)) =
      Complex.re (hsInner (X + Y) (T (X + Y))) - Complex.re (hsInner (X - Y) (T (X - Y))) := by
    have haddL : ∀ A B C : Matrix n n ℂ, hsInner (A + B) C = hsInner A C + hsInner B C := fun A B C => by
      unfold hsInner; rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add]
    have haddR : ∀ A B C : Matrix n n ℂ, hsInner A (B + C) = hsInner A B + hsInner A C := fun A B C => by
      unfold hsInner; rw [Matrix.mul_add, Matrix.trace_add]
    have hsubL : ∀ A B C : Matrix n n ℂ, hsInner (A - B) C = hsInner A C - hsInner B C := fun A B C => by
      unfold hsInner; rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub]
    have hsubR : ∀ A B C : Matrix n n ℂ, hsInner A (B - C) = hsInner A B - hsInner A C := fun A B C => by
      unfold hsInner; rw [Matrix.mul_sub, Matrix.trace_sub]
    have hsym : Complex.re (hsInner Y (T X)) = Complex.re (hsInner X (T Y)) := by
      rw [hsa Y X]
      unfold hsInner
      have hst : ((Xᴴ * T Y)ᴴ).trace = star (Xᴴ * T Y).trace := by
        simp [Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hst
      have hre := congrArg Complex.re hst
      simpa [Complex.star_def] using hre
    rw [map_add, map_sub, haddL, haddR, haddR, hsubL, hsubR, hsubR]
    simp only [Complex.add_re, Complex.sub_re, hsym]
    ring
  have hpar : (hsNorm (X + Y)) ^ 2 + (hsNorm (X - Y)) ^ 2 = 2 * (hsNorm X) ^ 2 + 2 * (hsNorm Y) ^ 2 := by
    rw [hsNorm_sq, hsNorm_sq, hsNorm_sq, hsNorm_sq]
    have h1 : (X + Y)ᴴ * (X + Y) = Xᴴ * X + Xᴴ * Y + Yᴴ * X + Yᴴ * Y := by
      rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
    have h2 : (X - Y)ᴴ * (X - Y) = Xᴴ * X - Xᴴ * Y - Yᴴ * X + Yᴴ * Y := by
      rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]; abel
    rw [h1, h2, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_sub, Matrix.trace_sub, Complex.add_re, Complex.add_re, Complex.add_re,
      Complex.add_re, Complex.sub_re, Complex.sub_re]
    ring
  have hlhs_val : Complex.re (hsInner X (T Y)) = hsNorm Y * hsNorm (T Y) := by
    dsimp only [X]
    unfold hsInner
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.star_def, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    change (hsNorm Y / hsNorm (T Y)) * Complex.re ((T Y)ᴴ * T Y).trace = _
    rw [← hsNorm_sq (T Y)]
    field_simp [hTY_pos.ne']
  have hbd : 4 * (hsNorm Y * hsNorm (T Y)) ≤ 4 * M * (hsNorm Y) ^ 2 := by
    rw [← hlhs_val, hpol]
    calc Complex.re (hsInner (X + Y) (T (X + Y))) - Complex.re (hsInner (X - Y) (T (X - Y)))
        ≤ |Complex.re (hsInner (X + Y) (T (X + Y)))| + |Complex.re (hsInner (X - Y) (T (X - Y)))| := by
          linarith [le_abs_self (Complex.re (hsInner (X + Y) (T (X + Y)))),
            neg_le_abs (Complex.re (hsInner (X - Y) (T (X - Y))))]
      _ ≤ M * (hsNorm (X + Y)) ^ 2 + M * (hsNorm (X - Y)) ^ 2 := add_le_add (hquad _) (hquad _)
      _ = M * ((hsNorm (X + Y)) ^ 2 + (hsNorm (X - Y)) ^ 2) := by ring
      _ = M * (2 * (hsNorm X) ^ 2 + 2 * (hsNorm Y) ^ 2) := by rw [hpar]
      _ = 4 * M * (hsNorm Y) ^ 2 := by rw [hX_norm]; ring
  nlinarith

lemma ckgSech_fourier_complex (FA : HyperbolicFourierFacts) (a : ℝ) :
    (∫ v : ℝ, (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) *
      Complex.exp (Complex.I * (v : ℂ) * (a : ℂ))) = (ckgSechHalf a : ℂ) := by
  have hpt : ∀ v : ℝ, (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) *
      Complex.exp (Complex.I * (v : ℂ) * (a : ℂ)) =
      (((Real.cosh (2 * Real.pi * v))⁻¹ * Real.cos (a * v) : ℝ) : ℂ) +
      Complex.I * (((Real.cosh (2 * Real.pi * v))⁻¹ * Real.sin (a * v) : ℝ) : ℂ) := fun v => by
    rw [show Complex.I * (v : ℂ) * (a : ℂ) = ((a * v : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.ofReal_mul]; ring
  simp_rw [hpt]
  have hint_cos : MeasureTheory.Integrable (fun v : ℝ => (Real.cosh (2 * Real.pi * v))⁻¹ * Real.cos (a * v)) := by
    refine integrable_inv_cosh_two_pi.mono' (by fun_prop) (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
    exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.cosh_pos _).le) (Real.abs_cos_le_one _)
  have hint_sin : MeasureTheory.Integrable (fun v : ℝ => (Real.cosh (2 * Real.pi * v))⁻¹ * Real.sin (a * v)) := by
    refine integrable_inv_cosh_two_pi.mono' (by fun_prop) (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
    exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.cosh_pos _).le) (Real.abs_sin_le_one _)
  have hsin_zero : ∫ v : ℝ, (Real.cosh (2 * Real.pi * v))⁻¹ * Real.sin (a * v) = 0 := by
    have hneg := MeasureTheory.integral_neg_eq_self
      (fun v : ℝ => (Real.cosh (2 * Real.pi * v))⁻¹ * Real.sin (a * v)) MeasureTheory.volume
    have hodd : (fun v : ℝ => (Real.cosh (2 * Real.pi * (-v)))⁻¹ * Real.sin (a * (-v))) =
        fun v => -((Real.cosh (2 * Real.pi * v))⁻¹ * Real.sin (a * v)) := by
      funext v; rw [mul_neg, mul_neg, Real.cosh_neg, Real.sin_neg, mul_neg]
    rw [hodd, MeasureTheory.integral_neg] at hneg; linarith
  have hI1 : MeasureTheory.Integrable (fun v : ℝ =>
      (((Real.cosh (2 * Real.pi * v))⁻¹ * Real.cos (a * v) : ℝ) : ℂ)) := hint_cos.ofReal
  have hI2 : MeasureTheory.Integrable (fun v : ℝ =>
      Complex.I * (((Real.cosh (2 * Real.pi * v))⁻¹ * Real.sin (a * v) : ℝ) : ℂ)) :=
    hint_sin.ofReal.const_mul Complex.I
  rw [MeasureTheory.integral_add hI1 hI2, MeasureTheory.integral_const_mul]
  have hofC : (∫ v : ℝ, (((Real.cosh (2 * Real.pi * v))⁻¹ * Real.cos (a * v) : ℝ) : ℂ)) =
      ((∫ v : ℝ, (Real.cosh (2 * Real.pi * v))⁻¹ * Real.cos (a * v) : ℝ) : ℂ) := integral_ofReal
  have hofS : (∫ v : ℝ, (((Real.cosh (2 * Real.pi * v))⁻¹ * Real.sin (a * v) : ℝ) : ℂ)) =
      ((∫ v : ℝ, (Real.cosh (2 * Real.pi * v))⁻¹ * Real.sin (a * v) : ℝ) : ℂ) := integral_ofReal
  rw [hofC, hofS, hsin_zero, Complex.ofReal_zero, mul_zero, add_zero]
  unfold ckgSechHalf
  have h1 := FA.sech_fourier_integral a
  have hR : ∫ v : ℝ, (Real.cosh (2 * Real.pi * v))⁻¹ * Real.cos (a * v) = (2 * Real.cosh (a / 4))⁻¹ := by
    rw [mul_inv]; linarith
  exact_mod_cast hR

lemma ckgParentSite_quad_eq {d q : ℕ} {Λ : Finset (Site d)}
    (FA : HyperbolicFourierFacts) {D : Op d q Λ} (hD : D.IsHermitian)
    {x : Site d} (hx : x ∈ Λ) (Y : Op d q Λ)
    (hint : ∀ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
      MeasureTheory.Integrable (fun p : ℝ × ℝ => ckgMuDensity p * (hsNorm (ckgB D hx u p.1 p.2 Y)) ^ 2)) :
    Complex.re (hsInner Y (ckgParentSite D hx Y)) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
        ∫ p : ℝ × ℝ, ckgMuDensity p * (hsNorm (ckgB D hx u p.1 p.2 Y)) ^ 2 := by
  unfold ckgParentSite
  simp only [LinearMap.sum_apply]
  have hsum : Complex.re (hsInner Y (∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
      ckgParentCoupling D (onSitePauli hx u) Y)) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
        Complex.re (hsInner Y (ckgParentCoupling D (onSitePauli hx u) Y)) := by
    unfold hsInner; rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  rw [hsum]
  apply Finset.sum_congr rfl; intro u hu
  have hu_h := onSitePauli_isHermitian hx u
  have h1 := parentOp_inner_eq_annih_integrated hD hu_h ckgFilterConst Y (ckgSech_fourier_complex FA)
  rw [ckgParentCoupling_eq_parentOp hD hu_h]
  change (Yᴴ * parentOp hD ckgFilterConst (onSitePauli hx u) Y).trace.re = _
  rw [← h1]
  have hprod : ∫ p : ℝ × ℝ, ckgMuDensity p * (hsNorm (ckgB D hx u p.1 p.2 Y)) ^ 2 =
      ∫ v : ℝ, ∫ z : ℝ, ckgMuDensity (v, z) * (hsNorm (ckgB D hx u v z Y)) ^ 2 :=
    MeasureTheory.integral_prod (μ := MeasureTheory.volume) (ν := MeasureTheory.volume) _ (hint u hu)
  rw [hprod]
  apply MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  rw [← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  have hB : ckgB D hx u v z Y = annihOp hD ckgFilterConst (onSitePauli hx u) v z Y := by
    unfold ckgB ckgBLin ckgBCoupling annihOp
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hJ : adFunc D (fun k => ckgFilter ckgFilterConst k z) (onSitePauli hx u) =
        jumpOp hD ckgFilterConst (onSitePauli hx u) z := by
      unfold adFunc jumpOp fromEig toEig; simp only [hD, ↓reduceDIte]
    rw [hJ, alphaConj_eq_alphaOp hD, alphaConj_eq_alphaOp hD]
  rw [hB, hsNorm_sq]
  unfold ckgMuDensity matHsNormSq; ring

set_option maxHeartbeats 400000 in
/-- Uniform HS norm and ball-cut bounds for `ckgParentSite` directly from Lemma 1.2(a) + polarization! -/
theorem superOpHSNorm_ckgParentSite_bounds {d q r₀ : ℕ} {J : ℝ}
    (LR : PropagationFacts d q r₀ J) (FA : HyperbolicFourierFacts)
    (CDL : SamplerFacts d q r₀ J) :
    ∃ C_p c_p : ℝ, 0 < C_p ∧ 0 < c_p ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d))
        (x : Site d) (hx : x ∈ Λ) (r : ℕ),
        let D := inducedHam I Λ
        let DB := embedOp (Finset.filter_subset _ _) (inducedHam I (ball Λ x r))
        superOpHSNorm (ckgParentSite D hx) ≤ C_p ∧
        superOpHSNorm (ckgParentSite D hx - ckgParentSite DB hx) ≤ C_p * Real.exp (-c_p * (r : ℝ)) := by
  obtain ⟨C₁₂, c₁₂, hC₁₂, hc₁₂, h12a, _, _⟩ := lem_1_2_local_estimates_proved LR FA CDL
  refine ⟨6 * C₁₂ ^ 2, c₁₂, by positivity, hc₁₂, ?_⟩
  intro I Λ x hx r D DB
  have hD : D.IsHermitian := inducedHam_isHermitian I Λ
  have hDB : DB.IsHermitian := embedOp_isHermitian _ (inducedHam_isHermitian I _)
  have h12_spec := h12a I Λ ∅ (Finset.empty_subset Λ) x hx r 0 Matrix.isHermitian_zero
    (Finset.disjoint_empty_right _)
  have hD_eq : inducedHam I Λ + embedOp (Finset.empty_subset Λ) (0 : Op d q ∅) = D := by
    rw [embedOp_zero, add_zero]
  rw [hD_eq] at h12_spec
  obtain ⟨hint_12, hnorm_D, hnorm_diff⟩ := h12_spec
  have hsq_D : ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
      ∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2)) ^ 2 ≤ C₁₂ ^ 2 := by
    have hnn : 0 ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
        ∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2)) ^ 2 :=
      Finset.sum_nonneg fun u _ => MeasureTheory.integral_nonneg fun p =>
        mul_nonneg (mul_nonneg (ckgGamma_pos _).le (inv_nonneg.mpr (Real.cosh_pos _).le)) (sq_nonneg _)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm_D 2
    rwa [Real.sq_sqrt hnn] at hsq
  have hsq_diff : ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
      ∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DB hx u p.1 p.2)) ^ 2 ≤
      (C₁₂ * Real.exp (-c₁₂ * (r : ℝ))) ^ 2 := by
    have hnn : 0 ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
        ∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DB hx u p.1 p.2)) ^ 2 :=
      Finset.sum_nonneg fun u _ => MeasureTheory.integral_nonneg fun p =>
        mul_nonneg (mul_nonneg (ckgGamma_pos _).le (inv_nonneg.mpr (Real.cosh_pos _).le)) (sq_nonneg _)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm_diff 2
    rwa [Real.sq_sqrt hnn] at hsq
  -- Also get the uniform bound for `DB` using `restrictInteraction I (ball Λ x r)`!
  have h12_DB := h12a (restrictInteraction I (ball Λ x r)) Λ ∅ (Finset.empty_subset Λ) x hx r 0
    Matrix.isHermitian_zero (Finset.disjoint_empty_right _)
  have hDB_eq : inducedHam (restrictInteraction I (ball Λ x r)) Λ +
      embedOp (Finset.empty_subset Λ) (0 : Op d q ∅) = DB := by
    have hB_sub : ball Λ x r ⊆ Λ := Finset.filter_subset _ _
    rw [embedOp_zero, add_zero, inducedHam_restrictInteraction I hB_sub]
    rfl
  rw [hDB_eq] at h12_DB
  obtain ⟨hint_DB, hnorm_DB, _⟩ := h12_DB
  have hsq_DB : ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
      ∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin DB hx u p.1 p.2)) ^ 2 ≤ C₁₂ ^ 2 := by
    have hnn : 0 ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
        ∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin DB hx u p.1 p.2)) ^ 2 :=
      Finset.sum_nonneg fun u _ => MeasureTheory.integral_nonneg fun p =>
        mul_nonneg (mul_nonneg (ckgGamma_pos _).le (inv_nonneg.mpr (Real.cosh_pos _).le)) (sq_nonneg _)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm_DB 2
    rwa [Real.sq_sqrt hnn] at hsq
  have hint_Y_D : ∀ Y : Op d q Λ, ∀ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
      MeasureTheory.Integrable (fun p : ℝ × ℝ => ckgMuDensity p * (hsNorm (ckgB D hx u p.1 p.2 Y)) ^ 2) := fun Y u hu => by
    have hcont : Continuous (fun p : ℝ × ℝ => ckgMuDensity p * (hsNorm (ckgB D hx u p.1 p.2 Y)) ^ 2) := by
      have h1 : Continuous ckgMuDensity := by
        unfold ckgMuDensity ckgGamma
        exact (Real.continuous_exp.comp (by fun_prop)).mul
          ((Real.continuous_cosh.comp (by fun_prop)).inv₀ fun p => (Real.cosh_pos _).ne')
      have hJ : Continuous (fun z : ℝ => adFunc D (fun k => ckgFilter ckgFilterConst k z) (onSitePauli hx u)) := by
        unfold adFunc; simp only [hD, ↓reduceDIte]
        have hM : Continuous (fun z : ℝ => Matrix.of fun i j =>
            (ckgFilter ckgFilterConst (hD.eigenvalues i - hD.eigenvalues j) z : ℂ) *
            (((hD.eigenvectorUnitary : Op d q Λ)ᴴ * onSitePauli hx u * (hD.eigenvectorUnitary : Op d q Λ)) i j)) := by
          refine continuous_matrix fun i j => ?_; unfold ckgFilter; fun_prop
        exact (continuous_const.mul hM).mul continuous_const
      have hB_cont : Continuous (fun p : ℝ × ℝ => ckgB D hx u p.1 p.2 Y) := by
        unfold ckgB ckgBLin ckgBCoupling alphaConj
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        have ha1 : Continuous (fun p : ℝ × ℝ => matExp ((Complex.I * (p.1 : ℂ)) • D)) :=
          matExp_continuous.comp ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).smul continuous_const)
        have ha2 : Continuous (fun p : ℝ × ℝ => matExp ((-(Complex.I * (p.1 : ℂ))) • D)) :=
          matExp_continuous.comp (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).neg).smul continuous_const)
        have ha3 : Continuous (fun p : ℝ × ℝ => matExp ((Complex.I * (p.1 : ℂ) + (1 / 2 : ℂ)) • D)) :=
          matExp_continuous.comp (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).add continuous_const).smul continuous_const)
        have ha4 : Continuous (fun p : ℝ × ℝ => matExp ((-(Complex.I * (p.1 : ℂ) + (1 / 2 : ℂ))) • D)) :=
          matExp_continuous.comp ((((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).add continuous_const).neg).smul continuous_const)
        have hJ2 : Continuous (fun p : ℝ × ℝ => adFunc D (fun k => ckgFilter ckgFilterConst k p.2) (onSitePauli hx u)) :=
          hJ.comp continuous_snd
        exact (((ha1.mul hJ2).mul ha2).mul continuous_const).sub (continuous_const.mul ((ha3.mul hJ2).mul ha4))
      have hhs_cont : Continuous (fun M : Op d q Λ => (hsNorm M) ^ 2) := by
        have heq : (fun M : Op d q Λ => (hsNorm M) ^ 2) = fun M => ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
          funext M; exact hsNorm_sq_eq_sum_mat M
        rw [heq]
        exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
          ((continuous_apply_apply i j).norm).pow 2
      exact h1.mul (hhs_cont.comp hB_cont)
    refine ((hint_12 u hu).1.mul_const ((hsNorm Y) ^ 2)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    have hmu : 0 ≤ ckgMuDensity p := mul_nonneg (ckgGamma_pos _).le (inv_nonneg.mpr (Real.cosh_pos _).le)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hmu (sq_nonneg _)), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hmu
    rw [← mul_pow]
    exact pow_le_pow_left₀ (hsNorm_nonneg_mat _) (hsNorm_apply_le (ckgBLin D hx u p.1 p.2) Y) 2
  have hint_Y_DB : ∀ Y : Op d q Λ, ∀ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
      MeasureTheory.Integrable (fun p : ℝ × ℝ => ckgMuDensity p * (hsNorm (ckgB DB hx u p.1 p.2 Y)) ^ 2) := fun Y u hu => by
    have hcont : Continuous (fun p : ℝ × ℝ => ckgMuDensity p * (hsNorm (ckgB DB hx u p.1 p.2 Y)) ^ 2) := by
      have h1 : Continuous ckgMuDensity := by
        unfold ckgMuDensity ckgGamma
        exact (Real.continuous_exp.comp (by fun_prop)).mul
          ((Real.continuous_cosh.comp (by fun_prop)).inv₀ fun p => (Real.cosh_pos _).ne')
      have hJ : Continuous (fun z : ℝ => adFunc DB (fun k => ckgFilter ckgFilterConst k z) (onSitePauli hx u)) := by
        unfold adFunc; simp only [hDB, ↓reduceDIte]
        have hM : Continuous (fun z : ℝ => Matrix.of fun i j =>
            (ckgFilter ckgFilterConst (hDB.eigenvalues i - hDB.eigenvalues j) z : ℂ) *
            (((hDB.eigenvectorUnitary : Op d q Λ)ᴴ * onSitePauli hx u * (hDB.eigenvectorUnitary : Op d q Λ)) i j)) := by
          refine continuous_matrix fun i j => ?_; unfold ckgFilter; fun_prop
        exact (continuous_const.mul hM).mul continuous_const
      have hB_cont : Continuous (fun p : ℝ × ℝ => ckgB DB hx u p.1 p.2 Y) := by
        unfold ckgB ckgBLin ckgBCoupling alphaConj
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        have ha1 : Continuous (fun p : ℝ × ℝ => matExp ((Complex.I * (p.1 : ℂ)) • DB)) :=
          matExp_continuous.comp ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).smul continuous_const)
        have ha2 : Continuous (fun p : ℝ × ℝ => matExp ((-(Complex.I * (p.1 : ℂ))) • DB)) :=
          matExp_continuous.comp (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).neg).smul continuous_const)
        have ha3 : Continuous (fun p : ℝ × ℝ => matExp ((Complex.I * (p.1 : ℂ) + (1 / 2 : ℂ)) • DB)) :=
          matExp_continuous.comp (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).add continuous_const).smul continuous_const)
        have ha4 : Continuous (fun p : ℝ × ℝ => matExp ((-(Complex.I * (p.1 : ℂ) + (1 / 2 : ℂ))) • DB)) :=
          matExp_continuous.comp ((((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).add continuous_const).neg).smul continuous_const)
        have hJ2 : Continuous (fun p : ℝ × ℝ => adFunc DB (fun k => ckgFilter ckgFilterConst k p.2) (onSitePauli hx u)) :=
          hJ.comp continuous_snd
        exact (((ha1.mul hJ2).mul ha2).mul continuous_const).sub (continuous_const.mul ((ha3.mul hJ2).mul ha4))
      have hhs_cont : Continuous (fun M : Op d q Λ => (hsNorm M) ^ 2) := by
        have heq : (fun M : Op d q Λ => (hsNorm M) ^ 2) = fun M => ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
          funext M; exact hsNorm_sq_eq_sum_mat M
        rw [heq]
        exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
          ((continuous_apply_apply i j).norm).pow 2
      exact h1.mul (hhs_cont.comp hB_cont)
    refine ((hint_DB u hu).1.mul_const ((hsNorm Y) ^ 2)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    have hmu : 0 ≤ ckgMuDensity p := mul_nonneg (ckgGamma_pos _).le (inv_nonneg.mpr (Real.cosh_pos _).le)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hmu (sq_nonneg _)), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hmu
    rw [← mul_pow]
    exact pow_le_pow_left₀ (hsNorm_nonneg_mat _) (hsNorm_apply_le (ckgBLin DB hx u p.1 p.2) Y) 2
  constructor
  · -- Part 1: `superOpHSNorm (ckgParentSite D hx) ≤ 6 * C₁₂ ^ 2`
    refine le_trans (superOpHSNorm_le_of_selfAdjoint_quad (M := C₁₂ ^ 2) (by positivity)
      (ckgParentSite_selfAdjoint hD hx) fun Y => ?_) (by nlinarith)
    rw [ckgParentSite_quad_eq FA hD hx Y (hint_Y_D Y)]
    have hnn : 0 ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
        ∫ p : ℝ × ℝ, ckgMuDensity p * (hsNorm (ckgB D hx u p.1 p.2 Y)) ^ 2 :=
      Finset.sum_nonneg fun u _ => MeasureTheory.integral_nonneg fun p =>
        mul_nonneg (mul_nonneg (ckgGamma_pos _).le (inv_nonneg.mpr (Real.cosh_pos _).le)) (sq_nonneg _)
    rw [abs_of_nonneg hnn]
    calc ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
            ∫ p : ℝ × ℝ, ckgMuDensity p * (hsNorm (ckgB D hx u p.1 p.2 Y)) ^ 2
        ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
            ∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2)) ^ 2 * (hsNorm Y) ^ 2 := by
          apply Finset.sum_le_sum; intro u hu
          refine MeasureTheory.integral_mono (hint_Y_D Y u hu) ((hint_12 u hu).1.mul_const _) fun p => ?_
          have hmu : 0 ≤ ckgMuDensity p := mul_nonneg (ckgGamma_pos _).le (inv_nonneg.mpr (Real.cosh_pos _).le)
          rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ hmu
          rw [← mul_pow]
          exact pow_le_pow_left₀ (hsNorm_nonneg_mat _) (hsNorm_apply_le _ Y) 2
      _ = (∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
            ∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2)) ^ 2) * (hsNorm Y) ^ 2 := by
          simp_rw [MeasureTheory.integral_mul_const, Finset.sum_mul]
      _ ≤ C₁₂ ^ 2 * (hsNorm Y) ^ 2 := mul_le_mul_of_nonneg_right hsq_D (sq_nonneg _)
  · -- Part 2: `superOpHSNorm (ckgParentSite D hx - ckgParentSite DB hx) ≤ 4 * C₁₂ ^ 2 * exp(-c₁₂ * r)`
    have hsa_diff : ∀ X Y, hsInner X ((ckgParentSite D hx - ckgParentSite DB hx) Y) =
        hsInner ((ckgParentSite D hx - ckgParentSite DB hx) X) Y := fun X Y => by
      simp only [LinearMap.sub_apply]
      have hsubL : ∀ A B : Op d q Λ, hsInner (A - B) Y = hsInner A Y - hsInner B Y := fun A B => by
        unfold hsInner; rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub]
      have hsubR : ∀ A B : Op d q Λ, hsInner X (A - B) = hsInner X A - hsInner X B := fun A B => by
        unfold hsInner; rw [Matrix.mul_sub, Matrix.trace_sub]
      rw [hsubL, hsubR, ckgParentSite_selfAdjoint hD hx, ckgParentSite_selfAdjoint hDB hx]
    have hM := superOpHSNorm_le_of_selfAdjoint_quad (M := 3 * C₁₂ ^ 2 * Real.exp (-c₁₂ * (r : ℝ)))
      (by positivity) hsa_diff fun Y => ?_
    · refine le_trans hM (by linarith)
    · have hsubR : Complex.re (hsInner Y ((ckgParentSite D hx - ckgParentSite DB hx) Y)) =
          Complex.re (hsInner Y (ckgParentSite D hx Y)) - Complex.re (hsInner Y (ckgParentSite DB hx Y)) := by
        simp only [LinearMap.sub_apply]; unfold hsInner; rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
      rw [hsubR, ckgParentSite_quad_eq FA hD hx Y (hint_Y_D Y),
        ckgParentSite_quad_eq FA hDB hx Y (hint_Y_DB Y), ← Finset.sum_sub_distrib]
      set η : ℝ := Real.exp (-c₁₂ * (r : ℝ))
      have hη_pos : 0 < η := Real.exp_pos _
      -- Pointwise AM-GM with weight `η⁻¹` on the difference and `η` on the sum:
      -- `|a² - b²| = |a - b| (a + b) ≤ (1/2) (η⁻¹ (a - b)² + η (a + b)²) ≤ (1/2) η⁻¹ (a - b)² + η (a² + b²)`!
      have hterm_le : ∀ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
          |(∫ p : ℝ × ℝ, ckgMuDensity p * (hsNorm (ckgB D hx u p.1 p.2 Y)) ^ 2) -
           (∫ p : ℝ × ℝ, ckgMuDensity p * (hsNorm (ckgB DB hx u p.1 p.2 Y)) ^ 2)| ≤
          ((1 / 2 : ℝ) * η⁻¹ * (∫ p : ℝ × ℝ, ckgMuDensity p *
              (superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DB hx u p.1 p.2)) ^ 2) +
           η * (∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2)) ^ 2) +
           η * (∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin DB hx u p.1 p.2)) ^ 2)) *
            (hsNorm Y) ^ 2 := by
        intro u hu
        rw [← MeasureTheory.integral_sub (hint_Y_D Y u hu) (hint_Y_DB Y u hu)]
        have hdom_u : MeasureTheory.Integrable (fun p : ℝ × ℝ =>
            ((1 / 2 : ℝ) * η⁻¹ * (ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DB hx u p.1 p.2)) ^ 2) +
             η * (ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2)) ^ 2) +
             η * (ckgMuDensity p * (superOpHSNorm (ckgBLin DB hx u p.1 p.2)) ^ 2)) * (hsNorm Y) ^ 2) :=
          ((((hint_12 u hu).2.const_mul ((1 / 2 : ℝ) * η⁻¹)).add ((hint_12 u hu).1.const_mul η)).add
            ((hint_DB u hu).1.const_mul η)).mul_const ((hsNorm Y) ^ 2)
        refine le_trans (MeasureTheory.abs_integral_le_integral_abs) ?_
        refine le_trans (MeasureTheory.integral_mono ((hint_Y_D Y u hu).sub (hint_Y_DB Y u hu)).abs hdom_u fun p => ?_) ?_
        · have hmu : 0 ≤ ckgMuDensity p := mul_nonneg (ckgGamma_pos _).le (inv_nonneg.mpr (Real.cosh_pos _).le)
          set a := hsNorm (ckgB D hx u p.1 p.2 Y)
          set b := hsNorm (ckgB DB hx u p.1 p.2 Y)
          set δ := superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DB hx u p.1 p.2) * hsNorm Y
          have hab_diff : |a - b| ≤ δ := by
            have h1 : hsNorm (ckgB D hx u p.1 p.2 Y - ckgB DB hx u p.1 p.2 Y) ≤ δ := by
              change hsNorm ((ckgBLin D hx u p.1 p.2 - ckgBLin DB hx u p.1 p.2) Y) ≤ _
              exact hsNorm_apply_le _ Y
            have h2 : |a - b| ≤ hsNorm (ckgB D hx u p.1 p.2 Y - ckgB DB hx u p.1 p.2 Y) := by
              rw [abs_le]; constructor
              · have := hsNorm_add_le (ckgB D hx u p.1 p.2 Y) (ckgB DB hx u p.1 p.2 Y - ckgB D hx u p.1 p.2 Y)
                have heq : ckgB D hx u p.1 p.2 Y + (ckgB DB hx u p.1 p.2 Y - ckgB D hx u p.1 p.2 Y) = ckgB DB hx u p.1 p.2 Y := by abel
                rw [heq, show ckgB DB hx u p.1 p.2 Y - ckgB D hx u p.1 p.2 Y = -(ckgB D hx u p.1 p.2 Y - ckgB DB hx u p.1 p.2 Y) by abel, hsNorm_neg] at this
                linarith
              · have := hsNorm_add_le (ckgB DB hx u p.1 p.2 Y) (ckgB D hx u p.1 p.2 Y - ckgB DB hx u p.1 p.2 Y)
                have heq : ckgB DB hx u p.1 p.2 Y + (ckgB D hx u p.1 p.2 Y - ckgB DB hx u p.1 p.2 Y) = ckgB D hx u p.1 p.2 Y := by abel
                rw [heq] at this; linarith
            exact le_trans h2 h1
          have ha_le : a ≤ superOpHSNorm (ckgBLin D hx u p.1 p.2) * hsNorm Y := hsNorm_apply_le _ Y
          have hb_le : b ≤ superOpHSNorm (ckgBLin DB hx u p.1 p.2) * hsNorm Y := hsNorm_apply_le _ Y
          have hamgm : |a ^ 2 - b ^ 2| ≤ (1 / 2 : ℝ) * η⁻¹ * δ ^ 2 + η * (a ^ 2 + b ^ 2) := by
            have hfac : |a ^ 2 - b ^ 2| = |a - b| * (a + b) := by
              rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul,
                abs_of_nonneg (add_nonneg (hsNorm_nonneg_mat _) (hsNorm_nonneg_mat _))]
            rw [hfac]
            have hsq_nn : 0 ≤ (Real.sqrt (η⁻¹) * |a - b| - Real.sqrt η * (a + b)) ^ 2 := sq_nonneg _
            have h1 : |a - b| * (a + b) ≤ (1 / 2 : ℝ) * (η⁻¹ * |a - b| ^ 2 + η * (a + b) ^ 2) := by
              have hrt : Real.sqrt η⁻¹ * Real.sqrt η = 1 := by
                rw [← Real.sqrt_mul (inv_nonneg.mpr hη_pos.le), inv_mul_cancel₀ hη_pos.ne', Real.sqrt_one]
              have hsq_exp : (Real.sqrt η⁻¹ * |a - b| - Real.sqrt η * (a + b)) ^ 2 =
                  η⁻¹ * |a - b| ^ 2 - 2 * |a - b| * (a + b) + η * (a + b) ^ 2 := by
                have h1' : (Real.sqrt η⁻¹) ^ 2 = η⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hη_pos.le)
                have h2' : (Real.sqrt η) ^ 2 = η := Real.sq_sqrt hη_pos.le
                calc (Real.sqrt η⁻¹ * |a - b| - Real.sqrt η * (a + b)) ^ 2
                    = (Real.sqrt η⁻¹) ^ 2 * |a - b| ^ 2 - 2 * (Real.sqrt η⁻¹ * Real.sqrt η) * |a - b| * (a + b) +
                      (Real.sqrt η) ^ 2 * (a + b) ^ 2 := by ring
                  _ = η⁻¹ * |a - b| ^ 2 - 2 * |a - b| * (a + b) + η * (a + b) ^ 2 := by rw [h1', h2', hrt]; ring
              linarith
            have h2 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
            have h3 : |a - b| ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab_diff 2
            nlinarith [inv_pos.mpr hη_pos]
          have hsub_eq : ckgMuDensity p * a ^ 2 - ckgMuDensity p * b ^ 2 = ckgMuDensity p * (a ^ 2 - b ^ 2) := by ring
          rw [hsub_eq, abs_mul, abs_of_nonneg hmu]
          have hsq_a : a ^ 2 ≤ (superOpHSNorm (ckgBLin D hx u p.1 p.2)) ^ 2 * (hsNorm Y) ^ 2 := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (hsNorm_nonneg_mat _) ha_le 2
          have hsq_b : b ^ 2 ≤ (superOpHSNorm (ckgBLin DB hx u p.1 p.2)) ^ 2 * (hsNorm Y) ^ 2 := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (hsNorm_nonneg_mat _) hb_le 2
          calc ckgMuDensity p * |a ^ 2 - b ^ 2|
              ≤ ckgMuDensity p * ((1 / 2 : ℝ) * η⁻¹ * δ ^ 2 + η * (a ^ 2 + b ^ 2)) :=
                mul_le_mul_of_nonneg_left hamgm hmu
            _ ≤ ckgMuDensity p * ((1 / 2 : ℝ) * η⁻¹ *
                  ((superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DB hx u p.1 p.2)) ^ 2 * (hsNorm Y) ^ 2) +
                η * ((superOpHSNorm (ckgBLin D hx u p.1 p.2)) ^ 2 * (hsNorm Y) ^ 2 +
                  (superOpHSNorm (ckgBLin DB hx u p.1 p.2)) ^ 2 * (hsNorm Y) ^ 2)) := by
                apply mul_le_mul_of_nonneg_left _ hmu
                have hδ2 : δ ^ 2 = (superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DB hx u p.1 p.2)) ^ 2 * (hsNorm Y) ^ 2 := by
                  dsimp only [δ]; rw [mul_pow]
                rw [hδ2]; nlinarith
            _ = _ := by ring
        · apply le_of_eq
          rw [MeasureTheory.integral_mul_const]
          congr 1
          have hI_diff : MeasureTheory.Integrable (fun p : ℝ × ℝ =>
              ((1 / 2 : ℝ) * η⁻¹) * (ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DB hx u p.1 p.2)) ^ 2)) :=
            (hint_12 u hu).2.const_mul _
          have hI_D : MeasureTheory.Integrable (fun p : ℝ × ℝ =>
              η * (ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2)) ^ 2)) :=
            (hint_12 u hu).1.const_mul _
          have hI_DB : MeasureTheory.Integrable (fun p : ℝ × ℝ =>
              η * (ckgMuDensity p * (superOpHSNorm (ckgBLin DB hx u p.1 p.2)) ^ 2)) :=
            (hint_DB u hu).1.const_mul _
          have hI_12 : MeasureTheory.Integrable (fun p : ℝ × ℝ =>
              ((1 / 2 : ℝ) * η⁻¹) * (ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DB hx u p.1 p.2)) ^ 2) +
              η * (ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2)) ^ 2)) :=
            hI_diff.add hI_D
          rw [MeasureTheory.integral_add hI_12 hI_DB,
            MeasureTheory.integral_add hI_diff hI_D,
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      calc |∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0), _|
          ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0), |_ - _| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0), _ := Finset.sum_le_sum hterm_le
        _ = ((1 / 2 : ℝ) * η⁻¹ * (∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
                ∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DB hx u p.1 p.2)) ^ 2) +
             η * (∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
                ∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2)) ^ 2) +
             η * (∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
                ∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin DB hx u p.1 p.2)) ^ 2)) * (hsNorm Y) ^ 2 := by
            rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_add_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ ((1 / 2 : ℝ) * η⁻¹ * (C₁₂ * η) ^ 2 + η * C₁₂ ^ 2 + η * C₁₂ ^ 2) * (hsNorm Y) ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            have h1 := mul_le_mul_of_nonneg_left hsq_diff (by positivity : 0 ≤ (1 / 2 : ℝ) * η⁻¹)
            have h2 := mul_le_mul_of_nonneg_left hsq_D hη_pos.le
            have h3 := mul_le_mul_of_nonneg_left hsq_DB hη_pos.le
            linarith
        _ = ((5 / 2 : ℝ) * C₁₂ ^ 2 * η) * (hsNorm Y) ^ 2 := by
            have hne : η ≠ 0 := hη_pos.ne'
            field_simp [hne]; ring
        _ ≤ (3 * C₁₂ ^ 2 * η) * (hsNorm Y) ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            nlinarith [sq_nonneg C₁₂]

lemma trace_embedOp_eq_mul_trace {d q : ℕ} {B Λ : Finset (Site d)} (hB : B ⊆ Λ)
    (M : Op d q B) :
    (embedOp hB M).trace = (((2 : ℝ) ^ (q * (Λ \ B).card) : ℝ) : ℂ) * M.trace := by
  let e : Config d q B × Config d q (Λ \ B) ≃ Config d q Λ :=
    { toFun := fun p => mergeConfig p.1 p.2
      invFun := fun f => (fun x => f ⟨x.1, hB x.2⟩, fun y => f ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)
      left_inv := fun ⟨a, c⟩ => by
        apply Prod.ext
        · funext x; simp [mergeConfig, x.2]
        · funext y; simp [mergeConfig, (Finset.mem_sdiff.mp y.2).2]
      right_inv := fun f => by funext k; dsimp only [mergeConfig]; split_ifs <;> rfl }
  simp only [Matrix.trace, Matrix.diag]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hterm : ∀ (a : Config d q B) (c : Config d q (Λ \ B)),
      embedOp hB M (e (a, c)) (e (a, c)) = M a a := fun a c => by
    have ha : (fun x : B => mergeConfig a c ⟨x.1, hB x.2⟩) = a := by funext x; simp [mergeConfig, x.2]
    simp [e, embedOp, ha]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← pow_mul]
  push_cast; rfl

lemma gibbsState_embedOp_eq_smul {d q : ℕ} {B Λ : Finset (Site d)} (hB : B ⊆ Λ)
    (M_B : Op d q B) :
    gibbsState (embedOp hB M_B) =
      (((2 : ℝ) ^ (q * (Λ \ B).card) : ℝ) : ℂ)⁻¹ • embedOp hB (gibbsState M_B) := by
  unfold gibbsState
  have hneg : -embedOp hB M_B = embedOp hB (-M_B) := by
    simpa using (embedOp_smul hB (-1 : ℂ) M_B).symm
  rw [hneg, matExp_embedOp hB (-M_B), trace_embedOp_eq_mul_trace hB, mul_inv, embedOp_smul,
    smul_smul, mul_comm]

lemma gibbsState_rpow_embedOp {d q : ℕ} {B Λ : Finset (Site d)} (hB : B ⊆ Λ)
    {M_B : Op d q B} (hMB : M_B.IsHermitian) (p : ℝ) :
    cfc (fun t : ℝ => t ^ p) (gibbsState (embedOp hB M_B)) =
      (((2 : ℝ) ^ (-(p * ((q * (Λ \ B).card : ℕ) : ℝ))) : ℝ) : ℂ) •
        embedOp hB (cfc (fun t : ℝ => t ^ p) (gibbsState M_B)) := by
  haveI : Nonempty (Config d q Λ) := ⟨fun _ => ⟨0, by positivity⟩⟩
  haveI : Nonempty (Config d q B) := ⟨fun _ => ⟨0, by positivity⟩⟩
  rw [gibbsState_rpow_eq_smul_matExp (embedOp_isHermitian hB hMB) p,
    gibbsState_rpow_eq_smul_matExp hMB p, embedOp_smul, smul_smul]
  have hneg : -embedOp hB M_B = embedOp hB (-M_B) := by
    simpa using (embedOp_smul hB (-1 : ℂ) M_B).symm
  have htr : Complex.re (matExp (-embedOp hB M_B)).trace =
      (2 : ℝ) ^ (q * (Λ \ B).card) * Complex.re (matExp (-M_B)).trace := by
    rw [hneg, matExp_embedOp hB (-M_B), trace_embedOp_eq_mul_trace hB, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hZpos : 0 ≤ Complex.re (matExp (-M_B)).trace := by
    obtain ⟨Z, hZp, hZeq, _⟩ := gibbsState_eq_cfc hMB
    rw [hZeq, Complex.ofReal_re]; exact hZp.le
  rw [htr, ← embedOp_smul, matExp_embedOp hB]
  congr 1
  have hR : ((2 : ℝ) ^ (q * (Λ \ B).card) * Complex.re (matExp (-M_B)).trace) ^ (-p) =
      (2 : ℝ) ^ (-(p * ((q * (Λ \ B).card : ℕ) : ℝ))) * (Complex.re (matExp (-M_B)).trace) ^ (-p) := by
    rw [Real.mul_rpow (by positivity) hZpos, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num)]
    congr 2; ring
  exact_mod_cast hR

/-- `ckgParentSite (embedOp hB M_B) (hB hxB)` equals `liftSuperOpT72 hB (ckgParentSite M_B hxB)`
and hence is supported in `B`! -/
theorem ckgParentSite_embedOp_action (FA : HyperbolicFourierFacts)
    {d q : ℕ} {B Λ : Finset (Site d)} (hB : B ⊆ Λ)
    {M_B : Op d q B} (hMB : M_B.IsHermitian) {x : Site d} (hxB : x ∈ B)
    (A : Op d q B) (C : Op d q (Λ \ B)) :
    ckgParentSite (embedOp hB M_B) (hB hxB) (embedOp hB A * embedOp Finset.sdiff_subset C) =
      embedOp hB (ckgParentSite M_B hxB A) * embedOp Finset.sdiff_subset C := by
  have hact_L : ckgLHeisSite (embedOp hB M_B) (hB hxB)
      (embedOp hB (cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) (gibbsState M_B) * A *
        cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) (gibbsState M_B)) * embedOp Finset.sdiff_subset C) =
      embedOp hB (ckgLHeisSite M_B hxB (cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) (gibbsState M_B) * A *
        cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) (gibbsState M_B))) * embedOp Finset.sdiff_subset C := by
    -- Direct from `superOpSupportedIn_ckgLHeisSite` (whose witness is `ckgLHeisSite M_B hxB`)!
    obtain ⟨Φ₀, hΦ₀⟩ := superOpSupportedIn_ckgLHeisSite FA hB hMB hxB
    have hΦ_eq : Φ₀ = ckgLHeisSite M_B hxB := by
      ext X u v
      have h1 := hΦ₀ X 1
      simp only [embedOp_one, Matrix.mul_one] at h1
      -- Compare `ckgLHeisSite (embedOp hB M_B) (hB hxB) (embedOp hB X)` with `embedOp hB (ckgLHeisSite M_B hxB X)`
      have h2 : ckgLHeisSite (embedOp hB M_B) (hB hxB) (embedOp hB X) =
          embedOp hB (ckgLHeisSite M_B hxB X) := by
        unfold ckgLHeisSite; simp only [LinearMap.sum_apply]
        let embL : Op d q B →ₗ[ℂ] Op d q Λ :=
          { toFun := embedOp hB, map_add' := embedOp_add hB, map_smul' := embedOp_smul hB }
        change _ = embL (∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0), _)
        rw [map_sum]
        apply Finset.sum_congr rfl; intro w _
        have hw : onSitePauli (hB hxB) w = embedOp hB (onSitePauli hxB w) := by
          rw [onSitePauli_eq_embedOp (hB hxB) w, onSitePauli_eq_embedOp hxB w,
            ← embedOp_trans (Finset.singleton_subset_iff.mpr hxB) hB]
        change ckgLHeisCoupling (embedOp hB M_B) (onSitePauli (hB hxB) w) (embedOp hB X) =
          embedOp hB (ckgLHeisCoupling M_B (onSitePauli hxB w) X)
        rw [hw]; unfold ckgLHeisCoupling
        simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
        have hj := ckgJumpHeisMap_embedOp_action hB hMB (onSitePauli hxB w) X 1
        simp only [embedOp_one, Matrix.mul_one] at hj
        rw [ckgHc_op_embedOp FA hB hMB, ckgR_op_embedOp hB hMB, hj, embedOp_add, embedOp_add]
        congr 1
        · congr 1
          rw [embedOp_smul]; congr 1
          rw [sub_eq_add_neg, sub_eq_add_neg, embedOp_add, embedOp_mul,
            show embedOp hB (-(X * ckgHc_op M_B (onSitePauli hxB w))) =
              -embedOp hB (X * ckgHc_op M_B (onSitePauli hxB w)) by
              simpa using embedOp_smul hB (-1 : ℂ) (X * ckgHc_op M_B (onSitePauli hxB w)),
            embedOp_mul]
        · rw [embedOp_smul, embedOp_add, embedOp_mul, embedOp_mul]
      have hinj := h1.symm.trans h2
      have htr : partialTrace (X := B) (embedOp hB (Φ₀ X)) = partialTrace (X := B) (embedOp hB (ckgLHeisSite M_B hxB X)) :=
        congrArg (partialTrace (X := B)) hinj
      have hpt : ∀ Z : Op d q B, partialTrace (X := B) (embedOp hB Z) = ((2 : ℂ) ^ (q * (Λ \ B).card)) • Z := fun Z => by
        ext a b
        simp only [partialTrace, embedOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
        have hall : ∀ c : Config d q (Λ \ B), ∀ i : Λ, i.1 ∉ B → mergeConfig a c i = mergeConfig b c i :=
          fun c i hi => by simp [mergeConfig, hi]
        have hterm : ∀ c : Config d q (Λ \ B),
            (if ∀ i : Λ, i.1 ∉ B → mergeConfig a c i = mergeConfig b c i then
              Z (fun y => mergeConfig a c ⟨y.1, hB y.2⟩) (fun y => mergeConfig b c ⟨y.1, hB y.2⟩)
             else 0) = Z a b := fun c => by
          rw [ite_eq_left_iff.mpr fun h => absurd (hall c) h]
          have ha : (fun y : B => mergeConfig a c ⟨y.1, hB y.2⟩) = a := by funext y; simp [mergeConfig, y.2]
          have hb : (fun y : B => mergeConfig b c ⟨y.1, hB y.2⟩) = b := by funext y; simp [mergeConfig, y.2]
          rw [ha, hb]
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_pi,
          Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← pow_mul]
        push_cast; rfl
      rw [hpt, hpt] at htr
      have h2ne : (2 : ℂ) ^ (q * (Λ \ B).card) ≠ 0 := pow_ne_zero _ two_ne_zero
      have heq := congrArg (fun M : Op d q B => ((2 : ℂ) ^ (q * (Λ \ B).card))⁻¹ • M) htr
      simp only [smul_smul, inv_mul_cancel₀ h2ne, one_smul] at heq
      exact congrFun (congrFun heq u) v
    rw [← hΦ_eq]; exact hΦ₀ _ C
  have hP_eq : ∀ (Λ' : Finset (Site d)) (D' : Op d q Λ') {y : Site d} (hy : y ∈ Λ') (Y : Op d q Λ'),
      ckgParentSite D' hy Y =
        -(cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) (gibbsState D') *
          ckgLHeisSite D' hy (cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) (gibbsState D') * Y *
            cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) (gibbsState D')) *
          cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) (gibbsState D')) := fun Λ' D' y hy Y => by
    unfold ckgParentSite ckgParentCoupling ckgLHeisSite
    simp only [LinearMap.sum_apply, LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.mul_sum, Matrix.sum_mul, Finset.sum_neg_distrib]
  rw [hP_eq Λ (embedOp hB M_B) (hB hxB), hP_eq B M_B hxB,
    gibbsState_rpow_embedOp hB hMB (1 / 4), gibbsState_rpow_embedOp hB hMB (-1 / 4)]
  set sPos := cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) (gibbsState M_B)
  set sNeg := cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) (gibbsState M_B)
  set αPos : ℂ := (((2 : ℝ) ^ (-((1 / 4 : ℝ) * ((q * (Λ \ B).card : ℕ) : ℝ))) : ℝ) : ℂ)
  set αNeg : ℂ := (((2 : ℝ) ^ (-((-1 / 4 : ℝ) * ((q * (Λ \ B).card : ℕ) : ℝ))) : ℝ) : ℂ)
  have hα : αPos * (αNeg * αNeg * αPos) = 1 := by
    have hR : (2 : ℝ) ^ (-((1 / 4 : ℝ) * ((q * (Λ \ B).card : ℕ) : ℝ))) *
        ((2 : ℝ) ^ (-((-1 / 4 : ℝ) * ((q * (Λ \ B).card : ℕ) : ℝ))) *
         (2 : ℝ) ^ (-((-1 / 4 : ℝ) * ((q * (Λ \ B).card : ℕ) : ℝ))) *
         (2 : ℝ) ^ (-((1 / 4 : ℝ) * ((q * (Λ \ B).card : ℕ) : ℝ)))) = 1 := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      have h0 : -((1 / 4 : ℝ) * ((q * (Λ \ B).card : ℕ) : ℝ)) +
          (-((-1 / 4 : ℝ) * ((q * (Λ \ B).card : ℕ) : ℝ)) +
           -((-1 / 4 : ℝ) * ((q * (Λ \ B).card : ℕ) : ℝ)) +
           -((1 / 4 : ℝ) * ((q * (Λ \ B).card : ℕ) : ℝ))) = 0 := by ring
      rw [h0, Real.rpow_zero]
    have hC := congrArg (fun r : ℝ => (r : ℂ)) hR
    simpa only [αPos, αNeg, Complex.ofReal_mul, Complex.ofReal_one] using hC
  have hcomm_C : ∀ Z : Op d q B, embedOp Finset.sdiff_subset C * embedOp hB Z =
      embedOp hB Z * embedOp Finset.sdiff_subset C := fun Z =>
    embedOp_comm_of_disjoint Finset.sdiff_subset hB Finset.disjoint_sdiff.symm C Z
  have hinner : (αNeg • embedOp hB sNeg) * (embedOp hB A * embedOp Finset.sdiff_subset C) *
      (αNeg • embedOp hB sNeg) =
      (αNeg * αNeg) • (embedOp hB (sNeg * A * sNeg) * embedOp Finset.sdiff_subset C) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    calc embedOp hB sNeg * (embedOp hB A * embedOp Finset.sdiff_subset C) * embedOp hB sNeg
        = (embedOp hB sNeg * embedOp hB A) * (embedOp Finset.sdiff_subset C * embedOp hB sNeg) := by simp only [Matrix.mul_assoc]
      _ = (embedOp hB sNeg * embedOp hB A) * (embedOp hB sNeg * embedOp Finset.sdiff_subset C) := by rw [hcomm_C]
      _ = (embedOp hB sNeg * embedOp hB A * embedOp hB sNeg) * embedOp Finset.sdiff_subset C := by simp only [Matrix.mul_assoc]
      _ = embedOp hB (sNeg * A * sNeg) * embedOp Finset.sdiff_subset C := by rw [embedOp_mul, embedOp_mul]
  rw [hinner, map_smul, hact_L]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hα, one_smul]
  have hneg_emb : embedOp hB (-(sPos * ckgLHeisSite M_B hxB (sNeg * A * sNeg) * sPos)) =
      -embedOp hB (sPos * ckgLHeisSite M_B hxB (sNeg * A * sNeg) * sPos) := by
    simpa using embedOp_smul hB (-1 : ℂ) _
  rw [hneg_emb, Matrix.neg_mul]
  congr 1
  calc embedOp hB sPos * (embedOp hB (ckgLHeisSite M_B hxB (sNeg * A * sNeg)) * embedOp Finset.sdiff_subset C) *
          embedOp hB sPos
      = (embedOp hB sPos * embedOp hB (ckgLHeisSite M_B hxB (sNeg * A * sNeg))) *
          (embedOp Finset.sdiff_subset C * embedOp hB sPos) := by simp only [Matrix.mul_assoc]
    _ = (embedOp hB sPos * embedOp hB (ckgLHeisSite M_B hxB (sNeg * A * sNeg))) *
          (embedOp hB sPos * embedOp Finset.sdiff_subset C) := by rw [hcomm_C]
    _ = (embedOp hB sPos * embedOp hB (ckgLHeisSite M_B hxB (sNeg * A * sNeg)) * embedOp hB sPos) *
          embedOp Finset.sdiff_subset C := by simp only [Matrix.mul_assoc]
    _ = embedOp hB (sPos * ckgLHeisSite M_B hxB (sNeg * A * sNeg) * sPos) *
          embedOp Finset.sdiff_subset C := by rw [embedOp_mul, embedOp_mul]

theorem superOpSupportedIn_ckgParentSite (FA : HyperbolicFourierFacts)
    {d q : ℕ} {B Λ : Finset (Site d)} (hB : B ⊆ Λ)
    {M_B : Op d q B} (hMB : M_B.IsHermitian) {x : Site d} (hxB : x ∈ B) :
    SuperOpSupportedIn B hB (ckgParentSite (embedOp hB M_B) (hB hxB)) :=
  ⟨ckgParentSite M_B hxB, ckgParentSite_embedOp_action FA hB hMB hxB⟩

/-- For `x ∈ Λ \ A`, `ckgParentSite (embedOp hA D_A) hx` commutes with `symMulOp (embedOp hA f_A)`. -/
lemma ckgParentSite_disjoint_comm_symMulOp {d q : ℕ} {A Λ : Finset (Site d)} (hA : A ⊆ Λ)
    (FA : HyperbolicFourierFacts) {D_A : Op d q A} (hDA : D_A.IsHermitian)
    {x : Site d} (hx : x ∈ Λ) (hxA : x ∉ A) (f_A : Op d q A) :
    (symMulOp (embedOp hA f_A)).comp (ckgParentSite (embedOp hA D_A) hx) =
      (ckgParentSite (embedOp hA D_A) hx).comp (symMulOp (embedOp hA f_A)) := by
  haveI : Nonempty (Config d q Λ) := ⟨fun _ => ⟨0, by positivity⟩⟩
  -- For every coupling `u` at `x ∉ A`, `u` commutes with `embedOp hA D_A`, hence `ckgParentCoupling` is `c • (u · u - ·)`!
  have hD : (embedOp hA D_A).IsHermitian := embedOp_isHermitian hA hDA
  set sPos := cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) (gibbsState (embedOp hA D_A))
  set sNeg := cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) (gibbsState (embedOp hA D_A))
  have hsPos_emb : ∃ S : Op d q A, sPos = embedOp hA S := by
    rw [show sPos = _ from gibbsState_rpow_embedOp hA hDA (1 / 4)]
    exact ⟨_, (embedOp_smul hA _ _).symm⟩
  have hsNeg_emb : ∃ S : Op d q A, sNeg = embedOp hA S := by
    rw [show sNeg = _ from gibbsState_rpow_embedOp hA hDA (-1 / 4)]
    exact ⟨_, (embedOp_smul hA _ _).symm⟩
  have hinv_LR : sNeg * sPos = 1 := by
    rw [show sNeg = _ from gibbsState_rpow_eq_smul_matExp hD (-1 / 4),
      show sPos = _ from gibbsState_rpow_eq_smul_matExp hD (1 / 4)]
    obtain ⟨Z, hZpos, hZeq, _⟩ := gibbsState_eq_cfc hD
    rw [hZeq, Complex.ofReal_re, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hsc : (((Z ^ (-(-1 / 4 : ℝ)) : ℝ) : ℂ) * ((Z ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)) = 1 := by
      have hR : Z ^ (-(-1 / 4 : ℝ)) * Z ^ (-(1 / 4 : ℝ)) = 1 := by rw [← Real.rpow_add hZpos]; norm_num
      exact_mod_cast hR
    rw [hsc, one_smul]
    have hcomm : Commute ((-((-1 / 4 : ℝ) : ℂ)) • embedOp hA D_A) ((-((1 / 4 : ℝ) : ℂ)) • embedOp hA D_A) := by
      change _ * _ = _ * _; simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
    unfold matExp
    letI : NormedAlgebra ℚ (Op d q Λ) := NormedAlgebra.restrictScalars ℚ ℂ (Op d q Λ)
    rw [← NormedSpace.exp_add_of_commute (𝔸 := Op d q Λ) hcomm, ← add_smul]
    have h0 : -((-1 / 4 : ℝ) : ℂ) + -((1 / 4 : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [h0, zero_smul, NormedSpace.exp_zero]
  have hinv_RL : sPos * sNeg = 1 := by
    rw [show sPos = _ from gibbsState_rpow_eq_smul_matExp hD (1 / 4),
      show sNeg = _ from gibbsState_rpow_eq_smul_matExp hD (-1 / 4)]
    obtain ⟨Z, hZpos, hZeq, _⟩ := gibbsState_eq_cfc hD
    rw [hZeq, Complex.ofReal_re, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hsc : (((Z ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ((Z ^ (-(-1 / 4 : ℝ)) : ℝ) : ℂ)) = 1 := by
      have hR : Z ^ (-(1 / 4 : ℝ)) * Z ^ (-(-1 / 4 : ℝ)) = 1 := by rw [← Real.rpow_add hZpos]; norm_num
      exact_mod_cast hR
    rw [hsc, one_smul]
    have hcomm : Commute ((-((1 / 4 : ℝ) : ℂ)) • embedOp hA D_A) ((-((-1 / 4 : ℝ) : ℂ)) • embedOp hA D_A) := by
      change _ * _ = _ * _; simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
    unfold matExp
    letI : NormedAlgebra ℚ (Op d q Λ) := NormedAlgebra.restrictScalars ℚ ℂ (Op d q Λ)
    rw [← NormedSpace.exp_add_of_commute (𝔸 := Op d q Λ) hcomm, ← add_smul]
    have h0 : -((1 / 4 : ℝ) : ℂ) + -((-1 / 4 : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [h0, zero_smul, NormedSpace.exp_zero]
  have hcomm_u : ∀ (u : Fin (4 ^ q)) (M_A : Op d q A),
      embedOp hA M_A * onSitePauli hx u = onSitePauli hx u * embedOp hA M_A := fun u M_A => by
    rw [onSitePauli_eq_embedOp hx u]
    exact embedOp_comm_of_disjoint hA (Finset.singleton_subset_iff.mpr hx)
      (Finset.disjoint_singleton_right.mpr hxA) M_A (pauliAtSingleton x u)
  have hcouple_eq : ∀ (u : Fin (4 ^ q)) (Y : Op d q Λ),
      ckgParentCoupling (embedOp hA D_A) (onSitePauli hx u) Y =
        -(ckgOverlap ckgFilterConst 0 0 : ℂ) • (onSitePauli hx u * Y * onSitePauli hx u - Y) := by
    intro u Y
    have hα_u : ∀ t : ℝ, alphaConj (embedOp hA D_A) (Complex.I * (t : ℂ)) (onSitePauli hx u) = onSitePauli hx u := fun t => by
      have h := alphaConj_add_of_commute (A := (0 : Op d q Λ)) (B := embedOp hA D_A) (O := onSitePauli hx u)
        (Complex.I * (t : ℂ)) (by simp) (hcomm_u u D_A)
      simpa [alphaConj, matExp] using h
    have hJ_u : ∀ z : ℝ, adFunc (embedOp hA D_A) (fun k => ckgFilter ckgFilterConst k z) (onSitePauli hx u) =
        (ckgFilter ckgFilterConst 0 z : ℂ) • onSitePauli hx u := fun z => by
      have h1 := alphaConj_adFunc_ckgFilter_eq_integral hD (onSitePauli hx u) 0 z
      simp only [Complex.ofReal_zero, mul_zero, alphaConj_zero_time, add_zero] at h1
      rw [h1]
      simp_rw [hα_u]
      -- Direct integrable call:
      have hint_g : MeasureTheory.Integrable (fun t : ℝ =>
          Complex.exp (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ))) := by
        refine (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).mono'
          (by fun_prop : Continuous _).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
        rw [Complex.norm_exp]
        have hre : (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ)).re = -1 * t ^ 2 := by
          simp [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, sq]
        rw [hre]
      let L_sm : ℂ →L[ℂ] Op d q Λ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (onSitePauli hx u)
      have hpull : (∫ t : ℝ, Complex.exp (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ)) • onSitePauli hx u) =
          (∫ t : ℝ, Complex.exp (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ))) • onSitePauli hx u :=
        L_sm.integral_comp_comm hint_g
      rw [hpull, smul_smul]
      congr 1
      have hg := gaussian_fourier_ckgFilter 0 z
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero] at hg
      rw [hg]
      unfold ckgFilter
      have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hR : (ckgFilterConst / Real.sqrt Real.pi) * (Real.sqrt Real.pi * Real.exp (-(z - 0) ^ 2 / 4)) =
          ckgFilterConst * Real.exp (-(z - 0) ^ 2 / 4) := by field_simp [hpi]
      have hC : ((ckgFilterConst / Real.sqrt Real.pi : ℝ) : ℂ) *
          ((Real.sqrt Real.pi : ℂ) * (Real.exp (-(z - 0) ^ 2 / 4) : ℂ)) =
          ((ckgFilterConst * Real.exp (-(z - 0) ^ 2 / 4) : ℝ) : ℂ) := by
        simpa [Complex.ofReal_mul] using congrArg (fun r : ℝ => (r : ℂ)) hR
      simpa using hC
    have hJump_u : ∀ O : Op d q Λ, ckgJumpHeisMap (embedOp hA D_A) (onSitePauli hx u) O =
        (ckgOverlap ckgFilterConst 0 0 : ℂ) • (onSitePauli hx u * O * onSitePauli hx u) := fun O => by
      rw [ckgJumpHeisMap_eq_integral hD]
      simp_rw [hJ_u, Matrix.conjTranspose_smul, (onSitePauli_isHermitian hx u).eq,
        Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hint_ov : MeasureTheory.Integrable (fun z : ℝ =>
          (ckgGamma z : ℂ) * ((ckgFilter ckgFilterConst 0 z : ℂ) * (ckgFilter ckgFilterConst 0 z : ℂ))) := by
        have hrew : (fun z : ℝ => (ckgGamma z : ℂ) * ((ckgFilter ckgFilterConst 0 z : ℂ) * (ckgFilter ckgFilterConst 0 z : ℂ))) =
            fun z => ((ckgGamma z * ckgFilter ckgFilterConst 0 z * ckgFilter ckgFilterConst 0 z : ℝ) : ℂ) := by
          funext z; push_cast; ring
        rw [hrew]; exact (ckgOverlap_integrable ckgFilterConst 0 0).ofReal
      let L_sm : ℂ →L[ℂ] Op d q Λ :=
        ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (onSitePauli hx u * O * onSitePauli hx u)
      have hpull : (∫ z : ℝ, ((ckgGamma z : ℂ) * ((ckgFilter ckgFilterConst 0 z : ℂ) *
            (ckgFilter ckgFilterConst 0 z : ℂ))) • (onSitePauli hx u * O * onSitePauli hx u)) =
          (∫ z : ℝ, (ckgGamma z : ℂ) * ((ckgFilter ckgFilterConst 0 z : ℂ) * (ckgFilter ckgFilterConst 0 z : ℂ))) •
            (onSitePauli hx u * O * onSitePauli hx u) :=
        L_sm.integral_comp_comm hint_ov
      rw [hpull]
      congr 1
      have hrew : (fun z : ℝ => (ckgGamma z : ℂ) * ((ckgFilter ckgFilterConst 0 z : ℂ) * (ckgFilter ckgFilterConst 0 z : ℂ))) =
          fun z => ((ckgGamma z * ckgFilter ckgFilterConst 0 z * ckgFilter ckgFilterConst 0 z : ℝ) : ℂ) := by
        funext z; push_cast; ring
      rw [hrew]
      exact Complex.ofRealCLM.integral_comp_comm (ckgOverlap_integrable ckgFilterConst 0 0)
    have hR_u : ckgR_op (embedOp hA D_A) (onSitePauli hx u) = (ckgOverlap ckgFilterConst 0 0 : ℂ) • 1 := by
      unfold ckgR_op; rw [hJump_u, Matrix.mul_one, onSitePauli_mul_self hx u]
    have hHc_u : ckgHc_op (embedOp hA D_A) (onSitePauli hx u) = 0 := by
      unfold ckgHc_op; rw [hR_u, adFunc_tanh_eq_integral FA hD]
      have h0 : ∀ t : ℝ, alphaConj (embedOp hA D_A) (Complex.I * (t : ℂ)) ((ckgOverlap ckgFilterConst 0 0 : ℂ) • 1) =
          (ckgOverlap ckgFilterConst 0 0 : ℂ) • 1 := fun t => by
        have h := alphaConj_add_of_commute (A := (0 : Op d q Λ)) (B := embedOp hA D_A)
          (O := (ckgOverlap ckgFilterConst 0 0 : ℂ) • 1) (Complex.I * (t : ℂ)) (by simp) (by simp)
        simpa [alphaConj, matExp] using h
      have h0n : ∀ t : ℝ, alphaConj (embedOp hA D_A) (-(Complex.I * (t : ℂ))) ((ckgOverlap ckgFilterConst 0 0 : ℂ) • 1) =
          (ckgOverlap ckgFilterConst 0 0 : ℂ) • 1 := fun t => by
        rw [show -(Complex.I * (t : ℂ)) = Complex.I * ((-t : ℝ) : ℂ) by push_cast; ring]; exact h0 (-t)
      simp_rw [h0, h0n, sub_self, smul_zero, MeasureTheory.integral_zero]
    have hL_u : ∀ O : Op d q Λ, ckgLHeisCoupling (embedOp hA D_A) (onSitePauli hx u) O =
        (ckgOverlap ckgFilterConst 0 0 : ℂ) • (onSitePauli hx u * O * onSitePauli hx u - O) := fun O => by
      unfold ckgLHeisCoupling
      simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, hHc_u, hR_u, hJump_u]
      ext a b; simp [Matrix.smul_mul, Matrix.mul_smul]; ring
    unfold ckgParentCoupling
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    change -(sPos * ckgLHeisCoupling (embedOp hA D_A) (onSitePauli hx u) (sNeg * Y * sNeg) * sPos) = _
    rw [hL_u, Matrix.mul_smul, Matrix.smul_mul, ← neg_smul]
    congr 1
    obtain ⟨Spos, hSpos⟩ := hsPos_emb
    obtain ⟨Sneg, hSneg⟩ := hsNeg_emb
    have hcuPos : sPos * onSitePauli hx u = onSitePauli hx u * sPos := by rw [hSpos]; exact hcomm_u u Spos
    have hcuNeg : sNeg * onSitePauli hx u = onSitePauli hx u * sNeg := by rw [hSneg]; exact hcomm_u u Sneg
    rw [Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · calc sPos * (onSitePauli hx u * (sNeg * Y * sNeg) * onSitePauli hx u) * sPos
          = (sPos * onSitePauli hx u) * sNeg * Y * sNeg * (onSitePauli hx u * sPos) := by simp only [Matrix.mul_assoc]
        _ = (onSitePauli hx u * sPos) * sNeg * Y * sNeg * (sPos * onSitePauli hx u) := by rw [hcuPos]
        _ = onSitePauli hx u * (sPos * sNeg) * Y * (sNeg * sPos) * onSitePauli hx u := by simp only [Matrix.mul_assoc]
        _ = onSitePauli hx u * Y * onSitePauli hx u := by rw [hinv_RL, hinv_LR, Matrix.mul_one, Matrix.mul_one]
    · calc sPos * (sNeg * Y * sNeg) * sPos
          = (sPos * sNeg) * Y * (sNeg * sPos) := by simp only [Matrix.mul_assoc]
        _ = Y := by rw [hinv_RL, hinv_LR, Matrix.one_mul, Matrix.mul_one]
  ext Y i j
  simp only [LinearMap.comp_apply, ckgParentSite, LinearMap.sum_apply, map_sum, Matrix.sum_apply]
  apply Finset.sum_congr rfl; intro u _
  congr 2
  rw [hcouple_eq u, hcouple_eq u]
  unfold symMulOp
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_smul, Matrix.smul_mul, smul_sub,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, smul_add]
  have hcf := hcomm_u u f_A
  rw [smul_comm ((1 / 2 : ℂ)) (-(ckgOverlap ckgFilterConst 0 0 : ℂ))]
  congr 1; congr 1
  simp only [Matrix.mul_assoc, hcf]
  have h1 : embedOp hA f_A * (onSitePauli hx u * (Y * onSitePauli hx u)) =
      onSitePauli hx u * (embedOp hA f_A * (Y * onSitePauli hx u)) := by
    rw [← Matrix.mul_assoc, hcf, Matrix.mul_assoc]
  have h2 : onSitePauli hx u * (Y * (onSitePauli hx u * embedOp hA f_A)) =
      onSitePauli hx u * (Y * (embedOp hA f_A * onSitePauli hx u)) := by rw [← hcf]
  rw [h1, h2]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Exact lifting identity for `secondTransportGen`:
`secondTransportGen (embedOp hA D_A) (embedOp hA W_A) (embedOp hA f_A) = liftSuperOpT72 hA (secondTransportGen D_A W_A f_A)`! -/
theorem secondTransportGen_embedOp_eq_liftSuperOp (FA : HyperbolicFourierFacts)
    {d q : ℕ} {A Λ : Finset (Site d)} (hA : A ⊆ Λ)
    {D_A : Op d q A} (hDA : D_A.IsHermitian) (W_A f_A : Op d q A) :
    secondTransportGen (embedOp hA D_A) (embedOp hA W_A) (embedOp hA f_A) =
      liftSuperOpT72 hA (secondTransportGen D_A W_A f_A) := by
  -- Show `SuperOpSupportedIn A hA (secondTransportGen ...)` with witness `secondTransportGen D_A W_A f_A`,
  -- then apply `liftSuperOp_restrictSuperOp_eq`!
  have hact : ∀ (X : Op d q A) (C : Op d q (Λ \ A)),
      secondTransportGen (embedOp hA D_A) (embedOp hA W_A) (embedOp hA f_A)
          (embedOp hA X * embedOp Finset.sdiff_subset C) =
        embedOp hA (secondTransportGen D_A W_A f_A X) * embedOp Finset.sdiff_subset C := by
    intro X C
    have hcomm_C : ∀ Z : Op d q A, embedOp Finset.sdiff_subset C * embedOp hA Z =
        embedOp hA Z * embedOp Finset.sdiff_subset C := fun Z =>
      embedOp_comm_of_disjoint Finset.sdiff_subset hA Finset.disjoint_sdiff.symm C Z
    have hcommW : commOp (embedOp hA W_A) (embedOp hA X * embedOp Finset.sdiff_subset C) =
        embedOp hA (commOp W_A X) * embedOp Finset.sdiff_subset C := by
      unfold commOp; simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hsub : embedOp hA (W_A * X - X * W_A) = embedOp hA (W_A * X) - embedOp hA (X * W_A) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, embedOp_add]; congr 1
        simpa using embedOp_smul hA (-1 : ℂ) (X * W_A)
      rw [hsub, embedOp_mul, embedOp_mul, Matrix.sub_mul]
      simp only [Matrix.mul_assoc, hcomm_C]
    have hsymf : ∀ Z : Op d q A, symMulOp (embedOp hA f_A) (embedOp hA Z * embedOp Finset.sdiff_subset C) =
        embedOp hA (symMulOp f_A Z) * embedOp Finset.sdiff_subset C := fun Z => by
      unfold symMulOp; simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [embedOp_smul, embedOp_add, embedOp_mul, embedOp_mul, Matrix.smul_mul, Matrix.add_mul]
      simp only [Matrix.mul_assoc, hcomm_C]
    -- Split `ckgParent (embedOp hA D_A)` into `A` and `Λ \ A`!
    have hbracket :
        ((symMulOp (embedOp hA f_A)).comp (-ckgParent (embedOp hA D_A)) -
          (-ckgParent (embedOp hA D_A)).comp (symMulOp (embedOp hA f_A)))
          (embedOp hA X * embedOp Finset.sdiff_subset C) =
        embedOp hA (((symMulOp f_A).comp (-ckgParent D_A) - (-ckgParent D_A).comp (symMulOp f_A)) X) *
          embedOp Finset.sdiff_subset C := by
      -- For `x ∈ Λ \ A`, `[symMulOp (embedOp hA f_A), ckgParentSite] = 0`!
      have hsum_comm :
          (symMulOp (embedOp hA f_A)).comp (ckgParent (embedOp hA D_A)) -
            (ckgParent (embedOp hA D_A)).comp (symMulOp (embedOp hA f_A)) =
          ∑ x ∈ A.attach,
            ((symMulOp (embedOp hA f_A)).comp (ckgParentSite (embedOp hA D_A) (hA x.2)) -
             (ckgParentSite (embedOp hA D_A) (hA x.2)).comp (symMulOp (embedOp hA f_A))) := by
        rw [ckgParent_eq_sum_sites]
        have hcompL : (symMulOp (embedOp hA f_A)).comp (∑ x ∈ Λ.attach, ckgParentSite (embedOp hA D_A) x.2) =
            ∑ x ∈ Λ.attach, (symMulOp (embedOp hA f_A)).comp (ckgParentSite (embedOp hA D_A) x.2) := by
          ext Z a b; simp [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
        have hcompR : (∑ x ∈ Λ.attach, ckgParentSite (embedOp hA D_A) x.2).comp (symMulOp (embedOp hA f_A)) =
            ∑ x ∈ Λ.attach, (ckgParentSite (embedOp hA D_A) x.2).comp (symMulOp (embedOp hA f_A)) := by
          ext Z a b; simp [LinearMap.comp_apply, LinearMap.sum_apply]
        rw [hcompL, hcompR, ← Finset.sum_sub_distrib]
        let g : Site d → SuperOp d q Λ := fun x =>
          if hx : x ∈ Λ then
            (symMulOp (embedOp hA f_A)).comp (ckgParentSite (embedOp hA D_A) hx) -
              (ckgParentSite (embedOp hA D_A) hx).comp (symMulOp (embedOp hA f_A))
          else 0
        have hL : ∑ x ∈ Λ.attach, ((symMulOp (embedOp hA f_A)).comp (ckgParentSite (embedOp hA D_A) x.2) -
            (ckgParentSite (embedOp hA D_A) x.2).comp (symMulOp (embedOp hA f_A))) = ∑ x ∈ Λ, g x := by
          rw [← Finset.sum_attach (s := Λ) (f := g)]
          apply Finset.sum_congr rfl; intro x _; simp [g, x.2]
        have hR : ∑ x ∈ A.attach, ((symMulOp (embedOp hA f_A)).comp (ckgParentSite (embedOp hA D_A) (hA x.2)) -
            (ckgParentSite (embedOp hA D_A) (hA x.2)).comp (symMulOp (embedOp hA f_A))) = ∑ x ∈ A, g x := by
          rw [← Finset.sum_attach (s := A) (f := g)]
          apply Finset.sum_congr rfl; intro x _; simp [g, hA x.2]
        rw [hL, hR]
        symm
        apply Finset.sum_subset hA
        intro x hxΛ hxA
        simp only [g, hxΛ, ↓reduceDIte]
        rw [ckgParentSite_disjoint_comm_symMulOp hA FA hDA hxΛ hxA f_A, sub_self]
      have hneg_br :
          (symMulOp (embedOp hA f_A)).comp (-ckgParent (embedOp hA D_A)) -
            (-ckgParent (embedOp hA D_A)).comp (symMulOp (embedOp hA f_A)) =
          -((symMulOp (embedOp hA f_A)).comp (ckgParent (embedOp hA D_A)) -
            (ckgParent (embedOp hA D_A)).comp (symMulOp (embedOp hA f_A))) := by
        ext Z a b; simp [LinearMap.comp_apply, map_neg]; abel
      have hneg_brA :
          ((symMulOp f_A).comp (-ckgParent D_A) - (-ckgParent D_A).comp (symMulOp f_A)) X =
          -∑ x ∈ A.attach,
            (symMulOp f_A (ckgParentSite D_A x.2 X) - ckgParentSite D_A x.2 (symMulOp f_A X)) := by
        rw [ckgParent_eq_sum_sites]
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply,
          LinearMap.sum_apply, map_neg, map_sum, Finset.sum_sub_distrib]; abel
      rw [hneg_br, hsum_comm, hneg_brA]
      simp only [LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.comp_apply]
      have hneg_emb : ∀ M : Op d q A, embedOp hA (-M) = -embedOp hA M := fun M => by
        simpa using embedOp_smul hA (-1 : ℂ) M
      rw [hneg_emb, Matrix.neg_mul]
      congr 1
      let embL : Op d q A →ₗ[ℂ] Op d q Λ :=
        { toFun := embedOp hA, map_add' := embedOp_add hA, map_smul' := embedOp_smul hA }
      change _ = embL (∑ x ∈ A.attach, _) * _
      rw [map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro x _
      change symMulOp (embedOp hA f_A) (ckgParentSite (embedOp hA D_A) (hA x.2)
          (embedOp hA X * embedOp Finset.sdiff_subset C)) -
        ckgParentSite (embedOp hA D_A) (hA x.2) (symMulOp (embedOp hA f_A)
          (embedOp hA X * embedOp Finset.sdiff_subset C)) =
        embedOp hA (symMulOp f_A (ckgParentSite D_A x.2 X) - ckgParentSite D_A x.2 (symMulOp f_A X)) *
          embedOp Finset.sdiff_subset C
      rw [ckgParentSite_embedOp_action FA hA hDA x.2 X C, hsymf, hsymf,
        ckgParentSite_embedOp_action FA hA hDA x.2 (symMulOp f_A X) C]
      have hsub_emb : embedOp hA (symMulOp f_A (ckgParentSite D_A x.2 X) - ckgParentSite D_A x.2 (symMulOp f_A X)) =
          embedOp hA (symMulOp f_A (ckgParentSite D_A x.2 X)) - embedOp hA (ckgParentSite D_A x.2 (symMulOp f_A X)) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, embedOp_add]; congr 1
        simpa using embedOp_smul hA (-1 : ℂ) _
      rw [hsub_emb, Matrix.sub_mul]
    unfold secondTransportGen
    simp only [LinearMap.add_apply]
    rw [hcommW, hbracket, embedOp_add, Matrix.add_mul]
  have hsupp : SuperOpSupportedIn A hA (secondTransportGen (embedOp hA D_A) (embedOp hA W_A) (embedOp hA f_A)) :=
    ⟨secondTransportGen D_A W_A f_A, hact⟩
  have hreq : restrictSuperOp hA (secondTransportGen (embedOp hA D_A) (embedOp hA W_A) (embedOp hA f_A)) =
      secondTransportGen D_A W_A f_A := by
    ext X a b
    have h1 := hact X 1
    simp only [embedOp_one, Matrix.mul_one] at h1
    change (((2 : ℂ) ^ (q * (Λ \ A).card))⁻¹ •
      partialTrace (X := A) (secondTransportGen (embedOp hA D_A) (embedOp hA W_A) (embedOp hA f_A) (embedOp hA X))) a b =
      secondTransportGen D_A W_A f_A X a b
    rw [h1]
    have hpt : partialTrace (X := A) (embedOp hA (secondTransportGen D_A W_A f_A X)) =
        ((2 : ℂ) ^ (q * (Λ \ A).card)) • secondTransportGen D_A W_A f_A X := by
      ext u v
      simp only [partialTrace, embedOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      have hall : ∀ c : Config d q (Λ \ A), ∀ i : Λ, i.1 ∉ A → mergeConfig u c i = mergeConfig v c i :=
        fun c i hi => by simp [mergeConfig, hi]
      have hterm : ∀ c : Config d q (Λ \ A),
          (if ∀ i : Λ, i.1 ∉ A → mergeConfig u c i = mergeConfig v c i then
            secondTransportGen D_A W_A f_A X (fun y => mergeConfig u c ⟨y.1, hA y.2⟩) (fun y => mergeConfig v c ⟨y.1, hA y.2⟩)
           else 0) = secondTransportGen D_A W_A f_A X u v := fun c => by
        rw [ite_eq_left_iff.mpr fun h => absurd (hall c) h]
        have hu : (fun y : A => mergeConfig u c ⟨y.1, hA y.2⟩) = u := by funext y; simp [mergeConfig, y.2]
        have hv : (fun y : A => mergeConfig v c ⟨y.1, hA y.2⟩) = v := by funext y; simp [mergeConfig, y.2]
        rw [hu, hv]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_pi,
        Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← pow_mul]
      push_cast; rfl
    rw [hpt, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul]
  rw [← hreq]
  exact (liftSuperOp_restrictSuperOp_eq hA hsupp).symm

/-! #### Uniform `opNorm` bound on the Poisson integral and stretched-exponential localization of `f` and `secondTransportGen` -/

lemma integrableOn_exp_neg_sqrt_Ici {c : ℝ} (hc : 0 < c) :
    MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-c * Real.sqrt t)) (Set.Ici (0 : ℝ)) ∧
    ∫ t in Set.Ici (0 : ℝ), Real.exp (-c * Real.sqrt t) ≤ 2 / c ^ 2 := by
  let F : ℝ → ℝ := fun t => -(2 / c ^ 2) * (c * Real.sqrt t + 1) * Real.exp (-c * Real.sqrt t)
  have hF_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt F (Real.exp (-c * Real.sqrt t)) t := by
    intro t ht
    have ht0 : 0 < t := ht
    have hsq : HasDerivAt Real.sqrt ((2 * Real.sqrt t)⁻¹) t := by
      have h1 := (hasDerivAt_id t).rpow_const (p := (1 / 2 : ℝ)) (Or.inl ht0.ne')
      refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => Real.sqrt_eq_rpow x)).congr_deriv ?_
      have hneg : t ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt t)⁻¹ := by
        rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow]
      simp only [id_eq]
      rw [hneg]; ring
    have hlin : HasDerivAt (fun x => c * Real.sqrt x + 1) (c * (2 * Real.sqrt t)⁻¹) t := by
      have h1 := (hsq.const_mul c).add_const (1 : ℝ)
      exact h1
    have hexp : HasDerivAt (fun x => Real.exp (-c * Real.sqrt x))
        (Real.exp (-c * Real.sqrt t) * (-c * (2 * Real.sqrt t)⁻¹)) t :=
      (hsq.const_mul (-c)).exp
    have hmul := (hlin.const_mul (-(2 / c ^ 2))).mul hexp
    refine hmul.congr_deriv ?_
    have hrt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
    have hsq2 : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
    field_simp [hc.ne', hrt]
    ring
  have hF_tendsto : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hbound : ∀ t : ℝ, 0 ≤ t → ‖F t‖ ≤ (4 / c ^ 2) * Real.exp (-(c / 2) * Real.sqrt t) := fun t ht => by
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 / c ^ 2),
        abs_of_pos (by positivity : 0 < c * Real.sqrt t + 1), abs_of_pos (Real.exp_pos _)]
      have hlin : c * Real.sqrt t + 1 ≤ 2 * Real.exp ((c / 2) * Real.sqrt t) := by
        have h1 := Real.add_one_le_exp ((c / 2) * Real.sqrt t)
        linarith
      calc (2 / c ^ 2) * (c * Real.sqrt t + 1) * Real.exp (-c * Real.sqrt t)
          ≤ (2 / c ^ 2) * (2 * Real.exp ((c / 2) * Real.sqrt t)) * Real.exp (-c * Real.sqrt t) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlin (by positivity)) (Real.exp_pos _).le
        _ = (4 / c ^ 2) * (Real.exp ((c / 2) * Real.sqrt t) * Real.exp (-c * Real.sqrt t)) := by ring
        _ = (4 / c ^ 2) * Real.exp (-(c / 2) * Real.sqrt t) := by rw [← Real.exp_add]; congr 2; ring
    have hlim_exp : Filter.Tendsto (fun t : ℝ => (4 / c ^ 2) * Real.exp (-(c / 2) * Real.sqrt t))
        Filter.atTop (nhds 0) := by
      have hsq_top : Filter.Tendsto Real.sqrt Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b; refine ⟨max 0 b ^ 2, fun x hx => ?_⟩
        calc b ≤ max 0 b := le_max_right _ _
          _ = Real.sqrt (max 0 b ^ 2) := (Real.sqrt_sq (le_max_left _ _)).symm
          _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
      have hneg_top : Filter.Tendsto (fun t : ℝ => -(c / 2) * Real.sqrt t) Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (by linarith) hsq_top
      have h0 : Filter.Tendsto (fun t : ℝ => Real.exp (-(c / 2) * Real.sqrt t)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp hneg_top
      simpa using h0.const_mul (4 / c ^ 2)
    exact squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨0, hbound⟩) hlim_exp
  have hF_cont : Continuous F := by
    dsimp only [F]
    exact ((continuous_const.mul ((continuous_const.mul Real.continuous_sqrt).add continuous_const)).mul
      (Real.continuous_exp.comp (continuous_const.mul Real.continuous_sqrt)))
  have h_Ioi : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-c * Real.sqrt t)) (Set.Ioi (0 : ℝ)) := by
    refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded (I := 2 / c ^ 2) (a := (0 : ℝ))
      (fun T => (Real.continuous_exp.comp (continuous_const.mul Real.continuous_sqrt)).integrableOn_Ioc)
      Filter.tendsto_id (Filter.eventually_atTop.mpr ⟨1, fun T hT => ?_⟩)
    have hpos_int : ∫ t in (0 : ℝ)..T, ‖Real.exp (-c * Real.sqrt t)‖ = ∫ t in (0 : ℝ)..T, Real.exp (-c * Real.sqrt t) := by
      congr 1; funext t; rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    simp only [id_eq]
    rw [hpos_int]
    have hftc : ∫ t in (0 : ℝ)..T, Real.exp (-c * Real.sqrt t) = F T - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
        hF_cont.continuousOn (fun t ht => hF_deriv t ht.1)
        ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_sqrt)).intervalIntegrable 0 T)
    rw [hftc]
    have hF0 : F 0 = -(2 / c ^ 2) := by simp [F]
    have hFT : F T ≤ 0 := by
      dsimp only [F]
      have h1 : 0 ≤ (2 / c ^ 2) * (c * Real.sqrt T + 1) * Real.exp (-c * Real.sqrt T) := by positivity
      linarith
    linarith
  have h_Ici : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-c * Real.sqrt t)) (Set.Ici (0 : ℝ)) :=
    h_Ioi.congr_set_ae MeasureTheory.Ioi_ae_eq_Ici.symm
  refine ⟨h_Ici, ?_⟩
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
  have hlim1 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 h_Ioi Filter.tendsto_id
  have hlim2 : Filter.Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, Real.exp (-c * Real.sqrt t))
      Filter.atTop (nhds (2 / c ^ 2)) := by
    have hF0 : F 0 = -(2 / c ^ 2) := by simp [F]
    have hev : ∀ᶠ T in Filter.atTop, ∫ t in (0 : ℝ)..T, Real.exp (-c * Real.sqrt t) = F T - F 0 :=
      Filter.eventually_atTop.mpr ⟨1, fun T hT =>
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
          hF_cont.continuousOn (fun t ht => hF_deriv t ht.1)
          ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_sqrt)).intervalIntegrable 0 T)⟩
    have hsub : Filter.Tendsto (fun T => F T - F 0) Filter.atTop (nhds (0 - F 0)) :=
      hF_tendsto.sub tendsto_const_nhds
    have hsub' : Filter.Tendsto (fun T => F T - F 0) Filter.atTop (nhds (2 / c ^ 2)) := by
      simpa only [hF0, sub_neg_eq_add, zero_add] using hsub
    exact hsub'.congr' (hev.mono fun T h => h.symm)
  exact le_of_eq (tendsto_nhds_unique hlim1 hlim2)

/-- Isometric lower bound for `embedOp`: `opNorm M ≤ opNorm (embedOp hB M)`. -/
private lemma opNorm_le_opNorm_embedOp_t72a {d q : ℕ} {B Λ : Finset (Site d)} (hB : B ⊆ Λ)
    (M : Op d q B) : opNorm M ≤ opNorm (embedOp hB M) := by
  haveI : Nonempty (Config d q Λ) := ⟨fun _ => ⟨0, by positivity⟩⟩
  rw [opNorm, opNorm, Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _)
  intro v
  let zeroSpin : Fin (2 ^ q) := ⟨0, by positivity⟩
  let isZeroOut : Config d q Λ → Prop := fun a => ∀ i : Λ, i.1 ∉ B → a i = zeroSpin
  let w : EuclideanSpace ℂ (Config d q Λ) := WithLp.toLp 2 (fun a : Config d q Λ =>
    if isZeroOut a then v.ofLp (fun i => a ⟨i.1, hB i.2⟩) else 0)
  let extCfg : Config d q B → Config d q Λ := fun c i =>
    if hi : i.1 ∈ B then c ⟨i.1, hi⟩ else zeroSpin
  have hext_inj : Function.Injective extCfg := fun c₁ c₂ h => by
    funext i
    have hi := congr_fun h ⟨i.1, hB i.2⟩
    simpa [extCfg, i.2] using hi
  have hext_out : ∀ c, isZeroOut (extCfg c) := fun c i hi => by simp [extCfg, hi]
  have hext_res : ∀ c, (fun i : B => extCfg c ⟨i.1, hB i.2⟩) = c := fun c => by
    funext i; simp [extCfg, i.2]
  have hout_eq : ∀ a : Config d q Λ, isZeroOut a → extCfg (fun i => a ⟨i.1, hB i.2⟩) = a := fun a ha => by
    funext i
    by_cases hi : i.1 ∈ B
    · simp [extCfg, hi]
    · simp [extCfg, hi, ha i hi]
  have hw_norm : ‖w‖ = ‖v‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    have hsum : ∑ a : Config d q Λ, ‖w.ofLp a‖ ^ 2 = ∑ c : Config d q B, ‖v.ofLp c‖ ^ 2 := by
      have h1 : ∑ a : Config d q Λ, ‖w.ofLp a‖ ^ 2 =
          ∑ a ∈ Finset.univ.filter (fun a : Config d q Λ => isZeroOut a), ‖w.ofLp a‖ ^ 2 := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro a _ ha
        have hna : ¬ isZeroOut a := fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [w, hna]
      rw [h1]
      refine Finset.sum_bij (fun a _ => fun i : B => a ⟨i.1, hB i.2⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro a₁ ha₁ a₂ ha₂ h
        have h1' := hout_eq a₁ (Finset.mem_filter.mp ha₁).2
        have h2' := hout_eq a₂ (Finset.mem_filter.mp ha₂).2
        rw [← h1', ← h2', h]
      · intro c _
        exact ⟨extCfg c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hext_out c⟩, hext_res c⟩
      · intro a ha
        simp [w, (Finset.mem_filter.mp ha).2]
    exact hsum
  have hMv_norm : ‖Matrix.toEuclideanLin M v‖ = ‖Matrix.toEuclideanLin (embedOp hB M) w‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    have hmul_val : ∀ a : Config d q Λ, (Matrix.toEuclideanLin (embedOp hB M) w).ofLp a =
        if isZeroOut a then (Matrix.toEuclideanLin M v).ofLp (fun i => a ⟨i.1, hB i.2⟩) else 0 := fun a => by
      change ∑ b : Config d q Λ, embedOp hB M a b * w.ofLp b = _
      by_cases ha : isZeroOut a
      · rw [ite_eq_left_iff.mpr fun h => absurd ha h]
        have h1 : ∑ b : Config d q Λ, embedOp hB M a b * w.ofLp b =
            ∑ b ∈ Finset.univ.filter (fun b : Config d q Λ => isZeroOut b), embedOp hB M a b * w.ofLp b := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro b _ hb
          have hnb : ¬ isZeroOut b := fun h => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [w, hnb]
        rw [h1]
        change _ = ∑ c : Config d q B, M (fun i => a ⟨i.1, hB i.2⟩) c * v.ofLp c
        refine Finset.sum_bij (fun b _ => fun i : B => b ⟨i.1, hB i.2⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro b₁ hb₁ b₂ hb₂ h
          rw [← hout_eq b₁ (Finset.mem_filter.mp hb₁).2, ← hout_eq b₂ (Finset.mem_filter.mp hb₂).2, h]
        · intro c _
          exact ⟨extCfg c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hext_out c⟩, hext_res c⟩
        · intro b hb
          have hb_out := (Finset.mem_filter.mp hb).2
          have hall : ∀ i : Λ, i.1 ∉ B → a i = b i := fun i hi => by rw [ha i hi, hb_out i hi]
          unfold embedOp; simp only [Matrix.of_apply]
          rw [ite_eq_left_iff.mpr fun h => absurd hall h]
          simp [w, hb_out]
      · rw [ite_eq_right_iff.mpr fun h => absurd h ha]
        apply Finset.sum_eq_zero; intro b _
        by_cases hb : isZeroOut b
        · have hnotall : ¬ ∀ i : Λ, i.1 ∉ B → a i = b i := fun hall =>
            ha fun i hi => by rw [hall i hi, hb i hi]
          unfold embedOp; simp only [Matrix.of_apply]
          rw [ite_eq_right_iff.mpr fun h => absurd h hnotall, zero_mul]
        · simp [w, hb]
    have h1 : ∑ a : Config d q Λ, ‖(Matrix.toEuclideanLin (embedOp hB M) w).ofLp a‖ ^ 2 =
        ∑ a ∈ Finset.univ.filter (fun a : Config d q Λ => isZeroOut a),
          ‖(Matrix.toEuclideanLin (embedOp hB M) w).ofLp a‖ ^ 2 := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro a _ ha
      have hna : ¬ isZeroOut a := fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [hmul_val a, hna]
    rw [h1]
    symm
    refine Finset.sum_bij (fun a _ => fun i : B => a ⟨i.1, hB i.2⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a₁ ha₁ a₂ ha₂ h
      rw [← hout_eq a₁ (Finset.mem_filter.mp ha₁).2, ← hout_eq a₂ (Finset.mem_filter.mp ha₂).2, h]
    · intro c _
      exact ⟨extCfg c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hext_out c⟩, hext_res c⟩
    · intro a ha
      simp [hmul_val a, (Finset.mem_filter.mp ha).2]
  change ‖Matrix.toEuclideanLin M v‖ ≤ _
  rw [hMv_norm, ← hw_norm]
  exact ContinuousLinearMap.le_opNorm ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (embedOp hB M)) w

/-- Uniform `opNorm` bound on the Poisson integral `P = ∫_{t ≥ 0} evolveHeis D t X`
for any centered observable `X` with exponential ball tails, using `Lemma 7.1(a)`. -/
theorem opNorm_poisson_le_of_exp_tails {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J) (CDL : SamplerFacts d q r₀ J)
    (C_71 c_71 C_x c_x : ℝ) (hC71 : 0 < C_71) (hc71 : 0 < c_71) (hCx : 0 < C_x) (hcx : 0 < c_x)
    (h71a : ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
      ∀ (y : Site d) (_hy : y ∈ Λ) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
        let D := partialInsertionHam I Λ y s
        let σ := gibbsState D
        ∀ (x : Site d) (_hx : x ∈ Λ) (r : ℕ) (O : Op d q (ball Λ x r)) (t : ℝ),
          C_71 * (1 + (r : ℝ)) ≤ t →
          let Oe := embedOp (Finset.filter_subset _ _) O
          let centered := Oe - (σ * Oe).trace • (1 : Op d q Λ)
          opNorm (evolveHeis D t centered) ≤ C_71 * Real.exp (-c_71 * Real.sqrt t) * opNorm O) :
    ∃ C_P : ℝ, 0 < C_P ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
        ∀ (z : Site d), z ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          let D := partialInsertionHam I Λ z s
          let σ := gibbsState D
          ∀ (X : Op d q Λ), (σ * X).trace = 0 → opNorm X ≤ C_x →
            (∀ r : ℕ, ∃ Xr : Op d q (ball Λ z r),
              opNorm (X - embedOp (Finset.filter_subset _ _) Xr) ≤ C_x * Real.exp (-c_x * (r : ℝ))) →
            MeasureTheory.IntegrableOn (fun t : ℝ => evolveHeis D t X) (Set.Ici (0 : ℝ)) →
            opNorm (∫ t in Set.Ici (0 : ℝ), evolveHeis D t X) ≤ C_P := by
  have hsumm : Summable (fun k : ℕ => (1 + (k : ℝ)) * Real.exp (-c_x * (k : ℝ))) := by
    simpa [Real.rpow_one] using summable_rpow_mul_exp_neg_rpow (p := 1) hcx one_pos
  let S_lin : ℝ := ∑' k : ℕ, (1 + (k : ℝ)) * Real.exp (-c_x * (k : ℝ))
  have hS_nn : 0 ≤ S_lin := tsum_nonneg fun _ => by positivity
  let K_tail : ℝ := 2 * C_71 + C_71 * (2 / c_71 ^ 2)
  let C_P : ℝ := 4 * C_x * K_tail * (1 + Real.exp c_x * S_lin) + 1
  refine ⟨C_P, by positivity, ?_⟩
  intro I Λ hFam z hz s hs D σ X htr0 hXnorm happrox hintX
  haveI : Nonempty (Config d q Λ) := ⟨fun _ => ⟨0, by positivity⟩⟩
  have hD : D.IsHermitian := partialInsertionHam_isHermitian I Λ z s
  have hσ_tr : σ.trace = 1 := gibbsState_trace_one hD
  have htr_norm : ∀ M : Op d q Λ, ‖(σ * M).trace‖ ≤ opNorm M := fun M => by
    rw [Matrix.trace_mul_comm]
    have hst := gibbsState_isState hD
    have h1 := norm_trace_mul_le_opNorm_mul_trNorm_herm M hst.1.isHermitian
    rwa [trNorm_isState hst, mul_one] at h1
  classical
  choose Xr hXr using happrox
  let L : ℕ := diam Λ + 1
  -- Telescoping decomposition `X = ∑_{k=0}^L embedOp (ball Λ z k) (S_loc k)`!
  have hball_sub : ∀ k : ℕ, ball Λ z k ⊆ ball Λ z (k + 1) := fun k u hu =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, le_trans (Finset.mem_filter.mp hu).2 (Nat.le_succ k)⟩
  have hball_L : ball Λ z L = Λ := ball_eq_univ_of_diam_le hz (Nat.le_succ (diam Λ))
  let S_loc : ∀ k : ℕ, Op d q (ball Λ z k) := fun k =>
    match k with
    | 0 => Xr 0
    | j + 1 =>
      if hlt : j + 1 < L then Xr (j + 1) - embedOp (hball_sub j) (Xr j)
      else if heq : j + 1 = L then
        let X_L : Op d q (ball Λ z (j + 1)) := Matrix.of fun a b =>
          X (fun i => a ⟨i.1, by rw [heq, hball_L]; exact i.2⟩)
            (fun i => b ⟨i.1, by rw [heq, hball_L]; exact i.2⟩)
        X_L - embedOp (hball_sub j) (Xr j)
      else 0
  have hball_sub_Λ : ∀ k : ℕ, ball Λ z k ⊆ Λ := fun k => Finset.filter_subset _ _
  have hXL_eq : ∀ (j : ℕ) (hj : j + 1 = L),
      embedOp (hball_sub_Λ (j + 1)) (Matrix.of fun (a b : Config d q (ball Λ z (j + 1))) =>
        X (fun i => a ⟨i.1, by rw [hj, hball_L]; exact i.2⟩)
          (fun i => b ⟨i.1, by rw [hj, hball_L]; exact i.2⟩)) = X := fun j hj => by
    ext a b
    simp only [embedOp, Matrix.of_apply]
    have hall : ∀ i : Λ, i.1 ∉ ball Λ z (j + 1) → a i = b i := fun i hi => by
      exfalso; apply hi; rw [hj, hball_L]; exact i.2
    rw [ite_eq_left_iff.mpr fun h => absurd hall h]
  have htr_ball : ∀ j : ℕ,
      embedOp (hball_sub_Λ (j + 1)) (embedOp (hball_sub j) (Xr j)) =
        embedOp (hball_sub_Λ j) (Xr j) := fun j =>
    (embedOp_trans (hball_sub j) (hball_sub_Λ (j + 1)) (Xr j)).symm
  have hsum_S : ∑ k ∈ Finset.range (L + 1), embedOp (Finset.filter_subset _ _) (S_loc k) = X := by
    have htele : ∀ k : ℕ, k ≤ L →
        ∑ r ∈ Finset.range k, embedOp (Finset.filter_subset _ _) (S_loc r) =
          if k = 0 then 0 else embedOp (Finset.filter_subset _ _) (Xr (k - 1)) := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hk)]
        cases k with
        | zero => simp [S_loc]
        | succ j =>
          have hlt : j + 1 < L := Nat.lt_of_succ_le hk
          simp only [S_loc, hlt, ↓reduceDIte, Nat.succ_ne_zero, ↓reduceIte]
          have hsub_e : embedOp (hball_sub_Λ (j + 1)) (Xr (j + 1) - embedOp (hball_sub j) (Xr j)) =
              embedOp (hball_sub_Λ (j + 1)) (Xr (j + 1)) - embedOp (hball_sub_Λ j) (Xr j) := by
            rw [sub_eq_add_neg, embedOp_add (hball_sub_Λ (j + 1)),
              show embedOp (hball_sub_Λ (j + 1)) (-embedOp (hball_sub j) (Xr j)) =
                -embedOp (hball_sub_Λ (j + 1)) (embedOp (hball_sub j) (Xr j)) by
                simpa using embedOp_smul (hball_sub_Λ (j + 1)) (-1 : ℂ) _,
              htr_ball j, ← sub_eq_add_neg]
          change embedOp (hball_sub_Λ j) (Xr j) + embedOp (hball_sub_Λ (j + 1)) (Xr (j + 1) - embedOp (hball_sub j) (Xr j)) =
            embedOp (hball_sub_Λ (j + 1)) (Xr (j + 1))
          rw [hsub_e]; abel
    rw [Finset.sum_range_succ, htele L le_rfl]
    have hLne : L ≠ 0 := Nat.succ_ne_zero _
    rw [ite_eq_right_iff.mpr fun h => absurd h hLne]
    cases hL_eq : L with
    | zero => exact absurd hL_eq hLne
    | succ j =>
      have hnotlt : ¬ j + 1 < L := by omega
      have heq : j + 1 = L := hL_eq.symm
      simp only [S_loc, hnotlt, ↓reduceDIte]
      simp only [heq, ↓reduceDIte]
      have hsub_e : embedOp (hball_sub_Λ (j + 1))
          ((Matrix.of fun (a b : Config d q (ball Λ z (j + 1))) =>
            X (fun i => a ⟨i.1, by rw [heq, hball_L]; exact i.2⟩)
              (fun i => b ⟨i.1, by rw [heq, hball_L]; exact i.2⟩)) -
            embedOp (hball_sub j) (Xr j)) =
          X - embedOp (hball_sub_Λ j) (Xr j) := by
        rw [sub_eq_add_neg, embedOp_add (hball_sub_Λ (j + 1)), hXL_eq j heq,
          show embedOp (hball_sub_Λ (j + 1)) (-embedOp (hball_sub j) (Xr j)) =
            -embedOp (hball_sub_Λ (j + 1)) (embedOp (hball_sub j) (Xr j)) by
            simpa using embedOp_smul (hball_sub_Λ (j + 1)) (-1 : ℂ) _,
          htr_ball j, ← sub_eq_add_neg]
      rw [Nat.add_sub_cancel]
      change embedOp (hball_sub_Λ j) (Xr j) +
        embedOp (hball_sub_Λ (j + 1))
          ((Matrix.of fun (a b : Config d q (ball Λ z (j + 1))) =>
            X (fun i => a ⟨i.1, by rw [heq, hball_L]; exact i.2⟩)
              (fun i => b ⟨i.1, by rw [heq, hball_L]; exact i.2⟩)) -
            embedOp (hball_sub j) (Xr j)) = X
      rw [hsub_e]; abel
  -- Center each shell `C_k := embedOp (S_loc k) - (Tr σ (embedOp (S_loc k))) • 1`; their sum is STILL `X`!
  let C_k : ℕ → Op d q Λ := fun k =>
    let Oe := embedOp (Finset.filter_subset _ _) (S_loc k)
    Oe - (σ * Oe).trace • (1 : Op d q Λ)
  have hsum_C : ∑ k ∈ Finset.range (L + 1), C_k k = X := by
    dsimp only [C_k]
    rw [Finset.sum_sub_distrib, hsum_S, ← Finset.sum_smul]
    have htr_sum : ∑ k ∈ Finset.range (L + 1), (σ * embedOp (Finset.filter_subset _ _) (S_loc k)).trace = 0 := by
      rw [← Matrix.trace_sum, ← Matrix.mul_sum, hsum_S, htr0]
    rw [htr_sum, zero_smul, sub_zero]
  -- Bound `opNorm (S_loc k)` for each `k ≤ L`!
  have hS_norm : ∀ k ∈ Finset.range (L + 1),
      opNorm (S_loc k) ≤ if k = 0 then 2 * C_x else 2 * C_x * Real.exp (-c_x * ((k - 1 : ℕ) : ℝ)) := by
    intro k hk
    have hkL : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    cases k with
    | zero =>
      simp only [↓reduceIte, S_loc]
      have h0 := hXr 0; simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h0
      have hle : opNorm (embedOp (Finset.filter_subset _ _) (Xr 0)) ≤ 2 * C_x := by
        rw [show embedOp (Finset.filter_subset _ _) (Xr 0) = X - (X - embedOp (Finset.filter_subset _ _) (Xr 0)) by abel]
        exact le_trans (opNorm_sub_le _ _) (by linarith)
      exact le_trans (opNorm_le_opNorm_embedOp_t72a _ (Xr 0)) hle
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      refine le_trans (opNorm_le_opNorm_embedOp_t72a (hball_sub_Λ (j + 1)) (S_loc (j + 1))) ?_
      by_cases hlt : j + 1 < L
      · simp only [S_loc, hlt, ↓reduceDIte]
        have hsub_e : embedOp (hball_sub_Λ (j + 1)) (Xr (j + 1) - embedOp (hball_sub j) (Xr j)) =
            (X - embedOp (hball_sub_Λ j) (Xr j)) - (X - embedOp (hball_sub_Λ (j + 1)) (Xr (j + 1))) := by
          rw [sub_eq_add_neg, embedOp_add (hball_sub_Λ (j + 1)),
            show embedOp (hball_sub_Λ (j + 1)) (-embedOp (hball_sub j) (Xr j)) =
              -embedOp (hball_sub_Λ (j + 1)) (embedOp (hball_sub j) (Xr j)) by
              simpa using embedOp_smul (hball_sub_Λ (j + 1)) (-1 : ℂ) _,
            htr_ball j]; abel
        rw [hsub_e]
        have h1 := hXr j
        have h2 := hXr (j + 1)
        have hexp_m : Real.exp (-c_x * ((j + 1 : ℕ) : ℝ)) ≤ Real.exp (-c_x * (j : ℝ)) :=
          Real.exp_le_exp.mpr (by push_cast; nlinarith)
        calc opNorm _ ≤ opNorm (X - embedOp (Finset.filter_subset _ _) (Xr j)) +
                opNorm (X - embedOp (Finset.filter_subset _ _) (Xr (j + 1))) := opNorm_sub_le _ _
          _ ≤ C_x * Real.exp (-c_x * (j : ℝ)) + C_x * Real.exp (-c_x * ((j + 1 : ℕ) : ℝ)) := add_le_add h1 h2
          _ ≤ C_x * Real.exp (-c_x * (j : ℝ)) + C_x * Real.exp (-c_x * (j : ℝ)) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hexp_m hCx.le)
          _ = 2 * C_x * Real.exp (-c_x * (j : ℝ)) := by ring
      · have heq : j + 1 = L := by omega
        simp only [S_loc, hlt, ↓reduceDIte]
        simp only [heq, ↓reduceDIte]
        have hsub_e : embedOp (hball_sub_Λ (j + 1))
            ((Matrix.of fun (a b : Config d q (ball Λ z (j + 1))) =>
              X (fun i => a ⟨i.1, by rw [heq, hball_L]; exact i.2⟩)
                (fun i => b ⟨i.1, by rw [heq, hball_L]; exact i.2⟩)) -
              embedOp (hball_sub j) (Xr j)) =
            X - embedOp (hball_sub_Λ j) (Xr j) := by
          rw [sub_eq_add_neg, embedOp_add (hball_sub_Λ (j + 1)), hXL_eq j heq,
            show embedOp (hball_sub_Λ (j + 1)) (-embedOp (hball_sub j) (Xr j)) =
              -embedOp (hball_sub_Λ (j + 1)) (embedOp (hball_sub j) (Xr j)) by
              simpa using embedOp_smul (hball_sub_Λ (j + 1)) (-1 : ℂ) _,
            htr_ball j, ← sub_eq_add_neg]
        rw [hsub_e]
        exact le_trans (hXr j) (by linarith [mul_pos hCx (Real.exp_pos (-c_x * (j : ℝ)))])
  -- Each shell `C_k` has integrable `t ↦ evolveHeis D t (C_k k)` with integral norm `≤ (1 + k) * K_tail * opNorm (S_loc k)`!
  have hCk_int_bd : ∀ k : ℕ,
      MeasureTheory.IntegrableOn (fun t : ℝ => evolveHeis D t (C_k k)) (Set.Ici (0 : ℝ)) ∧
      opNorm (∫ t in Set.Ici (0 : ℝ), evolveHeis D t (C_k k)) ≤ (1 + (k : ℝ)) * K_tail * opNorm (S_loc k) := by
    intro k
    let Tk : ℝ := C_71 * (1 + (k : ℝ))
    have hTk_pos : 0 < Tk := by positivity
    let bnd : ℝ → ℝ := fun t =>
      if t < Tk then 2 * opNorm (S_loc k) else C_71 * Real.exp (-c_71 * Real.sqrt t) * opNorm (S_loc k)
    have hbnd_int : MeasureTheory.IntegrableOn bnd (Set.Ici (0 : ℝ)) := by
      have h1 : MeasureTheory.IntegrableOn (fun _ : ℝ => 2 * opNorm (S_loc k)) (Set.Ico (0 : ℝ) Tk) :=
        MeasureTheory.integrableOn_const (by simp)
      have h2 : MeasureTheory.IntegrableOn (fun t : ℝ => C_71 * Real.exp (-c_71 * Real.sqrt t) * opNorm (S_loc k))
          (Set.Ici Tk) :=
        (((integrableOn_exp_neg_sqrt_Ici hc71).1.mono_set (Set.Ici_subset_Ici.mpr hTk_pos.le)).const_mul C_71).mul_const _
      have hunion : Set.Ici (0 : ℝ) = Set.Ico (0 : ℝ) Tk ∪ Set.Ici Tk :=
        (Set.Ico_union_Ici_eq_Ici hTk_pos.le).symm
      rw [hunion]
      refine (h1.congr_fun (fun t ht => by simp [bnd, ht.2]) measurableSet_Ico).union
        (h2.congr_fun (fun t ht => by have hnot : ¬ t < Tk := not_lt.mpr ht; simp [bnd, hnot]) measurableSet_Ici)
    have hcont : Continuous (fun t : ℝ => evolveHeis D t (C_k k)) :=
      continuous_iff_continuousAt.mpr fun t => (expSuperOp_hasDerivAt (ckgLHeis D) t (C_k k)).continuousAt
    have hpt : ∀ t ∈ Set.Ici (0 : ℝ), ‖evolveHeis D t (C_k k)‖ ≤ bnd t := fun t ht => by
      dsimp only [bnd]
      by_cases hlt : t < Tk
      · rw [ite_eq_left_iff.mpr fun h => absurd hlt h]
        refine le_trans (opNorm_evolveHeis_le CDL hD ht (C_k k)) ?_
        dsimp only [C_k]
        calc opNorm _ ≤ opNorm (embedOp (Finset.filter_subset _ _) (S_loc k)) +
                opNorm ((σ * embedOp (Finset.filter_subset _ _) (S_loc k)).trace • (1 : Op d q Λ)) := opNorm_sub_le _ _
          _ ≤ opNorm (S_loc k) + opNorm (S_loc k) := by
              apply add_le_add (opNorm_embedOp_le _ _)
              rw [opNorm_smul]
              exact le_trans (mul_le_of_le_one_right (norm_nonneg _)
                (opNorm_le_one_of_isUnitaryMat ⟨by simp, by simp⟩))
                (le_trans (htr_norm _) (opNorm_embedOp_le _ _))
          _ = 2 * opNorm (S_loc k) := by ring
      · rw [ite_eq_right_iff.mpr fun h => absurd h hlt]
        exact h71a I Λ hFam z hz s hs z hz k (S_loc k) t (not_lt.mp hlt)
    have hint_k : MeasureTheory.IntegrableOn (fun t : ℝ => evolveHeis D t (C_k k)) (Set.Ici (0 : ℝ)) :=
      hbnd_int.mono' hcont.aestronglyMeasurable
        (by filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht; exact hpt t ht)
    refine ⟨hint_k, ?_⟩
    have hnorm_le := le_trans (MeasureTheory.norm_integral_le_integral_norm _)
      (MeasureTheory.setIntegral_mono_on hint_k.norm hbnd_int measurableSet_Ici hpt)
    have hunion : Set.Ici (0 : ℝ) = Set.Ico (0 : ℝ) Tk ∪ Set.Ici Tk :=
      (Set.Ico_union_Ici_eq_Ici hTk_pos.le).symm
    have hI1 : ∫ t in Set.Ico (0 : ℝ) Tk, bnd t = Tk * (2 * opNorm (S_loc k)) := by
      have h1 : ∫ t in Set.Ico (0 : ℝ) Tk, bnd t = ∫ _t in Set.Ico (0 : ℝ) Tk, 2 * opNorm (S_loc k) :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Ico fun t ht => by simp [bnd, ht.2]
      rw [h1, MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le hTk_pos.le, sub_zero]
    have hI2 : ∫ t in Set.Ici Tk, bnd t ≤ C_71 * (2 / c_71 ^ 2) * opNorm (S_loc k) := by
      have h1 : ∫ t in Set.Ici Tk, bnd t =
          (C_71 * opNorm (S_loc k)) * ∫ t in Set.Ici Tk, Real.exp (-c_71 * Real.sqrt t) := by
        rw [← MeasureTheory.integral_const_mul]
        exact MeasureTheory.setIntegral_congr_fun measurableSet_Ici fun t ht => by
          have hnot : ¬ t < Tk := not_lt.mpr ht
          simp only [bnd, hnot, ↓reduceIte]; ring
      rw [h1]
      have hsub := MeasureTheory.setIntegral_mono_set (integrableOn_exp_neg_sqrt_Ici hc71).1
        (Filter.Eventually.of_forall fun t => (Real.exp_pos _).le)
        (Filter.Eventually.of_forall fun t ht => Set.Ici_subset_Ici.mpr hTk_pos.le ht)
      calc (C_71 * opNorm (S_loc k)) * ∫ t in Set.Ici Tk, Real.exp (-c_71 * Real.sqrt t)
          ≤ (C_71 * opNorm (S_loc k)) * (2 / c_71 ^ 2) :=
            mul_le_mul_of_nonneg_left (le_trans hsub (integrableOn_exp_neg_sqrt_Ici hc71).2)
              (mul_nonneg hC71.le (opNorm_nonneg _))
        _ = C_71 * (2 / c_71 ^ 2) * opNorm (S_loc k) := by ring
    have hbnd_eval : ∫ t in Set.Ici (0 : ℝ), bnd t ≤ (1 + (k : ℝ)) * K_tail * opNorm (S_loc k) := by
      have h_union_eq : ∫ t in Set.Ico (0 : ℝ) Tk ∪ Set.Ici Tk, bnd t =
          (∫ t in Set.Ico (0 : ℝ) Tk, bnd t) + ∫ t in Set.Ici Tk, bnd t :=
        MeasureTheory.setIntegral_union (Set.disjoint_left.mpr fun t h1 h2 => not_le.mpr h1.2 h2)
          measurableSet_Ici (hbnd_int.mono_set Set.Ico_subset_Ici_self)
          (hbnd_int.mono_set (Set.Ici_subset_Ici.mpr hTk_pos.le))
      rw [hunion, h_union_eq, hI1]
      have h1k : (1 : ℝ) ≤ 1 + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hnn2 : 0 ≤ C_71 * (2 / c_71 ^ 2) * opNorm (S_loc k) := mul_nonneg (by positivity) (opNorm_nonneg _)
      calc Tk * (2 * opNorm (S_loc k)) + ∫ t in Set.Ici Tk, bnd t
          ≤ Tk * (2 * opNorm (S_loc k)) + C_71 * (2 / c_71 ^ 2) * opNorm (S_loc k) := add_le_add le_rfl hI2
        _ ≤ Tk * (2 * opNorm (S_loc k)) + (1 + (k : ℝ)) * (C_71 * (2 / c_71 ^ 2) * opNorm (S_loc k)) :=
            add_le_add le_rfl (by nlinarith)
        _ = (1 + (k : ℝ)) * K_tail * opNorm (S_loc k) := by dsimp only [Tk, K_tail]; ring
    exact le_trans hnorm_le hbnd_eval
  -- Sum over `k ∈ range (L + 1)`!
  have hsplit_P : (∫ t in Set.Ici (0 : ℝ), evolveHeis D t X) =
      ∑ k ∈ Finset.range (L + 1), ∫ t in Set.Ici (0 : ℝ), evolveHeis D t (C_k k) := by
    have hpt : (fun t : ℝ => evolveHeis D t X) =
        fun t => ∑ k ∈ Finset.range (L + 1), evolveHeis D t (C_k k) := by
      funext t; conv_lhs => rw [← hsum_C]
      simpa [evolveHeis] using map_sum (expSuperOp (ckgLHeis D) t) C_k (Finset.range (L + 1))
    rw [hpt, MeasureTheory.integral_finset_sum _ fun k _ => (hCk_int_bd k).1]
  rw [hsplit_P]
  calc opNorm (∑ k ∈ Finset.range (L + 1), ∫ t in Set.Ici (0 : ℝ), evolveHeis D t (C_k k))
      ≤ ∑ k ∈ Finset.range (L + 1), opNorm (∫ t in Set.Ici (0 : ℝ), evolveHeis D t (C_k k)) := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (L + 1), (1 + (k : ℝ)) * K_tail * opNorm (S_loc k) :=
        Finset.sum_le_sum fun k _ => (hCk_int_bd k).2
    _ ≤ 4 * C_x * K_tail * (1 + Real.exp c_x * S_lin) := by
        rw [Finset.sum_range_succ']
        have h0 : (1 + ((0 : ℕ) : ℝ)) * K_tail * opNorm (S_loc 0) ≤ 4 * C_x * K_tail := by
          have hs0 := hS_norm 0 (Finset.mem_range.mpr (Nat.succ_pos L))
          simp only [↓reduceIte] at hs0
          simp only [Nat.cast_zero, add_zero, one_mul]
          nlinarith [show 0 < K_tail by positivity]
        have htail : ∑ j ∈ Finset.range L, (1 + ((j + 1 : ℕ) : ℝ)) * K_tail * opNorm (S_loc (j + 1)) ≤
            4 * C_x * K_tail * (Real.exp c_x * S_lin) := by
          calc ∑ j ∈ Finset.range L, (1 + ((j + 1 : ℕ) : ℝ)) * K_tail * opNorm (S_loc (j + 1))
              ≤ ∑ j ∈ Finset.range L, (4 * C_x * K_tail * Real.exp c_x) *
                  ((1 + ((j + 1 : ℕ) : ℝ)) * Real.exp (-c_x * ((j + 1 : ℕ) : ℝ))) := by
                apply Finset.sum_le_sum; intro j hj
                have hsj := hS_norm (j + 1) (Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp hj)))
                simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hsj
                have hexp : Real.exp (-c_x * (j : ℝ)) = Real.exp c_x * Real.exp (-c_x * ((j + 1 : ℕ) : ℝ)) := by
                  rw [← Real.exp_add]; congr 1; push_cast; ring
                rw [hexp] at hsj
                calc (1 + ((j + 1 : ℕ) : ℝ)) * K_tail * opNorm (S_loc (j + 1))
                    ≤ (1 + ((j + 1 : ℕ) : ℝ)) * K_tail *
                        (2 * C_x * (Real.exp c_x * Real.exp (-c_x * ((j + 1 : ℕ) : ℝ)))) :=
                      mul_le_mul_of_nonneg_left hsj (by positivity)
                  _ ≤ (4 * C_x * K_tail * Real.exp c_x) *
                        ((1 + ((j + 1 : ℕ) : ℝ)) * Real.exp (-c_x * ((j + 1 : ℕ) : ℝ))) := by
                      have hnn : 0 ≤ (1 + ((j + 1 : ℕ) : ℝ)) * Real.exp (-c_x * ((j + 1 : ℕ) : ℝ)) := by positivity
                      have h24 : 2 * C_x * K_tail * Real.exp c_x ≤ 4 * C_x * K_tail * Real.exp c_x := by
                        have hpos : 0 ≤ C_x * K_tail * Real.exp c_x := by positivity
                        linarith
                      calc (1 + ((j + 1 : ℕ) : ℝ)) * K_tail *
                            (2 * C_x * (Real.exp c_x * Real.exp (-c_x * ((j + 1 : ℕ) : ℝ))))
                          = (2 * C_x * K_tail * Real.exp c_x) *
                              ((1 + ((j + 1 : ℕ) : ℝ)) * Real.exp (-c_x * ((j + 1 : ℕ) : ℝ))) := by ring
                        _ ≤ (4 * C_x * K_tail * Real.exp c_x) *
                              ((1 + ((j + 1 : ℕ) : ℝ)) * Real.exp (-c_x * ((j + 1 : ℕ) : ℝ))) :=
                            mul_le_mul_of_nonneg_right h24 hnn
            _ = (4 * C_x * K_tail * Real.exp c_x) *
                  ∑ j ∈ Finset.range L, (1 + ((j + 1 : ℕ) : ℝ)) * Real.exp (-c_x * ((j + 1 : ℕ) : ℝ)) := by
                rw [← Finset.mul_sum]
            _ ≤ (4 * C_x * K_tail * Real.exp c_x) * S_lin := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                have hsub : ∑ j ∈ Finset.range L, (1 + ((j + 1 : ℕ) : ℝ)) * Real.exp (-c_x * ((j + 1 : ℕ) : ℝ)) ≤
                    ∑ k ∈ Finset.range (L + 1), (1 + (k : ℝ)) * Real.exp (-c_x * (k : ℝ)) := by
                  conv_rhs => rw [Finset.sum_range_succ']
                  exact le_add_of_nonneg_right (by positivity : 0 ≤ (1 + ((0 : ℕ) : ℝ)) * Real.exp (-c_x * ((0 : ℕ) : ℝ)))
                exact le_trans hsub (hsumm.sum_le_tsum (Finset.range (L + 1)) fun _ _ => by positivity)
            _ = 4 * C_x * K_tail * (Real.exp c_x * S_lin) := by ring
        linarith
    _ ≤ C_P := by dsimp only [C_P]; linarith

/-- Elementary polynomial-times-exponential bound: for any `d : ℕ` and `c > 0`,
there exists `K > 0` such that `(2 * r + 7) ^ d * exp(-c * r) ≤ K` for all `r : ℕ`. -/
lemma poly_mul_exp_neg_le_const (d : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℕ, ((2 * r + 7 : ℝ) ^ d) * Real.exp (-c * (r : ℝ)) ≤ K := by
  have hsumm := summable_rpow_mul_exp_neg_rpow (p := (d : ℝ)) hc one_pos
  let S : ℝ := ∑' r : ℕ, (1 + (r : ℝ)) ^ (d : ℝ) * Real.exp (-c * (r : ℝ) ^ (1 : ℝ))
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ => by positivity
  refine ⟨(7 : ℝ) ^ d * S + 1, by positivity, fun r => ?_⟩
  have hle_tsum : (1 + (r : ℝ)) ^ (d : ℝ) * Real.exp (-c * (r : ℝ) ^ (1 : ℝ)) ≤ S :=
    hsumm.le_tsum r fun _ _ => by positivity
  have h7 : (2 * (r : ℝ) + 7) ^ d ≤ (7 : ℝ) ^ d * (1 + (r : ℝ)) ^ d := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) d
  rw [Real.rpow_natCast, Real.rpow_one] at hle_tsum
  calc ((2 * r + 7 : ℝ) ^ d) * Real.exp (-c * (r : ℝ))
      ≤ ((7 : ℝ) ^ d * (1 + (r : ℝ)) ^ d) * Real.exp (-c * (r : ℝ)) :=
        mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le
    _ = (7 : ℝ) ^ d * ((1 + (r : ℝ)) ^ d * Real.exp (-c * (r : ℝ))) := by ring
    _ ≤ (7 : ℝ) ^ d * S := mul_le_mul_of_nonneg_left hle_tsum (by positivity)
    _ ≤ (7 : ℝ) ^ d * S + 1 := by linarith

/-- Stretched-exponential ball localization of `f = -(1/2) • adFunc D sechFn P` from ball approximants of `P`. -/
theorem f_ball_approx_from_P {d q r₀ : ℕ} {J : ℝ}
    (LR : PropagationFacts d q r₀ J) (FA : HyperbolicFourierFacts)
    (C_p c_p θ_p : ℝ) (hCp : 0 < C_p) (hcp : 0 < c_p) (hθp0 : 0 < θ_p) (hθp1 : θ_p ≤ 1) :
    ∃ C_f c_f : ℝ, 0 < C_f ∧ 0 < c_f ∧
      ∀ (I : Interaction d q r₀ J) (A : Finset (Site d)) (z : Site d) (P : Op d q A),
        opNorm P ≤ C_p →
        (∀ R : ℕ, ∃ PR : Op d q (ball A z R),
          opNorm (P - embedOp (Finset.filter_subset _ _) PR) ≤ C_p * Real.exp (-c_p * (R : ℝ) ^ θ_p)) →
        let D := inducedHam I A
        let f := -(1 / 2 : ℂ) • adFunc D sechFn P
        opNorm f ≤ C_f ∧
        ∀ r : ℕ, opNorm (f - seqTwirl (A \ ball A z r).toList f) ≤
          C_f * Real.exp (-c_f * (r : ℝ) ^ θ_p) := by
  obtain ⟨C_s, c_s, hCs, hcs, hsech_lr⟩ := opNorm_sub_seqTwirl_adFunc_sech LR FA
  obtain ⟨K_poly, hKpoly, hpoly⟩ := poly_mul_exp_neg_le_const d (c := c_s / 4) (by positivity)
  let c_f : ℝ := min (c_p / 3) (c_s / 4)
  have hcf : 0 < c_f := lt_min (by positivity) (by positivity)
  let C_f : ℝ := (C_s * K_poly * C_p + 2 * C_p) * Real.exp (c_f * (2 : ℝ)) + C_p
  refine ⟨C_f, c_f, by positivity, hcf, ?_⟩
  intro I A z P hPnorm hPapprox D f
  have hD : D.IsHermitian := inducedHam_isHermitian I A
  have hf_norm : opNorm f ≤ C_p := by
    dsimp only [f]
    rw [opNorm_smul]
    have h12 : ‖-(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h12]
    have h1 := opNorm_adFunc_sech_le FA hD P
    linarith
  refine ⟨le_trans hf_norm (by dsimp only [C_f]; linarith [show (0 : ℝ) < (C_s * K_poly * C_p + 2 * C_p) * Real.exp (c_f * 2) by positivity]), ?_⟩
  intro r
  let xs := (A \ ball A z r).toList
  have hxs : ∀ y ∈ xs, y ∈ A := fun y hy => (Finset.mem_sdiff.mp (Finset.mem_toList.mp hy)).1
  by_cases hr2 : r < 2
  · have htriv : opNorm (f - seqTwirl xs f) ≤ 2 * C_p := by
      calc opNorm (f - seqTwirl xs f) ≤ opNorm f + opNorm (seqTwirl xs f) := opNorm_sub_le _ _
        _ ≤ C_p + C_p := add_le_add hf_norm (le_trans (opNorm_seqTwirl_le xs hxs f) hf_norm)
        _ = 2 * C_p := by ring
    have hr_pow : (r : ℝ) ^ θ_p ≤ 2 := by
      have hr_le : (r : ℝ) ≤ 2 := by exact_mod_cast le_of_lt hr2
      by_cases hr0 : r = 0
      · subst hr0; simp [Real.zero_rpow hθp0.ne']
      · have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr0
        calc (r : ℝ) ^ θ_p ≤ (r : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 hθp1
          _ = (r : ℝ) := Real.rpow_one _
          _ ≤ 2 := hr_le
    have h1_le : 1 ≤ Real.exp (c_f * 2) * Real.exp (-c_f * (r : ℝ) ^ θ_p) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    have hge2 : 2 * C_p ≤ C_f * Real.exp (-c_f * (r : ℝ) ^ θ_p) := by
      have hC_ge : 2 * C_p * Real.exp (c_f * 2) ≤ C_f := by
        dsimp only [C_f]
        nlinarith [Real.exp_pos (c_f * 2), show 0 < C_s * K_poly * C_p by positivity]
      calc 2 * C_p = (2 * C_p) * 1 := by ring
        _ ≤ (2 * C_p) * (Real.exp (c_f * 2) * Real.exp (-c_f * (r : ℝ) ^ θ_p)) :=
            mul_le_mul_of_nonneg_left h1_le (by positivity)
        _ = (2 * C_p * Real.exp (c_f * 2)) * Real.exp (-c_f * (r : ℝ) ^ θ_p) := by ring
        _ ≤ C_f * Real.exp (-c_f * (r : ℝ) ^ θ_p) :=
            mul_le_mul_of_nonneg_right hC_ge (Real.exp_pos _).le
    exact le_trans htriv hge2
  · have hr_ge2 : 2 ≤ r := not_lt.mp hr2
    let R₁ : ℕ := r / 2
    have hR₁_le : R₁ ≤ r := Nat.div_le_self r 2
    obtain ⟨PR₁, hPR₁⟩ := hPapprox R₁
    have hPR₁_norm : opNorm PR₁ ≤ 2 * C_p := by
      refine le_trans (opNorm_le_opNorm_embedOp_t72a (Finset.filter_subset _ _) PR₁) ?_
      rw [show embedOp (Finset.filter_subset _ _) PR₁ = P - (P - embedOp (Finset.filter_subset _ _) PR₁) by abel]
      have hexp_le1 : Real.exp (-c_p * (R₁ : ℝ) ^ θ_p) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) R₁) θ_p])
      calc opNorm _ ≤ opNorm P + opNorm (P - embedOp (Finset.filter_subset _ _) PR₁) := opNorm_sub_le _ _
        _ ≤ C_p + C_p * Real.exp (-c_p * (R₁ : ℝ) ^ θ_p) := add_le_add hPnorm hPR₁
        _ ≤ C_p + C_p * 1 := add_le_add le_rfl (mul_le_mul_of_nonneg_left hexp_le1 hCp.le)
        _ = 2 * C_p := by ring
    let f1 := -(1 / 2 : ℂ) • adFunc D sechFn (embedOp (Finset.filter_subset _ _) PR₁)
    let f2 := -(1 / 2 : ℂ) • adFunc D sechFn (P - embedOp (Finset.filter_subset _ _) PR₁)
    have hf_split : f = f1 + f2 := by
      dsimp only [f, f1, f2]
      rw [← smul_add]; congr 1
      have hadd : ∀ X Y : Op d q A, adFunc D sechFn (X + Y) = adFunc D sechFn X + adFunc D sechFn Y := fun X Y => by
        unfold adFunc; simp only [hD, ↓reduceDIte]
        rw [← Matrix.add_mul, ← Matrix.mul_add]; congr 2
        ext i j; simp [Matrix.mul_add, Matrix.add_mul]; ring
      rw [← hadd, add_sub_cancel]
    have hsub_split : f - seqTwirl xs f = (f1 - seqTwirl xs f1) + (f2 - seqTwirl xs f2) := by
      rw [hf_split, seqTwirl_add xs hxs]; abel
    rw [hsub_split]
    have hbd1 : opNorm (f1 - seqTwirl xs f1) ≤ C_s * K_poly * C_p * Real.exp (-c_f * (r : ℝ) ^ θ_p) := by
      dsimp only [f1]
      rw [seqTwirl_smul xs hxs, ← smul_sub, opNorm_smul]
      have h12 : ‖-(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [h12]
      have hlr := hsech_lr I A z R₁ r hR₁_le PR₁
      have hdiff_ge : (r : ℝ) / 2 ≤ ((r - R₁ : ℕ) : ℝ) := by
        have hnat : r ≤ 2 * (r - R₁) := by dsimp only [R₁]; omega
        have hR : (r : ℝ) ≤ 2 * ((r - R₁ : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hpow_le : ((2 * R₁ + 1) ^ d : ℝ) ≤ ((2 * ((r - R₁ : ℕ) : ℝ) + 7) ^ d) := by
        have h1 : (2 * R₁ + 1 : ℝ) ≤ 2 * ((r - R₁ : ℕ) : ℝ) + 7 := by
          have hn : 2 * R₁ ≤ 2 * (r - R₁) := by dsimp only [R₁]; omega
          have hR : (2 * R₁ : ℝ) ≤ 2 * ((r - R₁ : ℕ) : ℝ) := by exact_mod_cast hn
          linarith
        exact_mod_cast pow_le_pow_left₀ (by positivity) h1 d
      have hexp_split : Real.exp (-c_s * ((r - R₁ : ℕ) : ℝ)) =
          Real.exp (-(c_s / 4) * ((r - R₁ : ℕ) : ℝ)) * Real.exp (-(3 * c_s / 4) * ((r - R₁ : ℕ) : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hpoly_bd := hpoly (r - R₁)
      have hr_pow_le : (r : ℝ) ^ θ_p ≤ (r : ℝ) := by
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
        calc (r : ℝ) ^ θ_p ≤ (r : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 hθp1
          _ = (r : ℝ) := Real.rpow_one _
      have hexp_cf : Real.exp (-(3 * c_s / 4) * ((r - R₁ : ℕ) : ℝ)) ≤ Real.exp (-c_f * (r : ℝ) ^ θ_p) := by
        apply Real.exp_le_exp.mpr
        have hcf_le : c_f ≤ c_s / 4 := min_le_right _ _
        nlinarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) r) θ_p]
      calc (1 / 2 : ℝ) * opNorm (adFunc D sechFn (embedOp (Finset.filter_subset _ _) PR₁) - seqTwirl xs _)
          ≤ (1 / 2 : ℝ) * (C_s * ((2 * R₁ + 1) ^ d : ℝ) * opNorm PR₁ * Real.exp (-c_s * ((r - R₁ : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hlr (by norm_num)
        _ ≤ (1 / 2 : ℝ) * (C_s * ((2 * ((r - R₁ : ℕ) : ℝ) + 7) ^ d) * (2 * C_p) *
              (Real.exp (-(c_s / 4) * ((r - R₁ : ℕ) : ℝ)) * Real.exp (-(3 * c_s / 4) * ((r - R₁ : ℕ) : ℝ)))) := by
            rw [← hexp_split]
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hCs.le) hPR₁_norm (opNorm_nonneg _) (by positivity))
              (Real.exp_pos _).le
        _ = C_s * C_p * (((2 * ((r - R₁ : ℕ) : ℝ) + 7) ^ d) * Real.exp (-(c_s / 4) * ((r - R₁ : ℕ) : ℝ))) *
              Real.exp (-(3 * c_s / 4) * ((r - R₁ : ℕ) : ℝ)) := by ring
        _ ≤ C_s * C_p * K_poly * Real.exp (-c_f * (r : ℝ) ^ θ_p) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpoly_bd (by positivity)) hexp_cf (Real.exp_pos _).le (by positivity)
        _ = C_s * K_poly * C_p * Real.exp (-c_f * (r : ℝ) ^ θ_p) := by ring
    have hbd2 : opNorm (f2 - seqTwirl xs f2) ≤ C_p * Real.exp (-c_f * (r : ℝ) ^ θ_p) := by
      have hf2_n : opNorm f2 ≤ (1 / 2 : ℝ) * (C_p * Real.exp (-c_p * (R₁ : ℝ) ^ θ_p)) := by
        dsimp only [f2]; rw [opNorm_smul]
        have h12 : ‖-(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        rw [h12]
        exact mul_le_mul_of_nonneg_left (le_trans (opNorm_adFunc_sech_le FA hD _) hPR₁) (by norm_num)
      have hR₁_ge : (r : ℝ) / 3 ≤ (R₁ : ℝ) := by
        have hnat : r ≤ 3 * R₁ := by dsimp only [R₁]; omega
        have hR : (r : ℝ) ≤ 3 * (R₁ : ℝ) := by exact_mod_cast hnat
        linarith
      have hpow_ge : (1 / 3 : ℝ) * (r : ℝ) ^ θ_p ≤ (R₁ : ℝ) ^ θ_p := by
        have h1 : ((r : ℝ) / 3) ^ θ_p ≤ (R₁ : ℝ) ^ θ_p :=
          Real.rpow_le_rpow (by positivity) hR₁_ge hθp0.le
        have h2 : (1 / 3 : ℝ) ^ θ_p ≥ (1 / 3 : ℝ) := by
          have h3 : (3 : ℝ) ^ θ_p ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hθp1
          rw [Real.rpow_one] at h3
          rw [ge_iff_le, one_div, Real.inv_rpow (by norm_num)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) h3
        rw [div_eq_mul_inv, mul_comm, Real.mul_rpow (by norm_num) (Nat.cast_nonneg _), ← one_div] at h1
        have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) r) θ_p)
        linarith
      have hexp_cf : Real.exp (-c_p * (R₁ : ℝ) ^ θ_p) ≤ Real.exp (-c_f * (r : ℝ) ^ θ_p) := by
        apply Real.exp_le_exp.mpr
        have hcf_le : c_f ≤ c_p / 3 := min_le_left _ _
        nlinarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) r) θ_p]
      calc opNorm (f2 - seqTwirl xs f2) ≤ opNorm f2 + opNorm (seqTwirl xs f2) := opNorm_sub_le _ _
        _ ≤ opNorm f2 + opNorm f2 := add_le_add le_rfl (opNorm_seqTwirl_le xs hxs f2)
        _ ≤ C_p * Real.exp (-c_p * (R₁ : ℝ) ^ θ_p) := by linarith
        _ ≤ C_p * Real.exp (-c_f * (r : ℝ) ^ θ_p) := mul_le_mul_of_nonneg_left hexp_cf hCp.le
    have h1_le_exp : (1 : ℝ) ≤ Real.exp (c_f * 2) := Real.one_le_exp (by positivity)
    calc opNorm ((f1 - seqTwirl xs f1) + (f2 - seqTwirl xs f2))
        ≤ opNorm (f1 - seqTwirl xs f1) + opNorm (f2 - seqTwirl xs f2) := opNorm_add_le _ _
      _ ≤ C_s * K_poly * C_p * Real.exp (-c_f * (r : ℝ) ^ θ_p) + C_p * Real.exp (-c_f * (r : ℝ) ^ θ_p) :=
          add_le_add hbd1 hbd2
      _ = (C_s * K_poly * C_p + C_p) * Real.exp (-c_f * (r : ℝ) ^ θ_p) := by ring
      _ ≤ C_f * Real.exp (-c_f * (r : ℝ) ^ θ_p) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          dsimp only [C_f]
          have hnn : 0 ≤ C_s * K_poly * C_p + C_p := by positivity
          nlinarith

end SecondTransportLocalGen

end QuantumThermalization







