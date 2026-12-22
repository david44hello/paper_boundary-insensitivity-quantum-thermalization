-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Defs.SpinAlgebra
import QuantumThermalization.Core.QuantumEntropyCore

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Typical spectral projections on tensor powers

1. A Chebyshev law of large numbers for finite product weights (`product_weight_lln`).
2. Tensor powers `tpow m A` of a matrix and matrices `conjDiag V f = V diag(f) V*`.
3. Typical spectral projections `R` of `τ^{⊗ m}` in the state `ρ^{⊗ m}`, in the two forms
   `R ≤ e^{m(η+ε)} τ^{⊗ m}` and `R τ^{⊗ m} R ≤ e^{-m(η-ε)}`, with `η = -Re Tr ρ log τ`
   (`typical_projections`).
-/

public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### Part 1: Chebyshev law of large numbers for product weights -/

section ProductWeights

variable {n : Type*} [Fintype n]

private lemma sum_pi_succ (m : ℕ) (F : (Fin (m + 1) → n) → ℝ) :
    ∑ u, F u = ∑ i : n, ∑ v : Fin m → n, F (Fin.cons i v) := by
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => n)).sum_comp F, Fintype.sum_prod_type]
  rfl

/-- Second moment of a sum of independent centered variables, shifted by `x`. -/
private lemma second_moment (w g : n → ℝ) (hw1 : ∑ i, w i = 1) (hg : ∑ i, w i * g i = 0) :
    ∀ (m : ℕ) (x : ℝ),
      ∑ u : Fin m → n, (∏ c, w (u c)) * (x + ∑ c, g (u c)) ^ 2 =
        x ^ 2 + (m : ℝ) * ∑ i, w i * g i ^ 2 := by
  intro m
  induction m with
  | zero => intro x; simp
  | succ m ih =>
    intro x
    rw [sum_pi_succ]
    have hterm : ∀ (i : n) (v : Fin m → n),
        (∏ c, w ((Fin.cons i v : Fin (m + 1) → n) c)) *
            (x + ∑ c, g ((Fin.cons i v : Fin (m + 1) → n) c)) ^ 2 =
          w i * ((∏ c, w (v c)) * ((x + g i) + ∑ c, g (v c)) ^ 2) := by
      intro i v
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    simp_rw [hterm, ← Finset.mul_sum, ih]
    have hexp : ∀ i : n, w i * ((x + g i) ^ 2 + (m : ℝ) * ∑ j, w j * g j ^ 2) =
        (x ^ 2 + (m : ℝ) * ∑ j, w j * g j ^ 2) * w i + 2 * x * (w i * g i) +
          w i * g i ^ 2 := fun i => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hw1, hg]
    push_cast
    ring

/-- Law of large numbers: sets on which the empirical sum of `g` deviates from its mean by
at least `m ε` (or whose weight vanishes) have small total product weight. -/
private lemma product_weight_lln (w g : n → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ m : ℕ, M ≤ m → ∀ bad : Finset (Fin m → n),
      (∀ u ∈ bad, ∏ c, w (u c) = 0 ∨
        (m : ℝ) * ε ≤ |∑ c, g (u c) - (m : ℝ) * ∑ i, w i * g i|) →
      ∑ u ∈ bad, ∏ c, w (u c) ≤ δ := by
  set η : ℝ := ∑ i, w i * g i with hη
  set V : ℝ := ∑ i, w i * (g i - η) ^ 2 with hV
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (sq_nonneg _)
  obtain ⟨M, hM⟩ := exists_nat_ge (V / (ε ^ 2 * δ))
  refine ⟨M + 1, by omega, fun m hm bad hbad => ?_⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmV : V ≤ (m : ℝ) * (ε ^ 2 * δ) := by
    rw [div_le_iff₀ (by positivity)] at hM
    refine hM.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact_mod_cast (by omega : M ≤ m)
  have hcent : ∑ i, w i * (g i - η) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1]
    rw [← hη]; ring
  have hmom := second_moment w (fun i => g i - η) hw1 hcent m 0
  have hsum : ∀ u : Fin m → n, ∑ c, (g (u c) - η) = ∑ c, g (u c) - (m : ℝ) * η := by
    intro u; rw [Finset.sum_sub_distrib]; simp
  have hwu : ∀ u : Fin m → n, 0 ≤ ∏ c, w (u c) := fun u =>
    Finset.prod_nonneg fun c _ => hw0 _
  have hcheb : (∑ u ∈ bad, ∏ c, w (u c)) * ((m : ℝ) * ε) ^ 2 ≤ (m : ℝ) * V := by
    rw [Finset.sum_mul]
    calc ∑ u ∈ bad, (∏ c, w (u c)) * ((m : ℝ) * ε) ^ 2
        ≤ ∑ u ∈ bad, (∏ c, w (u c)) * (0 + ∑ c, (g (u c) - η)) ^ 2 := by
          refine Finset.sum_le_sum fun u hu => ?_
          rcases hbad u hu with h0 | hdev
          · rw [h0]; simp
          · refine mul_le_mul_of_nonneg_left ?_ (hwu u)
            rw [zero_add, hsum u, ← sq_abs (∑ c, g (u c) - (m : ℝ) * η)]
            exact pow_le_pow_left₀ (by positivity) hdev 2
      _ ≤ ∑ u : Fin m → n, (∏ c, w (u c)) * (0 + ∑ c, (g (u c) - η)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun u _ _ => mul_nonneg (hwu u) (sq_nonneg _)
      _ = (m : ℝ) * V := by rw [hmom]; ring
  have hpos : 0 < ((m : ℝ) * ε) ^ 2 := by positivity
  refine le_of_mul_le_mul_right (hcheb.trans ?_) hpos
  calc (m : ℝ) * V ≤ (m : ℝ) * ((m : ℝ) * (ε ^ 2 * δ)) :=
        mul_le_mul_of_nonneg_left hmV hmR.le
    _ = δ * ((m : ℝ) * ε) ^ 2 := by ring

end ProductWeights

/-! ### Part 2: Tensor powers and matrices diagonal in a given unitary frame -/

section TensorPowers

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `m`-fold tensor power of a matrix. -/
private def tpow (m : ℕ) (A : Matrix n n ℂ) : Matrix (Fin m → n) (Fin m → n) ℂ :=
  Matrix.of fun u v => ∏ c : Fin m, A (u c) (v c)

/-- The matrix `V diag(f) V*`. -/
private def conjDiag (V : Matrix n n ℂ) (f : n → ℝ) : Matrix n n ℂ :=
  V * Matrix.diagonal (fun i => (f i : ℂ)) * Vᴴ

omit [DecidableEq n] in
private lemma tpow_mul (m : ℕ) (A B : Matrix n n ℂ) :
    tpow m A * tpow m B = tpow m (A * B) := by
  ext u v
  simp only [tpow, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib]

omit [Fintype n] [DecidableEq n] in
private lemma tpow_conjTranspose (m : ℕ) (A : Matrix n n ℂ) :
    (tpow m A)ᴴ = tpow m Aᴴ := by
  ext u v
  simp only [tpow, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]

omit [Fintype n] in
private lemma tpow_diagonal (m : ℕ) (f : n → ℂ) :
    tpow m (Matrix.diagonal f) = Matrix.diagonal (fun u : Fin m → n => ∏ c, f (u c)) := by
  ext u v
  simp only [tpow, Matrix.of_apply]
  by_cases huv : u = v
  · subst huv; simp
  · rw [Matrix.diagonal_apply_ne _ huv]
    obtain ⟨c, hc⟩ : ∃ c : Fin m, u c ≠ v c := by
      by_contra hall; push Not at hall; exact huv (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ c) (Matrix.diagonal_apply_ne _ hc)

omit [Fintype n] in
private lemma tpow_one (m : ℕ) : tpow m (1 : Matrix n n ℂ) = 1 := by
  rw [← Matrix.diagonal_one, tpow_diagonal]
  simp

omit [DecidableEq n] in
private lemma tpow_trace (m : ℕ) (A : Matrix n n ℂ) :
    (tpow m A).trace = A.trace ^ m := by
  simp only [Matrix.trace, Matrix.diag, tpow, Matrix.of_apply]
  rw [← Fintype.prod_sum (fun (_ : Fin m) w => A w w)]
  simp

private lemma exists_eq_mul_conjTranspose {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ∃ X : Matrix n n ℂ, A = X * Xᴴ := by
  obtain ⟨hS, hS2⟩ := posSemidef_cfc_sqrt hA
  exact ⟨_, by rw [hS.isHermitian.eq, ← sq, hS2]⟩

private lemma tpow_posSemidef (m : ℕ) {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    (tpow m A).PosSemidef := by
  obtain ⟨X, rfl⟩ := exists_eq_mul_conjTranspose hA
  rw [← tpow_mul, ← tpow_conjTranspose]
  exact Matrix.posSemidef_self_mul_conjTranspose _

private lemma tpow_isState (m : ℕ) {A : Matrix n n ℂ} (hA : IsState A) : IsState (tpow m A) :=
  ⟨tpow_posSemidef m hA.1, by rw [tpow_trace, hA.2, one_pow]⟩

private lemma tpow_conjDiag (m : ℕ) (V : Matrix n n ℂ) (f : n → ℝ) :
    tpow m (conjDiag V f) = conjDiag (tpow m V) (fun u => ∏ c, f (u c)) := by
  unfold conjDiag
  rw [← tpow_mul, ← tpow_mul, tpow_diagonal, tpow_conjTranspose]
  simp only [Complex.ofReal_prod]

private lemma conjDiag_isHermitian (V : Matrix n n ℂ) (f : n → ℝ) :
    (conjDiag V f).IsHermitian := by
  unfold conjDiag Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 3
  ext i
  simp

private lemma conjDiag_mul {V : Matrix n n ℂ} (hV : Vᴴ * V = 1) (f g : n → ℝ) :
    conjDiag V f * conjDiag V g = conjDiag V (fun i => f i * g i) := by
  unfold conjDiag
  calc V * Matrix.diagonal (fun i => (f i : ℂ)) * Vᴴ *
        (V * Matrix.diagonal (fun i => (g i : ℂ)) * Vᴴ)
      = V * Matrix.diagonal (fun i => (f i : ℂ)) * (Vᴴ * V) *
          Matrix.diagonal (fun i => (g i : ℂ)) * Vᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hV, Matrix.mul_one, Matrix.mul_assoc V, Matrix.diagonal_mul_diagonal]
      simp only [Complex.ofReal_mul]

private lemma conjDiag_sub (V : Matrix n n ℂ) (f g : n → ℝ) :
    conjDiag V f - conjDiag V g = conjDiag V (fun i => f i - g i) := by
  unfold conjDiag
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  simp only [Complex.ofReal_sub]

private lemma conjDiag_smul (V : Matrix n n ℂ) (r : ℝ) (f : n → ℝ) :
    (r : ℂ) • conjDiag V f = conjDiag V (fun i => r * f i) := by
  unfold conjDiag
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
  congr 3
  ext i
  simp

private lemma conjDiag_one {V : Matrix n n ℂ} (hV : V * Vᴴ = 1) :
    conjDiag V (fun _ => 1) = 1 := by
  unfold conjDiag
  simp [hV]

private lemma conjDiag_posSemidef (V : Matrix n n ℂ) {f : n → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (conjDiag V f).PosSemidef := by
  have hd : (Matrix.diagonal (fun i => (f i : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact_mod_cast hf i
  exact hd.mul_mul_conjTranspose_same V

private lemma trace_conjDiag_mul (V : Matrix n n ℂ) (f : n → ℝ) (ρ : Matrix n n ℂ) :
    (conjDiag V f * ρ).trace.re = ∑ i, f i * ((Vᴴ * ρ * V) i i).re := by
  have h1 : (conjDiag V f * ρ).trace =
      (Matrix.diagonal (fun i => (f i : ℂ)) * (Vᴴ * ρ * V)).trace := by
    unfold conjDiag
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_ofReal_mul]

/-- Spectral data of a Hermitian matrix and of its logarithm in one unitary frame. -/
private lemma spectral_data {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ∃ V : Matrix n n ℂ, Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ A = conjDiag V hA.eigenvalues ∧
      matLog A = conjDiag V (fun i => Real.log (hA.eigenvalues i)) := by
  refine ⟨(hA.eigenvectorUnitary : Matrix n n ℂ), ?_, ?_, ?_, ?_⟩
  · simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  · simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  · simpa [conjDiag, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hA.spectral_theorem
  · unfold matLog
    rw [hA.cfc_eq]
    simp [conjDiag, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose, Function.comp_def]

omit [DecidableEq n] in
/-- Diagonal of `V^{⊗ m}* ρ^{⊗ m} V^{⊗ m}`: the product weights. -/
private lemma tpow_conj_diag_re (m : ℕ) (V : Matrix n n ℂ) {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (u : Fin m → n) :
    (((tpow m V)ᴴ * tpow m ρ * tpow m V) u u).re = ∏ c, ((Vᴴ * ρ * V) (u c) (u c)).re := by
  rw [tpow_conjTranspose, tpow_mul, tpow_mul]
  have hW : (Vᴴ * ρ * V).PosSemidef := hρ.conjTranspose_mul_mul_same V
  have hre : ∀ i, (Vᴴ * ρ * V) i i = (((Vᴴ * ρ * V) i i).re : ℂ) := fun i =>
    Complex.ext rfl (by simpa using (Complex.nonneg_iff.mp (hW.diag_nonneg (i := i))).2.symm)
  simp only [tpow, Matrix.of_apply]
  rw [Finset.prod_congr rfl fun c _ => hre (u c), ← Complex.ofReal_prod, Complex.ofReal_re]

end TensorPowers

/-! ### Part 3: Typical spectral projections -/

section Typical

variable {n : Type*} [Fintype n]

omit [Fintype n] in
private lemma prod_eq_exp_sum_log {m : ℕ} {s : n → ℝ} {u : Fin m → n}
    (hs : ∀ c, 0 < s (u c)) : ∏ c, s (u c) = Real.exp (∑ c, Real.log (s (u c))) := by
  rw [Real.exp_sum]
  exact Finset.prod_congr rfl fun c _ => (Real.exp_log (hs c)).symm

open Classical in
/-- Both one-sided cutoffs of `∏ s (u c)` at `e^{-m(η ± ε)}` have small complement under the
product weights `w`, where `η = -∑ w log s`. The values `s i = 0` must have weight zero. -/
private lemma classical_cutoffs (w s : n → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hs0 : ∀ i, 0 ≤ s i) (hsupp : ∀ i, s i = 0 → w i = 0)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ m : ℕ, M ≤ m →
      (∑ u : Fin m → n with
          ¬ Real.exp (-((m : ℝ) * (-(∑ i, w i * Real.log (s i)) + ε))) ≤ ∏ c, s (u c),
        ∏ c, w (u c)) ≤ δ ∧
      (∑ u : Fin m → n with
          ¬ ∏ c, s (u c) ≤ Real.exp (-((m : ℝ) * (-(∑ i, w i * Real.log (s i)) - ε))),
        ∏ c, w (u c)) ≤ δ := by
  obtain ⟨M, hM1, hM⟩ := product_weight_lln w (fun i => Real.log (s i)) hw0 hw1 hε hδ
  refine ⟨M, hM1, fun m hm => ⟨hM m hm _ fun u hu => ?_, hM m hm _ fun u hu => ?_⟩⟩
  all_goals
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hu
    by_cases hz : ∃ c, s (u c) = 0
    · obtain ⟨c, hc⟩ := hz
      exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ c) (hsupp _ hc))
    · push Not at hz
      right
      rw [prod_eq_exp_sum_log fun c => lt_of_le_of_ne (hs0 _) (Ne.symm (hz c)),
        Real.exp_lt_exp] at hu
      rw [le_abs]
      first
        | (left; linarith)
        | (right; linarith)

variable [DecidableEq n]

/-- Orthogonal projection onto the frame vectors with `S i`, as a real-diagonal matrix. -/
private lemma indicator_projection {V : Matrix n n ℂ} (hV : Vᴴ * V = 1) (hV' : V * Vᴴ = 1)
    (S : n → Prop) [DecidablePred S] (ρ : Matrix n n ℂ) :
    (conjDiag V (fun i => if S i then 1 else 0)).IsHermitian ∧
    conjDiag V (fun i => if S i then 1 else 0) * conjDiag V (fun i => if S i then 1 else 0) =
      conjDiag V (fun i => if S i then 1 else 0) ∧
    ((1 - conjDiag V (fun i => if S i then 1 else 0)) * ρ).trace.re =
      ∑ i with ¬ S i, ((Vᴴ * ρ * V) i i).re := by
  refine ⟨conjDiag_isHermitian _ _, ?_, ?_⟩
  · rw [conjDiag_mul hV]; congr 1; funext i; split_ifs <;> simp
  · rw [← conjDiag_one hV', conjDiag_sub, trace_conjDiag_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp_all

/-- An orthogonal projection. -/
private def IsProj (R : Matrix n n ℂ) : Prop := R.IsHermitian ∧ R * R = R

/-- Typical spectral projections of `τ^{⊗ m}` in the state `ρ^{⊗ m}`, with
`η = -Re Tr ρ log τ`, for faithful `τ` or `τ = ρ`. -/
private lemma typical_projections {ρ τ : Matrix n n ℂ} (hρ : IsState ρ) (hτ : τ.PosSemidef)
    (hsupp : τ.PosDef ∨ τ = ρ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ m : ℕ, M ≤ m →
      (∃ R, IsProj R ∧ ((1 - R) * tpow m ρ).trace.re ≤ δ ∧
        (((Real.exp ((m : ℝ) * (-(ρ * matLog τ).trace.re + ε)) : ℝ) : ℂ) • tpow m τ -
          R).PosSemidef) ∧
      (∃ R, IsProj R ∧ ((1 - R) * tpow m ρ).trace.re ≤ δ ∧
        (((Real.exp (-((m : ℝ) * (-(ρ * matLog τ).trace.re - ε))) : ℝ) : ℂ) • 1 -
          R * tpow m τ * R).PosSemidef) := by
  classical
  obtain ⟨V, hV, hV', hspec, hlog⟩ := spectral_data hτ.isHermitian
  set s : n → ℝ := hτ.isHermitian.eigenvalues with hs
  set w : n → ℝ := fun i => ((Vᴴ * ρ * V) i i).re with hw
  have hW : (Vᴴ * ρ * V).PosSemidef := hρ.1.conjTranspose_mul_mul_same V
  have hw0 : ∀ i, 0 ≤ w i := fun i => (Complex.nonneg_iff.mp hW.diag_nonneg).1
  have hw1 : ∑ i, w i = 1 := by
    have h1 : (Vᴴ * ρ * V).trace = 1 := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV', Matrix.one_mul, hρ.2]
    have h2 := congrArg Complex.re h1
    rwa [Matrix.trace, Complex.re_sum, Complex.one_re] at h2
  have hs0 : ∀ i, 0 ≤ s i := fun i => hτ.eigenvalues_nonneg i
  have hsw : ∀ i, s i = 0 → w i = 0 := by
    intro i hi
    rcases hsupp with hpd | heq
    · exact absurd hi (hpd.eigenvalues_pos i).ne'
    · have h1 : Vᴴ * ρ * V = Matrix.diagonal (fun i => (s i : ℂ)) := by
        rw [← heq, hspec]
        unfold conjDiag
        calc Vᴴ * (V * Matrix.diagonal (fun i => (s i : ℂ)) * Vᴴ) * V
            = (Vᴴ * V) * Matrix.diagonal (fun i => (s i : ℂ)) * (Vᴴ * V) := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hV, Matrix.one_mul, Matrix.mul_one]
      change ((Vᴴ * ρ * V) i i).re = 0
      rw [h1, Matrix.diagonal_apply_eq, hi]; simp
  have hη : (ρ * matLog τ).trace.re = ∑ i, w i * Real.log (s i) := by
    rw [Matrix.trace_mul_comm, hlog, trace_conjDiag_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hη]
  obtain ⟨M, hM1, hM⟩ := classical_cutoffs w s hw0 hw1 hs0 hsw hε hδ
  refine ⟨M, hM1, fun m hm => ?_⟩
  obtain ⟨hhi, hlo⟩ := hM m hm
  have hVm : (tpow m V)ᴴ * tpow m V = 1 := by rw [tpow_conjTranspose, tpow_mul, hV, tpow_one]
  have hVm' : tpow m V * (tpow m V)ᴴ = 1 := by rw [tpow_conjTranspose, tpow_mul, hV', tpow_one]
  have hτm : tpow m τ = conjDiag (tpow m V) (fun u => ∏ c, s (u c)) := by
    rw [← tpow_conjDiag, ← hspec]
  have hsm : ∀ u : Fin m → n, 0 ≤ ∏ c, s (u c) := fun u => Finset.prod_nonneg fun c _ => hs0 _
  have hdiag : ∀ u : Fin m → n,
      (((tpow m V)ᴴ * tpow m ρ * tpow m V) u u).re = ∏ c, w (u c) :=
    fun u => tpow_conj_diag_re m V hρ.1 u
  set η : ℝ := -∑ i, w i * Real.log (s i) with hηdef
  constructor
  · obtain ⟨hP1, hP2, hP3⟩ := indicator_projection hVm hVm'
      (fun u : Fin m → n => Real.exp (-((m : ℝ) * (η + ε))) ≤ ∏ c, s (u c)) (tpow m ρ)
    refine ⟨_, ⟨hP1, hP2⟩, ?_, ?_⟩
    · rw [hP3]
      simp only [hdiag]
      exact hhi
    · rw [hτm, conjDiag_smul, conjDiag_sub]
      refine conjDiag_posSemidef _ fun u => ?_
      split_ifs with hu
      · have := mul_le_mul_of_nonneg_left hu (Real.exp_pos ((m : ℝ) * (η + ε))).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
        linarith
      · have := mul_nonneg (Real.exp_pos ((m : ℝ) * (η + ε))).le (hsm u)
        linarith
  · obtain ⟨hP1, hP2, hP3⟩ := indicator_projection hVm hVm'
      (fun u : Fin m → n => ∏ c, s (u c) ≤ Real.exp (-((m : ℝ) * (η - ε)))) (tpow m ρ)
    refine ⟨_, ⟨hP1, hP2⟩, ?_, ?_⟩
    · rw [hP3]
      simp only [hdiag]
      exact hlo
    · rw [hτm, conjDiag_mul hVm, conjDiag_mul hVm, ← conjDiag_one hVm', conjDiag_smul,
        conjDiag_sub]
      refine conjDiag_posSemidef _ fun u => ?_
      split_ifs with hu
      · simpa using hu
      · simpa using (Real.exp_pos _).le

end Typical

end QuantumThermalization
