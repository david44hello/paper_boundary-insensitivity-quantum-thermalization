-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Core.PairFilters
import QuantumThermalization.Core.LocalLogMatrix
import QuantumThermalization.Proofs.MatrixTraceProps
import QuantumThermalization.Proofs.SemigroupDuhamel

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Trace identities for commutators and pair terms, and the derivative of a trace function -/

public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

set_option linter.unusedSectionVars false

lemma trace_pair_commuting {A B C Y : Matrix n n ℂ} (hA : B * A = A * B) (hC : B * C = C * B) :
    (((A * Y * C - C * Y * A) * Y + Y * (A * Y * C - C * Y * A)) * B).trace = 0 := by
  have h1 : (A * Y * C * Y * B).trace = (Y * C * Y * A * B).trace := by
    rw [Matrix.mul_assoc (Y * C * Y) A B, ← hA, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm (Y * C * Y * B) A]
    simp only [Matrix.mul_assoc]
  have h2 : (C * Y * A * Y * B).trace = (Y * A * Y * C * B).trace := by
    rw [Matrix.mul_assoc (Y * A * Y) C B, ← hC, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm (Y * A * Y * B) C]
    simp only [Matrix.mul_assoc]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.trace_add, Matrix.trace_sub,
    ← Matrix.mul_assoc]
  linear_combination h1 - h2

lemma trace_comm_commuting {G W Y : Matrix n n ℂ} (h : G * Y = Y * G) :
    (G * (W * Y - Y * W)).trace = 0 := by
  have h1 : (G * W * Y).trace = (G * Y * W).trace := by
    rw [h, Matrix.trace_mul_comm (G * W) Y, Matrix.mul_assoc]
  rw [Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, sub_self]

lemma trace_comm_leibniz (W Y L : Matrix n n ℂ) :
    (((W * Y - Y * W) * Y + Y * (W * Y - Y * W)) * L).trace +
      (Y * Y * (W * L - L * W)).trace = 0 := by
  have h1 : (W * Y * Y * L).trace = (Y * Y * L * W).trace := by
    rw [Matrix.trace_mul_comm (Y * Y * L) W]
    simp only [Matrix.mul_assoc]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.trace_add, Matrix.trace_sub,
    ← Matrix.mul_assoc]
  linear_combination h1

/-! ### The derivative of a trace function -/

/-- First-order Taylor bound at `a`, uniform on a compact interval. -/
private lemma taylor_remainder_bound {f : ℝ → ℝ} {a fa' : ℝ} (hc : Continuous f)
    (hf : HasDerivAt f fa' a) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b : ℝ, |b| ≤ r →
      |f b - f a - fa' * (b - a)| ≤ ε * |b - a| + K * (b - a) ^ 2 := by
  have h2 := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hf) hε
  obtain ⟨η, hη, h3⟩ := Metric.eventually_nhds_iff.mp h2
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn
    (f := fun b => f b - f a - fa' * (b - a)) (by fun_prop)
  refine ⟨|M| / η ^ 2, by positivity, fun b hb => ?_⟩
  by_cases hbη : |b - a| < η
  · have h4 := h3 (y := b) (by rwa [Real.dist_eq])
    simp only [Real.norm_eq_abs, smul_eq_mul] at h4
    rw [mul_comm fa']
    have h5 : 0 ≤ |M| / η ^ 2 * (b - a) ^ 2 := by positivity
    linarith
  · have h4 := hM b (abs_le.mp hb)
    rw [Real.norm_eq_abs] at h4
    have h5 : η ^ 2 ≤ (b - a) ^ 2 := by
      rw [← sq_abs (b - a)]
      exact pow_le_pow_left₀ hη.le (not_lt.mp hbη) 2
    have h6 : |M| ≤ |M| / η ^ 2 * (b - a) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left h5 (abs_nonneg M)
    have h7 : 0 ≤ ε * |b - a| := by positivity
    linarith [le_abs_self M]

private lemma conj_mul_eigU {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.property

private lemma eigU_mul_conj {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix n n ℂ) * (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.property

private lemma spectral_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  conv_lhs => rw [← cfc_id_eq_poly hA]
  exact cfc_eq_spectral_poly hA _

private lemma mul_eigU {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A * (hA.eigenvectorUnitary : Matrix n n ℂ) =
      (hA.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
  have h := congrArg (fun M => M * (hA.eigenvectorUnitary : Matrix n n ℂ)) (spectral_eq hA)
  simpa only [Matrix.mul_assoc, conj_mul_eigU, Matrix.mul_one] using h

private lemma conj_eigU_mul {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * A =
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
        (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  have h := congrArg (fun M => (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * M) (spectral_eq hA)
  simpa only [← Matrix.mul_assoc, conj_mul_eigU, Matrix.one_mul] using h

/-- Overlap matrix of two eigenbases. -/
private noncomputable def overlap {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Matrix n n ℂ :=
  (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hB.eigenvectorUnitary : Matrix n n ℂ)

private lemma overlap_mul_conj {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    overlap hA hB * (overlap hA hB)ᴴ = 1 := by
  unfold overlap
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (hB.eigenvectorUnitary : Matrix n n ℂ), eigU_mul_conj, Matrix.one_mul,
    conj_mul_eigU]

private lemma conj_mul_overlap {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (overlap hA hB)ᴴ * overlap hA hB = 1 := by
  unfold overlap
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (hA.eigenvectorUnitary : Matrix n n ℂ), eigU_mul_conj, Matrix.one_mul,
    conj_mul_eigU]

private lemma overlap_row_sum {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i : n) : ∑ j, ‖overlap hA hB i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (overlap_mul_conj hA hB) i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have h2 : ((∑ j, ‖overlap hA hB i j‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj']
  exact_mod_cast h2

private lemma overlap_col_sum {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (j : n) : ∑ i, ‖overlap hA hB i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (conj_mul_overlap hA hB) j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have h2 : ((∑ i, ‖overlap hA hB i j‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul']
  exact_mod_cast h2

private lemma overlap_norm_le_one {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i j : n) : ‖overlap hA hB i j‖ ≤ 1 := by
  have h1 : ‖overlap hA hB i j‖ ^ 2 ≤ 1 := by
    rw [← overlap_row_sum hA hB i]
    exact Finset.single_le_sum (f := fun k => ‖overlap hA hB i k‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp h1

/-- Entries of `U* (B - A) W` for the two eigenbases `U` of `A` and `W` of `B`. -/
private lemma conj_sub_apply {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i j : n) :
    ((hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (B - A) *
      (hB.eigenvectorUnitary : Matrix n n ℂ)) i j =
      overlap hA hB i j * ((hB.eigenvalues j - hA.eigenvalues i : ℝ) : ℂ) := by
  have h1 : (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * B * (hB.eigenvectorUnitary : Matrix n n ℂ) =
      overlap hA hB * Matrix.diagonal (fun k => (hB.eigenvalues k : ℂ)) := by
    unfold overlap
    rw [Matrix.mul_assoc, mul_eigU hB, Matrix.mul_assoc]
  have h2 : (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * A * (hB.eigenvectorUnitary : Matrix n n ℂ) =
      Matrix.diagonal (fun k => (hA.eigenvalues k : ℂ)) * overlap hA hB := by
    unfold overlap
    rw [conj_eigU_mul hA, Matrix.mul_assoc]
  rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2, Matrix.sub_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  push_cast
  ring

private lemma re_trace_cfc_mul_sub {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (g : ℝ → ℝ) :
    Complex.re (cfc g A * (B - A)).trace =
      ∑ i, ∑ j, ‖overlap hA hB i j‖ ^ 2 *
        (g (hA.eigenvalues i) * (hB.eigenvalues j - hA.eigenvalues i)) := by
  have h1 : (cfc g A * (B - A)).trace =
      (Matrix.diagonal (fun i => (g (hA.eigenvalues i) : ℂ)) *
        (((hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (B - A) *
          (hB.eigenvectorUnitary : Matrix n n ℂ)) * (overlap hA hB)ᴴ)).trace := by
    have h2 : ((hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (B - A) *
        (hB.eigenvectorUnitary : Matrix n n ℂ)) * (overlap hA hB)ᴴ =
        (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (B - A) *
          (hA.eigenvectorUnitary : Matrix n n ℂ) := by
      unfold overlap
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc (hB.eigenvectorUnitary : Matrix n n ℂ), eigU_mul_conj, Matrix.one_mul]
    rw [h2, cfc_eq_spectral_poly hA g, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.trace_mul_comm (hA.eigenvectorUnitary : Matrix n n ℂ)]
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.diagonal_mul, Matrix.mul_apply, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conj_sub_apply hA hB, Matrix.conjTranspose_apply, Complex.star_def]
  have h3 : (g (hA.eigenvalues i) : ℂ) *
      (overlap hA hB i j * ((hB.eigenvalues j - hA.eigenvalues i : ℝ) : ℂ) *
        (starRingEnd ℂ) (overlap hA hB i j)) =
      ((‖overlap hA hB i j‖ ^ 2 *
        (g (hA.eigenvalues i) * (hB.eigenvalues j - hA.eigenvalues i)) : ℝ) : ℂ) := by
    have h4 := Complex.mul_conj' (overlap hA hB i j)
    push_cast
    rw [← h4]
    ring
  rw [h3, Complex.ofReal_re]

/-- The first-order remainder of a trace function as a double sum over both eigenbases. -/
private lemma trace_remainder_eq {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (f g : ℝ → ℝ) :
    Complex.re (cfc f B).trace - Complex.re (cfc f A).trace -
        Complex.re (cfc g A * (B - A)).trace =
      ∑ i, ∑ j, ‖overlap hA hB i j‖ ^ 2 *
        (f (hB.eigenvalues j) - f (hA.eigenvalues i) -
          g (hA.eigenvalues i) * (hB.eigenvalues j - hA.eigenvalues i)) := by
  have hBsum : Complex.re (cfc f B).trace =
      ∑ i, ∑ j, ‖overlap hA hB i j‖ ^ 2 * f (hB.eigenvalues j) := by
    rw [cfc_trace_re_eq_sum_poly hB, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, overlap_col_sum, one_mul]
  have hAsum : Complex.re (cfc f A).trace =
      ∑ i, ∑ j, ‖overlap hA hB i j‖ ^ 2 * f (hA.eigenvalues i) := by
    rw [cfc_trace_re_eq_sum_poly hA]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, overlap_row_sum, one_mul]
  rw [hBsum, hAsum, re_trace_cfc_mul_sub hA hB g, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma overlap_mul_diff_le {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i j : n) :
    ‖overlap hA hB i j‖ * |hB.eigenvalues j - hA.eigenvalues i| ≤ opNorm (B - A) := by
  have h1 := norm_entry_le_opNorm ((hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (B - A) *
      (hB.eigenvectorUnitary : Matrix n n ℂ)) i j
  rw [conj_sub_apply hA hB, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
  refine h1.trans ?_
  have hU : opNorm (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ ≤ 1 := by
    rw [opNorm_conjTranspose]; exact opNorm_eigenvectorUnitary_le hA
  have hW : opNorm (hB.eigenvectorUnitary : Matrix n n ℂ) ≤ 1 := opNorm_eigenvectorUnitary_le hB
  calc opNorm ((hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (B - A) *
        (hB.eigenvectorUnitary : Matrix n n ℂ))
      ≤ opNorm ((hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (B - A)) *
          opNorm (hB.eigenvectorUnitary : Matrix n n ℂ) := opNorm_mul_le _ _
    _ ≤ opNorm ((hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (B - A)) :=
        mul_le_of_le_one_right (opNorm_nonneg _) hW
    _ ≤ opNorm (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * opNorm (B - A) := opNorm_mul_le _ _
    _ ≤ opNorm (B - A) := mul_le_of_le_one_left (opNorm_nonneg _) hU

/-- One summand of the remainder. -/
private lemma remainder_term_le {p x T ε K h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 ≤ ε)
    (hK : 0 ≤ K) (hT : |T| ≤ ε * |x| + K * x ^ 2) (hpx : p * |x| ≤ h) :
    |p ^ 2 * T| ≤ ε * h + K * h ^ 2 := by
  have h0 : 0 ≤ p * |x| := by positivity
  have h1 : p ^ 2 * |x| ≤ h := by nlinarith
  have h2 : (p * |x|) ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ h0 hpx 2
  have h3 : (p * |x|) ^ 2 = p ^ 2 * x ^ 2 := by rw [mul_pow, sq_abs]
  rw [abs_mul, abs_of_nonneg (sq_nonneg p)]
  calc p ^ 2 * |T| ≤ p ^ 2 * (ε * |x| + K * x ^ 2) :=
        mul_le_mul_of_nonneg_left hT (sq_nonneg p)
    _ = ε * (p ^ 2 * |x|) + K * (p ^ 2 * x ^ 2) := by ring
    _ ≤ ε * h + K * h ^ 2 := by
        rw [← h3]
        exact add_le_add (mul_le_mul_of_nonneg_left h1 hε) (mul_le_mul_of_nonneg_left h2 hK)

/-- The remainder is quadratically small up to an arbitrarily small linear term. -/
private lemma trace_remainder_le {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B : Matrix n n ℂ, B.IsHermitian → opNorm (B - A) ≤ 1 →
      |Complex.re (cfc f B).trace - Complex.re (cfc f A).trace -
        Complex.re (cfc f' A * (B - A)).trace| ≤
      (Fintype.card n : ℝ) ^ 2 * (ε * opNorm (B - A) + K * opNorm (B - A) ^ 2) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  choose K hK0 hK using fun i : n =>
    taylor_remainder_bound hc (hf (hA.eigenvalues i)) (opNorm A + 1) hε
  refine ⟨∑ i, K i, Finset.sum_nonneg fun i _ => hK0 i, fun B hB hh => ?_⟩
  have hBn : opNorm B ≤ opNorm A + 1 := by
    have h1 : opNorm (A + (B - A)) ≤ opNorm A + opNorm (B - A) := opNorm_add_le _ _
    rw [add_sub_cancel] at h1
    linarith
  rw [trace_remainder_eq hA hB f f']
  have hterm : ∀ i j, |‖overlap hA hB i j‖ ^ 2 *
        (f (hB.eigenvalues j) - f (hA.eigenvalues i) -
          f' (hA.eigenvalues i) * (hB.eigenvalues j - hA.eigenvalues i))| ≤
      ε * opNorm (B - A) + (∑ i, K i) * opNorm (B - A) ^ 2 := fun i j => by
    refine remainder_term_le (norm_nonneg _) (overlap_norm_le_one hA hB i j) hε.le
      (Finset.sum_nonneg fun i _ => hK0 i) ?_ (overlap_mul_diff_le hA hB i j)
    refine (hK i _ ((eigenvalues_abs_le_opNorm hB j).trans hBn)).trans ?_
    have h1 : K i ≤ ∑ i, K i :=
      Finset.single_le_sum (fun i _ => hK0 i) (Finset.mem_univ i)
    have h2 := mul_le_mul_of_nonneg_right h1
      (sq_nonneg (hB.eigenvalues j - hA.eigenvalues i))
    linarith
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => hterm i j)).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- `X ↦ Re Tr(G X)` as a real continuous linear map. -/
private noncomputable def reTraceMulLeft (G : Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] ℝ :=
  ({ toFun := fun X => Complex.re (G * X).trace
     map_add' := fun X X' => by rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
     map_smul' := fun r X => by
       rw [Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re]
       rfl } : Matrix n n ℂ →ₗ[ℝ] ℝ).toContinuousLinearMap

private lemma reTraceMulLeft_apply (G X : Matrix n n ℂ) :
    reTraceMulLeft G X = Complex.re (G * X).trace := rfl

/-- The Fréchet derivative of `B ↦ Re Tr f(B)` within the Hermitian matrices. -/
private lemma hasFDerivWithinAt_re_trace_cfc {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    HasFDerivWithinAt (fun B : Matrix n n ℂ => Complex.re (cfc f B).trace)
      (reTraceMulLeft (cfc f' A)) {B | B.IsHermitian} A := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  set N : ℝ := (Fintype.card n : ℝ) ^ 2 with hN
  have hN0 : 0 ≤ N := by positivity
  obtain ⟨K, hK0, hK⟩ := trace_remainder_le hf hA (ε := c / (2 * (N + 1))) (by positivity)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min 1 (c / (2 * (N * K + 1))), lt_min one_pos (by positivity), fun B hB hBH => ?_⟩
  rw [dist_eq_norm] at hB
  have hh1 : opNorm (B - A) ≤ 1 := (hB.trans_le (min_le_left _ _)).le
  have hh2 : opNorm (B - A) ≤ c / (2 * (N * K + 1)) := (hB.trans_le (min_le_right _ _)).le
  have hh0 := opNorm_nonneg (B - A)
  rw [reTraceMulLeft_apply, Real.norm_eq_abs]
  refine (hK B hBH hh1).trans ?_
  change _ ≤ c * opNorm (B - A)
  set h := opNorm (B - A)
  have h1 : N * (c / (2 * (N + 1))) ≤ c / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2 : N * K * h ≤ c / 2 := by
    have hNK : 0 ≤ N * K := by positivity
    calc N * K * h ≤ N * K * (c / (2 * (N * K + 1))) := mul_le_mul_of_nonneg_left hh2 hNK
      _ ≤ c / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
  calc N * (c / (2 * (N + 1)) * h + K * h ^ 2)
      = (N * (c / (2 * (N + 1))) + N * K * h) * h := by ring
    _ ≤ (c / 2 + c / 2) * h := mul_le_mul_of_nonneg_right (add_le_add h1 h2) hh0
    _ = c * h := by ring

theorem hasDerivWithinAt_re_trace_cfc
    {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) {S : Set ℝ} {s₀ : ℝ} (hs₀ : s₀ ∈ S)
    {Y : ℝ → Matrix n n ℂ} {Y' : Matrix n n ℂ} (hH : ∀ s ∈ S, (Y s).IsHermitian)
    (hY : HasDerivWithinAt Y Y' S s₀) :
    HasDerivWithinAt (fun s => Complex.re (cfc f (Y s)).trace)
      (Complex.re (cfc f' (Y s₀) * Y').trace) S s₀ :=
  (hasFDerivWithinAt_re_trace_cfc hf (hH s₀ hs₀)).comp_hasDerivWithinAt s₀ hY hH

end QuantumThermalization
