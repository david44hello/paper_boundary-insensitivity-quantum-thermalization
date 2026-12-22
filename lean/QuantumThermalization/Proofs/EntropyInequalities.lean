-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Defs.SpinAlgebra
import all QuantumThermalization.Proofs.EntropyPath.TraceAlgebra
import QuantumThermalization.Core.LocalLogMatrix
import QuantumThermalization.Proofs.MatrixTraceProps
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pinsker's inequality and a bound for the entropy difference

Both proofs work with the overlap matrix `O` of the eigenbases of two Hermitian matrices, whose
entries give the doubly stochastic weights `|O_ij|²`.

1. Pinsker. With eigenvalues `s_i` of `σ` and `p_j` of `ρ`, the relative entropy is
   `∑ |O_ij|² (p_j log (p_j / s_i) - p_j + s_i)`. Each summand is at least
   `|O_ij|² 3 (p_j - s_i)² / (2 (p_j + 2 s_i))`, and `|O_ij|² (p_j - s_i)²` is the squared modulus of
   an entry of `ρ - σ` between the two eigenbases. The Cauchy–Schwarz inequality with the weights
   `2 (p_j + 2 s_i) / 3`, whose total is `2`, gives `‖ρ - σ‖₁² ≤ 2 D(ρ ‖ σ)`.
2. Entropy difference. Let `r` be the diagonal of `ρ₂` in the eigenbasis of `ρ₁`, and `p` the eigenvalues
   of `ρ₁`. Concavity gives `S(ρ₂) ≤ H(r)`, and `∑ |r_i - p_i| ≤ ‖ρ₂ - ρ₁‖₁`. An elementary bound on
   `-r log r + p log p` gives `S(ρ₂) - S(ρ₁) ≤ ‖ρ₂ - ρ₁‖₁ log D + 1` in dimension `D`.
-/

public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### Scalar inequalities -/

/-- The derivative of the function in `three_mul_sq_le`, up to a positive factor. -/
private lemma monotoneOn_log_sub :
    MonotoneOn (fun x : ℝ => Real.log x - 3 / 2 * ((x - 1) * (x + 5) / (x + 2) ^ 2))
      (Set.Ioi 0) := by
  have hd : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ => Real.log x - 3 / 2 * ((x - 1) * (x + 5) / (x + 2) ^ 2))
        (1 / x - 27 / (x + 2) ^ 3) x := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have h1 : HasDerivAt (fun x : ℝ => (x - 1) * (x + 5)) (1 * (x + 5) + (x - 1) * 1) x :=
      ((hasDerivAt_id x).sub_const 1).mul ((hasDerivAt_id x).add_const 5)
    have h2 : HasDerivAt (fun x : ℝ => (x + 2) ^ 2) ((2 : ℕ) * (x + 2) ^ (2 - 1) * 1) x :=
      ((hasDerivAt_id x).add_const 2).pow 2
    have h3 := (Real.hasDerivAt_log hx0.ne').sub
      ((h1.div h2 (by positivity)).const_mul (3 / 2))
    refine h3.congr_deriv ?_
    field_simp
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioi]
    exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    rw [(hd x hx).deriv, sub_nonneg, div_le_div_iff₀ (by positivity) hx0]
    nlinarith [mul_nonneg hx0.le (sq_nonneg (x - 1)), sq_nonneg (x - 1)]

private lemma hasDerivAt_entropy_gap {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => x * Real.log x - x + 1 - 3 / 2 * ((x - 1) ^ 2 / (x + 2)))
      (Real.log x - 3 / 2 * ((x - 1) * (x + 5) / (x + 2) ^ 2)) x := by
  have h1 : HasDerivAt (fun x : ℝ => (x - 1) ^ 2) ((2 : ℕ) * (x - 1) ^ (2 - 1) * 1) x :=
    ((hasDerivAt_id x).sub_const 1).pow 2
  have h2 : HasDerivAt (fun x : ℝ => x + 2) 1 x := (hasDerivAt_id x).add_const 2
  have h3 := (((Real.hasDerivAt_mul_log hx.ne').sub (hasDerivAt_id x)).add_const 1).sub
    ((h1.div h2 (by positivity)).const_mul (3 / 2))
  refine h3.congr_deriv ?_
  field_simp
  ring

/-- `3 (x - 1)² / (2 (x + 2)) ≤ x log x - x + 1` for `x > 0`. -/
private lemma three_mul_sq_le {x : ℝ} (hx : 0 < x) :
    3 / 2 * ((x - 1) ^ 2 / (x + 2)) ≤ x * Real.log x - x + 1 := by
  set F : ℝ → ℝ := fun x => x * Real.log x - x + 1 - 3 / 2 * ((x - 1) ^ 2 / (x + 2)) with hF
  set G : ℝ → ℝ := fun x => Real.log x - 3 / 2 * ((x - 1) * (x + 5) / (x + 2) ^ 2) with hG
  have hd : ∀ y : ℝ, 0 < y → HasDerivAt F (G y) y := fun y hy => hasDerivAt_entropy_gap hy
  have hG1 : G 1 = 0 := by simp [hG]
  have hF1 : F 1 = 0 := by simp [hF]
  have hmono : MonotoneOn G (Set.Ioi 0) := monotoneOn_log_sub
  suffices h : F 1 ≤ F x by
    rw [hF1] at h
    simp only [hF] at h
    linarith
  rcases le_total 1 x with h1 | h1
  · refine monotoneOn_of_deriv_nonneg (convex_Ici (1 : ℝ))
      (fun y hy => (hd y (one_pos.trans_le hy)).continuousAt.continuousWithinAt) ?_ ?_
      (Set.mem_Ici.2 le_rfl) h1 h1
    · rw [interior_Ici]
      exact fun y hy => (hd y (one_pos.trans hy)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro y hy
      have hy1 : (1 : ℝ) < y := hy
      rw [(hd y (one_pos.trans hy1)).deriv, ← hG1]
      exact hmono (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 (one_pos.trans hy1)) hy1.le
  · refine antitoneOn_of_deriv_nonpos (convex_Ioc (0 : ℝ) 1)
      (fun y hy => (hd y hy.1).continuousAt.continuousWithinAt) ?_ ?_
      (Set.mem_Ioc.2 ⟨hx, h1⟩) (Set.mem_Ioc.2 ⟨one_pos, le_rfl⟩) h1
    · rw [interior_Ioc]
      exact fun y hy => (hd y hy.1).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc]
      intro y hy
      rw [(hd y hy.1).deriv, ← hG1]
      exact hmono (Set.mem_Ioi.2 hy.1) (Set.mem_Ioi.2 one_pos) hy.2.le

/-- One summand of the relative entropy bounds a weighted square. -/
private lemma entropy_term_ge {p s : ℝ} (hp : 0 ≤ p) (hs : 0 < s) :
    3 / 2 * ((p - s) ^ 2 / (p + 2 * s)) ≤
      p * Real.log p - s * Real.log s - (Real.log s + 1) * (p - s) := by
  rcases hp.eq_or_lt with rfl | hp
  · have h : 3 / 2 * ((0 - s) ^ 2 / (0 + 2 * s)) = 3 / 4 * s := by field_simp; ring
    rw [h]
    simp only [zero_mul]
    linarith
  · have h := mul_le_mul_of_nonneg_left (three_mul_sq_le (div_pos hp hs)) hs.le
    rw [Real.log_div hp.ne' hs.ne'] at h
    have h1 : s * (3 / 2 * ((p / s - 1) ^ 2 / (p / s + 2))) =
        3 / 2 * ((p - s) ^ 2 / (p + 2 * s)) := by field_simp
    have h2 : s * (p / s * (Real.log p - Real.log s) - p / s + 1) =
        p * Real.log p - s * Real.log s - (Real.log s + 1) * (p - s) := by field_simp; ring
    rwa [h1, h2] at h

/-- `-a log a ≤ a log D + 1 / D - a`: the tangent of `-a log a` at `1 / D`. -/
private lemma neg_mul_log_le_tangent {a D : ℝ} (ha : 0 ≤ a) (hD : 0 < D) :
    -(a * Real.log a) ≤ a * Real.log D + D⁻¹ - a := by
  rcases ha.eq_or_lt with rfl | ha
  · simp only [zero_mul, neg_zero, zero_add, sub_zero]
    positivity
  · have h := Real.log_le_sub_one_of_pos (inv_pos.2 (mul_pos ha hD))
    rw [Real.log_inv, Real.log_mul ha.ne' hD.ne'] at h
    have h1 := mul_le_mul_of_nonneg_left h ha.le
    have h2 : a * ((a * D)⁻¹ - 1) = D⁻¹ - a := by field_simp
    rw [h2] at h1
    linarith

/-- Change of `-x log x` between two points of the unit interval. -/
private lemma neg_mul_log_sub_le {p r D : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hr : 0 ≤ r)
    (hD : 1 ≤ D) :
    -(r * Real.log r) + p * Real.log p ≤ |r - p| * Real.log D + D⁻¹ + (p - r) := by
  have hD0 : 0 < D := one_pos.trans_le hD
  have hDi : 0 < D⁻¹ := inv_pos.2 hD0
  rcases le_total p r with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    have h1 := neg_mul_log_le_tangent (sub_nonneg.2 h) hD0
    have h2 : p * Real.log p ≤ p * Real.log r := by
      rcases hp.eq_or_lt with rfl | hp
      · simp
      · exact mul_le_mul_of_nonneg_left (Real.log_le_log hp h) hp.le
    have h3 : (r - p) * Real.log (r - p) ≤ (r - p) * Real.log r := by
      rcases (sub_nonneg.2 h).eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · exact mul_le_mul_of_nonneg_left (Real.log_le_log h0 (by linarith)) h0.le
    linarith
  · have h4 : 0 ≤ |r - p| * Real.log D := mul_nonneg (abs_nonneg _) (Real.log_nonneg hD)
    suffices h5 : -(r * Real.log r) + p * Real.log p ≤ p - r by linarith
    rcases hr.eq_or_lt with rfl | hr
    · have h6 := mul_nonpos_of_nonneg_of_nonpos hp (Real.log_nonpos hp hp1)
      simp only [zero_mul, neg_zero, zero_add, sub_zero]
      linarith
    · have hp0 : 0 < p := hr.trans_le h
      have h6 : p * Real.log p ≤ r * Real.log p :=
        mul_le_mul_of_nonpos_right h (Real.log_nonpos hp hp1)
      have h7 := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hp0 hr)) hr.le
      rw [Real.log_div hp0.ne' hr.ne'] at h7
      have h8 : r * (p / r - 1) = p - r := by field_simp
      rw [h8] at h7
      linarith

section Matrices

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Eigenvalues of a state and entries of a unitary matrix -/

private lemma sum_eigenvalues_eq_one {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (h1 : ρ.trace = 1) :
    ∑ i, hρ.eigenvalues i = 1 := by
  have h := cfc_trace_re_eq_sum_poly hρ (fun u => u)
  rw [cfc_id_eq_poly hρ, h1, Complex.one_re] at h
  exact h.symm

private lemma eigenvalue_le_one {ρ : Matrix n n ℂ} (hρ : IsState ρ) (i : n) :
    hρ.1.isHermitian.eigenvalues i ≤ 1 := by
  rw [← sum_eigenvalues_eq_one hρ.1.isHermitian hρ.2]
  exact Finset.single_le_sum (f := hρ.1.isHermitian.eigenvalues)
    (fun j _ => hρ.1.eigenvalues_nonneg j) (Finset.mem_univ i)

private lemma unitary_row_sum {U : Matrix n n ℂ} (hU : IsUnitaryMat U) (i : n) :
    ∑ j, ‖U i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun hU.2 i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have h2 : ((∑ j, ‖U i j‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj']
  exact_mod_cast h2

private lemma unitary_col_sum {U : Matrix n n ℂ} (hU : IsUnitaryMat U) (j : n) :
    ∑ i, ‖U i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun hU.1 j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have h2 : ((∑ i, ‖U i j‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul']
  exact_mod_cast h2

private lemma re_trace_mul_matLog_self {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) :
    Complex.re (ρ * matLog ρ).trace = ∑ j, hρ.eigenvalues j * Real.log (hρ.eigenvalues j) := by
  have h : ρ * matLog ρ = cfc (fun u : ℝ => u * Real.log u) ρ := by
    unfold matLog
    rw [← cfc_mul_cfc_poly hρ (fun u => u) Real.log, cfc_id_eq_poly hρ]
  rw [h, cfc_trace_re_eq_sum_poly hρ]

/-! ### Pinsker's inequality -/

/-- The relative entropy as a double sum over both eigenbases. -/
private lemma relEnt_eq_sum {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (htr : ρ.trace = σ.trace) :
    relEnt ρ σ = ∑ i, ∑ j, ‖overlap hσ hρ i j‖ ^ 2 *
      (hρ.eigenvalues j * Real.log (hρ.eigenvalues j) -
        hσ.eigenvalues i * Real.log (hσ.eigenvalues i) -
        (Real.log (hσ.eigenvalues i) + 1) * (hρ.eigenvalues j - hσ.eigenvalues i)) := by
  rw [← trace_remainder_eq hσ hρ (fun u => u * Real.log u) (fun u => Real.log u + 1),
    cfc_add_poly hσ Real.log (fun _ => 1), cfc_one_eq_poly hσ,
    cfc_trace_re_eq_sum_poly hρ, cfc_trace_re_eq_sum_poly hσ,
    ← re_trace_mul_matLog_self hρ, ← re_trace_mul_matLog_self hσ]
  change Complex.re (ρ * (matLog ρ - matLog σ)).trace = _ - _ -
    Complex.re ((matLog σ + 1) * (ρ - σ)).trace
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, htr, sub_self, add_zero,
    Matrix.trace_mul_comm (matLog σ) ρ, Matrix.trace_mul_comm (matLog σ) σ, Complex.sub_re,
    Complex.sub_re]
  ring

/-- A trace pairing with a difference of Hermitian matrices, entry by entry in both eigenbases. -/
private lemma abs_re_trace_mul_sub_le {A B : Matrix n n ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (U : Matrix n n ℂ) :
    |Complex.re (U * (B - A)).trace| ≤ ∑ i, ∑ j,
      ‖((hB.eigenvectorUnitary : Matrix n n ℂ)ᴴ * U * (hA.eigenvectorUnitary : Matrix n n ℂ)) j i‖ *
        (‖overlap hA hB i j‖ * |hB.eigenvalues j - hA.eigenvalues i|) := by
  set V : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ) with hV
  set W : Matrix n n ℂ := (hB.eigenvectorUnitary : Matrix n n ℂ) with hW
  have h1 : (U * (B - A)).trace = ((Wᴴ * U * V) * (Vᴴ * (B - A) * W)).trace := by
    have h2 : (Wᴴ * U * V) * (Vᴴ * (B - A) * W) = Wᴴ * (U * (V * Vᴴ) * (B - A) * W) := by
      simp only [Matrix.mul_assoc]
    rw [h2, hV, eigU_mul_conj hA, Matrix.mul_one, Matrix.trace_mul_comm Wᴴ, Matrix.mul_assoc, hW,
      eigU_mul_conj hB, Matrix.mul_one]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [h1, Matrix.trace, Finset.sum_comm]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, hV, hW, conj_sub_apply hA hB, norm_mul, Complex.norm_real, Real.norm_eq_abs]

/-- The weights of the Cauchy–Schwarz inequality have total `2`. -/
private lemma sum_weights_eq_two {U : Matrix n n ℂ} (hU : IsUnitaryMat U) {p s : n → ℝ}
    (hp : ∑ j, p j = 1) (hs : ∑ i, s i = 1) :
    ∑ i, ∑ j, ‖U j i‖ ^ 2 * (2 / 3 * (p j + 2 * s i)) = 2 := by
  have h1 : ∑ i, ∑ j, ‖U j i‖ ^ 2 * p j = 1 := by
    rw [Finset.sum_comm, ← hp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, unitary_row_sum hU, one_mul]
  have h2 : ∑ i, ∑ j, ‖U j i‖ ^ 2 * s i = 1 := by
    rw [← hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, unitary_col_sum hU, one_mul]
  calc ∑ i, ∑ j, ‖U j i‖ ^ 2 * (2 / 3 * (p j + 2 * s i))
      = 2 / 3 * ∑ i, ∑ j, ‖U j i‖ ^ 2 * p j + 4 / 3 * ∑ i, ∑ j, ‖U j i‖ ^ 2 * s i := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = 2 := by rw [h1, h2]; norm_num

/-- Quantum Pinsker inequality (`‖ρ - σ‖₁² ≤ 2 D_rel(ρ ‖ σ)`). -/
theorem quantum_pinsker_proved : ∀ {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ), IsState ρ → σ.PosDef → σ.trace = 1 →
      (trNorm (ρ - σ)) ^ 2 ≤ 2 * relEnt ρ σ := by
  intro n _ _ ρ σ hρ hσ hσ1
  have hρh := hρ.1.isHermitian
  have hσh := hσ.isHermitian
  obtain ⟨U, -, hU, -, htr⟩ := trNorm_eq_re_trace_mul_unitary (hρh.sub hσh)
  set X : Matrix n n ℂ :=
    (hρh.eigenvectorUnitary : Matrix n n ℂ)ᴴ * U * (hσh.eigenvectorUnitary : Matrix n n ℂ) with hX
  have hXu : IsUnitaryMat X := by
    constructor
    · calc Xᴴ * X = (hσh.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (Uᴴ *
            ((hρh.eigenvectorUnitary : Matrix n n ℂ) * (hρh.eigenvectorUnitary : Matrix n n ℂ)ᴴ) *
              U) * (hσh.eigenvectorUnitary : Matrix n n ℂ) := by
            rw [hX]
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
        _ = 1 := by
            rw [eigU_mul_conj hρh, Matrix.mul_one, hU.1, Matrix.mul_one, conj_mul_eigU hσh]
    · calc X * Xᴴ = (hρh.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (U *
            ((hσh.eigenvectorUnitary : Matrix n n ℂ) * (hσh.eigenvectorUnitary : Matrix n n ℂ)ᴴ) *
              Uᴴ) * (hρh.eigenvectorUnitary : Matrix n n ℂ) := by
            rw [hX]
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
        _ = 1 := by
            rw [eigU_mul_conj hσh, Matrix.mul_one, hU.2, Matrix.mul_one, conj_mul_eigU hρh]
  have hp : ∀ j, 0 ≤ hρh.eigenvalues j := hρ.1.eigenvalues_nonneg
  have hs : ∀ i, 0 < hσh.eigenvalues i := hσ.eigenvalues_pos
  have hle : trNorm (ρ - σ) ≤ ∑ x : n × n, ‖X x.2 x.1‖ *
      (‖overlap hσh hρh x.1 x.2‖ * |hρh.eigenvalues x.2 - hσh.eigenvalues x.1|) := by
    rw [Fintype.sum_prod_type, htr]
    exact (le_abs_self _).trans (abs_re_trace_mul_sub_le hσh hρh U)
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (n × n))
    (r := fun x => ‖X x.2 x.1‖ *
      (‖overlap hσh hρh x.1 x.2‖ * |hρh.eigenvalues x.2 - hσh.eigenvalues x.1|))
    (f := fun x => ‖X x.2 x.1‖ ^ 2 * (2 / 3 * (hρh.eigenvalues x.2 + 2 * hσh.eigenvalues x.1)))
    (g := fun x => ‖overlap hσh hρh x.1 x.2‖ ^ 2 *
      (3 / 2 * ((hρh.eigenvalues x.2 - hσh.eigenvalues x.1) ^ 2 /
        (hρh.eigenvalues x.2 + 2 * hσh.eigenvalues x.1))))
    (fun x _ => by have := hp x.2; have := hs x.1; positivity)
    (fun x _ => by have := hp x.2; have := hs x.1; positivity)
    (fun x _ => by
      have h1 := hp x.2
      have h2 := hs x.1
      have h3 : hρh.eigenvalues x.2 + 2 * hσh.eigenvalues x.1 ≠ 0 := by positivity
      refine le_of_eq ?_
      rw [mul_pow, mul_pow, sq_abs]
      field_simp)
  refine (pow_le_pow_left₀ (trNorm_nonneg _) hle 2).trans (hcs.trans ?_)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type,
    sum_weights_eq_two hXu (sum_eigenvalues_eq_one hρh hρ.2) (sum_eigenvalues_eq_one hσh hσ1),
    relEnt_eq_sum hρh hσh (hρ.2.trans hσ1.symm)]
  refine mul_le_mul_of_nonneg_left ?_ two_pos.le
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (entropy_term_ge (hp j) (hs i)) (sq_nonneg _)

/-! ### Continuity of the entropy -/

/-- The diagonal of a Hermitian difference in an eigenbasis is bounded by its trace norm. -/
private lemma sum_abs_diag_le {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∑ i, |∑ j, ‖overlap hA hB i j‖ ^ 2 * hB.eigenvalues j - hA.eigenvalues i| ≤
      trNorm (B - A) := by
  set V : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ) with hV
  set W : Matrix n n ℂ := (hB.eigenvectorUnitary : Matrix n n ℂ) with hW
  set x : n → ℝ := fun i => ∑ j, ‖overlap hA hB i j‖ ^ 2 * hB.eigenvalues j - hA.eigenvalues i
    with hx
  set S : Matrix n n ℂ := Matrix.diagonal (fun i => ((SignType.sign (x i) : ℝ) : ℂ)) with hS
  have hdiag : ∀ i, (Vᴴ * (B - A) * V) i i = (x i : ℂ) := by
    intro i
    have h1 : Vᴴ * (B - A) * V = (Vᴴ * (B - A) * W) * (overlap hA hB)ᴴ := by
      unfold overlap
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc _ W,
        ← Matrix.mul_assoc W, hW, eigU_mul_conj hB, Matrix.one_mul]
    have h2 : x i = ∑ j, ‖overlap hA hB i j‖ ^ 2 * (hB.eigenvalues j - hA.eigenvalues i) := by
      simp only [hx, mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, overlap_row_sum, one_mul]
    rw [h1, Matrix.mul_apply, h2]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hV, hW, conj_sub_apply hA hB, Matrix.conjTranspose_apply, Complex.star_def,
      ← Complex.mul_conj']
    push_cast
    ring
  have htr : Complex.re ((V * S * Vᴴ) * (B - A)).trace = ∑ i, |x i| := by
    have h1 : ((V * S * Vᴴ) * (B - A)).trace = (S * (Vᴴ * (B - A) * V)).trace := by
      rw [Matrix.mul_assoc V, Matrix.mul_assoc V, Matrix.trace_mul_comm V]
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, hS, Matrix.diagonal_mul, hdiag, ← Complex.ofReal_mul,
      Complex.ofReal_re, sign_mul_self]
  have hSn : opNorm S ≤ 1 := by
    refine opNorm_diagonal_le _ 1 zero_le_one fun i => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    rcases lt_trichotomy (x i) 0 with h | h | h <;> simp [h]
  have hVn : opNorm V ≤ 1 := opNorm_eigenvectorUnitary_le hA
  have hop : opNorm (V * S * Vᴴ) ≤ 1 := by
    refine (opNorm_mul_le _ _).trans ?_
    rw [opNorm_conjTranspose]
    have hVS : opNorm (V * S) ≤ 1 :=
      (opNorm_mul_le _ _).trans ((mul_le_of_le_one_left (opNorm_nonneg _) hVn).trans hSn)
    exact (mul_le_of_le_one_left (opNorm_nonneg _) hVS).trans hVn
  rw [← htr]
  refine (le_abs_self _).trans
    ((abs_re_trace_mul_le_opNorm_mul_trNorm _ (hB.sub hA)).trans ?_)
  exact mul_le_of_le_one_left (trNorm_nonneg _) hop

/-- The entropy of a state is at most the entropy of its diagonal in any eigenbasis. -/
private lemma sum_entropy_le_diag {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.PosSemidef) :
    ∑ j, Real.negMulLog (hB.isHermitian.eigenvalues j) ≤
      ∑ i, Real.negMulLog (∑ j, ‖overlap hA hB.isHermitian i j‖ ^ 2 *
        hB.isHermitian.eigenvalues j) := by
  have h1 : ∑ j, Real.negMulLog (hB.isHermitian.eigenvalues j) =
      ∑ i, ∑ j, ‖overlap hA hB.isHermitian i j‖ ^ 2 *
        Real.negMulLog (hB.isHermitian.eigenvalues j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, overlap_col_sum, one_mul]
  rw [h1]
  refine Finset.sum_le_sum fun i _ => ?_
  have h2 := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
    (w := fun j => ‖overlap hA hB.isHermitian i j‖ ^ 2)
    (p := fun j => hB.isHermitian.eigenvalues j) (fun j _ => sq_nonneg _)
    (overlap_row_sum hA hB.isHermitian i) (fun j _ => hB.eigenvalues_nonneg j)
  simpa only [smul_eq_mul] using h2

/-- Difference of the entropies of two states, one direction. -/
private lemma entropy_sub_le [Nonempty n] {ρ₁ ρ₂ : Matrix n n ℂ} (h₁ : IsState ρ₁)
    (h₂ : IsState ρ₂) :
    Complex.re (ρ₁ * matLog ρ₁).trace - Complex.re (ρ₂ * matLog ρ₂).trace ≤
      trNorm (ρ₁ - ρ₂) * Real.log (Fintype.card n) + 1 := by
  have hh₁ := h₁.1.isHermitian
  have hh₂ := h₂.1.isHermitian
  set D : ℝ := (Fintype.card n : ℝ) with hD
  have hD1 : 1 ≤ D := by rw [hD]; exact_mod_cast Fintype.card_pos (α := n)
  set r : n → ℝ := fun i => ∑ j, ‖overlap hh₁ hh₂ i j‖ ^ 2 * hh₂.eigenvalues j with hr
  have hr0 : ∀ i, 0 ≤ r i := fun i =>
    Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (h₂.1.eigenvalues_nonneg j)
  have hr1 : ∑ i, r i = 1 := by
    rw [← sum_eigenvalues_eq_one hh₂ h₂.2, hr, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, overlap_col_sum, one_mul]
  have hent := sum_entropy_le_diag hh₁ h₂.1
  have hdiag := sum_abs_diag_le hh₁ hh₂
  have hterm := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    neg_mul_log_sub_le (h₁.1.eigenvalues_nonneg i) (eigenvalue_le_one h₁ i) (hr0 i) hD1
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hr1,
    sum_eigenvalues_eq_one hh₁ h₁.2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hterm
  rw [← hD, mul_inv_cancel₀ (one_pos.trans_le hD1).ne'] at hterm
  have hsymm : trNorm (ρ₂ - ρ₁) = trNorm (ρ₁ - ρ₂) := by
    rw [← neg_sub, trNorm_neg_of_herm (hh₁.sub hh₂)]
  rw [hsymm] at hdiag
  have hlog := mul_le_mul_of_nonneg_right hdiag (Real.log_nonneg hD1)
  rw [re_trace_mul_matLog_self hh₁, re_trace_mul_matLog_self hh₂]
  simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib] at hent hterm
  change -_ ≤ -(∑ i, r i * Real.log (r i)) at hent
  linarith

/-- The relative entropy to the maximally mixed state. -/
private lemma relEnt_gibbsState_zero [Nonempty n] {ρ : Matrix n n ℂ} (hρ : IsState ρ) :
    relEnt ρ (gibbsState (0 : Matrix n n ℂ)) =
      Complex.re (ρ * matLog ρ).trace + Real.log (Fintype.card n) := by
  have h1 : gibbsState (0 : Matrix n n ℂ) =
      algebraMap ℝ (Matrix n n ℂ) (Fintype.card n : ℝ)⁻¹ := by
    unfold gibbsState matExp
    rw [neg_zero, NormedSpace.exp_zero, Matrix.trace_one, Algebra.algebraMap_eq_smul_one,
      ← Complex.coe_smul]
    push_cast
    rfl
  have h2 : matLog (gibbsState (0 : Matrix n n ℂ)) =
      ((-Real.log (Fintype.card n) : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    unfold matLog
    rw [h1, cfc_algebraMap, Real.log_inv, Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
  unfold relEnt
  rw [h2, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
    hρ.2, smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re, sub_neg_eq_add]

end Matrices

/-- A bound for the entropy difference of two states, with the additive constant `2 log 2`. -/
theorem fannes_audenaert_proved {d q : ℕ} : ∀ (Λ : Finset (Site d)) (ρ₁ ρ₂ : Op d q Λ),
    IsState ρ₁ → IsState ρ₂ →
      let δ := trNorm (ρ₁ - ρ₂) / 2
      |relEnt ρ₁ (gibbsState (0 : Op d q Λ)) - relEnt ρ₂ (gibbsState (0 : Op d q Λ))| ≤
        2 * δ * ((Λ.card : ℝ) * (q : ℝ) * Real.log 2) + 2 * Real.log 2 := by
  intro Λ ρ₁ ρ₂ h₁ h₂ δ
  have hcard : Real.log (Fintype.card (Config d q Λ)) = (Λ.card : ℝ) * (q : ℝ) * Real.log 2 := by
    have h : Fintype.card (Config d q Λ) = 2 ^ (q * Λ.card) := by
      simp [Config, pow_mul]
    rw [h]
    push_cast
    rw [Real.log_pow]
    push_cast
    ring
  have hlog : (1 : ℝ) ≤ 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hδ : 2 * δ = trNorm (ρ₁ - ρ₂) := by simp only [δ]; ring
  have h12 := entropy_sub_le h₁ h₂
  have h21 := entropy_sub_le h₂ h₁
  have hsymm : trNorm (ρ₂ - ρ₁) = trNorm (ρ₁ - ρ₂) := by
    rw [← neg_sub, trNorm_neg_of_herm (h₁.1.isHermitian.sub h₂.1.isHermitian)]
  rw [hsymm] at h21
  rw [hcard] at h12 h21
  rw [hδ, relEnt_gibbsState_zero h₁, relEnt_gibbsState_zero h₂, add_sub_add_right_eq_sub, abs_le]
  constructor <;> linarith

end QuantumThermalization
