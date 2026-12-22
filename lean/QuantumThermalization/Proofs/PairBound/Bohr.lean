-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Core.PairFilters
public import QuantumThermalization.Core.SitewiseCKGMatrix
public import QuantumThermalization.Proofs.PairBound.Kernel

import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import QuantumThermalization.Core.LocalLogMatrix
import QuantumThermalization.Proofs.EntropyPath.CopyFilters
import QuantumThermalization.Proofs.EntropyPath.LogDerivative
import QuantumThermalization.Proofs.SitewiseWiring

/-!
# The entropy derivative of a pair on components of fixed energy difference

A matrix `T` that connects only eigenvectors of `D` with energy difference `ζ` satisfies
`[D, T] = ζ T`. For two such matrices the entropy derivative of the pair is a double sum over the
eigenvalues of `Y` with the scalar kernel `entKernel`, equation (C.21) of Chen, Ding and Lu
(arXiv:2610.31571v2). The filtered matrices and the weighted commutators act on such components
as scalars.
-/

@[expose] public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Change of basis -/

/-- The change of basis into an eigenbasis as a linear map. -/
noncomputable def toEigLin {D : Matrix n n ℂ} (hD : D.IsHermitian) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun := toEig hD
  map_add' A B := by simp [toEig, Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by simp [toEig]

lemma toEigLin_apply {D : Matrix n n ℂ} (hD : D.IsHermitian) (A : Matrix n n ℂ) :
    toEigLin hD A = toEig hD A := rfl

private lemma toEig_add {D : Matrix n n ℂ} (hD : D.IsHermitian) (A B : Matrix n n ℂ) :
    toEig hD (A + B) = toEig hD A + toEig hD B := map_add (toEigLin hD) A B

private lemma toEig_sub {D : Matrix n n ℂ} (hD : D.IsHermitian) (A B : Matrix n n ℂ) :
    toEig hD (A - B) = toEig hD A - toEig hD B := map_sub (toEigLin hD) A B

private lemma toEig_smul {D : Matrix n n ℂ} (hD : D.IsHermitian) (c : ℂ) (A : Matrix n n ℂ) :
    toEig hD (c • A) = c • toEig hD A := map_smul (toEigLin hD) c A

private lemma toEig_ext {D A B : Matrix n n ℂ} (hD : D.IsHermitian)
    (h : ∀ i j, toEig hD A i j = toEig hD B i j) : A = B := by
  rw [← fromEig_toEig hD A, ← fromEig_toEig hD B]
  congr 1
  ext i j
  exact h i j

private lemma toEig_cfc_diag {Y : Matrix n n ℂ} (hY : Y.IsHermitian) (f : ℝ → ℝ) :
    toEig hY (cfc f Y) = Matrix.diagonal (fun i => (f (hY.eigenvalues i) : ℂ)) := by
  rw [cfc_eq_spectral_poly hY f]
  exact toEig_fromEig hY _

private lemma toEig_self_diag {Y : Matrix n n ℂ} (hY : Y.IsHermitian) :
    toEig hY Y = Matrix.diagonal (fun i => (hY.eigenvalues i : ℂ)) := by
  have h := toEig_cfc_diag hY (fun u : ℝ => u)
  rwa [cfc_id_eq_poly hY] at h

private lemma toEig_one_diag {Y : Matrix n n ℂ} (hY : Y.IsHermitian) :
    toEig hY (1 : Matrix n n ℂ) = Matrix.diagonal (fun _ => (1 : ℂ)) := by
  have h := toEig_cfc_diag hY (fun _ : ℝ => (1 : ℝ))
  rw [cfc_one_eq_poly hY] at h
  simpa using h

/-! ### Components of fixed energy difference -/

/-- `T` connects only eigenvectors of `D` whose energies differ by `ζ`. -/
def IsBohr {D : Matrix n n ℂ} (hD : D.IsHermitian) (ζ : ℝ) (T : Matrix n n ℂ) : Prop :=
  ∀ i j, toEig hD T i j ≠ 0 → hD.eigenvalues i - hD.eigenvalues j = ζ

/-- The component `|α⟩⟨α|T|β⟩⟨β|` of `T`. -/
noncomputable def bohrComp {D : Matrix n n ℂ} (hD : D.IsHermitian) (p : n × n)
    (T : Matrix n n ℂ) : Matrix n n ℂ :=
  fromEig hD (Matrix.single p.1 p.2 (toEig hD T p.1 p.2))

lemma isBohr_bohrComp {D : Matrix n n ℂ} (hD : D.IsHermitian) (p : n × n) (T : Matrix n n ℂ) :
    IsBohr hD (hD.eigenvalues p.1 - hD.eigenvalues p.2) (bohrComp hD p T) := by
  intro i j hij
  unfold bohrComp at hij
  rw [toEig_fromEig, Matrix.single_apply] at hij
  split_ifs at hij with h
  · rw [h.1, h.2]
  · exact absurd rfl hij

lemma sum_bohrComp {D : Matrix n n ℂ} (hD : D.IsHermitian) (T : Matrix n n ℂ) :
    ∑ p : n × n, bohrComp hD p T = T := by
  have h : toEigLin hD (∑ p : n × n, bohrComp hD p T) = toEigLin hD T := by
    rw [map_sum]
    simp only [toEigLin_apply]
    unfold bohrComp
    simp only [toEig_fromEig]
    rw [Fintype.sum_prod_type]
    exact (Matrix.matrix_eq_sum_single (toEig hD T)).symm
  exact toEig_ext hD fun i j => congrFun (congrFun h i) j

namespace IsBohr

variable {D : Matrix n n ℂ} {hD : D.IsHermitian} {ζ ζ' : ℝ} {T T' : Matrix n n ℂ}

lemma smul (h : IsBohr hD ζ T) (c : ℂ) : IsBohr hD ζ (c • T) := by
  intro i j hij
  refine h i j fun h0 => hij ?_
  rw [toEig_smul, Matrix.smul_apply, h0, smul_zero]

lemma sub (h : IsBohr hD ζ T) (h' : IsBohr hD ζ T') : IsBohr hD ζ (T - T') := by
  intro i j hij
  by_cases h0 : toEig hD T i j = 0
  · refine h' i j fun h1 => hij ?_
    rw [toEig_sub, Matrix.sub_apply, h0, h1, sub_zero]
  · exact h i j h0

lemma mul (h : IsBohr hD ζ T) (h' : IsBohr hD ζ' T') : IsBohr hD (ζ + ζ') (T * T') := by
  intro i j hij
  rw [toEig_mul, Matrix.mul_apply] at hij
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  have h1 := h i k (left_ne_zero_of_mul hk)
  have h2 := h' k j (right_ne_zero_of_mul hk)
  linarith

/-- `[D, T] = ζ T`. -/
lemma commOp_eq (h : IsBohr hD ζ T) : commOp D T = (ζ : ℂ) • T := by
  refine toEig_ext hD fun i j => ?_
  change toEig hD (D * T - T * D) i j = _
  rw [toEig_sub, toEig_mul, toEig_mul, toEig_self_diag, toEig_smul, Matrix.sub_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases h0 : toEig hD T i j = 0
  · rw [h0]; ring
  · rw [← h i j h0]
    push_cast
    ring

/-- `e^{wD} T e^{-wD} = e^{wζ} T`. -/
lemma alphaConj_eq (h : IsBohr hD ζ T) (w : ℂ) :
    alphaConj D w T = Complex.exp (w * ζ) • T := by
  refine toEig_ext hD fun i j => ?_
  unfold alphaConj
  rw [matExp_smul_eq_fromEig hD, matExp_smul_eq_fromEig hD, toEig_mul, toEig_mul, toEig_fromEig,
    toEig_fromEig, Matrix.mul_diagonal, Matrix.diagonal_mul, toEig_smul, Matrix.smul_apply,
    smul_eq_mul]
  by_cases h0 : toEig hD T i j = 0
  · rw [h0]; ring
  · rw [← h i j h0]
    have h1 : w * ((hD.eigenvalues i - hD.eigenvalues j : ℝ) : ℂ) =
        w * (hD.eigenvalues i : ℂ) + -w * (hD.eigenvalues j : ℂ) := by
      push_cast
      ring
    rw [h1, Complex.exp_add]
    ring

/-- The filter acts on a component as the scalar `(1 + a²) e^{ita}` with `a = -ζ/2`. -/
lemma entFilter_eq (h : IsBohr hD ζ T) (t : ℝ) :
    entFilter D t T = (((1 + (-(ζ / 2)) ^ 2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((t * -(ζ / 2) : ℝ) : ℂ))) • T := by
  have h1 : T + (1 / 4 : ℂ) • commOp D (commOp D T) = ((1 + (-(ζ / 2)) ^ 2 : ℝ) : ℂ) • T := by
    rw [h.commOp_eq, map_smul, h.commOp_eq, smul_smul, smul_smul]
    nth_rewrite 1 [← one_smul ℂ T]
    rw [← add_smul]
    congr 1
    push_cast
    ring
  unfold entFilter
  rw [h1, (h.smul _).alphaConj_eq, smul_smul]
  congr 1
  rw [mul_comm]
  congr 2
  push_cast
  ring

/-- The weighted commutator of a component. -/
lemma weightedCommOp_eq [Nonempty n] (h : IsBohr hD ζ T) (Y : Matrix n n ℂ) :
    weightedCommOp (gibbsState D) T Y =
      ((Real.exp (-(ζ / 2) / 2) : ℝ) : ℂ) • (T * Y) -
        ((Real.exp (-(-(ζ / 2) / 2)) : ℝ) : ℂ) • (Y * T) := by
  rw [weightedCommOp_gibbsState hD, h.alphaConj_eq, h.alphaConj_eq, Matrix.smul_mul,
    Matrix.mul_smul]
  congr 2
  · rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  · rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring

/-- The weighted commutator of a component in an eigenbasis of `Y`. -/
lemma toEig_weightedCommOp [Nonempty n] (h : IsBohr hD ζ T) {Y : Matrix n n ℂ}
    (hY : Y.IsHermitian) (i j : n) :
    toEig hY (weightedCommOp (gibbsState D) T Y) i j =
      ((Real.exp (-(ζ / 2) / 2) * hY.eigenvalues j -
        Real.exp (-(-(ζ / 2) / 2)) * hY.eigenvalues i : ℝ) : ℂ) * toEig hY T i j := by
  rw [h.weightedCommOp_eq, toEig_sub, toEig_smul, toEig_smul, toEig_mul, toEig_mul,
    toEig_self_diag, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, smul_eq_mul, smul_eq_mul]
  push_cast
  ring

end IsBohr

/-! ### The Gibbs state in the eigenbasis and the derivative of its logarithm -/

private lemma exists_gibbs_diag [Nonempty n] {D : Matrix n n ℂ} (hD : D.IsHermitian) :
    ∃ c : ℝ, 0 < c ∧
      toEig hD (gibbsPurif D) =
        Matrix.diagonal (fun i => ((c * Real.exp (-hD.eigenvalues i / 2) : ℝ) : ℂ)) ∧
      toEig hD (gibbsState D) =
        Matrix.diagonal (fun i => (((c * Real.exp (-hD.eigenvalues i / 2)) ^ 2 : ℝ) : ℂ)) := by
  obtain ⟨Z, hZ, _, hσ⟩ := gibbsState_eq_cfc hD
  have hZi : 0 ≤ Z⁻¹ := (inv_pos.mpr hZ).le
  refine ⟨Real.sqrt Z⁻¹, Real.sqrt_pos.mpr (inv_pos.mpr hZ), ?_, ?_⟩
  · unfold gibbsPurif
    rw [cfc_gibbsState_eq_fromEig hD Z hσ Real.sqrt Real.continuous_sqrt.continuousOn,
      toEig_fromEig]
    congr 1
    funext i
    rw [Real.sqrt_mul hZi, ← Real.exp_half]
  · rw [hσ, toEig_cfc_diag hD]
    congr 1
    funext i
    rw [mul_pow, Real.sq_sqrt hZi, ← Real.exp_nat_mul]
    congr 3
    push_cast
    ring

/-- `T Ω = e^{ζ/2} Ω T` for a component. -/
private lemma IsBohr.mul_gibbsPurif [Nonempty n] {D T : Matrix n n ℂ} {hD : D.IsHermitian} {ζ : ℝ}
    (h : IsBohr hD ζ T) :
    T * gibbsPurif D = ((Real.exp (ζ / 2) : ℝ) : ℂ) • (gibbsPurif D * T) := by
  obtain ⟨c, _, hΩ, _⟩ := exists_gibbs_diag hD
  refine toEig_ext hD fun i j => ?_
  rw [toEig_mul, toEig_smul, toEig_mul, hΩ, Matrix.mul_diagonal, Matrix.smul_apply,
    Matrix.diagonal_mul, smul_eq_mul]
  by_cases h0 : toEig hD T i j = 0
  · rw [h0]; ring
  · have h1 : Real.exp (-hD.eigenvalues j / 2) =
        Real.exp (ζ / 2) * Real.exp (-hD.eigenvalues i / 2) := by
      rw [← Real.exp_add, ← h i j h0]
      congr 1
      ring
    rw [h1]
    push_cast
    ring

/-- `logFrechetDeriv σ` in any eigenbasis of `σ`. -/
private lemma toEig_logFrechetDeriv {σ D : Matrix n n ℂ} (hσ : σ.IsHermitian) (hD : D.IsHermitian)
    {s : n → ℝ} (hs : toEig hD σ = Matrix.diagonal (fun i => (s i : ℂ))) (H : Matrix n n ℂ)
    (i j : n) :
    toEig hD (logFrechetDeriv σ H) i j = (logDivDiff (s i) (s j) : ℂ) * toEig hD H i j := by
  let U : Matrix n n ℂ := hσ.eigenvectorUnitary
  let W : Matrix n n ℂ := hD.eigenvectorUnitary
  have hU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hσ.eigenvectorUnitary.property
  have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hσ.eigenvectorUnitary.property
  have hW : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hD.eigenvectorUnitary.property
  let A : Matrix n n ℂ := Uᴴ * W
  have hAH : Aᴴ = Wᴴ * U := by
    change (Uᴴ * W)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  -- the overlap matrix connects only equal eigenvalues
  have hA : ∀ k l, A k l ≠ 0 → hσ.eigenvalues k = s l := by
    have h1 : Uᴴ * σ * U = Matrix.diagonal (fun k => (hσ.eigenvalues k : ℂ)) :=
      toEig_self_diag hσ
    have h2 : Wᴴ * σ * W = Matrix.diagonal (fun k => (s k : ℂ)) := hs
    have h3 : Matrix.diagonal (fun k => (hσ.eigenvalues k : ℂ)) * A =
        A * Matrix.diagonal (fun k => (s k : ℂ)) := by
      rw [← h1, ← h2]
      change Uᴴ * σ * U * (Uᴴ * W) = Uᴴ * W * (Wᴴ * σ * W)
      calc Uᴴ * σ * U * (Uᴴ * W) = Uᴴ * σ * (U * Uᴴ) * W := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (W * Wᴴ) * σ * W := by rw [hU, hW, Matrix.mul_one, Matrix.mul_one]
        _ = Uᴴ * W * (Wᴴ * σ * W) := by simp only [Matrix.mul_assoc]
    intro k l hkl
    have h4 := congrFun (congrFun h3 k) l
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (A k l)] at h4
    exact_mod_cast mul_right_cancel₀ hkl h4
  have hconj : ∀ M : Matrix n n ℂ, toEig hD M = Aᴴ * (Uᴴ * M * U) * A := by
    intro M
    rw [hAH]
    change Wᴴ * M * W = Wᴴ * U * (Uᴴ * M * U) * (Uᴴ * W)
    calc Wᴴ * M * W = Wᴴ * (U * Uᴴ) * M * (U * Uᴴ) * W := by
          rw [hU, Matrix.mul_one, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hL : Uᴴ * logFrechetDeriv σ H * U = Matrix.of fun k l =>
      (logDivDiff (hσ.eigenvalues k) (hσ.eigenvalues l) : ℂ) * (Uᴴ * H * U) k l := by
    unfold logFrechetDeriv
    simp only [hσ, ↓reduceDIte]
    exact toEig_fromEig hσ _
  rw [hconj, hconj, hL, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.of_apply, Matrix.conjTranspose_apply]
  by_cases h1 : A k i = 0
  · simp [h1]
  by_cases h2 : A l j = 0
  · simp [h2]
  rw [hA k i h1, hA l j h2]
  ring

private lemma logDivDiff_sq_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    logDivDiff (x ^ 2) (y ^ 2) * (x * y + x * x) = 2 * entPhi (Real.log x - Real.log y) := by
  unfold logDivDiff entPhi
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, sub_self, mul_one]
    field_simp
    ring
  · have h1 : x ^ 2 ≠ y ^ 2 := fun h => hxy ((sq_eq_sq₀ hx.le hy.le).mp h)
    have h2 : Real.log x - Real.log y ≠ 0 := fun h =>
      hxy (Real.log_injOn_pos (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr hy) (sub_eq_zero.mp h))
    have h3 : Real.exp (-(Real.log x - Real.log y)) = y / x := by
      rw [neg_sub, Real.exp_sub, Real.exp_log hx, Real.exp_log hy]
    rw [ite_eq_right h1, ite_eq_right h2, h3, Real.log_pow, Real.log_pow]
    have h4 : x ^ 2 - y ^ 2 ≠ 0 := sub_ne_zero.mpr h1
    have h5 : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have h6 : 1 - y / x ≠ 0 := by
      rw [one_sub_div hx.ne']
      exact div_ne_zero h5 hx.ne'
    rw [div_mul_eq_mul_div, mul_div_assoc', div_eq_div_iff h4 h6]
    field_simp
    push_cast
    ring

/-- The derivative of the logarithm at `σ = Ω²` in the direction `ΩXΩ + Ω²X`, where `X` is a
component with energy difference `θ`. -/
private lemma logFrechetDeriv_isBohr [Nonempty n] {D X : Matrix n n ℂ} {hD : D.IsHermitian}
    {θ : ℝ} (h : IsBohr hD θ X) :
    logFrechetDeriv (gibbsState D)
        (gibbsPurif D * X * gibbsPurif D + gibbsPurif D * (gibbsPurif D * X)) =
      ((2 * entPhi (-(θ / 2)) : ℝ) : ℂ) • X := by
  obtain ⟨c, hc, hΩ, hσ⟩ := exists_gibbs_diag hD
  have hσH : (gibbsState D).IsHermitian := (gibbsState_posDef_and_log hD).2.1.isHermitian
  refine toEig_ext hD fun i j => ?_
  rw [toEig_logFrechetDeriv hσH hD hσ, toEig_add, toEig_mul, toEig_mul, toEig_mul, toEig_mul, hΩ,
    toEig_smul, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_mul,
    Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  by_cases h0 : toEig hD X i j = 0
  · rw [h0]; ring
  · set x : ℝ := c * Real.exp (-hD.eigenvalues i / 2) with hx
    set y : ℝ := c * Real.exp (-hD.eigenvalues j / 2) with hy
    have hx0 : 0 < x := mul_pos hc (Real.exp_pos _)
    have hy0 : 0 < y := mul_pos hc (Real.exp_pos _)
    have h1 : Real.log x - Real.log y = -(θ / 2) := by
      rw [hx, hy, Real.log_mul hc.ne' (Real.exp_pos _).ne',
        Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp, ← h i j h0]
      ring
    rw [← h1, ← logDivDiff_sq_mul hx0 hy0]
    push_cast
    ring

/-! ### The entropy derivative as a complex bilinear form -/

/-- The entropy derivative of a pair before the real part is taken, bilinear in `(V, C)`. -/
noncomputable def pairForm (D V C Y : Matrix n n ℂ) : ℂ :=
  ((V * Y * C - C * Y * V) * cfc fEntDeriv Y).trace -
  (((V * Y * C - C * Y * V) * Y + Y * (V * Y * C - C * Y * V)) * matLog (gibbsState D)).trace -
  ((Y * Y) * logFrechetDeriv (gibbsState D)
    ((V * gibbsPurif D * C - C * gibbsPurif D * V) * gibbsPurif D +
      gibbsPurif D * (V * gibbsPurif D * C - C * gibbsPurif D * V))).trace

lemma matPairEntDeriv_eq_re {D V C Y : Matrix n n ℂ} (hV : V.IsHermitian) (hC : Cᴴ = -C)
    (hY : Y.IsHermitian) : matPairEntDeriv D V C Y = (pairForm D V C Y).re := by
  have h1 : (V * Y * C - C * Y * V)ᴴ = V * Y * C - C * Y * V := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hC, hV.eq, hY.eq]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    abel
  unfold matPairEntDeriv pairForm hsInner
  simp only [Complex.sub_re, h1]

private lemma pairForm_add_left [Nonempty n] {D : Matrix n n ℂ} (hD : D.IsHermitian)
    (V V' C Y : Matrix n n ℂ) :
    pairForm D (V + V') C Y = pairForm D V C Y + pairForm D V' C Y := by
  have hσ : (gibbsState D).IsHermitian := (gibbsState_posDef_and_log hD).2.1.isHermitian
  have h1 : ∀ P : Matrix n n ℂ, (V + V') * P * C - C * P * (V + V') =
      (V * P * C - C * P * V) + (V' * P * C - C * P * V') := fun P => by noncomm_ring
  have h2 : ∀ A B P : Matrix n n ℂ, (A + B) * P + P * (A + B) =
      (A * P + P * A) + (B * P + P * B) := fun A B P => by noncomm_ring
  unfold pairForm
  rw [h1, h1, h2, h2, logFrechetDeriv_add hσ, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
  ring

private lemma pairForm_add_right [Nonempty n] {D : Matrix n n ℂ} (hD : D.IsHermitian)
    (V C C' Y : Matrix n n ℂ) :
    pairForm D V (C + C') Y = pairForm D V C Y + pairForm D V C' Y := by
  have hσ : (gibbsState D).IsHermitian := (gibbsState_posDef_and_log hD).2.1.isHermitian
  have h1 : ∀ P : Matrix n n ℂ, V * P * (C + C') - (C + C') * P * V =
      (V * P * C - C * P * V) + (V * P * C' - C' * P * V) := fun P => by noncomm_ring
  have h2 : ∀ A B P : Matrix n n ℂ, (A + B) * P + P * (A + B) =
      (A * P + P * A) + (B * P + P * B) := fun A B P => by noncomm_ring
  unfold pairForm
  rw [h1, h1, h2, h2, logFrechetDeriv_add hσ, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
  ring

lemma pairForm_sum_left [Nonempty n] {D : Matrix n n ℂ} (hD : D.IsHermitian) {ι : Type*}
    (s : Finset ι) (V : ι → Matrix n n ℂ) (C Y : Matrix n n ℂ) :
    pairForm D (∑ p ∈ s, V p) C Y = ∑ p ∈ s, pairForm D (V p) C Y :=
  map_sum (AddMonoidHom.mk' (fun V => pairForm D V C Y)
    fun V V' => pairForm_add_left hD V V' C Y) V s

lemma pairForm_sum_right [Nonempty n] {D : Matrix n n ℂ} (hD : D.IsHermitian) {ι : Type*}
    (s : Finset ι) (V : Matrix n n ℂ) (C : ι → Matrix n n ℂ) (Y : Matrix n n ℂ) :
    pairForm D V (∑ p ∈ s, C p) Y = ∑ p ∈ s, pairForm D V (C p) Y :=
  map_sum (AddMonoidHom.mk' (fun C => pairForm D V C Y)
    fun C C' => pairForm_add_right hD V C C' Y) C s

/-! ### The kernel -/

/-- A trace `Tr(A P B Q)` with `P`, `Q` diagonal in the eigenbasis of `Y`. -/
private lemma trace_mul_diag {Y : Matrix n n ℂ} (hY : Y.IsHermitian) (A B : Matrix n n ℂ)
    {P Q : Matrix n n ℂ} {p q : n → ℂ} (hP : toEig hY P = Matrix.diagonal p)
    (hQ : toEig hY Q = Matrix.diagonal q) :
    (A * P * B * Q).trace = ∑ i, ∑ j, p j * q i * toEig hY A i j * toEig hY B j i := by
  rw [← trace_toEig hY, toEig_mul, toEig_mul, toEig_mul, hP, hQ, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal]
  ring

/-- The first term: `Tr(δY f'(Y))`. -/
private lemma first_term {Y : Matrix n n ℂ} (hY : Y.IsHermitian) (V C : Matrix n n ℂ) :
    ((V * Y * C - C * Y * V) * cfc fEntDeriv Y).trace =
      ∑ i, ∑ j, ((hY.eigenvalues j * fEntDeriv (hY.eigenvalues i) -
        hY.eigenvalues i * fEntDeriv (hY.eigenvalues j) : ℝ) : ℂ) *
        toEig hY V i j * toEig hY C j i := by
  have h1 : (C * Y * V * cfc fEntDeriv Y).trace = (V * cfc fEntDeriv Y * C * Y).trace := by
    rw [Matrix.mul_assoc (C * Y), Matrix.trace_mul_comm, Matrix.mul_assoc (V * cfc fEntDeriv Y)]
  rw [Matrix.sub_mul, Matrix.trace_sub, h1,
    trace_mul_diag hY V C (toEig_self_diag hY) (toEig_cfc_diag hY fEntDeriv),
    trace_mul_diag hY V C (toEig_cfc_diag hY fEntDeriv) (toEig_self_diag hY),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

/-- The second term, reduced to the two commutators with `D`. -/
private lemma second_term_trace {D V C : Matrix n n ℂ} {ζ ζ' : ℂ} (Y : Matrix n n ℂ) (l : ℂ)
    (hV : D * V - V * D = ζ • V) (hC : D * C - C * D = ζ' • C) :
    (((V * Y * C - C * Y * V) * Y + Y * (V * Y * C - C * Y * V)) *
      (-D - l • (1 : Matrix n n ℂ))).trace = -((ζ - ζ') * (V * Y * C * Y).trace) := by
  have hV' : D * V = V * D + ζ • V := by rw [← hV]; abel
  have hC' : D * C = C * D + ζ' • C := by rw [← hC]; abel
  have e1 : (V * Y * C * Y * D).trace =
      (V * D * Y * C * Y).trace + ζ * (V * Y * C * Y).trace := by
    rw [Matrix.trace_mul_comm]
    have : D * (V * Y * C * Y) = (D * V) * Y * C * Y := by simp only [Matrix.mul_assoc]
    rw [this, hV']
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  have e2 : (C * Y * V * Y * D).trace =
      (C * D * Y * V * Y).trace + ζ' * (C * Y * V * Y).trace := by
    rw [Matrix.trace_mul_comm]
    have : D * (C * Y * V * Y) = (D * C) * Y * V * Y := by simp only [Matrix.mul_assoc]
    rw [this, hC']
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  have cyc : ∀ A B : Matrix n n ℂ, (A * Y * B * Y).trace = (B * Y * A * Y).trace := by
    intro A B
    rw [Matrix.mul_assoc (A * Y), Matrix.trace_mul_comm, Matrix.mul_assoc (B * Y)]
  have cyc' : ∀ A B : Matrix n n ℂ, (Y * (A * Y * B)).trace = (A * Y * B * Y).trace :=
    fun A B => Matrix.trace_mul_comm _ _
  have e3 : (Y * (V * Y * C) * D).trace = (C * D * Y * V * Y).trace := by
    have : Y * (V * Y * C) * D = Y * (V * Y * (C * D)) := by simp only [Matrix.mul_assoc]
    rw [this, cyc', cyc]
  have e4 : (Y * (C * Y * V) * D).trace = (V * D * Y * C * Y).trace := by
    have : Y * (C * Y * V) * D = Y * (C * Y * (V * D)) := by simp only [Matrix.mul_assoc]
    rw [this, cyc', cyc]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_neg, Matrix.mul_smul,
    Matrix.mul_one, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_neg, Matrix.trace_smul,
    smul_eq_mul]
  rw [e1, e2, e3, e4, cyc', cyc', cyc C V]
  ring

private lemma kernel_first (x y : ℝ) :
    y * fEntDeriv x - x * fEntDeriv y = 4 * x * y * Real.log |x / y| := by
  unfold fEntDeriv
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [Real.log_abs, Real.log_div hx hy, Real.log_pow, Real.log_pow]
  push_cast
  ring

/-- The entropy derivative of two components is the sum over the eigenvalues of `Y` with the
kernel `entKernel` at `a = -ζ/2`, `c = -ζ'/2`. -/
theorem pairForm_isBohr [Nonempty n] {D V C Y : Matrix n n ℂ} {hD : D.IsHermitian}
    (hY : Y.IsHermitian) {ζ ζ' : ℝ} (hV : IsBohr hD ζ V) (hC : IsBohr hD ζ' C) :
    pairForm D V C Y = ∑ i, ∑ j,
      (entKernel (-(ζ / 2)) (-(ζ' / 2)) (hY.eigenvalues i) (hY.eigenvalues j) : ℂ) *
        toEig hY V i j * toEig hY C j i := by
  -- the second term
  have h2 := second_term_trace Y
    ((Real.log (Complex.re (matExp (-D)).trace) : ℝ) : ℂ) hV.commOp_eq hC.commOp_eq
  rw [← (gibbsState_posDef_and_log hD).2.2.2,
    trace_mul_diag hY V C (toEig_self_diag hY) (toEig_self_diag hY)] at h2
  -- the third term
  set X : Matrix n n ℂ := ((Real.exp (ζ / 2) : ℝ) : ℂ) • (V * C) -
    ((Real.exp (ζ' / 2) : ℝ) : ℂ) • (C * V) with hX
  have hXB : IsBohr hD (ζ + ζ') X := by
    have h := (hC.mul hV).smul ((Real.exp (ζ' / 2) : ℝ) : ℂ)
    rw [add_comm] at h
    exact ((hV.mul hC).smul _).sub h
  have hΩ : V * gibbsPurif D * C - C * gibbsPurif D * V = gibbsPurif D * X := by
    rw [hV.mul_gibbsPurif, hC.mul_gibbsPurif, hX, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  have hYY : toEig hY (Y * Y) =
      Matrix.diagonal (fun i => (hY.eigenvalues i : ℂ) * (hY.eigenvalues i : ℂ)) := by
    rw [toEig_mul, toEig_self_diag, Matrix.diagonal_mul_diagonal]
  have t1 : (Y * Y * (V * C)).trace = (V * 1 * C * (Y * Y)).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_one]
  have t2 : (Y * Y * (C * V)).trace = (V * (Y * Y) * C * 1).trace := by
    rw [Matrix.mul_one, ← Matrix.mul_assoc (Y * Y), Matrix.trace_mul_comm,
      Matrix.mul_assoc V (Y * Y)]
  unfold pairForm
  rw [first_term hY, h2, hΩ, logFrechetDeriv_isBohr hXB, Matrix.mul_smul, Matrix.trace_smul, hX,
    Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul, t1, t2, trace_mul_diag hY V C (toEig_one_diag hY) hYY,
    trace_mul_diag hY V C hYY (toEig_one_diag hY)]
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [kernel_first]
  unfold entKernel
  have a1 : -(ζ / 2) + -(ζ' / 2) = -((ζ + ζ') / 2) := by ring
  rw [a1, neg_neg, neg_neg]
  push_cast
  ring

end QuantumThermalization
