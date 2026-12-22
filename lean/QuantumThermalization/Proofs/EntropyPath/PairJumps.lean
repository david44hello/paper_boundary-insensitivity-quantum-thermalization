-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Core.PairFilters

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import QuantumThermalization.Core.GaussianCKGAlgebra
import QuantumThermalization.Core.SitewiseCKGMatrix
import QuantumThermalization.Proofs.CKGIntegralRep
import QuantumThermalization.Proofs.MatrixTraceProps
import QuantumThermalization.Proofs.SitewiseWiring
import QuantumThermalization.Proofs.Theorem72

/-! # The matrices (C.4) of Chen, Ding and Lu: spectral form, symmetry and decay -/

@[expose] public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The energy multiplier of `ckgPairJump`, up to the factor `I` for `r = 1`. -/
noncomputable def ckgPairScalar (r : Fin 2) (a z : ℝ) : ℝ :=
  ckgFilterConst * Real.sqrt (ckgGamma z / 2) * Real.exp (-(z ^ 2 + a ^ 2) / 4) *
    (if r = 0 then Real.cosh (a * (2 * z + 1) / 4) else Real.sinh (a * (2 * z + 1) / 4))

/-! ### Linearity and injectivity of the change of basis -/

private lemma toEig_add' {D : Matrix n n ℂ} (hD : D.IsHermitian) (A B : Matrix n n ℂ) :
    toEig hD (A + B) = toEig hD A + toEig hD B := by
  simp [toEig, Matrix.mul_add, Matrix.add_mul]

private lemma toEig_sub' {D : Matrix n n ℂ} (hD : D.IsHermitian) (A B : Matrix n n ℂ) :
    toEig hD (A - B) = toEig hD A - toEig hD B := by
  simp [toEig, Matrix.mul_sub, Matrix.sub_mul]

private lemma toEig_smul' {D : Matrix n n ℂ} (hD : D.IsHermitian) (c : ℂ) (A : Matrix n n ℂ) :
    toEig hD (c • A) = c • toEig hD A := by
  simp [toEig]

private lemma eq_of_toEig_eq {D A B : Matrix n n ℂ} (hD : D.IsHermitian)
    (h : toEig hD A = toEig hD B) : A = B := by
  rw [← fromEig_toEig hD A, h, fromEig_toEig hD B]

private lemma toEig_adFunc_apply {D : Matrix n n ℂ} (hD : D.IsHermitian) (g : ℝ → ℝ)
    (A : Matrix n n ℂ) (i j : n) :
    toEig hD (adFunc D g A) i j =
      (g (hD.eigenvalues i - hD.eigenvalues j) : ℂ) * toEig hD A i j := by
  unfold adFunc
  simp only [hD, ↓reduceDIte]
  exact congrFun (congrFun (toEig_fromEig hD _) i) j

private lemma star_toEig_apply {D u : Matrix n n ℂ} (hD : D.IsHermitian) (hu : u.IsHermitian)
    (i j : n) : star (toEig hD u j i) = toEig hD u i j :=
  congrFun (congrFun (toEig_hermitian hD hu).eq i) j

/-! ### The weighted jump in an eigenbasis -/

/-- Real powers of the Gibbs state in an eigenbasis of the Hamiltonian. -/
private lemma exists_cfc_rpow_gibbsState [Nonempty n] {D : Matrix n n ℂ} (hD : D.IsHermitian) :
    ∃ Z : ℝ, 0 < Z ∧ ∀ p : ℝ, cfc (fun t : ℝ => t ^ p) (gibbsState D) =
      fromEig hD (Matrix.diagonal fun i =>
        ((Z⁻¹ ^ p * Real.exp (-(hD.eigenvalues i * p)) : ℝ) : ℂ)) := by
  obtain ⟨Z, hZ, _, hσ⟩ := gibbsState_eq_cfc hD
  refine ⟨Z, hZ, fun p => ?_⟩
  have hpos : ∀ i : n, 0 < Z⁻¹ * Real.exp (-hD.eigenvalues i) := fun i =>
    mul_pos (inv_pos.mpr hZ) (Real.exp_pos _)
  have hcont : ContinuousOn (fun t : ℝ => t ^ p)
      (Set.range fun i : n => Z⁻¹ * Real.exp (-hD.eigenvalues i)) := by
    rintro x ⟨i, rfl⟩
    exact (Real.continuousAt_rpow_const _ _ (Or.inl (hpos i).ne')).continuousWithinAt
  rw [cfc_gibbsState_eq_fromEig hD Z hσ _ hcont]
  congr 2
  funext i
  rw [Real.mul_rpow (inv_nonneg.mpr hZ.le) (Real.exp_pos _).le, ← Real.exp_mul, neg_mul]

private lemma weighted_filter_exp (c a z : ℝ) :
    Real.exp (-a / 4) * ckgFilter c (-a) z =
      c * Real.exp (-(z ^ 2 + a ^ 2) / 4) * Real.exp (-(a * (2 * z + 1) / 4)) := by
  unfold ckgFilter
  rw [mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

private lemma toEig_ckgWeightedJump [Nonempty n] {D u : Matrix n n ℂ} (hD : D.IsHermitian)
    (hu : u.IsHermitian) (z : ℝ) (i j : n) :
    toEig hD (ckgWeightedJump D u z) i j =
      ((ckgFilterConst *
        Real.exp (-(z ^ 2 + (hD.eigenvalues i - hD.eigenvalues j) ^ 2) / 4) *
        Real.exp (-((hD.eigenvalues i - hD.eigenvalues j) * (2 * z + 1) / 4)) : ℝ) : ℂ) *
        toEig hD u i j := by
  obtain ⟨Z, hZ, hpow⟩ := exists_cfc_rpow_gibbsState hD
  unfold ckgWeightedJump
  dsimp only
  rw [hpow, hpow, toEig_mul, toEig_mul, toEig_fromEig, toEig_fromEig, toEig_conjTranspose,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply, toEig_adFunc_apply,
    star_mul', star_toEig_apply hD hu, Complex.star_def, Complex.conj_ofReal,
    ← weighted_filter_exp]
  have hneg : hD.eigenvalues j - hD.eigenvalues i = -(hD.eigenvalues i - hD.eigenvalues j) := by
    ring
  rw [hneg]
  set a : ℝ := hD.eigenvalues i - hD.eigenvalues j with ha
  have hscalar : Z⁻¹ ^ (1 / 4 : ℝ) * Real.exp (-(hD.eigenvalues i * (1 / 4))) *
      (Z⁻¹ ^ (-1 / 4 : ℝ) * Real.exp (-(hD.eigenvalues j * (-1 / 4)))) = Real.exp (-a / 4) := by
    have h1 : Z⁻¹ ^ (1 / 4 : ℝ) * Z⁻¹ ^ (-1 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add (inv_pos.mpr hZ)]
      norm_num
    have h2 : Real.exp (-(hD.eigenvalues i * (1 / 4))) *
        Real.exp (-(hD.eigenvalues j * (-1 / 4))) = Real.exp (-a / 4) := by
      rw [← Real.exp_add]
      congr 1
      rw [ha]
      ring
    calc _ = (Z⁻¹ ^ (1 / 4 : ℝ) * Z⁻¹ ^ (-1 / 4 : ℝ)) *
          (Real.exp (-(hD.eigenvalues i * (1 / 4))) *
            Real.exp (-(hD.eigenvalues j * (-1 / 4)))) := by ring
      _ = _ := by rw [h1, h2, one_mul]
  rw [← hscalar]
  push_cast
  ring

private lemma star_toEig_ckgWeightedJump [Nonempty n] {D u : Matrix n n ℂ} (hD : D.IsHermitian)
    (hu : u.IsHermitian) (z : ℝ) (i j : n) :
    star (toEig hD (ckgWeightedJump D u z) j i) =
      ((ckgFilterConst *
        Real.exp (-(z ^ 2 + (hD.eigenvalues i - hD.eigenvalues j) ^ 2) / 4) *
        Real.exp ((hD.eigenvalues i - hD.eigenvalues j) * (2 * z + 1) / 4) : ℝ) : ℂ) *
        toEig hD u i j := by
  rw [toEig_ckgWeightedJump hD hu, star_mul', star_toEig_apply hD hu, Complex.star_def,
    Complex.conj_ofReal]
  have h1 : (hD.eigenvalues j - hD.eigenvalues i) ^ 2 =
      (hD.eigenvalues i - hD.eigenvalues j) ^ 2 := by ring
  have h2 : -((hD.eigenvalues j - hD.eigenvalues i) * (2 * z + 1) / 4) =
      (hD.eigenvalues i - hD.eigenvalues j) * (2 * z + 1) / 4 := by ring
  rw [h1, h2]

theorem ckgPairJump_eq_adFunc {D u : Matrix n n ℂ} (hD : D.IsHermitian) (hu : u.IsHermitian)
    (r : Fin 2) (z : ℝ) :
    ckgPairJump D u r z =
      (if r = 0 then (1 : ℂ) else Complex.I) • adFunc D (fun a => ckgPairScalar r a z) u := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Subsingleton.elim _ _
  apply eq_of_toEig_eq hD
  ext i j
  have hW := toEig_ckgWeightedJump hD hu z i j
  have hWs := star_toEig_ckgWeightedJump hD hu z i j
  unfold ckgPairJump
  dsimp only
  rw [toEig_smul', toEig_smul', Matrix.smul_apply, Matrix.smul_apply, toEig_adFunc_apply,
    smul_eq_mul, smul_eq_mul]
  unfold ckgPairScalar
  fin_cases r
  · simp only [Fin.zero_eta, ↓reduceIte]
    rw [toEig_smul', toEig_add', toEig_conjTranspose, Matrix.smul_apply, Matrix.add_apply,
      Matrix.conjTranspose_apply, hW, hWs, smul_eq_mul, Real.cosh_eq]
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte]
    rw [toEig_smul', toEig_sub', toEig_conjTranspose, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.conjTranspose_apply, hW, hWs, smul_eq_mul, Real.sinh_eq]
    have hI : (1 / (2 * Complex.I) : ℂ) = -Complex.I / 2 := by
      rw [div_eq_div_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero) two_ne_zero]
      linear_combination (2 : ℂ) * Complex.I_mul_I
    rw [hI]
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring

/-! ### Symmetry, continuity and Gaussian decay -/

lemma ckgPairScalar_zero_neg (a z : ℝ) : ckgPairScalar 0 (-a) z = ckgPairScalar 0 a z := by
  unfold ckgPairScalar
  simp only [↓reduceIte, neg_sq, neg_mul, neg_div, Real.cosh_neg]

lemma ckgPairScalar_one_neg (a z : ℝ) : ckgPairScalar 1 (-a) z = -ckgPairScalar 1 a z := by
  unfold ckgPairScalar
  simp only [one_ne_zero, ↓reduceIte, neg_sq, neg_mul, neg_div, Real.sinh_neg, mul_neg]

lemma continuous_ckgPairScalar (r : Fin 2) (a : ℝ) : Continuous (ckgPairScalar r a) := by
  unfold ckgPairScalar ckgGamma
  split_ifs <;> fun_prop

private lemma abs_cosh_or_sinh_le (r : Fin 2) (x : ℝ) :
    |if r = 0 then Real.cosh x else Real.sinh x| ≤ Real.exp |x| := by
  have h1 : Real.exp x ≤ Real.exp |x| := Real.exp_le_exp.mpr (le_abs_self x)
  have h2 : Real.exp (-x) ≤ Real.exp |x| := Real.exp_le_exp.mpr (neg_le_abs x)
  have h3 := Real.exp_pos x
  have h4 := Real.exp_pos (-x)
  split_ifs
  · rw [Real.cosh_eq, abs_le]
    constructor <;> linarith
  · rw [Real.sinh_eq, abs_le]
    constructor <;> linarith

private lemma sqrt_ckgGamma_half_le_one (z : ℝ) : Real.sqrt (ckgGamma z / 2) ≤ 1 := by
  refine Real.sqrt_le_one.mpr ?_
  have h : ckgGamma z ≤ 1 := by
    unfold ckgGamma
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (z + 1)])
  linarith

private lemma pair_exponent_le (a z : ℝ) :
    -(z ^ 2 + a ^ 2) / 4 + |a * (2 * z + 1) / 4| ≤ (a ^ 2 / 4 + |a| / 4) + -(z ^ 2) / 8 := by
  have h1 : |a * (2 * z + 1) / 4| ≤ |a| * |z| / 2 + |a| / 4 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h2 : |2 * z + 1| ≤ 2 * |z| + 1 := by
      calc |2 * z + 1| ≤ |2 * z| + |(1 : ℝ)| := abs_add_le _ _
        _ = 2 * |z| + 1 := by rw [abs_mul, abs_two, abs_one]
    have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg a)
    linarith
  have h4 : |a| * |z| / 2 ≤ z ^ 2 / 8 + a ^ 2 / 2 := by
    have h5 := sq_nonneg (|z| - 2 * |a|)
    have h6 := sq_abs z
    have h7 := sq_abs a
    nlinarith
  linarith

lemma abs_ckgPairScalar_le (r : Fin 2) (a z : ℝ) :
    |ckgPairScalar r a z| ≤
      ckgFilterConst * Real.exp (a ^ 2 / 4 + |a| / 4) * Real.exp (-(z ^ 2) / 8) := by
  unfold ckgPairScalar
  have hc := ckgFilterConst_pos.le
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_pos (Real.exp_pos _)]
  calc ckgFilterConst * Real.sqrt (ckgGamma z / 2) * Real.exp (-(z ^ 2 + a ^ 2) / 4) *
        |if r = 0 then Real.cosh (a * (2 * z + 1) / 4) else Real.sinh (a * (2 * z + 1) / 4)|
      ≤ ckgFilterConst * 1 * Real.exp (-(z ^ 2 + a ^ 2) / 4) *
        Real.exp |a * (2 * z + 1) / 4| := by
        gcongr
        · exact sqrt_ckgGamma_half_le_one z
        · exact abs_cosh_or_sinh_le r _
    _ = ckgFilterConst * Real.exp (-(z ^ 2 + a ^ 2) / 4 + |a * (2 * z + 1) / 4|) := by
        rw [Real.exp_add]; ring
    _ ≤ ckgFilterConst * Real.exp ((a ^ 2 / 4 + |a| / 4) + -(z ^ 2) / 8) := by
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (pair_exponent_le a z)) hc
    _ = _ := by rw [Real.exp_add]; ring

/-- A spectral multiplier as a finite sum of fixed matrices. -/
private lemma adFunc_eq_sum {D : Matrix n n ℂ} (hD : D.IsHermitian) (g : ℝ → ℝ)
    (A : Matrix n n ℂ) :
    adFunc D g A = ∑ i : n, ∑ j : n, (g (hD.eigenvalues i - hD.eigenvalues j) : ℂ) •
      fromEig hD (Matrix.single i j (toEig hD A i j)) := by
  have h1 : adFunc D g A = fromEig hD (∑ i : n, ∑ j : n,
      (g (hD.eigenvalues i - hD.eigenvalues j) : ℂ) • Matrix.single i j (toEig hD A i j)) := by
    rw [← fromEig_toEig hD (adFunc D g A)]
    congr 1
    rw [Matrix.matrix_eq_sum_single (toEig hD (adFunc D g A))]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [toEig_adFunc_apply, Matrix.smul_single, smul_eq_mul]
  rw [h1]
  unfold fromEig
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

private lemma continuous_adFunc_ckgPairScalar {D : Matrix n n ℂ} (hD : D.IsHermitian)
    (r : Fin 2) (A : Matrix n n ℂ) :
    Continuous (fun z : ℝ => adFunc D (fun a => ckgPairScalar r a z) A) := by
  simp only [adFunc_eq_sum hD]
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (Complex.continuous_ofReal.comp (continuous_ckgPairScalar r _)).smul continuous_const

private lemma opNorm_adFunc_ckgPairScalar_le {D : Matrix n n ℂ} (hD : D.IsHermitian)
    (r : Fin 2) (A : Matrix n n ℂ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℝ,
      opNorm (adFunc D (fun a => ckgPairScalar r a z) A) ≤ M * Real.exp (-(z ^ 2) / 8) := by
  let b : n → n → ℝ := fun i j => ckgFilterConst *
    Real.exp ((hD.eigenvalues i - hD.eigenvalues j) ^ 2 / 4 +
      |hD.eigenvalues i - hD.eigenvalues j| / 4) *
    opNorm (fromEig hD (Matrix.single i j (toEig hD A i j)))
  have hb : ∀ i j, 0 ≤ b i j := fun i j =>
    mul_nonneg (mul_nonneg ckgFilterConst_pos.le (Real.exp_pos _).le) (opNorm_nonneg _)
  refine ⟨∑ i : n, ∑ j : n, b i j,
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hb i j, fun z => ?_⟩
  rw [adFunc_eq_sum hD, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  calc _ ≤ (ckgFilterConst * Real.exp ((hD.eigenvalues i - hD.eigenvalues j) ^ 2 / 4 +
          |hD.eigenvalues i - hD.eigenvalues j| / 4) * Real.exp (-(z ^ 2) / 8)) *
        opNorm (fromEig hD (Matrix.single i j (toEig hD A i j))) :=
        mul_le_mul_of_nonneg_right (abs_ckgPairScalar_le r _ z) (opNorm_nonneg _)
    _ = b i j * Real.exp (-(z ^ 2) / 8) := by dsimp only [b]; ring

private lemma opNorm_phase_smul (r : Fin 2) (A : Matrix n n ℂ) :
    opNorm ((if r = 0 then (1 : ℂ) else Complex.I) • A) = opNorm A := by
  rw [opNorm_smul]
  split_ifs <;> simp

theorem ckgPairJump_props {D u : Matrix n n ℂ} (hD : D.IsHermitian) (hu : u.IsHermitian)
    (r : Fin 2) :
    (∀ z, (ckgPairJump D u r z).IsHermitian) ∧ Continuous (ckgPairJump D u r) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ z, opNorm (ckgPairJump D u r z) ≤ M * Real.exp (-(z ^ 2) / 8)) ∧
    MeasureTheory.Integrable (fun z : ℝ => (opNorm (ckgPairJump D u r z)) ^ 2) := by
  have hcont : Continuous (ckgPairJump D u r) := by
    have h : ckgPairJump D u r = fun z => (if r = 0 then (1 : ℂ) else Complex.I) •
        adFunc D (fun a => ckgPairScalar r a z) u := funext (ckgPairJump_eq_adFunc hD hu r)
    rw [h]
    exact (continuous_const (y := if r = 0 then (1 : ℂ) else Complex.I)).smul
      (continuous_adFunc_ckgPairScalar hD r u)
  obtain ⟨M, hM, hbound⟩ := opNorm_adFunc_ckgPairScalar_le hD r u
  have hbound' : ∀ z, opNorm (ckgPairJump D u r z) ≤ M * Real.exp (-(z ^ 2) / 8) := fun z => by
    rw [ckgPairJump_eq_adFunc hD hu, opNorm_phase_smul]
    exact hbound z
  refine ⟨fun z => ?_, hcont, ⟨M, hM, hbound'⟩, ?_⟩
  · rw [ckgPairJump_eq_adFunc hD hu]
    fin_cases r
    · simp only [Fin.zero_eta, ↓reduceIte, one_smul]
      exact adFunc_isHermitian_of_even (f := fun a => ckgPairScalar 0 a z) hD hu
        fun a => ckgPairScalar_zero_neg a z
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte]
      have h := adFunc_skewHermitian_of_odd (f := fun a => ckgPairScalar 1 a z) hD hu
        fun a => ckgPairScalar_one_neg a z
      change (Complex.I • adFunc D (fun a => ckgPairScalar 1 a z) u)ᴴ = _
      rw [Matrix.conjTranspose_smul, h, Complex.star_def, Complex.conj_I, neg_smul, smul_neg,
        neg_neg]
  · have hdom : MeasureTheory.Integrable (fun z : ℝ => M ^ 2 * Real.exp (-(1 / 4) * z ^ 2)) :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
    have hn : Continuous (fun z : ℝ => (opNorm (ckgPairJump D u r z)) ^ 2) := by
      unfold opNorm
      exact hcont.norm.pow 2
    refine hdom.mono' hn.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc (opNorm (ckgPairJump D u r z)) ^ 2 ≤ (M * Real.exp (-(z ^ 2) / 8)) ^ 2 :=
          pow_le_pow_left₀ (opNorm_nonneg _) (hbound' z) 2
      _ = M ^ 2 * Real.exp (-(1 / 4) * z ^ 2) := by
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2
          push_cast
          ring

end QuantumThermalization
