-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Defs.GaussianCKG
public import QuantumThermalization.Core.FactPackages
import QuantumThermalization.Proofs.SpinAlgebraProps
import QuantumThermalization.Proofs.GibbsBounds
import QuantumThermalization.Proofs.MatrixTraceProps
import QuantumThermalization.Proofs.PauliTwirl
import QuantumThermalization.Proofs.SitewiseWiring
import QuantumThermalization.Proofs.ExteriorCut
import QuantumThermalization.Proofs.SuperOpNorms

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real-Time Integral Representations of Gaussian CKG Operators

Proves the exact matrix-valued Bochner integral representations used by Lemma 1.2:
1. `gaussian_fourier_ckgFilter`: scalar Gaussian Fourier transform of `exp(-(z-k)²/4)`;
2. `alphaConj_adFunc_ckgFilter_eq_integral`:
   `α_{iv}(J_u(z)) = (c_ckg / √π) ∫ exp(-t² - i z t) α_{i(t+v)}(u) dt`;
3. `alphaConj_half_adFunc_ckgFilter_eq`:
   `α_{iv + 1/2}(J_u(z)) = exp(z/2 + 1/4) α_{iv}(J_u(z + 1))`;
4. `ckgJumpHeisMap_eq_integral`:
   `Φ_u*(O) = ∫ γ(z) J_u(z)* O J_u(z) dz`;
5. `adFunc_tanh_eq_integral` (from `FA.tanh_fourier_integral`):
   `(i / 2) tanh(ad_D / 4)(A) = ∫_{t > 0} (sinh(2πt))⁻¹ (α_{it}(A) - α_{-it}(A)) dt`,
   which for `A = R_u` gives the coherent term `H_{c,u}`;
6. `embedOp` compatibility (`adFunc_ckgFilter_embedOp`, `ckgR_op_embedOp`, `ckgHc_op_embedOp`,
   `superOpSupportedIn_ckgLHeisSite`) and the uniform shifted-Gaussian Lipschitz bound.
-/

@[expose] public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

section ScalarGaussianFourier

/-- Scalar Gaussian Fourier identity:
`∫ t : ℝ, cexp (-t² - i z t + i k t) = √π * exp(-(z - k)² / 4)`. -/
lemma gaussian_fourier_ckgFilter (k z : ℝ) :
    ∫ t : ℝ, Complex.exp (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ) +
      Complex.I * (k : ℂ) * (t : ℂ)) =
      (Real.sqrt Real.pi : ℂ) * (Real.exp (-(z - k) ^ 2 / 4) : ℂ) := by
  have hb : (0 : ℝ) < (1 : ℂ).re := by simp
  have hbase := GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I (b := (1 : ℂ)) hb (-(k - z) / 2)
  have hrhs : ((Real.pi : ℂ) / (1 : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    rw [div_one, Real.sqrt_eq_rpow]
    have hpi : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h12, ← Complex.ofReal_cpow hpi]
  rw [hrhs] at hbase
  have hpoint : ∀ t : ℝ,
      Complex.exp (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ) +
        Complex.I * (k : ℂ) * (t : ℂ)) =
      (Real.exp (-(z - k) ^ 2 / 4) : ℂ) *
        Complex.exp (-(1 : ℂ) * ((t : ℂ) + ((-(k - z) / 2 : ℝ) : ℂ) * Complex.I) ^ 2) := by
    intro t
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination ((z - k : ℂ) ^ 2 / 4) * hI2
  have hrew : (fun t : ℝ => Complex.exp (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ) +
      Complex.I * (k : ℂ) * (t : ℂ))) =
      fun t : ℝ => (Real.exp (-(z - k) ^ 2 / 4) : ℂ) *
        Complex.exp (-(1 : ℂ) * ((t : ℂ) + ((-(k - z) / 2 : ℝ) : ℂ) * Complex.I) ^ 2) :=
    funext hpoint
  rw [hrew, MeasureTheory.integral_const_mul, hbase, mul_comm]

lemma ckgFilterConst_pos : 0 < ckgFilterConst := by
  unfold ckgFilterConst
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Uniform shifted-Gaussian Lipschitz bound for `|t| ≤ 1`:
`‖exp(-(u-t)² - i z (u-t)) - exp(-(u+t)² - i z (u+t))‖ ≤ 2 e² (2 + 2|u| + |z|) exp(-u²/2) |t|`. -/
lemma complex_gaussian_shift_lip (u z t : ℝ) (ht : |t| ≤ 1) :
    ‖Complex.exp (-(((u - t : ℝ) : ℂ) ^ 2) - Complex.I * (z : ℂ) * ((u - t : ℝ) : ℂ)) -
      Complex.exp (-(((u + t : ℝ) : ℂ) ^ 2) - Complex.I * (z : ℂ) * ((u + t : ℝ) : ℂ))‖ ≤
      2 * Real.exp 1 * (2 + 2 * |u| + |z|) * Real.exp (-(u ^ 2) / 2) * |t| := by
  let g : ℝ → ℂ := fun s =>
    Complex.exp (-(((u - s : ℝ) : ℂ) ^ 2) - Complex.I * (z : ℂ) * ((u - s : ℝ) : ℂ))
  let g' : ℝ → ℂ := fun s =>
    (2 * ((u - s : ℝ) : ℂ) + Complex.I * (z : ℂ)) * g s
  have hderiv : ∀ s : ℝ, HasDerivAt g (g' s) s := by
    intro s
    have h1 : HasDerivAt (fun r : ℝ => ((u - r : ℝ) : ℂ)) (-1 : ℂ) s := by
      have hr : HasDerivAt (fun r : ℝ => u - r) (-1 : ℝ) s := by
        simpa using (hasDerivAt_id s).const_sub u
      simpa using hr.ofReal_comp
    have h2 : HasDerivAt (fun r : ℝ => -(((u - r : ℝ) : ℂ) ^ 2))
        (2 * ((u - s : ℝ) : ℂ)) s := by
      have hsq := h1.pow 2
      have hneg := hsq.neg
      refine hneg.congr_deriv ?_
      ring
    have h3 : HasDerivAt (fun r : ℝ => Complex.I * (z : ℂ) * ((u - r : ℝ) : ℂ))
        (-(Complex.I * (z : ℂ))) s := by
      have hm := h1.const_mul (Complex.I * (z : ℂ))
      refine hm.congr_deriv ?_
      ring
    have h4 := (h2.sub h3).cexp
    refine h4.congr_deriv ?_
    dsimp only [g', g]; simp only [Pi.sub_apply]; ring
  have hg'_cont : Continuous g' := by
    dsimp only [g', g]
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -t) (b := t)
    (fun s _ => hderiv s) (hg'_cont.intervalIntegrable (-t) t)
  have hbound : ∀ s ∈ Set.uIcc (-t) t,
      ‖g' s‖ ≤ Real.exp 1 * (2 + 2 * |u| + |z|) * Real.exp (-(u ^ 2) / 2) := by
    intro s hs
    have hs_abs : |s| ≤ 1 := by
      have hs_le : |s| ≤ |t| := by
        rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have ht0 : 0 ≤ t := by linarith
          rw [abs_of_nonneg ht0]; exact abs_le.mpr ⟨h1, h2⟩
        · have ht0 : t ≤ 0 := by linarith
          rw [abs_of_nonpos ht0]; exact abs_le.mpr ⟨by linarith, h2⟩
      exact le_trans hs_le ht
    have hnorm_g : ‖g s‖ = Real.exp (-((u - s) ^ 2)) := by
      dsimp only [g]
      rw [Complex.norm_exp]
      congr 1
      simp [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, sq]
    have hsq_ge : u ^ 2 / 2 - 1 ≤ (u - s) ^ 2 := by
      have hs2 : s ^ 2 ≤ 1 := by nlinarith [abs_le.mp hs_abs]
      nlinarith [sq_nonneg (u - 2 * s)]
    have hexp_le : Real.exp (-((u - s) ^ 2)) ≤ Real.exp 1 * Real.exp (-(u ^ 2) / 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hfac_le : ‖2 * ((u - s : ℝ) : ℂ) + Complex.I * (z : ℂ)‖ ≤ 2 + 2 * |u| + |z| := by
      calc ‖2 * ((u - s : ℝ) : ℂ) + Complex.I * (z : ℂ)‖
          ≤ ‖2 * ((u - s : ℝ) : ℂ)‖ + ‖Complex.I * (z : ℂ)‖ := norm_add_le _ _
        _ = 2 * |u - s| + |z| := by
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
            norm_num
        _ ≤ 2 * (|u| + |s|) + |z| := by
            have := abs_sub u s
            linarith
        _ ≤ 2 + 2 * |u| + |z| := by linarith
    dsimp only [g']
    rw [norm_mul, hnorm_g]
    calc ‖2 * ((u - s : ℝ) : ℂ) + Complex.I * (z : ℂ)‖ * Real.exp (-((u - s) ^ 2))
        ≤ (2 + 2 * |u| + |z|) * (Real.exp 1 * Real.exp (-(u ^ 2) / 2)) :=
          mul_le_mul hfac_le hexp_le (Real.exp_pos _).le (by positivity)
      _ = Real.exp 1 * (2 + 2 * |u| + |z|) * Real.exp (-(u ^ 2) / 2) := by ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := -t) (b := t)
    (f := g') (C := Real.exp 1 * (2 + 2 * |u| + |z|) * Real.exp (-(u ^ 2) / 2))
    (fun s hs => hbound s (Set.uIoc_subset_uIcc hs))
  rw [hftc] at hint
  have hgt : g t - g (-t) =
      Complex.exp (-(((u - t : ℝ) : ℂ) ^ 2) - Complex.I * (z : ℂ) * ((u - t : ℝ) : ℂ)) -
      Complex.exp (-(((u + t : ℝ) : ℂ) ^ 2) - Complex.I * (z : ℂ) * ((u + t : ℝ) : ℂ)) := by
    dsimp only [g]; simp [sub_neg_eq_add]
  have habs_2t : |t - -t| = 2 * |t| := by
    have : t - -t = 2 * t := by ring
    rw [this, abs_mul, abs_of_pos two_pos]
  rw [hgt, habs_2t] at hint
  linarith

end ScalarGaussianFourier

section MatrixIntegralReps

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma ckgFilter_integrable_time {D : Matrix n n ℂ} (hD : D.IsHermitian)
    (A : Matrix n n ℂ) (v z : ℝ) :
    MeasureTheory.Integrable (fun t : ℝ =>
      (Complex.exp (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ))) •
        alphaConj D (Complex.I * ((t + v : ℝ) : ℂ)) A) := by
  have hdom : MeasureTheory.Integrable (fun t : ℝ => Real.exp (-(t ^ 2)) * opNorm A) := by
    have hg : MeasureTheory.Integrable (fun t : ℝ => Real.exp (-1 * t ^ 2)) :=
      integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
    simpa using hg.mul_const (opNorm A)
  have hcont : Continuous (fun t : ℝ =>
      (Complex.exp (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ))) •
        alphaConj D (Complex.I * ((t + v : ℝ) : ℂ)) A) := by
    have h1 : Continuous (fun t : ℝ =>
        Complex.exp (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ))) := by fun_prop
    have h2 : Continuous (fun t : ℝ => alphaConj D (Complex.I * ((t + v : ℝ) : ℂ)) A) :=
      (continuous_alphaConj_imag D A).comp (continuous_id.add continuous_const)
    exact h1.smul h2
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_smul, Complex.norm_exp]
  have hre : (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ)).re = -(t ^ 2) := by
    simp [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, sq]
  rw [hre]
  exact mul_le_mul_of_nonneg_left (opNorm_alphaConj_imag_le hD (t + v) A) (Real.exp_pos _).le

/-- Exact real-time Fourier integral representation of `α_{iv}(J_A(z))`:
`α_{iv}(adFunc D (ckgFilter c_ckg · z) A) = (c_ckg / √π) • ∫ exp(-t² - i z t) α_{i(t+v)}(A) dt`. -/
theorem alphaConj_adFunc_ckgFilter_eq_integral {D : Matrix n n ℂ} (hD : D.IsHermitian)
    (A : Matrix n n ℂ) (v z : ℝ) :
    alphaConj D (Complex.I * (v : ℂ)) (adFunc D (fun k => ckgFilter ckgFilterConst k z) A) =
      ((ckgFilterConst / Real.sqrt Real.pi : ℝ) : ℂ) •
        ∫ t : ℝ, (Complex.exp (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ))) •
          alphaConj D (Complex.I * ((t + v : ℝ) : ℂ)) A := by
  let U : Matrix n n ℂ := hD.eigenvectorUnitary
  let toEigL : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
    ({ toFun := fun M => Uᴴ * M * U
       map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
       map_smul' := fun c X => by simp } : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ).toContinuousLinearMap
  have hint := ckgFilter_integrable_time hD A v z
  -- Compare both sides after applying `toEig hD` (injective since `fromEig hD (toEig hD M) = M`)
  apply (fromEig_toEig hD _).symm.trans
  rw [← fromEig_toEig hD (((ckgFilterConst / Real.sqrt Real.pi : ℝ) : ℂ) • _)]
  congr 1
  -- Compute LHS in eigenbasis
  have hlhs : toEig hD (alphaConj D (Complex.I * (v : ℂ))
      (adFunc D (fun k => ckgFilter ckgFilterConst k z) A)) =
      Matrix.of fun i j =>
        Complex.exp (Complex.I * (v : ℂ) * ((hD.eigenvalues i - hD.eigenvalues j : ℝ) : ℂ)) *
        ((ckgFilter ckgFilterConst (hD.eigenvalues i - hD.eigenvalues j) z : ℝ) : ℂ) *
        toEig hD A i j := by
    rw [alphaConj_eq_alphaOp hD]
    unfold alphaOp adFunc
    simp only [hD, ↓reduceDIte]
    rw [toEig_fromEig hD]
    have hB : toEig hD (U * (Matrix.of fun i j =>
        (ckgFilter ckgFilterConst (hD.eigenvalues i - hD.eigenvalues j) z : ℂ) *
        (Uᴴ * A * U) i j) * Uᴴ) =
        Matrix.of fun i j =>
          (ckgFilter ckgFilterConst (hD.eigenvalues i - hD.eigenvalues j) z : ℂ) *
          toEig hD A i j :=
      toEig_fromEig hD _
    rw [hB]
    ext i j; simp only [Matrix.of_apply]; ring
  -- Compute RHS in eigenbasis by commuting `toEigL` and entry evaluation with Bochner integral
  have hrhs : toEig hD (((ckgFilterConst / Real.sqrt Real.pi : ℝ) : ℂ) •
      ∫ t : ℝ, (Complex.exp (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ))) •
        alphaConj D (Complex.I * ((t + v : ℝ) : ℂ)) A) =
      Matrix.of fun i j =>
        Complex.exp (Complex.I * (v : ℂ) * ((hD.eigenvalues i - hD.eigenvalues j : ℝ) : ℂ)) *
        ((ckgFilter ckgFilterConst (hD.eigenvalues i - hD.eigenvalues j) z : ℝ) : ℂ) *
        toEig hD A i j := by
    ext i j
    let evalIJ : Matrix n n ℂ →L[ℂ] ℂ :=
      ({ toFun := fun M => (Uᴴ * M * U) i j
         map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
         map_smul' := fun c X => by simp } : Matrix n n ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap
    have hcomm := evalIJ.integral_comp_comm hint
    have hto : toEig hD (((ckgFilterConst / Real.sqrt Real.pi : ℝ) : ℂ) •
        ∫ t : ℝ, (Complex.exp (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ))) •
          alphaConj D (Complex.I * ((t + v : ℝ) : ℂ)) A) i j =
        ((ckgFilterConst / Real.sqrt Real.pi : ℝ) : ℂ) *
          evalIJ (∫ t : ℝ, (Complex.exp (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ))) •
            alphaConj D (Complex.I * ((t + v : ℝ) : ℂ)) A) := by
      change (Uᴴ * (((ckgFilterConst / Real.sqrt Real.pi : ℝ) : ℂ) • _) * U) i j = _
      simp [evalIJ, Matrix.mul_smul, Matrix.smul_mul]
    rw [hto, ← hcomm]
    set k : ℝ := hD.eigenvalues i - hD.eigenvalues j
    have hpt : (fun t : ℝ => evalIJ ((Complex.exp (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ))) •
        alphaConj D (Complex.I * ((t + v : ℝ) : ℂ)) A)) =
        fun t : ℝ =>
          (Complex.exp (Complex.I * (v : ℂ) * (k : ℂ)) * toEig hD A i j) *
          Complex.exp (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ) +
            Complex.I * (k : ℂ) * (t : ℂ)) := by
      funext t
      have hα : evalIJ (alphaConj D (Complex.I * ((t + v : ℝ) : ℂ)) A) =
          Complex.exp (Complex.I * ((t + v : ℝ) : ℂ) * (k : ℂ)) * toEig hD A i j := by
        change toEig hD (alphaConj D (Complex.I * ((t + v : ℝ) : ℂ)) A) i j = _
        rw [alphaConj_eq_alphaOp hD]
        unfold alphaOp
        rw [toEig_fromEig hD]
        rfl
      rw [map_smul, smul_eq_mul, hα]
      have hexp : Complex.exp (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ)) *
          Complex.exp (Complex.I * ((t + v : ℝ) : ℂ) * (k : ℂ)) =
          Complex.exp (Complex.I * (v : ℂ) * (k : ℂ)) *
          Complex.exp (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ) +
            Complex.I * (k : ℂ) * (t : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      calc Complex.exp (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ)) *
              (Complex.exp (Complex.I * ((t + v : ℝ) : ℂ) * (k : ℂ)) * toEig hD A i j)
          = (Complex.exp (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ)) *
              Complex.exp (Complex.I * ((t + v : ℝ) : ℂ) * (k : ℂ))) * toEig hD A i j := by ring
        _ = (Complex.exp (Complex.I * (v : ℂ) * (k : ℂ)) *
              Complex.exp (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ) +
                Complex.I * (k : ℂ) * (t : ℂ))) * toEig hD A i j := by rw [hexp]
        _ = _ := by ring
    rw [hpt, MeasureTheory.integral_const_mul, gaussian_fourier_ckgFilter]
    simp only [Matrix.of_apply, ckgFilter]
    have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    dsimp only [k]
    push_cast
    field_simp [hsqrt_ne]
  rw [hlhs, hrhs]

/-- Exact imaginary-time shift identity for `R_A(v, z) = α_{iv + 1/2}(J_A(z))`:
`α_{iv + 1/2}(J_A(z)) = exp(z/2 + 1/4) • α_{iv}(J_A(z + 1))`. -/
theorem alphaConj_half_adFunc_ckgFilter_eq {D : Matrix n n ℂ} (hD : D.IsHermitian)
    (A : Matrix n n ℂ) (v z : ℝ) :
    alphaConj D (Complex.I * (v : ℂ) + (1 / 2 : ℂ))
        (adFunc D (fun k => ckgFilter ckgFilterConst k z) A) =
      (Real.exp (z / 2 + 1 / 4) : ℂ) •
        alphaConj D (Complex.I * (v : ℂ))
          (adFunc D (fun k => ckgFilter ckgFilterConst k (z + 1)) A) := by
  apply (fromEig_toEig hD _).symm.trans
  rw [← fromEig_toEig hD ((Real.exp (z / 2 + 1 / 4) : ℂ) • _)]
  congr 1
  rw [alphaConj_eq_alphaOp hD, alphaConj_eq_alphaOp hD]
  have h1 : toEig hD (alphaOp hD (Complex.I * (v : ℂ) + (1 / 2 : ℂ))
      (adFunc D (fun k => ckgFilter ckgFilterConst k z) A)) =
      Matrix.of fun i j =>
        Complex.exp ((Complex.I * (v : ℂ) + (1 / 2 : ℂ)) *
          ((hD.eigenvalues i - hD.eigenvalues j : ℝ) : ℂ)) *
        ((ckgFilter ckgFilterConst (hD.eigenvalues i - hD.eigenvalues j) z : ℝ) : ℂ) *
        toEig hD A i j := by
    unfold alphaOp adFunc
    simp only [hD, ↓reduceDIte]
    rw [toEig_fromEig hD]
    have hB : toEig hD ((hD.eigenvectorUnitary : Matrix n n ℂ) * (Matrix.of fun i j =>
        (ckgFilter ckgFilterConst (hD.eigenvalues i - hD.eigenvalues j) z : ℂ) *
        ((hD.eigenvectorUnitary : Matrix n n ℂ)ᴴ * A * (hD.eigenvectorUnitary : Matrix n n ℂ)) i j) *
        (hD.eigenvectorUnitary : Matrix n n ℂ)ᴴ) =
        Matrix.of fun i j =>
          (ckgFilter ckgFilterConst (hD.eigenvalues i - hD.eigenvalues j) z : ℂ) *
          toEig hD A i j :=
      toEig_fromEig hD _
    rw [hB]; ext i j; simp only [Matrix.of_apply]; ring
  have h2 : toEig hD ((Real.exp (z / 2 + 1 / 4) : ℂ) •
      alphaOp hD (Complex.I * (v : ℂ))
        (adFunc D (fun k => ckgFilter ckgFilterConst k (z + 1)) A)) =
      Matrix.of fun i j =>
        (Real.exp (z / 2 + 1 / 4) : ℂ) *
        (Complex.exp (Complex.I * (v : ℂ) * ((hD.eigenvalues i - hD.eigenvalues j : ℝ) : ℂ)) *
        ((ckgFilter ckgFilterConst (hD.eigenvalues i - hD.eigenvalues j) (z + 1) : ℝ) : ℂ) *
        toEig hD A i j) := by
    have hsm : toEig hD ((Real.exp (z / 2 + 1 / 4) : ℂ) •
        alphaOp hD (Complex.I * (v : ℂ))
          (adFunc D (fun k => ckgFilter ckgFilterConst k (z + 1)) A)) =
        (Real.exp (z / 2 + 1 / 4) : ℂ) •
          toEig hD (alphaOp hD (Complex.I * (v : ℂ))
            (adFunc D (fun k => ckgFilter ckgFilterConst k (z + 1)) A)) := by
      unfold toEig; simp [Matrix.mul_smul, Matrix.smul_mul]
    rw [hsm]
    unfold alphaOp adFunc
    simp only [hD, ↓reduceDIte]
    rw [toEig_fromEig hD]
    have hB : toEig hD ((hD.eigenvectorUnitary : Matrix n n ℂ) * (Matrix.of fun i j =>
        (ckgFilter ckgFilterConst (hD.eigenvalues i - hD.eigenvalues j) (z + 1) : ℂ) *
        ((hD.eigenvectorUnitary : Matrix n n ℂ)ᴴ * A * (hD.eigenvectorUnitary : Matrix n n ℂ)) i j) *
        (hD.eigenvectorUnitary : Matrix n n ℂ)ᴴ) =
        Matrix.of fun i j =>
          (ckgFilter ckgFilterConst (hD.eigenvalues i - hD.eigenvalues j) (z + 1) : ℂ) *
          toEig hD A i j :=
      toEig_fromEig hD _
    rw [hB]; ext i j; simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; ring
  rw [h1, h2]
  ext i j
  simp only [Matrix.of_apply]
  set k : ℝ := hD.eigenvalues i - hD.eigenvalues j
  have hshift := ckg_filter_shift ckgFilterConst (1 / 2 : ℝ) k z
  have h2r : z + 2 * (1 / 2 : ℝ) = z + 1 := by ring
  have hr2 : (1 / 2 : ℝ) * z + (1 / 2 : ℝ) ^ 2 = z / 2 + 1 / 4 := by ring
  rw [h2r, hr2] at hshift
  have hexp_split : Complex.exp ((Complex.I * (v : ℂ) + (1 / 2 : ℂ)) * (k : ℂ)) =
      Complex.exp (Complex.I * (v : ℂ) * (k : ℂ)) * (Real.exp ((1 / 2 : ℝ) * k) : ℂ) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp_split]
  have hshiftC : (Real.exp ((1 / 2 : ℝ) * k) : ℂ) * (ckgFilter ckgFilterConst k z : ℂ) =
      (Real.exp (z / 2 + 1 / 4) : ℂ) * (ckgFilter ckgFilterConst k (z + 1) : ℂ) := by
    exact_mod_cast hshift
  calc Complex.exp (Complex.I * (v : ℂ) * (k : ℂ)) * (Real.exp ((1 / 2 : ℝ) * k) : ℂ) *
          (ckgFilter ckgFilterConst k z : ℂ) * toEig hD A i j
      = Complex.exp (Complex.I * (v : ℂ) * (k : ℂ)) *
          ((Real.exp ((1 / 2 : ℝ) * k) : ℂ) * (ckgFilter ckgFilterConst k z : ℂ)) *
          toEig hD A i j := by ring
    _ = Complex.exp (Complex.I * (v : ℂ) * (k : ℂ)) *
          ((Real.exp (z / 2 + 1 / 4) : ℂ) * (ckgFilter ckgFilterConst k (z + 1) : ℂ)) *
          toEig hD A i j := by rw [hshiftC]
    _ = _ := by ring

/-- Operator norm bound `opNorm (α_{iv}(J_A(z))) ≤ c_ckg * opNorm A`, uniform in `D, v, z`. -/
lemma opNorm_alphaConj_ckgFilter_le {D : Matrix n n ℂ} (hD : D.IsHermitian)
    (A : Matrix n n ℂ) (v z : ℝ) :
    opNorm (alphaConj D (Complex.I * (v : ℂ))
        (adFunc D (fun k => ckgFilter ckgFilterConst k z) A)) ≤
      ckgFilterConst * opNorm A := by
  rw [alphaConj_adFunc_ckgFilter_eq_integral hD A v z, opNorm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (div_pos ckgFilterConst_pos (Real.sqrt_pos.mpr Real.pi_pos))]
  have hint := ckgFilter_integrable_time hD A v z
  have hdom : MeasureTheory.Integrable (fun t : ℝ => Real.exp (-(t ^ 2)) * opNorm A) := by
    simpa using (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).mul_const (opNorm A)
  have hnorm_le : opNorm (∫ t : ℝ, (Complex.exp (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ))) •
      alphaConj D (Complex.I * ((t + v : ℝ) : ℂ)) A) ≤
      (∫ t : ℝ, Real.exp (-(t ^ 2))) * opNorm A := by
    calc opNorm _ ≤ ∫ t : ℝ, ‖(Complex.exp (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ))) •
            alphaConj D (Complex.I * ((t + v : ℝ) : ℂ)) A‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, Real.exp (-(t ^ 2)) * opNorm A := by
          apply MeasureTheory.integral_mono hint.norm hdom
          intro t
          dsimp only
          rw [norm_smul, Complex.norm_exp]
          have hre : (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ)).re = -(t ^ 2) := by
            simp [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, sq]
          rw [hre]
          exact mul_le_mul_of_nonneg_left (opNorm_alphaConj_imag_le hD (t + v) A) (Real.exp_pos _).le
      _ = (∫ t : ℝ, Real.exp (-(t ^ 2))) * opNorm A := MeasureTheory.integral_mul_const _ _
  have hgauss : ∫ t : ℝ, Real.exp (-(t ^ 2)) = Real.sqrt Real.pi := by
    simpa using integral_gaussian (1 : ℝ)
  rw [hgauss] at hnorm_le
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  calc ckgFilterConst / Real.sqrt Real.pi *
          opNorm (∫ t : ℝ, (Complex.exp (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ))) •
            alphaConj D (Complex.I * ((t + v : ℝ) : ℂ)) A)
      ≤ ckgFilterConst / Real.sqrt Real.pi * (Real.sqrt Real.pi * opNorm A) :=
        mul_le_mul_of_nonneg_left hnorm_le (div_pos ckgFilterConst_pos (Real.sqrt_pos.mpr Real.pi_pos)).le
    _ = ckgFilterConst * opNorm A := by field_simp [hsqrt_ne]

/-- Exact Bochner integral representation of the Heisenberg jump map `ckgJumpHeisMap`:
`Φ_u*(O) = ∫ γ(z) J_u(z)* O J_u(z) dz`. -/
theorem ckgJumpHeisMap_eq_integral {D : Matrix n n ℂ} (hD : D.IsHermitian)
    (u O : Matrix n n ℂ) :
    ckgJumpHeisMap D u O =
      ∫ z : ℝ, (ckgGamma z : ℂ) •
        ((adFunc D (fun k => ckgFilter ckgFilterConst k z) u)ᴴ * O *
          adFunc D (fun k => ckgFilter ckgFilterConst k z) u) := by
  let Jz : ℝ → Matrix n n ℂ := fun z => adFunc D (fun k => ckgFilter ckgFilterConst k z) u
  have hJz_cont : Continuous Jz := by
    unfold Jz adFunc
    simp only [hD, ↓reduceDIte]
    have hM : Continuous (fun z : ℝ => Matrix.of fun i j : n =>
        (ckgFilter ckgFilterConst (hD.eigenvalues i - hD.eigenvalues j) z : ℂ) *
        ((hD.eigenvectorUnitary : Matrix n n ℂ)ᴴ * u * (hD.eigenvectorUnitary : Matrix n n ℂ)) i j) := by
      refine continuous_matrix fun i j => ?_
      unfold ckgFilter; fun_prop
    exact (continuous_const.mul hM).mul continuous_const
  have hgamma_int : MeasureTheory.Integrable ckgGamma := by
    unfold ckgGamma
    have h1 : (fun z : ℝ => Real.exp (-(z + 1) ^ 2 / 2)) =
        fun z : ℝ => Real.exp (-(1 / 2 : ℝ) * (z - (-1)) ^ 2) := by
      funext z; congr 1; ring
    rw [h1]
    exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right (-1)
  have hint : MeasureTheory.Integrable (fun z : ℝ => (ckgGamma z : ℂ) • ((Jz z)ᴴ * O * Jz z)) := by
    have hdom := hgamma_int.mul_const ((ckgFilterConst * opNorm u) ^ 2 * opNorm O)
    have hcont : Continuous (fun z : ℝ => (ckgGamma z : ℂ) • ((Jz z)ᴴ * O * Jz z)) := by
      have hg : Continuous (fun z : ℝ => (ckgGamma z : ℂ)) := by unfold ckgGamma; fun_prop
      have hJz_star : Continuous (fun z : ℝ => (Jz z)ᴴ) := by
        simpa [Matrix.star_eq_conjTranspose] using hJz_cont.star
      exact hg.smul ((hJz_star.mul continuous_const).mul hJz_cont)
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ckgGamma_pos z)]
    apply mul_le_mul_of_nonneg_left _ (ckgGamma_pos z).le
    have hJnorm : opNorm (Jz z) ≤ ckgFilterConst * opNorm u := by
      simpa [alphaConj_zero_time, Jz] using opNorm_alphaConj_ckgFilter_le hD u 0 z
    calc opNorm ((Jz z)ᴴ * O * Jz z)
        ≤ (opNorm (Jz z)ᴴ * opNorm O) * opNorm (Jz z) :=
          le_trans (opNorm_mul_le _ _)
            (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _))
      _ = opNorm (Jz z) * opNorm (Jz z) * opNorm O := by rw [opNorm_conjTranspose]; ring
      _ ≤ (ckgFilterConst * opNorm u) * (ckgFilterConst * opNorm u) * opNorm O :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hJnorm hJnorm (opNorm_nonneg _) (mul_nonneg ckgFilterConst_pos.le (opNorm_nonneg _)))
            (opNorm_nonneg O)
      _ = (ckgFilterConst * opNorm u) ^ 2 * opNorm O := by ring
  let U : Matrix n n ℂ := hD.eigenvectorUnitary
  apply (fromEig_toEig hD _).symm.trans
  rw [← fromEig_toEig hD (∫ z : ℝ, (ckgGamma z : ℂ) • ((Jz z)ᴴ * O * Jz z))]
  congr 1
  ext i l
  let evalIL : Matrix n n ℂ →L[ℂ] ℂ :=
    ({ toFun := fun M => (Uᴴ * M * U) i l
       map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
       map_smul' := fun c X => by simp } : Matrix n n ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap
  have hcomm := evalIL.integral_comp_comm hint
  change toEig hD (ckgJumpHeisMap D u O) i l =
    evalIL (∫ z : ℝ, (ckgGamma z : ℂ) • ((Jz z)ᴴ * O * Jz z))
  rw [← hcomm]
  have hlhs : toEig hD (ckgJumpHeisMap D u O) i l =
      ∑ j : n, ∑ k : n,
        (ckgOverlap ckgFilterConst (hD.eigenvalues j - hD.eigenvalues i)
          (hD.eigenvalues k - hD.eigenvalues l) : ℂ) *
        star (toEig hD u j i) * toEig hD O j k * toEig hD u k l := by
    unfold ckgJumpHeisMap
    simp only [hD, ↓reduceDIte]
    have hM : toEig hD (fromEig hD (Matrix.of fun i' l' =>
        ∑ j : n, ∑ k : n,
          (ckgOverlap ckgFilterConst (hD.eigenvalues j - hD.eigenvalues i')
            (hD.eigenvalues k - hD.eigenvalues l') : ℂ) *
          star (toEig hD u j i') * toEig hD O j k * toEig hD u k l')) =
        Matrix.of fun i' l' =>
          ∑ j : n, ∑ k : n,
            (ckgOverlap ckgFilterConst (hD.eigenvalues j - hD.eigenvalues i')
              (hD.eigenvalues k - hD.eigenvalues l') : ℂ) *
            star (toEig hD u j i') * toEig hD O j k * toEig hD u k l' := toEig_fromEig hD _
    exact congrFun (congrFun hM i) l
  rw [hlhs]
  have hJz_toEig : ∀ z : ℝ, toEig hD (Jz z) =
      Matrix.of fun a b =>
        (ckgFilter ckgFilterConst (hD.eigenvalues a - hD.eigenvalues b) z : ℂ) *
        toEig hD u a b := fun z => by
    unfold Jz adFunc
    simp only [hD, ↓reduceDIte]
    exact toEig_fromEig hD _
  have hJz_conj_toEig : ∀ z : ℝ, toEig hD (Jz z)ᴴ = (toEig hD (Jz z))ᴴ := fun z => by
    unfold toEig
    change Uᴴ * (Jz z)ᴴ * U = (Uᴴ * Jz z * U)ᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hpt : (fun z : ℝ => evalIL ((ckgGamma z : ℂ) • ((Jz z)ᴴ * O * Jz z))) =
      fun z : ℝ => ∑ j : n, ∑ k : n,
        ((ckgGamma z * ckgFilter ckgFilterConst (hD.eigenvalues j - hD.eigenvalues i) z *
          ckgFilter ckgFilterConst (hD.eigenvalues k - hD.eigenvalues l) z : ℝ) : ℂ) *
        (star (toEig hD u j i) * toEig hD O j k * toEig hD u k l) := by
    funext z
    change toEig hD ((ckgGamma z : ℂ) • ((Jz z)ᴴ * O * Jz z)) i l = _
    have hsm : toEig hD ((ckgGamma z : ℂ) • ((Jz z)ᴴ * O * Jz z)) =
        (ckgGamma z : ℂ) • (toEig hD (Jz z)ᴴ * toEig hD O * toEig hD (Jz z)) := by
      change Uᴴ * ((ckgGamma z : ℂ) • ((Jz z)ᴴ * O * Jz z)) * U =
        (ckgGamma z : ℂ) • ((Uᴴ * (Jz z)ᴴ * U) * (Uᴴ * O * U) * (Uᴴ * Jz z * U))
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      have hUUh : U * Uᴴ = 1 := Unitary.coe_mul_star_self hD.eigenvectorUnitary
      calc Uᴴ * ((Jz z)ᴴ * O * Jz z) * U
          = Uᴴ * (Jz z)ᴴ * 1 * O * 1 * Jz z * U := by simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = Uᴴ * (Jz z)ᴴ * (U * Uᴴ) * O * (U * Uᴴ) * Jz z * U := by rw [hUUh]
        _ = (Uᴴ * (Jz z)ᴴ * U) * (Uᴴ * O * U) * (Uᴴ * Jz z * U) := by simp only [Matrix.mul_assoc]
    rw [hsm, hJz_conj_toEig, hJz_toEig]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, star_mul', Complex.star_def, Complex.conj_ofReal, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _
    push_cast; ring
  rw [hpt]
  have hint_jk : ∀ j k : n, MeasureTheory.Integrable (fun z : ℝ =>
      ((ckgGamma z * ckgFilter ckgFilterConst (hD.eigenvalues j - hD.eigenvalues i) z *
        ckgFilter ckgFilterConst (hD.eigenvalues k - hD.eigenvalues l) z : ℝ) : ℂ) *
      (star (toEig hD u j i) * toEig hD O j k * toEig hD u k l)) := fun j k => by
    have h1 := ckgOverlap_integrable ckgFilterConst (hD.eigenvalues j - hD.eigenvalues i)
      (hD.eigenvalues k - hD.eigenvalues l)
    exact (h1.ofReal).mul_const _
  rw [MeasureTheory.integral_finset_sum _ (fun j _ =>
      MeasureTheory.integrable_finset_sum _ (fun k _ => hint_jk j k))]
  apply Finset.sum_congr rfl; intro j _
  rw [MeasureTheory.integral_finset_sum _ (fun k _ => hint_jk j k)]
  apply Finset.sum_congr rfl; intro k _
  rw [MeasureTheory.integral_mul_const]
  have hofR : (∫ a : ℝ, ((ckgGamma a * ckgFilter ckgFilterConst (hD.eigenvalues j - hD.eigenvalues i) a *
        ckgFilter ckgFilterConst (hD.eigenvalues k - hD.eigenvalues l) a : ℝ) : ℂ)) =
      ((ckgOverlap ckgFilterConst (hD.eigenvalues j - hD.eigenvalues i)
        (hD.eigenvalues k - hD.eigenvalues l) : ℝ) : ℂ) := by
    exact Complex.ofRealCLM.integral_comp_comm
      (ckgOverlap_integrable ckgFilterConst (hD.eigenvalues j - hD.eigenvalues i)
        (hD.eigenvalues k - hD.eigenvalues l))
  rw [hofR]; ring

lemma sinh_two_pi_ge_linear {t : ℝ} (ht : 0 ≤ t) :
    Real.pi * t ≤ Real.sinh (2 * Real.pi * t) := by
  rw [Real.sinh_eq]
  have h1 : 2 * Real.pi * t + 1 ≤ Real.exp (2 * Real.pi * t) := Real.add_one_le_exp _
  have h2 : Real.exp (-(2 * Real.pi * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
  linarith

lemma sinh_two_pi_ge_exp {t : ℝ} (ht : 1 ≤ t) :
    (1 / 4 : ℝ) * Real.exp (2 * Real.pi * t) ≤ Real.sinh (2 * Real.pi * t) := by
  rw [Real.sinh_eq]
  have hx : 2 ≤ 2 * Real.pi * t := by
    have hpi : (2 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_three
    nlinarith
  have hinv : Real.exp (-(2 * Real.pi * t)) ≤ (1 / 2 : ℝ) * Real.exp (2 * Real.pi * t) := by
    have h1 : Real.exp (-(2 * Real.pi * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : (2 : ℝ) ≤ Real.exp (2 * Real.pi * t) := by
      have := Real.add_one_le_exp (2 * Real.pi * t)
      linarith
    linarith
  linarith

lemma ckgHc_integrable_time {D : Matrix n n ℂ} (hD : D.IsHermitian) (A : Matrix n n ℂ) :
    MeasureTheory.IntegrableOn (fun t : ℝ =>
      ((Real.sinh (2 * Real.pi * t))⁻¹ : ℂ) •
        (alphaConj D (Complex.I * (t : ℂ)) A - alphaConj D (-(Complex.I * (t : ℂ))) A))
      (Set.Ioi (0 : ℝ)) := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ht; by_cases h1 : t ≤ 1
      · exact Or.inl ⟨ht, h1⟩
      · exact Or.inr (lt_of_not_ge h1)
    · rintro (⟨h1, _⟩ | h1) <;> linarith
  rw [hunion]
  have hcont_on : ContinuousOn (fun t : ℝ =>
      ((Real.sinh (2 * Real.pi * t))⁻¹ : ℂ) •
        (alphaConj D (Complex.I * (t : ℂ)) A - alphaConj D (-(Complex.I * (t : ℂ))) A))
      (Set.Ioi (0 : ℝ)) := by
    have h1 : ContinuousOn (fun t : ℝ => ((Real.sinh (2 * Real.pi * t))⁻¹ : ℂ)) (Set.Ioi 0) := by
      have heq : (fun t : ℝ => ((Real.sinh (2 * Real.pi * t))⁻¹ : ℂ)) =
          fun t : ℝ => ((Real.sinh (2 * Real.pi * t) : ℝ) : ℂ)⁻¹ := by
        funext t; simp
      rw [heq]
      refine ContinuousOn.inv₀ (by fun_prop) ?_
      intro t ht
      have hpos : 0 < Real.pi * t := mul_pos Real.pi_pos ht
      exact Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hpos (sinh_two_pi_ge_linear ht.le)).ne'
    have h2 : Continuous (fun t : ℝ =>
        alphaConj D (Complex.I * (t : ℂ)) A - alphaConj D (-(Complex.I * (t : ℂ))) A) := by
      have ha := continuous_alphaConj_imag D A
      have hb : Continuous (fun t : ℝ => alphaConj D (-(Complex.I * (t : ℂ))) A) := by
        have heq : (fun t : ℝ => alphaConj D (-(Complex.I * (t : ℂ))) A) =
            fun t : ℝ => alphaConj D (Complex.I * ((-t : ℝ) : ℂ)) A := by
          funext t; congr 1; push_cast; ring
        rw [heq]; exact ha.comp continuous_neg
      exact ha.sub hb
    exact h1.smul h2.continuousOn
  apply MeasureTheory.IntegrableOn.union
  · -- On `Ioc 0 1`: bounded by `(2 * opNorm (D * A - A * D) / Real.pi)`
    let M : ℝ := 2 * opNorm (D * A - A * D) / Real.pi
    have hdom : MeasureTheory.IntegrableOn (fun _ : ℝ => M) (Set.Ioc (0 : ℝ) 1) :=
      MeasureTheory.integrableOn_const (by simp)
    have hmeas : MeasureTheory.AEStronglyMeasurable
        (fun t : ℝ => ((Real.sinh (2 * Real.pi * t))⁻¹ : ℂ) •
          (alphaConj D (Complex.I * (t : ℂ)) A - alphaConj D (-(Complex.I * (t : ℂ))) A))
        (MeasureTheory.volume.restrict (Set.Ioc 0 1)) :=
      (hcont_on.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
    refine hdom.mono' hmeas ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    have hsh_pos : 0 < Real.sinh (2 * Real.pi * t) :=
      lt_of_lt_of_le (mul_pos Real.pi_pos ht0) (sinh_two_pi_ge_linear ht0.le)
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsh_pos]
    have hdiff_le : opNorm (alphaConj D (Complex.I * (t : ℂ)) A -
        alphaConj D (-(Complex.I * (t : ℂ))) A) ≤ 2 * t * opNorm (D * A - A * D) := by
      have hpos_t := opNorm_alphaConj_sub_le_duhamel hD Matrix.isHermitian_zero A t
        (opNorm (D * A - A * D)) (opNorm_nonneg _) (fun s _ => by
          simp [alphaConj, matExp])
      have hneg_t := opNorm_alphaConj_sub_le_duhamel hD Matrix.isHermitian_zero A (-t)
        (opNorm (D * A - A * D)) (opNorm_nonneg _) (fun s _ => by
          simp [alphaConj, matExp])
      have h0 : ∀ s : ℝ, alphaConj (0 : Matrix n n ℂ) (Complex.I * (s : ℂ)) A = A := fun s => by
        simp [alphaConj, matExp]
      rw [h0 t, abs_of_pos ht0] at hpos_t
      rw [h0 (-t), abs_neg, abs_of_pos ht0] at hneg_t
      have hneg_eq : alphaConj D (-(Complex.I * (t : ℂ))) A =
          alphaConj D (Complex.I * ((-t : ℝ) : ℂ)) A := by congr 1; push_cast; ring
      rw [hneg_eq]
      have hsplit : alphaConj D (Complex.I * (t : ℂ)) A - alphaConj D (Complex.I * ((-t : ℝ) : ℂ)) A =
          (alphaConj D (Complex.I * (t : ℂ)) A - A) - (alphaConj D (Complex.I * ((-t : ℝ) : ℂ)) A - A) := by
        abel
      rw [hsplit]
      calc opNorm _ ≤ opNorm (alphaConj D (Complex.I * (t : ℂ)) A - A) +
              opNorm (alphaConj D (Complex.I * ((-t : ℝ) : ℂ)) A - A) := opNorm_sub_le _ _
        _ ≤ t * opNorm (D * A - A * D) + t * opNorm (D * A - A * D) := add_le_add hpos_t hneg_t
        _ = 2 * t * opNorm (D * A - A * D) := by ring
    have hinv_le : (Real.sinh (2 * Real.pi * t))⁻¹ ≤ (Real.pi * t)⁻¹ :=
      inv_anti₀ (mul_pos Real.pi_pos ht0) (sinh_two_pi_ge_linear ht0.le)
    calc (Real.sinh (2 * Real.pi * t))⁻¹ *
            opNorm (alphaConj D (Complex.I * (t : ℂ)) A - alphaConj D (-(Complex.I * (t : ℂ))) A)
        ≤ (Real.pi * t)⁻¹ * (2 * t * opNorm (D * A - A * D)) :=
          mul_le_mul hinv_le hdiff_le (opNorm_nonneg _) (by positivity)
      _ = M := by
          dsimp only [M]
          have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
          have htne : t ≠ 0 := ht0.ne'
          field_simp [hpi, htne]
  · -- On `Ioi 1`: bounded by `8 * opNorm A * exp(-2 * π * t)`
    have hexp_int : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-(2 * Real.pi) * t)) (Set.Ioi 1) :=
      integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) 1
    have hdom := hexp_int.const_mul (8 * opNorm A)
    have hmeas : MeasureTheory.AEStronglyMeasurable
        (fun t : ℝ => ((Real.sinh (2 * Real.pi * t))⁻¹ : ℂ) •
          (alphaConj D (Complex.I * (t : ℂ)) A - alphaConj D (-(Complex.I * (t : ℂ))) A))
        (MeasureTheory.volume.restrict (Set.Ioi 1)) :=
      (hcont_on.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi
    refine hdom.mono' hmeas ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 ≤ t := (Set.mem_Ioi.mp ht).le
    have hsh_pos : 0 < Real.sinh (2 * Real.pi * t) :=
      lt_of_lt_of_le (by positivity) (sinh_two_pi_ge_exp ht1)
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsh_pos]
    have hinv_le : (Real.sinh (2 * Real.pi * t))⁻¹ ≤ 4 * Real.exp (-(2 * Real.pi) * t) := by
      have h1 := inv_anti₀ (by positivity) (sinh_two_pi_ge_exp ht1)
      have heq : ((1 / 4 : ℝ) * Real.exp (2 * Real.pi * t))⁻¹ = 4 * Real.exp (-(2 * Real.pi) * t) := by
        rw [mul_inv, inv_div, div_one, ← Real.exp_neg]; congr 2; ring
      rwa [heq] at h1
    have hdiff_le : opNorm (alphaConj D (Complex.I * (t : ℂ)) A -
        alphaConj D (-(Complex.I * (t : ℂ))) A) ≤ 2 * opNorm A := by
      have hneg_eq : alphaConj D (-(Complex.I * (t : ℂ))) A =
          alphaConj D (Complex.I * ((-t : ℝ) : ℂ)) A := by congr 1; push_cast; ring
      rw [hneg_eq]
      calc opNorm _ ≤ opNorm (alphaConj D (Complex.I * (t : ℂ)) A) +
              opNorm (alphaConj D (Complex.I * ((-t : ℝ) : ℂ)) A) := opNorm_sub_le _ _
        _ ≤ opNorm A + opNorm A := add_le_add (opNorm_alphaConj_imag_le hD t A)
            (opNorm_alphaConj_imag_le hD (-t) A)
        _ = 2 * opNorm A := by ring
    calc (Real.sinh (2 * Real.pi * t))⁻¹ *
            opNorm (alphaConj D (Complex.I * (t : ℂ)) A - alphaConj D (-(Complex.I * (t : ℂ))) A)
        ≤ (4 * Real.exp (-(2 * Real.pi) * t)) * (2 * opNorm A) :=
          mul_le_mul hinv_le hdiff_le (opNorm_nonneg _) (by positivity)
      _ = 8 * opNorm A * Real.exp (-(2 * Real.pi) * t) := by ring

/-- Exact real-time integral representation of `(i / 2) tanh(ad_D / 4)(A)` from `FA.tanh_fourier_integral`:
`(i / 2) • adFunc D (fun a => Real.tanh (a / 4)) A = ∫_{t > 0} (sinh(2πt))⁻¹ (α_{it}(A) - α_{-it}(A)) dt`. -/
theorem adFunc_tanh_eq_integral (FA : HyperbolicFourierFacts)
    {D : Matrix n n ℂ} (hD : D.IsHermitian) (A : Matrix n n ℂ) :
    (Complex.I / 2) • adFunc D (fun a => Real.tanh (a / 4)) A =
      ∫ t in Set.Ioi (0 : ℝ), ((Real.sinh (2 * Real.pi * t))⁻¹ : ℂ) •
        (alphaConj D (Complex.I * (t : ℂ)) A - alphaConj D (-(Complex.I * (t : ℂ))) A) := by
  have hint := ckgHc_integrable_time hD A
  let U : Matrix n n ℂ := hD.eigenvectorUnitary
  apply (fromEig_toEig hD _).symm.trans
  rw [← fromEig_toEig hD (∫ t in Set.Ioi (0 : ℝ), _)]
  congr 1
  ext i j
  let evalIJ : Matrix n n ℂ →L[ℂ] ℂ :=
    ({ toFun := fun M => (Uᴴ * M * U) i j
       map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
       map_smul' := fun c X => by simp } : Matrix n n ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap
  have hcomm := evalIJ.integral_comp_comm hint
  have hlhs : toEig hD ((Complex.I / 2) • adFunc D (fun a => Real.tanh (a / 4)) A) i j =
      (Complex.I / 2) * (Real.tanh ((hD.eigenvalues i - hD.eigenvalues j) / 4) : ℂ) *
        toEig hD A i j := by
    have hsm : toEig hD ((Complex.I / 2) • adFunc D (fun a => Real.tanh (a / 4)) A) =
        (Complex.I / 2) • toEig hD (adFunc D (fun a => Real.tanh (a / 4)) A) := by
      unfold toEig; simp
    rw [hsm]
    unfold adFunc
    simp only [hD, ↓reduceDIte]
    have hM : toEig hD (fromEig hD (Matrix.of fun i' j' =>
        (Real.tanh ((hD.eigenvalues i' - hD.eigenvalues j') / 4) : ℂ) * toEig hD A i' j')) =
        Matrix.of fun i' j' =>
          (Real.tanh ((hD.eigenvalues i' - hD.eigenvalues j') / 4) : ℂ) * toEig hD A i' j' :=
      toEig_fromEig hD _
    have hij := congrFun (congrFun hM i) j
    change (Complex.I / 2) * toEig hD (fromEig hD (Matrix.of fun i' j' =>
        (Real.tanh ((hD.eigenvalues i' - hD.eigenvalues j') / 4) : ℂ) * toEig hD A i' j')) i j = _
    rw [hij]; simp only [Matrix.of_apply]; ring
  change toEig hD ((Complex.I / 2) • adFunc D (fun a => Real.tanh (a / 4)) A) i j =
    evalIJ (∫ t in Set.Ioi (0 : ℝ), _)
  rw [hlhs, ← hcomm]
  set a : ℝ := hD.eigenvalues i - hD.eigenvalues j
  have hpt : ∀ t : ℝ,
      evalIJ (((Real.sinh (2 * Real.pi * t))⁻¹ : ℂ) •
        (alphaConj D (Complex.I * (t : ℂ)) A - alphaConj D (-(Complex.I * (t : ℂ))) A)) =
      (2 * Complex.I * toEig hD A i j) *
        ((Real.sin (a * t) / Real.sinh (2 * Real.pi * t) : ℝ) : ℂ) := by
    intro t
    have ha1 : evalIJ (alphaConj D (Complex.I * (t : ℂ)) A) =
        Complex.exp (Complex.I * (t : ℂ) * (a : ℂ)) * toEig hD A i j := by
      change toEig hD (alphaConj D (Complex.I * (t : ℂ)) A) i j = _
      rw [alphaConj_eq_alphaOp hD]; unfold alphaOp; rw [toEig_fromEig hD]; rfl
    have ha2 : evalIJ (alphaConj D (-(Complex.I * (t : ℂ))) A) =
        Complex.exp (-(Complex.I * (t : ℂ)) * (a : ℂ)) * toEig hD A i j := by
      change toEig hD (alphaConj D (-(Complex.I * (t : ℂ))) A) i j = _
      rw [alphaConj_eq_alphaOp hD]; unfold alphaOp; rw [toEig_fromEig hD]; rfl
    rw [map_smul, map_sub, smul_eq_mul, ha1, ha2]
    have hsin : Complex.exp (Complex.I * (t : ℂ) * (a : ℂ)) -
        Complex.exp (-(Complex.I * (t : ℂ)) * (a : ℂ)) =
        2 * Complex.I * (Real.sin (a * t) : ℂ) := by
      have h1 : Complex.I * (t : ℂ) * (a : ℂ) = ((a * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have h2 : -(Complex.I * (t : ℂ)) * (a : ℂ) = ((-(a * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
      simp [Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]; ring
    have hrew : Complex.exp (Complex.I * (t : ℂ) * (a : ℂ)) * toEig hD A i j -
        Complex.exp (-(Complex.I * (t : ℂ)) * (a : ℂ)) * toEig hD A i j =
        (Complex.exp (Complex.I * (t : ℂ) * (a : ℂ)) -
          Complex.exp (-(Complex.I * (t : ℂ)) * (a : ℂ))) * toEig hD A i j := by ring
    rw [hrew, hsin]
    push_cast; ring
  have hfn : (fun t : ℝ => evalIJ (((Real.sinh (2 * Real.pi * t))⁻¹ : ℂ) •
      (alphaConj D (Complex.I * (t : ℂ)) A - alphaConj D (-(Complex.I * (t : ℂ))) A))) =
      fun t : ℝ => (2 * Complex.I * toEig hD A i j) *
        ((Real.sin (a * t) / Real.sinh (2 * Real.pi * t) : ℝ) : ℂ) := funext hpt
  rw [hfn, MeasureTheory.integral_const_mul]
  have hofR : (∫ t in Set.Ioi (0 : ℝ), ((Real.sin (a * t) / Real.sinh (2 * Real.pi * t) : ℝ) : ℂ)) =
      ((∫ t in Set.Ioi (0 : ℝ), Real.sin (a * t) / Real.sinh (2 * Real.pi * t) : ℝ) : ℂ) :=
    integral_ofReal
  rw [hofR, FA.tanh_fourier_integral a]
  push_cast; ring

end MatrixIntegralReps

section EmbedOpCompatibility

lemma adFunc_ckgFilter_embedOp {d q : ℕ} {B Λ : Finset (Site d)} (hB : B ⊆ Λ)
    {M_B : Op d q B} (hMB : M_B.IsHermitian) (A : Op d q B) (z : ℝ) :
    adFunc (embedOp hB M_B) (fun k => ckgFilter ckgFilterConst k z) (embedOp hB A) =
      embedOp hB (adFunc M_B (fun k => ckgFilter ckgFilterConst k z) A) := by
  have h1 := alphaConj_adFunc_ckgFilter_eq_integral (embedOp_isHermitian hB hMB) (embedOp hB A) 0 z
  have h2 := alphaConj_adFunc_ckgFilter_eq_integral hMB A 0 z
  simp only [Complex.ofReal_zero, mul_zero, alphaConj_zero_time, add_zero] at h1 h2
  rw [h1, h2, embedOp_smul]
  congr 1
  let embCLM : Op d q B →L[ℂ] Op d q Λ :=
    ({ toFun := embedOp hB
       map_add' := embedOp_add hB
       map_smul' := embedOp_smul hB } : Op d q B →ₗ[ℂ] Op d q Λ).toContinuousLinearMap
  have hintB := ckgFilter_integrable_time hMB A 0 z
  simp only [add_zero] at hintB
  have hcomm := embCLM.integral_comp_comm hintB
  change _ = embCLM (∫ t : ℝ, _)
  rw [← hcomm]
  congr 1; funext t
  change (Complex.exp (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ))) •
      alphaConj (embedOp hB M_B) (Complex.I * (t : ℂ)) (embedOp hB A) =
    embedOp hB ((Complex.exp (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ))) •
      alphaConj M_B (Complex.I * (t : ℂ)) A)
  rw [embedOp_smul, alphaConj_embedOp]

lemma ckgJumpHeisMap_embedOp_action {d q : ℕ} {B Λ : Finset (Site d)} (hB : B ⊆ Λ)
    {M_B : Op d q B} (hMB : M_B.IsHermitian) (u_B A : Op d q B) (C : Op d q (Λ \ B)) :
    ckgJumpHeisMap (embedOp hB M_B) (embedOp hB u_B)
        (embedOp hB A * embedOp Finset.sdiff_subset C) =
      embedOp hB (ckgJumpHeisMap M_B u_B A) * embedOp Finset.sdiff_subset C := by
  rw [ckgJumpHeisMap_eq_integral (embedOp_isHermitian hB hMB), ckgJumpHeisMap_eq_integral hMB]
  let liftCLM : Op d q B →L[ℂ] Op d q Λ :=
    ({ toFun := fun X => embedOp hB X * embedOp Finset.sdiff_subset C
       map_add' := fun X Y => by rw [embedOp_add, Matrix.add_mul]
       map_smul' := fun c X => by simp [embedOp_smul, Matrix.smul_mul] } : Op d q B →ₗ[ℂ] Op d q Λ).toContinuousLinearMap
  -- Integrability of the `B`-side integrand
  have hintB : MeasureTheory.Integrable (fun z : ℝ =>
      (ckgGamma z : ℂ) •
        ((adFunc M_B (fun k => ckgFilter ckgFilterConst k z) u_B)ᴴ * A *
          adFunc M_B (fun k => ckgFilter ckgFilterConst k z) u_B)) := by
    have hgamma_int : MeasureTheory.Integrable ckgGamma := by
      unfold ckgGamma
      have h1 : (fun z : ℝ => Real.exp (-(z + 1) ^ 2 / 2)) =
          fun z : ℝ => Real.exp (-(1 / 2 : ℝ) * (z - (-1)) ^ 2) := by funext z; congr 1; ring
      rw [h1]
      exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right (-1)
    have hJz_cont : Continuous (fun z : ℝ => adFunc M_B (fun k => ckgFilter ckgFilterConst k z) u_B) := by
      unfold adFunc; simp only [hMB, ↓reduceDIte]
      have hM : Continuous (fun z : ℝ => Matrix.of fun i j =>
          (ckgFilter ckgFilterConst (hMB.eigenvalues i - hMB.eigenvalues j) z : ℂ) *
          ((hMB.eigenvectorUnitary : Op d q B)ᴴ * u_B * (hMB.eigenvectorUnitary : Op d q B)) i j) := by
        refine continuous_matrix fun i j => ?_
        unfold ckgFilter; fun_prop
      exact (continuous_const.mul hM).mul continuous_const
    have hcont : Continuous (fun z : ℝ =>
        (ckgGamma z : ℂ) •
          ((adFunc M_B (fun k => ckgFilter ckgFilterConst k z) u_B)ᴴ * A *
            adFunc M_B (fun k => ckgFilter ckgFilterConst k z) u_B)) := by
      have hg : Continuous (fun z : ℝ => (ckgGamma z : ℂ)) := by unfold ckgGamma; fun_prop
      have hJz_star : Continuous (fun z : ℝ => (adFunc M_B (fun k => ckgFilter ckgFilterConst k z) u_B)ᴴ) := by
        simpa [Matrix.star_eq_conjTranspose] using hJz_cont.star
      exact hg.smul ((hJz_star.mul continuous_const).mul hJz_cont)
    refine (hgamma_int.mul_const ((ckgFilterConst * opNorm u_B) ^ 2 * opNorm A)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ckgGamma_pos z)]
    apply mul_le_mul_of_nonneg_left _ (ckgGamma_pos z).le
    have hJnorm : opNorm (adFunc M_B (fun k => ckgFilter ckgFilterConst k z) u_B) ≤
        ckgFilterConst * opNorm u_B := by
      simpa [alphaConj_zero_time] using opNorm_alphaConj_ckgFilter_le hMB u_B 0 z
    calc opNorm _ ≤ (opNorm (adFunc M_B (fun k => ckgFilter ckgFilterConst k z) u_B)ᴴ * opNorm A) *
            opNorm (adFunc M_B (fun k => ckgFilter ckgFilterConst k z) u_B) :=
          le_trans (opNorm_mul_le _ _)
            (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _))
      _ = opNorm (adFunc M_B (fun k => ckgFilter ckgFilterConst k z) u_B) *
          opNorm (adFunc M_B (fun k => ckgFilter ckgFilterConst k z) u_B) * opNorm A := by
          rw [opNorm_conjTranspose]; ring
      _ ≤ (ckgFilterConst * opNorm u_B) * (ckgFilterConst * opNorm u_B) * opNorm A :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hJnorm hJnorm (opNorm_nonneg _)
              (mul_nonneg ckgFilterConst_pos.le (opNorm_nonneg _)))
            (opNorm_nonneg A)
      _ = (ckgFilterConst * opNorm u_B) ^ 2 * opNorm A := by ring
  have hcomm := liftCLM.integral_comp_comm hintB
  change _ = liftCLM (∫ z : ℝ, _)
  rw [← hcomm]
  congr 1; funext z
  change (ckgGamma z : ℂ) •
      ((adFunc (embedOp hB M_B) (fun k => ckgFilter ckgFilterConst k z) (embedOp hB u_B))ᴴ *
        (embedOp hB A * embedOp Finset.sdiff_subset C) *
        adFunc (embedOp hB M_B) (fun k => ckgFilter ckgFilterConst k z) (embedOp hB u_B)) =
    embedOp hB ((ckgGamma z : ℂ) •
      ((adFunc M_B (fun k => ckgFilter ckgFilterConst k z) u_B)ᴴ * A *
        adFunc M_B (fun k => ckgFilter ckgFilterConst k z) u_B)) *
    embedOp Finset.sdiff_subset C
  rw [adFunc_ckgFilter_embedOp hB hMB u_B z, embedOp_conjTranspose, embedOp_smul, Matrix.smul_mul]
  congr 1
  set J := adFunc M_B (fun k => ckgFilter ckgFilterConst k z) u_B
  have hcomm_C : embedOp Finset.sdiff_subset C * embedOp hB J =
      embedOp hB J * embedOp Finset.sdiff_subset C :=
    embedOp_comm_of_disjoint Finset.sdiff_subset hB Finset.disjoint_sdiff.symm C J
  calc embedOp hB Jᴴ * (embedOp hB A * embedOp Finset.sdiff_subset C) * embedOp hB J
      = (embedOp hB Jᴴ * embedOp hB A) * (embedOp Finset.sdiff_subset C * embedOp hB J) := by
        simp only [Matrix.mul_assoc]
    _ = (embedOp hB Jᴴ * embedOp hB A) * (embedOp hB J * embedOp Finset.sdiff_subset C) := by
        rw [hcomm_C]
    _ = (embedOp hB Jᴴ * embedOp hB A * embedOp hB J) * embedOp Finset.sdiff_subset C := by
        simp only [Matrix.mul_assoc]
    _ = embedOp hB (Jᴴ * A * J) * embedOp Finset.sdiff_subset C := by
        rw [embedOp_mul, embedOp_mul]

lemma ckgR_op_embedOp {d q : ℕ} {B Λ : Finset (Site d)} (hB : B ⊆ Λ)
    {M_B : Op d q B} (hMB : M_B.IsHermitian) (u_B : Op d q B) :
    ckgR_op (embedOp hB M_B) (embedOp hB u_B) = embedOp hB (ckgR_op M_B u_B) := by
  unfold ckgR_op
  have h := ckgJumpHeisMap_embedOp_action hB hMB u_B 1 1
  simpa [embedOp_one] using h

lemma ckgHc_op_embedOp (FA : HyperbolicFourierFacts) {d q : ℕ} {B Λ : Finset (Site d)} (hB : B ⊆ Λ)
    {M_B : Op d q B} (hMB : M_B.IsHermitian) (u_B : Op d q B) :
    ckgHc_op (embedOp hB M_B) (embedOp hB u_B) = embedOp hB (ckgHc_op M_B u_B) := by
  unfold ckgHc_op
  rw [ckgR_op_embedOp hB hMB u_B, adFunc_tanh_eq_integral FA (embedOp_isHermitian hB hMB),
    adFunc_tanh_eq_integral FA hMB]
  let embCLM : Op d q B →L[ℂ] Op d q Λ :=
    ({ toFun := embedOp hB
       map_add' := embedOp_add hB
       map_smul' := embedOp_smul hB } : Op d q B →ₗ[ℂ] Op d q Λ).toContinuousLinearMap
  have hcomm := embCLM.integral_comp_comm (ckgHc_integrable_time hMB (ckgR_op M_B u_B))
  change _ = embCLM (∫ t in Set.Ioi (0 : ℝ), _)
  rw [← hcomm]
  congr 1; funext t
  change ((Real.sinh (2 * Real.pi * t))⁻¹ : ℂ) •
      (alphaConj (embedOp hB M_B) (Complex.I * (t : ℂ)) (embedOp hB (ckgR_op M_B u_B)) -
        alphaConj (embedOp hB M_B) (-(Complex.I * (t : ℂ))) (embedOp hB (ckgR_op M_B u_B))) =
    embedOp hB (((Real.sinh (2 * Real.pi * t))⁻¹ : ℂ) •
      (alphaConj M_B (Complex.I * (t : ℂ)) (ckgR_op M_B u_B) -
        alphaConj M_B (-(Complex.I * (t : ℂ))) (ckgR_op M_B u_B)))
  rw [embedOp_smul, alphaConj_embedOp, alphaConj_embedOp]
  congr 1
  rw [sub_eq_add_neg, sub_eq_add_neg, embedOp_add]
  congr 1
  simpa using (embedOp_smul hB (-1 : ℂ) _).symm

/-- `ckgLHeisSite (embedOp hB M_B) (hB hxB)` is supported in `B` whenever `x ∈ B` and `M_B` is Hermitian! -/
theorem superOpSupportedIn_ckgLHeisSite (FA : HyperbolicFourierFacts)
    {d q : ℕ} {B Λ : Finset (Site d)} (hB : B ⊆ Λ)
    {M_B : Op d q B} (hMB : M_B.IsHermitian) {x : Site d} (hxB : x ∈ B) :
    SuperOpSupportedIn B hB (ckgLHeisSite (embedOp hB M_B) (hB hxB)) := by
  refine ⟨ckgLHeisSite M_B hxB, fun A C => ?_⟩
  unfold ckgLHeisSite
  simp only [LinearMap.sum_apply]
  let embL : Op d q B →ₗ[ℂ] Op d q Λ :=
    { toFun := embedOp hB
      map_add' := embedOp_add hB
      map_smul' := embedOp_smul hB }
  change _ = embL (∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
    ckgLHeisCoupling M_B (onSitePauli hxB u) A) * _
  rw [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro u _
  change ckgLHeisCoupling (embedOp hB M_B) (onSitePauli (hB hxB) u)
      (embedOp hB A * embedOp Finset.sdiff_subset C) =
    embedOp hB (ckgLHeisCoupling M_B (onSitePauli hxB u) A) * embedOp Finset.sdiff_subset C
  have hu_emb : onSitePauli (hB hxB) u = embedOp hB (onSitePauli hxB u) := by
    rw [onSitePauli_eq_embedOp (hB hxB) u, onSitePauli_eq_embedOp hxB u,
      ← embedOp_trans (Finset.singleton_subset_iff.mpr hxB) hB]
  rw [hu_emb]
  unfold ckgLHeisCoupling
  simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [ckgHc_op_embedOp FA hB hMB, ckgR_op_embedOp hB hMB,
    ckgJumpHeisMap_embedOp_action hB hMB, embedOp_add, embedOp_add, Matrix.add_mul, Matrix.add_mul]
  congr 1
  · congr 1
    · set H := ckgHc_op M_B (onSitePauli hxB u)
      have hcomm_C : embedOp Finset.sdiff_subset C * embedOp hB H =
          embedOp hB H * embedOp Finset.sdiff_subset C :=
        embedOp_comm_of_disjoint Finset.sdiff_subset hB Finset.disjoint_sdiff.symm C H
      rw [embedOp_smul, Matrix.smul_mul]
      congr 1
      have hsub : embedOp hB (H * A - A * H) = embedOp hB (H * A) - embedOp hB (A * H) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, embedOp_add]
        congr 1; simpa using embedOp_smul hB (-1 : ℂ) (A * H)
      rw [hsub, embedOp_mul, embedOp_mul, Matrix.sub_mul]
      simp only [Matrix.mul_assoc, hcomm_C]
  · set R := ckgR_op M_B (onSitePauli hxB u)
    have hcomm_C : embedOp Finset.sdiff_subset C * embedOp hB R =
        embedOp hB R * embedOp Finset.sdiff_subset C :=
      embedOp_comm_of_disjoint Finset.sdiff_subset hB Finset.disjoint_sdiff.symm C R
    rw [embedOp_smul, Matrix.smul_mul]
    congr 1
    rw [embedOp_add, embedOp_mul, embedOp_mul, Matrix.add_mul]
    simp only [Matrix.mul_assoc, hcomm_C]

end EmbedOpCompatibility

end QuantumThermalization
