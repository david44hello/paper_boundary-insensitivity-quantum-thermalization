-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Core.FactPackages
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Fourier integrals of the hyperbolic tangent and secant

`tanh (a/4) = 4 ∫₀^∞ sin (a t) / sinh (2πt) dt` by the partial fractions of the hyperbolic tangent,
and `sech (a/4) = 2 ∫ cos (a v) / cosh (2πv) dv` by the Beta integral.
-/

public section

namespace QuantumThermalization

open MeasureTheory Filter

/-! ### The transform of the hyperbolic secant -/

private lemma sigmoid_two_mul (t : ℝ) :
    Real.sigmoid (2 * t) = Real.exp (t - Real.log (2 * Real.cosh t)) := by
  have hc : 0 < 2 * Real.cosh t := mul_pos two_pos (Real.cosh_pos t)
  rw [Real.exp_sub, Real.exp_log hc, Real.sigmoid_def, Real.cosh_eq]
  have h1 : Real.exp (-(2 * t)) = Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have hp := Real.exp_pos t
  have hn := Real.exp_pos (-t)
  rw [h1, inv_eq_one_div, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-Real.exp (-t)) * h2

private lemma one_sub_sigmoid_two_mul (t : ℝ) :
    1 - Real.sigmoid (2 * t) = Real.exp (-t - Real.log (2 * Real.cosh t)) := by
  rw [← Real.sigmoid_neg, show -(2 * t) = 2 * -t by ring, sigmoid_two_mul, Real.cosh_neg]

private lemma hasDerivAt_sigmoid_two_mul (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.sigmoid (2 * s))
      (Real.sigmoid (2 * t) * (1 - Real.sigmoid (2 * t)) * 2) t := by
  have hlin : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  exact (Real.hasDerivAt_sigmoid (2 * t)).comp t hlin

private lemma image_sigmoid_two_mul :
    (fun s : ℝ => Real.sigmoid (2 * s)) '' Set.univ = Set.Ioo 0 1 := by
  rw [Set.image_univ, ← Real.range_sigmoid]
  exact (mul_left_surjective₀ (two_ne_zero' ℝ)).range_comp Real.sigmoid

/-- The Beta integrand with `u = ½ + iw/2`, `v = ½ - iw/2`. -/
private noncomputable def betaKernel (w x : ℝ) : ℂ :=
  (x : ℂ) ^ ((1 / 2 + Complex.I * w / 2 : ℂ) - 1) *
    (1 - (x : ℂ)) ^ ((1 / 2 - Complex.I * w / 2 : ℂ) - 1)

private lemma ofReal_exp_cpow (y : ℝ) (s : ℂ) :
    ((Real.exp y : ℝ) : ℂ) ^ s = Complex.exp (y * s) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos y).ne'), ← Complex.ofReal_log
    (Real.exp_pos y).le, Real.log_exp]

private lemma betaKernel_subst (w t : ℝ) :
    |Real.sigmoid (2 * t) * (1 - Real.sigmoid (2 * t)) * 2| •
        betaKernel w (Real.sigmoid (2 * t)) =
      Complex.exp (Complex.I * w * t) * ((1 / Real.cosh t : ℝ) : ℂ) := by
  have hc : 0 < 2 * Real.cosh t := mul_pos two_pos (Real.cosh_pos t)
  have hcne : (Real.cosh t : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos t).ne'
  have hone : (1 : ℂ) - ((Real.sigmoid (2 * t) : ℝ) : ℂ) =
      ((Real.exp (-t - Real.log (2 * Real.cosh t)) : ℝ) : ℂ) := by
    rw [← one_sub_sigmoid_two_mul]; push_cast; ring
  rw [betaKernel, hone, one_sub_sigmoid_two_mul, sigmoid_two_mul, ofReal_exp_cpow, ofReal_exp_cpow,
    abs_of_pos (by positivity), Complex.real_smul]
  have hL : Complex.exp (-(Real.log (2 * Real.cosh t) : ℝ) : ℂ) =
      (((2 * Real.cosh t)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hc]
  set L := Real.log (2 * Real.cosh t) with hLdef
  have key : Complex.exp ((t - L : ℝ) : ℂ) * Complex.exp ((-t - L : ℝ) : ℂ) *
      (Complex.exp (((t - L : ℝ) : ℂ) * ((1 / 2 + Complex.I * w / 2 : ℂ) - 1)) *
        Complex.exp (((-t - L : ℝ) : ℂ) * ((1 / 2 - Complex.I * w / 2 : ℂ) - 1))) =
      Complex.exp (Complex.I * w * t) * Complex.exp (-(L : ℝ) : ℂ) := by
    simp only [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hL] at key
  calc _ = 2 * (Complex.exp ((t - L : ℝ) : ℂ) * Complex.exp ((-t - L : ℝ) : ℂ) *
      (Complex.exp (((t - L : ℝ) : ℂ) * ((1 / 2 + Complex.I * w / 2 : ℂ) - 1)) *
        Complex.exp (((-t - L : ℝ) : ℂ) * ((1 / 2 - Complex.I * w / 2 : ℂ) - 1)))) := by
        push_cast; ring
    _ = _ := by
        rw [key]; push_cast; field_simp

private lemma re_half_add (w : ℝ) : 0 < (1 / 2 + Complex.I * w / 2 : ℂ).re := by simp

private lemma re_half_sub (w : ℝ) : 0 < (1 / 2 - Complex.I * w / 2 : ℂ).re := by simp

private lemma betaKernel_integrableOn (w : ℝ) :
    IntegrableOn (betaKernel w) (Set.Ioo 0 1) := by
  have h := Complex.betaIntegral_convergent (re_half_add w) (re_half_sub w)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h
  exact h

private lemma betaKernel_integral (w : ℝ) :
    ∫ x in Set.Ioo 0 1, betaKernel w x = ((Real.pi / Real.cosh (Real.pi * w / 2) : ℝ) : ℂ) := by
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (re_half_add w) (re_half_sub w)
  have hsum : (1 / 2 + Complex.I * w / 2 : ℂ) + (1 / 2 - Complex.I * w / 2) = 1 := by ring
  have hsub : (1 / 2 - Complex.I * w / 2 : ℂ) = 1 - (1 / 2 + Complex.I * w / 2) := by ring
  rw [hsum, Complex.Gamma_one, one_mul] at h
  have hbeta : ∫ x in Set.Ioo 0 1, betaKernel w x =
      Complex.betaIntegral (1 / 2 + Complex.I * w / 2) (1 / 2 - Complex.I * w / 2) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    rfl
  rw [hbeta, ← h, hsub, Complex.Gamma_mul_Gamma_one_sub]
  have harg : (Real.pi : ℂ) * (1 / 2 + Complex.I * w / 2) =
      (Real.pi * w / 2 : ℂ) * Complex.I + Real.pi / 2 := by ring
  rw [harg, Complex.sin_add_pi_div_two, Complex.cos_mul_I]
  push_cast
  rfl

/-- Fourier transform of the hyperbolic secant: `∫ e^{iωt} sech t dt = π sech(πω/2)`. -/
private theorem fourier_sech (w : ℝ) :
    Integrable (fun t : ℝ => Complex.exp (Complex.I * w * t) * ((1 / Real.cosh t : ℝ) : ℂ)) ∧
      ∫ t : ℝ, Complex.exp (Complex.I * w * t) * ((1 / Real.cosh t : ℝ) : ℂ) =
        ((Real.pi / Real.cosh (Real.pi * w / 2) : ℝ) : ℂ) := by
  have hderiv : ∀ t ∈ (Set.univ : Set ℝ), HasDerivWithinAt (fun s : ℝ => Real.sigmoid (2 * s))
      (Real.sigmoid (2 * t) * (1 - Real.sigmoid (2 * t)) * 2) Set.univ t :=
    fun t _ => (hasDerivAt_sigmoid_two_mul t).hasDerivWithinAt
  have hinj : Set.InjOn (fun s : ℝ => Real.sigmoid (2 * s)) Set.univ := by
    intro a _ b _ hab
    have := Real.sigmoid_injective hab
    linarith
  constructor
  · have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hderiv hinj
      (betaKernel w)).1 (by rw [image_sigmoid_two_mul]; exact betaKernel_integrableOn w)
    rw [integrableOn_univ] at h
    exact h.congr (Eventually.of_forall fun t => betaKernel_subst w t)
  · have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv hinj
      (betaKernel w)
    rw [image_sigmoid_two_mul, betaKernel_integral, setIntegral_univ] at h
    rw [h]
    exact integral_congr_ae (Eventually.of_forall fun t => (betaKernel_subst w t).symm)

/-! ### The velocity transform -/

private theorem sech_fourier (a : ℝ) :
    (Real.cosh (a / 4))⁻¹ =
      2 * ∫ v : ℝ, (Real.cosh (2 * Real.pi * v))⁻¹ * Real.cos (a * v) := by
  have hpi := Real.pi_pos
  obtain ⟨hint, hval⟩ := fourier_sech (a / (2 * Real.pi))
  have hre : ∫ t : ℝ, Real.cos (a / (2 * Real.pi) * t) * (1 / Real.cosh t) =
      Real.pi / Real.cosh (Real.pi * (a / (2 * Real.pi)) / 2) := by
    have h := congrArg Complex.re hval
    rw [Complex.ofReal_re] at h
    rw [← h, ← RCLike.re_eq_complex_re, ← integral_re hint]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have harg : Complex.I * ((a / (2 * Real.pi) : ℝ) : ℂ) * (t : ℂ) =
        ((a / (2 * Real.pi) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simp only [RCLike.re_eq_complex_re]
    rw [harg, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
  have harg : Real.pi * (a / (2 * Real.pi)) / 2 = a / 4 := by field_simp; ring
  rw [harg] at hre
  have hsub : ∫ v : ℝ, (Real.cosh (2 * Real.pi * v))⁻¹ * Real.cos (a * v) =
      |(2 * Real.pi)⁻¹| • ∫ t : ℝ, Real.cos (a / (2 * Real.pi) * t) * (1 / Real.cosh t) := by
    rw [← Measure.integral_comp_mul_left
      (fun t : ℝ => Real.cos (a / (2 * Real.pi) * t) * (1 / Real.cosh t)) (2 * Real.pi)]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    have h1 : a / (2 * Real.pi) * (2 * Real.pi * v) = a * v := by field_simp
    simp only
    rw [h1, one_div, mul_comm]
  rw [hsub, hre, abs_of_pos (by positivity), smul_eq_mul]
  field_simp

/-! ### Partial fractions of the hyperbolic tangent -/

private lemma imaginary_mem_integerComplement {b : ℝ} (hb : b ≠ 0) :
    Complex.I * (b : ℂ) ∈ Complex.integerComplement := by
  rw [Complex.mem_integerComplement_iff]
  rintro ⟨n, hn⟩
  have h := congrArg Complex.im hn
  simp at h
  exact hb h.symm

private lemma hasSum_coth {b : ℝ} (hb : b ≠ 0) :
    HasSum (fun n : ℕ => 2 * b / (b ^ 2 + (n + 1) ^ 2))
      (Real.pi * (Real.cosh (Real.pi * b) / Real.sinh (Real.pi * b)) - 1 / b) := by
  have hz := imaginary_mem_integerComplement hb
  have hsum := (Summable.hasSum (summable_cotTerm hz))
  have hval : ∑' n : ℕ, cotTerm (Complex.I * (b : ℂ)) n =
      Real.pi * Complex.cot (Real.pi * (Complex.I * b)) - 1 / (Complex.I * b) :=
    (cot_series_rep' hz).symm
  rw [hval] at hsum
  have hsinh : Real.sinh (Real.pi * b) ≠ 0 := by
    rw [Ne, Real.sinh_eq_zero]; exact mul_ne_zero Real.pi_ne_zero hb
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  have hsinhC : (Real.sinh (Real.pi * b) : ℂ) ≠ 0 := by exact_mod_cast hsinh
  have hmul := hsum.mul_left Complex.I
  have hterm : (fun n : ℕ => Complex.I * cotTerm (Complex.I * (b : ℂ)) n) =
      fun n : ℕ => ((2 * b / (b ^ 2 + (n + 1) ^ 2) : ℝ) : ℂ) := by
    funext n
    rw [cotTerm_identity hz n]
    have hpos : (0 : ℝ) < b ^ 2 + ((n : ℝ) + 1) ^ 2 := by positivity
    have hne : ((b : ℂ) ^ 2 + ((n : ℂ) + 1) ^ 2) ≠ 0 := by exact_mod_cast hpos.ne'
    have hprod : (Complex.I * (b : ℂ) + ((n : ℂ) + 1)) * (Complex.I * (b : ℂ) - ((n : ℂ) + 1)) =
        -((b : ℂ) ^ 2 + ((n : ℂ) + 1) ^ 2) := by
      linear_combination (b : ℂ) ^ 2 * Complex.I_sq
    rw [hprod]
    push_cast
    field_simp
    linear_combination (-1 : ℂ) * Complex.I_sq
  have hlim : Complex.I * (Real.pi * Complex.cot (Real.pi * (Complex.I * b)) -
        1 / (Complex.I * b)) =
      ((Real.pi * (Real.cosh (Real.pi * b) / Real.sinh (Real.pi * b)) - 1 / b : ℝ) : ℂ) := by
    have harg : (Real.pi : ℂ) * (Complex.I * b) = ((Real.pi * b : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.cot, Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh]
    push_cast
    push_cast at hsinhC
    have hI := Complex.I_ne_zero
    field_simp
  rw [hterm, hlim] at hmul
  exact_mod_cast hmul

private lemma hasSum_tanh {b : ℝ} (hb : b ≠ 0) :
    HasSum (fun k : ℕ => 8 * b / (4 * b ^ 2 + (2 * k + 1) ^ 2))
      (Real.pi * Real.tanh (Real.pi * b)) := by
  have hb2 : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb
  have h1 := hasSum_coth hb
  have h2 := (hasSum_coth hb2).mul_left 2
  set f : ℕ → ℝ := fun n => 2 * (2 * (2 * b) / ((2 * b) ^ 2 + ((n : ℝ) + 1) ^ 2)) with hf
  have hinj_even : Function.Injective (fun k : ℕ => 2 * k) := fun x y h => by
    simpa using h
  have heven : Summable (fun k : ℕ => f (2 * k)) := h2.summable.comp_injective hinj_even
  have hodd_eq : (fun k : ℕ => f (2 * k + 1)) = fun k : ℕ => 2 * b / (b ^ 2 + ((k : ℝ) + 1) ^ 2) := by
    funext k
    have hpos : (0 : ℝ) < b ^ 2 + ((k : ℝ) + 1) ^ 2 := by positivity
    have hpos' : (0 : ℝ) < (2 * b) ^ 2 + (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 2 := by positivity
    simp only [hf]
    rw [← mul_div_assoc, div_eq_div_iff hpos'.ne' hpos.ne']
    push_cast
    ring
  have hodd : HasSum (fun k : ℕ => f (2 * k + 1))
      (Real.pi * (Real.cosh (Real.pi * b) / Real.sinh (Real.pi * b)) - 1 / b) := by
    rw [hodd_eq]; exact h1
  have hsplit := tsum_even_add_odd heven hodd.summable
  rw [h2.tsum_eq, hodd.tsum_eq] at hsplit
  have hsinh : Real.sinh (Real.pi * b) ≠ 0 := by
    rw [Ne, Real.sinh_eq_zero]; exact mul_ne_zero Real.pi_ne_zero hb
  have hcosh : Real.cosh (Real.pi * b) ≠ 0 := (Real.cosh_pos _).ne'
  have hvalue : ∑' k : ℕ, f (2 * k) = Real.pi * Real.tanh (Real.pi * b) := by
    have hdouble : Real.pi * (2 * b) = 2 * (Real.pi * b) := by ring
    rw [hdouble, Real.cosh_two_mul, Real.sinh_two_mul] at hsplit
    rw [Real.tanh_eq_sinh_div_cosh]
    have hid : 2 * (Real.pi * ((Real.cosh (Real.pi * b) ^ 2 + Real.sinh (Real.pi * b) ^ 2) /
          (2 * Real.sinh (Real.pi * b) * Real.cosh (Real.pi * b))) - 1 / (2 * b)) -
        (Real.pi * (Real.cosh (Real.pi * b) / Real.sinh (Real.pi * b)) - 1 / b) =
        Real.pi * (Real.sinh (Real.pi * b) / Real.cosh (Real.pi * b)) := by
      field_simp
      ring
    linarith
  have hfinal := heven.hasSum
  rw [hvalue] at hfinal
  refine hfinal.congr_fun ?_
  intro k
  have hpos : (0 : ℝ) < 4 * b ^ 2 + (2 * (k : ℝ) + 1) ^ 2 := by positivity
  have hpos' : (0 : ℝ) < (2 * b) ^ 2 + (((2 * k : ℕ) : ℝ) + 1) ^ 2 := by positivity
  simp only [hf]
  rw [← mul_div_assoc, div_eq_div_iff hpos.ne' hpos'.ne']
  push_cast
  ring

/-! ### The sine transform of `1 / sinh` -/

private lemma integral_sin_mul_exp (a : ℝ) {β : ℝ} (hβ : 0 < β) :
    ∫ t in Set.Ioi (0 : ℝ), Real.sin (a * t) * Real.exp (-β * t) = a / (a ^ 2 + β ^ 2) := by
  have hre : ((-β : ℝ) + a * Complex.I : ℂ).re < 0 := by simp [hβ]
  have h := integral_exp_mul_complex_Ioi hre 0
  have hint := integrableOn_exp_mul_complex_Ioi hre 0
  have him := congrArg Complex.im h
  rw [← RCLike.im_eq_complex_im, ← integral_im hint] at him
  have hleft : ∫ t in Set.Ioi (0 : ℝ), RCLike.im (Complex.exp (((-β : ℝ) + a * Complex.I : ℂ) * t)) =
      ∫ t in Set.Ioi (0 : ℝ), Real.sin (a * t) * Real.exp (-β * t) := by
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have harg : ((-β : ℝ) + a * Complex.I : ℂ) * (t : ℂ) =
        ((-β * t : ℝ) : ℂ) + ((a * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simp only [RCLike.im_eq_complex_im]
    rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_im, mul_comm]
  rw [hleft] at him
  rw [him]
  have hne : (0 : ℝ) < a ^ 2 + β ^ 2 := by positivity
  have hval : -Complex.exp (((-β : ℝ) + a * Complex.I : ℂ) * ((0 : ℝ) : ℂ)) /
      ((-β : ℝ) + a * Complex.I : ℂ) = ((β / (a ^ 2 + β ^ 2) : ℝ) : ℂ) +
        ((a / (a ^ 2 + β ^ 2) : ℝ) : ℂ) * Complex.I := by
    have hz : ((-β : ℝ) + a * Complex.I : ℂ) ≠ 0 := by
      intro h0; rw [h0] at hre; simp at hre
    have hneC : ((a : ℂ) ^ 2 + (β : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hne.ne'
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, div_eq_iff hz]
    push_cast
    field_simp
    linear_combination (-(a : ℂ) ^ 2) * Complex.I_sq
  rw [hval, RCLike.im_eq_complex_im, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul,
    Complex.I_im, mul_one, zero_add]

private lemma mul_exp_le {β t : ℝ} (hβ : 0 < β) :
    t * Real.exp (-β * t) ≤ (2 / β) * Real.exp (-(β / 2) * t) := by
  have h1 : β / 2 * t ≤ Real.exp (β / 2 * t) := by
    linarith [Real.add_one_le_exp (β / 2 * t)]
  have h2 : Real.exp (-β * t) = Real.exp (-(β / 2) * t) * Real.exp (-(β / 2) * t) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (β / 2 * t) * Real.exp (-(β / 2) * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  have h4 : t = 2 / β * (β / 2 * t) := by field_simp
  calc t * Real.exp (-β * t)
      = 2 / β * ((β / 2 * t) * Real.exp (-(β / 2) * t)) * Real.exp (-(β / 2) * t) := by
        rw [h2]; field_simp
    _ ≤ 2 / β * (Real.exp (β / 2 * t) * Real.exp (-(β / 2) * t)) * Real.exp (-(β / 2) * t) := by
        gcongr
    _ = _ := by rw [h3, mul_one]

private lemma sin_exp_integrable (a : ℝ) {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun t : ℝ => Real.sin (a * t) * Real.exp (-β * t)) (Set.Ioi 0) := by
  refine (integrableOn_exp_mul_Ioi (a := -β) (by linarith) 0).mono'
    (by fun_prop : Measurable _).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_sin_le_one _)

private lemma integral_abs_sin_exp_le (a : ℝ) {β : ℝ} (hβ : 0 < β) :
    ∫ t in Set.Ioi (0 : ℝ), ‖Real.sin (a * t) * Real.exp (-β * t)‖ ≤ 4 * |a| / β ^ 2 := by
  have hhalf : -(β / 2) < 0 := by linarith
  calc ∫ t in Set.Ioi (0 : ℝ), ‖Real.sin (a * t) * Real.exp (-β * t)‖
      ≤ ∫ t in Set.Ioi (0 : ℝ), |a| * (2 / β) * Real.exp (-(β / 2) * t) := by
        refine setIntegral_mono_on (sin_exp_integrable a hβ).norm
          ((integrableOn_exp_mul_Ioi hhalf 0).const_mul _) measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := ht
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have hsin : |Real.sin (a * t)| ≤ |a| * t := by
          calc |Real.sin (a * t)| ≤ |a * t| := Real.abs_sin_le_abs
            _ = |a| * t := by rw [abs_mul, abs_of_pos ht0]
        calc |Real.sin (a * t)| * Real.exp (-β * t) ≤ |a| * t * Real.exp (-β * t) := by gcongr
          _ = |a| * (t * Real.exp (-β * t)) := by ring
          _ ≤ |a| * (2 / β * Real.exp (-(β / 2) * t)) :=
              mul_le_mul_of_nonneg_left (mul_exp_le hβ) (abs_nonneg a)
          _ = _ := by ring
    _ = 4 * |a| / β ^ 2 := by
        rw [integral_const_mul, integral_exp_mul_Ioi hhalf 0]
        simp
        field_simp
        ring

private lemma hasSum_inv_sinh {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ => 2 * Real.exp (-(2 * Real.pi * (2 * k + 1)) * t))
      (1 / Real.sinh (2 * Real.pi * t)) := by
  have hpi := Real.pi_pos
  set x := 2 * Real.pi * t with hx
  have hx0 : 0 < x := by positivity
  have hr1 : Real.exp (-(2 * x)) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hgeo := (hasSum_geometric_of_lt_one (Real.exp_pos (-(2 * x))).le hr1).mul_left
    (2 * Real.exp (-x))
  have hval : 2 * Real.exp (-x) * (1 - Real.exp (-(2 * x)))⁻¹ = 1 / Real.sinh x := by
    have hd : (1 - Real.exp (-(2 * x))) ≠ 0 := by linarith
    have hs : Real.sinh x ≠ 0 := by rw [Ne, Real.sinh_eq_zero]; exact hx0.ne'
    rw [← div_eq_mul_inv, div_eq_div_iff hd hs, Real.sinh_eq]
    have h1 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    have h2 : Real.exp (-(2 * x)) = Real.exp (-x) * Real.exp (-x) := by
      rw [← Real.exp_add]; ring_nf
    rw [h2]
    linear_combination h1
  rw [hval] at hgeo
  refine hgeo.congr_fun fun k => ?_
  rw [← Real.exp_nat_mul, mul_assoc 2 (Real.exp (-x)), ← Real.exp_add]
  congr 2
  rw [hx]; ring

private theorem tanh_fourier (a : ℝ) :
    Real.tanh (a / 4) =
      4 * ∫ t in Set.Ioi (0 : ℝ), Real.sin (a * t) / Real.sinh (2 * Real.pi * t) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hpi := Real.pi_pos
  set β : ℕ → ℝ := fun k => 2 * Real.pi * (2 * k + 1) with hβdef
  have hβ : ∀ k, 0 < β k := fun k => by simp only [hβdef]; positivity
  set F : ℕ → ℝ → ℝ := fun k t => 2 * (Real.sin (a * t) * Real.exp (-β k * t)) with hF
  have hFint : ∀ k, Integrable (F k) (volume.restrict (Set.Ioi 0)) :=
    fun k => (sin_exp_integrable a (hβ k)).const_mul 2
  have hsummable : Summable fun k => ∫ t in Set.Ioi (0 : ℝ), ‖F k t‖ := by
    have hsq : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2 := by
      have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
      exact_mod_cast h
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun t => norm_nonneg _) (fun k => ?_)
      (hsq.mul_left (8 * |a| / (2 * Real.pi) ^ 2))
    have hnorm : ∀ t, ‖F k t‖ = 2 * ‖Real.sin (a * t) * Real.exp (-β k * t)‖ := fun t => by
      simp only [hF]; rw [norm_mul]; norm_num
    simp_rw [hnorm]
    rw [integral_const_mul]
    calc 2 * ∫ t in Set.Ioi (0 : ℝ), ‖Real.sin (a * t) * Real.exp (-β k * t)‖
        ≤ 2 * (4 * |a| / β k ^ 2) := by gcongr; exact integral_abs_sin_exp_le a (hβ k)
      _ = 8 * |a| / (2 * Real.pi) ^ 2 * (1 / (2 * (k : ℝ) + 1) ^ 2) := by
          simp only [hβdef]; field_simp; ring
      _ ≤ 8 * |a| / (2 * Real.pi) ^ 2 * (1 / ((k : ℝ) + 1) ^ 2) := by
          gcongr
          have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          linarith
  have hsum := hasSum_integral_of_summable_integral_norm hFint hsummable
  have hright : ∫ t in Set.Ioi (0 : ℝ), ∑' k, F k t =
      ∫ t in Set.Ioi (0 : ℝ), Real.sin (a * t) / Real.sinh (2 * Real.pi * t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have h := (hasSum_inv_sinh (Set.mem_Ioi.1 ht)).mul_left (Real.sin (a * t))
    have heq : (fun k => F k t) = fun k : ℕ => Real.sin (a * t) *
        (2 * Real.exp (-(2 * Real.pi * (2 * k + 1)) * t)) := by
      funext k; simp only [hF, hβdef]; ring
    change ∑' k, F k t = _
    rw [heq, h.tsum_eq, mul_one_div]
  have hterm : (fun k => ∫ t in Set.Ioi (0 : ℝ), F k t) = fun k => 2 * (a / (a ^ 2 + β k ^ 2)) := by
    funext k
    simp only [hF]
    rw [integral_const_mul, integral_sin_mul_exp a (hβ k)]
  rw [hright, hterm] at hsum
  have hb : a / (4 * Real.pi) ≠ 0 := div_ne_zero ha (by positivity)
  have htanh := (hasSum_tanh hb).mul_left (1 / (4 * Real.pi))
  have harg : Real.pi * (a / (4 * Real.pi)) = a / 4 := by field_simp
  rw [harg] at htanh
  have heq : (fun k : ℕ => 1 / (4 * Real.pi) *
      (8 * (a / (4 * Real.pi)) / (4 * (a / (4 * Real.pi)) ^ 2 + (2 * (k : ℝ) + 1) ^ 2))) =
      fun k => 2 * (a / (a ^ 2 + β k ^ 2)) := by
    funext k
    simp only [hβdef]
    have h1 : (0 : ℝ) < a ^ 2 + (2 * Real.pi * (2 * (k : ℝ) + 1)) ^ 2 := by positivity
    have h2 : (0 : ℝ) < 4 * (a / (4 * Real.pi)) ^ 2 + (2 * (k : ℝ) + 1) ^ 2 := by positivity
    field_simp
    ring
  rw [heq] at htanh
  have huniq := hsum.unique htanh
  rw [huniq]
  field_simp

/-- Both classical Fourier integrals hold. -/
theorem classicalFourierInputs_proved : HyperbolicFourierFacts where
  tanh_fourier_integral := tanh_fourier
  sech_fourier_integral := sech_fourier

end QuantumThermalization
