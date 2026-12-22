-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential decay of a Fourier transform on the plane

A function `Θ` of two complex variables that is continuous, separately differentiable and bounded
on the closed strips `|Im z| ≤ 1/4`, `|Im w| ≤ 1/4` is, on the real plane, the Fourier integral of
`(1 + a²)(1 + c²) F(t, u)` with a continuous function `F` that decays like
`exp (-|t|/4 - |u|/4)`. The constant is the bound of `Θ`.

1. Shift of the line of integration in one variable.
2. The same in two variables, by Fubini.
3. The Fourier transform of `Θ(a,c) / ((1 + a²)(1 + c²))`: continuity and decay.
4. Fourier inversion on `ℝ × ℝ`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace QuantumThermalization

/-- The closed strip `|Im z| ≤ 1/4`. -/
def kernelStrip : Set ℂ := {z | |z.im| ≤ 1 / 4}

/-! ### Step 1: one variable -/

private lemma shift_mem {η : ℝ} (hη : |η| ≤ 1 / 4) (x : ℝ) :
    (x + η * Complex.I : ℂ) ∈ kernelStrip := by
  simpa [kernelStrip] using hη

private lemma real_mem (x : ℝ) : (x : ℂ) ∈ kernelStrip := by
  simp [kernelStrip]

private lemma shift_re (x η : ℝ) : (x + η * Complex.I : ℂ).re = x := by simp

private lemma shift_im (x η : ℝ) : (x + η * Complex.I : ℂ).im = η := by simp

private lemma continuous_shift {f : ℂ → ℂ} {η : ℝ} (hη : |η| ≤ 1 / 4)
    (hf : ContinuousOn f kernelStrip) : Continuous fun x : ℝ => f (x + η * Complex.I) :=
  continuousOn_univ.mp (hf.comp (by fun_prop) fun x _ => shift_mem hη x)

private lemma integrable_shift {f : ℂ → ℂ} {K η : ℝ} (hη : |η| ≤ 1 / 4)
    (hf : ContinuousOn f kernelStrip)
    (hK : ∀ z ∈ kernelStrip, ‖f z‖ ≤ K * (1 + z.re ^ 2)⁻¹) :
    Integrable fun x : ℝ => f (x + η * Complex.I) := by
  refine (integrable_inv_one_add_sq.const_mul K).mono'
    (continuous_shift hη hf).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  simpa [shift_re] using hK _ (shift_mem hη x)

private lemma rect_diff {f : ℂ → ℂ} {K η R : ℝ} (hη : |η| ≤ 1 / 4)
    (hf : DifferentiableOn ℂ f kernelStrip)
    (hK : ∀ z ∈ kernelStrip, ‖f z‖ ≤ K * (1 + z.re ^ 2)⁻¹) :
    ‖(∫ x : ℝ in (-R)..R, f x) - ∫ x : ℝ in (-R)..R, f (x + η * Complex.I)‖ ≤
      2 * (K * (1 + R ^ 2)⁻¹ * |η|) := by
  have hsub : ∀ y ∈ Set.uIcc 0 η, |y| ≤ 1 / 4 := fun y hy => by
    refine le_trans ?_ hη
    simpa using Set.abs_sub_left_of_mem_uIcc hy
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    f (⟨-R, 0⟩ : ℂ) (⟨R, η⟩ : ℂ) (hf.mono (by
      intro w hw
      rw [Complex.mem_reProdIm] at hw
      exact hsub _ hw.2))
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hrect
  have hvert : ∀ r : ℝ, r ^ 2 = R ^ 2 →
      ‖∫ y : ℝ in (0 : ℝ)..η, f (r + y * Complex.I)‖ ≤ K * (1 + R ^ 2)⁻¹ * |η| := by
    intro r hr
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := η)
      (f := fun y : ℝ => f (r + y * Complex.I)) (C := K * (1 + R ^ 2)⁻¹) (fun y hy => by
        have := hK _ (shift_mem (hsub y (Set.uIoc_subset_uIcc hy)) r)
        rwa [shift_re, hr] at this)
    simpa using this
  have h1 := hvert R rfl
  have h2 := hvert (-R) (by ring)
  set V1 := ∫ y : ℝ in (0 : ℝ)..η, f (R + y * Complex.I)
  set V2 := ∫ y : ℝ in (0 : ℝ)..η, f ((-R : ℝ) + y * Complex.I)
  have hkey : (∫ x : ℝ in (-R)..R, f x) - ∫ x : ℝ in (-R)..R, f (x + η * Complex.I) =
      Complex.I * V2 - Complex.I * V1 := by
    simp only [smul_eq_mul] at hrect
    linear_combination hrect
  rw [hkey]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul]
  linarith

private lemma integral_shift {f : ℂ → ℂ} {K η : ℝ} (hη : |η| ≤ 1 / 4)
    (hf : DifferentiableOn ℂ f kernelStrip)
    (hK : ∀ z ∈ kernelStrip, ‖f z‖ ≤ K * (1 + z.re ^ 2)⁻¹) :
    ∫ x : ℝ, f x = ∫ x : ℝ, f (x + η * Complex.I) := by
  have hi0 : Integrable fun x : ℝ => f x := by
    simpa using integrable_shift (η := 0) (by simp) hf.continuousOn hK
  have hi1 := integrable_shift hη hf.continuousOn hK
  have l0 := intervalIntegral_tendsto_integral hi0 tendsto_neg_atTop_atBot tendsto_id
  have l1 := intervalIntegral_tendsto_integral hi1 tendsto_neg_atTop_atBot tendsto_id
  have hz : Tendsto (fun R : ℝ => 2 * (K * (1 + R ^ 2)⁻¹ * |η|)) atTop (𝓝 0) := by
    have h : Tendsto (fun R : ℝ => (1 + R ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero))
    simpa using ((h.const_mul K).mul_const |η|).const_mul 2
  exact sub_eq_zero.mp (tendsto_nhds_unique (l0.sub l1)
    (squeeze_zero_norm (fun R => rect_diff hη hf hK) hz))

/-! ### Step 2: two variables -/

/-- Continuity, separate differentiability on the product of the strips. -/
structure KernelStripDifferentiable (H : ℂ → ℂ → ℂ) : Prop where
  cont : ContinuousOn (fun p : ℂ × ℂ => H p.1 p.2) (kernelStrip ×ˢ kernelStrip)
  left : ∀ w ∈ kernelStrip, DifferentiableOn ℂ (fun z => H z w) kernelStrip
  right : ∀ z ∈ kernelStrip, DifferentiableOn ℂ (fun w => H z w) kernelStrip

/-- Decay like `K (1 + (Re z)²)⁻¹ (1 + (Re w)²)⁻¹` on the product of the strips. -/
private def StripDecay (H : ℂ → ℂ → ℂ) (K : ℝ) : Prop :=
  ∀ z ∈ kernelStrip, ∀ w ∈ kernelStrip,
    ‖H z w‖ ≤ K * ((1 + z.re ^ 2)⁻¹ * (1 + w.re ^ 2)⁻¹)

private lemma integrable_weight :
    Integrable fun p : ℝ × ℝ => (1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹ :=
  integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq

private lemma integral_weight :
    ∫ p : ℝ × ℝ, (1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹ = Real.pi * Real.pi := by
  have h := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun x : ℝ => (1 + x ^ 2)⁻¹) (fun x : ℝ => (1 + x ^ 2)⁻¹)
  rw [integral_univ_inv_one_add_sq] at h
  exact h

private lemma continuous_shift2 {H : ℂ → ℂ → ℂ} (hH : KernelStripDifferentiable H) {η₁ η₂ : ℝ}
    (h₁ : |η₁| ≤ 1 / 4) (h₂ : |η₂| ≤ 1 / 4) :
    Continuous fun p : ℝ × ℝ => H (p.1 + η₁ * Complex.I) (p.2 + η₂ * Complex.I) :=
  continuousOn_univ.mp (hH.cont.comp
    (f := fun p : ℝ × ℝ => ((p.1 + η₁ * Complex.I : ℂ), (p.2 + η₂ * Complex.I : ℂ)))
    (by fun_prop) fun p _ => ⟨shift_mem h₁ p.1, shift_mem h₂ p.2⟩)

private lemma integrable_shift2 {H : ℂ → ℂ → ℂ} {K : ℝ} (hH : KernelStripDifferentiable H)
    (hK : StripDecay H K) {η₁ η₂ : ℝ} (h₁ : |η₁| ≤ 1 / 4) (h₂ : |η₂| ≤ 1 / 4) :
    Integrable fun p : ℝ × ℝ => H (p.1 + η₁ * Complex.I) (p.2 + η₂ * Complex.I) := by
  refine (integrable_weight.const_mul K).mono'
    (continuous_shift2 hH h₁ h₂).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  simpa [shift_re] using hK _ (shift_mem h₁ p.1) _ (shift_mem h₂ p.2)

private lemma integral_shift2 {H : ℂ → ℂ → ℂ} {K : ℝ} (hH : KernelStripDifferentiable H)
    (hK : StripDecay H K) {η₁ η₂ : ℝ} (h₁ : |η₁| ≤ 1 / 4) (h₂ : |η₂| ≤ 1 / 4) :
    ∫ p : ℝ × ℝ, H p.1 p.2 =
      ∫ p : ℝ × ℝ, H (p.1 + η₁ * Complex.I) (p.2 + η₂ * Complex.I) := by
  have i0 : Integrable fun p : ℝ × ℝ => H p.1 p.2 := by
    simpa using integrable_shift2 hH hK (η₁ := 0) (η₂ := 0) (by simp) (by simp)
  have i1 : Integrable fun p : ℝ × ℝ => H (p.1 + η₁ * Complex.I) p.2 := by
    simpa using integrable_shift2 hH hK (η₂ := 0) h₁ (by simp)
  have i2 := integrable_shift2 hH hK h₁ h₂
  calc ∫ p : ℝ × ℝ, H p.1 p.2
      = ∫ cc : ℝ, ∫ aa : ℝ, H aa cc := integral_prod_symm _ i0
    _ = ∫ cc : ℝ, ∫ aa : ℝ, H (aa + η₁ * Complex.I) cc := by
        refine integral_congr_ae (Eventually.of_forall fun cc => ?_)
        refine integral_shift (K := K * (1 + cc ^ 2)⁻¹) h₁ (hH.left _ (real_mem cc))
          fun z hz => ?_
        have := hK z hz _ (real_mem cc)
        rw [Complex.ofReal_re] at this
        linarith
    _ = ∫ p : ℝ × ℝ, H (p.1 + η₁ * Complex.I) p.2 := (integral_prod_symm _ i1).symm
    _ = ∫ aa : ℝ, ∫ cc : ℝ, H (aa + η₁ * Complex.I) cc := integral_prod _ i1
    _ = ∫ aa : ℝ, ∫ cc : ℝ, H (aa + η₁ * Complex.I) (cc + η₂ * Complex.I) := by
        refine integral_congr_ae (Eventually.of_forall fun aa => ?_)
        refine integral_shift (K := K * (1 + aa ^ 2)⁻¹) h₂ (hH.right _ (shift_mem h₁ aa))
          fun w hw => ?_
        have := hK _ (shift_mem h₁ aa) w hw
        rw [shift_re] at this
        linarith
    _ = _ := (integral_prod _ i2).symm

/-! ### Step 3: the Fourier transform -/

private lemma weight_lower {z : ℂ} (hz : z ∈ kernelStrip) :
    (1 + z.re ^ 2) / 2 ≤ ‖1 + z ^ 2‖ := by
  have h1 : |z.im| ≤ 1 / 4 := hz
  have h2 : z.im ^ 2 ≤ 1 / 16 := by
    rw [← sq_abs]; nlinarith [abs_nonneg z.im]
  have h3 : (1 + z ^ 2).re = 1 + z.re ^ 2 - z.im ^ 2 := by
    simp [sq]; ring
  have h4 := Complex.re_le_norm (1 + z ^ 2)
  rw [h3] at h4
  nlinarith [sq_nonneg z.re]

private lemma weight_ne {z : ℂ} (hz : z ∈ kernelStrip) : 1 + z ^ 2 ≠ 0 := by
  intro h
  have := weight_lower hz
  rw [h, norm_zero] at this
  nlinarith [sq_nonneg z.re]

private lemma weight_inv {z : ℂ} (hz : z ∈ kernelStrip) :
    ‖(1 + z ^ 2)⁻¹‖ ≤ 2 * (1 + z.re ^ 2)⁻¹ := by
  rw [norm_inv]
  have h0 : 0 < (1 + z.re ^ 2) / 2 := by positivity
  refine (inv_anti₀ h0 (weight_lower hz)).trans (le_of_eq ?_)
  rw [inv_div, div_eq_mul_inv]

/-- The integrand of the Fourier transform. -/
private noncomputable def fourierIntegrand (Θ : ℂ → ℂ → ℂ) (t u : ℝ) (z w : ℂ) : ℂ :=
  Θ z w * (1 + z ^ 2)⁻¹ * (1 + w ^ 2)⁻¹ * Complex.exp (-Complex.I * (t * z + u * w))

private lemma norm_character (t u : ℝ) (z w : ℂ) :
    ‖Complex.exp (-Complex.I * (t * z + u * w))‖ = Real.exp (t * z.im + u * w.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp

private lemma integrand_kernelStripDifferentiable {Θ : ℂ → ℂ → ℂ} (hΘ : KernelStripDifferentiable Θ)
    (t u : ℝ) : KernelStripDifferentiable (fourierIntegrand Θ t u) where
  cont := by
    unfold fourierIntegrand
    refine ((hΘ.cont.mul (ContinuousOn.inv₀ (by fun_prop) fun p hp => weight_ne hp.1)).mul
      (ContinuousOn.inv₀ (by fun_prop) fun p hp => weight_ne hp.2)).mul (by fun_prop)
  left := fun w hw => by
    unfold fourierIntegrand
    exact (((hΘ.left w hw).mul (DifferentiableOn.inv (by fun_prop) fun z hz => weight_ne hz)).mul
      (differentiableOn_const _)).mul (by fun_prop)
  right := fun z hz => by
    unfold fourierIntegrand
    exact (((hΘ.right z hz).mul (differentiableOn_const _)).mul
      (DifferentiableOn.inv (by fun_prop) fun w hw => weight_ne hw)).mul (by fun_prop)

private lemma integrand_norm {Θ : ℂ → ℂ → ℂ} {M : ℝ}
    (hM : ∀ z ∈ kernelStrip, ∀ w ∈ kernelStrip, ‖Θ z w‖ ≤ M) (t u : ℝ)
    {z w : ℂ} (hz : z ∈ kernelStrip) (hw : w ∈ kernelStrip) :
    ‖fourierIntegrand Θ t u z w‖ ≤
      4 * M * Real.exp (t * z.im + u * w.im) * ((1 + z.re ^ 2)⁻¹ * (1 + w.re ^ 2)⁻¹) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z hz w hw)
  rw [fourierIntegrand, norm_mul, norm_mul, norm_mul, norm_character]
  have h1 := mul_le_mul (mul_le_mul (hM z hz w hw) (weight_inv hz) (norm_nonneg _) hM0)
    (weight_inv hw) (norm_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans (le_of_eq ?_)
  ring

private lemma integrand_decay {Θ : ℂ → ℂ → ℂ} {M : ℝ}
    (hM : ∀ z ∈ kernelStrip, ∀ w ∈ kernelStrip, ‖Θ z w‖ ≤ M) (t u : ℝ) :
    StripDecay (fourierIntegrand Θ t u) (4 * M * Real.exp (|t| + |u|)) := by
  intro z hz w hw
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z hz w hw)
  refine (integrand_norm hM t u hz hw).trans ?_
  have hz' : |z.im| ≤ 1 / 4 := hz
  have hw' : |w.im| ≤ 1 / 4 := hw
  have h1 : t * z.im ≤ |t| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; nlinarith [abs_nonneg t]
  have h2 : u * w.im ≤ |u| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; nlinarith [abs_nonneg u]
  gcongr

/-- The density: the Fourier transform of `Θ(a,c) / ((1 + a²)(1 + c²))`. -/
private noncomputable def fourierDensity (Θ : ℂ → ℂ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ((2 * Real.pi) ^ 2 : ℂ)⁻¹ * ∫ q : ℝ × ℝ, fourierIntegrand Θ p.1 p.2 q.1 q.2

private lemma exists_shift (t : ℝ) : ∃ η : ℝ, |η| ≤ 1 / 4 ∧ t * η = -(|t| / 4) := by
  rcases le_total 0 t with ht | ht
  · exact ⟨-(1 / 4), by norm_num [abs_of_nonneg], by rw [abs_of_nonneg ht]; ring⟩
  · exact ⟨1 / 4, by norm_num [abs_of_nonneg], by rw [abs_of_nonpos ht]; ring⟩

private lemma fourierDensity_bound {Θ : ℂ → ℂ → ℂ} {M : ℝ} (hΘ : KernelStripDifferentiable Θ)
    (hM : ∀ z ∈ kernelStrip, ∀ w ∈ kernelStrip, ‖Θ z w‖ ≤ M) (p : ℝ × ℝ) :
    ‖fourierDensity Θ p‖ ≤ M * Real.exp (-(|p.1| / 4)) * Real.exp (-(|p.2| / 4)) := by
  obtain ⟨η₁, h₁, e₁⟩ := exists_shift p.1
  obtain ⟨η₂, h₂, e₂⟩ := exists_shift p.2
  rw [fourierDensity, integral_shift2 (integrand_kernelStripDifferentiable hΘ p.1 p.2)
    (integrand_decay hM p.1 p.2) h₁ h₂, norm_mul]
  set E := Real.exp (-(|p.1| / 4)) * Real.exp (-(|p.2| / 4)) with hE
  have hb : ‖∫ q : ℝ × ℝ, fourierIntegrand Θ p.1 p.2 (q.1 + η₁ * Complex.I)
      (q.2 + η₂ * Complex.I)‖ ≤ 4 * M * E * (Real.pi * Real.pi) := by
    rw [← integral_weight, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (integrable_weight.const_mul _)
      (Eventually.of_forall fun q => ?_)
    have := integrand_norm hM p.1 p.2 (shift_mem h₁ q.1) (shift_mem h₂ q.2)
    rw [shift_re, shift_re, shift_im, shift_im, e₁, e₂, Real.exp_add] at this
    exact this
  have hn : ‖((2 * Real.pi) ^ 2 : ℂ)⁻¹‖ = ((2 * Real.pi) ^ 2)⁻¹ := by
    rw [norm_inv, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    simp
  rw [hn, mul_assoc M]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans (le_of_eq ?_)
  have := Real.pi_ne_zero
  field_simp
  ring

private lemma fourierDensity_continuous {Θ : ℂ → ℂ → ℂ} {M : ℝ} (hΘ : KernelStripDifferentiable Θ)
    (hM : ∀ z ∈ kernelStrip, ∀ w ∈ kernelStrip, ‖Θ z w‖ ≤ M) :
    Continuous (fourierDensity Θ) := by
  unfold fourierDensity
  refine continuous_const.mul (continuous_of_dominated (fun p => ?_) (fun p => ?_)
    (integrable_weight.const_mul (4 * M)) (Eventually.of_forall fun q => ?_))
  · have := continuous_shift2 (integrand_kernelStripDifferentiable hΘ p.1 p.2)
      (η₁ := 0) (η₂ := 0) (by simp) (by simp)
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
    exact this.aestronglyMeasurable
  · refine Eventually.of_forall fun q => ?_
    have := integrand_norm hM p.1 p.2 (real_mem q.1) (real_mem q.2)
    simpa using this
  · unfold fourierIntegrand
    fun_prop

/-! ### Step 4: inversion -/

/-- The Fourier transform on the plane with the kernel `exp (-i (t a + u c))`. -/
private noncomputable def planeFourier (g : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ∫ q : ℝ × ℝ, g q * Complex.exp (-Complex.I * (p.1 * q.1 + p.2 * q.2))

private lemma integral_ofLp (h : ℝ × ℝ → ℂ) :
    ∫ v : WithLp 2 (ℝ × ℝ), h (WithLp.ofLp v) = ∫ p : ℝ × ℝ, h p :=
  (WithLp.volume_preserving_ofLp ℝ ℝ).integral_comp
    (MeasurableEquiv.toLp 2 (ℝ × ℝ)).symm.measurableEmbedding h

open FourierTransform RealInnerProductSpace in
private lemma fourier_ofLp (g : ℝ × ℝ → ℂ) (w : WithLp 2 (ℝ × ℝ)) :
    𝓕 (fun v : WithLp 2 (ℝ × ℝ) => g (WithLp.ofLp v)) w =
      planeFourier g ((2 * Real.pi) • WithLp.ofLp w) := by
  rw [Real.fourier_eq, planeFourier, ← integral_ofLp]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [WithLp.prod_inner_apply, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul,
    Prod.smul_fst, Prod.smul_snd]
  rw [mul_comm]
  congr 2
  simp
  ring

open FourierTransform RealInnerProductSpace in
private lemma inversion_plane {g : ℝ × ℝ → ℂ} (hc : Continuous g) (hi : Integrable g)
    (hF : Integrable (planeFourier g)) (v : ℝ × ℝ) :
    g v = ((2 * Real.pi) ^ 2 : ℂ)⁻¹ * ∫ p : ℝ × ℝ,
      planeFourier g p * Complex.exp (Complex.I * (p.1 * v.1 + p.2 * v.2)) := by
  have h2pi : 2 * Real.pi ≠ 0 := by positivity
  have hhaar : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  set f : WithLp 2 (ℝ × ℝ) → ℂ := fun x => g (WithLp.ofLp x) with hf
  have hmp := WithLp.volume_preserving_ofLp ℝ ℝ
  have hme : MeasurableEmbedding (WithLp.ofLp : WithLp 2 (ℝ × ℝ) → ℝ × ℝ) :=
    (MeasurableEquiv.toLp 2 (ℝ × ℝ)).symm.measurableEmbedding
  have hfc : Continuous f := hc.comp (WithLp.prod_continuous_ofLp 2 ℝ ℝ)
  have hfi : Integrable f := (hmp.integrable_comp_emb hme).mpr hi
  have hfF : Integrable (𝓕 f) := by
    have h1 : Integrable fun p : ℝ × ℝ => planeFourier g ((2 * Real.pi) • p) :=
      hF.comp_smul h2pi
    have h2 := (hmp.integrable_comp_emb hme).mpr h1
    refine h2.congr (Eventually.of_forall fun w => ?_)
    exact (fourier_ofLp g w).symm
  have hinv := congrFun (hfc.fourierInv_fourier_eq hfi hfF) (WithLp.toLp 2 v)
  rw [Real.fourierInv_eq] at hinv
  have hstep : ∫ w : WithLp 2 (ℝ × ℝ), 𝐞 ⟪w, WithLp.toLp 2 v⟫ • 𝓕 f w =
      ∫ p : ℝ × ℝ, (fun r : ℝ × ℝ => planeFourier g r *
        Complex.exp (Complex.I * (r.1 * v.1 + r.2 * v.2))) ((2 * Real.pi) • p) := by
    rw [← integral_ofLp]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [hf, fourier_ofLp, WithLp.prod_inner_apply, Circle.smul_def,
      Real.fourierChar_apply, smul_eq_mul, Prod.smul_fst, Prod.smul_snd]
    rw [mul_comm]
    congr 2
    simp
    ring
  rw [hstep, Measure.integral_comp_smul volume (fun r : ℝ × ℝ => planeFourier g r *
    Complex.exp (Complex.I * (r.1 * v.1 + r.2 * v.2)))] at hinv
  rw [show g v = f (WithLp.toLp 2 v) from rfl, ← hinv]
  simp [Module.finrank_prod, abs_of_pos Real.pi_pos]

private lemma integrable_exp_abs : Integrable fun t : ℝ => Real.exp (-(|t| / 4)) := by
  refine (integrable_inv_one_add_sq.const_mul 32).mono' (by fun_prop)
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, ← div_eq_mul_inv,
    inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
  have h := Real.quadratic_le_exp_of_nonneg (x := |t| / 4) (by positivity)
  have h2 := sq_abs t
  nlinarith [abs_nonneg t]

/-- A function that is continuous, separately differentiable and bounded by `M` on the product of
the strips `|Im z| ≤ 1/4` has a Fourier representation on the real plane with the weight
`(1 + a²)(1 + c²)` and a continuous density of size `M exp (-|t|/4 - |u|/4)`. -/
theorem exists_fourier_density {Θ : ℂ → ℂ → ℂ} {M : ℝ} (hΘ : KernelStripDifferentiable Θ)
    (hM : ∀ z ∈ kernelStrip, ∀ w ∈ kernelStrip, ‖Θ z w‖ ≤ M) :
    ∃ F : ℝ × ℝ → ℂ, Continuous F ∧
      (∀ p, ‖F p‖ ≤ M * Real.exp (-(|p.1| / 4)) * Real.exp (-(|p.2| / 4))) ∧
      ∀ a c : ℝ, Θ a c = ∫ p : ℝ × ℝ, F p * (((1 + a ^ 2) * (1 + c ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((p.1 * a + p.2 * c : ℝ) : ℂ)) := by
  refine ⟨fourierDensity Θ, fourierDensity_continuous hΘ hM, fourierDensity_bound hΘ hM,
    fun a c => ?_⟩
  set g : ℝ × ℝ → ℂ := fun q => Θ q.1 q.2 * (1 + (q.1 : ℂ) ^ 2)⁻¹ * (1 + (q.2 : ℂ) ^ 2)⁻¹ with hg
  have hzero : ∀ q : ℝ × ℝ, g q = fourierIntegrand Θ 0 0 q.1 q.2 := fun q => by
    simp [hg, fourierIntegrand]
  have h0 := integrand_kernelStripDifferentiable hΘ 0 0
  have hgc : Continuous g := by
    have := continuous_shift2 h0 (η₁ := 0) (η₂ := 0) (by simp) (by simp)
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
    exact this.congr fun q => (hzero q).symm
  have hgi : Integrable g := by
    have := integrable_shift2 h0 (integrand_decay hM 0 0) (η₁ := 0) (η₂ := 0) (by simp) (by simp)
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
    exact this.congr (Eventually.of_forall fun q => (hzero q).symm)
  have hpi : ((2 * Real.pi) ^ 2 : ℂ) ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact pow_ne_zero _ (mul_ne_zero two_ne_zero this)
  have hden : ∀ p, planeFourier g p = ((2 * Real.pi) ^ 2 : ℂ) * fourierDensity Θ p := fun p => by
    rw [fourierDensity, mul_inv_cancel_left₀ hpi]
    rfl
  have hFi : Integrable (planeFourier g) := by
    have hint : Integrable (fourierDensity Θ) := by
      refine ((integrable_exp_abs.mul_prod integrable_exp_abs).const_mul M).mono'
        (fourierDensity_continuous hΘ hM).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
      simpa [mul_assoc] using fourierDensity_bound hΘ hM p
    exact (hint.const_mul _).congr (Eventually.of_forall fun p => (hden p).symm)
  have hinv := inversion_plane hgc hgi hFi (a, c)
  have hwa := weight_ne (real_mem a)
  have hwc := weight_ne (real_mem c)
  have hΘg : Θ a c = ((1 + (a : ℂ) ^ 2) * (1 + (c : ℂ) ^ 2)) * g (a, c) := by
    simp only [hg]
    field_simp
  rw [hΘg, hinv, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [hden]
  push_cast
  field_simp

end QuantumThermalization
