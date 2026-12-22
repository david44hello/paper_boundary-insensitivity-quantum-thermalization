-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The functions `ϑ` and `F±` in the strip, and their divided differences

`ϑ(u) = u / (2 sinh (u/2))`, `F₊(z) = z coth (z/2)`, `F₋(z) = z tanh (z/2)`. They are used here
only through the relations
`ϑ(u) (e^u - 1) = u e^{u/2}` and `F_σ(z) (e^z - σ) = z (e^z + σ)`, `σ = ± 1`.

1. A function that is continuous on the strip `|Im z| ≤ 1` and bounded for `|Re z| ≥ 1` is bounded.
2. Existence of `ϑ` and `F_σ` as holomorphic functions with bounded `ϑ` and bounded `F_σ'`.
3. The divided difference `(F(q) - F(p)) / (q - p)` of a holomorphic function: joint continuity,
   separate holomorphy, bound by the bound of the derivative.
-/

@[expose] public section

open Filter Topology

namespace QuantumThermalization

/-- The open strip `|Im z| < 1`. -/
def kernelNhd : Set ℂ := {z | |z.im| < 1}

private def wideStrip : Set ℂ := {z | |z.im| < 3}

lemma isOpen_kernelNhd : IsOpen kernelNhd :=
  isOpen_lt (by fun_prop) continuous_const

private lemma isOpen_wideStrip : IsOpen wideStrip :=
  isOpen_lt (by fun_prop) continuous_const

lemma convex_kernelNhd : Convex ℝ kernelNhd := by
  have h : kernelNhd = Complex.imLm ⁻¹' Set.Ioo (-1 : ℝ) 1 := by
    ext z
    simp [kernelNhd, abs_lt]
  rw [h]
  exact (convex_Ioo _ _).linear_preimage _

/-! ### Step 1: boundedness from the tails -/

private lemma bounded_of_tail {f : ℂ → ℂ} {B : ℝ} (hf : ContinuousOn f wideStrip)
    (hB : ∀ z : ℂ, |z.im| < 1 → 1 ≤ |z.re| → ‖f z‖ ≤ B) :
    ∃ B' : ℝ, 0 ≤ B' ∧ ∀ z ∈ kernelNhd, ‖f z‖ ≤ B' := by
  have hK : IsCompact (Set.Icc (-1 : ℝ) 1 ×ℂ Set.Icc (-1 : ℝ) 1) :=
    isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn (hf.mono (by
    intro z hz
    rw [Complex.mem_reProdIm] at hz
    have := abs_le.mpr hz.2
    change |z.im| < 3
    linarith))
  refine ⟨max 0 (max B B₁), le_max_left _ _, fun z hz => ?_⟩
  have hz' : |z.im| < 1 := hz
  rcases le_total 1 |z.re| with h | h
  · exact (hB z hz' h).trans ((le_max_left _ _).trans (le_max_right _ _))
  · refine (hB₁ z ?_).trans ((le_max_right _ _).trans (le_max_right _ _))
    rw [Complex.mem_reProdIm]
    exact ⟨abs_le.mp h, abs_le.mp hz'.le⟩

private lemma norm_le_re_add_one {z : ℂ} (hz : |z.im| < 1) : ‖z‖ ≤ |z.re| + 1 :=
  (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)

/-! ### Step 2: the functions -/

private lemma exp_ne_one {z : ℂ} (hz : z ∈ wideStrip) (h0 : z ≠ 0) : Complex.exp z ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  have him : z.im = n * (2 * Real.pi) := by rw [hn]; simp
  have hz' : |z.im| < 3 := hz
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact h0 (by simpa using hn)
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
  rw [him, abs_mul, abs_of_pos Real.two_pi_pos] at hz'
  nlinarith [Real.pi_gt_three]

private lemma exp_ne_neg_one {z : ℂ} (hz : z ∈ wideStrip) : Complex.exp z ≠ -1 := by
  intro h
  rw [← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have him : z.im = (2 * n + 1 : ℤ) * Real.pi := by
    rw [hn]; simp; ring
  have hz' : |z.im| < 3 := hz
  have h1 : (1 : ℝ) ≤ |((2 * n + 1 : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (by omega)
  rw [him, abs_mul, abs_of_pos Real.pi_pos] at hz'
  nlinarith [Real.pi_gt_three]

/-- `(e^z - 1) / z`. -/
private noncomputable def expQuot : ℂ → ℂ := dslope Complex.exp 0

private lemma expQuot_mul (z : ℂ) : expQuot z * z = Complex.exp z - 1 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [expQuot, dslope_of_ne _ hz, slope_def_field]
    simp [hz]

private lemma expQuot_zero : expQuot 0 = 1 := by simp [expQuot]

private lemma expQuot_ne {z : ℂ} (hz : z ∈ wideStrip) : expQuot z ≠ 0 := by
  rcases eq_or_ne z 0 with rfl | h0
  · rw [expQuot_zero]; exact one_ne_zero
  · intro h
    have := expQuot_mul z
    rw [h, zero_mul] at this
    exact exp_ne_one hz h0 (sub_eq_zero.mp this.symm)

private lemma expQuot_differentiable : Differentiable ℂ expQuot :=
  differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr
    Complex.differentiable_exp.differentiableOn)

private lemma exp_large {x : ℝ} (hx : 1 ≤ x) : 2 ≤ Real.exp x := by
  have := Real.add_one_le_exp x
  linarith

private lemma exp_small {x : ℝ} (hx : x ≤ -1) : Real.exp x ≤ 1 / 2 := by
  have h := exp_large (x := -x) (by linarith)
  rw [Real.exp_neg] at h
  have h0 := Real.exp_pos x
  have := inv_anti₀ two_pos h
  rw [inv_inv] at this
  linarith

/-- `ϑ(u) = u / (2 sinh (u/2))` as a holomorphic function on the strip. -/
theorem exists_vartheta : ∃ (ϑ : ℂ → ℂ) (T : ℝ), 0 ≤ T ∧ DifferentiableOn ℂ ϑ kernelNhd ∧
    (∀ z ∈ kernelNhd, ‖ϑ z‖ ≤ T) ∧ ϑ 0 = 1 ∧
    ∀ z ∈ kernelNhd, ϑ z * (Complex.exp z - 1) = z * Complex.exp (z / 2) := by
  have hsub : kernelNhd ⊆ wideStrip := fun z hz => by
    have : |z.im| < 1 := hz
    change |z.im| < 3
    linarith
  set ϑ : ℂ → ℂ := fun z => Complex.exp (z / 2) / expQuot z with hϑ
  have hd : DifferentiableOn ℂ ϑ wideStrip := by
    refine DifferentiableOn.div (by fun_prop) expQuot_differentiable.differentiableOn
      fun z hz => expQuot_ne hz
  have hrel : ∀ z ∈ wideStrip, ϑ z * (Complex.exp z - 1) = z * Complex.exp (z / 2) := by
    intro z hz
    have := expQuot_ne hz
    rw [← expQuot_mul, hϑ]
    field_simp
  obtain ⟨T, hT0, hT⟩ := bounded_of_tail (f := ϑ) (B := 4) hd.continuousOn (by
    intro z him hre
    have hr := hrel z (hsub him)
    have hn := congrArg norm hr
    rw [norm_mul, norm_mul, Complex.norm_exp] at hn
    have hre2 : (z / 2).re = z.re / 2 := by simp
    rw [hre2] at hn
    have hz1 := norm_le_re_add_one him
    set r := Real.exp (z.re / 2) with hrdef
    have hr0 : 0 < r := Real.exp_pos _
    have hrr : Real.exp z.re = r * r := by rw [hrdef, ← Real.exp_add]; ring_nf
    have hlow := abs_norm_sub_norm_le (Complex.exp z) 1
    rw [Complex.norm_exp, norm_one, hrr] at hlow
    rcases le_abs'.mp hre with h | h
    · -- left tail
      have h1 := exp_small h
      rw [hrr] at h1
      rw [abs_of_neg (by linarith : z.re < 0)] at hz1
      have h2 : (-z.re / 2 + 1) * r ≤ 1 := by
        have h3 := Real.add_one_le_exp (-z.re / 2)
        have h4 : Real.exp (-z.re / 2) * r = 1 := by
          rw [hrdef, ← Real.exp_add]; ring_nf; simp
        nlinarith
      have h5 : 1 / 2 ≤ ‖Complex.exp z - 1‖ := by
        rw [abs_of_neg (by linarith)] at hlow
        linarith
      nlinarith [norm_nonneg (ϑ z), norm_nonneg z]
    · -- right tail
      have h1 := exp_large h
      rw [hrr] at h1
      rw [abs_of_pos (by linarith : 0 < z.re)] at hz1
      have h3 := Real.add_one_le_exp (z.re / 2)
      have h5 : r * r / 2 ≤ ‖Complex.exp z - 1‖ := by
        rw [abs_of_nonneg (by linarith)] at hlow
        linarith
      have h6 : ‖z‖ * r ≤ 2 * (r * r) := by nlinarith
      by_contra hcon
      push Not at hcon
      nlinarith [norm_nonneg (ϑ z), norm_nonneg z])
  refine ⟨ϑ, T, hT0, hd.mono hsub, hT, ?_, fun z hz => hrel z (hsub hz)⟩
  simp [hϑ, expQuot_zero]

private lemma deriv_relation {F : ℂ → ℂ} {σ z : ℂ}
    (hF : DifferentiableAt ℂ F z)
    (hrel : ∀ᶠ w in 𝓝 z, F w * (Complex.exp w - σ) = w * (Complex.exp w + σ)) :
    deriv F z * (Complex.exp z - σ) + F z * Complex.exp z =
      Complex.exp z + σ + z * Complex.exp z := by
  have h1 : HasDerivAt (fun w => F w * (Complex.exp w - σ))
      (deriv F z * (Complex.exp z - σ) + F z * Complex.exp z) z :=
    hF.hasDerivAt.mul ((Complex.hasDerivAt_exp z).sub_const σ)
  have h2 : HasDerivAt (fun w => w * (Complex.exp w + σ))
      (1 * (Complex.exp z + σ) + z * Complex.exp z) z :=
    (hasDerivAt_id z).mul ((Complex.hasDerivAt_exp z).add_const σ)
  have h3 := h1.unique (h2.congr_of_eventuallyEq hrel)
  rw [h3, one_mul]

/-- The derivative of `F_σ` from the relation that defines `F_σ`. -/
lemma deriv_kernelF {F : ℂ → ℂ} {σ z : ℂ} (hσ : σ ^ 2 = 1)
    (hF : DifferentiableAt ℂ F z)
    (hrel : ∀ᶠ w in 𝓝 z, F w * (Complex.exp w - σ) = w * (Complex.exp w + σ)) :
    deriv F z * (Complex.exp z - σ) ^ 2 =
      Complex.exp z ^ 2 - 1 - 2 * σ * z * Complex.exp z := by
  have h := deriv_relation hF hrel
  have h0 := hrel.self_of_nhds
  linear_combination (Complex.exp z - σ) * h - Complex.exp z * h0 - hσ

private lemma exists_kernelF_wide {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F wideStrip ∧
      ∀ z ∈ wideStrip, F z * (Complex.exp z - σ) = z * (Complex.exp z + σ) := by
  rcases hσ with rfl | rfl
  · refine ⟨fun z => (Complex.exp z + 1) / expQuot z,
      DifferentiableOn.div (by fun_prop) expQuot_differentiable.differentiableOn
        fun z hz => expQuot_ne hz, fun z hz => ?_⟩
    have := expQuot_ne hz
    rw [← expQuot_mul]
    field_simp
  · have hne : ∀ z ∈ wideStrip, Complex.exp z + 1 ≠ 0 := fun z hz h =>
      exp_ne_neg_one hz (eq_neg_of_add_eq_zero_left h)
    refine ⟨fun z => z * (Complex.exp z - 1) / (Complex.exp z + 1),
      DifferentiableOn.div (by fun_prop) (by fun_prop) hne, fun z hz => ?_⟩
    have := hne z hz
    field_simp
    ring

private lemma deriv_tail {F : ℂ → ℂ} {σ z : ℂ} (hσ : σ = 1 ∨ σ = -1)
    (h : deriv F z * (Complex.exp z - σ) ^ 2 =
      Complex.exp z ^ 2 - 1 - 2 * σ * z * Complex.exp z)
    (him : |z.im| < 1) (hre : 1 ≤ |z.re|) : ‖deriv F z‖ ≤ 24 := by
  have hσ1 : ‖σ‖ = 1 := by rcases hσ with rfl | rfl <;> simp
  have hn := congrArg norm h
  rw [norm_mul, norm_pow] at hn
  set r := Real.exp z.re with hrdef
  have hr0 : 0 < r := Real.exp_pos _
  have hz1 := norm_le_re_add_one him
  have hlow := abs_norm_sub_norm_le (Complex.exp z) σ
  rw [Complex.norm_exp, hσ1, ← hrdef] at hlow
  have hup : ‖Complex.exp z ^ 2 - 1 - 2 * σ * z * Complex.exp z‖ ≤
      r ^ 2 + 1 + 2 * (|z.re| + 1) * r := by
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
    · rw [norm_pow, Complex.norm_exp, norm_one]
    · rw [norm_mul, norm_mul, norm_mul, hσ1, Complex.norm_exp, ← hrdef]
      simp only [Complex.norm_ofNat, mul_one]
      gcongr
  rw [← hn] at hup
  rcases le_abs'.mp hre with h' | h'
  · have h1 := exp_small h'
    rw [← hrdef] at h1
    rw [abs_of_neg (by linarith : z.re < 0)] at hup
    have h2 : (-z.re + 1) * r ≤ 1 := by
      have h3 := Real.add_one_le_exp (-z.re)
      have h4 : Real.exp (-z.re) * r = 1 := by
        rw [hrdef, ← Real.exp_add]; simp
      nlinarith
    have h5 : 1 / 2 ≤ ‖Complex.exp z - σ‖ := by
      rw [abs_of_neg (by linarith)] at hlow
      linarith
    have h6 : 1 / 4 ≤ ‖Complex.exp z - σ‖ ^ 2 := by nlinarith
    nlinarith [norm_nonneg (deriv F z)]
  · have h1 := exp_large h'
    rw [← hrdef] at h1
    rw [abs_of_pos (by linarith : 0 < z.re)] at hup
    have h3 := Real.add_one_le_exp z.re
    rw [← hrdef] at h3
    have h5 : r / 2 ≤ ‖Complex.exp z - σ‖ := by
      rw [abs_of_nonneg (by linarith)] at hlow
      linarith
    have h6 : r ^ 2 / 4 ≤ ‖Complex.exp z - σ‖ ^ 2 := by nlinarith
    have h7 : ‖deriv F z‖ * (r ^ 2 / 4) ≤ 6 * r ^ 2 := by
      nlinarith [norm_nonneg (deriv F z), mul_le_mul_of_nonneg_left h6 (norm_nonneg (deriv F z))]
    have h8 : 0 < r ^ 2 := by positivity
    by_contra hcon
    push Not at hcon
    nlinarith

/-- `F₊(z) = z coth (z/2)` (`σ = 1`) and `F₋(z) = z tanh (z/2)` (`σ = -1`) on the strip. -/
theorem exists_kernelF {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ (F : ℂ → ℂ) (B : ℝ), 0 ≤ B ∧ DifferentiableOn ℂ F kernelNhd ∧
      (∀ z ∈ kernelNhd, ‖deriv F z‖ ≤ B) ∧
      ∀ z ∈ kernelNhd, F z * (Complex.exp z - σ) = z * (Complex.exp z + σ) := by
  have hsub : kernelNhd ⊆ wideStrip := fun z hz => by
    have : |z.im| < 1 := hz
    change |z.im| < 3
    linarith
  obtain ⟨F, hd, hrel⟩ := exists_kernelF_wide hσ
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨B, hB0, hB⟩ := bounded_of_tail (f := deriv F) (B := 24)
    (hd.deriv isOpen_wideStrip).continuousOn (by
      intro z him hre
      have hz : z ∈ wideStrip := hsub him
      have hnhds := isOpen_wideStrip.mem_nhds hz
      exact deriv_tail hσ (deriv_kernelF hσ2 (hd.differentiableAt hnhds)
        (eventually_of_mem hnhds hrel)) him hre)
  exact ⟨F, B, hB0, hd.mono hsub, hB, fun z hz => hrel z (hsub hz)⟩

/-! ### Step 3: divided differences -/

lemma dslope_swap_kernel (F : ℂ → ℂ) (p q : ℂ) : dslope F p q = dslope F q p := by
  rcases eq_or_ne p q with rfl | h
  · rfl
  · rw [dslope_of_ne _ h.symm, dslope_of_ne _ h, slope_comm]

lemma norm_dslope_kernel_le {F : ℂ → ℂ} {B : ℝ} (hF : DifferentiableOn ℂ F kernelNhd)
    (hB : ∀ z ∈ kernelNhd, ‖deriv F z‖ ≤ B) {p q : ℂ} (hp : p ∈ kernelNhd) (hq : q ∈ kernelNhd) :
    ‖dslope F p q‖ ≤ B := by
  rcases eq_or_ne q p with rfl | h
  · rw [dslope_same]; exact hB _ hq
  · have h1 := convex_kernelNhd.norm_image_sub_le_of_norm_deriv_le
      (fun x hx => hF.differentiableAt (isOpen_kernelNhd.mem_nhds hx)) hB hp hq
    rw [dslope_of_ne _ h, slope_def_field, norm_div, div_le_iff₀ (by simpa [sub_eq_zero] using h)]
    exact h1

lemma differentiableOn_dslope_kernel {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F kernelNhd) {p : ℂ}
    (hp : p ∈ kernelNhd) : DifferentiableOn ℂ (dslope F p) kernelNhd :=
  (Complex.differentiableOn_dslope (isOpen_kernelNhd.mem_nhds hp)).mpr hF

private lemma continuousAt_dslope_diag {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F kernelNhd) {p : ℂ}
    (hp : p ∈ kernelNhd) : ContinuousAt (fun x : ℂ × ℂ => dslope F x.1 x.2) (p, p) := by
  have ha := hF.analyticAt (isOpen_kernelNhd.mem_nhds hp)
  have hs : HasStrictDerivAt F (deriv F p) p := ha.hasStrictDerivAt
  have hc : ContinuousAt (deriv F) p := ha.deriv.continuousAt
  rw [Metric.continuousAt_iff']
  intro ε hε
  have h1 : ∀ᶠ x : ℂ × ℂ in 𝓝 (p, p),
      ‖F x.1 - F x.2 - (x.1 - x.2) • deriv F p‖ ≤ ε / 2 * ‖x.1 - x.2‖ := by
    simpa using hs.hasStrictFDerivAt.isLittleO.def (half_pos hε)
  have h2 : ∀ᶠ x : ℂ × ℂ in 𝓝 (p, p), dist (deriv F x.1) (deriv F p) < ε := by
    have : ContinuousAt (fun x : ℂ × ℂ => deriv F x.1) (p, p) :=
      ContinuousAt.comp (f := fun x : ℂ × ℂ => x.1) (g := deriv F) hc continuousAt_fst
    exact (Metric.continuousAt_iff'.mp this) ε hε
  filter_upwards [h1, h2] with x hx1 hx2
  simp only [dslope_same]
  rcases eq_or_ne x.2 x.1 with h | h
  · rw [h, dslope_same]; exact hx2
  · have hne : x.2 - x.1 ≠ 0 := sub_ne_zero.mpr h
    have hpos : 0 < ‖x.1 - x.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h.symm)
    have hkey : dslope F x.1 x.2 - deriv F p =
        (F x.1 - F x.2 - (x.1 - x.2) • deriv F p) / (x.1 - x.2) := by
      have hne' : x.1 - x.2 ≠ 0 := sub_ne_zero.mpr h.symm
      rw [dslope_of_ne _ h, slope_def_field, smul_eq_mul]
      field_simp
      ring
    rw [dist_eq_norm, hkey, norm_div, div_lt_iff₀ hpos]
    nlinarith

lemma continuousOn_dslope_kernel {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F kernelNhd) :
    ContinuousOn (fun x : ℂ × ℂ => dslope F x.1 x.2) (kernelNhd ×ˢ kernelNhd) := by
  rintro ⟨p, q⟩ ⟨hp, hq⟩
  refine ContinuousAt.continuousWithinAt ?_
  rcases eq_or_ne q p with rfl | h
  · exact continuousAt_dslope_diag hF hp
  · have hev : ∀ᶠ x : ℂ × ℂ in 𝓝 (p, q), x.2 ≠ x.1 :=
      (isOpen_ne_fun continuous_snd continuous_fst).mem_nhds h
    have hp' : ContinuousAt F p :=
      (hF.differentiableAt (isOpen_kernelNhd.mem_nhds hp)).continuousAt
    have hq' : ContinuousAt F q :=
      (hF.differentiableAt (isOpen_kernelNhd.mem_nhds hq)).continuousAt
    have hc : ContinuousAt (fun x : ℂ × ℂ => (F x.2 - F x.1) / (x.2 - x.1)) (p, q) :=
      ((ContinuousAt.comp (f := fun x : ℂ × ℂ => x.2) (g := F) hq' continuousAt_snd).sub
        (ContinuousAt.comp (f := fun x : ℂ × ℂ => x.1) (g := F) hp' continuousAt_fst)).div
        (by fun_prop) (sub_ne_zero.mpr h)
    refine hc.congr_of_eventuallyEq (hev.mono fun x hx => ?_)
    change dslope F x.1 x.2 = _
    rw [dslope_of_ne _ hx, slope_def_field]

end QuantumThermalization
