-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import QuantumThermalization.Proofs.PairBound.KernelFourier
import QuantumThermalization.Proofs.PairBound.KernelTheta

/-!
# The scalar kernel of the entropy derivative of a pair

The kernel (C.22) of Chen, Ding and Lu (arXiv:2610.31571v2) and its factorization with a
Fourier representation that decays faster than any prescribed power, uniformly in the two
eigenvalue arguments.
-/

@[expose] public section

namespace QuantumThermalization

/-- `φ(u) = u / (1 - e^{-u})` with `φ(0) = 1`. -/
noncomputable def entPhi (u : ℝ) : ℝ := if u = 0 then 1 else u / (1 - Real.exp (-u))

/-- `k_{a,c}(x,y) = 4 x y log|x/y| - 2 (a - c) x y - 2 φ(a + c) (e^{-a} x² - e^{-c} y²)`. -/
noncomputable def entKernel (a c x y : ℝ) : ℝ :=
  4 * x * y * Real.log |x / y| - 2 * (a - c) * x * y -
    2 * entPhi (a + c) * (Real.exp (-a) * x ^ 2 - Real.exp (-c) * y ^ 2)

/-! ### The factorization -/

/-- The factorization of the kernel for `x = σ y e^L`, `y ≠ 0`, `σ = ± 1`. -/
private lemma entKernel_factor {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {F ϑ : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F kernelNhd)
    (hFrel : ∀ z ∈ kernelNhd, F z * (Complex.exp z - σ) = z * (Complex.exp z + σ))
    (hϑ0 : ϑ 0 = 1)
    (hϑ : ∀ z ∈ kernelNhd, ϑ z * (Complex.exp z - 1) = z * Complex.exp (z / 2))
    (a c y L : ℝ) (hy : y ≠ 0) :
    (entKernel a c (σ * y * Real.exp L) y : ℂ) =
      ((Real.exp (a / 2) * y - Real.exp (-(a / 2)) * (σ * y * Real.exp L) : ℝ) : ℂ) *
      ((Real.exp (c / 2) * (σ * y * Real.exp L) - Real.exp (-(c / 2)) * y : ℝ) : ℂ) *
      (2 * ϑ (a + c) * dslope F (L + c) (L - a)) := by
  have hreal : ∀ r : ℝ, (r : ℂ) ∈ kernelNhd := fun r => by simp [kernelNhd]
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hσC : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ2
  have hlog : Real.log |σ * y * Real.exp L / y| = L := by
    rw [show σ * y * Real.exp L / y = σ * Real.exp L by field_simp, abs_mul, hσabs, one_mul,
      abs_of_pos (Real.exp_pos _), Real.log_exp]
  -- the three exponentials
  set ll := Real.exp (L / 2) with hl
  set A := Real.exp ((L + c) / 2) with hA
  set B := Real.exp ((L - a) / 2) with hB
  have hl0 : ll ≠ 0 := (Real.exp_pos _).ne'
  have hA0 : A ≠ 0 := (Real.exp_pos _).ne'
  have hB0 : B ≠ 0 := (Real.exp_pos _).ne'
  have eL : Real.exp L = ll ^ 2 := by rw [hl, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have ea : Real.exp (a / 2) = ll / B := by rw [hl, hB, ← Real.exp_sub]; congr 1; ring
  have ea' : Real.exp (-(a / 2)) = B / ll := by rw [hl, hB, ← Real.exp_sub]; congr 1; ring
  have ec : Real.exp (c / 2) = A / ll := by rw [hl, hA, ← Real.exp_sub]; congr 1; ring
  have ec' : Real.exp (-(c / 2)) = ll / A := by rw [hl, hA, ← Real.exp_sub]; congr 1; ring
  have e2a : Real.exp (-a) = (B / ll) ^ 2 := by
    rw [← ea', ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e2c : Real.exp (-c) = (ll / A) ^ 2 := by
    rw [← ec', ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have eu : Real.exp (-(a + c)) = (B / A) ^ 2 := by
    rw [hA, hB, ← Real.exp_sub, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have epC : Complex.exp (L + c) = (A : ℂ) ^ 2 := by
    rw [hA, Complex.ofReal_exp, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have eqC : Complex.exp (L - a) = (B : ℂ) ^ 2 := by
    rw [hB, Complex.ofReal_exp, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have euC : Complex.exp (a + c) = ((A : ℂ) / B) ^ 2 := by
    rw [hA, hB, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_sub,
      ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have euC' : Complex.exp ((a + c) / 2) = (A : ℂ) / B := by
    rw [hA, hB, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_sub]
    congr 1; push_cast; ring
  have hlC : (ll : ℂ) ≠ 0 := by exact_mod_cast hl0
  have hAC : (A : ℂ) ≠ 0 := by exact_mod_cast hA0
  have hBC : (B : ℂ) ≠ 0 := by exact_mod_cast hB0
  have hp : (L + c : ℂ) ∈ kernelNhd := by exact_mod_cast hreal (L + c)
  have hq : (L - a : ℂ) ∈ kernelNhd := by exact_mod_cast hreal (L - a)
  have hu : (a + c : ℂ) ∈ kernelNhd := by exact_mod_cast hreal (a + c)
  have rp := hFrel _ hp
  have rq := hFrel _ hq
  rw [epC] at rp
  rw [eqC] at rq
  unfold entKernel
  rw [hlog, eL, ea, ea', ec, ec', e2a, e2c]
  rcases eq_or_ne (a + c) 0 with hac | hac
  · -- the confluent case
    have hcC : (c : ℂ) = -a := by
      have : c = -a := by linarith
      rw [this]; push_cast; ring
    have hAB : (A : ℂ) = B := by
      have : A = B := by rw [hA, hB]; congr 1; linarith
      exact_mod_cast this
    have hd := deriv_kernelF hσC (hF.differentiableAt (isOpen_kernelNhd.mem_nhds hq))
      (Filter.eventually_of_mem (isOpen_kernelNhd.mem_nhds hq) hFrel)
    rw [eqC] at hd
    rw [entPhi, ite_eq_left hac]
    push_cast
    rw [hAB, hcC, show (a : ℂ) + -a = 0 by ring, hϑ0, show (L : ℂ) + -a = L - a by ring,
      dslope_same]
    linear_combination (norm := skip) ((y : ℂ) ^ 2 * (ll : ℂ) ^ 2 / (B : ℂ) ^ 2) *
      (2 * hd + (2 * deriv F (L - a) * ((B : ℂ) ^ 4 - 1) - 2 * (B : ℂ) ^ 4) * hσC)
    field_simp
    ring
  · have hacC : (a + c : ℂ) ≠ 0 := by exact_mod_cast hac
    have hne : (L - a : ℂ) ≠ L + c := by
      intro h
      apply hacC
      linear_combination -h
    have hAB : (A : ℂ) ^ 2 - (B : ℂ) ^ 2 ≠ 0 := by
      have : A ^ 2 - B ^ 2 ≠ 0 := by
        intro h
        have h1 : A = B := by
          have := sub_eq_zero.mp h
          exact (pow_left_inj₀ (Real.exp_pos _).le (Real.exp_pos _).le two_ne_zero).mp this
        have h2 := Real.exp_injective h1
        apply hac
        linarith
      exact_mod_cast this
    have hth : ϑ (a + c) = (a + c) * (A * B) / ((A : ℂ) ^ 2 - (B : ℂ) ^ 2) := by
      have := hϑ _ hu
      rw [euC, euC'] at this
      rw [eq_div_iff hAB]
      linear_combination (norm := skip) (B : ℂ) ^ 2 * this
      field_simp
      ring
    have hph : (entPhi (a + c) : ℂ) = (a + c) * (A : ℂ) ^ 2 / ((A : ℂ) ^ 2 - (B : ℂ) ^ 2) := by
      rw [entPhi, ite_eq_right hac, eu]
      push_cast
      have h1 : (1 : ℂ) - (B / A) ^ 2 = ((A : ℂ) ^ 2 - (B : ℂ) ^ 2) / (A : ℂ) ^ 2 := by
        field_simp
      rw [h1, div_div_eq_mul_div]
    rw [dslope_of_ne _ hne, slope_def_field, hth]
    push_cast
    rw [hph]
    rw [show (L - a - (L + c) : ℂ) = -(a + c) by ring]
    linear_combination (norm := skip)
      (2 * (y : ℂ) ^ 2 * (ll : ℂ) ^ 2 / ((A : ℂ) ^ 2 - (B : ℂ) ^ 2)) *
        (((B : ℂ) ^ 2 - σ) * rp - ((A : ℂ) ^ 2 - σ) * rq -
          ((1 - (A : ℂ) ^ 2 * (B : ℂ) ^ 2) * (F (L + c) - F (L - a)) +
            (a + c) * ((A : ℂ) ^ 2 * (B : ℂ) ^ 2 + 1)) * hσC)
    field_simp
    ring

/-- `ϑ(u) = φ(u) e^{-u/2}`. -/
private lemma vartheta_eq {ϑ : ℂ → ℂ} (hϑ0 : ϑ 0 = 1)
    (hϑ : ∀ z ∈ kernelNhd, ϑ z * (Complex.exp z - 1) = z * Complex.exp (z / 2)) (a c : ℝ) :
    ϑ (a + c) = ((entPhi (a + c) * (Real.exp (-(a / 2)) * Real.exp (-(c / 2))) : ℝ) : ℂ) := by
  rcases eq_or_ne (a + c) 0 with hac | hac
  · have hacC : (a + c : ℂ) = 0 := by exact_mod_cast hac
    rw [hacC, hϑ0, entPhi, ite_eq_left hac, ← Real.exp_add,
      show -(a / 2) + -(c / 2) = 0 by linarith]
    simp
  · have hu : (a + c : ℂ) ∈ kernelNhd := by
      rw [← Complex.ofReal_add]
      simp [kernelNhd]
    have h := hϑ _ hu
    set r := Real.exp ((a + c) / 2) with hr
    have hr0 : 0 < r := Real.exp_pos _
    have e1 : Complex.exp (a + c) = (r : ℂ) ^ 2 := by
      rw [hr, Complex.ofReal_exp, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have e2 : Complex.exp ((a + c) / 2) = (r : ℂ) := by
      rw [hr, Complex.ofReal_exp]; congr 1; push_cast; ring
    have e3 : Real.exp (-(a + c)) = (r ^ 2)⁻¹ := by
      rw [hr, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
    have e4 : Real.exp (-(a / 2)) * Real.exp (-(c / 2)) = r⁻¹ := by
      rw [hr, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    have hne : r ^ 2 - 1 ≠ 0 := by
      intro h0
      have h1 : r = 1 := (pow_eq_one_iff_of_nonneg hr0.le two_ne_zero).mp (by linarith)
      rw [hr, Real.exp_eq_one_iff] at h1
      exact hac (by linarith)
    have hneC : (r : ℂ) ^ 2 - 1 ≠ 0 := by exact_mod_cast hne
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    rw [e1, e2, ← eq_div_iff hneC] at h
    rw [h, entPhi, ite_eq_right hac, e3, e4, show 1 - (r ^ 2)⁻¹ = (r ^ 2 - 1) / r ^ 2 by
      field_simp]
    push_cast
    field_simp

private lemma strip_add {z w : ℂ} (hz : z ∈ kernelStrip) (hw : w ∈ kernelStrip) :
    z + w ∈ kernelNhd := by
  have h1 : |z.im| ≤ 1 / 4 := hz
  have h2 : |w.im| ≤ 1 / 4 := hw
  change |(z + w).im| < 1
  rw [Complex.add_im]
  exact (abs_add_le _ _).trans_lt (by linarith)

private lemma strip_translate (L : ℝ) {w : ℂ} (hw : w ∈ kernelStrip) :
    (L + w : ℂ) ∈ kernelNhd := by
  have h2 : |w.im| ≤ 1 / 4 := hw
  change |(L + w : ℂ).im| < 1
  simp only [Complex.add_im, Complex.ofReal_im, zero_add]
  linarith

private lemma strip_reflect (L : ℝ) {z : ℂ} (hz : z ∈ kernelStrip) :
    (L - z : ℂ) ∈ kernelNhd := by
  have h2 : |z.im| ≤ 1 / 4 := hz
  change |(L - z : ℂ).im| < 1
  simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg]
  linarith

private lemma theta_boundary {ϑ : ℂ → ℂ} (hd : DifferentiableOn ℂ ϑ kernelNhd) (s : ℂ) :
    KernelStripDifferentiable fun z w => s * ϑ (z + w) where
  cont := continuousOn_const.mul (hd.continuousOn.comp
    (f := fun p : ℂ × ℂ => p.1 + p.2) (by fun_prop) fun _ hp => strip_add hp.1 hp.2)
  left := fun w hw => (differentiableOn_const _).mul
    (hd.comp (f := fun z => z + w) (by fun_prop) fun _ hz => strip_add hz hw)
  right := fun z hz => (differentiableOn_const _).mul
    (hd.comp (f := fun w => z + w) (by fun_prop) fun _ hw => strip_add hz hw)

private lemma theta_interior {F ϑ : ℂ → ℂ} (hF : DifferentiableOn ℂ F kernelNhd)
    (hd : DifferentiableOn ℂ ϑ kernelNhd) (L : ℝ) :
    KernelStripDifferentiable fun z w => 2 * ϑ (z + w) * dslope F (L + w) (L - z) where
  cont := (theta_boundary hd 2).cont.mul ((continuousOn_dslope_kernel hF).comp
    (f := fun p : ℂ × ℂ => ((L + p.2 : ℂ), (L - p.1 : ℂ))) (by fun_prop)
    fun _ hp => ⟨strip_translate L hp.2, strip_reflect L hp.1⟩)
  left := fun w hw => ((theta_boundary hd 2).left w hw).mul
    ((differentiableOn_dslope_kernel hF (strip_translate L hw)).comp
      (f := fun z => (L - z : ℂ)) (by fun_prop) fun _ hz => strip_reflect L hz)
  right := fun z hz => by
    have h := (differentiableOn_dslope_kernel hF (strip_reflect L hz)).comp
      (f := fun w => (L + w : ℂ)) (s := kernelStrip) (by fun_prop)
      fun _ hw => strip_translate L hw
    refine ((theta_boundary hd 2).right z hz).mul (h.congr fun w _ => ?_)
    exact dslope_swap_kernel F _ _

/-- The factorization `k = (e^{a/2} y - e^{-a/2} x) (e^{c/2} x - e^{-c/2} y) Θ` with a function `Θ`
that extends to the product of two strips, with a bound independent of `x` and `y`. -/
private theorem exists_theta : ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : ℝ, ∃ Θ : ℂ → ℂ → ℂ,
    KernelStripDifferentiable Θ ∧ (∀ z ∈ kernelStrip, ∀ w ∈ kernelStrip, ‖Θ z w‖ ≤ M) ∧
    ∀ a c : ℝ, (entKernel a c x y : ℂ) =
      ((Real.exp (a / 2) * y - Real.exp (-(a / 2)) * x : ℝ) : ℂ) *
      ((Real.exp (c / 2) * x - Real.exp (-(c / 2)) * y : ℝ) : ℂ) * Θ a c := by
  obtain ⟨ϑ, T, hT0, hϑd, hT, hϑ0, hϑ⟩ := exists_vartheta
  obtain ⟨F₁, B₁, hB₁0, hF₁, hB₁, hrel₁⟩ := exists_kernelF (σ := 1) (Or.inl rfl)
  obtain ⟨F₂, B₂, hB₂0, hF₂, hB₂, hrel₂⟩ := exists_kernelF (σ := -1) (Or.inr rfl)
  have hbd : ∀ s : ℂ, ‖s‖ = 2 → ∀ z ∈ kernelStrip, ∀ w ∈ kernelStrip,
      ‖s * ϑ (z + w)‖ ≤ 2 * T := fun s hs z hz w hw => by
    rw [norm_mul, hs]
    exact mul_le_mul_of_nonneg_left (hT _ (strip_add hz hw)) zero_le_two
  have hle : ∀ B : ℝ, 0 ≤ B → B ≤ 1 + B₁ + B₂ → 2 * T * B ≤ 2 * T * (1 + B₁ + B₂) :=
    fun B _ h => mul_le_mul_of_nonneg_left h (by positivity)
  have hle1 : 2 * T ≤ 2 * T * (1 + B₁ + B₂) := by
    simpa using hle 1 zero_le_one (by linarith)
  refine ⟨2 * T * (1 + B₁ + B₂), by positivity, fun x y => ?_⟩
  -- the interior case for one sign
  have hint : ∀ (σ : ℝ) (F : ℂ → ℂ) (B : ℝ), (σ = 1 ∨ σ = -1) → 0 ≤ B → B ≤ 1 + B₁ + B₂ →
      DifferentiableOn ℂ F kernelNhd → (∀ z ∈ kernelNhd, ‖deriv F z‖ ≤ B) →
      (∀ z ∈ kernelNhd, F z * (Complex.exp z - σ) = z * (Complex.exp z + σ)) →
      y ≠ 0 → x = σ * y * Real.exp (Real.log |x / y|) → ∃ Θ : ℂ → ℂ → ℂ,
      KernelStripDifferentiable Θ ∧
      (∀ z ∈ kernelStrip, ∀ w ∈ kernelStrip, ‖Θ z w‖ ≤ 2 * T * (1 + B₁ + B₂)) ∧
      ∀ a c : ℝ, (entKernel a c x y : ℂ) =
        ((Real.exp (a / 2) * y - Real.exp (-(a / 2)) * x : ℝ) : ℂ) *
        ((Real.exp (c / 2) * x - Real.exp (-(c / 2)) * y : ℝ) : ℂ) * Θ a c := by
    intro σ F B hσ hB0 hBle hF hB hrel hy hx
    refine ⟨_, theta_interior hF hϑd (Real.log |x / y|), fun z hz w hw => ?_, fun a c => ?_⟩
    · refine le_trans ?_ (hle B hB0 hBle)
      rw [norm_mul]
      exact mul_le_mul (hbd 2 (by simp) z hz w hw)
        (norm_dslope_kernel_le hF hB (strip_translate _ hw) (strip_reflect _ hz)) (norm_nonneg _)
        (by positivity)
    · have h := entKernel_factor hσ hF hrel hϑ0 hϑ a c y (Real.log |x / y|) hy
      rw [← hx] at h
      exact h
  rcases eq_or_ne x 0 with rfl | hx
  · refine ⟨_, theta_boundary hϑd ((-2 : ℝ) : ℂ), fun z hz w hw =>
      (hbd ((-2 : ℝ) : ℂ) (by simp) z hz w hw).trans hle1, fun a c => ?_⟩
    have e1 : Real.exp (-c) = Real.exp (-(c / 2)) * Real.exp (-(c / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (a / 2) * Real.exp (-(a / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    rw [vartheta_eq hϑ0 hϑ, entKernel, e1]
    simp only [← Complex.ofReal_mul, Complex.ofReal_inj]
    linear_combination (-2 * entPhi (a + c) * Real.exp (-(c / 2)) ^ 2 * y ^ 2) * e2
  rcases eq_or_ne y 0 with rfl | hy
  · refine ⟨_, theta_boundary hϑd 2, fun z hz w hw =>
      (hbd 2 (by simp) z hz w hw).trans hle1, fun a c => ?_⟩
    have e1 : Real.exp (-a) = Real.exp (-(a / 2)) * Real.exp (-(a / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (c / 2) * Real.exp (-(c / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    rw [vartheta_eq hϑ0 hϑ, entKernel, e1]
    norm_cast
    linear_combination (2 * entPhi (a + c) * Real.exp (-(a / 2)) ^ 2 * x ^ 2) * e2
  have hxy : x / y ≠ 0 := div_ne_zero hx hy
  rcases lt_or_gt_of_ne hxy with h | h
  · refine hint (-1) F₂ B₂ (Or.inr rfl) hB₂0 (by linarith) hF₂ hB₂
      (by simpa using hrel₂) hy ?_
    rw [Real.exp_log (abs_pos.mpr hxy), abs_of_neg h]
    field_simp
  · refine hint 1 F₁ B₁ (Or.inl rfl) hB₁0 (by linarith) hF₁ hB₁
      (by simpa using hrel₁) hy ?_
    rw [Real.exp_log (abs_pos.mpr hxy), abs_of_pos h]
    field_simp

/-! ### Exponential decay against the powers -/

private lemma exp_le_pow (N : ℕ) (t : ℝ) :
    Real.exp (-(|t| / 4)) ≤ (32 * ((N : ℝ) + 1) ^ 2) ^ N * ((1 + t ^ 2) ^ N)⁻¹ := by
  set m : ℝ := (N : ℝ) + 1 with hm
  have hm1 : 1 ≤ m := by rw [hm]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hm0 : 0 < m := by linarith
  have h1 : (1 + t ^ 2) / (32 * m ^ 2) ≤ Real.exp (|t| / (4 * m)) := by
    refine le_trans ?_ (Real.quadratic_le_exp_of_nonneg (x := |t| / (4 * m)) (by positivity))
    have h2 : (|t| / (4 * m)) ^ 2 / 2 = t ^ 2 / (32 * m ^ 2) := by
      rw [div_pow, sq_abs]; field_simp; ring
    have h3 : 1 / (32 * m ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have h4 : 0 ≤ |t| / (4 * m) := by positivity
    rw [h2, add_div]
    linarith
  have h5 : ((1 + t ^ 2) / (32 * m ^ 2)) ^ N ≤ Real.exp (|t| / 4) := by
    refine (pow_le_pow_left₀ (by positivity) h1 N).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have h6 : (N : ℝ) * (|t| / (4 * m)) = |t| / 4 * (N / m) := by field_simp
    have h7 : (N : ℝ) / m ≤ 1 := by rw [div_le_one hm0, hm]; linarith
    rw [h6]
    exact mul_le_of_le_one_right (by positivity) h7
  rw [Real.exp_neg]
  refine (inv_anti₀ (by positivity) h5).trans (le_of_eq ?_)
  rw [div_pow, inv_div, div_eq_mul_inv]

/-- The kernel is the product of the two factors that vanish on its zeros and of a function of
`(a, c)` with weight `(1 + a²)(1 + c²)` whose Fourier transform is bounded by
`C (1 + t²)^{-N} (1 + u²)^{-N}`, with `C` independent of `x` and `y`. -/
theorem entKernel_fourier (N : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, ∃ F : ℝ × ℝ → ℂ,
    Continuous F ∧
    (∀ p : ℝ × ℝ, ‖F p‖ ≤ C * ((1 + p.1 ^ 2) ^ N)⁻¹ * ((1 + p.2 ^ 2) ^ N)⁻¹) ∧
    ∀ a c : ℝ, (entKernel a c x y : ℂ) =
      ((Real.exp (a / 2) * y - Real.exp (-(a / 2)) * x : ℝ) : ℂ) *
      ((Real.exp (c / 2) * x - Real.exp (-(c / 2)) * y : ℝ) : ℂ) *
      ∫ p : ℝ × ℝ, F p * (((1 + a ^ 2) * (1 + c ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((p.1 * a + p.2 * c : ℝ) : ℂ)) := by
  obtain ⟨M, hM0, hM⟩ := exists_theta
  set K : ℝ := (32 * ((N : ℝ) + 1) ^ 2) ^ N with hK
  have hK0 : 0 < K := by positivity
  refine ⟨(M + 1) * K * K, by positivity, fun x y => ?_⟩
  obtain ⟨Θ, hΘ, hbound, hfac⟩ := hM x y
  obtain ⟨F, hFc, hFb, hFi⟩ := exists_fourier_density hΘ hbound
  refine ⟨F, hFc, fun p => (hFb p).trans ?_, fun a c => ?_⟩
  · have h1 := exp_le_pow N p.1
    have h2 := exp_le_pow N p.2
    rw [← hK] at h1 h2
    calc M * Real.exp (-(|p.1| / 4)) * Real.exp (-(|p.2| / 4))
        ≤ (M + 1) * (K * ((1 + p.1 ^ 2) ^ N)⁻¹) * (K * ((1 + p.2 ^ 2) ^ N)⁻¹) := by
          gcongr
          linarith
      _ = (M + 1) * K * K * ((1 + p.1 ^ 2) ^ N)⁻¹ * ((1 + p.2 ^ 2) ^ N)⁻¹ := by ring
  · rw [hfac a c, hFi a c]

end QuantumThermalization
