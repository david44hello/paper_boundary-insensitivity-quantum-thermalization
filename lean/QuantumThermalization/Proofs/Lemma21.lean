-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Core.LocalLogStrip

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Lemma 2.1 (Local logarithm test)

Assembles `proof_lem_2_1_local_logarithm_test` against the locked Gate 1 signature from
`Core/LocalLogStrip`, `Core/LocalLogMatrix`, and `Core/RankDoublingCore`:
1. Explicit `C^2` bump kernel `bumpPsi(t) = (35/32) (1 - t^2)^3` on `[-1, 1]` and its
   rescaling `ψ_h` on `[-h, h]` with exact integrals `∫ ψ_h = 1`, `∫ ψ_h' = 0`,
   `∫ t ψ_h' = -1`, and explicit `L^1` bounds.
2. Analytic strip function `stripF D ρ A w = ρ^w α_w(A) ρ^{1 - w}` and smoothed
   `G(w) = ∫_{-h}^h ψ_h(t) F_X(w + i t) dt`, with integration-by-parts derivatives
   `G'(w) = i ∫_{-h}^h ψ_h'(t) F_X(w + i t) dt` and `G''(w) = -∫_{-h}^h ψ_h''(t) F_X(w + i t) dt`.
3. `csc²` strip integral split on `|v| ≤ L^3 - 1` and `|v| > L^3 - 1`, FTC shift `x → 0`,
   replacement `X → U`, and 2nd-order imaginary-axis Taylor expansion of `F_U(i t)`.
4. Assembly via `local_log_exterior_penalty` and `local_log_scale_optimization`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

namespace QuantumThermalization

/-! ### Section 1: Explicit `C^2` bump kernel `bumpPsi` on `[-1, 1]` and rescaling `ψ_h` -/

section BumpKernel

/-- `C^2` polynomial bump density `ψ(t) = (35/32)(1 - t²)^3` on `[-1, 1]` (zero outside). -/
noncomputable def bumpPsi (t : ℝ) : ℝ :=
  if |t| ≤ 1 then (35 / 32 : ℝ) * (1 - t ^ 2) ^ 3 else 0

/-- First derivative `ψ'(t) = (35/32)(-6 t)(1 - t²)^2` on `[-1, 1]`. -/
noncomputable def bumpPsi' (t : ℝ) : ℝ :=
  if |t| ≤ 1 then (35 / 32 : ℝ) * (-6 * t) * (1 - t ^ 2) ^ 2 else 0

/-- Second derivative `ψ''(t) = (35/32)(30 t² - 6)(1 - t²)` on `[-1, 1]`. -/
noncomputable def bumpPsi'' (t : ℝ) : ℝ :=
  if |t| ≤ 1 then (35 / 32 : ℝ) * (30 * t ^ 2 - 6) * (1 - t ^ 2) else 0

/-- Rescaled bump density `ψ_h(t) = h⁻¹ ψ(t / h)` on `[-h, h]`. -/
noncomputable def psiH (h t : ℝ) : ℝ := h⁻¹ * bumpPsi (t / h)
noncomputable def psiH' (h t : ℝ) : ℝ := h⁻¹ ^ 2 * bumpPsi' (t / h)
noncomputable def psiH'' (h t : ℝ) : ℝ := h⁻¹ ^ 3 * bumpPsi'' (t / h)

lemma bumpPsi_nonneg (t : ℝ) : 0 ≤ bumpPsi t := by
  unfold bumpPsi
  split_ifs with ht
  · have hsq : t ^ 2 ≤ 1 := by
      have h := pow_le_pow_left₀ (abs_nonneg t) ht 2; simpa [sq_abs] using h
    have h1 : 0 ≤ 1 - t ^ 2 := by linarith only [hsq]
    positivity
  · exact le_rfl

lemma bumpPsi_zero_at_endpoints : bumpPsi 1 = 0 ∧ bumpPsi (-1) = 0 := by
  simp [bumpPsi]

lemma bumpPsi'_zero_at_endpoints : bumpPsi' 1 = 0 ∧ bumpPsi' (-1) = 0 := by
  simp [bumpPsi']

lemma hasDerivAt_bumpPsi_poly (t : ℝ) :
    HasDerivAt (fun x : ℝ => (35 / 32 : ℝ) * (1 - x ^ 2) ^ 3)
      ((35 / 32 : ℝ) * (-6 * t) * (1 - t ^ 2) ^ 2) t := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * t)) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t) using 1
    ring
  have h2 := (h1.pow 3).const_mul (35 / 32 : ℝ)
  convert h2 using 1; ring

lemma hasDerivAt_bumpPsi'_poly (t : ℝ) :
    HasDerivAt (fun x : ℝ => (35 / 32 : ℝ) * (-6 * x) * (1 - x ^ 2) ^ 2)
      ((35 / 32 : ℝ) * (30 * t ^ 2 - 6) * (1 - t ^ 2)) t := by
  have h1 : HasDerivAt (fun x : ℝ => (35 / 32 : ℝ) * (-6 * x)) ((35 / 32 : ℝ) * (-6)) t := by
    simpa [mul_one] using ((hasDerivAt_id t).const_mul (-6 : ℝ)).const_mul (35 / 32 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => (1 - x ^ 2) ^ 2) (2 * (1 - t ^ 2) * (-(2 * t))) t := by
    have ha : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * t)) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t) using 1
      ring
    convert ha.pow 2 using 1; ring
  have h3 := h1.mul h2
  convert h3 using 1; ring

lemma psiH_poly_on_Icc {h : ℝ} (hh : 0 < h) :
    (∀ t ∈ Set.Icc (-h) h, psiH h t = h⁻¹ * ((35 / 32 : ℝ) * (1 - (t / h) ^ 2) ^ 3)) ∧
    (∀ t ∈ Set.Icc (-h) h, psiH' h t = h⁻¹ ^ 2 * ((35 / 32 : ℝ) * (-6 * (t / h)) * (1 - (t / h) ^ 2) ^ 2)) ∧
    (∀ t ∈ Set.Icc (-h) h, psiH'' h t = h⁻¹ ^ 3 * ((35 / 32 : ℝ) * (30 * (t / h) ^ 2 - 6) * (1 - (t / h) ^ 2))) := by
  have habs : ∀ t ∈ Set.Icc (-h) h, |t / h| ≤ 1 := fun t ht => by
    rw [abs_div, abs_of_pos hh, div_le_one hh]
    exact abs_le.mpr ht
  refine ⟨fun t ht => by simp [psiH, bumpPsi, habs t ht],
    fun t ht => by simp [psiH', bumpPsi', habs t ht],
    fun t ht => by simp [psiH'', bumpPsi'', habs t ht]⟩

lemma psiH_integrals {h : ℝ} (hh : 0 < h) :
    (∫ t in (-h)..h, psiH h t = 1) ∧
    (∫ t in (-h)..h, psiH' h t = 0) ∧
    (∫ t in (-h)..h, t * psiH' h t = -1) ∧
    (∀ t ∈ Set.Icc (-h) h, |psiH' h t| ≤ 7 * h⁻¹ ^ 2) ∧
    (∀ t ∈ Set.Icc (-h) h, |psiH'' h t| ≤ 35 * h⁻¹ ^ 3) := by
  obtain ⟨hp0, hp1, hp2⟩ := psiH_poly_on_Icc hh
  have hIcc : Set.uIcc (-h) h = Set.Icc (-h) h := Set.uIcc_of_le (by linarith only [hh])
  have h1 : ∫ t in (-h)..h, psiH h t = 1 := by
    let F (t : ℝ) : ℝ :=
      (35 / 32 : ℝ) * ((t / h) - (t / h) ^ 3 + (3 / 5 : ℝ) * (t / h) ^ 5 - (1 / 7 : ℝ) * (t / h) ^ 7)
    have hderiv : ∀ t ∈ Set.uIcc (-h) h, HasDerivAt F (psiH h t) t := by
      intro t ht; rw [hIcc] at ht; rw [hp0 t ht]
      have hd : HasDerivAt (fun x : ℝ => x / h) (h⁻¹) t := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const h⁻¹
      have hF : HasDerivAt F ((35 / 32 : ℝ) * (h⁻¹ - 3 * (t / h) ^ 2 * h⁻¹ +
          (3 / 5 : ℝ) * (5 * (t / h) ^ 4 * h⁻¹) - (1 / 7 : ℝ) * (7 * (t / h) ^ 6 * h⁻¹))) t := by
        have ha := hd
        have hb := hd.pow 3
        have hc := (hd.pow 5).const_mul (3 / 5 : ℝ)
        have he := (hd.pow 7).const_mul (1 / 7 : ℝ)
        have hall := (((ha.sub hb).add hc).sub he).const_mul (35 / 32 : ℝ)
        convert hall using 1
      convert hF using 1; ring
    have hcont : ContinuousOn (psiH h) (Set.uIcc (-h) h) := by
      rw [hIcc]
      refine ContinuousOn.congr (f := fun t => h⁻¹ * ((35 / 32 : ℝ) * (1 - (t / h) ^ 2) ^ 3))
        (by fun_prop) hp0
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    dsimp only [F]; rw [div_self hh.ne', neg_div, div_self hh.ne']; norm_num
  have h2 : ∫ t in (-h)..h, psiH' h t = 0 := by
    let F (t : ℝ) : ℝ := h⁻¹ * ((35 / 32 : ℝ) * (1 - (t / h) ^ 2) ^ 3)
    have hderiv : ∀ t ∈ Set.uIcc (-h) h, HasDerivAt F (psiH' h t) t := by
      intro t ht; rw [hIcc] at ht; rw [hp1 t ht]
      have hd : HasDerivAt (fun x : ℝ => x / h) (h⁻¹) t := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const h⁻¹
      have hcomp := ((hasDerivAt_bumpPsi_poly (t / h)).comp t hd).const_mul h⁻¹
      have hcomp' : HasDerivAt F (h⁻¹ * ((35 / 32 : ℝ) * (-6 * (t / h)) * (1 - (t / h) ^ 2) ^ 2 * h⁻¹)) t :=
        hcomp
      convert hcomp' using 1; rw [sq]; ring
    have hcont : ContinuousOn (psiH' h) (Set.uIcc (-h) h) := by
      rw [hIcc]
      refine ContinuousOn.congr
        (f := fun t => h⁻¹ ^ 2 * ((35 / 32 : ℝ) * (-6 * (t / h)) * (1 - (t / h) ^ 2) ^ 2))
        (by fun_prop) hp1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    dsimp only [F]; rw [div_self hh.ne', neg_div, div_self hh.ne']; norm_num
  have h3 : ∫ t in (-h)..h, t * psiH' h t = -1 := by
    let F (t : ℝ) : ℝ := t * (h⁻¹ * ((35 / 32 : ℝ) * (1 - (t / h) ^ 2) ^ 3))
    have hderiv : ∀ t ∈ Set.uIcc (-h) h, HasDerivAt F (psiH h t + t * psiH' h t) t := by
      intro t ht; rw [hIcc] at ht; rw [hp0 t ht, hp1 t ht]
      have hd : HasDerivAt (fun x : ℝ => x / h) (h⁻¹) t := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const h⁻¹
      have h2' : HasDerivAt (fun x : ℝ => h⁻¹ * ((35 / 32 : ℝ) * (1 - (x / h) ^ 2) ^ 3))
          (h⁻¹ * ((35 / 32 : ℝ) * (-6 * (t / h)) * (1 - (t / h) ^ 2) ^ 2 * h⁻¹)) t := by
        simpa [Function.comp_def] using ((hasDerivAt_bumpPsi_poly (t / h)).comp t hd).const_mul h⁻¹
      have hprod : HasDerivAt F
          (1 * (h⁻¹ * ((35 / 32 : ℝ) * (1 - (t / h) ^ 2) ^ 3)) +
            t * (h⁻¹ * ((35 / 32 : ℝ) * (-6 * (t / h)) * (1 - (t / h) ^ 2) ^ 2 * h⁻¹))) t :=
        (hasDerivAt_id t).mul h2'
      convert hprod using 1; ring
    have hcont0 : ContinuousOn (psiH h) (Set.uIcc (-h) h) := by
      rw [hIcc]; exact ContinuousOn.congr (by fun_prop) hp0
    have hcont1 : ContinuousOn (fun t => t * psiH' h t) (Set.uIcc (-h) h) := by
      rw [hIcc]
      refine ContinuousOn.congr
        (f := fun t => t * (h⁻¹ ^ 2 * ((35 / 32 : ℝ) * (-6 * (t / h)) * (1 - (t / h) ^ 2) ^ 2)))
        (by fun_prop) fun t ht => by rw [hp1 t ht]
    have hsum := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont0.add hcont1).intervalIntegrable
    rw [intervalIntegral.integral_add hcont0.intervalIntegrable hcont1.intervalIntegrable, h1] at hsum
    have hF0 : F h - F (-h) = 0 := by
      dsimp only [F]; rw [div_self hh.ne', neg_div, div_self hh.ne']; norm_num
    linarith only [hsum, hF0]
  have h4 : ∀ t ∈ Set.Icc (-h) h, |psiH' h t| ≤ 7 * h⁻¹ ^ 2 := by
    intro t ht; rw [hp1 t ht]
    have habs : |t / h| ≤ 1 := by rw [abs_div, abs_of_pos hh, div_le_one hh]; exact abs_le.mpr ht
    have hsq : (t / h) ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (abs_nonneg _) habs 2; simpa [sq_abs] using this
    have h1m : |1 - (t / h) ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (by linarith only [hsq])]; linarith only [sq_nonneg (t / h)]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow,
      abs_of_pos (inv_pos.mpr hh), abs_of_pos (by norm_num : (0 : ℝ) < 35 / 32),
      abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have h1m2 : |1 - (t / h) ^ 2| ^ 2 ≤ 1 := by nlinarith only [h1m, abs_nonneg (1 - (t / h) ^ 2)]
    have hprod : (35 / 32 : ℝ) * (6 * |t / h|) * |1 - (t / h) ^ 2| ^ 2 ≤ 7 := by
      have ha : 6 * |t / h| ≤ 6 := by linarith only [habs]
      nlinarith only [ha, h1m2, abs_nonneg (t / h)]
    have hh2 : 0 ≤ h⁻¹ ^ 2 := by positivity
    nlinarith only [hprod, hh2]
  have h5 : ∀ t ∈ Set.Icc (-h) h, |psiH'' h t| ≤ 35 * h⁻¹ ^ 3 := by
    intro t ht; rw [hp2 t ht]
    have habs : |t / h| ≤ 1 := by rw [abs_div, abs_of_pos hh, div_le_one hh]; exact abs_le.mpr ht
    have hsq : (t / h) ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (abs_nonneg _) habs 2; simpa [sq_abs] using this
    have h1m : |1 - (t / h) ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (by linarith only [hsq])]; linarith only [sq_nonneg (t / h)]
    have h30 : |30 * (t / h) ^ 2 - 6| ≤ 30 := by
      rw [abs_le]; constructor <;> linarith only [hsq, sq_nonneg (t / h)]
    rw [abs_mul, abs_mul, abs_mul, abs_pow,
      abs_of_pos (inv_pos.mpr hh), abs_of_pos (by norm_num : (0 : ℝ) < 35 / 32)]
    have hprod : (35 / 32 : ℝ) * |30 * (t / h) ^ 2 - 6| * |1 - (t / h) ^ 2| ≤ 35 := by
      nlinarith only [h30, h1m, abs_nonneg (30 * (t / h) ^ 2 - 6), abs_nonneg (1 - (t / h) ^ 2)]
    have hh3 : 0 ≤ h⁻¹ ^ 3 := by positivity
    nlinarith only [hprod, hh3]
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Scalar integration-by-parts identities for `t ↦ ψ_h(t) * exp(i ω t)` on `[-h, h]`. -/
lemma psiH_exp_ibp {h : ℝ} (hh : 0 < h) (ω : ℂ) :
    (∫ t in (-h)..h, ((psiH h t : ℝ) : ℂ) * (ω * Complex.exp (Complex.I * (t : ℂ) * ω))) =
      Complex.I * ∫ t in (-h)..h, ((psiH' h t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * ω) ∧
    (∫ t in (-h)..h, ((psiH' h t : ℝ) : ℂ) * (ω * Complex.exp (Complex.I * (t : ℂ) * ω))) =
      Complex.I * ∫ t in (-h)..h, ((psiH'' h t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * ω) := by
  obtain ⟨hp0, hp1, hp2⟩ := psiH_poly_on_Icc hh
  have hIcc : Set.uIcc (-h) h = Set.Icc (-h) h := Set.uIcc_of_le (by linarith only [hh])
  have hcont_exp : Continuous (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ) * ω)) :=
    Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  have hcont0 : ContinuousOn (fun t : ℝ => ((psiH h t : ℝ) : ℂ)) (Set.uIcc (-h) h) := by
    rw [hIcc]
    exact ContinuousOn.congr (f := fun t => (((h⁻¹ * ((35 / 32 : ℝ) * (1 - (t / h) ^ 2) ^ 3)) : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp_continuousOn (by fun_prop)) fun t ht => by rw [hp0 t ht]
  have hcont1 : ContinuousOn (fun t : ℝ => ((psiH' h t : ℝ) : ℂ)) (Set.uIcc (-h) h) := by
    rw [hIcc]
    exact ContinuousOn.congr
      (f := fun t => (((h⁻¹ ^ 2 * ((35 / 32 : ℝ) * (-6 * (t / h)) * (1 - (t / h) ^ 2) ^ 2)) : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp_continuousOn (by fun_prop)) fun t ht => by rw [hp1 t ht]
  have hcont2 : ContinuousOn (fun t : ℝ => ((psiH'' h t : ℝ) : ℂ)) (Set.uIcc (-h) h) := by
    rw [hIcc]
    exact ContinuousOn.congr
      (f := fun t => (((h⁻¹ ^ 3 * ((35 / 32 : ℝ) * (30 * (t / h) ^ 2 - 6) * (1 - (t / h) ^ 2))) : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp_continuousOn (by fun_prop)) fun t ht => by rw [hp2 t ht]
  constructor
  · let F (t : ℝ) : ℂ := ((h⁻¹ * ((35 / 32 : ℝ) * (1 - (t / h) ^ 2) ^ 3) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (t : ℂ) * ω)
    have hderiv : ∀ t ∈ Set.uIcc (-h) h,
        HasDerivAt F
          (((psiH' h t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * ω) +
            ((psiH h t : ℝ) : ℂ) * (Complex.I * ω * Complex.exp (Complex.I * (t : ℂ) * ω))) t := by
      intro t ht; rw [hIcc] at ht; rw [hp0 t ht, hp1 t ht]
      have hd : HasDerivAt (fun x : ℝ => x / h) (h⁻¹) t := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const h⁻¹
      have hψ : HasDerivAt (fun x : ℝ => ((h⁻¹ * ((35 / 32 : ℝ) * (1 - (x / h) ^ 2) ^ 3) : ℝ) : ℂ))
          (((h⁻¹ * ((35 / 32 : ℝ) * (-6 * (t / h)) * (1 - (t / h) ^ 2) ^ 2 * h⁻¹) : ℝ) : ℂ)) t := by
        simpa [Function.comp_def] using (((hasDerivAt_bumpPsi_poly (t / h)).comp t hd).const_mul h⁻¹).ofReal_comp
      have he : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ) * ω))
          (Complex.exp (Complex.I * (t : ℂ) * ω) * (Complex.I * 1 * ω)) t :=
        (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I).mul_const ω).cexp
      have hmul : HasDerivAt F
          (((h⁻¹ * ((35 / 32 : ℝ) * (-6 * (t / h)) * (1 - (t / h) ^ 2) ^ 2 * h⁻¹) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (t : ℂ) * ω) +
            ((h⁻¹ * ((35 / 32 : ℝ) * (1 - (t / h) ^ 2) ^ 3) : ℝ) : ℂ) *
              (Complex.exp (Complex.I * (t : ℂ) * ω) * (Complex.I * 1 * ω))) t :=
        hψ.mul he
      convert hmul using 1; push_cast; ring
    have hi1 : IntervalIntegrable (fun t : ℝ => ((psiH' h t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * ω))
        volume (-h) h := (hcont1.mul hcont_exp.continuousOn).intervalIntegrable
    have hi2 : IntervalIntegrable (fun t : ℝ => ((psiH h t : ℝ) : ℂ) * (Complex.I * ω * Complex.exp (Complex.I * (t : ℂ) * ω)))
        volume (-h) h := (hcont0.mul (continuousOn_const.mul hcont_exp.continuousOn)).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hi1.add hi2)
    have hF0 : F h - F (-h) = 0 := by
      dsimp only [F]; rw [div_self hh.ne', neg_div, div_self hh.ne']; norm_num
    rw [intervalIntegral.integral_add hi1 hi2, hF0] at hftc
    have hpull : (∫ t in (-h)..h, ((psiH h t : ℝ) : ℂ) * (Complex.I * ω * Complex.exp (Complex.I * (t : ℂ) * ω))) =
        Complex.I * ∫ t in (-h)..h, ((psiH h t : ℝ) : ℂ) * (ω * Complex.exp (Complex.I * (t : ℂ) * ω)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => by ring
    rw [hpull] at hftc
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (-Complex.I) * hftc + (∫ t in (-h)..h, ((psiH h t : ℝ) : ℂ) *
      (ω * Complex.exp (Complex.I * (t : ℂ) * ω))) * hI
  · let F (t : ℝ) : ℂ := ((h⁻¹ ^ 2 * ((35 / 32 : ℝ) * (-6 * (t / h)) * (1 - (t / h) ^ 2) ^ 2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (t : ℂ) * ω)
    have hderiv : ∀ t ∈ Set.uIcc (-h) h,
        HasDerivAt F
          (((psiH'' h t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * ω) +
            ((psiH' h t : ℝ) : ℂ) * (Complex.I * ω * Complex.exp (Complex.I * (t : ℂ) * ω))) t := by
      intro t ht; rw [hIcc] at ht; rw [hp1 t ht, hp2 t ht]
      have hd : HasDerivAt (fun x : ℝ => x / h) (h⁻¹) t := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const h⁻¹
      have hψ : HasDerivAt (fun x : ℝ => ((h⁻¹ ^ 2 * ((35 / 32 : ℝ) * (-6 * (x / h)) * (1 - (x / h) ^ 2) ^ 2) : ℝ) : ℂ))
          (((h⁻¹ ^ 2 * ((35 / 32 : ℝ) * (30 * (t / h) ^ 2 - 6) * (1 - (t / h) ^ 2) * h⁻¹) : ℝ) : ℂ)) t := by
        have hbase := (((hasDerivAt_bumpPsi'_poly (t / h)).comp t hd).const_mul (h⁻¹ ^ 2)).ofReal_comp
        exact hbase
      have he : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ) * ω))
          (Complex.exp (Complex.I * (t : ℂ) * ω) * (Complex.I * 1 * ω)) t :=
        (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I).mul_const ω).cexp
      have hmul : HasDerivAt F
          (((h⁻¹ ^ 2 * ((35 / 32 : ℝ) * (30 * (t / h) ^ 2 - 6) * (1 - (t / h) ^ 2) * h⁻¹) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (t : ℂ) * ω) +
            ((h⁻¹ ^ 2 * ((35 / 32 : ℝ) * (-6 * (t / h)) * (1 - (t / h) ^ 2) ^ 2) : ℝ) : ℂ) *
              (Complex.exp (Complex.I * (t : ℂ) * ω) * (Complex.I * 1 * ω))) t :=
        hψ.mul he
      convert hmul using 1; push_cast; ring
    have hi1 : IntervalIntegrable (fun t : ℝ => ((psiH'' h t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * ω))
        volume (-h) h := (hcont2.mul hcont_exp.continuousOn).intervalIntegrable
    have hi2 : IntervalIntegrable (fun t : ℝ => ((psiH' h t : ℝ) : ℂ) * (Complex.I * ω * Complex.exp (Complex.I * (t : ℂ) * ω)))
        volume (-h) h := (hcont1.mul (continuousOn_const.mul hcont_exp.continuousOn)).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hi1.add hi2)
    have hF0 : F h - F (-h) = 0 := by
      dsimp only [F]; rw [div_self hh.ne', neg_div, div_self hh.ne']; norm_num
    rw [intervalIntegral.integral_add hi1 hi2, hF0] at hftc
    have hpull : (∫ t in (-h)..h, ((psiH' h t : ℝ) : ℂ) * (Complex.I * ω * Complex.exp (Complex.I * (t : ℂ) * ω))) =
        Complex.I * ∫ t in (-h)..h, ((psiH' h t : ℝ) : ℂ) * (ω * Complex.exp (Complex.I * (t : ℂ) * ω)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => by ring
    rw [hpull] at hftc
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (-Complex.I) * hftc + (∫ t in (-h)..h, ((psiH' h t : ℝ) : ℂ) *
      (ω * Complex.exp (Complex.I * (t : ℂ) * ω))) * hI

end BumpKernel

/-! ### Section 2: Strip function `stripF`, smoothed `smoothG`, and IBP derivatives -/

section StripAndSmooth

private lemma continuous_trNorm_21_final {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (fun M : Matrix n n ℂ => trNorm M) := by
  rw [continuous_iff_continuousAt]
  intro M
  rw [Metric.continuousAt_iff]
  intro ε hε
  let Cdim : ℝ := (Fintype.card n : ℝ) + 1
  have hCdim : 0 < Cdim := by positivity
  refine ⟨ε / Cdim, div_pos hε hCdim, fun N hMN => ?_⟩
  rw [Real.dist_eq]
  have hdiff_le : ∀ A B : Matrix n n ℂ, trNorm A - trNorm B ≤ trNorm (A - B) := fun A B => by
    have h := trNorm_add_le (A - B) B; rw [sub_add_cancel] at h; linarith only [h]
  have htr_op : ∀ X : Matrix n n ℂ, trNorm X ≤ (Fintype.card n : ℝ) * opNorm X := fun X => by
    have h1 : trNorm (X * 1) ≤ hsNorm X * hsNorm (1 : Matrix n n ℂ) :=
      trNorm_mul_le_hsNorm_mul_hsNorm X 1
    rw [Matrix.mul_one] at h1
    have hhs1 : hsNorm (1 : Matrix n n ℂ) = Real.sqrt (Fintype.card n : ℝ) := by
      have hsq : (hsNorm (1 : Matrix n n ℂ)) ^ 2 = (Fintype.card n : ℝ) := by
        rw [hsNorm_sq_eq_sum_21]
        have hrow : ∀ a : n, ∑ b : n, ‖(1 : Matrix n n ℂ) a b‖ ^ 2 = 1 := fun a => by
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hba; simp [Ne.symm hba]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp [hrow]
      have := congr_arg Real.sqrt hsq
      rwa [Real.sqrt_sq (hsNorm_nonneg_21 _)] at this
    have hhsX : hsNorm X ≤ opNorm X * hsNorm (1 : Matrix n n ℂ) := by
      simpa [Matrix.mul_one] using hsNorm_mul_le_opNorm_mul_hsNorm_21 X 1
    have hmul := h1.trans (mul_le_mul_of_nonneg_right hhsX (hsNorm_nonneg_21 _))
    rw [hhs1, mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _), mul_comm] at hmul
    exact hmul
  have habs : |trNorm N - trNorm M| ≤ (Fintype.card n : ℝ) * dist N M := by
    rw [abs_le]
    have hnm : trNorm (N - M) ≤ (Fintype.card n : ℝ) * dist N M := by
      rw [dist_eq_norm]; exact htr_op (N - M)
    have hmn : trNorm (M - N) ≤ (Fintype.card n : ℝ) * dist N M := by
      rw [dist_comm, dist_eq_norm]; exact htr_op (M - N)
    exact ⟨by linarith only [hdiff_le M N, hmn], by linarith only [hdiff_le N M, hnm]⟩
  calc |trNorm N - trNorm M| ≤ (Fintype.card n : ℝ) * dist N M := habs
    _ < Cdim * (ε / Cdim) := by
        have h1 : (Fintype.card n : ℝ) * dist N M ≤ Cdim * dist N M :=
          mul_le_mul_of_nonneg_right (by dsimp only [Cdim]; linarith) dist_nonneg
        exact lt_of_le_of_lt h1 (mul_lt_mul_of_pos_left hMN hCdim)
    _ = ε := mul_div_cancel₀ ε hCdim.ne'

private lemma trNorm_intervalIntegral_le {n : Type*} [Fintype n] [DecidableEq n]
    {a b : ℝ} (hab : a ≤ b) {f : ℝ → Matrix n n ℂ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    trNorm (∫ t in a..b, f t) ≤ ∫ t in a..b, trNorm (f t) := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  have hf_on : IntegrableOn f (Set.Ioc a b) :=
    hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hfn_on : IntegrableOn (fun t => trNorm (f t)) (Set.Ioc a b) :=
    (continuous_trNorm_21_final.comp_continuousOn hf).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  exact trNorm_setIntegral_le measurableSet_Ioc hf_on hfn_on

private lemma trNorm_mul_unitary_21 {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : IsUnitaryMat U) (M : Matrix n n ℂ) :
    trNorm (M * U) = trNorm M := by
  rw [← trNorm_conjTranspose_21 (M * U), Matrix.conjTranspose_mul]
  have hUh : IsUnitaryMat Uᴴ := ⟨by simpa using hU.2, by simpa using hU.1⟩
  rw [trNorm_unitary_mul hUh Mᴴ, trNorm_conjTranspose_21]

private lemma trNorm_neg_21 {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    trNorm (-M) = trNorm M := by
  have h : -M = (-1 : ℂ) • M := by simp
  rw [h, trNorm_smul]; simp

private lemma opNorm_one_le_21 {n : Type*} [Fintype n] [DecidableEq n] :
    opNorm (1 : Matrix n n ℂ) ≤ 1 := by
  unfold opNorm
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => by simp

/-- Analytic strip matrix function `F_A(w) = ρ^w α_w(A) ρ^{1 - w}`. -/
noncomputable def stripF {n : Type*} [Fintype n] [DecidableEq n]
    (D ρ A : Matrix n n ℂ) (w : ℂ) : Matrix n n ℂ :=
  matExp (w • matLog ρ) * alphaConj D w A * matExp ((1 - w) • matLog ρ)

/-- Smoothed strip function `G(w) = ∫_{-h}^h ψ_h(t) F_A(w + i t) dt` and its IBP derivatives. -/
noncomputable def smoothG {n : Type*} [Fintype n] [DecidableEq n]
    (D ρ A : Matrix n n ℂ) (h : ℝ) (w : ℂ) : Matrix n n ℂ :=
  ∫ t in (-h)..h, ((psiH h t : ℝ) : ℂ) • stripF D ρ A (w + Complex.I * (t : ℂ))

noncomputable def smoothG' {n : Type*} [Fintype n] [DecidableEq n]
    (D ρ A : Matrix n n ℂ) (h : ℝ) (w : ℂ) : Matrix n n ℂ :=
  Complex.I • ∫ t in (-h)..h, ((psiH' h t : ℝ) : ℂ) • stripF D ρ A (w + Complex.I * (t : ℂ))

noncomputable def smoothG'' {n : Type*} [Fintype n] [DecidableEq n]
    (D ρ A : Matrix n n ℂ) (h : ℝ) (w : ℂ) : Matrix n n ℂ :=
  -(∫ t in (-h)..h, ((psiH'' h t : ℝ) : ℂ) • stripF D ρ A (w + Complex.I * (t : ℂ)))

/-- Spectral finite-sum exponential representation of `stripF D ρ A w`. -/
lemma stripF_eq_sum_exp {n : Type*} [Fintype n] [DecidableEq n]
    {D ρ : Matrix n n ℂ} (hD : D.IsHermitian) (hρ_pos : ρ.PosDef) (A : Matrix n n ℂ) :
    ∃ (ω : n × n × n × n → ℝ) (C : n × n × n × n → Matrix n n ℂ),
      ∀ w : ℂ, stripF D ρ A w =
        ∑ κ : n × n × n × n, Complex.exp (w * (ω κ : ℂ)) • C κ := by
  have hlogH : (matLog ρ).IsHermitian := cfc_isHermitian_poly hρ_pos.isHermitian Real.log
  let Uρ : Matrix n n ℂ := hρ_pos.isHermitian.eigenvectorUnitary
  let p : n → ℝ := hρ_pos.isHermitian.eigenvalues
  have hp_pos : ∀ i : n, 0 < p i := hρ_pos.eigenvalues_pos
  have hUρ1 : Uρ * Uρᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hρ_pos.isHermitian.eigenvectorUnitary.property
  have hUρ2 : Uρᴴ * Uρ = 1 := Matrix.mem_unitaryGroup_iff'.mp hρ_pos.isHermitian.eigenvectorUnitary.property
  have hexpρ : ∀ z : ℂ, matExp (z • matLog ρ) =
      Uρ * Matrix.diagonal (fun i => Complex.exp (z * (Real.log (p i) : ℂ))) * Uρᴴ := fun z => by
    have hlog : matLog ρ = Uρ * Matrix.diagonal (fun i => (Real.log (p i) : ℂ)) * Uρᴴ := by
      unfold matLog
      simpa [Uρ, p, Matrix.star_eq_conjTranspose] using cfc_eq_spectral_poly hρ_pos.isHermitian Real.log
    let uU : (Matrix n n ℂ)ˣ := ⟨Uρ, Uρᴴ, hUρ1, hUρ2⟩
    have hconj : z • matLog ρ = (uU : Matrix n n ℂ) *
        Matrix.diagonal (fun i => z * (Real.log (p i) : ℂ)) * (↑uU⁻¹ : Matrix n n ℂ) := by
      rw [hlog]
      ext i j
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, uU, Units.val_mk, Units.inv_mk,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by
        simp only [Matrix.diagonal, Matrix.of_apply]; split_ifs <;> ring
    unfold matExp
    rw [hconj, Matrix.exp_units_conj, Matrix.exp_diagonal, Pi.exp_def]
    simp only [← Complex.exp_eq_exp_ℂ]
    rfl
  let UD : Matrix n n ℂ := hD.eigenvectorUnitary
  let lam : n → ℝ := hD.eigenvalues
  let B : Matrix n n ℂ := UDᴴ * A * UD
  let ω : n × n × n × n → ℝ := fun ⟨i, j, a, b⟩ => Real.log (p i) - Real.log (p j) + (lam a - lam b)
  let C : n × n × n × n → Matrix n n ℂ := fun ⟨i, j, a, b⟩ =>
    Matrix.of fun r s =>
      Uρ r i * (Uρᴴ * UD) i a * B a b * (UDᴴ * Uρ) b j * (p j : ℂ) * Uρᴴ j s
  refine ⟨ω, C, fun w => ?_⟩
  unfold stripF
  rw [hexpρ w, hexpρ (1 - w), alphaConj_spectral hD w A]
  ext r s
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  let M1 : Matrix n n ℂ := Uρ * Matrix.diagonal (fun i => Complex.exp (w * (Real.log (p i) : ℂ)))
  let M2 : Matrix n n ℂ := (Uρᴴ * UD) *
    Matrix.of (fun a b => Complex.exp (w * ((lam a - lam b : ℝ) : ℂ)) * B a b) * (UDᴴ * Uρ)
  let M3 : Matrix n n ℂ := Matrix.diagonal (fun j => Complex.exp ((1 - w) * (Real.log (p j) : ℂ))) * Uρᴴ
  have hM1 : ∀ r i, M1 r i = Uρ r i * Complex.exp (w * (Real.log (p i) : ℂ)) := fun r i => by
    simp only [M1, Matrix.mul_diagonal]
  have hM3 : ∀ j s, M3 j s = Complex.exp ((1 - w) * (Real.log (p j) : ℂ)) * Uρᴴ j s := fun j s => by
    simp only [M3, Matrix.diagonal_mul]
  have hM2 : ∀ i j, M2 i j = ∑ a : n, ∑ b : n,
      (Uρᴴ * UD) i a * (Complex.exp (w * ((lam a - lam b : ℝ) : ℂ)) * B a b) * (UDᴴ * Uρ) b j := fun i j => by
    have hmul3 : ∀ (X Y Z : Matrix n n ℂ), (X * Y * Z) i j = ∑ a : n, ∑ b : n, X i a * Y a b * Z b j := by
      intro X Y Z
      simp only [Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_comm
    exact hmul3 (Uρᴴ * UD) (Matrix.of (fun a b => Complex.exp (w * ((lam a - lam b : ℝ) : ℂ)) * B a b)) (UDᴴ * Uρ)
  have hL :
      ((Uρ * Matrix.diagonal (fun i => Complex.exp (w * (Real.log (p i) : ℂ))) * Uρᴴ) *
        (UD * Matrix.of (fun a b => Complex.exp (w * ((lam a - lam b : ℝ) : ℂ)) * B a b) * UDᴴ) *
        (Uρ * Matrix.diagonal (fun j => Complex.exp ((1 - w) * (Real.log (p j) : ℂ))) * Uρᴴ)) r s =
      ∑ i : n, ∑ j : n, ∑ a : n, ∑ b : n,
        Complex.exp (w * (Real.log (p i) : ℂ)) *
        Complex.exp (w * ((lam a - lam b : ℝ) : ℂ)) *
        Complex.exp ((1 - w) * (Real.log (p j) : ℂ)) *
        (Uρ r i * (Uρᴴ * UD) i a * B a b * (UDᴴ * Uρ) b j * Uρᴴ j s) := by
    have hassoc :
        (Uρ * Matrix.diagonal (fun i => Complex.exp (w * (Real.log (p i) : ℂ))) * Uρᴴ) *
          (UD * Matrix.of (fun a b => Complex.exp (w * ((lam a - lam b : ℝ) : ℂ)) * B a b) * UDᴴ) *
          (Uρ * Matrix.diagonal (fun j => Complex.exp ((1 - w) * (Real.log (p j) : ℂ))) * Uρᴴ) =
        M1 * M2 * M3 := by
      dsimp only [M1, M2, M3]; simp only [Matrix.mul_assoc]
    rw [hassoc]
    calc (M1 * M2 * M3) r s
        = ∑ j : n, (∑ i : n, M1 r i * M2 i j) * M3 j s := by simp only [Matrix.mul_apply]
      _ = ∑ i : n, ∑ j : n, M1 r i * M2 i j * M3 j s := by
            simp_rw [Finset.sum_mul]; exact Finset.sum_comm
      _ = ∑ i : n, ∑ j : n, ∑ a : n, ∑ b : n,
            Complex.exp (w * (Real.log (p i) : ℂ)) *
            Complex.exp (w * ((lam a - lam b : ℝ) : ℂ)) *
            Complex.exp ((1 - w) * (Real.log (p j) : ℂ)) *
            (Uρ r i * (Uρᴴ * UD) i a * B a b * (UDᴴ * Uρ) b j * Uρᴴ j s) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hM1, hM2, hM3]
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  change ((Uρ * Matrix.diagonal (fun i => Complex.exp (w * (Real.log (p i) : ℂ))) * Uρᴴ) *
      (UD * Matrix.of (fun a b => Complex.exp (w * ((lam a - lam b : ℝ) : ℂ)) * B a b) * UDᴴ) *
      (Uρ * Matrix.diagonal (fun j => Complex.exp ((1 - w) * (Real.log (p j) : ℂ))) * Uρᴴ)) r s = _
  have hR : (∑ κ : n × n × n × n, Complex.exp (w * (ω κ : ℂ)) * C κ r s) =
      ∑ i : n, ∑ j : n, ∑ a : n, ∑ b : n,
        Complex.exp (w * (ω (i, j, a, b) : ℂ)) * C (i, j, a, b) r s := by
    simp only [Fintype.sum_prod_type]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  dsimp only [ω, C, Matrix.of_apply]
  have hexp_j : Complex.exp ((1 - w) * (Real.log (p j) : ℂ)) =
      Complex.exp (-(w * (Real.log (p j) : ℂ))) * (p j : ℂ) := by
    rw [sub_mul, one_mul, sub_eq_add_neg, Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log (hp_pos j), mul_comm]
  rw [hexp_j]
  have hexp_comb :
      Complex.exp (w * (Real.log (p i) : ℂ)) * Complex.exp (w * ((lam a - lam b : ℝ) : ℂ)) *
        Complex.exp (-(w * (Real.log (p j) : ℂ))) =
      Complex.exp (w * ((Real.log (p i) - Real.log (p j) + (lam a - lam b) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  calc Complex.exp (w * ↑(Real.log (p i))) * Complex.exp (w * ↑(lam a - lam b)) *
        (Complex.exp (-(w * ↑(Real.log (p j)))) * ↑(p j)) *
        (Uρ r i * (Uρᴴ * UD) i a * B a b * (UDᴴ * Uρ) b j * Uρᴴ j s)
      = (Complex.exp (w * ↑(Real.log (p i))) * Complex.exp (w * ↑(lam a - lam b)) *
          Complex.exp (-(w * ↑(Real.log (p j))))) *
        (Uρ r i * (Uρᴴ * UD) i a * B a b * (UDᴴ * Uρ) b j * ↑(p j) * Uρᴴ j s) := by ring
    _ = _ := by rw [hexp_comb]

lemma continuous_stripF {n : Type*} [Fintype n] [DecidableEq n]
    {D ρ : Matrix n n ℂ} (hD : D.IsHermitian) (hρ_pos : ρ.PosDef) (A : Matrix n n ℂ) :
    Continuous (stripF D ρ A) := by
  obtain ⟨ω, C, hsum⟩ := stripF_eq_sum_exp hD hρ_pos A
  have hfun : stripF D ρ A = fun w => ∑ κ : n × n × n × n, Complex.exp (w * (ω κ : ℂ)) • C κ :=
    funext hsum
  rw [hfun]
  exact continuous_finsetSum _ fun κ _ =>
    (Complex.continuous_exp.comp (continuous_id.mul continuous_const)).smul continuous_const

private lemma hasDerivAt_finset_sum_21 {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → 𝕜 → E) (f' : ι → E) (x : 𝕜)
    (h : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, f' i) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : E)
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Holomorphicity and IBP derivatives `G'`, `G''` of `smoothG D ρ A h`. -/
lemma smoothG_hasDerivAt {n : Type*} [Fintype n] [DecidableEq n]
    {D ρ : Matrix n n ℂ} (hD : D.IsHermitian) (hρ_pos : ρ.PosDef) (A : Matrix n n ℂ)
    {h : ℝ} (hh : 0 < h) (w : ℂ) :
    HasDerivAt (smoothG D ρ A h) (smoothG' D ρ A h w) w ∧
    HasDerivAt (smoothG' D ρ A h) (smoothG'' D ρ A h w) w := by
  obtain ⟨ω, C, hsum⟩ := stripF_eq_sum_exp hD hρ_pos A
  obtain ⟨hp0, hp1, hp2⟩ := psiH_poly_on_Icc hh
  have hIcc : Set.uIcc (-h) h = Set.Icc (-h) h := Set.uIcc_of_le (by linarith only [hh])
  have hcont0 : ContinuousOn (fun t : ℝ => ((psiH h t : ℝ) : ℂ)) (Set.uIcc (-h) h) := by
    rw [hIcc]
    exact ContinuousOn.congr
      (f := fun t => (((h⁻¹ * ((35 / 32 : ℝ) * (1 - (t / h) ^ 2) ^ 3)) : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp_continuousOn (by fun_prop)) fun t ht => by rw [hp0 t ht]
  have hcont1 : ContinuousOn (fun t : ℝ => ((psiH' h t : ℝ) : ℂ)) (Set.uIcc (-h) h) := by
    rw [hIcc]
    exact ContinuousOn.congr
      (f := fun t => (((h⁻¹ ^ 2 * ((35 / 32 : ℝ) * (-6 * (t / h)) * (1 - (t / h) ^ 2) ^ 2)) : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp_continuousOn (by fun_prop)) fun t ht => by rw [hp1 t ht]
  have hcont2 : ContinuousOn (fun t : ℝ => ((psiH'' h t : ℝ) : ℂ)) (Set.uIcc (-h) h) := by
    rw [hIcc]
    exact ContinuousOn.congr
      (f := fun t => (((h⁻¹ ^ 3 * ((35 / 32 : ℝ) * (30 * (t / h) ^ 2 - 6) * (1 - (t / h) ^ 2))) : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp_continuousOn (by fun_prop)) fun t ht => by rw [hp2 t ht]
  have hcont_exp : ∀ κ, Continuous (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ) * (ω κ : ℂ))) :=
    fun κ => Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  have hG_rep : ∀ z : ℂ, smoothG D ρ A h z =
      ∑ κ : n × n × n × n,
        (Complex.exp (z * (ω κ : ℂ)) *
          ∫ t in (-h)..h, ((psiH h t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (ω κ : ℂ))) • C κ := by
    intro z; unfold smoothG
    have hpt : ∀ t : ℝ, ((psiH h t : ℝ) : ℂ) • stripF D ρ A (z + Complex.I * (t : ℂ)) =
        ∑ κ : n × n × n × n,
          (((psiH h t : ℝ) : ℂ) * (Complex.exp (z * (ω κ : ℂ)) *
            Complex.exp (Complex.I * (t : ℂ) * (ω κ : ℂ)))) • C κ := fun t => by
      rw [hsum (z + Complex.I * (t : ℂ)), Finset.smul_sum]
      refine Finset.sum_congr rfl fun κ _ => ?_
      rw [smul_smul, show (z + Complex.I * (t : ℂ)) * (ω κ : ℂ) =
        z * (ω κ : ℂ) + Complex.I * (t : ℂ) * (ω κ : ℂ) by ring, Complex.exp_add]
    simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun κ _ => ?_
      rw [intervalIntegral.integral_smul_const]
      congr 1
      have hpull : (fun t : ℝ => ((psiH h t : ℝ) : ℂ) * (Complex.exp (z * (ω κ : ℂ)) *
          Complex.exp (Complex.I * (t : ℂ) * (ω κ : ℂ)))) =
          fun t => Complex.exp (z * (ω κ : ℂ)) * (((psiH h t : ℝ) : ℂ) *
            Complex.exp (Complex.I * (t : ℂ) * (ω κ : ℂ))) := funext fun t => by ring
      rw [hpull, intervalIntegral.integral_const_mul]
    · intro κ _
      exact ((hcont0.mul (continuousOn_const.mul (hcont_exp κ).continuousOn)).smul
        continuousOn_const).intervalIntegrable
  have hG'_rep : ∀ z : ℂ, smoothG' D ρ A h z =
      ∑ κ : n × n × n × n,
        (Complex.I * Complex.exp (z * (ω κ : ℂ)) *
          ∫ t in (-h)..h, ((psiH' h t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (ω κ : ℂ))) • C κ := by
    intro z; unfold smoothG'
    have hpt : ∀ t : ℝ, ((psiH' h t : ℝ) : ℂ) • stripF D ρ A (z + Complex.I * (t : ℂ)) =
        ∑ κ : n × n × n × n,
          (((psiH' h t : ℝ) : ℂ) * (Complex.exp (z * (ω κ : ℂ)) *
            Complex.exp (Complex.I * (t : ℂ) * (ω κ : ℂ)))) • C κ := fun t => by
      rw [hsum (z + Complex.I * (t : ℂ)), Finset.smul_sum]
      refine Finset.sum_congr rfl fun κ _ => ?_
      rw [smul_smul, show (z + Complex.I * (t : ℂ)) * (ω κ : ℂ) =
        z * (ω κ : ℂ) + Complex.I * (t : ℂ) * (ω κ : ℂ) by ring, Complex.exp_add]
    simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum, Finset.smul_sum]
    · refine Finset.sum_congr rfl fun κ _ => ?_
      rw [intervalIntegral.integral_smul_const, smul_smul]
      congr 1
      have hpull : (fun t : ℝ => ((psiH' h t : ℝ) : ℂ) * (Complex.exp (z * (ω κ : ℂ)) *
          Complex.exp (Complex.I * (t : ℂ) * (ω κ : ℂ)))) =
          fun t => Complex.exp (z * (ω κ : ℂ)) * (((psiH' h t : ℝ) : ℂ) *
            Complex.exp (Complex.I * (t : ℂ) * (ω κ : ℂ))) := funext fun t => by ring
      rw [hpull, intervalIntegral.integral_const_mul]; ring
    · intro κ _
      exact ((hcont1.mul (continuousOn_const.mul (hcont_exp κ).continuousOn)).smul
        continuousOn_const).intervalIntegrable
  have hG''_rep : ∀ z : ℂ, smoothG'' D ρ A h z =
      ∑ κ : n × n × n × n,
        (-(Complex.exp (z * (ω κ : ℂ)) *
          ∫ t in (-h)..h, ((psiH'' h t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (ω κ : ℂ)))) • C κ := by
    intro z; unfold smoothG''
    have hpt : ∀ t : ℝ, ((psiH'' h t : ℝ) : ℂ) • stripF D ρ A (z + Complex.I * (t : ℂ)) =
        ∑ κ : n × n × n × n,
          (((psiH'' h t : ℝ) : ℂ) * (Complex.exp (z * (ω κ : ℂ)) *
            Complex.exp (Complex.I * (t : ℂ) * (ω κ : ℂ)))) • C κ := fun t => by
      rw [hsum (z + Complex.I * (t : ℂ)), Finset.smul_sum]
      refine Finset.sum_congr rfl fun κ _ => ?_
      rw [smul_smul, show (z + Complex.I * (t : ℂ)) * (ω κ : ℂ) =
        z * (ω κ : ℂ) + Complex.I * (t : ℂ) * (ω κ : ℂ) by ring, Complex.exp_add]
    simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum, ← Finset.sum_neg_distrib]
    · refine Finset.sum_congr rfl fun κ _ => ?_
      rw [intervalIntegral.integral_smul_const, ← neg_smul]
      congr 1; congr 1
      have hpull : (fun t : ℝ => ((psiH'' h t : ℝ) : ℂ) * (Complex.exp (z * (ω κ : ℂ)) *
          Complex.exp (Complex.I * (t : ℂ) * (ω κ : ℂ)))) =
          fun t => Complex.exp (z * (ω κ : ℂ)) * (((psiH'' h t : ℝ) : ℂ) *
            Complex.exp (Complex.I * (t : ℂ) * (ω κ : ℂ))) := funext fun t => by ring
      rw [hpull, intervalIntegral.integral_const_mul]
    · intro κ _
      exact ((hcont2.mul (continuousOn_const.mul (hcont_exp κ).continuousOn)).smul
        continuousOn_const).intervalIntegrable
  constructor
  · have hfun : smoothG D ρ A h = fun z => ∑ κ : n × n × n × n,
        (Complex.exp (z * (ω κ : ℂ)) *
          ∫ t in (-h)..h, ((psiH h t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (ω κ : ℂ))) • C κ :=
      funext hG_rep
    rw [hfun, hG'_rep w]
    refine hasDerivAt_finset_sum_21 Finset.univ _ _ w fun κ _ => ?_
    have he : HasDerivAt (fun z : ℂ => Complex.exp (z * (ω κ : ℂ)))
        (Complex.exp (w * (ω κ : ℂ)) * (ω κ : ℂ)) w := by
      simpa using ((hasDerivAt_id w).mul_const (ω κ : ℂ)).cexp
    have hsmul := (he.mul_const (∫ t in (-h)..h,
      ((psiH h t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (ω κ : ℂ)))).smul_const (C κ)
    convert hsmul using 2
    have hibp := (psiH_exp_ibp hh (ω κ : ℂ)).1
    have hpull : (∫ t in (-h)..h, ((psiH h t : ℝ) : ℂ) * ((ω κ : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (ω κ : ℂ)))) =
        (ω κ : ℂ) * ∫ t in (-h)..h, ((psiH h t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (ω κ : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => by ring
    rw [hpull] at hibp
    calc Complex.I * Complex.exp (w * ↑(ω κ)) *
          ∫ t in (-h)..h, ↑(psiH' h t) * Complex.exp (Complex.I * ↑t * ↑(ω κ))
        = Complex.exp (w * ↑(ω κ)) *
          (Complex.I * ∫ t in (-h)..h, ↑(psiH' h t) * Complex.exp (Complex.I * ↑t * ↑(ω κ))) := by ring
      _ = Complex.exp (w * ↑(ω κ)) *
          ((ω κ : ℂ) * ∫ t in (-h)..h, ↑(psiH h t) * Complex.exp (Complex.I * ↑t * ↑(ω κ))) := by rw [← hibp]
      _ = Complex.exp (w * ↑(ω κ)) * ↑(ω κ) *
          ∫ t in (-h)..h, ↑(psiH h t) * Complex.exp (Complex.I * ↑t * ↑(ω κ)) := by ring
  · have hfun : smoothG' D ρ A h = fun z => ∑ κ : n × n × n × n,
        (Complex.I * Complex.exp (z * (ω κ : ℂ)) *
          ∫ t in (-h)..h, ((psiH' h t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (ω κ : ℂ))) • C κ :=
      funext hG'_rep
    rw [hfun, hG''_rep w]
    refine hasDerivAt_finset_sum_21 Finset.univ _ _ w fun κ _ => ?_
    have he : HasDerivAt (fun z : ℂ => Complex.I * Complex.exp (z * (ω κ : ℂ)))
        (Complex.I * (Complex.exp (w * (ω κ : ℂ)) * (ω κ : ℂ))) w := by
      simpa using (((hasDerivAt_id w).mul_const (ω κ : ℂ)).cexp).const_mul Complex.I
    have hsmul := (he.mul_const (∫ t in (-h)..h,
      ((psiH' h t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (ω κ : ℂ)))).smul_const (C κ)
    convert hsmul using 2
    have hibp := (psiH_exp_ibp hh (ω κ : ℂ)).2
    have hpull : (∫ t in (-h)..h, ((psiH' h t : ℝ) : ℂ) * ((ω κ : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (ω κ : ℂ)))) =
        (ω κ : ℂ) * ∫ t in (-h)..h, ((psiH' h t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (ω κ : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => by ring
    rw [hpull] at hibp
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc -(Complex.exp (w * ↑(ω κ)) *
          ∫ t in (-h)..h, ↑(psiH'' h t) * Complex.exp (Complex.I * ↑t * ↑(ω κ)))
        = Complex.I * Complex.exp (w * ↑(ω κ)) *
          (Complex.I * ∫ t in (-h)..h, ↑(psiH'' h t) * Complex.exp (Complex.I * ↑t * ↑(ω κ))) := by
            linear_combination -Complex.exp (w * ↑(ω κ)) *
              (∫ t in (-h)..h, ↑(psiH'' h t) * Complex.exp (Complex.I * ↑t * ↑(ω κ))) * hI2
      _ = Complex.I * Complex.exp (w * ↑(ω κ)) *
          ((ω κ : ℂ) * ∫ t in (-h)..h, ↑(psiH' h t) * Complex.exp (Complex.I * ↑t * ↑(ω κ))) := by rw [← hibp]
      _ = Complex.I * (Complex.exp (w * ↑(ω κ)) * ↑(ω κ)) *
          ∫ t in (-h)..h, ↑(psiH' h t) * Complex.exp (Complex.I * ↑t * ↑(ω κ)) := by ring

lemma continuous_smoothG {n : Type*} [Fintype n] [DecidableEq n]
    {D ρ : Matrix n n ℂ} (hD : D.IsHermitian) (hρ_pos : ρ.PosDef) (A : Matrix n n ℂ)
    {h : ℝ} (hh : 0 < h) : Continuous (smoothG D ρ A h) :=
  continuous_iff_continuousAt.mpr fun w => (smoothG_hasDerivAt hD hρ_pos A hh w).1.continuousAt

end StripAndSmooth

/-! ### Section 3: `csc²` integral split, FTC shift, replacement `X → U`, and Taylor expansion -/

section StripEstimateAndTaylor

private lemma hasDerivAt_sinh_21 (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  have h1 : HasDerivAt (fun t : ℝ => (Real.exp t - Real.exp (-t)) / 2)
      ((Real.exp x - Real.exp (-x) * (-1)) / 2) x :=
    ((Real.hasDerivAt_exp x).sub ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).div_const 2
  have hfun : (fun t : ℝ => (Real.exp t - Real.exp (-t)) / 2) = Real.sinh :=
    funext fun t => (Real.sinh_eq t).symm
  rw [hfun] at h1
  convert h1 using 1
  rw [Real.cosh_eq]; ring

private lemma sinh_ge_self_of_nonneg {u : ℝ} (hu : 0 ≤ u) : u ≤ Real.sinh u := by
  have hmono : MonotoneOn (fun x : ℝ => Real.sinh x - x) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (Real.continuous_sinh.sub continuous_id).continuousOn
      (fun x _ => ((hasDerivAt_sinh_21 x).sub (hasDerivAt_id x)).differentiableAt.differentiableWithinAt)
      fun x _ => by
        have hd : HasDerivAt (fun t : ℝ => Real.sinh t - t) (Real.cosh x - 1) x :=
          (hasDerivAt_sinh_21 x).sub (hasDerivAt_id x)
        rw [hd.deriv, Real.cosh_eq]
        have h1 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
        have h2 : 0 ≤ (Real.exp x - 1) ^ 2 * Real.exp (-x) :=
          mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
        have h3 : (Real.exp x - 1) ^ 2 * Real.exp (-x) = Real.exp x - 2 + Real.exp (-x) := by
          linear_combination (Real.exp x - 2) * h1
        linarith only [h2, h3]
  have h0 := hmono (Set.self_mem_Ici) hu hu
  simp only [Real.sinh_zero, sub_self] at h0
  linarith only [h0]

/-- `csc²` integral split on `|v| ≤ Vcut` and `|v| > Vcut`. -/
private lemma csc2_integral_bound {n : Type} [Fintype n] [DecidableEq n]
    (G : ℂ → Matrix n n ℂ) {M δ Vcut x : ℝ}
    (hM : 0 < M) (hδ : 0 ≤ δ) (hVcut : 1 ≤ Vcut) (hx0 : 0 < x) (hx1 : x ≤ 1 / 2)
    (hG_cont : Continuous G)
    (hG_bd : ∀ v : ℝ, trNorm (G (Complex.I * (v : ℂ)) - G (1 + Complex.I * (v : ℂ))) ≤ 2 * M)
    (hG_in : ∀ v : ℝ, |v| ≤ Vcut →
      trNorm (G (Complex.I * (v : ℂ)) - G (1 + Complex.I * (v : ℂ))) ≤ δ) :
    (Real.pi / 2) * ∫ v : ℝ,
      trNorm (G (Complex.I * (v : ℂ)) - G (1 + Complex.I * (v : ℂ))) /
        (Real.sin (Real.pi * x) ^ 2 + Real.sinh (Real.pi * v) ^ 2) ≤
      x⁻¹ * δ + 16 * M * Real.exp (-2 * Real.pi * Vcut) := by
  have hsin_lb : 2 * x ≤ Real.sin (Real.pi * x) := by
    have h := Real.mul_le_sin (x := Real.pi * x) (by positivity) (by nlinarith only [hx1, Real.pi_pos])
    have heq : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp [Real.pi_ne_zero]
    linarith only [h, heq]
  have hsin_sq : 4 * x ^ 2 ≤ Real.sin (Real.pi * x) ^ 2 := by nlinarith only [hsin_lb, hx0]
  have hsinh_lb : ∀ v : ℝ, (Real.pi * v) ^ 2 ≤ Real.sinh (Real.pi * v) ^ 2 := fun v => by
    have habs : Real.pi * |v| ≤ |Real.sinh (Real.pi * v)| := by
      have h1 := sinh_ge_self_of_nonneg (mul_nonneg Real.pi_pos.le (abs_nonneg v))
      rcases le_total 0 v with hv | hv
      · rw [abs_of_nonneg hv] at h1 ⊢
        exact h1.trans (le_abs_self _)
      · rw [abs_of_nonpos hv, mul_neg, Real.sinh_neg] at h1
        rw [abs_of_nonpos hv, mul_neg]
        exact h1.trans (neg_le_abs _)
    have hsq := pow_le_pow_left₀ (by positivity) habs 2
    simpa [mul_pow, sq_abs] using hsq
  have hsinh_exp : ∀ v : ℝ, Vcut < |v| →
      Real.exp (2 * Real.pi * |v|) / 16 ≤ Real.sinh (Real.pi * v) ^ 2 := fun v hv => by
    have hv1 : 1 ≤ |v| := by linarith only [hVcut, hv]
    have hu : 3 ≤ Real.pi * |v| := by nlinarith only [hv1, Real.pi_gt_three]
    have h2u : (2 : ℝ) ≤ Real.exp (2 * (Real.pi * |v|)) := by
      have h1 := Real.add_one_le_exp (2 * (Real.pi * |v|))
      linarith only [h1, hu]
    have hneg : Real.exp (-(Real.pi * |v|)) ≤ (1 / 2 : ℝ) * Real.exp (Real.pi * |v|) := by
      have hmul : Real.exp (-(Real.pi * |v|)) * Real.exp (Real.pi * |v|) = 1 := by
        rw [← Real.exp_add]; simp
      have hsq : Real.exp (Real.pi * |v|) * Real.exp (Real.pi * |v|) = Real.exp (2 * (Real.pi * |v|)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hep : 0 < Real.exp (Real.pi * |v|) := Real.exp_pos _
      nlinarith only [hmul, hsq, h2u, hep]
    have hsinh_pos : Real.exp (Real.pi * |v|) / 4 ≤ |Real.sinh (Real.pi * v)| := by
      have hsh : Real.sinh (Real.pi * |v|) = (Real.exp (Real.pi * |v|) - Real.exp (-(Real.pi * |v|))) / 2 :=
        Real.sinh_eq (Real.pi * |v|)
      have hge : Real.exp (Real.pi * |v|) / 4 ≤ Real.sinh (Real.pi * |v|) := by linarith only [hsh, hneg]
      rcases le_total 0 v with hvn | hvn
      · rw [abs_of_nonneg hvn] at hge ⊢; exact hge.trans (le_abs_self _)
      · rw [abs_of_nonpos hvn, mul_neg, Real.sinh_neg] at hge
        rw [abs_of_nonpos hvn, mul_neg]
        exact hge.trans (neg_le_abs _)
    have hsq := pow_le_pow_left₀ (by positivity) hsinh_pos 2
    rw [div_pow, ← Real.exp_nat_mul] at hsq
    have hring : ((2 : ℕ) : ℝ) * (Real.pi * |v|) = 2 * Real.pi * |v| := by push_cast; ring
    rw [hring, sq_abs] at hsq
    linarith only [hsq]
  let f (v : ℝ) : ℝ :=
    trNorm (G (Complex.I * (v : ℂ)) - G (1 + Complex.I * (v : ℂ))) /
      (Real.sin (Real.pi * x) ^ 2 + Real.sinh (Real.pi * v) ^ 2)
  let g₁ (v : ℝ) : ℝ := Set.indicator (Set.Icc (-Vcut) Vcut)
    (fun t => δ / (4 * x ^ 2 + (Real.pi * t) ^ 2)) v
  let g₂a (v : ℝ) : ℝ :=
    Set.indicator (Set.Ioi Vcut) (fun t => 32 * M * Real.exp (-(2 * Real.pi) * t)) v
  let g₂ (v : ℝ) : ℝ := g₂a v + g₂a (-v)
  have hf_nn : ∀ v : ℝ, 0 ≤ f v := fun v => div_nonneg (trNorm_nonneg _) (by positivity)
  have hf_le : ∀ v : ℝ, f v ≤ g₁ v + g₂ v := fun v => by
    have hden_pos : 0 < Real.sin (Real.pi * x) ^ 2 + Real.sinh (Real.pi * v) ^ 2 := by
      have : 0 < 4 * x ^ 2 := by positivity
      linarith only [this, hsin_sq, sq_nonneg (Real.sinh (Real.pi * v))]
    by_cases hv : |v| ≤ Vcut
    · have hmem : v ∈ Set.Icc (-Vcut) Vcut := abs_le.mp hv
      have hnot1 : v ∉ Set.Ioi Vcut := by simp [Set.mem_Ioi]; linarith only [hmem.2]
      have hnot2 : -v ∉ Set.Ioi Vcut := by simp [Set.mem_Ioi]; linarith only [hmem.1]
      simp only [g₁, g₂, g₂a, Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot1,
        Set.indicator_of_notMem hnot2, add_zero]
      have hden_ge : 4 * x ^ 2 + (Real.pi * v) ^ 2 ≤
          Real.sin (Real.pi * x) ^ 2 + Real.sinh (Real.pi * v) ^ 2 :=
        add_le_add hsin_sq (hsinh_lb v)
      calc f v ≤ δ / (Real.sin (Real.pi * x) ^ 2 + Real.sinh (Real.pi * v) ^ 2) :=
            div_le_div_of_nonneg_right (hG_in v hv) hden_pos.le
        _ ≤ δ / (4 * x ^ 2 + (Real.pi * v) ^ 2) :=
            div_le_div_of_nonneg_left hδ (by positivity) hden_ge
    · push Not at hv
      have hnot : v ∉ Set.Icc (-Vcut) Vcut := fun h => by linarith only [abs_le.mpr h, hv]
      have hden_ge : Real.exp (2 * Real.pi * |v|) / 16 ≤
          Real.sin (Real.pi * x) ^ 2 + Real.sinh (Real.pi * v) ^ 2 := by
        linarith only [hsinh_exp v hv, sq_nonneg (Real.sin (Real.pi * x))]
      have hdiv : f v ≤ 32 * M * Real.exp (-2 * Real.pi * |v|) := by
        calc f v ≤ (2 * M) / (Real.sin (Real.pi * x) ^ 2 + Real.sinh (Real.pi * v) ^ 2) :=
              div_le_div_of_nonneg_right (hG_bd v) hden_pos.le
          _ ≤ (2 * M) / (Real.exp (2 * Real.pi * |v|) / 16) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
          _ = 32 * M * Real.exp (-2 * Real.pi * |v|) := by
              rw [show -2 * Real.pi * |v| = -(2 * Real.pi * |v|) by ring, Real.exp_neg]
              field_simp [(Real.exp_pos _).ne']; ring
      simp only [g₁, g₂, g₂a, Set.indicator_of_notMem hnot, zero_add]
      rcases lt_or_gt_of_ne (show v ≠ 0 by intro h0; subst h0; simp at hv; linarith only [hv, hVcut]) with hvn | hvp
      · have hv_neg : Vcut < -v := by rw [abs_of_neg hvn] at hv; exact hv
        have hnot1 : v ∉ Set.Ioi Vcut := by simp [Set.mem_Ioi]; linarith only [hv_neg, hVcut]
        have hmem2 : -v ∈ Set.Ioi Vcut := hv_neg
        simp only [Set.indicator_of_notMem hnot1, Set.indicator_of_mem hmem2, zero_add]
        rw [abs_of_neg hvn] at hdiv
        exact hdiv.trans_eq (by congr 2; ring)
      · have hv_pos : Vcut < v := by rw [abs_of_pos hvp] at hv; exact hv
        have hmem1 : v ∈ Set.Ioi Vcut := hv_pos
        have hnot2 : -v ∉ Set.Ioi Vcut := by simp [Set.mem_Ioi]; linarith only [hv_pos, hVcut]
        simp only [Set.indicator_of_mem hmem1, Set.indicator_of_notMem hnot2, add_zero]
        rw [abs_of_pos hvp] at hdiv
        exact hdiv.trans_eq (by congr 2; ring)
  have hg₁_int : Integrable g₁ := by
    rw [MeasureTheory.integrable_indicator_iff measurableSet_Icc]
    have hcont : ContinuousOn (fun t : ℝ => δ / (4 * x ^ 2 + (Real.pi * t) ^ 2)) (Set.Icc (-Vcut) Vcut) :=
      ContinuousOn.div continuousOn_const (by fun_prop) fun t _ => by positivity
    exact hcont.integrableOn_Icc
  have hg₂a_int : Integrable g₂a := by
    rw [MeasureTheory.integrable_indicator_iff measurableSet_Ioi]
    exact (integrableOn_exp_mul_Ioi (a := -(2 * Real.pi)) (by linarith only [Real.pi_pos]) Vcut).const_mul (32 * M)
  have hg₂b_int : Integrable (fun v => g₂a (-v)) := hg₂a_int.comp_neg
  have hg₂_int : Integrable g₂ := hg₂a_int.add hg₂b_int
  have hf_cont : Continuous f := by
    refine Continuous.div ?_ (by fun_prop) fun v => by
      have : 0 < 4 * x ^ 2 := by positivity
      linarith only [this, hsin_sq, sq_nonneg (Real.sinh (Real.pi * v))]
    exact continuous_trNorm_21_final.comp
      ((hG_cont.comp (continuous_const.mul Complex.continuous_ofReal)).sub
        (hG_cont.comp (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))))
  have hf_int : Integrable f :=
    (hg₁_int.add hg₂_int).mono' hf_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => by rw [Real.norm_of_nonneg (hf_nn v)]; exact hf_le v)
  have hint_g₁ : ∫ v : ℝ, g₁ v ≤ δ / (2 * x) := by
    rw [MeasureTheory.integral_indicator measurableSet_Icc,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith only [hVcut])]
    let F (t : ℝ) : ℝ := δ * ((2 * Real.pi * x)⁻¹ * Real.arctan (Real.pi * t / (2 * x)))
    have hderiv : ∀ t ∈ Set.uIcc (-Vcut) Vcut,
        HasDerivAt F (δ / (4 * x ^ 2 + (Real.pi * t) ^ 2)) t := fun t _ => by
      have ha : HasDerivAt (fun s : ℝ => Real.pi * s / (2 * x)) (Real.pi / (2 * x)) t := by
        simpa [div_eq_mul_inv, mul_assoc] using ((hasDerivAt_id t).const_mul Real.pi).div_const (2 * x)
      have hb := ((Real.hasDerivAt_arctan (Real.pi * t / (2 * x))).comp t ha).const_mul (2 * Real.pi * x)⁻¹
      have hc : HasDerivAt F
          (δ * ((2 * Real.pi * x)⁻¹ * (1 / (1 + (Real.pi * t / (2 * x)) ^ 2) * (Real.pi / (2 * x))))) t := by
        simpa [F, Function.comp_def] using hb.const_mul δ
      convert hc using 1
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hxne : x ≠ 0 := hx0.ne'
      have hden : 4 * x ^ 2 + (Real.pi * t) ^ 2 ≠ 0 := by positivity
      field_simp [hpi, hxne, hden]; ring
    have hcont : ContinuousOn (fun t : ℝ => δ / (4 * x ^ 2 + (Real.pi * t) ^ 2)) (Set.uIcc (-Vcut) Vcut) :=
      ContinuousOn.div continuousOn_const (by fun_prop) fun t _ => by positivity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    dsimp only [F]
    have hlt1 := Real.arctan_lt_pi_div_two (Real.pi * Vcut / (2 * x))
    have hlt2 := Real.neg_pi_div_two_lt_arctan (Real.pi * (-Vcut) / (2 * x))
    have hdiff : Real.arctan (Real.pi * Vcut / (2 * x)) - Real.arctan (Real.pi * (-Vcut) / (2 * x)) ≤ Real.pi := by
      linarith only [hlt1, hlt2]
    have hfac : 0 ≤ δ * (2 * Real.pi * x)⁻¹ := by positivity
    have hstep := mul_le_mul_of_nonneg_left hdiff hfac
    have heq : δ * (2 * Real.pi * x)⁻¹ * Real.pi = δ / (2 * x) := by
      field_simp [Real.pi_ne_zero, hx0.ne']
    linarith only [hstep, heq]
  have hint_g₂ : ∫ v : ℝ, g₂ v = (32 * M / Real.pi) * Real.exp (-2 * Real.pi * Vcut) := by
    have hIoi : ∫ v : ℝ, g₂a v = (16 * M / Real.pi) * Real.exp (-2 * Real.pi * Vcut) := by
      rw [MeasureTheory.integral_indicator measurableSet_Ioi, MeasureTheory.integral_const_mul]
      have h1 : ∫ t in Set.Ioi Vcut, Real.exp (-(2 * Real.pi) * t) =
          Real.exp (-2 * Real.pi * Vcut) / (2 * Real.pi) := by
        have hderiv : ∀ t ∈ Set.Ici Vcut,
            HasDerivAt (fun s : ℝ => -(2 * Real.pi)⁻¹ * Real.exp (-(2 * Real.pi) * s))
              (Real.exp (-(2 * Real.pi) * t)) t := fun t _ => by
          have ha : HasDerivAt (fun s : ℝ => -(2 * Real.pi) * s) (-(2 * Real.pi)) t := by
            simpa using (hasDerivAt_id t).const_mul (-(2 * Real.pi))
          have hb := (ha.exp).const_mul (-(2 * Real.pi)⁻¹)
          convert hb using 1; field_simp [Real.pi_ne_zero]
        have htend : Filter.Tendsto (fun s : ℝ => -(2 * Real.pi)⁻¹ * Real.exp (-(2 * Real.pi) * s))
            Filter.atTop (nhds 0) := by
          have h1 : Filter.Tendsto (fun s : ℝ => -(2 * Real.pi) * s) Filter.atTop Filter.atBot :=
            Filter.Tendsto.const_mul_atTop_of_neg (by linarith only [Real.pi_pos]) Filter.tendsto_id
          simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-(2 * Real.pi)⁻¹)
        rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
          (integrableOn_exp_mul_Ioi (a := -(2 * Real.pi)) (by linarith only [Real.pi_pos]) Vcut) htend]
        have hring : -(2 * Real.pi) * Vcut = -2 * Real.pi * Vcut := by ring
        rw [hring]; ring
      rw [h1]; field_simp [Real.pi_ne_zero]; ring
    have hneg_eq : ∫ v : ℝ, g₂a (-v) = ∫ v : ℝ, g₂a v := by
      have hA : MeasurableEmbedding (fun x : ℝ => -x) :=
        (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
      have h1 := hA.integral_map (μ := volume) g₂a
      rw [Measure.map_neg_eq_self (volume : Measure ℝ)] at h1
      exact h1.symm
    have hadd : ∫ v : ℝ, g₂ v = (∫ v : ℝ, g₂a v) + (∫ v : ℝ, g₂a (-v)) :=
      MeasureTheory.integral_add hg₂a_int hg₂b_int
    rw [hadd, hneg_eq, hIoi]; ring
  have hmono : ∫ v : ℝ, f v ≤ ∫ v : ℝ, (g₁ v + g₂ v) :=
    MeasureTheory.integral_mono hf_int (hg₁_int.add hg₂_int) hf_le
  rw [MeasureTheory.integral_add hg₁_int hg₂_int, hint_g₂] at hmono
  have hbound : ∫ v : ℝ, f v ≤ δ / (2 * x) + (32 * M / Real.pi) * Real.exp (-2 * Real.pi * Vcut) := by
    linarith only [hmono, hint_g₁]
  have hmul := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ Real.pi / 2)
  have hpi4 : Real.pi / 4 ≤ 1 := by linarith only [Real.pi_lt_four]
  have hterm1 : (Real.pi / 2) * (δ / (2 * x)) ≤ x⁻¹ * δ := by
    have heq : (Real.pi / 2) * (δ / (2 * x)) = (Real.pi / 4) * (x⁻¹ * δ) := by
      field_simp [hx0.ne']; ring
    rw [heq]
    have hnn : 0 ≤ x⁻¹ * δ := by positivity
    nlinarith only [hpi4, hnn]
  have hterm2 : (Real.pi / 2) * ((32 * M / Real.pi) * Real.exp (-2 * Real.pi * Vcut)) =
      16 * M * Real.exp (-2 * Real.pi * Vcut) := by
    field_simp [Real.pi_ne_zero]; ring
  linarith only [hmul, hterm1, hterm2]

/-- Derivative of `s ↦ alphaConj H (I * s) Q` along the imaginary axis. -/
private lemma hasDerivAt_alphaConj_imag {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (Q : Matrix n n ℂ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => alphaConj H (Complex.I * (t : ℂ)) Q)
      (Complex.I • alphaConj H (Complex.I * (s : ℂ)) (adMat H Q)) s := by
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  let ev : n → ℝ := hH.eigenvalues
  let B : Matrix n n ℂ := Uᴴ * Q * U
  have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property
  have hU2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
  have hrep : ∀ t : ℝ, alphaConj H (Complex.I * (t : ℂ)) Q =
      ∑ a : n, ∑ b : n,
        Complex.exp (Complex.I * (t : ℂ) * ((ev a - ev b : ℝ) : ℂ)) •
          (Matrix.of fun r c => U r a * B a b * Uᴴ b c) := fun t => by
    rw [alphaConj_spectral hH (Complex.I * (t : ℂ)) Q]
    change U * Matrix.of (fun a b => Complex.exp (Complex.I * (t : ℂ) * ((ev a - ev b : ℝ) : ℂ)) * B a b) * Uᴴ = _
    ext r c
    let M : Matrix n n ℂ := Matrix.of (fun a b => Complex.exp (Complex.I * (t : ℂ) * ((ev a - ev b : ℝ) : ℂ)) * B a b)
    change (U * M * Uᴴ) r c = _
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      dsimp only [M, Matrix.of_apply]; ring
  have hrep' : Complex.I • alphaConj H (Complex.I * (s : ℂ)) (adMat H Q) =
      ∑ a : n, ∑ b : n,
        (Complex.exp (Complex.I * (s : ℂ) * ((ev a - ev b : ℝ) : ℂ)) *
          (Complex.I * ((ev a - ev b : ℝ) : ℂ))) •
          (Matrix.of fun r c => U r a * B a b * Uᴴ b c) := by
    have had : adMat H Q = U * Matrix.of (fun a b => ((ev a - ev b : ℝ) : ℂ) * B a b) * Uᴴ := by
      have h1 := adMat_iter_spectral hH Q 1
      simpa [Function.iterate_one, pow_one, U, ev, B] using h1
    rw [alphaConj_spectral hH (Complex.I * (s : ℂ)) (adMat H Q)]
    have hconj : Uᴴ * adMat H Q * U = Matrix.of (fun a b => ((ev a - ev b : ℝ) : ℂ) * B a b) := by
      rw [had]
      calc Uᴴ * (U * Matrix.of (fun a b => ((ev a - ev b : ℝ) : ℂ) * B a b) * Uᴴ) * U
          = (Uᴴ * U) * Matrix.of (fun a b => ((ev a - ev b : ℝ) : ℂ) * B a b) * (Uᴴ * U) := by
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
    change Complex.I • (U * Matrix.of (fun a b => Complex.exp (Complex.I * (s : ℂ) * ((ev a - ev b : ℝ) : ℂ)) *
      (Uᴴ * adMat H Q * U) a b) * Uᴴ) = _
    rw [hconj]
    ext r c
    let M : Matrix n n ℂ := Matrix.of (fun a b =>
      Complex.exp (Complex.I * (s : ℂ) * ((ev a - ev b : ℝ) : ℂ)) * (((ev a - ev b : ℝ) : ℂ) * B a b))
    change (Complex.I • (U * M * Uᴴ)) r c = _
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      dsimp only [M, Matrix.of_apply]; ring
  rw [show (fun t : ℝ => alphaConj H (Complex.I * (t : ℂ)) Q) = _ from funext hrep, hrep']
  refine hasDerivAt_finset_sum_21 Finset.univ _ _ s fun a _ =>
    hasDerivAt_finset_sum_21 Finset.univ _ _ s fun b _ => ?_
  have hlin : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ) * ((ev a - ev b : ℝ) : ℂ))
      (Complex.I * ((ev a - ev b : ℝ) : ℂ)) s := by
    have h1 := ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I).mul_const ((ev a - ev b : ℝ) : ℂ)
    simpa [Complex.ofRealCLM_apply] using h1
  exact hlin.cexp.smul_const _

/-- 2nd-order Taylor remainder in `opNorm` for `t ↦ alphaConj H (I * t) Q`. -/
private lemma alphaConj_imag_taylor2_opNorm {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (Q : Matrix n n ℂ) (t : ℝ) :
    opNorm (alphaConj H (Complex.I * (t : ℂ)) Q - Q - (Complex.I * (t : ℂ)) • adMat H Q) ≤
      (t ^ 2 / 2) * opNorm ((adMat H)^[2] Q) := by
  let g (s : ℝ) : Matrix n n ℂ := alphaConj H (Complex.I * (s : ℂ)) Q
  let g' (s : ℝ) : Matrix n n ℂ := Complex.I • alphaConj H (Complex.I * (s : ℂ)) (adMat H Q)
  let g'' (s : ℝ) : Matrix n n ℂ := -(alphaConj H (Complex.I * (s : ℂ)) ((adMat H)^[2] Q))
  have hg : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s => hasDerivAt_alphaConj_imag hH Q s
  have hg' : ∀ s : ℝ, HasDerivAt g' (g'' s) s := fun s => by
    have h1 := (hasDerivAt_alphaConj_imag hH (adMat H Q) s).const_smul Complex.I
    convert h1 using 1
    dsimp only [g'']
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]; rfl
  have hg''_cont : Continuous g'' :=
    (continuous_iff_continuousAt.mpr fun s => (hasDerivAt_alphaConj_imag hH ((adMat H)^[2] Q) s).continuousAt).neg
  have hg'_cont : Continuous g' :=
    continuous_iff_continuousAt.mpr fun s => (hg' s).continuousAt
  have hg'_diff : ∀ s : ℝ, opNorm (g' s - g' 0) ≤ |s| * opNorm ((adMat H)^[2] Q) := fun s => by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hg' u) (hg''_cont.intervalIntegrable 0 s)
    rw [← hftc]
    have hbd : ∀ u ∈ Set.uIoc (0 : ℝ) s, ‖g'' u‖ ≤ opNorm ((adMat H)^[2] Q) := fun u _ => by
      dsimp only [g'']; rw [norm_neg]; exact (opNorm_alphaConj_imag hH u _).le
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    change ‖∫ y in (0 : ℝ)..s, g'' y‖ ≤ |s| * opNorm ((adMat H)^[2] Q)
    simpa only [sub_zero, mul_comm] using h
  have hftc1 : g t - g 0 - (t : ℝ) • g' 0 = ∫ s in (0 : ℝ)..t, (g' s - g' 0) := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hg s) (hg'_cont.intervalIntegrable 0 t)
    rw [intervalIntegral.integral_sub (hg'_cont.intervalIntegrable 0 t) (intervalIntegrable_const (μ := volume)), h1,
      intervalIntegral.integral_const, sub_zero]
  have hgoal_eq : alphaConj H (Complex.I * (t : ℂ)) Q - Q - (Complex.I * (t : ℂ)) • adMat H Q =
      g t - g 0 - (t : ℝ) • g' 0 := by
    dsimp only [g, g']
    rw [Complex.ofReal_zero, mul_zero, alphaConj_zero hH, alphaConj_zero hH,
      show (t : ℝ) • (Complex.I • adMat H Q) = ((t : ℂ)) • (Complex.I • adMat H Q) from rfl,
      smul_smul, mul_comm (t : ℂ) Complex.I]
  rw [hgoal_eq, hftc1]
  change ‖∫ s in (0 : ℝ)..t, (g' s - g' 0)‖ ≤ _
  rcases le_total 0 t with ht | ht
  · refine (intervalIntegral.norm_integral_le_of_norm_le (a := 0) (b := t) ht
      (Filter.Eventually.of_forall fun s hs => by
        have h := hg'_diff s
        rw [abs_of_nonneg (le_of_lt hs.1)] at h
        exact h)
      ((continuous_id.mul continuous_const).intervalIntegrable 0 t)).trans_eq ?_
    simp only [Pi.mul_apply, id_eq]
    rw [intervalIntegral.integral_mul_const, integral_id]; ring
  · rw [intervalIntegral.integral_symm, norm_neg]
    refine (intervalIntegral.norm_integral_le_of_norm_le (a := t) (b := 0) ht
      (Filter.Eventually.of_forall fun s hs => by
        have h := hg'_diff s
        rw [abs_of_nonpos hs.2] at h
        exact h)
      ((continuous_id.neg.mul continuous_const).intervalIntegrable t 0)).trans_eq ?_
    simp only [Pi.mul_apply, Pi.neg_apply, id_eq]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_neg, integral_id]; ring

/-- Additive law `matExp ((z₁ + z₂) • matLog ρ) = matExp (z₁ • matLog ρ) * matExp (z₂ • matLog ρ)`. -/
private lemma matExp_smul_add_matLog {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ_pos : ρ.PosDef) (z₁ z₂ : ℂ) :
    matExp ((z₁ + z₂) • matLog ρ) = matExp (z₁ • matLog ρ) * matExp (z₂ • matLog ρ) := by
  have hlogH : (matLog ρ).IsHermitian := cfc_isHermitian_poly hρ_pos.isHermitian Real.log
  rw [matExp_smul_spectral hlogH (z₁ + z₂), matExp_smul_spectral hlogH z₁, matExp_smul_spectral hlogH z₂]
  let Uρ : Matrix n n ℂ := hlogH.eigenvectorUnitary
  have hU2 : Uρᴴ * Uρ = 1 := Matrix.mem_unitaryGroup_iff'.mp hlogH.eigenvectorUnitary.property
  let d₁ : n → ℂ := fun i => Complex.exp (z₁ * (hlogH.eigenvalues i : ℂ))
  let d₂ : n → ℂ := fun i => Complex.exp (z₂ * (hlogH.eigenvalues i : ℂ))
  have hdiag : Matrix.diagonal (fun i => Complex.exp ((z₁ + z₂) * (hlogH.eigenvalues i : ℂ))) =
      Matrix.diagonal d₁ * Matrix.diagonal d₂ := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i; dsimp only [d₁, d₂]; rw [add_mul, Complex.exp_add]
  change Uρ * Matrix.diagonal (fun i => Complex.exp ((z₁ + z₂) * (hlogH.eigenvalues i : ℂ))) * Uρᴴ =
    (Uρ * Matrix.diagonal d₁ * Uρᴴ) * (Uρ * Matrix.diagonal d₂ * Uρᴴ)
  rw [hdiag]
  calc Uρ * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * Uρᴴ
      = Uρ * (Matrix.diagonal d₁ * (Uρᴴ * Uρ) * Matrix.diagonal d₂) * Uρᴴ := by rw [hU2, Matrix.mul_one]
    _ = (Uρ * Matrix.diagonal d₁ * Uρᴴ) * (Uρ * Matrix.diagonal d₂ * Uρᴴ) := by simp only [Matrix.mul_assoc]

/-- `matExp (w • matLog ρ)` commutes with `ρ` and satisfies `alphaConj (matLog ρ) (I * s) M * ρ`
unitary invariance in `trNorm`. -/
private lemma trNorm_alphaConj_matLog_imag_mul_rho {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ_pos : ρ.PosDef) (M : Matrix n n ℂ) (s : ℝ) :
    trNorm (alphaConj (matLog ρ) (Complex.I * (s : ℂ)) M * ρ) = trNorm (M * ρ) := by
  have hlogH : (matLog ρ).IsHermitian := cfc_isHermitian_poly hρ_pos.isHermitian Real.log
  have hcomm : matExp ((-(Complex.I * (s : ℂ))) • matLog ρ) * ρ =
      ρ * matExp ((-(Complex.I * (s : ℂ))) • matLog ρ) := by
    have hρ1 : ρ = matExp ((1 : ℂ) • matLog ρ) := by
      rw [one_smul]; exact (matExp_matLog_eq_self hρ_pos).symm
    calc matExp ((-(Complex.I * (s : ℂ))) • matLog ρ) * ρ
        = matExp ((-(Complex.I * (s : ℂ))) • matLog ρ) * matExp ((1 : ℂ) • matLog ρ) := by rw [← hρ1]
      _ = matExp ((-(Complex.I * (s : ℂ)) + 1) • matLog ρ) := (matExp_smul_add_matLog hρ_pos _ _).symm
      _ = matExp ((1 + -(Complex.I * (s : ℂ))) • matLog ρ) := by rw [add_comm]
      _ = matExp ((1 : ℂ) • matLog ρ) * matExp ((-(Complex.I * (s : ℂ))) • matLog ρ) :=
            matExp_smul_add_matLog hρ_pos _ _
      _ = ρ * matExp ((-(Complex.I * (s : ℂ))) • matLog ρ) := by rw [← hρ1]
  have hrew : alphaConj (matLog ρ) (Complex.I * (s : ℂ)) M * ρ =
      matExp ((Complex.I * (s : ℂ)) • matLog ρ) * (M * ρ) *
        matExp ((-(Complex.I * (s : ℂ))) • matLog ρ) := by
    unfold alphaConj
    calc matExp ((Complex.I * (s : ℂ)) • matLog ρ) * M * matExp ((-(Complex.I * (s : ℂ))) • matLog ρ) * ρ
        = matExp ((Complex.I * (s : ℂ)) • matLog ρ) * M * (matExp ((-(Complex.I * (s : ℂ))) • matLog ρ) * ρ) := by
            simp only [Matrix.mul_assoc]
      _ = matExp ((Complex.I * (s : ℂ)) • matLog ρ) * M * (ρ * matExp ((-(Complex.I * (s : ℂ))) • matLog ρ)) := by
            rw [hcomm]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hrew]
  have hU1 := isUnitaryMat_matExp_imag hlogH s
  have hU2 : IsUnitaryMat (matExp ((-(Complex.I * (s : ℂ))) • matLog ρ)) := by
    simpa [neg_mul] using isUnitaryMat_matExp_imag hlogH (-s)
  rw [trNorm_mul_unitary_21 hU2, trNorm_unitary_mul hU1]

/-- 1st-order and 2nd-order `trNorm` Taylor remainders for `t ↦ alphaConj (matLog ρ) (I * t) Q * ρ`. -/
private lemma alphaConj_matLog_imag_taylor_trNorm {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ_pos : ρ.PosDef) (Q : Matrix n n ℂ) (t : ℝ) :
    trNorm (alphaConj (matLog ρ) (Complex.I * (t : ℂ)) Q * ρ - Q * ρ) ≤
      |t| * trNorm (adMat (matLog ρ) Q * ρ) ∧
    trNorm (alphaConj (matLog ρ) (Complex.I * (t : ℂ)) Q * ρ - Q * ρ -
      (Complex.I * (t : ℂ)) • (adMat (matLog ρ) Q * ρ)) ≤
      (t ^ 2 / 2) * trNorm ((adMat (matLog ρ))^[2] Q * ρ) := by
  have hlogH : (matLog ρ).IsHermitian := cfc_isHermitian_poly hρ_pos.isHermitian Real.log
  let mulR : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M * ρ
        map_add' := fun A B => Matrix.add_mul A B ρ
        map_smul' := fun r A => by
          simp only [RingHom.id_apply]
          exact Matrix.smul_mul (r : ℂ) A ρ }
  let mulIR : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => Complex.I • (M * ρ)
        map_add' := fun A B => by rw [Matrix.add_mul, smul_add]
        map_smul' := fun r A => by
          simp only [RingHom.id_apply]
          change Complex.I • (((r : ℂ) • A) * ρ) = (r : ℂ) • (Complex.I • (A * ρ))
          rw [Matrix.smul_mul, smul_smul, smul_smul, mul_comm] }
  let g (s : ℝ) : Matrix n n ℂ := alphaConj (matLog ρ) (Complex.I * (s : ℂ)) Q * ρ
  let g' (s : ℝ) : Matrix n n ℂ := Complex.I • (alphaConj (matLog ρ) (Complex.I * (s : ℂ)) (adMat (matLog ρ) Q) * ρ)
  let g'' (s : ℝ) : Matrix n n ℂ := -(alphaConj (matLog ρ) (Complex.I * (s : ℂ)) ((adMat (matLog ρ))^[2] Q) * ρ)
  have hg : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s => by
    have h1 := mulR.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_alphaConj_imag hlogH Q s)
    simpa [Function.comp_def, g, g', mulR, Matrix.smul_mul] using h1
  have hg' : ∀ s : ℝ, HasDerivAt g' (g'' s) s := fun s => by
    have h1 := mulIR.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_alphaConj_imag hlogH (adMat (matLog ρ) Q) s)
    simpa [Function.comp_def, g', g'', mulIR, Matrix.smul_mul, smul_smul, Complex.I_mul_I,
      neg_one_smul] using h1
  have hg'_cont : Continuous g' := continuous_iff_continuousAt.mpr fun s => (hg' s).continuousAt
  have hg''_cont : Continuous g'' := by
    exact (mulR.continuous.comp (continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_alphaConj_imag hlogH ((adMat (matLog ρ))^[2] Q) s).continuousAt)).neg
  have htr_g' : ∀ s : ℝ, trNorm (g' s) = trNorm (adMat (matLog ρ) Q * ρ) := fun s => by
    dsimp only [g']; rw [trNorm_smul, Complex.norm_I, one_mul]
    exact trNorm_alphaConj_matLog_imag_mul_rho hρ_pos (adMat (matLog ρ) Q) s
  have htr_g'' : ∀ s : ℝ, trNorm (g'' s) = trNorm ((adMat (matLog ρ))^[2] Q * ρ) := fun s => by
    dsimp only [g'']; rw [trNorm_neg_21]
    exact trNorm_alphaConj_matLog_imag_mul_rho hρ_pos ((adMat (matLog ρ))^[2] Q) s
  have h1st : ∀ s : ℝ, trNorm (g s - g 0) ≤ |s| * trNorm (adMat (matLog ρ) Q * ρ) := fun s => by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hg u) (hg'_cont.intervalIntegrable 0 s)
    rw [← hftc]
    rcases le_total 0 s with hs | hs
    · refine (trNorm_intervalIntegral_le hs hg'_cont.continuousOn).trans ?_
      simp_rw [htr_g', intervalIntegral.integral_const, smul_eq_mul, sub_zero, abs_of_nonneg hs]
      exact le_rfl
    · rw [intervalIntegral.integral_symm, trNorm_neg_21]
      refine (trNorm_intervalIntegral_le hs hg'_cont.continuousOn).trans ?_
      simp_rw [htr_g', intervalIntegral.integral_const, smul_eq_mul, zero_sub, abs_of_nonpos hs]
      exact le_rfl
  have h1st_g' : ∀ s : ℝ, trNorm (g' s - g' 0) ≤ |s| * trNorm ((adMat (matLog ρ))^[2] Q * ρ) := fun s => by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hg' u) (hg''_cont.intervalIntegrable 0 s)
    rw [← hftc]
    rcases le_total 0 s with hs | hs
    · refine (trNorm_intervalIntegral_le hs hg''_cont.continuousOn).trans ?_
      simp_rw [htr_g'', intervalIntegral.integral_const, smul_eq_mul, sub_zero, abs_of_nonneg hs]
      exact le_rfl
    · rw [intervalIntegral.integral_symm, trNorm_neg_21]
      refine (trNorm_intervalIntegral_le hs hg''_cont.continuousOn).trans ?_
      simp_rw [htr_g'', intervalIntegral.integral_const, smul_eq_mul, zero_sub, abs_of_nonpos hs]
      exact le_rfl
  have hg0 : g 0 = Q * ρ := by simp [g, alphaConj_zero hlogH]
  have hg'0 : g' 0 = Complex.I • (adMat (matLog ρ) Q * ρ) := by simp [g', alphaConj_zero hlogH]
  constructor
  · simpa only [hg0] using h1st t
  · have hftc1 : g t - g 0 - (t : ℝ) • g' 0 = ∫ s in (0 : ℝ)..t, (g' s - g' 0) := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hg s) (hg'_cont.intervalIntegrable 0 t)
      rw [intervalIntegral.integral_sub (hg'_cont.intervalIntegrable 0 t) intervalIntegrable_const, h1,
        intervalIntegral.integral_const, sub_zero]
    have hrew : alphaConj (matLog ρ) (Complex.I * (t : ℂ)) Q * ρ - Q * ρ -
        (Complex.I * (t : ℂ)) • (adMat (matLog ρ) Q * ρ) = g t - g 0 - (t : ℝ) • g' 0 := by
      rw [hg0, hg'0]
      change _ = g t - Q * ρ - ((t : ℂ)) • (Complex.I • (adMat (matLog ρ) Q * ρ))
      rw [smul_smul, mul_comm (t : ℂ) Complex.I]
    rw [hrew, hftc1]
    rcases le_total 0 t with ht | ht
    · refine (trNorm_intervalIntegral_le ht (hg'_cont.sub continuous_const).continuousOn).trans ?_
      refine (intervalIntegral.integral_mono_on ht
        ((continuous_trNorm_21_final.comp (hg'_cont.sub continuous_const)).intervalIntegrable 0 t)
        ((continuous_id.mul continuous_const).intervalIntegrable 0 t)
        fun s hs => by
          have h := h1st_g' s; rw [abs_of_nonneg hs.1] at h; exact h).trans_eq ?_
      simp only [Pi.mul_apply, id_eq]
      rw [intervalIntegral.integral_mul_const, integral_id]; ring
    · rw [intervalIntegral.integral_symm, trNorm_neg_21]
      refine (trNorm_intervalIntegral_le ht (hg'_cont.sub continuous_const).continuousOn).trans ?_
      refine (intervalIntegral.integral_mono_on ht
        ((continuous_trNorm_21_final.comp (hg'_cont.sub continuous_const)).intervalIntegrable t 0)
        ((continuous_id.neg.mul continuous_const).intervalIntegrable t 0)
        fun s hs => by
          have h := h1st_g' s; rw [abs_of_nonpos hs.2] at h; exact h).trans_eq ?_
      simp only [Pi.mul_apply, Pi.neg_apply, id_eq]
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_neg, integral_id]; ring

/-- Main per-Pauli-word commutator bound combining the `csc²` strip integral, FTC shift `x → 0`,
replacement `X → U`, and 2nd-order imaginary-axis Taylor expansion of `F_U(i t)`. -/
private lemma strip_commutator_trNorm_le {d q : ℕ} (QI : MatrixInequalityFacts d q)
    {n : Type} [Fintype n] [DecidableEq n]
    {D ρ X U : Matrix n n ℂ} (hD : D.IsHermitian) (hρ_pos : ρ.PosDef) (hρ_tr : ρ.trace = 1)
    {h x M δ Vcut : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hx0 : 0 < x) (hx1 : x < 1 / 2)
    (hM : 0 < M) (hδ : 0 ≤ δ) (hVcut : 1 ≤ Vcut)
    (hX_strip : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → opNorm (alphaConj D z X) ≤ M)
    (hX_jump : ∀ s : ℝ, |s| ≤ Vcut + 1 →
      trNorm (alphaConj D (Complex.I * (s : ℂ)) X * ρ -
        ρ * alphaConj D (1 + Complex.I * (s : ℂ)) X) ≤ δ) :
    let T := matLog ρ + D
    trNorm ((T * U - U * T) * ρ) ≤
      7 * h * (trNorm ((adMat (matLog ρ))^[2] U * ρ) +
        2 * trNorm (adMat (matLog ρ) (adMat D U) * ρ) +
        opNorm ((adMat D)^[2] U)) +
      14 * opNorm (X - U) / h +
      70 * M * x / h ^ 2 +
      x⁻¹ * δ +
      16 * M * Real.exp (-2 * Real.pi * Vcut) := by
  intro T
  have hlogH : (matLog ρ).IsHermitian := cfc_isHermitian_poly hρ_pos.isHermitian Real.log
  obtain ⟨hψ_int, hψ'_int, htψ'_int, hψ'_bd, hψ''_bd⟩ := psiH_integrals hh
  obtain ⟨hp0, hp1, hp2⟩ := psiH_poly_on_Icc hh
  have hcont_ψ : ContinuousOn (fun t : ℝ => ((psiH h t : ℝ) : ℂ)) (Set.Icc (-h) h) :=
    ContinuousOn.congr (f := fun t => (((h⁻¹ * ((35 / 32 : ℝ) * (1 - (t / h) ^ 2) ^ 3)) : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp_continuousOn (by fun_prop)) fun t ht => by rw [hp0 t ht]
  have hcont_ψ' : ContinuousOn (fun t : ℝ => ((psiH' h t : ℝ) : ℂ)) (Set.Icc (-h) h) :=
    ContinuousOn.congr
      (f := fun t => (((h⁻¹ ^ 2 * ((35 / 32 : ℝ) * (-6 * (t / h)) * (1 - (t / h) ^ 2) ^ 2)) : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp_continuousOn (by fun_prop)) fun t ht => by rw [hp1 t ht]
  have hcont_ψ'' : ContinuousOn (fun t : ℝ => ((psiH'' h t : ℝ) : ℂ)) (Set.Icc (-h) h) :=
    ContinuousOn.congr
      (f := fun t => (((h⁻¹ ^ 3 * ((35 / 32 : ℝ) * (30 * (t / h) ^ 2 - 6) * (1 - (t / h) ^ 2))) : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp_continuousOn (by fun_prop)) fun t ht => by rw [hp2 t ht]
  have hψ_nn : ∀ t : ℝ, 0 ≤ psiH h t := fun t => mul_nonneg (inv_nonneg.mpr hh.le) (bumpPsi_nonneg _)
  have hcont_FX : Continuous (stripF D ρ X) := continuous_stripF hD hρ_pos X
  have hcont_FU : Continuous (stripF D ρ U) := continuous_stripF hD hρ_pos U
  have hIcc_h : Set.uIcc (-h) h = Set.Icc (-h) h := Set.uIcc_of_le (by linarith only [hh])
  -- Step 1: Uniform strip bound `trNorm (smoothG D ρ X h w) ≤ M` and `trNorm (smoothG'' ... w) ≤ 70 M / h^2`
  have hFX_bd : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → trNorm (stripF D ρ X z) ≤ M := fun z hz0 hz1 =>
    (trNorm_rho_rpow_mul_le hρ_pos hρ_tr hz0 hz1 (alphaConj D z X)).trans (hX_strip z hz0 hz1)
  have hG_bd_strip : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 1 → trNorm (smoothG D ρ X h w) ≤ M := fun w hw0 hw1 => by
    unfold smoothG
    have hcont : ContinuousOn (fun t : ℝ => ((psiH h t : ℝ) : ℂ) • stripF D ρ X (w + Complex.I * (t : ℂ)))
        (Set.Icc (-h) h) :=
      hcont_ψ.smul (hcont_FX.comp (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))).continuousOn
    refine (trNorm_intervalIntegral_le (by linarith only [hh]) hcont).trans ?_
    have hcont_rhs : ContinuousOn (fun t : ℝ => psiH h t * M) (Set.Icc (-h) h) :=
      (ContinuousOn.congr (f := fun t => h⁻¹ * ((35 / 32 : ℝ) * (1 - (t / h) ^ 2) ^ 3))
        (by fun_prop) hp0).mul continuousOn_const
    refine (intervalIntegral.integral_mono_on (a := -h) (b := h) (by linarith only [hh])
      (hIcc_h ▸ continuous_trNorm_21_final.comp_continuousOn hcont).intervalIntegrable
      (hIcc_h ▸ hcont_rhs).intervalIntegrable
      fun t _ => by
        rw [trNorm_smul, Complex.norm_real, Real.norm_of_nonneg (hψ_nn t)]
        exact mul_le_mul_of_nonneg_left (hFX_bd (w + Complex.I * (t : ℂ)) (by simpa using hw0) (by simpa using hw1))
          (hψ_nn t)).trans_eq ?_
    rw [intervalIntegral.integral_mul_const, hψ_int, one_mul]
  have hG''_bd_strip : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 1 →
      trNorm (smoothG'' D ρ X h w) ≤ 70 * M / h ^ 2 := fun w hw0 hw1 => by
    unfold smoothG''; rw [trNorm_neg_21]
    have hcont : ContinuousOn (fun t : ℝ => ((psiH'' h t : ℝ) : ℂ) • stripF D ρ X (w + Complex.I * (t : ℂ)))
        (Set.Icc (-h) h) :=
      hcont_ψ''.smul (hcont_FX.comp (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))).continuousOn
    refine (trNorm_intervalIntegral_le (by linarith only [hh]) hcont).trans ?_
    have hmono := intervalIntegral.integral_mono_on (a := -h) (b := h) (by linarith only [hh])
      (hIcc_h ▸ continuous_trNorm_21_final.comp_continuousOn hcont).intervalIntegrable
      (intervalIntegrable_const (c := 35 * h⁻¹ ^ 3 * M) (μ := volume))
      fun t ht => by
        dsimp only [Function.comp_def]
        rw [trNorm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hψ''_bd t ht)
          (hFX_bd (w + Complex.I * (t : ℂ)) (by simpa using hw0) (by simpa using hw1))
          (trNorm_nonneg _) (by positivity)
    refine hmono.trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hh.ne']; ring
  -- Step 2: Boundary jump bound for `stripF D ρ X (I * s) - stripF D ρ X (1 + I * s)`
  have hstrip_jump_eq : ∀ s : ℝ,
      trNorm (stripF D ρ X (Complex.I * (s : ℂ)) - stripF D ρ X (1 + Complex.I * (s : ℂ))) =
        trNorm (alphaConj D (Complex.I * (s : ℂ)) X * ρ -
          ρ * alphaConj D (1 + Complex.I * (s : ℂ)) X) := fun s => by
    have hexp1 : matExp ((1 : ℂ) • matLog ρ) = ρ := by
      rw [one_smul]; exact matExp_matLog_eq_self hρ_pos
    have h1 : matExp ((1 - Complex.I * (s : ℂ)) • matLog ρ) =
        ρ * matExp ((-(Complex.I * (s : ℂ))) • matLog ρ) := by
      rw [sub_eq_add_neg, matExp_smul_add_matLog hρ_pos, hexp1]
    have h2 : matExp ((1 + Complex.I * (s : ℂ)) • matLog ρ) =
        matExp ((Complex.I * (s : ℂ)) • matLog ρ) * ρ := by
      rw [add_comm, matExp_smul_add_matLog hρ_pos, hexp1]
    have h3 : (1 : ℂ) - (1 + Complex.I * (s : ℂ)) = -(Complex.I * (s : ℂ)) := by ring
    have hfact : stripF D ρ X (Complex.I * (s : ℂ)) - stripF D ρ X (1 + Complex.I * (s : ℂ)) =
        matExp ((Complex.I * (s : ℂ)) • matLog ρ) *
          (alphaConj D (Complex.I * (s : ℂ)) X * ρ - ρ * alphaConj D (1 + Complex.I * (s : ℂ)) X) *
          matExp ((-(Complex.I * (s : ℂ))) • matLog ρ) := by
      unfold stripF; rw [h1, h2, h3]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [hfact]
    have hU1 := isUnitaryMat_matExp_imag hlogH s
    have hU2 : IsUnitaryMat (matExp ((-(Complex.I * (s : ℂ))) • matLog ρ)) := by
      simpa [neg_mul] using isUnitaryMat_matExp_imag hlogH (-s)
    rw [trNorm_mul_unitary_21 hU2, trNorm_unitary_mul hU1]
  have hG_jump_in : ∀ v : ℝ, |v| ≤ Vcut →
      trNorm (smoothG D ρ X h (Complex.I * (v : ℂ)) - smoothG D ρ X h (1 + Complex.I * (v : ℂ))) ≤ δ := by
    intro v hv
    unfold smoothG
    have hcont1 : ContinuousOn (fun t : ℝ => ((psiH h t : ℝ) : ℂ) •
        stripF D ρ X (Complex.I * (v : ℂ) + Complex.I * (t : ℂ))) (Set.Icc (-h) h) :=
      hcont_ψ.smul (hcont_FX.comp (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))).continuousOn
    have hcont2 : ContinuousOn (fun t : ℝ => ((psiH h t : ℝ) : ℂ) •
        stripF D ρ X (1 + Complex.I * (v : ℂ) + Complex.I * (t : ℂ))) (Set.Icc (-h) h) :=
      hcont_ψ.smul (hcont_FX.comp (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))).continuousOn
    rw [← intervalIntegral.integral_sub (hIcc_h ▸ hcont1).intervalIntegrable (hIcc_h ▸ hcont2).intervalIntegrable]
    have hsub_eq : (fun t : ℝ => ((psiH h t : ℝ) : ℂ) • stripF D ρ X (Complex.I * (v : ℂ) + Complex.I * (t : ℂ)) -
        ((psiH h t : ℝ) : ℂ) • stripF D ρ X (1 + Complex.I * (v : ℂ) + Complex.I * (t : ℂ))) =
        fun t => ((psiH h t : ℝ) : ℂ) • (stripF D ρ X (Complex.I * ((v + t : ℝ) : ℂ)) -
          stripF D ρ X (1 + Complex.I * ((v + t : ℝ) : ℂ))) := funext fun t => by
      rw [← smul_sub]; congr 1; congr 1
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
    have hcont_sub : ContinuousOn (fun t : ℝ => ((psiH h t : ℝ) : ℂ) •
        (stripF D ρ X (Complex.I * ((v + t : ℝ) : ℂ)) -
          stripF D ρ X (1 + Complex.I * ((v + t : ℝ) : ℂ)))) (Set.Icc (-h) h) := by
      rw [← hsub_eq]; exact hcont1.sub hcont2
    have hcont_rhs : ContinuousOn (fun t : ℝ => psiH h t * δ) (Set.Icc (-h) h) :=
      (ContinuousOn.congr (f := fun t => h⁻¹ * ((35 / 32 : ℝ) * (1 - (t / h) ^ 2) ^ 3))
        (by fun_prop) hp0).mul continuousOn_const
    rw [hsub_eq]
    refine (trNorm_intervalIntegral_le (by linarith only [hh]) hcont_sub).trans ?_
    refine (intervalIntegral.integral_mono_on (a := -h) (b := h) (by linarith only [hh])
      (hIcc_h ▸ continuous_trNorm_21_final.comp_continuousOn hcont_sub).intervalIntegrable
      (hIcc_h ▸ hcont_rhs).intervalIntegrable
      fun t ht => by
        rw [trNorm_smul, Complex.norm_real, Real.norm_of_nonneg (hψ_nn t), hstrip_jump_eq (v + t)]
        have hvt : |v + t| ≤ Vcut + 1 := by
          have ht_abs : |t| ≤ h := abs_le.mpr ht
          exact (abs_add_le v t).trans (by linarith only [hv, ht_abs, hh1])
        exact mul_le_mul_of_nonneg_left (hX_jump (v + t) hvt) (hψ_nn t)).trans_eq ?_
    rw [intervalIntegral.integral_mul_const, hψ_int, one_mul]
  have hG_jump_all : ∀ v : ℝ,
      trNorm (smoothG D ρ X h (Complex.I * (v : ℂ)) - smoothG D ρ X h (1 + Complex.I * (v : ℂ))) ≤ 2 * M := fun v => by
    have h1 := trNorm_add_le (smoothG D ρ X h (Complex.I * (v : ℂ)))
      (-(smoothG D ρ X h (1 + Complex.I * (v : ℂ))))
    rw [← sub_eq_add_neg, trNorm_neg_21] at h1
    have h2 := hG_bd_strip (Complex.I * (v : ℂ)) (by simp) (by simp)
    have h3 := hG_bd_strip (1 + Complex.I * (v : ℂ)) (by simp) (by simp)
    linarith only [h1, h2, h3]
  -- Step 3: `csc²` bound on `smoothG' D ρ X h x`
  have hG'x_bd : trNorm (smoothG' D ρ X h (x : ℂ)) ≤
      x⁻¹ * δ + 16 * M * Real.exp (-2 * Real.pi * Vcut) := by
    have hstrip := strip_csc2_type0 QI (smoothG D ρ X h) (smoothG' D ρ X h) M x hM hx0 hx1
      fun w hw0 hw1 => ⟨(smoothG_hasDerivAt hD hρ_pos X hh w).1, hG_bd_strip w hw0 hw1⟩
    exact hstrip.trans (csc2_integral_bound (smoothG D ρ X h) hM hδ hVcut hx0 hx1.le
      (continuous_smoothG hD hρ_pos X hh) hG_jump_all hG_jump_in)
  -- Step 4: FTC shift `smoothG' D ρ X h 0 - smoothG' D ρ X h x`
  have hshift_bd : trNorm (smoothG' D ρ X h 0 - smoothG' D ρ X h (x : ℂ)) ≤ 70 * M * x / h ^ 2 := by
    obtain ⟨ω, C, hsum⟩ := stripF_eq_sum_exp hD hρ_pos X
    have hcont1 : ContinuousOn (fun t : ℝ => ((psiH' h t : ℝ) : ℂ)) (Set.uIcc (-h) h) := by
      rw [hIcc_h]; exact hcont_ψ'
    have hcont2 : ContinuousOn (fun t : ℝ => ((psiH'' h t : ℝ) : ℂ)) (Set.uIcc (-h) h) := by
      rw [hIcc_h]; exact hcont_ψ''
    have hrep' : (fun r : ℝ => smoothG' D ρ X h (r : ℂ)) = fun (r : ℝ) =>
        ∑ κ : n × n × n × n, (Complex.I * Complex.exp ((r : ℂ) * (ω κ : ℂ)) *
          ∫ t in (-h)..h, ((psiH' h t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (ω κ : ℂ))) • C κ := by
      funext r; unfold smoothG'
      have hpt : ∀ t : ℝ, ((psiH' h t : ℝ) : ℂ) • stripF D ρ X ((r : ℂ) + Complex.I * (t : ℂ)) =
          ∑ κ : n × n × n × n, (((psiH' h t : ℝ) : ℂ) * (Complex.exp ((r : ℂ) * (ω κ : ℂ)) *
            Complex.exp (Complex.I * (t : ℂ) * (ω κ : ℂ)))) • C κ := fun t => by
        rw [hsum ((r : ℂ) + Complex.I * (t : ℂ)), Finset.smul_sum]
        refine Finset.sum_congr rfl fun κ _ => by
          rw [smul_smul, show ((r : ℂ) + Complex.I * (t : ℂ)) * (ω κ : ℂ) =
            (r : ℂ) * (ω κ : ℂ) + Complex.I * (t : ℂ) * (ω κ : ℂ) by ring, Complex.exp_add]
      simp_rw [hpt]
      rw [intervalIntegral.integral_finsetSum, Finset.smul_sum]
      · refine Finset.sum_congr rfl fun κ _ => ?_
        rw [intervalIntegral.integral_smul_const, smul_smul]; congr 1
        have hpull : (fun t : ℝ => ((psiH' h t : ℝ) : ℂ) * (Complex.exp ((r : ℂ) * (ω κ : ℂ)) *
            Complex.exp (Complex.I * (t : ℂ) * (ω κ : ℂ)))) =
            fun t => Complex.exp ((r : ℂ) * (ω κ : ℂ)) * (((psiH' h t : ℝ) : ℂ) *
              Complex.exp (Complex.I * (t : ℂ) * (ω κ : ℂ))) := funext fun t => by ring
        rw [hpull, intervalIntegral.integral_const_mul]; ring
      · intro κ _
        exact ((hcont1.mul (continuousOn_const.mul
          (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
            continuous_const)).continuousOn)).smul continuousOn_const).intervalIntegrable
    have hrep'' : (fun r : ℝ => smoothG'' D ρ X h (r : ℂ)) = fun (r : ℝ) =>
        ∑ κ : n × n × n × n, (-(Complex.exp ((r : ℂ) * (ω κ : ℂ)) *
          ∫ t in (-h)..h, ((psiH'' h t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (ω κ : ℂ)))) • C κ := by
      funext r; unfold smoothG''
      have hpt : ∀ t : ℝ, ((psiH'' h t : ℝ) : ℂ) • stripF D ρ X ((r : ℂ) + Complex.I * (t : ℂ)) =
          ∑ κ : n × n × n × n, (((psiH'' h t : ℝ) : ℂ) * (Complex.exp ((r : ℂ) * (ω κ : ℂ)) *
            Complex.exp (Complex.I * (t : ℂ) * (ω κ : ℂ)))) • C κ := fun t => by
        rw [hsum ((r : ℂ) + Complex.I * (t : ℂ)), Finset.smul_sum]
        refine Finset.sum_congr rfl fun κ _ => by
          rw [smul_smul, show ((r : ℂ) + Complex.I * (t : ℂ)) * (ω κ : ℂ) =
            (r : ℂ) * (ω κ : ℂ) + Complex.I * (t : ℂ) * (ω κ : ℂ) by ring, Complex.exp_add]
      simp_rw [hpt]
      rw [intervalIntegral.integral_finsetSum, ← Finset.sum_neg_distrib]
      · refine Finset.sum_congr rfl fun κ _ => ?_
        rw [intervalIntegral.integral_smul_const, ← neg_smul]; congr 1; congr 1
        have hpull : (fun t : ℝ => ((psiH'' h t : ℝ) : ℂ) * (Complex.exp ((r : ℂ) * (ω κ : ℂ)) *
            Complex.exp (Complex.I * (t : ℂ) * (ω κ : ℂ)))) =
            fun t => Complex.exp ((r : ℂ) * (ω κ : ℂ)) * (((psiH'' h t : ℝ) : ℂ) *
              Complex.exp (Complex.I * (t : ℂ) * (ω κ : ℂ))) := funext fun t => by ring
        rw [hpull, intervalIntegral.integral_const_mul]
      · intro κ _
        exact ((hcont2.mul (continuousOn_const.mul
          (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
            continuous_const)).continuousOn)).smul continuousOn_const).intervalIntegrable
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt (fun r : ℝ => smoothG' D ρ X h (r : ℂ)) (smoothG'' D ρ X h (s : ℂ)) s := fun s _ => by
      rw [hrep', congr_fun hrep'' s]
      refine hasDerivAt_finset_sum_21 Finset.univ _ _ s fun κ _ => ?_
      have hlin : HasDerivAt (fun r : ℝ => (r : ℂ) * (ω κ : ℂ)) (ω κ : ℂ) s := by
        simpa [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (ω κ : ℂ)
      have hsmul := ((hlin.cexp.const_mul Complex.I).mul_const (∫ t in (-h)..h,
        ((psiH' h t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (ω κ : ℂ)))).smul_const (C κ)
      convert hsmul using 2
      have hibp := (psiH_exp_ibp hh (ω κ : ℂ)).2
      have hpull : (∫ t in (-h)..h, ((psiH' h t : ℝ) : ℂ) * ((ω κ : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (ω κ : ℂ)))) =
          (ω κ : ℂ) * ∫ t in (-h)..h, ((psiH' h t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (ω κ : ℂ)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ => by ring
      rw [hpull] at hibp
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc -(Complex.exp ((s : ℂ) * ↑(ω κ)) *
            ∫ t in (-h)..h, ↑(psiH'' h t) * Complex.exp (Complex.I * ↑t * ↑(ω κ)))
          = Complex.I * Complex.exp ((s : ℂ) * ↑(ω κ)) *
            (Complex.I * ∫ t in (-h)..h, ↑(psiH'' h t) * Complex.exp (Complex.I * ↑t * ↑(ω κ))) := by
              linear_combination -Complex.exp ((s : ℂ) * ↑(ω κ)) *
                (∫ t in (-h)..h, ↑(psiH'' h t) * Complex.exp (Complex.I * ↑t * ↑(ω κ))) * hI2
        _ = Complex.I * Complex.exp ((s : ℂ) * ↑(ω κ)) *
            ((ω κ : ℂ) * ∫ t in (-h)..h, ↑(psiH' h t) * Complex.exp (Complex.I * ↑t * ↑(ω κ))) := by rw [← hibp]
        _ = Complex.I * (Complex.exp ((s : ℂ) * ↑(ω κ)) * ↑(ω κ)) *
            ∫ t in (-h)..h, ↑(psiH' h t) * Complex.exp (Complex.I * ↑t * ↑(ω κ)) := by ring
    have hcont'' : Continuous (fun r : ℝ => smoothG'' D ρ X h (r : ℂ)) := by
      rw [hrep'']
      exact continuous_finsetSum _ fun κ _ =>
        (((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).mul
          continuous_const).neg).smul continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont''.intervalIntegrable 0 x)
    rw [Complex.ofReal_zero] at hftc
    rw [show smoothG' D ρ X h 0 - smoothG' D ρ X h (x : ℂ) =
        -(smoothG' D ρ X h (x : ℂ) - smoothG' D ρ X h 0) by abel, trNorm_neg_21, ← hftc]
    refine (trNorm_intervalIntegral_le hx0.le hcont''.continuousOn).trans ?_
    refine (intervalIntegral.integral_mono_on (a := 0) (b := x) hx0.le
      ((continuous_trNorm_21_final.comp hcont'').intervalIntegrable 0 x)
      (intervalIntegrable_const (c := 70 * M / h ^ 2) (μ := volume))
      fun s hs => hG''_bd_strip (s : ℂ) (by simpa using hs.1) (by simpa using hs.2.trans (by linarith only [hx1]))).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
  -- Step 5: Replacement `X → U` in `smoothG' ... 0`
  have hrepl_bd : trNorm (smoothG' D ρ U h 0 - smoothG' D ρ X h 0) ≤ 14 * opNorm (X - U) / h := by
    unfold smoothG'
    rw [← smul_sub, trNorm_smul, Complex.norm_I, one_mul]
    have hcontU : ContinuousOn (fun t : ℝ => ((psiH' h t : ℝ) : ℂ) •
        stripF D ρ U (0 + Complex.I * (t : ℂ))) (Set.Icc (-h) h) :=
      hcont_ψ'.smul (hcont_FU.comp (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))).continuousOn
    have hcontX : ContinuousOn (fun t : ℝ => ((psiH' h t : ℝ) : ℂ) •
        stripF D ρ X (0 + Complex.I * (t : ℂ))) (Set.Icc (-h) h) :=
      hcont_ψ'.smul (hcont_FX.comp (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))).continuousOn
    rw [← intervalIntegral.integral_sub (hIcc_h ▸ hcontU).intervalIntegrable (hIcc_h ▸ hcontX).intervalIntegrable]
    refine (trNorm_intervalIntegral_le (by linarith only [hh]) (hcontU.sub hcontX)).trans ?_
    have hmono := intervalIntegral.integral_mono_on (a := -h) (b := h) (by linarith only [hh])
      (hIcc_h ▸ continuous_trNorm_21_final.comp_continuousOn (hcontU.sub hcontX)).intervalIntegrable
      (intervalIntegrable_const (c := 7 * h⁻¹ ^ 2 * opNorm (X - U)) (μ := volume))
      fun t ht => by
        dsimp only [Function.comp_def, Pi.sub_apply]
        rw [← smul_sub, trNorm_smul, Complex.norm_real, Real.norm_eq_abs, zero_add]
        have hlin : stripF D ρ U (Complex.I * (t : ℂ)) - stripF D ρ X (Complex.I * (t : ℂ)) =
            -(stripF D ρ (X - U) (Complex.I * (t : ℂ))) := by
          unfold stripF alphaConj
          simp only [Matrix.mul_sub, Matrix.sub_mul, neg_sub]
        rw [hlin, trNorm_neg_21]
        have hst := (trNorm_rho_rpow_mul_le hρ_pos hρ_tr (w := Complex.I * (t : ℂ))
          (by simp) (by simp)
          (alphaConj D (Complex.I * (t : ℂ)) (X - U))).trans_eq (opNorm_alphaConj_imag hD t (X - U))
        exact mul_le_mul (hψ'_bd t ht) hst (trNorm_nonneg _) (by positivity)
    refine hmono.trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hh.ne']; ring
  -- Step 6: 2nd-order imaginary-axis Taylor expansion of `F_U(I * t)` in `smoothG' D ρ U h 0`
  have htaylor_bd : trNorm ((T * U - U * T) * ρ - smoothG' D ρ U h 0) ≤
      7 * h * (trNorm ((adMat (matLog ρ))^[2] U * ρ) +
        2 * trNorm (adMat (matLog ρ) (adMat D U) * ρ) +
        opNorm ((adMat D)^[2] U)) := by
    let R₂ (t : ℝ) : Matrix n n ℂ :=
      stripF D ρ U (Complex.I * (t : ℂ)) - U * ρ - (Complex.I * (t : ℂ)) • ((T * U - U * T) * ρ)
    have hstrip_eq_it : ∀ t : ℝ, stripF D ρ U (Complex.I * (t : ℂ)) =
        alphaConj (matLog ρ) (Complex.I * (t : ℂ)) (alphaConj D (Complex.I * (t : ℂ)) U) * ρ := fun t => by
      unfold stripF alphaConj
      have hexp1 : matExp ((1 - Complex.I * (t : ℂ)) • matLog ρ) =
          matExp ((-(Complex.I * (t : ℂ))) • matLog ρ) * ρ := by
        have hadd : (1 : ℂ) - Complex.I * (t : ℂ) = -(Complex.I * (t : ℂ)) + 1 := by ring
        rw [hadd, matExp_smul_add_matLog hρ_pos, one_smul, matExp_matLog_eq_self hρ_pos]
      rw [hexp1]; simp only [Matrix.mul_assoc]
    have hR₂_bd : ∀ t : ℝ, trNorm (R₂ t) ≤
        (t ^ 2 / 2) * (trNorm ((adMat (matLog ρ))^[2] U * ρ) +
          2 * trNorm (adMat (matLog ρ) (adMat D U) * ρ) +
          opNorm ((adMat D)^[2] U)) := fun t => by
      let RD : Matrix n n ℂ := alphaConj D (Complex.I * (t : ℂ)) U - U - (Complex.I * (t : ℂ)) • adMat D U
      have hdecomp : R₂ t =
          (alphaConj (matLog ρ) (Complex.I * (t : ℂ)) U * ρ - U * ρ -
            (Complex.I * (t : ℂ)) • (adMat (matLog ρ) U * ρ)) +
          (Complex.I * (t : ℂ)) •
            (alphaConj (matLog ρ) (Complex.I * (t : ℂ)) (adMat D U) * ρ - adMat D U * ρ) +
          alphaConj (matLog ρ) (Complex.I * (t : ℂ)) RD * ρ := by
        dsimp only [R₂, RD]
        rw [hstrip_eq_it t]
        have hlin : alphaConj (matLog ρ) (Complex.I * (t : ℂ))
            (alphaConj D (Complex.I * (t : ℂ)) U - U - (Complex.I * (t : ℂ)) • adMat D U) =
            alphaConj (matLog ρ) (Complex.I * (t : ℂ)) (alphaConj D (Complex.I * (t : ℂ)) U) -
            alphaConj (matLog ρ) (Complex.I * (t : ℂ)) U -
            (Complex.I * (t : ℂ)) • alphaConj (matLog ρ) (Complex.I * (t : ℂ)) (adMat D U) := by
          unfold alphaConj
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
        rw [hlin]
        have hTU : (T * U - U * T) * ρ = adMat (matLog ρ) U * ρ + adMat D U * ρ := by
          dsimp only [T, adMat]
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul]; abel
        rw [hTU, smul_add, Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, smul_sub]
        abel
      rw [hdecomp]
      have hb1 := (alphaConj_matLog_imag_taylor_trNorm hρ_pos U t).2
      have hb2 : trNorm ((Complex.I * (t : ℂ)) •
          (alphaConj (matLog ρ) (Complex.I * (t : ℂ)) (adMat D U) * ρ - adMat D U * ρ)) ≤
          t ^ 2 * trNorm (adMat (matLog ρ) (adMat D U) * ρ) := by
        rw [trNorm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 := (alphaConj_matLog_imag_taylor_trNorm hρ_pos (adMat D U) t).1
        have hmul := mul_le_mul_of_nonneg_left h1 (abs_nonneg t)
        rw [← mul_assoc, ← sq, sq_abs] at hmul
        exact hmul
      have hb3 : trNorm (alphaConj (matLog ρ) (Complex.I * (t : ℂ)) RD * ρ) ≤
          (t ^ 2 / 2) * opNorm ((adMat D)^[2] U) := by
        rw [trNorm_alphaConj_matLog_imag_mul_rho hρ_pos RD t]
        have hρ_trNorm : trNorm ρ = 1 := by
          have h1 := trNorm_rho_rpow_mul_le hρ_pos hρ_tr (w := 0) (by simp) (by simp) 1
          have h0 : matExp ((0 : ℂ) • matLog ρ) * 1 * matExp ((1 - 0 : ℂ) • matLog ρ) = ρ := by
            have hz : matExp ((0 : ℂ) • matLog ρ) = 1 := by
              rw [matExp_smul_spectral hlogH 0]
              simp only [zero_mul, Complex.exp_zero, Matrix.diagonal_one, Matrix.mul_one]
              exact Matrix.mem_unitaryGroup_iff.mp hlogH.eigenvectorUnitary.property
            rw [hz, sub_zero, one_smul, matExp_matLog_eq_self hρ_pos, Matrix.one_mul, Matrix.one_mul]
          rw [h0] at h1
          have hge : 1 ≤ trNorm ρ := by
            have h := trace_re_mul_le_opNorm_mul_trNorm (1 : Matrix n n ℂ) ρ
            rw [Matrix.one_mul, hρ_tr, Complex.one_re] at h
            have hop1 : opNorm (1 : Matrix n n ℂ) ≤ 1 := opNorm_one_le_21
            nlinarith only [h, hop1, trNorm_nonneg ρ]
          have hop1 : opNorm (1 : Matrix n n ℂ) ≤ 1 := opNorm_one_le_21
          linarith only [h1, hge, hop1]
        have hmul := trNorm_mul_le_opNorm_mul_trNorm_21 RD ρ
        rw [hρ_trNorm, mul_one] at hmul
        exact hmul.trans (alphaConj_imag_taylor2_opNorm hD U t)
      have hring : (t ^ 2 / 2) * (trNorm ((adMat (matLog ρ))^[2] U * ρ) +
            2 * trNorm (adMat (matLog ρ) (adMat D U) * ρ) + opNorm ((adMat D)^[2] U)) =
          (t ^ 2 / 2) * trNorm ((adMat (matLog ρ))^[2] U * ρ) +
            t ^ 2 * trNorm (adMat (matLog ρ) (adMat D U) * ρ) +
            (t ^ 2 / 2) * opNorm ((adMat D)^[2] U) := by ring
      refine (trNorm_add_le _ _).trans ?_
      refine (add_le_add (trNorm_add_le _ _) le_rfl).trans ?_
      linarith only [hb1, hb2, hb3, hring]
    have hG'U_split : smoothG' D ρ U h 0 - (T * U - U * T) * ρ =
        Complex.I • ∫ t in (-h)..h, ((psiH' h t : ℝ) : ℂ) • R₂ t := by
      unfold smoothG'
      have hcontF : ContinuousOn (fun t : ℝ => ((psiH' h t : ℝ) : ℂ) • stripF D ρ U (Complex.I * (t : ℂ)))
          (Set.Icc (-h) h) :=
        hcont_ψ'.smul (hcont_FU.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
      have hcont0 : ContinuousOn (fun t : ℝ => ((psiH' h t : ℝ) : ℂ) • (U * ρ)) (Set.Icc (-h) h) :=
        hcont_ψ'.smul continuousOn_const
      have hcont1 : ContinuousOn (fun t : ℝ => ((psiH' h t : ℝ) : ℂ) •
          ((Complex.I * (t : ℂ)) • ((T * U - U * T) * ρ))) (Set.Icc (-h) h) :=
        hcont_ψ'.smul ((continuous_const.mul Complex.continuous_ofReal).continuousOn.smul continuousOn_const)
      have hR₂_expand : (fun t : ℝ => ((psiH' h t : ℝ) : ℂ) • R₂ t) =
          fun t => ((psiH' h t : ℝ) : ℂ) • stripF D ρ U (Complex.I * (t : ℂ)) -
            ((psiH' h t : ℝ) : ℂ) • (U * ρ) -
            ((psiH' h t : ℝ) : ℂ) • ((Complex.I * (t : ℂ)) • ((T * U - U * T) * ρ)) :=
        funext fun t => by dsimp only [R₂]; rw [smul_sub, smul_sub]
      rw [hR₂_expand,
        intervalIntegral.integral_sub (hIcc_h ▸ hcontF.sub hcont0).intervalIntegrable (hIcc_h ▸ hcont1).intervalIntegrable,
        intervalIntegral.integral_sub (hIcc_h ▸ hcontF).intervalIntegrable (hIcc_h ▸ hcont0).intervalIntegrable]
      have hint0 : (∫ t in (-h)..h, ((psiH' h t : ℝ) : ℂ) • (U * ρ)) = 0 := by
        rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_ofReal, hψ'_int,
          Complex.ofReal_zero, zero_smul]
      have hint1 : (∫ t in (-h)..h, ((psiH' h t : ℝ) : ℂ) • ((Complex.I * (t : ℂ)) • ((T * U - U * T) * ρ))) =
          (-Complex.I) • ((T * U - U * T) * ρ) := by
        have hrew : (fun t : ℝ => ((psiH' h t : ℝ) : ℂ) • ((Complex.I * (t : ℂ)) • ((T * U - U * T) * ρ))) =
            fun t => (Complex.I * (((t * psiH' h t : ℝ) : ℂ))) • ((T * U - U * T) * ρ) := funext fun t => by
          rw [smul_smul]; congr 1; push_cast; ring
        rw [hrew, intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_ofReal, htψ'_int]; push_cast; simp
      rw [hint0, hint1, sub_zero, smul_sub, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
      simp only [zero_add]
    rw [show (T * U - U * T) * ρ - smoothG' D ρ U h 0 =
        -(smoothG' D ρ U h 0 - (T * U - U * T) * ρ) by abel, trNorm_neg_21, hG'U_split,
      trNorm_smul, Complex.norm_I, one_mul]
    have hcontR₂ : ContinuousOn (fun t : ℝ => ((psiH' h t : ℝ) : ℂ) • R₂ t) (Set.Icc (-h) h) := by
      refine hcont_ψ'.smul ?_
      exact ((hcont_FU.comp (continuous_const.mul Complex.continuous_ofReal)).sub continuous_const |>.sub
        ((continuous_const.mul Complex.continuous_ofReal).smul continuous_const)).continuousOn
    refine (trNorm_intervalIntegral_le (by linarith only [hh]) hcontR₂).trans ?_
    let B₂ : ℝ := trNorm ((adMat (matLog ρ))^[2] U * ρ) +
      2 * trNorm (adMat (matLog ρ) (adMat D U) * ρ) + opNorm ((adMat D)^[2] U)
    have hB₂_nn : 0 ≤ B₂ := by
      have ha : 0 ≤ trNorm ((adMat (matLog ρ))^[2] U * ρ) := trNorm_nonneg _
      have hb : 0 ≤ trNorm (adMat (matLog ρ) (adMat D U) * ρ) := trNorm_nonneg _
      have hc : 0 ≤ opNorm ((adMat D)^[2] U) := norm_nonneg _
      dsimp only [B₂]; linarith only [ha, hb, hc]
    refine (intervalIntegral.integral_mono_on (a := -h) (b := h) (by linarith only [hh])
      (hIcc_h ▸ continuous_trNorm_21_final.comp_continuousOn hcontR₂).intervalIntegrable
      (intervalIntegrable_const (c := 7 * h⁻¹ ^ 2 * ((h ^ 2 / 2) * B₂)) (μ := volume))
      fun t ht => by
        rw [trNorm_smul, Complex.norm_real, Real.norm_eq_abs]
        have ht2 : t ^ 2 ≤ h ^ 2 := by
          have ha : |t| ≤ h := abs_le.mpr ht
          have := pow_le_pow_left₀ (abs_nonneg t) ha 2
          rwa [sq_abs] at this
        have hR : trNorm (R₂ t) ≤ (h ^ 2 / 2) * B₂ :=
          (hR₂_bd t).trans (mul_le_mul_of_nonneg_right (by linarith only [ht2]) hB₂_nn)
        exact mul_le_mul (hψ'_bd t ht) hR (trNorm_nonneg _) (by positivity)).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    dsimp only [B₂]; field_simp [hh.ne']; ring
  -- Combine all 4 triangle inequalities!
  have hcomb : (T * U - U * T) * ρ =
      ((T * U - U * T) * ρ - smoothG' D ρ U h 0) +
      (smoothG' D ρ U h 0 - smoothG' D ρ X h 0) +
      (smoothG' D ρ X h 0 - smoothG' D ρ X h (x : ℂ)) +
      smoothG' D ρ X h (x : ℂ) := by abel
  rw [hcomb]
  refine (trNorm_add_le _ _).trans ?_
  refine (add_le_add ((trNorm_add_le _ _).trans (add_le_add (trNorm_add_le _ _) le_rfl)) le_rfl).trans ?_
  linarith only [htaylor_bd, hrepl_bd, hshift_bd, hG'x_bd]

end StripEstimateAndTaylor

/-! ### Section 4: Final assembly of `proof_lem_2_1_local_logarithm_test` -/

section Assembly

/-- **Lemma 2.1** (Local logarithm test, QI-only core): requires only `MatrixInequalityFacts d q`,
so downstream proofs (such as Lemma 5.1) can invoke it without `LR`/`FA`/`CDL`. -/
theorem local_logarithm_test_core {d q r₀ : ℕ} {J : ℝ}
    (QI : MatrixInequalityFacts d q) :
    ∃ c c₀ L₀ : ℝ, 0 < c ∧ 0 < c₀ ∧ 1 ≤ L₀ ∧
      ∀ (I : Interaction d q r₀ J) (Λ B Bplus : Finset (Site d)) (hB : B ⊆ Λ)
        (_hBp : IsAdmissibleBPlus I Λ B Bplus) (L : ℝ) (Y : Op d q Λ),
        L₀ ≤ L → 1 ≤ B.card → (B.card : ℝ) ≤ c₀ * L →
        hsNorm Y = 1 →
        let D := inducedHam I Λ
        ckgDirichletOn hB D Y ≤ Real.exp (-(L ^ 6)) →
        let ν := Y * Yᴴ
        let ε := Real.exp (-(L ^ 4))
        let ρ := ((1 - 2 * ε : ℝ) : ℂ) • ν +
          (ε : ℂ) • twirlOp Bplus ν +
          ((ε / ((2 : ℝ) ^ (q * Λ.card)) : ℝ) : ℂ) • (1 : Op d q Λ)
        let T := matLog ρ + D
        let W := T - twirlOp B T
        trNorm (W * ρ) ≤ Real.exp (-c * L) ∧
        ∃ K : Op d q (Λ \ B), K.IsHermitian ∧
          trNorm (ν - gibbsState (D - embedOp Finset.sdiff_subset K)) ≤ Real.exp (-c * L) := by
  let Jp : ℝ := max J 0
  let Vr : ℕ := (2 * r₀ + 1) ^ d
  let c₁ : ℝ := (4 * Jp * ((1 + Vr : ℕ) : ℝ) + 1)⁻¹
  let C_tail : ℝ := 4 * ckgLetterNorm * ckgFilterConst * Real.exp (c₁ ^ 2) * c₁⁻¹
  have hc₁_pos : 0 < c₁ := inv_pos.mpr (by positivity)
  have hCtail_pos : 0 < C_tail := by
    have hckg : 0 < ckgFilterConst := by unfold ckgFilterConst; positivity
    have hlet := ckgLetterNorm_pos
    dsimp only [C_tail]; positivity
  obtain ⟨L₂, hL₂_ge1, hFW⟩ := filteredWord_bounds (d := d) (q := q) (r₀ := r₀) (J := J)
  -- Explicit scale-optimization constants matching `local_log_scale_optimization`
  let C_Λ : ℝ := 5 + 2 * (q : ℝ) * (Vr : ℝ)
  let C_h : ℝ := 7 * (2 * C_Λ ^ 2 + 8 * Jp * C_Λ + 8 * (Jp * (1 + (Vr : ℝ))) ^ 2) + 1
  let C_b : ℝ := 56 * C_tail + 1
  let C_M : ℝ := 70
  let C_s : ℝ := 16
  let c_a : ℝ := 1 / 4
  have hCh_pos : 0 < C_h := by positivity
  have hCb_pos : 0 < C_b := by positivity
  obtain ⟨c_opt, c₀_raw, L_opt, hc_opt, hc₀_raw, hL_opt, hOpt⟩ :=
    local_log_scale_optimization (max q 1) C_h C_b C_M C_s c₁ c_a 8
      (le_max_right q 1) hCh_pos hCb_pos (by norm_num) (by norm_num) hc₁_pos (by norm_num)
  let c : ℝ := c_opt / 4
  let c₀ : ℝ := min c₀_raw 1
  let L₀ : ℝ := max (max L₂ L_opt) (max 4 (max (12 / c_opt) (c_opt + 1)))
  refine ⟨c, c₀, L₀, by positivity, lt_min hc₀_raw one_pos,
    le_trans hL₂_ge1 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro I Λ B Bplus hB hBp L Y hL hB_pos hB_le hY D hDir ν ε ρ T W
  have hL_L₂ : L₂ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL_opt' : L_opt ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL_4 : 4 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL_c : 12 / c_opt ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL
  have hL_copt : c_opt + 1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL
  have hL_1 : 1 ≤ L := by linarith only [hL_4]
  have hL2_ge : 16 ≤ L ^ 2 := by nlinarith only [hL_4]
  have hL3_ge : 64 ≤ L ^ 3 := by nlinarith only [hL_4, hL2_ge]
  have hL4_ge : 256 ≤ L ^ 4 := by
    have heq : L ^ 4 = L ^ 2 * L ^ 2 := by ring
    nlinarith only [hL2_ge, heq]
  have hB_le_raw : (B.card : ℝ) ≤ c₀_raw * L :=
    hB_le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith only [hL_1]))
  have hB_le_L : (B.card : ℝ) ≤ L :=
    hB_le.trans ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith only [hL_1])).trans_eq (one_mul L))
  have hD : D.IsHermitian := inducedHam_isHermitian_21 I Λ
  have hJp : Jp = J := max_eq_left I.hJ
  have hε_pos : 0 < ε := Real.exp_pos _
  have hε_le : ε ≤ 1 / 4 := by
    have h4 : (2 : ℝ) ≤ L ^ 4 := by linarith only [hL4_ge]
    have h1 : Real.exp (-(L ^ 4)) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith only [h4])
    have h2 : (4 : ℝ) ≤ Real.exp 2 := by
      have ha : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      have hb : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith only [ha, hb]
    have h3 : Real.exp (-2) ≤ 1 / 4 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
      linarith only [h2]
    exact h1.trans h3
  have ⟨hB_Bp, hBpΛ, hBp_cl, _⟩ := hBp
  obtain ⟨hρ_pos, hρ_tr⟩ := rho_posDef_and_trace hBpΛ hY hε_pos hε_le
  obtain ⟨_, _, hρ_sub_ν⟩ := rho_sub_nu_trNorm_le hBpΛ hY hε_pos
  -- Bound `Bplus.card ≤ B.card * Vr ≤ L * Vr`
  have hBp_card : Bplus.card ≤ B.card * Vr := by
    have hsub : Bplus ⊆ B.biUnion (fun x => ball Λ x r₀) := fun z hz => by
      have hmem := hBp_cl hz
      simp only [interactionClosure, nbhd, Finset.mem_filter] at hmem
      rcases hmem.2 with ⟨x, hxB, hdist⟩
      exact Finset.mem_biUnion.mpr ⟨x, hxB, Finset.mem_filter.mpr ⟨hmem.1, hdist⟩⟩
    calc Bplus.card ≤ (B.biUnion (fun x => ball Λ x r₀)).card := Finset.card_le_card hsub
      _ ≤ ∑ x ∈ B, (ball Λ x r₀).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ B, Vr := Finset.sum_le_sum fun x _ => proof_core_lattice_and_coloring.2.2.1 d Λ x r₀
      _ = B.card * Vr := by simp
  -- Scale choices `h`, `x`, `η` matching `local_log_scale_optimization`
  let h : ℝ := Real.exp (-c₁ * L / 3)
  let x : ℝ := Real.exp (-(L ^ 3))
  let η : ℝ := C_h * (1 + L) ^ 8 * h + C_b * (B.card : ℝ) * Real.exp (-c₁ * L) / h +
    C_M * Real.exp (C_M * L ^ 2) * x / h ^ 2 +
    C_s * x⁻¹ * Real.exp (-c_a * L ^ 4) +
    C_s * Real.exp (C_M * L ^ 2 - 2 * Real.pi * (L ^ 3 - 1))
  have hh_pos : 0 < h := Real.exp_pos _
  have hh_le1 : h ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hc₁_pos, hL_1])
  have hx_pos : 0 < x := Real.exp_pos _
  have hx_lt_half : x < 1 / 2 := by
    have h3 : (1 : ℝ) < L ^ 3 := by linarith only [hL3_ge]
    have h1 : Real.exp (-(L ^ 3)) < Real.exp (-1) := Real.exp_lt_exp.mpr (by linarith only [h3])
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith only [Real.add_one_le_exp (1 : ℝ)]
    exact lt_of_lt_of_le h1 h2
  have hη_nn : 0 ≤ η := by dsimp only [η]; positivity
  -- Verify `trNorm ((T * U - U * T) * ρ) ≤ η` for every Pauli word `U = pauliWordOp hB w`
  have hcomm : ∀ w : B → Fin (4 ^ q),
      trNorm ((T * pauliWordOp hB w - pauliWordOp hB w * T) * ρ) ≤ η := by
    intro w
    let U := pauliWordOp hB w
    let X := filteredWord D hB w L
    obtain ⟨hXU, hX_strip, hX_jump⟩ := hFW I Λ B Bplus hB hBp L Y hL_L₂ hB_pos hB_le_L hY hDir w
    have hVcut : 1 ≤ L ^ 3 - 1 := by linarith only [hL3_ge]
    have hM_pos : 0 < Real.exp (3 * L ^ 2) := Real.exp_pos _
    have hstrip_w := strip_commutator_trNorm_le QI (U := U) hD hρ_pos hρ_tr hh_pos hh_le1 hx_pos hx_lt_half
      hM_pos (Real.exp_pos _).le hVcut hX_strip
      (fun s hs => hX_jump s (by linarith only [hs]))
    -- Bound the `K_ρ` order constant and `Λ₀ = max 4 (Real.log K_ρ)`
    let K_ρ : ℝ := 2 * (4 : ℝ) ^ (q * Bplus.card) * ε⁻¹
    have hK_ge1 : 1 ≤ K_ρ := by
      have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ (q * Bplus.card) := one_le_pow₀ (by norm_num)
      have hεi : (4 : ℝ) ≤ ε⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) hε_pos]; linarith only [hε_le]
      dsimp only [K_ρ]; nlinarith only [h4, hεi]
    let Λ₀ : ℝ := max 4 (Real.log K_ρ)
    have hΛ₀_le : Λ₀ ≤ C_Λ * (1 + L) ^ 4 := by
      have hlogK : Real.log K_ρ ≤ C_Λ * (1 + L) ^ 4 := by
        have hK_eq : Real.log K_ρ = Real.log 2 + ((q * Bplus.card : ℕ) : ℝ) * Real.log 4 + L ^ 4 := by
          dsimp only [K_ρ, ε]
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
            Real.log_pow, Real.log_inv, Real.log_exp]; ring
        rw [hK_eq]
        have hlog2 : Real.log 2 ≤ 1 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]; linarith only [Real.add_one_le_exp (1 : ℝ)]
        have hlog4 : Real.log 4 ≤ 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith only [hlog2]
        have hBp_real : (Bplus.card : ℝ) ≤ L * (Vr : ℝ) := by
          have hc : (Bplus.card : ℝ) ≤ (B.card : ℝ) * (Vr : ℝ) := by exact_mod_cast hBp_card
          nlinarith only [hc, hB_le_L]
        have hqBp : ((q * Bplus.card : ℕ) : ℝ) * Real.log 4 ≤ 2 * (q : ℝ) * (Vr : ℝ) * L := by
          push_cast
          have h1 : (q : ℝ) * (Bplus.card : ℝ) ≤ (q : ℝ) * (L * (Vr : ℝ)) :=
            mul_le_mul_of_nonneg_left hBp_real (Nat.cast_nonneg q)
          have h2 : (q : ℝ) * (Bplus.card : ℝ) * Real.log 4 ≤ (q : ℝ) * (L * (Vr : ℝ)) * 2 :=
            mul_le_mul h1 hlog4 (Real.log_nonneg (by norm_num)) (by positivity)
          linarith only [h2]
        have hL_pow : L ≤ (1 + L) ^ 4 := by
          have h0 : L ≤ 1 + L := by linarith
          exact h0.trans (le_self_pow₀ (by linarith only [hL_1]) (by norm_num))
        have hL4_pow : L ^ 4 ≤ (1 + L) ^ 4 := pow_le_pow_left₀ (by linarith only [hL_1]) (by linarith only [hL_1]) 4
        have h1_pow : (1 : ℝ) ≤ (1 + L) ^ 4 := one_le_pow₀ (by linarith only [hL_1])
        dsimp only [C_Λ]
        have hqVr_nn : 0 ≤ 2 * (q : ℝ) * (Vr : ℝ) := by positivity
        nlinarith only [hlog2, hqBp, hL_pow, hL4_pow, h1_pow, hqVr_nn]
      have h4_le : (4 : ℝ) ≤ C_Λ * (1 + L) ^ 4 := by
        have h1_pow : (1 : ℝ) ≤ (1 + L) ^ 4 := one_le_pow₀ (by linarith only [hL_1])
        have hC5 : (5 : ℝ) ≤ C_Λ := by dsimp only [C_Λ]; linarith [show 0 ≤ 2 * (q : ℝ) * (Vr : ℝ) by positivity]
        nlinarith only [h1_pow, hC5]
      exact max_le h4_le hlogK
    -- Bound the 3 Taylor terms:
    have hU_op : opNorm U ≤ 1 := by
      have hunit := pauliWordOp_isUnitary hB w
      have h1 := opNorm_unitary_mul_21 hunit (1 : Op d q Λ)
      rw [Matrix.mul_one] at h1; rw [h1]; exact opNorm_one_le_21
    have ht1 : trNorm ((adMat (matLog ρ))^[2] U * ρ) ≤ 2 * C_Λ ^ 2 * (1 + L) ^ 8 := by
      have hUsupp : U = embedOp hBpΛ (pauliWordOp hB_Bp w) := pauliWordOp_supported_Bplus hB hB_Bp hBpΛ w
      have hord := opOrder_conj_rho_le hBpΛ hY hε_pos hε_le (pauliWordOp hB_Bp w)
      rw [← hUsupp] at hord
      have hbd := adMat_matLog_tail_bound_poly hρ_pos hρ_tr hK_ge1 hord (j := 2) (by norm_num) (by norm_num)
      have hΛ2 : Λ₀ ^ 2 ≤ C_Λ ^ 2 * (1 + L) ^ 8 := by
        have h := pow_le_pow_left₀ (by positivity : 0 ≤ Λ₀) hΛ₀_le 2
        calc Λ₀ ^ 2 ≤ (C_Λ * (1 + L) ^ 4) ^ 2 := h
          _ = C_Λ ^ 2 * (1 + L) ^ 8 := by ring
      have hstep : 2 * Λ₀ ^ 2 * opNorm U ≤ 2 * (C_Λ ^ 2 * (1 + L) ^ 8) * 1 :=
        mul_le_mul (by linarith only [hΛ2]) hU_op (norm_nonneg _) (by positivity)
      linarith only [hbd, hstep]
    have ht2 : trNorm (adMat (matLog ρ) (adMat D U) * ρ) ≤ 4 * Jp * C_Λ * (1 + L) ^ 8 := by
      obtain ⟨Q₀, hQ₀_eq, hQ₀_norm⟩ := adMat_pauliWordOp_supported_Bplus I hB hBp w
      have hord := opOrder_conj_rho_le hBpΛ hY hε_pos hε_le Q₀
      rw [← hQ₀_eq] at hord
      have hbd := adMat_matLog_tail_bound_poly hρ_pos hρ_tr hK_ge1 hord (j := 1) (by norm_num) (by norm_num)
      simp only [Function.iterate_one, pow_one] at hbd
      have hnorm : opNorm (adMat D U) ≤ 2 * Jp * (1 + L) := by
        have hJ_nn : 0 ≤ Jp := le_max_right J 0
        have hQ₀' : opNorm (adMat D U) ≤ 2 * (B.card : ℝ) * Jp := by
          simpa only [D, U, hJp] using hQ₀_norm
        nlinarith only [hQ₀', hB_le_L, hJ_nn]
      have hstep : 2 * Λ₀ * opNorm (adMat D U) ≤ 2 * (C_Λ * (1 + L) ^ 4) * (2 * Jp * (1 + L)) :=
        mul_le_mul (by linarith only [hΛ₀_le]) hnorm (norm_nonneg _) (by positivity)
      have hpow5 : (1 + L) ^ 5 ≤ (1 + L) ^ 8 :=
        pow_le_pow_right₀ (by linarith only [hL_1]) (by norm_num)
      have hring : 2 * (C_Λ * (1 + L) ^ 4) * (2 * Jp * (1 + L)) = 4 * Jp * C_Λ * (1 + L) ^ 5 := by ring
      have hfac_nn : 0 ≤ 4 * Jp * C_Λ := by positivity
      have hstep2 := mul_le_mul_of_nonneg_left hpow5 hfac_nn
      linarith only [hbd, hstep, hring, hstep2]
    have ht3 : opNorm ((adMat D)^[2] U) ≤ 8 * (Jp * (1 + (Vr : ℝ))) ^ 2 * (1 + L) ^ 8 := by
      have hU_B : U = embedOp hB (pauliWordOp Finset.Subset.rfl w) :=
        pauliWordOp_supported_Bplus hB Finset.Subset.rfl hB w
      have hUB_op : opNorm (pauliWordOp Finset.Subset.rfl w) ≤ 1 := by
        have hunit := pauliWordOp_isUnitary Finset.Subset.rfl w
        have h1 := opNorm_unitary_mul_21 hunit (1 : Op d q B)
        rw [Matrix.mul_one] at h1; rw [h1]; exact opNorm_one_le_21
      have hbd := opNorm_adMat_iter_embedOp_le I Λ hB (pauliWordOp Finset.Subset.rfl w) 2
      rw [← hU_B] at hbd
      have hsum_le : ((B.card + Vr : ℕ) : ℝ) ≤ (1 + (Vr : ℝ)) * (1 + L) := by
        push_cast; nlinarith only [hB_le_L, hL_1, show (0 : ℝ) ≤ (Vr : ℝ) by positivity]
      have hbase : 2 * J * ((B.card + Vr : ℕ) : ℝ) ≤ 2 * Jp * ((1 + (Vr : ℝ)) * (1 + L)) := by
        rw [hJp]
        exact mul_le_mul_of_nonneg_left hsum_le (by linarith only [I.hJ])
      have hsq := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by norm_num) I.hJ) (Nat.cast_nonneg _)) hbase 2
      have hmul := mul_le_mul hUB_op hsq (by positivity) (by norm_num)
      have hfact : (Nat.factorial 2 : ℝ) = 2 := by norm_num
      rw [hfact] at hbd
      have hpow2 : (1 + L) ^ 2 ≤ (1 + L) ^ 8 :=
        pow_le_pow_right₀ (by linarith only [hL_1]) (by norm_num)
      have hring : 1 * (2 * Jp * ((1 + (Vr : ℝ)) * (1 + L))) ^ 2 * 2 =
          8 * (Jp * (1 + (Vr : ℝ))) ^ 2 * (1 + L) ^ 2 := by ring
      have hfac_nn : 0 ≤ 8 * (Jp * (1 + (Vr : ℝ))) ^ 2 := by positivity
      have hstep2 := mul_le_mul_of_nonneg_left hpow2 hfac_nn
      linarith only [hbd, hmul, hring, hstep2]
    -- Match each of the 5 terms of `strip_commutator_trNorm_le` against `η`!
    have hterm1 : 7 * h * (trNorm ((adMat (matLog ρ))^[2] U * ρ) +
        2 * trNorm (adMat (matLog ρ) (adMat D U) * ρ) + opNorm ((adMat D)^[2] U)) ≤
        C_h * (1 + L) ^ 8 * h := by
      have hsum : trNorm ((adMat (matLog ρ))^[2] U * ρ) +
          2 * trNorm (adMat (matLog ρ) (adMat D U) * ρ) + opNorm ((adMat D)^[2] U) ≤
          (2 * C_Λ ^ 2 + 8 * Jp * C_Λ + 8 * (Jp * (1 + (Vr : ℝ))) ^ 2) * (1 + L) ^ 8 := by
        linarith only [ht1, ht2, ht3]
      have h1 := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 7 * h)
      have hpow_nn : 0 ≤ (1 + L) ^ 8 * h := by positivity
      dsimp only [C_h]; nlinarith only [h1, hpow_nn]
    have hterm2 : 14 * opNorm (X - U) / h ≤ C_b * (B.card : ℝ) * Real.exp (-c₁ * L) / h := by
      have h1 : 14 * opNorm (X - U) ≤ 56 * C_tail * (B.card : ℝ) * Real.exp (-c₁ * L) := by
        linarith only [hXU]
      have h2 : 56 * C_tail * (B.card : ℝ) * Real.exp (-c₁ * L) ≤
          C_b * (B.card : ℝ) * Real.exp (-c₁ * L) := by
        dsimp only [C_b]
        have hnn : 0 ≤ (B.card : ℝ) * Real.exp (-c₁ * L) := by positivity
        nlinarith only [hnn]
      exact div_le_div_of_nonneg_right (h1.trans h2) hh_pos.le
    have hterm3 : 70 * Real.exp (3 * L ^ 2) * x / h ^ 2 ≤ C_M * Real.exp (C_M * L ^ 2) * x / h ^ 2 := by
      have hexp : Real.exp (3 * L ^ 2) ≤ Real.exp (C_M * L ^ 2) :=
        Real.exp_le_exp.mpr (by dsimp only [C_M]; nlinarith only [sq_nonneg L])
      have hmul : 70 * Real.exp (3 * L ^ 2) * x ≤ C_M * Real.exp (C_M * L ^ 2) * x := by
        dsimp only [C_M]; nlinarith only [hexp, hx_pos]
      exact div_le_div_of_nonneg_right hmul (sq_nonneg h)
    have hterm4 : x⁻¹ * Real.exp (-(1 / 4 : ℝ) * L ^ 4) ≤ C_s * x⁻¹ * Real.exp (-c_a * L ^ 4) := by
      dsimp only [C_s, c_a]
      have hnn : 0 ≤ x⁻¹ * Real.exp (-(1 / 4 : ℝ) * L ^ 4) := by positivity
      have heq : -(1 / 4 : ℝ) * L ^ 4 = -(1 / 4) * L ^ 4 := rfl
      nlinarith only [hnn]
    have hterm5 : 16 * Real.exp (3 * L ^ 2) * Real.exp (-2 * Real.pi * (L ^ 3 - 1)) ≤
        C_s * Real.exp (C_M * L ^ 2 - 2 * Real.pi * (L ^ 3 - 1)) := by
      rw [mul_assoc, ← Real.exp_add]
      dsimp only [C_s, C_M]
      have hexp : Real.exp (3 * L ^ 2 + -2 * Real.pi * (L ^ 3 - 1)) ≤
          Real.exp (70 * L ^ 2 - 2 * Real.pi * (L ^ 3 - 1)) :=
        Real.exp_le_exp.mpr (by nlinarith only [sq_nonneg L])
      linarith only [hexp]
    dsimp only [η]
    linarith only [hstrip_w, hterm1, hterm2, hterm3, hterm4, hterm5]
  -- Apply `local_log_exterior_penalty` with `ULift`-bridged `klein_type0` and `pinsker_type0`!
  obtain ⟨hWρ_le, K, hK_H, hν_gibbs⟩ :=
    local_log_exterior_penalty hB D ρ ν hD hρ_pos hρ_tr hη_nn hcomm
      (fun A₁ A₂ hA₁ hA₂ hle => klein_type0 QI A₁ A₂ hA₁ hA₂ hle)
      (fun ρ₁ σ₁ h1 h2 h3 => pinsker_type0 QI ρ₁ σ₁ h1 h2 h3)
  -- Apply `local_log_scale_optimization` (using `max q 1` so `q = 0` is also covered!)
  have hpen_opt : (1 + 2 * (4 : ℝ) ^ (q * B.card)) * η ≤ Real.exp (-c_opt * L) := by
    have hopt := hOpt L B.card hL_opt' hB_le_raw
    have h4_eq : (4 : ℝ) ^ (q * B.card) ≤ (2 : ℝ) ^ (2 * max q 1 * B.card) := by
      have h1 : (4 : ℝ) ^ (q * B.card) = (2 : ℝ) ^ (2 * q * B.card) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]; congr 1; ring
      rw [h1]
      exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (le_max_left q 1)))
    have hmul : (1 + 2 * (4 : ℝ) ^ (q * B.card)) * η ≤
        (1 + 2 * (2 : ℝ) ^ (2 * max q 1 * B.card)) * η :=
      mul_le_mul_of_nonneg_right (by linarith only [h4_eq]) hη_nn
    exact hmul.trans hopt
  -- Conclude both (2.2) and (2.3) with `c = c_opt / 4`!
  have h1_le_fac : (1 : ℝ) ≤ 1 + 2 * (4 : ℝ) ^ (q * B.card) := by
    have : (0 : ℝ) ≤ (4 : ℝ) ^ (q * B.card) := by positivity
    linarith only [this]
  have hη_le_exp : η ≤ Real.exp (-c * L) := by
    have h1 : η ≤ (1 + 2 * (4 : ℝ) ^ (q * B.card)) * η := by nlinarith only [h1_le_fac, hη_nn]
    have h2 : Real.exp (-c_opt * L) ≤ Real.exp (-c * L) :=
      Real.exp_le_exp.mpr (by dsimp only [c]; nlinarith only [hc_opt, hL_1])
    exact h1.trans (hpen_opt.trans h2)
  refine ⟨hWρ_le.trans hη_le_exp, K, hK_H, ?_⟩
  -- Bound `trNorm (ν - ρ) + √(2 * (1 + 2 * 4^(q b)) * η) ≤ exp(-c * L)`
  have hν_sub_ρ : trNorm (ν - ρ) ≤ 4 * Real.exp (-(L ^ 4)) := by
    rw [show ν - ρ = -(ρ - ν) by abel, trNorm_neg_21]; exact hρ_sub_ν
  have hexp3 : (8 : ℝ) ≤ Real.exp 3 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    have h2 : (4 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith only [h1]
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]; nlinarith only [h1, h2]
  have htermA : 4 * Real.exp (-(L ^ 4)) ≤ (1 / 2 : ℝ) * Real.exp (-c * L) := by
    have hcL : c * L ≤ L ^ 2 := by dsimp only [c]; nlinarith only [hL_copt, hL_1, hc_opt]
    have hL4_eq : L ^ 4 = L ^ 2 * L ^ 2 := by ring
    have hexp_diff : 3 + c * L ≤ L ^ 4 := by nlinarith only [hL2_ge, hcL, hL4_eq]
    have hle : Real.exp 3 * Real.exp (-(L ^ 4)) ≤ Real.exp (-c * L) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hexp_diff])
    have henn : 0 ≤ Real.exp (-(L ^ 4)) := (Real.exp_pos _).le
    nlinarith only [hexp3, hle, henn]
  have htermB : Real.sqrt (2 * (1 + 2 * (4 : ℝ) ^ (q * B.card)) * η) ≤ (1 / 2 : ℝ) * Real.exp (-c * L) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsq : ((1 / 2 : ℝ) * Real.exp (-c * L)) ^ 2 = (1 / 4 : ℝ) * Real.exp (-2 * c * L) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 1
      · norm_num
      · congr 1; push_cast; ring
    rw [hsq]
    have h2cL : 3 ≤ 2 * c * L := by
      have h1 : 12 ≤ c_opt * L := by
        have h := mul_le_mul_of_nonneg_left hL_c hc_opt.le
        rwa [mul_div_cancel₀ 12 hc_opt.ne'] at h
      dsimp only [c]; linarith only [h1]
    have h8e : 8 * Real.exp (-c_opt * L) ≤ Real.exp (-2 * c * L) := by
      have h1 : Real.exp 3 * Real.exp (-c_opt * L) ≤ Real.exp (-2 * c * L) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by dsimp only [c] at h2cL ⊢; linarith only [h2cL])
      have henn : 0 ≤ Real.exp (-c_opt * L) := (Real.exp_pos _).le
      nlinarith only [hexp3, h1, henn]
    linarith only [hpen_opt, h8e]
  linarith only [hν_gibbs, hν_sub_ρ, htermA, htermB]

/-- **Lemma 2.1** (Local logarithm test): proved directly against the exact locked Gate 1
signature from `Core/LocalLogStrip`, `Core/LocalLogMatrix`, and `Core/RankDoublingCore`. -/
theorem proof_lem_2_1_local_logarithm_test {d q r₀ : ℕ} {J : ℝ}
    (_LR : PropagationFacts d q r₀ J) (_FA : HyperbolicFourierFacts)
    (QI : MatrixInequalityFacts d q) (_CDL : SamplerFacts d q r₀ J) :
    ∃ c c₀ L₀ : ℝ, 0 < c ∧ 0 < c₀ ∧ 1 ≤ L₀ ∧
      ∀ (I : Interaction d q r₀ J) (Λ B Bplus : Finset (Site d)) (hB : B ⊆ Λ)
        (_hBp : IsAdmissibleBPlus I Λ B Bplus) (L : ℝ) (Y : Op d q Λ),
        L₀ ≤ L → 1 ≤ B.card → (B.card : ℝ) ≤ c₀ * L →
        hsNorm Y = 1 →
        let D := inducedHam I Λ
        ckgDirichletOn hB D Y ≤ Real.exp (-(L ^ 6)) →
        let ν := Y * Yᴴ
        let ε := Real.exp (-(L ^ 4))
        let ρ := ((1 - 2 * ε : ℝ) : ℂ) • ν +
          (ε : ℂ) • twirlOp Bplus ν +
          ((ε / ((2 : ℝ) ^ (q * Λ.card)) : ℝ) : ℂ) • (1 : Op d q Λ)
        let T := matLog ρ + D
        let W := T - twirlOp B T
        trNorm (W * ρ) ≤ Real.exp (-c * L) ∧
        ∃ K : Op d q (Λ \ B), K.IsHermitian ∧
          trNorm (ν - gibbsState (D - embedOp Finset.sdiff_subset K)) ≤ Real.exp (-c * L) :=
  local_logarithm_test_core QI

end Assembly

end QuantumThermalization
