-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gaussian CKG Sampler Algebraic and Integral Identities

Exact scalar, hyperbolic, and Lebesgue-integral identities underlying the
sitewise detailed-balance parent factorization (§1.1), the shifted Gaussian
jump relations (§2 eq. (2.4)), and the noncommuting Gibbs tangent and
Sylvester identities (§7.2 eqs. (7.3)–(7.4)).
-/

@[expose] public section

open MeasureTheory

namespace QuantumThermalization

/-- Gaussian acceptance weight `γ(z) = exp(-(z + 1)^2 / 2)` in dimensionless units
(inverse temperature absorbed into the Hamiltonian). -/
noncomputable def ckgGamma (z : ℝ) : ℝ :=
  Real.exp (-(z + 1) ^ 2 / 2)

/-- Gaussian frequency-filter multiplier `j_k(z) = c₀ * exp(-(z - k)^2 / 4)`. -/
noncomputable def ckgFilter (c₀ k z : ℝ) : ℝ :=
  c₀ * Real.exp (-(z - k) ^ 2 / 4)

/-- Fourier multiplier `m(a) = (1 / 2) sech(a / 4) = (2 cosh(a / 4))⁻¹` arising from the
`v`-integration against `sech(2πv) dv`. -/
noncomputable def ckgSechHalf (a : ℝ) : ℝ :=
  (2 * Real.cosh (a / 4))⁻¹

/-- Hyperbolic sinc function `sinhc(a) = sinh(a) / a` with continuous value `1` at `0`. -/
noncomputable def ckgSinhc (a : ℝ) : ℝ :=
  if a = 0 then 1 else Real.sinh a / a

/-- Frequency-overlap integral `I_{k, l} = ∫ γ(z) j_k(z) j_l(z) dz`. -/
noncomputable def ckgOverlap (c₀ k l : ℝ) : ℝ :=
  ∫ z : ℝ, ckgGamma z * ckgFilter c₀ k z * ckgFilter c₀ l z

lemma ckgGamma_pos (z : ℝ) : 0 < ckgGamma z :=
  Real.exp_pos _

lemma ckgSechHalf_pos (a : ℝ) : 0 < ckgSechHalf a := by
  unfold ckgSechHalf
  have h : 0 < Real.cosh (a / 4) := Real.cosh_pos _
  positivity

lemma ckgSinhc_zero : ckgSinhc 0 = 1 := by
  simp [ckgSinhc]

lemma ckgSinhc_of_ne_zero {a : ℝ} (ha : a ≠ 0) : ckgSinhc a = Real.sinh a / a := by
  simp [ckgSinhc, ha]

/-- Pointwise completing-the-square shift identity for the Gaussian acceptance weight
and two frequency-filtered multipliers under `z ↦ -z - 1`. -/
theorem ckgGamma_filter_pointwise_shift (c₀ k l z : ℝ) :
    ckgGamma z * ckgFilter c₀ (-k) z * ckgFilter c₀ (-l) z =
      Real.exp ((k + l) / 2) *
        (ckgGamma (-z - 1) * ckgFilter c₀ k (-z - 1) * ckgFilter c₀ l (-z - 1)) := by
  unfold ckgGamma ckgFilter
  have hexp :
      -(z + 1) ^ 2 / 2 + -(z - -k) ^ 2 / 4 + -(z - -l) ^ 2 / 4 =
        (k + l) / 2 + (-(-z - 1 + 1) ^ 2 / 2 + (-(-z - 1 - k) ^ 2 / 4 + -(-z - 1 - l) ^ 2 / 4)) := by
    ring
  calc
    Real.exp (-(z + 1) ^ 2 / 2) * (c₀ * Real.exp (-(z - -k) ^ 2 / 4)) *
        (c₀ * Real.exp (-(z - -l) ^ 2 / 4))
      = c₀ ^ 2 * Real.exp (-(z + 1) ^ 2 / 2 + -(z - -k) ^ 2 / 4 + -(z - -l) ^ 2 / 4) := by
          rw [Real.exp_add, Real.exp_add]
          ring
    _ = c₀ ^ 2 * Real.exp ((k + l) / 2 +
          (-(-z - 1 + 1) ^ 2 / 2 + (-(-z - 1 - k) ^ 2 / 4 + -(-z - 1 - l) ^ 2 / 4))) := by
          rw [hexp]
    _ = Real.exp ((k + l) / 2) *
          (Real.exp (-(-z - 1 + 1) ^ 2 / 2) * (c₀ * Real.exp (-(-z - 1 - k) ^ 2 / 4)) *
            (c₀ * Real.exp (-(-z - 1 - l) ^ 2 / 4))) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_add]
          ring

/-- Lebesgue-integral overlap shift `I_{-k, -l} = exp((k + l) / 2) * I_{k, l}`
via the measure-preserving reflection `z ↦ -z - 1`. -/
theorem ckgOverlap_neg (c₀ k l : ℝ) :
    ckgOverlap c₀ (-k) (-l) = Real.exp ((k + l) / 2) * ckgOverlap c₀ k l := by
  unfold ckgOverlap
  have hpoint :
      (fun z : ℝ => ckgGamma z * ckgFilter c₀ (-k) z * ckgFilter c₀ (-l) z) =
        fun z : ℝ =>
          Real.exp ((k + l) / 2) *
            (ckgGamma (-1 - z) * ckgFilter c₀ k (-1 - z) * ckgFilter c₀ l (-1 - z)) := by
    ext z
    have hsub : -z - 1 = -1 - z := by ring
    rw [ckgGamma_filter_pointwise_shift, hsub]
  rw [hpoint, MeasureTheory.integral_const_mul]
  congr 1
  exact MeasureTheory.integral_sub_left_eq_self
    (fun y : ℝ => ckgGamma y * ckgFilter c₀ k y * ckgFilter c₀ l y) volume (-1 : ℝ)

/-- Integrability of the Gaussian overlap integrand on `ℝ`. -/
theorem ckgOverlap_integrable (c₀ k l : ℝ) :
    Integrable (fun z : ℝ => ckgGamma z * ckgFilter c₀ k z * ckgFilter c₀ l z) := by
  have hrewrite :
      (fun z : ℝ => ckgGamma z * ckgFilter c₀ k z * ckgFilter c₀ l z) =
        fun z : ℝ =>
          (c₀ ^ 2 * Real.exp ((k + l - 2) ^ 2 / 16 - (2 + k ^ 2 + l ^ 2) / 4)) *
            Real.exp (-1 * (z - (k + l - 2) / 4) ^ 2) := by
    ext z
    unfold ckgGamma ckgFilter
    have hexp :
        -(z + 1) ^ 2 / 2 + -(z - k) ^ 2 / 4 + -(z - l) ^ 2 / 4 =
          ((k + l - 2) ^ 2 / 16 - (2 + k ^ 2 + l ^ 2) / 4) +
            -1 * (z - (k + l - 2) / 4) ^ 2 := by
      ring
    calc
      Real.exp (-(z + 1) ^ 2 / 2) * (c₀ * Real.exp (-(z - k) ^ 2 / 4)) *
          (c₀ * Real.exp (-(z - l) ^ 2 / 4))
        = c₀ ^ 2 * Real.exp (-(z + 1) ^ 2 / 2 + -(z - k) ^ 2 / 4 + -(z - l) ^ 2 / 4) := by
            rw [Real.exp_add, Real.exp_add]
            ring
      _ = c₀ ^ 2 * Real.exp (((k + l - 2) ^ 2 / 16 - (2 + k ^ 2 + l ^ 2) / 4) +
            -1 * (z - (k + l - 2) / 4) ^ 2) := by
            rw [hexp]
      _ = (c₀ ^ 2 * Real.exp ((k + l - 2) ^ 2 / 16 - (2 + k ^ 2 + l ^ 2) / 4)) *
            Real.exp (-1 * (z - (k + l - 2) / 4) ^ 2) := by
            rw [Real.exp_add]
            ring
  rw [hrewrite]
  have hgauss : Integrable (fun z : ℝ => Real.exp (-1 * z ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  exact (hgauss.comp_sub_right ((k + l - 2) / 4)).const_mul _

/-- Hyperbolic identity `exp(a) * (cosh a)⁻¹ = 1 + tanh a`. -/
theorem exp_mul_cosh_inv (a : ℝ) :
    Real.exp a * (Real.cosh a)⁻¹ = 1 + Real.tanh a := by
  have hc : Real.cosh a ≠ 0 := ne_of_gt (Real.cosh_pos a)
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  field_simp [hc]
  ring

/-- Hyperbolic identity `exp(-a) * (cosh a)⁻¹ = 1 - tanh a`. -/
theorem exp_neg_mul_cosh_inv (a : ℝ) :
    Real.exp (-a) * (Real.cosh a)⁻¹ = 1 - Real.tanh a := by
  have hc : Real.cosh a ≠ 0 := ne_of_gt (Real.cosh_pos a)
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  field_simp [hc]
  ring

/-- Hyperbolic detailed-balance identity (left/loss sign):
`exp(-a / 4) * (1 + tanh(a / 4)) / 2 = ckgSechHalf a`. -/
theorem exp_neg_mul_one_add_tanh_div_two (a : ℝ) :
    Real.exp (-a / 4) * (1 + Real.tanh (a / 4)) / 2 = ckgSechHalf a := by
  unfold ckgSechHalf
  rw [← exp_mul_cosh_inv (a / 4)]
  have h : Real.exp (-a / 4) * Real.exp (a / 4) = 1 := by
    rw [← Real.exp_add]
    have : -a / 4 + a / 4 = 0 := by ring
    rw [this, Real.exp_zero]
  have hc : Real.cosh (a / 4) ≠ 0 := ne_of_gt (Real.cosh_pos (a / 4))
  calc
    Real.exp (-a / 4) * (Real.exp (a / 4) * (Real.cosh (a / 4))⁻¹) / 2
      = (Real.exp (-a / 4) * Real.exp (a / 4)) * (Real.cosh (a / 4))⁻¹ / 2 := by ring
    _ = 1 * (Real.cosh (a / 4))⁻¹ / 2 := by rw [h]
    _ = (2 * Real.cosh (a / 4))⁻¹ := by
          field_simp [hc]

/-- Hyperbolic detailed-balance identity (right/coherent sign):
`exp(a / 4) * (1 - tanh(a / 4)) / 2 = ckgSechHalf a`. -/
theorem exp_mul_one_sub_tanh_div_two (a : ℝ) :
    Real.exp (a / 4) * (1 - Real.tanh (a / 4)) / 2 = ckgSechHalf a := by
  unfold ckgSechHalf
  rw [← exp_neg_mul_cosh_inv (a / 4)]
  have h : Real.exp (a / 4) * Real.exp (-(a / 4)) = 1 := by
    rw [← Real.exp_add]
    have : a / 4 + -(a / 4) = 0 := by ring
    rw [this, Real.exp_zero]
  have hc : Real.cosh (a / 4) ≠ 0 := ne_of_gt (Real.cosh_pos (a / 4))
  calc
    Real.exp (a / 4) * (Real.exp (-(a / 4)) * (Real.cosh (a / 4))⁻¹) / 2
      = (Real.exp (a / 4) * Real.exp (-(a / 4))) * (Real.cosh (a / 4))⁻¹ / 2 := by ring
    _ = 1 * (Real.cosh (a / 4))⁻¹ / 2 := by rw [h]
    _ = (2 * Real.cosh (a / 4))⁻¹ := by
          field_simp [hc]

/-- Mixed-term cancellation identity in the sitewise parent operator verification (§1.1):
`-m(s + t) * (exp(t / 2) * I_{-s, t} + exp(-t / 2) * I_{s, -t}) = -exp((t - s) / 4) * I_{-s, t}`
given `I_{-s, t} = exp((s - t) / 2) * I_{s, -t}`. -/
theorem ckg_mixed_term_identity (s t I_neg_s_t I_s_neg_t : ℝ)
    (hI : I_neg_s_t = Real.exp ((s - t) / 2) * I_s_neg_t) :
    -ckgSechHalf (s + t) *
        (Real.exp (t / 2) * I_neg_s_t + Real.exp (-t / 2) * I_s_neg_t) =
      -Real.exp ((t - s) / 4) * I_neg_s_t := by
  unfold ckgSechHalf
  rw [hI]
  have hc : 2 * Real.cosh ((s + t) / 4) ≠ 0 := by
    have : 0 < Real.cosh ((s + t) / 4) := Real.cosh_pos _
    linarith
  have hcosh :
      2 * Real.cosh ((s + t) / 4) =
        Real.exp ((s + t) / 4) + Real.exp (-((s + t) / 4)) := by
    rw [Real.cosh_eq]
    ring
  have hnum :
      Real.exp (t / 2) * Real.exp ((s - t) / 2) + Real.exp (-t / 2) =
        Real.exp ((t - s) / 4) * Real.exp ((s - t) / 2) *
          (Real.exp ((s + t) / 4) + Real.exp (-((s + t) / 4))) := by
    rw [← Real.exp_add, ← Real.exp_add, mul_add, ← Real.exp_add, ← Real.exp_add]
    have e1 : t / 2 + (s - t) / 2 = (t - s) / 4 + (s - t) / 2 + (s + t) / 4 := by ring
    have e2 : -t / 2 = (t - s) / 4 + (s - t) / 2 + -((s + t) / 4) := by ring
    rw [e1, e2]
  rw [← hcosh] at hnum
  have hcalc :
      Real.exp (t / 2) * (Real.exp ((s - t) / 2) * I_s_neg_t) + Real.exp (-t / 2) * I_s_neg_t =
        (Real.exp ((t - s) / 4) * (Real.exp ((s - t) / 2) * I_s_neg_t)) *
          (2 * Real.cosh ((s + t) / 4)) := by
    calc
      Real.exp (t / 2) * (Real.exp ((s - t) / 2) * I_s_neg_t) + Real.exp (-t / 2) * I_s_neg_t
        = (Real.exp (t / 2) * Real.exp ((s - t) / 2) + Real.exp (-t / 2)) * I_s_neg_t := by ring
      _ = (Real.exp ((t - s) / 4) * Real.exp ((s - t) / 2) * (2 * Real.cosh ((s + t) / 4))) *
            I_s_neg_t := by rw [hnum]
      _ = (Real.exp ((t - s) / 4) * (Real.exp ((s - t) / 2) * I_s_neg_t)) *
            (2 * Real.cosh ((s + t) / 4)) := by ring
  rw [hcalc]
  field_simp [hc]

/-- Mixed-term identity specialized directly to the Lebesgue overlap integral `ckgOverlap`. -/
theorem ckg_mixed_term_overlap (c₀ s t : ℝ) :
    -ckgSechHalf (s + t) *
        (Real.exp (t / 2) * ckgOverlap c₀ (-s) t +
          Real.exp (-t / 2) * ckgOverlap c₀ s (-t)) =
      -Real.exp ((t - s) / 4) * ckgOverlap c₀ (-s) t := by
  apply ckg_mixed_term_identity
  have h := ckgOverlap_neg c₀ s (-t)
  simp only [neg_neg] at h
  have hsub : (s + -t) / 2 = (s - t) / 2 := by ring
  rw [hsub] at h
  exact h

/-- Imaginary-time shift identity for the Gaussian filter multiplier (§2 eq. (2.4)):
`exp(r * ξ) * exp(-(ξ - z)^2 / 4) = exp(r * z + r^2) * exp(-(ξ - (z + 2 * r))^2 / 4)`. -/
theorem ckg_filter_shift_exp (r ξ z : ℝ) :
    Real.exp (r * ξ) * Real.exp (-(ξ - z) ^ 2 / 4) =
      Real.exp (r * z + r ^ 2) * Real.exp (-(ξ - (z + 2 * r)) ^ 2 / 4) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- Shifted Gaussian filter multiplier in terms of `ckgFilter`. -/
theorem ckg_filter_shift (c₀ r ξ z : ℝ) :
    Real.exp (r * ξ) * ckgFilter c₀ ξ z =
      Real.exp (r * z + r ^ 2) * ckgFilter c₀ ξ (z + 2 * r) := by
  unfold ckgFilter
  have h1 : -(z - ξ) ^ 2 / 4 = -(ξ - z) ^ 2 / 4 := by ring
  have h2 : -(z + 2 * r - ξ) ^ 2 / 4 = -(ξ - (z + 2 * r)) ^ 2 / 4 := by ring
  rw [h1, h2]
  calc
    Real.exp (r * ξ) * (c₀ * Real.exp (-(ξ - z) ^ 2 / 4))
      = c₀ * (Real.exp (r * ξ) * Real.exp (-(ξ - z) ^ 2 / 4)) := by ring
    _ = c₀ * (Real.exp (r * z + r ^ 2) * Real.exp (-(ξ - (z + 2 * r)) ^ 2 / 4)) := by
          rw [ckg_filter_shift_exp]
    _ = Real.exp (r * z + r ^ 2) * (c₀ * Real.exp (-(ξ - (z + 2 * r)) ^ 2 / 4)) := by ring

/-- Noncommuting Gibbs tangent divided-difference identity (§7.2 eqs. (7.3)–(7.4)):
for `u ≠ u'`, `-1/2 * exp(-(u + u') / 4) * sinhc((u - u') / 4) = (exp(-u/2) - exp(-u'/2)) / (u - u')`. -/
theorem ckg_noncommuting_tangent {u u' : ℝ} (h : u ≠ u') :
    -((1 : ℝ) / 2) * Real.exp (-(u + u') / 4) * ckgSinhc ((u - u') / 4) =
      (Real.exp (-u / 2) - Real.exp (-u' / 2)) / (u - u') := by
  have hsub : u - u' ≠ 0 := sub_ne_zero.mpr h
  have hdiv : (u - u') / 4 ≠ 0 := div_ne_zero hsub (by norm_num)
  rw [ckgSinhc_of_ne_zero hdiv, Real.sinh_eq]
  have hexp1 : Real.exp (-(u + u') / 4) * Real.exp ((u - u') / 4) = Real.exp (-u' / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp2 : Real.exp (-(u + u') / 4) * Real.exp (-((u - u') / 4)) = Real.exp (-u / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    -((1 : ℝ) / 2) * Real.exp (-(u + u') / 4) *
        ((Real.exp ((u - u') / 4) - Real.exp (-((u - u') / 4))) / 2 / ((u - u') / 4))
      = -(Real.exp (-(u + u') / 4) * Real.exp ((u - u') / 4) -
          Real.exp (-(u + u') / 4) * Real.exp (-((u - u') / 4))) / (u - u') := by
          field_simp [hsub]
          ring
    _ = (Real.exp (-u / 2) - Real.exp (-u' / 2)) / (u - u') := by
          rw [hexp1, hexp2]
          ring

/-- Sylvester multiplier identity (§7.2, `M_f Ω = W(P)` for `f = sech(Δ/4) P`,
`Ω = σ^{1/2} ∝ exp(-D/2)`, `W(P) = σ^{1/4} P σ^{1/4}`):
`(1/2) * (exp(-u/2) + exp(-u'/2)) * (cosh((u - u')/4))⁻¹ = exp(-(u + u')/4)`. -/
theorem ckg_sylvester_identity (u u' : ℝ) :
    ((1 : ℝ) / 2) * (Real.exp (-u / 2) + Real.exp (-u' / 2)) *
        (Real.cosh ((u - u') / 4))⁻¹ =
      Real.exp (-(u + u') / 4) := by
  have hc : Real.cosh ((u - u') / 4) ≠ 0 := ne_of_gt (Real.cosh_pos _)
  have h1 : Real.exp (-(u + u') / 4) * Real.exp ((u - u') / 4) = Real.exp (-u' / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (-(u + u') / 4) * Real.exp (-((u - u') / 4)) = Real.exp (-u / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hsum :
      Real.exp (-u / 2) + Real.exp (-u' / 2) =
        Real.exp (-(u + u') / 4) * (2 * Real.cosh ((u - u') / 4)) := by
    rw [Real.cosh_eq]
    calc
      Real.exp (-u / 2) + Real.exp (-u' / 2)
        = Real.exp (-(u + u') / 4) * Real.exp (-((u - u') / 4)) +
            Real.exp (-(u + u') / 4) * Real.exp ((u - u') / 4) := by rw [h1, h2]
      _ = Real.exp (-(u + u') / 4) *
            (2 * ((Real.exp ((u - u') / 4) + Real.exp (-((u - u') / 4))) / 2)) := by ring
  rw [hsum]
  field_simp [hc]

end QuantumThermalization
