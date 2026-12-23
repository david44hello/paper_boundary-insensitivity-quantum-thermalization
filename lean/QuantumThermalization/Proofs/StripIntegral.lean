-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import QuantumThermalization.Defs.SpinAlgebra

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import QuantumThermalization.Core.LocalLogMatrix
import QuantumThermalization.Core.LocalLogFilter

/-!
# The `csc²` strip integral

For a matrix function `G` that is differentiable and bounded in trace norm on the closed strip
`0 ≤ Re w ≤ 1`, and for `0 < x < 1/2`,
`‖G'(x)‖₁ ≤ (π / 2) ∫ ‖G(iv) - G(1+iv)‖₁ / (sin²(π x) + sinh²(π v)) dv`.

The proof has five steps.
1. Modulus of the complex sine, and the distance of the cotangent to `∓ i`.
2. The function `π² (g(w) - g(x)) / sin²(π(w-x)) - π g'(x) cot(π(w-x))` has a removable
   singularity at `x`. It is written with `dslope`, so it is differentiable on the whole strip.
3. The Cauchy integral theorem on the rectangle `[0,1] × [-R,R]` for this function.
4. The limit `R → ∞` for scalar functions.
5. The matrix case, by duality between the trace norm and the operator norm.
-/

public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder
open MeasureTheory Filter Topology

namespace StripIntegral

/-! ### Step 1: sine and cotangent -/

private lemma norm_sq_sin (a b : ℝ) :
    ‖Complex.sin (a + b * Complex.I)‖ ^ 2 = Real.sin a ^ 2 + Real.sinh b ^ 2 := by
  have h : Complex.sin (a + b * Complex.I) = ((Real.sin a * Real.cosh b : ℝ) : ℂ) +
      ((Real.cos a * Real.sinh b : ℝ) : ℂ) * Complex.I := by
    rw [Complex.sin_add_mul_I]; push_cast; ring
  rw [h, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  have h1 := Real.sin_sq_add_cos_sq a
  have h2 := Real.cosh_sq b
  linear_combination Real.sin a ^ 2 * h2 + Real.sinh b ^ 2 * h1

private lemma abs_sinh_le_norm_sin (a b : ℝ) :
    |Real.sinh b| ≤ ‖Complex.sin (a + b * Complex.I)‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_sin]
  nlinarith [sq_nonneg (Real.sin a)]

private lemma cot_top (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ‖Complex.cos (a + b * Complex.I) / Complex.sin (a + b * Complex.I) + Complex.I‖ ≤
      Real.exp (-b) / Real.sinh b := by
  have hs : 0 < Real.sinh b := Real.sinh_pos_iff.mpr hb
  have hle := abs_sinh_le_norm_sin a b
  rw [abs_of_pos hs] at hle
  have hne : Complex.sin (a + b * Complex.I) ≠ 0 := norm_pos_iff.mp (hs.trans_le hle)
  have h : Complex.cos (a + b * Complex.I) / Complex.sin (a + b * Complex.I) + Complex.I =
      Complex.exp ((a + b * Complex.I) * Complex.I) / Complex.sin (a + b * Complex.I) := by
    rw [Complex.exp_mul_I]; field_simp
  rw [h, norm_div, Complex.norm_exp]
  have hre : ((a + b * Complex.I) * Complex.I).re = -b := by simp
  rw [hre]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le hs hle

private lemma cot_bot (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ‖Complex.cos (a + (-b : ℝ) * Complex.I) / Complex.sin (a + (-b : ℝ) * Complex.I)
      - Complex.I‖ ≤ Real.exp (-b) / Real.sinh b := by
  have hs : 0 < Real.sinh b := Real.sinh_pos_iff.mpr hb
  have hle := abs_sinh_le_norm_sin a (-b)
  rw [Real.sinh_neg, abs_neg, abs_of_pos hs] at hle
  have hne : Complex.sin (a + (-b : ℝ) * Complex.I) ≠ 0 := norm_pos_iff.mp (hs.trans_le hle)
  have h : Complex.cos (a + (-b : ℝ) * Complex.I) / Complex.sin (a + (-b : ℝ) * Complex.I)
      - Complex.I = Complex.exp (-(a + (-b : ℝ) * Complex.I) * Complex.I) /
        Complex.sin (a + (-b : ℝ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; field_simp; ring
  rw [h, norm_div, Complex.norm_exp]
  have hre : (-(a + (-b : ℝ) * Complex.I) * Complex.I).re = -b := by simp
  rw [hre]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le hs hle

private lemma sin_strip {x : ℝ} (h0 : 0 < x) (h1 : x < 1) {w : ℂ} (hw0 : 0 ≤ w.re)
    (hw1 : w.re ≤ 1) (h : Complex.sin (Real.pi * (w - x)) = 0) : w = x := by
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hwk : w - x = k := by
    apply mul_left_cancel₀ hpi; rw [hk]; ring
  have hre : w.re - x = k := by
    have := congrArg Complex.re hwk; simpa using this
  have hk1 : (k : ℝ) < 1 := by linarith
  have hk2 : (-1 : ℝ) < k := by linarith
  have hk0 : k = 0 := by
    have h3 : k < 1 := by exact_mod_cast hk1
    have h4 : -1 < k := by exact_mod_cast hk2
    omega
  rw [hk0] at hwk
  simpa [sub_eq_zero] using hwk

/-! ### Step 2: the function without a pole -/

/-- The numerator `π² (g(w) - g(x)) - π c sin(π(w-x)) cos(π(w-x))`. -/
private noncomputable def numN (g : ℂ → ℂ) (x c w : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ 2 * (g w - g x)
    - Real.pi * c * Complex.sin (Real.pi * (w - x)) * Complex.cos (Real.pi * (w - x))

/-- `sin(π(w-x))`. -/
private noncomputable def sinS (x w : ℂ) : ℂ := Complex.sin (Real.pi * (w - x))

/-- The quotient `numN / sinS²`, continued over the point `x`. -/
private noncomputable def quotF (g : ℂ → ℂ) (x c w : ℂ) : ℂ :=
  dslope (dslope (numN g x c) x) x w / (dslope (sinS x) x w) ^ 2

/-- The closed unit strip. -/
private def strip : Set ℂ := {w | 0 ≤ w.re ∧ w.re ≤ 1}

private lemma strip_mem_nhds {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : strip ∈ 𝓝 (x : ℂ) := by
  have hopen : IsOpen {w : ℂ | 0 < w.re ∧ w.re < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  refine mem_of_superset (hopen.mem_nhds ?_) fun w hw => ⟨hw.1.le, hw.2.le⟩
  exact ⟨by simpa using h0, by simpa using h1⟩

private lemma hasDerivAt_lin (x w : ℂ) :
    HasDerivAt (fun u : ℂ => (Real.pi : ℂ) * (u - x)) (Real.pi : ℂ) w := by
  simpa using ((hasDerivAt_id w).sub_const x).const_mul (Real.pi : ℂ)

private lemma hasDerivAt_sinS (x w : ℂ) :
    HasDerivAt (sinS x) (Complex.cos (Real.pi * (w - x)) * Real.pi) w :=
  (hasDerivAt_lin x w).csin

private lemma hasDerivAt_numN {g : ℂ → ℂ} {x c w d : ℂ} (hg : HasDerivAt g d w) :
    HasDerivAt (numN g x c)
      ((Real.pi : ℂ) ^ 2 * d
        - (Real.pi * c * (Complex.cos (Real.pi * (w - x)) * Real.pi)
            * Complex.cos (Real.pi * (w - x))
          + Real.pi * c * Complex.sin (Real.pi * (w - x))
            * (-Complex.sin (Real.pi * (w - x)) * Real.pi))) w :=
  ((hg.sub_const (g x)).const_mul ((Real.pi : ℂ) ^ 2)).sub
    (((hasDerivAt_lin x w).csin.const_mul (Real.pi * c)).mul (hasDerivAt_lin x w).ccos)

private lemma dslope_sinS_ne_zero {x : ℝ} (h0 : 0 < x) (h1 : x < 1) {w : ℂ} (hw : w ∈ strip) :
    dslope (sinS x) x w ≠ 0 := by
  by_cases hwx : w = x
  · rw [hwx, dslope_same, (hasDerivAt_sinS x x).deriv]
    simp [Real.pi_ne_zero]
  · rw [dslope_of_ne _ hwx, slope_def_field]
    have h2 : sinS x x = 0 := by simp [sinS]
    rw [h2, sub_zero]
    exact div_ne_zero (fun h => hwx (sin_strip h0 h1 hw.1 hw.2 h)) (sub_ne_zero.mpr hwx)

private lemma quotF_differentiableOn {g g' : ℂ → ℂ} {x : ℝ} (h0 : 0 < x) (h1 : x < 1)
    (hg : ∀ w ∈ strip, HasDerivAt g (g' w) w) (c : ℂ) :
    DifferentiableOn ℂ (quotF g x c) strip := by
  have hS := strip_mem_nhds h0 h1
  have hN : DifferentiableOn ℂ (numN g x c) strip := fun w hw =>
    (hasDerivAt_numN (hg w hw)).differentiableAt.differentiableWithinAt
  have hs : DifferentiableOn ℂ (sinS x) strip := fun w _ =>
    (hasDerivAt_sinS x w).differentiableAt.differentiableWithinAt
  have hN2 := (Complex.differentiableOn_dslope hS).mpr
    ((Complex.differentiableOn_dslope hS).mpr hN)
  have hs1 := (Complex.differentiableOn_dslope hS).mpr hs
  exact hN2.div (hs1.pow 2) fun w hw => pow_ne_zero 2 (dslope_sinS_ne_zero h0 h1 hw)

private lemma quotF_eq {g g' : ℂ → ℂ} {x : ℝ} (h0 : 0 < x) (h1 : x < 1)
    (hg : ∀ w ∈ strip, HasDerivAt g (g' w) w) {w : ℂ} (hw : w ∈ strip) (hwx : w ≠ x) :
    quotF g x (g' x) w =
      (Real.pi : ℂ) ^ 2 * (g w - g x) / Complex.sin (Real.pi * (w - x)) ^ 2
        - Real.pi * g' x *
          (Complex.cos (Real.pi * (w - x)) / Complex.sin (Real.pi * (w - x))) := by
  have hxS : (x : ℂ) ∈ strip := mem_of_mem_nhds (strip_mem_nhds h0 h1)
  have hNx : numN g x (g' x) x = 0 := by simp [numN]
  have hSx : sinS x x = 0 := by simp [sinS]
  have hN1 : dslope (numN g x (g' x)) x x = 0 := by
    rw [dslope_same, (hasDerivAt_numN (hg x hxS)).deriv]
    simp; ring
  have hsin : Complex.sin (Real.pi * (w - x)) ≠ 0 := fun h => hwx (sin_strip h0 h1 hw.1 hw.2 h)
  have hsub : w - x ≠ 0 := sub_ne_zero.mpr hwx
  have hA : dslope (dslope (numN g x (g' x)) x) x w = numN g x (g' x) w / (w - x) / (w - x) := by
    rw [dslope_of_ne _ hwx, slope_def_field, hN1, sub_zero, dslope_of_ne _ hwx, slope_def_field,
      hNx, sub_zero]
  have hB : dslope (sinS x) x w = Complex.sin (Real.pi * (w - x)) / (w - x) := by
    rw [dslope_of_ne _ hwx, slope_def_field, hSx, sub_zero, sinS]
  rw [quotF, hA, hB, numN]
  field_simp

/-! ### Step 3: the finite rectangle -/

/-- The error of the horizontal sides at height `R`. -/
private noncomputable def errE (M c R : ℝ) : ℝ :=
  2 * Real.pi ^ 2 * M / Real.sinh (Real.pi * R) ^ 2
    + Real.pi * c * (Real.exp (-(Real.pi * R)) / Real.sinh (Real.pi * R))

private lemma horizontal_mem {u b : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (u + b * Complex.I : ℂ) ∈ strip := by
  constructor
  · simpa using hu.1
  · simpa using hu.2

private lemma horizontal_bound {g g' : ℂ → ℂ} {M x R : ℝ} (h0 : 0 < x) (h1 : x < 1)
    (hR : 0 < R) (hg : ∀ w ∈ strip, HasDerivAt g (g' w) w) (hM : ∀ w ∈ strip, ‖g w‖ ≤ M)
    {b : ℝ} (hb : |b| = R) {σ : ℂ}
    (hσ : ∀ a : ℝ, ‖Complex.cos (a + (Real.pi * b : ℝ) * Complex.I) /
      Complex.sin (a + (Real.pi * b : ℝ) * Complex.I) + σ‖ ≤
        Real.exp (-(Real.pi * R)) / Real.sinh (Real.pi * R))
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ‖quotF g x (g' x) (u + b * Complex.I) - Real.pi * g' x * σ‖ ≤ errE M ‖g' x‖ R := by
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb; linarith
  have hw := horizontal_mem (b := b) hu
  have hxS : (x : ℂ) ∈ strip := mem_of_mem_nhds (strip_mem_nhds h0 h1)
  have hwx : (u + b * Complex.I : ℂ) ≠ x := by
    intro h; apply hb0; simpa using congrArg Complex.im h
  have harg : (Real.pi : ℂ) * ((u + b * Complex.I) - x) =
      ((Real.pi * (u - x) : ℝ) : ℂ) + (Real.pi * b : ℝ) * Complex.I := by
    push_cast; ring
  have hsinh : 0 < Real.sinh (Real.pi * R) :=
    Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hR)
  have habs : |Real.sinh (Real.pi * b)| = Real.sinh (Real.pi * R) := by
    rw [Real.abs_sinh, abs_mul, hb, abs_of_pos Real.pi_pos]
  have hsin := abs_sinh_le_norm_sin (Real.pi * (u - x)) (Real.pi * b)
  rw [habs] at hsin
  rw [quotF_eq h0 h1 hg hw hwx, harg]
  set z : ℂ := ((Real.pi * (u - x) : ℝ) : ℂ) + (Real.pi * b : ℝ) * Complex.I with hz
  set w : ℂ := (u + b * Complex.I : ℂ) with hwdef
  have hsplit : (Real.pi : ℂ) ^ 2 * (g w - g x) / Complex.sin z ^ 2
      - Real.pi * g' x * (Complex.cos z / Complex.sin z) - Real.pi * g' x * σ =
      (Real.pi : ℂ) ^ 2 * (g w - g x) / Complex.sin z ^ 2
        - Real.pi * g' x * (Complex.cos z / Complex.sin z + σ) := by ring
  rw [hsplit]
  have hpi : ‖(Real.pi : ℂ)‖ = Real.pi := by
    rw [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hgg : ‖g w - g x‖ ≤ 2 * M :=
    (norm_sub_le _ _).trans (by linarith [hM w hw, hM x hxS])
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div, norm_mul, norm_pow, norm_pow, hpi]
    have hnum : Real.pi ^ 2 * ‖g w - g x‖ ≤ 2 * Real.pi ^ 2 * M := by
      nlinarith [mul_le_mul_of_nonneg_left hgg (sq_nonneg Real.pi)]
    have hnum0 : 0 ≤ Real.pi ^ 2 * ‖g w - g x‖ := by positivity
    exact div_le_div₀ (hnum0.trans hnum) hnum (by positivity)
      (pow_le_pow_left₀ hsinh.le hsin 2)
  · rw [norm_mul, norm_mul, hpi]
    exact mul_le_mul_of_nonneg_left (hσ _) (by positivity)

private lemma horizontal_integral {g g' : ℂ → ℂ} {M x R : ℝ} (h0 : 0 < x) (h1 : x < 1)
    (hR : 0 < R) (hg : ∀ w ∈ strip, HasDerivAt g (g' w) w) (hM : ∀ w ∈ strip, ‖g w‖ ≤ M)
    {b : ℝ} (hb : |b| = R) {σ : ℂ}
    (hσ : ∀ a : ℝ, ‖Complex.cos (a + (Real.pi * b : ℝ) * Complex.I) /
      Complex.sin (a + (Real.pi * b : ℝ) * Complex.I) + σ‖ ≤
        Real.exp (-(Real.pi * R)) / Real.sinh (Real.pi * R)) :
    ‖(∫ u : ℝ in (0 : ℝ)..1, quotF g x (g' x) (u + b * Complex.I)) - Real.pi * g' x * σ‖ ≤
      errE M ‖g' x‖ R := by
  have hcont : ContinuousOn (fun u : ℝ => quotF g x (g' x) (u + b * Complex.I))
      (Set.uIcc (0 : ℝ) 1) := by
    refine (quotF_differentiableOn h0 h1 hg (g' x)).continuousOn.comp
      (by fun_prop) fun u hu => ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    exact horizontal_mem hu
  have hint := hcont.intervalIntegrable (μ := volume)
  have heq : (∫ u : ℝ in (0 : ℝ)..1, quotF g x (g' x) (u + b * Complex.I))
      - Real.pi * g' x * σ =
      ∫ u : ℝ in (0 : ℝ)..1,
        (quotF g x (g' x) (u + b * Complex.I) - Real.pi * g' x * σ) := by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp
  rw [heq]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun u : ℝ => quotF g x (g' x) (u + b * Complex.I) - Real.pi * g' x * σ)
    (C := errE M ‖g' x‖ R) (fun u hu => by
      rw [Set.uIoc_of_le zero_le_one] at hu
      exact horizontal_bound h0 h1 hR hg hM hb hσ ⟨hu.1.le, hu.2⟩)
  simpa using h

/-- The integrand on the two vertical sides. -/
private noncomputable def vertH (g : ℂ → ℂ) (x : ℝ) (v : ℝ) : ℂ :=
  (g (1 + Complex.I * v) - g (Complex.I * v)) / Complex.sin (Real.pi * (Complex.I * v - x)) ^ 2

private lemma left_mem (v : ℝ) : Complex.I * v ∈ strip := by
  constructor <;> simp

private lemma right_mem (v : ℝ) : 1 + Complex.I * v ∈ strip := by
  constructor <;> simp

private lemma vertical_diff {g g' : ℂ → ℂ} {x : ℝ} (h0 : 0 < x) (h1 : x < 1)
    (hg : ∀ w ∈ strip, HasDerivAt g (g' w) w) (y : ℝ) :
    quotF g x (g' x) (1 + Complex.I * y) - quotF g x (g' x) (Complex.I * y) =
      (Real.pi : ℂ) ^ 2 * vertH g x y := by
  have hne1 : (1 + Complex.I * y : ℂ) ≠ x := by
    intro h
    have := congrArg Complex.re h
    simp at this; linarith
  have hne0 : (Complex.I * y : ℂ) ≠ x := by
    intro h
    have := congrArg Complex.re h
    simp at this; linarith
  rw [quotF_eq h0 h1 hg (right_mem y) hne1, quotF_eq h0 h1 hg (left_mem y) hne0]
  have harg : (Real.pi : ℂ) * (1 + Complex.I * y - x) =
      Real.pi * (Complex.I * y - x) + Real.pi := by ring
  rw [harg, Complex.sin_add_pi, Complex.cos_add_pi, neg_div_neg_eq, neg_sq, vertH]
  ring

private lemma strip_rect {g g' : ℂ → ℂ} {M x R : ℝ} (h0 : 0 < x) (h1 : x < 1)
    (hR : 0 < R) (hg : ∀ w ∈ strip, HasDerivAt g (g' w) w) (hM : ∀ w ∈ strip, ‖g w‖ ≤ M) :
    ‖(∫ y : ℝ in (-R)..R, (Real.pi : ℂ) ^ 2 * vertH g x y) - 2 * Real.pi * g' x‖ ≤
      2 * errE M ‖g' x‖ R := by
  have hpR : 0 < Real.pi * R := mul_pos Real.pi_pos hR
  have hF := quotF_differentiableOn h0 h1 hg (g' x)
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (quotF g x (g' x)) (⟨0, -R⟩ : ℂ) (⟨1, R⟩ : ℂ) (hF.mono (by
      intro w hw
      rw [Complex.mem_reProdIm, Set.uIcc_of_le zero_le_one] at hw
      exact hw.1))
  simp only at hrect
  have hbot := horizontal_integral (b := -R) (σ := -Complex.I) h0 h1 hR hg hM
    (by rw [abs_neg, abs_of_pos hR]) (fun a => by
      have := cot_bot a hpR
      rw [mul_neg, ← sub_eq_add_neg]; exact this)
  have htop := horizontal_integral (b := R) (σ := Complex.I) h0 h1 hR hg hM
    (abs_of_pos hR) (fun a => cot_top a hpR)
  have hc1 : Continuous fun y : ℝ => quotF g x (g' x) (1 + Complex.I * y) :=
    continuousOn_univ.mp (hF.continuousOn.comp (by fun_prop) fun y _ => right_mem y)
  have hc0 : Continuous fun y : ℝ => quotF g x (g' x) (Complex.I * y) :=
    continuousOn_univ.mp (hF.continuousOn.comp (by fun_prop) fun y _ => left_mem y)
  have hV : (∫ y : ℝ in (-R)..R, (Real.pi : ℂ) ^ 2 * vertH g x y) =
      (∫ y : ℝ in (-R)..R, quotF g x (g' x) (((1 : ℝ) : ℂ) + y * Complex.I)) -
        ∫ y : ℝ in (-R)..R, quotF g x (g' x) (((0 : ℝ) : ℂ) + y * Complex.I) := by
    have e1 : ∀ y : ℝ, (((1 : ℝ) : ℂ) + y * Complex.I) = 1 + Complex.I * y := fun y => by
      push_cast; ring
    have e0 : ∀ y : ℝ, (((0 : ℝ) : ℂ) + y * Complex.I) = Complex.I * y := fun y => by
      push_cast; ring
    simp only [e1, e0]
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc0.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun y _ => (vertical_diff h0 h1 hg y).symm
  rw [hV]
  set V1 := ∫ y : ℝ in (-R)..R, quotF g x (g' x) (((1 : ℝ) : ℂ) + y * Complex.I)
  set V0 := ∫ y : ℝ in (-R)..R, quotF g x (g' x) (((0 : ℝ) : ℂ) + y * Complex.I)
  set B := ∫ u : ℝ in (0 : ℝ)..1, quotF g x (g' x) (u + ((-R : ℝ) : ℂ) * Complex.I)
  set T := ∫ u : ℝ in (0 : ℝ)..1, quotF g x (g' x) (u + (R : ℂ) * Complex.I)
  have hkey : V1 - V0 - 2 * Real.pi * g' x =
      Complex.I * ((B - Real.pi * g' x * -Complex.I) - (T - Real.pi * g' x * Complex.I)) := by
    have h2 : B - T + Complex.I * V1 - Complex.I * V0 = 0 := by simpa [smul_eq_mul] using hrect
    linear_combination (-Complex.I) * h2 +
      (V1 - V0 - 2 * Real.pi * g' x) * Complex.I_sq
  rw [hkey, norm_mul, Complex.norm_I, one_mul, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add hbot htop)

/-! ### Step 4: the limit, scalar case -/

private lemma norm_sq_sin_vertical (x v : ℝ) :
    ‖Complex.sin (Real.pi * (Complex.I * v - x))‖ ^ 2 =
      Real.sin (Real.pi * x) ^ 2 + Real.sinh (Real.pi * v) ^ 2 := by
  have harg : (Real.pi : ℂ) * (Complex.I * v - x) =
      ((-(Real.pi * x) : ℝ) : ℂ) + (Real.pi * v : ℝ) * Complex.I := by
    push_cast; ring
  rw [harg, norm_sq_sin, Real.sin_neg, neg_sq]

private lemma sin_pos_strip {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 0 < Real.sin (Real.pi * x) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0) (by nlinarith [Real.pi_pos])

/-- Lower bound of the denominator. -/
private lemma denom_lower (x v : ℝ) :
    Real.sin (Real.pi * x) ^ 2 * (1 + v ^ 2) ≤
      Real.sin (Real.pi * x) ^ 2 + Real.sinh (Real.pi * v) ^ 2 := by
  have hs1 : Real.sin (Real.pi * x) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have hv : v ^ 2 ≤ Real.sinh (Real.pi * v) ^ 2 := by
    rw [← sq_abs v, ← sq_abs (Real.sinh _), Real.abs_sinh]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    refine le_trans ?_ (Real.self_le_sinh_iff.mpr (abs_nonneg _))
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [abs_nonneg v, Real.pi_gt_three]
  nlinarith [mul_le_mul_of_nonneg_right hs1 (sq_nonneg v)]

/-- A continuous nonnegative numerator with an upper bound gives an integrable quotient. -/
private lemma integrable_quotient {x : ℝ} (h0 : 0 < x) (h1 : x < 1) {f : ℝ → ℝ} {K : ℝ}
    (hf : Continuous f) (hf0 : ∀ v, 0 ≤ f v) (hfK : ∀ v, f v ≤ K) :
    Integrable fun v : ℝ =>
      f v / (Real.sin (Real.pi * x) ^ 2 + Real.sinh (Real.pi * v) ^ 2) := by
  have hs := sin_pos_strip h0 h1
  have hden : ∀ v : ℝ, 0 < Real.sin (Real.pi * x) ^ 2 + Real.sinh (Real.pi * v) ^ 2 := fun v => by
    positivity
  have hcont : Continuous fun v : ℝ =>
      f v / (Real.sin (Real.pi * x) ^ 2 + Real.sinh (Real.pi * v) ^ 2) :=
    hf.div (by fun_prop) fun v => (hden v).ne'
  refine (integrable_inv_one_add_sq.const_mul (K / Real.sin (Real.pi * x) ^ 2)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (div_nonneg (hf0 v) (hden v).le), ← div_eq_mul_inv, div_div]
  exact div_le_div₀ ((hf0 v).trans (hfK v)) (hfK v) (by positivity) (denom_lower x v)

private lemma continuous_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G G' : ℂ → E} (hG : ∀ w ∈ strip, HasDerivAt G (G' w) w) :
    Continuous fun v : ℝ => G (Complex.I * v) :=
  continuous_iff_continuousAt.mpr fun v =>
    ContinuousAt.comp (f := fun v : ℝ => Complex.I * (v : ℂ)) (g := G)
      (hG _ (left_mem v)).continuousAt (by fun_prop)

private lemma continuous_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G G' : ℂ → E} (hG : ∀ w ∈ strip, HasDerivAt G (G' w) w) :
    Continuous fun v : ℝ => G (1 + Complex.I * v) :=
  continuous_iff_continuousAt.mpr fun v =>
    ContinuousAt.comp (f := fun v : ℝ => 1 + Complex.I * (v : ℂ)) (g := G)
      (hG _ (right_mem v)).continuousAt (by fun_prop)

private lemma norm_vertH (g : ℂ → ℂ) (x v : ℝ) :
    ‖vertH g x v‖ = ‖g (Complex.I * v) - g (1 + Complex.I * v)‖ /
      (Real.sin (Real.pi * x) ^ 2 + Real.sinh (Real.pi * v) ^ 2) := by
  rw [vertH, norm_div, norm_pow, norm_sq_sin_vertical, norm_sub_rev]

private lemma tendsto_errE (M c : ℝ) : Tendsto (fun R : ℝ => 2 * errE M c R) atTop (𝓝 0) := by
  have hpR : Tendsto (fun R : ℝ => Real.pi * R) atTop atTop :=
    tendsto_id.const_mul_atTop Real.pi_pos
  have hsinh : Tendsto (fun R : ℝ => Real.sinh (Real.pi * R)) atTop atTop :=
    tendsto_atTop_mono' atTop
      ((eventually_ge_atTop (0 : ℝ)).mono fun R hR =>
        Real.self_le_sinh_iff.mpr (mul_nonneg Real.pi_pos.le hR)) hpR
  have hexp : Tendsto (fun R : ℝ => Real.exp (-(Real.pi * R))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hpR
  have h1 : Tendsto (fun R : ℝ => 2 * Real.pi ^ 2 * M / Real.sinh (Real.pi * R) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hsinh)
  have h2 := (hexp.div_atTop hsinh).const_mul (Real.pi * c)
  simpa [errE] using (h1.add h2).const_mul 2

private lemma strip_scalar {g g' : ℂ → ℂ} {M x : ℝ} (h0 : 0 < x) (h1 : x < 1)
    (hg : ∀ w ∈ strip, HasDerivAt g (g' w) w) (hM : ∀ w ∈ strip, ‖g w‖ ≤ M) :
    Integrable (fun v : ℝ => ‖g (Complex.I * v) - g (1 + Complex.I * v)‖ /
      (Real.sin (Real.pi * x) ^ 2 + Real.sinh (Real.pi * v) ^ 2)) ∧
    ‖g' x‖ ≤ (Real.pi / 2) * ∫ v : ℝ, ‖g (Complex.I * v) - g (1 + Complex.I * v)‖ /
      (Real.sin (Real.pi * x) ^ 2 + Real.sinh (Real.pi * v) ^ 2) := by
  have hs := sin_pos_strip h0 h1
  have hcl := continuous_left hg
  have hcr := continuous_right hg
  have hint := integrable_quotient h0 h1 (K := 2 * M)
    (f := fun v : ℝ => ‖g (Complex.I * v) - g (1 + Complex.I * v)‖) (hcl.sub hcr).norm
    (fun v => norm_nonneg _) (fun v => (norm_sub_le _ _).trans
      (by linarith [hM _ (left_mem v), hM _ (right_mem v)]))
  refine ⟨hint, ?_⟩
  have hsin_ne : ∀ v : ℝ, Complex.sin (Real.pi * (Complex.I * v - x)) ^ 2 ≠ 0 := fun v h => by
    have h2 := norm_sq_sin_vertical x v
    rw [← norm_pow, h, norm_zero] at h2
    nlinarith [sq_nonneg (Real.sinh (Real.pi * v)), pow_pos hs 2]
  have hHcont : Continuous (vertH g x) :=
    (hcr.sub hcl).div (by fun_prop) hsin_ne
  have hHint : Integrable (vertH g x) := by
    rw [← integrable_norm_iff hHcont.aestronglyMeasurable]
    simpa only [norm_vertH] using hint
  have hlim := intervalIntegral_tendsto_integral (hHint.const_mul ((Real.pi : ℂ) ^ 2))
    tendsto_neg_atTop_atBot tendsto_id
  have herr : Tendsto (fun R : ℝ => (∫ y : ℝ in (-R)..R, (Real.pi : ℂ) ^ 2 * vertH g x y)
      - 2 * Real.pi * g' x) atTop (𝓝 0) :=
    squeeze_zero_norm' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR =>
      strip_rect h0 h1 hR hg hM) (tendsto_errE M ‖g' x‖)
  have huniq := tendsto_nhds_unique (hlim.sub_const (2 * Real.pi * g' x)) herr
  rw [integral_const_mul, sub_eq_zero] at huniq
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hval : g' x = (Real.pi / 2 : ℝ) * ∫ v : ℝ, vertH g x v := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hpi)
    rw [← huniq]; push_cast; ring
  rw [hval, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa only [norm_vertH] using norm_integral_le_integral_norm (μ := volume) (vertH g x)

/-! ### Step 5: the matrix case -/

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma trNorm_sub_le' (A B : Matrix n n ℂ) : trNorm (A - B) ≤ trNorm A + trNorm B := by
  have h := trNorm_add_le A ((-1 : ℂ) • B)
  rw [trNorm_smul, norm_neg, norm_one, one_mul, neg_one_smul, ← sub_eq_add_neg] at h
  exact h

private lemma trNorm_le_norm (X : Matrix n n ℂ) :
    trNorm X ≤ trNorm (1 : Matrix n n ℂ) * ‖X‖ := by
  obtain ⟨V, hV, hVX⟩ := exists_polar_contraction_21 X
  have h1 := norm_trace_mul_le_opNorm_mul_trNorm (V * X) (1 : Matrix n n ℂ)
  rw [Matrix.mul_one] at h1
  have h2 : opNorm (V * X) ≤ ‖X‖ := by
    unfold opNorm at hV ⊢
    calc ‖V * X‖ ≤ ‖V‖ * ‖X‖ := norm_mul_le _ _
      _ ≤ 1 * ‖X‖ := mul_le_mul_of_nonneg_right hV (norm_nonneg _)
      _ = ‖X‖ := one_mul _
  rw [hVX, mul_comm]
  exact (Complex.re_le_norm _).trans
    (h1.trans (mul_le_mul_of_nonneg_right h2 (trNorm_nonneg _)))

private lemma continuous_trNorm : Continuous fun M : Matrix n n ℂ => trNorm M := by
  have hdiff : ∀ A B : Matrix n n ℂ, trNorm A - trNorm B ≤ trNorm (1 : Matrix n n ℂ) * dist A B :=
    fun A B => by
      have h := trNorm_add_le (A - B) B
      rw [sub_add_cancel] at h
      have h2 := trNorm_le_norm (A - B)
      rw [dist_eq_norm]
      linarith
  refine (LipschitzWith.of_dist_le_mul (K := ⟨trNorm (1 : Matrix n n ℂ), trNorm_nonneg _⟩)
    fun A B => ?_).continuous
  rw [Real.dist_eq, abs_le]
  have h1 := hdiff A B
  have h2 := hdiff B A
  rw [dist_comm] at h2
  constructor
  · change -(trNorm (1 : Matrix n n ℂ) * dist A B) ≤ _
    linarith
  · exact h1

end StripIntegral

open StripIntegral in
/-- The `csc²` strip integral on `0 ≤ Re w ≤ 1`: for `G` differentiable and bounded in trace norm
on the closed strip and `0 < x < 1/2`,
`‖G'(x)‖₁ ≤ (π / 2) ∫_{-∞}^∞ ‖G(iv) - G(1+iv)‖₁ / (sin²(π x) + sinh²(π v)) dv`. -/
theorem complex_strip_csc2_integral_proved {n : Type*} [Fintype n] [DecidableEq n]
    (G G' : ℂ → Matrix n n ℂ) (M x : ℝ) :
    0 < M → 0 < x → x < 1 / 2 →
    (∀ w : ℂ, 0 ≤ w.re → w.re ≤ 1 → HasDerivAt G (G' w) w ∧ trNorm (G w) ≤ M) →
    trNorm (G' x) ≤
      (Real.pi / 2) * ∫ v : ℝ,
        trNorm (G (Complex.I * (v : ℂ)) - G (1 + Complex.I * (v : ℂ))) /
          (Real.sin (Real.pi * x) ^ 2 + Real.sinh (Real.pi * v) ^ 2) := by
  intro _ h0 hx hG
  have h1 : x < 1 := by linarith
  have hGd : ∀ w ∈ strip, HasDerivAt G (G' w) w := fun w hw => (hG w hw.1 hw.2).1
  have hGM : ∀ w ∈ strip, trNorm (G w) ≤ M := fun w hw => (hG w hw.1 hw.2).2
  obtain ⟨V, hV, hVx⟩ := exists_polar_contraction_21 (G' x)
  let L : Matrix n n ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    ((Matrix.traceLinearMap n ℂ ℂ).comp (LinearMap.mulLeft ℂ V))
  have hL : ∀ A, L A = (V * A).trace := fun A => rfl
  have hLle : ∀ A, ‖L A‖ ≤ trNorm A := fun A => by
    rw [hL]
    exact (norm_trace_mul_le_opNorm_mul_trNorm V A).trans
      ((mul_le_mul_of_nonneg_right hV (trNorm_nonneg A)).trans (one_mul _).le)
  have hgd : ∀ w ∈ strip, HasDerivAt (fun w => L (G w)) (L (G' w)) w := fun w hw =>
    L.hasFDerivAt.comp_hasDerivAt w (hGd w hw)
  obtain ⟨hint, hle⟩ := strip_scalar (g := fun w => L (G w)) (g' := fun w => L (G' w)) h0 h1 hgd
    fun w hw => (hLle _).trans (hGM w hw)
  have hbig := integrable_quotient h0 h1 (K := 2 * M)
    (f := fun v : ℝ => trNorm (G (Complex.I * v) - G (1 + Complex.I * v)))
    (continuous_trNorm.comp ((continuous_left hGd).sub (continuous_right hGd)))
    (fun v => trNorm_nonneg _) (fun v => (trNorm_sub_le' _ _).trans
      (by linarith [hGM _ (left_mem v), hGM _ (right_mem v)]))
  have hstart : trNorm (G' x) ≤ ‖L (G' x)‖ := by
    rw [hVx, hL]; exact Complex.re_le_norm _
  refine hstart.trans (hle.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  refine integral_mono hint hbig fun v => ?_
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← map_sub]
  exact hLle _

end QuantumThermalization
