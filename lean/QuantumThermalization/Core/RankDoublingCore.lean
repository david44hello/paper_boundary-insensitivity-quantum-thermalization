-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rank-Doubling Entropy Hessian Core (§6 Lemma 6.1)

Pure-Mathlib analytic and finite-sum inequalities underlying the dimension-independent
rank-doubling upper Taylor bound for the homogeneous entropy:
- divided-difference upper bound for `f'(u) = 2 u (log(u^2) + 1)` across zero,
- Abel summation by parts against an antitone sequence,
- classical KL nonnegativity (Gibbs inequality) with `0 * log 0 = 0`,
- pair-grouping `log 2` entropy bound.
-/

@[expose] public section

open Finset

namespace QuantumThermalization

/-- The scalar entropy density `f(u) = u^2 * log(u^2)` (with `f(0) = 0`). -/
noncomputable def entropyDensity (u : ℝ) : ℝ :=
  u ^ 2 * Real.log (u ^ 2)

/-- Continuous first derivative `f'(u) = 2 * u * (log(u^2) + 1)` (with `f'(0) = 0`). -/
noncomputable def entropyDensityDeriv (u : ℝ) : ℝ :=
  2 * u * (Real.log (u ^ 2) + 1)

/-- Second derivative `f''(u) = 2 * log(u^2) + 6` for `u ≠ 0`. -/
noncomputable def entropyDensityDeriv2 (u : ℝ) : ℝ :=
  2 * Real.log (u ^ 2) + 6

lemma entropyDensityDeriv_zero : entropyDensityDeriv 0 = 0 := by
  simp [entropyDensityDeriv]

lemma continuous_entropyDensityDeriv : Continuous entropyDensityDeriv := by
  have hlog : Continuous (fun u : ℝ => u * Real.log u) := Real.continuous_mul_log
  have hrewrite :
      entropyDensityDeriv = fun u : ℝ => 4 * (u * Real.log u) + 2 * u := by
    ext u
    unfold entropyDensityDeriv
    rw [Real.log_pow]
    push_cast
    ring
  rw [hrewrite]
  exact (continuous_const.mul hlog).add (continuous_const.mul continuous_id)

lemma hasDerivAt_entropyDensity (u : ℝ) :
    HasDerivAt entropyDensity (entropyDensityDeriv u) u := by
  by_cases hu : u = 0
  · subst hu
    rw [hasDerivAt_iff_tendsto_slope_zero, entropyDensityDeriv_zero]
    have hEq : (fun t : ℝ => t⁻¹ • (entropyDensity (0 + t) - entropyDensity 0)) =
        fun t : ℝ => 2 * (t * Real.log t) := by
      ext t
      by_cases ht : t = 0
      · simp [ht, entropyDensity]
      · unfold entropyDensity
        simp only [zero_add, zero_pow (by norm_num : 2 ≠ 0), zero_mul, sub_zero, smul_eq_mul]
        rw [Real.log_pow]
        push_cast
        field_simp [ht]
    rw [hEq]
    have hcont : ContinuousAt (fun t : ℝ => (2 : ℝ) * (t * Real.log t)) 0 :=
      (continuous_const.mul Real.continuous_mul_log).continuousAt
    have hlim : Filter.Tendsto (fun t : ℝ => 2 * (t * Real.log t)) (nhds 0) (nhds 0) := by
      simpa using hcont.tendsto
    exact hlim.mono_left nhdsWithin_le_nhds
  · unfold entropyDensity entropyDensityDeriv
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u)
    have hlog : HasDerivAt (fun t : ℝ => Real.log (t ^ 2)) ((2 * u) / u ^ 2) u :=
      hsq.log (pow_ne_zero 2 hu)
    convert hsq.mul hlog using 1
    field_simp [hu]

lemma hasDerivAt_entropyDensityDeriv {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt entropyDensityDeriv (entropyDensityDeriv2 u) u := by
  unfold entropyDensityDeriv entropyDensityDeriv2
  have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 u := by
    simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u)
  have h2 : HasDerivAt (fun t : ℝ => Real.log (t ^ 2) + 1) ((2 * u) / u ^ 2) u := by
    simpa using (hsq.log (pow_ne_zero 2 hu)).add_const (1 : ℝ)
  convert h1.mul h2 using 1
  field_simp [hu]
  ring

/-- Divided-difference upper bound for `f'(u) = 2 u (log(u^2) + 1)` across zero (§6 Lemma 6.1):
for any `x ≠ y`, `(f'(x) - f'(y)) / (x - y) ≤ 2 * log (max (x^2) (y^2)) + 6`. -/
theorem entropyDensityDeriv_divided_diff_le {x y : ℝ} (hxy : x ≠ y) :
    (entropyDensityDeriv x - entropyDensityDeriv y) / (x - y) ≤
      2 * Real.log (max (x ^ 2) (y ^ 2)) + 6 := by
  set M : ℝ := max (x ^ 2) (y ^ 2)
  have hMpos : 0 < M := by
    by_cases hx : x = 0
    · have hy : y ≠ 0 := by rintro rfl; exact hxy hx
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hy) (le_max_right _ _)
    · exact lt_of_lt_of_le (sq_pos_of_ne_zero hx) (le_max_left _ _)
  set R : ℝ := Real.sqrt M
  have hRsq : R ^ 2 = M := Real.sq_sqrt hMpos.le
  have hRpos : 0 < R := Real.sqrt_pos.mpr hMpos
  let h : ℝ → ℝ := fun u => (2 * Real.log M + 6) * u - entropyDensityDeriv u
  have hcont : Continuous h :=
    (continuous_const.mul continuous_id).sub continuous_entropyDensityDeriv
  have hderiv : ∀ u : ℝ, u ≠ 0 →
      HasDerivAt h (2 * (Real.log M - Real.log (u ^ 2))) u := by
    intro u hu
    have hlin : HasDerivAt (fun t : ℝ => (2 * Real.log M + 6) * t) (2 * Real.log M + 6) u := by
      simpa using (hasDerivAt_id u).const_mul (2 * Real.log M + 6)
    convert hlin.sub (hasDerivAt_entropyDensityDeriv hu) using 1
    unfold entropyDensityDeriv2
    ring
  have hmono_nonneg : MonotoneOn h (Set.Icc 0 R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 R) hcont.continuousOn
    · intro u hu
      rw [interior_Icc] at hu
      exact (hderiv u (ne_of_gt hu.1)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hderiv u (ne_of_gt hu.1)).deriv]
      have hu2_pos : 0 < u ^ 2 := sq_pos_of_ne_zero (ne_of_gt hu.1)
      have hu2_le : u ^ 2 ≤ M := by
        calc u ^ 2 ≤ R ^ 2 := by nlinarith [hu.1, hu.2]
        _ = M := hRsq
      linarith [Real.log_le_log hu2_pos hu2_le]
  have hmono_nonpos : MonotoneOn h (Set.Icc (-R) 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (-R) 0) hcont.continuousOn
    · intro u hu
      rw [interior_Icc] at hu
      exact (hderiv u (ne_of_lt hu.2)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hderiv u (ne_of_lt hu.2)).deriv]
      have hu2_pos : 0 < u ^ 2 := sq_pos_of_ne_zero (ne_of_lt hu.2)
      have hu2_le : u ^ 2 ≤ M := by
        calc u ^ 2 ≤ R ^ 2 := by nlinarith [hu.1, hu.2]
        _ = M := hRsq
      linarith [Real.log_le_log hu2_pos hu2_le]
  have hmono : MonotoneOn h (Set.Icc (-R) R) := by
    intro a ha b hb hab
    rcases le_total a 0 with ha0 | ha0
    · rcases le_total b 0 with hb0 | hb0
      · exact hmono_nonpos ⟨ha.1, ha0⟩ ⟨hb.1, hb0⟩ hab
      · exact le_trans
          (hmono_nonpos ⟨ha.1, ha0⟩ ⟨by linarith, le_rfl⟩ ha0)
          (hmono_nonneg ⟨le_rfl, hRpos.le⟩ ⟨hb0, hb.2⟩ hb0)
    · exact hmono_nonneg ⟨ha0, ha.2⟩ ⟨le_trans ha0 hab, hb.2⟩ hab
  have hx_mem : x ∈ Set.Icc (-R) R := by
    have hsq : x ^ 2 ≤ R ^ 2 := hRsq.symm ▸ le_max_left _ _
    have habs : |x| ≤ R := by nlinarith [abs_nonneg x, sq_abs x, hRpos.le]
    exact abs_le.mp habs
  have hy_mem : y ∈ Set.Icc (-R) R := by
    have hsq : y ^ 2 ≤ R ^ 2 := hRsq.symm ▸ le_max_right _ _
    have habs : |y| ≤ R := by nlinarith [abs_nonneg y, sq_abs y, hRpos.le]
    exact abs_le.mp habs
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have hle : h x ≤ h y := hmono hx_mem hy_mem hlt.le
    have hdiff : entropyDensityDeriv y - entropyDensityDeriv x ≤
        (2 * Real.log M + 6) * (y - x) := by
      dsimp only [h] at hle
      linarith
    have hpos : 0 < y - x := sub_pos.mpr hlt
    have hdiv : (entropyDensityDeriv y - entropyDensityDeriv x) / (y - x) ≤
        2 * Real.log M + 6 := (div_le_iff₀ hpos).mpr hdiff
    have hsym : (entropyDensityDeriv x - entropyDensityDeriv y) / (x - y) =
        (entropyDensityDeriv y - entropyDensityDeriv x) / (y - x) := by
      field_simp [sub_ne_zero.mpr hxy, sub_ne_zero.mpr hxy.symm]
      ring
    rwa [hsym]
  · have hle : h y ≤ h x := hmono hy_mem hx_mem hgt.le
    have hdiff : entropyDensityDeriv x - entropyDensityDeriv y ≤
        (2 * Real.log M + 6) * (x - y) := by
      dsimp only [h] at hle
      linarith
    exact (div_le_iff₀ (sub_pos.mpr hgt)).mpr hdiff

/-- Abel summation by parts against an antitone sequence (§6 Lemma 6.1):
if `w` is antitone, `∑ i, u i = ∑ i, v i`, and every strict tail sum satisfies
`∑ i with k < i, v i ≤ ∑ i with k < i, u i`, then `∑ i, u i * w i ≤ ∑ i, v i * w i`. -/
theorem abel_summation_antitone {m : ℕ} (u v w : Fin m → ℝ)
    (hw : Antitone w)
    (hsum : ∑ i : Fin m, u i = ∑ i : Fin m, v i)
    (htail : ∀ k : Fin m,
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => k < i), v i ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => k < i), u i) :
    ∑ i : Fin m, u i * w i ≤ ∑ i : Fin m, v i * w i := by
  induction m with
  | zero => simp
  | succ n ih =>
    -- Telescope `w i = w 0 + ∑ k : Fin n with k.castSucc < i, (w k.succ - w k.castSucc)`.
    have htelescope : ∀ i : Fin (n + 1),
        w i = w 0 + ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.castSucc < i),
          (w k.succ - w k.castSucc) := by
      intro i
      obtain ⟨j, hj⟩ := i
      induction j with
      | zero =>
        have hempty : Finset.univ.filter (fun k : Fin n => k.castSucc < (⟨0, hj⟩ : Fin (n + 1))) = ∅ := by
          ext k
          simp
        rw [hempty, Finset.sum_empty, add_zero]
        rfl
      | succ j ihj =>
        have hj' : j < n + 1 := Nat.lt_of_succ_lt hj
        have hjn : j < n := Nat.lt_of_succ_lt_succ hj
        have hstep := ihj hj'
        let k0 : Fin n := ⟨j, hjn⟩
        have hfilter :
            Finset.univ.filter (fun k : Fin n => k.castSucc < (⟨j + 1, hj⟩ : Fin (n + 1))) =
              insert k0 (Finset.univ.filter (fun k : Fin n => k.castSucc < (⟨j, hj'⟩ : Fin (n + 1)))) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.lt_def, Fin.val_castSucc, Fin.ext_iff, k0]
          omega
        have hnotmem : k0 ∉ Finset.univ.filter (fun k : Fin n => k.castSucc < (⟨j, hj'⟩ : Fin (n + 1))) := by
          simp [k0]
        rw [hfilter, Finset.sum_insert hnotmem]
        have hk0_cast : k0.castSucc = (⟨j, hj'⟩ : Fin (n + 1)) := rfl
        have hk0_succ : k0.succ = (⟨j + 1, hj⟩ : Fin (n + 1)) := rfl
        rw [hk0_cast, hk0_succ]
        linarith
    have hdiff :
        ∑ i : Fin (n + 1), (u i - v i) * w i =
          w 0 * (∑ i : Fin (n + 1), (u i - v i)) +
            ∑ k : Fin n, (w k.succ - w k.castSucc) *
              (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => k.castSucc < i), (u i - v i)) := by
      have h1 :
          ∑ i : Fin (n + 1), (u i - v i) * w i =
            ∑ i : Fin (n + 1),
              ((u i - v i) * w 0 +
                ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.castSucc < i),
                  (u i - v i) * (w k.succ - w k.castSucc)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [htelescope i, mul_add, Finset.mul_sum]
      rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, mul_comm (∑ i, (u i - v i)) (w 0)]
      congr 1
      have hswap :
          ∑ i : Fin (n + 1),
              ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.castSucc < i),
                (u i - v i) * (w k.succ - w k.castSucc) =
            ∑ k : Fin n,
              ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => k.castSucc < i),
                (u i - v i) * (w k.succ - w k.castSucc) := by
        simp_rw [Finset.sum_filter]
        exact Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hzero : ∑ i : Fin (n + 1), (u i - v i) = 0 := by
      rw [Finset.sum_sub_distrib, hsum, sub_self]
    have hnonpos :
        ∑ k : Fin n, (w k.succ - w k.castSucc) *
          (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => k.castSucc < i), (u i - v i)) ≤ 0 := by
      refine Finset.sum_nonpos fun k _ => ?_
      have hwle : w k.succ - w k.castSucc ≤ 0 := by
        have hle : k.castSucc ≤ k.succ := Fin.castSucc_le_succ k
        linarith [hw hle]
      have htail_nn :
          0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => k.castSucc < i), (u i - v i) := by
        rw [Finset.sum_sub_distrib]
        linarith [htail k.castSucc]
      exact mul_nonpos_of_nonpos_of_nonneg hwle htail_nn
    have htot : ∑ i : Fin (n + 1), (u i - v i) * w i ≤ 0 := by
      rw [hdiff, hzero, mul_zero, zero_add]
      exact hnonpos
    have hsub : ∑ i : Fin (n + 1), (u i - v i) * w i =
        (∑ i : Fin (n + 1), u i * w i) - ∑ i : Fin (n + 1), v i * w i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith

/-- Classical KL nonnegativity (Gibbs inequality, §6 Lemma 6.1):
for `v i ≥ 0`, `p i > 0`, `∑ v i = a > 0`, `∑ p i = 1`,
`∑ i, v i * log(p i) ≤ ∑ i, v i * log(v i / a)` (using Lean's convention `0 * log 0 = 0`). -/
theorem classical_kl_nonneg {m : ℕ} (v p : Fin m → ℝ) (a : ℝ)
    (hv : ∀ i, 0 ≤ v i)
    (hp : ∀ i, 0 < p i)
    (hva : ∑ i : Fin m, v i = a)
    (ha : 0 < a)
    (hp1 : ∑ i : Fin m, p i = 1) :
    ∑ i : Fin m, v i * Real.log (p i) ≤ ∑ i : Fin m, v i * Real.log (v i / a) := by
  have hpt : ∀ i : Fin m,
      v i * Real.log (p i) - v i * Real.log (v i / a) ≤ a * p i - v i := by
    intro i
    rcases eq_or_lt_of_le (hv i) with h0 | hpos
    · rw [← h0]
      simp only [zero_mul, sub_zero]
      exact mul_nonneg ha.le (hp i).le
    · have hratio : 0 < a * p i / v i := div_pos (mul_pos ha (hp i)) hpos
      have hlog := Real.log_le_sub_one_of_pos hratio
      have hlog_eq : Real.log (p i) - Real.log (v i / a) = Real.log (a * p i / v i) := by
        rw [Real.log_div (ne_of_gt hpos) (ne_of_gt ha),
          Real.log_div (ne_of_gt (mul_pos ha (hp i))) (ne_of_gt hpos),
          Real.log_mul (ne_of_gt ha) (ne_of_gt (hp i))]
        ring
      have hmul : v i * (Real.log (p i) - Real.log (v i / a)) ≤ v i * (a * p i / v i - 1) := by
        rw [hlog_eq]
        exact mul_le_mul_of_nonneg_left hlog hpos.le
      have hsimp : v i * (a * p i / v i - 1) = a * p i - v i := by
        field_simp [ne_of_gt hpos]
      linarith
  have hsum :
      ∑ i : Fin m, (v i * Real.log (p i) - v i * Real.log (v i / a)) ≤
        ∑ i : Fin m, (a * p i - v i) :=
    Finset.sum_le_sum fun i _ => hpt i
  have hrhs : ∑ i : Fin m, (a * p i - v i) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hp1, hva]
    ring
  rw [Finset.sum_sub_distrib, hrhs] at hsum
  linarith

/-- Two-term pair-grouping entropy inequality:
for `x ≥ 0`, `y ≥ 0`, `a > 0`,
`(x + y) * log ((x + y) / a) ≤ x * log (x / a) + y * log (y / a) + (x + y) * log 2`. -/
theorem pair_group_two_le {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 < a) :
    (x + y) * Real.log ((x + y) / a) ≤
      x * Real.log (x / a) + y * Real.log (y / a) + (x + y) * Real.log 2 := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp only [zero_add, zero_mul]
    linarith [mul_nonneg hy hlog2]
  · rcases eq_or_lt_of_le hy with rfl | hypos
    · simp only [add_zero, zero_mul]
      linarith [mul_nonneg hxpos.le hlog2]
    · have hxy : 0 < x + y := add_pos hxpos hypos
      have h1 := Real.log_le_sub_one_of_pos (div_pos hxy (mul_pos (by norm_num : (0 : ℝ) < 2) hxpos))
      have h2 := Real.log_le_sub_one_of_pos (div_pos hxy (mul_pos (by norm_num : (0 : ℝ) < 2) hypos))
      have hm1 : x * Real.log ((x + y) / (2 * x)) ≤ (y - x) / 2 := by
        have h := mul_le_mul_of_nonneg_left h1 hxpos.le
        have hs : x * ((x + y) / (2 * x) - 1) = (y - x) / 2 := by
          field_simp [ne_of_gt hxpos]
          ring
        linarith
      have hm2 : y * Real.log ((x + y) / (2 * y)) ≤ (x - y) / 2 := by
        have h := mul_le_mul_of_nonneg_left h2 hypos.le
        have hs : y * ((x + y) / (2 * y) - 1) = (x - y) / 2 := by
          field_simp [ne_of_gt hypos]
          ring
        linarith
      have hlogx : Real.log ((x + y) / (2 * x)) =
          Real.log ((x + y) / a) - Real.log (x / a) - Real.log 2 := by
        rw [Real.log_div (ne_of_gt hxy) (ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 2) hxpos)),
          Real.log_mul (by norm_num) (ne_of_gt hxpos),
          Real.log_div (ne_of_gt hxy) (ne_of_gt ha),
          Real.log_div (ne_of_gt hxpos) (ne_of_gt ha)]
        ring
      have hlogy : Real.log ((x + y) / (2 * y)) =
          Real.log ((x + y) / a) - Real.log (y / a) - Real.log 2 := by
        rw [Real.log_div (ne_of_gt hxy) (ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 2) hypos)),
          Real.log_mul (by norm_num) (ne_of_gt hypos),
          Real.log_div (ne_of_gt hxy) (ne_of_gt ha),
          Real.log_div (ne_of_gt hypos) (ne_of_gt ha)]
        ring
      rw [hlogx] at hm1
      rw [hlogy] at hm2
      linarith

/-- Re-index a sum over `Fin (2 * m)` into consecutive pairs. -/
private lemma sum_fin_two_mul (m : ℕ) (f : ℕ → ℝ) :
    ∑ j : Fin (2 * m), f j.val =
      ∑ i : Fin m, (f (2 * i.val) + f (2 * i.val + 1)) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hstep1 :
        ∑ j : Fin (2 * (n + 1)), f j.val =
          (∑ j : Fin (2 * n + 1), f j.val) + f (2 * n + 1) := by
      let e : Fin (2 * (n + 1)) ≃ Fin ((2 * n + 1) + 1) :=
        finCongr (by omega)
      have hcomp := Equiv.sum_comp e (fun j : Fin ((2 * n + 1) + 1) => f j.val)
      have hlhs : ∑ j : Fin (2 * (n + 1)), f j.val =
          ∑ j : Fin (2 * (n + 1)), f (e j).val := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [e]
      rw [hlhs, hcomp, Fin.sum_univ_castSucc]
      simp
    have hstep2 :
        ∑ j : Fin (2 * n + 1), f j.val =
          (∑ j : Fin (2 * n), f j.val) + f (2 * n) := by
      rw [Fin.sum_univ_castSucc]
      simp
    rw [hstep1, hstep2, add_assoc, ih]
    simp

/-- Pair-grouping `log 2` entropy bound (§6 Lemma 6.1):
for `s : ℕ → ℝ`, `a = ∑ j : Fin (2 * m), (s j)^2 > 0`, and
`v i = (s (2 * i))^2 + (s (2 * i + 1))^2`,
`∑ i : Fin m, v i * log (v i / a) ≤ ∑ j : Fin (2 * m), (s j)^2 * log ((s j)^2 / a) + a * log 2`. -/
theorem pair_grouping_log2_bound {m : ℕ} (s : ℕ → ℝ) (a : ℝ)
    (ha_eq : a = ∑ j : Fin (2 * m), (s j) ^ 2)
    (ha : 0 < a) :
    let v : Fin m → ℝ := fun i => (s (2 * i.val)) ^ 2 + (s (2 * i.val + 1)) ^ 2
    ∑ i : Fin m, v i * Real.log (v i / a) ≤
      ∑ j : Fin (2 * m), (s j) ^ 2 * Real.log ((s j) ^ 2 / a) + a * Real.log 2 := by
  intro v
  have hv_sum : ∑ i : Fin m, v i = a := by
    rw [ha_eq]
    exact (sum_fin_two_mul m (fun n => (s n) ^ 2)).symm
  have hrhs_split :
      ∑ j : Fin (2 * m), (s j) ^ 2 * Real.log ((s j) ^ 2 / a) =
        ∑ i : Fin m,
          ((s (2 * i.val)) ^ 2 * Real.log ((s (2 * i.val)) ^ 2 / a) +
            (s (2 * i.val + 1)) ^ 2 * Real.log ((s (2 * i.val + 1)) ^ 2 / a)) :=
    sum_fin_two_mul m (fun n => (s n) ^ 2 * Real.log ((s n) ^ 2 / a))
  calc
    ∑ i : Fin m, v i * Real.log (v i / a)
      ≤ ∑ i : Fin m,
          ((s (2 * i.val)) ^ 2 * Real.log ((s (2 * i.val)) ^ 2 / a) +
            (s (2 * i.val + 1)) ^ 2 * Real.log ((s (2 * i.val + 1)) ^ 2 / a) +
            v i * Real.log 2) := by
        refine Finset.sum_le_sum fun i _ =>
          pair_group_two_le (sq_nonneg _) (sq_nonneg _) ha
    _ = (∑ i : Fin m,
          ((s (2 * i.val)) ^ 2 * Real.log ((s (2 * i.val)) ^ 2 / a) +
            (s (2 * i.val + 1)) ^ 2 * Real.log ((s (2 * i.val + 1)) ^ 2 / a))) +
          (∑ i : Fin m, v i) * Real.log 2 := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = ∑ j : Fin (2 * m), (s j) ^ 2 * Real.log ((s j) ^ 2 / a) + a * Real.log 2 := by
        rw [← hrhs_split, hv_sum]

/-- Elementary polynomial-vs-exponential bound: for any `A > 0`, `α > 0`, `k : ℕ`,
there exists `L₀ ≥ 1` such that `A * (1 + L) ^ k ≤ exp (α * L)` for all `L ≥ L₀`. -/
private lemma poly_le_exp_of_large (A α : ℝ) (k : ℕ) (hA : 0 < A) (hα : 0 < α) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → A * (1 + L) ^ k ≤ Real.exp (α * L) := by
  let C : ℝ := A * (2 : ℝ) ^ k * ((k + 1).factorial : ℝ) / α ^ (k + 1)
  refine ⟨max 1 (max C 1), le_max_left _ _, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hLC : C ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hLpos : 0 < L := by linarith
  have hαL : 0 ≤ α * L := by positivity
  have hpow := Real.pow_div_factorial_le_exp (α * L) hαL (k + 1)
  have h1L : 1 + L ≤ 2 * L := by linarith
  have h1Lk : (1 + L) ^ k ≤ (2 * L) ^ k :=
    pow_le_pow_left₀ (by linarith) h1L k
  have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := by positivity
  have hαpow_pos : (0 : ℝ) < α ^ (k + 1) := pow_pos hα (k + 1)
  have hstep : A * (2 * L) ^ k ≤ (α * L) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    rw [le_div_iff₀ hfac_pos, mul_pow, mul_pow, pow_succ]
    have hCmul : A * (2 : ℝ) ^ k * ((k + 1).factorial : ℝ) ≤ α ^ (k + 1) * L := by
      have h := mul_le_mul_of_nonneg_left hLC hαpow_pos.le
      have hcancel : α ^ (k + 1) * C = A * (2 : ℝ) ^ k * ((k + 1).factorial : ℝ) := by
        dsimp only [C]
        field_simp [ne_of_gt hαpow_pos]
      linarith
    have hLk_nn : 0 ≤ L ^ k := pow_nonneg hLpos.le k
    have h := mul_le_mul_of_nonneg_right hCmul hLk_nn
    have hpowL : α ^ (k + 1) * L * L ^ k = α ^ k * α * L ^ (k + 1) := by
      rw [pow_succ, pow_succ]
      ring
    linarith
  calc
    A * (1 + L) ^ k ≤ A * (2 * L) ^ k := mul_le_mul_of_nonneg_left h1Lk hA.le
    _ ≤ (α * L) ^ (k + 1) / ((k + 1).factorial : ℝ) := hstep
    _ ≤ Real.exp (α * L) := hpow

/-- Local logarithm test scale optimization (§2 Lemma 2.1):
choosing `h = exp(-c₁ L / 3)`, `x = exp(-L^3)`, and `c₀ > 0` with `2 q c₀ log 2 < c₂ / 2`
makes the penalized entropy bound `(1 + 2 d_B^2) η` decay exponentially in `L`. -/
theorem local_log_scale_optimization (q : ℕ) (C_h C_b C_M C_s c₁ c_a : ℝ) (k : ℕ)
    (hq : 1 ≤ q) (hCh : 0 < C_h) (hCb : 0 < C_b) (hCM : 0 < C_M)
    (hCs : 0 < C_s) (hc₁ : 0 < c₁) (hca : 0 < c_a) :
    ∃ c c₀ L₀ : ℝ, 0 < c ∧ 0 < c₀ ∧ 1 ≤ L₀ ∧
      ∀ (L : ℝ) (b : ℕ), L₀ ≤ L → (b : ℝ) ≤ c₀ * L →
        let h := Real.exp (-c₁ * L / 3)
        let x := Real.exp (-(L ^ 3))
        let η := C_h * (1 + L) ^ k * h + C_b * (b : ℝ) * Real.exp (-c₁ * L) / h +
          C_M * Real.exp (C_M * L ^ 2) * x / h ^ 2 +
          C_s * x⁻¹ * Real.exp (-c_a * L ^ 4) +
          C_s * Real.exp (C_M * L ^ 2 - 2 * Real.pi * (L ^ 3 - 1))
        (1 + 2 * (2 : ℝ) ^ (2 * q * b)) * η ≤ Real.exp (-c * L) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := c₁ / 16
  let c₀ : ℝ := c₁ / (16 * (q : ℝ) * Real.log 2)
  have hc_pos : 0 < c := by positivity
  have hc0_pos : 0 < c₀ := by positivity
  -- Thresholds for each of the 5 terms of η to be ≤ (1/5) exp(-c₁ L / 4).
  obtain ⟨L1, hL1_ge, hL1⟩ :=
    poly_le_exp_of_large (5 * C_h) (c₁ / 12) k (by positivity) (by positivity)
  obtain ⟨L2, hL2_ge, hL2⟩ :=
    poly_le_exp_of_large (5 * C_b * c₀) (5 * c₁ / 12) 1 (by positivity) (by positivity)
  let L3 : ℝ := max 1 (C_M + c₁ + max 0 (Real.log (5 * C_M)) + 1)
  let L4 : ℝ := max 1 ((1 + c₁ + max 0 (Real.log (5 * C_s)) + 1) / c_a)
  let L5 : ℝ := max 1 (C_M + c₁ + 2 * Real.pi + max 0 (Real.log (5 * C_s)) + 1)
  let L6 : ℝ := max 1 (16 * Real.log 3 / c₁)
  let L₀ : ℝ := max L1 (max L2 (max L3 (max L4 (max L5 L6))))
  refine ⟨c, c₀, L₀, hc_pos, hc0_pos, le_trans hL1_ge (le_max_left _ _), ?_⟩
  intro L b hL hb
  have hL1_le : L1 ≤ L := le_trans (le_max_left _ _) hL
  have hL2_le : L2 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL3_le : L3 ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL
  have hL4_le : L4 ≤ L :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL
  have hL5_le : L5 ≤ L :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hL
  have hL6_le : L6 ≤ L :=
    le_trans (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hL
  have hL_ge1 : 1 ≤ L := le_trans hL1_ge hL1_le
  have hL_pos : 0 < L := by linarith
  have hL2_geL : L ≤ L ^ 2 := by nlinarith
  have hL3_geL2 : L ^ 2 ≤ L ^ 3 := by nlinarith
  dsimp only
  -- Bound Term 1
  have ht1 : C_h * (1 + L) ^ k * Real.exp (-c₁ * L / 3) ≤
      (1 / 5 : ℝ) * Real.exp (-c₁ * L / 4) := by
    have h := hL1 L hL1_le
    have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos (-c₁ * L / 3)).le
    have hexp : Real.exp (c₁ / 12 * L) * Real.exp (-c₁ * L / 3) = Real.exp (-c₁ * L / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  -- Bound Term 2
  have ht2 : C_b * (b : ℝ) * Real.exp (-c₁ * L) / Real.exp (-c₁ * L / 3) ≤
      (1 / 5 : ℝ) * Real.exp (-c₁ * L / 4) := by
    have hdiv : Real.exp (-c₁ * L) / Real.exp (-c₁ * L / 3) = Real.exp (-2 * c₁ * L / 3) := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [mul_div_assoc, hdiv]
    have h := hL2 L hL2_le
    have hb1 : (b : ℝ) ≤ c₀ * (1 + L) ^ 1 := by simp; linarith
    have hcb : 5 * C_b * (b : ℝ) ≤ 5 * C_b * c₀ * (1 + L) ^ 1 := by
      have hpos : 0 ≤ 5 * C_b := by positivity
      have := mul_le_mul_of_nonneg_left hb1 hpos
      linarith
    have hstep : 5 * C_b * (b : ℝ) ≤ Real.exp (5 * c₁ / 12 * L) := le_trans hcb h
    have hmul := mul_le_mul_of_nonneg_right hstep (Real.exp_pos (-2 * c₁ * L / 3)).le
    have hexp : Real.exp (5 * c₁ / 12 * L) * Real.exp (-2 * c₁ * L / 3) =
        Real.exp (-c₁ * L / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  -- Bound Term 3
  have ht3 : C_M * Real.exp (C_M * L ^ 2) * Real.exp (-(L ^ 3)) /
      (Real.exp (-c₁ * L / 3)) ^ 2 ≤ (1 / 5 : ℝ) * Real.exp (-c₁ * L / 4) := by
    have hsq : (Real.exp (-c₁ * L / 3)) ^ 2 = Real.exp (-2 * c₁ * L / 3) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hsq, mul_assoc, mul_div_assoc, ← Real.exp_add, ← Real.exp_sub]
    have h3 : C_M + c₁ + max 0 (Real.log (5 * C_M)) + 1 ≤ L :=
      le_trans (le_max_right _ _) hL3_le
    have hlog_le : Real.log (5 * C_M) ≤ max 0 (Real.log (5 * C_M)) := le_max_right _ _
    have hexp_le : Real.log (5 * C_M) + (C_M * L ^ 2 + -(L ^ 3) - -2 * c₁ * L / 3) ≤
        -c₁ * L / 4 := by
      have hL3_bound : (C_M + c₁ + max 0 (Real.log (5 * C_M)) + 1) * L ^ 2 ≤ L ^ 3 := by
        have := mul_le_mul_of_nonneg_right h3 (sq_nonneg L)
        linarith
      have hm1 : 0 ≤ max 0 (Real.log (5 * C_M)) := le_max_left _ _
      nlinarith
    have h5CM : 5 * C_M = Real.exp (Real.log (5 * C_M)) :=
      (Real.exp_log (by positivity)).symm
    have hbound : 5 * C_M * Real.exp (C_M * L ^ 2 + -(L ^ 3) - -2 * c₁ * L / 3) ≤
        Real.exp (-c₁ * L / 4) := by
      rw [h5CM, ← Real.exp_add]
      exact Real.exp_le_exp.mpr hexp_le
    linarith
  -- Bound Term 4
  have ht4 : C_s * (Real.exp (-(L ^ 3)))⁻¹ * Real.exp (-c_a * L ^ 4) ≤
      (1 / 5 : ℝ) * Real.exp (-c₁ * L / 4) := by
    rw [← Real.exp_neg, neg_neg, mul_assoc, ← Real.exp_add]
    have h4 : (1 + c₁ + max 0 (Real.log (5 * C_s)) + 1) / c_a ≤ L :=
      le_trans (le_max_right _ _) hL4_le
    have h4' : 1 + c₁ + max 0 (Real.log (5 * C_s)) + 1 ≤ c_a * L := by
      have := (div_le_iff₀ hca).mp h4
      linarith
    have hlog_le : Real.log (5 * C_s) ≤ max 0 (Real.log (5 * C_s)) := le_max_right _ _
    have hm1 : 0 ≤ max 0 (Real.log (5 * C_s)) := le_max_left _ _
    have hL4_bound : (1 + c₁ + max 0 (Real.log (5 * C_s)) + 1) * L ^ 3 ≤ c_a * L ^ 4 := by
      have hL3_nn : 0 ≤ L ^ 3 := by positivity
      have := mul_le_mul_of_nonneg_right h4' hL3_nn
      linarith
    have hexp_le : Real.log (5 * C_s) + (L ^ 3 + -c_a * L ^ 4) ≤ -c₁ * L / 4 := by
      nlinarith
    have h5Cs : 5 * C_s = Real.exp (Real.log (5 * C_s)) :=
      (Real.exp_log (by positivity)).symm
    have hbound : 5 * C_s * Real.exp (L ^ 3 + -c_a * L ^ 4) ≤ Real.exp (-c₁ * L / 4) := by
      rw [h5Cs, ← Real.exp_add]
      exact Real.exp_le_exp.mpr hexp_le
    linarith
  -- Bound Term 5
  have ht5 : C_s * Real.exp (C_M * L ^ 2 - 2 * Real.pi * (L ^ 3 - 1)) ≤
      (1 / 5 : ℝ) * Real.exp (-c₁ * L / 4) := by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have h5 : C_M + c₁ + 2 * Real.pi + max 0 (Real.log (5 * C_s)) + 1 ≤ L :=
      le_trans (le_max_right _ _) hL5_le
    have hlog_le : Real.log (5 * C_s) ≤ max 0 (Real.log (5 * C_s)) := le_max_right _ _
    have hm1 : 0 ≤ max 0 (Real.log (5 * C_s)) := le_max_left _ _
    have hL3_bound :
        (C_M + c₁ + 2 * Real.pi + max 0 (Real.log (5 * C_s)) + 1) * L ^ 2 ≤ L ^ 3 := by
      have := mul_le_mul_of_nonneg_right h5 (sq_nonneg L)
      linarith
    have hexp_le :
        Real.log (5 * C_s) + (C_M * L ^ 2 - 2 * Real.pi * (L ^ 3 - 1)) ≤ -c₁ * L / 4 := by
      nlinarith
    have h5Cs : 5 * C_s = Real.exp (Real.log (5 * C_s)) :=
      (Real.exp_log (by positivity)).symm
    have hbound :
        5 * C_s * Real.exp (C_M * L ^ 2 - 2 * Real.pi * (L ^ 3 - 1)) ≤
          Real.exp (-c₁ * L / 4) := by
      rw [h5Cs, ← Real.exp_add]
      exact Real.exp_le_exp.mpr hexp_le
    linarith
  -- Combine η ≤ exp(-c₁ L / 4)
  have hη : C_h * (1 + L) ^ k * Real.exp (-c₁ * L / 3) +
      C_b * (b : ℝ) * Real.exp (-c₁ * L) / Real.exp (-c₁ * L / 3) +
      C_M * Real.exp (C_M * L ^ 2) * Real.exp (-(L ^ 3)) / (Real.exp (-c₁ * L / 3)) ^ 2 +
      C_s * (Real.exp (-(L ^ 3)))⁻¹ * Real.exp (-c_a * L ^ 4) +
      C_s * Real.exp (C_M * L ^ 2 - 2 * Real.pi * (L ^ 3 - 1)) ≤
      Real.exp (-c₁ * L / 4) := by
    linarith
  -- Bound the prefactor 1 + 2 * 2^(2 q b) ≤ 3 * exp(c₁ L / 8)
  have h2pow : (2 : ℝ) ^ (2 * q * b) ≤ Real.exp (c₁ * L / 8) := by
    have hpow_exp : (2 : ℝ) ^ (2 * q * b) = Real.exp ((2 * q * b : ℕ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [hpow_exp]
    apply Real.exp_le_exp.mpr
    have hcast : ((2 * q * b : ℕ) : ℝ) = 2 * (q : ℝ) * (b : ℝ) := by push_cast; ring
    rw [hcast]
    have hcancel : 2 * (q : ℝ) * c₀ * Real.log 2 = c₁ / 8 := by
      dsimp only [c₀]
      field_simp [ne_of_gt hqpos, ne_of_gt hlog2]
      ring
    have hmul := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 2 * (q : ℝ))
    have hmul2 := mul_le_mul_of_nonneg_right hmul hlog2.le
    linarith [show 2 * (q : ℝ) * (c₀ * L) * Real.log 2 = c₁ * L / 8 by
      calc 2 * (q : ℝ) * (c₀ * L) * Real.log 2
          = (2 * (q : ℝ) * c₀ * Real.log 2) * L := by ring
        _ = (c₁ / 8) * L := by rw [hcancel]
        _ = c₁ * L / 8 := by ring]
  have hpref_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * q * b) :=
    one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hpref : 1 + 2 * (2 : ℝ) ^ (2 * q * b) ≤ 3 * Real.exp (c₁ * L / 8) := by
    linarith
  have hpref_nn : 0 ≤ 1 + 2 * (2 : ℝ) ^ (2 * q * b) := by positivity
  have h3le : (3 : ℝ) ≤ Real.exp (c₁ * L / 16) := by
    have h6 : 16 * Real.log 3 / c₁ ≤ L := le_trans (le_max_right _ _) hL6_le
    have h6' : Real.log 3 ≤ c₁ * L / 16 := by
      have := (div_le_iff₀ hc₁).mp h6
      linarith
    calc
      (3 : ℝ) = Real.exp (Real.log 3) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (c₁ * L / 16) := Real.exp_le_exp.mpr h6'
  calc
    (1 + 2 * (2 : ℝ) ^ (2 * q * b)) *
        (C_h * (1 + L) ^ k * Real.exp (-c₁ * L / 3) +
          C_b * (b : ℝ) * Real.exp (-c₁ * L) / Real.exp (-c₁ * L / 3) +
          C_M * Real.exp (C_M * L ^ 2) * Real.exp (-(L ^ 3)) / (Real.exp (-c₁ * L / 3)) ^ 2 +
          C_s * (Real.exp (-(L ^ 3)))⁻¹ * Real.exp (-c_a * L ^ 4) +
          C_s * Real.exp (C_M * L ^ 2 - 2 * Real.pi * (L ^ 3 - 1)))
      ≤ (3 * Real.exp (c₁ * L / 8)) * Real.exp (-c₁ * L / 4) := by
          exact mul_le_mul hpref hη (by positivity) (by positivity)
    _ ≤ (Real.exp (c₁ * L / 16) * Real.exp (c₁ * L / 8)) * Real.exp (-c₁ * L / 4) := by
          gcongr
    _ = Real.exp (-c * L) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          dsimp only [c]
          ring

end QuantumThermalization
