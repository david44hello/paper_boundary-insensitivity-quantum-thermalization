-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithm Replacement, Rényi-2 Jensen, and Spectral Powers–Størmer Core

Pure-Mathlib finite-sum and scalar analytic inequalities used in §5 eq. (5.1)
(logarithm replacement via joint eigenpair weights), §5 Powers–Størmer bound,
and §7.1 (Jensen's inequality for the sandwiched Rényi-2 divergence).
-/

@[expose] public section

open Finset
open scoped ComplexOrder Matrix

namespace QuantumThermalization

/-- Core scalar bound on `|s| ≤ L` (`L ≥ 0`):
`|s| ≤ (2 + L) * |1 - exp(-s / 2)|`. -/
theorem abs_le_two_add_mul_abs_one_sub_exp {s L : ℝ} (hL : 0 ≤ L) (hs : |s| ≤ L) :
    |s| ≤ (2 + L) * |1 - Real.exp (-s / 2)| := by
  by_cases h0 : 0 ≤ s
  · have habs : |s| = s := abs_of_nonneg h0
    have hsL : s ≤ L := habs ▸ hs
    have hexp_le : Real.exp (-s / 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith
    have h1sub : 0 ≤ 1 - Real.exp (-s / 2) := sub_nonneg.mpr hexp_le
    rw [habs, abs_of_nonneg h1sub]
    have hadd : s / 2 + 1 ≤ Real.exp (s / 2) := Real.add_one_le_exp (s / 2)
    have hpos : 0 < Real.exp (-s / 2) := Real.exp_pos _
    have hprod : (s / 2 + 1) * Real.exp (-s / 2) ≤ 1 := by
      calc
        (s / 2 + 1) * Real.exp (-s / 2)
          ≤ Real.exp (s / 2) * Real.exp (-s / 2) := by nlinarith
        _ = Real.exp (s / 2 + -s / 2) := (Real.exp_add _ _).symm
        _ = 1 := by
            have : s / 2 + -s / 2 = 0 := by ring
            rw [this, Real.exp_zero]
    have hstep : s ≤ (2 + s) * (1 - Real.exp (-s / 2)) := by
      nlinarith
    nlinarith
  · have h0 : s < 0 := lt_of_not_ge h0
    have habs : |s| = -s := abs_of_neg h0
    have hadd : -s / 2 + 1 ≤ Real.exp (-s / 2) := Real.add_one_le_exp (-s / 2)
    have hneg : 1 - Real.exp (-s / 2) ≤ 0 := by linarith
    rw [habs, abs_of_nonpos hneg]
    nlinarith

/-- Squared scalar bound on `|s| ≤ L` (`L ≥ 0`):
`s^2 ≤ (2 + L)^2 * (1 - exp(-s / 2))^2`. -/
theorem sq_le_two_add_sq_mul_one_sub_exp_sq {s L : ℝ} (hL : 0 ≤ L) (hs : |s| ≤ L) :
    s ^ 2 ≤ (2 + L) ^ 2 * (1 - Real.exp (-s / 2)) ^ 2 := by
  have h := abs_le_two_add_mul_abs_one_sub_exp hL hs
  have h1 : |s| ^ 2 ≤ ((2 + L) * |1 - Real.exp (-s / 2)|) ^ 2 := by
    nlinarith [abs_nonneg s, abs_nonneg (1 - Real.exp (-s / 2))]
  simpa [mul_pow, sq_abs] using h1

/-- Monotonicity helper: `x ↦ x^2 * exp(-x)` is antitone on `[2, ∞)`. -/
theorem antitoneOn_sq_mul_exp_neg :
    AntitoneOn (fun x : ℝ => x ^ 2 * Real.exp (-x)) (Set.Ici (2 : ℝ)) := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ => t ^ 2 * Real.exp (-t))
        ((2 * x - x ^ 2) * Real.exp (-x)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    convert h1.mul h2 using 1
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Ici (2 : ℝ))
  · exact (continuous_pow 2 |>.mul (Real.continuous_exp.comp continuous_neg)).continuousOn
  · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(hderiv x).deriv]
    have hexp : 0 < Real.exp (-x) := Real.exp_pos _
    have hpoly : 2 * x - x ^ 2 ≤ 0 := by nlinarith [Set.mem_Ioi.mp hx]
    exact mul_nonpos_of_nonpos_of_nonneg hpoly hexp.le

/-- Scalar exponential tail bound on `|s| ≥ L` (`L ≥ 2`):
`s^2 ≤ L^2 * exp(-L) * (exp(s) + exp(-s))`. -/
theorem sq_le_tail_exp_add_exp_neg {s L : ℝ} (hL : 2 ≤ L) (hs : L ≤ |s|) :
    s ^ 2 ≤ L ^ 2 * Real.exp (-L) * (Real.exp s + Real.exp (-s)) := by
  have hanti := antitoneOn_sq_mul_exp_neg
    (Set.mem_Ici.mpr hL) (Set.mem_Ici.mpr (le_trans hL hs)) hs
  have hpos : 0 < Real.exp |s| := Real.exp_pos _
  have h1 : |s| ^ 2 ≤ L ^ 2 * Real.exp (-L) * Real.exp |s| := by
    have hmul : |s| ^ 2 * Real.exp (-|s|) * Real.exp |s| ≤
        L ^ 2 * Real.exp (-L) * Real.exp |s| :=
      mul_le_mul_of_nonneg_right hanti hpos.le
    have hcancel : Real.exp (-|s|) * Real.exp |s| = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linarith [show |s| ^ 2 * Real.exp (-|s|) * Real.exp |s| = |s| ^ 2 by
      rw [mul_assoc, hcancel, mul_one]]
  have hexp_abs : Real.exp |s| ≤ Real.exp s + Real.exp (-s) := by
    rcases le_total 0 s with h0 | h0
    · rw [abs_of_nonneg h0]
      linarith [Real.exp_pos (-s)]
    · rw [abs_of_nonpos h0]
      linarith [Real.exp_pos s]
  have hcoef : 0 ≤ L ^ 2 * Real.exp (-L) := by positivity
  calc
    s ^ 2 = |s| ^ 2 := (sq_abs s).symm
    _ ≤ L ^ 2 * Real.exp (-L) * Real.exp |s| := h1
    _ ≤ L ^ 2 * Real.exp (-L) * (Real.exp s + Real.exp (-s)) :=
        mul_le_mul_of_nonneg_left hexp_abs hcoef

/-- Combined pointwise bound valid for every `s : ℝ` and `L ≥ 2`:
`s^2 ≤ (2 + L)^2 * (1 - exp(-s / 2))^2 + L^2 * exp(-L) * (exp(s) + exp(-s))`. -/
theorem sq_le_two_add_sq_add_tail {s L : ℝ} (hL : 2 ≤ L) :
    s ^ 2 ≤ (2 + L) ^ 2 * (1 - Real.exp (-s / 2)) ^ 2 +
      L ^ 2 * Real.exp (-L) * (Real.exp s + Real.exp (-s)) := by
  have hterm1 : 0 ≤ (2 + L) ^ 2 * (1 - Real.exp (-s / 2)) ^ 2 := by positivity
  have hterm2 : 0 ≤ L ^ 2 * Real.exp (-L) * (Real.exp s + Real.exp (-s)) := by
    have h1 : 0 < Real.exp s := Real.exp_pos _
    have h2 : 0 < Real.exp (-s) := Real.exp_pos _
    positivity
  rcases le_total |s| L with hs | hs
  · linarith [sq_le_two_add_sq_mul_one_sub_exp_sq (by linarith : (0 : ℝ) ≤ L) hs]
  · linarith [sq_le_tail_exp_add_exp_neg hL hs]

/-- Finite-sum joint-weight logarithm replacement inequality (§5 eq. (5.1)):
if `∑ i j, w i j * (p i / t j) ≤ M` and `∑ i j, w i j * (t j / p i) ≤ 1` for
nonnegative weights `w` and positive eigenvalues `p, t`, then for all `L ≥ 2`,
`∑ i j, w i j * (log (p i / t j))^2 ≤ (2 + L)^2 * ∑ i j, w i j * (1 - √(t j / p i))^2 + L^2 e^{-L} (M + 1)`. -/
theorem log_replacement_finite_sum {m k : ℕ}
    (w : Fin m → Fin k → ℝ) (p : Fin m → ℝ) (t : Fin k → ℝ) (L M : ℝ)
    (hw : ∀ i j, 0 ≤ w i j)
    (hp : ∀ i, 0 < p i)
    (ht : ∀ j, 0 < t j)
    (hL : 2 ≤ L)
    (hM : ∑ i : Fin m, ∑ j : Fin k, w i j * (p i / t j) ≤ M)
    (h1 : ∑ i : Fin m, ∑ j : Fin k, w i j * (t j / p i) ≤ 1) :
    ∑ i : Fin m, ∑ j : Fin k, w i j * (Real.log (p i / t j)) ^ 2 ≤
      (2 + L) ^ 2 * ∑ i : Fin m, ∑ j : Fin k, w i j * (1 - Real.sqrt (t j / p i)) ^ 2 +
        L ^ 2 * Real.exp (-L) * (M + 1) := by
  have hpt : ∀ (i : Fin m) (j : Fin k),
      w i j * (Real.log (p i / t j)) ^ 2 ≤
        (2 + L) ^ 2 * (w i j * (1 - Real.sqrt (t j / p i)) ^ 2) +
          L ^ 2 * Real.exp (-L) * (w i j * (p i / t j) + w i j * (t j / p i)) := by
    intro i j
    set s : ℝ := Real.log (p i / t j)
    have hdiv_pos : 0 < p i / t j := div_pos (hp i) (ht j)
    have hexp_s : Real.exp s = p i / t j := Real.exp_log hdiv_pos
    have hexp_ns : Real.exp (-s) = t j / p i := by
      rw [Real.exp_neg, hexp_s, inv_div]
    have hexp_half : Real.exp (-s / 2) = Real.sqrt (t j / p i) := by
      have hsq : Real.exp (-s / 2) * Real.exp (-s / 2) = t j / p i := by
        rw [← Real.exp_add]
        have : -s / 2 + -s / 2 = -s := by ring
        rw [this, hexp_ns]
      rw [← hsq, Real.sqrt_mul_self (Real.exp_pos _).le]
    have hcomb := sq_le_two_add_sq_add_tail (s := s) hL
    rw [hexp_s, hexp_ns, hexp_half] at hcomb
    have hmul := mul_le_mul_of_nonneg_left hcomb (hw i j)
    linarith
  have hsum :
      ∑ i : Fin m, ∑ j : Fin k, w i j * (Real.log (p i / t j)) ^ 2 ≤
        ∑ i : Fin m, ∑ j : Fin k,
          ((2 + L) ^ 2 * (w i j * (1 - Real.sqrt (t j / p i)) ^ 2) +
            L ^ 2 * Real.exp (-L) * (w i j * (p i / t j) + w i j * (t j / p i))) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
  have hrewrite :
      ∑ i : Fin m, ∑ j : Fin k,
          ((2 + L) ^ 2 * (w i j * (1 - Real.sqrt (t j / p i)) ^ 2) +
            L ^ 2 * Real.exp (-L) * (w i j * (p i / t j) + w i j * (t j / p i))) =
        (2 + L) ^ 2 * (∑ i : Fin m, ∑ j : Fin k, w i j * (1 - Real.sqrt (t j / p i)) ^ 2) +
          L ^ 2 * Real.exp (-L) *
            ((∑ i : Fin m, ∑ j : Fin k, w i j * (p i / t j)) +
              (∑ i : Fin m, ∑ j : Fin k, w i j * (t j / p i))) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hrewrite] at hsum
  have hcoef : 0 ≤ L ^ 2 * Real.exp (-L) := by positivity
  have htail :
      L ^ 2 * Real.exp (-L) *
          ((∑ i : Fin m, ∑ j : Fin k, w i j * (p i / t j)) +
            (∑ i : Fin m, ∑ j : Fin k, w i j * (t j / p i))) ≤
        L ^ 2 * Real.exp (-L) * (M + 1) :=
    mul_le_mul_of_nonneg_left (add_le_add hM h1) hcoef
  linarith

/-- Positive-support version of `log_replacement_finite_sum` (§5 eq. (5.1)):
allows `p i = 0` (kernel eigenvalues of `p`) provided `w i j = 0` whenever `p i = 0`. -/
theorem log_replacement_finite_sum_support {m k : ℕ}
    (w : Fin m → Fin k → ℝ) (p : Fin m → ℝ) (t : Fin k → ℝ) (L M : ℝ)
    (hw : ∀ i j, 0 ≤ w i j)
    (hp : ∀ i, 0 ≤ p i)
    (hsupp : ∀ i j, p i = 0 → w i j = 0)
    (ht : ∀ j, 0 < t j)
    (hL : 2 ≤ L)
    (hM : ∑ i : Fin m, ∑ j : Fin k, w i j * (p i / t j) ≤ M)
    (h1 : ∑ i : Fin m, ∑ j : Fin k, w i j * (t j / p i) ≤ 1) :
    ∑ i : Fin m, ∑ j : Fin k, w i j * (Real.log (p i / t j)) ^ 2 ≤
      (2 + L) ^ 2 * ∑ i : Fin m, ∑ j : Fin k, w i j * (1 - Real.sqrt (t j / p i)) ^ 2 +
        L ^ 2 * Real.exp (-L) * (M + 1) := by
  have hpt : ∀ (i : Fin m) (j : Fin k),
      w i j * (Real.log (p i / t j)) ^ 2 ≤
        (2 + L) ^ 2 * (w i j * (1 - Real.sqrt (t j / p i)) ^ 2) +
          L ^ 2 * Real.exp (-L) * (w i j * (p i / t j) + w i j * (t j / p i)) := by
    intro i j
    rcases eq_or_lt_of_le (hp i) with hpi0 | hpipos
    · rw [hsupp i j hpi0.symm]
      simp
    · set s : ℝ := Real.log (p i / t j)
      have hdiv_pos : 0 < p i / t j := div_pos hpipos (ht j)
      have hexp_s : Real.exp s = p i / t j := Real.exp_log hdiv_pos
      have hexp_ns : Real.exp (-s) = t j / p i := by
        rw [Real.exp_neg, hexp_s, inv_div]
      have hexp_half : Real.exp (-s / 2) = Real.sqrt (t j / p i) := by
        have hsq : Real.exp (-s / 2) * Real.exp (-s / 2) = t j / p i := by
          rw [← Real.exp_add]
          have : -s / 2 + -s / 2 = -s := by ring
          rw [this, hexp_ns]
        rw [← hsq, Real.sqrt_mul_self (Real.exp_pos _).le]
      have hcomb := sq_le_two_add_sq_add_tail (s := s) hL
      rw [hexp_s, hexp_ns, hexp_half] at hcomb
      have hmul := mul_le_mul_of_nonneg_left hcomb (hw i j)
      linarith
  have hsum :
      ∑ i : Fin m, ∑ j : Fin k, w i j * (Real.log (p i / t j)) ^ 2 ≤
        ∑ i : Fin m, ∑ j : Fin k,
          ((2 + L) ^ 2 * (w i j * (1 - Real.sqrt (t j / p i)) ^ 2) +
            L ^ 2 * Real.exp (-L) * (w i j * (p i / t j) + w i j * (t j / p i))) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
  have hrewrite :
      ∑ i : Fin m, ∑ j : Fin k,
          ((2 + L) ^ 2 * (w i j * (1 - Real.sqrt (t j / p i)) ^ 2) +
            L ^ 2 * Real.exp (-L) * (w i j * (p i / t j) + w i j * (t j / p i))) =
        (2 + L) ^ 2 * (∑ i : Fin m, ∑ j : Fin k, w i j * (1 - Real.sqrt (t j / p i)) ^ 2) +
          L ^ 2 * Real.exp (-L) *
            ((∑ i : Fin m, ∑ j : Fin k, w i j * (p i / t j)) +
              (∑ i : Fin m, ∑ j : Fin k, w i j * (t j / p i))) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hrewrite] at hsum
  have hcoef : 0 ≤ L ^ 2 * Real.exp (-L) := by positivity
  have htail :
      L ^ 2 * Real.exp (-L) *
          ((∑ i : Fin m, ∑ j : Fin k, w i j * (p i / t j)) +
            (∑ i : Fin m, ∑ j : Fin k, w i j * (t j / p i))) ≤
        L ^ 2 * Real.exp (-L) * (M + 1) :=
    mul_le_mul_of_nonneg_left (add_le_add hM h1) hcoef
  linarith

/-- Finite-sum Jensen inequality for the sandwiched Rényi-2 divergence (§7.1):
`-2 * log (∑ i j, w i j * (√(s j) / y i)) ≤ ∑ i j, w i j * log (y i ^ 2 / s j)`. -/
theorem renyi2_jensen_finite_sum {m k : ℕ}
    (w : Fin m → Fin k → ℝ) (y : Fin m → ℝ) (s : Fin k → ℝ)
    (hw : ∀ i j, 0 ≤ w i j)
    (hw1 : ∑ i : Fin m, ∑ j : Fin k, w i j = 1)
    (hy : ∀ i, 0 < y i)
    (hs : ∀ j, 0 < s j) :
    -2 * Real.log (∑ i : Fin m, ∑ j : Fin k, w i j * (Real.sqrt (s j) / y i)) ≤
      ∑ i : Fin m, ∑ j : Fin k, w i j * Real.log (y i ^ 2 / s j) := by
  let S : Finset (Fin m × Fin k) := Finset.univ
  have hconc : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) Real.log :=
    strictConcaveOn_log_Ioi.concaveOn
  have hw_prod : ∀ x ∈ S, 0 ≤ w x.1 x.2 := fun x _ => hw x.1 x.2
  have hw1_prod : ∑ x ∈ S, w x.1 x.2 = 1 := by
    simpa [S, Fintype.sum_prod_type] using hw1
  have hmem : ∀ x ∈ S, Real.sqrt (s x.2) / y x.1 ∈ Set.Ioi (0 : ℝ) := fun x _ =>
    div_pos (Real.sqrt_pos.mpr (hs x.2)) (hy x.1)
  have hjensen := hconc.le_map_sum hw_prod hw1_prod hmem
  simp only [smul_eq_mul] at hjensen
  have hjensen' :
      ∑ i : Fin m, ∑ j : Fin k, w i j * Real.log (Real.sqrt (s j) / y i) ≤
        Real.log (∑ i : Fin m, ∑ j : Fin k, w i j * (Real.sqrt (s j) / y i)) := by
    simpa [S, Fintype.sum_prod_type] using hjensen
  have hlog_eq : ∀ (i : Fin m) (j : Fin k),
      -2 * Real.log (Real.sqrt (s j) / y i) = Real.log (y i ^ 2 / s j) := by
    intro i j
    have hyi : y i ≠ 0 := ne_of_gt (hy i)
    have hsj : s j ≠ 0 := ne_of_gt (hs j)
    have hsqrt_ne : Real.sqrt (s j) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hs j))
    rw [Real.log_div hsqrt_ne hyi, Real.log_sqrt (hs j).le,
      Real.log_div (pow_ne_zero 2 hyi) hsj, Real.log_pow]
    push_cast
    ring
  have hsum_eq :
      -2 * (∑ i : Fin m, ∑ j : Fin k, w i j * Real.log (Real.sqrt (s j) / y i)) =
        ∑ i : Fin m, ∑ j : Fin k, w i j * Real.log (y i ^ 2 / s j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hlog_eq i j]
    ring
  linarith

/-- Positive-support version of `renyi2_jensen_finite_sum` (§7.1):
allows `y i = 0` (kernel eigenvalues of `Y_t`) provided `w i j = 0` whenever `y i = 0`. -/
theorem renyi2_jensen_finite_sum_support {m k : ℕ}
    (w : Fin m → Fin k → ℝ) (y : Fin m → ℝ) (s : Fin k → ℝ)
    (hw : ∀ i j, 0 ≤ w i j)
    (hw1 : ∑ i : Fin m, ∑ j : Fin k, w i j = 1)
    (hy : ∀ i, 0 ≤ y i)
    (hsupp : ∀ i j, y i = 0 → w i j = 0)
    (hs : ∀ j, 0 < s j) :
    -2 * Real.log (∑ i : Fin m, ∑ j : Fin k, w i j * (Real.sqrt (s j) / y i)) ≤
      ∑ i : Fin m, ∑ j : Fin k, w i j * Real.log (y i ^ 2 / s j) := by
  let S : Finset (Fin m × Fin k) :=
    Finset.univ.filter (fun x : Fin m × Fin k => 0 < y x.1)
  have hconc : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) Real.log :=
    strictConcaveOn_log_Ioi.concaveOn
  have hw_prod : ∀ x ∈ S, 0 ≤ w x.1 x.2 := fun x _ => hw x.1 x.2
  have hzero_off : ∀ x : Fin m × Fin k, x ∉ S → w x.1 x.2 = 0 := by
    intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
    exact hsupp x.1 x.2 (le_antisymm hx (hy x.1))
  have hsum_filter : ∀ (g : Fin m × Fin k → ℝ),
      ∑ x ∈ S, w x.1 x.2 * g x = ∑ i : Fin m, ∑ j : Fin k, w i j * g (i, j) := by
    intro g
    have hprod : ∑ x : Fin m × Fin k, w x.1 x.2 * g x =
        ∑ i : Fin m, ∑ j : Fin k, w i j * g (i, j) :=
      Fintype.sum_prod_type (fun x : Fin m × Fin k => w x.1 x.2 * g x)
    rw [← hprod]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => ?_
    rw [hzero_off x hx, zero_mul]
  have hw1_prod : ∑ x ∈ S, w x.1 x.2 = 1 := by
    have h := hsum_filter (fun _ => (1 : ℝ))
    simp only [mul_one] at h
    rw [h, hw1]
  have hmem : ∀ x ∈ S, Real.sqrt (s x.2) / y x.1 ∈ Set.Ioi (0 : ℝ) := by
    intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact div_pos (Real.sqrt_pos.mpr (hs x.2)) hx
  have hjensen := hconc.le_map_sum hw_prod hw1_prod hmem
  simp only [smul_eq_mul] at hjensen
  rw [hsum_filter (fun x => Real.log (Real.sqrt (s x.2) / y x.1)),
    hsum_filter (fun x => Real.sqrt (s x.2) / y x.1)] at hjensen
  have hlog_eq : ∀ (i : Fin m) (j : Fin k),
      -2 * (w i j * Real.log (Real.sqrt (s j) / y i)) = w i j * Real.log (y i ^ 2 / s j) := by
    intro i j
    rcases eq_or_lt_of_le (hy i) with hy0 | hypos
    · rw [hsupp i j hy0.symm]
      simp
    · have hyi : y i ≠ 0 := ne_of_gt hypos
      have hsj : s j ≠ 0 := ne_of_gt (hs j)
      have hsqrt_ne : Real.sqrt (s j) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hs j))
      rw [Real.log_div hsqrt_ne hyi, Real.log_sqrt (hs j).le,
        Real.log_div (pow_ne_zero 2 hyi) hsj, Real.log_pow]
      push_cast
      ring
  have hsum_eq :
      -2 * (∑ i : Fin m, ∑ j : Fin k, w i j * Real.log (Real.sqrt (s j) / y i)) =
        ∑ i : Fin m, ∑ j : Fin k, w i j * Real.log (y i ^ 2 / s j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => hlog_eq i j
  linarith

/-- Spectral / diagonal Powers–Størmer inequality:
for nonnegative `a, b : Fin m → ℝ`, `∑ i, (a i - b i)^2 ≤ ∑ i, |a i ^ 2 - b i ^ 2|`. -/
theorem powers_stormer_diag {m : ℕ} (a b : Fin m → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∑ i : Fin m, (a i - b i) ^ 2 ≤ ∑ i : Fin m, |a i ^ 2 - b i ^ 2| := by
  refine Finset.sum_le_sum fun i _ => ?_
  have hab : |a i - b i| ≤ a i + b i := by
    rw [abs_le]
    constructor <;> linarith [ha i, hb i]
  have hfac : |a i ^ 2 - b i ^ 2| = |a i - b i| * (a i + b i) := by
    have hdiff : a i ^ 2 - b i ^ 2 = (a i - b i) * (a i + b i) := by ring
    have hnn : 0 ≤ a i + b i := add_nonneg (ha i) (hb i)
    rw [hdiff, abs_mul, abs_of_nonneg hnn]
  rw [hfac, ← sq_abs (a i - b i), sq]
  exact mul_le_mul_of_nonneg_left hab (abs_nonneg _)

/-- General eigenbasis Powers–Størmer core (§5):
if `r i = α i - β i` with `α i ≥ 0`, `β i ≥ 0` (representing `⟨u_i, √p u_i⟩` and
`⟨u_i, √t u_i⟩` in the eigenbasis of `R = √p - √t`), then
`∑ i, (r i)^2 ≤ ∑ i, |r i| * (α i + β i)`. -/
theorem powers_stormer_eigenbasis {m : ℕ} (α β : Fin m → ℝ)
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 ≤ β i) :
    ∑ i : Fin m, (α i - β i) ^ 2 ≤ ∑ i : Fin m, |α i - β i| * (α i + β i) := by
  refine Finset.sum_le_sum fun i _ => ?_
  have hab : |α i - β i| ≤ α i + β i := by
    rw [abs_le]
    constructor <;> linarith [hα i, hβ i]
  rw [← sq_abs (α i - β i), sq]
  exact mul_le_mul_of_nonneg_left hab (abs_nonneg _)

/-- Full noncommuting matrix Powers–Størmer inequality (§5):
for any positive semidefinite complex matrices `A, B` (representing `√p` and `√t`),
there exists a Hermitian unitary sign reflection `S` (`S.IsHermitian`, `S * S = 1`)
such that `Re Tr((A - B)^2) ≤ Re Tr(S * (A^2 - B^2))`.
(Since `‖S‖_op ≤ 1`, this immediately yields `‖√p - √t‖_2^2 ≤ ‖p - t‖_1`.) -/
theorem powers_stormer_matrix {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ∃ S : Matrix (Fin m) (Fin m) ℂ,
      S.IsHermitian ∧ S * S = 1 ∧
        ((A - B) ^ 2).trace.re ≤ (S * (A ^ 2 - B ^ 2)).trace.re := by
  let R : Matrix (Fin m) (Fin m) ℂ := A - B
  have hR : R.IsHermitian := hA.isHermitian.sub hB.isHermitian
  let U : Matrix (Fin m) (Fin m) ℂ := (hR.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin m) ℂ := hR.eigenvectorUnitary.property
  have hUUh : U * Uᴴ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hU_mem
  have hUhU : Uᴴ * U = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using hU_mem
  let ev : Fin m → ℝ := hR.eigenvalues
  let sgn : Fin m → ℂ := fun i => if 0 ≤ ev i then (1 : ℂ) else -1
  let S : Matrix (Fin m) (Fin m) ℂ := U * Matrix.diagonal sgn * Uᴴ
  have hR_spec : R = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hR.spectral_theorem
  have hS_herm : S.IsHermitian := by
    change Sᴴ = S
    have hsgn_star : (Matrix.diagonal sgn)ᴴ = Matrix.diagonal sgn := by
      rw [Matrix.diagonal_conjTranspose]
      congr 1
      ext i
      by_cases hi : 0 ≤ ev i <;> simp [sgn, hi]
    simp [S, Matrix.conjTranspose_mul, hsgn_star, Matrix.mul_assoc]
  have hS_sq : S * S = 1 := by
    have hsgn_sq : Matrix.diagonal sgn * Matrix.diagonal sgn = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      have h1 : (fun i => sgn i * sgn i) = fun _ => (1 : ℂ) := by
        ext i
        by_cases hi : 0 ≤ ev i <;> simp [sgn, hi]
      rw [h1, Matrix.diagonal_one]
    calc
      S * S = U * Matrix.diagonal sgn * (Uᴴ * U) * Matrix.diagonal sgn * Uᴴ := by
        simp [S, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal sgn * Matrix.diagonal sgn) * Uᴴ := by
        rw [hUhU]
        simp [Matrix.mul_assoc]
      _ = U * Uᴴ := by rw [hsgn_sq, Matrix.mul_one]
      _ = 1 := hUUh
  let absD : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal (fun i => ((|ev i| : ℝ) : ℂ))
  have hsgn_ev : ∀ i : Fin m, sgn i * (ev i : ℂ) = ((|ev i| : ℝ) : ℂ) := by
    intro i
    by_cases hi : 0 ≤ ev i
    · simp [sgn, hi, abs_of_nonneg hi]
    · have hlt : ev i < 0 := lt_of_not_ge hi
      simp [sgn, hi, abs_of_neg hlt]
  have hSR : S * R = U * absD * Uᴴ := by
    calc
      S * R = U * Matrix.diagonal sgn * (Uᴴ * U) * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
        rw [hR_spec]; simp [S, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal sgn * Matrix.diagonal (fun i => (ev i : ℂ))) * Uᴴ := by
        rw [hUhU]; simp [Matrix.mul_assoc]
      _ = U * absD * Uᴴ := by
        rw [Matrix.diagonal_mul_diagonal]
        simp [absD, hsgn_ev]
  have hRS : R * S = U * absD * Uᴴ := by
    calc
      R * S = U * Matrix.diagonal (fun i => (ev i : ℂ)) * (Uᴴ * U) * Matrix.diagonal sgn * Uᴴ := by
        rw [hR_spec]; simp [S, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (ev i : ℂ)) * Matrix.diagonal sgn) * Uᴴ := by
        rw [hUhU]; simp [Matrix.mul_assoc]
      _ = U * absD * Uᴴ := by
        rw [Matrix.diagonal_mul_diagonal]
        have hcomm : ∀ i, (ev i : ℂ) * sgn i = ((|ev i| : ℝ) : ℂ) := fun i => by
          rw [mul_comm, hsgn_ev i]
        simp [absD, hcomm]
  let A' : Matrix (Fin m) (Fin m) ℂ := Uᴴ * A * U
  let B' : Matrix (Fin m) (Fin m) ℂ := Uᴴ * B * U
  have hA' : A'.PosSemidef := by
    simpa [A', Matrix.mul_assoc] using hA.conjTranspose_mul_mul_same U
  have hB' : B'.PosSemidef := by
    simpa [B', Matrix.mul_assoc] using hB.conjTranspose_mul_mul_same U
  have hA'diag_re : ∀ i, 0 ≤ (A' i i).re := fun i =>
    (Complex.nonneg_iff.mp hA'.diag_nonneg).1
  have hB'diag_re : ∀ i, 0 ≤ (B' i i).re := fun i =>
    (Complex.nonneg_iff.mp hB'.diag_nonneg).1
  have hA'subB' : A' - B' = Matrix.diagonal (fun i => (ev i : ℂ)) := by
    calc
      A' - B' = Uᴴ * R * U := by
        simp [A', B', R, Matrix.mul_sub, Matrix.sub_mul]
      _ = (Uᴴ * U) * Matrix.diagonal (fun i => (ev i : ℂ)) * (Uᴴ * U) := by
        rw [hR_spec]; simp [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (ev i : ℂ)) := by
        rw [hUhU, Matrix.one_mul, Matrix.mul_one]
  have hev_eq : ∀ i, ev i = (A' i i).re - (B' i i).re := by
    intro i
    have hdiag := congr_arg (fun M : Matrix (Fin m) (Fin m) ℂ => (M i i).re) hA'subB'
    simpa [Matrix.sub_apply, Matrix.diagonal_apply_eq] using hdiag.symm
  have hlhs : ((A - B) ^ 2).trace.re = ∑ i : Fin m, (ev i) ^ 2 := by
    have hR2 : R ^ 2 = U * Matrix.diagonal (fun i => ((ev i : ℂ) ^ 2)) * Uᴴ := by
      calc
        R ^ 2 = R * R := sq R
        _ = U * Matrix.diagonal (fun i => (ev i : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
            rw [hR_spec]; simp [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => (ev i : ℂ)) * Matrix.diagonal (fun i => (ev i : ℂ))) * Uᴴ := by
            rw [hUhU]; simp [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => ((ev i : ℂ) ^ 2)) * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            simp [sq]
    have htr : (R ^ 2).trace = (Matrix.diagonal (fun i => ((ev i : ℂ) ^ 2))).trace := by
      rw [hR2, Matrix.trace_mul_cycle, hUhU, Matrix.one_mul]
    change (R ^ 2).trace.re = _
    rw [htr, Matrix.trace_diagonal]
    simp [Complex.re_sum, ← Complex.ofReal_pow]
  have hrhs : (S * (A ^ 2 - B ^ 2)).trace.re =
      ∑ i : Fin m, |ev i| * ((A' i i).re + (B' i i).re) := by
    have hfact : A ^ 2 - B ^ 2 = R * A + B * R := by
      simp [R, sq, Matrix.sub_mul, Matrix.mul_sub]
    have htr1 : (S * (R * A)).trace = (absD * A').trace := by
      calc
        (S * (R * A)).trace = ((S * R) * A).trace := by rw [← Matrix.mul_assoc]
        _ = (U * absD * Uᴴ * A).trace := by rw [hSR]
        _ = (absD * (Uᴴ * A * U)).trace := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm U]
          simp [Matrix.mul_assoc]
        _ = (absD * A').trace := rfl
    have htr2 : (S * (B * R)).trace = (absD * B').trace := by
      calc
        (S * (B * R)).trace = ((R * S) * B).trace := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_assoc]
        _ = (U * absD * Uᴴ * B).trace := by rw [hRS]
        _ = (absD * (Uᴴ * B * U)).trace := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm U]
          simp [Matrix.mul_assoc]
        _ = (absD * B').trace := rfl
    have htr : (S * (A ^ 2 - B ^ 2)).trace = (absD * (A' + B')).trace := by
      rw [hfact, Matrix.mul_add, Matrix.trace_add, htr1, htr2, Matrix.mul_add, Matrix.trace_add]
    rw [htr]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, absD, Matrix.diagonal_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Matrix.add_apply, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.add_re]
  refine ⟨S, hS_herm, hS_sq, ?_⟩
  rw [hlhs, hrhs]
  have h := powers_stormer_eigenbasis (fun i => (A' i i).re) (fun i => (B' i i).re)
    hA'diag_re hB'diag_re
  simpa only [← hev_eq] using h

/-- Trace-norm duality for Hermitian matrices against any unitary matrix `S`:
if `Sᴴ * S = 1` and `M` is Hermitian, then `Re Tr(S * M) ≤ ∑ i, |λ_i(M)|`. -/
theorem trace_unitary_mul_hermitian_le_abs_eigenvalues {m : ℕ}
    (S M : Matrix (Fin m) (Fin m) ℂ)
    (hS : Sᴴ * S = 1) (hM : M.IsHermitian) :
    (S * M).trace.re ≤ ∑ i : Fin m, |hM.eigenvalues i| := by
  let U : Matrix (Fin m) (Fin m) ℂ := (hM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin m) ℂ := hM.eigenvectorUnitary.property
  have hUUh : U * Uᴴ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hU_mem
  have hUhU : Uᴴ * U = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using hU_mem
  have hM_spec : M = U * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hM.spectral_theorem
  let V : Matrix (Fin m) (Fin m) ℂ := Uᴴ * S * U
  have hV_unit : Vᴴ * V = 1 := by
    calc
      Vᴴ * V = Uᴴ * Sᴴ * (U * Uᴴ) * S * U := by
        simp [V, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Uᴴ * (Sᴴ * S) * U := by rw [hUUh]; simp [Matrix.mul_assoc]
      _ = Uᴴ * U := by rw [hS, Matrix.mul_one]
      _ = 1 := hUhU
  have hV_diag_le : ∀ i : Fin m, |(V i i).re| ≤ 1 := by
    intro i
    have hcol : (Vᴴ * V) i i = 1 := by rw [hV_unit]; simp
    have hsum : ∑ j : Fin m, ((V j i).re ^ 2 + (V j i).im ^ 2) = 1 := by
      have hre := congr_arg Complex.re hcol
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
        Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.one_re] at hre
      have hrew :
          ∑ j : Fin m, ((V j i).re * (V j i).re - -(V j i).im * (V j i).im) =
            ∑ j : Fin m, ((V j i).re ^ 2 + (V j i).im ^ 2) := by
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    have hterm_le : (V i i).re ^ 2 + (V i i).im ^ 2 ≤
        ∑ j : Fin m, ((V j i).re ^ 2 + (V j i).im ^ 2) :=
      Finset.single_le_sum (f := fun j => (V j i).re ^ 2 + (V j i).im ^ 2)
        (fun j _ => by positivity) (Finset.mem_univ i)
    have hsq : (V i i).re ^ 2 ≤ 1 := by nlinarith [sq_nonneg (V i i).im]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have htr : (S * M).trace =
      (V * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ))).trace := by
    calc
      (S * M).trace = (S * (U * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * Uᴴ)).trace :=
        congr_arg (fun X => (S * X).trace) hM_spec
      _ = ((Uᴴ * S * U) * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ))).trace := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
        simp [Matrix.mul_assoc]
      _ = (V * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ))).trace := rfl
  rw [htr]
  have htr_re :
      (V * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ))).trace.re =
        ∑ i : Fin m, (V i i).re * hM.eigenvalues i := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [htr_re]
  refine Finset.sum_le_sum fun i _ => ?_
  calc
    (V i i).re * hM.eigenvalues i ≤ |(V i i).re * hM.eigenvalues i| := le_abs_self _
    _ = |(V i i).re| * |hM.eigenvalues i| := abs_mul _ _
    _ ≤ 1 * |hM.eigenvalues i| := mul_le_mul_of_nonneg_right (hV_diag_le i) (abs_nonneg _)
    _ = |hM.eigenvalues i| := one_mul _

/-- Complete noncommuting matrix Powers–Størmer inequality in trace norm (§5):
for any positive semidefinite complex matrices `p, t` with square roots
`√p = hp.isHermitian.cfc Real.sqrt` and `√t = ht.isHermitian.cfc Real.sqrt`,
`‖√p - √t‖₂² = Re Tr((√p - √t)²) ≤ ∑ i, |λ_i(p - t)| = ‖p - t‖₁`. -/
theorem powers_stormer_trace_norm {m : ℕ} (p t : Matrix (Fin m) (Fin m) ℂ)
    (hp : p.PosSemidef) (ht : t.PosSemidef) :
    let sqrtP := hp.isHermitian.cfc Real.sqrt
    let sqrtT := ht.isHermitian.cfc Real.sqrt
    ((sqrtP - sqrtT) ^ 2).trace.re ≤
      ∑ i : Fin m, |(hp.isHermitian.sub ht.isHermitian).eigenvalues i| := by
  intro sqrtP sqrtT
  have hsqrt_psd : ∀ {X : Matrix (Fin m) (Fin m) ℂ} (hX : X.PosSemidef),
      (hX.isHermitian.cfc Real.sqrt).PosSemidef ∧
      (hX.isHermitian.cfc Real.sqrt) ^ 2 = X := by
    intro X hX
    let U : Matrix (Fin m) (Fin m) ℂ := (hX.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)
    have hU_mem : U ∈ Matrix.unitaryGroup (Fin m) ℂ := hX.isHermitian.eigenvectorUnitary.property
    have hUhU : Uᴴ * U = 1 := by
      simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using hU_mem
    have hcfc : hX.isHermitian.cfc Real.sqrt =
        U * Matrix.diagonal (fun i => (Real.sqrt (hX.isHermitian.eigenvalues i) : ℂ)) * Uᴴ := by
      simp [Matrix.IsHermitian.cfc, U, Unitary.conjStarAlgAut_apply,
        Matrix.star_eq_conjTranspose, Function.comp_def]
    have hX_spec : X = U * Matrix.diagonal (fun i => (hX.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
        using hX.isHermitian.spectral_theorem
    have hdiag_psd :
        (Matrix.diagonal (fun i => (Real.sqrt (hX.isHermitian.eigenvalues i) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      exact Complex.nonneg_iff.mpr ⟨Real.sqrt_nonneg _, rfl⟩
    constructor
    · rw [hcfc]
      simpa [Matrix.mul_assoc] using hdiag_psd.mul_mul_conjTranspose_same U
    · calc
        (hX.isHermitian.cfc Real.sqrt) ^ 2
          = (hX.isHermitian.cfc Real.sqrt) * (hX.isHermitian.cfc Real.sqrt) := sq _
        _ = U * Matrix.diagonal (fun i => (Real.sqrt (hX.isHermitian.eigenvalues i) : ℂ)) *
              (Uᴴ * U) *
              Matrix.diagonal (fun i => (Real.sqrt (hX.isHermitian.eigenvalues i) : ℂ)) * Uᴴ := by
            rw [hcfc]; simp [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => (Real.sqrt (hX.isHermitian.eigenvalues i) : ℂ)) *
              Matrix.diagonal (fun i => (Real.sqrt (hX.isHermitian.eigenvalues i) : ℂ))) * Uᴴ := by
            rw [hUhU]; simp [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => (hX.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            have hdiag_eq :
                (fun i : Fin m =>
                  (Real.sqrt (hX.isHermitian.eigenvalues i) : ℂ) *
                    (Real.sqrt (hX.isHermitian.eigenvalues i) : ℂ)) =
                  fun i : Fin m => (hX.isHermitian.eigenvalues i : ℂ) := by
              ext i
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hX.eigenvalues_nonneg i)]
            rw [hdiag_eq]
        _ = X := hX_spec.symm
  obtain ⟨hP_psd, hP_sq⟩ := hsqrt_psd hp
  obtain ⟨hT_psd, hT_sq⟩ := hsqrt_psd ht
  obtain ⟨S, hS_herm, hS_sq, hPS⟩ := powers_stormer_matrix sqrtP sqrtT hP_psd hT_psd
  have hS_unit : Sᴴ * S = 1 := by
    rw [hS_herm.eq, hS_sq]
  have hdual := trace_unitary_mul_hermitian_le_abs_eigenvalues S (p - t)
    hS_unit (hp.isHermitian.sub ht.isHermitian)
  rw [hP_sq, hT_sq] at hPS
  exact le_trans hPS hdual

end QuantumThermalization
