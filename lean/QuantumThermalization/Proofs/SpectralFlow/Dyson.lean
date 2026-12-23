-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The Dyson series of a bounded continuous generator

For a continuous path `A : ℝ → 𝔸` in a complete normed `ℝ`-algebra with `‖A t‖ ≤ K`, the series
of iterated integrals `dyson A` solves `X'(t) = A(t) X(t)`, `X(0) = 1`, on all of `ℝ`, with
`‖dyson A t‖ ≤ exp (K |t|)`.
-/

@[expose] public section

namespace QuantumThermalization

/-- Iterated integrals `D₀ = 1`, `D_{k+1}(t) = ∫₀ᵗ A(τ) D_k(τ) dτ`. -/
noncomputable def dysonTerm {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (A : ℝ → 𝔸) :
    ℕ → ℝ → 𝔸
  | 0 => fun _ => 1
  | k + 1 => fun t => ∫ τ in (0 : ℝ)..t, A τ * dysonTerm A k τ

/-- Dyson series `∑ₖ D_k(t)`. -/
noncomputable def dyson {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (A : ℝ → 𝔸) (t : ℝ) : 𝔸 :=
  ∑' k, dysonTerm A k t

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

lemma dysonTerm_zero (A : ℝ → 𝔸) (t : ℝ) : dysonTerm A 0 t = 1 := rfl

lemma dysonTerm_succ (A : ℝ → 𝔸) (k : ℕ) (t : ℝ) :
    dysonTerm A (k + 1) t = ∫ τ in (0 : ℝ)..t, A τ * dysonTerm A k τ := rfl

lemma dysonTerm_succ_at_zero (A : ℝ → 𝔸) (k : ℕ) : dysonTerm A (k + 1) 0 = 0 := by
  rw [dysonTerm_succ, intervalIntegral.integral_same]

lemma dyson_at_zero (A : ℝ → 𝔸) : dyson A 0 = 1 := by
  have hvanish : ∀ k ≠ 0, dysonTerm A k 0 = 0 := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    exact dysonTerm_succ_at_zero A j
  rw [dyson, tsum_eq_single 0 hvanish, dysonTerm_zero]

variable [CompleteSpace 𝔸]

/-- The derivative of the `k`-th Dyson term. -/
noncomputable def dysonTermDeriv (A : ℝ → 𝔸) : ℕ → ℝ → 𝔸
  | 0 => fun _ => 0
  | k + 1 => fun t => A t * dysonTerm A k t

lemma continuous_dysonTerm {A : ℝ → 𝔸} (hA : Continuous A) (k : ℕ) :
    Continuous (dysonTerm A k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact ((hA.mul ih).integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt

lemma hasDerivAt_dysonTerm {A : ℝ → 𝔸} (hA : Continuous A) (k : ℕ) (t : ℝ) :
    HasDerivAt (dysonTerm A k) (dysonTermDeriv A k t) t := by
  cases k with
  | zero => exact hasDerivAt_const t (1 : 𝔸)
  | succ k =>
    exact ((hA.mul (continuous_dysonTerm hA k)).integral_hasStrictDerivAt 0 t).hasDerivAt

lemma norm_dysonTerm_le (h1 : ‖(1 : 𝔸)‖ ≤ 1) {A : ℝ → 𝔸} (hA : Continuous A) {K : ℝ}
    (hK : 0 ≤ K) (hb : ∀ t, ‖A t‖ ≤ K) (k : ℕ) (t : ℝ) :
    ‖dysonTerm A k t‖ ≤ (K * |t|) ^ k / (k.factorial : ℝ) := by
  induction k generalizing t with
  | zero => simpa [dysonTerm_zero] using h1
  | succ k ih =>
    have hterm : ∀ τ : ℝ, ‖A τ * dysonTerm A k τ‖ ≤
        K ^ (k + 1) / (k.factorial : ℝ) * |τ - 0| ^ k := by
      intro τ
      calc ‖A τ * dysonTerm A k τ‖ ≤ ‖A τ‖ * ‖dysonTerm A k τ‖ := norm_mul_le _ _
        _ ≤ K * ((K * |τ|) ^ k / (k.factorial : ℝ)) :=
          mul_le_mul (hb τ) (ih τ) (norm_nonneg _) hK
        _ = K ^ (k + 1) / (k.factorial : ℝ) * |τ - 0| ^ k := by
          rw [sub_zero, mul_pow]; ring
    have hcont : Continuous fun τ => A τ * dysonTerm A k τ := hA.mul (continuous_dysonTerm hA k)
    rw [dysonTerm_succ]
    refine (intervalIntegral.norm_integral_le_integral_norm_uIoc).trans ?_
    have hint1 : MeasureTheory.IntegrableOn (fun τ => ‖A τ * dysonTerm A k τ‖)
        (Set.uIoc 0 t) := (hcont.norm.intervalIntegrable 0 t).def'
    have hint2 : MeasureTheory.IntegrableOn
        (fun τ : ℝ => K ^ (k + 1) / (k.factorial : ℝ) * |τ - 0| ^ k) (Set.uIoc 0 t) :=
      ((by fun_prop : Continuous fun τ : ℝ =>
        K ^ (k + 1) / (k.factorial : ℝ) * |τ - 0| ^ k).intervalIntegrable 0 t).def'
    refine (MeasureTheory.integral_mono hint1 hint2 hterm).trans (le_of_eq ?_)
    rw [MeasureTheory.integral_const_mul, integral_pow_abs_sub_uIoc, sub_zero, mul_pow,
      Nat.factorial_succ]
    push_cast
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp

lemma summable_dysonTerm (h1 : ‖(1 : 𝔸)‖ ≤ 1) {A : ℝ → 𝔸} (hA : Continuous A) {K : ℝ}
    (hK : 0 ≤ K) (hb : ∀ t, ‖A t‖ ≤ K) (t : ℝ) : Summable fun k => dysonTerm A k t :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial (K * |t|))
    fun k => norm_dysonTerm_le h1 hA hK hb k t

lemma norm_dyson_le (h1 : ‖(1 : 𝔸)‖ ≤ 1) {A : ℝ → 𝔸} (hA : Continuous A) {K : ℝ}
    (hK : 0 ≤ K) (hb : ∀ t, ‖A t‖ ≤ K) (t : ℝ) : ‖dyson A t‖ ≤ Real.exp (K * |t|) := by
  have hsum : HasSum (fun k : ℕ => (K * |t|) ^ k / (k.factorial : ℝ)) (Real.exp (K * |t|)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (K * |t|)
  exact tsum_of_norm_bounded hsum fun k => norm_dysonTerm_le h1 hA hK hb k t

/-- Summable majorant of the derivatives of the Dyson terms on `(-T, T)`. -/
private noncomputable def dysonDerivBound (K T : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => K * ((K * T) ^ k / (k.factorial : ℝ))

private lemma summable_dysonDerivBound (K T : ℝ) : Summable (dysonDerivBound K T) := by
  rw [← summable_nat_add_iff 1]
  exact (Real.summable_pow_div_factorial (K * T)).mul_left K

private lemma norm_dysonTermDeriv_le (h1 : ‖(1 : 𝔸)‖ ≤ 1) {A : ℝ → 𝔸} (hA : Continuous A) {K : ℝ}
    (hK : 0 ≤ K) (hb : ∀ t, ‖A t‖ ≤ K) {T : ℝ} (k : ℕ) {t : ℝ} (ht : |t| ≤ T) :
    ‖dysonTermDeriv A k t‖ ≤ dysonDerivBound K T k := by
  cases k with
  | zero => simp [dysonTermDeriv, dysonDerivBound]
  | succ k =>
    calc ‖A t * dysonTerm A k t‖ ≤ ‖A t‖ * ‖dysonTerm A k t‖ := norm_mul_le _ _
      _ ≤ K * ((K * |t|) ^ k / (k.factorial : ℝ)) :=
        mul_le_mul (hb t) (norm_dysonTerm_le h1 hA hK hb k t) (norm_nonneg _) hK
      _ ≤ K * ((K * T) ^ k / (k.factorial : ℝ)) := by gcongr

lemma hasDerivAt_dyson (h1 : ‖(1 : 𝔸)‖ ≤ 1) {A : ℝ → 𝔸} (hA : Continuous A) {K : ℝ}
    (hK : 0 ≤ K) (hb : ∀ t, ‖A t‖ ≤ K) (t : ℝ) : HasDerivAt (dyson A) (A t * dyson A t) t := by
  have ht : t ∈ Set.Ioo (-(|t| + 1)) (|t| + 1) := abs_lt.mp (lt_add_one |t|)
  have hder := hasDerivAt_tsum_of_isPreconnected (summable_dysonDerivBound K (|t| + 1))
    isOpen_Ioo isPreconnected_Ioo (fun k y _ => hasDerivAt_dysonTerm hA k y)
    (fun k y hy => norm_dysonTermDeriv_le h1 hA hK hb k (abs_lt.mpr hy).le) ht
    (summable_dysonTerm h1 hA hK hb t) ht
  have hsumd : Summable fun k => dysonTermDeriv A k t :=
    Summable.of_norm_bounded (summable_dysonDerivBound K (|t| + 1))
      fun k => norm_dysonTermDeriv_le h1 hA hK hb k (abs_lt.mpr ht).le
  have hval : ∑' k, dysonTermDeriv A k t = A t * dyson A t := by
    rw [hsumd.tsum_eq_zero_add]
    change 0 + ∑' k, A t * dysonTerm A k t = _
    rw [zero_add, (summable_dysonTerm h1 hA hK hb t).tsum_mul_left]
    rfl
  rw [← hval]
  exact hder

/-- The Dyson series solves the linear equation `X' = A X`, `X(0) = 1`, with the exponential
norm bound. -/
theorem dyson_spec (h1 : ‖(1 : 𝔸)‖ ≤ 1) {A : ℝ → 𝔸} (hA : Continuous A) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ t, ‖A t‖ ≤ K) :
    dyson A 0 = 1 ∧ (∀ t, HasDerivAt (dyson A) (A t * dyson A t) t) ∧
      ∀ t, ‖dyson A t‖ ≤ Real.exp (K * |t|) :=
  ⟨dyson_at_zero A, hasDerivAt_dyson h1 hA hK hb, norm_dyson_le h1 hA hK hb⟩

end QuantumThermalization
