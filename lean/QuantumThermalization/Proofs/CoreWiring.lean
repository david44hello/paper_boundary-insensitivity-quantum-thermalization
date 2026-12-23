-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Defs.CoreTypes
public import QuantumThermalization.Defs.GaussianCKG
import QuantumThermalization.Core.GaussianCKGAlgebra
import QuantumThermalization.Core.LogReplacementCore
import QuantumThermalization.Core.RankDoublingCore
import QuantumThermalization.Core.QuantumEntropyCore
import QuantumThermalization.Core.SitewiseCKGMatrix
import QuantumThermalization.Proofs.SitewiseWiring

/-!
# Wiring of unconditionally proved pure-Mathlib core engines

Connects the proved pure-Mathlib theorems in `QuantumThermalization.Core.*`
to the locked core declarations in `QuantumThermalization.Paper.Statements`.
-/

namespace QuantumThermalization

open scoped ComplexOrder Matrix

public theorem proof_core_gaussian_ckg_algebra :
    (∀ (c₀ k l z : ℝ),
      ckgGamma z * ckgFilter c₀ (-k) z * ckgFilter c₀ (-l) z =
        Real.exp ((k + l) / 2) *
          (ckgGamma (-z - 1) * ckgFilter c₀ k (-z - 1) * ckgFilter c₀ l (-z - 1))) ∧
    (∀ (c₀ k l : ℝ),
      ckgOverlap c₀ (-k) (-l) = Real.exp ((k + l) / 2) * ckgOverlap c₀ k l) ∧
    (∀ (a : ℝ),
      Real.exp (-a / 4) * (1 + Real.tanh (a / 4)) / 2 = ckgSechHalf a ∧
      Real.exp (a / 4) * (1 - Real.tanh (a / 4)) / 2 = ckgSechHalf a) ∧
    (∀ (s t I_neg_s_t I_s_neg_t : ℝ),
      I_neg_s_t = Real.exp ((s - t) / 2) * I_s_neg_t →
      -ckgSechHalf (s + t) *
        (Real.exp (t / 2) * I_neg_s_t + Real.exp (-t / 2) * I_s_neg_t) =
        -Real.exp ((t - s) / 4) * I_neg_s_t) ∧
    (∀ (r z ξ : ℝ),
      Real.exp (r * ξ) * Real.exp (-(ξ - z) ^ 2 / 4) =
        Real.exp (r * z + r ^ 2) * Real.exp (-(ξ - (z + 2 * r)) ^ 2 / 4)) ∧
    (∀ (u u' : ℝ), u ≠ u' →
      -(1 / 2 : ℝ) * Real.exp (-(u + u') / 4) * ckgSinhc ((u - u') / 4) =
        (Real.exp (-u / 2) - Real.exp (-u' / 2)) / (u - u')) ∧
    (∀ (u u' : ℝ),
      (1 / 2 : ℝ) * (Real.exp (-u / 2) + Real.exp (-u' / 2)) *
        (Real.cosh ((u - u') / 4))⁻¹ = Real.exp (-(u + u') / 4)) ∧
    (∀ (a : ℝ),
      Real.exp a * (Real.cosh a)⁻¹ = 1 + Real.tanh a ∧
      Real.exp (-a) * (Real.cosh a)⁻¹ = 1 - Real.tanh a) :=
  ⟨ckgGamma_filter_pointwise_shift,
   ckgOverlap_neg,
   fun a => ⟨exp_neg_mul_one_add_tanh_div_two a, exp_mul_one_sub_tanh_div_two a⟩,
   ckg_mixed_term_identity,
   fun r z ξ => ckg_filter_shift_exp r ξ z,
   fun _ _ h => ckg_noncommuting_tangent h,
   ckg_sylvester_identity,
   fun a => ⟨exp_mul_cosh_inv a, exp_neg_mul_cosh_inv a⟩⟩

public theorem proof_core_log_replacement_powers_stormer_and_renyi :
    (∀ (L s : ℝ), 0 ≤ L → |s| ≤ L → |s| ≤ (2 + L) * |1 - Real.exp (-s / 2)|) ∧
    (∀ (L s : ℝ), 2 ≤ L → L ≤ |s| →
      s ^ 2 ≤ L ^ 2 * Real.exp (-L) * (Real.exp s + Real.exp (-s))) ∧
    (∀ (m k : ℕ) (w : Fin m → Fin k → ℝ) (p : Fin m → ℝ) (t : Fin k → ℝ) (L M : ℝ),
      2 ≤ L → 0 ≤ M →
      (∀ i j, 0 ≤ w i j) → (∀ i, 0 ≤ p i) → (∀ j, 0 < t j) →
      (∀ i j, p i = 0 → w i j = 0) →
      (∑ i : Fin m, ∑ j : Fin k, w i j * (p i / t j)) ≤ M →
      (∑ i : Fin m, ∑ j : Fin k, w i j * (t j / p i)) ≤ 1 →
      ∑ i : Fin m, ∑ j : Fin k, w i j * (Real.log (p i / t j)) ^ 2 ≤
        (2 + L) ^ 2 *
          (∑ i : Fin m, ∑ j : Fin k, w i j * (1 - Real.sqrt (t j / p i)) ^ 2) +
        L ^ 2 * Real.exp (-L) * (M + 1)) ∧
    (∀ (m k : ℕ) (w : Fin m → Fin k → ℝ) (y : Fin m → ℝ) (s : Fin k → ℝ),
      (∀ i j, 0 ≤ w i j) → (∑ i : Fin m, ∑ j : Fin k, w i j = 1) →
      (∀ i, 0 ≤ y i) → (∀ j, 0 < s j) →
      (∀ i j, y i = 0 → w i j = 0) →
      -2 * Real.log (∑ i : Fin m, ∑ j : Fin k, w i j * (Real.sqrt (s j) / y i)) ≤
        ∑ i : Fin m, ∑ j : Fin k, w i j * Real.log (y i ^ 2 / s j)) ∧
    (∀ (m : ℕ) (p t : Matrix (Fin m) (Fin m) ℂ) (hp : p.PosSemidef) (ht : t.PosSemidef),
      (((hp.isHermitian.cfc Real.sqrt) - (ht.isHermitian.cfc Real.sqrt)) ^ 2).trace.re ≤
        ∑ i : Fin m, |(hp.isHermitian.sub ht.isHermitian).eigenvalues i|) :=
  ⟨fun _ _ hL hs => abs_le_two_add_mul_abs_one_sub_exp hL hs,
   fun _ _ hL hs => sq_le_tail_exp_add_exp_neg hL hs,
   fun _ _ w p t L M hL _ hw hp ht hsup h1 h2 =>
     log_replacement_finite_sum_support w p t L M hw hp hsup ht hL h1 h2,
   fun _ _ w y s hw hsum hy hs hsup =>
     renyi2_jensen_finite_sum_support w y s hw hsum hy hsup hs,
   fun _ p t hp ht => powers_stormer_trace_norm p t hp ht⟩

public theorem proof_core_rank_doubling_and_local_log_scale :
    (∀ (x y : ℝ), x ≠ y →
      fEntDivDiff x y ≤ 2 * Real.log (max (x ^ 2) (y ^ 2)) + 6) ∧
    (∀ (x : ℝ), x ≠ 0 →
      fEntDivDiff x x = 2 * Real.log (x ^ 2) + 6) ∧
    (∀ (m : ℕ) (u v w : Fin m → ℝ),
      Antitone w → (∑ i : Fin m, u i = ∑ i : Fin m, v i) →
      (∀ k : Fin m, (∑ i ∈ Finset.univ.filter (fun i => k < i), v i) ≤
        ∑ i ∈ Finset.univ.filter (fun i => k < i), u i) →
      ∑ i : Fin m, u i * w i ≤ ∑ i : Fin m, v i * w i) ∧
    (∀ (m : ℕ) (v p : Fin m → ℝ) (a : ℝ),
      0 < a → (∀ i, 0 ≤ v i) → (∀ i, 0 < p i) →
      (∑ i : Fin m, v i = a) → (∑ i : Fin m, p i = 1) →
      ∑ i : Fin m, v i * Real.log (p i) ≤ ∑ i : Fin m, v i * Real.log (v i / a)) ∧
    (∀ (m : ℕ) (s : ℕ → ℝ) (a : ℝ),
      0 < a → (∑ j : Fin (2 * m), (s j.val) ^ 2 = a) →
      ∑ i : Fin m,
        ((s (2 * i.val)) ^ 2 + (s (2 * i.val + 1)) ^ 2) *
          Real.log (((s (2 * i.val)) ^ 2 + (s (2 * i.val + 1)) ^ 2) / a) ≤
        (∑ j : Fin (2 * m), (s j.val) ^ 2 * Real.log ((s j.val) ^ 2 / a)) +
          a * Real.log 2) ∧
    (∀ (q : ℕ) (C_h C_b C_M C_s c₁ c_a : ℝ) (k : ℕ),
      1 ≤ q → 0 < C_h → 0 < C_b → 0 < C_M → 0 < C_s → 0 < c₁ → 0 < c_a →
      ∃ c c₀ L₀ : ℝ, 0 < c ∧ 0 < c₀ ∧ 1 ≤ L₀ ∧
        ∀ (L : ℝ) (b : ℕ), L₀ ≤ L → (b : ℝ) ≤ c₀ * L →
          let h := Real.exp (-c₁ * L / 3)
          let x := Real.exp (-(L ^ 3))
          let η := C_h * (1 + L) ^ k * h + C_b * (b : ℝ) * Real.exp (-c₁ * L) / h +
            C_M * Real.exp (C_M * L ^ 2) * x / h ^ 2 +
            C_s * x⁻¹ * Real.exp (-c_a * L ^ 4) +
            C_s * Real.exp (C_M * L ^ 2 - 2 * Real.pi * (L ^ 3 - 1))
          (1 + 2 * (2 : ℝ) ^ (2 * q * b)) * η ≤ Real.exp (-c * L)) :=
  ⟨fun x y hxy => by
      simp only [fEntDivDiff, hxy, ↓reduceIte]
      exact entropyDensityDeriv_divided_diff_le hxy,
   fun x hx => by
      simp only [fEntDivDiff, ↓reduceIte, hx],
   fun _ u v w hw hsum htail => abel_summation_antitone u v w hw hsum htail,
   fun _ v p a ha hv hp hvs hps => classical_kl_nonneg v p a hv hp hvs ha hps,
   fun _ s a ha hs => pair_grouping_log2_bound s a hs.symm ha,
   local_log_scale_optimization⟩

end QuantumThermalization
