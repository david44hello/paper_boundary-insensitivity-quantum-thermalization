-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Defs.GaussianCKG
import QuantumThermalization.Proofs.LatticeCore
import QuantumThermalization.Proofs.SparseProductCore
import QuantumThermalization.Proofs.SpinAlgebraProps
import QuantumThermalization.Proofs.PauliTwirl
import QuantumThermalization.Proofs.SuperOpNorms
import QuantumThermalization.Proofs.SuperTwirl

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Lemma 3.1 (Ordered Sparse Products)

Proves `lem_3_1_ordered_sparse_products_proved` for BOTH stretched-exponential and polynomial
decay profiles, and BOTH doubled superoperator unitaries (`V, Vinv`) and physical unitaries (`W`),
by combining:
1. Single-site shell-telescoping commutator bounds (`SuperTwirl` for doubled, `PauliTwirl` for physical);
2. Tilted weight `ψ(d_S(y))` reduction to `proof_core_sparse_product_and_multiscale_lift.1`;
3. Lattice convolution decay via `proof_core_lattice_and_coloring`;
4. Sequential twirl approximation onto `nbhd Λ S r`.
-/

@[expose] public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

section TailAndGeometry

private lemma l1Dist_self' {d : ℕ} (x : Site d) : l1Dist x x = 0 :=
  (proof_core_lattice_and_coloring.1 d x x x).1

private lemma l1Dist_comm' {d : ℕ} (x y : Site d) : l1Dist x y = l1Dist y x :=
  (proof_core_lattice_and_coloring.1 d x y x).2.1

private lemma l1Dist_triangle' {d : ℕ} (x y z : Site d) : l1Dist x z ≤ l1Dist x y + l1Dist y z :=
  (proof_core_lattice_and_coloring.1 d x y z).2.2.1

private lemma inv_sq_sum_le_two_l31 (N : ℕ) :
    ∑ r ∈ Finset.range N, (((r : ℝ) + 1) ^ 2)⁻¹ ≤ 2 := by
  cases N with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_add, one_pow, inv_one, Nat.cast_add, Nat.cast_one]
    suffices h : ∑ k ∈ Finset.range m, (((k : ℝ) + 1 + 1) ^ 2)⁻¹ ≤ 1 by linarith
    have htele : ∀ n : ℕ,
        ∑ k ∈ Finset.range n, (((k : ℝ) + 1 + 1) ^ 2)⁻¹ ≤ 1 - ((n : ℝ) + 1)⁻¹ := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hstep : (((k : ℝ) + 1 + 1) ^ 2)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹ := by
          have hdiff : ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹ =
              (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ := by
            field_simp; ring
          rw [hdiff]
          apply inv_anti₀ (mul_pos hk1 hk2)
          nlinarith
        push_cast
        have hstep' : (((k : ℝ) + 1 + 1) ^ 2)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 1 + 1)⁻¹ := by
          convert hstep using 2; ring
        linarith
    have h1 := htele m
    have hpos : (0 : ℝ) ≤ ((m : ℝ) + 1)⁻¹ := by positivity
    linarith

private lemma rpow_add_le_add_rpow {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (a + b) ^ θ ≤ a ^ θ + b ^ θ := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.zero_rpow hθ0.ne']
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [Real.zero_rpow hθ0.ne']
  have hab : 0 < a + b := add_pos ha_pos hb_pos
  have ha_le : a / (a + b) ≤ 1 := (div_le_one hab).mpr (by linarith)
  have hb_le : b / (a + b) ≤ 1 := (div_le_one hab).mpr (by linarith)
  have h1 : a / (a + b) ≤ (a / (a + b)) ^ θ := by
    have h := Real.rpow_le_rpow_of_exponent_ge (div_pos ha_pos hab) ha_le hθ1
    simpa [Real.rpow_one] using h
  have h2 : b / (a + b) ≤ (b / (a + b)) ^ θ := by
    have h := Real.rpow_le_rpow_of_exponent_ge (div_pos hb_pos hab) hb_le hθ1
    simpa [Real.rpow_one] using h
  rw [Real.div_rpow ha hab.le] at h1
  rw [Real.div_rpow hb hab.le] at h2
  have hsum : (a + b) / (a + b) ≤ (a ^ θ + b ^ θ) / (a + b) ^ θ := by
    rw [add_div, add_div]; exact add_le_add h1 h2
  rw [div_self hab.ne'] at hsum
  exact (one_le_div (Real.rpow_pos_of_pos hab θ)).mp hsum

private lemma exp_neg_rpow_le_inv_poly {c θ : ℝ} (hc : 0 < c) (hθ0 : 0 < θ) (m : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ,
      Real.exp (-c * (n : ℝ) ^ θ) ≤ A * (1 + (n : ℝ)) ^ (-(m : ℝ)) := by
  let k : ℕ := Nat.ceil ((m : ℝ) / θ) + 1
  have hk_pos : 0 < k := Nat.succ_pos _
  have hkm : (m : ℝ) ≤ (k : ℝ) * θ := by
    have h1 : (m : ℝ) / θ ≤ (Nat.ceil ((m : ℝ) / θ) : ℝ) := Nat.le_ceil _
    have h2 : (m : ℝ) / θ ≤ (k : ℝ) := by
      dsimp only [k]; push_cast; linarith
    exact (div_le_iff₀ hθ0).mp h2
  let A : ℝ := max (2 ^ m : ℝ) ((2 : ℝ) ^ m * (k.factorial : ℝ) / (c ^ k))
  have hA : 0 < A := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨A, hA, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, Real.zero_rpow hθ0.ne', mul_zero, Real.exp_zero, add_zero,
      Real.one_rpow, mul_one]
    exact le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (le_max_left _ _)
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1n_le : 1 + (n : ℝ) ≤ 2 * (n : ℝ) := by linarith
    have h1n_pow : (1 + (n : ℝ)) ^ m ≤ (2 : ℝ) ^ m * (n : ℝ) ^ m := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1n_le m
    have hpow_le : (n : ℝ) ^ m ≤ ((n : ℝ) ^ θ) ^ k := by
      rw [← Real.rpow_natCast (n : ℝ) m, ← Real.rpow_natCast ((n : ℝ) ^ θ) k,
        ← Real.rpow_mul (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hterm : (c * (n : ℝ) ^ θ) ^ k / (k.factorial : ℝ) ≤ Real.exp (c * (n : ℝ) ^ θ) := by
      have hu : 0 ≤ c * (n : ℝ) ^ θ := by positivity
      have hsum := Real.sum_le_exp_of_nonneg hu (k + 1)
      have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
      exact le_trans (Finset.single_le_sum (fun j _ => div_nonneg (pow_nonneg hu j) (Nat.cast_nonneg _)) hmem) hsum
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    have hck_pos : 0 < c ^ k := by positivity
    have h1n_pos : (0 : ℝ) < 1 + (n : ℝ) := by positivity
    rw [Real.rpow_neg h1n_pos.le, Real.rpow_natCast]
    have hne : Real.exp (-c * (n : ℝ) ^ θ) = (Real.exp (c * (n : ℝ) ^ θ))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hne]
    have hden_pos : 0 < (c * (n : ℝ) ^ θ) ^ k / (k.factorial : ℝ) := by positivity
    calc (Real.exp (c * (n : ℝ) ^ θ))⁻¹
        ≤ ((c * (n : ℝ) ^ θ) ^ k / (k.factorial : ℝ))⁻¹ := inv_anti₀ hden_pos hterm
      _ = ((k.factorial : ℝ) / c ^ k) * (((n : ℝ) ^ θ) ^ k)⁻¹ := by
          rw [inv_div, mul_pow]
          have hnz1 : c ^ k ≠ 0 := hck_pos.ne'
          have hnz2 : ((n : ℝ) ^ θ) ^ k ≠ 0 := by positivity
          field_simp [hnz1, hnz2]
      _ ≤ ((k.factorial : ℝ) / c ^ k) * ((n : ℝ) ^ m)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow_le) (by positivity)
      _ ≤ ((k.factorial : ℝ) / c ^ k) * ((2 : ℝ) ^ m * ((1 + (n : ℝ)) ^ m)⁻¹) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [inv_le_iff_one_le_mul₀ (by positivity)]
          have hdiv : (1 + (n : ℝ)) ^ m * ((1 + (n : ℝ)) ^ m)⁻¹ = 1 :=
            mul_inv_cancel₀ (by positivity)
          calc (1 : ℝ) = (1 + (n : ℝ)) ^ m * ((1 + (n : ℝ)) ^ m)⁻¹ := hdiv.symm
            _ ≤ ((2 : ℝ) ^ m * (n : ℝ) ^ m) * ((1 + (n : ℝ)) ^ m)⁻¹ :=
                mul_le_mul_of_nonneg_right h1n_pow (by positivity)
            _ = ((2 : ℝ) ^ m * ((1 + (n : ℝ)) ^ m)⁻¹) * (n : ℝ) ^ m := by ring
      _ = ((2 : ℝ) ^ m * (k.factorial : ℝ) / c ^ k) * ((1 + (n : ℝ)) ^ m)⁻¹ := by ring
      _ ≤ A * ((1 + (n : ℝ)) ^ m)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma sum_Icc_poly_tail {r : ℝ} (hr : 2 ≤ r) (m N : ℕ) :
    ∑ k ∈ Finset.Icc m N, (1 + (k : ℝ)) ^ (-r) ≤ 2 * (1 + (m : ℝ)) ^ (-(r - 2)) := by
  have hsub : Finset.Icc m N ⊆ Finset.range (N + 1) := fun k hk =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
  have hterm : ∀ k ∈ Finset.Icc m N,
      (1 + (k : ℝ)) ^ (-r) ≤ (1 + (m : ℝ)) ^ (-(r - 2)) * (((k : ℝ) + 1) ^ 2)⁻¹ := by
    intro k hk
    have hmk : m ≤ k := (Finset.mem_Icc.mp hk).1
    have h1m : (0 : ℝ) < 1 + (m : ℝ) := by positivity
    have h1k : (0 : ℝ) < 1 + (k : ℝ) := by positivity
    have hle : 1 + (m : ℝ) ≤ 1 + (k : ℝ) := by exact_mod_cast Nat.add_le_add_left hmk 1
    have hsplit : (1 + (k : ℝ)) ^ (-r) =
        (1 + (k : ℝ)) ^ (-(r - 2)) * (1 + (k : ℝ)) ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_add h1k]; congr 1; ring
    rw [hsplit]
    have h1 : (1 + (k : ℝ)) ^ (-(r - 2)) ≤ (1 + (m : ℝ)) ^ (-(r - 2)) := by
      rw [Real.rpow_neg h1k.le, Real.rpow_neg h1m.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos h1m _)
        (Real.rpow_le_rpow h1m.le hle (by linarith))
    have h2 : (1 + (k : ℝ)) ^ (-(2 : ℝ)) = (((k : ℝ) + 1) ^ 2)⁻¹ := by
      rw [Real.rpow_neg h1k.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        add_comm]
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  calc ∑ k ∈ Finset.Icc m N, (1 + (k : ℝ)) ^ (-r)
      ≤ ∑ k ∈ Finset.Icc m N, (1 + (m : ℝ)) ^ (-(r - 2)) * (((k : ℝ) + 1) ^ 2)⁻¹ :=
        Finset.sum_le_sum hterm
    _ = (1 + (m : ℝ)) ^ (-(r - 2)) * ∑ k ∈ Finset.Icc m N, (((k : ℝ) + 1) ^ 2)⁻¹ := by
        rw [← Finset.mul_sum]
    _ ≤ (1 + (m : ℝ)) ^ (-(r - 2)) * ∑ k ∈ Finset.range (N + 1), (((k : ℝ) + 1) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by positivity)
    _ ≤ (1 + (m : ℝ)) ^ (-(r - 2)) * 2 :=
        mul_le_mul_of_nonneg_left (inv_sq_sum_le_two_l31 (N + 1)) (by positivity)
    _ = 2 * (1 + (m : ℝ)) ^ (-(r - 2)) := mul_comm _ _

private lemma sum_Icc_stretched_exp_tail {c θ : ℝ} (hc : 0 < c) (hθ0 : 0 < θ) :
    ∃ K : ℝ, 0 < K ∧ ∀ m N : ℕ,
      ∑ k ∈ Finset.Icc m N, Real.exp (-c * (k : ℝ) ^ θ) ≤
        K * Real.exp (-(c / 2) * (m : ℝ) ^ θ) := by
  obtain ⟨A, hA, hA_bd⟩ := exp_neg_rpow_le_inv_poly (half_pos hc) hθ0 2
  refine ⟨2 * A, by positivity, fun m N => ?_⟩
  have hsub : Finset.Icc m N ⊆ Finset.range (N + 1) := fun k hk =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
  have hterm : ∀ k ∈ Finset.Icc m N,
      Real.exp (-c * (k : ℝ) ^ θ) ≤
        A * Real.exp (-(c / 2) * (m : ℝ) ^ θ) * (((k : ℝ) + 1) ^ 2)⁻¹ := by
    intro k hk
    have hmk : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hsplit : Real.exp (-c * (k : ℝ) ^ θ) =
        Real.exp (-(c / 2) * (k : ℝ) ^ θ) * Real.exp (-(c / 2) * (k : ℝ) ^ θ) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have h1 : Real.exp (-(c / 2) * (k : ℝ) ^ θ) ≤ Real.exp (-(c / 2) * (m : ℝ) ^ θ) := by
      apply Real.exp_le_exp.mpr
      have hrp : (m : ℝ) ^ θ ≤ (k : ℝ) ^ θ := Real.rpow_le_rpow (Nat.cast_nonneg m) hmk hθ0.le
      nlinarith
    have h2 : Real.exp (-(c / 2) * (k : ℝ) ^ θ) ≤ A * (((k : ℝ) + 1) ^ 2)⁻¹ := by
      have h := hA_bd k
      have h1k : (0 : ℝ) < 1 + (k : ℝ) := by positivity
      rw [Real.rpow_neg h1k.le, show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num] at h
      have hsq : (1 + (k : ℝ)) ^ (2 : ℝ) = ((k : ℝ) + 1) ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, add_comm]
      rwa [hsq] at h
    calc Real.exp (-(c / 2) * (k : ℝ) ^ θ) * Real.exp (-(c / 2) * (k : ℝ) ^ θ)
        ≤ Real.exp (-(c / 2) * (m : ℝ) ^ θ) * (A * (((k : ℝ) + 1) ^ 2)⁻¹) :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
      _ = A * Real.exp (-(c / 2) * (m : ℝ) ^ θ) * (((k : ℝ) + 1) ^ 2)⁻¹ := by ring
  calc ∑ k ∈ Finset.Icc m N, Real.exp (-c * (k : ℝ) ^ θ)
      ≤ ∑ k ∈ Finset.Icc m N, A * Real.exp (-(c / 2) * (m : ℝ) ^ θ) * (((k : ℝ) + 1) ^ 2)⁻¹ :=
        Finset.sum_le_sum hterm
    _ = A * Real.exp (-(c / 2) * (m : ℝ) ^ θ) * ∑ k ∈ Finset.Icc m N, (((k : ℝ) + 1) ^ 2)⁻¹ := by
        rw [← Finset.mul_sum]
    _ ≤ A * Real.exp (-(c / 2) * (m : ℝ) ^ θ) * ∑ k ∈ Finset.range (N + 1), (((k : ℝ) + 1) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by positivity)
    _ ≤ A * Real.exp (-(c / 2) * (m : ℝ) ^ θ) * 2 :=
        mul_le_mul_of_nonneg_left (inv_sq_sum_le_two_l31 (N + 1)) (by positivity)
    _ = 2 * A * Real.exp (-(c / 2) * (m : ℝ) ^ θ) := by ring

end TailAndGeometry

section AbstractLyapunov

/-- Uniform off-diagonal convolution bound on a `sep`-separated class `cls ⊆ Λ` whenever
`w_tilde n ≤ A * (1 + n)^(-(2 * d + 4))`. -/
private lemma sparse_class_convolution_bound {d : ℕ}
    (C₂ A : ℝ) (hC₂ : 0 ≤ C₂) (hA : 0 < A)
    (wt : ℕ → ℝ) (hwt_nn : ∀ n, 0 ≤ wt n)
    (hwt_bd : ∀ n : ℕ, wt n ≤ A * (1 + (n : ℝ)) ^ (-((2 * d + 4 : ℕ) : ℝ))) :
    ∃ (sep : ℕ) (S_w : ℝ), 1 ≤ sep ∧ 0 < S_w ∧
      (∀ (Λ : Finset (Site d)) (x : Site d), ∑ y ∈ Λ, wt (l1Dist x y) ≤ S_w) ∧
      (∀ (Λ : Finset (Site d)) (cls : List (Site d)),
        (∀ z ∈ cls, z ∈ Λ) →
        (∀ x ∈ cls, ∀ y ∈ cls, x ≠ y → sep ≤ l1Dist x y) →
        ∀ x ∈ cls,
          ∑ x' ∈ cls.toFinset.erase x, C₂ * (∑ z ∈ Λ, wt (l1Dist x z) * wt (l1Dist x' z)) ≤ 1 / 2) := by
  obtain ⟨S_lat, hS_lat, hlat⟩ := proof_core_lattice_and_coloring.2.2.2.2.2 d
  let S_w : ℝ := A * S_lat
  have hS_w : 0 < S_w := by positivity
  have hwt_d2 : ∀ n : ℕ, wt n ≤ A * (1 + (n : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) := fun n => by
    refine le_trans (hwt_bd n) (mul_le_mul_of_nonneg_left ?_ hA.le)
    have h1n : (1 : ℝ) ≤ 1 + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle : -((2 * d + 4 : ℕ) : ℝ) ≤ -((d + 2 : ℕ) : ℝ) := by push_cast; linarith
    exact Real.rpow_le_rpow_of_exponent_le h1n hle
  have hrow : ∀ (Λ : Finset (Site d)) (x : Site d), ∑ y ∈ Λ, wt (l1Dist x y) ≤ S_w := by
    intro Λ x
    calc ∑ y ∈ Λ, wt (l1Dist x y)
        ≤ ∑ y ∈ Λ, A * (1 + (l1Dist x y : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun y _ => hwt_d2 (l1Dist x y)
      _ = A * ∑ y ∈ Λ, (1 + (l1Dist y x : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum]
          congr 1; apply Finset.sum_congr rfl; intro y _; rw [l1Dist_comm']
      _ ≤ A * S_lat := mul_le_mul_of_nonneg_left (hlat Λ x) hA.le
  -- Choose `sep ≥ 1` so `C₂ * 2 * A^2 * S_lat^2 * 2^(2*d+4) * (1 + sep)^(-(d+2)) ≤ 1 / 2`!
  let M_conv : ℝ := C₂ * 2 * A ^ 2 * S_lat ^ 2 * (2 : ℝ) ^ (2 * d + 4)
  let sep : ℕ := max 1 (Nat.ceil (2 * M_conv) + 1)
  have hsep1 : 1 ≤ sep := le_max_left _ _
  refine ⟨sep, S_w, hsep1, hS_w, hrow, ?_⟩
  intro Λ cls hcls_mem hcls_sep x hx
  -- For each `x' ∈ cls.toFinset.erase x`, bound `∑ z ∈ Λ, wt (d(x,z)) * wt (d(x',z))`
  have hpair : ∀ x' ∈ cls.toFinset.erase x,
      ∑ z ∈ Λ, wt (l1Dist x z) * wt (l1Dist x' z) ≤
        2 * A ^ 2 * S_lat * (2 : ℝ) ^ (2 * d + 4) *
          (1 + (sep : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) *
          (1 + (l1Dist x' x : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) := by
    intro x' hx'
    have hne : x' ≠ x := (Finset.mem_erase.mp hx').1
    have hx'c : x' ∈ cls := List.mem_toFinset.mp (Finset.mem_erase.mp hx').2
    have hdist_sep : sep ≤ l1Dist x x' := hcls_sep x hx x' hx'c hne.symm
    have hhalf_ge : ∀ n : ℕ, (l1Dist x x' : ℝ) / 2 ≤ (n : ℝ) →
        wt n ≤ A * (2 : ℝ) ^ (2 * d + 4) * (1 + (l1Dist x x' : ℝ)) ^ (-((2 * d + 4 : ℕ) : ℝ)) := by
      intro n hn
      have h1 : (1 + (l1Dist x x' : ℝ)) / 2 ≤ 1 + (n : ℝ) := by linarith
      have hpos : (0 : ℝ) < (1 + (l1Dist x x' : ℝ)) / 2 := by positivity
      have hpow : (1 + (n : ℝ)) ^ (-((2 * d + 4 : ℕ) : ℝ)) ≤
          ((1 + (l1Dist x x' : ℝ)) / 2) ^ (-((2 * d + 4 : ℕ) : ℝ)) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg hpos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hpos _)
          (Real.rpow_le_rpow hpos.le h1 (by positivity))
      have hrew : ((1 + (l1Dist x x' : ℝ)) / 2) ^ (-((2 * d + 4 : ℕ) : ℝ)) =
          (2 : ℝ) ^ (2 * d + 4) * (1 + (l1Dist x x' : ℝ)) ^ (-((2 * d + 4 : ℕ) : ℝ)) := by
        rw [Real.rpow_neg hpos.le, Real.rpow_natCast, div_pow, inv_div,
          Real.rpow_neg (by positivity), Real.rpow_natCast]
        ring
      calc wt n ≤ A * (1 + (n : ℝ)) ^ (-((2 * d + 4 : ℕ) : ℝ)) := hwt_bd n
        _ ≤ A * ((2 : ℝ) ^ (2 * d + 4) * (1 + (l1Dist x x' : ℝ)) ^ (-((2 * d + 4 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (hrew ▸ hpow) hA.le
        _ = _ := by ring
    have hpt : ∀ z ∈ Λ, wt (l1Dist x z) * wt (l1Dist x' z) ≤
        A * (2 : ℝ) ^ (2 * d + 4) * (1 + (l1Dist x x' : ℝ)) ^ (-((2 * d + 4 : ℕ) : ℝ)) *
          (wt (l1Dist x' z) + wt (l1Dist x z)) := by
      intro z _
      have htri : (l1Dist x x' : ℝ) ≤ (l1Dist x z : ℝ) + (l1Dist x' z : ℝ) := by
        have ht := l1Dist_triangle' x z x'
        rw [l1Dist_comm' z x'] at ht
        exact_mod_cast ht
      by_cases hxz : (l1Dist x x' : ℝ) / 2 ≤ (l1Dist x z : ℝ)
      · have hw1 := hhalf_ge (l1Dist x z) hxz
        calc wt (l1Dist x z) * wt (l1Dist x' z)
            ≤ (A * (2 : ℝ) ^ (2 * d + 4) * (1 + (l1Dist x x' : ℝ)) ^ (-((2 * d + 4 : ℕ) : ℝ))) *
                wt (l1Dist x' z) := mul_le_mul_of_nonneg_right hw1 (hwt_nn _)
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hwt_nn _)) (by positivity)
      · have hx'z : (l1Dist x x' : ℝ) / 2 ≤ (l1Dist x' z : ℝ) := by linarith
        have hw2 := hhalf_ge (l1Dist x' z) hx'z
        calc wt (l1Dist x z) * wt (l1Dist x' z)
            = wt (l1Dist x' z) * wt (l1Dist x z) := mul_comm _ _
          _ ≤ (A * (2 : ℝ) ^ (2 * d + 4) * (1 + (l1Dist x x' : ℝ)) ^ (-((2 * d + 4 : ℕ) : ℝ))) *
                wt (l1Dist x z) := mul_le_mul_of_nonneg_right hw2 (hwt_nn _)
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hwt_nn _)) (by positivity)
    have hsum_z : ∑ z ∈ Λ, wt (l1Dist x z) * wt (l1Dist x' z) ≤
        A * (2 : ℝ) ^ (2 * d + 4) * (1 + (l1Dist x x' : ℝ)) ^ (-((2 * d + 4 : ℕ) : ℝ)) *
          (2 * S_w) := by
      calc ∑ z ∈ Λ, wt (l1Dist x z) * wt (l1Dist x' z)
          ≤ ∑ z ∈ Λ, A * (2 : ℝ) ^ (2 * d + 4) *
              (1 + (l1Dist x x' : ℝ)) ^ (-((2 * d + 4 : ℕ) : ℝ)) *
              (wt (l1Dist x' z) + wt (l1Dist x z)) := Finset.sum_le_sum hpt
        _ = A * (2 : ℝ) ^ (2 * d + 4) * (1 + (l1Dist x x' : ℝ)) ^ (-((2 * d + 4 : ℕ) : ℝ)) *
              (∑ z ∈ Λ, wt (l1Dist x' z) + ∑ z ∈ Λ, wt (l1Dist x z)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ A * (2 : ℝ) ^ (2 * d + 4) * (1 + (l1Dist x x' : ℝ)) ^ (-((2 * d + 4 : ℕ) : ℝ)) *
              (2 * S_w) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith [hrow Λ x', hrow Λ x]
    have hsplit_2d4 : (1 + (l1Dist x x' : ℝ)) ^ (-((2 * d + 4 : ℕ) : ℝ)) ≤
        (1 + (sep : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) * (1 + (l1Dist x' x : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) := by
      have hpos1 : (0 : ℝ) < 1 + (l1Dist x x' : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < 1 + (sep : ℝ) := by positivity
      have hadd : (1 + (l1Dist x x' : ℝ)) ^ (-((2 * d + 4 : ℕ) : ℝ)) =
          (1 + (l1Dist x x' : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) *
          (1 + (l1Dist x x' : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hpos1]; congr 1; push_cast; ring
      rw [hadd, l1Dist_comm' x' x]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [Real.rpow_neg hpos1.le, Real.rpow_neg hpos2.le]
      apply inv_anti₀ (Real.rpow_pos_of_pos hpos2 _)
      apply Real.rpow_le_rpow hpos2.le _ (by positivity)
      exact_mod_cast Nat.add_le_add_left hdist_sep 1
    calc ∑ z ∈ Λ, wt (l1Dist x z) * wt (l1Dist x' z)
        ≤ A * (2 : ℝ) ^ (2 * d + 4) * (1 + (l1Dist x x' : ℝ)) ^ (-((2 * d + 4 : ℕ) : ℝ)) *
            (2 * (A * S_lat)) := hsum_z
      _ = 2 * A ^ 2 * S_lat * (2 : ℝ) ^ (2 * d + 4) *
            (1 + (l1Dist x x' : ℝ)) ^ (-((2 * d + 4 : ℕ) : ℝ)) := by ring
      _ ≤ 2 * A ^ 2 * S_lat * (2 : ℝ) ^ (2 * d + 4) *
            ((1 + (sep : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) *
              (1 + (l1Dist x' x : ℝ)) ^ (-((d + 2 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hsplit_2d4 (by positivity)
      _ = _ := by ring
  have hsub_Λ : cls.toFinset.erase x ⊆ Λ := fun x' hx' =>
    hcls_mem x' (List.mem_toFinset.mp (Finset.mem_erase.mp hx').2)
  have hsum_x' : ∑ x' ∈ cls.toFinset.erase x,
      C₂ * (∑ z ∈ Λ, wt (l1Dist x z) * wt (l1Dist x' z)) ≤
      M_conv * (1 + (sep : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) := by
    calc ∑ x' ∈ cls.toFinset.erase x, C₂ * (∑ z ∈ Λ, wt (l1Dist x z) * wt (l1Dist x' z))
        ≤ ∑ x' ∈ cls.toFinset.erase x,
            (C₂ * (2 * A ^ 2 * S_lat * (2 : ℝ) ^ (2 * d + 4) *
              (1 + (sep : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)))) *
            (1 + (l1Dist x' x : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) := by
          apply Finset.sum_le_sum; intro x' hx'
          have hp := mul_le_mul_of_nonneg_left (hpair x' hx') hC₂
          linarith
      _ = (C₂ * (2 * A ^ 2 * S_lat * (2 : ℝ) ^ (2 * d + 4) *
            (1 + (sep : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)))) *
            ∑ x' ∈ cls.toFinset.erase x, (1 + (l1Dist x' x : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ (C₂ * (2 * A ^ 2 * S_lat * (2 : ℝ) ^ (2 * d + 4) *
            (1 + (sep : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)))) *
            ∑ x' ∈ Λ, (1 + (l1Dist x' x : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_Λ fun _ _ _ => by positivity) (by positivity)
      _ ≤ (C₂ * (2 * A ^ 2 * S_lat * (2 : ℝ) ^ (2 * d + 4) *
            (1 + (sep : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)))) * S_lat :=
          mul_le_mul_of_nonneg_left (hlat Λ x) (by positivity)
      _ = M_conv * (1 + (sep : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) := by dsimp only [M_conv]; ring
  have hsmall : M_conv * (1 + (sep : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) ≤ 1 / 2 := by
    have h1sep : (1 : ℝ) ≤ 1 + (sep : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) sep]
    have hpow_le : (1 + (sep : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) ≤ (1 + (sep : ℝ))⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
      apply inv_anti₀ (by positivity)
      calc 1 + (sep : ℝ) = (1 + (sep : ℝ)) ^ 1 := (pow_one _).symm
        _ ≤ (1 + (sep : ℝ)) ^ (d + 2) := pow_le_pow_right₀ h1sep (by omega)
    have hM_nn : 0 ≤ M_conv := by positivity
    have hsep_ge : 2 * M_conv ≤ 1 + (sep : ℝ) := by
      have h1 : 2 * M_conv ≤ (Nat.ceil (2 * M_conv) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (2 * M_conv) + 1 ≤ sep := le_max_right _ _
      have h3 : (Nat.ceil (2 * M_conv) : ℝ) + 1 ≤ (sep : ℝ) := by exact_mod_cast h2
      linarith
    calc M_conv * (1 + (sep : ℝ)) ^ (-((d + 2 : ℕ) : ℝ))
        ≤ M_conv * (1 + (sep : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hpow_le hM_nn
      _ ≤ 1 / 2 := by
          rw [mul_inv_le_iff₀ (by positivity)]
          linarith
  exact le_trans hsum_x' hsmall

/-- Abstract single-class tilted Lyapunov bound via `proof_core_sparse_product_and_multiscale_lift.1`. -/
private lemma abstract_single_class_lyapunov {d : ℕ} {α_op : Type}
    (Λ S : Finset (Site d)) (hS_ne : S.Nonempty)
    (ψ w₀ : ℕ → ℝ)
    (hψ_pos : ∀ n, 1 ≤ ψ n)
    (hψ_mono : ∀ a b, a ≤ b → ψ a ≤ ψ b)
    (hψ_submul : ∀ a b, ψ (a + b) ≤ ψ a * ψ b)
    (hw₀_nn : ∀ n, 0 ≤ w₀ n)
    (C₂ S_w : ℝ) (hC₂ : 0 ≤ C₂) (hS_w : 0 < S_w)
    (cls : List (Site d)) (hnd : cls.Nodup) (hmem : ∀ x ∈ cls, x ∈ Λ)
    (hrow : ∀ x : Site d, ∑ y ∈ Λ, ψ (l1Dist x y) * w₀ (l1Dist x y) ≤ S_w)
    (hconv : ∀ x ∈ cls,
      ∑ x' ∈ cls.toFinset.erase x,
        C₂ * (∑ z ∈ Λ, (ψ (l1Dist x z) * w₀ (l1Dist x z)) *
          (ψ (l1Dist x' z) * w₀ (l1Dist x' z))) ≤ 1 / 2)
    (stepOp : Site d → α_op → α_op)
    (sem : α_op → Site d → ℝ)
    (hsem_nn : ∀ T y, 0 ≤ sem T y)
    (hstep : ∀ x ∈ cls, ∀ (T : α_op) (y : Site d), y ∈ Λ →
      sem (stepOp x T) y ≤ sem T y + C₂ * w₀ (l1Dist x y) * ∑ z ∈ Λ, w₀ (l1Dist x z) * sem T z)
    (T₀ : α_op) :
    ∑ y ∈ Λ, ψ (setDist S {y}) * sem (cls.foldl (fun acc x => stepOp x acc) T₀) y ≤
      (1 + 2 * S_w * (1 + C₂ * S_w)) * ∑ y ∈ Λ, ψ (setDist S {y}) * sem T₀ y := by
  let wt : Site d → Site d → ℝ := fun x y => ψ (l1Dist x y) * w₀ (l1Dist x y)
  have hwt_nn : ∀ x y, 0 ≤ wt x y := fun x y =>
    mul_nonneg (le_trans zero_le_one (hψ_pos _)) (hw₀_nn _)
  let stepVec : (Site d → ℝ) → Site d → (Site d → ℝ) := fun v x y =>
    v y + C₂ * wt x y * ∑ z ∈ Λ, wt x z * v z
  let u0 : Site d → ℝ := fun y => ψ (setDist S {y}) * sem T₀ y
  have hu0_nn : ∀ y, 0 ≤ u0 y := fun y =>
    mul_nonneg (le_trans zero_le_one (hψ_pos _)) (hsem_nn T₀ y)
  -- Pointwise domination: `ψ (setDist S {y}) * sem (L.foldl stepOp T) y ≤ (L.foldl stepVec u) y`!
  have hdom : ∀ (L : List (Site d)), (∀ x ∈ L, x ∈ cls) →
      ∀ (T : α_op) (u : Site d → ℝ),
        (∀ y, 0 ≤ u y) →
        (∀ y ∈ Λ, ψ (setDist S {y}) * sem T y ≤ u y) →
        ∀ y ∈ Λ, ψ (setDist S {y}) * sem (L.foldl (fun acc x => stepOp x acc) T) y ≤
          (L.foldl stepVec u) y := by
    intro L
    induction L with
    | nil => intro _ T u _ hle y hy; exact hle y hy
    | cons x rest ih =>
      intro hLsub T u hu hle y hy
      have hx_cls : x ∈ cls := hLsub x (List.mem_cons_self ..)
      have hrest_sub : ∀ x' ∈ rest, x' ∈ cls := fun x' hx' => hLsub x' (List.mem_cons_of_mem x hx')
      have hu'_nn : ∀ z, 0 ≤ stepVec u x z := fun z =>
        add_nonneg (hu z) (mul_nonneg (mul_nonneg hC₂ (hwt_nn x z))
          (Finset.sum_nonneg fun w _ => mul_nonneg (hwt_nn x w) (hu w)))
      refine ih hrest_sub (stepOp x T) (stepVec u x) hu'_nn ?_ y hy
      intro z hz
      have hst := hstep x hx_cls T z hz
      have hψ_z : 0 ≤ ψ (setDist S {z}) := le_trans zero_le_one (hψ_pos _)
      have hmul := mul_le_mul_of_nonneg_left hst hψ_z
      rw [mul_add] at hmul
      -- Bound `ψ (d_S(z)) * w₀ (d(x, z)) * ∑ w, w₀ (d(x, w)) * sem T w` using triangle inequality!
      have htri_wt : ∀ w ∈ Λ,
          ψ (setDist S {z}) * (w₀ (l1Dist x z) * (w₀ (l1Dist x w) * sem T w)) ≤
          wt x z * (wt x w * u w) := by
        intro w hw
        have hdS_tri : setDist S {z} ≤ setDist S {w} + (l1Dist x z + l1Dist x w) := by
          obtain ⟨s, hsS, w', hwm, heq⟩ :=
            (proof_core_lattice_and_coloring.2.1 d S {w} hS_ne (Finset.singleton_nonempty w)).2
          have hw_eq : w' = w := Finset.mem_singleton.mp hwm
          rw [hw_eq] at heq
          have h1 : setDist S {z} ≤ l1Dist s z :=
            (proof_core_lattice_and_coloring.2.1 d S {z} hS_ne (Finset.singleton_nonempty z)).1
              s hsS z (Finset.mem_singleton_self z)
          have h2 : l1Dist s z ≤ l1Dist s w + l1Dist w z := l1Dist_triangle' s w z
          have h3 : l1Dist w z ≤ l1Dist x w + l1Dist x z := by
            rw [l1Dist_comm' x w]; exact l1Dist_triangle' w x z
          omega
        have hψ_tri : ψ (setDist S {z}) ≤
            ψ (setDist S {w}) * (ψ (l1Dist x z) * ψ (l1Dist x w)) :=
          le_trans (hψ_mono _ _ hdS_tri)
            (le_trans (hψ_submul _ _)
              (mul_le_mul_of_nonneg_left (hψ_submul _ _) (le_trans zero_le_one (hψ_pos _))))
        have hsem_u := hle w hw
        calc ψ (setDist S {z}) * (w₀ (l1Dist x z) * (w₀ (l1Dist x w) * sem T w))
            ≤ (ψ (setDist S {w}) * (ψ (l1Dist x z) * ψ (l1Dist x w))) *
                (w₀ (l1Dist x z) * (w₀ (l1Dist x w) * sem T w)) :=
              mul_le_mul_of_nonneg_right hψ_tri
                (mul_nonneg (hw₀_nn _) (mul_nonneg (hw₀_nn _) (hsem_nn T w)))
          _ = wt x z * (wt x w * (ψ (setDist S {w}) * sem T w)) := by dsimp only [wt]; ring
          _ ≤ wt x z * (wt x w * u w) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hsem_u (hwt_nn x w)) (hwt_nn x z)
      have hterm2 : ψ (setDist S {z}) *
            (C₂ * w₀ (l1Dist x z) * ∑ w ∈ Λ, w₀ (l1Dist x w) * sem T w) ≤
          C₂ * wt x z * ∑ w ∈ Λ, wt x w * u w := by
        have hL : ψ (setDist S {z}) *
            (C₂ * w₀ (l1Dist x z) * ∑ w ∈ Λ, w₀ (l1Dist x w) * sem T w) =
            C₂ * ∑ w ∈ Λ, ψ (setDist S {z}) * (w₀ (l1Dist x z) * (w₀ (l1Dist x w) * sem T w)) := by
          calc ψ (setDist S {z}) * (C₂ * w₀ (l1Dist x z) * ∑ w ∈ Λ, w₀ (l1Dist x w) * sem T w)
              = C₂ * ((ψ (setDist S {z}) * w₀ (l1Dist x z)) * ∑ w ∈ Λ, w₀ (l1Dist x w) * sem T w) := by ring
            _ = C₂ * ∑ w ∈ Λ, (ψ (setDist S {z}) * w₀ (l1Dist x z)) * (w₀ (l1Dist x w) * sem T w) := by
                rw [Finset.mul_sum]
            _ = _ := by congr 1; apply Finset.sum_congr rfl; intro w _; ring
        have hR : C₂ * wt x z * ∑ w ∈ Λ, wt x w * u w =
            C₂ * ∑ w ∈ Λ, wt x z * (wt x w * u w) := by
          rw [mul_assoc, Finset.mul_sum]
        rw [hL, hR]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum htri_wt) hC₂
      have hterm1 : ψ (setDist S {z}) * sem T z ≤ u z := hle z hz
      dsimp only [stepVec]
      linarith
  -- Apply `proof_core_sparse_product_and_multiscale_lift.1` with constant `phi(y) := (1 + C₂ * S_w)⁻¹`!
  let c_phi : ℝ := (1 + C₂ * S_w)⁻¹
  have hc_phi_pos : 0 < c_phi := by positivity
  have hphiw : ∀ x ∈ cls, C₂ * ∑ y ∈ Λ, c_phi * wt x y ≤ 1 := fun x _ => by
    rw [← Finset.mul_sum]
    calc C₂ * (c_phi * ∑ y ∈ Λ, wt x y)
        ≤ C₂ * (c_phi * S_w) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hrow x) hc_phi_pos.le) hC₂
      _ = (C₂ * S_w) / (1 + C₂ * S_w) := by dsimp only [c_phi]; ring
      _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hlyap := proof_core_sparse_product_and_multiscale_lift.1 (Site d) Λ cls C₂ wt
    (fun _ => c_phi) u0 hnd hmem hC₂ hwt_nn (fun _ => hc_phi_pos.le) hu0_nn hconv hphiw
  dsimp only at hlyap
  have hsum_dom : ∑ y ∈ Λ, ψ (setDist S {y}) * sem (cls.foldl (fun acc x => stepOp x acc) T₀) y ≤
      ∑ y ∈ Λ, (cls.foldl stepVec u0) y :=
    Finset.sum_le_sum fun y hy => hdom cls (fun _ h => h) T₀ u0 hu0_nn (fun _ _ => le_rfl) y hy
  have h2nd : ∑ x ∈ cls.toFinset, ∑ z ∈ Λ, wt x z * u0 z ≤ S_w * ∑ z ∈ Λ, u0 z := by
    rw [Finset.sum_comm]
    calc ∑ z ∈ Λ, ∑ x ∈ cls.toFinset, wt x z * u0 z
        = ∑ z ∈ Λ, (∑ x ∈ cls.toFinset, wt x z) * u0 z := by
          apply Finset.sum_congr rfl; intro z _; rw [Finset.sum_mul]
      _ ≤ ∑ z ∈ Λ, S_w * u0 z := by
          apply Finset.sum_le_sum; intro z _
          apply mul_le_mul_of_nonneg_right _ (hu0_nn z)
          have hsub : cls.toFinset ⊆ Λ := fun x hx => hmem x (List.mem_toFinset.mp hx)
          calc ∑ x ∈ cls.toFinset, wt x z
              ≤ ∑ x ∈ Λ, wt x z := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hwt_nn _ _
            _ = ∑ x ∈ Λ, wt z x := by
                apply Finset.sum_congr rfl; intro x _; dsimp only [wt]; rw [l1Dist_comm']
            _ ≤ S_w := hrow z
      _ = S_w * ∑ z ∈ Λ, u0 z := by rw [← Finset.mul_sum]
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hlyap
  have hfinal_u : ∑ y ∈ Λ, (cls.foldl stepVec u0) y ≤
      (1 + 2 * S_w * (1 + C₂ * S_w)) * ∑ y ∈ Λ, u0 y := by
    have hmul := mul_le_mul_of_nonneg_left hlyap (by positivity : (0 : ℝ) ≤ 1 + C₂ * S_w)
    have hinv_cancel : (1 + C₂ * S_w) * c_phi = 1 := mul_inv_cancel₀ (by positivity)
    calc ∑ y ∈ Λ, (cls.foldl stepVec u0) y
        = (1 + C₂ * S_w) * (c_phi * ∑ y ∈ Λ, (cls.foldl stepVec u0) y) := by
          rw [← mul_assoc, hinv_cancel, one_mul]
      _ ≤ (1 + C₂ * S_w) * (c_phi * ∑ y ∈ Λ, u0 y + 2 * ∑ x ∈ cls.toFinset, ∑ z ∈ Λ, wt x z * u0 z) :=
          hmul
      _ = ∑ y ∈ Λ, u0 y + 2 * (1 + C₂ * S_w) * ∑ x ∈ cls.toFinset, ∑ z ∈ Λ, wt x z * u0 z := by
          rw [mul_add, ← mul_assoc, hinv_cancel, one_mul]; ring
      _ ≤ ∑ y ∈ Λ, u0 y + 2 * (1 + C₂ * S_w) * (S_w * ∑ z ∈ Λ, u0 z) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left h2nd (by positivity))
      _ = (1 + 2 * S_w * (1 + C₂ * S_w)) * ∑ y ∈ Λ, u0 y := by ring
  exact le_trans hsum_dom hfinal_u

/-- Multi-class iteration of `abstract_single_class_lyapunov` across `classes : List (List (Site d))`. -/
private lemma abstract_multiclass_lyapunov {d : ℕ} {α_op : Type}
    (Λ S : Finset (Site d)) (hS_ne : S.Nonempty)
    (ψ w₀ : ℕ → ℝ)
    (hψ_pos : ∀ n, 1 ≤ ψ n)
    (hψ_mono : ∀ a b, a ≤ b → ψ a ≤ ψ b)
    (hψ_submul : ∀ a b, ψ (a + b) ≤ ψ a * ψ b)
    (hw₀_nn : ∀ n, 0 ≤ w₀ n)
    (C₂ S_w : ℝ) (hC₂ : 0 ≤ C₂) (hS_w : 0 < S_w)
    (hrow : ∀ x : Site d, ∑ y ∈ Λ, ψ (l1Dist x y) * w₀ (l1Dist x y) ≤ S_w)
    (sep : ℕ)
    (hconv_all : ∀ (cls : List (Site d)),
      (∀ z ∈ cls, z ∈ Λ) →
      (∀ x ∈ cls, ∀ y ∈ cls, x ≠ y → sep ≤ l1Dist x y) →
      ∀ x ∈ cls,
        ∑ x' ∈ cls.toFinset.erase x,
          C₂ * (∑ z ∈ Λ, (ψ (l1Dist x z) * w₀ (l1Dist x z)) *
            (ψ (l1Dist x' z) * w₀ (l1Dist x' z))) ≤ 1 / 2)
    (stepOp : Site d → α_op → α_op)
    (sem : α_op → Site d → ℝ)
    (hsem_nn : ∀ T y, 0 ≤ sem T y)
    (classes : List (List (Site d)))
    (hcls_ok : ∀ cls ∈ classes, cls.Nodup ∧ (∀ x ∈ cls, x ∈ Λ) ∧
      (∀ x ∈ cls, ∀ y ∈ cls, x ≠ y → sep ≤ l1Dist x y))
    (hstep : ∀ x ∈ classes.flatten, ∀ (T : α_op) (y : Site d), y ∈ Λ →
      sem (stepOp x T) y ≤ sem T y + C₂ * w₀ (l1Dist x y) * ∑ z ∈ Λ, w₀ (l1Dist x z) * sem T z)
    (T₀ : α_op) :
    ∑ y ∈ Λ, ψ (setDist S {y}) * sem (classes.flatten.foldl (fun acc x => stepOp x acc) T₀) y ≤
      (1 + 2 * S_w * (1 + C₂ * S_w)) ^ classes.length *
        ∑ y ∈ Λ, ψ (setDist S {y}) * sem T₀ y := by
  induction classes generalizing T₀ with
  | nil => simp
  | cons cls rest ih =>
    have hcls := hcls_ok cls (List.mem_cons_self ..)
    have hrest_ok : ∀ c ∈ rest, c.Nodup ∧ (∀ x ∈ c, x ∈ Λ) ∧
        (∀ x ∈ c, ∀ y ∈ c, x ≠ y → sep ≤ l1Dist x y) :=
      fun c hc => hcls_ok c (List.mem_cons_of_mem cls hc)
    have hstep_cls : ∀ x ∈ cls, ∀ (T : α_op) (y : Site d), y ∈ Λ →
        sem (stepOp x T) y ≤ sem T y + C₂ * w₀ (l1Dist x y) * ∑ z ∈ Λ, w₀ (l1Dist x z) * sem T z :=
      fun x hx => hstep x (List.mem_flatten.mpr ⟨cls, List.mem_cons_self .., hx⟩)
    have hstep_rest : ∀ x ∈ rest.flatten, ∀ (T : α_op) (y : Site d), y ∈ Λ →
        sem (stepOp x T) y ≤ sem T y + C₂ * w₀ (l1Dist x y) * ∑ z ∈ Λ, w₀ (l1Dist x z) * sem T z :=
      fun x hx => by
        obtain ⟨c, hc, hxc⟩ := List.mem_flatten.mp hx
        exact hstep x (List.mem_flatten.mpr ⟨c, List.mem_cons_of_mem cls hc, hxc⟩)
    rw [List.flatten_cons, List.foldl_append, List.length_cons, pow_succ]
    let T₁ := cls.foldl (fun acc x => stepOp x acc) T₀
    have h1 := abstract_single_class_lyapunov Λ S hS_ne ψ w₀ hψ_pos hψ_mono hψ_submul hw₀_nn
      C₂ S_w hC₂ hS_w cls hcls.1 hcls.2.1 hrow (hconv_all cls hcls.2.1 hcls.2.2)
      stepOp sem hsem_nn hstep_cls T₀
    have h2 := ih hrest_ok hstep_rest T₁
    calc ∑ y ∈ Λ, ψ (setDist S {y}) * sem (rest.flatten.foldl (fun acc x => stepOp x acc) T₁) y
        ≤ (1 + 2 * S_w * (1 + C₂ * S_w)) ^ rest.length * ∑ y ∈ Λ, ψ (setDist S {y}) * sem T₁ y := h2
      _ ≤ (1 + 2 * S_w * (1 + C₂ * S_w)) ^ rest.length *
            ((1 + 2 * S_w * (1 + C₂ * S_w)) * ∑ y ∈ Λ, ψ (setDist S {y}) * sem T₀ y) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 + 2 * S_w * (1 + C₂ * S_w)) ^ rest.length * (1 + 2 * S_w * (1 + C₂ * S_w)) *
            ∑ y ∈ Λ, ψ (setDist S {y}) * sem T₀ y := by ring

end AbstractLyapunov

section SingleStepShellCommutator

private lemma superOpHSNorm_zero' {d q : ℕ} {Λ : Finset (Site d)} :
    superOpHSNorm (0 : SuperOp d q Λ) = 0 :=
  le_antisymm (superOpHSNorm_le_of_bound _ le_rfl fun _ => by simp [hsNorm_zero])
    (superOpHSNorm_nonneg _)

private lemma superOpHSNorm_le_one_of_isDoubledUnitary' {d q : ℕ} {Λ : Finset (Site d)}
    {U : SuperOp d q Λ} (hU : IsDoubledUnitary U) : superOpHSNorm U ≤ 1 :=
  superOpHSNorm_le_of_bound _ zero_le_one fun Y => by
    rw [hsNorm_isDoubledUnitary hU Y, one_mul]

private lemma embedOp_sub' {d q : ℕ} {X Λ : Finset (Site d)} (h : X ⊆ Λ) (A B : Op d q X) :
    embedOp h (A - B) = embedOp h A - embedOp h B := by
  have h1 : A - B = A + (-1 : ℂ) • B := by simp [sub_eq_add_neg]
  rw [h1, embedOp_add, embedOp_smul]; simp [sub_eq_add_neg]

private lemma opNorm_zero' {n : Type*} [Fintype n] [DecidableEq n] :
    opNorm (0 : Matrix n n ℂ) = 0 := by
  unfold opNorm; exact norm_zero

/-- Helper: HS seminorm of a superoperator `T` extended by `0` outside `Λ`. -/
private noncomputable def superSeminorm {d q : ℕ} (Λ : Finset (Site d)) (T : SuperOp d q Λ)
    (y : Site d) : ℝ :=
  if hy : y ∈ Λ then siteCommSeminorm hy T else 0

private lemma superSeminorm_nonneg {d q : ℕ} (Λ : Finset (Site d)) (T : SuperOp d q Λ) (y : Site d) :
    0 ≤ superSeminorm Λ T y := by
  unfold superSeminorm; split_ifs with hy
  · exact siteCommSeminorm_nonneg hy T
  · exact le_rfl

private lemma superSeminorm_eq_zero_of_notMem {d q : ℕ} {S Λ : Finset (Site d)} (hS : S ⊆ Λ)
    {Φ : SuperOp d q Λ} (hΦ : SuperOpSupportedIn S hS Φ) {y : Site d} (hyS : y ∉ S) :
    superSeminorm Λ Φ y = 0 := by
  unfold superSeminorm
  split_ifs with hyΛ
  · unfold siteCommSeminorm
    have h0 : ∀ u v : Fin (4 ^ q),
        superOpHSNorm (Φ.comp (lrPauli hyΛ u v) - (lrPauli hyΛ u v).comp Φ) = 0 := fun u v => by
      have hcomm := superOp_comm_of_disjoint hS (Finset.singleton_subset_iff.mpr hyΛ)
        (Finset.disjoint_singleton_right.mpr hyS) hΦ (lrPauli_supportedIn_singleton hyΛ u v)
      rw [hcomm, sub_self, superOpHSNorm_zero']
    simp [h0]
  · rfl

private lemma superSeminorm_le_two_norm {d q : ℕ} (Λ : Finset (Site d)) (T : SuperOp d q Λ) (y : Site d) :
    superSeminorm Λ T y ≤ 2 * superOpHSNorm T := by
  unfold superSeminorm
  split_ifs with hy
  · exact siteCommSeminorm_le_two_norm hy T
  · linarith [superOpHSNorm_nonneg T]

private lemma superOpHSNorm_comp_unitary_left {d q : ℕ} {Λ : Finset (Site d)}
    {U : SuperOp d q Λ} (hU : IsDoubledUnitary U) (Φ : SuperOp d q Λ) :
    superOpHSNorm (U.comp Φ) = superOpHSNorm Φ := by
  apply le_antisymm
  · exact le_trans (superOpHSNorm_comp_le U Φ)
      (mul_le_of_le_one_left (superOpHSNorm_nonneg _) (superOpHSNorm_le_one_of_isDoubledUnitary' hU))
  · refine superOpHSNorm_le_of_bound _ (superOpHSNorm_nonneg _) fun Y => ?_
    have h1 := hsNorm_isDoubledUnitary hU (Φ Y)
    rw [← h1]
    exact hsNorm_apply_le (U.comp Φ) Y

private lemma superOpHSNorm_comp_unitary_right {d q : ℕ} {Λ : Finset (Site d)}
    {U Uinv : SuperOp d q Λ} (hU : IsDoubledUnitary U) (hUinv : IsDoubledUnitary Uinv)
    (hR : U.comp Uinv = LinearMap.id) (Φ : SuperOp d q Λ) :
    superOpHSNorm (Φ.comp U) = superOpHSNorm Φ := by
  apply le_antisymm
  · exact le_trans (superOpHSNorm_comp_le Φ U)
      (mul_le_of_le_one_right (superOpHSNorm_nonneg _) (superOpHSNorm_le_one_of_isDoubledUnitary' hU))
  · have hΦ : Φ = (Φ.comp U).comp Uinv := by rw [LinearMap.comp_assoc, hR, LinearMap.comp_id]
    calc superOpHSNorm Φ = superOpHSNorm ((Φ.comp U).comp Uinv) := by rw [← hΦ]
      _ ≤ superOpHSNorm (Φ.comp U) * superOpHSNorm Uinv := superOpHSNorm_comp_le _ _
      _ ≤ superOpHSNorm (Φ.comp U) :=
          mul_le_of_le_one_right (superOpHSNorm_nonneg _) (superOpHSNorm_le_one_of_isDoubledUnitary' hUinv)

/-- Single-step shell commutator bound for doubled unitaries `V, Vinv`. -/
private lemma doubled_single_step_seminorm {d q : ℕ} {Λ : Finset (Site d)}
    (x : Site d) (V Vinv : SuperOp d q Λ)
    (hV : IsDoubledUnitary V) (hVinv : IsDoubledUnitary Vinv)
    (hLR : V.comp Vinv = LinearMap.id) (hRL : Vinv.comp V = LinearMap.id)
    (f : ℕ → ℝ) (hf_nn : ∀ r, 0 ≤ f r) (hf_anti : ∀ a b, a ≤ b → f b ≤ f a)
    (happrox : ∀ r : ℕ, ∃ Vr : SuperOp d q Λ,
      IsDoubledUnitary Vr ∧
      SuperOpSupportedIn (ball Λ x r) (Finset.filter_subset _ _) Vr ∧
      superOpHSNorm (V - Vr) ≤ f r)
    (C₂ : ℝ) (w₀ : ℕ → ℝ) (hC₂ : 0 ≤ C₂) (hw₀_nn : ∀ n, 0 ≤ w₀ n)
    (htail : ∀ (a b N : ℕ),
      ∑ k ∈ Finset.Icc (max a b) N, (if k = 0 then (4 : ℝ) else 8 * f (k - 1)) ≤
        C₂ * w₀ a * w₀ b)
    (T : SuperOp d q Λ) (y : Site d) (hy : y ∈ Λ) :
    superSeminorm Λ (Vinv.comp (T.comp V)) y ≤
      superSeminorm Λ T y +
        C₂ * w₀ (l1Dist x y) * ∑ z ∈ Λ, w₀ (l1Dist x z) * superSeminorm Λ T z := by
  let Rmax : ℕ := Λ.sup (fun z => l1Dist x z)
  -- Choose `W_k, W_kInv` for each `k : ℕ`: `V_k` for `k ≤ Rmax`, and `V` for `Rmax < k`!
  choose Vr hVr_u hVr_s hVr_err using happrox
  have hVr_inv : ∀ k : ℕ, ∃ VrInv : SuperOp d q Λ,
      IsDoubledUnitary VrInv ∧
      SuperOpSupportedIn (ball Λ x k) (Finset.filter_subset _ _) VrInv ∧
      (Vr k).comp VrInv = LinearMap.id ∧ VrInv.comp (Vr k) = LinearMap.id := fun k =>
    exists_inv_of_isDoubledUnitary_supportedIn (Finset.filter_subset _ _) (hVr_u k) (hVr_s k)
  choose VrInv hVrInv_u hVrInv_s hVrInv_R hVrInv_L using hVr_inv
  have hVrInv_err : ∀ k : ℕ, superOpHSNorm (Vinv - VrInv k) ≤ f k := fun k => by
    have hdiff : Vinv - VrInv k = Vinv.comp ((Vr k - V).comp (VrInv k)) := by
      apply LinearMap.ext; intro M
      have h1 := LinearMap.congr_fun hRL (VrInv k M)
      have h2 := LinearMap.congr_fun (hVrInv_R k) M
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, map_sub] at h1 h2 ⊢
      rw [h2, h1]
    rw [hdiff, superOpHSNorm_comp_unitary_left hVinv,
      superOpHSNorm_comp_unitary_right (hVrInv_u k) (hVr_u k) (hVrInv_L k)]
    have hneg : Vr k - V = -(V - Vr k) := by abel
    rw [hneg, superOpHSNorm_neg]
    exact hVr_err k
  let W : ℕ → SuperOp d q Λ := fun k => if k ≤ Rmax then Vr k else V
  let WInv : ℕ → SuperOp d q Λ := fun k => if k ≤ Rmax then VrInv k else Vinv
  have hW_u : ∀ k, IsDoubledUnitary (W k) := fun k => by
    dsimp only [W]; split_ifs; exact hVr_u k; exact hV
  have hWInv_u : ∀ k, IsDoubledUnitary (WInv k) := fun k => by
    dsimp only [WInv]; split_ifs; exact hVrInv_u k; exact hVinv
  have hW_R : ∀ k, (W k).comp (WInv k) = LinearMap.id := fun k => by
    dsimp only [W, WInv]; split_ifs; exact hVrInv_R k; exact hLR
  have hW_s : ∀ k, SuperOpSupportedIn (ball Λ x k) (Finset.filter_subset _ _) (W k) := fun k => by
    dsimp only [W]; split_ifs with hk
    · exact hVr_s k
    · have hball_eq : ball Λ x k = Λ := by
        ext z; simp only [ball, Finset.mem_filter, and_iff_left_iff_imp]
        intro hz
        have hle : l1Dist x z ≤ Rmax := Finset.le_sup (f := fun w => l1Dist x w) hz
        omega
      -- Every `SuperOp d q Λ` is supported on `Λ`!
      have hΛ : SuperOpSupportedIn Λ (Finset.Subset.refl Λ) V := by
        refine ⟨V, fun A B => ?_⟩
        have hBsc : embedOp (Finset.sdiff_subset (s := Λ) (t := Λ)) B =
            (B (fun w => absurd (Finset.mem_sdiff.mp w.2).1 (Finset.mem_sdiff.mp w.2).2)
               (fun w => absurd (Finset.mem_sdiff.mp w.2).1 (Finset.mem_sdiff.mp w.2).2)) • (1 : Op d q Λ) := by
          ext i j
          simp only [embedOp, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          by_cases hij : i = j
          · subst hij; rw [ite_eq_left_iff.mpr fun h => absurd (fun _ _ => rfl) h,
              ite_eq_left_iff.mpr fun h => absurd rfl h, mul_one]
            congr 1 <;> funext w <;> exact absurd (Finset.mem_sdiff.mp w.2).1 (Finset.mem_sdiff.mp w.2).2
          · rw [ite_eq_right_iff.mpr fun h => absurd h hij, mul_zero]
            have hnot : ¬ ∀ w : Λ, w.1 ∉ Λ \ Λ → i w = j w := fun h => hij (funext fun w => h w (by simp))
            rw [ite_eq_right_iff.mpr fun h => absurd h hnot]
        have hAeq : ∀ M : Op d q Λ, embedOp (Finset.Subset.refl Λ) M = M := fun M => by
          ext i j; simp [embedOp]
        rw [hAeq A, hAeq (V A), hBsc, Matrix.mul_smul, Matrix.mul_one, map_smul, Matrix.mul_smul, Matrix.mul_one]
      exact superOpSupportedIn_congr (Finset.Subset.refl Λ) (Finset.filter_subset _ _) hball_eq.symm hΛ
  have hWInv_s : ∀ k, SuperOpSupportedIn (ball Λ x k) (Finset.filter_subset _ _) (WInv k) := fun k => by
    dsimp only [WInv]; split_ifs with hk
    · exact hVrInv_s k
    · have hball_eq : ball Λ x k = Λ := by
        ext z; simp only [ball, Finset.mem_filter, and_iff_left_iff_imp]
        intro hz; have hle : l1Dist x z ≤ Rmax := Finset.le_sup (f := fun w => l1Dist x w) hz; omega
      have hΛ : SuperOpSupportedIn Λ (Finset.Subset.refl Λ) Vinv := by
        refine ⟨Vinv, fun A B => ?_⟩
        have hBsc : embedOp (Finset.sdiff_subset (s := Λ) (t := Λ)) B =
            (B (fun w => absurd (Finset.mem_sdiff.mp w.2).1 (Finset.mem_sdiff.mp w.2).2)
               (fun w => absurd (Finset.mem_sdiff.mp w.2).1 (Finset.mem_sdiff.mp w.2).2)) • (1 : Op d q Λ) := by
          ext i j
          simp only [embedOp, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          by_cases hij : i = j
          · subst hij; rw [ite_eq_left_iff.mpr fun h => absurd (fun _ _ => rfl) h,
              ite_eq_left_iff.mpr fun h => absurd rfl h, mul_one]
            congr 1 <;> funext w <;> exact absurd (Finset.mem_sdiff.mp w.2).1 (Finset.mem_sdiff.mp w.2).2
          · rw [ite_eq_right_iff.mpr fun h => absurd h hij, mul_zero]
            have hnot : ¬ ∀ w : Λ, w.1 ∉ Λ \ Λ → i w = j w := fun h => hij (funext fun w => h w (by simp))
            rw [ite_eq_right_iff.mpr fun h => absurd h hnot]
        have hAeq : ∀ M : Op d q Λ, embedOp (Finset.Subset.refl Λ) M = M := fun M => by
          ext i j; simp [embedOp]
        rw [hAeq A, hAeq (Vinv A), hBsc, Matrix.mul_smul, Matrix.mul_one, map_smul, Matrix.mul_smul, Matrix.mul_one]
      exact superOpSupportedIn_congr (Finset.Subset.refl Λ) (Finset.filter_subset _ _) hball_eq.symm hΛ
  have hW_err : ∀ k, superOpHSNorm (V - W k) ≤ f k := fun k => by
    dsimp only [W]; split_ifs
    · exact hVr_err k
    · rw [sub_self, superOpHSNorm_zero']; exact hf_nn k
  have hWInv_err : ∀ k, superOpHSNorm (Vinv - WInv k) ≤ f k := fun k => by
    dsimp only [WInv]; split_ifs
    · exact hVrInv_err k
    · rw [sub_self, superOpHSNorm_zero']; exact hf_nn k
  -- Bound commutator with each `P := lrPauli hy u v`!
  have hper_uv : ∀ u v : Fin (4 ^ q),
      superOpHSNorm ((Vinv.comp (T.comp V)).comp (lrPauli hy u v) -
          (lrPauli hy u v).comp (Vinv.comp (T.comp V))) ≤
        superOpHSNorm (T.comp (lrPauli hy u v) - (lrPauli hy u v).comp T) +
        C₂ * w₀ (l1Dist x y) * ∑ z ∈ Λ, w₀ (l1Dist x z) * superSeminorm Λ T z := by
    intro u v
    let P := lrPauli hy u v
    let Q := V.comp (P.comp Vinv)
    have hconj_eq : (Vinv.comp (T.comp V)).comp P - P.comp (Vinv.comp (T.comp V)) =
        Vinv.comp ((T.comp Q - Q.comp T).comp V) := by
      apply LinearMap.ext; intro X
      have h4 := LinearMap.congr_fun hRL X
      have h5 := LinearMap.congr_fun hRL (P (Vinv (T (V X))))
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, map_sub, Q] at h4 h5 ⊢
      rw [h4, h5]
    rw [hconj_eq, superOpHSNorm_comp_unitary_left hVinv,
      superOpHSNorm_comp_unitary_right hV hVinv hLR]
    -- Shell telescoping of `Q - P`
    let Qk : ℕ → SuperOp d q Λ := fun k => (W k).comp (P.comp (WInv k)) - P
    let Δ : ℕ → SuperOp d q Λ := fun k => if k = 0 then Qk 0 else Qk k - Qk (k - 1)
    let m : ℕ := l1Dist x y
    have hm_le : m ≤ Rmax := Finset.le_sup (f := fun z => l1Dist x z) hy
    have hQk_zero : ∀ k, k < m → Qk k = 0 := fun k hk => by
      have hdisj : Disjoint (ball Λ x k) ({y} : Finset (Site d)) := by
        rw [Finset.disjoint_singleton_right]
        intro hmem; have := (Finset.mem_filter.mp hmem).2; omega
      have hcomm := superOp_comm_of_disjoint (Finset.filter_subset _ _)
        (Finset.singleton_subset_iff.mpr hy) hdisj (hW_s k) (lrPauli_supportedIn_singleton hy u v)
      dsimp only [Qk]
      rw [← LinearMap.comp_assoc, hcomm, LinearMap.comp_assoc, hW_R k, LinearMap.comp_id, sub_self]
    have hQ_end : Qk (Rmax + 1) = Q - P := by
      dsimp only [Qk, W, WInv, Q]
      have hgt : ¬ (Rmax + 1 ≤ Rmax) := by omega
      simp [hgt]
    have htele : Q - P = ∑ k ∈ Finset.Icc m (Rmax + 1), Δ k := by
      rw [← hQ_end]
      have hgen : ∀ n : ℕ, m ≤ n → ∑ k ∈ Finset.Icc m n, Δ k = Qk n := by
        intro n
        induction n with
        | zero =>
          intro h0; have hm0 : m = 0 := Nat.eq_zero_of_le_zero h0
          rw [hm0]; simp [Δ]
        | succ n ih =>
          intro hmn
          rcases eq_or_lt_of_le hmn with heq | hlt
          · rw [← heq]
            simp only [Finset.Icc_self, Finset.sum_singleton, Δ]
            split_ifs with h0
            · omega
            · rw [hQk_zero (m - 1) (by omega), sub_zero]
          · have hle : m ≤ n := Nat.lt_succ_iff.mp hlt
            have hIcc : Finset.Icc m (n + 1) = insert (n + 1) (Finset.Icc m n) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot : n + 1 ∉ Finset.Icc m n := by simp
            rw [hIcc, Finset.sum_insert hnot, ih hle]
            dsimp only [Δ]
            rw [ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero n)), Nat.add_sub_cancel]
            abel
      exact (hgen (Rmax + 1) (by omega)).symm
    -- Bound each shell commutator `superOpHSNorm (T.comp (Δ k) - (Δ k).comp T)`
    have hshell_comm : ∀ k ∈ Finset.Icc m (Rmax + 1),
        superOpHSNorm (T.comp (Δ k) - (Δ k).comp T) ≤
          (if k = 0 then (4 : ℝ) else 8 * f (k - 1)) *
            ∑ z ∈ ball Λ x k, superSeminorm Λ T z := by
      intro k hk
      have hmk : m ≤ k := (Finset.mem_Icc.mp hk).1
      -- `Δ k` is supported on `ball Λ x k`!
      have hΔ_supp : SuperOpSupportedIn (ball Λ x k) (Finset.filter_subset _ _) (Δ k) := by
        have hy_ball : ({y} : Finset (Site d)) ⊆ ball Λ x k :=
          Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hy, hmk⟩)
        have hB : ball Λ x k ⊆ Λ := Finset.filter_subset _ _
        change SuperOpSupportedIn (ball Λ x k) hB (Δ k)
        have hP_ball : SuperOpSupportedIn (ball Λ x k) hB P :=
          superOpSupportedIn_mono (Finset.singleton_subset_iff.mpr hy)
            hB hy_ball (lrPauli_supportedIn_singleton hy u v)
        have hQk_s : ∀ j, j ≤ k → SuperOpSupportedIn (ball Λ x k) hB (Qk j) := by
          intro j hjk
          have hsub : ball Λ x j ⊆ ball Λ x k := fun z hz =>
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, le_trans (Finset.mem_filter.mp hz).2 hjk⟩
          have hWj := superOpSupportedIn_mono (Finset.filter_subset _ _) hB hsub (hW_s j)
          have hWji := superOpSupportedIn_mono (Finset.filter_subset _ _) hB hsub (hWInv_s j)
          have hcomp : ∀ (A B : SuperOp d q Λ),
              SuperOpSupportedIn (ball Λ x k) hB A →
              SuperOpSupportedIn (ball Λ x k) hB B →
              SuperOpSupportedIn (ball Λ x k) hB (A.comp B) := by
            intro A B ⟨A₀, hA₀⟩ ⟨B₀, hB₀⟩
            exact ⟨A₀.comp B₀, fun X Y => by simp [LinearMap.comp_apply, hB₀, hA₀]⟩
          have hsub_s : ∀ (A B : SuperOp d q Λ),
              SuperOpSupportedIn (ball Λ x k) hB A →
              SuperOpSupportedIn (ball Λ x k) hB B →
              SuperOpSupportedIn (ball Λ x k) hB (A - B) := by
            intro A B ⟨A₀, hA₀⟩ ⟨B₀, hB₀⟩
            exact ⟨A₀ - B₀, fun X Y => by
              rw [LinearMap.sub_apply, LinearMap.sub_apply, hA₀, hB₀, embedOp_sub' hB, Matrix.sub_mul]⟩
          exact hsub_s _ _ (hcomp _ _ hWj (hcomp _ _ hP_ball hWji)) hP_ball
        dsimp only [Δ]; split_ifs
        · exact hQk_s 0 (Nat.zero_le k)
        · have ⟨A₀, hA₀⟩ := hQk_s k le_rfl
          have ⟨B₀, hB₀⟩ := hQk_s (k - 1) (Nat.sub_le k 1)
          exact ⟨A₀ - B₀, fun X Y => by
            change (Qk k) (embedOp hB X * embedOp Finset.sdiff_subset Y) -
              (Qk (k - 1)) (embedOp hB X * embedOp Finset.sdiff_subset Y) =
              embedOp hB (A₀ X - B₀ X) * embedOp Finset.sdiff_subset Y
            rw [hA₀, hB₀, embedOp_sub' hB, Matrix.sub_mul]⟩
      -- Norm of `Δ k`:
      have hΔ_norm : superOpHSNorm (Δ k) ≤ if k = 0 then (2 : ℝ) else 4 * f (k - 1) := by
        dsimp only [Δ]; split_ifs with hk0
        · dsimp only [Qk]
          calc superOpHSNorm ((W 0).comp (P.comp (WInv 0)) - P)
              ≤ superOpHSNorm ((W 0).comp (P.comp (WInv 0))) + superOpHSNorm P := superOpHSNorm_sub_le _ _
            _ ≤ 1 + 1 := by
                have hP1 := superOpHSNorm_le_one_of_isDoubledUnitary' (lrPauli_isDoubledUnitary hy u v)
                have h1 : superOpHSNorm ((W 0).comp (P.comp (WInv 0))) ≤ 1 := by
                  rw [superOpHSNorm_comp_unitary_left (hW_u 0)]
                  exact le_trans (superOpHSNorm_comp_le P (WInv 0))
                    (mul_le_one₀ hP1 (superOpHSNorm_nonneg _) (superOpHSNorm_le_one_of_isDoubledUnitary' (hWInv_u 0)))
                exact add_le_add h1 hP1
            _ = 2 := by norm_num
        · have hdiff_eq : Qk k - Qk (k - 1) =
              (W k - W (k - 1)).comp (P.comp (WInv k)) +
              (W (k - 1)).comp (P.comp (WInv k - WInv (k - 1))) := by
            apply LinearMap.ext; intro X
            dsimp only [Qk]
            simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub]
            abel
          rw [hdiff_eq]
          have hP1 := superOpHSNorm_le_one_of_isDoubledUnitary' (lrPauli_isDoubledUnitary hy u v)
          have hW_diff : superOpHSNorm (W k - W (k - 1)) ≤ 2 * f (k - 1) := by
            have htri : W k - W (k - 1) = (V - W (k - 1)) - (V - W k) := by abel
            rw [htri]
            calc superOpHSNorm _ ≤ superOpHSNorm (V - W (k - 1)) + superOpHSNorm (V - W k) :=
                  superOpHSNorm_sub_le _ _
              _ ≤ f (k - 1) + f k := add_le_add (hW_err (k - 1)) (hW_err k)
              _ ≤ f (k - 1) + f (k - 1) := add_le_add le_rfl (hf_anti (k - 1) k (Nat.sub_le k 1))
              _ = 2 * f (k - 1) := by ring
          have hWInv_diff : superOpHSNorm (WInv k - WInv (k - 1)) ≤ 2 * f (k - 1) := by
            have htri : WInv k - WInv (k - 1) = (Vinv - WInv (k - 1)) - (Vinv - WInv k) := by abel
            rw [htri]
            calc superOpHSNorm _ ≤ superOpHSNorm (Vinv - WInv (k - 1)) + superOpHSNorm (Vinv - WInv k) :=
                  superOpHSNorm_sub_le _ _
              _ ≤ f (k - 1) + f k := add_le_add (hWInv_err (k - 1)) (hWInv_err k)
              _ ≤ f (k - 1) + f (k - 1) := add_le_add le_rfl (hf_anti (k - 1) k (Nat.sub_le k 1))
              _ = 2 * f (k - 1) := by ring
          have ht1 : superOpHSNorm ((W k - W (k - 1)).comp (P.comp (WInv k))) ≤ 2 * f (k - 1) := by
            have hPW : superOpHSNorm (P.comp (WInv k)) ≤ 1 :=
              le_trans (superOpHSNorm_comp_le P (WInv k))
                (mul_le_one₀ hP1 (superOpHSNorm_nonneg _)
                  (superOpHSNorm_le_one_of_isDoubledUnitary' (hWInv_u k)))
            exact le_trans (superOpHSNorm_comp_le _ _)
              (le_trans (mul_le_of_le_one_right (superOpHSNorm_nonneg _) hPW) hW_diff)
          have ht2 : superOpHSNorm ((W (k - 1)).comp (P.comp (WInv k - WInv (k - 1)))) ≤
              2 * f (k - 1) := by
            rw [superOpHSNorm_comp_unitary_left (hW_u (k - 1))]
            exact le_trans (superOpHSNorm_comp_le P _)
              (le_trans (mul_le_of_le_one_left (superOpHSNorm_nonneg _) hP1) hWInv_diff)
          calc superOpHSNorm _ ≤ superOpHSNorm _ + superOpHSNorm _ := superOpHSNorm_add_le _ _
            _ ≤ 2 * f (k - 1) + 2 * f (k - 1) := add_le_add ht1 ht2
            _ = 4 * f (k - 1) := by ring
      -- Twirl `T` onto `Λ \ ball Λ x k`!
      obtain ⟨T_out, hTout_supp, hTout_err⟩ :=
        exists_superOp_supportedIn_with_seminorm_bound (S := Λ \ ball Λ x k) Finset.sdiff_subset T
      have hcomm_out := superOp_comm_of_disjoint Finset.sdiff_subset (Finset.filter_subset _ _)
        Finset.sdiff_disjoint hTout_supp hΔ_supp
      have hdiff_c : T.comp (Δ k) - (Δ k).comp T =
          (T - T_out).comp (Δ k) - (Δ k).comp (T - T_out) := by
        apply LinearMap.ext; intro X
        have hc := LinearMap.congr_fun hcomm_out X
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub] at hc ⊢
        rw [hc]; abel
      have hsum_ball : ∑ z ∈ (Λ \ (Λ \ ball Λ x k)).attach,
            siteCommSeminorm (Finset.sdiff_subset z.2) T =
          ∑ z ∈ ball Λ x k, superSeminorm Λ T z := by
        have hset : Λ \ (Λ \ ball Λ x k) = ball Λ x k := by
          ext z; simp only [Finset.mem_sdiff, ball, Finset.mem_filter]
          tauto
        have h1 : ∑ z ∈ (Λ \ (Λ \ ball Λ x k)).attach,
              siteCommSeminorm (Finset.sdiff_subset z.2) T =
            ∑ z ∈ Λ \ (Λ \ ball Λ x k), superSeminorm Λ T z := by
          rw [← Finset.sum_attach (s := Λ \ (Λ \ ball Λ x k)) (f := superSeminorm Λ T)]
          apply Finset.sum_congr rfl; intro z _
          have hzΛ : z.1 ∈ Λ := Finset.sdiff_subset z.2
          simp only [superSeminorm, hzΛ, ↓reduceDIte]
        rw [h1, hset]
      rw [hsum_ball] at hTout_err
      calc superOpHSNorm (T.comp (Δ k) - (Δ k).comp T)
          = superOpHSNorm ((T - T_out).comp (Δ k) - (Δ k).comp (T - T_out)) := by rw [hdiff_c]
        _ ≤ superOpHSNorm ((T - T_out).comp (Δ k)) + superOpHSNorm ((Δ k).comp (T - T_out)) :=
            superOpHSNorm_sub_le _ _
        _ ≤ superOpHSNorm (T - T_out) * superOpHSNorm (Δ k) +
            superOpHSNorm (Δ k) * superOpHSNorm (T - T_out) :=
            add_le_add (superOpHSNorm_comp_le _ _) (superOpHSNorm_comp_le _ _)
        _ = 2 * superOpHSNorm (Δ k) * superOpHSNorm (T - T_out) := by ring
        _ ≤ 2 * (if k = 0 then (2 : ℝ) else 4 * f (k - 1)) * ∑ z ∈ ball Λ x k, superSeminorm Λ T z := by
            have hsum_nn : 0 ≤ ∑ z ∈ ball Λ x k, superSeminorm Λ T z :=
              Finset.sum_nonneg fun z _ => superSeminorm_nonneg Λ T z
            have hΔ_nn : 0 ≤ (if k = 0 then (2 : ℝ) else 4 * f (k - 1)) := by
              split_ifs; norm_num; exact mul_nonneg (by norm_num) (hf_nn _)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hΔ_norm zero_le_two) hTout_err
              (superOpHSNorm_nonneg _) (mul_nonneg zero_le_two hΔ_nn)
        _ = (if k = 0 then (4 : ℝ) else 8 * f (k - 1)) * ∑ z ∈ ball Λ x k, superSeminorm Λ T z := by
            split_ifs <;> ring
    -- Combine `P` + `∑ Δ k`!
    have hsplit_Q : T.comp Q - Q.comp T =
        (T.comp P - P.comp T) + ∑ k ∈ Finset.Icc m (Rmax + 1), (T.comp (Δ k) - (Δ k).comp T) := by
      have hQ : Q = P + ∑ k ∈ Finset.Icc m (Rmax + 1), Δ k := by rw [← htele]; abel
      apply LinearMap.ext; intro X
      rw [hQ]
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
        map_add, map_sum, Finset.sum_sub_distrib]
      abel
    have hnorm_sum : ∀ (s : Finset ℕ) (g : ℕ → SuperOp d q Λ),
        superOpHSNorm (∑ k ∈ s, g k) ≤ ∑ k ∈ s, superOpHSNorm (g k) := by
      intro s g; induction s using Finset.induction_on with
      | empty => simp [superOpHSNorm_zero']
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact le_trans (superOpHSNorm_add_le _ _) (add_le_add le_rfl ih)
    have hswap : ∑ k ∈ Finset.Icc m (Rmax + 1),
          (if k = 0 then (4 : ℝ) else 8 * f (k - 1)) * ∑ z ∈ ball Λ x k, superSeminorm Λ T z =
        ∑ z ∈ Λ, (∑ k ∈ Finset.Icc (max m (l1Dist x z)) (Rmax + 1),
          if k = 0 then (4 : ℝ) else 8 * f (k - 1)) * superSeminorm Λ T z := by
      have hrew_ball : ∀ k ∈ Finset.Icc m (Rmax + 1),
          (if k = 0 then (4 : ℝ) else 8 * f (k - 1)) * ∑ z ∈ ball Λ x k, superSeminorm Λ T z =
          ∑ z ∈ Λ, if l1Dist x z ≤ k then
            (if k = 0 then (4 : ℝ) else 8 * f (k - 1)) * superSeminorm Λ T z else 0 := by
        intro k _
        rw [Finset.mul_sum, show ball Λ x k = Λ.filter (fun z => l1Dist x z ≤ k) from rfl,
          Finset.sum_filter]
      rw [Finset.sum_congr rfl hrew_ball, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro z hz
      rw [Finset.sum_mul, ← Finset.sum_filter]
      congr 1; ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, max_le_iff]
      tauto
    have htail_sum : ∑ z ∈ Λ, (∑ k ∈ Finset.Icc (max m (l1Dist x z)) (Rmax + 1),
          if k = 0 then (4 : ℝ) else 8 * f (k - 1)) * superSeminorm Λ T z ≤
        C₂ * w₀ (l1Dist x y) * ∑ z ∈ Λ, w₀ (l1Dist x z) * superSeminorm Λ T z := by
      calc _ ≤ ∑ z ∈ Λ, (C₂ * w₀ m * w₀ (l1Dist x z)) * superSeminorm Λ T z :=
            Finset.sum_le_sum fun z _ =>
              mul_le_mul_of_nonneg_right (htail m (l1Dist x z) (Rmax + 1)) (superSeminorm_nonneg Λ T z)
        _ = C₂ * w₀ (l1Dist x y) * ∑ z ∈ Λ, w₀ (l1Dist x z) * superSeminorm Λ T z := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; dsimp only [m]; ring
    calc superOpHSNorm (T.comp Q - Q.comp T)
        ≤ superOpHSNorm (T.comp P - P.comp T) +
            superOpHSNorm (∑ k ∈ Finset.Icc m (Rmax + 1), (T.comp (Δ k) - (Δ k).comp T)) := by
          rw [hsplit_Q]; exact superOpHSNorm_add_le _ _
      _ ≤ superOpHSNorm (T.comp P - P.comp T) +
            ∑ k ∈ Finset.Icc m (Rmax + 1), superOpHSNorm (T.comp (Δ k) - (Δ k).comp T) :=
          add_le_add le_rfl (hnorm_sum _ _)
      _ ≤ superOpHSNorm (T.comp P - P.comp T) +
            ∑ k ∈ Finset.Icc m (Rmax + 1),
              (if k = 0 then (4 : ℝ) else 8 * f (k - 1)) * ∑ z ∈ ball Λ x k, superSeminorm Λ T z :=
          add_le_add le_rfl (Finset.sum_le_sum hshell_comm)
      _ ≤ superOpHSNorm (T.comp P - P.comp T) +
            C₂ * w₀ (l1Dist x y) * ∑ z ∈ Λ, w₀ (l1Dist x z) * superSeminorm Λ T z := by
          rw [hswap]; exact add_le_add le_rfl htail_sum
  -- Average `hper_uv` over `u, v : Fin (4^q)`!
  have hL_eq : superSeminorm Λ (Vinv.comp (T.comp V)) y = siteCommSeminorm hy (Vinv.comp (T.comp V)) := by
    simp only [superSeminorm, hy, ↓reduceDIte]
  have hR_eq : superSeminorm Λ T y = siteCommSeminorm hy T := by
    simp only [superSeminorm, hy, ↓reduceDIte]
  rw [hL_eq, hR_eq]
  unfold siteCommSeminorm
  have havg : (((4 : ℝ) ^ q) ^ 2)⁻¹ * ∑ u : Fin (4 ^ q), ∑ v : Fin (4 ^ q),
      superOpHSNorm ((Vinv.comp (T.comp V)).comp (lrPauli hy u v) -
        (lrPauli hy u v).comp (Vinv.comp (T.comp V))) ≤
      (((4 : ℝ) ^ q) ^ 2)⁻¹ * ∑ u : Fin (4 ^ q), ∑ v : Fin (4 ^ q),
        (superOpHSNorm (T.comp (lrPauli hy u v) - (lrPauli hy u v).comp T) +
          C₂ * w₀ (l1Dist x y) * ∑ z ∈ Λ, w₀ (l1Dist x z) * superSeminorm Λ T z) :=
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hper_uv u v) (by positivity)
  have h4pos : (0 : ℝ) < ((4 : ℝ) ^ q) ^ 2 := by positivity
  have hrew : (((4 : ℝ) ^ q) ^ 2)⁻¹ * ∑ u : Fin (4 ^ q), ∑ v : Fin (4 ^ q),
      (superOpHSNorm (T.comp (lrPauli hy u v) - (lrPauli hy u v).comp T) +
        C₂ * w₀ (l1Dist x y) * ∑ z ∈ Λ, w₀ (l1Dist x z) * superSeminorm Λ T z) =
      (((4 : ℝ) ^ q) ^ 2)⁻¹ * ∑ u : Fin (4 ^ q), ∑ v : Fin (4 ^ q),
        superOpHSNorm (T.comp (lrPauli hy u v) - (lrPauli hy u v).comp T) +
      C₂ * w₀ (l1Dist x y) * ∑ z ∈ Λ, w₀ (l1Dist x z) * superSeminorm Λ T z := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_add]
    congr 1
    push_cast; field_simp [h4pos.ne']
  rwa [hrew] at havg

/-- Physical operator site commutator seminorm extended by `0` outside `Λ`. -/
private noncomputable def opSeminorm {d q : ℕ} (Λ : Finset (Site d)) (A : Op d q Λ)
    (y : Site d) : ℝ :=
  if hy : y ∈ Λ then
    ((4 : ℝ) ^ q)⁻¹ * ∑ u : Fin (4 ^ q), opNorm (A * onSitePauli hy u - onSitePauli hy u * A)
  else 0

private lemma opSeminorm_nonneg {d q : ℕ} (Λ : Finset (Site d)) (A : Op d q Λ) (y : Site d) :
    0 ≤ opSeminorm Λ A y := by
  unfold opSeminorm; split_ifs with hy
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => opNorm_nonneg _)
  · exact le_rfl

private lemma opSeminorm_eq_zero_of_notMem {d q : ℕ} {S Λ : Finset (Site d)} (hS : S ⊆ Λ)
    (O : Op d q S) {y : Site d} (hyS : y ∉ S) :
    opSeminorm Λ (embedOp hS O) y = 0 := by
  unfold opSeminorm; split_ifs with hyΛ
  · have h0 : ∀ u : Fin (4 ^ q),
        opNorm (embedOp hS O * onSitePauli hyΛ u - onSitePauli hyΛ u * embedOp hS O) = 0 := fun u => by
      rw [onSitePauli_eq_embedOp hyΛ u]
      have hcomm := embedOp_comm_of_disjoint hS (Finset.singleton_subset_iff.mpr hyΛ)
        (Finset.disjoint_singleton_right.mpr hyS) O (pauliAtSingleton y u)
      rw [hcomm, sub_self, opNorm_zero']
    simp [h0]
  · rfl

private lemma opSeminorm_le_two_norm {d q : ℕ} (Λ : Finset (Site d)) (A : Op d q Λ) (y : Site d) :
    opSeminorm Λ A y ≤ 2 * opNorm A := by
  unfold opSeminorm; split_ifs with hy
  · have hterm : ∀ u : Fin (4 ^ q),
        opNorm (A * onSitePauli hy u - onSitePauli hy u * A) ≤ 2 * opNorm A := fun u => by
      have hu := opNorm_le_one_of_isUnitaryMat (onSitePauli_isUnitaryMat hy u)
      calc opNorm _ ≤ opNorm (A * onSitePauli hy u) + opNorm (onSitePauli hy u * A) := opNorm_sub_le _ _
        _ ≤ opNorm A * opNorm (onSitePauli hy u) + opNorm (onSitePauli hy u) * opNorm A :=
            add_le_add (opNorm_mul_le _ _) (opNorm_mul_le _ _)
        _ ≤ opNorm A * 1 + 1 * opNorm A :=
            add_le_add (mul_le_mul_of_nonneg_left hu (opNorm_nonneg _))
              (mul_le_mul_of_nonneg_right hu (opNorm_nonneg _))
        _ = 2 * opNorm A := by ring
    have hsum : ∑ u : Fin (4 ^ q), opNorm (A * onSitePauli hy u - onSitePauli hy u * A) ≤
        ((4 : ℝ) ^ q) * (2 * opNorm A) := by
      calc _ ≤ ∑ _u : Fin (4 ^ q), (2 * opNorm A) := Finset.sum_le_sum fun u _ => hterm u
        _ = ((4 : ℝ) ^ q) * (2 * opNorm A) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    have h4 : (0 : ℝ) < (4 : ℝ) ^ q := by positivity
    calc ((4 : ℝ) ^ q)⁻¹ * _ ≤ ((4 : ℝ) ^ q)⁻¹ * (((4 : ℝ) ^ q) * (2 * opNorm A)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 2 * opNorm A := by field_simp [h4.ne']
  · linarith [opNorm_nonneg A]

/-- Single-step shell commutator bound for physical unitaries `W`. -/
private lemma physical_single_step_seminorm {d q : ℕ} {Λ : Finset (Site d)}
    (x : Site d) (W : Op d q Λ) (hW : IsUnitaryMat W)
    (f : ℕ → ℝ) (hf_nn : ∀ r, 0 ≤ f r) (hf_anti : ∀ a b, a ≤ b → f b ≤ f a)
    (happrox : ∀ r : ℕ, ∃ Wr : Op d q (ball Λ x r),
      IsUnitaryMat Wr ∧ opNorm (W - embedOp (Finset.filter_subset _ _) Wr) ≤ f r)
    (C₂ : ℝ) (w₀ : ℕ → ℝ) (hC₂ : 0 ≤ C₂) (hw₀_nn : ∀ n, 0 ≤ w₀ n)
    (htail : ∀ (a b N : ℕ),
      ∑ k ∈ Finset.Icc (max a b) N, (if k = 0 then (4 : ℝ) else 8 * f (k - 1)) ≤
        C₂ * w₀ a * w₀ b)
    (A : Op d q Λ) (y : Site d) (hy : y ∈ Λ) :
    opSeminorm Λ (Wᴴ * A * W) y ≤
      opSeminorm Λ A y +
        C₂ * w₀ (l1Dist x y) * ∑ z ∈ Λ, w₀ (l1Dist x z) * opSeminorm Λ A z := by
  let Rmax : ℕ := Λ.sup (fun z => l1Dist x z)
  choose Wr hWr_u hWr_err using happrox
  have hball_Λ : ∀ k, Rmax < k → ball Λ x k = Λ := fun k hk => by
    ext z; simp only [ball, Finset.mem_filter, and_iff_left_iff_imp]
    intro hz; have hle : l1Dist x z ≤ Rmax := Finset.le_sup (f := fun w => l1Dist x w) hz; omega
  let Wloc : ∀ k : ℕ, Op d q (ball Λ x k) := fun k =>
    if hk : k ≤ Rmax then Wr k
    else cast (congrArg (Op d q) (hball_Λ k (Nat.lt_of_not_ge hk)).symm) W
  have hWloc_emb : ∀ k, embedOp (Finset.filter_subset _ _) (Wloc k) =
      if k ≤ Rmax then embedOp (Finset.filter_subset _ _) (Wr k) else W := fun k => by
    dsimp only [Wloc]; split_ifs with hk
    · rfl
    · have heq := hball_Λ k (Nat.lt_of_not_ge hk)
      have hgen : ∀ (B : Finset (Site d)) (hB : B ⊆ Λ) (heq : B = Λ),
          embedOp hB (cast (congrArg (Op d q) heq.symm) W) = W := by
        rintro B hB rfl; ext i j; simp [embedOp]
      exact hgen (ball Λ x k) (Finset.filter_subset _ _) heq
  have hWloc_u : ∀ k, IsUnitaryMat (Wloc k) := fun k => by
    dsimp only [Wloc]; split_ifs with hk
    · exact hWr_u k
    · have heq := hball_Λ k (Nat.lt_of_not_ge hk)
      have hgen : ∀ (B : Finset (Site d)) (heq : B = Λ),
          IsUnitaryMat (cast (congrArg (Op d q) heq.symm) W) := by
        rintro B rfl; exact hW
      exact hgen (ball Λ x k) heq
  have hWloc_err : ∀ k, opNorm (W - embedOp (Finset.filter_subset _ _) (Wloc k)) ≤ f k := fun k => by
    rw [hWloc_emb k]; split_ifs
    · exact hWr_err k
    · rw [sub_self, opNorm_zero']; exact hf_nn k
  have hper_u : ∀ u : Fin (4 ^ q),
      opNorm ((Wᴴ * A * W) * onSitePauli hy u - onSitePauli hy u * (Wᴴ * A * W)) ≤
        opNorm (A * onSitePauli hy u - onSitePauli hy u * A) +
        C₂ * w₀ (l1Dist x y) * ∑ z ∈ Λ, w₀ (l1Dist x z) * opSeminorm Λ A z := by
    intro u
    let P := onSitePauli hy u
    let Q := W * P * Wᴴ
    have hconj_eq : (Wᴴ * A * W) * P - P * (Wᴴ * A * W) = Wᴴ * (A * Q - Q * A) * W := by
      dsimp only [Q]
      have hWW : W * Wᴴ = 1 := hW.2
      have hW'W : Wᴴ * W = 1 := hW.1
      calc (Wᴴ * A * W) * P - P * (Wᴴ * A * W)
          = Wᴴ * A * W * P * (Wᴴ * W) - (Wᴴ * W) * P * Wᴴ * A * W := by
            rw [hW'W]; simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
        _ = Wᴴ * (A * (W * P * Wᴴ) - (W * P * Wᴴ) * A) * W := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [hconj_eq]
    have hnorm_conj : opNorm (Wᴴ * (A * Q - Q * A) * W) ≤ opNorm (A * Q - Q * A) := by
      have hW1 := opNorm_le_one_of_isUnitaryMat hW
      have hWh1 : opNorm Wᴴ ≤ 1 := by rw [opNorm_conjTranspose]; exact hW1
      calc opNorm _ ≤ opNorm (Wᴴ * (A * Q - Q * A)) * opNorm W := opNorm_mul_le _ _
        _ ≤ (opNorm Wᴴ * opNorm (A * Q - Q * A)) * opNorm W :=
            mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _)
        _ ≤ (1 * opNorm (A * Q - Q * A)) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hWh1 (opNorm_nonneg _)) hW1 (opNorm_nonneg _)
              (mul_nonneg zero_le_one (opNorm_nonneg _))
        _ = opNorm (A * Q - Q * A) := by ring
    refine le_trans hnorm_conj ?_
    let m : ℕ := l1Dist x y
    have hm_le : m ≤ Rmax := Finset.le_sup (f := fun z => l1Dist x z) hy
    let Qk : ℕ → Op d q Λ := fun k =>
      embedOp (Finset.filter_subset _ _) (Wloc k) * P * (embedOp (Finset.filter_subset _ _) (Wloc k))ᴴ - P
    let Δ : ℕ → Op d q Λ := fun k => if k = 0 then Qk 0 else Qk k - Qk (k - 1)
    have hQk_zero : ∀ k, k < m → Qk k = 0 := fun k hk => by
      have hdisj : Disjoint (ball Λ x k) ({y} : Finset (Site d)) := by
        rw [Finset.disjoint_singleton_right]
        intro hmem; have := (Finset.mem_filter.mp hmem).2; omega
      have hcomm : embedOp (Finset.filter_subset _ _) (Wloc k) * P =
          P * embedOp (Finset.filter_subset _ _) (Wloc k) := by
        dsimp only [P]; rw [onSitePauli_eq_embedOp hy u]
        exact embedOp_comm_of_disjoint (Finset.filter_subset _ _)
          (Finset.singleton_subset_iff.mpr hy) hdisj (Wloc k) _
      dsimp only [Qk]
      have hBk : ball Λ x k ⊆ Λ := Finset.filter_subset _ _
      rw [hcomm, Matrix.mul_assoc]
      change P * (embedOp hBk (Wloc k) * (embedOp hBk (Wloc k))ᴴ) - P = 0
      rw [embedOp_conjTranspose hBk (Wloc k), ← embedOp_mul hBk,
        (hWloc_u k).2, embedOp_one hBk, Matrix.mul_one, sub_self]
    have hQ_end : Qk (Rmax + 1) = Q - P := by
      dsimp only [Qk, Q]; rw [hWloc_emb (Rmax + 1)]
      have hgt : ¬ (Rmax + 1 ≤ Rmax) := by omega
      simp [hgt]
    have htele : Q - P = ∑ k ∈ Finset.Icc m (Rmax + 1), Δ k := by
      rw [← hQ_end]
      have hgen : ∀ n : ℕ, m ≤ n → ∑ k ∈ Finset.Icc m n, Δ k = Qk n := by
        intro n; induction n with
        | zero => intro h0; have hm0 : m = 0 := Nat.eq_zero_of_le_zero h0; rw [hm0]; simp [Δ]
        | succ n ih =>
          intro hmn
          rcases eq_or_lt_of_le hmn with heq | hlt
          · rw [← heq]; simp only [Finset.Icc_self, Finset.sum_singleton, Δ]
            split_ifs; omega
            rw [hQk_zero (m - 1) (by omega), sub_zero]
          · have hle : m ≤ n := Nat.lt_succ_iff.mp hlt
            have hIcc : Finset.Icc m (n + 1) = insert (n + 1) (Finset.Icc m n) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp), ih hle]
            dsimp only [Δ]
            rw [ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero n)), Nat.add_sub_cancel]; abel
      exact (hgen (Rmax + 1) (by omega)).symm
    have hshell_comm : ∀ k ∈ Finset.Icc m (Rmax + 1),
        opNorm (A * Δ k - Δ k * A) ≤
          (if k = 0 then (4 : ℝ) else 8 * f (k - 1)) * ∑ z ∈ ball Λ x k, opSeminorm Λ A z := by
      intro k hk
      have hmk : m ≤ k := (Finset.mem_Icc.mp hk).1
      -- Express `Δ k` as `embedOp (ball Λ x k) M_k`!
      have hBk : ball Λ x k ⊆ Λ := Finset.filter_subset _ _
      have hy_ball : y ∈ ball Λ x k := Finset.mem_filter.mpr ⟨hy, hmk⟩
      have hP_loc : P = embedOp hBk (onSitePauli hy_ball u) := by
        dsimp only [P]
        rw [onSitePauli_eq_embedOp hy u, onSitePauli_eq_embedOp hy_ball u]
        have htr := embedOp_trans (Finset.singleton_subset_iff.mpr hy_ball) hBk (pauliAtSingleton y u)
        exact htr
      have hQk_loc : ∀ j, j ≤ k → ∃ M : Op d q (ball Λ x k),
          Qk j = embedOp hBk M := fun j hjk => by
        have hsub : ball Λ x j ⊆ ball Λ x k := fun z hz =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, le_trans (Finset.mem_filter.mp hz).2 hjk⟩
        refine ⟨embedOp hsub (Wloc j) * onSitePauli hy_ball u * (embedOp hsub (Wloc j))ᴴ -
          onSitePauli hy_ball u, ?_⟩
        dsimp only [Qk]
        have htr : embedOp hBk (embedOp hsub (Wloc j)) = embedOp (Finset.filter_subset _ _) (Wloc j) :=
          (embedOp_trans hsub hBk (Wloc j)).symm
        rw [embedOp_sub' hBk, embedOp_mul hBk, embedOp_mul hBk, ← embedOp_conjTranspose hBk, htr, ← hP_loc]
      have hΔ_loc : ∃ M : Op d q (ball Λ x k), Δ k = embedOp hBk M := by
        dsimp only [Δ]; split_ifs
        · exact hQk_loc 0 (Nat.zero_le k)
        · obtain ⟨M₁, hM₁⟩ := hQk_loc k le_rfl
          obtain ⟨M₂, hM₂⟩ := hQk_loc (k - 1) (Nat.sub_le k 1)
          exact ⟨M₁ - M₂, by rw [hM₁, hM₂, embedOp_sub' hBk]⟩
      obtain ⟨Mk, hMk⟩ := hΔ_loc
      have hΔ_norm : opNorm (Δ k) ≤ if k = 0 then (2 : ℝ) else 4 * f (k - 1) := by
        have hP1 := opNorm_le_one_of_isUnitaryMat (onSitePauli_isUnitaryMat hy u)
        have hW1 : ∀ j, opNorm (embedOp (Finset.filter_subset _ _) (Wloc j)) ≤ 1 := fun j =>
          le_trans (opNorm_embedOp_le _ _) (opNorm_le_one_of_isUnitaryMat (hWloc_u j))
        dsimp only [Δ]; split_ifs with hk0
        · dsimp only [Qk]
          calc opNorm _ ≤ opNorm (embedOp (Finset.filter_subset _ _) (Wloc 0) * P *
                  (embedOp (Finset.filter_subset _ _) (Wloc 0))ᴴ) + opNorm P :=
                opNorm_sub_le _ _
            _ ≤ ((opNorm (embedOp (Finset.filter_subset _ _) (Wloc 0)) * opNorm P) *
                  opNorm (embedOp (Finset.filter_subset _ _) (Wloc 0))ᴴ) + opNorm P :=
                add_le_add (le_trans (opNorm_mul_le _ _)
                  (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _))) le_rfl
            _ ≤ ((1 * 1) * 1) + 1 := by
                rw [opNorm_conjTranspose]
                exact add_le_add (mul_le_mul (mul_le_mul (hW1 0) hP1 (opNorm_nonneg _) zero_le_one)
                  (hW1 0) (opNorm_nonneg _) (mul_nonneg zero_le_one zero_le_one)) hP1
            _ = 2 := by norm_num
        · set E₁ := embedOp (Finset.filter_subset _ _) (Wloc k)
          set E₂ := embedOp (Finset.filter_subset _ _) (Wloc (k - 1))
          have hf_nn' : 0 ≤ f (k - 1) := hf_nn (k - 1)
          have hdiff : Qk k - Qk (k - 1) = (E₁ - E₂) * P * E₁ᴴ + E₂ * P * (E₁ - E₂)ᴴ := by
            dsimp only [Qk]; rw [Matrix.conjTranspose_sub]; simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
          have hE_diff : opNorm (E₁ - E₂) ≤ 2 * f (k - 1) := by
            have htri : E₁ - E₂ = (W - E₂) - (W - E₁) := by abel
            rw [htri]
            calc opNorm _ ≤ opNorm (W - E₂) + opNorm (W - E₁) := opNorm_sub_le _ _
              _ ≤ f (k - 1) + f k := add_le_add (hWloc_err (k - 1)) (hWloc_err k)
              _ ≤ f (k - 1) + f (k - 1) := add_le_add le_rfl (hf_anti (k - 1) k (Nat.sub_le k 1))
              _ = 2 * f (k - 1) := by ring
          rw [hdiff]
          have ht1 : opNorm ((E₁ - E₂) * P * E₁ᴴ) ≤ 2 * f (k - 1) := by
            calc opNorm _ ≤ (opNorm (E₁ - E₂) * opNorm P) * opNorm E₁ᴴ :=
                  le_trans (opNorm_mul_le _ _)
                    (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _))
              _ ≤ (2 * f (k - 1) * 1) * 1 := by
                  rw [opNorm_conjTranspose]
                  exact mul_le_mul (mul_le_mul hE_diff hP1 (opNorm_nonneg _) (by linarith))
                    (hW1 k) (opNorm_nonneg _) (by linarith)
              _ = 2 * f (k - 1) := by ring
          have ht2 : opNorm (E₂ * P * (E₁ - E₂)ᴴ) ≤ 2 * f (k - 1) := by
            calc opNorm _ ≤ (opNorm E₂ * opNorm P) * opNorm (E₁ - E₂)ᴴ :=
                  le_trans (opNorm_mul_le _ _)
                    (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _))
              _ ≤ (1 * 1) * (2 * f (k - 1)) := by
                  rw [opNorm_conjTranspose]
                  exact mul_le_mul (mul_le_mul (hW1 (k - 1)) hP1 (opNorm_nonneg _) zero_le_one)
                    hE_diff (opNorm_nonneg _) (mul_nonneg zero_le_one zero_le_one)
              _ = 2 * f (k - 1) := by ring
          calc opNorm _ ≤ opNorm _ + opNorm _ := opNorm_add_le _ _
            _ ≤ 2 * f (k - 1) + 2 * f (k - 1) := add_le_add ht1 ht2
            _ = 4 * f (k - 1) := by ring
      -- Twirl `A` off `ball Λ x k` via `seqTwirl`!
      let xs := (ball Λ x k).toList
      have hxs_nd : xs.Nodup := Finset.nodup_toList _
      have hxs_fin : xs.toFinset = ball Λ x k := by ext z; simp [xs]
      have hxs_mem : ∀ z ∈ xs, z ∈ Λ := fun z hz =>
        Finset.filter_subset _ _ (Finset.mem_toList.mp hz)
      obtain ⟨N, hN⟩ := seqTwirl_mem_support_off xs hxs_mem A
      have hDisj : Disjoint (ball Λ x k) (Λ \ xs.toFinset) := by
        rw [hxs_fin]; exact Finset.disjoint_sdiff
      have hcomm_tw : Δ k * seqTwirl xs A = seqTwirl xs A * Δ k := by
        rw [hMk, hN]; exact embedOp_comm_of_disjoint (Finset.filter_subset _ _) Finset.sdiff_subset hDisj Mk N
      have hdiff_tw : A * Δ k - Δ k * A = (A - seqTwirl xs A) * Δ k - Δ k * (A - seqTwirl xs A) := by
        rw [Matrix.sub_mul, Matrix.mul_sub, hcomm_tw]; abel
      have htw_err := opNorm_sub_seqTwirl_le xs hxs_nd hxs_mem A
      have hsum_eq : ∑ z ∈ xs.toFinset.attach,
            ((4 : ℝ) ^ q)⁻¹ * ∑ v : Fin (4 ^ q),
              opNorm (A * onSitePauli (hxs_mem z.1 (List.mem_toFinset.mp z.2)) v -
                onSitePauli (hxs_mem z.1 (List.mem_toFinset.mp z.2)) v * A) =
          ∑ z ∈ ball Λ x k, opSeminorm Λ A z := by
        have h1 : ∑ z ∈ xs.toFinset.attach,
              ((4 : ℝ) ^ q)⁻¹ * ∑ v : Fin (4 ^ q),
                opNorm (A * onSitePauli (hxs_mem z.1 (List.mem_toFinset.mp z.2)) v -
                  onSitePauli (hxs_mem z.1 (List.mem_toFinset.mp z.2)) v * A) =
            ∑ z ∈ xs.toFinset, opSeminorm Λ A z := by
          rw [← Finset.sum_attach (s := xs.toFinset) (f := opSeminorm Λ A)]
          apply Finset.sum_congr rfl; intro z _
          have hzΛ : z.1 ∈ Λ := hxs_mem z.1 (List.mem_toFinset.mp z.2)
          simp only [opSeminorm, hzΛ, ↓reduceDIte]
        rw [h1, hxs_fin]
      rw [hsum_eq] at htw_err
      have hcomm_bd : opNorm (A * Δ k - Δ k * A) ≤ 2 * opNorm (Δ k) * ∑ z ∈ ball Λ x k, opSeminorm Λ A z := by
        rw [hdiff_tw]
        calc opNorm _ ≤ opNorm ((A - seqTwirl xs A) * Δ k) + opNorm (Δ k * (A - seqTwirl xs A)) :=
              opNorm_sub_le _ _
          _ ≤ opNorm (A - seqTwirl xs A) * opNorm (Δ k) + opNorm (Δ k) * opNorm (A - seqTwirl xs A) :=
              add_le_add (opNorm_mul_le _ _) (opNorm_mul_le _ _)
          _ = 2 * opNorm (Δ k) * opNorm (A - seqTwirl xs A) := by ring
          _ ≤ 2 * opNorm (Δ k) * ∑ z ∈ ball Λ x k, opSeminorm Λ A z :=
              mul_le_mul_of_nonneg_left htw_err (mul_nonneg zero_le_two (opNorm_nonneg _))
      calc opNorm _ ≤ 2 * opNorm (Δ k) * ∑ z ∈ ball Λ x k, opSeminorm Λ A z := hcomm_bd
        _ ≤ 2 * (if k = 0 then (2 : ℝ) else 4 * f (k - 1)) * ∑ z ∈ ball Λ x k, opSeminorm Λ A z :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ_norm zero_le_two)
              (Finset.sum_nonneg fun z _ => opSeminorm_nonneg Λ A z)
        _ = (if k = 0 then (4 : ℝ) else 8 * f (k - 1)) * ∑ z ∈ ball Λ x k, opSeminorm Λ A z := by
            split_ifs <;> ring
    have hsplit_Q : A * Q - Q * A =
        (A * P - P * A) + ∑ k ∈ Finset.Icc m (Rmax + 1), (A * Δ k - Δ k * A) := by
      have hQ : Q = P + ∑ k ∈ Finset.Icc m (Rmax + 1), Δ k := by rw [← htele]; abel
      rw [hQ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
      abel
    have hswap : ∑ k ∈ Finset.Icc m (Rmax + 1),
          (if k = 0 then (4 : ℝ) else 8 * f (k - 1)) * ∑ z ∈ ball Λ x k, opSeminorm Λ A z =
        ∑ z ∈ Λ, (∑ k ∈ Finset.Icc (max m (l1Dist x z)) (Rmax + 1),
          if k = 0 then (4 : ℝ) else 8 * f (k - 1)) * opSeminorm Λ A z := by
      have hrew_ball : ∀ k ∈ Finset.Icc m (Rmax + 1),
          (if k = 0 then (4 : ℝ) else 8 * f (k - 1)) * ∑ z ∈ ball Λ x k, opSeminorm Λ A z =
          ∑ z ∈ Λ, if l1Dist x z ≤ k then
            (if k = 0 then (4 : ℝ) else 8 * f (k - 1)) * opSeminorm Λ A z else 0 := by
        intro k _
        rw [Finset.mul_sum, show ball Λ x k = Λ.filter (fun z => l1Dist x z ≤ k) from rfl,
          Finset.sum_filter]
      rw [Finset.sum_congr rfl hrew_ball, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro z _
      rw [Finset.sum_mul, ← Finset.sum_filter]
      congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_Icc, max_le_iff]; tauto
    have htail_sum : ∑ z ∈ Λ, (∑ k ∈ Finset.Icc (max m (l1Dist x z)) (Rmax + 1),
          if k = 0 then (4 : ℝ) else 8 * f (k - 1)) * opSeminorm Λ A z ≤
        C₂ * w₀ (l1Dist x y) * ∑ z ∈ Λ, w₀ (l1Dist x z) * opSeminorm Λ A z := by
      calc _ ≤ ∑ z ∈ Λ, (C₂ * w₀ m * w₀ (l1Dist x z)) * opSeminorm Λ A z :=
            Finset.sum_le_sum fun z _ =>
              mul_le_mul_of_nonneg_right (htail m (l1Dist x z) (Rmax + 1)) (opSeminorm_nonneg Λ A z)
        _ = C₂ * w₀ (l1Dist x y) * ∑ z ∈ Λ, w₀ (l1Dist x z) * opSeminorm Λ A z := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; dsimp only [m]; ring
    calc opNorm (A * Q - Q * A)
        ≤ opNorm (A * P - P * A) + opNorm (∑ k ∈ Finset.Icc m (Rmax + 1), (A * Δ k - Δ k * A)) := by
          rw [hsplit_Q]; exact opNorm_add_le _ _
      _ ≤ opNorm (A * P - P * A) + ∑ k ∈ Finset.Icc m (Rmax + 1), opNorm (A * Δ k - Δ k * A) :=
          add_le_add le_rfl (norm_sum_le _ _)
      _ ≤ opNorm (A * P - P * A) +
            ∑ k ∈ Finset.Icc m (Rmax + 1),
              (if k = 0 then (4 : ℝ) else 8 * f (k - 1)) * ∑ z ∈ ball Λ x k, opSeminorm Λ A z :=
          add_le_add le_rfl (Finset.sum_le_sum hshell_comm)
      _ ≤ opNorm (A * P - P * A) +
            C₂ * w₀ (l1Dist x y) * ∑ z ∈ Λ, w₀ (l1Dist x z) * opSeminorm Λ A z := by
          rw [hswap]; exact add_le_add le_rfl htail_sum
  have hL_eq : opSeminorm Λ (Wᴴ * A * W) y =
      ((4 : ℝ) ^ q)⁻¹ * ∑ u : Fin (4 ^ q),
        opNorm ((Wᴴ * A * W) * onSitePauli hy u - onSitePauli hy u * (Wᴴ * A * W)) := by
    simp only [opSeminorm, hy, ↓reduceDIte]
  have hR_eq : opSeminorm Λ A y =
      ((4 : ℝ) ^ q)⁻¹ * ∑ u : Fin (4 ^ q),
        opNorm (A * onSitePauli hy u - onSitePauli hy u * A) := by
    simp only [opSeminorm, hy, ↓reduceDIte]
  rw [hL_eq, hR_eq]
  have havg := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun u _ => hper_u u)
    (by positivity : (0 : ℝ) ≤ ((4 : ℝ) ^ q)⁻¹)
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ q := by positivity
  have hrew : ((4 : ℝ) ^ q)⁻¹ * ∑ u : Fin (4 ^ q),
      (opNorm (A * onSitePauli hy u - onSitePauli hy u * A) +
        C₂ * w₀ (l1Dist x y) * ∑ z ∈ Λ, w₀ (l1Dist x z) * opSeminorm Λ A z) =
      ((4 : ℝ) ^ q)⁻¹ * ∑ u : Fin (4 ^ q), opNorm (A * onSitePauli hy u - onSitePauli hy u * A) +
        C₂ * w₀ (l1Dist x y) * ∑ z ∈ Λ, w₀ (l1Dist x z) * opSeminorm Λ A z := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_add]
    congr 1; push_cast; field_simp [h4pos.ne']
  rwa [hrew] at havg

end SingleStepShellCommutator

section UnifiedSparseProduct

/-- Foldl algebra: `Uinv ∘ Φ ∘ U` equals iterating `T ↦ Vinv x ∘ T ∘ V x` along `centers.reverse`! -/
private lemma foldl_conj_superOp {d q : ℕ} {Λ : Finset (Site d)}
    (V Vinv : Site d → SuperOp d q Λ) (centers : List (Site d)) (Φ : SuperOp d q Λ) :
    (centers.reverse.foldl (fun acc x => (Vinv x).comp acc) LinearMap.id).comp
        (Φ.comp (centers.foldl (fun acc x => (V x).comp acc) LinearMap.id)) =
      centers.reverse.foldl (fun acc x => (Vinv x).comp (acc.comp (V x))) Φ := by
  induction centers generalizing Φ with
  | nil => simp
  | cons x rest ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hL : ∀ (L : List (Site d)) (A B : SuperOp d q Λ),
        L.foldl (fun acc y => (V y).comp acc) (A.comp B) =
        (L.foldl (fun acc y => (V y).comp acc) A).comp B := by
      intro L; induction L with
      | nil => intro A B; rfl
      | cons y ys ihy =>
        intro A B; simp only [List.foldl_cons, ← LinearMap.comp_assoc]; exact ihy _ _
    rw [show (V x).comp LinearMap.id = (LinearMap.id : SuperOp d q Λ).comp (V x) by simp,
      hL rest LinearMap.id (V x)]
    calc ((Vinv x).comp (rest.reverse.foldl (fun acc y => (Vinv y).comp acc) LinearMap.id)).comp
            (Φ.comp ((rest.foldl (fun acc y => (V y).comp acc) LinearMap.id).comp (V x)))
        = (Vinv x).comp (((rest.reverse.foldl (fun acc y => (Vinv y).comp acc) LinearMap.id).comp
            (Φ.comp (rest.foldl (fun acc y => (V y).comp acc) LinearMap.id))).comp (V x)) := by
          simp only [LinearMap.comp_assoc]
      _ = (Vinv x).comp ((rest.reverse.foldl (fun acc y => (Vinv y).comp (acc.comp (V y))) Φ).comp (V x)) := by
          rw [ih Φ]

/-- Reverse direction: `U ∘ Φ ∘ Uinv` equals iterating `T ↦ V x ∘ T ∘ Vinv x` along `centers`! -/
private lemma foldl_conj_superOp_rev {d q : ℕ} {Λ : Finset (Site d)}
    (V Vinv : Site d → SuperOp d q Λ) (centers : List (Site d)) (Φ : SuperOp d q Λ) :
    (centers.foldl (fun acc x => (V x).comp acc) LinearMap.id).comp
        (Φ.comp (centers.reverse.foldl (fun acc x => (Vinv x).comp acc) LinearMap.id)) =
      centers.foldl (fun acc x => (V x).comp (acc.comp (Vinv x))) Φ := by
  have h := foldl_conj_superOp Vinv V centers.reverse Φ
  simpa only [List.reverse_reverse] using h

/-- Foldl algebra for physical unitaries: `Uᴴ * O * U` equals iterating `A ↦ (W x)ᴴ * A * W x` along `centers.reverse`! -/
private lemma foldl_conj_op {d q : ℕ} {Λ : Finset (Site d)}
    (W : Site d → Op d q Λ) (centers : List (Site d)) (A : Op d q Λ) :
    (centers.foldl (fun acc x => W x * acc) 1)ᴴ * A * (centers.foldl (fun acc x => W x * acc) 1) =
      centers.reverse.foldl (fun acc x => (W x)ᴴ * acc * W x) A := by
  induction centers generalizing A with
  | nil => simp
  | cons x rest ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hL : ∀ (L : List (Site d)) (M N : Op d q Λ),
        L.foldl (fun acc y => W y * acc) (M * N) =
        (L.foldl (fun acc y => W y * acc) M) * N := by
      intro L; induction L with
      | nil => intro M N; rfl
      | cons y ys ihy =>
        intro M N; simp only [List.foldl_cons, ← Matrix.mul_assoc]; exact ihy _ _
    rw [show W x * (1 : Op d q Λ) = 1 * W x by simp, hL rest 1 (W x), Matrix.conjTranspose_mul]
    calc (W x)ᴴ * (rest.foldl (fun acc y => W y * acc) 1)ᴴ * A *
            (rest.foldl (fun acc y => W y * acc) 1 * W x)
        = (W x)ᴴ * ((rest.foldl (fun acc y => W y * acc) 1)ᴴ * A *
            rest.foldl (fun acc y => W y * acc) 1) * W x := by simp only [Matrix.mul_assoc]
      _ = (W x)ᴴ * (rest.reverse.foldl (fun acc y => (W y)ᴴ * acc * W y) A) * W x := by rw [ih A]

/-- Reverse direction for physical unitaries: `U * A * Uᴴ` equals iterating `A ↦ W x * A * (W x)ᴴ` along `centers`! -/
private lemma foldl_conj_op_rev {d q : ℕ} {Λ : Finset (Site d)}
    (W : Site d → Op d q Λ) (centers : List (Site d)) (A : Op d q Λ) :
    (centers.foldl (fun acc x => W x * acc) 1) * A * (centers.foldl (fun acc x => W x * acc) 1)ᴴ =
      centers.foldl (fun acc x => W x * acc * (W x)ᴴ) A := by
  induction centers generalizing A with
  | nil => simp
  | cons x rest ih =>
    rw [List.foldl_cons, List.foldl_cons]
    have hL : ∀ (L : List (Site d)) (M N : Op d q Λ),
        L.foldl (fun acc y => W y * acc) (M * N) =
        (L.foldl (fun acc y => W y * acc) M) * N := by
      intro L; induction L with
      | nil => intro M N; rfl
      | cons y ys ihy =>
        intro M N; simp only [List.foldl_cons, ← Matrix.mul_assoc]; exact ihy _ _
    rw [show W x * (1 : Op d q Λ) = 1 * W x by simp, hL rest 1 (W x), Matrix.conjTranspose_mul]
    calc rest.foldl (fun acc y => W y * acc) 1 * W x * A *
            ((W x)ᴴ * (rest.foldl (fun acc y => W y * acc) 1)ᴴ)
        = rest.foldl (fun acc y => W y * acc) 1 * (W x * A * (W x)ᴴ) *
            (rest.foldl (fun acc y => W y * acc) 1)ᴴ := by simp only [Matrix.mul_assoc]
      _ = rest.foldl (fun acc y => W y * acc * (W y)ᴴ) (W x * A * (W x)ᴴ) := ih _

/-- Unified theorem: given ANY weight `ψ` and decay `f`, `w₀`, `C₂`, `A` satisfying the tail
factorization and lattice decay condition, outputs `sep ≥ 1` and `C'` for ALL 4 conjugation claims! -/
private lemma unified_sparse_product_bound {d q : ℕ}
    (f ψ w₀ : ℕ → ℝ) (C₂ A : ℝ)
    (hf_nn : ∀ r, 0 ≤ f r) (hf_anti : ∀ a b, a ≤ b → f b ≤ f a)
    (hψ_zero : ψ 0 = 1) (hψ_pos : ∀ n, 1 ≤ ψ n)
    (hψ_mono : ∀ a b, a ≤ b → ψ a ≤ ψ b)
    (hψ_submul : ∀ a b, ψ (a + b) ≤ ψ a * ψ b)
    (hw₀_nn : ∀ n, 0 ≤ w₀ n) (hC₂ : 0 ≤ C₂) (hA : 0 < A)
    (htail : ∀ (a b N : ℕ),
      ∑ k ∈ Finset.Icc (max a b) N, (if k = 0 then (4 : ℝ) else 8 * f (k - 1)) ≤
        C₂ * w₀ a * w₀ b)
    (hwt_bd : ∀ n : ℕ, ψ n * w₀ n ≤ A * (1 + (n : ℝ)) ^ (-((2 * d + 4 : ℕ) : ℝ))) :
    ∃ (sep : ℕ), 1 ≤ sep ∧
      ∀ (M_cls : ℕ), 1 ≤ M_cls →
        ∃ (C' : ℝ), 0 < C' ∧
          ∀ (Λ S : Finset (Site d)) (hS : S ⊆ Λ) (classes : List (List (Site d))),
            classes.length ≤ M_cls →
            (∀ cls ∈ classes, cls.Nodup ∧ (∀ x ∈ cls, x ∈ Λ) ∧
              (∀ x ∈ cls, ∀ y ∈ cls, x ≠ y → sep ≤ l1Dist x y)) →
            let centers := classes.flatten
            (∀ (V Vinv : Site d → SuperOp d q Λ),
              (∀ x ∈ centers, IsDoubledUnitary (V x) ∧ IsDoubledUnitary (Vinv x) ∧
                (V x).comp (Vinv x) = LinearMap.id ∧ (Vinv x).comp (V x) = LinearMap.id) →
              (∀ x ∈ centers, ∀ r : ℕ, ∃ Vr : SuperOp d q Λ,
                IsDoubledUnitary Vr ∧
                SuperOpSupportedIn (ball Λ x r) (Finset.filter_subset _ _) Vr ∧
                superOpHSNorm (V x - Vr) ≤ f r) →
              let U := centers.foldl (fun acc x => (V x).comp acc) LinearMap.id
              let Uinv := centers.reverse.foldl (fun acc x => (Vinv x).comp acc) LinearMap.id
              ∀ (Φ : SuperOp d q Λ), SuperOpSupportedIn S hS Φ → ∀ (r : ℕ),
                (∃ Ψ₁ : SuperOp d q Λ,
                  SuperOpSupportedIn (nbhd Λ S r) (Finset.filter_subset _ _) Ψ₁ ∧
                  superOpHSNorm ((Uinv.comp (Φ.comp U)) - Ψ₁) ≤
                    C' * (S.card : ℝ) * superOpHSNorm Φ * (ψ r)⁻¹) ∧
                (∃ Ψ₂ : SuperOp d q Λ,
                  SuperOpSupportedIn (nbhd Λ S r) (Finset.filter_subset _ _) Ψ₂ ∧
                  superOpHSNorm ((U.comp (Φ.comp Uinv)) - Ψ₂) ≤
                    C' * (S.card : ℝ) * superOpHSNorm Φ * (ψ r)⁻¹)) ∧
            (∀ (W : Site d → Op d q Λ),
              (∀ x ∈ centers, IsUnitaryMat (W x)) →
              (∀ x ∈ centers, ∀ r : ℕ, ∃ Wr : Op d q (ball Λ x r),
                IsUnitaryMat Wr ∧
                opNorm (W x - embedOp (Finset.filter_subset _ _) Wr) ≤ f r) →
              let U_phys := centers.foldl (fun acc x => W x * acc) 1
              ∀ (O : Op d q S) (r : ℕ),
                (∃ O₁ : Op d q (nbhd Λ S r),
                  opNorm (U_physᴴ * embedOp hS O * U_phys -
                    embedOp (Finset.filter_subset _ _) O₁) ≤
                    C' * (S.card : ℝ) * opNorm O * (ψ r)⁻¹) ∧
                (∃ O₂ : Op d q (nbhd Λ S r),
                  opNorm (U_phys * embedOp hS O * U_physᴴ -
                    embedOp (Finset.filter_subset _ _) O₂) ≤
                    C' * (S.card : ℝ) * opNorm O * (ψ r)⁻¹)) := by
  obtain ⟨sep, S_w, hsep1, hS_w, hrow, hconv_all⟩ :=
    sparse_class_convolution_bound C₂ A hC₂ hA (fun n => ψ n * w₀ n)
      (fun n => mul_nonneg (le_trans zero_le_one (hψ_pos n)) (hw₀_nn n)) hwt_bd
  refine ⟨sep, hsep1, fun M_cls _ => ?_⟩
  let K₁ : ℝ := 1 + 2 * S_w * (1 + C₂ * S_w)
  have hK₁_ge1 : 1 ≤ K₁ := by dsimp only [K₁]; nlinarith [mul_nonneg hC₂ hS_w.le]
  let C' : ℝ := 2 * K₁ ^ M_cls
  have hC' : 0 < C' := by positivity
  refine ⟨C', hC', fun Λ S hS classes hlen hcls_ok => ?_⟩
  dsimp only
  let centers := classes.flatten
  -- Reversed class decomposition for `centers.reverse`:
  let classes_rev : List (List (Site d)) := classes.reverse.map List.reverse
  have hrev_flatten : classes_rev.flatten = centers.reverse := by
    have hgen : ∀ L : List (List (Site d)), (L.reverse.map List.reverse).flatten = L.flatten.reverse := by
      intro L; induction L with
      | nil => simp
      | cons c cs ih =>
        simp only [List.reverse_cons, List.map_append, List.map_singleton, List.flatten_append,
          List.flatten_cons, List.flatten_nil, List.append_nil, List.reverse_append, ih]
    exact hgen classes
  have hrev_len : classes_rev.length ≤ M_cls := by
    simpa [classes_rev] using hlen
  have hrev_ok : ∀ cls ∈ classes_rev, cls.Nodup ∧ (∀ x ∈ cls, x ∈ Λ) ∧
      (∀ x ∈ cls, ∀ y ∈ cls, x ≠ y → sep ≤ l1Dist x y) := by
    intro cls hcls
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcls
    have hc' := hcls_ok c (List.mem_reverse.mp hc)
    exact ⟨List.nodup_reverse.mpr hc'.1, fun x hx => hc'.2.1 x (List.mem_reverse.mp hx),
      fun x hx y hy hne => hc'.2.2 x (List.mem_reverse.mp hx) y (List.mem_reverse.mp hy) hne⟩
  -- Helper: bound `∑_{y ∈ Λ \ nbhd Λ S r} v y` from `∑_{y ∈ Λ} ψ (setDist S {y}) * v y`!
  have hnbhd_tail : ∀ (hS_ne : S.Nonempty) (v : Site d → ℝ), (∀ y, 0 ≤ v y) → ∀ r : ℕ,
      ∑ y ∈ Λ \ nbhd Λ S r, v y ≤ (ψ r)⁻¹ * ∑ y ∈ Λ, ψ (setDist S {y}) * v y := by
    intro hS_ne v hv r
    have hψr_pos : 0 < ψ r := lt_of_lt_of_le zero_lt_one (hψ_pos r)
    rw [le_inv_mul_iff₀ hψr_pos, Finset.mul_sum]
    calc ∑ y ∈ Λ \ nbhd Λ S r, ψ r * v y
        ≤ ∑ y ∈ Λ \ nbhd Λ S r, ψ (setDist S {y}) * v y := by
          apply Finset.sum_le_sum; intro y hy
          have hyΛ : y ∈ Λ := (Finset.mem_sdiff.mp hy).1
          have hynot : y ∉ nbhd Λ S r := (Finset.mem_sdiff.mp hy).2
          have hr_le : r ≤ setDist S {y} := by
            obtain ⟨s, hsS, y', hym, heq⟩ :=
              (proof_core_lattice_and_coloring.2.1 d S {y} hS_ne (Finset.singleton_nonempty y)).2
            have hy_eq : y' = y := Finset.mem_singleton.mp hym
            subst hy_eq
            rw [← heq]
            by_contra hlt; push Not at hlt
            exact hynot (Finset.mem_filter.mpr ⟨hyΛ, s, hsS, Nat.le_of_lt hlt⟩)
          exact mul_le_mul_of_nonneg_right (hψ_mono _ _ hr_le) (hv y)
      _ ≤ ∑ y ∈ Λ, ψ (setDist S {y}) * v y :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            fun y _ _ => mul_nonneg (le_trans zero_le_one (hψ_pos _)) (hv y)
  constructor
  · -- Part A: Doubled superoperators
    intro V Vinv hVu hVapp Φ hΦ r
    let U := centers.foldl (fun acc x => (V x).comp acc) LinearMap.id
    let Uinv := centers.reverse.foldl (fun acc x => (Vinv x).comp acc) LinearMap.id
    -- Shared helper for ANY class list `clsL` and unitary family `(A, Ainv)`!
    have hdoubled_dir : ∀ (clsL : List (List (Site d))) (A Ainv : Site d → SuperOp d q Λ),
        clsL.length ≤ M_cls →
        (∀ cls ∈ clsL, cls.Nodup ∧ (∀ x ∈ cls, x ∈ Λ) ∧
          (∀ x ∈ cls, ∀ y ∈ cls, x ≠ y → sep ≤ l1Dist x y)) →
        (∀ x ∈ clsL.flatten, IsDoubledUnitary (A x) ∧ IsDoubledUnitary (Ainv x) ∧
          (A x).comp (Ainv x) = LinearMap.id ∧ (Ainv x).comp (A x) = LinearMap.id) →
        (∀ x ∈ clsL.flatten, ∀ k : ℕ, ∃ Ar : SuperOp d q Λ,
          IsDoubledUnitary Ar ∧
          SuperOpSupportedIn (ball Λ x k) (Finset.filter_subset _ _) Ar ∧
          superOpHSNorm (A x - Ar) ≤ f k) →
        let Tfin := clsL.flatten.foldl (fun acc x => (Ainv x).comp (acc.comp (A x))) Φ
        ∃ Ψ : SuperOp d q Λ,
          SuperOpSupportedIn (nbhd Λ S r) (Finset.filter_subset _ _) Ψ ∧
          superOpHSNorm (Tfin - Ψ) ≤ C' * (S.card : ℝ) * superOpHSNorm Φ * (ψ r)⁻¹ := by
      intro clsL A Ainv hlenL hokL hAu hAapp Tfin
      by_cases hS_empty : S = ∅
      · -- `S = ∅`: `Φ` is scalar multiple of `id`, so `Tfin = Φ`!
        subst hS_empty
        have ⟨Φ₀, hΦ₀⟩ := hΦ
        have hΦ_scalar : ∃ c : ℂ, Φ = c • LinearMap.id := by
          let e0 : Config d q (∅ : Finset (Site d)) := fun z => absurd z.2 (Finset.notMem_empty z.1)
          let c₀ : ℂ := Φ₀ 1 e0 e0
          refine ⟨c₀, ?_⟩
          apply LinearMap.ext; intro M
          have h1 : embedOp (Finset.empty_subset Λ) (1 : Op d q ∅) = 1 := embedOp_one _
          have hM : M = embedOp (Finset.empty_subset Λ) (1 : Op d q ∅) *
              embedOp (Finset.sdiff_subset (s := Λ) (t := ∅)) (cast (by simp) M) := by
            rw [h1, Matrix.one_mul]
            have hgen : ∀ (B : Finset (Site d)) (hB : B ⊆ Λ) (heq : B = Λ),
                M = embedOp hB (cast (by rw [heq]) M) := by
              intro B hB heq; subst heq; ext i j; simp [embedOp]
            exact hgen (Λ \ ∅) Finset.sdiff_subset (Finset.sdiff_empty)
          have hΦ1 : Φ₀ (1 : Op d q ∅) = c₀ • (1 : Op d q ∅) := by
            ext i j
            have hi : i = e0 := funext fun z => absurd z.2 (Finset.notMem_empty z.1)
            have hj : j = e0 := funext fun z => absurd z.2 (Finset.notMem_empty z.1)
            subst hi hj; simp [c₀, Matrix.one_apply]
          conv_lhs => rw [hM]
          rw [hΦ₀, hΦ1, embedOp_smul, h1, Matrix.smul_mul, Matrix.one_mul]
          have hgen : ∀ (B : Finset (Site d)) (hB : B ⊆ Λ) (heq : B = Λ),
              embedOp hB (cast (by rw [heq]) M) = M := by
            intro B hB heq; subst heq; ext i j; simp [embedOp]
          rw [hgen (Λ \ ∅) Finset.sdiff_subset Finset.sdiff_empty]; rfl
        obtain ⟨c, hc⟩ := hΦ_scalar
        have hTfin_eq : Tfin = Φ := by
          have hgen : ∀ (L : List (Site d)), (∀ x ∈ L, x ∈ clsL.flatten) →
              L.foldl (fun acc x => (Ainv x).comp (acc.comp (A x))) (c • LinearMap.id) = c • LinearMap.id := by
            intro L; induction L with
            | nil => intro _; rfl
            | cons x rest ih =>
              intro hL
              have hx := hAu x (hL x (List.mem_cons_self ..))
              have hstep_id : (Ainv x).comp ((c • (LinearMap.id : SuperOp d q Λ)).comp (A x)) =
                  c • LinearMap.id := by
                ext M i j
                have h1 := LinearMap.congr_fun hx.2.2.2 M
                simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul] at h1 ⊢
                rw [h1]
              rw [List.foldl_cons, hstep_id]
              exact ih fun y hy => hL y (List.mem_cons_of_mem x hy)
          dsimp only [Tfin]; rw [hc]; exact hgen clsL.flatten fun _ h => h
        refine ⟨Φ, superOpSupportedIn_mono (Finset.empty_subset Λ) (Finset.filter_subset _ _)
          (Finset.empty_subset _) hΦ, ?_⟩
        rw [hTfin_eq, sub_self, superOpHSNorm_zero']; simp
      · have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
        have hstep_d : ∀ x ∈ clsL.flatten, ∀ (T : SuperOp d q Λ) (y : Site d), y ∈ Λ →
            superSeminorm Λ ((Ainv x).comp (T.comp (A x))) y ≤
              superSeminorm Λ T y +
                C₂ * w₀ (l1Dist x y) * ∑ z ∈ Λ, w₀ (l1Dist x z) * superSeminorm Λ T z := fun x hx T y hy =>
          doubled_single_step_seminorm x (A x) (Ainv x) (hAu x hx).1 (hAu x hx).2.1
            (hAu x hx).2.2.1 (hAu x hx).2.2.2 f hf_nn hf_anti (hAapp x hx) C₂ w₀ hC₂ hw₀_nn htail T y hy
        have hlyap := abstract_multiclass_lyapunov Λ S hS_ne ψ w₀ hψ_pos hψ_mono hψ_submul hw₀_nn
          C₂ S_w hC₂ hS_w (hrow Λ) sep (hconv_all Λ)
          (fun x T => (Ainv x).comp (T.comp (A x))) (superSeminorm Λ) (superSeminorm_nonneg Λ)
          clsL hokL hstep_d Φ
        have hinit : ∑ y ∈ Λ, ψ (setDist S {y}) * superSeminorm Λ Φ y ≤
            2 * (S.card : ℝ) * superOpHSNorm Φ := by
          have hzero : ∀ y ∈ Λ, y ∉ S → ψ (setDist S {y}) * superSeminorm Λ Φ y = 0 := fun y _ hyS => by
            rw [superSeminorm_eq_zero_of_notMem hS hΦ hyS, mul_zero]
          rw [← Finset.sum_subset hS hzero]
          calc ∑ y ∈ S, ψ (setDist S {y}) * superSeminorm Λ Φ y
              = ∑ y ∈ S, superSeminorm Λ Φ y := by
                apply Finset.sum_congr rfl; intro y hy
                have hd0 : setDist S {y} = 0 := by
                  have h1 := (proof_core_lattice_and_coloring.2.1 d S {y} hS_ne
                    (Finset.singleton_nonempty y)).1 y hy y (Finset.mem_singleton_self y)
                  rw [l1Dist_self'] at h1; exact Nat.eq_zero_of_le_zero h1
                rw [hd0, hψ_zero, one_mul]
            _ ≤ ∑ _y ∈ S, (2 * superOpHSNorm Φ) := Finset.sum_le_sum fun y _ => superSeminorm_le_two_norm Λ Φ y
            _ = 2 * (S.card : ℝ) * superOpHSNorm Φ := by
                simp only [Finset.sum_const, nsmul_eq_mul]; ring
        obtain ⟨Ψ, hΨ_supp, hΨ_err⟩ :=
          exists_superOp_supportedIn_with_seminorm_bound (S := nbhd Λ S r) (Finset.filter_subset _ _) Tfin
        have hsum_att : ∑ z ∈ (Λ \ nbhd Λ S r).attach,
              siteCommSeminorm (Finset.sdiff_subset z.2) Tfin =
            ∑ y ∈ Λ \ nbhd Λ S r, superSeminorm Λ Tfin y := by
          rw [← Finset.sum_attach (s := Λ \ nbhd Λ S r) (f := superSeminorm Λ Tfin)]
          apply Finset.sum_congr rfl; intro z _
          have hzΛ : z.1 ∈ Λ := Finset.sdiff_subset z.2
          simp only [superSeminorm, hzΛ, ↓reduceDIte]
        rw [hsum_att] at hΨ_err
        have hψr_nn : 0 ≤ (ψ r)⁻¹ := inv_nonneg.mpr (le_trans zero_le_one (hψ_pos r))
        have hK1_nn : 0 ≤ K₁ := le_trans zero_le_one hK₁_ge1
        refine ⟨Ψ, hΨ_supp, ?_⟩
        calc superOpHSNorm (Tfin - Ψ)
            ≤ ∑ y ∈ Λ \ nbhd Λ S r, superSeminorm Λ Tfin y := hΨ_err
          _ ≤ (ψ r)⁻¹ * ∑ y ∈ Λ, ψ (setDist S {y}) * superSeminorm Λ Tfin y :=
              hnbhd_tail hS_ne (superSeminorm Λ Tfin) (superSeminorm_nonneg Λ Tfin) r
          _ ≤ (ψ r)⁻¹ * (K₁ ^ clsL.length * ∑ y ∈ Λ, ψ (setDist S {y}) * superSeminorm Λ Φ y) :=
              mul_le_mul_of_nonneg_left hlyap hψr_nn
          _ ≤ (ψ r)⁻¹ * (K₁ ^ M_cls * (2 * (S.card : ℝ) * superOpHSNorm Φ)) := by
              apply mul_le_mul_of_nonneg_left _ hψr_nn
              exact mul_le_mul (pow_le_pow_right₀ hK₁_ge1 hlenL) hinit
                (Finset.sum_nonneg fun y _ => mul_nonneg (le_trans zero_le_one (hψ_pos _)) (superSeminorm_nonneg Λ Φ y))
                (pow_nonneg hK1_nn M_cls)
          _ = C' * (S.card : ℝ) * superOpHSNorm Φ * (ψ r)⁻¹ := by dsimp only [C']; ring
    constructor
    · -- Forward: `Uinv ∘ Φ ∘ U` along `classes_rev` with `(V, Vinv)`!
      have hfold : Uinv.comp (Φ.comp U) =
          classes_rev.flatten.foldl (fun acc x => (Vinv x).comp (acc.comp (V x))) Φ := by
        rw [hrev_flatten]; exact foldl_conj_superOp V Vinv centers Φ
      rw [hfold]
      exact hdoubled_dir classes_rev V Vinv hrev_len hrev_ok
        (fun x hx => hVu x (List.mem_reverse.mp (hrev_flatten ▸ hx)))
        (fun x hx => hVapp x (List.mem_reverse.mp (hrev_flatten ▸ hx)))
    · -- Backward: `U ∘ Φ ∘ Uinv` along `classes` with `(Vinv, V)`!
      have hfold : U.comp (Φ.comp Uinv) =
          classes.flatten.foldl (fun acc x => (V x).comp (acc.comp (Vinv x))) Φ :=
        foldl_conj_superOp_rev V Vinv centers Φ
      have hVinv_app : ∀ x ∈ centers, ∀ k : ℕ, ∃ VrInv : SuperOp d q Λ,
          IsDoubledUnitary VrInv ∧
          SuperOpSupportedIn (ball Λ x k) (Finset.filter_subset _ _) VrInv ∧
          superOpHSNorm (Vinv x - VrInv) ≤ f k := fun x hx k => by
        obtain ⟨Vr, hVr_u, hVr_s, hVr_err⟩ := hVapp x hx k
        obtain ⟨VrInv, hVrInv_u, hVrInv_s, hVrInv_R, hVrInv_L⟩ :=
          exists_inv_of_isDoubledUnitary_supportedIn (Finset.filter_subset _ _) hVr_u hVr_s
        refine ⟨VrInv, hVrInv_u, hVrInv_s, ?_⟩
        have hdiff : Vinv x - VrInv = (Vinv x).comp ((Vr - V x).comp VrInv) := by
          apply LinearMap.ext; intro M
          have h1 := LinearMap.congr_fun (hVu x hx).2.2.2 (VrInv M)
          have h2 := LinearMap.congr_fun hVrInv_R M
          simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, map_sub] at h1 h2 ⊢
          rw [h2, h1]
        rw [hdiff, superOpHSNorm_comp_unitary_left (hVu x hx).2.1,
          superOpHSNorm_comp_unitary_right hVrInv_u hVr_u hVrInv_L]
        have hneg : Vr - V x = -(V x - Vr) := by abel
        rw [hneg, superOpHSNorm_neg]; exact hVr_err
      rw [hfold]
      exact hdoubled_dir classes Vinv V hlen hcls_ok
        (fun x hx => ⟨(hVu x hx).2.1, (hVu x hx).1, (hVu x hx).2.2.2, (hVu x hx).2.2.1⟩)
        hVinv_app
  · -- Part B: Physical unitaries
    intro W hWu hWapp O r
    let U_phys := centers.foldl (fun acc x => W x * acc) 1
    have hphys_dir : ∀ (clsL : List (List (Site d))) (A : Site d → Op d q Λ),
        clsL.length ≤ M_cls →
        (∀ cls ∈ clsL, cls.Nodup ∧ (∀ x ∈ cls, x ∈ Λ) ∧
          (∀ x ∈ cls, ∀ y ∈ cls, x ≠ y → sep ≤ l1Dist x y)) →
        (∀ x ∈ clsL.flatten, IsUnitaryMat (A x)) →
        (∀ x ∈ clsL.flatten, ∀ k : ℕ, ∃ Ar : Op d q (ball Λ x k),
          IsUnitaryMat Ar ∧ opNorm (A x - embedOp (Finset.filter_subset _ _) Ar) ≤ f k) →
        let Tfin := clsL.flatten.foldl (fun acc x => (A x)ᴴ * acc * A x) (embedOp hS O)
        ∃ O_out : Op d q (nbhd Λ S r),
          opNorm (Tfin - embedOp (Finset.filter_subset _ _) O_out) ≤
            C' * (S.card : ℝ) * opNorm O * (ψ r)⁻¹ := by
      intro clsL A hlenL hokL hAu hAapp Tfin
      by_cases hS_empty : S = ∅
      · subst hS_empty
        let e0 : Config d q (∅ : Finset (Site d)) := fun z => absurd z.2 (Finset.notMem_empty z.1)
        let c₀ : ℂ := O e0 e0
        have hO_sc : O = c₀ • (1 : Op d q ∅) := by
          ext i j
          have hi : i = e0 := funext fun z => absurd z.2 (Finset.notMem_empty z.1)
          have hj : j = e0 := funext fun z => absurd z.2 (Finset.notMem_empty z.1)
          subst hi hj; simp [c₀]
        have hembO : embedOp hS O = c₀ • (1 : Op d q Λ) := by
          rw [hO_sc, embedOp_smul, embedOp_one]
        have hTfin_eq : Tfin = c₀ • (1 : Op d q Λ) := by
          have hgen : ∀ (L : List (Site d)), (∀ x ∈ L, x ∈ clsL.flatten) →
              L.foldl (fun acc x => (A x)ᴴ * acc * A x) (c₀ • (1 : Op d q Λ)) =
                c₀ • (1 : Op d q Λ) := by
            intro L; induction L with
            | nil => intro _; rfl
            | cons x rest ih =>
              intro hL
              have hx := hAu x (hL x (List.mem_cons_self ..))
              have hstep1 : (A x)ᴴ * (c₀ • (1 : Op d q Λ)) * A x = c₀ • (1 : Op d q Λ) := by
                rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hx.1]
              rw [List.foldl_cons, hstep1]
              exact ih fun y hy => hL y (List.mem_cons_of_mem x hy)
          dsimp only [Tfin]; rw [hembO]; exact hgen clsL.flatten fun _ h => h
        have hN0 : nbhd Λ ∅ r ⊆ Λ := Finset.filter_subset _ _
        refine ⟨c₀ • (1 : Op d q (nbhd Λ ∅ r)), ?_⟩
        change opNorm (Tfin - embedOp hN0 (c₀ • (1 : Op d q (nbhd Λ ∅ r)))) ≤ _
        rw [hTfin_eq, embedOp_smul hN0 c₀ (1 : Op d q (nbhd Λ ∅ r)), embedOp_one hN0, sub_self, opNorm_zero']
        simp
      · have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
        have hstep_p : ∀ x ∈ clsL.flatten, ∀ (M : Op d q Λ) (y : Site d), y ∈ Λ →
            opSeminorm Λ ((A x)ᴴ * M * A x) y ≤
              opSeminorm Λ M y +
                C₂ * w₀ (l1Dist x y) * ∑ z ∈ Λ, w₀ (l1Dist x z) * opSeminorm Λ M z := fun x hx M y hy =>
          physical_single_step_seminorm x (A x) (hAu x hx) f hf_nn hf_anti (hAapp x hx)
            C₂ w₀ hC₂ hw₀_nn htail M y hy
        have hlyap := abstract_multiclass_lyapunov Λ S hS_ne ψ w₀ hψ_pos hψ_mono hψ_submul hw₀_nn
          C₂ S_w hC₂ hS_w (hrow Λ) sep (hconv_all Λ)
          (fun x M => (A x)ᴴ * M * A x) (opSeminorm Λ) (opSeminorm_nonneg Λ)
          clsL hokL hstep_p (embedOp hS O)
        have hinit : ∑ y ∈ Λ, ψ (setDist S {y}) * opSeminorm Λ (embedOp hS O) y ≤
            2 * (S.card : ℝ) * opNorm O := by
          have hzero : ∀ y ∈ Λ, y ∉ S → ψ (setDist S {y}) * opSeminorm Λ (embedOp hS O) y = 0 :=
            fun y _ hyS => by rw [opSeminorm_eq_zero_of_notMem hS O hyS, mul_zero]
          rw [← Finset.sum_subset hS hzero]
          calc ∑ y ∈ S, ψ (setDist S {y}) * opSeminorm Λ (embedOp hS O) y
              = ∑ y ∈ S, opSeminorm Λ (embedOp hS O) y := by
                apply Finset.sum_congr rfl; intro y hy
                have hd0 : setDist S {y} = 0 := by
                  have h1 := (proof_core_lattice_and_coloring.2.1 d S {y} hS_ne
                    (Finset.singleton_nonempty y)).1 y hy y (Finset.mem_singleton_self y)
                  rw [l1Dist_self'] at h1; exact Nat.eq_zero_of_le_zero h1
                rw [hd0, hψ_zero, one_mul]
            _ ≤ ∑ _y ∈ S, (2 * opNorm O) := Finset.sum_le_sum fun y _ =>
                le_trans (opSeminorm_le_two_norm Λ (embedOp hS O) y)
                  (mul_le_mul_of_nonneg_left (opNorm_embedOp_le hS O) zero_le_two)
            _ = 2 * (S.card : ℝ) * opNorm O := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
        -- Twirl `Tfin` over `Λ \ nbhd Λ S r` using `seqTwirl`!
        let xs := (Λ \ nbhd Λ S r).toList
        have hxs_nd : xs.Nodup := Finset.nodup_toList _
        have hxs_fin : xs.toFinset = Λ \ nbhd Λ S r := by ext z; simp [xs]
        have hxs_mem : ∀ z ∈ xs, z ∈ Λ := fun z hz => (Finset.mem_sdiff.mp (Finset.mem_toList.mp hz)).1
        obtain ⟨N, hN⟩ := seqTwirl_mem_support_off xs hxs_mem Tfin
        have hset_eq : Λ \ xs.toFinset = nbhd Λ S r := by
          rw [hxs_fin]; ext z; simp only [Finset.mem_sdiff]
          exact ⟨fun ⟨hzΛ, hnot⟩ => by by_contra h; exact hnot ⟨hzΛ, h⟩,
            fun h => ⟨Finset.filter_subset _ _ h, fun h' => h'.2 h⟩⟩
        let O_out : Op d q (nbhd Λ S r) := cast (by rw [hset_eq]) N
        have hO_out_emb : embedOp (Finset.filter_subset _ _) O_out = seqTwirl xs Tfin := by
          rw [hN]
          have hgen : ∀ (A B : Finset (Site d)) (hA : A ⊆ Λ) (hB : B ⊆ Λ) (heq : A = B) (M : Op d q A),
              embedOp hB (cast (by rw [heq]) M) = embedOp hA M := by
            intro A B hA hB heq M; subst heq; rfl
          exact hgen _ _ _ _ hset_eq N
        have htw_err := opNorm_sub_seqTwirl_le xs hxs_nd hxs_mem Tfin
        have hsum_eq : ∑ x ∈ xs.toFinset.attach,
              ((4 : ℝ) ^ q)⁻¹ * ∑ u : Fin (4 ^ q),
                opNorm (Tfin * onSitePauli (hxs_mem x.1 (List.mem_toFinset.mp x.2)) u -
                  onSitePauli (hxs_mem x.1 (List.mem_toFinset.mp x.2)) u * Tfin) =
            ∑ y ∈ Λ \ nbhd Λ S r, opSeminorm Λ Tfin y := by
          have h1 : ∑ x ∈ xs.toFinset.attach,
                ((4 : ℝ) ^ q)⁻¹ * ∑ u : Fin (4 ^ q),
                  opNorm (Tfin * onSitePauli (hxs_mem x.1 (List.mem_toFinset.mp x.2)) u -
                    onSitePauli (hxs_mem x.1 (List.mem_toFinset.mp x.2)) u * Tfin) =
              ∑ y ∈ xs.toFinset, opSeminorm Λ Tfin y := by
            rw [← Finset.sum_attach (s := xs.toFinset) (f := opSeminorm Λ Tfin)]
            apply Finset.sum_congr rfl; intro z _
            have hzΛ : z.1 ∈ Λ := hxs_mem z.1 (List.mem_toFinset.mp z.2)
            simp only [opSeminorm, hzΛ, ↓reduceDIte]
          rw [h1, hxs_fin]
        rw [hsum_eq] at htw_err
        have hψr_nn : 0 ≤ (ψ r)⁻¹ := inv_nonneg.mpr (le_trans zero_le_one (hψ_pos r))
        have hK1_nn : 0 ≤ K₁ := le_trans zero_le_one hK₁_ge1
        refine ⟨O_out, ?_⟩
        rw [hO_out_emb]
        calc opNorm (Tfin - seqTwirl xs Tfin)
            ≤ ∑ y ∈ Λ \ nbhd Λ S r, opSeminorm Λ Tfin y := htw_err
          _ ≤ (ψ r)⁻¹ * ∑ y ∈ Λ, ψ (setDist S {y}) * opSeminorm Λ Tfin y :=
              hnbhd_tail hS_ne (opSeminorm Λ Tfin) (opSeminorm_nonneg Λ Tfin) r
          _ ≤ (ψ r)⁻¹ * (K₁ ^ clsL.length * ∑ y ∈ Λ, ψ (setDist S {y}) * opSeminorm Λ (embedOp hS O) y) :=
              mul_le_mul_of_nonneg_left hlyap hψr_nn
          _ ≤ (ψ r)⁻¹ * (K₁ ^ M_cls * (2 * (S.card : ℝ) * opNorm O)) := by
              apply mul_le_mul_of_nonneg_left _ hψr_nn
              exact mul_le_mul (pow_le_pow_right₀ hK₁_ge1 hlenL) hinit
                (Finset.sum_nonneg fun y _ => mul_nonneg (le_trans zero_le_one (hψ_pos _)) (opSeminorm_nonneg Λ _ y))
                (pow_nonneg hK1_nn M_cls)
          _ = C' * (S.card : ℝ) * opNorm O * (ψ r)⁻¹ := by dsimp only [C']; ring
    constructor
    · -- Forward: `U_physᴴ * embedOp hS O * U_phys` along `classes_rev` with `W`!
      have hfold : U_physᴴ * embedOp hS O * U_phys =
          classes_rev.flatten.foldl (fun acc x => (W x)ᴴ * acc * W x) (embedOp hS O) := by
        rw [hrev_flatten]; exact foldl_conj_op W centers (embedOp hS O)
      rw [hfold]
      exact hphys_dir classes_rev W hrev_len hrev_ok
        (fun x hx => hWu x (List.mem_reverse.mp (hrev_flatten ▸ hx)))
        (fun x hx => hWapp x (List.mem_reverse.mp (hrev_flatten ▸ hx)))
    · -- Backward: `U_phys * embedOp hS O * U_physᴴ` along `classes` with `fun x => (W x)ᴴ`!
      have hfold : U_phys * embedOp hS O * U_physᴴ =
          classes.flatten.foldl (fun acc x => ((W x)ᴴ)ᴴ * acc * (W x)ᴴ) (embedOp hS O) := by
        simp only [Matrix.conjTranspose_conjTranspose]
        exact foldl_conj_op_rev W centers (embedOp hS O)
      have hWh_u : ∀ x ∈ centers, IsUnitaryMat (W x)ᴴ := fun x hx =>
        ⟨by rw [Matrix.conjTranspose_conjTranspose]; exact (hWu x hx).2,
         by rw [Matrix.conjTranspose_conjTranspose]; exact (hWu x hx).1⟩
      have hWh_app : ∀ x ∈ centers, ∀ k : ℕ, ∃ Wr' : Op d q (ball Λ x k),
          IsUnitaryMat Wr' ∧ opNorm ((W x)ᴴ - embedOp (Finset.filter_subset _ _) Wr') ≤ f k := fun x hx k => by
        obtain ⟨Wr, hWr_u, hWr_err⟩ := hWapp x hx k
        have hBk : ball Λ x k ⊆ Λ := Finset.filter_subset _ _
        refine ⟨Wrᴴ, ⟨by rw [Matrix.conjTranspose_conjTranspose]; exact hWr_u.2,
          by rw [Matrix.conjTranspose_conjTranspose]; exact hWr_u.1⟩, ?_⟩
        have hct : embedOp hBk Wrᴴ = (embedOp hBk Wr)ᴴ := (embedOp_conjTranspose hBk Wr).symm
        change opNorm ((W x)ᴴ - embedOp hBk Wrᴴ) ≤ f k
        rw [hct, ← Matrix.conjTranspose_sub, opNorm_conjTranspose]
        exact hWr_err
      rw [hfold]
      exact hphys_dir classes (fun x => (W x)ᴴ) hlen hcls_ok hWh_u hWh_app

end UnifiedSparseProduct

section Lemma31Main

/-- **Proof of Lemma 3.1 (Ordered sparse products — stretched-exponential and polynomial).** -/
theorem lem_3_1_ordered_sparse_products_proved {d q : ℕ} :
    (∀ (C c θ : ℝ), 0 < C → 0 < c → 0 < θ → θ ≤ 1 →
      ∃ (sep : ℕ), 1 ≤ sep ∧
        ∀ (M_cls : ℕ), 1 ≤ M_cls →
          ∃ (C' c' : ℝ), 0 < C' ∧ 0 < c' ∧
            ∀ (Λ S : Finset (Site d)) (hS : S ⊆ Λ) (classes : List (List (Site d))),
              classes.length ≤ M_cls →
              (∀ cls ∈ classes, cls.Nodup ∧ (∀ x ∈ cls, x ∈ Λ) ∧
                (∀ x ∈ cls, ∀ y ∈ cls, x ≠ y → sep ≤ l1Dist x y)) →
              let centers := classes.flatten
              (∀ (V Vinv : Site d → SuperOp d q Λ),
                (∀ x ∈ centers, IsDoubledUnitary (V x) ∧ IsDoubledUnitary (Vinv x) ∧
                  (V x).comp (Vinv x) = LinearMap.id ∧ (Vinv x).comp (V x) = LinearMap.id) →
                (∀ x ∈ centers, ∀ r : ℕ, ∃ Vr : SuperOp d q Λ,
                  IsDoubledUnitary Vr ∧
                  SuperOpSupportedIn (ball Λ x r) (Finset.filter_subset _ _) Vr ∧
                  superOpHSNorm (V x - Vr) ≤ C * Real.exp (-c * (r : ℝ) ^ θ)) →
                let U := centers.foldl (fun acc x => (V x).comp acc) LinearMap.id
                let Uinv := centers.reverse.foldl (fun acc x => (Vinv x).comp acc) LinearMap.id
                ∀ (Φ : SuperOp d q Λ), SuperOpSupportedIn S hS Φ → ∀ (r : ℕ),
                  (∃ Ψ₁ : SuperOp d q Λ,
                    SuperOpSupportedIn (nbhd Λ S r) (Finset.filter_subset _ _) Ψ₁ ∧
                    superOpHSNorm ((Uinv.comp (Φ.comp U)) - Ψ₁) ≤
                      C' * (S.card : ℝ) * superOpHSNorm Φ * Real.exp (-c' * (r : ℝ) ^ θ)) ∧
                  (∃ Ψ₂ : SuperOp d q Λ,
                    SuperOpSupportedIn (nbhd Λ S r) (Finset.filter_subset _ _) Ψ₂ ∧
                    superOpHSNorm ((U.comp (Φ.comp Uinv)) - Ψ₂) ≤
                      C' * (S.card : ℝ) * superOpHSNorm Φ * Real.exp (-c' * (r : ℝ) ^ θ))) ∧
              (∀ (W : Site d → Op d q Λ),
                (∀ x ∈ centers, IsUnitaryMat (W x)) →
                (∀ x ∈ centers, ∀ r : ℕ, ∃ Wr : Op d q (ball Λ x r),
                  IsUnitaryMat Wr ∧
                  opNorm (W x - embedOp (Finset.filter_subset _ _) Wr) ≤
                    C * Real.exp (-c * (r : ℝ) ^ θ)) →
                let U_phys := centers.foldl (fun acc x => W x * acc) 1
                ∀ (O : Op d q S) (r : ℕ),
                  (∃ O₁ : Op d q (nbhd Λ S r),
                    opNorm (U_physᴴ * embedOp hS O * U_phys -
                      embedOp (Finset.filter_subset _ _) O₁) ≤
                      C' * (S.card : ℝ) * opNorm O * Real.exp (-c' * (r : ℝ) ^ θ)) ∧
                  (∃ O₂ : Op d q (nbhd Λ S r),
                    opNorm (U_phys * embedOp hS O * U_physᴴ -
                      embedOp (Finset.filter_subset _ _) O₂) ≤
                      C' * (S.card : ℝ) * opNorm O * Real.exp (-c' * (r : ℝ) ^ θ)))) ∧
    (∀ (p_out : ℝ), 0 < p_out →
      ∃ (p_in : ℝ), p_out < p_in ∧
        ∀ (C : ℝ), 0 < C →
          ∃ (sep : ℕ), 1 ≤ sep ∧
            ∀ (M_cls : ℕ), 1 ≤ M_cls →
              ∃ (C' : ℝ), 0 < C' ∧
                ∀ (Λ S : Finset (Site d)) (hS : S ⊆ Λ) (classes : List (List (Site d))),
                  classes.length ≤ M_cls →
                  (∀ cls ∈ classes, cls.Nodup ∧ (∀ x ∈ cls, x ∈ Λ) ∧
                    (∀ x ∈ cls, ∀ y ∈ cls, x ≠ y → sep ≤ l1Dist x y)) →
                  let centers := classes.flatten
                  (∀ (V Vinv : Site d → SuperOp d q Λ),
                    (∀ x ∈ centers, IsDoubledUnitary (V x) ∧ IsDoubledUnitary (Vinv x) ∧
                      (V x).comp (Vinv x) = LinearMap.id ∧ (Vinv x).comp (V x) = LinearMap.id) →
                    (∀ x ∈ centers, ∀ r : ℕ, ∃ Vr : SuperOp d q Λ,
                      IsDoubledUnitary Vr ∧
                      SuperOpSupportedIn (ball Λ x r) (Finset.filter_subset _ _) Vr ∧
                      superOpHSNorm (V x - Vr) ≤ C * (1 + (r : ℝ)) ^ (-p_in)) →
                    let U := centers.foldl (fun acc x => (V x).comp acc) LinearMap.id
                    let Uinv := centers.reverse.foldl (fun acc x => (Vinv x).comp acc) LinearMap.id
                    ∀ (Φ : SuperOp d q Λ), SuperOpSupportedIn S hS Φ → ∀ (r : ℕ),
                      (∃ Ψ₁ : SuperOp d q Λ,
                        SuperOpSupportedIn (nbhd Λ S r) (Finset.filter_subset _ _) Ψ₁ ∧
                        superOpHSNorm ((Uinv.comp (Φ.comp U)) - Ψ₁) ≤
                          C' * (S.card : ℝ) * superOpHSNorm Φ * (1 + (r : ℝ)) ^ (-p_out)) ∧
                      (∃ Ψ₂ : SuperOp d q Λ,
                        SuperOpSupportedIn (nbhd Λ S r) (Finset.filter_subset _ _) Ψ₂ ∧
                        superOpHSNorm ((U.comp (Φ.comp Uinv)) - Ψ₂) ≤
                          C' * (S.card : ℝ) * superOpHSNorm Φ * (1 + (r : ℝ)) ^ (-p_out))) ∧
                  (∀ (W : Site d → Op d q Λ),
                    (∀ x ∈ centers, IsUnitaryMat (W x)) →
                    (∀ x ∈ centers, ∀ r : ℕ, ∃ Wr : Op d q (ball Λ x r),
                      IsUnitaryMat Wr ∧
                      opNorm (W x - embedOp (Finset.filter_subset _ _) Wr) ≤
                        C * (1 + (r : ℝ)) ^ (-p_in)) →
                    let U_phys := centers.foldl (fun acc x => W x * acc) 1
                    ∀ (O : Op d q S) (r : ℕ),
                      (∃ O₁ : Op d q (nbhd Λ S r),
                        opNorm (U_physᴴ * embedOp hS O * U_phys -
                          embedOp (Finset.filter_subset _ _) O₁) ≤
                          C' * (S.card : ℝ) * opNorm O * (1 + (r : ℝ)) ^ (-p_out)) ∧
                      (∃ O₂ : Op d q (nbhd Λ S r),
                        opNorm (U_phys * embedOp hS O * U_physᴴ -
                          embedOp (Finset.filter_subset _ _) O₂) ≤
                          C' * (S.card : ℝ) * opNorm O * (1 + (r : ℝ)) ^ (-p_out)))) := by
  constructor
  · -- Part 1: Stretched-exponential decay
    intro C c θ hC hc hθ0 hθ1
    let c' : ℝ := c / 8
    have hc' : 0 < c' := by positivity
    let f : ℕ → ℝ := fun r => C * Real.exp (-c * (r : ℝ) ^ θ)
    let ψ : ℕ → ℝ := fun r => Real.exp (c' * (r : ℝ) ^ θ)
    let w₀ : ℕ → ℝ := fun r => Real.exp (-(c / 4) * (r : ℝ) ^ θ)
    obtain ⟨K_t, hKt, hKt_bd⟩ := sum_Icc_stretched_exp_tail hc hθ0
    obtain ⟨A_e, hAe, hAe_bd⟩ := exp_neg_rpow_le_inv_poly hc' hθ0 (2 * d + 4)
    let C₂' : ℝ := (4 + 8 * C * Real.exp c) * K_t
    have htail' : ∀ (a b N : ℕ),
        ∑ k ∈ Finset.Icc (max a b) N, (if k = 0 then (4 : ℝ) else 8 * f (k - 1)) ≤
          C₂' * w₀ a * w₀ b := by
      intro a b N
      have hterm : ∀ k ∈ Finset.Icc (max a b) N,
          (if k = 0 then (4 : ℝ) else 8 * f (k - 1)) ≤
          (4 + 8 * C * Real.exp c) * Real.exp (-c * (k : ℝ) ^ θ) := by
        intro k _
        split_ifs with hk0
        · subst hk0
          simp only [Nat.cast_zero, Real.zero_rpow hθ0.ne', mul_zero, Real.exp_zero, mul_one]
          linarith [show 0 ≤ 8 * C * Real.exp c by positivity]
        · dsimp only [f]
          have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
          have hkr : (k : ℝ) ^ θ ≤ ((k - 1 : ℕ) : ℝ) ^ θ + 1 := by
            have heq : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
              exact_mod_cast (Nat.sub_add_cancel hk1).symm
            rw [heq]
            have h := rpow_add_le_add_rpow (Nat.cast_nonneg (k - 1)) zero_le_one hθ0 hθ1
            simpa [Real.one_rpow] using h
          have hexp : Real.exp (-c * ((k - 1 : ℕ) : ℝ) ^ θ) ≤
              Real.exp c * Real.exp (-c * (k : ℝ) ^ θ) := by
            rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
          calc 8 * (C * Real.exp (-c * ((k - 1 : ℕ) : ℝ) ^ θ))
              = 8 * C * Real.exp (-c * ((k - 1 : ℕ) : ℝ) ^ θ) := by ring
            _ ≤ 8 * C * (Real.exp c * Real.exp (-c * (k : ℝ) ^ θ)) :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
            _ ≤ (4 + 8 * C * Real.exp c) * Real.exp (-c * (k : ℝ) ^ θ) := by
                have h2 : 8 * C * Real.exp c ≤ 4 + 8 * C * Real.exp c := by linarith
                linarith [mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-c * (k : ℝ) ^ θ)).le]
      have hfac : Real.exp (-(c / 2) * ((max a b : ℕ) : ℝ) ^ θ) ≤ w₀ a * w₀ b := by
        dsimp only [w₀]; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have ha : (a : ℝ) ^ θ ≤ ((max a b : ℕ) : ℝ) ^ θ :=
          Real.rpow_le_rpow (Nat.cast_nonneg a) (by exact_mod_cast le_max_left a b) hθ0.le
        have hb : (b : ℝ) ^ θ ≤ ((max a b : ℕ) : ℝ) ^ θ :=
          Real.rpow_le_rpow (Nat.cast_nonneg b) (by exact_mod_cast le_max_right a b) hθ0.le
        nlinarith
      calc ∑ k ∈ Finset.Icc (max a b) N, (if k = 0 then (4 : ℝ) else 8 * f (k - 1))
          ≤ ∑ k ∈ Finset.Icc (max a b) N, (4 + 8 * C * Real.exp c) * Real.exp (-c * (k : ℝ) ^ θ) :=
            Finset.sum_le_sum hterm
        _ = (4 + 8 * C * Real.exp c) * ∑ k ∈ Finset.Icc (max a b) N, Real.exp (-c * (k : ℝ) ^ θ) := by
            rw [← Finset.mul_sum]
        _ ≤ (4 + 8 * C * Real.exp c) * (K_t * Real.exp (-(c / 2) * ((max a b : ℕ) : ℝ) ^ θ)) :=
            mul_le_mul_of_nonneg_left (hKt_bd (max a b) N) (by positivity)
        _ = C₂' * Real.exp (-(c / 2) * ((max a b : ℕ) : ℝ) ^ θ) := by dsimp only [C₂']; ring
        _ ≤ C₂' * (w₀ a * w₀ b) := mul_le_mul_of_nonneg_left hfac (by positivity)
        _ = C₂' * w₀ a * w₀ b := by ring
    have hwt_bd : ∀ n : ℕ, ψ n * w₀ n ≤ A_e * (1 + (n : ℝ)) ^ (-((2 * d + 4 : ℕ) : ℝ)) := fun n => by
      have heq : ψ n * w₀ n = Real.exp (-c' * (n : ℝ) ^ θ) := by
        dsimp only [ψ, w₀, c']; rw [← Real.exp_add]; congr 1; ring
      rw [heq]; exact hAe_bd n
    obtain ⟨sep, hsep1, hmain⟩ := unified_sparse_product_bound (q := q) f ψ w₀ C₂' A_e
      (fun _ => by dsimp only [f]; positivity)
      (fun a b hab => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
        have h1 := Real.rpow_le_rpow (Nat.cast_nonneg a) hab' hθ0.le
        nlinarith)) hC.le)
      (by simp [ψ, Real.zero_rpow hθ0.ne'])
      (fun n => Real.one_le_exp (by positivity))
      (fun a b hab => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg a) (by exact_mod_cast hab) hθ0.le) hc'.le))
      (fun a b => by
        dsimp only [ψ]; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have h := rpow_add_le_add_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b) hθ0 hθ1
        push_cast; nlinarith)
      (fun _ => (Real.exp_pos _).le) (by positivity) hAe htail' hwt_bd
    refine ⟨sep, hsep1, fun M_cls hM => ?_⟩
    obtain ⟨C', hC', hres⟩ := hmain M_cls hM
    refine ⟨C', c', hC', hc', fun Λ S hS classes hlen hcls_ok => ?_⟩
    have hinv_ψ : ∀ r : ℕ, (ψ r)⁻¹ = Real.exp (-c' * (r : ℝ) ^ θ) := fun r => by
      dsimp only [ψ]; rw [← Real.exp_neg]; congr 1; ring
    simpa only [hinv_ψ] using hres Λ S hS classes hlen hcls_ok
  · -- Part 2: Polynomial decay
    intro p_out hp_out
    let p_in : ℝ := 2 * p_out + 4 * (d : ℝ) + 12
    have hp_lt : p_out < p_in := by dsimp only [p_in]; linarith
    refine ⟨p_in, hp_lt, fun C hC => ?_⟩
    let α : ℝ := p_out + 2 * (d : ℝ) + 5
    have hα_pos : 0 < α := by positivity
    let f : ℕ → ℝ := fun r => C * (1 + (r : ℝ)) ^ (-p_in)
    let ψ : ℕ → ℝ := fun r => (1 + (r : ℝ)) ^ p_out
    let w₀ : ℕ → ℝ := fun r => (1 + (r : ℝ)) ^ (-α)
    let C₂ : ℝ := 2 * (4 + 8 * C * (2 : ℝ) ^ p_in)
    have htail : ∀ (a b N : ℕ),
        ∑ k ∈ Finset.Icc (max a b) N, (if k = 0 then (4 : ℝ) else 8 * f (k - 1)) ≤
          C₂ * w₀ a * w₀ b := by
      intro a b N
      have hterm : ∀ k ∈ Finset.Icc (max a b) N,
          (if k = 0 then (4 : ℝ) else 8 * f (k - 1)) ≤
          (4 + 8 * C * (2 : ℝ) ^ p_in) * (1 + (k : ℝ)) ^ (-p_in) := by
        intro k _
        split_ifs with hk0
        · subst hk0
          simp only [Nat.cast_zero, add_zero, Real.one_rpow, mul_one]
          linarith [show 0 ≤ 8 * C * (2 : ℝ) ^ p_in by positivity]
        · dsimp only [f]
          have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
          have h1k : 1 + (k : ℝ) ≤ 2 * (1 + ((k - 1 : ℕ) : ℝ)) := by
            have heq : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
              exact_mod_cast (Nat.sub_add_cancel hk1).symm
            linarith
          have hpos_km : (0 : ℝ) < 1 + ((k - 1 : ℕ) : ℝ) := by positivity
          have hpos_k : (0 : ℝ) < 1 + (k : ℝ) := by positivity
          have hpow : (1 + ((k - 1 : ℕ) : ℝ)) ^ (-p_in) ≤
              (2 : ℝ) ^ p_in * (1 + (k : ℝ)) ^ (-p_in) := by
            rw [Real.rpow_neg hpos_km.le, Real.rpow_neg hpos_k.le]
            have h1 : (1 + (k : ℝ)) ^ p_in ≤ (2 * (1 + ((k - 1 : ℕ) : ℝ))) ^ p_in :=
              Real.rpow_le_rpow hpos_k.le h1k (by positivity)
            rw [Real.mul_rpow (by norm_num) hpos_km.le] at h1
            rw [inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hpos_km _)]
            calc (1 : ℝ) = (1 + (k : ℝ)) ^ p_in * ((1 + (k : ℝ)) ^ p_in)⁻¹ :=
                  (mul_inv_cancel₀ (Real.rpow_pos_of_pos hpos_k _).ne').symm
              _ ≤ ((2 : ℝ) ^ p_in * (1 + ((k - 1 : ℕ) : ℝ)) ^ p_in) * ((1 + (k : ℝ)) ^ p_in)⁻¹ :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = ((2 : ℝ) ^ p_in * ((1 + (k : ℝ)) ^ p_in)⁻¹) * (1 + ((k - 1 : ℕ) : ℝ)) ^ p_in := by ring
          calc 8 * (C * (1 + ((k - 1 : ℕ) : ℝ)) ^ (-p_in))
              ≤ 8 * C * ((2 : ℝ) ^ p_in * (1 + (k : ℝ)) ^ (-p_in)) := by
                have := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ 8 * C); linarith
            _ ≤ (4 + 8 * C * (2 : ℝ) ^ p_in) * (1 + (k : ℝ)) ^ (-p_in) := by
                have h2 : 8 * C * (2 : ℝ) ^ p_in ≤ 4 + 8 * C * (2 : ℝ) ^ p_in := by linarith
                linarith [mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hpos_k (-p_in)).le]
      have hfac : (1 + ((max a b : ℕ) : ℝ)) ^ (-(p_in - 2)) ≤ w₀ a * w₀ b := by
        dsimp only [w₀]
        have hpos_m : (0 : ℝ) < 1 + ((max a b : ℕ) : ℝ) := by positivity
        have hpos_a : (0 : ℝ) < 1 + (a : ℝ) := by positivity
        have hpos_b : (0 : ℝ) < 1 + (b : ℝ) := by positivity
        have hsplit : (1 + ((max a b : ℕ) : ℝ)) ^ (-(p_in - 2)) =
            (1 + ((max a b : ℕ) : ℝ)) ^ (-α) * (1 + ((max a b : ℕ) : ℝ)) ^ (-α) := by
          rw [← Real.rpow_add hpos_m]; congr 1; dsimp only [p_in, α]; ring
        rw [hsplit]
        have ha : (1 + ((max a b : ℕ) : ℝ)) ^ (-α) ≤ (1 + (a : ℝ)) ^ (-α) := by
          rw [Real.rpow_neg hpos_m.le, Real.rpow_neg hpos_a.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hpos_a _)
            (Real.rpow_le_rpow hpos_a.le (by exact_mod_cast Nat.add_le_add_left (le_max_left a b) 1) hα_pos.le)
        have hb : (1 + ((max a b : ℕ) : ℝ)) ^ (-α) ≤ (1 + (b : ℝ)) ^ (-α) := by
          rw [Real.rpow_neg hpos_m.le, Real.rpow_neg hpos_b.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hpos_b _)
            (Real.rpow_le_rpow hpos_b.le (by exact_mod_cast Nat.add_le_add_left (le_max_right a b) 1) hα_pos.le)
        exact mul_le_mul ha hb (by positivity) (by positivity)
      calc ∑ k ∈ Finset.Icc (max a b) N, (if k = 0 then (4 : ℝ) else 8 * f (k - 1))
          ≤ ∑ k ∈ Finset.Icc (max a b) N, (4 + 8 * C * (2 : ℝ) ^ p_in) * (1 + (k : ℝ)) ^ (-p_in) :=
            Finset.sum_le_sum hterm
        _ = (4 + 8 * C * (2 : ℝ) ^ p_in) * ∑ k ∈ Finset.Icc (max a b) N, (1 + (k : ℝ)) ^ (-p_in) := by
            rw [← Finset.mul_sum]
        _ ≤ (4 + 8 * C * (2 : ℝ) ^ p_in) * (2 * (1 + ((max a b : ℕ) : ℝ)) ^ (-(p_in - 2))) :=
            mul_le_mul_of_nonneg_left (sum_Icc_poly_tail (by dsimp only [p_in]; linarith) (max a b) N)
              (by positivity)
        _ = C₂ * (1 + ((max a b : ℕ) : ℝ)) ^ (-(p_in - 2)) := by dsimp only [C₂]; ring
        _ ≤ C₂ * (w₀ a * w₀ b) := mul_le_mul_of_nonneg_left hfac (by positivity)
        _ = C₂ * w₀ a * w₀ b := by ring
    have hwt_bd : ∀ n : ℕ, ψ n * w₀ n ≤ 1 * (1 + (n : ℝ)) ^ (-((2 * d + 4 : ℕ) : ℝ)) := fun n => by
      dsimp only [ψ, w₀]
      have hpos : (0 : ℝ) < 1 + (n : ℝ) := by positivity
      rw [← Real.rpow_add hpos, one_mul]
      have h1 : (1 : ℝ) ≤ 1 + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by dsimp only [α]; push_cast; linarith)
    obtain ⟨sep, hsep1, hmain⟩ := unified_sparse_product_bound (q := q) f ψ w₀ C₂ 1
      (fun _ => by dsimp only [f]; positivity)
      (fun a b hab => mul_le_mul_of_nonneg_left (by
        have hpa : (0 : ℝ) < 1 + (a : ℝ) := by positivity
        have hpb : (0 : ℝ) < 1 + (b : ℝ) := by positivity
        rw [Real.rpow_neg hpa.le, Real.rpow_neg hpb.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hpa _)
          (Real.rpow_le_rpow hpa.le (by exact_mod_cast Nat.add_le_add_left hab 1) (by positivity))) hC.le)
      (by simp [ψ])
      (fun n => Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) hp_out.le)
      (fun a b hab => Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast Nat.add_le_add_left hab 1) hp_out.le)
      (fun a b => by
        dsimp only [ψ]; rw [← Real.mul_rpow (by positivity) (by positivity)]
        apply Real.rpow_le_rpow (by positivity) _ hp_out.le
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b])
      (fun _ => by dsimp only [w₀]; positivity) (by positivity) zero_lt_one htail hwt_bd
    refine ⟨sep, hsep1, fun M_cls hM => ?_⟩
    obtain ⟨C', hC', hres⟩ := hmain M_cls hM
    refine ⟨C', hC', fun Λ S hS classes hlen hcls_ok => ?_⟩
    have hinv_ψ : ∀ r : ℕ, (ψ r)⁻¹ = (1 + (r : ℝ)) ^ (-p_out) := fun r => by
      dsimp only [ψ]; rw [Real.rpow_neg (by positivity)]
    simpa only [hinv_ψ] using hres Λ S hS classes hlen hcls_ok

end Lemma31Main

end QuantumThermalization
