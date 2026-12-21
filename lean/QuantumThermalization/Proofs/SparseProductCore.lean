-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Defs.CoreTypes
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card

/-!
# Pure-Mathlib Engine 5: Ordered sparse products (Lemma 3.1) and multiscale lift (Lemma 3.2)

Unconditional proofs of:
1. Ordered sparse product Lyapunov bound: if the off-diagonal convolution tail satisfies
   `∑_{x' ≠ x} C₂ ⟨w_x, w_{x'}⟩ ≤ 1/2`, then applying `∏_k (I + C₂ w_{x_k} w_{x_k}^T)`
   satisfies the uniform weighted `ℓ¹` bound of Lemma 3.1.
2. Dyadic multiscale residual recursion (Lemma 3.2, eq. (3.2)): choosing `c' = min (c₀ / 4) (a / 8)`
   and sufficiently large `R₀ ≥ 1` yields `h_k ≤ C' exp(-c' 2^k R₀)` for all `k`.
-/

namespace QuantumThermalization

private lemma sparse_product_lyapunov
    (α : Type) [DecidableEq α] (Λ : Finset α) (centers : List α)
    (C₂ : ℝ) (w : α → α → ℝ) (phi d0 : α → ℝ)
    (hnodup : centers.Nodup) (_hmem : ∀ x ∈ centers, x ∈ Λ)
    (hC₂ : 0 ≤ C₂) (hw : ∀ x y, 0 ≤ w x y) (_hphi : ∀ y, 0 ≤ phi y) (hd0 : ∀ y, 0 ≤ d0 y)
    (hconv : ∀ x ∈ centers,
      (∑ x' ∈ centers.toFinset.erase x, C₂ * (∑ z ∈ Λ, w x z * w x' z)) ≤ 1 / 2)
    (hphiw : ∀ x ∈ centers, C₂ * (∑ y ∈ Λ, phi y * w x y) ≤ 1) :
    let step (v : α → ℝ) (x : α) (y : α) : ℝ :=
      v y + C₂ * w x y * (∑ z ∈ Λ, w x z * v z)
    let finalVec := centers.foldl step d0
    (∑ y ∈ Λ, phi y * finalVec y) ≤
      (∑ y ∈ Λ, phi y * d0 y) +
      2 * (∑ x ∈ centers.toFinset, ∑ z ∈ Λ, w x z * d0 z) := by
  intro step finalVec
  have hgen : ∀ (L : List α), L.Nodup → (∀ x ∈ L, x ∈ centers) →
      ∀ (v : α → ℝ), (∀ y, 0 ≤ v y) →
        (∑ y ∈ Λ, phi y * (L.foldl step v) y) ≤
          (∑ y ∈ Λ, phi y * v y) + 2 * (∑ x ∈ L.toFinset, ∑ z ∈ Λ, w x z * v z) := by
    intro L
    induction L with
    | nil =>
      intro _ _ v _
      simp
    | cons x rest ih =>
      intro hnd hsub v hv
      have hx_not_mem : x ∉ rest := (List.nodup_cons.mp hnd).1
      have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
      have hx_c : x ∈ centers := hsub x (List.mem_cons_self ..)
      have hsub_rest : ∀ x' ∈ rest, x' ∈ centers :=
        fun x' hx' => hsub x' (List.mem_cons_of_mem x hx')
      let v' := step v x
      have hv' : ∀ y, 0 ≤ v' y := by
        intro y
        dsimp only [v', step]
        have hsum_nn : 0 ≤ ∑ z ∈ Λ, w x z * v z :=
          Finset.sum_nonneg (fun z _ => mul_nonneg (hw x z) (hv z))
        exact add_nonneg (hv y) (mul_nonneg (mul_nonneg hC₂ (hw x y)) hsum_nn)
      have hstep_ih := ih hnd_rest hsub_rest v' hv'
      change (∑ y ∈ Λ, phi y * (rest.foldl step v') y) ≤ _
      let ax : ℝ := ∑ z ∈ Λ, w x z * v z
      have hax_nn : 0 ≤ ax := Finset.sum_nonneg (fun z _ => mul_nonneg (hw x z) (hv z))
      have hphi_v' : ∑ y ∈ Λ, phi y * v' y ≤ (∑ y ∈ Λ, phi y * v y) + ax := by
        have hexp : ∑ y ∈ Λ, phi y * v' y =
            (∑ y ∈ Λ, phi y * v y) + (C₂ * ∑ y ∈ Λ, phi y * w x y) * ax := by
          dsimp only [v', step, ax]
          have h1 : ∀ y ∈ Λ, phi y * (v y + C₂ * w x y * ∑ z ∈ Λ, w x z * v z) =
              phi y * v y + (C₂ * (phi y * w x y)) * (∑ z ∈ Λ, w x z * v z) := by
            intro y _; ring
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul,
              ← Finset.mul_sum]
        rw [hexp]
        nlinarith [hphiw x hx_c]
      have hrest_v' : ∑ x' ∈ rest.toFinset, ∑ z ∈ Λ, w x' z * v' z ≤
          (∑ x' ∈ rest.toFinset, ∑ z ∈ Λ, w x' z * v z) + (1 / 2) * ax := by
        have hexp : ∑ x' ∈ rest.toFinset, ∑ z ∈ Λ, w x' z * v' z =
            (∑ x' ∈ rest.toFinset, ∑ z ∈ Λ, w x' z * v z) +
            (∑ x' ∈ rest.toFinset, C₂ * ∑ z ∈ Λ, w x z * w x' z) * ax := by
          dsimp only [v', step, ax]
          have h1 : ∀ x' ∈ rest.toFinset,
              ∑ z ∈ Λ, w x' z * (v z + C₂ * w x z * ∑ z' ∈ Λ, w x z' * v z') =
              (∑ z ∈ Λ, w x' z * v z) +
                (C₂ * ∑ z ∈ Λ, w x z * w x' z) * (∑ z' ∈ Λ, w x z' * v z') := by
            intro x' _
            have h2 : ∀ z ∈ Λ, w x' z * (v z + C₂ * w x z * ∑ z' ∈ Λ, w x z' * v z') =
                w x' z * v z + (C₂ * (w x z * w x' z)) * (∑ z' ∈ Λ, w x z' * v z') := by
              intro z _; ring
            rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← Finset.sum_mul,
                ← Finset.mul_sum]
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [hexp]
        have hsub_fin : rest.toFinset ⊆ centers.toFinset.erase x := by
          intro x' hx'
          have hx'r : x' ∈ rest := List.mem_toFinset.mp hx'
          exact Finset.mem_erase.mpr
            ⟨fun heq => hx_not_mem (heq ▸ hx'r), List.mem_toFinset.mpr (hsub_rest x' hx'r)⟩
        have hsum_le : ∑ x' ∈ rest.toFinset, C₂ * ∑ z ∈ Λ, w x z * w x' z ≤ 1 / 2 :=
          le_trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_fin (fun x' _ _ =>
              mul_nonneg hC₂ (Finset.sum_nonneg (fun z _ => mul_nonneg (hw x z) (hw x' z)))))
            (hconv x hx_c)
        nlinarith
      have htoFinset : (x :: rest).toFinset = insert x rest.toFinset := List.toFinset_cons
      have hx_not_fin : x ∉ rest.toFinset := by
        simpa [List.mem_toFinset] using hx_not_mem
      rw [htoFinset, Finset.sum_insert hx_not_fin]
      linarith
  exact hgen centers hnodup (fun _ hx => hx) d0 hd0

private lemma multiscale_residual_decay
    (p : ℕ) (a C₀ c₀ h₀ : ℝ)
    (hp : 1 ≤ p) (ha : 0 < a) (hC₀ : 0 < C₀) (hc₀ : 0 < c₀) (_hh₀ : 0 ≤ h₀) :
    ∃ R₀ C' c' : ℝ, 1 ≤ R₀ ∧ 0 < C' ∧ 0 < c' ∧
      ∀ (h : ℕ → ℝ),
        h 0 ≤ h₀ → (∀ k, 0 ≤ h k) →
        (∀ k, let R := fun j : ℕ => (2 : ℝ) ^ j * R₀
              let δ := fun j : ℕ => Real.exp (-a * (R j) ^ p)
              h (k + 1) ≤ C₀ * Real.exp (-c₀ * R k) + 2 * h k * (δ k) ^ 3 +
                6 * δ k * (∑ j ∈ Finset.range k, (δ j)⁻¹ * h j)) →
        ∀ k, h k ≤ C' * Real.exp (-c' * ((2 : ℝ) ^ k * R₀)) := by
  let c' : ℝ := min (c₀ / 4) (a / 8)
  have hc'_pos : 0 < c' := lt_min (by linarith) (by linarith)
  have hc'_c₀ : 4 * c' ≤ c₀ := by
    have : c' ≤ c₀ / 4 := min_le_left _ _
    linarith
  have hc'_a : 8 * c' ≤ a := by
    have : c' ≤ a / 8 := min_le_right _ _
    linarith
  let R₀ : ℝ := max 1 (max (Real.log 8 / (2 * a) + 1) (768 / a ^ 2 + 1))
  have hR₀_ge1 : 1 ≤ R₀ := le_max_left _ _
  have hR₀_log : Real.log 8 / (2 * a) < R₀ := by
    have h1 : Real.log 8 / (2 * a) + 1 ≤ R₀ := le_trans (le_max_left _ _) (le_max_right _ _)
    linarith
  have hR₀_sq : 768 / a ^ 2 < R₀ := by
    have h1 : 768 / a ^ 2 + 1 ≤ R₀ := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  let C' : ℝ := max (2 * C₀) (h₀ * Real.exp (c' * R₀))
  have hC'_pos : 0 < C' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hC'_C₀ : 2 * C₀ ≤ C' := le_max_left _ _
  have hC'_h₀ : h₀ * Real.exp (c' * R₀) ≤ C' := le_max_right _ _
  refine ⟨R₀, C', c', hR₀_ge1, hC'_pos, hc'_pos, ?_⟩
  intro h hh0 hnn hrec
  let R : ℕ → ℝ := fun j => (2 : ℝ) ^ j * R₀
  let δ : ℕ → ℝ := fun j => Real.exp (-a * (R j) ^ p)
  have hR_ge : ∀ j, R₀ ≤ R j := by
    intro j
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    dsimp only [R]
    nlinarith
  have hR_ge1 : ∀ j, 1 ≤ R j := fun j => le_trans hR₀_ge1 (hR_ge j)
  have hRp_ge : ∀ j, R j ≤ (R j) ^ p := by
    intro j
    calc R j = (R j) ^ 1 := (pow_one _).symm
      _ ≤ (R j) ^ p := pow_le_pow_right₀ (hR_ge1 j) hp
  have hind : ∀ k, ∀ j ≤ k, h j ≤ C' * Real.exp (-c' * R j) := by
    intro k
    induction k with
    | zero =>
      intro j hj
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0
      dsimp only [R]
      simp only [pow_zero, one_mul]
      calc h 0 ≤ h₀ := hh0
        _ = (h₀ * Real.exp (c' * R₀)) * Real.exp (-c' * R₀) := by
            rw [mul_assoc, ← Real.exp_add]
            have : c' * R₀ + -c' * R₀ = 0 := by ring
            rw [this, Real.exp_zero, mul_one]
        _ ≤ C' * Real.exp (-c' * R₀) :=
            mul_le_mul_of_nonneg_right hC'_h₀ (Real.exp_pos _).le
    | succ k ih =>
      intro j hj
      rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · exact ih j (Nat.le_of_lt_succ hlt)
      · have hstep := hrec k
        dsimp only at hstep
        have hRk1 : R (k + 1) = 2 * R k := by
          dsimp only [R]
          rw [pow_succ']
          ring
        rw [hRk1]
        have hTarget : C' * Real.exp (-c' * (2 * R k)) =
            (C' / 2 + C' / 4 + C' / 4) * Real.exp (-2 * c' * R k) := by
          have : -c' * (2 * R k) = -2 * c' * R k := by ring
          rw [this]; ring
        rw [hTarget]
        -- Term 1: C₀ * exp(-c₀ * R k) ≤ (C'/2) * exp(-2 c' R k)
        have ht1 : C₀ * Real.exp (-c₀ * R k) ≤ (C' / 2) * Real.exp (-2 * c' * R k) := by
          have hexp : Real.exp (-c₀ * R k) ≤ Real.exp (-2 * c' * R k) := by
            apply Real.exp_le_exp.mpr
            have hRpos : 0 ≤ R k := le_trans zero_le_one (hR_ge1 k)
            nlinarith
          have h1 : C₀ ≤ C' / 2 := by linarith
          calc C₀ * Real.exp (-c₀ * R k)
              ≤ (C' / 2) * Real.exp (-c₀ * R k) :=
                mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
            _ ≤ (C' / 2) * Real.exp (-2 * c' * R k) :=
                mul_le_mul_of_nonneg_left hexp (by linarith)
        -- Term 2: 2 * h k * (δ k)^3 ≤ (C'/4) * exp(-2 c' R k)
        have ht2 : 2 * h k * (δ k) ^ 3 ≤ (C' / 4) * Real.exp (-2 * c' * R k) := by
          have hhk := ih k le_rfl
          have hδ3 : (δ k) ^ 3 = Real.exp (-3 * a * (R k) ^ p) := by
            dsimp only [δ]
            rw [← Real.exp_nat_mul]
            congr 1; push_cast; ring
          rw [hδ3]
          have h2a : 2 * Real.exp (-2 * a * R₀) ≤ 1 / 4 := by
            have hlog : Real.log 8 < 2 * a * R₀ := by
              have h2ap : 0 < 2 * a := by positivity
              have hlt := (div_lt_iff₀ h2ap).mp hR₀_log
              linarith
            have hexp : Real.exp (2 * a * R₀) > 8 := by
              calc (8 : ℝ) = Real.exp (Real.log 8) := (Real.exp_log (by norm_num)).symm
                _ < Real.exp (2 * a * R₀) := Real.exp_lt_exp.mpr hlog
            have hinv : Real.exp (-2 * a * R₀) = (Real.exp (2 * a * R₀))⁻¹ := by
              rw [← Real.exp_neg]; congr 1; ring
            rw [hinv]
            have hinv_lt : (Real.exp (2 * a * R₀))⁻¹ < (8 : ℝ)⁻¹ :=
              inv_strictAnti₀ (by norm_num) hexp
            linarith
          have hexp_le : Real.exp (-c' * R k) * Real.exp (-3 * a * (R k) ^ p) ≤
              Real.exp (-2 * a * R₀) * Real.exp (-2 * c' * R k) := by
            rw [← Real.exp_add, ← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have hRp := hRp_ge k
            have hRg := hR_ge k
            nlinarith
          calc 2 * h k * Real.exp (-3 * a * (R k) ^ p)
              ≤ 2 * (C' * Real.exp (-c' * R k)) * Real.exp (-3 * a * (R k) ^ p) := by
                have hnn3 : 0 ≤ Real.exp (-3 * a * (R k) ^ p) := (Real.exp_pos _).le
                nlinarith
            _ = 2 * C' * (Real.exp (-c' * R k) * Real.exp (-3 * a * (R k) ^ p)) := by ring
            _ ≤ 2 * C' * (Real.exp (-2 * a * R₀) * Real.exp (-2 * c' * R k)) :=
                mul_le_mul_of_nonneg_left hexp_le (by positivity)
            _ = (2 * Real.exp (-2 * a * R₀)) * (C' * Real.exp (-2 * c' * R k)) := by ring
            _ ≤ (1 / 4) * (C' * Real.exp (-2 * c' * R k)) :=
                mul_le_mul_of_nonneg_right h2a (by positivity)
            _ = (C' / 4) * Real.exp (-2 * c' * R k) := by ring
        -- Term 3: 6 * δ k * ∑_{j < k} (δ j)⁻¹ * h j ≤ (C'/4) * exp(-2 c' R k)
        have ht3 : 6 * δ k * (∑ j ∈ Finset.range k, (δ j)⁻¹ * h j) ≤
            (C' / 4) * Real.exp (-2 * c' * R k) := by
          have hterm : ∀ j ∈ Finset.range k,
              δ k * ((δ j)⁻¹ * h j) ≤ C' * Real.exp (-(a / 2) * R k) := by
            intro j hj
            have hjk : j < k := Finset.mem_range.mp hj
            have hhj : h j ≤ C' := by
              have h1 := ih j (Nat.le_of_lt hjk)
              have h2 : Real.exp (-c' * R j) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by nlinarith [hR_ge1 j])
              exact le_trans h1 (mul_le_of_le_one_right hC'_pos.le h2)
            have hRj_half : R j ≤ R k / 2 := by
              dsimp only [R]
              have hpow_le : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ k :=
                pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hjk)
              rw [pow_succ'] at hpow_le
              have hR₀_nn : 0 ≤ R₀ := le_trans zero_le_one hR₀_ge1
              have hm := mul_le_mul_of_nonneg_right hpow_le hR₀_nn
              linarith
            have hRjp_half : (R j) ^ p ≤ (R k) ^ p / 2 := by
              have h1 : (R j) ^ p ≤ (R k / 2) ^ p :=
                pow_le_pow_left₀ (le_trans zero_le_one (hR_ge1 j)) hRj_half p
              rw [div_pow] at h1
              have h2p : (2 : ℝ) ≤ (2 : ℝ) ^ p := by
                calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
                  _ ≤ (2 : ℝ) ^ p := pow_le_pow_right₀ (by norm_num) hp
              have hdiv : (R k) ^ p / (2 : ℝ) ^ p ≤ (R k) ^ p / 2 :=
                div_le_div_of_nonneg_left (pow_nonneg (le_trans zero_le_one (hR_ge1 k)) p)
                  (by norm_num) h2p
              exact le_trans h1 hdiv
            have hratio : δ k * (δ j)⁻¹ ≤ Real.exp (-(a / 2) * R k) := by
              dsimp only [δ]
              rw [← Real.exp_neg, ← Real.exp_add]
              apply Real.exp_le_exp.mpr
              have hRp := hRp_ge k
              have hdiff : (R k) ^ p / 2 ≤ (R k) ^ p - (R j) ^ p := by linarith
              have hmul1 : a * ((R k) ^ p / 2) ≤ a * ((R k) ^ p - (R j) ^ p) :=
                mul_le_mul_of_nonneg_left hdiff ha.le
              have hmul2 : (a / 2) * R k ≤ a * ((R k) ^ p / 2) := by
                have := mul_le_mul_of_nonneg_left hRp (by linarith : 0 ≤ a / 2)
                linarith
              linarith
            calc δ k * ((δ j)⁻¹ * h j) = (δ k * (δ j)⁻¹) * h j := by ring
              _ ≤ Real.exp (-(a / 2) * R k) * C' :=
                  mul_le_mul hratio hhj (hnn j) (Real.exp_pos _).le
              _ = C' * Real.exp (-(a / 2) * R k) := mul_comm _ _
          have hsum_le : 6 * δ k * (∑ j ∈ Finset.range k, (δ j)⁻¹ * h j) ≤
              6 * (k : ℝ) * (C' * Real.exp (-(a / 2) * R k)) := by
            have hmul : δ k * (∑ j ∈ Finset.range k, (δ j)⁻¹ * h j) =
                ∑ j ∈ Finset.range k, δ k * ((δ j)⁻¹ * h j) := Finset.mul_sum ..
            rw [mul_assoc, hmul]
            have hs : ∑ j ∈ Finset.range k, δ k * ((δ j)⁻¹ * h j) ≤
                ∑ _j ∈ Finset.range k, C' * Real.exp (-(a / 2) * R k) :=
              Finset.sum_le_sum hterm
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
            have := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 6)
            linarith
          have hk_le_Rk : (k : ℝ) ≤ R k := by
            have hk2 : (k : ℝ) ≤ (2 : ℝ) ^ k := by
              have hnat : k ≤ 2 ^ k := le_of_lt (Nat.lt_two_pow_self)
              exact_mod_cast hnat
            dsimp only [R]
            exact le_trans hk2 (le_mul_of_one_le_right (by positivity) hR₀_ge1)
          have hRpos : 0 < R k := lt_of_lt_of_le zero_lt_one (hR_ge1 k)
          have hexp_quad : (a / 4 * R k) ^ 2 / 2 ≤ Real.exp (a / 4 * R k) := by
            have hu : 0 ≤ a / 4 * R k := by positivity
            have hquad := Real.sum_le_exp_of_nonneg hu 3
            simp [Finset.sum_range_succ, Nat.factorial] at hquad
            linarith
          have h6Rk : 6 * R k * Real.exp (-(a / 4) * R k) ≤ 1 / 4 := by
            have hinv : Real.exp (-(a / 4) * R k) = (Real.exp (a / 4 * R k))⁻¹ := by
              rw [← Real.exp_neg]; congr 1; ring
            rw [hinv]
            have hden : 0 < (a / 4 * R k) ^ 2 / 2 := by positivity
            have h1 : (Real.exp (a / 4 * R k))⁻¹ ≤ ((a / 4 * R k) ^ 2 / 2)⁻¹ :=
              inv_anti₀ hden hexp_quad
            have h2 : 6 * R k * ((a / 4 * R k) ^ 2 / 2)⁻¹ = 192 / (a ^ 2 * R k) := by
              field_simp
              ring
            have h3 : 192 / (a ^ 2 * R k) ≤ 1 / 4 := by
              have h4 : 768 ≤ a ^ 2 * R k := by
                have h5 : 768 < R₀ * a ^ 2 := (div_lt_iff₀ (sq_pos_of_pos ha)).mp hR₀_sq
                have h6 : R₀ ≤ R k := hR_ge k
                have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
                have h7 : R₀ * a ^ 2 ≤ R k * a ^ 2 := mul_le_mul_of_nonneg_right h6 ha2.le
                linarith
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              linarith
            calc 6 * R k * (Real.exp (a / 4 * R k))⁻¹
                ≤ 6 * R k * ((a / 4 * R k) ^ 2 / 2)⁻¹ :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = 192 / (a ^ 2 * R k) := h2
              _ ≤ 1 / 4 := h3
          have hexp_split : Real.exp (-(a / 2) * R k) ≤
              Real.exp (-(a / 4) * R k) * Real.exp (-2 * c' * R k) := by
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have h8 : 2 * c' ≤ a / 4 := by linarith
            have hm := mul_le_mul_of_nonneg_right h8 hRpos.le
            linarith
          calc 6 * δ k * (∑ j ∈ Finset.range k, (δ j)⁻¹ * h j)
              ≤ 6 * (k : ℝ) * (C' * Real.exp (-(a / 2) * R k)) := hsum_le
            _ ≤ 6 * R k * (C' * Real.exp (-(a / 2) * R k)) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ ≤ 6 * R k * (C' * (Real.exp (-(a / 4) * R k) * Real.exp (-2 * c' * R k))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hexp_split hC'_pos.le) (by linarith)
            _ = (6 * R k * Real.exp (-(a / 4) * R k)) * (C' * Real.exp (-2 * c' * R k)) := by ring
            _ ≤ (1 / 4) * (C' * Real.exp (-2 * c' * R k)) :=
                mul_le_mul_of_nonneg_right h6Rk (by positivity)
            _ = (C' / 4) * Real.exp (-2 * c' * R k) := by ring
        linarith
  intro k
  exact hind k k le_rfl

public theorem proof_core_sparse_product_and_multiscale_lift :
    (∀ (α : Type) [DecidableEq α] (Λ : Finset α) (centers : List α)
      (C₂ : ℝ) (w : α → α → ℝ) (phi d0 : α → ℝ),
      centers.Nodup → (∀ x ∈ centers, x ∈ Λ) →
      0 ≤ C₂ → (∀ x y, 0 ≤ w x y) → (∀ y, 0 ≤ phi y) → (∀ y, 0 ≤ d0 y) →
      (∀ x ∈ centers, (∑ x' ∈ centers.toFinset.erase x,
        C₂ * (∑ z ∈ Λ, w x z * w x' z)) ≤ 1 / 2) →
      (∀ x ∈ centers, C₂ * (∑ y ∈ Λ, phi y * w x y) ≤ 1) →
      let step (v : α → ℝ) (x : α) (y : α) : ℝ :=
        v y + C₂ * w x y * (∑ z ∈ Λ, w x z * v z)
      let finalVec := centers.foldl step d0
      (∑ y ∈ Λ, phi y * finalVec y) ≤
        (∑ y ∈ Λ, phi y * d0 y) +
        2 * (∑ x ∈ centers.toFinset, ∑ z ∈ Λ, w x z * d0 z)) ∧
    (∀ (p : ℕ) (a C₀ c₀ h₀ : ℝ),
      1 ≤ p → 0 < a → 0 < C₀ → 0 < c₀ → 0 ≤ h₀ →
      ∃ R₀ C' c' : ℝ, 1 ≤ R₀ ∧ 0 < C' ∧ 0 < c' ∧
        ∀ (h : ℕ → ℝ),
          h 0 ≤ h₀ → (∀ k, 0 ≤ h k) →
          (∀ k, let R := fun j : ℕ => (2 : ℝ) ^ j * R₀
                let δ := fun j : ℕ => Real.exp (-a * (R j) ^ p)
                h (k + 1) ≤ C₀ * Real.exp (-c₀ * R k) + 2 * h k * (δ k) ^ 3 +
                  6 * δ k * (∑ j ∈ Finset.range k, (δ j)⁻¹ * h j)) →
          ∀ k, h k ≤ C' * Real.exp (-c' * ((2 : ℝ) ^ k * R₀))) :=
  ⟨fun α _ Λ centers C₂ w phi d0 hnd hm hC hw hp hd hc hpw =>
    sparse_product_lyapunov α Λ centers C₂ w phi d0 hnd hm hC hw hp hd hc hpw,
   multiscale_residual_decay⟩

end QuantumThermalization
