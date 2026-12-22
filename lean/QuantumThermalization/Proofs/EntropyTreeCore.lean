-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Defs.CoreTypes
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import QuantumThermalization.Proofs.LatticeCore

/-!
# Pure-Mathlib Engine 6: Excitation comparison (Prop 4.2), binary-tree entropy splitting (Prop 6.3), and typical-projection limit (Thm 7.2)

Unconditional proofs on any `CommutingExcitationSpace d Λ`:
1. Ball-excitation projection identities `Q_x V_{x,s} = Q_x`,
   `‖V_{x,s} v‖₂² ≤ ∑_{i ∈ B_x(s)} ‖Q_i v‖₂²`, and
   `∑_{x ∈ Λ} ‖V_{x,s} v‖₂² ≤ (2s + 1)^d ⟨v, N v⟩`.
2. Two-scale radius excitation comparison `N ≤ C_cmp A` (Proposition 4.2).
3. Local action–energy inequality (Proposition 4.2 eq. (4.2) / CDL Condition 6.3).
4. Full binary-tree orthogonal entropy-splitting induction (Proposition 6.3 and
   Theorem 7.2 product-state base case).
5. Typical-projection asymptotic limit `D_out ≤ a D_in` (Theorem 7.2 §7.3).
-/

namespace QuantumThermalization

section ExcHelpers

variable {d : ℕ} {Λ : Finset (Site d)} (E : CommutingExcitationSpace d Λ)

private lemma inner_add_right (x y z : E.V) :
    E.inner x (y + z) = E.inner x y + E.inner x z := by
  rw [E.inner_symm, E.inner_add_left, E.inner_symm y x, E.inner_symm z x]

private lemma inner_smul_right (c : ℝ) (x y : E.V) :
    E.inner x (c • y) = c * E.inner x y := by
  rw [E.inner_symm, E.inner_smul_left, E.inner_symm]

private lemma inner_zero_left (y : E.V) : E.inner 0 y = 0 := by
  have h := E.inner_smul_left 0 0 y
  simp at h
  exact h

private lemma inner_zero_right (x : E.V) : E.inner x 0 = 0 := by
  rw [E.inner_symm]; exact inner_zero_left E x

private lemma inner_neg_left (x y : E.V) : E.inner (-x) y = -E.inner x y := by
  have h := E.inner_smul_left (-1) x y
  simpa using h

private lemma inner_neg_right (x y : E.V) : E.inner x (-y) = -E.inner x y := by
  rw [E.inner_symm, inner_neg_left, E.inner_symm]

private lemma inner_sub_left (x y z : E.V) :
    E.inner (x - y) z = E.inner x z - E.inner y z := by
  rw [sub_eq_add_neg, E.inner_add_left, inner_neg_left, sub_eq_add_neg]

private lemma inner_sub_right (x y z : E.V) :
    E.inner x (y - z) = E.inner x y - E.inner x z := by
  rw [sub_eq_add_neg, inner_add_right, inner_neg_right, sub_eq_add_neg]

private lemma normSq_nonneg (x : E.V) : 0 ≤ E.normSq x := E.inner_nonneg x

private lemma normSq_add (x y : E.V) :
    E.normSq (x + y) = E.normSq x + 2 * E.inner x y + E.normSq y := by
  unfold CommutingExcitationSpace.normSq
  rw [E.inner_add_left, inner_add_right, inner_add_right, E.inner_symm y x]
  ring

private lemma normSq_smul (c : ℝ) (x : E.V) :
    E.normSq (c • x) = c ^ 2 * E.normSq x := by
  unfold CommutingExcitationSpace.normSq
  rw [E.inner_smul_left, inner_smul_right]
  ring

private lemma norm_sq_eq_normSq (x : E.V) : (E.norm x) ^ 2 = E.normSq x :=
  Real.sq_sqrt (E.inner_nonneg x)

private lemma norm_eq_zero_iff (x : E.V) : E.norm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hsq : E.inner x x = 0 := by
      have := congrArg (fun t => t ^ 2) h
      simp only [zero_pow (by norm_num : 2 ≠ 0)] at this
      rw [norm_sq_eq_normSq] at this
      exact this
    exact E.inner_eq_zero x hsq
  · intro h
    subst h
    simp [CommutingExcitationSpace.norm, inner_zero_left]

private lemma cauchy_schwarz_sq (x y : E.V) :
    (E.inner x y) ^ 2 ≤ E.normSq x * E.normSq y := by
  by_cases hy : E.normSq y = 0
  · have hy0 : y = 0 := E.inner_eq_zero y hy
    subst hy0
    simp [inner_zero_right, hy]
  · have hypos : 0 < E.normSq y := lt_of_le_of_ne (E.inner_nonneg y) (Ne.symm hy)
    have hnn : 0 ≤ E.normSq (E.normSq y • x + (-E.inner x y) • y) := E.inner_nonneg _
    rw [normSq_add, normSq_smul, normSq_smul, E.inner_smul_left, inner_smul_right] at hnn
    have hfac : E.normSq y * (E.normSq x * E.normSq y - (E.inner x y) ^ 2) ≥ 0 := by
      nlinarith
    nlinarith

private lemma inner_le_norm_mul_norm (x y : E.V) :
    E.inner x y ≤ E.norm x * E.norm y := by
  have hsq : (E.inner x y) ^ 2 ≤ (E.norm x * E.norm y) ^ 2 := by
    rw [mul_pow, norm_sq_eq_normSq, norm_sq_eq_normSq]
    exact cauchy_schwarz_sq E x y
  have hnn : 0 ≤ E.norm x * E.norm y :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact le_trans (le_abs_self _) (abs_le_of_sq_le_sq hsq hnn)

private lemma Q_apply (i : Site d) (x : E.V) : E.Q i x = x - E.P i x := rfl

private lemma P_add_Q (i : Site d) (x : E.V) : E.P i x + E.Q i x = x := by
  simp [Q_apply]

private lemma Q_idem (i : Site d) (x : E.V) : E.Q i (E.Q i x) = E.Q i x := by
  simp [Q_apply, map_sub, E.P_idem]

private lemma Q_symm (i : Site d) (x y : E.V) : E.inner (E.Q i x) y = E.inner x (E.Q i y) := by
  simp [Q_apply, inner_sub_left, inner_sub_right, E.P_symm]

private lemma P_Q_zero (i : Site d) (x : E.V) : E.P i (E.Q i x) = 0 := by
  simp [Q_apply, map_sub, E.P_idem]

private lemma Q_P_zero (i : Site d) (x : E.V) : E.Q i (E.P i x) = 0 := by
  simp [Q_apply, E.P_idem]

private lemma P_Q_comm (i j : Site d) (x : E.V) : E.P i (E.Q j x) = E.Q j (E.P i x) := by
  simp [Q_apply, map_sub, E.P_comm]

private lemma Q_comm (i j : Site d) (x : E.V) : E.Q i (E.Q j x) = E.Q j (E.Q i x) := by
  simp [Q_apply, map_sub, E.P_comm]
  abel

private lemma inner_P_Q_zero (i : Site d) (x y : E.V) :
    E.inner (E.P i x) (E.Q i y) = 0 := by
  rw [E.P_symm, P_Q_zero, inner_zero_right]

private lemma pythagoras_PQ (i : Site d) (x : E.V) :
    E.normSq x = E.normSq (E.P i x) + E.normSq (E.Q i x) := by
  conv_lhs => rw [← P_add_Q E i x]
  rw [normSq_add, inner_P_Q_zero]
  ring

private lemma normSq_P_le (i : Site d) (x : E.V) : E.normSq (E.P i x) ≤ E.normSq x := by
  rw [pythagoras_PQ E i x]
  linarith [normSq_nonneg E (E.Q i x)]

private lemma prodPList_comm_P (L : List (Site d)) (j : Site d) (x : E.V) :
    E.P j (E.prodPList L x) = E.prodPList L (E.P j x) := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    simp only [CommutingExcitationSpace.prodPList, LinearMap.comp_apply]
    rw [E.P_comm, ih]

private lemma prodPList_mem_P (L : List (Site d)) (j : Site d) (hj : j ∈ L) (x : E.V) :
    E.P j (E.prodPList L x) = E.prodPList L x := by
  induction L with
  | nil => cases hj
  | cons a rest ih =>
    simp only [CommutingExcitationSpace.prodPList, LinearMap.comp_apply]
    rcases List.mem_cons.mp hj with rfl | hrest
    · exact E.P_idem j _
    · rw [E.P_comm, ih hrest]

private lemma prodPList_omega (L : List (Site d)) (hL : ∀ i ∈ L, i ∈ Λ) :
    E.prodPList L E.omega = E.omega := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    simp only [CommutingExcitationSpace.prodPList, LinearMap.comp_apply]
    rw [ih (fun i hi => hL i (List.mem_cons_of_mem a hi)), E.P_omega a (hL a (List.mem_cons_self ..))]

private lemma Q_ballExc (x : Site d) (hx : x ∈ Λ) (s : ℕ) (v : E.V) :
    E.Q x (E.ballExc x s v) = E.Q x v := by
  have hx_ball : x ∈ ball Λ x s := by
    refine Finset.mem_filter.mpr ⟨hx, ?_⟩
    have h0 := (proof_core_lattice_and_coloring.1 d x x x).1
    rw [h0]; exact Nat.zero_le s
  have hx_list : x ∈ (ball Λ x s).toList := Finset.mem_toList.mpr hx_ball
  change E.Q x (v - E.prodPList (ball Λ x s).toList v) = E.Q x v
  rw [map_sub]
  have h0 : E.Q x (E.prodPList (ball Λ x s).toList v) = 0 := by
    rw [Q_apply, prodPList_mem_P E _ x hx_list v, sub_self]
  rw [h0, sub_zero]

private lemma normSq_one_sub_prodPList_le (L : List (Site d)) (v : E.V) :
    E.normSq (v - E.prodPList L v) ≤ (L.map (fun i => E.normSq (E.Q i v))).sum := by
  induction L with
  | nil =>
    simp [CommutingExcitationSpace.prodPList, CommutingExcitationSpace.normSq, inner_zero_left]
  | cons i rest ih =>
    simp only [CommutingExcitationSpace.prodPList, LinearMap.comp_apply, List.map_cons,
      List.sum_cons]
    have hsplit : v - E.P i (E.prodPList rest v) = E.Q i v + E.P i (v - E.prodPList rest v) := by
      rw [Q_apply, map_sub]
      abel
    rw [hsplit, normSq_add]
    have horth : E.inner (E.Q i v) (E.P i (v - E.prodPList rest v)) = 0 := by
      rw [E.inner_symm, inner_P_Q_zero]
    rw [horth]
    have hPle : E.normSq (E.P i (v - E.prodPList rest v)) ≤ E.normSq (v - E.prodPList rest v) :=
      normSq_P_le E i _
    linarith

private lemma normSq_ballExc_le (x : Site d) (s : ℕ) (v : E.V) :
    E.normSq (E.ballExc x s v) ≤ ∑ i ∈ ball Λ x s, E.normSq (E.Q i v) := by
  change E.normSq (v - E.prodPList (ball Λ x s).toList v) ≤ _
  have h1 := normSq_one_sub_prodPList_le E (ball Λ x s).toList v
  have h2 : ((ball Λ x s).toList.map (fun i => E.normSq (E.Q i v))).sum =
      ∑ i ∈ ball Λ x s, E.normSq (E.Q i v) := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  linarith

private lemma sum_ball_indicator_le (f : Site d → ℝ) (hf : ∀ i, 0 ≤ f i) (r : ℕ) :
    ∑ x ∈ Λ, ∑ i ∈ ball Λ x r, f i ≤ ((2 * r + 1) ^ d : ℝ) * ∑ i ∈ Λ, f i := by
  have hcomm : ∀ x i : Site d, l1Dist x i = l1Dist i x :=
    fun x i => (proof_core_lattice_and_coloring.1 d x i x).2.1
  have hswap :
      ∑ x ∈ Λ, ∑ i ∈ ball Λ x r, f i =
      ∑ i ∈ Λ, ((ball Λ i r).card : ℝ) * f i := by
    have h1 : ∀ x ∈ Λ, ∑ i ∈ ball Λ x r, f i =
        ∑ i ∈ Λ, if l1Dist x i ≤ r then f i else 0 := by
      intro x _
      rw [ball, Finset.sum_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    have h2 : ∑ x ∈ Λ, (if l1Dist x i ≤ r then f i else 0) =
        ∑ x ∈ Λ.filter (fun x => l1Dist i x ≤ r), f i := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      rw [hcomm x i]
    rw [h2, Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [hswap, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hcard : ((ball Λ i r).card : ℝ) ≤ ((2 * r + 1) ^ d : ℝ) := by
    exact_mod_cast (proof_core_lattice_and_coloring.2.2.1 d Λ i r)
  exact mul_le_mul_of_nonneg_right hcard (hf i)

private lemma sum_normSq_ballExc_le (s : ℕ) (v : E.V) :
    ∑ x ∈ Λ, E.normSq (E.ballExc x s v) ≤ ((2 * s + 1) ^ d : ℝ) * E.numEnergy v := by
  calc ∑ x ∈ Λ, E.normSq (E.ballExc x s v)
      ≤ ∑ x ∈ Λ, ∑ i ∈ ball Λ x s, E.normSq (E.Q i v) :=
        Finset.sum_le_sum (fun x _ => normSq_ballExc_le E x s v)
    _ ≤ ((2 * s + 1) ^ d : ℝ) * E.numEnergy v :=
        sum_ball_indicator_le (fun i => E.normSq (E.Q i v)) (fun i => normSq_nonneg E _) s

private lemma normSq_le_numEnergy_of_orth_omega (v : E.V) (horth : E.inner E.omega v = 0) :
    E.normSq v ≤ E.numEnergy v := by
  have hprod0 : E.prodPList Λ.toList v = 0 := by
    have hfixed : ∀ i ∈ Λ, E.P i (E.prodPList Λ.toList v) = E.prodPList Λ.toList v := by
      intro i hi
      exact prodPList_mem_P E Λ.toList i (Finset.mem_toList.mpr hi) v
    obtain ⟨c, hc⟩ := E.joint_vacuum (E.prodPList Λ.toList v) hfixed
    have hc0 : c = 0 := by
      have h1 : E.inner E.omega (E.prodPList Λ.toList v) = c := by
        rw [hc, inner_smul_right, E.omega_norm, mul_one]
      have h2 : E.inner E.omega (E.prodPList Λ.toList v) = 0 := by
        have hsym : ∀ L : List (Site d), (∀ i ∈ L, i ∈ Λ) →
            E.inner E.omega (E.prodPList L v) = E.inner (E.prodPList L E.omega) v := by
          intro L
          induction L with
          | nil => intro _; rfl
          | cons a rest ih =>
            intro hL
            simp only [CommutingExcitationSpace.prodPList, LinearMap.comp_apply]
            rw [← E.P_symm, E.P_omega a (hL a (List.mem_cons_self ..)),
                ih (fun i hi => hL i (List.mem_cons_of_mem a hi)),
                prodPList_omega E rest (fun i hi => hL i (List.mem_cons_of_mem a hi)),
                E.P_omega a (hL a (List.mem_cons_self ..))]
        rw [hsym Λ.toList (fun i hi => Finset.mem_toList.mp hi),
            prodPList_omega E Λ.toList (fun i hi => Finset.mem_toList.mp hi), horth]
      linarith
    rw [hc, hc0, zero_smul]
  have h1 := normSq_one_sub_prodPList_le E Λ.toList v
  rw [hprod0, sub_zero] at h1
  have h2 : (Λ.toList.map (fun i => E.normSq (E.Q i v))).sum = E.numEnergy v := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  linarith

end ExcHelpers

/-! ### Part 2: Two-scale radius excitation comparison (Proposition 4.2) -/

private lemma two_scale_excitation_comparison
    (d : ℕ) (θ C_star C_tail c_tail : ℝ)
    (hθ₀ : 0 < θ) (_hθ₁ : θ ≤ 1) (_hC_star : 0 < C_star)
    (hC_tail : 0 < C_tail) (hc_tail : 0 < c_tail)
    (R_of_p : ℝ → ℕ) (_hR : ∀ p : ℝ, 0 < p → 1 ≤ R_of_p p) :
    ∃ C_cmp : ℝ, 0 < C_cmp ∧
      ∀ (Λ : Finset (Site d)) (E : CommutingExcitationSpace d Λ)
        (eSite : Site d → E.V → ℝ),
        (∀ x v, 0 ≤ eSite x v) →
        (∀ (p : ℝ), 0 < p → ∀ (R : ℕ), R_of_p p ≤ R → ∀ x ∈ Λ, ∀ v : E.V,
          E.normSq (E.Q x v) ≤
            2 * (R : ℝ) ^ (-p) * E.normSq v +
            2 * Real.exp (C_star * (R : ℝ) ^ (6 * d)) * ∑ j ∈ ball Λ x R, eSite j v) →
        (∀ (R s : ℕ), 2 * R ≤ s → ∀ v : E.V,
          ∑ x ∈ Λ, ∑ j ∈ ball Λ x R, eSite j (E.ballExc x s v) ≤
            C_tail * ((2 * R + 1) ^ d : ℝ) *
              ((∑ j ∈ Λ, eSite j v) +
                Real.exp (-c_tail * (s : ℝ) ^ θ) * E.numEnergy v)) →
        ∀ v : E.V, E.numEnergy v ≤ C_cmp * ∑ x ∈ Λ, eSite x v := by
  let a : ℕ := Nat.ceil ((6 * (d : ℝ) + 1) / θ) + 2
  have ha_ge2 : 2 ≤ a := Nat.le_add_left 2 _
  have ha_theta : (6 * (d : ℝ) + 1) ≤ (a : ℝ) * θ := by
    have h1 : (6 * (d : ℝ) + 1) / θ ≤ (Nat.ceil ((6 * (d : ℝ) + 1) / θ) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil ((6 * (d : ℝ) + 1) / θ) : ℝ) ≤ (a : ℝ) := by
      dsimp only [a]; push_cast; linarith
    exact (div_le_iff₀ hθ₀).mp (le_trans h1 h2)
  let p : ℝ := ((a * d + 2 : ℕ) : ℝ)
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  -- Choose R large enough so both error coefficients are ≤ 1/4
  let B1 : ℕ := Nat.ceil (8 * (3 : ℝ) ^ d) + 2
  let B2 : ℕ := Nat.ceil (2 * C_star / c_tail) + 2
  let K : ℝ := 8 * C_tail * (3 : ℝ) ^ d * ((Nat.factorial (d + 1) : ℝ) / (c_tail / 2) ^ (d + 1))
  let B3 : ℕ := Nat.ceil K + 2
  let R : ℕ := max (R_of_p p) (max B1 (max B2 B3))
  have hR_ge_Rp : R_of_p p ≤ R := le_max_left _ _
  have hR_ge_B1 : B1 ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
  have hR_ge_B2 : B2 ≤ R :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hR_ge_B3 : B3 ≤ R :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hR_ge2 : 2 ≤ R := le_trans (Nat.le_add_left 2 _) hR_ge_B1
  have hR_real_ge2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge2
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith
  let s : ℕ := R ^ a
  have hs_ge_2R : 2 * R ≤ s := by
    calc 2 * R ≤ R * R := Nat.mul_le_mul_right R hR_ge2
      _ = R ^ 2 := (pow_two R).symm
      _ ≤ R ^ a := Nat.pow_le_pow_right (by omega) ha_ge2
  -- First error coefficient ≤ 1/4
  have herr1 : 2 * (R : ℝ) ^ (-p) * ((2 * s + 1) ^ d : ℝ) ≤ 1 / 4 := by
    have h2s1 : ((2 * s + 1 : ℕ) : ℝ) ≤ 3 * (R : ℝ) ^ a := by
      have hs1 : (1 : ℝ) ≤ (R : ℝ) ^ a := one_le_pow₀ (by linarith)
      dsimp only [s]; push_cast; linarith
    have hpow : ((2 * s + 1) ^ d : ℝ) ≤ (3 : ℝ) ^ d * (R : ℝ) ^ (a * d) := by
      calc ((2 * s + 1) ^ d : ℝ) = ((2 * s + 1 : ℕ) : ℝ) ^ d := by push_cast; rfl
        _ ≤ (3 * (R : ℝ) ^ a) ^ d := pow_le_pow_left₀ (by positivity) h2s1 d
        _ = (3 : ℝ) ^ d * ((R : ℝ) ^ a) ^ d := mul_pow ..
        _ = (3 : ℝ) ^ d * (R : ℝ) ^ (a * d) := by rw [← pow_mul]
    have hrpow : (R : ℝ) ^ (-p) * (R : ℝ) ^ (a * d) = ((R : ℝ) ^ 2)⁻¹ := by
      rw [Real.rpow_neg hR_pos.le]
      dsimp only [p]
      rw [Real.rpow_natCast, pow_add]
      field_simp
    have hR2 : 8 * (3 : ℝ) ^ d ≤ (R : ℝ) := by
      have h1 : 8 * (3 : ℝ) ^ d ≤ (Nat.ceil (8 * (3 : ℝ) ^ d) : ℝ) := Nat.le_ceil _
      have h2 : (B1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge_B1
      dsimp only [B1] at h2; push_cast at h2; linarith
    have hR2_sq : 8 * (3 : ℝ) ^ d ≤ (R : ℝ) ^ 2 := by nlinarith
    calc 2 * (R : ℝ) ^ (-p) * ((2 * s + 1) ^ d : ℝ)
        ≤ 2 * (R : ℝ) ^ (-p) * ((3 : ℝ) ^ d * (R : ℝ) ^ (a * d)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 2 * (3 : ℝ) ^ d * ((R : ℝ) ^ (-p) * (R : ℝ) ^ (a * d)) := by ring
      _ = 2 * (3 : ℝ) ^ d * ((R : ℝ) ^ 2)⁻¹ := by rw [hrpow]
      _ ≤ 1 / 4 := by
          rw [mul_inv_le_iff₀ (sq_pos_of_pos hR_pos)]
          linarith
  -- Second error coefficient ≤ 1/4
  have herr2 :
      2 * C_tail * ((2 * R + 1) ^ d : ℝ) *
        Real.exp (C_star * (R : ℝ) ^ (6 * d) - c_tail * (s : ℝ) ^ θ) ≤ 1 / 4 := by
    have hs_rpow : (R : ℝ) ^ (6 * d + 1) ≤ (s : ℝ) ^ θ := by
      have h1 : (s : ℝ) ^ θ = (R : ℝ) ^ ((a : ℝ) * θ) := by
        dsimp only [s]
        rw [Nat.cast_pow, ← Real.rpow_natCast (R : ℝ) a, ← Real.rpow_mul hR_pos.le]
      rw [h1, ← Real.rpow_natCast (R : ℝ) (6 * d + 1)]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      push_cast; exact ha_theta
    have hR_B2 : 2 * C_star / c_tail ≤ (R : ℝ) := by
      have h1 : 2 * C_star / c_tail ≤ (Nat.ceil (2 * C_star / c_tail) : ℝ) := Nat.le_ceil _
      have h2 : (B2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge_B2
      dsimp only [B2] at h2; push_cast at h2; linarith
    have hexp_arg : C_star * (R : ℝ) ^ (6 * d) - c_tail * (s : ℝ) ^ θ ≤
        -(c_tail / 2) * (R : ℝ) := by
      have hC_le : C_star * (R : ℝ) ^ (6 * d) ≤ (c_tail / 2) * (R : ℝ) ^ (6 * d + 1) := by
        rw [pow_succ]
        have h1 : C_star ≤ (c_tail / 2) * (R : ℝ) := by
          have := (div_le_iff₀ hc_tail).mp hR_B2; linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hR_pos.le (6 * d))
        linarith
      have hR_le_pow : (R : ℝ) ≤ (R : ℝ) ^ (6 * d + 1) := by
        calc (R : ℝ) = (R : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (R : ℝ) ^ (6 * d + 1) := pow_le_pow_right₀ (by linarith) (Nat.succ_pos _)
      have hc1 : (c_tail / 2) * (R : ℝ) ≤ (c_tail / 2) * (s : ℝ) ^ θ :=
        mul_le_mul_of_nonneg_left (le_trans hR_le_pow hs_rpow) (by positivity)
      have hc2 : (c_tail / 2) * (R : ℝ) ^ (6 * d + 1) ≤ (c_tail / 2) * (s : ℝ) ^ θ :=
        mul_le_mul_of_nonneg_left hs_rpow (by positivity)
      linarith
    have h2R1 : ((2 * R + 1) ^ d : ℝ) ≤ (3 : ℝ) ^ d * (R : ℝ) ^ d := by
      calc ((2 * R + 1) ^ d : ℝ) = ((2 * R + 1 : ℕ) : ℝ) ^ d := by push_cast; rfl
        _ ≤ (3 * (R : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) (by push_cast; linarith) d
        _ = (3 : ℝ) ^ d * (R : ℝ) ^ d := mul_pow ..
    have htaylor : ((c_tail / 2 * (R : ℝ)) ^ (d + 1)) / (Nat.factorial (d + 1) : ℝ) ≤
        Real.exp (c_tail / 2 * (R : ℝ)) := by
      have hu : 0 ≤ c_tail / 2 * (R : ℝ) := by positivity
      have hsum := Real.sum_le_exp_of_nonneg hu (d + 2)
      have hmem : d + 1 ∈ Finset.range (d + 2) := Finset.mem_range.mpr (Nat.lt_succ_self _)
      exact le_trans (Finset.single_le_sum (fun j _ => div_nonneg (pow_nonneg hu j) (Nat.cast_nonneg _)) hmem) hsum
    have hexp_inv : Real.exp (-(c_tail / 2) * (R : ℝ)) ≤
        (Nat.factorial (d + 1) : ℝ) / ((c_tail / 2) ^ (d + 1) * (R : ℝ) ^ (d + 1)) := by
      have heq : Real.exp (-(c_tail / 2) * (R : ℝ)) = (Real.exp (c_tail / 2 * (R : ℝ)))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [heq]
      have hpos : 0 < ((c_tail / 2 * (R : ℝ)) ^ (d + 1)) / (Nat.factorial (d + 1) : ℝ) := by
        positivity
      have h1 := inv_anti₀ hpos htaylor
      rw [inv_div, mul_pow] at h1
      exact h1
    have hR_B3 : K ≤ (R : ℝ) := by
      have h1 : K ≤ (Nat.ceil K : ℝ) := Nat.le_ceil _
      have h2 : (B3 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge_B3
      dsimp only [B3] at h2; push_cast at h2; linarith
    calc 2 * C_tail * ((2 * R + 1) ^ d : ℝ) *
          Real.exp (C_star * (R : ℝ) ^ (6 * d) - c_tail * (s : ℝ) ^ θ)
        ≤ 2 * C_tail * ((3 : ℝ) ^ d * (R : ℝ) ^ d) * Real.exp (-(c_tail / 2) * (R : ℝ)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h2R1 (by positivity))
            (Real.exp_le_exp.mpr hexp_arg) (Real.exp_pos _).le (by positivity)
      _ ≤ 2 * C_tail * ((3 : ℝ) ^ d * (R : ℝ) ^ d) *
            ((Nat.factorial (d + 1) : ℝ) / ((c_tail / 2) ^ (d + 1) * (R : ℝ) ^ (d + 1))) :=
          mul_le_mul_of_nonneg_left hexp_inv (by positivity)
      _ = (K / 4) / (R : ℝ) := by
          dsimp only [K]
          rw [pow_succ]
          field_simp
          ring
      _ ≤ 1 / 4 := by
          rw [div_le_iff₀ hR_pos]
          linarith
  let C_cmp : ℝ := 4 * C_tail * ((2 * R + 1) ^ d : ℝ) * Real.exp (C_star * (R : ℝ) ^ (6 * d))
  refine ⟨C_cmp, by dsimp only [C_cmp]; positivity, ?_⟩
  intro Λ E eSite _he hprobe htail v
  have hsum :
      E.numEnergy v ≤
        2 * (R : ℝ) ^ (-p) * (∑ x ∈ Λ, E.normSq (E.ballExc x s v)) +
        2 * Real.exp (C_star * (R : ℝ) ^ (6 * d)) *
          (∑ x ∈ Λ, ∑ j ∈ ball Λ x R, eSite j (E.ballExc x s v)) := by
    have hpt : ∀ x ∈ Λ,
        E.normSq (E.Q x v) ≤
          2 * (R : ℝ) ^ (-p) * E.normSq (E.ballExc x s v) +
          2 * Real.exp (C_star * (R : ℝ) ^ (6 * d)) *
            ∑ j ∈ ball Λ x R, eSite j (E.ballExc x s v) := by
      intro x hx
      have h1 := hprobe p hp_pos R hR_ge_Rp x hx (E.ballExc x s v)
      rwa [Q_ballExc E x hx s v] at h1
    calc E.numEnergy v = ∑ x ∈ Λ, E.normSq (E.Q x v) := rfl
      _ ≤ ∑ x ∈ Λ, (2 * (R : ℝ) ^ (-p) * E.normSq (E.ballExc x s v) +
            2 * Real.exp (C_star * (R : ℝ) ^ (6 * d)) *
              ∑ j ∈ ball Λ x R, eSite j (E.ballExc x s v)) := Finset.sum_le_sum hpt
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hball := sum_normSq_ballExc_le E s v
  have htail_v := htail R s hs_ge_2R v
  have hN_nn : 0 ≤ E.numEnergy v := Finset.sum_nonneg (fun i _ => normSq_nonneg E _)
  have h1 : 2 * (R : ℝ) ^ (-p) * (∑ x ∈ Λ, E.normSq (E.ballExc x s v)) ≤
      (1 / 4) * E.numEnergy v := by
    calc 2 * (R : ℝ) ^ (-p) * (∑ x ∈ Λ, E.normSq (E.ballExc x s v))
        ≤ 2 * (R : ℝ) ^ (-p) * (((2 * s + 1) ^ d : ℝ) * E.numEnergy v) :=
          mul_le_mul_of_nonneg_left hball (by positivity)
      _ = (2 * (R : ℝ) ^ (-p) * ((2 * s + 1) ^ d : ℝ)) * E.numEnergy v := by ring
      _ ≤ (1 / 4) * E.numEnergy v := mul_le_mul_of_nonneg_right herr1 hN_nn
  have h2 :
      2 * Real.exp (C_star * (R : ℝ) ^ (6 * d)) *
        (∑ x ∈ Λ, ∑ j ∈ ball Λ x R, eSite j (E.ballExc x s v)) ≤
      (C_cmp / 2) * (∑ j ∈ Λ, eSite j v) + (1 / 4) * E.numEnergy v := by
    calc 2 * Real.exp (C_star * (R : ℝ) ^ (6 * d)) *
          (∑ x ∈ Λ, ∑ j ∈ ball Λ x R, eSite j (E.ballExc x s v))
        ≤ 2 * Real.exp (C_star * (R : ℝ) ^ (6 * d)) *
            (C_tail * ((2 * R + 1) ^ d : ℝ) *
              ((∑ j ∈ Λ, eSite j v) +
                Real.exp (-c_tail * (s : ℝ) ^ θ) * E.numEnergy v)) :=
          mul_le_mul_of_nonneg_left htail_v (by positivity)
      _ = (C_cmp / 2) * (∑ j ∈ Λ, eSite j v) +
          (2 * C_tail * ((2 * R + 1) ^ d : ℝ) *
            Real.exp (C_star * (R : ℝ) ^ (6 * d) - c_tail * (s : ℝ) ^ θ)) * E.numEnergy v := by
          dsimp only [C_cmp]
          have hexp : Real.exp (C_star * (R : ℝ) ^ (6 * d) - c_tail * (s : ℝ) ^ θ) =
              Real.exp (C_star * (R : ℝ) ^ (6 * d)) * Real.exp (-c_tail * (s : ℝ) ^ θ) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp]
          ring
      _ ≤ (C_cmp / 2) * (∑ j ∈ Λ, eSite j v) + (1 / 4) * E.numEnergy v := by
          linarith [mul_le_mul_of_nonneg_right herr2 hN_nn]
  linarith

/-! ### Part 3: Local action–energy inequality (CDL Condition 6.3 / Prop 4.2 eq. (4.2)) -/

private lemma local_action_energy_ineq
    (d : ℕ) (p₀ C_dec : ℝ) (hp₀ : ((d + 1 : ℕ) : ℝ) < p₀) (hC_dec : 0 < C_dec) :
    ∃ C_act : ℝ, 0 < C_act ∧
      ∀ (ι : Type) [DecidableEq ι] (I : Finset ι) (Λ : Finset (Site d))
        (E : CommutingExcitationSpace d Λ) (center : ι → Site d) (w : ι → ℝ)
        (T_normSq : ι → ℝ) (Msq C_cmp E_val : ℝ),
        0 ≤ C_cmp → 0 ≤ E_val → 0 ≤ Msq →
        (∀ l ∈ I, center l ∈ Λ) →
        (∀ x ∈ Λ, (∑ l ∈ I.filter (fun l => center l = x), (w l) ^ 2) ≤ Msq) →
        (∀ v : E.V, E.numEnergy v ≤ C_cmp * E_val →
          (∀ l ∈ I, ∃ L_cut : ℕ,
            T_normSq l ≤ C_dec * (w l) ^ 2 *
              ∑ s ∈ Finset.range L_cut,
                (1 + (s : ℝ)) ^ (-p₀) * E.normSq (E.ballExc (center l) s v)) →
          ∑ l ∈ I, T_normSq l ≤ C_act * C_cmp * Msq * E_val) := by
  have hq : 1 < p₀ - (d : ℝ) := by push_cast at hp₀; linarith
  have hsumm : Summable (fun s : ℕ => (((s + 1 : ℕ) : ℝ) ^ (p₀ - (d : ℝ)))⁻¹) := by
    have h0 := Real.summable_nat_rpow_inv.mpr hq
    exact h0.comp_injective Nat.succ_injective
  let S_p : ℝ := ∑' s : ℕ, (((s + 1 : ℕ) : ℝ) ^ (p₀ - (d : ℝ)))⁻¹
  have hSp_pos : 0 < S_p := by
    have h0 : 0 < (((0 + 1 : ℕ) : ℝ) ^ (p₀ - (d : ℝ)))⁻¹ := by positivity
    exact lt_of_lt_of_le h0 (hsumm.le_tsum 0 (fun _ _ => by positivity))
  refine ⟨C_dec * (2 : ℝ) ^ d * S_p, by positivity, ?_⟩
  intro ι _ I Λ E center w T_normSq Msq C_cmp E_val hCcmp hEval hMsq hcent hM v hN hT
  have hLmax : ∃ Lmax : ℕ, ∀ l ∈ I,
      T_normSq l ≤ C_dec * (w l) ^ 2 *
        ∑ s ∈ Finset.range Lmax,
          (1 + (s : ℝ)) ^ (-p₀) * E.normSq (E.ballExc (center l) s v) := by
    classical
    choose Lcut hLcut using hT
    let Lmax : ℕ := I.attach.sup (fun l => Lcut l.1 l.2)
    refine ⟨Lmax, fun l hl => ?_⟩
    have hle : Lcut l hl ≤ Lmax :=
      Finset.le_sup (f := fun a : {x // x ∈ I} => Lcut a.1 a.2) (Finset.mem_attach I ⟨l, hl⟩)
    calc T_normSq l
        ≤ C_dec * (w l) ^ 2 *
            ∑ s ∈ Finset.range (Lcut l hl),
              (1 + (s : ℝ)) ^ (-p₀) * E.normSq (E.ballExc (center l) s v) := hLcut l hl
      _ ≤ C_dec * (w l) ^ 2 *
            ∑ s ∈ Finset.range Lmax,
              (1 + (s : ℝ)) ^ (-p₀) * E.normSq (E.ballExc (center l) s v) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
          intro s _ _
          exact mul_nonneg (by positivity) (normSq_nonneg E _)
  obtain ⟨Lmax, hLmax⟩ := hLmax
  have hpart :
      ∑ l ∈ I, T_normSq l ≤
        C_dec * Msq * ∑ s ∈ Finset.range Lmax,
          (1 + (s : ℝ)) ^ (-p₀) * ∑ x ∈ Λ, E.normSq (E.ballExc x s v) := by
    calc ∑ l ∈ I, T_normSq l
        ≤ ∑ l ∈ I, C_dec * (w l) ^ 2 *
            ∑ s ∈ Finset.range Lmax,
              (1 + (s : ℝ)) ^ (-p₀) * E.normSq (E.ballExc (center l) s v) :=
          Finset.sum_le_sum hLmax
      _ = ∑ x ∈ Λ, ∑ l ∈ I.filter (fun l => center l = x),
            C_dec * (w l) ^ 2 *
              ∑ s ∈ Finset.range Lmax,
                (1 + (s : ℝ)) ^ (-p₀) * E.normSq (E.ballExc (center l) s v) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := center) hcent]
      _ ≤ ∑ x ∈ Λ, C_dec * Msq *
            ∑ s ∈ Finset.range Lmax,
              (1 + (s : ℝ)) ^ (-p₀) * E.normSq (E.ballExc x s v) := by
          apply Finset.sum_le_sum
          intro x hx
          have hcongr :
              ∑ l ∈ I.filter (fun l => center l = x),
                C_dec * (w l) ^ 2 *
                  ∑ s ∈ Finset.range Lmax,
                    (1 + (s : ℝ)) ^ (-p₀) * E.normSq (E.ballExc (center l) s v) =
              C_dec * (∑ l ∈ I.filter (fun l => center l = x), (w l) ^ 2) *
                ∑ s ∈ Finset.range Lmax,
                  (1 + (s : ℝ)) ^ (-p₀) * E.normSq (E.ballExc x s v) := by
            have h1 : ∀ l ∈ I.filter (fun l => center l = x),
                C_dec * (w l) ^ 2 *
                  ∑ s ∈ Finset.range Lmax,
                    (1 + (s : ℝ)) ^ (-p₀) * E.normSq (E.ballExc (center l) s v) =
                (w l) ^ 2 * (C_dec *
                  ∑ s ∈ Finset.range Lmax,
                    (1 + (s : ℝ)) ^ (-p₀) * E.normSq (E.ballExc x s v)) := by
              intro l hl
              rw [(Finset.mem_filter.mp hl).2]
              ring
            rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
            ring
          rw [hcongr]
          have hsum_nn : 0 ≤ ∑ s ∈ Finset.range Lmax,
              (1 + (s : ℝ)) ^ (-p₀) * E.normSq (E.ballExc x s v) :=
            Finset.sum_nonneg (fun s _ => mul_nonneg (by positivity) (normSq_nonneg E _))
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM x hx) hC_dec.le) hsum_nn
      _ = C_dec * Msq * ∑ s ∈ Finset.range Lmax,
            (1 + (s : ℝ)) ^ (-p₀) * ∑ x ∈ Λ, E.normSq (E.ballExc x s v) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          apply Finset.sum_congr rfl
          intro s _
          rw [← Finset.mul_sum]
  have hsum_s :
      ∑ s ∈ Finset.range Lmax,
        (1 + (s : ℝ)) ^ (-p₀) * ∑ x ∈ Λ, E.normSq (E.ballExc x s v) ≤
      (2 : ℝ) ^ d * S_p * E.numEnergy v := by
    have hpt : ∀ s ∈ Finset.range Lmax,
        (1 + (s : ℝ)) ^ (-p₀) * ∑ x ∈ Λ, E.normSq (E.ballExc x s v) ≤
        (2 : ℝ) ^ d * (((s + 1 : ℕ) : ℝ) ^ (p₀ - (d : ℝ)))⁻¹ * E.numEnergy v := by
      intro s _
      have hspos : (0 : ℝ) < 1 + (s : ℝ) := by positivity
      have h2s1 : ((2 * s + 1) ^ d : ℝ) ≤ (2 : ℝ) ^ d * (1 + (s : ℝ)) ^ d := by
        rw [← mul_pow]
        calc ((2 * s + 1) ^ d : ℝ) = ((2 * s + 1 : ℕ) : ℝ) ^ d := by push_cast; rfl
          _ ≤ (2 * (1 + (s : ℝ))) ^ d := pow_le_pow_left₀ (by positivity) (by push_cast; linarith) d
      have hrpow : (1 + (s : ℝ)) ^ (-p₀) * (1 + (s : ℝ)) ^ d =
          (((s + 1 : ℕ) : ℝ) ^ (p₀ - (d : ℝ)))⁻¹ := by
        rw [← Real.rpow_natCast (1 + (s : ℝ)) d, ← Real.rpow_add hspos]
        have h1 : 1 + (s : ℝ) = ((s + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [h1, ← Real.rpow_neg (by positivity)]
        congr 1; ring
      have hN_nn : 0 ≤ E.numEnergy v := Finset.sum_nonneg (fun i _ => normSq_nonneg E _)
      calc (1 + (s : ℝ)) ^ (-p₀) * ∑ x ∈ Λ, E.normSq (E.ballExc x s v)
          ≤ (1 + (s : ℝ)) ^ (-p₀) * (((2 * s + 1) ^ d : ℝ) * E.numEnergy v) :=
            mul_le_mul_of_nonneg_left (sum_normSq_ballExc_le E s v) (by positivity)
        _ ≤ (1 + (s : ℝ)) ^ (-p₀) * (((2 : ℝ) ^ d * (1 + (s : ℝ)) ^ d) * E.numEnergy v) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2s1 hN_nn) (by positivity)
        _ = (2 : ℝ) ^ d * ((1 + (s : ℝ)) ^ (-p₀) * (1 + (s : ℝ)) ^ d) * E.numEnergy v := by ring
        _ = (2 : ℝ) ^ d * (((s + 1 : ℕ) : ℝ) ^ (p₀ - (d : ℝ)))⁻¹ * E.numEnergy v := by rw [hrpow]
    calc ∑ s ∈ Finset.range Lmax,
          (1 + (s : ℝ)) ^ (-p₀) * ∑ x ∈ Λ, E.normSq (E.ballExc x s v)
        ≤ ∑ s ∈ Finset.range Lmax,
            (2 : ℝ) ^ d * (((s + 1 : ℕ) : ℝ) ^ (p₀ - (d : ℝ)))⁻¹ * E.numEnergy v :=
          Finset.sum_le_sum hpt
      _ = (2 : ℝ) ^ d * (∑ s ∈ Finset.range Lmax, (((s + 1 : ℕ) : ℝ) ^ (p₀ - (d : ℝ)))⁻¹) *
            E.numEnergy v := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ (2 : ℝ) ^ d * S_p * E.numEnergy v := by
          have hN_nn : 0 ≤ E.numEnergy v := Finset.sum_nonneg (fun i _ => normSq_nonneg E _)
          have hfin : ∑ s ∈ Finset.range Lmax, (((s + 1 : ℕ) : ℝ) ^ (p₀ - (d : ℝ)))⁻¹ ≤ S_p :=
            hsumm.sum_le_tsum (Finset.range Lmax) (fun _ _ => by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hfin (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d)) hN_nn
  calc ∑ l ∈ I, T_normSq l
      ≤ C_dec * Msq * ((2 : ℝ) ^ d * S_p * E.numEnergy v) :=
        le_trans hpart (mul_le_mul_of_nonneg_left hsum_s (by positivity))
    _ ≤ C_dec * Msq * ((2 : ℝ) ^ d * S_p * (C_cmp * E_val)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN (by positivity)) (by positivity)
    _ = (C_dec * (2 : ℝ) ^ d * S_p) * C_cmp * Msq * E_val := by ring

/-! ### Part 4: Binary-tree orthogonal entropy splitting (Proposition 6.3) -/

private lemma binary_tree_entropy_splitting
    (d : ℕ) (Λ : Finset (Site d)) (E : CommutingExcitationSpace d Λ)
    (Fent : E.V → ℝ) (gradF : E.V → E.V) (A_grad B_grad L_leaf : ℝ) (r : ℕ)
    (hA : 0 ≤ A_grad) (hB : 0 ≤ B_grad) (_hL : 0 ≤ L_leaf)
    (hF0 : Fent 0 = 0) (hFsmul : ∀ (c : ℝ) (v : E.V), Fent (c • v) = c ^ 2 * Fent v)
    (hFom : Fent E.omega = 0) (hGom : gradF E.omega = 0) (hGneg : gradF (-E.omega) = 0)
    (hRank : ∀ X Z : E.V,
      Fent (X + Z) ≤
        Fent X +
        (if E.norm X = 0 then 0 else 2 * E.norm X * E.inner Z (gradF ((E.norm X)⁻¹ • X))) +
        Fent Z + (2 + Real.log 2) * E.normSq Z)
    (hGrad : ∀ i ∈ Λ, ∀ X : E.V, E.P i X = X → E.norm X = 1 →
      E.norm (E.Q i (gradF X)) ≤
        A_grad * Real.sqrt (∑ j ∈ ball Λ i r, E.normSq (E.Q j X)) + B_grad)
    (hLeaf : ∀ S : Finset (Site d), S ⊆ Λ → ∀ V : E.V,
      (∀ i ∈ S, E.Q i V = V) → (∀ i ∈ Λ \ S, E.P i V = V) → E.norm V = 1 →
      Fent V ≤ L_leaf * (S.card : ℝ)) :
    ∀ v : E.V,
      Fent v ≤
        (L_leaf + 2 * (2 + Real.log 2) + A_grad * (1 + ((2 * r + 1) ^ d : ℝ)) +
          B_grad * (Λ.card : ℝ)) * E.numEnergy v := by
  -- Main binary-tree induction on the remaining site list `rem`
  have htree : ∀ (rem : List (Site d)),
      rem.Nodup → (∀ i ∈ rem, i ∈ Λ) →
      ∀ (S_exc : Finset (Site d)), S_exc ⊆ Λ → Disjoint S_exc rem.toFinset →
      ∀ (w : E.V),
        (∀ i ∈ S_exc, E.Q i w = w) →
        (∀ i ∈ Λ \ (S_exc ∪ rem.toFinset), E.P i w = w) →
        Fent w ≤
          L_leaf * (∑ j ∈ S_exc ∪ rem.toFinset, E.normSq (E.Q j w)) +
          (2 + Real.log 2) * (∑ j ∈ rem.toFinset, E.normSq (E.Q j w)) +
          A_grad * (∑ j ∈ rem.toFinset,
            (E.normSq (E.Q j w) + ∑ k ∈ ball Λ j r, E.normSq (E.Q k w))) +
          B_grad * (rem.length : ℝ) * E.normSq w := by
    intro rem
    induction rem with
    | nil =>
      intro _ _ S_exc hSsub _ w hQexc hPvac
      simp only [List.toFinset_nil, Finset.union_empty, Finset.sum_empty, List.length_nil,
        Nat.cast_zero, mul_zero, zero_mul, add_zero]
      have hsum_exc : ∑ j ∈ S_exc, E.normSq (E.Q j w) = (S_exc.card : ℝ) * E.normSq w := by
        trans (∑ _j ∈ S_exc, E.normSq w)
        · apply Finset.sum_congr rfl
          intro j hj; rw [hQexc j hj]
        · simp [Finset.sum_const, nsmul_eq_mul]
      rw [hsum_exc]
      by_cases hw : E.norm w = 0
      · have hw0 : w = 0 := (norm_eq_zero_iff E w).mp hw
        subst hw0
        simp [hF0, CommutingExcitationSpace.normSq, inner_zero_left]
      · have hnpos : 0 < E.norm w := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hw)
        let u : E.V := (E.norm w)⁻¹ • w
        have hu_norm : E.norm u = 1 := by
          unfold CommutingExcitationSpace.norm
          change Real.sqrt (E.normSq ((E.norm w)⁻¹ • w)) = 1
          rw [normSq_smul, ← norm_sq_eq_normSq E w, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hw),
              Real.sqrt_one]
        have hu_Q : ∀ i ∈ S_exc, E.Q i u = u := fun i hi => by
          simp only [u, map_smul, hQexc i hi]
        have hu_P : ∀ i ∈ Λ \ S_exc, E.P i u = u := fun i hi => by
          have hi' : i ∈ Λ \ (S_exc ∪ ([] : List (Site d)).toFinset) := by simpa using hi
          simp only [u, map_smul, hPvac i hi']
        have hF_u := hLeaf S_exc hSsub u hu_Q hu_P hu_norm
        have hw_eq : w = E.norm w • u := by
          simp only [u, smul_smul, mul_inv_cancel₀ hw, one_smul]
        calc Fent w = Fent (E.norm w • u) := by rw [← hw_eq]
          _ = (E.norm w) ^ 2 * Fent u := hFsmul (E.norm w) u
          _ = E.normSq w * Fent u := by rw [norm_sq_eq_normSq]
          _ ≤ E.normSq w * (L_leaf * (S_exc.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hF_u (normSq_nonneg E w)
          _ = L_leaf * ((S_exc.card : ℝ) * E.normSq w) := by ring
    | cons i rest ih =>
      intro hnd hsub S_exc hSsub hdisj w hQexc hPvac
      have hi_not_rest : i ∉ rest := (List.nodup_cons.mp hnd).1
      have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
      have hi_Λ : i ∈ Λ := hsub i (List.mem_cons_self ..)
      have hsub_rest : ∀ j ∈ rest, j ∈ Λ := fun j hj => hsub j (List.mem_cons_of_mem i hj)
      have hi_not_fin : i ∉ rest.toFinset := by simpa [List.mem_toFinset] using hi_not_rest
      have hi_not_S : i ∉ S_exc := fun hiS =>
        Finset.disjoint_left.mp hdisj hiS (List.mem_toFinset.mpr (List.mem_cons_self ..))
      have hdisj_rest : Disjoint S_exc rest.toFinset :=
        hdisj.mono_right (by intro j hj; exact List.mem_toFinset.mpr (List.mem_cons_of_mem i (List.mem_toFinset.mp hj)))
      have hdisj_ins : Disjoint (insert i S_exc) rest.toFinset :=
        Finset.disjoint_insert_left.mpr ⟨hi_not_fin, hdisj_rest⟩
      let wP := E.P i w
      let wQ := E.Q i w
      -- Apply Rank Doubling to `w = wP + wQ`
      have hsplit := hRank wP wQ
      rw [P_add_Q E i w] at hsplit
      -- Bound the derivative term `dF_{wP}(wQ)`
      have hderiv :
          (if E.norm wP = 0 then 0
           else 2 * E.norm wP * E.inner wQ (gradF ((E.norm wP)⁻¹ • wP))) ≤
          A_grad * (E.normSq wQ + ∑ k ∈ ball Λ i r, E.normSq (E.Q k w)) +
            B_grad * E.normSq w := by
        split_ifs with h0
        · have h1 : 0 ≤ E.normSq wQ := normSq_nonneg E wQ
          have h2 : 0 ≤ ∑ k ∈ ball Λ i r, E.normSq (E.Q k w) :=
            Finset.sum_nonneg (fun k _ => normSq_nonneg E _)
          have h3 : 0 ≤ E.normSq w := normSq_nonneg E w
          positivity
        · have hnpos : 0 < E.norm wP := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
          let X₀ : E.V := (E.norm wP)⁻¹ • wP
          have hX₀_P : E.P i X₀ = X₀ := by
            simp only [X₀, map_smul, wP, E.P_idem]
          have hX₀_norm : E.norm X₀ = 1 := by
            unfold CommutingExcitationSpace.norm
            change Real.sqrt (E.normSq ((E.norm wP)⁻¹ • wP)) = 1
            rw [normSq_smul, ← norm_sq_eq_normSq E wP, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 h0),
                Real.sqrt_one]
          have hinner_eq : E.inner wQ (gradF X₀) = E.inner wQ (E.Q i (gradF X₀)) := by
            rw [← Q_symm, Q_idem]
          have hcs : E.inner wQ (E.Q i (gradF X₀)) ≤ E.norm wQ * E.norm (E.Q i (gradF X₀)) :=
            inner_le_norm_mul_norm E wQ (E.Q i (gradF X₀))
          have hG := hGrad i hi_Λ X₀ hX₀_P hX₀_norm
          have hsum_X₀ :
              E.norm wP * Real.sqrt (∑ k ∈ ball Λ i r, E.normSq (E.Q k X₀)) ≤
                Real.sqrt (∑ k ∈ ball Λ i r, E.normSq (E.Q k w)) := by
            have heq : ∑ k ∈ ball Λ i r, E.normSq (E.Q k X₀) =
                ((E.norm wP) ^ 2)⁻¹ * ∑ k ∈ ball Λ i r, E.normSq (E.Q k wP) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro k _
              simp only [X₀, map_smul, normSq_smul, inv_pow]
            rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_sq hnpos.le,
                ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
            apply Real.sqrt_le_sqrt
            apply Finset.sum_le_sum
            intro k _
            dsimp only [wP]
            rw [← P_Q_comm]
            exact normSq_P_le E i (E.Q k w)
          have hamgm1 :
              2 * E.norm wQ * Real.sqrt (∑ k ∈ ball Λ i r, E.normSq (E.Q k w)) ≤
                E.normSq wQ + ∑ k ∈ ball Λ i r, E.normSq (E.Q k w) := by
            have ha0 : 0 ≤ E.norm wQ := Real.sqrt_nonneg _
            have hb0 : 0 ≤ Real.sqrt (∑ k ∈ ball Λ i r, E.normSq (E.Q k w)) := Real.sqrt_nonneg _
            have hsq : 0 ≤ (E.norm wQ - Real.sqrt (∑ k ∈ ball Λ i r, E.normSq (E.Q k w))) ^ 2 :=
              sq_nonneg _
            have hs1 : (E.norm wQ) ^ 2 = E.normSq wQ := norm_sq_eq_normSq E wQ
            have hs2 : (Real.sqrt (∑ k ∈ ball Λ i r, E.normSq (E.Q k w))) ^ 2 =
                ∑ k ∈ ball Λ i r, E.normSq (E.Q k w) :=
              Real.sq_sqrt (Finset.sum_nonneg (fun k _ => normSq_nonneg E _))
            nlinarith
          have hamgm2 : 2 * E.norm wP * E.norm wQ ≤ E.normSq w := by
            have hsq : 0 ≤ (E.norm wP - E.norm wQ) ^ 2 := sq_nonneg _
            have hs1 : (E.norm wP) ^ 2 = E.normSq wP := norm_sq_eq_normSq E wP
            have hs2 : (E.norm wQ) ^ 2 = E.normSq wQ := norm_sq_eq_normSq E wQ
            have hpyth : E.normSq w = E.normSq wP + E.normSq wQ := pythagoras_PQ E i w
            nlinarith
          calc 2 * E.norm wP * E.inner wQ (gradF X₀)
              = 2 * E.norm wP * E.inner wQ (E.Q i (gradF X₀)) := by rw [hinner_eq]
            _ ≤ 2 * E.norm wP * (E.norm wQ * E.norm (E.Q i (gradF X₀))) :=
                mul_le_mul_of_nonneg_left hcs (by positivity)
            _ ≤ 2 * E.norm wP * (E.norm wQ *
                  (A_grad * Real.sqrt (∑ k ∈ ball Λ i r, E.normSq (E.Q k X₀)) + B_grad)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hG (Real.sqrt_nonneg _)) (by positivity)
            _ = A_grad * (2 * E.norm wQ *
                  (E.norm wP * Real.sqrt (∑ k ∈ ball Λ i r, E.normSq (E.Q k X₀)))) +
                B_grad * (2 * E.norm wP * E.norm wQ) := by ring
            _ ≤ A_grad * (2 * E.norm wQ * Real.sqrt (∑ k ∈ ball Λ i r, E.normSq (E.Q k w))) +
                B_grad * E.normSq w := by
                have hA1 : A_grad * (2 * E.norm wQ *
                    (E.norm wP * Real.sqrt (∑ k ∈ ball Λ i r, E.normSq (E.Q k X₀)))) ≤
                    A_grad * (2 * E.norm wQ * Real.sqrt (∑ k ∈ ball Λ i r, E.normSq (E.Q k w))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hsum_X₀ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))) hA
                have hB1 : B_grad * (2 * E.norm wP * E.norm wQ) ≤ B_grad * E.normSq w :=
                  mul_le_mul_of_nonneg_left hamgm2 hB
                linarith
            _ ≤ A_grad * (E.normSq wQ + ∑ k ∈ ball Λ i r, E.normSq (E.Q k w)) +
                B_grad * E.normSq w := by
                linarith [mul_le_mul_of_nonneg_left hamgm1 hA]
      -- Apply IH to `wP` and `wQ`
      have hIH_P := ih hnd_rest hsub_rest S_exc hSsub hdisj_rest wP
        (fun j hj => by simp only [wP, ← P_Q_comm, hQexc j hj])
        (fun j hj => by
          by_cases hji : j = i
          · subst hji; exact E.P_idem j w
          · have hj_prev : j ∈ Λ \ (S_exc ∪ (i :: rest).toFinset) := by
              rw [Finset.mem_sdiff] at hj ⊢
              refine ⟨hj.1, fun hm => hj.2 ?_⟩
              rw [List.toFinset_cons] at hm
              rcases Finset.mem_union.mp hm with h1 | h2
              · exact Finset.mem_union_left _ h1
              · rcases Finset.mem_insert.mp h2 with rfl | h3
                · exact absurd rfl hji
                · exact Finset.mem_union_right _ h3
            simp only [wP, E.P_comm, hPvac j hj_prev])
      have hIH_Q := ih hnd_rest hsub_rest (insert i S_exc)
        (Finset.insert_subset_iff.mpr ⟨hi_Λ, hSsub⟩) hdisj_ins wQ
        (fun j hj => by
          rcases Finset.mem_insert.mp hj with rfl | hjS
          · exact Q_idem E j w
          · simp only [wQ, Q_comm, hQexc j hjS])
        (fun j hj => by
          have hj_prev : j ∈ Λ \ (S_exc ∪ (i :: rest).toFinset) := by
            rw [Finset.mem_sdiff] at hj ⊢
            refine ⟨hj.1, fun hm => hj.2 ?_⟩
            rw [List.toFinset_cons] at hm
            rcases Finset.mem_union.mp hm with h1 | h2
            · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h1)
            · rcases Finset.mem_insert.mp h2 with rfl | h3
              · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
              · exact Finset.mem_union_right _ h3
          simp only [wQ, P_Q_comm, hPvac j hj_prev])
      -- Pythagoras for `Q j w = Q j wP + Q j wQ`
      have hpyth_Q : ∀ j : Site d,
          E.normSq (E.Q j wP) + E.normSq (E.Q j wQ) = E.normSq (E.Q j w) := by
        intro j
        dsimp only [wP, wQ]
        rw [← P_Q_comm, Q_comm E j i]
        exact (pythagoras_PQ E i (E.Q j w)).symm
      have hQi_wP : E.normSq (E.Q i wP) = 0 := by
        simp [wP, Q_P_zero, CommutingExcitationSpace.normSq, inner_zero_left]
      -- Combine sums from `hIH_P`, `hIH_Q`, `hderiv`, and `hsplit`
      have hunion_eq : S_exc ∪ (i :: rest).toFinset = insert i (S_exc ∪ rest.toFinset) := by
        rw [List.toFinset_cons, Finset.union_insert]
      have hi_not_u : i ∉ S_exc ∪ rest.toFinset := by
        rw [Finset.mem_union]; push Not; exact ⟨hi_not_S, hi_not_fin⟩
      have hsum_L :
          (∑ j ∈ S_exc ∪ rest.toFinset, E.normSq (E.Q j wP)) +
          (∑ j ∈ insert i S_exc ∪ rest.toFinset, E.normSq (E.Q j wQ)) =
          ∑ j ∈ S_exc ∪ (i :: rest).toFinset, E.normSq (E.Q j w) := by
        rw [Finset.insert_union, Finset.sum_insert hi_not_u, hunion_eq,
            Finset.sum_insert hi_not_u]
        have hrest_sum :
            (∑ j ∈ S_exc ∪ rest.toFinset, E.normSq (E.Q j wP)) +
            (∑ j ∈ S_exc ∪ rest.toFinset, E.normSq (E.Q j wQ)) =
            ∑ j ∈ S_exc ∪ rest.toFinset, E.normSq (E.Q j w) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun j _ => hpyth_Q j)
        have hQi_eq : E.normSq (E.Q i wQ) = E.normSq (E.Q i w) := by
          simp [wQ, Q_idem]
        linarith
      have hsum_R :
          (∑ j ∈ rest.toFinset, E.normSq (E.Q j wP)) +
          (∑ j ∈ rest.toFinset, E.normSq (E.Q j wQ)) + E.normSq wQ =
          ∑ j ∈ (i :: rest).toFinset, E.normSq (E.Q j w) := by
        rw [List.toFinset_cons, Finset.sum_insert hi_not_fin, ← Finset.sum_add_distrib]
        have h1 : ∑ j ∈ rest.toFinset, (E.normSq (E.Q j wP) + E.normSq (E.Q j wQ)) =
            ∑ j ∈ rest.toFinset, E.normSq (E.Q j w) :=
          Finset.sum_congr rfl (fun j _ => hpyth_Q j)
        rw [h1]; dsimp only [wQ]; ring
      have hsum_A :
          (∑ j ∈ rest.toFinset, (E.normSq (E.Q j wP) + ∑ k ∈ ball Λ j r, E.normSq (E.Q k wP))) +
          (∑ j ∈ rest.toFinset, (E.normSq (E.Q j wQ) + ∑ k ∈ ball Λ j r, E.normSq (E.Q k wQ))) +
          (E.normSq wQ + ∑ k ∈ ball Λ i r, E.normSq (E.Q k w)) =
          ∑ j ∈ (i :: rest).toFinset,
            (E.normSq (E.Q j w) + ∑ k ∈ ball Λ j r, E.normSq (E.Q k w)) := by
        rw [List.toFinset_cons, Finset.sum_insert hi_not_fin, ← Finset.sum_add_distrib]
        have h1 :
            ∑ j ∈ rest.toFinset,
              ((E.normSq (E.Q j wP) + ∑ k ∈ ball Λ j r, E.normSq (E.Q k wP)) +
               (E.normSq (E.Q j wQ) + ∑ k ∈ ball Λ j r, E.normSq (E.Q k wQ))) =
            ∑ j ∈ rest.toFinset,
              (E.normSq (E.Q j w) + ∑ k ∈ ball Λ j r, E.normSq (E.Q k w)) := by
          apply Finset.sum_congr rfl
          intro j _
          have hball_sum :
              (∑ k ∈ ball Λ j r, E.normSq (E.Q k wP)) +
              (∑ k ∈ ball Λ j r, E.normSq (E.Q k wQ)) =
              ∑ k ∈ ball Λ j r, E.normSq (E.Q k w) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun k _ => hpyth_Q k)
          linarith [hpyth_Q j]
        rw [h1]; dsimp only [wQ]; ring
      -- Assemble the four terms cleanly
      have hB_clean :
          B_grad * (rest.length : ℝ) * E.normSq wP +
          B_grad * (rest.length : ℝ) * E.normSq wQ + B_grad * E.normSq w =
          B_grad * ((i :: rest).length : ℝ) * E.normSq w := by
        have hpyth : E.normSq wP + E.normSq wQ = E.normSq w := (pythagoras_PQ E i w).symm
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        calc B_grad * (rest.length : ℝ) * E.normSq wP +
              B_grad * (rest.length : ℝ) * E.normSq wQ + B_grad * E.normSq w
            = B_grad * (rest.length : ℝ) * (E.normSq wP + E.normSq wQ) + B_grad * E.normSq w := by ring
          _ = B_grad * (rest.length : ℝ) * E.normSq w + B_grad * E.normSq w := by rw [hpyth]
          _ = B_grad * ((rest.length : ℝ) + 1) * E.normSq w := by ring
      calc Fent w
          ≤ Fent wP +
            (if E.norm wP = 0 then 0 else 2 * E.norm wP * E.inner wQ (gradF ((E.norm wP)⁻¹ • wP))) +
            Fent wQ + (2 + Real.log 2) * E.normSq wQ := hsplit
        _ ≤ Fent wP + Fent wQ + (2 + Real.log 2) * E.normSq wQ +
            (A_grad * (E.normSq wQ + ∑ k ∈ ball Λ i r, E.normSq (E.Q k w)) +
              B_grad * E.normSq w) := by linarith
        _ ≤ _ := by
            have htot := add_le_add hIH_P hIH_Q
            linarith [congrArg (fun t => L_leaf * t) hsum_L,
              congrArg (fun t => (2 + Real.log 2) * t) hsum_R,
              congrArg (fun t => A_grad * t) hsum_A, hB_clean]
  -- Initial split at the vacuum projection `c • omega + v_perp`
  intro v
  let c : ℝ := E.inner E.omega v
  let v_perp : E.V := v - c • E.omega
  have hsplit0 := hRank (c • E.omega) v_perp
  have hsum0 : c • E.omega + v_perp = v := by simp [v_perp]
  rw [hsum0] at hsplit0
  have hF_om : Fent (c • E.omega) = 0 := by rw [hFsmul, hFom, mul_zero]
  have hG_om :
      (if E.norm (c • E.omega) = 0 then 0
       else 2 * E.norm (c • E.omega) *
         E.inner v_perp (gradF ((E.norm (c • E.omega))⁻¹ • (c • E.omega)))) = 0 := by
    split_ifs with h0
    · rfl
    · have hc_ne : c ≠ 0 := by
        intro hc0; apply h0
        simp [hc0, CommutingExcitationSpace.norm, inner_zero_left]
      have hnorm_c : E.norm (c • E.omega) = |c| := by
        unfold CommutingExcitationSpace.norm
        change Real.sqrt (E.normSq (c • E.omega)) = |c|
        rw [normSq_smul, CommutingExcitationSpace.normSq, E.omega_norm, mul_one, Real.sqrt_sq_eq_abs]
      rw [hnorm_c, smul_smul]
      rcases lt_or_gt_of_ne hc_ne with hlt | hgt
      · rw [abs_of_neg hlt]
        have h1 : (-c)⁻¹ * c = -1 := by field_simp
        rw [h1, neg_one_smul, hGneg, inner_zero_right, mul_zero]
      · rw [abs_of_pos hgt]
        have h1 : c⁻¹ * c = 1 := inv_mul_cancel₀ hc_ne
        rw [h1, one_smul, hGom, inner_zero_right, mul_zero]
  have horth : E.inner E.omega v_perp = 0 := by
    dsimp only [v_perp]
    rw [inner_sub_right, inner_smul_right, E.omega_norm, mul_one]
    dsimp only [c]; ring
  have hQ_eq : ∀ i ∈ Λ, E.Q i v_perp = E.Q i v := by
    intro i hi
    dsimp only [v_perp]
    rw [map_sub, map_smul]
    have hQom : E.Q i E.omega = 0 := by rw [Q_apply, E.P_omega i hi, sub_self]
    rw [hQom, smul_zero, sub_zero]
  have hN_eq : E.numEnergy v_perp = E.numEnergy v :=
    Finset.sum_congr rfl (fun i hi => by rw [hQ_eq i hi])
  have hvp_le : E.normSq v_perp ≤ E.numEnergy v := by
    rw [← hN_eq]
    exact normSq_le_numEnergy_of_orth_omega E v_perp horth
  have htree0 := htree Λ.toList (Finset.nodup_toList Λ)
    (fun i hi => Finset.mem_toList.mp hi) ∅ (Finset.empty_subset Λ)
    (Finset.disjoint_empty_left _) v_perp (fun _ h => by cases h)
    (fun i hi => by
      exfalso
      rw [Finset.mem_sdiff] at hi
      exact hi.2 (Finset.mem_union_right _ (List.mem_toFinset.mpr (Finset.mem_toList.mpr hi.1))))
  have htoFin : Λ.toList.toFinset = Λ := Finset.toList_toFinset Λ
  rw [htoFin, Finset.empty_union, Finset.length_toList] at htree0
  have hball_sum :
      ∑ j ∈ Λ, (E.normSq (E.Q j v_perp) + ∑ k ∈ ball Λ j r, E.normSq (E.Q k v_perp)) ≤
      (1 + ((2 * r + 1) ^ d : ℝ)) * E.numEnergy v := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ j ∈ Λ, E.normSq (E.Q j v_perp) = E.numEnergy v := hN_eq
    have h2 : ∑ j ∈ Λ, ∑ k ∈ ball Λ j r, E.normSq (E.Q k v_perp) ≤
        ((2 * r + 1) ^ d : ℝ) * E.numEnergy v := by
      rw [← hN_eq]
      exact sum_ball_indicator_le (fun k => E.normSq (E.Q k v_perp))
        (fun k => normSq_nonneg E _) r
    linarith
  have hlog2 : 0 ≤ 2 + Real.log 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have hN_vp_eq : ∑ j ∈ Λ, E.normSq (E.Q j v_perp) = E.numEnergy v := hN_eq
  calc Fent v
      ≤ Fent v_perp + (2 + Real.log 2) * E.normSq v_perp := by
        rw [hF_om, hG_om] at hsplit0; linarith
    _ ≤ L_leaf * E.numEnergy v + (2 + Real.log 2) * E.numEnergy v +
        A_grad * ((1 + ((2 * r + 1) ^ d : ℝ)) * E.numEnergy v) +
        B_grad * (Λ.card : ℝ) * E.numEnergy v +
        (2 + Real.log 2) * E.numEnergy v := by
        rw [hN_vp_eq] at htree0
        have hA_le := mul_le_mul_of_nonneg_left hball_sum hA
        have hB_le := mul_le_mul_of_nonneg_left hvp_le (mul_nonneg hB (Nat.cast_nonneg Λ.card))
        have hL2_le := mul_le_mul_of_nonneg_left hvp_le hlog2
        linarith
    _ = (L_leaf + 2 * (2 + Real.log 2) + A_grad * (1 + ((2 * r + 1) ^ d : ℝ)) +
          B_grad * (Λ.card : ℝ)) * E.numEnergy v := by ring

/-! ### Part 5: Typical-projection asymptotic limit (§7.3) -/

private lemma typical_projection_limit
    (D_in D_out a : ℝ) (_hDin : 0 ≤ D_in) (_hDout : 0 ≤ D_out) (ha : 0 < a)
    (hlim : ∀ ε : ℝ, 0 < ε →
      ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ m : ℕ, M₀ ≤ m →
        2 * (-(m : ℝ) * ε) ≤
          a * ((m : ℝ) * (D_in + 3 * ε)) - (m : ℝ) * (D_out - 2 * ε)) :
    D_out ≤ a * D_in := by
  by_contra hlt
  push Not at hlt
  let ε : ℝ := (D_out - a * D_in) / (3 * a + 5)
  have hden : 0 < 3 * a + 5 := by linarith
  have hε : 0 < ε := div_pos (by linarith) hden
  obtain ⟨M₀, hM₀, hbound⟩ := hlim ε hε
  have hm := hbound M₀ le_rfl
  have hMpos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hM₀)
  have hdiv : D_out - a * D_in ≤ (3 * a + 4) * ε := by
    nlinarith
  have heq : (3 * a + 5) * ε = D_out - a * D_in := mul_div_cancel₀ _ (ne_of_gt hden)
  linarith

public theorem proof_core_excitation_comparison_and_entropy_splitting :
    (∀ (d : ℕ) (Λ : Finset (Site d)) (E : CommutingExcitationSpace d Λ) (s : ℕ) (v : E.V),
      (∀ x ∈ Λ, E.Q x (E.ballExc x s v) = E.Q x v) ∧
      (∀ x ∈ Λ, E.normSq (E.ballExc x s v) ≤ ∑ i ∈ ball Λ x s, E.normSq (E.Q i v)) ∧
      (∑ x ∈ Λ, E.normSq (E.ballExc x s v)) ≤ ((2 * s + 1) ^ d : ℝ) * E.numEnergy v) ∧
    (∀ (d : ℕ) (θ C_star C_tail c_tail : ℝ),
      0 < θ → θ ≤ 1 → 0 < C_star → 0 < C_tail → 0 < c_tail →
      ∀ (R_of_p : ℝ → ℕ),
        (∀ p : ℝ, 0 < p → 1 ≤ R_of_p p) →
        ∃ C_cmp : ℝ, 0 < C_cmp ∧
          ∀ (Λ : Finset (Site d)) (E : CommutingExcitationSpace d Λ)
            (eSite : Site d → E.V → ℝ),
            (∀ x v, 0 ≤ eSite x v) →
            (∀ (p : ℝ), 0 < p → ∀ (R : ℕ), R_of_p p ≤ R → ∀ x ∈ Λ, ∀ v : E.V,
              E.normSq (E.Q x v) ≤
                2 * (R : ℝ) ^ (-p) * E.normSq v +
                2 * Real.exp (C_star * (R : ℝ) ^ (6 * d)) * ∑ j ∈ ball Λ x R, eSite j v) →
            (∀ (R s : ℕ), 2 * R ≤ s → ∀ v : E.V,
              ∑ x ∈ Λ, ∑ j ∈ ball Λ x R, eSite j (E.ballExc x s v) ≤
                C_tail * ((2 * R + 1) ^ d : ℝ) *
                  ((∑ j ∈ Λ, eSite j v) +
                    Real.exp (-c_tail * (s : ℝ) ^ θ) * E.numEnergy v)) →
            ∀ v : E.V, E.numEnergy v ≤ C_cmp * ∑ x ∈ Λ, eSite x v) ∧
    (∀ (d : ℕ) (p₀ C_dec : ℝ), ((d + 1 : ℕ) : ℝ) < p₀ → 0 < C_dec →
      ∃ C_act : ℝ, 0 < C_act ∧
        ∀ (ι : Type) [DecidableEq ι] (I : Finset ι) (Λ : Finset (Site d))
          (E : CommutingExcitationSpace d Λ) (center : ι → Site d) (w : ι → ℝ)
          (T_normSq : ι → ℝ) (Msq C_cmp E_val : ℝ),
          0 ≤ C_cmp → 0 ≤ E_val → 0 ≤ Msq →
          (∀ l ∈ I, center l ∈ Λ) →
          (∀ x ∈ Λ, (∑ l ∈ I.filter (fun l => center l = x), (w l) ^ 2) ≤ Msq) →
          (∀ v : E.V, E.numEnergy v ≤ C_cmp * E_val →
            (∀ l ∈ I, ∃ L_cut : ℕ,
              T_normSq l ≤ C_dec * (w l) ^ 2 *
                ∑ s ∈ Finset.range L_cut,
                  (1 + (s : ℝ)) ^ (-p₀) * E.normSq (E.ballExc (center l) s v)) →
            ∑ l ∈ I, T_normSq l ≤ C_act * C_cmp * Msq * E_val)) ∧
    (∀ (d : ℕ) (Λ : Finset (Site d)) (E : CommutingExcitationSpace d Λ)
      (Fent : E.V → ℝ) (gradF : E.V → E.V) (A_grad B_grad L_leaf : ℝ) (r : ℕ),
      0 ≤ A_grad → 0 ≤ B_grad → 0 ≤ L_leaf →
      Fent 0 = 0 → (∀ (c : ℝ) (v : E.V), Fent (c • v) = c ^ 2 * Fent v) →
      Fent E.omega = 0 → gradF E.omega = 0 → gradF (-E.omega) = 0 →
      (∀ X Z : E.V,
        Fent (X + Z) ≤
          Fent X +
          (if E.norm X = 0 then 0 else 2 * E.norm X * E.inner Z (gradF ((E.norm X)⁻¹ • X))) +
          Fent Z + (2 + Real.log 2) * E.normSq Z) →
      (∀ i ∈ Λ, ∀ X : E.V, E.P i X = X → E.norm X = 1 →
        E.norm (E.Q i (gradF X)) ≤
          A_grad * Real.sqrt (∑ j ∈ ball Λ i r, E.normSq (E.Q j X)) + B_grad) →
      (∀ S : Finset (Site d), S ⊆ Λ → ∀ V : E.V,
        (∀ i ∈ S, E.Q i V = V) → (∀ i ∈ Λ \ S, E.P i V = V) → E.norm V = 1 →
        Fent V ≤ L_leaf * (S.card : ℝ)) →
      ∀ v : E.V,
        Fent v ≤
          (L_leaf + 2 * (2 + Real.log 2) + A_grad * (1 + ((2 * r + 1) ^ d : ℝ)) +
            B_grad * (Λ.card : ℝ)) * E.numEnergy v) ∧
    (∀ (D_in D_out a : ℝ), 0 ≤ D_in → 0 ≤ D_out → 0 < a →
      (∀ ε : ℝ, 0 < ε →
        ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ m : ℕ, M₀ ≤ m →
          2 * (-(m : ℝ) * ε) ≤
            a * ((m : ℝ) * (D_in + 3 * ε)) - (m : ℝ) * (D_out - 2 * ε)) →
      D_out ≤ a * D_in) :=
  ⟨fun _ _ E s v =>
    ⟨fun x hx => Q_ballExc E x hx s v,
     fun x _ => normSq_ballExc_le E x s v,
     sum_normSq_ballExc_le E s v⟩,
   two_scale_excitation_comparison,
   local_action_energy_ineq,
   binary_tree_entropy_splitting,
   typical_projection_limit⟩

end QuantumThermalization
