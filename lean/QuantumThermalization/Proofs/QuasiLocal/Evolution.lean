-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Core.PairFilters
import QuantumThermalization.Core.LocalGradLR
import QuantumThermalization.Proofs.LatticeCore
import QuantumThermalization.Proofs.SpinAlgebraProps
import QuantumThermalization.Proofs.SuperOpNorms
import QuantumThermalization.Proofs.SuperTwirl
import QuantumThermalization.Proofs.Theorem72
import QuantumThermalization.Proofs.QuasiLocal.Commutator
import QuantumThermalization.Proofs.QuasiLocal.SuperLR

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Quasi-local norms under commutators with the Hamiltonian and under real-time evolution -/

@[expose] public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

open QuasiLocal

/-- Conjugation `X ↦ e^{itD} X e^{-itD}` as a linear map. -/
noncomputable def timeConj {n : Type*} [Fintype n] [DecidableEq n] (D : Matrix n n ℂ) (t : ℝ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X := alphaConj D (Complex.I * (t : ℂ)) X
  map_add' X Y := by simp [alphaConj, Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp [alphaConj]

/-- The commutator with `ad_D` costs `d` powers in the quasi-local norm. -/
theorem quasilocalNorm_commutator_le (d q r₀ : ℕ) (J : ℝ) (p : ℝ) (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)) (y : Site d), y ∈ Λ →
      ∀ T : SuperOp d q Λ,
        let D := inducedHam I Λ
        quasilocalNorm p y ((commOp D).comp T - T.comp (commOp D)) ≤
          C * quasilocalNorm (p + (d : ℝ)) y T := by
  by_cases hJ : 0 ≤ J
  swap
  · exact ⟨1, one_pos, fun I => absurd I.hJ hJ⟩
  let K : ℝ := (1 + (r₀ : ℝ)) ^ p * (4 * J * (2 : ℝ) ^ d)
  have hK : 0 ≤ K := by positivity
  refine ⟨K + 1, by linarith, fun I Λ y hy T => ?_⟩
  refine quasilocalNorm_map_le (p' := p + (d : ℝ)) hy
    (fun Φ => superComm (commOp (inducedHam I Λ)) Φ)
    (fun s A => superComm_sum_right s _ A) (by linarith) (fun r Φ hΦ => ?_) T
  obtain ⟨h1, h2⟩ := superComm_generator_ball I hΦ
  have hN := superOpHSNorm_nonneg Φ
  have hr : (0 : ℝ) < 1 + (r : ℝ) := by positivity
  have h3 : (1 + ((r + r₀ : ℕ) : ℝ)) ^ p ≤ (1 + (r₀ : ℝ)) ^ p * (1 + (r : ℝ)) ^ p := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hp
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (Nat.cast_nonneg (α := ℝ) r₀)]
  have h4 : (2 * (r : ℝ) + 1) ^ d ≤ (2 : ℝ) ^ d * (1 + (r : ℝ)) ^ d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  calc quasilocalNorm p y (superComm (commOp (inducedHam I Λ)) Φ)
      ≤ (1 + ((r + r₀ : ℕ) : ℝ)) ^ p * superOpHSNorm (superComm (commOp (inducedHam I Λ)) Φ) :=
        quasilocalNorm_le_of_supported p h1
    _ ≤ ((1 + (r₀ : ℝ)) ^ p * (1 + (r : ℝ)) ^ p) *
          (4 * J * ((2 : ℝ) ^ d * (1 + (r : ℝ)) ^ d) * superOpHSNorm Φ) := by
        refine mul_le_mul h3 (h2.trans ?_) (superOpHSNorm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by linarith)) hN
    _ = K * ((1 + (r : ℝ)) ^ (p + (d : ℝ)) * superOpHSNorm Φ) := by
        rw [Real.rpow_add hr, Real.rpow_natCast]; ring
    _ ≤ (K + 1) * ((1 + (r : ℝ)) ^ (p + (d : ℝ)) * superOpHSNorm Φ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-! ### Real-time evolution -/

/-- A uniform bound for the lattice sum of `e^{-|z - y| / 2}`. -/
private lemma exists_exp_sum_bound (d : ℕ) :
    ∃ S : ℝ, 0 < S ∧ ∀ (Λ : Finset (Site d)) (y : Site d),
      ∑ z ∈ Λ, Real.exp (-((l1Dist y z : ℝ) / 2)) ≤ S := by
  obtain ⟨S, hS, hsum⟩ := proof_core_lattice_and_coloring.2.2.2.2.2 d
  let K : ℝ := (2 : ℝ) ^ (d + 2) * ((d + 2).factorial : ℝ) * Real.exp (1 / 2)
  have hK : 0 < K := by positivity
  refine ⟨K * S, mul_pos hK hS, fun Λ y => ?_⟩
  refine le_trans (Finset.sum_le_sum fun z _ => ?_)
    ((Finset.mul_sum Λ _ K).symm.le.trans (mul_le_mul_of_nonneg_left (hsum Λ y) hK.le))
  rw [dist_symm z y]
  have hx : (0 : ℝ) < 1 + (l1Dist y z : ℝ) := by positivity
  have h1 := Real.pow_div_factorial_le_exp (x := (1 + (l1Dist y z : ℝ)) / 2) (by positivity) (d + 2)
  rw [show (1 + (l1Dist y z : ℝ)) / 2 = 1 / 2 + (l1Dist y z : ℝ) / 2 by ring, Real.exp_add,
    show (1 : ℝ) / 2 + (l1Dist y z : ℝ) / 2 = (1 + (l1Dist y z : ℝ)) / 2 by ring, div_pow,
    div_div, div_le_iff₀ (by positivity)] at h1
  rw [Real.rpow_neg hx.le, Real.rpow_natCast, Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
  refine h1.trans (le_of_eq ?_)
  simp only [K]; ring

/-- The radius at which the evolved superoperator is cut. -/
private noncomputable def cutRadius (v t : ℝ) (r : ℕ) : ℕ := 2 * r + 2 * ⌈v * t⌉₊

private lemma cutRadius_le {v t : ℝ} (hv : 0 ≤ v) (ht : 0 ≤ t) (r : ℕ) :
    1 + (cutRadius v t r : ℝ) ≤ (3 + 2 * v) * (1 + t) * (1 + (r : ℝ)) := by
  have h1 : (⌈v * t⌉₊ : ℝ) ≤ v * t + 1 := (Nat.ceil_lt_add_one (mul_nonneg hv ht)).le
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have h2 : (cutRadius v t r : ℝ) = 2 * (r : ℝ) + 2 * (⌈v * t⌉₊ : ℝ) := by
    simp only [cutRadius]; push_cast; ring
  rw [h2]
  have e1 := mul_nonneg hv ht
  have e2 := mul_nonneg hv hr
  have e3 := mul_nonneg ht hr
  have e4 := mul_nonneg e1 hr
  nlinarith

section Pieces

variable {d q r₀ : ℕ} {J : ℝ} {Λ : Finset (Site d)}

private lemma evolved_norm_le {D : Op d q Λ} (hD : D.IsHermitian) {V : ℝ → SuperOp d q Λ}
    (hV : ∀ t Y, V t Y = alphaConj D (Complex.I * (t : ℂ)) Y) (t : ℝ) (T : SuperOp d q Λ) :
    superOpHSNorm ((V t).comp (T.comp (V (-t)))) ≤ superOpHSNorm T := by
  have hN := superOpHSNorm_nonneg T
  have h1 := evolution_norm_le hD hV t
  have h2 := evolution_norm_le hD hV (-t)
  calc _ ≤ superOpHSNorm (V t) * superOpHSNorm (T.comp (V (-t))) := superOpHSNorm_comp_le _ _
    _ ≤ 1 * (superOpHSNorm T * superOpHSNorm (V (-t))) :=
        mul_le_mul h1 (superOpHSNorm_comp_le _ _) (superOpHSNorm_nonneg _) zero_le_one
    _ ≤ 1 * (superOpHSNorm T * 1) := by
        rw [one_mul, one_mul]; exact mul_le_mul_of_nonneg_left h2 hN
    _ = superOpHSNorm T := by ring

/-- Ball approximation of the evolved superoperator. -/
private lemma evolved_ball_approx (I : Interaction d q r₀ J) (y : Site d) (r : ℕ)
    {T : SuperOp d q Λ} (hT : SuperOpSupportedIn (ball Λ y r) (Finset.filter_subset _ _) T)
    {V : ℝ → SuperOp d q Λ}
    (hV : ∀ t Y, V t Y = alphaConj (inducedHam I Λ) (Complex.I * (t : ℂ)) Y)
    {t : ℝ} (ht : 0 ≤ t) {S : ℝ}
    (hS : ∑ z ∈ Λ, Real.exp (-((l1Dist y z : ℝ) / 2)) ≤ S) (l : ℕ) :
    ∃ Ψ : SuperOp d q Λ,
      SuperOpSupportedIn (ball Λ y (cutRadius (superVelocity d r₀ J) t r + l))
        (Finset.filter_subset _ _) Ψ ∧
      superOpHSNorm ((V t).comp (T.comp (V (-t))) - Ψ) ≤
        2 * superOpHSNorm T * S * Real.exp (-(1 / 2) * (l : ℝ)) := by
  let v := superVelocity d r₀ J
  have hN := superOpHSNorm_nonneg T
  obtain ⟨Ψ, h1, h2⟩ := exists_supported_approx
    (Finset.filter_subset _ _ : ball Λ y (cutRadius v t r + l) ⊆ Λ) ((V t).comp (T.comp (V (-t))))
  refine ⟨Ψ, h1, h2.trans ?_⟩
  have hterm : ∀ z ∈ Λ \ ball Λ y (cutRadius v t r + l),
      siteC ((V t).comp (T.comp (V (-t)))) z ≤
        (2 * superOpHSNorm T * Real.exp (-(1 / 2) * (l : ℝ))) *
          Real.exp (-((l1Dist y z : ℝ) / 2)) := by
    intro z hz
    obtain ⟨hzΛ, hzB⟩ := Finset.mem_sdiff.mp hz
    have hfar : cutRadius v t r + l < l1Dist y z := by
      by_contra h
      exact hzB (Finset.mem_filter.mpr ⟨hzΛ, not_lt.mp h⟩)
    have hfar' : 2 * (r : ℝ) + 2 * (⌈v * t⌉₊ : ℝ) + (l : ℝ) ≤ (l1Dist y z : ℝ) := by
      have h := hfar.le
      simp only [cutRadius] at h
      exact_mod_cast h
    have hceil : v * t ≤ (⌈v * t⌉₊ : ℝ) := Nat.le_ceil _
    have hrle : r ≤ l1Dist y z := by simp only [cutRadius] at hfar; omega
    refine (siteC_evolution_le I y r hT hV ht hzΛ).trans ?_
    unfold ballWeight
    rw [mul_div_assoc, ← Real.exp_sub, mul_assoc (2 * superOpHSNorm T), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith)
    rw [Nat.cast_sub hrle]
    change v * t - ((l1Dist y z : ℝ) - (r : ℝ)) ≤ _
    linarith
  calc ∑ z ∈ Λ \ ball Λ y (cutRadius v t r + l), siteC ((V t).comp (T.comp (V (-t)))) z
      ≤ ∑ z ∈ Λ \ ball Λ y (cutRadius v t r + l),
          (2 * superOpHSNorm T * Real.exp (-(1 / 2) * (l : ℝ))) *
            Real.exp (-((l1Dist y z : ℝ) / 2)) := Finset.sum_le_sum hterm
    _ = (2 * superOpHSNorm T * Real.exp (-(1 / 2) * (l : ℝ))) *
          ∑ z ∈ Λ \ ball Λ y (cutRadius v t r + l), Real.exp (-((l1Dist y z : ℝ) / 2)) := by
        rw [Finset.mul_sum]
    _ ≤ (2 * superOpHSNorm T * Real.exp (-(1 / 2) * (l : ℝ))) * S := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ hS) (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          fun _ _ _ => (Real.exp_pos _).le
    _ = _ := by ring

/-- The weighted tail series of the shells. -/
private noncomputable def tailSum (p : ℝ) : ℝ :=
  ∑' m : ℕ, (2 + (m : ℝ)) ^ p * Real.exp (-(1 / 2) * (m : ℝ))

private lemma tailSum_nonneg (p : ℝ) : 0 ≤ tailSum p := tsum_nonneg fun _ => by positivity

private lemma sum_le_tailSum {p : ℝ} (hp : 0 ≤ p) (L : ℕ) :
    ∑ m ∈ Finset.range L, (2 + (m : ℝ)) ^ p * Real.exp (-(1 / 2) * (m : ℝ)) ≤ tailSum p := by
  have hbase := summable_rpow_mul_exp_neg_rpow (p := p) (c := 1 / 2) (θ := 1)
    (by norm_num) one_pos
  refine Summable.sum_le_tsum _ (fun _ _ => by positivity) ?_
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
    (hbase.mul_left ((2 : ℝ) ^ p))
  rw [Real.rpow_one, ← mul_assoc, ← Real.mul_rpow (by norm_num) (by positivity)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m]) hp)
    (Real.exp_pos _).le

/-- Telescoping over ball approximants. -/
private lemma quasilocalNorm_le_of_approx {p : ℝ} (hp : 0 ≤ p) {y : Site d} (hy : y ∈ Λ)
    (W : SuperOp d q Λ) (R : ℕ) {N E : ℝ} (hE : 0 ≤ E) (hW : superOpHSNorm W ≤ N)
    (happ : ∀ l : ℕ, ∃ Ψ : SuperOp d q Λ,
      SuperOpSupportedIn (ball Λ y (R + l)) (Finset.filter_subset _ _) Ψ ∧
      superOpHSNorm (W - Ψ) ≤ E * Real.exp (-(1 / 2) * (l : ℝ))) :
    quasilocalNorm p y W ≤ (1 + (R : ℝ)) ^ p * (N + E + 2 * E * tailSum p) := by
  choose Ψ hΨs hΨn using happ
  let L : ℕ := diam Λ + 1
  let P : ℕ → SuperOp d q Λ := fun l => if l < L then Ψ l else W
  have hPs : ∀ l, SuperOpSupportedIn (ball Λ y (R + l)) (Finset.filter_subset _ _) (P l) := by
    intro l
    by_cases hl : l < L
    · simpa only [P, hl, ite_true] using hΨs l
    · have hdiam : diam Λ ≤ R + l := by omega
      simp only [P, hl, ite_false]
      exact superOpSupportedIn_mono (Finset.Subset.refl Λ) (Finset.filter_subset _ _)
        (by change Λ ⊆ ball Λ y (R + l); rw [ball_eq_univ_of_diam_le hy hdiam])
        (superOpSupportedIn_univ Λ W)
  have hPn : ∀ l, superOpHSNorm (W - P l) ≤ E * Real.exp (-(1 / 2) * (l : ℝ)) := by
    intro l
    by_cases hl : l < L
    · simpa only [P, hl, ite_true] using hΨn l
    · simp only [P, hl, ite_false, sub_self, superOpHSNorm_zero_eq]
      positivity
  have hPL : P L = W := by simp only [P, lt_irrefl, ite_false]
  have htele : W = P 0 + ∑ l ∈ Finset.range L, (P (l + 1) - P l) := by
    rw [Finset.sum_range_sub, hPL]; abel
  have hzero : quasilocalNorm p y (P 0) ≤ (1 + (R : ℝ)) ^ p * (N + E) := by
    refine (quasilocalNorm_le_of_supported p (hPs 0)).trans ?_
    rw [Nat.add_zero]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := superOpHSNorm_sub_le W (W - P 0)
    have h2 := hPn 0
    rw [sub_sub_cancel] at h1
    rw [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h2
    linarith
  have hshell : ∀ l, quasilocalNorm p y (P (l + 1) - P l) ≤
      ((1 + (R : ℝ)) ^ p * (2 * E)) * ((2 + (l : ℝ)) ^ p * Real.exp (-(1 / 2) * (l : ℝ))) := by
    intro l
    have hsup : SuperOpSupportedIn (ball Λ y (R + (l + 1))) (Finset.filter_subset _ _)
        (P (l + 1) - P l) :=
      superOpSupportedIn_sub_t72 _ (hPs (l + 1)) (superOpSupportedIn_mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _) (fun x hx => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hx).1, by have := (Finset.mem_filter.mp hx).2; omega⟩) (hPs l))
    have hnorm : superOpHSNorm (P (l + 1) - P l) ≤ 2 * E * Real.exp (-(1 / 2) * (l : ℝ)) := by
      have h1 := superOpHSNorm_sub_le (W - P l) (W - P (l + 1))
      rw [sub_sub_sub_cancel_left] at h1
      have h2 := hPn l
      have h3 := hPn (l + 1)
      have h4 : Real.exp (-(1 / 2) * ((l + 1 : ℕ) : ℝ)) ≤ Real.exp (-(1 / 2) * (l : ℝ)) := by
        rw [Real.exp_le_exp]; push_cast; linarith
      have h5 := mul_le_mul_of_nonneg_left h4 hE
      linarith
    have hpow : (1 + ((R + (l + 1) : ℕ) : ℝ)) ^ p ≤ (1 + (R : ℝ)) ^ p * (2 + (l : ℝ)) ^ p := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ hp
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) R) (Nat.cast_nonneg (α := ℝ) l),
        Nat.cast_nonneg (α := ℝ) R]
    refine (quasilocalNorm_le_of_supported p hsup).trans
      ((mul_le_mul hpow hnorm (superOpHSNorm_nonneg _) (by positivity)).trans (le_of_eq ?_))
    ring
  calc quasilocalNorm p y W
      ≤ quasilocalNorm p y (P 0) +
          quasilocalNorm p y (∑ l ∈ Finset.range L, (P (l + 1) - P l)) := by
        conv_lhs => rw [htele]
        exact quasilocalNorm_add_le_of_mem p hy _ _
    _ ≤ (1 + (R : ℝ)) ^ p * (N + E) + ∑ l ∈ Finset.range L, ((1 + (R : ℝ)) ^ p * (2 * E)) *
          ((2 + (l : ℝ)) ^ p * Real.exp (-(1 / 2) * (l : ℝ))) :=
        add_le_add hzero ((quasilocalNorm_sum_le_of_mem p hy _ _).trans
          (Finset.sum_le_sum fun l _ => hshell l))
    _ ≤ (1 + (R : ℝ)) ^ p * (N + E) + ((1 + (R : ℝ)) ^ p * (2 * E)) * tailSum p := by
        rw [← Finset.mul_sum]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_tailSum hp L) (by positivity))
    _ = _ := by ring

/-- The evolution bound for one ball-supported piece and nonnegative times. -/
private lemma quasilocalNorm_evolved_piece (I : Interaction d q r₀ J) {p : ℝ} (hp : 0 ≤ p)
    {y : Site d} (hy : y ∈ Λ) (r : ℕ)
    {T : SuperOp d q Λ} (hT : SuperOpSupportedIn (ball Λ y r) (Finset.filter_subset _ _) T)
    {V : ℝ → SuperOp d q Λ}
    (hV : ∀ t Y, V t Y = alphaConj (inducedHam I Λ) (Complex.I * (t : ℂ)) Y)
    {t : ℝ} (ht : 0 ≤ t) {S : ℝ} (hS0 : 0 < S)
    (hS : ∑ z ∈ Λ, Real.exp (-((l1Dist y z : ℝ) / 2)) ≤ S) :
    quasilocalNorm p y ((V t).comp (T.comp (V (-t)))) ≤
      ((3 + 2 * superVelocity d r₀ J) ^ p * (1 + 2 * S + 4 * S * tailSum p)) *
        ((1 + t) ^ p * ((1 + (r : ℝ)) ^ p * superOpHSNorm T)) := by
  have hv : 0 ≤ superVelocity d r₀ J := superVelocity_nonneg I.hJ
  have hN := superOpHSNorm_nonneg T
  have htail := tailSum_nonneg p
  have h1 := quasilocalNorm_le_of_approx hp hy ((V t).comp (T.comp (V (-t))))
    (cutRadius (superVelocity d r₀ J) t r) (N := superOpHSNorm T) (E := 2 * superOpHSNorm T * S)
    (by positivity) (evolved_norm_le (inducedHam_isHermitian I Λ) hV t T)
    (evolved_ball_approx I y r hT hV ht hS)
  have h2 : (1 + (cutRadius (superVelocity d r₀ J) t r : ℝ)) ^ p ≤
      (3 + 2 * superVelocity d r₀ J) ^ p * (1 + t) ^ p * (1 + (r : ℝ)) ^ p := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (cutRadius_le hv ht r) hp
  refine h1.trans ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans (le_of_eq ?_))
  ring

end Pieces

private lemma timeConj_neg {n : Type*} [Fintype n] [DecidableEq n] (D : Matrix n n ℂ) (t : ℝ)
    (Y : Matrix n n ℂ) : timeConj D (-t) Y = alphaConj (-D) (Complex.I * (t : ℂ)) Y := by
  change alphaConj D (Complex.I * ((-t : ℝ) : ℂ)) Y = _
  unfold alphaConj
  simp only [Complex.ofReal_neg, mul_neg, neg_neg, smul_neg, neg_smul]

/-- Real-time evolution costs `d + 2` powers and grows polynomially in time. -/
theorem quasilocalNorm_evolution_le (d q r₀ : ℕ) (J : ℝ) (p : ℝ) (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)) (y : Site d), y ∈ Λ →
      ∀ (T : SuperOp d q Λ) (t : ℝ),
        let D := inducedHam I Λ
        quasilocalNorm p y ((timeConj D t).comp (T.comp (timeConj D (-t)))) ≤
          C * (1 + |t|) ^ (p + (d : ℝ) + 2) * quasilocalNorm (p + (d : ℝ) + 2) y T := by
  by_cases hJ : 0 ≤ J
  swap
  · exact ⟨1, one_pos, fun I => absurd I.hJ hJ⟩
  obtain ⟨S, hS0, hS⟩ := exists_exp_sum_bound d
  have hv : 0 ≤ superVelocity d r₀ J := superVelocity_nonneg hJ
  have htail := tailSum_nonneg p
  let C : ℝ := (3 + 2 * superVelocity d r₀ J) ^ p * (1 + 2 * S + 4 * S * tailSum p)
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun I Λ y hy T t => ?_⟩
  have hpp : p ≤ p + (d : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  refine quasilocalNorm_map_le (p' := p + (d : ℝ) + 2) hy
    (fun Φ => (timeConj (inducedHam I Λ) t).comp (Φ.comp (timeConj (inducedHam I Λ) (-t))))
    (fun s A => LinearMap.ext fun Y => by
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum])
    (by positivity) (fun r Φ hΦ => ?_) T
  have hN := superOpHSNorm_nonneg Φ
  have hpiece : quasilocalNorm p y
      ((timeConj (inducedHam I Λ) t).comp (Φ.comp (timeConj (inducedHam I Λ) (-t)))) ≤
      C * ((1 + |t|) ^ p * ((1 + (r : ℝ)) ^ p * superOpHSNorm Φ)) := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
      exact quasilocalNorm_evolved_piece I hp hy r hΦ (V := timeConj (inducedHam I Λ))
        (fun _ _ => rfl) ht hS0 (hS Λ y)
    · rw [abs_of_nonpos ht]
      have h := quasilocalNorm_evolved_piece (negInteraction I) hp hy r hΦ
        (V := fun s => timeConj (inducedHam I Λ) (-s))
        (fun s Y => by rw [inducedHam_negInteraction]; exact timeConj_neg _ s Y)
        (neg_nonneg.mpr ht) hS0 (hS Λ y)
      simpa only [neg_neg] using h
  refine hpiece.trans ?_
  have h1 : (1 + |t|) ^ p ≤ (1 + |t|) ^ (p + (d : ℝ) + 2) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) hpp
  have h2 : (1 + (r : ℝ)) ^ p ≤ (1 + (r : ℝ)) ^ (p + (d : ℝ) + 2) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) r]) hpp
  rw [mul_assoc C]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  exact mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 hN) (by positivity) (by positivity)

end QuantumThermalization
