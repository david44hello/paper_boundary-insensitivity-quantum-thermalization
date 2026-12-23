-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Proofs.SemigroupLR.Defs
import QuantumThermalization.Proofs.LatticeCore
import QuantumThermalization.Proofs.SpinAlgebraProps
import QuantumThermalization.Proofs.MatrixTraceProps
import QuantumThermalization.Proofs.PauliTwirl
import QuantumThermalization.Proofs.SuperOpNorms
import QuantumThermalization.Proofs.SuperTwirl
import QuantumThermalization.Proofs.SemigroupDuhamel

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The commutator defect of a sum of quasi-local maps

For a superoperator `Φ` and an on-site Pauli matrix `P` the commutator defect is
`[Φ A, P] - Φ [A, P]`. This file bounds it in three steps:
1. a map supported in `S` that kills the identity has zero defect at sites outside `S`, and at
   sites of `S` its defect is controlled by the Pauli commutators of `A` at the sites of `S`;
2. the kernel `∑ x, ∑ j ≥ |x - z|, e^{-κ j} ∑_{w ∈ B_x(j)}` maps a slowly varying weight `a`
   to a multiple of itself, uniformly in the volume;
3. a sum over sites of maps with exponentially small tails is split into shells, and the first
   two steps are applied to each shell (`commDefect_sum_le`).
-/

public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

section Algebra

variable {d q : ℕ} {Λ : Finset (Site d)}

private lemma commDefect_add_left (Φ Ψ : SuperOp d q Λ) (P A : Op d q Λ) :
    commDefect (Φ + Ψ) P A = commDefect Φ P A + commDefect Ψ P A := by
  simp only [commDefect, LinearMap.add_apply, Matrix.add_mul, Matrix.mul_add]
  abel

private lemma commDefect_zero_left (P A : Op d q Λ) :
    commDefect (0 : SuperOp d q Λ) P A = 0 := by
  simp [commDefect]

private lemma commDefect_sum_left {ι : Type*} (s : Finset ι) (Φ : ι → SuperOp d q Λ)
    (P A : Op d q Λ) :
    commDefect (∑ i ∈ s, Φ i) P A = ∑ i ∈ s, commDefect (Φ i) P A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [commDefect_zero_left]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, commDefect_add_left, ih]

private lemma commDefect_sub_right (Φ : SuperOp d q Λ) (P A B : Op d q Λ) :
    commDefect Φ P (A - B) = commDefect Φ P A - commDefect Φ P B := by
  simp only [commDefect, map_sub, Matrix.sub_mul, Matrix.mul_sub]
  abel

private lemma opNorm_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → Op d q Λ) :
    opNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, opNorm (f i) :=
  norm_sum_le s f

end Algebra

section Supported

variable {d q : ℕ} {Λ : Finset (Site d)}

private lemma opNorm_comm_le_two {P : Op d q Λ} (hP : opNorm P ≤ 1) (X : Op d q Λ) :
    opNorm (X * P - P * X) ≤ 2 * opNorm X := by
  have h1 : opNorm (X * P) ≤ opNorm X :=
    (opNorm_mul_le X P).trans (mul_le_of_le_one_right (opNorm_nonneg X) hP)
  have h2 : opNorm (P * X) ≤ opNorm X :=
    (opNorm_mul_le P X).trans (mul_le_of_le_one_left (opNorm_nonneg X) hP)
  linarith [opNorm_sub_le (X * P) (P * X)]

/-- The defect of a map with norm at most `m` is at most `4 m ‖A‖`. -/
private lemma opNorm_commDefect_le (Ψ : SuperOp d q Λ) {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ B, opNorm (Ψ B) ≤ m * opNorm B) {P : Op d q Λ} (hP : opNorm P ≤ 1)
    (A : Op d q Λ) : opNorm (commDefect Ψ P A) ≤ 4 * m * opNorm A := by
  have h1 := opNorm_comm_le_two hP (Ψ A)
  have h2 := hm (A * P - P * A)
  have h3 := mul_le_mul_of_nonneg_left (opNorm_comm_le_two hP A) hm0
  have h4 := opNorm_sub_le (Ψ A * P - P * Ψ A) (Ψ (A * P - P * A))
  have h5 := hm A
  unfold commDefect
  linarith

/-- A map supported in `S` has no commutator defect at a site outside `S`. -/
private lemma commDefect_eq_zero_of_notMem {S : Finset (Site d)} (hS : S ⊆ Λ)
    {M : SuperOp d q Λ} (hM : SuperOpSupportedIn S hS M) {z : Site d} (hz : z ∈ Λ)
    (hzS : z ∉ S) (u : Fin (4 ^ q)) (A : Op d q Λ) :
    commDefect M (onSitePauli hz u) A = 0 := by
  have hz' : ({z} : Finset (Site d)) ⊆ Λ := Finset.singleton_subset_iff.mpr hz
  have hdisj : Disjoint S ({z} : Finset (Site d)) := Finset.disjoint_singleton_right.mpr hzS
  have hR := LinearMap.congr_fun (superOp_comm_of_disjoint hS hz' hdisj hM
    (superOpSupportedIn_lrMul hz' 1 (pauliAtSingleton z u))) A
  have hL := LinearMap.congr_fun (superOp_comm_of_disjoint hS hz' hdisj hM
    (superOpSupportedIn_lrMul hz' (pauliAtSingleton z u) 1)) A
  simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, embedOp_one, Matrix.one_mul,
    Matrix.mul_one, ← onSitePauli_eq_embedOp hz u] at hR hL
  rw [commDefect, map_sub, hR, hL, sub_self]

/-- A map supported in `S` that kills the identity kills every operator living off `S`. -/
private lemma apply_embedOp_off_eq_zero {S : Finset (Site d)} (hS : S ⊆ Λ)
    {M : SuperOp d q Λ} (hM : SuperOpSupportedIn S hS M) (hM1 : M 1 = 0)
    (N : Op d q (Λ \ S)) : M (embedOp Finset.sdiff_subset N) = 0 := by
  obtain ⟨M₀, hM₀⟩ := hM
  have h1 := hM₀ 1 1
  have h2 := hM₀ 1 N
  rw [embedOp_one, embedOp_one, Matrix.mul_one, Matrix.mul_one, hM1] at h1
  rw [embedOp_one, Matrix.one_mul, ← h1, Matrix.zero_mul] at h2
  exact h2

/-- Removing the part of `A` on `S` by the Pauli twirl costs at most the averaged commutators. -/
private lemma exists_off_support_approx {S : Finset (Site d)} (hS : S ⊆ Λ) (A : Op d q Λ)
    (b : Site d → ℝ)
    (hb : ∀ w (hw : w ∈ Λ), w ∈ S → ∀ u : Fin (4 ^ q),
      opNorm (A * onSitePauli hw u - onSitePauli hw u * A) ≤ b w) :
    ∃ N : Op d q (Λ \ S), opNorm (A - embedOp Finset.sdiff_subset N) ≤ ∑ w ∈ S, b w := by
  have hxs : ∀ x ∈ S.toList, x ∈ Λ := fun x hx => hS (Finset.mem_toList.mp hx)
  have hoff := seqTwirl_mem_support_off S.toList hxs A
  have hsum := opNorm_sub_seqTwirl_le S.toList (Finset.nodup_toList S) hxs A
  have hterm : ∀ x ∈ S.toList.toFinset.attach,
      ((4 : ℝ) ^ q)⁻¹ * ∑ u : Fin (4 ^ q),
        opNorm (A * onSitePauli (hxs x.1 (List.mem_toFinset.mp x.2)) u -
          onSitePauli (hxs x.1 (List.mem_toFinset.mp x.2)) u * A) ≤ b x.1 := by
    intro x _
    have hx : x.1 ∈ S := Finset.mem_toList.mp (List.mem_toFinset.mp x.2)
    have hle : ∑ u : Fin (4 ^ q),
        opNorm (A * onSitePauli (hxs x.1 (List.mem_toFinset.mp x.2)) u -
          onSitePauli (hxs x.1 (List.mem_toFinset.mp x.2)) u * A) ≤ (4 : ℝ) ^ q * b x.1 := by
      refine (Finset.sum_le_sum fun u _ => hb x.1 _ hx u).trans (le_of_eq ?_)
      simp [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans (le_of_eq ?_)
    field_simp
  have hsum' : opNorm (A - seqTwirl S.toList A) ≤ ∑ w ∈ S, b w := by
    refine hsum.trans ((Finset.sum_le_sum hterm).trans (le_of_eq ?_))
    rw [Finset.sum_attach S.toList.toFinset b, Finset.toList_toFinset]
  rw [Finset.toList_toFinset] at hoff
  obtain ⟨N, hN⟩ := hoff
  exact ⟨N, hN ▸ hsum'⟩

/-- The defect of a map that is supported in `S` and kills the identity is controlled by the
commutators of `A` with the Pauli matrices at the sites of `S`. -/
private lemma commDefect_supported_le {S : Finset (Site d)} (hS : S ⊆ Λ)
    {M : SuperOp d q Λ} (hM : SuperOpSupportedIn S hS M) (hM1 : M 1 = 0) {m : ℝ}
    (hm0 : 0 ≤ m) (hm : ∀ B, opNorm (M B) ≤ m * opNorm B)
    {z : Site d} (hz : z ∈ Λ) (hzS : z ∈ S) (u : Fin (4 ^ q)) (A : Op d q Λ) (b : Site d → ℝ)
    (hb : ∀ w (hw : w ∈ Λ), w ∈ S → ∀ u' : Fin (4 ^ q),
      opNorm (A * onSitePauli hw u' - onSitePauli hw u' * A) ≤ b w) :
    opNorm (commDefect M (onSitePauli hz u) A) ≤ 4 * m * ∑ w ∈ S, b w := by
  obtain ⟨N, hN⟩ := exists_off_support_approx hS A b hb
  have hcomm : embedOp Finset.sdiff_subset N * onSitePauli hz u =
      onSitePauli hz u * embedOp Finset.sdiff_subset N := by
    rw [onSitePauli_eq_embedOp hz u]
    exact embedOp_comm_of_disjoint _ _
      (Finset.disjoint_singleton_right.mpr fun h => (Finset.mem_sdiff.mp h).2 hzS) _ _
  have hzero : commDefect M (onSitePauli hz u) (embedOp Finset.sdiff_subset N) = 0 := by
    rw [commDefect, apply_embedOp_off_eq_zero hS hM hM1 N, hcomm, sub_self, map_zero]
    simp
  have heq : commDefect M (onSitePauli hz u) A =
      commDefect M (onSitePauli hz u) (A - embedOp Finset.sdiff_subset N) := by
    rw [commDefect_sub_right, hzero, sub_zero]
  rw [heq]
  exact (opNorm_commDefect_le M hm0 hm (opNorm_onSitePauli_le_one hz u) _).trans
    (mul_le_mul_of_nonneg_left hN (by positivity))

end Supported

section RowSum

private lemma dist_comm' {d : ℕ} (x y : Site d) : l1Dist x y = l1Dist y x :=
  (proof_core_lattice_and_coloring.1 d x y y).2.1

private lemma dist_triangle' {d : ℕ} (x y z : Site d) :
    l1Dist x z ≤ l1Dist x y + l1Dist y z :=
  (proof_core_lattice_and_coloring.1 d x y z).2.2.1

private lemma card_ball_le_real {d : ℕ} (Λ : Finset (Site d)) (x : Site d) (r : ℕ) :
    ((ball Λ x r).card : ℝ) ≤ (2 * (r : ℝ) + 1) ^ d := by
  exact_mod_cast proof_core_lattice_and_coloring.2.2.1 d Λ x r

/-- A polynomial is bounded by a slowly growing exponential. -/
private lemma poly_le_exp (m : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ, (2 * (j : ℝ) + 1) ^ m ≤ K * Real.exp (κ / 4 * (j : ℝ)) := by
  have hβ : 0 < κ / 8 := by positivity
  refine ⟨(m.factorial : ℝ) * ((κ / 8) ^ m)⁻¹ * Real.exp (κ / 8), by positivity, fun j => ?_⟩
  have h := Real.pow_div_factorial_le_exp (x := κ / 8 * (2 * (j : ℝ) + 1)) (by positivity) m
  have hexp : Real.exp (κ / 8 * (2 * (j : ℝ) + 1)) =
      Real.exp (κ / 8) * Real.exp (κ / 4 * (j : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp, div_le_iff₀ (by positivity), mul_pow] at h
  have hpos : 0 < (κ / 8) ^ m := by positivity
  calc (2 * (j : ℝ) + 1) ^ m
      = ((κ / 8) ^ m)⁻¹ * ((κ / 8) ^ m * (2 * (j : ℝ) + 1) ^ m) := by
        field_simp
    _ ≤ ((κ / 8) ^ m)⁻¹ *
          (Real.exp (κ / 8) * Real.exp (κ / 4 * (j : ℝ)) * (m.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- Sum of a slowly varying weight over a ball of radius `j` that contains `z`. -/
private lemma ball_weight_le {d : ℕ} {κ : ℝ} (hκ : 0 < κ) (Λ : Finset (Site d))
    (a : Site d → ℝ) (ha0 : ∀ w, 0 ≤ a w)
    (ha : ∀ w z, a w ≤ Real.exp (κ / 4 * (l1Dist w z : ℝ)) * a z)
    {x z : Site d} {j : ℕ} (hxz : l1Dist x z ≤ j) :
    ∑ w ∈ ball Λ x j, a w ≤
      (2 * (j : ℝ) + 1) ^ d * (Real.exp (κ / 2 * (j : ℝ)) * a z) := by
  have hterm : ∀ w ∈ ball Λ x j, a w ≤ Real.exp (κ / 2 * (j : ℝ)) * a z := by
    intro w hw
    have hxw : l1Dist x w ≤ j := (Finset.mem_filter.mp hw).2
    have hwz : l1Dist w z ≤ 2 * j := by
      have h1 := dist_triangle' w x z
      rw [dist_comm' w x] at h1
      omega
    have hwz' : (l1Dist w z : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast hwz
    refine (ha w z).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (ha0 z))
    nlinarith
  have hsum := Finset.sum_le_card_nsmul _ _ _ hterm
  rw [nsmul_eq_mul] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_right (card_ball_le_real Λ x j)
    (mul_nonneg (Real.exp_pos _).le (ha0 z)))

/-- The part of the row sum that belongs to one radius `j`. -/
private lemma shell_row_le {d : ℕ} {κ C₁ : ℝ} (hκ : 0 < κ) (hC₁ : 0 < C₁)
    (Λ : Finset (Site d)) (a : Site d → ℝ) (ha0 : ∀ w, 0 ≤ a w)
    (ha : ∀ w z, a w ≤ Real.exp (κ / 4 * (l1Dist w z : ℝ)) * a z) (z : Site d) (j : ℕ) :
    ∑ x ∈ Λ, (if l1Dist x z ≤ j then
        4 * C₁ * Real.exp (-κ * (j : ℝ)) * ∑ w ∈ ball Λ x j, a w else 0) ≤
      4 * C₁ * a z * ((2 * (j : ℝ) + 1) ^ (2 * d) * Real.exp (-(κ / 2) * (j : ℝ))) := by
  have hfilter : Λ.filter (fun x => l1Dist x z ≤ j) = ball Λ z j := by
    unfold ball
    exact Finset.filter_congr fun x _ => by rw [dist_comm' x z]
  have hterm : ∀ x ∈ ball Λ z j,
      4 * C₁ * Real.exp (-κ * (j : ℝ)) * ∑ w ∈ ball Λ x j, a w ≤
      4 * C₁ * Real.exp (-κ * (j : ℝ)) *
        ((2 * (j : ℝ) + 1) ^ d * (Real.exp (κ / 2 * (j : ℝ)) * a z)) := by
    intro x hx
    have hxz : l1Dist x z ≤ j := by
      rw [dist_comm' x z]; exact (Finset.mem_filter.mp hx).2
    exact mul_le_mul_of_nonneg_left (ball_weight_le hκ Λ a ha0 ha hxz) (by positivity)
  rw [← Finset.sum_filter, hfilter]
  have hsum := Finset.sum_le_card_nsmul _ _ _ hterm
  rw [nsmul_eq_mul] at hsum
  have hnn : 0 ≤ 4 * C₁ * Real.exp (-κ * (j : ℝ)) *
      ((2 * (j : ℝ) + 1) ^ d * (Real.exp (κ / 2 * (j : ℝ)) * a z)) := by
    have := ha0 z
    positivity
  refine hsum.trans ((mul_le_mul_of_nonneg_right (card_ball_le_real Λ z j) hnn).trans
    (le_of_eq ?_))
  have hexp : Real.exp (-κ * (j : ℝ)) * Real.exp (κ / 2 * (j : ℝ)) =
      Real.exp (-(κ / 2) * (j : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← hexp, two_mul d, pow_add]
  ring

/-- Summed over all centres and radii, the shell kernel maps a slowly varying weight to a
multiple of itself, uniformly in the region. -/
private lemma shell_kernel_row_sum (d : ℕ) {κ C₁ : ℝ} (hκ : 0 < κ) (hC₁ : 0 < C₁) :
    ∃ v : ℝ, 0 < v ∧ ∀ (Λ : Finset (Site d)) (a : Site d → ℝ), (∀ w, 0 ≤ a w) →
      (∀ w z, a w ≤ Real.exp (κ / 4 * (l1Dist w z : ℝ)) * a z) → ∀ (z : Site d) (N : ℕ),
      ∑ x ∈ Λ, ∑ j ∈ Finset.range (N + 1),
        (if l1Dist x z ≤ j then
          4 * C₁ * Real.exp (-κ * (j : ℝ)) * ∑ w ∈ ball Λ x j, a w else 0) ≤ v * a z := by
  obtain ⟨K, hK, hpoly⟩ := poly_le_exp (2 * d) hκ
  have hr1 : Real.exp (-(κ / 4)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr0 : 0 ≤ Real.exp (-(κ / 4)) := (Real.exp_pos _).le
  have hgap : 0 < 1 - Real.exp (-(κ / 4)) := by linarith
  refine ⟨4 * C₁ * K * (1 - Real.exp (-(κ / 4)))⁻¹, by positivity, ?_⟩
  intro Λ a ha0 ha z N
  have hz0 : 0 ≤ 4 * C₁ * a z := by have := ha0 z; positivity
  have hstep : ∀ j ∈ Finset.range (N + 1),
      ∑ x ∈ Λ, (if l1Dist x z ≤ j then
        4 * C₁ * Real.exp (-κ * (j : ℝ)) * ∑ w ∈ ball Λ x j, a w else 0) ≤
      4 * C₁ * a z * (K * Real.exp (-(κ / 4)) ^ j) := by
    intro j _
    refine (shell_row_le hκ hC₁ Λ a ha0 ha z j).trans (mul_le_mul_of_nonneg_left ?_ hz0)
    refine (mul_le_mul_of_nonneg_right (hpoly j) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul]
    congr 2
    ring
  have hgeom : ∑ j ∈ Finset.range (N + 1), Real.exp (-(κ / 4)) ^ j ≤
      (1 - Real.exp (-(κ / 4)))⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr0 hr1]
    exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ fun j _ => pow_nonneg hr0 j
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  calc 4 * C₁ * a z * (K * ∑ j ∈ Finset.range (N + 1), Real.exp (-(κ / 4)) ^ j)
      ≤ 4 * C₁ * a z * (K * (1 - Real.exp (-(κ / 4)))⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgeom hK.le) hz0
    _ = _ := by ring

end RowSum

section Shells

variable {d q : ℕ} {Λ : Finset (Site d)}

/-- Differences of consecutive local approximations. -/
private noncomputable def shell (Φ : ℕ → SuperOp d q Λ) : ℕ → SuperOp d q Λ
  | 0 => Φ 0
  | j + 1 => Φ (j + 1) - Φ j

private lemma sum_shell (Φ : ℕ → SuperOp d q Λ) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), shell Φ j = Φ N := by
  induction N with
  | zero => simp [shell]
  | succ N ih => rw [Finset.sum_range_succ, ih, shell]; abel

private lemma shell_supported (Φ : ℕ → SuperOp d q Λ) (x : Site d)
    (hΦ : ∀ j, SuperOpSupportedIn (ball Λ x j) (Finset.filter_subset _ _) (Φ j)) (j : ℕ) :
    SuperOpSupportedIn (ball Λ x j) (Finset.filter_subset _ _) (shell Φ j) := by
  cases j with
  | zero => exact hΦ 0
  | succ j =>
    have hsub : ball Λ x j ⊆ ball Λ x (j + 1) := by
      intro y hy
      obtain ⟨hyΛ, hyj⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hyΛ, hyj.trans (Nat.le_succ j)⟩
    have h1 := superOpSupportedIn_mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _) hsub (hΦ j)
    have h2 := superOpSupportedIn_add (hΦ (j + 1)) (superOpSupportedIn_smul (-1 : ℂ) h1)
    have h3 : shell Φ (j + 1) = Φ (j + 1) + (-1 : ℂ) • Φ j := by
      rw [shell]; module
    rw [h3]
    exact h2

private lemma shell_one (Φ : ℕ → SuperOp d q Λ) (hΦ : ∀ j, Φ j 1 = 0) (j : ℕ) :
    shell Φ j 1 = 0 := by
  cases j with
  | zero => exact hΦ 0
  | succ j => rw [shell, LinearMap.sub_apply, hΦ, hΦ, sub_self]

private lemma shell_norm (L : SuperOp d q Λ) (Φ : ℕ → SuperOp d q Λ) {C κ : ℝ} (hC : 0 < C)
    (hL : superOpCBNorm L ≤ C)
    (hΦ : ∀ j : ℕ, superOpCBNorm (L - Φ j) ≤ C * Real.exp (-κ * (j : ℝ)))
    (hκ : 0 < κ) (j : ℕ) (B : Op d q Λ) :
    opNorm (shell Φ j B) ≤
      C * (1 + Real.exp κ) * Real.exp (-κ * (j : ℝ)) * opNorm B := by
  have hB := opNorm_nonneg B
  have htail : ∀ i : ℕ, opNorm ((L - Φ i) B) ≤ C * Real.exp (-κ * (i : ℝ)) * opNorm B :=
    fun i => (opNorm_apply_le_superOpCBNorm _ B).trans (mul_le_mul_of_nonneg_right (hΦ i) hB)
  cases j with
  | zero =>
    have h1 : opNorm (L B) ≤ C * opNorm B :=
      (opNorm_apply_le_superOpCBNorm L B).trans (mul_le_mul_of_nonneg_right hL hB)
    have h2 := htail 0
    have h3 : shell Φ 0 B = L B - (L - Φ 0) B := by
      rw [shell, LinearMap.sub_apply]; abel
    have h4 := opNorm_sub_le (L B) ((L - Φ 0) B)
    have h5 : 1 ≤ Real.exp κ := Real.one_le_exp hκ.le
    have h6 : C * opNorm B * 1 ≤ C * opNorm B * Real.exp κ :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h2 ⊢
    rw [h3]
    linarith
  | succ j =>
    have h1 := htail j
    have h2 := htail (j + 1)
    have h3 : shell Φ (j + 1) B = (L - Φ j) B - (L - Φ (j + 1)) B := by
      rw [shell, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply]; abel
    have h4 := opNorm_sub_le ((L - Φ j) B) ((L - Φ (j + 1)) B)
    have h5 : Real.exp (-κ * (j : ℝ)) =
        Real.exp κ * Real.exp (-κ * ((j + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [h5] at h1
    rw [h3]
    linarith

/-- The defect of one quasi-local map, split into shells and a small remainder. -/
private lemma commDefect_site_le (L : SuperOp d q Λ) (Φ : ℕ → SuperOp d q Λ) (x : Site d)
    {C κ : ℝ} (hC : 0 < C) (hκ : 0 < κ) (hL : superOpCBNorm L ≤ C)
    (hΦs : ∀ j, SuperOpSupportedIn (ball Λ x j) (Finset.filter_subset _ _) (Φ j))
    (hΦ1 : ∀ j, Φ j 1 = 0)
    (hΦ : ∀ j : ℕ, superOpCBNorm (L - Φ j) ≤ C * Real.exp (-κ * (j : ℝ)))
    (A : Op d q Λ) (b : Site d → ℝ)
    (hb : ∀ w (hw : w ∈ Λ) (u : Fin (4 ^ q)),
      opNorm (A * onSitePauli hw u - onSitePauli hw u * A) ≤ b w)
    {z : Site d} (hz : z ∈ Λ) (u : Fin (4 ^ q)) (N : ℕ) :
    opNorm (commDefect L (onSitePauli hz u) A) ≤
      (∑ j ∈ Finset.range (N + 1), (if l1Dist x z ≤ j then
        4 * (C * (1 + Real.exp κ)) * Real.exp (-κ * (j : ℝ)) * ∑ w ∈ ball Λ x j, b w else 0)) +
      4 * (C * Real.exp (-κ * (N : ℝ))) * opNorm A := by
  have hsplit : L = (∑ j ∈ Finset.range (N + 1), shell Φ j) + (L - Φ N) := by
    rw [sum_shell]; abel
  have hshell : ∀ j ∈ Finset.range (N + 1),
      opNorm (commDefect (shell Φ j) (onSitePauli hz u) A) ≤
      (if l1Dist x z ≤ j then
        4 * (C * (1 + Real.exp κ)) * Real.exp (-κ * (j : ℝ)) * ∑ w ∈ ball Λ x j, b w else 0) := by
    intro j _
    split_ifs with hj
    · have h := commDefect_supported_le (S := ball Λ x j) (Finset.filter_subset _ _)
        (shell_supported Φ x hΦs j)
        (shell_one Φ hΦ1 j) (by positivity) (shell_norm L Φ hC hL hΦ hκ j) hz
        (Finset.mem_filter.mpr ⟨hz, hj⟩) u A b (fun w hw _ u' => hb w hw u')
      refine h.trans (le_of_eq ?_)
      ring
    · rw [commDefect_eq_zero_of_notMem (Finset.filter_subset _ _) (shell_supported Φ x hΦs j) hz
        (fun h => hj (Finset.mem_filter.mp h).2) u A]
      exact le_of_eq norm_zero
  have hrest := opNorm_commDefect_le (L - Φ N) (m := C * Real.exp (-κ * (N : ℝ))) (by positivity)
    (fun B => (opNorm_apply_le_superOpCBNorm _ B).trans
      (mul_le_mul_of_nonneg_right (hΦ N) (opNorm_nonneg B)))
    (opNorm_onSitePauli_le_one hz u) A
  calc opNorm (commDefect L (onSitePauli hz u) A)
      = opNorm ((∑ j ∈ Finset.range (N + 1), commDefect (shell Φ j) (onSitePauli hz u) A) +
          commDefect (L - Φ N) (onSitePauli hz u) A) := by
        rw [← commDefect_sum_left, ← commDefect_add_left, ← hsplit]
    _ ≤ _ := (opNorm_add_le _ _).trans (add_le_add
        ((opNorm_finset_sum_le _ _).trans (Finset.sum_le_sum hshell)) hrest)

end Shells

theorem commDefect_sum_le (d : ℕ) {C_sh c_sh : ℝ} (hC : 0 < C_sh) (hc : 0 < c_sh) :
    ∃ v : ℝ, 0 < v ∧ ∀ {q : ℕ} (Λ : Finset (Site d)) (L_site : ∀ x ∈ Λ, SuperOp d q Λ),
      (∀ x (hx : x ∈ Λ), superOpCBNorm (L_site x hx) ≤ C_sh) →
      (∀ x (hx : x ∈ Λ) (j : ℕ), ∃ Φ : SuperOp d q Λ,
        SuperOpSupportedIn (ball Λ x j) (Finset.filter_subset _ _) Φ ∧
        Φ 1 = 0 ∧ superOpCBNorm (L_site x hx - Φ) ≤ C_sh * Real.exp (-c_sh * (j : ℝ))) →
      ∀ (a : Site d → ℝ), (∀ w, 0 ≤ a w) →
        (∀ w z, a w ≤ Real.exp (c_sh / 4 * (l1Dist w z : ℝ)) * a z) →
        ∀ (A : Op d q Λ) (K : ℝ), 0 ≤ K → PauliCommLe A a K →
          ∀ z (hz : z ∈ Λ) u,
            opNorm (commDefect (∑ x ∈ Λ.attach, L_site x.1 x.2) (onSitePauli hz u) A) ≤
              v * K * a z := by
  have hC₁ : 0 < C_sh * (1 + Real.exp c_sh) := by positivity
  obtain ⟨v, hv, hrow⟩ := shell_kernel_row_sum d hc hC₁
  refine ⟨v, hv, ?_⟩
  intro q Λ L_site hL hΦ a ha0 ha A K hK hA z hz u
  choose Φ hΦs hΦ1 hΦn using hΦ
  have hbound : ∀ N : ℕ,
      opNorm (commDefect (∑ x ∈ Λ.attach, L_site x.1 x.2) (onSitePauli hz u) A) ≤
        v * K * a z + (Λ.card : ℝ) * (4 * C_sh * opNorm A) * Real.exp (-c_sh) ^ N := by
    intro N
    let g : Site d → ℝ := fun x =>
      (∑ j ∈ Finset.range (N + 1), (if l1Dist x z ≤ j then
        4 * (C_sh * (1 + Real.exp c_sh)) * Real.exp (-c_sh * (j : ℝ)) *
          ∑ w ∈ ball Λ x j, K * a w else 0)) +
      4 * (C_sh * Real.exp (-c_sh * (N : ℝ))) * opNorm A
    have hsite : ∀ x ∈ Λ.attach,
        opNorm (commDefect (L_site x.1 x.2) (onSitePauli hz u) A) ≤ g x.1 := fun x _ =>
      commDefect_site_le (L_site x.1 x.2) (Φ x.1 x.2) x.1 hC hc (hL x.1 x.2) (hΦs x.1 x.2)
        (hΦ1 x.1 x.2) (hΦn x.1 x.2) A (fun w => K * a w) hA hz u N
    have hrowK := hrow Λ (fun w => K * a w) (fun w => mul_nonneg hK (ha0 w))
      (fun w y => (mul_le_mul_of_nonneg_left (ha w y) hK).trans (le_of_eq (by ring))) z N
    have hexp : Real.exp (-c_sh * (N : ℝ)) = Real.exp (-c_sh) ^ N := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [commDefect_sum_left]
    refine (opNorm_finset_sum_le _ _).trans ((Finset.sum_le_sum hsite).trans ?_)
    rw [Finset.sum_attach Λ g, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hexp]
    refine add_le_add (hrowK.trans (le_of_eq (by ring))) (le_of_eq (by ring))
  have hlim : Filter.Tendsto (fun N : ℕ =>
      v * K * a z + (Λ.card : ℝ) * (4 * C_sh * opNorm A) * Real.exp (-c_sh) ^ N)
      Filter.atTop (nhds (v * K * a z)) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-c_sh)).le
      (Real.exp_lt_one_iff.mpr (by linarith : -c_sh < 0))
    simpa using (h.const_mul ((Λ.card : ℝ) * (4 * C_sh * opNorm A))).const_add (v * K * a z)
  exact ge_of_tendsto' hlim hbound

end QuantumThermalization
