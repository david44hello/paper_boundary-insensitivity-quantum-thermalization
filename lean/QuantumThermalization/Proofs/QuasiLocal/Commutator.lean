-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Core.PairFilters
import QuantumThermalization.Proofs.LatticeCore
import QuantumThermalization.Proofs.SpinAlgebraProps
import QuantumThermalization.Proofs.GibbsBounds
import QuantumThermalization.Proofs.MatrixTraceProps
import QuantumThermalization.Proofs.PauliTwirl
import QuantumThermalization.Proofs.SuperOpNorms
public import QuantumThermalization.Proofs.SuperTwirl
import QuantumThermalization.Proofs.Theorem72

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Commutators of superoperators with the generator of the dynamics

1. The quasi-local norm is subadditive, and a bound for every ball-supported superoperator
   extends to all superoperators (`quasilocalNorm_map_le`).
2. `ad_D` is the sum of the maps `ad_{D_Z}`. The commutator with a superoperator supported in `S`
   only sees the sets `Z` that meet `S`.
3. The commutator of `T` with a superoperator supported in `Z` is controlled by the one-site
   commutators of `T` at the sites of `Z`.
-/

@[expose] public section

namespace QuantumThermalization

namespace QuasiLocal

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

variable {d q : ℕ} {Λ : Finset (Site d)}

/-! ### The quasi-local norm -/

lemma superOpHSNorm_zero_eq : superOpHSNorm (0 : SuperOp d q Λ) = 0 :=
  le_antisymm (superOpHSNorm_le_of_bound 0 le_rfl (fun _ => by simp [hsNorm_zero]))
    (superOpHSNorm_nonneg 0)

/-- Almost optimal decompositions that may be padded by zeros. -/
lemma exists_padded_decomp (p : ℝ) {y : Site d} (hy : y ∈ Λ) (T : SuperOp d q Λ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (R : ℕ) (A : ℕ → SuperOp d q Λ),
      (∀ r, SuperOpSupportedIn (ball Λ y r) (Finset.filter_subset _ _) (A r)) ∧
      ∀ N, R ≤ N → T = ∑ r ∈ Finset.range (N + 1), A r ∧
        ∑ r ∈ Finset.range (N + 1), (1 + (r : ℝ)) ^ p * superOpHSNorm (A r) ≤
          quasilocalNorm p y T + ε := by
  obtain ⟨v, ⟨R, A, hA, hT, hval⟩, hv⟩ :=
    exists_lt_of_csInf_lt (quasilocalNorm_set_nonempty p hy T)
      (show sInf _ < quasilocalNorm p y T + ε from lt_add_of_pos_right _ hε)
  refine ⟨R, fun r => if r ≤ R then A r else 0, fun r => ?_, fun N hN => ⟨?_, ?_⟩⟩
  · by_cases hr : r ≤ R
    · simpa only [hr, ite_true] using hA r hr
    · simpa only [hr, ite_false] using superOpSupportedIn_zero_t72 _
  · rw [hT]
    refine Finset.sum_subset_zero_on_sdiff
      (Finset.range_subset_range.mpr (Nat.succ_le_succ hN)) (fun r hr => ?_) (fun r hr => ?_)
    · have h : ¬ r ≤ R := fun h =>
        (Finset.mem_sdiff.mp hr).2 (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
      simp only [h, ite_false]
    · have h : r ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      simp only [h, ite_true]
  · refine le_trans (le_of_eq ?_) hv.le
    rw [hval]
    symm
    refine Finset.sum_subset_zero_on_sdiff
      (Finset.range_subset_range.mpr (Nat.succ_le_succ hN)) (fun r hr => ?_) (fun r hr => ?_)
    · have h : ¬ r ≤ R := fun h =>
        (Finset.mem_sdiff.mp hr).2 (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
      simp only [h, ite_false, superOpHSNorm_zero_eq, mul_zero]
    · have h : r ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      simp only [h, ite_true]

lemma quasilocalNorm_add_le_of_mem (p : ℝ) {y : Site d} (hy : y ∈ Λ) (T T' : SuperOp d q Λ) :
    quasilocalNorm p y (T + T') ≤ quasilocalNorm p y T + quasilocalNorm p y T' := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨R, A, hA, hT⟩ := exists_padded_decomp p hy T (half_pos hε)
  obtain ⟨R', A', hA', hT'⟩ := exists_padded_decomp p hy T' (half_pos hε)
  obtain ⟨h1, h2⟩ := hT (max R R') (le_max_left _ _)
  obtain ⟨h1', h2'⟩ := hT' (max R R') (le_max_right _ _)
  refine (quasilocalNorm_le_of_decomp p y (T + T') (max R R') (fun r => A r + A' r)
    (fun r _ => superOpSupportedIn_add (hA r) (hA' r))
    (by rw [Finset.sum_add_distrib, ← h1, ← h1'])).trans ?_
  have h3 : ∑ r ∈ Finset.range (max R R' + 1),
      (1 + (r : ℝ)) ^ p * superOpHSNorm (A r + A' r) ≤
      ∑ r ∈ Finset.range (max R R' + 1), (1 + (r : ℝ)) ^ p * superOpHSNorm (A r) +
      ∑ r ∈ Finset.range (max R R' + 1), (1 + (r : ℝ)) ^ p * superOpHSNorm (A' r) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (superOpHSNorm_add_le _ _) (by positivity)
  linarith

lemma quasilocalNorm_le_of_supported (p : ℝ) {y : Site d} {r : ℕ} {T : SuperOp d q Λ}
    (hT : SuperOpSupportedIn (ball Λ y r) (Finset.filter_subset _ _) T) :
    quasilocalNorm p y T ≤ (1 + (r : ℝ)) ^ p * superOpHSNorm T := by
  refine (quasilocalNorm_le_of_decomp p y T r (fun s => if s = r then T else 0)
    (fun s _ => ?_) ?_).trans (le_of_eq ?_)
  · by_cases hs : s = r
    · subst hs; simpa only [ite_true] using hT
    · simpa only [hs, ite_false] using superOpSupportedIn_zero_t72 _
  · rw [Finset.sum_ite_eq' (Finset.range (r + 1)) r (fun _ => T),
      ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_self r))]
  · rw [Finset.sum_eq_single r]
    · simp only [ite_true]
    · intro s _ hs; simp only [hs, ite_false, superOpHSNorm_zero_eq, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) h

lemma quasilocalNorm_zero_le (p : ℝ) (y : Site d) :
    quasilocalNorm p y (0 : SuperOp d q Λ) ≤ 0 := by
  have h := quasilocalNorm_le_of_supported (r := 0) p (y := y)
    (superOpSupportedIn_zero_t72 (q := q) (Λ := Λ) (Finset.filter_subset _ _))
  rwa [superOpHSNorm_zero_eq, mul_zero] at h

lemma quasilocalNorm_sum_le_of_mem {ι : Type*} (p : ℝ) {y : Site d} (hy : y ∈ Λ)
    (s : Finset ι) (T : ι → SuperOp d q Λ) :
    quasilocalNorm p y (∑ i ∈ s, T i) ≤ ∑ i ∈ s, quasilocalNorm p y (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using quasilocalNorm_zero_le p y
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (quasilocalNorm_add_le_of_mem p hy _ _).trans (add_le_add le_rfl ih)

/-- A bound for ball-supported superoperators gives a bound between quasi-local norms. -/
lemma quasilocalNorm_map_le {p p' : ℝ} {y : Site d} (hy : y ∈ Λ)
    (F : SuperOp d q Λ → SuperOp d q Λ)
    (hsum : ∀ (s : Finset ℕ) (A : ℕ → SuperOp d q Λ), F (∑ r ∈ s, A r) = ∑ r ∈ s, F (A r))
    {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ (r : ℕ) (Φ : SuperOp d q Λ),
      SuperOpSupportedIn (ball Λ y r) (Finset.filter_subset _ _) Φ →
        quasilocalNorm p y (F Φ) ≤ C * ((1 + (r : ℝ)) ^ p' * superOpHSNorm Φ))
    (T : SuperOp d q Λ) :
    quasilocalNorm p y (F T) ≤ C * quasilocalNorm p' y T := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hC1 : 0 < C + 1 := by linarith
  obtain ⟨R, A, hA, hT⟩ := exists_padded_decomp p' hy T (div_pos hε hC1)
  obtain ⟨h1, h2⟩ := hT R le_rfl
  calc quasilocalNorm p y (F T)
      = quasilocalNorm p y (∑ r ∈ Finset.range (R + 1), F (A r)) := by
        rw [← hsum, ← h1]
    _ ≤ ∑ r ∈ Finset.range (R + 1), quasilocalNorm p y (F (A r)) :=
        quasilocalNorm_sum_le_of_mem p hy _ _
    _ ≤ ∑ r ∈ Finset.range (R + 1), C * ((1 + (r : ℝ)) ^ p' * superOpHSNorm (A r)) :=
        Finset.sum_le_sum fun r _ => hF r (A r) (hA r)
    _ = C * ∑ r ∈ Finset.range (R + 1), (1 + (r : ℝ)) ^ p' * superOpHSNorm (A r) := by
        rw [Finset.mul_sum]
    _ ≤ C * (quasilocalNorm p' y T + ε / (C + 1)) := mul_le_mul_of_nonneg_left h2 hC
    _ = C * quasilocalNorm p' y T + ε * (C / (C + 1)) := by ring
    _ ≤ C * quasilocalNorm p' y T + ε := by
        have h3 : C / (C + 1) ≤ 1 := (div_le_one hC1).mpr (by linarith)
        have h4 : ε * (C / (C + 1)) ≤ ε * 1 := mul_le_mul_of_nonneg_left h3 hε.le
        linarith

/-! ### Lattice geometry -/

lemma dist_symm (x y : Site d) : l1Dist x y = l1Dist y x :=
  (proof_core_lattice_and_coloring.1 d x y y).2.1

lemma dist_tri (x y z : Site d) : l1Dist x z ≤ l1Dist x y + l1Dist y z :=
  (proof_core_lattice_and_coloring.1 d x y z).2.2.1

lemma dist_le_diam {Z : Finset (Site d)} {x z : Site d} (hx : x ∈ Z) (hz : z ∈ Z) :
    l1Dist x z ≤ diam Z :=
  Finset.le_sup (f := fun p : Site d × Site d => l1Dist p.1 p.2)
    (Finset.mem_product.mpr ⟨hx, hz⟩ : (x, z) ∈ Z ×ˢ Z)

lemma card_ball_le_pow (Λ : Finset (Site d)) (x : Site d) (r : ℕ) :
    ((ball Λ x r).card : ℝ) ≤ (2 * (r : ℝ) + 1) ^ d := by
  exact_mod_cast proof_core_lattice_and_coloring.2.2.1 d Λ x r

/-! ### Commutators of superoperators -/

/-- The commutator of two superoperators. -/
def superComm (A B : SuperOp d q Λ) : SuperOp d q Λ := A.comp B - B.comp A

lemma superComm_norm_le (A B : SuperOp d q Λ) :
    superOpHSNorm (superComm A B) ≤ 2 * superOpHSNorm A * superOpHSNorm B := by
  have h1 := superOpHSNorm_comp_le A B
  have h2 := superOpHSNorm_comp_le B A
  have h3 := superOpHSNorm_sub_le (A.comp B) (B.comp A)
  unfold superComm
  linarith

lemma superComm_zero_left (B : SuperOp d q Λ) : superComm 0 B = 0 := by
  simp [superComm]

lemma superComm_zero_right (A : SuperOp d q Λ) : superComm A 0 = 0 := by
  simp [superComm]

lemma superComm_swap (A B : SuperOp d q Λ) : superComm A B = -superComm B A := by
  simp [superComm]

lemma superComm_neg_right (A B : SuperOp d q Λ) : superComm A (-B) = -superComm A B := by
  refine LinearMap.ext fun Y => ?_
  simp only [superComm, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, map_neg]
  abel

lemma superComm_smul_right (c : ℂ) (A B : SuperOp d q Λ) :
    superComm A (c • B) = c • superComm A B := by
  refine LinearMap.ext fun Y => ?_
  simp only [superComm, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
    smul_sub]

lemma superComm_sum_left {ι : Type*} (s : Finset ι) (A : ι → SuperOp d q Λ)
    (B : SuperOp d q Λ) : superComm (∑ i ∈ s, A i) B = ∑ i ∈ s, superComm (A i) B := by
  refine LinearMap.ext fun Y => ?_
  simp only [superComm, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
    Finset.sum_sub_distrib]

lemma superComm_sum_right {ι : Type*} (s : Finset ι) (A : SuperOp d q Λ)
    (B : ι → SuperOp d q Λ) : superComm A (∑ i ∈ s, B i) = ∑ i ∈ s, superComm A (B i) := by
  refine LinearMap.ext fun Y => ?_
  simp only [superComm, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
    Finset.sum_sub_distrib]

lemma superComm_sub_left (A A' B : SuperOp d q Λ) :
    superComm (A - A') B = superComm A B - superComm A' B := by
  refine LinearMap.ext fun Y => ?_
  simp only [superComm, LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
  abel

lemma superComm_eq_zero_of_disjoint {S S' : Finset (Site d)} (hS : S ⊆ Λ) (hS' : S' ⊆ Λ)
    (hdisj : Disjoint S S') {A B : SuperOp d q Λ} (hA : SuperOpSupportedIn S hS A)
    (hB : SuperOpSupportedIn S' hS' B) : superComm A B = 0 := by
  rw [superComm, superOp_comm_of_disjoint hS hS' hdisj hA hB, sub_self]

lemma superComm_supported {S : Finset (Site d)} (hS : S ⊆ Λ) {A B : SuperOp d q Λ}
    (hA : SuperOpSupportedIn S hS A) (hB : SuperOpSupportedIn S hS B) :
    SuperOpSupportedIn S hS (superComm A B) :=
  superOpSupportedIn_sub_t72 _ (superOpSupportedIn_comp hA hB) (superOpSupportedIn_comp hB hA)

/-! ### The terms of the generator -/

/-- The commutator with one term of the interaction, zero if `Z` is not a part of `Λ`. -/
noncomputable def hamTerm {r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J) (Λ Z : Finset (Site d)) :
    SuperOp d q Λ :=
  if h : Z ⊆ Λ then commOp (embedOp h (I.term Z)) else 0

lemma commOp_sum_eq {ι : Type*} {n : Type*} [Fintype n] [DecidableEq n] (s : Finset ι)
    (W : ι → Matrix n n ℂ) : commOp (∑ i ∈ s, W i) = ∑ i ∈ s, commOp (W i) := by
  refine LinearMap.ext fun Y => ?_
  simp only [commOp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, Finset.sum_mul,
    Finset.mul_sum, Finset.sum_sub_distrib]

lemma commOp_zero_eq {n : Type*} [Fintype n] [DecidableEq n] :
    commOp (0 : Matrix n n ℂ) = 0 := by
  refine LinearMap.ext fun Y => ?_
  simp [commOp]

lemma commOp_inducedHam {r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J) (Λ : Finset (Site d)) :
    commOp (inducedHam I Λ) = ∑ Z ∈ Λ.powerset, hamTerm I Λ Z := by
  unfold inducedHam
  rw [commOp_sum_eq, ← Finset.sum_attach Λ.powerset (hamTerm I Λ)]
  refine Finset.sum_congr rfl fun Z _ => ?_
  simp only [hamTerm, Finset.mem_powerset.mp Z.2, dite_true]

lemma hamTerm_eq_zero {r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J) (Λ : Finset (Site d))
    {Z : Finset (Site d)} (hZ : I.term Z = 0) : hamTerm I Λ Z = 0 := by
  unfold hamTerm
  split_ifs with h
  · rw [hZ, embedOp_zero, commOp_zero_eq]
  · rfl

lemma hamTerm_norm_le {r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J) (Λ Z : Finset (Site d)) :
    superOpHSNorm (hamTerm I Λ Z) ≤ 2 * opNorm (I.term Z) := by
  have hnn : 0 ≤ opNorm (I.term Z) := opNorm_nonneg _
  unfold hamTerm
  split_ifs with h
  · refine superOpHSNorm_le_of_bound _ (by linarith) fun Y => ?_
    change hsNorm (embedOp h (I.term Z) * Y - Y * embedOp h (I.term Z)) ≤ _
    have h1 := hsNorm_sub_le (embedOp h (I.term Z) * Y) (Y * embedOp h (I.term Z))
    have h2 := hsNorm_mul_left_le (embedOp h (I.term Z)) Y
    have h3 := hsNorm_mul_right_le Y (embedOp h (I.term Z))
    have h4 := mul_le_mul_of_nonneg_right (opNorm_embedOp_le h (I.term Z)) (hsNorm_nonneg_mat Y)
    linarith
  · rw [superOpHSNorm_zero_eq]; linarith

lemma hamTerm_supported {r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J) {Z : Finset (Site d)}
    (hZ : Z ⊆ Λ) : SuperOpSupportedIn Z hZ (hamTerm I Λ Z) := by
  have h1 := superOpSupportedIn_lrMul hZ (I.term Z) (1 : Op d q Z)
  have h2 := superOpSupportedIn_lrMul hZ (1 : Op d q Z) (I.term Z)
  convert superOpSupportedIn_sub_t72 hZ h1 h2 using 1
  refine LinearMap.ext fun Y => ?_
  simp only [hamTerm, hZ, dite_true, commOp, LinearMap.sub_apply, LinearMap.coe_mk,
    AddHom.coe_mk, embedOp_one, Matrix.mul_one, Matrix.one_mul]

/-- Only the terms that meet `S` contribute to a commutator with an `S`-supported map. -/
lemma superComm_generator_eq {r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J) {S : Finset (Site d)}
    (hS : S ⊆ Λ) {Φ : SuperOp d q Λ} (hΦ : SuperOpSupportedIn S hS Φ) :
    superComm (commOp (inducedHam I Λ)) Φ =
      ∑ Z ∈ Λ.powerset.filter (fun Z => ¬ Disjoint Z S), superComm (hamTerm I Λ Z) Φ := by
  rw [commOp_inducedHam, superComm_sum_left, Finset.sum_filter]
  refine Finset.sum_congr rfl fun Z hZ => ?_
  by_cases h : Disjoint Z S
  · rw [ite_eq_right (not_not.mpr h)]
    exact superComm_eq_zero_of_disjoint (Finset.mem_powerset.mp hZ) hS h
      (hamTerm_supported I (Finset.mem_powerset.mp hZ)) hΦ
  · rw [ite_eq_left h]

/-- The total strength of the terms that meet `S`. -/
lemma sum_strength_le {r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J) (Λ S : Finset (Site d)) :
    ∑ Z ∈ Λ.powerset.filter (fun Z => ¬ Disjoint Z S), opNorm (I.term Z) ≤ S.card * J := by
  calc ∑ Z ∈ Λ.powerset.filter (fun Z => ¬ Disjoint Z S), opNorm (I.term Z)
      ≤ ∑ Z ∈ Λ.powerset, ∑ x ∈ S, (if x ∈ Z then opNorm (I.term Z) else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun Z _ => ?_
        have hnn : ∀ x ∈ S, 0 ≤ (if x ∈ Z then opNorm (I.term Z) else 0) := fun x _ => by
          split_ifs
          · exact opNorm_nonneg _
          · exact le_rfl
        by_cases h : Disjoint Z S
        · rw [ite_eq_right (not_not.mpr h)]; exact Finset.sum_nonneg hnn
        · rw [ite_eq_left h]
          obtain ⟨x, hxZ, hxS⟩ := Finset.not_disjoint_iff.mp h
          refine le_trans (le_of_eq ?_) (Finset.single_le_sum hnn hxS)
          rw [ite_eq_left hxZ]
    _ = ∑ x ∈ S, ∑ Z ∈ Λ.powerset.filter (fun Z => x ∈ Z), opNorm (I.term Z) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => (Finset.sum_filter _ _).symm
    _ ≤ ∑ _x ∈ S, J := Finset.sum_le_sum fun x _ => I.strength_bound Λ x
    _ = S.card * J := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The commutator of `ad_D` with a superoperator supported in a ball. -/
lemma superComm_generator_ball {r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J) {y : Site d} {r : ℕ}
    {Φ : SuperOp d q Λ}
    (hΦ : SuperOpSupportedIn (ball Λ y r) (Finset.filter_subset _ _) Φ) :
    SuperOpSupportedIn (ball Λ y (r + r₀)) (Finset.filter_subset _ _)
        (superComm (commOp (inducedHam I Λ)) Φ) ∧
      superOpHSNorm (superComm (commOp (inducedHam I Λ)) Φ) ≤
        4 * J * (2 * (r : ℝ) + 1) ^ d * superOpHSNorm Φ := by
  have hB : ball Λ y r ⊆ Λ := Finset.filter_subset _ _
  have hB' : ball Λ y (r + r₀) ⊆ Λ := Finset.filter_subset _ _
  have hΦ' : SuperOpSupportedIn (ball Λ y (r + r₀)) hB' Φ :=
    superOpSupportedIn_mono hB hB' (fun x hx => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans (Nat.le_add_right _ _)⟩) hΦ
  rw [superComm_generator_eq I hB hΦ]
  constructor
  · refine superOpSupportedIn_sum _ _ fun Z hZ => ?_
    obtain ⟨hZΛ, hmeet⟩ := Finset.mem_filter.mp hZ
    by_cases hdiam : r₀ < diam Z
    · rw [hamTerm_eq_zero I Λ (I.term_range Z hdiam), superComm_zero_left]
      exact superOpSupportedIn_zero_t72 _
    · obtain ⟨x, hxZ, hxB⟩ := Finset.not_disjoint_iff.mp hmeet
      have hsub : Z ⊆ ball Λ y (r + r₀) := fun z hz => by
        have h1 := dist_tri y x z
        have h2 := dist_le_diam hxZ hz
        have h3 := (Finset.mem_filter.mp hxB).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp hZΛ hz, by omega⟩
      exact superComm_supported hB' (superOpSupportedIn_mono (Finset.mem_powerset.mp hZΛ) hB' hsub
        (hamTerm_supported I (Finset.mem_powerset.mp hZΛ))) hΦ'
  · have hN := superOpHSNorm_nonneg Φ
    calc superOpHSNorm (∑ Z ∈ Λ.powerset.filter (fun Z => ¬ Disjoint Z (ball Λ y r)),
          superComm (hamTerm I Λ Z) Φ)
        ≤ ∑ Z ∈ Λ.powerset.filter (fun Z => ¬ Disjoint Z (ball Λ y r)),
            superOpHSNorm (superComm (hamTerm I Λ Z) Φ) := superOpHSNorm_sum_le _ _
      _ ≤ ∑ Z ∈ Λ.powerset.filter (fun Z => ¬ Disjoint Z (ball Λ y r)),
            opNorm (I.term Z) * (4 * superOpHSNorm Φ) := by
          refine Finset.sum_le_sum fun Z _ => ?_
          have h1 := superComm_norm_le (hamTerm I Λ Z) Φ
          have h2 := mul_le_mul_of_nonneg_right (hamTerm_norm_le I Λ Z) hN
          linarith
      _ = (∑ Z ∈ Λ.powerset.filter (fun Z => ¬ Disjoint Z (ball Λ y r)), opNorm (I.term Z)) *
            (4 * superOpHSNorm Φ) := by rw [Finset.sum_mul]
      _ ≤ ((2 * (r : ℝ) + 1) ^ d * J) * (4 * superOpHSNorm Φ) :=
          mul_le_mul_of_nonneg_right ((sum_strength_le I Λ _).trans
            (mul_le_mul_of_nonneg_right (card_ball_le_pow Λ y r) I.hJ)) (by positivity)
      _ = _ := by ring

/-! ### Reduction to one-site commutators -/

/-- The one-site commutator seminorm, zero outside `Λ`. -/
noncomputable def siteC (T : SuperOp d q Λ) (x : Site d) : ℝ :=
  if h : x ∈ Λ then siteCommSeminorm h T else 0

lemma siteC_nonneg (T : SuperOp d q Λ) (x : Site d) : 0 ≤ siteC T x := by
  unfold siteC
  split_ifs with h
  · exact siteCommSeminorm_nonneg h T
  · exact le_rfl

lemma siteC_le_of_forall {T : SuperOp d q Λ} {x : Site d} (hx : x ∈ Λ) {B : ℝ}
    (hB : ∀ u v : Fin (4 ^ q), superOpHSNorm (superComm T (lrPauli hx u v)) ≤ B) :
    siteC T x ≤ B := by
  simp only [siteC, hx, dite_true]
  unfold siteCommSeminorm
  have h4 : (0 : ℝ) < ((4 : ℝ) ^ q) ^ 2 := by positivity
  rw [inv_mul_le_iff₀ h4]
  refine (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hB u v).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- Approximation by a superoperator supported in `S`. -/
lemma exists_supported_approx {S : Finset (Site d)} (hS : S ⊆ Λ) (T : SuperOp d q Λ) :
    ∃ Ψ : SuperOp d q Λ, SuperOpSupportedIn S hS Ψ ∧
      superOpHSNorm (T - Ψ) ≤ ∑ z ∈ Λ \ S, siteC T z := by
  obtain ⟨Ψ, h1, h2⟩ := exists_superOp_supportedIn_with_seminorm_bound hS T
  refine ⟨Ψ, h1, h2.trans (le_of_eq ?_)⟩
  rw [← Finset.sum_attach (Λ \ S) (siteC T)]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [siteC, (Finset.mem_sdiff.mp z.2).1, dite_true]

/-- The commutator with a `Z`-supported map only needs the one-site commutators in `Z`. -/
lemma superComm_supported_le {Z : Finset (Site d)} (hZ : Z ⊆ Λ) (T : SuperOp d q Λ)
    {K : SuperOp d q Λ} (hK : SuperOpSupportedIn Z hZ K) :
    superOpHSNorm (superComm T K) ≤ 2 * superOpHSNorm K * ∑ x ∈ Z, siteC T x := by
  obtain ⟨Ψ, h1, h2⟩ := exists_supported_approx (Finset.sdiff_subset : Λ \ Z ⊆ Λ) T
  rw [Finset.sdiff_sdiff_eq_self hZ] at h2
  have h3 : superComm T K = superComm (T - Ψ) K := by
    rw [superComm_sub_left, superComm_eq_zero_of_disjoint Finset.sdiff_subset hZ
      Finset.sdiff_disjoint h1 hK, sub_zero]
  rw [h3]
  have h4 := superComm_norm_le (T - Ψ) K
  have h5 := mul_le_mul_of_nonneg_left h2 (superOpHSNorm_nonneg K)
  linarith

/-- The commutator of `T` with the commutator of a one-site unitary and `ad_D`. -/
lemma superComm_site_generator_le {r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J) {z : Site d}
    (hz : z ∈ Λ) (u v : Fin (4 ^ q)) (T : SuperOp d q Λ) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ Z ⊆ Λ, z ∈ Z → diam Z ≤ r₀ → ∑ x ∈ Z, siteC T x ≤ L) :
    superOpHSNorm (superComm T (superComm (lrPauli hz u v) (commOp (inducedHam I Λ)))) ≤
      8 * J * L := by
  have hz' : ({z} : Finset (Site d)) ⊆ Λ := Finset.singleton_subset_iff.mpr hz
  have hP := lrPauli_supportedIn_singleton hz u v
  have hP1 : superOpHSNorm (lrPauli hz u v) ≤ 1 :=
    superOpHSNorm_isDoubledUnitary_le (lrPauli_isDoubledUnitary hz u v)
  have hsum : ∀ Z ∈ Λ.powerset.filter (fun Z => ¬ Disjoint Z {z}),
      superOpHSNorm (superComm T (superComm (hamTerm I Λ Z) (lrPauli hz u v))) ≤
        opNorm (I.term Z) * (8 * L) := by
    intro Z hZ
    obtain ⟨hZΛ, hmeet⟩ := Finset.mem_filter.mp hZ
    have hZΛ' := Finset.mem_powerset.mp hZΛ
    have hzZ : z ∈ Z := by
      by_contra h; exact hmeet (Finset.disjoint_singleton_right.mpr h)
    by_cases hdiam : r₀ < diam Z
    · rw [I.term_range Z hdiam, hamTerm_eq_zero I Λ (I.term_range Z hdiam), superComm_zero_left,
        superComm_zero_right, superOpHSNorm_zero_eq]
      simp [opNorm]
    · have hP' : SuperOpSupportedIn Z hZΛ' (lrPauli hz u v) :=
        superOpSupportedIn_mono hz' hZΛ' (Finset.singleton_subset_iff.mpr hzZ) hP
      have h1 := superComm_supported_le hZΛ' T
        (superComm_supported hZΛ' (hamTerm_supported I hZΛ') hP')
      have h2 : superOpHSNorm (superComm (hamTerm I Λ Z) (lrPauli hz u v)) ≤
          4 * opNorm (I.term Z) := by
        have h3 := superComm_norm_le (hamTerm I Λ Z) (lrPauli hz u v)
        have h4 := hamTerm_norm_le I Λ Z
        have h5 := mul_le_mul_of_nonneg_left hP1
          (by linarith [superOpHSNorm_nonneg (hamTerm I Λ Z)] :
            0 ≤ 2 * superOpHSNorm (hamTerm I Λ Z))
        linarith
      have hS0 : 0 ≤ ∑ x ∈ Z, siteC T x := Finset.sum_nonneg fun x _ => siteC_nonneg T x
      calc _ ≤ 2 * superOpHSNorm (superComm (hamTerm I Λ Z) (lrPauli hz u v)) *
            ∑ x ∈ Z, siteC T x := h1
        _ ≤ 2 * (4 * opNorm (I.term Z)) * ∑ x ∈ Z, siteC T x :=
            mul_le_mul_of_nonneg_right (by linarith) hS0
        _ ≤ 2 * (4 * opNorm (I.term Z)) * L :=
            mul_le_mul_of_nonneg_left (hL Z hZΛ' hzZ (not_lt.mp hdiam))
              (by linarith [opNorm_nonneg (I.term Z)])
        _ = _ := by ring
  have hrew : superComm T (superComm (lrPauli hz u v) (commOp (inducedHam I Λ))) =
      -∑ Z ∈ Λ.powerset.filter (fun Z => ¬ Disjoint Z {z}),
        superComm T (superComm (hamTerm I Λ Z) (lrPauli hz u v)) := by
    rw [← superComm_sum_right, ← superComm_generator_eq I hz' hP,
      superComm_swap (lrPauli hz u v), superComm_neg_right]
  rw [hrew, superOpHSNorm_neg]
  calc _ ≤ ∑ Z ∈ Λ.powerset.filter (fun Z => ¬ Disjoint Z {z}),
        superOpHSNorm (superComm T (superComm (hamTerm I Λ Z) (lrPauli hz u v))) :=
        superOpHSNorm_sum_le _ _
    _ ≤ ∑ Z ∈ Λ.powerset.filter (fun Z => ¬ Disjoint Z {z}), opNorm (I.term Z) * (8 * L) :=
        Finset.sum_le_sum hsum
    _ = (∑ Z ∈ Λ.powerset.filter (fun Z => ¬ Disjoint Z {z}), opNorm (I.term Z)) * (8 * L) := by
        rw [Finset.sum_mul]
    _ ≤ (({z} : Finset (Site d)).card * J) * (8 * L) :=
        mul_le_mul_of_nonneg_right (sum_strength_le I Λ {z}) (by linarith)
    _ = 8 * J * L := by rw [Finset.card_singleton]; push_cast; ring

end QuasiLocal

end QuantumThermalization
