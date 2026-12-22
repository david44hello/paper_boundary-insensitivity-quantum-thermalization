-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Core.PairFilters
import QuantumThermalization.Proofs.SpinAlgebraProps
import QuantumThermalization.Proofs.SuperOpNorms
import QuantumThermalization.Proofs.SuperTwirl
import QuantumThermalization.Proofs.Theorem72

/-! # The quasi-local norm is a seminorm that is continuous on weighted commutators -/

public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

variable {d q : ℕ} {Λ : Finset (Site d)}

/-! ### Sums of ball decompositions -/

/-- Filling a finite sequence with zeros does not change its sum. -/
private lemma sum_range_fill_zero {M : Type*} [AddCommMonoid M] {R N : ℕ} (hRN : R ≤ N)
    (a : ℕ → M) :
    ∑ r ∈ Finset.range (N + 1), (if r ≤ R then a r else 0) = ∑ r ∈ Finset.range (R + 1), a r := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext r
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

private lemma superOpHSNorm_zero_nf : superOpHSNorm (0 : SuperOp d q Λ) = 0 :=
  le_antisymm (superOpHSNorm_le_of_bound 0 le_rfl fun _ => by simp [hsNorm_zero])
    (superOpHSNorm_nonneg 0)

/-- The weighted norm sum of a sequence filled with zeros. -/
private lemma weighted_sum_fill_zero (p : ℝ) {R N : ℕ} (hRN : R ≤ N) (Tr : ℕ → SuperOp d q Λ) :
    ∑ r ∈ Finset.range (N + 1),
        (1 + (r : ℝ)) ^ p * superOpHSNorm (if r ≤ R then Tr r else 0) =
      ∑ r ∈ Finset.range (R + 1), (1 + (r : ℝ)) ^ p * superOpHSNorm (Tr r) := by
  rw [← sum_range_fill_zero hRN]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  · rfl
  · rw [superOpHSNorm_zero_nf, mul_zero]

theorem quasilocalNorm_add_le (p : ℝ) {y : Site d} (hy : y ∈ Λ) (T T' : SuperOp d q Λ) :
    quasilocalNorm p y (T + T') ≤ quasilocalNorm p y T + quasilocalNorm p y T' := by
  have key : ∀ (R : ℕ) (Tr : ℕ → SuperOp d q Λ),
      (∀ r ≤ R, SuperOpSupportedIn (ball Λ y r) (Finset.filter_subset _ _) (Tr r)) →
      T = ∑ r ∈ Finset.range (R + 1), Tr r →
      ∀ (R' : ℕ) (Tr' : ℕ → SuperOp d q Λ),
      (∀ r ≤ R', SuperOpSupportedIn (ball Λ y r) (Finset.filter_subset _ _) (Tr' r)) →
      T' = ∑ r ∈ Finset.range (R' + 1), Tr' r →
      quasilocalNorm p y (T + T') ≤
        ∑ r ∈ Finset.range (R + 1), (1 + (r : ℝ)) ^ p * superOpHSNorm (Tr r) +
        ∑ r ∈ Finset.range (R' + 1), (1 + (r : ℝ)) ^ p * superOpHSNorm (Tr' r) := by
    intro R Tr hs hT R' Tr' hs' hT'
    have hR : R ≤ max R R' := le_max_left _ _
    have hR' : R' ≤ max R R' := le_max_right _ _
    refine (quasilocalNorm_le_of_decomp p y (T + T') (max R R')
      (fun r => (if r ≤ R then Tr r else 0) + (if r ≤ R' then Tr' r else 0)) ?_ ?_).trans ?_
    · intro r _
      refine superOpSupportedIn_add ?_ ?_
      · split_ifs with h
        · exact hs r h
        · exact superOpSupportedIn_zero_t72 _
      · split_ifs with h
        · exact hs' r h
        · exact superOpSupportedIn_zero_t72 _
    · rw [Finset.sum_add_distrib, sum_range_fill_zero hR, sum_range_fill_zero hR', ← hT, ← hT']
    · rw [← weighted_sum_fill_zero p hR, ← weighted_sum_fill_zero p hR', ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (superOpHSNorm_add_le _ _) (by positivity)
  have h1 : quasilocalNorm p y (T + T') - quasilocalNorm p y T ≤ quasilocalNorm p y T' := by
    refine le_csInf (quasilocalNorm_set_nonempty p hy T') ?_
    rintro _ ⟨R', Tr', hs', hT', rfl⟩
    have h2 : quasilocalNorm p y (T + T') -
        ∑ r ∈ Finset.range (R' + 1), (1 + (r : ℝ)) ^ p * superOpHSNorm (Tr' r) ≤
        quasilocalNorm p y T := by
      refine le_csInf (quasilocalNorm_set_nonempty p hy T) ?_
      rintro _ ⟨R, Tr, hs, hT, rfl⟩
      linarith [key R Tr hs hT R' Tr' hs' hT']
    linarith
  linarith

theorem superOpHSNorm_le_quasilocalNorm {p : ℝ} (hp : 0 ≤ p) {y : Site d} (hy : y ∈ Λ)
    (T : SuperOp d q Λ) : superOpHSNorm T ≤ quasilocalNorm p y T := by
  refine le_csInf (quasilocalNorm_set_nonempty p hy T) ?_
  rintro _ ⟨R, Tr, _, hT, rfl⟩
  rw [hT]
  refine (superOpHSNorm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  have h1 : (1 : ℝ) ≤ (1 + (r : ℝ)) ^ p :=
    Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) r]) hp
  nlinarith [superOpHSNorm_nonneg (Tr r)]

/-- The quasi-local norm is at most a constant times the plain norm. -/
private lemma quasilocalNorm_le_diam_mul (p : ℝ) {y : Site d} (hy : y ∈ Λ) (T : SuperOp d q Λ) :
    quasilocalNorm p y T ≤ (1 + (diam Λ : ℝ)) ^ p * superOpHSNorm T := by
  refine (quasilocalNorm_le_of_decomp p y T (diam Λ) (fun r => if r = diam Λ then T else 0)
    ?_ ?_).trans (le_of_eq ?_)
  · intro r _
    split_ifs with h
    · subst h
      exact superOpSupportedIn_mono (Finset.Subset.refl Λ) (Finset.filter_subset _ _)
        (by change Λ ⊆ ball Λ y (diam Λ); rw [ball_eq_univ_of_diam_le hy le_rfl])
        (superOpSupportedIn_univ Λ T)
    · exact superOpSupportedIn_zero_t72 _
  · rw [Finset.sum_ite_eq' (Finset.range (diam Λ + 1)) (diam Λ) (fun _ => T),
      ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_self _))]
  · rw [Finset.sum_eq_single (diam Λ)]
    · rw [ite_eq_left rfl]
    · intro r _ hr
      rw [ite_eq_right hr, superOpHSNorm_zero_nf, mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

/-! ### Weighted commutators -/

theorem weightedCommOp_add_arg (σ A B : Op d q Λ) :
    weightedCommOp σ (A + B) = weightedCommOp σ A + weightedCommOp σ B := by
  refine LinearMap.ext fun Y => ?_
  simp only [weightedCommOp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
    Matrix.mul_add, Matrix.add_mul]
  abel

theorem weightedCommOp_smul_arg (σ : Op d q Λ) (c : ℂ) (A : Op d q Λ) :
    weightedCommOp σ (c • A) = c • weightedCommOp σ A := by
  refine LinearMap.ext fun Y => ?_
  simp only [weightedCommOp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
    Matrix.mul_smul, Matrix.smul_mul, smul_sub]

/-- The plain norm of a weighted commutator is bounded by the operator norm of its argument. -/
private lemma superOpHSNorm_weightedCommOp_le (σ A : Op d q Λ) :
    superOpHSNorm (weightedCommOp σ A) ≤
      2 * (opNorm (cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) σ) *
        opNorm (cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) σ)) * opNorm A := by
  set sPos := cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) σ
  set sNeg := cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) σ
  have h0 : ∀ B : Op d q Λ, 0 ≤ opNorm B := fun B => norm_nonneg B
  have hmul : ∀ B C : Op d q Λ, opNorm (B * C) ≤ opNorm B * opNorm C := fun B C => norm_mul_le B C
  have h3 : ∀ B C : Op d q Λ, opNorm (B * A * C) ≤ opNorm B * opNorm C * opNorm A := by
    intro B C
    calc opNorm (B * A * C) ≤ opNorm (B * A) * opNorm C := hmul _ _
      _ ≤ (opNorm B * opNorm A) * opNorm C := mul_le_mul_of_nonneg_right (hmul _ _) (h0 _)
      _ = opNorm B * opNorm C * opNorm A := by ring
  refine superOpHSNorm_le_of_bound _
    (mul_nonneg (mul_nonneg zero_le_two (mul_nonneg (h0 _) (h0 _))) (h0 _)) fun Y => ?_
  change hsNorm (sPos * A * sNeg * Y - Y * (sNeg * A * sPos)) ≤ _
  calc hsNorm (sPos * A * sNeg * Y - Y * (sNeg * A * sPos))
      ≤ hsNorm (sPos * A * sNeg * Y) + hsNorm (Y * (sNeg * A * sPos)) := hsNorm_sub_le _ _
    _ ≤ opNorm (sPos * A * sNeg) * hsNorm Y + opNorm (sNeg * A * sPos) * hsNorm Y :=
        add_le_add (hsNorm_mul_left_le _ _) (hsNorm_mul_right_le _ _)
    _ ≤ (opNorm sPos * opNorm sNeg * opNorm A) * hsNorm Y +
          (opNorm sNeg * opNorm sPos * opNorm A) * hsNorm Y :=
        add_le_add (mul_le_mul_of_nonneg_right (h3 _ _) (hsNorm_nonneg_mat Y))
          (mul_le_mul_of_nonneg_right (h3 _ _) (hsNorm_nonneg_mat Y))
    _ = 2 * (opNorm sPos * opNorm sNeg) * opNorm A * hsNorm Y := by ring

theorem continuous_quasilocalNorm_weightedCommOp (p : ℝ) {y : Site d} (hy : y ∈ Λ)
    (σ : Op d q Λ) : Continuous (fun A : Op d q Λ => quasilocalNorm p y (weightedCommOp σ A)) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ A, quasilocalNorm p y (weightedCommOp σ A) ≤ M * opNorm A := by
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧
      ∀ A : Op d q Λ, quasilocalNorm p y (weightedCommOp σ A) ≤ M * opNorm A := by
    refine ⟨(1 + (diam Λ : ℝ)) ^ p * (2 * (opNorm (cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) σ) *
        opNorm (cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) σ))),
      mul_nonneg (by positivity)
        (mul_nonneg zero_le_two (mul_nonneg (norm_nonneg _) (norm_nonneg _))), fun A => ?_⟩
    rw [mul_assoc]
    exact (quasilocalNorm_le_diam_mul p hy _).trans
      (mul_le_mul_of_nonneg_left (superOpHSNorm_weightedCommOp_le σ A) (by positivity))
  refine ⟨?_, M, hM0, hM⟩
  have hone : ∀ A B : Op d q Λ, quasilocalNorm p y (weightedCommOp σ A) ≤
      quasilocalNorm p y (weightedCommOp σ B) + M * ‖A - B‖ := by
    intro A B
    have h1 : weightedCommOp σ A = weightedCommOp σ B + weightedCommOp σ (A - B) := by
      rw [← weightedCommOp_add_arg, add_sub_cancel]
    rw [h1]
    exact (quasilocalNorm_add_le p hy _ _).trans (add_le_add le_rfl (hM (A - B)))
  refine (LipschitzWith.of_le_add_mul (Real.toNNReal M) fun A B => ?_).continuous
  rw [Real.coe_toNNReal M hM0, dist_eq_norm]
  exact hone A B

end QuantumThermalization
