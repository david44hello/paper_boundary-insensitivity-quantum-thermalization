-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Core.PairFilters
import QuantumThermalization.Proofs.EntropyPath.CopyFilters
import QuantumThermalization.Proofs.SpinAlgebraProps
import QuantumThermalization.Proofs.MatrixTraceProps
import QuantumThermalization.Proofs.SuperOpNorms
import QuantumThermalization.Proofs.PauliTwirl
import QuantumThermalization.Proofs.SuperTwirl
import QuantumThermalization.Proofs.ExteriorCut
import all QuantumThermalization.Proofs.Theorem72
import QuantumThermalization.Proofs.Theorem72Assembly
import QuantumThermalization.Proofs.Theorem72Sec6End

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp

/-!
# Quasi-local norms with a center outside the region

Adding the center `x` as an extra site changes neither the norm of a superoperator that ignores
this site nor its locality. This reduces estimates at any center to centers in the region.
-/

public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

variable {d q : ℕ} {B Λ : Finset (Site d)}

/-! ### The restriction of a superoperator to a smaller region -/

private lemma trace_mul_left_injective {n : Type*} [Fintype n] [DecidableEq n]
    {M N : Matrix n n ℂ} (h : ∀ A : Matrix n n ℂ, (A * M).trace = (A * N).trace) : M = N := by
  ext i j
  have h1 := h (Matrix.single j i 1)
  simpa [Matrix.trace_single_mul] using h1

private lemma partialTrace_embedOp_mul_mul (hB : B ⊆ Λ) (P Q : Op d q B) (M : Op d q Λ) :
    partialTrace (X := B) (embedOp hB P * M * embedOp hB Q) =
      P * partialTrace (X := B) M * Q := by
  refine trace_mul_left_injective fun A => ?_
  rw [trace_mul_partialTrace hB]
  calc (embedOp hB A * (embedOp hB P * M * embedOp hB Q)).trace
      = (embedOp hB (Q * A * P) * M).trace := by
        rw [embedOp_mul, embedOp_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
    _ = (Q * A * P * partialTrace (X := B) M).trace := (trace_mul_partialTrace hB _ M).symm
    _ = (A * (P * partialTrace (X := B) M * Q)).trace := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]

private lemma restrictSuperOp_apply (hB : B ⊆ Λ) (Φ : SuperOp d q Λ) (A : Op d q B) :
    restrictSuperOp hB Φ A =
      ((2 : ℂ) ^ (q * (Λ \ B).card))⁻¹ • partialTrace (X := B) (Φ (embedOp hB A)) := rfl

private lemma restrict_partialTrace_embedOp (hB : B ⊆ Λ) (A : Op d q B) :
    ((2 : ℂ) ^ (q * (Λ \ B).card))⁻¹ • partialTrace (X := B) (embedOp hB A) = A := by
  rw [partialTrace_embedOp_t72 hB A, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

private lemma restrictSuperOp_sum (hB : B ⊆ Λ) {ι : Type*} (s : Finset ι)
    (T : ι → SuperOp d q Λ) :
    restrictSuperOp hB (∑ i ∈ s, T i) = ∑ i ∈ s, restrictSuperOp hB (T i) := by
  let L : SuperOp d q Λ →+ SuperOp d q B :=
    { toFun := restrictSuperOp hB
      map_zero' := by
        ext1 A
        rw [restrictSuperOp_apply]
        ext i j; simp [partialTrace]
      map_add' := fun S T => by
        ext1 A
        rw [LinearMap.add_apply]
        simp only [restrictSuperOp_apply, LinearMap.add_apply, partialTrace_add, smul_add] }
  exact map_sum L T s

private lemma liftSuperOpT72_sum (hB : B ⊆ Λ) {ι : Type*} (s : Finset ι)
    (T : ι → SuperOp d q B) :
    liftSuperOpT72 hB (∑ i ∈ s, T i) = ∑ i ∈ s, liftSuperOpT72 hB (T i) := by
  let L : SuperOp d q B →+ SuperOp d q Λ :=
    { toFun := liftSuperOpT72 hB
      map_zero' := by ext M i j; simp [liftSuperOpT72]
      map_add' := fun S T => by ext M i j; simp [liftSuperOpT72] }
  exact map_sum L T s

private lemma hsNorm_sq_eq_trace {n : Type*} [Fintype n] (Y : Matrix n n ℂ) :
    ((hsNorm Y ^ 2 : ℝ) : ℂ) = (Yᴴ * Y).trace := by
  have him : ((Yᴴ * Y).trace).im = 0 := by
    have hH : ((Yᴴ * Y)ᴴ).trace = (Yᴴ * Y).trace := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.trace_conjTranspose] at hH
    exact Complex.conj_eq_iff_im.mp hH
  rw [hsNorm_sq Y]
  exact Complex.ext rfl him.symm

private lemma hsNorm_embedOp_sq (hB : B ⊆ Λ) (A : Op d q B) :
    hsNorm (embedOp hB A) ^ 2 = (2 : ℝ) ^ (q * (Λ \ B).card) * hsNorm A ^ 2 := by
  have h : ((hsNorm (embedOp hB A) ^ 2 : ℝ) : ℂ) =
      (((2 : ℝ) ^ (q * (Λ \ B).card) * hsNorm A ^ 2 : ℝ) : ℂ) := by
    rw [hsNorm_sq_eq_trace, embedOp_conjTranspose, ← embedOp_mul, trace_embedOp_eq_mul_trace hB,
      Complex.ofReal_mul, hsNorm_sq_eq_trace]
  exact_mod_cast h

/-- Cauchy-Schwarz: `|Tr (X* Y)|² ≤ ‖X‖₂² ‖Y‖₂²`. -/
private lemma norm_trace_conjTranspose_mul_sq_le {n : Type*} [Fintype n] [DecidableEq n]
    (X Y : Matrix n n ℂ) : ‖(Xᴴ * Y).trace‖ ^ 2 ≤ hsNorm X ^ 2 * hsNorm Y ^ 2 := by
  have h1 : (Xᴴ * Y).trace = ∑ p : n × n, star (X p.2 p.1) * Y p.2 p.1 := by
    simp [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  have hsq : ∀ Z : Matrix n n ℂ, hsNorm Z ^ 2 = ∑ p : n × n, ‖Z p.2 p.1‖ ^ 2 := by
    intro Z
    have h : ((hsNorm Z ^ 2 : ℝ) : ℂ) = ((∑ p : n × n, ‖Z p.2 p.1‖ ^ 2 : ℝ) : ℂ) := by
      rw [hsNorm_sq_eq_trace]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    exact_mod_cast h
  rw [h1, hsq, hsq]
  calc ‖∑ p : n × n, star (X p.2 p.1) * Y p.2 p.1‖ ^ 2
      ≤ (∑ p : n × n, ‖X p.2 p.1‖ * ‖Y p.2 p.1‖) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) 2
        exact Finset.sum_le_sum fun p _ => by rw [norm_mul, norm_star]
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private lemma hsNorm_partialTrace_sq_le (hB : B ⊆ Λ) (M : Op d q Λ) :
    hsNorm (partialTrace (X := B) M) ^ 2 ≤ (2 : ℝ) ^ (q * (Λ \ B).card) * hsNorm M ^ 2 := by
  set T := partialTrace (X := B) M with hT
  have h1 : ((hsNorm T ^ 2 : ℝ) : ℂ) = ((embedOp hB T)ᴴ * M).trace := by
    rw [hsNorm_sq_eq_trace, embedOp_conjTranspose, ← trace_mul_partialTrace hB, ← hT]
  have h2 := norm_trace_conjTranspose_mul_sq_le (embedOp hB T) M
  rw [← h1, Complex.norm_real, Real.norm_eq_abs, sq_abs, hsNorm_embedOp_sq hB T] at h2
  set N : ℝ := (2 : ℝ) ^ (q * (Λ \ B).card)
  have hN : 0 < N := by positivity
  rcases (sq_nonneg (hsNorm T)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · refine le_of_mul_le_mul_right ?_ h0
    calc hsNorm T ^ 2 * hsNorm T ^ 2 = (hsNorm T ^ 2) ^ 2 := by ring
      _ ≤ N * hsNorm T ^ 2 * hsNorm M ^ 2 := h2
      _ = N * hsNorm M ^ 2 * hsNorm T ^ 2 := by ring

private lemma superOpHSNorm_restrictSuperOp_le (hB : B ⊆ Λ) (Φ : SuperOp d q Λ) :
    superOpHSNorm (restrictSuperOp hB Φ) ≤ superOpHSNorm Φ := by
  refine superOpHSNorm_le_of_bound _ (superOpHSNorm_nonneg Φ) fun A => ?_
  rw [restrictSuperOp_apply, hsNorm_smul]
  have h1 := hsNorm_partialTrace_sq_le hB (Φ (embedOp hB A))
  have h2 := hsNorm_apply_le Φ (embedOp hB A)
  have h3 := hsNorm_embedOp_sq hB A
  have hc : ‖((2 : ℂ) ^ (q * (Λ \ B).card))⁻¹‖ = ((2 : ℝ) ^ (q * (Λ \ B).card))⁻¹ := by
    rw [norm_inv, norm_pow, Complex.norm_ofNat]
  rw [hc]
  set N : ℝ := (2 : ℝ) ^ (q * (Λ \ B).card)
  have hN : 0 < N := by positivity
  refine le_of_sq_le_sq ?_ (mul_nonneg (superOpHSNorm_nonneg Φ) (hsNorm_nonneg_mat A))
  calc (N⁻¹ * hsNorm (partialTrace (X := B) (Φ (embedOp hB A)))) ^ 2
      = N⁻¹ ^ 2 * hsNorm (partialTrace (X := B) (Φ (embedOp hB A))) ^ 2 := by ring
    _ ≤ N⁻¹ ^ 2 * (N * hsNorm (Φ (embedOp hB A)) ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ N⁻¹ ^ 2 * (N * (superOpHSNorm Φ * hsNorm (embedOp hB A)) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hsNorm_nonneg_mat _) h2 2) hN.le) (by positivity)
    _ = (superOpHSNorm Φ * hsNorm A) ^ 2 := by
        rw [mul_pow, mul_pow, h3]; field_simp

private lemma restrictSuperOp_supportedIn (hB : B ⊆ Λ) {S S' : Finset (Site d)} (hS : S ⊆ B)
    (hS' : S' ⊆ Λ) (hSS' : ∀ z ∈ B, z ∈ S' → z ∈ S) {Φ : SuperOp d q Λ}
    (hΦ : SuperOpSupportedIn S' hS' Φ) : SuperOpSupportedIn S hS (restrictSuperOp hB Φ) := by
  obtain ⟨Ψ, hΨ, hle⟩ := exists_superOp_supportedIn_with_seminorm_bound hS (restrictSuperOp hB Φ)
  have hzero : ∀ z ∈ (B \ S).attach,
      siteCommSeminorm (Finset.mem_sdiff.mp z.2).1 (restrictSuperOp hB Φ) = 0 := by
    rintro ⟨z, hz⟩ _
    have hzB : z ∈ B := (Finset.mem_sdiff.mp hz).1
    have hzS' : z ∉ S' := fun h => (Finset.mem_sdiff.mp hz).2 (hSS' z hzB h)
    unfold siteCommSeminorm
    have h0 : ∀ u v : Fin (4 ^ q),
        superOpHSNorm ((restrictSuperOp hB Φ).comp (lrPauli hzB u v) -
          (lrPauli hzB u v).comp (restrictSuperOp hB Φ)) = 0 := by
      intro u v
      have hcomm := superOp_comm_of_disjoint hS' (Finset.singleton_subset_iff.mpr (hB hzB))
        (Finset.disjoint_singleton_right.mpr hzS') hΦ (lrPauli_supportedIn_singleton (hB hzB) u v)
      have hP : ∀ w : Fin (4 ^ q), onSitePauli (hB hzB) w = embedOp hB (onSitePauli hzB w) := by
        intro w
        rw [onSitePauli_eq_embedOp, onSitePauli_eq_embedOp, embedOp_trans]
      have heq : (restrictSuperOp hB Φ).comp (lrPauli hzB u v) =
          (lrPauli hzB u v).comp (restrictSuperOp hB Φ) := by
        ext1 A
        have hA := LinearMap.congr_fun hcomm (embedOp hB A)
        change Φ (onSitePauli (hB hzB) u * embedOp hB A * onSitePauli (hB hzB) v) =
          onSitePauli (hB hzB) u * Φ (embedOp hB A) * onSitePauli (hB hzB) v at hA
        rw [hP, hP, ← embedOp_mul, ← embedOp_mul] at hA
        change restrictSuperOp hB Φ (onSitePauli hzB u * A * onSitePauli hzB v) =
          onSitePauli hzB u * restrictSuperOp hB Φ A * onSitePauli hzB v
        rw [restrictSuperOp_apply, restrictSuperOp_apply, hA, partialTrace_embedOp_mul_mul,
          Matrix.mul_smul, Matrix.smul_mul]
      rw [heq, sub_self]
      exact le_antisymm (superOpHSNorm_le_of_bound 0 le_rfl fun Y => by simp [hsNorm_zero])
        (superOpHSNorm_nonneg 0)
    simp [h0]
  rw [Finset.sum_eq_zero hzero] at hle
  have hEq : restrictSuperOp hB Φ = Ψ := by
    rw [← sub_eq_zero]
    ext1 A
    have h1 := hsNorm_apply_le (restrictSuperOp hB Φ - Ψ) A
    have h2 : hsNorm ((restrictSuperOp hB Φ - Ψ) A) ≤ 0 :=
      h1.trans (mul_nonpos_of_nonpos_of_nonneg hle (hsNorm_nonneg_mat A))
    exact hsNorm_eq_zero_iff_mat.mp (le_antisymm h2 (hsNorm_nonneg_mat _))
  rw [hEq]; exact hΨ

/-! ### The norm with an added center -/

private lemma mem_ball_iff {x z : Site d} {r : ℕ} :
    z ∈ ball Λ x r ↔ z ∈ Λ ∧ l1Dist x z ≤ r := Finset.mem_filter

/-- Restricting to a smaller region does not increase the quasi-local norm, for any center of
the larger region. -/
private lemma quasilocalNorm_restrictSuperOp_le (hB : B ⊆ Λ) (p : ℝ) {x : Site d} (hx : x ∈ Λ)
    (T : SuperOp d q Λ) :
    quasilocalNorm p x (restrictSuperOp hB T) ≤ quasilocalNorm p x T := by
  apply le_csInf (quasilocalNorm_set_nonempty p hx T)
  rintro val ⟨R, Tr, hsupp, hsum, rfl⟩
  refine (quasilocalNorm_le_of_decomp p x (restrictSuperOp hB T) R
    (fun r => restrictSuperOp hB (Tr r))
    (fun r hr => restrictSuperOp_supportedIn hB _ _
      (fun z hz hz' => mem_ball_iff.mpr ⟨hz, (mem_ball_iff.mp hz').2⟩) (hsupp r hr))
    (by rw [hsum, restrictSuperOp_sum])).trans ?_
  exact Finset.sum_le_sum fun r _ =>
    mul_le_mul_of_nonneg_left (superOpHSNorm_restrictSuperOp_le hB _) (by positivity)

/-- Every superoperator has a finite ball decomposition, also for a center outside the region. -/
private lemma quasilocalNorm_set_nonempty_any (p : ℝ) (x : Site d) (T : SuperOp d q Λ) :
    ({ val : ℝ | ∃ (R : ℕ) (Tr : ℕ → SuperOp d q Λ),
      (∀ r ≤ R, SuperOpSupportedIn (ball Λ x r) (Finset.filter_subset _ _) (Tr r)) ∧
      T = ∑ r ∈ Finset.range (R + 1), Tr r ∧
      val = ∑ r ∈ Finset.range (R + 1), (1 + (r : ℝ)) ^ p * superOpHSNorm (Tr r) }).Nonempty := by
  let R := Λ.sup (l1Dist x)
  refine ⟨_, R, fun r => if r = R then T else 0, fun r _ => ?_, ?_, rfl⟩
  · dsimp only
    split_ifs with h
    · subst h
      exact superOpSupportedIn_mono (Finset.Subset.refl Λ) (Finset.filter_subset _ _)
        (fun z hz => mem_ball_iff.mpr ⟨hz, Finset.le_sup (f := l1Dist x) hz⟩)
        (superOpSupportedIn_univ Λ T)
    · exact superOpSupportedIn_zero_t72 _
  · simp

private lemma quasilocalNorm_liftSuperOp_le (hB : B ⊆ Λ) (p : ℝ) (x : Site d)
    (T : SuperOp d q B) :
    quasilocalNorm p x (liftSuperOpT72 hB T) ≤ quasilocalNorm p x T := by
  apply le_csInf (quasilocalNorm_set_nonempty_any p x T)
  rintro val ⟨R, Tr, hsupp, hsum, rfl⟩
  refine (quasilocalNorm_le_of_decomp p x (liftSuperOpT72 hB T) R
    (fun r => liftSuperOpT72 hB (Tr r)) (fun r hr => ?_)
    (by rw [hsum, liftSuperOpT72_sum])).trans ?_
  · exact superOpSupportedIn_mono ((Finset.filter_subset _ _).trans hB) (Finset.filter_subset _ _)
      (fun z hz => mem_ball_iff.mpr ⟨hB (mem_ball_iff.mp hz).1, (mem_ball_iff.mp hz).2⟩)
      (liftSuperOpT72_supportedIn (Finset.filter_subset _ _) hB (hsupp r hr))
  · exact Finset.sum_le_sum fun r _ =>
      mul_le_mul_of_nonneg_left (superOpHSNorm_liftSuperOpT72_le hB _) (by positivity)

/-- The left multiplication with an embedded matrix is not larger in the larger region. -/
lemma quasilocalNorm_leftMulOp_embedOp_le (hB : B ⊆ Λ) (p : ℝ) (x : Site d) (P : Op d q B) :
    quasilocalNorm p x (leftMulOp (embedOp hB P)) ≤ quasilocalNorm p x (leftMulOp P) := by
  have hres : restrictSuperOp hB (leftMulOp (embedOp hB P)) = leftMulOp P := by
    ext1 A
    rw [restrictSuperOp_apply]
    change _ • partialTrace (X := B) (embedOp hB P * embedOp hB A) = P * A
    rw [← embedOp_mul, restrict_partialTrace_embedOp]
  have h := liftSuperOp_restrictSuperOp_eq hB (superOpSupportedIn_leftMulOp hB P)
  rw [hres] at h
  rw [← h]
  exact quasilocalNorm_liftSuperOp_le hB p x _

/-- The weighted commutator of a region is not larger than the one of a larger region that
contains the center, for embedded matrices. -/
lemma quasilocalNorm_weightedCommOp_le_embedOp (hB : B ⊆ Λ) (p : ℝ) {x : Site d} (hx : x ∈ Λ)
    {D : Op d q B} (hD : D.IsHermitian) (f : Op d q B) :
    quasilocalNorm p x (weightedCommOp (gibbsState D) f) ≤
      quasilocalNorm p x (weightedCommOp (gibbsState (embedOp hB D)) (embedOp hB f)) := by
  have hne1 : Nonempty (Config d q Λ) := ⟨fun _ => ⟨0, by positivity⟩⟩
  have hne2 : Nonempty (Config d q B) := ⟨fun _ => ⟨0, by positivity⟩⟩
  have hres : restrictSuperOp hB
      (weightedCommOp (gibbsState (embedOp hB D)) (embedOp hB f)) =
        weightedCommOp (gibbsState D) f := by
    ext1 A
    rw [restrictSuperOp_apply, weightedCommOp_gibbsState (embedOp_isHermitian hB hD),
      weightedCommOp_gibbsState hD, alphaConj_embedOp, alphaConj_embedOp, ← embedOp_mul,
      ← embedOp_mul, partialTrace_sub, smul_sub, restrict_partialTrace_embedOp,
      restrict_partialTrace_embedOp]
  rw [← hres]
  exact quasilocalNorm_restrictSuperOp_le hB p hx _

end QuantumThermalization
