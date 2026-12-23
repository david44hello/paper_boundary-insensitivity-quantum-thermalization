-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Core.PairFilters
public import QuantumThermalization.Proofs.QuasiLocal.Evolution
import QuantumThermalization.Proofs.EntropyPath.NormFacts
import QuantumThermalization.Proofs.EntropyPath.CopyFilters
import QuantumThermalization.Proofs.SpinAlgebraProps
import QuantumThermalization.Proofs.SuperOpNorms
import QuantumThermalization.Proofs.PauliTwirl
import QuantumThermalization.Proofs.SuperTwirl
import QuantumThermalization.Core.LocalLogFilter
import QuantumThermalization.Proofs.ExteriorCut
import QuantumThermalization.Proofs.Theorem72

import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Calculus of the quasi-local norm

The quasi-local norm of an integral, of left multiplications and weighted commutators, and the
covariance of these maps under commutators with the Hamiltonian and under real-time evolution.
-/

public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder
open MeasureTheory

/-! ### A sublinear function of an integral -/

/-- A nonnegative sublinear function `N` on a finite-dimensional space satisfies
`N (∫ F) ≤ ∫ b` as soon as `N (F t) ≤ b t` almost everywhere (Hahn-Banach). -/
lemma sublinear_integral_le {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace α] {μ : Measure α} (N : E → ℝ)
    (h0 : ∀ x, 0 ≤ N x) (hsmul : ∀ c : ℝ, 0 < c → ∀ x, N (c • x) = c * N x)
    (hadd : ∀ x y, N (x + y) ≤ N x + N y) {F : α → E} (hF : Integrable F μ)
    {b : α → ℝ} (hb : Integrable b μ) (h : ∀ᵐ t ∂μ, N (F t) ≤ b t) :
    N (∫ t, F t ∂μ) ≤ ∫ t, b t ∂μ := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hN0 : N 0 = 0 := by
    have h2 := hsmul 2 two_pos 0
    rw [smul_zero] at h2; linarith
  by_cases hv0 : (∫ t, F t ∂μ) = 0
  · rw [hv0, hN0]
    exact integral_nonneg_of_ae (h.mono fun t ht => (h0 _).trans ht)
  set v := ∫ t, F t ∂μ with hv
  let f : E →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton v (N v) hv0
  obtain ⟨g, hg1, hg2⟩ := exists_extension_of_le_sublinear f N hsmul hadd (by
      rintro ⟨x, hx⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      have happ : f ⟨c • v, hx⟩ = c • N v :=
        LinearPMap.mkSpanSingleton'_apply v (N v) _ c hx
      rw [happ, smul_eq_mul]
      change c * N v ≤ N (c • v)
      rcases le_or_gt c 0 with hc | hc
      · exact (mul_nonpos_of_nonpos_of_nonneg hc (h0 v)).trans (h0 _)
      · rw [hsmul c hc])
  have hgv : g v = N v := by
    have h1 := hg1 ⟨v, Submodule.mem_span_singleton_self v⟩
    have h2 : f ⟨v, Submodule.mem_span_singleton_self v⟩ = N v :=
      LinearPMap.mkSpanSingleton_apply ℝ ℝ hv0 (N v)
    exact h1.trans h2
  let G : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap g
  have hGint : Integrable (fun t => G (F t)) μ := G.integrable_comp hF
  calc N v = G v := hgv.symm
    _ = ∫ t, G (F t) ∂μ := (G.integral_comp_comm hF).symm
    _ ≤ ∫ t, b t ∂μ := integral_mono_ae hGint hb (h.mono fun t ht => (hg2 (F t)).trans ht)

/-! ### Left multiplications -/

variable {d q : ℕ} {Λ : Finset (Site d)}

lemma leftMulOp_add_arg {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) :
    leftMulOp (A + B) = leftMulOp A + leftMulOp B := by
  ext1 Y; exact Matrix.add_mul A B Y

lemma leftMulOp_smul_arg {n : Type*} [Fintype n] [DecidableEq n] (c : ℂ) (A : Matrix n n ℂ) :
    leftMulOp (c • A) = c • leftMulOp A := by
  ext1 Y; exact Matrix.smul_mul c A Y

/-- The quasi-local norm is absolutely homogeneous. -/
lemma quasilocalNorm_smul (p : ℝ) {x : Site d} (hx : x ∈ Λ) (c : ℂ) (T : SuperOp d q Λ) :
    quasilocalNorm p x (c • T) = ‖c‖ * quasilocalNorm p x T := by
  refine le_antisymm (quasilocalNorm_smul_le p hx c T) ?_
  by_cases hc : c = 0
  · subst hc
    simpa using quasilocalNorm_nonneg p x ((0 : ℂ) • T)
  have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have h := quasilocalNorm_smul_le p hx c⁻¹ (c • T)
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul, norm_inv] at h
  calc ‖c‖ * quasilocalNorm p x T
      ≤ ‖c‖ * (‖c‖⁻¹ * quasilocalNorm p x (c • T)) := mul_le_mul_of_nonneg_left h hpos.le
    _ = quasilocalNorm p x (c • T) := by rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

lemma quasilocalNorm_neg (p : ℝ) {x : Site d} (hx : x ∈ Λ) (T : SuperOp d q Λ) :
    quasilocalNorm p x (-T) = quasilocalNorm p x T := by
  have h := quasilocalNorm_smul p hx (-1 : ℂ) T
  have hneg : (-1 : ℂ) • T = -T := by ext1 Y; simp
  rwa [hneg, norm_neg, norm_one, one_mul] at h

lemma quasilocalNorm_sub_le (p : ℝ) {x : Site d} (hx : x ∈ Λ) (T T' : SuperOp d q Λ) :
    quasilocalNorm p x (T - T') ≤ quasilocalNorm p x T + quasilocalNorm p x T' := by
  rw [sub_eq_add_neg, ← quasilocalNorm_neg p hx T']
  exact quasilocalNorm_add_le p hx T (-T')

/-- The quasi-local norm of the left multiplication with an integral. -/
lemma quasilocalNorm_leftMul_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (p : ℝ) {x : Site d} (hx : x ∈ Λ) {F : α → Op d q Λ} (hF : Integrable F μ)
    {b : α → ℝ} (hb : Integrable b μ)
    (h : ∀ᵐ t ∂μ, quasilocalNorm p x (leftMulOp (F t)) ≤ b t) :
    quasilocalNorm p x (leftMulOp (∫ t, F t ∂μ)) ≤ ∫ t, b t ∂μ := by
  have : FiniteDimensional ℝ (Op d q Λ) := FiniteDimensional.complexToReal (Op d q Λ)
  refine sublinear_integral_le (fun A : Op d q Λ => quasilocalNorm p x (leftMulOp A))
    (fun A => quasilocalNorm_nonneg p x _) (fun c hc A => ?_) (fun A B => ?_) hF hb h
  · have hcA : c • A = ((c : ℂ)) • A := (Complex.coe_smul c A).symm
    change quasilocalNorm p x (leftMulOp (c • A)) = c * quasilocalNorm p x (leftMulOp A)
    rw [hcA, leftMulOp_smul_arg, quasilocalNorm_smul p hx, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hc]
  · change quasilocalNorm p x (leftMulOp (A + B)) ≤ _
    rw [leftMulOp_add_arg]
    exact quasilocalNorm_add_le p hx _ _

/-- A one-site left multiplication has quasi-local norm at most the operator norm. -/
lemma quasilocalNorm_leftMul_onSitePauli_le (p : ℝ) {y : Site d} (hy : y ∈ Λ)
    (u : Fin (4 ^ q)) : quasilocalNorm p y (leftMulOp (onSitePauli hy u)) ≤ 1 := by
  have hsub : ({y} : Finset (Site d)) ⊆ ball Λ y 0 := by
    intro z hz
    rw [Finset.mem_singleton.mp hz]
    exact Finset.mem_filter.mpr ⟨hy, by simp [l1Dist]⟩
  have hsupp : SuperOpSupportedIn (ball Λ y 0) (Finset.filter_subset _ _)
      (leftMulOp (onSitePauli hy u)) := by
    rw [onSitePauli_eq_embedOp hy u]
    exact superOpSupportedIn_mono (Finset.singleton_subset_iff.mpr hy) (Finset.filter_subset _ _)
      hsub (superOpSupportedIn_leftMulOp _ _)
  have h := quasilocalNorm_le_of_decomp p y (leftMulOp (onSitePauli hy u)) 0
    (fun _ => leftMulOp (onSitePauli hy u))
    (fun r hr => by rw [Nat.le_zero.mp hr]; exact hsupp) (by simp)
  have hhs : superOpHSNorm (leftMulOp (onSitePauli hy u)) ≤ 1 :=
    superOpHSNorm_le_of_bound _ zero_le_one fun Y =>
      (hsNorm_mul_left_le (onSitePauli hy u) Y).trans
        (mul_le_mul_of_nonneg_right (opNorm_onSitePauli_le_one hy u) (hsNorm_nonneg_mat Y))
  refine h.trans ?_
  simpa using hhs

/-! ### The adjoint map -/

/-- The conjugate `Y ↦ (T Y*)*` of a superoperator with the adjoint map. -/
private def starConj (T : SuperOp d q Λ) : SuperOp d q Λ where
  toFun Y := (T Yᴴ)ᴴ
  map_add' A B := by rw [Matrix.conjTranspose_add, map_add, Matrix.conjTranspose_add]
  map_smul' c A := by
    rw [Matrix.conjTranspose_smul, map_smul, Matrix.conjTranspose_smul, star_star]; rfl

private lemma starConj_sum {ι : Type*} (s : Finset ι) (T : ι → SuperOp d q Λ) :
    starConj (∑ i ∈ s, T i) = ∑ i ∈ s, starConj (T i) := by
  ext1 Y
  simp [starConj, Matrix.conjTranspose_sum]

private lemma superOpHSNorm_starConj_le (T : SuperOp d q Λ) :
    superOpHSNorm (starConj T) ≤ superOpHSNorm T :=
  superOpHSNorm_le_of_bound _ (superOpHSNorm_nonneg T) fun Y => by
    change hsNorm (T Yᴴ)ᴴ ≤ _
    rw [hsNorm_conjTranspose, ← hsNorm_conjTranspose Y]
    exact hsNorm_apply_le T Yᴴ

private lemma starConj_supportedIn {S : Finset (Site d)} (hS : S ⊆ Λ) {T : SuperOp d q Λ}
    (hT : SuperOpSupportedIn S hS T) : SuperOpSupportedIn S hS (starConj T) := by
  obtain ⟨T₀, hT₀⟩ := hT
  refine ⟨starConj T₀, fun A B => ?_⟩
  have hcomm : ∀ (A' : Op d q S) (B' : Op d q (Λ \ S)),
      embedOp hS A' * embedOp Finset.sdiff_subset B' =
        embedOp Finset.sdiff_subset B' * embedOp hS A' := fun A' B' =>
    embedOp_comm_of_disjoint hS Finset.sdiff_subset Finset.disjoint_sdiff A' B'
  change (T (embedOp hS A * embedOp Finset.sdiff_subset B)ᴴ)ᴴ =
    embedOp hS (T₀ Aᴴ)ᴴ * embedOp Finset.sdiff_subset B
  rw [Matrix.conjTranspose_mul, embedOp_conjTranspose, embedOp_conjTranspose, ← hcomm, hT₀,
    hcomm, Matrix.conjTranspose_mul, embedOp_conjTranspose, embedOp_conjTranspose,
    Matrix.conjTranspose_conjTranspose]

private lemma quasilocalNorm_starConj_le (p : ℝ) {x : Site d} (hx : x ∈ Λ) (T : SuperOp d q Λ) :
    quasilocalNorm p x (starConj T) ≤ quasilocalNorm p x T := by
  apply le_csInf (quasilocalNorm_set_nonempty p hx T)
  rintro val ⟨R, Tr, hsupp, hsum, rfl⟩
  refine (quasilocalNorm_le_of_decomp p x (starConj T) R (fun r => starConj (Tr r))
    (fun r hr => starConj_supportedIn _ (hsupp r hr)) (by rw [hsum, starConj_sum])).trans ?_
  exact Finset.sum_le_sum fun r _ =>
    mul_le_mul_of_nonneg_left (superOpHSNorm_starConj_le _) (by positivity)

/-! ### Weighted commutators -/

private lemma nonempty_config : Nonempty (Config d q Λ) := ⟨fun _ => ⟨0, by positivity⟩⟩

/-- The weighted commutator with a Hermitian matrix costs twice the left multiplication with
its modular conjugate. -/
lemma quasilocalNorm_weightedCommOp_le_leftMul (p : ℝ) {x : Site d} (hx : x ∈ Λ)
    {D T : Op d q Λ} (hD : D.IsHermitian) (hT : T.IsHermitian) :
    quasilocalNorm p x (weightedCommOp (gibbsState D) T) ≤
      2 * quasilocalNorm p x (leftMulOp (alphaConj D (-(1 / 4 : ℂ)) T)) := by
  have := nonempty_config (d := d) (q := q) (Λ := Λ)
  set A := alphaConj D (-(1 / 4 : ℂ)) T with hA
  have hAH : Aᴴ = alphaConj D (1 / 4 : ℂ) T := by
    rw [hA, alphaConj_conjTranspose hD, hT.eq]
    congr 1; simp
  have hEq : weightedCommOp (gibbsState D) T = leftMulOp A - starConj (leftMulOp A) := by
    ext1 Y
    rw [weightedCommOp_gibbsState hD]
    change _ = A * Y - (A * Yᴴ)ᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hAH]
  rw [hEq]
  have h1 := quasilocalNorm_sub_le p hx (leftMulOp A) (starConj (leftMulOp A))
  have h2 := quasilocalNorm_starConj_le p hx (leftMulOp A)
  linarith

/-! ### Covariance -/

section Covariance

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma timeConj_apply (D : Matrix n n ℂ) (t : ℝ) (X : Matrix n n ℂ) :
    timeConj D t X = alphaConj D (Complex.I * (t : ℂ)) X := rfl

lemma timeConj_mul {D : Matrix n n ℂ} (hD : D.IsHermitian) (t : ℝ) (X Y : Matrix n n ℂ) :
    timeConj D t (X * Y) = timeConj D t X * timeConj D t Y :=
  alphaConj_mul hD _ X Y

lemma timeConj_neg_cancel {D : Matrix n n ℂ} (hD : D.IsHermitian) (t : ℝ) (X : Matrix n n ℂ) :
    timeConj D t (timeConj D (-t) X) = X := by
  rw [timeConj_apply, timeConj_apply, alphaConj_add hD]
  have h0 : Complex.I * (t : ℂ) + Complex.I * ((-t : ℝ) : ℂ) = 0 := by push_cast; ring
  rw [h0, alphaConj_zero hD]

lemma leftMulOp_timeConj {D : Matrix n n ℂ} (hD : D.IsHermitian) (t : ℝ) (A : Matrix n n ℂ) :
    leftMulOp (timeConj D t A) =
      (timeConj D t).comp ((leftMulOp A).comp (timeConj D (-t))) := by
  ext1 Y
  change timeConj D t A * Y = timeConj D t (A * timeConj D (-t) Y)
  rw [timeConj_mul hD, timeConj_neg_cancel hD]

lemma leftMulOp_commOp (D A : Matrix n n ℂ) :
    leftMulOp (commOp D A) = (commOp D).comp (leftMulOp A) - (leftMulOp A).comp (commOp D) := by
  ext1 Y
  change (D * A - A * D) * Y = (D * (A * Y) - (A * Y) * D) - A * (D * Y - Y * D)
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel

lemma alphaConj_commOp {D : Matrix n n ℂ} (hD : D.IsHermitian) (w : ℂ) (A : Matrix n n ℂ) :
    alphaConj D w (commOp D A) = commOp D (alphaConj D w A) := by
  have hDD : alphaConj D w D = D := by
    unfold alphaConj
    have hc : matExp (w • D) * D = D * matExp (w • D) := by
      unfold matExp
      exact ((Commute.refl D).smul_left w).exp_left
    have h1 : matExp (w • D) * matExp ((-w) • D) = 1 := by
      have hcomm : Commute (w • D) ((-w) • D) := by
        change _ * _ = _ * _
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
      unfold matExp
      rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, add_neg_cancel, zero_smul,
        NormedSpace.exp_zero]
    rw [hc, Matrix.mul_assoc, h1, Matrix.mul_one]
  have hsub : ∀ X Y : Matrix n n ℂ, alphaConj D w (X - Y) = alphaConj D w X - alphaConj D w Y :=
    fun X Y => by unfold alphaConj; rw [Matrix.mul_sub, Matrix.sub_mul]
  change alphaConj D w (D * A - A * D) = D * alphaConj D w A - alphaConj D w A * D
  rw [hsub, alphaConj_mul hD, alphaConj_mul hD, hDD]

lemma weightedCommOp_commOp [Nonempty n] {D : Matrix n n ℂ} (hD : D.IsHermitian)
    (T : Matrix n n ℂ) :
    weightedCommOp (gibbsState D) (commOp D T) =
      (commOp D).comp (weightedCommOp (gibbsState D) T) -
        (weightedCommOp (gibbsState D) T).comp (commOp D) := by
  ext1 Y
  change _ = commOp D (weightedCommOp (gibbsState D) T Y) -
    weightedCommOp (gibbsState D) T (commOp D Y)
  rw [weightedCommOp_gibbsState hD, weightedCommOp_gibbsState hD, weightedCommOp_gibbsState hD,
    alphaConj_commOp hD, alphaConj_commOp hD]
  set A := alphaConj D (-(1 / 4 : ℂ)) T
  set B := alphaConj D (1 / 4 : ℂ) T
  change (D * A - A * D) * Y - Y * (D * B - B * D) =
    (D * (A * Y - Y * B) - (A * Y - Y * B) * D) - (A * (D * Y - Y * D) - (D * Y - Y * D) * B)
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel

lemma weightedCommOp_timeConj [Nonempty n] {D : Matrix n n ℂ} (hD : D.IsHermitian) (t : ℝ)
    (T : Matrix n n ℂ) :
    weightedCommOp (gibbsState D) (timeConj D t T) =
      (timeConj D t).comp ((weightedCommOp (gibbsState D) T).comp (timeConj D (-t))) := by
  ext1 Y
  change _ = timeConj D t (weightedCommOp (gibbsState D) T (timeConj D (-t) Y))
  have hswap : ∀ w : ℂ, alphaConj D w (timeConj D t T) = timeConj D t (alphaConj D w T) :=
    fun w => by
      rw [timeConj_apply, timeConj_apply, alphaConj_add hD, alphaConj_add hD, add_comm]
  rw [weightedCommOp_gibbsState hD, weightedCommOp_gibbsState hD, map_sub, timeConj_mul hD,
    timeConj_mul hD, timeConj_neg_cancel hD, hswap, hswap]

end Covariance

end QuantumThermalization
