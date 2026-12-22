-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Core.PairFilters
public import QuantumThermalization.Proofs.QuasiLocal.Commutator
import QuantumThermalization.Proofs.LatticeCore
import QuantumThermalization.Proofs.SpinAlgebraProps
import QuantumThermalization.Proofs.MatrixTraceProps
import QuantumThermalization.Proofs.SuperOpNorms
import QuantumThermalization.Proofs.SuperTwirl
import QuantumThermalization.Proofs.ExteriorCut
import all QuantumThermalization.Core.LocalGradLR
import all QuantumThermalization.Proofs.Lemma32

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A Lieb-Robinson bound for superoperators

For `T(t) = τ_t T τ_{-t}` the one-site commutators `[T(t), W]` satisfy a closed linear
inequality: up to an isometry the derivative of `[T(t), W]` is `[T(t), [W, i ad_D]]`, and
`[W, i ad_D]` is a sum of maps supported in the interaction sets at the site of `W`. The weighted
supremum of the one-site commutators then grows at most exponentially.
-/

@[expose] public section

namespace QuantumThermalization

namespace QuasiLocal

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### The Grönwall step in a normed algebra -/

section Abstract

variable {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜]

omit [NormedAlgebra ℝ 𝒜] in
private lemma conj_comm_eq {U V A Y : 𝒜} (hVU : V * U = 1) :
    A * (V * Y * U) - V * Y * U * A = V * (U * A * V * Y - Y * (U * A * V)) * U := by
  have h1 : V * (U * A * V * Y - Y * (U * A * V)) * U =
      (V * U) * (A * (V * Y * U)) - V * Y * U * A * (V * U) := by noncomm_ring
  rw [h1, hVU, one_mul, mul_one]

omit [NormedAlgebra ℝ 𝒜] in
private lemma norm_conj_eq {U V : 𝒜} (hUV : U * V = 1) (hU : ‖U‖ ≤ 1)
    (hV : ‖V‖ ≤ 1) (B : 𝒜) : ‖V * B * U‖ = ‖B‖ := by
  have hle : ∀ {P Q : 𝒜}, ‖P‖ ≤ 1 → ‖Q‖ ≤ 1 → ∀ C : 𝒜, ‖P * C * Q‖ ≤ ‖C‖ := by
    intro P Q hP hQ C
    calc ‖P * C * Q‖ ≤ ‖P * C‖ * ‖Q‖ := norm_mul_le _ _
      _ ≤ ‖P * C‖ * 1 := mul_le_mul_of_nonneg_left hQ (norm_nonneg _)
      _ ≤ (‖P‖ * ‖C‖) * 1 := by
          rw [mul_one, mul_one]; exact norm_mul_le _ _
      _ ≤ (1 * ‖C‖) * 1 := by
          rw [mul_one, mul_one]; exact mul_le_mul_of_nonneg_right hP (norm_nonneg _)
      _ = ‖C‖ := by ring
  refine le_antisymm (hle hV hU B) ?_
  have h1 : U * (V * B * U) * V = B := by
    have h2 : U * (V * B * U) * V = (U * V) * B * (U * V) := by noncomm_ring
    rw [h2, hUV, one_mul, mul_one]
  calc ‖B‖ = ‖U * (V * B * U) * V‖ := by rw [h1]
    _ ≤ ‖V * B * U‖ := hle hU hV _

private lemma hasDerivAt_conj {U : ℝ → 𝒜} {X : 𝒜} (hder : ∀ t, HasDerivAt U (X * U t) t)
    (hcomm : ∀ t, X * U t = U t * X) (W : 𝒜) (t : ℝ) :
    HasDerivAt (fun s => U (-s) * W * U s) (U (-t) * (W * X - X * W) * U t) t := by
  have h1 : HasDerivAt (fun s => U (-s)) (-(X * U (-t))) t := by
    have h := (hder (-t)).scomp t (hasDerivAt_neg t)
    rw [neg_one_smul] at h
    exact h
  have h2 := (h1.mul_const W).mul (hder t)
  have h3 : U (-t) * (W * X - X * W) * U t =
      -(X * U (-t)) * W * U t + U (-t) * W * (X * U t) := by
    rw [hcomm (-t)]; noncomm_ring
  rw [h3]
  exact h2

/-- A closed inequality for the weighted commutators `[T(t), W i]` integrates to an exponential
bound. -/
private lemma comm_gronwall {ι : Type*} [Fintype ι] (U : ℝ → 𝒜) (X : 𝒜)
    (hinv : ∀ t, U (-t) * U t = 1) (hnorm : ∀ t, ‖U t‖ ≤ 1)
    (hder : ∀ t, HasDerivAt U (X * U t) t) (hcomm : ∀ t, X * U t = U t * X)
    (h0 : U 0 = 1) (A : 𝒜) (W : ι → 𝒜) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) {K δ : ℝ}
    (hK0 : 0 ≤ K) (hδ0 : 0 ≤ δ)
    (hK : ∀ (t M : ℝ), 0 ≤ M →
      (∀ j, w j * ‖U t * A * U (-t) * W j - W j * (U t * A * U (-t))‖ ≤ M) →
      ∀ i, w i * ‖U t * A * U (-t) * (W i * X - X * W i) -
        (W i * X - X * W i) * (U t * A * U (-t))‖ ≤ K * M)
    (hδ : ∀ i, w i * ‖A * W i - W i * A‖ ≤ δ) {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    w i * ‖U t * A * U (-t) * W i - W i * (U t * A * U (-t))‖ ≤ δ * Real.exp (K * t) := by
  have hinv' : ∀ s, U s * U (-s) = 1 := fun s => by simpa using hinv (-s)
  let f : ℝ → ι → 𝒜 := fun s j =>
    w j • (A * (U (-s) * W j * U s) - U (-s) * W j * U s * A)
  let f' : ℝ → ι → 𝒜 := fun s j =>
    w j • (A * (U (-s) * (W j * X - X * W j) * U s) - U (-s) * (W j * X - X * W j) * U s * A)
  have hnf : ∀ s j, ‖f s j‖ = w j * ‖U s * A * U (-s) * W j - W j * (U s * A * U (-s))‖ :=
    fun s j => by
      simp only [f]
      rw [norm_smul, Real.norm_of_nonneg (hw j), conj_comm_eq (hinv s),
        norm_conj_eq (hinv' s) (hnorm s) (hnorm (-s))]
  have hnf' : ∀ s j, ‖f' s j‖ = w j * ‖U s * A * U (-s) * (W j * X - X * W j) -
      (W j * X - X * W j) * (U s * A * U (-s))‖ :=
    fun s j => by
      simp only [f']
      rw [norm_smul, Real.norm_of_nonneg (hw j), conj_comm_eq (hinv s),
        norm_conj_eq (hinv' s) (hnorm s) (hnorm (-s))]
  have hfd : ∀ s, HasDerivAt f (f' s) s := fun s => by
    rw [hasDerivAt_pi]
    intro j
    have h1 := hasDerivAt_conj hder hcomm (W j) s
    exact ((h1.const_mul A).sub (h1.mul_const A)).const_smul (w j)
  have hbound : ∀ s ∈ Set.Ico (0 : ℝ) t, ‖f' s‖ ≤ K * ‖f s‖ + 0 := fun s _ => by
    rw [add_zero, pi_norm_le_iff_of_nonneg (mul_nonneg hK0 (norm_nonneg _))]
    intro j
    rw [hnf']
    refine hK s ‖f s‖ (norm_nonneg _) (fun k => ?_) j
    rw [← hnf]
    exact norm_le_pi_norm (f s) k
  have hstart : ‖f 0‖ ≤ δ := by
    rw [pi_norm_le_iff_of_nonneg hδ0]
    intro j
    rw [hnf, neg_zero, h0, one_mul, mul_one]
    exact hδ j
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := f) (f' := f') (a := 0) (b := t) (δ := δ) (K := K) (ε := 0)
    (fun s _ => (hfd s).continuousAt.continuousWithinAt)
    (fun s _ => (hfd s).hasDerivWithinAt) hstart hbound t ⟨ht, le_rfl⟩
  rw [gronwallBound_ε0, sub_zero] at hG
  rw [← hnf]
  exact (norm_le_pi_norm (f t) i).trans hG

end Abstract

/-! ### The real-time evolution of superoperators -/

section Evolution

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma hasMatDerivAt_of_entries {f : ℝ → Matrix n n ℂ} {f' : Matrix n n ℂ} {s : ℝ}
    (h : ∀ i j, HasDerivAt (fun t => f t i j) (f' i j) s) : HasMatDerivAt f f' s := by
  have hrep : ∀ M : Matrix n n ℂ, M = ∑ i : n, ∑ j : n, M i j • Matrix.single i j (1 : ℂ) :=
    fun M => by
      conv_lhs => rw [Matrix.matrix_eq_sum_single M]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [show f = fun t => ∑ i : n, ∑ j : n, f t i j • Matrix.single i j (1 : ℂ)
      from funext fun t => hrep _, hrep f']
  exact hasDerivAt_finset_sum_51 Finset.univ _ _ s fun i _ =>
    hasDerivAt_finset_sum_51 Finset.univ _ _ s fun j _ => (h i j).smul_const _

private lemma entry_hasDerivAt {f : ℝ → Matrix n n ℂ} {f' : Matrix n n ℂ} {s : ℝ}
    (hf : HasMatDerivAt f f' s) (i j : n) : HasDerivAt (fun t => f t i j) (f' i j) s := by
  let ev : Matrix n n ℂ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M i j
        map_add' := fun A B => rfl
        map_smul' := fun r A => rfl }
  exact ev.hasFDerivAt.comp_hasDerivAt s hf

private lemma commOp_alphaConj {D : Matrix n n ℂ} (hD : D.IsHermitian) (w : ℂ)
    (Y : Matrix n n ℂ) : commOp D (alphaConj D w Y) = alphaConj D w (commOp D Y) := by
  have h1 := comm_matExp_smul_51 hD w
  have h2 := comm_matExp_smul_51 hD (-w)
  change D * (matExp (w • D) * Y * matExp ((-w) • D)) -
      matExp (w • D) * Y * matExp ((-w) • D) * D =
    matExp (w • D) * (D * Y - Y * D) * matExp ((-w) • D)
  calc _ = D * matExp (w • D) * Y * matExp ((-w) • D) -
        matExp (w • D) * Y * (matExp ((-w) • D) * D) := by noncomm_ring
    _ = matExp (w • D) * D * Y * matExp ((-w) • D) -
        matExp (w • D) * Y * (D * matExp ((-w) • D)) := by rw [h1, h2]
    _ = _ := by noncomm_ring

variable {D : Matrix n n ℂ} {V : ℝ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}

private lemma vecMat_hasDerivAt (hD : D.IsHermitian)
    (hV : ∀ t Y, V t Y = alphaConj D (Complex.I * (t : ℂ)) Y) (s : ℝ) :
    HasMatDerivAt (fun t => vecMat32 (V t))
      (vecMat32 (Complex.I • commOp D) * vecMat32 (V s)) s := by
  refine hasMatDerivAt_of_entries fun p q => ?_
  rw [← vecMat32_comp]
  have h1 := hasDerivAt_alphaConj_imag_comp_51 hD
    (hasDerivAt_const s (Matrix.single q.1 q.2 (1 : ℂ)))
  have h2 := entry_hasDerivAt h1 p.1 p.2
  have h3 : alphaConj D (Complex.I * (s : ℂ))
      (Complex.I • adMat D (Matrix.single q.1 q.2 (1 : ℂ)) + 0) =
      ((Complex.I • commOp D).comp (V s)) (Matrix.single q.1 q.2 (1 : ℂ)) := by
    rw [LinearMap.comp_apply, LinearMap.smul_apply, hV, commOp_alphaConj hD, add_zero]
    unfold alphaConj
    rw [Matrix.mul_smul, Matrix.smul_mul]
    rfl
  rw [h3] at h2
  have h4 : (fun t => vecMat32 (V t) p q) =
      fun t : ℝ => alphaConj D (Complex.I * (t : ℂ)) (Matrix.single q.1 q.2 (1 : ℂ)) p.1 p.2 :=
    funext fun t => by rw [← hV]; rfl
  rw [h4]
  exact h2

lemma evolution_comp_neg (hV : ∀ t Y, V t Y = alphaConj D (Complex.I * (t : ℂ)) Y) (t : ℝ) :
    (V (-t)).comp (V t) = LinearMap.id := by
  refine LinearMap.ext fun Y => ?_
  rw [LinearMap.comp_apply, hV, hV, ← alphaConj_add_time]
  have h0 : Complex.I * ((-t : ℝ) : ℂ) + Complex.I * (t : ℂ) = 0 := by push_cast; ring
  rw [h0, alphaConj_zero_time, LinearMap.id_apply]

lemma evolution_norm_le (hD : D.IsHermitian)
    (hV : ∀ t Y, V t Y = alphaConj D (Complex.I * (t : ℂ)) Y) (t : ℝ) :
    superOpHSNorm (V t) ≤ 1 := by
  refine superOpHSNorm_le_of_bound _ zero_le_one fun Y => ?_
  rw [hV]
  have h1 : opNorm (matExp ((Complex.I * (t : ℂ)) • D)) ≤ 1 :=
    opNorm_le_one_of_isUnitaryMat (matExp_imag_isUnitary hD t)
  have h2 : opNorm (matExp ((-(Complex.I * (t : ℂ))) • D)) ≤ 1 := by
    have hneg : -(Complex.I * (t : ℂ)) = Complex.I * ((-t : ℝ) : ℂ) := by push_cast; ring
    rw [hneg]
    exact opNorm_le_one_of_isUnitaryMat (matExp_imag_isUnitary hD (-t))
  unfold alphaConj
  have h3 := hsNorm_mul_right_le (matExp ((Complex.I * (t : ℂ)) • D) * Y)
    (matExp ((-(Complex.I * (t : ℂ))) • D))
  have h4 := hsNorm_mul_left_le (matExp ((Complex.I * (t : ℂ)) • D)) Y
  have h5 := mul_le_mul_of_nonneg_right h2
    (hsNorm_nonneg_mat (matExp ((Complex.I * (t : ℂ)) • D) * Y))
  have h6 := mul_le_mul_of_nonneg_right h1 (hsNorm_nonneg_mat Y)
  linarith

end Evolution

/-! ### The Lieb-Robinson bound -/

section LiebRobinson

variable {d q r₀ : ℕ} {J : ℝ} {Λ : Finset (Site d)}

private lemma norm_comm_vecMat (A B : SuperOp d q Λ) :
    ‖vecMat32 A * vecMat32 B - vecMat32 B * vecMat32 A‖ = superOpHSNorm (superComm A B) := by
  rw [superOpHSNorm_eq_opNorm_vecMat32, superComm, vecMat32_sub, vecMat32_comp, vecMat32_comp]
  rfl

/-- The weight of a site relative to the ball of radius `r` around `y`. -/
noncomputable def ballWeight (y : Site d) (r : ℕ) (x : Site d) : ℝ :=
  Real.exp ((l1Dist y x - r : ℕ) : ℝ)

lemma ballWeight_pos (y : Site d) (r : ℕ) (x : Site d) : 0 < ballWeight y r x := Real.exp_pos _

lemma ballWeight_le (y : Site d) (r : ℕ) {x z : Site d} {s : ℕ} (h : l1Dist z x ≤ s) :
    ballWeight y r z ≤ Real.exp (s : ℝ) * ballWeight y r x := by
  unfold ballWeight
  rw [← Real.exp_add, Real.exp_le_exp]
  have h1 := dist_tri y x z
  rw [dist_symm x z] at h1
  have h2 : l1Dist y z - r ≤ s + (l1Dist y x - r) := by omega
  exact_mod_cast h2

/-- The velocity in the exponential growth of the one-site commutators. -/
noncomputable def superVelocity (d r₀ : ℕ) (J : ℝ) : ℝ :=
  8 * J * ((2 * (r₀ : ℝ) + 1) ^ d * Real.exp (r₀ : ℝ))

lemma superVelocity_nonneg (hJ : 0 ≤ J) : 0 ≤ superVelocity d r₀ J := by
  unfold superVelocity; positivity

/-- The one-step inequality for the weighted one-site commutators. -/
private lemma weighted_step (I : Interaction d q r₀ J) (y : Site d) (r : ℕ) (S : SuperOp d q Λ)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (x : Site d) (hx : x ∈ Λ) (u v : Fin (4 ^ q)),
      ballWeight y r x * superOpHSNorm (superComm S (lrPauli hx u v)) ≤ M)
    {z : Site d} (hz : z ∈ Λ) (u v : Fin (4 ^ q)) :
    ballWeight y r z *
        superOpHSNorm (superComm S (superComm (lrPauli hz u v) (commOp (inducedHam I Λ)))) ≤
      superVelocity d r₀ J * M := by
  have hwz := ballWeight_pos y r z
  have hsite : ∀ x ∈ Λ, siteC S x ≤ M / ballWeight y r x := fun x hx =>
    siteC_le_of_forall hx fun u v => by
      rw [le_div_iff₀ (ballWeight_pos y r x), mul_comm]; exact hM x hx u v
  let L : ℝ := (2 * (r₀ : ℝ) + 1) ^ d * (Real.exp (r₀ : ℝ) * M / ballWeight y r z)
  have hL0 : 0 ≤ L := by positivity
  have hterm : ∀ x ∈ Λ, l1Dist z x ≤ r₀ →
      siteC S x ≤ Real.exp (r₀ : ℝ) * M / ballWeight y r z := fun x hx hzx => by
    refine (hsite x hx).trans ?_
    rw [div_le_div_iff₀ (ballWeight_pos y r x) hwz]
    have h1 := mul_le_mul_of_nonneg_left (ballWeight_le y r hzx) hM0
    linarith
  have hL : ∀ Z ⊆ Λ, z ∈ Z → diam Z ≤ r₀ → ∑ x ∈ Z, siteC S x ≤ L := by
    intro Z hZ hzZ hdiam
    have hdist : ∀ x ∈ Z, l1Dist z x ≤ r₀ := fun x hx => (dist_le_diam hzZ hx).trans hdiam
    have hsub : Z ⊆ ball Λ z r₀ := fun x hx => Finset.mem_filter.mpr ⟨hZ hx, hdist x hx⟩
    have hcard : (Z.card : ℝ) ≤ (2 * (r₀ : ℝ) + 1) ^ d :=
      le_trans (by exact_mod_cast Finset.card_le_card hsub) (card_ball_le_pow Λ z r₀)
    have hs := Finset.sum_le_card_nsmul Z (siteC S) _ fun x hx => hterm x (hZ hx) (hdist x hx)
    rw [nsmul_eq_mul] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
  have h1 := mul_le_mul_of_nonneg_left (superComm_site_generator_le I hz u v S hL0 hL) hwz.le
  refine h1.trans (le_of_eq ?_)
  simp only [L, superVelocity]
  field_simp

/-- Lieb-Robinson bound for superoperators, for nonnegative times. -/
lemma siteC_evolution_le (I : Interaction d q r₀ J) (y : Site d) (r : ℕ) {T : SuperOp d q Λ}
    (hT : SuperOpSupportedIn (ball Λ y r) (Finset.filter_subset _ _) T)
    {V : ℝ → SuperOp d q Λ}
    (hV : ∀ t Y, V t Y = alphaConj (inducedHam I Λ) (Complex.I * (t : ℂ)) Y)
    {t : ℝ} (ht : 0 ≤ t) {z : Site d} (hz : z ∈ Λ) :
    siteC ((V t).comp (T.comp (V (-t)))) z ≤
      2 * superOpHSNorm T * Real.exp (superVelocity d r₀ J * t) / ballWeight y r z := by
  have hD : (inducedHam I Λ).IsHermitian := inducedHam_isHermitian I Λ
  have hN := superOpHSNorm_nonneg T
  let ι := Λ × Fin (4 ^ q) × Fin (4 ^ q)
  let U : ℝ → Matrix (Config d q Λ × Config d q Λ) (Config d q Λ × Config d q Λ) ℂ :=
    fun s => vecMat32 (V s)
  let X := vecMat32 (Complex.I • commOp (inducedHam I Λ))
  let W : ι → Matrix (Config d q Λ × Config d q Λ) (Config d q Λ × Config d q Λ) ℂ :=
    fun i => vecMat32 (lrPauli i.1.2 i.2.1 i.2.2)
  let w : ι → ℝ := fun i => ballWeight y r i.1.1
  have hconj : ∀ s, U s * vecMat32 T * U (-s) = vecMat32 ((V s).comp (T.comp (V (-s)))) :=
    fun s => by simp only [U]; rw [vecMat32_comp, vecMat32_comp, Matrix.mul_assoc]
  have hWX : ∀ i, W i * X - X * W i = vecMat32 (Complex.I •
      superComm (lrPauli i.1.2 i.2.1 i.2.2) (commOp (inducedHam I Λ))) := fun i => by
    rw [← superComm_smul_right, superComm, vecMat32_sub, vecMat32_comp, vecMat32_comp]
  have hsmul : ∀ Φ : SuperOp d q Λ, superOpHSNorm (Complex.I • Φ) ≤ superOpHSNorm Φ := fun Φ =>
    superOpHSNorm_le_of_bound _ (superOpHSNorm_nonneg _) fun Y => by
      rw [LinearMap.smul_apply, hsNorm_smul, Complex.norm_I, one_mul]
      exact hsNorm_apply_le Φ Y
  have hmain := comm_gronwall (ι := ι) U X
    (fun s => by simp only [U]; rw [← vecMat32_comp, evolution_comp_neg hV, vecMat32_id])
    (fun s => by
      have h := evolution_norm_le hD hV s
      rwa [superOpHSNorm_eq_opNorm_vecMat32] at h)
    (fun s => vecMat_hasDerivAt hD hV s)
    (fun s => by
      simp only [U, X]
      rw [← vecMat32_comp, ← vecMat32_comp]
      congr 1
      refine LinearMap.ext fun Y => ?_
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul]
      rw [hV, hV, commOp_alphaConj hD])
    (by
      simp only [U]
      rw [← vecMat32_id]
      congr 1
      refine LinearMap.ext fun Y => ?_
      rw [hV, Complex.ofReal_zero, mul_zero, alphaConj_zero_time, LinearMap.id_apply])
    (vecMat32 T) W w (fun i => (ballWeight_pos _ _ _).le)
    (K := superVelocity d r₀ J) (δ := 2 * superOpHSNorm T) (superVelocity_nonneg I.hJ)
    (by linarith)
    (fun s M hM0 hM i => by
      rw [hconj, hWX, norm_comm_vecMat, superComm_smul_right]
      refine (mul_le_mul_of_nonneg_left (hsmul _) (ballWeight_pos _ _ _).le).trans ?_
      refine weighted_step I y r _ hM0 (fun x hx u v => ?_) i.1.2 i.2.1 i.2.2
      have h := hM (⟨x, hx⟩, u, v)
      rw [hconj, norm_comm_vecMat] at h
      exact h)
    (fun i => by
      rw [norm_comm_vecMat]
      by_cases hi : i.1.1 ∈ ball Λ y r
      · have hdist : l1Dist y i.1.1 - r = 0 := Nat.sub_eq_zero_of_le (Finset.mem_filter.mp hi).2
        have hw1 : w i = 1 := by simp only [w, ballWeight, hdist, Nat.cast_zero, Real.exp_zero]
        rw [hw1, one_mul]
        have h1 := superComm_norm_le T (lrPauli i.1.2 i.2.1 i.2.2)
        have h2 : superOpHSNorm (lrPauli i.1.2 i.2.1 i.2.2) ≤ 1 :=
          superOpHSNorm_isDoubledUnitary_le (lrPauli_isDoubledUnitary i.1.2 i.2.1 i.2.2)
        have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 2 * superOpHSNorm T)
        linarith
      · rw [superComm_eq_zero_of_disjoint (Finset.filter_subset _ _)
          (Finset.singleton_subset_iff.mpr i.1.2) (Finset.disjoint_singleton_right.mpr hi) hT
          (lrPauli_supportedIn_singleton i.1.2 i.2.1 i.2.2), superOpHSNorm_zero_eq, mul_zero]
        linarith)
    ht
  refine siteC_le_of_forall hz fun u v => ?_
  have h := hmain (⟨z, hz⟩, u, v)
  rw [hconj, norm_comm_vecMat] at h
  rw [le_div_iff₀ (ballWeight_pos y r z), mul_comm]
  exact h

end LiebRobinson

end QuasiLocal

end QuantumThermalization
