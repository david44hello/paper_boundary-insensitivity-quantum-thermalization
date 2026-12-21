-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Core.LocalLogStrip

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pure-Mathlib Lieb–Robinson ball cut and local-vacuum CKG energy bound for Lemma 5.1

Self-contained support layer for `Proofs/Lemma51.lean`, using only `Core/LocalLogStrip`,
`Core/LocalLogFilter`, and `Core/LocalLogMatrix` (no `LR`/`FA`/`CDL` external bundles):
1. `scaledInteraction I y s : Interaction d q r₀ J` (`s ∈ [0, 1]`) with
   `inducedHam (scaledInteraction I y s) Λ = partialInsertionHam I Λ y s`, plus `negInteraction`.
2. Pure-Mathlib Hastings–Koma finite-range Hamiltonian Lieb–Robinson bound (6-line Grönwall)
   and Duhamel ball-cut for `alphaConj D (I * t) (onSitePauli hx u)`.
3. Uniform `L²(μ)` bound and exponential ball-cut `C e^{-c R}` for the CKG annihilator
   `ckgBLin D hx u v z`, using `adFunc_ckgFilter_eq_integral` and `alphaConj_adFunc_ckgFilter`.
4. Product-frame local-vacuum algebra (`twirlOpLin` factorization, orthogonal Pythagoras
   `‖(Id - P_ball) X‖₂² ≤ ∑_{j ∈ ball} ‖Q_j X‖₂²`, tensor-norm annihilation
   `‖Ψ₂ (Uinv A)‖₂ = ‖Ψ₂ (bellState Λ)‖₂ ‖Uinv A‖₂`) yielding the stretched-exponential
   local-vacuum CKG Dirichlet energy bound on `B = ball Λ i b`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

namespace QuantumThermalization

/-! ### Section 1: Scaled partial-insertion interaction and negated interaction -/

section ScaledInteractions

/-- Scaling the terms incident to `y` by `s ∈ [0, 1]` produces a valid `Interaction d q r₀ J`. -/
noncomputable def scaledInteraction {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    (y : Site d) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : Interaction d q r₀ J where
  hq := I.hq
  hJ := I.hJ
  term Z := if y ∈ Z then (s : ℂ) • I.term Z else I.term Z
  term_herm Z := by
    split_ifs
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal, (I.term_herm Z).eq]
    · exact I.term_herm Z
  term_empty := by simp [I.term_empty]
  term_range Z hZ := by simp [I.term_range Z hZ]
  strength_bound Λ x := by
    refine (Finset.sum_le_sum fun Z _ => ?_).trans (I.strength_bound Λ x)
    split_ifs
    · unfold opNorm
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0]
      exact mul_le_of_le_one_left (norm_nonneg _) hs1
    · exact le_rfl

/-- `inducedHam (scaledInteraction I y s) Λ = partialInsertionHam I Λ y s`. -/
lemma inducedHam_scaledInteraction {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    (Λ : Finset (Site d)) (y : Site d) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    inducedHam (scaledInteraction I y hs0 hs1) Λ = partialInsertionHam I Λ y s := by
  unfold inducedHam partialInsertionHam incidentTerms scaledInteraction
  dsimp only
  have hemb_smul : ∀ {S : Finset (Site d)} (hS : S ⊆ Λ) (c : ℂ) (A : Op d q S),
      embedOp hS (c • A) = c • embedOp hS A := fun hS c A => by
    ext a b; simp only [embedOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  let f (Z : Finset (Site d)) : Op d q Λ :=
    if h : Z ∈ Λ.powerset then embedOp (Finset.mem_powerset.mp h) (I.term Z) else 0
  have h1 : (∑ Z ∈ Λ.powerset.attach,
      embedOp (Finset.mem_powerset.mp Z.2) (if y ∈ Z.1 then (s : ℂ) • I.term Z.1 else I.term Z.1)) =
      ∑ Z ∈ Λ.powerset, (if y ∈ Z then (s : ℂ) • f Z else f Z) := by
    rw [← Finset.sum_attach (s := Λ.powerset) (f := fun Z => if y ∈ Z then (s : ℂ) • f Z else f Z)]
    refine Finset.sum_congr rfl fun Z _ => ?_
    simp only [f, Z.2, ↓reduceDIte]
    split_ifs
    · exact hemb_smul _ _ _
    · rfl
  have h2 : (∑ Z ∈ Λ.powerset.attach, embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1)) =
      ∑ Z ∈ Λ.powerset, f Z := by
    rw [← Finset.sum_attach (s := Λ.powerset) (f := f)]
    refine Finset.sum_congr rfl fun Z _ => by simp only [f, Z.2, ↓reduceDIte]
  have h3 : (∑ Z ∈ (Λ.powerset.filter (fun Z => y ∈ Z)).attach,
      embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1)) =
      ∑ Z ∈ Λ.powerset.filter (fun Z => y ∈ Z), f Z := by
    rw [← Finset.sum_attach (s := Λ.powerset.filter (fun Z => y ∈ Z)) (f := f)]
    refine Finset.sum_congr rfl fun Z _ => by
      simp only [f, (Finset.mem_filter.mp Z.2).1, ↓reduceDIte]
  change (∑ Z ∈ Λ.powerset.attach,
      embedOp (Finset.mem_powerset.mp Z.2) (if y ∈ Z.1 then (s : ℂ) • I.term Z.1 else I.term Z.1)) =
    (∑ Z ∈ Λ.powerset.attach, embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1)) -
      ((1 - s : ℝ) : ℂ) • ∑ Z ∈ (Λ.powerset.filter (fun Z => y ∈ Z)).attach,
        embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1)
  rw [h1, h2, h3, Finset.smul_sum, ← Finset.sum_filter_add_sum_filter_not Λ.powerset (fun Z => y ∈ Z)
      (f := fun Z => if y ∈ Z then (s : ℂ) • f Z else f Z),
    ← Finset.sum_filter_add_sum_filter_not Λ.powerset (fun Z => y ∈ Z) (f := f)]
  have hL : (∑ Z ∈ Λ.powerset.filter (fun Z => y ∈ Z), if y ∈ Z then (s : ℂ) • f Z else f Z) =
      ∑ Z ∈ Λ.powerset.filter (fun Z => y ∈ Z), (s : ℂ) • f Z :=
    Finset.sum_congr rfl fun Z hZ => ite_eq_left_iff.mpr fun hn => absurd (Finset.mem_filter.mp hZ).2 hn
  have hR : (∑ Z ∈ Λ.powerset.filter (fun Z => ¬ y ∈ Z), if y ∈ Z then (s : ℂ) • f Z else f Z) =
      ∑ Z ∈ Λ.powerset.filter (fun Z => ¬ y ∈ Z), f Z :=
    Finset.sum_congr rfl fun Z hZ => ite_eq_right_iff.mpr fun h => absurd h (Finset.mem_filter.mp hZ).2
  rw [hL, hR, add_sub_right_comm, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun Z _ => ?_
  have hsub : (s : ℂ) • f Z = f Z - ((1 - s : ℝ) : ℂ) • f Z := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]; abel
  exact hsub

/-- Negating all terms of an `Interaction d q r₀ J` preserves `Interaction d q r₀ J` and
negates `inducedHam` (lets us reduce `t < 0` to `t ≥ 0` in Lieb–Robinson). -/
def negInteraction {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J) : Interaction d q r₀ J where
  hq := I.hq
  hJ := I.hJ
  term Z := -(I.term Z)
  term_herm Z := by rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, (I.term_herm Z).eq]
  term_empty := by simp [I.term_empty]
  term_range Z hZ := by simp [I.term_range Z hZ]
  strength_bound Λ x := by
    have heq : ∀ Z, opNorm (-(I.term Z)) = opNorm (I.term Z) := fun Z => by
      unfold opNorm; exact norm_neg _
    simp_rw [heq]; exact I.strength_bound Λ x

lemma inducedHam_negInteraction {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    (Λ : Finset (Site d)) :
    inducedHam (negInteraction I) Λ = -(inducedHam I Λ) := by
  unfold inducedHam negInteraction; dsimp only
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun Z _ => ?_
  ext a b; simp only [embedOp, Matrix.of_apply, Matrix.neg_apply]
  split_ifs <;> simp

end ScaledInteractions

/-! ### Section 2: Pure-Mathlib Hastings–Koma Lieb–Robinson bound and Duhamel ball cut -/

section LiebRobinsonPure

/-- `HasDerivAt` on `Matrix n n ℂ` over `ℝ` pinned to the `L²`-operator normed space instance
(so it matches `intervalIntegral.integral_eq_sub_of_hasDerivAt` and `ContinuousLinearMap.hasFDerivAt`). -/
abbrev HasMatDerivAt {n : Type*} [Fintype n] [DecidableEq n]
    (f : ℝ → Matrix n n ℂ) (f' : Matrix n n ℂ) (s : ℝ) : Prop :=
  @HasDerivAt ℝ _ (Matrix n n ℂ) Matrix.instL2OpNormedAddCommGroup.toAddCommGroup
    NormedSpace.complexToReal.toModule PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ f f' s

private lemma hasDerivAt_finset_sum_51 {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → 𝕜 → E) (f' : ι → E) (x : 𝕜)
    (h : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, f' i) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : E)
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma comm_matExp_smul_51 {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (z : ℂ) :
    H * matExp (z • H) = matExp (z • H) * H := by
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  let ev : n → ℝ := hH.eigenvalues
  have hU2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
  have hH_spec : H = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
    simpa [U, ev, Function.comp_def, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have hexp_spec : matExp (z • H) = U * Matrix.diagonal (fun i => Complex.exp (z * (ev i : ℂ))) * Uᴴ :=
    matExp_smul_spectral hH z
  rw [hexp_spec]
  conv_lhs => rw [hH_spec]
  conv_rhs => rw [hH_spec]
  calc (U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ) *
        (U * Matrix.diagonal (fun i => Complex.exp (z * (ev i : ℂ))) * Uᴴ)
      = U * (Matrix.diagonal (fun i => (ev i : ℂ)) * (Uᴴ * U) *
          Matrix.diagonal (fun i => Complex.exp (z * (ev i : ℂ)))) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i => (ev i : ℂ)) *
          Matrix.diagonal (fun i => Complex.exp (z * (ev i : ℂ)))) * Uᴴ := by rw [hU2, Matrix.mul_one]
    _ = U * (Matrix.diagonal (fun i => Complex.exp (z * (ev i : ℂ))) *
          Matrix.diagonal (fun i => (ev i : ℂ))) * Uᴴ := by
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 1; congr 1; congr 1; funext i; ring
    _ = U * (Matrix.diagonal (fun i => Complex.exp (z * (ev i : ℂ))) * (Uᴴ * U) *
          Matrix.diagonal (fun i => (ev i : ℂ))) * Uᴴ := by rw [hU2, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Derivative of `t ↦ matExp ((I * t) • H)` for Hermitian `H`. -/
lemma hasDerivAt_matExp_imag_51 {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (s : ℝ) :
    HasMatDerivAt (fun t : ℝ => matExp ((Complex.I * (t : ℂ)) • H))
      (Complex.I • (H * matExp ((Complex.I * (s : ℂ)) • H))) s := by
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  let ev : n → ℝ := hH.eigenvalues
  have hU2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
  have hH_spec : H = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
    simpa [U, ev, Function.comp_def, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have hdiag_mul : ∀ (d : n → ℂ) (r c : n),
      (U * Matrix.diagonal d * Uᴴ) r c = ∑ a : n, d a * (U r a * Uᴴ a c) := fun d r c => by
    let M : Matrix n n ℂ := U * Matrix.diagonal d
    change (M * Uᴴ) r c = _
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [M, Matrix.mul_diagonal]; ring
  have hrep : ∀ t : ℝ, matExp ((Complex.I * (t : ℂ)) • H) =
      ∑ a : n, Complex.exp (Complex.I * (t : ℂ) * (ev a : ℂ)) •
        (Matrix.of fun r c => U r a * Uᴴ a c) := fun t => by
    rw [matExp_smul_spectral hH (Complex.I * (t : ℂ))]
    ext r c
    change (U * Matrix.diagonal (fun i => Complex.exp (Complex.I * (t : ℂ) * (ev i : ℂ))) * Uᴴ) r c = _
    rw [hdiag_mul]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  have hrep' : Complex.I • (H * matExp ((Complex.I * (s : ℂ)) • H)) =
      ∑ a : n, (Complex.exp (Complex.I * (s : ℂ) * (ev a : ℂ)) * (Complex.I * (ev a : ℂ))) •
        (Matrix.of fun r c => U r a * Uᴴ a c) := by
    have hexp_s : matExp ((Complex.I * (s : ℂ)) • H) =
        U * Matrix.diagonal (fun i => Complex.exp (Complex.I * (s : ℂ) * (ev i : ℂ))) * Uᴴ :=
      matExp_smul_spectral hH (Complex.I * (s : ℂ))
    rw [hexp_s]
    have hmul : H * (U * Matrix.diagonal (fun i => Complex.exp (Complex.I * (s : ℂ) * (ev i : ℂ))) * Uᴴ) =
        U * Matrix.diagonal (fun i => (ev i : ℂ) * Complex.exp (Complex.I * (s : ℂ) * (ev i : ℂ))) * Uᴴ := by
      conv_lhs => rw [hH_spec]
      calc (U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ) *
            (U * Matrix.diagonal (fun i => Complex.exp (Complex.I * (s : ℂ) * (ev i : ℂ))) * Uᴴ)
          = U * (Matrix.diagonal (fun i => (ev i : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun i => Complex.exp (Complex.I * (s : ℂ) * (ev i : ℂ)))) * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => (ev i : ℂ)) *
              Matrix.diagonal (fun i => Complex.exp (Complex.I * (s : ℂ) * (ev i : ℂ)))) * Uᴴ := by
              rw [hU2, Matrix.mul_one]
        _ = _ := by rw [Matrix.diagonal_mul_diagonal]
    rw [hmul]
    ext r c
    rw [Matrix.smul_apply, smul_eq_mul, hdiag_mul, Finset.mul_sum]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [show (fun t : ℝ => matExp ((Complex.I * (t : ℂ)) • H)) = _ from funext hrep, hrep']
  refine hasDerivAt_finset_sum_51 Finset.univ _ _ s fun a _ => ?_
  have hlin : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ) * (ev a : ℂ))
      (Complex.I * (ev a : ℂ)) s := by
    simpa [Complex.ofRealCLM_apply] using
      ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I).mul_const (ev a : ℂ)
  exact hlin.cexp.smul_const _

/-- Product rule for `ℝ → Matrix n n ℂ`. -/
private lemma hasDerivAt_matrix_mul_51 {n : Type*} [Fintype n] [DecidableEq n]
    {f g : ℝ → Matrix n n ℂ} {f' g' : Matrix n n ℂ} {s : ℝ}
    (hf : HasMatDerivAt f f' s) (hg : HasMatDerivAt g g' s) :
    HasMatDerivAt (fun t => f t * g t) (f' * g s + f s * g') s := by
  have hentry : ∀ i j : n, HasDerivAt (fun t => (f t * g t) i j) ((f' * g s + f s * g') i j) s := by
    intro i j
    have hfi : ∀ k : n, HasDerivAt (fun t => f t i k) (f' i k) s := fun k => by
      let ev : Matrix n n ℂ →L[ℝ] ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun M => M i k
            map_add' := fun A B => rfl
            map_smul' := fun r A => rfl }
      exact ev.hasFDerivAt.comp_hasDerivAt s hf
    have hgi : ∀ k : n, HasDerivAt (fun t => g t k j) (g' k j) s := fun k => by
      let ev : Matrix n n ℂ →L[ℝ] ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun M => M k j
            map_add' := fun A B => rfl
            map_smul' := fun r A => rfl }
      exact ev.hasFDerivAt.comp_hasDerivAt s hg
    simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
    exact hasDerivAt_finset_sum_51 Finset.univ _ _ s fun k _ => (hfi k).mul (hgi k)
  let Eij (i j : n) : Matrix n n ℂ := Matrix.of fun r c => if r = i ∧ c = j then 1 else 0
  have hrep : ∀ M : Matrix n n ℂ, M = ∑ i : n, ∑ j : n, M i j • Eij i j := fun M => by
    ext r c
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Eij, Matrix.of_apply]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single c]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => by simp [Ne.symm hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [show (fun t => f t * g t) = fun t => ∑ i : n, ∑ j : n, (f t * g t) i j • Eij i j
      from funext fun t => hrep _,
    hrep (f' * g s + f s * g')]
  exact hasDerivAt_finset_sum_51 Finset.univ _ _ s fun i _ =>
    hasDerivAt_finset_sum_51 Finset.univ _ _ s fun j _ => by
      let smulE : ℂ →L[ℝ] Matrix n n ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun c => c • Eij i j
            map_add' := fun a b => add_smul a b (Eij i j)
            map_smul' := fun r a => by
              simp only [RingHom.id_apply]
              change ((r : ℂ) * a) • Eij i j = (r : ℂ) • (a • Eij i j)
              rw [smul_smul] }
      exact smulE.hasFDerivAt.comp_hasDerivAt s (hentry i j)

/-- Derivative of `t ↦ alphaConj H (I * t) (A t)` for Hermitian `H` and differentiable `A`. -/
private lemma hasDerivAt_alphaConj_imag_comp_51 {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) {A : ℝ → Matrix n n ℂ} {A' : Matrix n n ℂ} {s : ℝ}
    (hA : HasMatDerivAt A A' s) :
    HasMatDerivAt (fun t : ℝ => alphaConj H (Complex.I * (t : ℂ)) (A t))
      (alphaConj H (Complex.I * (s : ℂ)) (Complex.I • adMat H (A s) + A')) s := by
  have hE1 : HasMatDerivAt (fun t : ℝ => matExp ((Complex.I * (t : ℂ)) • H))
      (Complex.I • (H * matExp ((Complex.I * (s : ℂ)) • H))) s :=
    hasDerivAt_matExp_imag_51 hH s
  have hE2 : HasMatDerivAt (fun t : ℝ => matExp ((-(Complex.I * (t : ℂ))) • H))
      ((-Complex.I) • (H * matExp ((-(Complex.I * (s : ℂ))) • H))) s := by
    have hneg : (-H).IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hH.eq]
    have h1 := hasDerivAt_matExp_imag_51 hneg s
    have hfun : (fun t : ℝ => matExp ((Complex.I * (t : ℂ)) • (-H))) =
        fun t : ℝ => matExp ((-(Complex.I * (t : ℂ))) • H) := funext fun t => by
      congr 1; simp [smul_neg, neg_smul]
    have hval : Complex.I • ((-H) * matExp ((Complex.I * (s : ℂ)) • (-H))) =
        (-Complex.I) • (H * matExp ((-(Complex.I * (s : ℂ))) • H)) := by
      rw [show (Complex.I * (s : ℂ)) • (-H) = (-(Complex.I * (s : ℂ))) • H by simp [smul_neg, neg_smul]]
      simp [neg_mul, smul_neg, neg_smul]
    rwa [hfun, hval] at h1
  have hcomm_H : ∀ z : ℂ, H * matExp (z • H) = matExp (z • H) * H := comm_matExp_smul_51 hH
  have hprod := hasDerivAt_matrix_mul_51 (hasDerivAt_matrix_mul_51 hE1 hA) hE2
  have hfn : (fun t : ℝ => alphaConj H (Complex.I * (t : ℂ)) (A t)) =
      fun t : ℝ => matExp ((Complex.I * (t : ℂ)) • H) * A t * matExp ((-(Complex.I * (t : ℂ))) • H) := rfl
  rw [hfn]
  have hder : alphaConj H (Complex.I * (s : ℂ)) (Complex.I • adMat H (A s) + A') =
      (Complex.I • (H * matExp ((Complex.I * (s : ℂ)) • H)) * A s + matExp ((Complex.I * (s : ℂ)) • H) * A') *
        matExp ((-(Complex.I * (s : ℂ))) • H) +
      matExp ((Complex.I * (s : ℂ)) • H) * A s * ((-Complex.I) • (H * matExp ((-(Complex.I * (s : ℂ))) • H))) := by
    unfold alphaConj adMat
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul]
    have h1 : Complex.I • (H * matExp ((Complex.I * (s : ℂ)) • H)) * A s *
          matExp ((-(Complex.I * (s : ℂ))) • H) =
        Complex.I • (matExp ((Complex.I * (s : ℂ)) • H) * (H * A s) *
          matExp ((-(Complex.I * (s : ℂ))) • H)) := by
      rw [hcomm_H, Matrix.smul_mul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
    have h2 : matExp ((Complex.I * (s : ℂ)) • H) * A s *
          ((-Complex.I) • (H * matExp ((-(Complex.I * (s : ℂ))) • H))) =
        -(Complex.I • (matExp ((Complex.I * (s : ℂ)) • H) * (A s * H) *
          matExp ((-(Complex.I * (s : ℂ))) • H))) := by
      rw [Matrix.mul_smul, neg_smul]; simp only [Matrix.mul_assoc]
    rw [Matrix.add_mul, h1, h2, smul_sub]
    abel
  rwa [hder]

/-- 6-line elementary Grönwall inequality on `[0, ∞)`: if `g` is continuous, `v > 0`, `a ≥ 0`,
and `g t ≤ a + v * ∫_0^t g` for all `t ≥ 0`, then `g t ≤ a * exp(v * t)` for all `t ≥ 0`. -/
private lemma gronwall_linear_51 {g : ℝ → ℝ} (hg : Continuous g) {a v : ℝ} (hv : 0 < v)
    (hle : ∀ t : ℝ, 0 ≤ t → g t ≤ a + v * ∫ s in (0 : ℝ)..t, g s) :
    ∀ t : ℝ, 0 ≤ t → g t ≤ a * Real.exp (v * t) := by
  let I_int (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, g s
  let H (t : ℝ) : ℝ := Real.exp (-v * t) * (a + v * I_int t)
  have hI_deriv : ∀ t : ℝ, HasDerivAt I_int (g t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have hH_deriv : ∀ t : ℝ, HasDerivAt H
      (v * Real.exp (-v * t) * (g t - (a + v * I_int t))) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (-v * x)) (Real.exp (-v * t) * (-v)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-v)).exp
    have h2 : HasDerivAt (fun x : ℝ => a + v * I_int x) (v * g t) t := by
      have ha := (hasDerivAt_const t a).add ((hI_deriv t).const_mul v)
      rw [zero_add] at ha
      exact ha
    have hmul := h1.mul h2
    convert hmul using 1; ring
  have hanti : AntitoneOn H (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun t => (hH_deriv t).continuousAt).continuousOn
      (fun t _ => (hH_deriv t).differentiableAt.differentiableWithinAt)
      fun t ht => by
        rw [(hH_deriv t).deriv]
        have hgt : g t - (a + v * I_int t) ≤ 0 := by
          have := hle t (le_of_lt (by simpa [interior_Ici] using ht))
          linarith only [this]
        have hpos : 0 ≤ v * Real.exp (-v * t) := by positivity
        nlinarith only [hgt, hpos]
  intro t ht
  have hle0 := hanti Set.self_mem_Ici ht ht
  dsimp only [H, I_int] at hle0
  rw [mul_zero, Real.exp_zero, one_mul, intervalIntegral.integral_same, mul_zero, add_zero] at hle0
  have hexp_pos : 0 < Real.exp (v * t) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right hle0 hexp_pos.le
  have hcancel : Real.exp (-v * t) * (a + v * ∫ s in (0 : ℝ)..t, g s) * Real.exp (v * t) =
      a + v * ∫ s in (0 : ℝ)..t, g s := by
    calc _ = (Real.exp (-v * t) * Real.exp (v * t)) * (a + v * ∫ s in (0 : ℝ)..t, g s) := by ring
      _ = _ := by rw [← Real.exp_add]; simp
  rw [hcancel] at hmul
  exact (hle t ht).trans hmul

/-- Hastings–Koma integral inequality for `[alphaConj D (I * t) A₀, embedOp hZ W]` on `t ≥ 0`. -/
private lemma hastings_koma_comm_integral {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    (Λ : Finset (Site d)) (A₀ : Op d q Λ) {Z : Finset (Site d)} (hZ : Z ⊆ Λ) (W : Op d q Z)
    {t : ℝ} (ht : 0 ≤ t) :
    let D := inducedHam I Λ
    let M (s : ℝ) := alphaConj D (Complex.I * (s : ℂ)) A₀
    opNorm (M t * embedOp hZ W - embedOp hZ W * M t) ≤
      opNorm (A₀ * embedOp hZ W - embedOp hZ W * A₀) +
        2 * opNorm W * ∫ s in (0 : ℝ)..t,
          ∑ Z' ∈ (Λ.powerset.filter (fun Z' => ¬ Disjoint Z' Z ∧ I.term Z' ≠ 0)).attach,
            opNorm (M s * embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z'.2).1) (I.term Z'.1) -
              embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z'.2).1) (I.term Z'.1) * M s) := by
  intro D M
  have hD : D.IsHermitian := inducedHam_isHermitian_21 I Λ
  let S_inc := Λ.powerset.filter (fun Z' => ¬ Disjoint Z' Z ∧ I.term Z' ≠ 0)
  let H_Z : Op d q Λ := ∑ Z' ∈ S_inc.attach,
    embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z'.2).1) (I.term Z'.1)
  let H_rest : Op d q Λ := D - H_Z
  have hHZ_herm : H_Z.IsHermitian := by
    have hsum : ∀ {ι : Type} (s : Finset ι) (f : ι → Op d q Λ),
        (∀ i ∈ s, (f i).IsHermitian) → (∑ i ∈ s, f i).IsHermitian := fun s f hf => by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun i hi => (hf i hi).eq
    refine hsum _ _ fun Z' _ => ?_
    ext a b
    simp only [embedOp, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases h1 : ∀ i : Λ, i.1 ∉ Z'.1 → b i = a i
    · have h2 : ∀ i : Λ, i.1 ∉ Z'.1 → a i = b i := fun i hi => (h1 i hi).symm
      rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn), ite_eq_left_iff.mpr (fun hn => absurd h2 hn)]
      exact congr_fun (congr_fun (I.term_herm Z'.1).eq _) _
    · have h2 : ¬ (∀ i : Λ, i.1 ∉ Z'.1 → a i = b i) := fun h => h1 fun i hi => (h i hi).symm
      rw [ite_eq_right_iff.mpr (fun h => absurd h h1), ite_eq_right_iff.mpr (fun h => absurd h h2), star_zero]
  have hHrest_herm : H_rest.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hD.eq, hHZ_herm.eq]
  -- `H_rest` commutes with `embedOp hZ W` since every term in `D - H_Z` is either disjoint from `Z` or `0`!
  have hcomm_rest : H_rest * embedOp hZ W = embedOp hZ W * H_rest := by
    have hsub : S_inc ⊆ Λ.powerset := Finset.filter_subset _ _
    let fZ (Z' : Finset (Site d)) : Op d q Λ :=
      if h : Z' ∈ Λ.powerset then embedOp (Finset.mem_powerset.mp h) (I.term Z') else 0
    have hD_eq : D = ∑ Z' ∈ Λ.powerset, fZ Z' := by
      unfold D inducedHam
      rw [← Finset.sum_attach (s := Λ.powerset) (f := fZ)]
      refine Finset.sum_congr rfl fun Z' _ => by simp only [fZ, Z'.2, ↓reduceDIte]
    have hHZ_eq : H_Z = ∑ Z' ∈ S_inc, fZ Z' := by
      rw [← Finset.sum_attach (s := S_inc) (f := fZ)]
      refine Finset.sum_congr rfl fun Z' _ => by simp only [fZ, hsub Z'.2, ↓reduceDIte]
    have hrest_eq : H_rest = ∑ Z' ∈ Λ.powerset \ S_inc, fZ Z' := by
      dsimp only [H_rest]; rw [hD_eq, hHZ_eq]; exact (Finset.sum_sdiff_eq_sub hsub).symm
    rw [hrest_eq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Z' hZ' => ?_
    have hmem : Z' ∈ Λ.powerset := (Finset.mem_sdiff.mp hZ').1
    have hnot : Z' ∉ S_inc := (Finset.mem_sdiff.mp hZ').2
    simp only [fZ, hmem, ↓reduceDIte]
    simp only [S_inc, Finset.mem_filter, hmem, true_and, not_and, not_not] at hnot
    by_cases hdisj : Disjoint Z' Z
    · exact embedOp_comm_of_disjoint_21 (Finset.mem_powerset.mp hmem) hZ hdisj (I.term Z') W
    · have h0 : I.term Z' = 0 := hnot hdisj
      have hemb0 : embedOp (Finset.mem_powerset.mp hmem) (I.term Z') = 0 := by
        rw [h0]; ext a b; simp [embedOp]
      rw [hemb0, Matrix.zero_mul, Matrix.mul_zero]
  -- Define `Ψ s = alphaConj (-H_rest) (I * s) ([M s, embedOp hZ W])`
  let C (s : ℝ) : Op d q Λ := M s * embedOp hZ W - embedOp hZ W * M s
  let Ψ (s : ℝ) : Op d q Λ := alphaConj (-H_rest) (Complex.I * (s : ℂ)) (C s)
  have hneg_herm : (-H_rest).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hHrest_herm.eq]
  have hM_deriv : ∀ s : ℝ, HasMatDerivAt M (Complex.I • adMat D (M s)) s := fun s => by
    have h1 := hasDerivAt_alphaConj_imag_comp_51 hD (hasDerivAt_const s A₀)
    rw [add_zero] at h1
    have hcomm_ad : alphaConj D (Complex.I * (s : ℂ)) (Complex.I • adMat D A₀) =
        Complex.I • adMat D (M s) := by
      have hDc : ∀ z : ℂ, D * matExp (z • D) = matExp (z • D) * D := comm_matExp_smul_51 hD
      dsimp only [M]; unfold alphaConj adMat
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      simp only [Matrix.mul_sub, Matrix.sub_mul]
      congr 1
      · calc matExp ((Complex.I * (s : ℂ)) • D) * (D * A₀) * matExp ((-(Complex.I * (s : ℂ))) • D)
            = (matExp ((Complex.I * (s : ℂ)) • D) * D) * A₀ * matExp ((-(Complex.I * (s : ℂ))) • D) := by
                simp only [Matrix.mul_assoc]
          _ = (D * matExp ((Complex.I * (s : ℂ)) • D)) * A₀ * matExp ((-(Complex.I * (s : ℂ))) • D) := by
                rw [← hDc]
          _ = D * (matExp ((Complex.I * (s : ℂ)) • D) * A₀ * matExp ((-(Complex.I * (s : ℂ))) • D)) := by
                simp only [Matrix.mul_assoc]
      · calc matExp ((Complex.I * (s : ℂ)) • D) * (A₀ * D) * matExp ((-(Complex.I * (s : ℂ))) • D)
            = matExp ((Complex.I * (s : ℂ)) • D) * A₀ * (D * matExp ((-(Complex.I * (s : ℂ))) • D)) := by
                simp only [Matrix.mul_assoc]
          _ = matExp ((Complex.I * (s : ℂ)) • D) * A₀ * (matExp ((-(Complex.I * (s : ℂ))) • D) * D) := by
                rw [hDc]
          _ = (matExp ((Complex.I * (s : ℂ)) • D) * A₀ * matExp ((-(Complex.I * (s : ℂ))) • D)) * D := by
                simp only [Matrix.mul_assoc]
    rwa [hcomm_ad] at h1
  have hC_deriv : ∀ s : ℝ,
      HasMatDerivAt C (Complex.I • (adMat D (M s) * embedOp hZ W - embedOp hZ W * adMat D (M s))) s := fun s => by
    have h1 := hasDerivAt_matrix_mul_51 (hM_deriv s) (hasDerivAt_const s (embedOp hZ W))
    have h2 := hasDerivAt_matrix_mul_51 (hasDerivAt_const s (embedOp hZ W)) (hM_deriv s)
    have hsub := h1.sub h2
    convert hsub using 1
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  -- Cancel `H_rest` in `Ψ'(s)` via Jacobi!
  let Ψ' (s : ℝ) : Op d q Λ :=
    alphaConj (-H_rest) (Complex.I * (s : ℂ))
      (Complex.I • (adMat H_Z (M s) * embedOp hZ W - embedOp hZ W * adMat H_Z (M s)))
  have hΨ_deriv : ∀ s : ℝ, HasMatDerivAt Ψ (Ψ' s) s := fun s => by
    have h1 := hasDerivAt_alphaConj_imag_comp_51 hneg_herm (hC_deriv s)
    convert h1 using 1
    dsimp only [Ψ', C]
    congr 1
    have hcancel : Complex.I • adMat (-H_rest) (M s * embedOp hZ W - embedOp hZ W * M s) +
        Complex.I • (adMat D (M s) * embedOp hZ W - embedOp hZ W * adMat D (M s)) =
        Complex.I • (adMat H_Z (M s) * embedOp hZ W - embedOp hZ W * adMat H_Z (M s)) := by
      rw [← smul_add]; congr 1
      have hD_split : D = H_rest + H_Z := by dsimp only [H_rest]; abel
      rw [hD_split]
      unfold adMat
      simp only [neg_mul, mul_neg, Matrix.add_mul, Matrix.mul_add,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      have hc1 : H_rest * (embedOp hZ W * M s) = embedOp hZ W * (H_rest * M s) := by
        rw [← Matrix.mul_assoc, hcomm_rest, Matrix.mul_assoc]
      have hc2 : M s * (embedOp hZ W * H_rest) = M s * (H_rest * embedOp hZ W) := by
        rw [← hcomm_rest]
      rw [hc1, hc2]; abel
    exact hcancel.symm
  have hΨ'_cont : Continuous Ψ' := by
    have hM_cont : Continuous M := continuous_iff_continuousAt.mpr fun s => (hM_deriv s).continuousAt
    let Wemb : Op d q Λ := embedOp hZ W
    let linOp : Op d q Λ →L[ℂ] Op d q Λ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun X => Complex.I • ((H_Z * X - X * H_Z) * Wemb - Wemb * (H_Z * X - X * H_Z))
          map_add' := fun a b => by
            rw [← smul_add]; congr 1
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub]; abel
          map_smul' := fun c a => by
            simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul, mul_comm c] }
    have hinner_cont : Continuous (fun s => linOp (M s)) := linOp.continuous.comp hM_cont
    have hE1 : Continuous (fun s : ℝ => matExp ((Complex.I * (s : ℂ)) • (-H_rest))) :=
      continuous_iff_continuousAt.mpr fun s => (hasDerivAt_matExp_imag_51 hneg_herm s).continuousAt
    have hE2 : Continuous (fun s : ℝ => matExp ((-(Complex.I * (s : ℂ))) • (-H_rest))) := by
      have hfun : (fun s : ℝ => matExp ((-(Complex.I * (s : ℂ))) • (-H_rest))) =
          fun s : ℝ => matExp ((Complex.I * (s : ℂ)) • H_rest) := funext fun s => by
        congr 1; simp [smul_neg, neg_smul]
      rw [hfun]
      exact continuous_iff_continuousAt.mpr fun s => (hasDerivAt_matExp_imag_51 hHrest_herm s).continuousAt
    exact (hE1.mul hinner_cont).mul hE2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hΨ_deriv s) (hΨ'_cont.intervalIntegrable 0 t)
  have hΨt_norm : opNorm (Ψ t) = opNorm (C t) := opNorm_alphaConj_imag hneg_herm t (C t)
  have hΨ0 : Ψ 0 = C 0 := by simp [Ψ, alphaConj_zero hneg_herm]
  have hC0 : C 0 = A₀ * embedOp hZ W - embedOp hZ W * A₀ := by simp [C, M, alphaConj_zero hD]
  have htri : opNorm (Ψ t) ≤ opNorm (Ψ 0) + opNorm (Ψ t - Ψ 0) := by
    have h1 := norm_add_le (Ψ 0) (Ψ t - Ψ 0)
    rwa [add_sub_cancel] at h1
  rw [← hftc, hΨt_norm, hΨ0, hC0] at htri
  refine htri.trans (add_le_add le_rfl ?_)
  -- Bound `opNorm (∫_0^t Ψ' s ds)` via `norm_integral_le_of_norm_le`
  have hΨ'_bd : ∀ s : ℝ, opNorm (Ψ' s) ≤
      2 * opNorm W * ∑ Z' ∈ S_inc.attach,
        opNorm (M s * embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z'.2).1) (I.term Z'.1) -
          embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z'.2).1) (I.term Z'.1) * M s) := fun s => by
    dsimp only [Ψ']
    rw [opNorm_alphaConj_imag hneg_herm s]
    unfold opNorm
    rw [norm_smul, Complex.norm_I, one_mul]
    have hW_emb : opNorm (embedOp hZ W) ≤ opNorm W := opNorm_embedOp_le_21 hZ W
    have hcomm_bd : ‖adMat H_Z (M s) * embedOp hZ W - embedOp hZ W * adMat H_Z (M s)‖ ≤
        2 * opNorm W * opNorm (adMat H_Z (M s)) := by
      have h1 := (norm_sub_le (adMat H_Z (M s) * embedOp hZ W) (embedOp hZ W * adMat H_Z (M s))).trans
        (add_le_add (norm_mul_le (adMat H_Z (M s)) (embedOp hZ W)) (norm_mul_le (embedOp hZ W) (adMat H_Z (M s))))
      have h2 : ‖embedOp hZ W‖ ≤ opNorm W := hW_emb
      have h3 : 0 ≤ ‖adMat H_Z (M s)‖ := norm_nonneg _
      change _ ≤ 2 * opNorm W * ‖adMat H_Z (M s)‖
      nlinarith only [h1, h2, h3]
    have hHZ_bd : opNorm (adMat H_Z (M s)) ≤
        ∑ Z' ∈ S_inc.attach,
          opNorm (M s * embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z'.2).1) (I.term Z'.1) -
            embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z'.2).1) (I.term Z'.1) * M s) := by
      have hsum_ad : adMat H_Z (M s) = ∑ Z' ∈ S_inc.attach,
          -(M s * embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z'.2).1) (I.term Z'.1) -
            embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z'.2).1) (I.term Z'.1) * M s) := by
        dsimp only [adMat, H_Z]
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun Z' _ => by abel
      rw [hsum_ad]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun Z' _ => ?_)
      unfold opNorm; rw [norm_neg]
    exact hcomm_bd.trans (mul_le_mul_of_nonneg_left hHZ_bd (mul_nonneg (by norm_num) (norm_nonneg _)))
  have hcont_rhs : Continuous (fun s : ℝ => 2 * opNorm W * ∑ Z' ∈ S_inc.attach,
      opNorm (M s * embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z'.2).1) (I.term Z'.1) -
        embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z'.2).1) (I.term Z'.1) * M s)) := by
    have hM_cont : Continuous M := continuous_iff_continuousAt.mpr fun s => (hM_deriv s).continuousAt
    have hfX : ∀ X : Op d q Λ, Continuous (fun s : ℝ => opNorm (M s * X - X * M s)) := fun X => by
      let commX : Op d q Λ →L[ℂ] Op d q Λ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun A => A * X - X * A
            map_add' := fun a b => by simp only [Matrix.add_mul, Matrix.mul_add]; abel
            map_smul' := fun c a => by simp only [RingHom.id_apply, Matrix.smul_mul, Matrix.mul_smul, smul_sub] }
      exact continuous_norm.comp (commX.continuous.comp hM_cont)
    exact continuous_const.mul (continuous_finsetSum _ fun Z' _ => hfX _)
  have hbd := intervalIntegral.norm_integral_le_of_norm_le (a := (0 : ℝ)) (b := t) (μ := volume) ht
    (Filter.Eventually.of_forall fun s _ => hΨ'_bd s) (hcont_rhs.intervalIntegrable 0 t)
  refine hbd.trans_eq ?_
  rw [intervalIntegral.integral_const_mul]

/-- Pure-Mathlib finite-range Hamiltonian Lieb–Robinson commutator bound for all `t : ℝ`. -/
lemma hamiltonian_lr_comm_pure {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    (Λ : Finset (Site d)) {x : Site d} (hx : x ∈ Λ) (u : Fin (4 ^ q))
    {Z : Finset (Site d)} (hZ : Z ⊆ Λ) (hZne : Z.Nonempty) (hZterm : I.term Z ≠ 0) (t : ℝ) :
    let c_lr : ℝ := ((r₀ + 1 : ℕ) : ℝ)⁻¹
    let v_lr : ℝ := 8 * J * ((2 * r₀ + 1) ^ d : ℝ) + 1
    let dZ : ℕ := Z.inf' hZne (fun z => l1Dist z x)
    let M := alphaConj (inducedHam I Λ) (Complex.I * (t : ℂ)) (onSitePauli hx u)
    opNorm (M * embedOp hZ (I.term Z) - embedOp hZ (I.term Z) * M) ≤
      2 * opNorm (I.term Z) * Real.exp (v_lr * |t| - c_lr * (dZ : ℝ)) := by
  -- Prove for `t ≥ 0` on arbitrary `I' : Interaction d q r₀ J`, then apply to `I` or `negInteraction I`!
  have hnonneg : ∀ (I' : Interaction d q r₀ J) (t' : ℝ), 0 ≤ t' →
      ∀ (Z' : Finset (Site d)) (hZ' : Z' ⊆ Λ) (hZ'ne : Z'.Nonempty), I'.term Z' ≠ 0 →
      let c_lr : ℝ := ((r₀ + 1 : ℕ) : ℝ)⁻¹
      let v_lr : ℝ := 8 * J * ((2 * r₀ + 1) ^ d : ℝ) + 1
      let dZ' : ℕ := Z'.inf' hZ'ne (fun z => l1Dist z x)
      let M' := alphaConj (inducedHam I' Λ) (Complex.I * (t' : ℂ)) (onSitePauli hx u)
      opNorm (M' * embedOp hZ' (I'.term Z') - embedOp hZ' (I'.term Z') * M') ≤
        2 * opNorm (I'.term Z') * Real.exp (v_lr * t' - c_lr * (dZ' : ℝ)) := by
    intro I' t' ht' Z₀ hZ₀ hZ₀ne hZ₀term c_lr v_lr
    have hc_pos : 0 < c_lr := inv_pos.mpr (by positivity)
    have hv_pos : 0 < v_lr := by have := I'.hJ; positivity
    let S : Finset (Finset (Site d)) := Λ.powerset.filter (fun Z' => Z'.Nonempty ∧ I'.term Z' ≠ 0)
    have hZ₀_mem : Z₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hZ₀, hZ₀ne, hZ₀term⟩
    have hSne : S.Nonempty := ⟨Z₀, hZ₀_mem⟩
    let dOf (Z' : Finset (Site d)) : ℕ :=
      if h : Z'.Nonempty then Z'.inf' h (fun z => l1Dist z x) else 0
    let Mf (s : ℝ) : Op d q Λ := alphaConj (inducedHam I' Λ) (Complex.I * (s : ℂ)) (onSitePauli hx u)
    let termVal (Z' : { Z' // Z' ∈ S }) (s : ℝ) : ℝ :=
      let hZ' : Z'.1 ⊆ Λ := Finset.mem_powerset.mp (Finset.mem_filter.mp Z'.2).1
      Real.exp (c_lr * (dOf Z'.1 : ℝ)) *
        opNorm (Mf s * embedOp hZ' (I'.term Z'.1) - embedOp hZ' (I'.term Z'.1) * Mf s) /
        opNorm (I'.term Z'.1)
    let g (s : ℝ) : ℝ := S.attach.sup' (Finset.attach_nonempty_iff.mpr hSne) (fun Z' => termVal Z' s)
    have hM_cont : Continuous Mf := by
      have hD' := inducedHam_isHermitian_21 I' Λ
      have hE1 : Continuous (fun s : ℝ => matExp ((Complex.I * (s : ℂ)) • inducedHam I' Λ)) :=
        continuous_iff_continuousAt.mpr fun s => (hasDerivAt_matExp_imag_51 hD' s).continuousAt
      have hE2 : Continuous (fun s : ℝ => matExp ((-(Complex.I * (s : ℂ))) • inducedHam I' Λ)) := by
        have hneg : (-(inducedHam I' Λ)).IsHermitian := by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hD'.eq]
        have hfun : (fun s : ℝ => matExp ((-(Complex.I * (s : ℂ))) • inducedHam I' Λ)) =
            fun s : ℝ => matExp ((Complex.I * (s : ℂ)) • (-(inducedHam I' Λ))) := funext fun s => by
          congr 1; simp [smul_neg, neg_smul]
        rw [hfun]
        exact continuous_iff_continuousAt.mpr fun s => (hasDerivAt_matExp_imag_51 hneg s).continuousAt
      exact (hE1.mul continuous_const).mul hE2
    have hg_cont : Continuous g := by
      have hsup_cont : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (hs : s.Nonempty)
          (f : ι → ℝ → ℝ), (∀ i ∈ s, Continuous (f i)) →
          Continuous (fun x => s.sup' hs (fun i => f i x)) := by
        intro ι _ s hs f hf
        induction s using Finset.induction_on with
        | empty => exact absurd hs Finset.not_nonempty_empty
        | insert a s ha ih =>
          by_cases hse : s.Nonempty
          · have heq : (fun x => (insert a s).sup' hs (fun i => f i x)) =
                fun x => max (f a x) (s.sup' hse (fun i => f i x)) := funext fun x =>
              Finset.sup'_insert hse (fun i => f i x)
            rw [heq]
            exact (hf a (Finset.mem_insert_self a s)).max
              (ih hse fun i hi => hf i (Finset.mem_insert_of_mem hi))
          · have hs_eq : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hse
            subst hs_eq
            simpa using hf a (Finset.mem_insert_self a _)
      refine hsup_cont _ (Finset.attach_nonempty_iff.mpr hSne) termVal fun Z' _ => ?_
      dsimp only [termVal]
      let X : Op d q Λ := embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z'.2).1) (I'.term Z'.1)
      let commX : Op d q Λ →L[ℂ] Op d q Λ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun A => A * X - X * A
            map_add' := fun a b => by simp only [Matrix.add_mul, Matrix.mul_add]; abel
            map_smul' := fun c a => by simp only [RingHom.id_apply, Matrix.smul_mul, Matrix.mul_smul, smul_sub] }
      exact (continuous_const.mul (continuous_norm.comp (commX.continuous.comp hM_cont))).div_const _
    have hg_nn : ∀ s : ℝ, 0 ≤ g s := fun s => by
      refine le_trans ?_ (Finset.le_sup' (f := fun Z' => termVal Z' s) (Finset.mem_attach S ⟨Z₀, hZ₀_mem⟩))
      dsimp only [termVal]
      exact div_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (norm_nonneg _)
    -- Show `g s ≤ 2 + v_lr * ∫_0^s g` for all `s ≥ 0`!
    have hg_int_ineq : ∀ s : ℝ, 0 ≤ s → g s ≤ 2 + v_lr * ∫ τ in (0 : ℝ)..s, g τ := by
      intro s hs
      refine Finset.sup'_le _ _ fun Z' _ => ?_
      have hZ'sub : Z'.1 ⊆ Λ := Finset.mem_powerset.mp (Finset.mem_filter.mp Z'.2).1
      have hZ'ne : Z'.1.Nonempty := (Finset.mem_filter.mp Z'.2).2.1
      have hZ'nz : I'.term Z'.1 ≠ 0 := (Finset.mem_filter.mp Z'.2).2.2
      have hnorm_pos : 0 < opNorm (I'.term Z'.1) := norm_pos_iff.mpr hZ'nz
      have hhk := hastings_koma_comm_integral I' Λ (onSitePauli hx u) hZ'sub (I'.term Z'.1) hs
      -- Initial term: `0` if `x ∉ Z'.1` (disjoint!), else `dOf Z'.1 = 0` and `≤ 2 * opNorm (I'.term Z'.1)`!
      have hinit : Real.exp (c_lr * (dOf Z'.1 : ℝ)) *
          opNorm (onSitePauli hx u * embedOp hZ'sub (I'.term Z'.1) -
            embedOp hZ'sub (I'.term Z'.1) * onSitePauli hx u) / opNorm (I'.term Z'.1) ≤ 2 := by
        obtain ⟨Pu, hPu_eq, hPu_op⟩ := onSitePauli_eq_embedOp_21 hx u
        by_cases hxZ : x ∈ Z'.1
        · have hd0 : dOf Z'.1 = 0 := by
            simp only [dOf, hZ'ne, ↓reduceDIte]
            exact Nat.eq_zero_of_le_zero ((Finset.inf'_le _ hxZ).trans_eq (by simp [l1Dist]))
          rw [hd0, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul, div_le_iff₀ hnorm_pos]
          have hu_op : ‖onSitePauli hx u‖ ≤ 1 := by
            change opNorm (onSitePauli hx u) ≤ 1
            rw [hPu_eq]; exact (opNorm_embedOp_le_21 _ _).trans hPu_op
          have hW_op : ‖embedOp hZ'sub (I'.term Z'.1)‖ ≤ opNorm (I'.term Z'.1) :=
            opNorm_embedOp_le_21 hZ'sub (I'.term Z'.1)
          have htri := (norm_sub_le (onSitePauli hx u * embedOp hZ'sub (I'.term Z'.1))
            (embedOp hZ'sub (I'.term Z'.1) * onSitePauli hx u)).trans
            (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
          change ‖onSitePauli hx u * embedOp hZ'sub (I'.term Z'.1) -
            embedOp hZ'sub (I'.term Z'.1) * onSitePauli hx u‖ ≤ 2 * opNorm (I'.term Z'.1)
          nlinarith only [htri, hu_op, hW_op, hnorm_pos, norm_nonneg (onSitePauli hx u)]
        · have hdisj : Disjoint ({x} : Finset (Site d)) Z'.1 := Finset.disjoint_singleton_left.mpr hxZ
          rw [hPu_eq, embedOp_comm_of_disjoint_21 (Finset.singleton_subset_iff.mpr hx) hZ'sub hdisj,
            sub_self, show opNorm (0 : Op d q Λ) = 0 from norm_zero, mul_zero, zero_div]
          norm_num
      -- Integral term: for each `Z''` meeting `Z'.1` with `I'.term Z'' ≠ 0`, `dOf Z'.1 ≤ dOf Z'' + r₀`!
      have hdiam_le : ∀ W' : Finset (Site d), I'.term W' ≠ 0 → diam W' ≤ r₀ := fun W' hW' =>
        not_lt.mp fun hlt => hW' (I'.term_range W' hlt)
      have hcard_Z' : Z'.1.card ≤ (2 * r₀ + 1) ^ d := by
        obtain ⟨w₀, hw₀⟩ := hZ'ne
        have hsub_ball : Z'.1 ⊆ ball Λ w₀ r₀ := fun z hz => by
          refine Finset.mem_filter.mpr ⟨hZ'sub hz, ?_⟩
          have hmem_prod : (w₀, z) ∈ Z'.1 ×ˢ Z'.1 := Finset.mem_product.mpr ⟨hw₀, hz⟩
          have h1 : l1Dist w₀ z ≤ diam Z'.1 :=
            Finset.le_sup (f := fun p : Site d × Site d => l1Dist p.1 p.2) hmem_prod
          exact h1.trans (hdiam_le Z'.1 hZ'nz)
        exact (Finset.card_le_card hsub_ball).trans (proof_core_lattice_and_coloring.2.2.1 d Λ w₀ r₀)
      let S_inc' := Λ.powerset.filter (fun W' => ¬ Disjoint W' Z'.1 ∧ I'.term W' ≠ 0)
      have hsum_inc_le : ∀ τ : ℝ,
          2 * Real.exp (c_lr * (dOf Z'.1 : ℝ)) *
            ∑ W' ∈ S_inc'.attach,
              opNorm (Mf τ * embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp W'.2).1) (I'.term W'.1) -
                embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp W'.2).1) (I'.term W'.1) * Mf τ) ≤
          v_lr * g τ := fun τ => by
        have hterm_le : ∀ W' ∈ S_inc'.attach,
            Real.exp (c_lr * (dOf Z'.1 : ℝ)) *
              opNorm (Mf τ * embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp W'.2).1) (I'.term W'.1) -
                embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp W'.2).1) (I'.term W'.1) * Mf τ) ≤
            Real.exp (c_lr * (r₀ : ℝ)) * opNorm (I'.term W'.1) * g τ := by
          intro W' _
          have hW'sub : W'.1 ⊆ Λ := Finset.mem_powerset.mp (Finset.mem_filter.mp W'.2).1
          have hW'nd : ¬ Disjoint W'.1 Z'.1 := (Finset.mem_filter.mp W'.2).2.1
          have hW'nz : I'.term W'.1 ≠ 0 := (Finset.mem_filter.mp W'.2).2.2
          have hW'ne : W'.1.Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            exact hW'nz (hempty ▸ I'.term_empty)
          have hW'_memS : W'.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hW'sub, hW'ne, hW'nz⟩
          -- `dOf Z'.1 ≤ dOf W'.1 + r₀`
          have hd_tri : dOf Z'.1 ≤ dOf W'.1 + r₀ := by
            simp only [dOf, hZ'ne, hW'ne, ↓reduceDIte]
            obtain ⟨w, hwW, hwZ⟩ := Finset.not_disjoint_iff.mp hW'nd
            obtain ⟨z₀, hz₀W, hz₀_eq⟩ := Finset.exists_mem_eq_inf' hW'ne (fun z => l1Dist z x)
            rw [hz₀_eq]
            have h1 : Z'.1.inf' hZ'ne (fun z => l1Dist z x) ≤ l1Dist w x := Finset.inf'_le _ hwZ
            have h2 : l1Dist w x ≤ l1Dist w z₀ + l1Dist z₀ x := by
              unfold l1Dist
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun k _ => ?_
              simpa [sub_add_sub_cancel] using Int.natAbs_add_le (w k - z₀ k) (z₀ k - x k)
            have h3 : l1Dist w z₀ ≤ r₀ := by
              have hmem : (w, z₀) ∈ W'.1 ×ˢ W'.1 := Finset.mem_product.mpr ⟨hwW, hz₀W⟩
              have hle' : l1Dist w z₀ ≤ diam W'.1 :=
                Finset.le_sup (f := fun p : Site d × Site d => l1Dist p.1 p.2) hmem
              exact hle'.trans (hdiam_le W'.1 hW'nz)
            omega
          have hle_sup : termVal ⟨W'.1, hW'_memS⟩ τ ≤ g τ :=
            Finset.le_sup' (f := fun U => termVal U τ) (Finset.mem_attach S ⟨W'.1, hW'_memS⟩)
          have hW'pos : 0 < opNorm (I'.term W'.1) := norm_pos_iff.mpr hW'nz
          have hcomm_le : Real.exp (c_lr * (dOf W'.1 : ℝ)) *
              opNorm (Mf τ * embedOp hW'sub (I'.term W'.1) - embedOp hW'sub (I'.term W'.1) * Mf τ) ≤
              opNorm (I'.term W'.1) * g τ := by
            dsimp only [termVal] at hle_sup
            rw [div_le_iff₀ hW'pos] at hle_sup
            linarith only [hle_sup]
          have hexp_split : Real.exp (c_lr * (dOf Z'.1 : ℝ)) ≤
              Real.exp (c_lr * (r₀ : ℝ)) * Real.exp (c_lr * (dOf W'.1 : ℝ)) := by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr (by
              have hcast : (dOf Z'.1 : ℝ) ≤ (dOf W'.1 : ℝ) + (r₀ : ℝ) := by exact_mod_cast hd_tri
              nlinarith only [hc_pos, hcast])
          calc Real.exp (c_lr * (dOf Z'.1 : ℝ)) * opNorm (Mf τ * embedOp hW'sub (I'.term W'.1) -
                  embedOp hW'sub (I'.term W'.1) * Mf τ)
              ≤ (Real.exp (c_lr * (r₀ : ℝ)) * Real.exp (c_lr * (dOf W'.1 : ℝ))) *
                  opNorm (Mf τ * embedOp hW'sub (I'.term W'.1) - embedOp hW'sub (I'.term W'.1) * Mf τ) :=
                mul_le_mul_of_nonneg_right hexp_split (norm_nonneg _)
            _ = Real.exp (c_lr * (r₀ : ℝ)) * (Real.exp (c_lr * (dOf W'.1 : ℝ)) *
                  opNorm (Mf τ * embedOp hW'sub (I'.term W'.1) - embedOp hW'sub (I'.term W'.1) * Mf τ)) := by ring
            _ ≤ Real.exp (c_lr * (r₀ : ℝ)) * (opNorm (I'.term W'.1) * g τ) :=
                mul_le_mul_of_nonneg_left hcomm_le (Real.exp_pos _).le
            _ = Real.exp (c_lr * (r₀ : ℝ)) * opNorm (I'.term W'.1) * g τ := by ring
        have hsum_op : ∑ W' ∈ S_inc'.attach, opNorm (I'.term W'.1) ≤ ((2 * r₀ + 1) ^ d : ℝ) * J := by
          have h1 : ∑ W' ∈ S_inc'.attach, opNorm (I'.term W'.1) = ∑ W' ∈ S_inc', opNorm (I'.term W') :=
            Finset.sum_attach S_inc' (fun W' => opNorm (I'.term W'))
          rw [h1]
          have h2 : S_inc' ⊆ Z'.1.biUnion (fun w => Λ.powerset.filter (fun W' => w ∈ W')) := fun W' hW' => by
            obtain ⟨w, hwW, hwZ⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hW').2.1
            exact Finset.mem_biUnion.mpr ⟨w, hwZ,
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hW').1, hwW⟩⟩
          have hbiu : ∀ (T : Finset (Site d)),
              ∑ W' ∈ T.biUnion (fun w => Λ.powerset.filter (fun W' => w ∈ W')), opNorm (I'.term W') ≤
                ∑ w ∈ T, ∑ W' ∈ Λ.powerset.filter (fun W' => w ∈ W'), opNorm (I'.term W') := fun T => by
            induction T using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.biUnion_insert, Finset.sum_insert ha]
              have hu : ∑ x ∈ (Λ.powerset.filter (fun W' => a ∈ W')) ∪
                    s.biUnion (fun w => Λ.powerset.filter (fun W' => w ∈ W')), opNorm (I'.term x) ≤
                  (∑ x ∈ Λ.powerset.filter (fun W' => a ∈ W'), opNorm (I'.term x)) +
                  (∑ x ∈ s.biUnion (fun w => Λ.powerset.filter (fun W' => w ∈ W')), opNorm (I'.term x)) := by
                have heq := Finset.sum_union_inter
                  (s₁ := Λ.powerset.filter (fun W' => a ∈ W'))
                  (s₂ := s.biUnion (fun w => Λ.powerset.filter (fun W' => w ∈ W')))
                  (f := fun W' => opNorm (I'.term W'))
                have hnn : 0 ≤ ∑ x ∈ (Λ.powerset.filter (fun W' => a ∈ W')) ∩
                    s.biUnion (fun w => Λ.powerset.filter (fun W' => w ∈ W')), opNorm (I'.term x) :=
                  Finset.sum_nonneg fun x _ => norm_nonneg (I'.term x)
                linarith only [heq, hnn]
              exact hu.trans (add_le_add le_rfl ih)
          calc ∑ W' ∈ S_inc', opNorm (I'.term W')
              ≤ ∑ W' ∈ Z'.1.biUnion (fun w => Λ.powerset.filter (fun W' => w ∈ W')), opNorm (I'.term W') :=
                Finset.sum_le_sum_of_subset_of_nonneg h2 fun _ _ _ => norm_nonneg _
            _ ≤ ∑ w ∈ Z'.1, ∑ W' ∈ Λ.powerset.filter (fun W' => w ∈ W'), opNorm (I'.term W') := hbiu Z'.1
            _ ≤ ∑ _w ∈ Z'.1, J := Finset.sum_le_sum fun w _ => I'.strength_bound Λ w
            _ = (Z'.1.card : ℝ) * J := by simp
            _ ≤ ((2 * r₀ + 1) ^ d : ℝ) * J := by
                have hcast : (Z'.1.card : ℝ) ≤ ((2 * r₀ + 1) ^ d : ℝ) := by exact_mod_cast hcard_Z'
                exact mul_le_mul_of_nonneg_right hcast I'.hJ
        have hexp_r₀ : Real.exp (c_lr * (r₀ : ℝ)) ≤ 4 := by
          have h1 : c_lr * (r₀ : ℝ) ≤ 1 := by
            dsimp only [c_lr]
            rw [inv_mul_le_iff₀ (by positivity : (0 : ℝ) < ((r₀ + 1 : ℕ) : ℝ))]
            push_cast; linarith
          have he1 : Real.exp 1 ≤ 4 := by
            have ha : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith only [Real.add_one_le_exp (-1 / 2 : ℝ)]
            have hb : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
            have hc : Real.exp (1 / 2) ≤ 2 := by nlinarith only [ha, hb, Real.exp_pos (1 / 2 : ℝ)]
            have hd : Real.exp 1 = Real.exp (1 / 2) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
            rw [hd]; nlinarith only [hc, Real.exp_pos (1 / 2 : ℝ)]
          exact (Real.exp_le_exp.mpr h1).trans he1
        calc 2 * Real.exp (c_lr * (dOf Z'.1 : ℝ)) *
              ∑ W' ∈ S_inc'.attach,
                opNorm (Mf τ * embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp W'.2).1) (I'.term W'.1) -
                  embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp W'.2).1) (I'.term W'.1) * Mf τ)
            = 2 * ∑ W' ∈ S_inc'.attach,
                (Real.exp (c_lr * (dOf Z'.1 : ℝ)) *
                  opNorm (Mf τ * embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp W'.2).1) (I'.term W'.1) -
                    embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp W'.2).1) (I'.term W'.1) * Mf τ)) := by
              rw [mul_assoc, Finset.mul_sum]
          _ ≤ 2 * ∑ W' ∈ S_inc'.attach, (Real.exp (c_lr * (r₀ : ℝ)) * opNorm (I'.term W'.1) * g τ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by norm_num)
          _ = 2 * Real.exp (c_lr * (r₀ : ℝ)) * (∑ W' ∈ S_inc'.attach, opNorm (I'.term W'.1)) * g τ := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
          _ ≤ (2 * 4 * (((2 * r₀ + 1) ^ d : ℝ) * J)) * g τ := by
              have hA : 2 * Real.exp (c_lr * (r₀ : ℝ)) * (∑ W' ∈ S_inc'.attach, opNorm (I'.term W'.1)) ≤
                  2 * 4 * (((2 * r₀ + 1) ^ d : ℝ) * J) :=
                mul_le_mul (by linarith only [hexp_r₀]) hsum_op (Finset.sum_nonneg fun _ _ => norm_nonneg _)
                  (by positivity)
              exact mul_le_mul_of_nonneg_right hA (hg_nn τ)
          _ ≤ v_lr * g τ := by
              refine mul_le_mul_of_nonneg_right ?_ (hg_nn τ)
              dsimp only [v_lr]; linarith
      -- Combine initial term + integral term in `termVal Z' s`
      dsimp only [termVal]
      have hscale : Real.exp (c_lr * (dOf Z'.1 : ℝ)) *
            opNorm (Mf s * embedOp hZ'sub (I'.term Z'.1) - embedOp hZ'sub (I'.term Z'.1) * Mf s) /
            opNorm (I'.term Z'.1) ≤
          Real.exp (c_lr * (dOf Z'.1 : ℝ)) *
            opNorm (onSitePauli hx u * embedOp hZ'sub (I'.term Z'.1) -
              embedOp hZ'sub (I'.term Z'.1) * onSitePauli hx u) / opNorm (I'.term Z'.1) +
          2 * Real.exp (c_lr * (dOf Z'.1 : ℝ)) * ∫ τ in (0 : ℝ)..s,
            ∑ W' ∈ S_inc'.attach,
              opNorm (Mf τ * embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp W'.2).1) (I'.term W'.1) -
                embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp W'.2).1) (I'.term W'.1) * Mf τ) := by
        have hmul := mul_le_mul_of_nonneg_left hhk (Real.exp_pos (c_lr * (dOf Z'.1 : ℝ))).le
        have hdiv := div_le_div_of_nonneg_right hmul hnorm_pos.le
        refine hdiv.trans_eq ?_
        field_simp [hnorm_pos.ne']; ring
      have hcont_lhs : Continuous (fun τ : ℝ => 2 * Real.exp (c_lr * (dOf Z'.1 : ℝ)) *
          ∑ W' ∈ S_inc'.attach,
            opNorm (Mf τ * embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp W'.2).1) (I'.term W'.1) -
              embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp W'.2).1) (I'.term W'.1) * Mf τ)) := by
        have hfX : ∀ X : Op d q Λ, Continuous (fun τ : ℝ => opNorm (Mf τ * X - X * Mf τ)) := fun X => by
          let commX : Op d q Λ →L[ℂ] Op d q Λ :=
            LinearMap.toContinuousLinearMap
              { toFun := fun A => A * X - X * A
                map_add' := fun a b => by simp only [Matrix.add_mul, Matrix.mul_add]; abel
                map_smul' := fun c a => by simp only [RingHom.id_apply, Matrix.smul_mul, Matrix.mul_smul, smul_sub] }
          exact continuous_norm.comp (commX.continuous.comp hM_cont)
        exact continuous_const.mul (continuous_finsetSum _ fun W' _ => hfX _)
      have hint_mono : 2 * Real.exp (c_lr * (dOf Z'.1 : ℝ)) * ∫ τ in (0 : ℝ)..s,
            ∑ W' ∈ S_inc'.attach,
              opNorm (Mf τ * embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp W'.2).1) (I'.term W'.1) -
                embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp W'.2).1) (I'.term W'.1) * Mf τ) ≤
          v_lr * ∫ τ in (0 : ℝ)..s, g τ := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on hs (hcont_lhs.intervalIntegrable 0 s)
          ((continuous_const.mul hg_cont).intervalIntegrable 0 s) fun τ _ => hsum_inc_le τ
      linarith only [hscale, hinit, hint_mono]
    -- Apply our 6-line Grönwall lemma!
    have hgron := gronwall_linear_51 hg_cont hv_pos hg_int_ineq t' ht'
    have hZ₀_le : termVal ⟨Z₀, hZ₀_mem⟩ t' ≤ g t' :=
      Finset.le_sup' (f := fun U => termVal U t') (Finset.mem_attach S ⟨Z₀, hZ₀_mem⟩)
    have hle := hZ₀_le.trans hgron
    dsimp only [termVal] at hle
    have hpos : 0 < opNorm (I'.term Z₀) := norm_pos_iff.mpr hZ₀term
    rw [div_le_iff₀ hpos] at hle
    let dval : ℕ := Z₀.inf' hZ₀ne (fun z => l1Dist z x)
    have hd_eq : dOf Z₀ = dval := by simp [dOf, hZ₀ne, dval]
    rw [hd_eq] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-(c_lr * (dval : ℝ)))).le
    have hL_cancel : Real.exp (-(c_lr * (dval : ℝ))) *
          (Real.exp (c_lr * (dval : ℝ)) *
            opNorm (Mf t' * embedOp hZ₀ (I'.term Z₀) - embedOp hZ₀ (I'.term Z₀) * Mf t')) =
        opNorm (Mf t' * embedOp hZ₀ (I'.term Z₀) - embedOp hZ₀ (I'.term Z₀) * Mf t') := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    have hR_eq : Real.exp (-(c_lr * (dval : ℝ))) *
          (2 * Real.exp (v_lr * t') * opNorm (I'.term Z₀)) =
        2 * opNorm (I'.term Z₀) * Real.exp (v_lr * t' - c_lr * (dval : ℝ)) := by
      rw [sub_eq_add_neg, Real.exp_add]; ring
    rw [hL_cancel, hR_eq] at hmul
    exact hmul
  -- Handle `t ≥ 0` via `I` and `t < 0` via `negInteraction I`!
  rcases le_total 0 t with ht | ht
  · simpa only [abs_of_nonneg ht] using hnonneg I t ht Z hZ hZne hZterm
  · have hZneg : (negInteraction I).term Z ≠ 0 := by simp [negInteraction, hZterm]
    have hneg := hnonneg (negInteraction I) (-t) (by linarith only [ht]) Z hZ hZne hZneg
    dsimp only at hneg ⊢
    have hrew : alphaConj (inducedHam (negInteraction I) Λ) (Complex.I * ((-t : ℝ) : ℂ)) (onSitePauli hx u) =
        alphaConj (inducedHam I Λ) (Complex.I * (t : ℂ)) (onSitePauli hx u) := by
      rw [inducedHam_negInteraction]
      unfold alphaConj; congr 2 <;> simp [smul_neg, neg_smul]
    have hneg_emb : embedOp hZ ((negInteraction I).term Z) = -(embedOp hZ (I.term Z)) := by
      ext a b; simp only [embedOp, negInteraction, Matrix.of_apply, Matrix.neg_apply]
      split_ifs <;> simp
    have hnorm_neg : opNorm ((negInteraction I).term Z) = opNorm (I.term Z) := by
      unfold opNorm; exact norm_neg _
    rw [hrew, hneg_emb, hnorm_neg] at hneg
    have hcomm_neg : opNorm (alphaConj (inducedHam I Λ) (Complex.I * (t : ℂ)) (onSitePauli hx u) *
          -(embedOp hZ (I.term Z)) - -(embedOp hZ (I.term Z)) *
          alphaConj (inducedHam I Λ) (Complex.I * (t : ℂ)) (onSitePauli hx u)) =
        opNorm (alphaConj (inducedHam I Λ) (Complex.I * (t : ℂ)) (onSitePauli hx u) *
          embedOp hZ (I.term Z) - embedOp hZ (I.term Z) *
          alphaConj (inducedHam I Λ) (Complex.I * (t : ℂ)) (onSitePauli hx u)) := by
      have h : ∀ A B : Op d q Λ, A * (-B) - (-B) * A = -(A * B - B * A) := fun A B => by
        simp [mul_neg, neg_mul]; abel
      rw [h]; unfold opNorm; exact norm_neg _
    rw [hcomm_neg] at hneg
    simpa only [abs_of_nonpos ht] using hneg

/-- Duhamel ball-cut bound for `alphaConj D (I * t) (onSitePauli hx u)` vs `D_R = inducedHam I (ball Λ x R)`. -/
lemma alphaConj_ball_cut_pure {d q r₀ : ℕ} {J : ℝ} :
    let c_lr : ℝ := ((r₀ + 1 : ℕ) : ℝ)⁻¹ / 2
    let v_lr : ℝ := 8 * max J 0 * ((2 * r₀ + 1) ^ d : ℝ) + 1
    ∃ C_bc : ℝ, 0 < C_bc ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)) {x : Site d} (hx : x ∈ Λ)
        (u : Fin (4 ^ q)) (R : ℕ) (t : ℝ),
        let D := inducedHam I Λ
        let DR := embedOp (Finset.filter_subset _ _) (inducedHam I (ball Λ x R))
        opNorm (alphaConj D (Complex.I * (t : ℂ)) (onSitePauli hx u) -
          alphaConj DR (Complex.I * (t : ℂ)) (onSitePauli hx u)) ≤
          C_bc * Real.exp (v_lr * |t| - c_lr * (R : ℝ)) := by
  intro c_lr v_lr
  have hc_pos : 0 < c_lr := by dsimp only [c_lr]; positivity
  have hv_pos : 0 < v_lr := by dsimp only [v_lr]; positivity
  obtain ⟨S_lat, hS_lat_pos, hS_lat⟩ := proof_core_lattice_and_coloring.2.2.2.2.2 d
  -- Elementary bound: `∀ u ≥ 0, (1 + u)^(d + 2) * exp(-c_lr * u) ≤ C_poly`
  -- Wait: for `a = c_lr > 0` and `k = d + 2`, `(1 + u)^k * exp(-c_lr * u) ≤ (k / c_lr)^k * exp(c_lr) * exp(0)`?
  -- Even simpler: `exp(c_lr * u / k) ≥ c_lr * u / k`, so `(c_lr * u / k)^k ≤ exp(c_lr * u)`,
  -- and `(1 + u)^k ≤ 2^k (1 + u^k) ≤ 2^k (1 + (k / c_lr)^k) * exp(c_lr * u)`!
  let k : ℕ := d + 2
  let C_poly : ℝ := (2 : ℝ) ^ k * (1 + ((k : ℝ) / c_lr) ^ k)
  have hC_poly_pos : 0 < C_poly := by positivity
  have hpoly_le : ∀ u : ℝ, 0 ≤ u →
      Real.exp (-c_lr * u) ≤ C_poly * (1 + u) ^ (-(k : ℝ)) := fun u hu => by
    have h1u_pos : 0 < 1 + u := by linarith only [hu]
    rw [Real.rpow_neg h1u_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos h1u_pos _)]
    have h1u_nat : (1 + u) ^ (k : ℝ) = (1 + u) ^ k := Real.rpow_natCast (1 + u) k
    rw [h1u_nat]
    have hexp_u : (c_lr * u / (k : ℝ)) ^ k ≤ Real.exp (c_lr * u) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hlin : c_lr * u / (k : ℝ) ≤ Real.exp (c_lr * u / (k : ℝ)) := by
        linarith only [Real.add_one_le_exp (c_lr * u / (k : ℝ))]
      have hpow := pow_le_pow_left₀ (by positivity) hlin k
      rw [← Real.exp_nat_mul] at hpow
      have hcancel : (k : ℝ) * (c_lr * u / (k : ℝ)) = c_lr * u := mul_div_cancel₀ _ hk_pos.ne'
      rwa [hcancel] at hpow
    have huk : u ^ k ≤ ((k : ℝ) / c_lr) ^ k * Real.exp (c_lr * u) := by
      have hfac : u ^ k = ((k : ℝ) / c_lr) ^ k * (c_lr * u / (k : ℝ)) ^ k := by
        rw [← mul_pow]; congr 1; field_simp [hc_pos.ne', (show (k : ℝ) ≠ 0 by positivity)]
      rw [hfac]
      exact mul_le_mul_of_nonneg_left hexp_u (by positivity)
    have h1u_k : (1 + u) ^ k ≤ (2 : ℝ) ^ k * (1 + u ^ k) := by
      rcases le_total 1 u with h1u | hu1
      · have h2u : 1 + u ≤ 2 * u := by linarith only [h1u]
        have hpow := pow_le_pow_left₀ (by positivity) h2u k
        rw [mul_pow] at hpow
        have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
        nlinarith only [hpow, h2nn]
      · have h2 : 1 + u ≤ 2 := by linarith only [hu1]
        have hpow := pow_le_pow_left₀ (by positivity) h2 k
        have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
        have hunn : 0 ≤ u ^ k := by positivity
        nlinarith only [hpow, h2nn, hunn]
    have h1_le_exp : (1 : ℝ) ≤ Real.exp (c_lr * u) := Real.one_le_exp (by positivity)
    have hcomb : (1 + u) ^ k ≤ C_poly * Real.exp (c_lr * u) := by
      dsimp only [C_poly]
      have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
      have hmid : 1 + u ^ k ≤ (1 + ((k : ℝ) / c_lr) ^ k) * Real.exp (c_lr * u) := by
        nlinarith only [h1_le_exp, huk]
      exact h1u_k.trans (by nlinarith only [hmid, h2nn])
    have hmul := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos (-c_lr * u)).le
    have hcancel : Real.exp (-c_lr * u) * (C_poly * Real.exp (c_lr * u)) = C_poly := by
      calc _ = C_poly * (Real.exp (-c_lr * u) * Real.exp (c_lr * u)) := by ring
        _ = _ := by rw [← Real.exp_add]; simp
    rwa [hcancel] at hmul
  let C_bc : ℝ := 2 * (max J 0) * C_poly * S_lat * Real.exp (c_lr * (r₀ : ℝ)) / v_lr + 1
  refine ⟨C_bc, by positivity, ?_⟩
  intro I Λ x hx u R t D DR
  have hJp : max J 0 = J := max_eq_left I.hJ
  have hv_eq : 8 * J * ((2 * r₀ + 1) ^ d : ℝ) + 1 = v_lr := by simp [v_lr, hJp]
  have hD : D.IsHermitian := inducedHam_isHermitian_21 I Λ
  have hDR : DR.IsHermitian := by
    have hemb_herm : ∀ {S : Finset (Site d)} (hS : S ⊆ Λ) {A : Op d q S},
        A.IsHermitian → (embedOp hS A).IsHermitian := by
      intro S hS A hA
      change (embedOp hS A)ᴴ = embedOp hS A
      ext a b; simp only [Matrix.conjTranspose_apply, embedOp, Matrix.of_apply]
      by_cases h1 : ∀ i : Λ, i.1 ∉ S → b i = a i
      · have h2 : ∀ i : Λ, i.1 ∉ S → a i = b i := fun i hi => (h1 i hi).symm
        rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn), ite_eq_left_iff.mpr (fun hn => absurd h2 hn)]
        exact congr_fun (congr_fun hA.eq _) _
      · have h2 : ¬ (∀ i : Λ, i.1 ∉ S → a i = b i) := fun h => h1 fun i hi => (h i hi).symm
        rw [ite_eq_right_iff.mpr (fun h => absurd h h1), ite_eq_right_iff.mpr (fun h => absurd h h2), star_zero]
    exact hemb_herm _ (inducedHam_isHermitian_21 I (ball Λ x R))
  -- Duhamel formula: `Φ(s) = alphaConj DR (I * (t - s)) (alphaConj D (I * s) u)`
  let M (s : ℝ) : Op d q Λ := alphaConj D (Complex.I * (s : ℂ)) (onSitePauli hx u)
  let K : Op d q Λ := D - DR
  let Φ (s : ℝ) : Op d q Λ :=
    alphaConj DR (Complex.I * ((t - s : ℝ) : ℂ)) (M s)
  let Φ' (s : ℝ) : Op d q Λ :=
    alphaConj DR (Complex.I * ((t - s : ℝ) : ℂ)) (Complex.I • adMat K (M s))
  -- Rewrite `Φ(s) = alphaConj DR (I * t) (alphaConj (-DR) (I * s) (M s))` to differentiate cleanly!
  have hΦ_eq : ∀ s : ℝ, Φ s =
      alphaConj DR (Complex.I * (t : ℂ)) (alphaConj (-DR) (Complex.I * (s : ℂ)) (M s)) := fun s => by
    dsimp only [Φ]
    have h1 : alphaConj (-DR) (Complex.I * (s : ℂ)) (M s) = alphaConj DR (-(Complex.I * (s : ℂ))) (M s) := by
      unfold alphaConj; congr 2 <;> simp [smul_neg, neg_smul]
    rw [h1, alphaConj_add hDR]
    congr 1; push_cast; ring
  have hΦ'_eq : ∀ s : ℝ, Φ' s =
      alphaConj DR (Complex.I * (t : ℂ))
        (alphaConj (-DR) (Complex.I * (s : ℂ)) (Complex.I • adMat K (M s))) := fun s => by
    dsimp only [Φ']
    have h1 : alphaConj (-DR) (Complex.I * (s : ℂ)) (Complex.I • adMat K (M s)) =
        alphaConj DR (-(Complex.I * (s : ℂ))) (Complex.I • adMat K (M s)) := by
      unfold alphaConj; congr 2 <;> simp [smul_neg, neg_smul]
    rw [h1, alphaConj_add hDR]
    congr 1; push_cast; ring
  have hnegDR : (-DR).IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hDR.eq]
  have hM_deriv : ∀ s : ℝ, HasMatDerivAt M (Complex.I • adMat D (M s)) s := fun s => by
    have h1 := hasDerivAt_alphaConj_imag_comp_51 hD (hasDerivAt_const s (onSitePauli hx u))
    rw [add_zero] at h1
    have hDc : ∀ z : ℂ, D * matExp (z • D) = matExp (z • D) * D := comm_matExp_smul_51 hD
    have hcomm : alphaConj D (Complex.I * (s : ℂ)) (Complex.I • adMat D (onSitePauli hx u)) =
        Complex.I • adMat D (M s) := by
      dsimp only [M]; unfold alphaConj adMat
      rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1
      simp only [Matrix.mul_sub, Matrix.sub_mul]
      congr 1
      · calc matExp ((Complex.I * (s : ℂ)) • D) * (D * onSitePauli hx u) * matExp ((-(Complex.I * (s : ℂ))) • D)
            = (matExp ((Complex.I * (s : ℂ)) • D) * D) * onSitePauli hx u * matExp ((-(Complex.I * (s : ℂ))) • D) := by
                simp only [Matrix.mul_assoc]
          _ = (D * matExp ((Complex.I * (s : ℂ)) • D)) * onSitePauli hx u * matExp ((-(Complex.I * (s : ℂ))) • D) := by
                rw [← hDc]
          _ = D * (matExp ((Complex.I * (s : ℂ)) • D) * onSitePauli hx u * matExp ((-(Complex.I * (s : ℂ))) • D)) := by
                simp only [Matrix.mul_assoc]
      · calc matExp ((Complex.I * (s : ℂ)) • D) * (onSitePauli hx u * D) * matExp ((-(Complex.I * (s : ℂ))) • D)
            = matExp ((Complex.I * (s : ℂ)) • D) * onSitePauli hx u * (D * matExp ((-(Complex.I * (s : ℂ))) • D)) := by
                simp only [Matrix.mul_assoc]
          _ = matExp ((Complex.I * (s : ℂ)) • D) * onSitePauli hx u * (matExp ((-(Complex.I * (s : ℂ))) • D) * D) := by
                rw [hDc]
          _ = (matExp ((Complex.I * (s : ℂ)) • D) * onSitePauli hx u * matExp ((-(Complex.I * (s : ℂ))) • D)) * D := by
                simp only [Matrix.mul_assoc]
    rwa [hcomm] at h1
  let conjT : Op d q Λ →L[ℝ] Op d q Λ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A => alphaConj DR (Complex.I * (t : ℂ)) A
        map_add' := fun A B => by unfold alphaConj; simp only [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun r A => by
          simp only [RingHom.id_apply]
          unfold alphaConj
          change matExp ((Complex.I * (t : ℂ)) • DR) * ((r : ℂ) • A) * matExp ((-(Complex.I * (t : ℂ))) • DR) =
            (r : ℂ) • (matExp ((Complex.I * (t : ℂ)) • DR) * A * matExp ((-(Complex.I * (t : ℂ))) • DR))
          simp }
  have hΦ_deriv : ∀ s : ℝ, HasMatDerivAt Φ (Φ' s) s := fun s => by
    have h1 := conjT.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_alphaConj_imag_comp_51 hnegDR (hM_deriv s))
    have hfun : conjT ∘ (fun r : ℝ => alphaConj (-DR) (Complex.I * (r : ℂ)) (M r)) = Φ :=
      funext fun r => (hΦ_eq r).symm
    rw [hfun] at h1
    convert h1 using 1
    rw [hΦ'_eq s]
    dsimp only [conjT, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    congr 2
    rw [← smul_add]; congr 1
    dsimp only [K, adMat]
    simp only [neg_mul, mul_neg, Matrix.sub_mul, Matrix.mul_sub]; abel
  have hΦ'_cont : Continuous Φ' := by
    have hM_cont : Continuous M := continuous_iff_continuousAt.mpr fun s => (hM_deriv s).continuousAt
    have hE1 : Continuous (fun s : ℝ => matExp ((Complex.I * (s : ℂ)) • (-DR))) :=
      continuous_iff_continuousAt.mpr fun s => (hasDerivAt_matExp_imag_51 hnegDR s).continuousAt
    have hE2 : Continuous (fun s : ℝ => matExp ((-(Complex.I * (s : ℂ))) • (-DR))) := by
      have hfun : (fun s : ℝ => matExp ((-(Complex.I * (s : ℂ))) • (-DR))) =
          fun s : ℝ => matExp ((Complex.I * (s : ℂ)) • DR) := funext fun s => by
        congr 1; simp [smul_neg, neg_smul]
      rw [hfun]
      exact continuous_iff_continuousAt.mpr fun s => (hasDerivAt_matExp_imag_51 hDR s).continuousAt
    let adK : Op d q Λ →L[ℂ] Op d q Λ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun A => Complex.I • (K * A - A * K)
          map_add' := fun a b => by
            rw [← smul_add]; congr 1; simp only [Matrix.mul_add, Matrix.add_mul]; abel
          map_smul' := fun c a => by
            simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul, mul_comm c] }
    have hfun : Φ' = fun s : ℝ => conjT (alphaConj (-DR) (Complex.I * (s : ℂ)) (adK (M s))) :=
      funext hΦ'_eq
    rw [hfun]
    exact conjT.continuous.comp ((hE1.mul (adK.continuous.comp hM_cont)).mul hE2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hΦ_deriv s) (hΦ'_cont.intervalIntegrable 0 t)
  have hΦt : Φ t = alphaConj D (Complex.I * (t : ℂ)) (onSitePauli hx u) := by
    simp [Φ, M, alphaConj_zero hDR]
  have hΦ0 : Φ 0 = alphaConj DR (Complex.I * (t : ℂ)) (onSitePauli hx u) := by
    simp [Φ, M, alphaConj_zero hD]
  rw [← hΦt, ← hΦ0, ← hftc]
  -- Pointwise bound on `opNorm (Φ' s)` via `hamiltonian_lr_comm_pure`!
  let S_ext : Finset (Finset (Site d)) :=
    Λ.powerset.filter (fun Z => ¬ (Z ⊆ ball Λ x R) ∧ I.term Z ≠ 0)
  have hK_eq : K = ∑ Z ∈ S_ext.attach,
      embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1) := by
    have hball_sub : ball Λ x R ⊆ Λ := Finset.filter_subset _ _
    have hemb_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Op d q (ball Λ x R)),
        embedOp hball_sub (∑ i ∈ s, f i) = ∑ i ∈ s, embedOp hball_sub (f i) := fun s f => by
      ext a b; simp only [embedOp, Matrix.of_apply, Matrix.sum_apply]
      split_ifs <;> simp
    let fZ (Z : Finset (Site d)) : Op d q Λ :=
      if h : Z ∈ Λ.powerset then embedOp (Finset.mem_powerset.mp h) (I.term Z) else 0
    have hD_fZ : D = ∑ Z ∈ Λ.powerset, fZ Z := by
      unfold D inducedHam
      rw [← Finset.sum_attach (s := Λ.powerset) (f := fZ)]
      refine Finset.sum_congr rfl fun Z _ => by simp only [fZ, Z.2, ↓reduceDIte]
    have hDR_fZ : DR = ∑ Z ∈ (ball Λ x R).powerset, fZ Z := by
      dsimp only [DR]; unfold inducedHam
      change embedOp hball_sub (∑ Z ∈ (ball Λ x R).powerset.attach,
        embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1)) = _
      rw [hemb_sum, ← Finset.sum_attach (s := (ball Λ x R).powerset) (f := fZ)]
      refine Finset.sum_congr rfl fun Z _ => ?_
      have hZ_sub : Z.1 ⊆ Λ := (Finset.mem_powerset.mp Z.2).trans hball_sub
      simp only [fZ, Finset.mem_powerset.mpr hZ_sub, ↓reduceDIte]
      exact embedOp_trans_21 (Finset.mem_powerset.mp Z.2) hball_sub (I.term Z.1)
    have hsub_pow : (ball Λ x R).powerset ⊆ Λ.powerset := Finset.powerset_mono.mpr hball_sub
    have hSext_sub : S_ext ⊆ Λ.powerset \ (ball Λ x R).powerset := fun Z hZ => by
      simp only [S_ext, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_powerset] at hZ ⊢
      exact ⟨hZ.1, hZ.2.1⟩
    dsimp only [K]
    rw [hD_fZ, hDR_fZ, ← Finset.sum_sdiff_eq_sub hsub_pow]
    symm
    calc ∑ Z ∈ S_ext.attach, embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1)
        = ∑ Z ∈ S_ext.attach, fZ Z.1 := Finset.sum_congr rfl fun Z _ => by
            simp only [fZ, (Finset.mem_filter.mp Z.2).1, ↓reduceDIte]
      _ = ∑ Z ∈ S_ext, fZ Z := Finset.sum_attach S_ext fZ
      _ = ∑ Z ∈ Λ.powerset \ (ball Λ x R).powerset, fZ Z := by
          refine Finset.sum_subset hSext_sub fun Z hZ hnot => ?_
          have hmem : Z ∈ Λ.powerset := (Finset.mem_sdiff.mp hZ).1
          have hnball : ¬ (Z ⊆ ball Λ x R) := by
            have := (Finset.mem_sdiff.mp hZ).2; rwa [Finset.mem_powerset] at this
          have hZ0 : I.term Z = 0 := by
            by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hmem, hnball, hne⟩)
          simp only [fZ, hmem, ↓reduceDIte, hZ0]
          ext a b; simp [embedOp]
  -- Bound `opNorm (Φ' s) ≤ 2 * J * C_poly * S_lat * exp(c_lr * r₀) * exp(v_lr * |s| - c_lr * R)`
  have hΦ'_bd : ∀ s : ℝ, opNorm (Φ' s) ≤
      (2 * J * C_poly * S_lat * Real.exp (c_lr * (r₀ : ℝ))) *
        Real.exp (v_lr * |s| - c_lr * (R : ℝ)) := fun s => by
    dsimp only [Φ']
    rw [opNorm_alphaConj_imag hDR (t - s)]
    unfold opNorm; rw [norm_smul, Complex.norm_I, one_mul]
    have had_sum : adMat K (M s) = ∑ Z ∈ S_ext.attach,
        -(M s * embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1) -
          embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1) * M s) := by
      dsimp only [adMat]; rw [hK_eq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun Z _ => by abel
    rw [had_sum]
    have hsum_le : ‖∑ Z ∈ S_ext.attach,
          -(M s * embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1) -
            embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1) * M s)‖ ≤
        ∑ Z ∈ S_ext,
          2 * opNorm (I.term Z) *
            Real.exp (v_lr * |s| - 2 * c_lr *
              (if h : Z.Nonempty then ((Z.inf' h (fun z => l1Dist z x) : ℕ) : ℝ) else 0)) := by
      refine (norm_sum_le _ _).trans ?_
      rw [← Finset.sum_attach (s := S_ext)]
      refine Finset.sum_le_sum fun Z _ => ?_
      rw [norm_neg]
      have hZsub : Z.1 ⊆ Λ := Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1
      have hZnz : I.term Z.1 ≠ 0 := (Finset.mem_filter.mp Z.2).2.2
      have hZne : Z.1.Nonempty := by
        by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
        exact hZnz (hempty ▸ I.term_empty)
      simp only [hZne, ↓reduceDIte]
      have hlr := hamiltonian_lr_comm_pure I Λ hx u hZsub hZne hZnz s
      rw [hv_eq] at hlr
      have h2c : 2 * c_lr = ((r₀ + 1 : ℕ) : ℝ)⁻¹ := by dsimp only [c_lr]; ring
      rwa [h2c]
    refine hsum_le.trans ?_
    -- For every `Z ∈ S_ext`, its min-distance `dZ` satisfies `dZ + r₀ ≥ R`, AND `Z` contains a site `z₀` with `l1Dist z₀ x = dZ`!
    have hpt_Z : ∀ Z ∈ S_ext,
        2 * opNorm (I.term Z) *
          Real.exp (v_lr * |s| - 2 * c_lr *
            (if h : Z.Nonempty then ((Z.inf' h (fun z => l1Dist z x) : ℕ) : ℝ) else 0)) ≤
        2 * Real.exp (c_lr * (r₀ : ℝ)) * Real.exp (v_lr * |s| - c_lr * (R : ℝ)) * C_poly *
          (∑ z ∈ Z, (1 + (l1Dist z x : ℝ)) ^ (-(k : ℝ)) * opNorm (I.term Z)) := by
      intro Z hZ
      have hZsub : Z ⊆ Λ := Finset.mem_powerset.mp (Finset.mem_filter.mp hZ).1
      have hZnball : ¬ (Z ⊆ ball Λ x R) := (Finset.mem_filter.mp hZ).2.1
      have hZnz : I.term Z ≠ 0 := (Finset.mem_filter.mp hZ).2.2
      have hZne : Z.Nonempty := by
        by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
        exact hZnz (hempty ▸ I.term_empty)
      simp only [hZne, ↓reduceDIte]
      obtain ⟨z₀, hz₀Z, hz₀_eq⟩ := Finset.exists_mem_eq_inf' hZne (fun z => l1Dist z x)
      rw [hz₀_eq]
      -- Show `R ≤ l1Dist z₀ x + r₀`
      have hR_le : R ≤ l1Dist z₀ x + r₀ := by
        have hex : ∃ w ∈ Z, w ∉ ball Λ x R := by
          by_contra hall; push Not at hall; exact hZnball hall
        rcases hex with ⟨w, hwZ, hwnb⟩
        have hw_gt : R < l1Dist w x := by
          simp only [ball, Finset.mem_filter, hZsub hwZ, true_and, not_le] at hwnb
          have hsym : l1Dist x w = l1Dist w x := by
            unfold l1Dist; exact Finset.sum_congr rfl fun m _ => by rw [← Int.natAbs_neg]; congr 1; ring
          omega
        have hdiam : diam Z ≤ r₀ := not_lt.mp fun hlt => hZnz (I.term_range Z hlt)
        have hmem_p : (w, z₀) ∈ Z ×ˢ Z := Finset.mem_product.mpr ⟨hwZ, hz₀Z⟩
        have hwz : l1Dist w z₀ ≤ r₀ :=
          (Finset.le_sup (f := fun p : Site d × Site d => l1Dist p.1 p.2) hmem_p).trans hdiam
        have htri : l1Dist w x ≤ l1Dist w z₀ + l1Dist z₀ x := by
          unfold l1Dist; rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun m _ => ?_
          simpa [sub_add_sub_cancel] using Int.natAbs_add_le (w m - z₀ m) (z₀ m - x m)
        omega
      have hexp_split : Real.exp (v_lr * |s| - 2 * c_lr * (l1Dist z₀ x : ℝ)) ≤
          Real.exp (c_lr * (r₀ : ℝ)) * Real.exp (v_lr * |s| - c_lr * (R : ℝ)) *
            Real.exp (-c_lr * (l1Dist z₀ x : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by
          have hcast : (R : ℝ) ≤ (l1Dist z₀ x : ℝ) + (r₀ : ℝ) := by exact_mod_cast hR_le
          nlinarith only [hc_pos, hcast])
      have hpoly := hpoly_le (l1Dist z₀ x : ℝ) (Nat.cast_nonneg _)
      have hsingle : (1 + (l1Dist z₀ x : ℝ)) ^ (-(k : ℝ)) * opNorm (I.term Z) ≤
          ∑ z ∈ Z, (1 + (l1Dist z x : ℝ)) ^ (-(k : ℝ)) * opNorm (I.term Z) :=
        Finset.single_le_sum (f := fun z => (1 + (l1Dist z x : ℝ)) ^ (-(k : ℝ)) * opNorm (I.term Z))
          (fun z _ => mul_nonneg (Real.rpow_nonneg (by positivity) _) (norm_nonneg _)) hz₀Z
      calc 2 * opNorm (I.term Z) * Real.exp (v_lr * |s| - 2 * c_lr * (l1Dist z₀ x : ℝ))
          ≤ 2 * opNorm (I.term Z) * (Real.exp (c_lr * (r₀ : ℝ)) * Real.exp (v_lr * |s| - c_lr * (R : ℝ)) *
              Real.exp (-c_lr * (l1Dist z₀ x : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_split (mul_nonneg (by norm_num) (norm_nonneg _))
        _ ≤ 2 * opNorm (I.term Z) * (Real.exp (c_lr * (r₀ : ℝ)) * Real.exp (v_lr * |s| - c_lr * (R : ℝ)) *
              (C_poly * (1 + (l1Dist z₀ x : ℝ)) ^ (-(k : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpoly (by positivity))
              (mul_nonneg (by norm_num) (norm_nonneg _))
        _ = 2 * Real.exp (c_lr * (r₀ : ℝ)) * Real.exp (v_lr * |s| - c_lr * (R : ℝ)) * C_poly *
              ((1 + (l1Dist z₀ x : ℝ)) ^ (-(k : ℝ)) * opNorm (I.term Z)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsingle (by positivity)
    refine (Finset.sum_le_sum hpt_Z).trans ?_
    rw [← Finset.mul_sum]
    have hswap : ∑ Z ∈ S_ext, ∑ z ∈ Z, (1 + (l1Dist z x : ℝ)) ^ (-(k : ℝ)) * opNorm (I.term Z) ≤
        J * S_lat := by
      have h1 : ∑ Z ∈ S_ext, ∑ z ∈ Z, (1 + (l1Dist z x : ℝ)) ^ (-(k : ℝ)) * opNorm (I.term Z) ≤
          ∑ Z ∈ Λ.powerset, ∑ z ∈ Z, (1 + (l1Dist z x : ℝ)) ^ (-(k : ℝ)) * opNorm (I.term Z) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (norm_nonneg _)
      have h2 : ∑ Z ∈ Λ.powerset, ∑ z ∈ Z, (1 + (l1Dist z x : ℝ)) ^ (-(k : ℝ)) * opNorm (I.term Z) =
          ∑ z ∈ Λ, (1 + (l1Dist z x : ℝ)) ^ (-(k : ℝ)) *
            (∑ Z ∈ Λ.powerset.filter (fun Z => z ∈ Z), opNorm (I.term Z)) := by
        calc ∑ Z ∈ Λ.powerset, ∑ z ∈ Z, (1 + (l1Dist z x : ℝ)) ^ (-(k : ℝ)) * opNorm (I.term Z)
            = ∑ Z ∈ Λ.powerset, ∑ z ∈ Λ,
                if z ∈ Z then (1 + (l1Dist z x : ℝ)) ^ (-(k : ℝ)) * opNorm (I.term Z) else 0 := by
              refine Finset.sum_congr rfl fun Z hZ => ?_
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hZ)]
          _ = ∑ z ∈ Λ, ∑ Z ∈ Λ.powerset,
                if z ∈ Z then (1 + (l1Dist z x : ℝ)) ^ (-(k : ℝ)) * opNorm (I.term Z) else 0 :=
              Finset.sum_comm
          _ = ∑ z ∈ Λ, (1 + (l1Dist z x : ℝ)) ^ (-(k : ℝ)) *
                ∑ Z ∈ Λ.powerset.filter (fun Z => z ∈ Z), opNorm (I.term Z) := by
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [← Finset.sum_filter, ← Finset.mul_sum]
      calc _ ≤ ∑ z ∈ Λ, (1 + (l1Dist z x : ℝ)) ^ (-(k : ℝ)) *
              (∑ Z ∈ Λ.powerset.filter (fun Z => z ∈ Z), opNorm (I.term Z)) := h1.trans_eq h2
        _ ≤ ∑ z ∈ Λ, (1 + (l1Dist z x : ℝ)) ^ (-(k : ℝ)) * J :=
            Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (I.strength_bound Λ z) (by positivity)
        _ = J * ∑ z ∈ Λ, (1 + (l1Dist z x : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) := by
            rw [← Finset.sum_mul, mul_comm]
        _ ≤ J * S_lat := mul_le_mul_of_nonneg_left (hS_lat Λ x) I.hJ
    calc 2 * Real.exp (c_lr * (r₀ : ℝ)) * Real.exp (v_lr * |s| - c_lr * (R : ℝ)) * C_poly *
          ∑ Z ∈ S_ext, ∑ z ∈ Z, (1 + (l1Dist z x : ℝ)) ^ (-(k : ℝ)) * opNorm (I.term Z)
        ≤ 2 * Real.exp (c_lr * (r₀ : ℝ)) * Real.exp (v_lr * |s| - c_lr * (R : ℝ)) * C_poly * (J * S_lat) :=
          mul_le_mul_of_nonneg_left hswap (by positivity)
      _ = _ := by ring
  -- Integrate `Φ'` over `[0, t]` (handling `0 ≤ t` and `t ≤ 0`)!
  let A_c : ℝ := 2 * J * C_poly * S_lat * Real.exp (c_lr * (r₀ : ℝ))
  have hAc_nn : 0 ≤ A_c := by have := I.hJ; positivity
  have hint_exp : ∀ T : ℝ, 0 ≤ T →
      ∫ s in (0 : ℝ)..T, A_c * Real.exp (v_lr * s - c_lr * (R : ℝ)) ≤
        (A_c / v_lr) * Real.exp (v_lr * T - c_lr * (R : ℝ)) := fun T hT => by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun r : ℝ => (A_c / v_lr) * Real.exp (v_lr * r - c_lr * (R : ℝ)))
          (A_c * Real.exp (v_lr * s - c_lr * (R : ℝ))) s := fun s _ => by
      have h1 : HasDerivAt (fun r : ℝ => v_lr * r - c_lr * (R : ℝ)) v_lr s := by
        simpa using ((hasDerivAt_id s).const_mul v_lr).sub_const (c_lr * (R : ℝ))
      have h2 := h1.exp.const_mul (A_c / v_lr)
      convert h2 using 1; field_simp [hv_pos.ne']
    have hcont : Continuous (fun r : ℝ => A_c * Real.exp (v_lr * r - c_lr * (R : ℝ))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 T)]
    have hsub_nn : 0 ≤ (A_c / v_lr) * Real.exp (v_lr * 0 - c_lr * (R : ℝ)) := by positivity
    linarith only [hsub_nn]
  have hAc_le : A_c / v_lr ≤ C_bc := by
    dsimp only [A_c, C_bc]; rw [hJp]; linarith
  change ‖∫ s in (0 : ℝ)..t, Φ' s‖ ≤ _
  rcases le_total 0 t with ht | ht
  · refine (intervalIntegral.norm_integral_le_of_norm_le (a := 0) (b := t) ht
      (Filter.Eventually.of_forall fun s hs => by
        have h := hΦ'_bd s; rwa [abs_of_nonneg (le_of_lt hs.1)] at h)
      ((by fun_prop : Continuous (fun s : ℝ => A_c * Real.exp (v_lr * s - c_lr * (R : ℝ)))).intervalIntegrable 0 t)).trans ?_
    refine (hint_exp t ht).trans ?_
    rw [abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_right hAc_le (Real.exp_pos _).le
  · rw [intervalIntegral.integral_symm, norm_neg]
    refine (intervalIntegral.norm_integral_le_of_norm_le (a := t) (b := 0) ht
      (Filter.Eventually.of_forall fun s hs => by
        have h := hΦ'_bd s; rwa [abs_of_nonpos hs.2] at h)
      ((by fun_prop : Continuous (fun s : ℝ => A_c * Real.exp (v_lr * (-s) - c_lr * (R : ℝ)))).intervalIntegrable t 0)).trans ?_
    have hcomp : ∫ s in t..(0 : ℝ), A_c * Real.exp (v_lr * (-s) - c_lr * (R : ℝ)) =
        ∫ s in (0 : ℝ)..(-t), A_c * Real.exp (v_lr * s - c_lr * (R : ℝ)) := by
      have := intervalIntegral.integral_comp_neg (a := t) (b := 0)
        (f := fun s : ℝ => A_c * Real.exp (v_lr * s - c_lr * (R : ℝ)))
      simpa using this
    rw [hcomp]
    refine (hint_exp (-t) (by linarith only [ht])).trans ?_
    rw [abs_of_nonpos ht]
    exact mul_le_mul_of_nonneg_right hAc_le (Real.exp_pos _).le

end LiebRobinsonPure

end QuantumThermalization
