-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Core.SitewiseCKGMatrix
public import QuantumThermalization.Proofs.EntropyPath.PairJumps

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import QuantumThermalization.Core.GaussianCKGAlgebra
import QuantumThermalization.Proofs.MatrixTraceProps
import QuantumThermalization.Proofs.SitewiseWiring
import QuantumThermalization.Proofs.Theorem72

/-! # The generator of the second transport as a commutator plus pair terms -/

public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### The scalar identity behind the pair form -/

private lemma ckgFilter_exp_shift (c a z : ℝ) :
    Real.exp (a / 4) * ckgFilter c a z =
      c * Real.exp (-(z ^ 2 + a ^ 2) / 4) * Real.exp (a * (2 * z + 1) / 4) := by
  unfold ckgFilter
  rw [mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

/-- Twice the pair multiplier is the mean of the weighted overlap integrands at `(a, b)` and
at `(-a, -b)`. -/
private lemma pairScalar_pointwise (a b z : ℝ) :
    2 * (ckgPairScalar 0 a z * ckgPairScalar 0 b z + ckgPairScalar 1 a z * ckgPairScalar 1 b z) =
      (1 / 2) * (Real.exp ((a + b) / 4) *
        (ckgGamma z * ckgFilter ckgFilterConst a z * ckgFilter ckgFilterConst b z)) +
      (1 / 2) * (Real.exp (-(a + b) / 4) *
        (ckgGamma z * ckgFilter ckgFilterConst (-a) z * ckgFilter ckgFilterConst (-b) z)) := by
  have hs : Real.sqrt (ckgGamma z / 2) * Real.sqrt (ckgGamma z / 2) = ckgGamma z / 2 :=
    Real.mul_self_sqrt (div_nonneg (ckgGamma_pos z).le zero_le_two)
  have e1 : Real.exp ((a + b) / 4) = Real.exp (a / 4) * Real.exp (b / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-(a + b) / 4) = Real.exp (-a / 4) * Real.exp (-b / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  have ha := ckgFilter_exp_shift ckgFilterConst a z
  have hb := ckgFilter_exp_shift ckgFilterConst b z
  have ha' := ckgFilter_exp_shift ckgFilterConst (-a) z
  have hb' := ckgFilter_exp_shift ckgFilterConst (-b) z
  rw [neg_sq, neg_mul, neg_div (4 : ℝ) (a * (2 * z + 1))] at ha'
  rw [neg_sq, neg_mul, neg_div (4 : ℝ) (b * (2 * z + 1))] at hb'
  have hR : (1 / 2) * (Real.exp ((a + b) / 4) *
        (ckgGamma z * ckgFilter ckgFilterConst a z * ckgFilter ckgFilterConst b z)) +
      (1 / 2) * (Real.exp (-(a + b) / 4) *
        (ckgGamma z * ckgFilter ckgFilterConst (-a) z * ckgFilter ckgFilterConst (-b) z)) =
      (1 / 2) * ckgGamma z * ((Real.exp (a / 4) * ckgFilter ckgFilterConst a z) *
        (Real.exp (b / 4) * ckgFilter ckgFilterConst b z)) +
      (1 / 2) * ckgGamma z * ((Real.exp (-a / 4) * ckgFilter ckgFilterConst (-a) z) *
        (Real.exp (-b / 4) * ckgFilter ckgFilterConst (-b) z)) := by
    rw [e1, e2]; ring
  rw [hR, ha, hb, ha', hb']
  unfold ckgPairScalar
  simp only [↓reduceIte, one_ne_zero, Real.cosh_eq, Real.sinh_eq]
  linear_combination (ckgFilterConst ^ 2 * Real.exp (-(z ^ 2 + a ^ 2) / 4) *
    Real.exp (-(z ^ 2 + b ^ 2) / 4) *
    (Real.exp (a * (2 * z + 1) / 4) * Real.exp (b * (2 * z + 1) / 4) +
      Real.exp (-(a * (2 * z + 1) / 4)) * Real.exp (-(b * (2 * z + 1) / 4)))) * hs

private lemma pairScalar_integrable (a b : ℝ) :
    MeasureTheory.Integrable (fun z : ℝ => 2 * (ckgPairScalar 0 a z * ckgPairScalar 0 b z +
      ckgPairScalar 1 a z * ckgPairScalar 1 b z)) := by
  simp only [pairScalar_pointwise]
  exact (((ckgOverlap_integrable ckgFilterConst a b).const_mul _).const_mul _).add
    (((ckgOverlap_integrable ckgFilterConst (-a) (-b)).const_mul _).const_mul _)

private lemma pairScalar_integral (a b : ℝ) :
    ∫ z : ℝ, 2 * (ckgPairScalar 0 a z * ckgPairScalar 0 b z +
      ckgPairScalar 1 a z * ckgPairScalar 1 b z) =
      Real.exp ((a + b) / 4) * ckgOverlap ckgFilterConst a b := by
  simp only [pairScalar_pointwise]
  rw [MeasureTheory.integral_add
    (((ckgOverlap_integrable ckgFilterConst a b).const_mul _).const_mul _)
    (((ckgOverlap_integrable ckgFilterConst (-a) (-b)).const_mul _).const_mul _)]
  simp only [MeasureTheory.integral_const_mul]
  change (1 / 2) * (Real.exp ((a + b) / 4) * ckgOverlap ckgFilterConst a b) +
    (1 / 2) * (Real.exp (-(a + b) / 4) * ckgOverlap ckgFilterConst (-a) (-b)) = _
  have he : Real.exp (-(a + b) / 4) * Real.exp ((a + b) / 2) = Real.exp ((a + b) / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [ckgOverlap_neg, ← mul_assoc (Real.exp (-(a + b) / 4)), he]
  ring

/-! ### The parent operator of one coupling -/

section Coupling

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma weightedLossOp_isHermitian {D : Matrix n n ℂ} (hD : D.IsHermitian) (c : ℝ)
    (u : Matrix n n ℂ) : (weightedLossOp hD c u).IsHermitian := by
  change (weightedLossOp hD c u)ᴴ = weightedLossOp hD c u
  rw [← fromEig_toEig hD (weightedLossOp hD c u)ᴴ, toEig_conjTranspose]
  conv_rhs => rw [← fromEig_toEig hD (weightedLossOp hD c u)]
  congr 1
  ext i j
  exact toEig_weightedLossOp_hermitian hD c j i

lemma integrable_ckgPairJump_mul_mul {D u : Matrix n n ℂ} (hD : D.IsHermitian)
    (hu : u.IsHermitian) (r : Fin 2) (Y : Matrix n n ℂ) :
    MeasureTheory.Integrable
      (fun z : ℝ => ckgPairJump D u r z * Y * ckgPairJump D u r z) := by
  obtain ⟨_, hcont, _, hint⟩ := ckgPairJump_props hD hu r
  refine (hint.mul_const (opNorm Y)).mono'
    ((hcont.mul continuous_const).mul hcont).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  calc opNorm (ckgPairJump D u r z * Y * ckgPairJump D u r z)
      ≤ (opNorm (ckgPairJump D u r z) * opNorm Y) * opNorm (ckgPairJump D u r z) :=
        (opNorm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _))
    _ = _ := by ring

private lemma toEig_ckgPairJump {D u : Matrix n n ℂ} (hD : D.IsHermitian) (hu : u.IsHermitian)
    (r : Fin 2) (z : ℝ) (i j : n) :
    toEig hD (ckgPairJump D u r z) i j = (if r = 0 then (1 : ℂ) else Complex.I) *
      ((ckgPairScalar r (hD.eigenvalues i - hD.eigenvalues j) z : ℂ) * toEig hD u i j) := by
  have hsm : ∀ (c : ℂ) (A : Matrix n n ℂ), toEig hD (c • A) = c • toEig hD A := fun c A => by
    simp [toEig]
  rw [ckgPairJump_eq_adFunc hD hu, hsm, Matrix.smul_apply, smul_eq_mul]
  congr 1
  unfold adFunc
  simp only [hD, ↓reduceDIte]
  exact congrFun (congrFun (toEig_fromEig hD _) i) j

/-- Entries of `2 ∑ᵣ Lᵣ(z) Y Lᵣ(z)` in an eigenbasis of `D`. -/
private lemma toEig_pair_jump_sum {D u : Matrix n n ℂ} (hD : D.IsHermitian)
    (hu : u.IsHermitian) (Y : Matrix n n ℂ) (z : ℝ) (i j : n) :
    (2 : ℂ) * ∑ r : Fin 2,
        toEig hD (ckgPairJump D u r z * Y * ckgPairJump D u r z) i j =
      ∑ k : n, ∑ l : n,
        ((2 * (ckgPairScalar 0 (hD.eigenvalues i - hD.eigenvalues k) z *
            ckgPairScalar 0 (hD.eigenvalues j - hD.eigenvalues l) z +
          ckgPairScalar 1 (hD.eigenvalues i - hD.eigenvalues k) z *
            ckgPairScalar 1 (hD.eigenvalues j - hD.eigenvalues l) z) : ℝ) : ℂ) *
        (toEig hD u i k * toEig hD Y k l * star (toEig hD u j l)) := by
  have hstar : ∀ l, star (toEig hD u j l) = toEig hD u l j := fun l =>
    congrFun (congrFun (toEig_hermitian hD hu).eq l) j
  have hneg : ∀ l, hD.eigenvalues l - hD.eigenvalues j =
      -(hD.eigenvalues j - hD.eigenvalues l) := fun l => by ring
  simp only [toEig_mul, Matrix.mul_apply, toEig_ckgPairJump hD hu, Finset.sum_mul,
    Fin.sum_univ_two, ↓reduceIte, one_ne_zero, hneg, ckgPairScalar_zero_neg,
    ckgPairScalar_one_neg, hstar]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, 2]; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  push_cast
  linear_combination (-2 * (ckgPairScalar 1 (hD.eigenvalues i - hD.eigenvalues k) z : ℂ) *
    (ckgPairScalar 1 (hD.eigenvalues j - hD.eigenvalues l) z : ℂ) *
    toEig hD u i k * toEig hD Y k l * toEig hD u l j) * Complex.I_mul_I

/-- The entry `(i, j)` in an eigenbasis of `D` as a continuous linear functional. -/
private noncomputable def eigEntry {D : Matrix n n ℂ} (hD : D.IsHermitian) (i j : n) :
    Matrix n n ℂ →L[ℂ] ℂ :=
  ({ toFun := fun M => toEig hD M i j
     map_add' := fun X Y => by simp [toEig, Matrix.mul_add, Matrix.add_mul]
     map_smul' := fun c X => by simp [toEig] } : Matrix n n ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap

private lemma eigEntry_apply {D : Matrix n n ℂ} (hD : D.IsHermitian) (i j : n)
    (M : Matrix n n ℂ) : eigEntry hD i j M = toEig hD M i j := rfl

private lemma toEig_pair_jump_integral {D u : Matrix n n ℂ} (hD : D.IsHermitian)
    (hu : u.IsHermitian) (Y : Matrix n n ℂ) (i j : n) :
    toEig hD ((2 : ℂ) • ∑ r : Fin 2,
        ∫ z : ℝ, ckgPairJump D u r z * Y * ckgPairJump D u r z) i j =
      ∑ k : n, ∑ l : n,
        (Real.exp ((hD.eigenvalues i + hD.eigenvalues j -
          hD.eigenvalues k - hD.eigenvalues l) / 4) : ℂ) *
        (ckgOverlap ckgFilterConst (hD.eigenvalues i - hD.eigenvalues k)
          (hD.eigenvalues j - hD.eigenvalues l) : ℂ) *
        toEig hD u i k * toEig hD Y k l * star (toEig hD u j l) := by
  have hint := fun r : Fin 2 => integrable_ckgPairJump_mul_mul hD hu r Y
  rw [← eigEntry_apply, map_smul, map_sum, smul_eq_mul]
  simp only [← ContinuousLinearMap.integral_comp_comm _ (hint _)]
  rw [← MeasureTheory.integral_finsetSum _
    (fun r _ => (eigEntry hD i j).integrable_comp (hint r)),
    ← MeasureTheory.integral_const_mul]
  simp only [eigEntry_apply, toEig_pair_jump_sum hD hu]
  have hkl : ∀ k l : n, MeasureTheory.Integrable (fun z : ℝ =>
      ((2 * (ckgPairScalar 0 (hD.eigenvalues i - hD.eigenvalues k) z *
            ckgPairScalar 0 (hD.eigenvalues j - hD.eigenvalues l) z +
          ckgPairScalar 1 (hD.eigenvalues i - hD.eigenvalues k) z *
            ckgPairScalar 1 (hD.eigenvalues j - hD.eigenvalues l) z) : ℝ) : ℂ) *
        (toEig hD u i k * toEig hD Y k l * star (toEig hD u j l))) := fun k l =>
    (pairScalar_integrable _ _).ofReal.mul_const _
  rw [MeasureTheory.integral_finsetSum _
    (fun k _ => MeasureTheory.integrable_finsetSum _ fun l _ => hkl k l)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MeasureTheory.integral_finsetSum _ (fun l _ => hkl k l)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [MeasureTheory.integral_mul_const, integral_complex_ofReal, pairScalar_integral]
  have he : (hD.eigenvalues i - hD.eigenvalues k + (hD.eigenvalues j - hD.eigenvalues l)) / 4 =
      (hD.eigenvalues i + hD.eigenvalues j - hD.eigenvalues k - hD.eigenvalues l) / 4 := by ring
  rw [he, Complex.ofReal_mul]
  ring

/-- The parent operator of one Hermitian coupling is an anticommutator with the weighted loss
operator minus the integrated conjugations by the Hermitian matrices `ckgPairJump`. -/
theorem ckgParentCoupling_pair_form {D u : Matrix n n ℂ} (hD : D.IsHermitian)
    (hu : u.IsHermitian) (Y : Matrix n n ℂ) :
    let K := weightedLossOp hD ckgFilterConst u
    ckgParentCoupling D u Y = K * Y + Y * K -
      (2 : ℂ) • ∑ r : Fin 2, ∫ z : ℝ, ckgPairJump D u r z * Y * ckgPairJump D u r z := by
  intro K
  rw [ckgParentCoupling_eq_parentOp hD hu]
  rw [← fromEig_toEig hD (parentOp hD ckgFilterConst u Y),
    ← fromEig_toEig hD (K * Y + Y * K - _)]
  congr 1
  ext i j
  have hsub : ∀ A B : Matrix n n ℂ, toEig hD (A - B) = toEig hD A - toEig hD B := fun A B => by
    simp [toEig, Matrix.mul_sub, Matrix.sub_mul]
  have hadd : ∀ A B : Matrix n n ℂ, toEig hD (A + B) = toEig hD A + toEig hD B := fun A B => by
    simp [toEig, Matrix.mul_add, Matrix.add_mul]
  rw [toEig_parentOp, hsub, hadd, toEig_mul, toEig_mul, Matrix.sub_apply, Matrix.add_apply,
    Matrix.mul_apply, Matrix.mul_apply, toEig_pair_jump_integral hD hu]

private lemma pair_term_algebra (L Z f : Matrix n n ℂ) :
    L * Z * (L * f - f * L) - (L * f - f * L) * Z * L =
      f * (L * Z * L) + L * Z * L * f - L * (f * Z + Z * f) * L := by
  noncomm_ring

private lemma integral_pair_term {D u : Matrix n n ℂ} (hD : D.IsHermitian) (hu : u.IsHermitian)
    (r : Fin 2) (Z f : Matrix n n ℂ) :
    ∫ z : ℝ, (ckgPairJump D u r z * Z * (ckgPairJump D u r z * f - f * ckgPairJump D u r z) -
        (ckgPairJump D u r z * f - f * ckgPairJump D u r z) * Z * ckgPairJump D u r z) =
      f * (∫ z : ℝ, ckgPairJump D u r z * Z * ckgPairJump D u r z) +
        (∫ z : ℝ, ckgPairJump D u r z * Z * ckgPairJump D u r z) * f -
        ∫ z : ℝ, ckgPairJump D u r z * (f * Z + Z * f) * ckgPairJump D u r z := by
  have hZ := integrable_ckgPairJump_mul_mul hD hu r Z
  have hfZ := integrable_ckgPairJump_mul_mul hD hu r (f * Z + Z * f)
  have hl := hZ.const_mul f
  have hr := hZ.mul_const f
  have hlr : MeasureTheory.Integrable (fun z : ℝ =>
      f * (ckgPairJump D u r z * Z * ckgPairJump D u r z) +
        ckgPairJump D u r z * Z * ckgPairJump D u r z * f) := hl.add hr
  simp only [pair_term_algebra]
  rw [MeasureTheory.integral_sub hlr hfZ, MeasureTheory.integral_add hl hr,
    integral_const_mul_of_integrable hZ, integral_mul_const_of_integrable hZ]

/-- The commutator of `symMulOp f` with the parent operator of one coupling. -/
private lemma ckgParentCoupling_symMulOp_comm {D u : Matrix n n ℂ} (hD : D.IsHermitian)
    (hu : u.IsHermitian) (f Z : Matrix n n ℂ) :
    ckgParentCoupling D u (symMulOp f Z) - symMulOp f (ckgParentCoupling D u Z) =
      commOp ((1 / 2 : ℂ) • (weightedLossOp hD ckgFilterConst u * f -
        f * weightedLossOp hD ckgFilterConst u)) Z +
      ∑ r : Fin 2, ∫ z : ℝ,
        (ckgPairJump D u r z * Z * (ckgPairJump D u r z * f - f * ckgPairJump D u r z) -
          (ckgPairJump D u r z * f - f * ckgPairJump D u r z) * Z * ckgPairJump D u r z) := by
  have hsym : ∀ X : Matrix n n ℂ, symMulOp f X = (1 / 2 : ℂ) • (f * X + X * f) := fun _ => rfl
  have hcomm : ∀ A X : Matrix n n ℂ, commOp A X = A * X - X * A := fun _ _ => rfl
  rw [hsym, map_smul, hsym, hcomm]
  simp only [ckgParentCoupling_pair_form hD hu, integral_pair_term hD hu, Fin.sum_univ_two]
  generalize weightedLossOp hD ckgFilterConst u = K
  generalize (∫ z : ℝ, ckgPairJump D u 0 z * Z * ckgPairJump D u 0 z) = S₀
  generalize (∫ z : ℝ, ckgPairJump D u 1 z * Z * ckgPairJump D u 1 z) = S₁
  generalize (∫ z : ℝ, ckgPairJump D u 0 z * (f * Z + Z * f) * ckgPairJump D u 0 z) = T₀
  generalize (∫ z : ℝ, ckgPairJump D u 1 z * (f * Z + Z * f) * ckgPairJump D u 1 z) = T₁
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, ← Matrix.mul_assoc]
  module

end Coupling

theorem secondTransportGen_pair_form {d q : ℕ} {Λ : Finset (Site d)} {D W f : Op d q Λ}
    (hD : D.IsHermitian) (hW : Wᴴ = -W) (hf : f.IsHermitian) :
    ∃ W' : Op d q Λ, W'ᴴ = -W' ∧ ∀ Z : Op d q Λ, secondTransportGen D W f Z = commOp W' Z +
      ∑ x ∈ Λ.attach, ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
        ∑ r : Fin 2, ∫ z : ℝ,
          let L := ckgPairJump D (onSitePauli x.2 u) r z
          (L * Z * (L * f - f * L) - (L * f - f * L) * Z * L) := by
  let c : (x : {x // x ∈ Λ}) → Fin (4 ^ q) → Op d q Λ := fun x u =>
    (1 / 2 : ℂ) • (weightedLossOp hD ckgFilterConst (onSitePauli x.2 u) * f -
      f * weightedLossOp hD ckgFilterConst (onSitePauli x.2 u))
  have hc : ∀ x u, (c x u)ᴴ = -c x u := fun x u => by
    have hK := (weightedLossOp_isHermitian hD ckgFilterConst (onSitePauli x.2 u)).eq
    dsimp only [c]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, hK, hf.eq, ← smul_neg, neg_sub]
    congr 1
    simp
  refine ⟨W + ∑ x ∈ Λ.attach, ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0), c x u,
    ?_, fun Z => ?_⟩
  · simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sum, hW, hc,
      Finset.sum_neg_distrib, neg_add]
  · have hcomm : ∀ A X : Op d q Λ, commOp A X = A * X - X * A := fun _ _ => rfl
    have hsplit : commOp (W + ∑ x ∈ Λ.attach,
        ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0), c x u) Z =
        commOp W Z + ∑ x ∈ Λ.attach,
          ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0), commOp (c x u) Z := by
      simp only [hcomm, Matrix.add_mul, Matrix.mul_add, Finset.sum_mul, Finset.mul_sum,
        Finset.sum_sub_distrib]
      abel
    have hgen : secondTransportGen D W f Z = commOp W Z +
        (ckgParent D (symMulOp f Z) - symMulOp f (ckgParent D Z)) := by
      unfold secondTransportGen
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.neg_apply, map_neg]
      abel
    rw [hgen, hsplit, add_assoc, ckgParent_eq_sum_couplings]
    congr 1
    simp only [LinearMap.sum_apply, map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
    exact ckgParentCoupling_symMulOp_comm hD (onSitePauli_isHermitian x.2 u) f Z

end QuantumThermalization
