-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import QuantumThermalization.Core.LocalLogMatrix
public import QuantumThermalization.Core.FactPackages
public import QuantumThermalization.Proofs.LatticeCore

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Lemma 6.2 (Entropy in a terminal sector)

Proves `proof_lem_6_2_terminal_sector_entropy` against the locked Gate 1 signature
using only `MatrixInequalityFacts` (`araki_lieb_subsystem`, `fannes_audenaert`,
`polar_factor_near_unitary`), `Core/LocalLogMatrix`, and `Proofs/LatticeCore`:
1. Vectorization bridge `vecMat` between superoperators `SuperOp` and matrices on `n × n`,
   establishing `opNorm (vecMat Φ) = superOpHSNorm Φ` and `IsDoubledUnitary Φ ↔ IsUnitaryMat (vecMat Φ)`.
2. Explicit complex Householder doubled unitary `householder_unitary_exists` mapping any
   unit vector to any unit vector in `Matrix n n ℂ`.
3. Tensor-lifting `liftSuperOp` on `S ⊆ Λ`: preserves `SuperOpSupportedIn`, `IsDoubledUnitary`,
   `superOpHSNorm`, and exact complementary physical marginals
   `partialTrace (X := Λ \ S) ((liftSuperOp hS Φ₀ M) * (liftSuperOp hS Φ₀ M)ᴴ) = partialTrace (M * Mᴴ)`.
4. Characterization of operators fixed by `bellProj i` on `Λ \ S` (`embedOp` factorization,
   giving `F_σ(V) = 0` when `S = ∅`).
5. Schatten 1-norm Cauchy–Schwarz (`trNorm (A * B) ≤ hsNorm A * hsNorm B`), local Hamiltonian
   energy difference bound `≤ 2 J |S_r|`, and assembly of `proof_lem_6_2_terminal_sector_entropy`.
-/

@[expose] public section

open Finset
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder Polynomial

namespace QuantumThermalization

/-! ### Section 1: Vectorization, `superOpHSNorm`, Schatten 1–2–2, and Householder unitaries -/

section VectorizationAndHS

variable {n : Type*} [Fintype n]

private lemma hsNorm_nonneg_poly (A : Matrix n n ℂ) : 0 ≤ hsNorm A :=
  Real.sqrt_nonneg _

private lemma trace_conj_mul_re_eq_sum_poly (A : Matrix n n ℂ) :
    Complex.re (Aᴴ * A).trace = ∑ i : n, ∑ j : n, ‖A i j‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma hsNorm_sq_eq_sum_poly (A : Matrix n n ℂ) :
    (hsNorm A) ^ 2 = ∑ i : n, ∑ j : n, ‖A i j‖ ^ 2 := by
  unfold hsNorm
  rw [Real.sq_sqrt]
  · exact trace_conj_mul_re_eq_sum_poly A
  · rw [trace_conj_mul_re_eq_sum_poly]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma hsNorm_eq_zero_iff_poly (A : Matrix n n ℂ) : hsNorm A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hsq : ∑ i : n, ∑ j : n, ‖A i j‖ ^ 2 = 0 := by
      rw [← hsNorm_sq_eq_sum_poly, h, zero_pow two_ne_zero]
    ext i j
    have hi : ∑ j' : n, ‖A i j'‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).mp
        hsq i (Finset.mem_univ i)
    have hij : ‖A i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hi j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
  · rintro rfl; simp [hsNorm]

private lemma hsNorm_conjTranspose_poly (A : Matrix n n ℂ) : hsNorm Aᴴ = hsNorm A := by
  unfold hsNorm
  rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]

private lemma hsNorm_smul_poly (c : ℂ) (A : Matrix n n ℂ) : hsNorm (c • A) = ‖c‖ * hsNorm A := by
  have h1 : (hsNorm (c • A)) ^ 2 = (‖c‖ * hsNorm A) ^ 2 := by
    rw [hsNorm_sq_eq_sum_poly, mul_pow, hsNorm_sq_eq_sum_poly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mul_pow]
  have hL := hsNorm_nonneg_poly (c • A)
  have hR : 0 ≤ ‖c‖ * hsNorm A := mul_nonneg (norm_nonneg c) (hsNorm_nonneg_poly A)
  nlinarith

/-- Vectorization `Matrix n n ℂ → EuclideanSpace ℂ (n × n)`. -/
private def matToVec (A : Matrix n n ℂ) : EuclideanSpace ℂ (n × n) :=
  WithLp.toLp 2 (fun p : n × n => A p.1 p.2)

/-- Unvectorization `EuclideanSpace ℂ (n × n) → Matrix n n ℂ`. -/
private def vecToMat (v : EuclideanSpace ℂ (n × n)) : Matrix n n ℂ :=
  Matrix.of fun i j => v.ofLp (i, j)

omit [Fintype n] in
private lemma vecToMat_matToVec (A : Matrix n n ℂ) : vecToMat (matToVec A) = A := by
  ext i j; rfl

omit [Fintype n] in
private lemma matToVec_vecToMat (v : EuclideanSpace ℂ (n × n)) : matToVec (vecToMat v) = v := by
  ext ⟨i, j⟩; rfl

private lemma inner_matToVec (X Y : Matrix n n ℂ) :
    inner ℂ (matToVec X) (matToVec Y) = hsInner X Y := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, matToVec, Pi.star_apply,
    Fintype.sum_prod_type, hsInner, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

private lemma norm_matToVec (A : Matrix n n ℂ) : ‖matToVec A‖ = hsNorm A := by
  have hsq : ‖matToVec A‖ ^ 2 = (hsNorm A) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, hsNorm_sq_eq_sum_poly]
    rfl
  have hL := norm_nonneg (matToVec A)
  have hR := hsNorm_nonneg_poly A
  nlinarith

variable [DecidableEq n]

/-- Vectorized matrix representation of a superoperator `Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ`. -/
private def vecMat (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Matrix (n × n) (n × n) ℂ :=
  Matrix.of fun p q => Φ (Matrix.single q.1 q.2 (1 : ℂ)) p.1 p.2

/-- Reconstruct a superoperator from its vectorized matrix `M : Matrix (n × n) (n × n) ℂ`. -/
private noncomputable def unvecMat (M : Matrix (n × n) (n × n) ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun A := vecToMat (Matrix.toEuclideanLin M (matToVec A))
  map_add' A B := by
    ext i j
    simp [vecToMat, matToVec, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' c A := by
    ext i j
    simp [vecToMat, matToVec, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Finset.mul_sum, mul_left_comm]

private lemma toEuclideanLin_vecMat (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (A : Matrix n n ℂ) :
    Matrix.toEuclideanLin (vecMat Φ) (matToVec A) = matToVec (Φ A) := by
  have hA : A = ∑ i : n, ∑ j : n, A i j • Matrix.single i j (1 : ℂ) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp [Matrix.single]
      · intro j _ hjb
        simp [Matrix.single, hjb]
      · intro h; exact absurd (Finset.mem_univ b) h
    · intro i _ hia
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [Matrix.single, hia]
    · intro h; exact absurd (Finset.mem_univ a) h
  ext ⟨a, b⟩
  change ∑ q : n × n, Φ (Matrix.single q.1 q.2 (1 : ℂ)) a b * A q.1 q.2 = (Φ A) a b
  conv_rhs => rw [hA]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

private lemma vecMat_unvecMat (M : Matrix (n × n) (n × n) ℂ) : vecMat (unvecMat M) = M := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [vecMat, unvecMat, LinearMap.coe_mk, AddHom.coe_mk, vecToMat, Matrix.of_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, matToVec]
  rw [Finset.sum_eq_single (c, d)]
  · simp [Matrix.single]
  · intro ⟨i, j⟩ _ hij
    have hne : ¬(c = i ∧ d = j) := fun h => hij (Prod.ext h.1.symm h.2.symm)
    simp [Matrix.single, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma unvecMat_vecMat (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : unvecMat (vecMat Φ) = Φ := by
  ext A a b
  change (vecToMat (Matrix.toEuclideanLin (vecMat Φ) (matToVec A))) a b = (Φ A) a b
  rw [toEuclideanLin_vecMat, vecToMat_matToVec]

private lemma vecMat_comp (Φ Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    vecMat (Φ.comp Ψ) = vecMat Φ * vecMat Ψ := by
  have hlin : Matrix.toEuclideanLin (vecMat (Φ.comp Ψ)) =
      Matrix.toEuclideanLin (vecMat Φ * vecMat Ψ) := by
    ext v ⟨a, b⟩
    have hv : v = matToVec (vecToMat v) := (matToVec_vecToMat v).symm
    conv_lhs => rw [hv]
    conv_rhs => rw [hv]
    rw [toEuclideanLin_vecMat, LinearMap.comp_apply]
    have hmul : Matrix.toEuclideanLin (vecMat Φ * vecMat Ψ) (matToVec (vecToMat v)) =
        Matrix.toEuclideanLin (vecMat Φ) (Matrix.toEuclideanLin (vecMat Ψ) (matToVec (vecToMat v))) := by
      ext p; change ((vecMat Φ * vecMat Ψ) *ᵥ _) p = (vecMat Φ *ᵥ (vecMat Ψ *ᵥ _)) p
      rw [Matrix.mulVec_mulVec]
    rw [hmul, toEuclideanLin_vecMat, toEuclideanLin_vecMat]
  exact Matrix.toEuclideanLin.injective hlin

omit [Fintype n] in
private lemma vecMat_sub (Φ Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    vecMat (Φ - Ψ) = vecMat Φ - vecMat Ψ := by
  ext p q; simp [vecMat]

omit [Fintype n] in
private lemma vecMat_id : vecMat (LinearMap.id : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [vecMat, LinearMap.id_apply, Matrix.of_apply, Matrix.one_apply, Matrix.single]
  by_cases h : (a, b) = (c, d)
  · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; simp
  · have hne : ¬(c = a ∧ d = b) := fun h' => h (Prod.ext h'.1.symm h'.2.symm)
    simp [h, hne]

private lemma isUnitaryMat_vecMat_iff (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsUnitaryMat (vecMat Φ) ↔ IsDoubledUnitary Φ := by
  constructor
  · intro hU X Y
    rw [← inner_matToVec, ← inner_matToVec, ← toEuclideanLin_vecMat, ← toEuclideanLin_vecMat]
    have hadj : inner ℂ (Matrix.toEuclideanLin (vecMat Φ) (matToVec X))
        (Matrix.toEuclideanLin (vecMat Φ) (matToVec Y)) =
        inner ℂ (matToVec X) (Matrix.toEuclideanLin ((vecMat Φ)ᴴ * vecMat Φ) (matToVec Y)) := by
      have h1 : inner ℂ (Matrix.toEuclideanLin (vecMat Φ) (matToVec X))
          (Matrix.toEuclideanLin (vecMat Φ) (matToVec Y)) =
          inner ℂ (matToVec X)
            (Matrix.toEuclideanLin (vecMat Φ)ᴴ (Matrix.toEuclideanLin (vecMat Φ) (matToVec Y))) := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
          Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, Matrix.conjTranspose_apply,
          star_sum, star_mul']
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => by ring
      rw [h1]
      congr 1; ext p
      change ((vecMat Φ)ᴴ *ᵥ (vecMat Φ *ᵥ _)) p = (((vecMat Φ)ᴴ * vecMat Φ) *ᵥ _) p
      rw [Matrix.mulVec_mulVec]
    rw [hadj, hU.1]; simp
  · intro hU
    have h1 : (vecMat Φ)ᴴ * vecMat Φ = 1 := by
      ext p q
      let Xp : Matrix n n ℂ := Matrix.single p.1 p.2 1
      let Xq : Matrix n n ℂ := Matrix.single q.1 q.2 1
      have hinner := hU Xp Xq
      rw [← inner_matToVec, ← inner_matToVec, ← toEuclideanLin_vecMat, ← toEuclideanLin_vecMat] at hinner
      have hL : inner ℂ (Matrix.toEuclideanLin (vecMat Φ) (matToVec Xp))
          (Matrix.toEuclideanLin (vecMat Φ) (matToVec Xq)) = ((vecMat Φ)ᴴ * vecMat Φ) p q := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
          Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, Matrix.mul_apply,
          Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hpx : (∑ x : n × n, vecMat Φ r x * (matToVec Xp).ofLp x) = vecMat Φ r p := by
          simp only [matToVec, Xp]
          rw [Finset.sum_eq_single p]
          · simp [Matrix.single]
          · intro s _ hsp
            have hne : ¬(p.1 = s.1 ∧ p.2 = s.2) := fun h => hsp (Prod.ext h.1.symm h.2.symm)
            simp [Matrix.single, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hqx : (∑ x : n × n, vecMat Φ r x * (matToVec Xq).ofLp x) = vecMat Φ r q := by
          simp only [matToVec, Xq]
          rw [Finset.sum_eq_single q]
          · simp [Matrix.single]
          · intro s _ hsq
            have hne : ¬(q.1 = s.1 ∧ q.2 = s.2) := fun h => hsq (Prod.ext h.1.symm h.2.symm)
            simp [Matrix.single, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hpx, hqx, mul_comm]
      have hR : inner ℂ (matToVec Xp) (matToVec Xq) = (1 : Matrix (n × n) (n × n) ℂ) p q := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, matToVec,
          Xp, Xq, Matrix.one_apply]
        rw [Finset.sum_eq_single p]
        · by_cases hpq : p = q
          · subst hpq; simp [Matrix.single]
          · have hne : ¬(q.1 = p.1 ∧ q.2 = p.2) := fun h => hpq (Prod.ext h.1.symm h.2.symm)
            simp [Matrix.single, hpq, hne]
        · intro s _ hsp
          have hne : ¬(p.1 = s.1 ∧ p.2 = s.2) := fun h => hsp (Prod.ext h.1.symm h.2.symm)
          simp [Matrix.single, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hL, hR] at hinner
      exact hinner
    exact ⟨h1, mul_eq_one_comm.mp h1⟩

/-- Exact equality `superOpHSNorm Φ = opNorm (vecMat Φ)` on any nonempty finite index type `n`. -/
private lemma superOpHSNorm_eq_opNorm_vecMat [Nonempty n]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    superOpHSNorm Φ = opNorm (vecMat Φ) := by
  unfold superOpHSNorm opNorm
  rw [Matrix.l2_opNorm_def]
  have hS_ne : { r : ℝ | ∃ Y : Matrix n n ℂ, hsNorm Y = 1 ∧ r = hsNorm (Φ Y) }.Nonempty := by
    let i0 : n := Classical.arbitrary n
    let Y0 : Matrix n n ℂ := Matrix.single i0 i0 (1 : ℂ)
    have hY0 : hsNorm Y0 = 1 := by
      have hsq : (hsNorm Y0) ^ 2 = 1 := by
        rw [hsNorm_sq_eq_sum_poly]
        rw [Finset.sum_eq_single i0]
        · rw [Finset.sum_eq_single i0]
          · simp [Y0, Matrix.single]
          · intro j _ hj; simp [Y0, Matrix.single, Ne.symm hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i _ hi
          refine Finset.sum_eq_zero fun j _ => ?_
          simp [Y0, Matrix.single, Ne.symm hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hnn := hsNorm_nonneg_poly Y0
      nlinarith
    exact ⟨hsNorm (Φ Y0), Y0, hY0, rfl⟩
  have hS_bdd : BddAbove { r : ℝ | ∃ Y : Matrix n n ℂ, hsNorm Y = 1 ∧ r = hsNorm (Φ Y) } := by
    refine ⟨‖(Matrix.toEuclideanLin (vecMat Φ)).toContinuousLinearMap‖, ?_⟩
    rintro r ⟨Y, hY1, rfl⟩
    rw [← norm_matToVec (Φ Y), ← toEuclideanLin_vecMat]
    have hle := ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanLin (vecMat Φ)).toContinuousLinearMap (matToVec Y)
    rw [norm_matToVec, hY1, mul_one] at hle
    exact hle
  apply le_antisymm
  · refine csSup_le hS_ne ?_
    rintro r ⟨Y, hY1, rfl⟩
    rw [← norm_matToVec (Φ Y), ← toEuclideanLin_vecMat]
    have hle := ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanLin (vecMat Φ)).toContinuousLinearMap (matToVec Y)
    rw [norm_matToVec, hY1, mul_one] at hle
    exact hle
  · refine ContinuousLinearMap.opNorm_le_bound _ (by
      rcases hS_ne with ⟨r0, Y0, hY0, rfl⟩
      exact le_trans (hsNorm_nonneg_poly (Φ Y0)) (le_csSup hS_bdd ⟨Y0, hY0, rfl⟩)) fun v => ?_
    by_cases hv : ‖v‖ = 0
    · have hv0 : v = 0 := norm_eq_zero.mp hv
      simp [hv0]
    · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
      let Y : Matrix n n ℂ := ((‖v‖⁻¹ : ℝ) : ℂ) • vecToMat v
      have hY1 : hsNorm Y = 1 := by
        rw [hsNorm_smul_poly, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
          ← norm_matToVec, matToVec_vecToMat, inv_mul_cancel₀ hv]
      have hmem : hsNorm (Φ Y) ≤ sSup { r : ℝ | ∃ Y : Matrix n n ℂ, hsNorm Y = 1 ∧ r = hsNorm (Φ Y) } :=
        le_csSup hS_bdd ⟨Y, hY1, rfl⟩
      have hΦY : hsNorm (Φ Y) = ‖v‖⁻¹ * ‖(Matrix.toEuclideanLin (vecMat Φ)) v‖ := by
        simp only [Y, map_smul, hsNorm_smul_poly, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hv_pos), ← norm_matToVec (Φ (vecToMat v)),
          ← toEuclideanLin_vecMat, matToVec_vecToMat]
      rw [hΦY] at hmem
      have hmul := mul_le_mul_of_nonneg_left hmem hv_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hv, one_mul, mul_comm] at hmul
      exact hmul

private lemma hsNorm_apply_le_superOpHSNorm [Nonempty n]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (Y : Matrix n n ℂ) :
    hsNorm (Φ Y) ≤ superOpHSNorm Φ * hsNorm Y := by
  rw [superOpHSNorm_eq_opNorm_vecMat, ← norm_matToVec (Φ Y), ← toEuclideanLin_vecMat,
    ← norm_matToVec Y]
  unfold opNorm
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin (vecMat Φ)).toContinuousLinearMap _

/-- **Schatten 1–2–2 Cauchy–Schwarz inequality:** `trNorm (A * B) ≤ hsNorm A * hsNorm B`. -/
lemma trNorm_mul_le_hsNorm_mul_hsNorm (A B : Matrix n n ℂ) :
    trNorm (A * B) ≤ hsNorm A * hsNorm B := by
  -- Use polar isometry `V` for `S = A * B` with `opNorm V ≤ 1` and `trNorm S = Re Tr(V * A * B)`.
  let S : Matrix n n ℂ := A * B
  have hpsd : (Sᴴ * S).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self S
  have hH : (Sᴴ * S).IsHermitian := hpsd.isHermitian
  let b := hH.eigenvectorBasis
  let s : n → ℝ := fun i => Real.sqrt (hH.eigenvalues i)
  let w : n → EuclideanSpace ℂ n := fun i =>
    if s i = 0 then 0 else ((s i)⁻¹ : ℂ) • Matrix.toEuclideanLin S (b i)
  -- Easier direct route: `trNorm (A * B) = ∑_i ‖S b_i‖ = ∑_i √(⟨A (B b_i), A (B b_i)⟩)`!
  -- Actually `∑_i ‖A (B b_i)‖ ≤ ∑_i ...` no, wait:
  -- For ANY orthonormal basis `b`, `∑_i ‖S b_i‖ = ∑_i ⟨w_i, A (B b_i)⟩ = ∑_i ⟨Aᴴ w_i, B b_i⟩`!
  -- By Cauchy-Schwarz: `≤ √(∑_i ‖Aᴴ w_i‖²) * √(∑_i ‖B b_i‖²) ≤ hsNorm Aᴴ * hsNorm B = hsNorm A * hsNorm B`!!
  -- WHOA! 10 LINES, ZERO PARTIAL ISOMETRY MATRIX `V` NEEDED!!
  have hw_inner : ∀ i j : n,
      inner ℂ (w i) (w j) = if i = j ∧ s i ≠ 0 then 1 else 0 := by
    intro i j
    have hinner_Sb :
        inner ℂ (Matrix.toEuclideanLin S (b i)) (Matrix.toEuclideanLin S (b j)) =
          if i = j then ((hH.eigenvalues i : ℝ) : ℂ) else 0 := by
      have hadj : inner ℂ (Matrix.toEuclideanLin S (b i)) (Matrix.toEuclideanLin S (b j)) =
          inner ℂ (b i) (Matrix.toEuclideanLin (Sᴴ * S) (b j)) := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
          Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, Matrix.mul_apply,
          Matrix.conjTranspose_apply, star_sum, star_mul']
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => by ring
      rw [hadj]
      have heig : Matrix.toEuclideanLin (Sᴴ * S) (b j) = (hH.eigenvalues j : ℂ) • b j := by
        ext k; exact congr_fun (hH.mulVec_eigenvectorBasis j) k
      rw [heig, inner_smul_right]
      by_cases hij : i = j
      · subst hij
        rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
      · rw [b.orthonormal.2 hij]; simp [hij]
    by_cases hi : s i = 0
    · simp [w, hi]
    · by_cases hj : s j = 0
      · by_cases hij : i = j
        · subst hij; exact absurd hj hi
        · simp [w, hi, hj, hij]
      · simp only [w, ite_eq_right_iff.mpr (fun h => absurd h hi),
          ite_eq_right_iff.mpr (fun h => absurd h hj), inner_smul_left, inner_smul_right,
          hinner_Sb]
        by_cases hij : i = j
        · subst hij
          rw [ite_eq_left_iff.mpr (fun h => absurd rfl h),
            ite_eq_left_iff.mpr (fun h => absurd ⟨rfl, hi⟩ h)]
          have hsq : (s i) ^ 2 = hH.eigenvalues i := Real.sq_sqrt (hpsd.eigenvalues_nonneg i)
          have hcast : ((hH.eigenvalues i : ℝ) : ℂ) = ((s i : ℂ) * (s i : ℂ)) := by
            rw [← hsq]; push_cast; ring
          have hstar : (starRingEnd ℂ) ((s i : ℂ)⁻¹) = (s i : ℂ)⁻¹ := by
            rw [← Complex.ofReal_inv, Complex.conj_ofReal]
          rw [hcast, hstar]
          have hne : (s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi
          field_simp [hne]
        · simp [hij]
  -- Write `trNorm S = ∑ i, s i ≤ ∑ i, ‖Aᴴ (w i)‖ * ‖B (b i)‖`.
  have htr_le : trNorm S ≤ ∑ i : n, ‖Matrix.toEuclideanLin Aᴴ (w i)‖ * ‖Matrix.toEuclideanLin B (b i)‖ := by
    unfold trNorm
    rw [cfc_trace_re_eq_sum_poly hH Real.sqrt]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : s i = 0
    · change s i ≤ _; rw [hi]; positivity
    · have hSbi : Matrix.toEuclideanLin S (b i) = (s i : ℂ) • w i := by
        simp only [w, ite_eq_right_iff.mpr (fun h => absurd h hi), smul_smul]
        have hne : (s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi
        rw [mul_inv_cancel₀ hne, one_smul]
      have hsi_eq : (s i : ℂ) = inner ℂ (w i) (Matrix.toEuclideanLin S (b i)) := by
        rw [hSbi, inner_smul_right, hw_inner i i,
          ite_eq_left_iff.mpr (fun h => absurd ⟨rfl, hi⟩ h), mul_one]
      have hadj : inner ℂ (w i) (Matrix.toEuclideanLin S (b i)) =
          inner ℂ (Matrix.toEuclideanLin Aᴴ (w i)) (Matrix.toEuclideanLin B (b i)) := by
        have hmul : Matrix.toEuclideanLin S (b i) =
            Matrix.toEuclideanLin A (Matrix.toEuclideanLin B (b i)) := by
          ext k; change ((A * B) *ᵥ _) k = (A *ᵥ (B *ᵥ _)) k
          rw [Matrix.mulVec_mulVec]
        rw [hmul]
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
          Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, Matrix.conjTranspose_apply,
          star_sum, star_mul', star_star]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        simp only [mul_assoc, mul_left_comm]
      have hsi_nn : 0 ≤ s i := Real.sqrt_nonneg _
      have hnorm_si : s i = ‖(s i : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsi_nn]
      change s i ≤ _
      rw [hnorm_si, hsi_eq, hadj]
      exact norm_inner_le_norm (𝕜 := ℂ) _ _
  -- Bound `∑ i, ‖Aᴴ (w i)‖² ≤ (hsNorm A)²` via Bessel, and `∑ i, ‖B (b i)‖² = (hsNorm B)²` via Parseval!
  let act : Finset n := Finset.univ.filter (fun i : n => s i ≠ 0)
  have hact_ortho : Orthonormal ℂ (fun i : {i : n // i ∈ act} => w i.1) := by
    constructor
    · intro i
      have hi : s i.1 ≠ 0 := (Finset.mem_filter.mp i.2).2
      have h1 : inner ℂ (w i.1) (w i.1) = 1 := by simpa [hi] using hw_inner i.1 i.1
      have hre := congr_arg Complex.re h1
      rw [inner_self_eq_norm_sq_to_K, Complex.one_re] at hre
      have hpow_re : ((‖w i.1‖ : ℂ) ^ 2).re = ‖w i.1‖ ^ 2 := by norm_cast
      have hsq : ‖w i.1‖ ^ 2 = 1 := hpow_re.symm.trans hre
      have hn : 0 ≤ ‖w i.1‖ := norm_nonneg _
      nlinarith
    · intro i j hij
      have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      simpa [hne] using hw_inner i.1 j.1
  have hA_sq : ∑ i : n, ‖Matrix.toEuclideanLin Aᴴ (w i)‖ ^ 2 ≤ (hsNorm A) ^ 2 := by
    have hrow : ∀ i : n, ‖Matrix.toEuclideanLin Aᴴ (w i)‖ ^ 2 =
        ∑ k : n, ‖inner ℂ (WithLp.toLp 2 (fun j => A j k)) (w i)‖ ^ 2 := by
      intro i
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 2
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.conjTranspose_apply, EuclideanSpace.inner_eq_star_dotProduct, Pi.star_apply]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    simp_rw [hrow]
    rw [Finset.sum_comm, hsNorm_sq_eq_sum_poly]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k _ => ?_
    let col : EuclideanSpace ℂ n := WithLp.toLp 2 (fun j => A j k)
    have hb := hact_ortho.sum_inner_products_le (s := Finset.univ) col
    have hcol_norm : ‖col‖ ^ 2 = ∑ j : n, ‖A j k‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
    rw [hcol_norm] at hb
    have hsum_act : ∑ i : n, ‖inner ℂ col (w i)‖ ^ 2 =
        ∑ i : {i : n // i ∈ act}, ‖inner ℂ (w i.1) col‖ ^ 2 := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun i : n => s i ≠ 0) Finset.univ)]
      · rw [Finset.sum_subtype act (p := fun i : n => i ∈ act) (by intro _; rfl)]
        refine Finset.sum_congr rfl fun i _ => by rw [norm_inner_symm]
      · intro i _ hnot
        have hi : s i = 0 := by simpa [act] using hnot
        simp [w, hi]
    exact hsum_act.le.trans hb
  have hB_sq : ∑ i : n, ‖Matrix.toEuclideanLin B (b i)‖ ^ 2 = (hsNorm B) ^ 2 := by
    have hrow : ∀ i : n, ‖Matrix.toEuclideanLin B (b i)‖ ^ 2 =
        ∑ k : n, ‖inner ℂ (b i) (WithLp.toLp 2 (fun j => star (B k j)))‖ ^ 2 := by
      intro i
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [norm_inner_symm]
      congr 2
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        EuclideanSpace.inner_eq_star_dotProduct, Pi.star_apply, star_star]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    simp_rw [hrow]
    rw [Finset.sum_comm, hsNorm_sq_eq_sum_poly]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [b.sum_sq_norm_inner_right, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => by simp
  -- Scalar Cauchy–Schwarz: `(∑ x_i y_i)² ≤ (∑ x_i²) (∑ y_i²)`.
  have hcs_sq : (∑ i : n, ‖Matrix.toEuclideanLin Aᴴ (w i)‖ * ‖Matrix.toEuclideanLin B (b i)‖) ^ 2 ≤
      (∑ i : n, ‖Matrix.toEuclideanLin Aᴴ (w i)‖ ^ 2) *
      (∑ i : n, ‖Matrix.toEuclideanLin B (b i)‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hprod_le : (trNorm S) ^ 2 ≤ (hsNorm A * hsNorm B) ^ 2 := by
    have hsum_nn : 0 ≤ ∑ i : n, ‖Matrix.toEuclideanLin Aᴴ (w i)‖ * ‖Matrix.toEuclideanLin B (b i)‖ :=
      Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    calc
      (trNorm S) ^ 2
        ≤ (∑ i : n, ‖Matrix.toEuclideanLin Aᴴ (w i)‖ * ‖Matrix.toEuclideanLin B (b i)‖) ^ 2 :=
          sq_le_sq' (by linarith [trNorm_nonneg S]) htr_le
      _ ≤ (∑ i : n, ‖Matrix.toEuclideanLin Aᴴ (w i)‖ ^ 2) *
            (∑ i : n, ‖Matrix.toEuclideanLin B (b i)‖ ^ 2) := hcs_sq
      _ ≤ (hsNorm A) ^ 2 * (hsNorm B) ^ 2 := by
          rw [hB_sq]
          exact mul_le_mul_of_nonneg_right hA_sq (sq_nonneg _)
      _ = (hsNorm A * hsNorm B) ^ 2 := by ring
  have h1 := trNorm_nonneg S
  have h2 : 0 ≤ hsNorm A * hsNorm B := mul_nonneg (hsNorm_nonneg_poly A) (hsNorm_nonneg_poly B)
  nlinarith

lemma trNorm_self_mul_conj_sub_le (V W : Matrix n n ℂ)
    (hV : hsNorm V = 1) (hW : hsNorm W = 1) :
    trNorm (V * Vᴴ - W * Wᴴ) ≤ 2 * hsNorm (V - W) := by
  have hsplit : V * Vᴴ - W * Wᴴ = (V - W) * Vᴴ + W * (V - W)ᴴ := by
    rw [Matrix.sub_mul, Matrix.conjTranspose_sub, Matrix.mul_sub]
    abel
  rw [hsplit]
  calc
    trNorm ((V - W) * Vᴴ + W * (V - W)ᴴ)
      ≤ trNorm ((V - W) * Vᴴ) + trNorm (W * (V - W)ᴴ) := trNorm_add_le _ _
    _ ≤ hsNorm (V - W) * hsNorm Vᴴ + hsNorm W * hsNorm (V - W)ᴴ :=
        add_le_add (trNorm_mul_le_hsNorm_mul_hsNorm _ _) (trNorm_mul_le_hsNorm_mul_hsNorm _ _)
    _ = 2 * hsNorm (V - W) := by
        rw [hsNorm_conjTranspose_poly, hsNorm_conjTranspose_poly, hV, hW]; ring

/-- Explicit complex Householder doubled unitary sending any unit vector `u` to any unit vector `v`. -/
lemma householder_unitary_exists (u v : Matrix n n ℂ) (hu : hsNorm u = 1) (hv : hsNorm v = 1) :
    ∃ Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ, IsDoubledUnitary Φ ∧ Φ u = v := by
  let z : ℂ := hsInner u v
  let ω : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)
  have hω_norm : ‖ω‖ = 1 := by
    by_cases hz : z = 0
    · simp [ω, hz]
    · simp only [ω, ite_eq_right_iff.mpr (fun h => absurd h hz), norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr hz), div_self (norm_ne_zero_iff.mpr hz)]
  have hω_mul : star ω * ω = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hω_norm]; simp
  have hω_mul' : ω * star ω = 1 := by rw [mul_comm]; exact hω_mul
  have hω_z : star ω * z = (‖z‖ : ℂ) := by
    by_cases hz : z = 0
    · simp [ω, hz]
    · simp only [ω, ite_eq_right_iff.mpr (fun h => absurd h hz), map_div₀, Complex.star_def,
        Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul', sq]
      have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      field_simp [hnz]
  let v' : Matrix n n ℂ := star ω • v
  have hv'_inner : hsInner u v' = (‖z‖ : ℂ) := by
    simp only [v', hsInner, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    exact hω_z
  have hu_self : hsInner u u = 1 := by
    have hre : (hsInner u u).re = 1 := by
      have := congr_arg (fun x => x ^ 2) hu
      rw [hsNorm_sq_eq_sum_poly, ← trace_conj_mul_re_eq_sum_poly] at this
      simpa [hsInner] using this
    have him : (hsInner u u).im = 0 := by
      have hconj : star (hsInner u u) = hsInner u u := by
        simp [hsInner, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul]
      have := congr_arg Complex.im hconj
      simp at this
      linarith
    exact Complex.ext hre him
  have hv'_self : hsInner v' v' = 1 := by
    have hv_self : hsInner v v = 1 := by
      have hre : (hsInner v v).re = 1 := by
        have := congr_arg (fun x => x ^ 2) hv
        rw [hsNorm_sq_eq_sum_poly, ← trace_conj_mul_re_eq_sum_poly] at this
        simpa [hsInner] using this
      have him : (hsInner v v).im = 0 := by
        have hconj : star (hsInner v v) = hsInner v v := by
          simp [hsInner, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul]
        have := congr_arg Complex.im hconj
        simp at this
        linarith
      exact Complex.ext hre him
    have hstep : hsInner v' v' = (ω * star ω) * hsInner v v := by
      simp only [v', hsInner, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, Matrix.trace_smul, smul_eq_mul, star_star]
      ring
    rw [hstep, hω_mul', one_mul, hv_self]
  let d : Matrix n n ℂ := u - v'
  by_cases hd : d = 0
  · have huv' : u = v' := sub_eq_zero.mp hd
    refine ⟨ω • LinearMap.id, ?_, ?_⟩
    · intro X Y
      have hstep : hsInner (ω • X) (ω • Y) = (star ω * ω) * hsInner X Y := by
        simp only [hsInner, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, Matrix.trace_smul, smul_eq_mul]
        ring
      change hsInner (ω • X) (ω • Y) = hsInner X Y
      rw [hstep, hω_mul, one_mul]
    · simp only [LinearMap.smul_apply, LinearMap.id_apply, huv', v', smul_smul, hω_mul', one_smul]
  · have hr_pos : 0 < (hsNorm d) ^ 2 := by
      have hne : hsNorm d ≠ 0 := (hsNorm_eq_zero_iff_poly d).not.mpr hd
      exact sq_pos_of_ne_zero hne
    let r : ℝ := (hsNorm d) ^ 2
    have hd_self : hsInner d d = (r : ℂ) := by
      have hre : (hsInner d d).re = r := by
        simp only [r, hsNorm_sq_eq_sum_poly, ← trace_conj_mul_re_eq_sum_poly, hsInner]
      have him : (hsInner d d).im = 0 := by
        have hconj : star (hsInner d d) = hsInner d d := by
          simp [hsInner, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul]
        have := congr_arg Complex.im hconj
        simp at this
        linarith
      exact Complex.ext hre him
    have hv'u : hsInner v' u = (‖z‖ : ℂ) := by
      have hconj : star (hsInner u v') = hsInner v' u := by
        simp [hsInner, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul]
      rw [← hconj, hv'_inner, Complex.star_def, Complex.conj_ofReal]
    have hdu : hsInner d u = 1 - (‖z‖ : ℂ) := by
      simp only [d, hsInner, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub]
      rw [show (uᴴ * u).trace = hsInner u u from rfl, show (v'ᴴ * u).trace = hsInner v' u from rfl,
        hu_self, hv'u]
    have hr_val : (r : ℂ) = 2 * (1 - (‖z‖ : ℂ)) := by
      rw [← hd_self]
      simp only [d, hsInner, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.trace_sub]
      rw [show (uᴴ * u).trace = hsInner u u from rfl, show (uᴴ * v').trace = hsInner u v' from rfl,
        show (v'ᴴ * u).trace = hsInner v' u from rfl, show (v'ᴴ * v').trace = hsInner v' v' from rfl,
        hu_self, hv'_inner, hv'u, hv'_self]
      ring
    let Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
      { toFun := fun X => ω • (X - (((2 / r : ℝ) : ℂ) * hsInner d X) • d)
        map_add' := fun X Y => by
          have hadd : hsInner d (X + Y) = hsInner d X + hsInner d Y := by
            simp [hsInner, Matrix.mul_add, Matrix.trace_add]
          rw [hadd, mul_add, add_smul, ← smul_add]
          congr 1; abel
        map_smul' := fun c X => by
          have hsmul : hsInner d (c • X) = c * hsInner d X := by
            simp [hsInner, Matrix.trace_smul]
          simp only [RingHom.id_apply, hsmul]
          rw [← mul_assoc, mul_comm (((2 / r : ℝ) : ℂ)) c, mul_assoc, ← smul_smul,
            ← smul_sub, smul_comm] }
    refine ⟨Φ, ?_, ?_⟩
    · intro X Y
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have hlin : ∀ (A B : Matrix n n ℂ) (α β : ℂ),
          hsInner (A - α • d) (B - β • d) =
            hsInner A B - star α * hsInner d B - β * star (hsInner d A) + star α * β * (r : ℂ) := by
        intro A B α β
        have hAd : hsInner A d = star (hsInner d A) := by
          simp [hsInner, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul]
        simp only [hsInner, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.sub_mul,
          Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
          smul_eq_mul]
        rw [show (dᴴ * d).trace = hsInner d d from rfl, hd_self,
          show (Aᴴ * d).trace = hsInner A d from rfl, hAd, show hsInner d A = (dᴴ * A).trace from rfl]
        ring
      have hω_out : hsInner (Φ X) (Φ Y) =
          hsInner (X - (((2 / r : ℝ) : ℂ) * hsInner d X) • d)
            (Y - (((2 / r : ℝ) : ℂ) * hsInner d Y) • d) := by
        have hstep : hsInner (ω • (X - (((2 / r : ℝ) : ℂ) * hsInner d X) • d))
            (ω • (Y - (((2 / r : ℝ) : ℂ) * hsInner d Y) • d)) =
            (star ω * ω) * hsInner (X - (((2 / r : ℝ) : ℂ) * hsInner d X) • d)
              (Y - (((2 / r : ℝ) : ℂ) * hsInner d Y) • d) := by
          simp only [hsInner, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul, Matrix.trace_smul, smul_eq_mul]
          ring
        change hsInner (ω • (X - (((2 / r : ℝ) : ℂ) * hsInner d X) • d))
            (ω • (Y - (((2 / r : ℝ) : ℂ) * hsInner d Y) • d)) = _
        rw [hstep, hω_mul, one_mul]
      rw [hω_out, hlin]
      have hstar2 : star (((2 / r : ℝ) : ℂ) * hsInner d X) = ((2 / r : ℝ) : ℂ) * star (hsInner d X) := by
        rw [star_mul', Complex.star_def, Complex.conj_ofReal, mul_comm]
      rw [hstar2]
      have h2r : ((2 / r : ℝ) : ℂ) = 2 / (r : ℂ) := by push_cast; rfl
      rw [h2r]
      field_simp [hr_ne]
      ring
    · simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, hdu]
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have hcoeff : ((2 / r : ℝ) : ℂ) * (1 - (‖z‖ : ℂ)) = 1 := by
        have h2r : ((2 / r : ℝ) : ℂ) = 2 / (r : ℂ) := by push_cast; rfl
        rw [h2r]
        have hne : (2 : ℂ) * (1 - (‖z‖ : ℂ)) ≠ 0 := hr_val ▸ hr_ne
        calc
          2 / (r : ℂ) * (1 - (‖z‖ : ℂ)) = (2 * (1 - (‖z‖ : ℂ))) / (r : ℂ) := by ring
          _ = (r : ℂ) / (r : ℂ) := by rw [← hr_val]
          _ = 1 := div_self hr_ne
      rw [hcoeff, one_smul]
      have hud : u - d = v' := by simp [d]
      rw [hud]
      simp only [v', smul_smul, hω_mul', one_smul]

end VectorizationAndHS

/-! ### Section 2: Tensor lifting `liftSuperOp`, marginal preservation, and vacuum support -/

section TensorLifting

private def splitCfg {d q : ℕ} {Λ S : Finset (Site d)} (hS : S ⊆ Λ) :
    Config d q Λ ≃ Config d q S × Config d q (Λ \ S) where
  toFun c := (fun x => c ⟨x.1, hS x.2⟩, fun y => c ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)
  invFun p := mergeConfig p.1 p.2
  left_inv c := by funext i; simp only [mergeConfig]; split_ifs <;> rfl
  right_inv p := by
    ext x
    · simp [mergeConfig, x.2]
    · have hx : x.1 ∉ S := (Finset.mem_sdiff.mp x.2).2; simp [mergeConfig, hx]

private lemma splitCfg_mergeConfig {d q : ℕ} {Λ S : Finset (Site d)} (hS : S ⊆ Λ)
    (x : Config d q S) (a : Config d q (Λ \ S)) :
    splitCfg hS (mergeConfig x a) = (x, a) := (splitCfg hS).right_inv (x, a)

private lemma mergeConfig_splitCfg {d q : ℕ} {Λ S : Finset (Site d)} (hS : S ⊆ Λ)
    (c : Config d q Λ) :
    mergeConfig (splitCfg hS c).1 (splitCfg hS c).2 = c := (splitCfg hS).left_inv c

/-- Extract the `(a, b)` block on `S` of `M : Op d q Λ` for exterior configs `a, b : Config d q (Λ \ S)`. -/
private def opSlice {d q : ℕ} {Λ S : Finset (Site d)} (M : Op d q Λ)
    (a b : Config d q (Λ \ S)) : Op d q S :=
  Matrix.of fun x y => M (mergeConfig x a) (mergeConfig y b)

/-- Lift a local superoperator `Φ₀ : SuperOp d q S` to `Φ₀ ⊗ Id_{Λ \ S} : SuperOp d q Λ`. -/
private def liftSuperOp {d q : ℕ} {Λ S : Finset (Site d)} (hS : S ⊆ Λ)
    (Φ₀ : SuperOp d q S) : SuperOp d q Λ where
  toFun M := Matrix.of fun u v =>
    Φ₀ (opSlice M ((splitCfg hS u).2) ((splitCfg hS v).2))
      ((splitCfg hS u).1) ((splitCfg hS v).1)
  map_add' M₁ M₂ := by
    ext u v
    have hsl : ∀ (a b : Config d q (Λ \ S)),
        opSlice (S := S) (M₁ + M₂) a b = opSlice (S := S) M₁ a b + opSlice (S := S) M₂ a b := by
      intro a b; ext x y; rfl
    simp only [Matrix.of_apply, Matrix.add_apply, hsl, map_add]
  map_smul' c M := by
    ext u v
    have hsl : ∀ (a b : Config d q (Λ \ S)),
        opSlice (S := S) (c • M) a b = c • opSlice (S := S) M a b := by
      intro a b; ext x y; rfl
    simp only [Matrix.of_apply, Matrix.smul_apply, hsl, map_smul, RingHom.id_apply]

private lemma embedOp_mul_embedOp_sdiff {d q : ℕ} {Λ S : Finset (Site d)} (hS : S ⊆ Λ)
    (A : Op d q S) (B : Op d q (Λ \ S)) (u v : Config d q Λ) :
    (embedOp hS A * embedOp (Finset.sdiff_subset (s := Λ) (t := S)) B) u v =
      A ((splitCfg hS u).1) ((splitCfg hS v).1) * B ((splitCfg hS u).2) ((splitCfg hS v).2) := by
  simp only [Matrix.mul_apply, embedOp, Matrix.of_apply]
  let c₀ : Config d q Λ := mergeConfig (splitCfg hS v).1 (splitCfg hS u).2
  rw [Finset.sum_eq_single c₀]
  · have h1 : ∀ i : Λ, i.1 ∉ S → u i = c₀ i := fun i hi => by
      simp [c₀, mergeConfig, hi, splitCfg]
    have h2 : ∀ i : Λ, i.1 ∉ Λ \ S → c₀ i = v i := fun i hi => by
      have hiS : i.1 ∈ S := by by_contra hnot; exact hi (Finset.mem_sdiff.mpr ⟨i.2, hnot⟩)
      simp [c₀, mergeConfig, hiS, splitCfg]
    rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
      ite_eq_left_iff.mpr (fun hn => absurd h2 hn)]
    congr 1
    · congr 1; funext x; simp [c₀, mergeConfig, x.2, splitCfg]
    · congr 1; funext y
      have hy : y.1 ∉ S := (Finset.mem_sdiff.mp y.2).2
      simp [c₀, mergeConfig, hy, splitCfg]
  · intro c _ hne
    by_cases h1 : ∀ i : Λ, i.1 ∉ S → u i = c i
    · have h2 : ¬∀ i : Λ, i.1 ∉ Λ \ S → c i = v i := by
        intro h2; apply hne; funext i
        by_cases hi : i.1 ∈ S
        · have hi' : i.1 ∉ Λ \ S := fun h => (Finset.mem_sdiff.mp h).2 hi
          simp [c₀, mergeConfig, hi, splitCfg, h2 i hi']
        · simp [c₀, mergeConfig, hi, splitCfg, (h1 i hi).symm]
      rw [ite_eq_right_iff.mpr (fun h => absurd h h2), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma liftSuperOp_supportedIn {d q : ℕ} {Λ S : Finset (Site d)} (hS : S ⊆ Λ)
    (Φ₀ : SuperOp d q S) : SuperOpSupportedIn S hS (liftSuperOp hS Φ₀) := by
  refine ⟨Φ₀, fun A B => ?_⟩
  ext u v
  rw [embedOp_mul_embedOp_sdiff hS (Φ₀ A) B u v]
  simp only [liftSuperOp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  have hsl : opSlice (embedOp hS A * embedOp Finset.sdiff_subset B)
      (splitCfg hS u).2 (splitCfg hS v).2 =
      B (splitCfg hS u).2 (splitCfg hS v).2 • A := by
    ext x y
    simp only [opSlice, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      embedOp_mul_embedOp_sdiff hS A B, splitCfg_mergeConfig hS, mul_comm]
  rw [hsl, map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]

private lemma liftSuperOp_apply_prod {d q : ℕ} {Λ S : Finset (Site d)} (hS : S ⊆ Λ)
    (Φ₀ : SuperOp d q S) (A : Op d q S) (B : Op d q (Λ \ S)) :
    liftSuperOp hS Φ₀ (embedOp hS A * embedOp Finset.sdiff_subset B) =
      embedOp hS (Φ₀ A) * embedOp Finset.sdiff_subset B := by
  ext u v
  rw [embedOp_mul_embedOp_sdiff hS (Φ₀ A) B u v]
  simp only [liftSuperOp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  have hsl : opSlice (embedOp hS A * embedOp Finset.sdiff_subset B)
      (splitCfg hS u).2 (splitCfg hS v).2 =
      B (splitCfg hS u).2 (splitCfg hS v).2 • A := by
    ext x y
    simp only [opSlice, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      embedOp_mul_embedOp_sdiff hS A B, splitCfg_mergeConfig hS, mul_comm]
  rw [hsl, map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]

private lemma eq_liftSuperOp_of_supportedIn {d q : ℕ} {Λ S : Finset (Site d)} (hS : S ⊆ Λ)
    {Ψ : SuperOp d q Λ} {Φ₀ : SuperOp d q S}
    (hΨ : ∀ (A : Op d q S) (B : Op d q (Λ \ S)),
      Ψ (embedOp hS A * embedOp Finset.sdiff_subset B) =
        embedOp hS (Φ₀ A) * embedOp Finset.sdiff_subset B) :
    Ψ = liftSuperOp hS Φ₀ := by
  ext M u v
  have hM : M = ∑ a : Config d q (Λ \ S), ∑ b : Config d q (Λ \ S),
      embedOp hS (opSlice M a b) * embedOp Finset.sdiff_subset (Matrix.single a b (1 : ℂ)) := by
    ext c e
    simp only [Matrix.sum_apply, embedOp_mul_embedOp_sdiff hS]
    rw [Finset.sum_eq_single (splitCfg hS c).2]
    · rw [Finset.sum_eq_single (splitCfg hS e).2]
      · simp only [Matrix.single, ite_true, and_self, mul_one, opSlice, Matrix.of_apply,
          mergeConfig_splitCfg hS]
      · intro b _ hbe
        simp [Matrix.single, hbe]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ hac
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [Matrix.single, hac]
    · intro h; exact absurd (Finset.mem_univ _) h
  conv_lhs => rw [hM]
  conv_rhs => rw [hM]
  simp only [map_sum, hΨ, liftSuperOp_apply_prod]

private lemma hsInner_eq_sum_opSlice {d q : ℕ} {Λ S : Finset (Site d)} (hS : S ⊆ Λ)
    (X Y : Op d q Λ) :
    hsInner X Y = ∑ a : Config d q (Λ \ S), ∑ b : Config d q (Λ \ S),
      hsInner (opSlice X a b) (opSlice Y a b) := by
  simp only [hsInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    opSlice, Matrix.of_apply]
  rw [← Equiv.sum_comp (splitCfg hS).symm, Fintype.sum_prod_type]
  conv_lhs =>
    arg 2; ext y
    arg 2; ext b
    rw [← Equiv.sum_comp (splitCfg hS).symm, Fintype.sum_prod_type]
  change ∑ y : Config d q S, ∑ b : Config d q (Λ \ S),
      ∑ x : Config d q S, ∑ a : Config d q (Λ \ S),
        star (X (mergeConfig x a) (mergeConfig y b)) * Y (mergeConfig x a) (mergeConfig y b) =
      ∑ a : Config d q (Λ \ S), ∑ b : Config d q (Λ \ S),
        ∑ y : Config d q S, ∑ x : Config d q S,
          star (X (mergeConfig x a) (mergeConfig y b)) * Y (mergeConfig x a) (mergeConfig y b)
  trans ∑ y : Config d q S, ∑ x : Config d q S, ∑ b : Config d q (Λ \ S), ∑ a : Config d q (Λ \ S),
      star (X (mergeConfig x a) (mergeConfig y b)) * Y (mergeConfig x a) (mergeConfig y b)
  · exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
  trans ∑ y : Config d q S, ∑ x : Config d q S, ∑ a : Config d q (Λ \ S), ∑ b : Config d q (Λ \ S),
      star (X (mergeConfig x a) (mergeConfig y b)) * Y (mergeConfig x a) (mergeConfig y b)
  · exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
  trans ∑ y : Config d q S, ∑ a : Config d q (Λ \ S), ∑ x : Config d q S, ∑ b : Config d q (Λ \ S),
      star (X (mergeConfig x a) (mergeConfig y b)) * Y (mergeConfig x a) (mergeConfig y b)
  · exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  trans ∑ y : Config d q S, ∑ b : Config d q (Λ \ S), ∑ x : Config d q S,
      star (X (mergeConfig x a) (mergeConfig y b)) * Y (mergeConfig x a) (mergeConfig y b)
  · exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
  exact Finset.sum_comm

private lemma opSlice_liftSuperOp {d q : ℕ} {Λ S : Finset (Site d)} (hS : S ⊆ Λ)
    (Φ₀ : SuperOp d q S) (M : Op d q Λ) (a b : Config d q (Λ \ S)) :
    opSlice (liftSuperOp hS Φ₀ M) a b = Φ₀ (opSlice M a b) := by
  ext x y
  simp only [opSlice, liftSuperOp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    splitCfg_mergeConfig hS]

private lemma liftSuperOp_isDoubledUnitary {d q : ℕ} {Λ S : Finset (Site d)} (hS : S ⊆ Λ)
    {Φ₀ : SuperOp d q S} (hU : IsDoubledUnitary Φ₀) :
    IsDoubledUnitary (liftSuperOp hS Φ₀) := by
  intro X Y
  rw [hsInner_eq_sum_opSlice hS, hsInner_eq_sum_opSlice hS]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [opSlice_liftSuperOp, opSlice_liftSuperOp]
  exact hU _ _

private lemma superOpHSNorm_liftSuperOp {d q : ℕ} {Λ S : Finset (Site d)} (hS : S ⊆ Λ)
    (Φ₀ : SuperOp d q S) :
    superOpHSNorm (liftSuperOp hS Φ₀) = superOpHSNorm Φ₀ := by
  have : Nonempty (Config d q Λ) := ⟨fun _ => 0⟩
  have : Nonempty (Config d q S) := ⟨fun _ => 0⟩
  have hge : superOpHSNorm Φ₀ ≤ superOpHSNorm (liftSuperOp hS Φ₀) := by
    rw [superOpHSNorm_eq_opNorm_vecMat, superOpHSNorm_eq_opNorm_vecMat]
    unfold opNorm; rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    let A : Op d q S := vecToMat v
    let B : Op d q (Λ \ S) := Matrix.single (fun _ => 0) (fun _ => 0) (1 : ℂ)
    let M : Op d q Λ := embedOp hS A * embedOp Finset.sdiff_subset B
    have hM_norm : hsNorm M = ‖v‖ := by
      have hsq : (hsNorm M) ^ 2 = ‖v‖ ^ 2 := by
        have h1 : (hsNorm M) ^ 2 = (hsInner M M).re := by
          rw [hsNorm_sq_eq_sum_poly, ← trace_conj_mul_re_eq_sum_poly]; rfl
        rw [h1, hsInner_eq_sum_opSlice hS]
        have hsl : ∀ a b, opSlice M a b = (if a = (fun _ => 0) ∧ b = (fun _ => 0) then A else 0) := by
          intro a b; ext x y
          simp only [opSlice, Matrix.of_apply, M, embedOp_mul_embedOp_sdiff hS,
            splitCfg_mergeConfig hS]
          by_cases h : a = (fun _ => 0) ∧ b = (fun _ => 0)
          · rcases h with ⟨rfl, rfl⟩; simp [B, Matrix.single]
          · have hne : ¬((fun _ : ↥(Λ \ S) => (0 : Fin (2 ^ q))) = a ∧
                (fun _ : ↥(Λ \ S) => (0 : Fin (2 ^ q))) = b) := fun h' => h ⟨h'.1.symm, h'.2.symm⟩
            simp [B, Matrix.single, h, hne]
        simp_rw [hsl]
        rw [Complex.re_sum]
        rw [Finset.sum_eq_single (fun _ => 0)]
        · rw [Complex.re_sum, Finset.sum_eq_single (fun _ => 0)]
          · simp only [ite_true, and_self]
            rw [show (hsInner A A).re = (hsNorm A) ^ 2 from by
              rw [hsNorm_sq_eq_sum_poly, ← trace_conj_mul_re_eq_sum_poly]; rfl,
              ← norm_matToVec A, matToVec_vecToMat]
          · intro b _ hb; simp [hb, hsInner]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a _ ha
          rw [Complex.re_sum]
          exact Finset.sum_eq_zero fun b _ => by simp [ha, hsInner]
        · intro h; exact absurd (Finset.mem_univ _) h
      nlinarith [hsNorm_nonneg_poly M, norm_nonneg v]
    have hΦM_norm : hsNorm (liftSuperOp hS Φ₀ M) = ‖Matrix.toEuclideanLin (vecMat Φ₀) v‖ := by
      have hsq : (hsNorm (liftSuperOp hS Φ₀ M)) ^ 2 = ‖Matrix.toEuclideanLin (vecMat Φ₀) v‖ ^ 2 := by
        have h1 : (hsNorm (liftSuperOp hS Φ₀ M)) ^ 2 = (hsInner (liftSuperOp hS Φ₀ M) (liftSuperOp hS Φ₀ M)).re := by
          rw [hsNorm_sq_eq_sum_poly, ← trace_conj_mul_re_eq_sum_poly]; rfl
        rw [h1, hsInner_eq_sum_opSlice hS]
        have hsl : ∀ a b, opSlice (liftSuperOp hS Φ₀ M) a b =
            (if a = (fun _ => 0) ∧ b = (fun _ => 0) then Φ₀ A else 0) := by
          intro a b
          rw [opSlice_liftSuperOp]
          have hslM : opSlice M a b = (if a = (fun _ => 0) ∧ b = (fun _ => 0) then A else 0) := by
            ext p r
            simp only [opSlice, Matrix.of_apply, M, embedOp_mul_embedOp_sdiff hS,
              splitCfg_mergeConfig hS]
            by_cases h : a = (fun _ => 0) ∧ b = (fun _ => 0)
            · rcases h with ⟨rfl, rfl⟩; simp [B, Matrix.single]
            · have hne : ¬((fun _ : ↥(Λ \ S) => (0 : Fin (2 ^ q))) = a ∧
                  (fun _ : ↥(Λ \ S) => (0 : Fin (2 ^ q))) = b) := fun h' => h ⟨h'.1.symm, h'.2.symm⟩
              simp [B, Matrix.single, h, hne]
          rw [hslM]
          by_cases h : a = (fun _ => 0) ∧ b = (fun _ => 0)
          · simp [h]
          · simp [h]
        simp_rw [hsl]
        rw [Complex.re_sum, Finset.sum_eq_single (fun _ => 0)]
        · rw [Complex.re_sum, Finset.sum_eq_single (fun _ => 0)]
          · simp only [ite_true, and_self]
            rw [show (hsInner (Φ₀ A) (Φ₀ A)).re = (hsNorm (Φ₀ A)) ^ 2 from by
              rw [hsNorm_sq_eq_sum_poly, ← trace_conj_mul_re_eq_sum_poly]; rfl,
              ← norm_matToVec (Φ₀ A), ← toEuclideanLin_vecMat, matToVec_vecToMat]
          · intro b _ hb; simp [hb, hsInner]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a _ ha
          rw [Complex.re_sum]; exact Finset.sum_eq_zero fun b _ => by simp [ha, hsInner]
        · intro h; exact absurd (Finset.mem_univ _) h
      nlinarith [hsNorm_nonneg_poly (liftSuperOp hS Φ₀ M), norm_nonneg (Matrix.toEuclideanLin (vecMat Φ₀) v)]
    change ‖Matrix.toEuclideanLin (vecMat Φ₀) v‖ ≤
      ‖(Matrix.toEuclideanLin (vecMat (liftSuperOp hS Φ₀))).toContinuousLinearMap‖ * ‖v‖
    rw [← hΦM_norm, ← hM_norm, ← norm_matToVec M, ← norm_matToVec (liftSuperOp hS Φ₀ M),
      ← toEuclideanLin_vecMat]
    exact ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin (vecMat (liftSuperOp hS Φ₀))).toContinuousLinearMap _
  have hle : superOpHSNorm (liftSuperOp hS Φ₀) ≤ superOpHSNorm Φ₀ := by
    rw [superOpHSNorm_eq_opNorm_vecMat, superOpHSNorm_eq_opNorm_vecMat]
    unfold opNorm; rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    let M : Op d q Λ := vecToMat v
    change ‖Matrix.toEuclideanLin (vecMat (liftSuperOp hS Φ₀)) v‖ ≤
      ‖(Matrix.toEuclideanLin (vecMat Φ₀)).toContinuousLinearMap‖ * ‖v‖
    have hsq : ‖Matrix.toEuclideanLin (vecMat (liftSuperOp hS Φ₀)) v‖ ^ 2 ≤
        (‖(Matrix.toEuclideanLin (vecMat Φ₀)).toContinuousLinearMap‖ * ‖v‖) ^ 2 := by
      have hvM : v = matToVec M := (matToVec_vecToMat v).symm
      rw [hvM, toEuclideanLin_vecMat, norm_matToVec, norm_matToVec]
      have hL : (hsNorm (liftSuperOp hS Φ₀ M)) ^ 2 =
          ∑ a : Config d q (Λ \ S), ∑ b : Config d q (Λ \ S), (hsNorm (Φ₀ (opSlice M a b))) ^ 2 := by
        have h1 : (hsNorm (liftSuperOp hS Φ₀ M)) ^ 2 =
            (hsInner (liftSuperOp hS Φ₀ M) (liftSuperOp hS Φ₀ M)).re := by
          rw [hsNorm_sq_eq_sum_poly, ← trace_conj_mul_re_eq_sum_poly]; rfl
        rw [h1, hsInner_eq_sum_opSlice hS, Complex.re_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [opSlice_liftSuperOp, hsNorm_sq_eq_sum_poly, ← trace_conj_mul_re_eq_sum_poly]; rfl
      have hR : (hsNorm M) ^ 2 =
          ∑ a : Config d q (Λ \ S), ∑ b : Config d q (Λ \ S), (hsNorm (opSlice M a b)) ^ 2 := by
        have h1 : (hsNorm M) ^ 2 = (hsInner M M).re := by
          rw [hsNorm_sq_eq_sum_poly, ← trace_conj_mul_re_eq_sum_poly]; rfl
        rw [h1, hsInner_eq_sum_opSlice hS, Complex.re_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hsNorm_sq_eq_sum_poly, ← trace_conj_mul_re_eq_sum_poly]; rfl
      rw [hL, mul_pow, hR, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      have hstep : hsNorm (Φ₀ (opSlice M a b)) ≤
          ‖(Matrix.toEuclideanLin (vecMat Φ₀)).toContinuousLinearMap‖ * hsNorm (opSlice M a b) := by
        rw [← norm_matToVec (Φ₀ _), ← toEuclideanLin_vecMat, ← norm_matToVec (opSlice M a b)]
        exact ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin (vecMat Φ₀)).toContinuousLinearMap _
      have hprod_nn : 0 ≤ ‖(Matrix.toEuclideanLin (vecMat Φ₀)).toContinuousLinearMap‖ *
          hsNorm (opSlice M a b) := mul_nonneg (norm_nonneg _) (hsNorm_nonneg_poly _)
      rw [← mul_pow]
      exact sq_le_sq' (by linarith [hsNorm_nonneg_poly (Φ₀ (opSlice M a b))]) hstep
    have h1 := norm_nonneg (Matrix.toEuclideanLin (vecMat (liftSuperOp hS Φ₀)) v)
    have h2 : 0 ≤ ‖(Matrix.toEuclideanLin (vecMat Φ₀)).toContinuousLinearMap‖ * ‖v‖ :=
      mul_nonneg (norm_nonneg _) (norm_nonneg v)
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq h1, Real.sqrt_sq h2] at hsqrt
  exact le_antisymm hle hge

/-- **Marginal preservation under localized doubled unitaries (4-line proof):**
for any `IsDoubledUnitary Φ₀` on `S ⊆ Λ` and any `M : Op d q Λ`,
`partialTrace (X := Λ \ S) ((liftSuperOp hS Φ₀ M) * (liftSuperOp hS Φ₀ M)ᴴ) = partialTrace (M * Mᴴ)`. -/
private lemma partialTrace_liftSuperOp_unitary {d q : ℕ} {Λ S : Finset (Site d)} (hS : S ⊆ Λ)
    {Φ₀ : SuperOp d q S} (hU : IsDoubledUnitary Φ₀) (M : Op d q Λ) :
    partialTrace (X := Λ \ S) ((liftSuperOp hS Φ₀ M) * (liftSuperOp hS Φ₀ M)ᴴ) =
      partialTrace (X := Λ \ S) (M * Mᴴ) := by
  have hmem_sdiff : ∀ s : Site d, s ∈ Λ \ (Λ \ S) ↔ s ∈ S := fun s => by
    rw [Finset.sdiff_sdiff_eq_self hS]
  let eS : Config d q S ≃ Config d q (Λ \ (Λ \ S)) :=
    { toFun := fun f y => f ⟨y.1, (hmem_sdiff y.1).mp y.2⟩
      invFun := fun g x => g ⟨x.1, (hmem_sdiff x.1).mpr x.2⟩
      left_inv := fun _ => by funext x; rfl
      right_inv := fun _ => by funext y; rfl }
  have hmerge_eq : ∀ (x : Config d q S) (a : Config d q (Λ \ S)),
      mergeConfig a (eS x) = mergeConfig x a := by
    intro x a; funext i
    simp only [mergeConfig]
    by_cases hi : i.1 ∈ S
    · have hi' : i.1 ∉ Λ \ S := fun h => (Finset.mem_sdiff.mp h).2 hi
      simp [hi, hi', eS]
    · have hi' : i.1 ∈ Λ \ S := Finset.mem_sdiff.mpr ⟨i.2, hi⟩
      simp [hi, hi']
  have hpt_hs : ∀ (N : Op d q Λ) (a b : Config d q (Λ \ S)),
      partialTrace (X := Λ \ S) (N * Nᴴ) a b =
        ∑ c : Config d q (Λ \ S), hsInner (opSlice N b c) (opSlice N a c) := by
    intro N a b
    simp only [partialTrace, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [← Equiv.sum_comp eS]
    simp_rw [hmerge_eq]
    conv_lhs =>
      arg 2; ext x
      rw [← Equiv.sum_comp (splitCfg hS).symm, Fintype.sum_prod_type]
    change ∑ x : Config d q S, ∑ y : Config d q S, ∑ c : Config d q (Λ \ S),
        N (mergeConfig x a) (mergeConfig y c) * star (N (mergeConfig x b) (mergeConfig y c)) = _
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [hsInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      opSlice, Matrix.of_apply]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => mul_comm _ _
  ext a b
  rw [hpt_hs, hpt_hs]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [opSlice_liftSuperOp, opSlice_liftSuperOp]
  exact hU _ _

/-- If `M : Op d q Λ` is fixed by `bellProj i` (`twirlOp {i}`) for every `i ∈ Λ \ S`,
then `M = embedOp hS M₀` for an explicit `M₀ : Op d q S`. -/
lemma embedOp_of_bellProj_fixed {d q : ℕ} {Λ S : Finset (Site d)} (hS : S ⊆ Λ)
    {M : Op d q Λ} (hfix : ∀ i ∈ Λ \ S, bellProj i M = M) :
    ∃ M₀ : Op d q S, M = embedOp hS M₀ := by
  -- From `twirlOp {x} M = M`, for any `x ∈ Λ \ S`:
  -- (a) `a x ≠ b x → M a b = 0`; (b) updating both `a` and `b` at `x` to `0` preserves `M a b`.
  have hsingle : ∀ (x : Site d) (hx : x ∈ Λ \ S) (a b : Config d q Λ),
      (a ⟨x, (Finset.mem_sdiff.mp hx).1⟩ ≠ b ⟨x, (Finset.mem_sdiff.mp hx).1⟩ → M a b = 0) ∧
      (a ⟨x, (Finset.mem_sdiff.mp hx).1⟩ = b ⟨x, (Finset.mem_sdiff.mp hx).1⟩ →
        M a b = M (Function.update a ⟨x, (Finset.mem_sdiff.mp hx).1⟩ 0)
                  (Function.update b ⟨x, (Finset.mem_sdiff.mp hx).1⟩ 0)) := by
    intro x hx a b
    have hxΛ : x ∈ Λ := (Finset.mem_sdiff.mp hx).1
    have htw : twirlOp {x} M = M := hfix x hx
    constructor
    · intro hne
      have h := congr_fun (congr_fun htw a) b
      rw [← h]
      simp only [twirlOp, embedOp, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      have hnot : ¬∀ i : Λ, i.1 ∉ Λ \ {x} → a i = b i := by
        intro hall
        exact hne (hall ⟨x, hxΛ⟩ (by simp))
      rw [ite_eq_right_iff.mpr (fun hn => absurd hn hnot), mul_zero]
    · intro heq
      let a' := Function.update a ⟨x, hxΛ⟩ (0 : Fin (2 ^ q))
      let b' := Function.update b ⟨x, hxΛ⟩ (0 : Fin (2 ^ q))
      have ha_eq : M a b = twirlOp {x} M a b := (congr_fun (congr_fun htw a) b).symm
      have ha'_eq : M a' b' = twirlOp {x} M a' b' := (congr_fun (congr_fun htw a') b').symm
      rw [ha_eq, ha'_eq]
      simp only [twirlOp, embedOp, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      have hc1 : ∀ i : Λ, i.1 ∉ Λ \ {x} → a i = b i := by
        intro i hi
        have hix : i.1 = x := by
          by_contra hne; exact hi (Finset.mem_sdiff.mpr ⟨i.2, by simpa using hne⟩)
        have hi_eq : i = ⟨x, hxΛ⟩ := Subtype.ext hix
        rw [hi_eq]; exact heq
      have hc2 : ∀ i : Λ, i.1 ∉ Λ \ {x} → a' i = b' i := by
        intro i hi
        have hix : i.1 = x := by
          by_contra hne; exact hi (Finset.mem_sdiff.mpr ⟨i.2, by simpa using hne⟩)
        have hi_eq : i = ⟨x, hxΛ⟩ := Subtype.ext hix
        simp [a', b', hi_eq]
      rw [ite_eq_left_iff.mpr (fun hn => absurd hc1 hn),
        ite_eq_left_iff.mpr (fun hn => absurd hc2 hn)]
      congr 1
      have hrest_a : (fun y : ↥(Λ \ {x}) => a ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) =
          (fun y : ↥(Λ \ {x}) => a' ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) := by
        funext y
        have hne : (⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩ : ↥Λ) ≠ ⟨x, hxΛ⟩ := by
          intro h; exact (Finset.mem_sdiff.mp y.2).2 (by simpa using congr_arg Subtype.val h)
        simp [a', Function.update_of_ne hne]
      have hrest_b : (fun y : ↥(Λ \ {x}) => b ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) =
          (fun y : ↥(Λ \ {x}) => b' ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) := by
        funext y
        have hne : (⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩ : ↥Λ) ≠ ⟨x, hxΛ⟩ := by
          intro h; exact (Finset.mem_sdiff.mp y.2).2 (by simpa using congr_arg Subtype.val h)
        simp [b', Function.update_of_ne hne]
      rw [hrest_a, hrest_b]
  -- Define `M₀ x y := M (mergeConfig x 0) (mergeConfig y 0)`.
  refine ⟨Matrix.of fun x y => M (mergeConfig x 0) (mergeConfig y 0), ?_⟩
  ext a b
  simp only [embedOp, Matrix.of_apply]
  by_cases hout : ∀ i : Λ, i.1 ∉ S → a i = b i
  · rw [ite_eq_left_iff.mpr (fun hn => absurd hout hn)]
    -- Induct on the finite set `T ⊆ Λ \ S` of sites where `a` is not yet zeroed!
    have hzero_set : ∀ (T : Finset (Site d)), T ⊆ Λ \ S →
        ∀ (u v : Config d q Λ), (∀ i : Λ, i.1 ∉ S → u i = v i) →
        (∀ i : Λ, i.1 ∈ (Λ \ S) \ T → u i = 0) →
        M u v = M (mergeConfig (fun x : S => u ⟨x.1, hS x.2⟩) 0)
                  (mergeConfig (fun x : S => v ⟨x.1, hS x.2⟩) 0) := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _ u v huv hz
        have hu : u = mergeConfig (fun x : S => u ⟨x.1, hS x.2⟩) 0 := by
          funext i; simp only [mergeConfig]
          split_ifs with hi
          · rfl
          · exact hz i (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨i.2, hi⟩, by simp⟩)
        have hv : v = mergeConfig (fun x : S => v ⟨x.1, hS x.2⟩) 0 := by
          funext i; simp only [mergeConfig]
          split_ifs with hi
          · rfl
          · rw [← huv i hi]
            exact hz i (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨i.2, hi⟩, by simp⟩)
        conv_lhs => rw [hu, hv]
      | insert x T hxT ih =>
        intro hT u v huv hz
        have hx : x ∈ Λ \ S := hT (Finset.mem_insert_self x T)
        have hxΛ : x ∈ Λ := (Finset.mem_sdiff.mp hx).1
        have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
        let u' := Function.update u ⟨x, hxΛ⟩ (0 : Fin (2 ^ q))
        let v' := Function.update v ⟨x, hxΛ⟩ (0 : Fin (2 ^ q))
        have hstep := (hsingle x hx u v).2 (huv ⟨x, hxΛ⟩ hxS)
        rw [hstep]
        have huv' : ∀ i : Λ, i.1 ∉ S → u' i = v' i := by
          intro i hi
          by_cases hix : i = ⟨x, hxΛ⟩
          · subst hix; simp [u', v']
          · simp [u', v', Function.update_of_ne hix, huv i hi]
        have hz' : ∀ i : Λ, i.1 ∈ (Λ \ S) \ T → u' i = 0 := by
          intro i hi
          by_cases hix : i = ⟨x, hxΛ⟩
          · subst hix; simp [u']
          · simp only [u', Function.update_of_ne hix]
            refine hz i (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hi).1, ?_⟩)
            intro hmem
            rcases Finset.mem_insert.mp hmem with rfl | hTmem
            · exact hix rfl
            · exact (Finset.mem_sdiff.mp hi).2 hTmem
        have hrec := ih (Finset.Subset.trans (Finset.subset_insert x T) hT) u' v' huv' hz'
        rw [hrec]
        have huS : (fun z : S => u' ⟨z.1, hS z.2⟩) = fun z : S => u ⟨z.1, hS z.2⟩ := by
          funext z
          have hne : (⟨z.1, hS z.2⟩ : ↥Λ) ≠ ⟨x, hxΛ⟩ := fun h => by
            have hzx : z.1 = x := congr_arg Subtype.val h
            exact hxS (hzx ▸ z.2)
          simp [u', Function.update_of_ne hne]
        have hvS : (fun z : S => v' ⟨z.1, hS z.2⟩) = fun z : S => v ⟨z.1, hS z.2⟩ := by
          funext z
          have hne : (⟨z.1, hS z.2⟩ : ↥Λ) ≠ ⟨x, hxΛ⟩ := fun h => by
            have hzx : z.1 = x := congr_arg Subtype.val h
            exact hxS (hzx ▸ z.2)
          simp [v', Function.update_of_ne hne]
        rw [huS, hvS]
    exact hzero_set (Λ \ S) Finset.Subset.rfl a b hout (fun _ hi => by simp at hi)
  · rw [ite_eq_right_iff.mpr (fun hn => absurd hn hout)]
    have hex : ∃ i : Λ, i.1 ∉ S ∧ a i ≠ b i := by
      by_contra hall; apply hout; intro i hi; by_contra hne; exact hall ⟨i, hi, hne⟩
    rcases hex with ⟨i, hiS, hne⟩
    exact (hsingle i.1 (Finset.mem_sdiff.mpr ⟨i.2, hiS⟩) a b).1 hne

end TensorLifting

/-! ### Section 3: Relative entropy and local Hamiltonian energy difference bounds -/

section EnergyAndEntropy

lemma partialInsertionHam_isHermitian {d q r₀ : ℕ} {J : ℝ}
    (I : Interaction d q r₀ J) (Λ : Finset (Site d)) (y : Site d) (s : ℝ) :
    (partialInsertionHam I Λ y s).IsHermitian := by
  have hembedH : ∀ {Z : Finset (Site d)} (hZ : Z ⊆ Λ) {A : Op d q Z},
      A.IsHermitian → (embedOp hZ A).IsHermitian := by
    intro Z hZ A hA
    ext a b
    simp only [Matrix.conjTranspose_apply, embedOp, Matrix.of_apply]
    by_cases h : ∀ i : Λ, i.1 ∉ Z → a i = b i
    · have h' : ∀ i : Λ, i.1 ∉ Z → b i = a i := fun i hi => (h i hi).symm
      rw [ite_eq_left_iff.mpr (fun hn => absurd h' hn),
        ite_eq_left_iff.mpr (fun hn => absurd h hn)]
      have hA_ij := congr_fun (congr_fun hA.eq (fun x => a ⟨x.1, hZ x.2⟩)) (fun x => b ⟨x.1, hZ x.2⟩)
      exact hA_ij
    · have h' : ¬∀ i : Λ, i.1 ∉ Z → b i = a i := fun h' => h fun i hi => (h' i hi).symm
      rw [ite_eq_right_iff.mpr (fun hn => absurd hn h'),
        ite_eq_right_iff.mpr (fun hn => absurd hn h), star_zero]
  have hindH : (inducedHam I Λ).IsHermitian := by
    show (∑ Z ∈ Λ.powerset.attach, embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1))ᴴ = _
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun Z _ => (hembedH _ (I.term_herm Z.1)).eq
  have hincH : (incidentTerms I Λ y).IsHermitian := by
    show (∑ Z ∈ (Λ.powerset.filter (fun Z => y ∈ Z)).attach,
      embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1))ᴴ = _
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun Z _ => (hembedH _ (I.term_herm Z.1)).eq
  show (inducedHam I Λ - (((1 - s : ℝ) : ℂ)) • incidentTerms I Λ y)ᴴ =
      inducedHam I Λ - (((1 - s : ℝ) : ℂ)) • incidentTerms I Λ y
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, hindH.eq, hincH.eq]

lemma opNorm_embedOp_le {d q : ℕ} {Z Λ : Finset (Site d)} (hZ : Z ⊆ Λ) (A : Op d q Z) :
    opNorm (embedOp hZ A) ≤ opNorm A := by
  unfold opNorm
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  change ‖Matrix.toEuclideanLin (embedOp hZ A) v‖ ≤
    ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ * ‖v‖
  have hsq : ‖Matrix.toEuclideanLin (embedOp hZ A) v‖ ^ 2 ≤
      (‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
    rw [← Equiv.sum_comp (splitCfg hZ).symm, Fintype.sum_prod_type]
    conv_rhs =>
      rw [← Equiv.sum_comp (splitCfg hZ).symm, Fintype.sum_prod_type]
    change ∑ x : Config d q Z, ∑ c : Config d q (Λ \ Z),
        ‖(Matrix.toEuclideanLin (embedOp hZ A) v).ofLp (mergeConfig x c)‖ ^ 2 ≤
      ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ^ 2 *
        ∑ x : Config d q Z, ∑ c : Config d q (Λ \ Z), ‖v.ofLp (mergeConfig x c)‖ ^ 2
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    let vc : EuclideanSpace ℂ (Config d q Z) := WithLp.toLp 2 (fun x => v.ofLp (mergeConfig x c))
    have hvc_norm : ‖vc‖ ^ 2 = ∑ x : Config d q Z, ‖v.ofLp (mergeConfig x c)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
    have hAvc_norm : ‖Matrix.toEuclideanLin A vc‖ ^ 2 =
        ∑ x : Config d q Z, ‖(Matrix.toEuclideanLin (embedOp hZ A) v).ofLp (mergeConfig x c)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 2
      change (A *ᵥ vc.ofLp) x = ((embedOp hZ A) *ᵥ v.ofLp) (mergeConfig x c)
      simp only [Matrix.mulVec, dotProduct, embedOp, Matrix.of_apply]
      rw [← Equiv.sum_comp (splitCfg hZ).symm, Fintype.sum_prod_type]
      change ∑ y : Config d q Z, A x y * v.ofLp (mergeConfig y c) =
          ∑ y : Config d q Z, ∑ c' : Config d q (Λ \ Z),
            (if ∀ i : Λ, i.1 ∉ Z → mergeConfig x c i = mergeConfig y c' i then
              A (fun z => mergeConfig x c ⟨z.1, hZ z.2⟩) (fun z => mergeConfig y c' ⟨z.1, hZ z.2⟩)
             else 0) * v.ofLp (mergeConfig y c')
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single c]
      · have h1 : ∀ i : Λ, i.1 ∉ Z → mergeConfig x c i = mergeConfig y c i := fun i hi => by
          simp [mergeConfig, hi]
        rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn)]
        congr 1
        · congr 1
          · funext z; simp [mergeConfig, z.2]
          · funext z; simp [mergeConfig, z.2]
      · intro c' _ hne
        have hnot : ¬∀ i : Λ, i.1 ∉ Z → mergeConfig x c i = mergeConfig y c' i := by
          intro hall; apply hne; funext z
          have hz : z.1 ∉ Z := (Finset.mem_sdiff.mp z.2).2
          have hEq := hall ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩ hz
          simpa [mergeConfig, hz] using hEq.symm
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hop := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin A).toContinuousLinearMap vc
    have hprod_nn : 0 ≤ ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ * ‖vc‖ :=
      mul_nonneg (norm_nonneg _) (norm_nonneg vc)
    rw [← hAvc_norm, ← hvc_norm, ← mul_pow]
    exact sq_le_sq' (by linarith [norm_nonneg (Matrix.toEuclideanLin A vc)]) hop
  have hnn_lhs : 0 ≤ ‖Matrix.toEuclideanLin (embedOp hZ A) v‖ := norm_nonneg _
  have hnn_rhs : 0 ≤ ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ * ‖v‖ :=
    mul_nonneg (norm_nonneg _) (norm_nonneg v)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hnn_lhs, Real.sqrt_sq hnn_rhs] at hsqrt

lemma relEnt_gibbsState_decomp {d q : ℕ} {Λ : Finset (Site d)} {ρ D : Op d q Λ}
    (hρ_tr : ρ.trace = 1) (hD : D.IsHermitian) :
    relEnt ρ (gibbsState D) =
      relEnt ρ (gibbsState (0 : Op d q Λ)) -
      relEnt (gibbsState D) (gibbsState (0 : Op d q Λ)) +
      Complex.re ((ρ - gibbsState D) * D).trace := by
  have : Nonempty (Config d q Λ) := ⟨fun _ => 0⟩
  have h0H : (0 : Op d q Λ).IsHermitian := by simp [Matrix.IsHermitian]
  obtain ⟨_, _, _, hlog0⟩ := gibbsState_posDef_and_log h0H
  obtain ⟨_, _, hσ_tr, hlogD⟩ := gibbsState_posDef_and_log hD
  unfold relEnt
  rw [hlogD, hlog0]
  have htr_const : ∀ (c : ℝ) (M : Op d q Λ), M.trace = 1 →
      Complex.re (M * ((c : ℂ) • (1 : Op d q Λ))).trace = c := by
    intro c M hM
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hM, smul_eq_mul, mul_one,
      Complex.ofReal_re]
  have h1 : Complex.re (ρ * (matLog ρ - (-D - (Real.log (Complex.re (matExp (-D)).trace) : ℂ) • 1))).trace =
      Complex.re (ρ * matLog ρ).trace + Complex.re (ρ * D).trace +
        Real.log (Complex.re (matExp (-D)).trace) := by
    have heq : matLog ρ - (-D - (Real.log (Complex.re (matExp (-D)).trace) : ℂ) • 1) =
        matLog ρ + D + (Real.log (Complex.re (matExp (-D)).trace) : ℂ) • 1 := by abel
    rw [heq, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
      Complex.add_re, Complex.add_re, htr_const _ ρ hρ_tr]
  have h2 : Complex.re (ρ * (matLog ρ - (-(0 : Op d q Λ) - (Real.log (Complex.re (matExp (-(0 : Op d q Λ))).trace) : ℂ) • 1))).trace =
      Complex.re (ρ * matLog ρ).trace + Real.log (Complex.re (matExp (-(0 : Op d q Λ))).trace) := by
    have heq : matLog ρ - (-(0 : Op d q Λ) - (Real.log (Complex.re (matExp (-(0 : Op d q Λ))).trace) : ℂ) • 1) =
        matLog ρ + (Real.log (Complex.re (matExp (-(0 : Op d q Λ))).trace) : ℂ) • 1 := by
      simp [sub_eq_add_neg]
    rw [heq, Matrix.mul_add, Matrix.trace_add, Complex.add_re, htr_const _ ρ hρ_tr]
  have h3 : Complex.re (gibbsState D * ((-D - (Real.log (Complex.re (matExp (-D)).trace) : ℂ) • 1) -
        (-(0 : Op d q Λ) - (Real.log (Complex.re (matExp (-(0 : Op d q Λ))).trace) : ℂ) • 1))).trace =
      -Complex.re (gibbsState D * D).trace - Real.log (Complex.re (matExp (-D)).trace) +
        Real.log (Complex.re (matExp (-(0 : Op d q Λ))).trace) := by
    have heq : -D - (Real.log (Complex.re (matExp (-D)).trace) : ℂ) • 1 -
        (-(0 : Op d q Λ) - (Real.log (Complex.re (matExp (-(0 : Op d q Λ))).trace) : ℂ) • 1) =
        (-D) - (Real.log (Complex.re (matExp (-D)).trace) : ℂ) • 1 +
          (Real.log (Complex.re (matExp (-(0 : Op d q Λ))).trace) : ℂ) • 1 := by
      simp [sub_eq_add_neg]
    rw [heq, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_neg, Matrix.trace_add, Matrix.trace_sub,
      Matrix.trace_neg, Complex.add_re, Complex.sub_re, Complex.neg_re,
      htr_const _ (gibbsState D) hσ_tr, htr_const _ (gibbsState D) hσ_tr]
  have h4 : Complex.re ((ρ - gibbsState D) * D).trace =
      Complex.re (ρ * D).trace - Complex.re (gibbsState D * D).trace := by
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  rw [h1, h2, h3, h4]
  ring

/-- If `Z ⊆ Λ \ S_r` and `partialTrace (X := Λ \ S_r) ρ₁ = partialTrace (X := Λ \ S_r) ρ₂`,
then `((ρ₁ - ρ₂) * embedOp hZ A).trace = 0`. -/
lemma trace_sub_mul_embedOp_eq_zero {d q : ℕ} {Λ S_r Z : Finset (Site d)}
    (hZ : Z ⊆ Λ) (hZ_out : Z ⊆ Λ \ S_r) (ρ₁ ρ₂ : Op d q Λ) (A : Op d q Z)
    (hpt : partialTrace (X := Λ \ S_r) ρ₁ = partialTrace (X := Λ \ S_r) ρ₂) :
    ((ρ₁ - ρ₂) * embedOp hZ A).trace = 0 := by
  have htr_pt : ∀ (M : Op d q Λ),
      (M * embedOp hZ A).trace =
        (partialTrace (X := Λ \ S_r) M * embedOp hZ_out A).trace := by
    intro M
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTrace, embedOp, Matrix.of_apply]
    let se := splitCfg (q := q) (Finset.sdiff_subset (s := Λ) (t := S_r))
    rw [← Equiv.sum_comp se.symm, Fintype.sum_prod_type]
    conv_lhs =>
      arg 2; ext a
      arg 2; ext c
      rw [← Equiv.sum_comp se.symm, Fintype.sum_prod_type]
    change ∑ a : Config d q (Λ \ S_r), ∑ c : Config d q (Λ \ (Λ \ S_r)),
        ∑ b : Config d q (Λ \ S_r), ∑ c' : Config d q (Λ \ (Λ \ S_r)),
          M (mergeConfig a c) (mergeConfig b c') *
          (if ∀ i : Λ, i.1 ∉ Z → mergeConfig b c' i = mergeConfig a c i then
            A (fun x => mergeConfig b c' ⟨x.1, hZ x.2⟩) (fun x => mergeConfig a c ⟨x.1, hZ x.2⟩)
           else 0) = _
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    -- Only `c' = c` survives because every site in `Λ \ (Λ \ S_r)` is outside `Z`!
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single c]
    · by_cases hZcond : ∀ i : ↥(Λ \ S_r), i.1 ∉ Z → b i = a i
      · have hZcond_full : ∀ i : Λ, i.1 ∉ Z → mergeConfig b c i = mergeConfig a c i := by
          intro i hi
          simp only [mergeConfig]
          split_ifs with hmem
          · exact hZcond ⟨i.1, hmem⟩ hi
          · rfl
        rw [ite_eq_left_iff.mpr (fun hn => absurd hZcond_full hn),
          ite_eq_left_iff.mpr (fun hn => absurd hZcond hn)]
        congr 2
        · funext x; simp [mergeConfig, hZ_out x.2]
        · funext x; simp [mergeConfig, hZ_out x.2]
      · have hZcond_full : ¬∀ i : Λ, i.1 ∉ Z → mergeConfig b c i = mergeConfig a c i := by
          intro hall; apply hZcond; intro i hi
          have := hall ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ hi
          simpa [mergeConfig, i.2] using this
        rw [ite_eq_right_iff.mpr (fun hn => absurd hn hZcond_full),
          ite_eq_right_iff.mpr (fun hn => absurd hn hZcond), mul_zero]
    · intro c' _ hne
      have hnot : ¬∀ i : Λ, i.1 ∉ Z → mergeConfig b c i = mergeConfig a c' i := by
        intro hall; apply hne; funext i
        have hi_out : i.1 ∉ Λ \ S_r := (Finset.mem_sdiff.mp i.2).2
        have hiZ : i.1 ∉ Z := fun h => hi_out (hZ_out h)
        have hEq := hall ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ hiZ
        simpa [mergeConfig, hi_out] using hEq.symm
      rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Matrix.sub_mul, Matrix.trace_sub, htr_pt ρ₁, htr_pt ρ₂, hpt, sub_self]

/-- Decompose `partialInsertionHam I Λ y s` into a weighted sum over `Z ∈ Λ.powerset` with
coefficients `c_Z ∈ [0, 1]`. -/
private lemma partialInsertionHam_eq_weighted_sum {d q r₀ : ℕ} {J : ℝ}
    (I : Interaction d q r₀ J) (Λ : Finset (Site d)) (y : Site d) (s : ℝ) :
    partialInsertionHam I Λ y s =
      ∑ Z ∈ Λ.powerset.attach,
        (((if y ∈ Z.1 then s else 1 : ℝ) : ℂ)) • embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1) := by
  unfold partialInsertionHam inducedHam incidentTerms
  have hinc :
      (((1 - s : ℝ) : ℂ)) • ∑ Z ∈ (Λ.powerset.filter (fun Z => y ∈ Z)).attach,
          embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1) =
        ∑ Z ∈ Λ.powerset.attach,
          (if y ∈ Z.1 then (((1 - s : ℝ) : ℂ)) • embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1) else 0) := by
    rw [Finset.smul_sum]
    have hbij :
        ∑ Z ∈ (Λ.powerset.filter (fun Z => y ∈ Z)).attach,
          (((1 - s : ℝ) : ℂ)) • embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1) =
        ∑ Z ∈ Λ.powerset.attach.filter (fun Z => y ∈ Z.1),
          (((1 - s : ℝ) : ℂ)) • embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1) := by
      refine Finset.sum_bij (fun Z _ => ⟨Z.1, (Finset.mem_filter.mp Z.2).1⟩) ?_ ?_ ?_ ?_
      · intro Z _; exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp Z.2).2⟩
      · intro a _ b _ h
        exact Subtype.ext (Subtype.mk.inj h)
      · intro Z hZ
        exact ⟨⟨Z.1, Finset.mem_filter.mpr ⟨Z.2, (Finset.mem_filter.mp hZ).2⟩⟩,
          Finset.mem_attach _ _, Subtype.ext rfl⟩
      · intro Z _; rfl
    rw [hbij, Finset.sum_filter]
  rw [hinc, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun Z _ => ?_
  by_cases hy : y ∈ Z.1
  · simp only [hy, ite_true]
    have h1 : (1 : ℂ) - ((1 - s : ℝ) : ℂ) = (s : ℂ) := by push_cast; ring
    calc
      embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1) -
          ((1 - s : ℝ) : ℂ) • embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1)
        = ((1 : ℂ) - ((1 - s : ℝ) : ℂ)) • embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1) := by
          rw [sub_smul, one_smul]
      _ = (s : ℂ) • embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1) := by rw [h1]
  · simp [hy]

/-- Energy difference bound for states sharing marginal outside `S_r`:
`Re Tr((ρ₁ - ρ₂) * partialInsertionHam I Λ y s) ≤ 2 * J * |S_r|`. -/
lemma trace_re_sub_mul_partialInsertionHam_le_of_marginal {d q r₀ : ℕ} {J : ℝ}
    (I : Interaction d q r₀ J) (Λ S_r : Finset (Site d)) (y : Site d) (s : ℝ)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ρ₁ ρ₂ : Op d q Λ)
    (hρ₁ : IsState ρ₁) (hρ₂ : IsState ρ₂)
    (hpt : partialTrace (X := Λ \ S_r) ρ₁ = partialTrace (X := Λ \ S_r) ρ₂) :
    Complex.re ((ρ₁ - ρ₂) * partialInsertionHam I Λ y s).trace ≤ 2 * J * (S_r.card : ℝ) := by
  have htr_diff : trNorm (ρ₁ - ρ₂) ≤ 2 := by
    have htr_state : ∀ {ρ : Op d q Λ}, IsState ρ → trNorm ρ = 1 := by
      intro ρ hρ
      have hH := hρ.1.isHermitian
      have hsq : ρᴴ * ρ = cfc (fun u : ℝ => u ^ 2) ρ := by
        rw [hH.eq, cfc_eq_spectral_poly hH]
        have hspec : ρ = (hH.eigenvectorUnitary : Op d q Λ) *
            Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
            (hH.eigenvectorUnitary : Op d q Λ)ᴴ := by
          simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
            using hH.spectral_theorem
        have hUhU : (hH.eigenvectorUnitary : Op d q Λ)ᴴ * (hH.eigenvectorUnitary : Op d q Λ) = 1 :=
          Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
        conv_lhs => rw [hspec]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (hH.eigenvectorUnitary : Op d q Λ)ᴴ
            (hH.eigenvectorUnitary : Op d q Λ), hUhU, Matrix.one_mul,
          ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
        congr 2; ext i; simp [sq]
      -- Compute `trNorm ρ = Re Tr(√(ρ²)) = Re Tr(ρ) = 1`!
      have hsqrt_sq : cfc Real.sqrt (ρᴴ * ρ) = ρ := by
        have hpsd := hρ.1
        have hH2 := (Matrix.posSemidef_conjTranspose_mul_self ρ).isHermitian
        -- Check `√(ρᴴ ρ) = ρ` via `Lagrange` or direct `(cfc Real.sqrt (ρ²))` spectral form:
        -- Simpler: `trNorm ρ = ∑ i, √((ρᴴ ρ).eigenvalues i)` and `trNorm ρ = Re Tr(ρ)` via
        -- `ρ.PosSemidef → (ρᴴ * ρ = ρ * ρ)` and `cfc_eq_spectral_poly`!
        rw [hsq]
        let f : ℝ → ℝ := fun u => u ^ 2
        let S : Finset ℝ :=
          Finset.univ.image (cfc_isHermitian_poly hH f).eigenvalues ∪
            Finset.univ.image (fun i => f (hH.eigenvalues i))
        let p : ℝ[X] := Lagrange.interpolate S id Real.sqrt
        have hp1 : ∀ i, p.eval ((cfc_isHermitian_poly hH f).eigenvalues i) =
            Real.sqrt ((cfc_isHermitian_poly hH f).eigenvalues i) := fun i =>
          Lagrange.eval_interpolate_at_node (s := S) (v := id) Real.sqrt (Set.injOn_id _)
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
        have hp2 : ∀ i, p.eval (f (hH.eigenvalues i)) = hH.eigenvalues i := by
          intro i
          have h1 : p.eval (f (hH.eigenvalues i)) = Real.sqrt (f (hH.eigenvalues i)) :=
            Lagrange.eval_interpolate_at_node (s := S) (v := id) Real.sqrt (Set.injOn_id _)
              (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
          rw [h1]; exact Real.sqrt_sq (hpsd.eigenvalues_nonneg i)
        have hpoly : ∀ q : ℝ[X],
            cfc (fun u : ℝ => q.eval u) (cfc f ρ) = cfc (fun u : ℝ => q.eval (f u)) ρ := by
          intro q
          induction q using Polynomial.induction_on' with
          | add q₁ q₂ h1 h2 =>
            have hL : (fun u : ℝ => (q₁ + q₂).eval u) = fun u => q₁.eval u + q₂.eval u := by ext u; simp
            have hR : (fun u : ℝ => (q₁ + q₂).eval (f u)) = fun u => q₁.eval (f u) + q₂.eval (f u) := by ext u; simp
            rw [hL, hR, cfc_add_poly (cfc_isHermitian_poly hH f), cfc_add_poly hH, h1, h2]
          | monomial k a =>
            have hL : (fun u : ℝ => (Polynomial.monomial k a).eval u) = fun u => a * u ^ k := by ext u; simp
            have hR : (fun u : ℝ => (Polynomial.monomial k a).eval (f u)) = fun u => a * (f u) ^ k := by ext u; simp
            rw [hL, hR]
            have hsmul : ∀ {A : Op d q Λ} (hA : A.IsHermitian) (h : ℝ → ℝ),
                cfc (fun u : ℝ => a * h u) A = (a : ℂ) • cfc h A := by
              intro A hA h
              rw [cfc_eq_spectral_poly hA, cfc_eq_spectral_poly hA]
              have hdiag : Matrix.diagonal (fun i => ((a * h (hA.eigenvalues i) : ℝ) : ℂ)) =
                  (a : ℂ) • Matrix.diagonal (fun i => (h (hA.eigenvalues i) : ℂ)) := by
                ext i j; by_cases hij : i = j <;> simp [hij]
              rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]
            rw [hsmul (cfc_isHermitian_poly hH f), hsmul hH]
            congr 1; clear hL hR
            induction k with
            | zero => simp only [pow_zero, cfc_one_eq_poly (cfc_isHermitian_poly hH f), cfc_one_eq_poly hH]
            | succ k ih =>
              have h1 : (fun u : ℝ => u ^ (k + 1)) = fun u => u ^ k * u := by ext u; simp [pow_succ]
              have h2 : (fun u : ℝ => (f u) ^ (k + 1)) = fun u => (f u) ^ k * f u := by ext u; simp [pow_succ]
              rw [h1, h2, ← cfc_mul_cfc_poly (cfc_isHermitian_poly hH f), ← cfc_mul_cfc_poly hH,
                ih, cfc_id_eq_poly (cfc_isHermitian_poly hH f)]
        rw [← cfc_congr_eig_poly (cfc_isHermitian_poly hH f) (f := fun u => p.eval u) (g := Real.sqrt) hp1,
          hpoly p, cfc_congr_eig_poly hH (f := fun u => p.eval (f u)) (g := fun u => u) hp2,
          cfc_id_eq_poly hH]
      unfold trNorm
      rw [hsqrt_sq, hρ.2, Complex.one_re]
    calc
      trNorm (ρ₁ - ρ₂) = trNorm (ρ₁ + (-1 : ℂ) • ρ₂) := by simp [sub_eq_add_neg]
      _ ≤ trNorm ρ₁ + trNorm ((-1 : ℂ) • ρ₂) := trNorm_add_le _ _
      _ = trNorm ρ₁ + trNorm ρ₂ := by rw [trNorm_smul]; simp
      _ = 2 := by rw [htr_state hρ₁, htr_state hρ₂]; norm_num
  rw [partialInsertionHam_eq_weighted_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  have hterm_le : ∀ Z : {Z // Z ∈ Λ.powerset},
      Complex.re ((ρ₁ - ρ₂) *
        ((((if y ∈ Z.1 then s else 1 : ℝ) : ℂ)) •
          embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1))).trace ≤
      if Disjoint Z.1 S_r then 0 else 2 * opNorm (I.term Z.1) := by
    intro Z
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    by_cases hdisj : Disjoint Z.1 S_r
    · have hZ_out : Z.1 ⊆ Λ \ S_r := Finset.subset_sdiff.mpr ⟨Finset.mem_powerset.mp Z.2, hdisj⟩
      rw [trace_sub_mul_embedOp_eq_zero (Finset.mem_powerset.mp Z.2) hZ_out ρ₁ ρ₂ (I.term Z.1) hpt]
      simp [hdisj]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hdisj)]
      have hc_nn : 0 ≤ (if y ∈ Z.1 then s else 1 : ℝ) := by
        split_ifs <;> linarith [hs.1]
      have hc_le : (if y ∈ Z.1 then s else 1 : ℝ) ≤ 1 := by
        split_ifs <;> linarith [hs.2]
      have htr_le : Complex.re ((ρ₁ - ρ₂) * embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1)).trace ≤
          2 * opNorm (I.term Z.1) := by
        rw [Matrix.trace_mul_comm]
        calc
          Complex.re (embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1) * (ρ₁ - ρ₂)).trace
            ≤ opNorm (embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1)) * trNorm (ρ₁ - ρ₂) :=
              trace_re_mul_le_opNorm_mul_trNorm _ _
          _ ≤ opNorm (I.term Z.1) * 2 :=
              mul_le_mul (opNorm_embedOp_le _ _) htr_diff (trNorm_nonneg _) (norm_nonneg _)
          _ = 2 * opNorm (I.term Z.1) := by ring
      calc
        (if y ∈ Z.1 then s else 1 : ℝ) *
            Complex.re ((ρ₁ - ρ₂) * embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1)).trace
          ≤ (if y ∈ Z.1 then s else 1 : ℝ) * (2 * opNorm (I.term Z.1)) :=
            mul_le_mul_of_nonneg_left htr_le hc_nn
        _ ≤ 1 * (2 * opNorm (I.term Z.1)) :=
            mul_le_mul_of_nonneg_right hc_le (mul_nonneg (by norm_num) (norm_nonneg _))
        _ = 2 * opNorm (I.term Z.1) := one_mul _
  calc
    ∑ Z ∈ Λ.powerset.attach, _
      ≤ ∑ Z ∈ Λ.powerset.attach, if Disjoint Z.1 S_r then (0 : ℝ) else 2 * opNorm (I.term Z.1) :=
        Finset.sum_le_sum fun Z _ => hterm_le Z
    _ = ∑ Z ∈ Λ.powerset, if Disjoint Z S_r then (0 : ℝ) else 2 * opNorm (I.term Z) := by
        rw [Finset.sum_attach Λ.powerset (fun Z => if Disjoint Z S_r then (0 : ℝ) else 2 * opNorm (I.term Z))]
    _ ≤ ∑ x ∈ S_r, ∑ Z ∈ Λ.powerset.filter (fun Z => x ∈ Z), 2 * opNorm (I.term Z) := by
        have hnn : ∀ Z, 0 ≤ 2 * opNorm (I.term Z) := fun Z => mul_nonneg (by norm_num) (norm_nonneg _)
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun Z _ => ?_
        by_cases hdisj : Disjoint Z S_r
        · rw [ite_eq_left_iff.mpr (fun hn => absurd hdisj hn)]
          exact Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hnn Z; exact le_rfl]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hdisj)]
          have hex : ∃ x ∈ S_r, x ∈ Z := by
            rw [Finset.not_disjoint_iff] at hdisj
            rcases hdisj with ⟨x, hxZ, hxS⟩
            exact ⟨x, hxS, hxZ⟩
          rcases hex with ⟨x₀, hx₀S, hx₀Z⟩
          calc
            2 * opNorm (I.term Z)
              = if x₀ ∈ Z then 2 * opNorm (I.term Z) else 0 := by simp [hx₀Z]
            _ ≤ ∑ x ∈ S_r, if x ∈ Z then 2 * opNorm (I.term Z) else 0 :=
                Finset.single_le_sum (f := fun x => if x ∈ Z then 2 * opNorm (I.term Z) else 0)
                  (fun x _ => by split_ifs <;> [exact hnn Z; exact le_rfl]) hx₀S
    _ ≤ ∑ _x ∈ S_r, (2 * J) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (I.strength_bound Λ x) (by norm_num)
    _ = 2 * J * (S_r.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Operator norm bound `opNorm (partialInsertionHam I Λ y s) ≤ J * |Λ|`. -/
lemma opNorm_partialInsertionHam_le {d q r₀ : ℕ} {J : ℝ}
    (I : Interaction d q r₀ J) (Λ : Finset (Site d)) (y : Site d) (s : ℝ)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    opNorm (partialInsertionHam I Λ y s) ≤ J * (Λ.card : ℝ) := by
  rw [partialInsertionHam_eq_weighted_sum]
  unfold opNorm
  calc
    ‖∑ Z ∈ Λ.powerset.attach, _‖
      ≤ ∑ Z ∈ Λ.powerset.attach,
          ‖(((if y ∈ Z.1 then s else 1 : ℝ) : ℂ)) •
            embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1)‖ := norm_sum_le _ _
    _ ≤ ∑ Z ∈ Λ.powerset.attach, opNorm (I.term Z.1) := by
        refine Finset.sum_le_sum fun Z _ => ?_
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        have hc_nn : 0 ≤ (if y ∈ Z.1 then s else 1 : ℝ) := by split_ifs <;> linarith [hs.1]
        have hc_le : (if y ∈ Z.1 then s else 1 : ℝ) ≤ 1 := by split_ifs <;> linarith [hs.2]
        rw [abs_of_nonneg hc_nn]
        calc
          (if y ∈ Z.1 then s else 1 : ℝ) * ‖embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1)‖
            ≤ 1 * opNorm (I.term Z.1) :=
              mul_le_mul hc_le (opNorm_embedOp_le _ _) (norm_nonneg _) zero_le_one
          _ = opNorm (I.term Z.1) := one_mul _
    _ = ∑ Z ∈ Λ.powerset, opNorm (I.term Z) :=
        Finset.sum_attach Λ.powerset (fun Z => opNorm (I.term Z))
    _ ≤ ∑ x ∈ Λ, ∑ Z ∈ Λ.powerset.filter (fun Z => x ∈ Z), opNorm (I.term Z) := by
        have hnn : ∀ Z, 0 ≤ opNorm (I.term Z) := fun Z => norm_nonneg _
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun Z hZ => ?_
        by_cases hne : Z.Nonempty
        · rcases hne with ⟨x₀, hx₀Z⟩
          have hx₀Λ : x₀ ∈ Λ := Finset.mem_powerset.mp hZ hx₀Z
          calc
            opNorm (I.term Z) = if x₀ ∈ Z then opNorm (I.term Z) else 0 := by simp [hx₀Z]
            _ ≤ ∑ x ∈ Λ, if x ∈ Z then opNorm (I.term Z) else 0 :=
                Finset.single_le_sum (f := fun x => if x ∈ Z then opNorm (I.term Z) else 0)
                  (fun x _ => by split_ifs <;> [exact hnn Z; exact le_rfl]) hx₀Λ
        · have hZ0 : Z = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          subst hZ0
          rw [I.term_empty]
          have h0 : opNorm (0 : Op d q ∅) = 0 := by simp [opNorm]
          rw [h0]
          exact Finset.sum_nonneg fun x _ => by split_ifs <;> exact le_rfl
    _ ≤ ∑ _x ∈ Λ, J := Finset.sum_le_sum fun x _ => I.strength_bound Λ x
    _ = J * (Λ.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring

end EnergyAndEntropy

private lemma vecMat_liftSuperOp_conjTranspose {d q : ℕ} {Λ S_r : Finset (Site d)} (hSr : S_r ⊆ Λ)
    (Φ₀ : SuperOp d q S_r) :
    (vecMat (liftSuperOp hSr Φ₀))ᴴ = vecMat (liftSuperOp hSr (unvecMat (vecMat Φ₀)ᴴ)) := by
  have hadj_check : ∀ X Y : Op d q Λ,
      hsInner (liftSuperOp hSr (unvecMat (vecMat Φ₀)ᴴ) X) Y = hsInner X (liftSuperOp hSr Φ₀ Y) := by
    intro X Y
    rw [hsInner_eq_sum_opSlice hSr, hsInner_eq_sum_opSlice hSr]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [opSlice_liftSuperOp, opSlice_liftSuperOp]
    rw [← inner_matToVec, ← inner_matToVec, ← toEuclideanLin_vecMat, ← toEuclideanLin_vecMat,
      vecMat_unvecMat]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, Matrix.conjTranspose_apply,
      star_sum, star_mul', star_star]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q' _ => by ring
  ext p q'
  let Xp : Op d q Λ := Matrix.single p.1 p.2 1
  let Xq : Op d q Λ := Matrix.single q'.1 q'.2 1
  have h := hadj_check Xq Xp
  rw [← inner_matToVec, ← inner_matToVec, ← toEuclideanLin_vecMat, ← toEuclideanLin_vecMat] at h
  have hL : inner ℂ (Matrix.toEuclideanLin (vecMat (liftSuperOp hSr (unvecMat (vecMat Φ₀)ᴴ)))
      (matToVec Xq)) (matToVec Xp) =
      star (vecMat (liftSuperOp hSr (unvecMat (vecMat Φ₀)ᴴ)) p q') := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, matToVec, Xp, Xq]
    rw [Finset.sum_eq_single p]
    · simp only [Matrix.single]
      rw [Finset.sum_eq_single q']
      · simp
      · intro s _ hsq
        have hne : ¬(q'.1 = s.1 ∧ q'.2 = s.2) := fun h => hsq (Prod.ext h.1.symm h.2.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro s _ hsp
      have hne : ¬(p.1 = s.1 ∧ p.2 = s.2) := fun h => hsp (Prod.ext h.1.symm h.2.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : inner ℂ (matToVec Xq) (Matrix.toEuclideanLin (vecMat (liftSuperOp hSr Φ₀)) (matToVec Xp)) =
      vecMat (liftSuperOp hSr Φ₀) q' p := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, matToVec, Xp, Xq]
    rw [Finset.sum_eq_single q']
    · simp only [Matrix.single]
      rw [Finset.sum_eq_single p]
      · simp
      · intro s _ hsp
        have hne : ¬(p.1 = s.1 ∧ p.2 = s.2) := fun h => hsp (Prod.ext h.1.symm h.2.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro s _ hsq
      have hne : ¬(q'.1 = s.1 ∧ q'.2 = s.2) := fun h => hsq (Prod.ext h.1.symm h.2.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR] at h
  have hstar := congr_arg star h
  simpa [Matrix.conjTranspose_apply] using hstar.symm

private lemma liftSuperOp_comp {d q : ℕ} {Λ S_r : Finset (Site d)} (hSr : S_r ⊆ Λ)
    (Θ₁ Θ₂ : SuperOp d q S_r) :
    (liftSuperOp hSr Θ₁).comp (liftSuperOp hSr Θ₂) = liftSuperOp hSr (Θ₁.comp Θ₂) := by
  refine eq_liftSuperOp_of_supportedIn hSr fun A B => ?_
  simp only [LinearMap.comp_apply, liftSuperOp_apply_prod]

private lemma liftSuperOp_sub {d q : ℕ} {Λ S_r : Finset (Site d)} (hSr : S_r ⊆ Λ)
    (Θ₁ Θ₂ : SuperOp d q S_r) :
    liftSuperOp hSr Θ₁ - liftSuperOp hSr Θ₂ = liftSuperOp hSr (Θ₁ - Θ₂) := by
  ext M u v
  simp only [LinearMap.sub_apply, Matrix.sub_apply, liftSuperOp, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.of_apply]

private lemma liftSuperOp_id {d q : ℕ} {Λ S_r : Finset (Site d)} (hSr : S_r ⊆ Λ) :
    liftSuperOp hSr (LinearMap.id : SuperOp d q S_r) = LinearMap.id := by
  ext M u v
  simp only [liftSuperOp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
    Matrix.of_apply, opSlice, mergeConfig_splitCfg hSr]

private lemma vecMat_opNorm_le_one_of_unitary {d q : ℕ} {Λ : Finset (Site d)}
    (V : SuperOp d q Λ) (hV : IsDoubledUnitary V) :
    ‖vecMat V‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  change ‖Matrix.toEuclideanLin (vecMat V) v‖ ≤ 1 * ‖v‖
  rw [one_mul]
  have hv : v = matToVec (vecToMat v) := (matToVec_vecToMat v).symm
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  rw [toEuclideanLin_vecMat, norm_matToVec, norm_matToVec]
  have hsq : (hsNorm (V (vecToMat v))) ^ 2 = (hsNorm (vecToMat v)) ^ 2 := by
    have h1 : (hsNorm (V (vecToMat v))) ^ 2 = (hsInner (V (vecToMat v)) (V (vecToMat v))).re := by
      rw [hsNorm_sq_eq_sum_poly, ← trace_conj_mul_re_eq_sum_poly]; rfl
    have h2 : (hsNorm (vecToMat v)) ^ 2 = (hsInner (vecToMat v) (vecToMat v)).re := by
      rw [hsNorm_sq_eq_sum_poly, ← trace_conj_mul_re_eq_sum_poly]; rfl
    rw [h1, h2, hV]
  have hsqrt := congr_arg Real.sqrt hsq
  rw [Real.sqrt_sq (hsNorm_nonneg_poly _), Real.sqrt_sq (hsNorm_nonneg_poly _)] at hsqrt
  exact hsqrt.le

private lemma superOpHSNorm_eq_one_of_unitary {d q : ℕ} {Λ : Finset (Site d)}
    (V : SuperOp d q Λ) (hV : IsDoubledUnitary V) :
    superOpHSNorm V = 1 := by
  rw [superOpHSNorm_eq_opNorm_vecMat]
  unfold opNorm
  apply le_antisymm (vecMat_opNorm_le_one_of_unitary V hV)
  rw [Matrix.l2_opNorm_def]
  have h1 := ContinuousLinearMap.le_opNorm
    (Matrix.toEuclideanLin (vecMat V)).toContinuousLinearMap (matToVec (bellState (q := q) Λ))
  have hbellΛ : hsNorm (bellState (q := q) Λ) = 1 := by
    have hsq : (hsNorm (bellState (q := q) Λ)) ^ 2 = 1 := by
      rw [hsNorm_sq_eq_sum_poly]
      have hdiag : ∀ a b : Config d q Λ, ‖bellState (q := q) Λ a b‖ ^ 2 =
          if a = b then ((2 : ℝ) ^ (q * Λ.card))⁻¹ else 0 := by
        intro a b
        simp only [bellState, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases hab : a = b
        · subst hab
          simp [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (q * Λ.card))]
        · simp [hab]
      simp_rw [hdiag]
      have hsum : ∑ a : Config d q Λ, ∑ b : Config d q Λ,
          (if a = b then ((2 : ℝ) ^ (q * Λ.card))⁻¹ else 0) =
          ∑ _a : Config d q Λ, ((2 : ℝ) ^ (q * Λ.card))⁻¹ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [Ne.symm hba]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul]
      push_cast; rw [← pow_mul, mul_inv_cancel₀ (by positivity)]
    nlinarith [hsNorm_nonneg_poly (bellState (q := q) Λ)]
  have hnorm_img : ‖Matrix.toEuclideanLin (vecMat V) (matToVec (bellState (q := q) Λ))‖ = 1 := by
    rw [toEuclideanLin_vecMat, norm_matToVec]
    have hsq : (hsNorm (V (bellState (q := q) Λ))) ^ 2 = (hsNorm (bellState (q := q) Λ)) ^ 2 := by
      have h1' : (hsNorm (V (bellState (q := q) Λ))) ^ 2 =
          (hsInner (V (bellState (q := q) Λ)) (V (bellState (q := q) Λ))).re := by
        rw [hsNorm_sq_eq_sum_poly, ← trace_conj_mul_re_eq_sum_poly]; rfl
      have h2' : (hsNorm (bellState (q := q) Λ)) ^ 2 =
          (hsInner (bellState (q := q) Λ) (bellState (q := q) Λ)).re := by
        rw [hsNorm_sq_eq_sum_poly, ← trace_conj_mul_re_eq_sum_poly]; rfl
      rw [h1', h2', hV]
    have hsqrt := congr_arg Real.sqrt hsq
    rw [Real.sqrt_sq (hsNorm_nonneg_poly _), Real.sqrt_sq (hsNorm_nonneg_poly _), hbellΛ] at hsqrt
    exact hsqrt
  rw [norm_matToVec, hbellΛ, mul_one] at h1
  change ‖Matrix.toEuclideanLin (vecMat V) (matToVec (bellState (q := q) Λ))‖ ≤ _ at h1
  rw [hnorm_img] at h1
  exact h1

private lemma gram_sub_one_norm_le_three_eps {α : Type*} [Fintype α] [DecidableEq α]
    (U A : Matrix α α ℂ) {ε₀ : ℝ}
    (hU_gram : Uᴴ * U = 1) (hU_norm : ‖U‖ ≤ 1)
    (hUA : ‖U - A‖ ≤ ε₀) (hε₀_nn : 0 ≤ ε₀) (hε₀_le1 : ε₀ ≤ 1) :
    ‖Aᴴ * A - 1‖ ≤ 3 * ε₀ := by
  let E : Matrix α α ℂ := U - A
  have hA : A = U - E := by simp [E]
  have hexp : Aᴴ * A - 1 = -(Uᴴ * E) - Eᴴ * U + Eᴴ * E := by
    calc
      Aᴴ * A - 1 = (Uᴴ - Eᴴ) * (U - E) - 1 := by rw [hA, Matrix.conjTranspose_sub]
      _ = (Uᴴ * (U - E) - Eᴴ * (U - E)) - 1 := by rw [Matrix.sub_mul]
      _ = (Uᴴ * U - Uᴴ * E) - (Eᴴ * U - Eᴴ * E) - 1 := by
          rw [Matrix.mul_sub Uᴴ, Matrix.mul_sub Eᴴ]
      _ = -(Uᴴ * E) - Eᴴ * U + Eᴴ * E := by rw [hU_gram]; abel
  rw [hexp]
  have hE : ‖E‖ ≤ ε₀ := hUA
  have hEh : ‖Eᴴ‖ = ‖E‖ := norm_star E
  have hUh : ‖Uᴴ‖ = ‖U‖ := norm_star U
  have htri1 := norm_add_le (-(Uᴴ * E) - Eᴴ * U) (Eᴴ * E)
  have htri2 := norm_sub_le (-(Uᴴ * E)) (Eᴴ * U)
  rw [norm_neg] at htri2
  have h1 : ‖Uᴴ * E‖ ≤ ε₀ :=
    (norm_mul_le _ _).trans (by rw [hUh]; exact (mul_le_mul hU_norm hE (norm_nonneg _) zero_le_one).trans (by linarith only))
  have h2 : ‖Eᴴ * U‖ ≤ ε₀ :=
    (norm_mul_le _ _).trans (by rw [hEh]; exact (mul_le_mul hE hU_norm (norm_nonneg _) hε₀_nn).trans (by linarith only))
  have h3 : ‖Eᴴ * E‖ ≤ ε₀ :=
    (norm_mul_le _ _).trans (by rw [hEh]; nlinarith only [hE, norm_nonneg E, hε₀_le1])
  linarith only [htri1, htri2, h1, h2, h3]

private lemma vecMat_liftSuperOp_gram_sub_one {d q : ℕ} {Λ S_r : Finset (Site d)} (hSr : S_r ⊆ Λ)
    (Φ₀ : SuperOp d q S_r) :
    (vecMat (liftSuperOp hSr Φ₀))ᴴ * vecMat (liftSuperOp hSr Φ₀) - 1 =
      vecMat (liftSuperOp hSr (unvecMat ((vecMat Φ₀)ᴴ * vecMat Φ₀ - 1))) := by
  have h0 : unvecMat ((vecMat Φ₀)ᴴ * vecMat Φ₀ - 1) =
      (unvecMat (vecMat Φ₀)ᴴ).comp Φ₀ - LinearMap.id := by
    rw [← unvecMat_vecMat ((unvecMat (vecMat Φ₀)ᴴ).comp Φ₀ - LinearMap.id)]
    congr 1
    rw [vecMat_sub, vecMat_comp, vecMat_unvecMat, vecMat_id]
  rw [h0, ← liftSuperOp_sub, liftSuperOp_id, vecMat_sub, vecMat_id, ← liftSuperOp_comp,
    vecMat_comp, vecMat_liftSuperOp_conjTranspose]

private lemma superOpHSNorm_triangle_sub {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A B C : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    superOpHSNorm (A - C) ≤ superOpHSNorm (A - B) + superOpHSNorm (B - C) := by
  rw [superOpHSNorm_eq_opNorm_vecMat, superOpHSNorm_eq_opNorm_vecMat, superOpHSNorm_eq_opNorm_vecMat]
  unfold opNorm
  have hsplit : vecMat (A - C) = vecMat (A - B) + vecMat (B - C) := by
    rw [vecMat_sub, vecMat_sub, vecMat_sub, sub_add_sub_cancel]
  rw [hsplit]
  exact norm_add_le _ _

private lemma polar_factor_gram_bound {d q : ℕ} {Λ S_r : Finset (Site d)} (hSr : S_r ⊆ Λ)
    (V_conj Ψ₁ : SuperOp d q Λ) (Φ₀ : SuperOp d q S_r) {ε₀ : ℝ}
    (hV_conj_unit : IsDoubledUnitary V_conj) (hΨ₁_eq : Ψ₁ = liftSuperOp hSr Φ₀)
    (hΨ₁_err : superOpHSNorm (V_conj - Ψ₁) ≤ ε₀)
    (hε₀_nn : 0 ≤ ε₀) (hε₀_le1 : ε₀ ≤ 1) :
    opNorm ((vecMat Φ₀)ᴴ * vecMat Φ₀ - 1) ≤ 3 * ε₀ := by
  have hV_unit_mat : IsUnitaryMat (vecMat V_conj) :=
    (isUnitaryMat_vecMat_iff V_conj).mpr hV_conj_unit
  have hUA : ‖vecMat V_conj - vecMat Ψ₁‖ ≤ ε₀ := by
    rw [← vecMat_sub]
    rw [superOpHSNorm_eq_opNorm_vecMat] at hΨ₁_err
    exact hΨ₁_err
  have hΨ_near : ‖(vecMat Ψ₁)ᴴ * vecMat Ψ₁ - 1‖ ≤ 3 * ε₀ :=
    gram_sub_one_norm_le_three_eps (vecMat V_conj) (vecMat Ψ₁)
      hV_unit_mat.1 (vecMat_opNorm_le_one_of_unitary V_conj hV_conj_unit)
      hUA hε₀_nn hε₀_le1
  have h1 : opNorm ((vecMat Φ₀)ᴴ * vecMat Φ₀ - 1) =
      superOpHSNorm (unvecMat ((vecMat Φ₀)ᴴ * vecMat Φ₀ - 1)) := by
    rw [superOpHSNorm_eq_opNorm_vecMat, vecMat_unvecMat]
  have h2 : superOpHSNorm (liftSuperOp hSr (unvecMat ((vecMat Φ₀)ᴴ * vecMat Φ₀ - 1))) =
      ‖(vecMat Ψ₁)ᴴ * vecMat Ψ₁ - 1‖ := by
    rw [superOpHSNorm_eq_opNorm_vecMat, ← vecMat_liftSuperOp_gram_sub_one hSr Φ₀, ← hΨ₁_eq]
    rfl
  rw [h1, ← superOpHSNorm_liftSuperOp hSr, h2]
  exact hΨ_near

private lemma opNorm_reindex_ulift.{u} {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    opNorm (Matrix.reindex (Equiv.ulift.{u}).symm (Equiv.ulift.{u}).symm A) = opNorm A := by
  unfold opNorm
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    let w : EuclideanSpace ℂ n := WithLp.toLp 2 fun i => v (Equiv.ulift.symm i)
    have hw : ‖w‖ = ‖v‖ := by
      have hsq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact Equiv.ulift.{u}.symm.sum_comp (fun x => ‖v x‖ ^ 2)
      have := congr_arg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this
    have himg : ‖Matrix.toEuclideanLin (Matrix.reindex Equiv.ulift.symm Equiv.ulift.symm A) v‖ =
        ‖Matrix.toEuclideanLin A w‖ := by
      have hsq : ‖Matrix.toEuclideanLin (Matrix.reindex Equiv.ulift.symm Equiv.ulift.symm A) v‖ ^ 2 =
          ‖Matrix.toEuclideanLin A w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        rw [← Equiv.ulift.{u}.symm.sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 2
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
        rw [← Equiv.ulift.{u}.symm.sum_comp]
        rfl
      have := congr_arg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this
    change ‖Matrix.toEuclideanLin (Matrix.reindex Equiv.ulift.symm Equiv.ulift.symm A) v‖ ≤ _
    rw [himg, ← hw]
    exact ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin A).toContinuousLinearMap w
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
    let v : EuclideanSpace ℂ (ULift.{u} n) := WithLp.toLp 2 fun i => w (Equiv.ulift i)
    have hv : ‖v‖ = ‖w‖ := by
      have hsq : ‖v‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact Equiv.ulift.{u}.sum_comp (fun x => ‖w x‖ ^ 2)
      have := congr_arg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this
    have himg : ‖Matrix.toEuclideanLin A w‖ =
        ‖Matrix.toEuclideanLin (Matrix.reindex Equiv.ulift.symm Equiv.ulift.symm A) v‖ := by
      have hsq : ‖Matrix.toEuclideanLin A w‖ ^ 2 =
          ‖Matrix.toEuclideanLin (Matrix.reindex Equiv.ulift.symm Equiv.ulift.symm A) v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        rw [← Equiv.ulift.{u}.symm.sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 2
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
        rw [← Equiv.ulift.{u}.symm.sum_comp]
        rfl
      have := congr_arg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this
    change ‖Matrix.toEuclideanLin A w‖ ≤ _
    rw [himg, ← hv]
    exact ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanLin (Matrix.reindex Equiv.ulift.symm Equiv.ulift.symm A)).toContinuousLinearMap v

private lemma polar_factor_type0 {d q : ℕ} (QI : MatrixInequalityFacts d q)
    {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (ε : ℝ)
    (h1 : 0 ≤ ε) (h2 : ε < 1 / 2) (h3 : opNorm (Aᴴ * A - 1) ≤ ε) :
    ∃ U : Matrix n n ℂ, IsUnitaryMat U ∧ opNorm (A - U) ≤ ε := by
  let e : ULift n ≃ n := Equiv.ulift
  let A_lift := Matrix.reindex e.symm e.symm A
  have h3_lift : opNorm (A_liftᴴ * A_lift - 1) ≤ ε := by
    have heq : A_liftᴴ * A_lift - 1 = Matrix.reindex e.symm e.symm (Aᴴ * A - 1) := by
      ext i j
      simp only [A_lift, Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.one_apply]
      rw [← e.symm.sum_comp]
      simp
    rw [heq, opNorm_reindex_ulift]
    exact h3
  obtain ⟨U_lift, hU_unit, hU_close⟩ := QI.polar_factor_near_unitary A_lift ε h1 h2 h3_lift
  let U := Matrix.reindex e e U_lift
  refine ⟨U, ?_, ?_⟩
  · constructor
    · ext i j
      have h := congr_fun (congr_fun hU_unit.1 (e.symm i)) (e.symm j)
      simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.one_apply] at h ⊢
      rw [← e.symm.sum_comp] at h
      simpa [Equiv.apply_eq_iff_eq] using h
    · ext i j
      have h := congr_fun (congr_fun hU_unit.2 (e.symm i)) (e.symm j)
      simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.one_apply] at h ⊢
      rw [← e.symm.sum_comp] at h
      simpa [Equiv.apply_eq_iff_eq] using h
  · have heq : A_lift - U_lift = Matrix.reindex e.symm e.symm (A - U) := by
      ext i j; simp [A_lift, U, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← opNorm_reindex_ulift (A - U), ← heq]
    exact hU_close

private lemma polar_factor_superOp_poly {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    (hPolar : ∀ {m : Type} [Fintype m] [DecidableEq m]
      (A : Matrix m m ℂ) (ε : ℝ),
      0 ≤ ε → ε < 1 / 2 → opNorm (Aᴴ * A - 1) ≤ ε →
      ∃ U : Matrix m m ℂ, IsUnitaryMat U ∧ opNorm (A - U) ≤ ε)
    (Φ₀ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) {ε : ℝ}
    (hε_nn : 0 ≤ ε) (hε_lt : ε < 1 / 2)
    (hΦ₀_near : opNorm ((vecMat Φ₀)ᴴ * vecMat Φ₀ - 1) ≤ ε) :
    ∃ W₀ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ,
      IsDoubledUnitary W₀ ∧ superOpHSNorm (Φ₀ - W₀) ≤ ε := by
  obtain ⟨W_mat, hW_mat_unit, hW_mat_close⟩ := hPolar (vecMat Φ₀) ε hε_nn hε_lt hΦ₀_near
  refine ⟨unvecMat W_mat,
    (isUnitaryMat_vecMat_iff _).mp (by rw [vecMat_unvecMat]; exact hW_mat_unit), ?_⟩
  rw [superOpHSNorm_eq_opNorm_vecMat, vecMat_sub, vecMat_unvecMat]
  exact hW_mat_close

/-- Helper (Step 3 of Lemma 6.2): given a doubled unitary `V_conj` on `Λ` and a
`SuperOpSupportedIn S_r` approximant `Ψ₁ = liftSuperOp hSr Φ₀` with `superOpHSNorm (V_conj - Ψ₁) ≤ ε₀`
(`3 * ε₀ < 1 / 2`), polar-factoring `Φ₀` yields a doubled unitary `W₀` on `S_r` with
`superOpHSNorm (V_conj - liftSuperOp hSr W₀) ≤ 4 * ε₀`. -/
private lemma polar_factor_liftSuperOp {d q : ℕ} {Λ S_r : Finset (Site d)} (hSr : S_r ⊆ Λ)
    (QI : MatrixInequalityFacts d q)
    (V_conj Ψ₁ : SuperOp d q Λ) (Φ₀ : SuperOp d q S_r) {ε₀ : ℝ}
    (hV_conj_unit : IsDoubledUnitary V_conj) (hΨ₁_eq : Ψ₁ = liftSuperOp hSr Φ₀)
    (hΨ₁_err : superOpHSNorm (V_conj - Ψ₁) ≤ ε₀)
    (hε₀_nn : 0 ≤ ε₀) (hε₀_small : ε₀ ≤ 1 / 16) :
    ∃ W₀ : SuperOp d q S_r,
      IsDoubledUnitary W₀ ∧ superOpHSNorm (V_conj - liftSuperOp hSr W₀) ≤ 4 * ε₀ := by
  have : Nonempty (Config d q Λ) := ⟨fun _ => 0⟩
  have : Nonempty (Config d q S_r) := ⟨fun _ => 0⟩
  have hΦ₀_near : opNorm ((vecMat Φ₀)ᴴ * vecMat Φ₀ - 1) ≤ 3 * ε₀ :=
    polar_factor_gram_bound hSr V_conj Ψ₁ Φ₀ hV_conj_unit hΨ₁_eq hΨ₁_err hε₀_nn
      (by linarith only [hε₀_small])
  obtain ⟨W₀, hW₀_unit, hΦW⟩ :=
    polar_factor_superOp_poly (fun {m} [Fintype m] [DecidableEq m] => polar_factor_type0 QI)
      Φ₀ (by linarith only [hε₀_nn]) (by linarith only [hε₀_small]) hΦ₀_near
  have htri : superOpHSNorm (V_conj - liftSuperOp hSr W₀) ≤
      superOpHSNorm (V_conj - Ψ₁) + superOpHSNorm (Ψ₁ - liftSuperOp hSr W₀) :=
    superOpHSNorm_triangle_sub V_conj Ψ₁ (liftSuperOp hSr W₀)
  have hΨW : superOpHSNorm (Ψ₁ - liftSuperOp hSr W₀) ≤ 3 * ε₀ := by
    rw [hΨ₁_eq, liftSuperOp_sub, superOpHSNorm_liftSuperOp]
    exact hΦW
  exact ⟨W₀, hW₀_unit, htri.trans ((add_le_add hΨ₁_err hΨW).trans_eq (by ring))⟩

private lemma bellState_eq_smul_embedOp {d q : ℕ} {Λ S : Finset (Site d)} (hS : S ⊆ Λ) :
    bellState (q := q) Λ =
      (((Real.sqrt ((2 : ℝ) ^ (q * (Λ \ S).card)))⁻¹ : ℝ) : ℂ) •
        embedOp hS (bellState (q := q) S) := by
  have hcard_add : S.card + (Λ \ S).card = Λ.card := by
    rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card hS
  have hpow_mul : (2 : ℝ) ^ (q * Λ.card) =
      (2 : ℝ) ^ (q * S.card) * (2 : ℝ) ^ (q * (Λ \ S).card) := by
    rw [← pow_add, ← mul_add, hcard_add]
  have hsqrt_mul : Real.sqrt ((2 : ℝ) ^ (q * Λ.card)) =
      Real.sqrt ((2 : ℝ) ^ (q * S.card)) * Real.sqrt ((2 : ℝ) ^ (q * (Λ \ S).card)) := by
    rw [hpow_mul, Real.sqrt_mul (by positivity)]
  ext a b
  simp only [bellState, embedOp, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    have hall : ∀ i : Λ, i.1 ∉ S → a i = a i := fun _ _ => rfl
    rw [ite_eq_left_iff.mpr (fun hn => absurd rfl hn),
      ite_eq_left_iff.mpr (fun hn => absurd hall hn),
      ite_eq_left_iff.mpr (fun hn => absurd rfl hn), mul_one, mul_one, hsqrt_mul]
    push_cast; rw [mul_inv, mul_comm]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hab), mul_zero]
    by_cases hout : ∀ i : Λ, i.1 ∉ S → a i = b i
    · rw [ite_eq_left_iff.mpr (fun hn => absurd hout hn)]
      have hneS : (fun x : S => a ⟨x.1, hS x.2⟩) ≠ (fun x : S => b ⟨x.1, hS x.2⟩) := by
        intro hEq; apply hab; funext i
        by_cases hi : i.1 ∈ S
        · exact congr_fun hEq ⟨i.1, hi⟩
        · exact hout i hi
      rw [ite_eq_right_iff.mpr (fun h => absurd h hneS), mul_zero, mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hout), mul_zero]

private lemma liftSuperOp_embedOp {d q : ℕ} {Λ S : Finset (Site d)} (hS : S ⊆ Λ)
    (Φ₀ : SuperOp d q S) (A : Op d q S) :
    liftSuperOp hS Φ₀ (embedOp hS A) = embedOp hS (Φ₀ A) := by
  ext u v
  simp only [liftSuperOp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  have hsl : opSlice (embedOp hS A) (splitCfg hS u).2 (splitCfg hS v).2 =
      if (splitCfg hS u).2 = (splitCfg hS v).2 then A else 0 := by
    ext x y; simp only [opSlice, embedOp, Matrix.of_apply]
    by_cases hab : (splitCfg hS u).2 = (splitCfg hS v).2
    · have hcond : ∀ i : Λ, i.1 ∉ S →
          mergeConfig x (splitCfg hS u).2 i = mergeConfig y (splitCfg hS v).2 i := by
        intro i hi
        simp only [mergeConfig, hi, ↓reduceDIte]
        exact congr_fun hab ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩
      rw [ite_eq_left_iff.mpr (fun hn => absurd hcond hn),
        ite_eq_left_iff.mpr (fun hn => absurd hab hn)]
      congr 1 <;> funext z <;> simp [mergeConfig, z.2]
    · have hcond : ¬∀ i : Λ, i.1 ∉ S →
          mergeConfig x (splitCfg hS u).2 i = mergeConfig y (splitCfg hS v).2 i := by
        intro hall; apply hab; funext z
        have hz : z.1 ∉ S := (Finset.mem_sdiff.mp z.2).2
        simpa [mergeConfig, hz] using hall ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩ hz
      rw [ite_eq_right_iff.mpr (fun h => absurd h hcond),
        ite_eq_right_iff.mpr (fun h => absurd h hab)]; rfl
  rw [hsl]
  simp only [embedOp, Matrix.of_apply]
  have hiff : (splitCfg hS u).2 = (splitCfg hS v).2 ↔ ∀ i : Λ, i.1 ∉ S → u i = v i := by
    constructor
    · intro h i hi; exact congr_fun h ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩
    · intro h; funext z; exact h ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩ (Finset.mem_sdiff.mp z.2).2
  by_cases hcond : ∀ i : Λ, i.1 ∉ S → u i = v i
  · rw [ite_eq_left_iff.mpr (fun hn => absurd (hiff.mpr hcond) hn),
      ite_eq_left_iff.mpr (fun hn => absurd hcond hn)]
    rfl
  · rw [ite_eq_right_iff.mpr (fun h => absurd (hiff.mp h) hcond),
      ite_eq_right_iff.mpr (fun h => absurd h hcond), map_zero]
    rfl

private lemma isState_mul_conjTranspose_of_hsNorm_one {d q : ℕ} {Λ : Finset (Site d)}
    {V : Op d q Λ} (hV : hsNorm V = 1) :
    IsState (V * Vᴴ) := by
  refine ⟨by simpa [Matrix.conjTranspose_conjTranspose] using
    Matrix.posSemidef_conjTranspose_mul_self Vᴴ, ?_⟩
  have h1 : (hsNorm V) ^ 2 = (hsInner V V).re := by
    rw [hsNorm_sq_eq_sum_poly, ← trace_conj_mul_re_eq_sum_poly]; rfl
  have htr_re : (V * Vᴴ).trace.re = 1 := by
    rw [Matrix.trace_mul_comm]; simpa [hsInner, hV] using h1.symm
  have htr_im : (V * Vᴴ).trace.im = 0 := by
    have hconj : star (V * Vᴴ).trace = (V * Vᴴ).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have h2 := congr_arg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at h2
    linarith only [h2]
  exact Complex.ext htr_re htr_im

private lemma lemma62_eps_bound {C_u c_u θ_u : ℝ} {n sCard : ℕ}
    (hCu : 0 < C_u) (hcu : 0 < c_u) (hθu : 0 < θ_u)
    (hn_pos : 1 ≤ n) (hs_le : sCard ≤ n) :
    let A := max 1 ((6 + Real.log (16 * C_u + 4)) / c_u)
    let r := Nat.ceil ((A * (1 + Real.log (2 * (n : ℝ)))) ^ (1 / θ_u))
    let ε₀ := C_u * (sCard : ℝ) * Real.exp (-c_u * (r : ℝ) ^ θ_u)
    ε₀ ≤ (1 / 16 : ℝ) * (2 * (n : ℝ)) ^ (-5 : ℤ) ∧ ε₀ ≤ 1 / 16 := by
  intro A r ε₀
  have hA_ge1 : 1 ≤ A := le_max_left _ _
  have hA_pos : 0 < A := by linarith only [hA_ge1]
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_pos
  have h2n_ge2 : (2 : ℝ) ≤ 2 * (n : ℝ) := by linarith only [hn_ge1]
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by linarith only [h2n_ge2]
  have hlog2n_nn : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith only [h2n_ge2])
  have hbase_ge1 : 1 ≤ 1 + Real.log (2 * (n : ℝ)) := by linarith only [hlog2n_nn]
  have hr_ge : (A * (1 + Real.log (2 * (n : ℝ)))) ^ (1 / θ_u) ≤ (r : ℝ) := Nat.le_ceil _
  have hr_pow : A * (1 + Real.log (2 * (n : ℝ))) ≤ (r : ℝ) ^ θ_u := by
    have hbase_nn : 0 ≤ A * (1 + Real.log (2 * (n : ℝ))) := by positivity
    calc
      A * (1 + Real.log (2 * (n : ℝ)))
        = ((A * (1 + Real.log (2 * (n : ℝ)))) ^ (1 / θ_u)) ^ θ_u := by
          rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel hθu.ne', Real.rpow_one]
      _ ≤ (r : ℝ) ^ θ_u := Real.rpow_le_rpow (by positivity) hr_ge hθu.le
  have hcA : 6 + Real.log (16 * C_u + 4) ≤ c_u * A := by
    have h1 : (6 + Real.log (16 * C_u + 4)) / c_u ≤ A := le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 hcu.le
    rwa [mul_div_cancel₀ _ hcu.ne'] at h2
  have hexp_arg : Real.log (16 * C_u + 4) + 6 * Real.log (2 * (n : ℝ)) ≤ c_u * (r : ℝ) ^ θ_u := by
    have h1 : (6 + Real.log (16 * C_u + 4)) * (1 + Real.log (2 * (n : ℝ))) ≤ c_u * (r : ℝ) ^ θ_u := by
      calc
        (6 + Real.log (16 * C_u + 4)) * (1 + Real.log (2 * (n : ℝ)))
          ≤ (c_u * A) * (1 + Real.log (2 * (n : ℝ))) :=
            mul_le_mul_of_nonneg_right hcA (by linarith only [hbase_ge1])
        _ = c_u * (A * (1 + Real.log (2 * (n : ℝ)))) := by ring
        _ ≤ c_u * (r : ℝ) ^ θ_u := mul_le_mul_of_nonneg_left hr_pow hcu.le
    have hlog16_nn : 0 ≤ Real.log (16 * C_u + 4) := Real.log_nonneg (by linarith only [hCu])
    nlinarith only [h1, hlog16_nn, hlog2n_nn]
  have hS_le_2n : (sCard : ℝ) ≤ 2 * (n : ℝ) := by
    have hle : (sCard : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hs_le
    linarith only [hle, hn_ge1]
  have hexp_le : Real.exp (-c_u * (r : ℝ) ^ θ_u) ≤
      (16 * C_u + 4)⁻¹ * (2 * (n : ℝ)) ^ (-6 : ℤ) := by
    have hrhs_eq : (16 * C_u + 4)⁻¹ * (2 * (n : ℝ)) ^ (-6 : ℤ) =
        Real.exp (-(Real.log (16 * C_u + 4) + 6 * Real.log (2 * (n : ℝ)))) := by
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by linarith only [hCu] : (0 : ℝ) < 16 * C_u + 4)]
      congr 1
      rw [zpow_neg, show (6 : ℤ) = ((6 : ℕ) : ℤ) from rfl, zpow_natCast, Real.exp_neg,
        show (6 : ℝ) * Real.log (2 * (n : ℝ)) = ((6 : ℕ) : ℝ) * Real.log (2 * (n : ℝ)) from by norm_num,
        ← Real.log_pow, Real.exp_log (by positivity)]
    rw [hrhs_eq]
    exact Real.exp_le_exp.mpr (by linarith only [hexp_arg])
  have hε₀_le : ε₀ ≤ (1 / 16 : ℝ) * (2 * (n : ℝ)) ^ (-5 : ℤ) := by
    calc
      ε₀ = C_u * (sCard : ℝ) * Real.exp (-c_u * (r : ℝ) ^ θ_u) := rfl
      _ ≤ C_u * (2 * (n : ℝ)) * ((16 * C_u + 4)⁻¹ * (2 * (n : ℝ)) ^ (-6 : ℤ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hS_le_2n hCu.le) hexp_le (Real.exp_pos _).le (by positivity)
      _ = (C_u * (16 * C_u + 4)⁻¹) * ((2 * (n : ℝ)) * (2 * (n : ℝ)) ^ (-6 : ℤ)) := by ring
      _ ≤ (1 / 16 : ℝ) * (2 * (n : ℝ)) ^ (-5 : ℤ) := by
          have hfrac : C_u * (16 * C_u + 4)⁻¹ ≤ 1 / 16 := by
            rw [mul_inv_le_iff₀ (by linarith only [hCu] : (0 : ℝ) < 16 * C_u + 4)]
            linarith only [hCu]
          have hpow : (2 * (n : ℝ)) * (2 * (n : ℝ)) ^ (-6 : ℤ) =
              (2 * (n : ℝ)) ^ (-5 : ℤ) := by
            rw [← zpow_one_add₀ h2n_pos.ne']; norm_num
          rw [hpow]
          exact mul_le_mul_of_nonneg_right hfrac (by positivity)
  have hpow_le1 : (2 * (n : ℝ)) ^ (-5 : ℤ) ≤ 1 := by
    rw [zpow_neg, show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [h2n_ge2]))
  exact ⟨hε₀_le, by linarith only [hε₀_le, hpow_le1]⟩

private lemma hsNorm_bellState {d q : ℕ} (S : Finset (Site d)) :
    hsNorm (bellState (q := q) S) = 1 := by
  have hsq : (hsNorm (bellState (q := q) S)) ^ 2 = 1 := by
    rw [hsNorm_sq_eq_sum_poly]
    have hdiag : ∀ a b : Config d q S, ‖bellState (q := q) S a b‖ ^ 2 =
        if a = b then ((2 : ℝ) ^ (q * S.card))⁻¹ else 0 := by
      intro a b
      simp only [bellState, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hab : a = b
      · subst hab
        rw [ite_eq_left_iff.mpr (fun hn => absurd rfl hn),
          ite_eq_left_iff.mpr (fun hn => absurd rfl hn), mul_one, norm_inv,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          inv_pow, Real.sq_sqrt (by positivity)]
      · rw [ite_eq_right_iff.mpr (fun hn => absurd hn hab),
          ite_eq_right_iff.mpr (fun hn => absurd hn hab), mul_zero, norm_zero, zero_pow two_ne_zero]
    simp_rw [hdiag]
    have hsum : ∑ a : Config d q S, ∑ b : Config d q S,
        (if a = b then ((2 : ℝ) ^ (q * S.card))⁻¹ else 0) =
        ∑ _a : Config d q S, ((2 : ℝ) ^ (q * S.card))⁻¹ := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [Ne.symm hba]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul]
    push_cast; rw [← pow_mul, mul_inv_cancel₀ (by positivity)]
  nlinarith [hsNorm_nonneg_poly (bellState (q := q) S)]

/-! ### Section 4: Main theorem `proof_lem_6_2_terminal_sector_entropy` -/

/-- Proof of **Lemma 6.2** (Entropy in a terminal sector) against the locked Gate 1 signature. -/
theorem lem_6_2_terminal_sector_entropy_proved {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (QI : MatrixInequalityFacts d q) (_hScreen : HasExpScreening Fam) :
    ∀ (C_u c_u θ_u : ℝ), 0 < C_u → 0 < c_u → 0 < θ_u → θ_u ≤ 1 →
      ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧
        ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
          ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
            let D := partialInsertionHam I Λ y s
            ∀ (U Uinv : SuperOp d q Λ), IsFirstTransport D C_u c_u θ_u U Uinv →
              ∀ (S : Finset (Site d)), S ⊆ Λ → ∀ (V : Op d q Λ),
                V.IsHermitian → hsNorm V = 1 →
                (∀ i ∈ S, transportedQ U Uinv i V = V) →
                (∀ i ∈ Λ \ S, transportedP U Uinv i V = V) →
                homEnt (gibbsState D) V ≤
                  C * (S.card : ℝ) * (1 + Real.log (2 * (Λ.card : ℝ))) ^ k := by
  intro C_u c_u θ_u hCu hcu hθu _hθu1
  -- Choose uniform constants `k = d / θ_u` and `C` depending ONLY on `(d, q, J, C_u, c_u, θ_u)`!
  let A : ℝ := max 1 ((6 + Real.log (16 * C_u + 4)) / c_u)
  have hA_ge1 : 1 ≤ A := le_max_left _ _
  have hA_pos : 0 < A := by linarith
  let k : ℝ := (d : ℝ) / θ_u
  have hk_nn : 0 ≤ k := by positivity
  let C_r : ℝ := 2 * A ^ (1 / θ_u) + 3
  have hCr_pos : 0 < C_r := by positivity
  let Jp : ℝ := max J 0
  have hJp_nn : 0 ≤ Jp := le_max_right _ _
  let C : ℝ := (2 * (q : ℝ) * Real.log 2 + 2 * Jp + 1) * C_r ^ d +
      (q : ℝ) * Real.log 2 + 2 * Real.log 2 + Jp + 1
  have hC_pos : 0 < C := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  refine ⟨C, k, hC_pos, hk_nn, ?_⟩
  intro I Λ hMem y _hy s hs D U Uinv hFT S hS V hV_herm hV_norm _hQ hP
  have : Nonempty (Config d q Λ) := ⟨fun _ => 0⟩
  have hΛ_ne : Λ.Nonempty := Fam.nonempty_of_mem I Λ hMem
  have hn_pos : 1 ≤ Λ.card := Finset.one_le_card.mpr hΛ_ne
  have hD_herm : D.IsHermitian := partialInsertionHam_isHermitian I Λ y s
  have hJ_le_Jp : J ≤ Jp := le_max_left J 0
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2n_nn : 0 ≤ Real.log (2 * (Λ.card : ℝ)) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ (Λ.card : ℝ) := Nat.one_le_cast.mpr hn_pos
    linarith
  have hbase_ge1 : 1 ≤ 1 + Real.log (2 * (Λ.card : ℝ)) := by linarith
  -- Unpack `IsFirstTransport`
  rcases hFT with ⟨hU_unit, hUinv_unit, hU_Uinv, hUinv_U, _hU_herm, _hUinv_herm, hU_bell, hFT_loc⟩
  -- Express `homEnt (gibbsState D) V = relEnt (V * Vᴴ) (gibbsState D)`.
  have hhom_eq_relEnt : homEnt (gibbsState D) V = relEnt (V * Vᴴ) (gibbsState D) := by
    unfold homEnt relEnt
    rw [ite_eq_right_iff.mpr (fun h => absurd (hV_norm.symm.trans h) one_ne_zero)]
    simp [hV_norm, hV_herm.eq]
  rw [hhom_eq_relEnt]
  -- Extract `W_pre := Uinv V` with `∀ i ∈ Λ \ S, bellProj i W_pre = W_pre` and `hsNorm W_pre = 1`.
  let W_pre : Op d q Λ := Uinv V
  have hW_pre_norm : hsNorm W_pre = 1 := by
    have hsq : (hsNorm W_pre) ^ 2 = (hsNorm V) ^ 2 := by
      have h1 : (hsNorm W_pre) ^ 2 = (hsInner W_pre W_pre).re := by
        rw [hsNorm_sq_eq_sum_poly, ← trace_conj_mul_re_eq_sum_poly]; rfl
      have h2 : (hsNorm V) ^ 2 = (hsInner V V).re := by
        rw [hsNorm_sq_eq_sum_poly, ← trace_conj_mul_re_eq_sum_poly]; rfl
      rw [h1, h2, hUinv_unit V V]
    nlinarith [hsNorm_nonneg_poly W_pre, hsNorm_nonneg_poly V, hV_norm]
  have hW_pre_bell : ∀ i ∈ Λ \ S, bellProj i W_pre = W_pre := by
    intro i hi
    have hPi : U (bellProj i (Uinv V)) = V := hP i hi
    have hcomp := congr_arg Uinv hPi
    have hcancel : Uinv (U (bellProj i (Uinv V))) = bellProj i (Uinv V) := by
      simpa [LinearMap.comp_apply] using LinearMap.congr_fun hUinv_U (bellProj i (Uinv V))
    rw [hcancel] at hcomp
    exact hcomp
  obtain ⟨M₀, hW_pre_eq⟩ := embedOp_of_bellProj_fixed hS hW_pre_bell
  -- Case split on `S = ∅` vs `S.Nonempty`!
  by_cases hS0 : S = ∅
  · subst hS0
    let e0 : Config d q ∅ := fun x => False.elim (Finset.notMem_empty x.1 x.2)
    have hM0_scalar : M₀ = (M₀ e0 e0) • (1 : Op d q ∅) := by
      ext a b
      have ha : a = e0 := by funext x; exact False.elim (Finset.notMem_empty x.1 x.2)
      have hb : b = e0 := by funext x; exact False.elim (Finset.notMem_empty x.1 x.2)
      subst ha; subst hb; simp
    let α : ℂ := M₀ e0 e0 * (Real.sqrt ((2 : ℝ) ^ (q * Λ.card)) : ℂ)
    have hW_scalar : W_pre = α • bellState Λ := by
      rw [hW_pre_eq, hM0_scalar]
      ext a b
      simp only [embedOp, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, bellState,
        smul_eq_mul, α]
      have hsq_ne : (Real.sqrt ((2 : ℝ) ^ (q * Λ.card)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
      by_cases hab : a = b
      · subst hab
        have hall : ∀ i : Λ, i.1 ∉ (∅ : Finset (Site d)) → a i = a i := fun _ _ => rfl
        rw [ite_eq_left_iff.mpr (fun hn => absurd hall hn),
          ite_eq_left_iff.mpr (fun hn => absurd rfl hn),
          ite_eq_left_iff.mpr (fun hn => absurd rfl hn), mul_one, mul_one]
        field_simp [hsq_ne]
      · have hnot : ¬∀ i : Λ, i.1 ∉ (∅ : Finset (Site d)) → a i = b i := by
          intro hall; apply hab; funext i; exact hall i (Finset.notMem_empty _)
        rw [ite_eq_right_iff.mpr (fun hn => absurd hn hnot),
          ite_eq_right_iff.mpr (fun hn => absurd hn hab), mul_zero, mul_zero]
    have hV_eq : V = α • gibbsPurif D := by
      have h1 : U W_pre = V := by
        simpa [W_pre, LinearMap.comp_apply] using LinearMap.congr_fun hU_Uinv V
      rw [← h1, hW_scalar, map_smul, hU_bell]
    have hα_norm : ‖α‖ = 1 := by
      have hgp_norm : hsNorm (gibbsPurif D) = 1 := by
        obtain ⟨_, hσ_pos, hσ_tr, _⟩ := gibbsState_posDef_and_log hD_herm
        have hgpH : (gibbsPurif D).IsHermitian := cfc_isHermitian_poly hσ_pos.isHermitian Real.sqrt
        have hgp2 : (gibbsPurif D)ᴴ * gibbsPurif D = gibbsState D := by
          rw [hgpH.eq]; unfold gibbsPurif
          rw [cfc_mul_cfc_poly hσ_pos.isHermitian]
          have heq : cfc (fun u => Real.sqrt u * Real.sqrt u) (gibbsState D) =
              cfc (fun u => u) (gibbsState D) :=
            cfc_congr_eig_poly hσ_pos.isHermitian fun i =>
              Real.mul_self_sqrt (hσ_pos.eigenvalues_pos i).le
          rw [heq, cfc_id_eq_poly hσ_pos.isHermitian]
        unfold hsNorm; rw [hgp2, hσ_tr, Complex.one_re, Real.sqrt_one]
      have h1 := hV_norm
      rw [hV_eq, hsNorm_smul_poly, hgp_norm, mul_one] at h1
      exact h1
    have hVVh_eq : V * Vᴴ = gibbsState D := by
      obtain ⟨_, hσ_pos, _, _⟩ := gibbsState_posDef_and_log hD_herm
      have hgpH : (gibbsPurif D).IsHermitian := cfc_isHermitian_poly hσ_pos.isHermitian Real.sqrt
      have hgp2 : gibbsPurif D * (gibbsPurif D)ᴴ = gibbsState D := by
        rw [hgpH.eq]; unfold gibbsPurif
        rw [cfc_mul_cfc_poly hσ_pos.isHermitian]
        have heq : cfc (fun u => Real.sqrt u * Real.sqrt u) (gibbsState D) =
            cfc (fun u => u) (gibbsState D) :=
          cfc_congr_eig_poly hσ_pos.isHermitian fun i =>
            Real.mul_self_sqrt (hσ_pos.eigenvalues_pos i).le
        rw [heq, cfc_id_eq_poly hσ_pos.isHermitian]
      rw [hV_eq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hgp2]
      have hα2 : α * star α = 1 := by
        rw [Complex.star_def, mul_comm, Complex.conj_mul', hα_norm]; simp
      rw [hα2, one_smul]
    rw [hVVh_eq]
    unfold relEnt
    simp
  · -- Case 2: `S.Nonempty` (`1 ≤ S.card`).
    have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS0
    have hS_pos : 1 ≤ S.card := Finset.one_le_card.mpr hS_ne
    have : Nonempty (Config d q S) := ⟨fun _ => 0⟩
    have hhs_embed : ∀ A : Op d q S,
        hsNorm (embedOp hS A) = Real.sqrt ((2 : ℝ) ^ (q * (Λ \ S).card)) * hsNorm A := by
      intro A
      have hsq : (hsNorm (embedOp hS A)) ^ 2 = (2 : ℝ) ^ (q * (Λ \ S).card) * (hsNorm A) ^ 2 := by
        have h1 : (hsNorm (embedOp hS A)) ^ 2 = (hsInner (embedOp hS A) (embedOp hS A)).re := by
          rw [hsNorm_sq_eq_sum_poly, ← trace_conj_mul_re_eq_sum_poly]; rfl
        rw [h1, hsInner_eq_sum_opSlice hS, Complex.re_sum]
        have hsl : ∀ a b : Config d q (Λ \ S),
            opSlice (embedOp hS A) a b = if a = b then A else 0 := by
          intro a b; ext x y
          simp only [opSlice, embedOp, Matrix.of_apply]
          by_cases hab : a = b
          · subst hab
            have hcond : ∀ i : Λ, i.1 ∉ S → mergeConfig x a i = mergeConfig y a i := fun i hi => by
              simp [mergeConfig, hi]
            rw [ite_eq_left_iff.mpr (fun hn => absurd hcond hn),
              ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]
            congr 1 <;> funext z <;> simp [mergeConfig, z.2]
          · have hcond : ¬∀ i : Λ, i.1 ∉ S → mergeConfig x a i = mergeConfig y b i := by
              intro hall; apply hab; funext z
              have hz : z.1 ∉ S := (Finset.mem_sdiff.mp z.2).2
              simpa [mergeConfig, hz] using hall ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩ hz
            rw [ite_eq_right_iff.mpr (fun hn => absurd hn hcond),
              ite_eq_right_iff.mpr (fun hn => absurd hn hab)]
            rfl
        simp_rw [hsl]
        have hsum_eq : ∑ a : Config d q (Λ \ S),
            (∑ b : Config d q (Λ \ S), hsInner (if a = b then A else 0) (if a = b then A else 0)).re =
            ∑ _a : Config d q (Λ \ S), (hsNorm A) ^ 2 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single a]
          · simp only [ite_true]
            rw [hsNorm_sq_eq_sum_poly, ← trace_conj_mul_re_eq_sum_poly]; rfl
          · intro b _ hba; simp [Ne.symm hba, hsInner]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul]
        push_cast; rw [← pow_mul]
      have hL := hsNorm_nonneg_poly (embedOp hS A)
      have hR : 0 ≤ Real.sqrt ((2 : ℝ) ^ (q * (Λ \ S).card)) * hsNorm A :=
        mul_nonneg (Real.sqrt_nonneg _) (hsNorm_nonneg_poly A)
      have hsqR : (Real.sqrt ((2 : ℝ) ^ (q * (Λ \ S).card)) * hsNorm A) ^ 2 =
          (2 : ℝ) ^ (q * (Λ \ S).card) * (hsNorm A) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    let cOut : ℝ := Real.sqrt ((2 : ℝ) ^ (q * (Λ \ S).card))
    have hcOut_pos : 0 < cOut := Real.sqrt_pos.mpr (by positivity)
    let w₀ : Op d q S := (cOut : ℂ) • M₀
    have hw₀_norm : hsNorm w₀ = 1 := by
      have h1 := hW_pre_norm
      rw [hW_pre_eq, hhs_embed M₀] at h1
      rw [hsNorm_smul_poly, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcOut_pos]
      exact h1
    have hbellS_norm : hsNorm (bellState (q := q) S) = 1 := hsNorm_bellState S
    obtain ⟨V_S0, hVS0_unit, hVS0_map⟩ := householder_unitary_exists (bellState (q := q) S) w₀ hbellS_norm hw₀_norm
    let V_S : SuperOp d q Λ := liftSuperOp hS V_S0
    have hVS_supp : SuperOpSupportedIn S hS V_S := liftSuperOp_supportedIn hS V_S0
    have hVS_unit : IsDoubledUnitary V_S := liftSuperOp_isDoubledUnitary hS hVS0_unit
    have hVS_norm : superOpHSNorm V_S = 1 := superOpHSNorm_eq_one_of_unitary V_S hVS_unit
    have hVS_bell : V_S (bellState (q := q) Λ) = W_pre := by
      rw [bellState_eq_smul_embedOp hS, map_smul, liftSuperOp_embedOp hS V_S0, hVS0_map, hW_pre_eq]
      have hsmul_emb : ((cOut⁻¹ : ℝ) : ℂ) • embedOp hS w₀ = embedOp hS (((cOut⁻¹ : ℝ) : ℂ) • w₀) := by
        ext a b; simp only [embedOp, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; split_ifs <;> simp
      change ((cOut⁻¹ : ℝ) : ℂ) • embedOp hS w₀ = embedOp hS M₀
      rw [hsmul_emb]
      congr 1
      simp only [w₀, smul_smul]
      have hcancel : ((cOut⁻¹ : ℝ) : ℂ) * (cOut : ℂ) = 1 := by
        have hne : (cOut : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcOut_pos.ne'
        push_cast; exact inv_mul_cancel₀ hne
      rw [hcancel, one_smul]
    -- Therefore `(U ∘ V_S ∘ Uinv) (gibbsPurif D) = V`!
    let V_conj : SuperOp d q Λ := U.comp (V_S.comp Uinv)
    have hV_conj_unit : IsDoubledUnitary V_conj := fun X Y => by
      change hsInner (U (V_S (Uinv X))) (U (V_S (Uinv Y))) = hsInner X Y
      rw [hU_unit, hVS_unit, hUinv_unit]
    have hV_conj_map : V_conj (gibbsPurif D) = V := by
      simp only [V_conj, LinearMap.comp_apply]
      have h1 : Uinv (gibbsPurif D) = bellState Λ := by
        rw [← hU_bell]
        simpa [LinearMap.comp_apply] using LinearMap.congr_fun hUinv_U (bellState Λ)
      rw [h1, hVS_bell]
      simpa [W_pre, LinearMap.comp_apply] using LinearMap.congr_fun hU_Uinv V
    -- Step 2: Choose radius `r` and approximate `V_conj` on `S_r = nbhd Λ S r`!
    let r : ℕ := Nat.ceil ((A * (1 + Real.log (2 * (Λ.card : ℝ)))) ^ (1 / θ_u))
    let S_r : Finset (Site d) := nbhd Λ S r
    have hSr : S_r ⊆ Λ := Finset.filter_subset _ _
    have : Nonempty (Config d q S_r) := ⟨fun _ => 0⟩
    obtain ⟨Ψ₁, hΨ₁_supp, hΨ₁_err⟩ := (hFT_loc S hS V_S hVS_supp r).1
    rw [hVS_norm, mul_one] at hΨ₁_err
    -- Bound `ε₀ := C_u * S.card * exp (-c_u * r ^ θ_u) ≤ (1 / 16) * (2 * Λ.card) ^ (-5)`!
    let ε₀ : ℝ := C_u * (S.card : ℝ) * Real.exp (-c_u * (r : ℝ) ^ θ_u)
    have hε₀_nn : 0 ≤ ε₀ := by positivity
    obtain ⟨hε₀_le, hε₀_small⟩ :=
      lemma62_eps_bound hCu hcu hθu hn_pos (Finset.card_le_card hS)
    -- Step 3: Polar-factor `Φ₀` on `S_r` via `QI.polar_factor_near_unitary` to get doubled unitary `W_r`!
    rcases hΨ₁_supp with ⟨Φ₀, hΦ₀⟩
    have hΨ₁_eq : Ψ₁ = liftSuperOp hSr Φ₀ := eq_liftSuperOp_of_supportedIn hSr hΦ₀
    obtain ⟨W₀, hW₀_unit, hWr_close⟩ :=
      polar_factor_liftSuperOp hSr QI V_conj Ψ₁ Φ₀ hV_conj_unit hΨ₁_eq hΨ₁_err hε₀_nn hε₀_small
    let W_r : SuperOp d q Λ := liftSuperOp hSr W₀
    have hWr_unit : IsDoubledUnitary W_r := liftSuperOp_isDoubledUnitary hSr hW₀_unit
    -- Step 4: Define localized unit vector `Vtilde := W_r (gibbsPurif D)` and states `ρ_V, ρ_tilde, σ`.
    let Vtilde : Op d q Λ := W_r (gibbsPurif D)
    obtain ⟨_, hσ_pos, hσ_tr, _⟩ := gibbsState_posDef_and_log hD_herm
    have hgp_norm : hsNorm (gibbsPurif D) = 1 := by
      have hgpH : (gibbsPurif D).IsHermitian := cfc_isHermitian_poly hσ_pos.isHermitian Real.sqrt
      have hgp2 : (gibbsPurif D)ᴴ * gibbsPurif D = gibbsState D := by
        rw [hgpH.eq]; unfold gibbsPurif
        rw [cfc_mul_cfc_poly hσ_pos.isHermitian]
        have heq := cfc_congr_eig_poly hσ_pos.isHermitian
          (f := fun u => Real.sqrt u * Real.sqrt u) (g := fun u => u)
          fun i => Real.mul_self_sqrt (hσ_pos.eigenvalues_pos i).le
        rw [heq, cfc_id_eq_poly hσ_pos.isHermitian]
      unfold hsNorm; rw [hgp2, hσ_tr, Complex.one_re, Real.sqrt_one]
    have hVtilde_norm : hsNorm Vtilde = 1 := by
      have hsq : (hsNorm Vtilde) ^ 2 = (hsNorm (gibbsPurif D)) ^ 2 := by
        have h1 : (hsNorm Vtilde) ^ 2 = (hsInner Vtilde Vtilde).re := by
          rw [hsNorm_sq_eq_sum_poly, ← trace_conj_mul_re_eq_sum_poly]; rfl
        have h2 : (hsNorm (gibbsPurif D)) ^ 2 = (hsInner (gibbsPurif D) (gibbsPurif D)).re := by
          rw [hsNorm_sq_eq_sum_poly, ← trace_conj_mul_re_eq_sum_poly]; rfl
        rw [h1, h2, hWr_unit]
      nlinarith only [hsq, hsNorm_nonneg_poly Vtilde, hgp_norm]
    have hV_diff : hsNorm (V - Vtilde) ≤ 4 * ε₀ := by
      have heq : V - Vtilde = (V_conj - W_r) (gibbsPurif D) := by
        simp [hV_conj_map, Vtilde]
      rw [heq]
      calc
        hsNorm ((V_conj - W_r) (gibbsPurif D))
          ≤ superOpHSNorm (V_conj - W_r) * hsNorm (gibbsPurif D) :=
            hsNorm_apply_le_superOpHSNorm _ _
        _ ≤ 4 * ε₀ * 1 := by rw [hgp_norm]; exact mul_le_mul_of_nonneg_right hWr_close zero_le_one
        _ = 4 * ε₀ := mul_one _
    let ρ_V : Op d q Λ := V * Vᴴ
    let ρ_tilde : Op d q Λ := Vtilde * Vtildeᴴ
    let σ : Op d q Λ := gibbsState D
    have hρV_state : IsState ρ_V := isState_mul_conjTranspose_of_hsNorm_one hV_norm
    have hρtilde_state : IsState ρ_tilde := isState_mul_conjTranspose_of_hsNorm_one hVtilde_norm
    have hσ_state : IsState σ := ⟨hσ_pos.posSemidef, hσ_tr⟩
    -- Marginal preservation: `partialTrace (X := Λ \ S_r) ρ_tilde = partialTrace (X := Λ \ S_r) σ`!
    have hmarg : partialTrace (X := Λ \ S_r) ρ_tilde = partialTrace (X := Λ \ S_r) σ := by
      have hgp2 : gibbsPurif D * (gibbsPurif D)ᴴ = σ := by
        have hgpH : (gibbsPurif D).IsHermitian := cfc_isHermitian_poly hσ_pos.isHermitian Real.sqrt
        rw [hgpH.eq]; unfold gibbsPurif
        rw [cfc_mul_cfc_poly hσ_pos.isHermitian]
        have heq := cfc_congr_eig_poly hσ_pos.isHermitian
          (f := fun u => Real.sqrt u * Real.sqrt u) (g := fun u => u)
          fun i => Real.mul_self_sqrt (hσ_pos.eigenvalues_pos i).le
        rw [heq, cfc_id_eq_poly hσ_pos.isHermitian]
      rw [← hgp2]
      exact partialTrace_liftSuperOp_unitary hSr hW₀_unit (gibbsPurif D)
    -- Step 5: Bound `relEnt ρ_V σ` via `relEnt_gibbsState_decomp`, `araki_lieb_subsystem`,
    -- `fannes_audenaert`, `trace_re_sub_mul_partialInsertionHam_le_of_marginal`, and `opNorm_partialInsertionHam_le`!
    have htr_dist : trNorm (ρ_V - ρ_tilde) ≤ 8 * ε₀ :=
      (trNorm_self_mul_conj_sub_le V Vtilde hV_norm hVtilde_norm).trans (by linarith only [hV_diff])
    have htr_dist_n : trNorm (ρ_V - ρ_tilde) * (Λ.card : ℝ) ≤ 1 := by
      have h1' : (1 : ℝ) ≤ (Λ.card : ℝ) := Nat.one_le_cast.mpr hn_pos
      have h1 : 8 * ε₀ * (Λ.card : ℝ) ≤ (1 / 2 : ℝ) * (2 * (Λ.card : ℝ)) ^ (-5 : ℤ) * (Λ.card : ℝ) := by
        have h8 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε₀_le (by norm_num : (0 : ℝ) ≤ 8))
          (Nat.cast_nonneg Λ.card)
        linarith only [h8]
      have hpow_le : (2 * (Λ.card : ℝ)) ^ (-5 : ℤ) * (Λ.card : ℝ) ≤ 1 := by
        rw [zpow_neg, show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, zpow_natCast]
        rw [inv_mul_le_iff₀ (by positivity)]
        have h2' : (Λ.card : ℝ) ≤ (2 * (Λ.card : ℝ)) ^ 5 := by
          have hp : (2 * (Λ.card : ℝ)) ^ 1 ≤ (2 * (Λ.card : ℝ)) ^ 5 :=
            pow_le_pow_right₀ (by linarith only [h1']) (by norm_num)
          have hp1 : (2 * (Λ.card : ℝ)) ^ 1 = 2 * (Λ.card : ℝ) := pow_one _
          linarith only [hp, hp1, h1']
        linarith only [h2']
      have hprod := mul_le_mul_of_nonneg_right htr_dist (Nat.cast_nonneg Λ.card)
      linarith only [hprod, h1, hpow_le]
    have haraki := QI.araki_lieb_subsystem Λ S_r hSr ρ_tilde σ hρtilde_state hσ_state hmarg
    have hfannes := QI.fannes_audenaert Λ ρ_V ρ_tilde hρV_state hρtilde_state
    have henergy1 := trace_re_sub_mul_partialInsertionHam_le_of_marginal I Λ S_r y s hs
      ρ_tilde σ hρtilde_state hσ_state hmarg
    have henergy2 : Complex.re ((ρ_V - ρ_tilde) * D).trace ≤ Jp := by
      rw [Matrix.trace_mul_comm]
      calc
        Complex.re (D * (ρ_V - ρ_tilde)).trace
          ≤ opNorm D * trNorm (ρ_V - ρ_tilde) := trace_re_mul_le_opNorm_mul_trNorm _ _
        _ ≤ (J * (Λ.card : ℝ)) * trNorm (ρ_V - ρ_tilde) :=
            mul_le_mul_of_nonneg_right (opNorm_partialInsertionHam_le I Λ y s hs) (trNorm_nonneg _)
        _ ≤ (Jp * (Λ.card : ℝ)) * trNorm (ρ_V - ρ_tilde) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJ_le_Jp (Nat.cast_nonneg _))
              (trNorm_nonneg _)
        _ = Jp * (trNorm (ρ_V - ρ_tilde) * (Λ.card : ℝ)) := by ring
        _ ≤ Jp * 1 := mul_le_mul_of_nonneg_left htr_dist_n hJp_nn
        _ = Jp := mul_one _
    have hrel_bound : relEnt ρ_V σ ≤
        (2 * (q : ℝ) * Real.log 2 + 2 * Jp) * (S_r.card : ℝ) +
        (q : ℝ) * Real.log 2 + 2 * Real.log 2 + Jp := by
      rw [relEnt_gibbsState_decomp hρV_state.2 hD_herm]
      have hsub1 : relEnt ρ_V (gibbsState 0) - relEnt σ (gibbsState 0) =
          (relEnt ρ_V (gibbsState 0) - relEnt ρ_tilde (gibbsState 0)) +
          (relEnt ρ_tilde (gibbsState 0) - relEnt σ (gibbsState 0)) := by ring
      have hsub2 : Complex.re ((ρ_V - σ) * D).trace =
          Complex.re ((ρ_V - ρ_tilde) * D).trace + Complex.re ((ρ_tilde - σ) * D).trace := by
        have h : ρ_V - σ = (ρ_V - ρ_tilde) + (ρ_tilde - σ) := by abel
        rw [h, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
      have hf1 : relEnt ρ_V (gibbsState 0) - relEnt ρ_tilde (gibbsState 0) ≤
          (q : ℝ) * Real.log 2 + 2 * Real.log 2 := by
        have hle := (le_abs_self _).trans hfannes
        have hprod : 2 * (trNorm (ρ_V - ρ_tilde) / 2) * ((Λ.card : ℝ) * (q : ℝ) * Real.log 2) =
            (trNorm (ρ_V - ρ_tilde) * (Λ.card : ℝ)) * ((q : ℝ) * Real.log 2) := by ring
        rw [hprod] at hle
        have hqlog_nn : 0 ≤ (q : ℝ) * Real.log 2 := by positivity
        nlinarith only [hle, htr_dist_n, hqlog_nn]
      have ha1 : relEnt ρ_tilde (gibbsState 0) - relEnt σ (gibbsState 0) ≤
          2 * (S_r.card : ℝ) * (q : ℝ) * Real.log 2 := (le_abs_self _).trans haraki
      have he1 : Complex.re ((ρ_tilde - σ) * D).trace ≤ 2 * Jp * (S_r.card : ℝ) :=
        henergy1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ_le_Jp (by norm_num))
          (Nat.cast_nonneg _))
      linarith only [hsub1, hsub2, hf1, ha1, he1, henergy2]
    -- Step 6: Bound `(S_r.card : ℝ) ≤ S.card * C_r ^ d * (1 + log(2 n)) ^ k` via `proof_core_lattice_and_coloring`!
    have hSr_card : (S_r.card : ℝ) ≤ (S.card : ℝ) * C_r ^ d * (1 + Real.log (2 * (Λ.card : ℝ))) ^ k := by
      have hlat : S_r.card ≤ S.card * (2 * r + 1) ^ d :=
        proof_core_lattice_and_coloring.2.2.2.1 d Λ S r
      have hcast : (S_r.card : ℝ) ≤ (S.card : ℝ) * ((2 * (r : ℝ) + 1) ^ d) := by
        exact_mod_cast hlat
      have hr_le : (r : ℝ) ≤ A ^ (1 / θ_u) * (1 + Real.log (2 * (Λ.card : ℝ))) ^ (1 / θ_u) + 1 := by
        have h1 : (r : ℝ) < (A * (1 + Real.log (2 * (Λ.card : ℝ)))) ^ (1 / θ_u) + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        rw [Real.mul_rpow hA_pos.le (by linarith only [hbase_ge1])] at h1
        exact h1.le
      have h2r1_le : 2 * (r : ℝ) + 1 ≤ C_r * (1 + Real.log (2 * (Λ.card : ℝ))) ^ (1 / θ_u) := by
        have hpow_ge1 : (1 : ℝ) ≤ (1 + Real.log (2 * (Λ.card : ℝ))) ^ (1 / θ_u) :=
          Real.one_le_rpow hbase_ge1 (by positivity)
        have hC_r_def : C_r = 2 * A ^ (1 / θ_u) + 3 := rfl
        rw [hC_r_def]
        linarith only [hr_le, hpow_ge1]
      have hpow_d : (2 * (r : ℝ) + 1) ^ d ≤ C_r ^ d * (1 + Real.log (2 * (Λ.card : ℝ))) ^ k := by
        calc
          (2 * (r : ℝ) + 1) ^ d
            ≤ (C_r * (1 + Real.log (2 * (Λ.card : ℝ))) ^ (1 / θ_u)) ^ d :=
              pow_le_pow_left₀ (by positivity) h2r1_le d
          _ = C_r ^ d * ((1 + Real.log (2 * (Λ.card : ℝ))) ^ (1 / θ_u)) ^ d := mul_pow _ _ _
          _ = C_r ^ d * (1 + Real.log (2 * (Λ.card : ℝ))) ^ k := by
              congr 1
              rw [← Real.rpow_natCast ((1 + Real.log (2 * (Λ.card : ℝ))) ^ (1 / θ_u)) d,
                ← Real.rpow_mul (by linarith only [hbase_ge1])]
              congr 1; simp only [k]; ring
      calc
        (S_r.card : ℝ) ≤ (S.card : ℝ) * ((2 * (r : ℝ) + 1) ^ d) := hcast
        _ ≤ (S.card : ℝ) * (C_r ^ d * (1 + Real.log (2 * (Λ.card : ℝ))) ^ k) :=
            mul_le_mul_of_nonneg_left hpow_d (Nat.cast_nonneg _)
        _ = (S.card : ℝ) * C_r ^ d * (1 + Real.log (2 * (Λ.card : ℝ))) ^ k := by ring
    -- Combine into `C * S.card * (1 + log(2 n)) ^ k`!
    have hS_ge1 : (1 : ℝ) ≤ (S.card : ℝ) := Nat.one_le_cast.mpr hS_pos
    have hpow_k_ge1 : (1 : ℝ) ≤ (1 + Real.log (2 * (Λ.card : ℝ))) ^ k :=
      Real.one_le_rpow hbase_ge1 hk_nn
    have hS_pow_ge1 : (1 : ℝ) ≤ (S.card : ℝ) * (1 + Real.log (2 * (Λ.card : ℝ))) ^ k := by
      have := mul_le_mul hS_ge1 hpow_k_ge1 zero_le_one (by linarith only [hS_ge1])
      linarith only [this]
    have hcoeff1_nn : 0 ≤ 2 * (q : ℝ) * Real.log 2 + 2 * Jp := by positivity
    have hcoeff2_nn : 0 ≤ (q : ℝ) * Real.log 2 + 2 * Real.log 2 + Jp := by positivity
    have h1 := mul_le_mul_of_nonneg_left hSr_card hcoeff1_nn
    have h2 := mul_le_mul_of_nonneg_left hS_pow_ge1 hcoeff2_nn
    have hCr_d_pos : 0 < C_r ^ d := by positivity
    have hC_ge :
        (2 * (q : ℝ) * Real.log 2 + 2 * Jp) * C_r ^ d +
          ((q : ℝ) * Real.log 2 + 2 * Real.log 2 + Jp) ≤ C := by
      change _ ≤ (2 * (q : ℝ) * Real.log 2 + 2 * Jp + 1) * C_r ^ d +
        (q : ℝ) * Real.log 2 + 2 * Real.log 2 + Jp + 1
      linarith only [hCr_d_pos]
    have hfinal := mul_le_mul_of_nonneg_right hC_ge
      (by positivity : 0 ≤ (S.card : ℝ) * (1 + Real.log (2 * (Λ.card : ℝ))) ^ k)
    linarith only [hrel_bound, h1, h2, hfinal]

end QuantumThermalization
