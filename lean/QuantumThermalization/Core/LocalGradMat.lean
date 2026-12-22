-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Core.LocalGradVac
public import QuantumThermalization.Core.LogReplacementCore
public import QuantumThermalization.Core.FactPackages

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix-logarithm, exterior-commutation, and twirl helpers for Lemma 5.1

Cleanly isolates the finite-dimensional matrix-analysis toolkit used by `Proofs/Lemma51.lean`:
1. `ULift` bridges for `QI.lowner_log_mono` and `QI.abs_hs_lipschitz` on `Type 0`.
2. `Fin`-indexed lifts of `powers_stormer_trace_norm` and `log_replacement_finite_sum_support`.
3. Spectral operator-norm bounds for `matLog`, `trNorm` of PSD matrices, exterior commutation
   `hsNorm (Q_i (M * X)) ≤ 2 ‖Q_i - Q_B‖_{2→2} ‖M‖ ‖X‖₂`, and gradient reduction.
-/

@[expose] public section

open Finset
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

namespace QuantumThermalization

section LocalGradMat

/-! ### Section 1: Basic HS / `trNorm` / `ULift` / `Fin` bridges -/

lemma hsNorm_add_le_l51 {n : Type*} [Fintype n] [DecidableEq n]
    (A₁ A₂ : Matrix n n ℂ) : hsNorm (A₁ + A₂) ≤ hsNorm A₁ + hsNorm A₂ := by
  let toE : Matrix n n ℂ → EuclideanSpace ℂ (n × n) := fun M => WithLp.toLp 2 (fun p : n × n => M p.1 p.2)
  have hnorm : ∀ M : Matrix n n ℂ, hsNorm M = ‖toE M‖ := fun M => by
    have hsq : (hsNorm M) ^ 2 = ‖toE M‖ ^ 2 := by
      rw [hsNorm_sq_eq_sum_21, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have h := congr_arg Real.sqrt hsq
    rwa [Real.sqrt_sq (hsNorm_nonneg_21 _), Real.sqrt_sq (norm_nonneg _)] at h
  rw [hnorm, hnorm, hnorm]
  have hadd : toE (A₁ + A₂) = toE A₁ + toE A₂ := by ext ⟨i, j⟩; rfl
  rw [hadd]; exact norm_add_le _ _

lemma hsNorm_smul_l51 {n : Type*} [Fintype n] [DecidableEq n]
    (c : ℂ) (M : Matrix n n ℂ) : hsNorm (c • M) = ‖c‖ * hsNorm M := by
  have hsq : (hsNorm (c • M)) ^ 2 = (‖c‖ * hsNorm M) ^ 2 := by
    rw [hsNorm_sq_eq_sum_21, mul_pow, hsNorm_sq_eq_sum_21, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by
      simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  have h := congr_arg Real.sqrt hsq
  rwa [Real.sqrt_sq (hsNorm_nonneg_21 _),
    Real.sqrt_sq (mul_nonneg (norm_nonneg _) (hsNorm_nonneg_21 _))] at h

lemma hsNorm_neg_l51 {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) : hsNorm (-M) = hsNorm M := by
  rw [show -M = (-1 : ℂ) • M by simp, hsNorm_smul_l51]; simp

lemma hsNorm_sub_le_l51 {n : Type*} [Fintype n] [DecidableEq n]
    (A₁ A₂ : Matrix n n ℂ) : hsNorm (A₁ - A₂) ≤ hsNorm A₁ + hsNorm A₂ := by
  rw [sub_eq_add_neg]; exact (hsNorm_add_le_l51 A₁ (-A₂)).trans_eq (by rw [hsNorm_neg_l51])

lemma hsNorm_conjTranspose_l51 {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) : hsNorm Mᴴ = hsNorm M := by
  have hsq : (hsNorm Mᴴ) ^ 2 = (hsNorm M) ^ 2 := by
    rw [hsNorm_sq_eq_sum_21, hsNorm_sq_eq_sum_21, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      simp [Matrix.conjTranspose_apply]
  have h := congr_arg Real.sqrt hsq
  rwa [Real.sqrt_sq (hsNorm_nonneg_21 _), Real.sqrt_sq (hsNorm_nonneg_21 _)] at h

lemma hsNorm_sum_le_l51 {n : Type*} [Fintype n] [DecidableEq n]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Matrix n n ℂ) :
    hsNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, hsNorm (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [hsNorm]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hsNorm_add_le_l51 _ _).trans (add_le_add le_rfl ih)

lemma hsNorm_bellState_l51 {d q : ℕ} (Λ : Finset (Site d)) :
    hsNorm (bellState (d := d) (q := q) Λ) = 1 := by
  have hsq : (hsNorm (bellState (d := d) (q := q) Λ)) ^ 2 = 1 := by
    unfold bellState
    rw [hsNorm_smul_l51, mul_pow, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by positivity),
      hsNorm_sq_eq_sum_21]
    have hrow : ∀ a : Config d q Λ, ∑ b : Config d q Λ, ‖(1 : Op d q Λ) a b‖ ^ 2 = 1 := fun a => by
      rw [Finset.sum_eq_single a]
      · simp [Matrix.one_apply_eq]
      · intro b _ hba; simp [Matrix.one_apply_ne (Ne.symm hba)]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hcard : (Fintype.card (Config d q Λ) : ℝ) = (2 : ℝ) ^ (q * Λ.card) := by
      simp [Config, Fintype.card_pi, Fintype.card_fin, pow_mul]
    rw [hcard, inv_mul_cancel₀ (by positivity)]
  have h := congr_arg Real.sqrt hsq
  rwa [Real.sqrt_sq (hsNorm_nonneg_21 _), Real.sqrt_one] at h

lemma hsNorm_superOp_le_l51 {n : Type*} [Fintype n] [DecidableEq n]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (Y : Matrix n n ℂ) :
    hsNorm (Φ Y) ≤ superOpHSNorm Φ * hsNorm Y := by
  by_cases hY : hsNorm Y = 0
  · have hY0 : Y = 0 := by
      have hsq : (hsNorm Y) ^ 2 = 0 := by rw [hY]; norm_num
      rw [hsNorm_sq_eq_sum_21] at hsq
      ext a b
      have hrow : ∑ b' : n, ‖Y a b'‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)).mp
          hsq a (Finset.mem_univ a)
      have hent : ‖Y a b‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hrow b (Finset.mem_univ b)
      simpa using hent
    rw [hY, hY0, map_zero, mul_zero]; unfold hsNorm; simp
  · have hYpos : 0 < hsNorm Y := lt_of_le_of_ne (hsNorm_nonneg_21 Y) (Ne.symm hY)
    let Yhat : Matrix n n ℂ := (((hsNorm Y)⁻¹ : ℝ) : ℂ) • Y
    have hYhat : hsNorm Yhat = 1 := by
      dsimp only [Yhat]; rw [hsNorm_smul_l51, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hYpos.le), inv_mul_cancel₀ hYpos.ne']
    let Eij (i j : n) : Matrix n n ℂ := Matrix.of fun r c => if r = i ∧ c = j then 1 else 0
    have hbdd : BddAbove { r : ℝ | ∃ Z : Matrix n n ℂ, hsNorm Z = 1 ∧ r = hsNorm (Φ Z) } := by
      refine ⟨∑ i : n, ∑ j : n, hsNorm (Φ (Eij i j)), fun r hr => ?_⟩
      rcases hr with ⟨Z, hZ, rfl⟩
      have hZ_rep : Z = ∑ i : n, ∑ j : n, Z i j • Eij i j := by
        ext a b; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Eij, Matrix.of_apply]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro j _ hj; simp [Ne.symm hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i _ hi; refine Finset.sum_eq_zero fun j _ => by simp [Ne.symm hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hZ_entry : ∀ i j : n, ‖Z i j‖ ≤ 1 := fun i j => by
        have hsq : ‖Z i j‖ ^ 2 ≤ 1 := by
          have h1 : ‖Z i j‖ ^ 2 ≤ ∑ b' : n, ‖Z i b'‖ ^ 2 :=
            Finset.single_le_sum (f := fun b' : n => ‖Z i b'‖ ^ 2) (fun b' _ => sq_nonneg _) (Finset.mem_univ j)
          have h2 : ∑ b' : n, ‖Z i b'‖ ^ 2 ≤ ∑ a' : n, ∑ b' : n, ‖Z a' b'‖ ^ 2 :=
            Finset.single_le_sum (f := fun a' : n => ∑ b' : n, ‖Z a' b'‖ ^ 2)
              (fun a' _ => Finset.sum_nonneg fun b' _ => sq_nonneg _) (Finset.mem_univ i)
          rw [← hsNorm_sq_eq_sum_21, hZ, one_pow] at h2
          exact h1.trans h2
        nlinarith only [hsq, norm_nonneg (Z i j)]
      have hΦZ : Φ Z = ∑ i : n, ∑ j : n, Z i j • Φ (Eij i j) := by
        conv_lhs => rw [hZ_rep]; simp only [map_sum, map_smul]
      rw [hΦZ]
      refine (hsNorm_sum_le_l51 _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (hsNorm_sum_le_l51 _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [hsNorm_smul_l51]
      exact mul_le_of_le_one_left (hsNorm_nonneg_21 _) (hZ_entry i j)
    have hsup : hsNorm (Φ Yhat) ≤ superOpHSNorm Φ := le_csSup hbdd ⟨Yhat, hYhat, rfl⟩
    have hsc : hsNorm (Φ Yhat) = (hsNorm Y)⁻¹ * hsNorm (Φ Y) := by
      dsimp only [Yhat]
      rw [map_smul, hsNorm_smul_l51, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hYpos.le)]
    rw [hsc] at hsup
    have hmul := mul_le_mul_of_nonneg_right hsup hYpos.le
    calc hsNorm (Φ Y) = hsNorm Y * ((hsNorm Y)⁻¹ * hsNorm (Φ Y)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hYpos.ne', one_mul]
      _ = ((hsNorm Y)⁻¹ * hsNorm (Φ Y)) * hsNorm Y := mul_comm _ _
      _ ≤ superOpHSNorm Φ * hsNorm Y := hmul

lemma superOpHSNorm_nonneg_l51 {d q : ℕ} {Λ : Finset (Site d)} (Φ : SuperOp d q Λ) :
    0 ≤ superOpHSNorm Φ := by
  have h := hsNorm_superOp_le_l51 Φ (bellState (d := d) (q := q) Λ)
  rw [hsNorm_bellState_l51 Λ, mul_one] at h
  exact (hsNorm_nonneg_21 _).trans h

/-- Lift `QI.lowner_log_mono` to `n : Type` (universe-polymorphic in `QI`). -/
lemma lowner_log_mono_l51 {d q : ℕ} (QI : MatrixInequalityFacts d q)
    {n : Type} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) (hle : A ≤ B) :
    matLog A ≤ matLog B := by
  let e : ULift n ≃ n := Equiv.ulift
  let lift : Matrix n n ℂ → Matrix (ULift n) (ULift n) ℂ := Matrix.reindex e.symm e.symm
  have hlift_psd : ∀ {M : Matrix n n ℂ}, M.PosSemidef → (lift M).PosSemidef := fun {M} hM => by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
    refine ⟨?_, fun x => ?_⟩
    · ext i j; simp only [lift, Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hM.1.eq (e i)) (e j)
    · have hq := hM.2 (fun a => x (e.symm a))
      convert hq using 1
      simp only [dotProduct, Matrix.mulVec, lift, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [← e.symm.sum_comp]
      refine Finset.sum_congr rfl fun a _ => by
        congr 1
        rw [← e.symm.sum_comp]
        refine Finset.sum_congr rfl fun b _ => rfl
  have hlift_pd : ∀ {M : Matrix n n ℂ}, M.PosDef → (lift M).PosDef := fun {M} hM => by
    rw [Matrix.posDef_iff_dotProduct_mulVec] at hM ⊢
    refine ⟨(hlift_psd (Matrix.posDef_iff_dotProduct_mulVec.mpr hM).posSemidef).1, fun x hx => ?_⟩
    have hx' : (fun a => x (e.symm a)) ≠ 0 := fun h0 => hx (funext fun i => by
      have := congr_fun h0 (e i); simpa using this)
    have hq := hM.2 (x := fun a => x (e.symm a)) hx'
    convert hq using 1
    simp only [dotProduct, Matrix.mulVec, lift, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun a _ => by
      congr 1
      rw [← e.symm.sum_comp]
      refine Finset.sum_congr rfl fun b _ => rfl
  have hlift_le : lift A ≤ lift B := by
    rw [Matrix.le_iff] at hle ⊢
    have hsub : lift B - lift A = lift (B - A) := by ext i j; simp [lift]
    rw [hsub]; exact hlift_psd hle
  have hlog_lift := QI.lowner_log_mono (lift A) (lift B) (hlift_pd hA) (hlift_pd hB) hlift_le
  unfold matLog at hlog_lift ⊢
  rw [cfc_reindex_ulift hA.isHermitian Real.log,
    cfc_reindex_ulift hB.isHermitian Real.log, Matrix.le_iff,
    Matrix.posSemidef_iff_dotProduct_mulVec] at hlog_lift
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(cfc_isHermitian_poly hB.isHermitian _).sub (cfc_isHermitian_poly hA.isHermitian _), fun x => ?_⟩
  have hq := hlog_lift.2 (fun i => x (e i))
  convert hq using 1
  simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => by
    congr 1; rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun j _ => rfl

/-- Lift `QI.abs_hs_lipschitz` to `n : Type` (universe-polymorphic in `QI`). -/
lemma abs_hs_lipschitz_l51 {d q : ℕ} (QI : MatrixInequalityFacts d q)
    {n : Type} [Fintype n] [DecidableEq n] (V W : Matrix n n ℂ) :
    hsNorm (cfc Real.sqrt (Vᴴ * V) - cfc Real.sqrt (Wᴴ * W)) ≤ Real.sqrt 2 * hsNorm (V - W) := by
  let e : ULift n ≃ n := Equiv.ulift
  let lift : Matrix n n ℂ → Matrix (ULift n) (ULift n) ℂ := Matrix.reindex e.symm e.symm
  have hhs_lift : ∀ M : Matrix n n ℂ, hsNorm (lift M) = hsNorm M := fun M => by
    have hsq : (hsNorm (lift M)) ^ 2 = (hsNorm M) ^ 2 := by
      rw [hsNorm_sq_eq_sum_21, hsNorm_sq_eq_sum_21, ← e.sum_comp]
      refine Finset.sum_congr rfl fun i _ => by
        rw [← e.sum_comp]; refine Finset.sum_congr rfl fun j _ => by simp [lift]
    have h := congr_arg Real.sqrt hsq
    rwa [Real.sqrt_sq (hsNorm_nonneg_21 _), Real.sqrt_sq (hsNorm_nonneg_21 _)] at h
  have hmul_lift : ∀ M : Matrix n n ℂ, (lift M)ᴴ * lift M = lift (Mᴴ * M) := fun M => by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, lift, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← e.sum_comp]; simp
  have hlip := QI.abs_hs_lipschitz (lift V) (lift W)
  rw [hmul_lift V, hmul_lift W,
    cfc_reindex_ulift (Matrix.posSemidef_conjTranspose_mul_self V).isHermitian Real.sqrt,
    cfc_reindex_ulift (Matrix.posSemidef_conjTranspose_mul_self W).isHermitian Real.sqrt] at hlip
  have hsub1 : lift (cfc Real.sqrt (Vᴴ * V)) - lift (cfc Real.sqrt (Wᴴ * W)) =
      lift (cfc Real.sqrt (Vᴴ * V) - cfc Real.sqrt (Wᴴ * W)) := by ext i j; simp [lift]
  have hsub2 : lift V - lift W = lift (V - W) := by ext i j; simp [lift]
  rw [hsub1, hsub2, hhs_lift, hhs_lift] at hlip
  exact hlip

/-- Lift `powers_stormer_trace_norm` from `Fin m` to arbitrary `n : Type`. -/
lemma powers_stormer_trNorm_l51 {n : Type} [Fintype n] [DecidableEq n]
    {p t : Matrix n n ℂ} (hp : p.PosSemidef) (ht : t.PosSemidef) :
    (hsNorm (cfc Real.sqrt p - cfc Real.sqrt t)) ^ 2 ≤ trNorm (p - t) := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let R : Matrix n n ℂ → Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ := Matrix.reindex e e
  let hR_alg : Matrix n n ℂ ≃ₐ[ℂ] Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ :=
    Matrix.reindexAlgEquiv ℂ ℂ e
  have hR_herm : ∀ {M : Matrix n n ℂ}, M.IsHermitian → (R M).IsHermitian := fun {M} hM => by
    ext i j; simp only [R, Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hM.eq (e.symm i)) (e.symm j)
  have hR_psd : ∀ {M : Matrix n n ℂ}, M.PosSemidef → (R M).PosSemidef := fun {M} hM => by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
    refine ⟨hR_herm hM.1, fun x => ?_⟩
    have hq := hM.2 (fun a => x (e a))
    convert hq using 1
    simp only [dotProduct, Matrix.mulVec, R, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun a _ => by
      simp only [Equiv.symm_apply_apply]; congr 1
      rw [← e.sum_comp]; refine Finset.sum_congr rfl fun b _ => by simp
  have hR_cfc : ∀ {M : Matrix n n ℂ} (hM : M.IsHermitian) (f : ℝ → ℝ),
      cfc f (R M) = R (cfc f M) := fun {M} hM f => by
    have hRM := hR_herm hM
    let E_set : Finset ℝ := (Finset.univ.image hM.eigenvalues) ∪ (Finset.univ.image hRM.eigenvalues)
    let P : Polynomial ℝ := Lagrange.interpolate E_set id f
    have hP : ∀ x ∈ E_set, Polynomial.eval x P = f x := fun x hx =>
      Lagrange.eval_interpolate_at_node f (Set.injOn_id _) hx
    have haeval : ∀ {m : Type} [Fintype m] [DecidableEq m] {A : Matrix m m ℂ} (hA : A.IsHermitian),
        (∀ i, hA.eigenvalues i ∈ E_set) → cfc f A = Polynomial.aeval A (P.map (algebraMap ℝ ℂ)) := by
      intro m _ _ A hA hmem
      let U : Matrix m m ℂ := hA.eigenvectorUnitary
      have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.property
      have hU2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.property
      have hspec : A = U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ := by
        simpa [U, Function.comp_def, Matrix.star_eq_conjTranspose] using hA.spectral_theorem
      have hpow : ∀ k : ℕ, A ^ k = U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ) ^ k) * Uᴴ := fun k => by
        induction k with
        | zero => simp [hU1]
        | succ k ih =>
          rw [pow_succ, ih]; conv_lhs => arg 2; rw [hspec]
          let Dk : Matrix m m ℂ := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ) ^ k)
          let D1 : Matrix m m ℂ := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
          change (U * Dk * Uᴴ) * (U * D1 * Uᴴ) = _
          calc (U * Dk * Uᴴ) * (U * D1 * Uᴴ) = U * (Dk * (Uᴴ * U) * D1) * Uᴴ := by simp only [Matrix.mul_assoc]
            _ = U * (Dk * D1) * Uᴴ := by rw [hU2, Matrix.mul_one]
            _ = U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ) ^ (k + 1)) * Uᴴ := by
                dsimp only [Dk, D1]; rw [Matrix.diagonal_mul_diagonal]; rfl
      have hgen : ∀ Q : Polynomial ℝ, Polynomial.aeval A (Q.map (algebraMap ℝ ℂ)) =
          U * Matrix.diagonal (fun i => ((Polynomial.eval (hA.eigenvalues i) Q : ℝ) : ℂ)) * Uᴴ := fun Q => by
        induction Q using Polynomial.induction_on' with
        | add p q ihp ihq =>
          simp only [Polynomial.map_add, map_add, ihp, ihq]
          rw [← Matrix.add_mul, ← Matrix.mul_add]
          congr 1; congr 1; ext i j
          simp only [Matrix.add_apply, Matrix.diagonal, Matrix.of_apply, Polynomial.eval_add, Complex.ofReal_add]
          split_ifs <;> simp
        | monomial k c =>
          rw [Polynomial.map_monomial, Polynomial.aeval_monomial, hpow k,
            ← Algebra.smul_def, ← Matrix.smul_mul, ← Matrix.mul_smul]
          congr 1; congr 1; ext i j
          simp only [Matrix.smul_apply, Matrix.diagonal, Matrix.of_apply, smul_eq_mul,
            Polynomial.eval_monomial, Complex.ofReal_mul, Complex.ofReal_pow, Complex.coe_algebraMap]
          split_ifs <;> simp
      rw [cfc_eq_spectral_poly hA, hgen P]
      congr 1; congr 1; ext i j; simp only [Matrix.diagonal, Matrix.of_apply]
      split_ifs with hij
      · subst hij; exact congr_arg Complex.ofReal (hP _ (hmem i)).symm
      · rfl
    rw [haeval hRM (fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
      haeval hM (fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
    exact Polynomial.aeval_algHom_apply hR_alg.toAlgHom M (P.map (algebraMap ℝ ℂ))
  have hps := powers_stormer_trace_norm (R p) (R t) (hR_psd hp) (hR_psd ht)
  dsimp only at hps
  have hcfc_eq : ∀ {M : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ} (hM : M.IsHermitian),
      hM.cfc Real.sqrt = cfc Real.sqrt M := fun {M} hM => by
    rw [cfc_eq_spectral_poly hM]
    simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
  rw [hcfc_eq (hR_psd hp).isHermitian, hcfc_eq (hR_psd ht).isHermitian,
    hR_cfc hp.isHermitian Real.sqrt, hR_cfc ht.isHermitian Real.sqrt] at hps
  have hR_sub : R (cfc Real.sqrt p) - R (cfc Real.sqrt t) = R (cfc Real.sqrt p - cfc Real.sqrt t) := by
    ext i j; simp [R]
  have hR_mul : ∀ A B : Matrix n n ℂ, R A * R B = R (A * B) := fun A B =>
    (map_mul hR_alg A B).symm
  have hR_tr : ∀ M : Matrix n n ℂ, (R M).trace = M.trace := fun M => by
    simp only [Matrix.trace, Matrix.diag, R, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← e.sum_comp]; simp
  have hlhs : (hsNorm (cfc Real.sqrt p - cfc Real.sqrt t)) ^ 2 =
      ((R (cfc Real.sqrt p) - R (cfc Real.sqrt t)) ^ 2).trace.re := by
    rw [hR_sub, pow_two (R (cfc Real.sqrt p - cfc Real.sqrt t)), hR_mul, hR_tr]
    have hD_herm : (cfc Real.sqrt p - cfc Real.sqrt t).IsHermitian :=
      (cfc_isHermitian_poly hp.isHermitian _).sub (cfc_isHermitian_poly ht.isHermitian _)
    unfold hsNorm
    have hnn : 0 ≤ ((cfc Real.sqrt p - cfc Real.sqrt t)ᴴ * (cfc Real.sqrt p - cfc Real.sqrt t)).trace.re := by
      have htr : ((cfc Real.sqrt p - cfc Real.sqrt t)ᴴ * (cfc Real.sqrt p - cfc Real.sqrt t)).trace.re =
          ∑ a, ∑ b, ‖(cfc Real.sqrt p - cfc Real.sqrt t) a b‖ ^ 2 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [htr]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.sq_sqrt hnn, hD_herm.eq]
  have hrhs : ∑ i : Fin (Fintype.card n),
      |((hR_psd hp).isHermitian.sub (hR_psd ht).isHermitian).eigenvalues i| = trNorm (p - t) := by
    let D := p - t
    have hD : D.IsHermitian := hp.isHermitian.sub ht.isHermitian
    have hRD_eq : R p - R t = R D := by ext i j; simp [R, D]
    have htr_abs : ∀ {m : Type} [Fintype m] [DecidableEq m] {A : Matrix m m ℂ} (hA : A.IsHermitian),
        trNorm A = ∑ i : m, |hA.eigenvalues i| := by
      intro m _ _ A hA
      unfold trNorm
      have hAA : Aᴴ * A = cfc (fun x : ℝ => x ^ 2) A := by
        rw [hA.eq, cfc_eq_spectral_poly hA]
        let U : Matrix m m ℂ := hA.eigenvectorUnitary
        have hU2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.property
        have hspec : A = U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ := by
          simpa [U, Function.comp_def, Matrix.star_eq_conjTranspose] using hA.spectral_theorem
        conv_lhs => rw [hspec]
        let D1 : Matrix m m ℂ := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
        change (U * D1 * Uᴴ) * (U * D1 * Uᴴ) = _
        calc (U * D1 * Uᴴ) * (U * D1 * Uᴴ) = U * (D1 * (Uᴴ * U) * D1) * Uᴴ := by simp only [Matrix.mul_assoc]
          _ = U * (D1 * D1) * Uᴴ := by rw [hU2, Matrix.mul_one]
          _ = U * Matrix.diagonal (fun i => ((hA.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
              dsimp only [D1]; rw [Matrix.diagonal_mul_diagonal]
              congr 1; congr 1; ext i j; simp only [Matrix.diagonal, Matrix.of_apply]
              split_ifs with hij
              · subst hij; push_cast; ring
              · rfl
      have hsqrt_eq : cfc Real.sqrt (Aᴴ * A) = cfc (fun x : ℝ => |x|) A := by
        let A2 := Aᴴ * A
        have hA2 : A2.IsHermitian := (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
        let E_set : Finset ℝ := (Finset.univ.image hA2.eigenvalues) ∪ (Finset.univ.image (fun i => hA.eigenvalues i ^ 2))
        let P : Polynomial ℝ := Lagrange.interpolate E_set id Real.sqrt
        have hP : ∀ x ∈ E_set, Polynomial.eval x P = Real.sqrt x := fun x hx =>
          Lagrange.eval_interpolate_at_node Real.sqrt (Set.injOn_id _) hx
        have haeval : ∀ (W : Matrix m m ℂ) (_hW1 : W * Wᴴ = 1) (_hW2 : Wᴴ * W = 1) (ev : m → ℝ),
            Polynomial.aeval (W * Matrix.diagonal (fun i => (ev i : ℂ)) * Wᴴ) (P.map (algebraMap ℝ ℂ)) =
              W * Matrix.diagonal (fun i => ((Polynomial.eval (ev i) P : ℝ) : ℂ)) * Wᴴ := by
          intro W hW1 hW2 ev
          have hpow : ∀ k : ℕ, (W * Matrix.diagonal (fun i => (ev i : ℂ)) * Wᴴ) ^ k =
              W * Matrix.diagonal (fun i => (ev i : ℂ) ^ k) * Wᴴ := fun k => by
            induction k with
            | zero => simp [hW1]
            | succ k ih =>
              rw [pow_succ, ih]
              let Dk : Matrix m m ℂ := Matrix.diagonal (fun i => (ev i : ℂ) ^ k)
              let D1 : Matrix m m ℂ := Matrix.diagonal (fun i => (ev i : ℂ))
              change (W * Dk * Wᴴ) * (W * D1 * Wᴴ) = _
              calc (W * Dk * Wᴴ) * (W * D1 * Wᴴ) = W * (Dk * (Wᴴ * W) * D1) * Wᴴ := by simp only [Matrix.mul_assoc]
                _ = W * (Dk * D1) * Wᴴ := by rw [hW2, Matrix.mul_one]
                _ = W * Matrix.diagonal (fun i => (ev i : ℂ) ^ (k + 1)) * Wᴴ := by
                    dsimp only [Dk, D1]; rw [Matrix.diagonal_mul_diagonal]; rfl
          have hgen : ∀ Q : Polynomial ℝ,
              Polynomial.aeval (W * Matrix.diagonal (fun i => (ev i : ℂ)) * Wᴴ) (Q.map (algebraMap ℝ ℂ)) =
                W * Matrix.diagonal (fun i => ((Polynomial.eval (ev i) Q : ℝ) : ℂ)) * Wᴴ := fun Q => by
            induction Q using Polynomial.induction_on' with
            | add p q ihp ihq =>
              simp only [Polynomial.map_add, map_add, ihp, ihq]
              rw [← Matrix.add_mul, ← Matrix.mul_add]
              congr 1; congr 1; ext i j
              simp only [Matrix.add_apply, Matrix.diagonal, Matrix.of_apply, Polynomial.eval_add, Complex.ofReal_add]
              split_ifs <;> simp
            | monomial k c =>
              rw [Polynomial.map_monomial, Polynomial.aeval_monomial, hpow k,
                ← Algebra.smul_def, ← Matrix.smul_mul, ← Matrix.mul_smul]
              congr 1; congr 1; ext i j
              simp only [Matrix.smul_apply, Matrix.diagonal, Matrix.of_apply, smul_eq_mul,
                Polynomial.eval_monomial, Complex.ofReal_mul, Complex.ofReal_pow, Complex.coe_algebraMap]
              split_ifs <;> simp
          exact hgen P
        have hA2_spec : A2 = (hA2.eigenvectorUnitary : Matrix m m ℂ) *
            Matrix.diagonal (fun i => (hA2.eigenvalues i : ℂ)) *
            (hA2.eigenvectorUnitary : Matrix m m ℂ)ᴴ := by
          simpa [Function.comp_def, Matrix.star_eq_conjTranspose] using hA2.spectral_theorem
        have h1 : cfc Real.sqrt A2 = Polynomial.aeval A2 (P.map (algebraMap ℝ ℂ)) := by
          rw [cfc_eq_spectral_poly hA2]
          conv_rhs => rw [hA2_spec]
          rw [haeval _ (Matrix.mem_unitaryGroup_iff.mp hA2.eigenvectorUnitary.property)
            (Matrix.mem_unitaryGroup_iff'.mp hA2.eigenvectorUnitary.property)]
          congr 1; congr 1; ext i j; simp only [Matrix.diagonal, Matrix.of_apply]
          split_ifs with hij
          · subst hij
            exact congr_arg Complex.ofReal
              (hP _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).symm
          · rfl
        have hA2_diag : A2 = (hA.eigenvectorUnitary : Matrix m m ℂ) *
            Matrix.diagonal (fun i => ((hA.eigenvalues i ^ 2 : ℝ) : ℂ)) *
            (hA.eigenvectorUnitary : Matrix m m ℂ)ᴴ := by
          dsimp only [A2]; rw [hAA, cfc_eq_spectral_poly hA]
        rw [h1, hA2_diag, haeval _ (Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.property)
          (Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.property), cfc_eq_spectral_poly hA]
        congr 1; congr 1; ext i j; simp only [Matrix.diagonal, Matrix.of_apply]
        split_ifs with hij
        · subst hij
          rw [hP _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
            Real.sqrt_sq_eq_abs]
        · rfl
      rw [hsqrt_eq, cfc_trace_re_eq_sum_poly hA]
    have h1 := htr_abs ((hR_psd hp).isHermitian.sub (hR_psd ht).isHermitian)
    rw [← h1, hRD_eq]
    unfold trNorm
    have hRR : (R D)ᴴ * R D = R (Dᴴ * D) := by
      ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, R, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [← e.sum_comp]; simp
    rw [hRR, hR_cfc (Matrix.posSemidef_conjTranspose_mul_self D).isHermitian Real.sqrt, hR_tr]
  linarith only [hps, hlhs, hrhs]

/-- Matrix logarithm-replacement inequality lifted from `log_replacement_finite_sum_support`. -/
lemma matrix_log_replacement_l51 {n : Type} [Fintype n] [DecidableEq n]
    {p t Y : Matrix n n ℂ} (hp : p.PosSemidef) (ht : t.PosDef)
    (hptr : p.trace = 1) (httr : t.trace = 1) (hYY : Y * Yᴴ = p)
    {L M : ℝ} (hL : 2 ≤ L) (hM : 0 ≤ M) (hle : p ≤ (M : ℂ) • t) :
    (hsNorm ((matLog p - matLog t) * Y)) ^ 2 ≤
      (2 + L) ^ 2 * (hsNorm (cfc Real.sqrt p - cfc Real.sqrt t)) ^ 2 +
        L ^ 2 * Real.exp (-L) * (M + 1) := by
  let U : Matrix n n ℂ := hp.isHermitian.eigenvectorUnitary
  let V : Matrix n n ℂ := ht.isHermitian.eigenvectorUnitary
  have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hp.isHermitian.eigenvectorUnitary.property
  have hU2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hp.isHermitian.eigenvectorUnitary.property
  have hV1 : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp ht.isHermitian.eigenvectorUnitary.property
  have hV2 : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp ht.isHermitian.eigenvectorUnitary.property
  let pe : n → ℝ := hp.isHermitian.eigenvalues
  let te : n → ℝ := ht.isHermitian.eigenvalues
  have hpe_nn : ∀ i : n, 0 ≤ pe i := hp.eigenvalues_nonneg
  have hte_pos : ∀ j : n, 0 < te j := ht.eigenvalues_pos
  let W : Matrix n n ℂ := Uᴴ * V
  have hW_unit2 : Wᴴ * W = 1 := by
    dsimp only [W]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Vᴴ * U * (Uᴴ * V) = Vᴴ * (U * Uᴴ) * V := by simp only [Matrix.mul_assoc]
      _ = Vᴴ * V := by rw [hU1, Matrix.mul_one]
      _ = 1 := hV2
  have hspec_tr : ∀ (f g h : ℝ → ℝ),
      Complex.re ((cfc f p - cfc g t) * cfc h p * (cfc f p - cfc g t)).trace =
        ∑ i : n, ∑ j : n, ‖W i j‖ ^ 2 * h (pe i) * (f (pe i) - g (te j)) ^ 2 := by
    intro f g h
    have hfp : cfc f p = U * Matrix.diagonal (fun i => (f (pe i) : ℂ)) * Uᴴ := cfc_eq_spectral_poly hp.isHermitian f
    have hgt : cfc g t = V * Matrix.diagonal (fun j => (g (te j) : ℂ)) * Vᴴ := cfc_eq_spectral_poly ht.isHermitian g
    have hhp : cfc h p = U * Matrix.diagonal (fun i => (h (pe i) : ℂ)) * Uᴴ := cfc_eq_spectral_poly hp.isHermitian h
    let A : Matrix n n ℂ := Uᴴ * (cfc f p - cfc g t) * V
    have hA_ent : ∀ i j : n, A i j = ((f (pe i) - g (te j) : ℝ) : ℂ) * W i j := fun i j => by
      dsimp only [A]
      rw [Matrix.mul_sub, Matrix.sub_mul, hfp, hgt]
      let Df : Matrix n n ℂ := Matrix.diagonal (fun i => (f (pe i) : ℂ))
      let Dg : Matrix n n ℂ := Matrix.diagonal (fun j => (g (te j) : ℂ))
      have h1 : Uᴴ * (U * Df * Uᴴ) * V = Df * W := by
        dsimp only [W]; calc Uᴴ * (U * Df * Uᴴ) * V = (Uᴴ * U) * Df * (Uᴴ * V) := by simp only [Matrix.mul_assoc]
          _ = Df * (Uᴴ * V) := by rw [hU2, Matrix.one_mul]
      have h2 : Uᴴ * (V * Dg * Vᴴ) * V = W * Dg := by
        dsimp only [W]; calc Uᴴ * (V * Dg * Vᴴ) * V = (Uᴴ * V) * Dg * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
          _ = (Uᴴ * V) * Dg := by rw [hV2, Matrix.mul_one]
      rw [h1, h2, Matrix.sub_apply]
      simp only [Df, Dg, Matrix.diagonal_mul, Matrix.mul_diagonal, Complex.ofReal_sub]
      ring
    let Dh : Matrix n n ℂ := Matrix.diagonal (fun i => (h (pe i) : ℂ))
    have hA_herm_eq : (cfc f p - cfc g t) * cfc h p * (cfc f p - cfc g t) =
        V * (Aᴴ * (Dh * A)) * Vᴴ := by
      have hdiff_herm : (cfc f p - cfc g t)ᴴ = cfc f p - cfc g t :=
        ((cfc_isHermitian_poly hp.isHermitian f).sub (cfc_isHermitian_poly ht.isHermitian g)).eq
      have hAh : Aᴴ = Vᴴ * (cfc f p - cfc g t) * U := by
        dsimp only [A]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hdiff_herm, Matrix.mul_assoc]
      rw [hAh, hhp]
      let M := cfc f p - cfc g t
      change M * (U * Dh * Uᴴ) * M = V * (Vᴴ * M * U * (Dh * (Uᴴ * M * V))) * Vᴴ
      symm
      calc V * (Vᴴ * M * U * (Dh * (Uᴴ * M * V))) * Vᴴ
          = (V * Vᴴ) * M * (U * Dh * Uᴴ) * M * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
        _ = M * (U * Dh * Uᴴ) * M := by rw [hV1, Matrix.one_mul, Matrix.mul_one]
    rw [hA_herm_eq]
    have htr_cyc : (V * (Aᴴ * (Dh * A)) * Vᴴ).trace = (Aᴴ * (Dh * A)).trace := by
      calc (V * (Aᴴ * (Dh * A)) * Vᴴ).trace
          = (Vᴴ * (V * (Aᴴ * (Dh * A)))).trace := Matrix.trace_mul_comm _ _
        _ = ((Vᴴ * V) * (Aᴴ * (Dh * A))).trace := by simp only [Matrix.mul_assoc]
        _ = (Aᴴ * (Dh * A)).trace := by rw [hV2, Matrix.one_mul]
    rw [htr_cyc]
    have hdiag_mul : ∀ j : n, (Aᴴ * (Dh * A)) j j = ∑ i : n, star (A i j) * ((h (pe i) : ℂ) * A i j) := fun j => by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => by
        dsimp only [Dh]; rw [Matrix.diagonal_mul, Matrix.conjTranspose_apply]
    simp only [Matrix.trace, Matrix.diag, hdiag_mul, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hA_ent i j]
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
    have hnorm : (starRingEnd ℂ) (W i j) * W i j = ((‖W i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul', Complex.ofReal_pow]
    calc (((starRingEnd ℂ) (W i j) * ((f (pe i) - g (te j) : ℝ) : ℂ)) *
          ((h (pe i) : ℂ) * (((f (pe i) - g (te j) : ℝ) : ℂ) * W i j))).re
        = ((((starRingEnd ℂ) (W i j) * W i j) * (h (pe i) : ℂ) *
            (((f (pe i) - g (te j) : ℝ) : ℂ) ^ 2))).re := by congr 1; ring
      _ = (((‖W i j‖ ^ 2 * h (pe i) * (f (pe i) - g (te j)) ^ 2 : ℝ) : ℂ)).re := by
          rw [hnorm]; push_cast; ring
      _ = ‖W i j‖ ^ 2 * h (pe i) * (f (pe i) - g (te j)) ^ 2 := Complex.ofReal_re _
  have hlhs_eq : (hsNorm ((matLog p - matLog t) * Y)) ^ 2 =
      ∑ i : n, ∑ j : n, (‖W i j‖ ^ 2 * pe i) * (Real.log (pe i / te j)) ^ 2 := by
    have h1 : (hsNorm ((matLog p - matLog t) * Y)) ^ 2 =
        Complex.re ((matLog p - matLog t) * p * (matLog p - matLog t)).trace := by
      have hM_herm : (matLog p - matLog t).IsHermitian :=
        (cfc_isHermitian_poly hp.isHermitian _).sub (cfc_isHermitian_poly ht.isHermitian _)
      have hsq : (hsNorm ((matLog p - matLog t) * Y)) ^ 2 =
          Complex.re (((matLog p - matLog t) * Y)ᴴ * ((matLog p - matLog t) * Y)).trace := by
        unfold hsNorm
        have htr_nn : 0 ≤ Complex.re (((matLog p - matLog t) * Y)ᴴ * ((matLog p - matLog t) * Y)).trace := by
          have htr : Complex.re (((matLog p - matLog t) * Y)ᴴ * ((matLog p - matLog t) * Y)).trace =
              ∑ a, ∑ b, ‖((matLog p - matLog t) * Y) a b‖ ^ 2 := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
          rw [htr]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        exact Real.sq_sqrt htr_nn
      rw [hsq, Matrix.conjTranspose_mul, hM_herm.eq]
      congr 1
      calc (Yᴴ * (matLog p - matLog t) * ((matLog p - matLog t) * Y)).trace
          = ((matLog p - matLog t) * ((matLog p - matLog t) * Y) * Yᴴ).trace := by
              rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = ((matLog p - matLog t) * (matLog p - matLog t) * (Y * Yᴴ)).trace := by simp only [Matrix.mul_assoc]
        _ = ((matLog p - matLog t) * p * (matLog p - matLog t)).trace := by
              rw [hYY, Matrix.mul_assoc, Matrix.trace_mul_comm]
    rw [h1]
    have hpid : (matLog p - matLog t) * p * (matLog p - matLog t) =
        (cfc Real.log p - cfc Real.log t) * cfc (fun x : ℝ => x) p * (cfc Real.log p - cfc Real.log t) := by
      unfold matLog; rw [cfc_id_eq_poly hp.isHermitian]
    rw [hpid, hspec_tr Real.log Real.log (fun x : ℝ => x)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_lt_of_le (hpe_nn i) with h0 | hpos
    · simp [← h0]
    · rw [Real.log_div hpos.ne' (hte_pos j).ne']
  have hrhs_diff : ∑ i : n, ∑ j : n, (‖W i j‖ ^ 2 * pe i) * (1 - Real.sqrt (te j / pe i)) ^ 2 ≤
      (hsNorm (cfc Real.sqrt p - cfc Real.sqrt t)) ^ 2 := by
    have hhs_eq : (hsNorm (cfc Real.sqrt p - cfc Real.sqrt t)) ^ 2 =
        ∑ i : n, ∑ j : n, ‖W i j‖ ^ 2 * (Real.sqrt (pe i) - Real.sqrt (te j)) ^ 2 := by
      have h1 : (hsNorm (cfc Real.sqrt p - cfc Real.sqrt t)) ^ 2 =
          Complex.re ((cfc Real.sqrt p - cfc Real.sqrt t) * cfc (fun _ => (1 : ℝ)) p *
            (cfc Real.sqrt p - cfc Real.sqrt t)).trace := by
        rw [cfc_one_eq_poly hp.isHermitian, Matrix.mul_one]
        have hH : (cfc Real.sqrt p - cfc Real.sqrt t).IsHermitian :=
          (cfc_isHermitian_poly hp.isHermitian _).sub (cfc_isHermitian_poly ht.isHermitian _)
        unfold hsNorm
        have htr_nn : 0 ≤ Complex.re ((cfc Real.sqrt p - cfc Real.sqrt t)ᴴ *
            (cfc Real.sqrt p - cfc Real.sqrt t)).trace := by
          have htr : Complex.re ((cfc Real.sqrt p - cfc Real.sqrt t)ᴴ *
              (cfc Real.sqrt p - cfc Real.sqrt t)).trace =
              ∑ a, ∑ b, ‖(cfc Real.sqrt p - cfc Real.sqrt t) a b‖ ^ 2 := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
          rw [htr]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        rw [Real.sq_sqrt htr_nn, hH.eq]
      rw [h1, hspec_tr Real.sqrt Real.sqrt (fun _ => 1)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hhs_eq]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rcases eq_or_lt_of_le (hpe_nn i) with h0 | hpos
    · rw [← h0]; simp only [mul_zero, zero_mul]; exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    · have heq : pe i * (1 - Real.sqrt (te j / pe i)) ^ 2 = (Real.sqrt (pe i) - Real.sqrt (te j)) ^ 2 := by
        rw [Real.sqrt_div (hte_pos j).le]
        have hsqp : Real.sqrt (pe i) ^ 2 = pe i := Real.sq_sqrt hpos.le
        have hsp_ne : Real.sqrt (pe i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        calc pe i * (1 - Real.sqrt (te j) / Real.sqrt (pe i)) ^ 2
            = (Real.sqrt (pe i) * (1 - Real.sqrt (te j) / Real.sqrt (pe i))) ^ 2 := by rw [mul_pow, hsqp]
          _ = (Real.sqrt (pe i) - Real.sqrt (te j)) ^ 2 := by congr 1; field_simp [hsp_ne]
      exact le_of_eq (by rw [mul_assoc, heq])
  have hM_sum : ∑ i : n, ∑ j : n, (‖W i j‖ ^ 2 * pe i) * (pe i / te j) ≤ M := by
    let tinvhalf : Matrix n n ℂ := cfc (fun x => (Real.sqrt x)⁻¹) t
    let phalf : Matrix n n ℂ := cfc Real.sqrt p
    let K : Matrix n n ℂ := tinvhalf * phalf
    have htih_h : tinvhalf.IsHermitian := cfc_isHermitian_poly ht.isHermitian _
    have hph_h : phalf.IsHermitian := cfc_isHermitian_poly hp.isHermitian _
    have hKKh : K * Kᴴ = tinvhalf * p * tinvhalf := by
      dsimp only [K]; rw [Matrix.conjTranspose_mul, htih_h.eq, hph_h.eq]
      have hpp : phalf * phalf = p := by
        dsimp only [phalf]; rw [cfc_mul_cfc_poly hp.isHermitian]
        rw [cfc_congr_eig_poly hp.isHermitian (g := fun x : ℝ => x) fun i => Real.mul_self_sqrt (hpe_nn i)]
        exact cfc_id_eq_poly hp.isHermitian
      calc tinvhalf * phalf * (phalf * tinvhalf) = tinvhalf * (phalf * phalf) * tinvhalf := by simp only [Matrix.mul_assoc]
        _ = tinvhalf * p * tinvhalf := by rw [hpp]
    have htih_t_tih : tinvhalf * t * tinvhalf = 1 := by
      have htid : t = cfc (fun x : ℝ => x) t := (cfc_id_eq_poly ht.isHermitian).symm
      dsimp only [tinvhalf]
      conv_lhs => arg 1; arg 2; rw [htid]
      rw [cfc_mul_cfc_poly ht.isHermitian, cfc_mul_cfc_poly ht.isHermitian]
      rw [cfc_congr_eig_poly ht.isHermitian (g := fun _ => 1) fun j => by
        have hpos := hte_pos j
        calc (Real.sqrt (te j))⁻¹ * te j * (Real.sqrt (te j))⁻¹
            = te j / (Real.sqrt (te j) * Real.sqrt (te j)) := by ring
          _ = te j / te j := by rw [Real.mul_self_sqrt hpos.le]
          _ = 1 := div_self hpos.ne']
      exact cfc_one_eq_poly ht.isHermitian
    have hKKh_le : K * Kᴴ ≤ (M : ℂ) • (1 : Matrix n n ℂ) := by
      rw [Matrix.le_iff] at hle ⊢
      have hdiff : (M : ℂ) • (1 : Matrix n n ℂ) - K * Kᴴ =
          tinvhalfᴴ * ((M : ℂ) • t - p) * tinvhalf := by
        rw [htih_h.eq, hKKh, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, htih_t_tih]
      rw [hdiff]
      exact hle.conjTranspose_mul_mul_same tinvhalf
    have hKhK_quad : ∀ x : n → ℂ, Complex.re (star x ⬝ᵥ (Kᴴ * K).mulVec x) ≤ M * ∑ a : n, ‖x a‖ ^ 2 := by
      intro x
      have hopKh : opNorm Kᴴ ≤ Real.sqrt M := by
        unfold opNorm; rw [Matrix.l2_opNorm_def]
        refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg M) fun v => ?_
        have hsq : ‖Matrix.toEuclideanLin Kᴴ v‖ ^ 2 ≤ (Real.sqrt M * ‖v‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hM]
          have hv1 : ‖Matrix.toEuclideanLin Kᴴ v‖ ^ 2 =
              Complex.re (star v.ofLp ⬝ᵥ (K * Kᴴ).mulVec v.ofLp) := by
            rw [EuclideanSpace.norm_sq_eq]
            have hmul : star v.ofLp ⬝ᵥ (K * Kᴴ).mulVec v.ofLp =
                star (Kᴴ.mulVec v.ofLp) ⬝ᵥ (Kᴴ.mulVec v.ofLp) := by
              rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
              congr 1
              have h := Matrix.vecMul_conjTranspose Kᴴ (star v.ofLp)
              rwa [Matrix.conjTranspose_conjTranspose, star_star] at h
            rw [hmul]
            simp only [dotProduct, Pi.star_apply, Complex.re_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]; rfl
          rw [hv1]
          have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp hKKh_le)).2 v.ofLp
          have hre := (Complex.nonneg_iff.mp hpsd).1
          rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
            Matrix.one_mulVec, smul_eq_mul, Complex.sub_re] at hre
          have hre_id : Complex.re ((M : ℂ) * (star v.ofLp ⬝ᵥ v.ofLp)) = M * ‖v‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            have hdot : star v.ofLp ⬝ᵥ v.ofLp = ((∑ i : n, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
              simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
            rw [hdot, ← Complex.ofReal_mul, Complex.ofReal_re]
          linarith only [hre, hre_id]
        change ‖Matrix.toEuclideanLin Kᴴ v‖ ≤ Real.sqrt M * ‖v‖
        nlinarith only [hsq, norm_nonneg (Matrix.toEuclideanLin Kᴴ v),
          mul_nonneg (Real.sqrt_nonneg M) (norm_nonneg v)]
      have hopK : opNorm K ≤ Real.sqrt M := by
        have h1 : opNorm (Kᴴ)ᴴ = opNorm Kᴴ := by unfold opNorm; exact Matrix.l2_opNorm_conjTranspose Kᴴ
        rw [Matrix.conjTranspose_conjTranspose] at h1
        rw [h1]; exact hopKh
      let vx : EuclideanSpace ℂ n := WithLp.toLp 2 x
      have hKv := Matrix.l2_opNorm_mulVec K vx
      have hKv_le : ‖Matrix.toEuclideanLin K vx‖ ≤ Real.sqrt M * ‖vx‖ :=
        hKv.trans (mul_le_mul_of_nonneg_right hopK (norm_nonneg vx))
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hKv_le 2
      rw [mul_pow, Real.sq_sqrt hM, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
      have hlhs_eq' : Complex.re (star x ⬝ᵥ (Kᴴ * K).mulVec x) =
          ∑ i : n, ‖(Matrix.toEuclideanLin K vx) i‖ ^ 2 := by
        have hmul : star x ⬝ᵥ (Kᴴ * K).mulVec x = star (K.mulVec x) ⬝ᵥ (K.mulVec x) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
          congr 1
          have h := Matrix.vecMul_conjTranspose K (star x)
          rwa [star_star] at h
        rw [hmul]
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]; rfl
      rw [hlhs_eq']; exact hsq
    have htr_id : ∑ i : n, ∑ j : n, (‖W i j‖ ^ 2 * pe i) * (pe i / te j) =
        Complex.re (p * cfc (fun x : ℝ => x⁻¹) t * p).trace := by
      have htinv : cfc (fun x : ℝ => x⁻¹) t = V * Matrix.diagonal (fun j => (((te j)⁻¹ : ℝ) : ℂ)) * Vᴴ :=
        cfc_eq_spectral_poly ht.isHermitian (fun x : ℝ => x⁻¹)
      have hp_spec : p = U * Matrix.diagonal (fun i => (pe i : ℂ)) * Uᴴ := by
        simpa [U, pe, Function.comp_def, Matrix.star_eq_conjTranspose] using hp.isHermitian.spectral_theorem
      let Dp : Matrix n n ℂ := Matrix.diagonal (fun i => (pe i : ℂ))
      let Dtinv : Matrix n n ℂ := Matrix.diagonal (fun j => (((te j)⁻¹ : ℝ) : ℂ))
      have hcyc : (p * cfc (fun x : ℝ => x⁻¹) t * p).trace = (Dp * W * Dtinv * Wᴴ * Dp).trace := by
        rw [hp_spec, htinv]
        have h1 : (U * Dp * Uᴴ * (V * Dtinv * Vᴴ) * (U * Dp * Uᴴ)).trace =
            (Uᴴ * (U * Dp * Uᴴ * (V * Dtinv * Vᴴ) * (U * Dp))).trace := by
          rw [← Matrix.mul_assoc (U * Dp * Uᴴ * (V * Dtinv * Vᴴ)) (U * Dp) Uᴴ, Matrix.trace_mul_comm]
        rw [h1]
        have hWh : Wᴴ = Vᴴ * U := by dsimp only [W]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        calc (Uᴴ * (U * Dp * Uᴴ * (V * Dtinv * Vᴴ) * (U * Dp))).trace
            = ((Uᴴ * U) * Dp * (Uᴴ * V) * Dtinv * (Vᴴ * U) * Dp).trace := by simp only [Matrix.mul_assoc]
          _ = (Dp * W * Dtinv * Wᴴ * Dp).trace := by rw [hU2, Matrix.one_mul, hWh]
      have hdiag_ent : ∀ i : n, (Dp * W * Dtinv * Wᴴ * Dp) i i =
          ∑ j : n, (pe i : ℂ) * W i j * (((te j)⁻¹ : ℝ) : ℂ) * star (W i j) * (pe i : ℂ) := fun i => by
        rw [show Dp * W * Dtinv * Wᴴ * Dp = (Dp * (W * Dtinv)) * (Wᴴ * Dp) by simp only [Matrix.mul_assoc]]
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [Dp, Dtinv]
        rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.mul_diagonal, Matrix.conjTranspose_apply]; ring
      rw [hcyc]
      simp only [Matrix.trace, Matrix.diag, hdiag_ent, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hnorm : W i j * (starRingEnd ℂ) (W i j) = ((‖W i j‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.conj_mul', Complex.ofReal_pow]
      calc (‖W i j‖ ^ 2 * pe i) * (pe i / te j)
          = ((‖W i j‖ ^ 2 * pe i * (pe i * (te j)⁻¹) : ℝ) : ℂ).re := by
              rw [Complex.ofReal_re, div_eq_mul_inv]
        _ = (↑(pe i) * W i j * ↑(te j)⁻¹ * star (W i j) * ↑(pe i)).re := by
              congr 1; rw [Complex.star_def, Complex.ofReal_inv]
              calc ((‖W i j‖ ^ 2 * pe i * (pe i * (te j)⁻¹) : ℝ) : ℂ)
                  = ((‖W i j‖ ^ 2 : ℝ) : ℂ) * (pe i : ℂ) * (te j : ℂ)⁻¹ * (pe i : ℂ) := by push_cast; ring
                _ = (W i j * (starRingEnd ℂ) (W i j)) * (pe i : ℂ) * (te j : ℂ)⁻¹ * (pe i : ℂ) := by rw [hnorm]
                _ = _ := by ring
    have htr_K : Complex.re (p * cfc (fun x : ℝ => x⁻¹) t * p).trace =
        ∑ i : n, pe i * Complex.re (star (fun a => U a i) ⬝ᵥ (Kᴴ * K).mulVec (fun a => U a i)) := by
      have hpp : phalf * phalf = p := by
        dsimp only [phalf]; rw [cfc_mul_cfc_poly hp.isHermitian]
        rw [cfc_congr_eig_poly hp.isHermitian (g := fun x : ℝ => x) fun i => Real.mul_self_sqrt (hpe_nn i)]
        exact cfc_id_eq_poly hp.isHermitian
      have h1 : p * cfc (fun x : ℝ => x⁻¹) t * p = phalf * (Kᴴ * K) * phalf := by
        have htt : tinvhalf * tinvhalf = cfc (fun x : ℝ => x⁻¹) t := by
          dsimp only [tinvhalf]; rw [cfc_mul_cfc_poly ht.isHermitian]
          exact cfc_congr_eig_poly ht.isHermitian fun j => by
            rw [← mul_inv, Real.mul_self_sqrt (hte_pos j).le]
        dsimp only [K]; rw [Matrix.conjTranspose_mul, htih_h.eq, hph_h.eq]
        calc p * cfc (fun x : ℝ => x⁻¹) t * p = (phalf * phalf) * (tinvhalf * tinvhalf) * (phalf * phalf) := by
              rw [hpp, htt]
          _ = phalf * (phalf * tinvhalf * (tinvhalf * phalf)) * phalf := by simp only [Matrix.mul_assoc]
      rw [h1]
      have hcyc : (phalf * (Kᴴ * K) * phalf).trace = (p * (Kᴴ * K)).trace := by
        calc (phalf * (Kᴴ * K) * phalf).trace = (phalf * (phalf * (Kᴴ * K))).trace := Matrix.trace_mul_comm _ _
          _ = ((phalf * phalf) * (Kᴴ * K)).trace := by simp only [Matrix.mul_assoc]
          _ = (p * (Kᴴ * K)).trace := by rw [hpp]
      rw [hcyc]
      have hp_spec : p = U * Matrix.diagonal (fun i => (pe i : ℂ)) * Uᴴ := by
        simpa [U, pe, Function.comp_def, Matrix.star_eq_conjTranspose] using hp.isHermitian.spectral_theorem
      rw [hp_spec]
      let Dp : Matrix n n ℂ := Matrix.diagonal (fun i => (pe i : ℂ))
      have hcyc2 : (U * Dp * Uᴴ * (Kᴴ * K)).trace = (Dp * (Uᴴ * (Kᴴ * K) * U)).trace := by
        calc (U * Dp * Uᴴ * (Kᴴ * K)).trace
            = (Dp * Uᴴ * (Kᴴ * K) * U).trace := by
                rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
          _ = (Dp * (Uᴴ * (Kᴴ * K) * U)).trace := by simp only [Matrix.mul_assoc]
      rw [hcyc2]
      simp only [Matrix.trace, Matrix.diag, Dp, Matrix.diagonal_mul, Complex.re_sum, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; congr 1
      have hquad_gen : ∀ M : Matrix n n ℂ, (Uᴴ * M * U) i i = star (fun a => U a i) ⬝ᵥ M.mulVec (fun a => U a i) := fun M => by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec, Pi.star_apply,
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      exact hquad_gen (Kᴴ * K)
    rw [htr_id, htr_K]
    have hUcol_norm : ∀ i : n, ∑ a : n, ‖U a i‖ ^ 2 = 1 := fun i => by
      have h1 := congr_fun (congr_fun hU2 i) i
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
      have hre := congr_arg Complex.re h1
      simp only [Complex.re_sum, Complex.one_re] at hre
      rw [← hre]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    calc ∑ i : n, pe i * Complex.re (star (fun a => U a i) ⬝ᵥ (Kᴴ * K).mulVec (fun a => U a i))
        ≤ ∑ i : n, pe i * (M * ∑ a : n, ‖U a i‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hKhK_quad _) (hpe_nn i)
      _ = M * ∑ i : n, pe i := by
          simp_rw [hUcol_norm, mul_one, ← Finset.sum_mul, mul_comm]
      _ = M := by
          have hsum_pe : ∑ i : n, pe i = 1 := by
            have h1 := cfc_trace_re_eq_sum_poly hp.isHermitian (fun x : ℝ => x)
            rw [cfc_id_eq_poly hp.isHermitian, hptr, Complex.one_re] at h1
            exact h1.symm
          rw [hsum_pe, mul_one]
  have h1_sum : ∑ i : n, ∑ j : n, (‖W i j‖ ^ 2 * pe i) * (te j / pe i) ≤ 1 := by
    have hpt : ∀ i j : n, (‖W i j‖ ^ 2 * pe i) * (te j / pe i) ≤ ‖W i j‖ ^ 2 * te j := fun i j => by
      rcases eq_or_lt_of_le (hpe_nn i) with h0 | hpos
      · rw [← h0]; simp only [mul_zero, zero_mul]; exact mul_nonneg (sq_nonneg _) (hte_pos j).le
      · exact le_of_eq (by field_simp [hpos.ne'])
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j).trans ?_
    rw [Finset.sum_comm]
    have hWcol : ∀ j : n, ∑ i : n, ‖W i j‖ ^ 2 = 1 := fun j => by
      have h1 := congr_fun (congr_fun hW_unit2 j) j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
      have hre := congr_arg Complex.re h1
      simp only [Complex.re_sum, Complex.one_re] at hre
      rw [← hre]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hsum_te : ∑ j : n, te j = 1 := by
      have h1 := cfc_trace_re_eq_sum_poly ht.isHermitian (fun x : ℝ => x)
      rw [cfc_id_eq_poly ht.isHermitian, httr, Complex.one_re] at h1
      exact h1.symm
    exact le_of_eq (calc ∑ j : n, ∑ i : n, ‖W i j‖ ^ 2 * te j
        = ∑ j : n, (∑ i : n, ‖W i j‖ ^ 2) * te j := Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
      _ = ∑ j : n, te j := Finset.sum_congr rfl fun j _ => by rw [hWcol j, one_mul]
      _ = 1 := hsum_te)
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let wf : Fin (Fintype.card n) → Fin (Fintype.card n) → ℝ := fun a b => ‖W (e.symm a) (e.symm b)‖ ^ 2 * pe (e.symm a)
  let pf : Fin (Fintype.card n) → ℝ := fun a => pe (e.symm a)
  let tf : Fin (Fintype.card n) → ℝ := fun b => te (e.symm b)
  have hsum_eq : ∀ F : n → n → ℝ,
      ∑ a : Fin (Fintype.card n), ∑ b : Fin (Fintype.card n), F (e.symm a) (e.symm b) =
        ∑ i : n, ∑ j : n, F i j := fun F => by
    rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun a _ => by rw [← e.symm.sum_comp]
  have hcore := log_replacement_finite_sum_support wf pf tf L M
    (fun a b => mul_nonneg (sq_nonneg _) (hpe_nn _))
    (fun a => hpe_nn _)
    (fun a b h0 => by dsimp only [wf]; rw [show pe (e.symm a) = 0 from h0, mul_zero])
    (fun b => hte_pos _)
    hL
    (by rw [hsum_eq (fun i j => (‖W i j‖ ^ 2 * pe i) * (pe i / te j))]; exact hM_sum)
    (by rw [hsum_eq (fun i j => (‖W i j‖ ^ 2 * pe i) * (te j / pe i))]; exact h1_sum)
  rw [hsum_eq (fun i j => (‖W i j‖ ^ 2 * pe i) * (Real.log (pe i / te j)) ^ 2),
    hsum_eq (fun i j => (‖W i j‖ ^ 2 * pe i) * (1 - Real.sqrt (te j / pe i)) ^ 2)] at hcore
  rw [hlhs_eq]
  exact hcore.trans (add_le_add (mul_le_mul_of_nonneg_left hrhs_diff (sq_nonneg _)) le_rfl)

/-! ### Section 2: Matrix order, `matLog` operator-norm bounds, and exterior commutation -/

lemma opNorm_le_of_hermitian_bounds_l51 {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {a : ℝ} (ha : 0 ≤ a)
    (hlo : (-(a : ℝ) : ℂ) • (1 : Matrix n n ℂ) ≤ A) (hhi : A ≤ (a : ℂ) • (1 : Matrix n n ℂ)) :
    opNorm A ≤ a := by
  have heig : ∀ i : n, |hA.eigenvalues i| ≤ a := fun i => by
    let v : n → ℂ := fun r => (hA.eigenvectorUnitary : Matrix n n ℂ) r i
    have hv_dot : star v ⬝ᵥ v = 1 := by
      have hU2 : (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * hA.eigenvectorUnitary = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.property
      have h1 := congr_fun (congr_fun hU2 i) i
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply, v] using h1
    have hAv : star v ⬝ᵥ A.mulVec v = (hA.eigenvalues i : ℂ) := by
      have hspec : A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
          Matrix.diagonal (fun k => (hA.eigenvalues k : ℂ)) *
          (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
        simpa [Function.comp_def, Matrix.star_eq_conjTranspose] using hA.spectral_theorem
      have hU2 : (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * hA.eigenvectorUnitary = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.property
      have hUv : ((hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ).mulVec v = fun k => if k = i then 1 else 0 := by
        funext k; have h1 := congr_fun (congr_fun hU2 k) i
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, v] using h1
      conv_lhs => rw [hspec]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec]
      have hvU : star v ᵥ* (hA.eigenvectorUnitary : Matrix n n ℂ) = star (((hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ).mulVec v) := by
        have h := Matrix.vecMul_conjTranspose (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ (star v)
        rwa [Matrix.conjTranspose_conjTranspose, star_star] at h
      rw [hvU, hUv]
      simp [dotProduct, Matrix.mulVec_diagonal]
    have h1 := (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp hhi)).2 v)).1
    have h2 := (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp hlo)).2 v)).1
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      Matrix.one_mulVec, smul_eq_mul, hv_dot, mul_one, hAv, Complex.sub_re] at h1 h2
    rw [Complex.ofReal_re, Complex.ofReal_re] at h1
    rw [Complex.ofReal_re] at h2
    have h2' : (-(a : ℝ) : ℂ).re = -a := by simp
    rw [abs_le]; constructor <;> linarith only [h1, h2, h2']
  have hAid : A = cfc (fun x : ℝ => x) A := (cfc_id_eq_poly hA).symm
  rw [hAid]
  exact opNorm_cfc_le_poly hA (fun x : ℝ => x) ha fun i => heig i

lemma matLog_smul_l51 {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) {c : ℝ} (hc : 0 < c) :
    matLog ((c : ℂ) • A) = matLog A + (Real.log c : ℂ) • (1 : Matrix n n ℂ) := by
  have hcA : ((c : ℂ) • A).PosDef := hA.smul (Complex.zero_lt_real.mpr hc)
  let U : Matrix n n ℂ := hA.isHermitian.eigenvectorUnitary
  have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.isHermitian.eigenvectorUnitary.property
  have hU2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.property
  have hcA_diag : (c : ℂ) • A = U * Matrix.diagonal (fun i => ((c * hA.isHermitian.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    have hspec : A = U * Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
      simpa [U, Function.comp_def, Matrix.star_eq_conjTranspose] using hA.isHermitian.spectral_theorem
    conv_lhs => rw [hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 1; congr 1; ext i j
    simp only [Matrix.smul_apply, Matrix.diagonal, Matrix.of_apply, smul_eq_mul, Complex.ofReal_mul]
    split_ifs <;> simp
  let E_set : Finset ℝ :=
    (Finset.univ.image hcA.isHermitian.eigenvalues) ∪
    (Finset.univ.image (fun i => c * hA.isHermitian.eigenvalues i))
  let P : Polynomial ℝ := Lagrange.interpolate E_set id Real.log
  have hP : ∀ x ∈ E_set, Polynomial.eval x P = Real.log x := fun x hx =>
    Lagrange.eval_interpolate_at_node Real.log (Set.injOn_id _) hx
  have haeval : ∀ (W : Matrix n n ℂ) (_hW1 : W * Wᴴ = 1) (_hW2 : Wᴴ * W = 1) (ev : n → ℝ),
      Polynomial.aeval (W * Matrix.diagonal (fun i => (ev i : ℂ)) * Wᴴ) (P.map (algebraMap ℝ ℂ)) =
        W * Matrix.diagonal (fun i => ((Polynomial.eval (ev i) P : ℝ) : ℂ)) * Wᴴ := by
    intro W hW1 hW2 ev
    have hpow : ∀ k : ℕ, (W * Matrix.diagonal (fun i => (ev i : ℂ)) * Wᴴ) ^ k =
        W * Matrix.diagonal (fun i => (ev i : ℂ) ^ k) * Wᴴ := fun k => by
      induction k with
      | zero => simp [hW1]
      | succ k ih =>
        rw [pow_succ, ih]
        let Dk : Matrix n n ℂ := Matrix.diagonal (fun i => (ev i : ℂ) ^ k)
        let D1 : Matrix n n ℂ := Matrix.diagonal (fun i => (ev i : ℂ))
        change (W * Dk * Wᴴ) * (W * D1 * Wᴴ) = _
        calc (W * Dk * Wᴴ) * (W * D1 * Wᴴ) = W * (Dk * (Wᴴ * W) * D1) * Wᴴ := by simp only [Matrix.mul_assoc]
          _ = W * (Dk * D1) * Wᴴ := by rw [hW2, Matrix.mul_one]
          _ = W * Matrix.diagonal (fun i => (ev i : ℂ) ^ (k + 1)) * Wᴴ := by
              dsimp only [Dk, D1]; rw [Matrix.diagonal_mul_diagonal]; rfl
    have hgen : ∀ Q : Polynomial ℝ,
        Polynomial.aeval (W * Matrix.diagonal (fun i => (ev i : ℂ)) * Wᴴ) (Q.map (algebraMap ℝ ℂ)) =
          W * Matrix.diagonal (fun i => ((Polynomial.eval (ev i) Q : ℝ) : ℂ)) * Wᴴ := fun Q => by
      induction Q using Polynomial.induction_on' with
      | add p q ihp ihq =>
        simp only [Polynomial.map_add, map_add, ihp, ihq]
        rw [← Matrix.add_mul, ← Matrix.mul_add]
        congr 1; congr 1; ext i j
        simp only [Matrix.add_apply, Matrix.diagonal, Matrix.of_apply, Polynomial.eval_add, Complex.ofReal_add]
        split_ifs <;> simp
      | monomial k c' =>
        rw [Polynomial.map_monomial, Polynomial.aeval_monomial, hpow k,
          ← Algebra.smul_def, ← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 1; congr 1; ext i j
        simp only [Matrix.smul_apply, Matrix.diagonal, Matrix.of_apply, smul_eq_mul,
          Polynomial.eval_monomial, Complex.ofReal_mul, Complex.ofReal_pow, Complex.coe_algebraMap]
        split_ifs <;> simp
    exact hgen P
  have h1 : matLog ((c : ℂ) • A) = Polynomial.aeval ((c : ℂ) • A) (P.map (algebraMap ℝ ℂ)) := by
    unfold matLog
    rw [cfc_eq_spectral_poly hcA.isHermitian]
    have hspec : (c : ℂ) • A = (hcA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => (hcA.isHermitian.eigenvalues i : ℂ)) *
        (hcA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
      simpa [Function.comp_def, Matrix.star_eq_conjTranspose] using hcA.isHermitian.spectral_theorem
    conv_rhs => rw [hspec]
    rw [haeval _ (Matrix.mem_unitaryGroup_iff.mp hcA.isHermitian.eigenvectorUnitary.property)
      (Matrix.mem_unitaryGroup_iff'.mp hcA.isHermitian.eigenvectorUnitary.property)]
    congr 1; congr 1; ext i j; simp only [Matrix.diagonal, Matrix.of_apply]
    split_ifs with hij
    · subst hij
      exact congr_arg Complex.ofReal
        (hP _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).symm
    · rfl
  rw [h1, hcA_diag, haeval U hU1 hU2]
  unfold matLog; rw [cfc_eq_spectral_poly hA.isHermitian]
  have hone' : (Real.log c : ℂ) • (1 : Matrix n n ℂ) =
      U * Matrix.diagonal (fun _ : n => (Real.log c : ℂ)) * Uᴴ := by
    have hdiag : Matrix.diagonal (fun _ : n => (Real.log c : ℂ)) = (Real.log c : ℂ) • (1 : Matrix n n ℂ) := by
      ext i j; simp [Matrix.diagonal, Matrix.one_apply]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1]
  rw [hone', ← Matrix.add_mul, ← Matrix.mul_add]
  congr 1; congr 1; ext i j
  simp only [Matrix.add_apply, Matrix.diagonal, Matrix.of_apply]
  split_ifs with hij
  · subst hij
    rw [hP _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
      Real.log_mul hc.ne' (hA.eigenvalues_pos i).ne', Complex.ofReal_add]
    ring
  · simp

lemma opNorm_matLog_sub_le_l51 {d q : ℕ} (QI : MatrixInequalityFacts d q)
    {n : Type} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef)
    {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hAB : A ≤ (a : ℂ) • B) (hBA : B ≤ (b : ℂ) • A) :
    opNorm (matLog A - matLog B) ≤ max (Real.log a) (Real.log b) := by
  have ha_pos : 0 < a := by linarith only [ha]
  have hb_pos : 0 < b := by linarith only [hb]
  have h1 := lowner_log_mono_l51 QI hA (hB.smul (Complex.zero_lt_real.mpr ha_pos)) hAB
  have h2 := lowner_log_mono_l51 QI hB (hA.smul (Complex.zero_lt_real.mpr hb_pos)) hBA
  rw [matLog_smul_l51 hB ha_pos] at h1
  rw [matLog_smul_l51 hA hb_pos] at h2
  let M : ℝ := max (Real.log a) (Real.log b)
  have hM_nn : 0 ≤ M := le_trans (Real.log_nonneg ha) (le_max_left _ _)
  have hhi : matLog A - matLog B ≤ (M : ℂ) • (1 : Matrix n n ℂ) := by
    rw [Matrix.le_iff] at h1 ⊢
    have hdiff : (M : ℂ) • (1 : Matrix n n ℂ) - (matLog A - matLog B) =
        (matLog B + (Real.log a : ℂ) • 1 - matLog A) + ((M - Real.log a : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
      push_cast; simp only [sub_smul]; abel
    rw [hdiff]
    exact h1.add (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr (le_max_left _ _))))
  have hlo : (-(M : ℝ) : ℂ) • (1 : Matrix n n ℂ) ≤ matLog A - matLog B := by
    rw [Matrix.le_iff] at h2 ⊢
    have hdiff : (matLog A - matLog B) - (-(M : ℝ) : ℂ) • (1 : Matrix n n ℂ) =
        (matLog A + (Real.log b : ℂ) • 1 - matLog B) + ((M - Real.log b : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
      push_cast; simp only [neg_smul, sub_smul]; abel
    rw [hdiff]
    exact h2.add (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr (le_max_right _ _))))
  exact opNorm_le_of_hermitian_bounds_l51
    ((cfc_isHermitian_poly hA.isHermitian _).sub (cfc_isHermitian_poly hB.isHermitian _)) hM_nn hlo hhi

lemma opNorm_matLog_le_of_bounds_l51 {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) {a : ℝ} (ha_pos : 0 < a) (ha_le : a ≤ 1)
    (hlo : (a : ℂ) • (1 : Matrix n n ℂ) ≤ A) (hhi : A ≤ (1 : Matrix n n ℂ)) :
    opNorm (matLog A) ≤ Real.log a⁻¹ := by
  have heig : ∀ i : n, |Real.log (hA.isHermitian.eigenvalues i)| ≤ Real.log a⁻¹ := fun i => by
    let v : n → ℂ := fun r => (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) r i
    have hv_dot : star v ⬝ᵥ v = 1 := by
      have hU2 : (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ * hA.isHermitian.eigenvectorUnitary = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.property
      have h1 := congr_fun (congr_fun hU2 i) i
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply, v] using h1
    have hAv : star v ⬝ᵥ A.mulVec v = (hA.isHermitian.eigenvalues i : ℂ) := by
      have hspec : A = (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
          Matrix.diagonal (fun k => (hA.isHermitian.eigenvalues k : ℂ)) *
          (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
        simpa [Function.comp_def, Matrix.star_eq_conjTranspose] using hA.isHermitian.spectral_theorem
      have hU2 : (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ * hA.isHermitian.eigenvectorUnitary = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.property
      have hUv : ((hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ).mulVec v = fun k => if k = i then 1 else 0 := by
        funext k; have h1 := congr_fun (congr_fun hU2 k) i
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, v] using h1
      conv_lhs => rw [hspec]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec]
      have hvU : star v ᵥ* (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) =
          star (((hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ).mulVec v) := by
        have h := Matrix.vecMul_conjTranspose (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ (star v)
        rwa [Matrix.conjTranspose_conjTranspose, star_star] at h
      rw [hvU, hUv]
      simp [dotProduct, Matrix.mulVec_diagonal]
    have h1 := (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp hhi)).2 v)).1
    have h2 := (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp hlo)).2 v)).1
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, hv_dot, hAv, Complex.sub_re,
      Complex.one_re, Complex.ofReal_re] at h1
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      Matrix.one_mulVec, smul_eq_mul, hv_dot, mul_one, hAv, Complex.sub_re,
      Complex.ofReal_re, Complex.ofReal_re] at h2
    have hle1 : hA.isHermitian.eigenvalues i ≤ 1 := by linarith only [h1]
    have hge_a : a ≤ hA.isHermitian.eigenvalues i := by linarith only [h2]
    have hlog_le0 : Real.log (hA.isHermitian.eigenvalues i) ≤ 0 := Real.log_nonpos (hA.eigenvalues_pos i).le hle1
    have hlog_ge : Real.log a ≤ Real.log (hA.isHermitian.eigenvalues i) := Real.log_le_log ha_pos hge_a
    rw [abs_of_nonpos hlog_le0, Real.log_inv]; linarith only [hlog_ge]
  unfold matLog
  exact opNorm_cfc_le_poly hA.isHermitian Real.log
    (Real.log_nonneg ((one_le_inv₀ ha_pos).mpr ha_le)) heig

lemma trNorm_posSemidef_l51 {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) : trNorm A = Complex.re A.trace := by
  unfold trNorm
  have hAA : Aᴴ * A = cfc (fun x : ℝ => x ^ 2) A := by
    rw [hA.isHermitian.eq, cfc_eq_spectral_poly hA.isHermitian]
    let U : Matrix n n ℂ := hA.isHermitian.eigenvectorUnitary
    have hU2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.property
    have hspec : A = U * Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
      simpa [U, Function.comp_def, Matrix.star_eq_conjTranspose] using hA.isHermitian.spectral_theorem
    conv_lhs => rw [hspec]
    let D1 : Matrix n n ℂ := Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ))
    change (U * D1 * Uᴴ) * (U * D1 * Uᴴ) = _
    calc (U * D1 * Uᴴ) * (U * D1 * Uᴴ) = U * (D1 * (Uᴴ * U) * D1) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (D1 * D1) * Uᴴ := by rw [hU2, Matrix.mul_one]
      _ = U * Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
          dsimp only [D1]; rw [Matrix.diagonal_mul_diagonal]
          congr 1; congr 1; ext i j; simp only [Matrix.diagonal, Matrix.of_apply]
          split_ifs with hij
          · subst hij; push_cast; ring
          · rfl
  let A2 := Aᴴ * A
  have hA2 : A2.IsHermitian := (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
  let E_set : Finset ℝ :=
    (Finset.univ.image hA2.eigenvalues) ∪ (Finset.univ.image (fun i => hA.isHermitian.eigenvalues i ^ 2))
  let P : Polynomial ℝ := Lagrange.interpolate E_set id Real.sqrt
  have hP : ∀ x ∈ E_set, Polynomial.eval x P = Real.sqrt x := fun x hx =>
    Lagrange.eval_interpolate_at_node Real.sqrt (Set.injOn_id _) hx
  have haeval : ∀ (W : Matrix n n ℂ) (_hW1 : W * Wᴴ = 1) (_hW2 : Wᴴ * W = 1) (ev : n → ℝ),
      Polynomial.aeval (W * Matrix.diagonal (fun i => (ev i : ℂ)) * Wᴴ) (P.map (algebraMap ℝ ℂ)) =
        W * Matrix.diagonal (fun i => ((Polynomial.eval (ev i) P : ℝ) : ℂ)) * Wᴴ := by
    intro W hW1 hW2 ev
    have hpow : ∀ k : ℕ, (W * Matrix.diagonal (fun i => (ev i : ℂ)) * Wᴴ) ^ k =
        W * Matrix.diagonal (fun i => (ev i : ℂ) ^ k) * Wᴴ := fun k => by
      induction k with
      | zero => simp [hW1]
      | succ k ih =>
        rw [pow_succ, ih]
        let Dk : Matrix n n ℂ := Matrix.diagonal (fun i => (ev i : ℂ) ^ k)
        let D1 : Matrix n n ℂ := Matrix.diagonal (fun i => (ev i : ℂ))
        change (W * Dk * Wᴴ) * (W * D1 * Wᴴ) = _
        calc (W * Dk * Wᴴ) * (W * D1 * Wᴴ) = W * (Dk * (Wᴴ * W) * D1) * Wᴴ := by simp only [Matrix.mul_assoc]
          _ = W * (Dk * D1) * Wᴴ := by rw [hW2, Matrix.mul_one]
          _ = W * Matrix.diagonal (fun i => (ev i : ℂ) ^ (k + 1)) * Wᴴ := by
              dsimp only [Dk, D1]; rw [Matrix.diagonal_mul_diagonal]; rfl
    have hgen : ∀ Q : Polynomial ℝ,
        Polynomial.aeval (W * Matrix.diagonal (fun i => (ev i : ℂ)) * Wᴴ) (Q.map (algebraMap ℝ ℂ)) =
          W * Matrix.diagonal (fun i => ((Polynomial.eval (ev i) Q : ℝ) : ℂ)) * Wᴴ := fun Q => by
      induction Q using Polynomial.induction_on' with
      | add p q ihp ihq =>
        simp only [Polynomial.map_add, map_add, ihp, ihq]
        rw [← Matrix.add_mul, ← Matrix.mul_add]
        congr 1; congr 1; ext i j
        simp only [Matrix.add_apply, Matrix.diagonal, Matrix.of_apply, Polynomial.eval_add, Complex.ofReal_add]
        split_ifs <;> simp
      | monomial k c =>
        rw [Polynomial.map_monomial, Polynomial.aeval_monomial, hpow k,
          ← Algebra.smul_def, ← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 1; congr 1; ext i j
        simp only [Matrix.smul_apply, Matrix.diagonal, Matrix.of_apply, smul_eq_mul,
          Polynomial.eval_monomial, Complex.ofReal_mul, Complex.ofReal_pow, Complex.coe_algebraMap]
        split_ifs <;> simp
    exact hgen P
  have h1 : cfc Real.sqrt A2 = A := by
    have hA2_spec : A2 = (hA2.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => (hA2.eigenvalues i : ℂ)) *
        (hA2.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
      simpa [Function.comp_def, Matrix.star_eq_conjTranspose] using hA2.spectral_theorem
    have hpoly : cfc Real.sqrt A2 = Polynomial.aeval A2 (P.map (algebraMap ℝ ℂ)) := by
      rw [cfc_eq_spectral_poly hA2]
      conv_rhs => rw [hA2_spec]
      rw [haeval _ (Matrix.mem_unitaryGroup_iff.mp hA2.eigenvectorUnitary.property)
        (Matrix.mem_unitaryGroup_iff'.mp hA2.eigenvectorUnitary.property)]
      congr 1; congr 1; ext i j; simp only [Matrix.diagonal, Matrix.of_apply]
      split_ifs with hij
      · subst hij
        exact congr_arg Complex.ofReal
          (hP _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).symm
      · rfl
    have hA2_diag : A2 = (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i ^ 2 : ℝ) : ℂ)) *
        (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
      dsimp only [A2]; rw [hAA, cfc_eq_spectral_poly hA.isHermitian]
    rw [hpoly, hA2_diag, haeval _ (Matrix.mem_unitaryGroup_iff.mp hA.isHermitian.eigenvectorUnitary.property)
      (Matrix.mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.property)]
    have hAspec : A = (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) *
        (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
      simpa [Function.comp_def, Matrix.star_eq_conjTranspose] using hA.isHermitian.spectral_theorem
    conv_rhs => rw [hAspec]
    congr 1; congr 1; ext i j; simp only [Matrix.diagonal, Matrix.of_apply]
    split_ifs with hij
    · subst hij
      rw [hP _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
        Real.sqrt_sq (hA.eigenvalues_nonneg i)]
    · rfl
  change Complex.re (cfc Real.sqrt A2).trace = _
  rw [h1]

lemma hsNorm_mul_sq_le_of_psd_le_l51 {n : Type} [Fintype n] [DecidableEq n]
    {M Y ρ : Matrix n n ℂ} (hM : M.IsHermitian) {c : ℝ} (_hc : 0 ≤ c)
    (hle : Y * Yᴴ ≤ (c : ℂ) • ρ) :
    (hsNorm (M * Y)) ^ 2 ≤ c * Complex.re (M * ρ * M).trace := by
  have hsq : (hsNorm (M * Y)) ^ 2 = Complex.re (M * (Y * Yᴴ) * M).trace := by
    unfold hsNorm
    have htr_nn : 0 ≤ Complex.re ((M * Y)ᴴ * (M * Y)).trace := by
      have htr : Complex.re ((M * Y)ᴴ * (M * Y)).trace = ∑ a, ∑ b, ‖(M * Y) a b‖ ^ 2 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [htr]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.sq_sqrt htr_nn, Matrix.conjTranspose_mul, hM.eq]
    congr 1
    calc (Yᴴ * M * (M * Y)).trace = (M * (M * Y) * Yᴴ).trace := by rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = (M * M * (Y * Yᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = (M * (Y * Yᴴ) * M).trace := by rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [hsq]
  have hpsd : (Mᴴ * ((c : ℂ) • ρ - Y * Yᴴ) * M).PosSemidef :=
    (Matrix.le_iff.mp hle).conjTranspose_mul_mul_same M
  have htr_nn : 0 ≤ Complex.re (Mᴴ * ((c : ℂ) • ρ - Y * Yᴴ) * M).trace := by
    have h := cfc_trace_re_eq_sum_poly hpsd.isHermitian (fun x : ℝ => x)
    rw [cfc_id_eq_poly hpsd.isHermitian] at h
    rw [h]; exact Finset.sum_nonneg fun i _ => hpsd.eigenvalues_nonneg i
  rw [hM.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Complex.sub_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at htr_nn
  linarith only [htr_nn]

lemma superOpSupportedIn_leftMul_sdiff_l51 {d q : ℕ} {Λ B : Finset (Site d)}
    (hB : B ⊆ Λ) {Q_B : SuperOp d q Λ} (hQB : SuperOpSupportedIn B hB Q_B)
    (M₀ : Op d q (Λ \ B)) (Y : Op d q Λ) :
    Q_B (embedOp Finset.sdiff_subset M₀ * Y) = embedOp Finset.sdiff_subset M₀ * Q_B Y := by
  let S : Finset (Site d) := Λ \ B
  have hS : S ⊆ Λ := Finset.sdiff_subset
  let Ea (a b : Config d q B) : Op d q B := Matrix.of fun r s => if r = a ∧ s = b then 1 else 0
  let Fc (c e : Config d q S) : Op d q S := Matrix.of fun r s => if r = c ∧ s = e then 1 else 0
  let comb (x : Config d q B) (y : Config d q S) : Config d q Λ := fun i =>
    if hi : i.1 ∈ B then x ⟨i.1, hi⟩ else y ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩
  have hY_rep : Y = ∑ a : Config d q B, ∑ b : Config d q B,
      ∑ c : Config d q S, ∑ e : Config d q S,
        Y (comb a c) (comb b e) • (embedOp hB (Ea a b) * embedOp hS (Fc c e)) := by
    ext r s
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    let rB : Config d q B := fun x => r ⟨x.1, hB x.2⟩
    let sB : Config d q B := fun x => s ⟨x.1, hB x.2⟩
    let rS : Config d q S := fun x => r ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩
    let sS : Config d q S := fun x => s ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩
    have hprod_ent : ∀ a b c e,
        (embedOp hB (Ea a b) * embedOp hS (Fc c e)) r s =
          if rB = a ∧ sB = b ∧ rS = c ∧ sS = e then 1 else 0 := fun a b c e => by
      rw [Matrix.mul_apply]
      let mid : Config d q Λ := comb b c
      rw [Finset.sum_eq_single mid]
      · simp only [embedOp, Matrix.of_apply, Ea, Fc]
        have h1 : (∀ i : Λ, i.1 ∉ B → r i = mid i) ↔ rS = c := by
          constructor
          · intro h; funext x; have hx : x.1 ∉ B := (Finset.mem_sdiff.mp x.2).2
            have := h ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩ hx
            simpa [mid, comb, hx] using this
          · intro h i hi; simp [mid, comb, hi, ← h, rS]
        have h2 : (∀ i : Λ, i.1 ∉ S → mid i = s i) ↔ sB = b := by
          constructor
          · intro h; funext x; have hx : x.1 ∉ S := by simp [S, x.2]
            have := h ⟨x.1, hB x.2⟩ hx
            simpa [mid, comb, x.2] using this.symm
          · intro h i hi
            have hiB : i.1 ∈ B := by
              by_contra hn; exact hi (Finset.mem_sdiff.mpr ⟨i.2, hn⟩)
            simp [mid, comb, hiB, ← h, sB]
        have hmidB : (fun x : B => mid ⟨x.1, hB x.2⟩) = b := funext fun x => by simp [mid, comb, x.2]
        have hmidS : (fun x : S => mid ⟨x.1, hS x.2⟩) = c :=
          funext fun x => by simp [mid, comb, (Finset.mem_sdiff.mp x.2).2]
        rw [hmidB, hmidS]
        by_cases hr : rB = a ∧ sB = b ∧ rS = c ∧ sS = e
        · rcases hr with ⟨hra, hsb, hrc, hse⟩
          rw [ite_eq_left_iff.mpr (fun hn => absurd (h1.mpr hrc) hn),
            ite_eq_left_iff.mpr (fun hn => absurd (h2.mpr hsb) hn)]
          simp [rB, sS, hra, hsb, hrc, hse]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hr)]
          by_cases h1' : rS = c
          · by_cases h2' : sB = b
            · rw [ite_eq_left_iff.mpr (fun hn => absurd (h1.mpr h1') hn),
                ite_eq_left_iff.mpr (fun hn => absurd (h2.mpr h2') hn)]
              by_cases hra : rB = a
              · have hse : sS ≠ e := fun h => hr ⟨hra, h2', h1', h⟩
                simp [sS, hse]
              · simp [rB, hra]
            · rw [ite_eq_right_iff.mpr (fun h => absurd (h2.mp h) h2'), mul_zero]
          · rw [ite_eq_right_iff.mpr (fun h => absurd (h1.mp h) h1'), zero_mul]
      · intro k _ hkne
        simp only [embedOp, Matrix.of_apply, Ea, Fc]
        by_cases h1 : ∀ i : Λ, i.1 ∉ B → r i = k i
        · by_cases h2 : ∀ i : Λ, i.1 ∉ S → k i = s i
          · by_cases hkb : (fun x : B => k ⟨x.1, hB x.2⟩) = b
            · by_cases hkc : (fun x : S => k ⟨x.1, hS x.2⟩) = c
              · exfalso; apply hkne; funext i
                dsimp only [mid, comb]; split_ifs with hi
                · exact congr_fun hkb ⟨i.1, hi⟩
                · exact congr_fun hkc ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩
              · rw [ite_eq_left_iff.mpr (fun hn => absurd h2 hn)]
                have : ¬ ((fun x : S => k ⟨x.1, hS x.2⟩) = c ∧
                  (fun x : S => s ⟨x.1, hS x.2⟩) = e) := fun h => hkc h.1
                rw [ite_eq_right_iff.mpr (fun h => absurd h this), mul_zero]
            · rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn)]
              have : ¬ ((fun x : B => r ⟨x.1, hB x.2⟩) = a ∧
                (fun x : B => k ⟨x.1, hB x.2⟩) = b) := fun h => hkb h.2
              rw [ite_eq_right_iff.mpr (fun h => absurd h this), zero_mul]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h h2), mul_zero]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hprod_ent]
    rw [Finset.sum_eq_single rB]
    · rw [Finset.sum_eq_single sB]
      · rw [Finset.sum_eq_single rS]
        · rw [Finset.sum_eq_single sS]
          · simp only [and_self, ↓reduceIte, mul_one]
            have hr_eq : comb rB rS = r := funext fun i => by dsimp only [comb, rB, rS]; split_ifs <;> rfl
            have hs_eq : comb sB sS = s := funext fun i => by dsimp only [comb, sB, sS]; split_ifs <;> rfl
            rw [hr_eq, hs_eq]
          · intro e _ he; simp [Ne.symm he]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro c _ hc; refine Finset.sum_eq_zero fun e _ => by simp [Ne.symm hc]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b _ hb; refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun e _ => by simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha; refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
        Finset.sum_eq_zero fun e _ => by simp [Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  rcases hQB with ⟨Φ₀, hΦ₀⟩
  conv_lhs => rw [hY_rep]
  conv_rhs => rw [hY_rep]
  simp only [Finset.mul_sum, Matrix.mul_smul, map_sum, map_smul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
  congr 1
  have hdisj : Disjoint B S := disjoint_sdiff_self_right
  have hcomm1 := embedOp_comm_of_disjoint_21 hB hS hdisj (Ea a b) M₀
  have hcomm2 := embedOp_comm_of_disjoint_21 hB hS hdisj (Φ₀ (Ea a b)) M₀
  calc Q_B (embedOp hS M₀ * (embedOp hB (Ea a b) * embedOp hS (Fc c e)))
      = Q_B ((embedOp hS M₀ * embedOp hB (Ea a b)) * embedOp hS (Fc c e)) := by
          simp only [Matrix.mul_assoc]
    _ = Q_B (embedOp hB (Ea a b) * (embedOp hS M₀ * embedOp hS (Fc c e))) := by
          rw [← hcomm1, Matrix.mul_assoc]
    _ = Q_B (embedOp hB (Ea a b) * embedOp hS (M₀ * Fc c e)) := by rw [embedOp_mul_21]
    _ = embedOp hB (Φ₀ (Ea a b)) * embedOp hS (M₀ * Fc c e) := hΦ₀ (Ea a b) (M₀ * Fc c e)
    _ = embedOp hB (Φ₀ (Ea a b)) * (embedOp hS M₀ * embedOp hS (Fc c e)) := by rw [embedOp_mul_21]
    _ = embedOp hS M₀ * (embedOp hB (Φ₀ (Ea a b)) * embedOp hS (Fc c e)) := by
          rw [← Matrix.mul_assoc, hcomm2, Matrix.mul_assoc]
    _ = embedOp hS M₀ * Q_B (embedOp hB (Ea a b) * embedOp hS (Fc c e)) := by rw [← hΦ₀ (Ea a b) (Fc c e)]

lemma hsNorm_Q_leftMul_ext_le_l51 {d q : ℕ} {Λ B : Finset (Site d)} (hB : B ⊆ Λ)
    {Q_i Q_B : SuperOp d q Λ} (hQB : SuperOpSupportedIn B hB Q_B)
    {X : Op d q Λ} (hQX : Q_i X = 0) (M₀ : Op d q (Λ \ B)) :
    let M := embedOp Finset.sdiff_subset M₀
    hsNorm (Q_i (M * X)) ≤ 2 * superOpHSNorm (Q_i - Q_B) * opNorm M * hsNorm X := by
  intro M
  have hsplit : Q_i (M * X) = (Q_i - Q_B) (M * X) - M * ((Q_i - Q_B) X) := by
    simp only [LinearMap.sub_apply, hQX, zero_sub, Matrix.mul_neg, sub_neg_eq_add]
    rw [← superOpSupportedIn_leftMul_sdiff_l51 hB hQB M₀ X]; abel
  rw [hsplit]
  have htri := hsNorm_sub_le_l51 ((Q_i - Q_B) (M * X)) (M * ((Q_i - Q_B) X))
  have h1 : hsNorm ((Q_i - Q_B) (M * X)) ≤ superOpHSNorm (Q_i - Q_B) * opNorm M * hsNorm X :=
    (hsNorm_superOp_le_l51 (Q_i - Q_B) (M * X)).trans
      (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hsNorm_mul_le_opNorm_mul_hsNorm_21 M X) (superOpHSNorm_nonneg_l51 _))
  have h2 : hsNorm (M * ((Q_i - Q_B) X)) ≤ superOpHSNorm (Q_i - Q_B) * opNorm M * hsNorm X :=
    (hsNorm_mul_le_opNorm_mul_hsNorm_21 M _).trans
      ((mul_le_mul_of_nonneg_left (hsNorm_superOp_le_l51 (Q_i - Q_B) X) (norm_nonneg M)).trans_eq
        (by unfold opNorm; ring))
  linarith only [htri, h1, h2]

private lemma matLog_mul_self_comm_l51 {n : Type} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    matLog (X * X) * X = X * matLog (X * X) := by
  have hX2_herm : (X * X).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hX.eq]
  let W : Matrix n n ℂ := hX.eigenvectorUnitary
  have hW1 : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hX.eigenvectorUnitary.property
  have hW2 : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hX.eigenvectorUnitary.property
  have hXspec : X = W * Matrix.diagonal (fun a => (hX.eigenvalues a : ℂ)) * Wᴴ := by
    simpa [W, Function.comp_def, Matrix.star_eq_conjTranspose] using hX.spectral_theorem
  have hX2_diag : X * X = W * Matrix.diagonal (fun a => ((hX.eigenvalues a ^ 2 : ℝ) : ℂ)) * Wᴴ := by
    conv_lhs => rw [hXspec]
    let D1 : Matrix n n ℂ := Matrix.diagonal (fun a => (hX.eigenvalues a : ℂ))
    change (W * D1 * Wᴴ) * (W * D1 * Wᴴ) = _
    calc (W * D1 * Wᴴ) * (W * D1 * Wᴴ) = W * (D1 * (Wᴴ * W) * D1) * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W * (D1 * D1) * Wᴴ := by rw [hW2, Matrix.mul_one]
      _ = W * Matrix.diagonal (fun a => ((hX.eigenvalues a ^ 2 : ℝ) : ℂ)) * Wᴴ := by
          dsimp only [D1]; rw [Matrix.diagonal_mul_diagonal]; congr 1; congr 1; ext a b
          simp only [Matrix.diagonal, Matrix.of_apply]; split_ifs with hab
          · subst hab; push_cast; ring
          · rfl
  let E_set : Finset ℝ :=
    (Finset.univ.image hX2_herm.eigenvalues) ∪ (Finset.univ.image (fun a => hX.eigenvalues a ^ 2))
  let P : Polynomial ℝ := Lagrange.interpolate E_set id Real.log
  have hP : ∀ x ∈ E_set, Polynomial.eval x P = Real.log x := fun x hx =>
    Lagrange.eval_interpolate_at_node Real.log (Set.injOn_id _) hx
  have haeval : ∀ (V : Matrix n n ℂ) (_hV1 : V * Vᴴ = 1) (_hV2 : Vᴴ * V = 1) (ev : n → ℝ),
      Polynomial.aeval (V * Matrix.diagonal (fun a => (ev a : ℂ)) * Vᴴ) (P.map (algebraMap ℝ ℂ)) =
        V * Matrix.diagonal (fun a => ((Polynomial.eval (ev a) P : ℝ) : ℂ)) * Vᴴ := by
    intro V hV1 hV2 ev
    have hpow : ∀ k : ℕ, (V * Matrix.diagonal (fun a => (ev a : ℂ)) * Vᴴ) ^ k =
        V * Matrix.diagonal (fun a => (ev a : ℂ) ^ k) * Vᴴ := fun k => by
      induction k with
      | zero => simp [hV1]
      | succ k ih =>
        rw [pow_succ, ih]
        let Dk : Matrix n n ℂ := Matrix.diagonal (fun a => (ev a : ℂ) ^ k)
        let D1 : Matrix n n ℂ := Matrix.diagonal (fun a => (ev a : ℂ))
        change (V * Dk * Vᴴ) * (V * D1 * Vᴴ) = _
        calc (V * Dk * Vᴴ) * (V * D1 * Vᴴ) = V * (Dk * (Vᴴ * V) * D1) * Vᴴ := by simp only [Matrix.mul_assoc]
          _ = V * (Dk * D1) * Vᴴ := by rw [hV2, Matrix.mul_one]
          _ = V * Matrix.diagonal (fun a => (ev a : ℂ) ^ (k + 1)) * Vᴴ := by
              dsimp only [Dk, D1]; rw [Matrix.diagonal_mul_diagonal]; rfl
    have hgen : ∀ Q : Polynomial ℝ,
        Polynomial.aeval (V * Matrix.diagonal (fun a => (ev a : ℂ)) * Vᴴ) (Q.map (algebraMap ℝ ℂ)) =
          V * Matrix.diagonal (fun a => ((Polynomial.eval (ev a) Q : ℝ) : ℂ)) * Vᴴ := fun Q => by
      induction Q using Polynomial.induction_on' with
      | add p q ihp ihq =>
        simp only [Polynomial.map_add, map_add, ihp, ihq]
        rw [← Matrix.add_mul, ← Matrix.mul_add]
        congr 1; congr 1; ext a b
        simp only [Matrix.add_apply, Matrix.diagonal, Matrix.of_apply, Polynomial.eval_add, Complex.ofReal_add]
        split_ifs <;> simp
      | monomial k c =>
        rw [Polynomial.map_monomial, Polynomial.aeval_monomial, hpow k,
          ← Algebra.smul_def, ← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 1; congr 1; ext a b
        simp only [Matrix.smul_apply, Matrix.diagonal, Matrix.of_apply, smul_eq_mul,
          Polynomial.eval_monomial, Complex.ofReal_mul, Complex.ofReal_pow, Complex.coe_algebraMap]
        split_ifs <;> simp
    exact hgen P
  have hlogX2_diag : matLog (X * X) = W * Matrix.diagonal (fun a => ((Real.log (hX.eigenvalues a ^ 2) : ℝ) : ℂ)) * Wᴴ := by
    have hspec2 : X * X = (hX2_herm.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun a => (hX2_herm.eigenvalues a : ℂ)) *
        (hX2_herm.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
      simpa [Function.comp_def, Matrix.star_eq_conjTranspose] using hX2_herm.spectral_theorem
    have hpoly : matLog (X * X) = Polynomial.aeval (X * X) (P.map (algebraMap ℝ ℂ)) := by
      unfold matLog; rw [cfc_eq_spectral_poly hX2_herm]
      conv_rhs => rw [hspec2]
      rw [haeval _ (Matrix.mem_unitaryGroup_iff.mp hX2_herm.eigenvectorUnitary.property)
        (Matrix.mem_unitaryGroup_iff'.mp hX2_herm.eigenvectorUnitary.property)]
      congr 1; congr 1; ext a b; simp only [Matrix.diagonal, Matrix.of_apply]
      split_ifs with hab
      · subst hab
        exact congr_arg Complex.ofReal
          (hP _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))).symm
      · rfl
    rw [hpoly, hX2_diag, haeval W hW1 hW2]
    congr 1; congr 1; ext a b; simp only [Matrix.diagonal, Matrix.of_apply]
    split_ifs with hab
    · subst hab
      exact congr_arg Complex.ofReal
        (hP _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))))
    · rfl
  let DL : Matrix n n ℂ := Matrix.diagonal (fun a => ((Real.log (hX.eigenvalues a ^ 2) : ℝ) : ℂ))
  let DX : Matrix n n ℂ := Matrix.diagonal (fun a => (hX.eigenvalues a : ℂ))
  have h1 : matLog (X * X) * X = (W * DL * Wᴴ) * (W * DX * Wᴴ) := by rw [hlogX2_diag]; exact congr_arg _ hXspec
  have h2 : X * matLog (X * X) = (W * DX * Wᴴ) * (W * DL * Wᴴ) := by rw [hlogX2_diag]; exact congr_arg (· * _) hXspec
  rw [h1, h2]
  calc (W * DL * Wᴴ) * (W * DX * Wᴴ) = W * (DL * (Wᴴ * W) * DX) * Wᴴ := by simp only [Matrix.mul_assoc]
    _ = W * (DL * DX) * Wᴴ := by rw [hW2, Matrix.mul_one]
    _ = W * (DX * DL) * Wᴴ := by
        dsimp only [DL, DX]; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 1; congr 1; ext a b; simp only [Matrix.diagonal, Matrix.of_apply]; split_ifs <;> ring
    _ = W * (DX * (Wᴴ * W) * DL) * Wᴴ := by rw [hW2, Matrix.mul_one]
    _ = (W * DX * Wᴴ) * (W * DL * Wᴴ) := by simp only [Matrix.mul_assoc]

private lemma bellProj_conjTranspose_l51 {d q : ℕ} {Λ : Finset (Site d)} {i : Site d} (hi : i ∈ Λ)
    (M : Op d q Λ) : bellProj i Mᴴ = (bellProj i M)ᴴ := by
  have hi_sub : ({i} : Finset (Site d)) ⊆ Λ := Finset.singleton_subset_iff.mpr hi
  let c : ℂ := ((4 : ℂ) ^ (q * ({i} : Finset (Site d)).card))⁻¹
  let S₁ : Op d q Λ := ∑ w : ({i} : Finset (Site d)) → Fin (4 ^ q), pauliWordOp hi_sub w * Mᴴ * pauliWordOp hi_sub w
  let S₂ : Op d q Λ := ∑ w : ({i} : Finset (Site d)) → Fin (4 ^ q), pauliWordOp hi_sub w * M * pauliWordOp hi_sub w
  have h1 : bellProj i Mᴴ = c • S₁ := (twirlOp_eq_avg_pauliWord hi_sub Mᴴ).symm
  have h2 : bellProj i M = c • S₂ := (twirlOp_eq_avg_pauliWord hi_sub M).symm
  have hstar : star c = c := by dsimp only [c]; simp
  rw [h1, h2, Matrix.conjTranspose_smul, hstar]
  congr 1
  dsimp only [S₁, S₂]; rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw := (pauliWordOp_isHermitian hi_sub w).eq
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hw, Matrix.mul_assoc]

lemma hsNorm_Q_grad_le_l51 {d q : ℕ} {Λ : Finset (Site d)}
    {D : Op d q Λ} (hD : D.IsHermitian) {U Uinv : SuperOp d q Λ}
    (hUh : PreservesHermitian U) (hUinvh : PreservesHermitian Uinv)
    {i : Site d} (hi : i ∈ Λ) {X : Op d q Λ} (hX : X.IsHermitian)
    (hPX : transportedP U Uinv i X = X) :
    let σ := gibbsState D
    let G := matLog (X * X) * X + ((1 / 2 : ℂ)) • ((-matLog σ) * X + X * (-matLog σ))
    hsNorm (transportedQ U Uinv i G) ≤ hsNorm (transportedQ U Uinv i ((matLog (X * X) + D) * X)) := by
  intro σ G
  have hQX : transportedQ U Uinv i X = 0 := by simp [transportedQ, LinearMap.sub_apply, hPX]
  obtain ⟨_, _, _, hlogσ⟩ := gibbsState_posDef_and_log hD
  let logZ : ℂ := ((Real.log (matExp (-D)).trace.re : ℝ) : ℂ)
  have hneg_logσ : -matLog σ = D + logZ • (1 : Op d q Λ) := by
    dsimp only [σ, logZ]; rw [hlogσ]; abel
  have hX2_herm : (X * X).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hX.eq]
  have hlogX2_comm : matLog (X * X) * X = X * matLog (X * X) := matLog_mul_self_comm_l51 hX
  let L : Op d q Λ := (matLog (X * X) + D) * X
  have hLh : Lᴴ = X * matLog (X * X) + X * D := by
    dsimp only [L]
    have hlog_h : (matLog (X * X))ᴴ = matLog (X * X) := (cfc_isHermitian_poly hX2_herm _).eq
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, hX.eq, hlog_h, hD.eq, Matrix.mul_add]
  have hG_eq : G = ((1 / 2 : ℂ)) • (L + Lᴴ) + logZ • X := by
    dsimp only [G]; rw [hneg_logσ, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hLh, ← hlogX2_comm]
    dsimp only [L]; rw [Matrix.add_mul]
    ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hQ_adj : ∀ M : Op d q Λ, transportedQ U Uinv i Mᴴ = (transportedQ U Uinv i M)ᴴ := fun M => by
    simp only [transportedQ, LinearMap.sub_apply, LinearMap.id_apply, transportedP, LinearMap.comp_apply,
      Matrix.conjTranspose_sub, hUinvh M, bellProj_conjTranspose_l51 hi]
    rw [hUh (bellProj i (Uinv M))]
  rw [hG_eq, map_add, map_smul, map_smul, map_add, hQX, smul_zero, add_zero, hQ_adj L,
    hsNorm_smul_l51]
  have hnorm_half : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hnorm_half]
  have htri := hsNorm_add_le_l51 (transportedQ U Uinv i L) (transportedQ U Uinv i L)ᴴ
  rw [hsNorm_conjTranspose_l51] at htri
  linarith only [htri]

lemma inducedHam_split_loc_ext_l51 {d q r₀ : ℕ} {J : ℝ}
    (I : Interaction d q r₀ J) (Λ B : Finset (Site d)) (_hB : B ⊆ Λ) :
    ∃ (D_loc : Op d q Λ) (D_ext₀ : Op d q (Λ \ B)),
      inducedHam I Λ = D_loc + embedOp Finset.sdiff_subset D_ext₀ ∧
      opNorm D_loc ≤ (B.card : ℝ) * J ∧
      opNorm (embedOp Finset.sdiff_subset D_ext₀) ≤ (Λ.card : ℝ) * J := by
  let S_loc : Finset (Finset (Site d)) := Λ.powerset.filter (fun Z => ¬ Disjoint Z B)
  let S_ext : Finset (Finset (Site d)) := (Λ \ B).powerset
  let D_loc : Op d q Λ := ∑ Z ∈ S_loc.attach,
    embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1)
  let D_ext₀ : Op d q (Λ \ B) := inducedHam I (Λ \ B)
  refine ⟨D_loc, D_ext₀, ?_, ?_, ?_⟩
  · have hsdiff_sub : Λ \ B ⊆ Λ := Finset.sdiff_subset
    have hemb_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Op d q (Λ \ B)),
        embedOp hsdiff_sub (∑ i ∈ s, f i) = ∑ i ∈ s, embedOp hsdiff_sub (f i) := fun s f => by
      ext a b; simp only [embedOp, Matrix.of_apply, Matrix.sum_apply]; split_ifs <;> simp
    let fZ (Z : Finset (Site d)) : Op d q Λ :=
      if h : Z ∈ Λ.powerset then embedOp (Finset.mem_powerset.mp h) (I.term Z) else 0
    have hD_fZ : inducedHam I Λ = ∑ Z ∈ Λ.powerset, fZ Z := by
      unfold inducedHam; rw [← Finset.sum_attach (s := Λ.powerset) (f := fZ)]
      refine Finset.sum_congr rfl fun Z _ => by simp only [fZ, Z.2, ↓reduceDIte]
    have hloc_fZ : D_loc = ∑ Z ∈ S_loc, fZ Z := by
      dsimp only [D_loc]; rw [← Finset.sum_attach (s := S_loc) (f := fZ)]
      refine Finset.sum_congr rfl fun Z _ => by simp only [fZ, (Finset.mem_filter.mp Z.2).1, ↓reduceDIte]
    have hext_fZ : embedOp hsdiff_sub D_ext₀ = ∑ Z ∈ S_ext, fZ Z := by
      dsimp only [D_ext₀, S_ext]; unfold inducedHam
      rw [hemb_sum, ← Finset.sum_attach (s := (Λ \ B).powerset) (f := fZ)]
      refine Finset.sum_congr rfl fun Z _ => ?_
      have hZsub : Z.1 ⊆ Λ := (Finset.mem_powerset.mp Z.2).trans hsdiff_sub
      simp only [fZ, Finset.mem_powerset.mpr hZsub, ↓reduceDIte]
      exact embedOp_trans_21 (Finset.mem_powerset.mp Z.2) hsdiff_sub (I.term Z.1)
    have hpart : S_ext = Λ.powerset.filter (fun Z => Disjoint Z B) := by
      ext Z; simp only [S_ext, Finset.mem_powerset, Finset.mem_filter, Finset.subset_sdiff]
    rw [hD_fZ, hloc_fZ, hext_fZ, hpart, add_comm]
    exact (Finset.sum_filter_add_sum_filter_not Λ.powerset (fun Z => Disjoint Z B) fZ).symm
  · refine (norm_sum_le _ _).trans ?_
    have h1 : ∑ Z ∈ S_loc.attach,
          ‖embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1)‖ ≤
        ∑ Z ∈ S_loc, opNorm (I.term Z) := by
      rw [← Finset.sum_attach (s := S_loc)]
      exact Finset.sum_le_sum fun Z _ => opNorm_embedOp_le_21 _ _
    refine h1.trans ?_
    have h2 : ∑ Z ∈ S_loc, opNorm (I.term Z) ≤
        ∑ Z ∈ S_loc, ∑ z ∈ B, if z ∈ Z then opNorm (I.term Z) else 0 := by
      refine Finset.sum_le_sum fun Z hZ => ?_
      obtain ⟨z, hzZ, hzB⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hZ).2
      have hle := Finset.single_le_sum (f := fun z => if z ∈ Z then opNorm (I.term Z) else 0)
        (fun z _ => by split_ifs <;> [exact norm_nonneg _; exact le_rfl]) hzB
      simpa [hzZ] using hle
    refine h2.trans ?_
    rw [Finset.sum_comm]
    calc ∑ z ∈ B, ∑ Z ∈ S_loc, (if z ∈ Z then opNorm (I.term Z) else 0)
        ≤ ∑ z ∈ B, ∑ Z ∈ Λ.powerset, (if z ∈ Z then opNorm (I.term Z) else 0) :=
          Finset.sum_le_sum fun z _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => by split_ifs <;> [exact norm_nonneg _; exact le_rfl]
      _ = ∑ z ∈ B, ∑ Z ∈ Λ.powerset.filter (fun Z => z ∈ Z), opNorm (I.term Z) :=
          Finset.sum_congr rfl fun z _ => (Finset.sum_filter _ _).symm
      _ ≤ ∑ _z ∈ B, J := Finset.sum_le_sum fun z _ => I.strength_bound Λ z
      _ = (B.card : ℝ) * J := by simp [nsmul_eq_mul]
  · refine (opNorm_embedOp_le_21 Finset.sdiff_subset D_ext₀).trans ?_
    dsimp only [D_ext₀]; unfold inducedHam
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∑ Z ∈ (Λ \ B).powerset.attach, ‖embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1)‖ ≤
        ∑ Z ∈ (Λ \ B).powerset, opNorm (I.term Z) := by
      rw [← Finset.sum_attach (s := (Λ \ B).powerset)]
      exact Finset.sum_le_sum fun Z _ => opNorm_embedOp_le_21 _ _
    refine h1.trans ?_
    have h2 : ∑ Z ∈ (Λ \ B).powerset, opNorm (I.term Z) ≤
        ∑ Z ∈ Λ.powerset, ∑ z ∈ Λ, if z ∈ Z then opNorm (I.term Z) else 0 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.powerset_mono.mpr Finset.sdiff_subset)
        fun _ _ _ => norm_nonneg _).trans (Finset.sum_le_sum fun Z hZ => ?_)
      by_cases hne : Z.Nonempty
      · obtain ⟨z, hzZ⟩ := hne
        have hzΛ : z ∈ Λ := Finset.mem_powerset.mp hZ hzZ
        have hle := Finset.single_le_sum (f := fun z => if z ∈ Z then opNorm (I.term Z) else 0)
          (fun z _ => by split_ifs <;> [exact norm_nonneg _; exact le_rfl]) hzΛ
        change opNorm (I.term Z) ≤ _
        simpa [hzZ] using hle
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        change opNorm (I.term ∅) ≤ _
        rw [I.term_empty, show opNorm (0 : Op d q ∅) = 0 from norm_zero]
        exact Finset.sum_nonneg fun z _ => by simp only [Finset.notMem_empty, ↓reduceIte, le_rfl]
    refine h2.trans ?_
    rw [Finset.sum_comm]
    calc ∑ z ∈ Λ, ∑ Z ∈ Λ.powerset, (if z ∈ Z then opNorm (I.term Z) else 0)
        = ∑ z ∈ Λ, ∑ Z ∈ Λ.powerset.filter (fun Z => z ∈ Z), opNorm (I.term Z) :=
          Finset.sum_congr rfl fun z _ => (Finset.sum_filter _ _).symm
      _ ≤ ∑ _z ∈ Λ, J := Finset.sum_le_sum fun z _ => I.strength_bound Λ z
      _ = (Λ.card : ℝ) * J := by simp [nsmul_eq_mul]

lemma isAdmissibleBPlus_interactionClosure_l51 {d q r₀ : ℕ} {J : ℝ}
    (I : Interaction d q r₀ J) (Λ B : Finset (Site d)) (hB : B ⊆ Λ) :
    IsAdmissibleBPlus I Λ B (interactionClosure Λ B r₀) := by
  refine ⟨?_, Finset.filter_subset _ _, Finset.Subset.rfl, ?_⟩
  · intro x hx
    exact Finset.mem_filter.mpr ⟨hB hx, x, hx, by simp [l1Dist]⟩
  · intro Z hZ hnd hnz x hxZ
    obtain ⟨w, hwZ, hwB⟩ := Finset.not_disjoint_iff.mp hnd
    have hdiam : diam Z ≤ r₀ := not_lt.mp fun hlt => hnz (I.term_range Z hlt)
    have hmem : (w, x) ∈ Z ×ˢ Z := Finset.mem_product.mpr ⟨hwZ, hxZ⟩
    have hwx : l1Dist w x ≤ r₀ :=
      (Finset.le_sup (f := fun p : Site d × Site d => l1Dist p.1 p.2) hmem).trans hdiam
    exact Finset.mem_filter.mpr ⟨hZ hxZ, w, hwB, hwx⟩

lemma twirlOp_eq_embedOp_sdiff_l51 {d q : ℕ} {Λ : Finset (Site d)}
    (B : Finset (Site d)) (M : Op d q Λ) :
    ∃ M₀ : Op d q (Λ \ B), twirlOp B M = embedOp Finset.sdiff_subset M₀ :=
  ⟨((2 : ℂ) ^ (q * (Λ ∩ B).card))⁻¹ • partialTrace (X := Λ \ B) M, by
    unfold twirlOp; ext a b; simp only [embedOp, Matrix.smul_apply, Matrix.of_apply]; split_ifs <;> simp⟩

lemma twirlOp_one_l51 {d q : ℕ} {Λ B : Finset (Site d)} (hB : B ⊆ Λ) :
    twirlOp B (1 : Op d q Λ) = (1 : Op d q Λ) := by
  rw [(twirlOp_eq_avg_pauliWord hB (1 : Op d q Λ)).symm]
  have hterm : ∀ w : B → Fin (4 ^ q), pauliWordOp hB w * (1 : Op d q Λ) * pauliWordOp hB w = 1 := fun w => by
    rw [Matrix.mul_one, pauliWordOp_mul_self hB w]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, ← pow_mul]
  push_cast; rw [inv_mul_cancel₀ (by positivity), one_smul]

lemma twirlOp_opNorm_le_l51 {d q : ℕ} {Λ B : Finset (Site d)} (hB : B ⊆ Λ) (M : Op d q Λ) :
    opNorm (twirlOp B M) ≤ opNorm M := by
  rw [(twirlOp_eq_avg_pauliWord hB M).symm]
  unfold opNorm
  have hcast : ((4 : ℂ) ^ (q * B.card))⁻¹ = ((((4 : ℝ) ^ (q * B.card))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  have hterm : ∀ w : B → Fin (4 ^ q), ‖pauliWordOp hB w * M * pauliWordOp hB w‖ ≤ ‖M‖ := fun w => by
    have hunit := pauliWordOp_isUnitary hB w
    have hop : ‖pauliWordOp hB w‖ ≤ 1 := by
      have h1 := opNorm_unitary_mul_21 hunit (1 : Op d q Λ)
      rw [Matrix.mul_one] at h1; change opNorm _ ≤ 1; rw [h1]
      unfold opNorm; rw [Matrix.l2_opNorm_def]
      exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => by simp
    calc ‖pauliWordOp hB w * M * pauliWordOp hB w‖
        ≤ ‖pauliWordOp hB w * M‖ * ‖pauliWordOp hB w‖ := norm_mul_le _ _
      _ ≤ ‖pauliWordOp hB w * M‖ := mul_le_of_le_one_right (norm_nonneg _) hop
      _ ≤ ‖pauliWordOp hB w‖ * ‖M‖ := norm_mul_le _ _
      _ ≤ ‖M‖ := mul_le_of_le_one_left (norm_nonneg _) hop
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hterm w) (by positivity)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  rw [← pow_mul]; push_cast; rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

lemma twirlOp_hsNorm_le_l51 {d q : ℕ} {Λ B : Finset (Site d)} (hB : B ⊆ Λ) (M : Op d q Λ) :
    hsNorm (twirlOp B M) ≤ hsNorm M := by
  rw [(twirlOp_eq_avg_pauliWord hB M).symm]
  have hcast : ((4 : ℂ) ^ (q * B.card))⁻¹ = ((((4 : ℝ) ^ (q * B.card))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, hsNorm_smul_l51, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (hsNorm_sum_le_l51 _ _) (by positivity)).trans ?_
  have hterm : ∀ w : B → Fin (4 ^ q), hsNorm (pauliWordOp hB w * M * pauliWordOp hB w) ≤ hsNorm M := fun w => by
    have hunit := pauliWordOp_isUnitary hB w
    have hop : opNorm (pauliWordOp hB w) ≤ 1 := by
      have h1 := opNorm_unitary_mul_21 hunit (1 : Op d q Λ)
      rw [Matrix.mul_one] at h1; rw [h1]
      unfold opNorm; rw [Matrix.l2_opNorm_def]
      exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => by simp
    calc hsNorm (pauliWordOp hB w * M * pauliWordOp hB w)
        ≤ hsNorm (pauliWordOp hB w * M) * opNorm (pauliWordOp hB w) := hsNorm_mul_le_hsNorm_mul_opNorm_21 _ _
      _ ≤ hsNorm (pauliWordOp hB w * M) := mul_le_of_le_one_right (hsNorm_nonneg_21 _) hop
      _ ≤ opNorm (pauliWordOp hB w) * hsNorm M := hsNorm_mul_le_opNorm_mul_hsNorm_21 _ _
      _ ≤ hsNorm M := mul_le_of_le_one_left (hsNorm_nonneg_21 _) hop
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hterm w) (by positivity)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  rw [← pow_mul]; push_cast; rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

lemma twirlOp_mono_l51 {d q : ℕ} {Λ B : Finset (Site d)} (hB : B ⊆ Λ)
    {A₁ A₂ : Op d q Λ} (hle : A₁ ≤ A₂) : twirlOp B A₁ ≤ twirlOp B A₂ := by
  rw [Matrix.le_iff] at hle ⊢
  have hsub : twirlOp B A₂ - twirlOp B A₁ = twirlOp B (A₂ - A₁) :=
    (map_sub (twirlOpLin B) A₂ A₁).symm
  rw [hsub]; exact twirlOp_posSemidef hB hle

lemma twirlOp_idemp_l51 {d q : ℕ} {Λ A B : Finset (Site d)}
    (hA : A ⊆ Λ) (hB : B ⊆ Λ) (hAB : A ⊆ B) (M : Op d q Λ) :
    twirlOp A (twirlOp B M) = twirlOp B M := by
  rw [(twirlOp_eq_avg_pauliWord hA (twirlOp B M)).symm]
  have hcomm_w : ∀ w : A → Fin (4 ^ q),
      pauliWordOp hA w * twirlOp B M * pauliWordOp hA w = twirlOp B M := fun w => by
    let wB : B → Fin (4 ^ q) := fun y => if hy : y.1 ∈ A then w ⟨y.1, hy⟩ else 0
    have hw_eq : pauliWordOp hA w = pauliWordOp hB wB := by
      have h1 := pauliWordOp_supported_Bplus hA hAB hB w
      have h2 : pauliWordOp hB wB = embedOp hB (pauliWordOp hAB w) := by
        ext a b; simp only [pauliWordOp, embedOp, Matrix.of_apply]
        by_cases hB_eq : ∀ i : Λ, i.1 ∉ B → a i = b i
        · rw [ite_eq_left_iff.mpr (fun hn => absurd hB_eq hn),
            ite_eq_left_iff.mpr (fun hn => absurd hB_eq hn)]
          by_cases hA_eq : ∀ i : B, i.1 ∉ A → a ⟨i.1, hB i.2⟩ = b ⟨i.1, hB i.2⟩
          · rw [ite_eq_left_iff.mpr (fun hn => absurd hA_eq hn)]
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun y : B => y.1 ∈ A)]
            have hnot : (∏ y ∈ Finset.univ.filter (fun y : B => ¬ y.1 ∈ A),
                pauliQ q (wB y) (a ⟨y.1, hB y.2⟩) (b ⟨y.1, hB y.2⟩)) = 1 := by
              refine Finset.prod_eq_one fun y hy => ?_
              have hyA : y.1 ∉ A := (Finset.mem_filter.mp hy).2
              have hab : a ⟨y.1, hB y.2⟩ = b ⟨y.1, hB y.2⟩ := hA_eq y hyA
              have hp0 : ∀ c : Fin (2 ^ q), pauliQ q 0 c c = 1 := fun c => by
                have h := congr_fun (congr_fun (pauliWordOp_zero (d := d) (q := q)
                  (Λ := ({y.1} : Finset (Site d))) (B := ({y.1} : Finset (Site d)))
                  Finset.Subset.rfl) (fun _ => c)) (fun _ => c)
                simp only [pauliWordOp, Matrix.of_apply, Matrix.one_apply, ↓reduceIte, imp_true_iff] at h
                simpa using h
              simp only [wB, hyA, ↓reduceDIte, hab]; exact hp0 _
            rw [hnot, mul_one]
            refine Finset.prod_bij (fun (y : B) (hy : y ∈ Finset.univ.filter (fun y : B => y.1 ∈ A)) =>
                (⟨y.1, (Finset.mem_filter.mp hy).2⟩ : A))
              (fun _ _ => Finset.mem_univ _)
              (fun y₁ _ y₂ _ h => Subtype.ext (congr_arg (Subtype.val : A → Site d) h))
              (fun (z : A) _ => ⟨⟨z.1, hAB z.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩, rfl⟩)
              fun y hy => by have hyA : y.1 ∈ A := (Finset.mem_filter.mp hy).2; simp only [wB, hyA, ↓reduceDIte]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hA_eq)]
            push Not at hA_eq; rcases hA_eq with ⟨y, hyA, hne⟩
            refine Finset.prod_eq_zero (Finset.mem_univ y) ?_
            have hp0 : ∀ c₁ c₂ : Fin (2 ^ q), c₁ ≠ c₂ → pauliQ q 0 c₁ c₂ = 0 := fun c₁ c₂ hne' => by
              have h := congr_fun (congr_fun (pauliWordOp_zero (d := d) (q := q)
                (Λ := ({y.1} : Finset (Site d))) (B := ({y.1} : Finset (Site d)))
                Finset.Subset.rfl) (fun _ => c₁)) (fun _ => c₂)
              have hne_fn : (fun _ : ({y.1} : Finset (Site d)) => c₁) ≠ (fun _ => c₂) := fun heq =>
                hne' (congr_fun heq ⟨y.1, Finset.mem_singleton_self _⟩)
              simp only [pauliWordOp, Matrix.of_apply, Matrix.one_apply, hne_fn, ↓reduceIte] at h
              have htriv : ∀ i : ({y.1} : Finset (Site d)), i.1 ∉ ({y.1} : Finset (Site d)) → c₁ = c₂ :=
                fun i hi => absurd i.2 hi
              rw [ite_eq_left_iff.mpr (fun hn => absurd htriv hn)] at h
              simpa using h
            simp only [wB, hyA, ↓reduceDIte]; exact hp0 _ _ hne
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hB_eq),
            ite_eq_right_iff.mpr (fun h => absurd h hB_eq)]
      rw [h1, ← h2]
    rw [hw_eq, twirlOp_comm_pauliWord hB wB M, Matrix.mul_assoc, pauliWordOp_mul_self hB wB, Matrix.mul_one]
  simp_rw [hcomm_w]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, ← pow_mul]
  push_cast; rw [inv_mul_cancel₀ (by positivity), one_smul]

lemma matLog_twirlOp_eq_embedOp_sdiff_l51 {d q : ℕ} {Λ B : Finset (Site d)} (hB : B ⊆ Λ)
    {t : Op d q Λ} (hTt_h : (twirlOp B t).IsHermitian) :
    ∃ M₀ : Op d q (Λ \ B), matLog (twirlOp B t) = embedOp Finset.sdiff_subset M₀ := by
  have htw : twirlOp B (matLog (twirlOp B t)) = matLog (twirlOp B t) := by
    let M := twirlOp B t
    let E_set : Finset ℝ := Finset.univ.image hTt_h.eigenvalues
    let P : Polynomial ℝ := Lagrange.interpolate E_set id Real.log
    have hP : ∀ x ∈ E_set, Polynomial.eval x P = Real.log x := fun x hx =>
      Lagrange.eval_interpolate_at_node Real.log (Set.injOn_id _) hx
    have hlogM_poly : matLog M = Polynomial.aeval M (P.map (algebraMap ℝ ℂ)) := by
      let W : Op d q Λ := hTt_h.eigenvectorUnitary
      have hW1 : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hTt_h.eigenvectorUnitary.property
      have hW2 : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hTt_h.eigenvectorUnitary.property
      have hMspec : M = W * Matrix.diagonal (fun a => (hTt_h.eigenvalues a : ℂ)) * Wᴴ := by
        simpa [W, Function.comp_def, Matrix.star_eq_conjTranspose] using hTt_h.spectral_theorem
      have hpow : ∀ k : ℕ, M ^ k = W * Matrix.diagonal (fun a => (hTt_h.eigenvalues a : ℂ) ^ k) * Wᴴ := fun k => by
        induction k with
        | zero => simp [hW1]
        | succ k ih =>
          rw [pow_succ, ih]; conv_lhs => arg 2; rw [hMspec]
          let Dk : Op d q Λ := Matrix.diagonal (fun a => (hTt_h.eigenvalues a : ℂ) ^ k)
          let D1 : Op d q Λ := Matrix.diagonal (fun a => (hTt_h.eigenvalues a : ℂ))
          change (W * Dk * Wᴴ) * (W * D1 * Wᴴ) = _
          calc (W * Dk * Wᴴ) * (W * D1 * Wᴴ) = W * (Dk * (Wᴴ * W) * D1) * Wᴴ := by simp only [Matrix.mul_assoc]
            _ = W * (Dk * D1) * Wᴴ := by rw [hW2, Matrix.mul_one]
            _ = W * Matrix.diagonal (fun a => (hTt_h.eigenvalues a : ℂ) ^ (k + 1)) * Wᴴ := by
                dsimp only [Dk, D1]; rw [Matrix.diagonal_mul_diagonal]; rfl
      have hgen : ∀ Q : Polynomial ℝ, Polynomial.aeval M (Q.map (algebraMap ℝ ℂ)) =
          W * Matrix.diagonal (fun a => ((Polynomial.eval (hTt_h.eigenvalues a) Q : ℝ) : ℂ)) * Wᴴ := fun Q => by
        induction Q using Polynomial.induction_on' with
        | add p q ihp ihq =>
          simp only [Polynomial.map_add, map_add, ihp, ihq]
          rw [← Matrix.add_mul, ← Matrix.mul_add]
          congr 1; congr 1; ext a b
          simp only [Matrix.add_apply, Matrix.diagonal, Matrix.of_apply, Polynomial.eval_add, Complex.ofReal_add]
          split_ifs <;> simp
        | monomial k c =>
          rw [Polynomial.map_monomial, Polynomial.aeval_monomial, hpow k,
            ← Algebra.smul_def, ← Matrix.smul_mul, ← Matrix.mul_smul]
          congr 1; congr 1; ext a b
          simp only [Matrix.smul_apply, Matrix.diagonal, Matrix.of_apply, smul_eq_mul,
            Polynomial.eval_monomial, Complex.ofReal_mul, Complex.ofReal_pow, Complex.coe_algebraMap]
          split_ifs <;> simp
      unfold matLog; rw [cfc_eq_spectral_poly hTt_h, hgen P]
      congr 1; congr 1; ext a b; simp only [Matrix.diagonal, Matrix.of_apply]
      split_ifs with hab
      · subst hab; exact congr_arg Complex.ofReal (hP _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))).symm
      · rfl
    have hcomm_w : ∀ w : B → Fin (4 ^ q), pauliWordOp hB w * matLog M * pauliWordOp hB w = matLog M := fun w => by
      have hU : pauliWordOp hB w * M * pauliWordOp hB w = M := by
        rw [twirlOp_comm_pauliWord hB w t, Matrix.mul_assoc, pauliWordOp_mul_self hB w, Matrix.mul_one]
      let conjAlg : Op d q Λ →ₐ[ℂ] Op d q Λ :=
        { toFun := fun A => pauliWordOp hB w * A * pauliWordOp hB w
          map_one' := by rw [Matrix.mul_one, pauliWordOp_mul_self hB w]
          map_mul' := fun A₁ A₂ => by
            calc pauliWordOp hB w * (A₁ * A₂) * pauliWordOp hB w
                = pauliWordOp hB w * A₁ * (pauliWordOp hB w * pauliWordOp hB w) * A₂ * pauliWordOp hB w := by
                    rw [pauliWordOp_mul_self hB w, Matrix.mul_one]; simp only [Matrix.mul_assoc]
              _ = (pauliWordOp hB w * A₁ * pauliWordOp hB w) * (pauliWordOp hB w * A₂ * pauliWordOp hB w) := by
                    simp only [Matrix.mul_assoc]
          map_zero' := by simp
          map_add' := fun A₁ A₂ => by simp only [Matrix.mul_add, Matrix.add_mul]
          commutes' := fun c => by
            simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_one, pauliWordOp_mul_self hB w] }
      change conjAlg (matLog M) = matLog M
      rw [hlogM_poly, ← Polynomial.aeval_algHom_apply conjAlg M (P.map (algebraMap ℝ ℂ)),
        show conjAlg M = M from hU]
    rw [(twirlOp_eq_avg_pauliWord hB (matLog M)).symm]
    simp_rw [hcomm_w]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul, ← pow_mul]
    push_cast; rw [inv_mul_cancel₀ (by positivity), one_smul]
  obtain ⟨M₀, hM₀⟩ := twirlOp_eq_embedOp_sdiff_l51 B (matLog (twirlOp B t))
  exact ⟨M₀, by rw [← htw, hM₀]⟩

lemma bellProj_supported_l51 {d q : ℕ} {Λ : Finset (Site d)} {i : Site d} (hi : i ∈ Λ) :
    SuperOpSupportedIn ({i} : Finset (Site d)) (Finset.singleton_subset_iff.mpr hi)
      (bellProj (d := d) (q := q) (Λ := Λ) i) := by
  have hi_sub : ({i} : Finset (Site d)) ⊆ Λ := Finset.singleton_subset_iff.mpr hi
  refine ⟨twirlOpLin ({i} : Finset (Site d)), fun A B => ?_⟩
  change twirlOp ({i} : Finset (Site d)) (embedOp hi_sub A * embedOp Finset.sdiff_subset B) =
    embedOp hi_sub (twirlOp ({i} : Finset (Site d)) A) * embedOp Finset.sdiff_subset B
  rw [(twirlOp_eq_avg_pauliWord hi_sub _).symm,
    (twirlOp_eq_avg_pauliWord (Finset.Subset.rfl : ({i} : Finset (Site d)) ⊆ {i}) A).symm]
  have hemb_smul : ∀ (c : ℂ) (M : Op d q ({i} : Finset (Site d))),
      embedOp hi_sub (c • M) = c • embedOp hi_sub M := fun c M => by
    ext a b; simp only [embedOp, Matrix.smul_apply, Matrix.of_apply]; split_ifs <;> simp
  have hemb_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Op d q ({i} : Finset (Site d))),
      embedOp hi_sub (∑ x ∈ s, f x) = ∑ x ∈ s, embedOp hi_sub (f x) := fun s f => by
    ext a b; simp only [embedOp, Matrix.sum_apply, Matrix.of_apply]; split_ifs <;> simp
  rw [hemb_smul, hemb_sum, Matrix.smul_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw := pauliWordOp_supported_Bplus hi_sub Finset.Subset.rfl hi_sub w
  have hcomm := embedOp_comm_of_disjoint_21 hi_sub Finset.sdiff_subset disjoint_sdiff_self_right
    (pauliWordOp Finset.Subset.rfl w) B
  rw [hw]
  calc embedOp hi_sub (pauliWordOp Finset.Subset.rfl w) *
        (embedOp hi_sub A * embedOp Finset.sdiff_subset B) *
        embedOp hi_sub (pauliWordOp Finset.Subset.rfl w)
      = (embedOp hi_sub (pauliWordOp Finset.Subset.rfl w) * embedOp hi_sub A) *
        (embedOp Finset.sdiff_subset B * embedOp hi_sub (pauliWordOp Finset.Subset.rfl w)) := by
          simp only [Matrix.mul_assoc]
    _ = (embedOp hi_sub (pauliWordOp Finset.Subset.rfl w) * embedOp hi_sub A *
        embedOp hi_sub (pauliWordOp Finset.Subset.rfl w)) * embedOp Finset.sdiff_subset B := by
          rw [← hcomm]; simp only [Matrix.mul_assoc]
    _ = embedOp hi_sub (pauliWordOp Finset.Subset.rfl w * A * pauliWordOp Finset.Subset.rfl w) *
        embedOp Finset.sdiff_subset B := by
          rw [embedOp_mul_21, embedOp_mul_21]

lemma psd_le_one_of_trace_one_l51 {n : Type} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) (htr : M.trace = 1) :
    M ≤ (1 : Matrix n n ℂ) := by
  rw [Matrix.le_iff]
  have hspec : M = (hM.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (hM.isHermitian.eigenvalues i : ℂ)) *
      (hM.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
    simpa [Function.comp_def, Matrix.star_eq_conjTranspose] using hM.isHermitian.spectral_theorem
  let U : Matrix n n ℂ := hM.isHermitian.eigenvectorUnitary
  have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hM.isHermitian.eigenvectorUnitary.property
  have hsum : ∑ i : n, hM.isHermitian.eigenvalues i = 1 := by
    have h := cfc_trace_re_eq_sum_poly hM.isHermitian (fun x : ℝ => x)
    rw [cfc_id_eq_poly hM.isHermitian, htr, Complex.one_re] at h; exact h.symm
  have heig_le : ∀ i : n, hM.isHermitian.eigenvalues i ≤ 1 := fun i => by
    have h := Finset.single_le_sum (f := hM.isHermitian.eigenvalues)
      (fun j _ => hM.eigenvalues_nonneg j) (Finset.mem_univ i)
    linarith only [h, hsum]
  have hdiff : (1 : Matrix n n ℂ) - M =
      U * Matrix.diagonal (fun i => ((1 - hM.isHermitian.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [← hU1, hspec]
    have h1 : U * Uᴴ = U * (1 : Matrix n n ℂ) * Uᴴ := by rw [Matrix.mul_one]
    rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 1; congr 1; ext i j
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal, Matrix.of_apply, Complex.ofReal_sub,
      Complex.ofReal_one]
    split_ifs <;> simp
  rw [hdiff]
  have hdiag : (Matrix.diagonal (fun i : n => ((1 - hM.isHermitian.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
    refine Matrix.posSemidef_diagonal_iff.mpr fun i => ?_
    exact_mod_cast sub_nonneg.mpr (heig_le i)
  have h := hdiag.mul_mul_conjTranspose_same U
  simpa only [Matrix.mul_assoc] using h

lemma poly_exp_bound_l51 (k : ℕ) {a : ℝ} (ha : 0 < a) {u : ℝ} (hu : 0 ≤ u) :
    (1 + u) ^ k * Real.exp (-a * u) ≤ (2 : ℝ) ^ k * (1 + ((k : ℝ) / a) ^ k) := by
  by_cases hk0 : k = 0
  · subst hk0; simp only [pow_zero, one_mul, Nat.cast_zero, zero_div]
    have h1 : Real.exp (-a * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [ha, hu])
    linarith only [h1]
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
    have hexp_u : (a * u / (k : ℝ)) ^ k ≤ Real.exp (a * u) := by
      have h1 : a * u / (k : ℝ) ≤ Real.exp (a * u / (k : ℝ)) := by
        linarith only [Real.add_one_le_exp (a * u / (k : ℝ))]
      have hpow := pow_le_pow_left₀ (by positivity) h1 k
      rw [← Real.exp_nat_mul] at hpow
      have hcancel : (k : ℝ) * (a * u / (k : ℝ)) = a * u := by field_simp [hk_pos.ne']
      rwa [hcancel] at hpow
    have huk : u ^ k ≤ ((k : ℝ) / a) ^ k * Real.exp (a * u) := by
      have hfac : u ^ k = ((k : ℝ) / a) ^ k * (a * u / (k : ℝ)) ^ k := by
        rw [← mul_pow]; congr 1; field_simp [ha.ne', hk_pos.ne']
      rw [hfac]; exact mul_le_mul_of_nonneg_left hexp_u (by positivity)
    have h1u_k : (1 + u) ^ k ≤ (2 : ℝ) ^ k * (1 + u ^ k) := by
      rcases le_total 1 u with h1u | hu1
      · have hpow := pow_le_pow_left₀ (by positivity) (show 1 + u ≤ 2 * u by linarith only [h1u]) k
        rw [mul_pow] at hpow
        have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
        nlinarith only [hpow, h2nn]
      · have hpow := pow_le_pow_left₀ (by positivity) (show 1 + u ≤ 2 by linarith only [hu1]) k
        have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
        have hunn : 0 ≤ u ^ k := by positivity
        nlinarith only [hpow, h2nn, hunn]
    have h1e : (1 : ℝ) ≤ Real.exp (a * u) := Real.one_le_exp (by positivity)
    have hcomb : (1 + u) ^ k ≤ (2 : ℝ) ^ k * (1 + ((k : ℝ) / a) ^ k) * Real.exp (a * u) := by
      have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
      have hmid : 1 + u ^ k ≤ (1 + ((k : ℝ) / a) ^ k) * Real.exp (a * u) := by nlinarith only [h1e, huk]
      exact h1u_k.trans (by nlinarith only [hmid, h2nn])
    have hmul := mul_le_mul_of_nonneg_right hcomb (Real.exp_pos (-a * u)).le
    have hcancel : Real.exp (a * u) * Real.exp (-a * u) = 1 := by rw [← Real.exp_add]; simp
    calc (1 + u) ^ k * Real.exp (-a * u)
        ≤ (2 : ℝ) ^ k * (1 + ((k : ℝ) / a) ^ k) * Real.exp (a * u) * Real.exp (-a * u) := hmul
      _ = (2 : ℝ) ^ k * (1 + ((k : ℝ) / a) ^ k) * (Real.exp (a * u) * Real.exp (-a * u)) := by ring
      _ = (2 : ℝ) ^ k * (1 + ((k : ℝ) / a) ^ k) := by rw [hcancel, mul_one]

end LocalGradMat

end QuantumThermalization
