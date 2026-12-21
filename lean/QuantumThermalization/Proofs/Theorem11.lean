-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Defs.ExternalInputs
import QuantumThermalization.Core.LocalLogStrip
import QuantumThermalization.Proofs.LatticeCore
import QuantumThermalization.Proofs.SpinAlgebraProps
import QuantumThermalization.Proofs.GibbsBounds
import QuantumThermalization.Proofs.MatrixTraceProps
import QuantumThermalization.Proofs.SitewiseWiring
import QuantumThermalization.Proofs.SuperOpNorms
import QuantumThermalization.Proofs.SuperTwirl
import QuantumThermalization.Proofs.CKGIntegralRep
import QuantumThermalization.Proofs.SemigroupDuhamel
import QuantumThermalization.Proofs.Lemma71
import QuantumThermalization.Proofs.Theorem33

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Theorem 1.1 (Four-way Equivalence and Canonical Purification Preparation)

Proves:
1. `hasUniformTensorL2LSI_to_hasUniformL2LSI` (`m = 1` specialization);
2. `hasUniformL2LSI_to_hasLogTraceMixing` (via `CDL.cdl_lem_2_1_single` + `renyi2_le_of_opNorm_le`);
3. `hasUniformMLSI_to_hasLogTraceMixing` (via `QI.quantum_pinsker` + `relEnt_le_of_opNorm_le`);
4. `hasLogTraceMixing_to_hasExpScreening` (via `evolveHeis_region_cut` on `S = B = nbhd Λ X (dist / 3)`);
5. `hasPolylogPurificationPrep_from_lem_3_2` (disjoint ball-unitary color layers from Lemma 3.2 +
   Picard–Lindelöf unitary ODE);
6. `thm_1_1_equivalence_and_preparation_from_inputs` combining all four equivalences and
   canonical purification preparation from Theorem 7.2 and Lemma 3.2.
-/

@[expose] public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

section OneCopyEquiv

/-- Reindex equivalence between `Op d q Λ` and `TensorOp 1 d q Λ`. -/
private def oneCopyEquiv (d q : ℕ) (Λ : Finset (Site d)) :
    Config d q Λ ≃ TensorConfig 1 d q Λ where
  toFun a _ := a
  invFun f := f 0
  left_inv _ := rfl
  right_inv f := funext fun c => by rw [Subsingleton.elim c 0]

private def oneCopyStarEquiv (d q : ℕ) (Λ : Finset (Site d)) :
    Op d q Λ ≃⋆ₐ[ℂ] TensorOp 1 d q Λ where
  toFun := Matrix.reindex (oneCopyEquiv d q Λ) (oneCopyEquiv d q Λ)
  invFun := Matrix.reindex (oneCopyEquiv d q Λ).symm (oneCopyEquiv d q Λ).symm
  left_inv A := by ext a b; simp [Matrix.reindex_apply]
  right_inv A := by ext a b; simp [Matrix.reindex_apply]
  map_mul' A B := by
    ext a b; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    exact Fintype.sum_equiv (oneCopyEquiv d q Λ) _ _ fun k => by simp
  map_add' A B := by ext a b; simp [Matrix.reindex_apply]
  map_smul' c A := by ext a b; simp [Matrix.reindex_apply]
  map_star' A := by ext a b; simp [Matrix.reindex_apply, Matrix.conjTranspose_apply]

private lemma oneCopy_trace {d q : ℕ} {Λ : Finset (Site d)} (A : Op d q Λ) :
    (oneCopyStarEquiv d q Λ A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag, oneCopyStarEquiv, StarAlgEquiv.coe_mk, Equiv.coe_fn_mk,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv (oneCopyEquiv d q Λ).symm _ _ fun i => by simp

private lemma oneCopy_hsNorm {d q : ℕ} {Λ : Finset (Site d)} (A : Op d q Λ) :
    hsNorm (oneCopyStarEquiv d q Λ A) = hsNorm A := by
  unfold hsNorm
  rw [show (oneCopyStarEquiv d q Λ A)ᴴ = oneCopyStarEquiv d q Λ Aᴴ from (map_star _ A).symm,
    ← map_mul (oneCopyStarEquiv d q Λ), oneCopy_trace]

private lemma oneCopy_embedCopy {d q : ℕ} {Λ : Finset (Site d)} (A : Op d q Λ) :
    embedCopy (0 : Fin 1) A = oneCopyStarEquiv d q Λ A := by
  ext a b
  have hall : ∀ c' : Fin 1, c' ≠ 0 → a c' = b c' := fun c' hc' => absurd (Subsingleton.elim c' 0) hc'
  simp only [embedCopy, Matrix.of_apply, ite_eq_left_iff.mpr (fun h => absurd hall h)]
  rfl

private lemma oneCopy_tensorHam {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ) :
    tensorHam (m := 1) D = oneCopyStarEquiv d q Λ D := by
  unfold tensorHam
  rw [Finset.sum_eq_single (0 : Fin 1)]
  · exact oneCopy_embedCopy D
  · intro c _ hc; exact absurd (Subsingleton.elim c 0) hc
  · intro h; exact absurd (Finset.mem_univ 0) h

private lemma oneCopy_cfc {d q : ℕ} {Λ : Finset (Site d)} {A : Op d q Λ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) :
    cfc f (oneCopyStarEquiv d q Λ A) = oneCopyStarEquiv d q Λ (cfc f A) := by
  let φ := oneCopyStarEquiv d q Λ
  have hφA : (φ A).IsHermitian := by
    rw [Matrix.IsHermitian, show (φ A)ᴴ = φ Aᴴ from (map_star φ A).symm, hA.eq]
  have hpoly_eval : ∀ {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ} (hM : M.IsHermitian)
      (p : Polynomial ℝ), cfc (fun u : ℝ => p.eval u) M = Polynomial.aeval M p := by
    intro n _ _ M hM p
    have hspec : ∀ g : ℝ → ℝ, cfc g M =
        (hM.eigenvectorUnitary : Matrix n n ℂ) *
          Matrix.diagonal (fun i => (g (hM.eigenvalues i) : ℂ)) *
          (hM.eigenvectorUnitary : Matrix n n ℂ)ᴴ := fun g => by
      rw [hM.cfc_eq g]; simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
        Matrix.star_eq_conjTranspose, Function.comp_def]
    have hU : (hM.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hM.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
      Unitary.coe_star_mul_self hM.eigenvectorUnitary
    have hU' : (hM.eigenvectorUnitary : Matrix n n ℂ) * (hM.eigenvectorUnitary : Matrix n n ℂ)ᴴ = 1 :=
      Unitary.coe_mul_star_self hM.eigenvectorUnitary
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      rw [map_add, ← h₁, ← h₂, hspec, hspec, hspec]
      simp only [Polynomial.eval_add, Complex.ofReal_add]
      rw [← Matrix.add_mul, ← Matrix.mul_add]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    | monomial k a =>
      simp only [Polynomial.eval_monomial, Polynomial.aeval_monomial]
      have hpow : ∀ r : ℕ, M ^ r =
          (hM.eigenvectorUnitary : Matrix n n ℂ) *
            Matrix.diagonal (fun i => ((hM.eigenvalues i ^ r : ℝ) : ℂ)) *
            (hM.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
        intro r; induction r with
        | zero => simp [pow_zero, hU']
        | succ r ih =>
          rw [pow_succ, ih]
          have hM_eq : M = (hM.eigenvectorUnitary : Matrix n n ℂ) *
              Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) *
              (hM.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
            simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
              using hM.spectral_theorem
          calc (hM.eigenvectorUnitary : Matrix n n ℂ) *
                  Matrix.diagonal (fun i => ((hM.eigenvalues i ^ r : ℝ) : ℂ)) *
                  (hM.eigenvectorUnitary : Matrix n n ℂ)ᴴ * M
              = (hM.eigenvectorUnitary : Matrix n n ℂ) *
                  Matrix.diagonal (fun i => ((hM.eigenvalues i ^ r : ℝ) : ℂ)) *
                  (hM.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
                ((hM.eigenvectorUnitary : Matrix n n ℂ) * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) *
                  (hM.eigenvectorUnitary : Matrix n n ℂ)ᴴ) := by rw [← hM_eq]
            _ = (hM.eigenvectorUnitary : Matrix n n ℂ) *
                  (Matrix.diagonal (fun i => ((hM.eigenvalues i ^ r : ℝ) : ℂ)) *
                    Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ))) *
                  (hM.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc (hM.eigenvectorUnitary : Matrix n n ℂ)ᴴ, hU, Matrix.one_mul]
            _ = _ := by
                congr 2; ext i j; by_cases hij : i = j
                · subst hij; simp [pow_succ]
                · simp [hij]
      have halg : (algebraMap ℝ (Matrix n n ℂ) a) * M ^ k = (a : ℂ) • M ^ k := by
        rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
        ext i j; simp [Complex.real_smul]
      rw [hspec, halg, hpow k, ← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j; by_cases hij : i = j
      · subst hij; simp [Matrix.diagonal_apply_eq]
      · simp [hij]
  let S : Finset ℝ := Finset.univ.image hA.eigenvalues ∪ Finset.univ.image hφA.eigenvalues
  let p : Polynomial ℝ := Lagrange.interpolate S id f
  have hp : ∀ x ∈ S, p.eval x = f x := fun x hx =>
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) hx
  have hA_eq : cfc f A = cfc (fun u : ℝ => p.eval u) A := by
    rw [hA.cfc_eq, hA.cfc_eq]; unfold Matrix.IsHermitian.cfc; congr 2; ext i
    simp [hp _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))]
  have hφA_eq : cfc f (φ A) = cfc (fun u : ℝ => p.eval u) (φ A) := by
    rw [hφA.cfc_eq, hφA.cfc_eq]; unfold Matrix.IsHermitian.cfc; congr 2; ext i
    simp [hp _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))]
  rw [hA_eq, hφA_eq, hpoly_eval hA p, hpoly_eval hφA p]
  have hφ_aeval : ∀ q : Polynomial ℝ, φ (Polynomial.aeval A q) = Polynomial.aeval (φ A) q := by
    intro q; induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
    | monomial k a =>
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
      rw [show (a : ℝ) • A ^ k = (a : ℂ) • A ^ k by ext i j; simp [Complex.real_smul],
        show (a : ℝ) • (φ A) ^ k = (a : ℂ) • (φ A) ^ k by ext i j; simp [Complex.real_smul],
        map_smul φ, map_pow φ]
  exact (hφ_aeval p).symm

private lemma oneCopy_matExp {d q : ℕ} {Λ : Finset (Site d)} (A : Op d q Λ) :
    matExp (oneCopyStarEquiv d q Λ A) = oneCopyStarEquiv d q Λ (matExp A) := by
  let φ := oneCopyStarEquiv d q Λ
  let φCLM : Op d q Λ →L[ℂ] TensorOp 1 d q Λ := φ.toAlgEquiv.toLinearMap.toContinuousLinearMap
  unfold matExp
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  have hsum : HasSum (fun n : ℕ => ((Nat.factorial n : ℂ)⁻¹ • A ^ n))
      (∑' n : ℕ, (Nat.factorial n : ℂ)⁻¹ • A ^ n) :=
    (NormedSpace.expSeries_summable' (𝕂 := ℂ) A).hasSum
  have hmap := hsum.map φCLM.toLinearMap φCLM.continuous
  have hfun : (fun n : ℕ => φCLM.toLinearMap ((Nat.factorial n : ℂ)⁻¹ • A ^ n)) =
      (fun n : ℕ => (Nat.factorial n : ℂ)⁻¹ • (φ A) ^ n) := by
    funext n
    change φ ((Nat.factorial n : ℂ)⁻¹ • A ^ n) = _
    rw [map_smul, map_pow]
  rw [Function.comp_def, hfun] at hmap
  exact hmap.tsum_eq

private lemma oneCopy_alphaConj {d q : ℕ} {Λ : Finset (Site d)} (D O : Op d q Λ) (w : ℂ) :
    alphaConj (oneCopyStarEquiv d q Λ D) w (oneCopyStarEquiv d q Λ O) =
      oneCopyStarEquiv d q Λ (alphaConj D w O) := by
  unfold alphaConj
  rw [← map_smul (oneCopyStarEquiv d q Λ), ← map_smul (oneCopyStarEquiv d q Λ),
    oneCopy_matExp, oneCopy_matExp, ← map_mul, ← map_mul]

private lemma oneCopy_adFunc_ckgFilter {d q : ℕ} {Λ : Finset (Site d)}
    {D : Op d q Λ} (hD : D.IsHermitian) (u : Op d q Λ) (z : ℝ) :
    adFunc (oneCopyStarEquiv d q Λ D) (fun k => ckgFilter ckgFilterConst k z) (oneCopyStarEquiv d q Λ u) =
      oneCopyStarEquiv d q Λ (adFunc D (fun k => ckgFilter ckgFilterConst k z) u) := by
  let φ := oneCopyStarEquiv d q Λ
  have hφD : (φ D).IsHermitian := by
    rw [Matrix.IsHermitian, show (φ D)ᴴ = φ Dᴴ from (map_star φ D).symm, hD.eq]
  have h1 := alphaConj_adFunc_ckgFilter_eq_integral hD u 0 z
  have h2 := alphaConj_adFunc_ckgFilter_eq_integral hφD (φ u) 0 z
  have hα0 : ∀ {n : Type} [Fintype n] [DecidableEq n] (H X : Matrix n n ℂ), alphaConj H 0 X = X := fun H X => by
    unfold alphaConj matExp; rw [zero_smul, neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one]
  rw [show Complex.I * ((0 : ℝ) : ℂ) = 0 by simp, hα0] at h1 h2
  rw [h1, h2]
  let φCLM : Op d q Λ →L[ℂ] TensorOp 1 d q Λ := φ.toAlgEquiv.toLinearMap.toContinuousLinearMap
  have hcomm := φCLM.integral_comp_comm (ckgFilter_integrable_time hD u 0 z)
  rw [map_smul φ]
  congr 1
  change _ = φCLM (∫ t : ℝ, _)
  rw [← hcomm]
  congr 1; funext t
  change _ = φ (Complex.exp (-(t : ℂ) ^ 2 - Complex.I * (z : ℂ) * (t : ℂ)) •
      alphaConj D (Complex.I * ((t + 0 : ℝ) : ℂ)) u)
  rw [map_smul φ, oneCopy_alphaConj]

/-- **Theorem 1.1 step**: `HasUniformTensorL2LSI Fam → HasUniformL2LSI Fam` (`m = 1`). -/
theorem hasUniformTensorL2LSI_to_hasUniformL2LSI {d q r₀ : ℕ} {J : ℝ}
    {Fam : SystemFamily d q r₀ J} (hT : HasUniformTensorL2LSI Fam) :
    HasUniformL2LSI Fam := by
  obtain ⟨C, hC, hbound⟩ := hT
  refine ⟨C, hC, ?_⟩
  intro I Λ hFam D Y hY hYn
  let φ := oneCopyStarEquiv d q Λ
  have hD : D.IsHermitian := inducedHam_isHermitian I Λ
  have hφY_h : (φ Y).IsHermitian := by
    rw [Matrix.IsHermitian, show (φ Y)ᴴ = φ Yᴴ from (map_star φ Y).symm, hY.eq]
  have hφY_n : hsNorm (φ Y) = 1 := by rw [oneCopy_hsNorm, hYn]
  have h1 := hbound 1 le_rfl I Λ hFam (φ Y) hφY_h hφY_n
  have hσ_eq : gibbsState (tensorHam (m := 1) D) = φ (gibbsState D) := by
    rw [oneCopy_tensorHam]
    unfold gibbsState
    rw [← map_neg φ, oneCopy_matExp, oneCopy_trace, map_smul φ]
  have hrel_eq : relEnt (φ Y * φ Y) (gibbsState (tensorHam (m := 1) D)) = relEnt (Y * Y) (gibbsState D) := by
    rw [hσ_eq, ← map_mul φ]
    unfold relEnt matLog
    have hYY : (Y * Y).IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hY.eq]
    haveI : Nonempty (Config d q Λ) := ⟨fun _ => ⟨0, by positivity⟩⟩
    have hσ_h : (gibbsState D).IsHermitian := (gibbsState_posDef hD).isHermitian
    rw [oneCopy_cfc hYY Real.log, oneCopy_cfc hσ_h Real.log, ← map_sub φ, ← map_mul φ, oneCopy_trace]
  have hdir_eq : tensorDirichlet (m := 1) D (φ Y) = ckgDirichlet D Y := by
    unfold tensorDirichlet ckgDirichlet ckgDirichletSite ckgB ckgBLin ckgBCoupling
    rw [Finset.sum_eq_single (0 : Fin 1)]
    · apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro u _
      apply MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      congr 1; congr 1
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [oneCopy_tensorHam, oneCopy_embedCopy, oneCopy_adFunc_ckgFilter hD,
        oneCopy_alphaConj, oneCopy_alphaConj, ← map_mul φ, ← map_mul φ, ← map_sub φ, oneCopy_hsNorm]
    · intro c _ hc; exact absurd (Subsingleton.elim c 0) hc
    · intro h; exact absurd (Finset.mem_univ 0) h
  rwa [hrel_eq, hdir_eq] at h1

end OneCopyEquiv

section Equivalences

/-- **Theorem 1.1 step**: `HasUniformL2LSI Fam → HasLogTraceMixing Fam`. -/
theorem hasUniformL2LSI_to_hasLogTraceMixing {d q r₀ : ℕ} {J : ℝ}
    {Fam : SystemFamily d q r₀ J} (CDL : CitedCKGAndCDL d q r₀ J)
    (hL2 : HasUniformL2LSI Fam) : HasLogTraceMixing Fam := by
  obtain ⟨C₂, hC₂, hLSI⟩ := hL2
  let K_vol : ℝ := max 1 ((q : ℝ) * Real.log 2 + 2 * max 0 J)
  have hKv_ge1 : 1 ≤ K_vol := le_max_left _ _
  let C_mix : ℝ := C₂ * (2 + Real.log K_vol / Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCmix_pos : 0 < C_mix := by
    have hlogK_nn : 0 ≤ Real.log K_vol := Real.log_nonneg hKv_ge1
    positivity
  refine ⟨C_mix, hCmix_pos, ?_⟩
  intro I Λ hFam D ρ hρ ε t hε0 hε1 ht_ge
  have hD : D.IsHermitian := inducedHam_isHermitian I Λ
  have hΛ_ge1 : (1 : ℝ) ≤ (Λ.card : ℝ) := by exact_mod_cast (Fam.nonempty_of_mem I Λ hFam).card_pos
  have hlog_ge : Real.log 2 ≤ Real.log (2 * (Λ.card : ℝ) / ε) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε0]; nlinarith)
  have ht_nn : 0 ≤ t := le_trans (mul_nonneg hCmix_pos.le (le_trans hlog2_pos.le hlog_ge)) ht_ge
  have hcdl := CDL.cdl_lem_2_1_single Λ D C₂ hD hC₂ (hLSI I Λ hFam) ρ hρ t ht_nn
  have hren0 := renyi2_le_of_opNorm_le hD (opNorm_inducedHam_le I Λ) hρ
  have hren0_le : renyi2 ρ (gibbsState D) ≤ K_vol * (Λ.card : ℝ) := by
    have hJ : J ≤ max 0 J := le_max_right 0 J
    have h1 : (q : ℝ) * Real.log 2 + 2 * J ≤ K_vol :=
      le_trans (by linarith) (le_max_right 1 _)
    calc renyi2 ρ (gibbsState D)
        ≤ (q : ℝ) * (Λ.card : ℝ) * Real.log 2 + 2 * (J * (Λ.card : ℝ)) := hren0
      _ = ((q : ℝ) * Real.log 2 + 2 * J) * (Λ.card : ℝ) := by ring
      _ ≤ K_vol * (Λ.card : ℝ) := mul_le_mul_of_nonneg_right h1 (by linarith)
  have hexp_bd : Real.exp (-2 * t / C₂) * (K_vol * (Λ.card : ℝ)) ≤ ε ^ 2 / 2 := by
    have h2t : 2 * Real.log (2 * (Λ.card : ℝ) / ε) + Real.log K_vol ≤ 2 * t / C₂ := by
      have h1 : C₂ * (2 + Real.log K_vol / Real.log 2) * Real.log (2 * (Λ.card : ℝ) / ε) ≤ t := ht_ge
      have hdiv : (2 + Real.log K_vol / Real.log 2) * Real.log (2 * (Λ.card : ℝ) / ε) ≤ t / C₂ := by
        rw [le_div_iff₀ hC₂]; linarith
      have hK_term : Real.log K_vol ≤ (Real.log K_vol / Real.log 2) * Real.log (2 * (Λ.card : ℝ) / ε) := by
        have h1 : 1 ≤ Real.log (2 * (Λ.card : ℝ) / ε) / Real.log 2 := by
          rw [one_le_div hlog2_pos]; exact hlog_ge
        have hlogK_nn : 0 ≤ Real.log K_vol := Real.log_nonneg hKv_ge1
        calc Real.log K_vol = Real.log K_vol * 1 := (mul_one _).symm
          _ ≤ Real.log K_vol * (Real.log (2 * (Λ.card : ℝ) / ε) / Real.log 2) :=
              mul_le_mul_of_nonneg_left h1 hlogK_nn
          _ = (Real.log K_vol / Real.log 2) * Real.log (2 * (Λ.card : ℝ) / ε) := by ring
      have h2 : 2 * t / C₂ = 2 * (t / C₂) := by ring
      nlinarith
    have hlog_rhs : Real.log (K_vol * (Λ.card : ℝ) / (ε ^ 2 / 2)) ≤ 2 * t / C₂ := by
      have hle_arg : K_vol * (Λ.card : ℝ) / (ε ^ 2 / 2) ≤ K_vol * (2 * (Λ.card : ℝ) / ε) ^ 2 := by
        rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : (Λ.card : ℝ) ≤ (2 * (Λ.card : ℝ)) ^ 2 / 2 := by nlinarith only [hΛ_ge1]
        calc K_vol * (Λ.card : ℝ) * ε ^ 2
            ≤ K_vol * ((2 * (Λ.card : ℝ)) ^ 2 / 2) * ε ^ 2 := by
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by linarith only [hKv_ge1])) (sq_nonneg ε)
          _ = K_vol * (2 * (Λ.card : ℝ)) ^ 2 * (ε ^ 2 / 2) := by ring
      have hlog1 : Real.log (K_vol * (Λ.card : ℝ) / (ε ^ 2 / 2)) ≤
          Real.log (K_vol * (2 * (Λ.card : ℝ) / ε) ^ 2) :=
        Real.log_le_log (by positivity) hle_arg
      rw [Real.log_mul (by linarith) (by positivity), Real.log_pow] at hlog1
      push_cast at hlog1; linarith
    have hexp_le : Real.exp (Real.log (K_vol * (Λ.card : ℝ) / (ε ^ 2 / 2))) ≤ Real.exp (2 * t / C₂) :=
      Real.exp_le_exp.mpr hlog_rhs
    rw [Real.exp_log (by positivity), div_le_iff₀ (by positivity)] at hexp_le
    have hneg : Real.exp (-2 * t / C₂) = (Real.exp (2 * t / C₂))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hneg, inv_mul_le_iff₀ (Real.exp_pos _)]; linarith
  have hren_t : renyi2 (evolveState D t ρ) (gibbsState D) ≤ ε ^ 2 / 2 :=
    le_trans hcdl (le_trans (mul_le_mul_of_nonneg_left hren0_le (Real.exp_pos _).le) hexp_bd)
  haveI : Nonempty (Config d q Λ) := ⟨fun _ => ⟨0, by positivity⟩⟩
  have hρt : IsState (evolveState D t ρ) := CDL.ckg_evolve_preserves_state Λ D hD ρ hρ t ht_nn
  have hσ_pd : (gibbsState D).PosDef := gibbsState_posDef hD
  have hσ_tr : (gibbsState D).trace = 1 := gibbsState_trace_one hD
  have htr_sq := trNorm_sq_le_exp_renyi2_sub_one hρt hσ_pd hσ_tr
  have hren_nn : 0 ≤ renyi2 (evolveState D t ρ) (gibbsState D) := by
    have h1 : 1 ≤ Real.exp (renyi2 (evolveState D t ρ) (gibbsState D)) := by
      nlinarith [sq_nonneg (trNorm (evolveState D t ρ - gibbsState D))]
    rwa [Real.one_le_exp_iff] at h1
  have hren_le1 : renyi2 (evolveState D t ρ) (gibbsState D) ≤ 1 := by nlinarith
  have hsq : (trNorm (evolveState D t ρ - gibbsState D)) ^ 2 ≤ ε ^ 2 := by
    calc (trNorm (evolveState D t ρ - gibbsState D)) ^ 2
        ≤ Real.exp (renyi2 (evolveState D t ρ) (gibbsState D)) - 1 := htr_sq
      _ ≤ 2 * renyi2 (evolveState D t ρ) (gibbsState D) := exp_sub_one_le_two_mul hren_nn hren_le1
      _ ≤ 2 * (ε ^ 2 / 2) := by linarith
      _ = ε ^ 2 := by ring
  exact (sq_le_sq₀ (trNorm_nonneg_of_herm (hρt.1.isHermitian.sub hσ_pd.isHermitian)) hε0.le).mp hsq

/-- **Theorem 1.1 step**: `HasUniformMLSI Fam → HasLogTraceMixing Fam`. -/
theorem hasUniformMLSI_to_hasLogTraceMixing {d q r₀ : ℕ} {J : ℝ}
    {Fam : SystemFamily d q r₀ J} (QI : QuantumInfoInputs d q)
    (CDL : CitedCKGAndCDL d q r₀ J)
    (hMLSI : HasUniformMLSI Fam) : HasLogTraceMixing Fam := by
  obtain ⟨c_m, hc_m, hcont⟩ := hMLSI
  let K_vol : ℝ := max 1 ((q : ℝ) * Real.log 2 + 2 * max 0 J)
  have hKv_ge1 : 1 ≤ K_vol := le_max_left _ _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C_mix : ℝ := (2 + Real.log K_vol / Real.log 2) / c_m
  have hCmix_pos : 0 < C_mix := by
    have hlogK_nn : 0 ≤ Real.log K_vol := Real.log_nonneg hKv_ge1
    positivity
  refine ⟨C_mix, hCmix_pos, ?_⟩
  intro I Λ hFam D ρ hρ ε t hε0 hε1 ht_ge
  have hD : D.IsHermitian := inducedHam_isHermitian I Λ
  have hΛ_ge1 : (1 : ℝ) ≤ (Λ.card : ℝ) := by exact_mod_cast (Fam.nonempty_of_mem I Λ hFam).card_pos
  have hlog_ge : Real.log 2 ≤ Real.log (2 * (Λ.card : ℝ) / ε) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε0]; nlinarith)
  have ht_nn : 0 ≤ t := le_trans (mul_nonneg hCmix_pos.le (le_trans hlog2_pos.le hlog_ge)) ht_ge
  have hrel_t := hcont I Λ hFam ρ hρ t ht_nn
  have hrel0 := relEnt_le_of_opNorm_le hD (opNorm_inducedHam_le I Λ) hρ
  have hrel0_le : relEnt ρ (gibbsState D) ≤ K_vol * (Λ.card : ℝ) := by
    have hJ : J ≤ max 0 J := le_max_right 0 J
    have h1 : (q : ℝ) * Real.log 2 + 2 * J ≤ K_vol := le_trans (by linarith) (le_max_right 1 _)
    calc relEnt ρ (gibbsState D)
        ≤ (q : ℝ) * (Λ.card : ℝ) * Real.log 2 + 2 * (J * (Λ.card : ℝ)) := hrel0
      _ = ((q : ℝ) * Real.log 2 + 2 * J) * (Λ.card : ℝ) := by ring
      _ ≤ K_vol * (Λ.card : ℝ) := mul_le_mul_of_nonneg_right h1 (by linarith)
  have hexp_bd : Real.exp (-c_m * t) * (K_vol * (Λ.card : ℝ)) ≤ ε ^ 2 / 2 := by
    have hct : 2 * Real.log (2 * (Λ.card : ℝ) / ε) + Real.log K_vol ≤ c_m * t := by
      have h1 : (2 + Real.log K_vol / Real.log 2) * Real.log (2 * (Λ.card : ℝ) / ε) ≤ c_m * t := by
        have := mul_le_mul_of_nonneg_left ht_ge hc_m.le
        have hc : c_m * (C_mix * Real.log (2 * (Λ.card : ℝ) / ε)) =
            (2 + Real.log K_vol / Real.log 2) * Real.log (2 * (Λ.card : ℝ) / ε) := by
          dsimp only [C_mix]; field_simp
        linarith
      have hK_term : Real.log K_vol ≤ (Real.log K_vol / Real.log 2) * Real.log (2 * (Λ.card : ℝ) / ε) := by
        have h1' : 1 ≤ Real.log (2 * (Λ.card : ℝ) / ε) / Real.log 2 := by
          rw [one_le_div hlog2_pos]; exact hlog_ge
        have hlogK_nn : 0 ≤ Real.log K_vol := Real.log_nonneg hKv_ge1
        calc Real.log K_vol = Real.log K_vol * 1 := (mul_one _).symm
          _ ≤ Real.log K_vol * (Real.log (2 * (Λ.card : ℝ) / ε) / Real.log 2) :=
              mul_le_mul_of_nonneg_left h1' hlogK_nn
          _ = (Real.log K_vol / Real.log 2) * Real.log (2 * (Λ.card : ℝ) / ε) := by ring
      linarith
    have hlog_rhs : Real.log (K_vol * (Λ.card : ℝ) / (ε ^ 2 / 2)) ≤ c_m * t := by
      have hle_arg : K_vol * (Λ.card : ℝ) / (ε ^ 2 / 2) ≤ K_vol * (2 * (Λ.card : ℝ) / ε) ^ 2 := by
        rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : (Λ.card : ℝ) ≤ (2 * (Λ.card : ℝ)) ^ 2 / 2 := by nlinarith only [hΛ_ge1]
        calc K_vol * (Λ.card : ℝ) * ε ^ 2
            ≤ K_vol * ((2 * (Λ.card : ℝ)) ^ 2 / 2) * ε ^ 2 := by
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by linarith only [hKv_ge1])) (sq_nonneg ε)
          _ = K_vol * (2 * (Λ.card : ℝ)) ^ 2 * (ε ^ 2 / 2) := by ring
      have hlog1 : Real.log (K_vol * (Λ.card : ℝ) / (ε ^ 2 / 2)) ≤
          Real.log (K_vol * (2 * (Λ.card : ℝ) / ε) ^ 2) :=
        Real.log_le_log (by positivity) hle_arg
      rw [Real.log_mul (by linarith) (by positivity), Real.log_pow] at hlog1
      push_cast at hlog1; linarith
    have hexp_le : Real.exp (Real.log (K_vol * (Λ.card : ℝ) / (ε ^ 2 / 2))) ≤ Real.exp (c_m * t) :=
      Real.exp_le_exp.mpr hlog_rhs
    rw [Real.exp_log (by positivity), div_le_iff₀ (by positivity)] at hexp_le
    have hneg : Real.exp (-c_m * t) = (Real.exp (c_m * t))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    rw [hneg, inv_mul_le_iff₀ (Real.exp_pos _)]; linarith
  haveI : Nonempty (Config d q Λ) := ⟨fun _ => ⟨0, by positivity⟩⟩
  have hρt : IsState (evolveState D t ρ) := CDL.ckg_evolve_preserves_state Λ D hD ρ hρ t ht_nn
  have hσ_pd : (gibbsState D).PosDef := gibbsState_posDef hD
  have hσ_tr : (gibbsState D).trace = 1 := gibbsState_trace_one hD
  have hpinsk := pinsker_type0 QI (evolveState D t ρ) (gibbsState D) hρt hσ_pd hσ_tr
  have hsq : (trNorm (evolveState D t ρ - gibbsState D)) ^ 2 ≤ ε ^ 2 := by
    have hrel_le : relEnt (evolveState D t ρ) (gibbsState D) ≤ ε ^ 2 / 2 :=
      le_trans hrel_t (le_trans (mul_le_mul_of_nonneg_left hrel0_le (Real.exp_pos _).le) hexp_bd)
    linarith
  exact (sq_le_sq₀ (trNorm_nonneg_of_herm (hρt.1.isHermitian.sub hσ_pd.isHermitian)) hε0.le).mp hsq

/-- **Theorem 1.1 step**: `HasLogTraceMixing Fam → HasExpScreening Fam`. -/
theorem hasLogTraceMixing_to_hasExpScreening {d q r₀ : ℕ} {J : ℝ}
    {Fam : SystemFamily d q r₀ J}
    (LR : LiebRobinsonInputs d q r₀ J) (FA : ClassicalFourierInputs)
    (CDL : CitedCKGAndCDL d q r₀ J)
    (hMix : HasLogTraceMixing Fam) : HasExpScreening Fam := by
  obtain ⟨C_mix, hCmix, hmix⟩ := hMix
  obtain ⟨C_cut, v_cut, c_cut, hCcut, hvcut, hccut, hreg⟩ := evolveHeis_region_cut LR FA CDL
  let c_time : ℝ := c_cut / (2 * v_cut)
  have hct_pos : 0 < c_time := by positivity
  let c_R : ℝ := min (c_cut / 4) (c_time / (2 * C_mix))
  have hcR_pos : 0 < c_R := by positivity
  obtain ⟨K_1, hK1, hpoly1⟩ := poly_mul_exp_neg_rpow_le 1 (c := c_cut / 4) (θ := 1) (by positivity) zero_lt_one
  obtain ⟨K_d, hKd, hpolyd⟩ := poly_mul_exp_neg_rpow_le d (c := c_time / (2 * C_mix)) (θ := 1) (by positivity) zero_lt_one
  let c_scr : ℝ := c_R / 6
  let C_big : ℝ := 2 * C_cut * max 1 c_time * K_1 * Real.exp (c_R) +
    8 * (2 : ℝ) ^ d * K_d * Real.exp (c_R)
  let C_scr : ℝ := max (2 * Real.exp (12 * c_scr)) C_big
  refine ⟨C_scr, c_scr, 1, lt_of_lt_of_le (by positivity) (le_max_left _ _), by positivity, zero_le_one, ?_⟩
  intro I Λ hFam X E hX hE hXne hEne hdisj K hK D
  have hD : D.IsHermitian := inducedHam_isHermitian I Λ
  let D_K : Op d q Λ := D + embedOp hE K
  have hDK : D_K.IsHermitian := hD.add (embedOp_isHermitian hE hK)
  haveI : Nonempty (Config d q Λ) := ⟨fun _ => ⟨0, by positivity⟩⟩
  have hσ_st : IsState (gibbsState D) := gibbsState_isState hD
  have hσK_st : IsState (gibbsState D_K) := gibbsState_isState hDK
  have hXcard1 : (1 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hXne.card_pos
  have hCscr_nn : 0 ≤ C_scr := le_trans (by positivity) (le_max_left _ _)
  by_cases hdist12 : setDist X E < 12
  · have htr_le2 : trNorm (partialTrace (X := X) (gibbsState D_K - gibbsState D)) ≤ 2 := by
      have hpt_sub : partialTrace (X := X) (gibbsState D_K - gibbsState D) =
          partialTrace (X := X) (gibbsState D_K) - partialTrace (X := X) (gibbsState D) :=
        partialTrace_sub _ _
      rw [hpt_sub]
      have hst1 := partialTrace_isState hX hσK_st
      have hst2 := partialTrace_isState hX hσ_st
      calc trNorm (partialTrace (X := X) (gibbsState D_K) - partialTrace (X := X) (gibbsState D))
          ≤ trNorm (partialTrace (X := X) (gibbsState D_K)) +
            trNorm (partialTrace (X := X) (gibbsState D)) :=
            trNorm_sub_le hst1.1.isHermitian hst2.1.isHermitian
        _ = 1 + 1 := by rw [trNorm_isState hst1, trNorm_isState hst2]
        _ = 2 := by norm_num
    have hexp_ge : Real.exp (-12 * c_scr) ≤ Real.exp (-c_scr * (setDist X E : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have h12 : (setDist X E : ℝ) ≤ 12 := by exact_mod_cast hdist12.le
      have hc_pos : 0 < c_scr := by positivity
      nlinarith
    rw [Real.rpow_one]
    calc trNorm (partialTrace (X := X) (gibbsState D_K - gibbsState D)) ≤ 2 := htr_le2
      _ = 2 * Real.exp (12 * c_scr) * 1 * Real.exp (-12 * c_scr) := by
          have h1 : Real.exp (12 * c_scr) * Real.exp (-12 * c_scr) = 1 := by rw [← Real.exp_add]; simp
          calc (2 : ℝ) = 2 * 1 := by ring
            _ = 2 * (Real.exp (12 * c_scr) * Real.exp (-12 * c_scr)) := by rw [h1]
            _ = 2 * Real.exp (12 * c_scr) * 1 * Real.exp (-12 * c_scr) := by ring
      _ ≤ C_scr * (X.card : ℝ) * Real.exp (-c_scr * (setDist X E : ℝ)) :=
          mul_le_mul (mul_le_mul (le_max_left _ _) hXcard1 zero_le_one hCscr_nn) hexp_ge
            (Real.exp_pos _).le (mul_nonneg hCscr_nn (Nat.cast_nonneg _))
  -- Main case: `12 ≤ setDist X E`!
  push Not at hdist12
  let R : ℕ := setDist X E / 3
  have hR_ge4 : 4 ≤ R := by omega
  let B : Finset (Site d) := nbhd Λ X R
  have hB_sub : B ⊆ Λ := Finset.filter_subset _ _
  have hXB : X ⊆ B := fun z hz => Finset.mem_filter.mpr ⟨hX hz, ⟨z, hz, by simp [l1Dist]⟩⟩
  have hB_ne : B.Nonempty := hXne.mono hXB
  have hFamB : Fam.mem I B := Fam.closed_subregion I Λ B hFam hB_sub hB_ne
  let D_B : Op d q B := inducedHam I B
  have hDB : D_B.IsHermitian := inducedHam_isHermitian I B
  -- Every site `z ∈ B` has its cut ball (radius ≤ R / 2) completely disjoint from `E`!
  have hDisjB : ∀ z ∈ B, Disjoint (ball Λ z (if setDist {z} X ≤ R / 2 then R / 2 else setDist {z} X / 2 - 1)) E := by
    intro z hz
    obtain ⟨_, x₀, hx₀, hxz⟩ := Finset.mem_filter.mp hz
    have hrad : (if setDist {z} X ≤ R / 2 then R / 2 else setDist {z} X / 2 - 1) ≤ R / 2 := by
      have hdz : setDist {z} X ≤ R := by
        have h1 := (proof_core_lattice_and_coloring.2.1 d {z} X (Finset.singleton_nonempty _) hXne).1
          z (Finset.mem_singleton_self _) x₀ hx₀
        have hsym := (proof_core_lattice_and_coloring.1 d x₀ z z).2.1
        omega
      split_ifs <;> omega
    rw [Finset.disjoint_left]
    intro w hw hwE
    have hzw : l1Dist z w ≤ R / 2 := le_trans (Finset.mem_filter.mp hw).2 hrad
    have htri := (proof_core_lattice_and_coloring.1 d x₀ z w).2.2.1
    have hle_E := (proof_core_lattice_and_coloring.2.1 d X E hXne hEne).1 x₀ hx₀ w hwE
    omega
  -- Pick unitary `O : Op d q X` achieving the trace norm!
  have hpt_h : (partialTrace (X := X) (gibbsState D_K - gibbsState D)).IsHermitian :=
    partialTrace_isHermitian (hσK_st.1.isHermitian.sub hσ_st.1.isHermitian)
  obtain ⟨O, _, _, hO1, hOtr⟩ := trNorm_eq_re_trace_mul_unitary hpt_h
  rw [hOtr]
  have htr_lift : (O * partialTrace (X := X) (gibbsState D_K - gibbsState D)).trace =
      ((gibbsState D_K - gibbsState D) * embedOp hX O).trace := by
    rw [trace_mul_partialTrace hX O, Matrix.trace_mul_comm]
  let t : ℝ := c_time * (R : ℝ)
  have ht_pos : 0 < t := by positivity
  let LS_K : SuperOp d q Λ := ∑ x ∈ B.attach, ckgLHeisSite D_K (hB_sub x.2)
  let LS_0 : SuperOp d q Λ := ∑ x ∈ B.attach, ckgLHeisSite D (hB_sub x.2)
  let O_B : Op d q B := embedOp hXB O
  let O_tB : Op d q Λ := embedOp hB_sub (evolveHeis D_B t O_B)
  have hstat_K := trace_gibbsState_mul_expSuperOp_subset hB_sub hDK t (embedOp hX O)
  have hstat_0 := trace_gibbsState_mul_expSuperOp_subset hB_sub hD t (embedOp hX O)
  have hcut_K := hreg I Λ X B E hX hB_sub hE R K O t hK ht_pos.le (Finset.Subset.refl B) hDisjB
  have hcut_0 := hreg I Λ X B ∅ hX hB_sub (Finset.empty_subset Λ) R 0 O t
    Matrix.isHermitian_zero ht_pos.le (Finset.Subset.refl B) (fun _ _ => Finset.disjoint_empty_right _)
  have hD_add0 : inducedHam I Λ + embedOp (Finset.empty_subset Λ) (0 : Op d q ∅) = D := by
    rw [embedOp_zero, add_zero]
  rw [hD_add0] at hcut_0
  -- Decompose `((σ_K - σ) * embedOp hX O).trace`:
  have hdecomp : ((gibbsState D_K - gibbsState D) * embedOp hX O).trace =
      (gibbsState D_K * (expSuperOp LS_K t (embedOp hX O) - O_tB)).trace -
      (gibbsState D * (expSuperOp LS_0 t (embedOp hX O) - O_tB)).trace +
      ((evolveState D_B t (partialTrace (X := B) (gibbsState D_K)) - gibbsState D_B) * O_B).trace -
      ((evolveState D_B t (partialTrace (X := B) (gibbsState D)) - gibbsState D_B) * O_B).trace := by
    have hptK : (gibbsState D_K * O_tB).trace =
        (evolveState D_B t (partialTrace (X := B) (gibbsState D_K)) * O_B).trace := by
      dsimp only [O_tB]
      rw [Matrix.trace_mul_comm, ← trace_mul_partialTrace hB_sub (evolveHeis D_B t O_B),
        Matrix.trace_mul_comm, trace_mul_evolveHeis hDB]
    have hpt0 : (gibbsState D * O_tB).trace =
        (evolveState D_B t (partialTrace (X := B) (gibbsState D)) * O_B).trace := by
      dsimp only [O_tB]
      rw [Matrix.trace_mul_comm, ← trace_mul_partialTrace hB_sub (evolveHeis D_B t O_B),
        Matrix.trace_mul_comm, trace_mul_evolveHeis hDB]
    rw [Matrix.sub_mul, Matrix.trace_sub, ← hstat_K, ← hstat_0,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, hptK, hpt0]
    ring
  -- Mixing bound on `B` for any state `ρ_B`:
  have hmix_B : ∀ ρ_B : Op d q B, IsState ρ_B →
      trNorm (evolveState D_B t ρ_B - gibbsState D_B) ≤
        4 * (B.card : ℝ) * Real.exp (-t / C_mix) := by
    intro ρ_B hρB
    let ε : ℝ := 2 * (B.card : ℝ) * Real.exp (-t / C_mix)
    have hε_pos : 0 < ε := by
      have : (1 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hB_ne.card_pos
      positivity
    by_cases hε1 : ε < 1
    · have ht_eq : C_mix * Real.log (2 * (B.card : ℝ) / ε) = t := by
        have hdiv : 2 * (B.card : ℝ) / ε = Real.exp (t / C_mix) := by
          dsimp only [ε]
          have hBpos : (0 : ℝ) < 2 * (B.card : ℝ) := by
            have : (1 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hB_ne.card_pos
            positivity
          rw [div_eq_iff (by positivity)]
          calc 2 * (B.card : ℝ) = (2 * (B.card : ℝ)) * (Real.exp (t / C_mix) * Real.exp (-t / C_mix)) := by
                rw [← Real.exp_add, show t / C_mix + -t / C_mix = 0 by ring, Real.exp_zero, mul_one]
            _ = Real.exp (t / C_mix) * (2 * (B.card : ℝ) * Real.exp (-t / C_mix)) := by ring
        rw [hdiv, Real.log_exp]; field_simp
      have hm := hmix I B hFamB ρ_B hρB ε t hε_pos hε1 ht_eq.le
      dsimp only [ε] at hm; linarith only [hm, hε_pos]
    · push Not at hε1
      haveI : Nonempty (Config d q B) := ⟨fun _ => ⟨0, by positivity⟩⟩
      have hst1 := CDL.ckg_evolve_preserves_state B D_B hDB ρ_B hρB t ht_pos.le
      have hst2 := gibbsState_isState hDB
      have hle2 : trNorm (evolveState D_B t ρ_B - gibbsState D_B) ≤ 2 := by
        calc trNorm (evolveState D_B t ρ_B - gibbsState D_B)
            ≤ trNorm (evolveState D_B t ρ_B) + trNorm (gibbsState D_B) :=
              trNorm_sub_le hst1.1.isHermitian hst2.1.isHermitian
          _ = 1 + 1 := by rw [trNorm_isState hst1, trNorm_isState hst2]
          _ = 2 := by norm_num
      dsimp only [ε] at hε1; linarith
  -- Combine all 4 pieces!
  have hp1 : ‖(gibbsState D_K * (expSuperOp LS_K t (embedOp hX O) - O_tB)).trace‖ ≤
      C_cut * (X.card : ℝ) * (1 + t) * Real.exp (-(c_cut / 2) * (R : ℝ)) := by
    rw [Matrix.trace_mul_comm]
    have hvt : v_cut * t - c_cut * (R : ℝ) = -(c_cut / 2) * (R : ℝ) := by
      dsimp only [t, c_time]; field_simp; ring
    calc ‖((expSuperOp LS_K t (embedOp hX O) - O_tB) * gibbsState D_K).trace‖
        ≤ opNorm (expSuperOp LS_K t (embedOp hX O) - O_tB) * trNorm (gibbsState D_K) :=
          norm_trace_mul_le_opNorm_mul_trNorm_herm _ hσK_st.1.isHermitian
      _ = opNorm (expSuperOp LS_K t (embedOp hX O) - O_tB) := by rw [trNorm_isState hσK_st, mul_one]
      _ ≤ C_cut * (X.card : ℝ) * opNorm O * (1 + t) * Real.exp (v_cut * t - c_cut * (R : ℝ)) := hcut_K
      _ ≤ C_cut * (X.card : ℝ) * 1 * (1 + t) * Real.exp (-(c_cut / 2) * (R : ℝ)) := by
          rw [hvt]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hO1 (by positivity)) (by linarith)) (Real.exp_pos _).le
      _ = _ := by ring
  have hp2 : ‖(gibbsState D * (expSuperOp LS_0 t (embedOp hX O) - O_tB)).trace‖ ≤
      C_cut * (X.card : ℝ) * (1 + t) * Real.exp (-(c_cut / 2) * (R : ℝ)) := by
    rw [Matrix.trace_mul_comm]
    have hvt : v_cut * t - c_cut * (R : ℝ) = -(c_cut / 2) * (R : ℝ) := by
      dsimp only [t, c_time]; field_simp; ring
    calc ‖((expSuperOp LS_0 t (embedOp hX O) - O_tB) * gibbsState D).trace‖
        ≤ opNorm (expSuperOp LS_0 t (embedOp hX O) - O_tB) * trNorm (gibbsState D) :=
          norm_trace_mul_le_opNorm_mul_trNorm_herm _ hσ_st.1.isHermitian
      _ = opNorm (expSuperOp LS_0 t (embedOp hX O) - O_tB) := by rw [trNorm_isState hσ_st, mul_one]
      _ ≤ C_cut * (X.card : ℝ) * opNorm O * (1 + t) * Real.exp (v_cut * t - c_cut * (R : ℝ)) := hcut_0
      _ ≤ C_cut * (X.card : ℝ) * 1 * (1 + t) * Real.exp (-(c_cut / 2) * (R : ℝ)) := by
          rw [hvt]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hO1 (by positivity)) (by linarith)) (Real.exp_pos _).le
      _ = _ := by ring
  have hOB_norm : opNorm O_B ≤ 1 := le_trans (opNorm_embedOp_le hXB O) hO1
  haveI : Nonempty (Config d q B) := ⟨fun _ => ⟨0, by positivity⟩⟩
  have hσB_st := gibbsState_isState hDB
  have hp3 : ‖((evolveState D_B t (partialTrace (X := B) (gibbsState D_K)) - gibbsState D_B) * O_B).trace‖ ≤
      4 * (B.card : ℝ) * Real.exp (-t / C_mix) := by
    rw [Matrix.trace_mul_comm]
    have hst := CDL.ckg_evolve_preserves_state B D_B hDB _ (partialTrace_isState hB_sub hσK_st) t ht_pos.le
    calc ‖(O_B * (evolveState D_B t (partialTrace (X := B) (gibbsState D_K)) - gibbsState D_B)).trace‖
        ≤ opNorm O_B * trNorm (evolveState D_B t (partialTrace (X := B) (gibbsState D_K)) - gibbsState D_B) :=
          norm_trace_mul_le_opNorm_mul_trNorm_herm O_B (hst.1.isHermitian.sub hσB_st.1.isHermitian)
      _ ≤ 1 * (4 * (B.card : ℝ) * Real.exp (-t / C_mix)) :=
          mul_le_mul hOB_norm (hmix_B _ (partialTrace_isState hB_sub hσK_st))
            (trNorm_nonneg_of_herm (hst.1.isHermitian.sub hσB_st.1.isHermitian)) zero_le_one
      _ = _ := one_mul _
  have hp4 : ‖((evolveState D_B t (partialTrace (X := B) (gibbsState D)) - gibbsState D_B) * O_B).trace‖ ≤
      4 * (B.card : ℝ) * Real.exp (-t / C_mix) := by
    rw [Matrix.trace_mul_comm]
    have hst := CDL.ckg_evolve_preserves_state B D_B hDB _ (partialTrace_isState hB_sub hσ_st) t ht_pos.le
    calc ‖(O_B * (evolveState D_B t (partialTrace (X := B) (gibbsState D)) - gibbsState D_B)).trace‖
        ≤ opNorm O_B * trNorm (evolveState D_B t (partialTrace (X := B) (gibbsState D)) - gibbsState D_B) :=
          norm_trace_mul_le_opNorm_mul_trNorm_herm O_B (hst.1.isHermitian.sub hσB_st.1.isHermitian)
      _ ≤ 1 * (4 * (B.card : ℝ) * Real.exp (-t / C_mix)) :=
          mul_le_mul hOB_norm (hmix_B _ (partialTrace_isState hB_sub hσ_st))
            (trNorm_nonneg_of_herm (hst.1.isHermitian.sub hσB_st.1.isHermitian)) zero_le_one
      _ = _ := one_mul _
  have hsum4 : Complex.re (O * partialTrace (X := X) (gibbsState D_K - gibbsState D)).trace ≤
      2 * C_cut * (X.card : ℝ) * (1 + t) * Real.exp (-(c_cut / 2) * (R : ℝ)) +
      8 * (B.card : ℝ) * Real.exp (-t / C_mix) := by
    calc Complex.re (O * partialTrace (X := X) (gibbsState D_K - gibbsState D)).trace
        ≤ ‖(O * partialTrace (X := X) (gibbsState D_K - gibbsState D)).trace‖ := Complex.re_le_norm _
      _ = ‖((gibbsState D_K - gibbsState D) * embedOp hX O).trace‖ := by rw [htr_lift]
      _ ≤ _ := by
          rw [hdecomp]
          calc ‖_ - _ + _ - _‖ ≤ ‖_ - _ + _‖ + ‖_‖ := norm_sub_le _ _
            _ ≤ ‖_ - _‖ + ‖_‖ + ‖_‖ := add_le_add (norm_add_le _ _) le_rfl
            _ ≤ ‖_‖ + ‖_‖ + ‖_‖ + ‖_‖ := add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
            _ ≤ _ := by linarith only [hp1, hp2, hp3, hp4]
  -- Absorb polynomial factors into `exp(-c_scr * setDist X E)`!
  have hR_ge_dist : (setDist X E : ℝ) / 3 - 1 ≤ (R : ℝ) := by
    have hnat : setDist X E ≤ 3 * R + 2 := by omega
    have h' : (setDist X E : ℝ) ≤ 3 * (R : ℝ) + 2 := by exact_mod_cast hnat
    linarith only [h']
  have hexp_R : Real.exp (-c_R * (R : ℝ)) ≤ Real.exp c_R * Real.exp (-c_scr * (setDist X E : ℝ)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    dsimp only [c_scr]; nlinarith only [hcR_pos, hR_ge_dist]
  have htermA : 2 * C_cut * (X.card : ℝ) * (1 + t) * Real.exp (-(c_cut / 2) * (R : ℝ)) ≤
      2 * C_cut * max 1 c_time * K_1 * Real.exp c_R * (X.card : ℝ) * Real.exp (-c_scr * (setDist X E : ℝ)) := by
    have h1t : 1 + t ≤ max 1 c_time * (1 + (R : ℝ)) := by
      dsimp only [t]
      have h1 : 1 ≤ max 1 c_time := le_max_left _ _
      have h2 : c_time ≤ max 1 c_time := le_max_right _ _
      nlinarith only [h1, h2, Nat.cast_nonneg (α := ℝ) R]
    have hp1_R := hpoly1 (R : ℝ) (Nat.cast_nonneg R)
    rw [pow_one, Real.rpow_one] at hp1_R
    have hsplit : Real.exp (-(c_cut / 2) * (R : ℝ)) ≤
        Real.exp (-(c_cut / 4) * (R : ℝ)) * Real.exp (-c_R * (R : ℝ)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have h1 : c_R ≤ c_cut / 4 := min_le_left _ _
      nlinarith only [h1, Nat.cast_nonneg (α := ℝ) R]
    calc 2 * C_cut * (X.card : ℝ) * (1 + t) * Real.exp (-(c_cut / 2) * (R : ℝ))
        ≤ 2 * C_cut * (X.card : ℝ) * (max 1 c_time * (1 + (R : ℝ))) *
            (Real.exp (-(c_cut / 4) * (R : ℝ)) * Real.exp (-c_R * (R : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1t (by positivity)) hsplit
            (Real.exp_pos _).le (by positivity)
      _ = 2 * C_cut * max 1 c_time * ((1 + (R : ℝ)) * Real.exp (-(c_cut / 4) * (R : ℝ))) *
            (X.card : ℝ) * Real.exp (-c_R * (R : ℝ)) := by ring
      _ ≤ 2 * C_cut * max 1 c_time * K_1 * (X.card : ℝ) * (Real.exp c_R * Real.exp (-c_scr * (setDist X E : ℝ))) := by
          apply mul_le_mul _ hexp_R (Real.exp_pos _).le (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp1_R (by positivity)) (Nat.cast_nonneg _)
      _ = _ := by ring
  have htermB : 8 * (B.card : ℝ) * Real.exp (-t / C_mix) ≤
      8 * (2 : ℝ) ^ d * K_d * Real.exp c_R * (X.card : ℝ) * Real.exp (-c_scr * (setDist X E : ℝ)) := by
    have hB_card : (B.card : ℝ) ≤ (X.card : ℝ) * (2 : ℝ) ^ d * (1 + (R : ℝ)) ^ d := by
      have hc := proof_core_lattice_and_coloring.2.2.2.1 d Λ X R
      have hlin : (2 * (R : ℝ) + 1) ≤ 2 * (1 + (R : ℝ)) := by linarith only
      calc (B.card : ℝ) ≤ ((X.card * (2 * R + 1) ^ d : ℕ) : ℝ) := by exact_mod_cast hc
        _ = (X.card : ℝ) * (2 * (R : ℝ) + 1) ^ d := by push_cast; rfl
        _ ≤ (X.card : ℝ) * (2 * (1 + (R : ℝ))) ^ d :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlin d) (Nat.cast_nonneg _)
        _ = (X.card : ℝ) * (2 : ℝ) ^ d * (1 + (R : ℝ)) ^ d := by rw [mul_pow]; ring
    have hpd_R := hpolyd (R : ℝ) (Nat.cast_nonneg R)
    rw [Real.rpow_one] at hpd_R
    have hsplit : Real.exp (-t / C_mix) ≤
        Real.exp (-(c_time / (2 * C_mix)) * (R : ℝ)) * Real.exp (-c_R * (R : ℝ)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have h1 : c_R ≤ c_time / (2 * C_mix) := min_le_right _ _
      have ht_eq : -t / C_mix = -(c_time / C_mix) * (R : ℝ) := by dsimp only [t]; ring
      rw [ht_eq]
      have hhalf : c_time / (2 * C_mix) + c_time / (2 * C_mix) = c_time / C_mix := by ring
      nlinarith only [h1, hhalf, Nat.cast_nonneg (α := ℝ) R]
    calc 8 * (B.card : ℝ) * Real.exp (-t / C_mix)
        ≤ 8 * ((X.card : ℝ) * (2 : ℝ) ^ d * (1 + (R : ℝ)) ^ d) *
            (Real.exp (-(c_time / (2 * C_mix)) * (R : ℝ)) * Real.exp (-c_R * (R : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hB_card (by norm_num)) hsplit
            (Real.exp_pos _).le (by positivity)
      _ = 8 * (2 : ℝ) ^ d * ((1 + (R : ℝ)) ^ d * Real.exp (-(c_time / (2 * C_mix)) * (R : ℝ))) *
            (X.card : ℝ) * Real.exp (-c_R * (R : ℝ)) := by ring
      _ ≤ 8 * (2 : ℝ) ^ d * K_d * (X.card : ℝ) * (Real.exp c_R * Real.exp (-c_scr * (setDist X E : ℝ))) := by
          apply mul_le_mul _ hexp_R (Real.exp_pos _).le (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpd_R (by positivity)) (Nat.cast_nonneg _)
      _ = _ := by ring
  rw [Real.rpow_one]
  calc Complex.re (O * partialTrace (X := X) (gibbsState D_K - gibbsState D)).trace
      ≤ C_big * (X.card : ℝ) * Real.exp (-c_scr * (setDist X E : ℝ)) := by
        have htot := le_trans hsum4 (add_le_add htermA htermB)
        have hfac :
            2 * C_cut * max 1 c_time * K_1 * Real.exp c_R * (X.card : ℝ) * Real.exp (-c_scr * (setDist X E : ℝ)) +
            8 * (2 : ℝ) ^ d * K_d * Real.exp c_R * (X.card : ℝ) * Real.exp (-c_scr * (setDist X E : ℝ)) =
            C_big * (X.card : ℝ) * Real.exp (-c_scr * (setDist X E : ℝ)) := by dsimp only [C_big]; ring
        rwa [hfac] at htot
    _ ≤ C_scr * (X.card : ℝ) * Real.exp (-c_scr * (setDist X E : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)) (Real.exp_pos _).le

end Equivalences

section PurificationPrep

private lemma liftSuperOp_action_11 {d q : ℕ} {A Λ : Finset (Site d)} (hA : A ⊆ Λ)
    (Φ₀ : SuperOp d q A) (X : Op d q A) (Y : Op d q (Λ \ A)) :
    liftSuperOp hA Φ₀ (embedOp hA X * embedOp Finset.sdiff_subset Y) =
      embedOp hA (Φ₀ X) * embedOp Finset.sdiff_subset Y := by
  have hprod : ∀ (Z : Op d q A) (i j : Config d q Λ),
      (embedOp hA Z * embedOp Finset.sdiff_subset Y) i j =
        Z (fun x => i ⟨x.1, hA x.2⟩) (fun x => j ⟨x.1, hA x.2⟩) *
        Y (fun y => i ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)
          (fun y => j ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) := by
    intro Z i j
    simp only [Matrix.mul_apply, embedOp, Matrix.of_apply]
    let c₀ : Config d q Λ := fun k => if k.1 ∈ A then j k else i k
    rw [Finset.sum_eq_single c₀]
    · have h1 : ∀ k : Λ, k.1 ∉ A → i k = c₀ k := fun k hk => by simp [c₀, hk]
      have h2 : ∀ k : Λ, k.1 ∉ Λ \ A → c₀ k = j k := fun k hk => by
        have hkA : k.1 ∈ A := by by_contra hnot; exact hk (Finset.mem_sdiff.mpr ⟨k.2, hnot⟩)
        simp [c₀, hkA]
      rw [ite_eq_left_iff.mpr fun h => absurd h1 h, ite_eq_left_iff.mpr fun h => absurd h2 h]
      congr 1
      · congr 1; funext x; simp [c₀, x.2]
      · congr 1; funext y; simp [c₀, (Finset.mem_sdiff.mp y.2).2]
    · intro c _ hc
      by_cases h1 : ∀ k : Λ, k.1 ∉ A → i k = c k
      · by_cases h2 : ∀ k : Λ, k.1 ∉ Λ \ A → c k = j k
        · exfalso; apply hc; funext k; dsimp only [c₀]; split_ifs with hk
          · exact (h2 k fun hm => (Finset.mem_sdiff.mp hm).2 hk)
          · exact (h1 k hk).symm
        · rw [ite_eq_right_iff.mpr fun h => absurd h h2, mul_zero]
      · rw [ite_eq_right_iff.mpr fun h => absurd h h1, zero_mul]
    · intro h; exact absurd (Finset.mem_univ c₀) h
  ext i j
  rw [hprod (Φ₀ X) i j]
  simp only [liftSuperOp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  have hslice : (Matrix.of fun a b =>
      (embedOp hA X * embedOp Finset.sdiff_subset Y)
        (mergeConfig a (fun y => i ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩))
        (mergeConfig b (fun y => j ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩))) =
      Y (fun y => i ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)
        (fun y => j ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) • X := by
    ext a b
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hprod X]
    have ha : (fun x : A => mergeConfig a (fun y => i ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) ⟨x.1, hA x.2⟩) = a := by
      funext x; simp [mergeConfig, x.2]
    have hb : (fun x : A => mergeConfig b (fun y => j ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) ⟨x.1, hA x.2⟩) = b := by
      funext x; simp [mergeConfig, x.2]
    have hc1 : (fun y : ↥(Λ \ A) => mergeConfig a (fun y' => i ⟨y'.1, (Finset.mem_sdiff.mp y'.2).1⟩)
        ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) = fun y => i ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩ := by
      funext y; simp [mergeConfig, (Finset.mem_sdiff.mp y.2).2]
    have hc2 : (fun y : ↥(Λ \ A) => mergeConfig b (fun y' => j ⟨y'.1, (Finset.mem_sdiff.mp y'.2).1⟩)
        ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) = fun y => j ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩ := by
      funext y; simp [mergeConfig, (Finset.mem_sdiff.mp y.2).2]
    rw [ha, hb, hc1, hc2, mul_comm]
  rw [hslice, map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]

/-- Telescoping Hilbert–Schmidt error for replacing each doubled unitary in an ordered product
by an approximating doubled unitary. -/
private lemma foldl_doubledUnitary_sub_le {n : Type} [Fintype n] [DecidableEq n]
    {α : Type*} (L : List α)
    (U V : α → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ))
    (hU : ∀ x ∈ L, IsDoubledUnitary (U x))
    (hV : ∀ x ∈ L, IsDoubledUnitary (V x))
    (ε : ℝ) (hε : 0 ≤ ε)
    (herr : ∀ x ∈ L, superOpHSNorm (U x - V x) ≤ ε) (v : Matrix n n ℂ) :
    hsNorm ((L.foldl (fun acc x => (U x).comp acc) LinearMap.id) v -
            (L.foldl (fun acc x => (V x).comp acc) LinearMap.id) v) ≤
      (L.length : ℝ) * ε * hsNorm v := by
  induction L generalizing v with
  | nil => simp [hsNorm_zero]
  | cons a rest ih =>
    have hfold : ∀ (F : α → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)) (acc : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
        (xs : List α) (w : Matrix n n ℂ),
        (xs.foldl (fun a' x => (F x).comp a') acc) w =
          (xs.foldl (fun a' x => (F x).comp a') LinearMap.id) (acc w) := by
      intro F acc xs
      induction xs generalizing acc with
      | nil => intro w; rfl
      | cons b bs ihb =>
        intro w
        simp only [List.foldl_cons]
        rw [ihb ((F b).comp acc) w, ihb ((F b).comp LinearMap.id) (acc w)]
        rfl
    simp only [List.foldl_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [hfold U ((U a).comp LinearMap.id) rest v, hfold V ((V a).comp LinearMap.id) rest v]
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    let Urest := rest.foldl (fun acc x => (U x).comp acc) LinearMap.id
    let Vrest := rest.foldl (fun acc x => (V x).comp acc) LinearMap.id
    have hUrest_unit : IsDoubledUnitary Urest := by
      have hgen : ∀ (xs : List α), (∀ x ∈ xs, IsDoubledUnitary (U x)) →
          IsDoubledUnitary (xs.foldl (fun acc x => (U x).comp acc) LinearMap.id) := by
        intro xs; induction xs with
        | nil => intro _ X Y; rfl
        | cons b bs ihb =>
          intro hxs X Y
          simp only [List.foldl_cons]
          rw [hfold U ((U b).comp LinearMap.id) bs X, hfold U ((U b).comp LinearMap.id) bs Y]
          rw [ihb (fun x hx => hxs x (List.mem_cons_of_mem b hx))]
          exact hxs b (List.mem_cons_self ..) X Y
      exact hgen rest fun x hx => hU x (List.mem_cons_of_mem a hx)
    have hsplit : Urest (U a v) - Vrest (V a v) =
        Urest ((U a - V a) v) + (Urest (V a v) - Vrest (V a v)) := by
      rw [LinearMap.sub_apply, map_sub]; abel
    rw [hsplit]
    have h1 : hsNorm (Urest ((U a - V a) v)) ≤ ε * hsNorm v := by
      rw [hsNorm_isDoubledUnitary hUrest_unit]
      exact le_trans (hsNorm_apply_le (U a - V a) v)
        (mul_le_mul_of_nonneg_right (herr a (List.mem_cons_self ..)) (hsNorm_nonneg_mat v))
    have h2 : hsNorm (Urest (V a v) - Vrest (V a v)) ≤ (rest.length : ℝ) * ε * hsNorm v := by
      have hih := ih (fun x hx => hU x (List.mem_cons_of_mem a hx))
        (fun x hx => hV x (List.mem_cons_of_mem a hx))
        (fun x hx => herr x (List.mem_cons_of_mem a hx)) (V a v)
      rwa [hsNorm_isDoubledUnitary (hV a (List.mem_cons_self ..))] at hih
    calc hsNorm (Urest ((U a - V a) v) + (Urest (V a v) - Vrest (V a v)))
        ≤ hsNorm (Urest ((U a - V a) v)) + hsNorm (Urest (V a v) - Vrest (V a v)) := hsNorm_add_le _ _
      _ ≤ ε * hsNorm v + (rest.length : ℝ) * ε * hsNorm v := add_le_add h1 h2
      _ = ((rest.length : ℝ) + 1) * ε * hsNorm v := by ring

set_option maxHeartbeats 800000 in
/-- **Theorem 1.1 final assertion**: canonical purification preparation `HasPolylogPurificationPrep`
from Lemma 3.2 and Picard–Lindelöf unitary ODE via disjoint ball-unitary color layers. -/
theorem hasPolylogPurificationPrep_from_lem_3_2 {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (LR : LiebRobinsonInputs d q r₀ J)
    (hLem32 : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
        ∀ (x : Site d), x ∈ Λ →
          let Ω (s : ℝ) : Op d q Λ := gibbsPurif (partialInsertionHam I Λ x s)
          ∃ G : ℝ → SuperOp d q Λ,
            (∀ X : Op d q Λ, ContinuousOn (fun s => G s X) (Set.Icc (0 : ℝ) 1)) ∧
            (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Ω (G s (Ω s)) s) ∧
            (∀ s ∈ Set.Icc (0 : ℝ) 1, PreservesHermitian (G s)) ∧
            (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X Y, hsInner (G s X) Y = -hsInner X (G s Y)) ∧
            (∀ r : ℕ, ∃ Gr : ℝ → SuperOp d q Λ,
              (∀ X : Op d q Λ, ContinuousOn (fun s => Gr s X) (Set.Icc (0 : ℝ) 1)) ∧
              (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X Y, hsInner (Gr s X) Y = -hsInner X (Gr s Y)) ∧
              (∀ s ∈ Set.Icc (0 : ℝ) 1,
                SuperOpSupportedIn (ball Λ x r) (Finset.filter_subset _ _) (Gr s) ∧
                superOpHSNorm (G s - Gr s) ≤
                  C * Real.exp (-c * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹))))) :
    HasPolylogPurificationPrep Fam := by
  obtain ⟨C_g, c_g, hCg, hcg, h32⟩ := hLem32
  have hd1 : 1 ≤ d := Fam.hd
  let θ : ℝ := (((6 * d : ℕ) : ℝ))⁻¹
  have hθ_pos : 0 < θ := by positivity
  have hθ_le1 : θ ≤ 1 := by
    dsimp only [θ]; rw [inv_le_one₀ (by positivity)]; exact_mod_cast (by omega : 1 ≤ 6 * d)
  let p_exp : ℕ := 6 * d
  have hp_pos : 0 < p_exp := by omega
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K_r : ℝ := (1 + Real.log (max 1 C_g) / Real.log 2) / c_g
  have hKr_pos : 0 < K_r := by
    have hlogC : 0 ≤ Real.log (max 1 C_g) := Real.log_nonneg (le_max_left _ _)
    positivity
  let k_out : ℝ := ((d * p_exp : ℕ) : ℝ)
  have hk_pos : 0 < k_out := by positivity
  -- Choose `C_out` bounding BOTH `r ≤ C_out * L^k` AND `(2 r + 1)^d ≤ C_out * L^k` for `L = log(2n/ε) ≥ log 2`!
  let A_r : ℝ := K_r ^ p_exp + (Real.log 2) ^ (-((p_exp : ℕ) : ℝ))
  have hAr_pos : 0 < A_r := by positivity
  let C_rad : ℝ := A_r * max 1 ((Real.log 2) ^ (-(k_out - (p_exp : ℝ))))
  let C_dep : ℝ := (2 * A_r + (Real.log 2) ^ (-((p_exp : ℕ) : ℝ))) ^ d
  let C_out : ℝ := max C_rad C_dep
  refine ⟨C_out, k_out, lt_of_lt_of_le (by positivity) (le_max_left _ _), hk_pos, ?_⟩
  intro I Λ hFam D ε hε0 hε1
  have hΛ_ne : Λ.Nonempty := Fam.nonempty_of_mem I Λ hFam
  have hΛ_ge1 : (1 : ℝ) ≤ (Λ.card : ℝ) := by exact_mod_cast hΛ_ne.card_pos
  let L : ℝ := Real.log (2 * (Λ.card : ℝ) / ε)
  have hL_ge : Real.log 2 ≤ L :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε0]; nlinarith)
  have hL_pos : 0 < L := lt_of_lt_of_le hlog2_pos hL_ge
  -- Choose truncation radius `r` so `|Λ| * C_g * exp(-c_g * r ^ θ) ≤ ε`!
  let r : ℕ := Nat.ceil ((K_r * L) ^ p_exp)
  have hr_ge : (K_r * L) ^ p_exp ≤ (r : ℝ) := Nat.le_ceil _
  have hr_le : (r : ℝ) ≤ (K_r * L) ^ p_exp + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hr_err : (Λ.card : ℝ) * C_g * Real.exp (-c_g * (r : ℝ) ^ θ) ≤ ε := by
    have hr_θ : K_r * L ≤ (r : ℝ) ^ θ := by
      have h1 : ((K_r * L) ^ p_exp) ^ θ = K_r * L := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        have hpθ : (p_exp : ℝ) * θ = 1 := by dsimp only [p_exp, θ]; field_simp
        rw [hpθ, Real.rpow_one]
      rw [← h1]
      exact Real.rpow_le_rpow (by positivity) hr_ge hθ_pos.le
    have hlog_bd : Real.log ((Λ.card : ℝ) * C_g / ε) ≤ c_g * (r : ℝ) ^ θ := by
      have h1 : (Λ.card : ℝ) * C_g / ε ≤ max 1 C_g * (2 * (Λ.card : ℝ) / ε) := by
        have hC : C_g ≤ max 1 C_g := le_max_right _ _
        have hdiv : (Λ.card : ℝ) * C_g / ε = C_g * ((Λ.card : ℝ) / ε) := by ring
        rw [hdiv]
        have h2 : (Λ.card : ℝ) / ε ≤ 2 * (Λ.card : ℝ) / ε := by
          rw [div_le_div_iff_of_pos_right hε0]; linarith
        exact mul_le_mul hC h2 (by positivity) (le_trans zero_le_one (le_max_left _ _))
      have hlog1 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne' (by positivity)] at hlog1
      have hlogC : Real.log (max 1 C_g) ≤ (Real.log (max 1 C_g) / Real.log 2) * L := by
        have h1' : 1 ≤ L / Real.log 2 := by rw [one_le_div hlog2_pos]; exact hL_ge
        have hnn : 0 ≤ Real.log (max 1 C_g) := Real.log_nonneg (le_max_left _ _)
        calc Real.log (max 1 C_g) = Real.log (max 1 C_g) * 1 := (mul_one _).symm
          _ ≤ Real.log (max 1 C_g) * (L / Real.log 2) := mul_le_mul_of_nonneg_left h1' hnn
          _ = (Real.log (max 1 C_g) / Real.log 2) * L := by ring
      have hcKr : c_g * (K_r * L) = (1 + Real.log (max 1 C_g) / Real.log 2) * L := by
        dsimp only [K_r]; field_simp
      have hle2 : c_g * (K_r * L) ≤ c_g * (r : ℝ) ^ θ := mul_le_mul_of_nonneg_left hr_θ hcg.le
      nlinarith
    have hexp := Real.exp_le_exp.mpr hlog_bd
    rw [Real.exp_log (by positivity), div_le_iff₀ hε0] at hexp
    have hneg : Real.exp (-c_g * (r : ℝ) ^ θ) = (Real.exp (c_g * (r : ℝ) ^ θ))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hneg, mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
  -- Partition `Λ` into color classes modulo `M := 2 * r + 1`!
  let M : ℕ := 2 * r + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  let colors : Finset (Fin d → ℤ) := Λ.image (colorKey M)
  let classFinsets : List (Finset (Site d)) :=
    colors.toList.map fun col => Λ.filter (fun x => colorKey M x = col)
  let classes : List (List (Site d)) := classFinsets.map Finset.toList
  let centers : List (Site d) := classes.flatten
  -- `centers` is a `Nodup` permutation of `Λ`!
  have hcenters_mem : ∀ x, x ∈ centers ↔ x ∈ Λ := by
    intro x
    simp only [centers, List.mem_flatten, classes, classFinsets, List.mem_map, Finset.mem_toList]
    constructor
    · rintro ⟨cls, ⟨S, ⟨col, _, rfl⟩, rfl⟩, hx⟩
      exact (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).1
    · intro hx
      refine ⟨(Λ.filter (fun z => colorKey M z = colorKey M x)).toList,
        ⟨Λ.filter (fun z => colorKey M z = colorKey M x),
          ⟨colorKey M x, Finset.mem_image_of_mem _ hx, rfl⟩, rfl⟩,
        Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hx, rfl⟩)⟩
  have hcenters_nodup : centers.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨?_, ?_⟩
    · intro cls hcls
      rcases List.mem_map.mp hcls with ⟨S, _, rfl⟩
      exact Finset.nodup_toList S
    · rw [List.pairwise_map]
      have hcol_nd : colors.toList.Nodup := Finset.nodup_toList colors
      rw [List.pairwise_map]
      refine hcol_nd.imp_of_mem ?_
      intro c₁ _ c₂ _ hne
      rw [List.disjoint_iff_ne]
      intro x hx y hy hxy
      subst hxy
      have h1 := (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_toList.mp hy)).2
      exact hne (h1.symm.trans h2)
  -- Build exact site-insertion doubled unitaries `V_exact k` and ball-truncated `V_trunc k` along `centers`!
  let pref : ℕ → Finset (Site d) := fun k => (centers.take k).toFinset
  have hpref_sub : ∀ k, pref k ⊆ Λ := fun k x hx =>
    (hcenters_mem x).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  have hpref_full : pref centers.length = Λ := by
    ext x; simp [pref, hcenters_mem]
  have hpref_zero : pref 0 = ∅ := by simp [pref]
  have hpref_step : ∀ (k : ℕ) (hk : k < centers.length),
      let x := centers[k]
      x ∉ pref k ∧ pref (k + 1) = insert x (pref k) := by
    intro k hk x
    have htake : centers.take (k + 1) = centers.take k ++ [x] := List.take_succ_eq_append_getElem hk
    constructor
    · intro hx_in
      have hmem := List.mem_toFinset.mp hx_in
      obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hmem
      have hlen : (centers.take k).length = k := List.length_take_of_le hk.le
      have hj_k : j < k := by omega
      have hget : centers[j] = centers[k] := by
        rw [List.getElem_take] at hj_eq; exact hj_eq
      have hjk : j = k := (List.Nodup.getElem_inj_iff hcenters_nodup).mp hget
      omega
    · ext z; simp [pref, htake, Finset.mem_insert, or_comm]
  -- Construct `stepPair k` for each `k < centers.length` via Lemma 3.2 + Picard–Lindelöf!
  have hex_step : ∀ k : ℕ, ∃ (Vex Vtr : SuperOp d q Λ),
      IsDoubledUnitary Vex ∧ IsDoubledUnitary Vtr ∧
      (∀ hk : k < centers.length,
        let x := centers[k]
        Vex (gibbsPurif (embedOp (hpref_sub k) (inducedHam I (pref k)))) =
          gibbsPurif (embedOp (hpref_sub (k + 1)) (inducedHam I (pref (k + 1)))) ∧
        SuperOpSupportedIn (ball Λ x r) (Finset.filter_subset _ _) Vtr ∧
        superOpHSNorm (Vex - Vtr) ≤ C_g * Real.exp (-c_g * (r : ℝ) ^ θ)) := by
    intro k
    by_cases hk : k < centers.length
    · let x := centers[k]
      let A := pref (k + 1)
      have hA_sub : A ⊆ Λ := hpref_sub (k + 1)
      have hxA : x ∈ A := by
        dsimp only [A]; rw [(hpref_step k hk).2]; exact Finset.mem_insert_self _ _
      have hA_ne : A.Nonempty := ⟨x, hxA⟩
      have hFamA : Fam.mem I A := Fam.closed_subregion I Λ A hFam hA_sub hA_ne
      obtain ⟨G_A, hG_cont, hG_deriv, hG_herm, hG_skew, hG_loc⟩ := h32 I A hFamA x hxA
      let G_lift : ℝ → SuperOp d q Λ := fun s => liftSuperOp hA_sub (G_A s)
      let Ω_lift : ℝ → Op d q Λ := fun s => gibbsPurif (embedOp hA_sub (partialInsertionHam I A x s))
      have hΩ_eq : ∀ s : ℝ, Ω_lift s =
          embedOp hA_sub (gibbsPurif (partialInsertionHam I A x s)) *
            embedOp Finset.sdiff_subset (bellState (Λ \ A)) :=
        fun s => gibbsPurif_embedOp hA_sub (partialInsertionHam I A x s) (partialInsertionHam_isHermitian I A x s)
      have hΩ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Ω_lift (G_lift s (Ω_lift s)) s := by
        intro s hs
        let embCLM : Op d q A →L[ℝ] Op d q Λ :=
          ({ toFun := fun M => embedOp hA_sub M * embedOp Finset.sdiff_subset (bellState (Λ \ A))
             map_add' := fun M₁ M₂ => by rw [embedOp_add hA_sub, Matrix.add_mul]
             map_smul' := fun c M => by
               change embedOp hA_sub ((c : ℂ) • M) * _ = (c : ℂ) • (embedOp hA_sub M * _)
               rw [embedOp_smul hA_sub (c : ℂ) M, Matrix.smul_mul] } : Op d q A →ₗ[ℝ] Op d q Λ).toContinuousLinearMap
        have hd := embCLM.hasFDerivAt.comp_hasDerivAt s (hG_deriv s hs)
        have heq_f : (fun s => Ω_lift s) = (fun s => embCLM (gibbsPurif (partialInsertionHam I A x s))) :=
          funext hΩ_eq
        have heq_d : embCLM (G_A s (gibbsPurif (partialInsertionHam I A x s))) = G_lift s (Ω_lift s) := by
          rw [hΩ_eq s]
          exact (liftSuperOp_action_11 hA_sub (G_A s) (gibbsPurif (partialInsertionHam I A x s)) (bellState (Λ \ A))).symm
        change HasDerivAt (fun t => Ω_lift t) (G_lift s (Ω_lift s)) s
        rw [heq_f, ← heq_d]; exact hd
      obtain ⟨U_k, Uinv_k, hUk_u, _, _, _, _, _, hUk_map, hUk_loc⟩ :=
        LR.picard_lindelof_unitary_ode Λ x Ω_lift G_lift C_g c_g θ hCg hcg hθ_pos hθ_le1
          (fun X => liftSuperOp_continuousOn hA_sub G_A (Set.Icc (0 : ℝ) 1) hG_cont X)
          hΩ_deriv
          (fun s hs => liftSuperOp_preservesHermitian hA_sub (hG_herm s hs))
          (fun s hs => liftSuperOp_skew hA_sub (hG_skew s hs))
          (fun rad => by
            obtain ⟨Gr, hGr_cont, hGr_skew, hGr_loc⟩ := hG_loc rad
            refine ⟨fun s => liftSuperOp hA_sub (Gr s),
              fun X => liftSuperOp_continuousOn hA_sub Gr (Set.Icc (0 : ℝ) 1) hGr_cont X,
              fun s hs => liftSuperOp_skew hA_sub (hGr_skew s hs),
              fun s hs => ⟨superOpSupportedIn_mono
                ((Finset.filter_subset _ _).trans hA_sub)
                (Finset.filter_subset _ _)
                (fun z hz => Finset.mem_filter.mpr ⟨hA_sub (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2⟩)
                (liftSuperOp_supportedIn_sub (Finset.filter_subset _ _) hA_sub (hGr_loc s hs).1), ?_⟩⟩
            rw [← liftSuperOp_sub hA_sub (G_A s) (Gr s)]
            exact le_trans (superOpHSNorm_liftSuperOp_le hA_sub _) (hGr_loc s hs).2)
      obtain ⟨Vr, _, hVr_u, _, _, _, hVr_sup, _, hVr_err, _⟩ := hUk_loc r
      refine ⟨U_k, Vr, hUk_u, hVr_u, fun hk' => ?_⟩
      refine ⟨?_, hVr_sup, hVr_err⟩
      have h0_eq : Ω_lift 0 = gibbsPurif (embedOp (hpref_sub k) (inducedHam I (pref k))) := by
        dsimp only [Ω_lift]
        have hstep := hpref_step k hk'
        have hpe : A.erase x = pref k := by
          dsimp only [A]; rw [hstep.2, Finset.erase_insert hstep.1]
        have hzero := partialInsertionHam_zero_eq_embedOp I A hxA
        rw [hzero, ← embedOp_trans (Finset.erase_subset x A) hA_sub]
        generalize_proofs hp1 hp2
        revert hp1; rw [hpe]; intro hp1; rfl
      have h1_eq : Ω_lift 1 = gibbsPurif (embedOp (hpref_sub (k + 1)) (inducedHam I (pref (k + 1)))) := by
        dsimp only [Ω_lift, A]; rw [partialInsertionHam_one]
      rw [← h0_eq, ← h1_eq]; exact hUk_map
    · exact ⟨LinearMap.id, LinearMap.id, fun _ _ => rfl, fun _ _ => rfl, fun hk' => absurd hk' hk⟩
  choose Vex Vtr hVex_u hVtr_u hstep_prop using hex_step
  -- Index `centers` by position `posOf x` so we can map sites to gates!
  let idxOf : Site d → ℕ := fun x => centers.idxOf x
  have hidx_lt : ∀ x ∈ Λ, idxOf x < centers.length := fun x hx =>
    List.idxOf_lt_length_of_mem ((hcenters_mem x).mpr hx)
  have hidx_get : ∀ x (hx : x ∈ Λ), centers[idxOf x]'(hidx_lt x hx) = x := fun x hx =>
    List.getElem_idxOf (hidx_lt x hx)
  have hidx_of_get : ∀ (k : ℕ) (hk : k < centers.length), idxOf (centers[k]'hk) = k := fun k hk => by
    have hmem : centers[k]'hk ∈ Λ := (hcenters_mem _).mp (List.getElem_mem hk)
    exact (List.Nodup.getElem_inj_iff hcenters_nodup).mp (hidx_get _ hmem)
  -- Build the `BallUnitaryLayer Λ r` for each color `col ∈ colors.toList`!
  let mkLayer : (Fin d → ℤ) → BallUnitaryLayer (q := q) Λ r := fun col =>
    { centers := Λ.filter (fun x => colorKey M x = col)
      centers_sub := Finset.filter_subset _ _
      radius := fun _ => r
      radius_le := fun _ _ => le_rfl
      disjoint_balls := fun x hx y hy hxy => by
        have hcx := (Finset.mem_filter.mp hx).2
        have hcy := (Finset.mem_filter.mp hy).2
        have hdist : M ≤ l1Dist x y :=
          (proof_core_lattice_and_coloring.2.2.2.2.1 d M hM_pos).1 x y hxy (hcx.trans hcy.symm)
        rw [Finset.disjoint_left]
        intro w hwx hwy
        have hx1 := (Finset.mem_filter.mp hwx).2
        have hy1 := (Finset.mem_filter.mp hwy).2
        have htri := (proof_core_lattice_and_coloring.1 d x w y).2.2.1
        have hsym := (proof_core_lattice_and_coloring.1 d y w w).2.1
        omega
      gate := fun x => Vtr (idxOf x)
      gate_unitary := fun x _ => hVtr_u (idxOf x)
      gate_supported := fun x hx => by
        have hxΛ : x ∈ Λ := (Finset.mem_filter.mp hx).1
        have h := (hstep_prop (idxOf x) (hidx_lt x hxΛ)).2.1
        simpa [hidx_get x hxΛ] using h }
  let circ : BallCircuit (q := q) Λ :=
    { maxRadius := r
      layers := colors.toList.map mkLayer }
  refine ⟨circ, ?_, ?_, ?_⟩
  · -- Depth bound: `circ.depth ≤ M^d = (2r + 1)^d ≤ C_out * L^k_out`!
    have hdep_le : circ.depth ≤ M ^ d := by
      change (colors.toList.map mkLayer).length ≤ M ^ d
      rw [List.length_map, Finset.length_toList]
      exact (proof_core_lattice_and_coloring.2.2.2.2.1 d M hM_pos).2 Λ
    have hM_le : (M : ℝ) ≤ (2 * A_r + (Real.log 2) ^ (-((p_exp : ℕ) : ℝ))) * L ^ p_exp := by
      have h1_le : (1 : ℝ) ≤ (Real.log 2) ^ (-((p_exp : ℕ) : ℝ)) * L ^ p_exp := by
        rw [Real.rpow_neg hlog2_pos.le, Real.rpow_natCast, mul_comm, ← div_eq_mul_inv, one_le_div (pow_pos hlog2_pos _)]
        exact pow_le_pow_left₀ hlog2_pos.le hL_ge p_exp
      have hr_bd : (r : ℝ) ≤ A_r * L ^ p_exp := by
        have h1 : (K_r * L) ^ p_exp = K_r ^ p_exp * L ^ p_exp := mul_pow _ _ _
        dsimp only [A_r]; nlinarith [hr_le, h1_le]
      have hM_cast : (M : ℝ) = 2 * (r : ℝ) + 1 := by dsimp only [M]; push_cast; ring
      nlinarith
    have hLk : (L ^ p_exp) ^ d = L ^ k_out := by
      rw [← pow_mul, ← Real.rpow_natCast]; dsimp only [k_out]; congr 1; push_cast; ring
    calc (circ.depth : ℝ) ≤ ((M ^ d : ℕ) : ℝ) := by exact_mod_cast hdep_le
      _ = (M : ℝ) ^ d := by push_cast; rfl
      _ ≤ ((2 * A_r + (Real.log 2) ^ (-((p_exp : ℕ) : ℝ))) * L ^ p_exp) ^ d :=
          pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le d
      _ = C_dep * L ^ k_out := by rw [mul_pow, hLk]
      _ ≤ C_out * L ^ k_out := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hL_pos.le _)
  · -- Radius bound: `circ.maxRadius = r ≤ C_out * L^k_out`!
    change (r : ℝ) ≤ C_out * L ^ k_out
    have h1_le : (1 : ℝ) ≤ (Real.log 2) ^ (-((p_exp : ℕ) : ℝ)) * L ^ p_exp := by
      rw [Real.rpow_neg hlog2_pos.le, Real.rpow_natCast, mul_comm, ← div_eq_mul_inv, one_le_div (pow_pos hlog2_pos _)]
      exact pow_le_pow_left₀ hlog2_pos.le hL_ge p_exp
    have hr_bd : (r : ℝ) ≤ A_r * L ^ p_exp := by
      have h1 : (K_r * L) ^ p_exp = K_r ^ p_exp * L ^ p_exp := mul_pow _ _ _
      dsimp only [A_r]; nlinarith [hr_le, h1_le]
    have hpow_cmp : L ^ p_exp ≤ max 1 ((Real.log 2) ^ (-(k_out - (p_exp : ℝ)))) * L ^ k_out := by
      have hdiff_nn : 0 ≤ k_out - (p_exp : ℝ) := by
        dsimp only [k_out]
        have : p_exp ≤ d * p_exp := Nat.le_mul_of_pos_left p_exp hd1
        have h' : (p_exp : ℝ) ≤ ((d * p_exp : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have h1 : (Real.log 2) ^ (k_out - (p_exp : ℝ)) ≤ L ^ (k_out - (p_exp : ℝ)) :=
        Real.rpow_le_rpow hlog2_pos.le hL_ge hdiff_nn
      have hinv : (Real.log 2) ^ (-(k_out - (p_exp : ℝ))) * L ^ (k_out - (p_exp : ℝ)) ≥ 1 := by
        rw [ge_iff_le, Real.rpow_neg hlog2_pos.le, mul_comm, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hlog2_pos _)]
        exact h1
      have hadd : L ^ (p_exp : ℝ) * L ^ (k_out - (p_exp : ℝ)) = L ^ k_out := by
        rw [← Real.rpow_add hL_pos]; congr 1; ring
      calc L ^ p_exp = L ^ (p_exp : ℝ) * 1 := by rw [Real.rpow_natCast, mul_one]
        _ ≤ L ^ (p_exp : ℝ) * ((Real.log 2) ^ (-(k_out - (p_exp : ℝ))) * L ^ (k_out - (p_exp : ℝ))) :=
            mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hL_pos.le _)
        _ = (Real.log 2) ^ (-(k_out - (p_exp : ℝ))) * L ^ k_out := by rw [← hadd]; ring
        _ ≤ max 1 ((Real.log 2) ^ (-(k_out - (p_exp : ℝ)))) * L ^ k_out :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hL_pos.le _)
    calc (r : ℝ) ≤ A_r * L ^ p_exp := hr_bd
      _ ≤ A_r * (max 1 ((Real.log 2) ^ (-(k_out - (p_exp : ℝ)))) * L ^ k_out) :=
          mul_le_mul_of_nonneg_left hpow_cmp hAr_pos.le
      _ = C_rad * L ^ k_out := by dsimp only [C_rad]; ring
      _ ≤ C_out * L ^ k_out := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hL_pos.le _)
  · -- Accuracy bound: `hsNorm (applyCircuit circ (bellState Λ) - gibbsPurif D) ≤ ε`!
    -- Show `applyCircuit circ v = (centers.foldl (fun acc x => (Vtr (idxOf x)).comp acc) LinearMap.id) v`!
    have hcirc_eq : ∀ v : Op d q Λ,
        applyCircuit circ v =
          (centers.foldl (fun acc x => (Vtr (idxOf x)).comp acc) LinearMap.id) v := by
      intro v
      have hfold_comp : ∀ (Ls : List (List (Site d))) (acc : SuperOp d q Λ) (w : Op d q Λ),
          Ls.foldl (fun a cls => cls.foldl (fun b x => (Vtr (idxOf x)).comp b) LinearMap.id a) (acc w) =
            (Ls.flatten.foldl (fun b x => (Vtr (idxOf x)).comp b) acc) w := by
        intro Ls; induction Ls with
        | nil => intro acc w; rfl
        | cons cls rest ih =>
          intro acc w
          simp only [List.foldl_cons, List.flatten_cons, List.foldl_append]
          have hstep : ∀ (xs : List (Site d)) (b : SuperOp d q Λ) (u : Op d q Λ),
              (xs.foldl (fun c x => (Vtr (idxOf x)).comp c) LinearMap.id) (b u) =
                (xs.foldl (fun c x => (Vtr (idxOf x)).comp c) b) u := by
            intro xs; induction xs with
            | nil => intro b u; rfl
            | cons y ys ihy =>
              intro b u; simp only [List.foldl_cons]
              rw [← ihy ((Vtr (idxOf y)).comp LinearMap.id) (b u), ← ihy ((Vtr (idxOf y)).comp b) u]
              rfl
          rw [hstep cls acc w]
          exact ih (cls.foldl (fun b x => (Vtr (idxOf x)).comp b) acc) w
      have hmap_eq : applyCircuit circ v =
          classes.foldl (fun a cls => cls.foldl (fun b x => (Vtr (idxOf x)).comp b) LinearMap.id a) v := by
        dsimp only [applyCircuit, circ, classes, classFinsets]
        rw [List.foldl_map, List.foldl_map, List.foldl_map]
        rfl
      rw [hmap_eq]
      exact hfold_comp classes LinearMap.id v
    -- Show exact product maps `bellState Λ` to `gibbsPurif D`!
    have hexact_map : (centers.foldl (fun acc x => (Vex (idxOf x)).comp acc) LinearMap.id) (bellState Λ) =
        gibbsPurif D := by
      have hind : ∀ k : ℕ, k ≤ centers.length →
          ((centers.take k).foldl (fun acc x => (Vex (idxOf x)).comp acc) LinearMap.id) (bellState Λ) =
            gibbsPurif (embedOp (hpref_sub k) (inducedHam I (pref k))) := by
        intro k; induction k with
        | zero =>
          intro _
          simp only [List.take_zero, List.foldl_nil, LinearMap.id_apply]
          have h0 : embedOp (hpref_sub 0) (inducedHam I (pref 0)) = 0 := by
            have hpe : pref 0 = ∅ := hpref_zero
            generalize_proofs hp; revert hp; rw [hpe]; intro hp
            rw [inducedHam_empty, embedOp_zero]
          rw [h0, gibbsPurif_zero_eq_bellState]
        | succ k ih =>
          intro hk1
          have hk : k < centers.length := Nat.lt_of_succ_le hk1
          rw [List.take_succ_eq_append_getElem hk, List.foldl_append, List.foldl_cons, List.foldl_nil]
          simp only [LinearMap.comp_apply]
          rw [ih hk.le, hidx_of_get k hk]
          exact (hstep_prop k hk).1
      have hfull := hind centers.length le_rfl
      rw [List.take_length] at hfull
      rw [hfull]
      have hD_eq : embedOp (hpref_sub centers.length) (inducedHam I (pref centers.length)) = D := by
        generalize_proofs hp; revert hp; rw [hpref_full]; intro hp
        ext a b; simp only [embedOp, Matrix.of_apply]
        rw [ite_eq_left_iff.mpr (fun h => absurd (fun i hi => absurd i.2 hi) h)]
      rw [hD_eq]
    rw [hcirc_eq, ← hexact_map]
    have htele := foldl_doubledUnitary_sub_le centers
      (fun x => Vtr (idxOf x)) (fun x => Vex (idxOf x))
      (fun x _ => hVtr_u (idxOf x)) (fun x _ => hVex_u (idxOf x))
      (C_g * Real.exp (-c_g * (r : ℝ) ^ θ)) (by positivity)
      (fun x hx => by
        have hxΛ := (hcenters_mem x).mp hx
        have h := (hstep_prop (idxOf x) (hidx_lt x hxΛ)).2.2
        rw [show Vtr (idxOf x) - Vex (idxOf x) = -(Vex (idxOf x) - Vtr (idxOf x)) by abel,
          superOpHSNorm_neg]
        exact h)
      (bellState Λ)
    have hlen_eq : centers.length = Λ.card := by
      have h1 : centers.toFinset = Λ := by ext x; simp [hcenters_mem]
      rw [← h1, List.toFinset_card_of_nodup hcenters_nodup]
    have hbell1 : hsNorm (bellState (d := d) (q := q) Λ) = 1 := by
      unfold bellState
      rw [hsNorm_smul]
      have h1 : hsNorm (1 : Op d q Λ) = Real.sqrt ((2 : ℝ) ^ (q * Λ.card)) := by
        unfold hsNorm
        rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.trace_one, Fintype.card_pi,
          Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← pow_mul]
        congr 1
        rw [show (((2 ^ (q * Λ.card) : ℕ) : ℂ)) = (((2 : ℝ) ^ (q * Λ.card) : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_re]
      rw [h1, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
      exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [hlen_eq, hbell1, mul_one] at htele
    exact le_trans htele (by linarith [hr_err])

end PurificationPrep

section Theorem11Main

/-- **Proof of Theorem 1.1 (Main Equivalence and Canonical Purification Preparation)**
from Theorem 7.2 and Lemma 3.2. -/
theorem thm_1_1_equivalence_and_preparation_from_inputs {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (LR : LiebRobinsonInputs d q r₀ J) (FA : ClassicalFourierInputs)
    (QI : QuantumInfoInputs d q) (CDL : CitedCKGAndCDL d q r₀ J)
    (hThm72 : HasExpScreening Fam → HasUniformTensorL2LSI Fam ∧ HasUniformMLSI Fam)
    (hLem32 : HasExpScreening Fam →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
          ∀ (x : Site d), x ∈ Λ →
            let Ω (s : ℝ) : Op d q Λ := gibbsPurif (partialInsertionHam I Λ x s)
            ∃ G : ℝ → SuperOp d q Λ,
              (∀ X : Op d q Λ, ContinuousOn (fun s => G s X) (Set.Icc (0 : ℝ) 1)) ∧
              (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Ω (G s (Ω s)) s) ∧
              (∀ s ∈ Set.Icc (0 : ℝ) 1, PreservesHermitian (G s)) ∧
              (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X Y, hsInner (G s X) Y = -hsInner X (G s Y)) ∧
              (∀ r : ℕ, ∃ Gr : ℝ → SuperOp d q Λ,
                (∀ X : Op d q Λ, ContinuousOn (fun s => Gr s X) (Set.Icc (0 : ℝ) 1)) ∧
                (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X Y, hsInner (Gr s X) Y = -hsInner X (Gr s Y)) ∧
                (∀ s ∈ Set.Icc (0 : ℝ) 1,
                  SuperOpSupportedIn (ball Λ x r) (Finset.filter_subset _ _) (Gr s) ∧
                  superOpHSNorm (G s - Gr s) ≤
                    C * Real.exp (-c * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹))))) :
    ((HasExpScreening Fam ↔ HasUniformL2LSI Fam) ∧
     (HasUniformL2LSI Fam ↔ HasUniformTensorL2LSI Fam) ∧
     (HasUniformTensorL2LSI Fam ↔ HasUniformMLSI Fam) ∧
     (HasUniformMLSI Fam ↔ HasLogTraceMixing Fam)) ∧
    (HasExpScreening Fam → HasPolylogPurificationPrep Fam) := by
  have h12 : HasExpScreening Fam → HasUniformL2LSI Fam :=
    fun h => hasUniformTensorL2LSI_to_hasUniformL2LSI (hThm72 h).1
  have h24 : HasUniformL2LSI Fam → HasLogTraceMixing Fam :=
    hasUniformL2LSI_to_hasLogTraceMixing CDL
  have h34 : HasUniformMLSI Fam → HasLogTraceMixing Fam :=
    hasUniformMLSI_to_hasLogTraceMixing QI CDL
  have h41 : HasLogTraceMixing Fam → HasExpScreening Fam :=
    hasLogTraceMixing_to_hasExpScreening LR FA CDL
  refine ⟨⟨⟨h12, fun h => h41 (h24 h)⟩,
           ⟨fun h => (hThm72 (h41 (h24 h))).1, hasUniformTensorL2LSI_to_hasUniformL2LSI⟩,
           ⟨fun h => (hThm72 (h41 (h24 (hasUniformTensorL2LSI_to_hasUniformL2LSI h)))).2,
            fun h => (hThm72 (h41 (h34 h))).1⟩,
           ⟨h34, fun h => (hThm72 (h41 h)).2⟩⟩,
          fun h => hasPolylogPurificationPrep_from_lem_3_2 Fam LR (hLem32 h)⟩

end Theorem11Main

end QuantumThermalization
