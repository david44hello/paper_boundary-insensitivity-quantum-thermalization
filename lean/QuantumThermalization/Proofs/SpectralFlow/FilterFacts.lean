-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Core.FactPackages
import all QuantumThermalization.Proofs.Lemma32
import QuantumThermalization.Proofs.ExteriorCut

/-! # The Hastings-Wen filter: norm, continuity, derivative of the exponential, embedding -/

public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma line_isHermitian {M V : Matrix n n ℂ} (hM : M.IsHermitian) (hV : V.IsHermitian)
    (t : ℝ) : (M + (t : ℂ) • V).IsHermitian := by
  refine hM.add ?_
  change ((t : ℂ) • V)ᴴ = _
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hV.eq]

private lemma hwFilter_integrand_integrable {M : Matrix n n ℂ} (hM : M.IsHermitian)
    (V : Matrix n n ℂ) : MeasureTheory.Integrable (fun u : ℝ =>
      (hwDensity u : ℂ) • alphaConj M (Complex.I * (u : ℂ)) V) := by
  refine (hwDensity_integrable_32.mul_const (opNorm V)).mono'
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable
      hwDensity_integrable_32.aestronglyMeasurable).smul
      (continuous_alphaConj_imag M V).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun u => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hwDensity_nonneg_32 u)]
  exact mul_le_mul_of_nonneg_left (opNorm_alphaConj_imag_le hM u V) (hwDensity_nonneg_32 u)

theorem hwFilter_line_isHermitian {M V : Matrix n n ℂ} (hM : M.IsHermitian) (hV : V.IsHermitian)
    (t : ℝ) : (hwFilter (M + (t : ℂ) • V) V).IsHermitian :=
  hwFilter_isHermitian (line_isHermitian hM hV t) hV

theorem opNorm_hwFilter_line_le (FA : HyperbolicFourierFacts) {M V : Matrix n n ℂ}
    (hM : M.IsHermitian) (hV : V.IsHermitian) (t : ℝ) :
    opNorm (hwFilter (M + (t : ℂ) • V) V) ≤ opNorm V :=
  opNorm_hwFilter_le FA (line_isHermitian hM hV t)

theorem continuous_hwFilter_line (_FA : HyperbolicFourierFacts) {M V : Matrix n n ℂ}
    (hM : M.IsHermitian) (hV : V.IsHermitian) :
    Continuous (fun t : ℝ => hwFilter (M + (t : ℂ) • V) V) := by
  refine MeasureTheory.continuous_of_dominated (bound := fun u => hwDensity u * opNorm V) ?_ ?_
    (hwDensity_integrable_32.mul_const _) ?_
  · intro t
    exact (hwFilter_integrand_integrable (line_isHermitian hM hV t) V).aestronglyMeasurable
  · intro t
    filter_upwards with u
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hwDensity_nonneg_32 u)]
    exact mul_le_mul_of_nonneg_left (opNorm_alphaConj_imag_le (line_isHermitian hM hV t) u V)
      (hwDensity_nonneg_32 u)
  · filter_upwards with u
    unfold alphaConj
    have hbase : Continuous (fun t : ℝ => M + (t : ℂ) • V) :=
      continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
    have harg1 : Continuous (fun t : ℝ => (Complex.I * (u : ℂ)) • (M + (t : ℂ) • V)) :=
      (continuous_const : Continuous (fun _ : ℝ => Complex.I * (u : ℂ))).smul hbase
    have harg2 : Continuous (fun t : ℝ => (-(Complex.I * (u : ℂ))) • (M + (t : ℂ) • V)) :=
      (continuous_const : Continuous (fun _ : ℝ => -(Complex.I * (u : ℂ)))).smul hbase
    exact (continuous_const : Continuous (fun _ : ℝ => (hwDensity u : ℂ))).smul
      ((((continuous_matExp_32 (n := n)).comp harg1).mul continuous_const).mul
        ((continuous_matExp_32 (n := n)).comp harg2))

theorem hasDerivAt_matExp_neg_line (FA : HyperbolicFourierFacts) {M V : Matrix n n ℂ}
    (hM : M.IsHermitian) (hV : V.IsHermitian) (t : ℝ) :
    HasDerivAt (fun s : ℝ => matExp (-(M + (s : ℂ) • V)))
      ((-(1 / 2 : ℂ)) • (hwFilter (M + (t : ℂ) • V) V * matExp (-(M + (t : ℂ) • V)) +
        matExp (-(M + (t : ℂ) • V)) * hwFilter (M + (t : ℂ) • V) V)) t := by
  set X : Matrix n n ℂ := M + (t : ℂ) • V with hX
  have hXh : X.IsHermitian := line_isHermitian hM hV t
  have hD : ((2 : ℂ) • X).IsHermitian := by
    change ((2 : ℂ) • X)ᴴ = _
    rw [Matrix.conjTranspose_smul, hXh.eq]
    simp
  have hhalf : (((1 / 2 : ℝ) : ℂ)) • ((2 : ℂ) • X) = X := by
    rw [smul_smul]; norm_num
  have hneg : (((-(1 / 2 : ℝ) : ℝ) : ℂ)) • ((2 : ℂ) • X) = -X := by
    rw [smul_smul, ← neg_one_smul ℂ X]; congr 1; push_cast; ring
  have key := hwFilter_half_anticomm_eq_duhamel FA (V := V) hD
  rw [hhalf, hneg] at key
  have hder := hasDerivAt_matExp_affine (-M) (-V) t
  have hfun : (fun s : ℝ => matExp (-(M + (s : ℂ) • V))) =
      fun s : ℝ => matExp (-M + (s : ℂ) • (-V)) := by
    funext s; congr 1; rw [smul_neg, neg_add]
  have hline : -M + (t : ℂ) • (-V) = -X := by rw [hX, smul_neg, neg_add]
  rw [hfun]
  refine hder.congr_deriv ?_
  rw [hline]
  have hint : (fun u : ℝ => matExp ((u : ℂ) • (-X)) * (-V) *
        matExp (((1 - u : ℝ) : ℂ) • (-X))) =
      fun u : ℝ => -(matExp (((-(u / 2) : ℝ) : ℂ) • ((2 : ℂ) • X)) * V *
        matExp (((-((1 - u) / 2) : ℝ) : ℂ) • ((2 : ℂ) • X))) := by
    funext u
    have h1 : (u : ℂ) • (-X) = ((-(u / 2) : ℝ) : ℂ) • ((2 : ℂ) • X) := by
      rw [smul_smul, smul_neg, ← neg_smul]; congr 1; push_cast; ring
    have h2 : ((1 - u : ℝ) : ℂ) • (-X) = ((-((1 - u) / 2) : ℝ) : ℂ) • ((2 : ℂ) • X) := by
      rw [smul_smul, smul_neg, ← neg_smul]; congr 1; push_cast; ring
    rw [h1, h2, Matrix.mul_neg, Matrix.neg_mul]
  rw [hint, intervalIntegral.integral_neg, key, ← neg_smul]
  congr 1
  push_cast; ring

theorem hwFilter_embedOp (_FA : HyperbolicFourierFacts) {d q : ℕ} {B Λ : Finset (Site d)}
    (hB : B ⊆ Λ) {M V : Op d q B} (hM : M.IsHermitian) (_hV : V.IsHermitian) :
    hwFilter (embedOp hB M) (embedOp hB V) = embedOp hB (hwFilter M V) := by
  let embCLM : Op d q B →L[ℂ] Op d q Λ :=
    ({ toFun := embedOp hB, map_add' := embedOp_add hB,
       map_smul' := embedOp_smul hB } : Op d q B →ₗ[ℂ] Op d q Λ).toContinuousLinearMap
  change _ = embCLM (∫ u : ℝ, _)
  rw [← embCLM.integral_comp_comm (hwFilter_integrand_integrable hM V)]
  unfold hwFilter
  congr 1
  funext u
  change _ = embedOp hB ((hwDensity u : ℂ) • alphaConj M (Complex.I * (u : ℂ)) V)
  rw [embedOp_smul, alphaConj_embedOp]

end QuantumThermalization
