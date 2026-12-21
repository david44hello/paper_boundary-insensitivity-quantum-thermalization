-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Defs.GaussianCKG
public import QuantumThermalization.Defs.ExternalInputs
import QuantumThermalization.Proofs.LatticeCore
import QuantumThermalization.Proofs.SpinAlgebraProps
import QuantumThermalization.Proofs.GibbsBounds
import QuantumThermalization.Proofs.MatrixTraceProps
import QuantumThermalization.Proofs.SitewiseWiring
import QuantumThermalization.Proofs.SuperOpNorms
import QuantumThermalization.Proofs.ExteriorCut
import QuantumThermalization.Proofs.CKGIntegralRep
import QuantumThermalization.Proofs.SemigroupDuhamel
import QuantumThermalization.Proofs.Lemma12
import QuantumThermalization.Proofs.Lemma21
import QuantumThermalization.Proofs.Lemma22
import QuantumThermalization.Proofs.Theorem33

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Lemma 3.2 (Local infinitesimal lift)

Proves `lem_3_2_local_infinitesimal_lift_proved` against the locked Gate 1 signature:
1. Exact derivative `∂_s Ω(s) = M(s) Ω(s)` via Duhamel differentiation of `e^{-D(s)/2}`,
   the Hastings–Wen filter `hwFilter ((1/2) • D(s)) V_x`, and Fubini with `FA.tanh_fourier_integral`;
2. Vectorization (`vecMat32`/`unvecMat32`), Hermiticity symmetrization `conjSuperOp`,
   and continuous PSD resolvent calculus `Q = α (A + α I)⁻¹`, `P = I - Q`;
3. Symmetrized local CKG Dirichlet operators `siteDirOp` and `ballDirOp`, with uniform
   norm bounds, continuity in `s`, exact `gibbsPurif` annihilation, and exponential ball-cut
   from Lemma 1.2;
4. Low-energy matrix-element bound `superOpHSNorm (Q_R ∘ M ∘ Q_R) ≤ C_low exp(-c_low R)`
   from Lemma 2.1 + Lemma 2.2 + 4-term polarization;
5. Dyadic multiscale telescoping `R_0 = M`, `R_{k+1} = Q_k R_k Q_k`, `G_k = [P_k, R_k]`,
   and final rank-2 tail `G_K`, yielding continuous skew-adjoint Hermiticity-preserving `G(s)`
   and ball-supported approximants `Gr(s)` with exact stretched-exponential error `r^{1/(6d)}`.
-/

public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### Section 1: `hwDensity` Fourier transform and exact derivative `∂_s Ω(s) = M(s) Ω(s)` -/

section HWFourierAndDeriv

private lemma sinh_pos_32 {y : ℝ} (hy : 0 < y) : 0 < Real.sinh y := by
  rw [Real.sinh_eq]
  linarith [Real.exp_lt_exp.mpr (show -y < y by linarith)]

private lemma hasDerivAt_sinh_32 (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  have h1 : HasDerivAt (fun t : ℝ => (Real.exp t - Real.exp (-t)) / 2)
      ((Real.exp x - Real.exp (-x) * (-1)) / 2) x :=
    ((Real.hasDerivAt_exp x).sub ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).div_const 2
  have hfun : (fun t : ℝ => (Real.exp t - Real.exp (-t)) / 2) = Real.sinh :=
    funext fun t => (Real.sinh_eq t).symm
  rw [hfun] at h1
  refine h1.congr_deriv ?_; rw [Real.cosh_eq]; ring

private lemma hasDerivAt_cosh_32 (x : ℝ) : HasDerivAt Real.cosh (Real.sinh x) x := by
  have h1 : HasDerivAt (fun t : ℝ => (Real.exp t + Real.exp (-t)) / 2)
      ((Real.exp x + Real.exp (-x) * (-1)) / 2) x :=
    ((Real.hasDerivAt_exp x).add ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).div_const 2
  have hfun : (fun t : ℝ => (Real.exp t + Real.exp (-t)) / 2) = Real.cosh :=
    funext fun t => (Real.cosh_eq t).symm
  rw [hfun] at h1
  refine h1.congr_deriv ?_; rw [Real.sinh_eq]; ring

private lemma continuous_matExp_32 {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (matExp : Matrix n n ℂ → Matrix n n ℂ) := by
  letI : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ (Matrix n n ℂ)
  exact NormedSpace.exp_continuous

private lemma continuous_det_32 {m : Type*} [Fintype m] [DecidableEq m] :
    Continuous (Matrix.det : Matrix m m ℂ → ℂ) := by
  have heq : (Matrix.det : Matrix m m ℂ → ℂ) =
      fun M => ∑ σ : Equiv.Perm m, (Equiv.Perm.sign σ : ℂ) * ∏ i : m, M (σ i) i := by
    funext M; rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine continuous_finsetSum _ fun σ _ => continuous_const.mul ?_
  exact continuous_finsetProd _ fun i _ => (continuous_apply i).comp (continuous_apply (σ i))

private lemma hwDensity_nonneg_32 (u : ℝ) : 0 ≤ hwDensity u := by
  unfold hwDensity
  by_cases hu : u = 0
  · subst hu; simp
  · have hpos : 0 < Real.pi * |u| / 2 := by
      have := abs_pos.mpr hu; have := Real.pi_pos; positivity
    have hsh := sinh_pos_32 hpos
    have hgt : Real.sinh (Real.pi * |u| / 2) < Real.cosh (Real.pi * |u| / 2) := by
      rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-(Real.pi * |u| / 2))]
    exact mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hsh).mpr hgt.le))

private lemma hwDensity_le_exp_32 {u : ℝ} (hu : 1 ≤ |u|) :
    hwDensity u ≤ (8 / Real.pi) * Real.exp (-Real.pi * |u|) := by
  unfold hwDensity
  set x : ℝ := Real.pi * |u| / 2
  have hx : 1 ≤ x := by
    have hpi : (2 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_three
    dsimp only [x]; nlinarith
  have hsh := sinh_pos_32 (by linarith : 0 < x)
  have hlog : Real.log (Real.cosh x / Real.sinh x) ≤ Real.cosh x / Real.sinh x - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (Real.cosh_pos x) hsh)
  have hdiff : Real.cosh x / Real.sinh x - 1 =
      2 * Real.exp (-2 * x) / (1 - Real.exp (-2 * x)) := by
    rw [Real.cosh_eq, Real.sinh_eq]
    have h1 : Real.exp x - Real.exp (-x) ≠ 0 := by
      have : 0 < Real.exp x - Real.exp (-x) := by
        linarith [Real.exp_lt_exp.mpr (show -x < x by linarith)]
      exact this.ne'
    have h2 : 1 - Real.exp (-2 * x) ≠ 0 := by
      linarith [Real.exp_lt_one_iff.mpr (show -2 * x < 0 by linarith)]
    have hratio : Real.exp (-2 * x) = Real.exp (-x) / Real.exp x := by
      rw [eq_div_iff (Real.exp_pos x).ne', ← Real.exp_add]; congr 1; ring
    rw [hratio] at h2 ⊢; field_simp; ring
  have he2 : Real.exp (-2 * x) ≤ 1 / 2 := by
    have h3 : (3 : ℝ) ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
    have hinv : Real.exp (-2 * x) = (Real.exp (2 * x))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hinv, inv_le_iff_one_le_mul₀ (Real.exp_pos (2 * x))]; linarith
  have hbound : Real.cosh x / Real.sinh x - 1 ≤ 4 * Real.exp (-2 * x) := by
    rw [hdiff]
    calc 2 * Real.exp (-2 * x) / (1 - Real.exp (-2 * x))
        ≤ 2 * Real.exp (-2 * x) / (1 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      _ = 4 * Real.exp (-2 * x) := by ring
  have h2x : -2 * x = -Real.pi * |u| := by dsimp only [x]; ring
  rw [h2x] at hbound
  have hpi : 0 < Real.pi := Real.pi_pos
  calc (2 / Real.pi) * Real.log (Real.cosh x / Real.sinh x)
      ≤ (2 / Real.pi) * (4 * Real.exp (-Real.pi * |u|)) :=
        mul_le_mul_of_nonneg_left (le_trans hlog hbound) (by positivity)
    _ = (8 / Real.pi) * Real.exp (-Real.pi * |u|) := by ring

private lemma hwDensity_le_rpow_32 {u : ℝ} (hu0 : 0 < |u|) (hu1 : |u| ≤ 1) :
    hwDensity u ≤
      ((4 / Real.pi) * Real.sqrt (4 * Real.exp 2 / Real.pi)) * |u| ^ (-(1 / 2 : ℝ)) := by
  unfold hwDensity
  set x : ℝ := Real.pi * |u| / 2
  have hx_pos : 0 < x := by have := Real.pi_pos; positivity
  have hx_le2 : x ≤ 2 := by have := Real.pi_lt_four; dsimp only [x]; nlinarith
  have hsh_ge : x / 2 ≤ Real.sinh x := by
    rw [Real.sinh_eq]
    have h1 := Real.add_one_le_exp x
    have h2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hch_le : Real.cosh x ≤ Real.exp 2 := by
    rw [Real.cosh_eq]
    have h1 : Real.exp x ≤ Real.exp 2 := Real.exp_le_exp.mpr hx_le2
    have h2 : Real.exp (-x) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hratio : Real.cosh x / Real.sinh x ≤ (4 * Real.exp 2 / Real.pi) / |u| := by
    have h1 : Real.cosh x / Real.sinh x ≤ Real.exp 2 / (x / 2) :=
      div_le_div₀ (Real.exp_pos 2).le hch_le (by linarith) hsh_ge
    have h2 : Real.exp 2 / (x / 2) = (4 * Real.exp 2 / Real.pi) / |u| := by
      dsimp only [x]; have := Real.pi_pos.ne'; have := hu0.ne'; field_simp; ring
    linarith
  have hz_pos : 0 < Real.cosh x / Real.sinh x :=
    div_pos (Real.cosh_pos x) (sinh_pos_32 hx_pos)
  have hlog_sqrt : Real.log (Real.cosh x / Real.sinh x) ≤
      2 * Real.sqrt (Real.cosh x / Real.sinh x) := by
    have h1 : Real.log (Real.cosh x / Real.sinh x) =
        2 * Real.log (Real.sqrt (Real.cosh x / Real.sinh x)) := by
      rw [← Real.sq_sqrt hz_pos.le, Real.log_pow]; norm_num
    linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hz_pos)]
  have hsqrt_le : Real.sqrt (Real.cosh x / Real.sinh x) ≤
      Real.sqrt (4 * Real.exp 2 / Real.pi) * |u| ^ (-(1 / 2 : ℝ)) := by
    calc Real.sqrt (Real.cosh x / Real.sinh x)
        ≤ Real.sqrt ((4 * Real.exp 2 / Real.pi) / |u|) := Real.sqrt_le_sqrt hratio
      _ = Real.sqrt (4 * Real.exp 2 / Real.pi) / Real.sqrt |u| := Real.sqrt_div (by positivity) |u|
      _ = Real.sqrt (4 * Real.exp 2 / Real.pi) * |u| ^ (-(1 / 2 : ℝ)) := by
          rw [div_eq_mul_inv, Real.sqrt_eq_rpow |u|, ← Real.rpow_neg hu0.le]
  calc (2 / Real.pi) * Real.log (Real.cosh x / Real.sinh x)
      ≤ (2 / Real.pi) * (2 * (Real.sqrt (4 * Real.exp 2 / Real.pi) * |u| ^ (-(1 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left (le_trans hlog_sqrt (by linarith)) (by positivity)
    _ = ((4 / Real.pi) * Real.sqrt (4 * Real.exp 2 / Real.pi)) * |u| ^ (-(1 / 2 : ℝ)) := by ring

private lemma hwDensity_integrable_32 : MeasureTheory.Integrable hwDensity := by
  let C0 : ℝ := (4 / Real.pi) * Real.sqrt (4 * Real.exp 2 / Real.pi)
  let g : ℝ → ℝ := fun u =>
    if |u| ≤ 1 then C0 * |u| ^ (-(1 / 2 : ℝ)) else (8 / Real.pi) * Real.exp (-Real.pi * |u|)
  have hg_int : MeasureTheory.Integrable g := by
    have hIoc : MeasureTheory.IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).1
    have hIcc_pos : MeasureTheory.IntegrableOn (fun u : ℝ => |u| ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) :=
      hIoc.congr_fun (fun u hu => by rw [abs_of_pos hu.1]) measurableSet_Ioc
    have hIco_neg : MeasureTheory.IntegrableOn (fun u : ℝ => |u| ^ (-(1 / 2 : ℝ))) (Set.Ico (-1) 0) := by
      have hneg := hIcc_pos.comp_neg
      have himg : -Set.Ioc (0 : ℝ) 1 = Set.Ico (-1 : ℝ) 0 := by
        ext u; simp only [Set.mem_neg, Set.mem_Ioc, Set.mem_Ico]
        constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      rw [himg] at hneg
      exact hneg.congr_fun (fun u _ => by simp [abs_neg]) measurableSet_Ico
    have hIcc : MeasureTheory.IntegrableOn (fun u : ℝ => |u| ^ (-(1 / 2 : ℝ))) (Set.Icc (-1) 1) := by
      have hunion : Set.Icc (-1 : ℝ) 1 = (Set.Ico (-1 : ℝ) 0 ∪ Set.Ioc 0 1) ∪ {0} := by
        ext u; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ico, Set.mem_Ioc, Set.mem_singleton_iff]
        constructor
        · rintro ⟨h1, h2⟩; rcases lt_trichotomy u 0 with h | rfl | h
          · exact Or.inl (Or.inl ⟨h1, h⟩)
          · exact Or.inr rfl
          · exact Or.inl (Or.inr ⟨h, h2⟩)
        · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | rfl) <;> constructor <;> linarith
      rw [hunion]
      exact (hIco_neg.union hIcc_pos).union (MeasureTheory.integrableOn_singleton (hx := by simp))
    have hIcc_mul : MeasureTheory.IntegrableOn (fun u : ℝ => C0 * |u| ^ (-(1 / 2 : ℝ))) (Set.Icc (-1) 1) :=
      hIcc.const_mul C0
    have hIoi_abs : MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (-Real.pi * |u|)) (Set.Ioi 1) :=
      (integrableOn_exp_mul_Ioi (a := -Real.pi) (by linarith [Real.pi_pos]) 1).congr_fun
        (fun u hu => by rw [abs_of_pos (lt_trans zero_lt_one hu)]) measurableSet_Ioi
    have hIio_abs : MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (-Real.pi * |u|)) (Set.Iio (-1)) := by
      have hneg := hIoi_abs.comp_neg
      have himg : -Set.Ioi (1 : ℝ) = Set.Iio (-1 : ℝ) := by
        ext u; simp only [Set.mem_neg, Set.mem_Ioi, Set.mem_Iio]; constructor <;> intro h <;> linarith
      rw [himg] at hneg
      exact hneg.congr_fun (fun u _ => by simp [abs_neg]) measurableSet_Iio
    have hcompl : MeasureTheory.IntegrableOn (fun u : ℝ => (8 / Real.pi) * Real.exp (-Real.pi * |u|))
        (Set.Icc (-1 : ℝ) 1)ᶜ := by
      have heq : (Set.Icc (-1 : ℝ) 1)ᶜ = Set.Iio (-1 : ℝ) ∪ Set.Ioi 1 := by
        ext u; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
        push Not; constructor
        · intro h; by_cases h1 : u < -1; exact Or.inl h1; exact Or.inr (h (by linarith))
        · rintro (h | h) h1 <;> linarith
      rw [heq]; exact (hIio_abs.union hIoi_abs).const_mul (8 / Real.pi)
    have hset : {u : ℝ | |u| ≤ 1} = Set.Icc (-1 : ℝ) 1 := by ext u; simp [abs_le]
    have hg_ind : g = (Set.Icc (-1 : ℝ) 1).indicator (fun u => C0 * |u| ^ (-(1 / 2 : ℝ))) +
        (Set.Icc (-1 : ℝ) 1)ᶜ.indicator (fun u => (8 / Real.pi) * Real.exp (-Real.pi * |u|)) := by
      funext u; dsimp only [g]
      by_cases hu : |u| ≤ 1
      · have hmem : u ∈ Set.Icc (-1 : ℝ) 1 := by rw [← hset]; exact hu
        simp [hu, Set.indicator_of_mem hmem, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem)]
      · have hmem : u ∉ Set.Icc (-1 : ℝ) 1 := by rw [← hset]; exact hu
        simp [hu, Set.indicator_of_notMem hmem, Set.indicator_of_mem (Set.mem_compl hmem)]
    rw [hg_ind]
    exact (hIcc_mul.integrable_indicator measurableSet_Icc).add
      (hcompl.integrable_indicator measurableSet_Icc.compl)
  have hmeas : MeasureTheory.AEStronglyMeasurable hwDensity MeasureTheory.volume :=
    (by unfold hwDensity; fun_prop : Measurable hwDensity).aestronglyMeasurable
  refine hg_int.mono' hmeas (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hwDensity_nonneg_32 u)]
  dsimp only [g]
  split_ifs with h
  · by_cases hu0 : u = 0
    · subst hu0; simp [hwDensity]
    · exact hwDensity_le_rpow_32 (abs_pos.mpr hu0) h
  · push Not at h; exact hwDensity_le_exp_32 h.le

private lemma hwDensity_tail_le_32 {T : ℝ} (hT : 1 ≤ T) :
    ∫ u in {u : ℝ | |u| ≤ T}ᶜ, hwDensity u ≤ (16 / Real.pi ^ 2) * Real.exp (-Real.pi * T) := by
  have hcompl : {u : ℝ | |u| ≤ T}ᶜ = Set.Iio (-T) ∪ Set.Ioi T := by
    ext u; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    push Not; constructor
    · intro h; rcases lt_or_ge u 0 with hu | hu
      · left; rw [abs_of_neg hu] at h; linarith
      · right; rw [abs_of_nonneg hu] at h; linarith
    · rintro (h | h)
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
  have hdisj : Disjoint (Set.Iio (-T)) (Set.Ioi T) :=
    Set.disjoint_left.mpr fun u h1 h2 => by
      simp only [Set.mem_Iio, Set.mem_Ioi] at h1 h2; linarith
  have hIoi : MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (-Real.pi * u)) (Set.Ioi T) :=
    integrableOn_exp_mul_Ioi (a := -Real.pi) (by linarith [Real.pi_pos]) T
  have hIoi_val : ∫ u in Set.Ioi T, Real.exp (-Real.pi * u) = Real.exp (-Real.pi * T) / Real.pi := by
    rw [integral_exp_mul_Ioi (a := -Real.pi) (by linarith [Real.pi_pos]) T]; ring
  have hIoi_hw : ∫ u in Set.Ioi T, hwDensity u ≤ (8 / Real.pi ^ 2) * Real.exp (-Real.pi * T) := by
    have hle : ∫ u in Set.Ioi T, hwDensity u ≤
        ∫ u in Set.Ioi T, (8 / Real.pi) * Real.exp (-Real.pi * u) := by
      apply MeasureTheory.setIntegral_mono_on hwDensity_integrable_32.integrableOn
        (hIoi.const_mul _) measurableSet_Ioi
      intro u hu
      have habs : |u| = u := abs_of_pos (lt_trans (by linarith) hu)
      have h1 : 1 ≤ |u| := by rw [habs]; linarith [Set.mem_Ioi.mp hu]
      simpa [habs] using hwDensity_le_exp_32 h1
    rw [MeasureTheory.integral_const_mul, hIoi_val] at hle
    calc ∫ u in Set.Ioi T, hwDensity u
        ≤ (8 / Real.pi) * (Real.exp (-Real.pi * T) / Real.pi) := hle
      _ = (8 / Real.pi ^ 2) * Real.exp (-Real.pi * T) := by ring
  have hIio_hw : ∫ u in Set.Iio (-T), hwDensity u = ∫ u in Set.Ioi T, hwDensity u := by
    rw [← MeasureTheory.integral_indicator measurableSet_Iio,
      ← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_sub_left_eq_self ((Set.Iio (-T)).indicator hwDensity)
        MeasureTheory.volume (0 : ℝ)]
    congr 1; funext u; rw [zero_sub]
    by_cases hu : T < u
    · have h1 : -u ∈ Set.Iio (-T) := by simp only [Set.mem_Iio]; linarith
      have h2 : u ∈ Set.Ioi T := hu
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]; unfold hwDensity; simp [abs_neg]
    · have h1 : -u ∉ Set.Iio (-T) := by simp only [Set.mem_Iio]; linarith
      have h2 : u ∉ Set.Ioi T := hu
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  rw [hcompl, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
    hwDensity_integrable_32.integrableOn hwDensity_integrable_32.integrableOn, hIio_hw]
  calc (∫ u in Set.Ioi T, hwDensity u) + (∫ u in Set.Ioi T, hwDensity u)
      ≤ (8 / Real.pi ^ 2) * Real.exp (-Real.pi * T) +
        (8 / Real.pi ^ 2) * Real.exp (-Real.pi * T) := add_le_add hIoi_hw hIoi_hw
    _ = (16 / Real.pi ^ 2) * Real.exp (-Real.pi * T) := by ring

private lemma hasDerivAt_neg_hwDensity {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => -((2 / Real.pi) *
      Real.log (Real.cosh (Real.pi * t / 2) / Real.sinh (Real.pi * t / 2))))
      (2 / Real.sinh (Real.pi * s)) s := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hx : 0 < Real.pi * s / 2 := by positivity
  have hsh := sinh_pos_32 hx
  have hch := Real.cosh_pos (Real.pi * s / 2)
  have hlin : HasDerivAt (fun t : ℝ => Real.pi * t / 2) (Real.pi / 2) s := by
    have h := ((hasDerivAt_id s).const_mul Real.pi).div_const 2
    simpa [mul_one] using h
  have h_cosh : HasDerivAt (fun t : ℝ => Real.cosh (Real.pi * t / 2))
      (Real.sinh (Real.pi * s / 2) * (Real.pi / 2)) s :=
    (hasDerivAt_cosh_32 _).comp s hlin
  have h_sinh : HasDerivAt (fun t : ℝ => Real.sinh (Real.pi * t / 2))
      (Real.cosh (Real.pi * s / 2) * (Real.pi / 2)) s :=
    (hasDerivAt_sinh_32 _).comp s hlin
  have h_div : HasDerivAt (fun t : ℝ => Real.cosh (Real.pi * t / 2) / Real.sinh (Real.pi * t / 2))
      ((Real.sinh (Real.pi * s / 2) * (Real.pi / 2) * Real.sinh (Real.pi * s / 2) -
        Real.cosh (Real.pi * s / 2) * (Real.cosh (Real.pi * s / 2) * (Real.pi / 2))) /
        Real.sinh (Real.pi * s / 2) ^ 2) s :=
    h_cosh.div h_sinh hsh.ne'
  have h_log := h_div.log (div_pos hch hsh).ne'
  have h_full := (h_log.const_mul (2 / Real.pi)).neg
  refine h_full.congr_deriv ?_
  have hcs : Real.cosh (Real.pi * s / 2) ^ 2 - Real.sinh (Real.pi * s / 2) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq _
  have h2x : Real.sinh (Real.pi * s) =
      2 * Real.sinh (Real.pi * s / 2) * Real.cosh (Real.pi * s / 2) := by
    have := Real.sinh_two_mul (Real.pi * s / 2)
    have heq : 2 * (Real.pi * s / 2) = Real.pi * s := by ring
    rw [heq] at this; exact this
  rw [h2x]
  have hsh_ne : Real.sinh (Real.pi * s / 2) ≠ 0 := hsh.ne'
  have hch_ne : Real.cosh (Real.pi * s / 2) ≠ 0 := hch.ne'
  have hpi_ne : Real.pi ≠ 0 := hpi.ne'
  field_simp [hsh_ne, hch_ne, hpi_ne]
  nlinarith [hcs]

/-- Exact integral representation `hwDensity u = ∫ s in Ioi u, 2 / sinh (π s)` for `u > 0`. -/
private lemma hwDensity_eq_integral_csch {u : ℝ} (hu : 0 < u) :
    hwDensity u = ∫ s in Set.Ioi u, 2 / Real.sinh (Real.pi * s) := by
  let F : ℝ → ℝ := fun t => -((2 / Real.pi) *
    Real.log (Real.cosh (Real.pi * t / 2) / Real.sinh (Real.pi * t / 2)))
  have hFu : F u = -hwDensity u := by
    dsimp only [F]; unfold hwDensity; rw [abs_of_pos hu]
  have hF_deriv : ∀ t ∈ Set.Ici u, HasDerivAt F (2 / Real.sinh (Real.pi * t)) t := fun t ht =>
    hasDerivAt_neg_hwDensity (lt_of_lt_of_le hu ht)
  have hF_lim : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun t : ℝ => (8 / Real.pi) * Real.exp (-Real.pi * t))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun t : ℝ => -Real.pi * t) Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos]) Filter.tendsto_id
      have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul (8 / Real.pi)
      simpa using h2
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hFt : F t = -hwDensity t := by
      dsimp only [F]; unfold hwDensity; rw [abs_of_pos ht_pos]
    rw [hFt, Real.norm_eq_abs, abs_neg, abs_of_nonneg (hwDensity_nonneg_32 t)]
    have h1 : 1 ≤ |t| := by rw [abs_of_pos ht_pos]; exact ht
    simpa [abs_of_pos ht_pos] using hwDensity_le_exp_32 h1
  have hint : MeasureTheory.IntegrableOn (fun s : ℝ => 2 / Real.sinh (Real.pi * s)) (Set.Ioi u) := by
    have hdom : MeasureTheory.IntegrableOn (fun s : ℝ =>
        (2 / (1 - Real.exp (-2 * Real.pi * u))) * (2 * Real.exp (-Real.pi * s))) (Set.Ioi u) :=
      ((integrableOn_exp_mul_Ioi (a := -Real.pi) (by linarith [Real.pi_pos]) u).const_mul 2).const_mul _
    have hcont : ContinuousOn (fun s : ℝ => 2 / Real.sinh (Real.pi * s)) (Set.Ioi u) := by
      refine continuousOn_const.div
        (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousOn ?_
      intro s hs; exact (sinh_pos_32 (mul_pos Real.pi_pos (lt_trans hu hs))).ne'
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) (by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with s hs
      have hs_pos : 0 < s := lt_trans hu hs
      have hsh := sinh_pos_32 (mul_pos Real.pi_pos hs_pos)
      rw [Real.norm_eq_abs, abs_of_pos (div_pos two_pos hsh)]
      have h1m_pos : 0 < 1 - Real.exp (-2 * Real.pi * u) := by
        linarith [Real.exp_lt_one_iff.mpr (show -2 * Real.pi * u < 0 by nlinarith [Real.pi_pos])]
      have hsh_ge : (1 - Real.exp (-2 * Real.pi * u)) * Real.exp (Real.pi * s) / 2 ≤
          Real.sinh (Real.pi * s) := by
        rw [Real.sinh_eq]
        have he : Real.exp (-(Real.pi * s)) = Real.exp (-2 * Real.pi * s) * Real.exp (Real.pi * s) := by
          rw [← Real.exp_add]; congr 1; ring
        have hmono : Real.exp (-2 * Real.pi * s) ≤ Real.exp (-2 * Real.pi * u) :=
          Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, Set.mem_Ioi.mp hs])
        rw [he]
        have hpos := Real.exp_pos (Real.pi * s)
        nlinarith
      have hinv := div_le_div_of_nonneg_left zero_le_two (by positivity) hsh_ge
      have hrew : 2 / ((1 - Real.exp (-2 * Real.pi * u)) * Real.exp (Real.pi * s) / 2) =
          (2 / (1 - Real.exp (-2 * Real.pi * u))) * (2 * Real.exp (-Real.pi * s)) := by
        have hne : Real.exp (Real.pi * s) ≠ 0 := (Real.exp_pos _).ne'
        have hexp_inv : Real.exp (-Real.pi * s) = (Real.exp (Real.pi * s))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; ring
        rw [hexp_inv]; field_simp [h1m_pos.ne', hne]
      linarith)
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hint hF_lim
  rw [hFu, zero_sub, neg_neg] at hftc
  exact hftc.symm

/-- Exact Fourier transform of `hwDensity` via Fubini + `FA.tanh_fourier_integral`:
`∫ u : ℝ, (hwDensity u : ℂ) * cexp (i * (a / 2) * u) = if a = 0 then 1 else tanh(a/4) / (a/4)`. -/
private lemma hwDensity_fourier (FA : ClassicalFourierInputs) (a : ℝ) :
    (∫ u : ℝ, (hwDensity u : ℂ) * Complex.exp (Complex.I * ((a / 2 : ℝ) : ℂ) * (u : ℂ))) =
      if a = 0 then 1 else ((Real.tanh (a / 4) / (a / 4) : ℝ) : ℂ) := by
  have hcos_ne : ∀ b : ℝ, b ≠ 0 →
      ∫ u in Set.Ioi (0 : ℝ), hwDensity u * Real.cos ((b / 2) * u) =
        (2 / b) * Real.tanh (b / 4) := by
    intro b hb
    have hsinh_int : MeasureTheory.IntegrableOn (fun s : ℝ => 2 * s / Real.sinh (Real.pi * s))
        (Set.Ioi (0 : ℝ)) := by
      have h1 : MeasureTheory.IntegrableOn (fun s : ℝ => 2 * s / Real.sinh (Real.pi * s))
          (Set.Ioc (0 : ℝ) 1) := by
        have hdom : MeasureTheory.IntegrableOn (fun _ : ℝ => 2 / Real.pi) (Set.Ioc 0 1) :=
          MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne)
        have hcont : ContinuousOn (fun s : ℝ => 2 * s / Real.sinh (Real.pi * s)) (Set.Ioc 0 1) := by
          refine (continuousOn_const.mul continuousOn_id).div
            (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousOn ?_
          intro s hs; exact (sinh_pos_32 (mul_pos Real.pi_pos hs.1)).ne'
        refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioc) (by
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs
          have hsh := sinh_pos_32 (mul_pos Real.pi_pos hs.1)
          rw [Real.norm_eq_abs, abs_of_pos (div_pos (mul_pos two_pos hs.1) hsh)]
          have hge : Real.pi * s ≤ Real.sinh (Real.pi * s) := by
            have hmono : ∀ x : ℝ, 0 ≤ x → x ≤ Real.sinh x := fun x hx => by
              have hderiv : ∀ t : ℝ, HasDerivAt (fun r => Real.sinh r - r) (Real.cosh t - 1) t :=
                fun t => (hasDerivAt_sinh_32 t).sub (hasDerivAt_id t)
              have hm : MonotoneOn (fun r => Real.sinh r - r) (Set.Ici 0) :=
                monotoneOn_of_deriv_nonneg (convex_Ici 0)
                  (Real.continuous_sinh.sub continuous_id).continuousOn
                  (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
                  (fun t _ => by
                    rw [(hderiv t).deriv, Real.cosh_eq]
                    have : 0 ≤ (Real.exp t - 1) ^ 2 * Real.exp (-t) := by positivity
                    have h1 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
                    nlinarith)
              have h0 := hm (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
              simp at h0; linarith
            exact hmono (Real.pi * s) (mul_pos Real.pi_pos hs.1).le
          calc 2 * s / Real.sinh (Real.pi * s)
              ≤ 2 * s / (Real.pi * s) :=
                div_le_div_of_nonneg_left (by linarith [hs.1]) (mul_pos Real.pi_pos hs.1) hge
            _ = 2 / Real.pi := by field_simp [hs.1.ne', Real.pi_pos.ne'])
      have h2 : MeasureTheory.IntegrableOn (fun s : ℝ => 2 * s / Real.sinh (Real.pi * s))
          (Set.Ioi (1 : ℝ)) := by
        have hdom : MeasureTheory.IntegrableOn (fun s : ℝ =>
            (8 / (1 - Real.exp (-2 * Real.pi))) * Real.exp (-(Real.pi / 2) * s)) (Set.Ioi 1) :=
          (integrableOn_exp_mul_Ioi (a := -(Real.pi / 2)) (by linarith [Real.pi_pos]) 1).const_mul _
        have hcont : ContinuousOn (fun s : ℝ => 2 * s / Real.sinh (Real.pi * s)) (Set.Ioi 1) := by
          refine (continuousOn_const.mul continuousOn_id).div
            (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousOn ?_
          intro s hs; exact (sinh_pos_32 (mul_pos Real.pi_pos (lt_trans zero_lt_one hs))).ne'
        refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) (by
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with s hs
          have hs_pos : 0 < s := lt_trans zero_lt_one hs
          have hsh := sinh_pos_32 (mul_pos Real.pi_pos hs_pos)
          rw [Real.norm_eq_abs, abs_of_pos (div_pos (mul_pos two_pos hs_pos) hsh)]
          have h1m_pos : 0 < 1 - Real.exp (-2 * Real.pi) := by
            linarith [Real.exp_lt_one_iff.mpr (show -2 * Real.pi < 0 by linarith [Real.pi_pos])]
          have hsh_ge : (1 - Real.exp (-2 * Real.pi)) * Real.exp (Real.pi * s) / 2 ≤
              Real.sinh (Real.pi * s) := by
            rw [Real.sinh_eq]
            have he : Real.exp (-(Real.pi * s)) = Real.exp (-2 * Real.pi * s) * Real.exp (Real.pi * s) := by
              rw [← Real.exp_add]; congr 1; ring
            have hmono : Real.exp (-2 * Real.pi * s) ≤ Real.exp (-2 * Real.pi) :=
              Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, Set.mem_Ioi.mp hs])
            rw [he]; nlinarith [Real.exp_pos (Real.pi * s)]
          have hs_le_exp : s ≤ Real.exp ((Real.pi / 2) * s) := by
            have hpi2 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
            calc s ≤ (Real.pi / 2) * s := by nlinarith
              _ ≤ Real.exp ((Real.pi / 2) * s) := by linarith [Real.add_one_le_exp ((Real.pi / 2) * s)]
          have hexp_ratio : Real.exp ((Real.pi / 2) * s) / Real.exp (Real.pi * s) =
              Real.exp (-(Real.pi / 2) * s) := by
            rw [← Real.exp_sub]; congr 1; ring
          have h4_le_8 : 4 / (1 - Real.exp (-2 * Real.pi)) ≤ 8 / (1 - Real.exp (-2 * Real.pi)) :=
            div_le_div_of_nonneg_right (by norm_num) h1m_pos.le
          calc 2 * s / Real.sinh (Real.pi * s)
              ≤ 2 * s / ((1 - Real.exp (-2 * Real.pi)) * Real.exp (Real.pi * s) / 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hsh_ge
            _ = (4 / (1 - Real.exp (-2 * Real.pi))) * (s / Real.exp (Real.pi * s)) := by
                have hne : Real.exp (Real.pi * s) ≠ 0 := (Real.exp_pos _).ne'
                field_simp [h1m_pos.ne', hne]; ring
            _ ≤ (4 / (1 - Real.exp (-2 * Real.pi))) *
                  (Real.exp ((Real.pi / 2) * s) / Real.exp (Real.pi * s)) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right hs_le_exp (Real.exp_pos _).le) (by positivity)
            _ = (4 / (1 - Real.exp (-2 * Real.pi))) * Real.exp (-(Real.pi / 2) * s) := by
                rw [hexp_ratio]
            _ ≤ (8 / (1 - Real.exp (-2 * Real.pi))) * Real.exp (-(Real.pi / 2) * s) :=
                mul_le_mul_of_nonneg_right h4_le_8 (Real.exp_pos _).le)
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
        ext s; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
        constructor
        · intro h; by_cases h1 : s ≤ 1; exact Or.inl ⟨h, h1⟩; exact Or.inr (by linarith)
        · rintro (⟨h, _⟩ | h); exact h; linarith
      rw [hunion]; exact h1.union h2
    -- Apply Tonelli/Fubini on `g u s = if 0 < u ∧ u < s then (2 / sinh(π s)) * cos(b u / 2) else 0`
    let g : ℝ → ℝ → ℝ := fun u s =>
      if 0 < u ∧ u < s then (2 / Real.sinh (Real.pi * s)) * Real.cos ((b / 2) * u) else 0
    have hm : Measurable (Function.uncurry g) := by
      dsimp only [Function.uncurry, g]
      refine Measurable.ite ?_ (by fun_prop) measurable_const
      exact (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_snd)
    have hg_meas : MeasureTheory.AEStronglyMeasurable (Function.uncurry g)
        (MeasureTheory.volume.prod MeasureTheory.volume) := hm.aestronglyMeasurable
    have hg_int : MeasureTheory.Integrable (Function.uncurry g)
        (MeasureTheory.volume.prod MeasureTheory.volume) := by
      rw [MeasureTheory.integrable_prod_iff' hg_meas]
      refine ⟨Filter.Eventually.of_forall fun s => ?_, ?_⟩
      · by_cases hs : 0 < s
        · have heq : (fun u : ℝ => Function.uncurry g (u, s)) =
              (Set.Ioo 0 s).indicator (fun u => (2 / Real.sinh (Real.pi * s)) * Real.cos ((b / 2) * u)) := by
            funext u; dsimp only [Function.uncurry, g]; by_cases h : 0 < u ∧ u < s
            · simp [h]
            · simp [h]
          rw [heq]
          exact ((continuous_const.mul (Real.continuous_cos.comp
            (continuous_const.mul continuous_id))).continuousOn.integrableOn_Icc.mono_set
            Set.Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
        · have heq : (fun u : ℝ => Function.uncurry g (u, s)) = fun _ => 0 := by
            funext u; dsimp only [Function.uncurry, g]
            rw [ite_eq_right_iff.mpr (fun h => absurd (lt_trans h.1 h.2) hs)]
          rw [heq]; exact MeasureTheory.integrable_zero _ _ _
      · have hdom : MeasureTheory.Integrable
            ((Set.Ioi (0 : ℝ)).indicator (fun s => 2 * s / Real.sinh (Real.pi * s))) :=
          hsinh_int.integrable_indicator measurableSet_Ioi
        have hmeas_int : MeasureTheory.AEStronglyMeasurable
            (fun s : ℝ => ∫ u : ℝ, ‖Function.uncurry g (u, s)‖) MeasureTheory.volume :=
          (hm.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable
        refine hdom.mono' hmeas_int (Filter.Eventually.of_forall fun s => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (MeasureTheory.integral_nonneg fun _ => norm_nonneg _)]
        by_cases hs : 0 < s
        · have hs_mem : s ∈ Set.Ioi (0 : ℝ) := hs
          rw [Set.indicator_of_mem hs_mem]
          have hsh := sinh_pos_32 (mul_pos Real.pi_pos hs)
          have hle : (fun u : ℝ => ‖Function.uncurry g (u, s)‖) ≤
              (Set.Ioo 0 s).indicator (fun _ => 2 / Real.sinh (Real.pi * s)) := by
            intro u; dsimp only [Function.uncurry, g]
            by_cases h : 0 < u ∧ u < s
            · have hmem : u ∈ Set.Ioo 0 s := h
              rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), Set.indicator_of_mem hmem,
                Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos two_pos hsh)]
              exact mul_le_of_le_one_right (div_pos two_pos hsh).le (Real.abs_cos_le_one _)
            · have hnot : u ∉ Set.Ioo 0 s := h
              rw [ite_eq_right_iff.mpr (fun hn => absurd hn h), Set.indicator_of_notMem hnot,
                norm_zero]
          have h1 : ∫ u : ℝ, ‖Function.uncurry g (u, s)‖ ≤
              ∫ u : ℝ, (Set.Ioo 0 s).indicator (fun _ => 2 / Real.sinh (Real.pi * s)) u := by
            apply MeasureTheory.integral_mono _ _ hle
            · have heq : (fun u : ℝ => ‖Function.uncurry g (u, s)‖) =
                  (Set.Ioo 0 s).indicator (fun u => ‖(2 / Real.sinh (Real.pi * s)) * Real.cos ((b / 2) * u)‖) := by
                funext u; dsimp only [Function.uncurry, g]; by_cases h : 0 < u ∧ u < s
                · simp [h]
                · simp [h]
              rw [heq]
              exact (((continuous_const.mul (Real.continuous_cos.comp
                (continuous_const.mul continuous_id))).norm).continuousOn.integrableOn_Icc.mono_set
                Set.Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
            · exact (MeasureTheory.integrableOn_const (hs := measure_Ioo_lt_top.ne)).integrable_indicator
                measurableSet_Ioo
          rw [MeasureTheory.integral_indicator measurableSet_Ioo, MeasureTheory.setIntegral_const,
            MeasureTheory.Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith),
            smul_eq_mul, sub_zero] at h1
          linarith [show s * (2 / Real.sinh (Real.pi * s)) = 2 * s / Real.sinh (Real.pi * s) by ring]
        · have hs_not : s ∉ Set.Ioi (0 : ℝ) := hs
          rw [Set.indicator_of_notMem hs_not]
          have h0 : (fun u : ℝ => ‖Function.uncurry g (u, s)‖) = fun _ => 0 := by
            funext u; dsimp only [Function.uncurry, g]
            rw [ite_eq_right_iff.mpr (fun h => absurd (lt_trans h.1 h.2) hs), norm_zero]
          rw [h0, MeasureTheory.integral_zero]
    have hswap := MeasureTheory.integral_integral_swap hg_int
    have hlhs : ∫ u : ℝ, ∫ s : ℝ, g u s =
        ∫ u in Set.Ioi (0 : ℝ), hwDensity u * Real.cos ((b / 2) * u) := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
      congr 1; funext u
      by_cases hu : 0 < u
      · have hu_mem : u ∈ Set.Ioi (0 : ℝ) := hu
        rw [Set.indicator_of_mem hu_mem, hwDensity_eq_integral_csch hu,
          ← MeasureTheory.integral_mul_const, ← MeasureTheory.integral_indicator measurableSet_Ioi]
        congr 1; funext s; dsimp only [g]
        by_cases hus : u < s
        · simp [hu, hus]
        · simp [hus]
      · have hu_not : u ∉ Set.Ioi (0 : ℝ) := hu
        rw [Set.indicator_of_notMem hu_not]
        have h0 : (fun s : ℝ => g u s) = fun _ => 0 := by
          funext s; dsimp only [g]; rw [ite_eq_right_iff.mpr (fun h => absurd h.1 hu)]
        rw [h0, MeasureTheory.integral_zero]
    have hrhs : ∫ s : ℝ, ∫ u : ℝ, g u s = (2 / b) * Real.tanh (b / 4) := by
      have hinner : ∀ s : ℝ, ∫ u : ℝ, g u s =
          (Set.Ioi (0 : ℝ)).indicator
            (fun s => (4 / b) * (Real.sin (b * (s / 2)) / Real.sinh (Real.pi * s))) s := by
        intro s
        by_cases hs : 0 < s
        · have hs_mem : s ∈ Set.Ioi (0 : ℝ) := hs
          rw [Set.indicator_of_mem hs_mem]
          have heq : (fun u : ℝ => g u s) =
              (Set.Ioo 0 s).indicator (fun u => (2 / Real.sinh (Real.pi * s)) * Real.cos ((b / 2) * u)) := by
            funext u; dsimp only [g]; by_cases h : 0 < u ∧ u < s
            · simp [h]
            · simp [h]
          rw [heq, MeasureTheory.integral_indicator measurableSet_Ioo,
            MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
            ← intervalIntegral.integral_of_le hs.le, intervalIntegral.integral_const_mul]
          have hcos_int : ∫ u in (0 : ℝ)..s, Real.cos ((b / 2) * u) = (2 / b) * Real.sin (b * (s / 2)) := by
            let G : ℝ → ℝ := fun u => (2 / b) * Real.sin ((b / 2) * u)
            have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) s, HasDerivAt G (Real.cos ((b / 2) * u)) u := by
              intro u _
              have h1 := ((Real.hasDerivAt_sin ((b / 2) * u)).comp u
                (by simpa [mul_one] using (hasDerivAt_id u).const_mul (b / 2))).const_mul (2 / b)
              refine h1.congr_deriv ?_; field_simp [hb]
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
              ((by fun_prop : Continuous fun u => Real.cos ((b / 2) * u)).intervalIntegrable 0 s)]
            dsimp only [G]; simp [show (b / 2) * s = b * (s / 2) by ring]
          rw [hcos_int]; ring
        · have hs_not : s ∉ Set.Ioi (0 : ℝ) := hs
          rw [Set.indicator_of_notMem hs_not]
          have h0 : (fun u : ℝ => g u s) = fun _ => 0 := by
            funext u; dsimp only [g]; rw [ite_eq_right_iff.mpr (fun h => absurd (lt_trans h.1 h.2) hs)]
          rw [h0, MeasureTheory.integral_zero]
      simp_rw [hinner]
      rw [MeasureTheory.integral_indicator measurableSet_Ioi, MeasureTheory.integral_const_mul]
      have hsub : ∫ s in Set.Ioi (0 : ℝ), Real.sin (b * (s / 2)) / Real.sinh (Real.pi * s) =
          2 * ∫ t in Set.Ioi (0 : ℝ), Real.sin (b * t) / Real.sinh (2 * Real.pi * t) := by
        have hcomp : ∫ t in Set.Ioi (0 : ℝ),
            Real.sin (b * ((2 * t) / 2)) / Real.sinh (Real.pi * (2 * t)) =
            (2 : ℝ)⁻¹ • ∫ s in Set.Ioi ((2 : ℝ) * 0),
              Real.sin (b * (s / 2)) / Real.sinh (Real.pi * s) :=
          MeasureTheory.integral_comp_mul_left_Ioi
            (fun s : ℝ => Real.sin (b * (s / 2)) / Real.sinh (Real.pi * s)) (0 : ℝ)
            (by norm_num : (0 : ℝ) < 2)
        simp only [mul_zero, smul_eq_mul] at hcomp
        have hpt : (fun t : ℝ => Real.sin (b * (2 * t / 2)) / Real.sinh (Real.pi * (2 * t))) =
            fun t : ℝ => Real.sin (b * t) / Real.sinh (2 * Real.pi * t) := by
          funext t; congr 2 <;> ring
        rw [hpt] at hcomp
        linarith
      rw [hsub, FA.tanh_fourier_integral b]; ring
    linarith [hswap, hlhs, hrhs]
  have heven_real : ∀ b : ℝ,
      (∫ u : ℝ, (hwDensity u : ℂ) * Complex.exp (Complex.I * ((b / 2 : ℝ) : ℂ) * (u : ℂ))) =
        ((2 * ∫ u in Set.Ioi (0 : ℝ), hwDensity u * Real.cos ((b / 2) * u) : ℝ) : ℂ) := by
    intro b
    have hre_int : MeasureTheory.Integrable (fun u : ℝ => hwDensity u * Real.cos ((b / 2) * u)) := by
      refine hwDensity_integrable_32.mono'
        (hwDensity_integrable_32.aestronglyMeasurable.mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hwDensity_nonneg_32 u)]
      exact mul_le_of_le_one_right (hwDensity_nonneg_32 u) (Real.abs_cos_le_one _)
    have him_int : MeasureTheory.Integrable (fun u : ℝ => hwDensity u * Real.sin ((b / 2) * u)) := by
      refine hwDensity_integrable_32.mono'
        (hwDensity_integrable_32.aestronglyMeasurable.mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hwDensity_nonneg_32 u)]
      exact mul_le_of_le_one_right (hwDensity_nonneg_32 u) (Real.abs_sin_le_one _)
    have hsplit : (fun u : ℝ => (hwDensity u : ℂ) * Complex.exp (Complex.I * ((b / 2 : ℝ) : ℂ) * (u : ℂ))) =
        fun u : ℝ => Complex.ofRealCLM (hwDensity u * Real.cos ((b / 2) * u)) +
          Complex.I * Complex.ofRealCLM (hwDensity u * Real.sin ((b / 2) * u)) := by
      funext u
      have he : Complex.I * ((b / 2 : ℝ) : ℂ) * (u : ℂ) = (((b / 2) * u : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [he, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp [Complex.ofRealCLM_apply]; ring
    rw [hsplit, MeasureTheory.integral_add (Complex.ofRealCLM.integrable_comp hre_int)
      ((Complex.ofRealCLM.integrable_comp him_int).const_mul Complex.I),
      MeasureTheory.integral_const_mul, Complex.ofRealCLM.integral_comp_comm hre_int,
      Complex.ofRealCLM.integral_comp_comm him_int]
    have hsin0 : ∫ u : ℝ, hwDensity u * Real.sin ((b / 2) * u) = 0 := by
      have hneg := MeasureTheory.integral_sub_left_eq_self
        (fun u : ℝ => hwDensity u * Real.sin ((b / 2) * u)) MeasureTheory.volume (0 : ℝ)
      have hodd : (fun u : ℝ => hwDensity (0 - u) * Real.sin ((b / 2) * (0 - u))) =
          fun u => -(hwDensity u * Real.sin ((b / 2) * u)) := by
        funext u; rw [zero_sub]; unfold hwDensity; simp [abs_neg, mul_neg, Real.sin_neg]
      rw [hodd, MeasureTheory.integral_neg] at hneg
      linarith
    have hcos_even : ∫ u : ℝ, hwDensity u * Real.cos ((b / 2) * u) =
        2 * ∫ u in Set.Ioi (0 : ℝ), hwDensity u * Real.cos ((b / 2) * u) := by
      have hunion : (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 := by ext u; simp
      rw [← MeasureTheory.setIntegral_univ, hunion,
        MeasureTheory.setIntegral_union (Set.disjoint_left.mpr fun u h1 h2 => by
          simp only [Set.mem_Iic, Set.mem_Ioi] at h1 h2; linarith) measurableSet_Ioi
          hre_int.integrableOn hre_int.integrableOn]
      have hIic : ∫ u in Set.Iic (0 : ℝ), hwDensity u * Real.cos ((b / 2) * u) =
          ∫ u in Set.Ioi (0 : ℝ), hwDensity u * Real.cos ((b / 2) * u) := by
        have hio : Set.Iic (0 : ℝ) = Set.Iio 0 ∪ {0} := by
          ext u; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff]
          exact le_iff_lt_or_eq
        have hzero : ∫ x in ({0} : Set ℝ), hwDensity x * Real.cos (b / 2 * x) = 0 :=
          MeasureTheory.setIntegral_measure_zero _ (by simp)
        rw [hio, MeasureTheory.setIntegral_union (by simp) (measurableSet_singleton 0)
          hre_int.integrableOn hre_int.integrableOn, hzero, add_zero]
        rw [← MeasureTheory.integral_indicator measurableSet_Iio,
          ← MeasureTheory.integral_indicator measurableSet_Ioi,
          ← MeasureTheory.integral_sub_left_eq_self
            ((Set.Iio (0 : ℝ)).indicator (fun u => hwDensity u * Real.cos ((b / 2) * u)))
            MeasureTheory.volume 0]
        congr 1; funext u; rw [zero_sub]
        by_cases hu : 0 < u
        · have h1 : -u ∈ Set.Iio (0 : ℝ) := by simp only [Set.mem_Iio]; linarith
          have h2 : u ∈ Set.Ioi (0 : ℝ) := hu
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
          unfold hwDensity; simp [abs_neg, mul_neg, Real.cos_neg]
        · have h1 : -u ∉ Set.Iio (0 : ℝ) := by simp only [Set.mem_Iio]; linarith
          have h2 : u ∉ Set.Ioi (0 : ℝ) := hu
          rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      rw [hIic]; ring
    simp only [Complex.ofRealCLM_apply, hsin0, hcos_even, Complex.ofReal_zero, mul_zero, add_zero]
  by_cases ha : a = 0
  · subst ha
    simp only [↓reduceIte]
    rw [heven_real 0]
    have hlim_lhs : Filter.Tendsto
        (fun n : ℕ => 2 * ∫ u in Set.Ioi (0 : ℝ), hwDensity u * Real.cos ((((n + 1 : ℕ) : ℝ)⁻¹ / 2) * u))
        Filter.atTop (nhds (2 * ∫ u in Set.Ioi (0 : ℝ), hwDensity u)) := by
      refine Filter.Tendsto.const_mul 2 ?_
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (bound := hwDensity) ?_ hwDensity_integrable_32.integrableOn ?_ ?_
      · intro n
        exact (hwDensity_integrable_32.aestronglyMeasurable.mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).restrict
      · intro n
        filter_upwards with u
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hwDensity_nonneg_32 u)]
        exact mul_le_of_le_one_right (hwDensity_nonneg_32 u) (Real.abs_cos_le_one _)
      · filter_upwards with u
        have hnat : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
          tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)
        have h1 : Filter.Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹ / 2) * u) Filter.atTop (nhds 0) := by
          have := ((tendsto_inv_atTop_zero.comp hnat).div_const 2).mul_const u
          simpa using this
        have h2 := (Real.continuous_cos.tendsto 0).comp h1
        simpa [Real.cos_zero] using h2.const_mul (hwDensity u)
    have hlim_rhs : Filter.Tendsto
        (fun n : ℕ => 2 * ∫ u in Set.Ioi (0 : ℝ), hwDensity u * Real.cos ((((n + 1 : ℕ) : ℝ)⁻¹ / 2) * u))
        Filter.atTop (nhds 1) := by
      have heq : ∀ n : ℕ,
          2 * ∫ u in Set.Ioi (0 : ℝ), hwDensity u * Real.cos ((((n + 1 : ℕ) : ℝ)⁻¹ / 2) * u) =
            Real.tanh ((((n + 1 : ℕ) : ℝ)⁻¹) / 4) / ((((n + 1 : ℕ) : ℝ)⁻¹) / 4) := fun n => by
        have hne : (((n + 1 : ℕ) : ℝ)⁻¹) ≠ 0 := inv_ne_zero (by positivity)
        rw [hcos_ne _ hne]; field_simp [hne]; ring
      simp_rw [heq]
      have hderiv_tanh : HasDerivAt Real.tanh 1 0 := by
        have h : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
        rw [h]
        have hd := (hasDerivAt_sinh_32 0).div (hasDerivAt_cosh_32 0) (Real.cosh_pos 0).ne'
        simpa [Pi.div_def] using hd
      have hslope : Filter.Tendsto (fun x : ℝ => Real.tanh x / x) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
        have h := hderiv_tanh.tendsto_slope_zero
        simpa [Real.tanh_zero, div_eq_inv_mul] using h
      have hnat : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)
      have hx : Filter.Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹) / 4)
          Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
        · have := (tendsto_inv_atTop_zero.comp hnat).div_const 4
          simpa using this
        · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          positivity
      exact hslope.comp hx
    have hval : 2 * ∫ u in Set.Ioi (0 : ℝ), hwDensity u = 1 :=
      tendsto_nhds_unique hlim_lhs hlim_rhs
    simp only [zero_div, zero_mul, Real.cos_zero, mul_one, hval, Complex.ofReal_one]
  · simp only [ha, ↓reduceIte]
    rw [heven_real a, hcos_ne a ha]
    congr 1; field_simp [ha]; ring

private lemma hwDensity_integral_eq_one (FA : ClassicalFourierInputs) :
    ∫ u : ℝ, hwDensity u = 1 := by
  have h0 := hwDensity_fourier FA 0
  simp only [↓reduceIte, zero_div, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
    mul_one] at h0
  have h1 : (∫ u : ℝ, Complex.ofRealCLM (hwDensity u)) = 1 := h0
  rw [Complex.ofRealCLM.integral_comp_comm hwDensity_integrable_32] at h1
  have hre := congrArg Complex.re h1
  simpa using hre

/-- Exact Duhamel derivative of `s ↦ matExp (A + (s : ℂ) • B)` at any `s : ℝ`. -/
private lemma hasDerivAt_matExp_affine {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => matExp (A + (t : ℂ) • B))
      (∫ u in (0 : ℝ)..1,
        matExp ((u : ℂ) • (A + (s : ℂ) • B)) * B *
          matExp (((1 - u : ℝ) : ℂ) • (A + (s : ℂ) • B))) s := by
  let X : Matrix n n ℂ := A + (s : ℂ) • B
  have h0 : HasDerivAt (fun h : ℝ => matExp (X + (h : ℂ) • B))
      (∫ u in (0 : ℝ)..1, matExp ((u : ℂ) • X) * B * matExp (((1 - u : ℝ) : ℂ) • X)) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hduh : ∀ h : ℝ,
        matExp (X + (h : ℂ) • B) - matExp X =
          (h : ℂ) • ∫ u in (0 : ℝ)..1,
            matExp ((u : ℂ) • (X + (h : ℂ) • B)) * B * matExp (((1 - u : ℝ) : ℂ) • X) := by
      intro h
      let Y : Matrix n n ℂ := X + (h : ℂ) • B
      let f : ℝ → Matrix n n ℂ := fun u =>
        matExp ((u : ℂ) • Y) * matExp (((1 - u : ℝ) : ℂ) • X)
      let f' : ℝ → Matrix n n ℂ := fun u =>
        matExp ((u : ℂ) • Y) * ((h : ℂ) • B) * matExp (((1 - u : ℝ) : ℂ) • X)
      have hf_deriv : ∀ u : ℝ, HasDerivAt f (f' u) u := by
        intro u
        have h1 : HasDerivAt (fun r : ℝ => matExp ((r : ℂ) • Y)) (matExp ((u : ℂ) • Y) * Y) u := by
          have heq : (fun r : ℝ => matExp ((r : ℂ) • Y)) =
              fun r : ℝ => NormedSpace.exp (r • Y) := by
            funext r; unfold matExp; congr 1
          rw [heq]
          have hd := hasDerivAt_exp_smul_const (𝕂 := ℝ) Y u
          have hpt : NormedSpace.exp (u • Y) = matExp ((u : ℂ) • Y) := (congrFun heq u).symm
          rwa [hpt] at hd
        have h2 : HasDerivAt (fun r : ℝ => matExp (((1 - r : ℝ) : ℂ) • X))
            ((-X) * matExp (((1 - u : ℝ) : ℂ) • X)) u := by
          have hsub : HasDerivAt (fun r : ℝ => 1 - r) (-1) u := by
            simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
          have heq : (fun r : ℝ => matExp ((r : ℂ) • X)) =
              fun r : ℝ => NormedSpace.exp (r • X) := by
            funext r; unfold matExp; congr 1
          have hbase : HasDerivAt (fun r : ℝ => matExp ((r : ℂ) • X))
              (X * matExp (((1 - u : ℝ) : ℂ) • X)) (1 - u) := by
            rw [heq]
            have hd := hasDerivAt_exp_smul_const' (𝕂 := ℝ) X (1 - u)
            have hpt : NormedSpace.exp ((1 - u) • X) = matExp (((1 - u : ℝ) : ℂ) • X) :=
              (congrFun heq (1 - u)).symm
            rwa [hpt] at hd
          have hcomp := HasDerivAt.scomp u hbase hsub
          refine hcomp.congr_deriv ?_; simp
        have hmul := h1.mul h2
        refine hmul.congr_deriv ?_
        dsimp only [f', Y]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        abel
      have hf'_cont : Continuous f' := by
        have hL : Continuous (fun u : ℝ => matExp ((u : ℂ) • Y)) :=
          continuous_matExp_32.comp (Complex.continuous_ofReal.smul continuous_const)
        have hR : Continuous (fun u : ℝ => matExp (((1 - u : ℝ) : ℂ) • X)) :=
          continuous_matExp_32.comp
            ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul continuous_const)
        exact (hL.mul continuous_const).mul hR
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
        (fun u _ => hf_deriv u) (hf'_cont.intervalIntegrable 0 1)
      have hf1 : f 1 = matExp Y := by dsimp only [f]; simp [matExp]
      have hf0 : f 0 = matExp X := by dsimp only [f]; simp [matExp]
      rw [hf1, hf0] at hftc
      rw [← hftc, ← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      dsimp only [f', Y]; simp
    have hslope_eq : ∀ h : ℝ, h ≠ 0 →
        h⁻¹ • (matExp (X + (h : ℂ) • B) - matExp X) =
          ∫ u in (0 : ℝ)..1,
            matExp ((u : ℂ) • (X + (h : ℂ) • B)) * B * matExp (((1 - u : ℝ) : ℂ) • X) := by
      intro h hh
      rw [hduh h, ← Complex.coe_smul, smul_smul]
      have h1 : ((h⁻¹ : ℝ) : ℂ) * (h : ℂ) = 1 := by
        rw [Complex.ofReal_inv, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hh)]
      rw [h1, one_smul]
    have hcont_joint : Continuous (fun p : ℝ × ℝ =>
        matExp ((p.2 : ℂ) • (X + (p.1 : ℂ) • B)) * B * matExp (((1 - p.2 : ℝ) : ℂ) • X)) := by
      have h1 : Continuous (fun p : ℝ × ℝ => matExp ((p.2 : ℂ) • (X + (p.1 : ℂ) • B))) :=
        continuous_matExp_32.comp ((Complex.continuous_ofReal.comp continuous_snd).smul
          (continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).smul continuous_const)))
      have h2 : Continuous (fun p : ℝ × ℝ => matExp (((1 - p.2 : ℝ) : ℂ) • X)) :=
        continuous_matExp_32.comp
          ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_snd)).smul continuous_const)
      exact (h1.mul continuous_const).mul h2
    have htend : Filter.Tendsto
        (fun h : ℝ => ∫ u in (0 : ℝ)..1,
          matExp ((u : ℂ) • (X + (h : ℂ) • B)) * B * matExp (((1 - u : ℝ) : ℂ) • X))
        (nhds (0 : ℝ))
        (nhds (∫ u in (0 : ℝ)..1, matExp ((u : ℂ) • X) * B * matExp (((1 - u : ℝ) : ℂ) • X))) := by
      have hcont_param : Continuous (fun h : ℝ => ∫ u in (0 : ℝ)..1,
          matExp ((u : ℂ) • (X + (h : ℂ) • B)) * B * matExp (((1 - u : ℝ) : ℂ) • X)) := by
        rw [continuous_iff_continuousAt]
        intro h0'
        have hcomp : IsCompact (Set.Icc (h0' - 1) (h0' + 1) ×ˢ Set.Icc (0 : ℝ) 1) :=
          isCompact_Icc.prod isCompact_Icc
        obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont_joint.continuousOn
        have hdom : ContinuousAt (fun h : ℝ => ∫ u in Set.Ioc (0 : ℝ) 1,
            matExp ((u : ℂ) • (X + (h : ℂ) • B)) * B * matExp (((1 - u : ℝ) : ℂ) • X)) h0' := by
          refine MeasureTheory.continuousAt_of_dominated
            (bound := fun _ => max M 0) ?_ ?_ (MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
          · exact Filter.Eventually.of_forall fun h =>
              (hcont_joint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          · filter_upwards [Icc_mem_nhds (by linarith : h0' - 1 < h0') (by linarith : h0' < h0' + 1)] with h hh
            filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
            exact le_trans (hM (h, u) ⟨hh, Set.Ioc_subset_Icc_self hu⟩) (le_max_left M 0)
          · filter_upwards with u
            exact (hcont_joint.comp (continuous_id.prodMk continuous_const)).continuousAt
        simpa [intervalIntegral.integral_of_le zero_le_one] using hdom
      have h0eq : (fun u : ℝ => matExp ((u : ℂ) • (X + ((0 : ℝ) : ℂ) • B)) * B *
          matExp (((1 - u : ℝ) : ℂ) • X)) =
          fun u : ℝ => matExp ((u : ℂ) • X) * B * matExp (((1 - u : ℝ) : ℂ) • X) := by
        funext u; simp
      simpa [h0eq] using hcont_param.tendsto 0
    refine (htend.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    simpa [zero_add, zero_smul, add_zero] using (hslope_eq h hh).symm
  have h0' : HasDerivAt (fun h : ℝ => matExp (X + (h : ℂ) • B))
      (∫ u in (0 : ℝ)..1, matExp ((u : ℂ) • X) * B * matExp (((1 - u : ℝ) : ℂ) • X)) (s - s) := by
    rwa [sub_self]
  have hshift := h0'.comp_sub_const s
  refine hshift.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  dsimp only [Function.comp_def, X]
  congr 1; ext i j; simp; ring

/-- `gibbsPurif D = (√(Re Tr e^{-D}))⁻¹ • matExp (-(1/2) • D)` for Hermitian `D` on nonempty `n`. -/
private lemma gibbsPurif_eq_invSqrtZ_smul_matExp {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {D : Matrix n n ℂ} (hD : D.IsHermitian) :
    gibbsPurif D =
      (((Real.sqrt (Complex.re (matExp (-D)).trace))⁻¹ : ℝ) : ℂ) •
        matExp (((-(1 / 2 : ℝ) : ℝ) : ℂ) • D) := by
  obtain ⟨Z, hZpos, hZeq, hσ⟩ := gibbsState_eq_cfc hD
  have hZre : Complex.re (matExp (-D)).trace = Z := by
    rw [hZeq, Complex.ofReal_re]
  rw [hZre]
  unfold gibbsPurif
  rw [cfc_gibbsState_eq_fromEig hD Z hσ Real.sqrt Real.continuous_sqrt.continuousOn,
    matExp_smul_eq_fromEig hD]
  unfold fromEig
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  have hdiag : Matrix.diagonal (fun i : n => (Real.sqrt (Z⁻¹ * Real.exp (-hD.eigenvalues i)) : ℂ)) =
      (((Real.sqrt Z)⁻¹ : ℝ) : ℂ) •
        Matrix.diagonal (fun i : n => Complex.exp (((-(1 / 2 : ℝ) : ℝ) : ℂ) * (hD.eigenvalues i : ℂ))) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
      rw [Real.sqrt_mul (inv_nonneg.mpr hZpos.le), Real.sqrt_inv, Complex.ofReal_mul,
        Complex.ofReal_inv]
      congr 1
      have harg : ((-(1 / 2 : ℝ) : ℝ) : ℂ) * (hD.eigenvalues i : ℂ) =
          ((-(1 / 2 : ℝ) * hD.eigenvalues i : ℝ) : ℂ) := by push_cast; ring
      rw [harg, ← Complex.ofReal_exp, Real.sqrt_eq_rpow, ← Real.exp_mul]
      congr 1; congr 1; ring
    · simp [hij]
  rw [hdiag]

/-- Exact spectral identity linking the Duhamel integral for `e^{-D/2}` with `hwFilter ((1/2) • D) V`. -/
private lemma hwFilter_half_anticomm_eq_duhamel (FA : ClassicalFourierInputs)
    {n : Type*} [Fintype n] [DecidableEq n] {D V : Matrix n n ℂ} (hD : D.IsHermitian) :
    (∫ u in (0 : ℝ)..1,
        matExp (((-(u / 2) : ℝ) : ℂ) • D) * V * matExp (((-((1 - u) / 2) : ℝ) : ℂ) • D)) =
      ((1 / 2 : ℝ) : ℂ) •
        (hwFilter (((1 / 2 : ℝ) : ℂ) • D) V * matExp (((-(1 / 2 : ℝ) : ℝ) : ℂ) • D) +
         matExp (((-(1 / 2 : ℝ) : ℝ) : ℂ) • D) * hwFilter (((1 / 2 : ℝ) : ℂ) • D) V) := by
  let U : Matrix n n ℂ := hD.eigenvectorUnitary
  let ev : n → ℝ := hD.eigenvalues
  have hDhalf : (((1 / 2 : ℝ) : ℂ) • D).IsHermitian := by
    change ((((1 / 2 : ℝ) : ℂ) • D))ᴴ = _
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hD.eq]
  have hhw_int : MeasureTheory.Integrable (fun t : ℝ =>
      (hwDensity t : ℂ) • alphaConj (((1 / 2 : ℝ) : ℂ) • D) (Complex.I * (t : ℂ)) V) := by
    refine (hwDensity_integrable_32.mul_const (opNorm V)).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
    · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
        hwDensity_integrable_32.aestronglyMeasurable).smul
        (continuous_alphaConj_imag _ _).aestronglyMeasurable
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hwDensity_nonneg_32 t)]
      exact mul_le_mul_of_nonneg_left (opNorm_alphaConj_imag_le hDhalf t V) (hwDensity_nonneg_32 t)
  have hhw_eig : ∀ i j : n,
      toEig hD (hwFilter (((1 / 2 : ℝ) : ℂ) • D) V) i j =
        (if ev i - ev j = 0 then (1 : ℂ) else
          ((Real.tanh ((ev i - ev j) / 4) / ((ev i - ev j) / 4) : ℝ) : ℂ)) *
          toEig hD V i j := by
    intro i j
    let evalIJ : Matrix n n ℂ →L[ℂ] ℂ :=
      ({ toFun := fun M => (Uᴴ * M * U) i j
         map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
         map_smul' := fun c X => by simp } : Matrix n n ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap
    change evalIJ (∫ t : ℝ, (hwDensity t : ℂ) •
        alphaConj (((1 / 2 : ℝ) : ℂ) • D) (Complex.I * (t : ℂ)) V) = _
    rw [← evalIJ.integral_comp_comm hhw_int]
    have hpt : (fun t : ℝ => evalIJ ((hwDensity t : ℂ) •
        alphaConj (((1 / 2 : ℝ) : ℂ) • D) (Complex.I * (t : ℂ)) V)) =
        fun t : ℝ => ((hwDensity t : ℂ) *
          Complex.exp (Complex.I * (((ev i - ev j) / 2 : ℝ) : ℂ) * (t : ℂ))) * toEig hD V i j := by
      funext t
      rw [map_smul, smul_eq_mul]
      have hα : alphaConj (((1 / 2 : ℝ) : ℂ) • D) (Complex.I * (t : ℂ)) V =
          alphaConj D (Complex.I * ((t / 2 : ℝ) : ℂ)) V := by
        unfold alphaConj
        have h1 : (Complex.I * (t : ℂ)) • (((1 / 2 : ℝ) : ℂ) • D) =
            (Complex.I * ((t / 2 : ℝ) : ℂ)) • D := by rw [smul_smul]; congr 1; push_cast; ring
        have h2 : (-(Complex.I * (t : ℂ))) • (((1 / 2 : ℝ) : ℂ) • D) =
            (-(Complex.I * ((t / 2 : ℝ) : ℂ))) • D := by rw [smul_smul]; congr 1; push_cast; ring
        rw [h1, h2]
      have heval : evalIJ (alphaConj D (Complex.I * ((t / 2 : ℝ) : ℂ)) V) =
          Complex.exp (Complex.I * (((ev i - ev j) / 2 : ℝ) : ℂ) * (t : ℂ)) * toEig hD V i j := by
        change toEig hD (alphaConj D (Complex.I * ((t / 2 : ℝ) : ℂ)) V) i j = _
        rw [alphaConj_eq_alphaOp hD]; unfold alphaOp; rw [toEig_fromEig hD]
        simp only [Matrix.of_apply]; congr 2; push_cast; ring
      rw [hα, heval]; ring
    rw [hpt, MeasureTheory.integral_mul_const, hwDensity_fourier FA (ev i - ev j)]
  have hL_f := fromEig_toEig hD (∫ u in (0 : ℝ)..1,
      matExp (((-(u / 2) : ℝ) : ℂ) • D) * V * matExp (((-((1 - u) / 2) : ℝ) : ℂ) • D))
  have hR_f := fromEig_toEig hD (((1 / 2 : ℝ) : ℂ) •
      (hwFilter (((1 / 2 : ℝ) : ℂ) • D) V * matExp (((-(1 / 2 : ℝ) : ℝ) : ℂ) • D) +
       matExp (((-(1 / 2 : ℝ) : ℝ) : ℂ) • D) * hwFilter (((1 / 2 : ℝ) : ℂ) • D) V))
  rw [← hL_f, ← hR_f]
  apply congrArg (fromEig hD)
  ext i j
  let evalIJ : Matrix n n ℂ →L[ℂ] ℂ :=
    ({ toFun := fun M => (Uᴴ * M * U) i j
       map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
       map_smul' := fun c X => by simp } : Matrix n n ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap
  have hcont_u : Continuous (fun u : ℝ =>
      matExp (((-(u / 2) : ℝ) : ℂ) • D) * V * matExp (((-((1 - u) / 2) : ℝ) : ℂ) • D)) := by
    have h1 : Continuous (fun u : ℝ => matExp (((-(u / 2) : ℝ) : ℂ) • D)) :=
      (continuous_matExp_32 (n := n)).comp ((Complex.continuous_ofReal.comp
        (continuous_id.div_const 2).neg).smul continuous_const)
    have h2 : Continuous (fun u : ℝ => matExp (((-((1 - u) / 2) : ℝ) : ℂ) • D)) :=
      (continuous_matExp_32 (n := n)).comp ((Complex.continuous_ofReal.comp
        ((continuous_const.sub continuous_id).div_const 2).neg).smul continuous_const)
    exact (h1.mul continuous_const).mul h2
  have hlhs_eval : toEig hD (∫ u in (0 : ℝ)..1,
      matExp (((-(u / 2) : ℝ) : ℂ) • D) * V * matExp (((-((1 - u) / 2) : ℝ) : ℂ) • D)) i j =
      (∫ u in (0 : ℝ)..1, (Real.exp (-(u / 2) * ev i - ((1 - u) / 2) * ev j) : ℂ)) * toEig hD V i j := by
    change evalIJ (∫ u in (0 : ℝ)..1, _) = _
    rw [← evalIJ.intervalIntegral_comp_comm (hcont_u.intervalIntegrable 0 1),
      ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun u _ => ?_
    change toEig hD (matExp (((-(u / 2) : ℝ) : ℂ) • D) * V *
      matExp (((-((1 - u) / 2) : ℝ) : ℂ) • D)) i j = _
    rw [matExp_smul_eq_fromEig hD, matExp_smul_eq_fromEig hD, toEig_mul, toEig_mul,
      toEig_fromEig hD, toEig_fromEig hD]
    have hdiag1 : (Matrix.diagonal (fun k : n => Complex.exp (((-(u / 2) : ℝ) : ℂ) * (ev k : ℂ))) *
        toEig hD V *
        Matrix.diagonal (fun k : n => Complex.exp (((-((1 - u) / 2) : ℝ) : ℂ) * (ev k : ℂ)))) i j =
        Complex.exp (((-(u / 2) : ℝ) : ℂ) * (ev i : ℂ)) * toEig hD V i j *
        Complex.exp (((-((1 - u) / 2) : ℝ) : ℂ) * (ev j : ℂ)) := by
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    change (Matrix.diagonal (fun k : n => Complex.exp (((-(u / 2) : ℝ) : ℂ) * (ev k : ℂ))) *
        toEig hD V *
        Matrix.diagonal (fun k : n => Complex.exp (((-((1 - u) / 2) : ℝ) : ℂ) * (ev k : ℂ)))) i j = _
    rw [hdiag1]
    have hmul3 : Complex.exp (((-(u / 2) : ℝ) : ℂ) * (ev i : ℂ)) * toEig hD V i j *
        Complex.exp (((-((1 - u) / 2) : ℝ) : ℂ) * (ev j : ℂ)) =
        (Complex.exp (((-(u / 2) : ℝ) : ℂ) * (ev i : ℂ)) *
          Complex.exp (((-((1 - u) / 2) : ℝ) : ℂ) * (ev j : ℂ))) * toEig hD V i j := by ring
    rw [hmul3, ← Complex.exp_add, Complex.ofReal_exp]
    congr 1; congr 1; push_cast; ring
  have hrhs_eval : toEig hD (((1 / 2 : ℝ) : ℂ) •
      (hwFilter (((1 / 2 : ℝ) : ℂ) • D) V * matExp (((-(1 / 2 : ℝ) : ℝ) : ℂ) • D) +
       matExp (((-(1 / 2 : ℝ) : ℝ) : ℂ) • D) * hwFilter (((1 / 2 : ℝ) : ℂ) • D) V)) i j =
      ((1 / 2 : ℝ) : ℂ) * ((Real.exp (-(ev i) / 2) + Real.exp (-(ev j) / 2) : ℝ) : ℂ) *
        (if ev i - ev j = 0 then (1 : ℂ) else
          ((Real.tanh ((ev i - ev j) / 4) / ((ev i - ev j) / 4) : ℝ) : ℂ)) *
        toEig hD V i j := by
    have hsm : toEig hD (((1 / 2 : ℝ) : ℂ) •
        (hwFilter (((1 / 2 : ℝ) : ℂ) • D) V * matExp (((-(1 / 2 : ℝ) : ℝ) : ℂ) • D) +
         matExp (((-(1 / 2 : ℝ) : ℝ) : ℂ) • D) * hwFilter (((1 / 2 : ℝ) : ℂ) • D) V)) =
        ((1 / 2 : ℝ) : ℂ) •
          (toEig hD (hwFilter (((1 / 2 : ℝ) : ℂ) • D) V) * toEig hD (matExp (((-(1 / 2 : ℝ) : ℝ) : ℂ) • D)) +
           toEig hD (matExp (((-(1 / 2 : ℝ) : ℝ) : ℂ) • D)) * toEig hD (hwFilter (((1 / 2 : ℝ) : ℂ) • D) V)) := by
      have hadd : ∀ A B : Matrix n n ℂ, toEig hD (A + B) = toEig hD A + toEig hD B := fun A B => by
        unfold toEig; simp [Matrix.mul_add, Matrix.add_mul]
      have hsc : ∀ (c : ℂ) (A : Matrix n n ℂ), toEig hD (c • A) = c • toEig hD A := fun c A => by
        unfold toEig; simp
      rw [hsc, hadd, toEig_mul, toEig_mul]
    rw [hsm, matExp_smul_eq_fromEig hD, toEig_fromEig hD]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      smul_eq_mul, hhw_eig i j]
    have he1 : Complex.exp (((-(1 / 2 : ℝ) : ℝ) : ℂ) * (ev i : ℂ)) = (Real.exp (-(ev i) / 2) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have he2 : Complex.exp (((-(1 / 2 : ℝ) : ℝ) : ℂ) * (ev j : ℂ)) = (Real.exp (-(ev j) / 2) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    change ((1 / 2 : ℝ) : ℂ) *
        ((if ev i - ev j = 0 then (1 : ℂ) else
            ((Real.tanh ((ev i - ev j) / 4) / ((ev i - ev j) / 4) : ℝ) : ℂ)) * toEig hD V i j *
          Complex.exp (((-(1 / 2 : ℝ) : ℝ) : ℂ) * (ev j : ℂ)) +
         Complex.exp (((-(1 / 2 : ℝ) : ℝ) : ℂ) * (ev i : ℂ)) *
          ((if ev i - ev j = 0 then (1 : ℂ) else
            ((Real.tanh ((ev i - ev j) / 4) / ((ev i - ev j) / 4) : ℝ) : ℂ)) * toEig hD V i j)) = _
    rw [he1, he2]; push_cast; ring
  rw [hlhs_eval, hrhs_eval]
  congr 1
  rw [intervalIntegral.integral_ofReal]
  by_cases hdiff : ev i - ev j = 0
  · have heq : ev i = ev j := sub_eq_zero.mp hdiff
    rw [ite_eq_left_iff.mpr (fun hn => absurd hdiff hn), heq]
    have hconst : (fun u : ℝ => Real.exp (-(u / 2) * ev j - ((1 - u) / 2) * ev j)) =
        fun _ => Real.exp (-(ev j) / 2) := by
      funext u; congr 1; ring
    rw [hconst, intervalIntegral.integral_const, sub_zero, one_smul]
    push_cast; ring
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hdiff)]
    have hne : -((ev i - ev j) / 2) ≠ 0 := by intro h; exact hdiff (by linarith)
    let F : ℝ → ℝ := fun u =>
      Real.exp (-(u / 2) * ev i - ((1 - u) / 2) * ev j) / (-((ev i - ev j) / 2))
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (Real.exp (-(u / 2) * ev i - ((1 - u) / 2) * ev j)) u := by
      intro u _
      have hl : HasDerivAt (fun t : ℝ => -(t / 2) * ev i - ((1 - t) / 2) * ev j)
          (-((ev i - ev j) / 2)) u := by
        have h1 := ((hasDerivAt_id u).div_const 2).neg.mul_const (ev i)
        have h2 := (((hasDerivAt_id u).const_sub (1 : ℝ)).div_const 2).mul_const (ev j)
        refine (h1.sub h2).congr_deriv ?_; ring
      have he := (Real.hasDerivAt_exp _).comp u hl
      have hd := he.div_const (-((ev i - ev j) / 2))
      refine hd.congr_deriv ?_; field_simp [hne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun u : ℝ => Real.exp (-(u / 2) * ev i - ((1 - u) / 2) * ev j)).intervalIntegrable 0 1)]
    dsimp only [F]
    have h1 : -((1 : ℝ) / 2) * ev i - ((1 - 1) / 2) * ev j = -(ev i) / 2 := by ring
    have h0 : -((0 : ℝ) / 2) * ev i - ((1 - 0) / 2) * ev j = -(ev j) / 2 := by ring
    rw [h1, h0]
    norm_cast
    set a := ev i; set b := ev j
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hch : 0 < Real.exp ((a - b) / 4) + Real.exp (-((a - b) / 4)) := by positivity
    have hprod1 : (Real.exp (-a / 2) + Real.exp (-b / 2)) *
        (Real.exp ((a - b) / 4) - Real.exp (-((a - b) / 4))) =
        (Real.exp (-b / 2) - Real.exp (-a / 2)) *
        (Real.exp ((a - b) / 4) + Real.exp (-((a - b) / 4))) := by
      have hfactor1 : Real.exp (-a / 2) + Real.exp (-b / 2) =
          Real.exp (-(a + b) / 4) * (Real.exp (-((a - b) / 4)) + Real.exp ((a - b) / 4)) := by
        rw [mul_add, ← Real.exp_add, ← Real.exp_add]; congr 2 <;> ring
      have hfactor2 : Real.exp (-b / 2) - Real.exp (-a / 2) =
          Real.exp (-(a + b) / 4) * (Real.exp ((a - b) / 4) - Real.exp (-((a - b) / 4))) := by
        rw [mul_sub, ← Real.exp_add, ← Real.exp_add]; congr 2 <;> ring
      rw [hfactor1, hfactor2]; ring
    have hch_ne : Real.exp ((a - b) / 4) + Real.exp (-((a - b) / 4)) ≠ 0 := hch.ne'
    have hdiv_ne : (a - b) / 4 ≠ 0 := by intro h; exact hdiff (by linarith)
    have hneg_div : ∀ x : ℝ, -(x / 2) = -x / 2 := fun x => by ring
    field_simp [hne, hch_ne, hdiv_ne]
    simp only [hneg_div]
    linarith [hprod1]

/-- Exact derivative of `s ↦ gibbsPurif (D₀ + s • V)` for Hermitian `D₀, V`, expressed as
`M(s) (Ω(s))` with `M(s) Y = -(1/4) (H(s) Y + Y H(s))`. -/
private noncomputable def derivGenH {n : Type*} [Fintype n] [DecidableEq n]
    (D₀ V : Matrix n n ℂ) (s : ℝ) : Matrix n n ℂ :=
  let Ds := D₀ + (s : ℂ) • V
  hwFilter (((1 / 2 : ℝ) : ℂ) • Ds) V -
    ((Complex.re (V * gibbsState Ds).trace : ℝ) : ℂ) • (1 : Matrix n n ℂ)

private noncomputable def derivGenM {n : Type*} [Fintype n] [DecidableEq n]
    (D₀ V : Matrix n n ℂ) (s : ℝ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  let Hs := derivGenH D₀ V s
  { toFun := fun Y => ((-(1 / 4 : ℝ) : ℝ) : ℂ) • (Hs * Y + Y * Hs)
    map_add' := fun X Y => by
      ext i j; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_apply, Matrix.add_apply,
        smul_eq_mul]; ring
    map_smul' := fun c X => by
      ext i j; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Matrix.add_apply,
        smul_eq_mul, RingHom.id_apply]; ring }

private lemma hwFilter_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {M V : Matrix n n ℂ} (hM : M.IsHermitian) (hV : V.IsHermitian) :
    (hwFilter M V).IsHermitian := by
  change (hwFilter M V)ᴴ = hwFilter M V
  unfold hwFilter
  have hint : MeasureTheory.Integrable (fun u : ℝ =>
      (hwDensity u : ℂ) • alphaConj M (Complex.I * (u : ℂ)) V) := by
    refine (hwDensity_integrable_32.mul_const (opNorm V)).mono'
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable
        hwDensity_integrable_32.aestronglyMeasurable).smul
        (continuous_alphaConj_imag M V).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u => ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hwDensity_nonneg_32 u)]
    exact mul_le_mul_of_nonneg_left (opNorm_alphaConj_imag_le hM u V) (hwDensity_nonneg_32 u)
  ext i j
  let evalIJ : Matrix n n ℂ →L[ℂ] ℂ :=
    ({ toFun := fun A => A i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      Matrix n n ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap
  let evalJI : Matrix n n ℂ →L[ℂ] ℂ :=
    ({ toFun := fun A => A j i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      Matrix n n ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap
  change star (evalJI (∫ u : ℝ, _)) = evalIJ (∫ u : ℝ, _)
  rw [← evalJI.integral_comp_comm hint, ← evalIJ.integral_comp_comm hint,
    Complex.star_def, ← integral_conj]
  congr 1; funext u
  change star (((hwDensity u : ℂ) • alphaConj M (Complex.I * (u : ℂ)) V) j i) =
    ((hwDensity u : ℂ) • alphaConj M (Complex.I * (u : ℂ)) V) i j
  have hH : ((hwDensity u : ℂ) • alphaConj M (Complex.I * (u : ℂ)) V)ᴴ =
      (hwDensity u : ℂ) • alphaConj M (Complex.I * (u : ℂ)) V := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    congr 1
    unfold alphaConj
    have hU := matExp_imag_isUnitary hM u
    have hL : (matExp ((Complex.I * (u : ℂ)) • M))ᴴ = matExp ((-(Complex.I * (u : ℂ))) • M) := by
      have hmul : matExp ((Complex.I * (u : ℂ)) • M) * matExp ((-(Complex.I * (u : ℂ))) • M) = 1 := by
        unfold matExp
        have hc : Commute ((Complex.I * (u : ℂ)) • M) ((-(Complex.I * (u : ℂ))) • M) := by
          change _ * _ = _ * _; simp [smul_smul]
        rw [← Matrix.exp_add_of_commute _ _ hc, ← add_smul, add_neg_cancel, zero_smul,
          NormedSpace.exp_zero]
      calc (matExp ((Complex.I * (u : ℂ)) • M))ᴴ
          = (matExp ((Complex.I * (u : ℂ)) • M))ᴴ *
              (matExp ((Complex.I * (u : ℂ)) • M) * matExp ((-(Complex.I * (u : ℂ))) • M)) := by
            rw [hmul, Matrix.mul_one]
        _ = ((matExp ((Complex.I * (u : ℂ)) • M))ᴴ * matExp ((Complex.I * (u : ℂ)) • M)) *
              matExp ((-(Complex.I * (u : ℂ))) • M) := by simp only [Matrix.mul_assoc]
        _ = matExp ((-(Complex.I * (u : ℂ))) • M) := by rw [hU.1, Matrix.one_mul]
    have hR : (matExp ((-(Complex.I * (u : ℂ))) • M))ᴴ = matExp ((Complex.I * (u : ℂ)) • M) := by
      rw [← hL, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hL, hR, hV.eq, Matrix.mul_assoc]
  exact congr_fun (congr_fun hH i) j

private lemma opNorm_hwFilter_le (FA : ClassicalFourierInputs)
    {n : Type*} [Fintype n] [DecidableEq n] {M V : Matrix n n ℂ} (hM : M.IsHermitian) :
    opNorm (hwFilter M V) ≤ opNorm V := by
  have hint1 : ∫ u : ℝ, hwDensity u = 1 := hwDensity_integral_eq_one FA
  unfold hwFilter
  have hint : MeasureTheory.Integrable (fun u : ℝ =>
      (hwDensity u : ℂ) • alphaConj M (Complex.I * (u : ℂ)) V) := by
    refine (hwDensity_integrable_32.mul_const (opNorm V)).mono'
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable
        hwDensity_integrable_32.aestronglyMeasurable).smul
        (continuous_alphaConj_imag M V).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u => ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hwDensity_nonneg_32 u)]
    exact mul_le_mul_of_nonneg_left (opNorm_alphaConj_imag_le hM u V) (hwDensity_nonneg_32 u)
  calc opNorm (∫ u : ℝ, (hwDensity u : ℂ) • alphaConj M (Complex.I * (u : ℂ)) V)
      ≤ ∫ u : ℝ, ‖(hwDensity u : ℂ) • alphaConj M (Complex.I * (u : ℂ)) V‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, hwDensity u * opNorm V := by
        apply MeasureTheory.integral_mono hint.norm (hwDensity_integrable_32.mul_const _)
        intro u; dsimp only
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hwDensity_nonneg_32 u)]
        exact mul_le_mul_of_nonneg_left (opNorm_alphaConj_imag_le hM u V) (hwDensity_nonneg_32 u)
    _ = (∫ u : ℝ, hwDensity u) * opNorm V := MeasureTheory.integral_mul_const _ _
    _ = opNorm V := by rw [hint1, one_mul]

private lemma derivGenH_props (FA : ClassicalFourierInputs)
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {D₀ V : Matrix n n ℂ} (hD₀ : D₀.IsHermitian) (hV : V.IsHermitian) :
    (∀ s : ℝ, (derivGenH D₀ V s).IsHermitian) ∧
    (∀ s : ℝ, opNorm (derivGenH D₀ V s) ≤ 2 * opNorm V) ∧
    (∀ s : ℝ, (derivGenH D₀ V s * gibbsState (D₀ + (s : ℂ) • V)).trace = 0) ∧
    Continuous (derivGenH D₀ V) ∧
    (∀ s : ℝ, HasDerivAt (fun t : ℝ => gibbsPurif (D₀ + (t : ℂ) • V))
      (derivGenM D₀ V s (gibbsPurif (D₀ + (s : ℂ) • V))) s) := by
  have hDs : ∀ s : ℝ, (D₀ + (s : ℂ) • V).IsHermitian := fun s => by
    have hsV : ((s : ℂ) • V).IsHermitian := by
      change ((s : ℂ) • V)ᴴ = _; rw [Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal, hV.eq]
    exact hD₀.add hsV
  have hDsh : ∀ s : ℝ, (((1 / 2 : ℝ) : ℂ) • (D₀ + (s : ℂ) • V)).IsHermitian := fun s => by
    change ((((1 / 2 : ℝ) : ℂ) • (D₀ + (s : ℂ) • V)))ᴴ = _
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hDs s).eq]
  have hH_herm : ∀ s : ℝ, (derivGenH D₀ V s).IsHermitian := fun s => by
    unfold derivGenH
    have h1 := hwFilter_isHermitian (hDsh s) hV
    have h2 : (((Complex.re (V * gibbsState (D₀ + (s : ℂ) • V)).trace : ℝ) : ℂ) •
        (1 : Matrix n n ℂ)).IsHermitian := by
      change (_ • (1 : Matrix n n ℂ))ᴴ = _
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_one]
    exact h1.sub h2
  have hH_norm : ∀ s : ℝ, opNorm (derivGenH D₀ V s) ≤ 2 * opNorm V := fun s => by
    unfold derivGenH
    have h1 : opNorm (hwFilter (((1 / 2 : ℝ) : ℂ) • (D₀ + (s : ℂ) • V)) V) ≤ opNorm V :=
      opNorm_hwFilter_le FA (hDsh s)
    have hst := gibbsState_isState (hDs s)
    have h2 : opNorm (((Complex.re (V * gibbsState (D₀ + (s : ℂ) • V)).trace : ℝ) : ℂ) •
        (1 : Matrix n n ℂ)) ≤ opNorm V := by
      rw [opNorm_smul, Complex.norm_real, Real.norm_eq_abs]
      have hre := abs_re_trace_mul_le_opNorm_mul_trNorm V hst.1.isHermitian
      rw [trNorm_isState hst, mul_one] at hre
      exact le_trans (mul_le_mul_of_nonneg_left opNorm_one_le (abs_nonneg _)) (by linarith)
    exact le_trans (opNorm_sub_le _ _) (by linarith)
  have hH_tr0 : ∀ s : ℝ, (derivGenH D₀ V s * gibbsState (D₀ + (s : ℂ) • V)).trace = 0 := fun s => by
    unfold derivGenH
    set Ds := D₀ + (s : ℂ) • V
    have hst := gibbsState_isState (hDs s)
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul, hst.2, smul_eq_mul, mul_one]
    have htr_hw : (hwFilter (((1 / 2 : ℝ) : ℂ) • Ds) V * gibbsState Ds).trace =
        (V * gibbsState Ds).trace := by
      have hint1 : ∫ u : ℝ, hwDensity u = 1 := hwDensity_integral_eq_one FA
      have hint : MeasureTheory.Integrable (fun u : ℝ =>
          (hwDensity u : ℂ) • alphaConj (((1 / 2 : ℝ) : ℂ) • Ds) (Complex.I * (u : ℂ)) V) := by
        refine (hwDensity_integrable_32.mul_const (opNorm V)).mono'
          ((Complex.continuous_ofReal.comp_aestronglyMeasurable
            hwDensity_integrable_32.aestronglyMeasurable).smul
            (continuous_alphaConj_imag _ _).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun u => ?_)
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hwDensity_nonneg_32 u)]
        exact mul_le_mul_of_nonneg_left (opNorm_alphaConj_imag_le (hDsh s) u V) (hwDensity_nonneg_32 u)
      let trσ : Matrix n n ℂ →L[ℂ] ℂ :=
        ({ toFun := fun A => (A * gibbsState Ds).trace
           map_add' := fun A B => by rw [Matrix.add_mul, Matrix.trace_add]
           map_smul' := fun c A => by rw [Matrix.smul_mul, Matrix.trace_smul]; simp } :
          Matrix n n ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap
      change trσ (∫ u : ℝ, _) = _
      rw [← trσ.integral_comp_comm hint]
      have hcomm_tr : ∀ u : ℝ,
          trσ ((hwDensity u : ℂ) • alphaConj (((1 / 2 : ℝ) : ℂ) • Ds) (Complex.I * (u : ℂ)) V) =
            Complex.ofRealCLM (hwDensity u) * (V * gibbsState Ds).trace := by
        intro u
        rw [map_smul, smul_eq_mul]; congr 1
        change (alphaConj (((1 / 2 : ℝ) : ℂ) • Ds) (Complex.I * (u : ℂ)) V * gibbsState Ds).trace = _
        unfold alphaConj gibbsState
        rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]; congr 1
        have hcomm_e : matExp (-(Complex.I * (u : ℂ)) • (((1 / 2 : ℝ) : ℂ) • Ds)) * matExp (-Ds) =
            matExp (-Ds) * matExp (-(Complex.I * (u : ℂ)) • (((1 / 2 : ℝ) : ℂ) • Ds)) := by
          unfold matExp
          have hc : Commute (-(Complex.I * (u : ℂ)) • (((1 / 2 : ℝ) : ℂ) • Ds)) (-Ds) := by
            change _ * _ = _ * _; simp [smul_smul]
          rw [← Matrix.exp_add_of_commute _ _ hc, add_comm, Matrix.exp_add_of_commute _ _ hc.symm]
        have hinv_e : matExp (-(Complex.I * (u : ℂ)) • (((1 / 2 : ℝ) : ℂ) • Ds)) *
            matExp ((Complex.I * (u : ℂ)) • (((1 / 2 : ℝ) : ℂ) • Ds)) = 1 := by
          unfold matExp
          have hc : Commute (-(Complex.I * (u : ℂ)) • (((1 / 2 : ℝ) : ℂ) • Ds))
              ((Complex.I * (u : ℂ)) • (((1 / 2 : ℝ) : ℂ) • Ds)) := by
            change _ * _ = _ * _; simp [smul_smul]
          rw [← Matrix.exp_add_of_commute _ _ hc, ← add_smul, neg_add_cancel, zero_smul,
            NormedSpace.exp_zero]
        calc (matExp ((Complex.I * (u : ℂ)) • (((1 / 2 : ℝ) : ℂ) • Ds)) * V *
                matExp (-(Complex.I * (u : ℂ)) • (((1 / 2 : ℝ) : ℂ) • Ds)) * matExp (-Ds)).trace
            = (matExp ((Complex.I * (u : ℂ)) • (((1 / 2 : ℝ) : ℂ) • Ds)) * V *
                (matExp (-Ds) * matExp (-(Complex.I * (u : ℂ)) • (((1 / 2 : ℝ) : ℂ) • Ds)))).trace := by
              rw [Matrix.mul_assoc, hcomm_e]
          _ = (matExp (-(Complex.I * (u : ℂ)) • (((1 / 2 : ℝ) : ℂ) • Ds)) *
                (matExp ((Complex.I * (u : ℂ)) • (((1 / 2 : ℝ) : ℂ) • Ds)) * V * matExp (-Ds))).trace := by
              rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
          _ = ((matExp (-(Complex.I * (u : ℂ)) • (((1 / 2 : ℝ) : ℂ) • Ds)) *
                matExp ((Complex.I * (u : ℂ)) • (((1 / 2 : ℝ) : ℂ) • Ds))) * (V * matExp (-Ds))).trace := by
              simp only [Matrix.mul_assoc]
          _ = (V * matExp (-Ds)).trace := by rw [hinv_e, Matrix.one_mul]
      simp_rw [hcomm_tr]
      rw [MeasureTheory.integral_mul_const, Complex.ofRealCLM.integral_comp_comm hwDensity_integrable_32]
      simp [hint1]
    rw [htr_hw]
    have him : (V * gibbsState Ds).trace.im = 0 := by
      have hstar : star (V * gibbsState Ds).trace = (V * gibbsState Ds).trace := by
        calc star (V * gibbsState Ds).trace = (V * gibbsState Ds)ᴴ.trace :=
              (Matrix.trace_conjTranspose _).symm
          _ = ((gibbsState Ds)ᴴ * Vᴴ).trace := by rw [Matrix.conjTranspose_mul]
          _ = (gibbsState Ds * V).trace := by rw [hst.1.isHermitian.eq, hV.eq]
          _ = (V * gibbsState Ds).trace := Matrix.trace_mul_comm _ _
      have := congrArg Complex.im hstar; simp at this; linarith
    exact sub_eq_zero.mpr (Complex.ext rfl (by simp [him]))
  have hcont_exp : Continuous (fun s : ℝ => matExp (-(D₀ + (s : ℂ) • V))) :=
    continuous_matExp_32.comp (continuous_const.add (Complex.continuous_ofReal.smul continuous_const)).neg
  have hcont_tr : Continuous (fun s : ℝ => (matExp (-(D₀ + (s : ℂ) • V))).trace) := by
    have htrC : Continuous (Matrix.trace : Matrix n n ℂ → ℂ) :=
      ({ toFun := Matrix.trace, map_add' := Matrix.trace_add,
         map_smul' := fun c A => by simp [Matrix.trace_smul] } : Matrix n n ℂ →ₗ[ℂ] ℂ).continuous_of_finiteDimensional
    exact htrC.comp hcont_exp
  have htr_ne : ∀ s : ℝ, (matExp (-(D₀ + (s : ℂ) • V))).trace ≠ 0 := fun s => by
    rw [matExp_neg_eq_gibbsUnnorm (hDs s)]
    obtain ⟨htr, hpos⟩ := gibbsUnnorm_trace_pos (hDs s)
    rw [htr]; exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have hcont_σ : Continuous (fun s : ℝ => gibbsState (D₀ + (s : ℂ) • V)) :=
    (hcont_tr.inv₀ htr_ne).smul hcont_exp
  have hcont_hw : Continuous (fun s : ℝ => hwFilter (((1 / 2 : ℝ) : ℂ) • (D₀ + (s : ℂ) • V)) V) := by
    refine MeasureTheory.continuous_of_dominated (bound := fun u => hwDensity u * opNorm V) ?_ ?_
      (hwDensity_integrable_32.mul_const _) ?_
    · intro s
      exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
        hwDensity_integrable_32.aestronglyMeasurable).smul
        (continuous_alphaConj_imag _ _).aestronglyMeasurable
    · intro s; filter_upwards with u
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hwDensity_nonneg_32 u)]
      exact mul_le_mul_of_nonneg_left (opNorm_alphaConj_imag_le (hDsh s) u V) (hwDensity_nonneg_32 u)
    · filter_upwards with u
      unfold alphaConj
      have hbase : Continuous (fun s : ℝ => D₀ + (s : ℂ) • V) :=
        continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
      have hhalf : Continuous (fun s : ℝ => (((1 / 2 : ℝ) : ℂ)) • (D₀ + (s : ℂ) • V)) :=
        (continuous_const : Continuous (fun _ : ℝ => ((1 / 2 : ℝ) : ℂ))).smul hbase
      have harg1 : Continuous (fun s : ℝ =>
          (Complex.I * (u : ℂ)) • (((1 / 2 : ℝ) : ℂ) • (D₀ + (s : ℂ) • V))) :=
        (continuous_const : Continuous (fun _ : ℝ => Complex.I * (u : ℂ))).smul hhalf
      have harg2 : Continuous (fun s : ℝ =>
          (-(Complex.I * (u : ℂ))) • (((1 / 2 : ℝ) : ℂ) • (D₀ + (s : ℂ) • V))) :=
        (continuous_const : Continuous (fun _ : ℝ => -(Complex.I * (u : ℂ)))).smul hhalf
      exact (continuous_const : Continuous (fun _ : ℝ => (hwDensity u : ℂ))).smul
        ((((continuous_matExp_32 (n := n)).comp harg1).mul continuous_const).mul
          ((continuous_matExp_32 (n := n)).comp harg2))
  have hcont_H : Continuous (derivGenH D₀ V) := by
    unfold derivGenH
    have htrC : Continuous (Matrix.trace : Matrix n n ℂ → ℂ) :=
      ({ toFun := Matrix.trace, map_add' := Matrix.trace_add,
         map_smul' := fun c A => by simp [Matrix.trace_smul] } : Matrix n n ℂ →ₗ[ℂ] ℂ).continuous_of_finiteDimensional
    exact hcont_hw.sub ((Complex.continuous_ofReal.comp
      (Complex.continuous_re.comp (htrC.comp (continuous_const.mul hcont_σ)))).smul continuous_const)
  have hderiv_Ω : ∀ s : ℝ, HasDerivAt (fun t : ℝ => gibbsPurif (D₀ + (t : ℂ) • V))
      (derivGenM D₀ V s (gibbsPurif (D₀ + (s : ℂ) • V))) s := by
    intro s
    set Ds := D₀ + (s : ℂ) • V
    have heq_fun : (fun t : ℝ => gibbsPurif (D₀ + (t : ℂ) • V)) =
        fun t : ℝ => (((Real.sqrt (Complex.re (matExp (-(D₀ + (t : ℂ) • V))).trace))⁻¹ : ℝ) : ℂ) •
          matExp (((-(1 / 2 : ℝ) : ℝ) : ℂ) • (D₀ + (t : ℂ) • V)) :=
      funext fun t => gibbsPurif_eq_invSqrtZ_smul_matExp (hDs t)
    rw [heq_fun]
    have hE_deriv : HasDerivAt (fun t : ℝ => matExp (((-(1 / 2 : ℝ) : ℝ) : ℂ) • (D₀ + (t : ℂ) • V)))
        (((-(1 / 4 : ℝ) : ℝ) : ℂ) •
          (hwFilter (((1 / 2 : ℝ) : ℂ) • Ds) V * matExp (((-(1 / 2 : ℝ) : ℝ) : ℂ) • Ds) +
           matExp (((-(1 / 2 : ℝ) : ℝ) : ℂ) • Ds) * hwFilter (((1 / 2 : ℝ) : ℂ) • Ds) V)) s := by
      have haff := hasDerivAt_matExp_affine (((-(1 / 2 : ℝ) : ℝ) : ℂ) • D₀)
        (((-(1 / 2 : ℝ) : ℝ) : ℂ) • V) s
      have heq_f : (fun t : ℝ => matExp (((-(1 / 2 : ℝ) : ℝ) : ℂ) • D₀ +
          (t : ℂ) • (((-(1 / 2 : ℝ) : ℝ) : ℂ) • V))) =
          fun t : ℝ => matExp (((-(1 / 2 : ℝ) : ℝ) : ℂ) • (D₀ + (t : ℂ) • V)) := by
        funext t; congr 1; rw [smul_add, smul_comm]
      rw [heq_f] at haff
      refine haff.congr_deriv ?_
      have hpull : (∫ u in (0 : ℝ)..1,
          matExp ((u : ℂ) • (((-(1 / 2 : ℝ) : ℝ) : ℂ) • D₀ + (s : ℂ) • (((-(1 / 2 : ℝ) : ℝ) : ℂ) • V))) *
            (((-(1 / 2 : ℝ) : ℝ) : ℂ) • V) *
          matExp (((1 - u : ℝ) : ℂ) • (((-(1 / 2 : ℝ) : ℝ) : ℂ) • D₀ +
            (s : ℂ) • (((-(1 / 2 : ℝ) : ℝ) : ℂ) • V)))) =
          (((-(1 / 2 : ℝ) : ℝ) : ℂ)) •
            ∫ u in (0 : ℝ)..1,
              matExp (((-(u / 2) : ℝ) : ℂ) • Ds) * V * matExp (((-((1 - u) / 2) : ℝ) : ℂ) • Ds) := by
        rw [← intervalIntegral.integral_smul]
        refine intervalIntegral.integral_congr fun u _ => ?_
        have ha : (u : ℂ) • (((-(1 / 2 : ℝ) : ℝ) : ℂ) • D₀ + (s : ℂ) • (((-(1 / 2 : ℝ) : ℝ) : ℂ) • V)) =
            (((-(u / 2) : ℝ) : ℂ)) • Ds := by
          dsimp only [Ds]; rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
          congr 1 <;> [congr 1; congr 1] <;> push_cast <;> ring
        have hb : ((1 - u : ℝ) : ℂ) • (((-(1 / 2 : ℝ) : ℝ) : ℂ) • D₀ + (s : ℂ) • (((-(1 / 2 : ℝ) : ℝ) : ℂ) • V)) =
            (((-((1 - u) / 2) : ℝ) : ℂ)) • Ds := by
          dsimp only [Ds]; rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
          congr 1 <;> [congr 1; congr 1] <;> push_cast <;> ring
        rw [ha, hb, Matrix.mul_smul, Matrix.smul_mul]
      rw [hpull, hwFilter_half_anticomm_eq_duhamel FA (hDs s), smul_smul]
      congr 1; push_cast; ring
    have hZ_pos : 0 < Complex.re (matExp (-Ds)).trace := by
      rw [matExp_neg_eq_gibbsUnnorm (hDs s)]
      obtain ⟨htr, hpos⟩ := gibbsUnnorm_trace_pos (hDs s)
      rw [htr, Complex.ofReal_re]; exact hpos
    have hZ_deriv : HasDerivAt (fun t : ℝ => Complex.re (matExp (-(D₀ + (t : ℂ) • V))).trace)
        (-(Complex.re (V * matExp (-Ds)).trace)) s := by
      have haff := hasDerivAt_matExp_affine (-D₀) (-V) s
      have heq_f : (fun t : ℝ => matExp (-D₀ + (t : ℂ) • (-V))) =
          fun t : ℝ => matExp (-(D₀ + (t : ℂ) • V)) := by
        funext t; congr 1; rw [smul_neg, neg_add]
      rw [heq_f] at haff
      let reTrCLM : Matrix n n ℂ →L[ℝ] ℝ :=
        ({ toFun := fun A => Complex.re A.trace
           map_add' := fun A B => by rw [Matrix.trace_add, Complex.add_re]
           map_smul' := fun r A => by simp [Matrix.trace_smul] } :
          Matrix n n ℂ →ₗ[ℝ] ℝ).toContinuousLinearMap
      have htr := reTrCLM.hasFDerivAt.comp_hasDerivAt s haff
      refine htr.congr_deriv ?_
      change reTrCLM (∫ u in (0 : ℝ)..1,
        matExp ((u : ℂ) • (-D₀ + (s : ℂ) • (-V))) * (-V) *
          matExp (((1 - u : ℝ) : ℂ) • (-D₀ + (s : ℂ) • (-V)))) = _
      have hcont_z : Continuous (fun u : ℝ =>
          matExp ((u : ℂ) • (-D₀ + (s : ℂ) • (-V))) * (-V) *
            matExp (((1 - u : ℝ) : ℂ) • (-D₀ + (s : ℂ) • (-V)))) :=
        ((continuous_matExp_32.comp (Complex.continuous_ofReal.smul continuous_const)).mul continuous_const).mul
          (continuous_matExp_32.comp
            ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul continuous_const))
      rw [← reTrCLM.intervalIntegral_comp_comm (hcont_z.intervalIntegrable 0 1)]
      have hpt : ∀ u : ℝ,
          reTrCLM (matExp ((u : ℂ) • (-D₀ + (s : ℂ) • (-V))) * (-V) *
            matExp (((1 - u : ℝ) : ℂ) • (-D₀ + (s : ℂ) • (-V)))) =
            -(Complex.re (V * matExp (-Ds)).trace) := by
        intro u
        have hX : -D₀ + (s : ℂ) • (-V) = -Ds := by dsimp only [Ds]; rw [smul_neg, neg_add]
        rw [hX]
        change Complex.re ((matExp ((u : ℂ) • (-Ds)) * (-V) * matExp (((1 - u : ℝ) : ℂ) • (-Ds))).trace) = _
        have hmul : matExp (((1 - u : ℝ) : ℂ) • (-Ds)) * matExp ((u : ℂ) • (-Ds)) = matExp (-Ds) := by
          unfold matExp
          have hc : Commute (((1 - u : ℝ) : ℂ) • (-Ds)) ((u : ℂ) • (-Ds)) := by
            change _ * _ = _ * _
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
          rw [← Matrix.exp_add_of_commute _ _ hc, ← add_smul]
          have h1 : ((1 - u : ℝ) : ℂ) + (u : ℂ) = 1 := by push_cast; ring
          rw [h1, one_smul]
        rw [Matrix.trace_mul_cycle, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re,
          hmul, Matrix.trace_mul_comm]
      simp_rw [hpt]
      rw [intervalIntegral.integral_const, sub_zero, one_smul]
    have hZ_eq_real : (matExp (-Ds)).trace = ((Complex.re (matExp (-Ds)).trace : ℝ) : ℂ) := by
      rw [matExp_neg_eq_gibbsUnnorm (hDs s)]
      obtain ⟨htr, _⟩ := gibbsUnnorm_trace_pos (hDs s)
      rw [htr, Complex.ofReal_re]
    have hZ_invSqrt : HasDerivAt
        (fun t : ℝ => (((Real.sqrt (Complex.re (matExp (-(D₀ + (t : ℂ) • V))).trace))⁻¹ : ℝ) : ℂ))
        ((((1 / 2 : ℝ) * Complex.re (V * gibbsState Ds).trace *
          (Real.sqrt (Complex.re (matExp (-Ds)).trace))⁻¹ : ℝ) : ℂ)) s := by
      have hsqrt_at : HasDerivAt Real.sqrt ((2 * Real.sqrt (Complex.re (matExp (-Ds)).trace))⁻¹)
          (Complex.re (matExp (-Ds)).trace) := by
        have hpow := Real.hasDerivAt_rpow_const (x := Complex.re (matExp (-Ds)).trace)
          (p := (1 / 2 : ℝ)) (Or.inl hZ_pos.ne')
        have hsqrt_eq : Real.sqrt = fun x : ℝ => x ^ (1 / 2 : ℝ) := funext Real.sqrt_eq_rpow
        have hpow' : HasDerivAt Real.sqrt
            ((1 / 2 : ℝ) * (Complex.re (matExp (-Ds)).trace) ^ ((1 / 2 : ℝ) - 1))
            (Complex.re (matExp (-Ds)).trace) := by
          rwa [← hsqrt_eq] at hpow
        refine hpow'.congr_deriv ?_
        have h1 : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by ring
        rw [h1, Real.rpow_neg hZ_pos.le, ← Real.sqrt_eq_rpow]
        have hrt_ne : Real.sqrt (Complex.re (matExp (-Ds)).trace) ≠ 0 := (Real.sqrt_pos.mpr hZ_pos).ne'
        field_simp [hrt_ne]
      have hsq := hsqrt_at.comp s hZ_deriv
      have hinv := hsq.inv (Real.sqrt_pos.mpr hZ_pos).ne'
      have hC := hinv.ofReal_comp
      refine hC.congr_deriv ?_
      congr 1
      have hgs : Complex.re (V * gibbsState Ds).trace =
          Complex.re (V * matExp (-Ds)).trace / Complex.re (matExp (-Ds)).trace := by
        unfold gibbsState
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hZ_eq_real, ← Complex.ofReal_inv,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, inv_mul_eq_div,
          Complex.ofReal_re]
      rw [hgs]
      set Zre : ℝ := Complex.re (matExp (-Ds)).trace
      have hsq_eq : Real.sqrt Zre ^ 2 = Zre := Real.sq_sqrt hZ_pos.le
      have hrt_ne : Real.sqrt Zre ≠ 0 := (Real.sqrt_pos.mpr hZ_pos).ne'
      have hcomp_val : (Real.sqrt ∘ fun t : ℝ => Complex.re (matExp (-(D₀ + (t : ℂ) • V))).trace) s =
          Real.sqrt Zre := rfl
      rw [hcomp_val]
      field_simp [hrt_ne, hZ_pos.ne']
      rw [hsq_eq]; ring
    have hprod := hZ_invSqrt.smul hE_deriv
    refine hprod.congr_deriv ?_
    rw [gibbsPurif_eq_invSqrtZ_smul_matExp (hDs s)]
    set z : ℂ := (((Real.sqrt (Complex.re (matExp (-Ds)).trace))⁻¹ : ℝ) : ℂ)
    set E : Matrix n n ℂ := matExp (((-(1 / 2 : ℝ) : ℝ) : ℂ) • Ds)
    set H0 : Matrix n n ℂ := hwFilter (((1 / 2 : ℝ) : ℂ) • Ds) V
    set c : ℂ := ((Complex.re (V * gibbsState Ds).trace : ℝ) : ℂ)
    have h1 : (((1 / 2 : ℝ) * Complex.re (V * gibbsState Ds).trace *
        (Real.sqrt (Complex.re (matExp (-Ds)).trace))⁻¹ : ℝ) : ℂ) =
        ((1 / 2 : ℝ) : ℂ) * c * z := by dsimp only [c, z]; push_cast; ring
    change z • (((-(1 / 4 : ℝ) : ℝ) : ℂ) • (H0 * E + E * H0)) +
        (((1 / 2 : ℝ) * Complex.re (V * gibbsState Ds).trace *
          (Real.sqrt (Complex.re (matExp (-Ds)).trace))⁻¹ : ℝ) : ℂ) • E =
      (((-(1 / 4 : ℝ) : ℝ) : ℂ)) • ((H0 - c • 1) * (z • E) + (z • E) * (H0 - c • 1))
    rw [h1]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.sub_apply,
      smul_eq_mul]
    push_cast; ring
  exact ⟨hH_herm, hH_norm, hH_tr0, hcont_H, hderiv_Ω⟩

private lemma incidentTerms_supported_ball {d q r₀ : ℕ} {J : ℝ}
    (I : Interaction d q r₀ J) (Λ : Finset (Site d)) (x : Site d) :
    ∃ V₀ : Op d q (ball Λ x r₀),
      V₀.IsHermitian ∧ opNorm V₀ ≤ J ∧
      incidentTerms I Λ x = embedOp (Finset.filter_subset _ _) V₀ ∧
      ∀ (B : Finset (Site d)) (_hB : B ⊆ Λ) (hr : ball Λ x r₀ ⊆ B),
        incidentTerms I B x = embedOp hr V₀ := by
  let S := ball Λ x r₀
  have hS : S ⊆ Λ := Finset.filter_subset _ _
  let V₀ : Op d q S := incidentTerms I S x
  have hV₀_herm : V₀.IsHermitian := incidentTerms_isHermitian I S x
  have hV₀_norm : opNorm V₀ ≤ J := by
    unfold V₀ incidentTerms opNorm
    calc ‖∑ Z ∈ (S.powerset.filter (fun Z => x ∈ Z)).attach,
            embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1)‖
        ≤ ∑ Z ∈ (S.powerset.filter (fun Z => x ∈ Z)).attach,
            ‖embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ Z ∈ (S.powerset.filter (fun Z => x ∈ Z)).attach, opNorm (I.term Z.1) :=
          Finset.sum_le_sum fun Z _ => opNorm_embedOp_le _ _
      _ = ∑ Z ∈ S.powerset.filter (fun Z => x ∈ Z), opNorm (I.term Z) :=
          Finset.sum_attach (s := S.powerset.filter (fun Z => x ∈ Z)) (f := fun Z => opNorm (I.term Z))
      _ ≤ J := I.strength_bound S x
  have hgen : ∀ (B : Finset (Site d)) (hB : B ⊆ Λ) (hr : S ⊆ B),
      incidentTerms I B x = embedOp hr V₀ := by
    intro B _ hr
    let emb : Op d q S →ₗ[ℂ] Op d q B :=
      { toFun := embedOp hr, map_add' := embedOp_add hr, map_smul' := embedOp_smul hr }
    change incidentTerms I B x = emb V₀
    unfold V₀ incidentTerms
    rw [map_sum]
    let f : Finset (Site d) → Op d q B := fun Z =>
      if hZ : Z ⊆ B then embedOp hZ (I.term Z) else 0
    have hL : ∑ Z ∈ (B.powerset.filter (fun Z => x ∈ Z)).attach,
        embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1) =
        ∑ Z ∈ B.powerset.filter (fun Z => x ∈ Z), f Z := by
      rw [← Finset.sum_attach (s := B.powerset.filter (fun Z => x ∈ Z)) (f := f)]
      apply Finset.sum_congr rfl; intro Z _
      have hZ : Z.1 ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1
      simp only [f, hZ, ↓reduceDIte]
    have hR : ∑ Z ∈ (S.powerset.filter (fun Z => x ∈ Z)).attach,
        emb (embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1)) =
        ∑ Z ∈ S.powerset.filter (fun Z => x ∈ Z), f Z := by
      rw [← Finset.sum_attach (s := S.powerset.filter (fun Z => x ∈ Z)) (f := f)]
      apply Finset.sum_congr rfl; intro Z _
      have hZS : Z.1 ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1
      have hZB : Z.1 ⊆ B := hZS.trans hr
      simp only [f, hZB, ↓reduceDIte, emb, LinearMap.coe_mk, AddHom.coe_mk]
      exact (embedOp_trans hZS hr (I.term Z.1)).symm
    rw [hL, hR]
    symm; apply Finset.sum_subset
    · intro Z hZ
      simp only [Finset.mem_filter, Finset.mem_powerset] at hZ ⊢
      exact ⟨hZ.1.trans hr, hZ.2⟩
    · intro Z hZ hnot
      simp only [Finset.mem_filter, Finset.mem_powerset] at hZ hnot
      have hterm0 : I.term Z = 0 := by
        by_contra hne
        have hdiam : diam Z ≤ r₀ := by
          by_contra hgt; push Not at hgt; exact hne (I.term_range Z hgt)
        apply hnot; refine ⟨fun z hz => ?_, hZ.2⟩
        refine Finset.mem_filter.mpr ⟨‹B ⊆ Λ› (hZ.1 hz), le_trans ?_ hdiam⟩
        exact Finset.le_sup (b := (x, z)) (f := fun p : Site d × Site d => l1Dist p.1 p.2)
          (Finset.mem_product.mpr ⟨hZ.2, hz⟩)
      simp only [f, hZ.1, ↓reduceDIte, hterm0, embedOp_zero]
  exact ⟨V₀, hV₀_herm, hV₀_norm, hgen Λ Finset.Subset.rfl hS, hgen⟩

private lemma hwFilter_half_ball_cut {d q r₀ : ℕ} {J : ℝ}
    (LR : LiebRobinsonInputs d q r₀ J) (FA : ClassicalFourierInputs) :
    ∃ C_H c_H : ℝ, 0 < C_H ∧ 0 < c_H ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)) (x : Site d) (hx : x ∈ Λ)
        (r : ℕ) (hr : r₀ ≤ r) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1),
        let B := ball Λ x r
        let hB : B ⊆ Λ := Finset.filter_subset _ _
        let D := partialInsertionHam I Λ x s
        let DB := partialInsertionHam I B x s
        let Vx := incidentTerms I Λ x
        let VB := incidentTerms I B x
        opNorm (hwFilter (((1 / 2 : ℝ) : ℂ) • D) Vx -
          embedOp hB (hwFilter (((1 / 2 : ℝ) : ℂ) • DB) VB)) ≤
          C_H * Real.exp (-c_H * (r : ℝ)) := by
  obtain ⟨C_cut, v_cut, c_cut, hC_cut, hv_cut, hc_cut, hcut⟩ := hamiltonian_lr_cut_proved LR r₀
  let α : ℝ := c_cut / (2 * (v_cut / 2 + 1))
  have hα : 0 < α := by positivity
  let c_H : ℝ := min (Real.pi * α) (c_cut / 2)
  have hc_H : 0 < c_H := lt_min (mul_pos Real.pi_pos hα) (half_pos hc_cut)
  let r_thr : ℕ := Nat.ceil (1 / α)
  let Jp : ℝ := max J 1
  have hJp : 0 < Jp := lt_of_lt_of_le zero_lt_one (le_max_right J 1)
  let C_H : ℝ := max (2 * Jp * Real.exp (c_H * (r_thr : ℝ)))
    (C_cut * Jp + 2 * Jp * (16 / Real.pi ^ 2) + 1)
  have hC_H : 0 < C_H := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_H, c_H, hC_H, hc_H, ?_⟩
  intro I Λ x hx r hr s hs
  dsimp only
  let B := ball Λ x r
  have hB : B ⊆ Λ := Finset.filter_subset _ _
  let D := partialInsertionHam I Λ x s
  let DB := partialInsertionHam I B x s
  let Vx := incidentTerms I Λ x
  let VB := incidentTerms I B x
  obtain ⟨V₀, _, hV₀_norm, hVx_eq, hVB_eq⟩ := incidentTerms_supported_ball I Λ x
  have hVsubB : ball Λ x r₀ ⊆ B := fun z hz => by
    have hz' := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hz'.1, le_trans hz'.2 hr⟩
  have hVx_eq' : Vx = embedOp (Finset.filter_subset _ _) V₀ := hVx_eq
  have hVB_eq' : VB = embedOp hVsubB V₀ := hVB_eq B hB hVsubB
  have hVx_norm : opNorm Vx ≤ J := by rw [hVx_eq']; exact le_trans (opNorm_embedOp_le _ _) hV₀_norm
  have hVB_norm : opNorm VB ≤ J := by rw [hVB_eq']; exact le_trans (opNorm_embedOp_le _ _) hV₀_norm
  have hD_herm : D.IsHermitian := partialInsertionHam_isHermitian I Λ x s
  have hDB_herm : DB.IsHermitian := partialInsertionHam_isHermitian I B x s
  have hDh_herm : (((1 / 2 : ℝ) : ℂ) • D).IsHermitian := by
    change ((((1 / 2 : ℝ) : ℂ) • D))ᴴ = _
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hD_herm.eq]
  have hDBh_herm : (((1 / 2 : ℝ) : ℂ) • DB).IsHermitian := by
    change ((((1 / 2 : ℝ) : ℂ) • DB))ᴴ = _
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hDB_herm.eq]
  by_cases hr_small : r < r_thr
  · have htriv : opNorm (hwFilter (((1 / 2 : ℝ) : ℂ) • D) Vx -
        embedOp hB (hwFilter (((1 / 2 : ℝ) : ℂ) • DB) VB)) ≤ 2 * Jp := by
      calc opNorm _ ≤ opNorm (hwFilter (((1 / 2 : ℝ) : ℂ) • D) Vx) +
              opNorm (embedOp hB (hwFilter (((1 / 2 : ℝ) : ℂ) • DB) VB)) := opNorm_sub_le _ _
        _ ≤ opNorm Vx + opNorm VB :=
            add_le_add (opNorm_hwFilter_le FA hDh_herm)
              (le_trans (opNorm_embedOp_le hB _) (opNorm_hwFilter_le FA hDBh_herm))
        _ ≤ J + J := add_le_add hVx_norm hVB_norm
        _ ≤ 2 * Jp := by have := le_max_left J 1; linarith
    have hr_le : (r : ℝ) ≤ (r_thr : ℝ) := by exact_mod_cast hr_small.le
    have hexp_ge : 1 ≤ Real.exp (c_H * (r_thr : ℝ)) * Real.exp (-c_H * (r : ℝ)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    have hC1 : 2 * Jp * Real.exp (c_H * (r_thr : ℝ)) ≤ C_H := le_max_left _ _
    calc opNorm _ ≤ 2 * Jp := htriv
      _ ≤ 2 * Jp * (Real.exp (c_H * (r_thr : ℝ)) * Real.exp (-c_H * (r : ℝ))) := by nlinarith
      _ = (2 * Jp * Real.exp (c_H * (r_thr : ℝ))) * Real.exp (-c_H * (r : ℝ)) := by ring
      _ ≤ C_H * Real.exp (-c_H * (r : ℝ)) := mul_le_mul_of_nonneg_right hC1 (Real.exp_pos _).le
  · push Not at hr_small
    let T : ℝ := α * (r : ℝ)
    have hT_ge1 : 1 ≤ T := by
      have h1 : 1 / α ≤ (r_thr : ℝ) := Nat.le_ceil (1 / α)
      have h2 : (r_thr : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_small
      have h3 := (div_le_iff₀ hα).mp (le_trans h1 h2)
      dsimp only [T]; linarith
    have hVx_B : Vx = embedOp hB VB := by rw [hVx_eq', hVB_eq']; exact embedOp_trans hVsubB hB V₀
    let f₁ : ℝ → Op d q Λ := fun u =>
      (hwDensity u : ℂ) • alphaConj (((1 / 2 : ℝ) : ℂ) • D) (Complex.I * (u : ℂ)) Vx
    let f₂ : ℝ → Op d q Λ := fun u =>
      (hwDensity u : ℂ) • alphaConj (((1 / 2 : ℝ) : ℂ) • embedOp hB DB) (Complex.I * (u : ℂ)) Vx
    have hDBe_h : (((1 / 2 : ℝ) : ℂ) • embedOp hB DB).IsHermitian := by
      change ((((1 / 2 : ℝ) : ℂ) • embedOp hB DB))ᴴ = _
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        (embedOp_isHermitian hB hDB_herm).eq]
    have hf₁_int : MeasureTheory.Integrable f₁ := by
      refine (hwDensity_integrable_32.mul_const J).mono'
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable
          hwDensity_integrable_32.aestronglyMeasurable).smul
          (continuous_alphaConj_imag _ _).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun u => ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hwDensity_nonneg_32 u)]
      exact mul_le_mul_of_nonneg_left (le_trans (opNorm_alphaConj_imag_le hDh_herm u Vx) hVx_norm)
        (hwDensity_nonneg_32 u)
    have hf₂_int : MeasureTheory.Integrable f₂ := by
      refine (hwDensity_integrable_32.mul_const J).mono'
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable
          hwDensity_integrable_32.aestronglyMeasurable).smul
          (continuous_alphaConj_imag _ _).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun u => ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hwDensity_nonneg_32 u)]
      exact mul_le_mul_of_nonneg_left (le_trans (opNorm_alphaConj_imag_le hDBe_h u Vx) hVx_norm)
        (hwDensity_nonneg_32 u)
    have hemb_hw : embedOp hB (hwFilter (((1 / 2 : ℝ) : ℂ) • DB) VB) = ∫ u : ℝ, f₂ u := by
      let embCLM : Op d q B →L[ℂ] Op d q Λ :=
        ({ toFun := embedOp hB, map_add' := embedOp_add hB,
           map_smul' := embedOp_smul hB } : Op d q B →ₗ[ℂ] Op d q Λ).toContinuousLinearMap
      have hB_int : MeasureTheory.Integrable (fun u : ℝ =>
          (hwDensity u : ℂ) • alphaConj (((1 / 2 : ℝ) : ℂ) • DB) (Complex.I * (u : ℂ)) VB) := by
        refine (hwDensity_integrable_32.mul_const J).mono'
          ((Complex.continuous_ofReal.comp_aestronglyMeasurable
            hwDensity_integrable_32.aestronglyMeasurable).smul
            (continuous_alphaConj_imag _ _).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun u => ?_)
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hwDensity_nonneg_32 u)]
        exact mul_le_mul_of_nonneg_left (le_trans (opNorm_alphaConj_imag_le hDBh_herm u VB) hVB_norm)
          (hwDensity_nonneg_32 u)
      change embCLM (∫ u : ℝ, _) = _
      rw [← embCLM.integral_comp_comm hB_int]
      congr 1; funext u
      change embedOp hB ((hwDensity u : ℂ) • alphaConj (((1 / 2 : ℝ) : ℂ) • DB) (Complex.I * (u : ℂ)) VB) = f₂ u
      dsimp only [f₂]
      rw [embedOp_smul, ← alphaConj_embedOp, embedOp_smul, hVx_B]
    have hdiff_eq : hwFilter (((1 / 2 : ℝ) : ℂ) • D) Vx -
        embedOp hB (hwFilter (((1 / 2 : ℝ) : ℂ) • DB) VB) = ∫ u : ℝ, (f₁ u - f₂ u) := by
      rw [hemb_hw]; exact (MeasureTheory.integral_sub hf₁_int hf₂_int).symm
    have hS_meas : MeasurableSet {u : ℝ | |u| ≤ T} :=
      (isClosed_le continuous_abs continuous_const).measurableSet
    have hnorm_split : opNorm (∫ u : ℝ, (f₁ u - f₂ u)) ≤
        (∫ u in {u : ℝ | |u| ≤ T}, ‖f₁ u - f₂ u‖) +
        (∫ u in {u : ℝ | |u| ≤ T}ᶜ, ‖f₁ u - f₂ u‖) := by
      have hsp := MeasureTheory.integral_add_compl hS_meas (hf₁_int.sub hf₂_int).norm
      exact le_trans (MeasureTheory.norm_integral_le_integral_norm _) (by simpa [Pi.sub_apply] using hsp.ge)
    have hint1 : ∫ u : ℝ, hwDensity u = 1 := hwDensity_integral_eq_one FA
    let Is := scaleIncidentInteraction I x s hs
    have hD_Is : D = inducedHam Is Λ := (inducedHam_scaleIncidentInteraction I Λ x s hs).symm
    have hDB_Is : DB = inducedHam Is B := (inducedHam_scaleIncidentInteraction I B x s hs).symm
    have hinner : ∫ u in {u : ℝ | |u| ≤ T}, ‖f₁ u - f₂ u‖ ≤
        C_cut * Jp * Real.exp (-c_H * (r : ℝ)) := by
      have hpt : ∀ u ∈ {u : ℝ | |u| ≤ T},
          ‖f₁ u - f₂ u‖ ≤ hwDensity u * (C_cut * Jp * Real.exp (-c_H * (r : ℝ))) := by
        intro u hu
        dsimp only [f₁, f₂]
        rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hwDensity_nonneg_32 u)]
        apply mul_le_mul_of_nonneg_left _ (hwDensity_nonneg_32 u)
        have hrew : ∀ (M : Op d q Λ),
            alphaConj (((1 / 2 : ℝ) : ℂ) • M) (Complex.I * (u : ℂ)) Vx =
              alphaConj M (Complex.I * ((u / 2 : ℝ) : ℂ)) Vx := fun M => by
          unfold alphaConj
          have h1 : (Complex.I * (u : ℂ)) • (((1 / 2 : ℝ) : ℂ) • M) =
              (Complex.I * ((u / 2 : ℝ) : ℂ)) • M := by rw [smul_smul]; congr 1; push_cast; ring
          have h2 : (-(Complex.I * (u : ℂ))) • (((1 / 2 : ℝ) : ℂ) • M) =
              (-(Complex.I * ((u / 2 : ℝ) : ℂ))) • M := by rw [smul_smul]; congr 1; push_cast; ring
          rw [h1, h2]
        rw [hrew D, hrew (embedOp hB DB), hD_Is, hDB_Is, hVx_eq']
        have hc := hcut Is Λ ∅ (Finset.empty_subset Λ) x hx r hr 0 V₀ (u / 2)
          Matrix.isHermitian_zero (Finset.disjoint_empty_right _)
        simp only [embedOp_zero, add_zero] at hc
        have huT : |u| ≤ T := hu
        have habs_half : |u / 2| = |u| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hT_exp : |u| / 2 ≤ Real.exp T := by
          have := Real.add_one_le_exp T; linarith
        have hcomb : Real.exp T * Real.exp (v_cut * (|u| / 2) - c_cut * (r : ℝ)) ≤
            Real.exp (-c_H * (r : ℝ)) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
          have hcH_le : c_H ≤ c_cut / 2 := min_le_right _ _
          have hTeq : (v_cut / 2 + 1) * T = (c_cut / 2) * (r : ℝ) := by
            dsimp only [T, α]; field_simp
          nlinarith [Nat.cast_nonneg (α := ℝ) r]
        have hVle : opNorm V₀ ≤ Jp := le_trans hV₀_norm (le_max_left J 1)
        calc opNorm _ ≤ C_cut * |u / 2| * Real.exp (v_cut * |u / 2| - c_cut * (r : ℝ)) * opNorm V₀ := hc
          _ = C_cut * opNorm V₀ * ((|u| / 2) * Real.exp (v_cut * (|u| / 2) - c_cut * (r : ℝ))) := by
              rw [habs_half]; ring
          _ ≤ C_cut * Jp * (Real.exp T * Real.exp (v_cut * (|u| / 2) - c_cut * (r : ℝ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hVle hC_cut.le)
                (mul_le_mul_of_nonneg_right hT_exp (Real.exp_pos _).le)
                (by positivity) (by positivity)
          _ ≤ C_cut * Jp * Real.exp (-c_H * (r : ℝ)) :=
              mul_le_mul_of_nonneg_left hcomb (by positivity)
      have h1 := MeasureTheory.setIntegral_mono_on (hf₁_int.sub hf₂_int).norm.integrableOn
        (hwDensity_integrable_32.mul_const _).integrableOn hS_meas hpt
      rw [MeasureTheory.integral_mul_const] at h1
      have h2 : ∫ u in {u : ℝ | |u| ≤ T}, hwDensity u ≤ 1 := by
        rw [← hint1]
        exact MeasureTheory.setIntegral_le_integral hwDensity_integrable_32
          (Filter.Eventually.of_forall hwDensity_nonneg_32)
      exact le_trans h1 (mul_le_of_le_one_left (by positivity) h2)
    have houter : ∫ u in {u : ℝ | |u| ≤ T}ᶜ, ‖f₁ u - f₂ u‖ ≤
        2 * Jp * (16 / Real.pi ^ 2) * Real.exp (-c_H * (r : ℝ)) := by
      have hpt : ∀ u ∈ {u : ℝ | |u| ≤ T}ᶜ, ‖f₁ u - f₂ u‖ ≤ hwDensity u * (2 * Jp) := by
        intro u _
        dsimp only [f₁, f₂]
        rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hwDensity_nonneg_32 u)]
        apply mul_le_mul_of_nonneg_left _ (hwDensity_nonneg_32 u)
        have h1 := le_trans (opNorm_alphaConj_imag_le hDh_herm u Vx) hVx_norm
        have h2 := le_trans (opNorm_alphaConj_imag_le hDBe_h u Vx) hVx_norm
        have hJ := le_max_left J 1
        exact le_trans (opNorm_sub_le _ _) (by linarith)
      have h1 := MeasureTheory.setIntegral_mono_on (hf₁_int.sub hf₂_int).norm.integrableOn
        (hwDensity_integrable_32.mul_const _).integrableOn hS_meas.compl hpt
      rw [MeasureTheory.integral_mul_const] at h1
      have h2 := hwDensity_tail_le_32 hT_ge1
      have hexp : Real.exp (-Real.pi * T) ≤ Real.exp (-c_H * (r : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hcH_le : c_H ≤ Real.pi * α := min_le_left _ _
        dsimp only [T]; nlinarith [Nat.cast_nonneg (α := ℝ) r]
      calc ∫ u in {u : ℝ | |u| ≤ T}ᶜ, ‖f₁ u - f₂ u‖
          ≤ (∫ u in {u : ℝ | |u| ≤ T}ᶜ, hwDensity u) * (2 * Jp) := h1
        _ ≤ ((16 / Real.pi ^ 2) * Real.exp (-Real.pi * T)) * (2 * Jp) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ ≤ ((16 / Real.pi ^ 2) * Real.exp (-c_H * (r : ℝ))) * (2 * Jp) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity)) (by positivity)
        _ = 2 * Jp * (16 / Real.pi ^ 2) * Real.exp (-c_H * (r : ℝ)) := by ring
    have hC2 : C_cut * Jp + 2 * Jp * (16 / Real.pi ^ 2) ≤ C_H :=
      le_trans (by linarith) (le_max_right _ _)
    rw [hdiff_eq]
    calc opNorm (∫ u : ℝ, (f₁ u - f₂ u))
        ≤ C_cut * Jp * Real.exp (-c_H * (r : ℝ)) +
          2 * Jp * (16 / Real.pi ^ 2) * Real.exp (-c_H * (r : ℝ)) :=
          le_trans hnorm_split (add_le_add hinner houter)
      _ = (C_cut * Jp + 2 * Jp * (16 / Real.pi ^ 2)) * Real.exp (-c_H * (r : ℝ)) := by ring
      _ ≤ C_H * Real.exp (-c_H * (r : ℝ)) := mul_le_mul_of_nonneg_right hC2 (Real.exp_pos _).le

end HWFourierAndDeriv

/-! ### Section 2: Vectorization, `conjSuperOp`, and Continuous PSD Resolvent Calculus -/

section VectorizationAndResolvent

variable {n : Type*} [Fintype n] [DecidableEq n]

private def matToVec32 (A : Matrix n n ℂ) : EuclideanSpace ℂ (n × n) :=
  WithLp.toLp 2 (fun p : n × n => A p.1 p.2)

private def vecToMat32 (v : EuclideanSpace ℂ (n × n)) : Matrix n n ℂ :=
  Matrix.of fun i j => v.ofLp (i, j)

private def vecMat32 (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Matrix (n × n) (n × n) ℂ :=
  Matrix.of fun p q => Φ (Matrix.single q.1 q.2 (1 : ℂ)) p.1 p.2

private noncomputable def unvecMat32 (M : Matrix (n × n) (n × n) ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun A := vecToMat32 (Matrix.toEuclideanLin M (matToVec32 A))
  map_add' A B := by
    ext i j
    simp [vecToMat32, matToVec32, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' c A := by
    ext i j
    simp [vecToMat32, matToVec32, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Finset.mul_sum, mul_left_comm]

omit [DecidableEq n] in
private lemma inner_matToVec32 (X Y : Matrix n n ℂ) :
    inner ℂ (matToVec32 X) (matToVec32 Y) = hsInner X Y := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, matToVec32, Pi.star_apply,
    Fintype.sum_prod_type, hsInner, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

omit [DecidableEq n] in
private lemma norm_matToVec32 (A : Matrix n n ℂ) : ‖matToVec32 A‖ = hsNorm A := by
  have hsq : ‖matToVec32 A‖ ^ 2 = (hsNorm A) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, hsNorm_sq_eq_sum_mat]; rfl
  nlinarith [norm_nonneg (matToVec32 A), hsNorm_nonneg_mat A]

private lemma toEuclideanLin_vecMat32 (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (A : Matrix n n ℂ) :
    Matrix.toEuclideanLin (vecMat32 Φ) (matToVec32 A) = matToVec32 (Φ A) := by
  have hA : A = ∑ i : n, ∑ j : n, A i j • Matrix.single i j (1 : ℂ) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp [Matrix.single]
      · intro j _ hjb; simp [Matrix.single, hjb]
      · intro h; exact absurd (Finset.mem_univ b) h
    · intro i _ hia; exact Finset.sum_eq_zero fun j _ => by simp [Matrix.single, hia]
    · intro h; exact absurd (Finset.mem_univ a) h
  ext ⟨a, b⟩
  change ∑ q : n × n, Φ (Matrix.single q.1 q.2 (1 : ℂ)) a b * A q.1 q.2 = (Φ A) a b
  conv_rhs => rw [hA]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

private lemma vecMat32_unvecMat32 (M : Matrix (n × n) (n × n) ℂ) : vecMat32 (unvecMat32 M) = M := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [vecMat32, unvecMat32, LinearMap.coe_mk, AddHom.coe_mk, vecToMat32, Matrix.of_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, matToVec32]
  rw [Finset.sum_eq_single (c, d)]
  · simp [Matrix.single]
  · intro ⟨i, j⟩ _ hij
    have hne : ¬(c = i ∧ d = j) := fun h => hij (Prod.ext h.1.symm h.2.symm)
    simp [Matrix.single, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma unvecMat32_vecMat32 (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    unvecMat32 (vecMat32 Φ) = Φ := by
  ext A a b
  change (vecToMat32 (Matrix.toEuclideanLin (vecMat32 Φ) (matToVec32 A))) a b = (Φ A) a b
  rw [toEuclideanLin_vecMat32]; rfl

private lemma vecMat32_injective : Function.Injective (vecMat32 (n := n)) := fun Φ Ψ h => by
  rw [← unvecMat32_vecMat32 Φ, ← unvecMat32_vecMat32 Ψ, h]

omit [Fintype n] in
private lemma vecMat32_add (Φ Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    vecMat32 (Φ + Ψ) = vecMat32 Φ + vecMat32 Ψ := by ext p q; simp [vecMat32]

omit [Fintype n] in
private lemma vecMat32_sub (Φ Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    vecMat32 (Φ - Ψ) = vecMat32 Φ - vecMat32 Ψ := by ext p q; simp [vecMat32]

omit [Fintype n] in
private lemma vecMat32_smul (c : ℂ) (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    vecMat32 (c • Φ) = c • vecMat32 Φ := by ext p q; simp [vecMat32]

omit [Fintype n] in
private lemma vecMat32_id : vecMat32 (LinearMap.id : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [vecMat32, LinearMap.id_apply, Matrix.of_apply, Matrix.one_apply, Matrix.single]
  by_cases h : (a, b) = (c, d)
  · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; simp
  · have hne : ¬(c = a ∧ d = b) := fun h' => h (Prod.ext h'.1.symm h'.2.symm)
    simp [h, hne]

private lemma vecMat32_comp (Φ Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    vecMat32 (Φ.comp Ψ) = vecMat32 Φ * vecMat32 Ψ := by
  apply Matrix.toEuclideanLin.injective
  ext v ⟨a, b⟩
  have hv : v = matToVec32 (vecToMat32 v) := by ext ⟨i, j⟩; rfl
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  rw [toEuclideanLin_vecMat32, LinearMap.comp_apply]
  have hmul : Matrix.toEuclideanLin (vecMat32 Φ * vecMat32 Ψ) (matToVec32 (vecToMat32 v)) =
      Matrix.toEuclideanLin (vecMat32 Φ)
        (Matrix.toEuclideanLin (vecMat32 Ψ) (matToVec32 (vecToMat32 v))) := by
    ext p; change ((vecMat32 Φ * vecMat32 Ψ) *ᵥ _) p = (vecMat32 Φ *ᵥ (vecMat32 Ψ *ᵥ _)) p
    rw [Matrix.mulVec_mulVec]
  rw [hmul, toEuclideanLin_vecMat32, toEuclideanLin_vecMat32]

private lemma superOpHSNorm_eq_opNorm_vecMat32 [Nonempty n]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    superOpHSNorm Φ = opNorm (vecMat32 Φ) := by
  apply le_antisymm
  · refine superOpHSNorm_le_of_bound Φ (opNorm_nonneg _) fun Y => ?_
    rw [← norm_matToVec32 (Φ Y), ← toEuclideanLin_vecMat32, ← norm_matToVec32 Y]
    unfold opNorm; rw [Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin (vecMat32 Φ)).toContinuousLinearMap _
  · unfold opNorm; rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (superOpHSNorm_nonneg Φ) fun v => ?_
    have hv : v = matToVec32 (vecToMat32 v) := by ext ⟨i, j⟩; rfl
    change ‖Matrix.toEuclideanLin (vecMat32 Φ) v‖ ≤ superOpHSNorm Φ * ‖v‖
    conv_lhs => rw [hv]
    rw [toEuclideanLin_vecMat32, norm_matToVec32, hv, norm_matToVec32]
    exact hsNorm_apply_le Φ (vecToMat32 v)

private lemma hsInner_vecMat32 (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (X Y : Matrix n n ℂ) :
    hsInner X (Φ Y) = star (matToVec32 X).ofLp ⬝ᵥ (vecMat32 Φ) *ᵥ (matToVec32 Y).ofLp := by
  rw [← inner_matToVec32, ← toEuclideanLin_vecMat32, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm]
  rfl

private lemma vecMat32_isHermitian_iff (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    (vecMat32 Φ).IsHermitian ↔ ∀ X Y : Matrix n n ℂ, hsInner (Φ X) Y = hsInner X (Φ Y) := by
  constructor
  · intro hH X Y
    have h1 : hsInner (Φ X) Y = star (hsInner Y (Φ X)) := by
      simp [hsInner, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul]
    rw [h1, hsInner_vecMat32, hsInner_vecMat32]
    have hdot : star (star (matToVec32 Y).ofLp ⬝ᵥ vecMat32 Φ *ᵥ (matToVec32 X).ofLp) =
        star (matToVec32 X).ofLp ⬝ᵥ (vecMat32 Φ)ᴴ *ᵥ (matToVec32 Y).ofLp := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
        Matrix.conjTranspose_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hdot, hH.eq]
  · intro hsym
    ext p q
    let Xp : Matrix n n ℂ := Matrix.single p.1 p.2 (1 : ℂ)
    let Xq : Matrix n n ℂ := Matrix.single q.1 q.2 (1 : ℂ)
    have h := hsym Xp Xq
    have h1 : hsInner (Φ Xp) Xq = star (vecMat32 Φ q p) := by
      simp only [hsInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Xq, Matrix.single, vecMat32, Matrix.of_apply, Xp]
      rw [Finset.sum_eq_single q.2]
      · rw [Finset.sum_eq_single q.1]
        · simp
        · intro i _ hi; simp [Ne.symm hi]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro j _ hj; apply Finset.sum_eq_zero; intro i _; simp [Ne.symm hj]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have h2 : hsInner Xp (Φ Xq) = vecMat32 Φ p q := by
      simp only [hsInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Xp, Matrix.single, vecMat32, Matrix.of_apply, Xq]
      rw [Finset.sum_eq_single p.2]
      · rw [Finset.sum_eq_single p.1]
        · simp
        · intro i _ hi; simp [Ne.symm hi]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro j _ hj; apply Finset.sum_eq_zero; intro i _; simp [Ne.symm hj]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [h1, h2] at h
    simpa [Matrix.conjTranspose_apply] using h

private lemma vecMat32_posSemidef_iff (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    (vecMat32 Φ).PosSemidef ↔
      (∀ X Y : Matrix n n ℂ, hsInner (Φ X) Y = hsInner X (Φ Y)) ∧
      (∀ X : Matrix n n ℂ, 0 ≤ Complex.re (hsInner X (Φ X))) := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, vecMat32_isHermitian_iff]
  constructor
  · rintro ⟨hH, hnn⟩
    refine ⟨hH, fun X => ?_⟩
    rw [hsInner_vecMat32]
    have h := hnn (matToVec32 X).ofLp
    exact (Complex.le_def.mp h).1
  · rintro ⟨hH, hnn⟩
    refine ⟨hH, fun v => ?_⟩
    let X : Matrix n n ℂ := Matrix.of fun i j => v (i, j)
    have hv : (matToVec32 X).ofLp = v := rfl
    rw [← hv, ← hsInner_vecMat32]
    have hstar : star (hsInner X (Φ X)) = hsInner X (Φ X) := by
      have h1 : star (hsInner X (Φ X)) = hsInner (Φ X) X := by
        simp [hsInner, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul]
      rw [h1, hH X X]
    have him : (hsInner X (Φ X)).im = 0 := by
      have := congrArg Complex.im hstar; simp at this; linarith
    exact Complex.le_def.mpr ⟨hnn X, by simp [him]⟩

/-- Hermiticity-conjugation involution on superoperators: `(conjSuperOp Φ) Y = (Φ Yᴴ)ᴴ`. -/
private def conjSuperOp (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun Y := (Φ Yᴴ)ᴴ
  map_add' X Y := by rw [Matrix.conjTranspose_add, map_add, Matrix.conjTranspose_add]
  map_smul' c X := by
    rw [Matrix.conjTranspose_smul, map_smul, Matrix.conjTranspose_smul, star_star,
      RingHom.id_apply]

omit [DecidableEq n] in
private lemma conjSuperOp_selfAdj {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : ∀ X Y, hsInner (Φ X) Y = hsInner X (Φ Y)) :
    ∀ X Y, hsInner (conjSuperOp Φ X) Y = hsInner X (conjSuperOp Φ Y) := by
  intro X Y
  change hsInner (Φ Xᴴ)ᴴ Y = hsInner X (Φ Yᴴ)ᴴ
  unfold hsInner
  rw [Matrix.conjTranspose_conjTranspose]
  have h1 : (Φ Xᴴ * Y).trace = hsInner Yᴴ (Φ Xᴴ) := by
    unfold hsInner; rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
  have h2 : (Xᴴ * (Φ Yᴴ)ᴴ).trace = hsInner (Φ Yᴴ) Xᴴ := by
    unfold hsInner; rw [Matrix.trace_mul_comm]
  rw [h1, ← hΦ Yᴴ Xᴴ, h2]

omit [DecidableEq n] in
private lemma conjSuperOp_hsInner_self (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (Y : Matrix n n ℂ) :
    Complex.re (hsInner Y (conjSuperOp Φ Y)) = Complex.re (hsInner Yᴴ (Φ Yᴴ)) := by
  change Complex.re ((Yᴴ * (Φ Yᴴ)ᴴ).trace) = Complex.re (((Yᴴ)ᴴ * Φ Yᴴ).trace)
  have h : (Yᴴ * (Φ Yᴴ)ᴴ).trace = star (((Yᴴ)ᴴ * Φ Yᴴ).trace) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.trace_mul_comm]
  rw [h, Complex.star_def, Complex.conj_re]

private lemma superOpHSNorm_conjSuperOp (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    superOpHSNorm (conjSuperOp Φ) = superOpHSNorm Φ := by
  apply le_antisymm
  · refine superOpHSNorm_le_of_bound _ (superOpHSNorm_nonneg Φ) fun Y => ?_
    change hsNorm (Φ Yᴴ)ᴴ ≤ _
    rw [hsNorm_conjTranspose, ← hsNorm_conjTranspose Y]
    exact hsNorm_apply_le Φ Yᴴ
  · refine superOpHSNorm_le_of_bound _ (superOpHSNorm_nonneg _) fun Y => ?_
    have h1 : Φ Y = (conjSuperOp Φ Yᴴ)ᴴ := by
      simp [conjSuperOp, Matrix.conjTranspose_conjTranspose]
    rw [h1, hsNorm_conjTranspose, ← hsNorm_conjTranspose Y]
    exact hsNorm_apply_le (conjSuperOp Φ) Yᴴ

private lemma conjSuperOp_sub (Φ Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    conjSuperOp (Φ - Ψ) = conjSuperOp Φ - conjSuperOp Ψ := by
  ext Y i j; simp [conjSuperOp]

private lemma preservesHermitian_symm (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    PreservesHermitian ((((1 / 2 : ℝ) : ℂ)) • (Φ + conjSuperOp Φ)) := by
  intro X
  change (((1 / 2 : ℝ) : ℂ)) • (Φ Xᴴ + (Φ (Xᴴ)ᴴ)ᴴ) =
    ((((1 / 2 : ℝ) : ℂ)) • (Φ X + (Φ Xᴴ)ᴴ))ᴴ
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose, add_comm]

/-- Continuous PSD resolvent `Q = α (A + α I)⁻¹` and complementary `P = I - Q`. -/
private noncomputable def superOpQ (A : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (α : ℝ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  (α : ℂ) • unvecMat32 ((vecMat32 A + (α : ℂ) • (1 : Matrix (n × n) (n × n) ℂ))⁻¹)

private noncomputable def superOpP (A : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (α : ℝ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  LinearMap.id - superOpQ A α

private lemma vecMat32_Q_spectral {A : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {α : ℝ}
    (hA : (vecMat32 A).PosSemidef) (hα : 0 < α) :
    let hH := hA.isHermitian
    let U : Matrix (n × n) (n × n) ℂ := hH.eigenvectorUnitary
    let ev : n × n → ℝ := hH.eigenvalues
    vecMat32 (superOpQ A α) =
      U * Matrix.diagonal (fun p => ((α / (ev p + α) : ℝ) : ℂ)) * Uᴴ ∧
    vecMat32 (superOpP A α) =
      U * Matrix.diagonal (fun p => ((ev p / (ev p + α) : ℝ) : ℂ)) * Uᴴ ∧
    (vecMat32 A + (α : ℂ) • 1) * (vecMat32 A + (α : ℂ) • 1)⁻¹ = 1 ∧
    (vecMat32 A + (α : ℂ) • 1)⁻¹ * (vecMat32 A + (α : ℂ) • 1) = 1 := by
  intro hH U ev
  have hUUh : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hUhU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : vecMat32 A = U * Matrix.diagonal (fun p => (ev p : ℂ)) * Uᴴ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hH.spectral_theorem
  have hshift : vecMat32 A + (α : ℂ) • 1 =
      U * Matrix.diagonal (fun p => ((ev p + α : ℝ) : ℂ)) * Uᴴ := by
    have h1 : (α : ℂ) • (1 : Matrix (n × n) (n × n) ℂ) =
        U * Matrix.diagonal (fun _ : n × n => (α : ℂ)) * Uᴴ := by
      have hd : Matrix.diagonal (fun _ : n × n => (α : ℂ)) = (α : ℂ) • 1 := by
        ext p q; by_cases hpq : p = q <;> simp [hpq]
      rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUUh]
    rw [hspec, h1, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext p q; by_cases hpq : p = q <;> simp [hpq]
  let invD : Matrix (n × n) (n × n) ℂ :=
    U * Matrix.diagonal (fun p => (((ev p + α)⁻¹ : ℝ) : ℂ)) * Uᴴ
  have hev_pos : ∀ p, 0 < ev p + α := fun p => add_pos_of_nonneg_of_pos (hA.eigenvalues_nonneg p) hα
  have hmulR : (vecMat32 A + (α : ℂ) • 1) * invD = 1 := by
    rw [hshift]
    calc U * Matrix.diagonal (fun p => ((ev p + α : ℝ) : ℂ)) * Uᴴ *
          (U * Matrix.diagonal (fun p => (((ev p + α)⁻¹ : ℝ) : ℂ)) * Uᴴ)
        = U * Matrix.diagonal (fun p => ((ev p + α : ℝ) : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun p => (((ev p + α)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun p => ((ev p + α : ℝ) : ℂ)) *
            Matrix.diagonal (fun p => (((ev p + α)⁻¹ : ℝ) : ℂ))) * Uᴴ := by
          rw [hUhU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᴴ := by
          congr 2; ext p q; by_cases hpq : p = q
          · subst hpq
            simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
            rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hev_pos p).ne', Complex.ofReal_one]
          · simp [hpq]
      _ = 1 := by rw [Matrix.mul_one, hUUh]
  have hmulL : invD * (vecMat32 A + (α : ℂ) • 1) = 1 := mul_eq_one_comm.mp hmulR
  have hinv_eq : (vecMat32 A + (α : ℂ) • 1)⁻¹ = invD := Matrix.inv_eq_right_inv hmulR
  have hQ_eq : vecMat32 (superOpQ A α) =
      U * Matrix.diagonal (fun p => ((α / (ev p + α) : ℝ) : ℂ)) * Uᴴ := by
    unfold superOpQ
    rw [vecMat32_smul, vecMat32_unvecMat32, hinv_eq]
    dsimp only [invD]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext p q; by_cases hpq : p = q
    · subst hpq
      simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
      rw [← Complex.ofReal_mul, div_eq_mul_inv]
    · simp [hpq]
  have hP_eq : vecMat32 (superOpP A α) =
      U * Matrix.diagonal (fun p => ((ev p / (ev p + α) : ℝ) : ℂ)) * Uᴴ := by
    unfold superOpP
    rw [vecMat32_sub, vecMat32_id, hQ_eq]
    have h1 : (1 : Matrix (n × n) (n × n) ℂ) = U * Matrix.diagonal (fun _ : n × n => (1 : ℂ)) * Uᴴ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hUUh]
    conv_lhs => rw [h1]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext p q; by_cases hpq : p = q
    · subst hpq
      simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq]
      have hne : ev p + α ≠ 0 := (hev_pos p).ne'
      norm_cast; field_simp [hne]; ring
    · simp [hpq]
  exact ⟨hQ_eq, hP_eq, hinv_eq ▸ hmulR, hinv_eq ▸ hmulL⟩

/-- Complete resolvent toolkit for a PSD superoperator `A` and parameter `α > 0`. -/
private lemma superOpQP_props [Nonempty n] {A : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {α : ℝ}
    (hA : (vecMat32 A).PosSemidef) (hα : 0 < α) :
    (∀ X Y, hsInner (superOpQ A α X) Y = hsInner X (superOpQ A α Y)) ∧
    (∀ X Y, hsInner (superOpP A α X) Y = hsInner X (superOpP A α Y)) ∧
    superOpHSNorm (superOpQ A α) ≤ 1 ∧
    superOpHSNorm (superOpP A α) ≤ 1 ∧
    (∀ X, Complex.re (hsInner (superOpQ A α X) (A (superOpQ A α X))) ≤ (α / 4) * (hsNorm X) ^ 2) ∧
    (∀ Y, (hsNorm (superOpP A α Y)) ^ 2 ≤ (4 * α)⁻¹ * Complex.re (hsInner Y (A Y))) ∧
    (∀ Ω, A Ω = 0 → superOpP A α Ω = 0 ∧ superOpQ A α Ω = Ω) := by
  obtain ⟨hQ, hP, _, hL⟩ := vecMat32_Q_spectral hA hα
  let hH := hA.isHermitian
  let U : Matrix (n × n) (n × n) ℂ := hH.eigenvectorUnitary
  let ev : n × n → ℝ := hH.eigenvalues
  have hev_nn : ∀ p, 0 ≤ ev p := hA.eigenvalues_nonneg
  have hev_pos : ∀ p, 0 < ev p + α := fun p => add_pos_of_nonneg_of_pos (hev_nn p) hα
  have hUUh : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hUhU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hU1 : opNorm U ≤ 1 := opNorm_eigenvectorUnitary_le hH
  have hUh1 : opNorm Uᴴ ≤ 1 := by rw [opNorm_conjTranspose]; exact hU1
  have hQ_herm : (vecMat32 (superOpQ A α)).IsHermitian := by
    change (vecMat32 (superOpQ A α))ᴴ = vecMat32 (superOpQ A α)
    rw [hQ, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    congr 2; ext p q; by_cases hpq : p = q
    · subst hpq; simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, hpq, Ne.symm hpq]
  have hP_herm : (vecMat32 (superOpP A α)).IsHermitian := by
    change (vecMat32 (superOpP A α))ᴴ = vecMat32 (superOpP A α)
    rw [hP, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    congr 2; ext p q; by_cases hpq : p = q
    · subst hpq; simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, hpq, Ne.symm hpq]
  have hQ_norm : superOpHSNorm (superOpQ A α) ≤ 1 := by
    rw [superOpHSNorm_eq_opNorm_vecMat32, hQ]
    have hd : opNorm (Matrix.diagonal (fun p => ((α / (ev p + α) : ℝ) : ℂ))) ≤ 1 := by
      refine opNorm_diagonal_le _ 1 zero_le_one fun p => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hα (hev_pos p)),
        div_le_one (hev_pos p)]
      linarith [hev_nn p]
    calc opNorm (U * Matrix.diagonal _ * Uᴴ)
        ≤ (opNorm U * opNorm (Matrix.diagonal _)) * opNorm Uᴴ :=
          le_trans (opNorm_mul_le _ _) (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _))
      _ ≤ (1 * 1) * 1 := mul_le_mul (mul_le_mul hU1 hd (opNorm_nonneg _) zero_le_one) hUh1
          (opNorm_nonneg _) (by norm_num)
      _ = 1 := by ring
  have hP_norm : superOpHSNorm (superOpP A α) ≤ 1 := by
    rw [superOpHSNorm_eq_opNorm_vecMat32, hP]
    have hd : opNorm (Matrix.diagonal (fun p => ((ev p / (ev p + α) : ℝ) : ℂ))) ≤ 1 := by
      refine opNorm_diagonal_le _ 1 zero_le_one fun p => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hev_nn p) (hev_pos p).le),
        div_le_one (hev_pos p)]
      linarith
    calc opNorm (U * Matrix.diagonal _ * Uᴴ)
        ≤ (opNorm U * opNorm (Matrix.diagonal _)) * opNorm Uᴴ :=
          le_trans (opNorm_mul_le _ _) (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _))
      _ ≤ (1 * 1) * 1 := mul_le_mul (mul_le_mul hU1 hd (opNorm_nonneg _) zero_le_one) hUh1
          (opNorm_nonneg _) (by norm_num)
      _ = 1 := by ring
  have hquad_diag : ∀ (f : n × n → ℝ) (X : Matrix n n ℂ),
      Complex.re (star (matToVec32 X).ofLp ⬝ᵥ
        (U * Matrix.diagonal (fun p => (f p : ℂ)) * Uᴴ) *ᵥ (matToVec32 X).ofLp) =
        ∑ p : n × n, f p * ‖(Uᴴ *ᵥ (matToVec32 X).ofLp) p‖ ^ 2 := by
    intro f X
    set w := Uᴴ *ᵥ (matToVec32 X).ofLp
    have h1 : star (matToVec32 X).ofLp ⬝ᵥ
        (U * Matrix.diagonal (fun p => (f p : ℂ)) * Uᴴ) *ᵥ (matToVec32 X).ofLp =
        star w ⬝ᵥ (Matrix.diagonal (fun p => (f p : ℂ)) *ᵥ w) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      congr 1; dsimp only [w]; rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [h1]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h2 : star (w p) * ((f p : ℂ) * w p) = (f p : ℂ) * (star (w p) * w p) := by ring
    rw [h2, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have hw_norm_sq : ∀ X : Matrix n n ℂ,
      ∑ p : n × n, ‖(Uᴴ *ᵥ (matToVec32 X).ofLp) p‖ ^ 2 = (hsNorm X) ^ 2 := by
    intro X
    have h := hquad_diag (fun _ => 1) X
    simp only [Complex.ofReal_one, Matrix.diagonal_one, Matrix.mul_one, one_mul] at h
    rw [hUUh, Matrix.one_mulVec] at h
    have hhs : Complex.re (star (matToVec32 X).ofLp ⬝ᵥ (matToVec32 X).ofLp) = (hsNorm X) ^ 2 := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_matToVec32, hsNorm_sq]
      rfl
    linarith
  have hspec : vecMat32 A = U * Matrix.diagonal (fun p => (ev p : ℂ)) * Uᴴ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hH.spectral_theorem
  have hQAQ : ∀ X : Matrix n n ℂ,
      Complex.re (hsInner (superOpQ A α X) (A (superOpQ A α X))) ≤ (α / 4) * (hsNorm X) ^ 2 := by
    intro X
    have h1 : hsInner (superOpQ A α X) (A (superOpQ A α X)) =
        hsInner X (((superOpQ A α).comp (A.comp (superOpQ A α))) X) := by
      rw [(vecMat32_isHermitian_iff _).mp hQ_herm]; rfl
    have hprod : vecMat32 ((superOpQ A α).comp (A.comp (superOpQ A α))) =
        U * Matrix.diagonal (fun p => (((ev p * (α / (ev p + α)) ^ 2) : ℝ) : ℂ)) * Uᴴ := by
      have hmid : vecMat32 ((superOpQ A α).comp (A.comp (superOpQ A α))) =
          (U * Matrix.diagonal (fun p => ((α / (ev p + α) : ℝ) : ℂ)) * Uᴴ) *
          ((U * Matrix.diagonal (fun p => (ev p : ℂ)) * Uᴴ) *
            (U * Matrix.diagonal (fun p => ((α / (ev p + α) : ℝ) : ℂ)) * Uᴴ)) := by
        rw [vecMat32_comp, vecMat32_comp, hQ]
        exact congrArg (fun M => _ * (M * _)) hspec
      rw [hmid]
      calc (U * Matrix.diagonal (fun p => ((α / (ev p + α) : ℝ) : ℂ)) * Uᴴ) *
            ((U * Matrix.diagonal (fun p => (ev p : ℂ)) * Uᴴ) *
              (U * Matrix.diagonal (fun p => ((α / (ev p + α) : ℝ) : ℂ)) * Uᴴ))
          = U * Matrix.diagonal (fun p => ((α / (ev p + α) : ℝ) : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun p => (ev p : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun p => ((α / (ev p + α) : ℝ) : ℂ)) * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun p => ((α / (ev p + α) : ℝ) : ℂ)) *
              Matrix.diagonal (fun p => (ev p : ℂ)) *
              Matrix.diagonal (fun p => ((α / (ev p + α) : ℝ) : ℂ))) * Uᴴ := by
            rw [hUhU, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by
            congr 2; ext p q; by_cases hpq : p = q
            · subst hpq; simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
              push_cast; ring
            · simp [hpq]
    rw [h1, hsInner_vecMat32, hprod, hquad_diag, ← hw_norm_sq X, Finset.mul_sum]
    apply Finset.sum_le_sum; intro p _
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hsq : 4 * (ev p * α) ≤ (ev p + α) ^ 2 := by nlinarith [sq_nonneg (ev p - α)]
    have hpos2 : 0 < (ev p + α) ^ 2 := sq_pos_of_pos (hev_pos p)
    rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ hpos2 (by norm_num : (0 : ℝ) < 4)]
    nlinarith [hα]
  have hPY : ∀ Y : Matrix n n ℂ,
      (hsNorm (superOpP A α Y)) ^ 2 ≤ (4 * α)⁻¹ * Complex.re (hsInner Y (A Y)) := by
    intro Y
    have h1 : (hsNorm (superOpP A α Y)) ^ 2 =
        Complex.re (hsInner Y (((superOpP A α).comp (superOpP A α)) Y)) := by
      rw [hsNorm_sq]
      change Complex.re (hsInner (superOpP A α Y) (superOpP A α Y)) = _
      rw [(vecMat32_isHermitian_iff _).mp hP_herm]; rfl
    have hprod : vecMat32 ((superOpP A α).comp (superOpP A α)) =
        U * Matrix.diagonal (fun p => (((ev p / (ev p + α)) ^ 2 : ℝ) : ℂ)) * Uᴴ := by
      rw [vecMat32_comp, hP]
      calc (U * Matrix.diagonal (fun p => ((ev p / (ev p + α) : ℝ) : ℂ)) * Uᴴ) *
            (U * Matrix.diagonal (fun p => ((ev p / (ev p + α) : ℝ) : ℂ)) * Uᴴ)
          = U * Matrix.diagonal (fun p => ((ev p / (ev p + α) : ℝ) : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun p => ((ev p / (ev p + α) : ℝ) : ℂ)) * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun p => ((ev p / (ev p + α) : ℝ) : ℂ)) *
              Matrix.diagonal (fun p => ((ev p / (ev p + α) : ℝ) : ℂ))) * Uᴴ := by
            rw [hUhU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by
            congr 2; ext p q; by_cases hpq : p = q
            · subst hpq; simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
              push_cast; ring
            · simp [hpq]
    have hAY : Complex.re (hsInner Y (A Y)) = ∑ p : n × n, ev p * ‖(Uᴴ *ᵥ (matToVec32 Y).ofLp) p‖ ^ 2 := by
      rw [hsInner_vecMat32]
      conv_lhs => rw [hspec]
      exact hquad_diag ev Y
    rw [h1, hsInner_vecMat32, hprod, hquad_diag, hAY, Finset.mul_sum]
    apply Finset.sum_le_sum; intro p _
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hsq : 4 * (ev p * α) ≤ (ev p + α) ^ 2 := by nlinarith [sq_nonneg (ev p - α)]
    have hpos2 : 0 < (ev p + α) ^ 2 := sq_pos_of_pos (hev_pos p)
    rw [div_pow, inv_mul_eq_div, div_le_div_iff₀ hpos2 (by positivity)]
    nlinarith [hev_nn p]
  have hkill : ∀ Ω : Matrix n n ℂ, A Ω = 0 → superOpP A α Ω = 0 ∧ superOpQ A α Ω = Ω := by
    intro Ω hΩ
    have hQΩ : superOpQ A α Ω = Ω := by
      let S : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ := A + (α : ℂ) • LinearMap.id
      have h1 : S Ω = (α : ℂ) • Ω := by
        dsimp only [S]; simp [hΩ]
      have hcomp : (superOpQ A α).comp S = (α : ℂ) • LinearMap.id := by
        apply vecMat32_injective
        rw [vecMat32_comp, vecMat32_smul, vecMat32_id]
        dsimp only [S]; rw [vecMat32_add, vecMat32_smul, vecMat32_id]
        unfold superOpQ; rw [vecMat32_smul, vecMat32_unvecMat32, Matrix.smul_mul, hL]
      have h2 := congrFun (congrArg DFunLike.coe hcomp) Ω
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at h2
      rw [h1, map_smul] at h2
      exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr hα.ne') h2
    refine ⟨?_, hQΩ⟩
    simp [superOpP, hQΩ]
  exact ⟨(vecMat32_isHermitian_iff _).mp hQ_herm, (vecMat32_isHermitian_iff _).mp hP_herm,
    hQ_norm, hP_norm, hQAQ, hPY, hkill⟩

/-- Resolvent preserves `PreservesHermitian`. -/
private lemma superOpQP_preservesHermitian {A : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {α : ℝ}
    (hA : (vecMat32 A).PosSemidef) (hα : 0 < α) (hAH : PreservesHermitian A) :
    PreservesHermitian (superOpQ A α) ∧ PreservesHermitian (superOpP A α) := by
  obtain ⟨_, _, hR, hL⟩ := vecMat32_Q_spectral hA hα
  let S : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ := A + (α : ℂ) • LinearMap.id
  have hQ_herm : PreservesHermitian (superOpQ A α) := by
    intro X
    have hcomp : S.comp (superOpQ A α) = (α : ℂ) • LinearMap.id := by
      apply vecMat32_injective
      rw [vecMat32_comp, vecMat32_smul, vecMat32_id]
      dsimp only [S]; rw [vecMat32_add, vecMat32_smul, vecMat32_id]
      unfold superOpQ; rw [vecMat32_smul, vecMat32_unvecMat32, Matrix.mul_smul, hR]
    have hcompL : (superOpQ A α).comp S = (α : ℂ) • LinearMap.id := by
      apply vecMat32_injective
      rw [vecMat32_comp, vecMat32_smul, vecMat32_id]
      dsimp only [S]; rw [vecMat32_add, vecMat32_smul, vecMat32_id]
      unfold superOpQ; rw [vecMat32_smul, vecMat32_unvecMat32, Matrix.smul_mul, hL]
    have hshiftH : PreservesHermitian S := fun Y => by
      dsimp only [S]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, hAH Y,
        Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    have h1 : S (superOpQ A α Xᴴ) = S (superOpQ A α X)ᴴ := by
      have hL1 := congrFun (congrArg DFunLike.coe hcomp) Xᴴ
      have hL2 := congrArg Matrix.conjTranspose (congrFun (congrArg DFunLike.coe hcomp) X)
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
        Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal] at hL1 hL2
      rw [hL1, hshiftH, hL2]
    have h2 := congrArg (superOpQ A α) h1
    have h3 := congrFun (congrArg DFunLike.coe hcompL) (superOpQ A α Xᴴ)
    have h4 := congrFun (congrArg DFunLike.coe hcompL) (superOpQ A α X)ᴴ
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at h3 h4
    rw [h3, h4] at h2
    exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr hα.ne') h2
  refine ⟨hQ_herm, fun X => ?_⟩
  simp [superOpP, hQ_herm X]

/-- Resolvent perturbation bound: `‖Q₁ - Q₂‖ ≤ α⁻¹ ‖A₁ - A₂‖`. -/
private lemma superOpQP_perturbation [Nonempty n]
    {A₁ A₂ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {α : ℝ}
    (hA₁ : (vecMat32 A₁).PosSemidef) (hA₂ : (vecMat32 A₂).PosSemidef) (hα : 0 < α) :
    superOpHSNorm (superOpQ A₁ α - superOpQ A₂ α) ≤ α⁻¹ * superOpHSNorm (A₁ - A₂) ∧
    superOpHSNorm (superOpP A₁ α - superOpP A₂ α) ≤ α⁻¹ * superOpHSNorm (A₁ - A₂) := by
  obtain ⟨_, _, _, hL₁⟩ := vecMat32_Q_spectral hA₁ hα
  obtain ⟨_, _, hR₂, _⟩ := vecMat32_Q_spectral hA₂ hα
  obtain ⟨_, _, hQ₁n, _, _, _, _⟩ := superOpQP_props hA₁ hα
  obtain ⟨_, _, hQ₂n, _, _, _, _⟩ := superOpQP_props hA₂ hα
  have hid : vecMat32 (superOpQ A₁ α - superOpQ A₂ α) =
      ((α⁻¹ : ℝ) : ℂ) • (vecMat32 (superOpQ A₁ α) * (vecMat32 A₂ - vecMat32 A₁) *
        vecMat32 (superOpQ A₂ α)) := by
    rw [vecMat32_sub]
    unfold superOpQ
    rw [vecMat32_smul, vecMat32_smul, vecMat32_unvecMat32, vecMat32_unvecMat32]
    set M₁ := vecMat32 A₁ + (α : ℂ) • (1 : Matrix (n × n) (n × n) ℂ)
    set M₂ := vecMat32 A₂ + (α : ℂ) • (1 : Matrix (n × n) (n × n) ℂ)
    have hdiff : vecMat32 A₂ - vecMat32 A₁ = M₂ - M₁ := by dsimp only [M₁, M₂]; abel
    rw [hdiff]
    have hres : M₁⁻¹ - M₂⁻¹ = M₁⁻¹ * (M₂ - M₁) * M₂⁻¹ := by
      symm
      calc M₁⁻¹ * (M₂ - M₁) * M₂⁻¹
          = M₁⁻¹ * (M₂ * M₂⁻¹) - (M₁⁻¹ * M₁) * M₂⁻¹ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = M₁⁻¹ - M₂⁻¹ := by rw [hR₂, hL₁, Matrix.mul_one, Matrix.one_mul]
    rw [← smul_sub, hres]
    have hαne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1; rw [Complex.ofReal_inv]; field_simp [hαne]
  have hQ_le : superOpHSNorm (superOpQ A₁ α - superOpQ A₂ α) ≤ α⁻¹ * superOpHSNorm (A₁ - A₂) := by
    rw [superOpHSNorm_eq_opNorm_vecMat32, hid, opNorm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hα)]
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hα).le
    have hQ₁' : opNorm (vecMat32 (superOpQ A₁ α)) ≤ 1 := by rwa [← superOpHSNorm_eq_opNorm_vecMat32]
    have hQ₂' : opNorm (vecMat32 (superOpQ A₂ α)) ≤ 1 := by rwa [← superOpHSNorm_eq_opNorm_vecMat32]
    have hA_eq : opNorm (vecMat32 A₂ - vecMat32 A₁) = superOpHSNorm (A₁ - A₂) := by
      rw [superOpHSNorm_eq_opNorm_vecMat32, vecMat32_sub, ← opNorm_neg, neg_sub]
    calc opNorm (vecMat32 (superOpQ A₁ α) * (vecMat32 A₂ - vecMat32 A₁) * vecMat32 (superOpQ A₂ α))
        ≤ (opNorm (vecMat32 (superOpQ A₁ α)) * opNorm (vecMat32 A₂ - vecMat32 A₁)) *
            opNorm (vecMat32 (superOpQ A₂ α)) :=
          le_trans (opNorm_mul_le _ _) (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _))
      _ ≤ (1 * superOpHSNorm (A₁ - A₂)) * 1 := by
          rw [hA_eq]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hQ₁' (superOpHSNorm_nonneg _))
            hQ₂' (opNorm_nonneg _) (by linarith [superOpHSNorm_nonneg (A₁ - A₂)])
      _ = superOpHSNorm (A₁ - A₂) := by ring
  refine ⟨hQ_le, ?_⟩
  have hPeq : superOpP A₁ α - superOpP A₂ α = -(superOpQ A₁ α - superOpQ A₂ α) := by
    unfold superOpP; abel
  rw [hPeq, superOpHSNorm_neg]
  exact hQ_le

/-- Continuity of `s ↦ superOpQ (A s) α X` and `s ↦ superOpP (A s) α X` on `S` via `det⁻¹ • adjugate`. -/
private lemma continuousOn_superOpQP {S : Set ℝ} {α : ℝ} (hα : 0 < α)
    (A : ℝ → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ))
    (hcont : ∀ X : Matrix n n ℂ, ContinuousOn (fun s => A s X) S)
    (hpsd : ∀ s ∈ S, (vecMat32 (A s)).PosSemidef) :
    (∀ X, ContinuousOn (fun s => superOpQ (A s) α X) S) ∧
    (∀ X, ContinuousOn (fun s => superOpP (A s) α X) S) := by
  have hcont_M : ContinuousOn (fun s => vecMat32 (A s) + (α : ℂ) • (1 : Matrix (n × n) (n × n) ℂ)) S := by
    refine ContinuousOn.add ?_ continuousOn_const
    refine continuousOn_pi.mpr fun p => continuousOn_pi.mpr fun q => ?_
    have hc := hcont (Matrix.single q.1 q.2 (1 : ℂ))
    exact ((continuous_apply p.2).comp (continuous_apply p.1)).comp_continuousOn hc
  have hdet_ne : ∀ s ∈ S, (vecMat32 (A s) + (α : ℂ) • (1 : Matrix (n × n) (n × n) ℂ)).det ≠ 0 := by
    intro s hs
    obtain ⟨_, _, hR, _⟩ := vecMat32_Q_spectral (hpsd s hs) hα
    intro h0
    have hd := congrArg Matrix.det hR
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at hd
    exact zero_ne_one hd
  have hcont_inv : ContinuousOn
      (fun s => (vecMat32 (A s) + (α : ℂ) • (1 : Matrix (n × n) (n × n) ℂ))⁻¹) S := by
    have hdet_cont : ContinuousOn
        (fun s => (vecMat32 (A s) + (α : ℂ) • (1 : Matrix (n × n) (n × n) ℂ)).det) S :=
      continuous_det_32.comp_continuousOn hcont_M
    have hadj_cont : ContinuousOn
        (fun s => (vecMat32 (A s) + (α : ℂ) • (1 : Matrix (n × n) (n × n) ℂ)).adjugate) S := by
      refine continuousOn_pi.mpr fun p => continuousOn_pi.mpr fun q => ?_
      have hc : Continuous (fun M : Matrix (n × n) (n × n) ℂ => M.adjugate p q) := by
        simp only [Matrix.adjugate_apply]
        have hupd : Continuous (fun M : Matrix (n × n) (n × n) ℂ =>
            M.updateRow q (Pi.single p (1 : ℂ))) := by
          refine continuous_pi fun r => continuous_pi fun c => ?_
          by_cases hr : r = q
          · subst hr; simp [Matrix.updateRow_self]; exact continuous_const
          · simp [Matrix.updateRow_ne hr]
            exact (continuous_apply c).comp (continuous_apply r)
        exact continuous_det_32.comp hupd
      exact hc.comp_continuousOn hcont_M
    refine ((hdet_cont.inv₀ hdet_ne).smul hadj_cont).congr fun s hs => ?_
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rfl
  have hQ_cont : ∀ X, ContinuousOn (fun s => superOpQ (A s) α X) S := fun X => by
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    simp only [superOpQ, LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul,
      unvecMat32, LinearMap.coe_mk, AddHom.coe_mk, vecToMat32, Matrix.of_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun q _ => ?_)
    exact (((continuous_apply q).comp (continuous_apply (i, j))).comp_continuousOn hcont_inv).mul
      continuousOn_const
  refine ⟨hQ_cont, fun X => ?_⟩
  simp only [superOpP, LinearMap.sub_apply, LinearMap.id_apply]
  exact continuousOn_const.sub (hQ_cont X)

/-- Functoriality of `liftSuperOp` under identity, composition, addition, scaling, `conjSuperOp`, and `superOpQ`/`superOpP`. -/
private lemma liftSuperOp_id_32 {d q : ℕ} {A Λ : Finset (Site d)} (hA : A ⊆ Λ) :
    liftSuperOp hA (LinearMap.id : SuperOp d q A) = LinearMap.id := by
  ext M i j
  simp only [liftSuperOp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply, Matrix.of_apply]
  have h1 : mergeConfig (fun x : A => i ⟨x.1, hA x.2⟩)
      (fun y : ↥(Λ \ A) => i ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) = i := by
    funext k; simp only [mergeConfig]; split_ifs <;> rfl
  have h2 : mergeConfig (fun x : A => j ⟨x.1, hA x.2⟩)
      (fun y : ↥(Λ \ A) => j ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) = j := by
    funext k; simp only [mergeConfig]; split_ifs <;> rfl
  rw [h1, h2]

private lemma liftSuperOp_comp_32 {d q : ℕ} {A Λ : Finset (Site d)} (hA : A ⊆ Λ)
    (Φ Ψ : SuperOp d q A) :
    liftSuperOp hA (Φ.comp Ψ) = (liftSuperOp hA Φ).comp (liftSuperOp hA Ψ) := by
  ext M i j
  simp only [liftSuperOp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, Matrix.of_apply]
  have hsl : (Matrix.of fun a b : Config d q A =>
      Ψ (Matrix.of fun a' b' => M (mergeConfig a' (fun y => mergeConfig a
            (fun y' => i ⟨y'.1, (Finset.mem_sdiff.mp y'.2).1⟩) ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩))
          (mergeConfig b' (fun y => mergeConfig b
            (fun y' => j ⟨y'.1, (Finset.mem_sdiff.mp y'.2).1⟩) ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)))
        (fun x => mergeConfig a (fun y' => i ⟨y'.1, (Finset.mem_sdiff.mp y'.2).1⟩) ⟨x.1, hA x.2⟩)
        (fun x => mergeConfig b (fun y' => j ⟨y'.1, (Finset.mem_sdiff.mp y'.2).1⟩) ⟨x.1, hA x.2⟩)) =
      Ψ (Matrix.of fun a b => M (mergeConfig a (fun y => i ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩))
          (mergeConfig b (fun y => j ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩))) := by
    ext a b
    simp only [Matrix.of_apply]
    have hc1 : (fun y : ↥(Λ \ A) => mergeConfig a (fun y' => i ⟨y'.1, (Finset.mem_sdiff.mp y'.2).1⟩)
        ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) = fun y => i ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩ := by
      funext y; simp [mergeConfig, (Finset.mem_sdiff.mp y.2).2]
    have hc2 : (fun y : ↥(Λ \ A) => mergeConfig b (fun y' => j ⟨y'.1, (Finset.mem_sdiff.mp y'.2).1⟩)
        ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) = fun y => j ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩ := by
      funext y; simp [mergeConfig, (Finset.mem_sdiff.mp y.2).2]
    have ha : (fun x : A => mergeConfig a (fun y' => i ⟨y'.1, (Finset.mem_sdiff.mp y'.2).1⟩) ⟨x.1, hA x.2⟩) = a := by
      funext x; simp [mergeConfig, x.2]
    have hb : (fun x : A => mergeConfig b (fun y' => j ⟨y'.1, (Finset.mem_sdiff.mp y'.2).1⟩) ⟨x.1, hA x.2⟩) = b := by
      funext x; simp [mergeConfig, x.2]
    rw [hc1, hc2, ha, hb]
  rw [hsl]

private lemma liftSuperOp_add_32 {d q : ℕ} {A Λ : Finset (Site d)} (hA : A ⊆ Λ)
    (Φ Ψ : SuperOp d q A) :
    liftSuperOp hA (Φ + Ψ) = liftSuperOp hA Φ + liftSuperOp hA Ψ := by
  ext M i j; simp [liftSuperOp]

private lemma liftSuperOp_smul_32 {d q : ℕ} {A Λ : Finset (Site d)} (hA : A ⊆ Λ)
    (c : ℂ) (Φ : SuperOp d q A) :
    liftSuperOp hA (c • Φ) = c • liftSuperOp hA Φ := by
  ext M i j; simp [liftSuperOp]

private lemma liftSuperOp_conjSuperOp_32 {d q : ℕ} {A Λ : Finset (Site d)} (hA : A ⊆ Λ)
    (Φ : SuperOp d q A) :
    liftSuperOp hA (conjSuperOp Φ) = conjSuperOp (liftSuperOp hA Φ) := by
  ext M i j
  simp only [liftSuperOp, conjSuperOp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Matrix.conjTranspose_apply]
  apply congrArg star
  refine congrFun (congrFun (congrArg Φ ?_) _) _
  ext a b; simp [Matrix.conjTranspose_apply]

private lemma liftSuperOp_superOpQP_32 {d q : ℕ} {A Λ : Finset (Site d)} (hA : A ⊆ Λ)
    {Φ : SuperOp d q A} {α : ℝ} (hΦ : (vecMat32 Φ).PosSemidef) (hα : 0 < α)
    (hL : (vecMat32 (liftSuperOp hA Φ)).PosSemidef) :
    superOpQ (liftSuperOp hA Φ) α = liftSuperOp hA (superOpQ Φ α) ∧
    superOpP (liftSuperOp hA Φ) α = liftSuperOp hA (superOpP Φ α) := by
  obtain ⟨_, _, hR, _⟩ := vecMat32_Q_spectral hΦ hα
  obtain ⟨_, _, _, hLL⟩ := vecMat32_Q_spectral hL hα
  let SA : SuperOp d q A := Φ + (α : ℂ) • LinearMap.id
  let SΛ : SuperOp d q Λ := liftSuperOp hA Φ + (α : ℂ) • LinearMap.id
  have hcomp_A : SA.comp (superOpQ Φ α) = (α : ℂ) • LinearMap.id := by
    apply vecMat32_injective
    rw [vecMat32_comp, vecMat32_smul, vecMat32_id]
    dsimp only [SA]; rw [vecMat32_add, vecMat32_smul, vecMat32_id]
    unfold superOpQ; rw [vecMat32_smul, vecMat32_unvecMat32, Matrix.mul_smul, hR]
  have hcomp_Λ : (superOpQ (liftSuperOp hA Φ) α).comp SΛ = (α : ℂ) • LinearMap.id := by
    apply vecMat32_injective
    rw [vecMat32_comp, vecMat32_smul, vecMat32_id]
    dsimp only [SΛ]; rw [vecMat32_add, vecMat32_smul, vecMat32_id]
    unfold superOpQ; rw [vecMat32_smul, vecMat32_unvecMat32, Matrix.smul_mul, hLL]
  have hQ_eq : superOpQ (liftSuperOp hA Φ) α = liftSuperOp hA (superOpQ Φ α) := by
    have h1 := congrArg (liftSuperOp hA) hcomp_A
    dsimp only [SA] at h1
    rw [liftSuperOp_comp_32, liftSuperOp_add_32, liftSuperOp_smul_32, liftSuperOp_id_32] at h1
    have h2 : ((superOpQ (liftSuperOp hA Φ) α).comp SΛ).comp (liftSuperOp hA (superOpQ Φ α)) =
        (superOpQ (liftSuperOp hA Φ) α).comp ((α : ℂ) • LinearMap.id) := by
      rw [LinearMap.comp_assoc]; exact congrArg ((superOpQ (liftSuperOp hA Φ) α).comp) h1
    rw [hcomp_Λ] at h2
    ext M i j
    have h3 := congrFun (congrArg DFunLike.coe h2) M
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul] at h3
    have h4 := smul_right_injective _ (Complex.ofReal_ne_zero.mpr hα.ne') h3
    exact (congr_fun (congr_fun h4 i) j).symm
  refine ⟨hQ_eq, ?_⟩
  unfold superOpP
  rw [hQ_eq, liftSuperOp_sub, liftSuperOp_id_32]

end VectorizationAndResolvent

/-! ### Section 3: Symmetrized Local CKG Dirichlet Superoperators `siteDirOp` and `ballDirOp` -/

section LocalDirichletOps

private lemma config_nonempty_32 (d q : ℕ) (Λ : Finset (Site d)) : Nonempty (Config d q Λ) :=
  ⟨fun _ => ⟨0, by positivity⟩⟩

private lemma ckgMuDensity_nonneg_32 (p : ℝ × ℝ) : 0 ≤ ckgMuDensity p := by
  unfold ckgMuDensity
  exact mul_nonneg (ckgGamma_pos p.2).le (inv_pos.mpr (Real.cosh_pos _)).le

private lemma ckgBLin_norm_uniform {d q : ℕ} {Λ : Finset (Site d)} {D : Op d q Λ}
    (hD : D.IsHermitian) {z : Site d} (hz : z ∈ Λ) (u : Fin (4 ^ q)) (v z' : ℝ) :
    superOpHSNorm (ckgBLin D hz u v z') ≤ ckgFilterConst * (1 + Real.exp (z' / 2 + 1 / 4)) := by
  have hu1 : opNorm (onSitePauli hz u) ≤ 1 :=
    opNorm_le_one_of_isUnitaryMat (onSitePauli_isUnitaryMat hz u)
  have hL : opNorm (alphaConj D (Complex.I * (v : ℂ))
      (adFunc D (fun k => ckgFilter ckgFilterConst k z') (onSitePauli hz u))) ≤ ckgFilterConst :=
    le_trans (opNorm_alphaConj_ckgFilter_le hD (onSitePauli hz u) v z')
      (mul_le_of_le_one_right ckgFilterConst_pos.le hu1)
  have hR : opNorm (alphaConj D (Complex.I * (v : ℂ) + (1 / 2 : ℂ))
      (adFunc D (fun k => ckgFilter ckgFilterConst k z') (onSitePauli hz u))) ≤
      ckgFilterConst * Real.exp (z' / 2 + 1 / 4) := by
    rw [alphaConj_half_adFunc_ckgFilter_eq hD (onSitePauli hz u) v z', opNorm_smul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 := le_trans (opNorm_alphaConj_ckgFilter_le hD (onSitePauli hz u) v (z' + 1))
      (mul_le_of_le_one_right ckgFilterConst_pos.le hu1)
    nlinarith [Real.exp_pos (z' / 2 + 1 / 4)]
  refine superOpHSNorm_le_of_bound _
    (mul_nonneg ckgFilterConst_pos.le (by positivity)) fun Y => ?_
  unfold ckgBLin ckgBCoupling
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  calc hsNorm _ ≤ hsNorm (_ * Y) + hsNorm (Y * _) := hsNorm_sub_le _ _
    _ ≤ opNorm _ * hsNorm Y + opNorm _ * hsNorm Y :=
        add_le_add (hsNorm_mul_left_le _ Y) (hsNorm_mul_right_le Y _)
    _ ≤ ckgFilterConst * hsNorm Y + (ckgFilterConst * Real.exp (z' / 2 + 1 / 4)) * hsNorm Y :=
        add_le_add (mul_le_mul_of_nonneg_right hL (hsNorm_nonneg_mat Y))
          (mul_le_mul_of_nonneg_right hR (hsNorm_nonneg_mat Y))
    _ = ckgFilterConst * (1 + Real.exp (z' / 2 + 1 / 4)) * hsNorm Y := by ring

private lemma ckgMu_dom_integrable_32 :
    MeasureTheory.Integrable (fun p : ℝ × ℝ =>
      ckgMuDensity p * (ckgFilterConst * (1 + Real.exp (p.2 / 2 + 1 / 4))) ^ 2) := by
  have hsech : MeasureTheory.Integrable (fun v : ℝ => (Real.cosh (2 * Real.pi * v))⁻¹) := by
    have hIoi : MeasureTheory.IntegrableOn (fun v : ℝ => Real.exp (-2 * Real.pi * v)) (Set.Ioi 0) :=
      integrableOn_exp_mul_Ioi (a := -2 * Real.pi) (by linarith [Real.pi_pos]) 0
    have hpos : MeasureTheory.IntegrableOn (fun v : ℝ => Real.exp (-2 * Real.pi * |v|)) (Set.Ioi 0) :=
      hIoi.congr_fun (fun v hv => by rw [abs_of_pos hv]) measurableSet_Ioi
    have hneg : MeasureTheory.IntegrableOn (fun v : ℝ => Real.exp (-2 * Real.pi * |v|)) (Set.Iic 0) := by
      have hcomp := hpos.comp_neg
      have himg : -Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
        ext v; simp only [Set.mem_neg, Set.mem_Ioi, Set.mem_Iio]; constructor <;> intro h <;> linarith
      rw [himg] at hcomp
      have hIio : MeasureTheory.IntegrableOn (fun v : ℝ => Real.exp (-2 * Real.pi * |v|)) (Set.Iio 0) :=
        hcomp.congr_fun (fun v _ => by simp [abs_neg]) measurableSet_Iio
      have hunion : Set.Iic (0 : ℝ) = Set.Iio 0 ∪ {0} := by
        ext v; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff]
        exact le_iff_lt_or_eq
      rw [hunion]; exact hIio.union (MeasureTheory.integrableOn_singleton (hx := by simp))
    have hexp : MeasureTheory.Integrable (fun v : ℝ => 2 * Real.exp (-2 * Real.pi * |v|)) := by
      have hfull : MeasureTheory.IntegrableOn (fun v : ℝ => Real.exp (-2 * Real.pi * |v|)) Set.univ := by
        rw [show (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 by ext v; simp]; exact hneg.union hpos
      exact (MeasureTheory.integrableOn_univ.mp hfull).const_mul 2
    refine hexp.mono' (Continuous.inv₀ (by fun_prop) (fun v => (Real.cosh_pos _).ne')).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
    have hge : (1 / 2 : ℝ) * Real.exp (2 * Real.pi * |v|) ≤ Real.cosh (2 * Real.pi * v) := by
      rw [Real.cosh_eq]; rcases le_or_gt 0 v with hv | hv
      · rw [abs_of_nonneg hv]; linarith [Real.exp_pos (-(2 * Real.pi * v))]
      · rw [abs_of_neg hv, show 2 * Real.pi * -v = -(2 * Real.pi * v) by ring]
        linarith [Real.exp_pos (2 * Real.pi * v)]
    have h1 := inv_anti₀ (by positivity) hge
    have hrew : ((1 / 2 : ℝ) * Real.exp (2 * Real.pi * |v|))⁻¹ = 2 * Real.exp (-2 * Real.pi * |v|) := by
      rw [mul_inv, inv_div, div_one, ← Real.exp_neg]; congr 2; ring
    rwa [hrew] at h1
  have hz_int : MeasureTheory.Integrable (fun z : ℝ =>
      ckgGamma z * (2 * ckgFilterConst ^ 2 * (1 + Real.exp (z + 1 / 2)))) := by
    have h1 : (fun z : ℝ => ckgGamma z * (2 * ckgFilterConst ^ 2 * (1 + Real.exp (z + 1 / 2)))) =
        fun z => (2 * ckgFilterConst ^ 2) * (Real.exp (-(1 / 2 : ℝ) * (z - (-1)) ^ 2) +
          Real.exp (-(1 / 2 : ℝ) * z ^ 2)) := by
      funext z; unfold ckgGamma
      have he1 : -(z + 1) ^ 2 / 2 = -(1 / 2 : ℝ) * (z - (-1)) ^ 2 := by ring
      have he2 : Real.exp (-(z + 1) ^ 2 / 2) * Real.exp (z + 1 / 2) = Real.exp (-(1 / 2 : ℝ) * z ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [mul_left_comm, mul_add, mul_one, he2, he1]
    rw [h1]
    exact (((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right (-1)).add
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2))).const_mul _
  have hprod := hsech.mul_prod hz_int
  have hmu_cont : Continuous ckgMuDensity := by
    unfold ckgMuDensity ckgGamma
    exact (Real.continuous_exp.comp (by fun_prop)).mul
      (Continuous.inv₀ (Real.continuous_cosh.comp (continuous_const.mul continuous_fst))
        (fun p => (Real.cosh_pos _).ne'))
  have hcont : Continuous (fun p : ℝ × ℝ =>
      ckgMuDensity p * (ckgFilterConst * (1 + Real.exp (p.2 / 2 + 1 / 4))) ^ 2) :=
    hmu_cont.mul ((continuous_const.mul (continuous_const.add (Real.continuous_exp.comp
      ((continuous_snd.div_const 2).add continuous_const)))).pow 2)
  refine hprod.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ckgMuDensity_nonneg_32 p) (sq_nonneg _))]
  dsimp only [ckgMuDensity]
  have hsq : (1 + Real.exp (p.2 / 2 + 1 / 4)) ^ 2 ≤ 2 * (1 + Real.exp (p.2 + 1 / 2)) := by
    have he : Real.exp (p.2 / 2 + 1 / 4) ^ 2 = Real.exp (p.2 + 1 / 2) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    nlinarith [sq_nonneg (1 - Real.exp (p.2 / 2 + 1 / 4)), he]
  have hpos : 0 ≤ (Real.cosh (2 * Real.pi * p.1))⁻¹ * ckgGamma p.2 :=
    mul_nonneg (inv_pos.mpr (Real.cosh_pos _)).le (ckgGamma_pos p.2).le
  have hstep : (ckgFilterConst * (1 + Real.exp (p.2 / 2 + 1 / 4))) ^ 2 ≤
      2 * ckgFilterConst ^ 2 * (1 + Real.exp (p.2 + 1 / 2)) := by
    rw [mul_pow]; nlinarith [sq_nonneg ckgFilterConst, hsq]
  calc ckgGamma p.2 * (Real.cosh (2 * Real.pi * p.1))⁻¹ *
          (ckgFilterConst * (1 + Real.exp (p.2 / 2 + 1 / 4))) ^ 2
      = ((Real.cosh (2 * Real.pi * p.1))⁻¹ * ckgGamma p.2) *
          (ckgFilterConst * (1 + Real.exp (p.2 / 2 + 1 / 4))) ^ 2 := by ring
    _ ≤ ((Real.cosh (2 * Real.pi * p.1))⁻¹ * ckgGamma p.2) *
          (2 * ckgFilterConst ^ 2 * (1 + Real.exp (p.2 + 1 / 2))) :=
        mul_le_mul_of_nonneg_left hstep hpos
    _ = (Real.cosh (2 * Real.pi * p.1))⁻¹ *
          (ckgGamma p.2 * (2 * ckgFilterConst ^ 2 * (1 + Real.exp (p.2 + 1 / 2)))) := by ring

private lemma continuous_conjTranspose_32 {α m : Type*} [TopologicalSpace α]
    [Fintype m] [DecidableEq m] {f : α → Matrix m m ℂ} (hf : Continuous f) :
    Continuous (fun x => (f x)ᴴ) := by
  let adj : Matrix m m ℂ →ₗ[ℝ] Matrix m m ℂ :=
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r M => by
        ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul] }
  exact adj.continuous_of_finiteDimensional.comp hf

private lemma continuous_lrSub_vecMat32 {α m : Type*} [TopologicalSpace α]
    [Fintype m] [DecidableEq m] {L R : α → Matrix m m ℂ}
    (hL : Continuous L) (hR : Continuous R) :
    Continuous (fun x => vecMat32
      ({ toFun := fun Y => L x * Y - Y * R x
         map_add' := fun a b => by ext i j; simp [Matrix.mul_add, Matrix.add_mul]; ring
         map_smul' := fun c a => by ext i j; simp; ring } : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ)) := by
  let φ : (Matrix m m ℂ × Matrix m m ℂ) →ₗ[ℂ] Matrix (m × m) (m × m) ℂ :=
    { toFun := fun p => vecMat32
        { toFun := fun Y => p.1 * Y - Y * p.2
          map_add' := fun a b => by ext i j; simp [Matrix.mul_add, Matrix.add_mul]; ring
          map_smul' := fun c a => by ext i j; simp; ring }
      map_add' := fun p₁ p₂ => by
        ext a b; simp [vecMat32, Matrix.add_mul, Matrix.mul_add]; ring
      map_smul' := fun c p => by
        ext a b; simp [vecMat32, Matrix.smul_mul, Matrix.mul_smul]; ring }
  exact φ.continuous_of_finiteDimensional.comp (hL.prodMk hR)

set_option maxHeartbeats 400000 in
private lemma continuous_ckgBLin_p {d q : ℕ} {Λ : Finset (Site d)} {D : Op d q Λ}
    (hD : D.IsHermitian) {z : Site d} (hz : z ∈ Λ) (u : Fin (4 ^ q)) :
    Continuous (fun p : ℝ × ℝ => vecMat32 (ckgBLin D hz u p.1 p.2)) := by
  let L : ℝ × ℝ → Op d q Λ := fun p => alphaConj D (Complex.I * (p.1 : ℂ))
      (adFunc D (fun k => ckgFilter ckgFilterConst k p.2) (onSitePauli hz u))
  let R : ℝ × ℝ → Op d q Λ := fun p => alphaConj D (Complex.I * (p.1 : ℂ) + (1 / 2 : ℂ))
      (adFunc D (fun k => ckgFilter ckgFilterConst k p.2) (onSitePauli hz u))
  have hL : Continuous L := by
    have h1 : Continuous (fun p : ℝ × ℝ => matExp ((Complex.I * (p.1 : ℂ)) • D)) :=
      (continuous_matExp_32 (n := Config d q Λ)).comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).smul continuous_const)
    have h2 : Continuous (fun p : ℝ × ℝ => matExp ((-(Complex.I * (p.1 : ℂ))) • D)) :=
      (continuous_matExp_32 (n := Config d q Λ)).comp
        (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).neg).smul continuous_const)
    have hJ : Continuous (fun p : ℝ × ℝ =>
        adFunc D (fun k => ckgFilter ckgFilterConst k p.2) (onSitePauli hz u)) := by
      unfold adFunc; simp only [hD, ↓reduceDIte]
      have hM : Continuous (fun p : ℝ × ℝ => Matrix.of fun i j : Config d q Λ =>
          (ckgFilter ckgFilterConst (hD.eigenvalues i - hD.eigenvalues j) p.2 : ℂ) *
          ((hD.eigenvectorUnitary : Op d q Λ)ᴴ * onSitePauli hz u * (hD.eigenvectorUnitary : Op d q Λ)) i j) :=
        continuous_matrix fun i j => by
          unfold ckgFilter
          exact (Complex.continuous_ofReal.comp
            (continuous_const.mul (Real.continuous_exp.comp
              ((((continuous_snd.sub continuous_const).pow 2).neg).div_const 4)))).mul continuous_const
      exact (continuous_const.mul hM).mul continuous_const
    unfold L alphaConj; exact (h1.mul hJ).mul h2
  have hR : Continuous R := by
    have heq : R = fun p => (Real.exp (p.2 / 2 + 1 / 4) : ℂ) • L (p.1, p.2 + 1) :=
      funext fun p => alphaConj_half_adFunc_ckgFilter_eq hD (onSitePauli hz u) p.1 p.2
    rw [heq]
    have hshift : Continuous (fun p : ℝ × ℝ => (p.1, p.2 + 1)) :=
      continuous_fst.prodMk (continuous_snd.add continuous_const)
    have hsc : Continuous (fun p : ℝ × ℝ => (Real.exp (p.2 / 2 + 1 / 4) : ℂ)) :=
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        ((continuous_snd.div_const 2).add (continuous_const : Continuous (fun _ : ℝ × ℝ => (1 / 4 : ℝ)))))
    exact hsc.smul (hL.comp hshift)
  exact (continuous_lrSub_vecMat32 hL hR).congr fun _ => rfl

private lemma siteDirMat_integrable {d q : ℕ} {Λ : Finset (Site d)} {D : Op d q Λ}
    (hD : D.IsHermitian) {z : Site d} (hz : z ∈ Λ) (u : Fin (4 ^ q)) :
    MeasureTheory.Integrable (fun p : ℝ × ℝ =>
      (ckgMuDensity p : ℂ) •
        ((vecMat32 (ckgBLin D hz u p.1 p.2))ᴴ * vecMat32 (ckgBLin D hz u p.1 p.2))) := by
  haveI : Nonempty (Config d q Λ) := config_nonempty_32 d q Λ
  have hcont : Continuous (fun p : ℝ × ℝ =>
      (ckgMuDensity p : ℂ) •
        ((vecMat32 (ckgBLin D hz u p.1 p.2))ᴴ * vecMat32 (ckgBLin D hz u p.1 p.2))) := by
    have hmu : Continuous (fun p : ℝ × ℝ => (ckgMuDensity p : ℂ)) :=
      Complex.continuous_ofReal.comp (by
        unfold ckgMuDensity ckgGamma
        exact (Real.continuous_exp.comp (by fun_prop)).mul
          (Continuous.inv₀ (Real.continuous_cosh.comp (continuous_const.mul continuous_fst))
            (fun p => (Real.cosh_pos _).ne')))
    have hB := continuous_ckgBLin_p hD hz u
    have hBh := continuous_conjTranspose_32 hB
    exact hmu.smul (hBh.mul hB)
  refine ckgMu_dom_integrable_32.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ckgMuDensity_nonneg_32 p)]
  apply mul_le_mul_of_nonneg_left _ (ckgMuDensity_nonneg_32 p)
  have hmul : ‖(vecMat32 (ckgBLin D hz u p.1 p.2))ᴴ * vecMat32 (ckgBLin D hz u p.1 p.2)‖ ≤
      (superOpHSNorm (ckgBLin D hz u p.1 p.2)) ^ 2 := by
    calc opNorm ((vecMat32 (ckgBLin D hz u p.1 p.2))ᴴ * vecMat32 (ckgBLin D hz u p.1 p.2))
        ≤ opNorm (vecMat32 (ckgBLin D hz u p.1 p.2))ᴴ * opNorm (vecMat32 (ckgBLin D hz u p.1 p.2)) :=
          opNorm_mul_le _ _
      _ = (superOpHSNorm (ckgBLin D hz u p.1 p.2)) ^ 2 := by
          rw [opNorm_conjTranspose, ← superOpHSNorm_eq_opNorm_vecMat32, sq]
  exact le_trans hmul (pow_le_pow_left₀ (superOpHSNorm_nonneg _) (ckgBLin_norm_uniform hD hz u p.1 p.2) 2)

/-- Raw integrated site Dirichlet matrix and symmetrized local Dirichlet superoperators. -/
private noncomputable def siteDirMatRaw {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ)
    {z : Site d} (hz : z ∈ Λ) :
    Matrix (Config d q Λ × Config d q Λ) (Config d q Λ × Config d q Λ) ℂ :=
  ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
    ∫ p : ℝ × ℝ, (ckgMuDensity p : ℂ) •
      ((vecMat32 (ckgBLin D hz u p.1 p.2))ᴴ * vecMat32 (ckgBLin D hz u p.1 p.2))

private noncomputable def siteDirOpRaw {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ)
    {z : Site d} (hz : z ∈ Λ) : SuperOp d q Λ :=
  unvecMat32 (siteDirMatRaw D hz)

private noncomputable def siteDirOp {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ)
    {z : Site d} (hz : z ∈ Λ) : SuperOp d q Λ :=
  (((1 / 2 : ℝ) : ℂ)) • (siteDirOpRaw D hz + conjSuperOp (siteDirOpRaw D hz))

private noncomputable def ballDirOp {d q : ℕ} {Λ B : Finset (Site d)}
    (D : Op d q Λ) (hB : B ⊆ Λ) : SuperOp d q Λ :=
  ∑ z ∈ B.attach, siteDirOp D (hB z.2)

private lemma siteDirOpRaw_props {d q : ℕ} {Λ : Finset (Site d)} {D : Op d q Λ}
    (hD : D.IsHermitian) {z : Site d} (hz : z ∈ Λ) :
    (∀ X Y : Op d q Λ, hsInner (siteDirOpRaw D hz X) Y = hsInner X (siteDirOpRaw D hz Y)) ∧
    (∀ Y : Op d q Λ, Complex.re (hsInner Y (siteDirOpRaw D hz Y)) = ckgDirichletSite D hz Y) ∧
    siteDirOpRaw D hz (gibbsPurif D) = 0 := by
  haveI : Nonempty (Config d q Λ) := config_nonempty_32 d q Λ
  have hvec : vecMat32 (siteDirOpRaw D hz) = siteDirMatRaw D hz := vecMat32_unvecMat32 _
  have hH : (siteDirMatRaw D hz).IsHermitian := by
    change (siteDirMatRaw D hz)ᴴ = siteDirMatRaw D hz
    unfold siteDirMatRaw
    rw [Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl; intro u _
    ext a b
    let evalAB : Matrix (Config d q Λ × Config d q Λ) (Config d q Λ × Config d q Λ) ℂ →L[ℂ] ℂ :=
      ({ toFun := fun M => M a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } : _ →ₗ[ℂ] ℂ).toContinuousLinearMap
    let evalBA : Matrix (Config d q Λ × Config d q Λ) (Config d q Λ × Config d q Λ) ℂ →L[ℂ] ℂ :=
      ({ toFun := fun M => M b a, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } : _ →ₗ[ℂ] ℂ).toContinuousLinearMap
    have hint := siteDirMat_integrable hD hz u
    change star (evalBA (∫ p : ℝ × ℝ, _)) = evalAB (∫ p : ℝ × ℝ, _)
    rw [← evalBA.integral_comp_comm hint, ← evalAB.integral_comp_comm hint,
      Complex.star_def, ← integral_conj]
    congr 1; funext p
    have hMh : ((ckgMuDensity p : ℂ) •
        ((vecMat32 (ckgBLin D hz u p.1 p.2))ᴴ * vecMat32 (ckgBLin D hz u p.1 p.2)))ᴴ =
        (ckgMuDensity p : ℂ) •
        ((vecMat32 (ckgBLin D hz u p.1 p.2))ᴴ * vecMat32 (ckgBLin D hz u p.1 p.2)) := by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    exact congr_fun (congr_fun hMh a) b
  have hselfAdj : ∀ X Y : Op d q Λ, hsInner (siteDirOpRaw D hz X) Y = hsInner X (siteDirOpRaw D hz Y) :=
    (vecMat32_isHermitian_iff _).mp (hvec ▸ hH)
  have hquad : ∀ Y : Op d q Λ, Complex.re (hsInner Y (siteDirOpRaw D hz Y)) = ckgDirichletSite D hz Y := by
    intro Y
    rw [hsInner_vecMat32, hvec]
    unfold siteDirMatRaw ckgDirichletSite
    let qCLM : Matrix (Config d q Λ × Config d q Λ) (Config d q Λ × Config d q Λ) ℂ →L[ℝ] ℝ :=
      ({ toFun := fun M => Complex.re (star (matToVec32 Y).ofLp ⬝ᵥ M *ᵥ (matToVec32 Y).ofLp)
         map_add' := fun A B => by
           rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
         map_smul' := fun r A => by
           have hr : r • A = (r : ℂ) • A := rfl
           rw [hr, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
             Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
           simp } :
        _ →ₗ[ℝ] ℝ).toContinuousLinearMap
    change qCLM (∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0), _) = _
    rw [map_sum]
    apply Finset.sum_congr rfl; intro u _
    rw [← qCLM.integral_comp_comm (siteDirMat_integrable hD hz u)]
    congr 1; funext p
    change Complex.re (star (matToVec32 Y).ofLp ⬝ᵥ
      ((ckgMuDensity p : ℂ) • ((vecMat32 (ckgBLin D hz u p.1 p.2))ᴴ *
        vecMat32 (ckgBLin D hz u p.1 p.2))) *ᵥ (matToVec32 Y).ofLp) = _
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    set Bv := vecMat32 (ckgBLin D hz u p.1 p.2) *ᵥ (matToVec32 Y).ofLp
    have h1 : star (matToVec32 Y).ofLp ⬝ᵥ
        ((vecMat32 (ckgBLin D hz u p.1 p.2))ᴴ * vecMat32 (ckgBLin D hz u p.1 p.2)) *ᵥ (matToVec32 Y).ofLp =
        star Bv ⬝ᵥ Bv := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      congr 1; dsimp only [Bv]; rw [Matrix.star_mulVec]
    rw [h1]
    have hBv : Bv = (matToVec32 (ckgB D hz u p.1 p.2 Y)).ofLp := by
      dsimp only [Bv, ckgB]
      have h := congrArg WithLp.ofLp (toEuclideanLin_vecMat32 (ckgBLin D hz u p.1 p.2) Y)
      exact h
    rw [hBv, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_matToVec32, hsNorm_sq]
    rfl
  have hkill : siteDirOpRaw D hz (gibbsPurif D) = 0 := by
    apply hsNorm_eq_zero_iff_mat.mp
    rw [← norm_matToVec32, norm_eq_zero]
    have hvec_apply : (matToVec32 (siteDirOpRaw D hz (gibbsPurif D))).ofLp =
        siteDirMatRaw D hz *ᵥ (matToVec32 (gibbsPurif D)).ofLp := by
      rw [← hvec]
      exact (congrArg WithLp.ofLp (toEuclideanLin_vecMat32 (siteDirOpRaw D hz) (gibbsPurif D))).symm
    ext a
    change (matToVec32 (siteDirOpRaw D hz (gibbsPurif D))).ofLp a = 0
    rw [hvec_apply]
    unfold siteDirMatRaw
    let mvCLM : Matrix (Config d q Λ × Config d q Λ) (Config d q Λ × Config d q Λ) ℂ →L[ℂ] ℂ :=
      ({ toFun := fun M => (M *ᵥ (matToVec32 (gibbsPurif D)).ofLp) a
         map_add' := fun A B => by rw [Matrix.add_mulVec]; rfl
         map_smul' := fun c A => by rw [Matrix.smul_mulVec]; rfl } : _ →ₗ[ℂ] ℂ).toContinuousLinearMap
    change mvCLM (∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0), _) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero; intro u _
    rw [← mvCLM.integral_comp_comm (siteDirMat_integrable hD hz u)]
    have hpt0 : ∀ p : ℝ × ℝ,
        mvCLM ((ckgMuDensity p : ℂ) •
          ((vecMat32 (ckgBLin D hz u p.1 p.2))ᴴ * vecMat32 (ckgBLin D hz u p.1 p.2))) = 0 := by
      intro p
      change (((ckgMuDensity p : ℂ) • ((vecMat32 (ckgBLin D hz u p.1 p.2))ᴴ *
        vecMat32 (ckgBLin D hz u p.1 p.2))) *ᵥ (matToVec32 (gibbsPurif D)).ofLp) a = 0
      rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
      have hB0 : vecMat32 (ckgBLin D hz u p.1 p.2) *ᵥ (matToVec32 (gibbsPurif D)).ofLp = 0 := by
        have h1 := congrArg WithLp.ofLp (toEuclideanLin_vecMat32 (ckgBLin D hz u p.1 p.2) (gibbsPurif D))
        have h2 : ckgBLin D hz u p.1 p.2 (gibbsPurif D) = 0 :=
          (proof_core_sitewise_ckg_stationarity_and_detailed_balance D (onSitePauli hz u)
            hD (onSitePauli_isHermitian hz u)).2.2.2 p.1 p.2
        change ((Matrix.toEuclideanLin (vecMat32 (ckgBLin D hz u p.1 p.2))) (matToVec32 (gibbsPurif D))).ofLp = 0
        rw [h1, h2]; rfl
      rw [hB0, Matrix.mulVec_zero, smul_zero]; rfl
    simp_rw [hpt0]; exact MeasureTheory.integral_zero _ _
  exact ⟨hselfAdj, hquad, hkill⟩

private lemma siteDirOp_props {d q : ℕ} {Λ : Finset (Site d)} {D : Op d q Λ}
    (hD : D.IsHermitian) {z : Site d} (hz : z ∈ Λ) :
    (vecMat32 (siteDirOp D hz)).PosSemidef ∧
    PreservesHermitian (siteDirOp D hz) ∧
    (∀ Y : Op d q Λ, Complex.re (hsInner Y (siteDirOp D hz Y)) =
      (1 / 2 : ℝ) * (ckgDirichletSite D hz Y + ckgDirichletSite D hz Yᴴ)) ∧
    siteDirOp D hz (gibbsPurif D) = 0 := by
  obtain ⟨hsa, hq, hk⟩ := siteDirOpRaw_props hD hz
  have hquad : ∀ Y : Op d q Λ, Complex.re (hsInner Y (siteDirOp D hz Y)) =
      (1 / 2 : ℝ) * (ckgDirichletSite D hz Y + ckgDirichletSite D hz Yᴴ) := by
    intro Y
    unfold siteDirOp
    simp only [LinearMap.smul_apply, LinearMap.add_apply, hsInner, Matrix.mul_smul, Matrix.mul_add,
      Matrix.trace_smul, Matrix.trace_add, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re]
    change (1 / 2 : ℝ) * (Complex.re (hsInner Y (siteDirOpRaw D hz Y)) +
      Complex.re (hsInner Y (conjSuperOp (siteDirOpRaw D hz) Y))) = _
    rw [hq Y, conjSuperOp_hsInner_self, hq Yᴴ]
  have hsym : ∀ X Y : Op d q Λ, hsInner (siteDirOp D hz X) Y = hsInner X (siteDirOp D hz Y) := by
    intro X Y
    unfold siteDirOp
    simp only [LinearMap.smul_apply, LinearMap.add_apply]
    have h1 : hsInner ((((1 / 2 : ℝ) : ℂ)) • (siteDirOpRaw D hz X + conjSuperOp (siteDirOpRaw D hz) X)) Y =
        (((1 / 2 : ℝ) : ℂ)) * (hsInner (siteDirOpRaw D hz X) Y + hsInner (conjSuperOp (siteDirOpRaw D hz) X) Y) := by
      unfold hsInner
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]
    have h2 : hsInner X ((((1 / 2 : ℝ) : ℂ)) • (siteDirOpRaw D hz Y + conjSuperOp (siteDirOpRaw D hz) Y)) =
        (((1 / 2 : ℝ) : ℂ)) * (hsInner X (siteDirOpRaw D hz Y) + hsInner X (conjSuperOp (siteDirOpRaw D hz) Y)) := by
      unfold hsInner
      rw [Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]
    rw [h1, h2, hsa X Y, conjSuperOp_selfAdj hsa X Y]
  have hnn : ∀ Y : Op d q Λ, 0 ≤ Complex.re (hsInner Y (siteDirOp D hz Y)) := fun Y => by
    rw [hquad Y]
    have hd_nn : ∀ W : Op d q Λ, 0 ≤ ckgDirichletSite D hz W := fun W =>
      Finset.sum_nonneg fun u _ => MeasureTheory.integral_nonneg fun p =>
        mul_nonneg (ckgMuDensity_nonneg_32 p) (sq_nonneg _)
    linarith [hd_nn Y, hd_nn Yᴴ]
  have hkill : siteDirOp D hz (gibbsPurif D) = 0 := by
    unfold siteDirOp
    simp only [LinearMap.smul_apply, LinearMap.add_apply, hk, zero_add]
    have hΩh : (gibbsPurif D)ᴴ = gibbsPurif D := by
      haveI : Nonempty (Config d q Λ) := config_nonempty_32 d q Λ
      unfold gibbsPurif
      exact (cfc_isHermitian_poly (gibbsState_isState hD).1.isHermitian Real.sqrt).eq
    change (((1 / 2 : ℝ) : ℂ)) • (siteDirOpRaw D hz (gibbsPurif D)ᴴ)ᴴ = 0
    rw [hΩh, hk, Matrix.conjTranspose_zero, smul_zero]
  exact ⟨(vecMat32_posSemidef_iff _).mpr ⟨hsym, hnn⟩, preservesHermitian_symm _, hquad, hkill⟩

private lemma ballDirOp_props {d q : ℕ} {Λ B : Finset (Site d)} {D : Op d q Λ}
    (hD : D.IsHermitian) (hB : B ⊆ Λ) :
    (vecMat32 (ballDirOp D hB)).PosSemidef ∧
    PreservesHermitian (ballDirOp D hB) ∧
    (∀ Y : Op d q Λ, Complex.re (hsInner Y (ballDirOp D hB Y)) =
      (1 / 2 : ℝ) * (ckgDirichletOn hB D Y + ckgDirichletOn hB D Yᴴ)) ∧
    ballDirOp D hB (gibbsPurif D) = 0 := by
  have hquad : ∀ Y : Op d q Λ, Complex.re (hsInner Y (ballDirOp D hB Y)) =
      (1 / 2 : ℝ) * (ckgDirichletOn hB D Y + ckgDirichletOn hB D Yᴴ) := by
    intro Y
    unfold ballDirOp ckgDirichletOn
    simp only [LinearMap.sum_apply, hsInner, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    have hterm : ∀ z ∈ B.attach,
        Complex.re (Yᴴ * siteDirOp D (hB z.2) Y).trace =
          (1 / 2 : ℝ) * (ckgDirichletSite D (hB z.2) Y + ckgDirichletSite D (hB z.2) Yᴴ) :=
      fun z _ => (siteDirOp_props hD (hB z.2)).2.2.1 Y
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hsym : ∀ X Y : Op d q Λ, hsInner (ballDirOp D hB X) Y = hsInner X (ballDirOp D hB Y) := by
    intro X Y
    unfold ballDirOp
    simp only [LinearMap.sum_apply, hsInner, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.trace_sum]
    apply Finset.sum_congr rfl; intro z _
    exact ((vecMat32_posSemidef_iff _).mp (siteDirOp_props hD (hB z.2)).1).1 X Y
  have hnn : ∀ Y : Op d q Λ, 0 ≤ Complex.re (hsInner Y (ballDirOp D hB Y)) := fun Y => by
    rw [hquad Y]
    have hd_nn : ∀ W : Op d q Λ, 0 ≤ ckgDirichletOn hB D W := fun W =>
      Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun u _ =>
        MeasureTheory.integral_nonneg fun p => mul_nonneg (ckgMuDensity_nonneg_32 p) (sq_nonneg _)
    linarith [hd_nn Y, hd_nn Yᴴ]
  have hH : PreservesHermitian (ballDirOp D hB) := fun X => by
    unfold ballDirOp
    simp only [LinearMap.sum_apply, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun z _ => (siteDirOp_props hD (hB z.2)).2.1 X
  have hk : ballDirOp D hB (gibbsPurif D) = 0 := by
    unfold ballDirOp
    simp only [LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun z _ => (siteDirOp_props hD (hB z.2)).2.2.2
  exact ⟨(vecMat32_posSemidef_iff _).mpr ⟨hsym, hnn⟩, hH, hquad, hk⟩

private lemma ballDirOp_mono {d q : ℕ} {Λ B₁ B₂ : Finset (Site d)} {D : Op d q Λ}
    (hD : D.IsHermitian) (hB₁ : B₁ ⊆ Λ) (hB₂ : B₂ ⊆ Λ) (hsub : B₁ ⊆ B₂) (Y : Op d q Λ) :
    Complex.re (hsInner Y (ballDirOp D hB₁ Y)) ≤ Complex.re (hsInner Y (ballDirOp D hB₂ Y)) := by
  rw [(ballDirOp_props hD hB₁).2.2.1 Y, (ballDirOp_props hD hB₂).2.2.1 Y]
  have hdir : ∀ W : Op d q Λ, ckgDirichletOn hB₁ D W ≤ ckgDirichletOn hB₂ D W := fun W => by
    unfold ckgDirichletOn
    let f : Site d → ℝ := fun z => if hz : z ∈ Λ then ckgDirichletSite D hz W else 0
    have h1 : ∀ (B : Finset (Site d)) (hB : B ⊆ Λ),
        ∑ z ∈ B.attach, ckgDirichletSite D (hB z.2) W = ∑ z ∈ B, f z := fun B hB => by
      rw [← Finset.sum_attach (s := B) (f := f)]
      apply Finset.sum_congr rfl; intro z _
      simp only [f, hB z.2, ↓reduceDIte]
    rw [h1 B₁ hB₁, h1 B₂ hB₂]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => by
      dsimp only [f]; split_ifs
      · exact Finset.sum_nonneg fun u _ => MeasureTheory.integral_nonneg fun p =>
          mul_nonneg (ckgMuDensity_nonneg_32 p) (sq_nonneg _)
      · exact le_rfl
  linarith [hdir Y, hdir Yᴴ]

/-- Continuity of `s ↦ siteDirOp (D₀ + s • V) hz X` and `s ↦ ballDirOp (D₀ + s • V) hB X` on `ℝ`. -/
private lemma continuous_siteDirOp_affine {d q : ℕ} {Λ : Finset (Site d)}
    {D₀ V : Op d q Λ} (hD₀ : D₀.IsHermitian) (hV : V.IsHermitian)
    {z : Site d} (hz : z ∈ Λ) (X : Op d q Λ) :
    Continuous (fun s : ℝ => siteDirOp (D₀ + (s : ℂ) • V) hz X) := by
  haveI : Nonempty (Config d q Λ) := config_nonempty_32 d q Λ
  have hDs : ∀ s : ℝ, (D₀ + (s : ℂ) • V).IsHermitian := fun s => by
    have hsV : ((s : ℂ) • V).IsHermitian := by
      change ((s : ℂ) • V)ᴴ = _; rw [Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal, hV.eq]
    exact hD₀.add hsV
  have hcont_L : ∀ (u : Fin (4 ^ q)) (v z' : ℝ),
      Continuous (fun s : ℝ => alphaConj (D₀ + (s : ℂ) • V) (Complex.I * (v : ℂ))
        (adFunc (D₀ + (s : ℂ) • V) (fun k => ckgFilter ckgFilterConst k z') (onSitePauli hz u))) := by
    intro u v z'
    have heq : (fun s : ℝ => alphaConj (D₀ + (s : ℂ) • V) (Complex.I * (v : ℂ))
        (adFunc (D₀ + (s : ℂ) • V) (fun k => ckgFilter ckgFilterConst k z') (onSitePauli hz u))) =
        fun s : ℝ => ((ckgFilterConst / Real.sqrt Real.pi : ℝ) : ℂ) •
          ∫ t : ℝ, (Complex.exp (-((t : ℂ) ^ 2) - Complex.I * (z' : ℂ) * (t : ℂ))) •
            alphaConj (D₀ + (s : ℂ) • V) (Complex.I * ((t + v : ℝ) : ℂ)) (onSitePauli hz u) :=
      funext fun s => alphaConj_adFunc_ckgFilter_eq_integral (hDs s) (onSitePauli hz u) v z'
    rw [heq]
    refine (continuous_const : Continuous (fun _ : ℝ => ((ckgFilterConst / Real.sqrt Real.pi : ℝ) : ℂ))).smul ?_
    have hdom : MeasureTheory.Integrable (fun t : ℝ => Real.exp (-(t ^ 2)) * opNorm (onSitePauli hz u)) := by
      simpa using (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).mul_const _
    refine MeasureTheory.continuous_of_dominated (bound := fun t => Real.exp (-(t ^ 2)) * opNorm (onSitePauli hz u))
      ?_ ?_ hdom ?_
    · intro s; exact (ckgFilter_integrable_time (hDs s) (onSitePauli hz u) v z').aestronglyMeasurable
    · intro s; filter_upwards with t
      rw [norm_smul, Complex.norm_exp]
      have hre : (-((t : ℂ) ^ 2) - Complex.I * (z' : ℂ) * (t : ℂ)).re = -(t ^ 2) := by
        simp [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, sq]
      rw [hre]
      exact mul_le_mul_of_nonneg_left (opNorm_alphaConj_imag_le (hDs s) (t + v) _) (Real.exp_pos _).le
    · filter_upwards with t
      have hbase : Continuous (fun s : ℝ => D₀ + (s : ℂ) • V) :=
        continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
      unfold alphaConj
      exact (continuous_const : Continuous (fun _ : ℝ => Complex.exp (-((t : ℂ) ^ 2) - Complex.I * (z' : ℂ) * (t : ℂ)))).smul
        ((((continuous_matExp_32 (n := Config d q Λ)).comp
          ((continuous_const : Continuous (fun _ : ℝ => Complex.I * ((t + v : ℝ) : ℂ))).smul hbase)).mul
          continuous_const).mul
          ((continuous_matExp_32 (n := Config d q Λ)).comp
            ((continuous_const : Continuous (fun _ : ℝ => -(Complex.I * ((t + v : ℝ) : ℂ)))).smul hbase)))
  have hcont_mat : Continuous (fun s : ℝ => siteDirMatRaw (D₀ + (s : ℂ) • V) hz) := by
    unfold siteDirMatRaw
    refine continuous_finsetSum _ fun u _ => ?_
    refine MeasureTheory.continuous_of_dominated
      (bound := fun p : ℝ × ℝ => ckgMuDensity p * (ckgFilterConst * (1 + Real.exp (p.2 / 2 + 1 / 4))) ^ 2)
      ?_ ?_ ckgMu_dom_integrable_32 ?_
    · intro s; exact (siteDirMat_integrable (hDs s) hz u).aestronglyMeasurable
    · intro s; filter_upwards with p
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ckgMuDensity_nonneg_32 p)]
      apply mul_le_mul_of_nonneg_left _ (ckgMuDensity_nonneg_32 p)
      calc opNorm ((vecMat32 (ckgBLin (D₀ + (s : ℂ) • V) hz u p.1 p.2))ᴴ *
              vecMat32 (ckgBLin (D₀ + (s : ℂ) • V) hz u p.1 p.2))
          ≤ opNorm (vecMat32 (ckgBLin (D₀ + (s : ℂ) • V) hz u p.1 p.2))ᴴ *
            opNorm (vecMat32 (ckgBLin (D₀ + (s : ℂ) • V) hz u p.1 p.2)) := opNorm_mul_le _ _
        _ = (superOpHSNorm (ckgBLin (D₀ + (s : ℂ) • V) hz u p.1 p.2)) ^ 2 := by
            rw [opNorm_conjTranspose, ← superOpHSNorm_eq_opNorm_vecMat32, sq]
        _ ≤ (ckgFilterConst * (1 + Real.exp (p.2 / 2 + 1 / 4))) ^ 2 :=
            pow_le_pow_left₀ (superOpHSNorm_nonneg _) (ckgBLin_norm_uniform (hDs s) hz u p.1 p.2) 2
    · filter_upwards with p
      have hB : Continuous (fun s : ℝ => vecMat32 (ckgBLin (D₀ + (s : ℂ) • V) hz u p.1 p.2)) := by
        have hR : Continuous (fun s : ℝ => alphaConj (D₀ + (s : ℂ) • V) (Complex.I * (p.1 : ℂ) + (1 / 2 : ℂ))
            (adFunc (D₀ + (s : ℂ) • V) (fun k => ckgFilter ckgFilterConst k p.2) (onSitePauli hz u))) := by
          have heq : (fun s : ℝ => alphaConj (D₀ + (s : ℂ) • V) (Complex.I * (p.1 : ℂ) + (1 / 2 : ℂ))
              (adFunc (D₀ + (s : ℂ) • V) (fun k => ckgFilter ckgFilterConst k p.2) (onSitePauli hz u))) =
              fun s : ℝ => (Real.exp (p.2 / 2 + 1 / 4) : ℂ) •
                alphaConj (D₀ + (s : ℂ) • V) (Complex.I * (p.1 : ℂ))
                  (adFunc (D₀ + (s : ℂ) • V) (fun k => ckgFilter ckgFilterConst k (p.2 + 1)) (onSitePauli hz u)) :=
            funext fun s => alphaConj_half_adFunc_ckgFilter_eq (hDs s) (onSitePauli hz u) p.1 p.2
          rw [heq]; exact (continuous_const : Continuous (fun _ : ℝ => (Real.exp (p.2 / 2 + 1 / 4) : ℂ))).smul (hcont_L u p.1 (p.2 + 1))
        exact continuous_lrSub_vecMat32 (hcont_L u p.1 p.2) hR
      have hBh := continuous_conjTranspose_32 hB
      exact (continuous_const : Continuous (fun _ : ℝ => (ckgMuDensity p : ℂ))).smul (hBh.mul hB)
  have hraw : ∀ Y : Op d q Λ, Continuous (fun s : ℝ => siteDirOpRaw (D₀ + (s : ℂ) • V) hz Y) := fun Y => by
    let evY : Matrix (Config d q Λ × Config d q Λ) (Config d q Λ × Config d q Λ) ℂ →ₗ[ℂ] Op d q Λ :=
      { toFun := fun M => unvecMat32 M Y
        map_add' := fun M₁ M₂ => by
          have h1 : unvecMat32 (M₁ + M₂) = unvecMat32 M₁ + unvecMat32 M₂ :=
            vecMat32_injective (by rw [vecMat32_add, vecMat32_unvecMat32, vecMat32_unvecMat32, vecMat32_unvecMat32])
          rw [h1]; rfl
        map_smul' := fun c M => by
          have h1 : unvecMat32 (c • M) = c • unvecMat32 M :=
            vecMat32_injective (by rw [vecMat32_smul, vecMat32_unvecMat32, vecMat32_unvecMat32])
          rw [h1]; rfl }
    exact evY.continuous_of_finiteDimensional.comp hcont_mat
  unfold siteDirOp
  have hconj : Continuous (fun s : ℝ => conjSuperOp (siteDirOpRaw (D₀ + (s : ℂ) • V) hz) X) :=
    continuous_conjTranspose_32 (hraw Xᴴ)
  exact (continuous_const : Continuous (fun _ : ℝ => ((1 / 2 : ℝ) : ℂ))).smul ((hraw X).add hconj)

private lemma continuous_ballDirOp_affine {d q : ℕ} {Λ B : Finset (Site d)} (hB : B ⊆ Λ)
    {D₀ V : Op d q Λ} (hD₀ : D₀.IsHermitian) (hV : V.IsHermitian) (X : Op d q Λ) :
    Continuous (fun s : ℝ => ballDirOp (D₀ + (s : ℂ) • V) hB X) := by
  unfold ballDirOp
  simp only [LinearMap.sum_apply]
  exact continuous_finsetSum _ fun z _ => continuous_siteDirOp_affine hD₀ hV (hB z.2) X

/-- Functoriality of `ckgBLin`, `siteDirOp`, and `ballDirOp` under `embedOp` / `liftSuperOp`. -/
private lemma liftSuperOp_adj_32 {d q : ℕ} {R Λ : Finset (Site d)} (hR : R ⊆ Λ)
    (Φ Ψ : SuperOp d q R) (hadj : ∀ X Y : Op d q R, hsInner (Φ X) Y = hsInner X (Ψ Y)) :
    ∀ M N : Op d q Λ, hsInner (liftSuperOp hR Φ M) N = hsInner M (liftSuperOp hR Ψ N) := by
  intro M N
  let e : Config d q Λ ≃ Config d q R × Config d q (Λ \ R) :=
    { toFun := fun i => (fun x => i ⟨x.1, hR x.2⟩, fun y => i ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)
      invFun := fun p => mergeConfig p.1 p.2
      left_inv := fun i => by funext k; simp only [mergeConfig]; split_ifs <;> rfl
      right_inv := fun p => Prod.ext (funext fun x => by simp [mergeConfig, x.2])
        (funext fun y => by simp [mergeConfig, (Finset.mem_sdiff.mp y.2).2]) }
  have hhs_eq : ∀ P Q : Op d q Λ, hsInner P Q =
      ∑ c₁ : Config d q (Λ \ R), ∑ c₂ : Config d q (Λ \ R),
        hsInner (Matrix.of fun a b => P (mergeConfig a c₁) (mergeConfig b c₂))
                (Matrix.of fun a b => Q (mergeConfig a c₁) (mergeConfig b c₂)) := by
    intro P Q
    unfold hsInner
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    have h1 : ∑ i : Config d q Λ, ∑ j : Config d q Λ, star (P j i) * Q j i =
        ∑ p : Config d q R × Config d q (Λ \ R), ∑ p' : Config d q R × Config d q (Λ \ R),
          star (P (mergeConfig p'.1 p'.2) (mergeConfig p.1 p.2)) *
            Q (mergeConfig p'.1 p'.2) (mergeConfig p.1 p.2) := by
      refine Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun j => ?_
      have hi : mergeConfig (e i).1 (e i).2 = i := e.left_inv i
      have hj : mergeConfig (e j).1 (e j).2 = j := e.left_inv j
      rw [hi, hj]
    rw [h1]; simp only [Fintype.sum_prod_type]
    calc ∑ a₂, ∑ c₂, ∑ a₁, ∑ c₁, star (P (mergeConfig a₁ c₁) (mergeConfig a₂ c₂)) * Q (mergeConfig a₁ c₁) (mergeConfig a₂ c₂)
        = ∑ c₂, ∑ a₂, ∑ c₁, ∑ a₁, star (P (mergeConfig a₁ c₁) (mergeConfig a₂ c₂)) * Q (mergeConfig a₁ c₁) (mergeConfig a₂ c₂) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ c₂, ∑ c₁, ∑ a₂, ∑ a₁, star (P (mergeConfig a₁ c₁) (mergeConfig a₂ c₂)) * Q (mergeConfig a₁ c₁) (mergeConfig a₂ c₂) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ c₁, ∑ c₂, ∑ a₂, ∑ a₁, star (P (mergeConfig a₁ c₁) (mergeConfig a₂ c₂)) * Q (mergeConfig a₁ c₁) (mergeConfig a₂ c₂) :=
          Finset.sum_comm
  rw [hhs_eq (liftSuperOp hR Φ M) N, hhs_eq M (liftSuperOp hR Ψ N)]
  refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
  have hsl : ∀ (Θ : SuperOp d q R) (K : Op d q Λ),
      (Matrix.of fun a b => (liftSuperOp hR Θ K) (mergeConfig a c₁) (mergeConfig b c₂)) =
      Θ (Matrix.of fun a b => K (mergeConfig a c₁) (mergeConfig b c₂)) := fun Θ K => by
    ext a b
    simp only [liftSuperOp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    have h1 : (fun y : ↥(Λ \ R) => mergeConfig a c₁ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) = c₁ := by
      funext y; simp [mergeConfig, (Finset.mem_sdiff.mp y.2).2]
    have h2 : (fun y : ↥(Λ \ R) => mergeConfig b c₂ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) = c₂ := by
      funext y; simp [mergeConfig, (Finset.mem_sdiff.mp y.2).2]
    have h3 : (fun x : R => mergeConfig a c₁ ⟨x.1, hR x.2⟩) = a := by funext x; simp [mergeConfig, x.2]
    have h4 : (fun x : R => mergeConfig b c₂ ⟨x.1, hR x.2⟩) = b := by funext x; simp [mergeConfig, x.2]
    rw [h1, h2, h3, h4]
  rw [hsl Φ M, hsl Ψ N]
  exact hadj _ _

private lemma liftSuperOp_lrSub_32 {d q : ℕ} {R Λ : Finset (Site d)} (hR : R ⊆ Λ)
    (L Rop : Op d q R) :
    ({ toFun := fun Y : Op d q Λ => embedOp hR L * Y - Y * embedOp hR Rop
       map_add' := fun a b => by ext i j; simp [Matrix.mul_add, Matrix.add_mul]; ring
       map_smul' := fun c a => by ext i j; simp; ring } : SuperOp d q Λ) =
    liftSuperOp hR
      ({ toFun := fun Y : Op d q R => L * Y - Y * Rop
         map_add' := fun a b => by ext i j; simp [Matrix.mul_add, Matrix.add_mul]; ring
         map_smul' := fun c a => by ext i j; simp; ring } : SuperOp d q R) := by
  ext M i j
  let c₁ : Config d q (Λ \ R) := fun y => i ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩
  let c₂ : Config d q (Λ \ R) := fun y => j ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩
  let a₁ : Config d q R := fun x => i ⟨x.1, hR x.2⟩
  let a₂ : Config d q R := fun x => j ⟨x.1, hR x.2⟩
  have hi_eq : mergeConfig a₁ c₁ = i := by funext k; simp only [mergeConfig, a₁, c₁]; split_ifs <;> rfl
  have hj_eq : mergeConfig a₂ c₂ = j := by funext k; simp only [mergeConfig, a₂, c₂]; split_ifs <;> rfl
  have hmulL : (embedOp hR L * M) i j =
      ∑ b : Config d q R, L a₁ b * M (mergeConfig b c₁) j := by
    simp only [Matrix.mul_apply, embedOp, Matrix.of_apply]
    let f : Config d q R → Config d q Λ := fun b => mergeConfig b c₁
    have hf_inj : Function.Injective f := fun b₁ b₂ h => funext fun x => by
      have := congrFun h ⟨x.1, hR x.2⟩; simpa [f, mergeConfig, x.2] using this
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
    · rw [Finset.sum_image (fun b₁ _ b₂ _ h => hf_inj h)]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hout : ∀ k : Λ, k.1 ∉ R → i k = f b k := fun k hk => by
        simp [f, mergeConfig, hk, c₁]
      rw [ite_eq_left_iff.mpr fun hn => absurd hout hn]
      have hb : (fun x : R => f b ⟨x.1, hR x.2⟩) = b := by funext x; simp [f, mergeConfig, x.2]
      rw [hb]
    · intro k _ hk_not
      have hnot : ¬∀ l : Λ, l.1 ∉ R → i l = k l := fun hall => hk_not <|
        Finset.mem_image.mpr ⟨fun x => k ⟨x.1, hR x.2⟩, Finset.mem_univ _, funext fun l => by
          dsimp only [f, mergeConfig]; split_ifs with hl
          · rfl
          · exact hall l hl⟩
      rw [ite_eq_right_iff.mpr fun h => absurd h hnot, zero_mul]
  have hmulR : (M * embedOp hR Rop) i j =
      ∑ b : Config d q R, M i (mergeConfig b c₂) * Rop b a₂ := by
    simp only [Matrix.mul_apply, embedOp, Matrix.of_apply]
    let f : Config d q R → Config d q Λ := fun b => mergeConfig b c₂
    have hf_inj : Function.Injective f := fun b₁ b₂ h => funext fun x => by
      have := congrFun h ⟨x.1, hR x.2⟩; simpa [f, mergeConfig, x.2] using this
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
    · rw [Finset.sum_image (fun b₁ _ b₂ _ h => hf_inj h)]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hout : ∀ k : Λ, k.1 ∉ R → f b k = j k := fun k hk => by
        simp [f, mergeConfig, hk, c₂]
      rw [ite_eq_left_iff.mpr fun hn => absurd hout hn]
      have hb : (fun x : R => f b ⟨x.1, hR x.2⟩) = b := by funext x; simp [f, mergeConfig, x.2]
      rw [hb]
    · intro k _ hk_not
      have hnot : ¬∀ l : Λ, l.1 ∉ R → k l = j l := fun hall => hk_not <|
        Finset.mem_image.mpr ⟨fun x => k ⟨x.1, hR x.2⟩, Finset.mem_univ _, funext fun l => by
          dsimp only [f, mergeConfig]; split_ifs with hl
          · rfl
          · exact (hall l hl).symm⟩
      rw [ite_eq_right_iff.mpr fun h => absurd h hnot, mul_zero]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.sub_apply, hmulL, hmulR, liftSuperOp,
    Matrix.of_apply, Matrix.mul_apply]
  congr 1
  · refine Finset.sum_congr rfl fun b _ => by rw [hj_eq]
  · refine Finset.sum_congr rfl fun b _ => by rw [hi_eq]

private lemma ckgBLin_embedOp_32 {d q : ℕ} {R Λ : Finset (Site d)} (hR : R ⊆ Λ)
    {D_R : Op d q R} (hDR : D_R.IsHermitian) {z : Site d} (hzR : z ∈ R)
    (u : Fin (4 ^ q)) (v z' : ℝ) :
    ckgBLin (embedOp hR D_R) (hR hzR) u v z' = liftSuperOp hR (ckgBLin D_R hzR u v z') := by
  have hu_eq : onSitePauli (hR hzR) u = embedOp hR (onSitePauli hzR u) := by
    rw [onSitePauli_eq_embedOp (hR hzR) u, onSitePauli_eq_embedOp hzR u,
      ← embedOp_trans (Finset.singleton_subset_iff.mpr hzR) hR]
  have hL_emb : ∀ t w : ℝ,
      alphaConj (embedOp hR D_R) (Complex.I * (t : ℂ))
        (adFunc (embedOp hR D_R) (fun k => ckgFilter ckgFilterConst k w) (onSitePauli (hR hzR) u)) =
      embedOp hR (alphaConj D_R (Complex.I * (t : ℂ))
        (adFunc D_R (fun k => ckgFilter ckgFilterConst k w) (onSitePauli hzR u))) := by
    intro t w
    rw [alphaConj_adFunc_ckgFilter_eq_integral (embedOp_isHermitian hR hDR),
      alphaConj_adFunc_ckgFilter_eq_integral hDR, hu_eq, embedOp_smul]
    congr 1
    let embCLM : Op d q R →L[ℂ] Op d q Λ :=
      ({ toFun := embedOp hR, map_add' := embedOp_add hR,
         map_smul' := embedOp_smul hR } : Op d q R →ₗ[ℂ] Op d q Λ).toContinuousLinearMap
    change _ = embCLM (∫ s : ℝ, _)
    rw [← embCLM.integral_comp_comm (ckgFilter_integrable_time hDR (onSitePauli hzR u) t w)]
    congr 1; funext s
    change _ = embedOp hR _
    rw [embedOp_smul, alphaConj_embedOp]
  have hR_emb :
      alphaConj (embedOp hR D_R) (Complex.I * (v : ℂ) + (1 / 2 : ℂ))
        (adFunc (embedOp hR D_R) (fun k => ckgFilter ckgFilterConst k z') (onSitePauli (hR hzR) u)) =
      embedOp hR (alphaConj D_R (Complex.I * (v : ℂ) + (1 / 2 : ℂ))
        (adFunc D_R (fun k => ckgFilter ckgFilterConst k z') (onSitePauli hzR u))) := by
    rw [alphaConj_half_adFunc_ckgFilter_eq (embedOp_isHermitian hR hDR),
      alphaConj_half_adFunc_ckgFilter_eq hDR, hL_emb v (z' + 1), embedOp_smul]
  ext M i j
  change (alphaConj (embedOp hR D_R) (Complex.I * (v : ℂ))
      (adFunc (embedOp hR D_R) (fun k => ckgFilter ckgFilterConst k z') (onSitePauli (hR hzR) u)) * M -
    M * alphaConj (embedOp hR D_R) (Complex.I * (v : ℂ) + (1 / 2 : ℂ))
      (adFunc (embedOp hR D_R) (fun k => ckgFilter ckgFilterConst k z') (onSitePauli (hR hzR) u))) i j = _
  rw [hL_emb v z', hR_emb]
  exact congr_fun (congr_fun (congrFun (congrArg DFunLike.coe
    (liftSuperOp_lrSub_32 hR
      (alphaConj D_R (Complex.I * (v : ℂ)) (adFunc D_R (fun k => ckgFilter ckgFilterConst k z') (onSitePauli hzR u)))
      (alphaConj D_R (Complex.I * (v : ℂ) + (1 / 2 : ℂ)) (adFunc D_R (fun k => ckgFilter ckgFilterConst k z') (onSitePauli hzR u))))) M) i) j

private lemma ballDirOp_embedOp_32 {d q : ℕ} {B R Λ : Finset (Site d)}
    (hBR : B ⊆ R) (hR : R ⊆ Λ) {D_R : Op d q R} (hDR : D_R.IsHermitian) :
    ballDirOp (embedOp hR D_R) (hBR.trans hR) = liftSuperOp hR (ballDirOp D_R hBR) := by
  have hsite : ∀ (z : Site d) (hzR : z ∈ R),
      siteDirOp (embedOp hR D_R) (hR hzR) = liftSuperOp hR (siteDirOp D_R hzR) := by
    intro z hzR
    have hraw : siteDirOpRaw (embedOp hR D_R) (hR hzR) = liftSuperOp hR (siteDirOpRaw D_R hzR) := by
      let liftMat : Matrix (Config d q R × Config d q R) (Config d q R × Config d q R) ℂ →ₗ[ℂ]
          Matrix (Config d q Λ × Config d q Λ) (Config d q Λ × Config d q Λ) ℂ :=
        { toFun := fun M => vecMat32 (liftSuperOp hR (unvecMat32 M))
          map_add' := fun M₁ M₂ => by
            have h1 : unvecMat32 (M₁ + M₂) = unvecMat32 M₁ + unvecMat32 M₂ :=
              vecMat32_injective (by rw [vecMat32_add, vecMat32_unvecMat32, vecMat32_unvecMat32, vecMat32_unvecMat32])
            rw [h1, liftSuperOp_add_32, vecMat32_add]
          map_smul' := fun c M => by
            have h1 : unvecMat32 (c • M) = c • unvecMat32 M :=
              vecMat32_injective (by rw [vecMat32_smul, vecMat32_unvecMat32, vecMat32_unvecMat32])
            rw [h1, liftSuperOp_smul_32, vecMat32_smul]; rfl }
      have hlift_BstarB : ∀ (Φ : SuperOp d q R),
          liftMat ((vecMat32 Φ)ᴴ * vecMat32 Φ) =
            (vecMat32 (liftSuperOp hR Φ))ᴴ * vecMat32 (liftSuperOp hR Φ) := by
        intro Φ
        have hadj_R : ∀ X Y : Op d q R, hsInner (Φ X) Y = hsInner X (unvecMat32 (vecMat32 Φ)ᴴ Y) := by
          intro X Y
          have h1 : hsInner (Φ X) Y = star (hsInner Y (Φ X)) := by
            simp [hsInner, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul]
          rw [h1, hsInner_vecMat32, hsInner_vecMat32, vecMat32_unvecMat32]
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
            Matrix.conjTranspose_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        have hadj_Λ : ∀ M N : Op d q Λ,
            hsInner (liftSuperOp hR Φ M) N = hsInner M (liftSuperOp hR (unvecMat32 (vecMat32 Φ)ᴴ) N) :=
          liftSuperOp_adj_32 hR Φ (unvecMat32 (vecMat32 Φ)ᴴ) hadj_R
        have hstar : (vecMat32 (liftSuperOp hR Φ))ᴴ = vecMat32 (liftSuperOp hR (unvecMat32 (vecMat32 Φ)ᴴ)) := by
          ext p r
          let Xp : Op d q Λ := Matrix.single p.1 p.2 (1 : ℂ)
          let Xr : Op d q Λ := Matrix.single r.1 r.2 (1 : ℂ)
          have h := hadj_Λ Xp Xr
          have h1 : hsInner (liftSuperOp hR Φ Xp) Xr = star (vecMat32 (liftSuperOp hR Φ) r p) := by
            simp only [hsInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Xr, Matrix.single, vecMat32, Matrix.of_apply, Xp]
            rw [Finset.sum_eq_single r.2]
            · rw [Finset.sum_eq_single r.1]; · simp
              · intro i _ hi; simp [Ne.symm hi]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro j _ hj; exact Finset.sum_eq_zero fun i _ => by simp [Ne.symm hj]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          have h2 : hsInner Xp (liftSuperOp hR (unvecMat32 (vecMat32 Φ)ᴴ) Xr) =
              vecMat32 (liftSuperOp hR (unvecMat32 (vecMat32 Φ)ᴴ)) p r := by
            simp only [hsInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Xp, Matrix.single, vecMat32, Matrix.of_apply, Xr]
            rw [Finset.sum_eq_single p.2]
            · rw [Finset.sum_eq_single p.1]; · simp
              · intro i _ hi; simp [Ne.symm hi]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro j _ hj; exact Finset.sum_eq_zero fun i _ => by simp [Ne.symm hj]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          rw [h1, h2] at h; simpa [Matrix.conjTranspose_apply] using h
        have hcomp_R : unvecMat32 ((vecMat32 Φ)ᴴ * vecMat32 Φ) = (unvecMat32 (vecMat32 Φ)ᴴ).comp Φ :=
          vecMat32_injective (by rw [vecMat32_unvecMat32, vecMat32_comp, vecMat32_unvecMat32])
        change vecMat32 (liftSuperOp hR (unvecMat32 ((vecMat32 Φ)ᴴ * vecMat32 Φ))) = _
        rw [hcomp_R, liftSuperOp_comp_32, vecMat32_comp, hstar]
      apply vecMat32_injective
      have hvec_raw : vecMat32 (siteDirOpRaw (embedOp hR D_R) (hR hzR)) = siteDirMatRaw (embedOp hR D_R) (hR hzR) :=
        vecMat32_unvecMat32 _
      have hvec_lift : vecMat32 (liftSuperOp hR (siteDirOpRaw D_R hzR)) = liftMat (siteDirMatRaw D_R hzR) := rfl
      rw [hvec_raw, hvec_lift]
      unfold siteDirMatRaw
      rw [map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      change _ = liftMat.toContinuousLinearMap (∫ p : ℝ × ℝ, _)
      rw [← liftMat.toContinuousLinearMap.integral_comp_comm (siteDirMat_integrable hDR hzR u)]
      congr 1; funext p
      change _ = liftMat ((ckgMuDensity p : ℂ) •
        ((vecMat32 (ckgBLin D_R hzR u p.1 p.2))ᴴ * vecMat32 (ckgBLin D_R hzR u p.1 p.2)))
      rw [map_smul, hlift_BstarB, ckgBLin_embedOp_32 hR hDR hzR u p.1 p.2]
    unfold siteDirOp
    rw [hraw, liftSuperOp_smul_32, liftSuperOp_add_32, liftSuperOp_conjSuperOp_32]
  unfold ballDirOp
  have hlift_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → SuperOp d q R),
      liftSuperOp hR (∑ i ∈ s, f i) = ∑ i ∈ s, liftSuperOp hR (f i) := fun s f => by
    classical
    induction s using Finset.induction_on with
    | empty => ext M i j; simp [liftSuperOp]
    | insert a s ha ih => rw [Finset.sum_insert ha, liftSuperOp_add_32, ih, Finset.sum_insert ha]
  rw [hlift_sum B.attach (fun z => siteDirOp D_R (hBR z.2))]
  exact Finset.sum_congr rfl fun z _ => hsite z.1 (hBR z.2)

/-- Exponential ball-cut bound for `siteDirOp` from Lemma 1.2 + `scaleIncidentInteraction`. -/
private lemma siteDirOp_ball_cut {d q r₀ : ℕ} {J : ℝ}
    (LR : LiebRobinsonInputs d q r₀ J) (FA : ClassicalFourierInputs) (CDL : CitedCKGAndCDL d q r₀ J) :
    ∃ C_d c_d : ℝ, 0 < C_d ∧ 0 < c_d ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)) (x : Site d)
        (r Rj : ℕ) (hRj : Rj ≤ r) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
        (z : Site d) (hzB : z ∈ ball Λ x Rj),
        let B := ball Λ x r
        let hB : B ⊆ Λ := Finset.filter_subset _ _
        let D := partialInsertionHam I Λ x s
        let DB := embedOp hB (partialInsertionHam I B x s)
        superOpHSNorm (siteDirOp D (Finset.filter_subset _ _ hzB) -
          siteDirOp DB (Finset.filter_subset _ _ hzB)) ≤
          C_d * Real.exp (-c_d * ((r - Rj : ℕ) : ℝ)) := by
  obtain ⟨C₁₂, c₁₂, hC₁₂, hc₁₂, hL12_1, _, _⟩ := lem_1_2_local_estimates_proved LR FA CDL
  refine ⟨4 * C₁₂ ^ 2, c₁₂, by positivity, hc₁₂, ?_⟩
  intro I Λ x r Rj hRj s hs z hzB
  dsimp only
  let B := ball Λ x r
  have hB : B ⊆ Λ := Finset.filter_subset _ _
  have hzΛ : z ∈ Λ := (Finset.mem_filter.mp hzB).1
  have hxz : l1Dist x z ≤ Rj := (Finset.mem_filter.mp hzB).2
  have hzB_r : z ∈ B := Finset.mem_filter.mpr ⟨hzΛ, le_trans hxz hRj⟩
  let Is := scaleIncidentInteraction I x s hs
  let D := partialInsertionHam I Λ x s
  let DB_small := partialInsertionHam I B x s
  let DB := embedOp hB DB_small
  have hD_Is : D = inducedHam Is Λ := (inducedHam_scaleIncidentInteraction I Λ x s hs).symm
  have hDB_Is : DB_small = inducedHam Is B := (inducedHam_scaleIncidentInteraction I B x s hs).symm
  have hD_herm : D.IsHermitian := partialInsertionHam_isHermitian I Λ x s
  have hDB_herm : DB.IsHermitian := embedOp_isHermitian hB (partialInsertionHam_isHermitian I B x s)
  have hDBs_herm : DB_small.IsHermitian := partialInsertionHam_isHermitian I B x s
  -- Set `ρ := r - Rj`: notice `ball B z ρ = ball Λ z ρ`!
  let ρ : ℕ := r - Rj
  have hball_eq : ball B z ρ = ball Λ z ρ := by
    ext w; simp only [ball, Finset.mem_filter]
    constructor
    · rintro ⟨hwB, hzw⟩; exact ⟨hB hwB, hzw⟩
    · rintro ⟨hwΛ, hzw⟩
      have htri : l1Dist x w ≤ l1Dist x z + l1Dist z w :=
        (proof_core_lattice_and_coloring.1 d x z w).2.2.1
      exact ⟨Finset.mem_filter.mpr ⟨hwΛ, by omega⟩, hzw⟩
  -- Apply Lemma 1.2 Part 1 to `(Is, Λ)` and to `(Is, B)` at `(z, ρ)` with `E = ∅`, `K = 0`!
  obtain ⟨hint_Λ, hbd_Λ, hcut_Λ⟩ := hL12_1 Is Λ ∅ (Finset.empty_subset Λ) z hzΛ ρ 0
    Matrix.isHermitian_zero (Finset.disjoint_empty_right _)
  obtain ⟨hint_B, hbd_B, hcut_B⟩ := hL12_1 Is B ∅ (Finset.empty_subset B) z hzB_r ρ 0
    Matrix.isHermitian_zero (Finset.disjoint_empty_right _)
  simp only [embedOp_zero, add_zero] at hint_Λ hbd_Λ hcut_Λ hint_B hbd_B hcut_B
  -- Identify the lifted `ball B z ρ` Hamiltonian with the `ball Λ z ρ` Hamiltonian!
  have hBρ_sub_B : ball Λ z ρ ⊆ B := by rw [← hball_eq]; exact Finset.filter_subset _ _
  let Dρ_small : Op d q (ball Λ z ρ) := inducedHam Is (ball Λ z ρ)
  let Dρ : Op d q Λ := embedOp (Finset.filter_subset _ _) Dρ_small
  have hDρ_eq : embedOp hB (embedOp hBρ_sub_B Dρ_small) = Dρ :=
    (embedOp_trans hBρ_sub_B hB Dρ_small).symm
  -- Compare `ckgBLin DB` with `ckgBLin Dρ` via `liftSuperOp hB`
  have hcut_DB_Dρ : ∀ (u : Fin (4 ^ q)) (v z' : ℝ),
      superOpHSNorm (ckgBLin DB hzΛ u v z' - ckgBLin Dρ hzΛ u v z') ≤
        superOpHSNorm (ckgBLin DB_small hzB_r u v z' -
          ckgBLin (embedOp (Finset.filter_subset _ _) (inducedHam Is (ball B z ρ))) hzB_r u v z') := by
    intro u v z'
    have h1 : ckgBLin DB hzΛ u v z' = liftSuperOp hB (ckgBLin DB_small hzB_r u v z') :=
      ckgBLin_embedOp_32 hB hDBs_herm hzB_r u v z'
    have h2 : ckgBLin Dρ hzΛ u v z' =
        liftSuperOp hB (ckgBLin (embedOp hBρ_sub_B Dρ_small) hzB_r u v z') := by
      rw [← hDρ_eq]
      exact ckgBLin_embedOp_32 hB (embedOp_isHermitian hBρ_sub_B (inducedHam_isHermitian Is _)) hzB_r u v z'
    have h3 : embedOp hBρ_sub_B Dρ_small =
        embedOp (Finset.filter_subset _ _) (inducedHam Is (ball B z ρ)) := by
      have : ∀ (S₁ S₂ : Finset (Site d)) (h : S₁ = S₂) (h₁ : S₁ ⊆ B) (h₂ : S₂ ⊆ B),
          embedOp h₁ (inducedHam Is S₁) = embedOp h₂ (inducedHam Is S₂) := by
        rintro S₁ _ rfl _ _; rfl
      exact this (ball Λ z ρ) (ball B z ρ) hball_eq.symm hBρ_sub_B (Finset.filter_subset _ _)
    rw [h1, h2, h3, ← liftSuperOp_sub]
    exact superOpHSNorm_liftSuperOp_le hB _
  have hnorm_DB : ∀ (u : Fin (4 ^ q)) (v z' : ℝ),
      superOpHSNorm (ckgBLin DB hzΛ u v z') ≤ superOpHSNorm (ckgBLin DB_small hzB_r u v z') := by
    intro u v z'
    rw [ckgBLin_embedOp_32 hB hDBs_herm hzB_r u v z']
    exact superOpHSNorm_liftSuperOp_le hB _
  have hsym_le : superOpHSNorm (siteDirOp D hzΛ - siteDirOp DB hzΛ) ≤
      superOpHSNorm (siteDirOpRaw D hzΛ - siteDirOpRaw DB hzΛ) := by
    have heq : siteDirOp D hzΛ - siteDirOp DB hzΛ =
        (((1 / 2 : ℝ) : ℂ)) • ((siteDirOpRaw D hzΛ - siteDirOpRaw DB hzΛ) +
          conjSuperOp (siteDirOpRaw D hzΛ - siteDirOpRaw DB hzΛ)) := by
      unfold siteDirOp; rw [conjSuperOp_sub]; ext Y i j
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
    rw [heq]
    refine superOpHSNorm_le_of_bound _ (superOpHSNorm_nonneg _) fun Y => ?_
    simp only [LinearMap.smul_apply, LinearMap.add_apply]
    rw [hsNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 := hsNorm_add_le ((siteDirOpRaw D hzΛ - siteDirOpRaw DB hzΛ) Y)
      (conjSuperOp (siteDirOpRaw D hzΛ - siteDirOpRaw DB hzΛ) Y)
    have h2 := hsNorm_apply_le (siteDirOpRaw D hzΛ - siteDirOpRaw DB hzΛ) Y
    have h3 := hsNorm_apply_le (conjSuperOp (siteDirOpRaw D hzΛ - siteDirOpRaw DB hzΛ)) Y
    rw [superOpHSNorm_conjSuperOp] at h3
    linarith
  refine le_trans hsym_le ?_
  -- Bound `superOpHSNorm (siteDirOpRaw D hzΛ - siteDirOpRaw DB hzΛ) = opNorm (siteDirMatRaw D - siteDirMatRaw DB)`
  haveI : Nonempty (Config d q Λ) := config_nonempty_32 d q Λ
  rw [superOpHSNorm_eq_opNorm_vecMat32, vecMat32_sub]
  unfold siteDirOpRaw
  rw [vecMat32_unvecMat32, vecMat32_unvecMat32]
  unfold siteDirMatRaw
  rw [← Finset.sum_sub_distrib]
  -- Pointwise norm bound on `B₁ᴴ B₁ - B₂ᴴ B₂ = (B₁ - B₂)ᴴ B₁ + B₂ᴴ (B₁ - B₂)` + Cauchy-Schwarz in `L²(dμ)`!
  let Uset := Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0)
  let a₁ : Fin (4 ^ q) → ℝ := fun u =>
    Real.sqrt (∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin D hzΛ u p.1 p.2)) ^ 2)
  let a₂ : Fin (4 ^ q) → ℝ := fun u =>
    Real.sqrt (∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin DB_small hzB_r u p.1 p.2)) ^ 2)
  let b₁ : Fin (4 ^ q) → ℝ := fun u =>
    Real.sqrt (∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin D hzΛ u p.1 p.2 -
      ckgBLin Dρ hzΛ u p.1 p.2)) ^ 2)
  let b₂ : Fin (4 ^ q) → ℝ := fun u =>
    Real.sqrt (∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin DB_small hzB_r u p.1 p.2 -
      ckgBLin (embedOp (Finset.filter_subset _ _) (inducedHam Is (ball B z ρ))) hzB_r u p.1 p.2)) ^ 2)
  have hper_u : ∀ u ∈ Uset,
      opNorm ((∫ p : ℝ × ℝ, (ckgMuDensity p : ℂ) •
          ((vecMat32 (ckgBLin D hzΛ u p.1 p.2))ᴴ * vecMat32 (ckgBLin D hzΛ u p.1 p.2))) -
        (∫ p : ℝ × ℝ, (ckgMuDensity p : ℂ) •
          ((vecMat32 (ckgBLin DB hzΛ u p.1 p.2))ᴴ * vecMat32 (ckgBLin DB hzΛ u p.1 p.2)))) ≤
        (a₁ u + a₂ u) * (b₁ u + b₂ u) := by
    intro u hu
    rw [← MeasureTheory.integral_sub (siteDirMat_integrable hD_herm hzΛ u)
      (siteDirMat_integrable hDB_herm hzΛ u)]
    have hpt : ∀ p : ℝ × ℝ,
        ‖(ckgMuDensity p : ℂ) • ((vecMat32 (ckgBLin D hzΛ u p.1 p.2))ᴴ *
            vecMat32 (ckgBLin D hzΛ u p.1 p.2)) -
          (ckgMuDensity p : ℂ) • ((vecMat32 (ckgBLin DB hzΛ u p.1 p.2))ᴴ *
            vecMat32 (ckgBLin DB hzΛ u p.1 p.2))‖ ≤
        ckgMuDensity p *
          (superOpHSNorm (ckgBLin D hzΛ u p.1 p.2) + superOpHSNorm (ckgBLin DB_small hzB_r u p.1 p.2)) *
          (superOpHSNorm (ckgBLin D hzΛ u p.1 p.2 - ckgBLin Dρ hzΛ u p.1 p.2) +
           superOpHSNorm (ckgBLin DB_small hzB_r u p.1 p.2 -
             ckgBLin (embedOp (Finset.filter_subset _ _) (inducedHam Is (ball B z ρ))) hzB_r u p.1 p.2)) := by
      intro p
      rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (ckgMuDensity_nonneg_32 p), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (ckgMuDensity_nonneg_32 p)
      set M₁ := vecMat32 (ckgBLin D hzΛ u p.1 p.2)
      set M₂ := vecMat32 (ckgBLin DB hzΛ u p.1 p.2)
      have hdecomp : M₁ᴴ * M₁ - M₂ᴴ * M₂ = (M₁ - M₂)ᴴ * M₁ + M₂ᴴ * (M₁ - M₂) := by
        rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
      have hMdiff : opNorm (M₁ - M₂) = superOpHSNorm (ckgBLin D hzΛ u p.1 p.2 - ckgBLin DB hzΛ u p.1 p.2) := by
        dsimp only [M₁, M₂]; rw [← vecMat32_sub, superOpHSNorm_eq_opNorm_vecMat32]
      have htri_diff : superOpHSNorm (ckgBLin D hzΛ u p.1 p.2 - ckgBLin DB hzΛ u p.1 p.2) ≤
          superOpHSNorm (ckgBLin D hzΛ u p.1 p.2 - ckgBLin Dρ hzΛ u p.1 p.2) +
          superOpHSNorm (ckgBLin DB_small hzB_r u p.1 p.2 -
            ckgBLin (embedOp (Finset.filter_subset _ _) (inducedHam Is (ball B z ρ))) hzB_r u p.1 p.2) := by
        have hsp : ckgBLin D hzΛ u p.1 p.2 - ckgBLin DB hzΛ u p.1 p.2 =
            (ckgBLin D hzΛ u p.1 p.2 - ckgBLin Dρ hzΛ u p.1 p.2) -
            (ckgBLin DB hzΛ u p.1 p.2 - ckgBLin Dρ hzΛ u p.1 p.2) := by abel
        rw [hsp]
        exact le_trans (superOpHSNorm_sub_le _ _) (add_le_add le_rfl (hcut_DB_Dρ u p.1 p.2))
      have hM1 : opNorm M₁ = superOpHSNorm (ckgBLin D hzΛ u p.1 p.2) :=
        (superOpHSNorm_eq_opNorm_vecMat32 _).symm
      have hM2 : opNorm M₂ ≤ superOpHSNorm (ckgBLin DB_small hzB_r u p.1 p.2) := by
        rw [← superOpHSNorm_eq_opNorm_vecMat32]; exact hnorm_DB u p.1 p.2
      calc opNorm (M₁ᴴ * M₁ - M₂ᴴ * M₂)
          ≤ opNorm ((M₁ - M₂)ᴴ * M₁) + opNorm (M₂ᴴ * (M₁ - M₂)) := by rw [hdecomp]; exact opNorm_add_le _ _
        _ ≤ opNorm (M₁ - M₂)ᴴ * opNorm M₁ + opNorm M₂ᴴ * opNorm (M₁ - M₂) :=
            add_le_add (opNorm_mul_le _ _) (opNorm_mul_le _ _)
        _ = (opNorm M₁ + opNorm M₂) * opNorm (M₁ - M₂) := by rw [opNorm_conjTranspose, opNorm_conjTranspose]; ring
        _ ≤ (superOpHSNorm (ckgBLin D hzΛ u p.1 p.2) + superOpHSNorm (ckgBLin DB_small hzB_r u p.1 p.2)) *
            (superOpHSNorm (ckgBLin D hzΛ u p.1 p.2 - ckgBLin Dρ hzΛ u p.1 p.2) +
             superOpHSNorm (ckgBLin DB_small hzB_r u p.1 p.2 -
               ckgBLin (embedOp (Finset.filter_subset _ _) (inducedHam Is (ball B z ρ))) hzB_r u p.1 p.2)) := by
            rw [hM1, hMdiff]
            exact mul_le_mul (add_le_add le_rfl hM2) htri_diff (superOpHSNorm_nonneg _)
              (add_nonneg (superOpHSNorm_nonneg _) (superOpHSNorm_nonneg _))
    -- Apply AM-GM / Cauchy-Schwarz (`∀ t > 0, x * y ≤ (t / 2) x^2 + (1 / (2 t)) y^2`) to each of the 4 products!
    have hcs_int : ∀ (f g : ℝ × ℝ → ℝ),
        (∀ p, 0 ≤ f p) → (∀ p, 0 ≤ g p) →
        MeasureTheory.Integrable (fun p => ckgMuDensity p * (f p) ^ 2) →
        MeasureTheory.Integrable (fun p => ckgMuDensity p * (g p) ^ 2) →
        MeasureTheory.AEStronglyMeasurable (fun p => ckgMuDensity p * (f p * g p)) MeasureTheory.volume →
        MeasureTheory.Integrable (fun p => ckgMuDensity p * (f p * g p)) ∧
        ∫ p : ℝ × ℝ, ckgMuDensity p * (f p * g p) ≤
          Real.sqrt (∫ p : ℝ × ℝ, ckgMuDensity p * (f p) ^ 2) *
          Real.sqrt (∫ p : ℝ × ℝ, ckgMuDensity p * (g p) ^ 2) := by
      intro f g hf hg hf2 hg2 hmeas
      have hint_fg : MeasureTheory.Integrable (fun p => ckgMuDensity p * (f p * g p)) := by
        refine ((hf2.add hg2).const_mul (1 / 2 : ℝ)).mono' hmeas (Filter.Eventually.of_forall fun p => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ckgMuDensity_nonneg_32 p) (mul_nonneg (hf p) (hg p)))]
        have hsq : f p * g p ≤ (1 / 2 : ℝ) * ((f p) ^ 2 + (g p) ^ 2) := by nlinarith [sq_nonneg (f p - g p)]
        have := mul_le_mul_of_nonneg_left hsq (ckgMuDensity_nonneg_32 p)
        change ckgMuDensity p * (f p * g p) ≤ (1 / 2 : ℝ) * (ckgMuDensity p * (f p) ^ 2 + ckgMuDensity p * (g p) ^ 2)
        linarith
      refine ⟨hint_fg, ?_⟩
      set A := ∫ p : ℝ × ℝ, ckgMuDensity p * (f p) ^ 2
      set B := ∫ p : ℝ × ℝ, ckgMuDensity p * (g p) ^ 2
      have hA_nn : 0 ≤ A := MeasureTheory.integral_nonneg fun p => mul_nonneg (ckgMuDensity_nonneg_32 p) (sq_nonneg _)
      have hB_nn : 0 ≤ B := MeasureTheory.integral_nonneg fun p => mul_nonneg (ckgMuDensity_nonneg_32 p) (sq_nonneg _)
      have hquad_t : ∀ t : ℝ, 0 < t → ∫ p : ℝ × ℝ, ckgMuDensity p * (f p * g p) ≤
          (t / 2) * A + (2 * t)⁻¹ * B := by
        intro t ht
        have hle := MeasureTheory.integral_mono hint_fg ((hf2.const_mul (t / 2)).add (hg2.const_mul (2 * t)⁻¹))
          (fun p => by
            have hsq : 0 ≤ (Real.sqrt t * f p - (Real.sqrt t)⁻¹ * g p) ^ 2 := sq_nonneg _
            have hrt_sq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
            have hrt_mul : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr ht).ne'
            have hinv_sq : ((Real.sqrt t)⁻¹) ^ 2 = t⁻¹ := by rw [inv_pow, hrt_sq]
            have hfg : f p * g p ≤ (t / 2) * (f p) ^ 2 + (2 * t)⁻¹ * (g p) ^ 2 := by
              have hexp : (Real.sqrt t * f p - (Real.sqrt t)⁻¹ * g p) ^ 2 =
                  t * (f p) ^ 2 - 2 * (f p * g p) + t⁻¹ * (g p) ^ 2 := by
                calc _ = (Real.sqrt t) ^ 2 * (f p) ^ 2 - 2 * ((Real.sqrt t * (Real.sqrt t)⁻¹) * (f p * g p)) +
                      ((Real.sqrt t)⁻¹) ^ 2 * (g p) ^ 2 := by ring
                  _ = t * (f p) ^ 2 - 2 * (f p * g p) + t⁻¹ * (g p) ^ 2 := by
                      rw [hrt_sq, hrt_mul, hinv_sq, one_mul]
              have hinv2 : (2 * t)⁻¹ = t⁻¹ / 2 := by field_simp [ht.ne']
              rw [hinv2]; linarith
            have := mul_le_mul_of_nonneg_left hfg (ckgMuDensity_nonneg_32 p)
            change ckgMuDensity p * (f p * g p) ≤
              (t / 2) * (ckgMuDensity p * (f p) ^ 2) + (2 * t)⁻¹ * (ckgMuDensity p * (g p) ^ 2)
            linarith)
        have hle' : ∫ p : ℝ × ℝ, ckgMuDensity p * (f p * g p) ≤
            ∫ p : ℝ × ℝ, ((t / 2) * (ckgMuDensity p * (f p) ^ 2) + (2 * t)⁻¹ * (ckgMuDensity p * (g p) ^ 2)) := hle
        rw [MeasureTheory.integral_add (hf2.const_mul _) (hg2.const_mul _),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hle'
        exact hle'
      by_cases hA0 : A = 0
      · rw [hA0, Real.sqrt_zero, zero_mul]
        by_contra hgt; push Not at hgt
        set I := ∫ p : ℝ × ℝ, ckgMuDensity p * (f p * g p)
        have ht : 0 < (B + 1) / I := by positivity
        have h1 := hquad_t ((B + 1) / I) ht
        rw [hA0, mul_zero, zero_add] at h1
        have h2 : (2 * ((B + 1) / I))⁻¹ * B < I := by
          have hpos : 0 < 2 * (B + 1) := by linarith
          have heq : (2 * ((B + 1) / I))⁻¹ * B = (B / (2 * (B + 1))) * I := by
            field_simp [hgt.ne', (show B + 1 ≠ 0 by linarith)]
          have hlt : B / (2 * (B + 1)) < 1 := (div_lt_one hpos).mpr (by linarith)
          rw [heq]; nlinarith
        linarith
      · by_cases hB0 : B = 0
        · rw [hB0, Real.sqrt_zero, mul_zero]
          by_contra hgt; push Not at hgt
          set I := ∫ p : ℝ × ℝ, ckgMuDensity p * (f p * g p)
          have ht : 0 < I / (A + 1) := by positivity
          have h1 := hquad_t (I / (A + 1)) ht
          rw [hB0, mul_zero, add_zero] at h1
          have h2 : (I / (A + 1) / 2) * A < I := by
            have hpos : 0 < 2 * (A + 1) := by linarith
            have heq : (I / (A + 1) / 2) * A = (A / (2 * (A + 1))) * I := by
              field_simp [(show A + 1 ≠ 0 by linarith)]
            have hlt : A / (2 * (A + 1)) < 1 := (div_lt_one hpos).mpr (by linarith)
            rw [heq]; nlinarith
          linarith
        · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
          have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
          have ht : 0 < Real.sqrt B / Real.sqrt A := div_pos (Real.sqrt_pos.mpr hB_pos) (Real.sqrt_pos.mpr hA_pos)
          have h1 := hquad_t (Real.sqrt B / Real.sqrt A) ht
          have heq : (Real.sqrt B / Real.sqrt A / 2) * A + (2 * (Real.sqrt B / Real.sqrt A))⁻¹ * B =
              Real.sqrt A * Real.sqrt B := by
            have hA' : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA_nn
            have hB' : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB_nn
            have hAn : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
            have hBn : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
            field_simp [hAn, hBn]; rw [hA', hB']; ring
          linarith
    have hint_f1 : MeasureTheory.Integrable (fun p : ℝ × ℝ =>
        ckgMuDensity p * (superOpHSNorm (ckgBLin D hzΛ u p.1 p.2)) ^ 2) := by
      rw [hD_Is]; exact (hint_Λ u hu).1
    have hint_g1 : MeasureTheory.Integrable (fun p : ℝ × ℝ =>
        ckgMuDensity p * (superOpHSNorm (ckgBLin D hzΛ u p.1 p.2 - ckgBLin Dρ hzΛ u p.1 p.2)) ^ 2) := by
      rw [hD_Is]; exact (hint_Λ u hu).2
    have hint_f2 : MeasureTheory.Integrable (fun p : ℝ × ℝ =>
        ckgMuDensity p * (superOpHSNorm (ckgBLin DB_small hzB_r u p.1 p.2)) ^ 2) := by
      rw [hDB_Is]; exact (hint_B u hu).1
    have hint_g2 : MeasureTheory.Integrable (fun p : ℝ × ℝ =>
        ckgMuDensity p * (superOpHSNorm (ckgBLin DB_small hzB_r u p.1 p.2 -
          ckgBLin (embedOp (Finset.filter_subset _ _) (inducedHam Is (ball B z ρ))) hzB_r u p.1 p.2)) ^ 2) := by
      rw [hDB_Is]; exact (hint_B u hu).2
    have hcont_hs : ∀ (S : Finset (Site d)) (M : Op d q S), M.IsHermitian → ∀ (w : Site d) (hw : w ∈ S),
        Continuous (fun p : ℝ × ℝ => superOpHSNorm (ckgBLin M hw u p.1 p.2)) := fun S M hM w hw => by
      haveI : Nonempty (Config d q S) := config_nonempty_32 d q S
      have heq : (fun p : ℝ × ℝ => superOpHSNorm (ckgBLin M hw u p.1 p.2)) =
          fun p => ‖vecMat32 (ckgBLin M hw u p.1 p.2)‖ :=
        funext fun p => superOpHSNorm_eq_opNorm_vecMat32 _
      rw [heq]; exact (continuous_ckgBLin_p hM hw u).norm
    have hcont_hs_diff : ∀ (S : Finset (Site d)) (M₁ M₂ : Op d q S),
        M₁.IsHermitian → M₂.IsHermitian → ∀ (w : Site d) (hw : w ∈ S),
        Continuous (fun p : ℝ × ℝ => superOpHSNorm (ckgBLin M₁ hw u p.1 p.2 - ckgBLin M₂ hw u p.1 p.2)) :=
      fun S M₁ M₂ hM₁ hM₂ w hw => by
        haveI : Nonempty (Config d q S) := config_nonempty_32 d q S
        have heq : (fun p : ℝ × ℝ => superOpHSNorm (ckgBLin M₁ hw u p.1 p.2 - ckgBLin M₂ hw u p.1 p.2)) =
            fun p => ‖vecMat32 (ckgBLin M₁ hw u p.1 p.2) - vecMat32 (ckgBLin M₂ hw u p.1 p.2)‖ :=
          funext fun p => by rw [superOpHSNorm_eq_opNorm_vecMat32, vecMat32_sub]; rfl
        rw [heq]; exact ((continuous_ckgBLin_p hM₁ hw u).sub (continuous_ckgBLin_p hM₂ hw u)).norm
    have hmu_cont : Continuous ckgMuDensity := by
      unfold ckgMuDensity ckgGamma
      exact (Real.continuous_exp.comp (by fun_prop)).mul
        (Continuous.inv₀ (Real.continuous_cosh.comp (continuous_const.mul continuous_fst))
          (fun p => (Real.cosh_pos _).ne'))
    have hDρ_h : Dρ.IsHermitian := embedOp_isHermitian _ (inducedHam_isHermitian Is _)
    have hDBρ_h : (embedOp (Finset.filter_subset _ _) (inducedHam Is (ball B z ρ))).IsHermitian :=
      embedOp_isHermitian _ (inducedHam_isHermitian Is _)
    let f1 : ℝ × ℝ → ℝ := fun p => superOpHSNorm (ckgBLin D hzΛ u p.1 p.2)
    let f2 : ℝ × ℝ → ℝ := fun p => superOpHSNorm (ckgBLin DB_small hzB_r u p.1 p.2)
    let g1 : ℝ × ℝ → ℝ := fun p => superOpHSNorm (ckgBLin D hzΛ u p.1 p.2 - ckgBLin Dρ hzΛ u p.1 p.2)
    let g2 : ℝ × ℝ → ℝ := fun p => superOpHSNorm (ckgBLin DB_small hzB_r u p.1 p.2 -
      ckgBLin (embedOp (Finset.filter_subset _ _) (inducedHam Is (ball B z ρ))) hzB_r u p.1 p.2)
    obtain ⟨hi11, hb11⟩ := hcs_int f1 g1 (fun _ => superOpHSNorm_nonneg _) (fun _ => superOpHSNorm_nonneg _)
      hint_f1 hint_g1 (hmu_cont.mul ((hcont_hs Λ D hD_herm z hzΛ).mul (hcont_hs_diff Λ D Dρ hD_herm hDρ_h z hzΛ))).aestronglyMeasurable
    obtain ⟨hi12, hb12⟩ := hcs_int f1 g2 (fun _ => superOpHSNorm_nonneg _) (fun _ => superOpHSNorm_nonneg _)
      hint_f1 hint_g2 (hmu_cont.mul ((hcont_hs Λ D hD_herm z hzΛ).mul (hcont_hs_diff B DB_small _ hDBs_herm hDBρ_h z hzB_r))).aestronglyMeasurable
    obtain ⟨hi21, hb21⟩ := hcs_int f2 g1 (fun _ => superOpHSNorm_nonneg _) (fun _ => superOpHSNorm_nonneg _)
      hint_f2 hint_g1 (hmu_cont.mul ((hcont_hs B DB_small hDBs_herm z hzB_r).mul (hcont_hs_diff Λ D Dρ hD_herm hDρ_h z hzΛ))).aestronglyMeasurable
    obtain ⟨hi22, hb22⟩ := hcs_int f2 g2 (fun _ => superOpHSNorm_nonneg _) (fun _ => superOpHSNorm_nonneg _)
      hint_f2 hint_g2 (hmu_cont.mul ((hcont_hs B DB_small hDBs_herm z hzB_r).mul (hcont_hs_diff B DB_small _ hDBs_herm hDBρ_h z hzB_r))).aestronglyMeasurable
    have heq_prod : (fun p : ℝ × ℝ => ckgMuDensity p * (f1 p + f2 p) * (g1 p + g2 p)) =
        fun p => (ckgMuDensity p * (f1 p * g1 p) + ckgMuDensity p * (f1 p * g2 p)) +
          (ckgMuDensity p * (f2 p * g1 p) + ckgMuDensity p * (f2 p * g2 p)) := by
      funext p; ring
    have hsum_int : MeasureTheory.Integrable (fun p : ℝ × ℝ =>
        ckgMuDensity p * (f1 p + f2 p) * (g1 p + g2 p)) := by
      rw [heq_prod]; exact (hi11.add hi12).add (hi21.add hi22)
    have hnorm_le := le_trans (MeasureTheory.norm_integral_le_integral_norm _)
      (MeasureTheory.integral_mono ((siteDirMat_integrable hD_herm hzΛ u).sub
        (siteDirMat_integrable hDB_herm hzΛ u)).norm hsum_int hpt)
    have hexp_int : ∫ p : ℝ × ℝ, ckgMuDensity p * (f1 p + f2 p) * (g1 p + g2 p) ≤
        (a₁ u + a₂ u) * (b₁ u + b₂ u) := by
      have hadd1 : MeasureTheory.Integrable (fun p : ℝ × ℝ =>
          ckgMuDensity p * (f1 p * g1 p) + ckgMuDensity p * (f1 p * g2 p)) := hi11.add hi12
      have hadd2 : MeasureTheory.Integrable (fun p : ℝ × ℝ =>
          ckgMuDensity p * (f2 p * g1 p) + ckgMuDensity p * (f2 p * g2 p)) := hi21.add hi22
      rw [heq_prod, MeasureTheory.integral_add hadd1 hadd2,
        MeasureTheory.integral_add hi11 hi12, MeasureTheory.integral_add hi21 hi22]
      dsimp only [a₁, a₂, b₁, b₂]
      linarith [hb11, hb12, hb21, hb22]
    exact le_trans hnorm_le hexp_int
  have hsum_cs : ∀ (x y : Fin (4 ^ q) → ℝ),
      (∀ u ∈ Uset, 0 ≤ x u) → (∀ u ∈ Uset, 0 ≤ y u) →
      ∑ u ∈ Uset, x u * y u ≤ Real.sqrt (∑ u ∈ Uset, (x u) ^ 2) * Real.sqrt (∑ u ∈ Uset, (y u) ^ 2) := by
    intro x y hx hy
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Uset x y
    have hnn : 0 ≤ ∑ u ∈ Uset, x u * y u := Finset.sum_nonneg fun u hu => mul_nonneg (hx u hu) (hy u hu)
    have h1 : 0 ≤ ∑ u ∈ Uset, (x u) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 0 ≤ ∑ u ∈ Uset, (y u) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hrt : (Real.sqrt (∑ u ∈ Uset, (x u) ^ 2) * Real.sqrt (∑ u ∈ Uset, (y u) ^ 2)) ^ 2 =
        (∑ u ∈ Uset, (x u) ^ 2) * (∑ u ∈ Uset, (y u) ^ 2) := by
      rw [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]
    have hrt_nn : 0 ≤ Real.sqrt (∑ u ∈ Uset, (x u) ^ 2) * Real.sqrt (∑ u ∈ Uset, (y u) ^ 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg ((∑ u ∈ Uset, x u * y u) -
      Real.sqrt (∑ u ∈ Uset, (x u) ^ 2) * Real.sqrt (∑ u ∈ Uset, (y u) ^ 2))]
  have ha₁_sq : Real.sqrt (∑ u ∈ Uset, (a₁ u) ^ 2) ≤ C₁₂ := by
    have heq : ∑ u ∈ Uset, (a₁ u) ^ 2 =
        ∑ u ∈ Uset, ∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin D hzΛ u p.1 p.2)) ^ 2 :=
      Finset.sum_congr rfl fun u _ => Real.sq_sqrt (MeasureTheory.integral_nonneg fun p =>
        mul_nonneg (ckgMuDensity_nonneg_32 p) (sq_nonneg _))
    rw [heq, hD_Is]; exact hbd_Λ
  have ha₂_sq : Real.sqrt (∑ u ∈ Uset, (a₂ u) ^ 2) ≤ C₁₂ := by
    have heq : ∑ u ∈ Uset, (a₂ u) ^ 2 =
        ∑ u ∈ Uset, ∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin DB_small hzB_r u p.1 p.2)) ^ 2 :=
      Finset.sum_congr rfl fun u _ => Real.sq_sqrt (MeasureTheory.integral_nonneg fun p =>
        mul_nonneg (ckgMuDensity_nonneg_32 p) (sq_nonneg _))
    rw [heq, hDB_Is]; exact hbd_B
  have hb₁_sq : Real.sqrt (∑ u ∈ Uset, (b₁ u) ^ 2) ≤ C₁₂ * Real.exp (-c₁₂ * (ρ : ℝ)) := by
    have heq : ∑ u ∈ Uset, (b₁ u) ^ 2 =
        ∑ u ∈ Uset, ∫ p : ℝ × ℝ, ckgMuDensity p *
          (superOpHSNorm (ckgBLin D hzΛ u p.1 p.2 - ckgBLin Dρ hzΛ u p.1 p.2)) ^ 2 :=
      Finset.sum_congr rfl fun u _ => Real.sq_sqrt (MeasureTheory.integral_nonneg fun p =>
        mul_nonneg (ckgMuDensity_nonneg_32 p) (sq_nonneg _))
    rw [heq, hD_Is]; exact hcut_Λ
  have hb₂_sq : Real.sqrt (∑ u ∈ Uset, (b₂ u) ^ 2) ≤ C₁₂ * Real.exp (-c₁₂ * (ρ : ℝ)) := by
    have heq : ∑ u ∈ Uset, (b₂ u) ^ 2 =
        ∑ u ∈ Uset, ∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin DB_small hzB_r u p.1 p.2 -
          ckgBLin (embedOp (Finset.filter_subset _ _) (inducedHam Is (ball B z ρ))) hzB_r u p.1 p.2)) ^ 2 :=
      Finset.sum_congr rfl fun u _ => Real.sq_sqrt (MeasureTheory.integral_nonneg fun p =>
        mul_nonneg (ckgMuDensity_nonneg_32 p) (sq_nonneg _))
    rw [heq, hDB_Is]; exact hcut_B
  have hnorm_sum : opNorm (∑ u ∈ Uset, ((∫ p : ℝ × ℝ, (ckgMuDensity p : ℂ) •
          ((vecMat32 (ckgBLin D hzΛ u p.1 p.2))ᴴ * vecMat32 (ckgBLin D hzΛ u p.1 p.2))) -
        (∫ p : ℝ × ℝ, (ckgMuDensity p : ℂ) •
          ((vecMat32 (ckgBLin DB hzΛ u p.1 p.2))ᴴ * vecMat32 (ckgBLin DB hzΛ u p.1 p.2))))) ≤
      ∑ u ∈ Uset, (a₁ u * b₁ u + a₁ u * b₂ u + a₂ u * b₁ u + a₂ u * b₂ u) := by
    calc opNorm _ ≤ ∑ u ∈ Uset, opNorm _ := norm_sum_le Uset _
      _ ≤ ∑ u ∈ Uset, (a₁ u + a₂ u) * (b₁ u + b₂ u) := Finset.sum_le_sum hper_u
      _ = ∑ u ∈ Uset, (a₁ u * b₁ u + a₁ u * b₂ u + a₂ u * b₁ u + a₂ u * b₂ u) :=
          Finset.sum_congr rfl fun u _ => by ring
  refine le_trans hnorm_sum ?_
  simp only [Finset.sum_add_distrib]
  have h11 := le_trans (hsum_cs a₁ b₁ (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _))
    (mul_le_mul ha₁_sq hb₁_sq (Real.sqrt_nonneg _) hC₁₂.le)
  have h12 := le_trans (hsum_cs a₁ b₂ (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _))
    (mul_le_mul ha₁_sq hb₂_sq (Real.sqrt_nonneg _) hC₁₂.le)
  have h21 := le_trans (hsum_cs a₂ b₁ (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _))
    (mul_le_mul ha₂_sq hb₁_sq (Real.sqrt_nonneg _) hC₁₂.le)
  have h22 := le_trans (hsum_cs a₂ b₂ (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _))
    (mul_le_mul ha₂_sq hb₂_sq (Real.sqrt_nonneg _) hC₁₂.le)
  linarith

end LocalDirichletOps

/-! ### Section 4: Low-Energy Matrix-Element Bound via Lemmas 2.1 & 2.2 and Polarization -/

section LowEnergyMatrixElement

private lemma partialTrace_trNorm_le {d q : ℕ} {X Λ : Finset (Site d)} (hX : X ⊆ Λ)
    {M : Op d q Λ} (hM : M.IsHermitian) :
    trNorm (partialTrace (X := X) M) ≤ trNorm M := by
  have hP : (partialTrace (X := X) M).IsHermitian := partialTrace_isHermitian hM
  obtain ⟨U, _, _, hU1, htr⟩ := trNorm_eq_re_trace_mul_unitary hP
  rw [htr, trace_mul_partialTrace hX U M]
  have h1 := le_trans (le_abs_self _) (abs_re_trace_mul_le_opNorm_mul_trNorm (embedOp hX U) hM)
  have h2 : opNorm (embedOp hX U) ≤ 1 := le_trans (opNorm_embedOp_le hX U) hU1
  exact le_trans h1 (mul_le_of_le_one_left (trNorm_nonneg_of_herm hM) h2)

private lemma gibbsState_sub_empty_embedOp {d q : ℕ} {Λ : Finset (Site d)}
    {D : Op d q Λ} (hD : D.IsHermitian) (K : Op d q ∅) :
    gibbsState (D - embedOp (Finset.empty_subset Λ) K) = gibbsState D := by
  haveI : Nonempty (Config d q ∅) := config_nonempty_32 d q ∅
  haveI : Nonempty (Config d q Λ) := config_nonempty_32 d q Λ
  haveI : Subsingleton (Config d q ∅) := ⟨fun a b => funext fun x => False.elim (Finset.notMem_empty x.1 x.2)⟩
  let a₀ : Config d q ∅ := Classical.arbitrary _
  let c : ℂ := K a₀ a₀
  have hK : K = c • (1 : Op d q ∅) := by
    ext a b
    have ha : a = a₀ := Subsingleton.elim a a₀
    have hb : b = a₀ := Subsingleton.elim b a₀
    subst ha hb; simp [c]
  have hemb : embedOp (Finset.empty_subset Λ) K = c • (1 : Op d q Λ) := by
    rw [hK, embedOp_smul, embedOp_one]
  rw [hemb]
  have hexp : matExp (-(D - c • (1 : Op d q Λ))) = Complex.exp c • matExp (-D) := by
    have h1 : -(D - c • (1 : Op d q Λ)) = -D + c • (1 : Op d q Λ) := by abel
    rw [h1]
    unfold matExp
    have hcomm : Commute (-D) (c • (1 : Op d q Λ)) := by
      change _ * _ = _ * _; simp
    rw [Matrix.exp_add_of_commute _ _ hcomm]
    have hexp_c : NormedSpace.exp (c • (1 : Op d q Λ)) = Complex.exp c • (1 : Op d q Λ) := by
      have hdiag : c • (1 : Op d q Λ) = Matrix.diagonal (fun _ => c) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hdiag]
      change matExp (Matrix.diagonal (fun _ => c)) = _
      rw [matExp_diagonal]
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hexp_c, Matrix.mul_smul, Matrix.mul_one]
  unfold gibbsState
  rw [hexp, Matrix.trace_smul, smul_eq_mul, mul_inv, smul_smul]
  congr 1
  have hcne : Complex.exp c ≠ 0 := Complex.exp_ne_zero c
  have hZne : (matExp (-D)).trace ≠ 0 := by
    rw [matExp_neg_eq_gibbsUnnorm hD]
    obtain ⟨htr, hpos⟩ := gibbsUnnorm_trace_pos hD
    rw [htr]; exact Complex.ofReal_ne_zero.mpr hpos.ne'
  field_simp [hcne, hZne]

private lemma isAdmissibleBPlus_interactionClosure {d q r₀ : ℕ} {J : ℝ}
    (I : Interaction d q r₀ J) (Λ B : Finset (Site d)) (hB : B ⊆ Λ) :
    IsAdmissibleBPlus I Λ B (interactionClosure Λ B r₀) := by
  refine ⟨?_, Finset.filter_subset _ _, Finset.Subset.rfl, ?_⟩
  · intro b hb
    refine Finset.mem_filter.mpr ⟨hB hb, ⟨b, hb, ?_⟩⟩
    rw [(proof_core_lattice_and_coloring.1 d b b b).1]; exact Nat.zero_le r₀
  · intro Z hZ hnd hne z hz
    have hdiam : diam Z ≤ r₀ := by
      by_contra hgt; push Not at hgt; exact hne (I.term_range Z hgt)
    have hex : ∃ b ∈ Z, b ∈ B := by
      by_contra hall; push Not at hall
      exact hnd (Finset.disjoint_left.mpr hall)
    obtain ⟨b, hbZ, hbB⟩ := hex
    refine Finset.mem_filter.mpr ⟨hZ hz, ⟨b, hbB, le_trans ?_ hdiam⟩⟩
    exact Finset.le_sup (b := (b, z)) (f := fun p : Site d × Site d => l1Dist p.1 p.2)
      (Finset.mem_product.mpr ⟨hbZ, hz⟩)

private lemma ckgDirichletOn_add_smul_le {d q : ℕ} {Λ B : Finset (Site d)} (hB : B ⊆ Λ)
    {D : Op d q Λ} (hD : D.IsHermitian) (X Y : Op d q Λ) (c : ℂ) (hc : ‖c‖ = 1) :
    ckgDirichletOn hB D (X + c • Y) ≤ 2 * (ckgDirichletOn hB D X + ckgDirichletOn hB D Y) := by
  have hint_W : ∀ (z : Site d) (hz : z ∈ Λ) (u : Fin (4 ^ q)) (W : Op d q Λ),
      MeasureTheory.Integrable (fun p : ℝ × ℝ => ckgMuDensity p * (hsNorm (ckgB D hz u p.1 p.2 W)) ^ 2) := by
    intro z hz u W
    haveI : Nonempty (Config d q Λ) := config_nonempty_32 d q Λ
    have hcont : Continuous (fun p : ℝ × ℝ => ckgMuDensity p * (hsNorm (ckgB D hz u p.1 p.2 W)) ^ 2) := by
      have hmu : Continuous ckgMuDensity := by
        unfold ckgMuDensity ckgGamma
        exact (Real.continuous_exp.comp (by fun_prop)).mul
          (Continuous.inv₀ (Real.continuous_cosh.comp (continuous_const.mul continuous_fst))
            (fun p => (Real.cosh_pos _).ne'))
      have hB := continuous_ckgBLin_p hD hz u
      let evW : Matrix (Config d q Λ × Config d q Λ) (Config d q Λ × Config d q Λ) ℂ →ₗ[ℂ]
          EuclideanSpace ℂ (Config d q Λ × Config d q Λ) :=
        { toFun := fun M => Matrix.toEuclideanLin M (matToVec32 W)
          map_add' := fun M₁ M₂ => by ext a; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
          map_smul' := fun r M => by ext a; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply] }
      have hnorm : Continuous (fun p : ℝ × ℝ => hsNorm (ckgB D hz u p.1 p.2 W)) := by
        have heq : (fun p : ℝ × ℝ => hsNorm (ckgB D hz u p.1 p.2 W)) =
            fun p => ‖evW (vecMat32 (ckgBLin D hz u p.1 p.2))‖ := by
          funext p; dsimp only [evW, ckgB, LinearMap.coe_mk, AddHom.coe_mk]
          rw [toEuclideanLin_vecMat32, norm_matToVec32]
        rw [heq]; exact (evW.continuous_of_finiteDimensional.comp hB).norm
      exact hmu.mul (hnorm.pow 2)
    refine (ckgMu_dom_integrable_32.mul_const ((hsNorm W) ^ 2)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ckgMuDensity_nonneg_32 p) (sq_nonneg _)), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (ckgMuDensity_nonneg_32 p)
    have h1 := hsNorm_apply_le (ckgBLin D hz u p.1 p.2) W
    have h2 := ckgBLin_norm_uniform hD hz u p.1 p.2
    have h3 : hsNorm (ckgB D hz u p.1 p.2 W) ≤
        ckgFilterConst * (1 + Real.exp (p.2 / 2 + 1 / 4)) * hsNorm W :=
      le_trans h1 (mul_le_mul_of_nonneg_right h2 (hsNorm_nonneg_mat W))
    have := pow_le_pow_left₀ (hsNorm_nonneg_mat _) h3 2
    rwa [mul_pow] at this
  unfold ckgDirichletOn ckgDirichletSite
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  have hpt : ∀ p : ℝ × ℝ,
      ckgMuDensity p * (hsNorm (ckgB D (hB z.2) u p.1 p.2 (X + c • Y))) ^ 2 ≤
        2 * (ckgMuDensity p * (hsNorm (ckgB D (hB z.2) u p.1 p.2 X)) ^ 2 +
             ckgMuDensity p * (hsNorm (ckgB D (hB z.2) u p.1 p.2 Y)) ^ 2) := fun p => by
    have hlin : ckgB D (hB z.2) u p.1 p.2 (X + c • Y) =
        ckgB D (hB z.2) u p.1 p.2 X + c • ckgB D (hB z.2) u p.1 p.2 Y := by
      unfold ckgB; rw [map_add, map_smul]
    have htri : hsNorm (ckgB D (hB z.2) u p.1 p.2 (X + c • Y)) ≤
        hsNorm (ckgB D (hB z.2) u p.1 p.2 X) + hsNorm (ckgB D (hB z.2) u p.1 p.2 Y) := by
      rw [hlin]
      exact le_trans (hsNorm_add_le _ _) (by rw [hsNorm_smul, hc, one_mul])
    have hsq : (hsNorm (ckgB D (hB z.2) u p.1 p.2 (X + c • Y))) ^ 2 ≤
        2 * ((hsNorm (ckgB D (hB z.2) u p.1 p.2 X)) ^ 2 + (hsNorm (ckgB D (hB z.2) u p.1 p.2 Y)) ^ 2) := by
      nlinarith [sq_nonneg (hsNorm (ckgB D (hB z.2) u p.1 p.2 X) - hsNorm (ckgB D (hB z.2) u p.1 p.2 Y)),
        hsNorm_nonneg_mat (ckgB D (hB z.2) u p.1 p.2 (X + c • Y)),
        hsNorm_nonneg_mat (ckgB D (hB z.2) u p.1 p.2 X),
        hsNorm_nonneg_mat (ckgB D (hB z.2) u p.1 p.2 Y)]
    have := mul_le_mul_of_nonneg_left hsq (ckgMuDensity_nonneg_32 p)
    linarith
  have hint_sum : MeasureTheory.Integrable (fun p : ℝ × ℝ =>
      2 * (ckgMuDensity p * (hsNorm (ckgB D (hB z.2) u p.1 p.2 X)) ^ 2 +
           ckgMuDensity p * (hsNorm (ckgB D (hB z.2) u p.1 p.2 Y)) ^ 2)) :=
    ((hint_W z.1 (hB z.2) u X).add (hint_W z.1 (hB z.2) u Y)).const_mul 2
  have h1 := MeasureTheory.integral_mono (hint_W z.1 (hB z.2) u (X + c • Y)) hint_sum hpt
  have h2 : ∫ p : ℝ × ℝ, 2 * (ckgMuDensity p * (hsNorm (ckgB D (hB z.2) u p.1 p.2 X)) ^ 2 +
      ckgMuDensity p * (hsNorm (ckgB D (hB z.2) u p.1 p.2 Y)) ^ 2) =
      2 * ((∫ p : ℝ × ℝ, ckgMuDensity p * (hsNorm (ckgB D (hB z.2) u p.1 p.2 X)) ^ 2) +
           (∫ p : ℝ × ℝ, ckgMuDensity p * (hsNorm (ckgB D (hB z.2) u p.1 p.2 Y)) ^ 2)) := by
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_add (hint_W z.1 (hB z.2) u X) (hint_W z.1 (hB z.2) u Y)]
  linarith

private lemma ckgDirichletOn_smul_real {d q : ℕ} {Λ B : Finset (Site d)} (hB : B ⊆ Λ)
    (D : Op d q Λ) (r : ℝ) (Y : Op d q Λ) :
    ckgDirichletOn hB D ((r : ℂ) • Y) = r ^ 2 * ckgDirichletOn hB D Y := by
  unfold ckgDirichletOn ckgDirichletSite
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← MeasureTheory.integral_const_mul]
  congr 1; funext p
  unfold ckgB; rw [map_smul, hsNorm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring

private lemma poly_ball_exp_absorb_32 (d : ℕ) (a α : ℝ) (ha : 0 ≤ a) (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, ((2 * R + 1) ^ d : ℝ) ^ a * Real.exp (-α * (R : ℝ)) ≤ C := by
  let m : ℕ := Nat.ceil a
  let k : ℕ := d * m
  let β : ℝ := α / 2
  have hβ : 0 < β := half_pos hα
  let C : ℝ := ((Nat.factorial k : ℝ) / β ^ k) * Real.exp β
  refine ⟨C, by positivity, fun R => ?_⟩
  have hge1 : (1 : ℝ) ≤ ((2 * R + 1) ^ d : ℝ) := by
    exact_mod_cast (one_le_pow₀ (by omega : 1 ≤ 2 * R + 1) (n := d))
  have hrpow : ((2 * R + 1) ^ d : ℝ) ^ a ≤ ((2 * R + 1) ^ d : ℝ) ^ (m : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hge1 (Nat.le_ceil a)
  have hfact := Real.pow_div_factorial_le_exp (β * (2 * (R : ℝ) + 1)) (by positivity) k
  rw [mul_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial k : ℝ))] at hfact
  have hpow : (2 * (R : ℝ) + 1) ^ k ≤ ((Nat.factorial k : ℝ) / β ^ k) * Real.exp (β * (2 * (R : ℝ) + 1)) := by
    calc (2 * (R : ℝ) + 1) ^ k = (β ^ k * (2 * (R : ℝ) + 1) ^ k) / β ^ k := by field_simp
      _ ≤ (Real.exp (β * (2 * (R : ℝ) + 1)) * (Nat.factorial k : ℝ)) / β ^ k :=
          div_le_div_of_nonneg_right hfact (by positivity)
      _ = ((Nat.factorial k : ℝ) / β ^ k) * Real.exp (β * (2 * (R : ℝ) + 1)) := by ring
  have hexp : Real.exp (β * (2 * (R : ℝ) + 1)) * Real.exp (-α * (R : ℝ)) = Real.exp β := by
    rw [← Real.exp_add]; congr 1; dsimp only [β]; ring
  calc ((2 * R + 1) ^ d : ℝ) ^ a * Real.exp (-α * (R : ℝ))
      ≤ ((2 * R + 1) ^ d : ℝ) ^ (m : ℝ) * Real.exp (-α * (R : ℝ)) :=
        mul_le_mul_of_nonneg_right hrpow (Real.exp_pos _).le
    _ = ((2 * (R : ℝ) + 1) ^ k) * Real.exp (-α * (R : ℝ)) := by
        rw [Real.rpow_natCast]; congr 1; push_cast; rw [← pow_mul]
    _ ≤ (((Nat.factorial k : ℝ) / β ^ k) * Real.exp (β * (2 * (R : ℝ) + 1))) * Real.exp (-α * (R : ℝ)) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = C := by dsimp only [C]; rw [mul_assoc, hexp]

set_option maxHeartbeats 1200000 in
/-- **Low-Energy Matrix-Element Bound (`‖Q_R ∘ M ∘ Q_R‖_{2→2} ≤ C_low * exp(-c_low * R)`):**
combines Lemma 2.1, Lemma 2.2, `hwFilter_half_ball_cut`, and 4-term polarization. -/
private lemma superOpHSNorm_Q_M_Q_le {d q r₀ : ℕ} {J : ℝ} (hJ : 0 ≤ J)
    (Fam : SystemFamily d q r₀ J)
    (LR : LiebRobinsonInputs d q r₀ J) (FA : ClassicalFourierInputs)
    (QI : QuantumInfoInputs d q) (SF : SpectralFlowInputs)
    (CDL : CitedCKGAndCDL d q r₀ J) (hScreen : HasExpScreening Fam) :
    ∃ (a₀ : ℝ) (R_min : ℕ) (C_low c_low : ℝ),
      0 < a₀ ∧ 2 ≤ R_min ∧ r₀ ≤ R_min / 2 ∧ 0 < C_low ∧ 0 < c_low ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
        ∀ (x : Site d) (hx : x ∈ Λ) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
          (R : ℕ), R_min ≤ R →
          let D := partialInsertionHam I Λ x s
          let B := ball Λ x R
          let α := (1 / 2 : ℝ) * Real.exp (-2 * a₀ * (R : ℝ) ^ (6 * d))
          let Q := superOpQ (ballDirOp D (Finset.filter_subset (fun y => l1Dist x y ≤ R) Λ)) α
          let M := derivGenM (inducedHam I Λ - incidentTerms I Λ x) (incidentTerms I Λ x) s
          superOpHSNorm (Q.comp (M.comp Q)) ≤ C_low * Real.exp (-c_low * (R : ℝ)) := by
  have hd1 : 1 ≤ d := Fam.hd
  obtain ⟨c₂₁, c₀, L₀, hc₂₁, hc₀, hL₀, hL21⟩ := proof_lem_2_1_local_logarithm_test (d := d) (q := q) (r₀ := r₀) (J := J) LR FA QI CDL
  obtain ⟨C₂₂, c₂₂, a₂₂, hC₂₂, hc₂₂, ha₂₂, hL22⟩ := lem_2_2_one_insertion_proved Fam LR SF hScreen r₀ J hJ
  obtain ⟨C_H, c_H, hC_H, hc_H, hHW_cut⟩ := hwFilter_half_ball_cut LR FA
  let a₀ : ℝ := ((3 : ℝ) ^ d / c₀) ^ 6 + 1
  have ha₀ : 0 < a₀ := by positivity
  let R_min : ℕ := max 2 (max (2 * r₀ + 2) (Nat.ceil (L₀ * c₀ / (3 : ℝ) ^ d) + 2))
  have hRmin_ge2 : 2 ≤ R_min := le_max_left _ _
  have hRmin_r0 : r₀ ≤ R_min / 2 := by
    have h1 : 2 * r₀ + 2 ≤ R_min := le_trans (le_max_left _ _) (le_max_right _ _)
    omega
  obtain ⟨C_poly, hC_poly, hpoly⟩ := poly_ball_exp_absorb_32 d a₂₂ (c₂₂ / 4) ha₂₂ (by positivity)
  let c_m : ℝ := min a₀ (min (c₂₁ * ((3 : ℝ) ^ d / c₀)) (c₂₂ / 4))
  have hc_m : 0 < c_m := lt_min ha₀ (lt_min (by positivity) (by positivity))
  let C_m : ℝ := 2 + 4 * (1 + C₂₂ * C_poly * Real.exp (c₂₂ / 2))
  have hC_m : 0 < C_m := by positivity
  let c_low : ℝ := min c_m (c_H / 2)
  have hc_low : 0 < c_low := lt_min hc_m (half_pos hc_H)
  let C_low : ℝ := C_H * Real.exp (c_H / 2) + (J + C_H) * C_m + 1
  have hC_low : 0 < C_low := by positivity
  refine ⟨a₀, R_min, C_low, c_low, ha₀, hRmin_ge2, hRmin_r0, hC_low, hc_low, ?_⟩
  intro I Λ hFam x hx s hs R hR
  dsimp only
  haveI : Nonempty (Config d q Λ) := config_nonempty_32 d q Λ
  let D := partialInsertionHam I Λ x s
  let D₀ := inducedHam I Λ - incidentTerms I Λ x
  let Vx := incidentTerms I Λ x
  have hD_eq : D = D₀ + (s : ℂ) • Vx := by
    unfold D D₀ Vx partialInsertionHam
    ext a b; simp [Complex.ofReal_sub]; ring
  have hD_herm : D.IsHermitian := partialInsertionHam_isHermitian I Λ x s
  let B := ball Λ x R
  have hB : B ⊆ Λ := Finset.filter_subset _ _
  let B_in := ball Λ x (R / 2)
  have hBin : B_in ⊆ Λ := Finset.filter_subset _ _
  have hR_ge2 : 2 ≤ R := le_trans hRmin_ge2 hR
  have hR2_r0 : r₀ ≤ R / 2 := le_trans hRmin_r0 (Nat.div_le_div_right hR)
  let α := (1 / 2 : ℝ) * Real.exp (-2 * a₀ * (R : ℝ) ^ (6 * d))
  have hα_pos : 0 < α := by positivity
  let A_B := ballDirOp D hB
  let Q := superOpQ A_B α
  let M := derivGenM D₀ Vx s
  have hAB_props := ballDirOp_props hD_herm hB
  obtain ⟨hQ_sa, _, hQ_norm, _, hQAQ, _, _⟩ := superOpQP_props hAB_props.1 hα_pos
  -- Step 1: Marginal closeness for any `z` with `hsNorm z ≤ 2` and `ckgDirichletOn hB D z ≤ 2 * α`
  have hmarg : ∀ z : Op d q Λ, hsNorm z ≤ 2 → ckgDirichletOn hB D z ≤ 2 * α →
      trNorm (partialTrace (X := B_in) (z * zᴴ - (((hsNorm z) ^ 2 : ℝ) : ℂ) • gibbsState D)) ≤
        C_m * Real.exp (-c_m * (R : ℝ)) := by
    intro z hz_norm hz_dir
    let τ : ℝ := Real.exp (-a₀ * (R : ℝ) ^ (6 * d) / 2)
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
    have hRpow_ge : (R : ℝ) ≤ (R : ℝ) ^ (6 * d) := by
      calc (R : ℝ) = (R : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (R : ℝ) ^ (6 * d) := pow_le_pow_right₀ hR1 (by omega)
    by_cases hsmall : hsNorm z ≤ τ
    · have h1 : (z * zᴴ).PosSemidef := by
        simpa using Matrix.posSemidef_conjTranspose_mul_self zᴴ
      have h2 : ((((hsNorm z) ^ 2 : ℝ) : ℂ) • gibbsState D).PosSemidef := by
        have heq : (((hsNorm z) ^ 2 : ℝ) : ℂ) • gibbsState D = ((hsNorm z) ^ 2 : ℝ) • gibbsState D := by
          ext a b; simp [Complex.real_smul]
        rw [heq]; exact (gibbsState_isState hD_herm).1.smul (sq_nonneg (hsNorm z))
      have htr_z : trNorm (z * zᴴ) = (hsNorm z) ^ 2 := by
        rw [trNorm_posSemidef_eq_trace h1, Matrix.trace_mul_comm, ← hsNorm_sq]
      have htr_σ : trNorm ((((hsNorm z) ^ 2 : ℝ) : ℂ) • gibbsState D) = (hsNorm z) ^ 2 := by
        rw [trNorm_posSemidef_eq_trace h2, Matrix.trace_smul, (gibbsState_isState hD_herm).2,
          smul_eq_mul, mul_one, Complex.ofReal_re]
      have hτ2 : τ ^ 2 ≤ Real.exp (-c_m * (R : ℝ)) := by
        dsimp only [τ]; rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
        have hcm_a : c_m ≤ a₀ := min_le_left _ _
        have : (2 : ℕ) * (-a₀ * (R : ℝ) ^ (6 * d) / 2) = -a₀ * (R : ℝ) ^ (6 * d) := by push_cast; ring
        rw [this]; nlinarith
      calc trNorm (partialTrace (X := B_in) (z * zᴴ - (((hsNorm z) ^ 2 : ℝ) : ℂ) • gibbsState D))
          ≤ trNorm (z * zᴴ - (((hsNorm z) ^ 2 : ℝ) : ℂ) • gibbsState D) :=
            partialTrace_trNorm_le hBin (h1.isHermitian.sub h2.isHermitian)
        _ ≤ trNorm (z * zᴴ) + trNorm ((((hsNorm z) ^ 2 : ℝ) : ℂ) • gibbsState D) :=
            trNorm_sub_le h1.isHermitian h2.isHermitian
        _ = 2 * (hsNorm z) ^ 2 := by rw [htr_z, htr_σ]; ring
        _ ≤ 2 * τ ^ 2 := by nlinarith [hsNorm_nonneg_mat z, hsmall]
        _ ≤ 2 * Real.exp (-c_m * (R : ℝ)) := mul_le_mul_of_nonneg_left hτ2 zero_le_two
        _ ≤ C_m * Real.exp (-c_m * (R : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            dsimp only [C_m]; linarith [show 0 ≤ 4 * (1 + C₂₂ * C_poly * Real.exp (c₂₂ / 2)) by positivity]
    · push Not at hsmall
      have hz_pos : 0 < hsNorm z := lt_trans (Real.exp_pos _) hsmall
      let zhat : Op d q Λ := (((hsNorm z)⁻¹ : ℝ) : ℂ) • z
      have hzhat_norm : hsNorm zhat = 1 := by
        dsimp only [zhat]; rw [hsNorm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hz_pos), inv_mul_cancel₀ hz_pos.ne']
      let L : ℝ := (3 : ℝ) ^ d * (R : ℝ) ^ d / c₀
      have hL_ge : L₀ ≤ L := by
        have h1 : L₀ * c₀ / (3 : ℝ) ^ d ≤ (R : ℝ) := by
          have hna : Nat.ceil (L₀ * c₀ / (3 : ℝ) ^ d) ≤ R :=
            le_trans (by omega : Nat.ceil (L₀ * c₀ / (3 : ℝ) ^ d) ≤ Nat.ceil (L₀ * c₀ / (3 : ℝ) ^ d) + 2)
              (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR)
          exact le_trans (Nat.le_ceil _) (by exact_mod_cast hna)
        have hR_le_Rd : (R : ℝ) ≤ (R : ℝ) ^ d := by
          calc (R : ℝ) = (R : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (R : ℝ) ^ d := pow_le_pow_right₀ hR1 hd1
        have h2 : L₀ * c₀ ≤ (3 : ℝ) ^ d * (R : ℝ) ^ d := by
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ d)).mp (le_trans h1 hR_le_Rd)
          linarith
        dsimp only [L]; rw [le_div_iff₀ hc₀]; exact h2
      have hB_card_ge1 : 1 ≤ B.card :=
        Finset.one_le_card.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, by rw [(proof_core_lattice_and_coloring.1 d x x x).1]; exact Nat.zero_le R⟩⟩
      have hB_card_le : (B.card : ℝ) ≤ c₀ * L := by
        have h1 : B.card ≤ (2 * R + 1) ^ d := proof_core_lattice_and_coloring.2.2.1 d Λ x R
        have h2 : (2 * R + 1) ^ d ≤ (3 * R) ^ d := Nat.pow_le_pow_left (by omega) d
        have h3 : (B.card : ℝ) ≤ ((3 * R) ^ d : ℝ) := by exact_mod_cast le_trans h1 h2
        have h4 : c₀ * L = (3 : ℝ) ^ d * (R : ℝ) ^ d := by dsimp only [L]; field_simp [hc₀.ne']
        rw [h4]; simpa [mul_pow] using h3
      have hL6_le : L ^ 6 ≤ a₀ * (R : ℝ) ^ (6 * d) := by
        have hL_eq : L ^ 6 = ((3 : ℝ) ^ d / c₀) ^ 6 * (R : ℝ) ^ (6 * d) := by
          dsimp only [L]; rw [show (3 : ℝ) ^ d * (R : ℝ) ^ d / c₀ = ((3 : ℝ) ^ d / c₀) * (R : ℝ) ^ d by ring,
            mul_pow, ← pow_mul, mul_comm d 6]
        rw [hL_eq]; dsimp only [a₀]
        have : 0 ≤ (R : ℝ) ^ (6 * d) := by positivity
        nlinarith
      let Is := scaleIncidentInteraction I x s hs
      have hD_Is : D = inducedHam Is Λ := (inducedHam_scaleIncidentInteraction I Λ x s hs).symm
      have hzhat_dir : ckgDirichletOn hB (inducedHam Is Λ) zhat ≤ Real.exp (-(L ^ 6)) := by
        rw [← hD_Is]
        dsimp only [zhat]
        rw [ckgDirichletOn_smul_real hB D (hsNorm z)⁻¹ z]
        have hinv_le : ((hsNorm z)⁻¹) ^ 2 ≤ (τ⁻¹) ^ 2 :=
          pow_le_pow_left₀ (inv_nonneg.mpr hz_pos.le) (inv_anti₀ (Real.exp_pos _) hsmall.le) 2
        have h2α : (τ⁻¹) ^ 2 * (2 * α) = Real.exp (-a₀ * (R : ℝ) ^ (6 * d)) := by
          dsimp only [τ, α]
          rw [← Real.exp_neg, ← Real.exp_nat_mul]
          have : (2 : ℕ) * -(-a₀ * (R : ℝ) ^ (6 * d) / 2) = a₀ * (R : ℝ) ^ (6 * d) := by push_cast; ring
          rw [this]; ring_nf; rw [← Real.exp_add]; congr 1; ring
        calc ((hsNorm z)⁻¹) ^ 2 * ckgDirichletOn hB D z
            ≤ (τ⁻¹) ^ 2 * (2 * α) :=
              mul_le_mul hinv_le hz_dir (Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun u _ =>
                MeasureTheory.integral_nonneg fun p => mul_nonneg (ckgMuDensity_nonneg_32 p) (sq_nonneg _))
                (sq_nonneg _)
          _ = Real.exp (-a₀ * (R : ℝ) ^ (6 * d)) := h2α
          _ ≤ Real.exp (-(L ^ 6)) := Real.exp_le_exp.mpr (by linarith)
      -- Apply Lemma 2.1 to `(Is, Λ, B, interactionClosure Λ B r₀, L, zhat)`!
      obtain ⟨_, K, hK_herm, hL21_bd⟩ := hL21 Is Λ B (interactionClosure Λ B r₀) hB
        (isAdmissibleBPlus_interactionClosure Is Λ B hB) L zhat hL_ge hB_card_ge1 hB_card_le
        hzhat_norm hzhat_dir
      rw [← hD_Is] at hL21_bd
      have hpart1 : trNorm (partialTrace (X := B_in) (zhat * zhatᴴ - gibbsState (D - embedOp Finset.sdiff_subset K))) ≤
          Real.exp (-c₂₁ * L) := by
        have hH1 : (zhat * zhatᴴ - gibbsState (D - embedOp Finset.sdiff_subset K)).IsHermitian :=
          (show (zhat * zhatᴴ).PosSemidef by simpa using Matrix.posSemidef_conjTranspose_mul_self zhatᴴ).isHermitian.sub
            (gibbsState_isState (hD_herm.sub (embedOp_isHermitian Finset.sdiff_subset hK_herm))).1.isHermitian
        exact le_trans (partialTrace_trNorm_le hBin hH1) hL21_bd
      -- Apply Lemma 2.2 (or empty-exterior invariance) to compare `gibbsState (D - embedOp K)` with `gibbsState D`!
      have hpart2 : trNorm (partialTrace (X := B_in) (gibbsState (D - embedOp Finset.sdiff_subset K) - gibbsState D)) ≤
          C₂₂ * C_poly * Real.exp (c₂₂ / 2) * Real.exp (-c_m * (R : ℝ)) := by
        by_cases hEne : (Λ \ B).Nonempty
        · obtain ⟨V₀, hV₀_h, hV₀_n, hVx_eq, _⟩ := incidentTerms_supported_ball I Λ x
          have hDs_eq : inducedHam I Λ + (((s - 1 : ℝ) : ℂ)) • embedOp (Finset.filter_subset _ _) V₀ = D := by
            unfold D partialInsertionHam; rw [hVx_eq]; ext a b; simp [Complex.ofReal_sub]; ring
          have hs1 : |s - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have hBin_ne : B_in.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, by rw [(proof_core_lattice_and_coloring.1 d x x x).1]; exact Nat.zero_le _⟩⟩
          have hDisj : Disjoint B_in (Λ \ B) := Finset.disjoint_left.mpr fun w hw1 hw2 => by
            have h1 : l1Dist x w ≤ R / 2 := (Finset.mem_filter.mp hw1).2
            have h2 : w ∉ B := (Finset.mem_sdiff.mp hw2).2
            exact h2 (Finset.mem_filter.mpr ⟨hBin hw1, by omega⟩)
          have hdist : R / 2 ≤ setDist B_in (Λ \ B) := by
            obtain ⟨w, hw1, e, he2, hwe⟩ := (proof_core_lattice_and_coloring.2.1 d B_in (Λ \ B) hBin_ne hEne).2
            rw [← hwe]
            have hxw : l1Dist x w ≤ R / 2 := (Finset.mem_filter.mp hw1).2
            have hxe : R < l1Dist x e := by
              by_contra hle; push Not at hle
              exact (Finset.mem_sdiff.mp he2).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he2).1, hle⟩)
            have htri := (proof_core_lattice_and_coloring.1 d x w e).2.2.1
            omega
          have hscr := hL22 I Λ hFam x hx V₀ (s - 1) hV₀_h hV₀_n hs1 B_in (Λ \ B) hBin Finset.sdiff_subset
            hBin_ne hEne hDisj (-K) hK_herm.neg
          dsimp only at hscr
          rw [hDs_eq] at hscr
          have hsubK : D + embedOp Finset.sdiff_subset (-K) = D - embedOp Finset.sdiff_subset K := by
            have hneg : embedOp Finset.sdiff_subset (-K) = -embedOp Finset.sdiff_subset K := by
              simpa using embedOp_smul Finset.sdiff_subset (-1 : ℂ) K
            rw [hneg, sub_eq_add_neg]
          rw [hsubK] at hscr
          have hcard_le : (B_in.card : ℝ) ^ a₂₂ ≤ ((2 * R + 1) ^ d : ℝ) ^ a₂₂ := by
            apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ ha₂₂
            have h1 := proof_core_lattice_and_coloring.2.2.1 d Λ x (R / 2)
            have h2 : (2 * (R / 2) + 1) ^ d ≤ (2 * R + 1) ^ d := Nat.pow_le_pow_left (by omega) d
            exact_mod_cast le_trans h1 h2
          have hexp_d : Real.exp (-c₂₂ * (setDist B_in (Λ \ B) : ℝ)) ≤
              Real.exp (c₂₂ / 2) * Real.exp (-(c₂₂ / 4) * (R : ℝ)) * Real.exp (-c_m * (R : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.mpr
            have hRhalf : ((R : ℝ) - 1) / 2 ≤ (setDist B_in (Λ \ B) : ℝ) := by
              have hnat : R ≤ 2 * (R / 2) + 1 := by omega
              have h1 : (R : ℝ) ≤ 2 * ((R / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
              have h2 : ((R / 2 : ℕ) : ℝ) ≤ (setDist B_in (Λ \ B) : ℝ) := by exact_mod_cast hdist
              linarith
            have hcm_le : c_m ≤ c₂₂ / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
            nlinarith [Nat.cast_nonneg (α := ℝ) R]
          calc trNorm (partialTrace (X := B_in) (gibbsState (D - embedOp Finset.sdiff_subset K) - gibbsState D))
              ≤ C₂₂ * (B_in.card : ℝ) ^ a₂₂ * Real.exp (-c₂₂ * (setDist B_in (Λ \ B) : ℝ)) := hscr
            _ ≤ C₂₂ * ((2 * R + 1) ^ d : ℝ) ^ a₂₂ *
                  (Real.exp (c₂₂ / 2) * Real.exp (-(c₂₂ / 4) * (R : ℝ)) * Real.exp (-c_m * (R : ℝ))) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hcard_le hC₂₂.le) hexp_d
                  (Real.exp_pos _).le (by positivity)
            _ = C₂₂ * Real.exp (c₂₂ / 2) *
                  (((2 * R + 1) ^ d : ℝ) ^ a₂₂ * Real.exp (-(c₂₂ / 4) * (R : ℝ))) * Real.exp (-c_m * (R : ℝ)) := by ring
            _ ≤ C₂₂ * Real.exp (c₂₂ / 2) * C_poly * Real.exp (-c_m * (R : ℝ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpoly R) (by positivity)) (Real.exp_pos _).le
            _ = C₂₂ * C_poly * Real.exp (c₂₂ / 2) * Real.exp (-c_m * (R : ℝ)) := by ring
        · have hemp : Λ \ B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hEne
          have heq_gs : gibbsState (D - embedOp Finset.sdiff_subset K) = gibbsState D := by
            have : ∀ (E : Finset (Site d)) (h : E = ∅) (hE : E ⊆ Λ) (K' : Op d q E),
                gibbsState (D - embedOp hE K') = gibbsState D := by
              rintro E rfl hE K'; exact gibbsState_sub_empty_embedOp hD_herm K'
            exact this (Λ \ B) hemp Finset.sdiff_subset K
          rw [heq_gs, sub_self]
          have hpt0 : partialTrace (X := B_in) (0 : Op d q Λ) = 0 := by ext a b; simp [partialTrace]
          rw [hpt0, show trNorm (0 : Op d q B_in) = 0 by simp [trNorm]]
          positivity
      have hexp_L : Real.exp (-c₂₁ * L) ≤ Real.exp (-c_m * (R : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hcm_le : c_m ≤ c₂₁ * ((3 : ℝ) ^ d / c₀) := le_trans (min_le_right _ _) (min_le_left _ _)
        have hR_le_Rd : (R : ℝ) ≤ (R : ℝ) ^ d := by
          calc (R : ℝ) = (R : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (R : ℝ) ^ d := pow_le_pow_right₀ hR1 hd1
        have hL_ge_R : ((3 : ℝ) ^ d / c₀) * (R : ℝ) ≤ L := by
          rw [show L = ((3 : ℝ) ^ d / c₀) * (R : ℝ) ^ d by dsimp only [L]; ring]
          exact mul_le_mul_of_nonneg_left hR_le_Rd (by positivity)
        nlinarith [hc₂₁]
      have htri_hat : trNorm (partialTrace (X := B_in) (zhat * zhatᴴ - gibbsState D)) ≤
          (1 + C₂₂ * C_poly * Real.exp (c₂₂ / 2)) * Real.exp (-c_m * (R : ℝ)) := by
        have hsp : partialTrace (X := B_in) (zhat * zhatᴴ - gibbsState D) =
            partialTrace (X := B_in) (zhat * zhatᴴ - gibbsState (D - embedOp Finset.sdiff_subset K)) +
            partialTrace (X := B_in) (gibbsState (D - embedOp Finset.sdiff_subset K) - gibbsState D) := by
          rw [← partialTrace_add]; congr 1; abel
        rw [hsp]
        have hH1 : (partialTrace (X := B_in) (zhat * zhatᴴ - gibbsState (D - embedOp Finset.sdiff_subset K))).IsHermitian :=
          partialTrace_isHermitian ((show (zhat * zhatᴴ).PosSemidef by simpa using Matrix.posSemidef_conjTranspose_mul_self zhatᴴ).isHermitian.sub
            (gibbsState_isState (hD_herm.sub (embedOp_isHermitian Finset.sdiff_subset hK_herm))).1.isHermitian)
        have hH2 : (partialTrace (X := B_in) (gibbsState (D - embedOp Finset.sdiff_subset K) - gibbsState D)).IsHermitian :=
          partialTrace_isHermitian ((gibbsState_isState (hD_herm.sub (embedOp_isHermitian Finset.sdiff_subset hK_herm))).1.isHermitian.sub
            (gibbsState_isState hD_herm).1.isHermitian)
        calc trNorm _ ≤ trNorm (partialTrace (X := B_in) (zhat * zhatᴴ - gibbsState (D - embedOp Finset.sdiff_subset K))) +
                trNorm (partialTrace (X := B_in) (gibbsState (D - embedOp Finset.sdiff_subset K) - gibbsState D)) :=
              trNorm_add_le_herm hH1 hH2
          _ ≤ Real.exp (-c_m * (R : ℝ)) + C₂₂ * C_poly * Real.exp (c₂₂ / 2) * Real.exp (-c_m * (R : ℝ)) :=
              add_le_add (le_trans hpart1 hexp_L) hpart2
          _ = (1 + C₂₂ * C_poly * Real.exp (c₂₂ / 2)) * Real.exp (-c_m * (R : ℝ)) := by ring
      -- Scale back from `zhat` to `z = (hsNorm z) • zhat`!
      have hscale : partialTrace (X := B_in) (z * zᴴ - (((hsNorm z) ^ 2 : ℝ) : ℂ) • gibbsState D) =
          (((hsNorm z) ^ 2 : ℝ) : ℂ) • partialTrace (X := B_in) (zhat * zhatᴴ - gibbsState D) := by
        have hzz : z * zᴴ = (((hsNorm z) ^ 2 : ℝ) : ℂ) • (zhat * zhatᴴ) := by
          dsimp only [zhat]
          rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
            Complex.star_def, Complex.conj_ofReal]
          have h1 : (((hsNorm z) ^ 2 : ℝ) : ℂ) * (((hsNorm z)⁻¹ : ℝ) : ℂ) * (((hsNorm z)⁻¹ : ℝ) : ℂ) = 1 := by
            norm_cast; field_simp [hz_pos.ne']
          rw [h1, one_smul]
        rw [hzz, ← smul_sub]
        ext a b; simp [partialTrace, Finset.sum_sub_distrib, Finset.mul_sum, mul_sub]
      rw [hscale]
      have hHhat : (partialTrace (X := B_in) (zhat * zhatᴴ - gibbsState D)).IsHermitian :=
        partialTrace_isHermitian ((show (zhat * zhatᴴ).PosSemidef by simpa using Matrix.posSemidef_conjTranspose_mul_self zhatᴴ).isHermitian.sub
          (gibbsState_isState hD_herm).1.isHermitian)
      have htr_smul : ∀ (r : ℝ) (M : Op d q B_in), 0 ≤ r → M.IsHermitian →
          trNorm ((r : ℂ) • M) = r * trNorm M := by
        intro r M hr hM
        have hM_sm : ((r : ℂ) • M).IsHermitian := by
          change ((r : ℂ) • M)ᴴ = _; rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hM.eq]
        obtain ⟨U, _, _, hU1, htr1⟩ := trNorm_eq_re_trace_mul_unitary hM_sm
        obtain ⟨V, _, _, hV1, htr2⟩ := trNorm_eq_re_trace_mul_unitary hM
        apply le_antisymm
        · rw [htr1, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          have h1 := le_trans (le_abs_self _) (abs_re_trace_mul_le_opNorm_mul_trNorm U hM)
          exact mul_le_mul_of_nonneg_left (le_trans h1 (mul_le_of_le_one_left (trNorm_nonneg_of_herm hM) hU1)) hr
        · have h1 := le_trans (le_abs_self _) (abs_re_trace_mul_le_opNorm_mul_trNorm V hM_sm)
          have h2 : Complex.re (V * ((r : ℂ) • M)).trace = r * trNorm M := by
            rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, htr2]
          rw [h2] at h1
          exact le_trans h1 (mul_le_of_le_one_left (trNorm_nonneg_of_herm hM_sm) hV1)
      rw [htr_smul ((hsNorm z) ^ 2) _ (sq_nonneg _) hHhat]
      have hzsq : (hsNorm z) ^ 2 ≤ 4 := by nlinarith [hsNorm_nonneg_mat z, hz_norm]
      have hC_ge : 4 * (1 + C₂₂ * C_poly * Real.exp (c₂₂ / 2)) ≤ C_m := by
        dsimp only [C_m]; linarith
      calc (hsNorm z) ^ 2 * trNorm (partialTrace (X := B_in) (zhat * zhatᴴ - gibbsState D))
          ≤ 4 * ((1 + C₂₂ * C_poly * Real.exp (c₂₂ / 2)) * Real.exp (-c_m * (R : ℝ))) :=
            mul_le_mul hzsq htri_hat (trNorm_nonneg_of_herm hHhat) (by norm_num)
        _ = (4 * (1 + C₂₂ * C_poly * Real.exp (c₂₂ / 2))) * Real.exp (-c_m * (R : ℝ)) := by ring
        _ ≤ C_m * Real.exp (-c_m * (R : ℝ)) := mul_le_mul_of_nonneg_right hC_ge (Real.exp_pos _).le
  -- Step 2: 4-term polarization bound for `‖(embedOp hBin H_in * (v * uᴴ)).trace‖`
  have hpol : ∀ (H_in : Op d q B_in), H_in.IsHermitian → (embedOp hBin H_in * gibbsState D).trace = 0 →
      ∀ (u v : Op d q Λ), hsNorm u ≤ 1 → hsNorm v ≤ 1 →
        ckgDirichletOn hB D u ≤ α / 2 → ckgDirichletOn hB D v ≤ α / 2 →
        ‖(embedOp hBin H_in * (v * uᴴ)).trace‖ ≤ opNorm H_in * C_m * Real.exp (-c_m * (R : ℝ)) := by
    intro H_in _ hHtr0 u v hu hv hdu hdv
    let z₁ := v + u
    let z₂ := v - u
    let z₃ := v + Complex.I • u
    let z₄ := v - Complex.I • u
    have h4 : (4 : ℂ) • (v * uᴴ - hsInner u v • gibbsState D) =
        (z₁ * z₁ᴴ - (((hsNorm z₁) ^ 2 : ℝ) : ℂ) • gibbsState D) -
        (z₂ * z₂ᴴ - (((hsNorm z₂) ^ 2 : ℝ) : ℂ) • gibbsState D) +
        Complex.I • (z₃ * z₃ᴴ - (((hsNorm z₃) ^ 2 : ℝ) : ℂ) • gibbsState D) -
        Complex.I • (z₄ * z₄ᴴ - (((hsNorm z₄) ^ 2 : ℝ) : ℂ) • gibbsState D) := by
      have hpol_mat : (4 : ℂ) • (v * uᴴ) =
          z₁ * z₁ᴴ - z₂ * z₂ᴴ + Complex.I • (z₃ * z₃ᴴ) - Complex.I • (z₄ * z₄ᴴ) := by
        dsimp only [z₁, z₂, z₃, z₄]
        ext a b
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_sub, Matrix.sub_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
          Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Complex.star_def,
          Complex.conj_I, smul_eq_mul]
        linear_combination 2 * ((v * uᴴ) a b - (u * vᴴ) a b) * Complex.I_sq
      have hpol_sc : (4 : ℂ) * hsInner u v =
          (((hsNorm z₁) ^ 2 : ℝ) : ℂ) - (((hsNorm z₂) ^ 2 : ℝ) : ℂ) +
          Complex.I * (((hsNorm z₃) ^ 2 : ℝ) : ℂ) - Complex.I * (((hsNorm z₄) ^ 2 : ℝ) : ℂ) := by
        have htr := congrArg Matrix.trace hpol_mat
        have htr_z : ∀ w : Op d q Λ, (w * wᴴ).trace = (((hsNorm w) ^ 2 : ℝ) : ℂ) := fun w => by
          rw [Matrix.trace_mul_comm]
          have h1 : (wᴴ * w).trace.im = 0 := by
            have hstar : star (wᴴ * w).trace = (wᴴ * w).trace := by
              rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
            have := congrArg Complex.im hstar; simp at this; linarith
          rw [hsNorm_sq]; exact Complex.ext rfl (by simp [h1])
        have huv : (v * uᴴ).trace = hsInner u v := Matrix.trace_mul_comm v uᴴ
        simp only [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub, smul_eq_mul, htr_z, huv] at htr
        exact htr
      rw [smul_sub, hpol_mat, smul_smul, hpol_sc]
      ext a b
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have htr_eq : (4 : ℂ) * (embedOp hBin H_in * (v * uᴴ)).trace =
        (H_in * partialTrace (X := B_in) (z₁ * z₁ᴴ - (((hsNorm z₁) ^ 2 : ℝ) : ℂ) • gibbsState D)).trace -
        (H_in * partialTrace (X := B_in) (z₂ * z₂ᴴ - (((hsNorm z₂) ^ 2 : ℝ) : ℂ) • gibbsState D)).trace +
        Complex.I * (H_in * partialTrace (X := B_in) (z₃ * z₃ᴴ - (((hsNorm z₃) ^ 2 : ℝ) : ℂ) • gibbsState D)).trace -
        Complex.I * (H_in * partialTrace (X := B_in) (z₄ * z₄ᴴ - (((hsNorm z₄) ^ 2 : ℝ) : ℂ) • gibbsState D)).trace := by
      have h0 : (embedOp hBin H_in * (v * uᴴ)).trace =
          (embedOp hBin H_in * (v * uᴴ - hsInner u v • gibbsState D)).trace := by
        rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, hHtr0, smul_zero, sub_zero]
      rw [h0, ← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.mul_smul, h4]
      simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_add,
        Matrix.trace_smul, smul_eq_mul, trace_mul_partialTrace hBin H_in]
    have hbd_z : ∀ (c : ℂ), ‖c‖ = 1 →
        ‖(H_in * partialTrace (X := B_in) ((v + c • u) * (v + c • u)ᴴ -
            (((hsNorm (v + c • u)) ^ 2 : ℝ) : ℂ) • gibbsState D)).trace‖ ≤
          opNorm H_in * C_m * Real.exp (-c_m * (R : ℝ)) := by
      intro c hc
      have hzn : hsNorm (v + c • u) ≤ 2 :=
        le_trans (hsNorm_add_le v (c • u)) (by rw [hsNorm_smul, hc, one_mul]; linarith)
      have hzd : ckgDirichletOn hB D (v + c • u) ≤ 2 * α :=
        le_trans (ckgDirichletOn_add_smul_le hB hD_herm v u c hc) (by linarith)
      have hH_pt : (partialTrace (X := B_in) ((v + c • u) * (v + c • u)ᴴ -
          (((hsNorm (v + c • u)) ^ 2 : ℝ) : ℂ) • gibbsState D)).IsHermitian :=
        partialTrace_isHermitian ((show ((v + c • u) * (v + c • u)ᴴ).PosSemidef by
          simpa using Matrix.posSemidef_conjTranspose_mul_self (v + c • u)ᴴ).isHermitian.sub
          (show ((((hsNorm (v + c • u)) ^ 2 : ℝ) : ℂ) • gibbsState D).PosSemidef by
            have heq : (((hsNorm (v + c • u)) ^ 2 : ℝ) : ℂ) • gibbsState D =
                ((hsNorm (v + c • u)) ^ 2 : ℝ) • gibbsState D := by ext a b; simp [Complex.real_smul]
            rw [heq]; exact (gibbsState_isState hD_herm).1.smul (sq_nonneg _)).isHermitian)
      calc ‖(H_in * partialTrace (X := B_in) _).trace‖
          ≤ opNorm H_in * trNorm (partialTrace (X := B_in) _) :=
            norm_trace_mul_le_opNorm_mul_trNorm_herm H_in hH_pt
        _ ≤ opNorm H_in * (C_m * Real.exp (-c_m * (R : ℝ))) :=
            mul_le_mul_of_nonneg_left (hmarg _ hzn hzd) (opNorm_nonneg H_in)
        _ = opNorm H_in * C_m * Real.exp (-c_m * (R : ℝ)) := by ring
    have hz1 : z₁ = v + (1 : ℂ) • u := by simp [z₁]
    have hz2 : z₂ = v + (-1 : ℂ) • u := by simp [z₂, sub_eq_add_neg]
    have hz3 : z₃ = v + Complex.I • u := rfl
    have hz4 : z₄ = v + (-Complex.I) • u := by simp [z₄, sub_eq_add_neg]
    have h1 := hbd_z 1 (by simp); rw [← hz1] at h1
    have h2 := hbd_z (-1) (by simp); rw [← hz2] at h2
    have h3 := hbd_z Complex.I (by simp); rw [← hz3] at h3
    have h4' := hbd_z (-Complex.I) (by simp); rw [← hz4] at h4'
    have hnorm4 : ‖(4 : ℂ) * (embedOp hBin H_in * (v * uᴴ)).trace‖ ≤
        4 * (opNorm H_in * C_m * Real.exp (-c_m * (R : ℝ))) := by
      rw [htr_eq]
      calc ‖_‖ ≤ ‖(H_in * partialTrace (X := B_in) (z₁ * z₁ᴴ - (((hsNorm z₁) ^ 2 : ℝ) : ℂ) • gibbsState D)).trace -
              (H_in * partialTrace (X := B_in) (z₂ * z₂ᴴ - (((hsNorm z₂) ^ 2 : ℝ) : ℂ) • gibbsState D)).trace +
              Complex.I * (H_in * partialTrace (X := B_in) (z₃ * z₃ᴴ - (((hsNorm z₃) ^ 2 : ℝ) : ℂ) • gibbsState D)).trace‖ +
            ‖Complex.I * (H_in * partialTrace (X := B_in) (z₄ * z₄ᴴ - (((hsNorm z₄) ^ 2 : ℝ) : ℂ) • gibbsState D)).trace‖ :=
            norm_sub_le _ _
        _ ≤ (‖(H_in * partialTrace (X := B_in) (z₁ * z₁ᴴ - (((hsNorm z₁) ^ 2 : ℝ) : ℂ) • gibbsState D)).trace‖ +
             ‖(H_in * partialTrace (X := B_in) (z₂ * z₂ᴴ - (((hsNorm z₂) ^ 2 : ℝ) : ℂ) • gibbsState D)).trace‖) +
            ‖Complex.I * (H_in * partialTrace (X := B_in) (z₃ * z₃ᴴ - (((hsNorm z₃) ^ 2 : ℝ) : ℂ) • gibbsState D)).trace‖ +
            ‖Complex.I * (H_in * partialTrace (X := B_in) (z₄ * z₄ᴴ - (((hsNorm z₄) ^ 2 : ℝ) : ℂ) • gibbsState D)).trace‖ := by
            gcongr; exact le_trans (norm_add_le _ _) (add_le_add (norm_sub_le _ _) le_rfl)
        _ = ‖(H_in * partialTrace (X := B_in) (z₁ * z₁ᴴ - (((hsNorm z₁) ^ 2 : ℝ) : ℂ) • gibbsState D)).trace‖ +
            ‖(H_in * partialTrace (X := B_in) (z₂ * z₂ᴴ - (((hsNorm z₂) ^ 2 : ℝ) : ℂ) • gibbsState D)).trace‖ +
            ‖(H_in * partialTrace (X := B_in) (z₃ * z₃ᴴ - (((hsNorm z₃) ^ 2 : ℝ) : ℂ) • gibbsState D)).trace‖ +
            ‖(H_in * partialTrace (X := B_in) (z₄ * z₄ᴴ - (((hsNorm z₄) ^ 2 : ℝ) : ℂ) • gibbsState D)).trace‖ := by
            simp only [norm_mul, Complex.norm_I, one_mul]
        _ ≤ 4 * (opNorm H_in * C_m * Real.exp (-c_m * (R : ℝ))) := by linarith
    rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num] at hnorm4
    linarith
  -- Step 3: Truncate `derivGenH D₀ Vx s` to `B_in` and bound `superOpHSNorm (Q ∘ M ∘ Q)`!
  let DB_in := partialInsertionHam I B_in x s
  let VB_in := incidentTerms I B_in x
  let H_in_raw : Op d q B_in := hwFilter (((1 / 2 : ℝ) : ℂ) • DB_in) VB_in
  let c_in : ℝ := Complex.re (embedOp hBin H_in_raw * gibbsState D).trace
  let H_in : Op d q B_in := H_in_raw - (c_in : ℂ) • (1 : Op d q B_in)
  have hH_in_raw_h : H_in_raw.IsHermitian := by
    have h1 : (((1 / 2 : ℝ) : ℂ) • DB_in).IsHermitian := by
      change ((((1 / 2 : ℝ) : ℂ) • DB_in))ᴴ = _
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        (partialInsertionHam_isHermitian I B_in x s).eq]
    exact hwFilter_isHermitian h1 (incidentTerms_isHermitian I B_in x)
  have hH_in_h : H_in.IsHermitian := by
    refine hH_in_raw_h.sub ?_
    change ((c_in : ℂ) • (1 : Op d q B_in))ᴴ = _
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_one]
  have hH_in_tr0 : (embedOp hBin H_in * gibbsState D).trace = 0 := by
    have hst := gibbsState_isState hD_herm
    have hemb_H : embedOp hBin H_in = embedOp hBin H_in_raw - (c_in : ℂ) • (1 : Op d q Λ) := by
      dsimp only [H_in]
      rw [sub_eq_add_neg, embedOp_add, show embedOp hBin (-((c_in : ℂ) • (1 : Op d q B_in))) =
        -((c_in : ℂ) • (1 : Op d q Λ)) by
          rw [← neg_one_smul ℂ ((c_in : ℂ) • (1 : Op d q B_in)), embedOp_smul, embedOp_smul,
            embedOp_one, neg_one_smul],
        ← sub_eq_add_neg]
    rw [hemb_H, Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul, hst.2, smul_eq_mul, mul_one]
    have him : (embedOp hBin H_in_raw * gibbsState D).trace.im = 0 := by
      have hstar : star (embedOp hBin H_in_raw * gibbsState D).trace =
          (embedOp hBin H_in_raw * gibbsState D).trace := by
        calc star (embedOp hBin H_in_raw * gibbsState D).trace
            = (embedOp hBin H_in_raw * gibbsState D)ᴴ.trace := (Matrix.trace_conjTranspose _).symm
          _ = ((gibbsState D)ᴴ * (embedOp hBin H_in_raw)ᴴ).trace := by rw [Matrix.conjTranspose_mul]
          _ = (gibbsState D * embedOp hBin H_in_raw).trace := by
              rw [hst.1.isHermitian.eq, (embedOp_isHermitian hBin hH_in_raw_h).eq]
          _ = (embedOp hBin H_in_raw * gibbsState D).trace := Matrix.trace_mul_comm _ _
      have := congrArg Complex.im hstar; simp at this; linarith
    exact sub_eq_zero.mpr (Complex.ext rfl (by simp [him, c_in]))
  have hD₀_h : D₀.IsHermitian := (inducedHam_isHermitian I Λ).sub (incidentTerms_isHermitian I Λ x)
  have hVx_h : Vx.IsHermitian := incidentTerms_isHermitian I Λ x
  obtain ⟨_, _, hH_tr0, _, _⟩ := derivGenH_props FA hD₀_h hVx_h
  have hH_diff : opNorm (derivGenH D₀ Vx s - embedOp hBin H_in) ≤
      2 * C_H * Real.exp (-c_H * ((R / 2 : ℕ) : ℝ)) := by
    have hhw_diff := hHW_cut I Λ x hx (R / 2) hR2_r0 s hs
    dsimp only at hhw_diff
    have hcut_raw : opNorm (hwFilter (((1 / 2 : ℝ) : ℂ) • D) Vx - embedOp hBin H_in_raw) ≤
        C_H * Real.exp (-c_H * ((R / 2 : ℕ) : ℝ)) := hhw_diff
    have hsc_diff : |Complex.re (Vx * gibbsState D).trace - c_in| ≤
        C_H * Real.exp (-c_H * ((R / 2 : ℕ) : ℝ)) := by
      have htr_D : (hwFilter (((1 / 2 : ℝ) : ℂ) • D) Vx * gibbsState D).trace =
          (Complex.re (Vx * gibbsState D).trace : ℂ) := by
        have h0 := hH_tr0 s
        unfold derivGenH at h0
        rw [← hD_eq, Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul,
          Matrix.trace_smul, (gibbsState_isState hD_herm).2, smul_eq_mul, mul_one] at h0
        exact sub_eq_zero.mp h0
      have hre_D : Complex.re (hwFilter (((1 / 2 : ℝ) : ℂ) • D) Vx * gibbsState D).trace =
          Complex.re (Vx * gibbsState D).trace := by rw [htr_D, Complex.ofReal_re]
      rw [← hre_D]
      dsimp only [c_in]
      rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.sub_mul]
      have hst := gibbsState_isState hD_herm
      have h1 := abs_re_trace_mul_le_opNorm_mul_trNorm
        (hwFilter (((1 / 2 : ℝ) : ℂ) • D) Vx - embedOp hBin H_in_raw) hst.1.isHermitian
      rw [trNorm_isState hst, mul_one] at h1
      exact le_trans h1 hcut_raw
    have hdecomp : derivGenH D₀ Vx s - embedOp hBin H_in =
        (hwFilter (((1 / 2 : ℝ) : ℂ) • D) Vx - embedOp hBin H_in_raw) -
        (((Complex.re (Vx * gibbsState D).trace - c_in : ℝ) : ℂ) • (1 : Op d q Λ)) := by
      unfold derivGenH; rw [← hD_eq]
      have hemb_H : embedOp hBin H_in = embedOp hBin H_in_raw - (c_in : ℂ) • (1 : Op d q Λ) := by
        dsimp only [H_in]
        rw [sub_eq_add_neg, embedOp_add, show embedOp hBin (-((c_in : ℂ) • (1 : Op d q B_in))) =
          -((c_in : ℂ) • (1 : Op d q Λ)) by
            rw [← neg_one_smul ℂ ((c_in : ℂ) • (1 : Op d q B_in)), embedOp_smul, embedOp_smul,
              embedOp_one, neg_one_smul],
          ← sub_eq_add_neg]
      rw [hemb_H]; ext a b; simp; ring
    rw [hdecomp]
    calc opNorm _ ≤ opNorm (hwFilter (((1 / 2 : ℝ) : ℂ) • D) Vx - embedOp hBin H_in_raw) +
            opNorm ((((Complex.re (Vx * gibbsState D).trace - c_in : ℝ) : ℂ) • (1 : Op d q Λ))) :=
          opNorm_sub_le _ _
      _ ≤ C_H * Real.exp (-c_H * ((R / 2 : ℕ) : ℝ)) +
            |Complex.re (Vx * gibbsState D).trace - c_in| := by
          apply add_le_add hcut_raw
          rw [opNorm_smul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) opNorm_one_le
      _ ≤ 2 * C_H * Real.exp (-c_H * ((R / 2 : ℕ) : ℝ)) := by linarith
  have hH_in_norm : opNorm H_in ≤ 2 * J := by
    have hVB_norm : opNorm VB_in ≤ J := by
      obtain ⟨V₀, _, hV₀n, _, hVB⟩ := incidentTerms_supported_ball I Λ x
      have hsub : ball Λ x r₀ ⊆ B_in := fun z hz => by
        have hz' := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨hz'.1, le_trans hz'.2 hR2_r0⟩
      dsimp only [VB_in]; rw [hVB B_in hBin hsub]; exact le_trans (opNorm_embedOp_le _ _) hV₀n
    have hraw_n : opNorm H_in_raw ≤ J := by
      have h1 : (((1 / 2 : ℝ) : ℂ) • DB_in).IsHermitian := by
        change ((((1 / 2 : ℝ) : ℂ) • DB_in))ᴴ = _
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          (partialInsertionHam_isHermitian I B_in x s).eq]
      exact le_trans (opNorm_hwFilter_le FA h1) hVB_norm
    have hc_le : |c_in| ≤ J := by
      have hst := gibbsState_isState hD_herm
      have h1 := abs_re_trace_mul_le_opNorm_mul_trNorm (embedOp hBin H_in_raw) hst.1.isHermitian
      rw [trNorm_isState hst, mul_one] at h1
      exact le_trans h1 (le_trans (opNorm_embedOp_le hBin H_in_raw) hraw_n)
    dsimp only [H_in]
    calc opNorm (H_in_raw - (c_in : ℂ) • 1) ≤ opNorm H_in_raw + opNorm ((c_in : ℂ) • (1 : Op d q B_in)) :=
          opNorm_sub_le _ _
      _ ≤ J + |c_in| := add_le_add hraw_n (by rw [opNorm_smul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg _) opNorm_one_le)
      _ ≤ 2 * J := by linarith
  -- Bound `superOpHSNorm (Q ∘ M ∘ Q)` by bounding `‖hsInner X ((Q ∘ M ∘ Q) Y)‖` for unit `X, Y`!
  refine superOpHSNorm_le_of_bound _ (by positivity) fun Y => ?_
  by_cases hY0 : hsNorm Y = 0
  · have hY : Y = 0 := hsNorm_eq_zero_iff_mat.mp hY0; subst hY; simp [hsNorm_zero]
  · have hYpos : 0 < hsNorm Y := lt_of_le_of_ne (hsNorm_nonneg_mat Y) (Ne.symm hY0)
    let W : Op d q Λ := Q (M (Q Y))
    change hsNorm W ≤ _
    by_cases hW0 : hsNorm W = 0
    · rw [hW0]; positivity
    · have hWpos : 0 < hsNorm W := lt_of_le_of_ne (hsNorm_nonneg_mat W) (Ne.symm hW0)
      let Xhat : Op d q Λ := (((hsNorm W)⁻¹ : ℝ) : ℂ) • W
      let Yhat : Op d q Λ := (((hsNorm Y)⁻¹ : ℝ) : ℂ) • Y
      have hXhat1 : hsNorm Xhat = 1 := by
        dsimp only [Xhat]; rw [hsNorm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hWpos), inv_mul_cancel₀ hWpos.ne']
      have hYhat1 : hsNorm Yhat = 1 := by
        dsimp only [Yhat]; rw [hsNorm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hYpos), inv_mul_cancel₀ hYpos.ne']
      let u := Q Xhat
      let v := Q Yhat
      have hu1 : hsNorm u ≤ 1 := le_trans (hsNorm_apply_le Q Xhat) (by rw [hXhat1, mul_one]; exact hQ_norm)
      have hv1 : hsNorm v ≤ 1 := le_trans (hsNorm_apply_le Q Yhat) (by rw [hYhat1, mul_one]; exact hQ_norm)
      have hdu_both : ckgDirichletOn hB D u ≤ α / 2 ∧ ckgDirichletOn hB D uᴴ ≤ α / 2 := by
        have h1 := hQAQ Xhat; rw [hXhat1, one_pow, mul_one, hAB_props.2.2.1 u] at h1
        have hnn : ∀ Z : Op d q Λ, 0 ≤ ckgDirichletOn hB D Z := fun Z =>
          Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun u' _ =>
            MeasureTheory.integral_nonneg fun p => mul_nonneg (ckgMuDensity_nonneg_32 p) (sq_nonneg _)
        exact ⟨by linarith [hnn uᴴ], by linarith [hnn u]⟩
      have hdv_both : ckgDirichletOn hB D v ≤ α / 2 ∧ ckgDirichletOn hB D vᴴ ≤ α / 2 := by
        have h1 := hQAQ Yhat; rw [hYhat1, one_pow, mul_one, hAB_props.2.2.1 v] at h1
        have hnn : ∀ Z : Op d q Λ, 0 ≤ ckgDirichletOn hB D Z := fun Z =>
          Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun u' _ =>
            MeasureTheory.integral_nonneg fun p => mul_nonneg (ckgMuDensity_nonneg_32 p) (sq_nonneg _)
        exact ⟨by linarith [hnn vᴴ], by linarith [hnn v]⟩
      have hpair_eq : ‖hsInner u (M v)‖ = hsNorm W / hsNorm Y := by
        have h1 : hsInner u (M v) = hsInner Xhat (Q (M (Q Yhat))) := hQ_sa Xhat (M (Q Yhat))
        have h2 : Q (M (Q Yhat)) = (((hsNorm Y)⁻¹ : ℝ) : ℂ) • W := by
          dsimp only [Yhat, W]; rw [map_smul, map_smul, map_smul]
        rw [h1, h2]
        dsimp only [Xhat]
        have h3 : hsInner ((((hsNorm W)⁻¹ : ℝ) : ℂ) • W) ((((hsNorm Y)⁻¹ : ℝ) : ℂ) • W) =
            (((hsNorm W / hsNorm Y : ℝ)) : ℂ) := by
          unfold hsInner
          rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
          have hWtr : (Wᴴ * W).trace = (((hsNorm W) ^ 2 : ℝ) : ℂ) := by
            have him : (Wᴴ * W).trace.im = 0 := by
              have hstar : star (Wᴴ * W).trace = (Wᴴ * W).trace := by
                rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
              have := congrArg Complex.im hstar; simp at this; linarith
            rw [hsNorm_sq]; exact Complex.ext rfl (by simp [him])
          rw [hWtr]; norm_cast; field_simp [hWpos.ne', hYpos.ne']
        rw [h3, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hWpos hYpos)]
      -- Bound `‖hsInner u (M v)‖` by splitting `H = H_in + (H - H_in)`!
      have hpair_bd : ‖hsInner u (M v)‖ ≤ C_low * Real.exp (-c_low * (R : ℝ)) := by
        let H := derivGenH D₀ Vx s
        have hM_split : hsInner u (M v) =
            ((-(1 / 4 : ℝ) : ℝ) : ℂ) *
              ((embedOp hBin H_in * (v * uᴴ)).trace + (embedOp hBin H_in * (uᴴ * v)).trace +
               ((H - embedOp hBin H_in) * (v * uᴴ)).trace + ((H - embedOp hBin H_in) * (uᴴ * v)).trace) := by
          dsimp only [M, derivGenM, LinearMap.coe_mk, AddHom.coe_mk, H]
          unfold hsInner
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; congr 1
          have h1 : (uᴴ * (H * v)).trace = (H * (v * uᴴ)).trace := by
            rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
          have h2 : (uᴴ * (v * H)).trace = (H * (uᴴ * v)).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
          rw [Matrix.mul_add, Matrix.trace_add, h1, h2]
          have h3 : H = embedOp hBin H_in + (H - embedOp hBin H_in) := by abel
          conv_lhs => rw [h3]
          simp only [Matrix.add_mul, Matrix.trace_add]; ring
        have ht1 : ‖(embedOp hBin H_in * (v * uᴴ)).trace‖ ≤ opNorm H_in * C_m * Real.exp (-c_m * (R : ℝ)) :=
          hpol H_in hH_in_h hH_in_tr0 u v hu1 hv1 hdu_both.1 hdv_both.1
        have ht2 : ‖(embedOp hBin H_in * (uᴴ * v)).trace‖ ≤ opNorm H_in * C_m * Real.exp (-c_m * (R : ℝ)) := by
          have hconj : (embedOp hBin H_in * (uᴴ * v)).trace =
              star (embedOp hBin H_in * (vᴴ * u)).trace := by
            rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
              Matrix.conjTranspose_conjTranspose, (embedOp_isHermitian hBin hH_in_h).eq,
              Matrix.trace_mul_comm]
          rw [hconj, norm_star]
          have hu' : hsNorm uᴴ ≤ 1 := (hsNorm_conjTranspose u).le.trans hu1
          have hv' : hsNorm vᴴ ≤ 1 := (hsNorm_conjTranspose v).le.trans hv1
          have hpol_adj := hpol H_in hH_in_h hH_in_tr0 uᴴ vᴴ hu' hv' hdu_both.2 hdv_both.2
          rwa [Matrix.conjTranspose_conjTranspose] at hpol_adj
        have hcs_hs : ∀ A B : Op d q Λ, ‖(A * B).trace‖ ≤ hsNorm A * hsNorm B := fun A B => by
          have h1 : (A * B).trace = hsInner Aᴴ B := by unfold hsInner; rw [Matrix.conjTranspose_conjTranspose]
          rw [h1, ← inner_matToVec32]
          exact le_trans (norm_inner_le_norm (𝕜 := ℂ) _ _)
            (by rw [norm_matToVec32, norm_matToVec32, hsNorm_conjTranspose])
        have ht3 : ‖((H - embedOp hBin H_in) * (v * uᴴ)).trace‖ ≤
            2 * C_H * Real.exp (-c_H * ((R / 2 : ℕ) : ℝ)) := by
          have htr : ((H - embedOp hBin H_in) * (v * uᴴ)).trace =
              (uᴴ * ((H - embedOp hBin H_in) * v)).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
          rw [htr]
          calc ‖(uᴴ * ((H - embedOp hBin H_in) * v)).trace‖
              ≤ hsNorm uᴴ * hsNorm ((H - embedOp hBin H_in) * v) := hcs_hs _ _
            _ ≤ 1 * (opNorm (H - embedOp hBin H_in) * 1) := by
                rw [hsNorm_conjTranspose]
                exact mul_le_mul hu1 (le_trans (hsNorm_mul_left_le _ v)
                  (mul_le_mul_of_nonneg_left hv1 (opNorm_nonneg _))) (hsNorm_nonneg_mat _) zero_le_one
            _ ≤ 2 * C_H * Real.exp (-c_H * ((R / 2 : ℕ) : ℝ)) := by rw [one_mul, mul_one]; exact hH_diff
        have ht4 : ‖((H - embedOp hBin H_in) * (uᴴ * v)).trace‖ ≤
            2 * C_H * Real.exp (-c_H * ((R / 2 : ℕ) : ℝ)) := by
          have htr : ((H - embedOp hBin H_in) * (uᴴ * v)).trace =
              (uᴴ * (v * (H - embedOp hBin H_in))).trace := by
            rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
          rw [htr]
          calc ‖(uᴴ * (v * (H - embedOp hBin H_in))).trace‖
              ≤ hsNorm uᴴ * hsNorm (v * (H - embedOp hBin H_in)) := hcs_hs _ _
            _ ≤ 1 * (opNorm (H - embedOp hBin H_in) * 1) := by
                rw [hsNorm_conjTranspose]
                exact mul_le_mul hu1 (le_trans (hsNorm_mul_right_le v _)
                  (mul_le_mul_of_nonneg_left hv1 (opNorm_nonneg _))) (hsNorm_nonneg_mat _) zero_le_one
            _ ≤ 2 * C_H * Real.exp (-c_H * ((R / 2 : ℕ) : ℝ)) := by rw [one_mul, mul_one]; exact hH_diff
        have hexp_H : Real.exp (-c_H * ((R / 2 : ℕ) : ℝ)) ≤ Real.exp (c_H / 2) * Real.exp (-c_low * (R : ℝ)) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
          have hnat : R ≤ 2 * (R / 2) + 1 := by omega
          have h1 : (R : ℝ) ≤ 2 * ((R / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
          have hcl : c_low ≤ c_H / 2 := min_le_right _ _
          nlinarith [Nat.cast_nonneg (α := ℝ) R]
        have hexp_m : Real.exp (-c_m * (R : ℝ)) ≤ Real.exp (-c_low * (R : ℝ)) :=
          Real.exp_le_exp.mpr (by have := min_le_left c_m (c_H / 2); nlinarith [Nat.cast_nonneg (α := ℝ) R])
        rw [hM_split, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show |-(1 / 4 : ℝ)| = 1 / 4 by norm_num]
        have hsum4 : ‖(embedOp hBin H_in * (v * uᴴ)).trace + (embedOp hBin H_in * (uᴴ * v)).trace +
            ((H - embedOp hBin H_in) * (v * uᴴ)).trace + ((H - embedOp hBin H_in) * (uᴴ * v)).trace‖ ≤
            2 * (2 * J * C_m * Real.exp (-c_low * (R : ℝ))) +
            4 * C_H * (Real.exp (c_H / 2) * Real.exp (-c_low * (R : ℝ))) := by
          have ht1' : ‖(embedOp hBin H_in * (v * uᴴ)).trace‖ ≤ 2 * J * C_m * Real.exp (-c_low * (R : ℝ)) := by
            calc _ ≤ opNorm H_in * C_m * Real.exp (-c_m * (R : ℝ)) := ht1
              _ ≤ 2 * J * C_m * Real.exp (-c_low * (R : ℝ)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hH_in_norm hC_m.le) hexp_m (Real.exp_pos _).le (by positivity)
          have ht2' : ‖(embedOp hBin H_in * (uᴴ * v)).trace‖ ≤ 2 * J * C_m * Real.exp (-c_low * (R : ℝ)) := by
            calc _ ≤ opNorm H_in * C_m * Real.exp (-c_m * (R : ℝ)) := ht2
              _ ≤ 2 * J * C_m * Real.exp (-c_low * (R : ℝ)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hH_in_norm hC_m.le) hexp_m (Real.exp_pos _).le (by positivity)
          have ht3' : ‖((H - embedOp hBin H_in) * (v * uᴴ)).trace‖ ≤
              2 * C_H * (Real.exp (c_H / 2) * Real.exp (-c_low * (R : ℝ))) :=
            le_trans ht3 (mul_le_mul_of_nonneg_left hexp_H (by positivity))
          have ht4' : ‖((H - embedOp hBin H_in) * (uᴴ * v)).trace‖ ≤
              2 * C_H * (Real.exp (c_H / 2) * Real.exp (-c_low * (R : ℝ))) :=
            le_trans ht4 (mul_le_mul_of_nonneg_left hexp_H (by positivity))
          have htri := le_trans
            (norm_add_le
              ((embedOp hBin H_in * (v * uᴴ)).trace + (embedOp hBin H_in * (uᴴ * v)).trace +
                ((H - embedOp hBin H_in) * (v * uᴴ)).trace)
              (((H - embedOp hBin H_in) * (uᴴ * v)).trace))
            (add_le_add (le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
          linarith
        have hfin : (1 / 4 : ℝ) * (2 * (2 * J * C_m * Real.exp (-c_low * (R : ℝ))) +
            4 * C_H * (Real.exp (c_H / 2) * Real.exp (-c_low * (R : ℝ)))) ≤
            C_low * Real.exp (-c_low * (R : ℝ)) := by
          have : (1 / 4 : ℝ) * (2 * (2 * J * C_m * Real.exp (-c_low * (R : ℝ))) +
              4 * C_H * (Real.exp (c_H / 2) * Real.exp (-c_low * (R : ℝ)))) =
              (C_H * Real.exp (c_H / 2) + J * C_m) * Real.exp (-c_low * (R : ℝ)) := by ring
          rw [this]
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          dsimp only [C_low]; nlinarith [hC_H, hC_m]
        linarith
      rw [hpair_eq, div_le_iff₀ hYpos] at hpair_bd
      exact hpair_bd

end LowEnergyMatrixElement

/-! ### Section 5: Multiscale Telescoping Algebra (`iterR`, `iterG`, `iterU`, `rank2Skew`) -/

section MultiscaleAlgebra

variable {n : Type*} [Fintype n] [DecidableEq n]

private def iterR (Q_f : ℕ → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ))
    (M₀ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : ℕ → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
  | 0 => M₀
  | k + 1 => (Q_f k).comp ((iterR Q_f M₀ k).comp (Q_f k))

private def iterG (Q_f P_f : ℕ → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ))
    (M₀ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (k : ℕ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  (P_f k).comp (iterR Q_f M₀ k) - (iterR Q_f M₀ k).comp (P_f k)

private def iterU (Q_f : ℕ → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)) :
    ℕ → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
  | 0 => LinearMap.id
  | k + 1 => (iterU Q_f k).comp (Q_f k)

private lemma iterR_selfAdj {Q_f : ℕ → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)}
    {M₀ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hQ : ∀ j X Y, hsInner (Q_f j X) Y = hsInner X (Q_f j Y))
    (hM : ∀ X Y, hsInner (M₀ X) Y = hsInner X (M₀ Y)) :
    ∀ k X Y, hsInner (iterR Q_f M₀ k X) Y = hsInner X (iterR Q_f M₀ k Y) := by
  intro k; induction k with
  | zero => exact hM
  | succ k ih =>
    intro X Y; dsimp only [iterR, LinearMap.comp_apply]
    rw [hQ k, ih, hQ k]

private lemma iterR_preservesHermitian {Q_f : ℕ → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)}
    {M₀ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hQ : ∀ j, PreservesHermitian (Q_f j)) (hM : PreservesHermitian M₀) :
    ∀ k, PreservesHermitian (iterR Q_f M₀ k) := by
  intro k; induction k with
  | zero => exact hM
  | succ k ih =>
    intro X; dsimp only [iterR, LinearMap.comp_apply]
    rw [hQ k, ih, hQ k]

private lemma iterR_hsInner_iterU {Q_f : ℕ → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)}
    {M₀ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hQ : ∀ j X Y, hsInner (Q_f j X) Y = hsInner X (Q_f j Y)) :
    ∀ k X Y, hsInner X (iterR Q_f M₀ k Y) = hsInner (iterU Q_f k X) (M₀ (iterU Q_f k Y)) := by
  intro k; induction k with
  | zero => intro X Y; rfl
  | succ k ih =>
    intro X Y; dsimp only [iterR, iterU, LinearMap.comp_apply]
    rw [← hQ k, ih]

private lemma iterG_skew {Q_f P_f : ℕ → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)}
    {M₀ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hQ : ∀ j X Y, hsInner (Q_f j X) Y = hsInner X (Q_f j Y))
    (hP : ∀ j X Y, hsInner (P_f j X) Y = hsInner X (P_f j Y))
    (hM : ∀ X Y, hsInner (M₀ X) Y = hsInner X (M₀ Y)) (k : ℕ) :
    ∀ X Y, hsInner (iterG Q_f P_f M₀ k X) Y = -hsInner X (iterG Q_f P_f M₀ k Y) := by
  intro X Y
  have hR := iterR_selfAdj hQ hM k
  unfold iterG
  simp only [LinearMap.sub_apply, LinearMap.comp_apply]
  have hsub1 : ∀ A B C : Matrix n n ℂ, hsInner (A - B) C = hsInner A C - hsInner B C := fun A B C => by
    unfold hsInner; rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub]
  have hsub2 : ∀ A B C : Matrix n n ℂ, hsInner A (B - C) = hsInner A B - hsInner A C := fun A B C => by
    unfold hsInner; rw [Matrix.mul_sub, Matrix.trace_sub]
  rw [hsub1, hsub2, hP k, hR, hR, hP k]; ring

private lemma iterG_preservesHermitian {Q_f P_f : ℕ → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)}
    {M₀ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hQ : ∀ j, PreservesHermitian (Q_f j)) (hP : ∀ j, PreservesHermitian (P_f j))
    (hM : PreservesHermitian M₀) (k : ℕ) :
    PreservesHermitian (iterG Q_f P_f M₀ k) := fun X => by
  have hR := iterR_preservesHermitian hQ hM k
  unfold iterG
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, Matrix.conjTranspose_sub]
  rw [hR, hP k, hP k, hR]

private lemma iterG_telescope {Q_f P_f : ℕ → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)}
    {M₀ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {Ω : Matrix n n ℂ}
    (hQP : ∀ j, P_f j = LinearMap.id - Q_f j)
    (hQΩ : ∀ j, Q_f j Ω = Ω) (hPΩ : ∀ j, P_f j Ω = 0) (K : ℕ) :
    (∑ k ∈ Finset.range K, iterG Q_f P_f M₀ k) Ω = M₀ Ω - iterR Q_f M₀ K Ω := by
  induction K with
  | zero => simp [iterR]
  | succ K ih =>
    rw [Finset.sum_range_succ, LinearMap.add_apply, ih]
    have hstep : iterG Q_f P_f M₀ K Ω = iterR Q_f M₀ K Ω - iterR Q_f M₀ (K + 1) Ω := by
      unfold iterG; dsimp only [iterR, LinearMap.sub_apply, LinearMap.comp_apply]
      rw [hPΩ K, map_zero, sub_zero, hQΩ K, hQP K]
      simp
    rw [hstep]; abel

private lemma superOpHSNorm_iterU_le {Q_f : ℕ → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)}
    (hQn : ∀ j, superOpHSNorm (Q_f j) ≤ 1) : ∀ k, superOpHSNorm (iterU Q_f k) ≤ 1 := by
  intro k; induction k with
  | zero =>
    exact superOpHSNorm_le_of_bound _ zero_le_one fun Y => by simp [iterU]
  | succ k ih =>
    dsimp only [iterU]
    exact le_trans (superOpHSNorm_comp_le _ _)
      (le_trans (mul_le_mul ih (hQn k) (superOpHSNorm_nonneg _) zero_le_one) (by norm_num))

private lemma iterU_telescope_le {Q_f P_f : ℕ → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)}
    (hQP : ∀ j, P_f j = LinearMap.id - Q_f j)
    (hQn : ∀ j, superOpHSNorm (Q_f j) ≤ 1) (z : Matrix n n ℂ) :
    ∀ m, hsNorm (iterU Q_f m z - z) ≤ ∑ j ∈ Finset.range m, hsNorm (P_f j z) := by
  intro m; induction m with
  | zero => simp [iterU, hsNorm_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hdecomp : iterU Q_f (m + 1) z - z =
        iterU Q_f m (-(P_f m z)) + (iterU Q_f m z - z) := by
      dsimp only [iterU, LinearMap.comp_apply]
      rw [hQP m]; simp [map_sub]
    rw [hdecomp]
    have h1 : hsNorm (iterU Q_f m (-(P_f m z))) ≤ hsNorm (P_f m z) := by
      calc hsNorm (iterU Q_f m (-(P_f m z)))
          ≤ superOpHSNorm (iterU Q_f m) * hsNorm (-(P_f m z)) := hsNorm_apply_le _ _
        _ ≤ 1 * hsNorm (P_f m z) := by
            rw [hsNorm_neg]; exact mul_le_mul_of_nonneg_right (superOpHSNorm_iterU_le hQn m) (hsNorm_nonneg_mat _)
        _ = hsNorm (P_f m z) := one_mul _
    exact le_trans (hsNorm_add_le _ _) (by linarith)

private lemma superOpHSNorm_iterR_le {Q_f : ℕ → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)}
    {M₀ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {B_M : ℝ} (hBM : 0 ≤ B_M)
    (hQn : ∀ j, superOpHSNorm (Q_f j) ≤ 1) (hMn : superOpHSNorm M₀ ≤ B_M) :
    ∀ k, superOpHSNorm (iterR Q_f M₀ k) ≤ B_M := by
  intro k; induction k with
  | zero => exact hMn
  | succ k ih =>
    dsimp only [iterR]
    calc superOpHSNorm ((Q_f k).comp ((iterR Q_f M₀ k).comp (Q_f k)))
        ≤ superOpHSNorm (Q_f k) * (superOpHSNorm (iterR Q_f M₀ k) * superOpHSNorm (Q_f k)) :=
          le_trans (superOpHSNorm_comp_le _ _)
            (mul_le_mul_of_nonneg_left (superOpHSNorm_comp_le _ _) (superOpHSNorm_nonneg _))
      _ ≤ 1 * (B_M * 1) :=
          mul_le_mul (hQn k) (mul_le_mul ih (hQn k) (superOpHSNorm_nonneg _) hBM)
            (mul_nonneg (superOpHSNorm_nonneg _) (superOpHSNorm_nonneg _)) zero_le_one
      _ = B_M := by ring

private lemma iterR_perturb_le {Q₁ Q₂ : ℕ → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)}
    {M₁ M₂ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {B_M δ ε : ℝ}
    (hBM : 0 ≤ B_M) (hδ : 0 ≤ δ)
    (hQ₁ : ∀ j, superOpHSNorm (Q₁ j) ≤ 1) (hQ₂ : ∀ j, superOpHSNorm (Q₂ j) ≤ 1)
    (hM₁ : superOpHSNorm M₁ ≤ B_M) (hM₂ : superOpHSNorm M₂ ≤ B_M)
    (hMd : superOpHSNorm (M₁ - M₂) ≤ ε) :
    ∀ k, (∀ j < k, superOpHSNorm (Q₁ j - Q₂ j) ≤ δ) →
      superOpHSNorm (iterR Q₁ M₁ k - iterR Q₂ M₂ k) ≤ 2 * (k : ℝ) * B_M * δ + ε := by
  intro k; induction k with
  | zero => intro _; simpa [iterR] using hMd
  | succ k ih =>
    intro hQd
    have hih := ih fun j hj => hQd j (Nat.lt_succ_of_lt hj)
    have hQk := hQd k (Nat.lt_succ_self k)
    have hR₁ := superOpHSNorm_iterR_le hBM hQ₁ hM₁ k
    have hR₂ := superOpHSNorm_iterR_le hBM hQ₂ hM₂ k
    have hdecomp : iterR Q₁ M₁ (k + 1) - iterR Q₂ M₂ (k + 1) =
        ((Q₁ k - Q₂ k).comp ((iterR Q₁ M₁ k).comp (Q₁ k))) +
        ((Q₂ k).comp ((iterR Q₁ M₁ k - iterR Q₂ M₂ k).comp (Q₁ k))) +
        ((Q₂ k).comp ((iterR Q₂ M₂ k).comp (Q₁ k - Q₂ k))) := by
      ext Y i j; simp [iterR, LinearMap.comp_apply, map_sub]
    rw [hdecomp]
    have ht1 : superOpHSNorm ((Q₁ k - Q₂ k).comp ((iterR Q₁ M₁ k).comp (Q₁ k))) ≤ δ * B_M := by
      calc _ ≤ superOpHSNorm (Q₁ k - Q₂ k) * (superOpHSNorm (iterR Q₁ M₁ k) * superOpHSNorm (Q₁ k)) :=
            le_trans (superOpHSNorm_comp_le _ _)
              (mul_le_mul_of_nonneg_left (superOpHSNorm_comp_le _ _) (superOpHSNorm_nonneg _))
        _ ≤ δ * (B_M * 1) := mul_le_mul hQk (mul_le_mul hR₁ (hQ₁ k) (superOpHSNorm_nonneg _) hBM)
            (mul_nonneg (superOpHSNorm_nonneg _) (superOpHSNorm_nonneg _)) hδ
        _ = δ * B_M := by ring
    have ht2 : superOpHSNorm ((Q₂ k).comp ((iterR Q₁ M₁ k - iterR Q₂ M₂ k).comp (Q₁ k))) ≤
        2 * (k : ℝ) * B_M * δ + ε := by
      calc _ ≤ superOpHSNorm (Q₂ k) * (superOpHSNorm (iterR Q₁ M₁ k - iterR Q₂ M₂ k) * superOpHSNorm (Q₁ k)) :=
            le_trans (superOpHSNorm_comp_le _ _)
              (mul_le_mul_of_nonneg_left (superOpHSNorm_comp_le _ _) (superOpHSNorm_nonneg _))
        _ ≤ 1 * (superOpHSNorm (iterR Q₁ M₁ k - iterR Q₂ M₂ k) * 1) :=
            mul_le_mul (hQ₂ k) (mul_le_mul_of_nonneg_left (hQ₁ k) (superOpHSNorm_nonneg _))
              (mul_nonneg (superOpHSNorm_nonneg _) (superOpHSNorm_nonneg _)) zero_le_one
        _ ≤ 2 * (k : ℝ) * B_M * δ + ε := by linarith
    have ht3 : superOpHSNorm ((Q₂ k).comp ((iterR Q₂ M₂ k).comp (Q₁ k - Q₂ k))) ≤ B_M * δ := by
      calc _ ≤ superOpHSNorm (Q₂ k) * (superOpHSNorm (iterR Q₂ M₂ k) * superOpHSNorm (Q₁ k - Q₂ k)) :=
            le_trans (superOpHSNorm_comp_le _ _)
              (mul_le_mul_of_nonneg_left (superOpHSNorm_comp_le _ _) (superOpHSNorm_nonneg _))
        _ ≤ 1 * (B_M * δ) := mul_le_mul (hQ₂ k) (mul_le_mul hR₂ hQk (superOpHSNorm_nonneg _) hBM)
            (mul_nonneg (superOpHSNorm_nonneg _) (superOpHSNorm_nonneg _)) zero_le_one
        _ = B_M * δ := by ring
    have htri := le_trans
      (superOpHSNorm_add_le
        (((Q₁ k - Q₂ k).comp ((iterR Q₁ M₁ k).comp (Q₁ k))) +
          ((Q₂ k).comp ((iterR Q₁ M₁ k - iterR Q₂ M₂ k).comp (Q₁ k))))
        ((Q₂ k).comp ((iterR Q₂ M₂ k).comp (Q₁ k - Q₂ k))))
      (add_le_add (superOpHSNorm_add_le _ _) le_rfl)
    push_cast; linarith

private lemma continuousOn_comp_superOp {S : Set ℝ}
    (Φ Ψ : ℝ → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ))
    (hΦ : ∀ X, ContinuousOn (fun s => Φ s X) S)
    (hΨ : ∀ X, ContinuousOn (fun s => Ψ s X) S) (X : Matrix n n ℂ) :
    ContinuousOn (fun s => (Φ s).comp (Ψ s) X) S := by
  have hΨ_eq : ∀ s : ℝ, Ψ s X = ∑ i : n, ∑ j : n, (Ψ s X i j) • Matrix.single i j (1 : ℂ) := fun s => by
    ext a b; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]; · simp [Matrix.single]
      · intro j _ hjb; simp [Matrix.single, hjb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hia; exact Finset.sum_eq_zero fun j _ => by simp [Matrix.single, hia]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrew : (fun s : ℝ => (Φ s).comp (Ψ s) X) =
      fun s => ∑ i : n, ∑ j : n, (Ψ s X i j) • Φ s (Matrix.single i j (1 : ℂ)) := by
    funext s; simp only [LinearMap.comp_apply]
    conv_lhs => rw [hΨ_eq s]
    simp only [map_sum, map_smul]
  rw [hrew]
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
  let ev : Matrix n n ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact (ev.continuous_of_finiteDimensional.comp_continuousOn (hΨ X)).smul (hΦ _)

private lemma continuousOn_iterR {S : Set ℝ}
    (Q_f : ℕ → ℝ → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ))
    (M₀ : ℝ → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ))
    (hQ : ∀ j X, ContinuousOn (fun s => Q_f j s X) S)
    (hM : ∀ X, ContinuousOn (fun s => M₀ s X) S) :
    ∀ k X, ContinuousOn (fun s => iterR (fun j => Q_f j s) (M₀ s) k X) S := by
  intro k; induction k with
  | zero => exact hM
  | succ k ih =>
    intro X; dsimp only [iterR]
    exact continuousOn_comp_superOp (Q_f k) (fun s => (iterR (fun j => Q_f j s) (M₀ s) k).comp (Q_f k s))
      (hQ k) (fun Y => continuousOn_comp_superOp (fun s => iterR (fun j => Q_f j s) (M₀ s) k) (Q_f k) ih (hQ k) Y) X

private lemma continuousOn_iterG {S : Set ℝ}
    (Q_f P_f : ℕ → ℝ → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ))
    (M₀ : ℝ → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ))
    (hQ : ∀ j X, ContinuousOn (fun s => Q_f j s X) S)
    (hP : ∀ j X, ContinuousOn (fun s => P_f j s X) S)
    (hM : ∀ X, ContinuousOn (fun s => M₀ s X) S) (k : ℕ) (X : Matrix n n ℂ) :
    ContinuousOn (fun s => iterG (fun j => Q_f j s) (fun j => P_f j s) (M₀ s) k X) S := by
  unfold iterG
  simp only [LinearMap.sub_apply]
  have hR := continuousOn_iterR Q_f M₀ hQ hM k
  exact (continuousOn_comp_superOp (P_f k) (fun s => iterR (fun j => Q_f j s) (M₀ s) k) (hP k) hR X).sub
    (continuousOn_comp_superOp (fun s => iterR (fun j => Q_f j s) (M₀ s) k) (P_f k) hR (hP k) X)

private lemma liftSuperOp_iterR_32 {d q : ℕ} {B Λ : Finset (Site d)} (hB : B ⊆ Λ)
    (Q_B : ℕ → SuperOp d q B) (M_B : SuperOp d q B) :
    ∀ k, iterR (fun j => liftSuperOp hB (Q_B j)) (liftSuperOp hB M_B) k =
      liftSuperOp hB (iterR Q_B M_B k) := by
  intro k; induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [iterR]; rw [ih, ← liftSuperOp_comp_32, ← liftSuperOp_comp_32]

private lemma liftSuperOp_iterG_32 {d q : ℕ} {B Λ : Finset (Site d)} (hB : B ⊆ Λ)
    (Q_B P_B : ℕ → SuperOp d q B) (M_B : SuperOp d q B) (k : ℕ) :
    iterG (fun j => liftSuperOp hB (Q_B j)) (fun j => liftSuperOp hB (P_B j)) (liftSuperOp hB M_B) k =
      liftSuperOp hB (iterG Q_B P_B M_B k) := by
  unfold iterG
  rw [liftSuperOp_iterR_32, ← liftSuperOp_comp_32, ← liftSuperOp_comp_32, ← liftSuperOp_sub]

/-- Rank-2 skew-adjoint superoperator `X ↦ ⟨Ω, X⟩ w - ⟨w, X⟩ Ω`. -/
private def rank2Skew (Ω w : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X := hsInner Ω X • w - hsInner w X • Ω
  map_add' X Y := by
    have h1 : ∀ A : Matrix n n ℂ, hsInner A (X + Y) = hsInner A X + hsInner A Y := fun A => by
      unfold hsInner; rw [Matrix.mul_add, Matrix.trace_add]
    rw [h1 Ω, h1 w, add_smul, add_smul]; abel
  map_smul' c X := by
    have h1 : ∀ A : Matrix n n ℂ, hsInner A (c • X) = c * hsInner A X := fun A => by
      unfold hsInner; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [h1 Ω, h1 w, RingHom.id_apply, ← smul_smul, ← smul_smul, ← smul_sub]

private lemma rank2Skew_props (Ω w : Matrix n n ℂ)
    (hΩh : Ω.IsHermitian) (hwh : w.IsHermitian)
    (hΩ1 : hsNorm Ω = 1) (horth : hsInner w Ω = 0) :
    (∀ X Y, hsInner (rank2Skew Ω w X) Y = -hsInner X (rank2Skew Ω w Y)) ∧
    PreservesHermitian (rank2Skew Ω w) ∧
    rank2Skew Ω w Ω = w ∧
    superOpHSNorm (rank2Skew Ω w) ≤ 2 * hsNorm w := by
  have hsym_hs : ∀ A B : Matrix n n ℂ, star (hsInner A B) = hsInner B A := fun A B => by
    unfold hsInner; rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hskew : ∀ X Y, hsInner (rank2Skew Ω w X) Y = -hsInner X (rank2Skew Ω w Y) := by
    intro X Y; unfold rank2Skew; simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hsub1 : ∀ A B C : Matrix n n ℂ, hsInner (A - B) C = hsInner A C - hsInner B C := fun A B C => by
      unfold hsInner; rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub]
    have hsub2 : ∀ A B C : Matrix n n ℂ, hsInner A (B - C) = hsInner A B - hsInner A C := fun A B C => by
      unfold hsInner; rw [Matrix.mul_sub, Matrix.trace_sub]
    have hsm1 : ∀ (c : ℂ) (A B : Matrix n n ℂ), hsInner (c • A) B = star c * hsInner A B := fun c A B => by
      unfold hsInner; rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have hsm2 : ∀ (c : ℂ) (A B : Matrix n n ℂ), hsInner A (c • B) = c * hsInner A B := fun c A B => by
      unfold hsInner; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [hsub1, hsub2, hsm1, hsm1, hsm2, hsm2, hsym_hs Ω X, hsym_hs w X]; ring
  have hH : PreservesHermitian (rank2Skew Ω w) := fun X => by
    unfold rank2Skew; simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hconj_in : ∀ A : Matrix n n ℂ, A.IsHermitian → hsInner A Xᴴ = star (hsInner A X) := fun A hA => by
      unfold hsInner
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hA.eq, Matrix.trace_mul_comm]
    rw [hconj_in Ω hΩh, hconj_in w hwh, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, hwh.eq, hΩh.eq]
  have happly : rank2Skew Ω w Ω = w := by
    unfold rank2Skew; simp only [LinearMap.coe_mk, AddHom.coe_mk, horth, zero_smul, sub_zero]
    have hΩΩ : hsInner Ω Ω = 1 := by
      have him : (hsInner Ω Ω).im = 0 := by
        have h := hsym_hs Ω Ω; have := congrArg Complex.im h; simp at this; linarith
      have hre : (hsInner Ω Ω).re = 1 := by
        have := congrArg (fun t => t ^ 2) hΩ1; rw [hsNorm_sq] at this; simpa [hsInner] using this
      exact Complex.ext hre him
    rw [hΩΩ, one_smul]
  have hnorm : superOpHSNorm (rank2Skew Ω w) ≤ 2 * hsNorm w := by
    refine superOpHSNorm_le_of_bound _ (by linarith [hsNorm_nonneg_mat w]) fun X => ?_
    unfold rank2Skew; simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hcs : ∀ A B : Matrix n n ℂ, ‖hsInner A B‖ ≤ hsNorm A * hsNorm B := fun A B => by
      rw [← inner_matToVec32]
      exact le_trans (norm_inner_le_norm (𝕜 := ℂ) _ _) (by rw [norm_matToVec32, norm_matToVec32])
    calc hsNorm (hsInner Ω X • w - hsInner w X • Ω)
        ≤ hsNorm (hsInner Ω X • w) + hsNorm (hsInner w X • Ω) := hsNorm_sub_le _ _
      _ = ‖hsInner Ω X‖ * hsNorm w + ‖hsInner w X‖ * hsNorm Ω := by rw [hsNorm_smul, hsNorm_smul]
      _ ≤ (hsNorm Ω * hsNorm X) * hsNorm w + (hsNorm w * hsNorm X) * hsNorm Ω :=
          add_le_add (mul_le_mul_of_nonneg_right (hcs Ω X) (hsNorm_nonneg_mat w))
            (mul_le_mul_of_nonneg_right (hcs w X) (hsNorm_nonneg_mat Ω))
      _ = 2 * hsNorm w * hsNorm X := by rw [hΩ1]; ring
  exact ⟨hskew, hH, happly, hnorm⟩

end MultiscaleAlgebra

/-! ### Section 6: Assembly of `lem_3_2_local_infinitesimal_lift_proved` -/

section Assembly32

private lemma rpow_inv_le_self_of_one_le {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 1 ≤ r) :
    r ^ ((k : ℝ)⁻¹) ≤ r := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hinv_le1 : (k : ℝ)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ hk_pos]; exact_mod_cast hk
  calc r ^ ((k : ℝ)⁻¹) ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr hinv_le1
    _ = r := Real.rpow_one r

private lemma geom_tail_sum_le {c : ℝ} (hc : 0 < c) (R₀ : ℝ) (N : ℕ) :
    ∑ m ∈ Finset.range N, Real.exp (-c * (R₀ + (m : ℝ))) ≤
      (1 - Real.exp (-c))⁻¹ * Real.exp (-c * R₀) := by
  have hlt1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden : 0 < 1 - Real.exp (-c) := by linarith
  have hrew : ∀ m : ℕ, Real.exp (-c * (R₀ + (m : ℝ))) = Real.exp (-c * R₀) * (Real.exp (-c)) ^ m := fun m => by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  simp_rw [hrew, ← Finset.mul_sum]
  rw [geom_sum_eq hlt1.ne, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hnum : 1 - (Real.exp (-c)) ^ N ≤ 1 := by linarith [pow_nonneg (Real.exp_pos (-c)).le N]
  have hdiv : ((Real.exp (-c)) ^ N - 1) / (Real.exp (-c) - 1) = (1 - (Real.exp (-c)) ^ N) / (1 - Real.exp (-c)) := by
    have h1 : Real.exp (-c) - 1 = -(1 - Real.exp (-c)) := by ring
    have h2 : (Real.exp (-c)) ^ N - 1 = -(1 - (Real.exp (-c)) ^ N) := by ring
    rw [h1, h2, neg_div_neg_eq]
  rw [hdiv, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_pos.mpr hden).le hnum

private lemma poly_exp_absorb_r_32 (d : ℕ) (α : ℝ) (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ,
      ((r : ℝ) ^ 2 + (r : ℝ) + 1) * ((2 * r + 1) ^ d : ℝ) * Real.exp (-α * (r : ℝ)) ≤ C := by
  let k : ℕ := d + 2
  let β : ℝ := α / 2
  have hβ : 0 < β := half_pos hα
  let C : ℝ := 3 * ((Nat.factorial k : ℝ) / β ^ k) * Real.exp β
  refine ⟨C, by positivity, fun r => ?_⟩
  have h1 : ((r : ℝ) ^ 2 + (r : ℝ) + 1) ≤ 3 * (2 * (r : ℝ) + 1) ^ 2 := by
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    nlinarith
  have hprod : ((r : ℝ) ^ 2 + (r : ℝ) + 1) * ((2 * r + 1) ^ d : ℝ) ≤ 3 * (2 * (r : ℝ) + 1) ^ k := by
    have hpow_eq : (2 * (r : ℝ) + 1) ^ k = (2 * (r : ℝ) + 1) ^ 2 * ((2 * r + 1) ^ d : ℝ) := by
      dsimp only [k]; rw [pow_add]; push_cast; ring
    rw [hpow_eq]
    have hnn : (0 : ℝ) ≤ ((2 * r + 1) ^ d : ℝ) := by positivity
    nlinarith
  have hfact := Real.pow_div_factorial_le_exp (β * (2 * (r : ℝ) + 1)) (by positivity) k
  rw [mul_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial k : ℝ))] at hfact
  have hpow : (2 * (r : ℝ) + 1) ^ k ≤ ((Nat.factorial k : ℝ) / β ^ k) * Real.exp (β * (2 * (r : ℝ) + 1)) := by
    calc (2 * (r : ℝ) + 1) ^ k = (β ^ k * (2 * (r : ℝ) + 1) ^ k) / β ^ k := by field_simp
      _ ≤ (Real.exp (β * (2 * (r : ℝ) + 1)) * (Nat.factorial k : ℝ)) / β ^ k :=
          div_le_div_of_nonneg_right hfact (by positivity)
      _ = ((Nat.factorial k : ℝ) / β ^ k) * Real.exp (β * (2 * (r : ℝ) + 1)) := by ring
  have hexp : Real.exp (β * (2 * (r : ℝ) + 1)) * Real.exp (-α * (r : ℝ)) = Real.exp β := by
    rw [← Real.exp_add]; congr 1; dsimp only [β]; ring
  calc ((r : ℝ) ^ 2 + (r : ℝ) + 1) * ((2 * r + 1) ^ d : ℝ) * Real.exp (-α * (r : ℝ))
      ≤ (3 * (2 * (r : ℝ) + 1) ^ k) * Real.exp (-α * (r : ℝ)) :=
        mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
    _ ≤ (3 * (((Nat.factorial k : ℝ) / β ^ k) * Real.exp (β * (2 * (r : ℝ) + 1)))) * Real.exp (-α * (r : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) (Real.exp_pos _).le
    _ = C := by dsimp only [C]; rw [mul_assoc, mul_assoc, hexp]; ring

private lemma gibbsPurif_sq_eq_gibbsState {d q : ℕ} {Λ : Finset (Site d)}
    {D : Op d q Λ} (hD : D.IsHermitian) :
    gibbsPurif D * gibbsPurif D = gibbsState D := by
  rw [gibbsPurif_eq_invSqrtZ_smul_matExp hD, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hZ : (matExp (-D)).trace = (Complex.re (matExp (-D)).trace : ℂ) := by
    rw [matExp_neg_eq_gibbsUnnorm hD]
    obtain ⟨htr, _⟩ := gibbsUnnorm_trace_pos hD
    rw [htr, Complex.ofReal_re]
  have hZpos : 0 < Complex.re (matExp (-D)).trace := by
    rw [matExp_neg_eq_gibbsUnnorm hD]
    obtain ⟨htr, hpos⟩ := gibbsUnnorm_trace_pos hD
    rw [htr, Complex.ofReal_re]; exact hpos
  have hsc : (((Real.sqrt (Complex.re (matExp (-D)).trace))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (Complex.re (matExp (-D)).trace))⁻¹ : ℝ) : ℂ) = (matExp (-D)).trace⁻¹ := by
    rw [hZ]; norm_cast; rw [← mul_inv, Real.mul_self_sqrt hZpos.le]
  have hexp : matExp (((-(1 / 2 : ℝ) : ℝ) : ℂ) • D) * matExp (((-(1 / 2 : ℝ) : ℝ) : ℂ) • D) = matExp (-D) := by
    unfold matExp
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _)]
    congr 1; ext i j; simp; ring
  rw [hsc, hexp]; rfl

set_option maxHeartbeats 1600000 in
/-- **Proof of Lemma 3.2 (Local infinitesimal lift):** exact Gate 1 signature. -/
theorem lem_3_2_local_infinitesimal_lift_proved {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (LR : LiebRobinsonInputs d q r₀ J) (FA : ClassicalFourierInputs)
    (QI : QuantumInfoInputs d q) (SF : SpectralFlowInputs)
    (CDL : CitedCKGAndCDL d q r₀ J) (hScreen : HasExpScreening Fam) :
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
                  C * Real.exp (-c * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹)))) := by
  by_cases hJ : 0 ≤ J
  · have hd1 : 1 ≤ d := Fam.hd
    have h6d_pos : 0 < 6 * d := by omega
    obtain ⟨a₀, R_min, C_low, c_low, ha₀, hRmin2, hRmin_r0, hC_low, hc_low, hQMQ⟩ :=
      superOpHSNorm_Q_M_Q_le hJ Fam LR FA QI SF CDL hScreen
    obtain ⟨C_d, c_d, hC_d, hc_d, hDir_cut⟩ := siteDirOp_ball_cut LR FA CDL
    obtain ⟨C_H, c_H, hC_H, hc_H, hHW_cut⟩ := hwFilter_half_ball_cut LR FA
    -- Dyadic radii `R_seq j = 2^j * R_min` and resolvent scales `α_seq j = (1/2) * exp(-2 a₀ R_j^{6d})`
    let R_seq : ℕ → ℕ := fun j => 2 ^ j * R_min
    let α_seq : ℕ → ℝ := fun j => (1 / 2 : ℝ) * Real.exp (-2 * a₀ * (R_seq j : ℝ) ^ (6 * d))
    have hα_pos : ∀ j, 0 < α_seq j := fun j => by dsimp only [α_seq]; positivity
    have hR_ge_Rmin : ∀ j, R_min ≤ R_seq j := fun j => by
      dsimp only [R_seq]; exact Nat.le_mul_of_pos_left R_min (Nat.pos_of_ne_zero (by positivity))
    have hR_mono : ∀ j k, j ≤ k → R_seq j ≤ R_seq k := fun j k h =>
      Nat.mul_le_mul_right R_min (Nat.pow_le_pow_right (by norm_num) h)
    -- Bound for telescoping term `k * exp(-(a₀/2) R_k^{6d}) ≤ C_tel * exp(-c_low * R_k)`!
    let c_comb : ℝ := min (c_low / 2) (a₀ / 4)
    have hc_comb : 0 < c_comb := lt_min (half_pos hc_low) (by positivity)
    -- `R * exp(-(a₀/4) R) ≤ 4 / a₀` for all `R ≥ 0`
    let C_tel : ℝ := 4 / a₀ + 1
    have hC_tel : 0 < C_tel := by positivity
    let Jp : ℝ := max J 1
    have hJp : 0 < Jp := lt_of_lt_of_le zero_lt_one (le_max_right J 1)
    let C_R : ℝ := C_low + Jp * C_tel
    have hC_R : 0 < C_R := by positivity
    -- Cutoff scale `c_rad` so that `R_j ≤ c_rad * r^{1/(6d)}` implies `R_j ≤ r / 2` and `2 a₀ R_j^{6d} ≤ (c_d / 4) r`
    let c_rad : ℝ := min (1 / 4 : ℝ) ((c_d / (8 * a₀)) ^ (((6 * d : ℕ) : ℝ)⁻¹))
    have hc_rad : 0 < c_rad := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
    let r_thr : ℕ := max (max 2 r₀) (Nat.ceil (((R_min : ℝ) / c_rad) ^ (6 * d)) + 2)
    -- Constants for truncation error (Part 1) and tail error (Part 2)
    let c_tr : ℝ := min (c_d / 4) c_H
    have hc_tr : 0 < c_tr := lt_min (by positivity) hc_H
    obtain ⟨C_abs, hC_abs, habs_r⟩ := poly_exp_absorb_r_32 d (c_tr / 2) (half_pos hc_tr)
    let c : ℝ := min (c_tr / 2) (c_comb * c_rad)
    have hc : 0 < c := lt_min (half_pos hc_tr) (mul_pos hc_comb hc_rad)
    let K_geom : ℝ := (1 - Real.exp (-c_comb))⁻¹
    have hK_geom : 0 < K_geom := inv_pos.mpr (by linarith [Real.exp_lt_one_iff.mpr (show -c_comb < 0 by linarith)])
    let C_tot : ℝ := 2 * Jp + 2 * C_R * K_geom + 2 * C_R
    have hC_tot : 0 < C_tot := by positivity
    let C_part1 : ℝ := (4 * (2 * Jp + 1) * (2 * C_d) + 2 * C_H) * C_abs
    let C_part2 : ℝ := 2 * C_R * K_geom + 2 * C_R
    let C : ℝ := max (C_tot * Real.exp (c * (r_thr : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹))) (C_part1 + C_part2 + 1)
    have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    refine ⟨C, c, hC, hc, ?_⟩
    intro I Λ hFam x hx
    dsimp only
    haveI : Nonempty (Config d q Λ) := config_nonempty_32 d q Λ
    let D₀ : Op d q Λ := inducedHam I Λ - incidentTerms I Λ x
    let Vx : Op d q Λ := incidentTerms I Λ x
    have hD₀_h : D₀.IsHermitian := (inducedHam_isHermitian I Λ).sub (incidentTerms_isHermitian I Λ x)
    have hVx_h : Vx.IsHermitian := incidentTerms_isHermitian I Λ x
    have hVx_norm : opNorm Vx ≤ J := by
      obtain ⟨V₀, _, hV₀n, hVx_eq, _⟩ := incidentTerms_supported_ball I Λ x
      dsimp only [Vx]; rw [hVx_eq]; exact le_trans (opNorm_embedOp_le _ _) hV₀n
    have hDs_eq : ∀ s : ℝ, partialInsertionHam I Λ x s = D₀ + (s : ℂ) • Vx := fun s => by
      unfold partialInsertionHam D₀ Vx; ext a b; simp [Complex.ofReal_sub]; ring
    let Ω : ℝ → Op d q Λ := fun s => gibbsPurif (partialInsertionHam I Λ x s)
    let M : ℝ → SuperOp d q Λ := fun s => derivGenM D₀ Vx s
    obtain ⟨hH_herm, hH_norm, hH_tr0, hH_cont, hΩ_deriv⟩ := derivGenH_props FA hD₀_h hVx_h
    have hM_sa : ∀ s X Y, hsInner (M s X) Y = hsInner X (M s Y) := fun s X Y => by
      dsimp only [M, derivGenM, LinearMap.coe_mk, AddHom.coe_mk]
      unfold hsInner
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_add,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (hH_herm s).eq,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.trace_smul,
        Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add, smul_eq_mul, smul_eq_mul]
      congr 1
      have h1 : (Xᴴ * derivGenH D₀ Vx s * Y).trace = (Xᴴ * (derivGenH D₀ Vx s * Y)).trace := by
        rw [Matrix.mul_assoc]
      have h2 : (derivGenH D₀ Vx s * Xᴴ * Y).trace = (Xᴴ * (Y * derivGenH D₀ Vx s)).trace := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
      rw [h1, h2]
    have hM_herm : ∀ s, PreservesHermitian (M s) := fun s X => by
      dsimp only [M, derivGenM, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_add,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (hH_herm s).eq, add_comm]
    have hM_norm : ∀ s, superOpHSNorm (M s) ≤ Jp := fun s => by
      refine superOpHSNorm_le_of_bound _ hJp.le fun Y => ?_
      dsimp only [M, derivGenM, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hsNorm_smul, Complex.norm_real, Real.norm_eq_abs, show |-(1 / 4 : ℝ)| = 1 / 4 by norm_num]
      have h1 := hsNorm_add_le (derivGenH D₀ Vx s * Y) (Y * derivGenH D₀ Vx s)
      have h2 := hsNorm_mul_left_le (derivGenH D₀ Vx s) Y
      have h3 := hsNorm_mul_right_le Y (derivGenH D₀ Vx s)
      have h4 := le_trans (hH_norm s) (mul_le_mul_of_nonneg_left hVx_norm zero_le_two)
      have h5 : J ≤ Jp := le_max_left J 1
      nlinarith [hsNorm_nonneg_mat Y]
    have hM_cont : ∀ X, Continuous (fun s => M s X) := fun X => by
      dsimp only [M, derivGenM, LinearMap.coe_mk, AddHom.coe_mk]
      exact (continuous_const : Continuous (fun _ : ℝ => ((-(1 / 4 : ℝ) : ℝ) : ℂ))).smul
        ((hH_cont.mul continuous_const).add (continuous_const.mul hH_cont))
    have hM_orth : ∀ s, hsInner (M s (Ω s)) (Ω s) = 0 := fun s => by
      have hDs := partialInsertionHam_isHermitian I Λ x s
      have hΩ_sq : Ω s * Ω s = gibbsState (partialInsertionHam I Λ x s) :=
        gibbsPurif_sq_eq_gibbsState hDs
      have hΩh : (Ω s)ᴴ = Ω s := by
        dsimp only [Ω]; unfold gibbsPurif
        exact (cfc_isHermitian_poly (gibbsState_isState hDs).1.isHermitian Real.sqrt).eq
      have h1 : hsInner (M s (Ω s)) (Ω s) =
          ((-(1 / 2 : ℝ) : ℝ) : ℂ) * (derivGenH D₀ Vx s * gibbsState (partialInsertionHam I Λ x s)).trace := by
        dsimp only [M, derivGenM, LinearMap.coe_mk, AddHom.coe_mk]
        unfold hsInner
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_add,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (hH_herm s).eq, hΩh,
          Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]
        have ht1 : (Ω s * derivGenH D₀ Vx s * Ω s).trace =
            (derivGenH D₀ Vx s * gibbsState (partialInsertionHam I Λ x s)).trace := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hΩ_sq]
        have ht2 : (derivGenH D₀ Vx s * Ω s * Ω s).trace =
            (derivGenH D₀ Vx s * gibbsState (partialInsertionHam I Λ x s)).trace := by
          rw [Matrix.mul_assoc, hΩ_sq]
        rw [ht1, ht2]; push_cast; ring
      rw [h1, hDs_eq s, hH_tr0 s, mul_zero]
    -- Full-lattice resolvents `A_f j s`, `Q_f j s`, `P_f j s`
    let A_f : ℕ → ℝ → SuperOp d q Λ := fun j s =>
      ballDirOp (partialInsertionHam I Λ x s) (Finset.filter_subset (fun y => l1Dist x y ≤ R_seq j) Λ)
    let Q_f : ℕ → ℝ → SuperOp d q Λ := fun j s => superOpQ (A_f j s) (α_seq j)
    let P_f : ℕ → ℝ → SuperOp d q Λ := fun j s => superOpP (A_f j s) (α_seq j)
    have hA_psd : ∀ j s, (vecMat32 (A_f j s)).PosSemidef := fun j s =>
      (ballDirOp_props (partialInsertionHam_isHermitian I Λ x s) _).1
    have hA_herm : ∀ j s, PreservesHermitian (A_f j s) := fun j s =>
      (ballDirOp_props (partialInsertionHam_isHermitian I Λ x s) _).2.1
    have hA_kill : ∀ j s, A_f j s (Ω s) = 0 := fun j s =>
      (ballDirOp_props (partialInsertionHam_isHermitian I Λ x s) _).2.2.2
    have hA_cont : ∀ j X, ContinuousOn (fun s => A_f j s X) (Set.Icc (0 : ℝ) 1) := fun j X => by
      have heq : (fun s : ℝ => A_f j s X) =
          fun s : ℝ => ballDirOp (D₀ + (s : ℂ) • Vx) (Finset.filter_subset (fun y => l1Dist x y ≤ R_seq j) Λ) X :=
        funext fun s => by dsimp only [A_f]; rw [hDs_eq s]
      rw [heq]; exact (continuous_ballDirOp_affine _ hD₀_h hVx_h X).continuousOn
    have hQ_cont : ∀ j X, ContinuousOn (fun s => Q_f j s X) (Set.Icc (0 : ℝ) 1) := fun j X =>
      (continuousOn_superOpQP (hα_pos j) (A_f j) (hA_cont j) (fun s _ => hA_psd j s)).1 X
    have hP_cont : ∀ j X, ContinuousOn (fun s => P_f j s X) (Set.Icc (0 : ℝ) 1) := fun j X =>
      (continuousOn_superOpQP (hα_pos j) (A_f j) (hA_cont j) (fun s _ => hA_psd j s)).2 X
    -- Bound `superOpHSNorm (iterR Q_f M k) ≤ C_R * exp(-c_comb * R_seq k)` for ALL `k ≥ 1` and `s ∈ [0, 1]`!
    have hR_decay : ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 → ∀ k : ℕ, 1 ≤ k →
        superOpHSNorm (iterR (fun j => Q_f j s) (M s) k) ≤
          C_R * Real.exp (-c_comb * (R_seq k : ℝ)) := by
      intro s hs k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      -- Bound via `hsInner X (R_{m+1} Y) = hsInner (U_{m+1} X) (M (U_{m+1} Y))`!
      have hQ_sa : ∀ j X Y, hsInner (Q_f j s X) Y = hsInner X (Q_f j s Y) :=
        fun j => (superOpQP_props (hA_psd j s) (hα_pos j)).1
      have hQ_n : ∀ j, superOpHSNorm (Q_f j s) ≤ 1 :=
        fun j => (superOpQP_props (hA_psd j s) (hα_pos j)).2.2.1
      have hU_diff : ∀ X : Op d q Λ,
          hsNorm (iterU (fun j => Q_f j s) (m + 1) X - Q_f m s X) ≤
            (1 / 2 : ℝ) * C_tel * Real.exp (-c_comb * (R_seq (m + 1) : ℝ)) * hsNorm X := by
        intro X
        have htel := iterU_telescope_le (Q_f := fun j => Q_f j s) (P_f := fun j => P_f j s)
          (fun _ => rfl) hQ_n (Q_f m s X) m
        have hterm : ∀ j ∈ Finset.range m,
            hsNorm (P_f j s (Q_f m s X)) ≤
              (1 / 4 : ℝ) * Real.exp (-(a₀ / 2) * (R_seq m : ℝ) ^ (6 * d)) * hsNorm X := by
          intro j hj
          have hjm : j < m := Finset.mem_range.mp hj
          have hPY := (superOpQP_props (hA_psd j s) (hα_pos j)).2.2.2.2.2.1 (Q_f m s X)
          have hBsub : ball Λ x (R_seq j) ⊆ ball Λ x (R_seq m) := fun w hw => by
            have hw' := Finset.mem_filter.mp hw
            exact Finset.mem_filter.mpr ⟨hw'.1, le_trans hw'.2 (hR_mono j m hjm.le)⟩
          have hmono := ballDirOp_mono (partialInsertionHam_isHermitian I Λ x s)
            (Finset.filter_subset _ _) (Finset.filter_subset _ _) hBsub (Q_f m s X)
          have hQAQ := (superOpQP_props (hA_psd m s) (hα_pos m)).2.2.2.2.1 X
          have hsq : (hsNorm (P_f j s (Q_f m s X))) ^ 2 ≤
              (1 / 16 : ℝ) * (α_seq m / α_seq j) * (hsNorm X) ^ 2 := by
            have h1 := le_trans hPY (mul_le_mul_of_nonneg_left (le_trans hmono hQAQ) (by positivity))
            have hrew : (4 * α_seq j)⁻¹ * (α_seq m / 4 * hsNorm X ^ 2) =
                (1 / 16 : ℝ) * (α_seq m / α_seq j) * hsNorm X ^ 2 := by
              field_simp [(hα_pos j).ne']; ring
            linarith
          have hratio : α_seq m / α_seq j ≤ Real.exp (-a₀ * (R_seq m : ℝ) ^ (6 * d)) := by
            dsimp only [α_seq]
            have h1 : (1 / 2 : ℝ) * Real.exp (-2 * a₀ * (R_seq m : ℝ) ^ (6 * d)) /
                ((1 / 2 : ℝ) * Real.exp (-2 * a₀ * (R_seq j : ℝ) ^ (6 * d))) =
                Real.exp (-2 * a₀ * ((R_seq m : ℝ) ^ (6 * d) - (R_seq j : ℝ) ^ (6 * d))) := by
              rw [mul_div_mul_left _ _ (by norm_num), ← Real.exp_sub]; congr 1; ring
            rw [h1]; apply Real.exp_le_exp.mpr
            have hRj_half : (R_seq j : ℝ) ≤ (R_seq m : ℝ) / 2 := by
              have hnat : 2 * R_seq j ≤ R_seq m := by
                dsimp only [R_seq]
                have hp : 2 ^ (j + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hjm)
                rw [pow_succ'] at hp; nlinarith
              have hreal : 2 * (R_seq j : ℝ) ≤ (R_seq m : ℝ) := by exact_mod_cast hnat
              linarith
            have hRjp : (R_seq j : ℝ) ^ (6 * d) ≤ (R_seq m : ℝ) ^ (6 * d) / 2 := by
              have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hRj_half (6 * d)
              rw [div_pow] at h1
              have h2p : (2 : ℝ) ≤ (2 : ℝ) ^ (6 * d) := by
                calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
                  _ ≤ (2 : ℝ) ^ (6 * d) := pow_le_pow_right₀ (by norm_num) h6d_pos
              exact le_trans h1 (div_le_div_of_nonneg_left (by positivity) two_pos h2p)
            nlinarith
          have hsq2 : (hsNorm (P_f j s (Q_f m s X))) ^ 2 ≤
              ((1 / 4 : ℝ) * Real.exp (-(a₀ / 2) * (R_seq m : ℝ) ^ (6 * d)) * hsNorm X) ^ 2 := by
            have hrt : (Real.exp (-(a₀ / 2) * (R_seq m : ℝ) ^ (6 * d))) ^ 2 =
                Real.exp (-a₀ * (R_seq m : ℝ) ^ (6 * d)) := by
              rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
            rw [mul_pow, mul_pow, hrt]
            have h16 : (1 / 4 : ℝ) ^ 2 = 1 / 16 := by norm_num
            rw [h16]
            exact le_trans hsq (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hratio (by norm_num)) (sq_nonneg _))
          have hnnR : 0 ≤ (1 / 4 : ℝ) * Real.exp (-(a₀ / 2) * (R_seq m : ℝ) ^ (6 * d)) * hsNorm X :=
            mul_nonneg (by positivity) (hsNorm_nonneg_mat X)
          nlinarith [hsNorm_nonneg_mat (P_f j s (Q_f m s X))]
        have hsum_le : ∑ j ∈ Finset.range m, hsNorm (P_f j s (Q_f m s X)) ≤
            (m : ℝ) * ((1 / 4 : ℝ) * Real.exp (-(a₀ / 2) * (R_seq m : ℝ) ^ (6 * d)) * hsNorm X) := by
          have hs := Finset.sum_le_sum hterm
          simpa [Finset.sum_const, nsmul_eq_mul] using hs
        have hm_le_Rm : (m : ℝ) ≤ (R_seq m : ℝ) := by
          have h1 : m ≤ 2 ^ m := (Nat.lt_two_pow_self (n := m)).le
          have h2 : 2 ^ m ≤ R_seq m := by dsimp only [R_seq]; exact Nat.le_mul_of_pos_right _ (by omega)
          exact_mod_cast le_trans h1 h2
        have hRm1 : (1 : ℝ) ≤ (R_seq m : ℝ) := by exact_mod_cast le_trans (by omega : 1 ≤ R_min) (hR_ge_Rmin m)
        have hRm_pow : (R_seq m : ℝ) ≤ (R_seq m : ℝ) ^ (6 * d) := by
          calc (R_seq m : ℝ) = (R_seq m : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (R_seq m : ℝ) ^ (6 * d) := pow_le_pow_right₀ hRm1 h6d_pos
        have hRm_absorb : (R_seq m : ℝ) * Real.exp (-(a₀ / 4) * (R_seq m : ℝ)) ≤ 4 / a₀ := by
          have h1 : (a₀ / 4) * (R_seq m : ℝ) ≤ Real.exp ((a₀ / 4) * (R_seq m : ℝ)) := by
            linarith [Real.add_one_le_exp ((a₀ / 4) * (R_seq m : ℝ))]
          have h2 : Real.exp (-(a₀ / 4) * (R_seq m : ℝ)) = (Real.exp ((a₀ / 4) * (R_seq m : ℝ)))⁻¹ := by
            rw [← Real.exp_neg]; congr 1; ring
          rw [h2, mul_inv_le_iff₀ (Real.exp_pos _)]
          have h3 : (4 / a₀) * ((a₀ / 4) * (R_seq m : ℝ)) = (R_seq m : ℝ) := by field_simp [ha₀.ne']
          nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 / a₀)]
        have hexp_split : Real.exp (-(a₀ / 2) * (R_seq m : ℝ) ^ (6 * d)) ≤
            Real.exp (-(a₀ / 4) * (R_seq m : ℝ)) * Real.exp (-c_comb * (R_seq (m + 1) : ℝ)) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
          have hRm1_eq : (R_seq (m + 1) : ℝ) = 2 * (R_seq m : ℝ) := by
            dsimp only [R_seq]; rw [pow_succ']; push_cast; ring
          have hcc : c_comb ≤ a₀ / 4 := min_le_right _ _
          have hRm_pow2 : 2 * (R_seq m : ℝ) ≤ (R_seq m : ℝ) ^ (6 * d) := by
            have hRm2 : (2 : ℝ) ≤ (R_seq m : ℝ) := by exact_mod_cast le_trans hRmin2 (hR_ge_Rmin m)
            have h6d2 : 2 ≤ 6 * d := by omega
            calc 2 * (R_seq m : ℝ) ≤ (R_seq m : ℝ) * (R_seq m : ℝ) := by nlinarith
              _ = (R_seq m : ℝ) ^ 2 := (sq _).symm
              _ ≤ (R_seq m : ℝ) ^ (6 * d) := pow_le_pow_right₀ hRm1 h6d2
          rw [hRm1_eq]; nlinarith [ha₀, hRm_pow2, hcc]
        calc hsNorm (iterU (fun j => Q_f j s) (m + 1) X - Q_f m s X)
            ≤ ∑ j ∈ Finset.range m, hsNorm (P_f j s (Q_f m s X)) := htel
          _ ≤ (m : ℝ) * ((1 / 4 : ℝ) * Real.exp (-(a₀ / 2) * (R_seq m : ℝ) ^ (6 * d)) * hsNorm X) := hsum_le
          _ ≤ (R_seq m : ℝ) * ((1 / 4 : ℝ) * (Real.exp (-(a₀ / 4) * (R_seq m : ℝ)) *
                Real.exp (-c_comb * (R_seq (m + 1) : ℝ))) * hsNorm X) := by
              apply mul_le_mul hm_le_Rm _ (mul_nonneg (by positivity) (hsNorm_nonneg_mat X)) (by positivity)
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_split (by norm_num)) (hsNorm_nonneg_mat X)
          _ = (1 / 4 : ℝ) * ((R_seq m : ℝ) * Real.exp (-(a₀ / 4) * (R_seq m : ℝ))) *
                Real.exp (-c_comb * (R_seq (m + 1) : ℝ)) * hsNorm X := by ring
          _ ≤ (1 / 4 : ℝ) * (4 / a₀) * Real.exp (-c_comb * (R_seq (m + 1) : ℝ)) * hsNorm X :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hRm_absorb (by norm_num)) (Real.exp_pos _).le) (hsNorm_nonneg_mat X)
          _ ≤ (1 / 2 : ℝ) * C_tel * Real.exp (-c_comb * (R_seq (m + 1) : ℝ)) * hsNorm X := by
              apply mul_le_mul_of_nonneg_right _ (hsNorm_nonneg_mat X)
              apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
              dsimp only [C_tel]; linarith [show 0 < 4 / a₀ by positivity]
      -- Now bound `superOpHSNorm (iterR Q_f M (m + 1))` using `hQMQ` + `hU_diff`!
      refine superOpHSNorm_le_of_bound _ (by positivity) fun Y => ?_
      by_cases hY0 : hsNorm Y = 0
      · have hY : Y = 0 := hsNorm_eq_zero_iff_mat.mp hY0; subst hY; simp [hsNorm_zero]
      · have hYpos : 0 < hsNorm Y := lt_of_le_of_ne (hsNorm_nonneg_mat Y) (Ne.symm hY0)
        set W := iterR (fun j => Q_f j s) (M s) (m + 1) Y
        by_cases hW0 : hsNorm W = 0
        · rw [hW0]; positivity
        · have hWpos : 0 < hsNorm W := lt_of_le_of_ne (hsNorm_nonneg_mat W) (Ne.symm hW0)
          let Xhat : Op d q Λ := (((hsNorm W)⁻¹ : ℝ) : ℂ) • W
          let Yhat : Op d q Λ := (((hsNorm Y)⁻¹ : ℝ) : ℂ) • Y
          have hXhat1 : hsNorm Xhat = 1 := by
            dsimp only [Xhat]; rw [hsNorm_smul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hWpos), inv_mul_cancel₀ hWpos.ne']
          have hYhat1 : hsNorm Yhat = 1 := by
            dsimp only [Yhat]; rw [hsNorm_smul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hYpos), inv_mul_cancel₀ hYpos.ne']
          have hpair_val : ‖hsInner Xhat (iterR (fun j => Q_f j s) (M s) (m + 1) Yhat)‖ = hsNorm W / hsNorm Y := by
            have h1 : iterR (fun j => Q_f j s) (M s) (m + 1) Yhat = (((hsNorm Y)⁻¹ : ℝ) : ℂ) • W := by
              dsimp only [Yhat, W]; rw [map_smul]
            rw [h1]; dsimp only [Xhat]
            have h3 : hsInner ((((hsNorm W)⁻¹ : ℝ) : ℂ) • W) ((((hsNorm Y)⁻¹ : ℝ) : ℂ) • W) =
                (((hsNorm W / hsNorm Y : ℝ)) : ℂ) := by
              unfold hsInner
              rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
                Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
              have hWtr : (Wᴴ * W).trace = (((hsNorm W) ^ 2 : ℝ) : ℂ) := by
                have him : (Wᴴ * W).trace.im = 0 := by
                  have hstar : star (Wᴴ * W).trace = (Wᴴ * W).trace := by
                    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
                  have := congrArg Complex.im hstar; simp at this; linarith
                rw [hsNorm_sq]; exact Complex.ext rfl (by simp [him])
              rw [hWtr]; norm_cast; field_simp [hWpos.ne', hYpos.ne']
            rw [h3, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hWpos hYpos)]
          let u := iterU (fun j => Q_f j s) (m + 1) Xhat
          let u₀ := Q_f m s Xhat
          let v := iterU (fun j => Q_f j s) (m + 1) Yhat
          let v₀ := Q_f m s Yhat
          have hcs : ∀ A B : Op d q Λ, ‖hsInner A B‖ ≤ hsNorm A * hsNorm B := fun A B => by
            rw [← inner_matToVec32]
            exact le_trans (norm_inner_le_norm (𝕜 := ℂ) _ _) (by rw [norm_matToVec32, norm_matToVec32])
          have hsplit : hsInner Xhat (iterR (fun j => Q_f j s) (M s) (m + 1) Yhat) =
              hsInner Xhat ((Q_f m s).comp ((M s).comp (Q_f m s)) Yhat) +
              hsInner (u - u₀) (M s v₀) + hsInner u (M s (v - v₀)) := by
            rw [iterR_hsInner_iterU hQ_sa]
            have h1 : hsInner Xhat ((Q_f m s).comp ((M s).comp (Q_f m s)) Yhat) = hsInner u₀ (M s v₀) := by
              dsimp only [u₀, v₀, LinearMap.comp_apply]; rw [← hQ_sa m]
            rw [h1]
            have hlin1 : hsInner u (M s v) = hsInner u (M s v₀) + hsInner u (M s (v - v₀)) := by
              unfold hsInner; rw [map_sub, Matrix.mul_sub, Matrix.trace_sub]; ring
            have hlin2 : hsInner u (M s v₀) = hsInner u₀ (M s v₀) + hsInner (u - u₀) (M s v₀) := by
              unfold hsInner; rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub]; ring
            rw [hlin1, hlin2]
          have ht1 : ‖hsInner Xhat ((Q_f m s).comp ((M s).comp (Q_f m s)) Yhat)‖ ≤
              C_low * Real.exp (-c_comb * (R_seq (m + 1) : ℝ)) := by
            have hqmq := hQMQ I Λ hFam x hx s hs (R_seq m) (hR_ge_Rmin m)
            have hexp : Real.exp (-c_low * (R_seq m : ℝ)) ≤ Real.exp (-c_comb * (R_seq (m + 1) : ℝ)) := by
              apply Real.exp_le_exp.mpr
              have hRm1 : (R_seq (m + 1) : ℝ) = 2 * (R_seq m : ℝ) := by
                dsimp only [R_seq]; rw [pow_succ']; push_cast; ring
              have hcc : c_comb ≤ c_low / 2 := min_le_left _ _
              rw [hRm1]; nlinarith [Nat.cast_nonneg (α := ℝ) (R_seq m)]
            calc ‖hsInner Xhat ((Q_f m s).comp ((M s).comp (Q_f m s)) Yhat)‖
                ≤ hsNorm Xhat * hsNorm ((Q_f m s).comp ((M s).comp (Q_f m s)) Yhat) := hcs _ _
              _ ≤ 1 * (superOpHSNorm ((Q_f m s).comp ((M s).comp (Q_f m s))) * 1) := by
                  rw [hXhat1]; exact mul_le_mul_of_nonneg_left
                    (by simpa [hYhat1] using hsNorm_apply_le ((Q_f m s).comp ((M s).comp (Q_f m s))) Yhat) zero_le_one
              _ ≤ C_low * Real.exp (-c_low * (R_seq m : ℝ)) := by rw [one_mul, mul_one]; exact hqmq
              _ ≤ C_low * Real.exp (-c_comb * (R_seq (m + 1) : ℝ)) :=
                  mul_le_mul_of_nonneg_left hexp hC_low.le
          have ht2 : ‖hsInner (u - u₀) (M s v₀)‖ ≤
              (1 / 2 : ℝ) * Jp * C_tel * Real.exp (-c_comb * (R_seq (m + 1) : ℝ)) := by
            have hv0_1 : hsNorm v₀ ≤ 1 := le_trans (hsNorm_apply_le _ Yhat) (by rw [hYhat1, mul_one]; exact hQ_n m)
            have hMv0 : hsNorm (M s v₀) ≤ Jp := le_trans (hsNorm_apply_le (M s) v₀)
              (le_trans (mul_le_mul (hM_norm s) hv0_1 (hsNorm_nonneg_mat v₀) hJp.le) (by linarith))
            have hdu := hU_diff Xhat; rw [hXhat1, mul_one] at hdu
            calc ‖hsInner (u - u₀) (M s v₀)‖ ≤ hsNorm (u - u₀) * hsNorm (M s v₀) := hcs _ _
              _ ≤ ((1 / 2 : ℝ) * C_tel * Real.exp (-c_comb * (R_seq (m + 1) : ℝ))) * Jp :=
                  mul_le_mul hdu hMv0 (hsNorm_nonneg_mat _) (by positivity)
              _ = (1 / 2 : ℝ) * Jp * C_tel * Real.exp (-c_comb * (R_seq (m + 1) : ℝ)) := by ring
          have ht3 : ‖hsInner u (M s (v - v₀))‖ ≤
              (1 / 2 : ℝ) * Jp * C_tel * Real.exp (-c_comb * (R_seq (m + 1) : ℝ)) := by
            have hu_1 : hsNorm u ≤ 1 := le_trans (hsNorm_apply_le _ Xhat)
              (by rw [hXhat1, mul_one]; exact superOpHSNorm_iterU_le hQ_n (m + 1))
            have hdv := hU_diff Yhat; rw [hYhat1, mul_one] at hdv
            have hMdv : hsNorm (M s (v - v₀)) ≤ Jp * ((1 / 2 : ℝ) * C_tel * Real.exp (-c_comb * (R_seq (m + 1) : ℝ))) :=
              le_trans (hsNorm_apply_le (M s) (v - v₀))
                (mul_le_mul (hM_norm s) hdv (hsNorm_nonneg_mat _) hJp.le)
            calc ‖hsInner u (M s (v - v₀))‖ ≤ hsNorm u * hsNorm (M s (v - v₀)) := hcs _ _
              _ ≤ 1 * (Jp * ((1 / 2 : ℝ) * C_tel * Real.exp (-c_comb * (R_seq (m + 1) : ℝ)))) :=
                  mul_le_mul hu_1 hMdv (hsNorm_nonneg_mat _) zero_le_one
              _ = (1 / 2 : ℝ) * Jp * C_tel * Real.exp (-c_comb * (R_seq (m + 1) : ℝ)) := by ring
          have hbd : hsNorm W / hsNorm Y ≤ C_R * Real.exp (-c_comb * (R_seq (m + 1) : ℝ)) := by
            rw [← hpair_val, hsplit]
            have htri := le_trans
              (norm_add_le
                (hsInner Xhat ((Q_f m s).comp ((M s).comp (Q_f m s)) Yhat) + hsInner (u - u₀) (M s v₀))
                (hsInner u (M s (v - v₀))))
              (add_le_add (norm_add_le _ _) le_rfl)
            dsimp only [C_R]; linarith
          exact (div_le_iff₀ hYpos).mp hbd
    -- Choose `K_max` so that `ball Λ x (R_seq K_max) = Λ`!
    let diam_x : ℕ := Λ.sup (fun z => l1Dist x z)
    have hK_ex : ∃ K : ℕ, diam_x ≤ R_seq K := ⟨diam_x, by
      dsimp only [R_seq]
      exact le_trans (Nat.lt_two_pow_self (n := diam_x)).le (Nat.le_mul_of_pos_right _ (by omega))⟩
    let K_max : ℕ := Nat.find hK_ex
    have hK_diam : diam_x ≤ R_seq K_max := Nat.find_spec hK_ex
    have hball_Kmax : ball Λ x (R_seq K_max) = Λ := by
      ext z; simp only [ball, Finset.mem_filter, and_iff_left_iff_imp]
      intro hz; exact le_trans (Finset.le_sup (f := fun w => l1Dist x w) hz) hK_diam
    -- Define the full generator `G(s) = (∑ k < K_max, G_k(s)) + rank2Skew (Ω s) (R_{K_max}(s) (Ω s))`!
    let G_part : ℝ → SuperOp d q Λ := fun s =>
      ∑ k ∈ Finset.range K_max, iterG (fun j => Q_f j s) (fun j => P_f j s) (M s) k
    let w_tail : ℝ → Op d q Λ := fun s => iterR (fun j => Q_f j s) (M s) K_max (Ω s)
    let G_tail : ℝ → SuperOp d q Λ := fun s => rank2Skew (Ω s) (w_tail s)
    let G : ℝ → SuperOp d q Λ := fun s => G_part s + G_tail s
    have hΩ_cont : Continuous Ω := by
      have heq : Ω = fun (s : ℝ) =>
          (((Real.sqrt (Complex.re (matExp (-(D₀ + (s : ℂ) • Vx))).trace))⁻¹ : ℝ) : ℂ) •
            matExp (((-(1 / 2 : ℝ) : ℝ) : ℂ) • (D₀ + (s : ℂ) • Vx)) :=
        funext fun s => by dsimp only [Ω]; rw [hDs_eq s]; exact gibbsPurif_eq_invSqrtZ_smul_matExp (by rw [← hDs_eq s]; exact partialInsertionHam_isHermitian I Λ x s)
      rw [heq]
      have hbase : Continuous (fun s : ℝ => D₀ + (s : ℂ) • Vx) :=
        continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
      have hexp1 : Continuous (fun s : ℝ => matExp (-(D₀ + (s : ℂ) • Vx))) :=
        (continuous_matExp_32 (n := Config d q Λ)).comp hbase.neg
      have hexp2 : Continuous (fun s : ℝ => matExp (((-(1 / 2 : ℝ) : ℝ) : ℂ) • (D₀ + (s : ℂ) • Vx))) :=
        (continuous_matExp_32 (n := Config d q Λ)).comp
          ((continuous_const : Continuous (fun _ : ℝ => ((-(1 / 2 : ℝ) : ℝ) : ℂ))).smul hbase)
      have htr : Continuous (fun s : ℝ => Complex.re (matExp (-(D₀ + (s : ℂ) • Vx))).trace) :=
        Complex.continuous_re.comp
          ((Matrix.traceLinearMap (Config d q Λ) ℂ ℂ).continuous_of_finiteDimensional.comp hexp1)
      have hne : ∀ s : ℝ, Real.sqrt (Complex.re (matExp (-(D₀ + (s : ℂ) • Vx))).trace) ≠ 0 := fun s => by
        have hDs := partialInsertionHam_isHermitian I Λ x s
        rw [← hDs_eq s, matExp_neg_eq_gibbsUnnorm hDs]
        obtain ⟨htr', hpos⟩ := gibbsUnnorm_trace_pos hDs
        rw [htr', Complex.ofReal_re]; exact (Real.sqrt_pos.mpr hpos).ne'
      exact (Complex.continuous_ofReal.comp ((Real.continuous_sqrt.comp htr).inv₀ hne)).smul hexp2
    have hΩ_props : ∀ s : ℝ, (Ω s).IsHermitian ∧ hsNorm (Ω s) = 1 := fun s => by
      have hDs := partialInsertionHam_isHermitian I Λ x s
      have hst := gibbsState_isState hDs
      have hH : (Ω s).IsHermitian := by
        dsimp only [Ω]; unfold gibbsPurif
        exact cfc_isHermitian_poly hst.1.isHermitian Real.sqrt
      have h1 : hsNorm (Ω s) = 1 := by
        have hsq : (hsNorm (Ω s)) ^ 2 = 1 := by
          rw [hsNorm_sq, hH.eq]
          have hΩ2 : Ω s * Ω s = gibbsState (partialInsertionHam I Λ x s) :=
            gibbsPurif_sq_eq_gibbsState hDs
          rw [hΩ2, hst.2, Complex.one_re]
        nlinarith [hsNorm_nonneg_mat (Ω s)]
      exact ⟨hH, h1⟩
    have hw_props : ∀ s : ℝ, (w_tail s).IsHermitian ∧ hsInner (w_tail s) (Ω s) = 0 := fun s => by
      have hQ_sa : ∀ j X Y, hsInner (Q_f j s X) Y = hsInner X (Q_f j s Y) :=
        fun j => (superOpQP_props (hA_psd j s) (hα_pos j)).1
      have hQ_h : ∀ j, PreservesHermitian (Q_f j s) :=
        fun j => (superOpQP_preservesHermitian (hA_psd j s) (hα_pos j) (hA_herm j s)).1
      have hQ_Ω : ∀ j, Q_f j s (Ω s) = Ω s :=
        fun j => ((superOpQP_props (hA_psd j s) (hα_pos j)).2.2.2.2.2.2 (Ω s) (hA_kill j s)).2
      have hU_Ω : ∀ k, iterU (fun j => Q_f j s) k (Ω s) = Ω s := by
        intro k; induction k with
        | zero => rfl
        | succ k ih => dsimp only [iterU, LinearMap.comp_apply]; rw [hQ_Ω k, ih]
      refine ⟨?_, ?_⟩
      · change (w_tail s)ᴴ = w_tail s
        dsimp only [w_tail]
        rw [← iterR_preservesHermitian hQ_h (hM_herm s) K_max (Ω s), (hΩ_props s).1.eq]
      · have hsym : hsInner (w_tail s) (Ω s) = star (hsInner (Ω s) (w_tail s)) := by
          unfold hsInner; rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        rw [hsym]; dsimp only [w_tail]
        rw [iterR_hsInner_iterU hQ_sa K_max (Ω s) (Ω s), hU_Ω K_max]
        have hsym2 : hsInner (Ω s) (M s (Ω s)) = star (hsInner (M s (Ω s)) (Ω s)) := by
          unfold hsInner; rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        rw [hsym2, hM_orth s, star_zero, star_zero]
    -- Verify the 5 conditions for `G`:
    have hG_cont : ∀ X : Op d q Λ, ContinuousOn (fun s => G s X) (Set.Icc (0 : ℝ) 1) := by
      intro X
      have h1 : ContinuousOn (fun s => G_part s X) (Set.Icc (0 : ℝ) 1) := by
        dsimp only [G_part]; simp only [LinearMap.sum_apply]
        exact continuousOn_finsetSum _ fun k _ =>
          continuousOn_iterG Q_f P_f M hQ_cont hP_cont (fun Y => (hM_cont Y).continuousOn) k X
      have h2 : ContinuousOn (fun s => G_tail s X) (Set.Icc (0 : ℝ) 1) := by
        have hw_cont : ContinuousOn w_tail (Set.Icc (0 : ℝ) 1) := by
          have hR_c := continuousOn_iterR Q_f M hQ_cont (fun Y => (hM_cont Y).continuousOn) K_max
          -- `w_tail s = R_{K_max} s (Ω s)` is continuous by expanding `Ω s` in matrix units!
          have hΩ_eq : ∀ s : ℝ, Ω s = ∑ a : Config d q Λ, ∑ b : Config d q Λ, (Ω s a b) • Matrix.single a b (1 : ℂ) := fun s => by
            ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
            rw [Finset.sum_eq_single i]
            · rw [Finset.sum_eq_single j]; · simp [Matrix.single]
              · intro b _ hb; simp [Matrix.single, hb]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [Matrix.single, ha]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hrew : w_tail = fun s => ∑ a : Config d q Λ, ∑ b : Config d q Λ,
              (Ω s a b) • iterR (fun j => Q_f j s) (M s) K_max (Matrix.single a b (1 : ℂ)) := by
            funext s; dsimp only [w_tail]; conv_lhs => rw [hΩ_eq s]; simp only [map_sum, map_smul]
          rw [hrew]
          refine continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ => ?_
          let ev : Op d q Λ →ₗ[ℂ] ℂ := { toFun := fun Z => Z a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          exact (ev.continuous_of_finiteDimensional.comp hΩ_cont).continuousOn.smul (hR_c _)
        dsimp only [G_tail, rank2Skew, LinearMap.coe_mk, AddHom.coe_mk]
        have hin_cont : ∀ (f : ℝ → Op d q Λ), ContinuousOn f (Set.Icc (0 : ℝ) 1) →
            ContinuousOn (fun s => hsInner (f s) X) (Set.Icc (0 : ℝ) 1) := fun f hf => by
          let l : Op d q Λ →ₗ[ℂ] ℂ :=
            { toFun := fun Z => (Z * X).trace
              map_add' := fun A B => by rw [Matrix.add_mul, Matrix.trace_add]
              map_smul' := fun c A => by simp [Matrix.smul_mul, Matrix.trace_smul] }
          let adj : Op d q Λ →ₗ[ℝ] Op d q Λ :=
            { toFun := Matrix.conjTranspose, map_add' := Matrix.conjTranspose_add,
              map_smul' := fun r A => by ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul] }
          exact l.continuous_of_finiteDimensional.comp_continuousOn
            (adj.continuous_of_finiteDimensional.comp_continuousOn hf)
        exact ((hin_cont Ω hΩ_cont.continuousOn).smul hw_cont).sub
          ((hin_cont w_tail hw_cont).smul hΩ_cont.continuousOn)
      exact h1.add h2
    have hG_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Ω (G s (Ω s)) s := by
      intro s _
      have hGΩ : G s (Ω s) = M s (Ω s) := by
        dsimp only [G, G_part, G_tail, LinearMap.add_apply]
        have hQ_Ω : ∀ j, Q_f j s (Ω s) = Ω s :=
          fun j => ((superOpQP_props (hA_psd j s) (hα_pos j)).2.2.2.2.2.2 (Ω s) (hA_kill j s)).2
        have hP_Ω : ∀ j, P_f j s (Ω s) = 0 :=
          fun j => ((superOpQP_props (hA_psd j s) (hα_pos j)).2.2.2.2.2.2 (Ω s) (hA_kill j s)).1
        have htel := iterG_telescope (Q_f := fun j => Q_f j s) (P_f := fun j => P_f j s)
          (M₀ := M s) (Ω := Ω s) (fun _ => rfl) hQ_Ω hP_Ω K_max
        have hrk := (rank2Skew_props (Ω s) (w_tail s) (hΩ_props s).1 (hw_props s).1
          (hΩ_props s).2 (hw_props s).2).2.2.1
        rw [htel, hrk]; dsimp only [w_tail]; abel
      rw [hGΩ]
      have heq_Ω : Ω = fun (t : ℝ) => gibbsPurif (D₀ + (t : ℂ) • Vx) := funext fun t => by dsimp only [Ω]; rw [hDs_eq t]
      rw [heq_Ω]; simpa [M, hDs_eq s] using hΩ_deriv s
    have hG_herm : ∀ s ∈ Set.Icc (0 : ℝ) 1, PreservesHermitian (G s) := fun s _ X => by
      have hQ_h : ∀ j, PreservesHermitian (Q_f j s) :=
        fun j => (superOpQP_preservesHermitian (hA_psd j s) (hα_pos j) (hA_herm j s)).1
      have hP_h : ∀ j, PreservesHermitian (P_f j s) :=
        fun j => (superOpQP_preservesHermitian (hA_psd j s) (hα_pos j) (hA_herm j s)).2
      have h1 : PreservesHermitian (G_part s) := fun Y => by
        dsimp only [G_part]; simp only [LinearMap.sum_apply, Matrix.conjTranspose_sum]
        exact Finset.sum_congr rfl fun k _ => iterG_preservesHermitian hQ_h hP_h (hM_herm s) k Y
      have h2 := (rank2Skew_props (Ω s) (w_tail s) (hΩ_props s).1 (hw_props s).1
        (hΩ_props s).2 (hw_props s).2).2.1
      dsimp only [G, G_tail, LinearMap.add_apply]; rw [h1 X, h2 X, Matrix.conjTranspose_add]
    have hG_skew : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X Y, hsInner (G s X) Y = -hsInner X (G s Y) := fun s _ X Y => by
      have hQ_sa : ∀ j A B, hsInner (Q_f j s A) B = hsInner A (Q_f j s B) :=
        fun j => (superOpQP_props (hA_psd j s) (hα_pos j)).1
      have hP_sa : ∀ j A B, hsInner (P_f j s A) B = hsInner A (P_f j s B) :=
        fun j => (superOpQP_props (hA_psd j s) (hα_pos j)).2.1
      have h1 : hsInner (G_part s X) Y = -hsInner X (G_part s Y) := by
        dsimp only [G_part]
        simp only [LinearMap.sum_apply, hsInner, Matrix.conjTranspose_sum, Matrix.sum_mul,
          Matrix.mul_sum, Matrix.trace_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ => iterG_skew hQ_sa hP_sa (hM_sa s) k X Y
      have h2 := (rank2Skew_props (Ω s) (w_tail s) (hΩ_props s).1 (hw_props s).1
        (hΩ_props s).2 (hw_props s).2).1 X Y
      dsimp only [G, G_tail, LinearMap.add_apply]
      have hadd1 : ∀ A B C : Op d q Λ, hsInner (A + B) C = hsInner A C + hsInner B C := fun A B C => by
        unfold hsInner; rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add]
      have hadd2 : ∀ A B C : Op d q Λ, hsInner A (B + C) = hsInner A B + hsInner A C := fun A B C => by
        unfold hsInner; rw [Matrix.mul_add, Matrix.trace_add]
      rw [hadd1, hadd2, h1, h2]; ring
    -- Helper: norm of each `iterG k` and `G_tail`
    have hGk_norm : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ k : ℕ,
        superOpHSNorm (iterG (fun j => Q_f j s) (fun j => P_f j s) (M s) k) ≤
          if k = 0 then 2 * Jp else 2 * C_R * Real.exp (-c_comb * (R_seq k : ℝ)) := by
      intro s hs k
      have hP_n := (superOpQP_props (hA_psd k s) (hα_pos k)).2.2.2.1
      have hG_le : superOpHSNorm (iterG (fun j => Q_f j s) (fun j => P_f j s) (M s) k) ≤
          2 * superOpHSNorm (iterR (fun j => Q_f j s) (M s) k) := by
        unfold iterG
        have h1 := superOpHSNorm_sub_le ((P_f k s).comp (iterR (fun j => Q_f j s) (M s) k))
          ((iterR (fun j => Q_f j s) (M s) k).comp (P_f k s))
        have h2 := le_trans (superOpHSNorm_comp_le (P_f k s) (iterR (fun j => Q_f j s) (M s) k))
          (mul_le_of_le_one_left (superOpHSNorm_nonneg _) hP_n)
        have h3 := le_trans (superOpHSNorm_comp_le (iterR (fun j => Q_f j s) (M s) k) (P_f k s))
          (mul_le_of_le_one_right (superOpHSNorm_nonneg _) hP_n)
        linarith
      by_cases hk0 : k = 0
      · subst hk0; simp only [↓reduceIte]; dsimp only [iterR] at hG_le; exact le_trans hG_le (by linarith [hM_norm s])
      · simp only [hk0, ↓reduceIte]
        exact le_trans hG_le (by linarith [hR_decay s hs k (Nat.pos_of_ne_zero hk0)])
    have hGtail_norm : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        superOpHSNorm (G_tail s) ≤
          if K_max = 0 then 2 * Jp else 2 * C_R * Real.exp (-c_comb * (R_seq K_max : ℝ)) := by
      intro s hs
      have h1 := (rank2Skew_props (Ω s) (w_tail s) (hΩ_props s).1 (hw_props s).1
        (hΩ_props s).2 (hw_props s).2).2.2.2
      have h2 : hsNorm (w_tail s) ≤ superOpHSNorm (iterR (fun j => Q_f j s) (M s) K_max) := by
        simpa [(hΩ_props s).2] using hsNorm_apply_le (iterR (fun j => Q_f j s) (M s) K_max) (Ω s)
      by_cases hK0 : K_max = 0
      · simp only [hK0, ↓reduceIte]; rw [hK0] at h2; dsimp only [iterR] at h2
        exact le_trans h1 (by linarith [h2, hM_norm s])
      · simp only [hK0, ↓reduceIte]
        exact le_trans h1 (by linarith [h2, hR_decay s hs K_max (Nat.pos_of_ne_zero hK0)])
    have hsum_superOpHSNorm : ∀ {ι : Type} (S : Finset ι) (f : ι → SuperOp d q Λ),
        superOpHSNorm (∑ i ∈ S, f i) ≤ ∑ i ∈ S, superOpHSNorm (f i) := fun S f => by
      classical
      induction S using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        exact superOpHSNorm_le_of_bound 0 le_rfl fun Y => by simp [hsNorm_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact le_trans (superOpHSNorm_add_le _ _) (add_le_add le_rfl ih)
    have hG_tot : ∀ s ∈ Set.Icc (0 : ℝ) 1, superOpHSNorm (G s) ≤ C_tot := by
      intro s hs
      have h1 : superOpHSNorm (G s) ≤ superOpHSNorm (G_part s) + superOpHSNorm (G_tail s) :=
        superOpHSNorm_add_le _ _
      have hpart_le : superOpHSNorm (G_part s) ≤ 2 * Jp + 2 * C_R * K_geom := by
        refine le_trans (hsum_superOpHSNorm (Finset.range K_max) _) ?_
        have hsum_if : ∑ k ∈ Finset.range K_max, superOpHSNorm (iterG (fun j => Q_f j s) (fun j => P_f j s) (M s) k) ≤
            ∑ k ∈ Finset.range K_max, (if k = 0 then 2 * Jp else 2 * C_R * Real.exp (-c_comb * (R_seq k : ℝ))) :=
          Finset.sum_le_sum fun k _ => hGk_norm s hs k
        refine le_trans hsum_if ?_
        by_cases hK0 : K_max = 0
        · rw [hK0]; simp; positivity
        · have hsplit := Finset.sum_range_succ' (fun k => if k = 0 then 2 * Jp else 2 * C_R * Real.exp (-c_comb * (R_seq k : ℝ))) (K_max - 1)
          rw [show K_max - 1 + 1 = K_max by omega] at hsplit
          rw [hsplit]; simp only [Nat.succ_ne_zero, ↓reduceIte]
          have htail : ∑ k ∈ Finset.range (K_max - 1), 2 * C_R * Real.exp (-c_comb * (R_seq (k + 1) : ℝ)) ≤
              2 * C_R * K_geom := by
            rw [← Finset.mul_sum]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hstep : ∀ k ∈ Finset.range (K_max - 1),
                Real.exp (-c_comb * (R_seq (k + 1) : ℝ)) ≤ Real.exp (-c_comb * (0 + (k : ℝ))) := fun k _ => by
              apply Real.exp_le_exp.mpr
              have hk_le : k ≤ R_seq (k + 1) := by
                dsimp only [R_seq]
                exact le_trans (Nat.lt_two_pow_self (n := k)).le
                  (le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)) (Nat.le_mul_of_pos_right _ (by omega)))
              have hkr : (k : ℝ) ≤ (R_seq (k + 1) : ℝ) := by exact_mod_cast hk_le
              nlinarith
            have hge := le_trans (Finset.sum_le_sum hstep) (geom_tail_sum_le hc_comb 0 (K_max - 1))
            simpa [K_geom] using hge
          linarith
      have htail_le : superOpHSNorm (G_tail s) ≤ 2 * C_R + 2 * Jp := by
        have h := hGtail_norm s hs
        by_cases hK0 : K_max = 0
        · simp only [hK0, ↓reduceIte] at h; linarith [show 0 < 2 * C_R by positivity]
        · simp only [hK0, ↓reduceIte] at h
          have he1 : Real.exp (-c_comb * (R_seq K_max : ℝ)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (R_seq K_max)])
          nlinarith [show 0 < 2 * C_R by positivity, show 0 < 2 * Jp by positivity]
      -- Better bound when `K_max = 0`: `G_part = 0`!
      by_cases hK0 : K_max = 0
      · have hgp0 : G_part s = 0 := by simp [G_part, hK0]
        have hgt := hGtail_norm s hs; simp only [hK0, ↓reduceIte] at hgt
        dsimp only [G]; rw [hgp0, zero_add]; dsimp only [C_tot]; linarith [show 0 < 2 * C_R * K_geom + 2 * C_R by positivity]
      · have hgt := hGtail_norm s hs; simp only [hK0, ↓reduceIte] at hgt
        have he1 : Real.exp (-c_comb * (R_seq K_max : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (R_seq K_max)])
        dsimp only [C_tot]; nlinarith
    -- Assemble `G` and now construct `Gr` for every `r : ℕ`!
    refine ⟨G, hG_cont, hG_deriv, hG_herm, hG_skew, ?_⟩
    intro r
    -- Case 1: `r < r_thr` → `Gr := 0`!
    by_cases hr_small : r < r_thr
    · refine ⟨fun _ => 0, fun _ => continuousOn_const, fun _ _ X Y => by simp [hsInner], fun s hs => ?_⟩
      refine ⟨⟨0, fun _ _ => by ext i j; simp [embedOp, Matrix.mul_apply]⟩, ?_⟩
      rw [sub_zero]
      have hr_pow : (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹) ≤ (r_thr : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹) :=
        Real.rpow_le_rpow (Nat.cast_nonneg r) (by exact_mod_cast hr_small.le) (by positivity)
      have hexp : 1 ≤ Real.exp (c * (r_thr : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹)) *
          Real.exp (-c * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹)) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
      have hC1 : C_tot * Real.exp (c * (r_thr : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹)) ≤ C := le_max_left _ _
      calc superOpHSNorm (G s) ≤ C_tot := hG_tot s hs
        _ ≤ C_tot * (Real.exp (c * (r_thr : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹)) *
              Real.exp (-c * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹))) := by nlinarith
        _ = (C_tot * Real.exp (c * (r_thr : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹))) *
              Real.exp (-c * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹)) := by ring
        _ ≤ C * Real.exp (-c * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹)) :=
            mul_le_mul_of_nonneg_right hC1 (Real.exp_pos _).le
    push Not at hr_small
    -- Case 2: `ball Λ x r = Λ` → `Gr := G`!
    by_cases hball_full : ball Λ x r = Λ
    · refine ⟨G, hG_cont, hG_skew, fun s hs => ?_⟩
      refine ⟨?_, ?_⟩
      · -- `SuperOpSupportedIn (ball Λ x r) _ (G s)` holds trivially since `ball Λ x r = Λ`!
        have : ∀ (S : Finset (Site d)) (h : S = Λ) (hS : S ⊆ Λ), SuperOpSupportedIn S hS (G s) := by
          rintro S rfl hS
          refine ⟨G s, fun A B => ?_⟩
          haveI : Nonempty (Config d q (S \ S)) := config_nonempty_32 d q (S \ S)
          haveI : Subsingleton (Config d q (S \ S)) := ⟨fun a b => funext fun z => by rcases z with ⟨w, hw⟩; simp at hw⟩
          let a₀ : Config d q (S \ S) := Classical.arbitrary _
          have hB_sc : B = (B a₀ a₀) • (1 : Op d q (S \ S)) := by
            ext a b; rw [Subsingleton.elim a a₀, Subsingleton.elim b a₀]; simp
          have hA_eq : ∀ Z : Op d q S, embedOp hS Z = Z := fun Z => by
            ext i j; simp [embedOp]
          rw [hB_sc, embedOp_smul, embedOp_one, hA_eq A, hA_eq (G s A),
            Matrix.mul_smul, Matrix.mul_one, map_smul, Matrix.mul_smul, Matrix.mul_one]
        exact this (ball Λ x r) hball_full (Finset.filter_subset _ _)
      · rw [sub_self]
        have h0 : superOpHSNorm (0 : SuperOp d q Λ) = 0 :=
          le_antisymm (superOpHSNorm_le_of_bound 0 le_rfl fun Y => by simp [hsNorm_zero]) (superOpHSNorm_nonneg 0)
        rw [h0]; positivity
    -- Case 3: `r_thr ≤ r` AND `ball Λ x r ≠ Λ`!
    have hr_ge2 : 2 ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr_small
    have hr_ge_r0 : r₀ ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr_small
    have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    have hr_rad_ge : (R_min : ℝ) ≤ c_rad * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹) := by
      have h1 : ((R_min : ℝ) / c_rad) ^ (6 * d) ≤ (r : ℝ) := by
        have hna : Nat.ceil (((R_min : ℝ) / c_rad) ^ (6 * d)) ≤ r :=
          le_trans (by omega : Nat.ceil (((R_min : ℝ) / c_rad) ^ (6 * d)) ≤ Nat.ceil (((R_min : ℝ) / c_rad) ^ (6 * d)) + 2)
            (le_trans (le_max_right _ _) hr_small)
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast hna)
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ (((6 * d : ℕ) : ℝ)⁻¹))
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_inv_cancel₀ (by positivity : ((6 * d : ℕ) : ℝ) ≠ 0), Real.rpow_one] at h2
      exact (div_le_iff₀ hc_rad).mp h2 |>.trans (by linarith)
    -- Define `k_cut` as the first `k` with `c_rad * r^{1/(6d)} < R_seq k`!
    have hkcut_ex : ∃ k : ℕ, c_rad * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹) < (R_seq k : ℝ) := by
      let m := Nat.ceil (c_rad * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹)) + 1
      refine ⟨m, ?_⟩
      have h1 : c_rad * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹) < (m : ℝ) := by
        have := Nat.le_ceil (c_rad * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹))
        dsimp only [m]; rw [Nat.cast_add, Nat.cast_one]; linarith
      have h2 : m ≤ R_seq m := by
        dsimp only [R_seq]; exact le_trans (Nat.lt_two_pow_self (n := m)).le (Nat.le_mul_of_pos_right _ (by omega))
      exact lt_of_lt_of_le h1 (by exact_mod_cast h2)
    let k_cut : ℕ := Nat.find hkcut_ex
    have hkcut_gt : c_rad * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹) < (R_seq k_cut : ℝ) := Nat.find_spec hkcut_ex
    have hkcut_le : ∀ j < k_cut, (R_seq j : ℝ) ≤ c_rad * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹) := fun j hj => by
      have h := Nat.find_min hkcut_ex hj; push Not at h; exact h
    have hkcut_pos : 1 ≤ k_cut := by
      by_contra h0; push Not at h0
      have hk0 : k_cut = 0 := Nat.lt_one_iff.mp h0
      rw [hk0] at hkcut_gt
      have hR0 : (R_seq 0 : ℝ) = (R_min : ℝ) := by simp [R_seq]
      linarith
    have hkcut_lt_Kmax : k_cut < K_max := by
      by_contra hge; push Not at hge
      apply hball_full
      have hRK_le_r : R_seq K_max ≤ r := by
        by_cases hK0 : K_max = 0
        · rw [hK0]
          have h1 : (R_seq 0 : ℝ) ≤ c_rad * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹) := by
            simpa [R_seq] using hr_rad_ge
          have h2 : c_rad * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹) ≤ (r : ℝ) := by
            have hcr : c_rad ≤ 1 / 4 := min_le_left _ _
            have hrp := rpow_inv_le_self_of_one_le h6d_pos hr_ge1
            nlinarith
          exact_mod_cast le_trans h1 h2
        · have hprev : K_max - 1 < k_cut := by omega
          have h1 := hkcut_le (K_max - 1) hprev
          have h2 : (R_seq K_max : ℝ) = 2 * (R_seq (K_max - 1) : ℝ) := by
            dsimp only [R_seq]; have hnat : 2 ^ K_max = 2 * 2 ^ (K_max - 1) := by
              conv_lhs => rw [show K_max = (K_max - 1) + 1 by omega, pow_succ']
            rw [hnat]; push_cast; ring
          have hcr : c_rad ≤ 1 / 4 := min_le_left _ _
          have hrp := rpow_inv_le_self_of_one_le h6d_pos hr_ge1
          have h3 : (R_seq K_max : ℝ) ≤ (r : ℝ) := by nlinarith
          exact_mod_cast h3
      ext z; simp only [ball, Finset.mem_filter, and_iff_left_iff_imp]
      intro hz
      have hmem : z ∈ ball Λ x (R_seq K_max) := by rw [hball_Kmax]; exact hz
      exact le_trans (Finset.mem_filter.mp hmem).2 hRK_le_r
    -- For every `j < k_cut`, `R_seq j ≤ r / 2` and `2 * a₀ * (R_seq j)^{6d} ≤ (c_d / 4) * r`!
    have hRj_half : ∀ j < k_cut, R_seq j ≤ r / 2 := fun j hj => by
      have h1 := hkcut_le j hj
      have hcr : c_rad ≤ 1 / 4 := min_le_left _ _
      have hrp := rpow_inv_le_self_of_one_le h6d_pos hr_ge1
      have h2 : (R_seq j : ℝ) ≤ (r : ℝ) / 4 := by nlinarith
      have hnat : 2 * R_seq j ≤ r := by
        have : (2 * R_seq j : ℝ) ≤ (r : ℝ) := by linarith
        exact_mod_cast this
      omega
    have hRj_alpha : ∀ j < k_cut, (α_seq j)⁻¹ ≤ 2 * Real.exp ((c_d / 4) * (r : ℝ)) := fun j hj => by
      dsimp only [α_seq]
      rw [mul_inv, inv_div, div_one, ← Real.exp_neg]
      apply mul_le_mul_of_nonneg_left _ zero_le_two
      apply Real.exp_le_exp.mpr
      have h1 := hkcut_le j hj
      have hcr : c_rad ≤ (c_d / (8 * a₀)) ^ (((6 * d : ℕ) : ℝ)⁻¹) := min_le_right _ _
      have h2 : (R_seq j : ℝ) ≤ (c_d / (8 * a₀)) ^ (((6 * d : ℕ) : ℝ)⁻¹) * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹) :=
        le_trans h1 (mul_le_mul_of_nonneg_right hcr (by positivity))
      have h3 := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 (6 * d)
      rw [mul_pow, ← Real.rpow_natCast ((c_d / (8 * a₀)) ^ _), ← Real.rpow_natCast ((r : ℝ) ^ _),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (Nat.cast_nonneg r),
        inv_mul_cancel₀ (by positivity : ((6 * d : ℕ) : ℝ) ≠ 0), Real.rpow_one, Real.rpow_one] at h3
      have h4 : 2 * a₀ * (R_seq j : ℝ) ^ (6 * d) ≤ 2 * a₀ * (c_d / (8 * a₀) * (r : ℝ)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have h5 : 2 * a₀ * (c_d / (8 * a₀) * (r : ℝ)) = (c_d / 4) * (r : ℝ) := by field_simp [ha₀.ne']; ring
      linarith
    -- Construct the `B`-supported local generator `Gr(s) = liftSuperOp hB (∑ j < k_cut, iterG Q_B P_B M_B j)`!
    let B := ball Λ x r
    have hB : B ⊆ Λ := Finset.filter_subset _ _
    haveI : Nonempty (Config d q B) := config_nonempty_32 d q B
    have hxB : x ∈ B := Finset.mem_filter.mpr ⟨hx, by rw [(proof_core_lattice_and_coloring.1 d x x x).1]; exact Nat.zero_le r⟩
    let DB₀ : Op d q B := inducedHam I B - incidentTerms I B x
    let VB : Op d q B := incidentTerms I B x
    have hDB₀_h : DB₀.IsHermitian := (inducedHam_isHermitian I B).sub (incidentTerms_isHermitian I B x)
    have hVB_h : VB.IsHermitian := incidentTerms_isHermitian I B x
    have hVB_norm : opNorm VB ≤ J := by
      obtain ⟨V₀, _, hV₀n, _, hVB⟩ := incidentTerms_supported_ball I Λ x
      have hsub : ball Λ x r₀ ⊆ B := fun w hw => by
        have hw' := Finset.mem_filter.mp hw
        exact Finset.mem_filter.mpr ⟨hw'.1, le_trans hw'.2 hr_ge_r0⟩
      dsimp only [VB]; rw [hVB B hB hsub]; exact le_trans (opNorm_embedOp_le _ _) hV₀n
    have hDBs_eq : ∀ s : ℝ, partialInsertionHam I B x s = DB₀ + (s : ℂ) • VB := fun s => by
      unfold partialInsertionHam DB₀ VB; ext a b; simp [Complex.ofReal_sub]; ring
    -- Local `H_B(s) = hwFilter ((1/2) • DB(s)) VB - (Re Tr(Vx σ(s))) • 1_B` (using the continuous scalar `c(s) = Re Tr(Vx σ(s))`!)
    let H_B : ℝ → Op d q B := fun s =>
      hwFilter (((1 / 2 : ℝ) : ℂ) • partialInsertionHam I B x s) VB -
        ((Complex.re (Vx * gibbsState (partialInsertionHam I Λ x s)).trace : ℝ) : ℂ) • (1 : Op d q B)
    let M_B : ℝ → SuperOp d q B := fun s =>
      { toFun := fun Y => ((-(1 / 4 : ℝ) : ℝ) : ℂ) • (H_B s * Y + Y * H_B s)
        map_add' := fun X Y => by ext a b; simp [Matrix.mul_add, Matrix.add_mul]; ring
        map_smul' := fun c X => by ext a b; simp [Matrix.mul_smul, Matrix.smul_mul]; ring }
    have hHB_herm : ∀ s, (H_B s).IsHermitian := fun s => by
      have h1 : (((1 / 2 : ℝ) : ℂ) • partialInsertionHam I B x s).IsHermitian := by
        change ((((1 / 2 : ℝ) : ℂ) • partialInsertionHam I B x s))ᴴ = _
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          (partialInsertionHam_isHermitian I B x s).eq]
      refine (hwFilter_isHermitian h1 hVB_h).sub ?_
      change (_ • (1 : Op d q B))ᴴ = _
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_one]
    have hHB_norm : ∀ s, opNorm (H_B s) ≤ 2 * Jp := fun s => by
      have h1 : (((1 / 2 : ℝ) : ℂ) • partialInsertionHam I B x s).IsHermitian := by
        change ((((1 / 2 : ℝ) : ℂ) • partialInsertionHam I B x s))ᴴ = _
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          (partialInsertionHam_isHermitian I B x s).eq]
      have hn1 : opNorm (hwFilter (((1 / 2 : ℝ) : ℂ) • partialInsertionHam I B x s) VB) ≤ J :=
        le_trans (opNorm_hwFilter_le FA h1) hVB_norm
      have hst := gibbsState_isState (partialInsertionHam_isHermitian I Λ x s)
      have hn2 : |Complex.re (Vx * gibbsState (partialInsertionHam I Λ x s)).trace| ≤ J := by
        have h := abs_re_trace_mul_le_opNorm_mul_trNorm Vx hst.1.isHermitian
        rw [trNorm_isState hst, mul_one] at h; exact le_trans h hVx_norm
      have hJ_Jp : J ≤ Jp := le_max_left J 1
      dsimp only [H_B]
      calc opNorm _ ≤ opNorm (hwFilter (((1 / 2 : ℝ) : ℂ) • partialInsertionHam I B x s) VB) +
              opNorm (((Complex.re (Vx * gibbsState (partialInsertionHam I Λ x s)).trace : ℝ) : ℂ) • (1 : Op d q B)) :=
            opNorm_sub_le _ _
        _ ≤ J + |Complex.re (Vx * gibbsState (partialInsertionHam I Λ x s)).trace| :=
            add_le_add hn1 (by rw [opNorm_smul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg _) opNorm_one_le)
        _ ≤ 2 * Jp := by linarith
    have hHB_cont : Continuous H_B := by
      have h1 : Continuous (fun (s : ℝ) => hwFilter (((1 / 2 : ℝ) : ℂ) • (DB₀ + (s : ℂ) • VB)) VB) := by
        have hsc : Continuous (fun (s : ℝ) => derivGenH DB₀ VB s) := (derivGenH_props FA hDB₀_h hVB_h).2.2.2.1
        have hσB : Continuous (fun (s : ℝ) => ((Complex.re (VB * gibbsState (DB₀ + (s : ℂ) • VB)).trace : ℝ) : ℂ) • (1 : Op d q B)) := by
          have hbase : Continuous (fun s : ℝ => DB₀ + (s : ℂ) • VB) :=
            continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
          have hexp := (continuous_matExp_32 (n := Config d q B)).comp hbase.neg
          let trL : Op d q B →ₗ[ℂ] ℂ := Matrix.traceLinearMap (Config d q B) ℂ ℂ
          have htr := trL.continuous_of_finiteDimensional.comp hexp
          have hne : ∀ s : ℝ, (matExp (-(DB₀ + (s : ℂ) • VB))).trace ≠ 0 := fun s => by
            have hH := partialInsertionHam_isHermitian I B x s
            rw [← hDBs_eq s, matExp_neg_eq_gibbsUnnorm hH]
            obtain ⟨ht, hp⟩ := gibbsUnnorm_trace_pos hH
            rw [ht]; exact Complex.ofReal_ne_zero.mpr hp.ne'
          have hσ := (htr.inv₀ hne).smul hexp
          exact (Complex.continuous_ofReal.comp (Complex.continuous_re.comp
            (trL.continuous_of_finiteDimensional.comp (continuous_const.mul hσ)))).smul continuous_const
        have heq : (fun (s : ℝ) => hwFilter (((1 / 2 : ℝ) : ℂ) • (DB₀ + (s : ℂ) • VB)) VB) =
            fun (s : ℝ) => derivGenH DB₀ VB s +
              ((Complex.re (VB * gibbsState (DB₀ + (s : ℂ) • VB)).trace : ℝ) : ℂ) • (1 : Op d q B) := by
          funext s; unfold derivGenH; ext a b; simp
        rw [heq]; exact hsc.add hσB
      have h2 : Continuous (fun (s : ℝ) => ((Complex.re (Vx * gibbsState (partialInsertionHam I Λ x s)).trace : ℝ) : ℂ) • (1 : Op d q B)) := by
        have hbase : Continuous (fun s : ℝ => D₀ + (s : ℂ) • Vx) :=
          continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
        have hexp := (continuous_matExp_32 (n := Config d q Λ)).comp hbase.neg
        let trL : Op d q Λ →ₗ[ℂ] ℂ := Matrix.traceLinearMap (Config d q Λ) ℂ ℂ
        have htr := trL.continuous_of_finiteDimensional.comp hexp
        have hne : ∀ s : ℝ, (matExp (-(D₀ + (s : ℂ) • Vx))).trace ≠ 0 := fun s => by
          have hH := partialInsertionHam_isHermitian I Λ x s
          rw [← hDs_eq s, matExp_neg_eq_gibbsUnnorm hH]
          obtain ⟨ht, hp⟩ := gibbsUnnorm_trace_pos hH
          rw [ht]; exact Complex.ofReal_ne_zero.mpr hp.ne'
        have hσ : Continuous (fun (s : ℝ) => gibbsState (partialInsertionHam I Λ x s)) := by
          have heq : (fun (s : ℝ) => gibbsState (partialInsertionHam I Λ x s)) =
              fun (s : ℝ) => gibbsState (D₀ + (s : ℂ) • Vx) :=
            funext fun s => by rw [hDs_eq s]
          rw [heq]; exact (htr.inv₀ hne).smul hexp
        exact (Complex.continuous_ofReal.comp (Complex.continuous_re.comp
          (trL.continuous_of_finiteDimensional.comp (continuous_const.mul hσ)))).smul continuous_const
      have heq_HB : H_B = fun (s : ℝ) => hwFilter (((1 / 2 : ℝ) : ℂ) • (DB₀ + (s : ℂ) • VB)) VB -
          ((Complex.re (Vx * gibbsState (partialInsertionHam I Λ x s)).trace : ℝ) : ℂ) • (1 : Op d q B) :=
        funext fun s => by dsimp only [H_B]; rw [hDBs_eq s]
      rw [heq_HB]; exact h1.sub h2
    have hMB_sa : ∀ s X Y, hsInner (M_B s X) Y = hsInner X (M_B s Y) := fun s X Y => by
      dsimp only [M_B, LinearMap.coe_mk, AddHom.coe_mk]
      unfold hsInner
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_add,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (hHB_herm s).eq,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.trace_smul,
        Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add, smul_eq_mul, smul_eq_mul]
      congr 1
      have h1 : (Xᴴ * H_B s * Y).trace = (Xᴴ * (H_B s * Y)).trace := by rw [Matrix.mul_assoc]
      have h2 : (H_B s * Xᴴ * Y).trace = (Xᴴ * (Y * H_B s)).trace := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
      rw [h1, h2]
    have hMB_cont : ∀ X, ContinuousOn (fun s => M_B s X) (Set.Icc (0 : ℝ) 1) := fun X => by
      dsimp only [M_B, LinearMap.coe_mk, AddHom.coe_mk]
      exact ((continuous_const : Continuous (fun _ : ℝ => ((-(1 / 4 : ℝ) : ℝ) : ℂ))).smul
        ((hHB_cont.mul continuous_const).add (continuous_const.mul hHB_cont))).continuousOn
    -- Local ball Dirichlet operators `A_B j s`, `Q_B j s`, `P_B j s` on `Op d q B` (for `j : ℕ`, using `ball B x (min (R_seq j) r)`)!
    let A_B : ℕ → ℝ → SuperOp d q B := fun j s =>
      ballDirOp (partialInsertionHam I B x s) (Finset.filter_subset (fun y => l1Dist x y ≤ min (R_seq j) r) B)
    let Q_B : ℕ → ℝ → SuperOp d q B := fun j s => superOpQ (A_B j s) (α_seq j)
    let P_B : ℕ → ℝ → SuperOp d q B := fun j s => superOpP (A_B j s) (α_seq j)
    have hAB_psd : ∀ j s, (vecMat32 (A_B j s)).PosSemidef := fun j s =>
      (ballDirOp_props (partialInsertionHam_isHermitian I B x s) _).1
    have hAB_cont : ∀ j X, ContinuousOn (fun s => A_B j s X) (Set.Icc (0 : ℝ) 1) := fun j X => by
      have heq : (fun (s : ℝ) => A_B j s X) =
          fun (s : ℝ) => ballDirOp (DB₀ + (s : ℂ) • VB) (Finset.filter_subset (fun y => l1Dist x y ≤ min (R_seq j) r) B) X :=
        funext fun s => by dsimp only [A_B]; rw [hDBs_eq s]
      rw [heq]; exact (continuous_ballDirOp_affine _ hDB₀_h hVB_h X).continuousOn
    have hQB_cont : ∀ j X, ContinuousOn (fun s => Q_B j s X) (Set.Icc (0 : ℝ) 1) := fun j X =>
      (continuousOn_superOpQP (hα_pos j) (A_B j) (hAB_cont j) (fun s _ => hAB_psd j s)).1 X
    have hPB_cont : ∀ j X, ContinuousOn (fun s => P_B j s X) (Set.Icc (0 : ℝ) 1) := fun j X =>
      (continuousOn_superOpQP (hα_pos j) (A_B j) (hAB_cont j) (fun s _ => hAB_psd j s)).2 X
    -- Define `Gr_B(s) = ∑ j < k_cut, iterG Q_B P_B M_B j` on `B`, and lift to `Λ`: `Gr(s) = liftSuperOp hB (Gr_B s)`!
    let Gr_B : ℝ → SuperOp d q B := fun s =>
      ∑ j ∈ Finset.range k_cut, iterG (fun i => Q_B i s) (fun i => P_B i s) (M_B s) j
    let Gr : ℝ → SuperOp d q Λ := fun s => liftSuperOp hB (Gr_B s)
    refine ⟨Gr, ?_, ?_, ?_⟩
    · -- Continuity of `Gr`
      intro X
      exact liftSuperOp_continuousOn hB Gr_B (Set.Icc (0 : ℝ) 1) (fun Y => by
        dsimp only [Gr_B]; simp only [LinearMap.sum_apply]
        exact continuousOn_finsetSum _ fun j _ =>
          continuousOn_iterG Q_B P_B M_B hQB_cont hPB_cont hMB_cont j Y) X
    · -- Skew-adjointness of `Gr`
      intro s _ X Y
      refine liftSuperOp_skew hB (fun A B' => ?_) X Y
      have hQB_sa : ∀ j U V', hsInner (Q_B j s U) V' = hsInner U (Q_B j s V') :=
        fun j => (superOpQP_props (hAB_psd j s) (hα_pos j)).1
      have hPB_sa : ∀ j U V', hsInner (P_B j s U) V' = hsInner U (P_B j s V') :=
        fun j => (superOpQP_props (hAB_psd j s) (hα_pos j)).2.1
      dsimp only [Gr_B]
      simp only [LinearMap.sum_apply, hsInner, Matrix.conjTranspose_sum, Matrix.sum_mul,
        Matrix.mul_sum, Matrix.trace_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => iterG_skew hQB_sa hPB_sa (hMB_sa s) j A B'
    · -- Support + `superOpHSNorm (G s - Gr s) ≤ C * exp(-c * r^{1/(6d)})`!
      intro s hs
      refine ⟨liftSuperOp_supportedIn hB (Gr_B s), ?_⟩
      -- Identify lifted `M_B`, `A_B`, `Q_B`, `P_B` on `Λ`!
      let M_L : SuperOp d q Λ := liftSuperOp hB (M_B s)
      let Q_L : ℕ → SuperOp d q Λ := fun j => liftSuperOp hB (Q_B j s)
      let P_L : ℕ → SuperOp d q Λ := fun j => liftSuperOp hB (P_B j s)
      have hGr_eq : Gr s = ∑ j ∈ Finset.range k_cut, iterG Q_L P_L M_L j := by
        dsimp only [Gr, Gr_B]
        have hlift_sum : ∀ {ι : Type} (S : Finset ι) (f : ι → SuperOp d q B),
            liftSuperOp hB (∑ i ∈ S, f i) = ∑ i ∈ S, liftSuperOp hB (f i) := fun S f => by
          classical
          induction S using Finset.induction_on with
          | empty => ext Z i j; simp [liftSuperOp]
          | insert a t ha ih => rw [Finset.sum_insert ha, liftSuperOp_add_32, ih, Finset.sum_insert ha]
        rw [hlift_sum]
        exact Finset.sum_congr rfl fun j _ => (liftSuperOp_iterG_32 hB (fun i => Q_B i s) (fun i => P_B i s) (M_B s) j).symm
      -- Split `G s - Gr s = (∑ j < k_cut, (G_j - G_j^{(r)})) + (∑ j ∈ Ico k_cut K_max, G_j) + G_tail`!
      have hG_split : G s - Gr s =
          (∑ j ∈ Finset.range k_cut,
            (iterG (fun i => Q_f i s) (fun i => P_f i s) (M s) j - iterG Q_L P_L M_L j)) +
          ((∑ j ∈ Finset.Ico k_cut K_max, iterG (fun i => Q_f i s) (fun i => P_f i s) (M s) j) + G_tail s) := by
        dsimp only [G, G_part]; rw [hGr_eq]
        have hrange : Finset.range K_max = Finset.range k_cut ∪ Finset.Ico k_cut K_max := by
          ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.range k_cut) (Finset.Ico k_cut K_max) :=
          Finset.disjoint_left.mpr fun j h1 h2 => by
            simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
        rw [hrange, Finset.sum_union hdisj, Finset.sum_sub_distrib]; abel
      -- Bound Part 1: truncation error for `j < k_cut`
      have hM_diff : superOpHSNorm (M s - M_L) ≤ C_H * Real.exp (-c_H * (r : ℝ)) := by
        let M_L_rhs : SuperOp d q Λ :=
          { toFun := fun Y => ((-(1 / 4 : ℝ) : ℝ) : ℂ) • (embedOp hB (H_B s) * Y + Y * embedOp hB (H_B s))
            map_add' := fun A₁ A₂ => by ext a b; simp [Matrix.mul_add, Matrix.add_mul]; ring
            map_smul' := fun c A₁ => by ext a b; simp [Matrix.mul_smul, Matrix.smul_mul]; ring }
        have hM_L_eq : M_L = M_L_rhs := by
          have h1 := liftSuperOp_lrSub_32 hB (H_B s) (-(H_B s))
          have hneg : embedOp hB (-(H_B s)) = -embedOp hB (H_B s) := by
            rw [← neg_one_smul ℂ (H_B s), embedOp_smul, neg_one_smul]
          ext Y i j
          have h2 := congr_fun (congr_fun (congrFun (congrArg DFunLike.coe h1) Y) i) j
          simp only [LinearMap.coe_mk, AddHom.coe_mk, hneg, Matrix.mul_neg, sub_neg_eq_add] at h2
          dsimp only [M_L, M_B, M_L_rhs, liftSuperOp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
          have h3 := congrArg (fun z : ℂ => ((-(1 / 4 : ℝ) : ℝ) : ℂ) * z) h2.symm
          simpa [Matrix.smul_apply, smul_eq_mul, liftSuperOp] using h3
        have hH_eq_diff : derivGenH D₀ Vx s - embedOp hB (H_B s) =
            hwFilter (((1 / 2 : ℝ) : ℂ) • partialInsertionHam I Λ x s) Vx -
            embedOp hB (hwFilter (((1 / 2 : ℝ) : ℂ) • partialInsertionHam I B x s) VB) := by
          unfold derivGenH; rw [← hDs_eq s]
          have hemb_HB : embedOp hB (H_B s) =
              embedOp hB (hwFilter (((1 / 2 : ℝ) : ℂ) • partialInsertionHam I B x s) VB) -
              ((Complex.re (Vx * gibbsState (partialInsertionHam I Λ x s)).trace : ℝ) : ℂ) • (1 : Op d q Λ) := by
            dsimp only [H_B]
            rw [sub_eq_add_neg, embedOp_add, show embedOp hB (-(((Complex.re (Vx * gibbsState (partialInsertionHam I Λ x s)).trace : ℝ) : ℂ) • (1 : Op d q B))) =
              -(((Complex.re (Vx * gibbsState (partialInsertionHam I Λ x s)).trace : ℝ) : ℂ) • (1 : Op d q Λ)) by
                rw [← neg_one_smul ℂ (((Complex.re (Vx * gibbsState (partialInsertionHam I Λ x s)).trace : ℝ) : ℂ) • (1 : Op d q B)),
                  embedOp_smul, embedOp_smul, embedOp_one, neg_one_smul],
              ← sub_eq_add_neg]
          rw [hemb_HB]; ext a b; simp
        refine superOpHSNorm_le_of_bound _ (by positivity) fun Y => ?_
        rw [hM_L_eq]
        have happ : (M s - M_L_rhs) Y =
            ((-(1 / 4 : ℝ) : ℝ) : ℂ) • ((derivGenH D₀ Vx s - embedOp hB (H_B s)) * Y +
              Y * (derivGenH D₀ Vx s - embedOp hB (H_B s))) := by
          ext a b; simp [M, M_L_rhs, derivGenM, Matrix.sub_mul, Matrix.mul_sub]; ring
        rw [happ, hsNorm_smul, Complex.norm_real, Real.norm_eq_abs, show |-(1 / 4 : ℝ)| = 1 / 4 by norm_num]
        have hhw := hHW_cut I Λ x hx r hr_ge_r0 s hs
        dsimp only at hhw
        rw [← hH_eq_diff] at hhw
        have h1 := hsNorm_add_le ((derivGenH D₀ Vx s - embedOp hB (H_B s)) * Y)
          (Y * (derivGenH D₀ Vx s - embedOp hB (H_B s)))
        have h2 := hsNorm_mul_left_le (derivGenH D₀ Vx s - embedOp hB (H_B s)) Y
        have h3 := hsNorm_mul_right_le Y (derivGenH D₀ Vx s - embedOp hB (H_B s))
        have hpos_C : 0 ≤ C_H * Real.exp (-c_H * (r : ℝ)) := by positivity
        nlinarith [hhw, h1, h2, h3, hsNorm_nonneg_mat Y, hpos_C]
      have hML_norm : superOpHSNorm M_L ≤ 2 * Jp := by
        refine le_trans (superOpHSNorm_liftSuperOp_le hB (M_B s)) ?_
        refine superOpHSNorm_le_of_bound _ (by positivity) fun Y => ?_
        dsimp only [M_B, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hsNorm_smul, Complex.norm_real, Real.norm_eq_abs, show |-(1 / 4 : ℝ)| = 1 / 4 by norm_num]
        have h1 := hsNorm_add_le (H_B s * Y) (Y * H_B s)
        have h2 := hsNorm_mul_left_le (H_B s) Y
        have h3 := hsNorm_mul_right_le Y (H_B s)
        nlinarith [hHB_norm s, hsNorm_nonneg_mat Y]
      have hQL_norm : ∀ j, superOpHSNorm (Q_L j) ≤ 1 := fun j =>
        le_trans (superOpHSNorm_liftSuperOp_le hB _) (superOpQP_props (hAB_psd j s) (hα_pos j)).2.2.1
      have hQ_diff : ∀ j < k_cut,
          superOpHSNorm (Q_f j s - Q_L j) ≤
            2 * C_d * ((2 * r + 1) ^ d : ℝ) * Real.exp (-(c_d / 4) * (r : ℝ)) ∧
          superOpHSNorm (P_f j s - P_L j) ≤
            2 * C_d * ((2 * r + 1) ^ d : ℝ) * Real.exp (-(c_d / 4) * (r : ℝ)) := by
        intro j hj
        have hRjr : R_seq j ≤ r / 2 := hRj_half j hj
        have hball_eq : ball B x (min (R_seq j) r) = ball Λ x (R_seq j) := by
          ext w; simp only [ball, B, Finset.mem_filter]
          have hmin : min (R_seq j) r = R_seq j := min_eq_left (by omega)
          rw [hmin]; constructor
          · rintro ⟨⟨hwΛ, _⟩, h⟩; exact ⟨hwΛ, h⟩
          · rintro ⟨hwΛ, h⟩; exact ⟨⟨hwΛ, by omega⟩, h⟩
        have hA_L_eq : liftSuperOp hB (A_B j s) =
            ballDirOp (embedOp hB (partialInsertionHam I B x s))
              (Finset.filter_subset _ _ : ball Λ x (R_seq j) ⊆ Λ) := by
          have h1 := (ballDirOp_embedOp_32 (Finset.filter_subset _ _ : ball B x (min (R_seq j) r) ⊆ B) hB
            (partialInsertionHam_isHermitian I B x s)).symm
          dsimp only [A_B]; rw [h1]
          have : ∀ (S₁ S₂ : Finset (Site d)) (h : S₁ = S₂) (h₁ : S₁ ⊆ Λ) (h₂ : S₂ ⊆ Λ),
              ballDirOp (embedOp hB (partialInsertionHam I B x s)) h₁ =
              ballDirOp (embedOp hB (partialInsertionHam I B x s)) h₂ := by
            rintro S₁ _ rfl _ _; rfl
          exact this _ _ hball_eq _ _
        have hAL_psd : (vecMat32 (liftSuperOp hB (A_B j s))).PosSemidef := by
          rw [hA_L_eq]
          exact (ballDirOp_props (embedOp_isHermitian hB (partialInsertionHam_isHermitian I B x s)) _).1
        have hQL_eq : Q_L j = superOpQ (liftSuperOp hB (A_B j s)) (α_seq j) :=
          (liftSuperOp_superOpQP_32 hB (hAB_psd j s) (hα_pos j) hAL_psd).1.symm
        have hPL_eq : P_L j = superOpP (liftSuperOp hB (A_B j s)) (α_seq j) :=
          (liftSuperOp_superOpQP_32 hB (hAB_psd j s) (hα_pos j) hAL_psd).2.symm
        have hA_diff : superOpHSNorm (A_f j s - liftSuperOp hB (A_B j s)) ≤
            C_d * ((2 * r + 1) ^ d : ℝ) * Real.exp (-(c_d / 2) * (r : ℝ)) := by
          rw [hA_L_eq]
          dsimp only [A_f, ballDirOp]
          rw [← Finset.sum_sub_distrib]
          refine le_trans (hsum_superOpHSNorm _ _) ?_
          have hterm : ∀ z ∈ (ball Λ x (R_seq j)).attach,
              superOpHSNorm (siteDirOp (partialInsertionHam I Λ x s) (Finset.filter_subset _ _ z.2) -
                siteDirOp (embedOp hB (partialInsertionHam I B x s)) (Finset.filter_subset _ _ z.2)) ≤
                C_d * Real.exp (-(c_d / 2) * (r : ℝ)) := by
            intro z _
            have hc := hDir_cut I Λ x r (R_seq j) (by omega) s hs z.1 z.2
            dsimp only at hc
            have hrho : (r : ℝ) / 2 ≤ ((r - R_seq j : ℕ) : ℝ) := by
              have hnat : r ≤ 2 * (r - R_seq j) := by omega
              have hreal : (r : ℝ) ≤ 2 * ((r - R_seq j : ℕ) : ℝ) := by exact_mod_cast hnat
              linarith
            exact le_trans hc (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC_d.le)
          have hs := Finset.sum_le_sum hterm
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul] at hs
          have hcard : ((ball Λ x (R_seq j)).card : ℝ) ≤ ((2 * r + 1) ^ d : ℝ) := by
            have h1 := proof_core_lattice_and_coloring.2.2.1 d Λ x (R_seq j)
            have h2 : (2 * R_seq j + 1) ^ d ≤ (2 * r + 1) ^ d := Nat.pow_le_pow_left (by omega) d
            exact_mod_cast le_trans h1 h2
          calc _ ≤ ((ball Λ x (R_seq j)).card : ℝ) * (C_d * Real.exp (-(c_d / 2) * (r : ℝ))) := hs
            _ ≤ ((2 * r + 1) ^ d : ℝ) * (C_d * Real.exp (-(c_d / 2) * (r : ℝ))) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
            _ = C_d * ((2 * r + 1) ^ d : ℝ) * Real.exp (-(c_d / 2) * (r : ℝ)) := by ring
        have hpert := superOpQP_perturbation (hA_psd j s) hAL_psd (hα_pos j)
        rw [← hQL_eq, ← hPL_eq] at hpert
        have hcomb : (α_seq j)⁻¹ * superOpHSNorm (A_f j s - liftSuperOp hB (A_B j s)) ≤
            2 * C_d * ((2 * r + 1) ^ d : ℝ) * Real.exp (-(c_d / 4) * (r : ℝ)) := by
          calc (α_seq j)⁻¹ * superOpHSNorm (A_f j s - liftSuperOp hB (A_B j s))
              ≤ (2 * Real.exp ((c_d / 4) * (r : ℝ))) *
                  (C_d * ((2 * r + 1) ^ d : ℝ) * Real.exp (-(c_d / 2) * (r : ℝ))) :=
                mul_le_mul (hRj_alpha j hj) hA_diff (superOpHSNorm_nonneg _) (by positivity)
            _ = 2 * C_d * ((2 * r + 1) ^ d : ℝ) *
                  (Real.exp ((c_d / 4) * (r : ℝ)) * Real.exp (-(c_d / 2) * (r : ℝ))) := by ring
            _ = 2 * C_d * ((2 * r + 1) ^ d : ℝ) * Real.exp (-(c_d / 4) * (r : ℝ)) := by
                rw [← Real.exp_add]; congr 2; ring
        exact ⟨le_trans hpert.1 hcomb, le_trans hpert.2 hcomb⟩
      have hPart1 : superOpHSNorm (∑ j ∈ Finset.range k_cut,
          (iterG (fun i => Q_f i s) (fun i => P_f i s) (M s) j - iterG Q_L P_L M_L j)) ≤
          C_part1 * Real.exp (-c * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹)) := by
        refine le_trans (hsum_superOpHSNorm _ _) ?_
        let δ_r : ℝ := 2 * C_d * ((2 * r + 1) ^ d : ℝ) * Real.exp (-(c_d / 4) * (r : ℝ))
        let ε_r : ℝ := C_H * Real.exp (-c_H * (r : ℝ))
        have hterm : ∀ j ∈ Finset.range k_cut,
            superOpHSNorm (iterG (fun i => Q_f i s) (fun i => P_f i s) (M s) j - iterG Q_L P_L M_L j) ≤
              2 * (2 * Jp * δ_r + (2 * (j : ℝ) * (2 * Jp) * δ_r + ε_r)) := by
          intro j hj
          have hjk : j < k_cut := Finset.mem_range.mp hj
          have hM_2Jp : superOpHSNorm (M s) ≤ 2 * Jp := le_trans (hM_norm s) (by linarith [hJp])
          have hRd := iterR_perturb_le (B_M := 2 * Jp) (δ := δ_r) (ε := ε_r) (by positivity) (by positivity)
            (fun i => (superOpQP_props (hA_psd i s) (hα_pos i)).2.2.1) hQL_norm
            hM_2Jp hML_norm hM_diff j (fun i hi => (hQ_diff i (lt_trans hi hjk)).1)
          have hRj_n := superOpHSNorm_iterR_le (B_M := 2 * Jp) (by positivity)
            (fun i => (superOpQP_props (hA_psd i s) (hα_pos i)).2.2.1) hM_2Jp j
          have hPL_n : superOpHSNorm (P_L j) ≤ 1 :=
            le_trans (superOpHSNorm_liftSuperOp_le hB _) (superOpQP_props (hAB_psd j s) (hα_pos j)).2.2.2.1
          have hPd := (hQ_diff j hjk).2
          have hdecomp : iterG (fun i => Q_f i s) (fun i => P_f i s) (M s) j - iterG Q_L P_L M_L j =
              ((P_f j s - P_L j).comp (iterR (fun i => Q_f i s) (M s) j) +
               (P_L j).comp (iterR (fun i => Q_f i s) (M s) j - iterR Q_L M_L j)) -
              ((iterR (fun i => Q_f i s) (M s) j).comp (P_f j s - P_L j) +
               (iterR (fun i => Q_f i s) (M s) j - iterR Q_L M_L j).comp (P_L j)) := by
            ext Y a b; simp [iterG, LinearMap.comp_apply, map_sub]; abel
          rw [hdecomp]
          have ha1 := le_trans (superOpHSNorm_comp_le _ _)
            (mul_le_mul hPd hRj_n (superOpHSNorm_nonneg _) (by positivity))
          have ha2 := le_trans (superOpHSNorm_comp_le _ _)
            (mul_le_mul hPL_n hRd (superOpHSNorm_nonneg _) zero_le_one)
          have hb1 := le_trans (superOpHSNorm_comp_le _ _)
            (mul_le_mul hRj_n hPd (superOpHSNorm_nonneg _) (by positivity))
          have hb2 := le_trans (superOpHSNorm_comp_le _ _)
            (mul_le_mul hRd hPL_n (superOpHSNorm_nonneg _) (by positivity))
          have htri := le_trans
            (superOpHSNorm_sub_le
              ((P_f j s - P_L j).comp (iterR (fun i => Q_f i s) (M s) j) +
               (P_L j).comp (iterR (fun i => Q_f i s) (M s) j - iterR Q_L M_L j))
              ((iterR (fun i => Q_f i s) (M s) j).comp (P_f j s - P_L j) +
               (iterR (fun i => Q_f i s) (M s) j - iterR Q_L M_L j).comp (P_L j)))
            (add_le_add (superOpHSNorm_add_le _ _) (superOpHSNorm_add_le _ _))
          linarith
        have hk_le_r : k_cut ≤ r := by
          have hprev : k_cut - 1 < k_cut := by omega
          have h1 := hRj_half (k_cut - 1) hprev
          have h2 : k_cut - 1 ≤ R_seq (k_cut - 1) := by
            dsimp only [R_seq]; exact le_trans (Nat.lt_two_pow_self (n := k_cut - 1)).le (Nat.le_mul_of_pos_right _ (by omega))
          omega
        have hsum_j : ∑ j ∈ Finset.range k_cut,
            2 * (2 * Jp * δ_r + (2 * (j : ℝ) * (2 * Jp) * δ_r + ε_r)) ≤
            ((r : ℝ) ^ 2 + (r : ℝ) + 1) * (4 * (2 * Jp + 1) * δ_r + 2 * ε_r) := by
          have h1 : ∀ j ∈ Finset.range k_cut,
              2 * (2 * Jp * δ_r + (2 * (j : ℝ) * (2 * Jp) * δ_r + ε_r)) ≤
              (r : ℝ) * (4 * (2 * Jp + 1) * δ_r) + 2 * ε_r := fun j hj => by
            have hjr : (j : ℝ) + 1 ≤ (r : ℝ) := by
              have hnat : j + 1 ≤ r := le_trans (Nat.succ_le_of_lt (Finset.mem_range.mp hj)) hk_le_r
              exact_mod_cast hnat
            have hδ_nn : 0 ≤ δ_r := by positivity
            have h1_mul : (2 * (j : ℝ) + 1) * (4 * Jp * δ_r) ≤ (2 * (r : ℝ)) * (4 * Jp * δ_r) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            have h2_mul : 0 ≤ (r : ℝ) * (4 * δ_r) := by positivity
            linarith
          have hs := Finset.sum_le_sum h1
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
          have hkr : (k_cut : ℝ) ≤ (r : ℝ) := by exact_mod_cast hk_le_r
          have hnn : 0 ≤ (r : ℝ) * (4 * (2 * Jp + 1) * δ_r) + 2 * ε_r := by positivity
          have h2 : (k_cut : ℝ) * ((r : ℝ) * (4 * (2 * Jp + 1) * δ_r) + 2 * ε_r) ≤
              (r : ℝ) * ((r : ℝ) * (4 * (2 * Jp + 1) * δ_r) + 2 * ε_r) :=
            mul_le_mul_of_nonneg_right hkr hnn
          have hδ_nn : 0 ≤ δ_r := by positivity
          have hε_nn : 0 ≤ ε_r := by positivity
          nlinarith [Nat.cast_nonneg (α := ℝ) r]
        have hvol_ge1 : (1 : ℝ) ≤ ((2 * r + 1) ^ d : ℝ) := by
          exact_mod_cast (one_le_pow₀ (by omega : 1 ≤ 2 * r + 1) (n := d))
        have hexp_d_tr : Real.exp (-(c_d / 4) * (r : ℝ)) ≤ Real.exp (-c_tr * (r : ℝ)) :=
          Real.exp_le_exp.mpr (by have := min_le_left (c_d / 4) c_H; nlinarith [Nat.cast_nonneg (α := ℝ) r])
        have hexp_H_tr : Real.exp (-c_H * (r : ℝ)) ≤ Real.exp (-c_tr * (r : ℝ)) :=
          Real.exp_le_exp.mpr (by have := min_le_right (c_d / 4) c_H; nlinarith [Nat.cast_nonneg (α := ℝ) r])
        have hδ_ε : 4 * (2 * Jp + 1) * δ_r + 2 * ε_r ≤
            (4 * (2 * Jp + 1) * (2 * C_d) + 2 * C_H) * ((2 * r + 1) ^ d : ℝ) * Real.exp (-c_tr * (r : ℝ)) := by
          dsimp only [δ_r, ε_r]
          have h1 : 4 * (2 * Jp + 1) * (2 * C_d * ((2 * r + 1) ^ d : ℝ) * Real.exp (-(c_d / 4) * (r : ℝ))) ≤
              4 * (2 * Jp + 1) * (2 * C_d) * ((2 * r + 1) ^ d : ℝ) * Real.exp (-c_tr * (r : ℝ)) := by
            have := mul_le_mul_of_nonneg_left hexp_d_tr (by positivity : 0 ≤ 4 * (2 * Jp + 1) * (2 * C_d) * ((2 * r + 1) ^ d : ℝ))
            linarith
          have h2 : 2 * (C_H * Real.exp (-c_H * (r : ℝ))) ≤
              2 * C_H * ((2 * r + 1) ^ d : ℝ) * Real.exp (-c_tr * (r : ℝ)) := by
            calc 2 * (C_H * Real.exp (-c_H * (r : ℝ)))
                ≤ 2 * C_H * 1 * Real.exp (-c_tr * (r : ℝ)) := by
                  have := mul_le_mul_of_nonneg_left hexp_H_tr (by positivity : 0 ≤ 2 * C_H); linarith
              _ ≤ 2 * C_H * ((2 * r + 1) ^ d : ℝ) * Real.exp (-c_tr * (r : ℝ)) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvol_ge1 (by positivity)) (Real.exp_pos _).le
          linarith
        have hexp_split : Real.exp (-c_tr * (r : ℝ)) ≤
            Real.exp (-(c_tr / 2) * (r : ℝ)) * Real.exp (-c * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹)) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
          have hc1 : c ≤ c_tr / 2 := min_le_left _ _
          have hrp := rpow_inv_le_self_of_one_le h6d_pos hr_ge1
          nlinarith [Nat.cast_nonneg (α := ℝ) r]
        calc ∑ j ∈ Finset.range k_cut, superOpHSNorm (iterG (fun i => Q_f i s) (fun i => P_f i s) (M s) j - iterG Q_L P_L M_L j)
            ≤ ∑ j ∈ Finset.range k_cut, 2 * (2 * Jp * δ_r + (2 * (j : ℝ) * (2 * Jp) * δ_r + ε_r)) :=
              Finset.sum_le_sum hterm
          _ ≤ ((r : ℝ) ^ 2 + (r : ℝ) + 1) * (4 * (2 * Jp + 1) * δ_r + 2 * ε_r) := hsum_j
          _ ≤ ((r : ℝ) ^ 2 + (r : ℝ) + 1) *
                ((4 * (2 * Jp + 1) * (2 * C_d) + 2 * C_H) * ((2 * r + 1) ^ d : ℝ) * Real.exp (-c_tr * (r : ℝ))) :=
              mul_le_mul_of_nonneg_left hδ_ε (by positivity)
          _ ≤ ((r : ℝ) ^ 2 + (r : ℝ) + 1) *
                ((4 * (2 * Jp + 1) * (2 * C_d) + 2 * C_H) * ((2 * r + 1) ^ d : ℝ) *
                  (Real.exp (-(c_tr / 2) * (r : ℝ)) * Real.exp (-c * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_split (by positivity)) (by positivity)
          _ = (4 * (2 * Jp + 1) * (2 * C_d) + 2 * C_H) *
                (((r : ℝ) ^ 2 + (r : ℝ) + 1) * ((2 * r + 1) ^ d : ℝ) * Real.exp (-(c_tr / 2) * (r : ℝ))) *
                Real.exp (-c * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹)) := by ring
          _ ≤ C_part1 * Real.exp (-c * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹)) := by
              apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
              dsimp only [C_part1]
              exact mul_le_mul_of_nonneg_left (habs_r r) (by positivity)
      -- Bound Part 2: tail sum `∑ j ∈ Ico k_cut K_max, G_j + G_tail`!
      have hPart2 : superOpHSNorm ((∑ j ∈ Finset.Ico k_cut K_max,
            iterG (fun i => Q_f i s) (fun i => P_f i s) (M s) j) + G_tail s) ≤
          C_part2 * Real.exp (-c * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹)) := by
        have hexp_kcut : Real.exp (-c_comb * (R_seq k_cut : ℝ)) ≤
            Real.exp (-c * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹)) := by
          apply Real.exp_le_exp.mpr
          have hc2 : c ≤ c_comb * c_rad := min_le_right _ _
          nlinarith [hkcut_gt, hc_comb]
        have hsum_tail : superOpHSNorm (∑ j ∈ Finset.Ico k_cut K_max,
              iterG (fun i => Q_f i s) (fun i => P_f i s) (M s) j) ≤
            2 * C_R * K_geom * Real.exp (-c * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹)) := by
          refine le_trans (hsum_superOpHSNorm _ _) ?_
          have hrew : ∑ j ∈ Finset.Ico k_cut K_max,
                superOpHSNorm (iterG (fun i => Q_f i s) (fun i => P_f i s) (M s) j) =
              ∑ m ∈ Finset.range (K_max - k_cut),
                superOpHSNorm (iterG (fun i => Q_f i s) (fun i => P_f i s) (M s) (k_cut + m)) := by
            refine Finset.sum_nbij (fun j => j - k_cut) ?_ ?_ ?_ ?_
            · intro j hj; simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_range]; omega
            · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_coe, Finset.mem_Ico] at hj₁ hj₂; dsimp only at h; omega
            · intro m hm; simp only [Finset.mem_coe, Finset.mem_range] at hm
              exact ⟨k_cut + m, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
            · intro j hj; simp only [Finset.mem_Ico] at hj; rw [Nat.add_sub_of_le hj.1]
          rw [hrew]
          have hterm : ∀ m ∈ Finset.range (K_max - k_cut),
              superOpHSNorm (iterG (fun i => Q_f i s) (fun i => P_f i s) (M s) (k_cut + m)) ≤
                2 * C_R * Real.exp (-c_comb * ((R_seq k_cut : ℝ) + (m : ℝ))) := by
            intro m _
            have hne : k_cut + m ≠ 0 := by omega
            have hg := hGk_norm s hs (k_cut + m)
            simp only [hne, ↓reduceIte] at hg
            refine le_trans hg (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
            have hR_add : R_seq k_cut + m ≤ R_seq (k_cut + m) := by
              dsimp only [R_seq]
              have h1 : 1 + m ≤ 2 ^ m := by have := Nat.lt_two_pow_self (n := m); omega
              rw [pow_add]
              have hpos : 1 ≤ 2 ^ k_cut * R_min := by
                have := Nat.one_le_two_pow (n := k_cut); nlinarith
              nlinarith
            have hreal : (R_seq k_cut : ℝ) + (m : ℝ) ≤ (R_seq (k_cut + m) : ℝ) := by exact_mod_cast hR_add
            nlinarith
          have hs := Finset.sum_le_sum hterm
          rw [← Finset.mul_sum] at hs
          calc _ ≤ 2 * C_R * ∑ m ∈ Finset.range (K_max - k_cut),
                  Real.exp (-c_comb * ((R_seq k_cut : ℝ) + (m : ℝ))) := hs
            _ ≤ 2 * C_R * (K_geom * Real.exp (-c_comb * (R_seq k_cut : ℝ))) :=
                mul_le_mul_of_nonneg_left (geom_tail_sum_le hc_comb (R_seq k_cut : ℝ) (K_max - k_cut)) (by positivity)
            _ = 2 * C_R * K_geom * Real.exp (-c_comb * (R_seq k_cut : ℝ)) := by ring
            _ ≤ 2 * C_R * K_geom * Real.exp (-c * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹)) :=
                mul_le_mul_of_nonneg_left hexp_kcut (by positivity)
        have hgt_bd : superOpHSNorm (G_tail s) ≤ 2 * C_R * Real.exp (-c * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹)) := by
          have hKne : K_max ≠ 0 := by omega
          have hgt := hGtail_norm s hs
          simp only [hKne, ↓reduceIte] at hgt
          have hRle : (R_seq k_cut : ℝ) ≤ (R_seq K_max : ℝ) := by exact_mod_cast hR_mono k_cut K_max hkcut_lt_Kmax.le
          have hexp : Real.exp (-c_comb * (R_seq K_max : ℝ)) ≤ Real.exp (-c * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹)) :=
            le_trans (Real.exp_le_exp.mpr (by nlinarith)) hexp_kcut
          exact le_trans hgt (mul_le_mul_of_nonneg_left hexp (by positivity))
        calc superOpHSNorm _ ≤ superOpHSNorm (∑ j ∈ Finset.Ico k_cut K_max,
                iterG (fun i => Q_f i s) (fun i => P_f i s) (M s) j) + superOpHSNorm (G_tail s) :=
              superOpHSNorm_add_le _ _
          _ ≤ 2 * C_R * K_geom * Real.exp (-c * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹)) +
              2 * C_R * Real.exp (-c * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹)) := add_le_add hsum_tail hgt_bd
          _ = C_part2 * Real.exp (-c * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹)) := by dsimp only [C_part2]; ring
      -- Combine Part 1 + Part 2!
      have hC2 : C_part1 + C_part2 ≤ C := le_trans (by linarith) (le_max_right _ _)
      rw [hG_split]
      calc superOpHSNorm _
          ≤ superOpHSNorm (∑ j ∈ Finset.range k_cut,
              (iterG (fun i => Q_f i s) (fun i => P_f i s) (M s) j - iterG Q_L P_L M_L j)) +
            superOpHSNorm ((∑ j ∈ Finset.Ico k_cut K_max,
              iterG (fun i => Q_f i s) (fun i => P_f i s) (M s) j) + G_tail s) :=
            superOpHSNorm_add_le _ _
        _ ≤ C_part1 * Real.exp (-c * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹)) +
            C_part2 * Real.exp (-c * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹)) := add_le_add hPart1 hPart2
        _ = (C_part1 + C_part2) * Real.exp (-c * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹)) := by ring
        _ ≤ C * Real.exp (-c * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹)) :=
            mul_le_mul_of_nonneg_right hC2 (Real.exp_pos _).le
  · -- Vacuous case `J < 0`: no `I : Interaction d q r₀ J` exists since `I.hJ : 0 ≤ J`!
    exact ⟨1, 1, zero_lt_one, zero_lt_one, fun I _ _ => absurd I.hJ hJ⟩

end Assembly32

end QuantumThermalization
