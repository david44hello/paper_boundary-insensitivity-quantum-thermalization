-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Core.LocalGradLR

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CKG ball cut and product-frame local-vacuum energy bound for Lemma 5.1

Builds on `Core/LocalGradLR` to prove:
1. Uniform `L²(μ)` bound and `C e^{-c R}` ball cut for `ckgBLin D hx u v z` (pure Mathlib).
2. `SuperOpSupportedIn (ball Λ x R)` for `ckgBLin DR hx u v z`, tensor-product `hsNorm`
   factorization, orthogonal Pythagoras `‖Y - twirlOp S Y‖₂² ≤ ∑_{j ∈ S} ‖Y - bellProj j Y‖₂²`,
   and the stretched-exponential local-vacuum CKG Dirichlet bound on `B = ball Λ i b`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

namespace QuantumThermalization

/-! ### Section 3: Pure-Mathlib `ckgBLin` uniform `L²(μ)` bound and `C e^{-c R}` ball cut -/

section CKGBallCutPure

private lemma superOpHSNorm_le_of_bound_51 {n : Type*} [Fintype n] [DecidableEq n]
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ Y : Matrix n n ℂ, hsNorm (Φ Y) ≤ C * hsNorm Y) :
    superOpHSNorm Φ ≤ C := by
  unfold superOpHSNorm
  by_cases hne : ({ r : ℝ | ∃ Y : Matrix n n ℂ, hsNorm Y = 1 ∧ r = hsNorm (Φ Y) }).Nonempty
  · refine csSup_le hne fun r hr => ?_
    rcases hr with ⟨Y, hY, rfl⟩
    simpa only [hY, mul_one] using h Y
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; exact hC

private lemma embedOp_isHermitian_51 {d q : ℕ} {Λ S : Finset (Site d)} (hS : S ⊆ Λ)
    {A : Op d q S} (hA : A.IsHermitian) : (embedOp hS A).IsHermitian := by
  change (embedOp hS A)ᴴ = embedOp hS A
  ext a b; simp only [Matrix.conjTranspose_apply, embedOp, Matrix.of_apply]
  by_cases h1 : ∀ i : Λ, i.1 ∉ S → b i = a i
  · have h2 : ∀ i : Λ, i.1 ∉ S → a i = b i := fun i hi => (h1 i hi).symm
    rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn), ite_eq_left_iff.mpr (fun hn => absurd h2 hn)]
    exact congr_fun (congr_fun hA.eq _) _
  · have h2 : ¬ (∀ i : Λ, i.1 ∉ S → a i = b i) := fun h => h1 fun i hi => (h i hi).symm
    rw [ite_eq_right_iff.mpr (fun h => absurd h h1), ite_eq_right_iff.mpr (fun h => absurd h h2), star_zero]

private lemma hsNorm_add_le_51 {n : Type*} [Fintype n] [DecidableEq n]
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

private lemma hsNorm_smul_51 {n : Type*} [Fintype n] [DecidableEq n]
    (c : ℂ) (M : Matrix n n ℂ) : hsNorm (c • M) = ‖c‖ * hsNorm M := by
  have hsq : (hsNorm (c • M)) ^ 2 = (‖c‖ * hsNorm M) ^ 2 := by
    rw [hsNorm_sq_eq_sum_21, mul_pow, hsNorm_sq_eq_sum_21, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by
      simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  have h := congr_arg Real.sqrt hsq
  rwa [Real.sqrt_sq (hsNorm_nonneg_21 _),
    Real.sqrt_sq (mul_nonneg (norm_nonneg _) (hsNorm_nonneg_21 _))] at h

private lemma hsNorm_sum_le_51 {n : Type*} [Fintype n] [DecidableEq n]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Matrix n n ℂ) :
    hsNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, hsNorm (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [hsNorm]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hsNorm_add_le_51 _ _).trans (add_le_add le_rfl ih)

private lemma hsNorm_sub_le_51 {n : Type*} [Fintype n] [DecidableEq n]
    (A₁ A₂ : Matrix n n ℂ) : hsNorm (A₁ - A₂) ≤ hsNorm A₁ + hsNorm A₂ := by
  rw [sub_eq_add_neg]
  have hneg : hsNorm (-A₂) = hsNorm A₂ := by
    rw [show -A₂ = (-1 : ℂ) • A₂ by simp, hsNorm_smul_51]; simp
  exact (hsNorm_add_le_51 A₁ (-A₂)).trans_eq (by rw [hneg])

private lemma hsNorm_bellState_51 {d q : ℕ} (Λ : Finset (Site d)) :
    hsNorm (bellState (d := d) (q := q) Λ) = 1 := by
  have hsq : (hsNorm (bellState (d := d) (q := q) Λ)) ^ 2 = 1 := by
    unfold bellState
    rw [hsNorm_smul_51, mul_pow, norm_inv, Complex.norm_real,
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

private lemma hsNorm_superOp_le_51 {n : Type*} [Fintype n] [DecidableEq n]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (Y : Matrix n n ℂ) :
    hsNorm (Φ Y) ≤ superOpHSNorm Φ * hsNorm Y := by
  by_cases hY : hsNorm Y = 0
  · have hY0 : Y = 0 := by
      have hsq : (hsNorm Y) ^ 2 = 0 := by rw [hY]; norm_num
      rw [hsNorm_sq_eq_sum_21] at hsq
      ext a b
      have hrow : ∑ b' : n, ‖Y a b'‖ ^ 2 = 0 :=
        Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) |>.mp
          hsq a (Finset.mem_univ a)
      have hent : ‖Y a b‖ ^ 2 = 0 :=
        Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _) |>.mp hrow b (Finset.mem_univ b)
      simpa using hent
    rw [hY, hY0, map_zero, mul_zero]
    unfold hsNorm; simp
  · have hYpos : 0 < hsNorm Y := lt_of_le_of_ne (hsNorm_nonneg_21 Y) (Ne.symm hY)
    let Yhat : Matrix n n ℂ := (((hsNorm Y)⁻¹ : ℝ) : ℂ) • Y
    have hYhat : hsNorm Yhat = 1 := by
      dsimp only [Yhat]; rw [hsNorm_smul_51, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hYpos.le), inv_mul_cancel₀ hYpos.ne']
    let Eij (i j : n) : Matrix n n ℂ := Matrix.of fun r c => if r = i ∧ c = j then 1 else 0
    have hbdd : BddAbove { r : ℝ | ∃ Z : Matrix n n ℂ, hsNorm Z = 1 ∧ r = hsNorm (Φ Z) } := by
      let B : ℝ := ∑ i : n, ∑ j : n, hsNorm (Φ (Eij i j))
      refine ⟨B, fun r hr => ?_⟩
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
        conv_lhs => rw [hZ_rep]
        simp only [map_sum, map_smul]
      rw [hΦZ]
      refine (hsNorm_sum_le_51 _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (hsNorm_sum_le_51 _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [hsNorm_smul_51]
      exact mul_le_of_le_one_left (hsNorm_nonneg_21 _) (hZ_entry i j)
    have hle_sup : hsNorm (Φ Yhat) ≤ superOpHSNorm Φ :=
      le_csSup hbdd ⟨Yhat, hYhat, rfl⟩
    have hY_eq : Y = ((hsNorm Y : ℝ) : ℂ) • Yhat := by
      dsimp only [Yhat]; rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hYpos.ne',
        Complex.ofReal_one, one_smul]
    have hΦY : hsNorm (Φ Y) = hsNorm Y * hsNorm (Φ Yhat) := by
      conv_lhs => rw [hY_eq]
      rw [map_smul, hsNorm_smul_51, Complex.norm_real, Real.norm_of_nonneg hYpos.le]
    rw [hΦY, mul_comm]
    exact mul_le_mul_of_nonneg_right hle_sup hYpos.le

private lemma superOpHSNorm_lr_le_51 {n : Type*} [Fintype n] [DecidableEq n]
    (L R : Matrix n n ℂ) :
    superOpHSNorm
      ({ toFun := fun Y => L * Y - Y * R
         map_add' := fun a b => by ext i j; simp [Matrix.mul_add, Matrix.add_mul]; ring
         map_smul' := fun c a => by ext i j; simp; ring } : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) ≤
      opNorm L + opNorm R := by
  refine superOpHSNorm_le_of_bound_51 (add_nonneg (norm_nonneg _) (norm_nonneg _)) fun Y => ?_
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  have hsub := hsNorm_sub_le_51 (L * Y) (Y * R)
  have h1 := hsNorm_mul_le_opNorm_mul_hsNorm_21 L Y
  have h2 := hsNorm_mul_le_hsNorm_mul_opNorm_21 Y R
  linarith only [hsub, h1, h2]

/-- Uniform `L²(μ)` bound and `C e^{-c R}` ball-cut bound for `ckgBLin` (pure Mathlib, zero LR/FA/CDL). -/
lemma ckgBLin_ball_cut_pure {d q r₀ : ℕ} {J : ℝ} :
    ∃ C_ckg c_ckg : ℝ, 0 < C_ckg ∧ 0 < c_ckg ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)) {x : Site d} (hx : x ∈ Λ)
        (u : Fin (4 ^ q)) (R : ℕ),
        let D := inducedHam I Λ
        let DR := embedOp (Finset.filter_subset _ _) (inducedHam I (ball Λ x R))
        (∀ p : ℝ × ℝ,
          superOpHSNorm (ckgBLin D hx u p.1 p.2) ≤
            ckgFilterConst * (1 + Real.exp (p.2 / 2 + 1 / 4)) ∧
          superOpHSNorm (ckgBLin DR hx u p.1 p.2) ≤
            ckgFilterConst * (1 + Real.exp (p.2 / 2 + 1 / 4))) ∧
        (∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin DR hx u p.1 p.2)) ^ 2 ≤ C_ckg) ∧
        (∫ p : ℝ × ℝ, ckgMuDensity p *
          (superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DR hx u p.1 p.2)) ^ 2 ≤
          C_ckg * Real.exp (-c_ckg * (R : ℝ))) ∧
        MeasureTheory.Integrable (fun p : ℝ × ℝ =>
          ckgMuDensity p * (superOpHSNorm (ckgBLin DR hx u p.1 p.2)) ^ 2) ∧
        MeasureTheory.Integrable (fun p : ℝ × ℝ =>
          ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DR hx u p.1 p.2)) ^ 2) := by
  obtain ⟨C_bc, hC_bc_pos, hBC⟩ := alphaConj_ball_cut_pure (d := d) (q := q) (r₀ := r₀) (J := J)
  let c_lr : ℝ := ((r₀ + 1 : ℕ) : ℝ)⁻¹ / 2
  let v_lr : ℝ := 8 * max J 0 * ((2 * r₀ + 1) ^ d : ℝ) + 1
  have hc_lr_pos : 0 < c_lr := by dsimp only [c_lr]; positivity
  have hv_lr_pos : 0 < v_lr := by dsimp only [v_lr]; positivity
  let c_v : ℝ := c_lr / (4 * v_lr)
  have hc_v_pos : 0 < c_v := by positivity
  -- Integrability and bounds for the 1D densities `z ↦ exp(-z^2/2)` and `v ↦ (cosh (2 π v))⁻¹`
  have hsech_le : ∀ v : ℝ, (Real.cosh (2 * Real.pi * v))⁻¹ ≤ 2 * Real.exp (-2 * Real.pi * |v|) := fun v => by
    have hcosh : Real.exp (2 * Real.pi * |v|) / 2 ≤ Real.cosh (2 * Real.pi * v) := by
      have h1 : Real.cosh (2 * Real.pi * |v|) = (Real.exp (2 * Real.pi * |v|) + Real.exp (-(2 * Real.pi * |v|))) / 2 :=
        Real.cosh_eq _
      have h2 : Real.cosh (2 * Real.pi * |v|) = Real.cosh (2 * Real.pi * v) := by
        rcases le_total 0 v with hv | hv
        · rw [abs_of_nonneg hv]
        · rw [abs_of_nonpos hv, mul_neg, Real.cosh_neg]
      rw [← h2, h1]; linarith only [Real.exp_pos (-(2 * Real.pi * |v|))]
    rw [inv_le_comm₀ (Real.cosh_pos _) (by positivity),
      show -2 * Real.pi * |v| = -(2 * Real.pi * |v|) by ring, Real.exp_neg]
    calc (2 * (Real.exp (2 * Real.pi * |v|))⁻¹)⁻¹
        = Real.exp (2 * Real.pi * |v|) / 2 := by field_simp [(Real.exp_pos _).ne']
      _ ≤ Real.cosh (2 * Real.pi * v) := hcosh
  have hsech_int : Integrable (fun v : ℝ => (Real.cosh (2 * Real.pi * v))⁻¹) := by
    have hmaj : Integrable (fun v : ℝ => 2 * Real.exp (-2 * Real.pi * |v|)) := by
      let g (v : ℝ) : ℝ := Set.indicator (Set.Ici 0) (fun t => 2 * Real.exp (-(2 * Real.pi) * t)) v
      have hg : Integrable g := by
        rw [MeasureTheory.integrable_indicator_iff measurableSet_Ici]
        have hIoi : IntegrableOn (fun t : ℝ => 2 * Real.exp (-(2 * Real.pi) * t)) (Set.Ioi (0 : ℝ)) volume :=
          (integrableOn_exp_mul_Ioi (a := -(2 * Real.pi)) (by linarith only [Real.pi_pos]) 0).const_mul 2
        exact MeasureTheory.IntegrableOn.congr_set_ae hIoi MeasureTheory.Ioi_ae_eq_Ici.symm
      have hgn : Integrable (fun v => g (-v)) := hg.comp_neg
      refine (hg.add hgn).mono' (by fun_prop : Continuous (fun v : ℝ => 2 * Real.exp (-2 * Real.pi * |v|))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      rcases le_total 0 v with hv | hv
      · have hmem : v ∈ Set.Ici (0 : ℝ) := hv
        have h1 : g v = 2 * Real.exp (-2 * Real.pi * |v|) := by
          simp only [g, Set.indicator_of_mem hmem, abs_of_nonneg hv]; congr 2; ring
        have h2 : 0 ≤ g (-v) := Set.indicator_nonneg (fun _ _ => by positivity) (-v)
        change 2 * Real.exp (-2 * Real.pi * |v|) ≤ g v + g (-v)
        linarith only [h1, h2]
      · have hmem : -v ∈ Set.Ici (0 : ℝ) := by simp; linarith only [hv]
        have h1 : g (-v) = 2 * Real.exp (-2 * Real.pi * |v|) := by
          simp only [g, Set.indicator_of_mem hmem, abs_of_nonpos hv]; congr 2; ring
        have h2 : 0 ≤ g v := Set.indicator_nonneg (fun _ _ => by positivity) v
        change 2 * Real.exp (-2 * Real.pi * |v|) ≤ g v + g (-v)
        linarith only [h1, h2]
    have hcont_sech : Continuous (fun v : ℝ => (Real.cosh (2 * Real.pi * v))⁻¹) :=
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).inv₀ fun v => (Real.cosh_pos _).ne'
    exact hmaj.mono' hcont_sech.aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => by
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.cosh_pos _).le)]; exact hsech_le v)
  have hsech_tail : ∀ V : ℝ, 0 ≤ V →
      ∫ v : ℝ, Set.indicator { v : ℝ | V < |v| } (fun t => (Real.cosh (2 * Real.pi * t))⁻¹) v ≤
        (2 / Real.pi) * Real.exp (-2 * Real.pi * V) := fun V hV => by
    let ga (v : ℝ) : ℝ := Set.indicator (Set.Ioi V) (fun t => 2 * Real.exp (-(2 * Real.pi) * t)) v
    have hga : Integrable ga := by
      rw [MeasureTheory.integrable_indicator_iff measurableSet_Ioi]
      exact (integrableOn_exp_mul_Ioi (a := -(2 * Real.pi)) (by linarith only [Real.pi_pos]) V).const_mul 2
    have hgb : Integrable (fun v => ga (-v)) := hga.comp_neg
    have hga_val : ∫ v : ℝ, ga v = (1 / Real.pi) * Real.exp (-2 * Real.pi * V) := by
      rw [MeasureTheory.integral_indicator measurableSet_Ioi, MeasureTheory.integral_const_mul]
      have h1 : ∫ t in Set.Ioi V, Real.exp (-(2 * Real.pi) * t) =
          Real.exp (-2 * Real.pi * V) / (2 * Real.pi) := by
        have hderiv : ∀ t ∈ Set.Ici V,
            HasDerivAt (fun s : ℝ => -(2 * Real.pi)⁻¹ * Real.exp (-(2 * Real.pi) * s))
              (Real.exp (-(2 * Real.pi) * t)) t := fun t _ => by
          have ha : HasDerivAt (fun s : ℝ => -(2 * Real.pi) * s) (-(2 * Real.pi)) t := by
            simpa using (hasDerivAt_id t).const_mul (-(2 * Real.pi))
          convert ha.exp.const_mul (-(2 * Real.pi)⁻¹) using 1; field_simp [Real.pi_ne_zero]
        have htend : Filter.Tendsto (fun s : ℝ => -(2 * Real.pi)⁻¹ * Real.exp (-(2 * Real.pi) * s))
            Filter.atTop (nhds 0) := by
          have h1 := Filter.Tendsto.const_mul_atTop_of_neg (r := -(2 * Real.pi)) (by linarith only [Real.pi_pos]) Filter.tendsto_id
          simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-(2 * Real.pi)⁻¹)
        rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
          (integrableOn_exp_mul_Ioi (a := -(2 * Real.pi)) (by linarith only [Real.pi_pos]) V) htend]
        have hring : -(2 * Real.pi) * V = -2 * Real.pi * V := by ring
        rw [hring]; ring
      rw [h1]; field_simp [Real.pi_ne_zero]
    have hgb_val : ∫ v : ℝ, ga (-v) = ∫ v : ℝ, ga v := by
      have hA : MeasurableEmbedding (fun x : ℝ => -x) :=
        (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
      have h1 := hA.integral_map (μ := volume) ga
      rw [Measure.map_neg_eq_self (volume : Measure ℝ)] at h1; exact h1.symm
    have hmeas : MeasurableSet { v : ℝ | V < |v| } :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have hind_int : Integrable (Set.indicator { v : ℝ | V < |v| } (fun t => (Real.cosh (2 * Real.pi * t))⁻¹)) :=
      hsech_int.indicator hmeas
    have hpt : ∀ v : ℝ, Set.indicator { v : ℝ | V < |v| } (fun t => (Real.cosh (2 * Real.pi * t))⁻¹) v ≤
        ga v + ga (-v) := fun v => by
      by_cases hv : V < |v|
      · have hv_mem : v ∈ { v : ℝ | V < |v| } := hv
        rw [Set.indicator_of_mem hv_mem]
        rcases lt_or_gt_of_ne (show v ≠ 0 by intro h0; subst h0; simp at hv; linarith only [hv, hV]) with hvn | hvp
        · have hnot : v ∉ Set.Ioi V := by simp; linarith only [hvn, hV]
          have hmem : -v ∈ Set.Ioi V := by rw [abs_of_neg hvn] at hv; exact hv
          simp only [ga, Set.indicator_of_notMem hnot, Set.indicator_of_mem hmem, zero_add]
          exact (hsech_le v).trans_eq (by rw [abs_of_neg hvn]; congr 2; ring)
        · have hmem : v ∈ Set.Ioi V := by rw [abs_of_pos hvp] at hv; exact hv
          have hnot : -v ∉ Set.Ioi V := by simp; linarith only [hvp, hV]
          simp only [ga, Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot, add_zero]
          exact (hsech_le v).trans_eq (by rw [abs_of_pos hvp]; congr 2; ring)
      · have hv_nmem : v ∉ { v : ℝ | V < |v| } := hv
        rw [Set.indicator_of_notMem hv_nmem]
        exact add_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) v)
          (Set.indicator_nonneg (fun _ _ => by positivity) (-v))
    have hmono : ∫ v : ℝ, Set.indicator { v : ℝ | V < |v| } (fun t => (Real.cosh (2 * Real.pi * t))⁻¹) v ≤
        ∫ v : ℝ, (ga v + ga (-v)) :=
      MeasureTheory.integral_mono hind_int (hga.add hgb) hpt
    rw [MeasureTheory.integral_add hga hgb, hgb_val, hga_val] at hmono
    exact hmono.trans_eq (by ring)
  have hsech_tot : ∫ v : ℝ, (Real.cosh (2 * Real.pi * v))⁻¹ ≤ 2 / Real.pi := by
    let ga (v : ℝ) : ℝ := Set.indicator (Set.Ici (0 : ℝ)) (fun t => 2 * Real.exp (-(2 * Real.pi) * t)) v
    have hga : Integrable ga := by
      rw [MeasureTheory.integrable_indicator_iff measurableSet_Ici]
      have hIoi : IntegrableOn (fun t : ℝ => 2 * Real.exp (-(2 * Real.pi) * t)) (Set.Ioi (0 : ℝ)) volume :=
        (integrableOn_exp_mul_Ioi (a := -(2 * Real.pi)) (by linarith only [Real.pi_pos]) 0).const_mul 2
      exact MeasureTheory.IntegrableOn.congr_set_ae hIoi MeasureTheory.Ioi_ae_eq_Ici.symm
    have hgb : Integrable (fun v => ga (-v)) := hga.comp_neg
    have hga_val : ∫ v : ℝ, ga v = 1 / Real.pi := by
      rw [MeasureTheory.integral_indicator measurableSet_Ici, MeasureTheory.integral_Ici_eq_integral_Ioi,
        MeasureTheory.integral_const_mul]
      have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivAt (fun s : ℝ => -(2 * Real.pi)⁻¹ * Real.exp (-(2 * Real.pi) * s))
            (Real.exp (-(2 * Real.pi) * t)) t := fun t _ => by
        have ha : HasDerivAt (fun s : ℝ => -(2 * Real.pi) * s) (-(2 * Real.pi)) t := by
          simpa using (hasDerivAt_id t).const_mul (-(2 * Real.pi))
        convert ha.exp.const_mul (-(2 * Real.pi)⁻¹) using 1; field_simp [Real.pi_ne_zero]
      have htend : Filter.Tendsto (fun s : ℝ => -(2 * Real.pi)⁻¹ * Real.exp (-(2 * Real.pi) * s))
          Filter.atTop (nhds 0) := by
        have h1 := Filter.Tendsto.const_mul_atTop_of_neg (r := -(2 * Real.pi)) (by linarith only [Real.pi_pos]) Filter.tendsto_id
        simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-(2 * Real.pi)⁻¹)
      rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
        (integrableOn_exp_mul_Ioi (a := -(2 * Real.pi)) (by linarith only [Real.pi_pos]) 0) htend]
      simp only [mul_zero, Real.exp_zero, mul_one, zero_sub, neg_neg]
      field_simp [Real.pi_ne_zero]
    have hgb_val : ∫ v : ℝ, ga (-v) = ∫ v : ℝ, ga v := by
      have hA : MeasurableEmbedding (fun x : ℝ => -x) :=
        (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
      have h1 := hA.integral_map (μ := volume) ga
      rw [Measure.map_neg_eq_self (volume : Measure ℝ)] at h1; exact h1.symm
    have hpt : ∀ v : ℝ, (Real.cosh (2 * Real.pi * v))⁻¹ ≤ ga v + ga (-v) := fun v => by
      refine (hsech_le v).trans ?_
      rcases le_total 0 v with hv | hv
      · have hmem : v ∈ Set.Ici (0 : ℝ) := hv
        have h1 : ga v = 2 * Real.exp (-2 * Real.pi * |v|) := by
          simp only [ga, Set.indicator_of_mem hmem, abs_of_nonneg hv]; congr 2; ring
        have h2 : 0 ≤ ga (-v) := Set.indicator_nonneg (fun _ _ => by positivity) (-v)
        linarith only [h1, h2]
      · have hmem : -v ∈ Set.Ici (0 : ℝ) := by simp; linarith only [hv]
        have h1 : ga (-v) = 2 * Real.exp (-2 * Real.pi * |v|) := by
          simp only [ga, Set.indicator_of_mem hmem, abs_of_nonpos hv]; congr 2; ring
        have h2 : 0 ≤ ga v := Set.indicator_nonneg (fun _ _ => by positivity) v
        linarith only [h1, h2]
    have hmono : ∫ v : ℝ, (Real.cosh (2 * Real.pi * v))⁻¹ ≤ ∫ v : ℝ, (ga v + ga (-v)) :=
      MeasureTheory.integral_mono hsech_int (hga.add hgb) hpt
    rw [MeasureTheory.integral_add hga hgb, hgb_val, hga_val] at hmono
    exact hmono.trans_eq (by ring)
  -- 1D Gaussian integral for `z`: `∫ (exp(-(z+1)^2/2) + exp(-z^2/2)) dz = 2 √(2π)`
  have hgauss_z1 : Integrable (fun z : ℝ => Real.exp (-(z + 1) ^ 2 / 2)) := by
    have h := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    have hcomp := h.comp_add_right (1 : ℝ)
    exact hcomp.congr (Filter.Eventually.of_forall fun z => by dsimp only; congr 1; ring)
  have hgauss_z2 : Integrable (fun z : ℝ => Real.exp (-z ^ 2 / 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr
      (Filter.Eventually.of_forall fun z => by dsimp only; congr 1; ring)
  have hz_int_val : ∫ z : ℝ, (Real.exp (-(z + 1) ^ 2 / 2) + Real.exp (-z ^ 2 / 2)) =
      2 * Real.sqrt (2 * Real.pi) := by
    rw [MeasureTheory.integral_add hgauss_z1 hgauss_z2]
    have h2 : ∫ z : ℝ, Real.exp (-z ^ 2 / 2) = Real.sqrt (2 * Real.pi) := by
      have heq : (fun z : ℝ => Real.exp (-z ^ 2 / 2)) = fun z => Real.exp (-(1 / 2 : ℝ) * z ^ 2) :=
        funext fun z => by congr 1; ring
      rw [heq, integral_gaussian (1 / 2 : ℝ)]
      congr 1; ring
    have h1 : ∫ z : ℝ, Real.exp (-(z + 1) ^ 2 / 2) = Real.sqrt (2 * Real.pi) := by
      rw [← h2]
      exact MeasureTheory.integral_add_right_eq_self (fun z : ℝ => Real.exp (-z ^ 2 / 2)) 1
    rw [h1, h2]; ring
  -- Define final constants `(C_ckg, c_ckg)`!
  let C_jump_cut : ℝ := ckgFilterConst * (C_bc + 6)
  let c_cut1 : ℝ := min (c_lr / 4) (min c_v (2 * Real.pi * c_v))
  have hc_cut1_pos : 0 < c_cut1 := by positivity
  let C_ckg : ℝ := (2 * ckgFilterConst ^ 2 + 4 * C_jump_cut ^ 2 + 16 * ckgFilterConst ^ 2) *
    (2 * Real.sqrt (2 * Real.pi)) * (2 / Real.pi) + 1
  refine ⟨C_ckg, c_cut1, by positivity, hc_cut1_pos, ?_⟩
  intro I Λ x hx u R D DR
  have hD : D.IsHermitian := inducedHam_isHermitian_21 I Λ
  have hDR : DR.IsHermitian := embedOp_isHermitian_51 _ (inducedHam_isHermitian_21 I (ball Λ x R))
  have hu_op : opNorm (onSitePauli hx u) ≤ 1 := by
    obtain ⟨Pu, hPu_eq, hPu_op⟩ := onSitePauli_eq_embedOp_21 hx u
    rw [hPu_eq]; exact (opNorm_embedOp_le_21 _ _).trans hPu_op
  have hckg_pos : 0 < ckgFilterConst := by unfold ckgFilterConst; positivity
  -- Helper: pointwise bound on `superOpHSNorm (ckgBLin H hx u v z)` for any Hermitian `H`!
  have hpt_any : ∀ (H : Op d q Λ) (_hH : H.IsHermitian) (p : ℝ × ℝ),
      superOpHSNorm (ckgBLin H hx u p.1 p.2) ≤ ckgFilterConst * (1 + Real.exp (p.2 / 2 + 1 / 4)) := by
    intro H hH p
    unfold ckgBLin ckgBCoupling
    refine (superOpHSNorm_lr_le_51 _ _).trans ?_
    have hL : opNorm (alphaConj H (Complex.I * (p.1 : ℂ))
        (adFunc H (fun ω => ckgFilter ckgFilterConst ω p.2) (onSitePauli hx u))) ≤ ckgFilterConst := by
      rw [opNorm_alphaConj_imag hH p.1]
      have h1 := opNorm_adFunc_ckgFilter_le hH ckgFilterConst p.2 (onSitePauli hx u)
      rw [abs_of_pos hckg_pos] at h1
      exact h1.trans (mul_le_of_le_one_right hckg_pos.le hu_op)
    have hR : opNorm (alphaConj H (Complex.I * (p.1 : ℂ) + (1 / 2 : ℂ))
        (adFunc H (fun ω => ckgFilter ckgFilterConst ω p.2) (onSitePauli hx u))) ≤
        ckgFilterConst * Real.exp (p.2 / 2 + 1 / 4) := by
      rw [← alphaConj_add hH, opNorm_alphaConj_imag hH p.1]
      have hsh := alphaConj_adFunc_ckgFilter hH ckgFilterConst (1 / 2) p.2 (onSitePauli hx u)
      have hhalf : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
      rw [hhalf] at hsh
      rw [hsh]
      unfold opNorm; rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have h1 := opNorm_adFunc_ckgFilter_le hH ckgFilterConst (p.2 + 2 * (1 / 2)) (onSitePauli hx u)
      rw [abs_of_pos hckg_pos] at h1
      have h2 : ‖adFunc H (fun ω => ckgFilter ckgFilterConst ω (p.2 + 2 * (1 / 2))) (onSitePauli hx u)‖ ≤
          ckgFilterConst := h1.trans (mul_le_of_le_one_right hckg_pos.le hu_op)
      have hring : (1 / 2 : ℝ) * p.2 + (1 / 2 : ℝ) ^ 2 = p.2 / 2 + 1 / 4 := by ring
      rw [hring]
      nlinarith only [h2, Real.exp_pos (p.2 / 2 + 1 / 4)]
    have hdist : ckgFilterConst * (1 + Real.exp (p.2 / 2 + 1 / 4)) =
        ckgFilterConst + ckgFilterConst * Real.exp (p.2 / 2 + 1 / 4) := by ring
    linarith only [hL, hR, hdist]
  -- Pointwise ball-cut bound on `alphaConj D (I * v) (adFunc D (ckgFilter · z') u) - alphaConj DR ...` for `|v| ≤ c_v * R`!
  have hjump_cut : ∀ (v z' : ℝ), |v| ≤ c_v * (R : ℝ) →
      opNorm (alphaConj D (Complex.I * (v : ℂ)) (adFunc D (fun ω => ckgFilter ckgFilterConst ω z') (onSitePauli hx u)) -
        alphaConj DR (Complex.I * (v : ℂ)) (adFunc DR (fun ω => ckgFilter ckgFilterConst ω z') (onSitePauli hx u))) ≤
        C_jump_cut * Real.exp (-c_cut1 * (R : ℝ)) := by
    intro v z' hv
    -- Rewrite both terms via `adFunc_ckgFilter_eq_integral` + `alphaConj_add`!
    have hrep : ∀ (H : Op d q Λ) (_hH : H.IsHermitian),
        alphaConj H (Complex.I * (v : ℂ)) (adFunc H (fun ω => ckgFilter ckgFilterConst ω z') (onSitePauli hx u)) =
        (((ckgFilterConst / Real.sqrt Real.pi : ℝ) : ℂ)) •
          ∫ t : ℝ, (Complex.exp (-(t : ℂ) ^ 2 - Complex.I * (z' : ℂ) * (t : ℂ))) •
            alphaConj H (Complex.I * ((v + t : ℝ) : ℂ)) (onSitePauli hx u) := by
      intro H hH
      rw [adFunc_ckgFilter_eq_integral hH ckgFilterConst z' (onSitePauli hx u)]
      let φ : Op d q Λ →L[ℝ] Op d q Λ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun A => alphaConj H (Complex.I * (v : ℂ)) A
            map_add' := fun A B => by unfold alphaConj; simp only [Matrix.mul_add, Matrix.add_mul]
            map_smul' := fun r A => by
              simp only [RingHom.id_apply]; unfold alphaConj
              change matExp ((Complex.I * (v : ℂ)) • H) * ((r : ℂ) • A) * matExp ((-(Complex.I * (v : ℂ))) • H) =
                (r : ℂ) • (matExp ((Complex.I * (v : ℂ)) • H) * A * matExp ((-(Complex.I * (v : ℂ))) • H))
              simp }
      have hint : Integrable (fun t : ℝ => (Complex.exp (-(t : ℂ) ^ 2 - Complex.I * (z' : ℂ) * (t : ℂ))) •
          alphaConj H (Complex.I * (t : ℂ)) (onSitePauli hx u)) := by
        have hcont : Continuous (fun t : ℝ => (Complex.exp (-(t : ℂ) ^ 2 - Complex.I * (z' : ℂ) * (t : ℂ))) •
            alphaConj H (Complex.I * (t : ℂ)) (onSitePauli hx u)) := by
          have hE1 : Continuous (fun s : ℝ => matExp ((Complex.I * (s : ℂ)) • H)) :=
            continuous_iff_continuousAt.mpr fun s => (hasDerivAt_matExp_imag_51 hH s).continuousAt
          have hE2 : Continuous (fun s : ℝ => matExp ((-(Complex.I * (s : ℂ))) • H)) := by
            have hneg : (-H).IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hH.eq]
            have hfun : (fun s : ℝ => matExp ((-(Complex.I * (s : ℂ))) • H)) =
                fun s : ℝ => matExp ((Complex.I * (s : ℂ)) • (-H)) := funext fun s => by
              congr 1; simp [smul_neg, neg_smul]
            rw [hfun]
            exact continuous_iff_continuousAt.mpr fun s => (hasDerivAt_matExp_imag_51 hneg s).continuousAt
          exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.pow 2).neg.sub
            (continuous_const.mul Complex.continuous_ofReal))).smul ((hE1.mul continuous_const).mul hE2)
        refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul 1).mono'
          hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
        rw [norm_smul, Complex.norm_exp]
        have hre : (-(t : ℂ) ^ 2 - Complex.I * (z' : ℂ) * (t : ℂ)).re = -t ^ 2 := by
          simp [sq, Complex.sub_re, Complex.neg_re, Complex.mul_re]
        rw [hre, one_mul, show ‖alphaConj H (Complex.I * (t : ℂ)) (onSitePauli hx u)‖ = opNorm (onSitePauli hx u)
          from opNorm_alphaConj_imag hH t _]
        have h1 : Real.exp (-t ^ 2) * opNorm (onSitePauli hx u) ≤ Real.exp (-t ^ 2) :=
          mul_le_of_le_one_right (Real.exp_pos _).le hu_op
        simpa [neg_mul, one_mul] using h1
      have hcomm := φ.integral_comp_comm hint
      have hsmul : alphaConj H (Complex.I * (v : ℂ))
          ((((ckgFilterConst / Real.sqrt Real.pi : ℝ) : ℂ)) •
            ∫ t : ℝ, (Complex.exp (-(t : ℂ) ^ 2 - Complex.I * (z' : ℂ) * (t : ℂ))) •
              alphaConj H (Complex.I * (t : ℂ)) (onSitePauli hx u)) =
          (((ckgFilterConst / Real.sqrt Real.pi : ℝ) : ℂ)) •
            φ (∫ t : ℝ, (Complex.exp (-(t : ℂ) ^ 2 - Complex.I * (z' : ℂ) * (t : ℂ))) •
              alphaConj H (Complex.I * (t : ℂ)) (onSitePauli hx u)) := by
        dsimp only [φ, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
        unfold alphaConj; simp
      rw [hsmul, ← hcomm]
      congr 1; refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only [φ, Function.comp_def, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      have hlin : alphaConj H (Complex.I * (v : ℂ))
          ((Complex.exp (-(t : ℂ) ^ 2 - Complex.I * (z' : ℂ) * (t : ℂ))) •
            alphaConj H (Complex.I * (t : ℂ)) (onSitePauli hx u)) =
          (Complex.exp (-(t : ℂ) ^ 2 - Complex.I * (z' : ℂ) * (t : ℂ))) •
            alphaConj H (Complex.I * (v : ℂ)) (alphaConj H (Complex.I * (t : ℂ)) (onSitePauli hx u)) := by
        unfold alphaConj; simp
      rw [hlin, alphaConj_add hH]
      congr 2; push_cast; ring
    rw [hrep D hD, hrep DR hDR, ← smul_sub]
    unfold opNorm
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hckg_pos.le (Real.sqrt_nonneg _))]
    have hint_diff : ∀ (H : Op d q Λ) (_hH : H.IsHermitian),
        Integrable (fun t : ℝ => (Complex.exp (-(t : ℂ) ^ 2 - Complex.I * (z' : ℂ) * (t : ℂ))) •
          alphaConj H (Complex.I * ((v + t : ℝ) : ℂ)) (onSitePauli hx u)) := fun H hH => by
      have hcont : Continuous (fun t : ℝ => (Complex.exp (-(t : ℂ) ^ 2 - Complex.I * (z' : ℂ) * (t : ℂ))) •
          alphaConj H (Complex.I * ((v + t : ℝ) : ℂ)) (onSitePauli hx u)) := by
        have hE1 : Continuous (fun s : ℝ => matExp ((Complex.I * (s : ℂ)) • H)) :=
          continuous_iff_continuousAt.mpr fun s => (hasDerivAt_matExp_imag_51 hH s).continuousAt
        have hE2 : Continuous (fun s : ℝ => matExp ((-(Complex.I * (s : ℂ))) • H)) := by
          have hneg : (-H).IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hH.eq]
          have hfun : (fun s : ℝ => matExp ((-(Complex.I * (s : ℂ))) • H)) =
              fun s : ℝ => matExp ((Complex.I * (s : ℂ)) • (-H)) := funext fun s => by
            congr 1; simp [smul_neg, neg_smul]
          rw [hfun]
          exact continuous_iff_continuousAt.mpr fun s => (hasDerivAt_matExp_imag_51 hneg s).continuousAt
        exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.pow 2).neg.sub
          (continuous_const.mul Complex.continuous_ofReal))).smul
          (((hE1.comp (continuous_const.add continuous_id)).mul continuous_const).mul
            (hE2.comp (continuous_const.add continuous_id)))
      refine (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).mono'
        hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
      rw [norm_smul, Complex.norm_exp]
      have hre : (-(t : ℂ) ^ 2 - Complex.I * (z' : ℂ) * (t : ℂ)).re = -t ^ 2 := by
        simp [sq, Complex.sub_re, Complex.neg_re, Complex.mul_re]
      rw [hre, show ‖alphaConj H (Complex.I * ((v + t : ℝ) : ℂ)) (onSitePauli hx u)‖ = opNorm (onSitePauli hx u)
        from opNorm_alphaConj_imag hH (v + t) _]
      simpa [neg_mul, one_mul] using mul_le_of_le_one_right (Real.exp_pos _).le hu_op
    rw [← MeasureTheory.integral_sub (hint_diff D hD) (hint_diff DR hDR)]
    -- Split integrand on `|t| ≤ c_v * R` (use `hBC`) and `|t| > c_v * R` (use `exp(-t^2) ≤ exp(-c_v * R * |t|)` or `exp(-t^2/2) * exp(-c_v^2 * R^2 / 2)`)!
    let T_cut : ℝ := c_v * (R : ℝ)
    have hT_nn : 0 ≤ T_cut := by positivity
    let f_maj (t : ℝ) : ℝ :=
      Real.exp (-t ^ 2) * (C_bc * Real.exp (-c_cut1 * (R : ℝ))) +
      Set.indicator { t : ℝ | T_cut < |t| } (fun s => 2 * Real.exp (-s ^ 2)) t
    have hf_pt : ∀ t : ℝ,
        ‖(Complex.exp (-(t : ℂ) ^ 2 - Complex.I * (z' : ℂ) * (t : ℂ))) •
            alphaConj D (Complex.I * ((v + t : ℝ) : ℂ)) (onSitePauli hx u) -
          (Complex.exp (-(t : ℂ) ^ 2 - Complex.I * (z' : ℂ) * (t : ℂ))) •
            alphaConj DR (Complex.I * ((v + t : ℝ) : ℂ)) (onSitePauli hx u)‖ ≤ f_maj t := fun t => by
      rw [← smul_sub, norm_smul, Complex.norm_exp]
      have hre : (-(t : ℂ) ^ 2 - Complex.I * (z' : ℂ) * (t : ℂ)).re = -t ^ 2 := by
        simp [sq, Complex.sub_re, Complex.neg_re, Complex.mul_re]
      rw [hre]
      by_cases ht : |t| ≤ T_cut
      · have hbc := hBC I Λ hx u R (v + t)
        have hvt : |v + t| ≤ 2 * T_cut := (abs_add_le v t).trans (by linarith only [hv, ht])
        have hexp_le : v_lr * |v + t| - c_lr * (R : ℝ) ≤ -c_cut1 * (R : ℝ) := by
          have h1 : v_lr * |v + t| ≤ (c_lr / 2) * (R : ℝ) := by
            have h2 : v_lr * (2 * T_cut) = (c_lr / 2) * (R : ℝ) := by
              dsimp only [T_cut, c_v]; field_simp [hv_lr_pos.ne']; ring
            nlinarith only [hvt, hv_lr_pos, h2]
          have h3 : c_cut1 ≤ c_lr / 4 := min_le_left _ _
          nlinarith only [h1, h3, hc_lr_pos, show (0 : ℝ) ≤ (R : ℝ) by positivity]
        have h1 : Real.exp (-t ^ 2) * ‖alphaConj D (Complex.I * ((v + t : ℝ) : ℂ)) (onSitePauli hx u) -
              alphaConj DR (Complex.I * ((v + t : ℝ) : ℂ)) (onSitePauli hx u)‖ ≤
            Real.exp (-t ^ 2) * (C_bc * Real.exp (-c_cut1 * (R : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (hbc.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hC_bc_pos.le))
            (Real.exp_pos _).le
        dsimp only [f_maj]
        have h2 : 0 ≤ Set.indicator { t : ℝ | T_cut < |t| } (fun s => 2 * Real.exp (-s ^ 2)) t :=
          Set.indicator_nonneg (fun _ _ => by positivity) t
        linarith only [h1, h2]
      · push Not at ht
        have h2 : ‖alphaConj D (Complex.I * ((v + t : ℝ) : ℂ)) (onSitePauli hx u) -
            alphaConj DR (Complex.I * ((v + t : ℝ) : ℂ)) (onSitePauli hx u)‖ ≤ 2 := by
          have htri := norm_sub_le (alphaConj D (Complex.I * ((v + t : ℝ) : ℂ)) (onSitePauli hx u))
            (alphaConj DR (Complex.I * ((v + t : ℝ) : ℂ)) (onSitePauli hx u))
          have h1 : ‖alphaConj D (Complex.I * ((v + t : ℝ) : ℂ)) (onSitePauli hx u)‖ ≤ 1 := by
            change opNorm _ ≤ 1; rw [opNorm_alphaConj_imag hD]; exact hu_op
          have h2' : ‖alphaConj DR (Complex.I * ((v + t : ℝ) : ℂ)) (onSitePauli hx u)‖ ≤ 1 := by
            change opNorm _ ≤ 1; rw [opNorm_alphaConj_imag hDR]; exact hu_op
          linarith only [htri, h1, h2']
        dsimp only [f_maj]
        have ht_mem : t ∈ { t : ℝ | T_cut < |t| } := ht
        rw [Set.indicator_of_mem ht_mem]
        have hpos : 0 ≤ Real.exp (-t ^ 2) * (C_bc * Real.exp (-c_cut1 * (R : ℝ))) := by positivity
        nlinarith only [h2, hpos, Real.exp_pos (-t ^ 2)]
    have hfmaj_int1 : Integrable (fun t : ℝ => Real.exp (-t ^ 2) * (C_bc * Real.exp (-c_cut1 * (R : ℝ)))) :=
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).congr
        (Filter.Eventually.of_forall fun t => by simp)).mul_const _
    have hfmaj_int2 : Integrable (Set.indicator { t : ℝ | T_cut < |t| } (fun s => 2 * Real.exp (-s ^ 2))) :=
      (((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).congr
        (Filter.Eventually.of_forall fun t => by simp)).const_mul 2).indicator
        (measurableSet_lt measurable_const continuous_abs.measurable)
    have hnorm_int := (MeasureTheory.norm_integral_le_integral_norm _).trans
      (MeasureTheory.integral_mono ((hint_diff D hD).sub (hint_diff DR hDR)).norm
        (hfmaj_int1.add hfmaj_int2) hf_pt)
    dsimp only [Pi.add_apply, Pi.sub_apply] at hnorm_int
    rw [MeasureTheory.integral_add hfmaj_int1 hfmaj_int2, MeasureTheory.integral_mul_const] at hnorm_int
    have hgauss1 : ∫ t : ℝ, Real.exp (-t ^ 2) = Real.sqrt Real.pi := by
      simpa using integral_gaussian (1 : ℝ)
    -- Bound tail `∫_{|t| > T_cut} 2 exp(-t^2) dt ≤ 2 * exp(-T_cut) * ∫ exp(-t^2 + |t|)?`
    -- Even cleaner: for `|t| > T_cut ≥ 0`, if `T_cut ≥ 1` then `t^2 ≥ T_cut + t^2 / 2`? No,
    -- for ANY `T_cut ≥ 0` and `|t| > T_cut`, `t^2 ≥ |t| * T_cut`? Better:
    -- `t^2 = (|t| - 1)^2 / 2 + ...` — SIMPLEST: `2 * t^2 ≥ t^2 + T_cut^2`, OR even simpler:
    -- `t^2 / 2 + T_cut - 1/2 ≤ t^2` ALWAYS since `(t - 1)^2 ≥ 0`? Wait: for `|t| > T_cut`:
    -- `( |t| - 1 )^2 ≥ 0 → |t|^2 ≥ 2 |t| - 1`, so `|t|^2 / 2 ≥ |t| - 1/2 ≥ T_cut - 1/2`!
    -- HENCE `t^2 = t^2 / 2 + t^2 / 2 ≥ t^2 / 2 + T_cut - 1/2`, SO `exp(-t^2) ≤ exp(1/2) * exp(-T_cut) * exp(-t^2 / 2)`!!
    have htail2 : ∫ t : ℝ, Set.indicator { t : ℝ | T_cut < |t| } (fun s => 2 * Real.exp (-s ^ 2)) t ≤
        6 * Real.sqrt Real.pi * Real.exp (-c_cut1 * (R : ℝ)) := by
      have hpt2 : ∀ t : ℝ, Set.indicator { t : ℝ | T_cut < |t| } (fun s => 2 * Real.exp (-s ^ 2)) t ≤
          (2 * Real.exp (1 / 2) * Real.exp (-T_cut)) * Real.exp (-t ^ 2 / 2) := fun t => by
        by_cases ht : T_cut < |t|
        · have ht_mem : t ∈ { t : ℝ | T_cut < |t| } := ht
          rw [Set.indicator_of_mem ht_mem]
          have hsq : t ^ 2 / 2 + T_cut - 1 / 2 ≤ t ^ 2 := by
            have h1 : (|t| - 1) ^ 2 ≥ 0 := sq_nonneg _
            have h2 : |t| ^ 2 = t ^ 2 := sq_abs t
            nlinarith only [h1, h2, ht]
          have hexp : Real.exp (-t ^ 2) ≤ Real.exp (1 / 2) * Real.exp (-T_cut) * Real.exp (-t ^ 2 / 2) := by
            rw [← Real.exp_add, ← Real.exp_add]
            exact Real.exp_le_exp.mpr (by linarith only [hsq])
          linarith only [hexp]
        · have ht_nmem : t ∉ { t : ℝ | T_cut < |t| } := ht
          rw [Set.indicator_of_notMem ht_nmem]; positivity
      have hmono := MeasureTheory.integral_mono hfmaj_int2 (hgauss_z2.const_mul _) hpt2
      rw [MeasureTheory.integral_const_mul] at hmono
      have hgz2 : ∫ t : ℝ, Real.exp (-t ^ 2 / 2) = Real.sqrt (2 * Real.pi) := by
        have heq : (fun z : ℝ => Real.exp (-z ^ 2 / 2)) = fun z => Real.exp (-(1 / 2 : ℝ) * z ^ 2) :=
          funext fun z => by congr 1; ring
        rw [heq, integral_gaussian (1 / 2 : ℝ)]; congr 1; ring
      rw [hgz2] at hmono
      have hc_le : c_cut1 ≤ c_v := le_trans (min_le_right _ _) (min_le_left _ _)
      have hT_exp : Real.exp (-T_cut) ≤ Real.exp (-c_cut1 * (R : ℝ)) :=
        Real.exp_le_exp.mpr (by dsimp only [T_cut]; nlinarith only [hc_le, show (0 : ℝ) ≤ (R : ℝ) by positivity])
      have hconst_le : 2 * Real.exp (1 / 2) * Real.sqrt 2 ≤ 6 := by
        have he1 : Real.exp 1 ≤ 4 := by
          have ha : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith only [Real.add_one_le_exp (-1 / 2 : ℝ)]
          have hb : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
          have hc : Real.exp (1 / 2) ≤ 2 := by nlinarith only [ha, hb, Real.exp_pos (1 / 2 : ℝ)]
          have hd : Real.exp 1 = Real.exp (1 / 2) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          rw [hd]; nlinarith only [hc, Real.exp_pos (1 / 2 : ℝ)]
        have hsq : (2 * Real.exp (1 / 2) * Real.sqrt 2) ^ 2 ≤ 36 := by
          have he2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; norm_num
          rw [mul_pow, mul_pow, he2, Real.sq_sqrt (by norm_num)]
          nlinarith only [he1]
        nlinarith only [hsq, Real.exp_pos (1 / 2 : ℝ), Real.sqrt_nonneg 2]
      have hsqrt_split : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
        Real.sqrt_mul (by norm_num) Real.pi
      rw [hsqrt_split] at hmono
      have hprod : 2 * Real.exp (1 / 2) * Real.exp (-T_cut) * (Real.sqrt 2 * Real.sqrt Real.pi) ≤
          6 * Real.sqrt Real.pi * Real.exp (-c_cut1 * (R : ℝ)) := by
        have h1 : 2 * Real.exp (1 / 2) * Real.sqrt 2 * Real.exp (-T_cut) ≤
            6 * Real.exp (-c_cut1 * (R : ℝ)) :=
          mul_le_mul hconst_le hT_exp (Real.exp_pos _).le (by norm_num)
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg Real.pi)
        linarith only [h2]
      exact hmono.trans hprod
    rw [hgauss1] at hnorm_int
    have hcomb : ‖∫ t : ℝ, ((Complex.exp (-(t : ℂ) ^ 2 - Complex.I * (z' : ℂ) * (t : ℂ))) •
        alphaConj D (Complex.I * ((v + t : ℝ) : ℂ)) (onSitePauli hx u) -
        (Complex.exp (-(t : ℂ) ^ 2 - Complex.I * (z' : ℂ) * (t : ℂ))) •
        alphaConj DR (Complex.I * ((v + t : ℝ) : ℂ)) (onSitePauli hx u))‖ ≤
        Real.sqrt Real.pi * ((C_bc + 6) * Real.exp (-c_cut1 * (R : ℝ))) := by
      linarith only [hnorm_int, htail2]
    have hmul := mul_le_mul_of_nonneg_left hcomb (div_nonneg hckg_pos.le (Real.sqrt_nonneg Real.pi))
    have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have heq : ckgFilterConst / Real.sqrt Real.pi * (Real.sqrt Real.pi * ((C_bc + 6) * Real.exp (-c_cut1 * (R : ℝ)))) =
        C_jump_cut * Real.exp (-c_cut1 * (R : ℝ)) := by
      dsimp only [C_jump_cut]; field_simp [hsqrt_ne]
    exact hmul.trans_eq heq
  -- Pointwise ball-cut on `superOpHSNorm (ckgBLin D - ckgBLin DR)` for `|v| ≤ c_v * R`!
  have hdiff_in : ∀ p : ℝ × ℝ, |p.1| ≤ c_v * (R : ℝ) →
      superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DR hx u p.1 p.2) ≤
        C_jump_cut * (1 + Real.exp (p.2 / 2 + 1 / 4)) * Real.exp (-c_cut1 * (R : ℝ)) := fun p hp => by
    have hdiff_lr : ckgBLin D hx u p.1 p.2 - ckgBLin DR hx u p.1 p.2 =
        { toFun := fun Y =>
            (alphaConj D (Complex.I * (p.1 : ℂ)) (adFunc D (fun ω => ckgFilter ckgFilterConst ω p.2) (onSitePauli hx u)) -
             alphaConj DR (Complex.I * (p.1 : ℂ)) (adFunc DR (fun ω => ckgFilter ckgFilterConst ω p.2) (onSitePauli hx u))) * Y -
            Y * (alphaConj D (Complex.I * (p.1 : ℂ) + (1 / 2 : ℂ)) (adFunc D (fun ω => ckgFilter ckgFilterConst ω p.2) (onSitePauli hx u)) -
                 alphaConj DR (Complex.I * (p.1 : ℂ) + (1 / 2 : ℂ)) (adFunc DR (fun ω => ckgFilter ckgFilterConst ω p.2) (onSitePauli hx u)))
          map_add' := fun a b => by ext i j; simp [Matrix.mul_add, Matrix.add_mul]; ring
          map_smul' := fun c a => by ext i j; simp; ring } := by
      ext Y i j; simp [ckgBLin, ckgBCoupling, Matrix.sub_mul, Matrix.mul_sub]; ring
    rw [hdiff_lr]
    refine (superOpHSNorm_lr_le_51 _ _).trans ?_
    have hL := hjump_cut p.1 p.2 hp
    have hR : opNorm (alphaConj D (Complex.I * (p.1 : ℂ) + (1 / 2 : ℂ))
            (adFunc D (fun ω => ckgFilter ckgFilterConst ω p.2) (onSitePauli hx u)) -
          alphaConj DR (Complex.I * (p.1 : ℂ) + (1 / 2 : ℂ))
            (adFunc DR (fun ω => ckgFilter ckgFilterConst ω p.2) (onSitePauli hx u))) ≤
        Real.exp (p.2 / 2 + 1 / 4) * (C_jump_cut * Real.exp (-c_cut1 * (R : ℝ))) := by
      rw [← alphaConj_add hD, ← alphaConj_add hDR]
      have hhalf : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
      rw [← hhalf, alphaConj_adFunc_ckgFilter hD ckgFilterConst (1 / 2) p.2 (onSitePauli hx u),
        alphaConj_adFunc_ckgFilter hDR ckgFilterConst (1 / 2) p.2 (onSitePauli hx u)]
      have hlin : ∀ (H : Op d q Λ) (c : ℂ) (M : Op d q Λ),
          alphaConj H (Complex.I * (p.1 : ℂ)) (c • M) = c • alphaConj H (Complex.I * (p.1 : ℂ)) M :=
        fun H c M => by unfold alphaConj; simp
      rw [hlin D, hlin DR, ← smul_sub]
      unfold opNorm; rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hring : (1 / 2 : ℝ) * p.2 + (1 / 2 : ℝ) ^ 2 = p.2 / 2 + 1 / 4 := by ring
      rw [hring]
      exact mul_le_mul_of_nonneg_left (hjump_cut p.1 (p.2 + 2 * (1 / 2)) hp) (Real.exp_pos _).le
    linarith only [hL, hR]
  have hdiff_all : ∀ p : ℝ × ℝ,
      superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DR hx u p.1 p.2) ≤
        2 * ckgFilterConst * (1 + Real.exp (p.2 / 2 + 1 / 4)) := fun p => by
    refine superOpHSNorm_le_of_bound_51 (by positivity) fun Y => ?_
    have htri : hsNorm ((ckgBLin D hx u p.1 p.2 - ckgBLin DR hx u p.1 p.2) Y) ≤
        hsNorm (ckgBLin D hx u p.1 p.2 Y) + hsNorm (ckgBLin DR hx u p.1 p.2 Y) := by
      let toE : Op d q Λ → EuclideanSpace ℂ (Config d q Λ × Config d q Λ) :=
        fun M => WithLp.toLp 2 (fun q => M q.1 q.2)
      have hnorm : ∀ M : Op d q Λ, hsNorm M = ‖toE M‖ := fun M => by
        have hsq : (hsNorm M) ^ 2 = ‖toE M‖ ^ 2 := by
          rw [hsNorm_sq_eq_sum_21, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        have h := congr_arg Real.sqrt hsq
        rwa [Real.sqrt_sq (hsNorm_nonneg_21 _), Real.sqrt_sq (norm_nonneg _)] at h
      rw [LinearMap.sub_apply, hnorm, hnorm, hnorm]
      have heq : toE (ckgBLin D hx u p.1 p.2 Y - ckgBLin DR hx u p.1 p.2 Y) =
          toE (ckgBLin D hx u p.1 p.2 Y) - toE (ckgBLin DR hx u p.1 p.2 Y) := by ext ⟨i, j⟩; rfl
      rw [heq]; exact norm_sub_le _ _
    have h1 := (hsNorm_superOp_le_51 (ckgBLin D hx u p.1 p.2) Y).trans
      (mul_le_mul_of_nonneg_right (hpt_any D hD p) (hsNorm_nonneg_21 Y))
    have h2 := (hsNorm_superOp_le_51 (ckgBLin DR hx u p.1 p.2) Y).trans
      (mul_le_mul_of_nonneg_right (hpt_any DR hDR p) (hsNorm_nonneg_21 Y))
    linarith only [htri, h1, h2]
  -- Continuity of `p ↦ superOpHSNorm (ckgBLin H ...)` and `p ↦ superOpHSNorm (ckgBLin D - ckgBLin DR)`!
  have hcont_LR_op : ∀ (H : Op d q Λ) (_hH : H.IsHermitian),
      Continuous (fun p : ℝ × ℝ =>
        alphaConj H (Complex.I * (p.1 : ℂ)) (adFunc H (fun ω => ckgFilter ckgFilterConst ω p.2) (onSitePauli hx u))) ∧
      Continuous (fun p : ℝ × ℝ =>
        alphaConj H (Complex.I * (p.1 : ℂ) + (1 / 2 : ℂ))
          (adFunc H (fun ω => ckgFilter ckgFilterConst ω p.2) (onSitePauli hx u))) := fun H hH => by
    let U : Op d q Λ := hH.eigenvectorUnitary
    let ev := hH.eigenvalues
    let B : Op d q Λ := Uᴴ * onSitePauli hx u * U
    have hU2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
    have hcont_ad : ∀ (shift : ℂ), Continuous (fun p : ℝ × ℝ =>
        alphaConj H (Complex.I * (p.1 : ℂ) + shift)
          (adFunc H (fun ω => ckgFilter ckgFilterConst ω p.2) (onSitePauli hx u))) := fun shift => by
      have hrep : (fun p : ℝ × ℝ =>
          alphaConj H (Complex.I * (p.1 : ℂ) + shift)
            (adFunc H (fun ω => ckgFilter ckgFilterConst ω p.2) (onSitePauli hx u))) =
          fun p => ∑ a, ∑ b,
            (Complex.exp ((Complex.I * (p.1 : ℂ) + shift) * ((ev a - ev b : ℝ) : ℂ)) *
              (ckgFilter ckgFilterConst (ev a - ev b) p.2 : ℂ) * B a b) •
              (Matrix.of fun r c => U r a * Uᴴ b c) := by
        funext p
        rw [alphaConj_spectral hH]
        have had : adFunc H (fun ω => ckgFilter ckgFilterConst ω p.2) (onSitePauli hx u) =
            U * Matrix.of (fun a b => (ckgFilter ckgFilterConst (ev a - ev b) p.2 : ℂ) * B a b) * Uᴴ := by
          simp [adFunc, hH, U, ev, B]
        have hconj : Uᴴ * adFunc H (fun ω => ckgFilter ckgFilterConst ω p.2) (onSitePauli hx u) * U =
            Matrix.of (fun a b => (ckgFilter ckgFilterConst (ev a - ev b) p.2 : ℂ) * B a b) := by
          rw [had]
          let M₀ : Op d q Λ := Matrix.of (fun a b => (ckgFilter ckgFilterConst (ev a - ev b) p.2 : ℂ) * B a b)
          calc Uᴴ * (U * M₀ * Uᴴ) * U = (Uᴴ * U) * M₀ * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
            _ = M₀ := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
        change U * Matrix.of (fun a b => Complex.exp ((Complex.I * (p.1 : ℂ) + shift) * ((ev a - ev b : ℝ) : ℂ)) *
          (Uᴴ * adFunc H (fun ω => ckgFilter ckgFilterConst ω p.2) (onSitePauli hx u) * U) a b) * Uᴴ = _
        rw [hconj]
        ext r c
        let M : Op d q Λ := Matrix.of (fun a b =>
          Complex.exp ((Complex.I * (p.1 : ℂ) + shift) * ((ev a - ev b : ℝ) : ℂ)) *
          ((ckgFilter ckgFilterConst (ev a - ev b) p.2 : ℂ) * B a b))
        change (U * M * Uᴴ) r c = _
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
          dsimp only [M, Matrix.of_apply]; ring
      rw [hrep]
      refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
      have hsc : Continuous (fun p : ℝ × ℝ =>
          Complex.exp ((Complex.I * (p.1 : ℂ) + shift) * ((ev a - ev b : ℝ) : ℂ)) *
            (ckgFilter ckgFilterConst (ev a - ev b) p.2 : ℂ) * B a b) := by
        have h1 : Continuous (fun p : ℝ × ℝ => Complex.exp ((Complex.I * (p.1 : ℂ) + shift) * ((ev a - ev b : ℝ) : ℂ))) :=
          Complex.continuous_exp.comp (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).add
            continuous_const).mul continuous_const)
        have h2 : Continuous (fun p : ℝ × ℝ => (ckgFilter ckgFilterConst (ev a - ev b) p.2 : ℂ)) := by
          unfold ckgFilter
          exact Complex.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp (by fun_prop)))
        exact (h1.mul h2).mul continuous_const
      exact hsc.smul continuous_const
    exact ⟨by simpa only [add_zero] using hcont_ad 0, hcont_ad (1 / 2 : ℂ)⟩
  have hcont_superOp_lr : ∀ (L R : ℝ × ℝ → Op d q Λ), Continuous L → Continuous R →
      Continuous (fun p : ℝ × ℝ => superOpHSNorm
        ({ toFun := fun Y => L p * Y - Y * R p
           map_add' := fun a b => by ext i j; simp [Matrix.mul_add, Matrix.add_mul]; ring
           map_smul' := fun c a => by ext i j; simp; ring } : SuperOp d q Λ)) := by
    intro L R hL hR
    rw [continuous_iff_continuousAt]
    intro p₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hL_at := Metric.continuousAt_iff.mp (hL.continuousAt (x := p₀)) (ε / 2) (by positivity)
    have hR_at := Metric.continuousAt_iff.mp (hR.continuousAt (x := p₀)) (ε / 2) (by positivity)
    rcases hL_at with ⟨δ₁, hδ₁, hLδ⟩
    rcases hR_at with ⟨δ₂, hδ₂, hRδ⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp => ?_⟩
    rw [Real.dist_eq]
    have hdiff : ∀ p₁ p₂ : ℝ × ℝ,
        superOpHSNorm
            ({ toFun := fun Y => L p₁ * Y - Y * R p₁
               map_add' := fun a b => by ext i j; simp [Matrix.mul_add, Matrix.add_mul]; ring
               map_smul' := fun c a => by ext i j; simp; ring } : SuperOp d q Λ) -
          superOpHSNorm
            ({ toFun := fun Y => L p₂ * Y - Y * R p₂
               map_add' := fun a b => by ext i j; simp [Matrix.mul_add, Matrix.add_mul]; ring
               map_smul' := fun c a => by ext i j; simp; ring } : SuperOp d q Λ) ≤
          opNorm (L p₁ - L p₂) + opNorm (R p₁ - R p₂) := fun p₁ p₂ => by
      let Φ₁ : SuperOp d q Λ :=
        { toFun := fun Y => L p₁ * Y - Y * R p₁
          map_add' := fun a b => by ext i j; simp [Matrix.mul_add, Matrix.add_mul]; ring
          map_smul' := fun c a => by ext i j; simp; ring }
      let Φ₂ : SuperOp d q Λ :=
        { toFun := fun Y => L p₂ * Y - Y * R p₂
          map_add' := fun a b => by ext i j; simp [Matrix.mul_add, Matrix.add_mul]; ring
          map_smul' := fun c a => by ext i j; simp; ring }
      have h1 : superOpHSNorm Φ₁ ≤ superOpHSNorm Φ₂ + (opNorm (L p₁ - L p₂) + opNorm (R p₁ - R p₂)) := by
        refine superOpHSNorm_le_of_bound_51 ?_ fun Y => ?_
        · have hΦ₂_nn : 0 ≤ superOpHSNorm Φ₂ := by
            have h := hsNorm_superOp_le_51 Φ₂ (bellState (d := d) (q := q) Λ)
            rw [hsNorm_bellState_51 Λ, mul_one] at h; exact (hsNorm_nonneg_21 _).trans h
          have h1' : 0 ≤ opNorm (L p₁ - L p₂) := norm_nonneg _
          have h2' : 0 ≤ opNorm (R p₁ - R p₂) := norm_nonneg _
          linarith only [hΦ₂_nn, h1', h2']
        · have hsplit : Φ₁ Y = Φ₂ Y + ((L p₁ - L p₂) * Y - Y * (R p₁ - R p₂)) := by
            dsimp only [Φ₁, Φ₂, LinearMap.coe_mk, AddHom.coe_mk]
            simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
          let toE : Op d q Λ → EuclideanSpace ℂ (Config d q Λ × Config d q Λ) :=
            fun M => WithLp.toLp 2 (fun q => M q.1 q.2)
          have hnorm : ∀ M : Op d q Λ, hsNorm M = ‖toE M‖ := fun M => by
            have hsq : (hsNorm M) ^ 2 = ‖toE M‖ ^ 2 := by
              rw [hsNorm_sq_eq_sum_21, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
            have h := congr_arg Real.sqrt hsq
            rwa [Real.sqrt_sq (hsNorm_nonneg_21 _), Real.sqrt_sq (norm_nonneg _)] at h
          have htri1 : hsNorm (Φ₁ Y) ≤ hsNorm (Φ₂ Y) + hsNorm ((L p₁ - L p₂) * Y - Y * (R p₁ - R p₂)) := by
            rw [hsplit, hnorm, hnorm, hnorm]
            have heq : toE (Φ₂ Y + ((L p₁ - L p₂) * Y - Y * (R p₁ - R p₂))) =
                toE (Φ₂ Y) + toE ((L p₁ - L p₂) * Y - Y * (R p₁ - R p₂)) := by ext ⟨i, j⟩; rfl
            rw [heq]; exact norm_add_le _ _
          have htri2 : hsNorm ((L p₁ - L p₂) * Y - Y * (R p₁ - R p₂)) ≤
              (opNorm (L p₁ - L p₂) + opNorm (R p₁ - R p₂)) * hsNorm Y := by
            have hsub : hsNorm ((L p₁ - L p₂) * Y - Y * (R p₁ - R p₂)) ≤
                hsNorm ((L p₁ - L p₂) * Y) + hsNorm (Y * (R p₁ - R p₂)) := by
              rw [hnorm, hnorm, hnorm]
              have heq : toE ((L p₁ - L p₂) * Y - Y * (R p₁ - R p₂)) =
                  toE ((L p₁ - L p₂) * Y) - toE (Y * (R p₁ - R p₂)) := by ext ⟨i, j⟩; rfl
              rw [heq]; exact norm_sub_le _ _
            have ha := hsNorm_mul_le_opNorm_mul_hsNorm_21 (L p₁ - L p₂) Y
            have hb := hsNorm_mul_le_hsNorm_mul_opNorm_21 Y (R p₁ - R p₂)
            linarith only [hsub, ha, hb]
          have h2 := hsNorm_superOp_le_51 Φ₂ Y
          linarith only [htri1, htri2, h2]
      linarith only [h1]
    have hL_lt : opNorm (L p - L p₀) < ε / 2 := by
      have h := hLδ (lt_of_lt_of_le hp (min_le_left _ _))
      rwa [dist_eq_norm] at h
    have hR_lt : opNorm (R p - R p₀) < ε / 2 := by
      have h := hRδ (lt_of_lt_of_le hp (min_le_right _ _))
      rwa [dist_eq_norm] at h
    have hL_sym : opNorm (L p₀ - L p) = opNorm (L p - L p₀) := by
      unfold opNorm; exact norm_sub_rev _ _
    have hR_sym : opNorm (R p₀ - R p) = opNorm (R p - R p₀) := by
      unfold opNorm; exact norm_sub_rev _ _
    rw [abs_lt]
    exact ⟨by linarith only [hdiff p₀ p, hL_sym, hR_sym, hL_lt, hR_lt],
      by linarith only [hdiff p p₀, hL_lt, hR_lt]⟩
  -- Build the 2D majorant `g_tot(p) = (cosh(2π p.1))⁻¹ * (exp(-(p.2+1)^2/2) + exp(-p.2^2/2))`!
  have hprod_int : Integrable (fun p : ℝ × ℝ =>
      (Real.cosh (2 * Real.pi * p.1))⁻¹ * (Real.exp (-(p.2 + 1) ^ 2 / 2) + Real.exp (-p.2 ^ 2 / 2))) :=
    hsech_int.mul_prod (hgauss_z1.add hgauss_z2)
  have hprod_val : ∫ p : ℝ × ℝ,
      (Real.cosh (2 * Real.pi * p.1))⁻¹ * (Real.exp (-(p.2 + 1) ^ 2 / 2) + Real.exp (-p.2 ^ 2 / 2)) ≤
      (2 / Real.pi) * (2 * Real.sqrt (2 * Real.pi)) := by
    rw [Measure.volume_eq_prod,
      MeasureTheory.integral_prod_mul (f := fun v : ℝ => (Real.cosh (2 * Real.pi * v))⁻¹)
        (g := fun z : ℝ => Real.exp (-(z + 1) ^ 2 / 2) + Real.exp (-z ^ 2 / 2)),
      hz_int_val]
    exact mul_le_mul_of_nonneg_right hsech_tot (by positivity)
  have hgamma_sq : ∀ z : ℝ, ckgGamma z * (1 + Real.exp (z / 2 + 1 / 4)) ^ 2 ≤
      2 * (Real.exp (-(z + 1) ^ 2 / 2) + Real.exp (-z ^ 2 / 2)) := fun z => by
    unfold ckgGamma
    have hsq : (1 + Real.exp (z / 2 + 1 / 4)) ^ 2 ≤ 2 * (1 + Real.exp (z + 1 / 2)) := by
      have h1 : (1 - Real.exp (z / 2 + 1 / 4)) ^ 2 ≥ 0 := sq_nonneg _
      have h2 : Real.exp (z / 2 + 1 / 4) ^ 2 = Real.exp (z + 1 / 2) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      nlinarith only [h1, h2]
    have hmul := mul_le_mul_of_nonneg_left hsq (Real.exp_pos (-(z + 1) ^ 2 / 2)).le
    have hexp_cancel : Real.exp (-(z + 1) ^ 2 / 2) * Real.exp (z + 1 / 2) = Real.exp (-z ^ 2 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith only [hmul, hexp_cancel]
  have hcont_DR : Continuous (fun p : ℝ × ℝ => superOpHSNorm (ckgBLin DR hx u p.1 p.2)) :=
    hcont_superOp_lr _ _ (hcont_LR_op DR hDR).1 (hcont_LR_op DR hDR).2
  have hcont_diff : Continuous (fun p : ℝ × ℝ => superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DR hx u p.1 p.2)) := by
    let Ld (p : ℝ × ℝ) : Op d q Λ :=
      alphaConj D (Complex.I * (p.1 : ℂ)) (adFunc D (fun ω => ckgFilter ckgFilterConst ω p.2) (onSitePauli hx u)) -
      alphaConj DR (Complex.I * (p.1 : ℂ)) (adFunc DR (fun ω => ckgFilter ckgFilterConst ω p.2) (onSitePauli hx u))
    let Rd (p : ℝ × ℝ) : Op d q Λ :=
      alphaConj D (Complex.I * (p.1 : ℂ) + (1 / 2 : ℂ)) (adFunc D (fun ω => ckgFilter ckgFilterConst ω p.2) (onSitePauli hx u)) -
      alphaConj DR (Complex.I * (p.1 : ℂ) + (1 / 2 : ℂ)) (adFunc DR (fun ω => ckgFilter ckgFilterConst ω p.2) (onSitePauli hx u))
    have heq : (fun p : ℝ × ℝ => superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DR hx u p.1 p.2)) =
        fun p => superOpHSNorm
          ({ toFun := fun Y => Ld p * Y - Y * Rd p,
             map_add' := fun a b => by ext i j; simp [Matrix.mul_add, Matrix.add_mul]; ring,
             map_smul' := fun c a => by ext i j; simp; ring } : SuperOp d q Λ) := funext fun p => by
      congr 1; ext Y i j; simp [Ld, Rd, ckgBLin, ckgBCoupling, Matrix.sub_mul, Matrix.mul_sub]; ring
    rw [heq]
    exact hcont_superOp_lr Ld Rd ((hcont_LR_op D hD).1.sub (hcont_LR_op DR hDR).1)
      ((hcont_LR_op D hD).2.sub (hcont_LR_op DR hDR).2)
  have hmu_cont : Continuous ckgMuDensity := by
    unfold ckgMuDensity ckgGamma
    exact (Real.continuous_exp.comp (by fun_prop)).mul
      ((Real.continuous_cosh.comp (by fun_prop)).inv₀ fun p => (Real.cosh_pos _).ne')
  have hmu_nn : ∀ p : ℝ × ℝ, 0 ≤ ckgMuDensity p := fun p => by
    unfold ckgMuDensity ckgGamma; exact mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (Real.cosh_pos _).le)
  have hsup_nn : ∀ Φ : SuperOp d q Λ, 0 ≤ superOpHSNorm Φ := fun Φ => by
    have h := hsNorm_superOp_le_51 Φ (bellState (d := d) (q := q) Λ)
    rw [hsNorm_bellState_51 Λ, mul_one] at h
    exact (hsNorm_nonneg_21 _).trans h
  have hint_DR : Integrable (fun p : ℝ × ℝ => ckgMuDensity p * (superOpHSNorm (ckgBLin DR hx u p.1 p.2)) ^ 2) := by
    refine (hprod_int.const_mul (2 * ckgFilterConst ^ 2)).mono'
      (hmu_cont.mul (hcont_DR.pow 2)).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hmu_nn p) (sq_nonneg _))]
    have hsq := pow_le_pow_left₀ (hsup_nn _) (hpt_any DR hDR p) 2
    rw [mul_pow] at hsq
    unfold ckgMuDensity
    have h1 := mul_le_mul_of_nonneg_left hsq (hmu_nn p)
    have h2 := hgamma_sq p.2
    have hcosh_nn : 0 ≤ (Real.cosh (2 * Real.pi * p.1))⁻¹ := inv_nonneg.mpr (Real.cosh_pos _).le
    have hckg2_nn : 0 ≤ ckgFilterConst ^ 2 := sq_nonneg _
    calc ckgGamma p.2 * (Real.cosh (2 * Real.pi * p.1))⁻¹ * (superOpHSNorm (ckgBLin DR hx u p.1 p.2)) ^ 2
        ≤ ckgGamma p.2 * (Real.cosh (2 * Real.pi * p.1))⁻¹ * (ckgFilterConst ^ 2 * (1 + Real.exp (p.2 / 2 + 1 / 4)) ^ 2) := h1
      _ = ckgFilterConst ^ 2 * (Real.cosh (2 * Real.pi * p.1))⁻¹ * (ckgGamma p.2 * (1 + Real.exp (p.2 / 2 + 1 / 4)) ^ 2) := by ring
      _ ≤ ckgFilterConst ^ 2 * (Real.cosh (2 * Real.pi * p.1))⁻¹ * (2 * (Real.exp (-(p.2 + 1) ^ 2 / 2) + Real.exp (-p.2 ^ 2 / 2))) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hckg2_nn hcosh_nn)
      _ = 2 * ckgFilterConst ^ 2 * ((Real.cosh (2 * Real.pi * p.1))⁻¹ * (Real.exp (-(p.2 + 1) ^ 2 / 2) + Real.exp (-p.2 ^ 2 / 2))) := by ring
  have hint_diff : Integrable (fun p : ℝ × ℝ =>
      ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DR hx u p.1 p.2)) ^ 2) := by
    refine (hprod_int.const_mul (8 * ckgFilterConst ^ 2)).mono'
      (hmu_cont.mul (hcont_diff.pow 2)).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hmu_nn p) (sq_nonneg _))]
    have hnn_sup : 0 ≤ superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DR hx u p.1 p.2) := hsup_nn _
    have hsq := pow_le_pow_left₀ hnn_sup (hdiff_all p) 2
    rw [mul_pow, mul_pow] at hsq
    unfold ckgMuDensity
    have h1 := mul_le_mul_of_nonneg_left hsq (hmu_nn p)
    have h2 := hgamma_sq p.2
    have hcosh_nn : 0 ≤ (Real.cosh (2 * Real.pi * p.1))⁻¹ := inv_nonneg.mpr (Real.cosh_pos _).le
    calc ckgGamma p.2 * (Real.cosh (2 * Real.pi * p.1))⁻¹ *
          (superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DR hx u p.1 p.2)) ^ 2
        ≤ ckgGamma p.2 * (Real.cosh (2 * Real.pi * p.1))⁻¹ *
          (2 ^ 2 * ckgFilterConst ^ 2 * (1 + Real.exp (p.2 / 2 + 1 / 4)) ^ 2) := h1
      _ = 4 * ckgFilterConst ^ 2 * (Real.cosh (2 * Real.pi * p.1))⁻¹ *
          (ckgGamma p.2 * (1 + Real.exp (p.2 / 2 + 1 / 4)) ^ 2) := by ring
      _ ≤ 4 * ckgFilterConst ^ 2 * (Real.cosh (2 * Real.pi * p.1))⁻¹ *
          (2 * (Real.exp (-(p.2 + 1) ^ 2 / 2) + Real.exp (-p.2 ^ 2 / 2))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 8 * ckgFilterConst ^ 2 * ((Real.cosh (2 * Real.pi * p.1))⁻¹ *
          (Real.exp (-(p.2 + 1) ^ 2 / 2) + Real.exp (-p.2 ^ 2 / 2))) := by ring
  -- Integral bound 1: `∫ ckgMuDensity * (superOpHSNorm B_DR)^2 ≤ C_ckg`
  have hbd_DR : ∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin DR hx u p.1 p.2)) ^ 2 ≤ C_ckg := by
    have hmono := MeasureTheory.integral_mono hint_DR (hprod_int.const_mul (2 * ckgFilterConst ^ 2)) fun p => by
      have hnn_sup : 0 ≤ superOpHSNorm (ckgBLin DR hx u p.1 p.2) := hsup_nn _
      have hsq := pow_le_pow_left₀ hnn_sup (hpt_any DR hDR p) 2
      rw [mul_pow] at hsq
      unfold ckgMuDensity
      have h1 := mul_le_mul_of_nonneg_left hsq (hmu_nn p)
      have h2 := hgamma_sq p.2
      calc ckgGamma p.2 * (Real.cosh (2 * Real.pi * p.1))⁻¹ * (superOpHSNorm (ckgBLin DR hx u p.1 p.2)) ^ 2
          ≤ ckgGamma p.2 * (Real.cosh (2 * Real.pi * p.1))⁻¹ * (ckgFilterConst ^ 2 * (1 + Real.exp (p.2 / 2 + 1 / 4)) ^ 2) := h1
        _ = ckgFilterConst ^ 2 * (Real.cosh (2 * Real.pi * p.1))⁻¹ * (ckgGamma p.2 * (1 + Real.exp (p.2 / 2 + 1 / 4)) ^ 2) := by ring
        _ ≤ ckgFilterConst ^ 2 * (Real.cosh (2 * Real.pi * p.1))⁻¹ * (2 * (Real.exp (-(p.2 + 1) ^ 2 / 2) + Real.exp (-p.2 ^ 2 / 2))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2 * ckgFilterConst ^ 2 * ((Real.cosh (2 * Real.pi * p.1))⁻¹ * (Real.exp (-(p.2 + 1) ^ 2 / 2) + Real.exp (-p.2 ^ 2 / 2))) := by ring
    rw [MeasureTheory.integral_const_mul] at hmono
    refine hmono.trans ((mul_le_mul_of_nonneg_left hprod_val (by positivity)).trans ?_)
    dsimp only [C_ckg]
    have hA : 0 ≤ (4 * C_jump_cut ^ 2 + 16 * ckgFilterConst ^ 2) * (2 * Real.sqrt (2 * Real.pi)) * (2 / Real.pi) := by
      positivity
    linarith only [hA]
  -- Integral bound 2: `∫ ckgMuDensity * (superOpHSNorm (B_D - B_DR))^2 ≤ C_ckg * exp(-c_cut1 * R)`
  have hbd_diff : ∫ p : ℝ × ℝ, ckgMuDensity p *
      (superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DR hx u p.1 p.2)) ^ 2 ≤
      C_ckg * Real.exp (-c_cut1 * (R : ℝ)) := by
    let V : ℝ := c_v * (R : ℝ)
    let g_in (p : ℝ × ℝ) : ℝ :=
      (2 * C_jump_cut ^ 2 * Real.exp (-2 * c_cut1 * (R : ℝ))) *
        ((Real.cosh (2 * Real.pi * p.1))⁻¹ * (Real.exp (-(p.2 + 1) ^ 2 / 2) + Real.exp (-p.2 ^ 2 / 2)))
    let g_out (p : ℝ × ℝ) : ℝ :=
      (8 * ckgFilterConst ^ 2) *
        (Set.indicator { v : ℝ | V < |v| } (fun t => (Real.cosh (2 * Real.pi * t))⁻¹) p.1 *
          (Real.exp (-(p.2 + 1) ^ 2 / 2) + Real.exp (-p.2 ^ 2 / 2)))
    have hg_in_int : Integrable g_in := hprod_int.const_mul _
    have hmeasV : MeasurableSet { v : ℝ | V < |v| } :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have hg_out_int : Integrable g_out :=
      ((hsech_int.indicator hmeasV).mul_prod (hgauss_z1.add hgauss_z2)).const_mul _
    have hpt_split : ∀ p : ℝ × ℝ,
        ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DR hx u p.1 p.2)) ^ 2 ≤
        g_in p + g_out p := fun p => by
      have hnn_sup : 0 ≤ superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DR hx u p.1 p.2) := hsup_nn _
      by_cases hv : |p.1| ≤ V
      · have hsq := pow_le_pow_left₀ hnn_sup (hdiff_in p hv) 2
        rw [mul_pow, mul_pow, ← Real.exp_nat_mul] at hsq
        have hring : ((2 : ℕ) : ℝ) * (-c_cut1 * (R : ℝ)) = -2 * c_cut1 * (R : ℝ) := by push_cast; ring
        rw [hring] at hsq
        have h1 := mul_le_mul_of_nonneg_left hsq (hmu_nn p)
        have h2 := hgamma_sq p.2
        have hle_in : ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DR hx u p.1 p.2)) ^ 2 ≤ g_in p := by
          unfold ckgMuDensity; dsimp only [g_in]
          calc ckgGamma p.2 * (Real.cosh (2 * Real.pi * p.1))⁻¹ *
                (superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DR hx u p.1 p.2)) ^ 2
              ≤ ckgGamma p.2 * (Real.cosh (2 * Real.pi * p.1))⁻¹ *
                (C_jump_cut ^ 2 * (1 + Real.exp (p.2 / 2 + 1 / 4)) ^ 2 * Real.exp (-2 * c_cut1 * (R : ℝ))) := h1
            _ = C_jump_cut ^ 2 * Real.exp (-2 * c_cut1 * (R : ℝ)) * (Real.cosh (2 * Real.pi * p.1))⁻¹ *
                (ckgGamma p.2 * (1 + Real.exp (p.2 / 2 + 1 / 4)) ^ 2) := by ring
            _ ≤ C_jump_cut ^ 2 * Real.exp (-2 * c_cut1 * (R : ℝ)) * (Real.cosh (2 * Real.pi * p.1))⁻¹ *
                (2 * (Real.exp (-(p.2 + 1) ^ 2 / 2) + Real.exp (-p.2 ^ 2 / 2))) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = _ := by ring
        have hgout_nn : 0 ≤ g_out p := by
          dsimp only [g_out]
          exact mul_nonneg (by positivity)
            (mul_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) p.1) (by positivity))
        linarith only [hle_in, hgout_nn]
      · push Not at hv
        have hsq := pow_le_pow_left₀ hnn_sup (hdiff_all p) 2
        rw [mul_pow, mul_pow] at hsq
        have h1 := mul_le_mul_of_nonneg_left hsq (hmu_nn p)
        have h2 := hgamma_sq p.2
        have hle_out : ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DR hx u p.1 p.2)) ^ 2 ≤ g_out p := by
          unfold ckgMuDensity; dsimp only [g_out]
          have hv_mem : p.1 ∈ { v : ℝ | V < |v| } := hv
          rw [Set.indicator_of_mem hv_mem]
          calc ckgGamma p.2 * (Real.cosh (2 * Real.pi * p.1))⁻¹ *
                (superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DR hx u p.1 p.2)) ^ 2
              ≤ ckgGamma p.2 * (Real.cosh (2 * Real.pi * p.1))⁻¹ *
                (2 ^ 2 * ckgFilterConst ^ 2 * (1 + Real.exp (p.2 / 2 + 1 / 4)) ^ 2) := h1
            _ = 4 * ckgFilterConst ^ 2 * (Real.cosh (2 * Real.pi * p.1))⁻¹ *
                (ckgGamma p.2 * (1 + Real.exp (p.2 / 2 + 1 / 4)) ^ 2) := by ring
            _ ≤ 4 * ckgFilterConst ^ 2 * (Real.cosh (2 * Real.pi * p.1))⁻¹ *
                (2 * (Real.exp (-(p.2 + 1) ^ 2 / 2) + Real.exp (-p.2 ^ 2 / 2))) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = _ := by ring
        have hgin_nn : 0 ≤ g_in p := by dsimp only [g_in]; positivity
        linarith only [hle_out, hgin_nn]
    have hmono : ∫ p : ℝ × ℝ, ckgMuDensity p *
          (superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DR hx u p.1 p.2)) ^ 2 ≤
        ∫ p : ℝ × ℝ, (g_in p + g_out p) :=
      MeasureTheory.integral_mono hint_diff (hg_in_int.add hg_out_int) hpt_split
    rw [MeasureTheory.integral_add hg_in_int hg_out_int] at hmono
    have hin_val : ∫ p : ℝ × ℝ, g_in p ≤
        (2 * C_jump_cut ^ 2 * (2 / Real.pi) * (2 * Real.sqrt (2 * Real.pi))) * Real.exp (-c_cut1 * (R : ℝ)) := by
      dsimp only [g_in]
      rw [MeasureTheory.integral_const_mul]
      have h1 := mul_le_mul_of_nonneg_left hprod_val (by positivity : 0 ≤ 2 * C_jump_cut ^ 2 * Real.exp (-2 * c_cut1 * (R : ℝ)))
      have hexp2 : Real.exp (-2 * c_cut1 * (R : ℝ)) ≤ Real.exp (-c_cut1 * (R : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith only [hc_cut1_pos, show (0 : ℝ) ≤ (R : ℝ) by positivity])
      calc _ ≤ 2 * C_jump_cut ^ 2 * Real.exp (-2 * c_cut1 * (R : ℝ)) * ((2 / Real.pi) * (2 * Real.sqrt (2 * Real.pi))) := h1
        _ = (2 * C_jump_cut ^ 2 * (2 / Real.pi) * (2 * Real.sqrt (2 * Real.pi))) * Real.exp (-2 * c_cut1 * (R : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hexp2 (by positivity)
    have hout_val : ∫ p : ℝ × ℝ, g_out p ≤
        (8 * ckgFilterConst ^ 2 * (2 / Real.pi) * (2 * Real.sqrt (2 * Real.pi))) * Real.exp (-c_cut1 * (R : ℝ)) := by
      dsimp only [g_out]
      rw [MeasureTheory.integral_const_mul, Measure.volume_eq_prod,
        MeasureTheory.integral_prod_mul (f := Set.indicator { v : ℝ | V < |v| } (fun t => (Real.cosh (2 * Real.pi * t))⁻¹))
          (g := fun z : ℝ => Real.exp (-(z + 1) ^ 2 / 2) + Real.exp (-z ^ 2 / 2)),
        hz_int_val]
      have ht := hsech_tail V (by positivity)
      have hc_pi : c_cut1 ≤ 2 * Real.pi * c_v := le_trans (min_le_right _ _) (min_le_right _ _)
      have hexp_v : Real.exp (-2 * Real.pi * V) ≤ Real.exp (-c_cut1 * (R : ℝ)) :=
        Real.exp_le_exp.mpr (by dsimp only [V]; nlinarith only [hc_pi, show (0 : ℝ) ≤ (R : ℝ) by positivity])
      calc 8 * ckgFilterConst ^ 2 * ((∫ v : ℝ, Set.indicator { v : ℝ | V < |v| } (fun t => (Real.cosh (2 * Real.pi * t))⁻¹) v) *
              (2 * Real.sqrt (2 * Real.pi)))
          ≤ 8 * ckgFilterConst ^ 2 * (((2 / Real.pi) * Real.exp (-2 * Real.pi * V)) * (2 * Real.sqrt (2 * Real.pi))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (by positivity)) (by positivity)
        _ = (8 * ckgFilterConst ^ 2 * (2 / Real.pi) * (2 * Real.sqrt (2 * Real.pi))) * Real.exp (-2 * Real.pi * V) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hexp_v (by positivity)
    refine hmono.trans ((add_le_add hin_val hout_val).trans ?_)
    have hcoeff : 2 * C_jump_cut ^ 2 * (2 / Real.pi) * (2 * Real.sqrt (2 * Real.pi)) +
        8 * ckgFilterConst ^ 2 * (2 / Real.pi) * (2 * Real.sqrt (2 * Real.pi)) ≤ C_ckg := by
      dsimp only [C_ckg]
      have hpos : 0 ≤ (2 * ckgFilterConst ^ 2 + 2 * C_jump_cut ^ 2 + 8 * ckgFilterConst ^ 2) *
          (2 * Real.sqrt (2 * Real.pi)) * (2 / Real.pi) := by positivity
      linarith only [hpos]
    calc _ = (2 * C_jump_cut ^ 2 * (2 / Real.pi) * (2 * Real.sqrt (2 * Real.pi)) +
              8 * ckgFilterConst ^ 2 * (2 / Real.pi) * (2 * Real.sqrt (2 * Real.pi))) *
              Real.exp (-c_cut1 * (R : ℝ)) := by ring
      _ ≤ C_ckg * Real.exp (-c_cut1 * (R : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
  exact ⟨fun p => ⟨hpt_any D hD p, hpt_any DR hDR p⟩, hbd_DR, hbd_diff, hint_DR, hint_diff⟩

end CKGBallCutPure

/-! ### Section 4: Product-frame local-vacuum algebra and CKG Dirichlet bound on `B = ball Λ i b` -/

section LocalVacuumEnergy

/-- `embedOp hS` is an algebra homomorphism preserving `matExp`, `alphaConj`, and `adFunc`! -/
private lemma embedOp_one_51 {d q : ℕ} {Λ S : Finset (Site d)} (hS : S ⊆ Λ) :
    embedOp hS (1 : Op d q S) = (1 : Op d q Λ) := by
  ext a b
  simp only [embedOp, Matrix.of_apply, Matrix.one_apply]
  by_cases h1 : ∀ i : Λ, i.1 ∉ S → a i = b i
  · rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn)]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : (fun x : S => a ⟨x.1, hS x.2⟩) ≠ (fun x : S => b ⟨x.1, hS x.2⟩) := fun h => by
        apply hab; funext i
        by_cases hi : i.1 ∈ S
        · exact congr_fun h ⟨i.1, hi⟩
        · exact h1 i hi
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne), ite_eq_right_iff.mpr (fun h => absurd h hab)]
  · have hab : a ≠ b := fun h => h1 fun i _ => h ▸ rfl
    rw [ite_eq_right_iff.mpr (fun h => absurd h h1), ite_eq_right_iff.mpr (fun h => absurd h hab)]

private lemma embedOp_pow_51 {d q : ℕ} {Λ S : Finset (Site d)} (hS : S ⊆ Λ)
    (A : Op d q S) (k : ℕ) : embedOp hS (A ^ k) = (embedOp hS A) ^ k := by
  induction k with
  | zero => simp [embedOp_one_51]
  | succ k ih => rw [pow_succ, pow_succ, ← embedOp_mul_21, ih]

private lemma embedOp_cfc_51 {d q : ℕ} {Λ S : Finset (Site d)} (hS : S ⊆ Λ)
    {A : Op d q S} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f (embedOp hS A) = embedOp hS (cfc f A) := by
  have hAe : (embedOp hS A).IsHermitian := embedOp_isHermitian_51 hS hA
  let E_set : Finset ℝ := (Finset.univ.image hA.eigenvalues) ∪ (Finset.univ.image hAe.eigenvalues)
  let P : Polynomial ℝ := Lagrange.interpolate E_set id f
  have hP : ∀ x ∈ E_set, Polynomial.eval x P = f x := fun x hx =>
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) hx
  have h_aeval : ∀ {m : Type} [Fintype m] [DecidableEq m] {M : Matrix m m ℂ} (hM : M.IsHermitian),
      (∀ i, hM.eigenvalues i ∈ E_set) → cfc f M = Polynomial.aeval M (P.map (algebraMap ℝ ℂ)) := by
    intro m _ _ M hM hmem
    let U : Matrix m m ℂ := hM.eigenvectorUnitary
    have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.property
    have hU2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hM.eigenvectorUnitary.property
    have hspec : M = U * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * Uᴴ := by
      simpa [U, Function.comp_def, Matrix.star_eq_conjTranspose] using hM.spectral_theorem
    have hpow : ∀ k : ℕ, M ^ k = U * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ) ^ k) * Uᴴ := by
      intro k; induction k with
      | zero => simp [hU1]
      | succ k ih =>
        rw [pow_succ, ih]; conv_lhs => arg 2; rw [hspec]
        let Dk : Matrix m m ℂ := Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ) ^ k)
        let D1 : Matrix m m ℂ := Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ))
        change (U * Dk * Uᴴ) * (U * D1 * Uᴴ) = _
        calc (U * Dk * Uᴴ) * (U * D1 * Uᴴ) = U * (Dk * (Uᴴ * U) * D1) * Uᴴ := by simp only [Matrix.mul_assoc]
          _ = U * (Dk * D1) * Uᴴ := by rw [hU2, Matrix.mul_one]
          _ = U * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ) ^ (k + 1)) * Uᴴ := by
              dsimp only [Dk, D1]; rw [Matrix.diagonal_mul_diagonal]; rfl
    have haeval : ∀ Q : Polynomial ℝ, Polynomial.aeval M (Q.map (algebraMap ℝ ℂ)) =
        U * Matrix.diagonal (fun i => ((Polynomial.eval (hM.eigenvalues i) Q : ℝ) : ℂ)) * Uᴴ := fun Q => by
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
    rw [cfc_eq_spectral_poly hM, haeval P]
    congr 1; congr 1; ext i j; simp only [Matrix.diagonal, Matrix.of_apply]
    split_ifs with hij
    · subst hij; exact congr_arg Complex.ofReal (hP _ (hmem i)).symm
    · rfl
  let embAlg : Op d q S →ₐ[ℂ] Op d q Λ :=
    { toFun := embedOp hS
      map_one' := embedOp_one_51 hS
      map_mul' := fun A B => (embedOp_mul_21 hS A B).symm
      map_zero' := by ext a b; simp [embedOp]
      map_add' := fun A B => by ext a b; simp only [embedOp, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← embedOp_one_51 hS]
        ext a b; simp only [embedOp, Matrix.of_apply, Matrix.smul_apply]
        split_ifs <;> simp }
  rw [h_aeval hAe (fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
    h_aeval hA (fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
  exact Polynomial.aeval_algHom_apply embAlg A (P.map (algebraMap ℝ ℂ))

private lemma embedOp_matExp_smul_51 {d q : ℕ} {Λ S : Finset (Site d)} (hS : S ⊆ Λ)
    {A : Op d q S} (hA : A.IsHermitian) (z : ℂ) :
    matExp (z • embedOp hS A) = embedOp hS (matExp (z • A)) := by
  -- Use `matExp (z • A) = cfc (fun t => Real.exp (z.re * t) * Real.cos (z.im * t)) A + I • cfc (fun t => Real.exp (z.re * t) * Real.sin (z.im * t)) A`!
  have hAe : (embedOp hS A).IsHermitian := embedOp_isHermitian_51 hS hA
  have hdecomp : ∀ {m : Type} [Fintype m] [DecidableEq m] {M : Matrix m m ℂ} (hM : M.IsHermitian),
      matExp (z • M) =
        cfc (fun t : ℝ => Real.exp (z.re * t) * Real.cos (z.im * t)) M +
        Complex.I • cfc (fun t : ℝ => Real.exp (z.re * t) * Real.sin (z.im * t)) M := by
    intro m _ _ M hM
    rw [matExp_smul_spectral hM z, cfc_eq_spectral_poly hM, cfc_eq_spectral_poly hM,
      ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 1; congr 1; ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal, Matrix.of_apply, smul_eq_mul]
    split_ifs with hij
    · subst hij
      have hre : (z * (hM.eigenvalues i : ℂ)).re = z.re * hM.eigenvalues i := by simp
      have him : (z * (hM.eigenvalues i : ℂ)).im = z.im * hM.eigenvalues i := by simp
      rw [Complex.exp_eq_exp_re_mul_sin_add_cos, hre, him]; push_cast; ring
    · simp
  rw [hdecomp hAe, hdecomp hA, embedOp_cfc_51 hS hA, embedOp_cfc_51 hS hA]
  ext a b; simp only [embedOp, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- `ckgBLin DR hx u v z` is supported on `ball Λ x R` (`SuperOpSupportedIn (ball Λ x R)`). -/
lemma ckgBLin_ball_supported {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    (Λ : Finset (Site d)) {x : Site d} (hx : x ∈ Λ) (u : Fin (4 ^ q)) (R : ℕ) (v z : ℝ) :
    let DR := embedOp (Finset.filter_subset _ _) (inducedHam I (ball Λ x R))
    SuperOpSupportedIn (ball Λ x R) (Finset.filter_subset _ _) (ckgBLin DR hx u v z) := by
  intro DR
  have hBall : ball Λ x R ⊆ Λ := Finset.filter_subset _ _
  have hx_ball : x ∈ ball Λ x R := Finset.mem_filter.mpr ⟨hx, by simp [l1Dist]⟩
  let D₀ : Op d q (ball Λ x R) := inducedHam I (ball Λ x R)
  have hD₀ : D₀.IsHermitian := inducedHam_isHermitian_21 I (ball Λ x R)
  have hDR : DR.IsHermitian := embedOp_isHermitian_51 hBall hD₀
  have hu_emb : onSitePauli hx u = embedOp hBall (onSitePauli hx_ball u) := by
    ext a b; simp only [onSitePauli, embedOp, Matrix.of_apply]
    by_cases hBall_eq : ∀ i : Λ, i.1 ∉ ball Λ x R → a i = b i
    · rw [ite_eq_left_iff.mpr (fun hn => absurd hBall_eq hn)]
      by_cases hx_in : ∀ i : ball Λ x R, i.1 ≠ x → a ⟨i.1, hBall i.2⟩ = b ⟨i.1, hBall i.2⟩
      · have hx_all : ∀ i : Λ, i.1 ≠ x → a i = b i := fun i hi => by
          by_cases hib : i.1 ∈ ball Λ x R
          · exact hx_in ⟨i.1, hib⟩ hi
          · exact hBall_eq i hib
        rw [ite_eq_left_iff.mpr (fun hn => absurd hx_all hn),
          ite_eq_left_iff.mpr (fun hn => absurd hx_in hn)]
      · have hnot_all : ¬ (∀ i : Λ, i.1 ≠ x → a i = b i) := fun h =>
          hx_in fun i hi => h ⟨i.1, hBall i.2⟩ hi
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnot_all),
          ite_eq_right_iff.mpr (fun h => absurd h hx_in)]
    · have hnot_all : ¬ (∀ i : Λ, i.1 ≠ x → a i = b i) := fun h =>
        hBall_eq fun i hi => h i fun heq => hi (heq ▸ hx_ball)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hnot_all),
        ite_eq_right_iff.mpr (fun h => absurd h hBall_eq)]
  have halpha_emb : ∀ (w : ℂ) (M₀ : Op d q (ball Λ x R)),
      alphaConj DR w (embedOp hBall M₀) = embedOp hBall (alphaConj D₀ w M₀) := fun w M₀ => by
    unfold alphaConj
    dsimp only [DR]
    change matExp (w • embedOp hBall D₀) * embedOp hBall M₀ * matExp (-w • embedOp hBall D₀) = _
    rw [embedOp_matExp_smul_51 hBall hD₀ w, embedOp_matExp_smul_51 hBall hD₀ (-w),
      embedOp_mul_21, embedOp_mul_21]
  have hJz_emb : adFunc DR (fun ω => ckgFilter ckgFilterConst ω z) (onSitePauli hx u) =
      embedOp hBall (adFunc D₀ (fun ω => ckgFilter ckgFilterConst ω z) (onSitePauli hx_ball u)) := by
    rw [adFunc_ckgFilter_eq_integral hDR ckgFilterConst z, adFunc_ckgFilter_eq_integral hD₀ ckgFilterConst z,
      hu_emb]
    let embCLM : Op d q (ball Λ x R) →L[ℝ] Op d q Λ :=
      LinearMap.toContinuousLinearMap
        { toFun := embedOp hBall
          map_add' := fun A B => by ext a b; simp only [embedOp, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
          map_smul' := fun r A => by
            simp only [RingHom.id_apply]; ext a b
            simp only [embedOp, Matrix.of_apply, Matrix.smul_apply]; split_ifs <;> simp }
    have hint : Integrable (fun t : ℝ => (Complex.exp (-(t : ℂ) ^ 2 - Complex.I * (z : ℂ) * (t : ℂ))) •
        alphaConj D₀ (Complex.I * (t : ℂ)) (onSitePauli hx_ball u)) := by
      have hcont : Continuous (fun t : ℝ => (Complex.exp (-(t : ℂ) ^ 2 - Complex.I * (z : ℂ) * (t : ℂ))) •
          alphaConj D₀ (Complex.I * (t : ℂ)) (onSitePauli hx_ball u)) := by
        have hE1 : Continuous (fun s : ℝ => matExp ((Complex.I * (s : ℂ)) • D₀)) :=
          continuous_iff_continuousAt.mpr fun s => (hasDerivAt_matExp_imag_51 hD₀ s).continuousAt
        have hE2 : Continuous (fun s : ℝ => matExp ((-(Complex.I * (s : ℂ))) • D₀)) := by
          have hneg : (-D₀).IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hD₀.eq]
          have hfun : (fun s : ℝ => matExp ((-(Complex.I * (s : ℂ))) • D₀)) =
              fun s : ℝ => matExp ((Complex.I * (s : ℂ)) • (-D₀)) := funext fun s => by
            congr 1; simp [smul_neg, neg_smul]
          rw [hfun]
          exact continuous_iff_continuousAt.mpr fun s => (hasDerivAt_matExp_imag_51 hneg s).continuousAt
        exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.pow 2).neg.sub
          (continuous_const.mul Complex.continuous_ofReal))).smul ((hE1.mul continuous_const).mul hE2)
      refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul (opNorm (onSitePauli hx_ball u))).mono'
        hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
      rw [norm_smul, Complex.norm_exp]
      have hre : (-(t : ℂ) ^ 2 - Complex.I * (z : ℂ) * (t : ℂ)).re = -t ^ 2 := by
        simp [sq, Complex.sub_re, Complex.neg_re, Complex.mul_re]
      rw [hre, show ‖alphaConj D₀ (Complex.I * (t : ℂ)) (onSitePauli hx_ball u)‖ = opNorm (onSitePauli hx_ball u)
        from opNorm_alphaConj_imag hD₀ t _]
      simp [mul_comm]
    have hcomm := embCLM.integral_comp_comm hint
    have hsmul : ∀ (c : ℂ) (M₀ : Op d q (ball Λ x R)), embedOp hBall (c • M₀) = c • embedOp hBall M₀ :=
      fun c M₀ => by ext a b; simp only [embedOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp
    have h1 : embedOp hBall
        ((((ckgFilterConst / Real.sqrt Real.pi : ℝ) : ℂ)) •
          ∫ t : ℝ, (Complex.exp (-(t : ℂ) ^ 2 - Complex.I * (z : ℂ) * (t : ℂ))) •
            alphaConj D₀ (Complex.I * (t : ℂ)) (onSitePauli hx_ball u)) =
        (((ckgFilterConst / Real.sqrt Real.pi : ℝ) : ℂ)) •
          embCLM (∫ t : ℝ, (Complex.exp (-(t : ℂ) ^ 2 - Complex.I * (z : ℂ) * (t : ℂ))) •
            alphaConj D₀ (Complex.I * (t : ℂ)) (onSitePauli hx_ball u)) :=
      hsmul _ _
    rw [h1]; congr 1
    rw [← hcomm]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [embCLM, Function.comp_def, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    rw [hsmul, halpha_emb]
  refine ⟨ckgBLin D₀ hx_ball u v z, fun A B => ?_⟩
  unfold ckgBLin ckgBCoupling
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [hJz_emb, halpha_emb, halpha_emb]
  let L₀ : Op d q (ball Λ x R) :=
    alphaConj D₀ (Complex.I * (v : ℂ)) (adFunc D₀ (fun ω => ckgFilter ckgFilterConst ω z) (onSitePauli hx_ball u))
  let R₀ : Op d q (ball Λ x R) :=
    alphaConj D₀ (Complex.I * (v : ℂ) + (1 / 2 : ℂ))
      (adFunc D₀ (fun ω => ckgFilter ckgFilterConst ω z) (onSitePauli hx_ball u))
  change embedOp hBall L₀ * (embedOp hBall A * embedOp Finset.sdiff_subset B) -
      (embedOp hBall A * embedOp Finset.sdiff_subset B) * embedOp hBall R₀ =
    embedOp hBall (L₀ * A - A * R₀) * embedOp Finset.sdiff_subset B
  have hdisj : Disjoint (ball Λ x R) (Λ \ ball Λ x R) := disjoint_sdiff_self_right
  have hcomm_R := embedOp_comm_of_disjoint_21 hBall Finset.sdiff_subset hdisj R₀ B
  calc embedOp hBall L₀ * (embedOp hBall A * embedOp Finset.sdiff_subset B) -
        (embedOp hBall A * embedOp Finset.sdiff_subset B) * embedOp hBall R₀
      = (embedOp hBall L₀ * embedOp hBall A) * embedOp Finset.sdiff_subset B -
        embedOp hBall A * (embedOp Finset.sdiff_subset B * embedOp hBall R₀) := by simp only [Matrix.mul_assoc]
    _ = (embedOp hBall L₀ * embedOp hBall A) * embedOp Finset.sdiff_subset B -
        (embedOp hBall A * embedOp hBall R₀) * embedOp Finset.sdiff_subset B := by
        rw [← hcomm_R, ← Matrix.mul_assoc]
    _ = (embedOp hBall (L₀ * A) - embedOp hBall (A * R₀)) * embedOp Finset.sdiff_subset B := by
        rw [embedOp_mul_21, embedOp_mul_21, ← Matrix.sub_mul]
    _ = _ := by rw [embedOp_sub_21]

/-- Tensor-product Hilbert–Schmidt norm identity `hsNorm (embedOp hT A * embedOp sdiff B) = hsNorm A * hsNorm B`. -/
lemma hsNorm_embedOp_mul_sdiff {d q : ℕ} {Λ T : Finset (Site d)} (hT : T ⊆ Λ)
    (A : Op d q T) (B : Op d q (Λ \ T)) :
    hsNorm (embedOp hT A * embedOp Finset.sdiff_subset B) = hsNorm A * hsNorm B := by
  -- Bijection `Config d q Λ ≃ Config d q T × Config d q (Λ \ T)` via restriction and `mergeConfig`!
  let splitCfg : Config d q Λ ≃ Config d q T × Config d q (Λ \ T) :=
    { toFun := fun c => (fun i => c ⟨i.1, hT i.2⟩, fun j => c ⟨j.1, Finset.sdiff_subset j.2⟩)
      invFun := fun p => fun i =>
        if hi : i.1 ∈ T then p.1 ⟨i.1, hi⟩
        else p.2 ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩
      left_inv := fun c => by ext i; dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨a, b⟩ => by
        ext i
        · simp [i.2]
        · have hnot : i.1 ∉ T := (Finset.mem_sdiff.mp i.2).2
          simp [hnot] }
  have hentry : ∀ (c₁ c₂ : Config d q Λ),
      (embedOp hT A * embedOp Finset.sdiff_subset B) c₁ c₂ =
        A (splitCfg c₁).1 (splitCfg c₂).1 * B (splitCfg c₁).2 (splitCfg c₂).2 := fun c₁ c₂ => by
    rw [Matrix.mul_apply]
    let mid : Config d q Λ := splitCfg.symm ((splitCfg c₂).1, (splitCfg c₁).2)
    rw [Finset.sum_eq_single mid]
    · have h1 : ∀ i : Λ, i.1 ∉ T → c₁ i = mid i := fun i hi => by
        simp [mid, splitCfg, hi]
      have h2 : ∀ i : Λ, i.1 ∉ Λ \ T → mid i = c₂ i := fun i hi => by
        have hiT : i.1 ∈ T := by
          by_contra hnot; exact hi (Finset.mem_sdiff.mpr ⟨i.2, hnot⟩)
        simp [mid, splitCfg, hiT]
      simp only [embedOp, Matrix.of_apply]
      rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn), ite_eq_left_iff.mpr (fun hn => absurd h2 hn)]
      congr 1
      · congr 1; ext i; simp [mid, splitCfg, i.2]
      · congr 1; ext i; have hn : i.1 ∉ T := (Finset.mem_sdiff.mp i.2).2; simp [mid, splitCfg, hn]
    · intro k _ hkne
      by_cases h1 : ∀ i : Λ, i.1 ∉ T → c₁ i = k i
      · by_cases h2 : ∀ i : Λ, i.1 ∉ Λ \ T → k i = c₂ i
        · exfalso; apply hkne; ext i
          by_cases hi : i.1 ∈ T
          · have hnot : i.1 ∉ Λ \ T := fun h => (Finset.mem_sdiff.mp h).2 hi
            simp [mid, splitCfg, hi, h2 i hnot]
          · simp [mid, splitCfg, hi, (h1 i hi).symm]
        · simp only [embedOp, Matrix.of_apply, ite_eq_right_iff.mpr (fun h => absurd h h2), mul_zero]
      · simp only [embedOp, Matrix.of_apply, ite_eq_right_iff.mpr (fun h => absurd h h1), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsq : (hsNorm (embedOp hT A * embedOp Finset.sdiff_subset B)) ^ 2 = (hsNorm A * hsNorm B) ^ 2 := by
    rw [hsNorm_sq_eq_sum_21, mul_pow, hsNorm_sq_eq_sum_21, hsNorm_sq_eq_sum_21]
    simp_rw [hentry, norm_mul, mul_pow]
    rw [← Equiv.sum_comp splitCfg.symm]
    simp_rw [← Equiv.sum_comp splitCfg.symm, Equiv.apply_symm_apply]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    calc ∑ a₁ : Config d q T, ∑ b₁ : Config d q (Λ \ T), ∑ a₂ : Config d q T, ∑ b₂ : Config d q (Λ \ T),
            ‖A a₁ a₂‖ ^ 2 * ‖B b₁ b₂‖ ^ 2
        = ∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂, ‖A a₁ a₂‖ ^ 2 * ‖B b₁ b₂‖ ^ 2 :=
            Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
      _ = (∑ a₁, ∑ a₂, ‖A a₁ a₂‖ ^ 2) * (∑ b₁, ∑ b₂, ‖B b₁ b₂‖ ^ 2) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have h := congr_arg Real.sqrt hsq
  rwa [Real.sqrt_sq (hsNorm_nonneg_21 _),
    Real.sqrt_sq (mul_nonneg (hsNorm_nonneg_21 _) (hsNorm_nonneg_21 _))] at h

/-- Exact tensor-norm annihilation identity: if `SuperOpSupportedIn T hT Ψ` and `T ⊆ S ⊆ Λ`,
then on any `S`-twirled operator `M = twirlOp S Y`, `hsNorm (Ψ M) = hsNorm (Ψ (bellState Λ)) * hsNorm M`. -/
lemma hsNorm_supported_on_twirled {d q : ℕ} {Λ T S : Finset (Site d)}
    (hT : T ⊆ Λ) (hTS : T ⊆ S) {Ψ : SuperOp d q Λ} (hΨ : SuperOpSupportedIn T hT Ψ)
    (Y : Op d q Λ) :
    hsNorm (Ψ (twirlOp S Y)) = hsNorm (Ψ (bellState Λ)) * hsNorm (twirlOp S Y) := by
  rcases hΨ with ⟨Ψ₀, hΨ₀⟩
  -- `twirlOp S Y` is supported on `Λ \ S ⊆ Λ \ T`, so `twirlOp S Y = embedOp hT 1 * embedOp sdiff M_ext`!
  have hSdiff : Λ \ S ⊆ Λ \ T := Finset.sdiff_subset_sdiff Finset.Subset.rfl hTS
  let M_ext : Op d q (Λ \ T) :=
    ((2 : ℂ) ^ (q * (Λ ∩ S).card))⁻¹ • embedOp hSdiff (partialTrace (X := Λ \ S) Y)
  have htw_eq : twirlOp S Y = embedOp hT (1 : Op d q T) * embedOp Finset.sdiff_subset M_ext := by
    rw [embedOp_one_51, Matrix.one_mul]
    dsimp only [twirlOp, M_ext]
    have hsmul : ∀ (c : ℂ) (M₀ : Op d q (Λ \ T)), embedOp Finset.sdiff_subset (c • M₀) =
        c • embedOp Finset.sdiff_subset M₀ := fun c M₀ => by
      ext a b; simp only [embedOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp
    rw [hsmul, embedOp_trans_21 hSdiff Finset.sdiff_subset]
  have hbell_eq : bellState Λ = ((Real.sqrt ((2 : ℝ) ^ (q * Λ.card)))⁻¹ : ℂ) •
      (embedOp hT (1 : Op d q T) * embedOp Finset.sdiff_subset (1 : Op d q (Λ \ T))) := by
    rw [embedOp_one_51, embedOp_one_51, Matrix.one_mul]; rfl
  have hΨ_tw : Ψ (twirlOp S Y) = embedOp hT (Ψ₀ 1) * embedOp Finset.sdiff_subset M_ext := by
    rw [htw_eq, hΨ₀ 1 M_ext]
  have hΨ_bell : Ψ (bellState Λ) = ((Real.sqrt ((2 : ℝ) ^ (q * Λ.card)))⁻¹ : ℂ) •
      (embedOp hT (Ψ₀ 1) * embedOp Finset.sdiff_subset (1 : Op d q (Λ \ T))) := by
    rw [hbell_eq, map_smul, hΨ₀ 1 1]
  have hhs_one : ∀ (U : Finset (Site d)), hsNorm (1 : Op d q U) = Real.sqrt ((2 : ℝ) ^ (q * U.card)) := fun U => by
    have hsq : (hsNorm (1 : Op d q U)) ^ 2 = (2 : ℝ) ^ (q * U.card) := by
      rw [hsNorm_sq_eq_sum_21]
      have hrow : ∀ a : Config d q U, ∑ b : Config d q U, ‖(1 : Op d q U) a b‖ ^ 2 = 1 := fun a => by
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [Ne.symm hba]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      simp [Config, Fintype.card_pi, Fintype.card_fin, pow_mul]
    have h := congr_arg Real.sqrt hsq
    rwa [Real.sqrt_sq (hsNorm_nonneg_21 _)] at h
  have hhs_smul : ∀ (c : ℝ) (M : Op d q Λ), 0 ≤ c → hsNorm ((c : ℂ) • M) = c * hsNorm M := fun c M hc => by
    have hsq : (hsNorm ((c : ℂ) • M)) ^ 2 = (c * hsNorm M) ^ 2 := by
      rw [hsNorm_sq_eq_sum_21, mul_pow, hsNorm_sq_eq_sum_21, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by
        simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, mul_pow]
    have h := congr_arg Real.sqrt hsq
    rwa [Real.sqrt_sq (hsNorm_nonneg_21 _), Real.sqrt_sq (mul_nonneg hc (hsNorm_nonneg_21 _))] at h
  rw [hΨ_tw, hΨ_bell, hsNorm_smul_51, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),
    hsNorm_embedOp_mul_sdiff hT, hsNorm_embedOp_mul_sdiff hT, htw_eq, hsNorm_embedOp_mul_sdiff hT,
    hhs_one T, hhs_one (Λ \ T)]
  have hcard_add : T.card + (Λ \ T).card = Λ.card := by
    have := Finset.card_sdiff_add_card_eq_card hT; omega
  have hpow_split : (2 : ℝ) ^ (q * Λ.card) = (2 : ℝ) ^ (q * T.card) * (2 : ℝ) ^ (q * (Λ \ T).card) := by
    rw [← pow_add, ← mul_add, hcard_add]
  have hsqrt_split : Real.sqrt ((2 : ℝ) ^ (q * Λ.card)) =
      Real.sqrt ((2 : ℝ) ^ (q * T.card)) * Real.sqrt ((2 : ℝ) ^ (q * (Λ \ T).card)) := by
    rw [hpow_split, Real.sqrt_mul (by positivity)]
  rw [hsqrt_split]
  have h1 : Real.sqrt ((2 : ℝ) ^ (q * T.card)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h2 : Real.sqrt ((2 : ℝ) ^ (q * (Λ \ T).card)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [h1, h2]

private lemma twirlOp_idemp_51 {d q : ℕ} {Λ A B : Finset (Site d)}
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
                simp only [pauliWordOp, Matrix.of_apply, Matrix.one_apply, ↓reduceIte,
                  imp_true_iff] at h
                simpa using h
              simp only [wB, hyA, ↓reduceDIte, hab]; exact hp0 _
            rw [hnot, mul_one]
            refine Finset.prod_bij (fun (y : B) (hy : y ∈ Finset.univ.filter (fun y : B => y.1 ∈ A)) =>
                (⟨y.1, (Finset.mem_filter.mp hy).2⟩ : A))
              (fun _ _ => Finset.mem_univ _)
              (fun y₁ _ y₂ _ h => Subtype.ext (congr_arg (Subtype.val : A → Site d) h))
              (fun (z : A) _ => ⟨⟨z.1, hAB z.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩, rfl⟩)
              fun y hy => ?_
            have hyA : y.1 ∈ A := (Finset.mem_filter.mp hy).2
            simp only [wB, hyA, ↓reduceDIte]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hA_eq)]
            push Not at hA_eq
            rcases hA_eq with ⟨y, hyA, hne⟩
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
    Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← pow_mul]
  push_cast
  rw [inv_mul_cancel₀ (by positivity), one_smul]

private lemma twirlOp_insert_51 {d q : ℕ} {Λ : Finset (Site d)}
    (j : Site d) (A : Finset (Site d)) (hj : j ∈ Λ) (hA : A ⊆ Λ) (hjA : j ∉ A) (M : Op d q Λ) :
    twirlOp (insert j A) M = bellProj j (twirlOp A M) ∧
    bellProj j (twirlOp A M) = twirlOp A (bellProj j M) := by
  let JA : Finset (Site d) := insert j A
  have hJA : JA ⊆ Λ := Finset.insert_subset_iff.mpr ⟨hj, hA⟩
  have hj_sub : ({j} : Finset (Site d)) ⊆ Λ := Finset.singleton_subset_iff.mpr hj
  let equivW : (JA → Fin (4 ^ q)) ≃ Fin (4 ^ q) × (A → Fin (4 ^ q)) :=
    { toFun := fun w => (w ⟨j, Finset.mem_insert_self j A⟩, fun y => w ⟨y.1, Finset.mem_insert_of_mem y.2⟩)
      invFun := fun ⟨u, wA⟩ => fun z =>
        if hz : z.1 = j then u else wA ⟨z.1, (Finset.mem_insert.mp z.2).resolve_left hz⟩
      left_inv := fun w => by
        funext z; dsimp only; split_ifs with hz
        · congr 1; exact Subtype.ext hz.symm
        · rfl
      right_inv := fun ⟨u, wA⟩ => by
        refine Prod.ext (by simp) (funext fun y => ?_)
        have hy : y.1 ≠ j := fun h => hjA (h ▸ y.2)
        simp [hy] }
  have hword_fac : ∀ (u : Fin (4 ^ q)) (wA : A → Fin (4 ^ q)),
      pauliWordOp hJA (equivW.symm (u, wA)) =
        pauliWordOp hj_sub (fun _ => u) * pauliWordOp hA wA ∧
      pauliWordOp hj_sub (fun _ => u) * pauliWordOp hA wA =
        pauliWordOp hA wA * pauliWordOp hj_sub (fun _ => u) := by
    intro u wA
    have hcomm_uA : pauliWordOp hj_sub (fun _ => u) * pauliWordOp hA wA =
        pauliWordOp hA wA * pauliWordOp hj_sub (fun _ => u) := by
      rw [pauliWordOp_supported_Bplus hj_sub Finset.Subset.rfl hj_sub,
        pauliWordOp_supported_Bplus hA Finset.Subset.rfl hA]
      exact embedOp_comm_of_disjoint_21 hj_sub hA (Finset.disjoint_singleton_left.mpr hjA) _ _
    refine ⟨?_, hcomm_uA⟩
    have hprod_eq : pauliWordOp hJA (equivW.symm (u, wA)) =
        onSitePauli hj u * pauliWordOp hA wA := by
      ext a b
      rw [Matrix.mul_apply]
      simp only [pauliWordOp, onSitePauli, Matrix.of_apply]
      let mid : Config d q Λ := fun z => if z.1 = j then b z else a z
      rw [Finset.sum_eq_single mid]
      · by_cases hJA_eq : ∀ i : Λ, i.1 ∉ JA → a i = b i
        · have hj_eq : ∀ i : Λ, i.1 ≠ j → a i = mid i := fun i hi => by simp [mid, hi]
          have hA_eq : ∀ i : Λ, i.1 ∉ A → mid i = b i := fun i hi => by
            dsimp only [mid]; split_ifs with hij
            · rfl
            · exact hJA_eq i (by simp [JA, Finset.mem_insert, hij, hi])
          rw [ite_eq_left_iff.mpr (fun hn => absurd hJA_eq hn),
            ite_eq_left_iff.mpr (fun hn => absurd hj_eq hn),
            ite_eq_left_iff.mpr (fun hn => absurd hA_eq hn)]
          have hj_mid : mid ⟨j, hj⟩ = b ⟨j, hj⟩ := by simp [mid]
          rw [hj_mid]
          have hA_mid : ∀ y : A, mid ⟨y.1, hA y.2⟩ = a ⟨y.1, hA y.2⟩ := fun y => by
            have hne : y.1 ≠ j := fun h => hjA (h ▸ y.2)
            simp [mid, hne]
          simp_rw [hA_mid]
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun z : JA => z.1 = j)]
          have h1 : (∏ z ∈ Finset.univ.filter (fun z : JA => z.1 = j),
              pauliQ q (equivW.symm (u, wA) z) (a ⟨z.1, hJA z.2⟩) (b ⟨z.1, hJA z.2⟩)) =
              pauliQ q u (a ⟨j, hj⟩) (b ⟨j, hj⟩) := by
            rw [Finset.prod_eq_single ⟨j, Finset.mem_insert_self j A⟩]
            · simp [equivW]
            · intro z hz hne; exfalso; apply hne; exact Subtype.ext (Finset.mem_filter.mp hz).2
            · intro h; exfalso; exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
          have h2 : (∏ z ∈ Finset.univ.filter (fun z : JA => ¬ z.1 = j),
              pauliQ q (equivW.symm (u, wA) z) (a ⟨z.1, hJA z.2⟩) (b ⟨z.1, hJA z.2⟩)) =
              ∏ y : A, pauliQ q (wA y) (a ⟨y.1, hA y.2⟩) (b ⟨y.1, hA y.2⟩) := by
            refine Finset.prod_bij (fun (z : JA) (hz : z ∈ Finset.univ.filter (fun z : JA => ¬ z.1 = j)) =>
                (⟨z.1, (Finset.mem_insert.mp z.2).resolve_left (Finset.mem_filter.mp hz).2⟩ : A))
              (fun _ _ => Finset.mem_univ _)
              (fun z₁ _ z₂ _ h => Subtype.ext (congr_arg (Subtype.val : A → Site d) h))
              (fun (y : A) _ => ⟨⟨y.1, Finset.mem_insert_of_mem y.2⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hjA (h ▸ y.2)⟩, rfl⟩)
              fun z hz => ?_
            have hne : z.1 ≠ j := (Finset.mem_filter.mp hz).2
            simp [equivW, hne]
          rw [h1, h2]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hJA_eq)]
          push Not at hJA_eq; rcases hJA_eq with ⟨i, hiJA, hab⟩
          have hiA : i.1 ∉ A := fun h => hiJA (Finset.mem_insert_of_mem h)
          have hij : i.1 ≠ j := fun h => hiJA (h ▸ Finset.mem_insert_self j A)
          have hnot : ¬ (∀ k : Λ, k.1 ∉ A → mid k = b k) := fun h => by
            have := h i hiA; simp [mid, hij] at this; exact hab this
          rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), mul_zero]
      · intro k _ hkne
        by_cases h1 : ∀ i : Λ, i.1 ≠ j → a i = k i
        · by_cases h2 : ∀ i : Λ, i.1 ∉ A → k i = b i
          · exfalso; apply hkne; funext i
            dsimp only [mid]; split_ifs with hij
            · exact h2 i (hij ▸ hjA)
            · exact (h1 i hij).symm
          · rw [ite_eq_right_iff.mpr (fun h => absurd h h2), mul_zero]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hon : onSitePauli hj u = pauliWordOp hj_sub (fun _ => u) := by
      ext a b; simp only [onSitePauli, pauliWordOp, Matrix.of_apply]
      have hiff : (∀ i : Λ, i.1 ≠ j → a i = b i) ↔ (∀ i : Λ, i.1 ∉ ({j} : Finset (Site d)) → a i = b i) := by
        simp
      by_cases h : ∀ i : Λ, i.1 ≠ j → a i = b i
      · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn),
          ite_eq_left_iff.mpr (fun hn => absurd (hiff.mp h) hn)]
        simp
      · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h),
          ite_eq_right_iff.mpr (fun h' => absurd (hiff.mpr h') h)]
    rwa [hon] at hprod_eq
  have hcard_ins : JA.card = 1 + A.card := by dsimp only [JA]; rw [Finset.card_insert_of_notMem hjA]; omega
  have huniq : ∀ f : (({j} : Finset (Site d)) → Fin (4 ^ q)) → Op d q Λ,
      (∑ w : (({j} : Finset (Site d)) → Fin (4 ^ q)), f w) = ∑ u : Fin (4 ^ q), f (fun _ => u) := fun f => by
    let e : Fin (4 ^ q) ≃ (({j} : Finset (Site d)) → Fin (4 ^ q)) :=
      { toFun := fun u _ => u
        invFun := fun w => w ⟨j, Finset.mem_singleton_self j⟩
        left_inv := fun _ => rfl
        right_inv := fun w => funext fun ⟨x, hx⟩ => by
          have hx' : x = j := Finset.mem_singleton.mp hx; subst hx'; rfl }
    rw [← e.sum_comp]; rfl
  have h1 : twirlOp JA M = bellProj j (twirlOp A M) := by
    change twirlOp JA M = twirlOp ({j} : Finset (Site d)) (twirlOp A M)
    rw [(twirlOp_eq_avg_pauliWord hJA M).symm, (twirlOp_eq_avg_pauliWord hj_sub (twirlOp A M)).symm,
      (twirlOp_eq_avg_pauliWord hA M).symm]
    rw [← equivW.symm.sum_comp, Fintype.sum_prod_type]
    simp only [Finset.card_singleton, mul_one, hcard_ins, mul_add, pow_add, mul_inv,
      Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, smul_smul]
    rw [huniq]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun wA _ => ?_
    rw [(hword_fac u wA).1]
    congr 1
    calc (pauliWordOp hj_sub (fun _ => u) * pauliWordOp hA wA) * M *
          (pauliWordOp hj_sub (fun _ => u) * pauliWordOp hA wA)
        = (pauliWordOp hj_sub (fun _ => u) * pauliWordOp hA wA) * M *
            (pauliWordOp hA wA * pauliWordOp hj_sub (fun _ => u)) := by rw [(hword_fac u wA).2]
      _ = pauliWordOp hj_sub (fun _ => u) * (pauliWordOp hA wA * M * pauliWordOp hA wA) *
            pauliWordOp hj_sub (fun _ => u) := by simp only [Matrix.mul_assoc]
  have h2 : twirlOp JA M = twirlOp A (bellProj j M) := by
    change twirlOp JA M = twirlOp A (twirlOp ({j} : Finset (Site d)) M)
    rw [(twirlOp_eq_avg_pauliWord hJA M).symm, (twirlOp_eq_avg_pauliWord hA (twirlOp ({j} : Finset (Site d)) M)).symm,
      (twirlOp_eq_avg_pauliWord hj_sub M).symm]
    rw [← equivW.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Finset.card_singleton, mul_one, hcard_ins, mul_add, pow_add, mul_inv,
      Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, smul_smul]
    simp_rw [huniq]
    refine Finset.sum_congr rfl fun wA _ => Finset.sum_congr rfl fun u _ => ?_
    rw [(hword_fac u wA).1, (hword_fac u wA).2]
    rw [mul_comm ((4 : ℂ) ^ q)⁻¹]; congr 1
    calc pauliWordOp hA wA * pauliWordOp hj_sub (fun _ => u) * M *
          (pauliWordOp hA wA * pauliWordOp hj_sub (fun _ => u))
        = pauliWordOp hA wA * pauliWordOp hj_sub (fun _ => u) * M *
            (pauliWordOp hj_sub (fun _ => u) * pauliWordOp hA wA) := by rw [← (hword_fac u wA).2]
      _ = pauliWordOp hA wA * (pauliWordOp hj_sub (fun _ => u) * M * pauliWordOp hj_sub (fun _ => u)) *
            pauliWordOp hA wA := by simp only [Matrix.mul_assoc]
  exact ⟨h1, h1.symm.trans h2⟩

private lemma twirlOp_hsInner_51 {d q : ℕ} {Λ A : Finset (Site d)} (hA : A ⊆ Λ)
    (M₁ M₂ : Op d q Λ) :
    hsInner (twirlOp A M₁) M₂ = hsInner M₁ (twirlOp A M₂) := by
  let S₁ : Op d q Λ := ∑ w : A → Fin (4 ^ q), pauliWordOp hA w * M₁ * pauliWordOp hA w
  let S₂ : Op d q Λ := ∑ w : A → Fin (4 ^ q), pauliWordOp hA w * M₂ * pauliWordOp hA w
  let c : ℂ := ((4 : ℂ) ^ (q * A.card))⁻¹
  have h1 : twirlOp A M₁ = c • S₁ := (twirlOp_eq_avg_pauliWord hA M₁).symm
  have h2 : twirlOp A M₂ = c • S₂ := (twirlOp_eq_avg_pauliWord hA M₂).symm
  have hstar : star c = c := by dsimp only [c]; simp
  rw [h1, h2]
  unfold hsInner
  rw [Matrix.conjTranspose_smul, hstar, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul]
  congr 1
  have hS1 : S₁ᴴ * M₂ = ∑ w : A → Fin (4 ^ q), pauliWordOp hA w * M₁ᴴ * pauliWordOp hA w * M₂ := by
    dsimp only [S₁]; rw [Matrix.conjTranspose_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hU : (pauliWordOp hA w)ᴴ = pauliWordOp hA w := (pauliWordOp_isHermitian hA w).eq
    simp only [Matrix.conjTranspose_mul, hU, Matrix.mul_assoc]
  have hS2 : M₁ᴴ * S₂ = ∑ w : A → Fin (4 ^ q), M₁ᴴ * (pauliWordOp hA w * M₂ * pauliWordOp hA w) := by
    dsimp only [S₂]; rw [Finset.mul_sum]
  rw [hS1, hS2, Matrix.trace_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  calc (pauliWordOp hA w * M₁ᴴ * pauliWordOp hA w * M₂).trace
      = (pauliWordOp hA w * (M₁ᴴ * pauliWordOp hA w * M₂)).trace := by simp only [Matrix.mul_assoc]
    _ = (M₁ᴴ * pauliWordOp hA w * M₂ * pauliWordOp hA w).trace := Matrix.trace_mul_comm _ _
    _ = (M₁ᴴ * (pauliWordOp hA w * M₂ * pauliWordOp hA w)).trace := by simp only [Matrix.mul_assoc]

private lemma twirlOp_contr_51 {d q : ℕ} {Λ A : Finset (Site d)} (hA : A ⊆ Λ) (M : Op d q Λ) :
    hsNorm (twirlOp A M) ≤ hsNorm M := by
  rw [(twirlOp_eq_avg_pauliWord hA M).symm]
  have hcast : ((4 : ℂ) ^ (q * A.card))⁻¹ = ((((4 : ℝ) ^ (q * A.card))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, hsNorm_smul_51, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (hsNorm_sum_le_51 _ _) (by positivity)).trans ?_
  have hterm : ∀ w : A → Fin (4 ^ q), hsNorm (pauliWordOp hA w * M * pauliWordOp hA w) ≤ hsNorm M := fun w => by
    have hunit := pauliWordOp_isUnitary hA w
    have hop : opNorm (pauliWordOp hA w) ≤ 1 := by
      have h1 := opNorm_unitary_mul_21 hunit (1 : Op d q Λ)
      rw [Matrix.mul_one] at h1; rw [h1]
      unfold opNorm; rw [Matrix.l2_opNorm_def]
      exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => by simp
    calc hsNorm (pauliWordOp hA w * M * pauliWordOp hA w)
        ≤ hsNorm (pauliWordOp hA w * M) * opNorm (pauliWordOp hA w) := hsNorm_mul_le_hsNorm_mul_opNorm_21 _ _
      _ ≤ hsNorm (pauliWordOp hA w * M) := mul_le_of_le_one_right (hsNorm_nonneg_21 _) hop
      _ ≤ opNorm (pauliWordOp hA w) * hsNorm M := hsNorm_mul_le_opNorm_mul_hsNorm_21 _ _
      _ ≤ hsNorm M := mul_le_of_le_one_left (hsNorm_nonneg_21 _) hop
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hterm w) (by positivity)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_const, Fintype.card_coe, nsmul_eq_mul]
  rw [← pow_mul]; push_cast
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- Orthogonal Pythagoras bound in the product frame:
`hsNorm (Y - twirlOp S Y)^2 ≤ ∑ j ∈ S, hsNorm (Y - bellProj j Y)^2` for any `S ⊆ Λ`. -/
lemma hsNorm_sub_twirlOp_sq_le {d q : ℕ} {Λ S : Finset (Site d)} (hS : S ⊆ Λ) (Y : Op d q Λ) :
    (hsNorm (Y - twirlOp S Y)) ^ 2 ≤ ∑ j ∈ S, (hsNorm (Y - bellProj j Y)) ^ 2 := by
  induction S using Finset.induction_on with
  | empty =>
    have h0 : twirlOp (∅ : Finset (Site d)) Y = Y := by
      rw [(twirlOp_eq_avg_pauliWord (Finset.empty_subset Λ) Y).symm]
      simp only [Finset.card_empty, mul_zero, pow_zero, inv_one, one_smul]
      rw [Finset.sum_eq_single (fun i : (∅ : Finset (Site d)) => absurd i.2 (Finset.notMem_empty _))]
      · have hone : pauliWordOp (d := d) (q := q) (Finset.empty_subset Λ)
            (fun i : (∅ : Finset (Site d)) => absurd i.2 (Finset.notMem_empty _)) = 1 := by
          ext a b
          by_cases hab : a = b
          · subst hab; simp [pauliWordOp]
          · have hnot : ¬ (∀ (a_1 : Site d) (b_1 : a_1 ∈ Λ), a ⟨a_1, b_1⟩ = b ⟨a_1, b_1⟩) :=
              fun h => hab (funext fun i => h i.1 i.2)
            simp [pauliWordOp, hab, hnot]
        rw [hone, Matrix.one_mul, Matrix.mul_one]
      · intro w _ hne; exfalso; apply hne; ext i; exact absurd i.2 (Finset.notMem_empty _)
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h0, sub_self]; simp [hsNorm]
  | insert j A hjA ih =>
    have hj : j ∈ Λ := hS (Finset.mem_insert_self j A)
    have hA : A ⊆ Λ := (Finset.subset_insert j A).trans hS
    have hj_sub : ({j} : Finset (Site d)) ⊆ Λ := Finset.singleton_subset_iff.mpr hj
    obtain ⟨hins1, _⟩ := twirlOp_insert_51 j A hj hA hjA Y
    have hsplit : Y - twirlOp (insert j A) Y = (Y - bellProj j Y) + bellProj j (Y - twirlOp A Y) := by
      rw [map_sub, hins1]; abel
    have horth : hsInner (Y - bellProj j Y) (bellProj j (Y - twirlOp A Y)) = 0 := by
      change hsInner (Y - twirlOp ({j} : Finset (Site d)) Y) (twirlOp ({j} : Finset (Site d)) (Y - twirlOp A Y)) = 0
      rw [← twirlOp_hsInner_51 hj_sub]
      have hkill : twirlOp ({j} : Finset (Site d)) (Y - twirlOp ({j} : Finset (Site d)) Y) = 0 := by
        change twirlOpLin ({j} : Finset (Site d)) (Y - twirlOp ({j} : Finset (Site d)) Y) = 0
        rw [map_sub]; change twirlOp _ Y - twirlOp _ (twirlOp _ Y) = 0
        rw [twirlOp_idemp_51 hj_sub hj_sub Finset.Subset.rfl, sub_self]
      rw [hkill]; simp [hsInner]
    have hpyth : (hsNorm ((Y - bellProj j Y) + bellProj j (Y - twirlOp A Y))) ^ 2 =
        (hsNorm (Y - bellProj j Y)) ^ 2 + (hsNorm (bellProj j (Y - twirlOp A Y))) ^ 2 := by
      have hsq : ∀ M : Op d q Λ, (hsNorm M) ^ 2 = Complex.re (hsInner M M) := fun M => by
        unfold hsNorm hsInner
        have hnn : 0 ≤ Complex.re (Mᴴ * M).trace := by
          have htr : Complex.re (Mᴴ * M).trace = ∑ a, ∑ b, ‖M a b‖ ^ 2 := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Complex.re_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
          rw [htr]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        exact Real.sq_sqrt hnn
      rw [hsq, hsq, hsq]
      unfold hsInner
      rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
        Complex.add_re, Complex.add_re, Complex.add_re]
      have h0a : ((Y - bellProj j Y)ᴴ * bellProj j (Y - twirlOp A Y)).trace = 0 := horth
      have h0b : ((bellProj j (Y - twirlOp A Y))ᴴ * (Y - bellProj j Y)).trace = 0 := by
        have h := congr_arg star h0a
        rw [star_zero, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose] at h
        exact h
      rw [h0a, h0b]; simp
    rw [hsplit, hpyth, Finset.sum_insert hjA]
    have hcontr : (hsNorm (bellProj j (Y - twirlOp A Y))) ^ 2 ≤ (hsNorm (Y - twirlOp A Y)) ^ 2 :=
      pow_le_pow_left₀ (hsNorm_nonneg_21 _) (twirlOp_contr_51 hj_sub _) 2
    linarith only [hcontr, ih hA]

/-- Direct spectral proof that every CKG coupling annihilates the Gibbs purification `gibbsPurif D`. -/
private lemma ckgBCoupling_gibbsPurif_zero_51 {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    {D : Matrix n n ℂ} (hD : D.IsHermitian) (A : Matrix n n ℂ) (v z : ℝ) :
    ckgBCoupling D A v z (gibbsPurif D) = 0 := by
  have hσ_pd : (gibbsState D).PosDef := (gibbsState_posDef_and_log hD).2.1
  have hσ_herm : (gibbsState D).IsHermitian := hσ_pd.isHermitian
  let Z : ℝ := ∑ i : n, Real.exp (-hD.eigenvalues i)
  have hZ_pos : 0 < Z := Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  let U : Matrix n n ℂ := hD.eigenvectorUnitary
  have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hD.eigenvectorUnitary.property
  have hU2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hD.eigenvectorUnitary.property
  have htr_eq : (matExp (-D)).trace = (Z : ℂ) := by
    have h1 := matExp_smul_spectral hD (-1 : ℂ)
    have hsm : (-1 : ℂ) • D = -D := by simp
    rw [hsm] at h1
    rw [h1]
    calc (U * Matrix.diagonal (fun i => Complex.exp ((-1 : ℂ) * (hD.eigenvalues i : ℂ))) * Uᴴ).trace
        = (Uᴴ * (U * Matrix.diagonal (fun i => Complex.exp ((-1 : ℂ) * (hD.eigenvalues i : ℂ))))).trace :=
          Matrix.trace_mul_comm _ _
      _ = ((Uᴴ * U) * Matrix.diagonal (fun i => Complex.exp ((-1 : ℂ) * (hD.eigenvalues i : ℂ)))).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i => Complex.exp ((-1 : ℂ) * (hD.eigenvalues i : ℂ)))).trace := by
          rw [hU2, Matrix.one_mul]
      _ = (Z : ℂ) := by
          simp only [Matrix.trace, Matrix.diag, Matrix.diagonal, Matrix.of_apply, ↓reduceIte,
            Z, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [show (-1 : ℂ) * (hD.eigenvalues i : ℂ) = ((-hD.eigenvalues i : ℝ) : ℂ) by push_cast; ring,
            ← Complex.ofReal_exp]
  let d_eig : n → ℝ := fun i => Z⁻¹ * Real.exp (-hD.eigenvalues i)
  have hσ_diag : gibbsState D = U * Matrix.diagonal (fun i => (d_eig i : ℂ)) * Uᴴ := by
    unfold gibbsState
    have h1 := matExp_smul_spectral hD (-1 : ℂ)
    have hsm : (-1 : ℂ) • D = -D := by simp
    rw [hsm] at h1
    rw [htr_eq, h1, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 1; congr 1; ext i j
    simp only [Matrix.smul_apply, Matrix.diagonal, Matrix.of_apply, smul_eq_mul, d_eig]
    split_ifs with hij
    · subst hij
      rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp]; simp
    · simp
  have hpurif : gibbsPurif D = (((Real.sqrt Z)⁻¹ : ℝ) : ℂ) • matExp ((-(1 / 2 : ℂ)) • D) := by
    let E_set : Finset ℝ := (Finset.univ.image hσ_herm.eigenvalues) ∪ (Finset.univ.image d_eig)
    let P : Polynomial ℝ := Lagrange.interpolate E_set id Real.sqrt
    have hP : ∀ x ∈ E_set, Polynomial.eval x P = Real.sqrt x := fun x hx =>
      Lagrange.eval_interpolate_at_node Real.sqrt (Set.injOn_id _) hx
    have h_aeval_U : ∀ (W : Matrix n n ℂ) (hW1 : W * Wᴴ = 1) (hW2 : Wᴴ * W = 1) (ev : n → ℝ),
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
    have hσ_spec : gibbsState D = (hσ_herm.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => (hσ_herm.eigenvalues i : ℂ)) *
        (hσ_herm.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
      simpa [Function.comp_def, Matrix.star_eq_conjTranspose] using hσ_herm.spectral_theorem
    have hcfc_eq : gibbsPurif D = Polynomial.aeval (gibbsState D) (P.map (algebraMap ℝ ℂ)) := by
      unfold gibbsPurif
      rw [cfc_eq_spectral_poly hσ_herm]
      conv_rhs => rw [hσ_spec]
      rw [h_aeval_U _ (Matrix.mem_unitaryGroup_iff.mp hσ_herm.eigenvectorUnitary.property)
        (Matrix.mem_unitaryGroup_iff'.mp hσ_herm.eigenvectorUnitary.property)]
      congr 1; congr 1; ext i j; simp only [Matrix.diagonal, Matrix.of_apply]
      split_ifs with hij
      · subst hij
        exact congr_arg Complex.ofReal
          (hP _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).symm
      · rfl
    rw [hcfc_eq, hσ_diag, h_aeval_U U hU1 hU2 d_eig, matExp_smul_spectral hD (-(1 / 2 : ℂ)),
      ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 1; congr 1; ext i j
    simp only [Matrix.smul_apply, Matrix.diagonal, Matrix.of_apply, smul_eq_mul]
    split_ifs with hij
    · subst hij
      rw [hP _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
      have hsqrt : Real.sqrt (d_eig i) = (Real.sqrt Z)⁻¹ * Real.exp (-(1 / 2 : ℝ) * hD.eigenvalues i) := by
        dsimp only [d_eig]
        rw [Real.sqrt_mul (inv_nonneg.mpr hZ_pos.le), Real.sqrt_inv]
        congr 1
        rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
        congr 1; ring
      rw [hsqrt, Complex.ofReal_mul, Complex.ofReal_exp]
      congr 2; push_cast; ring
    · simp
  -- Now algebraically: `matExp (-(1/2) • D) * alphaConj D (I*v + 1/2) J = alphaConj D (I*v) J * matExp (-(1/2) • D)`!
  unfold ckgBCoupling
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [hpurif, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
  set Jop : Matrix n n ℂ := adFunc D (fun ω => ckgFilter ckgFilterConst ω z) A
  have hcomm_half : matExp ((-(1 / 2 : ℂ)) • D) * alphaConj D (Complex.I * (v : ℂ) + (1 / 2 : ℂ)) Jop =
      alphaConj D (Complex.I * (v : ℂ)) Jop * matExp ((-(1 / 2 : ℂ)) • D) := by
    have hsplit : alphaConj D (Complex.I * (v : ℂ) + (1 / 2 : ℂ)) Jop =
        alphaConj D ((1 / 2 : ℂ)) (alphaConj D (Complex.I * (v : ℂ)) Jop) := by
      rw [alphaConj_add hD]; congr 1; ring
    rw [hsplit]
    unfold alphaConj
    have hcancel : matExp ((-(1 / 2 : ℂ)) • D) * matExp ((1 / 2 : ℂ) • D) = 1 := by
      rw [matExp_smul_spectral hD (-(1 / 2 : ℂ)), matExp_smul_spectral hD (1 / 2 : ℂ)]
      let Dm : Matrix n n ℂ := Matrix.diagonal (fun i => Complex.exp ((-(1 / 2 : ℂ)) * (hD.eigenvalues i : ℂ)))
      let Dp : Matrix n n ℂ := Matrix.diagonal (fun i => Complex.exp ((1 / 2 : ℂ) * (hD.eigenvalues i : ℂ)))
      change (U * Dm * Uᴴ) * (U * Dp * Uᴴ) = 1
      calc (U * Dm * Uᴴ) * (U * Dp * Uᴴ) = U * (Dm * (Uᴴ * U) * Dp) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (Dm * Dp) * Uᴴ := by rw [hU2, Matrix.mul_one]
        _ = U * (1 : Matrix n n ℂ) * Uᴴ := by
            dsimp only [Dm, Dp]
            rw [Matrix.diagonal_mul_diagonal]; congr 1; congr 1; ext i j
            simp only [Matrix.diagonal, Matrix.of_apply, Matrix.one_apply]
            split_ifs with hij
            · subst hij; rw [← Complex.exp_add]; simp
            · rfl
        _ = 1 := by rw [Matrix.mul_one, hU1]
    calc matExp ((-(1 / 2 : ℂ)) • D) *
          (matExp ((1 / 2 : ℂ) • D) *
            (matExp ((Complex.I * (v : ℂ)) • D) * Jop * matExp ((-(Complex.I * (v : ℂ))) • D)) *
            matExp ((-(1 / 2 : ℂ)) • D))
        = (matExp ((-(1 / 2 : ℂ)) • D) * matExp ((1 / 2 : ℂ) • D)) *
            (matExp ((Complex.I * (v : ℂ)) • D) * Jop * matExp ((-(Complex.I * (v : ℂ))) • D)) *
            matExp ((-(1 / 2 : ℂ)) • D) := by simp only [Matrix.mul_assoc]
      _ = matExp ((Complex.I * (v : ℂ)) • D) * Jop * matExp ((-(Complex.I * (v : ℂ))) • D) *
            matExp ((-(1 / 2 : ℂ)) • D) := by rw [hcancel, Matrix.one_mul]
  rw [hcomm_half, sub_self, smul_zero]

/-- Final local-vacuum CKG Dirichlet energy bound on `B = ball Λ i b` for `A = U (twirlOp (ball Λ i r) (Uinv X))`
when `r ≥ b + 2 * R₁`. -/
lemma ckgDirichletOn_local_vacuum_le {d q r₀ : ℕ} {J : ℝ}
    {C_u c_u θ_u : ℝ} (hCu : 0 < C_u) (_hcu : 0 < c_u) :
    ∃ C_vac c_vac : ℝ, 0 < C_vac ∧ 0 < c_vac ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d))
        {i : Site d} (_hi : i ∈ Λ) (b R₁ r : ℕ), b + 2 * R₁ ≤ r →
        let D := inducedHam I Λ
        ∀ (U Uinv : SuperOp d q Λ), IsFirstTransport D C_u c_u θ_u U Uinv →
          ∀ (Y : Op d q Λ),
            let A := U (twirlOp (ball Λ i r) (Uinv Y))
            ckgDirichletOn (Finset.filter_subset (fun x => l1Dist i x ≤ b) Λ) D A ≤
              C_vac * (((2 * b + 1) ^ d : ℕ) : ℝ) *
                (Real.exp (-c_vac * (R₁ : ℝ)) +
                  (((2 * R₁ + 1) ^ d : ℕ) : ℝ) ^ 2 * Real.exp (-2 * c_u * (R₁ : ℝ) ^ θ_u)) *
                (hsNorm A) ^ 2 := by
  obtain ⟨C_ckg, c_ckg, hC_ckg, hc_ckg, hCKG⟩ := ckgBLin_ball_cut_pure (d := d) (q := q) (r₀ := r₀) (J := J)
  let C_vac : ℝ := 8 * ((4 ^ q : ℕ) : ℝ) * C_ckg * (1 + C_u ^ 2) + 1
  refine ⟨C_vac, c_ckg, by positivity, hc_ckg, ?_⟩
  intro I Λ i _hi b R₁ r hbr D U Uinv hFT Y A
  rcases hFT with ⟨hU_du, hUinv_du, hUUinv, hUinvU, _, _, hU_bell, hFT_loc⟩
  have hU_hs : ∀ M : Op d q Λ, hsNorm (U M) = hsNorm M := fun M => by
    unfold hsNorm; rw [show ((U M)ᴴ * U M).trace = hsInner (U M) (U M) from rfl, hU_du M M]; rfl
  have hUinv_hs : ∀ M : Op d q Λ, hsNorm (Uinv M) = hsNorm M := fun M => by
    unfold hsNorm; rw [show ((Uinv M)ᴴ * Uinv M).trace = hsInner (Uinv M) (Uinv M) from rfl, hUinv_du M M]; rfl
  have hUinvA : Uinv A = twirlOp (ball Λ i r) (Uinv Y) := by
    dsimp only [A]
    exact congr_fun (congr_arg DFunLike.coe hUinvU) (twirlOp (ball Λ i r) (Uinv Y))
  have hUA_eq : U (Uinv A) = A := congr_fun (congr_arg DFunLike.coe hUUinv) A
  have hD : D.IsHermitian := inducedHam_isHermitian_21 I Λ
  -- Bound each site `x ∈ ball Λ i b` and each `u ≠ 0`!
  unfold ckgDirichletOn
  have hsite_le : ∀ x ∈ (ball Λ i b).attach,
      ckgDirichletSite D (Finset.filter_subset _ _ x.2) A ≤
        8 * ((4 ^ q : ℕ) : ℝ) * C_ckg * (1 + C_u ^ 2) *
          (Real.exp (-c_ckg * (R₁ : ℝ)) +
            (((2 * R₁ + 1) ^ d : ℕ) : ℝ) ^ 2 * Real.exp (-2 * c_u * (R₁ : ℝ) ^ θ_u)) *
          (hsNorm A) ^ 2 := by
    intro x _
    have hx : x.1 ∈ Λ := (Finset.mem_filter.mp x.2).1
    have hix : l1Dist i x.1 ≤ b := (Finset.mem_filter.mp x.2).2
    -- Notice `nbhd Λ (ball Λ x.1 R₁) R₁ ⊆ ball Λ i r`!
    have hnbhd_sub : nbhd Λ (ball Λ x.1 R₁) R₁ ⊆ ball Λ i r := fun z hz => by
      simp only [nbhd, Finset.mem_filter] at hz
      rcases hz.2 with ⟨w, hw, hwz⟩
      have hxw : l1Dist x.1 w ≤ R₁ := (Finset.mem_filter.mp hw).2
      have htri1 : l1Dist i z ≤ l1Dist i w + l1Dist w z := by
        unfold l1Dist; rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ => ?_
        simpa [sub_add_sub_cancel] using Int.natAbs_add_le (i k - w k) (w k - z k)
      have htri2 : l1Dist i w ≤ l1Dist i x.1 + l1Dist x.1 w := by
        unfold l1Dist; rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ => ?_
        simpa [sub_add_sub_cancel] using Int.natAbs_add_le (i k - x.1 k) (x.1 k - w k)
      exact Finset.mem_filter.mpr ⟨hz.1, by omega⟩
    unfold ckgDirichletSite
    have hu_le : ∀ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
        ∫ p : ℝ × ℝ, ckgMuDensity p * (hsNorm (ckgB D hx u p.1 p.2 A)) ^ 2 ≤
          8 * C_ckg * (1 + C_u ^ 2) *
            (Real.exp (-c_ckg * (R₁ : ℝ)) +
              (((2 * R₁ + 1) ^ d : ℕ) : ℝ) ^ 2 * Real.exp (-2 * c_u * (R₁ : ℝ) ^ θ_u)) *
            (hsNorm A) ^ 2 := by
      intro u _
      let DR : Op d q Λ := embedOp (Finset.filter_subset _ _) (inducedHam I (ball Λ x.1 R₁))
      obtain ⟨_, hbd_DR, hbd_diff, hint_DR, hint_diff⟩ := hCKG I Λ hx u R₁
      -- Pointwise bound on `hsNorm (ckgB D hx u p.1 p.2 A)` via `IsFirstTransport`!
      have hpt_B : ∀ p : ℝ × ℝ,
          hsNorm (ckgB D hx u p.1 p.2 A) ≤
            2 * (superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DR hx u p.1 p.2) +
              C_u * ((ball Λ x.1 R₁).card : ℝ) * superOpHSNorm (ckgBLin DR hx u p.1 p.2) *
                Real.exp (-c_u * (R₁ : ℝ) ^ θ_u)) * hsNorm A := fun p => by
        let BD : SuperOp d q Λ := ckgBLin D hx u p.1 p.2
        let BR : SuperOp d q Λ := ckgBLin DR hx u p.1 p.2
        have hBR_supp := ckgBLin_ball_supported I Λ hx u R₁ p.1 p.2
        obtain ⟨_, Ψ₂, hΨ₂_supp, hΨ₂_err⟩ := hFT_loc (ball Λ x.1 R₁) (Finset.filter_subset _ _) BR hBR_supp R₁
        -- `hsNorm (BD A) = hsNorm ((Uinv ∘ BD ∘ U) (Uinv A))`
        have hstep1 : hsNorm (BD A) = hsNorm ((Uinv.comp (BD.comp U)) (Uinv A)) := by
          rw [LinearMap.comp_apply, LinearMap.comp_apply, hUA_eq, hUinv_hs]
        -- `BD (gibbsPurif D) = 0`, so `(Uinv ∘ BD ∘ U) (bellState Λ) = 0`!
        have hkill_bell : (Uinv.comp (BD.comp U)) (bellState Λ) = 0 := by
          rw [LinearMap.comp_apply, LinearMap.comp_apply, hU_bell]
          change Uinv (ckgBCoupling D (onSitePauli hx u) p.1 p.2 (gibbsPurif D)) = 0
          rw [ckgBCoupling_gibbsPurif_zero_51 hD (onSitePauli hx u) p.1 p.2, map_zero]
        have hhs_neg : ∀ M : Op d q Λ, hsNorm (-M) = hsNorm M := fun M => by
          unfold hsNorm; simp [Matrix.conjTranspose_neg, neg_mul, mul_neg]
        -- Bound `hsNorm (Ψ₂ (bellState Λ))`!
        have hΨ₂_bell : hsNorm (Ψ₂ (bellState Λ)) ≤
            superOpHSNorm (BD - BR) +
            C_u * ((ball Λ x.1 R₁).card : ℝ) * superOpHSNorm BR * Real.exp (-c_u * (R₁ : ℝ) ^ θ_u) := by
          have hbell_hs : hsNorm (bellState (d := d) (q := q) Λ) = 1 := hsNorm_bellState_51 Λ
          have hsplit_b : Ψ₂ (bellState Λ) =
              -((Uinv.comp (BR.comp U) - Ψ₂) (bellState Λ)) +
              (-Uinv ((BD - BR) (U (bellState Λ)))) := by
            simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
            have h0 : Uinv (BD (U (bellState Λ))) = 0 := hkill_bell
            rw [h0]; abel
          rw [hsplit_b]
          have htri : hsNorm (-((Uinv.comp (BR.comp U) - Ψ₂) (bellState Λ)) +
                -Uinv ((BD - BR) (U (bellState Λ)))) ≤
              hsNorm ((Uinv.comp (BR.comp U) - Ψ₂) (bellState Λ)) +
                hsNorm ((BD - BR) (U (bellState Λ))) :=
            (hsNorm_add_le_51 _ _).trans_eq (by rw [hhs_neg, hhs_neg, hUinv_hs])
          have h1 : hsNorm ((Uinv.comp (BR.comp U) - Ψ₂) (bellState Λ)) ≤
              C_u * ((ball Λ x.1 R₁).card : ℝ) * superOpHSNorm BR * Real.exp (-c_u * (R₁ : ℝ) ^ θ_u) :=
            (hsNorm_superOp_le_51 (Uinv.comp (BR.comp U) - Ψ₂) (bellState Λ)).trans
              (by rw [hbell_hs, mul_one]; exact hΨ₂_err)
          have h2 : hsNorm ((BD - BR) (U (bellState Λ))) ≤ superOpHSNorm (BD - BR) :=
            (hsNorm_superOp_le_51 (BD - BR) (U (bellState Λ))).trans_eq
              (by rw [hU_hs, hbell_hs, mul_one])
          linarith only [htri, h1, h2]
        -- Bound `hsNorm (Ψ₂ (Uinv A))` via exact tensor-norm annihilation!
        have hΨ₂_A : hsNorm (Ψ₂ (Uinv A)) = hsNorm (Ψ₂ (bellState Λ)) * hsNorm A := by
          rw [hUinvA, hsNorm_supported_on_twirled (Finset.filter_subset _ _) hnbhd_sub hΨ₂_supp,
            ← hUinvA, hUinv_hs]
        -- Combine in `hstep1`!
        rw [show ckgB D hx u p.1 p.2 A = BD A from rfl, hstep1]
        have hsplit_A : (Uinv.comp (BD.comp U)) (Uinv A) =
            Uinv ((BD - BR) A) + (Uinv.comp (BR.comp U) - Ψ₂) (Uinv A) + Ψ₂ (Uinv A) := by
          simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub, hUA_eq]; abel
        rw [hsplit_A]
        have htri : hsNorm (Uinv ((BD - BR) A) + (Uinv.comp (BR.comp U) - Ψ₂) (Uinv A) + Ψ₂ (Uinv A)) ≤
            hsNorm ((BD - BR) A) + hsNorm ((Uinv.comp (BR.comp U) - Ψ₂) (Uinv A)) +
              hsNorm (Ψ₂ (bellState Λ)) * hsNorm A :=
          ((hsNorm_add_le_51 _ _).trans (add_le_add (hsNorm_add_le_51 _ _) le_rfl)).trans_eq
            (by rw [hUinv_hs, hΨ₂_A])
        have h1 : hsNorm ((BD - BR) A) ≤ superOpHSNorm (BD - BR) * hsNorm A :=
          hsNorm_superOp_le_51 (BD - BR) A
        have h2 : hsNorm ((Uinv.comp (BR.comp U) - Ψ₂) (Uinv A)) ≤
            C_u * ((ball Λ x.1 R₁).card : ℝ) * superOpHSNorm BR * Real.exp (-c_u * (R₁ : ℝ) ^ θ_u) * hsNorm A :=
          (hsNorm_superOp_le_51 (Uinv.comp (BR.comp U) - Ψ₂) (Uinv A)).trans
            (by rw [hUinv_hs]; exact mul_le_mul_of_nonneg_right hΨ₂_err (hsNorm_nonneg_21 A))
        have h3 := mul_le_mul_of_nonneg_right hΨ₂_bell (hsNorm_nonneg_21 A)
        change hsNorm (Uinv ((BD - BR) A) + (Uinv.comp (BR.comp U) - Ψ₂) (Uinv A) + Ψ₂ (Uinv A)) ≤
          2 * (superOpHSNorm (BD - BR) +
            C_u * ((ball Λ x.1 R₁).card : ℝ) * superOpHSNorm BR * Real.exp (-c_u * (R₁ : ℝ) ^ θ_u)) * hsNorm A
        linarith only [htri, h1, h2, h3]
      -- Square `hpt_B` and integrate over `ℝ × ℝ`!
      have hsq_pt : ∀ p : ℝ × ℝ,
          ckgMuDensity p * (hsNorm (ckgB D hx u p.1 p.2 A)) ^ 2 ≤
            (8 * (hsNorm A) ^ 2) *
              (ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DR hx u p.1 p.2)) ^ 2) +
            (8 * C_u ^ 2 * (((2 * R₁ + 1) ^ d : ℕ) : ℝ) ^ 2 * Real.exp (-2 * c_u * (R₁ : ℝ) ^ θ_u) * (hsNorm A) ^ 2) *
              (ckgMuDensity p * (superOpHSNorm (ckgBLin DR hx u p.1 p.2)) ^ 2) := fun p => by
        have h1 := pow_le_pow_left₀ (hsNorm_nonneg_21 _) (hpt_B p) 2
        have hab : ∀ a b : ℝ, (2 * (a + b)) ^ 2 ≤ 8 * a ^ 2 + 8 * b ^ 2 := fun a b => by
          nlinarith [sq_nonneg (a - b)]
        have h2 := hab (superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DR hx u p.1 p.2))
          (C_u * ((ball Λ x.1 R₁).card : ℝ) * superOpHSNorm (ckgBLin DR hx u p.1 p.2) *
            Real.exp (-c_u * (R₁ : ℝ) ^ θ_u))
        have hcard_ball : ((ball Λ x.1 R₁).card : ℝ) ≤ (((2 * R₁ + 1) ^ d : ℕ) : ℝ) := by
          exact_mod_cast proof_core_lattice_and_coloring.2.2.1 d Λ x.1 R₁
        have hcard_sq : ((ball Λ x.1 R₁).card : ℝ) ^ 2 ≤ (((2 * R₁ + 1) ^ d : ℕ) : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_ball 2
        have hexp2 : Real.exp (-c_u * (R₁ : ℝ) ^ θ_u) ^ 2 = Real.exp (-2 * c_u * (R₁ : ℝ) ^ θ_u) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        have hmu_nn : 0 ≤ ckgMuDensity p := by
          unfold ckgMuDensity ckgGamma; exact mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (Real.cosh_pos _).le)
        rw [mul_pow] at h1
        have h3 : (hsNorm (ckgB D hx u p.1 p.2 A)) ^ 2 ≤
            (8 * (superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DR hx u p.1 p.2)) ^ 2 +
             8 * C_u ^ 2 * (((2 * R₁ + 1) ^ d : ℕ) : ℝ) ^ 2 * Real.exp (-2 * c_u * (R₁ : ℝ) ^ θ_u) *
               (superOpHSNorm (ckgBLin DR hx u p.1 p.2)) ^ 2) * (hsNorm A) ^ 2 := by
          refine h1.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
          refine h2.trans (add_le_add le_rfl ?_)
          rw [mul_pow, mul_pow, mul_pow, hexp2]
          have hnn : 0 ≤ 8 * C_u ^ 2 * (superOpHSNorm (ckgBLin DR hx u p.1 p.2)) ^ 2 *
              Real.exp (-2 * c_u * (R₁ : ℝ) ^ θ_u) := by positivity
          calc 8 * (C_u ^ 2 * ((ball Λ x.1 R₁).card : ℝ) ^ 2 *
                (superOpHSNorm (ckgBLin DR hx u p.1 p.2)) ^ 2 * Real.exp (-2 * c_u * (R₁ : ℝ) ^ θ_u))
              = (8 * C_u ^ 2 * (superOpHSNorm (ckgBLin DR hx u p.1 p.2)) ^ 2 *
                Real.exp (-2 * c_u * (R₁ : ℝ) ^ θ_u)) * ((ball Λ x.1 R₁).card : ℝ) ^ 2 := by ring
            _ ≤ (8 * C_u ^ 2 * (superOpHSNorm (ckgBLin DR hx u p.1 p.2)) ^ 2 *
                Real.exp (-2 * c_u * (R₁ : ℝ) ^ θ_u)) * (((2 * R₁ + 1) ^ d : ℕ) : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_left hcard_sq hnn
            _ = _ := by ring
        have h4 := mul_le_mul_of_nonneg_left h3 hmu_nn
        linarith only [h4]
      have hint_lhs : Integrable (fun p : ℝ × ℝ => ckgMuDensity p * (hsNorm (ckgB D hx u p.1 p.2 A)) ^ 2) :=
        ckgB_integrable_21 I Λ hx u A
      have hmono : ∫ p : ℝ × ℝ, ckgMuDensity p * (hsNorm (ckgB D hx u p.1 p.2 A)) ^ 2 ≤
          ∫ p : ℝ × ℝ, ((8 * (hsNorm A) ^ 2) *
              (ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DR hx u p.1 p.2)) ^ 2) +
            (8 * C_u ^ 2 * (((2 * R₁ + 1) ^ d : ℕ) : ℝ) ^ 2 * Real.exp (-2 * c_u * (R₁ : ℝ) ^ θ_u) * (hsNorm A) ^ 2) *
              (ckgMuDensity p * (superOpHSNorm (ckgBLin DR hx u p.1 p.2)) ^ 2)) :=
        MeasureTheory.integral_mono hint_lhs ((hint_diff.const_mul _).add (hint_DR.const_mul _)) hsq_pt
      rw [MeasureTheory.integral_add (hint_diff.const_mul _) (hint_DR.const_mul _),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
      have h1 := mul_le_mul_of_nonneg_left hbd_diff (by positivity : 0 ≤ 8 * (hsNorm A) ^ 2)
      have h2 := mul_le_mul_of_nonneg_left hbd_DR
        (by positivity : 0 ≤ 8 * C_u ^ 2 * (((2 * R₁ + 1) ^ d : ℕ) : ℝ) ^ 2 *
          Real.exp (-2 * c_u * (R₁ : ℝ) ^ θ_u) * (hsNorm A) ^ 2)
      dsimp only [D, DR] at hmono
      have h3 : 8 * (hsNorm A) ^ 2 * (C_ckg * Real.exp (-c_ckg * (R₁ : ℝ))) +
          8 * C_u ^ 2 * (((2 * R₁ + 1) ^ d : ℕ) : ℝ) ^ 2 * Real.exp (-2 * c_u * (R₁ : ℝ) ^ θ_u) *
            (hsNorm A) ^ 2 * C_ckg ≤
          8 * C_ckg * (1 + C_u ^ 2) *
            (Real.exp (-c_ckg * (R₁ : ℝ)) +
              (((2 * R₁ + 1) ^ d : ℕ) : ℝ) ^ 2 * Real.exp (-2 * c_u * (R₁ : ℝ) ^ θ_u)) *
            (hsNorm A) ^ 2 := by
        have ha : 0 ≤ 8 * C_ckg * C_u ^ 2 * Real.exp (-c_ckg * (R₁ : ℝ)) * (hsNorm A) ^ 2 := by positivity
        have hb : 0 ≤ 8 * C_ckg * (((2 * R₁ + 1) ^ d : ℕ) : ℝ) ^ 2 *
            Real.exp (-2 * c_u * (R₁ : ℝ) ^ θ_u) * (hsNorm A) ^ 2 := by positivity
        linarith only [ha, hb]
      linarith only [hmono, h1, h2, h3]
    refine (Finset.sum_le_sum hu_le).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_u : ((Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0)).card : ℝ) ≤ ((4 ^ q : ℕ) : ℝ) := by
      have h1 : (Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0)).card ≤ Fintype.card (Fin (4 ^ q)) :=
        Finset.card_filter_le _ _
      rw [Fintype.card_fin] at h1; exact_mod_cast h1
    have hfac : 0 ≤ 8 * C_ckg * (1 + C_u ^ 2) *
        (Real.exp (-c_ckg * (R₁ : ℝ)) +
          (((2 * R₁ + 1) ^ d : ℕ) : ℝ) ^ 2 * Real.exp (-2 * c_u * (R₁ : ℝ) ^ θ_u)) *
        (hsNorm A) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hcard_u hfac
    linarith only [hmul]
  change ∑ x ∈ (ball Λ i b).attach, ckgDirichletSite D (Finset.filter_subset _ _ x.2) A ≤ _
  refine (Finset.sum_le_sum hsite_le).trans ?_
  rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
  have hcard_b : ((ball Λ i b).card : ℝ) ≤ (((2 * b + 1) ^ d : ℕ) : ℝ) := by
    exact_mod_cast proof_core_lattice_and_coloring.2.2.1 d Λ i b
  have hfac : 0 ≤ 8 * ((4 ^ q : ℕ) : ℝ) * C_ckg * (1 + C_u ^ 2) *
      (Real.exp (-c_ckg * (R₁ : ℝ)) +
        (((2 * R₁ + 1) ^ d : ℕ) : ℝ) ^ 2 * Real.exp (-2 * c_u * (R₁ : ℝ) ^ θ_u)) *
      (hsNorm A) ^ 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_right hcard_b hfac
  have h2 : 8 * ((4 ^ q : ℕ) : ℝ) * C_ckg * (1 + C_u ^ 2) ≤ C_vac := by
    dsimp only [C_vac]; linarith
  have h3 : 0 ≤ (((2 * b + 1) ^ d : ℕ) : ℝ) *
      (Real.exp (-c_ckg * (R₁ : ℝ)) +
        (((2 * R₁ + 1) ^ d : ℕ) : ℝ) ^ 2 * Real.exp (-2 * c_u * (R₁ : ℝ) ^ θ_u)) *
      (hsNorm A) ^ 2 := by positivity
  calc ((ball Λ i b).card : ℝ) *
        (8 * ((4 ^ q : ℕ) : ℝ) * C_ckg * (1 + C_u ^ 2) *
          (Real.exp (-c_ckg * (R₁ : ℝ)) +
            (((2 * R₁ + 1) ^ d : ℕ) : ℝ) ^ 2 * Real.exp (-2 * c_u * (R₁ : ℝ) ^ θ_u)) *
          (hsNorm A) ^ 2)
      ≤ (((2 * b + 1) ^ d : ℕ) : ℝ) *
        (8 * ((4 ^ q : ℕ) : ℝ) * C_ckg * (1 + C_u ^ 2) *
          (Real.exp (-c_ckg * (R₁ : ℝ)) +
            (((2 * R₁ + 1) ^ d : ℕ) : ℝ) ^ 2 * Real.exp (-2 * c_u * (R₁ : ℝ) ^ θ_u)) *
          (hsNorm A) ^ 2) := h1
    _ = (8 * ((4 ^ q : ℕ) : ℝ) * C_ckg * (1 + C_u ^ 2)) *
        ((((2 * b + 1) ^ d : ℕ) : ℝ) *
          (Real.exp (-c_ckg * (R₁ : ℝ)) +
            (((2 * R₁ + 1) ^ d : ℕ) : ℝ) ^ 2 * Real.exp (-2 * c_u * (R₁ : ℝ) ^ θ_u)) *
          (hsNorm A) ^ 2) := by ring
    _ ≤ C_vac * ((((2 * b + 1) ^ d : ℕ) : ℝ) *
          (Real.exp (-c_ckg * (R₁ : ℝ)) +
            (((2 * R₁ + 1) ^ d : ℕ) : ℝ) ^ 2 * Real.exp (-2 * c_u * (R₁ : ℝ) ^ θ_u)) *
          (hsNorm A) ^ 2) := mul_le_mul_of_nonneg_right h2 h3
    _ = _ := by ring

end LocalVacuumEnergy

end QuantumThermalization