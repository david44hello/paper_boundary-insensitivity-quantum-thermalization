-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Defs.GaussianCKG
public import QuantumThermalization.Defs.ExternalInputs
import QuantumThermalization.Proofs.LatticeCore
import QuantumThermalization.Proofs.SpinAlgebraProps
import QuantumThermalization.Proofs.GibbsBounds
import QuantumThermalization.Proofs.MatrixTraceProps
import QuantumThermalization.Proofs.PauliTwirl
import QuantumThermalization.Proofs.SitewiseWiring
import QuantumThermalization.Proofs.ExteriorCut
import QuantumThermalization.Proofs.SuperOpNorms
import QuantumThermalization.Proofs.CKGIntegralRep

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Lemma 1.2 (Local estimates for the Gaussian CKG sampler)

Proves `lem_1_2_local_estimates_proved` from `LiebRobinsonInputs`, `ClassicalFourierInputs`,
and `CitedCKGAndCDL`:
1. Annihilator `ckgBLin` integrability, uniform `L²(dμ)` norm bound, and exponential
   locality uniform in unbounded exterior Hermitian perturbations `K`;
2. Sitewise Heisenberg generator `ckgLHeisSite` uniform CB-norm bound and exponential
   locality (via `ckgJumpHeisMap_eq_integral`, `adFunc_tanh_eq_integral`, and the
   uniform shifted-Gaussian Lipschitz bound);
3. Lieb–Robinson bounds for both `evolveHeis D t` (via `LR.duhamel_semigroup_lr` +
   `CDL.ckg_subset_heis_contractive` + `superOpSupportedIn_ckgLHeisSite`) and
   `alphaConj D (i t)` (from `LR.hamiltonian_lr_comm`).
-/

public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

section ScalarIntegrals

private lemma exp_neg_sq_mul_abs_exp_le (v : ℝ) (hv : 0 ≤ v) (t : ℝ) :
    Real.exp (-(t ^ 2)) * (1 + |t|) * Real.exp (v * |t|) ≤
      Real.exp ((v + 1) ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
  have h1 : 1 + |t| ≤ Real.exp |t| := by linarith [Real.add_one_le_exp |t|]
  have h2 : Real.exp (-(t ^ 2)) * (1 + |t|) * Real.exp (v * |t|) ≤
      Real.exp (-(t ^ 2)) * Real.exp |t| * Real.exp (v * |t|) := by
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  refine le_trans h2 ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
  nlinarith [sq_nonneg (|t| - (v + 1))]

private lemma exp_neg_half_sq_mul_quad_exp_le (v : ℝ) (hv : 0 ≤ v) (u : ℝ) :
    Real.exp (-(u ^ 2) / 2) * (1 + |u|) * |u| * Real.exp (v * |u|) ≤
      Real.exp ((v + 2) ^ 2) * Real.exp (-(1 / 4 : ℝ) * u ^ 2) := by
  have h1 : 1 + |u| ≤ Real.exp |u| := by linarith [Real.add_one_le_exp |u|]
  have h2 : |u| ≤ Real.exp |u| := by linarith [Real.add_one_le_exp |u|]
  have hprod : (1 + |u|) * |u| ≤ Real.exp |u| * Real.exp |u| :=
    mul_le_mul h1 h2 (abs_nonneg u) (Real.exp_pos _).le
  have hstep : Real.exp (-(u ^ 2) / 2) * (1 + |u|) * |u| * Real.exp (v * |u|) ≤
      Real.exp (-(u ^ 2) / 2) * (Real.exp |u| * Real.exp |u|) * Real.exp (v * |u|) := by
    have hrew : Real.exp (-(u ^ 2) / 2) * (1 + |u|) * |u| =
        Real.exp (-(u ^ 2) / 2) * ((1 + |u|) * |u|) := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le) (Real.exp_pos _).le
  refine le_trans hstep ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
  nlinarith [sq_nonneg (|u| / 2 - (v + 2))]

private lemma exp_neg_half_sq_mul_lin_le (u : ℝ) :
    Real.exp (-(u ^ 2) / 2) * (1 + |u|) ≤ Real.exp 1 * Real.exp (-(1 / 4 : ℝ) * u ^ 2) := by
  have h1 : 1 + |u| ≤ Real.exp |u| := by linarith [Real.add_one_le_exp |u|]
  refine le_trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) ?_
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
  nlinarith [sq_nonneg (|u| / 2 - 1)]

private lemma integral_ckgGamma_eq :
    ∫ z : ℝ, ckgGamma z = Real.sqrt (2 * Real.pi) := by
  unfold ckgGamma
  have h1 : (fun z : ℝ => Real.exp (-(z + 1) ^ 2 / 2)) =
      fun z : ℝ => Real.exp (-(1 / 2 : ℝ) * (z - (-1)) ^ 2) := by
    funext z; congr 1; ring
  rw [h1, MeasureTheory.integral_sub_right_eq_self (fun z : ℝ => Real.exp (-(1 / 2 : ℝ) * z ^ 2)) (-1)]
  rw [integral_gaussian (1 / 2 : ℝ)]
  congr 1; ring

private lemma integrable_ckgGamma : MeasureTheory.Integrable ckgGamma := by
  unfold ckgGamma
  have h1 : (fun z : ℝ => Real.exp (-(z + 1) ^ 2 / 2)) =
      fun z : ℝ => Real.exp (-(1 / 2 : ℝ) * (z - (-1)) ^ 2) := by
    funext z; congr 1; ring
  rw [h1]
  exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right (-1)

private lemma ckgGamma_mul_exp_shift (z : ℝ) :
    ckgGamma z * Real.exp (z + 1 / 2) = Real.exp (-(1 / 2 : ℝ) * z ^ 2) := by
  unfold ckgGamma
  rw [← Real.exp_add]; congr 1; ring

private lemma integrable_ckgGamma_mul_lin :
    MeasureTheory.Integrable (fun z : ℝ => ckgGamma z * (1 + |z|)) := by
  have hdom : MeasureTheory.Integrable (fun z : ℝ =>
      2 * Real.exp 1 * Real.exp (-(1 / 4 : ℝ) * (z + 1) ^ 2)) := by
    have h1 : (fun z : ℝ => 2 * Real.exp 1 * Real.exp (-(1 / 4 : ℝ) * (z + 1) ^ 2)) =
        fun z : ℝ => 2 * Real.exp 1 * Real.exp (-(1 / 4 : ℝ) * (z - (-1)) ^ 2) := by
      funext z; congr 2; ring
    rw [h1]
    exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).comp_sub_right (-1)).const_mul _
  have hcont : Continuous (fun z : ℝ => ckgGamma z * (1 + |z|)) := by unfold ckgGamma; fun_prop
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ckgGamma_pos z).le (by positivity))]
  have hz : 1 + |z| ≤ 2 * (1 + |z + 1|) := by
    have htri : |z| ≤ |z + 1| + 1 := by
      have := abs_sub (z + 1) 1
      simpa using this
    linarith [abs_nonneg (z + 1)]
  have hbound := exp_neg_half_sq_mul_lin_le (z + 1)
  unfold ckgGamma
  have hrew : -((z + 1) ^ 2) / 2 = -((z + 1) ^ 2 / 2) := by ring
  calc Real.exp (-(z + 1) ^ 2 / 2) * (1 + |z|)
      ≤ Real.exp (-(z + 1) ^ 2 / 2) * (2 * (1 + |z + 1|)) :=
        mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le
    _ = 2 * (Real.exp (-(z + 1) ^ 2 / 2) * (1 + |z + 1|)) := by ring
    _ ≤ 2 * (Real.exp 1 * Real.exp (-(1 / 4 : ℝ) * (z + 1) ^ 2)) :=
        mul_le_mul_of_nonneg_left hbound zero_le_two
    _ = 2 * Real.exp 1 * Real.exp (-(1 / 4 : ℝ) * (z + 1) ^ 2) := by ring

private lemma cosh_two_pi_inv_le (v : ℝ) :
    (Real.cosh (2 * Real.pi * v))⁻¹ ≤ 2 * Real.exp (-2 * Real.pi * |v|) := by
  have hge : (1 / 2 : ℝ) * Real.exp (2 * Real.pi * |v|) ≤ Real.cosh (2 * Real.pi * v) := by
    rw [Real.cosh_eq]
    rcases le_or_gt 0 v with hv | hv
    · rw [abs_of_nonneg hv]; linarith [Real.exp_pos (-(2 * Real.pi * v))]
    · rw [abs_of_neg hv]
      have heq : 2 * Real.pi * -v = -(2 * Real.pi * v) := by ring
      rw [heq]; linarith [Real.exp_pos (2 * Real.pi * v)]
  have h1 := inv_anti₀ (by positivity) hge
  have hrew : ((1 / 2 : ℝ) * Real.exp (2 * Real.pi * |v|))⁻¹ =
      2 * Real.exp (-2 * Real.pi * |v|) := by
    rw [mul_inv, inv_div, div_one, ← Real.exp_neg]; congr 2; ring
  rwa [hrew] at h1

private lemma integrable_cosh_two_pi_inv :
    MeasureTheory.Integrable (fun v : ℝ => (Real.cosh (2 * Real.pi * v))⁻¹) := by
  have hIoi : MeasureTheory.IntegrableOn (fun v : ℝ => Real.exp (-2 * Real.pi * v)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) 0
  have hpos : MeasureTheory.IntegrableOn (fun v : ℝ => Real.exp (-2 * Real.pi * |v|)) (Set.Ioi 0) :=
    hIoi.congr_fun (fun v hv => by rw [abs_of_pos hv]) measurableSet_Ioi
  have hneg : MeasureTheory.IntegrableOn (fun v : ℝ => Real.exp (-2 * Real.pi * |v|)) (Set.Iic 0) := by
    have hcomp := hpos.comp_neg
    have himg : -Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext v; simp only [Set.mem_neg, Set.mem_Ioi, Set.mem_Iio]; constructor <;> intro h <;> linarith
    rw [himg] at hcomp
    have hIio : MeasureTheory.IntegrableOn (fun v : ℝ => Real.exp (-2 * Real.pi * |v|)) (Set.Iio 0) :=
      hcomp.congr_fun (fun v _ => by simp [abs_neg]) measurableSet_Iio
    have hunion : Set.Iic (0 : ℝ) = Set.Iio (0 : ℝ) ∪ {0} := by
      ext v; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff]
      exact le_iff_lt_or_eq
    rw [hunion]
    exact hIio.union (MeasureTheory.integrableOn_singleton (hx := by simp))
  have hexp : MeasureTheory.Integrable (fun v : ℝ => 2 * Real.exp (-2 * Real.pi * |v|)) := by
    have hfull : MeasureTheory.IntegrableOn (fun v : ℝ => Real.exp (-2 * Real.pi * |v|)) Set.univ := by
      have hu : (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 := by
        ext v; simp [le_or_gt]
      rw [hu]; exact hneg.union hpos
    exact (MeasureTheory.integrableOn_univ.mp hfull).const_mul 2
  have hcont : Continuous (fun v : ℝ => (Real.cosh (2 * Real.pi * v))⁻¹) :=
    Continuous.inv₀ (by fun_prop) (fun v => (Real.cosh_pos _).ne')
  refine hexp.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
  exact cosh_two_pi_inv_le v

private lemma cosh_two_pi_inv_tail_le {V : ℝ} (hV : 0 ≤ V) :
    ∫ v in {v : ℝ | |v| ≤ V}ᶜ, (Real.cosh (2 * Real.pi * v))⁻¹ ≤
      (2 / Real.pi) * Real.exp (-2 * Real.pi * V) := by
  have hcompl : {v : ℝ | |v| ≤ V}ᶜ = Set.Iio (-V) ∪ Set.Ioi V := by
    ext v; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    push Not; constructor
    · intro h
      rcases lt_or_ge v 0 with hv | hv
      · left; rw [abs_of_neg hv] at h; linarith
      · right; rw [abs_of_nonneg hv] at h; linarith
    · rintro (h | h)
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
  have hdisj : Disjoint (Set.Iio (-V)) (Set.Ioi V) :=
    Set.disjoint_left.mpr fun v h1 h2 => by
      simp only [Set.mem_Iio, Set.mem_Ioi] at h1 h2; linarith
  have hIoi_exp : MeasureTheory.IntegrableOn (fun v : ℝ => Real.exp (-2 * Real.pi * v)) (Set.Ioi V) :=
    integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) V
  have hIoi_val : ∫ v in Set.Ioi V, Real.exp (-2 * Real.pi * v) =
      Real.exp (-2 * Real.pi * V) / (2 * Real.pi) := by
    have h := integral_exp_mul_Ioi (a := -2 * Real.pi) (by linarith [Real.pi_pos]) V
    rw [h]; ring
  have hIoi : ∫ v in Set.Ioi V, (Real.cosh (2 * Real.pi * v))⁻¹ ≤
      (1 / Real.pi) * Real.exp (-2 * Real.pi * V) := by
    have h1 : ∫ v in Set.Ioi V, (Real.cosh (2 * Real.pi * v))⁻¹ ≤
        ∫ v in Set.Ioi V, 2 * Real.exp (-2 * Real.pi * v) := by
      apply MeasureTheory.setIntegral_mono_on integrable_cosh_two_pi_inv.integrableOn
        (hIoi_exp.const_mul 2) measurableSet_Ioi
      intro v hv
      have hvpos : 0 < v := lt_of_le_of_lt hV hv
      simpa [abs_of_pos hvpos] using cosh_two_pi_inv_le v
    rw [MeasureTheory.integral_const_mul, hIoi_val] at h1
    calc ∫ v in Set.Ioi V, (Real.cosh (2 * Real.pi * v))⁻¹
        ≤ 2 * (Real.exp (-2 * Real.pi * V) / (2 * Real.pi)) := h1
      _ = (1 / Real.pi) * Real.exp (-2 * Real.pi * V) := by ring
  have hIio : ∫ v in Set.Iio (-V), (Real.cosh (2 * Real.pi * v))⁻¹ =
      ∫ v in Set.Ioi V, (Real.cosh (2 * Real.pi * v))⁻¹ := by
    rw [← MeasureTheory.integral_indicator measurableSet_Iio,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    rw [← MeasureTheory.integral_sub_left_eq_self
      ((Set.Iio (-V)).indicator (fun v : ℝ => (Real.cosh (2 * Real.pi * v))⁻¹))
      MeasureTheory.volume (0 : ℝ)]
    congr 1; funext v; rw [zero_sub]
    by_cases hv : V < v
    · have h1 : -v ∈ Set.Iio (-V) := by simp only [Set.mem_Iio]; linarith
      have h2 : v ∈ Set.Ioi V := hv
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      have heq : 2 * Real.pi * -v = -(2 * Real.pi * v) := by ring
      rw [heq, Real.cosh_neg]
    · have h1 : -v ∉ Set.Iio (-V) := by simp only [Set.mem_Iio]; linarith
      have h2 : v ∉ Set.Ioi V := hv
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  rw [hcompl, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
    integrable_cosh_two_pi_inv.integrableOn integrable_cosh_two_pi_inv.integrableOn, hIio]
  calc (∫ v in Set.Ioi V, (Real.cosh (2 * Real.pi * v))⁻¹) +
        (∫ v in Set.Ioi V, (Real.cosh (2 * Real.pi * v))⁻¹)
      ≤ (1 / Real.pi) * Real.exp (-2 * Real.pi * V) +
        (1 / Real.pi) * Real.exp (-2 * Real.pi * V) := add_le_add hIoi hIoi
    _ = (2 / Real.pi) * Real.exp (-2 * Real.pi * V) := by ring

end ScalarIntegrals

section SingleSiteFilterEstimates

private lemma ball_zero_eq_singleton {d : ℕ} {Λ : Finset (Site d)} {x : Site d} (hx : x ∈ Λ) :
    ball Λ x 0 = {x} := by
  ext y
  simp only [ball, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hd⟩
    have h0 : l1Dist x y = 0 := Nat.eq_zero_of_le_zero hd
    exact ((proof_core_lattice_and_coloring.1 d x y y).2.2.2.mp h0).symm
  · rintro rfl
    exact ⟨hx, by rw [(proof_core_lattice_and_coloring.1 d y y y).1]⟩

/-- Single-site Pauli exterior-cut bound from `hamiltonian_lr_cut_proved LR 0`. -/
private lemma singleSite_pauli_cut {d q r₀ : ℕ} {J : ℝ}
    (LR : LiebRobinsonInputs d q r₀ J) :
    ∃ C_cut v_cut c_cut : ℝ, 0 < C_cut ∧ 0 < v_cut ∧ 0 < c_cut ∧
      ∀ (I : Interaction d q r₀ J) (Λ E : Finset (Site d)) (hE : E ⊆ Λ)
        (x : Site d) (hx : x ∈ Λ) (r : ℕ) (K : Op d q E) (u : Fin (4 ^ q)) (t : ℝ),
        K.IsHermitian → Disjoint (ball Λ x r) E →
        let D := inducedHam I Λ + embedOp hE K
        let DB := embedOp (Finset.filter_subset _ _) (inducedHam I (ball Λ x r))
        let Ux := onSitePauli hx u
        opNorm (alphaConj D (Complex.I * (t : ℂ)) Ux - alphaConj DB (Complex.I * (t : ℂ)) Ux) ≤
          C_cut * |t| * Real.exp (v_cut * |t| - c_cut * (r : ℝ)) := by
  obtain ⟨C_cut, v_cut, c_cut, hC, hv, hc, hcut⟩ := hamiltonian_lr_cut_proved LR 0
  refine ⟨C_cut, v_cut, c_cut, hC, hv, hc, ?_⟩
  intro I Λ E hE x hx r K u t hK hDisj
  dsimp only
  have hball0 : ball Λ x 0 = {x} := ball_zero_eq_singleton hx
  have hsub0 : ({x} : Finset (Site d)) ⊆ ball Λ x 0 := by rw [hball0]
  let O0 : Op d q (ball Λ x 0) := embedOp hsub0 (pauliAtSingleton x u)
  have hO0_emb : embedOp (Finset.filter_subset _ _) O0 = onSitePauli hx u := by
    rw [onSitePauli_eq_embedOp hx u]
    dsimp only [O0]
    exact (embedOp_trans hsub0 (Finset.filter_subset _ _) (pauliAtSingleton x u)).symm
  have hO0_norm : opNorm O0 ≤ 1 :=
    le_trans (opNorm_embedOp_le _ _)
      (opNorm_le_one_of_isUnitaryMat (pauliAtSingleton_isUnitaryMat x u))
  have h := hcut I Λ E hE x hx r (Nat.zero_le r) K O0 t hK hDisj
  rw [hO0_emb] at h
  exact le_trans h (mul_le_of_le_one_right (by positivity) hO0_norm)

/-- Uniform and exponentially decaying estimates on `L(M, v, z) = α_{iv}(J_{x,u}(z))`. -/
private lemma filter_L_estimates {d q r₀ : ℕ} {J : ℝ}
    (LR : LiebRobinsonInputs d q r₀ J) :
    ∃ C_L v_L c_L C_lip1 C_lip2 : ℝ,
      0 < C_L ∧ 0 < v_L ∧ 0 < c_L ∧ 0 < C_lip1 ∧ 0 < C_lip2 ∧
      ∀ (I : Interaction d q r₀ J) (Λ E : Finset (Site d)) (hE : E ⊆ Λ)
        (x : Site d) (hx : x ∈ Λ) (r : ℕ) (K : Op d q E) (u : Fin (4 ^ q)),
        K.IsHermitian → Disjoint (ball Λ x r) E →
        let D := inducedHam I Λ + embedOp hE K
        let DB := embedOp (Finset.filter_subset _ _) (inducedHam I (ball Λ x r))
        let L := fun (M : Op d q Λ) (v z : ℝ) =>
          alphaConj M (Complex.I * (v : ℂ))
            (adFunc M (fun k => ckgFilter ckgFilterConst k z) (onSitePauli hx u))
        (∀ v z : ℝ, opNorm (L D v z) ≤ ckgFilterConst ∧ opNorm (L DB v z) ≤ ckgFilterConst) ∧
        (∀ v z : ℝ, opNorm (L D v z - L DB v z) ≤
          C_L * (1 + |v|) * Real.exp (v_L * |v| - c_L * (r : ℝ))) ∧
        (∀ t z : ℝ, |t| ≤ 1 →
          opNorm (L D t z - L D (-t) z) ≤ C_lip1 * (1 + |z|) * |t| ∧
          opNorm (L DB t z - L DB (-t) z) ≤ C_lip1 * (1 + |z|) * |t| ∧
          opNorm ((L D t z - L DB t z) - (L D (-t) z - L DB (-t) z)) ≤
            C_lip2 * (1 + |z|) * |t| * Real.exp (-c_L * (r : ℝ))) := by
  obtain ⟨C_cut, v_cut, c_cut, hC_cut, hv_cut, hc_cut, hcut⟩ := singleSite_pauli_cut LR
  let C_L : ℝ := (ckgFilterConst / Real.sqrt Real.pi) * C_cut *
    Real.exp ((v_cut + 1) ^ 2 / 2) * Real.sqrt (2 * Real.pi)
  let C_lip1 : ℝ := (ckgFilterConst / Real.sqrt Real.pi) * (4 * Real.exp 1) *
    Real.exp 1 * (2 * Real.sqrt Real.pi)
  let C_lip2 : ℝ := (ckgFilterConst / Real.sqrt Real.pi) * (4 * Real.exp 1) * C_cut *
    Real.exp ((v_cut + 2) ^ 2) * (2 * Real.sqrt Real.pi)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc0 : 0 < ckgFilterConst := ckgFilterConst_pos
  refine ⟨C_L, v_cut, c_cut, C_lip1, C_lip2,
    by positivity, hv_cut, hc_cut, by positivity, by positivity, ?_⟩
  intro I Λ E hE x hx r K u hK hDisj
  dsimp only
  let D := inducedHam I Λ + embedOp hE K
  let DB := embedOp (Finset.filter_subset _ _) (inducedHam I (ball Λ x r))
  let Ux := onSitePauli hx u
  let L := fun (M : Op d q Λ) (v z : ℝ) =>
    alphaConj M (Complex.I * (v : ℂ)) (adFunc M (fun k => ckgFilter ckgFilterConst k z) Ux)
  have hD_herm : D.IsHermitian := (inducedHam_isHermitian I Λ).add (embedOp_isHermitian hE hK)
  have hDB_herm : DB.IsHermitian := embedOp_isHermitian _ (inducedHam_isHermitian I (ball Λ x r))
  have hUx_norm : opNorm Ux ≤ 1 := opNorm_le_one_of_isUnitaryMat (onSitePauli_isUnitaryMat hx u)
  -- Helper: shifted-variable integral `L M t z = (c₀/√π) ∫ u, cexp(-(u-t)² - i z (u-t)) • α_{iu}^M Ux`
  have hL_shift : ∀ (M : Op d q Λ), M.IsHermitian → ∀ t z : ℝ,
      L M t z = ((ckgFilterConst / Real.sqrt Real.pi : ℝ) : ℂ) •
        ∫ w : ℝ, (Complex.exp (-(((w - t : ℝ) : ℂ) ^ 2) - Complex.I * (z : ℂ) * ((w - t : ℝ) : ℂ))) •
          alphaConj M (Complex.I * (w : ℂ)) Ux := by
    intro M hM t z
    dsimp only [L]
    rw [alphaConj_adFunc_ckgFilter_eq_integral hM Ux t z]
    congr 1
    have htr := MeasureTheory.integral_add_right_eq_self
      (μ := MeasureTheory.volume)
      (fun w : ℝ => (Complex.exp (-(((w - t : ℝ) : ℂ) ^ 2) - Complex.I * (z : ℂ) * ((w - t : ℝ) : ℂ))) •
        alphaConj M (Complex.I * (w : ℂ)) Ux) t
    simpa [add_sub_cancel_right] using htr
  have hL_shift_int : ∀ (M : Op d q Λ), M.IsHermitian → ∀ t z : ℝ,
      MeasureTheory.Integrable (fun w : ℝ =>
        (Complex.exp (-(((w - t : ℝ) : ℂ) ^ 2) - Complex.I * (z : ℂ) * ((w - t : ℝ) : ℂ))) •
          alphaConj M (Complex.I * (w : ℂ)) Ux) := by
    intro M hM t z
    have h1 := ckgFilter_integrable_time hM Ux t z
    have h2 := h1.comp_sub_right t
    simpa [sub_add_cancel] using h2
  -- First conjunct: uniform bound `≤ ckgFilterConst`
  have hpart1 : ∀ v z : ℝ, opNorm (L D v z) ≤ ckgFilterConst ∧ opNorm (L DB v z) ≤ ckgFilterConst := by
    intro v z
    constructor
    · exact le_trans (opNorm_alphaConj_ckgFilter_le hD_herm Ux v z)
        (mul_le_of_le_one_right hc0.le hUx_norm)
    · exact le_trans (opNorm_alphaConj_ckgFilter_le hDB_herm Ux v z)
        (mul_le_of_le_one_right hc0.le hUx_norm)
  -- Second conjunct: exponential cut bound on `L D v z - L DB v z`
  have hpart2 : ∀ v z : ℝ, opNorm (L D v z - L DB v z) ≤
      C_L * (1 + |v|) * Real.exp (v_cut * |v| - c_cut * (r : ℝ)) := by
    intro v z
    dsimp only [L]
    rw [alphaConj_adFunc_ckgFilter_eq_integral hD_herm Ux v z,
      alphaConj_adFunc_ckgFilter_eq_integral hDB_herm Ux v z, ← smul_sub,
      ← MeasureTheory.integral_sub (ckgFilter_integrable_time hD_herm Ux v z)
        (ckgFilter_integrable_time hDB_herm Ux v z),
      opNorm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos hc0 (Real.sqrt_pos.mpr hpi))]
    let K_v : ℝ := C_cut * (1 + |v|) * Real.exp (v_cut * |v| - c_cut * (r : ℝ)) *
      Real.exp ((v_cut + 1) ^ 2 / 2)
    have hdom : MeasureTheory.Integrable (fun s : ℝ => K_v * Real.exp (-(1 / 2 : ℝ) * s ^ 2)) :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul K_v
    have hint_diff := (ckgFilter_integrable_time hD_herm Ux v z).sub
      (ckgFilter_integrable_time hDB_herm Ux v z)
    have hnorm_int : opNorm (∫ s : ℝ,
        (Complex.exp (-((s : ℂ) ^ 2) - Complex.I * (z : ℂ) * (s : ℂ))) •
          alphaConj D (Complex.I * ((s + v : ℝ) : ℂ)) Ux -
        (Complex.exp (-((s : ℂ) ^ 2) - Complex.I * (z : ℂ) * (s : ℂ))) •
          alphaConj DB (Complex.I * ((s + v : ℝ) : ℂ)) Ux) ≤
        ∫ s : ℝ, K_v * Real.exp (-(1 / 2 : ℝ) * s ^ 2) := by
      refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) ?_
      apply MeasureTheory.integral_mono hint_diff.norm hdom
      intro s
      dsimp only
      simp only [Pi.sub_apply]
      rw [← smul_sub, norm_smul, Complex.norm_exp]
      have hre : (-((s : ℂ) ^ 2) - Complex.I * (z : ℂ) * (s : ℂ)).re = -(s ^ 2) := by
        simp [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, sq]
      rw [hre]
      have hc := hcut I Λ E hE x hx r K u (s + v) hK hDisj
      have habs_sv : |s + v| ≤ (1 + |s|) * (1 + |v|) := by
        have htri := abs_add_le s v
        nlinarith [abs_nonneg s, abs_nonneg v]
      have hexp_sv : Real.exp (v_cut * |s + v| - c_cut * (r : ℝ)) ≤
          Real.exp (v_cut * |s|) * Real.exp (v_cut * |v| - c_cut * (r : ℝ)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have htri := abs_add_le s v
        nlinarith
      have hgauss := exp_neg_sq_mul_abs_exp_le v_cut hv_cut.le s
      calc Real.exp (-(s ^ 2)) *
              opNorm (alphaConj D (Complex.I * ((s + v : ℝ) : ℂ)) Ux -
                alphaConj DB (Complex.I * ((s + v : ℝ) : ℂ)) Ux)
          ≤ Real.exp (-(s ^ 2)) * (C_cut * |s + v| * Real.exp (v_cut * |s + v| - c_cut * (r : ℝ))) :=
            mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
        _ ≤ Real.exp (-(s ^ 2)) * (C_cut * ((1 + |s|) * (1 + |v|)) *
              (Real.exp (v_cut * |s|) * Real.exp (v_cut * |v| - c_cut * (r : ℝ)))) := by
            apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
            exact mul_le_mul (mul_le_mul_of_nonneg_left habs_sv hC_cut.le) hexp_sv
              (Real.exp_pos _).le (by positivity)
        _ = C_cut * (1 + |v|) * Real.exp (v_cut * |v| - c_cut * (r : ℝ)) *
              (Real.exp (-(s ^ 2)) * (1 + |s|) * Real.exp (v_cut * |s|)) := by ring
        _ ≤ C_cut * (1 + |v|) * Real.exp (v_cut * |v| - c_cut * (r : ℝ)) *
              (Real.exp ((v_cut + 1) ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * s ^ 2)) :=
            mul_le_mul_of_nonneg_left hgauss (by positivity)
        _ = K_v * Real.exp (-(1 / 2 : ℝ) * s ^ 2) := by dsimp only [K_v]; ring
    rw [MeasureTheory.integral_const_mul, integral_gaussian (1 / 2 : ℝ)] at hnorm_int
    have h2pi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
    rw [h2pi] at hnorm_int
    calc ckgFilterConst / Real.sqrt Real.pi * opNorm _
        ≤ ckgFilterConst / Real.sqrt Real.pi * (K_v * Real.sqrt (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hnorm_int (by positivity)
      _ = C_L * (1 + |v|) * Real.exp (v_cut * |v| - c_cut * (r : ℝ)) := by
          dsimp only [C_L, K_v]; ring
  -- Third conjunct: Lipschitz in `t` for `|t| ≤ 1`!
  have hlip_single : ∀ (M : Op d q Λ), M.IsHermitian → ∀ t z : ℝ, |t| ≤ 1 →
      opNorm (L M t z - L M (-t) z) ≤ C_lip1 * (1 + |z|) * |t| := by
    intro M hM t z ht
    rw [hL_shift M hM t z, hL_shift M hM (-t) z, ← smul_sub,
      ← MeasureTheory.integral_sub (hL_shift_int M hM t z) (hL_shift_int M hM (-t) z),
      opNorm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos hc0 (Real.sqrt_pos.mpr hpi))]
    let K1 : ℝ := (4 * Real.exp 1) * (1 + |z|) * |t| * Real.exp 1
    have hdom : MeasureTheory.Integrable (fun w : ℝ => K1 * Real.exp (-(1 / 4 : ℝ) * w ^ 2)) :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul K1
    have hint_d := (hL_shift_int M hM t z).sub (hL_shift_int M hM (-t) z)
    have hnorm_int : opNorm (∫ w : ℝ,
        (Complex.exp (-(((w - t : ℝ) : ℂ) ^ 2) - Complex.I * (z : ℂ) * ((w - t : ℝ) : ℂ))) •
          alphaConj M (Complex.I * (w : ℂ)) Ux -
        (Complex.exp (-(((w - -t : ℝ) : ℂ) ^ 2) - Complex.I * (z : ℂ) * ((w - -t : ℝ) : ℂ))) •
          alphaConj M (Complex.I * (w : ℂ)) Ux) ≤
        ∫ w : ℝ, K1 * Real.exp (-(1 / 4 : ℝ) * w ^ 2) := by
      refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) ?_
      apply MeasureTheory.integral_mono hint_d.norm hdom
      intro w
      dsimp only
      simp only [Pi.sub_apply]
      rw [← sub_smul, norm_smul]
      have hlip := complex_gaussian_shift_lip w z t ht
      have hsub_neg : w - -t = w + t := by ring
      rw [hsub_neg]
      have hfac : 2 + 2 * |w| + |z| ≤ 2 * (1 + |z|) * (1 + |w|) := by
        nlinarith [abs_nonneg w, abs_nonneg z]
      have hA : opNorm (alphaConj M (Complex.I * (w : ℂ)) Ux) ≤ 1 :=
        le_trans (opNorm_alphaConj_imag_le hM w Ux) hUx_norm
      have hg := exp_neg_half_sq_mul_lin_le w
      calc ‖Complex.exp (-(((w - t : ℝ) : ℂ) ^ 2) - Complex.I * (z : ℂ) * ((w - t : ℝ) : ℂ)) -
              Complex.exp (-(((w + t : ℝ) : ℂ) ^ 2) - Complex.I * (z : ℂ) * ((w + t : ℝ) : ℂ))‖ *
            opNorm (alphaConj M (Complex.I * (w : ℂ)) Ux)
          ≤ (2 * Real.exp 1 * (2 + 2 * |w| + |z|) * Real.exp (-(w ^ 2) / 2) * |t|) * 1 :=
            mul_le_mul hlip hA (opNorm_nonneg _) (by positivity)
        _ ≤ 2 * Real.exp 1 * (2 * (1 + |z|) * (1 + |w|)) * Real.exp (-(w ^ 2) / 2) * |t| := by
            rw [mul_one]
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg t)
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_left hfac (by positivity)
        _ = (4 * Real.exp 1) * (1 + |z|) * |t| * (Real.exp (-(w ^ 2) / 2) * (1 + |w|)) := by ring
        _ ≤ (4 * Real.exp 1) * (1 + |z|) * |t| * (Real.exp 1 * Real.exp (-(1 / 4 : ℝ) * w ^ 2)) :=
            mul_le_mul_of_nonneg_left hg (by positivity)
        _ = K1 * Real.exp (-(1 / 4 : ℝ) * w ^ 2) := by dsimp only [K1]; ring
    rw [MeasureTheory.integral_const_mul, integral_gaussian (1 / 4 : ℝ)] at hnorm_int
    have h4pi : Real.sqrt (Real.pi / (1 / 4 : ℝ)) = 2 * Real.sqrt Real.pi := by
      have h1 : Real.pi / (1 / 4 : ℝ) = 2 ^ 2 * Real.pi := by ring
      rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
    rw [h4pi] at hnorm_int
    calc ckgFilterConst / Real.sqrt Real.pi * opNorm _
        ≤ ckgFilterConst / Real.sqrt Real.pi * (K1 * (2 * Real.sqrt Real.pi)) :=
          mul_le_mul_of_nonneg_left hnorm_int (by positivity)
      _ = C_lip1 * (1 + |z|) * |t| := by dsimp only [C_lip1, K1]; ring
  have hlip_diff : ∀ t z : ℝ, |t| ≤ 1 →
      opNorm ((L D t z - L DB t z) - (L D (-t) z - L DB (-t) z)) ≤
        C_lip2 * (1 + |z|) * |t| * Real.exp (-c_cut * (r : ℝ)) := by
    intro t z ht
    have hrearr : (L D t z - L DB t z) - (L D (-t) z - L DB (-t) z) =
        (L D t z - L D (-t) z) - (L DB t z - L DB (-t) z) := by abel
    have hiD_sub : MeasureTheory.Integrable (fun w : ℝ =>
        (Complex.exp (-(((w - t : ℝ) : ℂ) ^ 2) - Complex.I * (z : ℂ) * ((w - t : ℝ) : ℂ))) •
          alphaConj D (Complex.I * (w : ℂ)) Ux -
        (Complex.exp (-(((w - -t : ℝ) : ℂ) ^ 2) - Complex.I * (z : ℂ) * ((w - -t : ℝ) : ℂ))) •
          alphaConj D (Complex.I * (w : ℂ)) Ux) :=
      (hL_shift_int D hD_herm t z).sub (hL_shift_int D hD_herm (-t) z)
    have hiDB_sub : MeasureTheory.Integrable (fun w : ℝ =>
        (Complex.exp (-(((w - t : ℝ) : ℂ) ^ 2) - Complex.I * (z : ℂ) * ((w - t : ℝ) : ℂ))) •
          alphaConj DB (Complex.I * (w : ℂ)) Ux -
        (Complex.exp (-(((w - -t : ℝ) : ℂ) ^ 2) - Complex.I * (z : ℂ) * ((w - -t : ℝ) : ℂ))) •
          alphaConj DB (Complex.I * (w : ℂ)) Ux) :=
      (hL_shift_int DB hDB_herm t z).sub (hL_shift_int DB hDB_herm (-t) z)
    rw [hrearr, hL_shift D hD_herm t z, hL_shift D hD_herm (-t) z,
      hL_shift DB hDB_herm t z, hL_shift DB hDB_herm (-t) z,
      ← smul_sub, ← smul_sub, ← smul_sub,
      ← MeasureTheory.integral_sub (hL_shift_int D hD_herm t z) (hL_shift_int D hD_herm (-t) z),
      ← MeasureTheory.integral_sub (hL_shift_int DB hDB_herm t z) (hL_shift_int DB hDB_herm (-t) z),
      ← MeasureTheory.integral_sub hiD_sub hiDB_sub,
      opNorm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos hc0 (Real.sqrt_pos.mpr hpi))]
    let K2 : ℝ := (4 * Real.exp 1) * C_cut * (1 + |z|) * |t| * Real.exp (-c_cut * (r : ℝ)) *
      Real.exp ((v_cut + 2) ^ 2)
    have hdom : MeasureTheory.Integrable (fun w : ℝ => K2 * Real.exp (-(1 / 4 : ℝ) * w ^ 2)) :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul K2
    have hint_d := ((hL_shift_int D hD_herm t z).sub (hL_shift_int D hD_herm (-t) z)).sub
      ((hL_shift_int DB hDB_herm t z).sub (hL_shift_int DB hDB_herm (-t) z))
    have hnorm_int : opNorm (∫ w : ℝ,
        ((Complex.exp (-(((w - t : ℝ) : ℂ) ^ 2) - Complex.I * (z : ℂ) * ((w - t : ℝ) : ℂ))) •
          alphaConj D (Complex.I * (w : ℂ)) Ux -
         (Complex.exp (-(((w - -t : ℝ) : ℂ) ^ 2) - Complex.I * (z : ℂ) * ((w - -t : ℝ) : ℂ))) •
          alphaConj D (Complex.I * (w : ℂ)) Ux) -
        ((Complex.exp (-(((w - t : ℝ) : ℂ) ^ 2) - Complex.I * (z : ℂ) * ((w - t : ℝ) : ℂ))) •
          alphaConj DB (Complex.I * (w : ℂ)) Ux -
         (Complex.exp (-(((w - -t : ℝ) : ℂ) ^ 2) - Complex.I * (z : ℂ) * ((w - -t : ℝ) : ℂ))) •
          alphaConj DB (Complex.I * (w : ℂ)) Ux)) ≤
        ∫ w : ℝ, K2 * Real.exp (-(1 / 4 : ℝ) * w ^ 2) := by
      refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) ?_
      apply MeasureTheory.integral_mono hint_d.norm hdom
      intro w
      dsimp only
      simp only [Pi.sub_apply]
      have hfact : ∀ (a b : ℂ) (X Y : Op d q Λ),
          (a • X - b • X) - (a • Y - b • Y) = (a - b) • (X - Y) := fun a b X Y => by
        rw [← sub_smul, ← sub_smul, ← smul_sub]
      rw [hfact, norm_smul]
      have hsub_neg : w - -t = w + t := by ring
      rw [hsub_neg]
      have hlip := complex_gaussian_shift_lip w z t ht
      have hcut_w := hcut I Λ E hE x hx r K u w hK hDisj
      have hfac : 2 + 2 * |w| + |z| ≤ 2 * (1 + |z|) * (1 + |w|) := by
        nlinarith [abs_nonneg w, abs_nonneg z]
      have hg := exp_neg_half_sq_mul_quad_exp_le v_cut hv_cut.le w
      have hexp_w : Real.exp (v_cut * |w| - c_cut * (r : ℝ)) =
          Real.exp (v_cut * |w|) * Real.exp (-c_cut * (r : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_w] at hcut_w
      calc ‖Complex.exp (-(((w - t : ℝ) : ℂ) ^ 2) - Complex.I * (z : ℂ) * ((w - t : ℝ) : ℂ)) -
              Complex.exp (-(((w + t : ℝ) : ℂ) ^ 2) - Complex.I * (z : ℂ) * ((w + t : ℝ) : ℂ))‖ *
            opNorm (alphaConj D (Complex.I * (w : ℂ)) Ux - alphaConj DB (Complex.I * (w : ℂ)) Ux)
          ≤ (2 * Real.exp 1 * (2 + 2 * |w| + |z|) * Real.exp (-(w ^ 2) / 2) * |t|) *
            (C_cut * |w| * (Real.exp (v_cut * |w|) * Real.exp (-c_cut * (r : ℝ)))) :=
            mul_le_mul hlip hcut_w (opNorm_nonneg _) (by positivity)
        _ ≤ (2 * Real.exp 1 * (2 * (1 + |z|) * (1 + |w|)) * Real.exp (-(w ^ 2) / 2) * |t|) *
            (C_cut * |w| * (Real.exp (v_cut * |w|) * Real.exp (-c_cut * (r : ℝ)))) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg t)
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_left hfac (by positivity)
        _ = (4 * Real.exp 1) * C_cut * (1 + |z|) * |t| * Real.exp (-c_cut * (r : ℝ)) *
            (Real.exp (-(w ^ 2) / 2) * (1 + |w|) * |w| * Real.exp (v_cut * |w|)) := by ring
        _ ≤ (4 * Real.exp 1) * C_cut * (1 + |z|) * |t| * Real.exp (-c_cut * (r : ℝ)) *
            (Real.exp ((v_cut + 2) ^ 2) * Real.exp (-(1 / 4 : ℝ) * w ^ 2)) :=
            mul_le_mul_of_nonneg_left hg (by positivity)
        _ = K2 * Real.exp (-(1 / 4 : ℝ) * w ^ 2) := by dsimp only [K2]; ring
    rw [MeasureTheory.integral_const_mul, integral_gaussian (1 / 4 : ℝ)] at hnorm_int
    have h4pi : Real.sqrt (Real.pi / (1 / 4 : ℝ)) = 2 * Real.sqrt Real.pi := by
      have h1 : Real.pi / (1 / 4 : ℝ) = 2 ^ 2 * Real.pi := by ring
      rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
    rw [h4pi] at hnorm_int
    calc ckgFilterConst / Real.sqrt Real.pi * opNorm _
        ≤ ckgFilterConst / Real.sqrt Real.pi * (K2 * (2 * Real.sqrt Real.pi)) :=
          mul_le_mul_of_nonneg_left hnorm_int (by positivity)
      _ = C_lip2 * (1 + |z|) * |t| * Real.exp (-c_cut * (r : ℝ)) := by dsimp only [C_lip2, K2]; ring
  exact ⟨hpart1, hpart2, fun t z ht => ⟨hlip_single D hD_herm t z ht,
    hlip_single DB hDB_herm t z ht, hlip_diff t z ht⟩⟩

end SingleSiteFilterEstimates

section Lemma12Parts

private lemma superOpHSNorm_ckgBCoupling_le {n : Type*} [Fintype n] [DecidableEq n]
    (L R : Matrix n n ℂ) :
    superOpHSNorm
      ({ toFun := fun Y => L * Y - Y * R
         map_add' := fun a b => by ext i j; simp [Matrix.mul_add, Matrix.add_mul]; ring
         map_smul' := fun c a => by ext i j; simp; ring } : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) ≤
      opNorm L + opNorm R := by
  refine superOpHSNorm_le_of_bound _ (add_nonneg (opNorm_nonneg L) (opNorm_nonneg R)) fun Y => ?_
  calc hsNorm (L * Y - Y * R) ≤ hsNorm (L * Y) + hsNorm (Y * R) := hsNorm_sub_le _ _
    _ ≤ opNorm L * hsNorm Y + opNorm R * hsNorm Y :=
        add_le_add (hsNorm_mul_left_le L Y) (hsNorm_mul_right_le Y R)
    _ = (opNorm L + opNorm R) * hsNorm Y := by ring

private lemma continuous_adFunc_ckgFilter {n : Type*} [Fintype n] [DecidableEq n]
    {D : Matrix n n ℂ} (hD : D.IsHermitian) (A : Matrix n n ℂ) :
    Continuous (fun p : ℝ × ℝ =>
      alphaConj D (Complex.I * (p.1 : ℂ)) (adFunc D (fun k => ckgFilter ckgFilterConst k p.2) A)) := by
  have h1 : Continuous (fun p : ℝ × ℝ => matExp ((Complex.I * (p.1 : ℂ)) • D)) := by
    have hL : Continuous (fun v : ℝ => matExp ((Complex.I * (v : ℂ)) • D)) := by
      have hc := continuous_alphaConj_imag D (1 : Matrix n n ℂ)
      -- Use `matExp_smul_eq_fromEig` directly:
      have heq : (fun v : ℝ => matExp ((Complex.I * (v : ℂ)) • D)) =
          fun v : ℝ => (hD.eigenvectorUnitary : Matrix n n ℂ) *
            Matrix.diagonal (fun i => Complex.exp (Complex.I * (v : ℂ) * (hD.eigenvalues i : ℂ))) *
            (hD.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
        funext v; exact matExp_smul_eq_fromEig hD _
      rw [heq]
      have hdiag : Continuous (fun v : ℝ =>
          Matrix.diagonal (fun i : n => Complex.exp (Complex.I * (v : ℂ) * (hD.eigenvalues i : ℂ)))) := by
        refine continuous_matrix fun i j => ?_
        by_cases hij : i = j
        · subst hij; simp only [Matrix.diagonal_apply_eq]; fun_prop
        · simp only [Matrix.diagonal_apply_ne _ hij]; exact continuous_const
      exact (continuous_const.mul hdiag).mul continuous_const
    exact hL.comp continuous_fst
  have h2 : Continuous (fun p : ℝ × ℝ => matExp ((-(Complex.I * (p.1 : ℂ))) • D)) := by
    have hR : Continuous (fun v : ℝ => matExp ((-(Complex.I * (v : ℂ))) • D)) := by
      have heq : (fun v : ℝ => matExp ((-(Complex.I * (v : ℂ))) • D)) =
          fun v : ℝ => (hD.eigenvectorUnitary : Matrix n n ℂ) *
            Matrix.diagonal (fun i => Complex.exp (-(Complex.I * (v : ℂ)) * (hD.eigenvalues i : ℂ))) *
            (hD.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
        funext v; exact matExp_smul_eq_fromEig hD _
      rw [heq]
      have hdiag : Continuous (fun v : ℝ =>
          Matrix.diagonal (fun i : n => Complex.exp (-(Complex.I * (v : ℂ)) * (hD.eigenvalues i : ℂ)))) := by
        refine continuous_matrix fun i j => ?_
        by_cases hij : i = j
        · subst hij; simp only [Matrix.diagonal_apply_eq]; fun_prop
        · simp only [Matrix.diagonal_apply_ne _ hij]; exact continuous_const
      exact (continuous_const.mul hdiag).mul continuous_const
    exact hR.comp continuous_fst
  have hJ : Continuous (fun p : ℝ × ℝ => adFunc D (fun k => ckgFilter ckgFilterConst k p.2) A) := by
    unfold adFunc; simp only [hD, ↓reduceDIte]
    have hM : Continuous (fun p : ℝ × ℝ => Matrix.of fun i j : n =>
        (ckgFilter ckgFilterConst (hD.eigenvalues i - hD.eigenvalues j) p.2 : ℂ) *
        ((hD.eigenvectorUnitary : Matrix n n ℂ)ᴴ * A * (hD.eigenvectorUnitary : Matrix n n ℂ)) i j) := by
      refine continuous_matrix fun i j => ?_
      unfold ckgFilter; fun_prop
    exact (continuous_const.mul hM).mul continuous_const
  unfold alphaConj
  exact (h1.mul hJ).mul h2

private lemma continuous_adFunc_ckgFilter_fixed_t {n : Type*} [Fintype n] [DecidableEq n]
    {D : Matrix n n ℂ} (hD : D.IsHermitian) (A : Matrix n n ℂ) (t : ℝ) :
    Continuous (fun z : ℝ =>
      alphaConj D (Complex.I * (t : ℂ)) (adFunc D (fun k => ckgFilter ckgFilterConst k z) A)) := by
  unfold alphaConj
  refine (continuous_const.mul ?_).mul continuous_const
  unfold adFunc
  simp only [hD, ↓reduceDIte]
  have hM : Continuous (fun z : ℝ => Matrix.of fun i j : n =>
      (ckgFilter ckgFilterConst (hD.eigenvalues i - hD.eigenvalues j) z : ℂ) *
      ((hD.eigenvectorUnitary : Matrix n n ℂ)ᴴ * A * (hD.eigenvectorUnitary : Matrix n n ℂ)) i j) := by
    refine continuous_matrix fun i j => ?_
    unfold ckgFilter; fun_prop
  exact (continuous_const.mul hM).mul continuous_const

private lemma abs_superOpHSNorm_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    (Φ Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    |superOpHSNorm Φ - superOpHSNorm Ψ| ≤ superOpHSNorm (Φ - Ψ) := by
  have h1 : superOpHSNorm Φ ≤ superOpHSNorm Ψ + superOpHSNorm (Φ - Ψ) := by
    have heq : Φ = Ψ + (Φ - Ψ) := by abel
    conv_lhs => rw [heq]
    exact superOpHSNorm_add_le Ψ (Φ - Ψ)
  have h2 : superOpHSNorm Ψ ≤ superOpHSNorm Φ + superOpHSNorm (Φ - Ψ) := by
    have heq : Ψ = Φ + (-(Φ - Ψ)) := by abel
    conv_lhs => rw [heq]
    exact le_trans (superOpHSNorm_add_le Φ (-(Φ - Ψ))) (by rw [superOpHSNorm_neg])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma continuous_superOpHSNorm_lr {n : Type*} [Fintype n] [DecidableEq n]
    {α : Type*} [TopologicalSpace α]
    (L R : α → Matrix n n ℂ) (hL : Continuous L) (hR : Continuous R) :
    Continuous (fun p : α => superOpHSNorm
      ({ toFun := fun Y => L p * Y - Y * R p
         map_add' := fun a b => by ext i j; simp [Matrix.mul_add, Matrix.add_mul]; ring
         map_smul' := fun c a => by ext i j; simp; ring } : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)) := by
  let Φ : α → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) := fun p =>
    { toFun := fun Y => L p * Y - Y * R p
      map_add' := fun a b => by ext i j; simp [Matrix.mul_add, Matrix.add_mul]; ring
      map_smul' := fun c a => by ext i j; simp; ring }
  rw [continuous_iff_continuousAt]
  intro p
  change Filter.Tendsto (fun q => superOpHSNorm (Φ q)) (nhds p) (nhds (superOpHSNorm (Φ p)))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hL_ev : ∀ᶠ q in nhds p, opNorm (L q - L p) < ε / 2 := by
    have h := (Metric.tendsto_nhds.mp (hL.continuousAt (x := p))) (ε / 2) (half_pos hε)
    filter_upwards [h] with q hq
    simpa [dist_eq_norm, opNorm] using hq
  have hR_ev : ∀ᶠ q in nhds p, opNorm (R q - R p) < ε / 2 := by
    have h := (Metric.tendsto_nhds.mp (hR.continuousAt (x := p))) (ε / 2) (half_pos hε)
    filter_upwards [h] with q hq
    simpa [dist_eq_norm, opNorm] using hq
  filter_upwards [hL_ev, hR_ev] with q hLq hRq
  rw [Real.dist_eq]
  have hsub_eq : Φ q - Φ p =
      { toFun := fun Y => (L q - L p) * Y - Y * (R q - R p)
        map_add' := fun a b => by ext i j; simp [Matrix.mul_add, Matrix.add_mul]; ring
        map_smul' := fun c a => by ext i j; simp; ring } := by
    ext Y i j
    simp only [Φ, LinearMap.sub_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_apply]
    ring
  have hbd : superOpHSNorm (Φ q - Φ p) ≤ opNorm (L q - L p) + opNorm (R q - R p) := by
    rw [hsub_eq]; exact superOpHSNorm_ckgBCoupling_le (L q - L p) (R q - R p)
  exact lt_of_le_of_lt (le_trans (abs_superOpHSNorm_sub_le (Φ q) (Φ p)) hbd) (by linarith)

/-- Part 1 of Lemma 1.2: `ckgBLin` integrability, uniform `L²(dμ)` norm bound, and
exponential locality uniform in unbounded exterior Hermitian perturbations `K`. -/
private lemma lemma12_part1 {d q r₀ : ℕ} {J : ℝ}
    (LR : LiebRobinsonInputs d q r₀ J) :
    ∃ C₁ c₁ : ℝ, 0 < C₁ ∧ 0 < c₁ ∧
      ∀ (I : Interaction d q r₀ J) (Λ E : Finset (Site d)) (hE : E ⊆ Λ)
        (x : Site d) (hx : x ∈ Λ) (r : ℕ) (K : Op d q E),
        K.IsHermitian → Disjoint (ball Λ x r) E →
        let D := inducedHam I Λ + embedOp hE K
        let DB := embedOp (Finset.filter_subset _ _) (inducedHam I (ball Λ x r))
        (∀ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
          MeasureTheory.Integrable (fun p : ℝ × ℝ =>
            ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2)) ^ 2) ∧
          MeasureTheory.Integrable (fun p : ℝ × ℝ =>
            ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2 -
              ckgBLin DB hx u p.1 p.2)) ^ 2)) ∧
        Real.sqrt (∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
          ∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2)) ^ 2) ≤ C₁ ∧
        Real.sqrt (∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
          ∫ p : ℝ × ℝ, ckgMuDensity p *
            (superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DB hx u p.1 p.2)) ^ 2) ≤
          C₁ * Real.exp (-c₁ * (r : ℝ)) := by
  obtain ⟨C_L, v_L, c_L, _, _, hC_L, hv_L, hc_L, _, _, hL_est⟩ := filter_L_estimates LR
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc0 : 0 < ckgFilterConst := ckgFilterConst_pos
  let I_sech : ℝ := ∫ v : ℝ, (Real.cosh (2 * Real.pi * v))⁻¹
  have hI_sech_nn : 0 ≤ I_sech :=
    MeasureTheory.integral_nonneg fun v => (inv_pos.mpr (Real.cosh_pos _)).le
  let Z_fac : ℝ := 4 * Real.sqrt (2 * Real.pi)
  have hZ_fac : 0 < Z_fac := by positivity
  let α : ℝ := c_L / (2 * (v_L + 1))
  have hα : 0 < α := by positivity
  let c₁ : ℝ := min (Real.pi * α) (c_L / 2)
  have hc₁ : 0 < c₁ := lt_min (mul_pos hpi hα) (half_pos hc_L)
  let M_unif : ℝ := ((4 ^ q : ℝ) * (Z_fac * ckgFilterConst ^ 2 * I_sech))
  let M_loc : ℝ := (4 ^ q : ℝ) * Z_fac *
    (C_L ^ 2 * I_sech + 4 * ckgFilterConst ^ 2 * (2 / Real.pi))
  let C₁ : ℝ := max (Real.sqrt M_unif + 1) (Real.sqrt M_loc + 1)
  have hC₁ : 0 < C₁ := lt_of_lt_of_le (by linarith [Real.sqrt_nonneg M_unif]) (le_max_left _ _)
  refine ⟨C₁, c₁, hC₁, hc₁, ?_⟩
  intro I Λ E hE x hx r K hK hDisj
  dsimp only
  let D := inducedHam I Λ + embedOp hE K
  let DB := embedOp (Finset.filter_subset _ _) (inducedHam I (ball Λ x r))
  have hD_herm : D.IsHermitian := (inducedHam_isHermitian I Λ).add (embedOp_isHermitian hE hK)
  have hDB_herm : DB.IsHermitian := embedOp_isHermitian _ (inducedHam_isHermitian I (ball Λ x r))
  -- Common `z`-integrable weight `w_z z = ckgGamma z * (1 + exp(z + 1/2))`
  let wz : ℝ → ℝ := fun z => ckgGamma z * (1 + Real.exp (z + 1 / 2))
  have hwz_int : MeasureTheory.Integrable wz := by
    have heq : wz = fun z : ℝ => ckgGamma z + Real.exp (-(1 / 2 : ℝ) * z ^ 2) := by
      funext z; dsimp only [wz]; rw [mul_add, mul_one, ckgGamma_mul_exp_shift]
    rw [heq]
    exact integrable_ckgGamma.add (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2))
  have hwz_val : ∫ z : ℝ, wz z = 2 * Real.sqrt (2 * Real.pi) := by
    have heq : wz = fun z : ℝ => ckgGamma z + Real.exp (-(1 / 2 : ℝ) * z ^ 2) := by
      funext z; dsimp only [wz]; rw [mul_add, mul_one, ckgGamma_mul_exp_shift]
    rw [heq, MeasureTheory.integral_add integrable_ckgGamma
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)),
      integral_ckgGamma_eq, integral_gaussian (1 / 2 : ℝ)]
    have h2pi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
    rw [h2pi]; ring
  have hwz_nn : ∀ z : ℝ, 0 ≤ wz z := fun z =>
    mul_nonneg (ckgGamma_pos z).le (by positivity)
  -- Product dominating function `(v, z) ↦ sech(2πv) * wz z`
  have hprod_int : MeasureTheory.Integrable (fun p : ℝ × ℝ =>
      (Real.cosh (2 * Real.pi * p.1))⁻¹ * wz p.2) :=
    integrable_cosh_two_pi_inv.mul_prod hwz_int
  -- Per-`u` estimates
  have hper_u : ∀ u : Fin (4 ^ q),
      MeasureTheory.Integrable (fun p : ℝ × ℝ =>
        ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2)) ^ 2) ∧
      MeasureTheory.Integrable (fun p : ℝ × ℝ =>
        ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2 -
          ckgBLin DB hx u p.1 p.2)) ^ 2) ∧
      (∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2)) ^ 2) ≤
        Z_fac * ckgFilterConst ^ 2 * I_sech ∧
      (∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2 -
          ckgBLin DB hx u p.1 p.2)) ^ 2) ≤
        Z_fac * (C_L ^ 2 * I_sech + 4 * ckgFilterConst ^ 2 * (2 / Real.pi)) *
          Real.exp (-2 * c₁ * (r : ℝ)) := by
    intro u
    obtain ⟨hL_unif, hL_cut, _⟩ := hL_est I Λ E hE x hx r K u hK hDisj
    let Ux := onSitePauli hx u
    let LD : ℝ × ℝ → Op d q Λ := fun p =>
      alphaConj D (Complex.I * (p.1 : ℂ)) (adFunc D (fun k => ckgFilter ckgFilterConst k p.2) Ux)
    let LDB : ℝ × ℝ → Op d q Λ := fun p =>
      alphaConj DB (Complex.I * (p.1 : ℂ)) (adFunc DB (fun k => ckgFilter ckgFilterConst k p.2) Ux)
    let RD : ℝ × ℝ → Op d q Λ := fun p =>
      alphaConj D (Complex.I * (p.1 : ℂ) + (1 / 2 : ℂ))
        (adFunc D (fun k => ckgFilter ckgFilterConst k p.2) Ux)
    let RDB : ℝ × ℝ → Op d q Λ := fun p =>
      alphaConj DB (Complex.I * (p.1 : ℂ) + (1 / 2 : ℂ))
        (adFunc DB (fun k => ckgFilter ckgFilterConst k p.2) Ux)
    have hRD_eq : ∀ p : ℝ × ℝ, RD p = (Real.exp (p.2 / 2 + 1 / 4) : ℂ) • LD (p.1, p.2 + 1) :=
      fun p => alphaConj_half_adFunc_ckgFilter_eq hD_herm Ux p.1 p.2
    have hRDB_eq : ∀ p : ℝ × ℝ, RDB p = (Real.exp (p.2 / 2 + 1 / 4) : ℂ) • LDB (p.1, p.2 + 1) :=
      fun p => alphaConj_half_adFunc_ckgFilter_eq hDB_herm Ux p.1 p.2
    have hLD_cont : Continuous LD := continuous_adFunc_ckgFilter hD_herm Ux
    have hLDB_cont : Continuous LDB := continuous_adFunc_ckgFilter hDB_herm Ux
    have hRD_cont : Continuous RD := by
      have heq : RD = fun p : ℝ × ℝ => (Real.exp (p.2 / 2 + 1 / 4) : ℂ) • LD (p.1, p.2 + 1) :=
        funext hRD_eq
      rw [heq]
      have h1 : Continuous (fun p : ℝ × ℝ => (Real.exp (p.2 / 2 + 1 / 4) : ℂ)) := by fun_prop
      have h2 : Continuous (fun p : ℝ × ℝ => LD (p.1, p.2 + 1)) :=
        hLD_cont.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))
      exact h1.smul h2
    have hRDB_cont : Continuous RDB := by
      have heq : RDB = fun p : ℝ × ℝ => (Real.exp (p.2 / 2 + 1 / 4) : ℂ) • LDB (p.1, p.2 + 1) :=
        funext hRDB_eq
      rw [heq]
      have h1 : Continuous (fun p : ℝ × ℝ => (Real.exp (p.2 / 2 + 1 / 4) : ℂ)) := by fun_prop
      have h2 : Continuous (fun p : ℝ × ℝ => LDB (p.1, p.2 + 1)) :=
        hLDB_cont.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))
      exact h1.smul h2
    have hB_cont : Continuous (fun p : ℝ × ℝ => superOpHSNorm (ckgBLin D hx u p.1 p.2)) :=
      continuous_superOpHSNorm_lr LD RD hLD_cont hRD_cont
    have hBdiff_eq : ∀ p : ℝ × ℝ, ckgBLin D hx u p.1 p.2 - ckgBLin DB hx u p.1 p.2 =
        { toFun := fun Y => (LD p - LDB p) * Y - Y * (RD p - RDB p)
          map_add' := fun a b => by ext i j; simp [Matrix.mul_add, Matrix.add_mul]; ring
          map_smul' := fun c a => by ext i j; simp; ring } := fun p => by
      ext Y i j
      simp only [ckgBLin, ckgBCoupling, LD, LDB, RD, RDB, Ux, LinearMap.sub_apply,
        LinearMap.coe_mk, AddHom.coe_mk, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_apply]
      ring
    have hBdiff_cont : Continuous (fun p : ℝ × ℝ =>
        superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DB hx u p.1 p.2)) := by
      have heq : (fun p : ℝ × ℝ => superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DB hx u p.1 p.2)) =
          fun p : ℝ × ℝ => superOpHSNorm
            ({ toFun := fun Y => (LD p - LDB p) * Y - Y * (RD p - RDB p)
               map_add' := fun a b => by ext i j; simp [Matrix.mul_add, Matrix.add_mul]; ring
               map_smul' := fun c a => by ext i j; simp; ring } : SuperOp d q Λ) := by
        funext p; rw [hBdiff_eq p]
      rw [heq]
      exact continuous_superOpHSNorm_lr (fun p => LD p - LDB p) (fun p => RD p - RDB p)
        (hLD_cont.sub hLDB_cont) (hRD_cont.sub hRDB_cont)
    have hmu_cont : Continuous ckgMuDensity := by
      unfold ckgMuDensity ckgGamma
      refine Continuous.mul (by fun_prop) (Continuous.inv₀ (by fun_prop) (fun p => (Real.cosh_pos _).ne'))
    have hmu_nn : ∀ p : ℝ × ℝ, 0 ≤ ckgMuDensity p := fun p => by
      unfold ckgMuDensity
      exact mul_nonneg (ckgGamma_pos p.2).le (inv_pos.mpr (Real.cosh_pos _)).le
    -- Pointwise bound for `ckgBLin D`
    have hpt_unif : ∀ p : ℝ × ℝ,
        ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2)) ^ 2 ≤
          2 * ckgFilterConst ^ 2 * ((Real.cosh (2 * Real.pi * p.1))⁻¹ * wz p.2) := by
      intro p
      have h1 : superOpHSNorm (ckgBLin D hx u p.1 p.2) ≤ opNorm (LD p) + opNorm (RD p) :=
        superOpHSNorm_ckgBCoupling_le (LD p) (RD p)
      have hLD_bd : opNorm (LD p) ≤ ckgFilterConst := (hL_unif p.1 p.2).1
      have hRD_bd : opNorm (RD p) ≤ Real.exp (p.2 / 2 + 1 / 4) * ckgFilterConst := by
        rw [hRD_eq p, opNorm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hL_unif p.1 (p.2 + 1)).1 (Real.exp_pos _).le
      have hsq : (superOpHSNorm (ckgBLin D hx u p.1 p.2)) ^ 2 ≤
          2 * ckgFilterConst ^ 2 * (1 + Real.exp (p.2 + 1 / 2)) := by
        have hab : superOpHSNorm (ckgBLin D hx u p.1 p.2) ≤
            ckgFilterConst * (1 + Real.exp (p.2 / 2 + 1 / 4)) := by linarith
        have hsq1 := pow_le_pow_left₀ (superOpHSNorm_nonneg _) hab 2
        have hsq2 : (1 + Real.exp (p.2 / 2 + 1 / 4)) ^ 2 ≤ 2 * (1 + Real.exp (p.2 + 1 / 2)) := by
          have hexp2 : Real.exp (p.2 / 2 + 1 / 4) ^ 2 = Real.exp (p.2 + 1 / 2) := by
            rw [sq, ← Real.exp_add]; congr 1; ring
          nlinarith [sq_nonneg (1 - Real.exp (p.2 / 2 + 1 / 4)), hexp2]
        calc (superOpHSNorm (ckgBLin D hx u p.1 p.2)) ^ 2
            ≤ (ckgFilterConst * (1 + Real.exp (p.2 / 2 + 1 / 4))) ^ 2 := hsq1
          _ = ckgFilterConst ^ 2 * (1 + Real.exp (p.2 / 2 + 1 / 4)) ^ 2 := mul_pow _ _ _
          _ ≤ ckgFilterConst ^ 2 * (2 * (1 + Real.exp (p.2 + 1 / 2))) :=
              mul_le_mul_of_nonneg_left hsq2 (by positivity)
          _ = 2 * ckgFilterConst ^ 2 * (1 + Real.exp (p.2 + 1 / 2)) := by ring
      calc ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2)) ^ 2
          ≤ ckgMuDensity p * (2 * ckgFilterConst ^ 2 * (1 + Real.exp (p.2 + 1 / 2))) :=
            mul_le_mul_of_nonneg_left hsq (hmu_nn p)
        _ = 2 * ckgFilterConst ^ 2 * ((Real.cosh (2 * Real.pi * p.1))⁻¹ * wz p.2) := by
            unfold ckgMuDensity; dsimp only [wz]; ring
    -- Pointwise bound for `ckgBLin D - ckgBLin DB`
    let V : ℝ := α * (r : ℝ)
    have hV_nn : 0 ≤ V := by positivity
    let f_v : ℝ → ℝ := fun v =>
      (Real.cosh (2 * Real.pi * v))⁻¹ *
        if |v| ≤ V then C_L ^ 2 * Real.exp (-2 * c₁ * (r : ℝ)) else 4 * ckgFilterConst ^ 2
    have hpt_diff_triv : ∀ p : ℝ × ℝ,
        ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DB hx u p.1 p.2)) ^ 2 ≤
          8 * ckgFilterConst ^ 2 * ((Real.cosh (2 * Real.pi * p.1))⁻¹ * wz p.2) := by
      intro p
      have h1 : superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DB hx u p.1 p.2) ≤
          opNorm (LD p - LDB p) + opNorm (RD p - RDB p) := by
        rw [hBdiff_eq p]; exact superOpHSNorm_ckgBCoupling_le _ _
      have hLD_d : opNorm (LD p - LDB p) ≤ 2 * ckgFilterConst :=
        le_trans (opNorm_sub_le _ _) (by linarith [(hL_unif p.1 p.2).1, (hL_unif p.1 p.2).2])
      have hRD_d : opNorm (RD p - RDB p) ≤ Real.exp (p.2 / 2 + 1 / 4) * (2 * ckgFilterConst) := by
        rw [hRD_eq p, hRDB_eq p, ← smul_sub, opNorm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact le_trans (opNorm_sub_le _ _)
          (by linarith [(hL_unif p.1 (p.2 + 1)).1, (hL_unif p.1 (p.2 + 1)).2])
      have hsq : (superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DB hx u p.1 p.2)) ^ 2 ≤
          8 * ckgFilterConst ^ 2 * (1 + Real.exp (p.2 + 1 / 2)) := by
        have hab : superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DB hx u p.1 p.2) ≤
            (2 * ckgFilterConst) * (1 + Real.exp (p.2 / 2 + 1 / 4)) := by linarith
        have hsq1 := pow_le_pow_left₀ (superOpHSNorm_nonneg _) hab 2
        have hsq2 : (1 + Real.exp (p.2 / 2 + 1 / 4)) ^ 2 ≤ 2 * (1 + Real.exp (p.2 + 1 / 2)) := by
          have hexp2 : Real.exp (p.2 / 2 + 1 / 4) ^ 2 = Real.exp (p.2 + 1 / 2) := by
            rw [sq, ← Real.exp_add]; congr 1; ring
          nlinarith [sq_nonneg (1 - Real.exp (p.2 / 2 + 1 / 4)), hexp2]
        calc _ ≤ ((2 * ckgFilterConst) * (1 + Real.exp (p.2 / 2 + 1 / 4))) ^ 2 := hsq1
          _ = (2 * ckgFilterConst) ^ 2 * (1 + Real.exp (p.2 / 2 + 1 / 4)) ^ 2 := mul_pow _ _ _
          _ ≤ (2 * ckgFilterConst) ^ 2 * (2 * (1 + Real.exp (p.2 + 1 / 2))) :=
              mul_le_mul_of_nonneg_left hsq2 (by positivity)
          _ = 8 * ckgFilterConst ^ 2 * (1 + Real.exp (p.2 + 1 / 2)) := by ring
      calc _ ≤ ckgMuDensity p * (8 * ckgFilterConst ^ 2 * (1 + Real.exp (p.2 + 1 / 2))) :=
            mul_le_mul_of_nonneg_left hsq (hmu_nn p)
        _ = 8 * ckgFilterConst ^ 2 * ((Real.cosh (2 * Real.pi * p.1))⁻¹ * wz p.2) := by
            unfold ckgMuDensity; dsimp only [wz]; ring
    have hint_unif : MeasureTheory.Integrable (fun p : ℝ × ℝ =>
        ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2)) ^ 2) := by
      refine (hprod_int.const_mul (2 * ckgFilterConst ^ 2)).mono'
        (hmu_cont.mul (hB_cont.pow 2)).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hmu_nn p) (sq_nonneg _))]
      exact hpt_unif p
    have hint_diff : MeasureTheory.Integrable (fun p : ℝ × ℝ =>
        ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DB hx u p.1 p.2)) ^ 2) := by
      refine (hprod_int.const_mul (8 * ckgFilterConst ^ 2)).mono'
        (hmu_cont.mul (hBdiff_cont.pow 2)).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hmu_nn p) (sq_nonneg _))]
      exact hpt_diff_triv p
    -- Integral bound 1 (uniform)
    have hbd_unif : ∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2)) ^ 2 ≤
        Z_fac * ckgFilterConst ^ 2 * I_sech := by
      have h1 := MeasureTheory.integral_mono hint_unif (hprod_int.const_mul (2 * ckgFilterConst ^ 2)) hpt_unif
      have hpm := MeasureTheory.integral_prod_mul (μ := MeasureTheory.volume) (ν := MeasureTheory.volume)
        (fun v : ℝ => (Real.cosh (2 * Real.pi * v))⁻¹) wz
      rw [MeasureTheory.integral_const_mul, MeasureTheory.Measure.volume_eq_prod] at h1
      rw [hpm, hwz_val] at h1
      calc _ ≤ 2 * ckgFilterConst ^ 2 * (I_sech * (2 * Real.sqrt (2 * Real.pi))) := h1
        _ = Z_fac * ckgFilterConst ^ 2 * I_sech := by dsimp only [Z_fac]; ring
    -- Integral bound 2 (exponential locality using `f_v`)
    have hpt_diff_sharp : ∀ p : ℝ × ℝ,
        ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DB hx u p.1 p.2)) ^ 2 ≤
          2 * (f_v p.1 * wz p.2) := by
      intro p
      dsimp only [f_v]
      split_ifs with hv
      · have h1 : superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DB hx u p.1 p.2) ≤
            opNorm (LD p - LDB p) + opNorm (RD p - RDB p) := by
          rw [hBdiff_eq p]; exact superOpHSNorm_ckgBCoupling_le _ _
        have hstep_v : (1 + |p.1|) * Real.exp (v_L * |p.1| - c_L * (r : ℝ)) ≤
            Real.exp (-c₁ * (r : ℝ)) := by
          have h1e : 1 + |p.1| ≤ Real.exp |p.1| := by linarith [Real.add_one_le_exp |p.1|]
          calc (1 + |p.1|) * Real.exp (v_L * |p.1| - c_L * (r : ℝ))
              ≤ Real.exp |p.1| * Real.exp (v_L * |p.1| - c_L * (r : ℝ)) :=
                mul_le_mul_of_nonneg_right h1e (Real.exp_pos _).le
            _ = Real.exp ((v_L + 1) * |p.1| - c_L * (r : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (-c₁ * (r : ℝ)) := by
                apply Real.exp_le_exp.mpr
                have hc1_le : c₁ ≤ c_L / 2 := min_le_right _ _
                have hV_eq : (v_L + 1) * V = (c_L / 2) * (r : ℝ) := by
                  dsimp only [V, α]; field_simp
                nlinarith [Nat.cast_nonneg (α := ℝ) r]
        have hLD_d : opNorm (LD p - LDB p) ≤ C_L * Real.exp (-c₁ * (r : ℝ)) :=
          le_trans (hL_cut p.1 p.2) (by
            have h := mul_le_mul_of_nonneg_left hstep_v hC_L.le
            linarith)
        have hRD_d : opNorm (RD p - RDB p) ≤ Real.exp (p.2 / 2 + 1 / 4) * (C_L * Real.exp (-c₁ * (r : ℝ))) := by
          rw [hRD_eq p, hRDB_eq p, ← smul_sub, opNorm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _)]
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          exact le_trans (hL_cut p.1 (p.2 + 1)) (by
            have h := mul_le_mul_of_nonneg_left hstep_v hC_L.le
            linarith)
        have hsq : (superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DB hx u p.1 p.2)) ^ 2 ≤
            2 * (C_L ^ 2 * Real.exp (-2 * c₁ * (r : ℝ))) * (1 + Real.exp (p.2 + 1 / 2)) := by
          have hab : superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DB hx u p.1 p.2) ≤
              (C_L * Real.exp (-c₁ * (r : ℝ))) * (1 + Real.exp (p.2 / 2 + 1 / 4)) := by linarith
          have hsq1 := pow_le_pow_left₀ (superOpHSNorm_nonneg _) hab 2
          have hsq2 : (1 + Real.exp (p.2 / 2 + 1 / 4)) ^ 2 ≤ 2 * (1 + Real.exp (p.2 + 1 / 2)) := by
            have hexp2 : Real.exp (p.2 / 2 + 1 / 4) ^ 2 = Real.exp (p.2 + 1 / 2) := by
              rw [sq, ← Real.exp_add]; congr 1; ring
            nlinarith [sq_nonneg (1 - Real.exp (p.2 / 2 + 1 / 4)), hexp2]
          have hexp_sq : (Real.exp (-c₁ * (r : ℝ))) ^ 2 = Real.exp (-2 * c₁ * (r : ℝ)) := by
            rw [sq, ← Real.exp_add]; congr 1; ring
          calc _ ≤ ((C_L * Real.exp (-c₁ * (r : ℝ))) * (1 + Real.exp (p.2 / 2 + 1 / 4))) ^ 2 := hsq1
            _ = C_L ^ 2 * (Real.exp (-c₁ * (r : ℝ))) ^ 2 * (1 + Real.exp (p.2 / 2 + 1 / 4)) ^ 2 := by ring
            _ = C_L ^ 2 * Real.exp (-2 * c₁ * (r : ℝ)) * (1 + Real.exp (p.2 / 2 + 1 / 4)) ^ 2 := by
                rw [hexp_sq]
            _ ≤ C_L ^ 2 * Real.exp (-2 * c₁ * (r : ℝ)) * (2 * (1 + Real.exp (p.2 + 1 / 2))) :=
                mul_le_mul_of_nonneg_left hsq2 (by positivity)
            _ = 2 * (C_L ^ 2 * Real.exp (-2 * c₁ * (r : ℝ))) * (1 + Real.exp (p.2 + 1 / 2)) := by ring
        calc _ ≤ ckgMuDensity p * (2 * (C_L ^ 2 * Real.exp (-2 * c₁ * (r : ℝ))) * (1 + Real.exp (p.2 + 1 / 2))) :=
              mul_le_mul_of_nonneg_left hsq (hmu_nn p)
          _ = 2 * (((Real.cosh (2 * Real.pi * p.1))⁻¹ * (C_L ^ 2 * Real.exp (-2 * c₁ * (r : ℝ)))) * wz p.2) := by
              unfold ckgMuDensity; dsimp only [wz]; ring
      · have ht := hpt_diff_triv p
        linarith
    have hS_meas : MeasurableSet {v : ℝ | |v| ≤ V} :=
      (isClosed_le continuous_abs continuous_const).measurableSet
    have hfv_int : MeasureTheory.Integrable f_v := by
      have hM_max : 0 ≤ max (C_L ^ 2 * Real.exp (-2 * c₁ * (r : ℝ))) (4 * ckgFilterConst ^ 2) := by
        positivity
      have hmeas : MeasureTheory.AEStronglyMeasurable f_v MeasureTheory.volume := by
        have h1 : MeasureTheory.AEStronglyMeasurable (fun v : ℝ => (Real.cosh (2 * Real.pi * v))⁻¹)
            MeasureTheory.volume := integrable_cosh_two_pi_inv.aestronglyMeasurable
        have h2 : Measurable (fun v : ℝ =>
            if |v| ≤ V then C_L ^ 2 * Real.exp (-2 * c₁ * (r : ℝ)) else 4 * ckgFilterConst ^ 2) :=
          Measurable.ite hS_meas measurable_const measurable_const
        exact h1.mul h2.aestronglyMeasurable
      refine (integrable_cosh_two_pi_inv.mul_const
        (max (C_L ^ 2 * Real.exp (-2 * c₁ * (r : ℝ))) (4 * ckgFilterConst ^ 2))).mono' hmeas
        (Filter.Eventually.of_forall fun v => ?_)
      dsimp only [f_v]
      have hch_pos : 0 < (Real.cosh (2 * Real.pi * v))⁻¹ := inv_pos.mpr (Real.cosh_pos _)
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) hch_pos.le
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) hch_pos.le
    have hfv_le : ∫ v : ℝ, f_v v ≤
        (C_L ^ 2 * I_sech + 4 * ckgFilterConst ^ 2 * (2 / Real.pi)) * Real.exp (-2 * c₁ * (r : ℝ)) := by
      rw [← MeasureTheory.integral_add_compl hS_meas hfv_int]
      have h1 : ∫ v in {v : ℝ | |v| ≤ V}, f_v v ≤
          C_L ^ 2 * Real.exp (-2 * c₁ * (r : ℝ)) * I_sech := by
        have heq : ∫ v in {v : ℝ | |v| ≤ V}, f_v v =
            ∫ v in {v : ℝ | |v| ≤ V}, (Real.cosh (2 * Real.pi * v))⁻¹ *
              (C_L ^ 2 * Real.exp (-2 * c₁ * (r : ℝ))) :=
          MeasureTheory.setIntegral_congr_fun hS_meas fun v hv => by
            dsimp only [f_v]; rw [if_pos (Set.mem_ofPred_eq.mp hv)]
        rw [heq, MeasureTheory.integral_mul_const]
        have hle : ∫ v in {v : ℝ | |v| ≤ V}, (Real.cosh (2 * Real.pi * v))⁻¹ ≤ I_sech :=
          MeasureTheory.setIntegral_le_integral integrable_cosh_two_pi_inv
            (Filter.Eventually.of_forall fun v => (inv_pos.mpr (Real.cosh_pos _)).le)
        calc _ ≤ I_sech * (C_L ^ 2 * Real.exp (-2 * c₁ * (r : ℝ))) :=
              mul_le_mul_of_nonneg_right hle (by positivity)
          _ = C_L ^ 2 * Real.exp (-2 * c₁ * (r : ℝ)) * I_sech := by ring
      have h2 : ∫ v in {v : ℝ | |v| ≤ V}ᶜ, f_v v ≤
          4 * ckgFilterConst ^ 2 * (2 / Real.pi) * Real.exp (-2 * c₁ * (r : ℝ)) := by
        have heq : ∫ v in {v : ℝ | |v| ≤ V}ᶜ, f_v v =
            ∫ v in {v : ℝ | |v| ≤ V}ᶜ, (Real.cosh (2 * Real.pi * v))⁻¹ * (4 * ckgFilterConst ^ 2) :=
          MeasureTheory.setIntegral_congr_fun hS_meas.compl fun v hv => by
            dsimp only [f_v]; rw [if_neg (by simpa using hv)]
        rw [heq, MeasureTheory.integral_mul_const]
        have htail := cosh_two_pi_inv_tail_le hV_nn
        have hexp_V : Real.exp (-2 * Real.pi * V) ≤ Real.exp (-2 * c₁ * (r : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hc1_le : c₁ ≤ Real.pi * α := min_le_left _ _
          dsimp only [V]; nlinarith [Nat.cast_nonneg (α := ℝ) r]
        calc _ ≤ ((2 / Real.pi) * Real.exp (-2 * Real.pi * V)) * (4 * ckgFilterConst ^ 2) :=
              mul_le_mul_of_nonneg_right htail (by positivity)
          _ ≤ ((2 / Real.pi) * Real.exp (-2 * c₁ * (r : ℝ))) * (4 * ckgFilterConst ^ 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_V (by positivity)) (by positivity)
          _ = 4 * ckgFilterConst ^ 2 * (2 / Real.pi) * Real.exp (-2 * c₁ * (r : ℝ)) := by ring
      linarith
    have hbd_diff : ∫ p : ℝ × ℝ, ckgMuDensity p *
          (superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DB hx u p.1 p.2)) ^ 2 ≤
        Z_fac * (C_L ^ 2 * I_sech + 4 * ckgFilterConst ^ 2 * (2 / Real.pi)) *
          Real.exp (-2 * c₁ * (r : ℝ)) := by
      have h1 := MeasureTheory.integral_mono hint_diff
        ((hfv_int.mul_prod hwz_int).const_mul 2) hpt_diff_sharp
      have hpm := MeasureTheory.integral_prod_mul (μ := MeasureTheory.volume) (ν := MeasureTheory.volume) f_v wz
      rw [MeasureTheory.integral_const_mul, MeasureTheory.Measure.volume_eq_prod] at h1
      rw [hpm, hwz_val] at h1
      calc _ ≤ 2 * ((∫ v : ℝ, f_v v) * (2 * Real.sqrt (2 * Real.pi))) := h1
        _ = Z_fac * (∫ v : ℝ, f_v v) := by dsimp only [Z_fac]; ring
        _ ≤ Z_fac * ((C_L ^ 2 * I_sech + 4 * ckgFilterConst ^ 2 * (2 / Real.pi)) *
              Real.exp (-2 * c₁ * (r : ℝ))) :=
            mul_le_mul_of_nonneg_left hfv_le hZ_fac.le
        _ = Z_fac * (C_L ^ 2 * I_sech + 4 * ckgFilterConst ^ 2 * (2 / Real.pi)) *
              Real.exp (-2 * c₁ * (r : ℝ)) := by ring
    exact ⟨hint_unif, hint_diff, hbd_unif, hbd_diff⟩
  refine ⟨fun u _ => ⟨(hper_u u).1, (hper_u u).2.1⟩, ?_, ?_⟩
  · -- Sum over `u ≠ 0` and take `sqrt` (uniform)
    have hcard : ((Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0)).card : ℝ) ≤ (4 ^ q : ℝ) := by
      have h1 : (Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0)).card ≤ 4 ^ q := by
        simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin (4 ^ q))) _
      exact_mod_cast h1
    have hsum : ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
        ∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2)) ^ 2 ≤ M_unif := by
      calc _ ≤ ∑ _u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
              (Z_fac * ckgFilterConst ^ 2 * I_sech) := Finset.sum_le_sum fun u _ => (hper_u u).2.2.1
        _ = ((Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0)).card : ℝ) *
              (Z_fac * ckgFilterConst ^ 2 * I_sech) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (4 ^ q : ℝ) * (Z_fac * ckgFilterConst ^ 2 * I_sech) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = M_unif := rfl
    exact le_trans (Real.sqrt_le_sqrt hsum) (le_trans (by linarith) (le_max_left _ _))
  · -- Sum over `u ≠ 0` and take `sqrt` (exponential locality)
    have hcard : ((Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0)).card : ℝ) ≤ (4 ^ q : ℝ) := by
      have h1 : (Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0)).card ≤ 4 ^ q := by
        simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin (4 ^ q))) _
      exact_mod_cast h1
    have hsum : ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
        ∫ p : ℝ × ℝ, ckgMuDensity p *
          (superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DB hx u p.1 p.2)) ^ 2 ≤
        M_loc * Real.exp (-2 * c₁ * (r : ℝ)) := by
      calc _ ≤ ∑ _u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
              (Z_fac * (C_L ^ 2 * I_sech + 4 * ckgFilterConst ^ 2 * (2 / Real.pi)) *
                Real.exp (-2 * c₁ * (r : ℝ))) :=
            Finset.sum_le_sum fun u _ => (hper_u u).2.2.2
        _ = ((Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0)).card : ℝ) *
              (Z_fac * (C_L ^ 2 * I_sech + 4 * ckgFilterConst ^ 2 * (2 / Real.pi)) *
                Real.exp (-2 * c₁ * (r : ℝ))) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (4 ^ q : ℝ) * (Z_fac * (C_L ^ 2 * I_sech + 4 * ckgFilterConst ^ 2 * (2 / Real.pi)) *
              Real.exp (-2 * c₁ * (r : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = M_loc * Real.exp (-2 * c₁ * (r : ℝ)) := by dsimp only [M_loc]; ring
    have hsqrt_exp : Real.sqrt (Real.exp (-2 * c₁ * (r : ℝ))) = Real.exp (-c₁ * (r : ℝ)) := by
      rw [← Real.sqrt_sq (Real.exp_pos (-c₁ * (r : ℝ))).le]
      congr 1; rw [sq, ← Real.exp_add]; congr 1; ring
    have hM_nn : 0 ≤ M_loc := by positivity
    calc Real.sqrt _ ≤ Real.sqrt (M_loc * Real.exp (-2 * c₁ * (r : ℝ))) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt M_loc * Real.sqrt (Real.exp (-2 * c₁ * (r : ℝ))) := Real.sqrt_mul hM_nn _
      _ = Real.sqrt M_loc * Real.exp (-c₁ * (r : ℝ)) := by rw [hsqrt_exp]
      _ ≤ C₁ * Real.exp (-c₁ * (r : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_right _ _)) (Real.exp_pos _).le

private def ckgLRMap {n : Type*} [Fintype n] [DecidableEq n] (c : ℂ) (A B : Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun O := c • (A * O * B)
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul, smul_add]
  map_smul' r X := by
    simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm]

private lemma ckg_alphaR_eq {d q : ℕ} {Λ : Finset (Site d)}
    (M Ux : Op d q Λ) (hM : M.IsHermitian) (hUx : opNorm Ux ≤ 1) (t : ℝ) :
    alphaConj M (Complex.I * (t : ℂ)) (ckgR_op M Ux) =
      ∫ z : ℝ, (ckgGamma z : ℂ) •
        ((alphaConj M (Complex.I * (t : ℂ))
            (adFunc M (fun k => ckgFilter ckgFilterConst k z) Ux))ᴴ *
          alphaConj M (Complex.I * (t : ℂ))
            (adFunc M (fun k => ckgFilter ckgFilterConst k z) Ux)) := by
  have hc0 : 0 < ckgFilterConst := ckgFilterConst_pos
  let L := fun (s z : ℝ) =>
    alphaConj M (Complex.I * (s : ℂ)) (adFunc M (fun k => ckgFilter ckgFilterConst k z) Ux)
  have hJz_eq : ∀ z : ℝ, adFunc M (fun k => ckgFilter ckgFilterConst k z) Ux = L 0 z := fun z => by
    dsimp only [L]; simp [alphaConj_zero_time]
  unfold ckgR_op
  rw [ckgJumpHeisMap_eq_integral hM Ux 1]
  let αCLM : Op d q Λ →L[ℂ] Op d q Λ :=
    ({ toFun := fun X => alphaConj M (Complex.I * (t : ℂ)) X
       map_add' := fun a b => by unfold alphaConj; simp [Matrix.mul_add, Matrix.add_mul]
       map_smul' := fun c a => by unfold alphaConj; simp } : SuperOp d q Λ).toContinuousLinearMap
  have hint_M : MeasureTheory.Integrable (fun z : ℝ => (ckgGamma z : ℂ) •
      ((adFunc M (fun k => ckgFilter ckgFilterConst k z) Ux)ᴴ * 1 *
        adFunc M (fun k => ckgFilter ckgFilterConst k z) Ux)) := by
    have hc_L : Continuous (fun z : ℝ => L 0 z) := continuous_adFunc_ckgFilter_fixed_t hM Ux 0
    have hc_Ls : Continuous (fun z : ℝ => (L 0 z)ᴴ) := by
      simpa [Matrix.star_eq_conjTranspose] using hc_L.star
    have hc_g : Continuous (fun z : ℝ => (ckgGamma z : ℂ)) := by unfold ckgGamma; fun_prop
    have heq : (fun z : ℝ => (ckgGamma z : ℂ) •
        ((adFunc M (fun k => ckgFilter ckgFilterConst k z) Ux)ᴴ * 1 *
          adFunc M (fun k => ckgFilter ckgFilterConst k z) Ux)) =
        fun z : ℝ => (ckgGamma z : ℂ) • ((L 0 z)ᴴ * L 0 z) := by funext z; simp [hJz_eq]
    rw [heq]
    refine (integrable_ckgGamma.mul_const (ckgFilterConst ^ 2)).mono'
      (hc_g.smul (hc_Ls.mul hc_L)).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ckgGamma_pos z)]
    apply mul_le_mul_of_nonneg_left _ (ckgGamma_pos z).le
    have hMn : opNorm (L 0 z) ≤ ckgFilterConst :=
      le_trans (opNorm_alphaConj_ckgFilter_le hM Ux 0 z)
        (mul_le_of_le_one_right hc0.le hUx)
    calc opNorm ((L 0 z)ᴴ * L 0 z) ≤ opNorm (L 0 z)ᴴ * opNorm (L 0 z) := opNorm_mul_le _ _
      _ = opNorm (L 0 z) * opNorm (L 0 z) := by rw [opNorm_conjTranspose]
      _ ≤ ckgFilterConst ^ 2 := by rw [sq]; exact mul_le_mul hMn hMn (opNorm_nonneg _) hc0.le
  have hcomm := αCLM.integral_comp_comm hint_M
  change αCLM (∫ z : ℝ, _) = _
  rw [← hcomm]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  change alphaConj M (Complex.I * (t : ℂ))
      ((ckgGamma z : ℂ) • ((adFunc M (fun k => ckgFilter ckgFilterConst k z) Ux)ᴴ * 1 *
        adFunc M (fun k => ckgFilter ckgFilterConst k z) Ux)) =
    (ckgGamma z : ℂ) • ((L t z)ᴴ * L t z)
  rw [Matrix.mul_one]
  have hα_smul : ∀ (c : ℂ) (X : Op d q Λ), alphaConj M (Complex.I * (t : ℂ)) (c • X) =
      c • alphaConj M (Complex.I * (t : ℂ)) X := fun c X => by unfold alphaConj; simp
  rw [hα_smul]
  congr 1
  have hU := matExp_imag_isUnitary hM t
  have hinv : matExp ((-(Complex.I * (t : ℂ))) • M) = (matExp ((Complex.I * (t : ℂ)) • M))ᴴ := by
    have hneg : -(Complex.I * (t : ℂ)) = star (Complex.I * (t : ℂ)) := by simp
    rw [hneg]
    rw [matExp_smul_eq_fromEig hM, matExp_smul_eq_fromEig hM]
    unfold fromEig
    change _ = ((hM.eigenvectorUnitary : Op d q Λ) * _ * (hM.eigenvectorUnitary : Op d q Λ)ᴴ)ᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    congr 2
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq, Complex.star_def,
        ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
    · simp [hij, Ne.symm hij]
  have hmul : ∀ X Y : Op d q Λ, alphaConj M (Complex.I * (t : ℂ)) (X * Y) =
      alphaConj M (Complex.I * (t : ℂ)) X * alphaConj M (Complex.I * (t : ℂ)) Y := by
    intro X Y; unfold alphaConj
    rw [hinv]
    calc matExp ((Complex.I * (t : ℂ)) • M) * (X * Y) * (matExp ((Complex.I * (t : ℂ)) • M))ᴴ
        = matExp ((Complex.I * (t : ℂ)) • M) * X * 1 * Y * (matExp ((Complex.I * (t : ℂ)) • M))ᴴ := by
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = matExp ((Complex.I * (t : ℂ)) • M) * X *
            ((matExp ((Complex.I * (t : ℂ)) • M))ᴴ * matExp ((Complex.I * (t : ℂ)) • M)) * Y *
            (matExp ((Complex.I * (t : ℂ)) • M))ᴴ := by rw [hU.1]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hconj : ∀ X : Op d q Λ, alphaConj M (Complex.I * (t : ℂ)) Xᴴ =
      (alphaConj M (Complex.I * (t : ℂ)) X)ᴴ := by
    intro X; unfold alphaConj
    rw [hinv]
    change _ = (matExp ((Complex.I * (t : ℂ)) • M) * X * (matExp ((Complex.I * (t : ℂ)) • M))ᴴ)ᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [hmul, hconj]

private lemma ckg_Hc_unif_bound {d q : ℕ} {Λ : Finset (Site d)}
    (FA : ClassicalFourierInputs) (M Ux : Op d q Λ) (hM : M.IsHermitian) (hUx : opNorm Ux ≤ 1)
    (C_lip1 : ℝ) (hlip1 : 0 < C_lip1)
    (hMn : ∀ t z : ℝ,
      opNorm (alphaConj M (Complex.I * (t : ℂ))
        (adFunc M (fun k => ckgFilter ckgFilterConst k z) Ux)) ≤ ckgFilterConst)
    (hMlip : ∀ t z : ℝ, |t| ≤ 1 →
      opNorm (alphaConj M (Complex.I * (t : ℂ))
          (adFunc M (fun k => ckgFilter ckgFilterConst k z) Ux) -
        alphaConj M (Complex.I * ((-t : ℝ) : ℂ))
          (adFunc M (fun k => ckgFilter ckgFilterConst k z) Ux)) ≤ C_lip1 * (1 + |z|) * |t|)
    (hRM_norm : opNorm (ckgR_op M Ux) ≤ ckgFilterConst ^ 2 * Real.sqrt (2 * Real.pi)) :
    opNorm (ckgHc_op M Ux) ≤
      (2 * ckgFilterConst * C_lip1 * (∫ z : ℝ, ckgGamma z * (1 + |z|))) / Real.pi +
      (4 * ckgFilterConst ^ 2 * Real.sqrt (2 * Real.pi)) / Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc0 : 0 < ckgFilterConst := ckgFilterConst_pos
  let I_glin : ℝ := ∫ z : ℝ, ckgGamma z * (1 + |z|)
  have hI_glin_nn : 0 ≤ I_glin :=
    MeasureTheory.integral_nonneg fun z => mul_nonneg (ckgGamma_pos z).le (by positivity)
  let I_g : ℝ := Real.sqrt (2 * Real.pi)
  have hI_g_pos : 0 < I_g := by positivity
  let L := fun (s z : ℝ) =>
    alphaConj M (Complex.I * (s : ℂ)) (adFunc M (fun k => ckgFilter ckgFilterConst k z) Ux)
  unfold ckgHc_op
  rw [adFunc_tanh_eq_integral FA hM]
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ht; by_cases h1 : t ≤ 1
      · exact Or.inl ⟨ht, h1⟩
      · exact Or.inr (lt_of_not_ge h1)
    · rintro (⟨h1, _⟩ | h1) <;> linarith
  have hint := ckgHc_integrable_time hM (ckgR_op M Ux)
  have hdisj_io : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) :=
    Set.disjoint_left.mpr fun t h1 h2 => by
      simp only [Set.mem_Ioc, Set.mem_Ioi] at h1 h2; linarith
  rw [hunion, MeasureTheory.setIntegral_union hdisj_io measurableSet_Ioi
    (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
  have hpart_small : opNorm (∫ t in Set.Ioc (0 : ℝ) 1,
      ((Real.sinh (2 * Real.pi * t))⁻¹ : ℂ) •
        (alphaConj M (Complex.I * (t : ℂ)) (ckgR_op M Ux) -
          alphaConj M (-(Complex.I * (t : ℂ))) (ckgR_op M Ux))) ≤
      (2 * ckgFilterConst * C_lip1 * I_glin) / Real.pi := by
    refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) ?_
    have hdom : MeasureTheory.IntegrableOn
        (fun _ : ℝ => (2 * ckgFilterConst * C_lip1 * I_glin) / Real.pi)
        (Set.Ioc (0 : ℝ) 1) := MeasureTheory.integrableOn_const (by simp)
    have hle := MeasureTheory.setIntegral_mono_on (hint.mono_set Set.Ioc_subset_Ioi_self).norm
      hdom measurableSet_Ioc (fun t ht => by
        have ht0 : 0 < t := ht.1
        have ht1 : t ≤ 1 := ht.2
        have ht_abs : |t| ≤ 1 := by rw [abs_of_pos ht0]; exact ht1
        have hsh_pos : 0 < Real.sinh (2 * Real.pi * t) :=
          lt_of_lt_of_le (by positivity) (sinh_two_pi_ge_linear ht0.le)
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsh_pos]
        have hneg_eq : alphaConj M (-(Complex.I * (t : ℂ))) (ckgR_op M Ux) =
            alphaConj M (Complex.I * ((-t : ℝ) : ℂ)) (ckgR_op M Ux) := by
          congr 1; push_cast; ring
        rw [hneg_eq, ckg_alphaR_eq M Ux hM hUx t, ckg_alphaR_eq M Ux hM hUx (-t)]
        have hint_Lz : ∀ s : ℝ, MeasureTheory.Integrable (fun z : ℝ =>
            (ckgGamma z : ℂ) • ((L s z)ᴴ * L s z)) := fun s => by
          have hc : Continuous (fun z : ℝ => L s z) :=
            continuous_adFunc_ckgFilter_fixed_t hM Ux s
          have hcs : Continuous (fun z : ℝ => (L s z)ᴴ) := by
            simpa [Matrix.star_eq_conjTranspose] using hc.star
          have hcg : Continuous (fun z : ℝ => (ckgGamma z : ℂ)) := by unfold ckgGamma; fun_prop
          refine (integrable_ckgGamma.mul_const (ckgFilterConst ^ 2)).mono'
            (hcg.smul (hcs.mul hc)).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ckgGamma_pos z)]
          apply mul_le_mul_of_nonneg_left _ (ckgGamma_pos z).le
          calc opNorm ((L s z)ᴴ * L s z) ≤ opNorm (L s z)ᴴ * opNorm (L s z) := opNorm_mul_le _ _
            _ = opNorm (L s z) * opNorm (L s z) := by rw [opNorm_conjTranspose]
            _ ≤ ckgFilterConst ^ 2 := by rw [sq]; exact mul_le_mul (hMn s z) (hMn s z) (opNorm_nonneg _) hc0.le
        rw [← MeasureTheory.integral_sub (hint_Lz t) (hint_Lz (-t))]
        have hdiff_R : opNorm (∫ z : ℝ,
            ((ckgGamma z : ℂ) • ((L t z)ᴴ * L t z) - (ckgGamma z : ℂ) • ((L (-t) z)ᴴ * L (-t) z))) ≤
            2 * ckgFilterConst * C_lip1 * t * I_glin := by
          refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) ?_
          have hdom_z := integrable_ckgGamma_mul_lin.const_mul (2 * ckgFilterConst * C_lip1 * t)
          have hsub_int : MeasureTheory.Integrable (fun z : ℝ =>
              (ckgGamma z : ℂ) • ((L t z)ᴴ * L t z) - (ckgGamma z : ℂ) • ((L (-t) z)ᴴ * L (-t) z)) :=
            (hint_Lz t).sub (hint_Lz (-t))
          have hz_le := MeasureTheory.integral_mono hsub_int.norm hdom_z
            (fun z => by
              dsimp only
              rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (ckgGamma_pos z)]
              have hdec : (L t z)ᴴ * L t z - (L (-t) z)ᴴ * L (-t) z =
                  (L t z - L (-t) z)ᴴ * L t z + (L (-t) z)ᴴ * (L t z - L (-t) z) := by
                rw [Matrix.conjTranspose_sub]; simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
              have hlip_z := hMlip t z ht_abs
              rw [abs_of_pos ht0] at hlip_z
              have hbd_z : opNorm ((L t z)ᴴ * L t z - (L (-t) z)ᴴ * L (-t) z) ≤
                  2 * ckgFilterConst * (C_lip1 * (1 + |z|) * t) := by
                rw [hdec]
                calc opNorm _ ≤ opNorm ((L t z - L (-t) z)ᴴ * L t z) +
                        opNorm ((L (-t) z)ᴴ * (L t z - L (-t) z)) := opNorm_add_le _ _
                  _ ≤ opNorm (L t z - L (-t) z)ᴴ * opNorm (L t z) +
                      opNorm (L (-t) z)ᴴ * opNorm (L t z - L (-t) z) :=
                      add_le_add (opNorm_mul_le _ _) (opNorm_mul_le _ _)
                  _ ≤ opNorm (L t z - L (-t) z) * ckgFilterConst +
                      ckgFilterConst * opNorm (L t z - L (-t) z) := by
                      rw [opNorm_conjTranspose, opNorm_conjTranspose]
                      exact add_le_add
                        (mul_le_mul_of_nonneg_left (hMn t z) (opNorm_nonneg _))
                        (mul_le_mul_of_nonneg_right (hMn (-t) z) (opNorm_nonneg _))
                  _ = 2 * ckgFilterConst * opNorm (L t z - L (-t) z) := by ring
                  _ ≤ 2 * ckgFilterConst * (C_lip1 * (1 + |z|) * t) :=
                      mul_le_mul_of_nonneg_left hlip_z (by positivity)
              calc ckgGamma z * opNorm ((L t z)ᴴ * L t z - (L (-t) z)ᴴ * L (-t) z)
                  ≤ ckgGamma z * (2 * ckgFilterConst * (C_lip1 * (1 + |z|) * t)) :=
                    mul_le_mul_of_nonneg_left hbd_z (ckgGamma_pos z).le
                _ = 2 * ckgFilterConst * C_lip1 * t * (ckgGamma z * (1 + |z|)) := by ring)
          rw [MeasureTheory.integral_const_mul] at hz_le
          exact hz_le
        have hinv_le : (Real.sinh (2 * Real.pi * t))⁻¹ ≤ (Real.pi * t)⁻¹ :=
          inv_anti₀ (by positivity) (sinh_two_pi_ge_linear ht0.le)
        calc (Real.sinh (2 * Real.pi * t))⁻¹ * opNorm (∫ z : ℝ, _)
            ≤ (Real.pi * t)⁻¹ * (2 * ckgFilterConst * C_lip1 * t * I_glin) :=
              mul_le_mul hinv_le hdiff_R (opNorm_nonneg _) (by positivity)
          _ = (2 * ckgFilterConst * C_lip1 * I_glin) / Real.pi := by
              have hpi_ne : Real.pi ≠ 0 := hpi.ne'
              have ht_ne : t ≠ 0 := ht0.ne'
              field_simp [hpi_ne, ht_ne])
    have hconst_val : ∫ _t in Set.Ioc (0 : ℝ) 1,
        (2 * ckgFilterConst * C_lip1 * I_glin) / Real.pi =
        (2 * ckgFilterConst * C_lip1 * I_glin) / Real.pi := by
      rw [MeasureTheory.setIntegral_const]
      simp [Real.volume_Ioc]
    exact le_trans hle hconst_val.le
  have hpart_large : opNorm (∫ t in Set.Ioi (1 : ℝ),
      ((Real.sinh (2 * Real.pi * t))⁻¹ : ℂ) •
        (alphaConj M (Complex.I * (t : ℂ)) (ckgR_op M Ux) -
          alphaConj M (-(Complex.I * (t : ℂ))) (ckgR_op M Ux))) ≤
      (4 * ckgFilterConst ^ 2 * I_g) / Real.pi := by
    refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) ?_
    have hexp_int : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-(2 * Real.pi) * t))
        (Set.Ioi 1) := integrableOn_exp_mul_Ioi (by linarith) 1
    have hle := MeasureTheory.setIntegral_mono_on
      (hint.mono_set (Set.Ioi_subset_Ioi zero_le_one)).norm
      (hexp_int.const_mul (8 * (ckgFilterConst ^ 2 * I_g))) measurableSet_Ioi (fun t ht => by
        have ht1 : 1 ≤ t := (Set.mem_Ioi.mp ht).le
        have hsh_pos : 0 < Real.sinh (2 * Real.pi * t) :=
          lt_of_lt_of_le (by positivity) (sinh_two_pi_ge_exp ht1)
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsh_pos]
        have hinv_le : (Real.sinh (2 * Real.pi * t))⁻¹ ≤ 4 * Real.exp (-(2 * Real.pi) * t) := by
          have h1 := inv_anti₀ (by positivity) (sinh_two_pi_ge_exp ht1)
          have heq : ((1 / 4 : ℝ) * Real.exp (2 * Real.pi * t))⁻¹ =
              4 * Real.exp (-(2 * Real.pi) * t) := by
            rw [mul_inv, inv_div, div_one, ← Real.exp_neg]; congr 2; ring
          rwa [heq] at h1
        have hdiff_le : opNorm (alphaConj M (Complex.I * (t : ℂ)) (ckgR_op M Ux) -
            alphaConj M (-(Complex.I * (t : ℂ))) (ckgR_op M Ux)) ≤ 2 * (ckgFilterConst ^ 2 * I_g) := by
          have hneg_eq : alphaConj M (-(Complex.I * (t : ℂ))) (ckgR_op M Ux) =
              alphaConj M (Complex.I * ((-t : ℝ) : ℂ)) (ckgR_op M Ux) := by
            congr 1; push_cast; ring
          rw [hneg_eq]
          calc opNorm _ ≤ opNorm (alphaConj M (Complex.I * (t : ℂ)) (ckgR_op M Ux)) +
                  opNorm (alphaConj M (Complex.I * ((-t : ℝ) : ℂ)) (ckgR_op M Ux)) := opNorm_sub_le _ _
            _ ≤ opNorm (ckgR_op M Ux) + opNorm (ckgR_op M Ux) :=
                add_le_add (opNorm_alphaConj_imag_le hM t _) (opNorm_alphaConj_imag_le hM (-t) _)
            _ ≤ 2 * (ckgFilterConst ^ 2 * I_g) := by linarith
        calc (Real.sinh (2 * Real.pi * t))⁻¹ * opNorm _
            ≤ (4 * Real.exp (-(2 * Real.pi) * t)) * (2 * (ckgFilterConst ^ 2 * I_g)) :=
              mul_le_mul hinv_le hdiff_le (opNorm_nonneg _) (by positivity)
          _ = 8 * (ckgFilterConst ^ 2 * I_g) * Real.exp (-(2 * Real.pi) * t) := by ring)
    rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (a := -(2 * Real.pi)) (by linarith) 1] at hle
    have hexp_le1 : Real.exp (-(2 * Real.pi) * 1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hval : 8 * (ckgFilterConst ^ 2 * I_g) * (-Real.exp (-(2 * Real.pi) * 1) / -(2 * Real.pi)) ≤
        (4 * ckgFilterConst ^ 2 * I_g) / Real.pi := by
      have hrew : 8 * (ckgFilterConst ^ 2 * I_g) * (-Real.exp (-(2 * Real.pi) * 1) / -(2 * Real.pi)) =
          ((4 * ckgFilterConst ^ 2 * I_g) / Real.pi) * Real.exp (-(2 * Real.pi) * 1) := by
        have hpi_ne : Real.pi ≠ 0 := hpi.ne'; field_simp [hpi_ne]; ring
      rw [hrew]
      exact mul_le_of_le_one_right (by positivity) hexp_le1
    exact le_trans hle hval
  exact le_trans (opNorm_add_le _ _) (add_le_add hpart_small hpart_large)

set_option maxHeartbeats 600000 in
private lemma ckg_Hc_diff_bound {d q : ℕ} {Λ : Finset (Site d)}
    (FA : ClassicalFourierInputs) (D DB Ux : Op d q Λ)
    (hD_herm : D.IsHermitian) (hDB_herm : DB.IsHermitian) (hUx : opNorm Ux ≤ 1)
    (C_L v_L c_L C_lip1 C_lip2 : ℝ)
    (hC_L : 0 < C_L) (hv_L : 0 < v_L) (hc_L : 0 < c_L) (hlip1 : 0 < C_lip1) (hlip2 : 0 < C_lip2)
    (r : ℕ)
    (hL_unif : ∀ t z : ℝ,
      opNorm (alphaConj D (Complex.I * (t : ℂ))
          (adFunc D (fun k => ckgFilter ckgFilterConst k z) Ux)) ≤ ckgFilterConst ∧
      opNorm (alphaConj DB (Complex.I * (t : ℂ))
          (adFunc DB (fun k => ckgFilter ckgFilterConst k z) Ux)) ≤ ckgFilterConst)
    (hL_cut : ∀ t z : ℝ,
      opNorm (alphaConj D (Complex.I * (t : ℂ))
          (adFunc D (fun k => ckgFilter ckgFilterConst k z) Ux) -
        alphaConj DB (Complex.I * (t : ℂ))
          (adFunc DB (fun k => ckgFilter ckgFilterConst k z) Ux)) ≤
        C_L * (1 + |t|) * Real.exp (v_L * |t| - c_L * (r : ℝ)))
    (hL_lip : ∀ t z : ℝ, |t| ≤ 1 →
      opNorm (alphaConj D (Complex.I * (t : ℂ))
          (adFunc D (fun k => ckgFilter ckgFilterConst k z) Ux) -
        alphaConj D (Complex.I * ((-t : ℝ) : ℂ))
          (adFunc D (fun k => ckgFilter ckgFilterConst k z) Ux)) ≤ C_lip1 * (1 + |z|) * |t| ∧
      opNorm (alphaConj DB (Complex.I * (t : ℂ))
          (adFunc DB (fun k => ckgFilter ckgFilterConst k z) Ux) -
        alphaConj DB (Complex.I * ((-t : ℝ) : ℂ))
          (adFunc DB (fun k => ckgFilter ckgFilterConst k z) Ux)) ≤ C_lip1 * (1 + |z|) * |t| ∧
      opNorm ((alphaConj D (Complex.I * (t : ℂ))
          (adFunc D (fun k => ckgFilter ckgFilterConst k z) Ux) -
        alphaConj DB (Complex.I * (t : ℂ))
          (adFunc DB (fun k => ckgFilter ckgFilterConst k z) Ux)) -
        (alphaConj D (Complex.I * ((-t : ℝ) : ℂ))
          (adFunc D (fun k => ckgFilter ckgFilterConst k z) Ux) -
        alphaConj DB (Complex.I * ((-t : ℝ) : ℂ))
          (adFunc DB (fun k => ckgFilter ckgFilterConst k z) Ux))) ≤
        C_lip2 * (1 + |z|) * |t| * Real.exp (-c_L * (r : ℝ)))
    (hRD_norm : opNorm (ckgR_op D Ux) ≤ ckgFilterConst ^ 2 * Real.sqrt (2 * Real.pi))
    (hRDB_norm : opNorm (ckgR_op DB Ux) ≤ ckgFilterConst ^ 2 * Real.sqrt (2 * Real.pi))
    (hHcD_norm : opNorm (ckgHc_op D Ux) ≤
      (2 * ckgFilterConst * C_lip1 * (∫ z : ℝ, ckgGamma z * (1 + |z|))) / Real.pi +
      (4 * ckgFilterConst ^ 2 * Real.sqrt (2 * Real.pi)) / Real.pi)
    (hHcDB_norm : opNorm (ckgHc_op DB Ux) ≤
      (2 * ckgFilterConst * C_lip1 * (∫ z : ℝ, ckgGamma z * (1 + |z|))) / Real.pi +
      (4 * ckgFilterConst ^ 2 * Real.sqrt (2 * Real.pi)) / Real.pi) :
    let I_glin : ℝ := ∫ z : ℝ, ckgGamma z * (1 + |z|)
    let I_g : ℝ := Real.sqrt (2 * Real.pi)
    let M_Hc : ℝ := (2 * ckgFilterConst * C_lip1 * I_glin) / Real.pi +
      (4 * ckgFilterConst ^ 2 * I_g) / Real.pi
    let α : ℝ := c_L / (2 * (v_L + 1))
    let c₂ : ℝ := min (2 * Real.pi * α) (c_L / 2)
    let r_thr : ℕ := Nat.ceil (1 / α)
    let K_Hc_small : ℝ := (2 * ckgFilterConst * C_lip2 +
      2 * C_lip1 * (2 * C_L * Real.exp v_L)) * I_glin / Real.pi
    let K_Hc_mid : ℝ := (8 * ckgFilterConst * C_L * I_g) * (2 / Real.pi)
    let K_Hc_tail : ℝ := (8 * ckgFilterConst ^ 2 * I_g) * (2 / Real.pi)
    let M_Hc_loc : ℝ := max (2 * M_Hc * Real.exp (c₂ * (r_thr : ℝ)))
      (K_Hc_small + K_Hc_mid + K_Hc_tail)
    opNorm (ckgHc_op D Ux - ckgHc_op DB Ux) ≤ M_Hc_loc * Real.exp (-c₂ * (r : ℝ)) := by
  intro I_glin I_g M_Hc α c₂ r_thr K_Hc_small K_Hc_mid K_Hc_tail M_Hc_loc
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc0 : 0 < ckgFilterConst := ckgFilterConst_pos
  have hI_glin_nn : 0 ≤ I_glin :=
    MeasureTheory.integral_nonneg fun z => mul_nonneg (ckgGamma_pos z).le (by positivity)
  have hI_g_pos : 0 < I_g := by positivity
  have hM_Hc_nn : 0 ≤ M_Hc := by positivity
  have hα : 0 < α := by positivity
  have hc₂ : 0 < c₂ := lt_min (by positivity) (half_pos hc_L)
  let L := fun (M : Op d q Λ) (t z : ℝ) =>
    alphaConj M (Complex.I * (t : ℂ)) (adFunc M (fun k => ckgFilter ckgFilterConst k z) Ux)
  by_cases hr_small : r < r_thr
  · have htriv : opNorm (ckgHc_op D Ux - ckgHc_op DB Ux) ≤ 2 * M_Hc :=
      le_trans (opNorm_sub_le _ _) (by linarith)
    have hr_le : (r : ℝ) ≤ (r_thr : ℝ) := by exact_mod_cast hr_small.le
    have hexp_ge : 1 ≤ Real.exp (c₂ * (r_thr : ℝ)) * Real.exp (-c₂ * (r : ℝ)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    calc opNorm (ckgHc_op D Ux - ckgHc_op DB Ux)
        ≤ 2 * M_Hc := htriv
      _ ≤ 2 * M_Hc * (Real.exp (c₂ * (r_thr : ℝ)) * Real.exp (-c₂ * (r : ℝ))) :=
          le_mul_of_one_le_right (by positivity) hexp_ge
      _ = (2 * M_Hc * Real.exp (c₂ * (r_thr : ℝ))) * Real.exp (-c₂ * (r : ℝ)) := by ring
      _ ≤ M_Hc_loc * Real.exp (-c₂ * (r : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · push Not at hr_small
    let T : ℝ := α * (r : ℝ)
    have hT_ge1 : 1 ≤ T := by
      have h1 : 1 / α ≤ (r_thr : ℝ) := Nat.le_ceil (1 / α)
      have h2 : (r_thr : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_small
      have h3 : 1 / α ≤ (r : ℝ) := le_trans h1 h2
      dsimp only [T]; rw [div_le_iff₀ hα] at h3; linarith
    unfold ckgHc_op
    rw [adFunc_tanh_eq_integral FA hD_herm, adFunc_tanh_eq_integral FA hDB_herm]
    have hintD := ckgHc_integrable_time hD_herm (ckgR_op D Ux)
    have hintDB := ckgHc_integrable_time hDB_herm (ckgR_op DB Ux)
    rw [← MeasureTheory.integral_sub hintD hintDB]
    let fdiff : ℝ → Op d q Λ := fun t =>
      ((Real.sinh (2 * Real.pi * t))⁻¹ : ℂ) •
        (alphaConj D (Complex.I * (t : ℂ)) (ckgR_op D Ux) -
          alphaConj D (-(Complex.I * (t : ℂ))) (ckgR_op D Ux)) -
      ((Real.sinh (2 * Real.pi * t))⁻¹ : ℂ) •
        (alphaConj DB (Complex.I * (t : ℂ)) (ckgR_op DB Ux) -
          alphaConj DB (-(Complex.I * (t : ℂ))) (ckgR_op DB Ux))
    have hint_f : MeasureTheory.IntegrableOn fdiff (Set.Ioi 0) := hintD.sub hintDB
    have hsplit3 : Set.Ioi (0 : ℝ) = (Set.Ioc (0 : ℝ) 1 ∪ Set.Ioc (1 : ℝ) T) ∪ Set.Ioi T := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro ht; by_cases h1 : t ≤ 1
        · exact Or.inl (Or.inl ⟨ht, h1⟩)
        · by_cases h2 : t ≤ T
          · exact Or.inl (Or.inr ⟨lt_of_not_ge h1, h2⟩)
          · exact Or.inr (lt_of_not_ge h2)
      · rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | h1) <;> linarith
    have hd1 : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioc (1 : ℝ) T) :=
      Set.disjoint_left.mpr fun t h1 h2 => by
        simp only [Set.mem_Ioc] at h1 h2; linarith
    have hd2 : Disjoint (Set.Ioc (0 : ℝ) 1 ∪ Set.Ioc (1 : ℝ) T) (Set.Ioi T) :=
      Set.disjoint_left.mpr fun t h1 h2 => by
        simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi] at h1 h2
        rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
    have hsub1 : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi 0 := Set.Ioc_subset_Ioi_self
    have hsub2 : Set.Ioc (1 : ℝ) T ⊆ Set.Ioi 0 := fun t ht => lt_trans zero_lt_one ht.1
    have hsub3 : Set.Ioi T ⊆ Set.Ioi 0 := Set.Ioi_subset_Ioi (by linarith)
    change opNorm (∫ t in Set.Ioi (0 : ℝ), fdiff t) ≤ _
    rw [hsplit3, MeasureTheory.setIntegral_union hd2 measurableSet_Ioi
      ((hint_f.mono_set hsub1).union (hint_f.mono_set hsub2)) (hint_f.mono_set hsub3),
      MeasureTheory.setIntegral_union hd1 measurableSet_Ioc
        (hint_f.mono_set hsub1) (hint_f.mono_set hsub2)]
    have hint_Lz : ∀ (M : Op d q Λ), M.IsHermitian → (∀ z : ℝ, opNorm (L M 0 z) ≤ ckgFilterConst) →
        ∀ s : ℝ, (∀ z : ℝ, opNorm (L M s z) ≤ ckgFilterConst) →
        MeasureTheory.Integrable (fun z : ℝ => (ckgGamma z : ℂ) • ((L M s z)ᴴ * L M s z)) := by
      intro M hM _ s hMs
      have hc : Continuous (fun z : ℝ => L M s z) :=
        continuous_adFunc_ckgFilter_fixed_t hM Ux s
      have hcs : Continuous (fun z : ℝ => (L M s z)ᴴ) := by
        simpa [Matrix.star_eq_conjTranspose] using hc.star
      have hcg : Continuous (fun z : ℝ => (ckgGamma z : ℂ)) := by unfold ckgGamma; fun_prop
      refine (integrable_ckgGamma.mul_const (ckgFilterConst ^ 2)).mono'
        (hcg.smul (hcs.mul hc)).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ckgGamma_pos z)]
      apply mul_le_mul_of_nonneg_left _ (ckgGamma_pos z).le
      calc opNorm ((L M s z)ᴴ * L M s z) ≤ opNorm (L M s z)ᴴ * opNorm (L M s z) := opNorm_mul_le _ _
        _ = opNorm (L M s z) * opNorm (L M s z) := by rw [opNorm_conjTranspose]
        _ ≤ ckgFilterConst ^ 2 := by rw [sq]; exact mul_le_mul (hMs z) (hMs z) (opNorm_nonneg _) hc0.le
    have hI1 : opNorm (∫ t in Set.Ioc (0 : ℝ) 1, fdiff t) ≤
        K_Hc_small * Real.exp (-c₂ * (r : ℝ)) := by
      refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) ?_
      have hdom : MeasureTheory.IntegrableOn
          (fun _ : ℝ => K_Hc_small * Real.exp (-c₂ * (r : ℝ))) (Set.Ioc 0 1) :=
        MeasureTheory.integrableOn_const (by simp)
      have hle := MeasureTheory.setIntegral_mono_on (hint_f.mono_set hsub1).norm hdom
        measurableSet_Ioc (fun t ht => by
          have ht0 : 0 < t := ht.1
          have ht1 : t ≤ 1 := ht.2
          have ht_abs : |t| ≤ 1 := by rw [abs_of_pos ht0]; exact ht1
          have hsh_pos : 0 < Real.sinh (2 * Real.pi * t) :=
            lt_of_lt_of_le (by positivity) (sinh_two_pi_ge_linear ht0.le)
          dsimp only [fdiff]
          rw [← smul_sub, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hsh_pos]
          have hnegD : alphaConj D (-(Complex.I * (t : ℂ))) (ckgR_op D Ux) =
              alphaConj D (Complex.I * ((-t : ℝ) : ℂ)) (ckgR_op D Ux) := by congr 1; push_cast; ring
          have hnegDB : alphaConj DB (-(Complex.I * (t : ℂ))) (ckgR_op DB Ux) =
              alphaConj DB (Complex.I * ((-t : ℝ) : ℂ)) (ckgR_op DB Ux) := by congr 1; push_cast; ring
          rw [hnegD, hnegDB, ckg_alphaR_eq D Ux hD_herm hUx t, ckg_alphaR_eq D Ux hD_herm hUx (-t),
            ckg_alphaR_eq DB Ux hDB_herm hUx t, ckg_alphaR_eq DB Ux hDB_herm hUx (-t)]
          have hi1 := hint_Lz D hD_herm (fun z => (hL_unif 0 z).1) t (fun z => (hL_unif t z).1)
          have hi2 := hint_Lz D hD_herm (fun z => (hL_unif 0 z).1) (-t) (fun z => (hL_unif (-t) z).1)
          have hi3 := hint_Lz DB hDB_herm (fun z => (hL_unif 0 z).2) t (fun z => (hL_unif t z).2)
          have hi4 := hint_Lz DB hDB_herm (fun z => (hL_unif 0 z).2) (-t) (fun z => (hL_unif (-t) z).2)
          have hi12 : MeasureTheory.Integrable (fun z : ℝ =>
              (ckgGamma z : ℂ) • ((L D t z)ᴴ * L D t z) -
              (ckgGamma z : ℂ) • ((L D (-t) z)ᴴ * L D (-t) z)) := hi1.sub hi2
          have hi34 : MeasureTheory.Integrable (fun z : ℝ =>
              (ckgGamma z : ℂ) • ((L DB t z)ᴴ * L DB t z) -
              (ckgGamma z : ℂ) • ((L DB (-t) z)ᴴ * L DB (-t) z)) := hi3.sub hi4
          have hi1234 : MeasureTheory.Integrable (fun z : ℝ =>
              ((ckgGamma z : ℂ) • ((L D t z)ᴴ * L D t z) -
                (ckgGamma z : ℂ) • ((L D (-t) z)ᴴ * L D (-t) z)) -
              ((ckgGamma z : ℂ) • ((L DB t z)ᴴ * L DB t z) -
                (ckgGamma z : ℂ) • ((L DB (-t) z)ᴴ * L DB (-t) z))) := hi12.sub hi34
          rw [← MeasureTheory.integral_sub hi1 hi2, ← MeasureTheory.integral_sub hi3 hi4,
            ← MeasureTheory.integral_sub hi12 hi34]
          have hdom_z := integrable_ckgGamma_mul_lin.const_mul
            ((2 * ckgFilterConst * C_lip2 + 2 * C_lip1 * (2 * C_L * Real.exp v_L)) *
              t * Real.exp (-c₂ * (r : ℝ)))
          have hz_le : opNorm (∫ z : ℝ,
              (((ckgGamma z : ℂ) • ((L D t z)ᴴ * L D t z) -
                (ckgGamma z : ℂ) • ((L D (-t) z)ᴴ * L D (-t) z)) -
              ((ckgGamma z : ℂ) • ((L DB t z)ᴴ * L DB t z) -
                (ckgGamma z : ℂ) • ((L DB (-t) z)ᴴ * L DB (-t) z)))) ≤
              (2 * ckgFilterConst * C_lip2 + 2 * C_lip1 * (2 * C_L * Real.exp v_L)) *
                t * Real.exp (-c₂ * (r : ℝ)) * I_glin := by
            refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) ?_
            have hmono := MeasureTheory.integral_mono hi1234.norm hdom_z
              (fun z => by
                dsimp only
                rw [← smul_sub, ← smul_sub, ← smul_sub, norm_smul, Complex.norm_real,
                  Real.norm_eq_abs, abs_of_pos (ckgGamma_pos z)]
                set A₁ := L D t z
                set A₂ := L D (-t) z
                set B₁ := L DB t z
                set B₂ := L DB (-t) z
                have hident_gen : ∀ (X₁ X₂ Y₁ Y₂ : Op d q Λ),
                    (X₁ᴴ * X₁ - X₂ᴴ * X₂) - (Y₁ᴴ * Y₁ - Y₂ᴴ * Y₂) =
                    ((X₁ - Y₁) - (X₂ - Y₂))ᴴ * X₁ + (X₂ - Y₂)ᴴ * (X₁ - X₂) +
                    Y₁ᴴ * ((X₁ - Y₁) - (X₂ - Y₂)) + (Y₁ - Y₂)ᴴ * (X₂ - Y₂) := by
                  intro X₁ X₂ Y₁ Y₂
                  simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
                  abel
                have hident := hident_gen A₁ A₂ B₁ B₂
                have hδ_le : opNorm ((A₁ - B₁) - (A₂ - B₂)) ≤
                    C_lip2 * (1 + |z|) * t * Real.exp (-c₂ * (r : ℝ)) := by
                  have h := (hL_lip t z ht_abs).2.2
                  rw [abs_of_pos ht0] at h
                  refine le_trans h (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
                  have hc2_le : c₂ ≤ c_L / 2 := min_le_right _ _
                  nlinarith [Nat.cast_nonneg (α := ℝ) r]
                have hA2B2 : opNorm (A₂ - B₂) ≤ 2 * C_L * Real.exp v_L * Real.exp (-c₂ * (r : ℝ)) := by
                  have h := hL_cut (-t) z
                  rw [abs_neg, abs_of_pos ht0] at h
                  have h1 : 1 + t ≤ 2 := by linarith
                  have h2 : Real.exp (v_L * t - c_L * (r : ℝ)) ≤
                      Real.exp v_L * Real.exp (-c₂ * (r : ℝ)) := by
                    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
                    have hc2_le : c₂ ≤ c_L / 2 := min_le_right _ _
                    nlinarith [Nat.cast_nonneg (α := ℝ) r]
                  calc opNorm (A₂ - B₂) ≤ C_L * (1 + t) * Real.exp (v_L * t - c_L * (r : ℝ)) := h
                    _ ≤ C_L * 2 * (Real.exp v_L * Real.exp (-c₂ * (r : ℝ))) :=
                        mul_le_mul (mul_le_mul_of_nonneg_left h1 hC_L.le) h2
                          (Real.exp_pos _).le (by positivity)
                    _ = 2 * C_L * Real.exp v_L * Real.exp (-c₂ * (r : ℝ)) := by ring
                have hA12 : opNorm (A₁ - A₂) ≤ C_lip1 * (1 + |z|) * t := by
                  have h := (hL_lip t z ht_abs).1; rwa [abs_of_pos ht0] at h
                have hB12 : opNorm (B₁ - B₂) ≤ C_lip1 * (1 + |z|) * t := by
                  have h := (hL_lip t z ht_abs).2.1; rwa [abs_of_pos ht0] at h
                have ht1_bd : opNorm (((A₁ - B₁) - (A₂ - B₂))ᴴ * A₁) ≤
                    ckgFilterConst * (C_lip2 * (1 + |z|) * t * Real.exp (-c₂ * (r : ℝ))) := by
                  calc _ ≤ opNorm ((A₁ - B₁) - (A₂ - B₂))ᴴ * opNorm A₁ := opNorm_mul_le _ _
                    _ = opNorm ((A₁ - B₁) - (A₂ - B₂)) * opNorm A₁ := by rw [opNorm_conjTranspose]
                    _ ≤ (C_lip2 * (1 + |z|) * t * Real.exp (-c₂ * (r : ℝ))) * ckgFilterConst :=
                        mul_le_mul hδ_le (hL_unif t z).1 (opNorm_nonneg _) (by positivity)
                    _ = _ := by ring
                have ht2_bd : opNorm ((A₂ - B₂)ᴴ * (A₁ - A₂)) ≤
                    (2 * C_L * Real.exp v_L * Real.exp (-c₂ * (r : ℝ))) * (C_lip1 * (1 + |z|) * t) := by
                  calc _ ≤ opNorm (A₂ - B₂)ᴴ * opNorm (A₁ - A₂) := opNorm_mul_le _ _
                    _ = opNorm (A₂ - B₂) * opNorm (A₁ - A₂) := by rw [opNorm_conjTranspose]
                    _ ≤ _ := mul_le_mul hA2B2 hA12 (opNorm_nonneg _) (by positivity)
                have ht3_bd : opNorm (B₁ᴴ * ((A₁ - B₁) - (A₂ - B₂))) ≤
                    ckgFilterConst * (C_lip2 * (1 + |z|) * t * Real.exp (-c₂ * (r : ℝ))) := by
                  calc _ ≤ opNorm B₁ᴴ * opNorm ((A₁ - B₁) - (A₂ - B₂)) := opNorm_mul_le _ _
                    _ = opNorm B₁ * opNorm ((A₁ - B₁) - (A₂ - B₂)) := by rw [opNorm_conjTranspose]
                    _ ≤ _ := mul_le_mul (hL_unif t z).2 hδ_le (opNorm_nonneg _) hc0.le
                have ht4_bd : opNorm ((B₁ - B₂)ᴴ * (A₂ - B₂)) ≤
                    (C_lip1 * (1 + |z|) * t) * (2 * C_L * Real.exp v_L * Real.exp (-c₂ * (r : ℝ))) := by
                  calc _ ≤ opNorm (B₁ - B₂)ᴴ * opNorm (A₂ - B₂) := opNorm_mul_le _ _
                    _ = opNorm (B₁ - B₂) * opNorm (A₂ - B₂) := by rw [opNorm_conjTranspose]
                    _ ≤ _ := mul_le_mul hB12 hA2B2 (opNorm_nonneg _) (by positivity)
                have hsum4 : opNorm ((A₁ᴴ * A₁ - A₂ᴴ * A₂) - (B₁ᴴ * B₁ - B₂ᴴ * B₂)) ≤
                    (2 * ckgFilterConst * C_lip2 + 2 * C_lip1 * (2 * C_L * Real.exp v_L)) *
                      t * Real.exp (-c₂ * (r : ℝ)) * (1 + |z|) := by
                  rw [hident]
                  have htri1 := opNorm_add_le
                    (((A₁ - B₁) - (A₂ - B₂))ᴴ * A₁ + (A₂ - B₂)ᴴ * (A₁ - A₂) +
                      B₁ᴴ * ((A₁ - B₁) - (A₂ - B₂))) ((B₁ - B₂)ᴴ * (A₂ - B₂))
                  have htri2 := opNorm_add_le
                    (((A₁ - B₁) - (A₂ - B₂))ᴴ * A₁ + (A₂ - B₂)ᴴ * (A₁ - A₂))
                    (B₁ᴴ * ((A₁ - B₁) - (A₂ - B₂)))
                  have htri3 := opNorm_add_le
                    (((A₁ - B₁) - (A₂ - B₂))ᴴ * A₁) ((A₂ - B₂)ᴴ * (A₁ - A₂))
                  linarith
                calc ckgGamma z * opNorm _
                    ≤ ckgGamma z * ((2 * ckgFilterConst * C_lip2 +
                        2 * C_lip1 * (2 * C_L * Real.exp v_L)) *
                        t * Real.exp (-c₂ * (r : ℝ)) * (1 + |z|)) :=
                      mul_le_mul_of_nonneg_left hsum4 (ckgGamma_pos z).le
                  _ = _ := by ring)
            rw [MeasureTheory.integral_const_mul] at hmono
            exact hmono
          have hinv_le : (Real.sinh (2 * Real.pi * t))⁻¹ ≤ (Real.pi * t)⁻¹ :=
            inv_anti₀ (by positivity) (sinh_two_pi_ge_linear ht0.le)
          calc (Real.sinh (2 * Real.pi * t))⁻¹ * opNorm (∫ z : ℝ, _)
              ≤ (Real.pi * t)⁻¹ * ((2 * ckgFilterConst * C_lip2 +
                  2 * C_lip1 * (2 * C_L * Real.exp v_L)) *
                  t * Real.exp (-c₂ * (r : ℝ)) * I_glin) :=
                mul_le_mul hinv_le hz_le (opNorm_nonneg _) (by positivity)
            _ = K_Hc_small * Real.exp (-c₂ * (r : ℝ)) := by
                dsimp only [K_Hc_small]
                have hpi_ne : Real.pi ≠ 0 := hpi.ne'
                have ht_ne : t ≠ 0 := ht0.ne'
                field_simp [hpi_ne, ht_ne])
      have hconst_val : ∫ _t in Set.Ioc (0 : ℝ) 1, K_Hc_small * Real.exp (-c₂ * (r : ℝ)) =
          K_Hc_small * Real.exp (-c₂ * (r : ℝ)) := by
        rw [MeasureTheory.setIntegral_const]; simp [Real.volume_Ioc]
      exact le_trans hle hconst_val.le
    have hI2 : opNorm (∫ t in Set.Ioc (1 : ℝ) T, fdiff t) ≤
        K_Hc_mid * Real.exp (-c₂ * (r : ℝ)) := by
      refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) ?_
      have hexp_int : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-(2 * Real.pi) * t))
          (Set.Ioc 1 T) :=
        (integrableOn_exp_mul_Ioi (by linarith) 1).mono_set Set.Ioc_subset_Ioi_self
      have hle := MeasureTheory.setIntegral_mono_on (hint_f.mono_set hsub2).norm
        (hexp_int.const_mul (4 * (4 * ckgFilterConst * C_L * I_g * Real.exp (-c₂ * (r : ℝ)))))
        measurableSet_Ioc (fun t ht => by
          have ht1 : 1 ≤ t := ht.1.le
          have htT : t ≤ T := ht.2
          have hsh_pos : 0 < Real.sinh (2 * Real.pi * t) :=
            lt_of_lt_of_le (by positivity) (sinh_two_pi_ge_exp ht1)
          dsimp only [fdiff]
          rw [← smul_sub, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hsh_pos]
          have hinv_le : (Real.sinh (2 * Real.pi * t))⁻¹ ≤ 4 * Real.exp (-(2 * Real.pi) * t) := by
            have h1 := inv_anti₀ (by positivity) (sinh_two_pi_ge_exp ht1)
            have heq : ((1 / 4 : ℝ) * Real.exp (2 * Real.pi * t))⁻¹ =
                4 * Real.exp (-(2 * Real.pi) * t) := by
              rw [mul_inv, inv_div, div_one, ← Real.exp_neg]; congr 2; ring
            rwa [heq] at h1
          have hR_at_s : ∀ s : ℝ, |s| ≤ T →
              opNorm (alphaConj D (Complex.I * (s : ℂ)) (ckgR_op D Ux) -
                alphaConj DB (Complex.I * (s : ℂ)) (ckgR_op DB Ux)) ≤
                2 * ckgFilterConst * C_L * I_g * Real.exp (-c₂ * (r : ℝ)) := by
            intro s hs
            rw [ckg_alphaR_eq D Ux hD_herm hUx s, ckg_alphaR_eq DB Ux hDB_herm hUx s]
            have hiD := hint_Lz D hD_herm (fun z => (hL_unif 0 z).1) s (fun z => (hL_unif s z).1)
            have hiDB := hint_Lz DB hDB_herm (fun z => (hL_unif 0 z).2) s (fun z => (hL_unif s z).2)
            have hiSub : MeasureTheory.Integrable (fun z : ℝ =>
                (ckgGamma z : ℂ) • ((L D s z)ᴴ * L D s z) -
                (ckgGamma z : ℂ) • ((L DB s z)ᴴ * L DB s z)) := hiD.sub hiDB
            rw [← MeasureTheory.integral_sub hiD hiDB]
            refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) ?_
            have hdom_z := integrable_ckgGamma.mul_const
              (2 * ckgFilterConst * C_L * Real.exp (-c₂ * (r : ℝ)))
            have hmono := MeasureTheory.integral_mono hiSub.norm hdom_z (fun z => by
              dsimp only
              rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (ckgGamma_pos z)]
              apply mul_le_mul_of_nonneg_left _ (ckgGamma_pos z).le
              have hstep : (1 + |s|) * Real.exp (v_L * |s| - c_L * (r : ℝ)) ≤
                  Real.exp (-c₂ * (r : ℝ)) := by
                have h1e : 1 + |s| ≤ Real.exp |s| := by linarith [Real.add_one_le_exp |s|]
                calc (1 + |s|) * Real.exp (v_L * |s| - c_L * (r : ℝ))
                    ≤ Real.exp |s| * Real.exp (v_L * |s| - c_L * (r : ℝ)) :=
                      mul_le_mul_of_nonneg_right h1e (Real.exp_pos _).le
                  _ = Real.exp ((v_L + 1) * |s| - c_L * (r : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
                  _ ≤ Real.exp (-c₂ * (r : ℝ)) := by
                      apply Real.exp_le_exp.mpr
                      have hc2_le : c₂ ≤ c_L / 2 := min_le_right _ _
                      have hT_eq : (v_L + 1) * T = (c_L / 2) * (r : ℝ) := by
                        dsimp only [T, α]; field_simp
                      nlinarith [Nat.cast_nonneg (α := ℝ) r]
              have hΔ : opNorm (L D s z - L DB s z) ≤ C_L * Real.exp (-c₂ * (r : ℝ)) :=
                le_trans (hL_cut s z) (by
                  have h := mul_le_mul_of_nonneg_left hstep hC_L.le; linarith)
              have hdec : (L D s z)ᴴ * L D s z - (L DB s z)ᴴ * L DB s z =
                  (L D s z - L DB s z)ᴴ * L D s z + (L DB s z)ᴴ * (L D s z - L DB s z) := by
                rw [Matrix.conjTranspose_sub]; simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
              rw [hdec]
              calc opNorm _ ≤ opNorm ((L D s z - L DB s z)ᴴ * L D s z) +
                      opNorm ((L DB s z)ᴴ * (L D s z - L DB s z)) := opNorm_add_le _ _
                _ ≤ opNorm (L D s z - L DB s z)ᴴ * opNorm (L D s z) +
                    opNorm (L DB s z)ᴴ * opNorm (L D s z - L DB s z) :=
                    add_le_add (opNorm_mul_le _ _) (opNorm_mul_le _ _)
                _ ≤ (C_L * Real.exp (-c₂ * (r : ℝ))) * ckgFilterConst +
                    ckgFilterConst * (C_L * Real.exp (-c₂ * (r : ℝ))) := by
                    rw [opNorm_conjTranspose, opNorm_conjTranspose]
                    exact add_le_add
                      (mul_le_mul hΔ (hL_unif s z).1 (opNorm_nonneg _) (by positivity))
                      (mul_le_mul (hL_unif s z).2 hΔ (opNorm_nonneg _) hc0.le)
                _ = 2 * ckgFilterConst * C_L * Real.exp (-c₂ * (r : ℝ)) := by ring)
            rw [MeasureTheory.integral_mul_const, integral_ckgGamma_eq] at hmono
            calc _ ≤ Real.sqrt (2 * Real.pi) * (2 * ckgFilterConst * C_L * Real.exp (-c₂ * (r : ℝ))) := hmono
              _ = 2 * ckgFilterConst * C_L * I_g * Real.exp (-c₂ * (r : ℝ)) := by dsimp only [I_g]; ring
          have hnegD : alphaConj D (-(Complex.I * (t : ℂ))) (ckgR_op D Ux) =
              alphaConj D (Complex.I * ((-t : ℝ) : ℂ)) (ckgR_op D Ux) := by congr 1; push_cast; ring
          have hnegDB : alphaConj DB (-(Complex.I * (t : ℂ))) (ckgR_op DB Ux) =
              alphaConj DB (Complex.I * ((-t : ℝ) : ℂ)) (ckgR_op DB Ux) := by congr 1; push_cast; ring
          rw [hnegD, hnegDB]
          have hrearr : (alphaConj D (Complex.I * (t : ℂ)) (ckgR_op D Ux) -
              alphaConj D (Complex.I * ((-t : ℝ) : ℂ)) (ckgR_op D Ux)) -
            (alphaConj DB (Complex.I * (t : ℂ)) (ckgR_op DB Ux) -
              alphaConj DB (Complex.I * ((-t : ℝ) : ℂ)) (ckgR_op DB Ux)) =
            (alphaConj D (Complex.I * (t : ℂ)) (ckgR_op D Ux) -
              alphaConj DB (Complex.I * (t : ℂ)) (ckgR_op DB Ux)) -
            (alphaConj D (Complex.I * ((-t : ℝ) : ℂ)) (ckgR_op D Ux) -
              alphaConj DB (Complex.I * ((-t : ℝ) : ℂ)) (ckgR_op DB Ux)) := by abel
          rw [hrearr]
          have hbd_tot : opNorm ((alphaConj D (Complex.I * (t : ℂ)) (ckgR_op D Ux) -
              alphaConj DB (Complex.I * (t : ℂ)) (ckgR_op DB Ux)) -
            (alphaConj D (Complex.I * ((-t : ℝ) : ℂ)) (ckgR_op D Ux) -
              alphaConj DB (Complex.I * ((-t : ℝ) : ℂ)) (ckgR_op DB Ux))) ≤
              4 * ckgFilterConst * C_L * I_g * Real.exp (-c₂ * (r : ℝ)) := by
            have ht_abs : |t| ≤ T := by rw [abs_of_pos (by linarith)]; exact htT
            have hmt_abs : |-t| ≤ T := by rwa [abs_neg]
            calc opNorm _ ≤ opNorm (alphaConj D (Complex.I * (t : ℂ)) (ckgR_op D Ux) -
                    alphaConj DB (Complex.I * (t : ℂ)) (ckgR_op DB Ux)) +
                  opNorm (alphaConj D (Complex.I * ((-t : ℝ) : ℂ)) (ckgR_op D Ux) -
                    alphaConj DB (Complex.I * ((-t : ℝ) : ℂ)) (ckgR_op DB Ux)) := opNorm_sub_le _ _
              _ ≤ 2 * ckgFilterConst * C_L * I_g * Real.exp (-c₂ * (r : ℝ)) +
                  2 * ckgFilterConst * C_L * I_g * Real.exp (-c₂ * (r : ℝ)) :=
                  add_le_add (hR_at_s t ht_abs) (hR_at_s (-t) hmt_abs)
              _ = 4 * ckgFilterConst * C_L * I_g * Real.exp (-c₂ * (r : ℝ)) := by ring
          calc (Real.sinh (2 * Real.pi * t))⁻¹ *
                opNorm ((alphaConj D (Complex.I * (t : ℂ)) (ckgR_op D Ux) -
                  alphaConj DB (Complex.I * (t : ℂ)) (ckgR_op DB Ux)) -
                (alphaConj D (Complex.I * ((-t : ℝ) : ℂ)) (ckgR_op D Ux) -
                  alphaConj DB (Complex.I * ((-t : ℝ) : ℂ)) (ckgR_op DB Ux)))
              ≤ (4 * Real.exp (-(2 * Real.pi) * t)) *
                  (4 * ckgFilterConst * C_L * I_g * Real.exp (-c₂ * (r : ℝ))) :=
                mul_le_mul hinv_le hbd_tot (opNorm_nonneg _) (by positivity)
            _ = 4 * (4 * ckgFilterConst * C_L * I_g * Real.exp (-c₂ * (r : ℝ))) *
                  Real.exp (-(2 * Real.pi) * t) := by ring)
      rw [MeasureTheory.integral_const_mul] at hle
      have hIoc_le_Ioi : ∫ t in Set.Ioc (1 : ℝ) T, Real.exp (-(2 * Real.pi) * t) ≤
          ∫ t in Set.Ioi (1 : ℝ), Real.exp (-(2 * Real.pi) * t) :=
        MeasureTheory.setIntegral_mono_set (integrableOn_exp_mul_Ioi (by linarith) 1)
          (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
          (Filter.Eventually.of_forall fun _ h => h.1)
      rw [integral_exp_mul_Ioi (a := -(2 * Real.pi)) (by linarith) 1] at hIoc_le_Ioi
      have hval : (-Real.exp (-(2 * Real.pi) * 1) / -(2 * Real.pi)) ≤ 1 / (2 * Real.pi) := by
        have h1 : Real.exp (-(2 * Real.pi) * 1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have heq : -Real.exp (-(2 * Real.pi) * 1) / -(2 * Real.pi) =
            Real.exp (-(2 * Real.pi) * 1) / (2 * Real.pi) := by ring
        rw [heq]; exact div_le_div_of_nonneg_right h1 (by positivity)
      calc _ ≤ 4 * (4 * ckgFilterConst * C_L * I_g * Real.exp (-c₂ * (r : ℝ))) *
              (1 / (2 * Real.pi)) :=
            le_trans hle (mul_le_mul_of_nonneg_left (le_trans hIoc_le_Ioi hval) (by positivity))
        _ ≤ K_Hc_mid * Real.exp (-c₂ * (r : ℝ)) := by
            dsimp only [K_Hc_mid]
            have hpi_ne : Real.pi ≠ 0 := hpi.ne'
            have hrew : 4 * (4 * ckgFilterConst * C_L * I_g * Real.exp (-c₂ * (r : ℝ))) *
                (1 / (2 * Real.pi)) = (8 * ckgFilterConst * C_L * I_g) * (1 / Real.pi) *
                Real.exp (-c₂ * (r : ℝ)) := by field_simp [hpi_ne]; ring
            rw [hrew]
            have h12 : (1 / Real.pi) ≤ 2 / Real.pi := div_le_div_of_nonneg_right (by norm_num) hpi.le
            nlinarith [show 0 ≤ 8 * ckgFilterConst * C_L * I_g * Real.exp (-c₂ * (r : ℝ)) by positivity]
    have hI3 : opNorm (∫ t in Set.Ioi T, fdiff t) ≤ K_Hc_tail * Real.exp (-c₂ * (r : ℝ)) := by
      refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) ?_
      have hexp_int : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-(2 * Real.pi) * t))
          (Set.Ioi T) := integrableOn_exp_mul_Ioi (by linarith) T
      have hle := MeasureTheory.setIntegral_mono_on (hint_f.mono_set hsub3).norm
        (hexp_int.const_mul (16 * (ckgFilterConst ^ 2 * I_g))) measurableSet_Ioi (fun t ht => by
          have ht1 : 1 ≤ t := le_trans hT_ge1 (Set.mem_Ioi.mp ht).le
          have hsh_pos : 0 < Real.sinh (2 * Real.pi * t) :=
            lt_of_lt_of_le (by positivity) (sinh_two_pi_ge_exp ht1)
          dsimp only [fdiff]
          rw [← smul_sub, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hsh_pos]
          have hinv_le : (Real.sinh (2 * Real.pi * t))⁻¹ ≤ 4 * Real.exp (-(2 * Real.pi) * t) := by
            have h1 := inv_anti₀ (by positivity) (sinh_two_pi_ge_exp ht1)
            have heq : ((1 / 4 : ℝ) * Real.exp (2 * Real.pi * t))⁻¹ =
                4 * Real.exp (-(2 * Real.pi) * t) := by
              rw [mul_inv, inv_div, div_one, ← Real.exp_neg]; congr 2; ring
            rwa [heq] at h1
          have hnegD : alphaConj D (-(Complex.I * (t : ℂ))) (ckgR_op D Ux) =
              alphaConj D (Complex.I * ((-t : ℝ) : ℂ)) (ckgR_op D Ux) := by congr 1; push_cast; ring
          have hnegDB : alphaConj DB (-(Complex.I * (t : ℂ))) (ckgR_op DB Ux) =
              alphaConj DB (Complex.I * ((-t : ℝ) : ℂ)) (ckgR_op DB Ux) := by congr 1; push_cast; ring
          rw [hnegD, hnegDB]
          have htriv : opNorm ((alphaConj D (Complex.I * (t : ℂ)) (ckgR_op D Ux) -
              alphaConj D (Complex.I * ((-t : ℝ) : ℂ)) (ckgR_op D Ux)) -
            (alphaConj DB (Complex.I * (t : ℂ)) (ckgR_op DB Ux) -
              alphaConj DB (Complex.I * ((-t : ℝ) : ℂ)) (ckgR_op DB Ux))) ≤
              4 * (ckgFilterConst ^ 2 * I_g) := by
            have h1 := opNorm_sub_le
              (alphaConj D (Complex.I * (t : ℂ)) (ckgR_op D Ux) -
                alphaConj D (Complex.I * ((-t : ℝ) : ℂ)) (ckgR_op D Ux))
              (alphaConj DB (Complex.I * (t : ℂ)) (ckgR_op DB Ux) -
                alphaConj DB (Complex.I * ((-t : ℝ) : ℂ)) (ckgR_op DB Ux))
            have h2 := opNorm_sub_le (alphaConj D (Complex.I * (t : ℂ)) (ckgR_op D Ux))
              (alphaConj D (Complex.I * ((-t : ℝ) : ℂ)) (ckgR_op D Ux))
            have h3 := opNorm_sub_le (alphaConj DB (Complex.I * (t : ℂ)) (ckgR_op DB Ux))
              (alphaConj DB (Complex.I * ((-t : ℝ) : ℂ)) (ckgR_op DB Ux))
            have ha1 := le_trans (opNorm_alphaConj_imag_le hD_herm t (ckgR_op D Ux)) hRD_norm
            have ha2 := le_trans (opNorm_alphaConj_imag_le hD_herm (-t) (ckgR_op D Ux)) hRD_norm
            have hb1 := le_trans (opNorm_alphaConj_imag_le hDB_herm t (ckgR_op DB Ux)) hRDB_norm
            have hb2 := le_trans (opNorm_alphaConj_imag_le hDB_herm (-t) (ckgR_op DB Ux)) hRDB_norm
            linarith
          calc (Real.sinh (2 * Real.pi * t))⁻¹ * opNorm _
              ≤ (4 * Real.exp (-(2 * Real.pi) * t)) * (4 * (ckgFilterConst ^ 2 * I_g)) :=
                mul_le_mul hinv_le htriv (opNorm_nonneg _) (by positivity)
            _ = 16 * (ckgFilterConst ^ 2 * I_g) * Real.exp (-(2 * Real.pi) * t) := by ring)
      rw [MeasureTheory.integral_const_mul,
        integral_exp_mul_Ioi (a := -(2 * Real.pi)) (by linarith) T] at hle
      have hexp_T : Real.exp (-(2 * Real.pi) * T) ≤ Real.exp (-c₂ * (r : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hc2_le : c₂ ≤ 2 * Real.pi * α := min_le_left _ _
        dsimp only [T]; nlinarith [Nat.cast_nonneg (α := ℝ) r]
      have hrew : 16 * (ckgFilterConst ^ 2 * I_g) * (-Real.exp (-(2 * Real.pi) * T) / -(2 * Real.pi)) =
          (8 * ckgFilterConst ^ 2 * I_g) * (1 / Real.pi) * Real.exp (-(2 * Real.pi) * T) := by
        have hpi_ne : Real.pi ≠ 0 := hpi.ne'; field_simp [hpi_ne]; ring
      rw [hrew] at hle
      calc _ ≤ (8 * ckgFilterConst ^ 2 * I_g) * (1 / Real.pi) * Real.exp (-c₂ * (r : ℝ)) :=
            le_trans hle (mul_le_mul_of_nonneg_left hexp_T (by positivity))
        _ ≤ K_Hc_tail * Real.exp (-c₂ * (r : ℝ)) := by
            dsimp only [K_Hc_tail]
            have h12 : (1 / Real.pi) ≤ 2 / Real.pi := div_le_div_of_nonneg_right (by norm_num) hpi.le
            nlinarith [show 0 ≤ 8 * ckgFilterConst ^ 2 * I_g * Real.exp (-c₂ * (r : ℝ)) by positivity]
    calc opNorm ((∫ t in Set.Ioc (0 : ℝ) 1, fdiff t) + (∫ t in Set.Ioc (1 : ℝ) T, fdiff t) +
            (∫ t in Set.Ioi T, fdiff t))
        ≤ opNorm ((∫ t in Set.Ioc (0 : ℝ) 1, fdiff t) + (∫ t in Set.Ioc (1 : ℝ) T, fdiff t)) +
          opNorm (∫ t in Set.Ioi T, fdiff t) := opNorm_add_le _ _
      _ ≤ opNorm (∫ t in Set.Ioc (0 : ℝ) 1, fdiff t) +
          opNorm (∫ t in Set.Ioc (1 : ℝ) T, fdiff t) +
          opNorm (∫ t in Set.Ioi T, fdiff t) := add_le_add (opNorm_add_le _ _) le_rfl
      _ ≤ (K_Hc_small + K_Hc_mid + K_Hc_tail) * Real.exp (-c₂ * (r : ℝ)) := by linarith
      _ ≤ M_Hc_loc * Real.exp (-c₂ * (r : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private lemma opNorm_le_opNorm_tensorId_one {d q : ℕ} {Λ : Finset (Site d)}
    (Φ : SuperOp d q Λ) :
    opNorm (Φ 1) ≤ opNorm (superOpTensorId 1 Φ 1) := by
  have hblock : superOpTensorId 1 Φ 1 =
      Matrix.of fun (p₁ p₂ : Config d q Λ × Fin 1) => (Φ 1) p₁.1 p₂.1 := by
    ext ⟨i, a⟩ ⟨j, b⟩
    have ha : a = 0 := Fin.eq_zero a
    have hb : b = 0 := Fin.eq_zero b
    subst ha hb
    simp only [superOpTensorId, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    have h1mat : (Matrix.of fun i' j' : Config d q Λ =>
        (1 : Matrix (Config d q Λ × Fin 1) (Config d q Λ × Fin 1) ℂ) (i', 0) (j', 0)) =
        (1 : Op d q Λ) := by
      ext i' j'; by_cases h : i' = j'
      · subst h; simp
      · simp [h]
    rw [h1mat]
  rw [hblock]
  unfold opNorm
  rw [Matrix.cstar_norm_def, Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  let w : EuclideanSpace ℂ (Config d q Λ × Fin 1) := WithLp.toLp 2 fun p => v.ofLp p.1
  have hw_norm : ‖w‖ = ‖v‖ := by
    have hsq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp [w]
    nlinarith [norm_nonneg w, norm_nonneg v]
  have hmw_norm : ‖(Matrix.toEuclideanCLM (n := Config d q Λ × Fin 1) (𝕜 := ℂ)
      (Matrix.of fun p₁ p₂ => (Φ 1) p₁.1 p₂.1)) w‖ =
      ‖(Matrix.toEuclideanCLM (n := Config d q Λ) (𝕜 := ℂ) (Φ 1)) v‖ := by
    have hsq : ‖(Matrix.toEuclideanCLM (n := Config d q Λ × Fin 1) (𝕜 := ℂ)
        (Matrix.of fun p₁ p₂ => (Φ 1) p₁.1 p₂.1)) w‖ ^ 2 =
        ‖(Matrix.toEuclideanCLM (n := Config d q Λ) (𝕜 := ℂ) (Φ 1)) v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      apply Finset.sum_congr rfl; intro i _
      congr 2
      change ∑ p : Config d q Λ × Fin 1, (Φ 1) i p.1 * w.ofLp p =
        ∑ j : Config d q Λ, (Φ 1) i j * v.ofLp j
      rw [Fintype.sum_prod_type]
      simp [w]
    nlinarith [norm_nonneg ((Matrix.toEuclideanCLM (n := Config d q Λ × Fin 1) (𝕜 := ℂ)
        (Matrix.of fun p₁ p₂ => (Φ 1) p₁.1 p₂.1)) w),
      norm_nonneg ((Matrix.toEuclideanCLM (n := Config d q Λ) (𝕜 := ℂ) (Φ 1)) v)]
  rw [← hmw_norm, ← hw_norm]
  exact ContinuousLinearMap.le_opNorm _ w

private lemma ckg_comm_cb {d q : ℕ} {Λ : Finset (Site d)}
    (H : Op d q Λ) (k : ℕ) (M : Matrix (Config d q Λ × Fin k) (Config d q Λ × Fin k) ℂ) :
    opNorm (superOpTensorId k
      ({ toFun := fun O => Complex.I • (H * O - O * H)
         map_add' := fun a b => by ext i j; simp [Matrix.mul_add, Matrix.add_mul]; ring
         map_smul' := fun c a => by ext i j; simp; ring } : SuperOp d q Λ) M) ≤
      (2 * opNorm H) * opNorm M := by
  have heq :
      ({ toFun := fun O => Complex.I • (H * O - O * H)
         map_add' := fun a b => by ext i j; simp [Matrix.mul_add, Matrix.add_mul]; ring
         map_smul' := fun c a => by ext i j; simp; ring } : SuperOp d q Λ) =
      Complex.I • (({ toFun := fun O => H * O * 1
                      map_add' := fun a b => by simp [Matrix.mul_add]
                      map_smul' := fun c a => by simp } : SuperOp d q Λ) -
                   ({ toFun := fun O => 1 * O * H
                      map_add' := fun a b => by simp [Matrix.add_mul]
                      map_smul' := fun c a => by simp } : SuperOp d q Λ)) := by
    ext O i j; simp
  rw [heq, superOpTensorId_smul, sub_eq_add_neg, superOpTensorId_add, superOpTensorId_neg,
    LinearMap.smul_apply, LinearMap.add_apply, LinearMap.neg_apply, opNorm_smul, Complex.norm_I,
    one_mul, superOpTensorId_lrMul, superOpTensorId_lrMul]
  have h1mat : (Matrix.of fun (p₁ p₂ : Config d q Λ × Fin k) =>
      if p₁.2 = p₂.2 then (1 : Op d q Λ) p₁.1 p₂.1 else 0) = 1 := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hab : a = b
    · subst hab; by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · simp [hab, Prod.mk.injEq]
  rw [h1mat, Matrix.mul_one, Matrix.one_mul]
  have hL : opNorm ((Matrix.of fun (p₁ p₂ : Config d q Λ × Fin k) =>
        if p₁.2 = p₂.2 then H p₁.1 p₂.1 else 0) * M) ≤ opNorm H * opNorm M :=
    le_trans (opNorm_mul_le _ _)
      (mul_le_mul_of_nonneg_right (opNorm_kroneckerId_le k H) (opNorm_nonneg M))
  have hR : opNorm (M * (Matrix.of fun (p₁ p₂ : Config d q Λ × Fin k) =>
        if p₁.2 = p₂.2 then H p₁.1 p₂.1 else 0)) ≤ opNorm H * opNorm M := by
    calc opNorm _ ≤ opNorm M * opNorm (Matrix.of fun (p₁ p₂ : Config d q Λ × Fin k) =>
            if p₁.2 = p₂.2 then H p₁.1 p₂.1 else 0) := opNorm_mul_le _ _
      _ ≤ opNorm M * opNorm H := mul_le_mul_of_nonneg_left (opNorm_kroneckerId_le k H) (opNorm_nonneg M)
      _ = opNorm H * opNorm M := mul_comm _ _
  calc opNorm (_ + -_) ≤ opNorm _ + opNorm (-_) := opNorm_add_le _ _
    _ = opNorm _ + opNorm _ := by rw [opNorm_neg]
    _ ≤ opNorm H * opNorm M + opNorm H * opNorm M := add_le_add hL hR
    _ = (2 * opNorm H) * opNorm M := by ring

private lemma ckg_anti_cb {d q : ℕ} {Λ : Finset (Site d)}
    (R : Op d q Λ) (k : ℕ) (M : Matrix (Config d q Λ × Fin k) (Config d q Λ × Fin k) ℂ) :
    opNorm (superOpTensorId k
      ({ toFun := fun O => (-(1 / 2 : ℂ)) • (R * O + O * R)
         map_add' := fun a b => by ext i j; simp [Matrix.mul_add, Matrix.add_mul]; ring
         map_smul' := fun c a => by ext i j; simp; ring } : SuperOp d q Λ) M) ≤
      opNorm R * opNorm M := by
  have heq :
      ({ toFun := fun O => (-(1 / 2 : ℂ)) • (R * O + O * R)
         map_add' := fun a b => by ext i j; simp [Matrix.mul_add, Matrix.add_mul]; ring
         map_smul' := fun c a => by ext i j; simp; ring } : SuperOp d q Λ) =
      (-(1 / 2 : ℂ)) • (({ toFun := fun O => R * O * 1
                           map_add' := fun a b => by simp [Matrix.mul_add]
                           map_smul' := fun c a => by simp } : SuperOp d q Λ) +
                        ({ toFun := fun O => 1 * O * R
                           map_add' := fun a b => by simp [Matrix.add_mul]
                           map_smul' := fun c a => by simp } : SuperOp d q Λ)) := by
    ext O i j; simp
  rw [heq, superOpTensorId_smul, superOpTensorId_add, LinearMap.smul_apply, LinearMap.add_apply,
    opNorm_smul, superOpTensorId_lrMul, superOpTensorId_lrMul]
  have hhalf : ‖(-(1 / 2 : ℂ))‖ = 1 / 2 := by norm_num
  rw [hhalf]
  have h1mat : (Matrix.of fun (p₁ p₂ : Config d q Λ × Fin k) =>
      if p₁.2 = p₂.2 then (1 : Op d q Λ) p₁.1 p₂.1 else 0) = 1 := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hab : a = b
    · subst hab; by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · simp [hab, Prod.mk.injEq]
  rw [h1mat, Matrix.mul_one, Matrix.one_mul]
  have hL : opNorm ((Matrix.of fun (p₁ p₂ : Config d q Λ × Fin k) =>
        if p₁.2 = p₂.2 then R p₁.1 p₂.1 else 0) * M) ≤ opNorm R * opNorm M :=
    le_trans (opNorm_mul_le _ _)
      (mul_le_mul_of_nonneg_right (opNorm_kroneckerId_le k R) (opNorm_nonneg M))
  have hR : opNorm (M * (Matrix.of fun (p₁ p₂ : Config d q Λ × Fin k) =>
        if p₁.2 = p₂.2 then R p₁.1 p₂.1 else 0)) ≤ opNorm R * opNorm M := by
    calc opNorm _ ≤ opNorm M * opNorm (Matrix.of fun (p₁ p₂ : Config d q Λ × Fin k) =>
            if p₁.2 = p₂.2 then R p₁.1 p₂.1 else 0) := opNorm_mul_le _ _
      _ ≤ opNorm M * opNorm R := mul_le_mul_of_nonneg_left (opNorm_kroneckerId_le k R) (opNorm_nonneg M)
      _ = opNorm R * opNorm M := mul_comm _ _
  calc (1 / 2 : ℝ) * opNorm (_ + _) ≤ (1 / 2 : ℝ) * (opNorm _ + opNorm _) :=
        mul_le_mul_of_nonneg_left (opNorm_add_le _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (opNorm R * opNorm M + opNorm R * opNorm M) :=
        mul_le_mul_of_nonneg_left (add_le_add hL hR) (by norm_num)
    _ = opNorm R * opNorm M := by ring

set_option maxHeartbeats 600000 in
/-- Part 2 of Lemma 1.2: `ckgLHeisSite` uniform CB-norm bound and exponential locality. -/
private lemma lemma12_part2 {d q r₀ : ℕ} {J : ℝ}
    (LR : LiebRobinsonInputs d q r₀ J) (FA : ClassicalFourierInputs) :
    ∃ C₂ c₂ : ℝ, 0 < C₂ ∧ 0 < c₂ ∧
      ∀ (I : Interaction d q r₀ J) (Λ E : Finset (Site d)) (hE : E ⊆ Λ)
        (x : Site d) (hx : x ∈ Λ) (r : ℕ) (K : Op d q E),
        K.IsHermitian → Disjoint (ball Λ x r) E →
        let D := inducedHam I Λ + embedOp hE K
        let DB := embedOp (Finset.filter_subset _ _) (inducedHam I (ball Λ x r))
        superOpCBNorm (ckgLHeisSite D hx) ≤ C₂ ∧
        superOpCBNorm (ckgLHeisSite D hx - ckgLHeisSite DB hx) ≤ C₂ * Real.exp (-c₂ * (r : ℝ)) := by
  obtain ⟨C_L, v_L, c_L, C_lip1, C_lip2, hC_L, hv_L, hc_L, hlip1, hlip2, hL_est⟩ :=
    filter_L_estimates LR
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc0 : 0 < ckgFilterConst := ckgFilterConst_pos
  let I_glin : ℝ := ∫ z : ℝ, ckgGamma z * (1 + |z|)
  have hI_glin_nn : 0 ≤ I_glin :=
    MeasureTheory.integral_nonneg fun z => mul_nonneg (ckgGamma_pos z).le (by positivity)
  let I_g : ℝ := Real.sqrt (2 * Real.pi)
  have hI_g_pos : 0 < I_g := by positivity
  -- Coherent correction uniform bound constant `M_Hc`
  let M_Hc : ℝ := (2 * ckgFilterConst * C_lip1 * I_glin) / Real.pi +
    (4 * ckgFilterConst ^ 2 * I_g) / Real.pi
  have hM_Hc_nn : 0 ≤ M_Hc := by positivity
  -- Single-coupling uniform CB bound
  let B_unif_u : ℝ := 2 * M_Hc + 2 * (ckgFilterConst ^ 2 * I_g)
  -- Exponential locality decay rate for `H_c`
  let α : ℝ := c_L / (2 * (v_L + 1))
  have hα : 0 < α := by positivity
  let c₂ : ℝ := min (2 * Real.pi * α) (c_L / 2)
  have hc₂ : 0 < c₂ := lt_min (by positivity) (half_pos hc_L)
  let r_thr : ℕ := Nat.ceil (1 / α)
  -- Coherent correction difference bound for `r ≥ r_thr`
  let K_Hc_small : ℝ := (2 * ckgFilterConst * C_lip2 +
    2 * C_lip1 * (2 * C_L * Real.exp v_L)) * I_glin / Real.pi
  let K_Hc_mid : ℝ := (8 * ckgFilterConst * C_L * I_g) * (2 / Real.pi)
  let K_Hc_tail : ℝ := (8 * ckgFilterConst ^ 2 * I_g) * (2 / Real.pi)
  let M_Hc_loc : ℝ := max (2 * M_Hc * Real.exp (c₂ * (r_thr : ℝ)))
    (K_Hc_small + K_Hc_mid + K_Hc_tail)
  let B_loc_u : ℝ := 2 * M_Hc_loc + 4 * (ckgFilterConst * C_L * I_g)
  let C₂ : ℝ := (4 ^ q : ℝ) * max B_unif_u B_loc_u + 1
  have hC₂ : 0 < C₂ := by positivity
  refine ⟨C₂, c₂, hC₂, hc₂, ?_⟩
  intro I Λ E hE x hx r K hK hDisj
  dsimp only
  let D := inducedHam I Λ + embedOp hE K
  let DB := embedOp (Finset.filter_subset _ _) (inducedHam I (ball Λ x r))
  have hD_herm : D.IsHermitian := (inducedHam_isHermitian I Λ).add (embedOp_isHermitian hE hK)
  have hDB_herm : DB.IsHermitian := embedOp_isHermitian _ (inducedHam_isHermitian I (ball Λ x r))
  -- Prove per-coupling CB bounds for every `u`!
  have hcoupling : ∀ u : Fin (4 ^ q),
      (∀ (k : ℕ), 1 ≤ k → ∀ M : Matrix (Config d q Λ × Fin k) (Config d q Λ × Fin k) ℂ,
        opNorm (superOpTensorId k (ckgLHeisCoupling D (onSitePauli hx u)) M) ≤
          B_unif_u * opNorm M) ∧
      (∀ (k : ℕ), 1 ≤ k → ∀ M : Matrix (Config d q Λ × Fin k) (Config d q Λ × Fin k) ℂ,
        opNorm (superOpTensorId k
          (ckgLHeisCoupling D (onSitePauli hx u) - ckgLHeisCoupling DB (onSitePauli hx u)) M) ≤
          B_loc_u * Real.exp (-c₂ * (r : ℝ)) * opNorm M) := by
    intro u
    obtain ⟨hL_unif, hL_cut, hL_lip⟩ := hL_est I Λ E hE x hx r K u hK hDisj
    let Ux := onSitePauli hx u
    let L := fun (M : Op d q Λ) (t z : ℝ) =>
      alphaConj M (Complex.I * (t : ℂ)) (adFunc M (fun k => ckgFilter ckgFilterConst k z) Ux)
    have hJz_eq : ∀ (M : Op d q Λ) (z : ℝ),
        adFunc M (fun k => ckgFilter ckgFilterConst k z) Ux = L M 0 z := fun M z => by
      dsimp only [L]; simp [alphaConj_zero_time]
    have hLD_cont : ∀ M : Op d q Λ, M.IsHermitian →
        Continuous (fun z : ℝ => L M 0 z) := fun M hM =>
      continuous_adFunc_ckgFilter_fixed_t hM Ux 0
    -- Step A: Jump map `ckgJumpHeisMap D Ux` CB bound `≤ ckgFilterConst ^ 2 * I_g`
    have hJump_unif : ∀ (k : ℕ), 1 ≤ k →
        ∀ M : Matrix (Config d q Λ × Fin k) (Config d q Λ × Fin k) ℂ,
        opNorm (superOpTensorId k (ckgJumpHeisMap D Ux) M) ≤
          (ckgFilterConst ^ 2 * I_g) * opNorm M := by
      let Φz : ℝ → SuperOp d q Λ := fun z => ckgLRMap (ckgGamma z : ℂ) (L D 0 z)ᴴ (L D 0 z)
      have hΨ_eq : ∀ O : Op d q Λ, ckgJumpHeisMap D Ux O = ∫ z : ℝ, Φz z O := fun O => by
        rw [ckgJumpHeisMap_eq_integral hD_herm Ux O]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        simp only [Φz, ckgLRMap, LinearMap.coe_mk, AddHom.coe_mk, hJz_eq D z]
      have hΦ_int : ∀ O : Op d q Λ, MeasureTheory.Integrable (fun z : ℝ => Φz z O) := fun O => by
        have hc_L := hLD_cont D hD_herm
        have hc_Lstar : Continuous (fun z : ℝ => (L D 0 z)ᴴ) := by
          simpa [Matrix.star_eq_conjTranspose] using hc_L.star
        have hc_g : Continuous (fun z : ℝ => (ckgGamma z : ℂ)) := by unfold ckgGamma; fun_prop
        have hcont : Continuous (fun z : ℝ => Φz z O) :=
          hc_g.smul ((hc_Lstar.mul continuous_const).mul hc_L)
        refine (integrable_ckgGamma.mul_const (ckgFilterConst ^ 2 * opNorm O)).mono'
          hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
        simp only [Φz, ckgLRMap, LinearMap.coe_mk, AddHom.coe_mk]
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ckgGamma_pos z)]
        apply mul_le_mul_of_nonneg_left _ (ckgGamma_pos z).le
        have hJ := (hL_unif 0 z).1
        calc opNorm ((L D 0 z)ᴴ * O * L D 0 z)
            ≤ (opNorm (L D 0 z)ᴴ * opNorm O) * opNorm (L D 0 z) :=
              le_trans (opNorm_mul_le _ _)
                (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _))
          _ = opNorm (L D 0 z) * opNorm (L D 0 z) * opNorm O := by rw [opNorm_conjTranspose]; ring
          _ ≤ ckgFilterConst * ckgFilterConst * opNorm O :=
              mul_le_mul_of_nonneg_right (mul_le_mul hJ hJ (opNorm_nonneg _) hc0.le) (opNorm_nonneg _)
          _ = ckgFilterConst ^ 2 * opNorm O := by ring
      have hbd := superOpTensorId_le_of_cb_integral (ckgJumpHeisMap D Ux) Φz
        (fun z => ckgGamma z * ckgFilterConst ^ 2)
        (integrable_ckgGamma.mul_const _) hΨ_eq hΦ_int (by
          intro k hk M z
          have hrew : Φz z = (ckgGamma z : ℂ) •
              ({ toFun := fun O => (L D 0 z)ᴴ * O * L D 0 z
                 map_add' := fun a b => by simp [Matrix.mul_add, Matrix.add_mul]
                 map_smul' := fun c a => by simp } : SuperOp d q Λ) := by
            ext O i j; rfl
          rw [hrew, superOpTensorId_smul, LinearMap.smul_apply, opNorm_smul,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ckgGamma_pos z), superOpTensorId_lrMul]
          have hA := opNorm_kroneckerId_le k (L D 0 z)ᴴ
          have hB := opNorm_kroneckerId_le k (L D 0 z)
          have hJ := (hL_unif 0 z).1
          rw [opNorm_conjTranspose] at hA
          calc ckgGamma z * opNorm _
              ≤ ckgGamma z * ((ckgFilterConst * opNorm M) * ckgFilterConst) := by
                apply mul_le_mul_of_nonneg_left _ (ckgGamma_pos z).le
                calc opNorm _ ≤ (opNorm _ * opNorm M) * opNorm _ :=
                      le_trans (opNorm_mul_le _ _)
                        (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _))
                  _ ≤ (ckgFilterConst * opNorm M) * ckgFilterConst :=
                      mul_le_mul
                        (mul_le_mul_of_nonneg_right (le_trans hA hJ) (opNorm_nonneg M))
                        (le_trans hB hJ) (opNorm_nonneg _) (mul_nonneg hc0.le (opNorm_nonneg M))
            _ = ckgGamma z * ckgFilterConst ^ 2 * opNorm M := by ring) (by
          intro k hk M
          have hcont : Continuous (fun z : ℝ => superOpTensorId k (Φz z) M) := by
            refine continuous_matrix fun p₁ p₂ => ?_
            let block : Op d q Λ := Matrix.of fun i j => M (i, p₁.2) (j, p₂.2)
            change Continuous (fun z : ℝ => (Φz z block) p₁.1 p₂.1)
            have hc_L := hLD_cont D hD_herm
            have hc_Lstar : Continuous (fun z : ℝ => (L D 0 z)ᴴ) := by
              simpa [Matrix.star_eq_conjTranspose] using hc_L.star
            have hc_g : Continuous (fun z : ℝ => (ckgGamma z : ℂ)) := by unfold ckgGamma; fun_prop
            exact (continuous_apply p₂.1).comp ((continuous_apply p₁.1).comp
              (hc_g.smul ((hc_Lstar.mul continuous_const).mul hc_L)))
          exact hcont.aestronglyMeasurable)
      intro k hk M
      have h := hbd k hk M
      rw [MeasureTheory.integral_mul_const, integral_ckgGamma_eq] at h
      have heq : Real.sqrt (2 * Real.pi) * ckgFilterConst ^ 2 = ckgFilterConst ^ 2 * I_g := by
        dsimp only [I_g]; ring
      rwa [heq] at h
    -- Step B: Jump map difference `ckgJumpHeisMap D Ux - ckgJumpHeisMap DB Ux` CB bound
    have hJump_diff : ∀ (k : ℕ), 1 ≤ k →
        ∀ M : Matrix (Config d q Λ × Fin k) (Config d q Λ × Fin k) ℂ,
        opNorm (superOpTensorId k (ckgJumpHeisMap D Ux - ckgJumpHeisMap DB Ux) M) ≤
          (2 * ckgFilterConst * C_L * I_g * Real.exp (-c₂ * (r : ℝ))) * opNorm M := by
      let Δz : ℝ → Op d q Λ := fun z => L D 0 z - L DB 0 z
      let Φd : ℝ → SuperOp d q Λ := fun z =>
        ckgLRMap (ckgGamma z : ℂ) (Δz z)ᴴ (L D 0 z) +
        ckgLRMap (ckgGamma z : ℂ) (L DB 0 z)ᴴ (Δz z)
      have hΔ_bd : ∀ z : ℝ, opNorm (Δz z) ≤ C_L * Real.exp (-c₂ * (r : ℝ)) := fun z => by
        have h := hL_cut 0 z
        simp only [abs_zero, add_zero, mul_zero, zero_sub, mul_one] at h
        refine le_trans h (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC_L.le)
        have hc2_le : c₂ ≤ c_L / 2 := min_le_right _ _
        nlinarith [Nat.cast_nonneg (α := ℝ) r]
      have hΨ_eq : ∀ O : Op d q Λ, (ckgJumpHeisMap D Ux - ckgJumpHeisMap DB Ux) O =
          ∫ z : ℝ, Φd z O := fun O => by
        rw [LinearMap.sub_apply, ckgJumpHeisMap_eq_integral hD_herm Ux O,
          ckgJumpHeisMap_eq_integral hDB_herm Ux O]
        have hint_M : ∀ (M : Op d q Λ), M.IsHermitian →
            MeasureTheory.Integrable (fun z : ℝ => (ckgGamma z : ℂ) • ((L M 0 z)ᴴ * O * L M 0 z)) := by
          intro M hM
          have hc_L := hLD_cont M hM
          have hc_Lstar : Continuous (fun z : ℝ => (L M 0 z)ᴴ) := by
            simpa [Matrix.star_eq_conjTranspose] using hc_L.star
          have hc_g : Continuous (fun z : ℝ => (ckgGamma z : ℂ)) := by unfold ckgGamma; fun_prop
          have hcont : Continuous (fun z : ℝ => (ckgGamma z : ℂ) • ((L M 0 z)ᴴ * O * L M 0 z)) :=
            hc_g.smul ((hc_Lstar.mul continuous_const).mul hc_L)
          have hM_norm : ∀ z : ℝ, opNorm (L M 0 z) ≤ ckgFilterConst := fun z =>
            le_trans (opNorm_alphaConj_ckgFilter_le hM Ux 0 z)
              (mul_le_of_le_one_right hc0.le (opNorm_le_one_of_isUnitaryMat (onSitePauli_isUnitaryMat hx u)))
          refine (integrable_ckgGamma.mul_const (ckgFilterConst ^ 2 * opNorm O)).mono'
            hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ckgGamma_pos z)]
          apply mul_le_mul_of_nonneg_left _ (ckgGamma_pos z).le
          have hJ := hM_norm z
          calc opNorm ((L M 0 z)ᴴ * O * L M 0 z)
              ≤ (opNorm (L M 0 z)ᴴ * opNorm O) * opNorm (L M 0 z) :=
                le_trans (opNorm_mul_le _ _)
                  (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _))
            _ = opNorm (L M 0 z) * opNorm (L M 0 z) * opNorm O := by rw [opNorm_conjTranspose]; ring
            _ ≤ ckgFilterConst ^ 2 * opNorm O := by
                have hsq := mul_le_mul hJ hJ (opNorm_nonneg _) hc0.le
                have h2 := mul_le_mul_of_nonneg_right hsq (opNorm_nonneg O)
                linarith
        have heq1 : (fun z : ℝ => (ckgGamma z : ℂ) •
            ((adFunc D (fun k => ckgFilter ckgFilterConst k z) Ux)ᴴ * O *
              adFunc D (fun k => ckgFilter ckgFilterConst k z) Ux)) =
            fun z : ℝ => (ckgGamma z : ℂ) • ((L D 0 z)ᴴ * O * L D 0 z) := by
          funext z; simp [hJz_eq]
        have heq2 : (fun z : ℝ => (ckgGamma z : ℂ) •
            ((adFunc DB (fun k => ckgFilter ckgFilterConst k z) Ux)ᴴ * O *
              adFunc DB (fun k => ckgFilter ckgFilterConst k z) Ux)) =
            fun z : ℝ => (ckgGamma z : ℂ) • ((L DB 0 z)ᴴ * O * L DB 0 z) := by
          funext z; simp [hJz_eq]
        rw [heq1, heq2, ← MeasureTheory.integral_sub (hint_M D hD_herm) (hint_M DB hDB_herm)]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        dsimp only [Φd, Δz, ckgLRMap]
        simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← smul_sub, ← smul_add]
        congr 1
        rw [Matrix.conjTranspose_sub]
        simp only [Matrix.sub_mul, Matrix.mul_sub]
        abel
      have hΦ_int : ∀ O : Op d q Λ, MeasureTheory.Integrable (fun z : ℝ => Φd z O) := fun O => by
        have hc_D := hLD_cont D hD_herm
        have hc_DB := hLD_cont DB hDB_herm
        have hc_Δ : Continuous (fun z : ℝ => Δz z) := hc_D.sub hc_DB
        have hc_Δs : Continuous (fun z : ℝ => (Δz z)ᴴ) := by
          simpa [Matrix.star_eq_conjTranspose] using hc_Δ.star
        have hc_DBs : Continuous (fun z : ℝ => (L DB 0 z)ᴴ) := by
          simpa [Matrix.star_eq_conjTranspose] using hc_DB.star
        have hc_g : Continuous (fun z : ℝ => (ckgGamma z : ℂ)) := by unfold ckgGamma; fun_prop
        have hcont : Continuous (fun z : ℝ => Φd z O) :=
          (hc_g.smul ((hc_Δs.mul continuous_const).mul hc_D)).add
            (hc_g.smul ((hc_DBs.mul continuous_const).mul hc_Δ))
        refine (integrable_ckgGamma.mul_const
          (2 * ckgFilterConst * C_L * Real.exp (-c₂ * (r : ℝ)) * opNorm O)).mono'
          hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
        change opNorm ((ckgGamma z : ℂ) • ((Δz z)ᴴ * O * L D 0 z) +
          (ckgGamma z : ℂ) • ((L DB 0 z)ᴴ * O * Δz z)) ≤ _
        rw [← smul_add, opNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ckgGamma_pos z)]
        apply mul_le_mul_of_nonneg_left _ (ckgGamma_pos z).le
        have h1 : opNorm ((Δz z)ᴴ * O * L D 0 z) ≤
            (C_L * Real.exp (-c₂ * (r : ℝ))) * ckgFilterConst * opNorm O := by
          calc opNorm ((Δz z)ᴴ * O * L D 0 z)
              ≤ (opNorm (Δz z)ᴴ * opNorm O) * opNorm (L D 0 z) :=
                le_trans (opNorm_mul_le _ _)
                  (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _))
            _ = opNorm (Δz z) * opNorm (L D 0 z) * opNorm O := by rw [opNorm_conjTranspose]; ring
            _ ≤ (C_L * Real.exp (-c₂ * (r : ℝ))) * ckgFilterConst * opNorm O :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul (hΔ_bd z) (hL_unif 0 z).1 (opNorm_nonneg _) (by positivity))
                  (opNorm_nonneg _)
        have h2 : opNorm ((L DB 0 z)ᴴ * O * Δz z) ≤
            ckgFilterConst * (C_L * Real.exp (-c₂ * (r : ℝ))) * opNorm O := by
          calc opNorm ((L DB 0 z)ᴴ * O * Δz z)
              ≤ (opNorm (L DB 0 z)ᴴ * opNorm O) * opNorm (Δz z) :=
                le_trans (opNorm_mul_le _ _)
                  (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _))
            _ = opNorm (L DB 0 z) * opNorm (Δz z) * opNorm O := by rw [opNorm_conjTranspose]; ring
            _ ≤ ckgFilterConst * (C_L * Real.exp (-c₂ * (r : ℝ))) * opNorm O :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul (hL_unif 0 z).2 (hΔ_bd z) (opNorm_nonneg _) hc0.le)
                  (opNorm_nonneg _)
        calc opNorm ((Δz z)ᴴ * O * L D 0 z + (L DB 0 z)ᴴ * O * Δz z)
            ≤ opNorm ((Δz z)ᴴ * O * L D 0 z) + opNorm ((L DB 0 z)ᴴ * O * Δz z) := opNorm_add_le _ _
          _ ≤ (C_L * Real.exp (-c₂ * (r : ℝ))) * ckgFilterConst * opNorm O +
              ckgFilterConst * (C_L * Real.exp (-c₂ * (r : ℝ))) * opNorm O := add_le_add h1 h2
          _ = 2 * ckgFilterConst * C_L * Real.exp (-c₂ * (r : ℝ)) * opNorm O := by ring
      have hbd := superOpTensorId_le_of_cb_integral (ckgJumpHeisMap D Ux - ckgJumpHeisMap DB Ux) Φd
        (fun z => ckgGamma z * (2 * ckgFilterConst * C_L * Real.exp (-c₂ * (r : ℝ))))
        (integrable_ckgGamma.mul_const _) hΨ_eq hΦ_int (by
          intro k hk M z
          have hrew : Φd z = (ckgGamma z : ℂ) •
              (({ toFun := fun O => (Δz z)ᴴ * O * L D 0 z
                  map_add' := fun a b => by simp [Matrix.mul_add, Matrix.add_mul]
                  map_smul' := fun c a => by simp } : SuperOp d q Λ) +
               ({ toFun := fun O => (L DB 0 z)ᴴ * O * Δz z
                  map_add' := fun a b => by simp [Matrix.mul_add, Matrix.add_mul]
                  map_smul' := fun c a => by simp } : SuperOp d q Λ)) := by
            ext O i j; simp [Φd, ckgLRMap, mul_add]
          rw [hrew, superOpTensorId_smul, superOpTensorId_add, LinearMap.smul_apply,
            LinearMap.add_apply, opNorm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (ckgGamma_pos z), superOpTensorId_lrMul, superOpTensorId_lrMul]
          have h1 : opNorm ((Matrix.of fun (p₁ p₂ : Config d q Λ × Fin k) =>
                if p₁.2 = p₂.2 then (Δz z)ᴴ p₁.1 p₂.1 else 0) * M *
              (Matrix.of fun (p₁ p₂ : Config d q Λ × Fin k) =>
                if p₁.2 = p₂.2 then L D 0 z p₁.1 p₂.1 else 0)) ≤
              (C_L * Real.exp (-c₂ * (r : ℝ)) * ckgFilterConst) * opNorm M := by
            have hA0 := opNorm_kroneckerId_le k (Δz z)ᴴ
            rw [opNorm_conjTranspose] at hA0
            have hA := le_trans hA0 (hΔ_bd z)
            have hB := le_trans (opNorm_kroneckerId_le k (L D 0 z)) (hL_unif 0 z).1
            calc opNorm _ ≤ (opNorm _ * opNorm M) * opNorm _ :=
                  le_trans (opNorm_mul_le _ _)
                    (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _))
              _ ≤ ((C_L * Real.exp (-c₂ * (r : ℝ))) * opNorm M) * ckgFilterConst :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hA (opNorm_nonneg M)) hB (opNorm_nonneg _)
                    (mul_nonneg (by positivity) (opNorm_nonneg M))
              _ = (C_L * Real.exp (-c₂ * (r : ℝ)) * ckgFilterConst) * opNorm M := by ring
          have h2 : opNorm ((Matrix.of fun (p₁ p₂ : Config d q Λ × Fin k) =>
                if p₁.2 = p₂.2 then (L DB 0 z)ᴴ p₁.1 p₂.1 else 0) * M *
              (Matrix.of fun (p₁ p₂ : Config d q Λ × Fin k) =>
                if p₁.2 = p₂.2 then Δz z p₁.1 p₂.1 else 0)) ≤
              (ckgFilterConst * (C_L * Real.exp (-c₂ * (r : ℝ)))) * opNorm M := by
            have hA0 := opNorm_kroneckerId_le k (L DB 0 z)ᴴ
            rw [opNorm_conjTranspose] at hA0
            have hA := le_trans hA0 (hL_unif 0 z).2
            have hB := le_trans (opNorm_kroneckerId_le k (Δz z)) (hΔ_bd z)
            calc opNorm _ ≤ (opNorm _ * opNorm M) * opNorm _ :=
                  le_trans (opNorm_mul_le _ _)
                    (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _))
              _ ≤ (ckgFilterConst * opNorm M) * (C_L * Real.exp (-c₂ * (r : ℝ))) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hA (opNorm_nonneg M)) hB (opNorm_nonneg _)
                    (mul_nonneg hc0.le (opNorm_nonneg M))
              _ = (ckgFilterConst * (C_L * Real.exp (-c₂ * (r : ℝ)))) * opNorm M := by ring
          calc ckgGamma z * opNorm (_ + _)
              ≤ ckgGamma z * (opNorm _ + opNorm _) :=
                mul_le_mul_of_nonneg_left (opNorm_add_le _ _) (ckgGamma_pos z).le
            _ ≤ ckgGamma z * ((C_L * Real.exp (-c₂ * (r : ℝ)) * ckgFilterConst) * opNorm M +
                (ckgFilterConst * (C_L * Real.exp (-c₂ * (r : ℝ)))) * opNorm M) :=
                mul_le_mul_of_nonneg_left (add_le_add h1 h2) (ckgGamma_pos z).le
            _ = ckgGamma z * (2 * ckgFilterConst * C_L * Real.exp (-c₂ * (r : ℝ))) * opNorm M := by
                ring) (by
          intro k hk M
          have hcont : Continuous (fun z : ℝ => superOpTensorId k (Φd z) M) := by
            refine continuous_matrix fun p₁ p₂ => ?_
            let block : Op d q Λ := Matrix.of fun i j => M (i, p₁.2) (j, p₂.2)
            change Continuous (fun z : ℝ => (Φd z block) p₁.1 p₂.1)
            have hc_D := hLD_cont D hD_herm
            have hc_DB := hLD_cont DB hDB_herm
            have hc_Δ : Continuous (fun z : ℝ => Δz z) := hc_D.sub hc_DB
            have hc_Δs : Continuous (fun z : ℝ => (Δz z)ᴴ) := by
              simpa [Matrix.star_eq_conjTranspose] using hc_Δ.star
            have hc_DBs : Continuous (fun z : ℝ => (L DB 0 z)ᴴ) := by
              simpa [Matrix.star_eq_conjTranspose] using hc_DB.star
            have hc_g : Continuous (fun z : ℝ => (ckgGamma z : ℂ)) := by unfold ckgGamma; fun_prop
            exact (continuous_apply p₂.1).comp ((continuous_apply p₁.1).comp
              ((hc_g.smul ((hc_Δs.mul continuous_const).mul hc_D)).add
                (hc_g.smul ((hc_DBs.mul continuous_const).mul hc_Δ))))
          exact hcont.aestronglyMeasurable)
      intro k hk M
      have h := hbd k hk M
      rw [MeasureTheory.integral_mul_const, integral_ckgGamma_eq] at h
      have heq : Real.sqrt (2 * Real.pi) * (2 * ckgFilterConst * C_L * Real.exp (-c₂ * (r : ℝ))) =
          2 * ckgFilterConst * C_L * I_g * Real.exp (-c₂ * (r : ℝ)) := by dsimp only [I_g]; ring
      rwa [heq] at h
    -- Step C: Loss operator `R_D` and `R_D - R_{DB}` operator norm bounds
    have hR_unif : ∀ (M : Op d q Λ), M.IsHermitian →
        (∀ z : ℝ, opNorm (L M 0 z) ≤ ckgFilterConst) →
        opNorm (ckgR_op M Ux) ≤ ckgFilterConst ^ 2 * I_g := by
      intro M hM hMn
      unfold ckgR_op
      rw [ckgJumpHeisMap_eq_integral hM Ux 1]
      have hdom := integrable_ckgGamma.mul_const (ckgFilterConst ^ 2)
      have hint : MeasureTheory.Integrable (fun z : ℝ => (ckgGamma z : ℂ) •
          ((adFunc M (fun k => ckgFilter ckgFilterConst k z) Ux)ᴴ * 1 *
            adFunc M (fun k => ckgFilter ckgFilterConst k z) Ux)) := by
        have hc_L := hLD_cont M hM
        have hc_Ls : Continuous (fun z : ℝ => (L M 0 z)ᴴ) := by
          simpa [Matrix.star_eq_conjTranspose] using hc_L.star
        have hc_g : Continuous (fun z : ℝ => (ckgGamma z : ℂ)) := by unfold ckgGamma; fun_prop
        have heq : (fun z : ℝ => (ckgGamma z : ℂ) •
            ((adFunc M (fun k => ckgFilter ckgFilterConst k z) Ux)ᴴ * 1 *
              adFunc M (fun k => ckgFilter ckgFilterConst k z) Ux)) =
            fun z : ℝ => (ckgGamma z : ℂ) • ((L M 0 z)ᴴ * L M 0 z) := by
          funext z; simp [hJz_eq]
        rw [heq]
        refine hdom.mono' (hc_g.smul (hc_Ls.mul hc_L)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun z => ?_)
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ckgGamma_pos z)]
        apply mul_le_mul_of_nonneg_left _ (ckgGamma_pos z).le
        calc opNorm ((L M 0 z)ᴴ * L M 0 z) ≤ opNorm (L M 0 z)ᴴ * opNorm (L M 0 z) := opNorm_mul_le _ _
          _ = opNorm (L M 0 z) * opNorm (L M 0 z) := by rw [opNorm_conjTranspose]
          _ ≤ ckgFilterConst ^ 2 := by
              rw [sq]; exact mul_le_mul (hMn z) (hMn z) (opNorm_nonneg _) hc0.le
      calc opNorm (∫ z : ℝ, _)
          ≤ ∫ z : ℝ, ‖(ckgGamma z : ℂ) • ((adFunc M (fun k => ckgFilter ckgFilterConst k z) Ux)ᴴ * 1 *
              adFunc M (fun k => ckgFilter ckgFilterConst k z) Ux)‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ z : ℝ, ckgGamma z * ckgFilterConst ^ 2 := by
            apply MeasureTheory.integral_mono hint.norm hdom
            intro z; dsimp only
            rw [hJz_eq, Matrix.mul_one, norm_smul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (ckgGamma_pos z)]
            apply mul_le_mul_of_nonneg_left _ (ckgGamma_pos z).le
            calc opNorm ((L M 0 z)ᴴ * L M 0 z) ≤ opNorm (L M 0 z)ᴴ * opNorm (L M 0 z) := opNorm_mul_le _ _
              _ = opNorm (L M 0 z) * opNorm (L M 0 z) := by rw [opNorm_conjTranspose]
              _ ≤ ckgFilterConst ^ 2 := by
                  rw [sq]; exact mul_le_mul (hMn z) (hMn z) (opNorm_nonneg _) hc0.le
        _ = ckgFilterConst ^ 2 * I_g := by
            rw [MeasureTheory.integral_mul_const, integral_ckgGamma_eq]; dsimp only [I_g]; ring
    have hRD_norm : opNorm (ckgR_op D Ux) ≤ ckgFilterConst ^ 2 * I_g :=
      hR_unif D hD_herm (fun z => (hL_unif 0 z).1)
    have hRDB_norm : opNorm (ckgR_op DB Ux) ≤ ckgFilterConst ^ 2 * I_g :=
      hR_unif DB hDB_herm (fun z => (hL_unif 0 z).2)
    have hR_diff_norm : opNorm (ckgR_op D Ux - ckgR_op DB Ux) ≤
        2 * ckgFilterConst * C_L * I_g * Real.exp (-c₂ * (r : ℝ)) := by
      have h1 := hJump_diff 1 le_rfl (1 : Matrix (Config d q Λ × Fin 1) (Config d q Λ × Fin 1) ℂ)
      have h1_norm : opNorm (1 : Matrix (Config d q Λ × Fin 1) (Config d q Λ × Fin 1) ℂ) ≤ 1 :=
        opNorm_le_one_of_isUnitaryMat ⟨by simp, by simp⟩
      have h1_eq : opNorm (ckgR_op D Ux - ckgR_op DB Ux) ≤
          opNorm (superOpTensorId 1 (ckgJumpHeisMap D Ux - ckgJumpHeisMap DB Ux) 1) :=
        opNorm_le_opNorm_tensorId_one (ckgJumpHeisMap D Ux - ckgJumpHeisMap DB Ux)
      exact le_trans h1_eq (le_trans h1 (mul_le_of_le_one_right (by positivity) h1_norm))
    -- Step D & E: Coherent correction `H_{c, D}` uniform bound and difference bound (via helper lemmas)
    have hUx_norm : opNorm Ux ≤ 1 := opNorm_le_one_of_isUnitaryMat (onSitePauli_isUnitaryMat hx u)
    have hHcD_norm : opNorm (ckgHc_op D Ux) ≤ M_Hc :=
      ckg_Hc_unif_bound FA D Ux hD_herm hUx_norm C_lip1 hlip1
        (fun t z => (hL_unif t z).1) (fun t z ht => (hL_lip t z ht).1) hRD_norm
    have hHcDB_norm : opNorm (ckgHc_op DB Ux) ≤ M_Hc :=
      ckg_Hc_unif_bound FA DB Ux hDB_herm hUx_norm C_lip1 hlip1
        (fun t z => (hL_unif t z).2) (fun t z ht => (hL_lip t z ht).2.1) hRDB_norm
    have hHc_diff_norm : opNorm (ckgHc_op D Ux - ckgHc_op DB Ux) ≤
        M_Hc_loc * Real.exp (-c₂ * (r : ℝ)) :=
      ckg_Hc_diff_bound FA D DB Ux hD_herm hDB_herm hUx_norm C_L v_L c_L C_lip1 C_lip2
        hC_L hv_L hc_L hlip1 hlip2 r hL_unif hL_cut hL_lip hRD_norm hRDB_norm hHcD_norm hHcDB_norm
    -- Combine Jump + Loss + Coherent into `ckgLHeisCoupling D Ux` and `D - DB`!
    constructor
    · intro k hk M
      unfold ckgLHeisCoupling
      rw [superOpTensorId_add, superOpTensorId_add, LinearMap.add_apply, LinearMap.add_apply]
      have h1 := ckg_comm_cb (ckgHc_op D Ux) k M
      have h2 := hJump_unif k hk M
      have h3 := ckg_anti_cb (ckgR_op D Ux) k M
      have h1' : (2 * opNorm (ckgHc_op D Ux)) * opNorm M ≤ (2 * M_Hc) * opNorm M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHcD_norm zero_le_two) (opNorm_nonneg M)
      have h3' : opNorm (ckgR_op D Ux) * opNorm M ≤ (ckgFilterConst ^ 2 * I_g) * opNorm M :=
        mul_le_mul_of_nonneg_right hRD_norm (opNorm_nonneg M)
      calc opNorm (_ + _ + _) ≤ opNorm (_ + _) + opNorm _ := opNorm_add_le _ _
        _ ≤ opNorm _ + opNorm _ + opNorm _ := add_le_add (opNorm_add_le _ _) le_rfl
        _ ≤ (2 * M_Hc) * opNorm M + (ckgFilterConst ^ 2 * I_g) * opNorm M +
            (ckgFilterConst ^ 2 * I_g) * opNorm M := add_le_add (add_le_add (le_trans h1 h1') h2) (le_trans h3 h3')
        _ = B_unif_u * opNorm M := by dsimp only [B_unif_u]; ring
    · intro k hk M
      have hdiff_split : ckgLHeisCoupling D Ux - ckgLHeisCoupling DB Ux =
          ({ toFun := fun O => Complex.I • ((ckgHc_op D Ux - ckgHc_op DB Ux) * O -
                O * (ckgHc_op D Ux - ckgHc_op DB Ux))
             map_add' := fun a b => by ext i j; simp [Matrix.mul_add, Matrix.add_mul]; ring
             map_smul' := fun c a => by ext i j; simp; ring } : SuperOp d q Λ) +
          (ckgJumpHeisMap D Ux - ckgJumpHeisMap DB Ux) +
          ({ toFun := fun O => (-(1 / 2 : ℂ)) • ((ckgR_op D Ux - ckgR_op DB Ux) * O +
                O * (ckgR_op D Ux - ckgR_op DB Ux))
             map_add' := fun a b => by ext i j; simp [Matrix.mul_add, Matrix.add_mul]; ring
             map_smul' := fun c a => by ext i j; simp; ring } : SuperOp d q Λ) := by
        ext O i j
        simp only [ckgLHeisCoupling, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.coe_mk,
          AddHom.coe_mk, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_apply, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul]
        ring
      change opNorm (superOpTensorId k (ckgLHeisCoupling D Ux - ckgLHeisCoupling DB Ux) M) ≤ _
      rw [hdiff_split, superOpTensorId_add, superOpTensorId_add, LinearMap.add_apply, LinearMap.add_apply]
      have h1 := ckg_comm_cb (ckgHc_op D Ux - ckgHc_op DB Ux) k M
      have h2 := hJump_diff k hk M
      have h3 := ckg_anti_cb (ckgR_op D Ux - ckgR_op DB Ux) k M
      have h1' : (2 * opNorm (ckgHc_op D Ux - ckgHc_op DB Ux)) * opNorm M ≤
          (2 * M_Hc_loc * Real.exp (-c₂ * (r : ℝ))) * opNorm M :=
        mul_le_mul_of_nonneg_right (by linarith) (opNorm_nonneg M)
      have h3' : opNorm (ckgR_op D Ux - ckgR_op DB Ux) * opNorm M ≤
          (2 * ckgFilterConst * C_L * I_g * Real.exp (-c₂ * (r : ℝ))) * opNorm M :=
        mul_le_mul_of_nonneg_right hR_diff_norm (opNorm_nonneg M)
      calc opNorm (_ + _ + _) ≤ opNorm (_ + _) + opNorm _ := opNorm_add_le _ _
        _ ≤ opNorm _ + opNorm _ + opNorm _ := add_le_add (opNorm_add_le _ _) le_rfl
        _ ≤ (2 * M_Hc_loc * Real.exp (-c₂ * (r : ℝ))) * opNorm M +
            (2 * ckgFilterConst * C_L * I_g * Real.exp (-c₂ * (r : ℝ))) * opNorm M +
            (2 * ckgFilterConst * C_L * I_g * Real.exp (-c₂ * (r : ℝ))) * opNorm M :=
            add_le_add (add_le_add (le_trans h1 h1') h2) (le_trans h3 h3')
        _ = B_loc_u * Real.exp (-c₂ * (r : ℝ)) * opNorm M := by dsimp only [B_loc_u]; ring
  -- Sum over `u ≠ 0` to bound `ckgLHeisSite D hx` and `ckgLHeisSite D hx - ckgLHeisSite DB hx`!
  have hcard : ((Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0)).card : ℝ) ≤ (4 ^ q : ℝ) := by
    have h1 : (Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0)).card ≤ 4 ^ q := by
      simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin (4 ^ q))) _
    exact_mod_cast h1
  constructor
  · refine superOpCBNorm_le_of_bound _ hC₂.le fun k hk M => ?_
    unfold ckgLHeisSite
    rw [superOpTensorId_sum, LinearMap.sum_apply]
    calc opNorm (∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
            superOpTensorId k (ckgLHeisCoupling D (onSitePauli hx u)) M)
        ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
            opNorm (superOpTensorId k (ckgLHeisCoupling D (onSitePauli hx u)) M) := norm_sum_le _ _
      _ ≤ ∑ _u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0), (B_unif_u * opNorm M) :=
          Finset.sum_le_sum fun u _ => (hcoupling u).1 k hk M
      _ = ((Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0)).card : ℝ) * (B_unif_u * opNorm M) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 ^ q : ℝ) * (B_unif_u * opNorm M) :=
          mul_le_mul_of_nonneg_right hcard (mul_nonneg (by positivity) (opNorm_nonneg M))
      _ ≤ C₂ * opNorm M := by
          have hB_le : (4 ^ q : ℝ) * B_unif_u ≤ C₂ := by
            have h1 : B_unif_u ≤ max B_unif_u B_loc_u := le_max_left _ _
            have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (4 ^ q : ℝ))
            dsimp only [C₂]; linarith
          calc (4 ^ q : ℝ) * (B_unif_u * opNorm M) = ((4 ^ q : ℝ) * B_unif_u) * opNorm M := by ring
            _ ≤ C₂ * opNorm M := mul_le_mul_of_nonneg_right hB_le (opNorm_nonneg M)
  · refine superOpCBNorm_le_of_bound _ (by positivity) fun k hk M => ?_
    have hsub_sum : ckgLHeisSite D hx - ckgLHeisSite DB hx =
        ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
          (ckgLHeisCoupling D (onSitePauli hx u) - ckgLHeisCoupling DB (onSitePauli hx u)) := by
      unfold ckgLHeisSite; rw [Finset.sum_sub_distrib]
    rw [hsub_sum, superOpTensorId_sum, LinearMap.sum_apply]
    calc opNorm _ ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
            opNorm (superOpTensorId k (ckgLHeisCoupling D (onSitePauli hx u) -
              ckgLHeisCoupling DB (onSitePauli hx u)) M) := norm_sum_le _ _
      _ ≤ ∑ _u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
            (B_loc_u * Real.exp (-c₂ * (r : ℝ)) * opNorm M) :=
          Finset.sum_le_sum fun u _ => (hcoupling u).2 k hk M
      _ = ((Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0)).card : ℝ) *
            (B_loc_u * Real.exp (-c₂ * (r : ℝ)) * opNorm M) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 ^ q : ℝ) * (B_loc_u * Real.exp (-c₂ * (r : ℝ)) * opNorm M) :=
          mul_le_mul_of_nonneg_right hcard (mul_nonneg (by positivity) (opNorm_nonneg M))
      _ ≤ C₂ * Real.exp (-c₂ * (r : ℝ)) * opNorm M := by
          have hB_le : (4 ^ q : ℝ) * B_loc_u ≤ C₂ := by
            have h1 : B_loc_u ≤ max B_unif_u B_loc_u := le_max_right _ _
            have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (4 ^ q : ℝ))
            dsimp only [C₂]; linarith
          calc (4 ^ q : ℝ) * (B_loc_u * Real.exp (-c₂ * (r : ℝ)) * opNorm M)
              = ((4 ^ q : ℝ) * B_loc_u) * (Real.exp (-c₂ * (r : ℝ)) * opNorm M) := by ring
            _ ≤ C₂ * (Real.exp (-c₂ * (r : ℝ)) * opNorm M) :=
                mul_le_mul_of_nonneg_right hB_le (mul_nonneg (Real.exp_pos _).le (opNorm_nonneg M))
            _ = C₂ * Real.exp (-c₂ * (r : ℝ)) * opNorm M := by ring

/-- **Proof of Lemma 1.2 (Local estimates for the Gaussian CKG sampler)**. -/
theorem lem_1_2_local_estimates_proved {d q r₀ : ℕ} {J : ℝ}
    (LR : LiebRobinsonInputs d q r₀ J) (FA : ClassicalFourierInputs)
    (CDL : CitedCKGAndCDL d q r₀ J) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      (∀ (I : Interaction d q r₀ J) (Λ E : Finset (Site d)) (hE : E ⊆ Λ)
        (x : Site d) (hx : x ∈ Λ) (r : ℕ) (K : Op d q E),
        K.IsHermitian → Disjoint (ball Λ x r) E →
        let D := inducedHam I Λ + embedOp hE K
        let DB := embedOp (Finset.filter_subset _ _) (inducedHam I (ball Λ x r))
        (∀ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
          MeasureTheory.Integrable (fun p : ℝ × ℝ =>
            ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2)) ^ 2) ∧
          MeasureTheory.Integrable (fun p : ℝ × ℝ =>
            ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2 -
              ckgBLin DB hx u p.1 p.2)) ^ 2)) ∧
        Real.sqrt (∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
          ∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2)) ^ 2) ≤ C ∧
        Real.sqrt (∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
          ∫ p : ℝ × ℝ, ckgMuDensity p *
            (superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DB hx u p.1 p.2)) ^ 2) ≤
          C * Real.exp (-c * (r : ℝ))) ∧
      (∀ (I : Interaction d q r₀ J) (Λ E : Finset (Site d)) (hE : E ⊆ Λ)
        (x : Site d) (hx : x ∈ Λ) (r : ℕ) (K : Op d q E),
        K.IsHermitian → Disjoint (ball Λ x r) E →
        let D := inducedHam I Λ + embedOp hE K
        let DB := embedOp (Finset.filter_subset _ _) (inducedHam I (ball Λ x r))
        superOpCBNorm (ckgLHeisSite D hx) ≤ C ∧
        superOpCBNorm (ckgLHeisSite D hx - ckgLHeisSite DB hx) ≤ C * Real.exp (-c * (r : ℝ))) ∧
      (∀ (I : Interaction d q r₀ J) (Λ X : Finset (Site d)) (hX : X ⊆ Λ) (O : Op d q X)
        (y : Site d) (hy : y ∈ Λ) (W : Op d q {y}) (t : ℝ),
        IsUnitaryMat W →
        let D := inducedHam I Λ
        let Wy := embedOp (Finset.singleton_subset_iff.mpr hy) W
        (0 ≤ t →
          opNorm (evolveHeis D t (embedOp hX O) * Wy - Wy * evolveHeis D t (embedOp hX O)) ≤
            C * opNorm O * ∑ z ∈ X, Real.exp (C * t - c * (l1Dist z y : ℝ))) ∧
        opNorm (alphaConj D (Complex.I * (t : ℂ)) (embedOp hX O) * Wy -
          Wy * alphaConj D (Complex.I * (t : ℂ)) (embedOp hX O)) ≤
          C * opNorm O * ∑ z ∈ X, Real.exp (C * |t| - c * (l1Dist z y : ℝ))) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, hp1⟩ := lemma12_part1 LR
  obtain ⟨C₂, c₂, hC₂, hc₂, hp2⟩ := lemma12_part2 LR FA
  obtain ⟨C_p, v_p, c_p, hCp, hvp, hcp, hduh⟩ := LR.duhamel_semigroup_lr C₂ c₂ hC₂ hc₂
  let C : ℝ := max (max C₁ C₂) (max (max C_p v_p) (max LR.C_lr LR.v_lr))
  let c : ℝ := min (min c₁ c₂) (min c_p LR.c_lr)
  have hC : 0 < C := lt_of_lt_of_le (lt_of_lt_of_le hC₁ (le_max_left _ _)) (le_max_left _ _)
  have hc : 0 < c := lt_min (lt_min hc₁ hc₂) (lt_min hcp LR.hc_lr)
  have hC₁_le : C₁ ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC₂_le : C₂ ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCp_le : C_p ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have hvp_le : v_p ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have hClr_le : LR.C_lr ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hvlr_le : LR.v_lr ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hc₁_ge : c ≤ c₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hc₂_ge : c ≤ c₂ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hcp_ge : c ≤ c_p := le_trans (min_le_right _ _) (min_le_left _ _)
  have hclr_ge : c ≤ LR.c_lr := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨C, c, hC, hc, ?_, ?_, ?_⟩
  · intro I Λ E hE x hx r K hK hDisj
    obtain ⟨hInt, hUnif, hLoc⟩ := hp1 I Λ E hE x hx r K hK hDisj
    refine ⟨hInt, le_trans hUnif hC₁_le, le_trans hLoc ?_⟩
    exact mul_le_mul hC₁_le (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) r]))
      (Real.exp_pos _).le hC.le
  · intro I Λ E hE x hx r K hK hDisj
    obtain ⟨hUnif, hLoc⟩ := hp2 I Λ E hE x hx r K hK hDisj
    refine ⟨le_trans hUnif hC₂_le, le_trans hLoc ?_⟩
    exact mul_le_mul hC₂_le (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) r]))
      (Real.exp_pos _).le hC.le
  · intro I Λ X hX O y hy W t hW
    dsimp only
    let D := inducedHam I Λ
    have hD_herm : D.IsHermitian := inducedHam_isHermitian I Λ
    constructor
    · intro ht
      have hL_bd : ∀ x (hx : x ∈ Λ), superOpCBNorm (ckgLHeisSite D hx) ≤ C₂ := fun x hx => by
        have h := (hp2 I Λ ∅ (Finset.empty_subset Λ) x hx 0 0 Matrix.isHermitian_zero
          (Finset.disjoint_empty_right _)).1
        simpa [D, embedOp_zero] using h
      have hL_contr : ∀ (S : Finset (Site d)) (hS : S ⊆ Λ) (s : ℝ), 0 ≤ s →
          superOpCBNorm (expSuperOp (∑ x ∈ S.attach, ckgLHeisSite D (hS x.2)) s) ≤ 1 :=
        fun S hS s hs => CDL.ckg_subset_heis_contractive Λ S hS D hD_herm s hs
      have hL_shell : ∀ x (hx : x ∈ Λ) (j : ℕ), ∃ Φ : SuperOp d q Λ,
          SuperOpSupportedIn (ball Λ x j) (Finset.filter_subset _ _) Φ ∧
          Φ 1 = 0 ∧ superOpCBNorm (ckgLHeisSite D hx - Φ) ≤ C₂ * Real.exp (-c₂ * (j : ℝ)) := by
        intro x hx j
        let B := ball Λ x j
        have hB : B ⊆ Λ := Finset.filter_subset _ _
        have hxB : x ∈ B := Finset.mem_filter.mpr ⟨hx, by
          rw [(proof_core_lattice_and_coloring.1 d x x x).1]; exact Nat.zero_le j⟩
        let DB := embedOp (Finset.filter_subset _ _) (inducedHam I (ball Λ x j))
        refine ⟨ckgLHeisSite DB hx, ?_, ckgLHeisSite_one DB hx, ?_⟩
        · exact superOpSupportedIn_ckgLHeisSite FA hB (inducedHam_isHermitian I B) hxB
        · have h := (hp2 I Λ ∅ (Finset.empty_subset Λ) x hx j 0 Matrix.isHermitian_zero
            (Finset.disjoint_empty_right _)).2
          simpa [D, DB, embedOp_zero] using h
      have hlr := hduh Λ X hX (fun x hx => ckgLHeisSite D hx) hL_bd hL_contr hL_shell O y hy W t ht hW
      refine le_trans hlr ?_
      apply mul_le_mul (mul_le_mul_of_nonneg_right hCp_le (opNorm_nonneg O))
      · apply Finset.sum_le_sum; intro z _
        exact Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (l1Dist z y)])
      · exact Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
      · exact mul_nonneg hC.le (opNorm_nonneg O)
    · have hlr := LR.hamiltonian_lr_comm I Λ X hX O y hy W t hW
      refine le_trans hlr ?_
      apply mul_le_mul (mul_le_mul_of_nonneg_right hClr_le (opNorm_nonneg O))
      · apply Finset.sum_le_sum; intro z _
        exact Real.exp_le_exp.mpr (by nlinarith [abs_nonneg t, Nat.cast_nonneg (α := ℝ) (l1Dist z y)])
      · exact Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
      · exact mul_nonneg hC.le (opNorm_nonneg O)

end Lemma12Parts

end QuantumThermalization
