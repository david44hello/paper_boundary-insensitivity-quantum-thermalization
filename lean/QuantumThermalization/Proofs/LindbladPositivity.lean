-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Defs.GaussianCKG
import QuantumThermalization.Proofs.SpinAlgebraProps
import QuantumThermalization.Proofs.MatrixTraceProps
import QuantumThermalization.Proofs.SitewiseWiring
import QuantumThermalization.Proofs.ExteriorCut
import QuantumThermalization.Proofs.SuperOpNorms
import QuantumThermalization.Proofs.CKGIntegralRep
import QuantumThermalization.Proofs.SemigroupDuhamel

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Gaussian CKG generators generate completely positive semigroups

For a finite index type `n` a superoperator `T` on `Matrix n n ℂ` is completely positive
(`IsCPMap T`) if `T ⊗ id_k` maps positive semidefinite matrices to positive semidefinite
matrices for every `k`. This file proves:
1. `tendsto_one_add_pow_exp`: `(1 + L / N + M / N²)^N → exp L` in a complex Banach algebra;
2. `isCPMap_expSuperOp`: if `L X = Φ X + G X + X Gᴴ` with `Φ` completely positive, then `e^{tL}`
   is completely positive for `t ≥ 0`, as the limit of the powers of
   `X ↦ (1 + s G) X (1 + s G)ᴴ + s Φ X` at `s = t / N`;
3. `superOpCBNorm_le_one_of_isCPMap`: a unital completely positive map is a complete contraction;
4. `isState_expSuperOp_of_dual`: the trace dual of a unital completely positive semigroup
   preserves states;
5. `isGKLSForm_ckgLHeisCoupling`: the Heisenberg generator of one Gaussian coupling has the form
   of item 2;
6. the three statements `ckg_evolve_preserves_state_proved`,
   `ckg_tensor_evolve_preserves_state_proved` and `ckg_subset_heis_contractive_proved`.
-/

@[expose] public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder
open Filter Topology

/-! ### 1. A power limit for the exponential in a Banach algebra -/

section PowerLimit

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

private lemma norm_exp_le_exp_norm_of_norm_one_le (h1 : ‖(1 : 𝔸)‖ ≤ 1) (x : 𝔸) :
    ‖NormedSpace.exp x‖ ≤ Real.exp ‖x‖ := by
  have hsum := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) x
  have hreal : HasSum (fun k : ℕ => ‖x‖ ^ k / (k.factorial : ℝ)) (Real.exp ‖x‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ‖x‖
  refine hsum.norm_le_of_bounded hreal fun k => ?_
  have hpow : ‖x ^ k‖ ≤ ‖x‖ ^ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using h1
    · exact norm_pow_le' x hk
  rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

omit [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] in
private lemma norm_pow_le_of_one_le (h1 : ‖(1 : 𝔸)‖ ≤ 1) {p : 𝔸} {m : ℝ}
    (hp : ‖p‖ ≤ m) (N : ℕ) : ‖p ^ N‖ ≤ m ^ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using h1
  · exact (norm_pow_le' p hN).trans (pow_le_pow_left₀ (norm_nonneg p) hp N)

omit [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] in
/-- Telescoping bound for the difference of two powers. -/
private lemma norm_pow_sub_pow_le_mul (h1 : ‖(1 : 𝔸)‖ ≤ 1) {p r : 𝔸} {m : ℝ} (hm : 1 ≤ m)
    (hp : ‖p‖ ≤ m) (hr : ‖r‖ ≤ m) (N : ℕ) :
    ‖p ^ N - r ^ N‖ ≤ N * m ^ N * ‖p - r‖ := by
  have hm0 : 0 ≤ m := zero_le_one.trans hm
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : p ^ (N + 1) - r ^ (N + 1) = p ^ N * (p - r) + (p ^ N - r ^ N) * r := by
      rw [pow_succ, pow_succ]; noncomm_ring
    have hN : m ^ N ≤ m ^ (N + 1) := pow_le_pow_right₀ hm (Nat.le_succ N)
    calc ‖p ^ (N + 1) - r ^ (N + 1)‖
        ≤ ‖p ^ N * (p - r)‖ + ‖(p ^ N - r ^ N) * r‖ := by rw [hsplit]; exact norm_add_le _ _
      _ ≤ m ^ N * ‖p - r‖ + (N * m ^ N * ‖p - r‖) * m := by
          refine add_le_add ((norm_mul_le _ _).trans ?_) ((norm_mul_le _ _).trans ?_)
          · exact mul_le_mul_of_nonneg_right (norm_pow_le_of_one_le h1 hp N) (norm_nonneg _)
          · exact mul_le_mul ih hr (norm_nonneg _) (by positivity)
      _ ≤ m ^ (N + 1) * ‖p - r‖ + (N * m ^ N * ‖p - r‖) * m :=
          add_le_add (mul_le_mul_of_nonneg_right hN (norm_nonneg _)) le_rfl
      _ = ((N + 1 : ℕ) : ℝ) * m ^ (N + 1) * ‖p - r‖ := by push_cast; ring

private lemma tendsto_natCast_inv_nhdsNE :
    Tendsto (fun N : ℕ => ((N : ℂ))⁻¹) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact tendsto_inv_atTop_nhds_zero_nat
  · filter_upwards [eventually_gt_atTop 0] with N hN
    simpa using hN.ne'

/-- `N (exp (L / N) - 1) → L`. -/
private lemma tendsto_natCast_smul_exp_sub_one (L : 𝔸) :
    Tendsto (fun N : ℕ => (N : ℂ) • (NormedSpace.exp (((N : ℂ))⁻¹ • L) - 1)) atTop (𝓝 L) := by
  have hderiv : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • L)) L 0 := by
    have h := hasDerivAt_exp_smul_const (𝕂 := ℂ) L (0 : ℂ)
    simpa using h
  have hslope := hderiv.tendsto_slope_zero.comp tendsto_natCast_inv_nhdsNE
  refine hslope.congr fun N => ?_
  simp

/-- The power limit `(1 + L / N + M / N²)^N → exp L`. -/
theorem tendsto_one_add_pow_exp (h1 : ‖(1 : 𝔸)‖ ≤ 1) (L M : 𝔸) :
    Tendsto (fun N : ℕ => (1 + ((N : ℂ))⁻¹ • L + (((N : ℂ))⁻¹ ^ 2) • M) ^ N) atTop
      (𝓝 (NormedSpace.exp L)) := by
  let pp : ℕ → 𝔸 := fun N => 1 + ((N : ℂ))⁻¹ • L + (((N : ℂ))⁻¹ ^ 2) • M
  let rr : ℕ → 𝔸 := fun N => NormedSpace.exp (((N : ℂ))⁻¹ • L)
  let cc : ℝ := ‖L‖ + ‖M‖
  have hcc : 0 ≤ cc := by positivity
  have hdiff : Tendsto (fun N : ℕ => (N : ℂ) • (pp N - rr N)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ => ((N : ℂ))⁻¹) atTop (𝓝 0) :=
      tendsto_natCast_inv_nhdsNE.mono_right nhdsWithin_le_nhds
    have hM : Tendsto (fun N : ℕ => ((N : ℂ))⁻¹ • M) atTop (𝓝 0) := by
      simpa using hinv.smul_const M
    have hlim := (hM.add_const L).sub (tendsto_natCast_smul_exp_sub_one L)
    rw [zero_add, sub_self] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have e1 : (N : ℂ) • (((N : ℂ))⁻¹ • L) = L := smul_inv_smul₀ hN0 L
    have e2 : (N : ℂ) • ((((N : ℂ))⁻¹ ^ 2) • M) = ((N : ℂ))⁻¹ • M := by
      rw [smul_smul]; congr 1; field_simp
    simp only [pp, rr, smul_sub, smul_add, e1, e2]
    abel
  have hbound : ∀ N : ℕ, 0 < N →
      ‖pp N ^ N - NormedSpace.exp L‖ ≤ Real.exp cc * ‖(N : ℂ) • (pp N - rr N)‖ := by
    intro N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have hninv : ‖((N : ℂ))⁻¹‖ = (N : ℝ)⁻¹ := by rw [norm_inv, Complex.norm_natCast]
    have hinv_le : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
    have hinv_nn : 0 ≤ (N : ℝ)⁻¹ := by positivity
    have hpp : ‖pp N‖ ≤ Real.exp (cc / N) := by
      have hsq : ((N : ℝ)⁻¹) ^ 2 * ‖M‖ ≤ (N : ℝ)⁻¹ * ‖M‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg M)
        rw [sq]; exact mul_le_of_le_one_left hinv_nn hinv_le
      calc ‖pp N‖ ≤ ‖(1 : 𝔸)‖ + ‖((N : ℂ))⁻¹ • L‖ + ‖(((N : ℂ))⁻¹ ^ 2) • M‖ := norm_add₃_le
        _ = ‖(1 : 𝔸)‖ + (N : ℝ)⁻¹ * ‖L‖ + ((N : ℝ)⁻¹) ^ 2 * ‖M‖ := by
            rw [norm_smul, norm_smul, norm_pow, hninv]
        _ ≤ 1 + (N : ℝ)⁻¹ * ‖L‖ + (N : ℝ)⁻¹ * ‖M‖ := by gcongr
        _ = cc / N + 1 := by simp only [cc]; ring
        _ ≤ Real.exp (cc / N) := Real.add_one_le_exp _
    have hrr : ‖rr N‖ ≤ Real.exp (cc / N) := by
      refine (norm_exp_le_exp_norm_of_norm_one_le h1 _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_smul, hninv, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg M)) hinv_nn
    have hexp : rr N ^ N = NormedSpace.exp L := by
      let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
      change (NormedSpace.exp (((N : ℂ))⁻¹ • L)) ^ N = _
      rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ hN0]
    have hm : (1 : ℝ) ≤ Real.exp (cc / N) := Real.one_le_exp (by positivity)
    have hpowm : Real.exp (cc / N) ^ N = Real.exp cc := by
      rw [← Real.exp_nat_mul]; congr 1; field_simp
    calc ‖pp N ^ N - NormedSpace.exp L‖ = ‖pp N ^ N - rr N ^ N‖ := by rw [hexp]
      _ ≤ N * Real.exp (cc / N) ^ N * ‖pp N - rr N‖ := norm_pow_sub_pow_le_mul h1 hm hpp hrr N
      _ = Real.exp cc * ‖(N : ℂ) • (pp N - rr N)‖ := by
          rw [hpowm, norm_smul, Complex.norm_natCast]; ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hup : Tendsto (fun N : ℕ => Real.exp cc * ‖(N : ℂ) • (pp N - rr N)‖) atTop (𝓝 0) := by
    simpa using hdiff.norm.const_mul (Real.exp cc)
  refine squeeze_zero' (Eventually.of_forall fun N => norm_nonneg _) ?_ hup
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact hbound N hN

end PowerLimit

/-! ### 2. Completely positive maps -/

section CompletelyPositive

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Complete positivity: `T ⊗ id_k` preserves positive semidefinite matrices for every `k`. -/
def IsCPMap (T : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  ∀ (k : ℕ) (M : Matrix (n × Fin k) (n × Fin k) ℂ), M.PosSemidef →
    (superOpTensorId k T M).PosSemidef

lemma isCPMap_id : IsCPMap (LinearMap.id : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :=
  fun _ _ hM => hM

lemma isCPMap_zero : IsCPMap (0 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) := fun k M _ => by
  have h0 : superOpTensorId k (0 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) M = 0 := by ext p r; rfl
  rw [h0]; exact Matrix.PosSemidef.zero

lemma IsCPMap.comp {S T : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hS : IsCPMap S) (hT : IsCPMap T) :
    IsCPMap (S.comp T) := fun k M hM => hS k _ (hT k M hM)

lemma IsCPMap.add {S T : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hS : IsCPMap S) (hT : IsCPMap T) :
    IsCPMap (S + T) := fun k M hM => by
  rw [superOpTensorId_add]; exact (hS k M hM).add (hT k M hM)

lemma IsCPMap.smul {T : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hT : IsCPMap T) {s : ℝ} (hs : 0 ≤ s) :
    IsCPMap ((s : ℂ) • T) := fun k M hM => by
  rw [superOpTensorId_smul]
  exact (hT k M hM).smul (Complex.zero_le_real.mpr hs)

/-- `O ↦ A O Aᴴ` is completely positive. -/
lemma isCPMap_of_sandwich {T : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (A : Matrix n n ℂ)
    (hT : ∀ O, T O = A * O * Aᴴ) : IsCPMap T := fun k M hM => by
  have hTeq : T = ({ toFun := fun O => A * O * Aᴴ
                     map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
                     map_smul' := fun c X => by simp } : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :=
    LinearMap.ext hT
  rw [hTeq, superOpTensorId_lrMul]
  have hadj : (Matrix.of fun (p r : n × Fin k) => if p.2 = r.2 then Aᴴ p.1 r.1 else 0) =
      (Matrix.of fun (p r : n × Fin k) => if p.2 = r.2 then A p.1 r.1 else 0)ᴴ := by
    ext p r
    by_cases hpr : p.2 = r.2
    · simp [hpr]
    · simp [hpr, Ne.symm hpr]
  rw [hadj]
  exact hM.mul_mul_conjTranspose_same _

/-- Powers of a completely positive map (in the algebra of continuous linear maps). -/
lemma isCPMap_clm_pow {T : Matrix n n ℂ →L[ℂ] Matrix n n ℂ} (hT : IsCPMap T.toLinearMap) (N : ℕ) :
    IsCPMap (T ^ N).toLinearMap := by
  induction N with
  | zero => exact isCPMap_id
  | succ N ih =>
    rw [pow_succ]
    exact ih.comp hT

/-- Complete positivity passes to limits. -/
lemma isCPMap_of_tendsto {T : ℕ → (Matrix n n ℂ →L[ℂ] Matrix n n ℂ)}
    {S : Matrix n n ℂ →L[ℂ] Matrix n n ℂ} (hlim : Tendsto T atTop (𝓝 S))
    (hT : ∀ N, IsCPMap (T N).toLinearMap) : IsCPMap S.toLinearMap := fun k M hM => by
  let evalM : (Matrix n n ℂ →L[ℂ] Matrix n n ℂ) →ₗ[ℂ] Matrix (n × Fin k) (n × Fin k) ℂ :=
    { toFun := fun R => superOpTensorId k R.toLinearMap M
      map_add' := fun _ _ => by ext p r; rfl
      map_smul' := fun _ _ => by ext p r; rfl }
  have hcont : Continuous evalM := evalM.continuous_of_finiteDimensional
  exact Matrix.posSemidef_is_closed.mem_of_tendsto ((hcont.tendsto S).comp hlim)
    (Eventually.of_forall fun N => hT N k M hM)

/-- A matrix-valued function with integrable entries is integrable. -/
lemma integrable_matrix_of_entries {ι m : Type*} [Fintype m] [DecidableEq m] [MeasurableSpace ι]
    {μ : MeasureTheory.Measure ι} {F : ι → Matrix m m ℂ}
    (hF : ∀ i j, MeasureTheory.Integrable (fun z => F z i j) μ) :
    MeasureTheory.Integrable F μ := by
  have hrep : F = fun z => ∑ i : m, ∑ j : m, F z i j • Matrix.single i j (1 : ℂ) := by
    funext z
    conv_lhs => rw [Matrix.matrix_eq_sum_single (F z)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hrep]
  exact MeasureTheory.integrable_finsetSum _ fun i _ =>
    MeasureTheory.integrable_finsetSum _ fun j _ => (hF i j).smul_const _

/-- Evaluation of one matrix entry as a continuous linear functional. -/
private noncomputable def entryCLM {m : Type*} [Fintype m] [DecidableEq m] (i j : m) :
    Matrix m m ℂ →L[ℂ] ℂ :=
  ({ toFun := fun X => X i j
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Matrix m m ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap

private lemma integral_matrix_apply {ι m : Type*} [Fintype m] [DecidableEq m] [MeasurableSpace ι]
    {μ : MeasureTheory.Measure ι} {F : ι → Matrix m m ℂ} (hF : MeasureTheory.Integrable F μ)
    (i j : m) : (∫ z, F z ∂μ) i j = ∫ z, F z i j ∂μ :=
  ((entryCLM i j).integral_comp_comm hF).symm

/-- An integral of completely positive maps is completely positive. -/
lemma isCPMap_of_integral {ι : Type*} [MeasurableSpace ι] {μ : MeasureTheory.Measure ι}
    {T : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (Φ : ι → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ))
    (hT : ∀ O, T O = ∫ z, Φ z O ∂μ) (hint : ∀ O, MeasureTheory.Integrable (fun z => Φ z O) μ)
    (hΦ : ∀ z, IsCPMap (Φ z)) : IsCPMap T := fun k M hM => by
  have hentry : ∀ (O : Matrix n n ℂ) (i j : n),
      MeasureTheory.Integrable (fun z => Φ z O i j) μ := fun O i j =>
    (entryCLM i j).integrable_comp (hint O)
  have hMint : MeasureTheory.Integrable (fun z => superOpTensorId k (Φ z) M) μ :=
    integrable_matrix_of_entries fun p r => hentry _ p.1 r.1
  have hMeq : superOpTensorId k T M = ∫ z, superOpTensorId k (Φ z) M ∂μ := by
    ext p r
    rw [integral_matrix_apply hMint]
    change T _ p.1 r.1 = _
    rw [hT, integral_matrix_apply (hint _)]
    rfl
  rw [hMeq]
  have hnn : (0 : Matrix (n × Fin k) (n × Fin k) ℂ) ≤ ∫ z, superOpTensorId k (Φ z) M ∂μ :=
    MeasureTheory.integral_nonneg_of_ae
      (Eventually.of_forall fun z => Matrix.nonneg_iff_posSemidef.mpr (hΦ z k M hM))
  exact Matrix.nonneg_iff_posSemidef.mp hnn

/-- A completely positive map preserves positive semidefinite matrices. -/
lemma IsCPMap.posSemidef {T : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hT : IsCPMap T)
    {X : Matrix n n ℂ} (hX : X.PosSemidef) : (T X).PosSemidef :=
  (hT 1 _ (hX.submatrix (Prod.fst : n × Fin 1 → n))).submatrix (fun i : n => (i, (0 : Fin 1)))

end CompletelyPositive

/-! ### 3. Semigroups whose generator has the form `Φ + G · + · Gᴴ` -/

section Generators

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `L X = Φ X + G X + X Gᴴ` with a completely positive `Φ`. -/
def IsGKLSForm (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  ∃ (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (G : Matrix n n ℂ), IsCPMap Φ ∧
    ∀ X, L X = Φ X + G * X + X * Gᴴ

lemma isGKLSForm_zero : IsGKLSForm (0 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :=
  ⟨0, 0, isCPMap_zero, fun X => by simp⟩

lemma IsGKLSForm.add {L K : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hL : IsGKLSForm L)
    (hK : IsGKLSForm K) : IsGKLSForm (L + K) := by
  obtain ⟨Φ, G, hΦ, hLe⟩ := hL
  obtain ⟨Ψ, H, hΨ, hKe⟩ := hK
  refine ⟨Φ + Ψ, G + H, hΦ.add hΨ, fun X => ?_⟩
  rw [LinearMap.add_apply, hLe, hKe, LinearMap.add_apply, Matrix.conjTranspose_add,
    Matrix.add_mul, Matrix.mul_add]
  abel

lemma isGKLSForm_sum {ι : Type*} (s : Finset ι) {L : ι → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)}
    (hL : ∀ i ∈ s, IsGKLSForm (L i)) : IsGKLSForm (∑ i ∈ s, L i) :=
  Finset.sum_induction L IsGKLSForm (fun _ _ => IsGKLSForm.add) isGKLSForm_zero hL

/-- The semigroup of a generator `Φ + G · + · Gᴴ` is completely positive. -/
theorem isCPMap_expSuperOp {L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hL : IsGKLSForm L)
    {t : ℝ} (ht : 0 ≤ t) : IsCPMap (expSuperOp L t) := by
  obtain ⟨Φ, G, hΦ, hLe⟩ := hL
  let Kt : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
    { toFun := fun X => ((t : ℂ) ^ 2) • (G * X * Gᴴ)
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by simp [smul_comm c] }
  let Lt : Matrix n n ℂ →L[ℂ] Matrix n n ℂ := (t : ℂ) • LinearMap.toContinuousLinearMap L
  let Mt : Matrix n n ℂ →L[ℂ] Matrix n n ℂ := LinearMap.toContinuousLinearMap Kt
  have hlim := tendsto_one_add_pow_exp (𝔸 := Matrix n n ℂ →L[ℂ] Matrix n n ℂ)
    ContinuousLinearMap.norm_id_le Lt Mt
  refine isCPMap_of_tendsto hlim fun N => isCPMap_clm_pow ?_ N
  let ss : ℝ := (N : ℝ)⁻¹ * t
  have hss : 0 ≤ ss := by positivity
  let SW : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
    { toFun := fun X => (1 + (ss : ℂ) • G) * X * (1 + (ss : ℂ) • G)ᴴ
      map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
  have hSW : IsCPMap SW := isCPMap_of_sandwich (1 + (ss : ℂ) • G) fun _ => rfl
  have heq : (1 + ((N : ℂ))⁻¹ • Lt + (((N : ℂ))⁻¹ ^ 2) • Mt :
      Matrix n n ℂ →L[ℂ] Matrix n n ℂ).toLinearMap = SW + (ss : ℂ) • Φ := by
    refine LinearMap.ext fun X => ?_
    have hsc : (ss : ℂ) = ((N : ℂ))⁻¹ * (t : ℂ) := by simp [ss]
    change X + ((N : ℂ))⁻¹ • ((t : ℂ) • L X) +
        (((N : ℂ))⁻¹ ^ 2) • (((t : ℂ) ^ 2) • (G * X * Gᴴ)) =
      (1 + (ss : ℂ) • G) * X * (1 + (ss : ℂ) • G)ᴴ + (ss : ℂ) • Φ X
    have hconj : (1 + (ss : ℂ) • G)ᴴ = 1 + (ss : ℂ) • Gᴴ := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
        Complex.star_def, Complex.conj_ofReal]
    rw [hconj, hLe, smul_smul, smul_smul, ← mul_pow, ← hsc]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_add, smul_smul, sq]
    abel
  rw [heq]
  exact hSW.add (hΦ.smul hss)

end Generators

/-! ### 4. Unital completely positive maps are complete contractions -/

section Contractivity

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma superOpTensorId_one {T : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hT : T 1 = 1) (k : ℕ) :
    superOpTensorId k T 1 = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  change T (Matrix.of fun i' j' => (1 : Matrix (n × Fin k) (n × Fin k) ℂ) (i', a) (j', b)) i j = _
  by_cases hab : a = b
  · subst hab
    have hblock : (Matrix.of fun i' j' =>
        (1 : Matrix (n × Fin k) (n × Fin k) ℂ) (i', a) (j', a)) = (1 : Matrix n n ℂ) := by
      ext i' j'; simp [Matrix.one_apply]
    rw [hblock, hT]; simp [Matrix.one_apply]
  · have hblock : (Matrix.of fun i' j' =>
        (1 : Matrix (n × Fin k) (n × Fin k) ℂ) (i', a) (j', b)) = (0 : Matrix n n ℂ) := by
      ext i' j'; simp [hab]
    rw [hblock, map_zero]; simp [hab]

/-- `[[1, A], [Aᴴ, 1]] ≥ 0` if and only if `‖A‖ ≤ 1`. -/
lemma posSemidef_fromBlocks_one_iff {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) :
    (Matrix.fromBlocks 1 A Aᴴ 1).PosSemidef ↔ opNorm A ≤ 1 := by
  have h1 : (1 : Matrix m m ℂ).PosDef := Matrix.PosDef.one
  let _ : Invertible (1 : Matrix m m ℂ) := invertibleOne
  rw [Matrix.PosDef.fromBlocks₁₁ A 1 h1, inv_one, Matrix.mul_one, ← Matrix.le_iff,
    ← CStarAlgebra.norm_le_one_iff_of_nonneg (Aᴴ * A)
      (Matrix.posSemidef_conjTranspose_mul_self A).nonneg,
    ← Matrix.star_eq_conjTranspose, CStarRing.norm_star_mul_self]
  unfold opNorm
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    nlinarith [norm_nonneg A]
  · intro h
    nlinarith [norm_nonneg A]

/-- The two block embeddings of `(n × Fin k) ⊕ (n × Fin k)` into `n × Fin (k + k)`. -/
private def blockIn {n : Type*} (k : ℕ) : (n × Fin k) ⊕ (n × Fin k) → n × Fin (k + k) :=
  Sum.elim (fun p => (p.1, Fin.castAdd k p.2)) (fun p => (p.1, Fin.natAdd k p.2))

private def blockOut {n : Type*} (k : ℕ) (p : n × Fin (k + k)) : (n × Fin k) ⊕ (n × Fin k) :=
  Sum.map (fun a => (p.1, a)) (fun a => (p.1, a)) (finSumFinEquiv.symm p.2)

private lemma blockOut_castAdd {n : Type*} (k : ℕ) (i : n) (a : Fin k) :
    blockOut k (i, Fin.castAdd k a) = Sum.inl (i, a) := by
  simp [blockOut]

private lemma blockOut_natAdd {n : Type*} (k : ℕ) (i : n) (a : Fin k) :
    blockOut k (i, Fin.natAdd k a) = Sum.inr (i, a) := by
  unfold blockOut
  rw [finSumFinEquiv_symm_apply_natAdd]; rfl

/-- `T ⊗ id_{2k}` acts blockwise. -/
private lemma superOpTensorId_blocks (k : ℕ) (T : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (A B C D : Matrix (n × Fin k) (n × Fin k) ℂ) :
    (superOpTensorId (k + k) T ((Matrix.fromBlocks A B C D).submatrix (blockOut k)
      (blockOut k))).submatrix (blockIn k) (blockIn k) =
    Matrix.fromBlocks (superOpTensorId k T A) (superOpTensorId k T B)
      (superOpTensorId k T C) (superOpTensorId k T D) := by
  ext p r
  rcases p with ⟨i, a⟩ | ⟨i, a⟩ <;> rcases r with ⟨j, b⟩ | ⟨j, b⟩ <;>
    simp only [superOpTensorId, blockIn, LinearMap.coe_mk, AddHom.coe_mk, Matrix.submatrix_apply,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, blockOut_castAdd, blockOut_natAdd,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂]

/-- A unital completely positive map does not increase the norm on any ancilla level. -/
lemma opNorm_superOpTensorId_le_one {T : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hT : IsCPMap T)
    (hT1 : T 1 = 1) (k : ℕ) {A : Matrix (n × Fin k) (n × Fin k) ℂ} (hA : opNorm A ≤ 1) :
    opNorm (superOpTensorId k T A) ≤ 1 := by
  have hblock := (posSemidef_fromBlocks_one_iff A).mpr hA
  have himg := (hT (k + k) _ (hblock.submatrix (blockOut k))).submatrix (blockIn k)
  rw [superOpTensorId_blocks, superOpTensorId_one hT1] at himg
  have hoff : (superOpTensorId k T A)ᴴ = superOpTensorId k T Aᴴ :=
    (Matrix.isHermitian_fromBlocks_iff.mp himg.isHermitian).2.1
  rw [← hoff] at himg
  exact (posSemidef_fromBlocks_one_iff _).mp himg

/-- A unital completely positive map is a complete contraction. -/
theorem superOpCBNorm_le_one_of_isCPMap {T : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hT : IsCPMap T)
    (hT1 : T 1 = 1) : superOpCBNorm T ≤ 1 := by
  refine superOpCBNorm_le_of_bound T zero_le_one fun k _ M => ?_
  rw [one_mul]
  by_cases hM0 : opNorm M = 0
  · have hM : M = 0 := norm_eq_zero.mp hM0
    subst hM; simp [opNorm]
  · have hMpos : 0 < opNorm M := lt_of_le_of_ne (opNorm_nonneg M) (Ne.symm hM0)
    have hscale : ∀ X : Matrix (n × Fin k) (n × Fin k) ℂ,
        opNorm ((((opNorm M)⁻¹ : ℝ) : ℂ) • X) = (opNorm M)⁻¹ * opNorm X := fun X => by
      rw [opNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hMpos)]
    have h := opNorm_superOpTensorId_le_one hT hT1 k
      (A := (((opNorm M)⁻¹ : ℝ) : ℂ) • M) (by rw [hscale, inv_mul_cancel₀ hMpos.ne'])
    rw [map_smul, hscale, inv_mul_le_iff₀ hMpos, mul_one] at h
    exact h

end Contractivity

/-! ### 5. The dual semigroup preserves states -/

section States

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Trace duality of the generators gives trace duality of the semigroups. -/
theorem trace_mul_expSuperOp_dual {L K : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hdual : ∀ ρ O, (ρ * L O).trace = (K ρ * O).trace) (t : ℝ) (ρ O : Matrix n n ℂ) :
    (ρ * expSuperOp L t O).trace = (expSuperOp K t ρ * O).trace := by
  let trCLM : Matrix n n ℂ →L[ℂ] ℂ := (Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap
  let ff : ℂ → ℂ := fun z =>
    trCLM ((NormedSpace.exp (z • LinearMap.toContinuousLinearMap K)) ρ *
      (NormedSpace.exp (((t : ℂ) - z) • LinearMap.toContinuousLinearMap L)) O)
  have hderiv : ∀ z : ℂ, HasDerivAt ff 0 z := fun z => by
    have hK := expSuperOp_hasDerivAt_complex K z ρ
    have hL := expSuperOp_hasDerivAt_sub_complex L (t : ℂ) z O
    have htr := trCLM.hasFDerivAt.comp_hasDerivAt z (hK.mul hL)
    refine htr.congr_deriv ?_
    change Matrix.trace (K _ * _ + _ * (-(L _))) = 0
    rw [Matrix.mul_neg, Matrix.trace_add, Matrix.trace_neg, hdual, add_neg_cancel]
  have hval : ∀ s : ℝ, ff (s : ℂ) =
      (expSuperOp K s ρ * expSuperOp L (t - s) O).trace := fun s => by
    simp only [ff]
    rw [← Complex.ofReal_sub]
    rfl
  have hconst := is_const_of_deriv_eq_zero (fun z => (hderiv z).differentiableAt)
    (fun z => (hderiv z).deriv) ((0 : ℝ) : ℂ) (t : ℂ)
  rwa [hval, hval, sub_zero, sub_self, expSuperOp_zero, expSuperOp_zero] at hconst

/-- A complex matrix with nonnegative quadratic form is positive semidefinite. -/
lemma posSemidef_of_forall_dotProduct_nonneg {Y : Matrix n n ℂ}
    (hY : ∀ x : n → ℂ, 0 ≤ star x ⬝ᵥ (Y *ᵥ x)) : Y.PosSemidef := by
  rw [← Matrix.isPositive_toEuclideanLin_iff, LinearMap.isPositive_iff_complex]
  intro x
  have hinner : inner ℂ (Y.toEuclideanLin x) x = star (star x.ofLp ⬝ᵥ (Y *ᵥ x.ofLp)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, ← Matrix.star_dotProduct_star, star_star,
      dotProduct_comm]
    rfl
  have hnn : 0 ≤ star (star x.ofLp ⬝ᵥ (Y *ᵥ x.ofLp)) := star_nonneg_iff.mpr (hY x.ofLp)
  rw [hinner]
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp hnn
  exact ⟨Complex.ext (by simp) (by simpa using him), hre⟩

/-- If `L` is a unital generator of the form `Φ + G · + · Gᴴ` and `K` is its trace dual, then
`e^{tK}` preserves states for `t ≥ 0`. -/
theorem isState_expSuperOp_of_dual {L K : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hL : IsGKLSForm L)
    (hL1 : L 1 = 0) (hdual : ∀ ρ O, (ρ * L O).trace = (K ρ * O).trace)
    {ρ : Matrix n n ℂ} (hρ : IsState ρ) {t : ℝ} (ht : 0 ≤ t) : IsState (expSuperOp K t ρ) := by
  refine ⟨posSemidef_of_forall_dotProduct_nonneg fun x => ?_, ?_⟩
  · have hX : (Matrix.vecMulVec x (star x)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star x
    have himg := (isCPMap_expSuperOp hL ht).posSemidef hX
    have hq : star x ⬝ᵥ (expSuperOp K t ρ *ᵥ x) =
        (expSuperOp K t ρ * Matrix.vecMulVec x (star x)).trace := by
      rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
    rw [hq, ← trace_mul_expSuperOp_dual hdual]
    obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.1.nonneg
    rw [hS, Matrix.star_eq_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm]
    exact (himg.mul_mul_conjTranspose_same S).trace_nonneg
  · have htr := trace_mul_expSuperOp_dual hdual t ρ 1
    rw [expSuperOp_fixed L 1 hL1 t, Matrix.mul_one, Matrix.mul_one] at htr
    rw [← htr]; exact hρ.2

end States

/-! ### 6. The generator of one Gaussian coupling -/

section Gaussian

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- An odd real multiplier of `ad_D` maps Hermitian matrices to skew-Hermitian matrices. -/
lemma adFunc_conjTranspose_of_odd {D : Matrix n n ℂ} (hD : D.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ a, f (-a) = -f a) {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (adFunc D f A)ᴴ = -adFunc D f A := by
  unfold adFunc
  simp only [hD, ↓reduceDIte]
  let U : Matrix n n ℂ := hD.eigenvectorUnitary
  have hB : (Uᴴ * A * U)ᴴ = Uᴴ * A * U := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hA.eq, Matrix.mul_assoc]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_assoc, ← Matrix.neg_mul, ← Matrix.mul_neg]
  congr 2
  ext i j
  have hBij : star ((Uᴴ * A * U) j i) = (Uᴴ * A * U) i j := congrFun (congrFun hB i) j
  have hfij : f (hD.eigenvalues j - hD.eigenvalues i) =
      -f (hD.eigenvalues i - hD.eigenvalues j) := by rw [← hf, neg_sub]
  rw [Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.of_apply, Matrix.of_apply, star_mul',
    hfij, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hBij]
  push_cast; ring

/-- The filtered jump of coupling `u` at frequency `z`. -/
private noncomputable def filteredJump (D u : Matrix n n ℂ) (z : ℝ) : Matrix n n ℂ :=
  adFunc D (fun k => ckgFilter ckgFilterConst k z) u

private lemma continuous_filteredJump {D : Matrix n n ℂ} (hD : D.IsHermitian) (u : Matrix n n ℂ) :
    Continuous (filteredJump D u) := by
  unfold filteredJump adFunc
  simp only [hD, ↓reduceDIte]
  have hM : Continuous (fun z : ℝ => Matrix.of fun i j : n =>
      (ckgFilter ckgFilterConst (hD.eigenvalues i - hD.eigenvalues j) z : ℂ) *
      ((hD.eigenvectorUnitary : Matrix n n ℂ)ᴴ * u * (hD.eigenvectorUnitary : Matrix n n ℂ)) i j) := by
    refine continuous_matrix fun i j => ?_
    unfold ckgFilter; fun_prop
  exact (continuous_const.mul hM).mul continuous_const

private lemma opNorm_filteredJump_le {D : Matrix n n ℂ} (hD : D.IsHermitian) (u : Matrix n n ℂ)
    (z : ℝ) : opNorm (filteredJump D u z) ≤ ckgFilterConst * opNorm u := by
  simpa [alphaConj_zero_time, filteredJump] using opNorm_alphaConj_ckgFilter_le hD u 0 z

private lemma integrable_ckgGamma : MeasureTheory.Integrable ckgGamma := by
  have h1 : ckgGamma = fun z : ℝ => Real.exp (-(1 / 2 : ℝ) * (z - (-1)) ^ 2) := by
    funext z; unfold ckgGamma; congr 1; ring
  rw [h1]
  exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right (-1)

/-- The integrand `O ↦ γ(z) J(z)ᴴ O J(z)` of the Heisenberg jump map. -/
private noncomputable def jumpIntegrand (D u : Matrix n n ℂ) (z : ℝ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  (ckgGamma z : ℂ) •
    { toFun := fun O => (filteredJump D u z)ᴴ * O * filteredJump D u z
      map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }

private lemma integrable_jumpIntegrand {D : Matrix n n ℂ} (hD : D.IsHermitian)
    (u O : Matrix n n ℂ) : MeasureTheory.Integrable (fun z => jumpIntegrand D u z O) := by
  change MeasureTheory.Integrable (fun z =>
    (ckgGamma z : ℂ) • ((filteredJump D u z)ᴴ * O * filteredJump D u z))
  have hJ := continuous_filteredJump hD u
  have hJs : Continuous (fun z : ℝ => (filteredJump D u z)ᴴ) := by
    simpa [Matrix.star_eq_conjTranspose] using hJ.star
  have hg : Continuous (fun z : ℝ => (ckgGamma z : ℂ)) := by unfold ckgGamma; fun_prop
  have hcont : Continuous (fun z : ℝ =>
      (ckgGamma z : ℂ) • ((filteredJump D u z)ᴴ * O * filteredJump D u z)) :=
    hg.smul ((hJs.mul continuous_const).mul hJ)
  refine (integrable_ckgGamma.mul_const ((ckgFilterConst * opNorm u) * opNorm O *
    (ckgFilterConst * opNorm u))).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ckgGamma_pos z)]
  refine mul_le_mul_of_nonneg_left ?_ (ckgGamma_pos z).le
  have hle := opNorm_filteredJump_le hD u z
  have hnn : 0 ≤ ckgFilterConst * opNorm u := (opNorm_nonneg _).trans hle
  refine (opNorm_mul_le _ _).trans (mul_le_mul ((opNorm_mul_le _ _).trans ?_) hle
    (opNorm_nonneg _) (mul_nonneg hnn (opNorm_nonneg _)))
  rw [opNorm_conjTranspose]
  exact mul_le_mul_of_nonneg_right hle (opNorm_nonneg _)

/-- The Heisenberg jump map `O ↦ ∫ γ(z) J(z)ᴴ O J(z) dz` is completely positive. -/
theorem isCPMap_ckgJumpHeisMap {D : Matrix n n ℂ} (hD : D.IsHermitian) (u : Matrix n n ℂ) :
    IsCPMap (ckgJumpHeisMap D u) := by
  refine isCPMap_of_integral (jumpIntegrand D u) (fun O => ckgJumpHeisMap_eq_integral hD u O)
    (integrable_jumpIntegrand hD u) fun z => ?_
  refine IsCPMap.smul (isCPMap_of_sandwich (filteredJump D u z)ᴴ fun O => ?_) (ckgGamma_pos z).le
  rw [Matrix.conjTranspose_conjTranspose]; rfl

lemma ckgR_op_isHermitian {D : Matrix n n ℂ} (hD : D.IsHermitian) (u : Matrix n n ℂ) :
    (ckgR_op D u).IsHermitian :=
  ((isCPMap_ckgJumpHeisMap hD u).posSemidef Matrix.PosSemidef.one).isHermitian

lemma ckgHc_op_isHermitian {D : Matrix n n ℂ} (hD : D.IsHermitian) (u : Matrix n n ℂ) :
    (ckgHc_op D u).IsHermitian := by
  unfold ckgHc_op Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, adFunc_conjTranspose_of_odd hD
    (fun a => by rw [neg_div, Real.tanh_neg]) (ckgR_op_isHermitian hD u), smul_neg, ← neg_smul]
  congr 1
  simp [neg_div]

/-- The Heisenberg generator of one Gaussian coupling has the form `Φ + G · + · Gᴴ` with
`G = i H_c - R / 2`. -/
theorem isGKLSForm_ckgLHeisCoupling {D : Matrix n n ℂ} (hD : D.IsHermitian) (u : Matrix n n ℂ) :
    IsGKLSForm (ckgLHeisCoupling D u) := by
  refine ⟨ckgJumpHeisMap D u, Complex.I • ckgHc_op D u - (1 / 2 : ℂ) • ckgR_op D u,
    isCPMap_ckgJumpHeisMap hD u, fun X => ?_⟩
  have hG : (Complex.I • ckgHc_op D u - (1 / 2 : ℂ) • ckgR_op D u)ᴴ =
      -(Complex.I • ckgHc_op D u) - (1 / 2 : ℂ) • ckgR_op D u := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      (ckgHc_op_isHermitian hD u).eq, (ckgR_op_isHermitian hD u).eq]
    simp
  rw [hG]
  change Complex.I • (ckgHc_op D u * X - X * ckgHc_op D u) + ckgJumpHeisMap D u X +
    (-(1 / 2 : ℂ)) • (ckgR_op D u * X + X * ckgR_op D u) = _
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
    smul_sub, smul_add, neg_smul]
  abel

end Gaussian

/-! ### 7. The three statements for the Gaussian CKG sampler -/

section Sampler

variable {d q : ℕ}

private lemma tensorHam_isHermitian_aux {m : ℕ} {Λ : Finset (Site d)} {D : Op d q Λ}
    (hD : D.IsHermitian) : (tensorHam (m := m) D).IsHermitian := by
  unfold tensorHam Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ext a b
  simp only [embedCopy, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases hab : ∀ c' : Fin m, c' ≠ c → a c' = b c'
  · rw [ite_eq_left hab, ite_eq_left fun c' hc' => (hab c' hc').symm]
    exact hD.apply _ _
  · rw [ite_eq_right hab, ite_eq_right fun h => hab fun c' hc' => (h c' hc').symm, star_zero]

/-- Heisenberg companion of `tensorLStar`. -/
private noncomputable def tensorLHeis {m : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ) :
    TensorSuperOp m d q Λ :=
  ∑ c : Fin m, ∑ x ∈ Λ.attach,
    ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
      ckgLHeisCoupling (tensorHam (m := m) D) (embedCopy c (onSitePauli x.2 u))

private lemma isGKLSForm_ckgLHeisSite {Λ : Finset (Site d)} {D : Op d q Λ} (hD : D.IsHermitian)
    {x : Site d} (hx : x ∈ Λ) : IsGKLSForm (ckgLHeisSite D hx) :=
  isGKLSForm_sum _ fun _ _ => isGKLSForm_ckgLHeisCoupling hD _

/-- The Gaussian CKG semigroup preserves states. -/
theorem ckg_evolve_preserves_state_proved {d q : ℕ} :
    ∀ (Λ : Finset (Site d)) (D : Op d q Λ), D.IsHermitian →
    ∀ (ρ : Op d q Λ), IsState ρ → ∀ (t : ℝ), 0 ≤ t → IsState (evolveState D t ρ) := by
  intro Λ D hD ρ hρ t ht
  exact isState_expSuperOp_of_dual
    (isGKLSForm_sum _ fun x _ => isGKLSForm_ckgLHeisSite hD x.2) (ckgLHeis_one D)
    (trace_mul_ckgLHeis hD) hρ ht

/-- The Gaussian CKG semigroup on `m` independent copies preserves states. -/
theorem ckg_tensor_evolve_preserves_state_proved {d q : ℕ} :
    ∀ (m : ℕ), 1 ≤ m →
    ∀ (Λ : Finset (Site d)) (D : Op d q Λ), D.IsHermitian →
      ∀ (ρ : TensorOp m d q Λ), IsState ρ → ∀ (t : ℝ), 0 ≤ t →
        IsState (tensorEvolveState (m := m) D t ρ) := by
  intro m _ Λ D hD ρ hρ t ht
  have hDm : (tensorHam (m := m) D).IsHermitian := tensorHam_isHermitian_aux hD
  refine isState_expSuperOp_of_dual (L := tensorLHeis (m := m) D) ?_ ?_ ?_ hρ ht
  · exact isGKLSForm_sum _ fun c _ => isGKLSForm_sum _ fun x _ => isGKLSForm_sum _ fun u _ =>
      isGKLSForm_ckgLHeisCoupling hDm _
  · simp [tensorLHeis, LinearMap.sum_apply, ckgLHeisCoupling_one]
  · intro σ O
    unfold tensorLHeis tensorLStar
    simp only [LinearMap.sum_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun u _ => ?_
    exact trace_mul_ckgLHeisCoupling_eq hDm _ σ O

/-- Every subset sum of site Heisenberg Lindbladians generates a completely contractive
semigroup. -/
theorem ckg_subset_heis_contractive_proved {d q : ℕ} :
    ∀ (Λ S : Finset (Site d)) (hS : S ⊆ Λ)
    (D : Op d q Λ), D.IsHermitian → ∀ (t : ℝ), 0 ≤ t →
      superOpCBNorm (expSuperOp (∑ x ∈ S.attach, ckgLHeisSite D (hS x.2)) t) ≤ 1 := by
  intro Λ S hS D hD t ht
  refine superOpCBNorm_le_one_of_isCPMap (isCPMap_expSuperOp
    (isGKLSForm_sum _ fun x _ => isGKLSForm_ckgLHeisSite hD (hS x.2)) ht) ?_
  exact expSuperOp_fixed _ 1 (by simp [LinearMap.sum_apply, ckgLHeisSite_one]) t

end Sampler

end QuantumThermalization
