-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Core.PairEstimates

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
import QuantumThermalization.Proofs.PairBound.Bohr
import QuantumThermalization.Proofs.SuperOpNorms

/-!
# The pair bound

The bound (C.29) of Chen, Ding and Lu (arXiv:2610.31571v2) with the Cauchy-Schwarz step (C.32):
the entropy derivative of a pair is at most the product of the weighted integrals of the two
filtered weighted commutators. The matrix inequality holds on every nonempty finite index type.
-/

public section

namespace QuantumThermalization

open MeasureTheory
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Facts on the Hilbert-Schmidt norm -/

private lemma hsNorm_toEig {Y : Matrix n n ℂ} (hY : Y.IsHermitian) (A : Matrix n n ℂ) :
    hsNorm (toEig hY A) = hsNorm A := by
  unfold hsNorm
  rw [← toEig_conjTranspose, ← toEig_mul, trace_toEig]

private lemma hsNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Matrix n n ℂ) :
    hsNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, hsNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hsNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hsNorm_add_le _ _).trans (add_le_add le_rfl ih)

omit [DecidableEq n] in
private lemma continuous_hsNorm : Continuous (hsNorm : Matrix n n ℂ → ℝ) := by
  unfold hsNorm
  exact Real.continuous_sqrt.comp (Complex.continuous_re.comp
    ((continuous_id.matrix_conjTranspose.matrix_mul continuous_id).matrix_trace))

omit [DecidableEq n] in
private lemma sum_norm_mul_norm_le (A B : Matrix n n ℂ) :
    ∑ i, ∑ j, ‖A i j‖ * ‖B j i‖ ≤ hsNorm A * hsNorm B := by
  have h1 : ∑ x : n × n, ‖A x.1 x.2‖ ^ 2 = hsNorm A ^ 2 := by
    rw [hsNorm_sq_eq_sum_mat, Fintype.sum_prod_type]
  have h2 : ∑ x : n × n, ‖B x.2 x.1‖ ^ 2 = hsNorm B ^ 2 := by
    rw [hsNorm_sq_eq_sum_mat, Fintype.sum_prod_type, Finset.sum_comm]
  have h3 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (n × n))
    (fun x => ‖A x.1 x.2‖) (fun x => ‖B x.2 x.1‖)
  rw [h1, h2, Real.sqrt_sq (show 0 ≤ hsNorm A from Real.sqrt_nonneg _),
    Real.sqrt_sq (show 0 ≤ hsNorm B from Real.sqrt_nonneg _), Fintype.sum_prod_type] at h3
  exact h3

/-! ### The filtered weighted commutator as a finite sum over components -/

/-- The scalar `(1 + a²) e^{ita}` of the filter. -/
private noncomputable def filterWeight (a t : ℝ) : ℂ :=
  ((1 + a ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((t * a : ℝ) : ℂ))

private lemma continuous_filterWeight (a : ℝ) : Continuous (filterWeight a) := by
  unfold filterWeight
  fun_prop

private lemma norm_filterWeight (a t : ℝ) : ‖filterWeight a t‖ = 1 + a ^ 2 := by
  unfold filterWeight
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- The scalar argument `-(E_α - E_β)/2` of a component. -/
private noncomputable def bohrArg {D : Matrix n n ℂ} (hD : D.IsHermitian) (p : n × n) : ℝ :=
  -((hD.eigenvalues p.1 - hD.eigenvalues p.2) / 2)

private lemma weightedCommOp_add_arg' (σ A B Y : Matrix n n ℂ) :
    weightedCommOp σ (A + B) Y = weightedCommOp σ A Y + weightedCommOp σ B Y := by
  unfold weightedCommOp
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_add, Matrix.add_mul]
  abel

private lemma weightedCommOp_smul_arg' (σ : Matrix n n ℂ) (c : ℂ) (A Y : Matrix n n ℂ) :
    weightedCommOp σ (c • A) Y = c • weightedCommOp σ A Y := by
  unfold weightedCommOp
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

private lemma entFilter_add (D : Matrix n n ℂ) (t : ℝ) (A B : Matrix n n ℂ) :
    entFilter D t (A + B) = entFilter D t A + entFilter D t B := by
  unfold entFilter alphaConj
  simp only [map_add, smul_add, Matrix.mul_add, Matrix.add_mul]
  abel

private lemma weightedCommOp_entFilter_eq_sum {D : Matrix n n ℂ} (hD : D.IsHermitian)
    (σ T Y : Matrix n n ℂ) (t : ℝ) :
    weightedCommOp σ (entFilter D t T) Y =
      ∑ p : n × n, filterWeight (bohrArg hD p) t • weightedCommOp σ (bohrComp hD p T) Y := by
  have h := map_sum (AddMonoidHom.mk' (fun A => weightedCommOp σ (entFilter D t A) Y)
    fun A B => by rw [entFilter_add, weightedCommOp_add_arg'])
    (fun p : n × n => bohrComp hD p T) Finset.univ
  simp only [AddMonoidHom.mk'_apply] at h
  rw [sum_bohrComp] at h
  rw [h]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [(isBohr_bohrComp hD p T).entFilter_eq, weightedCommOp_smul_arg']
  rfl

/-- The norm of the filtered weighted commutator is continuous and bounded in `t`. -/
private lemma hsNorm_entFilter_regular {D : Matrix n n ℂ} (hD : D.IsHermitian)
    (σ T Y : Matrix n n ℂ) :
    Continuous (fun t : ℝ => hsNorm (weightedCommOp σ (entFilter D t T) Y)) ∧
      ∃ M : ℝ, ∀ t : ℝ, hsNorm (weightedCommOp σ (entFilter D t T) Y) ≤ M := by
  simp only [weightedCommOp_entFilter_eq_sum hD]
  constructor
  · refine continuous_hsNorm.comp (continuous_finsetSum _ fun p _ => ?_)
    exact (continuous_filterWeight _).smul continuous_const
  · refine ⟨∑ p : n × n, (1 + bohrArg hD p ^ 2) * hsNorm (weightedCommOp σ (bohrComp hD p T) Y),
      fun t => (hsNorm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)⟩
    rw [hsNorm_smul, norm_filterWeight]

/-! ### Integrability of the weights -/

private lemma integrable_weight {N : ℕ} (hN : 1 ≤ N) :
    Integrable (fun t : ℝ => ((1 + t ^ 2) ^ N)⁻¹) := by
  refine integrable_inv_one_add_sq.mono' (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
  have h1 : (1 : ℝ) ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
  have h2 : 1 + t ^ 2 ≤ (1 + t ^ 2) ^ N := le_self_pow₀ h1 (by omega)
  rw [Real.norm_of_nonneg (by positivity)]
  exact inv_anti₀ (by positivity) h2

private lemma integrable_weight_mul {N : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ} (hg : Continuous g)
    (hg0 : ∀ t, 0 ≤ g t) {M : ℝ} (hM : ∀ t, g t ≤ M) :
    Integrable (fun t : ℝ => ((1 + t ^ 2) ^ N)⁻¹ * g t) := by
  have h := (integrable_weight hN).bdd_mul (c := M) hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (hg0 t)]; exact hM t)
  exact h.congr (Filter.Eventually.of_forall fun t => mul_comm _ _)

private lemma integrable_kernel {N : ℕ} (hN : 1 ≤ N) {C : ℝ} {F : ℝ × ℝ → ℂ} (hF : Continuous F)
    (hb : ∀ p : ℝ × ℝ, ‖F p‖ ≤ C * ((1 + p.1 ^ 2) ^ N)⁻¹ * ((1 + p.2 ^ 2) ^ N)⁻¹) :
    Integrable F := by
  have h := ((integrable_weight hN).mul_prod (integrable_weight hN)).const_mul C
  refine h.mono' hF.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  rw [← mul_assoc]
  exact hb p

/-! ### The integral representation -/

omit [DecidableEq n] in
private lemma sum_four_comm {κ : Type*} [Fintype κ] (f : κ → κ → n → n → ℂ) :
    ∑ p, ∑ r, ∑ i, ∑ j, f p r i j = ∑ i, ∑ j, ∑ p, ∑ r, f p r i j :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans <| Finset.sum_comm.trans <|
    Finset.sum_congr rfl fun _ _ =>
      (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

/-- The entropy derivative of a pair is the integral over `(t, u)` of the two filtered weighted
commutators, coupled by the Fourier kernel `F`. -/
private lemma pairForm_eq_integral [Nonempty n] {D Y : Matrix n n ℂ} (hD : D.IsHermitian)
    (hY : Y.IsHermitian) (V C : Matrix n n ℂ) {F : n → n → ℝ × ℝ → ℂ}
    (hFi : ∀ i j, Integrable (F i j))
    (hF : ∀ i j, ∀ a c : ℝ, (entKernel a c (hY.eigenvalues i) (hY.eigenvalues j) : ℂ) =
      ((Real.exp (a / 2) * hY.eigenvalues j - Real.exp (-(a / 2)) * hY.eigenvalues i : ℝ) : ℂ) *
      ((Real.exp (c / 2) * hY.eigenvalues i - Real.exp (-(c / 2)) * hY.eigenvalues j : ℝ) : ℂ) *
      ∫ p : ℝ × ℝ, F i j p * (((1 + a ^ 2) * (1 + c ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((p.1 * a + p.2 * c : ℝ) : ℂ))) :
    pairForm D V C Y = ∫ s : ℝ × ℝ, ∑ i, ∑ j, F i j s *
      toEig hY (weightedCommOp (gibbsState D) (entFilter D s.1 V) Y) i j *
      toEig hY (weightedCommOp (gibbsState D) (entFilter D s.2 C) Y) j i := by
  set RV : n × n → Matrix n n ℂ := fun p =>
    toEig hY (weightedCommOp (gibbsState D) (bohrComp hD p V) Y) with hRV
  set RC : n × n → Matrix n n ℂ := fun p =>
    toEig hY (weightedCommOp (gibbsState D) (bohrComp hD p C) Y) with hRC
  let w : n × n → ℝ → ℂ := fun p => filterWeight (bohrArg hD p)
  -- the filtered matrices in the eigenbasis of `Y`
  have hsum : ∀ (T : Matrix n n ℂ) (t : ℝ) (i j : n),
      toEig hY (weightedCommOp (gibbsState D) (entFilter D t T) Y) i j =
        ∑ p : n × n, w p t *
          toEig hY (weightedCommOp (gibbsState D) (bohrComp hD p T) Y) i j := by
    intro T t i j
    rw [weightedCommOp_entFilter_eq_sum hD, ← toEigLin_apply, map_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, Matrix.smul_apply, toEigLin_apply, smul_eq_mul]
  -- one pair of components
  have hpair : ∀ p r : n × n, pairForm D (bohrComp hD p V) (bohrComp hD r C) Y =
      ∑ i, ∑ j, ∫ s : ℝ × ℝ, F i j s * (w p s.1 * RV p i j) * (w r s.2 * RC r j i) := by
    intro p r
    rw [pairForm_isBohr hY (isBohr_bohrComp hD p V) (isBohr_bohrComp hD r C)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h1 := (isBohr_bohrComp hD p V).toEig_weightedCommOp hY i j
    have h2 := (isBohr_bohrComp hD r C).toEig_weightedCommOp hY j i
    have h3 : (fun s : ℝ × ℝ => F i j s * (w p s.1 * RV p i j) * (w r s.2 * RC r j i)) =
        fun s : ℝ × ℝ => (RV p i j * RC r j i) *
          (F i j s * (((1 + bohrArg hD p ^ 2) * (1 + bohrArg hD r ^ 2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((s.1 * bohrArg hD p + s.2 * bohrArg hD r : ℝ) : ℂ))) := by
      funext s
      have h4 : Complex.I * ((s.1 * bohrArg hD p + s.2 * bohrArg hD r : ℝ) : ℂ) =
          Complex.I * ((s.1 * bohrArg hD p : ℝ) : ℂ) +
            Complex.I * ((s.2 * bohrArg hD r : ℝ) : ℂ) := by
        push_cast
        ring
      rw [h4, Complex.exp_add]
      simp only [w, filterWeight]
      push_cast
      ring
    rw [h3, integral_const_mul, hF i j]
    simp only [hRV, hRC]
    rw [h1, h2]
    simp only [bohrArg]
    ring
  -- integrability of each term
  have hint : ∀ p r i j, Integrable
      (fun s : ℝ × ℝ => F i j s * (w p s.1 * RV p i j) * (w r s.2 * RC r j i)) := by
    intro p r i j
    have hc : Continuous (fun s : ℝ × ℝ => (w p s.1 * RV p i j) * (w r s.2 * RC r j i)) :=
      (((continuous_filterWeight _).comp continuous_fst).mul continuous_const).mul
        (((continuous_filterWeight _).comp continuous_snd).mul continuous_const)
    have h := (hFi i j).bdd_mul
      (c := (1 + bohrArg hD p ^ 2) * ‖RV p i j‖ * ((1 + bohrArg hD r ^ 2) * ‖RC r j i‖))
      hc.aestronglyMeasurable (Filter.Eventually.of_forall fun s => by
        simp only [w, norm_mul, norm_filterWeight, le_refl])
    exact h.congr (Filter.Eventually.of_forall fun s => by ring)
  -- summation
  have hV : pairForm D V C Y = ∑ p : n × n, ∑ r : n × n,
      pairForm D (bohrComp hD p V) (bohrComp hD r C) Y := by
    conv_lhs => rw [← sum_bohrComp hD V, ← sum_bohrComp hD C]
    rw [pairForm_sum_left hD]
    exact Finset.sum_congr rfl fun p _ => pairForm_sum_right hD _ _ _ _
  rw [hV]
  simp only [hpair]
  rw [sum_four_comm]
  have hstep : ∀ s : ℝ × ℝ, (∑ i, ∑ j, F i j s *
      toEig hY (weightedCommOp (gibbsState D) (entFilter D s.1 V) Y) i j *
      toEig hY (weightedCommOp (gibbsState D) (entFilter D s.2 C) Y) j i) =
      ∑ i, ∑ j, ∑ p : n × n, ∑ r : n × n,
        F i j s * (w p s.1 * RV p i j) * (w r s.2 * RC r j i) := by
    intro s
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsum, hsum, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => (mul_assoc _ _ _).symm
  simp only [hstep]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun r _ => hint p r i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun r _ => hint p r i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun r _ => hint p r i j]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ fun r _ => hint p r i j]

/-! ### The bound -/

/-- The pair bound for matrices on any nonempty finite index type. -/
theorem abs_matPairEntDeriv_le {N : ℕ} (hN : 1 ≤ N) : ∃ C_N : ℝ, 0 < C_N ∧
    ∀ {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] (D V C Y : Matrix n n ℂ),
      D.IsHermitian → V.IsHermitian → Cᴴ = -C → Y.IsHermitian →
      |matPairEntDeriv D V C Y| ≤ C_N *
        (∫ t : ℝ, ((1 + t ^ 2) ^ N)⁻¹ *
          hsNorm (weightedCommOp (gibbsState D) (entFilter D t V) Y)) *
        (∫ t : ℝ, ((1 + t ^ 2) ^ N)⁻¹ *
          hsNorm (weightedCommOp (gibbsState D) (entFilter D t C) Y)) := by
  obtain ⟨K, hK, hker⟩ := entKernel_fourier N
  refine ⟨K, hK, ?_⟩
  intro n _ _ _ D V C Y hD hV hC hY
  choose F hFc hFb hF using fun i j : n => hker (hY.eigenvalues i) (hY.eigenvalues j)
  let gV : ℝ → ℝ := fun t => hsNorm (weightedCommOp (gibbsState D) (entFilter D t V) Y)
  let gC : ℝ → ℝ := fun t => hsNorm (weightedCommOp (gibbsState D) (entFilter D t C) Y)
  obtain ⟨hVc, MV, hMV⟩ := hsNorm_entFilter_regular hD (gibbsState D) V Y
  obtain ⟨hCc, MC, hMC⟩ := hsNorm_entFilter_regular hD (gibbsState D) C Y
  have hiV : Integrable (fun t : ℝ => ((1 + t ^ 2) ^ N)⁻¹ * gV t) :=
    integrable_weight_mul hN hVc (fun _ => Real.sqrt_nonneg _) hMV
  have hiC : Integrable (fun t : ℝ => ((1 + t ^ 2) ^ N)⁻¹ * gC t) :=
    integrable_weight_mul hN hCc (fun _ => Real.sqrt_nonneg _) hMC
  have hbound : ∀ s : ℝ × ℝ, ‖∑ i, ∑ j, F i j s *
      toEig hY (weightedCommOp (gibbsState D) (entFilter D s.1 V) Y) i j *
      toEig hY (weightedCommOp (gibbsState D) (entFilter D s.2 C) Y) j i‖ ≤
      K * ((((1 + s.1 ^ 2) ^ N)⁻¹ * gV s.1) * (((1 + s.2 ^ 2) ^ N)⁻¹ * gC s.2)) := by
    intro s
    set A := toEig hY (weightedCommOp (gibbsState D) (entFilter D s.1 V) Y) with hA
    set B := toEig hY (weightedCommOp (gibbsState D) (entFilter D s.2 C) Y) with hB
    set ρ : ℝ := K * ((1 + s.1 ^ 2) ^ N)⁻¹ * ((1 + s.2 ^ 2) ^ N)⁻¹ with hρ
    have hρ0 : 0 ≤ ρ := by positivity
    have h1 : ‖∑ i, ∑ j, F i j s * A i j * B j i‖ ≤ ∑ i, ∑ j, ρ * (‖A i j‖ * ‖B j i‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hFb i j s) (by positivity)
    have h2 : hsNorm A * hsNorm B = gV s.1 * gC s.2 := by
      rw [hA, hB, hsNorm_toEig, hsNorm_toEig]
    calc ‖∑ i, ∑ j, F i j s * A i j * B j i‖
        ≤ ∑ i, ∑ j, ρ * (‖A i j‖ * ‖B j i‖) := h1
      _ = ρ * ∑ i, ∑ j, ‖A i j‖ * ‖B j i‖ := by simp only [Finset.mul_sum]
      _ ≤ ρ * (hsNorm A * hsNorm B) :=
          mul_le_mul_of_nonneg_left (sum_norm_mul_norm_le A B) hρ0
      _ = _ := by rw [h2, hρ]; ring
  rw [matPairEntDeriv_eq_re hV hC hY]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [pairForm_eq_integral hD hY V C (fun i j => integrable_kernel hN (hFc i j) (hFb i j)) hF]
  refine (norm_integral_le_of_norm_le ((hiV.mul_prod hiC).const_mul K)
    (Filter.Eventually.of_forall hbound)).trans (le_of_eq ?_)
  rw [integral_const_mul, mul_assoc]
  congr 1
  exact integral_prod_mul (fun t : ℝ => ((1 + t ^ 2) ^ N)⁻¹ * gV t)
    (fun t : ℝ => ((1 + t ^ 2) ^ N)⁻¹ * gC t)

/-- The pair bound (C.29) of Chen, Ding and Lu. -/
theorem cdlPairBound_proved : CDLPairBound := by
  intro N hN
  obtain ⟨K, hK, h⟩ := abs_matPairEntDeriv_le (N := N) (by omega)
  refine ⟨K, hK, ?_⟩
  intro m d q Λ D V C Y hD hV hC hY
  have : Nonempty (TensorConfig m d q Λ) := ⟨fun _ _ => ⟨0, by positivity⟩⟩
  exact h D V C Y hD hV hC hY

end QuantumThermalization
