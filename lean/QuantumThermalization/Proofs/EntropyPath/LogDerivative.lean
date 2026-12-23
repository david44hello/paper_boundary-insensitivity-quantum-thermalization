-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Core.PairFilters
import QuantumThermalization.Core.LocalLogMatrix
import QuantumThermalization.Core.SitewiseCKGMatrix
import QuantumThermalization.Proofs.SitewiseWiring
import QuantumThermalization.Proofs.Theorem72

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The derivative of the matrix logarithm along a line of Gibbs states -/

public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Entries in an eigenbasis -/

/-- An entry in the eigenbasis of `σ`, as a linear map. -/
private noncomputable def eigEntry {σ : Matrix n n ℂ} (hσ : σ.IsHermitian) (i j : n) :
    Matrix n n ℂ →ₗ[ℂ] ℂ where
  toFun M := toEig hσ M i j
  map_add' M N := by
    unfold toEig
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
  map_smul' c M := by
    unfold toEig
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, RingHom.id_apply]

private lemma eigEntry_apply {σ : Matrix n n ℂ} (hσ : σ.IsHermitian) (i j : n)
    (M : Matrix n n ℂ) : eigEntry hσ i j M = toEig hσ M i j := rfl

private lemma eig_ext {σ : Matrix n n ℂ} (hσ : σ.IsHermitian) {M N : Matrix n n ℂ}
    (h : ∀ i j, eigEntry hσ i j M = eigEntry hσ i j N) : M = N := by
  rw [← fromEig_toEig hσ M, ← fromEig_toEig hσ N]
  congr 1
  ext i j
  exact h i j

private lemma logFrechetDeriv_eq_fromEig {σ : Matrix n n ℂ} (hσ : σ.IsHermitian)
    (H : Matrix n n ℂ) :
    logFrechetDeriv σ H = fromEig hσ (Matrix.of fun i j =>
      (logDivDiff (hσ.eigenvalues i) (hσ.eigenvalues j) : ℂ) * toEig hσ H i j) := by
  unfold logFrechetDeriv
  rw [dite_eq_left hσ]
  rfl

private lemma eigEntry_logFrechetDeriv {σ : Matrix n n ℂ} (hσ : σ.IsHermitian)
    (H : Matrix n n ℂ) (i j : n) :
    eigEntry hσ i j (logFrechetDeriv σ H) =
      (logDivDiff (hσ.eigenvalues i) (hσ.eigenvalues j) : ℂ) * eigEntry hσ i j H := by
  rw [eigEntry_apply, logFrechetDeriv_eq_fromEig hσ, toEig_fromEig]
  rfl

theorem logFrechetDeriv_add {σ : Matrix n n ℂ} (hσ : σ.IsHermitian) (H H' : Matrix n n ℂ) :
    logFrechetDeriv σ (H + H') = logFrechetDeriv σ H + logFrechetDeriv σ H' := by
  refine eig_ext hσ fun i j => ?_
  simp only [map_add, eigEntry_logFrechetDeriv]
  ring

theorem logFrechetDeriv_smul {σ : Matrix n n ℂ} (hσ : σ.IsHermitian) (c : ℂ) (H : Matrix n n ℂ) :
    logFrechetDeriv σ (c • H) = c • logFrechetDeriv σ H := by
  refine eig_ext hσ fun i j => ?_
  simp only [map_smul, eigEntry_logFrechetDeriv, smul_eq_mul]
  ring

/-! ### The logarithm and its exponentials in the eigenbasis of `σ` -/

private lemma toEig_cfc {σ : Matrix n n ℂ} (hσ : σ.IsHermitian) (f : ℝ → ℝ) :
    toEig hσ (cfc f σ) = Matrix.diagonal (fun i => (f (hσ.eigenvalues i) : ℂ)) := by
  rw [cfc_eq_spectral_poly hσ f]
  exact toEig_fromEig hσ _

private lemma toEig_self {σ : Matrix n n ℂ} (hσ : σ.IsHermitian) :
    toEig hσ σ = Matrix.diagonal (fun i => (hσ.eigenvalues i : ℂ)) := by
  have h := toEig_cfc hσ (fun u : ℝ => u)
  rwa [cfc_id_eq_poly hσ] at h

private lemma matExp_fromEig_diagonal {σ : Matrix n n ℂ} (hσ : σ.IsHermitian) (d : n → ℂ) :
    matExp (fromEig hσ (Matrix.diagonal d)) =
      fromEig hσ (Matrix.diagonal (fun i => Complex.exp (d i))) := by
  let U : Matrix n n ℂ := (hσ.eigenvectorUnitary : Matrix n n ℂ)
  have hUUh : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hσ.eigenvectorUnitary.property
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hσ.eigenvectorUnitary.property
  let uU : (Matrix n n ℂ)ˣ := ⟨U, Uᴴ, hUUh, hUhU⟩
  change matExp ((uU : Matrix n n ℂ) * Matrix.diagonal d * (↑(uU⁻¹) : Matrix n n ℂ)) =
    (uU : Matrix n n ℂ) * Matrix.diagonal (fun i => Complex.exp (d i)) *
      (↑(uU⁻¹) : Matrix n n ℂ)
  rw [← matExp_diagonal]
  exact Matrix.exp_units_conj uU _

private lemma toEig_matExp_smul_matLog {σ : Matrix n n ℂ} (hσ : σ.IsHermitian) (w : ℂ) :
    toEig hσ (matExp (w • matLog σ)) =
      Matrix.diagonal (fun i => Complex.exp (w * (Real.log (hσ.eigenvalues i) : ℂ))) := by
  have h1 : w • matLog σ =
      fromEig hσ (Matrix.diagonal (fun i => w * (Real.log (hσ.eigenvalues i) : ℂ))) := by
    rw [← fromEig_toEig hσ (w • matLog σ)]
    congr 1
    ext i j
    change eigEntry hσ i j (w • matLog σ) = _
    rw [map_smul, eigEntry_apply]
    unfold matLog
    rw [toEig_cfc hσ]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [h1, matExp_fromEig_diagonal, toEig_fromEig]

theorem logFrechetDeriv_comm {σ : Matrix n n ℂ} (hσ : σ.PosDef) (W : Matrix n n ℂ) :
    logFrechetDeriv σ (W * σ - σ * W) = W * matLog σ - matLog σ * W := by
  have hH := hσ.isHermitian
  refine eig_ext hH fun i j => ?_
  rw [eigEntry_logFrechetDeriv, map_sub, map_sub]
  simp only [eigEntry_apply, toEig_mul]
  unfold matLog
  rw [toEig_cfc hH, toEig_self hH, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  unfold logDivDiff
  by_cases hij : hH.eigenvalues i = hH.eigenvalues j
  · rw [hij]; ring
  · rw [ite_eq_right hij]
    have h1 : (hH.eigenvalues i : ℂ) - (hH.eigenvalues j : ℂ) ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast hij
    push_cast
    field_simp
    ring

/-! ### The scalar kernel of `expDuhamel` -/

private lemma integral_exp_line_mul_logDivDiff (x y : ℝ) :
    (∫ τ in (0 : ℝ)..1, Real.exp (τ * x + (1 - τ) * y)) *
      logDivDiff (Real.exp x) (Real.exp y) = 1 := by
  by_cases hxy : x = y
  · subst hxy
    have h1 : (fun τ : ℝ => Real.exp (τ * x + (1 - τ) * x)) = fun _ => Real.exp x := by
      funext τ; congr 1; ring
    rw [h1, intervalIntegral.integral_const]
    unfold logDivDiff
    rw [ite_eq_left rfl, sub_zero, one_smul, mul_inv_cancel₀ (Real.exp_pos x).ne']
  · have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hexp : Real.exp x ≠ Real.exp y := fun h => hxy (Real.exp_injective h)
    have hd : ∀ τ : ℝ, HasDerivAt (fun t : ℝ => (x - y)⁻¹ * Real.exp (t * x + (1 - t) * y))
        (Real.exp (τ * x + (1 - τ) * y)) τ := fun τ => by
      have h1 : HasDerivAt (fun t : ℝ => t * x + (1 - t) * y) (x - y) τ := by
        have h2 := ((hasDerivAt_id τ).mul_const x).add
          (((hasDerivAt_id τ).const_sub 1).mul_const y)
        refine h2.congr_deriv ?_
        ring
      refine (h1.exp.const_mul (x - y)⁻¹).congr_deriv ?_
      field_simp
    have hcont : Continuous (fun τ : ℝ => Real.exp (τ * x + (1 - τ) * y)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hd τ)
      (hcont.intervalIntegrable 0 1)]
    unfold logDivDiff
    rw [ite_eq_right hexp,Real.log_exp, Real.log_exp]
    have h3 : Real.exp x - Real.exp y ≠ 0 := sub_ne_zero.mpr hexp
    have h4 : (1 : ℝ) * x + (1 - 1) * y = x := by ring
    have h5 : (0 : ℝ) * x + (1 - 0) * y = y := by ring
    rw [h4, h5]
    field_simp

private lemma expDuhamel_integrand_continuous (L H : Matrix n n ℂ) :
    Continuous (fun τ : ℝ => matExp ((τ : ℂ) • L) * H * matExp (((1 - τ : ℝ) : ℂ) • L)) := by
  have h1 : Continuous (fun τ : ℝ => matExp ((τ : ℂ) • L)) :=
    matExp_continuous.comp (Complex.continuous_ofReal.smul continuous_const)
  have h2 : Continuous (fun τ : ℝ => matExp (((1 - τ : ℝ) : ℂ) • L)) :=
    matExp_continuous.comp
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul continuous_const)
  exact (h1.mul continuous_const).mul h2

private lemma eigEntry_expDuhamel {σ : Matrix n n ℂ} (hσ : σ.IsHermitian) (H : Matrix n n ℂ)
    (i j : n) :
    eigEntry hσ i j (expDuhamel (matLog σ) H) =
      ((∫ τ in (0 : ℝ)..1, Real.exp (τ * Real.log (hσ.eigenvalues i) +
        (1 - τ) * Real.log (hσ.eigenvalues j)) : ℝ) : ℂ) * eigEntry hσ i j H := by
  unfold expDuhamel
  have h1 := (eigEntry hσ i j).toContinuousLinearMap.intervalIntegral_comp_comm
    ((expDuhamel_integrand_continuous (matLog σ) H).intervalIntegrable
      (μ := MeasureTheory.volume) 0 1)
  change _ = eigEntry hσ i j _ at h1
  rw [← h1, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  change eigEntry hσ i j _ = _
  rw [eigEntry_apply, toEig_mul, toEig_mul, toEig_matExp_smul_matLog, toEig_matExp_smul_matLog,
    Matrix.mul_diagonal, Matrix.diagonal_mul, eigEntry_apply]
  push_cast
  rw [Complex.exp_add]
  ring

theorem logFrechetDeriv_expDuhamel {σ : Matrix n n ℂ} (hσ : σ.PosDef) (H : Matrix n n ℂ) :
    logFrechetDeriv σ (expDuhamel (matLog σ) H) = H ∧
    expDuhamel (matLog σ) (logFrechetDeriv σ H) = H := by
  have hH := hσ.isHermitian
  have hker : ∀ i j : n,
      ((∫ τ in (0 : ℝ)..1, Real.exp (τ * Real.log (hH.eigenvalues i) +
        (1 - τ) * Real.log (hH.eigenvalues j)) : ℝ) : ℂ) *
        (logDivDiff (hH.eigenvalues i) (hH.eigenvalues j) : ℂ) = 1 := fun i j => by
    have h := integral_exp_line_mul_logDivDiff (Real.log (hH.eigenvalues i))
      (Real.log (hH.eigenvalues j))
    rw [Real.exp_log (hσ.eigenvalues_pos i), Real.exp_log (hσ.eigenvalues_pos j)] at h
    rw [← Complex.ofReal_mul, h, Complex.ofReal_one]
  constructor
  · refine eig_ext hH fun i j => ?_
    rw [eigEntry_logFrechetDeriv, eigEntry_expDuhamel, ← mul_assoc, mul_comm (logDivDiff _ _ : ℂ),
      hker, one_mul]
  · refine eig_ext hH fun i j => ?_
    rw [eigEntry_expDuhamel, eigEntry_logFrechetDeriv, ← mul_assoc, hker, one_mul]

/-! ### Rules for `expDuhamel` -/

private lemma matExp_add_smul_one (A : Matrix n n ℂ) (c : ℂ) :
    matExp (A + c • (1 : Matrix n n ℂ)) = Complex.exp c • matExp A := by
  have h1 : matExp (c • (1 : Matrix n n ℂ)) = Complex.exp c • (1 : Matrix n n ℂ) := by
    rw [Matrix.smul_one_eq_diagonal, matExp_diagonal, Matrix.smul_one_eq_diagonal]
  have h2 : matExp (A + c • (1 : Matrix n n ℂ)) = matExp A * matExp (c • (1 : Matrix n n ℂ)) := by
    unfold matExp
    exact Matrix.exp_add_of_commute _ _ ((Commute.one_right A).smul_right c)
  rw [h2, h1, Matrix.mul_smul, Matrix.mul_one]

private lemma expDuhamel_add_smul_one (A H : Matrix n n ℂ) (c : ℂ) :
    expDuhamel (A + c • (1 : Matrix n n ℂ)) H = Complex.exp c • expDuhamel A H := by
  unfold expDuhamel
  rw [← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  change matExp ((τ : ℂ) • (A + c • (1 : Matrix n n ℂ))) * H *
      matExp (((1 - τ : ℝ) : ℂ) • (A + c • (1 : Matrix n n ℂ))) =
    Complex.exp c • (matExp ((τ : ℂ) • A) * H * matExp (((1 - τ : ℝ) : ℂ) • A))
  rw [smul_add, smul_add, smul_smul, smul_smul, matExp_add_smul_one, matExp_add_smul_one,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private lemma expDuhamel_sub_smul_one (A H : Matrix n n ℂ) (c : ℂ) :
    expDuhamel A (H - c • (1 : Matrix n n ℂ)) = expDuhamel A H - c • matExp A := by
  have h1 : ∀ τ : ℝ, matExp ((τ : ℂ) • A) * matExp (((1 - τ : ℝ) : ℂ) • A) = matExp A := by
    intro τ
    have hc : Commute ((τ : ℂ) • A) (((1 - τ : ℝ) : ℂ) • A) :=
      ((Commute.refl A).smul_left _).smul_right _
    unfold matExp
    rw [← Matrix.exp_add_of_commute _ _ hc, ← add_smul]
    congr 1
    push_cast
    rw [add_sub_cancel, one_smul]
  have h2 : c • matExp A = ∫ _τ in (0 : ℝ)..1, c • matExp A := by
    rw [intervalIntegral.integral_const, sub_zero, one_smul]
  unfold expDuhamel
  rw [h2, ← intervalIntegral.integral_sub
    ((expDuhamel_integrand_continuous A H).intervalIntegrable 0 1)
    (continuous_const.intervalIntegrable 0 1)]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  change matExp ((τ : ℂ) • A) * (H - c • (1 : Matrix n n ℂ)) * matExp (((1 - τ : ℝ) : ℂ) • A) =
    matExp ((τ : ℂ) • A) * H * matExp (((1 - τ : ℝ) : ℂ) • A) - c • matExp A
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h1]

/-! ### The derivative along a line of Gibbs states -/

omit [Fintype n] [DecidableEq n] in
private lemma line_isHermitian{D₀ V : Matrix n n ℂ} (hD₀ : D₀.IsHermitian) (hV : V.IsHermitian)
    (s : ℝ) : (D₀ + (s : ℂ) • V).IsHermitian := by
  refine hD₀.add ?_
  change ((s : ℂ) • V)ᴴ = (s : ℂ) • V
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hV.eq]

private lemma hasDerivAt_matExp_neg_line (D₀ V : Matrix n n ℂ) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ => matExp (-(D₀ + (s : ℂ) • V)))
      (expDuhamel (-(D₀ + (s₀ : ℂ) • V)) (-V)) s₀ := by
  have h1 := hasDerivAt_matExp_add_smul (-D₀) (-V) s₀
  have h2 : ∀ s : ℝ, -D₀ + (s : ℂ) • (-V) = -(D₀ + (s : ℂ) • V) := fun s => by
    rw [neg_add, smul_neg]
  simp only [h2] at h1
  exact h1

private lemma trace_matExp_neg_eq [Nonempty n] {D : Matrix n n ℂ} (hD : D.IsHermitian) :
    (matExp (-D)).trace = ((Complex.re (matExp (-D)).trace : ℝ) : ℂ) := by
  obtain ⟨Z, _, hZ, _⟩ := gibbsState_eq_cfc hD
  rw [hZ, Complex.ofReal_re]

/-- The real part of the trace as a real continuous linear map. -/
private noncomputable def reTrace : Matrix n n ℂ →L[ℝ] ℝ :=
  (Complex.reCLM.toLinearMap ∘ₗ
    (Matrix.traceLinearMap n ℂ ℂ).restrictScalars ℝ).toContinuousLinearMap

private lemma hasDerivAt_partition_line (D₀ V : Matrix n n ℂ) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.re (matExp (-(D₀ + (s : ℂ) • V))).trace)
      (Complex.re (expDuhamel (-(D₀ + (s₀ : ℂ) • V)) (-V)).trace) s₀ := by
  have h := (reTrace (n := n)).hasFDerivAt.comp_hasDerivAt s₀ (hasDerivAt_matExp_neg_line D₀ V s₀)
  exact h

theorem hasDerivWithinAt_matLog_gibbsState [Nonempty n] {D₀ V : Matrix n n ℂ}
    (hD₀ : D₀.IsHermitian) (hV : V.IsHermitian) {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1)
    {σ' : Matrix n n ℂ}
    (h : HasDerivWithinAt (fun s : ℝ => gibbsState (D₀ + (s : ℂ) • V)) σ' (Set.Icc 0 1) s₀) :
    HasDerivWithinAt (fun s : ℝ => matLog (gibbsState (D₀ + (s : ℂ) • V)))
      (logFrechetDeriv (gibbsState (D₀ + (s₀ : ℂ) • V)) σ') (Set.Icc 0 1) s₀ := by
  obtain ⟨Z', hZ'⟩ : ∃ Z' : ℝ, HasDerivAt
      (fun s : ℝ => Complex.re (matExp (-(D₀ + (s : ℂ) • V))).trace) Z' s₀ :=
    ⟨_, hasDerivAt_partition_line D₀ V s₀⟩
  have hlog := fun s : ℝ => gibbsState_posDef_and_log (line_isHermitian hD₀ hV s)
  have hEd := hasDerivAt_matExp_neg_line D₀ V s₀
  set E : ℝ → Matrix n n ℂ := fun s => matExp (-(D₀ + (s : ℂ) • V)) with hE
  set Z : ℝ → ℝ := fun s => Complex.re (E s).trace with hZ
  set E' : Matrix n n ℂ := expDuhamel (-(D₀ + (s₀ : ℂ) • V)) (-V) with hE'
  have hZpos : 0 < Z s₀ := (hlog s₀).1
  have hZne : (Z s₀ : ℂ) ≠ 0 := by exact_mod_cast hZpos.ne'
  -- the derivative of the logarithm
  have hLd : HasDerivAt (fun s : ℝ => matLog (gibbsState (D₀ + (s : ℂ) • V)))
      (-V - ((Z' / Z s₀ : ℝ) : ℂ) • (1 : Matrix n n ℂ)) s₀ := by
    have h1 : (fun s : ℝ => matLog (gibbsState (D₀ + (s : ℂ) • V))) =
        fun s : ℝ => -(D₀ + (s : ℂ) • V) - ((Real.log (Z s) : ℝ) : ℂ) • (1 : Matrix n n ℂ) :=
      funext fun s => (hlog s).2.2.2
    rw [h1]
    have h2 : HasDerivAt (fun s : ℝ => -(D₀ + (s : ℂ) • V)) (-V) s₀ := by
      have h3 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s₀ := Complex.ofRealCLM.hasDerivAt
      have h4 := ((h3.smul_const V).const_add D₀).neg
      rw [one_smul] at h4
      exact h4
    exact h2.sub ((hZ'.log hZpos.ne').ofReal_comp.smul_const (1 : Matrix n n ℂ))
  -- the derivative of the Gibbs state
  have hσd : HasDerivAt (fun s : ℝ => gibbsState (D₀ + (s : ℂ) • V))
      ((Z s₀ : ℂ)⁻¹ • E' + (-(Z' : ℂ) / (Z s₀ : ℂ) ^ 2) • E s₀) s₀ := by
    have h1 : (fun s : ℝ => gibbsState (D₀ + (s : ℂ) • V)) =
        fun s : ℝ => ((Z s : ℝ) : ℂ)⁻¹ • E s := funext fun s => by
      unfold gibbsState
      rw [trace_matExp_neg_eq (line_isHermitian hD₀ hV s)]
    rw [h1]
    exact (hZ'.ofReal_comp.fun_inv hZne).smul hEd
  -- both agree through `expDuhamel`
  have hσ'_eq : σ' = (Z s₀ : ℂ)⁻¹ • E' + (-(Z' : ℂ) / (Z s₀ : ℂ) ^ 2) • E s₀ :=
    (uniqueDiffOn_Icc_zero_one s₀ hs₀).eq_deriv _ h hσd.hasDerivWithinAt
  have hduh : expDuhamel (matLog (gibbsState (D₀ + (s₀ : ℂ) • V)))
      (-V - ((Z' / Z s₀ : ℝ) : ℂ) • (1 : Matrix n n ℂ)) = σ' := by
    have h1 : matLog (gibbsState (D₀ + (s₀ : ℂ) • V)) =
        -(D₀ + (s₀ : ℂ) • V) + (-((Real.log (Z s₀) : ℝ) : ℂ)) • (1 : Matrix n n ℂ) := by
      rw [(hlog s₀).2.2.2, neg_smul, ← sub_eq_add_neg]
    have h2 : Complex.exp (-((Real.log (Z s₀) : ℝ) : ℂ)) = (Z s₀ : ℂ)⁻¹ := by
      rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hZpos]
    rw [h1, expDuhamel_add_smul_one, expDuhamel_sub_smul_one, h2, hσ'_eq, smul_sub, smul_smul,
      sub_eq_add_neg, ← neg_smul]
    congr 2
    push_cast
    field_simp
  have hfin := (logFrechetDeriv_expDuhamel (hlog s₀).2.1
    (-V - ((Z' / Z s₀ : ℝ) : ℂ) • (1 : Matrix n n ℂ))).1
  rw [hduh] at hfin
  rw [hfin]
  exact hLd.hasDerivWithinAt

end QuantumThermalization
