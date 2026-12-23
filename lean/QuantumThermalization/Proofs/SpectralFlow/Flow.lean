-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Core.FactPackages
public import QuantumThermalization.Proofs.SpectralFlow.Dyson
import QuantumThermalization.Proofs.SpectralFlow.FilterFacts
import QuantumThermalization.Proofs.MatrixTraceProps
import QuantumThermalization.Proofs.SpinAlgebraProps
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.NoncommRing

/-!
# The Hastings-Wen spectral flow

The factor `O_s` is the Dyson series of `-½ Φ_{M + t V}(V)`, and its inverse is the adjoint of the
Dyson series of `+½ Φ_{M + t V}(V)`. We prove the factorization
`e^{-(M + s V)} = O_s e^{-M} O_s*`, the norm bounds, uniqueness, compatibility with `embedOp`, and
the comparison of two flows, and collect them in `spectralFlowInputs_proved`.
-/

@[expose] public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Generator `-½ Φ_{M + t V}(V)` of the spectral flow. -/
noncomputable def hwGen (M V : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  (-(1 / 2 : ℂ)) • hwFilter (M + (t : ℂ) • V) V

/-- Spectral flow factor `O_s`. -/
noncomputable def hwFac (M V : Matrix n n ℂ) (s : ℝ) : Matrix n n ℂ :=
  dyson (hwGen M V) s

/-- Inverse `O_s⁻¹` of the spectral flow factor. -/
noncomputable def hwFacInv (M V : Matrix n n ℂ) (s : ℝ) : Matrix n n ℂ :=
  (dyson (fun t => -hwGen M V t) s)ᴴ

/-! ### The generator -/

lemma hwGen_isHermitian {M V : Matrix n n ℂ} (hM : M.IsHermitian) (hV : V.IsHermitian) (t : ℝ) :
    (hwGen M V t)ᴴ = hwGen M V t := by
  have hstar : star (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by simp
  rw [hwGen, Matrix.conjTranspose_smul, (hwFilter_line_isHermitian hM hV t).eq, hstar]

lemma norm_hwGen_le (FA : HyperbolicFourierFacts) {M V : Matrix n n ℂ} (hM : M.IsHermitian)
    (hV : V.IsHermitian) (t : ℝ) : ‖hwGen M V t‖ ≤ opNorm V / 2 := by
  have hfilter : ‖hwFilter (M + (t : ℂ) • V) V‖ ≤ opNorm V := opNorm_hwFilter_line_le FA hM hV t
  have hhalf : ‖(-(1 / 2 : ℂ))‖ = 1 / 2 := by norm_num
  rw [hwGen, norm_smul, hhalf]
  linarith

lemma continuous_hwGen (FA : HyperbolicFourierFacts) {M V : Matrix n n ℂ} (hM : M.IsHermitian)
    (hV : V.IsHermitian) : Continuous (hwGen M V) :=
  (continuous_hwFilter_line FA hM hV).const_smul (-(1 / 2 : ℂ))

private lemma opNorm_half_nonneg (V : Matrix n n ℂ) : 0 ≤ opNorm V / 2 :=
  div_nonneg (norm_nonneg V) zero_le_two

/-! ### The two differential equations -/

lemma hwFac_zero (M V : Matrix n n ℂ) : hwFac M V 0 = 1 := dyson_at_zero _

lemma hwFacInv_zero (M V : Matrix n n ℂ) : hwFacInv M V 0 = 1 := by
  rw [hwFacInv, dyson_at_zero, Matrix.conjTranspose_one]

lemma hasDerivAt_hwFac (FA : HyperbolicFourierFacts) {M V : Matrix n n ℂ} (hM : M.IsHermitian)
    (hV : V.IsHermitian) (t : ℝ) : HasDerivAt (hwFac M V) (hwGen M V t * hwFac M V t) t :=
  hasDerivAt_dyson opNorm_one_le (continuous_hwGen FA hM hV) (opNorm_half_nonneg V)
    (norm_hwGen_le FA hM hV) t

lemma hasDerivAt_hwFacInv (FA : HyperbolicFourierFacts) {M V : Matrix n n ℂ} (hM : M.IsHermitian)
    (hV : V.IsHermitian) (t : ℝ) :
    HasDerivAt (hwFacInv M V) (-(hwFacInv M V t * hwGen M V t)) t := by
  have hneg : ∀ τ, ‖-hwGen M V τ‖ ≤ opNorm V / 2 := fun τ => by
    rw [norm_neg]; exact norm_hwGen_le FA hM hV τ
  have hder := (hasDerivAt_dyson opNorm_one_le (continuous_hwGen FA hM hV).neg
    (opNorm_half_nonneg V) hneg t).star
  have hval : star (-hwGen M V t * dyson (fun τ => -hwGen M V τ) t) =
      -(hwFacInv M V t * hwGen M V t) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_neg,
      hwGen_isHermitian hM hV, mul_neg, hwFacInv]
  rw [← hval]
  exact hder

/-! ### Constant products -/

/-- A path with zero derivative keeps its value at `0`. -/
private lemma eq_at_zero_of_hasDerivAt_zero {F : ℝ → Matrix n n ℂ}
    (hF : ∀ t, HasDerivAt F 0 t) (s : ℝ) : F s = F 0 :=
  is_const_of_deriv_eq_zero (fun t => (hF t).differentiableAt) (fun t => (hF t).deriv) s 0

/-- Any solution of the flow equation is undone by `hwFacInv`. -/
private lemma hwFacInv_mul_solution (FA : HyperbolicFourierFacts) {M V : Matrix n n ℂ}
    (hM : M.IsHermitian) (hV : V.IsHermitian) {X : ℝ → Matrix n n ℂ} (hX0 : X 0 = 1)
    (hX : ∀ t, HasDerivAt X (hwGen M V t * X t) t) (s : ℝ) : hwFacInv M V s * X s = 1 := by
  have hconst : ∀ t, HasDerivAt (fun τ => hwFacInv M V τ * X τ) 0 t := by
    intro t
    have hprod := (hasDerivAt_hwFacInv FA hM hV t).mul (hX t)
    have hval : -(hwFacInv M V t * hwGen M V t) * X t +
        hwFacInv M V t * (hwGen M V t * X t) = 0 := by
      noncomm_ring
    rw [← hval]
    exact hprod
  have hs := eq_at_zero_of_hasDerivAt_zero hconst s
  simpa [hwFacInv_zero, hX0] using hs

theorem hwFacInv_mul_hwFac (FA : HyperbolicFourierFacts) {M V : Matrix n n ℂ}
    (hM : M.IsHermitian) (hV : V.IsHermitian) (s : ℝ) : hwFacInv M V s * hwFac M V s = 1 :=
  hwFacInv_mul_solution FA hM hV (hwFac_zero M V) (hasDerivAt_hwFac FA hM hV) s

theorem hwFac_mul_hwFacInv (FA : HyperbolicFourierFacts) {M V : Matrix n n ℂ}
    (hM : M.IsHermitian) (hV : V.IsHermitian) (s : ℝ) : hwFac M V s * hwFacInv M V s = 1 :=
  mul_eq_one_comm.mp (hwFacInv_mul_hwFac FA hM hV s)

/-- Uniqueness: every solution of the flow equation with value `1` at `0` is `hwFac`. -/
theorem eq_hwFac_of_hasDerivAt (FA : HyperbolicFourierFacts) {M V : Matrix n n ℂ}
    (hM : M.IsHermitian) (hV : V.IsHermitian) {X : ℝ → Matrix n n ℂ} (hX0 : X 0 = 1)
    (hX : ∀ t, HasDerivAt X (hwGen M V t * X t) t) (s : ℝ) : X s = hwFac M V s := by
  calc X s = hwFac M V s * hwFacInv M V s * X s := by
        rw [hwFac_mul_hwFacInv FA hM hV, one_mul]
    _ = hwFac M V s := by
        rw [mul_assoc, hwFacInv_mul_solution FA hM hV hX0 hX, mul_one]

/-! ### Factorization of the exponential -/

private lemma hasDerivAt_matExp_line (FA : HyperbolicFourierFacts) {M V : Matrix n n ℂ}
    (hM : M.IsHermitian) (hV : V.IsHermitian) (t : ℝ) :
    HasDerivAt (fun s : ℝ => matExp (-(M + (s : ℂ) • V)))
      (hwGen M V t * matExp (-(M + (t : ℂ) • V)) +
        matExp (-(M + (t : ℂ) • V)) * hwGen M V t) t := by
  have hder := hasDerivAt_matExp_neg_line FA hM hV t
  rw [smul_add, ← smul_mul_assoc, ← mul_smul_comm] at hder
  exact hder

private lemma hwFacInv_conj_matExp (FA : HyperbolicFourierFacts) {M V : Matrix n n ℂ}
    (hM : M.IsHermitian) (hV : V.IsHermitian) (s : ℝ) :
    hwFacInv M V s * matExp (-(M + (s : ℂ) • V)) * (hwFacInv M V s)ᴴ = matExp (-M) := by
  have hconst : ∀ t, HasDerivAt
      (fun τ : ℝ => hwFacInv M V τ * matExp (-(M + (τ : ℂ) • V)) * (hwFacInv M V τ)ᴴ) 0 t := by
    intro t
    have hinv := hasDerivAt_hwFacInv FA hM hV t
    have hprod := (hinv.mul (hasDerivAt_matExp_line FA hM hV t)).mul hinv.star
    have hstar : star (-(hwFacInv M V t * hwGen M V t)) =
        -(hwGen M V t * (hwFacInv M V t)ᴴ) := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
        hwGen_isHermitian hM hV]
    rw [hstar] at hprod
    refine hprod.congr_deriv ?_
    simp only [Pi.mul_apply, Matrix.star_eq_conjTranspose]
    noncomm_ring
  have hs := eq_at_zero_of_hasDerivAt_zero hconst s
  simpa [hwFacInv_zero] using hs

theorem matExp_line_eq_hwFac_conj (FA : HyperbolicFourierFacts) {M V : Matrix n n ℂ}
    (hM : M.IsHermitian) (hV : V.IsHermitian) (s : ℝ) :
    matExp (-(M + (s : ℂ) • V)) = hwFac M V s * matExp (-M) * (hwFac M V s)ᴴ := by
  have hright : (hwFacInv M V s)ᴴ * (hwFac M V s)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hwFac_mul_hwFacInv FA hM hV, Matrix.conjTranspose_one]
  rw [← hwFacInv_conj_matExp FA hM hV s]
  calc matExp (-(M + (s : ℂ) • V))
      = (hwFac M V s * hwFacInv M V s) * matExp (-(M + (s : ℂ) • V)) *
          ((hwFacInv M V s)ᴴ * (hwFac M V s)ᴴ) := by
        rw [hwFac_mul_hwFacInv FA hM hV, hright, one_mul, mul_one]
    _ = hwFac M V s * (hwFacInv M V s * matExp (-(M + (s : ℂ) • V)) * (hwFacInv M V s)ᴴ) *
          (hwFac M V s)ᴴ := by
        simp only [mul_assoc]

/-! ### Norm bounds -/

theorem opNorm_hwFac_le_exp (FA : HyperbolicFourierFacts) {M V : Matrix n n ℂ}
    (hM : M.IsHermitian) (hV : V.IsHermitian) (s : ℝ) :
    opNorm (hwFac M V s) ≤ Real.exp (opNorm V / 2 * |s|) :=
  norm_dyson_le opNorm_one_le (continuous_hwGen FA hM hV) (opNorm_half_nonneg V)
    (norm_hwGen_le FA hM hV) s

theorem opNorm_hwFacInv_le_exp (FA : HyperbolicFourierFacts) {M V : Matrix n n ℂ}
    (hM : M.IsHermitian) (hV : V.IsHermitian) (s : ℝ) :
    opNorm (hwFacInv M V s) ≤ Real.exp (opNorm V / 2 * |s|) := by
  have hneg : ∀ τ, ‖-hwGen M V τ‖ ≤ opNorm V / 2 := fun τ => by
    rw [norm_neg]; exact norm_hwGen_le FA hM hV τ
  rw [hwFacInv, opNorm_conjTranspose]
  exact norm_dyson_le opNorm_one_le (continuous_hwGen FA hM hV).neg (opNorm_half_nonneg V) hneg s

private lemma exp_half_mul_abs_le (V : Matrix n n ℂ) {s : ℝ} (hs : |s| ≤ 1) :
    Real.exp (opNorm V / 2 * |s|) ≤ Real.exp (opNorm V / 2) :=
  Real.exp_le_exp.mpr (mul_le_of_le_one_right (opNorm_half_nonneg V) hs)

theorem opNorm_hwFac_le (FA : HyperbolicFourierFacts) {M V : Matrix n n ℂ}
    (hM : M.IsHermitian) (hV : V.IsHermitian) {s : ℝ} (hs : |s| ≤ 1) :
    opNorm (hwFac M V s) ≤ Real.exp (opNorm V / 2) :=
  (opNorm_hwFac_le_exp FA hM hV s).trans (exp_half_mul_abs_le V hs)

theorem opNorm_hwFacInv_le (FA : HyperbolicFourierFacts) {M V : Matrix n n ℂ}
    (hM : M.IsHermitian) (hV : V.IsHermitian) {s : ℝ} (hs : |s| ≤ 1) :
    opNorm (hwFacInv M V s) ≤ Real.exp (opNorm V / 2) :=
  (opNorm_hwFacInv_le_exp FA hM hV s).trans (exp_half_mul_abs_le V hs)

/-! ### Embedding -/

private noncomputable def embedCLM {d q : ℕ} {B Λ : Finset (Site d)} (hB : B ⊆ Λ) :
    Op d q B →L[ℝ] Op d q Λ :=
  (({ toFun := embedOp hB
      map_add' := embedOp_add hB
      map_smul' := embedOp_smul hB } :
      Op d q B →ₗ[ℂ] Op d q Λ).toContinuousLinearMap).restrictScalars ℝ

private lemma hwGen_embedOp (FA : HyperbolicFourierFacts) {d q : ℕ} {B Λ : Finset (Site d)}
    (hB : B ⊆ Λ) {M V : Op d q B} (hM : M.IsHermitian) (hV : V.IsHermitian) (t : ℝ) :
    hwGen (embedOp hB M) (embedOp hB V) t = embedOp hB (hwGen M V t) := by
  have htV : ((t : ℂ) • V).IsHermitian := by
    change ((t : ℂ) • V)ᴴ = _
    rw [Matrix.conjTranspose_smul, hV.eq, Complex.star_def, Complex.conj_ofReal]
  rw [hwGen, hwGen, ← embedOp_smul, ← embedOp_add, hwFilter_embedOp FA hB (hM.add htV) hV,
    embedOp_smul]

theorem hwFac_embedOp (FA : HyperbolicFourierFacts) {d q : ℕ} {B Λ : Finset (Site d)}
    (hB : B ⊆ Λ) {M V : Op d q B} (hM : M.IsHermitian) (hV : V.IsHermitian) (s : ℝ) :
    hwFac (embedOp hB M) (embedOp hB V) s = embedOp hB (hwFac M V s) := by
  have hX0 : embedOp hB (hwFac M V 0) = 1 := by rw [hwFac_zero, embedOp_one]
  have hX : ∀ t, HasDerivAt (fun τ => embedOp hB (hwFac M V τ))
      (hwGen (embedOp hB M) (embedOp hB V) t * embedOp hB (hwFac M V t)) t := by
    intro t
    rw [hwGen_embedOp FA hB hM hV, ← embedOp_mul]
    exact (embedCLM (q := q) hB).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_hwFac FA hM hV t)
  exact (eq_hwFac_of_hasDerivAt FA (embedOp_isHermitian hB hM) (embedOp_isHermitian hB hV)
    hX0 hX s).symm

/-! ### Comparison of two flows -/

/-- `(e^y - 1) ≤ y e^y`. -/
private lemma exp_sub_one_le_mul_exp (y : ℝ) : Real.exp y - 1 ≤ y * Real.exp y := by
  have hneg : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
  have hmul := mul_le_mul_of_nonneg_right hneg (Real.exp_pos y).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  linarith

private lemma gronwallBound_zero_le {K e₀ s : ℝ} (hK : 0 ≤ K) (he : 0 ≤ e₀)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : gronwallBound 0 K e₀ s ≤ e₀ * Real.exp K := by
  rcases hK.eq_or_lt with rfl | hKpos
  · rw [gronwallBound_K0]
    simpa using mul_le_of_le_one_right he hs.2
  · rw [gronwallBound_of_K_ne_0 hKpos.ne']
    have hstep : e₀ / K * (Real.exp (K * s) - 1) ≤ e₀ / K * (K * s * Real.exp (K * s)) :=
      mul_le_mul_of_nonneg_left (exp_sub_one_le_mul_exp _) (div_nonneg he hK)
    have hexp : s * Real.exp (K * s) ≤ 1 * Real.exp K :=
      mul_le_mul hs.2 (Real.exp_le_exp.mpr (mul_le_of_le_one_right hK hs.2))
        (Real.exp_pos _).le zero_le_one
    calc 0 * Real.exp (K * s) + e₀ / K * (Real.exp (K * s) - 1)
        ≤ e₀ / K * (K * s * Real.exp (K * s)) := by rw [zero_mul, zero_add]; exact hstep
      _ = e₀ * (s * Real.exp (K * s)) := by field_simp
      _ ≤ e₀ * (1 * Real.exp K) := mul_le_mul_of_nonneg_left hexp he
      _ = e₀ * Real.exp K := by rw [one_mul]

/-- Gronwall bound on `[0, 1]` for a path that starts at zero. -/
private lemma norm_le_of_deriv_bound {F F' : ℝ → Matrix n n ℂ} {K e₀ : ℝ} (hK : 0 ≤ K)
    (he : 0 ≤ e₀) (hF0 : F 0 = 0) (hF : ∀ t, HasDerivAt F (F' t) t)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖F' t‖ ≤ K * ‖F t‖ + e₀) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : ‖F s‖ ≤ e₀ * Real.exp K := by
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (a := 0) (b := 1)
    (fun t _ => (hF t).continuousAt.continuousWithinAt) (fun t _ => (hF t).hasDerivWithinAt)
    (by rw [hF0, norm_zero]) (fun t ht => hbound t (Set.Ico_subset_Icc_self ht)) s hs
  rw [sub_zero] at hgron
  exact hgron.trans (gronwallBound_zero_le hK he hs)

/-- The same bound on `[-1, 1]`, by reflection. -/
private lemma norm_le_of_deriv_bound_abs {F F' : ℝ → Matrix n n ℂ} {K e₀ : ℝ} (hK : 0 ≤ K)
    (he : 0 ≤ e₀) (hF0 : F 0 = 0) (hF : ∀ t, HasDerivAt F (F' t) t)
    (hbound : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖F' t‖ ≤ K * ‖F t‖ + e₀) {s : ℝ} (hs : |s| ≤ 1) :
    ‖F s‖ ≤ e₀ * Real.exp K := by
  obtain ⟨hlow, hupp⟩ := abs_le.mp hs
  rcases le_total 0 s with hpos | hneg
  · exact norm_le_of_deriv_bound hK he hF0 hF
      (fun t ht => hbound t ⟨by linarith [ht.1], ht.2⟩) ⟨hpos, hupp⟩
  · have hrefl : ∀ t, HasDerivAt (fun τ => F (-τ)) (-F' (-t)) t := by
      intro t
      have hcomp := (hF (-t)).scomp t (hasDerivAt_neg t)
      rw [neg_one_smul] at hcomp
      exact hcomp
    have hres := norm_le_of_deriv_bound (F := fun τ => F (-τ)) (F' := fun τ => -F' (-τ)) hK he
      (by simpa using hF0) hrefl
      (fun t ht => by
        rw [norm_neg]
        exact hbound (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (s := -s) ⟨by linarith, by linarith⟩
    simpa using hres

theorem opNorm_hwFac_sub_le (FA : HyperbolicFourierFacts) {M₁ M₂ V : Matrix n n ℂ} {ε : ℝ}
    (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian) (hV : V.IsHermitian) (hε : 0 ≤ ε)
    (hclose : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      opNorm (hwFilter (M₁ + (t : ℂ) • V) V - hwFilter (M₂ + (t : ℂ) • V) V) ≤ ε)
    {s : ℝ} (hs : |s| ≤ 1) :
    opNorm (hwFac M₁ V s - hwFac M₂ V s) ≤ (1 / 2 : ℝ) * Real.exp (opNorm V) * ε := by
  have hgen : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖hwGen M₁ V t - hwGen M₂ V t‖ ≤ ε / 2 := by
    intro t ht
    have hhalf : ‖(-(1 / 2 : ℂ))‖ = 1 / 2 := by norm_num
    have hfilter : ‖hwFilter (M₁ + (t : ℂ) • V) V - hwFilter (M₂ + (t : ℂ) • V) V‖ ≤ ε :=
      hclose t ht
    rw [hwGen, hwGen, ← smul_sub, norm_smul, hhalf]
    linarith
  have he₀ : 0 ≤ ε / 2 * Real.exp (opNorm V / 2) := by positivity
  have hder : ∀ t, HasDerivAt (fun τ => hwFac M₁ V τ - hwFac M₂ V τ)
      (hwGen M₁ V t * hwFac M₁ V t - hwGen M₂ V t * hwFac M₂ V t) t := fun t =>
    (hasDerivAt_hwFac FA hM₁ hV t).sub (hasDerivAt_hwFac FA hM₂ hV t)
  have hbound : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      ‖hwGen M₁ V t * hwFac M₁ V t - hwGen M₂ V t * hwFac M₂ V t‖ ≤
        opNorm V / 2 * ‖hwFac M₁ V t - hwFac M₂ V t‖ + ε / 2 * Real.exp (opNorm V / 2) := by
    intro t ht
    have hfac : ‖hwFac M₂ V t‖ ≤ Real.exp (opNorm V / 2) :=
      opNorm_hwFac_le FA hM₂ hV (abs_le.mpr ht)
    have hsplit : hwGen M₁ V t * hwFac M₁ V t - hwGen M₂ V t * hwFac M₂ V t =
        hwGen M₁ V t * (hwFac M₁ V t - hwFac M₂ V t) +
          (hwGen M₁ V t - hwGen M₂ V t) * hwFac M₂ V t := by noncomm_ring
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_hwGen_le FA hM₁ hV t) (norm_nonneg _))
    · exact (norm_mul_le _ _).trans
        (mul_le_mul (hgen t ht) hfac (norm_nonneg _) (by positivity))
  have hres := norm_le_of_deriv_bound_abs (opNorm_half_nonneg V) he₀
    (by simp only [hwFac_zero, sub_self]) hder hbound hs
  have hexp : Real.exp (opNorm V / 2) * Real.exp (opNorm V / 2) = Real.exp (opNorm V) := by
    rw [← Real.exp_add, add_halves]
  calc opNorm (hwFac M₁ V s - hwFac M₂ V s)
      ≤ ε / 2 * Real.exp (opNorm V / 2) * Real.exp (opNorm V / 2) := hres
    _ = (1 / 2 : ℝ) * Real.exp (opNorm V) * ε := by rw [mul_assoc, hexp]; ring

/-! ### Assembly -/

/-- The spectral flow of the Hastings-Wen filter, with all properties collected in
`SpectralFlowFacts`. -/
noncomputable def spectralFlowInputs_proved (FA : HyperbolicFourierFacts) : SpectralFlowFacts where
  hwFactor := hwFac
  hwFactorInv := hwFacInv
  hwFactor_mul_inv _ _ s hM hV _ := hwFac_mul_hwFacInv FA hM hV s
  hwFactor_inv_mul _ _ s hM hV _ := hwFacInv_mul_hwFac FA hM hV s
  hwFactor_exp _ _ s hM hV _ := matExp_line_eq_hwFac_conj FA hM hV s
  hwFactor_opNorm _ _ _ hM hV hs := opNorm_hwFac_le FA hM hV hs
  hwFactorInv_opNorm _ _ _ hM hV hs := opNorm_hwFacInv_le FA hM hV hs
  hwFactor_embedOp hB _ _ s hM hV _ := hwFac_embedOp FA hB hM hV s
  hwFactor_duhamel_compare _ _ _ _ hM₁ hM₂ hV hε hclose _ hs :=
    opNorm_hwFac_sub_le FA hM₁ hM₂ hV hε hclose hs

end QuantumThermalization
