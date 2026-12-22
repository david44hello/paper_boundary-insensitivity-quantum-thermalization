-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Core.FactPackages
import QuantumThermalization.Core.LocalLogMatrix
import QuantumThermalization.Core.LogReplacementCore
import QuantumThermalization.Core.SitewiseCKGMatrix
import QuantumThermalization.Proofs.CKGIntegralRep
import QuantumThermalization.Proofs.GibbsBounds
import QuantumThermalization.Proofs.MatrixTraceProps
import QuantumThermalization.Proofs.SemigroupDuhamel
import QuantumThermalization.Proofs.SitewiseWiring
import QuantumThermalization.Proofs.SpinAlgebraProps
import QuantumThermalization.Proofs.SuperOpNorms

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From the `L²` logarithmic Sobolev inequality to Rényi-2 decay

The implication of Chen, Ding and Lu, Lemma 2.1, (2.10)–(2.12), proved here for the
one-copy generator and for `m` independent copies:
1. `relEnt_sq_ge_neg_two_log`: the Jensen bound `D(Y² ‖ σ) ≥ -2 log Tr(Y √σ)` for positive
   semidefinite `Y` of Hilbert–Schmidt norm one;
2. `renyi2_expSuperOp_decay`: decay of the sandwiched Rényi-2 divergence along any semigroup
   whose generator is related by detailed balance to a form with an `L²` inequality;
3. `ckgCoupling_detailedPair`: the detailed-balance relation for one coupling `u`, any finite
   index type, and the integrated annihilator form;
4. `cdl_lem_2_1_single_proved` and `cdl_lem_2_1_tensor_proved`.
-/

public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### The Jensen bound -/

section Jensen

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Squared overlap `|⟨i, j⟩|²` of the eigenvectors of two Hermitian matrices. -/
private noncomputable def eigOverlap {A B : Matrix n n ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (i j : n) : ℝ :=
  ‖((hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hB.eigenvectorUnitary : Matrix n n ℂ)) i j‖ ^ 2

private lemma unitary_mul_star (U : Matrix.unitaryGroup n ℂ) :
    (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp U.property

private lemma unitary_star_mul (U : Matrix.unitaryGroup n ℂ) :
    (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp U.property

private lemma mul_star_self_eq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma eigOverlap_sum {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i : n) : ∑ j, eigOverlap hA hB i j = 1 := by
  obtain ⟨W, hWdef⟩ : ∃ W : Matrix n n ℂ, W =
    (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hB.eigenvectorUnitary : Matrix n n ℂ) := ⟨_, rfl⟩
  have hW : W * Wᴴ = 1 := by
    rw [hWdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (hB.eigenvectorUnitary : Matrix n n ℂ), unitary_mul_star,
      Matrix.one_mul, unitary_star_mul]
  have hii := congr_fun (congr_fun hW i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hii
  simp only [Matrix.conjTranspose_apply, mul_star_self_eq] at hii
  unfold eigOverlap
  rw [← hWdef]
  exact_mod_cast hii

private lemma re_trace_cfc_mul_cfc {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (f g : ℝ → ℝ) :
    Complex.re (cfc f A * cfc g B).trace =
      ∑ i, ∑ j, f (hA.eigenvalues i) * g (hB.eigenvalues j) * eigOverlap hA hB i j := by
  rw [cfc_eq_spectral_poly hA f, cfc_eq_spectral_poly hB g]
  obtain ⟨U, hU⟩ : ∃ U : Matrix n n ℂ, U = (hA.eigenvectorUnitary : Matrix n n ℂ) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Matrix n n ℂ, V = (hB.eigenvectorUnitary : Matrix n n ℂ) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Matrix n n ℂ, F =
    Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Matrix n n ℂ, G =
    Matrix.diagonal (fun i => (g (hB.eigenvalues i) : ℂ)) := ⟨_, rfl⟩
  have h1 : (U * F * Uᴴ * (V * G * Vᴴ)).trace = ((F * (Uᴴ * V)) * (G * (Uᴴ * V)ᴴ)).trace := by
    calc (U * F * Uᴴ * (V * G * Vᴴ)).trace
        = (U * (F * Uᴴ * V * G * Vᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = ((F * Uᴴ * V * G * Vᴴ) * U).trace := Matrix.trace_mul_comm _ _
      _ = ((F * (Uᴴ * V)) * (G * (Uᴴ * V)ᴴ)).trace := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
  rw [← hU, ← hV, ← hF, ← hG, h1, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hF, hG, Matrix.diagonal_mul, Matrix.diagonal_mul, Matrix.conjTranspose_apply]
  have hrw : (f (hA.eigenvalues i) : ℂ) * (Uᴴ * V) i j *
      ((g (hB.eigenvalues j) : ℂ) * star ((Uᴴ * V) i j)) =
      ((f (hA.eigenvalues i) * g (hB.eigenvalues j) * eigOverlap hA hB i j : ℝ) : ℂ) := by
    unfold eigOverlap
    rw [← hU, ← hV]
    push_cast
    have h := mul_star_self_eq ((Uᴴ * V) i j)
    push_cast at h
    linear_combination (f (hA.eigenvalues i) : ℂ) * (g (hB.eigenvalues j) : ℂ) * h
  rw [hrw, Complex.ofReal_re]

omit [DecidableEq n] in
/-- `renyi2_jensen_finite_sum_support` with an arbitrary finite index type. -/
private lemma jensen_fintype (w : n → n → ℝ) (y s : n → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hw1 : ∑ i, ∑ j, w i j = 1) (hy : ∀ i, 0 ≤ y i)
    (hsupp : ∀ i j, y i = 0 → w i j = 0) (hs : ∀ j, 0 < s j) :
    -2 * Real.log (∑ i, ∑ j, w i j * (Real.sqrt (s j) / y i)) ≤
      ∑ i, ∑ j, w i j * Real.log (y i ^ 2 / s j) := by
  let e := (Fintype.equivFin n).symm
  have key : ∀ F : n → n → ℝ, ∑ i, ∑ j, F (e i) (e j) = ∑ i, ∑ j, F i j := fun F => by
    rw [← e.sum_comp (fun i => ∑ j, F i j)]
    exact Finset.sum_congr rfl fun i _ => e.sum_comp (F (e i))
  obtain ⟨F, hF⟩ : ∃ F : n → n → ℝ, F = fun i j => w i j * (Real.sqrt (s j) / y i) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : n → n → ℝ, G = fun i j => w i j * Real.log (y i ^ 2 / s j) := ⟨_, rfl⟩
  have h : -2 * Real.log (∑ i, ∑ j, F (e i) (e j)) ≤ ∑ i, ∑ j, G (e i) (e j) := by
    rw [hF, hG]
    exact renyi2_jensen_finite_sum_support (fun i j => w (e i) (e j)) (fun i => y (e i))
      (fun j => s (e j)) (fun i j => hw _ _) ((key w).trans hw1) (fun i => hy _)
      (fun i j => hsupp _ _) (fun j => hs _)
  rw [key, key, hF, hG] at h
  exact h

private lemma mul_self_eq_cfc {Y : Matrix n n ℂ} (hY : Y.IsHermitian) :
    Y * Y = cfc (fun u : ℝ => u * u) Y := by
  have h := cfc_mul_cfc_poly hY (fun u => u) (fun u => u)
  rwa [cfc_id_eq_poly hY] at h

private lemma matLog_mul_self {Y : Matrix n n ℂ} (hY : Y.IsHermitian) :
    matLog (Y * Y) = cfc (fun u : ℝ => Real.log (u * u)) Y := by
  have hfin : (spectrum ℝ Y).Finite := by
    rw [hY.spectrum_real_eq_range_eigenvalues]; exact Set.finite_range _
  unfold matLog
  rw [mul_self_eq_cfc hY]
  exact (cfc_comp' Real.log (fun u : ℝ => u * u) Y ((hfin.image _).continuousOn _)
    (hfin.continuousOn _) hY.isSelfAdjoint).symm

/-- Jensen's inequality for the logarithm on the weights `y_i² |⟨i, j⟩|²`:
`D(Y² ‖ σ) ≥ -2 log Tr(Y √σ)` for positive semidefinite `Y` with `‖Y‖₂ = 1`. -/
theorem relEnt_sq_ge_neg_two_log {Y σ : Matrix n n ℂ} (hY : Y.PosSemidef) (hY1 : hsNorm Y = 1)
    (hσ : σ.PosDef) :
    -2 * Real.log (Complex.re (Y * cfc Real.sqrt σ).trace) ≤ relEnt (Y * Y) σ := by
  have hYh := hY.isHermitian
  have hσh := hσ.isHermitian
  let y := hYh.eigenvalues
  let s := hσh.eigenvalues
  let p := eigOverlap hYh hσh
  have hy : ∀ i, 0 ≤ y i := fun i => hY.eigenvalues_nonneg i
  have hs : ∀ j, 0 < s j := fun j => hσ.eigenvalues_pos j
  have hp : ∀ i j, 0 ≤ p i j := fun i j => sq_nonneg _
  have hp1 : ∀ i, ∑ j, p i j = 1 := eigOverlap_sum hYh hσh
  have hnorm : ∑ i, y i * y i = 1 := by
    have h := hsNorm_sq Y
    rw [hY1, one_pow, hYh.eq, mul_self_eq_cfc hYh, cfc_trace_re_eq_sum_poly hYh] at h
    exact h.symm
  have hw1 : ∑ i, ∑ j, y i * y i * p i j = 1 := by
    simp_rw [← Finset.mul_sum, hp1, mul_one]; exact hnorm
  have hT : Complex.re (Y * cfc Real.sqrt σ).trace =
      ∑ i, ∑ j, y i * y i * p i j * (Real.sqrt (s j) / y i) := by
    have h := re_trace_cfc_mul_cfc hYh hσh (fun u => u) Real.sqrt
    rw [cfc_id_eq_poly hYh] at h
    rw [h]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change y i * Real.sqrt (s j) * p i j = _
    by_cases h0 : y i = 0
    · simp [h0]
    · field_simp
  have hR : relEnt (Y * Y) σ = ∑ i, ∑ j, y i * y i * p i j * Real.log (y i ^ 2 / s j) := by
    unfold relEnt
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, matLog_mul_self hYh,
      mul_self_eq_cfc hYh, cfc_mul_cfc_poly hYh, cfc_trace_re_eq_sum_poly hYh]
    unfold matLog
    rw [re_trace_cfc_mul_cfc hYh hσh, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change y i * y i * Real.log (y i * y i) - ∑ j, y i * y i * Real.log (s j) * p i j = _
    have h1 : y i * y i * Real.log (y i * y i) =
        ∑ j, y i * y i * Real.log (y i * y i) * p i j := by
      rw [← Finset.mul_sum, hp1, mul_one]
    rw [h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h0 : y i = 0
    · simp [h0]
    · rw [Real.log_div (pow_ne_zero 2 h0) (hs j).ne', sq]; ring
  rw [hT, hR]
  exact jensen_fintype (fun i j => y i * y i * p i j) y s
    (fun i j => mul_nonneg (mul_self_nonneg _) (hp i j)) hw1 hy
    (fun i j h0 => by simp [h0]) hs

end Jensen

/-! ### Decay for a general semigroup -/

section Decay

variable {n : Type} [Fintype n] [DecidableEq n]

/-- `σ^{-1/4}`, written as in `renyi2`. -/
private noncomputable def negQuarter (σ : Matrix n n ℂ) : Matrix n n ℂ :=
  cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) σ

private lemma negQuarter_isHermitian {σ : Matrix n n ℂ} (hσ : σ.PosDef) :
    (negQuarter σ).IsHermitian := cfc_isHermitian_poly hσ.isHermitian _

/-- `σ^{-1/4} √σ σ^{-1/4} = 1`. -/
private lemma negQuarter_sqrt_negQuarter {σ : Matrix n n ℂ} (hσ : σ.PosDef) :
    negQuarter σ * cfc Real.sqrt σ * negQuarter σ = 1 := by
  have hσh := hσ.isHermitian
  unfold negQuarter
  rw [cfc_mul_cfc_poly hσh, cfc_mul_cfc_poly hσh, ← cfc_one_eq_poly hσh]
  refine cfc_congr_eig_poly hσh fun i => ?_
  have hpos : 0 < hσh.eigenvalues i := hσ.eigenvalues_pos i
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
  norm_num

/-- `Tr((σ^{-1/4} X σ^{-1/4}) √σ) = Tr X`. -/
private lemma trace_negQuarter_conj_sqrt {σ : Matrix n n ℂ} (hσ : σ.PosDef) (X : Matrix n n ℂ) :
    ((negQuarter σ * X * negQuarter σ) * cfc Real.sqrt σ).trace = X.trace := by
  calc ((negQuarter σ * X * negQuarter σ) * cfc Real.sqrt σ).trace
      = (negQuarter σ * (X * negQuarter σ * cfc Real.sqrt σ)).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((X * negQuarter σ * cfc Real.sqrt σ) * negQuarter σ).trace := Matrix.trace_mul_comm _ _
    _ = (X * (negQuarter σ * cfc Real.sqrt σ * negQuarter σ)).trace := by
        simp only [Matrix.mul_assoc]
    _ = X.trace := by rw [negQuarter_sqrt_negQuarter hσ, Matrix.mul_one]

/-- The generator `L` and the form `E` are related by detailed balance at `σ`:
`E(Z) = -Re ⟨Z, σ^{-1/4} L(X) σ^{-1/4}⟩` for `Z = σ^{-1/4} X σ^{-1/4}`. -/
private def DetailedPair (σ : Matrix n n ℂ) (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (E : Matrix n n ℂ → ℝ) : Prop :=
  ∀ X : Matrix n n ℂ, E (negQuarter σ * X * negQuarter σ) =
    -Complex.re (hsInner (negQuarter σ * X * negQuarter σ) (negQuarter σ * L X * negQuarter σ))

private lemma DetailedPair.sum {ι : Type*} (s : Finset ι) {σ : Matrix n n ℂ}
    {L : ι → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {E : ι → Matrix n n ℂ → ℝ}
    (h : ∀ i ∈ s, DetailedPair σ (L i) (E i)) :
    DetailedPair σ (∑ i ∈ s, L i) (fun Y => ∑ i ∈ s, E i Y) := by
  intro X
  dsimp only
  rw [Finset.sum_congr rfl fun i hi => h i hi X, LinearMap.sum_apply, Finset.sum_neg_distrib]
  unfold hsInner
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]

private lemma DetailedPair.smul {σ : Matrix n n ℂ} {L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    {E : Matrix n n ℂ → ℝ} (h : DetailedPair σ L E) (c : ℝ) (X : Matrix n n ℂ) :
    E ((c : ℂ) • (negQuarter σ * X * negQuarter σ)) =
      c ^ 2 * E (negQuarter σ * X * negQuarter σ) := by
  have h1 := h ((c : ℂ) • X)
  have h2 := h X
  rw [map_smul] at h1
  simp only [Matrix.mul_smul, Matrix.smul_mul] at h1
  rw [h1, h2]
  unfold hsInner
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  ring

/-- The inequality `log ‖Z‖₂² ≤ C₂ E(Z) / ‖Z‖₂²` for `Z = σ^{-1/4} X σ^{-1/4}` and a state `X`. -/
private lemma log_hsNorm_sq_le {σ : Matrix n n ℂ} (hσ : σ.PosDef)
    {L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {E : Matrix n n ℂ → ℝ} (hE : DetailedPair σ L E)
    {C₂ : ℝ}
    (hLSI : ∀ Y : Matrix n n ℂ, Y.IsHermitian → hsNorm Y = 1 → relEnt (Y * Y) σ ≤ C₂ * E Y)
    {X : Matrix n n ℂ} (hX : IsState X) :
    0 < hsNorm (negQuarter σ * X * negQuarter σ) ^ 2 ∧
      Real.log (hsNorm (negQuarter σ * X * negQuarter σ) ^ 2) ≤
        C₂ * E (negQuarter σ * X * negQuarter σ) /
          hsNorm (negQuarter σ * X * negQuarter σ) ^ 2 := by
  obtain ⟨Z, hZ⟩ : ∃ Z : Matrix n n ℂ, Z = negQuarter σ * X * negQuarter σ := ⟨_, rfl⟩
  have hZtr : (Z * cfc Real.sqrt σ).trace = 1 := by
    rw [hZ, trace_negQuarter_conj_sqrt hσ, hX.2]
  have hZpsd : Z.PosSemidef := by
    have h := hX.1.mul_mul_conjTranspose_same (negQuarter σ)
    rwa [(negQuarter_isHermitian hσ).eq, ← hZ] at h
  have hN0 : hsNorm Z ≠ 0 := fun h0 => by
    rw [hsNorm_eq_zero_iff_mat.mp h0, Matrix.zero_mul, Matrix.trace_zero] at hZtr
    exact zero_ne_one hZtr
  have hNpos : 0 < hsNorm Z := lt_of_le_of_ne (hsNorm_nonneg_mat Z) (Ne.symm hN0)
  have hcpos : 0 < (hsNorm Z)⁻¹ := inv_pos.mpr hNpos
  have hYpsd : ((((hsNorm Z)⁻¹ : ℝ) : ℂ) • Z).PosSemidef := by
    refine hZpsd.smul ?_
    exact_mod_cast hcpos.le
  have hY1 : hsNorm ((((hsNorm Z)⁻¹ : ℝ) : ℂ) • Z) = 1 := by
    rw [hsNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcpos, inv_mul_cancel₀ hN0]
  have hjen := relEnt_sq_ge_neg_two_log hYpsd hY1 hσ
  have hlsi := hLSI _ hYpsd.isHermitian hY1
  have hEs := hE.smul (hsNorm Z)⁻¹ X
  rw [← hZ] at hEs ⊢
  rw [hEs] at hlsi
  rw [Matrix.smul_mul, Matrix.trace_smul, hZtr, smul_eq_mul, mul_one, Complex.ofReal_re,
    Real.log_inv] at hjen
  refine ⟨pow_pos hNpos 2, ?_⟩
  have hlog : Real.log (hsNorm Z ^ 2) = 2 * Real.log (hsNorm Z) := by
    rw [Real.log_pow]; norm_num
  have hrhs : C₂ * E Z / hsNorm Z ^ 2 = C₂ * ((hsNorm Z)⁻¹ ^ 2 * E Z) := by
    field_simp
  rw [hlog, hrhs]
  linarith

/-- Derivative of `t ↦ ‖σ^{-1/4} (e^{tL} ρ) σ^{-1/4}‖₂²`. -/
private lemma hasDerivAt_hsNorm_sq {σ : Matrix n n ℂ}
    {L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {E : Matrix n n ℂ → ℝ} (hE : DetailedPair σ L E)
    (ρ : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun r : ℝ =>
        hsNorm (negQuarter σ * expSuperOp L r ρ * negQuarter σ) ^ 2)
      (-2 * E (negQuarter σ * expSuperOp L t ρ * negQuarter σ)) t := by
  have hX := expSuperOp_hasDerivAt L t ρ
  have hZ : HasDerivAt (fun r : ℝ => negQuarter σ * expSuperOp L r ρ * negQuarter σ)
      (negQuarter σ * L (expSuperOp L t ρ) * negQuarter σ) t :=
    (hX.const_mul (negQuarter σ)).mul_const (negQuarter σ)
  let trRe : Matrix n n ℂ →L[ℝ] ℝ :=
    Complex.reCLM.comp ((LinearMap.toContinuousLinearMap
      (Matrix.traceLinearMap n ℂ ℂ)).restrictScalars ℝ)
  have hP := trRe.hasFDerivAt.comp_hasDerivAt t (hZ.star.mul hZ)
  have hfun : (fun r : ℝ => hsNorm (negQuarter σ * expSuperOp L r ρ * negQuarter σ) ^ 2) =
      fun r : ℝ => trRe (star (negQuarter σ * expSuperOp L r ρ * negQuarter σ) *
        (negQuarter σ * expSuperOp L r ρ * negQuarter σ)) := by
    funext r
    rw [hsNorm_sq]; rfl
  rw [hfun]
  refine hP.congr_deriv ?_
  rw [hE (expSuperOp L t ρ)]
  obtain ⟨Z, hZdef⟩ : ∃ Z : Matrix n n ℂ, Z =
    negQuarter σ * expSuperOp L t ρ * negQuarter σ := ⟨_, rfl⟩
  obtain ⟨Z', hZ'def⟩ : ∃ Z' : Matrix n n ℂ, Z' =
    negQuarter σ * L (expSuperOp L t ρ) * negQuarter σ := ⟨_, rfl⟩
  rw [← hZdef, ← hZ'def]
  change Complex.re (Z'ᴴ * Z + Zᴴ * Z').trace = -2 * -Complex.re (Zᴴ * Z').trace
  have hsym : Complex.re (Z'ᴴ * Z).trace = Complex.re (Zᴴ * Z').trace := by
    have h : (Zᴴ * Z')ᴴ = Z'ᴴ * Z := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [← h, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
  rw [Matrix.trace_add, Complex.add_re, hsym]
  ring

/-- **`L²` logarithmic Sobolev inequality to Rényi-2 decay**, for one semigroup `e^{tL}` on a
finite matrix algebra which keeps `ρ` a state. -/
private theorem renyi2_expSuperOp_decay {σ : Matrix n n ℂ} (hσ : σ.PosDef)
    {L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {E : Matrix n n ℂ → ℝ} (hE : DetailedPair σ L E)
    {C₂ : ℝ} (hC₂ : 0 < C₂)
    (hLSI : ∀ Y : Matrix n n ℂ, Y.IsHermitian → hsNorm Y = 1 → relEnt (Y * Y) σ ≤ C₂ * E Y)
    {ρ : Matrix n n ℂ} (hρ : ∀ r : ℝ, 0 ≤ r → IsState (expSuperOp L r ρ)) {t : ℝ} (ht : 0 ≤ t) :
    renyi2 (expSuperOp L t ρ) σ ≤ Real.exp (-2 * t / C₂) * renyi2 ρ σ := by
  let N : ℝ → ℝ := fun r => hsNorm (negQuarter σ * expSuperOp L r ρ * negQuarter σ) ^ 2
  let e : ℝ → ℝ := fun r => E (negQuarter σ * expSuperOp L r ρ * negQuarter σ)
  have hN : ∀ r, HasDerivAt N (-2 * e r) r := hasDerivAt_hsNorm_sq hE ρ
  have hpt : ∀ r, 0 ≤ r → 0 < N r ∧ Real.log (N r) ≤ C₂ * e r / N r := fun r hr =>
    log_hsNorm_sq_le hσ hE hLSI (hρ r hr)
  let G : ℝ → ℝ := fun r => Real.exp (2 / C₂ * r) * Real.log (N r)
  have hG : ∀ r, 0 ≤ r → HasDerivAt G
      (Real.exp (2 / C₂ * r) * (2 / C₂) * Real.log (N r) +
        Real.exp (2 / C₂ * r) * (-2 * e r / N r)) r := fun r hr => by
    have h1 : HasDerivAt (fun r : ℝ => Real.exp (2 / C₂ * r))
        (Real.exp (2 / C₂ * r) * (2 / C₂)) r := by
      simpa using ((hasDerivAt_id r).const_mul (2 / C₂)).exp
    exact h1.mul ((hN r).log (hpt r hr).1.ne')
  have hanti : AntitoneOn G (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun r hr => (hG r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hG r (interior_subset hr)).differentiableAt.differentiableWithinAt)
      (fun r hr => ?_)
    have hr0 : 0 ≤ r := interior_subset hr
    rw [(hG r hr0).deriv]
    obtain ⟨hNpos, hle⟩ := hpt r hr0
    have hrw : Real.exp (2 / C₂ * r) * (2 / C₂) * Real.log (N r) +
        Real.exp (2 / C₂ * r) * (-2 * e r / N r) =
        Real.exp (2 / C₂ * r) * (2 / C₂) * (Real.log (N r) - C₂ * e r / N r) := by
      field_simp
      ring
    rw [hrw]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have hfin := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have h0 : G 0 = renyi2 ρ σ := by
    dsimp only [G, N]
    rw [mul_zero, Real.exp_zero, one_mul, expSuperOp_zero]
    rfl
  have ht' : renyi2 (expSuperOp L t ρ) σ = Real.log (N t) := rfl
  rw [ht', ← h0]
  calc Real.log (N t) = Real.exp (-2 * t / C₂) * G t := by
        dsimp only [G]
        rw [← mul_assoc, ← Real.exp_add]
        have : -2 * t / C₂ + 2 / C₂ * t = 0 := by ring
        rw [this, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-2 * t / C₂) * G 0 :=
        mul_le_mul_of_nonneg_left hfin (Real.exp_pos _).le

end Decay

/-! ### Detailed balance and the annihilator form for one coupling -/

section Coupling

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Two-sided multiplication by `e^{rD}`, entry by entry in an eigenbasis of `D`. -/
private lemma fromEig_exp_mul {D : Matrix n n ℂ} (hD : D.IsHermitian) (r : ℝ) (M : Matrix n n ℂ) :
    fromEig hD (Matrix.of fun i j =>
      (Real.exp (r * (hD.eigenvalues i + hD.eigenvalues j)) : ℂ) * toEig hD M i j) =
      fromEig hD (Matrix.diagonal fun i => (Real.exp (r * hD.eigenvalues i) : ℂ)) * M *
        fromEig hD (Matrix.diagonal fun i => (Real.exp (r * hD.eigenvalues i) : ℂ)) := by
  rw [← fromEig_toEig hD (_ * M * _), toEig_mul, toEig_mul, toEig_fromEig]
  congr 1
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, mul_add, Real.exp_add]
  push_cast
  ring

private lemma fromEig_exp_mul_neg {D : Matrix n n ℂ} (hD : D.IsHermitian) (r : ℝ) :
    fromEig hD (Matrix.diagonal fun i => (Real.exp (-r * hD.eigenvalues i) : ℂ)) *
      fromEig hD (Matrix.diagonal fun i => (Real.exp (r * hD.eigenvalues i) : ℂ)) = 1 := by
  rw [← fromEig_toEig hD (_ * _), toEig_mul, toEig_fromEig, toEig_fromEig,
    Matrix.diagonal_mul_diagonal]
  have h1 : (fun i => (Real.exp (-r * hD.eigenvalues i) : ℂ) *
      (Real.exp (r * hD.eigenvalues i) : ℂ)) = fun _ => 1 := by
    funext i
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    simp
  rw [h1, Matrix.diagonal_one]
  unfold fromEig
  dsimp only
  rw [Matrix.mul_one, unitary_mul_star]

private lemma fromEig_exp_neg_mul {D : Matrix n n ℂ} (hD : D.IsHermitian) (r : ℝ) :
    fromEig hD (Matrix.diagonal fun i => (Real.exp (r * hD.eigenvalues i) : ℂ)) *
      fromEig hD (Matrix.diagonal fun i => (Real.exp (-r * hD.eigenvalues i) : ℂ)) = 1 := by
  have h := fromEig_exp_mul_neg hD (-r)
  rwa [neg_neg] at h

/-- `σ^{-1/4}` is a positive multiple of `e^{D/4}` for `σ = e^{-D} / Tr e^{-D}`. -/
private lemma negQuarter_gibbsState [Nonempty n] {D : Matrix n n ℂ} (hD : D.IsHermitian) :
    ∃ z : ℝ, negQuarter (gibbsState D) = (z : ℂ) •
      fromEig hD (Matrix.diagonal fun i => (Real.exp (1 / 4 * hD.eigenvalues i) : ℂ)) := by
  obtain ⟨Z, hZpos, _, hσ⟩ := gibbsState_eq_cfc hD
  have hcont : ContinuousOn (fun t : ℝ => t ^ (-1 / 4 : ℝ))
      (Set.range fun i : n => Z⁻¹ * Real.exp (-hD.eigenvalues i)) :=
    (Set.finite_range _).continuousOn _
  refine ⟨Z⁻¹ ^ (-1 / 4 : ℝ), ?_⟩
  unfold negQuarter
  rw [cfc_gibbsState_eq_fromEig hD Z hσ _ hcont]
  unfold fromEig
  dsimp only
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
    rw [Real.mul_rpow (inv_nonneg.mpr hZpos.le) (Real.exp_pos _).le, ← Real.exp_mul,
      Complex.ofReal_mul]
    congr 3
    ring
  · simp [hij]

/-- `𝒜_u = -Γ^{-1} ℒ_{u,*} Γ` with `Γ(Y) = σ^{1/4} Y σ^{1/4}`, stated on `Y = Γ^{-1}(X)`. -/
private lemma negQuarter_conj_ckgLStarCoupling [Nonempty n] {D : Matrix n n ℂ}
    (hD : D.IsHermitian) (u X : Matrix n n ℂ) :
    negQuarter (gibbsState D) * ckgLStarCoupling D u X * negQuarter (gibbsState D) =
      -parentOp hD ckgFilterConst u
        (negQuarter (gibbsState D) * X * negQuarter (gibbsState D)) := by
  obtain ⟨z, hz⟩ := negQuarter_gibbsState hD
  obtain ⟨P, hP⟩ : ∃ P : Matrix n n ℂ, P =
    fromEig hD (Matrix.diagonal fun i => (Real.exp (-(1 / 4) * hD.eigenvalues i) : ℂ)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix n n ℂ, Q =
    fromEig hD (Matrix.diagonal fun i => (Real.exp (1 / 4 * hD.eigenvalues i) : ℂ)) := ⟨_, rfl⟩
  have hPQ : P * Q = 1 := by rw [hP, hQ]; exact fromEig_exp_mul_neg hD _
  have hQP : Q * P = 1 := by rw [hP, hQ]; exact fromEig_exp_neg_mul hD _
  have hparent : ∀ Y : Matrix n n ℂ, parentOp hD ckgFilterConst u Y =
      -(Q * ckgLStarCoupling D u (P * Y * P) * Q) := fun Y => by
    have hin : fromEig hD (Matrix.of fun k l =>
        (Real.exp (-(hD.eigenvalues k + hD.eigenvalues l) / 4) : ℂ) * toEig hD Y k l) =
        P * Y * P := by
      rw [hP, ← fromEig_exp_mul]
      congr 1
      ext i j
      simp only [Matrix.of_apply]
      congr 3
      ring
    unfold parentOp
    dsimp only
    rw [hin, ← ckgLStarCoupling_eq_schrodingerOp hD, hQ, ← fromEig_exp_mul]
    have hneg : (Matrix.of fun i j =>
        -((Real.exp ((hD.eigenvalues i + hD.eigenvalues j) / 4) : ℂ) *
          toEig hD (ckgLStarCoupling D u (P * Y * P)) i j)) =
        -(Matrix.of fun i j =>
          (Real.exp (1 / 4 * (hD.eigenvalues i + hD.eigenvalues j)) : ℂ) *
            toEig hD (ckgLStarCoupling D u (P * Y * P)) i j) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.neg_apply]
      congr 4
      ring
    rw [hneg]
    unfold fromEig
    simp only [Matrix.mul_neg, Matrix.neg_mul]
  rw [hz, ← hQ, hparent]
  have hback : P * ((z : ℂ) • Q * X * (z : ℂ) • Q) * P = ((z : ℂ) * (z : ℂ)) • X := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    calc P * (Q * X * Q) * P = (P * Q) * X * (Q * P) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [hPQ, hQP, Matrix.one_mul, Matrix.mul_one]
  rw [hback, map_smul, neg_neg]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

private lemma integrable_sech :
    MeasureTheory.Integrable (fun v : ℝ => (Real.cosh (2 * Real.pi * v))⁻¹) := by
  refine (sech_exp_integrable 0).re.congr (Filter.Eventually.of_forall fun v => ?_)
  simp [-Complex.ofReal_inv, -Complex.ofReal_cosh]

/-- `∫ sech(2π v) e^{i v a} dv = (1/2) sech(a/4)` from the cosine form of the transform. -/
private lemma sech_fourier (FA : HyperbolicFourierFacts) (a : ℝ) :
    (∫ v : ℝ, (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) *
      Complex.exp (Complex.I * (v : ℂ) * (a : ℂ))) = (ckgSechHalf a : ℂ) := by
  have hint := sech_exp_integrable a
  have hpt : ∀ v : ℝ, (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) *
      Complex.exp (Complex.I * (v : ℂ) * (a : ℂ)) =
      (((Real.cosh (2 * Real.pi * v))⁻¹ * Real.cos (a * v) : ℝ) : ℂ) +
      (((Real.cosh (2 * Real.pi * v))⁻¹ * Real.sin (a * v) : ℝ) : ℂ) * Complex.I := fun v => by
    rw [show Complex.I * (v : ℂ) * (a : ℂ) = ((a * v : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.ofReal_mul]; ring
  have hcos : ∫ v : ℝ, (Real.cosh (2 * Real.pi * v))⁻¹ * Real.cos (a * v) = ckgSechHalf a := by
    have h := FA.sech_fourier_integral a
    unfold ckgSechHalf
    rw [mul_inv]; linarith
  have hsin : ∫ v : ℝ, (Real.cosh (2 * Real.pi * v))⁻¹ * Real.sin (a * v) = 0 := by
    have hneg := MeasureTheory.integral_neg_eq_self
      (fun v : ℝ => (Real.cosh (2 * Real.pi * v))⁻¹ * Real.sin (a * v)) MeasureTheory.volume
    have hodd : (fun v : ℝ => (Real.cosh (2 * Real.pi * (-v)))⁻¹ * Real.sin (a * (-v))) =
        fun v => -((Real.cosh (2 * Real.pi * v))⁻¹ * Real.sin (a * v)) := by
      funext v; rw [mul_neg, mul_neg, Real.cosh_neg, Real.sin_neg, mul_neg]
    rw [hodd, MeasureTheory.integral_neg] at hneg; linarith
  apply Complex.ext
  · have h := integral_re hint
    rw [Complex.ofReal_re, ← hcos]
    refine h.symm.trans (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_))
    dsimp only
    rw [hpt v]
    simp [-Complex.ofReal_mul]
  · have h := integral_im hint
    rw [Complex.ofReal_im, ← hsin]
    refine h.symm.trans (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_))
    dsimp only
    rw [hpt v]
    simp [-Complex.ofReal_mul]

private lemma ckgBCoupling_eq_annihOp {D : Matrix n n ℂ} (hD : D.IsHermitian) (u : Matrix n n ℂ)
    (v z : ℝ) (Y : Matrix n n ℂ) :
    ckgBCoupling D u v z Y = annihOp hD ckgFilterConst u v z Y := by
  have hJ : adFunc D (fun k => ckgFilter ckgFilterConst k z) u = jumpOp hD ckgFilterConst u z := by
    unfold adFunc jumpOp fromEig toEig; simp only [hD, ↓reduceDIte]
  unfold ckgBCoupling annihOp
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [hJ, alphaConj_eq_alphaOp hD, alphaConj_eq_alphaOp hD]

private lemma matExp_cont : Continuous (matExp : Matrix n n ℂ → Matrix n n ℂ) := by
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ (Matrix n n ℂ)
  exact NormedSpace.exp_continuous

omit [DecidableEq n] in
private lemma continuous_hsNorm_sq :
    Continuous (fun M : Matrix n n ℂ => hsNorm M ^ 2) := by
  have heq : (fun M : Matrix n n ℂ => hsNorm M ^ 2) = fun M => ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
    funext M; exact hsNorm_sq_eq_sum_mat M
  rw [heq]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((continuous_apply_apply i j).norm).pow 2

private lemma continuous_alphaConj_filter {D : Matrix n n ℂ} (hD : D.IsHermitian)
    (u : Matrix n n ℂ) (r : ℂ) :
    Continuous (fun p : ℝ × ℝ => alphaConj D (Complex.I * (p.1 : ℂ) + r)
      (adFunc D (fun k => ckgFilter ckgFilterConst k p.2) u)) := by
  have hJ : Continuous (fun p : ℝ × ℝ => adFunc D (fun k => ckgFilter ckgFilterConst k p.2) u) := by
    unfold adFunc
    simp only [hD, ↓reduceDIte]
    have hM : Continuous (fun p : ℝ × ℝ => Matrix.of fun i j : n =>
        (ckgFilter ckgFilterConst (hD.eigenvalues i - hD.eigenvalues j) p.2 : ℂ) *
          ((hD.eigenvectorUnitary : Matrix n n ℂ)ᴴ * u *
            (hD.eigenvectorUnitary : Matrix n n ℂ)) i j) := by
      refine continuous_matrix fun i j => ?_
      unfold ckgFilter
      fun_prop
    exact (continuous_const.mul hM).mul continuous_const
  have hw : Continuous (fun p : ℝ × ℝ => Complex.I * (p.1 : ℂ) + r) := by fun_prop
  unfold alphaConj
  exact ((matExp_cont.comp (hw.smul continuous_const)).mul hJ).mul
    (matExp_cont.comp (hw.neg.smul continuous_const))

private lemma continuous_ckgBCoupling {D : Matrix n n ℂ} (hD : D.IsHermitian)
    (u Y : Matrix n n ℂ) : Continuous (fun p : ℝ × ℝ => ckgBCoupling D u p.1 p.2 Y) := by
  have h0 := continuous_alphaConj_filter hD u 0
  simp only [add_zero] at h0
  exact (h0.mul continuous_const).sub
    (continuous_const.mul (continuous_alphaConj_filter hD u (1 / 2)))

private lemma hsNorm_ckgBCoupling_le {D : Matrix n n ℂ} (hD : D.IsHermitian)
    (u Y : Matrix n n ℂ) (v z : ℝ) :
    hsNorm (ckgBCoupling D u v z Y) ≤
      ckgFilterConst * opNorm u * hsNorm Y * (1 + Real.exp (z / 2 + 1 / 4)) := by
  have hL := opNorm_alphaConj_ckgFilter_le hD u v z
  have hR : opNorm (alphaConj D (Complex.I * (v : ℂ) + (1 / 2 : ℂ))
      (adFunc D (fun k => ckgFilter ckgFilterConst k z) u)) ≤
      Real.exp (z / 2 + 1 / 4) * (ckgFilterConst * opNorm u) := by
    rw [alphaConj_half_adFunc_ckgFilter_eq hD u v z, opNorm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (opNorm_alphaConj_ckgFilter_le hD u v (z + 1))
      (Real.exp_pos _).le
  have hY := hsNorm_nonneg_mat Y
  calc hsNorm (ckgBCoupling D u v z Y)
      ≤ _ := hsNorm_sub_le _ _
    _ ≤ ckgFilterConst * opNorm u * hsNorm Y +
        Real.exp (z / 2 + 1 / 4) * (ckgFilterConst * opNorm u) * hsNorm Y :=
        add_le_add
          ((hsNorm_mul_left_le _ _).trans (mul_le_mul_of_nonneg_right hL hY))
          ((hsNorm_mul_right_le _ _).trans (mul_le_mul_of_nonneg_right hR hY))
    _ = _ := by ring

private lemma integrable_gamma_weight :
    MeasureTheory.Integrable (fun z : ℝ => ckgGamma z * (1 + Real.exp (z + 1 / 2))) := by
  have heq : (fun z : ℝ => ckgGamma z * (1 + Real.exp (z + 1 / 2))) = fun z : ℝ =>
      Real.exp (-(1 / 2 : ℝ) * (z - (-1)) ^ 2) + Real.exp (-(1 / 2 : ℝ) * z ^ 2) := by
    funext z
    unfold ckgGamma
    rw [mul_add, mul_one, ← Real.exp_add]
    congr 2 <;> ring
  rw [heq]
  have h := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  exact (h.comp_sub_right (-1)).add h

private lemma ckgMuDensity_nonneg (p : ℝ × ℝ) : 0 ≤ ckgMuDensity p :=
  mul_nonneg (ckgGamma_pos _).le (inv_nonneg.mpr (Real.cosh_pos _).le)

/-- Integrability of the annihilator form for one coupling. -/
private lemma integrable_ckgBCoupling {D : Matrix n n ℂ} (hD : D.IsHermitian)
    (u Y : Matrix n n ℂ) :
    MeasureTheory.Integrable (fun p : ℝ × ℝ =>
      ckgMuDensity p * hsNorm (ckgBCoupling D u p.1 p.2 Y) ^ 2) := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ckgFilterConst * opNorm u * hsNorm Y := ⟨_, rfl⟩
  have hdom : MeasureTheory.Integrable (fun p : ℝ × ℝ => 2 * K ^ 2 *
      ((Real.cosh (2 * Real.pi * p.1))⁻¹ * (ckgGamma p.2 * (1 + Real.exp (p.2 + 1 / 2))))) :=
    (integrable_sech.mul_prod integrable_gamma_weight).const_mul _
  have hmu : Continuous ckgMuDensity := by
    unfold ckgMuDensity ckgGamma
    exact (by fun_prop : Continuous fun p : ℝ × ℝ => Real.exp (-(p.2 + 1) ^ 2 / 2)).mul
      ((by fun_prop : Continuous fun p : ℝ × ℝ => Real.cosh (2 * Real.pi * p.1)).inv₀
        fun p => (Real.cosh_pos _).ne')
  refine hdom.mono'
    (hmu.mul (continuous_hsNorm_sq.comp (continuous_ckgBCoupling hD u Y))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ckgMuDensity_nonneg p) (sq_nonneg _))]
  have h1 := hsNorm_ckgBCoupling_le hD u Y p.1 p.2
  rw [← hK] at h1
  have h2 := pow_le_pow_left₀ (hsNorm_nonneg_mat _) h1 2
  have hexp : Real.exp (p.2 / 2 + 1 / 4) ^ 2 = Real.exp (p.2 + 1 / 2) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h3 : (K * (1 + Real.exp (p.2 / 2 + 1 / 4))) ^ 2 ≤
      2 * K ^ 2 * (1 + Real.exp (p.2 + 1 / 2)) := by
    rw [← hexp]
    nlinarith [mul_nonneg (sq_nonneg K) (sq_nonneg (1 - Real.exp (p.2 / 2 + 1 / 4)))]
  calc ckgMuDensity p * hsNorm (ckgBCoupling D u p.1 p.2 Y) ^ 2
      ≤ ckgMuDensity p * (2 * K ^ 2 * (1 + Real.exp (p.2 + 1 / 2))) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (ckgMuDensity_nonneg p)
    _ = _ := by unfold ckgMuDensity; ring

/-- `Re ⟨Y, 𝒜_u Y⟩ = ∫ ‖B_u(v, z) Y‖₂² dμ(v, z)` for one Hermitian coupling `u`. -/
private lemma parentOp_quad_eq (FA : HyperbolicFourierFacts) {D u : Matrix n n ℂ}
    (hD : D.IsHermitian) (hu : u.IsHermitian) (Y : Matrix n n ℂ) :
    ∫ p : ℝ × ℝ, ckgMuDensity p * hsNorm (ckgBCoupling D u p.1 p.2 Y) ^ 2 =
      Complex.re (hsInner Y (parentOp hD ckgFilterConst u Y)) := by
  have h1 := parentOp_inner_eq_annih_integrated hD hu ckgFilterConst Y (sech_fourier FA)
  change _ = (Yᴴ * parentOp hD ckgFilterConst u Y).trace.re
  rw [← h1]
  refine (MeasureTheory.integral_prod (μ := MeasureTheory.volume) (ν := MeasureTheory.volume) _
    (integrable_ckgBCoupling hD u Y)).trans ?_
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [ckgBCoupling_eq_annihOp hD, hsNorm_sq]
  unfold ckgMuDensity matHsNormSq
  ring

/-- Detailed balance of `ℒ_{u,*}` with the annihilator form, for one Hermitian coupling `u`. -/
private lemma ckgCoupling_detailedPair (FA : HyperbolicFourierFacts) [Nonempty n]
    {D u : Matrix n n ℂ} (hD : D.IsHermitian) (hu : u.IsHermitian) :
    DetailedPair (gibbsState D) (ckgLStarCoupling D u)
      (fun Y => ∫ p : ℝ × ℝ, ckgMuDensity p * hsNorm (ckgBCoupling D u p.1 p.2 Y) ^ 2) := by
  intro X
  dsimp only
  rw [parentOp_quad_eq FA hD hu, negQuarter_conj_ckgLStarCoupling hD]
  unfold hsInner
  rw [Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re, neg_neg]

end Coupling

/-! ### The two theorems -/

section Main

private lemma embedCopy_herm {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m) {A : Op d q Λ}
    (hA : A.IsHermitian) : (embedCopy c A).IsHermitian := by
  ext a b
  simp only [embedCopy, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : ∀ c' : Fin m, c' ≠ c → a c' = b c'
  · rw [ite_eq_left h, ite_eq_left fun c' hc' => (h c' hc').symm]
    exact hA.apply (a c) (b c)
  · rw [ite_eq_right h, ite_eq_right fun h' => h fun c' hc' => (h' c' hc').symm, star_zero]

private lemma tensorHam_herm {m d q : ℕ} {Λ : Finset (Site d)} {D : Op d q Λ}
    (hD : D.IsHermitian) : (tensorHam (m := m) D).IsHermitian := by
  unfold tensorHam Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun c _ => (embedCopy_herm c hD).eq

/-- `[CDL Lemma 2.1, (2.10)–(2.12)]` for one copy. -/
theorem cdl_lem_2_1_single_proved {d q : ℕ} (FA : HyperbolicFourierFacts)
    (hpres : ∀ (Λ : Finset (Site d)) (D : Op d q Λ), D.IsHermitian →
      ∀ (ρ : Op d q Λ), IsState ρ → ∀ (t : ℝ), 0 ≤ t → IsState (evolveState D t ρ)) :
    ∀ (Λ : Finset (Site d)) (D : Op d q Λ) (C₂ : ℝ),
    D.IsHermitian → 0 < C₂ →
    (∀ Y : Op d q Λ, Y.IsHermitian → hsNorm Y = 1 →
      relEnt (Y * Y) (gibbsState D) ≤ C₂ * ckgDirichlet D Y) →
    ∀ (ρ : Op d q Λ), IsState ρ → ∀ (t : ℝ), 0 ≤ t →
      renyi2 (evolveState D t ρ) (gibbsState D) ≤
        Real.exp (-2 * t / C₂) * renyi2 ρ (gibbsState D) := by
  intro Λ D C₂ hD hC₂ hLSI ρ hρ t ht
  have : Nonempty (Config d q Λ) := ⟨fun _ => ⟨0, by positivity⟩⟩
  have hpair : DetailedPair (gibbsState D) (ckgLStar D) (ckgDirichlet D) :=
    DetailedPair.sum _ fun x _ => DetailedPair.sum _ fun u _ =>
      ckgCoupling_detailedPair FA hD (onSitePauli_isHermitian x.2 u)
  exact renyi2_expSuperOp_decay (gibbsState_posDef hD) hpair hC₂ hLSI
    (fun r hr => hpres Λ D hD ρ hρ r hr) ht

/-- `[CDL Lemma 2.1, (2.10)–(2.12)]` for `m ≥ 1` independent copies. -/
theorem cdl_lem_2_1_tensor_proved {d q : ℕ} (FA : HyperbolicFourierFacts)
    (hpres : ∀ (m : ℕ), 1 ≤ m →
      ∀ (Λ : Finset (Site d)) (D : Op d q Λ), D.IsHermitian →
        ∀ (ρ : TensorOp m d q Λ), IsState ρ → ∀ (t : ℝ), 0 ≤ t →
          IsState (tensorEvolveState (m := m) D t ρ)) :
    ∀ (m : ℕ), 1 ≤ m → ∀ (Λ : Finset (Site d)) (D : Op d q Λ) (C₂ : ℝ),
    D.IsHermitian → 0 < C₂ →
    (∀ Y : TensorOp m d q Λ, Y.IsHermitian → hsNorm Y = 1 →
      relEnt (Y * Y) (gibbsState (tensorHam (m := m) D)) ≤
        C₂ * tensorDirichlet (m := m) D Y) →
    ∀ (ρ : TensorOp m d q Λ), IsState ρ → ∀ (t : ℝ), 0 ≤ t →
      renyi2 (tensorEvolveState (m := m) D t ρ) (gibbsState (tensorHam (m := m) D)) ≤
        Real.exp (-2 * t / C₂) * renyi2 ρ (gibbsState (tensorHam (m := m) D)) := by
  intro m hm Λ D C₂ hD hC₂ hLSI ρ hρ t ht
  have : Nonempty (TensorConfig m d q Λ) := ⟨fun _ _ => ⟨0, by positivity⟩⟩
  have hDm : (tensorHam (m := m) D).IsHermitian := tensorHam_herm hD
  have hpair : DetailedPair (gibbsState (tensorHam (m := m) D)) (tensorLStar (m := m) D)
      (tensorDirichlet (m := m) D) :=
    DetailedPair.sum _ fun c _ => DetailedPair.sum _ fun x _ => DetailedPair.sum _ fun u _ =>
      ckgCoupling_detailedPair FA hDm (embedCopy_herm c (onSitePauli_isHermitian x.2 u))
  exact renyi2_expSuperOp_decay (gibbsState_posDef hDm) hpair hC₂ hLSI
    (fun r hr => hpres m hm Λ D hD ρ hρ r hr) ht

end Main

end QuantumThermalization
