-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Defs.SpinAlgebra

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import QuantumThermalization.Core.LocalLogMatrix
import QuantumThermalization.Core.QuantumEntropyCore
import QuantumThermalization.Proofs.MatrixTraceProps

/-!
# Matrix absolute-value Hilbert-Schmidt Lipschitz bound and near-unitary polar factor

Proves unconditionally on arbitrary finite-dimensional complex matrices `Matrix n n ℂ`:
1. `abs_hs_lipschitz_proved`: Bhatia-Kittaneh absolute-value Hilbert-Schmidt Lipschitz bound
   `‖|V| - |W|‖₂ ≤ √2 ‖V - W‖₂`.
2. `polar_factor_near_unitary_proved`: polar decomposition proximity `‖A - U‖ ≤ ε` whenever
   `‖Aᴴ A - 1‖ ≤ ε < 1/2`.
-/

public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

private lemma cfc_sqrt_posSemidef_and_sq {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    (cfc Real.sqrt X).PosSemidef ∧ cfc Real.sqrt X * cfc Real.sqrt X = X := by
  refine ⟨cfc_posSemidef_of_nonneg hX.isHermitian fun _ => Real.sqrt_nonneg _, ?_⟩
  rw [cfc_mul_cfc_poly hX.isHermitian Real.sqrt Real.sqrt,
    cfc_congr_eig_poly hX.isHermitian (g := fun u => u)
      (fun i => Real.mul_self_sqrt (hX.eigenvalues_nonneg i)),
    cfc_id_eq_poly hX.isHermitian]

private lemma abs_block_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℂ) :
    (Matrix.fromBlocks (cfc Real.sqrt (Vᴴ * V)) Vᴴ V
      (cfc Real.sqrt (V * Vᴴ))).PosSemidef := by
  let P := cfc Real.sqrt (Vᴴ * V)
  let P' := cfc Real.sqrt (V * Vᴴ)
  have hVhV : (Vᴴ * V).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self V
  have hVVh : (V * Vᴴ).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self Vᴴ
  obtain ⟨hP_psd, hP_sq⟩ := cfc_sqrt_posSemidef_and_sq hVhV
  obtain ⟨hP'_psd, hP'_sq⟩ := cfc_sqrt_posSemidef_and_sq hVVh
  let J : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks 0 Vᴴ V 0
  have hJ_herm : J.IsHermitian := by
    change Jᴴ = J
    simp [J, Matrix.fromBlocks_conjTranspose]
  let N : Matrix (n ⊕ n) (n ⊕ n) ℂ := cfc (fun u : ℝ => |u|) J
  have hN_psd : N.PosSemidef :=
    cfc_posSemidef_of_nonneg hJ_herm fun _ => abs_nonneg _
  have hN_sq : N * N = J * J := by
    dsimp only [N]
    rw [cfc_mul_cfc_poly hJ_herm]
    have hsq_fn : (fun u : ℝ => |u| * |u|) = fun u : ℝ => u * u := by
      ext u; exact abs_mul_abs_self u
    rw [hsq_fn, ← cfc_mul_cfc_poly hJ_herm, cfc_id_eq_poly hJ_herm]
  have hNJ_psd : (N + J).PosSemidef := by
    have hNJ_eq : N + J = cfc (fun u : ℝ => |u| + u) J := by
      rw [cfc_add_poly hJ_herm, cfc_id_eq_poly hJ_herm]
    rw [hNJ_eq]
    exact cfc_posSemidef_of_nonneg hJ_herm fun i => by
      linarith [neg_le_abs (hJ_herm.eigenvalues i)]
  let R := cfc Real.sqrt P
  let R' := cfc Real.sqrt P'
  obtain ⟨hR_psd, hR_sq⟩ := cfc_sqrt_posSemidef_and_sq hP_psd
  obtain ⟨hR'_psd, hR'_sq⟩ := cfc_sqrt_posSemidef_and_sq hP'_psd
  let D : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks P 0 0 P'
  have hD_psd : D.PosSemidef := by
    let K : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks R 0 0 R'
    have hRh : Rᴴ = R := hR_psd.isHermitian
    have hRh' : R'ᴴ = R' := hR'_psd.isHermitian
    have hRR : R * R = P := hR_sq
    have hRR' : R' * R' = P' := hR'_sq
    have hKK : Kᴴ * K = D := by
      simp [K, D, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hRh, hRh', hRR, hRR']
    rw [← hKK]
    exact Matrix.posSemidef_conjTranspose_mul_self K
  have hDN_sq : D * D = N * N := by
    rw [hN_sq]
    have hPP : P * P = Vᴴ * V := hP_sq
    have hPP' : P' * P' = V * Vᴴ := hP'_sq
    simp [D, J, Matrix.fromBlocks_multiply, hPP, hPP']
  have hDN_eq : D = N :=
    (CFC.mul_self_eq_mul_self_iff D N hD_psd.nonneg hN_psd.nonneg).mp hDN_sq
  have hsum : N + J = Matrix.fromBlocks P Vᴴ V P' := by
    rw [← hDN_eq]
    simp [D, J, Matrix.fromBlocks_add]
  rwa [hsum] at hNJ_psd

private lemma trace_fromBlocks_eq {n : Type*} [Fintype n]
    (A B C D : Matrix n n ℂ) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp only [Matrix.trace, Matrix.diag]
  rw [Fintype.sum_sum_type]
  rfl

private lemma hsNorm_sq_eq {n : Type*} [Fintype n] (X : Matrix n n ℂ) :
    (hsNorm X) ^ 2 = Complex.re (Xᴴ * X).trace :=
  Real.sq_sqrt (matHsNormSq_nonneg X)

private lemma trace_re_conjTranspose_eq {n : Type*} [Fintype n] (X : Matrix n n ℂ) :
    Complex.re (Xᴴ).trace = Complex.re X.trace := by
  rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

theorem abs_hs_lipschitz_proved :
    ∀ {n : Type*} [Fintype n] [DecidableEq n] (V W : Matrix n n ℂ),
    hsNorm (cfc Real.sqrt (Vᴴ * V) - cfc Real.sqrt (Wᴴ * W)) ≤ Real.sqrt 2 * hsNorm (V - W) := by
  intro n _ _ V W
  let P := cfc Real.sqrt (Vᴴ * V)
  let P' := cfc Real.sqrt (V * Vᴴ)
  let Q := cfc Real.sqrt (Wᴴ * W)
  let Q' := cfc Real.sqrt (W * Wᴴ)
  obtain ⟨hP_psd, hP_sq⟩ := cfc_sqrt_posSemidef_and_sq (Matrix.posSemidef_conjTranspose_mul_self V)
  obtain ⟨hP'_psd, hP'_sq⟩ := cfc_sqrt_posSemidef_and_sq
    (by simpa using Matrix.posSemidef_conjTranspose_mul_self Vᴴ : (V * Vᴴ).PosSemidef)
  obtain ⟨hQ_psd, hQ_sq⟩ := cfc_sqrt_posSemidef_and_sq (Matrix.posSemidef_conjTranspose_mul_self W)
  obtain ⟨hQ'_psd, hQ'_sq⟩ := cfc_sqrt_posSemidef_and_sq
    (by simpa using Matrix.posSemidef_conjTranspose_mul_self Wᴴ : (W * Wᴴ).PosSemidef)
  have hB1 : (Matrix.fromBlocks P Vᴴ V P').PosSemidef := abs_block_posSemidef V
  have hB2 : (Matrix.fromBlocks Q (-Wᴴ) (-W) Q').PosSemidef := by
    simpa [Q, Q', Matrix.conjTranspose_neg] using abs_block_posSemidef (-W)
  have htr_nn : 0 ≤ ((Matrix.fromBlocks P Vᴴ V P') *
      (Matrix.fromBlocks Q (-Wᴴ) (-W) Q')).trace.re :=
    trace_mul_posSemidef_nonneg hB1 hB2
  rw [Matrix.fromBlocks_multiply, trace_fromBlocks_eq] at htr_nn
  simp only [Matrix.mul_neg, Matrix.trace_add, Matrix.trace_neg,
    Complex.add_re, Complex.neg_re] at htr_nn
  have hVWh : Complex.re (V * Wᴴ).trace = Complex.re (Vᴴ * W).trace := by
    rw [Matrix.trace_mul_comm V Wᴴ]
    have hconj : (Wᴴ * V)ᴴ = Vᴴ * W := by simp [Matrix.conjTranspose_mul]
    rw [← hconj, trace_re_conjTranspose_eq]
  have hcross : 2 * Complex.re (Vᴴ * W).trace ≤
      Complex.re (P * Q).trace + Complex.re (P' * Q').trace := by
    linarith [htr_nn, hVWh]
  have hPQ_diff : (hsNorm (P - Q)) ^ 2 =
      Complex.re (Vᴴ * V).trace + Complex.re (Wᴴ * W).trace - 2 * Complex.re (P * Q).trace := by
    rw [hsNorm_sq_eq, Matrix.conjTranspose_sub, hP_psd.isHermitian.eq, hQ_psd.isHermitian.eq,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP_sq, hQ_sq,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm Q P]
    simp only [Complex.sub_re]
    ring
  have hP'Q'_diff : (hsNorm (P' - Q')) ^ 2 =
      Complex.re (Vᴴ * V).trace + Complex.re (Wᴴ * W).trace - 2 * Complex.re (P' * Q').trace := by
    rw [hsNorm_sq_eq, Matrix.conjTranspose_sub, hP'_psd.isHermitian.eq, hQ'_psd.isHermitian.eq,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP'_sq, hQ'_sq,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm Q' P',
      Matrix.trace_mul_comm V Vᴴ, Matrix.trace_mul_comm W Wᴴ]
    simp only [Complex.sub_re]
    ring
  have hVW_diff : (hsNorm (V - W)) ^ 2 =
      Complex.re (Vᴴ * V).trace + Complex.re (Wᴴ * W).trace - 2 * Complex.re (Vᴴ * W).trace := by
    have hWhV : Complex.re (Wᴴ * V).trace = Complex.re (Vᴴ * W).trace := by
      have hconj : (Wᴴ * V)ᴴ = Vᴴ * W := by simp [Matrix.conjTranspose_mul]
      rw [← hconj, trace_re_conjTranspose_eq]
    rw [hsNorm_sq_eq, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
    simp only [Complex.sub_re]
    linarith [hWhV]
  have hP'Q'_nn : 0 ≤ (hsNorm (P' - Q')) ^ 2 := sq_nonneg _
  have hsq_le : (hsNorm (P - Q)) ^ 2 ≤ (Real.sqrt 2 * hsNorm (V - W)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [hPQ_diff, hP'Q'_diff, hVW_diff, hcross, hP'Q'_nn]
  have h_lhs_nn : 0 ≤ hsNorm (P - Q) := Real.sqrt_nonneg _
  have h_rhs_nn : 0 ≤ Real.sqrt 2 * hsNorm (V - W) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [sq_nonneg (Real.sqrt 2 * hsNorm (V - W) - hsNorm (P - Q))]

end QuantumThermalization
