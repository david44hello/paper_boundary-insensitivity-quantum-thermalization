-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import QuantumThermalization.Core.LogReplacementCore

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Finite-Dimensional Quantum Matrix Entropy Core (§5, §7.1, §7.3)

Unconditional pure-Mathlib matrix inequalities for arbitrary finite-dimensional complex
matrices `Matrix n n ℂ` (`[Fintype n] [DecidableEq n]`):
- Hilbert–Schmidt Cauchy–Schwarz (`Re Tr(Xᴴ Y) ≤ √(Tr(Xᴴ X)) * √(Tr(Yᴴ Y))`)
- Trace positivity for products of positive semidefinite matrices (`0 ≤ Re Tr(A * B)`)
- Hermitian trace-square inequality `Re Tr(A B A B) ≤ Re Tr(A² B²)`
- Order-to-Rényi-2 bound (`ν ≤ b • τ → ‖τ^{-1/4} ν τ^{-1/4}‖₂² ≤ b * Tr ν`) (§7.3)
- Effect Cauchy–Schwarz bound (`(Tr(E ω))² ≤ ‖τ^{-1/4} ω τ^{-1/4}‖₂² * Tr(E τ)`) (§7.3)
- Rényi-2 trace-norm bound (`‖ρ - σ‖₁² ≤ ‖σ^{-1/4} ρ σ^{-1/4}‖₂² - 1`) (§7.1)
- Matrix Rényi-2 Jensen inequality (`-2 log Tr(Y σ^{1/2}) ≤ D_rel(Y² ‖ σ)`) (§7.1)
- Matrix logarithm replacement (`‖(log p - log t) √p‖₂² ≤ (2+L)² ‖p - t‖₁ + L² e^{-L} (M+1)`) (§5)
-/

@[expose] public section

open Finset
open scoped ComplexOrder Matrix

namespace QuantumThermalization

section MatrixHS

variable {n : Type*} [Fintype n]

/-- Squared Hilbert–Schmidt (Frobenius) norm `‖X‖₂² = Re Tr(Xᴴ X)`. -/
def matHsNormSq (X : Matrix n n ℂ) : ℝ :=
  (Xᴴ * X).trace.re

/-- Entrywise expansion of `matHsNormSq`. -/
lemma matHsNormSq_eq_sum (X : Matrix n n ℂ) :
    matHsNormSq X = ∑ i : n, ∑ j : n, ((X j i).re ^ 2 + (X j i).im ^ 2) := by
  unfold matHsNormSq
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma matHsNormSq_nonneg (X : Matrix n n ℂ) : 0 ≤ matHsNormSq X := by
  rw [matHsNormSq_eq_sum]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

lemma matHsNormSq_conjTranspose (X : Matrix n n ℂ) :
    matHsNormSq Xᴴ = matHsNormSq X := by
  unfold matHsNormSq
  rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]

/-- Hilbert–Schmidt Cauchy–Schwarz inequality:
`(Re Tr(Xᴴ Y))² ≤ matHsNormSq X * matHsNormSq Y`. -/
theorem matHs_cauchy_schwarz_sq (X Y : Matrix n n ℂ) :
    ((Xᴴ * Y).trace.re) ^ 2 ≤ matHsNormSq X * matHsNormSq Y := by
  have hquad : ∀ t : ℝ, 0 ≤ matHsNormSq (Y - (t : ℂ) • X) := fun t => matHsNormSq_nonneg _
  have hexpand : ∀ t : ℝ,
      matHsNormSq (Y - (t : ℂ) • X) =
        matHsNormSq X * t ^ 2 - 2 * (Xᴴ * Y).trace.re * t + matHsNormSq Y := by
    intro t
    have hconj : (Y - (t : ℂ) • X)ᴴ = Yᴴ - (t : ℂ) • Xᴴ := by
      simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul]
    have hmul :
        (Y - (t : ℂ) • X)ᴴ * (Y - (t : ℂ) • X) =
          Yᴴ * Y - (t : ℂ) • (Yᴴ * X) - (t : ℂ) • (Xᴴ * Y) + ((t ^ 2 : ℝ) : ℂ) • (Xᴴ * X) := by
      rw [hconj, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have ht2 : (t : ℂ) * (t : ℂ) = ((t ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, sq]
      rw [ht2]
      abel
    have htr_conj : (Yᴴ * X).trace.re = (Xᴴ * Y).trace.re := by
      have h : (Yᴴ * X)ᴴ = Xᴴ * Y := by simp [Matrix.conjTranspose_mul]
      have hre : ((Yᴴ * X)ᴴ).trace.re = (Yᴴ * X).trace.re := by
        rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
      rw [h] at hre
      exact hre.symm
    unfold matHsNormSq
    rw [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul]
    simp only [Complex.add_re, Complex.sub_re, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [htr_conj]
    ring
  have hpoly : ∀ t : ℝ, 0 ≤ matHsNormSq X * t ^ 2 - 2 * (Xᴴ * Y).trace.re * t + matHsNormSq Y :=
    fun t => by rw [← hexpand t]; exact hquad t
  by_cases hX : matHsNormSq X = 0
  · have hlin : ∀ t : ℝ, 0 ≤ -2 * (Xᴴ * Y).trace.re * t + matHsNormSq Y := by
      intro t; have := hpoly t; rw [hX] at this; linarith
    have hzero : (Xᴴ * Y).trace.re = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hlin (-(matHsNormSq Y + 1) / (-2 * (Xᴴ * Y).trace.re))
        have hd : -2 * (Xᴴ * Y).trace.re ≠ 0 := by linarith
        have hcalc : -2 * (Xᴴ * Y).trace.re * (-(matHsNormSq Y + 1) / (-2 * (Xᴴ * Y).trace.re)) =
            -(matHsNormSq Y + 1) := by field_simp [hd]
        linarith
      · have := hlin ((matHsNormSq Y + 1) / (2 * (Xᴴ * Y).trace.re))
        have hd : 2 * (Xᴴ * Y).trace.re ≠ 0 := by linarith
        have hcalc : -2 * (Xᴴ * Y).trace.re * ((matHsNormSq Y + 1) / (2 * (Xᴴ * Y).trace.re)) =
            -(matHsNormSq Y + 1) := by field_simp [hd]
        linarith
    rw [hX, hzero]; norm_num
  · have hXpos : 0 < matHsNormSq X := lt_of_le_of_ne (matHsNormSq_nonneg X) (Ne.symm hX)
    have hmin := hpoly ((Xᴴ * Y).trace.re / matHsNormSq X)
    have hmul := mul_le_mul_of_nonneg_left hmin hXpos.le
    have hsimp :
        matHsNormSq X * (matHsNormSq X * ((Xᴴ * Y).trace.re / matHsNormSq X) ^ 2 -
          2 * (Xᴴ * Y).trace.re * ((Xᴴ * Y).trace.re / matHsNormSq X) + matHsNormSq Y) =
          matHsNormSq X * matHsNormSq Y - ((Xᴴ * Y).trace.re) ^ 2 := by
      field_simp [hX]
      ring
    linarith

variable [DecidableEq n]

/-- Positive semidefinite square root via Hermitian functional calculus:
`(hX.isHermitian.cfc Real.sqrt).PosSemidef` and `(hX.isHermitian.cfc Real.sqrt)^2 = X`. -/
theorem posSemidef_cfc_sqrt {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    (hX.isHermitian.cfc Real.sqrt).PosSemidef ∧
    (hX.isHermitian.cfc Real.sqrt) ^ 2 = X := by
  let U : Matrix n n ℂ := (hX.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  have hU_mem : U ∈ Matrix.unitaryGroup n ℂ := hX.isHermitian.eigenvectorUnitary.property
  have hUhU : Uᴴ * U = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using hU_mem
  have hcfc : hX.isHermitian.cfc Real.sqrt =
      U * Matrix.diagonal (fun i => (Real.sqrt (hX.isHermitian.eigenvalues i) : ℂ)) * Uᴴ := by
    simp [Matrix.IsHermitian.cfc, U, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose, Function.comp_def]
  have hX_spec : X = U * Matrix.diagonal (fun i => (hX.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hX.isHermitian.spectral_theorem
  have hdiag_psd :
      (Matrix.diagonal (fun i => (Real.sqrt (hX.isHermitian.eigenvalues i) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact Complex.nonneg_iff.mpr ⟨Real.sqrt_nonneg _, rfl⟩
  constructor
  · rw [hcfc]
    simpa [Matrix.mul_assoc] using hdiag_psd.mul_mul_conjTranspose_same U
  · calc
      (hX.isHermitian.cfc Real.sqrt) ^ 2
        = (hX.isHermitian.cfc Real.sqrt) * (hX.isHermitian.cfc Real.sqrt) := sq _
      _ = U * Matrix.diagonal (fun i => (Real.sqrt (hX.isHermitian.eigenvalues i) : ℂ)) *
            (Uᴴ * U) *
            Matrix.diagonal (fun i => (Real.sqrt (hX.isHermitian.eigenvalues i) : ℂ)) * Uᴴ := by
          rw [hcfc]; simp [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (Real.sqrt (hX.isHermitian.eigenvalues i) : ℂ)) *
            Matrix.diagonal (fun i => (Real.sqrt (hX.isHermitian.eigenvalues i) : ℂ))) * Uᴴ := by
          rw [hUhU]; simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => (hX.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          have hdiag_eq :
              (fun i : n =>
                (Real.sqrt (hX.isHermitian.eigenvalues i) : ℂ) *
                  (Real.sqrt (hX.isHermitian.eigenvalues i) : ℂ)) =
                fun i : n => (hX.isHermitian.eigenvalues i : ℂ) := by
            ext i
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hX.eigenvalues_nonneg i)]
          rw [hdiag_eq]
      _ = X := hX_spec.symm

/-- Real power `X^α` of a positive definite matrix via Hermitian functional calculus. -/
noncomputable def posDefRpow {X : Matrix n n ℂ} (hX : X.PosDef) (α : ℝ) : Matrix n n ℂ :=
  hX.isHermitian.cfc (fun t : ℝ => t ^ α)

lemma posDefRpow_posDef {X : Matrix n n ℂ} (hX : X.PosDef) (α : ℝ) :
    (posDefRpow hX α).PosDef := by
  let U : Matrix n n ℂ := (hX.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  have hcfc : posDefRpow hX α =
      U * Matrix.diagonal (fun i => (((hX.isHermitian.eigenvalues i) ^ α : ℝ) : ℂ)) * Uᴴ := by
    simp [posDefRpow, Matrix.IsHermitian.cfc, U, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose, Function.comp_def]
  have hdiag :
      (Matrix.diagonal (fun i => (((hX.isHermitian.eigenvalues i) ^ α : ℝ) : ℂ))).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    exact Complex.pos_iff.mpr ⟨Real.rpow_pos_of_pos (hX.eigenvalues_pos i) α, rfl⟩
  rw [hcfc]
  have hU_mem : U ∈ Matrix.unitaryGroup n ℂ := hX.isHermitian.eigenvectorUnitary.property
  have hUUh : U * Uᴴ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hU_mem
  have hU_inj : Function.Injective (fun v => v ᵥ* U) := by
    intro x y hxy
    have := congr_arg (fun w => w ᵥ* Uᴴ) hxy
    simpa [Matrix.vecMul_vecMul, hUUh] using this
  simpa [Matrix.mul_assoc] using hdiag.mul_mul_conjTranspose_same hU_inj

lemma posDefRpow_mul {X : Matrix n n ℂ} (hX : X.PosDef) (α β : ℝ) :
    posDefRpow hX α * posDefRpow hX β = posDefRpow hX (α + β) := by
  let U : Matrix n n ℂ := (hX.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  have hU_mem : U ∈ Matrix.unitaryGroup n ℂ := hX.isHermitian.eigenvectorUnitary.property
  have hUhU : Uᴴ * U = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using hU_mem
  have hcfc : ∀ γ : ℝ, posDefRpow hX γ =
      U * Matrix.diagonal (fun i => (((hX.isHermitian.eigenvalues i) ^ γ : ℝ) : ℂ)) * Uᴴ := fun γ => by
    simp [posDefRpow, Matrix.IsHermitian.cfc, U, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose, Function.comp_def]
  rw [hcfc α, hcfc β, hcfc (α + β)]
  calc
    U * Matrix.diagonal (fun i => (((hX.isHermitian.eigenvalues i) ^ α : ℝ) : ℂ)) * Uᴴ *
        (U * Matrix.diagonal (fun i => (((hX.isHermitian.eigenvalues i) ^ β : ℝ) : ℂ)) * Uᴴ)
      = U * (Matrix.diagonal (fun i => (((hX.isHermitian.eigenvalues i) ^ α : ℝ) : ℂ)) *
          Matrix.diagonal (fun i => (((hX.isHermitian.eigenvalues i) ^ β : ℝ) : ℂ))) * Uᴴ := by
        have h1 :
            U * Matrix.diagonal (fun i => (((hX.isHermitian.eigenvalues i) ^ α : ℝ) : ℂ)) * Uᴴ *
              (U * Matrix.diagonal (fun i => (((hX.isHermitian.eigenvalues i) ^ β : ℝ) : ℂ)) * Uᴴ) =
            U * Matrix.diagonal (fun i => (((hX.isHermitian.eigenvalues i) ^ α : ℝ) : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun i => (((hX.isHermitian.eigenvalues i) ^ β : ℝ) : ℂ)) * Uᴴ := by
          simp [Matrix.mul_assoc]
        rw [h1, hUhU]
        simp [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => (((hX.isHermitian.eigenvalues i) ^ (α + β) : ℝ) : ℂ)) * Uᴴ := by
        rw [Matrix.diagonal_mul_diagonal]
        have heq :
            (fun i : n =>
              (((hX.isHermitian.eigenvalues i) ^ α : ℝ) : ℂ) *
                (((hX.isHermitian.eigenvalues i) ^ β : ℝ) : ℂ)) =
              fun i : n => (((hX.isHermitian.eigenvalues i) ^ (α + β) : ℝ) : ℂ) := by
          ext i
          rw [← Complex.ofReal_mul, Real.rpow_add (hX.eigenvalues_pos i)]
        rw [heq]

lemma posDefRpow_zero {X : Matrix n n ℂ} (hX : X.PosDef) :
    posDefRpow hX 0 = 1 := by
  let U : Matrix n n ℂ := (hX.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  have hU_mem : U ∈ Matrix.unitaryGroup n ℂ := hX.isHermitian.eigenvectorUnitary.property
  have hUUh : U * Uᴴ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hU_mem
  have hcfc : posDefRpow hX 0 = U * Matrix.diagonal (fun _ : n => (1 : ℂ)) * Uᴴ := by
    simp [posDefRpow, Matrix.IsHermitian.cfc, U, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose, Function.comp_def]
  rw [hcfc, Matrix.diagonal_one, Matrix.mul_one, hUUh]

lemma posDefRpow_one {X : Matrix n n ℂ} (hX : X.PosDef) :
    posDefRpow hX 1 = X := by
  let U : Matrix n n ℂ := (hX.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  have hcfc : posDefRpow hX 1 =
      U * Matrix.diagonal (fun i => (hX.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
    simp [posDefRpow, Matrix.IsHermitian.cfc, U, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose, Function.comp_def]
  have hX_spec : X = U * Matrix.diagonal (fun i => (hX.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hX.isHermitian.spectral_theorem
  rw [hcfc, ← hX_spec]

/-- Trace of the product of two positive semidefinite matrices has nonnegative real part. -/
theorem trace_mul_posSemidef_nonneg {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  obtain ⟨hS_psd, hS_sq⟩ := posSemidef_cfc_sqrt hA
  let S := hA.isHermitian.cfc Real.sqrt
  have hBS : (S * B * S).PosSemidef := by
    have h1 := hB.conjTranspose_mul_mul_same S
    have hSh : Sᴴ = S := hS_psd.isHermitian.eq
    rw [hSh] at h1
    simpa [Matrix.mul_assoc] using h1
  have htr : (A * B).trace = (S * B * S).trace := by
    calc
      (A * B).trace = ((S * S) * B).trace := by rw [← sq, hS_sq]
      _ = (S * (S * B)).trace := by rw [Matrix.mul_assoc]
      _ = ((S * B) * S).trace := Matrix.trace_mul_comm S (S * B)
  rw [htr, Matrix.trace, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => (Complex.nonneg_iff.mp hBS.diag_nonneg).1

/-- Hermitian trace-square inequality: for Hermitian `A, B`,
`Re Tr(A * B * A * B) ≤ Re Tr(A² * B²)`. -/
theorem trace_hermitian_abab_le {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B * A * B).trace.re ≤ (A ^ 2 * B ^ 2).trace.re := by
  have hCS := matHs_cauchy_schwarz_sq (A * B) (B * A)
  have hX : matHsNormSq (A * B) = (A ^ 2 * B ^ 2).trace.re := by
    unfold matHsNormSq
    have h1 : ((A * B)ᴴ * (A * B)).trace = (A ^ 2 * B ^ 2).trace := by
      rw [Matrix.conjTranspose_mul, hA.eq, hB.eq]
      calc
        (B * A * (A * B)).trace = (B * (A * A) * B).trace := by simp [Matrix.mul_assoc]
        _ = (B * B * (A * A)).trace := by
          rw [Matrix.trace_mul_comm (B * (A * A)) B]
          simp [Matrix.mul_assoc]
        _ = (A * A * (B * B)).trace := Matrix.trace_mul_comm (B * B) (A * A)
        _ = (A ^ 2 * B ^ 2).trace := by simp [sq]
    rw [h1]
  have hY : matHsNormSq (B * A) = (A ^ 2 * B ^ 2).trace.re := by
    unfold matHsNormSq
    have h1 : ((B * A)ᴴ * (B * A)).trace = (A ^ 2 * B ^ 2).trace := by
      rw [Matrix.conjTranspose_mul, hA.eq, hB.eq]
      calc
        (A * B * (B * A)).trace = (A * (B * B) * A).trace := by simp [Matrix.mul_assoc]
        _ = (A * A * (B * B)).trace := by
          rw [Matrix.trace_mul_comm (A * (B * B)) A]
          simp [Matrix.mul_assoc]
        _ = (A ^ 2 * B ^ 2).trace := by simp [sq]
    rw [h1]
  have hinner : ((A * B)ᴴ * (B * A)).trace = (A * B * A * B).trace := by
    rw [Matrix.conjTranspose_mul, hA.eq, hB.eq]
    calc
      (B * A * (B * A)).trace = (B * (A * B * A)).trace := by simp [Matrix.mul_assoc]
      _ = ((A * B * A) * B).trace := Matrix.trace_mul_comm B (A * B * A)
  rw [hX, hY, hinner] at hCS
  have hnn : 0 ≤ (A ^ 2 * B ^ 2).trace.re := by
    rw [← hX]
    exact matHsNormSq_nonneg _
  nlinarith [sq_nonneg ((A ^ 2 * B ^ 2).trace.re - (A * B * A * B).trace.re)]

/-- §7.3 Concrete matrix order-to-Rényi-2 bound:
if `ν.PosSemidef`, `τ.PosDef`, and `b • τ - ν` is positive semidefinite (`ν ≤ b • τ`),
then `‖τ^{-1/4} ν τ^{-1/4}‖₂² ≤ b * Re Tr(ν)`.
Taking logarithms when `Tr ν = 1` gives `D̃₂(ν ‖ τ) ≤ log b`. -/
theorem renyi2_exp_le_of_matrix_le {ν τ : Matrix n n ℂ} {b : ℝ}
    (hν : ν.PosSemidef) (hτ : τ.PosDef)
    (hle : ((b : ℂ) • τ - ν).PosSemidef) :
    matHsNormSq (posDefRpow hτ (-(1 / 4 : ℝ)) * ν * posDefRpow hτ (-(1 / 4 : ℝ))) ≤
      b * ν.trace.re := by
  let Tq := posDefRpow hτ (-(1 / 4 : ℝ))
  let Th := posDefRpow hτ (1 / 2 : ℝ)
  have hTq_herm : Tq.IsHermitian := (posDefRpow_posDef hτ _).isHermitian
  let X := Tq * ν * Tq
  have hX_psd : X.PosSemidef := by
    have h := hν.conjTranspose_mul_mul_same Tq
    simpa [X, hTq_herm.eq, Matrix.mul_assoc] using h
  have hdiff_psd : ((b : ℂ) • Th - X).PosSemidef := by
    have hconj := hle.conjTranspose_mul_mul_same Tq
    have hTq_τ : Tq * τ * Tq = Th := by
      have h1 : Tq * τ * Tq = Tq * posDefRpow hτ 1 * Tq := by rw [posDefRpow_one]
      rw [h1, posDefRpow_mul, posDefRpow_mul]
      have hexp : -(1 / 4 : ℝ) + 1 + -(1 / 4 : ℝ) = 1 / 2 := by ring
      rw [hexp]
    have hEq : Tqᴴ * ((b : ℂ) • τ - ν) * Tq = (b : ℂ) • Th - X := by
      rw [hTq_herm.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hTq_τ]
    rwa [hEq] at hconj
  have htr_nn : 0 ≤ (X * ((b : ℂ) • Th - X)).trace.re :=
    trace_mul_posSemidef_nonneg hX_psd hdiff_psd
  have hXTh : (X * Th).trace = ν.trace := by
    calc
      (X * Th).trace = (Tq * ν * (Tq * Th)).trace := by simp [X, Matrix.mul_assoc]
      _ = ((Tq * Th * Tq) * ν).trace := by
        rw [Matrix.trace_mul_comm (Tq * ν) (Tq * Th)]
        simp [Matrix.mul_assoc]
      _ = ν.trace := by
        have h1 : Tq * Th * Tq = 1 := by
          rw [posDefRpow_mul, posDefRpow_mul]
          have hexp : -(1 / 4 : ℝ) + 1 / 2 + -(1 / 4 : ℝ) = 0 := by ring
          rw [hexp, posDefRpow_zero]
        rw [h1, Matrix.one_mul]
  have hXX : matHsNormSq X = (X * X).trace.re := by
    unfold matHsNormSq
    rw [hX_psd.isHermitian.eq]
  rw [hXX]
  have hsub : (X * ((b : ℂ) • Th - X)).trace.re = b * ν.trace.re - (X * X).trace.re := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, hXTh]
    simp [Complex.sub_re, Complex.mul_re]
  linarith

/-- §7.3 Concrete matrix effect Cauchy–Schwarz bound:
for any effect `0 ≤ E ≤ 1` (`hE : E.PosSemidef`, `hE1 : (1 - E).PosSemidef`),
`ω.PosSemidef`, and `τ.PosDef`,
`(Re Tr(E * ω))² ≤ ‖τ^{-1/4} ω τ^{-1/4}‖₂² * Re Tr(E * τ)`. -/
theorem effect_cauchy_schwarz_renyi2 {E ω τ : Matrix n n ℂ}
    (hE : E.PosSemidef) (hE1 : (1 - E).PosSemidef)
    (hτ : τ.PosDef) :
    ((E * ω).trace.re) ^ 2 ≤
      matHsNormSq (posDefRpow hτ (-(1 / 4 : ℝ)) * ω * posDefRpow hτ (-(1 / 4 : ℝ))) *
        (E * τ).trace.re := by
  let Tq := posDefRpow hτ (1 / 4 : ℝ)
  let Tqn := posDefRpow hτ (-(1 / 4 : ℝ))
  let Th := posDefRpow hτ (1 / 2 : ℝ)
  have hTq_herm : Tq.IsHermitian := (posDefRpow_posDef hτ _).isHermitian
  have hTqn_herm : Tqn.IsHermitian := (posDefRpow_posDef hτ _).isHermitian
  have hTh_herm : Th.IsHermitian := (posDefRpow_posDef hτ _).isHermitian
  let X := Tq * E * Tq
  let Y := Tqn * ω * Tqn
  have hX_herm : X.IsHermitian := by
    change Xᴴ = X
    simp [X, Matrix.conjTranspose_mul, hTq_herm.eq, hE.isHermitian.eq, Matrix.mul_assoc]
  have hXY : (Xᴴ * Y).trace = (E * ω).trace := by
    rw [hX_herm.eq]
    have hq_inv : Tq * Tqn = 1 := by
      rw [posDefRpow_mul]
      have : (1 / 4 : ℝ) + -(1 / 4 : ℝ) = 0 := by ring
      rw [this, posDefRpow_zero]
    have hqn_inv : Tqn * Tq = 1 := by
      rw [posDefRpow_mul]
      have : -(1 / 4 : ℝ) + (1 / 4 : ℝ) = 0 := by ring
      rw [this, posDefRpow_zero]
    calc
      (Tq * E * Tq * (Tqn * ω * Tqn)).trace
        = (Tq * E * (Tq * Tqn) * ω * Tqn).trace := by simp [Matrix.mul_assoc]
      _ = (Tq * E * ω * Tqn).trace := by rw [hq_inv]; simp [Matrix.mul_assoc]
      _ = ((Tqn * Tq) * (E * ω)).trace := by
          rw [Matrix.trace_mul_comm (Tq * E * ω) Tqn]
          simp [Matrix.mul_assoc]
      _ = (E * ω).trace := by rw [hqn_inv, Matrix.one_mul]
  have hCS := matHs_cauchy_schwarz_sq X Y
  rw [hXY] at hCS
  have hX_bound : matHsNormSq X ≤ (E * τ).trace.re := by
    have hX2 : matHsNormSq X = (E * Th * E * Th).trace.re := by
      unfold matHsNormSq
      rw [hX_herm.eq]
      have hTq2 : Tq * Tq = Th := by
        rw [posDefRpow_mul]
        have : (1 / 4 : ℝ) + (1 / 4 : ℝ) = 1 / 2 := by ring
        rw [this]
      have htr : (X * X).trace = (E * Th * E * Th).trace := by
        calc
          (Tq * E * Tq * (Tq * E * Tq)).trace
            = (Tq * E * (Tq * Tq) * E * Tq).trace := by simp [Matrix.mul_assoc]
          _ = (Tq * (E * Th * E) * Tq).trace := by rw [hTq2]; simp [Matrix.mul_assoc]
          _ = ((Tq * Tq) * (E * Th * E)).trace := by
              rw [Matrix.trace_mul_comm (Tq * (E * Th * E)) Tq]
              simp [Matrix.mul_assoc]
          _ = ((E * Th * E) * (Tq * Tq)).trace := Matrix.trace_mul_comm (Tq * Tq) (E * Th * E)
          _ = (E * Th * E * Th).trace := by rw [hTq2]
      rw [htr]
    have habab := trace_hermitian_abab_le hE.isHermitian hTh_herm
    have hTh2 : Th ^ 2 = τ := by
      rw [sq, posDefRpow_mul]
      have : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by ring
      rw [this, posDefRpow_one]
    rw [hTh2] at habab
    have hE_diff : (E - E ^ 2).PosSemidef := by
      obtain ⟨hSE_psd, hSE_sq⟩ := posSemidef_cfc_sqrt hE
      let SE := hE.isHermitian.cfc Real.sqrt
      have hconj := hE1.conjTranspose_mul_mul_same SE
      have heq : SEᴴ * (1 - E) * SE = E - E ^ 2 := by
        rw [hSE_psd.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
        have h1 : SE * SE = E := by rw [← sq, hSE_sq]
        have h2 : SE * E * SE = E ^ 2 := by
          calc
            SE * E * SE = SE * (SE * SE) * SE := by rw [h1]
            _ = (SE * SE) * (SE * SE) := by simp [Matrix.mul_assoc]
            _ = E * E := by rw [h1]
            _ = E ^ 2 := (sq E).symm
        rw [h1, h2]
      rwa [heq] at hconj
    have htr_diff : 0 ≤ ((E - E ^ 2) * τ).trace.re :=
      trace_mul_posSemidef_nonneg hE_diff hτ.posSemidef
    have hsub : ((E - E ^ 2) * τ).trace.re = (E * τ).trace.re - (E ^ 2 * τ).trace.re := by
      rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
    linarith
  have hY_nn : 0 ≤ matHsNormSq Y := matHsNormSq_nonneg Y
  have hmul : matHsNormSq X * matHsNormSq Y ≤ (E * τ).trace.re * matHsNormSq Y :=
    mul_le_mul_of_nonneg_right hX_bound hY_nn
  linarith

/-- §7.1 Concrete matrix Rényi-2 trace-norm inequality (Hermitian unitary test form):
for density matrices `ρ, σ` (`ρ.PosSemidef`, `σ.PosDef`, `Tr ρ = 1`, `Tr σ = 1`) and any
unitary matrix `S` (`Sᴴ * S = 1`, `S * Sᴴ = 1`),
`(Re Tr(S * (ρ - σ)))² ≤ ‖σ^{-1/4} ρ σ^{-1/4}‖₂² - 1`.
Combined with `S` = sign of `ρ - σ`, this yields `‖ρ - σ‖₁² ≤ exp(D̃₂(ρ ‖ σ)) - 1`. -/
theorem trNorm_sq_le_renyi2_exp_sub_one {ρ σ S : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosDef)
    (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1)
    (hSu1 : Sᴴ * S = 1) (hSu2 : S * Sᴴ = 1) :
    ((S * (ρ - σ)).trace.re) ^ 2 ≤
      matHsNormSq (posDefRpow hσ (-(1 / 4 : ℝ)) * ρ * posDefRpow hσ (-(1 / 4 : ℝ))) - 1 := by
  let Sq := posDefRpow hσ (1 / 4 : ℝ)
  let Sqn := posDefRpow hσ (-(1 / 4 : ℝ))
  let Sh := posDefRpow hσ (1 / 2 : ℝ)
  have hSq_herm : Sq.IsHermitian := (posDefRpow_posDef hσ _).isHermitian
  have hSqn_herm : Sqn.IsHermitian := (posDefRpow_posDef hσ _).isHermitian
  have hSh_herm : Sh.IsHermitian := (posDefRpow_posDef hσ _).isHermitian
  let X := (Sq * S * Sq)ᴴ
  let Y := Sqn * (ρ - σ) * Sqn
  have hXY : (Xᴴ * Y).trace = (S * (ρ - σ)).trace := by
    simp only [X, Matrix.conjTranspose_conjTranspose]
    have hq_inv : Sq * Sqn = 1 := by
      rw [posDefRpow_mul]; have : (1 / 4 : ℝ) + -(1 / 4 : ℝ) = 0 := by ring
      rw [this, posDefRpow_zero]
    have hqn_inv : Sqn * Sq = 1 := by
      rw [posDefRpow_mul]; have : -(1 / 4 : ℝ) + (1 / 4 : ℝ) = 0 := by ring
      rw [this, posDefRpow_zero]
    calc
      (Sq * S * Sq * (Sqn * (ρ - σ) * Sqn)).trace
        = (Sq * S * (Sq * Sqn) * (ρ - σ) * Sqn).trace := by simp [Matrix.mul_assoc]
      _ = (Sq * S * (ρ - σ) * Sqn).trace := by rw [hq_inv]; simp [Matrix.mul_assoc]
      _ = ((Sqn * Sq) * (S * (ρ - σ))).trace := by
          rw [Matrix.trace_mul_comm (Sq * S * (ρ - σ)) Sqn]
          simp [Matrix.mul_assoc]
      _ = (S * (ρ - σ)).trace := by rw [hqn_inv, Matrix.one_mul]
  have hX_le1 : matHsNormSq X ≤ 1 := by
    have hX_eq : matHsNormSq X = ((Sᴴ * Sh)ᴴ * (Sh * Sᴴ)).trace.re := by
      unfold matHsNormSq
      simp only [X, Matrix.conjTranspose_conjTranspose]
      have hSq2 : Sq * Sq = Sh := by
        rw [posDefRpow_mul]; have : (1 / 4 : ℝ) + (1 / 4 : ℝ) = 1 / 2 := by ring
        rw [this]
      have htr : (Sq * S * Sq * (Sq * S * Sq)ᴴ).trace = ((Sᴴ * Sh)ᴴ * (Sh * Sᴴ)).trace := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hSq_herm.eq,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hSh_herm.eq]
        calc
          (Sq * S * Sq * (Sq * (Sᴴ * Sq))).trace
            = (Sq * S * (Sq * Sq) * Sᴴ * Sq).trace := by simp [Matrix.mul_assoc]
          _ = (Sq * (Sq * S * Sh * Sᴴ)).trace := by
              rw [hSq2]
              exact Matrix.trace_mul_comm (Sq * S * Sh * Sᴴ) Sq
          _ = (Sh * S * (Sh * Sᴴ)).trace := by
              have hreassoc : Sq * (Sq * S * Sh * Sᴴ) = (Sq * Sq) * (S * Sh * Sᴴ) := by
                simp [Matrix.mul_assoc]
              rw [hreassoc, hSq2]
              simp [Matrix.mul_assoc]
      rw [htr]
    have hCS_X := matHs_cauchy_schwarz_sq (Sᴴ * Sh) (Sh * Sᴴ)
    have hSh2 : Sh * Sh = σ := by
      rw [posDefRpow_mul]; have : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by ring
      rw [this, posDefRpow_one]
    have h1 : matHsNormSq (Sᴴ * Sh) = 1 := by
      unfold matHsNormSq
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hSh_herm.eq]
      have htr : (Sh * S * (Sᴴ * Sh)).trace = σ.trace := by
        calc
          (Sh * S * (Sᴴ * Sh)).trace = (Sh * (S * Sᴴ) * Sh).trace := by simp [Matrix.mul_assoc]
          _ = (Sh * Sh).trace := by rw [hSu2, Matrix.mul_one]
          _ = σ.trace := by rw [hSh2]
      rw [htr, hσ1]; simp
    have h2 : matHsNormSq (Sh * Sᴴ) = 1 := by
      unfold matHsNormSq
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hSh_herm.eq]
      have htr : (S * Sh * (Sh * Sᴴ)).trace = σ.trace := by
        calc
          (S * Sh * (Sh * Sᴴ)).trace = (S * (Sh * Sh) * Sᴴ).trace := by simp [Matrix.mul_assoc]
          _ = ((Sᴴ * S) * σ).trace := by
              rw [hSh2, Matrix.trace_mul_comm (S * σ) Sᴴ]
              simp [Matrix.mul_assoc]
          _ = σ.trace := by rw [hSu1, Matrix.one_mul]
      rw [htr, hσ1]; simp
    rw [h1, h2] at hCS_X
    rw [hX_eq]
    nlinarith [matHsNormSq_nonneg X]
  have hY_eq : matHsNormSq Y = matHsNormSq (Sqn * ρ * Sqn) - 1 := by
    have hSqn_σ : Sqn * σ * Sqn = Sh := by
      have h1 : Sqn * σ * Sqn = Sqn * posDefRpow hσ 1 * Sqn := by rw [posDefRpow_one]
      rw [h1, posDefRpow_mul, posDefRpow_mul]
      have : -(1 / 4 : ℝ) + 1 + -(1 / 4 : ℝ) = 1 / 2 := by ring
      rw [this]
    have hY_rew : Y = Sqn * ρ * Sqn - Sh := by
      simp [Y, Matrix.mul_sub, Matrix.sub_mul, hSqn_σ]
    have hA_herm : (Sqn * ρ * Sqn).IsHermitian := by
      change (Sqn * ρ * Sqn)ᴴ = Sqn * ρ * Sqn
      simp [Matrix.conjTranspose_mul, hSqn_herm.eq, hρ.isHermitian.eq, Matrix.mul_assoc]
    have hY_herm : Y.IsHermitian := hY_rew ▸ hA_herm.sub hSh_herm
    have hASh : ((Sqn * ρ * Sqn) * Sh).trace = 1 := by
      calc
        (Sqn * ρ * Sqn * Sh).trace = ((Sqn * ρ) * (Sqn * Sh)).trace := by simp [Matrix.mul_assoc]
        _ = ((Sqn * Sh) * (Sqn * ρ)).trace := Matrix.trace_mul_comm (Sqn * ρ) (Sqn * Sh)
        _ = ((Sqn * Sh * Sqn) * ρ).trace := by simp [Matrix.mul_assoc]
        _ = ρ.trace := by
          have h1 : Sqn * Sh * Sqn = 1 := by
            rw [posDefRpow_mul, posDefRpow_mul]
            have : -(1 / 4 : ℝ) + 1 / 2 + -(1 / 4 : ℝ) = 0 := by ring
            rw [this, posDefRpow_zero]
          rw [h1, Matrix.one_mul]
        _ = 1 := hρ1
    have hShA : (Sh * (Sqn * ρ * Sqn)).trace = 1 := by
      rw [Matrix.trace_mul_comm, hASh]
    have hSh2 : (Sh * Sh).trace = 1 := by
      rw [posDefRpow_mul]
      have : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by ring
      rw [this, posDefRpow_one, hσ1]
    unfold matHsNormSq
    rw [hY_herm.eq, hA_herm.eq, hY_rew, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, hASh, hShA, hSh2]
    simp
  have hCS := matHs_cauchy_schwarz_sq X Y
  rw [hXY, hY_eq] at hCS
  have hY_nn : 0 ≤ matHsNormSq (Sqn * ρ * Sqn) - 1 := by
    rw [← hY_eq]
    exact matHsNormSq_nonneg Y
  have hmul : matHsNormSq X * (matHsNormSq (Sqn * ρ * Sqn) - 1) ≤
      1 * (matHsNormSq (Sqn * ρ * Sqn) - 1) :=
    mul_le_mul_of_nonneg_right hX_le1 hY_nn
  linarith

end MatrixHS

end QuantumThermalization
