-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import QuantumThermalization.Core.GaussianCKGAlgebra
public import QuantumThermalization.Core.LocalLogMatrix
public import QuantumThermalization.Core.RankDoublingCore
public import QuantumThermalization.Core.FactPackages
public import QuantumThermalization.Proofs.LatticeCore
public import QuantumThermalization.Proofs.Lemma62

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Lemma 2.1 (Local logarithm test)

Proves `proof_lem_2_1_local_logarithm_test` against the locked Gate 1 signature
using only `MatrixInequalityFacts` (`complex_strip_csc2_integral`, `klein_trace_exp_mono`,
`quantum_pinsker`), `Core/LocalLogMatrix`, `Core/GaussianCKGAlgebra`,
`Core/RankDoublingCore`, and `Proofs/LatticeCore`:
1. Spectral calculus for `alphaConj D w A = e^{w D} A e^{-w D}` and Gaussian filter
   `ckgJump`, including the shift identity `(eq:staticshift)` and Gaussian integral
   representation.
2. Finite-range nested-commutator bound `opNorm (ad_D^m u) ≤ (2 J V_r)^m m!`, yielding
   analytic strip bound `opNorm (alphaConj D r u) ≤ 2` for `|r| ≤ c₁` and exponential
   jump decay `opNorm (ckgJump D hx u z) ≤ C e^{-c₁ |z|}` purely algebraically.
3. Pointwise Dirichlet-to-commutator estimate `(eq:staticpoint)` and filtered Pauli-word
   telescoping `(eq:staticword)–(eq:staticjump)`.
4. Regularized state `ρ` order bounds and `ad_{log ρ}^j` tail bounds `(eq:statictails)`.
5. Smooth `C^2` strip smoothing `G(w)` on `0 ≤ Re w ≤ 1`, Cauchy `csc²` strip integral,
   Taylor shift, and commutator bound `‖[T, U] ρ‖₁ ≤ η`.
6. Assembly via `local_log_exterior_penalty` and `local_log_scale_optimization`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

namespace QuantumThermalization

/-! ### Section 1: Spectral calculus for `alphaConj`, `adFunc`, and `ckgJump` -/

section SpectralAlpha

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma unitary_mul_conj_self_21 (U : Matrix.unitaryGroup n ℂ) :
    (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 :=
  (Matrix.mem_unitaryGroup_iff.mp U.property)

private lemma unitary_conj_mul_self_21 (U : Matrix.unitaryGroup n ℂ) :
    (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 :=
  (Matrix.mem_unitaryGroup_iff'.mp U.property)

private lemma matExp_diagonal_21 (f : n → ℂ) :
    matExp (Matrix.diagonal f) = Matrix.diagonal (fun i => Complex.exp (f i)) := by
  unfold matExp
  rw [Matrix.exp_diagonal, Pi.exp_def]
  simp [Complex.exp_eq_exp_ℂ]

/-- Spectral representation of `matExp (w • D)` for Hermitian `D` and arbitrary `w : ℂ`. -/
lemma matExp_smul_spectral {D : Matrix n n ℂ} (hD : D.IsHermitian) (w : ℂ) :
    matExp (w • D) =
      (hD.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => Complex.exp (w * (hD.eigenvalues i : ℂ))) *
        (hD.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  let U : Matrix n n ℂ := hD.eigenvectorUnitary
  have hU1 : U * Uᴴ = 1 := unitary_mul_conj_self_21 hD.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := unitary_conj_mul_self_21 hD.eigenvectorUnitary
  let uU : (Matrix n n ℂ)ˣ := ⟨U, Uᴴ, hU1, hU2⟩
  have hspec : D = (uU : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) * (↑(uU⁻¹) : Matrix n n ℂ) := by
    simpa [uU, U, Function.comp_def, Matrix.star_eq_conjTranspose] using hD.spectral_theorem
  have hwD : w • D = (uU : Matrix n n ℂ) *
      Matrix.diagonal (fun i => w * (hD.eigenvalues i : ℂ)) * (↑(uU⁻¹) : Matrix n n ℂ) := by
    conv_lhs => rw [hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j; simp [Matrix.diagonal, Matrix.smul_apply]
  unfold matExp
  rw [hwD, Matrix.exp_units_conj]
  change U * matExp (Matrix.diagonal (fun i => w * (hD.eigenvalues i : ℂ))) * Uᴴ = _
  rw [matExp_diagonal_21]

/-- Spectral representation of `alphaConj D w A = e^{w D} A e^{-w D}` for Hermitian `D`. -/
lemma alphaConj_spectral {D : Matrix n n ℂ} (hD : D.IsHermitian) (w : ℂ) (A : Matrix n n ℂ) :
    alphaConj D w A =
      (hD.eigenvectorUnitary : Matrix n n ℂ) *
        (Matrix.of fun i j =>
          Complex.exp (w * ((hD.eigenvalues i - hD.eigenvalues j : ℝ) : ℂ)) *
            ((hD.eigenvectorUnitary : Matrix n n ℂ)ᴴ * A *
              (hD.eigenvectorUnitary : Matrix n n ℂ)) i j) *
        (hD.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  let U : Matrix n n ℂ := hD.eigenvectorUnitary
  have hU1 : U * Uᴴ = 1 := unitary_mul_conj_self_21 hD.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := unitary_conj_mul_self_21 hD.eigenvectorUnitary
  unfold alphaConj
  rw [matExp_smul_spectral hD w, matExp_smul_spectral hD (-w)]
  have hmid :
      Matrix.diagonal (fun i => Complex.exp (w * (hD.eigenvalues i : ℂ))) *
        (Uᴴ * A * U) *
        Matrix.diagonal (fun j => Complex.exp ((-w) * (hD.eigenvalues j : ℂ))) =
      Matrix.of fun i j =>
        Complex.exp (w * ((hD.eigenvalues i - hD.eigenvalues j : ℝ) : ℂ)) *
          (Uᴴ * A * U) i j := by
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
    rw [mul_comm _ (Complex.exp ((-w) * _)), ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  calc
    U * Matrix.diagonal (fun i => Complex.exp (w * (hD.eigenvalues i : ℂ))) * Uᴴ * A *
        (U * Matrix.diagonal (fun j => Complex.exp ((-w) * (hD.eigenvalues j : ℂ))) * Uᴴ)
      = U * (Matrix.diagonal (fun i => Complex.exp (w * (hD.eigenvalues i : ℂ))) *
          (Uᴴ * A * U) *
          Matrix.diagonal (fun j => Complex.exp ((-w) * (hD.eigenvalues j : ℂ)))) * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hmid]

lemma alphaConj_zero {D : Matrix n n ℂ} (hD : D.IsHermitian) (A : Matrix n n ℂ) :
    alphaConj D 0 A = A := by
  let U : Matrix n n ℂ := hD.eigenvectorUnitary
  have hU1 : U * Uᴴ = 1 := unitary_mul_conj_self_21 hD.eigenvectorUnitary
  rw [alphaConj_spectral hD 0 A]
  have hM : (Matrix.of fun i j =>
      Complex.exp (0 * ((hD.eigenvalues i - hD.eigenvalues j : ℝ) : ℂ)) *
        (Uᴴ * A * U) i j) = Uᴴ * A * U := by
    ext i j; simp
  rw [hM]
  calc U * (Uᴴ * A * U) * Uᴴ = (U * Uᴴ) * A * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
    _ = A := by rw [hU1, Matrix.one_mul, Matrix.mul_one]

lemma alphaConj_add {D : Matrix n n ℂ} (hD : D.IsHermitian) (w₁ w₂ : ℂ) (A : Matrix n n ℂ) :
    alphaConj D w₁ (alphaConj D w₂ A) = alphaConj D (w₁ + w₂) A := by
  let U : Matrix n n ℂ := hD.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := unitary_conj_mul_self_21 hD.eigenvectorUnitary
  rw [alphaConj_spectral hD w₁, alphaConj_spectral hD w₂, alphaConj_spectral hD (w₁ + w₂)]
  let M : Matrix n n ℂ := Matrix.of fun a b =>
    Complex.exp (w₂ * ((hD.eigenvalues a - hD.eigenvalues b : ℝ) : ℂ)) * (Uᴴ * A * U) a b
  have hconj : Uᴴ * (U * M * Uᴴ) * U = M := by
    calc Uᴴ * (U * M * Uᴴ) * U = (Uᴴ * U) * M * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
  congr 2; ext i j
  change Complex.exp (w₁ * ((hD.eigenvalues i - hD.eigenvalues j : ℝ) : ℂ)) *
      (Uᴴ * (U * M * Uᴴ) * U) i j = _
  rw [hconj]; simp only [M, Matrix.of_apply, ← mul_assoc, ← Complex.exp_add]
  congr 2; ring

lemma alphaConj_mul {D : Matrix n n ℂ} (hD : D.IsHermitian) (w : ℂ) (A B : Matrix n n ℂ) :
    alphaConj D w (A * B) = alphaConj D w A * alphaConj D w B := by
  unfold alphaConj
  have hcancel : matExp ((-w) • D) * matExp (w • D) = 1 := by
    let U : Matrix n n ℂ := hD.eigenvectorUnitary
    have hU1 : U * Uᴴ = 1 := unitary_mul_conj_self_21 hD.eigenvectorUnitary
    have hU2 : Uᴴ * U = 1 := unitary_conj_mul_self_21 hD.eigenvectorUnitary
    rw [matExp_smul_spectral hD (-w), matExp_smul_spectral hD w]
    calc
      U * Matrix.diagonal (fun i => Complex.exp ((-w) * (hD.eigenvalues i : ℂ))) * Uᴴ *
          (U * Matrix.diagonal (fun i => Complex.exp (w * (hD.eigenvalues i : ℂ))) * Uᴴ)
        = U * (Matrix.diagonal (fun i => Complex.exp ((-w) * (hD.eigenvalues i : ℂ))) *
            (Uᴴ * U) * Matrix.diagonal (fun i => Complex.exp (w * (hD.eigenvalues i : ℂ)))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (1 : Matrix n n ℂ) * Uᴴ := by
          rw [hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 2; ext i j; simp [Matrix.diagonal, Matrix.one_apply, ← Complex.exp_add]
      _ = 1 := by rw [Matrix.mul_one, hU1]
  calc
    matExp (w • D) * (A * B) * matExp ((-w) • D)
      = matExp (w • D) * A * 1 * B * matExp ((-w) • D) := by simp [Matrix.mul_assoc]
    _ = matExp (w • D) * A * (matExp ((-w) • D) * matExp (w • D)) * B * matExp ((-w) • D) := by
        rw [hcancel]
    _ = (matExp (w • D) * A * matExp ((-w) • D)) * (matExp (w • D) * B * matExp ((-w) • D)) := by
        simp only [Matrix.mul_assoc]

lemma alphaConj_conjTranspose {D : Matrix n n ℂ} (hD : D.IsHermitian) (w : ℂ) (A : Matrix n n ℂ) :
    (alphaConj D w A)ᴴ = alphaConj D (-star w) Aᴴ := by
  let U : Matrix n n ℂ := hD.eigenvectorUnitary
  rw [alphaConj_spectral hD w A, alphaConj_spectral hD (-star w) Aᴴ]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_assoc]
  have hA : (Uᴴ * A * U)ᴴ = Uᴴ * Aᴴ * U := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  congr 1; congr 1; ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_mul']
  have hAij : star ((Uᴴ * A * U) j i) = (Uᴴ * Aᴴ * U) i j := by
    rw [← hA, Matrix.conjTranspose_apply]
  change star (Complex.exp (w * ((hD.eigenvalues j - hD.eigenvalues i : ℝ) : ℂ))) *
      star ((Uᴴ * A * U) j i) =
    Complex.exp (-star w * ((hD.eigenvalues i - hD.eigenvalues j : ℝ) : ℂ)) * (Uᴴ * Aᴴ * U) i j
  rw [hAij, RCLike.star_def, ← Complex.exp_conj]
  congr 2; simp only [map_mul, Complex.conj_ofReal]; push_cast; ring

lemma isUnitaryMat_matExp_imag {D : Matrix n n ℂ} (hD : D.IsHermitian) (t : ℝ) :
    IsUnitaryMat (matExp ((Complex.I * (t : ℂ)) • D)) := by
  let U : Matrix n n ℂ := hD.eigenvectorUnitary
  have hU1 : U * Uᴴ = 1 := unitary_mul_conj_self_21 hD.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := unitary_conj_mul_self_21 hD.eigenvectorUnitary
  have hspec := matExp_smul_spectral hD (Complex.I * (t : ℂ))
  have hadj : (matExp ((Complex.I * (t : ℂ)) • D))ᴴ =
      matExp ((-(Complex.I * (t : ℂ))) • D) := by
    rw [hspec, matExp_smul_spectral hD (-(Complex.I * (t : ℂ))),
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2; ext i j
    simp only [Matrix.diagonal, Matrix.of_apply, Pi.star_apply, RCLike.star_def]
    split_ifs
    · rw [← Complex.exp_conj]; congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
    · rfl
  have hprod : ∀ s : ℂ, matExp (s • D) * matExp ((-s) • D) = 1 := by
    intro s
    rw [matExp_smul_spectral hD s, matExp_smul_spectral hD (-s)]
    calc
      U * Matrix.diagonal (fun i => Complex.exp (s * (hD.eigenvalues i : ℂ))) * Uᴴ *
          (U * Matrix.diagonal (fun i => Complex.exp ((-s) * (hD.eigenvalues i : ℂ))) * Uᴴ)
        = U * (Matrix.diagonal (fun i => Complex.exp (s * (hD.eigenvalues i : ℂ))) * (Uᴴ * U) *
            Matrix.diagonal (fun i => Complex.exp ((-s) * (hD.eigenvalues i : ℂ)))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (1 : Matrix n n ℂ) * Uᴴ := by
          rw [hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 2; ext i j; simp [Matrix.diagonal, Matrix.one_apply, ← Complex.exp_add]
      _ = 1 := by rw [Matrix.mul_one, hU1]
  unfold IsUnitaryMat
  rw [hadj]
  exact ⟨by simpa [neg_neg] using hprod (-(Complex.I * (t : ℂ))), hprod (Complex.I * (t : ℂ))⟩

lemma opNorm_unitary_mul_21 {U : Matrix n n ℂ} (hU : IsUnitaryMat U) (A : Matrix n n ℂ) :
    opNorm (U * A) = opNorm A := by
  have hnormU : ∀ V : Matrix n n ℂ, IsUnitaryMat V → opNorm V ≤ 1 := by
    intro V hV
    unfold opNorm; rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    have hsq : ‖Matrix.toEuclideanLin V v‖ ^ 2 = ‖v‖ ^ 2 := by
      have hinner : inner ℂ (Matrix.toEuclideanLin V v) (Matrix.toEuclideanLin V v) = inner ℂ v v := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
          Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec]
        calc
          ∑ i : n, (∑ k : n, V i k * v k) * star (∑ j : n, V i j * v j)
            = ∑ i : n, ∑ j : n, ∑ k : n, star (v j) * ((Vᴴ j i * V i k) * v k) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [star_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun k _ => ?_
                simp only [star_mul', Matrix.conjTranspose_apply]; ring
          _ = ∑ j : n, ∑ k : n, star (v j) * ((∑ i : n, (Vᴴ) j i * V i k) * v k) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
          _ = ∑ j : n, ∑ k : n, star (v j) * ((1 : Matrix n n ℂ) j k * v k) := by
                refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
                have h := congr_fun (congr_fun hV.1 j) k
                simpa [Matrix.mul_apply] using congr_arg (fun c => star (v j) * (c * v k)) h
          _ = ∑ j : n, v j * star (v j) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_eq_single j]
                · simp [mul_comm]
                · intro k _ hkj; simp [Ne.symm hkj]
                · intro h; exact absurd (Finset.mem_univ j) h
      have hre := congr_arg Complex.re hinner
      simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
        Complex.ofReal_re] at hre
      exact hre
    have hsqrt := congr_arg Real.sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt
    exact hsqrt.le
  have hUh : IsUnitaryMat Uᴴ := ⟨by simpa [Matrix.conjTranspose_conjTranspose] using hU.2,
    by simpa [Matrix.conjTranspose_conjTranspose] using hU.1⟩
  apply le_antisymm
  · exact (norm_mul_le U A).trans ((mul_le_mul_of_nonneg_right (hnormU U hU) (norm_nonneg A)).trans (one_mul _).le)
  · calc opNorm A = opNorm (Uᴴ * (U * A)) := by rw [← Matrix.mul_assoc, hU.1, Matrix.one_mul]
      _ ≤ opNorm Uᴴ * opNorm (U * A) := norm_mul_le Uᴴ (U * A)
      _ ≤ 1 * opNorm (U * A) := mul_le_mul_of_nonneg_right (hnormU Uᴴ hUh) (norm_nonneg _)
      _ = opNorm (U * A) := one_mul _

lemma opNorm_mul_unitary_21 {U : Matrix n n ℂ} (hU : IsUnitaryMat U) (A : Matrix n n ℂ) :
    opNorm (A * U) = opNorm A := by
  have hUh : IsUnitaryMat Uᴴ := ⟨by simpa [Matrix.conjTranspose_conjTranspose] using hU.2,
    by simpa [Matrix.conjTranspose_conjTranspose] using hU.1⟩
  calc opNorm (A * U) = opNorm (A * U)ᴴ := (norm_star (A * U)).symm
    _ = opNorm (Uᴴ * Aᴴ) := by rw [Matrix.conjTranspose_mul]
    _ = opNorm Aᴴ := opNorm_unitary_mul_21 hUh Aᴴ
    _ = opNorm A := norm_star A

lemma opNorm_alphaConj_imag {D : Matrix n n ℂ} (hD : D.IsHermitian) (t : ℝ) (A : Matrix n n ℂ) :
    opNorm (alphaConj D (Complex.I * (t : ℂ)) A) = opNorm A := by
  unfold alphaConj
  have hU1 := isUnitaryMat_matExp_imag hD t
  have hU2 : IsUnitaryMat (matExp ((-(Complex.I * (t : ℂ))) • D)) := by
    simpa [neg_mul] using isUnitaryMat_matExp_imag hD (-t)
  rw [opNorm_mul_unitary_21 hU2, opNorm_unitary_mul_21 hU1]

/-- Shift identity `(eq:staticshift)` for `adFunc D (ckgFilter c₀ · z)`:
`α_r(J_u(z)) = e^{r z + r²} J_u(z + 2 r)`. -/
lemma alphaConj_adFunc_ckgFilter {D : Matrix n n ℂ} (hD : D.IsHermitian)
    (c₀ r z : ℝ) (A : Matrix n n ℂ) :
    alphaConj D (r : ℂ) (adFunc D (fun k => ckgFilter c₀ k z) A) =
      ((Real.exp (r * z + r ^ 2) : ℝ) : ℂ) •
        adFunc D (fun k => ckgFilter c₀ k (z + 2 * r)) A := by
  let U : Matrix n n ℂ := hD.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := unitary_conj_mul_self_21 hD.eigenvectorUnitary
  let M : Matrix n n ℂ := Matrix.of fun i j =>
    (ckgFilter c₀ (hD.eigenvalues i - hD.eigenvalues j) z : ℂ) * (Uᴴ * A * U) i j
  have hconj : Uᴴ * (U * M * Uᴴ) * U = M := by
    calc Uᴴ * (U * M * Uᴴ) * U = (Uᴴ * U) * M * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
  rw [alphaConj_spectral hD (r : ℂ)]
  simp only [adFunc, hD, ↓reduceDIte]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  change U * (Matrix.of fun i j =>
      Complex.exp ((r : ℂ) * ((hD.eigenvalues i - hD.eigenvalues j : ℝ) : ℂ)) *
        (Uᴴ * (U * M * Uᴴ) * U) i j) * Uᴴ = _
  rw [hconj]
  congr 1; congr 1; ext i j
  simp only [M, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ← mul_assoc]
  congr 1
  have hsh := ckg_filter_shift c₀ r (hD.eigenvalues i - hD.eigenvalues j) z
  have hshC : ((Real.exp (r * (hD.eigenvalues i - hD.eigenvalues j)) *
      ckgFilter c₀ (hD.eigenvalues i - hD.eigenvalues j) z : ℝ) : ℂ) =
      ((Real.exp (r * z + r ^ 2) *
        ckgFilter c₀ (hD.eigenvalues i - hD.eigenvalues j) (z + 2 * r) : ℝ) : ℂ) :=
    congr_arg Complex.ofReal hsh
  simpa [Complex.ofReal_exp, Complex.ofReal_mul] using hshC

/-- Adjoint identity `J_u(z)* = J_u(-z)` for Hermitian `D` and Hermitian `u`. -/
lemma adFunc_ckgFilter_conjTranspose {D u : Matrix n n ℂ} (hD : D.IsHermitian)
    (hu : u.IsHermitian) (c₀ z : ℝ) :
    (adFunc D (fun k => ckgFilter c₀ k z) u)ᴴ =
      adFunc D (fun k => ckgFilter c₀ k (-z)) u := by
  let U : Matrix n n ℂ := hD.eigenvectorUnitary
  have hH : (Uᴴ * u * U)ᴴ = Uᴴ * u * U := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hu.eq, Matrix.mul_assoc]
  simp only [adFunc, hD, ↓reduceDIte, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_assoc]
  congr 1; congr 1; ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', RCLike.star_def,
    Complex.conj_ofReal]
  have hB : (starRingEnd ℂ) ((Uᴴ * u * U) j i) = (Uᴴ * u * U) i j := by
    have := congr_fun (congr_fun hH i) j
    simpa [Matrix.conjTranspose_apply] using this
  change (ckgFilter c₀ (hD.eigenvalues j - hD.eigenvalues i) z : ℂ) *
      (starRingEnd ℂ) ((Uᴴ * u * U) j i) =
    (ckgFilter c₀ (hD.eigenvalues i - hD.eigenvalues j) (-z) : ℂ) * (Uᴴ * u * U) i j
  rw [hB]
  congr 2; unfold ckgFilter; congr 2; ring

/-- Reverse shift identity for exponential tail decay:
`adFunc D (ckgFilter c₀ · z) A = e^{-r z + r²} • adFunc D (ckgFilter c₀ · (z - 2 r)) (α_r(A))`. -/
lemma adFunc_ckgFilter_eq_smul_alphaConj {D : Matrix n n ℂ} (hD : D.IsHermitian)
    (c₀ r z : ℝ) (A : Matrix n n ℂ) :
    adFunc D (fun k => ckgFilter c₀ k z) A =
      ((Real.exp (-r * z + r ^ 2) : ℝ) : ℂ) •
        adFunc D (fun k => ckgFilter c₀ k (z - 2 * r)) (alphaConj D (r : ℂ) A) := by
  let U : Matrix n n ℂ := hD.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := unitary_conj_mul_self_21 hD.eigenvectorUnitary
  let M : Matrix n n ℂ := Matrix.of fun i j =>
    Complex.exp ((r : ℂ) * ((hD.eigenvalues i - hD.eigenvalues j : ℝ) : ℂ)) * (Uᴴ * A * U) i j
  have hconj : Uᴴ * (U * M * Uᴴ) * U = M := by
    calc Uᴴ * (U * M * Uᴴ) * U = (Uᴴ * U) * M * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
  rw [alphaConj_spectral hD (r : ℂ) A]
  simp only [adFunc, hD, ↓reduceDIte]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  change _ = U * (((Real.exp (-r * z + r ^ 2) : ℝ) : ℂ) • (Matrix.of fun i j =>
      (ckgFilter c₀ (hD.eigenvalues i - hD.eigenvalues j) (z - 2 * r) : ℂ) *
        (Uᴴ * (U * M * Uᴴ) * U) i j)) * Uᴴ
  rw [hconj]
  congr 1; congr 1; ext i j
  simp only [M, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ← mul_assoc]
  congr 1
  have hsh := ckg_filter_shift c₀ r (hD.eigenvalues i - hD.eigenvalues j) (z - 2 * r)
  have hring : z - 2 * r + 2 * r = z := by ring
  rw [hring] at hsh
  have hmul : Real.exp (-r * z + r ^ 2) *
      (ckgFilter c₀ (hD.eigenvalues i - hD.eigenvalues j) (z - 2 * r) *
        Real.exp (r * (hD.eigenvalues i - hD.eigenvalues j))) =
      ckgFilter c₀ (hD.eigenvalues i - hD.eigenvalues j) z := by
    rw [mul_comm (ckgFilter _ _ _), hsh, ← mul_assoc, ← Real.exp_add]
    have h0 : -r * z + r ^ 2 + (r * (z - 2 * r) + r ^ 2) = 0 := by ring
    rw [h0, Real.exp_zero, one_mul]
  have hC := congr_arg Complex.ofReal hmul
  simpa [Complex.ofReal_exp, Complex.ofReal_mul, mul_assoc] using hC.symm

/-- Exact Gaussian integral representation of `adFunc D (ckgFilter c₀ · z) A`:
`adFunc D (ckgFilter c₀ · z) A = (c₀ / √π) • ∫ t : ℝ, exp(-t² - i z t) • α_{it}(A)`. -/
lemma adFunc_ckgFilter_eq_integral {D : Matrix n n ℂ} (hD : D.IsHermitian)
    (c₀ z : ℝ) (A : Matrix n n ℂ) :
    adFunc D (fun k => ckgFilter c₀ k z) A =
      (((c₀ / Real.sqrt Real.pi : ℝ) : ℂ)) •
        ∫ t : ℝ, (Complex.exp (-(t : ℂ) ^ 2 - Complex.I * (z : ℂ) * (t : ℂ))) •
          alphaConj D (Complex.I * (t : ℂ)) A := by
  let U : Matrix n n ℂ := hD.eigenvectorUnitary
  let ev := hD.eigenvalues
  let B := Uᴴ * A * U
  let fEntry (i j : n) (t : ℝ) : ℂ :=
    (Complex.exp (Complex.I * ((ev i - ev j - z : ℝ) : ℂ) * (t : ℂ)) *
      Complex.exp (-1 * (t : ℂ) ^ 2)) * B i j
  have h1 : ∀ t : ℝ,
      (Complex.exp (-(t : ℂ) ^ 2 - Complex.I * (z : ℂ) * (t : ℂ))) •
        alphaConj D (Complex.I * (t : ℂ)) A =
      U * (Matrix.of fun i j => fEntry i j t) * Uᴴ := by
    intro t
    rw [alphaConj_spectral hD (Complex.I * (t : ℂ)) A, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 1; congr 1; ext i j
    simp only [fEntry, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  simp_rw [h1]
  let conjL : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
    (LinearMap.mk₂ ℂ (fun X Y : Matrix n n ℂ => X * Y)
      (fun _ _ _ => Matrix.add_mul _ _ _) (fun _ _ _ => Matrix.smul_mul _ _ _)
      (fun _ _ _ => Matrix.mul_add _ _ _) (fun _ _ _ => Matrix.mul_smul _ _ _) U).toContinuousLinearMap
  let conjR : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
    ((LinearMap.mk₂ ℂ (fun X Y : Matrix n n ℂ => X * Y)
      (fun _ _ _ => Matrix.add_mul _ _ _) (fun _ _ _ => Matrix.smul_mul _ _ _)
      (fun _ _ _ => Matrix.mul_add _ _ _) (fun _ _ _ => Matrix.mul_smul _ _ _)).flip Uᴴ).toContinuousLinearMap
  have hint_entry : ∀ i j : n, Integrable (fEntry i j) := by
    intro i j
    have hq := integrable_cexp_quadratic (b := (1 : ℂ)) (by norm_num)
      (Complex.I * ((ev i - ev j - z : ℝ) : ℂ)) 0
    refine (hq.mul_const (B i j)).congr (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [fEntry]
    rw [← Complex.exp_add]; congr 2; ring
  have hmat_sum : ∀ t : ℝ,
      (Matrix.of fun i j => fEntry i j t) =
        ∑ i : n, ∑ j : n, (fEntry i j t) • Matrix.single i j (1 : ℂ) := by
    intro t; ext a b
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp [Matrix.single]
      · intro j _ hjb; simp [Matrix.single, hjb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hia; refine Finset.sum_eq_zero fun j _ => ?_; simp [Matrix.single, hia]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hint_mat : Integrable (fun t : ℝ => Matrix.of fun i j => fEntry i j t) := by
    simp_rw [hmat_sum]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hint_entry i j).smul_const (Matrix.single i j (1 : ℂ))
  have hpull :
      (∫ t : ℝ, U * (Matrix.of fun i j => fEntry i j t) * Uᴴ) =
      U * (∫ t : ℝ, Matrix.of fun i j => fEntry i j t) * Uᴴ := by
    have hL := conjR.integral_comp_comm (conjL.integrable_comp hint_mat)
    have hR := conjL.integral_comp_comm hint_mat
    simpa [conjL, conjR] using hL.trans (congr_arg conjR hR)
  rw [hpull]
  simp only [adFunc, hD, ↓reduceDIte]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 1; congr 1; ext i j
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  let entryCLM (a b : n) : Matrix n n ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M a b
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hentry : (∫ t : ℝ, Matrix.of fun a b => fEntry a b t) i j = ∫ t : ℝ, fEntry i j t :=
    (entryCLM i j).integral_comp_comm hint_mat |>.symm
  rw [hentry]
  dsimp only [fEntry]
  rw [integral_mul_const]
  have hfg := fourierIntegral_gaussian (b := (1 : ℂ)) (by norm_num) ((ev i - ev j - z : ℝ) : ℂ)
  rw [hfg, ← mul_assoc]
  congr 1
  have hpi : ((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    rw [div_one, Real.sqrt_eq_rpow]
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hhalf, ← Complex.ofReal_cpow Real.pi_pos.le]
  rw [hpi]
  have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hexp : Complex.exp (-((ev i - ev j - z : ℝ) : ℂ) ^ 2 / (4 * 1)) =
      (Real.exp (-(ev i - ev j - z) ^ 2 / 4) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [hexp, Complex.ofReal_div, ← mul_assoc, div_mul_cancel₀ _ hsqrt_ne]
  unfold ckgFilter
  simp only [Complex.ofReal_mul, Complex.ofReal_exp]
  congr 1; congr 1; push_cast; ring

/-- Uniform operator-norm bound `opNorm (adFunc D (ckgFilter c₀ · z) A) ≤ |c₀| * opNorm A`. -/
lemma opNorm_adFunc_ckgFilter_le {D : Matrix n n ℂ} (hD : D.IsHermitian)
    (c₀ z : ℝ) (A : Matrix n n ℂ) :
    opNorm (adFunc D (fun k => ckgFilter c₀ k z) A) ≤ |c₀| * opNorm A := by
  rw [adFunc_ckgFilter_eq_integral hD c₀ z A]
  unfold opNorm
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos)]
  have hbound : ∀ t : ℝ,
      ‖(Complex.exp (-(t : ℂ) ^ 2 - Complex.I * (z : ℂ) * (t : ℂ))) •
        alphaConj D (Complex.I * (t : ℂ)) A‖ = Real.exp (-t ^ 2) * opNorm A := by
    intro t
    rw [norm_smul, Complex.norm_exp]
    have hre : (-(t : ℂ) ^ 2 - Complex.I * (z : ℂ) * (t : ℂ)).re = -t ^ 2 := by
      simp [sq]
    rw [hre]
    exact congr_arg (Real.exp (-t ^ 2) * ·) (opNorm_alphaConj_imag hD t A)
  have hnorm_le : ‖∫ t : ℝ, (Complex.exp (-(t : ℂ) ^ 2 - Complex.I * (z : ℂ) * (t : ℂ))) •
      alphaConj D (Complex.I * (t : ℂ)) A‖ ≤ ∫ t : ℝ, Real.exp (-t ^ 2) * opNorm A := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Filter.Eventually.of_forall hbound)
  have hgauss : ∫ t : ℝ, Real.exp (-t ^ 2) * opNorm A = Real.sqrt Real.pi * opNorm A := by
    rw [integral_mul_const]
    have hg := integral_gaussian (1 : ℝ)
    simp only [neg_mul, one_mul, div_one] at hg
    rw [hg]
  calc
    |c₀| / Real.sqrt Real.pi * ‖∫ t : ℝ, _‖
      ≤ |c₀| / Real.sqrt Real.pi * (Real.sqrt Real.pi * opNorm A) :=
          mul_le_mul_of_nonneg_left (hnorm_le.trans_eq hgauss) (by positivity)
    _ = |c₀| * opNorm A := by
          field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- Commutator `ad_D(A) = D * A - A * D`. -/
def adMat (D A : Matrix n n ℂ) : Matrix n n ℂ := D * A - A * D

lemma adMat_iter_spectral {D : Matrix n n ℂ} (hD : D.IsHermitian) (A : Matrix n n ℂ) (m : ℕ) :
    (adMat D)^[m] A =
      (hD.eigenvectorUnitary : Matrix n n ℂ) *
        (Matrix.of fun i j =>
          (((hD.eigenvalues i - hD.eigenvalues j : ℝ) : ℂ) ^ m) *
            ((hD.eigenvectorUnitary : Matrix n n ℂ)ᴴ * A *
              (hD.eigenvectorUnitary : Matrix n n ℂ)) i j) *
        (hD.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  let U : Matrix n n ℂ := hD.eigenvectorUnitary
  have hU1 : U * Uᴴ = 1 := unitary_mul_conj_self_21 hD.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := unitary_conj_mul_self_21 hD.eigenvectorUnitary
  have hspec : D = U * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Function.comp_def, Matrix.star_eq_conjTranspose] using hD.spectral_theorem
  induction m with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
    have hM : (Matrix.of fun i j => (Uᴴ * A * U) i j) = Uᴴ * A * U := by ext i j; rfl
    rw [hM]
    calc A = 1 * A * 1 := by simp
      _ = (U * Uᴴ) * A * (U * Uᴴ) := by rw [hU1]
      _ = U * (Uᴴ * A * U) * Uᴴ := by simp only [Matrix.mul_assoc]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold adMat
    let M : Matrix n n ℂ := Matrix.of fun i j =>
      (((hD.eigenvalues i - hD.eigenvalues j : ℝ) : ℂ) ^ m) * (Uᴴ * A * U) i j
    have hD1 : D * (U * M * Uᴴ) = U * (Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) * M) * Uᴴ := by
      conv_lhs => rw [hspec]
      calc U * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) * Uᴴ * (U * M * Uᴴ)
          = U * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) * (Uᴴ * U) * M * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) * M) * Uᴴ := by
            rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hD2 : (U * M * Uᴴ) * D = U * (M * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ))) * Uᴴ := by
      conv_lhs => rw [hspec]
      calc U * M * Uᴴ * (U * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) * Uᴴ)
          = U * M * (Uᴴ * U) * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * (M * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ))) * Uᴴ := by
            rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hD1, hD2, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j
    simp only [M, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply,
      pow_succ]
    push_cast; ring

/-- Power-series norm bound: if `opNorm ((adMat D)^[m] A) ≤ C_ad ^ m * m!` for all `m`
and `|r| * C_ad ≤ 1 / 2`, then `opNorm (alphaConj D (r : ℂ) A) ≤ 2 * opNorm A` (or `≤ 2`). -/
lemma opNorm_alphaConj_real_le_of_ad_bound {D : Matrix n n ℂ} (hD : D.IsHermitian)
    (A : Matrix n n ℂ) {C_ad M₀ r : ℝ} (hCad : 0 ≤ C_ad) (hM₀ : 0 ≤ M₀)
    (had : ∀ m : ℕ, opNorm ((adMat D)^[m] A) ≤ M₀ * C_ad ^ m * (m.factorial : ℝ))
    (hr : |r| * C_ad ≤ 1 / 2) :
    opNorm (alphaConj D (r : ℂ) A) ≤ 2 * M₀ := by
  let U : Matrix n n ℂ := hD.eigenvectorUnitary
  have hterm_norm : ∀ m : ℕ,
      ‖(((r : ℂ) ^ m / (m.factorial : ℂ)) • (adMat D)^[m] A)‖ ≤ M₀ * (1 / 2 : ℝ) ^ m := by
    intro m
    rw [norm_smul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    calc
      |r| ^ m / (m.factorial : ℝ) * ‖(adMat D)^[m] A‖
        ≤ |r| ^ m / (m.factorial : ℝ) * (M₀ * C_ad ^ m * (m.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (had m) (by positivity)
      _ = M₀ * (|r| * C_ad) ^ m := by
            rw [mul_pow]; field_simp [hfac_pos.ne']
      _ ≤ M₀ * (1 / 2 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr m) hM₀
  have hgeom : Summable (fun m : ℕ => M₀ * (1 / 2 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M₀
  have hsumm : Summable (fun m : ℕ => (((r : ℂ) ^ m / (m.factorial : ℂ)) • (adMat D)^[m] A)) :=
    Summable.of_norm_bounded hgeom hterm_norm
  have hsum_eq : (∑' m : ℕ, (((r : ℂ) ^ m / (m.factorial : ℂ)) • (adMat D)^[m] A)) =
      alphaConj D (r : ℂ) A := by
    have hlim : Filter.Tendsto
        (fun N : ℕ => ∑ m ∈ Finset.range N, (((r : ℂ) ^ m / (m.factorial : ℂ)) • (adMat D)^[m] A))
        Filter.atTop (nhds (∑' m : ℕ, (((r : ℂ) ^ m / (m.factorial : ℂ)) • (adMat D)^[m] A))) :=
      hsumm.hasSum.tendsto_sum_nat
    ext i j
    let entryCLM : Matrix n n ℂ →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M => M i j
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    have hL : Filter.Tendsto
        (fun N : ℕ => (∑ m ∈ Finset.range N, (((r : ℂ) ^ m / (m.factorial : ℂ)) • (adMat D)^[m] A)) i j)
        Filter.atTop (nhds ((∑' m : ℕ, (((r : ℂ) ^ m / (m.factorial : ℂ)) • (adMat D)^[m] A)) i j)) :=
      entryCLM.continuous.continuousAt.tendsto.comp hlim
    have hR : Filter.Tendsto
        (fun N : ℕ => (∑ m ∈ Finset.range N, (((r : ℂ) ^ m / (m.factorial : ℂ)) • (adMat D)^[m] A)) i j)
        Filter.atTop (nhds ((alphaConj D (r : ℂ) A) i j)) := by
      have hpartial : ∀ N : ℕ,
          (∑ m ∈ Finset.range N, (((r : ℂ) ^ m / (m.factorial : ℂ)) • (adMat D)^[m] A)) i j =
          (U * (Matrix.of fun a b =>
            (∑ m ∈ Finset.range N,
              ((r : ℂ) * ((hD.eigenvalues a - hD.eigenvalues b : ℝ) : ℂ)) ^ m / (m.factorial : ℂ)) *
              (Uᴴ * A * U) a b) * Uᴴ) i j := by
        intro N
        have hM : (∑ m ∈ Finset.range N, (((r : ℂ) ^ m / (m.factorial : ℂ)) • (adMat D)^[m] A)) =
            U * (Matrix.of fun a b =>
              (∑ m ∈ Finset.range N,
                ((r : ℂ) * ((hD.eigenvalues a - hD.eigenvalues b : ℝ) : ℂ)) ^ m / (m.factorial : ℂ)) *
                (Uᴴ * A * U) a b) * Uᴴ := by
          have htermM : ∀ m : ℕ, (((r : ℂ) ^ m / (m.factorial : ℂ)) • (adMat D)^[m] A) =
              U * (Matrix.of fun a b =>
                (((r : ℂ) * ((hD.eigenvalues a - hD.eigenvalues b : ℝ) : ℂ)) ^ m / (m.factorial : ℂ)) *
                  (Uᴴ * A * U) a b) * Uᴴ := by
            intro m
            rw [adMat_iter_spectral hD A m, ← Matrix.smul_mul, ← Matrix.mul_smul]
            congr 1; congr 1; ext a b
            simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
            rw [mul_pow]; ring
          simp_rw [htermM]
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          congr 1; congr 1; ext a b
          simp only [Matrix.sum_apply, Matrix.of_apply, Finset.sum_mul]
        rw [hM]
      simp_rw [hpartial, alphaConj_spectral hD (r : ℂ) A]
      simp only [Matrix.mul_apply, Matrix.of_apply]
      refine tendsto_finsetSum _ fun b _ => (tendsto_finsetSum _ fun a _ => ?_).mul_const _
      refine tendsto_const_nhds.mul ((?_ : Filter.Tendsto (fun N =>
          ∑ m ∈ Finset.range N,
            ((r : ℂ) * ((hD.eigenvalues a - hD.eigenvalues b : ℝ) : ℂ)) ^ m / (m.factorial : ℂ))
          Filter.atTop (nhds (Complex.exp ((r : ℂ) * ((hD.eigenvalues a - hD.eigenvalues b : ℝ) : ℂ))))).mul_const _)
      have hexp := NormedSpace.expSeries_div_hasSum_exp
        ((r : ℂ) * ((hD.eigenvalues a - hD.eigenvalues b : ℝ) : ℂ))
      rw [Complex.exp_eq_exp_ℂ]
      exact hexp.tendsto_sum_nat
    exact tendsto_nhds_unique hL hR
  have hnorm_sum : ‖alphaConj D (r : ℂ) A‖ ≤ ∑' m : ℕ, M₀ * (1 / 2 : ℝ) ^ m := by
    rw [← hsum_eq]
    exact (norm_tsum_le_tsum_norm hsumm.norm).trans
      (Summable.tsum_le_tsum hterm_norm hsumm.norm hgeom)
  have htsum_geom : (∑' m : ℕ, M₀ * (1 / 2 : ℝ) ^ m) = 2 * M₀ := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  exact hnorm_sum.trans_eq htsum_geom

end SpectralAlpha

/-! ### Section 2: Finite-range nested-commutator bound and exponential jump decay -/

section NestedCommutator

lemma embedOp_isHermitian_21 {d q : ℕ} {X Λ : Finset (Site d)} (hX : X ⊆ Λ)
    {A : Op d q X} (hA : A.IsHermitian) : (embedOp hX A).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, embedOp, Matrix.of_apply]
  have hiff : (∀ i : Λ, i.1 ∉ X → b i = a i) ↔ (∀ i : Λ, i.1 ∉ X → a i = b i) :=
    ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩
  by_cases hcond : ∀ i : Λ, i.1 ∉ X → a i = b i
  · rw [ite_eq_left_iff.mpr (fun hn => absurd (hiff.mpr hcond) hn),
      ite_eq_left_iff.mpr (fun hn => absurd hcond hn)]
    have h := congr_fun (congr_fun hA.eq (fun x => a ⟨x.1, hX x.2⟩)) (fun x => b ⟨x.1, hX x.2⟩)
    simpa [Matrix.conjTranspose_apply] using h
  · rw [ite_eq_right_iff.mpr (fun h => absurd (hiff.mp h) hcond),
      ite_eq_right_iff.mpr (fun h => absurd h hcond), star_zero]

lemma inducedHam_isHermitian_21 {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    (Λ : Finset (Site d)) : (inducedHam I Λ).IsHermitian := by
  unfold inducedHam
  refine Finset.sum_induction _ (fun M : Op d q Λ => M.IsHermitian)
    (fun _ _ h1 h2 => h1.add h2) Matrix.isHermitian_zero fun Z _ =>
    embedOp_isHermitian_21 _ (I.term_herm Z.1)

lemma embedOp_trans_21 {d q : ℕ} {A B C : Finset (Site d)} (hAB : A ⊆ B) (hBC : B ⊆ C)
    (M : Op d q A) :
    embedOp hBC (embedOp hAB M) = embedOp (hAB.trans hBC) M := by
  ext a b
  simp only [embedOp, Matrix.of_apply]
  by_cases hB : ∀ i : C, i.1 ∉ B → a i = b i
  · rw [ite_eq_left_iff.mpr (fun hn => absurd hB hn)]
    by_cases hA : ∀ i : B, i.1 ∉ A → a ⟨i.1, hBC i.2⟩ = b ⟨i.1, hBC i.2⟩
    · have hAC : ∀ i : C, i.1 ∉ A → a i = b i := by
        intro i hi
        by_cases hiB : i.1 ∈ B
        · exact hA ⟨i.1, hiB⟩ hi
        · exact hB i hiB
      rw [ite_eq_left_iff.mpr (fun hn => absurd hA hn),
        ite_eq_left_iff.mpr (fun hn => absurd hAC hn)]
    · have hAC : ¬∀ i : C, i.1 ∉ A → a i = b i := by
        intro h; apply hA; intro i hi; exact h ⟨i.1, hBC i.2⟩ hi
      rw [ite_eq_right_iff.mpr (fun h => absurd h hA),
        ite_eq_right_iff.mpr (fun h => absurd h hAC)]
  · have hAC : ¬∀ i : C, i.1 ∉ A → a i = b i := by
      intro h; apply hB; intro i hi; exact h i (fun hiA => hi (hAB hiA))
    rw [ite_eq_right_iff.mpr (fun h => absurd h hB),
      ite_eq_right_iff.mpr (fun h => absurd h hAC)]

private def splitCfg_21 {d q : ℕ} {X Λ : Finset (Site d)} (hX : X ⊆ Λ) :
    Config d q Λ ≃ Config d q X × Config d q (Λ \ X) where
  toFun c := (fun i => c ⟨i.1, hX i.2⟩, fun i => c ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩)
  invFun p := mergeConfig p.1 p.2
  left_inv c := by
    funext i
    change mergeConfig (fun j => c ⟨j.1, hX j.2⟩) (fun j => c ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩) i = c i
    unfold mergeConfig; split_ifs with hi <;> rfl
  right_inv p := by
    ext i
    · simp [mergeConfig, i.2]
    · have hi : i.1 ∉ X := (Finset.mem_sdiff.mp i.2).2
      simp [mergeConfig, hi]

lemma embedOp_mul_21 {d q : ℕ} {X Λ : Finset (Site d)} (hX : X ⊆ Λ) (A B : Op d q X) :
    embedOp hX A * embedOp hX B = embedOp hX (A * B) := by
  ext a b
  simp only [Matrix.mul_apply, embedOp, Matrix.of_apply]
  rw [← (splitCfg_21 hX).symm.sum_comp, Fintype.sum_prod_type]
  by_cases hout : ∀ i : Λ, i.1 ∉ X → a i = b i
  · rw [ite_eq_left_iff.mpr (fun hn => absurd hout hn)]
    let outA : Config d q (Λ \ X) := (splitCfg_21 hX a).2
    have hinner : ∀ x : Config d q X,
        ∑ y : Config d q (Λ \ X),
          (if ∀ i : Λ, i.1 ∉ X → a i = mergeConfig x y i then
              A (fun i => a ⟨i.1, hX i.2⟩) (fun i => mergeConfig x y ⟨i.1, hX i.2⟩) else 0) *
          (if ∀ i : Λ, i.1 ∉ X → mergeConfig x y i = b i then
              B (fun i => mergeConfig x y ⟨i.1, hX i.2⟩) (fun i => b ⟨i.1, hX i.2⟩) else 0) =
        A (fun i => a ⟨i.1, hX i.2⟩) x * B x (fun i => b ⟨i.1, hX i.2⟩) := by
      intro x
      rw [Finset.sum_eq_single outA]
      · have h1 : ∀ i : Λ, i.1 ∉ X → a i = mergeConfig x outA i := by
          intro i hi; simp [mergeConfig, hi, outA, splitCfg_21]
        have h2 : ∀ i : Λ, i.1 ∉ X → mergeConfig x outA i = b i := by
          intro i hi; rw [← h1 i hi]; exact hout i hi
        rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
          ite_eq_left_iff.mpr (fun hn => absurd h2 hn)]
        have hx : (fun i : X => mergeConfig x outA ⟨i.1, hX i.2⟩) = x := by
          funext i; simp [mergeConfig, i.2]
        rw [hx]
      · intro y _ hy
        have hnot : ¬∀ i : Λ, i.1 ∉ X → a i = mergeConfig x y i := by
          intro hall; apply hy; funext j
          have hj : j.1 ∉ X := (Finset.mem_sdiff.mp j.2).2
          have := hall ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩ hj
          simpa [mergeConfig, hj, outA, splitCfg_21] using this.symm
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact Finset.sum_congr rfl fun x _ => hinner x
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hout)]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    change (if ∀ i : Λ, i.1 ∉ X → a i = mergeConfig x y i then
        A (fun z => a ⟨z.1, hX z.2⟩) (fun z => mergeConfig x y ⟨z.1, hX z.2⟩) else 0) *
      (if ∀ i : Λ, i.1 ∉ X → mergeConfig x y i = b i then
        B (fun z => mergeConfig x y ⟨z.1, hX z.2⟩) (fun z => b ⟨z.1, hX z.2⟩) else 0) = 0
    by_cases h1 : ∀ i : Λ, i.1 ∉ X → a i = mergeConfig x y i
    · have h2 : ¬∀ i : Λ, i.1 ∉ X → mergeConfig x y i = b i :=
        fun h2 => hout fun i hi => (h1 i hi).trans (h2 i hi)
      rw [ite_eq_right_iff.mpr (fun h => absurd h h2), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), zero_mul]

lemma embedOp_sub_21 {d q : ℕ} {X Λ : Finset (Site d)} (hX : X ⊆ Λ) (A B : Op d q X) :
    embedOp hX A - embedOp hX B = embedOp hX (A - B) := by
  ext a b; simp only [Matrix.sub_apply, embedOp, Matrix.of_apply]; split_ifs <;> simp

lemma embedOp_comm_of_disjoint_21 {d q : ℕ} {X Y Λ : Finset (Site d)}
    (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (hdisj : Disjoint X Y) (A : Op d q X) (B : Op d q Y) :
    embedOp hX A * embedOp hY B = embedOp hY B * embedOp hX A := by
  ext a b
  simp only [Matrix.mul_apply, embedOp, Matrix.of_apply]
  let c₁ : Config d q Λ := fun i => if i.1 ∈ X then b i else a i
  let c₂ : Config d q Λ := fun i => if i.1 ∈ Y then b i else a i
  have hXY_L : ∀ i : Λ, i.1 ∈ X → i.1 ∉ Y := fun i hiX hiY =>
    Finset.disjoint_left.mp hdisj hiX hiY
  have hXY_R : ∀ i : Λ, i.1 ∈ Y → i.1 ∉ X := fun i hiY hiX =>
    Finset.disjoint_right.mp hdisj hiY hiX
  by_cases hout : ∀ i : Λ, i.1 ∉ X → i.1 ∉ Y → a i = b i
  · rw [Finset.sum_eq_single c₁, Finset.sum_eq_single c₂]
    · have hL1 : ∀ i : Λ, i.1 ∉ X → a i = c₁ i := fun i hi => by simp [c₁, hi]
      have hL2 : ∀ i : Λ, i.1 ∉ Y → c₁ i = b i := fun i hi => by
        by_cases hiX : i.1 ∈ X
        · simp [c₁, hiX]
        · simp [c₁, hiX, hout i hiX hi]
      have hR1 : ∀ i : Λ, i.1 ∉ Y → a i = c₂ i := fun i hi => by simp [c₂, hi]
      have hR2 : ∀ i : Λ, i.1 ∉ X → c₂ i = b i := fun i hi => by
        by_cases hiY : i.1 ∈ Y
        · simp [c₂, hiY]
        · simp [c₂, hiY, hout i hi hiY]
      rw [ite_eq_left_iff.mpr (fun hn => absurd hL1 hn),
        ite_eq_left_iff.mpr (fun hn => absurd hL2 hn),
        ite_eq_left_iff.mpr (fun hn => absurd hR1 hn),
        ite_eq_left_iff.mpr (fun hn => absurd hR2 hn)]
      have hc1X : (fun x : X => c₁ ⟨x.1, hX x.2⟩) = (fun x : X => b ⟨x.1, hX x.2⟩) := by
        funext x; simp [c₁, x.2]
      have hc1Y : (fun y : Y => c₁ ⟨y.1, hY y.2⟩) = (fun y : Y => a ⟨y.1, hY y.2⟩) := by
        funext y; simp [c₁, hXY_R ⟨y.1, hY y.2⟩ y.2]
      have hc2Y : (fun y : Y => c₂ ⟨y.1, hY y.2⟩) = (fun y : Y => b ⟨y.1, hY y.2⟩) := by
        funext y; simp [c₂, y.2]
      have hc2X : (fun x : X => c₂ ⟨x.1, hX x.2⟩) = (fun x : X => a ⟨x.1, hX x.2⟩) := by
        funext x; simp [c₂, hXY_L ⟨x.1, hX x.2⟩ x.2]
      rw [hc1X, hc1Y, hc2Y, hc2X, mul_comm]
    · intro c _ hc
      by_cases h1 : ∀ i : Λ, i.1 ∉ Y → a i = c i
      · have h2 : ¬∀ i : Λ, i.1 ∉ X → c i = b i := by
          intro h2; apply hc; funext i
          by_cases hiY : i.1 ∈ Y
          · simp [c₂, hiY, h2 i (hXY_R i hiY)]
          · simp [c₂, hiY, (h1 i hiY).symm]
        rw [ite_eq_right_iff.mpr (fun h => absurd h h2), mul_zero]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro c _ hc
      by_cases h1 : ∀ i : Λ, i.1 ∉ X → a i = c i
      · have h2 : ¬∀ i : Λ, i.1 ∉ Y → c i = b i := by
          intro h2; apply hc; funext i
          by_cases hiX : i.1 ∈ X
          · simp [c₁, hiX, h2 i (hXY_L i hiX)]
          · simp [c₁, hiX, (h1 i hiX).symm]
        rw [ite_eq_right_iff.mpr (fun h => absurd h h2), mul_zero]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hL0 : ∀ c : Config d q Λ,
        (if ∀ i : Λ, i.1 ∉ X → a i = c i then A (fun x => a ⟨x.1, hX x.2⟩) (fun x => c ⟨x.1, hX x.2⟩) else 0) *
        (if ∀ i : Λ, i.1 ∉ Y → c i = b i then B (fun x => c ⟨x.1, hY x.2⟩) (fun x => b ⟨x.1, hY x.2⟩) else 0) = 0 := by
      intro c
      by_cases h1 : ∀ i : Λ, i.1 ∉ X → a i = c i
      · have h2 : ¬∀ i : Λ, i.1 ∉ Y → c i = b i :=
          fun h2 => hout fun i hiX hiY => (h1 i hiX).trans (h2 i hiY)
        rw [ite_eq_right_iff.mpr (fun h => absurd h h2), mul_zero]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), zero_mul]
    have hR0 : ∀ c : Config d q Λ,
        (if ∀ i : Λ, i.1 ∉ Y → a i = c i then B (fun x => a ⟨x.1, hY x.2⟩) (fun x => c ⟨x.1, hY x.2⟩) else 0) *
        (if ∀ i : Λ, i.1 ∉ X → c i = b i then A (fun x => c ⟨x.1, hX x.2⟩) (fun x => b ⟨x.1, hX x.2⟩) else 0) = 0 := by
      intro c
      by_cases h1 : ∀ i : Λ, i.1 ∉ Y → a i = c i
      · have h2 : ¬∀ i : Λ, i.1 ∉ X → c i = b i :=
          fun h2 => hout fun i hiX hiY => (h1 i hiY).trans (h2 i hiX)
        rw [ite_eq_right_iff.mpr (fun h => absurd h h2), mul_zero]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), zero_mul]
    rw [Finset.sum_eq_zero fun c _ => hL0 c, Finset.sum_eq_zero fun c _ => hR0 c]

/-- Operator norm is non-expanding under `embedOp`: `opNorm (embedOp hX A) ≤ opNorm A`. -/
lemma opNorm_embedOp_le_21 {d q : ℕ} {X Λ : Finset (Site d)} (hX : X ⊆ Λ) (A : Op d q X) :
    opNorm (embedOp hX A) ≤ opNorm A := by
  unfold opNorm; rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v => ?_
  have hsq : ‖Matrix.toEuclideanLin (embedOp hX A) v‖ ^ 2 ≤ (‖A‖ * ‖v‖) ^ 2 := by
    have hL : ‖Matrix.toEuclideanLin (embedOp hX A) v‖ ^ 2 =
        ∑ y : Config d q (Λ \ X),
          ‖Matrix.toEuclideanLin A (WithLp.toLp 2 fun x : Config d q X => v (mergeConfig x y))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← (splitCfg_21 hX).symm.sum_comp, Fintype.sum_prod_type,
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 2
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, embedOp,
        Matrix.of_apply, splitCfg_21, Equiv.coe_fn_symm_mk]
      rw [← (splitCfg_21 hX).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      rw [Finset.sum_eq_single y]
      · refine Finset.sum_congr rfl fun x' _ => ?_
        change (if ∀ i : Λ, i.1 ∉ X → mergeConfig x y i = mergeConfig x' y i then
            A (fun z => mergeConfig x y ⟨z.1, hX z.2⟩) (fun z => mergeConfig x' y ⟨z.1, hX z.2⟩) else 0) *
          v (mergeConfig x' y) = A x x' * v (mergeConfig x' y)
        have hcond : ∀ i : Λ, i.1 ∉ X → mergeConfig x y i = mergeConfig x' y i := by
          intro i hi; simp [mergeConfig, hi]
        rw [ite_eq_left_iff.mpr (fun hn => absurd hcond hn)]
        have hx1 : (fun z : X => mergeConfig x y ⟨z.1, hX z.2⟩) = x := by
          funext z; simp [mergeConfig, z.2]
        have hx2 : (fun z : X => mergeConfig x' y ⟨z.1, hX z.2⟩) = x' := by
          funext z; simp [mergeConfig, z.2]
        rw [hx1, hx2]
      · intro y' _ hy'
        refine Finset.sum_eq_zero fun x' _ => ?_
        change (if ∀ i : Λ, i.1 ∉ X → mergeConfig x y i = mergeConfig x' y' i then
            A (fun z => mergeConfig x y ⟨z.1, hX z.2⟩) (fun z => mergeConfig x' y' ⟨z.1, hX z.2⟩) else 0) *
          v (mergeConfig x' y') = 0
        have hnot : ¬∀ i : Λ, i.1 ∉ X → mergeConfig x y i = mergeConfig x' y' i := by
          intro hall; apply hy'; funext j
          have hj : j.1 ∉ X := (Finset.mem_sdiff.mp j.2).2
          simpa [mergeConfig, hj] using (hall ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩ hj).symm
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR : (‖A‖ * ‖v‖) ^ 2 =
        ∑ y : Config d q (Λ \ X),
          ‖A‖ ^ 2 * ‖(WithLp.toLp 2 fun x : Config d q X => v (mergeConfig x y) :
            EuclideanSpace ℂ (Config d q X))‖ ^ 2 := by
      rw [mul_pow, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq,
        ← (splitCfg_21 hX).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      congr 1; refine Finset.sum_congr rfl fun y _ => ?_
      rw [EuclideanSpace.norm_sq_eq]; rfl
    rw [hL, hR]
    refine Finset.sum_le_sum fun y _ => ?_
    have hstep := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin A).toContinuousLinearMap
      (WithLp.toLp 2 fun x : Config d q X => v (mergeConfig x y))
    have hnormA : ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ = ‖A‖ :=
      (Matrix.l2_opNorm_def A).symm
    rw [hnormA] at hstep
    have hsq' := pow_le_pow_left₀ (norm_nonneg _) hstep 2
    simpa [mul_pow] using hsq'
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at hsqrt

/-- Sum of embedded local terms with tracked support size bound and operator-norm weight. -/
private def evalDecomp {d q : ℕ} {Λ : Finset (Site d)}
    (L : List (Σ S : { S : Finset (Site d) // S ⊆ Λ }, Op d q S.1)) : Op d q Λ :=
  (L.map fun p => embedOp p.1.2 p.2).sum

private noncomputable def weightDecomp {d q : ℕ} {Λ : Finset (Site d)}
    (L : List (Σ S : { S : Finset (Site d) // S ⊆ Λ }, Op d q S.1)) : ℝ :=
  (L.map fun p => opNorm p.2).sum

private lemma opNorm_evalDecomp_le {d q : ℕ} {Λ : Finset (Site d)}
    (L : List (Σ S : { S : Finset (Site d) // S ⊆ Λ }, Op d q S.1)) :
    opNorm (evalDecomp L) ≤ weightDecomp L := by
  induction L with
  | nil => simp [evalDecomp, weightDecomp, opNorm]
  | cons p ps ih =>
    simp only [evalDecomp, weightDecomp, List.map_cons, List.sum_cons] at ih ⊢
    exact (norm_add_le _ _).trans (add_le_add (opNorm_embedOp_le_21 p.1.2 p.2) ih)

private lemma adMat_embedOp_decomp {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    (Λ : Finset (Site d)) {S : Finset (Site d)} (hS : S ⊆ Λ) (A : Op d q S) :
    ∃ L : List (Σ T : { T : Finset (Site d) // T ⊆ Λ }, Op d q T.1),
      adMat (inducedHam I Λ) (embedOp hS A) = evalDecomp L ∧
      (∀ p ∈ L, p.1.1.card ≤ S.card + (2 * r₀ + 1) ^ d) ∧
      weightDecomp L ≤ 2 * (S.card : ℝ) * J * opNorm A := by
  let Zs : Finset (Finset (Site d)) :=
    Λ.powerset.filter (fun Z => ¬Disjoint Z S ∧ I.term Z ≠ 0)
  have had_sum : adMat (inducedHam I Λ) (embedOp hS A) =
      ∑ Z ∈ Zs.attach,
        (embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1) * embedOp hS A -
         embedOp hS A * embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1)) := by
    unfold adMat inducedHam
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hsub : Zs ⊆ Λ.powerset := Finset.filter_subset _ _
    let fZ (Z : Finset (Site d)) : Op d q Λ :=
      if h : Z ∈ Λ.powerset then
        embedOp (Finset.mem_powerset.mp h) (I.term Z) * embedOp hS A -
        embedOp hS A * embedOp (Finset.mem_powerset.mp h) (I.term Z)
      else 0
    have hL : (∑ Z ∈ Λ.powerset.attach,
        (embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1) * embedOp hS A -
         embedOp hS A * embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1))) =
        ∑ Z ∈ Λ.powerset, fZ Z := by
      rw [← Finset.sum_attach (s := Λ.powerset) (f := fZ)]
      refine Finset.sum_congr rfl fun Z _ => by
        simp only [fZ, Z.2, ↓reduceDIte]
    have hR : (∑ Z ∈ Zs.attach,
        (embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1) * embedOp hS A -
         embedOp hS A * embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1))) =
        ∑ Z ∈ Zs, fZ Z := by
      rw [← Finset.sum_attach (s := Zs) (f := fZ)]
      refine Finset.sum_congr rfl fun Z _ => by
        simp only [fZ, hsub Z.2, ↓reduceDIte]
    rw [hL, hR]
    symm
    refine Finset.sum_subset hsub fun Z hZ hnot => ?_
    simp only [fZ, hZ, ↓reduceDIte]
    simp only [Zs, Finset.mem_filter, hZ, true_and, not_and, not_not] at hnot
    by_cases hdisj : Disjoint Z S
    · rw [embedOp_comm_of_disjoint_21 (Finset.mem_powerset.mp hZ) hS hdisj, sub_self]
    · have h0 : I.term Z = 0 := hnot hdisj
      have hemb0 : embedOp (Finset.mem_powerset.mp hZ) (I.term Z) = 0 := by
        rw [h0]; ext a b; simp [embedOp]
      rw [hemb0, Matrix.zero_mul, Matrix.mul_zero, sub_self]
  let mkEntry (Z : { Z // Z ∈ Zs }) : Σ T : { T : Finset (Site d) // T ⊆ Λ }, Op d q T.1 :=
    let hZ : Z.1 ⊆ Λ := Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1
    let hUZ : Z.1 ⊆ S ∪ Z.1 := Finset.subset_union_right
    let hUS : S ⊆ S ∪ Z.1 := Finset.subset_union_left
    let B : Op d q (S ∪ Z.1) :=
      embedOp hUZ (I.term Z.1) * embedOp hUS A - embedOp hUS A * embedOp hUZ (I.term Z.1)
    ⟨⟨S ∪ Z.1, Finset.union_subset hS hZ⟩, B⟩
  let L := Zs.attach.toList.map mkEntry
  refine ⟨L, ?_, ?_, ?_⟩
  · rw [had_sum]
    unfold evalDecomp
    rw [List.map_map]
    have hsumL : (Zs.attach.toList.map (fun Z => embedOp (mkEntry Z).1.2 (mkEntry Z).2)).sum =
        ∑ Z ∈ Zs.attach, embedOp (mkEntry Z).1.2 (mkEntry Z).2 := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    change _ = (Zs.attach.toList.map (fun Z => embedOp (mkEntry Z).1.2 (mkEntry Z).2)).sum
    rw [hsumL]
    refine Finset.sum_congr rfl fun Z _ => ?_
    simp only [mkEntry]
    rw [← embedOp_sub_21, ← embedOp_mul_21, ← embedOp_mul_21, embedOp_trans_21, embedOp_trans_21]
  · intro p hp
    rcases List.mem_map.mp hp with ⟨Z, _, rfl⟩
    have hZ_sub : Z.1 ⊆ Λ := Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1
    have hZ_ne : Z.1.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      exact (Finset.mem_filter.mp Z.2).2.2 (h ▸ I.term_empty)
    obtain ⟨z₀, hz₀⟩ := hZ_ne
    have hdiam : diam Z.1 ≤ r₀ := by
      by_contra hgt
      exact (Finset.mem_filter.mp Z.2).2.2 (I.term_range Z.1 (Nat.lt_of_not_le hgt))
    have hZ_ball : Z.1 ⊆ ball Λ z₀ r₀ := by
      intro x hx
      refine Finset.mem_filter.mpr ⟨hZ_sub hx, ?_⟩
      have hle : l1Dist z₀ x ≤ diam Z.1 := by
        unfold diam
        have hmem : (z₀, x) ∈ Z.1 ×ˢ Z.1 := Finset.mem_product.mpr ⟨hz₀, hx⟩
        exact Finset.le_sup (f := fun p : Site d × Site d => l1Dist p.1 p.2) hmem
      exact hle.trans hdiam
    have hZ_card : Z.1.card ≤ (2 * r₀ + 1) ^ d :=
      (Finset.card_le_card hZ_ball).trans (proof_core_lattice_and_coloring.2.2.1 d Λ z₀ r₀)
    exact (Finset.card_union_le S Z.1).trans (Nat.add_le_add_left hZ_card S.card)
  · unfold weightDecomp
    rw [List.map_map]
    have hsum_eq : (Zs.attach.toList.map (fun Z => opNorm (mkEntry Z).2)).sum =
        ∑ Z ∈ Zs.attach, opNorm (mkEntry Z).2 := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    change (Zs.attach.toList.map (fun Z => opNorm (mkEntry Z).2)).sum ≤ _
    rw [hsum_eq]
    have hterm : ∀ Z : { Z // Z ∈ Zs }, opNorm (mkEntry Z).2 ≤ 2 * opNorm (I.term Z.1) * opNorm A := by
      intro Z
      have h1 := norm_sub_le
        (embedOp Finset.subset_union_right (I.term Z.1) * embedOp Finset.subset_union_left A)
        (embedOp Finset.subset_union_left A * embedOp Finset.subset_union_right (I.term Z.1))
      have hm1 : opNorm (embedOp Finset.subset_union_right (I.term Z.1) * embedOp Finset.subset_union_left A) ≤
          opNorm (I.term Z.1) * opNorm A :=
        (norm_mul_le _ _).trans (mul_le_mul (opNorm_embedOp_le_21 _ _) (opNorm_embedOp_le_21 _ _)
          (norm_nonneg _) (norm_nonneg _))
      have hm2 : opNorm (embedOp Finset.subset_union_left A * embedOp Finset.subset_union_right (I.term Z.1)) ≤
          opNorm (I.term Z.1) * opNorm A :=
        (norm_mul_le _ _).trans ((mul_le_mul (opNorm_embedOp_le_21 _ _) (opNorm_embedOp_le_21 _ _)
          (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _))
      unfold opNorm at hm1 hm2 ⊢
      exact h1.trans (by linarith only [hm1, hm2])
    have hsum_Zs : ∑ Z ∈ Zs, opNorm (I.term Z) ≤ (S.card : ℝ) * J := by
      calc
        ∑ Z ∈ Zs, opNorm (I.term Z)
          ≤ ∑ Z ∈ Zs, ∑ y ∈ S, (if y ∈ Z then opNorm (I.term Z) else 0) := by
            refine Finset.sum_le_sum fun Z hZ => ?_
            have hnd := (Finset.mem_filter.mp hZ).2.1
            rw [Finset.not_disjoint_iff] at hnd
            obtain ⟨y₀, hy₀Z, hy₀S⟩ := hnd
            have hle := Finset.single_le_sum (s := S) (a := y₀)
              (f := fun y => if y ∈ Z then opNorm (I.term Z) else 0)
              (fun y _ => by split_ifs <;> [exact norm_nonneg _; exact le_rfl]) hy₀S
            simpa [hy₀Z] using hle
        _ = ∑ y ∈ S, ∑ Z ∈ Zs, (if y ∈ Z then opNorm (I.term Z) else 0) := Finset.sum_comm
        _ ≤ ∑ y ∈ S, ∑ Z ∈ Λ.powerset.filter (fun Z => y ∈ Z), opNorm (I.term Z) := by
            refine Finset.sum_le_sum fun y _ => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun Z hZ => ?_) (fun _ _ _ => norm_nonneg _)
            simp only [Finset.mem_filter, Zs] at hZ ⊢
            exact ⟨hZ.1.1, hZ.2⟩
        _ ≤ ∑ _y ∈ S, J := Finset.sum_le_sum fun y _ => I.strength_bound Λ y
        _ = (S.card : ℝ) * J := by simp [nsmul_eq_mul]
    calc
      ∑ Z ∈ Zs.attach, opNorm (mkEntry Z).2
        ≤ ∑ Z ∈ Zs.attach, (2 * opNorm (I.term Z.1) * opNorm A) := Finset.sum_le_sum fun Z _ => hterm Z
      _ = 2 * (∑ Z ∈ Zs, opNorm (I.term Z)) * opNorm A := by
          rw [Finset.sum_attach (s := Zs) (f := fun Z => 2 * opNorm (I.term Z) * opNorm A),
            ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ 2 * ((S.card : ℝ) * J) * opNorm A :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_Zs (by norm_num)) (norm_nonneg _)
      _ = 2 * (S.card : ℝ) * J * opNorm A := by ring

private lemma adMat_evalDecomp_step {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    (Λ : Finset (Site d)) (M : ℕ)
    (L : List (Σ T : { T : Finset (Site d) // T ⊆ Λ }, Op d q T.1))
    (hcard : ∀ p ∈ L, p.1.1.card ≤ M) :
    ∃ L' : List (Σ T : { T : Finset (Site d) // T ⊆ Λ }, Op d q T.1),
      adMat (inducedHam I Λ) (evalDecomp L) = evalDecomp L' ∧
      (∀ p ∈ L', p.1.1.card ≤ M + (2 * r₀ + 1) ^ d) ∧
      weightDecomp L' ≤ 2 * (M : ℝ) * J * weightDecomp L := by
  induction L with
  | nil =>
    refine ⟨[], ?_, by simp, by simp [weightDecomp]⟩
    simp [evalDecomp, adMat]
  | cons p ps ih =>
    have hp_card : p.1.1.card ≤ M := hcard p (List.mem_cons_self ..)
    have hps_card : ∀ q' ∈ ps, q'.1.1.card ≤ M := fun q' hq' => hcard q' (List.mem_cons_of_mem _ hq')
    obtain ⟨L1, hL1_eq, hL1_card, hL1_wt⟩ := adMat_embedOp_decomp I Λ p.1.2 p.2
    obtain ⟨L2, hL2_eq, hL2_card, hL2_wt⟩ := ih hps_card
    refine ⟨L1 ++ L2, ?_, ?_, ?_⟩
    · simp only [evalDecomp, List.map_cons, List.sum_cons, List.map_append, List.sum_append]
      have hlin : adMat (inducedHam I Λ) (embedOp p.1.2 p.2 + evalDecomp ps) =
          adMat (inducedHam I Λ) (embedOp p.1.2 p.2) + adMat (inducedHam I Λ) (evalDecomp ps) := by
        unfold adMat; rw [Matrix.mul_add, Matrix.add_mul]; abel
      change adMat (inducedHam I Λ) (embedOp p.1.2 p.2 + evalDecomp ps) = evalDecomp L1 + evalDecomp L2
      rw [hlin, hL1_eq, hL2_eq]
    · intro q' hq'
      rcases List.mem_append.mp hq' with h1 | h2
      · exact (hL1_card q' h1).trans (Nat.add_le_add_right hp_card _)
      · exact hL2_card q' h2
    · simp only [weightDecomp, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      have hp_cardR : (p.1.1.card : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hp_card
      have h1 : weightDecomp L1 ≤ 2 * (M : ℝ) * J * opNorm p.2 :=
        hL1_wt.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp_cardR (by norm_num)) I.hJ)
          (norm_nonneg _))
      have hsum : weightDecomp L1 + weightDecomp L2 ≤
          2 * (M : ℝ) * J * opNorm p.2 + 2 * (M : ℝ) * J * weightDecomp ps :=
        add_le_add h1 hL2_wt
      simpa [weightDecomp, mul_add] using hsum

/-- Nested commutator norm bound on any embedded operator `embedOp hS A`:
`opNorm ((adMat D)^[m] (embedOp hS A)) ≤ opNorm A * (2 * J * (S.card + (2 * r₀ + 1)^d))^m * m!`. -/
lemma opNorm_adMat_iter_embedOp_le {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    (Λ : Finset (Site d)) {S : Finset (Site d)} (hS : S ⊆ Λ) (A : Op d q S) (m : ℕ) :
    opNorm ((adMat (inducedHam I Λ))^[m] (embedOp hS A)) ≤
      opNorm A * (2 * J * ((S.card + (2 * r₀ + 1) ^ d : ℕ) : ℝ)) ^ m * (m.factorial : ℝ) := by
  let V : ℕ := (2 * r₀ + 1) ^ d
  have hmain : ∀ k : ℕ,
      ∃ L : List (Σ T : { T : Finset (Site d) // T ⊆ Λ }, Op d q T.1),
        (adMat (inducedHam I Λ))^[k] (embedOp hS A) = evalDecomp L ∧
        (∀ p ∈ L, p.1.1.card ≤ S.card + k * V) ∧
        weightDecomp L ≤ opNorm A * (2 * J * ((S.card + V : ℕ) : ℝ)) ^ k * (k.factorial : ℝ) := by
    intro k
    induction k with
    | zero =>
      refine ⟨[⟨⟨S, hS⟩, A⟩], ?_, ?_, ?_⟩
      · simp [evalDecomp]
      · intro p hp; simp at hp; subst hp; simp
      · simp [weightDecomp]
    | succ k ih =>
      obtain ⟨L, hL_eq, hL_card, hL_wt⟩ := ih
      obtain ⟨L', hL'_eq, hL'_card, hL'_wt⟩ := adMat_evalDecomp_step I Λ (S.card + k * V) L hL_card
      refine ⟨L', ?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', hL_eq, hL'_eq]
      · intro p hp
        exact (hL'_card p hp).trans_eq (by ring)
      · have hM_le : ((S.card + k * V : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * ((S.card + V : ℕ) : ℝ) := by
          push_cast
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have hS_nn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg S.card
          have hV_nn : (0 : ℝ) ≤ (V : ℝ) := Nat.cast_nonneg V
          nlinarith
        have hstep : 2 * ((S.card + k * V : ℕ) : ℝ) * J ≤
            2 * J * ((S.card + V : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le (by norm_num : (0 : ℝ) ≤ 2)) I.hJ
          linarith only [this]
        have hwt_nn : 0 ≤ weightDecomp L := by
          unfold weightDecomp
          have : ∀ l : List (Σ T : { T : Finset (Site d) // T ⊆ Λ }, Op d q T.1),
              0 ≤ (l.map fun p => opNorm p.2).sum := by
            intro l; induction l with
            | nil => simp
            | cons a as ih' =>
              simp only [List.map_cons, List.sum_cons]
              exact add_nonneg (norm_nonneg _) ih'
          exact this L
        have hJ_nn : 0 ≤ J := I.hJ
        calc
          weightDecomp L'
            ≤ 2 * ((S.card + k * V : ℕ) : ℝ) * J * weightDecomp L := hL'_wt
          _ ≤ (2 * J * ((S.card + V : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
                (opNorm A * (2 * J * ((S.card + V : ℕ) : ℝ)) ^ k * (k.factorial : ℝ)) :=
              mul_le_mul hstep hL_wt hwt_nn (by positivity)
          _ = opNorm A * (2 * J * ((S.card + V : ℕ) : ℝ)) ^ (k + 1) * (((k + 1).factorial : ℕ) : ℝ) := by
              rw [Nat.factorial_succ, pow_succ]
              push_cast; ring
  obtain ⟨L, hL_eq, _, hL_wt⟩ := hmain m
  rw [hL_eq]
  exact (opNorm_evalDecomp_le L).trans hL_wt

/-- `onSitePauli hx u` is an `embedOp` on `{x}` with `opNorm ≤ 1`. -/
lemma onSitePauli_eq_embedOp_21 {d q : ℕ} {Λ : Finset (Site d)} {x : Site d} (hx : x ∈ Λ)
    (u : Fin (4 ^ q)) :
    ∃ P : Op d q ({x} : Finset (Site d)),
      onSitePauli hx u = embedOp (Finset.singleton_subset_iff.mpr hx) P ∧
      opNorm P ≤ 1 := by
  let P : Op d q ({x} : Finset (Site d)) :=
    Matrix.of fun a b => pauliQ q u (a ⟨x, Finset.mem_singleton_self x⟩) (b ⟨x, Finset.mem_singleton_self x⟩)
  refine ⟨P, ?_, ?_⟩
  · ext a b
    simp only [onSitePauli, embedOp, P, Matrix.of_apply, Finset.mem_singleton]
  · have hU : IsUnitaryMat P := by
      have hP2 : P * P = 1 := by
        ext a b
        simp only [Matrix.mul_apply, P, Matrix.of_apply, Matrix.one_apply]
        let e : Config d q ({x} : Finset (Site d)) ≃ Fin (2 ^ q) :=
          { toFun := fun c => c ⟨x, Finset.mem_singleton_self x⟩
            invFun := fun k _ => k
            left_inv := fun c => by funext ⟨y, hy⟩; obtain rfl := Finset.mem_singleton.mp hy; rfl
            right_inv := fun _ => rfl }
        rw [← e.symm.sum_comp]
        have hmul := congr_fun (congr_fun (pauliQ_mul_self q u) (e a)) (e b)
        simp only [Matrix.mul_apply, Matrix.one_apply] at hmul
        convert hmul using 1
        · rfl
        · by_cases hab : a = b
          · subst hab; simp
          · have hne : e a ≠ e b := fun h => hab (e.injective h)
            simp [hab, hne]
      have hPh : P.IsHermitian := by
        ext a b
        simp only [Matrix.conjTranspose_apply, P, Matrix.of_apply]
        have h := congr_fun (congr_fun (pauliQ_isHermitian_local q u).eq
          (a ⟨x, Finset.mem_singleton_self x⟩)) (b ⟨x, Finset.mem_singleton_self x⟩)
        simpa [Matrix.conjTranspose_apply] using h
      exact ⟨by rw [hPh.eq, hP2], by rw [hPh.eq, hP2]⟩
    have h1 := opNorm_unitary_mul_21 hU (1 : Op d q ({x} : Finset (Site d)))
    rw [Matrix.mul_one] at h1
    rw [h1]
    unfold opNorm; rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simp [Matrix.toEuclideanLin]

/-- Exponential jump-operator decay `(eq:staticword)` ingredient:
with `c₁ := (4 * J * ((1 + (2 * r₀ + 1)^d : ℕ) : ℝ) + 1)⁻¹`,
`opNorm (ckgJump (inducedHam I Λ) hx u z) ≤ 2 * ckgFilterConst * exp(c₁²) * exp(-c₁ * |z|)`. -/
lemma opNorm_ckgJump_exp_decay {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    (Λ : Finset (Site d)) {x : Site d} (hx : x ∈ Λ) (u : Fin (4 ^ q)) (z : ℝ) :
    let c₁ : ℝ := (4 * J * ((1 + (2 * r₀ + 1) ^ d : ℕ) : ℝ) + 1)⁻¹
    opNorm (ckgJump (inducedHam I Λ) hx u z) ≤
      2 * ckgFilterConst * Real.exp (c₁ ^ 2) * Real.exp (-c₁ * |z|) := by
  intro c₁
  have hc₁_pos : 0 < c₁ := inv_pos.mpr (by have := I.hJ; positivity)
  have hD : (inducedHam I Λ).IsHermitian := inducedHam_isHermitian_21 I Λ
  obtain ⟨P, hP_eq, hP_norm⟩ := onSitePauli_eq_embedOp_21 hx u
  let C_ad : ℝ := 2 * J * ((1 + (2 * r₀ + 1) ^ d : ℕ) : ℝ)
  have hCad_nn : 0 ≤ C_ad := by have := I.hJ; positivity
  have had : ∀ m : ℕ, opNorm ((adMat (inducedHam I Λ))^[m] (onSitePauli hx u)) ≤
      1 * C_ad ^ m * (m.factorial : ℝ) := by
    intro m
    rw [hP_eq]
    have h := opNorm_adMat_iter_embedOp_le I Λ (Finset.singleton_subset_iff.mpr hx) P m
    simp only [Finset.card_singleton] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hP_norm (by positivity)) (Nat.cast_nonneg _))
  let r : ℝ := if 0 ≤ z then c₁ else -c₁
  have hr_abs : |r| = c₁ := by
    dsimp only [r]; split_ifs
    · exact abs_of_pos hc₁_pos
    · rw [abs_neg, abs_of_pos hc₁_pos]
  have hr_rz : -r * z = -c₁ * |z| := by
    dsimp only [r]; split_ifs with hz
    · rw [abs_of_nonneg hz]
    · rw [abs_of_neg (not_le.mp hz)]; ring
  have hr_sq : r ^ 2 = c₁ ^ 2 := by
    dsimp only [r]; split_ifs <;> ring
  have hr_half : |r| * C_ad ≤ 1 / 2 := by
    rw [hr_abs]
    have hpos : 0 < 4 * J * ((1 + (2 * r₀ + 1) ^ d : ℕ) : ℝ) + 1 := by have := I.hJ; positivity
    rw [show c₁ * C_ad = C_ad / (2 * C_ad + 1) by simp only [c₁, C_ad, div_eq_inv_mul]; ring]
    rw [div_le_iff₀ (by linarith only [hCad_nn])]
    linarith only [hCad_nn]
  have halpha_le : opNorm (alphaConj (inducedHam I Λ) (r : ℂ) (onSitePauli hx u)) ≤ 2 := by
    simpa using opNorm_alphaConj_real_le_of_ad_bound hD (onSitePauli hx u) hCad_nn zero_le_one had hr_half
  unfold ckgJump
  rw [adFunc_ckgFilter_eq_smul_alphaConj hD ckgFilterConst r z (onSitePauli hx u)]
  unfold opNorm
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hckg_pos : 0 < ckgFilterConst := by
    unfold ckgFilterConst; positivity
  have hfilt : opNorm (adFunc (inducedHam I Λ) (fun k => ckgFilter ckgFilterConst k (z - 2 * r))
      (alphaConj (inducedHam I Λ) (r : ℂ) (onSitePauli hx u))) ≤ 2 * ckgFilterConst := by
    have h1 := opNorm_adFunc_ckgFilter_le hD ckgFilterConst (z - 2 * r)
      (alphaConj (inducedHam I Λ) (r : ℂ) (onSitePauli hx u))
    rw [abs_of_pos hckg_pos] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left halpha_le hckg_pos.le).trans_eq (by ring))
  calc
    Real.exp (-r * z + r ^ 2) * ‖adFunc _ _ _‖
      ≤ Real.exp (-r * z + r ^ 2) * (2 * ckgFilterConst) :=
        mul_le_mul_of_nonneg_left hfilt (Real.exp_pos _).le
    _ = 2 * ckgFilterConst * Real.exp (c₁ ^ 2) * Real.exp (-c₁ * |z|) := by
        rw [hr_rz, hr_sq, Real.exp_add]; ring

end NestedCommutator

/-! ### Section 3: Schatten helpers, Lipschitz `(eq:staticpoint)`, and filtered words -/

section SchattenAndPointwise

variable {n : Type*} [Fintype n]

lemma hsNorm_nonneg_21 (A : Matrix n n ℂ) : 0 ≤ hsNorm A := Real.sqrt_nonneg _

lemma hsNorm_sq_eq_sum_21 (A : Matrix n n ℂ) :
    (hsNorm A) ^ 2 = ∑ i : n, ∑ j : n, ‖A i j‖ ^ 2 := by
  have hre : Complex.re (Aᴴ * A).trace = ∑ i : n, ∑ j : n, ‖A i j‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Complex.mul_re, RCLike.star_def, Complex.conj_re, Complex.conj_im]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  unfold hsNorm; rw [hre, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]

lemma hsNorm_conjTranspose_21 (A : Matrix n n ℂ) : hsNorm Aᴴ = hsNorm A := by
  have hsq : (hsNorm Aᴴ) ^ 2 = (hsNorm A) ^ 2 := by
    rw [hsNorm_sq_eq_sum_21, hsNorm_sq_eq_sum_21, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      simp [Matrix.conjTranspose_apply]
  nlinarith only [hsq, hsNorm_nonneg_21 Aᴴ, hsNorm_nonneg_21 A]

lemma hsNorm_add_le_21 (A B : Matrix n n ℂ) : hsNorm (A + B) ≤ hsNorm A + hsNorm B := by
  have hsq : (hsNorm (A + B)) ^ 2 ≤ (hsNorm A + hsNorm B) ^ 2 := by
    let vA : EuclideanSpace ℂ (n × n) := WithLp.toLp 2 fun p => A p.1 p.2
    let vB : EuclideanSpace ℂ (n × n) := WithLp.toLp 2 fun p => B p.1 p.2
    have hv : ∀ X : Matrix n n ℂ, hsNorm X = ‖(WithLp.toLp 2 fun p : n × n => X p.1 p.2 :
        EuclideanSpace ℂ (n × n))‖ := by
      intro X
      have h : (hsNorm X) ^ 2 = ‖(WithLp.toLp 2 fun p : n × n => X p.1 p.2 :
          EuclideanSpace ℂ (n × n))‖ ^ 2 := by
        rw [hsNorm_sq_eq_sum_21, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have := congr_arg Real.sqrt h
      rwa [Real.sqrt_sq (hsNorm_nonneg_21 X), Real.sqrt_sq (norm_nonneg _)] at this
    have htri := norm_add_le vA vB
    have heq : vA + vB = WithLp.toLp 2 fun p : n × n => (A + B) p.1 p.2 := by ext ⟨i, j⟩; rfl
    rw [heq, ← hv (A + B), ← hv A, ← hv B] at htri
    exact pow_le_pow_left₀ (hsNorm_nonneg_21 _) htri 2
  nlinarith only [hsq, hsNorm_nonneg_21 (A + B), hsNorm_nonneg_21 A, hsNorm_nonneg_21 B]

lemma hsNorm_sub_le_21 (A B : Matrix n n ℂ) : hsNorm (A - B) ≤ hsNorm A + hsNorm B := by
  have hneg : hsNorm (-B) = hsNorm B := by
    have hsq : (hsNorm (-B)) ^ 2 = (hsNorm B) ^ 2 := by
      rw [hsNorm_sq_eq_sum_21, hsNorm_sq_eq_sum_21]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp
    nlinarith only [hsq, hsNorm_nonneg_21 (-B), hsNorm_nonneg_21 B]
  rw [sub_eq_add_neg, ← hneg]
  exact hsNorm_add_le_21 A (-B)

variable [DecidableEq n]

lemma hsNorm_mul_le_opNorm_mul_hsNorm_21 (A B : Matrix n n ℂ) :
    hsNorm (A * B) ≤ opNorm A * hsNorm B := by
  have hsq : (hsNorm (A * B)) ^ 2 ≤ (opNorm A * hsNorm B) ^ 2 := by
    have hL : (hsNorm (A * B)) ^ 2 =
        ∑ j : n, ‖Matrix.toEuclideanLin A (WithLp.toLp 2 fun i => B i j)‖ ^ 2 := by
      rw [hsNorm_sq_eq_sum_21, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [EuclideanSpace.norm_sq_eq]
      rfl
    have hR : (opNorm A * hsNorm B) ^ 2 =
        ∑ j : n, opNorm A ^ 2 * ‖(WithLp.toLp 2 fun i => B i j : EuclideanSpace ℂ n)‖ ^ 2 := by
      rw [mul_pow, hsNorm_sq_eq_sum_21, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [EuclideanSpace.norm_sq_eq]
    rw [hL, hR]
    refine Finset.sum_le_sum fun j _ => ?_
    have hstep := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin A).toContinuousLinearMap
      (WithLp.toLp 2 fun i => B i j)
    have hnormA : ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ = opNorm A :=
      (Matrix.l2_opNorm_def A).symm
    rw [hnormA] at hstep
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hstep 2
  have hmul : 0 ≤ opNorm A * hsNorm B := mul_nonneg (norm_nonneg A) (hsNorm_nonneg_21 B)
  nlinarith only [hsq, hsNorm_nonneg_21 (A * B), hmul]

lemma hsNorm_mul_le_hsNorm_mul_opNorm_21 (A B : Matrix n n ℂ) :
    hsNorm (A * B) ≤ hsNorm A * opNorm B := by
  calc hsNorm (A * B) = hsNorm (A * B)ᴴ := (hsNorm_conjTranspose_21 _).symm
    _ = hsNorm (Bᴴ * Aᴴ) := by rw [Matrix.conjTranspose_mul]
    _ ≤ opNorm Bᴴ * hsNorm Aᴴ := hsNorm_mul_le_opNorm_mul_hsNorm_21 Bᴴ Aᴴ
    _ = hsNorm A * opNorm B := by
        rw [hsNorm_conjTranspose_21, mul_comm]; unfold opNorm
        rw [show Bᴴ = star B from rfl, norm_star B]

/-- Partial isometry `V` for any matrix `S`: `opNorm V ≤ 1` and `trNorm S = Re Tr(V * S)`. -/
lemma exists_polar_contraction_21 (S : Matrix n n ℂ) :
    ∃ V : Matrix n n ℂ, opNorm V ≤ 1 ∧ trNorm S = Complex.re (V * S).trace := by
  have hpsd : (Sᴴ * S).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self S
  have hH : (Sᴴ * S).IsHermitian := hpsd.isHermitian
  let P : Matrix n n ℂ := cfc Real.sqrt (Sᴴ * S)
  let Pinv : Matrix n n ℂ := cfc (fun t : ℝ => if 0 < t then (Real.sqrt t)⁻¹ else 0) (Sᴴ * S)
  let W : Matrix n n ℂ := S * Pinv
  let V : Matrix n n ℂ := Wᴴ
  have hPinvH : Pinv.IsHermitian := cfc_isHermitian_poly hH _
  have hVW : V * W = cfc (fun t : ℝ => if 0 < t then (1 : ℝ) else 0) (Sᴴ * S) := by
    have h1 : V * W = Pinv * (Sᴴ * S) * Pinv := by
      simp only [V, W, Matrix.conjTranspose_mul, hPinvH.eq, Matrix.mul_assoc]
    rw [h1]
    have h2 : Pinv * (Sᴴ * S) = cfc (fun t : ℝ => (if 0 < t then (Real.sqrt t)⁻¹ else 0) * t) (Sᴴ * S) := by
      conv_lhs => arg 2; rw [← cfc_id_eq_poly hH]
      exact cfc_mul_cfc_poly hH _ _
    rw [h2, cfc_mul_cfc_poly hH]
    refine cfc_congr_eig_poly hH fun i => ?_
    have hi := hpsd.eigenvalues_nonneg i
    by_cases hpos : 0 < hH.eigenvalues i
    · simp only [hpos, ↓reduceIte]
      have hsq : Real.sqrt (hH.eigenvalues i) * Real.sqrt (hH.eigenvalues i) = hH.eigenvalues i :=
        Real.mul_self_sqrt hi
      have hne : Real.sqrt (hH.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hne]; linarith only [hsq]
    · simp [hpos]
  have hV_norm : opNorm V ≤ 1 := by
    have hW_norm : opNorm W ≤ 1 := by
      unfold opNorm; rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      rw [one_mul]
      have hsq : ‖Matrix.toEuclideanLin W v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        have hinner : inner ℂ (Matrix.toEuclideanLin W v) (Matrix.toEuclideanLin W v) =
            inner ℂ v (Matrix.toEuclideanLin (V * W) v) := by
          simp only [V, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
            Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, Matrix.mul_apply,
            Matrix.conjTranspose_apply]
          calc
            ∑ i : n, (∑ k : n, W i k * v k) * star (∑ j : n, W i j * v j)
              = ∑ i : n, ∑ j : n, ∑ k : n, star (v j) * (star (W i j) * W i k * v k) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [star_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun k _ => by simp only [star_mul']; ring
            _ = ∑ j : n, (∑ k : n, (∑ i : n, star (W i j) * W i k) * v k) * star (v j) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.sum_mul, Finset.sum_comm]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [Finset.sum_mul, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ => by ring
        have hre : ‖Matrix.toEuclideanLin W v‖ ^ 2 =
            Complex.re (inner ℂ v (Matrix.toEuclideanLin (V * W) v)) := by
          have := congr_arg Complex.re hinner
          simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
            Complex.ofReal_re] at this
          exact this
        rw [hre]
        have hcs : Complex.re (inner ℂ v (Matrix.toEuclideanLin (V * W) v)) ≤
            ‖v‖ * ‖Matrix.toEuclideanLin (V * W) v‖ :=
          (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
        have hVW_op : opNorm (V * W) ≤ 1 := by
          rw [hVW]
          refine opNorm_cfc_le_poly hH _ zero_le_one fun i => ?_
          split_ifs <;> norm_num
        have hVW_v : ‖Matrix.toEuclideanLin (V * W) v‖ ≤ ‖v‖ := by
          have h := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin (V * W)).toContinuousLinearMap v
          have hn : ‖(Matrix.toEuclideanLin (V * W)).toContinuousLinearMap‖ = opNorm (V * W) :=
            (Matrix.l2_opNorm_def _).symm
          rw [hn] at h
          exact h.trans ((mul_le_mul_of_nonneg_right hVW_op (norm_nonneg v)).trans (one_mul _).le)
        nlinarith only [hcs, hVW_v, norm_nonneg v]
      have hsqrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt
    rw [show V = Wᴴ from rfl, show opNorm Wᴴ = opNorm W from norm_star W]
    exact hW_norm
  have hVS : V * S = P := by
    have h1 : V * S = Pinv * (Sᴴ * S) := by
      simp only [V, W, Matrix.conjTranspose_mul, hPinvH.eq, Matrix.mul_assoc]
    rw [h1]
    have h2 : Pinv * (Sᴴ * S) = cfc (fun t : ℝ => (if 0 < t then (Real.sqrt t)⁻¹ else 0) * t) (Sᴴ * S) := by
      conv_lhs => arg 2; rw [← cfc_id_eq_poly hH]
      exact cfc_mul_cfc_poly hH _ _
    rw [h2]
    refine cfc_congr_eig_poly hH fun i => ?_
    have hi := hpsd.eigenvalues_nonneg i
    by_cases hpos : 0 < hH.eigenvalues i
    · simp only [hpos, ↓reduceIte]
      have hsq : Real.sqrt (hH.eigenvalues i) ^ 2 = hH.eigenvalues i :=
        Real.sq_sqrt hi
      have hne : Real.sqrt (hH.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hne]; exact hsq.symm
    · have h0 : hH.eigenvalues i = 0 := le_antisymm (not_lt.mp hpos) hi
      simp [h0]
  exact ⟨V, hV_norm, by rw [hVS]; rfl⟩

/-- Schatten ideal bound: `trNorm (A * M) ≤ opNorm A * trNorm M`. -/
lemma trNorm_mul_le_opNorm_mul_trNorm_21 (A M : Matrix n n ℂ) :
    trNorm (A * M) ≤ opNorm A * trNorm M := by
  obtain ⟨V, hV_norm, htr⟩ := exists_polar_contraction_21 (A * M)
  rw [htr, ← Matrix.mul_assoc]
  have h1 := trace_re_mul_le_opNorm_mul_trNorm (V * A) M
  have h2 : opNorm (V * A) ≤ opNorm A :=
    (norm_mul_le V A).trans ((mul_le_mul_of_nonneg_right hV_norm (norm_nonneg A)).trans (one_mul _).le)
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (trNorm_nonneg M))

/-- Schatten ideal bound: `trNorm (M * A) ≤ trNorm M * opNorm A`. -/
lemma trNorm_mul_le_trNorm_mul_opNorm_21 (M A : Matrix n n ℂ) :
    trNorm (M * A) ≤ trNorm M * opNorm A := by
  obtain ⟨V, hV_norm, htr⟩ := exists_polar_contraction_21 (M * A)
  rw [htr, ← Matrix.mul_assoc, Matrix.trace_mul_comm (V * M) A, ← Matrix.mul_assoc]
  have h1 := trace_re_mul_le_opNorm_mul_trNorm (A * V) M
  have h2 : opNorm (A * V) ≤ opNorm A :=
    (norm_mul_le A V).trans ((mul_le_mul_of_nonneg_left hV_norm (norm_nonneg A)).trans (mul_one _).le)
  exact h1.trans ((mul_le_mul_of_nonneg_right h2 (trNorm_nonneg M)).trans_eq (mul_comm _ _))

/-- `trNorm` is invariant under conjugate transpose (`trNorm Mᴴ = trNorm M`). -/
lemma trNorm_conjTranspose_21 (M : Matrix n n ℂ) : trNorm Mᴴ = trNorm M := by
  have hle : ∀ X : Matrix n n ℂ, trNorm Xᴴ ≤ trNorm X := by
    intro X
    obtain ⟨V, hV_norm, htr⟩ := exists_polar_contraction_21 Xᴴ
    rw [htr]
    have hre : Complex.re (V * Xᴴ).trace = Complex.re (Vᴴ * X).trace := by
      have hconj : star (V * Xᴴ).trace = (X * Vᴴ).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [Matrix.trace_mul_comm Vᴴ X, ← hconj]; simp
    rw [hre]
    have hVh : opNorm Vᴴ ≤ 1 := by
      unfold opNorm at hV_norm ⊢; rw [show Vᴴ = star V from rfl, norm_star]; exact hV_norm
    exact (trace_re_mul_le_opNorm_mul_trNorm Vᴴ X).trans
      ((mul_le_mul_of_nonneg_right hVh (trNorm_nonneg X)).trans (one_mul _).le)
  exact le_antisymm (hle M) (by simpa [Matrix.conjTranspose_conjTranspose] using hle Mᴴ)

/-- `adMat D` commutes with `adFunc D f`. -/
lemma adMat_adFunc_21 {D : Matrix n n ℂ} (hD : D.IsHermitian) (f : ℝ → ℝ) (A : Matrix n n ℂ) :
    adMat D (adFunc D f A) = adFunc D f (adMat D A) := by
  let U : Matrix n n ℂ := hD.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := unitary_conj_mul_self_21 hD.eigenvectorUnitary
  have hspec : D = U * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Function.comp_def, Matrix.star_eq_conjTranspose] using hD.spectral_theorem
  have had_spec : ∀ X : Matrix n n ℂ, adMat D X =
      U * (Matrix.of fun i j => ((hD.eigenvalues i - hD.eigenvalues j : ℝ) : ℂ) * (Uᴴ * X * U) i j) * Uᴴ := by
    intro X
    simpa [pow_one] using adMat_iter_spectral hD X 1
  rw [had_spec (adFunc D f A), had_spec A]
  simp only [adFunc, hD, ↓reduceDIte]
  let M1 : Matrix n n ℂ := Matrix.of fun i j =>
    (f (hD.eigenvalues i - hD.eigenvalues j) : ℂ) * (Uᴴ * A * U) i j
  let M2 : Matrix n n ℂ := Matrix.of fun i j =>
    ((hD.eigenvalues i - hD.eigenvalues j : ℝ) : ℂ) * (Uᴴ * A * U) i j
  have hconj1 : Uᴴ * (U * M1 * Uᴴ) * U = M1 := by
    calc Uᴴ * (U * M1 * Uᴴ) * U = (Uᴴ * U) * M1 * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = M1 := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
  have hconj2 : Uᴴ * (U * M2 * Uᴴ) * U = M2 := by
    calc Uᴴ * (U * M2 * Uᴴ) * U = (Uᴴ * U) * M2 * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = M2 := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
  change U * (Matrix.of fun i j => ((hD.eigenvalues i - hD.eigenvalues j : ℝ) : ℂ) *
      (Uᴴ * (U * M1 * Uᴴ) * U) i j) * Uᴴ =
    U * (Matrix.of fun i j => (f (hD.eigenvalues i - hD.eigenvalues j) : ℂ) *
      (Uᴴ * (U * M2 * Uᴴ) * U) i j) * Uᴴ
  rw [hconj1, hconj2]
  congr 1; congr 1; ext i j
  simp only [M1, M2, Matrix.of_apply]; ring

/-- Lipschitz bound in `v` for `v ↦ α_{iv}(A)`:
`opNorm (α_{iv₁}(A) - α_{iv₂}(A)) ≤ opNorm (adMat D A) * |v₁ - v₂|`. -/
lemma opNorm_alphaConj_imag_sub_le {D : Matrix n n ℂ} (hD : D.IsHermitian)
    (A : Matrix n n ℂ) (v₁ v₂ : ℝ) :
    opNorm (alphaConj D (Complex.I * (v₁ : ℂ)) A - alphaConj D (Complex.I * (v₂ : ℂ)) A) ≤
      opNorm (adMat D A) * |v₁ - v₂| := by
  let U : Matrix n n ℂ := hD.eigenvectorUnitary
  let ev := hD.eigenvalues
  let B := Uᴴ * A * U
  let g (v : ℝ) : Matrix n n ℂ := alphaConj D (Complex.I * (v : ℂ)) A
  let g' (v : ℝ) : Matrix n n ℂ := Complex.I • alphaConj D (Complex.I * (v : ℂ)) (adMat D A)
  have hderiv : ∀ v : ℝ, HasDerivAt g (g' v) v := by
    intro v
    have hsum_g : ∀ t : ℝ, g t =
        U * (∑ i : n, ∑ j : n,
          (Complex.exp (Complex.I * (t : ℂ) * ((ev i - ev j : ℝ) : ℂ)) * B i j) •
            Matrix.single i j (1 : ℂ)) * Uᴴ := by
      intro t
      dsimp only [g]
      rw [alphaConj_spectral hD (Complex.I * (t : ℂ)) A]
      congr 1; congr 1; ext a b
      simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp [Matrix.single, U, ev, B]
        · intro j _ hjb; simp [Matrix.single, hjb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hia; refine Finset.sum_eq_zero fun j _ => ?_; simp [Matrix.single, hia]
      · intro h; exact absurd (Finset.mem_univ _) h
    let conjCLM : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun X : Matrix n n ℂ => U * X * Uᴴ
           map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
           map_smul' := fun (c : ℂ) X => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl } :
          Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)).restrictScalars ℝ
    have hinner : HasDerivAt
        (fun t : ℝ => ∑ i : n, ∑ j : n,
          (Complex.exp (Complex.I * (t : ℂ) * ((ev i - ev j : ℝ) : ℂ)) * B i j) •
            Matrix.single i j (1 : ℂ))
        (∑ i : n, ∑ j : n,
          (Complex.I * ((ev i - ev j : ℝ) : ℂ) *
            Complex.exp (Complex.I * (v : ℂ) * ((ev i - ev j : ℝ) : ℂ)) * B i j) •
            Matrix.single i j (1 : ℂ)) v := by
      refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
      have h1 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ) * ((ev i - ev j : ℝ) : ℂ))
          (Complex.I * 1 * ((ev i - ev j : ℝ) : ℂ)) v :=
        ((Complex.ofRealCLM.hasDerivAt (x := v)).const_mul Complex.I).mul_const _
      have h2 := h1.cexp
      have h3 := (h2.mul_const (B i j)).smul_const (Matrix.single i j (1 : ℂ))
      convert h3 using 1
      congr 1; ring
    have hcomp : HasDerivAt g (conjCLM (∑ i : n, ∑ j : n,
        (Complex.I * ((ev i - ev j : ℝ) : ℂ) *
          Complex.exp (Complex.I * (v : ℂ) * ((ev i - ev j : ℝ) : ℂ)) * B i j) •
          Matrix.single i j (1 : ℂ))) v := by
      have hc := conjCLM.hasFDerivAt.comp_hasDerivAt v hinner
      have hge : g = (⇑conjCLM) ∘ fun (t : ℝ) => ∑ i : n, ∑ j : n,
          (Complex.exp (Complex.I * (t : ℂ) * ((ev i - ev j : ℝ) : ℂ)) * B i j) •
            Matrix.single i j (1 : ℂ) := funext hsum_g
      rwa [← hge] at hc
    convert hcomp using 1
    change g' v = U * (∑ i : n, ∑ j : n,
        (Complex.I * ((ev i - ev j : ℝ) : ℂ) *
          Complex.exp (Complex.I * (v : ℂ) * ((ev i - ev j : ℝ) : ℂ)) * B i j) •
          Matrix.single i j (1 : ℂ)) * Uᴴ
    dsimp only [g']
    let M_ad : Matrix n n ℂ := Matrix.of fun i j => ((ev i - ev j : ℝ) : ℂ) * B i j
    have had1 : adMat D A = U * M_ad * Uᴴ := by
      simpa [pow_one, U, ev, B, M_ad] using adMat_iter_spectral hD A 1
    rw [alphaConj_spectral hD (Complex.I * (v : ℂ)) (adMat D A), ← Matrix.smul_mul, ← Matrix.mul_smul]
    have hU2 : Uᴴ * U = 1 := unitary_conj_mul_self_21 hD.eigenvectorUnitary
    have hconjB : Uᴴ * adMat D A * U = M_ad := by
      rw [had1]
      calc Uᴴ * (U * M_ad * Uᴴ) * U = (Uᴴ * U) * M_ad * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = M_ad := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
    congr 1; congr 1; ext a b
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.sum_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp only [Matrix.single, Matrix.of_apply, and_self, ↓reduceIte, mul_one]
        change Complex.I * (Complex.exp (Complex.I * (v : ℂ) * ((ev a - ev b : ℝ) : ℂ)) *
          (Uᴴ * adMat D A * U) a b) = _
        rw [hconjB]; simp only [M_ad, Matrix.of_apply]; ring
      · intro j _ hjb; simp [Matrix.single, hjb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hia; refine Finset.sum_eq_zero fun j _ => ?_; simp [Matrix.single, hia]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hbound : ∀ v ∈ Set.univ, ‖g' v‖ ≤ opNorm (adMat D A) := by
    intro v _
    dsimp only [g']
    rw [norm_smul, Complex.norm_I, one_mul]
    exact (opNorm_alphaConj_imag hD v (adMat D A)).le
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := g') (s := Set.univ) (fun v _ => (hderiv v).hasDerivWithinAt) hbound
    convex_univ (Set.mem_univ v₂) (Set.mem_univ v₁)
  simpa [g, Real.dist_eq, opNorm] using hmvt

/-- Lipschitz bound in `z` for `z ↦ adFunc D (ckgFilter c₀ · z) A`:
`opNorm (J(z₁) - J(z₂)) ≤ √2 * |c₀| * opNorm A * |z₁ - z₂|`. -/
lemma opNorm_adFunc_ckgFilter_sub_le {D : Matrix n n ℂ} (hD : D.IsHermitian)
    (c₀ : ℝ) (A : Matrix n n ℂ) (z₁ z₂ : ℝ) :
    opNorm (adFunc D (fun k => ckgFilter c₀ k z₁) A - adFunc D (fun k => ckgFilter c₀ k z₂) A) ≤
      Real.sqrt 2 * |c₀| * opNorm A * |z₁ - z₂| := by
  rw [adFunc_ckgFilter_eq_integral hD c₀ z₁ A, adFunc_ckgFilter_eq_integral hD c₀ z₂ A, ← smul_sub]
  have hint : ∀ z : ℝ, Integrable (fun t : ℝ =>
      (Complex.exp (-(t : ℂ) ^ 2 - Complex.I * (z : ℂ) * (t : ℂ))) •
        alphaConj D (Complex.I * (t : ℂ)) A) := by
    intro z
    have hcont : Continuous (fun t : ℝ =>
        (Complex.exp (-(t : ℂ) ^ 2 - Complex.I * (z : ℂ) * (t : ℂ))) •
          alphaConj D (Complex.I * (t : ℂ)) A) := by
      refine Continuous.smul (Complex.continuous_exp.comp (by fun_prop)) ?_
      have hspec_fun : (fun t : ℝ => alphaConj D (Complex.I * (t : ℂ)) A) =
          fun t : ℝ => (hD.eigenvectorUnitary : Matrix n n ℂ) *
            (∑ i : n, ∑ j : n,
              (Complex.exp (Complex.I * (t : ℂ) * ((hD.eigenvalues i - hD.eigenvalues j : ℝ) : ℂ)) *
                ((hD.eigenvectorUnitary : Matrix n n ℂ)ᴴ * A *
                  (hD.eigenvectorUnitary : Matrix n n ℂ)) i j) • Matrix.single i j (1 : ℂ)) *
            (hD.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
        funext t
        rw [alphaConj_spectral hD (Complex.I * (t : ℂ)) A]
        congr 1; congr 1; ext a b
        simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp [Matrix.single]
          · intro j _ hjb; simp [Matrix.single, hjb]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i _ hia; refine Finset.sum_eq_zero fun j _ => ?_; simp [Matrix.single, hia]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hspec_fun]
      refine (continuous_const.mul (continuous_finsetSum _ fun i _ =>
        continuous_finsetSum _ fun j _ => Continuous.smul
          ((Complex.continuous_exp.comp (by fun_prop)).mul continuous_const)
          continuous_const)).mul continuous_const
    have hdom : Integrable (fun t : ℝ => Real.exp (-t ^ 2) * opNorm A) :=
      ((integrable_exp_neg_mul_sq zero_lt_one).congr
        (Filter.Eventually.of_forall fun t => by simp)).mul_const _
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_smul, Complex.norm_exp, show (-(t : ℂ) ^ 2 - Complex.I * (z : ℂ) * (t : ℂ)).re = -t ^ 2 by simp [sq]]
    exact (congr_arg (Real.exp (-t ^ 2) * ·) (opNorm_alphaConj_imag hD t A)).le
  rw [← integral_sub (hint z₁) (hint z₂)]
  unfold opNorm
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos)]
  have hexp_diff : ∀ t : ℝ,
      ‖Complex.exp (-(t : ℂ) ^ 2 - Complex.I * (z₁ : ℂ) * (t : ℂ)) -
        Complex.exp (-(t : ℂ) ^ 2 - Complex.I * (z₂ : ℂ) * (t : ℂ))‖ ≤
        Real.exp (-(1 / 2 : ℝ) * t ^ 2) * |z₁ - z₂| := by
    intro t
    have hfac :
        Complex.exp (-(t : ℂ) ^ 2 - Complex.I * (z₁ : ℂ) * (t : ℂ)) -
          Complex.exp (-(t : ℂ) ^ 2 - Complex.I * (z₂ : ℂ) * (t : ℂ)) =
        Complex.exp (-(t : ℂ) ^ 2) *
          (Complex.exp (-(Complex.I * (z₁ : ℂ) * (t : ℂ))) -
            Complex.exp (-(Complex.I * (z₂ : ℂ) * (t : ℂ)))) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]; congr 2
    rw [hfac, norm_mul, Complex.norm_exp, show (-(t : ℂ) ^ 2).re = -t ^ 2 by simp [sq]]
    have hmvt :
        ‖Complex.exp (-(Complex.I * (z₁ : ℂ) * (t : ℂ))) -
          Complex.exp (-(Complex.I * (z₂ : ℂ) * (t : ℂ)))‖ ≤ |t| * |z₁ - z₂| := by
      have hderiv : ∀ s : ℝ, HasDerivAt (fun u : ℝ => Complex.exp (-(Complex.I * (u : ℂ) * (t : ℂ))))
          (Complex.exp (-(Complex.I * (s : ℂ) * (t : ℂ))) * (-(Complex.I * 1 * (t : ℂ)))) s := by
        intro s
        have h1 : HasDerivAt (fun u : ℝ => -(Complex.I * (u : ℂ) * (t : ℂ)))
            (-(Complex.I * 1 * (t : ℂ))) s :=
          (((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I).mul_const (t : ℂ)).neg
        exact h1.cexp
      have hbd : ∀ s : ℝ, s ∈ Set.univ →
          ‖Complex.exp (-(Complex.I * (s : ℂ) * (t : ℂ))) * (-(Complex.I * 1 * (t : ℂ)))‖ ≤ |t| := by
        intro s _
        rw [norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_I, norm_one, Complex.norm_real,
          Real.norm_eq_abs, one_mul, one_mul, Complex.norm_exp]
        have hre : (-(Complex.I * (s : ℂ) * (t : ℂ))).re = 0 := by simp
        rw [hre, Real.exp_zero, one_mul]
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s _ => (hderiv s).hasDerivWithinAt) hbd convex_univ (Set.mem_univ z₂) (Set.mem_univ z₁)
      simpa [Real.dist_eq] using h
    have h1 : |t| ≤ Real.exp ((1 / 2 : ℝ) * t ^ 2) := by
      have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
      have hnn : 0 ≤ (|t| - 1) ^ 2 := sq_nonneg _
      have h2 : |t| ≤ (1 / 2 : ℝ) * t ^ 2 + 1 := by nlinarith only [hsq, hnn]
      exact h2.trans (Real.add_one_le_exp ((1 / 2 : ℝ) * t ^ 2))
    calc Real.exp (-t ^ 2) * ‖_‖
        ≤ Real.exp (-t ^ 2) * (|t| * |z₁ - z₂|) :=
          mul_le_mul_of_nonneg_left hmvt (Real.exp_pos _).le
      _ ≤ Real.exp (-t ^ 2) * (Real.exp ((1 / 2 : ℝ) * t ^ 2) * |z₁ - z₂|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) (Real.exp_pos _).le
      _ = Real.exp (-(1 / 2 : ℝ) * t ^ 2) * |z₁ - z₂| := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hpt : ∀ t : ℝ,
      ‖(Complex.exp (-(t : ℂ) ^ 2 - Complex.I * (z₁ : ℂ) * (t : ℂ))) •
          alphaConj D (Complex.I * (t : ℂ)) A -
        (Complex.exp (-(t : ℂ) ^ 2 - Complex.I * (z₂ : ℂ) * (t : ℂ))) •
          alphaConj D (Complex.I * (t : ℂ)) A‖ ≤
        Real.exp (-(1 / 2 : ℝ) * t ^ 2) * (‖A‖ * |z₁ - z₂|) := by
    intro t
    rw [← sub_smul, norm_smul]
    have hnorm := opNorm_alphaConj_imag hD t A
    unfold opNorm at hnorm
    rw [hnorm]
    have h := mul_le_mul_of_nonneg_right (hexp_diff t) (norm_nonneg A)
    linarith only [h]
  have hint_dom : Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2) * (‖A‖ * |z₁ - z₂|)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).mul_const _
  have hgauss_half : ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * t ^ 2) = Real.sqrt 2 * Real.sqrt Real.pi := by
    have hg := integral_gaussian (1 / 2 : ℝ)
    rw [show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring, Real.sqrt_mul zero_le_two] at hg
    simpa [neg_mul] using hg
  have hnorm_int :
      ‖∫ t : ℝ, (Complex.exp (-(t : ℂ) ^ 2 - Complex.I * (z₁ : ℂ) * (t : ℂ))) •
          alphaConj D (Complex.I * (t : ℂ)) A -
        (Complex.exp (-(t : ℂ) ^ 2 - Complex.I * (z₂ : ℂ) * (t : ℂ))) •
          alphaConj D (Complex.I * (t : ℂ)) A‖ ≤
      Real.sqrt 2 * Real.sqrt Real.pi * (‖A‖ * |z₁ - z₂|) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      hint_dom (Filter.Eventually.of_forall hpt)).trans_eq ?_
    rw [integral_mul_const, hgauss_half]
  calc |c₀| / Real.sqrt Real.pi * ‖∫ t : ℝ, _‖
      ≤ |c₀| / Real.sqrt Real.pi * (Real.sqrt 2 * Real.sqrt Real.pi * (‖A‖ * |z₁ - z₂|)) :=
        mul_le_mul_of_nonneg_left hnorm_int (by positivity)
    _ = Real.sqrt 2 * |c₀| * ‖A‖ * |z₁ - z₂| := by
        field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

end SchattenAndPointwise

section FilteredWords

lemma onSitePauli_isHermitian_21 {d q : ℕ} {Λ : Finset (Site d)} {x : Site d} (hx : x ∈ Λ)
    (u : Fin (4 ^ q)) : (onSitePauli hx u).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, onSitePauli, Matrix.of_apply]
  have hiff : (∀ i : Λ, i.1 ≠ x → b i = a i) ↔ (∀ i : Λ, i.1 ≠ x → a i = b i) :=
    ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩
  by_cases hcond : ∀ i : Λ, i.1 ≠ x → a i = b i
  · rw [ite_eq_left_iff.mpr (fun hn => absurd (hiff.mpr hcond) hn),
      ite_eq_left_iff.mpr (fun hn => absurd hcond hn)]
    have h := congr_fun (congr_fun (pauliQ_isHermitian_local q u).eq (a ⟨x, hx⟩)) (b ⟨x, hx⟩)
    simpa [Matrix.conjTranspose_apply] using h
  · rw [ite_eq_right_iff.mpr (fun h => absurd (hiff.mp h) hcond),
      ite_eq_right_iff.mpr (fun h => absurd h hcond), star_zero]

lemma opNorm_onSitePauli_le_one {d q : ℕ} {Λ : Finset (Site d)} {x : Site d} (hx : x ∈ Λ)
    (u : Fin (4 ^ q)) : opNorm (onSitePauli hx u) ≤ 1 := by
  obtain ⟨P, hP_eq, hP_norm⟩ := onSitePauli_eq_embedOp_21 hx u
  rw [hP_eq]
  exact (opNorm_embedOp_le_21 _ P).trans hP_norm

lemma opNorm_adMat_onSitePauli_le {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    (Λ : Finset (Site d)) {x : Site d} (hx : x ∈ Λ) (u : Fin (4 ^ q)) :
    opNorm (adMat (inducedHam I Λ) (onSitePauli hx u)) ≤ 2 * J := by
  obtain ⟨P, hP_eq, hP_norm⟩ := onSitePauli_eq_embedOp_21 hx u
  rw [hP_eq]
  obtain ⟨L, hL_eq, _, hL_wt⟩ := adMat_embedOp_decomp I Λ (Finset.singleton_subset_iff.mpr hx) P
  rw [hL_eq]
  refine (opNorm_evalDecomp_le L).trans (hL_wt.trans ?_)
  simp only [Finset.card_singleton, Nat.cast_one, mul_one]
  have hJ := I.hJ
  exact (mul_le_mul_of_nonneg_left hP_norm (by positivity)).trans (mul_one _).le

private lemma continuous_ckgBCoupling_hsNormSq {n : Type*} [Fintype n] [DecidableEq n]
    {D u : Matrix n n ℂ} (hD : D.IsHermitian) (Y : Matrix n n ℂ) :
    Continuous (fun p : ℝ × ℝ => (hsNorm (ckgBCoupling D u p.1 p.2 Y)) ^ 2) := by
  let U : Matrix n n ℂ := hD.eigenvectorUnitary
  let ev := hD.eigenvalues
  let B0 := Uᴴ * u * U
  have hU2 : Uᴴ * U = 1 := unitary_conj_mul_self_21 hD.eigenvectorUnitary
  have hfun : (fun p : ℝ × ℝ => (hsNorm (ckgBCoupling D u p.1 p.2 Y)) ^ 2) =
      fun p => ∑ a : n, ∑ b : n, ‖(ckgBCoupling D u p.1 p.2 Y) a b‖ ^ 2 :=
    funext fun p => hsNorm_sq_eq_sum_21 _
  rw [hfun]
  refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
  have hcont_entry : Continuous (fun p : ℝ × ℝ => (ckgBCoupling D u p.1 p.2 Y) a b) := by
    have hL_ent : ∀ (c d : n) (p : ℝ × ℝ),
        (alphaConj D (Complex.I * (p.1 : ℂ)) (adFunc D (fun k => ckgFilter ckgFilterConst k p.2) u)) c d =
        ∑ i : n, ∑ j : n,
          U c i * (Complex.exp (Complex.I * (p.1 : ℂ) * ((ev i - ev j : ℝ) : ℂ)) *
            (ckgFilter ckgFilterConst (ev i - ev j) p.2 : ℂ) * B0 i j) * Uᴴ j d := by
      intro c d p
      rw [alphaConj_spectral hD (Complex.I * (p.1 : ℂ))]
      simp only [adFunc, hD, ↓reduceDIte]
      let M : Matrix n n ℂ := Matrix.of fun i j =>
        (ckgFilter ckgFilterConst (ev i - ev j) p.2 : ℂ) * B0 i j
      have hconj : Uᴴ * (U * M * Uᴴ) * U = M := by
        calc Uᴴ * (U * M * Uᴴ) * U = (Uᴴ * U) * M * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
          _ = M := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
      change (U * (Matrix.of fun i j => Complex.exp (Complex.I * (p.1 : ℂ) * ((ev i - ev j : ℝ) : ℂ)) *
          (Uᴴ * (U * M * Uᴴ) * U) i j) * Uᴴ) c d = _
      rw [hconj]
      simp only [M, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hR_ent : ∀ (c d : n) (p : ℝ × ℝ),
        (alphaConj D (Complex.I * (p.1 : ℂ) + (1 / 2 : ℂ))
          (adFunc D (fun k => ckgFilter ckgFilterConst k p.2) u)) c d =
        ((Real.exp ((1 / 2 : ℝ) * p.2 + (1 / 2 : ℝ) ^ 2) : ℝ) : ℂ) *
          (alphaConj D (Complex.I * (p.1 : ℂ))
            (adFunc D (fun k => ckgFilter ckgFilterConst k (p.2 + 1)) u)) c d := by
      intro c d p
      have h1 : alphaConj D (Complex.I * (p.1 : ℂ) + (1 / 2 : ℂ))
            (adFunc D (fun k => ckgFilter ckgFilterConst k p.2) u) =
          alphaConj D (Complex.I * (p.1 : ℂ))
            (alphaConj D ((1 / 2 : ℝ) : ℂ) (adFunc D (fun k => ckgFilter ckgFilterConst k p.2) u)) := by
        rw [alphaConj_add hD]; push_cast; rfl
      rw [h1, alphaConj_adFunc_ckgFilter hD ckgFilterConst (1 / 2 : ℝ) p.2 u]
      have hsmul : ∀ (s : ℂ) (M : Matrix n n ℂ),
          alphaConj D (Complex.I * (p.1 : ℂ)) (s • M) = s • alphaConj D (Complex.I * (p.1 : ℂ)) M := by
        intro s M; unfold alphaConj; rw [Matrix.mul_smul, Matrix.smul_mul]
      rw [hsmul, show p.2 + 2 * (1 / 2 : ℝ) = p.2 + 1 by ring]; rfl
    let fL (c d : n) (p : ℝ × ℝ) : ℂ :=
      ∑ i : n, ∑ j : n,
        U c i * (Complex.exp (Complex.I * (p.1 : ℂ) * ((ev i - ev j : ℝ) : ℂ)) *
          (ckgFilter ckgFilterConst (ev i - ev j) p.2 : ℂ) * B0 i j) * Uᴴ j d
    have hcont_fL : ∀ c d : n, Continuous (fL c d) := by
      intro c d
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
      have hc1 : Continuous (fun p : ℝ × ℝ =>
          Complex.exp (Complex.I * (p.1 : ℂ) * ((ev i - ev j : ℝ) : ℂ))) :=
        Complex.continuous_exp.comp
          ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul continuous_const)
      have hc2 : Continuous (fun p : ℝ × ℝ => (ckgFilter ckgFilterConst (ev i - ev j) p.2 : ℂ)) :=
        Complex.continuous_ofReal.comp
          (continuous_const.mul (Real.continuous_exp.comp
            ((((continuous_snd.sub continuous_const).pow 2).neg).div_const 4)))
      exact (continuous_const.mul ((hc1.mul hc2).mul continuous_const)).mul continuous_const
    have hmat_ent : ∀ p : ℝ × ℝ, (ckgBCoupling D u p.1 p.2 Y) a b =
        (∑ c : n, fL a c p * Y c b) -
        (∑ c : n, Y a c * (((Real.exp ((1 / 2 : ℝ) * p.2 + (1 / 2 : ℝ) ^ 2) : ℝ) : ℂ) *
          fL c b (p.1, p.2 + 1))) := fun p => by
      change (alphaConj D (Complex.I * (p.1 : ℂ))
          (adFunc D (fun k => ckgFilter ckgFilterConst k p.2) u) * Y -
        Y * alphaConj D (Complex.I * (p.1 : ℂ) + (1 / 2 : ℂ))
          (adFunc D (fun k => ckgFilter ckgFilterConst k p.2) u)) a b = _
      rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
      congr 1
      · refine Finset.sum_congr rfl fun c _ => by rw [hL_ent a c p]
      · refine Finset.sum_congr rfl fun c _ => by rw [hR_ent c b p, hL_ent c b (p.1, p.2 + 1)]
    simp_rw [hmat_ent]
    have hshift : Continuous (fun p : ℝ × ℝ => (p.1, p.2 + 1)) :=
      continuous_fst.prodMk (continuous_snd.add continuous_const)
    exact (continuous_finsetSum _ fun c _ => (hcont_fL a c).mul continuous_const).sub
      (continuous_finsetSum _ fun c _ => continuous_const.mul
        ((Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp ((continuous_const.mul continuous_snd).add continuous_const))).mul
          ((hcont_fL c b).comp hshift)))
  exact hcont_entry.norm.pow 2

lemma ckgB_integrable_21 {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    (Λ : Finset (Site d)) {x : Site d} (hx : x ∈ Λ) (u : Fin (4 ^ q)) (Y : Op d q Λ) :
    Integrable (fun p : ℝ × ℝ => ckgMuDensity p * (hsNorm (ckgB (inducedHam I Λ) hx u p.1 p.2 Y)) ^ 2) := by
  let D := inducedHam I Λ
  have hD : D.IsHermitian := inducedHam_isHermitian_21 I Λ
  have hckg_pos : 0 < ckgFilterConst := by unfold ckgFilterConst; positivity
  have hcont : Continuous (fun p : ℝ × ℝ =>
      ckgMuDensity p * (hsNorm (ckgB D hx u p.1 p.2 Y)) ^ 2) := by
    have hmu : Continuous ckgMuDensity := by
      unfold ckgMuDensity ckgGamma
      refine Continuous.mul (Real.continuous_exp.comp (by fun_prop))
        (Continuous.inv₀ (Real.continuous_cosh.comp (continuous_const.mul continuous_fst))
          fun p => (Real.cosh_pos _).ne')
    exact hmu.mul (continuous_ckgBCoupling_hsNormSq hD Y)
  let C_Y : ℝ := 2 * (2 * ckgFilterConst * hsNorm Y) ^ 2
  have hdom_v : Integrable (fun v : ℝ => (Real.cosh (2 * Real.pi * v))⁻¹) := by
    have h1 : Integrable (fun v : ℝ => 2 * Real.exp (-(2 * Real.pi) * |v|)) := by
      have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
      have hio : IntegrableOn (fun v : ℝ => Real.exp (-(2 * Real.pi) * v)) (Set.Ioi (0 : ℝ)) :=
        integrableOn_exp_mul_Ioi (by linarith only [hpos]) 0
      have hiic : IntegrableOn (fun v : ℝ => Real.exp ((2 * Real.pi) * v)) (Set.Iic (0 : ℝ)) :=
        integrableOn_exp_mul_Iic hpos 0
      have hboth : Integrable (fun v : ℝ => Real.exp (-(2 * Real.pi) * |v|)) := by
        rw [← integrableOn_univ, show (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 from Set.Iic_union_Ioi.symm,
          integrableOn_union]
        refine ⟨hiic.congr_fun (fun v hv => ?_) measurableSet_Iic,
          hio.congr_fun (fun v hv => ?_) measurableSet_Ioi⟩
        · dsimp only; rw [abs_of_nonpos hv]; ring_nf
        · dsimp only; rw [abs_of_pos hv]
      exact hboth.const_mul 2
    refine h1.mono' (by fun_prop) (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
    have hcosh : Real.exp (2 * Real.pi * |v|) / 2 ≤ Real.cosh (2 * Real.pi * v) := by
      rw [Real.cosh_eq]
      by_cases hv : 0 ≤ v
      · rw [abs_of_nonneg hv]; linarith only [Real.exp_pos (-(2 * Real.pi * v))]
      · rw [abs_of_neg (not_le.mp hv)]
        have heq : -(2 * Real.pi * v) = 2 * Real.pi * (-v) := by ring
        rw [heq]; linarith only [Real.exp_pos (2 * Real.pi * v)]
    rw [inv_le_iff_one_le_mul₀ (Real.cosh_pos _)]
    calc (1 : ℝ) = 2 * Real.exp (-(2 * Real.pi) * |v|) * (Real.exp (2 * Real.pi * |v|) / 2) := by
            rw [show -(2 * Real.pi) * |v| = -(2 * Real.pi * |v|) by ring, Real.exp_neg]
            field_simp [(Real.exp_pos _).ne']
      _ ≤ 2 * Real.exp (-(2 * Real.pi) * |v|) * Real.cosh (2 * Real.pi * v) :=
            mul_le_mul_of_nonneg_left hcosh (by positivity)
  have hdom_z : Integrable (fun z : ℝ =>
      C_Y * (1 + Real.exp (z + 1 / 2)) * ckgGamma z) := by
    have h1 : Integrable (fun z : ℝ => ckgGamma z) := by
      unfold ckgGamma
      have hg := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_add_right (1 : ℝ)
      refine hg.congr (Filter.Eventually.of_forall fun z => ?_)
      dsimp only [Function.comp_def]; congr 1; ring
    have h2 : Integrable (fun z : ℝ => Real.exp (z + 1 / 2) * ckgGamma z) := by
      unfold ckgGamma
      have hg := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_add_right (0 : ℝ)
      refine (hg.const_mul (Real.exp (0 : ℝ))).congr (Filter.Eventually.of_forall fun z => ?_)
      dsimp only [Function.comp_def]
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hsum := h1.add h2
    refine (hsum.const_mul C_Y).congr (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [Pi.add_apply]; ring
  have hprod : Integrable (fun p : ℝ × ℝ =>
      (Real.cosh (2 * Real.pi * p.1))⁻¹ * (C_Y * (1 + Real.exp (p.2 + 1 / 2)) * ckgGamma p.2)) :=
    hdom_v.mul_prod hdom_z
  refine hprod.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  have hmu_pos : 0 < ckgMuDensity p := mul_pos (ckgGamma_pos p.2) (inv_pos.mpr (Real.cosh_pos _))
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hmu_pos.le (sq_nonneg _))]
  have hJ1 : opNorm (alphaConj D (Complex.I * (p.1 : ℂ)) (ckgJump D hx u p.2)) ≤ ckgFilterConst := by
    rw [opNorm_alphaConj_imag hD]
    have h := opNorm_adFunc_ckgFilter_le hD ckgFilterConst p.2 (onSitePauli hx u)
    rw [abs_of_pos hckg_pos] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (opNorm_onSitePauli_le_one hx u) hckg_pos.le).trans (mul_one _).le)
  have hJ2 : opNorm (alphaConj D (Complex.I * (p.1 : ℂ) + (1 / 2 : ℂ)) (ckgJump D hx u p.2)) ≤
      Real.exp ((1 / 2 : ℝ) * p.2 + (1 / 2 : ℝ) ^ 2) * ckgFilterConst := by
    have h1 : alphaConj D (Complex.I * (p.1 : ℂ) + (1 / 2 : ℂ)) (ckgJump D hx u p.2) =
        ((Real.exp ((1 / 2 : ℝ) * p.2 + (1 / 2 : ℝ) ^ 2) : ℝ) : ℂ) •
          alphaConj D (Complex.I * (p.1 : ℂ)) (ckgJump D hx u (p.2 + 1)) := by
      have ha : alphaConj D (Complex.I * (p.1 : ℂ) + (1 / 2 : ℂ)) (ckgJump D hx u p.2) =
          alphaConj D (Complex.I * (p.1 : ℂ)) (alphaConj D ((1 / 2 : ℝ) : ℂ) (ckgJump D hx u p.2)) := by
        rw [alphaConj_add hD]; push_cast; rfl
      rw [ha]; unfold ckgJump
      rw [alphaConj_adFunc_ckgFilter hD ckgFilterConst (1 / 2 : ℝ) p.2 (onSitePauli hx u)]
      have hsmul : ∀ (c : ℂ) (M : Op d q Λ),
          alphaConj D (Complex.I * (p.1 : ℂ)) (c • M) = c • alphaConj D (Complex.I * (p.1 : ℂ)) M := by
        intro c M; unfold alphaConj; rw [Matrix.mul_smul, Matrix.smul_mul]
      rw [hsmul]
      have hp2 : p.2 + 2 * (1 / 2 : ℝ) = p.2 + 1 := by ring
      rw [hp2]
    rw [h1]
    unfold opNorm
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h2 : opNorm (alphaConj D (Complex.I * (p.1 : ℂ)) (ckgJump D hx u (p.2 + 1))) ≤ ckgFilterConst := by
      rw [opNorm_alphaConj_imag hD]
      have h := opNorm_adFunc_ckgFilter_le hD ckgFilterConst (p.2 + 1) (onSitePauli hx u)
      rw [abs_of_pos hckg_pos] at h
      exact h.trans ((mul_le_mul_of_nonneg_left (opNorm_onSitePauli_le_one hx u) hckg_pos.le).trans (mul_one _).le)
    exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  have hB_le : hsNorm (ckgB D hx u p.1 p.2 Y) ≤
      (1 + Real.exp ((1 / 2 : ℝ) * p.2 + (1 / 2 : ℝ) ^ 2)) * (ckgFilterConst * hsNorm Y) := by
    have htri := hsNorm_sub_le_21
      (alphaConj D (Complex.I * (p.1 : ℂ)) (ckgJump D hx u p.2) * Y)
      (Y * alphaConj D (Complex.I * (p.1 : ℂ) + (1 / 2 : ℂ)) (ckgJump D hx u p.2))
    have hm1 := (hsNorm_mul_le_opNorm_mul_hsNorm_21
      (alphaConj D (Complex.I * (p.1 : ℂ)) (ckgJump D hx u p.2)) Y).trans
      (mul_le_mul_of_nonneg_right hJ1 (hsNorm_nonneg_21 Y))
    have hm2 := (hsNorm_mul_le_hsNorm_mul_opNorm_21 Y
      (alphaConj D (Complex.I * (p.1 : ℂ) + (1 / 2 : ℂ)) (ckgJump D hx u p.2))).trans
      (mul_le_mul_of_nonneg_left hJ2 (hsNorm_nonneg_21 Y))
    have hdef : ckgB D hx u p.1 p.2 Y =
        alphaConj D (Complex.I * (p.1 : ℂ)) (ckgJump D hx u p.2) * Y -
        Y * alphaConj D (Complex.I * (p.1 : ℂ) + (1 / 2 : ℂ)) (ckgJump D hx u p.2) := rfl
    rw [hdef]
    linarith only [htri, hm1, hm2]
  have hsq_le : (hsNorm (ckgB D hx u p.1 p.2 Y)) ^ 2 ≤ C_Y * (1 + Real.exp (p.2 + 1 / 2)) := by
    have h1 := pow_le_pow_left₀ (hsNorm_nonneg_21 _) hB_le 2
    have h2 : (1 + Real.exp ((1 / 2 : ℝ) * p.2 + (1 / 2 : ℝ) ^ 2)) ^ 2 ≤
        2 * (1 + Real.exp (p.2 + 1 / 2)) := by
      have hsq_e : (Real.exp ((1 / 2 : ℝ) * p.2 + (1 / 2 : ℝ) ^ 2)) ^ 2 = Real.exp (p.2 + 1 / 2) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hnn := sq_nonneg (1 - Real.exp ((1 / 2 : ℝ) * p.2 + (1 / 2 : ℝ) ^ 2))
      nlinarith only [hsq_e, hnn]
    have hc2 : (ckgFilterConst * hsNorm Y) ^ 2 ≤ (2 * ckgFilterConst * hsNorm Y) ^ 2 := by
      have hnn : 0 ≤ ckgFilterConst * hsNorm Y := mul_nonneg hckg_pos.le (hsNorm_nonneg_21 Y)
      nlinarith only [hnn]
    have h3 : (1 + Real.exp ((1 / 2 : ℝ) * p.2 + (1 / 2 : ℝ) ^ 2)) ^ 2 * (ckgFilterConst * hsNorm Y) ^ 2 ≤
        C_Y * (1 + Real.exp (p.2 + 1 / 2)) := by
      dsimp only [C_Y]
      calc (1 + Real.exp ((1 / 2 : ℝ) * p.2 + (1 / 2 : ℝ) ^ 2)) ^ 2 * (ckgFilterConst * hsNorm Y) ^ 2
          ≤ (2 * (1 + Real.exp (p.2 + 1 / 2))) * (2 * ckgFilterConst * hsNorm Y) ^ 2 :=
            mul_le_mul h2 hc2 (sq_nonneg _) (by positivity)
        _ = 2 * (2 * ckgFilterConst * hsNorm Y) ^ 2 * (1 + Real.exp (p.2 + 1 / 2)) := by ring
    exact h1.trans ((mul_pow _ _ 2).le.trans h3)
  calc
    ckgMuDensity p * (hsNorm (ckgB D hx u p.1 p.2 Y)) ^ 2
      ≤ ckgMuDensity p * (C_Y * (1 + Real.exp (p.2 + 1 / 2))) :=
        mul_le_mul_of_nonneg_left hsq_le hmu_pos.le
    _ = (Real.cosh (2 * Real.pi * p.1))⁻¹ * (C_Y * (1 + Real.exp (p.2 + 1 / 2)) * ckgGamma p.2) := by
        unfold ckgMuDensity; ring

/-- Pointwise Dirichlet-to-commutator estimate `(eq:staticpoint)` by Lipschitz + box pigeonhole:
there exists `L₁ ≥ 1` (depending only on `J`) such that for `L ≥ L₁`, `hsNorm Y = 1`,
`ckgDirichletOn hB D Y ≤ exp(-L^6)`, `x ∈ B`, `u ≠ 0`, `|v| ≤ L^3`, `|z| ≤ L + 3`,
we have `hsNorm (ckgB D hx u v z Y) ≤ exp(-(1/2) * L^4)`. -/
lemma ckgB_dirichlet_pointwise {d q r₀ : ℕ} {J : ℝ} :
    ∃ L₁ : ℝ, 1 ≤ L₁ ∧
      ∀ (I : Interaction d q r₀ J) (Λ B : Finset (Site d)) (hB : B ⊆ Λ)
        (L : ℝ) (Y : Op d q Λ), L₁ ≤ L → hsNorm Y = 1 →
        ckgDirichletOn hB (inducedHam I Λ) Y ≤ Real.exp (-(L ^ 6)) →
        ∀ (x : Site d) (hx : x ∈ B) (u : Fin (4 ^ q)), u ≠ 0 →
        ∀ (v z : ℝ), |v| ≤ L ^ 3 → |z| ≤ L + 3 →
          hsNorm (ckgB (inducedHam I Λ) (hB hx) u v z Y) ≤ Real.exp (-(1 / 2 : ℝ) * L ^ 4) := by
  have hckg_pos : 0 < ckgFilterConst := by unfold ckgFilterConst; positivity
  let C_lip : ℝ := 8 * ckgFilterConst * (2 * max J 0 + 4)
  have hClip_pos : 0 < C_lip := by positivity
  -- Pick `L₁` large enough so BOTH box error and Lipschitz error are `≤ (1/2) exp(-(1/2) L^4)`.
  let L₁ : ℝ := max 10 (max (4 * Real.log (4 * C_lip + 4) + 20) 20)
  have hL1_ge10 : 10 ≤ L₁ := le_max_left _ _
  refine ⟨L₁, by linarith only [hL1_ge10], ?_⟩
  intro I Λ B hB L Y hL hY hDir x hx u hu v z hv hz
  have hL_ge10 : 10 ≤ L := hL1_ge10.trans hL
  have hL_ge1 : 1 ≤ L := by linarith only [hL_ge10]
  have hJ_le : J ≤ max J 0 := le_max_left _ _
  let D := inducedHam I Λ
  have hD : D.IsHermitian := inducedHam_isHermitian_21 I Λ
  -- Step 1: Extract the single `(x, u)` integral bound `≤ exp(-L^6)`.
  have hint_all : ∀ (y : Site d) (hy : y ∈ Λ) (u' : Fin (4 ^ q)),
      0 ≤ ∫ p : ℝ × ℝ, ckgMuDensity p * (hsNorm (ckgB D hy u' p.1 p.2 Y)) ^ 2 := by
    intro y hy u'
    exact integral_nonneg fun p => mul_nonneg
      (mul_nonneg (ckgGamma_pos p.2).le (inv_nonneg.mpr (Real.cosh_pos _).le)) (sq_nonneg _)
  have hsite_le : ckgDirichletSite D (hB hx) Y ≤ Real.exp (-(L ^ 6)) := by
    refine (Finset.single_le_sum (s := B.attach) (a := ⟨x, hx⟩)
      (f := fun y => ckgDirichletSite D (hB y.2) Y)
      (fun y _ => Finset.sum_nonneg fun u' _ => hint_all y.1 (hB y.2) u')
      (Finset.mem_attach B ⟨x, hx⟩)).trans hDir
  have hu_mem : u ∈ Finset.univ.filter (fun u' : Fin (4 ^ q) => u' ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
  have hint_xu_le : ∫ p : ℝ × ℝ, ckgMuDensity p * (hsNorm (ckgB D (hB hx) u p.1 p.2 Y)) ^ 2 ≤
      Real.exp (-(L ^ 6)) :=
    (Finset.single_le_sum (f := fun u' => ∫ p : ℝ × ℝ, ckgMuDensity p * (hsNorm (ckgB D (hB hx) u' p.1 p.2 Y)) ^ 2)
      (fun u' _ => hint_all x (hB hx) u') hu_mem).trans hsite_le
  -- Step 2: Box `Q = [v - δ, v + δ] × [z - δ, z + δ]` with `δ = exp(-L^4) ≤ 1`.
  let δ : ℝ := Real.exp (-(L ^ 4))
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hδ_le1 : δ ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  let Q : Set (ℝ × ℝ) := Set.Icc (v - δ) (v + δ) ×ˢ Set.Icc (z - δ) (z + δ)
  have hQ_meas : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
  have hQ_vol : (MeasureTheory.volume Q).toReal = 4 * δ ^ 2 := by
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
      ENNReal.toReal_mul, Real.volume_Icc, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith only [hδ_pos]),
      ENNReal.toReal_ofReal (by linarith only [hδ_pos])]
    ring
  -- Lower bound `ckgMuDensity p ≥ m_min` on `Q`.
  let m_min : ℝ := Real.exp (-(8 * L ^ 3 + L ^ 2 + 35))
  have hm_pos : 0 < m_min := Real.exp_pos _
  have hmu_ge : ∀ p ∈ Q, m_min ≤ ckgMuDensity p := by
    intro p hp
    have hp1 : |p.1| ≤ L ^ 3 + 1 := by
      rw [abs_le]
      have hv1 := (abs_le.mp hv).1; have hv2 := (abs_le.mp hv).2
      have h1 := hp.1.1; have h2 := hp.1.2
      constructor <;> linarith only [hv1, hv2, h1, h2, hδ_le1]
    have hp2 : |p.2| ≤ L + 4 := by
      rw [abs_le]
      have hz1 := (abs_le.mp hz).1; have hz2 := (abs_le.mp hz).2
      have h1 := hp.2.1; have h2 := hp.2.2
      constructor <;> linarith only [hz1, hz2, h1, h2, hδ_le1]
    have hcosh : Real.cosh (2 * Real.pi * p.1) ≤ Real.exp (2 * Real.pi * (L ^ 3 + 1)) := by
      rw [Real.cosh_eq]
      have ha : 2 * Real.pi * p.1 ≤ 2 * Real.pi * (L ^ 3 + 1) :=
        mul_le_mul_of_nonneg_left ((le_abs_self p.1).trans hp1) (by positivity)
      have hb : -(2 * Real.pi * p.1) ≤ 2 * Real.pi * (L ^ 3 + 1) := by
        have := (neg_le_abs p.1).trans hp1
        have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        linarith only [this]
      linarith only [Real.exp_le_exp.mpr ha, Real.exp_le_exp.mpr hb]
    have hpi_le : 2 * Real.pi ≤ 7 := by linarith only [Real.pi_lt_d2]
    have hcosh' : Real.cosh (2 * Real.pi * p.1) ≤ Real.exp (7 * L ^ 3 + 7) := by
      refine hcosh.trans (Real.exp_le_exp.mpr ?_)
      have : (0 : ℝ) ≤ L ^ 3 + 1 := by positivity
      nlinarith only [hpi_le, this]
    have hgam : Real.exp (-(L ^ 2 + 10 * L + 25)) ≤ ckgGamma p.2 := by
      unfold ckgGamma
      refine Real.exp_le_exp.mpr ?_
      have hsq : (p.2 + 1) ^ 2 ≤ (L + 5) ^ 2 := by
        have h1 : |p.2 + 1| ≤ L + 5 :=
          (abs_add_le p.2 1).trans (by rw [abs_one]; linarith only [hp2])
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        simpa [sq_abs] using h2
      nlinarith only [hsq]
    have hinv_cosh : Real.exp (-(7 * L ^ 3 + 7)) ≤ (Real.cosh (2 * Real.pi * p.1))⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (Real.cosh_pos _) hcosh'
    have hprod_le : Real.exp (-(L ^ 2 + 10 * L + 25)) * Real.exp (-(7 * L ^ 3 + 7)) ≤ ckgMuDensity p :=
      mul_le_mul hgam hinv_cosh (Real.exp_pos _).le (ckgGamma_pos p.2).le
    have hexp_cmp : -(8 * L ^ 3 + L ^ 2 + 35) ≤ -(L ^ 2 + 10 * L + 25) + -(7 * L ^ 3 + 7) := by
      have hL2 : 100 ≤ L ^ 2 := by nlinarith only [hL_ge10]
      have : 10 * L ≤ L ^ 3 := by nlinarith only [hL_ge10, hL2]
      linarith only [this]
    refine le_trans ?_ hprod_le
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hexp_cmp
  -- Step 3: Pigeonhole on `Q`: there exists `(v', z') ∈ Q` with `hsNorm (ckgB ...)^2 ≤ 2 * exp(-L^6) / (4 * δ^2 * m_min)`.
  have hexists : ∃ p ∈ Q,
      (hsNorm (ckgB D (hB hx) u p.1 p.2 Y)) ^ 2 ≤ 2 * Real.exp (-(L ^ 6)) / (4 * δ ^ 2 * m_min) := by
    by_contra hcontra
    push Not at hcontra
    have hintQ := (ckgB_integrable_21 I Λ (hB hx) u Y).integrableOn (s := Q)
    have hQ_fin : MeasureTheory.volume Q < ⊤ := by
      rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
      exact ENNReal.mul_lt_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    have hle_int : ∫ _p in Q, (2 * Real.exp (-(L ^ 6)) / (4 * δ ^ 2)) ≤
        ∫ p in Q, ckgMuDensity p * (hsNorm (ckgB D (hB hx) u p.1 p.2 Y)) ^ 2 := by
      refine MeasureTheory.setIntegral_mono_on (integrableOn_const hQ_fin.ne) hintQ hQ_meas fun p hp => ?_
      have hgt := (hcontra p hp).le
      have h1 := mul_le_mul (hmu_ge p hp) hgt (by positivity)
        (mul_nonneg (ckgGamma_pos _).le (inv_nonneg.mpr (Real.cosh_pos _).le))
      have hcancel : m_min * (2 * Real.exp (-(L ^ 6)) / (4 * δ ^ 2 * m_min)) =
          2 * Real.exp (-(L ^ 6)) / (4 * δ ^ 2) := by
        field_simp [hm_pos.ne']
      linarith only [h1, hcancel]
    have hconst : ∫ _p in Q, (2 * Real.exp (-(L ^ 6)) / (4 * δ ^ 2)) = 2 * Real.exp (-(L ^ 6)) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.Measure.real, hQ_vol]
      field_simp [hδ_pos.ne']
    have hQ_le_all : ∫ p in Q, ckgMuDensity p * (hsNorm (ckgB D (hB hx) u p.1 p.2 Y)) ^ 2 ≤
        ∫ p : ℝ × ℝ, ckgMuDensity p * (hsNorm (ckgB D (hB hx) u p.1 p.2 Y)) ^ 2 :=
      MeasureTheory.setIntegral_le_integral (ckgB_integrable_21 I Λ (hB hx) u Y)
        (Filter.Eventually.of_forall fun p => mul_nonneg
          (mul_nonneg (ckgGamma_pos p.2).le (inv_nonneg.mpr (Real.cosh_pos _).le)) (sq_nonneg _))
    have hpos_exp : 0 < Real.exp (-(L ^ 6)) := Real.exp_pos _
    linarith only [hle_int, hconst, hQ_le_all, hint_xu_le, hpos_exp]
  obtain ⟨p', hp'Q, hp'_bd⟩ := hexists
  -- Step 4: Lipschitz bound between `(v, z)` and `p' ∈ Q`.
  have hp'1 : |v - p'.1| ≤ δ := abs_sub_le_iff.mpr ⟨by linarith only [hp'Q.1.1], by linarith only [hp'Q.1.2]⟩
  have hp'2 : |z - p'.2| ≤ δ := abs_sub_le_iff.mpr ⟨by linarith only [hp'Q.2.1], by linarith only [hp'Q.2.2]⟩
  have hL_diff : opNorm (alphaConj D (Complex.I * (v : ℂ)) (ckgJump D (hB hx) u z) -
      alphaConj D (Complex.I * (p'.1 : ℂ)) (ckgJump D (hB hx) u p'.2)) ≤
      ckgFilterConst * (2 * J + Real.sqrt 2) * δ := by
    have hsplit : alphaConj D (Complex.I * (v : ℂ)) (ckgJump D (hB hx) u z) -
        alphaConj D (Complex.I * (p'.1 : ℂ)) (ckgJump D (hB hx) u p'.2) =
      (alphaConj D (Complex.I * (v : ℂ)) (ckgJump D (hB hx) u z) -
        alphaConj D (Complex.I * (p'.1 : ℂ)) (ckgJump D (hB hx) u z)) +
      alphaConj D (Complex.I * (p'.1 : ℂ)) (ckgJump D (hB hx) u z - ckgJump D (hB hx) u p'.2) := by
      have hlin : alphaConj D (Complex.I * (p'.1 : ℂ)) (ckgJump D (hB hx) u z - ckgJump D (hB hx) u p'.2) =
          alphaConj D (Complex.I * (p'.1 : ℂ)) (ckgJump D (hB hx) u z) -
          alphaConj D (Complex.I * (p'.1 : ℂ)) (ckgJump D (hB hx) u p'.2) := by
        unfold alphaConj; rw [Matrix.mul_sub, Matrix.sub_mul]
      rw [hlin]; abel
    have htri := norm_add_le
      (alphaConj D (Complex.I * (v : ℂ)) (ckgJump D (hB hx) u z) -
        alphaConj D (Complex.I * (p'.1 : ℂ)) (ckgJump D (hB hx) u z))
      (alphaConj D (Complex.I * (p'.1 : ℂ)) (ckgJump D (hB hx) u z - ckgJump D (hB hx) u p'.2))
    have hm1 : opNorm (alphaConj D (Complex.I * (v : ℂ)) (ckgJump D (hB hx) u z) -
        alphaConj D (Complex.I * (p'.1 : ℂ)) (ckgJump D (hB hx) u z)) ≤
        ckgFilterConst * (2 * J) * δ := by
      have h1 := opNorm_alphaConj_imag_sub_le hD (ckgJump D (hB hx) u z) v p'.1
      have had : opNorm (adMat D (ckgJump D (hB hx) u z)) ≤ ckgFilterConst * (2 * J) := by
        unfold ckgJump; rw [adMat_adFunc_21 hD]
        have h := opNorm_adFunc_ckgFilter_le hD ckgFilterConst z (adMat D (onSitePauli (hB hx) u))
        rw [abs_of_pos hckg_pos] at h
        exact h.trans (mul_le_mul_of_nonneg_left (opNorm_adMat_onSitePauli_le I Λ (hB hx) u) hckg_pos.le)
      exact h1.trans (mul_le_mul had hp'1 (abs_nonneg _) (by have := I.hJ; positivity))
    have hm2 : opNorm (alphaConj D (Complex.I * (p'.1 : ℂ)) (ckgJump D (hB hx) u z - ckgJump D (hB hx) u p'.2)) ≤
        Real.sqrt 2 * ckgFilterConst * δ := by
      rw [opNorm_alphaConj_imag hD]
      have h := opNorm_adFunc_ckgFilter_sub_le hD ckgFilterConst (onSitePauli (hB hx) u) z p'.2
      rw [abs_of_pos hckg_pos] at h
      have h1 : Real.sqrt 2 * ckgFilterConst * opNorm (onSitePauli (hB hx) u) * |z - p'.2| ≤
          Real.sqrt 2 * ckgFilterConst * 1 * δ :=
        mul_le_mul (mul_le_mul_of_nonneg_left (opNorm_onSitePauli_le_one (hB hx) u) (by positivity))
          hp'2 (abs_nonneg _) (by positivity)
      exact h.trans (h1.trans_eq (by ring))
    rw [hsplit]; unfold opNorm at hm1 hm2 ⊢
    linarith only [htri, hm1, hm2]
  have hR_diff : opNorm (alphaConj D (Complex.I * (v : ℂ) + (1 / 2 : ℂ)) (ckgJump D (hB hx) u z) -
      alphaConj D (Complex.I * (p'.1 : ℂ) + (1 / 2 : ℂ)) (ckgJump D (hB hx) u p'.2)) ≤
      Real.exp (L / 2 + 3) * (ckgFilterConst * (2 * J + Real.sqrt 2 + 1)) * δ := by
    have hrew : ∀ w1 w2 : ℝ,
        alphaConj D (Complex.I * (w1 : ℂ) + (1 / 2 : ℂ)) (ckgJump D (hB hx) u w2) =
        ((Real.exp ((1 / 2 : ℝ) * w2 + (1 / 2 : ℝ) ^ 2) : ℝ) : ℂ) •
          alphaConj D (Complex.I * (w1 : ℂ)) (ckgJump D (hB hx) u (w2 + 1)) := by
      intro w1 w2
      have ha : alphaConj D (Complex.I * (w1 : ℂ) + (1 / 2 : ℂ)) (ckgJump D (hB hx) u w2) =
          alphaConj D (Complex.I * (w1 : ℂ)) (alphaConj D ((1 / 2 : ℝ) : ℂ) (ckgJump D (hB hx) u w2)) := by
        rw [alphaConj_add hD]; push_cast; rfl
      rw [ha]; unfold ckgJump
      rw [alphaConj_adFunc_ckgFilter hD ckgFilterConst (1 / 2 : ℝ) w2 (onSitePauli (hB hx) u)]
      have hsmul : ∀ (c : ℂ) (M : Op d q Λ),
          alphaConj D (Complex.I * (w1 : ℂ)) (c • M) = c • alphaConj D (Complex.I * (w1 : ℂ)) M := by
        intro c M; unfold alphaConj; rw [Matrix.mul_smul, Matrix.smul_mul]
      rw [hsmul]
      have hw2 : w2 + 2 * (1 / 2 : ℝ) = w2 + 1 := by ring
      rw [hw2]
    rw [hrew v z, hrew p'.1 p'.2]
    let e1 : ℝ := Real.exp ((1 / 2 : ℝ) * z + (1 / 2 : ℝ) ^ 2)
    let e2 : ℝ := Real.exp ((1 / 2 : ℝ) * p'.2 + (1 / 2 : ℝ) ^ 2)
    let M1 : Op d q Λ := alphaConj D (Complex.I * (v : ℂ)) (ckgJump D (hB hx) u (z + 1))
    let M2 : Op d q Λ := alphaConj D (Complex.I * (p'.1 : ℂ)) (ckgJump D (hB hx) u (p'.2 + 1))
    have hsplit : (e1 : ℂ) • M1 - (e2 : ℂ) • M2 =
        ((e1 - e2 : ℝ) : ℂ) • M1 + (e2 : ℂ) • (M1 - M2) := by
      push_cast; rw [sub_smul, smul_sub]; abel
    have he2_le : e2 ≤ Real.exp (L / 2 + 3) := by
      refine Real.exp_le_exp.mpr ?_
      have hz2 := (abs_le.mp hz).2
      have hp2 := hp'Q.2.2
      linarith only [hz2, hp2, hδ_le1]
    have he_diff : |e1 - e2| ≤ Real.exp (L / 2 + 3) * δ := by
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s : ℝ => Real.exp ((1 / 2 : ℝ) * s + (1 / 2 : ℝ) ^ 2))
        (f' := fun s : ℝ => (1 / 2 : ℝ) * Real.exp ((1 / 2 : ℝ) * s + (1 / 2 : ℝ) ^ 2))
        (s := Set.Icc (-(L + 4)) (L + 4))
        (C := Real.exp (L / 2 + 3))
        (x := p'.2) (y := z)
        (fun s _ => by
          have h1 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * x + (1 / 2 : ℝ) ^ 2) (1 / 2 : ℝ) s := by
            simpa using ((hasDerivAt_id s).const_mul (1 / 2 : ℝ)).add_const ((1 / 2 : ℝ) ^ 2)
          simpa [mul_comm] using (h1.exp).hasDerivWithinAt)
        (fun s hs => by
          rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
          have hs2 := hs.2
          have hexp : Real.exp ((1 / 2 : ℝ) * s + (1 / 2 : ℝ) ^ 2) ≤ Real.exp (L / 2 + 3) :=
            Real.exp_le_exp.mpr (by linarith only [hs2])
          linarith only [hexp, Real.exp_pos ((1 / 2 : ℝ) * s + (1 / 2 : ℝ) ^ 2)])
        (convex_Icc _ _)
        ⟨by linarith only [(abs_le.mp hz).1, hp'Q.2.1, hδ_le1], by linarith only [(abs_le.mp hz).2, hp'Q.2.2, hδ_le1]⟩
        ⟨by linarith only [(abs_le.mp hz).1], by linarith only [(abs_le.mp hz).2]⟩
      simpa [e1, e2, Real.norm_eq_abs, Real.dist_eq] using
        hmvt.trans (mul_le_mul_of_nonneg_left hp'2 (Real.exp_pos _).le)
    have hM1_le : opNorm M1 ≤ ckgFilterConst := by
      dsimp only [M1]; rw [opNorm_alphaConj_imag hD]
      have h := opNorm_adFunc_ckgFilter_le hD ckgFilterConst (z + 1) (onSitePauli (hB hx) u)
      rw [abs_of_pos hckg_pos] at h
      exact h.trans ((mul_le_mul_of_nonneg_left (opNorm_onSitePauli_le_one (hB hx) u) hckg_pos.le).trans (mul_one _).le)
    have hM_diff : opNorm (M1 - M2) ≤ ckgFilterConst * (2 * J + Real.sqrt 2) * δ := by
      have hsp : M1 - M2 =
          (alphaConj D (Complex.I * (v : ℂ)) (ckgJump D (hB hx) u (z + 1)) -
            alphaConj D (Complex.I * (p'.1 : ℂ)) (ckgJump D (hB hx) u (z + 1))) +
          alphaConj D (Complex.I * (p'.1 : ℂ)) (ckgJump D (hB hx) u (z + 1) - ckgJump D (hB hx) u (p'.2 + 1)) := by
        have hlin : alphaConj D (Complex.I * (p'.1 : ℂ))
              (ckgJump D (hB hx) u (z + 1) - ckgJump D (hB hx) u (p'.2 + 1)) =
            alphaConj D (Complex.I * (p'.1 : ℂ)) (ckgJump D (hB hx) u (z + 1)) -
            alphaConj D (Complex.I * (p'.1 : ℂ)) (ckgJump D (hB hx) u (p'.2 + 1)) := by
          unfold alphaConj; rw [Matrix.mul_sub, Matrix.sub_mul]
        rw [hlin]; dsimp only [M1, M2]; abel
      have htri := norm_add_le
        (alphaConj D (Complex.I * (v : ℂ)) (ckgJump D (hB hx) u (z + 1)) -
          alphaConj D (Complex.I * (p'.1 : ℂ)) (ckgJump D (hB hx) u (z + 1)))
        (alphaConj D (Complex.I * (p'.1 : ℂ)) (ckgJump D (hB hx) u (z + 1) - ckgJump D (hB hx) u (p'.2 + 1)))
      have hm1 : opNorm (alphaConj D (Complex.I * (v : ℂ)) (ckgJump D (hB hx) u (z + 1)) -
          alphaConj D (Complex.I * (p'.1 : ℂ)) (ckgJump D (hB hx) u (z + 1))) ≤
          ckgFilterConst * (2 * J) * δ := by
        have h1 := opNorm_alphaConj_imag_sub_le hD (ckgJump D (hB hx) u (z + 1)) v p'.1
        have had : opNorm (adMat D (ckgJump D (hB hx) u (z + 1))) ≤ ckgFilterConst * (2 * J) := by
          unfold ckgJump; rw [adMat_adFunc_21 hD]
          have h := opNorm_adFunc_ckgFilter_le hD ckgFilterConst (z + 1) (adMat D (onSitePauli (hB hx) u))
          rw [abs_of_pos hckg_pos] at h
          exact h.trans (mul_le_mul_of_nonneg_left (opNorm_adMat_onSitePauli_le I Λ (hB hx) u) hckg_pos.le)
        exact h1.trans (mul_le_mul had hp'1 (abs_nonneg _) (by have := I.hJ; positivity))
      have hm2 : opNorm (alphaConj D (Complex.I * (p'.1 : ℂ))
            (ckgJump D (hB hx) u (z + 1) - ckgJump D (hB hx) u (p'.2 + 1))) ≤
          Real.sqrt 2 * ckgFilterConst * δ := by
        rw [opNorm_alphaConj_imag hD]
        have h := opNorm_adFunc_ckgFilter_sub_le hD ckgFilterConst (onSitePauli (hB hx) u) (z + 1) (p'.2 + 1)
        rw [abs_of_pos hckg_pos, show (z + 1) - (p'.2 + 1) = z - p'.2 by ring] at h
        have h1 : Real.sqrt 2 * ckgFilterConst * opNorm (onSitePauli (hB hx) u) * |z - p'.2| ≤
            Real.sqrt 2 * ckgFilterConst * 1 * δ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (opNorm_onSitePauli_le_one (hB hx) u) (by positivity))
            hp'2 (abs_nonneg _) (by positivity)
        exact h.trans (h1.trans_eq (by ring))
      rw [hsp]; unfold opNorm at hm1 hm2 ⊢
      linarith only [htri, hm1, hm2]
    change opNorm ((e1 : ℂ) • M1 - (e2 : ℂ) • M2) ≤ _
    rw [hsplit]
    have htri := norm_add_le (((e1 - e2 : ℝ) : ℂ) • M1) ((e2 : ℂ) • (M1 - M2))
    have ht1 : ‖((e1 - e2 : ℝ) : ℂ) • M1‖ ≤ Real.exp (L / 2 + 3) * δ * ckgFilterConst := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul he_diff hM1_le (norm_nonneg _) (by positivity)
    have ht2 : ‖(e2 : ℂ) • (M1 - M2)‖ ≤ Real.exp (L / 2 + 3) * (ckgFilterConst * (2 * J + Real.sqrt 2) * δ) := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul he2_le hM_diff (norm_nonneg _) (Real.exp_pos _).le
    unfold opNorm; linarith only [htri, ht1, ht2]
  have hB_diff : hsNorm (ckgB D (hB hx) u v z Y - ckgB D (hB hx) u p'.1 p'.2 Y) ≤
      C_lip * Real.exp (L / 2 + 3) * δ := by
    have hsp : ckgB D (hB hx) u v z Y - ckgB D (hB hx) u p'.1 p'.2 Y =
        (alphaConj D (Complex.I * (v : ℂ)) (ckgJump D (hB hx) u z) -
          alphaConj D (Complex.I * (p'.1 : ℂ)) (ckgJump D (hB hx) u p'.2)) * Y -
        Y * (alphaConj D (Complex.I * (v : ℂ) + (1 / 2 : ℂ)) (ckgJump D (hB hx) u z) -
          alphaConj D (Complex.I * (p'.1 : ℂ) + (1 / 2 : ℂ)) (ckgJump D (hB hx) u p'.2)) := by
      change (alphaConj D (Complex.I * (v : ℂ)) (ckgJump D (hB hx) u z) * Y -
          Y * alphaConj D (Complex.I * (v : ℂ) + (1 / 2 : ℂ)) (ckgJump D (hB hx) u z)) -
        (alphaConj D (Complex.I * (p'.1 : ℂ)) (ckgJump D (hB hx) u p'.2) * Y -
          Y * alphaConj D (Complex.I * (p'.1 : ℂ) + (1 / 2 : ℂ)) (ckgJump D (hB hx) u p'.2)) = _
      rw [Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [hsp]
    have htri := hsNorm_sub_le_21
      ((alphaConj D (Complex.I * (v : ℂ)) (ckgJump D (hB hx) u z) -
        alphaConj D (Complex.I * (p'.1 : ℂ)) (ckgJump D (hB hx) u p'.2)) * Y)
      (Y * (alphaConj D (Complex.I * (v : ℂ) + (1 / 2 : ℂ)) (ckgJump D (hB hx) u z) -
        alphaConj D (Complex.I * (p'.1 : ℂ) + (1 / 2 : ℂ)) (ckgJump D (hB hx) u p'.2)))
    have hm1 : hsNorm ((alphaConj D (Complex.I * (v : ℂ)) (ckgJump D (hB hx) u z) -
        alphaConj D (Complex.I * (p'.1 : ℂ)) (ckgJump D (hB hx) u p'.2)) * Y) ≤
        ckgFilterConst * (2 * J + Real.sqrt 2) * δ :=
      (hsNorm_mul_le_opNorm_mul_hsNorm_21 _ Y).trans (by rw [hY, mul_one]; exact hL_diff)
    have hm2 : hsNorm (Y * (alphaConj D (Complex.I * (v : ℂ) + (1 / 2 : ℂ)) (ckgJump D (hB hx) u z) -
        alphaConj D (Complex.I * (p'.1 : ℂ) + (1 / 2 : ℂ)) (ckgJump D (hB hx) u p'.2))) ≤
        Real.exp (L / 2 + 3) * (ckgFilterConst * (2 * J + Real.sqrt 2 + 1)) * δ :=
      (hsNorm_mul_le_hsNorm_mul_opNorm_21 Y _).trans (by rw [hY, one_mul]; exact hR_diff)
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by
      have : (Real.sqrt 2) ^ 2 ≤ 2 ^ 2 := by rw [Real.sq_sqrt zero_le_two]; norm_num
      nlinarith only [this, Real.sqrt_nonneg 2]
    have hexp1 : (1 : ℝ) ≤ Real.exp (L / 2 + 3) := Real.one_le_exp (by linarith only [hL_ge10])
    have hmax_nn : 0 ≤ max J 0 := le_max_right J 0
    have hc1 : ckgFilterConst * (2 * J + Real.sqrt 2) ≤ (C_lip / 2) * Real.exp (L / 2 + 3) := by
      have hle : ckgFilterConst * (2 * J + Real.sqrt 2) ≤ C_lip / 2 := by
        dsimp only [C_lip]; nlinarith only [hckg_pos, hJ_le, hsqrt2, hmax_nn]
      nlinarith only [hle, hexp1, hClip_pos]
    have hc2 : ckgFilterConst * (2 * J + Real.sqrt 2 + 1) ≤ C_lip / 2 := by
      dsimp only [C_lip]; nlinarith only [hckg_pos, hJ_le, hsqrt2, hmax_nn]
    have h1' := mul_le_mul_of_nonneg_right hc1 hδ_pos.le
    have h2' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc2 (Real.exp_pos (L / 2 + 3)).le) hδ_pos.le
    linarith only [htri, hm1, hm2, h1', h2']
  -- Step 5: Combine `hsNorm (ckgB p') ≤ (1/2) exp(-(1/2) L^4)` and `hB_diff ≤ (1/2) exp(-(1/2) L^4)`.
  have hterm1 : hsNorm (ckgB D (hB hx) u p'.1 p'.2 Y) ≤ (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * L ^ 4) := by
    have hsq_goal : (hsNorm (ckgB D (hB hx) u p'.1 p'.2 Y)) ^ 2 ≤
        ((1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * L ^ 4)) ^ 2 := by
      have hrhs : ((1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * L ^ 4)) ^ 2 =
          (1 / 4 : ℝ) * Real.exp (-(L ^ 4)) := by
        rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
        have h1 : -(1 / 2 : ℝ) * L ^ 4 + -(1 / 2 : ℝ) * L ^ 4 = -(L ^ 4) := by ring
        rw [h1]; norm_num
      rw [hrhs]
      refine hp'_bd.trans ?_
      have hfrac : 2 * Real.exp (-(L ^ 6)) / (4 * δ ^ 2 * m_min) =
          (1 / 2 : ℝ) * Real.exp (-(L ^ 6) + 2 * L ^ 4 + 8 * L ^ 3 + L ^ 2 + 35) := by
        dsimp only [δ, m_min]
        rw [sq (Real.exp _), ← Real.exp_add, show -(L ^ 4) + -(L ^ 4) = -(2 * L ^ 4) by ring]
        rw [div_eq_mul_inv, mul_inv, mul_inv, ← Real.exp_neg, ← Real.exp_neg]
        simp only [neg_neg]
        rw [show Real.exp (-(L ^ 6) + 2 * L ^ 4 + 8 * L ^ 3 + L ^ 2 + 35) =
            Real.exp (-(L ^ 6)) * Real.exp (2 * L ^ 4) * Real.exp (8 * L ^ 3 + L ^ 2 + 35) by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring]
        ring
      rw [hfrac]
      have hexp_dom : -(L ^ 6) + 2 * L ^ 4 + 8 * L ^ 3 + L ^ 2 + 35 ≤ -(L ^ 4) - 4 := by
        have hL2 : 100 ≤ L ^ 2 := by nlinarith only [hL_ge10]
        have hL3 : 1000 ≤ L ^ 3 := by nlinarith only [hL_ge10, hL2]
        have hL4 : 10000 ≤ L ^ 4 := by nlinarith only [hL_ge10, hL3]
        have hL6 : 100 * L ^ 4 ≤ L ^ 6 := by nlinarith only [hL2, hL4]
        have h34 : 8 * L ^ 3 ≤ L ^ 4 := by nlinarith only [hL_ge10, hL3]
        have h24 : L ^ 2 ≤ L ^ 4 := by nlinarith only [hL2, hL4]
        linarith only [hL4, hL6, h34, h24]
      have he4 : 2 * Real.exp (-4 : ℝ) ≤ 1 := by
        have h1 : (2 : ℝ) ≤ Real.exp 4 := by linarith only [Real.add_one_le_exp (4 : ℝ)]
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos 4)]
        exact h1
      calc (1 / 2 : ℝ) * Real.exp (-(L ^ 6) + 2 * L ^ 4 + 8 * L ^ 3 + L ^ 2 + 35)
          ≤ (1 / 2 : ℝ) * Real.exp (-(L ^ 4) - 4) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_dom) (by norm_num)
        _ = (1 / 4 : ℝ) * (2 * Real.exp (-4 : ℝ)) * Real.exp (-(L ^ 4)) := by
            rw [sub_eq_add_neg, Real.exp_add]; ring
        _ ≤ (1 / 4 : ℝ) * 1 * Real.exp (-(L ^ 4)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he4 (by norm_num)) (Real.exp_pos _).le
        _ = (1 / 4 : ℝ) * Real.exp (-(L ^ 4)) := by ring
    nlinarith only [hsq_goal, hsNorm_nonneg_21 (ckgB D (hB hx) u p'.1 p'.2 Y),
      Real.exp_pos (-(1 / 2 : ℝ) * L ^ 4)]
  have hterm2 : C_lip * Real.exp (L / 2 + 3) * δ ≤ (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * L ^ 4) := by
    have hlog : Real.log (4 * C_lip + 4) ≤ L / 4 := by
      have h1 : 4 * Real.log (4 * C_lip + 4) + 20 ≤ L₁ := le_trans (le_max_left _ _) (le_max_right _ _)
      linarith only [h1, hL]
    have hC_le : 2 * C_lip ≤ Real.exp (L / 4) := by
      have h1 : 2 * C_lip ≤ 4 * C_lip + 4 := by linarith only [hClip_pos]
      have h2 : 4 * C_lip + 4 = Real.exp (Real.log (4 * C_lip + 4)) :=
        (Real.exp_log (by linarith only [hClip_pos])).symm
      rw [h2] at h1
      exact h1.trans (Real.exp_le_exp.mpr hlog)
    have hexp_le : L / 4 + (L / 2 + 3) - L ^ 4 ≤ -(1 / 2 : ℝ) * L ^ 4 := by
      have hL2 : 100 ≤ L ^ 2 := by nlinarith only [hL_ge10]
      have hL4 : 100 * L ^ 2 ≤ L ^ 4 := by nlinarith only [hL2]
      nlinarith only [hL_ge10, hL2, hL4]
    calc C_lip * Real.exp (L / 2 + 3) * δ
        = (1 / 2 : ℝ) * (2 * C_lip) * Real.exp (L / 2 + 3) * Real.exp (-(L ^ 4)) := by dsimp only [δ]; ring
      _ ≤ (1 / 2 : ℝ) * Real.exp (L / 4) * Real.exp (L / 2 + 3) * Real.exp (-(L ^ 4)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hC_le (by norm_num)) (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = (1 / 2 : ℝ) * Real.exp (L / 4 + (L / 2 + 3) - L ^ 4) := by
          rw [mul_assoc (1 / 2 : ℝ), mul_assoc (1 / 2 : ℝ), ← Real.exp_add, ← Real.exp_add,
            sub_eq_add_neg]
      _ ≤ (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * L ^ 4) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
  have htri := hsNorm_add_le_21 (ckgB D (hB hx) u v z Y - ckgB D (hB hx) u p'.1 p'.2 Y)
    (ckgB D (hB hx) u p'.1 p'.2 Y)
  rw [sub_add_cancel] at htri
  linarith only [htri, hB_diff, hterm1, hterm2]

private lemma ckgBCoupling_adjoint_shift {n : Type*} [Fintype n] [DecidableEq n]
    {D u : Matrix n n ℂ} (hD : D.IsHermitian) (huH : u.IsHermitian)
    (Y : Matrix n n ℂ) (v z : ℝ) :
    let Jz := adFunc D (fun k => ckgFilter ckgFilterConst k z) u
    let Jop := alphaConj D (Complex.I * (v : ℂ)) Jz
    let Jhalf := alphaConj D (Complex.I * (v : ℂ) + (1 / 2 : ℂ)) Jz
    Yᴴ * alphaConj D 1 Jop - Jhalf * Yᴴ =
      ((Real.exp (z + 1) : ℝ) : ℂ) • (ckgBCoupling D u v (-z - 2) Y)ᴴ := by
  intro Jz Jop Jhalf
  have hsmul : ∀ (w : ℂ) (c : ℂ) (M : Matrix n n ℂ),
      alphaConj D w (c • M) = c • alphaConj D w M := by
    intro w c M; unfold alphaConj; rw [Matrix.mul_smul, Matrix.smul_mul]
  have hshift_neg1 : alphaConj D ((-1 : ℝ) : ℂ) (adFunc D (fun k => ckgFilter ckgFilterConst k (-z)) u) =
      ((Real.exp (z + 1) : ℝ) : ℂ) • adFunc D (fun k => ckgFilter ckgFilterConst k (-z - 2)) u := by
    rw [alphaConj_adFunc_ckgFilter hD ckgFilterConst (-1 : ℝ) (-z) u]
    have h1 : (-1 : ℝ) * (-z) + (-1 : ℝ) ^ 2 = z + 1 := by ring
    have h2 : -z + 2 * (-1 : ℝ) = -z - 2 := by ring
    rw [h1, h2]
  have hJ1_adj : (alphaConj D 1 Jop)ᴴ =
      ((Real.exp (z + 1) : ℝ) : ℂ) •
        alphaConj D (Complex.I * (v : ℂ)) (adFunc D (fun k => ckgFilter ckgFilterConst k (-z - 2)) u) := by
    have h1' : alphaConj D 1 Jop = alphaConj D (1 + Complex.I * (v : ℂ)) Jz :=
      alphaConj_add hD 1 (Complex.I * (v : ℂ)) Jz
    rw [h1', alphaConj_conjTranspose hD]
    have hstar : -star (1 + Complex.I * (v : ℂ)) = Complex.I * (v : ℂ) + ((-1 : ℝ) : ℂ) := by
      simp [RCLike.star_def, add_comm]
    rw [hstar, ← alphaConj_add hD]
    dsimp only [Jz]
    rw [adFunc_ckgFilter_conjTranspose hD huH ckgFilterConst z, hshift_neg1, hsmul]
  have hJh_adj : Jhalfᴴ =
      ((Real.exp (z + 1) : ℝ) : ℂ) •
        alphaConj D (Complex.I * (v : ℂ) + (1 / 2 : ℂ))
          (adFunc D (fun k => ckgFilter ckgFilterConst k (-z - 2)) u) := by
    dsimp only [Jhalf]
    rw [alphaConj_conjTranspose hD]
    have hstar : -star (Complex.I * (v : ℂ) + (1 / 2 : ℂ)) =
        (Complex.I * (v : ℂ) + (1 / 2 : ℂ)) + ((-1 : ℝ) : ℂ) := by
      simp [RCLike.star_def]; ring
    rw [hstar, ← alphaConj_add hD]
    dsimp only [Jz]
    rw [adFunc_ckgFilter_conjTranspose hD huH ckgFilterConst z, hshift_neg1, hsmul]
  have hconj_real : star (((Real.exp (z + 1) : ℝ) : ℂ)) = ((Real.exp (z + 1) : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  have hL1 : alphaConj D 1 Jop =
      ((Real.exp (z + 1) : ℝ) : ℂ) •
        (alphaConj D (Complex.I * (v : ℂ)) (adFunc D (fun k => ckgFilter ckgFilterConst k (-z - 2)) u))ᴴ := by
    have h := congr_arg Matrix.conjTranspose hJ1_adj
    rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul, hconj_real] at h
    exact h
  have hL2 : Jhalf =
      ((Real.exp (z + 1) : ℝ) : ℂ) •
        (alphaConj D (Complex.I * (v : ℂ) + (1 / 2 : ℂ))
          (adFunc D (fun k => ckgFilter ckgFilterConst k (-z - 2)) u))ᴴ := by
    have h := congr_arg Matrix.conjTranspose hJh_adj
    rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul, hconj_real] at h
    exact h
  change Yᴴ * alphaConj D 1 Jop - Jhalf * Yᴴ =
    ((Real.exp (z + 1) : ℝ) : ℂ) •
      (alphaConj D (Complex.I * (v : ℂ)) (adFunc D (fun k => ckgFilter ckgFilterConst k (-z - 2)) u) * Y -
        Y * alphaConj D (Complex.I * (v : ℂ) + (1 / 2 : ℂ))
          (adFunc D (fun k => ckgFilter ckgFilterConst k (-z - 2)) u))ᴴ
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    smul_sub, ← Matrix.mul_smul, ← Matrix.smul_mul, ← hL1, ← hL2]

/-- Single-letter commutator against `ν = Y * Yᴴ`:
for `L ≥ L₁`, `|v| ≤ L^3`, `|z| ≤ L`, `x ∈ B`, `u ≠ 0`:
`trNorm (J * ν - ν * α_1(J)) ≤ (1 + exp(L + 1)) * exp(-(1/2) * L^4)` where `J = α_{iv}(J_{x,u}(z))`. -/
lemma trNorm_ckgJump_comm_nu_le {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    (Λ B : Finset (Site d)) (hB : B ⊆ Λ) {L : ℝ} (Y : Op d q Λ) (hY : hsNorm Y = 1)
    {x : Site d} (hx : x ∈ B) {u : Fin (4 ^ q)}
    {v z : ℝ} (hz : |z| ≤ L)
    (hpt1 : hsNorm (ckgB (inducedHam I Λ) (hB hx) u v z Y) ≤ Real.exp (-(1 / 2 : ℝ) * L ^ 4))
    (hpt2 : hsNorm (ckgB (inducedHam I Λ) (hB hx) u v (-z - 2) Y) ≤ Real.exp (-(1 / 2 : ℝ) * L ^ 4)) :
    let D := inducedHam I Λ
    let ν := Y * Yᴴ
    let Jop := alphaConj D (Complex.I * (v : ℂ)) (ckgJump D (hB hx) u z)
    trNorm (Jop * ν - ν * alphaConj D 1 Jop) ≤
      (1 + Real.exp (L + 1)) * Real.exp (-(1 / 2 : ℝ) * L ^ 4) := by
  intro D ν Jop
  have hD : D.IsHermitian := inducedHam_isHermitian_21 I Λ
  have huH : (onSitePauli (hB hx) u).IsHermitian := onSitePauli_isHermitian_21 (hB hx) u
  have hYh : hsNorm Yᴴ = 1 := by rw [hsNorm_conjTranspose_21, hY]
  let Jhalf : Op d q Λ := alphaConj D (Complex.I * (v : ℂ) + (1 / 2 : ℂ)) (ckgJump D (hB hx) u z)
  have h1 : trNorm (Jop * ν - Y * Jhalf * Yᴴ) ≤ Real.exp (-(1 / 2 : ℝ) * L ^ 4) := by
    have heq : Jop * ν - Y * Jhalf * Yᴴ = ckgB D (hB hx) u v z Y * Yᴴ := by
      change Jop * (Y * Yᴴ) - Y * Jhalf * Yᴴ = (Jop * Y - Y * Jhalf) * Yᴴ
      rw [Matrix.sub_mul, ← Matrix.mul_assoc]
    rw [heq]
    exact (trNorm_mul_le_hsNorm_mul_hsNorm _ Yᴴ).trans (by rw [hYh, mul_one]; exact hpt1)
  have hadj_id : Yᴴ * alphaConj D 1 Jop - Jhalf * Yᴴ =
      ((Real.exp (z + 1) : ℝ) : ℂ) • (ckgB D (hB hx) u v (-z - 2) Y)ᴴ :=
    ckgBCoupling_adjoint_shift hD huH Y v z
  have h2 : trNorm (Y * Jhalf * Yᴴ - ν * alphaConj D 1 Jop) ≤
      Real.exp (L + 1) * Real.exp (-(1 / 2 : ℝ) * L ^ 4) := by
    have heq : Y * Jhalf * Yᴴ - ν * alphaConj D 1 Jop =
        (-((Real.exp (z + 1) : ℝ) : ℂ)) • (Y * (ckgB D (hB hx) u v (-z - 2) Y)ᴴ) := by
      have hsub : Y * Jhalf * Yᴴ - ν * alphaConj D 1 Jop = -(Y * (Yᴴ * alphaConj D 1 Jop - Jhalf * Yᴴ)) := by
        dsimp only [ν]; rw [Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc]; abel
      rw [hsub, hadj_id, Matrix.mul_smul, neg_smul]
    rw [heq, trNorm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have htr : trNorm (Y * (ckgB D (hB hx) u v (-z - 2) Y)ᴴ) ≤ Real.exp (-(1 / 2 : ℝ) * L ^ 4) := by
      refine (trNorm_mul_le_hsNorm_mul_hsNorm Y _).trans ?_
      rw [hY, one_mul, hsNorm_conjTranspose_21]; exact hpt2
    have hexp : Real.exp (z + 1) ≤ Real.exp (L + 1) :=
      Real.exp_le_exp.mpr (by linarith only [(abs_le.mp hz).2])
    exact mul_le_mul hexp htr (trNorm_nonneg _) (Real.exp_pos _).le
  have hsplit : Jop * ν - ν * alphaConj D 1 Jop =
      (Jop * ν - Y * Jhalf * Yᴴ) + (Y * Jhalf * Yᴴ - ν * alphaConj D 1 Jop) := by abel
  rw [hsplit]
  exact (trNorm_add_le _ _).trans (by linarith only [h1, h2])

end FilteredWords

end QuantumThermalization
