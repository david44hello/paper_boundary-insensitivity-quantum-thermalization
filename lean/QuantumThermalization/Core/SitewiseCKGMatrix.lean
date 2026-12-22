-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import QuantumThermalization.Core.GaussianCKGAlgebra
public import QuantumThermalization.Core.QuantumEntropyCore

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sitewise Gaussian CKG Parent-Operator Identity for Arbitrary Finite Hermitian Matrices (§1.1)

For ANY finite index type `n` (`[Fintype n] [DecidableEq n]`), ANY Hermitian Hamiltonian
`D : Matrix n n ℂ` (`hD : D.IsHermitian`), and ANY Hermitian jump operator `u : Matrix n n ℂ`
(`hu : u.IsHermitian`), this module constructs the exact finite-dimensional:
- unnormalized Gibbs matrix `e^{-D}` and canonical purification `e^{-D/2}`,
- complex-time Heisenberg evolution `α_w(O) = e^{w D} O e^{-w D}`,
- Gaussian-filtered jump `J_u(z)`, loss operator `R_u`, coherent correction `H_c(u)`,
- single-letter Schrödinger generator `ℒ_{u,*}`, parent operator `𝒜_u`, and annihilator `B_u(v, z)`,

and proves unconditionally (using `GaussianCKGAlgebra`) items 1–4:
1. `annihOp_gibbsSqrt_eq_zero`: `B_u(v, z) Ω = 0` for every `v, z : ℝ`;
2. `toEig_parentOp`: exact eigenbasis formula matching `m(ad_D) R_u` left/right
   and the KMS-weighted jump term;
3. `parentOp_gibbsSqrt_eq_zero` and `schrodingerOp_gibbs_eq_zero`: sitewise annihilation
   `𝒜_u(e^{-D/2}) = 0` and Gibbs stationarity `ℒ_{u,*}(e^{-D}) = 0` (holding for every
   finite Hermitian `D`, including arbitrary exterior perturbations `D + K`);
4. `parentOp_selfAdjoint` and `parentOp_preserves_conjTranspose`: KMS detailed balance
   and adjoint preservation;

and conditionally on the 1D classical Fourier transform `hSech`
(`∫ sech(2π v) e^{i v a} dv = (1/2) sech(a/4)`):
5. `parentOp_inner_eq_annih_integrated` and `parentOp_dirichlet_nonneg`: exact Lebesgue
   double-integral parent factorization `⟨Y, 𝒜_u Y⟩_HS = ∫∫ ‖B_u(v, z) Y‖₂² dμ(v, z) ≥ 0`.
-/

@[expose] public section

open Finset
open scoped ComplexOrder Matrix

namespace QuantumThermalization

section SitewiseCKG

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Unitary change-of-basis into the eigenbasis of a Hermitian matrix `D`: `Uᴴ M U`. -/
noncomputable def toEig {D : Matrix n n ℂ} (hD : D.IsHermitian) (M : Matrix n n ℂ) :
    Matrix n n ℂ :=
  let U : Matrix n n ℂ := (hD.eigenvectorUnitary : Matrix n n ℂ)
  Uᴴ * M * U

/-- Unitary change-of-basis out of the eigenbasis of a Hermitian matrix `D`: `U M Uᴴ`. -/
noncomputable def fromEig {D : Matrix n n ℂ} (hD : D.IsHermitian) (M : Matrix n n ℂ) :
    Matrix n n ℂ :=
  let U : Matrix n n ℂ := (hD.eigenvectorUnitary : Matrix n n ℂ)
  U * M * Uᴴ

lemma toEig_fromEig {D : Matrix n n ℂ} (hD : D.IsHermitian) (M : Matrix n n ℂ) :
    toEig hD (fromEig hD M) = M := by
  let U : Matrix n n ℂ := (hD.eigenvectorUnitary : Matrix n n ℂ)
  have hU_mem : U ∈ Matrix.unitaryGroup n ℂ := hD.eigenvectorUnitary.property
  have hUhU : Uᴴ * U = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using hU_mem
  change Uᴴ * (U * M * Uᴴ) * U = M
  calc
    Uᴴ * (U * M * Uᴴ) * U = (Uᴴ * U) * M * (Uᴴ * U) := by simp [Matrix.mul_assoc]
    _ = M := by rw [hUhU, Matrix.one_mul, Matrix.mul_one]

lemma fromEig_toEig {D : Matrix n n ℂ} (hD : D.IsHermitian) (M : Matrix n n ℂ) :
    fromEig hD (toEig hD M) = M := by
  let U : Matrix n n ℂ := (hD.eigenvectorUnitary : Matrix n n ℂ)
  have hU_mem : U ∈ Matrix.unitaryGroup n ℂ := hD.eigenvectorUnitary.property
  have hUUh : U * Uᴴ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hU_mem
  change U * (Uᴴ * M * U) * Uᴴ = M
  calc
    U * (Uᴴ * M * U) * Uᴴ = (U * Uᴴ) * M * (U * Uᴴ) := by simp [Matrix.mul_assoc]
    _ = M := by rw [hUUh, Matrix.one_mul, Matrix.mul_one]

lemma toEig_mul {D : Matrix n n ℂ} (hD : D.IsHermitian) (A B : Matrix n n ℂ) :
    toEig hD (A * B) = toEig hD A * toEig hD B := by
  let U : Matrix n n ℂ := (hD.eigenvectorUnitary : Matrix n n ℂ)
  have hU_mem : U ∈ Matrix.unitaryGroup n ℂ := hD.eigenvectorUnitary.property
  have hUUh : U * Uᴴ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hU_mem
  change Uᴴ * (A * B) * U = (Uᴴ * A * U) * (Uᴴ * B * U)
  calc
    Uᴴ * (A * B) * U = Uᴴ * A * 1 * B * U := by simp [Matrix.mul_assoc]
    _ = Uᴴ * A * (U * Uᴴ) * B * U := by rw [hUUh]
    _ = (Uᴴ * A * U) * (Uᴴ * B * U) := by simp [Matrix.mul_assoc]

lemma toEig_conjTranspose {D : Matrix n n ℂ} (hD : D.IsHermitian) (A : Matrix n n ℂ) :
    toEig hD Aᴴ = (toEig hD A)ᴴ := by
  simp [toEig, Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma toEig_hermitian {D u : Matrix n n ℂ} (hD : D.IsHermitian) (hu : u.IsHermitian) :
    (toEig hD u).IsHermitian := by
  change (toEig hD u)ᴴ = toEig hD u
  rw [← toEig_conjTranspose, hu.eq]

lemma trace_toEig {D : Matrix n n ℂ} (hD : D.IsHermitian) (A : Matrix n n ℂ) :
    (toEig hD A).trace = A.trace := by
  let U : Matrix n n ℂ := (hD.eigenvectorUnitary : Matrix n n ℂ)
  have hU_mem : U ∈ Matrix.unitaryGroup n ℂ := hD.eigenvectorUnitary.property
  have hUUh : U * Uᴴ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hU_mem
  change (Uᴴ * A * U).trace = A.trace
  rw [Matrix.trace_mul_cycle, hUUh, Matrix.one_mul]

/-- Unnormalized Gibbs density `e^{-D}` in the eigenbasis of `D`. -/
noncomputable def gibbsUnnorm {D : Matrix n n ℂ} (hD : D.IsHermitian) : Matrix n n ℂ :=
  fromEig hD (Matrix.diagonal (fun i => (Real.exp (-(hD.eigenvalues i)) : ℂ)))

/-- Unnormalized canonical Gibbs purification `e^{-D/2}` in the eigenbasis of `D`. -/
noncomputable def gibbsSqrtUnnorm {D : Matrix n n ℂ} (hD : D.IsHermitian) : Matrix n n ℂ :=
  fromEig hD (Matrix.diagonal (fun i => (Real.exp (-(hD.eigenvalues i) / 2) : ℂ)))

/-- Complex-time automorphism `α_w(O) = e^{w D} O e^{-w D}` in the eigenbasis of `D`. -/
noncomputable def alphaOp {D : Matrix n n ℂ} (hD : D.IsHermitian) (w : ℂ) (O : Matrix n n ℂ) :
    Matrix n n ℂ :=
  fromEig hD (Matrix.of fun i j =>
    Complex.exp (w * ((hD.eigenvalues i - hD.eigenvalues j : ℝ) : ℂ)) * toEig hD O i j)

/-- Gaussian-filtered jump operator `J_u(z)` in the eigenbasis of `D`. -/
noncomputable def jumpOp {D : Matrix n n ℂ} (hD : D.IsHermitian) (c₀ : ℝ)
    (u : Matrix n n ℂ) (z : ℝ) : Matrix n n ℂ :=
  fromEig hD (Matrix.of fun i j =>
    (ckgFilter c₀ (hD.eigenvalues i - hD.eigenvalues j) z : ℂ) * toEig hD u i j)

/-- Sitewise annihilator `B_u(v, z) Y = α_{iv}(J_u(z)) Y - Y α_{iv + 1/2}(J_u(z))`. -/
noncomputable def annihOp {D : Matrix n n ℂ} (hD : D.IsHermitian) (c₀ : ℝ)
    (u : Matrix n n ℂ) (v z : ℝ) (Y : Matrix n n ℂ) : Matrix n n ℂ :=
  alphaOp hD (Complex.I * (v : ℂ)) (jumpOp hD c₀ u z) * Y -
    Y * alphaOp hD (Complex.I * (v : ℂ) + (1 / 2 : ℂ)) (jumpOp hD c₀ u z)

/-- Loss operator `R_u = ∫ γ(z) J_u(z)ᴴ J_u(z) dz` in the eigenbasis of `D`. -/
noncomputable def lossOp {D : Matrix n n ℂ} (hD : D.IsHermitian) (c₀ : ℝ)
    (u : Matrix n n ℂ) : Matrix n n ℂ :=
  fromEig hD (Matrix.of fun i j =>
    ∑ k : n,
      (ckgOverlap c₀ (hD.eigenvalues k - hD.eigenvalues i)
        (hD.eigenvalues k - hD.eigenvalues j) : ℂ) *
      star (toEig hD u k i) * toEig hD u k j)

/-- Coherent correction `H_c(u) = (i / 2) tanh(ad_D / 4) R_u` in the eigenbasis of `D`. -/
noncomputable def cohOp {D : Matrix n n ℂ} (hD : D.IsHermitian) (c₀ : ℝ)
    (u : Matrix n n ℂ) : Matrix n n ℂ :=
  fromEig hD (Matrix.of fun i j =>
    (Complex.I / 2) * (Real.tanh ((hD.eigenvalues i - hD.eigenvalues j) / 4) : ℂ) *
      toEig hD (lossOp hD c₀ u) i j)

/-- Weighted loss operator `m(ad_D) R_u` with multiplier `m(a) = (1/2) sech(a/4)`. -/
noncomputable def weightedLossOp {D : Matrix n n ℂ} (hD : D.IsHermitian) (c₀ : ℝ)
    (u : Matrix n n ℂ) : Matrix n n ℂ :=
  fromEig hD (Matrix.of fun i j =>
    (ckgSechHalf (hD.eigenvalues i - hD.eigenvalues j) : ℂ) *
      toEig hD (lossOp hD c₀ u) i j)

/-- Single-letter Schrödinger generator
`ℒ_{u,*}(ρ) = -i [H_c(u), ρ] + ∫ γ(z) J_u(z) ρ J_u(z)ᴴ dz - (1/2) {R_u, ρ}`. -/
noncomputable def schrodingerOp {D : Matrix n n ℂ} (hD : D.IsHermitian) (c₀ : ℝ)
    (u ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  -Complex.I • (cohOp hD c₀ u * ρ - ρ * cohOp hD c₀ u) +
    fromEig hD (Matrix.of fun i j =>
      ∑ k : n, ∑ l : n,
        (ckgOverlap c₀ (hD.eigenvalues i - hD.eigenvalues k)
          (hD.eigenvalues j - hD.eigenvalues l) : ℂ) *
        toEig hD u i k * toEig hD ρ k l * star (toEig hD u j l)) -
    (1 / 2 : ℂ) • (lossOp hD c₀ u * ρ + ρ * lossOp hD c₀ u)

/-- KMS-weighted parent operator `𝒜_u(Y) = -σ^{-1/4} ℒ_{u,*}(σ^{1/4} Y σ^{1/4}) σ^{-1/4}`
(independent of the partition function `Z_D`). -/
noncomputable def parentOp {D : Matrix n n ℂ} (hD : D.IsHermitian) (c₀ : ℝ)
    (u Y : Matrix n n ℂ) : Matrix n n ℂ :=
  let weightedY := fromEig hD (Matrix.of fun k l =>
    (Real.exp (-(hD.eigenvalues k + hD.eigenvalues l) / 4) : ℂ) * toEig hD Y k l)
  fromEig hD (Matrix.of fun i j =>
    -((Real.exp ((hD.eigenvalues i + hD.eigenvalues j) / 4) : ℂ) *
      toEig hD (schrodingerOp hD c₀ u weightedY) i j))

/-- §1.1 Annihilation of the canonical purification:
every sitewise annihilator `B_u(v, z)` kills `Ω ∝ e^{-D/2}` identically for all `v, z : ℝ`. -/
theorem annihOp_gibbsSqrt_eq_zero {D : Matrix n n ℂ} (hD : D.IsHermitian)
    (c₀ : ℝ) (u : Matrix n n ℂ) (v z : ℝ) :
    annihOp hD c₀ u v z (gibbsSqrtUnnorm hD) = 0 := by
  have hto : toEig hD (annihOp hD c₀ u v z (gibbsSqrtUnnorm hD)) = 0 := by
    unfold annihOp
    have hto_sub : ∀ A B : Matrix n n ℂ, toEig hD (A - B) = toEig hD A - toEig hD B := fun A B => by
      simp [toEig, Matrix.mul_sub, Matrix.sub_mul]
    rw [hto_sub, toEig_mul, toEig_mul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.zero_apply, Matrix.mul_apply,
      gibbsSqrtUnnorm, alphaOp, jumpOp, toEig_fromEig, Matrix.diagonal_apply,
      mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Matrix.of_apply]
    have hexp :
        Complex.exp (Complex.I * (v : ℂ) * ((hD.eigenvalues i - hD.eigenvalues j : ℝ) : ℂ)) *
            (Real.exp (-(hD.eigenvalues j) / 2) : ℂ) =
          (Real.exp (-(hD.eigenvalues i) / 2) : ℂ) *
            Complex.exp ((Complex.I * (v : ℂ) + (1 / 2 : ℂ)) *
              ((hD.eigenvalues i - hD.eigenvalues j : ℝ) : ℂ)) := by
      rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      Complex.exp (Complex.I * ↑v * ↑(hD.eigenvalues i - hD.eigenvalues j)) *
          (↑(ckgFilter c₀ (hD.eigenvalues i - hD.eigenvalues j) z) * toEig hD u i j) *
          ↑(Real.exp (-hD.eigenvalues j / 2)) -
        ↑(Real.exp (-hD.eigenvalues i / 2)) *
          (Complex.exp ((Complex.I * ↑v + 1 / 2) * ↑(hD.eigenvalues i - hD.eigenvalues j)) *
            (↑(ckgFilter c₀ (hD.eigenvalues i - hD.eigenvalues j) z) * toEig hD u i j))
        = (Complex.exp (Complex.I * ↑v * ↑(hD.eigenvalues i - hD.eigenvalues j)) *
            ↑(Real.exp (-hD.eigenvalues j / 2)) -
           ↑(Real.exp (-hD.eigenvalues i / 2)) *
            Complex.exp ((Complex.I * ↑v + 1 / 2) * ↑(hD.eigenvalues i - hD.eigenvalues j))) *
          (↑(ckgFilter c₀ (hD.eigenvalues i - hD.eigenvalues j) z) * toEig hD u i j) := by ring
      _ = 0 := by rw [hexp, sub_self, zero_mul]
  calc
    annihOp hD c₀ u v z (gibbsSqrtUnnorm hD)
      = fromEig hD (toEig hD (annihOp hD c₀ u v z (gibbsSqrtUnnorm hD))) := (fromEig_toEig hD _).symm
    _ = fromEig hD 0 := by rw [hto]
    _ = 0 := by simp [fromEig]

/-- §1.1 Exact eigenbasis formula for `parentOp`:
the left and right loss+coherent terms collapse to `weightedLossOp = m(ad_D) R_u`,
and the jump term carries the exact KMS weight `exp((E_i + E_j - E_k - E_l) / 4)`. -/
theorem toEig_parentOp {D : Matrix n n ℂ} (hD : D.IsHermitian) (c₀ : ℝ)
    (u Y : Matrix n n ℂ) (i j : n) :
    toEig hD (parentOp hD c₀ u Y) i j =
      (∑ k : n, toEig hD (weightedLossOp hD c₀ u) i k * toEig hD Y k j) +
      (∑ l : n, toEig hD Y i l * toEig hD (weightedLossOp hD c₀ u) l j) -
      ∑ k : n, ∑ l : n,
        (Real.exp ((hD.eigenvalues i + hD.eigenvalues j -
          hD.eigenvalues k - hD.eigenvalues l) / 4) : ℂ) *
        (ckgOverlap c₀ (hD.eigenvalues i - hD.eigenvalues k)
          (hD.eigenvalues j - hD.eigenvalues l) : ℂ) *
        toEig hD u i k * toEig hD Y k l * star (toEig hD u j l) := by
  let E := hD.eigenvalues
  let R' := toEig hD (lossOp hD c₀ u)
  let Y' := toEig hD Y
  let u' := toEig hD u
  unfold parentOp schrodingerOp
  rw [toEig_fromEig]
  simp only [Matrix.of_apply]
  have hto_lin : ∀ A B : Matrix n n ℂ, toEig hD (A + B) = toEig hD A + toEig hD B := fun A B => by
    simp [toEig, Matrix.mul_add, Matrix.add_mul]
  have hto_sub : ∀ A B : Matrix n n ℂ, toEig hD (A - B) = toEig hD A - toEig hD B := fun A B => by
    simp [toEig, Matrix.mul_sub, Matrix.sub_mul]
  have hto_smul : ∀ (a : ℂ) (A : Matrix n n ℂ), toEig hD (a • A) = a • toEig hD A := fun a A => by
    simp [toEig]
  rw [hto_sub, hto_lin, hto_smul, hto_sub, hto_smul, hto_lin,
    toEig_mul, toEig_mul, toEig_mul, toEig_mul, toEig_fromEig, toEig_fromEig]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.of_apply]
  -- Simplify left loss+coherent sum
  have hleft :
      -((Real.exp ((E i + E j) / 4) : ℂ) *
        (-Complex.I * (∑ k : n, toEig hD (cohOp hD c₀ u) i k *
            ((Real.exp (-(E k + E j) / 4) : ℂ) * Y' k j)) -
         (1 / 2 : ℂ) * (∑ k : n, R' i k *
            ((Real.exp (-(E k + E j) / 4) : ℂ) * Y' k j)))) =
      ∑ k : n, toEig hD (weightedLossOp hD c₀ u) i k * Y' k j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcoh : toEig hD (cohOp hD c₀ u) i k =
        (Complex.I / 2) * (Real.tanh ((E i - E k) / 4) : ℂ) * R' i k := by
      simp [cohOp, toEig_fromEig, E, R']
    have hwl : toEig hD (weightedLossOp hD c₀ u) i k =
        (ckgSechHalf (E i - E k) : ℂ) * R' i k := by
      simp [weightedLossOp, toEig_fromEig, E, R']
    rw [hcoh, hwl]
    have hdb := exp_mul_one_sub_tanh_div_two (E i - E k)
    have hdbC : (Real.exp ((E i - E k) / 4) : ℂ) *
        (1 - (Real.tanh ((E i - E k) / 4) : ℂ)) / 2 =
        (ckgSechHalf (E i - E k) : ℂ) := by
      exact_mod_cast hdb
    have hexp :
        (Real.exp ((E i + E j) / 4) : ℂ) * (Real.exp (-(E k + E j) / 4) : ℂ) =
          (Real.exp ((E i - E k) / 4) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      congr 2
      ring
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      -((Real.exp ((E i + E j) / 4) : ℂ) *
          (-Complex.I * ((Complex.I / 2) * (Real.tanh ((E i - E k) / 4) : ℂ) * R' i k *
              ((Real.exp (-(E k + E j) / 4) : ℂ) * Y' k j)) -
           (1 / 2 : ℂ) * (R' i k * ((Real.exp (-(E k + E j) / 4) : ℂ) * Y' k j))))
        = (((Real.exp ((E i + E j) / 4) : ℂ) * (Real.exp (-(E k + E j) / 4) : ℂ)) *
            (1 - (Real.tanh ((E i - E k) / 4) : ℂ)) / 2) * R' i k * Y' k j := by
          linear_combination
            ((Real.exp ((E i + E j) / 4) : ℂ) * (Real.exp (-(E k + E j) / 4) : ℂ) *
              (Real.tanh ((E i - E k) / 4) : ℂ) * R' i k * Y' k j / 2) * hI2
      _ = (ckgSechHalf (E i - E k) : ℂ) * R' i k * Y' k j := by rw [hexp, hdbC]
  -- Simplify right loss+coherent sum
  have hright :
      -((Real.exp ((E i + E j) / 4) : ℂ) *
        (Complex.I * (∑ l : n, ((Real.exp (-(E i + E l) / 4) : ℂ) * Y' i l) *
            toEig hD (cohOp hD c₀ u) l j) -
         (1 / 2 : ℂ) * (∑ l : n, ((Real.exp (-(E i + E l) / 4) : ℂ) * Y' i l) * R' l j))) =
      ∑ l : n, Y' i l * toEig hD (weightedLossOp hD c₀ u) l j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hcoh : toEig hD (cohOp hD c₀ u) l j =
        (Complex.I / 2) * (Real.tanh ((E l - E j) / 4) : ℂ) * R' l j := by
      simp [cohOp, toEig_fromEig, E, R']
    have hwl : toEig hD (weightedLossOp hD c₀ u) l j =
        (ckgSechHalf (E l - E j) : ℂ) * R' l j := by
      simp [weightedLossOp, toEig_fromEig, E, R']
    rw [hcoh, hwl]
    have hdb := exp_neg_mul_one_add_tanh_div_two (E l - E j)
    have hdbC : (Real.exp (-(E l - E j) / 4) : ℂ) *
        (1 + (Real.tanh ((E l - E j) / 4) : ℂ)) / 2 =
        (ckgSechHalf (E l - E j) : ℂ) := by
      exact_mod_cast hdb
    have hexp :
        (Real.exp ((E i + E j) / 4) : ℂ) * (Real.exp (-(E i + E l) / 4) : ℂ) =
          (Real.exp (-(E l - E j) / 4) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      congr 2
      ring
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      -((Real.exp ((E i + E j) / 4) : ℂ) *
          (Complex.I * (((Real.exp (-(E i + E l) / 4) : ℂ) * Y' i l) *
              ((Complex.I / 2) * (Real.tanh ((E l - E j) / 4) : ℂ) * R' l j)) -
           (1 / 2 : ℂ) * (((Real.exp (-(E i + E l) / 4) : ℂ) * Y' i l) * R' l j)))
        = Y' i l * ((((Real.exp ((E i + E j) / 4) : ℂ) * (Real.exp (-(E i + E l) / 4) : ℂ)) *
            (1 + (Real.tanh ((E l - E j) / 4) : ℂ)) / 2) * R' l j) := by
          linear_combination
            -((Real.exp ((E i + E j) / 4) : ℂ) * (Real.exp (-(E i + E l) / 4) : ℂ) *
              (Real.tanh ((E l - E j) / 4) : ℂ) * Y' i l * R' l j / 2) * hI2
      _ = Y' i l * ((ckgSechHalf (E l - E j) : ℂ) * R' l j) := by rw [hexp, hdbC]
  -- Simplify jump sum
  have hjump :
      (Real.exp ((E i + E j) / 4) : ℂ) *
        ∑ k : n, ∑ l : n,
          (ckgOverlap c₀ (E i - E k) (E j - E l) : ℂ) * u' i k *
            ((Real.exp (-(E k + E l) / 4) : ℂ) * Y' k l) * star (u' j l) =
      ∑ k : n, ∑ l : n,
        (Real.exp ((E i + E j - E k - E l) / 4) : ℂ) *
        (ckgOverlap c₀ (E i - E k) (E j - E l) : ℂ) * u' i k * Y' k l * star (u' j l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hexp :
        (Real.exp ((E i + E j) / 4) : ℂ) * (Real.exp (-(E k + E l) / 4) : ℂ) =
          (Real.exp ((E i + E j - E k - E l) / 4) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      congr 2
      ring
    calc
      (Real.exp ((E i + E j) / 4) : ℂ) *
          ((ckgOverlap c₀ (E i - E k) (E j - E l) : ℂ) * u' i k *
            ((Real.exp (-(E k + E l) / 4) : ℂ) * Y' k l) * star (u' j l))
        = ((Real.exp ((E i + E j) / 4) : ℂ) * (Real.exp (-(E k + E l) / 4) : ℂ)) *
            (ckgOverlap c₀ (E i - E k) (E j - E l) : ℂ) * u' i k * Y' k l * star (u' j l) := by
          ring
      _ = (Real.exp ((E i + E j - E k - E l) / 4) : ℂ) *
            (ckgOverlap c₀ (E i - E k) (E j - E l) : ℂ) * u' i k * Y' k l * star (u' j l) := by
          rw [hexp]
  -- Combine all three pieces algebraically
  have hcomb :
      -((Real.exp ((E i + E j) / 4) : ℂ) *
        (-Complex.I *
            ((∑ k : n, toEig hD (cohOp hD c₀ u) i k *
                ((Real.exp (-(E k + E j) / 4) : ℂ) * Y' k j)) -
             ∑ l : n, ((Real.exp (-(E i + E l) / 4) : ℂ) * Y' i l) *
                toEig hD (cohOp hD c₀ u) l j) +
          (∑ k : n, ∑ l : n,
            (ckgOverlap c₀ (E i - E k) (E j - E l) : ℂ) * u' i k *
              ((Real.exp (-(E k + E l) / 4) : ℂ) * Y' k l) * star (u' j l)) -
          (1 / 2 : ℂ) *
            ((∑ k : n, R' i k * ((Real.exp (-(E k + E j) / 4) : ℂ) * Y' k j)) +
             ∑ l : n, ((Real.exp (-(E i + E l) / 4) : ℂ) * Y' i l) * R' l j))) =
      (-((Real.exp ((E i + E j) / 4) : ℂ) *
        (-Complex.I * (∑ k : n, toEig hD (cohOp hD c₀ u) i k *
            ((Real.exp (-(E k + E j) / 4) : ℂ) * Y' k j)) -
         (1 / 2 : ℂ) * (∑ k : n, R' i k *
            ((Real.exp (-(E k + E j) / 4) : ℂ) * Y' k j))))) +
      (-((Real.exp ((E i + E j) / 4) : ℂ) *
        (Complex.I * (∑ l : n, ((Real.exp (-(E i + E l) / 4) : ℂ) * Y' i l) *
            toEig hD (cohOp hD c₀ u) l j) -
         (1 / 2 : ℂ) * (∑ l : n, ((Real.exp (-(E i + E l) / 4) : ℂ) * Y' i l) * R' l j)))) -
      ((Real.exp ((E i + E j) / 4) : ℂ) *
        ∑ k : n, ∑ l : n,
          (ckgOverlap c₀ (E i - E k) (E j - E l) : ℂ) * u' i k *
            ((Real.exp (-(E k + E l) / 4) : ℂ) * Y' k l) * star (u' j l)) := by
    ring
  rw [hcomb, hleft, hright, hjump]

/-- §1.1 Sitewise annihilation of the canonical purification by the parent operator:
`𝒜_u(e^{-D/2}) = 0` for every finite Hermitian `D` and every Hermitian jump `u`. -/
theorem parentOp_gibbsSqrt_eq_zero {D u : Matrix n n ℂ}
    (hD : D.IsHermitian) (hu : u.IsHermitian) (c₀ : ℝ) :
    parentOp hD c₀ u (gibbsSqrtUnnorm hD) = 0 := by
  let E := hD.eigenvalues
  let u' := toEig hD u
  have hu' : ∀ a b, star (u' a b) = u' b a := fun a b => by
    have h := congr_fun (congr_fun (toEig_hermitian hD hu).eq b) a
    simpa [Matrix.conjTranspose_apply] using h
  have hto : toEig hD (parentOp hD c₀ u (gibbsSqrtUnnorm hD)) = 0 := by
    ext i j
    rw [toEig_parentOp]
    simp only [Matrix.zero_apply, gibbsSqrtUnnorm, toEig_fromEig, Matrix.diagonal_apply,
      mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    have hwl : ∀ a b, toEig hD (weightedLossOp hD c₀ u) a b =
        (ckgSechHalf (E a - E b) : ℂ) *
          ∑ k : n, (ckgOverlap c₀ (E k - E a) (E k - E b) : ℂ) *
            star (u' k a) * u' k b := fun a b => by
      simp [weightedLossOp, lossOp, toEig_fromEig, E, u']
    rw [hwl i j, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    change
      (ckgSechHalf (E i - E j) : ℂ) *
            ((ckgOverlap c₀ (E k - E i) (E k - E j) : ℂ) * star (u' k i) * u' k j) *
            (Real.exp (-E j / 2) : ℂ) +
          (Real.exp (-E i / 2) : ℂ) *
            ((ckgSechHalf (E i - E j) : ℂ) *
              ((ckgOverlap c₀ (E k - E i) (E k - E j) : ℂ) * star (u' k i) * u' k j)) -
        (Real.exp ((E i + E j - E k - E k) / 4) : ℂ) *
            (ckgOverlap c₀ (E i - E k) (E j - E k) : ℂ) *
          u' i k * (Real.exp (-E k / 2) : ℂ) * star (u' j k) = 0
    have he : E i + E j - E k - E k = E i + E j - 2 * E k := by ring
    rw [he]
    rw [← hu' k i, hu' j k]
    have hover :
        ckgOverlap c₀ (E i - E k) (E j - E k) =
          Real.exp ((2 * E k - E i - E j) / 2) * ckgOverlap c₀ (E k - E i) (E k - E j) := by
      have h := ckgOverlap_neg c₀ (E k - E i) (E k - E j)
      have e1 : -(E k - E i) = E i - E k := by ring
      have e2 : -(E k - E j) = E j - E k := by ring
      have e3 : ((E k - E i) + (E k - E j)) / 2 = (2 * E k - E i - E j) / 2 := by ring
      rw [e1, e2, e3] at h
      exact h
    have hoverC :
        (ckgOverlap c₀ (E i - E k) (E j - E k) : ℂ) =
          (Real.exp ((2 * E k - E i - E j) / 2) : ℂ) *
            (ckgOverlap c₀ (E k - E i) (E k - E j) : ℂ) := by
      exact_mod_cast hover
    rw [hoverC]
    have hcosh :
        ckgSechHalf (E i - E j) * (Real.exp (-E j / 2) + Real.exp (-E i / 2)) =
          Real.exp ((E i + E j - 2 * E k) / 4) * Real.exp (-E k / 2) *
            Real.exp ((2 * E k - E i - E j) / 2) := by
      have hsyl := ckg_sylvester_identity (E i) (E j)
      have hsech : ckgSechHalf (E i - E j) = ((1 : ℝ) / 2) * (Real.cosh ((E i - E j) / 4))⁻¹ := by
        unfold ckgSechHalf
        rw [mul_inv, mul_comm]
        ring
      have hrhs :
          Real.exp ((E i + E j - 2 * E k) / 4) * Real.exp (-E k / 2) *
              Real.exp ((2 * E k - E i - E j) / 2) =
            Real.exp (-(E i + E j) / 4) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [hsech, hrhs]
      linarith [show ((1 : ℝ) / 2) * (Real.cosh ((E i - E j) / 4))⁻¹ *
            (Real.exp (-E j / 2) + Real.exp (-E i / 2)) =
          ((1 : ℝ) / 2) * (Real.exp (-E i / 2) + Real.exp (-E j / 2)) *
            (Real.cosh ((E i - E j) / 4))⁻¹ by ring]
    have hcoshC :
        (ckgSechHalf (E i - E j) : ℂ) *
            ((Real.exp (-E j / 2) : ℂ) + (Real.exp (-E i / 2) : ℂ)) =
          (Real.exp ((E i + E j - 2 * E k) / 4) : ℂ) * (Real.exp (-E k / 2) : ℂ) *
            (Real.exp ((2 * E k - E i - E j) / 2) : ℂ) := by
      exact_mod_cast hcosh
    linear_combination
      ((ckgOverlap c₀ (E k - E i) (E k - E j) : ℂ) * star (u' k i) * u' k j) * hcoshC
  calc
    parentOp hD c₀ u (gibbsSqrtUnnorm hD)
      = fromEig hD (toEig hD (parentOp hD c₀ u (gibbsSqrtUnnorm hD))) := (fromEig_toEig hD _).symm
    _ = fromEig hD 0 := by rw [hto]
    _ = 0 := by simp [fromEig]

/-- §1.1 Sitewise stationarity of the Gibbs state `ℒ_{u,*}(e^{-D}) = 0` for every
finite Hermitian `D` (including arbitrary exterior perturbations `D + K`) and every
Hermitian jump operator `u`. -/
theorem schrodingerOp_gibbs_eq_zero {D u : Matrix n n ℂ}
    (hD : D.IsHermitian) (hu : u.IsHermitian) (c₀ : ℝ) :
    schrodingerOp hD c₀ u (gibbsUnnorm hD) = 0 := by
  have hp := parentOp_gibbsSqrt_eq_zero hD hu c₀
  have hweighted :
      fromEig hD (Matrix.of fun k l =>
        (Real.exp (-(hD.eigenvalues k + hD.eigenvalues l) / 4) : ℂ) *
          toEig hD (gibbsSqrtUnnorm hD) k l) = gibbsUnnorm hD := by
    unfold gibbsUnnorm gibbsSqrtUnnorm
    congr 1
    ext k l
    simp only [toEig_fromEig, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 2
      ring
    · simp [hkl]
  have hto : toEig hD (schrodingerOp hD c₀ u (gibbsUnnorm hD)) = 0 := by
    have hto0 : toEig hD (0 : Matrix n n ℂ) = 0 := by simp [toEig]
    have hp_eig : toEig hD (parentOp hD c₀ u (gibbsSqrtUnnorm hD)) = 0 := by
      rw [hp, hto0]
    ext i j
    have hij := congr_fun (congr_fun hp_eig i) j
    unfold parentOp at hij
    rw [toEig_fromEig] at hij
    simp only [Matrix.of_apply, Matrix.zero_apply, hweighted] at hij
    have hexp_ne : (Real.exp ((hD.eigenvalues i + hD.eigenvalues j) / 4) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.exp_pos _))
    exact (mul_eq_zero.mp (neg_eq_zero.mp hij)).resolve_left hexp_ne
  calc
    schrodingerOp hD c₀ u (gibbsUnnorm hD)
      = fromEig hD (toEig hD (schrodingerOp hD c₀ u (gibbsUnnorm hD))) := (fromEig_toEig hD _).symm
    _ = fromEig hD 0 := by rw [hto]
    _ = 0 := by simp [fromEig]

/-- The weighted loss operator `m(ad_D) R_u` is Hermitian in `D`'s eigenbasis. -/
lemma toEig_weightedLossOp_hermitian {D u : Matrix n n ℂ}
    (hD : D.IsHermitian) (c₀ : ℝ) (a b : n) :
    star (toEig hD (weightedLossOp hD c₀ u) a b) =
      toEig hD (weightedLossOp hD c₀ u) b a := by
  let E := hD.eigenvalues
  have hsech : ckgSechHalf (E a - E b) = ckgSechHalf (E b - E a) := by
    unfold ckgSechHalf
    have : (E a - E b) / 4 = -((E b - E a) / 4) := by ring
    rw [this, Real.cosh_neg]
  simp only [weightedLossOp, lossOp, toEig_fromEig, Matrix.of_apply]
  have hstar_real : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r => by
    rw [Complex.star_def, Complex.conj_ofReal]
  simp only [star_mul, hstar_real, star_sum]
  change (∑ x : n, star (toEig hD u x b) * (star (star (toEig hD u x a)) *
        (ckgOverlap c₀ (E x - E a) (E x - E b) : ℂ))) * (ckgSechHalf (E a - E b) : ℂ) =
      (ckgSechHalf (E b - E a) : ℂ) *
        ∑ x : n, (ckgOverlap c₀ (E x - E b) (E x - E a) : ℂ) *
          star (toEig hD u x b) * toEig hD u x a
  rw [hsech, mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hover : ckgOverlap c₀ (E k - E a) (E k - E b) =
      ckgOverlap c₀ (E k - E b) (E k - E a) := by
    unfold ckgOverlap
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => by ring)
  rw [star_star, hover]
  ring

omit [DecidableEq n] in
private lemma sum_herm_left_adj (W X Y : Matrix n n ℂ) (hW : Wᴴ = W) :
    ∑ i : n, ∑ j : n, star (X j i) * (∑ k : n, W j k * Y k i) =
    ∑ i : n, ∑ j : n, star (∑ k : n, W j k * X k i) * Y j i := by
  have h : (Xᴴ * (W * Y)).trace = ((W * X)ᴴ * Y).trace := by
    rw [Matrix.conjTranspose_mul, hW, Matrix.mul_assoc]
  simpa only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply] using h

omit [DecidableEq n] in
private lemma sum_herm_right_adj (W X Y : Matrix n n ℂ) (hW : Wᴴ = W) :
    ∑ i : n, ∑ j : n, star (X j i) * (∑ l : n, Y j l * W l i) =
    ∑ i : n, ∑ j : n, star (∑ l : n, X j l * W l i) * Y j i := by
  have h : (Xᴴ * (Y * W)).trace = ((X * W)ᴴ * Y).trace := by
    rw [Matrix.conjTranspose_mul, hW]
    calc
      (Xᴴ * (Y * W)).trace = ((Xᴴ * Y) * W).trace := by rw [Matrix.mul_assoc]
      _ = (W * (Xᴴ * Y)).trace := Matrix.trace_mul_comm (Xᴴ * Y) W
      _ = (W * Xᴴ * Y).trace := by rw [Matrix.mul_assoc]
  simpa only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply] using h

/-- §1.1 Exact self-adjointness (KMS detailed balance) of the single-letter parent operator
`𝒜_u` in Hilbert–Schmidt inner product: `Tr(Xᴴ 𝒜_u(Y)) = Tr((𝒜_u(X))ᴴ Y)`. -/
theorem parentOp_selfAdjoint {D u : Matrix n n ℂ}
    (hD : D.IsHermitian) (hu : u.IsHermitian) (c₀ : ℝ) (X Y : Matrix n n ℂ) :
    (Xᴴ * parentOp hD c₀ u Y).trace = ((parentOp hD c₀ u X)ᴴ * Y).trace := by
  let E := hD.eigenvalues
  let u' := toEig hD u
  let W' := toEig hD (weightedLossOp hD c₀ u)
  let X' := toEig hD X
  let Y' := toEig hD Y
  have hu' : ∀ a b, star (u' a b) = u' b a := fun a b => by
    have h := congr_fun (congr_fun (toEig_hermitian hD hu).eq b) a
    simpa [Matrix.conjTranspose_apply] using h
  have hW'_herm : W'ᴴ = W' := by
    ext a b
    simpa [Matrix.conjTranspose_apply, W'] using toEig_weightedLossOp_hermitian hD c₀ b a
  rw [← trace_toEig hD, toEig_mul, toEig_conjTranspose]
  symm
  rw [← trace_toEig hD, toEig_mul, toEig_conjTranspose]
  symm
  have hL_sum := sum_herm_left_adj W' X' Y' hW'_herm
  have hR_sum := sum_herm_right_adj W' X' Y' hW'_herm
  have hJ :
      ∑ i : n, ∑ j : n, star (X' j i) *
          (∑ k : n, ∑ l : n,
            (Real.exp ((E j + E i - E k - E l) / 4) : ℂ) *
            (ckgOverlap c₀ (E j - E k) (E i - E l) : ℂ) *
            u' j k * Y' k l * star (u' i l)) =
      ∑ i : n, ∑ j : n,
          star (∑ k : n, ∑ l : n,
            (Real.exp ((E j + E i - E k - E l) / 4) : ℂ) *
            (ckgOverlap c₀ (E j - E k) (E i - E l) : ℂ) *
            u' j k * X' k l * star (u' i l)) * Y' j i := by
    let f : (n × n) × (n × n) → ℂ := fun p =>
      let a := p.1.1; let b := p.1.2; let c := p.2.1; let d := p.2.2
      star (X' a b) * (Real.exp ((E a + E b - E c - E d) / 4) : ℂ) *
        (ckgOverlap c₀ (E a - E c) (E b - E d) : ℂ) * u' a c * Y' c d * star (u' b d)
    have hlhs :
        ∑ i : n, ∑ j : n, star (X' j i) *
            (∑ k : n, ∑ l : n,
              (Real.exp ((E j + E i - E k - E l) / 4) : ℂ) *
              (ckgOverlap c₀ (E j - E k) (E i - E l) : ℂ) *
              u' j k * Y' k l * star (u' i l)) =
          ∑ p : (n × n) × (n × n), f p := by
      rw [Fintype.sum_prod_type (fun p : (n × n) × (n × n) => f p),
        Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by
        dsimp only [f]
        ring
    have hrhs :
        ∑ i : n, ∑ j : n,
            star (∑ k : n, ∑ l : n,
              (Real.exp ((E j + E i - E k - E l) / 4) : ℂ) *
              (ckgOverlap c₀ (E j - E k) (E i - E l) : ℂ) *
              u' j k * X' k l * star (u' i l)) * Y' j i =
          ∑ p : (n × n) × (n × n), f (Equiv.prodComm (n × n) (n × n) p) := by
      rw [Fintype.sum_prod_type (fun p : (n × n) × (n × n) => f (Equiv.prodComm (n × n) (n × n) p)),
        Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      dsimp only [f, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
      have hover :
          ckgOverlap c₀ (E k - E j) (E l - E i) =
            Real.exp ((E j + E i - E k - E l) / 2) * ckgOverlap c₀ (E j - E k) (E i - E l) := by
        have h := ckgOverlap_neg c₀ (E j - E k) (E i - E l)
        have e1 : -(E j - E k) = E k - E j := by ring
        have e2 : -(E i - E l) = E l - E i := by ring
        have e3 : ((E j - E k) + (E i - E l)) / 2 = (E j + E i - E k - E l) / 2 := by ring
        rw [e1, e2, e3] at h
        exact h
      have hexp :
          Real.exp ((E k + E l - E j - E i) / 4) * ckgOverlap c₀ (E k - E j) (E l - E i) =
            Real.exp ((E j + E i - E k - E l) / 4) * ckgOverlap c₀ (E j - E k) (E i - E l) := by
        rw [hover, ← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      have hexpC :
          (Real.exp ((E k + E l - E j - E i) / 4) : ℂ) *
              (ckgOverlap c₀ (E k - E j) (E l - E i) : ℂ) =
            (Real.exp ((E j + E i - E k - E l) / 4) : ℂ) *
              (ckgOverlap c₀ (E j - E k) (E i - E l) : ℂ) := by
        exact_mod_cast hexp
      have hstar_real : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r => by
        rw [Complex.star_def, Complex.conj_ofReal]
      simp only [star_mul', star_star, hstar_real]
      rw [hu' j k, hu' l i]
      linear_combination
        -(star (X' k l) * u' k j * Y' j i * u' i l) * hexpC
    rw [hlhs, hrhs]
    exact (Equiv.sum_comp (Equiv.prodComm (n × n) (n × n)) f).symm
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    toEig_parentOp, mul_sub, mul_add, sub_mul, add_mul, star_sub, star_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  change
    ((∑ i : n, ∑ j : n, star (X' j i) * (∑ k : n, W' j k * Y' k i)) +
      (∑ i : n, ∑ j : n, star (X' j i) * (∑ l : n, Y' j l * W' l i))) -
      (∑ i : n, ∑ j : n, star (X' j i) *
        (∑ k : n, ∑ l : n,
          (Real.exp ((E j + E i - E k - E l) / 4) : ℂ) *
          (ckgOverlap c₀ (E j - E k) (E i - E l) : ℂ) *
          u' j k * Y' k l * star (u' i l))) =
    ((∑ i : n, ∑ j : n, star (∑ k : n, W' j k * X' k i) * Y' j i) +
      (∑ i : n, ∑ j : n, star (∑ l : n, X' j l * W' l i) * Y' j i)) -
      (∑ i : n, ∑ j : n,
        star (∑ k : n, ∑ l : n,
          (Real.exp ((E j + E i - E k - E l) / 4) : ℂ) *
          (ckgOverlap c₀ (E j - E k) (E i - E l) : ℂ) *
          u' j k * X' k l * star (u' i l)) * Y' j i)
  rw [hL_sum, hR_sum, hJ]

/-- §1.1 Adjoint preservation of the single-letter parent operator:
`(𝒜_u(Y))ᴴ = 𝒜_u(Yᴴ)` for every finite Hermitian `D`, Hermitian `u`, and arbitrary `Y`. -/
theorem parentOp_preserves_conjTranspose {D u : Matrix n n ℂ}
    (hD : D.IsHermitian) (c₀ : ℝ) (Y : Matrix n n ℂ) :
    (parentOp hD c₀ u Y)ᴴ = parentOp hD c₀ u Yᴴ := by
  let E := hD.eigenvalues
  let u' := toEig hD u
  have hto : toEig hD (parentOp hD c₀ u Y)ᴴ = toEig hD (parentOp hD c₀ u Yᴴ) := by
    rw [toEig_conjTranspose]
    ext i j
    have hstar_real : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r => by
      rw [Complex.star_def, Complex.conj_ofReal]
    simp only [Matrix.conjTranspose_apply, toEig_parentOp, toEig_conjTranspose,
      star_sub, star_add, star_sum, star_mul', star_star, hstar_real]
    have h1 :
        ∑ k : n, star (toEig hD (weightedLossOp hD c₀ u) j k) * star (toEig hD Y k i) =
        ∑ l : n, star (toEig hD Y l i) * toEig hD (weightedLossOp hD c₀ u) l j := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [toEig_weightedLossOp_hermitian hD c₀ j l]
      ring
    have h2 :
        ∑ l : n, star (toEig hD Y j l) * star (toEig hD (weightedLossOp hD c₀ u) l i) =
        ∑ k : n, toEig hD (weightedLossOp hD c₀ u) i k * star (toEig hD Y j k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [toEig_weightedLossOp_hermitian hD c₀ k i]
      ring
    have h3 :
        ∑ k : n, ∑ l : n,
          (Real.exp ((E j + E i - E k - E l) / 4) : ℂ) *
          (ckgOverlap c₀ (E j - E k) (E i - E l) : ℂ) *
          star (u' j k) * star (toEig hD Y k l) * u' i l =
        ∑ k : n, ∑ l : n,
          (Real.exp ((E i + E j - E k - E l) / 4) : ℂ) *
          (ckgOverlap c₀ (E i - E k) (E j - E l) : ℂ) *
          u' i k * star (toEig hD Y l k) * star (u' j l) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
      have he : E j + E i - E k - E l = E i + E j - E l - E k := by ring
      have hover : ckgOverlap c₀ (E j - E k) (E i - E l) =
          ckgOverlap c₀ (E i - E l) (E j - E k) := by
        unfold ckgOverlap
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => by ring)
      rw [he, hover]
      ring
    change
      (∑ k : n, star (toEig hD (weightedLossOp hD c₀ u) j k) * star (toEig hD Y k i)) +
        (∑ l : n, star (toEig hD Y j l) * star (toEig hD (weightedLossOp hD c₀ u) l i)) -
        (∑ k : n, ∑ l : n,
          (Real.exp ((E j + E i - E k - E l) / 4) : ℂ) *
          (ckgOverlap c₀ (E j - E k) (E i - E l) : ℂ) *
          star (u' j k) * star (toEig hD Y k l) * u' i l) =
      (∑ k : n, toEig hD (weightedLossOp hD c₀ u) i k * star (toEig hD Y j k)) +
        (∑ l : n, star (toEig hD Y l i) * toEig hD (weightedLossOp hD c₀ u) l j) -
        (∑ k : n, ∑ l : n,
          (Real.exp ((E i + E j - E k - E l) / 4) : ℂ) *
          (ckgOverlap c₀ (E i - E k) (E j - E l) : ℂ) *
          u' i k * star (toEig hD Y l k) * star (u' j l))
    rw [h1, h2, h3]
    ring
  calc
    (parentOp hD c₀ u Y)ᴴ
      = fromEig hD (toEig hD (parentOp hD c₀ u Y)ᴴ) := (fromEig_toEig hD _).symm
    _ = fromEig hD (toEig hD (parentOp hD c₀ u Yᴴ)) := by rw [hto]
    _ = parentOp hD c₀ u Yᴴ := fromEig_toEig hD _

private lemma integral_ofReal_complex (f : ℝ → ℝ) :
    (∫ x : ℝ, (f x : ℂ)) = ((∫ x : ℝ, f x : ℝ) : ℂ) := by
  simpa using (integral_ofReal (𝕜 := ℂ) (f := f))

/-- Integrability of `v ↦ sech(2π v) * exp(i v a)` on `ℝ`. -/
lemma sech_exp_integrable (a : ℝ) :
    MeasureTheory.Integrable
      (fun v : ℝ => (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (v : ℂ) * (a : ℂ))) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hdom_pos : MeasureTheory.IntegrableOn (fun v : ℝ => 2 * Real.exp (-(2 * Real.pi) * v))
      (Set.Ici (0 : ℝ)) := by
    have hsplit : Set.Ici (0 : ℝ) = {0} ∪ Set.Ioi (0 : ℝ) := by
      ext x
      simp [le_iff_eq_or_lt, eq_comm]
    rw [hsplit, MeasureTheory.integrableOn_union]
    exact ⟨MeasureTheory.integrableOn_singleton (hx := by simp),
      (integrableOn_exp_mul_Ioi (a := -(2 * Real.pi)) (by linarith) 0).const_mul 2⟩
  have hdom_neg : MeasureTheory.IntegrableOn (fun v : ℝ => 2 * Real.exp ((2 * Real.pi) * v))
      (Set.Iio (0 : ℝ)) := by
    have hcomp := (integrableOn_exp_mul_Ioi (a := -(2 * Real.pi)) (by linarith) 0).comp_neg
    have hset : -Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      simp [Set.neg_Ioi]
    rw [hset] at hcomp
    have hIio : MeasureTheory.IntegrableOn (fun v : ℝ => Real.exp (2 * Real.pi * v))
        (Set.Iio (0 : ℝ)) := by
      convert hcomp using 1
      ext v
      congr 1
      ring
    exact hIio.const_mul 2
  have hdom : MeasureTheory.Integrable (fun v : ℝ => 2 * Real.exp (-(2 * Real.pi) * |v|)) := by
    rw [← MeasureTheory.integrableOn_univ,
      ← Set.Iio_union_Ici (a := (0 : ℝ)), MeasureTheory.integrableOn_union]
    constructor
    · refine hdom_neg.congr_fun (fun v hv => ?_) measurableSet_Iio
      have hv' : v < 0 := hv
      rw [abs_of_neg hv']
      have he : -(2 * Real.pi) * -v = 2 * Real.pi * v := by ring
      rw [he]
    · refine hdom_pos.congr_fun (fun v hv => ?_) measurableSet_Ici
      have hv' : 0 ≤ v := hv
      rw [abs_of_nonneg hv']
  have hcont : Continuous
      (fun v : ℝ => (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (v : ℂ) * (a : ℂ))) := by
    refine Continuous.mul ?_ ?_
    · exact Complex.continuous_ofReal.comp
        ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).inv₀
          fun v => ne_of_gt (Real.cosh_pos _))
    · exact Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
  have hexp_norm : ‖Complex.exp (Complex.I * (v : ℂ) * (a : ℂ))‖ = 1 := by
    have hrew : Complex.I * (v : ℂ) * (a : ℂ) = ((v * a : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hrew, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, hexp_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
  have hcosh_ge : Real.exp (2 * Real.pi * |v|) / 2 ≤ Real.cosh (2 * Real.pi * v) := by
    rw [Real.cosh_eq]
    rcases le_total 0 v with hv | hv
    · rw [abs_of_nonneg hv]; linarith [Real.exp_pos (-(2 * Real.pi * v))]
    · rw [abs_of_nonpos hv]
      have hneg : 2 * Real.pi * (-v) = -(2 * Real.pi * v) := by ring
      rw [hneg]
      linarith [Real.exp_pos (2 * Real.pi * v)]
  have hpos1 : 0 < Real.exp (2 * Real.pi * |v|) / 2 := by positivity
  have hinv := inv_anti₀ hpos1 hcosh_ge
  calc
    (Real.cosh (2 * Real.pi * v))⁻¹ ≤ (Real.exp (2 * Real.pi * |v|) / 2)⁻¹ := hinv
    _ = 2 * Real.exp (-(2 * Real.pi) * |v|) := by
        rw [inv_div, div_eq_mul_inv, ← Real.exp_neg]
        congr 2
        ring

/-- §1.1 Exact Lebesgue double-integral parent-operator identity (eq. (1.2)):
given the 1D classical Fourier transform `∫ sech(2π v) e^{i v a} dv = (1/2) sech(a/4)`,
for every finite Hermitian `D`, Hermitian jump `u`, and arbitrary matrix `Y`,
`∫ v, sech(2π v) * (∫ z, γ(z) * ‖B_u(v, z) Y‖₂²) = Re Tr(Yᴴ 𝒜_u(Y))`. -/
theorem parentOp_inner_eq_annih_integrated {D u : Matrix n n ℂ}
    (hD : D.IsHermitian) (hu : u.IsHermitian) (c₀ : ℝ) (Y : Matrix n n ℂ)
    (hSech : ∀ a : ℝ,
      (∫ v : ℝ, (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (v : ℂ) * (a : ℂ))) = (ckgSechHalf a : ℂ)) :
    ∫ v : ℝ, (Real.cosh (2 * Real.pi * v))⁻¹ *
        (∫ z : ℝ, ckgGamma z * matHsNormSq (annihOp hD c₀ u v z Y)) =
      (Yᴴ * parentOp hD c₀ u Y).trace.re := by
  let E := hD.eigenvalues
  let u' := toEig hD u
  let Y' := toEig hD Y
  let W' := toEig hD (weightedLossOp hD c₀ u)
  have hu' : ∀ a b, star (u' a b) = u' b a := fun a b => by
    have h := congr_fun (congr_fun (toEig_hermitian hD hu).eq b) a
    simpa [Matrix.conjTranspose_apply] using h
  -- Express `(toEig hD (annihOp ...)) i j` explicitly as `L_ij - R_ij`
  let Lterm (v z : ℝ) (i j k : n) : ℂ :=
    Complex.exp (Complex.I * (v : ℂ) * ((E i - E k : ℝ) : ℂ)) *
      (ckgFilter c₀ (E i - E k) z : ℂ) * u' i k * Y' k j
  let Rterm (v z : ℝ) (i j l : n) : ℂ :=
    Y' i l * Complex.exp ((Complex.I * (v : ℂ) + (1 / 2 : ℂ)) * ((E l - E j : ℝ) : ℂ)) *
      (ckgFilter c₀ (E l - E j) z : ℂ) * u' l j
  have hB_eig : ∀ (v z : ℝ) (i j : n),
      toEig hD (annihOp hD c₀ u v z Y) i j =
        (∑ k : n, Lterm v z i j k) - ∑ l : n, Rterm v z i j l := by
    intro v z i j
    unfold annihOp
    have hsub : ∀ A B : Matrix n n ℂ, toEig hD (A - B) = toEig hD A - toEig hD B := fun A B => by
      simp [toEig, Matrix.mul_sub, Matrix.sub_mul]
    rw [hsub, toEig_mul, toEig_mul]
    simp only [Matrix.sub_apply, Matrix.mul_apply, alphaOp, jumpOp, toEig_fromEig, Matrix.of_apply]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => by dsimp only [Lterm, E, u', Y']; ring
    · refine Finset.sum_congr rfl fun l _ => by dsimp only [Rterm, E, u', Y']; ring
  -- Helper: `z`-integrability of complex-scaled Gaussian overlap
  have hz_int : ∀ (a b : ℝ) (c : ℂ),
      MeasureTheory.Integrable
        (fun z : ℝ => c * ((ckgGamma z * ckgFilter c₀ a z * ckgFilter c₀ b z : ℝ) : ℂ)) :=
    fun a b c => ((ckgOverlap_integrable c₀ a b).ofReal).const_mul c
  have hz_val : ∀ (a b : ℝ) (c : ℂ),
      (∫ z : ℝ, c * ((ckgGamma z * ckgFilter c₀ a z * ckgFilter c₀ b z : ℝ) : ℂ)) =
        c * (ckgOverlap c₀ a b : ℂ) := by
    intro a b c
    rw [MeasureTheory.integral_const_mul, integral_ofReal_complex]
    rfl
  -- Helper for star of complex exponential on imaginary/shifted axis
  have hstar_expI : ∀ (v x : ℝ),
      star (Complex.exp (Complex.I * (v : ℂ) * (x : ℂ))) =
        Complex.exp (Complex.I * (v : ℂ) * ((-x : ℝ) : ℂ)) := by
    intro v x
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_I, Complex.conj_ofReal]
  have hstar_expIH : ∀ (v x : ℝ),
      star (Complex.exp ((Complex.I * (v : ℂ) + (1 / 2 : ℂ)) * (x : ℂ))) =
        (Real.exp (x / 2) : ℂ) * Complex.exp (Complex.I * (v : ℂ) * ((-x : ℝ) : ℂ)) := by
    intro v x
    rw [Complex.star_def, ← Complex.exp_conj, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    simp [Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    ring
  have hexpIH : ∀ (v x : ℝ),
      Complex.exp ((Complex.I * (v : ℂ) + (1 / 2 : ℂ)) * (x : ℂ)) =
        (Real.exp (x / 2) : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (x : ℂ)) := by
    intro v x
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hstar_real : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r => by
    rw [Complex.star_def, Complex.conj_ofReal]
  -- Evaluate the inner `z`-integral in `ℂ` as an explicit finite sum of `v`-exponentials
  let F_LL (v : ℝ) : ℂ :=
    ∑ i : n, ∑ j : n, ∑ k : n, ∑ k' : n,
      (star (u' i k) * u' i k' * star (Y' k j) * Y' k' j *
        (ckgOverlap c₀ (E i - E k) (E i - E k') : ℂ)) *
        Complex.exp (Complex.I * (v : ℂ) * ((E k - E k' : ℝ) : ℂ))
  let F_RR (v : ℝ) : ℂ :=
    ∑ i : n, ∑ j : n, ∑ l : n, ∑ l' : n,
      (star (Y' i l) * Y' i l' * star (u' l j) * u' l' j *
        (Real.exp ((E l + E l' - 2 * E j) / 2) : ℂ) *
        (ckgOverlap c₀ (E l - E j) (E l' - E j) : ℂ)) *
        Complex.exp (Complex.I * (v : ℂ) * ((E l' - E l : ℝ) : ℂ))
  let F_LR (v : ℝ) : ℂ :=
    ∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n,
      (star (u' i k) * u' l j * star (Y' k j) * Y' i l *
        (Real.exp ((E l - E j) / 2) : ℂ) *
        (ckgOverlap c₀ (E i - E k) (E l - E j) : ℂ)) *
        Complex.exp (Complex.I * (v : ℂ) * (((E k - E i) + (E l - E j) : ℝ) : ℂ))
  let F_RL (v : ℝ) : ℂ :=
    ∑ i : n, ∑ j : n, ∑ l : n, ∑ k : n,
      (star (Y' i l) * Y' k j * star (u' l j) * u' i k *
        (Real.exp ((E l - E j) / 2) : ℂ) *
        (ckgOverlap c₀ (E l - E j) (E i - E k) : ℂ)) *
        Complex.exp (Complex.I * (v : ℂ) * (((E i - E k) + (E j - E l) : ℝ) : ℂ))
  have hz_eval : ∀ v : ℝ,
      ((∫ z : ℝ, ckgGamma z * matHsNormSq (annihOp hD c₀ u v z Y) : ℝ) : ℂ) =
        F_LL v + F_RR v - F_LR v - F_RL v := by
    intro v
    have hnorm_eq : ∀ z : ℝ,
        ((ckgGamma z * matHsNormSq (annihOp hD c₀ u v z Y) : ℝ) : ℂ) =
          (ckgGamma z : ℂ) *
            ∑ i : n, ∑ j : n,
              star (toEig hD (annihOp hD c₀ u v z Y) i j) *
                toEig hD (annihOp hD c₀ u v z Y) i j := by
      intro z
      have htr : ((annihOp hD c₀ u v z Y)ᴴ * annihOp hD c₀ u v z Y).trace =
          ∑ i : n, ∑ j : n,
            star (toEig hD (annihOp hD c₀ u v z Y) i j) *
              toEig hD (annihOp hD c₀ u v z Y) i j := by
        rw [← trace_toEig hD, toEig_mul, toEig_conjTranspose]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
        rw [Finset.sum_comm]
      have him : (((annihOp hD c₀ u v z Y)ᴴ * annihOp hD c₀ u v z Y).trace).im = 0 := by
        rw [htr, Complex.im_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Complex.im_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [Complex.mul_im]
        ring
      have hre : ((matHsNormSq (annihOp hD c₀ u v z Y) : ℝ) : ℂ) =
          ((annihOp hD c₀ u v z Y)ᴴ * annihOp hD c₀ u v z Y).trace := by
        apply Complex.ext
        · simp [matHsNormSq]
        · simp [him]
      rw [Complex.ofReal_mul, hre, htr]
    rw [← integral_ofReal_complex]
    simp_rw [hnorm_eq, hB_eig]
    -- Split the integrand into the four finite sums of integrable Gaussians
    have hsplit : ∀ z : ℝ,
        (ckgGamma z : ℂ) *
            ∑ i : n, ∑ j : n,
              star ((∑ k : n, Lterm v z i j k) - ∑ l : n, Rterm v z i j l) *
                ((∑ k : n, Lterm v z i j k) - ∑ l : n, Rterm v z i j l) =
          (∑ i : n, ∑ j : n, ∑ k : n, ∑ k' : n,
            ((star (u' i k) * u' i k' * star (Y' k j) * Y' k' j *
              Complex.exp (Complex.I * (v : ℂ) * ((E k - E k' : ℝ) : ℂ))) *
              ((ckgGamma z * ckgFilter c₀ (E i - E k) z * ckgFilter c₀ (E i - E k') z : ℝ) : ℂ))) +
          (∑ i : n, ∑ j : n, ∑ l : n, ∑ l' : n,
            ((star (Y' i l) * Y' i l' * star (u' l j) * u' l' j *
              (Real.exp ((E l + E l' - 2 * E j) / 2) : ℂ) *
              Complex.exp (Complex.I * (v : ℂ) * ((E l' - E l : ℝ) : ℂ))) *
              ((ckgGamma z * ckgFilter c₀ (E l - E j) z * ckgFilter c₀ (E l' - E j) z : ℝ) : ℂ))) -
          (∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n,
            ((star (u' i k) * u' l j * star (Y' k j) * Y' i l *
              (Real.exp ((E l - E j) / 2) : ℂ) *
              Complex.exp (Complex.I * (v : ℂ) * (((E k - E i) + (E l - E j) : ℝ) : ℂ))) *
              ((ckgGamma z * ckgFilter c₀ (E i - E k) z * ckgFilter c₀ (E l - E j) z : ℝ) : ℂ))) -
          (∑ i : n, ∑ j : n, ∑ l : n, ∑ k : n,
            ((star (Y' i l) * Y' k j * star (u' l j) * u' i k *
              (Real.exp ((E l - E j) / 2) : ℂ) *
              Complex.exp (Complex.I * (v : ℂ) * (((E i - E k) + (E j - E l) : ℝ) : ℂ))) *
              ((ckgGamma z * ckgFilter c₀ (E l - E j) z * ckgFilter c₀ (E i - E k) z : ℝ) : ℂ))) := by
      intro z
      have hterm_split : ∀ i j,
          (ckgGamma z : ℂ) *
              (star ((∑ k : n, Lterm v z i j k) - ∑ l : n, Rterm v z i j l) *
                ((∑ k : n, Lterm v z i j k) - ∑ l : n, Rterm v z i j l)) =
          (∑ k : n, ∑ k' : n, (ckgGamma z : ℂ) * (star (Lterm v z i j k) * Lterm v z i j k')) +
          (∑ l : n, ∑ l' : n, (ckgGamma z : ℂ) * (star (Rterm v z i j l) * Rterm v z i j l')) -
          (∑ k : n, ∑ l : n, (ckgGamma z : ℂ) * (star (Lterm v z i j k) * Rterm v z i j l)) -
          (∑ l : n, ∑ k : n, (ckgGamma z : ℂ) * (star (Rterm v z i j l) * Lterm v z i j k)) := by
        intro i j
        have hstep :
            star ((∑ k : n, Lterm v z i j k) - ∑ l : n, Rterm v z i j l) *
                ((∑ k : n, Lterm v z i j k) - ∑ l : n, Rterm v z i j l) =
              (∑ k : n, star (Lterm v z i j k)) * (∑ k' : n, Lterm v z i j k') +
              (∑ l : n, star (Rterm v z i j l)) * (∑ l' : n, Rterm v z i j l') -
              (∑ k : n, star (Lterm v z i j k)) * (∑ l : n, Rterm v z i j l) -
              (∑ l : n, star (Rterm v z i j l)) * (∑ k : n, Lterm v z i j k) := by
          rw [star_sub, star_sum, star_sum]
          ring
        rw [hstep]
        simp only [mul_sub, mul_add, Finset.sum_mul, Finset.mul_sum]
        congr 1
        · congr 1
          · congr 1
            · exact Finset.sum_comm
            · exact Finset.sum_comm
          · exact Finset.sum_comm
        · exact Finset.sum_comm
      rw [Finset.mul_sum]
      have houter :
          ∑ i : n, (ckgGamma z : ℂ) *
              ∑ j : n,
                star ((∑ k : n, Lterm v z i j k) - ∑ l : n, Rterm v z i j l) *
                  ((∑ k : n, Lterm v z i j k) - ∑ l : n, Rterm v z i j l) =
          (∑ i : n, ∑ j : n, ∑ k : n, ∑ k' : n,
            (ckgGamma z : ℂ) * (star (Lterm v z i j k) * Lterm v z i j k')) +
          (∑ i : n, ∑ j : n, ∑ l : n, ∑ l' : n,
            (ckgGamma z : ℂ) * (star (Rterm v z i j l) * Rterm v z i j l')) -
          (∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n,
            (ckgGamma z : ℂ) * (star (Lterm v z i j k) * Rterm v z i j l)) -
          (∑ i : n, ∑ j : n, ∑ l : n, ∑ k : n,
            (ckgGamma z : ℂ) * (star (Rterm v z i j l) * Lterm v z i j k)) := by
        simp_rw [Finset.mul_sum, hterm_split, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [houter]
      have h1 : ∀ i j k k',
          (ckgGamma z : ℂ) * (star (Lterm v z i j k) * Lterm v z i j k') =
            (star (u' i k) * u' i k' * star (Y' k j) * Y' k' j *
              Complex.exp (Complex.I * (v : ℂ) * ((E k - E k' : ℝ) : ℂ))) *
              ((ckgGamma z * ckgFilter c₀ (E i - E k) z * ckgFilter c₀ (E i - E k') z : ℝ) : ℂ) := by
        intro i j k k'
        dsimp only [Lterm]
        simp only [star_mul', hstar_expI, hstar_real, Complex.ofReal_mul]
        have he :
            Complex.exp (Complex.I * (v : ℂ) * ((-(E i - E k) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (v : ℂ) * ((E i - E k' : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (v : ℂ) * ((E k - E k' : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        linear_combination
          ((ckgGamma z : ℂ) * (ckgFilter c₀ (E i - E k) z : ℂ) *
            (ckgFilter c₀ (E i - E k') z : ℂ) * star (u' i k) * u' i k' * star (Y' k j) * Y' k' j) * he
      have h2 : ∀ i j l l',
          (ckgGamma z : ℂ) * (star (Rterm v z i j l) * Rterm v z i j l') =
            (star (Y' i l) * Y' i l' * star (u' l j) * u' l' j *
              (Real.exp ((E l + E l' - 2 * E j) / 2) : ℂ) *
              Complex.exp (Complex.I * (v : ℂ) * ((E l' - E l : ℝ) : ℂ))) *
              ((ckgGamma z * ckgFilter c₀ (E l - E j) z * ckgFilter c₀ (E l' - E j) z : ℝ) : ℂ) := by
        intro i j l l'
        dsimp only [Rterm]
        simp only [star_mul', hexpIH, hstar_expI, hstar_real, Complex.ofReal_mul]
        have he1 :
            Complex.exp (Complex.I * (v : ℂ) * ((-(E l - E j) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (v : ℂ) * ((E l' - E j : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (v : ℂ) * ((E l' - E l : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        have he2 :
            (Real.exp ((E l - E j) / 2) : ℂ) * (Real.exp ((E l' - E j) / 2) : ℂ) =
              (Real.exp ((E l + E l' - 2 * E j) / 2) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
        linear_combination
          ((ckgGamma z : ℂ) * (ckgFilter c₀ (E l - E j) z : ℂ) *
            (ckgFilter c₀ (E l' - E j) z : ℂ) * star (Y' i l) * Y' i l' * star (u' l j) * u' l' j *
            (Real.exp ((E l - E j) / 2) : ℂ) * (Real.exp ((E l' - E j) / 2) : ℂ)) * he1 +
          ((ckgGamma z : ℂ) * (ckgFilter c₀ (E l - E j) z : ℂ) *
            (ckgFilter c₀ (E l' - E j) z : ℂ) * star (Y' i l) * Y' i l' * star (u' l j) * u' l' j *
            Complex.exp (Complex.I * (v : ℂ) * ((E l' - E l : ℝ) : ℂ))) * he2
      have h3 : ∀ i j k l,
          (ckgGamma z : ℂ) * (star (Lterm v z i j k) * Rterm v z i j l) =
            (star (u' i k) * u' l j * star (Y' k j) * Y' i l *
              (Real.exp ((E l - E j) / 2) : ℂ) *
              Complex.exp (Complex.I * (v : ℂ) * (((E k - E i) + (E l - E j) : ℝ) : ℂ))) *
              ((ckgGamma z * ckgFilter c₀ (E i - E k) z * ckgFilter c₀ (E l - E j) z : ℝ) : ℂ) := by
        intro i j k l
        dsimp only [Lterm, Rterm]
        simp only [star_mul', hstar_expI, hexpIH, hstar_real, Complex.ofReal_mul]
        have he :
            Complex.exp (Complex.I * (v : ℂ) * ((-(E i - E k) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (v : ℂ) * ((E l - E j : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (v : ℂ) * (((E k - E i) + (E l - E j) : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        linear_combination
          ((ckgGamma z : ℂ) * (ckgFilter c₀ (E i - E k) z : ℂ) *
            (ckgFilter c₀ (E l - E j) z : ℂ) * star (u' i k) * u' l j * star (Y' k j) * Y' i l *
            (Real.exp ((E l - E j) / 2) : ℂ)) * he
      have h4 : ∀ i j l k,
          (ckgGamma z : ℂ) * (star (Rterm v z i j l) * Lterm v z i j k) =
            (star (Y' i l) * Y' k j * star (u' l j) * u' i k *
              (Real.exp ((E l - E j) / 2) : ℂ) *
              Complex.exp (Complex.I * (v : ℂ) * (((E i - E k) + (E j - E l) : ℝ) : ℂ))) *
              ((ckgGamma z * ckgFilter c₀ (E l - E j) z * ckgFilter c₀ (E i - E k) z : ℝ) : ℂ) := by
        intro i j l k
        dsimp only [Lterm, Rterm]
        simp only [star_mul', hstar_expIH, hstar_real, Complex.ofReal_mul]
        have he :
            Complex.exp (Complex.I * (v : ℂ) * ((-(E l - E j) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (v : ℂ) * ((E i - E k : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (v : ℂ) * (((E i - E k) + (E j - E l) : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        linear_combination
          ((ckgGamma z : ℂ) * (ckgFilter c₀ (E l - E j) z : ℂ) *
            (ckgFilter c₀ (E i - E k) z : ℂ) * star (Y' i l) * Y' k j * star (u' l j) * u' i k *
            (Real.exp ((E l - E j) / 2) : ℂ)) * he
      have hsum1 :
          ∑ i : n, ∑ j : n, ∑ k : n, ∑ k' : n,
            (ckgGamma z : ℂ) * (star (Lterm v z i j k) * Lterm v z i j k') =
          ∑ i : n, ∑ j : n, ∑ k : n, ∑ k' : n,
            ((star (u' i k) * u' i k' * star (Y' k j) * Y' k' j *
              Complex.exp (Complex.I * (v : ℂ) * ((E k - E k' : ℝ) : ℂ))) *
              ((ckgGamma z * ckgFilter c₀ (E i - E k) z * ckgFilter c₀ (E i - E k') z : ℝ) : ℂ)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => h1 i j k k'
      have hsum2 :
          ∑ i : n, ∑ j : n, ∑ l : n, ∑ l' : n,
            (ckgGamma z : ℂ) * (star (Rterm v z i j l) * Rterm v z i j l') =
          ∑ i : n, ∑ j : n, ∑ l : n, ∑ l' : n,
            ((star (Y' i l) * Y' i l' * star (u' l j) * u' l' j *
              (Real.exp ((E l + E l' - 2 * E j) / 2) : ℂ) *
              Complex.exp (Complex.I * (v : ℂ) * ((E l' - E l : ℝ) : ℂ))) *
              ((ckgGamma z * ckgFilter c₀ (E l - E j) z * ckgFilter c₀ (E l' - E j) z : ℝ) : ℂ)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => h2 i j l l'
      have hsum3 :
          ∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n,
            (ckgGamma z : ℂ) * (star (Lterm v z i j k) * Rterm v z i j l) =
          ∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n,
            ((star (u' i k) * u' l j * star (Y' k j) * Y' i l *
              (Real.exp ((E l - E j) / 2) : ℂ) *
              Complex.exp (Complex.I * (v : ℂ) * (((E k - E i) + (E l - E j) : ℝ) : ℂ))) *
              ((ckgGamma z * ckgFilter c₀ (E i - E k) z * ckgFilter c₀ (E l - E j) z : ℝ) : ℂ)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => h3 i j k l
      have hsum4 :
          ∑ i : n, ∑ j : n, ∑ l : n, ∑ k : n,
            (ckgGamma z : ℂ) * (star (Rterm v z i j l) * Lterm v z i j k) =
          ∑ i : n, ∑ j : n, ∑ l : n, ∑ k : n,
            ((star (Y' i l) * Y' k j * star (u' l j) * u' i k *
              (Real.exp ((E l - E j) / 2) : ℂ) *
              Complex.exp (Complex.I * (v : ℂ) * (((E i - E k) + (E j - E l) : ℝ) : ℂ))) *
              ((ckgGamma z * ckgFilter c₀ (E l - E j) z * ckgFilter c₀ (E i - E k) z : ℝ) : ℂ)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => h4 i j l k
      rw [← hsum1, ← hsum2, ← hsum3, ← hsum4]
    simp_rw [hsplit]
    have hi1 : MeasureTheory.Integrable (fun z : ℝ =>
        ∑ i : n, ∑ j : n, ∑ k : n, ∑ k' : n,
          ((star (u' i k) * u' i k' * star (Y' k j) * Y' k' j *
            Complex.exp (Complex.I * (v : ℂ) * ((E k - E k' : ℝ) : ℂ))) *
            ((ckgGamma z * ckgFilter c₀ (E i - E k) z * ckgFilter c₀ (E i - E k') z : ℝ) : ℂ))) :=
      MeasureTheory.integrable_finsetSum _ fun i _ =>
        MeasureTheory.integrable_finsetSum _ fun j _ =>
          MeasureTheory.integrable_finsetSum _ fun k _ =>
            MeasureTheory.integrable_finsetSum _ fun k' _ => hz_int _ _ _
    have hi2 : MeasureTheory.Integrable (fun z : ℝ =>
        ∑ i : n, ∑ j : n, ∑ l : n, ∑ l' : n,
          ((star (Y' i l) * Y' i l' * star (u' l j) * u' l' j *
            (Real.exp ((E l + E l' - 2 * E j) / 2) : ℂ) *
            Complex.exp (Complex.I * (v : ℂ) * ((E l' - E l : ℝ) : ℂ))) *
            ((ckgGamma z * ckgFilter c₀ (E l - E j) z * ckgFilter c₀ (E l' - E j) z : ℝ) : ℂ))) :=
      MeasureTheory.integrable_finsetSum _ fun i _ =>
        MeasureTheory.integrable_finsetSum _ fun j _ =>
          MeasureTheory.integrable_finsetSum _ fun l _ =>
            MeasureTheory.integrable_finsetSum _ fun l' _ => hz_int _ _ _
    have hi3 : MeasureTheory.Integrable (fun z : ℝ =>
        ∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n,
          ((star (u' i k) * u' l j * star (Y' k j) * Y' i l *
            (Real.exp ((E l - E j) / 2) : ℂ) *
            Complex.exp (Complex.I * (v : ℂ) * (((E k - E i) + (E l - E j) : ℝ) : ℂ))) *
            ((ckgGamma z * ckgFilter c₀ (E i - E k) z * ckgFilter c₀ (E l - E j) z : ℝ) : ℂ))) :=
      MeasureTheory.integrable_finsetSum _ fun i _ =>
        MeasureTheory.integrable_finsetSum _ fun j _ =>
          MeasureTheory.integrable_finsetSum _ fun k _ =>
            MeasureTheory.integrable_finsetSum _ fun l _ => hz_int _ _ _
    have hi4 : MeasureTheory.Integrable (fun z : ℝ =>
        ∑ i : n, ∑ j : n, ∑ l : n, ∑ k : n,
          ((star (Y' i l) * Y' k j * star (u' l j) * u' i k *
            (Real.exp ((E l - E j) / 2) : ℂ) *
            Complex.exp (Complex.I * (v : ℂ) * (((E i - E k) + (E j - E l) : ℝ) : ℂ))) *
            ((ckgGamma z * ckgFilter c₀ (E l - E j) z * ckgFilter c₀ (E i - E k) z : ℝ) : ℂ))) :=
      MeasureTheory.integrable_finsetSum _ fun i _ =>
        MeasureTheory.integrable_finsetSum _ fun j _ =>
          MeasureTheory.integrable_finsetSum _ fun l _ =>
            MeasureTheory.integrable_finsetSum _ fun k _ => hz_int _ _ _
    have hi12 : MeasureTheory.Integrable (fun z : ℝ =>
        (∑ i : n, ∑ j : n, ∑ k : n, ∑ k' : n,
          ((star (u' i k) * u' i k' * star (Y' k j) * Y' k' j *
            Complex.exp (Complex.I * (v : ℂ) * ((E k - E k' : ℝ) : ℂ))) *
            ((ckgGamma z * ckgFilter c₀ (E i - E k) z * ckgFilter c₀ (E i - E k') z : ℝ) : ℂ))) +
        (∑ i : n, ∑ j : n, ∑ l : n, ∑ l' : n,
          ((star (Y' i l) * Y' i l' * star (u' l j) * u' l' j *
            (Real.exp ((E l + E l' - 2 * E j) / 2) : ℂ) *
            Complex.exp (Complex.I * (v : ℂ) * ((E l' - E l : ℝ) : ℂ))) *
            ((ckgGamma z * ckgFilter c₀ (E l - E j) z * ckgFilter c₀ (E l' - E j) z : ℝ) : ℂ)))) :=
      hi1.fun_add hi2
    have hi123 : MeasureTheory.Integrable (fun z : ℝ =>
        (∑ i : n, ∑ j : n, ∑ k : n, ∑ k' : n,
          ((star (u' i k) * u' i k' * star (Y' k j) * Y' k' j *
            Complex.exp (Complex.I * (v : ℂ) * ((E k - E k' : ℝ) : ℂ))) *
            ((ckgGamma z * ckgFilter c₀ (E i - E k) z * ckgFilter c₀ (E i - E k') z : ℝ) : ℂ))) +
        (∑ i : n, ∑ j : n, ∑ l : n, ∑ l' : n,
          ((star (Y' i l) * Y' i l' * star (u' l j) * u' l' j *
            (Real.exp ((E l + E l' - 2 * E j) / 2) : ℂ) *
            Complex.exp (Complex.I * (v : ℂ) * ((E l' - E l : ℝ) : ℂ))) *
            ((ckgGamma z * ckgFilter c₀ (E l - E j) z * ckgFilter c₀ (E l' - E j) z : ℝ) : ℂ))) -
        (∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n,
          ((star (u' i k) * u' l j * star (Y' k j) * Y' i l *
            (Real.exp ((E l - E j) / 2) : ℂ) *
            Complex.exp (Complex.I * (v : ℂ) * (((E k - E i) + (E l - E j) : ℝ) : ℂ))) *
            ((ckgGamma z * ckgFilter c₀ (E i - E k) z * ckgFilter c₀ (E l - E j) z : ℝ) : ℂ)))) :=
      MeasureTheory.Integrable.sub hi12 hi3
    rw [MeasureTheory.integral_sub hi123 hi4,
      MeasureTheory.integral_sub hi12 hi3,
      MeasureTheory.integral_add hi1 hi2]
    congr 1; congr 1; congr 1
    · rw [MeasureTheory.integral_finsetSum _ fun i _ =>
        MeasureTheory.integrable_finsetSum _ fun j _ =>
          MeasureTheory.integrable_finsetSum _ fun k _ =>
            MeasureTheory.integrable_finsetSum _ fun k' _ => hz_int _ _ _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MeasureTheory.integral_finsetSum _ fun j _ =>
        MeasureTheory.integrable_finsetSum _ fun k _ =>
          MeasureTheory.integrable_finsetSum _ fun k' _ => hz_int _ _ _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MeasureTheory.integral_finsetSum _ fun k _ =>
        MeasureTheory.integrable_finsetSum _ fun k' _ => hz_int _ _ _]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [MeasureTheory.integral_finsetSum _ fun k' _ => hz_int _ _ _]
      refine Finset.sum_congr rfl fun k' _ => by rw [hz_val]; ring
    · rw [MeasureTheory.integral_finsetSum _ fun i _ =>
        MeasureTheory.integrable_finsetSum _ fun j _ =>
          MeasureTheory.integrable_finsetSum _ fun l _ =>
            MeasureTheory.integrable_finsetSum _ fun l' _ => hz_int _ _ _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MeasureTheory.integral_finsetSum _ fun j _ =>
        MeasureTheory.integrable_finsetSum _ fun l _ =>
          MeasureTheory.integrable_finsetSum _ fun l' _ => hz_int _ _ _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MeasureTheory.integral_finsetSum _ fun l _ =>
        MeasureTheory.integrable_finsetSum _ fun l' _ => hz_int _ _ _]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [MeasureTheory.integral_finsetSum _ fun l' _ => hz_int _ _ _]
      refine Finset.sum_congr rfl fun l' _ => by rw [hz_val]; ring
    · rw [MeasureTheory.integral_finsetSum _ fun i _ =>
        MeasureTheory.integrable_finsetSum _ fun j _ =>
          MeasureTheory.integrable_finsetSum _ fun k _ =>
            MeasureTheory.integrable_finsetSum _ fun l _ => hz_int _ _ _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MeasureTheory.integral_finsetSum _ fun j _ =>
        MeasureTheory.integrable_finsetSum _ fun k _ =>
          MeasureTheory.integrable_finsetSum _ fun l _ => hz_int _ _ _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MeasureTheory.integral_finsetSum _ fun k _ =>
        MeasureTheory.integrable_finsetSum _ fun l _ => hz_int _ _ _]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [MeasureTheory.integral_finsetSum _ fun l _ => hz_int _ _ _]
      refine Finset.sum_congr rfl fun l _ => by rw [hz_val]; ring
    · rw [MeasureTheory.integral_finsetSum _ fun i _ =>
        MeasureTheory.integrable_finsetSum _ fun j _ =>
          MeasureTheory.integrable_finsetSum _ fun l _ =>
            MeasureTheory.integrable_finsetSum _ fun k _ => hz_int _ _ _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MeasureTheory.integral_finsetSum _ fun j _ =>
        MeasureTheory.integrable_finsetSum _ fun l _ =>
          MeasureTheory.integrable_finsetSum _ fun k _ => hz_int _ _ _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MeasureTheory.integral_finsetSum _ fun l _ =>
        MeasureTheory.integrable_finsetSum _ fun k _ => hz_int _ _ _]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [MeasureTheory.integral_finsetSum _ fun k _ => hz_int _ _ _]
      refine Finset.sum_congr rfl fun k _ => by rw [hz_val]; ring
  -- Now evaluate the outer `v`-integral in `ℂ` and take `.re`
  have hv_int : ∀ (a : ℝ) (c : ℂ),
      MeasureTheory.Integrable
        (fun v : ℝ => (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) *
          (c * Complex.exp (Complex.I * (v : ℂ) * (a : ℂ)))) := by
    intro a c
    have h := (sech_exp_integrable a).const_mul c
    convert h using 1
    ext v; ring
  have hv_val : ∀ (a : ℝ) (c : ℂ),
      (∫ v : ℝ, (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) *
          (c * Complex.exp (Complex.I * (v : ℂ) * (a : ℂ)))) =
        c * (ckgSechHalf a : ℂ) := by
    intro a c
    have hrew : (fun v : ℝ => (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) *
        (c * Complex.exp (Complex.I * (v : ℂ) * (a : ℂ)))) =
      fun v : ℝ => c * ((((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (v : ℂ) * (a : ℂ))) := by
      ext v; ring
    rw [hrew, MeasureTheory.integral_const_mul, hSech a]
  have hC_eq :
      ((∫ v : ℝ, (Real.cosh (2 * Real.pi * v))⁻¹ *
          (∫ z : ℝ, ckgGamma z * matHsNormSq (annihOp hD c₀ u v z Y)) : ℝ) : ℂ) =
        (Yᴴ * parentOp hD c₀ u Y).trace := by
    rw [← integral_ofReal_complex]
    have hrew :
        (fun v : ℝ =>
          (((Real.cosh (2 * Real.pi * v))⁻¹ *
            (∫ z : ℝ, ckgGamma z * matHsNormSq (annihOp hD c₀ u v z Y)) : ℝ) : ℂ)) =
        fun v : ℝ =>
          (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) * F_LL v +
          (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) * F_RR v -
          (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) * F_LR v -
          (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) * F_RL v := by
      ext v
      rw [Complex.ofReal_mul, hz_eval v]
      ring
    rw [hrew]
    have hvi1 : MeasureTheory.Integrable (fun v : ℝ => (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) * F_LL v) := by
      simp_rw [F_LL, Finset.mul_sum]
      exact MeasureTheory.integrable_finsetSum _ fun _ _ =>
        MeasureTheory.integrable_finsetSum _ fun _ _ =>
          MeasureTheory.integrable_finsetSum _ fun _ _ =>
            MeasureTheory.integrable_finsetSum _ fun _ _ => hv_int _ _
    have hvi2 : MeasureTheory.Integrable (fun v : ℝ => (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) * F_RR v) := by
      simp_rw [F_RR, Finset.mul_sum]
      exact MeasureTheory.integrable_finsetSum _ fun _ _ =>
        MeasureTheory.integrable_finsetSum _ fun _ _ =>
          MeasureTheory.integrable_finsetSum _ fun _ _ =>
            MeasureTheory.integrable_finsetSum _ fun _ _ => hv_int _ _
    have hvi3 : MeasureTheory.Integrable (fun v : ℝ => (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) * F_LR v) := by
      simp_rw [F_LR, Finset.mul_sum]
      exact MeasureTheory.integrable_finsetSum _ fun _ _ =>
        MeasureTheory.integrable_finsetSum _ fun _ _ =>
          MeasureTheory.integrable_finsetSum _ fun _ _ =>
            MeasureTheory.integrable_finsetSum _ fun _ _ => hv_int _ _
    have hvi4 : MeasureTheory.Integrable (fun v : ℝ => (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) * F_RL v) := by
      simp_rw [F_RL, Finset.mul_sum]
      exact MeasureTheory.integrable_finsetSum _ fun _ _ =>
        MeasureTheory.integrable_finsetSum _ fun _ _ =>
          MeasureTheory.integrable_finsetSum _ fun _ _ =>
            MeasureTheory.integrable_finsetSum _ fun _ _ => hv_int _ _
    have hvi12 : MeasureTheory.Integrable (fun v : ℝ =>
        (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) * F_LL v +
        (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) * F_RR v) := hvi1.fun_add hvi2
    have hvi123 : MeasureTheory.Integrable (fun v : ℝ =>
        (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) * F_LL v +
        (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) * F_RR v -
        (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) * F_LR v) :=
      MeasureTheory.Integrable.sub hvi12 hvi3
    rw [MeasureTheory.integral_sub hvi123 hvi4,
      MeasureTheory.integral_sub hvi12 hvi3,
      MeasureTheory.integral_add hvi1 hvi2]
    -- Evaluate each of the 4 `v`-integrals explicitly
    have hI1 :
        (∫ v : ℝ, (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) * F_LL v) =
          ∑ j : n, ∑ k : n, star (Y' k j) * (∑ k' : n, W' k k' * Y' k' j) := by
      simp_rw [F_LL, Finset.mul_sum]
      rw [MeasureTheory.integral_finsetSum _ fun _ _ =>
        MeasureTheory.integrable_finsetSum _ fun _ _ =>
          MeasureTheory.integrable_finsetSum _ fun _ _ =>
            MeasureTheory.integrable_finsetSum _ fun _ _ => hv_int _ _]
      have heval :
          ∑ i : n, ∫ v : ℝ, ∑ j : n, ∑ k : n, ∑ k' : n,
            (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) *
              ((star (u' i k) * u' i k' * star (Y' k j) * Y' k' j *
                (ckgOverlap c₀ (E i - E k) (E i - E k') : ℂ)) *
                Complex.exp (Complex.I * (v : ℂ) * ((E k - E k' : ℝ) : ℂ))) =
          ∑ i : n, ∑ j : n, ∑ k : n, ∑ k' : n,
            (star (u' i k) * u' i k' * star (Y' k j) * Y' k' j *
              (ckgOverlap c₀ (E i - E k) (E i - E k') : ℂ)) * (ckgSechHalf (E k - E k') : ℂ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [MeasureTheory.integral_finsetSum _ fun _ _ =>
          MeasureTheory.integrable_finsetSum _ fun _ _ =>
            MeasureTheory.integrable_finsetSum _ fun _ _ => hv_int _ _]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [MeasureTheory.integral_finsetSum _ fun _ _ =>
          MeasureTheory.integrable_finsetSum _ fun _ _ => hv_int _ _]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [MeasureTheory.integral_finsetSum _ fun _ _ => hv_int _ _]
        refine Finset.sum_congr rfl fun k' _ => hv_val _ _
      rw [heval]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k' _ => ?_
      simp only [W', weightedLossOp, lossOp, toEig_fromEig, Matrix.of_apply,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by dsimp only [E, u']; ring
    have hI2 :
        (∫ v : ℝ, (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) * F_RR v) =
          ∑ i : n, ∑ l : n, star (Y' i l) * (∑ l' : n, Y' i l' * W' l' l) := by
      simp_rw [F_RR, Finset.mul_sum]
      rw [MeasureTheory.integral_finsetSum _ fun _ _ =>
        MeasureTheory.integrable_finsetSum _ fun _ _ =>
          MeasureTheory.integrable_finsetSum _ fun _ _ =>
            MeasureTheory.integrable_finsetSum _ fun _ _ => hv_int _ _]
      have heval :
          ∑ i : n, ∫ v : ℝ, ∑ j : n, ∑ l : n, ∑ l' : n,
            (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) *
              ((star (Y' i l) * Y' i l' * star (u' l j) * u' l' j *
                (Real.exp ((E l + E l' - 2 * E j) / 2) : ℂ) *
                (ckgOverlap c₀ (E l - E j) (E l' - E j) : ℂ)) *
                Complex.exp (Complex.I * (v : ℂ) * ((E l' - E l : ℝ) : ℂ))) =
          ∑ i : n, ∑ j : n, ∑ l : n, ∑ l' : n,
            (star (Y' i l) * Y' i l' * star (u' l j) * u' l' j *
              (Real.exp ((E l + E l' - 2 * E j) / 2) : ℂ) *
              (ckgOverlap c₀ (E l - E j) (E l' - E j) : ℂ)) * (ckgSechHalf (E l' - E l) : ℂ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [MeasureTheory.integral_finsetSum _ fun _ _ =>
          MeasureTheory.integrable_finsetSum _ fun _ _ =>
            MeasureTheory.integrable_finsetSum _ fun _ _ => hv_int _ _]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [MeasureTheory.integral_finsetSum _ fun _ _ =>
          MeasureTheory.integrable_finsetSum _ fun _ _ => hv_int _ _]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [MeasureTheory.integral_finsetSum _ fun _ _ => hv_int _ _]
        refine Finset.sum_congr rfl fun l' _ => hv_val _ _
      rw [heval]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l' _ => ?_
      simp only [W', weightedLossOp, lossOp, toEig_fromEig, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hover :
          Real.exp ((E l + E l' - 2 * E j) / 2) * ckgOverlap c₀ (E l - E j) (E l' - E j) =
            ckgOverlap c₀ (E j - E l') (E j - E l) := by
        have h := ckgOverlap_neg c₀ (E l' - E j) (E l - E j)
        have e1 : -(E l' - E j) = E j - E l' := by ring
        have e2 : -(E l - E j) = E j - E l := by ring
        have e3 : ((E l' - E j) + (E l - E j)) / 2 = (E l + E l' - 2 * E j) / 2 := by ring
        have hsym : ckgOverlap c₀ (E l' - E j) (E l - E j) = ckgOverlap c₀ (E l - E j) (E l' - E j) := by
          unfold ckgOverlap
          exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => by ring)
        rw [e1, e2, e3, hsym] at h
        exact h.symm
      have hoverC :
          (Real.exp ((E l + E l' - 2 * E j) / 2) : ℂ) *
              (ckgOverlap c₀ (E l - E j) (E l' - E j) : ℂ) =
            (ckgOverlap c₀ (E j - E l') (E j - E l) : ℂ) := by
        exact_mod_cast hover
      have hu1 : star (toEig hD u l j) = toEig hD u j l := hu' l j
      have hu2 : toEig hD u l' j = star (toEig hD u j l') := (hu' j l').symm
      dsimp only [E, u']
      rw [hu1, hu2]
      linear_combination
        (star (Y' i l) * Y' i l' * star (toEig hD u j l') * toEig hD u j l *
          (ckgSechHalf (hD.eigenvalues l' - hD.eigenvalues l) : ℂ)) * hoverC
    have hI34 :
        -(∫ v : ℝ, (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) * F_LR v) -
          (∫ v : ℝ, (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) * F_RL v) =
          -(∑ a : n, ∑ b : n, star (Y' a b) *
            ∑ c : n, ∑ d : n,
              (Real.exp ((E a + E b - E c - E d) / 4) : ℂ) *
              (ckgOverlap c₀ (E a - E c) (E b - E d) : ℂ) *
              u' a c * Y' c d * star (u' b d)) := by
      have heval3 :
          (∫ v : ℝ, (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) * F_LR v) =
            ∑ c : n, ∑ b : n, ∑ a : n, ∑ d : n,
              (star (u' c a) * u' d b * star (Y' a b) * Y' c d *
                (Real.exp ((E d - E b) / 2) : ℂ) *
                (ckgOverlap c₀ (E c - E a) (E d - E b) : ℂ)) *
                (ckgSechHalf ((E a - E c) + (E d - E b)) : ℂ) := by
        simp_rw [F_LR, Finset.mul_sum]
        rw [MeasureTheory.integral_finsetSum _ fun _ _ =>
          MeasureTheory.integrable_finsetSum _ fun _ _ =>
            MeasureTheory.integrable_finsetSum _ fun _ _ =>
              MeasureTheory.integrable_finsetSum _ fun _ _ => hv_int _ _]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [MeasureTheory.integral_finsetSum _ fun _ _ =>
          MeasureTheory.integrable_finsetSum _ fun _ _ =>
            MeasureTheory.integrable_finsetSum _ fun _ _ => hv_int _ _]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [MeasureTheory.integral_finsetSum _ fun _ _ =>
          MeasureTheory.integrable_finsetSum _ fun _ _ => hv_int _ _]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [MeasureTheory.integral_finsetSum _ fun _ _ => hv_int _ _]
        refine Finset.sum_congr rfl fun d _ => hv_val _ _
      have heval4 :
          (∫ v : ℝ, (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) * F_RL v) =
            ∑ a : n, ∑ d : n, ∑ b : n, ∑ c : n,
              (star (Y' a b) * Y' c d * star (u' b d) * u' a c *
                (Real.exp ((E b - E d) / 2) : ℂ) *
                (ckgOverlap c₀ (E b - E d) (E a - E c) : ℂ)) *
                (ckgSechHalf ((E a - E c) + (E d - E b)) : ℂ) := by
        simp_rw [F_RL, Finset.mul_sum]
        rw [MeasureTheory.integral_finsetSum _ fun _ _ =>
          MeasureTheory.integrable_finsetSum _ fun _ _ =>
            MeasureTheory.integrable_finsetSum _ fun _ _ =>
              MeasureTheory.integrable_finsetSum _ fun _ _ => hv_int _ _]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [MeasureTheory.integral_finsetSum _ fun _ _ =>
          MeasureTheory.integrable_finsetSum _ fun _ _ =>
            MeasureTheory.integrable_finsetSum _ fun _ _ => hv_int _ _]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [MeasureTheory.integral_finsetSum _ fun _ _ =>
          MeasureTheory.integrable_finsetSum _ fun _ _ => hv_int _ _]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [MeasureTheory.integral_finsetSum _ fun _ _ => hv_int _ _]
        refine Finset.sum_congr rfl fun c _ => hv_val _ _
      rw [heval3, heval4]
      -- Reorder both 4-fold sums to `(a, b, c, d)`
      have hreord3 :
          ∑ c : n, ∑ b : n, ∑ a : n, ∑ d : n,
              (star (u' c a) * u' d b * star (Y' a b) * Y' c d *
                (Real.exp ((E d - E b) / 2) : ℂ) *
                (ckgOverlap c₀ (E c - E a) (E d - E b) : ℂ)) *
                (ckgSechHalf ((E a - E c) + (E d - E b)) : ℂ) =
          ∑ a : n, ∑ b : n, ∑ c : n, ∑ d : n,
              (star (u' c a) * u' d b * star (Y' a b) * Y' c d *
                (Real.exp ((E d - E b) / 2) : ℂ) *
                (ckgOverlap c₀ (E c - E a) (E d - E b) : ℂ)) *
                (ckgSechHalf ((E a - E c) + (E d - E b)) : ℂ) := by
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      have hreord4 :
          ∑ a : n, ∑ d : n, ∑ b : n, ∑ c : n,
              (star (Y' a b) * Y' c d * star (u' b d) * u' a c *
                (Real.exp ((E b - E d) / 2) : ℂ) *
                (ckgOverlap c₀ (E b - E d) (E a - E c) : ℂ)) *
                (ckgSechHalf ((E a - E c) + (E d - E b)) : ℂ) =
          ∑ a : n, ∑ b : n, ∑ c : n, ∑ d : n,
              (star (Y' a b) * Y' c d * star (u' b d) * u' a c *
                (Real.exp ((E b - E d) / 2) : ℂ) *
                (ckgOverlap c₀ (E b - E d) (E a - E c) : ℂ)) *
                (ckgSechHalf ((E a - E c) + (E d - E b)) : ℂ) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
      rw [hreord3, hreord4]
      simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      set s : ℝ := E c - E a
      set t : ℝ := E b - E d
      have hmix := ckg_mixed_term_overlap c₀ s t
      have hs_neg : -s = E a - E c := by dsimp only [s]; ring
      have ht_neg : -t = E d - E b := by dsimp only [t]; ring
      have hsech_even : ckgSechHalf ((E a - E c) + (E d - E b)) = ckgSechHalf (s + t) := by
        unfold ckgSechHalf
        have : ((E a - E c) + (E d - E b)) / 4 = -((s + t) / 4) := by dsimp only [s, t]; ring
        rw [this, Real.cosh_neg]
      have hsym : ckgOverlap c₀ (E b - E d) (E a - E c) = ckgOverlap c₀ (-s) t := by
        rw [hs_neg]
        unfold ckgOverlap
        exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => by ring)
      have hts : (t - s) / 4 = (E a + E b - E c - E d) / 4 := by dsimp only [s, t]; ring
      have hmix' :
          -ckgSechHalf ((E a - E c) + (E d - E b)) *
              (Real.exp ((E b - E d) / 2) * ckgOverlap c₀ (E b - E d) (E a - E c) +
                Real.exp ((E d - E b) / 2) * ckgOverlap c₀ (E c - E a) (E d - E b)) =
            -Real.exp ((E a + E b - E c - E d) / 4) * ckgOverlap c₀ (E a - E c) (E b - E d) := by
        rw [hsech_even, hsym, ← hs_neg, ← ht_neg, ← hts]
        exact hmix
      have hmixC :
          -(ckgSechHalf ((E a - E c) + (E d - E b)) : ℂ) *
              ((Real.exp ((E b - E d) / 2) : ℂ) *
                  (ckgOverlap c₀ (E b - E d) (E a - E c) : ℂ) +
                (Real.exp ((E d - E b) / 2) : ℂ) *
                  (ckgOverlap c₀ (E c - E a) (E d - E b) : ℂ)) =
            -(Real.exp ((E a + E b - E c - E d) / 4) : ℂ) *
              (ckgOverlap c₀ (E a - E c) (E b - E d) : ℂ) := by
        exact_mod_cast hmix'
      have hu1 : star (u' c a) = u' a c := hu' c a
      have hu2 : u' d b = star (u' b d) := (hu' b d).symm
      rw [hu1, hu2]
      linear_combination (star (Y' a b) * Y' c d * u' a c * star (u' b d)) * hmixC
    -- Assemble `hI1 + hI2 + hI34` and compare with `(Yᴴ * parentOp ...).trace`
    have hsum_I34 :
        (∫ v : ℝ, (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) * F_LL v) +
        (∫ v : ℝ, (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) * F_RR v) -
        (∫ v : ℝ, (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) * F_LR v) -
        (∫ v : ℝ, (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) * F_RL v) =
        (∑ j : n, ∑ k : n, star (Y' k j) * (∑ k' : n, W' k k' * Y' k' j)) +
        (∑ i : n, ∑ l : n, star (Y' i l) * (∑ l' : n, Y' i l' * W' l' l)) -
        (∑ a : n, ∑ b : n, star (Y' a b) *
          ∑ c : n, ∑ d : n,
            (Real.exp ((E a + E b - E c - E d) / 4) : ℂ) *
            (ckgOverlap c₀ (E a - E c) (E b - E d) : ℂ) *
            u' a c * Y' c d * star (u' b d)) := by
      rw [hI1, hI2]
      linear_combination hI34
    rw [hsum_I34]
    rw [← trace_toEig hD, toEig_mul, toEig_conjTranspose]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      toEig_parentOp, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hmatch1 :
        ∑ j : n, ∑ k : n, star (Y' k j) * ∑ k' : n, W' k k' * Y' k' j =
        ∑ i : n, ∑ j : n, star (toEig hD Y j i) *
          ∑ k : n, toEig hD (weightedLossOp hD c₀ u) j k * toEig hD Y k i := rfl
    have hmatch2 :
        ∑ i : n, ∑ l : n, star (Y' i l) * ∑ l' : n, Y' i l' * W' l' l =
        ∑ i : n, ∑ j : n, star (toEig hD Y j i) *
          ∑ l : n, toEig hD Y j l * toEig hD (weightedLossOp hD c₀ u) l i :=
      Finset.sum_comm
    have hmatch3 :
        ∑ a : n, ∑ b : n, star (Y' a b) *
          ∑ c : n, ∑ d : n,
            (Real.exp ((E a + E b - E c - E d) / 4) : ℂ) *
            (ckgOverlap c₀ (E a - E c) (E b - E d) : ℂ) *
            u' a c * Y' c d * star (u' b d) =
        ∑ i : n, ∑ j : n, star (toEig hD Y j i) *
          ∑ k : n, ∑ l : n,
            (Real.exp ((hD.eigenvalues j + hD.eigenvalues i -
              hD.eigenvalues k - hD.eigenvalues l) / 4) : ℂ) *
            (ckgOverlap c₀ (hD.eigenvalues j - hD.eigenvalues k)
              (hD.eigenvalues i - hD.eigenvalues l) : ℂ) *
            toEig hD u j k * toEig hD Y k l * star (toEig hD u i l) :=
      Finset.sum_comm
    rw [hmatch1, hmatch2, hmatch3]
  have hre := congr_arg Complex.re hC_eq
  simpa using hre

/-- §1.1 Positivity of the single-letter parent operator `𝒜_u`:
`0 ≤ Re Tr(Yᴴ 𝒜_u(Y))` for every finite Hermitian `D`, Hermitian jump `u`, and arbitrary `Y`. -/
theorem parentOp_dirichlet_nonneg {D u : Matrix n n ℂ}
    (hD : D.IsHermitian) (hu : u.IsHermitian) (c₀ : ℝ) (Y : Matrix n n ℂ)
    (hSech : ∀ a : ℝ,
      (∫ v : ℝ, (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (v : ℂ) * (a : ℂ))) = (ckgSechHalf a : ℂ)) :
    0 ≤ (Yᴴ * parentOp hD c₀ u Y).trace.re := by
  rw [← parentOp_inner_eq_annih_integrated hD hu c₀ Y hSech]
  refine MeasureTheory.integral_nonneg fun v => ?_
  refine mul_nonneg (inv_nonneg.mpr (Real.cosh_pos _).le) ?_
  refine MeasureTheory.integral_nonneg fun z => ?_
  exact mul_nonneg (ckgGamma_pos z).le (matHsNormSq_nonneg _)

end SitewiseCKG

end QuantumThermalization
