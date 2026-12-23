-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import QuantumThermalization.Core.RankDoublingCore
public import QuantumThermalization.Defs.CoreTypes
public import QuantumThermalization.Defs.SpinAlgebra

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Matrix Rank-Doubling Core (§6 Lemma 6.1)

Pure-Mathlib matrix-analysis engine for the rank-doubling inequality on `Matrix (Fin m) (Fin m) ℂ`:
1. Spectral / `cfc` trace, Hilbert–Schmidt, and `homEnt` decompositions.
2. Continuity of continuous functional calculus `t ↦ cfc f (A t)` on continuous families
   of Hermitian matrices for any continuous scalar `f : ℝ → ℝ` (via Weierstrass approximation).
3. Unconditional pure-Mathlib Hermitian Eckart–Young rank-`2(k + 1)` tail bound
   (connecting the decreasing singular values directly to `|hZ.eigenvalues|` and `Tr f(Z)`).
4. Finiteness of singular parameters along an invertible Hermitian line and 1D integration
   of a globally continuous derivative whose second derivative is bounded off a finite set.
5. Full rank-doubling theorem `rank_doubling_of_daleckii_krein` parameterized only by the
   first- and second-order Daleckii–Krein trace derivative formulas for `f(u) = u² log u²`.
-/

@[expose] public section

open Finset Filter Topology
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator Polynomial

namespace QuantumThermalization

/-! ### Section 1: Basic Hilbert–Schmidt, spectral, and `homEnt` identities -/

section BasicIdentities

variable {m : ℕ}

private lemma unitary_conjTranspose_mul (U : Matrix.unitaryGroup (Fin m) ℂ) :
    (U : Matrix (Fin m) (Fin m) ℂ)ᴴ * (U : Matrix (Fin m) (Fin m) ℂ) = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp U.property

private lemma unitary_mul_conjTranspose (U : Matrix.unitaryGroup (Fin m) ℂ) :
    (U : Matrix (Fin m) (Fin m) ℂ) * (U : Matrix (Fin m) (Fin m) ℂ)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp U.property

lemma hsNorm_nonneg (A : Matrix (Fin m) (Fin m) ℂ) : 0 ≤ hsNorm A :=
  Real.sqrt_nonneg _

lemma trace_conjTranspose_mul_re_eq_sum (A : Matrix (Fin m) (Fin m) ℂ) :
    Complex.re (Aᴴ * A).trace = ∑ i : Fin m, ∑ j : Fin m, ‖A i j‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

lemma trace_conjTranspose_mul_re_nonneg (A : Matrix (Fin m) (Fin m) ℂ) :
    0 ≤ Complex.re (Aᴴ * A).trace := by
  rw [trace_conjTranspose_mul_re_eq_sum]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma hsNorm_sq_eq_trace_re (A : Matrix (Fin m) (Fin m) ℂ) :
    (hsNorm A) ^ 2 = Complex.re (Aᴴ * A).trace := by
  unfold hsNorm
  exact Real.sq_sqrt (trace_conjTranspose_mul_re_nonneg A)

lemma hsNorm_sq_eq_sum (A : Matrix (Fin m) (Fin m) ℂ) :
    (hsNorm A) ^ 2 = ∑ i : Fin m, ∑ j : Fin m, ‖A i j‖ ^ 2 := by
  rw [hsNorm_sq_eq_trace_re, trace_conjTranspose_mul_re_eq_sum]

lemma hsNorm_eq_zero_iff (A : Matrix (Fin m) (Fin m) ℂ) :
    hsNorm A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hsq : ∑ i : Fin m, ∑ j : Fin m, ‖A i j‖ ^ 2 = 0 := by
      rw [← hsNorm_sq_eq_sum, h, zero_pow two_ne_zero]
    ext i j
    have hi : ∑ j' : Fin m, ‖A i j'‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hsq i (Finset.mem_univ i)
    have hij : ‖A i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp hi j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
  · intro h
    subst h
    simp [hsNorm]

lemma hsNorm_pos_of_ne_zero {A : Matrix (Fin m) (Fin m) ℂ} (hA : A ≠ 0) :
    0 < hsNorm A :=
  lt_of_le_of_ne (hsNorm_nonneg A) (Ne.symm ((hsNorm_eq_zero_iff A).not.mpr hA))

lemma hsNorm_conj_unitary (U : Matrix.unitaryGroup (Fin m) ℂ) (A : Matrix (Fin m) (Fin m) ℂ) :
    hsNorm ((U : Matrix (Fin m) (Fin m) ℂ)ᴴ * A * (U : Matrix (Fin m) (Fin m) ℂ)) = hsNorm A := by
  have hUUh := unitary_mul_conjTranspose U
  unfold hsNorm
  congr 2
  have h1 :
      ((U : Matrix (Fin m) (Fin m) ℂ)ᴴ * A * (U : Matrix (Fin m) (Fin m) ℂ))ᴴ *
        ((U : Matrix (Fin m) (Fin m) ℂ)ᴴ * A * (U : Matrix (Fin m) (Fin m) ℂ)) =
      (U : Matrix (Fin m) (Fin m) ℂ)ᴴ * (Aᴴ * A) * (U : Matrix (Fin m) (Fin m) ℂ) := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U : Matrix (Fin m) (Fin m) ℂ) (U : Matrix (Fin m) (Fin m) ℂ)ᴴ, hUUh,
      Matrix.one_mul]
  rw [h1, Matrix.trace_mul_cycle, hUUh, Matrix.one_mul]

lemma cfc_eq_spectral {Y : Matrix (Fin m) (Fin m) ℂ} (hY : Y.IsHermitian) (f : ℝ → ℝ) :
    cfc f Y =
      (hY.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) *
        Matrix.diagonal (fun i => (f (hY.eigenvalues i) : ℂ)) *
        (hY.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
  rw [hY.cfc_eq f]
  simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.star_eq_conjTranspose, Function.comp_def]

lemma cfc_congr_eigenvalues {Y : Matrix (Fin m) (Fin m) ℂ} (hY : Y.IsHermitian)
    {f g : ℝ → ℝ} (hfg : ∀ i : Fin m, f (hY.eigenvalues i) = g (hY.eigenvalues i)) :
    cfc f Y = cfc g Y := by
  rw [cfc_eq_spectral hY f, cfc_eq_spectral hY g]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij; simp [hfg i]
  · simp [Matrix.diagonal, hij]

lemma cfc_isHermitian {Y : Matrix (Fin m) (Fin m) ℂ} (hY : Y.IsHermitian) (f : ℝ → ℝ) :
    (cfc f Y).IsHermitian := by
  rw [cfc_eq_spectral hY f]
  show ((hY.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) *
      Matrix.diagonal (fun i => (f (hY.eigenvalues i) : ℂ)) *
      (hY.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)ᴴ)ᴴ = _
  have hdiag :
      (Matrix.diagonal (fun i : Fin m => (f (hY.eigenvalues i) : ℂ)))ᴴ =
        Matrix.diagonal (fun i : Fin m => (f (hY.eigenvalues i) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, Matrix.diagonal, hij, Ne.symm hij]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hdiag, Matrix.mul_assoc]

lemma cfc_trace_eq_sum {Y : Matrix (Fin m) (Fin m) ℂ} (hY : Y.IsHermitian) (f : ℝ → ℝ) :
    (cfc f Y).trace = ∑ i : Fin m, (f (hY.eigenvalues i) : ℂ) := by
  rw [cfc_eq_spectral hY f]
  have hUhU := unitary_conjTranspose_mul hY.eigenvectorUnitary
  rw [Matrix.trace_mul_cycle, hUhU, Matrix.one_mul, Matrix.trace_diagonal]

lemma cfc_trace_re_eq_sum {Y : Matrix (Fin m) (Fin m) ℂ} (hY : Y.IsHermitian) (f : ℝ → ℝ) :
    Complex.re (cfc f Y).trace = ∑ i : Fin m, f (hY.eigenvalues i) := by
  rw [cfc_trace_eq_sum hY f, Complex.re_sum]
  simp

lemma hsNorm_sq_eq_sum_eigenvalues {Y : Matrix (Fin m) (Fin m) ℂ} (hY : Y.IsHermitian) :
    (hsNorm Y) ^ 2 = ∑ i : Fin m, (hY.eigenvalues i) ^ 2 := by
  rw [hsNorm_sq_eq_trace_re]
  have hY2 : Yᴴ * Y = cfc (fun u : ℝ => u ^ 2) Y := by
    rw [hY.eq, cfc_eq_spectral hY]
    have hspec :
        Y = (hY.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) *
          Matrix.diagonal (fun i => (hY.eigenvalues i : ℂ)) *
          (hY.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
        using hY.spectral_theorem
    have hUhU := unitary_conjTranspose_mul hY.eigenvectorUnitary
    conv_lhs => rw [hspec]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (hY.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)ᴴ
        (hY.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ), hUhU, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    congr 2
    ext i
    simp [sq]
  rw [hY2, cfc_trace_re_eq_sum hY]

lemma cfc_mul_cfc {Y : Matrix (Fin m) (Fin m) ℂ} (hY : Y.IsHermitian) (f g : ℝ → ℝ) :
    cfc f Y * cfc g Y = cfc (fun u => f u * g u) Y := by
  rw [cfc_eq_spectral hY f, cfc_eq_spectral hY g, cfc_eq_spectral hY]
  have hUhU := unitary_conjTranspose_mul hY.eigenvectorUnitary
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (hY.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)ᴴ
      (hY.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ), hUhU, Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
  congr 2
  ext i
  simp

lemma cfc_add {Y : Matrix (Fin m) (Fin m) ℂ} (hY : Y.IsHermitian) (f g : ℝ → ℝ) :
    cfc (fun u => f u + g u) Y = cfc f Y + cfc g Y := by
  rw [cfc_eq_spectral hY, cfc_eq_spectral hY f, cfc_eq_spectral hY g]
  have hdiag :
      Matrix.diagonal (fun i => ((f (hY.eigenvalues i) + g (hY.eigenvalues i) : ℝ) : ℂ)) =
        Matrix.diagonal (fun i => (f (hY.eigenvalues i) : ℂ)) +
          Matrix.diagonal (fun i => (g (hY.eigenvalues i) : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.mul_add, Matrix.add_mul]

lemma cfc_smul {Y : Matrix (Fin m) (Fin m) ℂ} (hY : Y.IsHermitian) (c : ℝ) (f : ℝ → ℝ) :
    cfc (fun u => c * f u) Y = (c : ℂ) • cfc f Y := by
  rw [cfc_eq_spectral hY, cfc_eq_spectral hY f]
  have hdiag :
      Matrix.diagonal (fun i => ((c * f (hY.eigenvalues i) : ℝ) : ℂ)) =
        (c : ℂ) • Matrix.diagonal (fun i => (f (hY.eigenvalues i) : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]

lemma cfc_id_eq {Y : Matrix (Fin m) (Fin m) ℂ} (hY : Y.IsHermitian) :
    cfc (fun u : ℝ => u) Y = Y := by
  rw [cfc_eq_spectral hY]
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
    using hY.spectral_theorem.symm

lemma cfc_poly_eval {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian) (p : ℝ[X]) :
    cfc (fun u : ℝ => p.eval u) A = Polynomial.aeval A p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have heval : (fun u : ℝ => (p + q).eval u) = fun u => p.eval u + q.eval u := by
      ext u; simp
    rw [heval, cfc_add hA, hp, hq, map_add]
  | monomial k a =>
    have heval : (fun u : ℝ => (Polynomial.monomial k a).eval u) = fun u => a * u ^ k := by
      ext u; simp
    rw [heval, cfc_smul hA, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.one_mul]
    congr 1
    clear heval
    induction k with
    | zero =>
      simp only [pow_zero]
      rw [cfc_eq_spectral hA]
      have hUUh := unitary_mul_conjTranspose hA.eigenvectorUnitary
      simpa [Matrix.diagonal_one] using hUUh
    | succ k ih =>
      have hpow : (fun u : ℝ => u ^ (k + 1)) = fun u => u ^ k * u := by
        ext u; simp [pow_succ]
      rw [hpow, ← cfc_mul_cfc hA, ih, cfc_id_eq hA, pow_succ]

lemma cfc_conj_unitary {Y : Matrix (Fin m) (Fin m) ℂ} (hY : Y.IsHermitian)
    (U : Matrix.unitaryGroup (Fin m) ℂ) (f : ℝ → ℝ) :
    cfc f ((U : Matrix (Fin m) (Fin m) ℂ)ᴴ * Y * (U : Matrix (Fin m) (Fin m) ℂ)) =
      (U : Matrix (Fin m) (Fin m) ℂ)ᴴ * cfc f Y * (U : Matrix (Fin m) (Fin m) ℂ) := by
  let W : Matrix (Fin m) (Fin m) ℂ :=
    (U : Matrix (Fin m) (Fin m) ℂ)ᴴ * Y * (U : Matrix (Fin m) (Fin m) ℂ)
  have hW : W.IsHermitian := by
    show Wᴴ = W
    simp [W, Matrix.conjTranspose_mul, hY.eq, Matrix.mul_assoc]
  let S : Finset ℝ := Finset.univ.image hY.eigenvalues ∪ Finset.univ.image hW.eigenvalues
  let p : ℝ[X] := Lagrange.interpolate S id f
  have hp_Y : ∀ i : Fin m, p.eval (hY.eigenvalues i) = f (hY.eigenvalues i) := by
    intro i
    exact Lagrange.eval_interpolate_at_node f (Set.injOn_id _)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hp_W : ∀ i : Fin m, p.eval (hW.eigenvalues i) = f (hW.eigenvalues i) := by
    intro i
    exact Lagrange.eval_interpolate_at_node f (Set.injOn_id _)
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  rw [← cfc_congr_eigenvalues hW (f := fun u => p.eval u) hp_W,
    ← cfc_congr_eigenvalues hY (f := fun u => p.eval u) hp_Y,
    cfc_poly_eval hW p, cfc_poly_eval hY p]
  have hUhU := unitary_conjTranspose_mul U
  have hUUh := unitary_mul_conjTranspose U
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h1 h2 =>
    simp only [map_add, h1, h2, Matrix.mul_add, Matrix.add_mul]
  | monomial k a =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul]
    congr 1
    induction k with
    | zero =>
      simp only [pow_zero, Matrix.mul_one, hUhU]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      simp only [W, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (U : Matrix (Fin m) (Fin m) ℂ) (U : Matrix (Fin m) (Fin m) ℂ)ᴴ,
        hUUh, Matrix.one_mul]

lemma cfc_trace_conj_unitary {Y : Matrix (Fin m) (Fin m) ℂ} (hY : Y.IsHermitian)
    (U : Matrix.unitaryGroup (Fin m) ℂ) (f : ℝ → ℝ) :
    (cfc f ((U : Matrix (Fin m) (Fin m) ℂ)ᴴ * Y * (U : Matrix (Fin m) (Fin m) ℂ))).trace =
      (cfc f Y).trace := by
  rw [cfc_conj_unitary hY U f]
  have hUUh := unitary_mul_conjTranspose U
  rw [Matrix.trace_mul_cycle, hUUh, Matrix.one_mul]

lemma cfc_comp_hermitian {Y : Matrix (Fin m) (Fin m) ℂ} (hY : Y.IsHermitian)
    (g f : ℝ → ℝ) :
    cfc g (cfc f Y) = cfc (fun u => g (f u)) Y := by
  have hZ : (cfc f Y).IsHermitian := cfc_isHermitian hY f
  let S : Finset ℝ :=
    Finset.univ.image hZ.eigenvalues ∪ Finset.univ.image (fun i => f (hY.eigenvalues i))
  let p : ℝ[X] := Lagrange.interpolate S id g
  have hp_Z : ∀ i : Fin m, p.eval (hZ.eigenvalues i) = g (hZ.eigenvalues i) := fun i =>
    Lagrange.eval_interpolate_at_node g (Set.injOn_id _)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hp_Y : ∀ i : Fin m, p.eval (f (hY.eigenvalues i)) = g (f (hY.eigenvalues i)) := fun i =>
    Lagrange.eval_interpolate_at_node g (Set.injOn_id _)
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  rw [← cfc_congr_eigenvalues hZ (f := fun u => p.eval u) hp_Z,
    ← cfc_congr_eigenvalues hY (f := fun u => p.eval (f u)) (g := fun u => g (f u)) hp_Y,
    cfc_poly_eval hZ p]
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h1 h2 =>
    have heval : (fun u : ℝ => (p₁ + p₂).eval (f u)) = fun u => p₁.eval (f u) + p₂.eval (f u) := by
      ext u; simp
    rw [heval, map_add, cfc_add hY, h1, h2]
  | monomial k a =>
    have heval : (fun u : ℝ => (Polynomial.monomial k a).eval (f u)) = fun u => a * (f u) ^ k := by
      ext u; simp
    rw [heval, cfc_smul hY, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.one_mul]
    congr 1
    clear heval
    induction k with
    | zero =>
      simp only [pow_zero]
      rw [cfc_eq_spectral hY]
      have hUUh := unitary_mul_conjTranspose hY.eigenvectorUnitary
      simpa [Matrix.diagonal_one] using hUUh.symm
    | succ k ih =>
      have hpow : (fun u : ℝ => (f u) ^ (k + 1)) = fun u => (f u) ^ k * f u := by
        ext u; simp [pow_succ]
      rw [hpow, ← cfc_mul_cfc hY, ← ih, pow_succ]

/-- Decomposition of `homEnt σ Y` into the scalar-entropy trace `Tr f(Y)`, the normalization
term `-‖Y‖₂² log(‖Y‖₂²)`, and the quadratic potential `Tr(Y² (-log σ))`. Valid for ALL Hermitian
`Y`, including `Y = 0`. -/
lemma homEnt_eq_decomp (σ Y : Matrix (Fin m) (Fin m) ℂ) (hY : Y.IsHermitian) :
    homEnt σ Y =
      Complex.re (cfc fEntScalar Y).trace -
        (hsNorm Y) ^ 2 * Real.log ((hsNorm Y) ^ 2) +
        Complex.re ((Y * Y) * (-matLog σ)).trace := by
  by_cases h0 : hsNorm Y = 0
  · have hY0 : Y = 0 := (hsNorm_eq_zero_iff Y).mp h0
    subst hY0
    have hcfc0 : Complex.re (cfc fEntScalar (0 : Matrix (Fin m) (Fin m) ℂ)).trace = 0 := by
      rw [cfc_trace_re_eq_sum hY]
      refine Finset.sum_eq_zero fun i _ => ?_
      have heig : hY.eigenvalues i = 0 := by
        have hsum := hsNorm_sq_eq_sum_eigenvalues hY
        rw [h0, zero_pow two_ne_zero] at hsum
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp hsum.symm i
          (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp this
      simp [heig, fEntScalar]
    rw [hcfc0, h0]
    simp [homEnt, h0]
  · have hr_pos : 0 < (hsNorm Y) ^ 2 := by positivity
    have hY2 : Y * Y = cfc (fun u : ℝ => u ^ 2) Y := by
      have hsq : (fun u : ℝ => u ^ 2) = fun u => u * u := by ext u; ring
      rw [hsq, ← cfc_mul_cfc hY, cfc_id_eq hY]
    have hscaled : (((hsNorm Y) ^ 2 : ℝ) : ℂ)⁻¹ • (Y * Y) =
        cfc (fun u : ℝ => ((hsNorm Y) ^ 2)⁻¹ * u ^ 2) Y := by
      rw [hY2, cfc_smul hY]
      simp
    have hlog : matLog ((((hsNorm Y) ^ 2 : ℝ) : ℂ)⁻¹ • (Y * Y)) =
        cfc (fun u : ℝ => Real.log (((hsNorm Y) ^ 2)⁻¹ * u ^ 2)) Y := by
      unfold matLog
      rw [hscaled, cfc_comp_hermitian hY]
    have hprod : (Y * Y) * matLog ((((hsNorm Y) ^ 2 : ℝ) : ℂ)⁻¹ • (Y * Y)) =
        cfc (fun u : ℝ => u ^ 2 * Real.log (((hsNorm Y) ^ 2)⁻¹ * u ^ 2)) Y := by
      rw [hlog, hY2, cfc_mul_cfc hY]
    have hsplit_fn : ∀ u : ℝ,
        u ^ 2 * Real.log (((hsNorm Y) ^ 2)⁻¹ * u ^ 2) =
          fEntScalar u - u ^ 2 * Real.log ((hsNorm Y) ^ 2) := by
      intro u
      by_cases hu : u = 0
      · simp [hu, fEntScalar]
      · have hu2 : 0 < u ^ 2 := by positivity
        rw [Real.log_mul (inv_ne_zero hr_pos.ne') hu2.ne', Real.log_inv]
        unfold fEntScalar
        ring
    unfold homEnt
    rw [ite_eq_right_iff.mpr (fun h => absurd h h0)]
    simp only []
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, hprod, cfc_trace_re_eq_sum hY]
    have hsum_split :
        ∑ i : Fin m, (hY.eigenvalues i) ^ 2 * Real.log (((hsNorm Y) ^ 2)⁻¹ * (hY.eigenvalues i) ^ 2) =
          Complex.re (cfc fEntScalar Y).trace - (hsNorm Y) ^ 2 * Real.log ((hsNorm Y) ^ 2) := by
      calc
        ∑ i : Fin m, (hY.eigenvalues i) ^ 2 * Real.log (((hsNorm Y) ^ 2)⁻¹ * (hY.eigenvalues i) ^ 2)
          = ∑ i : Fin m, (fEntScalar (hY.eigenvalues i) - (hY.eigenvalues i) ^ 2 * Real.log ((hsNorm Y) ^ 2)) :=
            Finset.sum_congr rfl fun i _ => hsplit_fn (hY.eigenvalues i)
        _ = (∑ i : Fin m, fEntScalar (hY.eigenvalues i)) -
              (∑ i : Fin m, (hY.eigenvalues i) ^ 2) * Real.log ((hsNorm Y) ^ 2) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
        _ = Complex.re (cfc fEntScalar Y).trace - (hsNorm Y) ^ 2 * Real.log ((hsNorm Y) ^ 2) := by
            rw [cfc_trace_re_eq_sum hY, hsNorm_sq_eq_sum_eigenvalues hY]
    have hneg :
        -Complex.re ((Y * Y) * matLog σ).trace = Complex.re ((Y * Y) * (-matLog σ)).trace := by
      rw [Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]
    linarith

/-- Identification of the linear directional derivative `dF` in `lem_6_1_rank_doubling`
with `Φ'(0) + Ψ'(0) + Q'(0)` for Hermitian `X ≠ 0` and Hermitian `Z₁`. -/
lemma dF_eq_decomp (σ X Z₁ : Matrix (Fin m) (Fin m) ℂ)
    (hX : X.IsHermitian) (hZ : Z₁.IsHermitian) (hX0 : hsNorm X ≠ 0) :
    let Xhat := ((hsNorm X)⁻¹ : ℂ) • X
    let G := matLog (Xhat * Xhat) * Xhat +
      ((1 / 2 : ℂ)) • ((-matLog σ) * Xhat + Xhat * (-matLog σ))
    2 * hsNorm X * Complex.re (hsInner Z₁ G) =
      Complex.re (hsInner Z₁ (cfc fEntDeriv X)) -
        2 * Complex.re (hsInner Z₁ X) * (Real.log ((hsNorm X) ^ 2) + 1) +
        Complex.re ((X * Z₁ + Z₁ * X) * (-matLog σ)).trace := by
  intro Xhat G
  have hr_pos : 0 < hsNorm X := lt_of_le_of_ne (hsNorm_nonneg X) (Ne.symm hX0)
  have hr2_pos : 0 < (hsNorm X) ^ 2 := by positivity
  have hXhat_cfc : Xhat = cfc (fun u : ℝ => (hsNorm X)⁻¹ * u) X := by
    simp only [Xhat, cfc_smul hX, cfc_id_eq hX, Complex.ofReal_inv]
  have hXhat2 : Xhat * Xhat = cfc (fun u : ℝ => ((hsNorm X)⁻¹ * u) ^ 2) X := by
    rw [hXhat_cfc, cfc_mul_cfc hX]
    congr 1; ext u; ring
  have hlogXhat2 : matLog (Xhat * Xhat) = cfc (fun u : ℝ => Real.log (((hsNorm X)⁻¹ * u) ^ 2)) X := by
    unfold matLog
    rw [hXhat2, cfc_comp_hermitian hX]
  have hterm1 :
      ((2 * hsNorm X : ℝ) : ℂ) • (matLog (Xhat * Xhat) * Xhat) =
        cfc fEntDeriv X - ((2 * (Real.log ((hsNorm X) ^ 2) + 1) : ℝ) : ℂ) • X := by
    have hL :
        ((2 * hsNorm X : ℝ) : ℂ) • (matLog (Xhat * Xhat) * Xhat) =
          cfc (fun u : ℝ => (2 * hsNorm X) * (Real.log (((hsNorm X)⁻¹ * u) ^ 2) * ((hsNorm X)⁻¹ * u))) X := by
      rw [hlogXhat2, hXhat_cfc, cfc_mul_cfc hX, ← cfc_smul hX]
    have hR :
        cfc fEntDeriv X - ((2 * (Real.log ((hsNorm X) ^ 2) + 1) : ℝ) : ℂ) • X =
          cfc (fun u : ℝ => fEntDeriv u + (-(2 * (Real.log ((hsNorm X) ^ 2) + 1))) * u) X := by
      rw [cfc_add hX, cfc_smul hX, cfc_id_eq hX]
      simp [sub_eq_add_neg]
    rw [hL, hR]
    congr 1
    ext u
    by_cases hu : u = 0
    · simp [hu, fEntDeriv]
    · have hu2 : 0 < u ^ 2 := by positivity
      have hsq : ((hsNorm X)⁻¹ * u) ^ 2 = u ^ 2 / (hsNorm X) ^ 2 := by ring
      rw [hsq, Real.log_div hu2.ne' hr2_pos.ne']
      unfold fEntDeriv
      have hr_ne : hsNorm X ≠ 0 := hX0
      field_simp [hr_ne]
      ring
  have hterm2 :
      2 * hsNorm X *
          Complex.re (hsInner Z₁ (((1 / 2 : ℂ)) • ((-matLog σ) * Xhat + Xhat * (-matLog σ)))) =
        Complex.re ((X * Z₁ + Z₁ * X) * (-matLog σ)).trace := by
    unfold hsInner
    have hZ_h : Z₁ᴴ = Z₁ := hZ.eq
    rw [hZ_h]
    have hXhat_smul : (-matLog σ) * Xhat + Xhat * (-matLog σ) =
        ((hsNorm X)⁻¹ : ℂ) • ((-matLog σ) * X + X * (-matLog σ)) := by
      simp [Xhat, smul_add]
    rw [hXhat_smul, smul_smul, Matrix.mul_smul, Matrix.trace_smul]
    have hscalar : ((1 / 2 : ℂ) * ((hsNorm X : ℂ)⁻¹)) = (((2 * hsNorm X)⁻¹ : ℝ) : ℂ) := by
      push_cast; ring
    rw [hscalar, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have hcancel : 2 * hsNorm X * ((2 * hsNorm X)⁻¹ *
        Complex.re (Z₁ * ((-matLog σ) * X + X * (-matLog σ))).trace) =
      Complex.re (Z₁ * ((-matLog σ) * X + X * (-matLog σ))).trace := by
      have hne : (2 * hsNorm X : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    rw [hcancel]
    congr 1
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add]
    have h1 : (Z₁ * ((-matLog σ) * X)).trace = (X * Z₁ * (-matLog σ)).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    have h2 : (Z₁ * (X * (-matLog σ))).trace = (Z₁ * X * (-matLog σ)).trace := by
      rw [Matrix.mul_assoc]
    rw [h1, h2]
  have hsplit_G :
      2 * hsNorm X * Complex.re (hsInner Z₁ G) =
        2 * hsNorm X * Complex.re (hsInner Z₁ (matLog (Xhat * Xhat) * Xhat)) +
        2 * hsNorm X *
          Complex.re (hsInner Z₁ (((1 / 2 : ℂ)) • ((-matLog σ) * Xhat + Xhat * (-matLog σ)))) := by
    simp only [G, hsInner, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    ring
  rw [hsplit_G, hterm2]
  have h1_re :
      2 * hsNorm X * Complex.re (hsInner Z₁ (matLog (Xhat * Xhat) * Xhat)) =
        Complex.re (hsInner Z₁ (((2 * hsNorm X : ℝ) : ℂ) • (matLog (Xhat * Xhat) * Xhat))) := by
    simp [hsInner, Matrix.trace_smul]
  rw [h1_re, hterm1]
  simp only [hsInner, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

end BasicIdentities

/-! ### Section 2: Continuity of `cfc f` on Hermitian matrix families -/

section CFCContinuity

variable {m : ℕ}

lemma opNorm_cfc_le_of_bound {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i : Fin m, |f (hA.eigenvalues i)| ≤ C) :
    ‖cfc f A‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v => ?_
  let b := hA.eigenvectorBasis
  have h_apply : ∀ i : Fin m,
      (Matrix.toEuclideanLin (cfc f A)) (b i) = (f (hA.eigenvalues i) : ℂ) • b i := by
    intro i
    have hcfc := cfc_eq_spectral hA f
    have hcol : ∀ k : Fin m, (b i).ofLp k = (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) k i :=
      fun _ => rfl
    have hUh_bi : ((hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)ᴴ *ᵥ (b i).ofLp) =
        Pi.single i (1 : ℂ) := by
      have hUhU := unitary_conjTranspose_mul hA.eigenvectorUnitary
      ext k
      have hk := congr_fun (congr_fun hUhU k) i
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, hcol, Pi.single_apply,
        Matrix.one_apply] using hk
    have hmul : (cfc f A) *ᵥ (b i).ofLp = (f (hA.eigenvalues i) : ℂ) • (b i).ofLp := by
      rw [hcfc, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUh_bi]
      ext k
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply,
        Pi.smul_apply, smul_eq_mul, hcol, mul_ite, mul_zero]
      rw [Finset.sum_eq_single i]
      · simp [Matrix.diagonal, mul_comm]
      · intro j _ hji; simp [Matrix.diagonal, hji]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    ext j
    exact congr_fun hmul j
  have hv_repr : v = ∑ i : Fin m, inner ℂ (b i) v • b i := (b.sum_repr' v).symm
  have hMv : (Matrix.toEuclideanLin (cfc f A)) v =
      ∑ i : Fin m, ((f (hA.eigenvalues i) : ℂ) * inner ℂ (b i) v) • b i := by
    conv_lhs => rw [hv_repr]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, h_apply i, smul_smul, mul_comm]
  have hnorm_sum : ∀ c : Fin m → ℂ, ‖∑ i : Fin m, c i • b i‖ ^ 2 = ∑ i : Fin m, ‖c i‖ ^ 2 := by
    intro c
    rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcoord : (b.repr (∑ j : Fin m, c j • b j)).ofLp i = c i := by
      simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, b.repr_self, EuclideanSpace.single, PiLp.single_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    rw [hcoord]
  have hnorm_sq : ‖(Matrix.toEuclideanLin (cfc f A)) v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
    rw [hMv, hnorm_sum]
    calc
      ∑ i : Fin m, ‖(f (hA.eigenvalues i) : ℂ) * inner ℂ (b i) v‖ ^ 2
        = ∑ i : Fin m, |f (hA.eigenvalues i)| ^ 2 * ‖inner ℂ (b i) v‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      _ ≤ ∑ i : Fin m, C ^ 2 * ‖inner ℂ (b i) v‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          gcongr
          exact hf i
      _ = C ^ 2 * ∑ i : Fin m, ‖inner ℂ (b i) v‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ = C ^ 2 * ‖v‖ ^ 2 := by
          rw [b.sum_sq_norm_inner_right v]
      _ = (C * ‖v‖) ^ 2 := by ring
  have h1 : 0 ≤ ‖(Matrix.toEuclideanLin (cfc f A)) v‖ := norm_nonneg _
  have h2 : 0 ≤ C * ‖v‖ := mul_nonneg hC (norm_nonneg v)
  have hdiff : (‖(Matrix.toEuclideanLin (cfc f A)) v‖ - C * ‖v‖) *
      (‖(Matrix.toEuclideanLin (cfc f A)) v‖ + C * ‖v‖) ≤ 0 := by nlinarith
  by_contra hgt
  have hgt' : C * ‖v‖ < ‖(Matrix.toEuclideanLin (cfc f A)) v‖ := not_le.mp hgt
  have hpos : 0 < (‖(Matrix.toEuclideanLin (cfc f A)) v‖ - C * ‖v‖) *
      (‖(Matrix.toEuclideanLin (cfc f A)) v‖ + C * ‖v‖) :=
    mul_pos (by linarith) (by linarith)
  linarith

lemma abs_eigenvalue_le_opNorm {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian) (i : Fin m) :
    |hA.eigenvalues i| ≤ ‖A‖ := by
  have hbi := hA.mulVec_eigenvectorBasis i
  let v : EuclideanSpace ℂ (Fin m) := hA.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
  have hlin : (Matrix.toEuclideanLin A) v = (hA.eigenvalues i : ℂ) • v := by
    ext j
    exact congr_fun hbi j
  have hle := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin A).toContinuousLinearMap v
  change ‖(Matrix.toEuclideanLin A) v‖ ≤ ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ * ‖v‖ at hle
  rw [hlin, norm_smul, hv_norm, mul_one, Complex.norm_real, Real.norm_eq_abs] at hle
  simpa [Matrix.l2_opNorm_def] using hle

private lemma continuous_aeval_matrix (p : ℝ[X]) :
    Continuous (fun B : Matrix (Fin m) (Fin m) ℂ => Polynomial.aeval B p) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h1 h2 =>
    have : (fun B : Matrix (Fin m) (Fin m) ℂ => Polynomial.aeval B (p₁ + p₂)) =
        fun B => Polynomial.aeval B p₁ + Polynomial.aeval B p₂ := by ext B; simp [map_add]
    rw [this]
    exact h1.add h2
  | monomial k a =>
    have : (fun B : Matrix (Fin m) (Fin m) ℂ => Polynomial.aeval B (Polynomial.monomial k a)) =
        fun B => (a : ℂ) • B ^ k := by
      ext B
      simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
    rw [this]
    exact (continuous_const : Continuous fun _ : Matrix (Fin m) (Fin m) ℂ => (a : ℂ)).smul
      ((continuous_id : Continuous (fun B : Matrix (Fin m) (Fin m) ℂ => B)).pow k)

lemma tendsto_cfc_of_continuous {α : Type*} {l : Filter α}
    {A : α → Matrix (Fin m) (Fin m) ℂ} {A₀ : Matrix (Fin m) (Fin m) ℂ}
    (hA : ∀ x, (A x).IsHermitian) (hA₀ : A₀.IsHermitian)
    (hlim : Tendsto A l (𝓝 A₀)) {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun x => cfc f (A x)) l (𝓝 (cfc f A₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let R : ℝ := ‖A₀‖ + 1
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-R) R f
    hf.continuousOn (ε / 3) (by positivity)
  have hpoly_lim : Tendsto (fun x => Polynomial.aeval (A x) p) l (𝓝 (Polynomial.aeval A₀ p)) :=
    ((continuous_aeval_matrix p).tendsto A₀).comp hlim
  have hnear1 : ∀ᶠ x in l, dist (A x) A₀ < 1 :=
    (Metric.tendsto_nhds.mp hlim) 1 one_pos
  have hnear2 : ∀ᶠ x in l, dist (Polynomial.aeval (A x) p) (Polynomial.aeval A₀ p) < ε / 3 :=
    (Metric.tendsto_nhds.mp hpoly_lim) (ε / 3) (by positivity)
  filter_upwards [hnear1, hnear2] with x hx1 hx2
  have hAx_bound : ‖A x‖ ≤ R := by
    have htri := norm_sub_norm_le (A x) A₀
    rw [dist_eq_norm] at hx1
    linarith
  have hA0_bound : ‖A₀‖ ≤ R := by linarith
  have hdiff_x : ‖cfc f (A x) - Polynomial.aeval (A x) p‖ ≤ ε / 3 := by
    rw [← cfc_poly_eval (hA x) p]
    have hsub : cfc f (A x) - cfc (fun u => p.eval u) (A x) =
        cfc (fun u => f u + (-1 : ℝ) * p.eval u) (A x) := by
      rw [cfc_add (hA x), cfc_smul (hA x)]; simp [sub_eq_add_neg]
    rw [hsub]
    refine opNorm_cfc_le_of_bound (hA x) _ (by positivity) fun i => ?_
    have heig : (hA x).eigenvalues i ∈ Set.Icc (-R) R :=
      abs_le.mp ((abs_eigenvalue_le_opNorm (hA x) i).trans hAx_bound)
    have hlt := hp ((hA x).eigenvalues i) heig
    rw [abs_sub_comm] at hlt
    simpa [sub_eq_add_neg] using hlt.le
  have hdiff_0 : ‖cfc f A₀ - Polynomial.aeval A₀ p‖ ≤ ε / 3 := by
    rw [← cfc_poly_eval hA₀ p]
    have hsub : cfc f A₀ - cfc (fun u => p.eval u) A₀ =
        cfc (fun u => f u + (-1 : ℝ) * p.eval u) A₀ := by
      rw [cfc_add hA₀, cfc_smul hA₀]; simp [sub_eq_add_neg]
    rw [hsub]
    refine opNorm_cfc_le_of_bound hA₀ _ (by positivity) fun i => ?_
    have heig : hA₀.eigenvalues i ∈ Set.Icc (-R) R :=
      abs_le.mp ((abs_eigenvalue_le_opNorm hA₀ i).trans hA0_bound)
    have hlt := hp (hA₀.eigenvalues i) heig
    rw [abs_sub_comm] at hlt
    simpa [sub_eq_add_neg] using hlt.le
  rw [dist_eq_norm] at hx2 ⊢
  have htri1 :
      ‖(cfc f (A x) - Polynomial.aeval (A x) p) +
        (Polynomial.aeval (A x) p - Polynomial.aeval A₀ p) +
        (Polynomial.aeval A₀ p - cfc f A₀)‖ ≤
      ‖(cfc f (A x) - Polynomial.aeval (A x) p) +
        (Polynomial.aeval (A x) p - Polynomial.aeval A₀ p)‖ +
      ‖Polynomial.aeval A₀ p - cfc f A₀‖ := norm_add_le _ _
  have htri2 :
      ‖(cfc f (A x) - Polynomial.aeval (A x) p) +
        (Polynomial.aeval (A x) p - Polynomial.aeval A₀ p)‖ ≤
      ‖cfc f (A x) - Polynomial.aeval (A x) p‖ +
      ‖Polynomial.aeval (A x) p - Polynomial.aeval A₀ p‖ := norm_add_le _ _
  have hrew :
      cfc f (A x) - cfc f A₀ =
        (cfc f (A x) - Polynomial.aeval (A x) p) +
        (Polynomial.aeval (A x) p - Polynomial.aeval A₀ p) +
        (Polynomial.aeval A₀ p - cfc f A₀) := by abel
  rw [hrew]
  have hrev : ‖Polynomial.aeval A₀ p - cfc f A₀‖ = ‖cfc f A₀ - Polynomial.aeval A₀ p‖ :=
    norm_sub_rev _ _
  linarith

lemma continuous_cfc_family {A : ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hA : ∀ t, (A t).IsHermitian) (hA_cont : Continuous A)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun t => cfc f (A t)) :=
  continuous_iff_continuousAt.mpr fun t =>
    tendsto_cfc_of_continuous hA (hA t) (hA_cont.tendsto t) hf

end CFCContinuity

/-! ### Section 3: Pure-Mathlib Hermitian Eckart–Young rank-`2(k + 1)` tail bound -/

section HermitianEckartYoung

variable {m : ℕ}

/-- Elementary 3-line majorization inequality for antitone nonneg weights `w : Fin m → ℝ`:
if `0 ≤ p l ≤ 1` and `∑ l, p l ≥ m - r` (`r < m`), then
`∑ l : Fin m with r ≤ l, w l ≤ ∑ l : Fin m, w l * p l`. -/
private lemma sum_tail_le_sum_mul_of_antitone {r : ℕ} (hr : r < m)
    (w p : Fin m → ℝ) (hw_nonneg : ∀ l, 0 ≤ w l) (hw_anti : Antitone w)
    (hp_nonneg : ∀ l, 0 ≤ p l) (hp_le_one : ∀ l, p l ≤ 1)
    (hp_sum : (m - r : ℝ) ≤ ∑ l : Fin m, p l) :
    ∑ l ∈ Finset.univ.filter (fun l : Fin m => r ≤ l.val), w l ≤
      ∑ l : Fin m, w l * p l := by
  let wr : ℝ := w ⟨r, hr⟩
  have hfilter_eq :
      Finset.univ.filter (fun l : Fin m => ¬l.val < r) =
        Finset.univ.filter (fun l : Fin m => r ≤ l.val) := by
    ext l; simp [not_lt]
  have h1 :
      ∑ l : Fin m, w l * p l -
        ∑ l ∈ Finset.univ.filter (fun l : Fin m => r ≤ l.val), w l =
      ∑ l ∈ Finset.univ.filter (fun l : Fin m => l.val < r), w l * p l -
        ∑ l ∈ Finset.univ.filter (fun l : Fin m => r ≤ l.val), w l * (1 - p l) := by
    have hsplit :
        ∑ l : Fin m, w l * p l =
          ∑ l ∈ Finset.univ.filter (fun l : Fin m => l.val < r), w l * p l +
            ∑ l ∈ Finset.univ.filter (fun l : Fin m => r ≤ l.val), w l * p l := by
      rw [← hfilter_eq]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun l : Fin m => l.val < r) (fun l => w l * p l)).symm
    rw [hsplit]
    have hdiff :
        ∑ l ∈ Finset.univ.filter (fun l : Fin m => r ≤ l.val), w l * p l -
          ∑ l ∈ Finset.univ.filter (fun l : Fin m => r ≤ l.val), w l =
        -(∑ l ∈ Finset.univ.filter (fun l : Fin m => r ≤ l.val), w l * (1 - p l)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => by ring
    linarith
  have hlow :
      ∑ l ∈ Finset.univ.filter (fun l : Fin m => l.val < r), wr * p l ≤
        ∑ l ∈ Finset.univ.filter (fun l : Fin m => l.val < r), w l * p l := by
    refine Finset.sum_le_sum fun l hl => ?_
    have hlr : l ≤ ⟨r, hr⟩ := Fin.le_def.mpr (le_of_lt (Finset.mem_filter.mp hl).2)
    exact mul_le_mul_of_nonneg_right (hw_anti hlr) (hp_nonneg l)
  have hhigh :
      ∑ l ∈ Finset.univ.filter (fun l : Fin m => r ≤ l.val), w l * (1 - p l) ≤
        ∑ l ∈ Finset.univ.filter (fun l : Fin m => r ≤ l.val), wr * (1 - p l) := by
    refine Finset.sum_le_sum fun l hl => ?_
    have hrl : (⟨r, hr⟩ : Fin m) ≤ l := Fin.le_def.mpr (Finset.mem_filter.mp hl).2
    exact mul_le_mul_of_nonneg_right (hw_anti hrl) (sub_nonneg.mpr (hp_le_one l))
  have hcard : (Finset.univ.filter (fun l : Fin m => r ≤ l.val)).card = m - r := by
    have hcompl :
        (Finset.univ.filter (fun l : Fin m => l.val < r)).card +
          (Finset.univ.filter (fun l : Fin m => r ≤ l.val)).card = m := by
      have hsum1 := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun l : Fin m => l.val < r) (f := fun _ => (1 : ℕ))
      rw [hfilter_eq] at hsum1
      simpa using hsum1
    have hlt_card : (Finset.univ.filter (fun l : Fin m => l.val < r)).card = r := by
      have heq : Finset.univ.filter (fun l : Fin m => l.val < r) =
          (Finset.univ : Finset (Fin r)).map
            ⟨Fin.castLE hr.le, Fin.castLE_injective hr.le⟩ := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · intro hl; exact ⟨⟨l.val, hl⟩, rfl⟩
        · rintro ⟨j, rfl⟩; exact j.isLt
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    omega
  have hcomb :
      ∑ l ∈ Finset.univ.filter (fun l : Fin m => l.val < r), wr * p l -
        ∑ l ∈ Finset.univ.filter (fun l : Fin m => r ≤ l.val), wr * (1 - p l) =
      wr * (∑ l : Fin m, p l - (m - r : ℝ)) := by
    have hsplit_p :
        ∑ l : Fin m, p l =
          ∑ l ∈ Finset.univ.filter (fun l : Fin m => l.val < r), p l +
            ∑ l ∈ Finset.univ.filter (fun l : Fin m => r ≤ l.val), p l := by
      rw [← hfilter_eq]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun l : Fin m => l.val < r) p).symm
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_one, hcard, Nat.cast_sub hr.le, hsplit_p]
    ring
  have hwr_nonneg : 0 ≤ wr := hw_nonneg ⟨r, hr⟩
  have hfinal : 0 ≤ wr * (∑ l : Fin m, p l - (m - r : ℝ)) :=
    mul_nonneg hwr_nonneg (sub_nonneg.mpr hp_sum)
  linarith

/-- Pure-Mathlib Hermitian Eckart–Young rank-`2(k + 1)` tail bound:
for any Hermitian `Z : Matrix (Fin m) (Fin m) ℂ`, its decreasing absolute eigenvalues `s : ℕ → ℝ`
(extended by `0` for `l ≥ m`) satisfy:
1. `0 ≤ s l`, `Antitone s`, `∀ l ≥ m, s l = 0`,
2. `∑ j k, ‖Z j k‖² = ∑ l : Fin m, (s l)²`,
3. `∑ l : Fin m, fEntScalar (s l) = Re Tr(cfc fEntScalar Z)`,
4. For every `k : Fin m`, the paired tail `∑_{l > k} (s(2l)² + s(2l+1)²)` is at most
   the Frobenius energy `∑_{l > k} ∑_{min j k' = l} ‖Z j k'‖²` outside the rank-`≤ 2(k+1)` cross. -/
theorem hermitian_eckart_young_rank_2i (Z : Matrix (Fin m) (Fin m) ℂ) (hZ : Z.IsHermitian) :
    ∃ s : ℕ → ℝ,
      (∀ l, 0 ≤ s l) ∧ Antitone s ∧ (∀ l, m ≤ l → s l = 0) ∧
      (∑ j : Fin m, ∑ k : Fin m, ‖Z j k‖ ^ 2 = ∑ l : Fin m, (s l.val) ^ 2) ∧
      (∑ l : Fin m, fEntScalar (s l.val) = Complex.re (cfc fEntScalar Z).trace) ∧
      (∀ k : Fin m,
        ∑ l ∈ Finset.univ.filter (fun l : Fin m => k < l),
          ((s (2 * l.val)) ^ 2 + (s (2 * l.val + 1)) ^ 2) ≤
        ∑ l ∈ Finset.univ.filter (fun l : Fin m => k < l),
          ∑ j : Fin m, ∑ k' : Fin m, if min j k' = l then ‖Z j k'‖ ^ 2 else 0) := by
  let π : Equiv.Perm (Fin m) := Tuple.sort (fun i : Fin m => -|hZ.eigenvalues i|)
  have hπ_anti : Antitone (fun i : Fin m => |hZ.eigenvalues (π i)|) := by
    intro i j hij
    have hmono := Tuple.monotone_sort (fun i : Fin m => -|hZ.eigenvalues i|) hij
    change -|hZ.eigenvalues (π i)| ≤ -|hZ.eigenvalues (π j)| at hmono
    linarith
  let s : ℕ → ℝ := fun l => if h : l < m then |hZ.eigenvalues (π ⟨l, h⟩)| else 0
  have hs_nonneg : ∀ l, 0 ≤ s l := by
    intro l; by_cases h : l < m <;> simp [s, h]
  have hs_zero : ∀ l, m ≤ l → s l = 0 := by
    intro l hl; simp [s, not_lt.mpr hl]
  have hs_anti : Antitone s := by
    intro a b hab
    by_cases hb : b < m
    · have ha : a < m := lt_of_le_of_lt hab hb
      simp only [s, ha, hb, dite_true]
      exact hπ_anti (Fin.le_def.mpr hab)
    · simp only [s, hb, dite_false]
      exact hs_nonneg a
  have hs_sq_sum : ∑ j : Fin m, ∑ k : Fin m, ‖Z j k‖ ^ 2 = ∑ l : Fin m, (s l.val) ^ 2 := by
    rw [← hsNorm_sq_eq_sum, hsNorm_sq_eq_sum_eigenvalues hZ]
    have hreidx : ∑ l : Fin m, (s l.val) ^ 2 = ∑ l : Fin m, (hZ.eigenvalues (π l)) ^ 2 := by
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [s, l.isLt, sq_abs]
    rw [hreidx]
    exact (Equiv.sum_comp π (fun i : Fin m => (hZ.eigenvalues i) ^ 2)).symm
  have hs_ent : ∑ l : Fin m, fEntScalar (s l.val) = Complex.re (cfc fEntScalar Z).trace := by
    rw [cfc_trace_re_eq_sum hZ]
    have hreidx : ∑ l : Fin m, fEntScalar (s l.val) = ∑ l : Fin m, fEntScalar (hZ.eigenvalues (π l)) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [s, l.isLt, fEntScalar, sq_abs]
    rw [hreidx]
    exact Equiv.sum_comp π (fun i : Fin m => fEntScalar (hZ.eigenvalues i))
  refine ⟨s, hs_nonneg, hs_anti, hs_zero, hs_sq_sum, hs_ent, ?_⟩
  intro k
  let r : ℕ := 2 * (k.val + 1)
  by_cases hmr : m ≤ r
  · have hlhs : ∑ l ∈ Finset.univ.filter (fun l : Fin m => k < l),
        ((s (2 * l.val)) ^ 2 + (s (2 * l.val + 1)) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      have hkl : k.val < l.val := Fin.lt_def.mp (Finset.mem_filter.mp hl).2
      have h1 : m ≤ 2 * l.val := by omega
      have h2 : m ≤ 2 * l.val + 1 := by omega
      rw [hs_zero _ h1, hs_zero _ h2]; norm_num
    rw [hlhs]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs <;> positivity
  · have hrm : r < m := not_le.mp hmr
    let A : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => if min i j ≤ k then Z i j else 0
    let M : Matrix (Fin m) (Fin m) ℂ := Z - A
    have hM_norm :
        ∑ i : Fin m, ∑ j : Fin m, ‖M i j‖ ^ 2 =
          ∑ l ∈ Finset.univ.filter (fun l : Fin m => k < l),
            ∑ j : Fin m, ∑ k' : Fin m, if min j k' = l then ‖Z j k'‖ ^ 2 else 0 := by
      have hM_entry : ∀ i j : Fin m, ‖M i j‖ ^ 2 = if k < min i j then ‖Z i j‖ ^ 2 else 0 := by
        intro i j
        have hsub : M i j = Z i j - A i j := rfl
        rw [hsub]
        by_cases hle : min i j ≤ k
        · have hnot : ¬k < min i j := not_lt.mpr hle
          have hor : i ≤ k ∨ j ≤ k := min_le_iff.mp hle
          simp [A, hnot, hor]
        · have hgt : k < min i j := not_le.mp hle
          have hnor : ¬(i ≤ k ∨ j ≤ k) := fun h => hle (min_le_iff.mpr h)
          simp [A, hgt, hnor]
      simp_rw [hM_entry]
      trans ∑ j : Fin m, ∑ k' : Fin m,
          ∑ l ∈ Finset.univ.filter (fun l : Fin m => k < l),
            if min j k' = l then ‖Z j k'‖ ^ 2 else 0
      · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k' _ => ?_
        by_cases hlt : k < min j k'
        · rw [ite_eq_left_iff.mpr (fun h => absurd hlt h)]
          rw [Finset.sum_eq_single (min j k')]
          · simp
          · intro l _ hne; simp [Ne.symm hne]
          · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩) hnot
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hlt)]
          symm
          refine Finset.sum_eq_zero fun l hl => ?_
          have hkl : k < l := (Finset.mem_filter.mp hl).2
          have hne : min j k' ≠ l := fun heq => hlt (heq ▸ hkl)
          simp [hne]
      · rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext k'
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_comm
    let A₁ : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => if i ≤ k then Z i j else 0
    let A₂ : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => if k < i ∧ j ≤ k then Z i j else 0
    have hA_eq : A = A₁ + A₂ := by
      ext i j
      by_cases hi : i ≤ k
      · simp [A, A₁, A₂, hi, not_lt.mpr hi]
      · have hik : k < i := not_le.mp hi
        by_cases hj : j ≤ k
        · simp [A, A₁, A₂, hi, hik, hj]
        · simp [A, A₁, A₂, hi, hik, hj]
    have hcard_le : Fintype.card {i : Fin m // i ≤ k} = k.val + 1 := by
      rw [Fintype.card_subtype]
      have heq : Finset.univ.filter (fun i : Fin m => i ≤ k) =
          (Finset.univ : Finset (Fin (k.val + 1))).map
            ⟨Fin.castLE (Nat.succ_le_of_lt k.isLt), Fin.castLE_injective _⟩ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · intro hi; exact ⟨⟨i.val, Nat.lt_succ_of_le (Fin.le_def.mp hi)⟩, rfl⟩
        · rintro ⟨j, rfl⟩; exact Fin.le_def.mpr (Nat.lt_succ_iff.mp j.isLt)
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    let S_low : Submodule ℂ (EuclideanSpace ℂ (Fin m)) :=
      Submodule.span ℂ (Set.range fun i : {i : Fin m // i ≤ k} => EuclideanSpace.single i.1 (1 : ℂ))
    have hS_low_dim : Module.finrank ℂ S_low ≤ k.val + 1 := by
      calc
        Module.finrank ℂ S_low
          ≤ (Set.range fun i : {i : Fin m // i ≤ k} =>
              EuclideanSpace.single i.1 (1 : ℂ)).toFinset.card :=
            finrank_span_le_card _
        _ = (Finset.univ.image fun i : {i : Fin m // i ≤ k} =>
              EuclideanSpace.single i.1 (1 : ℂ)).card := by rw [Set.toFinset_range]
        _ ≤ (Finset.univ : Finset {i : Fin m // i ≤ k}).card := Finset.card_image_le
        _ = k.val + 1 := by rw [Finset.card_univ, hcard_le]
    have hrange_A1 : LinearMap.range (Matrix.toEuclideanLin A₁) ≤ S_low := by
      rintro _ ⟨v, rfl⟩
      have hdecomp : Matrix.toEuclideanLin A₁ v =
          ∑ i : {i : Fin m // i ≤ k},
            ((Matrix.toEuclideanLin A₁ v).ofLp i.1) • EuclideanSpace.single i.1 (1 : ℂ) := by
        ext j
        simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
        by_cases hj : j ≤ k
        · rw [Finset.sum_eq_single (⟨j, hj⟩ : {i : Fin m // i ≤ k})]
          · simp
          · intro b _ hne
            have hne' : j ≠ b.1 := fun h => hne (Subtype.ext h.symm)
            simp [hne']
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · have hzero : (Matrix.toEuclideanLin A₁ v).ofLp j = 0 := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, A₁, hj]
          rw [hzero]
          symm
          refine Finset.sum_eq_zero fun b _ => ?_
          have hne' : j ≠ b.1 := fun h => hj (h ▸ b.2)
          simp [hne']
      rw [hdecomp]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hrank_A1 : Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin A₁)) ≤ k.val + 1 :=
      (Submodule.finrank_mono hrange_A1).trans hS_low_dim
    have hrange_A2 : LinearMap.range (Matrix.toEuclideanLin A₂) ≤
        Submodule.span ℂ (Set.range fun j : {j : Fin m // j ≤ k} =>
          Matrix.toEuclideanLin A₂ (EuclideanSpace.single j.1 (1 : ℂ))) := by
      rintro _ ⟨v, rfl⟩
      have hdecomp : Matrix.toEuclideanLin A₂ v =
          ∑ j : {j : Fin m // j ≤ k},
            (v.ofLp j.1) • Matrix.toEuclideanLin A₂ (EuclideanSpace.single j.1 (1 : ℂ)) := by
        ext i
        have hcol_eval : ∀ j : Fin m,
            (Matrix.toEuclideanLin A₂ (EuclideanSpace.single j (1 : ℂ))).ofLp i = A₂ i j := by
          intro j
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single]
        simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, hcol_eval]
        change (A₂ *ᵥ v.ofLp) i = ∑ j : {j : Fin m // j ≤ k}, v.ofLp j.1 * A₂ i j.1
        simp only [Matrix.mulVec, dotProduct]
        rw [← Finset.sum_subset (Finset.filter_subset (fun j : Fin m => j ≤ k) Finset.univ)]
        · rw [Finset.sum_subtype (Finset.univ.filter (fun j : Fin m => j ≤ k))
            (p := fun j : Fin m => j ≤ k) (by intro x; simp)]
          refine Finset.sum_congr rfl fun j _ => mul_comm _ _
        · intro j _ hjnot
          have hj : ¬j ≤ k := by simpa using hjnot
          have hA2_0 : A₂ i j = 0 := by simp [A₂, hj]
          rw [hA2_0, zero_mul]
      rw [hdecomp]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hrank_A2 : Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin A₂)) ≤ k.val + 1 := by
      calc
        Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin A₂))
          ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range fun j : {j : Fin m // j ≤ k} =>
              Matrix.toEuclideanLin A₂ (EuclideanSpace.single j.1 (1 : ℂ)))) :=
            Submodule.finrank_mono hrange_A2
        _ ≤ (Set.range fun j : {j : Fin m // j ≤ k} =>
              Matrix.toEuclideanLin A₂ (EuclideanSpace.single j.1 (1 : ℂ))).toFinset.card :=
            finrank_span_le_card _
        _ = (Finset.univ.image fun j : {j : Fin m // j ≤ k} =>
              Matrix.toEuclideanLin A₂ (EuclideanSpace.single j.1 (1 : ℂ))).card := by
            rw [Set.toFinset_range]
        _ ≤ (Finset.univ : Finset {j : Fin m // j ≤ k}).card := Finset.card_image_le
        _ = k.val + 1 := by rw [Finset.card_univ, hcard_le]
    have hrank_A : Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin A)) ≤ r := by
      let R1 : Submodule ℂ (EuclideanSpace ℂ (Fin m)) := LinearMap.range (Matrix.toEuclideanLin A₁)
      let R2 : Submodule ℂ (EuclideanSpace ℂ (Fin m)) := LinearMap.range (Matrix.toEuclideanLin A₂)
      have hle : LinearMap.range (Matrix.toEuclideanLin A) ≤ R1 ⊔ R2 := by
        rintro _ ⟨v, rfl⟩
        rw [hA_eq, map_add, LinearMap.add_apply]
        exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
      have hsup : Module.finrank ℂ (R1 ⊔ R2 : Submodule ℂ (EuclideanSpace ℂ (Fin m))) ≤
          Module.finrank ℂ R1 + Module.finrank ℂ R2 := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq R1 R2
        omega
      have hmono := Submodule.finrank_mono hle
      have hr1 : Module.finrank ℂ R1 ≤ k.val + 1 := hrank_A1
      have hr2 : Module.finrank ℂ R2 ≤ k.val + 1 := hrank_A2
      omega
    let W : Submodule ℂ (EuclideanSpace ℂ (Fin m)) := LinearMap.ker (Matrix.toEuclideanLin A)
    have hker_dim : m - r ≤ Module.finrank ℂ W := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.toEuclideanLin A)
      have htot : Module.finrank ℂ (EuclideanSpace ℂ (Fin m)) = m := by simp
      rw [htot] at hrn
      have hW : LinearMap.ker (Matrix.toEuclideanLin A) = W := rfl
      rw [hW] at hrn
      exact Nat.sub_le_of_le_add (by linarith)
    let bW := stdOrthonormalBasis ℂ W
    let wVec : Fin (Module.finrank ℂ W) → EuclideanSpace ℂ (Fin m) := fun a => (bW a : EuclideanSpace ℂ (Fin m))
    have hwVec_ortho : Orthonormal ℂ wVec := by
      constructor
      · intro a
        exact bW.orthonormal.1 a
      · intro a b hab
        exact bW.orthonormal.2 hab
    have hbessel1 :
        ∑ a : Fin (Module.finrank ℂ W), ‖Matrix.toEuclideanLin M (wVec a)‖ ^ 2 ≤
          ∑ i : Fin m, ∑ j : Fin m, ‖M i j‖ ^ 2 := by
      have hrow : ∀ a : Fin (Module.finrank ℂ W),
          ‖Matrix.toEuclideanLin M (wVec a)‖ ^ 2 =
            ∑ i : Fin m, ‖inner ℂ (WithLp.toLp 2 (fun j => star (M i j))) (wVec a)‖ ^ 2 := by
        intro a
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 2
        change (M *ᵥ (wVec a).ofLp) i =
          inner ℂ (WithLp.toLp 2 (fun j : Fin m => star (M i j))) (wVec a)
        simp only [Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
          Pi.star_apply, star_star]
        refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      simp_rw [hrow]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ => ?_
      have hb := hwVec_ortho.sum_inner_products_le (s := Finset.univ)
        (WithLp.toLp 2 (fun j : Fin m => star (M i j)))
      have hnorm_row :
          ‖WithLp.toLp 2 (fun j : Fin m => star (M i j))‖ ^ 2 = ∑ j : Fin m, ‖M i j‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp
      rw [hnorm_row] at hb
      refine le_trans ?_ hb
      refine Finset.sum_le_sum fun a _ => ?_
      rw [norm_inner_symm]
    let v : Fin m → EuclideanSpace ℂ (Fin m) := fun l => hZ.eigenvectorBasis (π l)
    let p : Fin m → ℝ := fun l =>
      ∑ a : Fin (Module.finrank ℂ W), ‖inner ℂ (wVec a) (v l)‖ ^ 2
    have hZ_expand :
        ∑ a : Fin (Module.finrank ℂ W), ‖Matrix.toEuclideanLin M (wVec a)‖ ^ 2 =
          ∑ l : Fin m, (s l.val) ^ 2 * p l := by
      have ha_eq : ∀ a : Fin (Module.finrank ℂ W),
          ‖Matrix.toEuclideanLin M (wVec a)‖ ^ 2 =
            ∑ l : Fin m, (s l.val) ^ 2 * ‖inner ℂ (wVec a) (v l)‖ ^ 2 := by
        intro a
        have hker_a : Matrix.toEuclideanLin A (wVec a) = 0 := (bW a).property
        have hMa : Matrix.toEuclideanLin M (wVec a) = Matrix.toEuclideanLin Z (wVec a) := by
          simp [M, hker_a]
        rw [hMa]
        have hparseval := (hZ.eigenvectorBasis.sum_sq_norm_inner_right
          (Matrix.toEuclideanLin Z (wVec a))).symm
        rw [hparseval, ← Equiv.sum_comp π]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hself : inner ℂ (v l) (Matrix.toEuclideanLin Z (wVec a)) =
            (hZ.eigenvalues (π l) : ℂ) * inner ℂ (v l) (wVec a) := by
          have hsym : inner ℂ (Matrix.toEuclideanLin Z (v l)) (wVec a) =
              inner ℂ (v l) (Matrix.toEuclideanLin Z (wVec a)) :=
            (Matrix.isSymmetric_toEuclideanLin_iff.mpr hZ) (v l) (wVec a)
          rw [← hsym]
          have heig : Matrix.toEuclideanLin Z (v l) = (hZ.eigenvalues (π l) : ℂ) • v l := by
            ext j; exact congr_fun (hZ.mulVec_eigenvectorBasis (π l)) j
          rw [heig, inner_smul_left, Complex.conj_ofReal]
        rw [show hZ.eigenvectorBasis (π l) = v l from rfl, hself, norm_mul, mul_pow,
          Complex.norm_real, Real.norm_eq_abs, norm_inner_symm]
        simp [s, l.isLt]
      simp_rw [ha_eq, p, Finset.mul_sum]
      exact Finset.sum_comm
    have hp_nonneg : ∀ l, 0 ≤ p l := fun l => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hp_le_one : ∀ l, p l ≤ 1 := by
      intro l
      have hb := hwVec_ortho.sum_inner_products_le (s := Finset.univ) (v l)
      have hv1 : ‖v l‖ = 1 := hZ.eigenvectorBasis.orthonormal.1 (π l)
      simpa [p, hv1] using hb
    have hp_sum : (m - r : ℝ) ≤ ∑ l : Fin m, p l := by
      have htot : ∑ l : Fin m, p l = (Module.finrank ℂ W : ℝ) := by
        simp only [p]
        rw [Finset.sum_comm]
        have ha1 : ∀ a : Fin (Module.finrank ℂ W),
            ∑ l : Fin m, ‖inner ℂ (wVec a) (v l)‖ ^ 2 = 1 := by
          intro a
          have h1 : ∑ l : Fin m, ‖inner ℂ (wVec a) (v l)‖ ^ 2 =
              ∑ l : Fin m, ‖inner ℂ (hZ.eigenvectorBasis (π l)) (wVec a)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [norm_inner_symm]
          rw [h1, Equiv.sum_comp π (fun i : Fin m => ‖inner ℂ (hZ.eigenvectorBasis i) (wVec a)‖ ^ 2),
            hZ.eigenvectorBasis.sum_sq_norm_inner_right (wVec a),
            hwVec_ortho.1 a, one_pow]
        simp [ha1]
      rw [htot]
      have hcast : ((m - r : ℕ) : ℝ) ≤ (Module.finrank ℂ W : ℝ) := Nat.cast_le.mpr hker_dim
      rwa [Nat.cast_sub hrm.le] at hcast
    have hmaj := sum_tail_le_sum_mul_of_antitone hrm (fun l : Fin m => (s l.val) ^ 2) p
      (fun l => sq_nonneg _)
      (fun a b hab => sq_le_sq' (by linarith [hs_nonneg a.val, hs_nonneg b.val]) (hs_anti hab))
      hp_nonneg hp_le_one hp_sum
    have hpair_eq :
        ∑ l ∈ Finset.univ.filter (fun l : Fin m => k < l),
          ((s (2 * l.val)) ^ 2 + (s (2 * l.val + 1)) ^ 2) =
        ∑ l ∈ Finset.univ.filter (fun l : Fin m => r ≤ l.val), (s l.val) ^ 2 := by
      have hrhs_ico :
          ∑ l ∈ Finset.univ.filter (fun l : Fin m => r ≤ l.val), (s l.val) ^ 2 =
            ∑ j ∈ Finset.Ico r (2 * m), (s j) ^ 2 := by
        have h1 :
            ∑ l ∈ Finset.univ.filter (fun l : Fin m => r ≤ l.val), (s l.val) ^ 2 =
              ∑ j ∈ Finset.Ico r m, (s j) ^ 2 := by
          refine Finset.sum_bij (fun l _ => l.val) ?_ ?_ ?_ ?_
          · intro l hl
            exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hl).2, l.isLt⟩
          · intro a _ b _ hab; exact Fin.ext hab
          · intro j hj
            rcases Finset.mem_Ico.mp hj with ⟨hrj, hjm⟩
            exact ⟨⟨j, hjm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrj⟩, rfl⟩
          · intro l _; rfl
        rw [h1]
        refine Finset.sum_subset (Finset.Ico_subset_Ico_right (by omega)) ?_
        intro j hj hjnot
        have hjm : m ≤ j := by
          have := Finset.mem_Ico.mp hj
          by_contra hlt
          exact hjnot (Finset.mem_Ico.mpr ⟨this.1, not_le.mp hlt⟩)
        rw [hs_zero j hjm]; norm_num
      have hlhs_ico :
          ∑ l ∈ Finset.univ.filter (fun l : Fin m => k < l),
            ((s (2 * l.val)) ^ 2 + (s (2 * l.val + 1)) ^ 2) =
          ∑ j ∈ Finset.Ico r (2 * m), (s j) ^ 2 := by
        have hsub :
            ∑ l ∈ Finset.univ.filter (fun l : Fin m => k < l),
              ((s (2 * l.val)) ^ 2 + (s (2 * l.val + 1)) ^ 2) =
            ∑ l ∈ Finset.Ico (k.val + 1) m, ((s (2 * l)) ^ 2 + (s (2 * l + 1)) ^ 2) := by
          refine Finset.sum_bij (fun l _ => l.val) ?_ ?_ ?_ ?_
          · intro l hl
            exact Finset.mem_Ico.mpr ⟨Nat.succ_le_of_lt (Fin.lt_def.mp (Finset.mem_filter.mp hl).2), l.isLt⟩
          · intro a _ b _ hab; exact Fin.ext hab
          · intro l hl
            rcases Finset.mem_Ico.mp hl with ⟨hkl, hlm⟩
            exact ⟨⟨l, hlm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr hkl⟩, rfl⟩
          · intro l _; rfl
        rw [hsub]
        have hsplit_ico : ∀ a b : ℕ, a ≤ b →
            ∑ l ∈ Finset.Ico a b, ((s (2 * l)) ^ 2 + (s (2 * l + 1)) ^ 2) =
              ∑ j ∈ Finset.Ico (2 * a) (2 * b), (s j) ^ 2 := by
          intro a b hab
          induction b with
          | zero =>
            have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
            subst ha0; simp
          | succ b ih =>
            by_cases h : a ≤ b
            · rw [Finset.sum_Ico_succ_top h, ih h]
              have h2 : 2 * (b + 1) = 2 * b + 1 + 1 := by omega
              rw [h2, Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega)]
              ring
            · have hab' : a = b + 1 := by omega
              subst hab'; simp
        exact hsplit_ico (k.val + 1) m (Nat.succ_le_of_lt k.isLt)
      rw [hrhs_ico, hlhs_ico]
    calc
      ∑ l ∈ Finset.univ.filter (fun l : Fin m => k < l),
          ((s (2 * l.val)) ^ 2 + (s (2 * l.val + 1)) ^ 2)
        = ∑ l ∈ Finset.univ.filter (fun l : Fin m => r ≤ l.val), (s l.val) ^ 2 := hpair_eq
      _ ≤ ∑ l : Fin m, (s l.val) ^ 2 * p l := hmaj
      _ = ∑ a : Fin (Module.finrank ℂ W), ‖Matrix.toEuclideanLin M (wVec a)‖ ^ 2 := hZ_expand.symm
      _ ≤ ∑ i : Fin m, ∑ j : Fin m, ‖M i j‖ ^ 2 := hbessel1
      _ = ∑ l ∈ Finset.univ.filter (fun l : Fin m => k < l),
            ∑ j : Fin m, ∑ k' : Fin m, if min j k' = l then ‖Z j k'‖ ^ 2 else 0 := hM_norm

end HermitianEckartYoung

/-! ### Section 4: Finite singular parameters & 1D integration off a finite set -/

section SingularAndCalculus

variable {m : ℕ}

lemma det_eq_prod_eigenvalues {Y : Matrix (Fin m) (Fin m) ℂ} (hY : Y.IsHermitian) :
    Y.det = ∏ i : Fin m, (hY.eigenvalues i : ℂ) := by
  have hspec :
      Y = (hY.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) *
        Matrix.diagonal (fun i => (hY.eigenvalues i : ℂ)) *
        (hY.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hY.spectral_theorem
  have hUhU := unitary_conjTranspose_mul hY.eigenvectorUnitary
  calc
    Y.det = ((hY.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) *
        Matrix.diagonal (fun i => (hY.eigenvalues i : ℂ)) *
        (hY.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)ᴴ).det := by
      conv_lhs => rw [hspec]
    _ = ((hY.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)ᴴ *
          (hY.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)).det *
          (Matrix.diagonal (fun i => (hY.eigenvalues i : ℂ))).det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
      ring
    _ = ∏ i : Fin m, (hY.eigenvalues i : ℂ) := by
      rw [hUhU, Matrix.det_one, one_mul, Matrix.det_diagonal]

lemma eigenvalues_ne_zero_of_det_ne_zero {Y : Matrix (Fin m) (Fin m) ℂ} (hY : Y.IsHermitian)
    (hdet : Y.det ≠ 0) : ∀ i : Fin m, hY.eigenvalues i ≠ 0 := by
  intro i hi
  apply hdet
  rw [det_eq_prod_eigenvalues hY]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma finite_singular_params (X Z₁ : Matrix (Fin m) (Fin m) ℂ) (hdet : X.det ≠ 0) :
    ∃ F : Finset ℝ, ∀ t : ℝ, t ∉ F → (X + (t : ℂ) • Z₁).det ≠ 0 := by
  let P : Matrix (Fin m) (Fin m) ℂ[X] :=
    X.map Polynomial.C + (Polynomial.X : ℂ[X]) • Z₁.map Polynomial.C
  let p : ℂ[X] := P.det
  have heval : ∀ z : ℂ, p.eval z = (X + z • Z₁).det := by
    intro z
    have hmap : P.map (Polynomial.evalRingHom z) = X + z • Z₁ := by
      ext i j
      simp only [P, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
    have hdet_map := RingHom.map_det (Polynomial.evalRingHom z) P
    change p.eval z = (P.map (Polynomial.evalRingHom z)).det at hdet_map
    rw [hdet_map, hmap]
  have hp_ne : p ≠ 0 := by
    intro hp0
    have h0 := heval 0
    rw [hp0, Polynomial.eval_zero, zero_smul, add_zero] at h0
    exact hdet h0.symm
  let F : Finset ℝ := p.roots.toFinset.image Complex.re
  refine ⟨F, fun t ht hdet_t => ?_⟩
  have hroot : (t : ℂ) ∈ p.roots := by
    rw [Polynomial.mem_roots hp_ne, Polynomial.IsRoot, heval (t : ℂ)]
    exact hdet_t
  apply ht
  refine Finset.mem_image.mpr ⟨(t : ℂ), Multiset.mem_toFinset.mpr hroot, ?_⟩
  simp

/-- If `g : ℝ → ℝ` is continuous on `[a, b]` and has nonpositive derivative at every point
of `(a, b) \ F` for a finite set `F`, then `g b ≤ g a`. -/
lemma le_of_hasDerivAt_nonpos_off_finset {g : ℝ → ℝ} (F : Finset ℝ) :
    ∀ {a b : ℝ}, a ≤ b → ContinuousOn g (Set.Icc a b) →
      (∀ t ∈ Set.Ioo a b, t ∉ F → ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt g d t) →
      g b ≤ g a := by
  have hmain : ∀ n : ℕ, ∀ {a b : ℝ}, a ≤ b →
      (F.filter (fun x => a < x ∧ x < b)).card ≤ n →
      ContinuousOn g (Set.Icc a b) →
      (∀ t ∈ Set.Ioo a b, t ∉ F → ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt g d t) →
      g b ≤ g a := by
    intro n
    induction n with
    | zero =>
      intro a b hab hcard hcont hderiv
      have hempty : ∀ t ∈ Set.Ioo a b, t ∉ F := by
        intro t ht htF
        have hmem : t ∈ F.filter (fun x => a < x ∧ x < b) :=
          Finset.mem_filter.mpr ⟨htF, ht.1, ht.2⟩
        have hpos : 0 < (F.filter (fun x => a < x ∧ x < b)).card :=
          Finset.card_pos.mpr ⟨t, hmem⟩
        omega
      have hanti : AntitoneOn g (Set.Icc a b) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont ?_ ?_
        · intro t ht
          rw [interior_Icc] at ht
          obtain ⟨d, _, hd⟩ := hderiv t ht (hempty t ht)
          exact hd.differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          obtain ⟨d, hd0, hd⟩ := hderiv t ht (hempty t ht)
          rw [hd.deriv]
          exact hd0
      exact hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    | succ n ih =>
      intro a b hab hcard hcont hderiv
      by_cases h0 : (F.filter (fun x => a < x ∧ x < b)).card = 0
      · exact ih hab (by omega) hcont hderiv
      · obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
        rcases Finset.mem_filter.mp hx₀ with ⟨hx₀F, hax₀, hx₀b⟩
        have hcard_L : (F.filter (fun x => a < x ∧ x < x₀)).card ≤ n := by
          have hss : F.filter (fun x => a < x ∧ x < x₀) ⊂ F.filter (fun x => a < x ∧ x < b) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun y hy => ?_, fun heq => ?_⟩
            · rcases Finset.mem_filter.mp hy with ⟨hyF, hay, hyx⟩
              exact Finset.mem_filter.mpr ⟨hyF, hay, hyx.trans hx₀b⟩
            · have := heq ▸ hx₀
              exact (lt_irrefl x₀) (Finset.mem_filter.mp this).2.2
          have hlt := Finset.card_lt_card hss
          omega
        have hcard_R : (F.filter (fun x => x₀ < x ∧ x < b)).card ≤ n := by
          have hss : F.filter (fun x => x₀ < x ∧ x < b) ⊂ F.filter (fun x => a < x ∧ x < b) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun y hy => ?_, fun heq => ?_⟩
            · rcases Finset.mem_filter.mp hy with ⟨hyF, hxy, hyb⟩
              exact Finset.mem_filter.mpr ⟨hyF, hax₀.trans hxy, hyb⟩
            · have := heq ▸ hx₀
              exact (lt_irrefl x₀) (Finset.mem_filter.mp this).2.1
          have hlt := Finset.card_lt_card hss
          omega
        have hL : g x₀ ≤ g a := ih hax₀.le hcard_L
          (hcont.mono (Set.Icc_subset_Icc_right hx₀b.le))
          (fun t ht htF => hderiv t ⟨ht.1, ht.2.trans hx₀b⟩ htF)
        have hR : g b ≤ g x₀ := ih hx₀b.le hcard_R
          (hcont.mono (Set.Icc_subset_Icc_left hax₀.le))
          (fun t ht htF => hderiv t ⟨hax₀.trans ht.1, ht.2⟩ htF)
        exact hR.trans hL
  intro a b hab hcont hderiv
  exact hmain _ hab le_rfl hcont hderiv

end SingularAndCalculus

/-! ### Section 5: Main rank-doubling theorem (§6 Lemma 6.1) -/

section RankDoublingMain

variable {m : ℕ}

/-- Pointwise second-derivative bound for `H(t) = Tr f(Y + t Z₁) - ‖Y + t Z₁‖₂² log ‖Y + t Z₁‖₂²`
at an invertible Hermitian `Y` and nonzero Hermitian `Z₁`. -/
private lemma second_deriv_H_le (Y Z₁ : Matrix (Fin m) (Fin m) ℂ)
    (hY : Y.IsHermitian) (hZ : Z₁.IsHermitian)
    (hY_inv : ∀ i : Fin m, hY.eigenvalues i ≠ 0) (hZ0 : hsNorm Z₁ ≠ 0)
    (hDK2 :
      let U : Matrix (Fin m) (Fin m) ℂ := hY.eigenvectorUnitary
      let Zhat := Uᴴ * Z₁ * U
      HasDerivAt
        (fun t : ℝ => Complex.re (hsInner Z₁ (cfc fEntDeriv (Y + (t : ℂ) • Z₁))))
        (∑ j : Fin m, ∑ k : Fin m,
          ‖Zhat j k‖ ^ 2 * fEntDivDiff (hY.eigenvalues j) (hY.eigenvalues k)) 0) :
    let a := (hsNorm Z₁) ^ 2
    let K := Complex.re (cfc fEntScalar Z₁).trace - a * Real.log a + (2 + Real.log 2) * a
    let H' (t : ℝ) : ℝ :=
      Complex.re (hsInner Z₁ (cfc fEntDeriv (Y + (t : ℂ) • Z₁))) -
        2 * Complex.re (hsInner Z₁ (Y + (t : ℂ) • Z₁)) *
          (Real.log ((hsNorm (Y + (t : ℂ) • Z₁)) ^ 2) + 1)
    ∃ d : ℝ, d ≤ 2 * K ∧ HasDerivAt H' d 0 := by
  intro a K H'
  have ha_pos : 0 < a := by
    have : 0 < hsNorm Z₁ := lt_of_le_of_ne (hsNorm_nonneg Z₁) (Ne.symm hZ0)
    positivity
  have hY0 : hsNorm Y ≠ 0 := by
    intro h0
    have hm_pos : 0 < m := by
      by_contra hm0
      have hm : m = 0 := Nat.eq_zero_of_not_pos hm0
      subst hm
      apply hZ0
      rw [hsNorm_eq_zero_iff]
      ext i; exact Fin.elim0 i
    let i0 : Fin m := ⟨0, hm_pos⟩
    have hsum := hsNorm_sq_eq_sum_eigenvalues hY
    rw [h0, zero_pow two_ne_zero] at hsum
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp hsum.symm i0
      (Finset.mem_univ i0)
    exact hY_inv i0 (sq_eq_zero_iff.mp hi0)
  let r0 : ℝ := (hsNorm Y) ^ 2
  have hr0_pos : 0 < r0 := by
    have : 0 < hsNorm Y := lt_of_le_of_ne (hsNorm_nonneg Y) (Ne.symm hY0)
    positivity
  let b : ℝ := Complex.re (hsInner Z₁ Y)
  have hr_eq : ∀ t : ℝ, (hsNorm (Y + (t : ℂ) • Z₁)) ^ 2 = r0 + 2 * b * t + a * t ^ 2 := by
    intro t
    rw [hsNorm_sq_eq_trace_re]
    have hmul :
        (Y + (t : ℂ) • Z₁)ᴴ * (Y + (t : ℂ) • Z₁) =
          Yᴴ * Y + (t : ℂ) • (Yᴴ * Z₁ + Z₁ᴴ * Y) + ((t ^ 2 : ℝ) : ℂ) • (Z₁ᴴ * Z₁) := by
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, smul_add]
      push_cast
      rw [sq]
      abel
    have htr_sym : Complex.re (Yᴴ * Z₁).trace = Complex.re (Z₁ᴴ * Y).trace := by
      have h : (Yᴴ * Z₁)ᴴ = Z₁ᴴ * Y := by simp [Matrix.conjTranspose_mul]
      have hre : Complex.re ((Yᴴ * Z₁)ᴴ).trace = Complex.re (Yᴴ * Z₁).trace := by
        rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
      rw [h] at hre
      exact hre.symm
    rw [hmul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_add, Complex.add_re, Complex.add_re]
    simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.add_re]
    rw [htr_sym]
    have hr0_tr : Complex.re (Yᴴ * Y).trace = r0 := (hsNorm_sq_eq_trace_re Y).symm
    have ha_tr : Complex.re (Z₁ᴴ * Z₁).trace = a := (hsNorm_sq_eq_trace_re Z₁).symm
    rw [hr0_tr, ha_tr]
    simp only [b, hsInner]
    ring
  have hlin_eq : ∀ t : ℝ, Complex.re (hsInner Z₁ (Y + (t : ℂ) • Z₁)) = b + a * t := by
    intro t
    simp only [hsInner, Matrix.mul_add, Matrix.trace_add, Complex.add_re,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, b]
    rw [← hsNorm_sq_eq_trace_re Z₁]
    ring
  have hderiv_r : HasDerivAt (fun t : ℝ => r0 + 2 * b * t + a * t ^ 2) (2 * b) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => r0 + 2 * b * t) (2 * b) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) r0).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul (2 * b))
    have h2 : HasDerivAt (fun t : ℝ => a * t ^ 2) (a * (2 * (0 : ℝ) ^ (2 - 1))) 0 :=
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul a)
    simpa using h1.fun_add h2
  have hderiv_logr :
      HasDerivAt (fun t : ℝ => Real.log (r0 + 2 * b * t + a * t ^ 2) + 1) (2 * b / r0) 0 := by
    have hlog := hderiv_r.log (by simpa using hr0_pos.ne')
    simpa using hlog.add_const (1 : ℝ)
  have hderiv_lin : HasDerivAt (fun t : ℝ => 2 * (b + a * t)) (2 * a) 0 := by
    have h1 := (hasDerivAt_const (0 : ℝ) b).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul a)
    simpa using h1.const_mul 2
  have hderiv_psi' :
      HasDerivAt
        (fun t : ℝ => 2 * Complex.re (hsInner Z₁ (Y + (t : ℂ) • Z₁)) *
          (Real.log ((hsNorm (Y + (t : ℂ) • Z₁)) ^ 2) + 1))
        (2 * a * (Real.log r0 + 1) + (2 * b) * (2 * b / r0)) 0 := by
    have hfn :
        (fun t : ℝ => 2 * Complex.re (hsInner Z₁ (Y + (t : ℂ) • Z₁)) *
          (Real.log ((hsNorm (Y + (t : ℂ) • Z₁)) ^ 2) + 1)) =
        (fun t : ℝ => (2 * (b + a * t)) * (Real.log (r0 + 2 * b * t + a * t ^ 2) + 1)) := by
      ext t; rw [hlin_eq t, hr_eq t]
    rw [hfn]
    simpa using hderiv_lin.fun_mul hderiv_logr
  let U : Matrix (Fin m) (Fin m) ℂ := hY.eigenvectorUnitary
  let Zhat : Matrix (Fin m) (Fin m) ℂ := Uᴴ * Z₁ * U
  let dPhi : ℝ := ∑ j : Fin m, ∑ k : Fin m,
    ‖Zhat j k‖ ^ 2 * fEntDivDiff (hY.eigenvalues j) (hY.eigenvalues k)
  let dPsi : ℝ := -(2 * a * (Real.log r0 + 1) + (2 * b) * (2 * b / r0))
  have hderiv_H' : HasDerivAt H' (dPhi + dPsi) 0 := by
    simpa [H', dPhi, dPsi, sub_eq_add_neg] using hDK2.fun_sub hderiv_psi'
  refine ⟨dPhi + dPsi, ?_, hderiv_H'⟩
  let π : Equiv.Perm (Fin m) := Tuple.sort (fun i : Fin m => -|hY.eigenvalues i|)
  have hπ_anti : Antitone (fun i : Fin m => |hY.eigenvalues (π i)|) := by
    intro i j hij
    have hmono := Tuple.monotone_sort (fun i : Fin m => -|hY.eigenvalues i|) hij
    change -|hY.eigenvalues (π i)| ≤ -|hY.eigenvalues (π j)| at hmono
    linarith
  let Pmat : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => if i = π j then 1 else 0
  have hP_unit : Pmat ∈ Matrix.unitaryGroup (Fin m) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    simp only [Matrix.mul_apply, Pmat, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (π i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : π i ≠ π j := fun h => hij (π.injective h)
        simp [hij, hne]
    · intro k _ hki
      simp [hki]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  let V : Matrix.unitaryGroup (Fin m) ℂ := hY.eigenvectorUnitary * ⟨Pmat, hP_unit⟩
  let Ztilde : Matrix (Fin m) (Fin m) ℂ :=
    (V : Matrix (Fin m) (Fin m) ℂ)ᴴ * Z₁ * (V : Matrix (Fin m) (Fin m) ℂ)
  have hZtilde_entry : ∀ i j : Fin m, Ztilde i j = Zhat (π i) (π j) := by
    intro i j
    have hV : (V : Matrix (Fin m) (Fin m) ℂ) = U * Pmat := rfl
    have hZ_eq : Ztilde = Pmatᴴ * Zhat * Pmat := by
      simp [Ztilde, Zhat, hV, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hZ_eq]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Pmat, Matrix.of_apply]
    rw [Finset.sum_eq_single (π j)]
    · rw [Finset.sum_eq_single (π i)]
      · simp
      · intro k _ hki; simp [hki]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · intro k _ hkj; simp [hkj]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hZtilde_herm : Ztilde.IsHermitian := by
    show Ztildeᴴ = Ztilde
    simp [Ztilde, Matrix.conjTranspose_mul, hZ.eq, Matrix.mul_assoc]
  have hZtilde_norm : ∑ i : Fin m, ∑ j : Fin m, ‖Ztilde i j‖ ^ 2 = a := by
    rw [← hsNorm_sq_eq_sum, hsNorm_conj_unitary V Z₁]
  have hZtilde_ent : Complex.re (cfc fEntScalar Ztilde).trace = Complex.re (cfc fEntScalar Z₁).trace := by
    rw [cfc_trace_conj_unitary hZ V fEntScalar]
  let y : Fin m → ℝ := fun i => hY.eigenvalues (π i)
  have hy_ne : ∀ i : Fin m, y i ≠ 0 := fun i => hY_inv (π i)
  have hy_sq_pos : ∀ i : Fin m, 0 < (y i) ^ 2 := fun i => sq_pos_of_ne_zero (hy_ne i)
  have hy_sq_anti : Antitone (fun i : Fin m => (y i) ^ 2) := fun i j hij => by
    change (y j) ^ 2 ≤ (y i) ^ 2
    rw [← sq_abs (y i), ← sq_abs (y j)]
    exact sq_le_sq' (by linarith [abs_nonneg (y i), abs_nonneg (y j)]) (hπ_anti hij)
  have hdPhi_reidx :
      dPhi = ∑ j : Fin m, ∑ k : Fin m, ‖Ztilde j k‖ ^ 2 * fEntDivDiff (y j) (y k) := by
    unfold dPhi
    rw [← Equiv.sum_comp π]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Equiv.sum_comp π]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hZtilde_entry j k]
  have hdiv_le : ∀ j k : Fin m,
      fEntDivDiff (y j) (y k) ≤ 2 * Real.log ((y (min j k)) ^ 2) + 6 := by
    intro j k
    have hmax_eq : max ((y j) ^ 2) ((y k) ^ 2) = (y (min j k)) ^ 2 := by
      rcases le_total j k with hjk | hkj
      · rw [min_eq_left hjk, max_eq_left (hy_sq_anti hjk)]
      · rw [min_eq_right hkj, max_eq_right (hy_sq_anti hkj)]
    rw [← hmax_eq]
    by_cases hjk : y j = y k
    · unfold fEntDivDiff
      rw [ite_eq_left_iff.mpr (fun h => absurd hjk h),
        ite_eq_right_iff.mpr (fun h => absurd h (hy_ne j)), hjk, max_self]
    · unfold fEntDivDiff
      rw [ite_eq_right_iff.mpr (fun h => absurd h hjk)]
      exact entropyDensityDeriv_divided_diff_le hjk
  let u : Fin m → ℝ := fun l =>
    ∑ j : Fin m, ∑ k : Fin m, if min j k = l then ‖Ztilde j k‖ ^ 2 else 0
  have hu_sum : ∑ l : Fin m, u l = a := by
    rw [← hZtilde_norm]
    simp only [u]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext j
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp
  have hdPhi_le : dPhi ≤ 6 * a + 2 * ∑ l : Fin m, u l * Real.log ((y l) ^ 2) := by
    rw [hdPhi_reidx]
    have hsum_regroup :
        ∑ j : Fin m, ∑ k : Fin m, ‖Ztilde j k‖ ^ 2 * Real.log ((y (min j k)) ^ 2) =
          ∑ l : Fin m, u l * Real.log ((y l) ^ 2) := by
      simp only [u, Finset.sum_mul]
      symm
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext j
        rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      simp only [ite_mul, zero_mul]
      rw [Finset.sum_eq_single (min j k)]
      · simp
      · intro l _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    calc
      ∑ j : Fin m, ∑ k : Fin m, ‖Ztilde j k‖ ^ 2 * fEntDivDiff (y j) (y k)
        ≤ ∑ j : Fin m, ∑ k : Fin m, ‖Ztilde j k‖ ^ 2 * (2 * Real.log ((y (min j k)) ^ 2) + 6) := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
          exact mul_le_mul_of_nonneg_left (hdiv_le j k) (sq_nonneg _)
      _ = 6 * (∑ j : Fin m, ∑ k : Fin m, ‖Ztilde j k‖ ^ 2) +
            2 * ∑ j : Fin m, ∑ k : Fin m, ‖Ztilde j k‖ ^ 2 * Real.log ((y (min j k)) ^ 2) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          have h1 :
              ∑ j : Fin m, ∑ k : Fin m, ‖Ztilde j k‖ ^ 2 * (2 * Real.log ((y (min j k)) ^ 2)) =
              ∑ j : Fin m, ∑ k : Fin m, 2 * (‖Ztilde j k‖ ^ 2 * Real.log ((y (min j k)) ^ 2)) :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
          have h2 :
              ∑ j : Fin m, ∑ k : Fin m, ‖Ztilde j k‖ ^ 2 * 6 =
              ∑ j : Fin m, ∑ k : Fin m, 6 * ‖Ztilde j k‖ ^ 2 :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
          rw [h1, h2, add_comm]
      _ = 6 * a + 2 * ∑ l : Fin m, u l * Real.log ((y l) ^ 2) := by
          rw [hZtilde_norm, hsum_regroup]
  let pY : Fin m → ℝ := fun l => (y l) ^ 2 / r0
  have hpY_pos : ∀ l : Fin m, 0 < pY l := fun l => div_pos (hy_sq_pos l) hr0_pos
  have hpY_sum : ∑ l : Fin m, pY l = 1 := by
    simp only [pY, ← Finset.sum_div]
    have hsum_y : ∑ l : Fin m, (y l) ^ 2 = r0 := by
      simp only [y, r0, hsNorm_sq_eq_sum_eigenvalues hY]
      exact Equiv.sum_comp π (fun i : Fin m => (hY.eigenvalues i) ^ 2)
    rw [hsum_y, div_self hr0_pos.ne']
  have hdPhi_plus_dPsi : dPhi + dPsi ≤ 4 * a + 2 * ∑ l : Fin m, u l * Real.log (pY l) := by
    have hlog_pY : ∑ l : Fin m, u l * Real.log (pY l) =
        ∑ l : Fin m, u l * Real.log ((y l) ^ 2) - a * Real.log r0 := by
      have h1 : ∀ l : Fin m, u l * Real.log (pY l) =
          u l * Real.log ((y l) ^ 2) - u l * Real.log r0 := by
        intro l
        simp only [pY]
        rw [Real.log_div (hy_sq_pos l).ne' hr0_pos.ne']
        ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hu_sum]
    have hquad_nonneg : 0 ≤ (2 * b) * (2 * b / r0) := by
      have : (2 * b) * (2 * b / r0) = (2 * b) ^ 2 / r0 := by ring
      rw [this]; positivity
    have hdPsi_le : dPsi ≤ -2 * a * Real.log r0 - 2 * a := by
      unfold dPsi; linarith
    linarith
  obtain ⟨s, hs_nonneg, hs_anti, hs_zero, hs_sq_sum, hs_ent, hs_tail⟩ :=
    hermitian_eckart_young_rank_2i Ztilde hZtilde_herm
  let v : Fin m → ℝ := fun l => (s (2 * l.val)) ^ 2 + (s (2 * l.val + 1)) ^ 2
  have hv_nonneg : ∀ l : Fin m, 0 ≤ v l := fun l => by positivity
  have ha_2m : a = ∑ j : Fin (2 * m), (s j.val) ^ 2 := by
    rw [← hZtilde_norm, hs_sq_sum]
    have hsplit :
        ∑ j : Fin (2 * m), (s j.val) ^ 2 = ∑ l : Fin m, (s l.val) ^ 2 := by
      have h1 : ∑ j : Fin (2 * m), (s j.val) ^ 2 = ∑ j ∈ Finset.range (2 * m), (s j) ^ 2 :=
        Fin.sum_univ_eq_sum_range (fun j => (s j) ^ 2) (2 * m)
      have h2 : ∑ l : Fin m, (s l.val) ^ 2 = ∑ l ∈ Finset.range m, (s l) ^ 2 :=
        Fin.sum_univ_eq_sum_range (fun j => (s j) ^ 2) m
      rw [h1, h2]
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
      intro j hj hjnot
      have hjm : m ≤ j := not_lt.mp (by simpa using hjnot)
      rw [hs_zero j hjm]; norm_num
    exact hsplit.symm
  have hv_sum : ∑ l : Fin m, v l = a := by
    rw [ha_2m]
    have h1 : ∑ l : Fin m, v l = ∑ l ∈ Finset.range m, ((s (2 * l)) ^ 2 + (s (2 * l + 1)) ^ 2) :=
      Fin.sum_univ_eq_sum_range (fun l => (s (2 * l)) ^ 2 + (s (2 * l + 1)) ^ 2) m
    have h2 : ∑ j : Fin (2 * m), (s j.val) ^ 2 = ∑ j ∈ Finset.range (2 * m), (s j) ^ 2 :=
      Fin.sum_univ_eq_sum_range (fun j => (s j) ^ 2) (2 * m)
    rw [h1, h2]
    have hpair_range : ∀ n : ℕ,
        ∑ l ∈ Finset.range n, ((s (2 * l)) ^ 2 + (s (2 * l + 1)) ^ 2) =
          ∑ j ∈ Finset.range (2 * n), (s j) ^ 2 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        have h2n : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
        rw [h2n, Finset.sum_range_succ, Finset.sum_range_succ]
        ring
    exact hpair_range m
  have hlog_pY_anti : Antitone (fun l : Fin m => Real.log (pY l)) := by
    intro i j hij
    exact Real.log_le_log (hpY_pos j) (div_le_div_of_nonneg_right (hy_sq_anti hij) hr0_pos.le)
  have hstep1 : ∑ l : Fin m, u l * Real.log (pY l) ≤ ∑ l : Fin m, v l * Real.log (pY l) :=
    abel_summation_antitone u v (fun l => Real.log (pY l)) hlog_pY_anti
      (hu_sum.trans hv_sum.symm) hs_tail
  have hstep2 : ∑ l : Fin m, v l * Real.log (pY l) ≤ ∑ l : Fin m, v l * Real.log (v l / a) :=
    classical_kl_nonneg v pY a hv_nonneg hpY_pos hv_sum ha_pos hpY_sum
  have hstep3 :
      ∑ l : Fin m, v l * Real.log (v l / a) ≤
        ∑ j : Fin (2 * m), (s j.val) ^ 2 * Real.log ((s j.val) ^ 2 / a) + a * Real.log 2 :=
    pair_grouping_log2_bound s a ha_2m ha_pos
  have h2m_ent :
      ∑ j : Fin (2 * m), (s j.val) ^ 2 * Real.log ((s j.val) ^ 2 / a) =
        Complex.re (cfc fEntScalar Z₁).trace - a * Real.log a := by
    have htrim :
        ∑ j : Fin (2 * m), (s j.val) ^ 2 * Real.log ((s j.val) ^ 2 / a) =
          ∑ l : Fin m, (s l.val) ^ 2 * Real.log ((s l.val) ^ 2 / a) := by
      have h1 := Fin.sum_univ_eq_sum_range (fun j => (s j) ^ 2 * Real.log ((s j) ^ 2 / a)) (2 * m)
      have h2 := Fin.sum_univ_eq_sum_range (fun j => (s j) ^ 2 * Real.log ((s j) ^ 2 / a)) m
      rw [h1, h2]
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
      intro j hj hjnot
      have hjm : m ≤ j := not_lt.mp (by simpa using hjnot)
      rw [hs_zero j hjm]; simp
    rw [htrim, ← hZtilde_ent, ← hs_ent]
    have hsplit : ∀ l : Fin m,
        (s l.val) ^ 2 * Real.log ((s l.val) ^ 2 / a) =
          fEntScalar (s l.val) - (s l.val) ^ 2 * Real.log a := by
      intro l
      by_cases hsl : s l.val = 0
      · simp [hsl, fEntScalar]
      · have hs2 : 0 < (s l.val) ^ 2 := by positivity
        rw [Real.log_div hs2.ne' ha_pos.ne']
        unfold fEntScalar
        ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hs_sq_sum, hZtilde_norm]
  unfold K
  linarith

/-- Helper: `u ↦ u * log(a * u^2)` tends to `0` as `u → 0` for any `a > 0`. -/
private lemma tendsto_mul_log_mul_sq_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun u : ℝ => u * Real.log (a * u ^ 2)) (𝓝 0) (𝓝 0) := by
  have hcont : Continuous (fun u : ℝ => u * Real.log (a * u ^ 2)) := by
    have heq : (fun u : ℝ => u * Real.log (a * u ^ 2)) =
        fun u => u * Real.log a + 2 * (u * Real.log u) := by
      ext u
      by_cases hu : u = 0
      · simp [hu]
      · have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu
        rw [Real.log_mul ha.ne' hu2.ne', Real.log_pow]
        push_cast; ring
    rw [heq]
    exact (continuous_id.mul continuous_const).add (continuous_const.mul Real.continuous_mul_log)
  simpa using hcont.tendsto 0

/-- Helper: shifting a derivative at `0` to any base point `t`. -/
private lemma hasDerivAt_comp_sub_const {f : ℝ → ℝ} {d t : ℝ}
    (hf : HasDerivAt f d 0) : HasDerivAt (fun s : ℝ => f (s - t)) d t := by
  have hsub : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
  have hf' : HasDerivAt f d ((fun s : ℝ => s - t) t) := by simpa using hf
  have hcomp : HasDerivAt (f ∘ fun s : ℝ => s - t) (d * 1) t := HasDerivAt.comp t hf' hsub
  simpa [Function.comp_def] using hcomp

/-- Rank-doubling inequality for invertible Hermitian `X` and nonzero Hermitian `Z₁`. -/
private lemma rank_doubling_invertible (σ X Z₁ : Matrix (Fin m) (Fin m) ℂ)
    (hX : X.IsHermitian) (hZ : Z₁.IsHermitian)
    (hX_det : X.det ≠ 0) (hZ0 : hsNorm Z₁ ≠ 0)
    (hDK1 : ∀ (Y Z : Matrix (Fin m) (Fin m) ℂ), Y.IsHermitian → Z.IsHermitian →
      HasDerivAt (fun t : ℝ => Complex.re (cfc fEntScalar (Y + (t : ℂ) • Z)).trace)
        (Complex.re (hsInner Z (cfc fEntDeriv Y))) 0)
    (hDK2 : ∀ (Y Z : Matrix (Fin m) (Fin m) ℂ) (hY : Y.IsHermitian), Z.IsHermitian →
      (∀ i : Fin m, hY.eigenvalues i ≠ 0) →
      let U : Matrix (Fin m) (Fin m) ℂ := hY.eigenvectorUnitary
      let Zhat := Uᴴ * Z * U
      HasDerivAt
        (fun t : ℝ => Complex.re (hsInner Z (cfc fEntDeriv (Y + (t : ℂ) • Z))))
        (∑ j : Fin m, ∑ k : Fin m,
          ‖Zhat j k‖ ^ 2 * fEntDivDiff (hY.eigenvalues j) (hY.eigenvalues k)) 0) :
    let dF := if hsNorm X = 0 then 0 else
      let Xhat := ((hsNorm X)⁻¹ : ℂ) • X
      let G := matLog (Xhat * Xhat) * Xhat +
        ((1 / 2 : ℂ)) • ((-matLog σ) * Xhat + Xhat * (-matLog σ))
      2 * hsNorm X * Complex.re (hsInner Z₁ G)
    homEnt σ (X + Z₁) ≤
      homEnt σ X + dF + homEnt σ Z₁ + (2 + Real.log 2) * (hsNorm Z₁) ^ 2 := by
  intro dF
  have hX0 : hsNorm X ≠ 0 := by
    intro h0
    have hXeq : X = 0 := (hsNorm_eq_zero_iff X).mp h0
    have hm_pos : 0 < m := by
      by_contra hm0
      have hm : m = 0 := Nat.eq_zero_of_not_pos hm0
      subst hm
      apply hZ0
      rw [hsNorm_eq_zero_iff]
      ext i; exact Fin.elim0 i
    subst hXeq
    have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm_pos
    exact hX_det Matrix.det_zero
  let Y : ℝ → Matrix (Fin m) (Fin m) ℂ := fun t => X + (t : ℂ) • Z₁
  have hY_herm : ∀ t : ℝ, (Y t).IsHermitian := fun t => by
    show (X + (t : ℂ) • Z₁)ᴴ = X + (t : ℂ) • Z₁
    simp [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hX.eq, hZ.eq]
  have hY_cont : Continuous Y :=
    continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  let H : ℝ → ℝ := fun t =>
    Complex.re (cfc fEntScalar (Y t)).trace - (hsNorm (Y t)) ^ 2 * Real.log ((hsNorm (Y t)) ^ 2)
  let H' : ℝ → ℝ := fun t =>
    Complex.re (hsInner Z₁ (cfc fEntDeriv (Y t))) -
      2 * Complex.re (hsInner Z₁ (Y t)) * (Real.log ((hsNorm (Y t)) ^ 2) + 1)
  let a : ℝ := (hsNorm Z₁) ^ 2
  have ha_pos : 0 < a := by
    have : 0 < hsNorm Z₁ := lt_of_le_of_ne (hsNorm_nonneg Z₁) (Ne.symm hZ0)
    positivity
  let K : ℝ := Complex.re (cfc fEntScalar Z₁).trace - a * Real.log a + (2 + Real.log 2) * a
  have hHasDeriv_H : ∀ t : ℝ, HasDerivAt H (H' t) t := by
    intro t
    have hshift : ∀ s : ℝ, Y (t + s) = Y t + (s : ℂ) • Z₁ := by
      intro s; simp only [Y, Complex.ofReal_add, add_smul, add_assoc]
    have hPhi_d : HasDerivAt (fun s : ℝ => Complex.re (cfc fEntScalar (Y s)).trace)
        (Complex.re (hsInner Z₁ (cfc fEntDeriv (Y t)))) t := by
      have hcomp := hasDerivAt_comp_sub_const (t := t) (hDK1 (Y t) Z₁ (hY_herm t) hZ)
      have hfn : (fun s : ℝ => Complex.re (cfc fEntScalar (Y t + ((s - t : ℝ) : ℂ) • Z₁)).trace) =
          (fun s : ℝ => Complex.re (cfc fEntScalar (Y s)).trace) := by
        ext s
        have : Y t + ((s - t : ℝ) : ℂ) • Z₁ = Y s := by
          rw [← hshift (s - t), add_sub_cancel]
        rw [this]
      rwa [hfn] at hcomp
    let r : ℝ → ℝ := fun s => (hsNorm (Y s)) ^ 2
    let b_t : ℝ := Complex.re (hsInner Z₁ (Y t))
    have hr_expand : ∀ s : ℝ, r s = r t + 2 * b_t * (s - t) + a * (s - t) ^ 2 := by
      intro s
      have hYs : Y s = Y t + ((s - t : ℝ) : ℂ) • Z₁ := by
        rw [← hshift (s - t), add_sub_cancel]
      simp only [r]
      rw [hYs, hsNorm_sq_eq_trace_re]
      have hmul :
          (Y t + ((s - t : ℝ) : ℂ) • Z₁)ᴴ * (Y t + ((s - t : ℝ) : ℂ) • Z₁) =
            (Y t)ᴴ * Y t + ((s - t : ℝ) : ℂ) • ((Y t)ᴴ * Z₁ + Z₁ᴴ * Y t) +
              (((s - t) ^ 2 : ℝ) : ℂ) • (Z₁ᴴ * Z₁) := by
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
          Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, smul_add]
        push_cast; rw [sq]; abel
      have htr_sym : Complex.re ((Y t)ᴴ * Z₁).trace = Complex.re (Z₁ᴴ * Y t).trace := by
        have h : ((Y t)ᴴ * Z₁)ᴴ = Z₁ᴴ * Y t := by simp [Matrix.conjTranspose_mul]
        have hre : Complex.re (((Y t)ᴴ * Z₁)ᴴ).trace = Complex.re ((Y t)ᴴ * Z₁).trace := by
          rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
        rw [h] at hre; exact hre.symm
      rw [hmul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_add, Complex.add_re, Complex.add_re]
      simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.add_re]
      rw [htr_sym, ← hsNorm_sq_eq_trace_re (Y t), ← hsNorm_sq_eq_trace_re Z₁]
      simp only [b_t, hsInner, a]
      ring
    have hr_deriv : HasDerivAt r (2 * b_t) t := by
      have hfn : r = fun s => r t + 2 * b_t * (s - t) + a * (s - t) ^ 2 := funext hr_expand
      rw [hfn]
      have hsub := (hasDerivAt_id t).sub_const t
      have h1 := (hasDerivAt_const t (r t)).fun_add (hsub.const_mul (2 * b_t))
      have h2 := (hsub.pow 2).const_mul a
      simpa using h1.fun_add h2
    have hPsi_d : HasDerivAt (fun s : ℝ => r s * Real.log (r s))
        (2 * b_t * (Real.log (r t) + 1)) t := by
      by_cases hrt : r t = 0
      · have hYt0 : Y t = 0 := (hsNorm_eq_zero_iff (Y t)).mp (sq_eq_zero_iff.mp hrt)
        have hbt0 : b_t = 0 := by simp [b_t, hYt0, hsInner]
        rw [hbt0, mul_zero, zero_mul]
        have hr_simple : ∀ s : ℝ, r s = a * (s - t) ^ 2 := by
          intro s; rw [hr_expand s, hrt, hbt0]; ring
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have hfn : (fun s : ℝ => s⁻¹ • (r (t + s) * Real.log (r (t + s)) - r t * Real.log (r t))) =
            fun s : ℝ => a * (s * Real.log (a * s ^ 2)) := by
          ext s
          rw [hr_simple (t + s), hrt, add_sub_cancel_left]
          simp only [zero_mul, sub_zero, smul_eq_mul]
          by_cases hs : s = 0
          · simp [hs]
          · field_simp [hs]
        rw [hfn]
        have hlim : Tendsto (fun s : ℝ => a * (s * Real.log (a * s ^ 2))) (𝓝[≠] 0) (𝓝 (a * 0)) :=
          ((tendsto_mul_log_mul_sq_zero ha_pos).const_mul a).mono_left nhdsWithin_le_nhds
        simpa using hlim
      · have hlog_d := hr_deriv.log hrt
        have hprod := hr_deriv.fun_mul hlog_d
        have hval : 2 * b_t * Real.log (r t) + r t * (2 * b_t / r t) =
            2 * b_t * (Real.log (r t) + 1) := by
          field_simp [hrt]
        rwa [hval] at hprod
    exact hPhi_d.fun_sub hPsi_d
  have hH'_cont : Continuous H' := by
    have h1 : Continuous (fun t : ℝ => Complex.re (hsInner Z₁ (cfc fEntDeriv (Y t)))) := by
      have hcfc_cont : Continuous (fun t : ℝ => cfc fEntDeriv (Y t)) :=
        continuous_cfc_family hY_herm hY_cont continuous_entropyDensityDeriv
      have hmul : Continuous (fun t : ℝ => Z₁ᴴ * cfc fEntDeriv (Y t)) :=
        continuous_const.mul hcfc_cont
      exact Complex.continuous_re.comp
        ((Matrix.traceLinearMap (Fin m) ℂ ℂ).continuous_of_finiteDimensional.comp hmul)
    have h2 : Continuous (fun t : ℝ => 2 * Complex.re (hsInner Z₁ (Y t)) *
        (Real.log ((hsNorm (Y t)) ^ 2) + 1)) := by
      rw [continuous_iff_continuousAt]
      intro t₀
      by_cases hr0 : (hsNorm (Y t₀)) ^ 2 = 0
      · have hYt0 : Y t₀ = 0 := (hsNorm_eq_zero_iff (Y t₀)).mp (sq_eq_zero_iff.mp hr0)
        have hval0 : 2 * Complex.re (hsInner Z₁ (Y t₀)) *
            (Real.log ((hsNorm (Y t₀)) ^ 2) + 1) = 0 := by simp [hYt0, hsInner]
        rw [ContinuousAt, hval0]
        have hYs : ∀ t : ℝ, Y t = ((t - t₀ : ℝ) : ℂ) • Z₁ := by
          intro t
          have : Y t = Y t₀ + ((t - t₀ : ℝ) : ℂ) • Z₁ := by
            simp only [Y, Complex.ofReal_sub, sub_smul]; abel
          rw [this, hYt0, zero_add]
        have hfn : (fun t : ℝ => 2 * Complex.re (hsInner Z₁ (Y t)) *
            (Real.log ((hsNorm (Y t)) ^ 2) + 1)) =
            fun t => 2 * a * ((t - t₀) * Real.log (a * (t - t₀) ^ 2) + (t - t₀)) := by
          ext t
          rw [hYs t]
          have hre : Complex.re (hsInner Z₁ (((t - t₀ : ℝ) : ℂ) • Z₁)) = (t - t₀) * a := by
            simp only [hsInner, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, a]
            rw [hsNorm_sq_eq_trace_re Z₁]
          have hsq : (hsNorm (((t - t₀ : ℝ) : ℂ) • Z₁)) ^ 2 = a * (t - t₀) ^ 2 := by
            rw [hsNorm_sq_eq_trace_re]
            have hmul_s :
                (((t - t₀ : ℝ) : ℂ) • Z₁)ᴴ * (((t - t₀ : ℝ) : ℂ) • Z₁) =
                  (((t - t₀) ^ 2 : ℝ) : ℂ) • (Z₁ᴴ * Z₁) := by
              simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
                Matrix.smul_mul, Matrix.mul_smul, smul_smul]
              push_cast; rw [sq]
            rw [hmul_s, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero]
            simp only [a, hsNorm_sq_eq_trace_re]
            ring
          rw [hre, hsq]
          ring
        rw [hfn]
        have hsub : Tendsto (fun t : ℝ => t - t₀) (𝓝 t₀) (𝓝 0) := by
          have hc : Continuous (fun t : ℝ => t - t₀) := continuous_id.sub continuous_const
          simpa using hc.tendsto t₀
        have hlim := (((tendsto_mul_log_mul_sq_zero ha_pos).comp hsub).add hsub).const_mul (2 * a)
        simpa using hlim
      · have hr_cont : Continuous (fun t : ℝ => (hsNorm (Y t)) ^ 2) := by
          simp_rw [hsNorm_sq_eq_trace_re]
          exact Complex.continuous_re.comp
            ((Matrix.traceLinearMap (Fin m) ℂ ℂ).continuous_of_finiteDimensional.comp
              ((continuous_star.comp hY_cont).mul hY_cont))
        have hlin_cont : Continuous (fun t : ℝ => 2 * Complex.re (hsInner Z₁ (Y t))) :=
          continuous_const.mul (Complex.continuous_re.comp
            ((Matrix.traceLinearMap (Fin m) ℂ ℂ).continuous_of_finiteDimensional.comp
              (continuous_const.mul hY_cont)))
        exact hlin_cont.continuousAt.mul
          ((hr_cont.continuousAt.log hr0).add continuousAt_const)
    exact h1.sub h2
  obtain ⟨F, hF⟩ := finite_singular_params X Z₁ hX_det
  have hphi'_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, H' t - 2 * K * t ≤ H' 0 := by
    intro t ht
    have h0_eq : H' 0 - 2 * K * 0 = H' 0 := by ring
    rw [← h0_eq]
    refine le_of_hasDerivAt_nonpos_off_finset F ht.1
      ((hH'_cont.sub (continuous_const.mul continuous_id)).continuousOn) ?_
    intro s hs hsF
    have hYs_inv : ∀ i : Fin m, (hY_herm s).eigenvalues i ≠ 0 :=
      eigenvalues_ne_zero_of_det_ne_zero (hY_herm s) (hF s hsF)
    obtain ⟨d, hd_le, hd_has⟩ := second_deriv_H_le (Y s) Z₁ (hY_herm s) hZ hYs_inv hZ0
      (hDK2 (Y s) Z₁ (hY_herm s) hZ hYs_inv)
    have hshift : ∀ u : ℝ, Y s + ((u - s : ℝ) : ℂ) • Z₁ = Y u := by
      intro u; simp only [Y, Complex.ofReal_sub, sub_smul]; abel
    have hH'_d : HasDerivAt H' d s := by
      have hcomp := hasDerivAt_comp_sub_const (t := s) hd_has
      have hfn :
          (fun u : ℝ =>
            Complex.re (hsInner Z₁ (cfc fEntDeriv (Y s + ((u - s : ℝ) : ℂ) • Z₁))) -
              2 * Complex.re (hsInner Z₁ (Y s + ((u - s : ℝ) : ℂ) • Z₁)) *
                (Real.log ((hsNorm (Y s + ((u - s : ℝ) : ℂ) • Z₁)) ^ 2) + 1)) = H' := by
        ext u; simp only [H', hshift u]
      rwa [hfn] at hcomp
    have hlin_d : HasDerivAt (fun u : ℝ => 2 * K * u) (2 * K) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * K)
    exact ⟨d - 2 * K, by linarith, hH'_d.fun_sub hlin_d⟩
  let φ : ℝ → ℝ := fun t => H t - H' 0 * t - K * t ^ 2
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (H' t - H' 0 - 2 * K * t) t := by
    intro t
    have h1 := (hHasDeriv_H t).fun_sub (by simpa using (hasDerivAt_id t).const_mul (H' 0))
    have h2 : HasDerivAt (fun u : ℝ => K * u ^ 2) (2 * K * t) t := by
      have := (hasDerivAt_pow 2 t).const_mul K
      convert this using 1; ring
    exact h1.fun_sub h2
  have hφ_anti : AntitoneOn φ (Set.Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ => (hφ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hφ_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    rw [interior_Icc] at ht
    rw [(hφ_deriv t).deriv]
    have := hphi'_le t ⟨ht.1.le, ht.2.le⟩
    linarith
  have hφ_1_le_0 : φ 1 ≤ φ 0 := hφ_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hH_ineq : H 1 ≤ H 0 + H' 0 + K := by
    simp only [φ] at hφ_1_le_0
    linarith
  have hhom_1 := homEnt_eq_decomp σ (X + Z₁) (by simpa [Y] using hY_herm 1)
  have hhom_0 := homEnt_eq_decomp σ X hX
  have hhom_Z := homEnt_eq_decomp σ Z₁ hZ
  have hdF_eq : dF = H' 0 + Complex.re ((X * Z₁ + Z₁ * X) * (-matLog σ)).trace := by
    change (if hsNorm X = 0 then 0 else _) = _
    rw [ite_eq_right_iff.mpr (fun h => absurd h hX0)]
    have hdec := dF_eq_decomp σ X Z₁ hX hZ hX0
    have hH0 : H' 0 = Complex.re (hsInner Z₁ (cfc fEntDeriv X)) -
        2 * Complex.re (hsInner Z₁ X) * (Real.log ((hsNorm X) ^ 2) + 1) := by
      simp [H', Y]
    rw [hH0]
    exact hdec
  have hQ_eq :
      Complex.re (((X + Z₁) * (X + Z₁)) * (-matLog σ)).trace =
        Complex.re ((X * X) * (-matLog σ)).trace +
        Complex.re ((X * Z₁ + Z₁ * X) * (-matLog σ)).trace +
        Complex.re ((Z₁ * Z₁) * (-matLog σ)).trace := by
    have hexp : (X + Z₁) * (X + Z₁) = X * X + (X * Z₁ + Z₁ * X) + Z₁ * Z₁ := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      abel
    rw [hexp, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
      Complex.add_re, Complex.add_re]
  have hY1 : Y 1 = X + Z₁ := by simp [Y]
  have hY0 : Y 0 = X := by simp [Y]
  rw [hhom_1, hhom_0, hhom_Z, hdF_eq, hQ_eq]
  simp only [H, hY1, hY0, K, a] at hH_ineq
  linarith

/-- **Full Rank-Doubling Theorem (§6 Lemma 6.1)** parameterized only by the two standard
Daleckii–Krein trace derivative formulas for `f(u) = u² log u²`. -/
theorem rank_doubling_of_daleckii_krein (σ X Z₁ : Matrix (Fin m) (Fin m) ℂ)
    (_hσ : σ.PosDef) (hX : X.IsHermitian) (hZ : Z₁.IsHermitian)
    (hDK1 : ∀ (Y Z : Matrix (Fin m) (Fin m) ℂ), Y.IsHermitian → Z.IsHermitian →
      HasDerivAt (fun t : ℝ => Complex.re (cfc fEntScalar (Y + (t : ℂ) • Z)).trace)
        (Complex.re (hsInner Z (cfc fEntDeriv Y))) 0)
    (hDK2 : ∀ (Y Z : Matrix (Fin m) (Fin m) ℂ) (hY : Y.IsHermitian), Z.IsHermitian →
      (∀ i : Fin m, hY.eigenvalues i ≠ 0) →
      let U : Matrix (Fin m) (Fin m) ℂ := hY.eigenvectorUnitary
      let Zhat := Uᴴ * Z * U
      HasDerivAt
        (fun t : ℝ => Complex.re (hsInner Z (cfc fEntDeriv (Y + (t : ℂ) • Z))))
        (∑ j : Fin m, ∑ k : Fin m,
          ‖Zhat j k‖ ^ 2 * fEntDivDiff (hY.eigenvalues j) (hY.eigenvalues k)) 0) :
    let dF := if hsNorm X = 0 then 0 else
      let Xhat := ((hsNorm X)⁻¹ : ℂ) • X
      let G := matLog (Xhat * Xhat) * Xhat +
        ((1 / 2 : ℂ)) • ((-matLog σ) * Xhat + Xhat * (-matLog σ))
      2 * hsNorm X * Complex.re (hsInner Z₁ G)
    homEnt σ (X + Z₁) ≤
      homEnt σ X + dF + homEnt σ Z₁ + (2 + Real.log 2) * (hsNorm Z₁) ^ 2 := by
  intro dF
  by_cases hZ0 : hsNorm Z₁ = 0
  · have hZeq : Z₁ = 0 := (hsNorm_eq_zero_iff Z₁).mp hZ0
    subst hZeq
    have hdF0 : dF = 0 := by
      by_cases hX0 : hsNorm X = 0
      · simp [dF, hX0]
      · simp [dF, hX0, hsInner]
    have hhom0 : homEnt σ (0 : Matrix (Fin m) (Fin m) ℂ) = 0 := by
      simp [homEnt, (hsNorm_eq_zero_iff 0).mpr rfl]
    rw [add_zero, hdF0, hhom0, hZ0]
    norm_num
  · by_cases hX0 : hsNorm X = 0
    · have hXeq : X = 0 := (hsNorm_eq_zero_iff X).mp hX0
      subst hXeq
      have hdF0 : dF = 0 := by simp [dF, hX0]
      have hhom0 : homEnt σ (0 : Matrix (Fin m) (Fin m) ℂ) = 0 := by
        simp [homEnt, hX0]
      rw [zero_add, hdF0, hhom0, zero_add, zero_add]
      have hlog2 : 0 ≤ 2 + Real.log 2 := by
        have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
        linarith
      nlinarith [sq_nonneg (hsNorm Z₁)]
    · let nz : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => hX.eigenvalues i ≠ 0)
      obtain ⟨δ, hδ_pos, hδ_lt⟩ :
          ∃ δ : ℝ, 0 < δ ∧ ∀ i : Fin m, hX.eigenvalues i ≠ 0 → δ < |hX.eigenvalues i| := by
        by_cases hne : nz.Nonempty
        · let Mmin := nz.inf' hne (fun i => |hX.eigenvalues i|)
          have hMpos : 0 < Mmin := by
            rw [Finset.lt_inf'_iff]
            intro i hi
            exact abs_pos.mpr (Finset.mem_filter.mp hi).2
          refine ⟨Mmin / 2, by positivity, fun i hi => ?_⟩
          have hle : Mmin ≤ |hX.eigenvalues i| :=
            Finset.inf'_le (fun i => |hX.eigenvalues i|) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
          linarith
        · exact ⟨1, one_pos, fun i hi =>
            absurd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩ hne⟩
      let eps : ℕ → ℝ := fun n => δ / ((n : ℝ) + 1)
      have heps_pos : ∀ n, 0 < eps n := fun n => by positivity
      have heps_le : ∀ n, eps n ≤ δ := fun n =>
        div_le_self hδ_pos.le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)
      have heps_lim : Tendsto eps atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [eps, div_eq_mul_inv] using h1.const_mul δ
      let Xn : ℕ → Matrix (Fin m) (Fin m) ℂ :=
        fun n => X + ((eps n : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)
      have hXn_herm : ∀ n, (Xn n).IsHermitian := fun n => by
        show (X + ((eps n : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))ᴴ = _
        simp [Xn, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hX.eq]
      have hXn_det : ∀ n, (Xn n).det ≠ 0 := by
        intro n
        have hspec :
            Xn n = (hX.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) *
              Matrix.diagonal (fun i => ((hX.eigenvalues i + eps n : ℝ) : ℂ)) *
              (hX.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
          have hXspec :
              X = (hX.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) *
                Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) *
                (hX.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
            simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
              using hX.spectral_theorem
          have hUUh := unitary_mul_conjTranspose hX.eigenvectorUnitary
          have h1 : ((eps n : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) =
              (hX.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) *
                Matrix.diagonal (fun _ => ((eps n : ℝ) : ℂ)) *
                (hX.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
            rw [show Matrix.diagonal (fun _ : Fin m => ((eps n : ℝ) : ℂ)) =
                ((eps n : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) by
              ext i j; by_cases hij : i = j <;> simp [hij]]
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUh]
          calc
            Xn n = X + ((eps n : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := rfl
            _ = (hX.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) *
                  Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) *
                  (hX.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)ᴴ +
                (hX.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) *
                  Matrix.diagonal (fun _ => ((eps n : ℝ) : ℂ)) *
                  (hX.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
              conv_lhs => rw [hXspec, h1]
            _ = (hX.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) *
                  (Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) +
                    Matrix.diagonal (fun _ => ((eps n : ℝ) : ℂ))) *
                  (hX.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
              rw [Matrix.mul_add, Matrix.add_mul]
            _ = _ := by
              congr 2
              ext i j
              by_cases hij : i = j <;> simp [hij]
        have hUhU := unitary_conjTranspose_mul hX.eigenvectorUnitary
        have hdet_eq : (Xn n).det = ∏ i : Fin m, ((hX.eigenvalues i + eps n : ℝ) : ℂ) := by
          calc
            (Xn n).det = ((hX.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) *
                Matrix.diagonal (fun i => ((hX.eigenvalues i + eps n : ℝ) : ℂ)) *
                (hX.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)ᴴ).det := by
              conv_lhs => rw [hspec]
            _ = ((hX.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)ᴴ *
                  (hX.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)).det *
                  (Matrix.diagonal (fun i => ((hX.eigenvalues i + eps n : ℝ) : ℂ))).det := by
              rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]; ring
            _ = ∏ i : Fin m, ((hX.eigenvalues i + eps n : ℝ) : ℂ) := by
              rw [hUhU, Matrix.det_one, one_mul, Matrix.det_diagonal]
        rw [hdet_eq, Finset.prod_ne_zero_iff]
        intro i _
        have hne : hX.eigenvalues i + eps n ≠ 0 := by
          by_cases hi : hX.eigenvalues i = 0
          · rw [hi, zero_add]; exact (heps_pos n).ne'
          · have hlt := hδ_lt i hi
            have hle := heps_le n
            intro heq
            have : |hX.eigenvalues i| = eps n := by
              have hneg : hX.eigenvalues i = -(eps n) := by linarith
              rw [hneg, abs_neg, abs_of_pos (heps_pos n)]
            linarith
        exact Complex.ofReal_ne_zero.mpr hne
      have hXn_lim : Tendsto Xn atTop (𝓝 X) := by
        have h1 : Tendsto (fun n : ℕ => ((eps n : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))
            atTop (𝓝 ((0 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))) :=
          ((Complex.continuous_ofReal.tendsto 0).comp heps_lim).smul_const _
        have h2 : Tendsto (fun n : ℕ => X + ((eps n : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))
            atTop (𝓝 (X + (0 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))) :=
          tendsto_const_nhds.add h1
        simpa only [Xn, zero_smul, add_zero] using h2
      have hfEntScalar_cont : Continuous fEntScalar := by
        have heq : fEntScalar = fun u => (fun r => r * Real.log r) (u ^ 2) := rfl
        rw [heq]
        exact Real.continuous_mul_log.comp (continuous_pow 2)
      have hhom_lim : ∀ {A : ℕ → Matrix (Fin m) (Fin m) ℂ} {A₀ : Matrix (Fin m) (Fin m) ℂ},
          (∀ n, (A n).IsHermitian) → A₀.IsHermitian → Tendsto A atTop (𝓝 A₀) →
          Tendsto (fun n => homEnt σ (A n)) atTop (𝓝 (homEnt σ A₀)) := by
        intro A A₀ hA hA₀ hAlim
        simp_rw [homEnt_eq_decomp σ (A _) (hA _), homEnt_eq_decomp σ A₀ hA₀]
        have h1 : Tendsto (fun n => Complex.re (cfc fEntScalar (A n)).trace) atTop
            (𝓝 (Complex.re (cfc fEntScalar A₀).trace)) := by
          have hcfc := tendsto_cfc_of_continuous hA hA₀ hAlim hfEntScalar_cont
          exact (Complex.continuous_re.comp
            (Matrix.traceLinearMap (Fin m) ℂ ℂ).continuous_of_finiteDimensional).tendsto _ |>.comp hcfc
        have hr_lim : Tendsto (fun n => (hsNorm (A n)) ^ 2) atTop (𝓝 ((hsNorm A₀) ^ 2)) := by
          simp_rw [hsNorm_sq_eq_trace_re]
          exact (Complex.continuous_re.comp
            (Matrix.traceLinearMap (Fin m) ℂ ℂ).continuous_of_finiteDimensional).tendsto _ |>.comp
              (((continuous_star.tendsto A₀).comp hAlim).mul hAlim)
        have h2 : Tendsto (fun n => (hsNorm (A n)) ^ 2 * Real.log ((hsNorm (A n)) ^ 2)) atTop
            (𝓝 ((hsNorm A₀) ^ 2 * Real.log ((hsNorm A₀) ^ 2))) :=
          (Real.continuous_mul_log.tendsto _).comp hr_lim
        have h3 : Tendsto (fun n => Complex.re ((A n * A n) * (-matLog σ)).trace) atTop
            (𝓝 (Complex.re ((A₀ * A₀) * (-matLog σ)).trace)) :=
          (Complex.continuous_re.comp
            (Matrix.traceLinearMap (Fin m) ℂ ℂ).continuous_of_finiteDimensional).tendsto _ |>.comp
              ((hAlim.mul hAlim).mul tendsto_const_nhds)
        exact (h1.sub h2).add h3
      have hlhs_lim : Tendsto (fun n => homEnt σ (Xn n + Z₁)) atTop (𝓝 (homEnt σ (X + Z₁))) :=
        hhom_lim (fun n => (hXn_herm n).add hZ) (hX.add hZ) (hXn_lim.add tendsto_const_nhds)
      have hrhs_hom_lim : Tendsto (fun n => homEnt σ (Xn n)) atTop (𝓝 (homEnt σ X)) :=
        hhom_lim hXn_herm hX hXn_lim
      have hdF_lim :
          Tendsto
            (fun n =>
              if hsNorm (Xn n) = 0 then (0 : ℝ) else
                let Xhat := ((hsNorm (Xn n))⁻¹ : ℂ) • Xn n
                let G := matLog (Xhat * Xhat) * Xhat +
                  ((1 / 2 : ℂ)) • ((-matLog σ) * Xhat + Xhat * (-matLog σ))
                2 * hsNorm (Xn n) * Complex.re (hsInner Z₁ G))
            atTop (𝓝 dF) := by
        have hXn_ne : ∀ n, hsNorm (Xn n) ≠ 0 := by
          intro n h0
          have hXneq : Xn n = 0 := (hsNorm_eq_zero_iff _).mp h0
          have hm_pos : 0 < m := by
            by_contra hm0
            have hm : m = 0 := Nat.eq_zero_of_not_pos hm0
            subst hm; apply hZ0; rw [hsNorm_eq_zero_iff]; ext i; exact Fin.elim0 i
          have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm_pos
          have hdet_n := hXn_det n
          rw [hXneq] at hdet_n
          exact hdet_n Matrix.det_zero
        have heq_fn :
            (fun n =>
              if hsNorm (Xn n) = 0 then (0 : ℝ) else
                let Xhat := ((hsNorm (Xn n))⁻¹ : ℂ) • Xn n
                let G := matLog (Xhat * Xhat) * Xhat +
                  ((1 / 2 : ℂ)) • ((-matLog σ) * Xhat + Xhat * (-matLog σ))
                2 * hsNorm (Xn n) * Complex.re (hsInner Z₁ G)) =
            fun n =>
              Complex.re (hsInner Z₁ (cfc fEntDeriv (Xn n))) -
                2 * Complex.re (hsInner Z₁ (Xn n)) * (Real.log ((hsNorm (Xn n)) ^ 2) + 1) +
                Complex.re ((Xn n * Z₁ + Z₁ * Xn n) * (-matLog σ)).trace := by
          ext n
          rw [ite_eq_right_iff.mpr (fun h => absurd h (hXn_ne n))]
          exact dF_eq_decomp σ (Xn n) Z₁ (hXn_herm n) hZ (hXn_ne n)
        have hdF_target :
            dF = Complex.re (hsInner Z₁ (cfc fEntDeriv X)) -
              2 * Complex.re (hsInner Z₁ X) * (Real.log ((hsNorm X) ^ 2) + 1) +
              Complex.re ((X * Z₁ + Z₁ * X) * (-matLog σ)).trace := by
          change (if hsNorm X = 0 then 0 else _) = _
          rw [ite_eq_right_iff.mpr (fun h => absurd h hX0)]
          exact dF_eq_decomp σ X Z₁ hX hZ hX0
        rw [heq_fn, hdF_target]
        have h1 : Tendsto (fun n => Complex.re (hsInner Z₁ (cfc fEntDeriv (Xn n)))) atTop
            (𝓝 (Complex.re (hsInner Z₁ (cfc fEntDeriv X)))) := by
          have hcfc := tendsto_cfc_of_continuous hXn_herm hX hXn_lim continuous_entropyDensityDeriv
          exact (Complex.continuous_re.comp
            (Matrix.traceLinearMap (Fin m) ℂ ℂ).continuous_of_finiteDimensional).tendsto _ |>.comp
              (tendsto_const_nhds.mul hcfc)
        have hr_lim : Tendsto (fun n => (hsNorm (Xn n)) ^ 2) atTop (𝓝 ((hsNorm X) ^ 2)) := by
          simp_rw [hsNorm_sq_eq_trace_re]
          exact (Complex.continuous_re.comp
            (Matrix.traceLinearMap (Fin m) ℂ ℂ).continuous_of_finiteDimensional).tendsto _ |>.comp
              (((continuous_star.tendsto X).comp hXn_lim).mul hXn_lim)
        have h2 : Tendsto (fun n => 2 * Complex.re (hsInner Z₁ (Xn n)) *
            (Real.log ((hsNorm (Xn n)) ^ 2) + 1)) atTop
            (𝓝 (2 * Complex.re (hsInner Z₁ X) * (Real.log ((hsNorm X) ^ 2) + 1))) := by
          have hlin : Tendsto (fun n => 2 * Complex.re (hsInner Z₁ (Xn n))) atTop
              (𝓝 (2 * Complex.re (hsInner Z₁ X))) :=
            ((Complex.continuous_re.comp
              (Matrix.traceLinearMap (Fin m) ℂ ℂ).continuous_of_finiteDimensional).tendsto _ |>.comp
                (tendsto_const_nhds.mul hXn_lim)).const_mul 2
          have hlog : Tendsto (fun n => Real.log ((hsNorm (Xn n)) ^ 2) + 1) atTop
              (𝓝 (Real.log ((hsNorm X) ^ 2) + 1)) :=
            (hr_lim.log (pow_ne_zero 2 hX0)).add tendsto_const_nhds
          exact hlin.mul hlog
        have h3 : Tendsto (fun n => Complex.re ((Xn n * Z₁ + Z₁ * Xn n) * (-matLog σ)).trace) atTop
            (𝓝 (Complex.re ((X * Z₁ + Z₁ * X) * (-matLog σ)).trace)) :=
          (Complex.continuous_re.comp
            (Matrix.traceLinearMap (Fin m) ℂ ℂ).continuous_of_finiteDimensional).tendsto _ |>.comp
              (((hXn_lim.mul tendsto_const_nhds).add (tendsto_const_nhds.mul hXn_lim)).mul
                tendsto_const_nhds)
        exact (h1.sub h2).add h3
      have hrhs_lim :
          Tendsto
            (fun n =>
              homEnt σ (Xn n) +
                (if hsNorm (Xn n) = 0 then (0 : ℝ) else
                  let Xhat := ((hsNorm (Xn n))⁻¹ : ℂ) • Xn n
                  let G := matLog (Xhat * Xhat) * Xhat +
                    ((1 / 2 : ℂ)) • ((-matLog σ) * Xhat + Xhat * (-matLog σ))
                  2 * hsNorm (Xn n) * Complex.re (hsInner Z₁ G)) +
                homEnt σ Z₁ + (2 + Real.log 2) * (hsNorm Z₁) ^ 2)
            atTop
            (𝓝 (homEnt σ X + dF + homEnt σ Z₁ + (2 + Real.log 2) * (hsNorm Z₁) ^ 2)) :=
        (((hrhs_hom_lim.add hdF_lim).add tendsto_const_nhds).add tendsto_const_nhds)
      exact le_of_tendsto_of_tendsto' hlhs_lim hrhs_lim fun n =>
        rank_doubling_invertible σ (Xn n) Z₁ (hXn_herm n) hZ (hXn_det n) hZ0 hDK1 hDK2

end RankDoublingMain

end QuantumThermalization
