-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import QuantumThermalization.Defs.GaussianCKG
public import QuantumThermalization.Defs.SpinAlgebra

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Matrix Trace-Norm, Pauli Twirling, and Local-Logarithm Core (§2 Lemma 2.1)

Unconditional pure-Mathlib matrix-analysis engine on arbitrary finite-dimensional complex
matrix algebras `Matrix n n ℂ` and concrete spin-lattice algebras `Op d q Λ`:
1. Polymorphic Schatten 1-norm (`trNorm`) theory: nonnegativity, unitary invariance,
   Schatten 1–∞ Hölder (`‖(A * M).trace‖ ≤ opNorm A * trNorm M`), triangle inequality
   (`trNorm (M + N) ≤ trNorm M + trNorm N`), `trNorm_smul`, `trNorm_sum_le`,
   and `matExp (matLog ρ) = ρ` / `matLog (gibbsState D)` spectral identities.
2. Exact Pauli-word twirling on `B ⊆ Λ`:
   `twirlOp B A = 4^{-q|B|} ∑_{w : B → Fin (4^q)} P_w A P_w`,
   self-adjointness `Tr(T_B(A) C) = Tr(A T_B(C))`, positivity, and the exact operator-order
   bound `A ≤ 4^{q|B|} T_B(A)` for `A.PosSemidef`.
3. Complete exterior-penalty deduction for Lemma 2.1 (`local_log_exterior_penalty`):
   from `‖[T, P_w] ρ‖₁ ≤ η` for all Pauli words `P_w` on `B`, derives both
   (2.2) `‖W ρ‖₁ ≤ η` and (2.3) `∃ K : Op d q (Λ \ B)` Hermitian with
   `‖ν - σ(D - K)‖₁ ≤ ‖ν - ρ‖₁ + √(2 (1 + 2 · 4^{q|B|}) η)` given only textbook
   Klein monotonicity and quantum Pinsker.
-/

@[expose] public section

open Finset
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder Polynomial

namespace QuantumThermalization

/-! ### Section 1: Polymorphic spectral `cfc`, `matExp`, and Schatten 1-norm theory -/

section SchattenOne

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma unitary_conj_mul_self (U : Matrix.unitaryGroup n ℂ) :
    (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp U.property

private lemma unitary_mul_conj_self (U : Matrix.unitaryGroup n ℂ) :
    (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp U.property

omit [Fintype n] [DecidableEq n] in
lemma posSemidef_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix n n ℂ)
    (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero (n := n) (R := ℂ)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma cfc_eq_spectral_poly {Y : Matrix n n ℂ} (hY : Y.IsHermitian) (f : ℝ → ℝ) :
    cfc f Y =
      (hY.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => (f (hY.eigenvalues i) : ℂ)) *
        (hY.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  rw [hY.cfc_eq f]
  simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.star_eq_conjTranspose, Function.comp_def]

lemma cfc_trace_eq_sum_poly {Y : Matrix n n ℂ} (hY : Y.IsHermitian) (f : ℝ → ℝ) :
    (cfc f Y).trace = ∑ i : n, (f (hY.eigenvalues i) : ℂ) := by
  rw [cfc_eq_spectral_poly hY f]
  have hUhU := unitary_conj_mul_self hY.eigenvectorUnitary
  rw [Matrix.trace_mul_cycle, hUhU, Matrix.one_mul, Matrix.trace_diagonal]

lemma cfc_trace_re_eq_sum_poly {Y : Matrix n n ℂ} (hY : Y.IsHermitian) (f : ℝ → ℝ) :
    Complex.re (cfc f Y).trace = ∑ i : n, f (hY.eigenvalues i) := by
  rw [cfc_trace_eq_sum_poly hY f, Complex.re_sum]
  simp

lemma cfc_isHermitian_poly {Y : Matrix n n ℂ} (hY : Y.IsHermitian) (f : ℝ → ℝ) :
    (cfc f Y).IsHermitian := by
  rw [cfc_eq_spectral_poly hY f]
  show ((hY.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (f (hY.eigenvalues i) : ℂ)) *
      (hY.eigenvectorUnitary : Matrix n n ℂ)ᴴ)ᴴ = _
  have hdiag :
      (Matrix.diagonal (fun i : n => (f (hY.eigenvalues i) : ℂ)))ᴴ =
        Matrix.diagonal (fun i : n => (f (hY.eigenvalues i) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, Matrix.diagonal, hij, Ne.symm hij]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hdiag, Matrix.mul_assoc]

lemma cfc_posSemidef_of_nonneg {Y : Matrix n n ℂ} (hY : Y.IsHermitian)
    {f : ℝ → ℝ} (hf : ∀ i : n, 0 ≤ f (hY.eigenvalues i)) :
    (cfc f Y).PosSemidef := by
  rw [cfc_eq_spectral_poly hY f]
  have hdiag : (Matrix.diagonal (fun i : n => (f (hY.eigenvalues i) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact Complex.nonneg_iff.mpr ⟨hf i, rfl⟩
  simpa [Matrix.mul_assoc] using
    hdiag.mul_mul_conjTranspose_same (hY.eigenvectorUnitary : Matrix n n ℂ)

lemma cfc_mul_cfc_poly {Y : Matrix n n ℂ} (hY : Y.IsHermitian) (f g : ℝ → ℝ) :
    cfc f Y * cfc g Y = cfc (fun u => f u * g u) Y := by
  rw [cfc_eq_spectral_poly hY f, cfc_eq_spectral_poly hY g, cfc_eq_spectral_poly hY]
  have hUhU := unitary_conj_mul_self hY.eigenvectorUnitary
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (hY.eigenvectorUnitary : Matrix n n ℂ)ᴴ
      (hY.eigenvectorUnitary : Matrix n n ℂ), hUhU, Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
  congr 2
  ext i
  simp

lemma cfc_add_poly {Y : Matrix n n ℂ} (hY : Y.IsHermitian) (f g : ℝ → ℝ) :
    cfc (fun u => f u + g u) Y = cfc f Y + cfc g Y := by
  rw [cfc_eq_spectral_poly hY, cfc_eq_spectral_poly hY f, cfc_eq_spectral_poly hY g]
  have hdiag :
      Matrix.diagonal (fun i => ((f (hY.eigenvalues i) + g (hY.eigenvalues i) : ℝ) : ℂ)) =
        Matrix.diagonal (fun i => (f (hY.eigenvalues i) : ℂ)) +
          Matrix.diagonal (fun i => (g (hY.eigenvalues i) : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.mul_add, Matrix.add_mul]

lemma cfc_id_eq_poly {Y : Matrix n n ℂ} (hY : Y.IsHermitian) :
    cfc (fun u : ℝ => u) Y = Y := by
  rw [cfc_eq_spectral_poly hY]
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
    using hY.spectral_theorem.symm

lemma cfc_one_eq_poly {Y : Matrix n n ℂ} (hY : Y.IsHermitian) :
    cfc (fun _ : ℝ => (1 : ℝ)) Y = 1 := by
  rw [cfc_eq_spectral_poly hY]
  have hUUh := unitary_mul_conj_self hY.eigenvectorUnitary
  simpa [Matrix.diagonal_one] using hUUh

lemma cfc_congr_eig_poly {Y : Matrix n n ℂ} (hY : Y.IsHermitian)
    {f g : ℝ → ℝ} (hfg : ∀ i : n, f (hY.eigenvalues i) = g (hY.eigenvalues i)) :
    cfc f Y = cfc g Y := by
  rw [cfc_eq_spectral_poly hY f, cfc_eq_spectral_poly hY g]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij; simp [hfg i]
  · simp [Matrix.diagonal, hij]

/-- Operator norm bound for `cfc f A` on arbitrary finite index type `n`. -/
lemma opNorm_cfc_le_poly {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i : n, |f (hA.eigenvalues i)| ≤ C) :
    opNorm (cfc f A) ≤ C := by
  unfold opNorm
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v => ?_
  let b := hA.eigenvectorBasis
  have h_apply : ∀ i : n,
      (Matrix.toEuclideanLin (cfc f A)) (b i) = (f (hA.eigenvalues i) : ℂ) • b i := by
    intro i
    have hcfc := cfc_eq_spectral_poly hA f
    have hcol : ∀ k : n, (b i).ofLp k = (hA.eigenvectorUnitary : Matrix n n ℂ) k i := fun _ => rfl
    have hUh_bi : ((hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ *ᵥ (b i).ofLp) = Pi.single i (1 : ℂ) := by
      have hUhU := unitary_conj_mul_self hA.eigenvectorUnitary
      ext k
      have hk := congr_fun (congr_fun hUhU k) i
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, hcol, Pi.single_apply,
        Matrix.one_apply] using hk
    have hmul : (cfc f A) *ᵥ (b i).ofLp = (f (hA.eigenvalues i) : ℂ) • (b i).ofLp := by
      rw [hcfc, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUh_bi]
      ext k
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, Pi.smul_apply, smul_eq_mul,
        hcol, mul_ite, mul_zero]
      rw [Finset.sum_eq_single i]
      · simp [Matrix.diagonal, mul_comm]
      · intro j _ hji; simp [Matrix.diagonal, hji]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    ext j
    exact congr_fun hmul j
  have hv_repr : v = ∑ i : n, inner ℂ (b i) v • b i := (b.sum_repr' v).symm
  have hMv : (Matrix.toEuclideanLin (cfc f A)) v =
      ∑ i : n, ((f (hA.eigenvalues i) : ℂ) * inner ℂ (b i) v) • b i := by
    conv_lhs => rw [hv_repr]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, h_apply i, smul_smul, mul_comm]
  have hnorm_sum : ∀ c : n → ℂ, ‖∑ i : n, c i • b i‖ ^ 2 = ∑ i : n, ‖c i‖ ^ 2 := by
    intro c
    rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcoord : (b.repr (∑ j : n, c j • b j)).ofLp i = c i := by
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
      ∑ i : n, ‖(f (hA.eigenvalues i) : ℂ) * inner ℂ (b i) v‖ ^ 2
        = ∑ i : n, |f (hA.eigenvalues i)| ^ 2 * ‖inner ℂ (b i) v‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      _ ≤ ∑ i : n, C ^ 2 * ‖inner ℂ (b i) v‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          gcongr
          exact hf i
      _ = C ^ 2 * ∑ i : n, ‖inner ℂ (b i) v‖ ^ 2 := by rw [← Finset.mul_sum]
      _ = C ^ 2 * ‖v‖ ^ 2 := by rw [b.sum_sq_norm_inner_right v]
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

private lemma matExp_diagonal_local (d : n → ℂ) :
    matExp (Matrix.diagonal d) = Matrix.diagonal (fun i => Complex.exp (d i)) := by
  unfold matExp
  rw [Matrix.exp_diagonal, Pi.exp_def]
  simp [Complex.exp_eq_exp_ℂ]

/-- For any Hermitian `D : Matrix n n ℂ`, `matExp D = cfc Real.exp D`. -/
lemma matExp_eq_cfc_exp {D : Matrix n n ℂ} (hD : D.IsHermitian) :
    matExp D = cfc Real.exp D := by
  let U : Matrix n n ℂ := hD.eigenvectorUnitary
  have hUUh := unitary_mul_conj_self hD.eigenvectorUnitary
  have hUhU := unitary_conj_mul_self hD.eigenvectorUnitary
  let uU : (Matrix n n ℂ)ˣ := ⟨U, Uᴴ, hUUh, hUhU⟩
  have hspec : D = (uU : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) * (↑(uU⁻¹) : Matrix n n ℂ) := by
    simpa [uU, U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hD.spectral_theorem
  rw [cfc_eq_spectral_poly hD]
  unfold matExp
  conv_lhs => rw [hspec]
  rw [Matrix.exp_units_conj]
  change U * matExp (Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ))) * Uᴴ = _
  rw [matExp_diagonal_local]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Complex.ofReal_exp]
  · simp [Matrix.diagonal, hij]

/-- For positive definite `ρ : Matrix n n ℂ`, `matExp (matLog ρ) = ρ`. -/
lemma matExp_matLog_eq_self {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) :
    matExp (matLog ρ) = ρ := by
  have hH : ρ.IsHermitian := hρ.isHermitian
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  have hUUh := unitary_mul_conj_self hH.eigenvectorUnitary
  have hUhU := unitary_conj_mul_self hH.eigenvectorUnitary
  let uU : (Matrix n n ℂ)ˣ := ⟨U, Uᴴ, hUUh, hUhU⟩
  have hlog_spec : matLog ρ =
      (uU : Matrix n n ℂ) *
        Matrix.diagonal (fun i => (Real.log (hH.eigenvalues i) : ℂ)) *
        (↑(uU⁻¹) : Matrix n n ℂ) := by
    unfold matLog
    simpa [uU, U] using cfc_eq_spectral_poly hH Real.log
  unfold matExp
  rw [hlog_spec, Matrix.exp_units_conj]
  change U * matExp (Matrix.diagonal (fun i => (Real.log (hH.eigenvalues i) : ℂ))) * Uᴴ = ρ
  rw [matExp_diagonal_local]
  have hdiag_eq :
      Matrix.diagonal (fun i : n => Complex.exp (Real.log (hH.eigenvalues i) : ℂ)) =
        Matrix.diagonal (fun i : n => (hH.eigenvalues i : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      rw [← Complex.ofReal_exp, Real.exp_log (hρ.eigenvalues_pos i)]
    · simp [Matrix.diagonal, hij]
  rw [hdiag_eq]
  simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
    using hH.spectral_theorem.symm

/-- For any Hermitian `D : Matrix n n ℂ` (on nonempty `n`), `gibbsState D` is positive definite,
has trace `1`, and obeys `matLog (gibbsState D) = -D - (log Z) • 1` where `Z = Re Tr(e^{-D}) > 0`. -/
lemma gibbsState_posDef_and_log [Nonempty n] {D : Matrix n n ℂ} (hD : D.IsHermitian) :
    let Z : ℝ := Complex.re (matExp (-D)).trace
    0 < Z ∧ (gibbsState D).PosDef ∧ (gibbsState D).trace = 1 ∧
      matLog (gibbsState D) = -D - (Real.log Z : ℂ) • (1 : Matrix n n ℂ) := by
  intro Z
  have hnegD : (-D).IsHermitian := by
    show (-D)ᴴ = -D; simp [Matrix.conjTranspose_neg, hD.eq]
  have hexp : matExp (-D) = cfc Real.exp (-D) := matExp_eq_cfc_exp hnegD
  have hZ_sum : Z = ∑ i : n, Real.exp (hnegD.eigenvalues i) := by
    simp only [Z, hexp, cfc_trace_re_eq_sum_poly hnegD]
  have hZ_pos : 0 < Z := by
    rw [hZ_sum]
    exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have htr_real : (matExp (-D)).trace = (Z : ℂ) := by
    rw [hexp, cfc_trace_eq_sum_poly hnegD, hZ_sum]
    push_cast; rfl
  have hg_cfc : gibbsState D = cfc (fun u : ℝ => Z⁻¹ * Real.exp u) (-D) := by
    unfold gibbsState
    rw [htr_real, hexp, cfc_eq_spectral_poly hnegD, cfc_eq_spectral_poly hnegD]
    have hdiag : ((Z : ℂ)⁻¹ : ℂ) • Matrix.diagonal (fun i => (Real.exp (hnegD.eigenvalues i) : ℂ)) =
        Matrix.diagonal (fun i => ((Z⁻¹ * Real.exp (hnegD.eigenvalues i) : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.diagonal, hij]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, hdiag]
  have hg_posDef : (gibbsState D).PosDef := by
    rw [hg_cfc, cfc_eq_spectral_poly hnegD]
    let d_fun : n → ℝ := fun i => Z⁻¹ * Real.exp (hnegD.eigenvalues i)
    have hdiag_pd : (Matrix.diagonal (fun i : n => (d_fun i : ℂ))).PosDef := by
      rw [Matrix.posDef_diagonal_iff]
      intro i
      exact Complex.pos_iff.mpr ⟨mul_pos (inv_pos.mpr hZ_pos) (Real.exp_pos _), rfl⟩
    let U : Matrix n n ℂ := hnegD.eigenvectorUnitary
    have hUUh := unitary_mul_conj_self hnegD.eigenvectorUnitary
    have hUhU := unitary_conj_mul_self hnegD.eigenvectorUnitary
    have hH : (U * Matrix.diagonal (fun i : n => (d_fun i : ℂ)) * Uᴴ).IsHermitian := by
      rw [← cfc_eq_spectral_poly hnegD (fun u => Z⁻¹ * Real.exp u)]
      exact cfc_isHermitian_poly hnegD _
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx => ?_
    let y : n → ℂ := Uᴴ *ᵥ x
    have hy : y ≠ 0 := by
      intro hy0
      apply hx
      have h1 : U *ᵥ y = 0 := by simp [hy0]
      have h2 : U *ᵥ (Uᴴ *ᵥ x) = x := by rw [Matrix.mulVec_mulVec, hUUh, Matrix.one_mulVec]
      exact h2.symm.trans h1
    have hquad : star x ⬝ᵥ (U * Matrix.diagonal (fun i : n => (d_fun i : ℂ)) * Uᴴ) *ᵥ x =
        star y ⬝ᵥ Matrix.diagonal (fun i : n => (d_fun i : ℂ)) *ᵥ y := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      change star x ⬝ᵥ U *ᵥ (Matrix.diagonal (fun i : n => (d_fun i : ℂ)) *ᵥ y) = _
      rw [Matrix.dotProduct_mulVec]
      have hstar : star x ᵥ* U = star (Uᴴ *ᵥ x) := by
        ext j
        simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
      rw [hstar]
    rw [hquad]
    exact hdiag_pd.dotProduct_mulVec_pos hy
  have hg_trace : (gibbsState D).trace = 1 := by
    unfold gibbsState
    rw [Matrix.trace_smul, htr_real, smul_eq_mul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hZ_pos.ne')]
  have hg_log : matLog (gibbsState D) = -D - (Real.log Z : ℂ) • (1 : Matrix n n ℂ) := by
    have hG_herm : (gibbsState D).IsHermitian := hg_posDef.isHermitian
    have htarget : -D - (Real.log Z : ℂ) • (1 : Matrix n n ℂ) =
        cfc (fun u : ℝ => u - Real.log Z) (-D) := by
      have h1 : cfc (fun u : ℝ => u - Real.log Z) (-D) =
          cfc (fun u : ℝ => u) (-D) + cfc (fun _ : ℝ => -Real.log Z) (-D) := by
        rw [← cfc_add_poly hnegD]
        exact congr_arg (fun f => cfc f (-D)) (funext fun u => sub_eq_add_neg u (Real.log Z))
      rw [h1, cfc_id_eq_poly hnegD]
      have hconst : cfc (fun _ : ℝ => -Real.log Z) (-D) = (-(Real.log Z : ℂ)) • (1 : Matrix n n ℂ) := by
        rw [cfc_eq_spectral_poly hnegD]
        have hUUh := unitary_mul_conj_self hnegD.eigenvectorUnitary
        have hdiag : Matrix.diagonal (fun _ : n => ((-Real.log Z : ℝ) : ℂ)) =
            (-(Real.log Z : ℂ)) • (1 : Matrix n n ℂ) := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUh]
      rw [hconst, neg_smul, sub_eq_add_neg]
    rw [htarget]
    let f : ℝ → ℝ := fun u => Z⁻¹ * Real.exp u
    let S : Finset ℝ :=
      Finset.univ.image hG_herm.eigenvalues ∪ Finset.univ.image (fun i => f (hnegD.eigenvalues i))
    let p : ℝ[X] := Lagrange.interpolate S id Real.log
    have hp_G : ∀ i : n, p.eval (hG_herm.eigenvalues i) = Real.log (hG_herm.eigenvalues i) := fun i =>
      Lagrange.eval_interpolate_at_node Real.log (Set.injOn_id _)
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have hp_f : ∀ i : n, p.eval (f (hnegD.eigenvalues i)) = hnegD.eigenvalues i - Real.log Z := by
      intro i
      have h1 : p.eval (f (hnegD.eigenvalues i)) = Real.log (f (hnegD.eigenvalues i)) :=
        Lagrange.eval_interpolate_at_node (s := S) (v := id) Real.log (Set.injOn_id _)
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      rw [h1]
      simp only [f]
      rw [Real.log_mul (inv_ne_zero hZ_pos.ne') (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
      ring
    have hpoly_eq : ∀ q : ℝ[X],
        cfc (fun u : ℝ => q.eval u) (gibbsState D) = cfc (fun u : ℝ => q.eval (f u)) (-D) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ h1 h2 =>
        have hL : (fun u : ℝ => (q₁ + q₂).eval u) = fun u => q₁.eval u + q₂.eval u := by ext u; simp
        have hR : (fun u : ℝ => (q₁ + q₂).eval (f u)) = fun u => q₁.eval (f u) + q₂.eval (f u) := by ext u; simp
        rw [hL, hR, cfc_add_poly hG_herm, cfc_add_poly hnegD, h1, h2]
      | monomial k a =>
        have hL : (fun u : ℝ => (Polynomial.monomial k a).eval u) = fun u => a * u ^ k := by ext u; simp
        have hR : (fun u : ℝ => (Polynomial.monomial k a).eval (f u)) = fun u => a * (f u) ^ k := by ext u; simp
        rw [hL, hR]
        have hsmul : ∀ {A : Matrix n n ℂ} (hA : A.IsHermitian) (h : ℝ → ℝ),
            cfc (fun u : ℝ => a * h u) A = (a : ℂ) • cfc h A := by
          intro A hA h
          rw [cfc_eq_spectral_poly hA, cfc_eq_spectral_poly hA]
          have hdiag : Matrix.diagonal (fun i => ((a * h (hA.eigenvalues i) : ℝ) : ℂ)) =
              (a : ℂ) • Matrix.diagonal (fun i => (h (hA.eigenvalues i) : ℂ)) := by
            ext i j; by_cases hij : i = j <;> simp [hij]
          rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]
        rw [hsmul hG_herm, hsmul hnegD]
        congr 1
        clear hL hR
        induction k with
        | zero =>
          simp only [pow_zero, cfc_one_eq_poly hG_herm, cfc_one_eq_poly hnegD]
        | succ k ih =>
          have h1 : (fun u : ℝ => u ^ (k + 1)) = fun u => u ^ k * u := by ext u; simp [pow_succ]
          have h2 : (fun u : ℝ => (f u) ^ (k + 1)) = fun u => (f u) ^ k * f u := by ext u; simp [pow_succ]
          rw [h1, h2, ← cfc_mul_cfc_poly hG_herm, ← cfc_mul_cfc_poly hnegD, ih,
            cfc_id_eq_poly hG_herm, hg_cfc]
    unfold matLog
    rw [← cfc_congr_eig_poly hG_herm (f := fun u => p.eval u) (g := Real.log) hp_G,
      hpoly_eq p, cfc_congr_eig_poly hnegD (f := fun u => p.eval (f u))
        (g := fun u => u - Real.log Z) hp_f]
  exact ⟨hZ_pos, hg_posDef, hg_trace, hg_log⟩

/-- Nonnegativity of Schatten 1-norm `trNorm M`. -/
lemma trNorm_nonneg (M : Matrix n n ℂ) : 0 ≤ trNorm M := by
  have hpsd : (Mᴴ * M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  unfold trNorm
  rw [cfc_trace_re_eq_sum_poly hpsd.isHermitian]
  exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

/-- Left unitary invariance of Schatten 1-norm: `trNorm (U * M) = trNorm M`. -/
lemma trNorm_unitary_mul {U : Matrix n n ℂ} (hU : IsUnitaryMat U) (M : Matrix n n ℂ) :
    trNorm (U * M) = trNorm M := by
  unfold trNorm
  have h : (U * M)ᴴ * (U * M) = Mᴴ * M := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU.1, Matrix.one_mul]
  rw [h]

private lemma inner_toEuclideanLin_adj (A : Matrix n n ℂ) (x y : EuclideanSpace ℂ n) :
    inner ℂ (Matrix.toEuclideanLin A x) y = inner ℂ x (Matrix.toEuclideanLin Aᴴ y) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, Matrix.conjTranspose_apply,
    star_sum, star_mul']
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Schatten 1–∞ Hölder inequality** (100% pure Mathlib):
`‖(A * M).trace‖ ≤ opNorm A * trNorm M`. -/
theorem norm_trace_mul_le_opNorm_mul_trNorm (A M : Matrix n n ℂ) :
    ‖(A * M).trace‖ ≤ opNorm A * trNorm M := by
  have hpsd : (Mᴴ * M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  have hH : (Mᴴ * M).IsHermitian := hpsd.isHermitian
  let b := hH.eigenvectorBasis
  have htr_expand : (A * M).trace =
      ∑ i : n, inner ℂ (b i) (Matrix.toEuclideanLin A (Matrix.toEuclideanLin M (b i))) := by
    have hcol : ∀ i k : n, (b i).ofLp k = (hH.eigenvectorUnitary : Matrix n n ℂ) k i := fun _ _ => rfl
    have hUUh := unitary_mul_conj_self hH.eigenvectorUnitary
    have htr_conj : (A * M).trace =
        ((hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (A * M) *
          (hH.eigenvectorUnitary : Matrix n n ℂ)).trace := by
      rw [Matrix.trace_mul_cycle, hUUh, Matrix.one_mul]
    rw [htr_conj]
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, Matrix.mul_apply,
      Matrix.conjTranspose_apply, hcol]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have hMbi_norm : ∀ i : n, ‖Matrix.toEuclideanLin M (b i)‖ = Real.sqrt (hH.eigenvalues i) := by
    intro i
    have hsq : ‖Matrix.toEuclideanLin M (b i)‖ ^ 2 = hH.eigenvalues i := by
      have hinner : inner ℂ (Matrix.toEuclideanLin M (b i)) (Matrix.toEuclideanLin M (b i)) =
          ((hH.eigenvalues i : ℝ) : ℂ) := by
        rw [inner_toEuclideanLin_adj]
        have hmul : Matrix.toEuclideanLin Mᴴ (Matrix.toEuclideanLin M (b i)) =
            Matrix.toEuclideanLin (Mᴴ * M) (b i) := by
          ext j; change (Mᴴ *ᵥ (M *ᵥ (b i).ofLp)) j = ((Mᴴ * M) *ᵥ (b i).ofLp) j
          rw [Matrix.mulVec_mulVec]
        rw [hmul]
        have heig : Matrix.toEuclideanLin (Mᴴ * M) (b i) = (hH.eigenvalues i : ℂ) • b i := by
          ext j; exact congr_fun (hH.mulVec_eigenvectorBasis i) j
        have hbi1 : inner ℂ (b i) (b i) = (1 : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; norm_num
        rw [heig, inner_smul_right, hbi1, mul_one]
      have hre := congr_arg Complex.re hinner
      rw [inner_self_eq_norm_sq_to_K] at hre
      have hpow_re : ((‖Matrix.toEuclideanLin M (b i)‖ : ℂ) ^ 2).re =
          ‖Matrix.toEuclideanLin M (b i)‖ ^ 2 := by norm_cast
      rw [Complex.ofReal_re] at hre
      exact hpow_re.symm.trans hre
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have htr_val : trNorm M = ∑ i : n, Real.sqrt (hH.eigenvalues i) := by
    unfold trNorm
    exact cfc_trace_re_eq_sum_poly hH Real.sqrt
  rw [htr_expand, htr_val, Finset.mul_sum]
  calc
    ‖∑ i : n, inner ℂ (b i) (Matrix.toEuclideanLin A (Matrix.toEuclideanLin M (b i)))‖
      ≤ ∑ i : n, ‖inner ℂ (b i) (Matrix.toEuclideanLin A (Matrix.toEuclideanLin M (b i)))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i : n, opNorm A * Real.sqrt (hH.eigenvalues i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hcs := norm_inner_le_norm (𝕜 := ℂ) (b i) (Matrix.toEuclideanLin A (Matrix.toEuclideanLin M (b i)))
        have hbi1 : ‖b i‖ = 1 := b.orthonormal.1 i
        have hop : ‖Matrix.toEuclideanLin A (Matrix.toEuclideanLin M (b i))‖ ≤
            opNorm A * ‖Matrix.toEuclideanLin M (b i)‖ := by
          unfold opNorm
          rw [Matrix.l2_opNorm_def]
          exact ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin A).toContinuousLinearMap _
        rw [hbi1, one_mul] at hcs
        rw [hMbi_norm i] at hop
        exact hcs.trans hop

lemma trace_re_mul_le_opNorm_mul_trNorm (A M : Matrix n n ℂ) :
    Complex.re (A * M).trace ≤ opNorm A * trNorm M :=
  (Complex.re_le_norm _).trans (norm_trace_mul_le_opNorm_mul_trNorm A M)

/-- **Schatten 1-norm triangle inequality** (100% pure Mathlib via partial-isometry duality):
`trNorm (M + N) ≤ trNorm M + trNorm N`. -/
theorem trNorm_add_le (M N : Matrix n n ℂ) :
    trNorm (M + N) ≤ trNorm M + trNorm N := by
  let S : Matrix n n ℂ := M + N
  have hpsd : (Sᴴ * S).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self S
  have hH : (Sᴴ * S).IsHermitian := hpsd.isHermitian
  let b := hH.eigenvectorBasis
  let s : n → ℝ := fun i => Real.sqrt (hH.eigenvalues i)
  let w : n → EuclideanSpace ℂ n := fun i =>
    if s i = 0 then 0 else ((s i)⁻¹ : ℂ) • Matrix.toEuclideanLin S (b i)
  have hw_inner : ∀ i j : n,
      inner ℂ (w i) (w j) = if i = j ∧ s i ≠ 0 then 1 else 0 := by
    intro i j
    have hinner_Sb :
        inner ℂ (Matrix.toEuclideanLin S (b i)) (Matrix.toEuclideanLin S (b j)) =
          if i = j then ((hH.eigenvalues i : ℝ) : ℂ) else 0 := by
      rw [inner_toEuclideanLin_adj]
      have hmul : Matrix.toEuclideanLin Sᴴ (Matrix.toEuclideanLin S (b j)) =
          Matrix.toEuclideanLin (Sᴴ * S) (b j) := by
        ext k; change (Sᴴ *ᵥ (S *ᵥ (b j).ofLp)) k = ((Sᴴ * S) *ᵥ (b j).ofLp) k
        rw [Matrix.mulVec_mulVec]
      rw [hmul]
      have heig : Matrix.toEuclideanLin (Sᴴ * S) (b j) = (hH.eigenvalues j : ℂ) • b j := by
        ext k; exact congr_fun (hH.mulVec_eigenvectorBasis j) k
      rw [heig, inner_smul_right]
      by_cases hij : i = j
      · subst hij
        rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
      · rw [b.orthonormal.2 hij]; simp [hij]
    by_cases hi : s i = 0
    · simp [w, hi]
    · by_cases hj : s j = 0
      · by_cases hij : i = j
        · subst hij; exact absurd hj hi
        · simp [w, hi, hj, hij]
      · simp only [w, ite_eq_right_iff.mpr (fun h => absurd h hi),
          ite_eq_right_iff.mpr (fun h => absurd h hj), inner_smul_left, inner_smul_right,
          hinner_Sb]
        by_cases hij : i = j
        · subst hij
          rw [ite_eq_left_iff.mpr (fun h => absurd rfl h),
            ite_eq_left_iff.mpr (fun h => absurd ⟨rfl, hi⟩ h)]
          have hsq : (s i) ^ 2 = hH.eigenvalues i := Real.sq_sqrt (hpsd.eigenvalues_nonneg i)
          have hcast : ((hH.eigenvalues i : ℝ) : ℂ) = ((s i : ℂ) * (s i : ℂ)) := by
            rw [← hsq]; push_cast; ring
          have hstar : (starRingEnd ℂ) ((s i : ℂ)⁻¹) = (s i : ℂ)⁻¹ := by
            rw [← Complex.ofReal_inv, Complex.conj_ofReal]
          rw [hcast, hstar]
          have hne : (s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi
          field_simp [hne]
        · simp [hij]
  let V : Matrix n n ℂ := Matrix.of fun a c => ∑ i : n, (b i).ofLp a * star ((w i).ofLp c)
  have hV_apply : ∀ x : EuclideanSpace ℂ n,
      Matrix.toEuclideanLin V x = ∑ i : n, inner ℂ (w i) x • b i := by
    intro x
    ext a
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, V,
      Matrix.of_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, Pi.star_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by ring
  have hV_norm : opNorm V ≤ 1 := by
    unfold opNorm
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    have hnorm_sum : ‖Matrix.toEuclideanLin V x‖ ^ 2 = ∑ i : n, ‖inner ℂ (w i) x‖ ^ 2 := by
      rw [hV_apply x, ← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcoord : (b.repr (∑ j : n, inner ℂ (w j) x • b j)).ofLp i = inner ℂ (w i) x := by
        simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, b.repr_self, EuclideanSpace.single, PiLp.single_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      rw [hcoord]
    let act : Finset n := Finset.univ.filter (fun i : n => s i ≠ 0)
    have hact_ortho : Orthonormal ℂ (fun i : {i : n // i ∈ act} => w i.1) := by
      constructor
      · intro i
        have hi : s i.1 ≠ 0 := (Finset.mem_filter.mp i.2).2
        have h1 : inner ℂ (w i.1) (w i.1) = 1 := by
          simpa [hi] using hw_inner i.1 i.1
        have hre := congr_arg Complex.re h1
        rw [inner_self_eq_norm_sq_to_K, Complex.one_re] at hre
        have hpow_re : ((‖w i.1‖ : ℂ) ^ 2).re = ‖w i.1‖ ^ 2 := by norm_cast
        have hsq : ‖w i.1‖ ^ 2 = 1 := hpow_re.symm.trans hre
        have hn : 0 ≤ ‖w i.1‖ := norm_nonneg _
        nlinarith
      · intro i j hij
        have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
        simpa [hne] using hw_inner i.1 j.1
    have hbessel := hact_ortho.sum_inner_products_le (s := Finset.univ) x
    have hsum_eq : ∑ i : n, ‖inner ℂ (w i) x‖ ^ 2 =
        ∑ i : {i : n // i ∈ act}, ‖inner ℂ (w i.1) x‖ ^ 2 := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun i : n => s i ≠ 0) Finset.univ)]
      · exact (Finset.sum_subtype act (p := fun i : n => i ∈ act) (by intro _; rfl)
          (fun i => ‖inner ℂ (w i) x‖ ^ 2))
      · intro i _ hnot
        have hi : s i = 0 := by simpa [act] using hnot
        simp [w, hi]
    have hsq_le : ‖Matrix.toEuclideanLin V x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [hnorm_sum, hsum_eq]
      exact hbessel
    have h1 := norm_nonneg (Matrix.toEuclideanLin V x)
    have h2 := norm_nonneg x
    have hdiff : (‖Matrix.toEuclideanLin V x‖ - ‖x‖) * (‖Matrix.toEuclideanLin V x‖ + ‖x‖) ≤ 0 := by
      nlinarith
    by_contra hgt
    have hgt' : ‖x‖ < ‖Matrix.toEuclideanLin V x‖ := not_le.mp hgt
    have hpos : 0 < (‖Matrix.toEuclideanLin V x‖ - ‖x‖) * (‖Matrix.toEuclideanLin V x‖ + ‖x‖) :=
      mul_pos (by linarith) (by linarith)
    linarith
  have htr_VS : Complex.re (V * S).trace = trNorm S := by
    have htr_expand : (V * S).trace =
        ∑ i : n, inner ℂ (b i) (Matrix.toEuclideanLin V (Matrix.toEuclideanLin S (b i))) := by
      have hcol : ∀ i k : n, (b i).ofLp k = (hH.eigenvectorUnitary : Matrix n n ℂ) k i := fun _ _ => rfl
      have hUUh := unitary_mul_conj_self hH.eigenvectorUnitary
      have htr_conj : (V * S).trace =
          ((hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (V * S) *
            (hH.eigenvectorUnitary : Matrix n n ℂ)).trace := by
        rw [Matrix.trace_mul_cycle, hUUh, Matrix.one_mul]
      rw [htr_conj]
      simp only [Matrix.trace, Matrix.diag]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, Matrix.mul_apply,
        Matrix.conjTranspose_apply, hcol]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    have hterm : ∀ i : n,
        inner ℂ (b i) (Matrix.toEuclideanLin V (Matrix.toEuclideanLin S (b i))) = (s i : ℂ) := by
      intro i
      rw [hV_apply, inner_sum]
      rw [Finset.sum_eq_single i]
      · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
        rw [show (RCLike.ofReal (K := ℂ) (1 : ℝ)) ^ 2 = 1 by simp, mul_one]
        by_cases hi : s i = 0
        · simp only [w, ite_eq_left_iff.mpr (fun h => absurd hi h), inner_zero_left, hi,
            Complex.ofReal_zero]
        · have hSbi : Matrix.toEuclideanLin S (b i) = (s i : ℂ) • w i := by
            simp only [w, ite_eq_right_iff.mpr (fun h => absurd h hi), smul_smul]
            have hne : (s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi
            rw [mul_inv_cancel₀ hne, one_smul]
          rw [hSbi, inner_smul_right, hw_inner i i,
            ite_eq_left_iff.mpr (fun h => absurd ⟨rfl, hi⟩ h), mul_one]
      · intro j _ hji
        rw [inner_smul_right, b.orthonormal.2 (Ne.symm hji), mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    rw [htr_expand]
    simp_rw [hterm]
    rw [Complex.re_sum]
    unfold trNorm
    rw [cfc_trace_re_eq_sum_poly hH Real.sqrt]
    simp [s]
  calc
    trNorm (M + N) = Complex.re (V * (M + N)).trace := htr_VS.symm
    _ = Complex.re (V * M).trace + Complex.re (V * N).trace := by
        rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    _ ≤ opNorm V * trNorm M + opNorm V * trNorm N :=
        add_le_add (trace_re_mul_le_opNorm_mul_trNorm V M) (trace_re_mul_le_opNorm_mul_trNorm V N)
    _ ≤ 1 * trNorm M + 1 * trNorm N :=
        add_le_add (mul_le_mul_of_nonneg_right hV_norm (trNorm_nonneg M))
          (mul_le_mul_of_nonneg_right hV_norm (trNorm_nonneg N))
    _ = trNorm M + trNorm N := by ring

lemma trNorm_smul (c : ℂ) (M : Matrix n n ℂ) :
    trNorm (c • M) = ‖c‖ * trNorm M := by
  have hpsd : (Mᴴ * M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  have hH : (Mᴴ * M).IsHermitian := hpsd.isHermitian
  have hcM : (c • M)ᴴ * (c • M) = ((‖c‖ ^ 2 : ℝ) : ℂ) • (Mᴴ * M) := by
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    rw [Complex.star_def, mul_comm, Complex.conj_mul', Complex.ofReal_pow]
  unfold trNorm
  rw [hcM]
  have hH2 : (((‖c‖ ^ 2 : ℝ) : ℂ) • (Mᴴ * M)).IsHermitian := by
    show ((((‖c‖ ^ 2 : ℝ) : ℂ) • (Mᴴ * M)))ᴴ = _
    simp [Matrix.conjTranspose_smul, hH.eq]
  have hsqrt_eq : cfc Real.sqrt (((‖c‖ ^ 2 : ℝ) : ℂ) • (Mᴴ * M)) =
      ((‖c‖ : ℝ) : ℂ) • cfc Real.sqrt (Mᴴ * M) := by
    have hU_spec : ((‖c‖ ^ 2 : ℝ) : ℂ) • (Mᴴ * M) =
        cfc (fun u : ℝ => ‖c‖ ^ 2 * u) (Mᴴ * M) := by
      rw [cfc_eq_spectral_poly hH]
      have hspec : Mᴴ * M = (hH.eigenvectorUnitary : Matrix n n ℂ) *
          Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
          (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
        simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
          using hH.spectral_theorem
      have hdiag : ((‖c‖ ^ 2 : ℝ) : ℂ) • Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) =
          Matrix.diagonal (fun i => ((‖c‖ ^ 2 * hH.eigenvalues i : ℝ) : ℂ)) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      conv_lhs => rw [hspec]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, hdiag]
    let f : ℝ → ℝ := fun u => ‖c‖ ^ 2 * u
    let S : Finset ℝ :=
      Finset.univ.image hH2.eigenvalues ∪ Finset.univ.image (fun i => f (hH.eigenvalues i))
    let p : ℝ[X] := Lagrange.interpolate S id Real.sqrt
    have hp1 : ∀ i : n, p.eval (hH2.eigenvalues i) = Real.sqrt (hH2.eigenvalues i) := fun i =>
      Lagrange.eval_interpolate_at_node Real.sqrt (Set.injOn_id _)
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have hp2 : ∀ i : n, p.eval (f (hH.eigenvalues i)) = ‖c‖ * Real.sqrt (hH.eigenvalues i) := by
      intro i
      have h1 : p.eval (f (hH.eigenvalues i)) = Real.sqrt (f (hH.eigenvalues i)) :=
        Lagrange.eval_interpolate_at_node (s := S) (v := id) Real.sqrt (Set.injOn_id _)
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      rw [h1]
      simp only [f]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    have hpoly : ∀ q : ℝ[X],
        cfc (fun u : ℝ => q.eval u) (((‖c‖ ^ 2 : ℝ) : ℂ) • (Mᴴ * M)) =
          cfc (fun u : ℝ => q.eval (f u)) (Mᴴ * M) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ h1 h2 =>
        have hL : (fun u : ℝ => (q₁ + q₂).eval u) = fun u => q₁.eval u + q₂.eval u := by ext u; simp
        have hR : (fun u : ℝ => (q₁ + q₂).eval (f u)) = fun u => q₁.eval (f u) + q₂.eval (f u) := by ext u; simp
        rw [hL, hR, cfc_add_poly hH2, cfc_add_poly hH, h1, h2]
      | monomial k a =>
        have hL : (fun u : ℝ => (Polynomial.monomial k a).eval u) = fun u => a * u ^ k := by ext u; simp
        have hR : (fun u : ℝ => (Polynomial.monomial k a).eval (f u)) = fun u => a * (f u) ^ k := by ext u; simp
        rw [hL, hR]
        have hsmul : ∀ {A : Matrix n n ℂ} (hA : A.IsHermitian) (h : ℝ → ℝ),
            cfc (fun u : ℝ => a * h u) A = (a : ℂ) • cfc h A := by
          intro A hA h
          rw [cfc_eq_spectral_poly hA, cfc_eq_spectral_poly hA]
          have hdiag : Matrix.diagonal (fun i => ((a * h (hA.eigenvalues i) : ℝ) : ℂ)) =
              (a : ℂ) • Matrix.diagonal (fun i => (h (hA.eigenvalues i) : ℂ)) := by
            ext i j; by_cases hij : i = j <;> simp [hij]
          rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]
        rw [hsmul hH2, hsmul hH]
        congr 1
        clear hL hR
        induction k with
        | zero => simp only [pow_zero, cfc_one_eq_poly hH2, cfc_one_eq_poly hH]
        | succ k ih =>
          have h1 : (fun u : ℝ => u ^ (k + 1)) = fun u => u ^ k * u := by ext u; simp [pow_succ]
          have h2 : (fun u : ℝ => (f u) ^ (k + 1)) = fun u => (f u) ^ k * f u := by ext u; simp [pow_succ]
          rw [h1, h2, ← cfc_mul_cfc_poly hH2, ← cfc_mul_cfc_poly hH, ih, cfc_id_eq_poly hH2, hU_spec]
    rw [← cfc_congr_eig_poly hH2 (f := fun u => p.eval u) (g := Real.sqrt) hp1,
      hpoly p, cfc_congr_eig_poly hH (f := fun u => p.eval (f u))
        (g := fun u => ‖c‖ * Real.sqrt u) hp2]
    rw [cfc_eq_spectral_poly hH, cfc_eq_spectral_poly hH]
    have hdiag : Matrix.diagonal (fun i => ((‖c‖ * Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ)) =
        ((‖c‖ : ℝ) : ℂ) • Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i) : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]
  rw [hsqrt_eq, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

lemma trNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Matrix n n ℂ) :
    trNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, trNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : trNorm (0 : Matrix n n ℂ) = 0 := by
      have := trNorm_smul (0 : ℂ) (0 : Matrix n n ℂ)
      simpa using this
    simpa using h0.le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (trNorm_add_le _ _).trans (add_le_add_right ih _)

end SchattenOne

/-! ### Section 2: Exact Pauli-word twirling and `(eq:twirlorder)` on `Op d q Λ` -/

section PauliTwirling

lemma pauli1_isHermitian_local (a : Fin 4) : (pauli1 a).IsHermitian := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauli1, Matrix.conjTranspose_apply]

lemma pauli1_mul_self (a : Fin 4) : pauli1 a * pauli1 a = 1 := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli1, Matrix.mul_apply, Fin.sum_univ_two]

/-- Single-qubit Pauli completeness / twirling identity:
`∑_{a : Fin 4} pauli1 a i j * pauli1 a k l = if i = l ∧ j = k then 2 else 0`. -/
lemma pauli1_twirl_sum (i j k l : Fin 2) :
    ∑ a : Fin 4, pauli1 a i j * pauli1 a k l = if i = l ∧ j = k then 2 else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [pauli1, Fin.sum_univ_four] <;> ring

private lemma sum_base_lt {b : ℕ} (hb : 0 < b) :
    ∀ {q : ℕ} (d : Fin q → Fin b), ∑ j : Fin q, (d j).val * b ^ j.val < b ^ q
  | 0, _ => by simp
  | n + 1, d => by
    rw [Fin.sum_univ_castSucc]
    have hlt := sum_base_lt hb (fun j : Fin n => d j.castSucc)
    have hd : (d (Fin.last n)).val + 1 ≤ b := (d (Fin.last n)).isLt
    have hmul : (d (Fin.last n)).val * b ^ n + b ^ n ≤ b * b ^ n := by
      have : ((d (Fin.last n)).val + 1) * b ^ n ≤ b * b ^ n := Nat.mul_le_mul_right _ hd
      linarith
    have hpow : b ^ (n + 1) = b * b ^ n := by rw [pow_succ, mul_comm]
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

/-- General base-`b` digit equivalence `Fin (b ^ q) ≃ (Fin q → Fin b)`. -/
private def finBasePowEquiv {b : ℕ} (hb : 0 < b) (q : ℕ) : Fin (b ^ q) ≃ (Fin q → Fin b) where
  toFun u j := ⟨(u.val / b ^ j.val) % b, Nat.mod_lt _ hb⟩
  invFun d := ⟨∑ j : Fin q, (d j).val * b ^ j.val, sum_base_lt hb d⟩
  left_inv u := by
    ext
    change ∑ j : Fin q, (u.val / b ^ j.val) % b * b ^ j.val = u.val
    induction q with
    | zero =>
      have hu : u.val < 1 := by simpa using u.isLt
      simp; omega
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hdiv : u.val % b ^ n < b ^ n := Nat.mod_lt _ (pow_pos hb n)
      have hlow := ih ⟨u.val % b ^ n, hdiv⟩
      have hmatch :
          ∑ x : Fin n, (u.val / b ^ x.val) % b * b ^ x.val =
            ∑ x : Fin n, ((u.val % b ^ n) / b ^ x.val) % b * b ^ x.val := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have hmod_eq : (u.val / b ^ x.val) % b = ((u.val % b ^ n) / b ^ x.val) % b := by
          have hpow : b ^ n = b ^ x.val * b ^ (n - x.val) := by
            rw [← pow_add, Nat.add_sub_cancel' (le_of_lt x.isLt)]
          have hdivmod : u.val = b ^ n * (u.val / b ^ n) + u.val % b ^ n :=
            (Nat.div_add_mod u.val (b ^ n)).symm
          have hq : b ∣ b ^ (n - x.val) := dvd_pow_self b (by omega)
          have hstep : u.val / b ^ x.val =
              b ^ (n - x.val) * (u.val / b ^ n) + (u.val % b ^ n) / b ^ x.val := by
            have hdivmod' : u.val = b ^ x.val * (b ^ (n - x.val) * (u.val / b ^ n)) + u.val % b ^ n := by
              rw [← mul_assoc, ← hpow]; exact hdivmod
            conv_lhs => rw [hdivmod']
            exact Nat.mul_add_div (pow_pos hb _) _ _
          rw [hstep, Nat.add_mod]
          rcases hq with ⟨c, hc⟩
          rw [hc, mul_assoc, Nat.mul_mod_right, zero_add, Nat.mod_mod]
        rw [hmod_eq]
      rw [hmatch, hlow]
      have htop : (u.val / b ^ n) % b = u.val / b ^ n := by
        apply Nat.mod_eq_of_lt
        have hu : u.val < b ^ n * b := by simpa [pow_succ] using u.isLt
        exact Nat.div_lt_of_lt_mul (by linarith)
      rw [htop, mul_comm, Nat.add_comm]
      exact Nat.div_add_mod u.val (b ^ n)
  right_inv d := by
    ext j
    change ((∑ x : Fin q, (d x).val * b ^ x.val) / b ^ j.val) % b = (d j).val
    induction q with
    | zero => exact Fin.elim0 j
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hlow_lt : ∑ x : Fin n, (d x.castSucc).val * b ^ x.val < b ^ n :=
        sum_base_lt hb (fun x : Fin n => d x.castSucc)
      refine Fin.lastCases ?_ ?_ j
      · simp only [Fin.val_last]
        rw [add_comm, mul_comm, Nat.mul_add_div (pow_pos hb n), Nat.div_eq_of_lt hlow_lt, add_zero]
        exact Nat.mod_eq_of_lt (d (Fin.last n)).isLt
      · intro k
        simp only [Fin.val_castSucc]
        have hpow : b ^ n = b ^ k.val * b ^ (n - k.val) := by
          rw [← pow_add, Nat.add_sub_cancel' (le_of_lt k.isLt)]
        have hq : b ∣ b ^ (n - k.val) := dvd_pow_self b (by omega)
        have hmul_eq : (d (Fin.last n)).val * b ^ n =
            b ^ k.val * ((d (Fin.last n)).val * b ^ (n - k.val)) := by
          rw [hpow]; ring
        have hdiv :
            (∑ x : Fin n, (d x.castSucc).val * b ^ x.val + (d (Fin.last n)).val * b ^ n) / b ^ k.val =
              (∑ x : Fin n, (d x.castSucc).val * b ^ x.val) / b ^ k.val +
                (d (Fin.last n)).val * b ^ (n - k.val) := by
          rw [hmul_eq, add_comm, Nat.mul_add_div (pow_pos hb _), add_comm]
        rw [hdiv, Nat.add_mod]
        rcases hq with ⟨c, hc⟩
        have hmul_b : (d (Fin.last n)).val * b ^ (n - k.val) = b * ((d (Fin.last n)).val * c) := by
          rw [hc]; ring
        rw [hmul_b, Nat.mul_mod_right, add_zero, Nat.mod_mod]
        exact ih (fun x : Fin n => d x.castSucc) k

lemma pauliQ_isHermitian_local (q : ℕ) (u : Fin (4 ^ q)) : (pauliQ q u).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, pauliQ, Matrix.of_apply, star_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h1 := pauli1_isHermitian_local ⟨(u.val / 4 ^ j.val) % 4, Nat.mod_lt _ (by decide)⟩
  exact congr_fun (congr_fun h1 _) _

lemma pauliQ_mul_self (q : ℕ) (u : Fin (4 ^ q)) : pauliQ q u * pauliQ q u = 1 := by
  let e4 := finBasePowEquiv (b := 4) (by decide) q
  let e2 := finBasePowEquiv (b := 2) (by decide) q
  ext a b
  simp only [Matrix.mul_apply, pauliQ, Matrix.of_apply, Matrix.one_apply]
  change ∑ c : Fin (2 ^ q),
      (∏ j : Fin q, pauli1 (e4 u j) (e2 a j) (e2 c j)) *
        (∏ j : Fin q, pauli1 (e4 u j) (e2 c j) (e2 b j)) = _
  rw [← Equiv.sum_comp e2.symm]
  simp only [Equiv.apply_symm_apply, ← Finset.prod_mul_distrib]
  have hps := (Fintype.prod_sum (fun j (c : Fin 2) =>
    pauli1 (e4 u j) (e2 a j) c * pauli1 (e4 u j) c (e2 b j))).symm
  rw [hps]
  have hterm : ∀ j : Fin q,
      ∑ c : Fin 2, pauli1 (e4 u j) (e2 a j) c * pauli1 (e4 u j) c (e2 b j) =
      if e2 a j = e2 b j then 1 else 0 := by
    intro j
    have h1 := congr_fun (congr_fun (pauli1_mul_self (e4 u j)) (e2 a j)) (e2 b j)
    simpa [Matrix.mul_apply, Matrix.one_apply] using h1
  simp_rw [hterm]
  by_cases hab : a = b
  · subst hab; simp
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hab)]
    have hex : ∃ j : Fin q, e2 a j ≠ e2 b j := by
      by_contra hall
      apply hab; apply e2.injective; funext j
      by_contra hne; exact hall ⟨j, hne⟩
    rcases hex with ⟨j₀, hj₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

/-- `q`-qubit Pauli completeness / twirling identity:
`∑_{u : Fin (4^q)} pauliQ q u a b * pauliQ q u c d = if a = d ∧ b = c then 2^q else 0`. -/
lemma pauliQ_twirl_sum (q : ℕ) (a b c d : Fin (2 ^ q)) :
    ∑ u : Fin (4 ^ q), pauliQ q u a b * pauliQ q u c d =
      if a = d ∧ b = c then ((2 : ℂ) ^ q) else 0 := by
  let e4 := finBasePowEquiv (b := 4) (by decide) q
  let e2 := finBasePowEquiv (b := 2) (by decide) q
  change ∑ u : Fin (4 ^ q),
      (∏ j : Fin q, pauli1 (e4 u j) (e2 a j) (e2 b j)) *
        (∏ j : Fin q, pauli1 (e4 u j) (e2 c j) (e2 d j)) = _
  rw [← Equiv.sum_comp e4.symm]
  simp only [Equiv.apply_symm_apply, ← Finset.prod_mul_distrib]
  have hps := (Fintype.prod_sum (fun j (u : Fin 4) =>
    pauli1 u (e2 a j) (e2 b j) * pauli1 u (e2 c j) (e2 d j))).symm
  rw [hps]
  simp_rw [pauli1_twirl_sum]
  by_cases h : a = d ∧ b = c
  · rcases h with ⟨rfl, rfl⟩; simp
  · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h)]
    have hex : ∃ j : Fin q, ¬(e2 a j = e2 d j ∧ e2 b j = e2 c j) := by
      by_contra hall
      apply h
      constructor
      · apply e2.injective; funext j; by_contra hne; exact hall ⟨j, fun h' => hne h'.1⟩
      · apply e2.injective; funext j; by_contra hne; exact hall ⟨j, fun h' => hne h'.2⟩
    rcases hex with ⟨j₀, hj₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

/-- Pauli word operator on a subset `B ⊆ Λ` indexed by `w : B → Fin (4 ^ q)`. -/
def pauliWordOp {d q : ℕ} {Λ B : Finset (Site d)} (hB : B ⊆ Λ)
    (w : B → Fin (4 ^ q)) : Op d q Λ :=
  Matrix.of fun a b =>
    if ∀ i : Λ, i.1 ∉ B → a i = b i then
      ∏ x : B, pauliQ q (w x) (a ⟨x.1, hB x.2⟩) (b ⟨x.1, hB x.2⟩)
    else 0

lemma pauliWordOp_isHermitian {d q : ℕ} {Λ B : Finset (Site d)} (hB : B ⊆ Λ)
    (w : B → Fin (4 ^ q)) : (pauliWordOp hB w).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, pauliWordOp, Matrix.of_apply]
  by_cases h : ∀ i : Λ, i.1 ∉ B → a i = b i
  · have h' : ∀ i : Λ, i.1 ∉ B → b i = a i := fun i hi => (h i hi).symm
    rw [ite_eq_left_iff.mpr (fun hn => absurd h' hn),
      ite_eq_left_iff.mpr (fun hn => absurd h hn), star_prod]
    refine Finset.prod_congr rfl fun x _ => ?_
    have hx := pauliQ_isHermitian_local q (w x)
    exact congr_fun (congr_fun hx.eq (a ⟨x.1, hB x.2⟩)) (b ⟨x.1, hB x.2⟩)
  · have h' : ¬∀ i : Λ, i.1 ∉ B → b i = a i := fun h' => h fun i hi => (h' i hi).symm
    rw [ite_eq_right_iff.mpr (fun hn => absurd hn h'),
      ite_eq_right_iff.mpr (fun hn => absurd hn h), star_zero]

lemma pauliWordOp_zero {d q : ℕ} {Λ B : Finset (Site d)} (hB : B ⊆ Λ) :
    pauliWordOp hB (fun _ => (0 : Fin (4 ^ q))) = 1 := by
  let e2 := finBasePowEquiv (b := 2) (by decide) q
  have hp0 : ∀ a b : Fin (2 ^ q), pauliQ q 0 a b = if a = b then 1 else 0 := by
    intro a b
    have h0 : ∀ i j : Fin 2, pauli1 0 i j = if i = j then 1 else 0 := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [pauli1]
    have hent : pauliQ q 0 a b = ∏ j : Fin q, pauli1 0 (e2 a j) (e2 b j) := by
      simp only [pauliQ, Matrix.of_apply, Fin.val_zero, Nat.zero_div, Nat.zero_mod]
      rfl
    rw [hent]
    simp_rw [h0]
    by_cases hab : a = b
    · subst hab; simp
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hab)]
      have hex : ∃ j : Fin q, e2 a j ≠ e2 b j := by
        by_contra hall
        apply hab; apply e2.injective; funext j
        by_contra hne; exact hall ⟨j, hne⟩
      rcases hex with ⟨j₀, hj₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
  ext a b
  simp only [pauliWordOp, Matrix.of_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    simp [hp0]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hab)]
    split_ifs with hout
    · have hex : ∃ x : B, a ⟨x.1, hB x.2⟩ ≠ b ⟨x.1, hB x.2⟩ := by
        by_contra hall
        apply hab; funext i
        by_cases hi : i.1 ∈ B
        · by_contra hne; exact hall ⟨⟨i.1, hi⟩, hne⟩
        · exact hout i hi
      rcases hex with ⟨x₀, hx₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ x₀) (by simp [hp0, hx₀])
    · rfl

private def splitConfigEquiv {d q : ℕ} {Λ B : Finset (Site d)} (hB : B ⊆ Λ) :
    Config d q Λ ≃ Config d q B × Config d q (Λ \ B) where
  toFun c := (fun x => c ⟨x.1, hB x.2⟩, fun y => c ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)
  invFun p := mergeConfig p.1 p.2
  left_inv c := by ext i; simp only [mergeConfig]; split_ifs <;> rfl
  right_inv p := by
    ext x
    · simp [mergeConfig, x.2]
    · have hx : x.1 ∉ B := (Finset.mem_sdiff.mp x.2).2
      simp [mergeConfig, hx]

lemma pauliWordOp_mul_self {d q : ℕ} {Λ B : Finset (Site d)} (hB : B ⊆ Λ)
    (w : B → Fin (4 ^ q)) : pauliWordOp hB w * pauliWordOp hB w = 1 := by
  let se := splitConfigEquiv (q := q) hB
  ext a b
  simp only [Matrix.mul_apply, pauliWordOp, Matrix.of_apply, Matrix.one_apply]
  rw [← Equiv.sum_comp se.symm, Fintype.sum_prod_type]
  change ∑ cB : Config d q B, ∑ cOut : Config d q (Λ \ B),
      (if ∀ i : Λ, i.1 ∉ B → a i = mergeConfig cB cOut i then
        ∏ x : B, pauliQ q (w x) (a ⟨x.1, hB x.2⟩) (mergeConfig cB cOut ⟨x.1, hB x.2⟩) else 0) *
      (if ∀ i : Λ, i.1 ∉ B → mergeConfig cB cOut i = b i then
        ∏ x : B, pauliQ q (w x) (mergeConfig cB cOut ⟨x.1, hB x.2⟩) (b ⟨x.1, hB x.2⟩) else 0) = _
  by_cases hout : ∀ i : Λ, i.1 ∉ B → a i = b i
  · have hsum_out :
        ∑ cB : Config d q B, ∑ cOut : Config d q (Λ \ B),
          (if ∀ i : Λ, i.1 ∉ B → a i = mergeConfig cB cOut i then
            ∏ x : B, pauliQ q (w x) (a ⟨x.1, hB x.2⟩) (mergeConfig cB cOut ⟨x.1, hB x.2⟩) else 0) *
          (if ∀ i : Λ, i.1 ∉ B → mergeConfig cB cOut i = b i then
            ∏ x : B, pauliQ q (w x) (mergeConfig cB cOut ⟨x.1, hB x.2⟩) (b ⟨x.1, hB x.2⟩) else 0) =
        ∑ cB : Config d q B,
          (∏ x : B, pauliQ q (w x) (a ⟨x.1, hB x.2⟩) (cB x)) *
          (∏ x : B, pauliQ q (w x) (cB x) (b ⟨x.1, hB x.2⟩)) := by
      refine Finset.sum_congr rfl fun cB _ => ?_
      rw [Finset.sum_eq_single (se a).2]
      · have h1 : ∀ i : Λ, i.1 ∉ B → a i = mergeConfig cB (se a).2 i := by
          intro i hi; simp [mergeConfig, hi, se, splitConfigEquiv]
        have h2 : ∀ i : Λ, i.1 ∉ B → mergeConfig cB (se a).2 i = b i := by
          intro i hi; rw [← h1 i hi]; exact hout i hi
        rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
          ite_eq_left_iff.mpr (fun hn => absurd h2 hn)]
        congr 1
        · refine Finset.prod_congr rfl fun x _ =>
            congr_arg (pauliQ q (w x) (a ⟨x.1, hB x.2⟩)) (by simp [mergeConfig, x.2])
        · refine Finset.prod_congr rfl fun x _ =>
            congr_arg (fun c => pauliQ q (w x) c (b ⟨x.1, hB x.2⟩)) (by simp [mergeConfig, x.2])
      · intro cOut _ hne
        have hnot : ¬∀ i : Λ, i.1 ∉ B → a i = mergeConfig cB cOut i := by
          intro hall; apply hne; funext y
          have hy : y.1 ∉ B := (Finset.mem_sdiff.mp y.2).2
          have hEq := hall ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩ hy
          simpa [mergeConfig, hy, se, splitConfigEquiv] using hEq.symm
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hsum_out]
    simp_rw [← Finset.prod_mul_distrib]
    have hps := (Fintype.prod_sum (fun (x : B) (c : Fin (2 ^ q)) =>
      pauliQ q (w x) (a ⟨x.1, hB x.2⟩) c * pauliQ q (w x) c (b ⟨x.1, hB x.2⟩))).symm
    rw [hps]
    have hterm : ∀ x : B,
        ∑ c : Fin (2 ^ q), pauliQ q (w x) (a ⟨x.1, hB x.2⟩) c *
          pauliQ q (w x) c (b ⟨x.1, hB x.2⟩) =
        if a ⟨x.1, hB x.2⟩ = b ⟨x.1, hB x.2⟩ then 1 else 0 := by
      intro x
      have h1 := congr_fun (congr_fun (pauliQ_mul_self q (w x))
        (a ⟨x.1, hB x.2⟩)) (b ⟨x.1, hB x.2⟩)
      simpa [Matrix.mul_apply, Matrix.one_apply] using h1
    simp_rw [hterm]
    by_cases hab : a = b
    · subst hab; simp
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hab)]
      have hex : ∃ x : B, a ⟨x.1, hB x.2⟩ ≠ b ⟨x.1, hB x.2⟩ := by
        by_contra hall; apply hab; funext i
        by_cases hi : i.1 ∈ B
        · by_contra hne; exact hall ⟨⟨i.1, hi⟩, hne⟩
        · exact hout i hi
      rcases hex with ⟨x₀, hx₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ x₀)
        (ite_eq_right_iff.mpr fun h' => absurd h' hx₀)
  · have hne : a ≠ b := fun h => hout (fun i _ => by rw [h])
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
    refine Finset.sum_eq_zero fun cB _ => Finset.sum_eq_zero fun cOut _ => ?_
    by_cases h1 : ∀ i : Λ, i.1 ∉ B → a i = mergeConfig cB cOut i
    · have h2 : ¬∀ i : Λ, i.1 ∉ B → mergeConfig cB cOut i = b i := by
        intro h2; exact hout fun i hi => (h1 i hi).trans (h2 i hi)
      rw [ite_eq_right_iff.mpr (fun h => absurd h h2), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), zero_mul]

lemma pauliWordOp_isUnitary {d q : ℕ} {Λ B : Finset (Site d)} (hB : B ⊆ Λ)
    (w : B → Fin (4 ^ q)) : IsUnitaryMat (pauliWordOp hB w) := by
  have hH := (pauliWordOp_isHermitian hB w).eq
  have hsq := pauliWordOp_mul_self hB w
  exact ⟨by rw [hH, hsq], by rw [hH, hsq]⟩

/-- Every Pauli word on `B ⊆ Λ` commutes with every operator embedded from `Λ \ B`. -/
lemma pauliWordOp_comm_embedOp_sdiff {d q : ℕ} {Λ B : Finset (Site d)} (hB : B ⊆ Λ)
    (w : B → Fin (4 ^ q)) (K : Op d q (Λ \ B)) :
    pauliWordOp hB w * embedOp (Finset.sdiff_subset (s := Λ) (t := B)) K =
      embedOp (Finset.sdiff_subset (s := Λ) (t := B)) K * pauliWordOp hB w := by
  ext a b
  simp only [Matrix.mul_apply, pauliWordOp, embedOp, Matrix.of_apply]
  let cL : Config d q Λ := fun i => if i.1 ∈ B then b i else a i
  let cR : Config d q Λ := fun i => if i.1 ∈ B then a i else b i
  rw [Finset.sum_eq_single cL, Finset.sum_eq_single cR]
  · have hL1 : ∀ i : Λ, i.1 ∉ B → a i = cL i := fun i hi => by simp [cL, hi]
    have hL2 : ∀ i : Λ, i.1 ∉ Λ \ B → cL i = b i := fun i hi => by
      have hiB : i.1 ∈ B := by by_contra hnot; exact hi (Finset.mem_sdiff.mpr ⟨i.2, hnot⟩)
      simp [cL, hiB]
    have hR1 : ∀ i : Λ, i.1 ∉ Λ \ B → a i = cR i := fun i hi => by
      have hiB : i.1 ∈ B := by by_contra hnot; exact hi (Finset.mem_sdiff.mpr ⟨i.2, hnot⟩)
      simp [cR, hiB]
    have hR2 : ∀ i : Λ, i.1 ∉ B → cR i = b i := fun i hi => by simp [cR, hi]
    rw [ite_eq_left_iff.mpr (fun hn => absurd hL1 hn),
      ite_eq_left_iff.mpr (fun hn => absurd hL2 hn),
      ite_eq_left_iff.mpr (fun hn => absurd hR1 hn),
      ite_eq_left_iff.mpr (fun hn => absurd hR2 hn)]
    rw [mul_comm]
    congr 1
    · congr 1
      · funext x; have hx : x.1 ∉ B := (Finset.mem_sdiff.mp x.2).2; simp [cL, hx]
      · funext x; have hx : x.1 ∉ B := (Finset.mem_sdiff.mp x.2).2; simp [cR, hx]
    · refine Finset.prod_congr rfl fun x _ =>
        congr_arg₂ (pauliQ q (w x)) (by simp [cR, x.2]) (by simp [cL, x.2])
  · intro c _ hne
    by_cases h1 : ∀ i : Λ, i.1 ∉ Λ \ B → a i = c i
    · have h2 : ¬∀ i : Λ, i.1 ∉ B → c i = b i := by
        intro h2; apply hne; funext i
        by_cases hi : i.1 ∈ B
        · have hi' : i.1 ∉ Λ \ B := fun h => (Finset.mem_sdiff.mp h).2 hi
          simp [cR, hi, (h1 i hi').symm]
        · simp [cR, hi, h2 i hi]
      rw [ite_eq_right_iff.mpr (fun h => absurd h h2), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), zero_mul]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · intro c _ hne
    by_cases h1 : ∀ i : Λ, i.1 ∉ B → a i = c i
    · have h2 : ¬∀ i : Λ, i.1 ∉ Λ \ B → c i = b i := by
        intro h2; apply hne; funext i
        by_cases hi : i.1 ∈ B
        · have hi' : i.1 ∉ Λ \ B := fun h => (Finset.mem_sdiff.mp h).2 hi
          simp [cL, hi, h2 i hi']
        · simp [cL, hi, (h1 i hi).symm]
      rw [ite_eq_right_iff.mpr (fun h => absurd h h2), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), zero_mul]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- **Exact Pauli-word twirling identity:**
for any `B ⊆ Λ` and any `A : Op d q Λ`,
`4^{-q|B|} ∑_{w : B → Fin (4^q)} P_w A P_w = twirlOp B A`. -/
theorem twirlOp_eq_avg_pauliWord {d q : ℕ} {Λ B : Finset (Site d)} (hB : B ⊆ Λ)
    (A : Op d q Λ) :
    ((4 : ℂ) ^ (q * B.card))⁻¹ •
      ∑ w : B → Fin (4 ^ q), pauliWordOp hB w * A * pauliWordOp hB w =
    twirlOp B A := by
  let se := splitConfigEquiv (q := q) hB
  have hinter : Λ ∩ B = B := Finset.inter_eq_right.mpr hB
  ext a b
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, twirlOp, hinter, embedOp,
    partialTrace, Matrix.of_apply]
  have hentry : ∀ w : B → Fin (4 ^ q),
      (pauliWordOp hB w * A * pauliWordOp hB w) a b =
        ∑ cB : Config d q B, ∑ dB : Config d q B,
          (∏ x : B, pauliQ q (w x) (a ⟨x.1, hB x.2⟩) (cB x) *
            pauliQ q (w x) (dB x) (b ⟨x.1, hB x.2⟩)) *
          A (mergeConfig cB (se a).2) (mergeConfig dB (se b).2) := by
    intro w
    simp only [Matrix.mul_apply, pauliWordOp, Matrix.of_apply]
    simp_rw [Finset.sum_mul]
    rw [← Equiv.sum_comp se.symm, Fintype.sum_prod_type]
    change ∑ dB : Config d q B, ∑ dOut : Config d q (Λ \ B),
      ∑ c : Config d q Λ, _ = _
    have hinner : ∀ (dB : Config d q B),
        ∑ dOut : Config d q (Λ \ B), ∑ c : Config d q Λ,
          (if ∀ i : Λ, i.1 ∉ B → a i = c i then
            ∏ x : B, pauliQ q (w x) (a ⟨x.1, hB x.2⟩) (c ⟨x.1, hB x.2⟩) else 0) *
          A c (mergeConfig dB dOut) *
          (if ∀ i : Λ, i.1 ∉ B → mergeConfig dB dOut i = b i then
            ∏ x : B, pauliQ q (w x) (mergeConfig dB dOut ⟨x.1, hB x.2⟩) (b ⟨x.1, hB x.2⟩) else 0) =
        ∑ cB : Config d q B,
          (∏ x : B, pauliQ q (w x) (a ⟨x.1, hB x.2⟩) (cB x) *
            pauliQ q (w x) (dB x) (b ⟨x.1, hB x.2⟩)) *
          A (mergeConfig cB (se a).2) (mergeConfig dB (se b).2) := by
      intro dB
      rw [Finset.sum_eq_single (se b).2]
      · rw [← Equiv.sum_comp se.symm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun cB _ => ?_
        change ∑ cOut : Config d q (Λ \ B),
          (if ∀ i : Λ, i.1 ∉ B → a i = mergeConfig cB cOut i then
            ∏ x : B, pauliQ q (w x) (a ⟨x.1, hB x.2⟩) (mergeConfig cB cOut ⟨x.1, hB x.2⟩) else 0) *
          A (mergeConfig cB cOut) (mergeConfig dB (se b).2) *
          (if ∀ i : Λ, i.1 ∉ B → mergeConfig dB (se b).2 i = b i then
            ∏ x : B, pauliQ q (w x) (mergeConfig dB (se b).2 ⟨x.1, hB x.2⟩) (b ⟨x.1, hB x.2⟩) else 0) = _
        rw [Finset.sum_eq_single (se a).2]
        · have h1 : ∀ i : Λ, i.1 ∉ B → a i = mergeConfig cB (se a).2 i := by
            intro i hi; simp [mergeConfig, hi, se, splitConfigEquiv]
          have h2 : ∀ i : Λ, i.1 ∉ B → mergeConfig dB (se b).2 i = b i := by
            intro i hi; simp [mergeConfig, hi, se, splitConfigEquiv]
          rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
            ite_eq_left_iff.mpr (fun hn => absurd h2 hn), Finset.prod_mul_distrib]
          have hp1 : (∏ x : B, pauliQ q (w x) (a ⟨x.1, hB x.2⟩) (mergeConfig cB (se a).2 ⟨x.1, hB x.2⟩)) =
              ∏ x : B, pauliQ q (w x) (a ⟨x.1, hB x.2⟩) (cB x) :=
            Finset.prod_congr rfl fun x _ =>
              congr_arg (pauliQ q (w x) (a ⟨x.1, hB x.2⟩)) (by simp [mergeConfig, x.2])
          have hp2 : (∏ x : B, pauliQ q (w x) (mergeConfig dB (se b).2 ⟨x.1, hB x.2⟩) (b ⟨x.1, hB x.2⟩)) =
              ∏ x : B, pauliQ q (w x) (dB x) (b ⟨x.1, hB x.2⟩) :=
            Finset.prod_congr rfl fun x _ =>
              congr_arg (fun c => pauliQ q (w x) c (b ⟨x.1, hB x.2⟩)) (by simp [mergeConfig, x.2])
          rw [hp1, hp2]; ring
        · intro cOut _ hne
          have hnot : ¬∀ i : Λ, i.1 ∉ B → a i = mergeConfig cB cOut i := by
            intro hall; apply hne; funext y
            have hy : y.1 ∉ B := (Finset.mem_sdiff.mp y.2).2
            have hEq := hall ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩ hy
            simpa [mergeConfig, hy, se, splitConfigEquiv] using hEq.symm
          rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), zero_mul, zero_mul]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · intro dOut _ hne
        refine Finset.sum_eq_zero fun c _ => ?_
        have hnot : ¬∀ i : Λ, i.1 ∉ B → mergeConfig dB dOut i = b i := by
          intro hall; apply hne; funext y
          have hy : y.1 ∉ B := (Finset.mem_sdiff.mp y.2).2
          have hEq := hall ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩ hy
          simpa [mergeConfig, hy, se, splitConfigEquiv] using hEq
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    calc
      ∑ dB : Config d q B, ∑ dOut : Config d q (Λ \ B), ∑ c : Config d q Λ,
          (if ∀ i : Λ, i.1 ∉ B → a i = c i then
            ∏ x : B, pauliQ q (w x) (a ⟨x.1, hB x.2⟩) (c ⟨x.1, hB x.2⟩) else 0) *
          A c (mergeConfig dB dOut) *
          (if ∀ i : Λ, i.1 ∉ B → mergeConfig dB dOut i = b i then
            ∏ x : B, pauliQ q (w x) (mergeConfig dB dOut ⟨x.1, hB x.2⟩) (b ⟨x.1, hB x.2⟩) else 0)
        = ∑ dB : Config d q B, ∑ cB : Config d q B,
            (∏ x : B, pauliQ q (w x) (a ⟨x.1, hB x.2⟩) (cB x) *
              pauliQ q (w x) (dB x) (b ⟨x.1, hB x.2⟩)) *
            A (mergeConfig cB (se a).2) (mergeConfig dB (se b).2) :=
          Finset.sum_congr rfl fun dB _ => hinner dB
      _ = _ := Finset.sum_comm
  have hsum_step :
      ∑ w : B → Fin (4 ^ q), (pauliWordOp hB w * A * pauliWordOp hB w) a b =
        ∑ cB : Config d q B, ∑ dB : Config d q B,
          ∑ w : B → Fin (4 ^ q),
            (∏ x : B, pauliQ q (w x) (a ⟨x.1, hB x.2⟩) (cB x) *
              pauliQ q (w x) (dB x) (b ⟨x.1, hB x.2⟩)) *
            A (mergeConfig cB (se a).2) (mergeConfig dB (se b).2) := by
    calc
      ∑ w : B → Fin (4 ^ q), (pauliWordOp hB w * A * pauliWordOp hB w) a b
        = ∑ w : B → Fin (4 ^ q), ∑ cB : Config d q B, ∑ dB : Config d q B,
            (∏ x : B, pauliQ q (w x) (a ⟨x.1, hB x.2⟩) (cB x) *
              pauliQ q (w x) (dB x) (b ⟨x.1, hB x.2⟩)) *
            A (mergeConfig cB (se a).2) (mergeConfig dB (se b).2) :=
          Finset.sum_congr rfl fun w _ => hentry w
      _ = ∑ cB : Config d q B, ∑ w : B → Fin (4 ^ q), ∑ dB : Config d q B, _ := Finset.sum_comm
      _ = ∑ cB : Config d q B, ∑ dB : Config d q B, ∑ w : B → Fin (4 ^ q), _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hsum_step]
  have hsum_w : ∀ cB dB : Config d q B,
      ∑ w : B → Fin (4 ^ q),
        (∏ x : B, pauliQ q (w x) (a ⟨x.1, hB x.2⟩) (cB x) *
          pauliQ q (w x) (dB x) (b ⟨x.1, hB x.2⟩)) *
        A (mergeConfig cB (se a).2) (mergeConfig dB (se b).2) =
      (if (∀ x : B, a ⟨x.1, hB x.2⟩ = b ⟨x.1, hB x.2⟩) ∧ cB = dB then ((2 : ℂ) ^ (q * B.card)) else 0) *
        A (mergeConfig cB (se a).2) (mergeConfig dB (se b).2) := by
    intro cB dB
    rw [← Finset.sum_mul]
    congr 1
    have hps := (Fintype.prod_sum (fun (x : B) (u : Fin (4 ^ q)) =>
      pauliQ q u (a ⟨x.1, hB x.2⟩) (cB x) * pauliQ q u (dB x) (b ⟨x.1, hB x.2⟩))).symm
    rw [hps]
    simp_rw [pauliQ_twirl_sum]
    by_cases h : (∀ x : B, a ⟨x.1, hB x.2⟩ = b ⟨x.1, hB x.2⟩) ∧ cB = dB
    · rcases h with ⟨hab, rfl⟩
      rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨hab, rfl⟩ hn)]
      have hprod1 : ∀ x : B, (if a ⟨x.1, hB x.2⟩ = b ⟨x.1, hB x.2⟩ ∧ cB x = cB x then (2 : ℂ) ^ q else 0) = (2 : ℂ) ^ q :=
        fun x => ite_eq_left_iff.mpr (fun hn => absurd ⟨hab x, rfl⟩ hn)
      rw [Finset.prod_congr rfl fun x _ => hprod1 x]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      rw [← pow_mul]
    · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h)]
      have hex : ∃ x : B, ¬(a ⟨x.1, hB x.2⟩ = b ⟨x.1, hB x.2⟩ ∧ cB x = dB x) := by
        by_contra hall
        apply h
        refine ⟨fun x => ?_, ?_⟩
        · by_contra hne; exact hall ⟨x, fun h' => hne h'.1⟩
        · funext x; by_contra hne; exact hall ⟨x, fun h' => hne h'.2⟩
      rcases hex with ⟨x₀, hx₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ x₀)
        (ite_eq_right_iff.mpr fun h' => absurd h' hx₀)
  simp_rw [hsum_w]
  have hcond_iff : (∀ i : Λ, i.1 ∉ Λ \ B → a i = b i) ↔ (∀ x : B, a ⟨x.1, hB x.2⟩ = b ⟨x.1, hB x.2⟩) := by
    constructor
    · intro h x; exact h ⟨x.1, hB x.2⟩ (fun hx => (Finset.mem_sdiff.mp hx).2 x.2)
    · intro h i hi
      have hiB : i.1 ∈ B := by by_contra hnot; exact hi (Finset.mem_sdiff.mpr ⟨i.2, hnot⟩)
      exact h ⟨i.1, hiB⟩
  by_cases habB : ∀ x : B, a ⟨x.1, hB x.2⟩ = b ⟨x.1, hB x.2⟩
  · have hab_rhs : ∀ i : Λ, i.1 ∉ Λ \ B → a i = b i := hcond_iff.mpr habB
    rw [ite_eq_left_iff.mpr (fun hn => absurd hab_rhs hn)]
    have hdiag_sum :
        ∑ cB : Config d q B, ∑ dB : Config d q B,
          (if (∀ x : B, a ⟨x.1, hB x.2⟩ = b ⟨x.1, hB x.2⟩) ∧ cB = dB then (2 : ℂ) ^ (q * B.card) else 0) *
            A (mergeConfig cB (se a).2) (mergeConfig dB (se b).2) =
        (2 : ℂ) ^ (q * B.card) *
          ∑ cB : Config d q B,
            A (mergeConfig cB (se a).2) (mergeConfig cB (se b).2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun cB _ => ?_
      rw [Finset.sum_eq_single cB]
      · rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨habB, rfl⟩ hn)]
      · intro dB _ hne; rw [ite_eq_right_iff.mpr (fun h => absurd h.2 (Ne.symm hne)), zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hdiag_sum, ← mul_assoc]
    have hcoeff : ((4 : ℂ) ^ (q * B.card))⁻¹ * (2 : ℂ) ^ (q * B.card) = ((2 : ℂ) ^ (q * B.card))⁻¹ := by
      have h4 : (4 : ℂ) ^ (q * B.card) = (2 : ℂ) ^ (q * B.card) * (2 : ℂ) ^ (q * B.card) := by
        rw [← mul_pow]; norm_num
      have h2ne : (2 : ℂ) ^ (q * B.card) ≠ 0 := by positivity
      rw [h4]; field_simp [h2ne]
    rw [hcoeff]
    congr 1
    have hsdiff_eq : Λ \ (Λ \ B) = B := Finset.sdiff_sdiff_eq_self hB
    have hmem_sdiff : ∀ s : Site d, s ∈ Λ \ (Λ \ B) ↔ s ∈ B := fun s => by rw [hsdiff_eq]
    let eB : Config d q B ≃ Config d q (Λ \ (Λ \ B)) :=
      { toFun := fun f y => f ⟨y.1, (hmem_sdiff y.1).mp y.2⟩
        invFun := fun g x => g ⟨x.1, (hmem_sdiff x.1).mpr x.2⟩
        left_inv := fun _ => by funext x; rfl
        right_inv := fun _ => by funext y; rfl }
    rw [← Equiv.sum_comp eB.symm]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1 <;>
    · ext i
      simp only [mergeConfig, se, splitConfigEquiv]
      by_cases hi : i.1 ∈ B
      · have hi' : i.1 ∉ Λ \ B := fun h => (Finset.mem_sdiff.mp h).2 hi
        simp [hi, hi', eB]
      · have hi' : i.1 ∈ Λ \ B := Finset.mem_sdiff.mpr ⟨i.2, hi⟩
        simp [hi, hi']
  · have hab_rhs : ¬∀ i : Λ, i.1 ∉ Λ \ B → a i = b i := fun h => habB (hcond_iff.mp h)
    simp only [habB, hab_rhs, false_and, ite_false, zero_mul, Finset.sum_const_zero, mul_zero]

lemma twirlOp_isHermitian {d q : ℕ} {Λ B : Finset (Site d)} (hB : B ⊆ Λ)
    {A : Op d q Λ} (hA : A.IsHermitian) : (twirlOp B A).IsHermitian := by
  have hterm : ∀ w : B → Fin (4 ^ q), (pauliWordOp hB w * A * pauliWordOp hB w)ᴴ =
      pauliWordOp hB w * A * pauliWordOp hB w := fun w => by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (pauliWordOp_isHermitian hB w).eq,
      hA.eq, Matrix.mul_assoc]
  have hsum : (∑ w : B → Fin (4 ^ q), pauliWordOp hB w * A * pauliWordOp hB w)ᴴ =
      ∑ w : B → Fin (4 ^ q), pauliWordOp hB w * A * pauliWordOp hB w := by
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun w _ => hterm w
  have h4star : star (((4 : ℂ) ^ (q * B.card))⁻¹) = ((4 : ℂ) ^ (q * B.card))⁻¹ := by
    have : ((4 : ℂ) ^ (q * B.card))⁻¹ = ((((4 : ℝ) ^ (q * B.card))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.star_def, Complex.conj_ofReal]
  change (twirlOp B A)ᴴ = twirlOp B A
  rw [← twirlOp_eq_avg_pauliWord hB A, Matrix.conjTranspose_smul, h4star, hsum]

lemma twirlOp_posSemidef {d q : ℕ} {Λ B : Finset (Site d)} (hB : B ⊆ Λ)
    {A : Op d q Λ} (hA : A.PosSemidef) : (twirlOp B A).PosSemidef := by
  rw [← twirlOp_eq_avg_pauliWord hB A]
  have hsum : (∑ w : B → Fin (4 ^ q), pauliWordOp hB w * A * pauliWordOp hB w).PosSemidef := by
    refine posSemidef_sum Finset.univ _ fun w _ => ?_
    have hH := (pauliWordOp_isHermitian hB w).eq
    simpa [hH, Matrix.mul_assoc] using hA.mul_mul_conjTranspose_same (pauliWordOp hB w)
  have hcast : ((4 : ℂ) ^ (q * B.card))⁻¹ = ((((4 : ℝ) ^ (q * B.card))⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast]
  exact hsum.smul (by positivity)

lemma twirlOp_trace {d q : ℕ} {Λ B : Finset (Site d)} (hB : B ⊆ Λ) (A : Op d q Λ) :
    (twirlOp B A).trace = A.trace := by
  rw [← twirlOp_eq_avg_pauliWord hB A, Matrix.trace_smul, Matrix.trace_sum]
  have hterm : ∀ w : B → Fin (4 ^ q), (pauliWordOp hB w * A * pauliWordOp hB w).trace = A.trace := by
    intro w
    rw [Matrix.trace_mul_cycle, pauliWordOp_mul_self hB w, Matrix.one_mul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, smul_eq_mul]
  have h4 : (((4 ^ q) ^ B.card : ℕ) : ℂ) = (4 : ℂ) ^ (q * B.card) := by
    rw [← pow_mul]; push_cast; rfl
  rw [h4, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

lemma twirlOp_trace_mul_comm {d q : ℕ} {Λ B : Finset (Site d)} (hB : B ⊆ Λ)
    (A C : Op d q Λ) :
    (twirlOp B A * C).trace = (A * twirlOp B C).trace := by
  rw [← twirlOp_eq_avg_pauliWord hB A, ← twirlOp_eq_avg_pauliWord hB C,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  calc
    (pauliWordOp hB w * A * pauliWordOp hB w * C).trace
      = (pauliWordOp hB w * (A * (pauliWordOp hB w * C))).trace := by simp [Matrix.mul_assoc]
    _ = ((A * (pauliWordOp hB w * C)) * pauliWordOp hB w).trace := Matrix.trace_mul_comm _ _
    _ = (A * (pauliWordOp hB w * C * pauliWordOp hB w)).trace := by simp [Matrix.mul_assoc]

/-- **Exact operator-order twirl inequality `(eq:twirlorder)`:**
for every `A.PosSemidef` and `B ⊆ Λ`, `A ≤ 4^{q|B|} • twirlOp B A` (i.e., `A ≤ d_B² T_B(A)`). -/
theorem twirlOp_order_le {d q : ℕ} {Λ B : Finset (Site d)} (hB : B ⊆ Λ)
    {A : Op d q Λ} (hA : A.PosSemidef) :
    A ≤ (((4 : ℝ) ^ (q * B.card) : ℝ) : ℂ) • twirlOp B A := by
  rw [← twirlOp_eq_avg_pauliWord hB A, smul_smul]
  have hcancel : ((((4 : ℝ) ^ (q * B.card) : ℝ) : ℂ) * ((4 : ℂ) ^ (q * B.card))⁻¹) = 1 := by
    have : (((4 : ℝ) ^ (q * B.card) : ℝ) : ℂ) = (4 : ℂ) ^ (q * B.card) := by push_cast; rfl
    rw [this, mul_inv_cancel₀ (by positivity)]
  rw [hcancel, one_smul]
  rw [Matrix.le_iff]
  have hsplit :
      (∑ w : B → Fin (4 ^ q), pauliWordOp hB w * A * pauliWordOp hB w) - A =
        ∑ w ∈ Finset.univ.erase (fun _ : B => (0 : Fin (4 ^ q))),
          pauliWordOp hB w * A * pauliWordOp hB w := by
    have h0 := Finset.add_sum_erase Finset.univ
      (fun w : B → Fin (4 ^ q) => pauliWordOp hB w * A * pauliWordOp hB w)
      (Finset.mem_univ (fun _ : B => (0 : Fin (4 ^ q))))
    have hzero_term : pauliWordOp hB (fun _ : B => (0 : Fin (4 ^ q))) * A *
        pauliWordOp hB (fun _ : B => (0 : Fin (4 ^ q))) = A := by
      rw [pauliWordOp_zero hB, Matrix.one_mul, Matrix.mul_one]
    rw [hzero_term] at h0
    rw [← h0, add_sub_cancel_left]
  rw [hsplit]
  refine posSemidef_sum _ _ fun w _ => ?_
  have hH := (pauliWordOp_isHermitian hB w).eq
  simpa [hH, Matrix.mul_assoc] using hA.mul_mul_conjTranspose_same (pauliWordOp hB w)

lemma twirlOp_comm_pauliWord {d q : ℕ} {Λ B : Finset (Site d)} (hB : B ⊆ Λ)
    (w : B → Fin (4 ^ q)) (A : Op d q Λ) :
    pauliWordOp hB w * twirlOp B A = twirlOp B A * pauliWordOp hB w := by
  unfold twirlOp
  rw [Matrix.mul_smul, Matrix.smul_mul, pauliWordOp_comm_embedOp_sdiff hB w]

end PauliTwirling

/-! ### Section 3: Complete exterior-penalty deduction for Lemma 2.1 -/

section ExteriorPenalty

/-- **Lemma 2.1 Exterior Penalty Deduction (`(2.2) ⟹ (2.3)`):**
for any Hermitian `D`, positive definite state `ρ`, `ν : Op d q Λ`, `B ⊆ Λ`, `η ≥ 0`,
let `T = matLog ρ + D` and `W = T - twirlOp B T`.
If `trNorm ((T * P_w - P_w * T) * ρ) ≤ η` for every Pauli word `P_w` on `B`, then:
1. `trNorm (W * ρ) ≤ η`, and
2. Given textbook Klein monotonicity and quantum Pinsker, there exists Hermitian
   `K : Op d q (Λ \ B)` such that
   `trNorm (ν - gibbsState (D - embedOp Finset.sdiff_subset K)) ≤ trNorm (ν - ρ) + Real.sqrt (2 * (1 + 2 * (4 : ℝ) ^ (q * B.card)) * η)`. -/
theorem local_log_exterior_penalty {d q : ℕ} {Λ B : Finset (Site d)} (hB : B ⊆ Λ)
    (D ρ ν : Op d q Λ) (hD : D.IsHermitian) (hρ_pos : ρ.PosDef) (hρ_tr : ρ.trace = 1)
    {η : ℝ} (_hη : 0 ≤ η)
    (hcomm : ∀ w : B → Fin (4 ^ q),
      let T := matLog ρ + D
      let U := pauliWordOp hB w
      trNorm ((T * U - U * T) * ρ) ≤ η)
    (hKlein : ∀ (A₁ A₂ : Op d q Λ), A₁.IsHermitian → A₂.IsHermitian → A₁ ≤ A₂ →
      Complex.re (matExp A₁).trace ≤ Complex.re (matExp A₂).trace)
    (hPinsker : ∀ (ρ₁ σ₁ : Op d q Λ), IsState ρ₁ → σ₁.PosDef → σ₁.trace = 1 →
      (trNorm (ρ₁ - σ₁)) ^ 2 ≤ 2 * relEnt ρ₁ σ₁) :
    let T := matLog ρ + D
    let W := T - twirlOp B T
    trNorm (W * ρ) ≤ η ∧
    ∃ K : Op d q (Λ \ B), K.IsHermitian ∧
      trNorm (ν - gibbsState (D - embedOp Finset.sdiff_subset K)) ≤
        trNorm (ν - ρ) + Real.sqrt (2 * (1 + 2 * (4 : ℝ) ^ (q * B.card)) * η) := by
  intro T W
  have hT_herm : T.IsHermitian := (cfc_isHermitian_poly hρ_pos.isHermitian Real.log).add hD
  have hTB_herm : (twirlOp B T).IsHermitian := twirlOp_isHermitian hB hT_herm
  have hW_herm : W.IsHermitian := by
    show (T - twirlOp B T)ᴴ = T - twirlOp B T
    rw [Matrix.conjTranspose_sub, hT_herm.eq, hTB_herm.eq]
  have hW_avg :
      W * ρ = ((4 : ℂ) ^ (q * B.card))⁻¹ •
        ∑ w : B → Fin (4 ^ q),
          (-pauliWordOp hB w) * ((T * pauliWordOp hB w - pauliWordOp hB w * T) * ρ) := by
    have hterm : ∀ w : B → Fin (4 ^ q),
        (-pauliWordOp hB w) * ((T * pauliWordOp hB w - pauliWordOp hB w * T) * ρ) =
          (T - pauliWordOp hB w * T * pauliWordOp hB w) * ρ := by
      intro w
      let U := pauliWordOp hB w
      have hU2 : U * U = 1 := pauliWordOp_mul_self hB w
      calc
        (-U) * ((T * U - U * T) * ρ) = ((-U) * (T * U - U * T)) * ρ := by
          rw [Matrix.mul_assoc]
        _ = (-(U * (T * U) - U * (U * T))) * ρ := by
          rw [Matrix.neg_mul, Matrix.mul_sub]
        _ = (T - U * T * U) * ρ := by
          rw [← Matrix.mul_assoc U U T, hU2, Matrix.one_mul, neg_sub, Matrix.mul_assoc U T U]
    simp_rw [hterm, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    rw [← Matrix.smul_mul, smul_sub, twirlOp_eq_avg_pauliWord hB T]
    have h4 : (((4 ^ q) ^ B.card : ℕ) : ℂ) = (4 : ℂ) ^ (q * B.card) := by
      rw [← pow_mul]; push_cast; rfl
    have hnsmul : ((4 ^ q) ^ B.card) • T = (((4 ^ q) ^ B.card : ℕ) : ℂ) • T := by
      rw [Nat.cast_smul_eq_nsmul]
    rw [hnsmul, h4, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  have hWρ_le : trNorm (W * ρ) ≤ η := by
    rw [hW_avg, trNorm_smul]
    have hnorm_c : ‖(((4 : ℂ) ^ (q * B.card))⁻¹)‖ = ((4 : ℝ) ^ (q * B.card))⁻¹ := by
      rw [norm_inv, norm_pow]; norm_num
    rw [hnorm_c]
    have hsum_le :
        trNorm (∑ w : B → Fin (4 ^ q),
          (-pauliWordOp hB w) * ((T * pauliWordOp hB w - pauliWordOp hB w * T) * ρ)) ≤
        ∑ _w : B → Fin (4 ^ q), η := by
      refine (trNorm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
      have hnegU : IsUnitaryMat (-pauliWordOp hB w) := by
        have hU := pauliWordOp_isUnitary hB w
        exact ⟨by simp [Matrix.conjTranspose_neg, hU.1], by simp [Matrix.conjTranspose_neg, hU.2]⟩
      rw [trNorm_unitary_mul hnegU]
      exact hcomm w
    have hcard : (∑ _w : B → Fin (4 ^ q), η) = (4 : ℝ) ^ (q * B.card) * η := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
        Finset.prod_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      rw [← pow_mul]; push_cast; rfl
    calc
      ((4 : ℝ) ^ (q * B.card))⁻¹ * trNorm _
        ≤ ((4 : ℝ) ^ (q * B.card))⁻¹ * ((4 : ℝ) ^ (q * B.card) * η) :=
          mul_le_mul_of_nonneg_left (hcard ▸ hsum_le) (by positivity)
      _ = η := by
          rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  refine ⟨hWρ_le, ?_⟩
  let absW : Op d q Λ := cfc (fun u : ℝ => |u|) W
  let sgnW : Op d q Λ := cfc (fun u : ℝ => if 0 ≤ u then 1 else -1) W
  have habsW_herm : absW.IsHermitian := cfc_isHermitian_poly hW_herm abs
  have habsW_psd : absW.PosSemidef := cfc_posSemidef_of_nonneg hW_herm fun _ => abs_nonneg _
  have hsgnW_mul_W : sgnW * W = absW := by
    have h1 : sgnW * W = cfc (fun u : ℝ => (if 0 ≤ u then 1 else -1) * u) W := by
      conv_lhs => rw [← cfc_id_eq_poly hW_herm]
      exact cfc_mul_cfc_poly hW_herm _ _
    rw [h1]
    congr 1; ext u
    by_cases hu : 0 ≤ u
    · simp [hu, abs_of_nonneg hu]
    · simp [hu, abs_of_neg (not_le.mp hu)]
  have hsgnW_norm : opNorm sgnW ≤ 1 := by
    refine opNorm_cfc_le_poly hW_herm _ zero_le_one fun i => ?_
    split_ifs <;> norm_num
  have htr_absW_U : ∀ w : B → Fin (4 ^ q),
      Complex.re (absW * (pauliWordOp hB w * ρ * pauliWordOp hB w)).trace ≤ 2 * η := by
    intro w
    let U := pauliWordOp hB w
    have hWU_eq : W * U * ρ = U * (W * ρ) + (T * U - U * T) * ρ := by
      have hcomm_TB : U * twirlOp B T = twirlOp B T * U := twirlOp_comm_pauliWord hB w T
      have hcomm_W : W * U - U * W = T * U - U * T := by
        simp only [W, Matrix.sub_mul, Matrix.mul_sub, hcomm_TB]
        abel
      have h1 : W * U = U * W + (T * U - U * T) := by
        rw [← hcomm_W]; abel
      rw [h1, Matrix.add_mul, Matrix.mul_assoc]
    have hWU_norm : trNorm (W * U * ρ) ≤ 2 * η := by
      rw [hWU_eq]
      calc
        trNorm (U * (W * ρ) + (T * U - U * T) * ρ)
          ≤ trNorm (U * (W * ρ)) + trNorm ((T * U - U * T) * ρ) := trNorm_add_le _ _
        _ = trNorm (W * ρ) + trNorm ((T * U - U * T) * ρ) := by
            rw [trNorm_unitary_mul (pauliWordOp_isUnitary hB w)]
        _ ≤ η + η := add_le_add hWρ_le (hcomm w)
        _ = 2 * η := by ring
    have htr_rew : (absW * (U * ρ * U)).trace = ((U * sgnW) * (W * U * ρ)).trace := by
      rw [← hsgnW_mul_W]
      calc
        (sgnW * W * (U * ρ * U)).trace = ((sgnW * W * U * ρ) * U).trace := by
          simp [Matrix.mul_assoc]
        _ = (U * (sgnW * W * U * ρ)).trace := Matrix.trace_mul_comm _ _
        _ = ((U * sgnW) * (W * U * ρ)).trace := by simp [Matrix.mul_assoc]
    have hUsgn_norm : opNorm (U * sgnW) ≤ 1 := by
      have hU_op : opNorm U ≤ 1 := by
        unfold opNorm
        rw [Matrix.l2_opNorm_def]
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
        rw [one_mul]
        have hsq : ‖Matrix.toEuclideanLin U v‖ ^ 2 = ‖v‖ ^ 2 := by
          have hinner : inner ℂ (Matrix.toEuclideanLin U v) (Matrix.toEuclideanLin U v) = inner ℂ v v := by
            rw [inner_toEuclideanLin_adj]
            have hmul : Matrix.toEuclideanLin Uᴴ (Matrix.toEuclideanLin U v) =
                Matrix.toEuclideanLin (Uᴴ * U) v := by
              ext j; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
            rw [hmul, (pauliWordOp_isUnitary hB w).1]; simp
          have hre := congr_arg Complex.re hinner
          rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hre
          have h1 : ((‖Matrix.toEuclideanLin U v‖ : ℂ) ^ 2).re = ‖Matrix.toEuclideanLin U v‖ ^ 2 := by
            norm_cast
          have h2 : ((‖v‖ : ℂ) ^ 2).re = ‖v‖ ^ 2 := by norm_cast
          exact h1.symm.trans (hre.trans h2)
        have h1 := norm_nonneg (Matrix.toEuclideanLin U v)
        have h2 := norm_nonneg v
        have hdiff : (‖Matrix.toEuclideanLin U v‖ - ‖v‖) * (‖Matrix.toEuclideanLin U v‖ + ‖v‖) = 0 := by
          nlinarith
        by_contra hgt
        have hgt' : ‖v‖ < ‖Matrix.toEuclideanLin U v‖ := not_le.mp hgt
        have hpos : 0 < (‖Matrix.toEuclideanLin U v‖ - ‖v‖) * (‖Matrix.toEuclideanLin U v‖ + ‖v‖) :=
          mul_pos (by linarith) (by linarith)
        linarith
      calc
        opNorm (U * sgnW) ≤ opNorm U * opNorm sgnW := norm_mul_le U sgnW
        _ ≤ 1 * 1 := mul_le_mul hU_op hsgnW_norm (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    rw [htr_rew]
    calc
      Complex.re ((U * sgnW) * (W * U * ρ)).trace
        ≤ opNorm (U * sgnW) * trNorm (W * U * ρ) := trace_re_mul_le_opNorm_mul_trNorm _ _
      _ ≤ 1 * (2 * η) := mul_le_mul hUsgn_norm hWU_norm (trNorm_nonneg _) zero_le_one
      _ = 2 * η := one_mul _
  have htr_twirl_absW : Complex.re (ρ * twirlOp B absW).trace ≤ 2 * η := by
    rw [← twirlOp_trace_mul_comm hB ρ absW, Matrix.trace_mul_comm,
      ← twirlOp_eq_avg_pauliWord hB ρ, Matrix.mul_smul, Matrix.trace_smul,
      Finset.mul_sum, Matrix.trace_sum]
    have hcast : ((4 : ℂ) ^ (q * B.card))⁻¹ = ((((4 : ℝ) ^ (q * B.card))⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.re_sum]
    have hsum_le :
        ∑ w : B → Fin (4 ^ q), Complex.re (absW * (pauliWordOp hB w * ρ * pauliWordOp hB w)).trace ≤
          (4 : ℝ) ^ (q * B.card) * (2 * η) := by
      calc
        ∑ w : B → Fin (4 ^ q), Complex.re (absW * (pauliWordOp hB w * ρ * pauliWordOp hB w)).trace
          ≤ ∑ _w : B → Fin (4 ^ q), (2 * η) := Finset.sum_le_sum fun w _ => htr_absW_U w
        _ = (4 : ℝ) ^ (q * B.card) * (2 * η) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
              Finset.prod_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
            rw [← pow_mul]; push_cast; rfl
    calc
      ((4 : ℝ) ^ (q * B.card))⁻¹ * _
        ≤ ((4 : ℝ) ^ (q * B.card))⁻¹ * ((4 : ℝ) ^ (q * B.card) * (2 * η)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 2 * η := by rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  let dB2 : ℝ := (4 : ℝ) ^ (q * B.card)
  let K : Op d q (Λ \ B) :=
    ((2 : ℂ) ^ (q * (Λ ∩ B).card))⁻¹ •
      partialTrace (X := Λ \ B) (T - (dB2 : ℂ) • absW)
  have hK_embed : embedOp (Finset.sdiff_subset (s := Λ) (t := B)) K =
      twirlOp B T - (dB2 : ℂ) • twirlOp B absW := by
    have hpt_sub : ∀ A₁ A₂ : Op d q Λ,
        partialTrace (X := Λ \ B) (A₁ - A₂) =
          partialTrace (X := Λ \ B) A₁ - partialTrace (X := Λ \ B) A₂ := by
      intro A₁ A₂; ext a b; simp [partialTrace, Finset.sum_sub_distrib]
    have hpt_smul : ∀ (c : ℂ) (A₁ : Op d q Λ),
        partialTrace (X := Λ \ B) (c • A₁) = c • partialTrace (X := Λ \ B) A₁ := by
      intro c A₁; ext a b; simp [partialTrace, Finset.mul_sum]
    have hemb_sub : ∀ A₁ A₂ : Op d q (Λ \ B),
        embedOp (Finset.sdiff_subset (s := Λ) (t := B)) (A₁ - A₂) =
          embedOp Finset.sdiff_subset A₁ - embedOp Finset.sdiff_subset A₂ := by
      intro A₁ A₂; ext a b; simp only [embedOp, Matrix.of_apply, Matrix.sub_apply]; split_ifs <;> simp
    have hemb_smul : ∀ (c : ℂ) (A₁ : Op d q (Λ \ B)),
        embedOp (Finset.sdiff_subset (s := Λ) (t := B)) (c • A₁) =
          c • embedOp Finset.sdiff_subset A₁ := by
      intro c A₁; ext a b; simp only [embedOp, Matrix.of_apply, Matrix.smul_apply]; split_ifs <;> simp
    calc
      embedOp (Finset.sdiff_subset (s := Λ) (t := B)) K
        = ((2 : ℂ) ^ (q * (Λ ∩ B).card))⁻¹ •
            embedOp Finset.sdiff_subset (partialTrace (X := Λ \ B) T -
              (dB2 : ℂ) • partialTrace (X := Λ \ B) absW) := by
          simp only [K, hpt_sub, hpt_smul, hemb_smul]
      _ = ((2 : ℂ) ^ (q * (Λ ∩ B).card))⁻¹ • embedOp Finset.sdiff_subset (partialTrace (X := Λ \ B) T) -
            (dB2 : ℂ) • (((2 : ℂ) ^ (q * (Λ ∩ B).card))⁻¹ •
              embedOp Finset.sdiff_subset (partialTrace (X := Λ \ B) absW)) := by
          rw [hemb_sub, hemb_smul, smul_sub, smul_comm]
      _ = twirlOp B T - (dB2 : ℂ) • twirlOp B absW := rfl
  have hK_herm : K.IsHermitian := by
    have hembH : (embedOp (Finset.sdiff_subset (s := Λ) (t := B)) K).IsHermitian := by
      rw [hK_embed]
      show (twirlOp B T - (dB2 : ℂ) • twirlOp B absW)ᴴ = _
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal, hTB_herm.eq, (twirlOp_isHermitian hB habsW_herm).eq]
    ext a b
    let a' : Config d q Λ := fun i => if hi : i.1 ∈ Λ \ B then a ⟨i.1, hi⟩ else 0
    let b' : Config d q Λ := fun i => if hi : i.1 ∈ Λ \ B then b ⟨i.1, hi⟩ else 0
    have heq := congr_fun (congr_fun hembH.eq a') b'
    have hcond1 : ∀ i : Λ, i.1 ∉ Λ \ B → a' i = b' i := fun i hi => by
      simp only [a', b', dite_eq_right_iff.mpr (fun h => absurd h hi)]
    have hcond2 : ∀ i : Λ, i.1 ∉ Λ \ B → b' i = a' i := fun i hi => by
      simp only [a', b', dite_eq_right_iff.mpr (fun h => absurd h hi)]
    have ha_rest : (fun x : ↥(Λ \ B) => a' ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩) = a := by
      funext x
      change (if hi : x.1 ∈ Λ \ B then a ⟨x.1, hi⟩ else 0) = a x
      split_ifs with hi
      · rfl
      · exact absurd x.2 hi
    have hb_rest : (fun x : ↥(Λ \ B) => b' ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩) = b := by
      funext x
      change (if hi : x.1 ∈ Λ \ B then b ⟨x.1, hi⟩ else 0) = b x
      split_ifs with hi
      · rfl
      · exact absurd x.2 hi
    simp only [Matrix.conjTranspose_apply, embedOp, Matrix.of_apply] at heq
    rw [ite_eq_left_iff.mpr (fun hn => absurd hcond2 hn),
      ite_eq_left_iff.mpr (fun hn => absurd hcond1 hn), ha_rest, hb_rest] at heq
    exact heq
  refine ⟨K, hK_herm, ?_⟩
  let DK : Op d q Λ := D - embedOp (Finset.sdiff_subset (s := Λ) (t := B)) K
  have hDK_herm : DK.IsHermitian := by
    show (D - embedOp Finset.sdiff_subset K)ᴴ = D - embedOp Finset.sdiff_subset K
    rw [Matrix.conjTranspose_sub, hD.eq, hK_embed, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      hTB_herm.eq, (twirlOp_isHermitian hB habsW_herm).eq]
  have hnegDK_eq : -DK = matLog ρ - (W + (dB2 : ℂ) • twirlOp B absW) := by
    simp only [DK, hK_embed, W, T]
    abel
  have hnegDK_le : -DK ≤ matLog ρ := by
    rw [hnegDK_eq, Matrix.le_iff]
    have hdiff : matLog ρ - (matLog ρ - (W + (dB2 : ℂ) • twirlOp B absW)) =
        (W + absW) + ((dB2 : ℂ) • twirlOp B absW - absW) := by abel
    rw [hdiff]
    have h1 : (W + absW).PosSemidef := by
      have hsum_cfc : W + absW = cfc (fun u : ℝ => u + |u|) W := by
        rw [cfc_add_poly hW_herm, cfc_id_eq_poly hW_herm]
      rw [hsum_cfc]
      exact cfc_posSemidef_of_nonneg hW_herm fun i => by linarith [neg_abs_le (hW_herm.eigenvalues i)]
    have h2 : ((dB2 : ℂ) • twirlOp B absW - absW).PosSemidef :=
      Matrix.le_iff.mp (twirlOp_order_le hB habsW_psd)
    exact h1.add h2
  have hZ_le_one : Complex.re (matExp (-DK)).trace ≤ 1 := by
    have hnegDK_herm : (-DK).IsHermitian := by
      show (-DK)ᴴ = -DK; rw [Matrix.conjTranspose_neg, hDK_herm.eq]
    have hklein := hKlein (-DK) (matLog ρ) hnegDK_herm
      (cfc_isHermitian_poly hρ_pos.isHermitian Real.log) hnegDK_le
    rw [matExp_matLog_eq_self hρ_pos, hρ_tr, Complex.one_re] at hklein
    exact hklein
  have : Nonempty (Config d q Λ) := ⟨fun _ => 0⟩
  obtain ⟨hZ_pos, hσ_pos, hσ_tr, hσ_log⟩ := gibbsState_posDef_and_log hDK_herm
  have hlogZ_nonpos : Real.log (Complex.re (matExp (-DK)).trace) ≤ 0 :=
    Real.log_nonpos hZ_pos.le hZ_le_one
  have hrelEnt_le : relEnt ρ (gibbsState DK) ≤ (1 + 2 * dB2) * η := by
    unfold relEnt
    rw [hσ_log]
    have hdiff_log : matLog ρ - (-DK - (Real.log (Complex.re (matExp (-DK)).trace) : ℂ) • 1) =
        W + (dB2 : ℂ) • twirlOp B absW + (Real.log (Complex.re (matExp (-DK)).trace) : ℂ) • 1 := by
      rw [hnegDK_eq]; abel
    rw [hdiff_log, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
      Complex.add_re, Complex.add_re]
    have htr1 : Complex.re (ρ * W).trace ≤ η := by
      rw [Matrix.trace_mul_comm]
      have h1_op : opNorm (1 : Op d q Λ) ≤ 1 := by
        unfold opNorm; rw [Matrix.l2_opNorm_def]
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
      have h := trace_re_mul_le_opNorm_mul_trNorm (1 : Op d q Λ) (W * ρ)
      rw [Matrix.one_mul] at h
      exact h.trans ((mul_le_mul_of_nonneg_right h1_op (trNorm_nonneg _)).trans (by simpa using hWρ_le))
    have htr2 : Complex.re (ρ * ((dB2 : ℂ) • twirlOp B absW)).trace ≤ 2 * dB2 * η := by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hdB2_nn : 0 ≤ dB2 := by positivity
      nlinarith [htr_twirl_absW]
    have htr3 : Complex.re (ρ * ((Real.log (Complex.re (matExp (-DK)).trace) : ℂ) • 1)).trace ≤ 0 := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hρ_tr, smul_eq_mul, mul_one,
        Complex.ofReal_re]
      exact hlogZ_nonpos
    linarith
  have hpinsk := hPinsker ρ (gibbsState DK) ⟨hρ_pos.posSemidef, hρ_tr⟩ hσ_pos hσ_tr
  have htr_ρσ : trNorm (ρ - gibbsState DK) ≤ Real.sqrt (2 * (1 + 2 * dB2) * η) := by
    have hsq : (trNorm (ρ - gibbsState DK)) ^ 2 ≤ 2 * (1 + 2 * dB2) * η := by linarith
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (trNorm_nonneg _)] at hsqrt
  have htri : trNorm (ν - gibbsState DK) ≤ trNorm (ν - ρ) + trNorm (ρ - gibbsState DK) := by
    have : ν - gibbsState DK = (ν - ρ) + (ρ - gibbsState DK) := by abel
    rw [this]
    exact trNorm_add_le _ _
  linarith

end ExteriorPenalty

end QuantumThermalization
