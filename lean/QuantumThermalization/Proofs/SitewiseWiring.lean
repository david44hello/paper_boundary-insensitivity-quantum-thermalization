-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Core.SitewiseCKGMatrix
public import QuantumThermalization.Defs.GaussianCKG

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Tactic.Ring

/-!
# Sitewise CKG Stationarity, Detailed Balance, and Trace-Duality Wiring (§1.1)

Connects the concrete finite-dimensional matrix CKG definitions in
`QuantumThermalization.Defs.GaussianCKG` (`matExp`, `gibbsState`, `ckgR_op`, `ckgHc_op`,
`ckgLStarCoupling`, `ckgLHeisCoupling`, `ckgLStarSite`, `ckgLHeisSite`, `onSitePauli`)
to the proved sitewise engine in `QuantumThermalization.Core.SitewiseCKGMatrix`:
1. `matExp_diagonal` and `matExp_neg_eq_gibbsUnnorm`: `NormedSpace.exp (-D) = gibbsUnnorm hD`;
2. `ckgLStarCoupling_eq_schrodingerOp`: exact equality of `ckgLStarCoupling` and `schrodingerOp`;
3. `trace_mul_ckgLHeisCoupling_eq`: exact trace duality
   `Tr(ρ * ckgLHeisCoupling D u O) = Tr(ckgLStarCoupling D u ρ * O)`;
4. `proof_core_sitewise_ckg_stationarity_and_detailed_balance`:
   `ckgLStarCoupling D u (gibbsState D) = 0` and
   `∀ O, (gibbsState D * ckgLHeisCoupling D u O).trace = 0`
   for EVERY finite Hermitian `D` (including arbitrary exterior perturbations `D + K`) and
   EVERY Hermitian jump `u`;
5. `onSitePauli_isHermitian`, `ckgLStarSite_gibbsState_eq_zero`, and
   `trace_gibbsState_mul_ckgLHeisSite_eq_zero`.
-/

@[expose] public section

open Finset
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

namespace QuantumThermalization

section MatExpSpectral

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Matrix exponential of a diagonal complex matrix is the diagonal of `Complex.exp`. -/
theorem matExp_diagonal (d : n → ℂ) :
    matExp (Matrix.diagonal d) = Matrix.diagonal (fun i => Complex.exp (d i)) := by
  unfold matExp
  rw [Matrix.exp_diagonal, Pi.exp_def]
  simp [Complex.exp_eq_exp_ℂ]

/-- For any Hermitian matrix `D`, `matExp (-D) = gibbsUnnorm hD = U * diag(exp(-λ_i)) * Uᴴ`. -/
theorem matExp_neg_eq_gibbsUnnorm {D : Matrix n n ℂ} (hD : D.IsHermitian) :
    matExp (-D) = gibbsUnnorm hD := by
  let U : Matrix n n ℂ := (hD.eigenvectorUnitary : Matrix n n ℂ)
  have hUUh : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hD.eigenvectorUnitary
  have hUhU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hD.eigenvectorUnitary
  let uU : (Matrix n n ℂ)ˣ := ⟨U, Uᴴ, hUUh, hUhU⟩
  have hnegD :
      -D = (uU : Matrix n n ℂ) *
        Matrix.diagonal (fun i => (-(hD.eigenvalues i) : ℂ)) * (↑(uU⁻¹) : Matrix n n ℂ) := by
    have hspec : D = U * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
        using hD.spectral_theorem
    have hdiag_neg :
        -(Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ))) =
          Matrix.diagonal (fun i => (-(hD.eigenvalues i) : ℂ)) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    calc
      -D = -(U * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) * Uᴴ) :=
            congr_arg Neg.neg hspec
      _ = U * (-(Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)))) * Uᴴ := by
            rw [← Matrix.neg_mul, ← Matrix.mul_neg]
      _ = (uU : Matrix n n ℂ) * Matrix.diagonal (fun i => (-(hD.eigenvalues i) : ℂ)) *
            (↑(uU⁻¹) : Matrix n n ℂ) := by
            rw [hdiag_neg]; rfl
  unfold matExp gibbsUnnorm fromEig
  rw [hnegD, Matrix.exp_units_conj]
  change U * matExp (Matrix.diagonal (fun i => (-(hD.eigenvalues i) : ℂ))) * Uᴴ = _
  rw [matExp_diagonal]
  have hdiag_eq :
      (fun i : n => Complex.exp (-(hD.eigenvalues i : ℂ))) =
        fun i : n => (Real.exp (-(hD.eigenvalues i)) : ℂ) := by
    ext i
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
  rw [hdiag_eq]

end MatExpSpectral

section SitewiseBridge

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma ckgR_op_eq_lossOp {D : Matrix n n ℂ} (hD : D.IsHermitian) (u : Matrix n n ℂ) :
    ckgR_op D u = lossOp hD ckgFilterConst u := by
  have hUhU : (hD.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hD.eigenvectorUnitary : Matrix n n ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hD.eigenvectorUnitary
  unfold ckgR_op ckgJumpHeisMap lossOp fromEig toEig
  simp only [hD, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_one, hUhU]
  congr 2
  ext i l
  simp only [Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma ckgHc_op_eq_cohOp {D : Matrix n n ℂ} (hD : D.IsHermitian) (u : Matrix n n ℂ) :
    ckgHc_op D u = cohOp hD ckgFilterConst u := by
  unfold ckgHc_op adFunc cohOp fromEig
  simp only [hD, ↓reduceDIte]
  rw [ckgR_op_eq_lossOp hD u, ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext i j
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, toEig]
  ring

lemma ckgLStarCoupling_eq_schrodingerOp {D : Matrix n n ℂ} (hD : D.IsHermitian)
    (u ρ : Matrix n n ℂ) :
    ckgLStarCoupling D u ρ = schrodingerOp hD ckgFilterConst u ρ := by
  unfold ckgLStarCoupling schrodingerOp
  simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [ckgHc_op_eq_cohOp hD u, ckgR_op_eq_lossOp hD u]
  have hjump : ckgJumpMap D u ρ =
      fromEig hD (Matrix.of fun i j =>
        ∑ k : n, ∑ l : n,
          (ckgOverlap ckgFilterConst (hD.eigenvalues i - hD.eigenvalues k)
            (hD.eigenvalues j - hD.eigenvalues l) : ℂ) *
          toEig hD u i k * toEig hD ρ k l * star (toEig hD u j l)) := by
    unfold ckgJumpMap fromEig toEig
    simp only [hD, ↓reduceDIte]
    rfl
  rw [hjump]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Exact trace duality between `ckgLHeisCoupling` and `ckgLStarCoupling` for every
Hermitian `D` and arbitrary coupling `u` and matrices `ρ, O`. -/
theorem trace_mul_ckgLHeisCoupling_eq {D : Matrix n n ℂ} (hD : D.IsHermitian)
    (u ρ O : Matrix n n ℂ) :
    (ρ * ckgLHeisCoupling D u O).trace = (ckgLStarCoupling D u ρ * O).trace := by
  unfold ckgLHeisCoupling ckgLStarCoupling
  simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
  have hcomm :
      (ρ * (Complex.I • (ckgHc_op D u * O - O * ckgHc_op D u))).trace =
        ((-Complex.I • (ckgHc_op D u * ρ - ρ * ckgHc_op D u)) * O).trace := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
    have h1 : (ρ * (O * ckgHc_op D u)).trace = (ckgHc_op D u * ρ * O).trace := by
      calc
        (ρ * (O * ckgHc_op D u)).trace = ((ρ * O) * ckgHc_op D u).trace := by
          rw [Matrix.mul_assoc]
        _ = (ckgHc_op D u * (ρ * O)).trace := Matrix.trace_mul_comm (ρ * O) (ckgHc_op D u)
        _ = (ckgHc_op D u * ρ * O).trace := by rw [Matrix.mul_assoc]
    have h2 : (ρ * (ckgHc_op D u * O)).trace = (ρ * ckgHc_op D u * O).trace := by
      rw [Matrix.mul_assoc]
    rw [h1, h2]
    ring
  have hanti :
      (ρ * (-(1 / 2 : ℂ) • (ckgR_op D u * O + O * ckgR_op D u))).trace =
        ((-(1 / 2 : ℂ) • (ckgR_op D u * ρ + ρ * ckgR_op D u)) * O).trace := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
    have h1 : (ρ * (O * ckgR_op D u)).trace = (ckgR_op D u * ρ * O).trace := by
      calc
        (ρ * (O * ckgR_op D u)).trace = ((ρ * O) * ckgR_op D u).trace := by
          rw [Matrix.mul_assoc]
        _ = (ckgR_op D u * (ρ * O)).trace := Matrix.trace_mul_comm (ρ * O) (ckgR_op D u)
        _ = (ckgR_op D u * ρ * O).trace := by rw [Matrix.mul_assoc]
    have h2 : (ρ * (ckgR_op D u * O)).trace = (ρ * ckgR_op D u * O).trace := by
      rw [Matrix.mul_assoc]
    rw [h1, h2]
    ring
  have hjump :
      (ρ * ckgJumpHeisMap D u O).trace = (ckgJumpMap D u ρ * O).trace := by
    rw [← trace_toEig hD (ρ * ckgJumpHeisMap D u O), toEig_mul,
      ← trace_toEig hD (ckgJumpMap D u ρ * O), toEig_mul]
    have h1 : toEig hD (ckgJumpHeisMap D u O) =
        Matrix.of fun i l =>
          ∑ j : n, ∑ k : n,
            (ckgOverlap ckgFilterConst (hD.eigenvalues j - hD.eigenvalues i)
              (hD.eigenvalues k - hD.eigenvalues l) : ℂ) *
            star (toEig hD u j i) * toEig hD O j k * toEig hD u k l := by
      unfold ckgJumpHeisMap
      simp only [hD, ↓reduceDIte]
      exact toEig_fromEig hD _
    have h2 : toEig hD (ckgJumpMap D u ρ) =
        Matrix.of fun i l =>
          ∑ j : n, ∑ k : n,
            (ckgOverlap ckgFilterConst (hD.eigenvalues i - hD.eigenvalues j)
              (hD.eigenvalues l - hD.eigenvalues k) : ℂ) *
            toEig hD u i j * toEig hD ρ j k * star (toEig hD u l k) := by
      unfold ckgJumpMap
      simp only [hD, ↓reduceDIte]
      exact toEig_fromEig hD _
    rw [h1, h2]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
      Finset.mul_sum, Finset.sum_mul]
    -- Reorder `(l, i, j, k)` on LHS to match `(k, j, l, i)` on RHS
    let f : (n × n) × (n × n) → ℂ := fun p =>
      let l := p.1.1; let i := p.1.2; let j := p.2.1; let k := p.2.2
      toEig hD ρ l i *
        ((ckgOverlap ckgFilterConst (hD.eigenvalues j - hD.eigenvalues i)
          (hD.eigenvalues k - hD.eigenvalues l) : ℂ) *
        star (toEig hD u j i) * toEig hD O j k * toEig hD u k l)
    have hlhs :
        ∑ l : n, ∑ i : n, ∑ j : n, ∑ k : n,
          toEig hD ρ l i *
            ((ckgOverlap ckgFilterConst (hD.eigenvalues j - hD.eigenvalues i)
              (hD.eigenvalues k - hD.eigenvalues l) : ℂ) *
            star (toEig hD u j i) * toEig hD O j k * toEig hD u k l) =
          ∑ p : (n × n) × (n × n), f p := by
      rw [Fintype.sum_prod_type (fun p : (n × n) × (n × n) => f p), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type]
    have hrhs :
        ∑ k : n, ∑ j : n, ∑ l : n, ∑ i : n,
          (ckgOverlap ckgFilterConst (hD.eigenvalues k - hD.eigenvalues l)
            (hD.eigenvalues j - hD.eigenvalues i) : ℂ) *
          toEig hD u k l * toEig hD ρ l i * star (toEig hD u j i) * toEig hD O j k =
          ∑ p : (n × n) × (n × n), f (Equiv.prodComm (n × n) (n × n) p) := by
      rw [Fintype.sum_prod_type (fun p : (n × n) × (n × n) => f (Equiv.prodComm (n × n) (n × n) p)),
        Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
      dsimp only [f, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
      have hsym :
          ckgOverlap ckgFilterConst (hD.eigenvalues k - hD.eigenvalues l)
            (hD.eigenvalues j - hD.eigenvalues i) =
          ckgOverlap ckgFilterConst (hD.eigenvalues j - hD.eigenvalues i)
            (hD.eigenvalues k - hD.eigenvalues l) := by
        unfold ckgOverlap
        exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => by ring)
      rw [hsym]
      ring
    rw [hlhs, hrhs]
    exact (Equiv.sum_comp (Equiv.prodComm (n × n) (n × n)) f).symm
  rw [hcomm, hanti, hjump]

/-- For any Hermitian matrix `D` and complex scalar `w`,
`matExp (w • D) = fromEig hD (diag (exp (w * λ_i)))`. -/
theorem matExp_smul_eq_fromEig {D : Matrix n n ℂ} (hD : D.IsHermitian) (w : ℂ) :
    matExp (w • D) =
      fromEig hD (Matrix.diagonal (fun i => Complex.exp (w * (hD.eigenvalues i : ℂ)))) := by
  let U : Matrix n n ℂ := (hD.eigenvectorUnitary : Matrix n n ℂ)
  have hUUh : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hD.eigenvectorUnitary
  have hUhU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hD.eigenvectorUnitary
  let uU : (Matrix n n ℂ)ˣ := ⟨U, Uᴴ, hUUh, hUhU⟩
  have hwD :
      w • D = (uU : Matrix n n ℂ) *
        Matrix.diagonal (fun i => w * (hD.eigenvalues i : ℂ)) * (↑(uU⁻¹) : Matrix n n ℂ) := by
    have hspec : D = U * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
        using hD.spectral_theorem
    have hdiag_smul :
        w • (Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ))) =
          Matrix.diagonal (fun i => w * (hD.eigenvalues i : ℂ)) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    calc
      w • D = w • (U * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) * Uᴴ) :=
            congr_arg (w • ·) hspec
      _ = U * (w • Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ))) * Uᴴ := by
            rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      _ = (uU : Matrix n n ℂ) * Matrix.diagonal (fun i => w * (hD.eigenvalues i : ℂ)) *
            (↑(uU⁻¹) : Matrix n n ℂ) := by
            rw [hdiag_smul]; rfl
  unfold matExp fromEig
  rw [hwD, Matrix.exp_units_conj]
  change U * matExp (Matrix.diagonal (fun i => w * (hD.eigenvalues i : ℂ))) * Uᴴ = _
  rw [matExp_diagonal]

/-- Complex-time conjugation `alphaConj D w M` coincides with `alphaOp hD w M`. -/
theorem alphaConj_eq_alphaOp {D : Matrix n n ℂ} (hD : D.IsHermitian) (w : ℂ) (M : Matrix n n ℂ) :
    alphaConj D w M = alphaOp hD w M := by
  have h1 : matExp (w • D) =
      fromEig hD (Matrix.diagonal (fun i => Complex.exp (w * (hD.eigenvalues i : ℂ)))) :=
    matExp_smul_eq_fromEig hD w
  have h2 : matExp ((-w) • D) =
      fromEig hD (Matrix.diagonal (fun i => Complex.exp (-(w * (hD.eigenvalues i : ℂ))))) := by
    simpa [neg_mul] using matExp_smul_eq_fromEig hD (-w)
  unfold alphaConj alphaOp
  rw [h1, h2]
  have hto : toEig hD (fromEig hD (Matrix.diagonal fun i => Complex.exp (w * ↑(hD.eigenvalues i))) *
      M * fromEig hD (Matrix.diagonal fun i => Complex.exp (-(w * ↑(hD.eigenvalues i))))) =
      Matrix.of fun i j => Complex.exp (w * ((hD.eigenvalues i - hD.eigenvalues j : ℝ) : ℂ)) *
        toEig hD M i j := by
    rw [toEig_mul, toEig_mul, toEig_fromEig, toEig_fromEig]
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
      ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rw [mul_assoc, mul_comm (toEig hD M i j), ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [← fromEig_toEig hD (_ * M * _), hto]

/-- Spectral representation of `gibbsState D` as `cfc (fun x => Z⁻¹ * exp (-x)) D`. -/
lemma gibbsState_eq_cfc {D : Matrix n n ℂ} (hD : D.IsHermitian) [Nonempty n] :
    ∃ Z : ℝ, 0 < Z ∧
      (matExp (-D)).trace = (Z : ℂ) ∧
      gibbsState D = cfc (fun x : ℝ => Z⁻¹ * Real.exp (-x)) D := by
  refine ⟨∑ i : n, Real.exp (-hD.eigenvalues i),
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty, ?_, ?_⟩
  · rw [matExp_neg_eq_gibbsUnnorm hD]
    unfold gibbsUnnorm fromEig
    rw [Matrix.trace_mul_cycle, ← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self,
      Matrix.one_mul, Matrix.trace_diagonal]
    push_cast; rfl
  · unfold gibbsState
    rw [matExp_neg_eq_gibbsUnnorm hD, hD.cfc_eq]
    have htr : (gibbsUnnorm hD).trace = ((∑ i : n, Real.exp (-hD.eigenvalues i) : ℝ) : ℂ) := by
      unfold gibbsUnnorm fromEig
      rw [Matrix.trace_mul_cycle, ← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self,
        Matrix.one_mul, Matrix.trace_diagonal]
      push_cast; rfl
    rw [htr]
    unfold gibbsUnnorm fromEig Matrix.IsHermitian.cfc
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]

/-- Composition of `cfc f` with `gibbsState D = cfc g D` in the eigenbasis of `hD`. -/
lemma cfc_gibbsState_eq_fromEig {D : Matrix n n ℂ} (hD : D.IsHermitian) [Nonempty n]
    (Z : ℝ) (hZ : gibbsState D = cfc (fun x : ℝ => Z⁻¹ * Real.exp (-x)) D)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.range fun i : n => Z⁻¹ * Real.exp (-hD.eigenvalues i))) :
    cfc f (gibbsState D) =
      fromEig hD (Matrix.diagonal (fun i => (f (Z⁻¹ * Real.exp (-hD.eigenvalues i)) : ℂ))) := by
  let g : ℝ → ℝ := fun x => Z⁻¹ * Real.exp (-x)
  have hg_cont : ContinuousOn g (spectrum ℝ D) :=
    (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).continuousOn
  have hspec_img : g '' spectrum ℝ D ⊆ Set.range fun i : n => g (hD.eigenvalues i) := by
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    rw [hD.spectrum_real_eq_range_eigenvalues] at hx
    rcases hx with ⟨i, rfl⟩
    exact ⟨i, rfl⟩
  rw [hZ, ← cfc_comp (g := f) (f := g) (a := D) (hg := hf.mono hspec_img) (hf := hg_cont)
    (ha := hD.isSelfAdjoint), hD.cfc_eq]
  unfold Matrix.IsHermitian.cfc fromEig
  simp [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def, g]

/-- `ckgBCoupling D u v z (gibbsPurif D) = 0` for every finite Hermitian `D`,
every coupling `u`, and all `v, z : ℝ`. -/
theorem ckgBCoupling_gibbsPurif_eq_zero {D : Matrix n n ℂ} (hD : D.IsHermitian)
    (u : Matrix n n ℂ) (v z : ℝ) :
    ckgBCoupling D u v z (gibbsPurif D) = 0 := by
  by_cases hn : Nonempty n
  · obtain ⟨Z, hZpos, _, hσ⟩ := gibbsState_eq_cfc hD
    have hpurif : gibbsPurif D = ((Real.sqrt Z⁻¹ : ℝ) : ℂ) • gibbsSqrtUnnorm hD := by
      unfold gibbsPurif
      rw [cfc_gibbsState_eq_fromEig hD Z hσ Real.sqrt Real.continuous_sqrt.continuousOn]
      unfold gibbsSqrtUnnorm fromEig
      dsimp only
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
        rw [Real.sqrt_mul (inv_nonneg.mpr hZpos.le), Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul,
          Complex.ofReal_mul]
        congr 2; congr 1; ring
      · simp [hij]
    rw [hpurif, map_smul]
    have hB : ckgBCoupling D u v z (gibbsSqrtUnnorm hD) =
        annihOp hD ckgFilterConst u v z (gibbsSqrtUnnorm hD) := by
      unfold ckgBCoupling annihOp
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hJ : adFunc D (fun k => ckgFilter ckgFilterConst k z) u =
          jumpOp hD ckgFilterConst u z := by
        unfold adFunc jumpOp fromEig toEig
        simp only [hD, ↓reduceDIte]
      rw [hJ, alphaConj_eq_alphaOp hD, alphaConj_eq_alphaOp hD]
    rw [hB, annihOp_gibbsSqrt_eq_zero hD, smul_zero]
  · have : IsEmpty n := not_nonempty_iff.mp hn
    exact Subsingleton.elim _ _

/-- Single-coupling parent operator `ckgParentCoupling D u` equals `parentOp hD ckgFilterConst u`
for every finite Hermitian `D` and Hermitian coupling `u`. -/
theorem ckgParentCoupling_eq_parentOp {D u : Matrix n n ℂ}
    (hD : D.IsHermitian) (hu : u.IsHermitian) (Y : Matrix n n ℂ) :
    ckgParentCoupling D u Y = parentOp hD ckgFilterConst u Y := by
  by_cases hn : Nonempty n
  · obtain ⟨Z, hZpos, _, hσ⟩ := gibbsState_eq_cfc hD
    have hd_pos : ∀ i : n, 0 < Z⁻¹ * Real.exp (-hD.eigenvalues i) := fun i =>
      mul_pos (inv_pos.mpr hZpos) (Real.exp_pos _)
    have hcont_pos : ContinuousOn (fun t : ℝ => t ^ (1 / 4 : ℝ))
        (Set.range fun i : n => Z⁻¹ * Real.exp (-hD.eigenvalues i)) := by
      intro x hx
      rcases Set.mem_range.mp hx with ⟨i, rfl⟩
      exact (Real.continuousAt_rpow_const _ _ (Or.inl (hd_pos i).ne')).continuousWithinAt
    have hcont_neg : ContinuousOn (fun t : ℝ => t ^ (-1 / 4 : ℝ))
        (Set.range fun i : n => Z⁻¹ * Real.exp (-hD.eigenvalues i)) := by
      intro x hx
      rcases Set.mem_range.mp hx with ⟨i, rfl⟩
      exact (Real.continuousAt_rpow_const _ _ (Or.inl (hd_pos i).ne')).continuousWithinAt
    have hsPos : cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) (gibbsState D) =
        ((Z⁻¹ ^ (1 / 4 : ℝ) : ℝ) : ℂ) •
          fromEig hD (Matrix.diagonal (fun i => (Real.exp (-(hD.eigenvalues i) / 4) : ℂ))) := by
      rw [cfc_gibbsState_eq_fromEig hD Z hσ _ hcont_pos]
      unfold fromEig
      dsimp only
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
        rw [Real.mul_rpow (inv_nonneg.mpr hZpos.le) (Real.exp_pos _).le,
          ← Real.exp_mul, Complex.ofReal_mul]
        congr 2; congr 1; ring
      · simp [hij]
    have hsNeg : cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) (gibbsState D) =
        ((Z⁻¹ ^ (-1 / 4 : ℝ) : ℝ) : ℂ) •
          fromEig hD (Matrix.diagonal (fun i => (Real.exp ((hD.eigenvalues i) / 4) : ℂ))) := by
      rw [cfc_gibbsState_eq_fromEig hD Z hσ _ hcont_neg]
      unfold fromEig
      dsimp only
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
        rw [Real.mul_rpow (inv_nonneg.mpr hZpos.le) (Real.exp_pos _).le,
          ← Real.exp_mul, Complex.ofReal_mul]
        congr 2; congr 1; ring
      · simp [hij]
    -- Show `Tr(Xᴴ * ckgParentCoupling D u Y) = Tr(Xᴴ * parentOp hD ckgFilterConst u Y)` for all `X`
    let ePos := fromEig hD (Matrix.diagonal (fun i => (Real.exp (-(hD.eigenvalues i) / 4) : ℂ)))
    let eNeg := fromEig hD (Matrix.diagonal (fun i => (Real.exp ((hD.eigenvalues i) / 4) : ℂ)))
    have hZcancel :
        ((Z⁻¹ ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ((Z⁻¹ ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        (((Z⁻¹ ^ (-1 / 4 : ℝ) : ℝ) : ℂ) * ((Z⁻¹ ^ (-1 / 4 : ℝ) : ℝ) : ℂ)) = 1 := by
      have h1 : Z⁻¹ ^ (1 / 4 : ℝ) * Z⁻¹ ^ (1 / 4 : ℝ) *
          (Z⁻¹ ^ (-1 / 4 : ℝ) * Z⁻¹ ^ (-1 / 4 : ℝ)) = 1 := by
        rw [← Real.rpow_add (inv_pos.mpr hZpos), ← Real.rpow_add (inv_pos.mpr hZpos),
          ← Real.rpow_add (inv_pos.mpr hZpos)]
        have hexp : (1 / 4 : ℝ) + (1 / 4 : ℝ) + ((-1 / 4 : ℝ) + (-1 / 4 : ℝ)) = 0 := by ring
        rw [hexp, Real.rpow_zero]
      exact_mod_cast h1
    have htr_eq : ∀ X : Matrix n n ℂ,
        (Xᴴ * ckgParentCoupling D u Y).trace = (Xᴴ * parentOp hD ckgFilterConst u Y).trace := by
      intro X
      have hparent_lhs : ckgParentCoupling D u Y = -(ePos * ckgLHeisCoupling D u (eNeg * Y * eNeg) * ePos) := by
        unfold ckgParentCoupling
        simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hsPos, hsNeg]
        simp only [Matrix.smul_mul, Matrix.mul_smul, map_smul, smul_smul]
        have hmul_c :
            ((Z⁻¹ ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
              (((Z⁻¹ ^ (-1 / 4 : ℝ) : ℝ) : ℂ) * ((Z⁻¹ ^ (-1 / 4 : ℝ) : ℝ) : ℂ) *
                ((Z⁻¹ ^ (1 / 4 : ℝ) : ℝ) : ℂ)) = 1 := by
          linear_combination hZcancel
        rw [hmul_c, one_smul]
      rw [hparent_lhs, Matrix.mul_neg, Matrix.trace_neg]
      have hcycle1 : (Xᴴ * (ePos * ckgLHeisCoupling D u (eNeg * Y * eNeg) * ePos)).trace =
          ((ePos * Xᴴ * ePos) * ckgLHeisCoupling D u (eNeg * Y * eNeg)).trace := by
        calc (Xᴴ * (ePos * ckgLHeisCoupling D u (eNeg * Y * eNeg) * ePos)).trace
            = ((Xᴴ * ePos * ckgLHeisCoupling D u (eNeg * Y * eNeg)) * ePos).trace := by
                simp only [Matrix.mul_assoc]
          _ = (ePos * (Xᴴ * ePos * ckgLHeisCoupling D u (eNeg * Y * eNeg))).trace :=
                Matrix.trace_mul_comm _ _
          _ = ((ePos * Xᴴ * ePos) * ckgLHeisCoupling D u (eNeg * Y * eNeg)).trace := by
                simp only [Matrix.mul_assoc]
      rw [hcycle1, trace_mul_ckgLHeisCoupling_eq hD, ckgLStarCoupling_eq_schrodingerOp hD]
      have hcycle2 :
          -((schrodingerOp hD ckgFilterConst u (ePos * Xᴴ * ePos) * (eNeg * Y * eNeg)).trace) =
          ((-(eNeg * schrodingerOp hD ckgFilterConst u (ePos * Xᴴ * ePos) * eNeg)) * Y).trace := by
        rw [Matrix.neg_mul, Matrix.trace_neg]
        congr 1
        calc (schrodingerOp hD ckgFilterConst u (ePos * Xᴴ * ePos) * (eNeg * Y * eNeg)).trace
            = ((schrodingerOp hD ckgFilterConst u (ePos * Xᴴ * ePos) * eNeg * Y) * eNeg).trace := by
                simp only [Matrix.mul_assoc]
          _ = (eNeg * (schrodingerOp hD ckgFilterConst u (ePos * Xᴴ * ePos) * eNeg * Y)).trace :=
                Matrix.trace_mul_comm _ _
          _ = ((eNeg * schrodingerOp hD ckgFilterConst u (ePos * Xᴴ * ePos) * eNeg) * Y).trace := by
                simp only [Matrix.mul_assoc]
      rw [hcycle2]
      have hconj_parent :
          -(eNeg * schrodingerOp hD ckgFilterConst u (ePos * Xᴴ * ePos) * eNeg) =
            (parentOp hD ckgFilterConst u X)ᴴ := by
        rw [parentOp_preserves_conjTranspose (u := u) hD ckgFilterConst X]
        have hweightX : ePos * Xᴴ * ePos =
            fromEig hD (Matrix.of fun k l =>
              (Real.exp (-(hD.eigenvalues k + hD.eigenvalues l) / 4) : ℂ) * toEig hD Xᴴ k l) := by
          rw [← fromEig_toEig hD (ePos * Xᴴ * ePos), toEig_mul, toEig_mul]
          congr 1
          ext k l
          simp only [ePos, toEig_fromEig, Matrix.mul_apply, Matrix.diagonal_apply,
            ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, Matrix.of_apply]
          rw [mul_assoc, mul_comm (toEig hD Xᴴ k l), ← mul_assoc, ← Complex.ofReal_mul,
            ← Real.exp_add]
          congr 2; congr 1; ring
        rw [hweightX]
        unfold parentOp
        dsimp only
        rw [← fromEig_toEig hD (-(eNeg * _ * eNeg))]
        congr 1
        have hneg_to : toEig hD (-(eNeg * schrodingerOp hD ckgFilterConst u
            (fromEig hD (Matrix.of fun k l =>
              (Real.exp (-(hD.eigenvalues k + hD.eigenvalues l) / 4) : ℂ) * toEig hD Xᴴ k l)) *
            eNeg)) = -(toEig hD (eNeg * schrodingerOp hD ckgFilterConst u
            (fromEig hD (Matrix.of fun k l =>
              (Real.exp (-(hD.eigenvalues k + hD.eigenvalues l) / 4) : ℂ) * toEig hD Xᴴ k l)) *
            eNeg)) := by
          simp [toEig]
        rw [hneg_to, toEig_mul, toEig_mul]
        ext i j
        simp only [eNeg, toEig_fromEig, Matrix.neg_apply, Matrix.mul_apply, Matrix.diagonal_apply,
          ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, Matrix.of_apply]
        rw [mul_assoc, mul_comm (toEig hD _ i j), ← mul_assoc, ← Complex.ofReal_mul,
          ← Real.exp_add]
        congr 3; congr 1; ring
      rw [hconj_parent]
      exact (parentOp_selfAdjoint hD hu ckgFilterConst X Y).symm
    -- Deduce equality of matrices from equality of Hilbert–Schmidt inner products
    have hdiff : ((ckgParentCoupling D u Y - parentOp hD ckgFilterConst u Y)ᴴ *
        (ckgParentCoupling D u Y - parentOp hD ckgFilterConst u Y)).trace = 0 := by
      rw [Matrix.mul_sub, Matrix.trace_sub, htr_eq, sub_self]
    ext i j
    have hsum : ∑ a : n, ∑ b : n,
        ‖(ckgParentCoupling D u Y - parentOp hD ckgFilterConst u Y) a b‖ ^ 2 = 0 := by
      have hre := congrArg Complex.re hdiff
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum, Complex.zero_re] at hre
      have hconv : ∀ a b : n,
          (star ((ckgParentCoupling D u Y - parentOp hD ckgFilterConst u Y) b a) *
            (ckgParentCoupling D u Y - parentOp hD ckgFilterConst u Y) b a).re =
            ‖(ckgParentCoupling D u Y - parentOp hD ckgFilterConst u Y) b a‖ ^ 2 := fun a b => by
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [Finset.sum_comm] at hre
      simpa only [hconv] using hre
    have hge : ∀ a ∈ (Finset.univ : Finset n),
        0 ≤ ∑ b : n, ‖(ckgParentCoupling D u Y - parentOp hD ckgFilterConst u Y) a b‖ ^ 2 :=
      fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hge).mp hsum i (Finset.mem_univ i)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg _)).mp hi j (Finset.mem_univ j)
    have hnorm0 : ‖(ckgParentCoupling D u Y - parentOp hD ckgFilterConst u Y) i j‖ = 0 :=
      sq_eq_zero_iff.mp hij
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  · have : IsEmpty n := not_nonempty_iff.mp hn
    exact Subsingleton.elim _ _

/-- **Pure-Mathlib Engine 7 (§1.1 concrete sitewise stationarity, KMS detailed balance,
and annihilator vanishing):** for EVERY finite Hermitian matrix `D` (including arbitrary
exterior perturbations `D + K`) and EVERY Hermitian coupling `u`:
1. Schrödinger stationarity: `ckgLStarCoupling D u (gibbsState D) = 0`;
2. Heisenberg expectation vanishing: `∀ O, (gibbsState D * ckgLHeisCoupling D u O).trace = 0`;
3. KMS detailed balance (self-adjointness of parent):
   `∀ X Y, hsInner X (ckgParentCoupling D u Y) = hsInner (ckgParentCoupling D u X) Y`;
4. Annihilator vanishing on the canonical purification:
   `∀ v z, ckgBCoupling D u v z (gibbsPurif D) = 0`. -/
theorem proof_core_sitewise_ckg_stationarity_and_detailed_balance :
    ∀ {n : Type*} [Fintype n] [DecidableEq n] (D u : Matrix n n ℂ),
      D.IsHermitian → u.IsHermitian →
      ckgLStarCoupling D u (gibbsState D) = 0 ∧
      (∀ O : Matrix n n ℂ, (gibbsState D * ckgLHeisCoupling D u O).trace = 0) ∧
      (∀ X Y : Matrix n n ℂ,
        hsInner X (ckgParentCoupling D u Y) = hsInner (ckgParentCoupling D u X) Y) ∧
      (∀ v z : ℝ, ckgBCoupling D u v z (gibbsPurif D) = 0) := by
  intro n _ _ D u hD hu
  have hstat : ckgLStarCoupling D u (gibbsState D) = 0 := by
    unfold gibbsState
    rw [matExp_neg_eq_gibbsUnnorm hD, map_smul, ckgLStarCoupling_eq_schrodingerOp hD,
      schrodingerOp_gibbs_eq_zero hD hu ckgFilterConst, smul_zero]
  refine ⟨hstat, fun O => ?_, fun X Y => ?_, fun v z => ?_⟩
  · rw [trace_mul_ckgLHeisCoupling_eq hD, hstat, Matrix.zero_mul, Matrix.trace_zero]
  · unfold hsInner
    rw [ckgParentCoupling_eq_parentOp hD hu, ckgParentCoupling_eq_parentOp hD hu]
    exact parentOp_selfAdjoint hD hu ckgFilterConst X Y
  · exact ckgBCoupling_gibbsPurif_eq_zero hD u v z

end SitewiseBridge

section PauliHermitian

lemma pauli1_isHermitian (a : Fin 4) : (pauli1 a).IsHermitian := by
  fin_cases a
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauli1, Matrix.conjTranspose_apply]

lemma pauliQ_isHermitian (q : ℕ) (u : Fin (4 ^ q)) : (pauliQ q u).IsHermitian := by
  ext a b
  simp only [pauliQ, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h := congr_fun (congr_fun (pauli1_isHermitian
    ⟨(u.val / 4 ^ j.val) % 4, Nat.mod_lt _ (by decide)⟩).eq
    ⟨(a.val / 2 ^ j.val) % 2, Nat.mod_lt _ (by decide)⟩)
    ⟨(b.val / 2 ^ j.val) % 2, Nat.mod_lt _ (by decide)⟩
  simpa [Matrix.conjTranspose_apply] using h

lemma onSitePauli_isHermitian {d q : ℕ} {Λ : Finset (Site d)} {x : Site d} (hx : x ∈ Λ)
    (u : Fin (4 ^ q)) : (onSitePauli hx u).IsHermitian := by
  ext a b
  simp only [onSitePauli, Matrix.conjTranspose_apply, Matrix.of_apply]
  split_ifs with h1 h2 h3
  · have h := congr_fun (congr_fun (pauliQ_isHermitian q u).eq (a ⟨x, hx⟩)) (b ⟨x, hx⟩)
    simpa [Matrix.conjTranspose_apply] using h
  · exfalso; exact h2 fun i hi => (h1 i hi).symm
  · exfalso; exact h1 fun i hi => (h3 i hi).symm
  · simp

/-- Sitewise Gibbs stationarity for every finite Hermitian `D` (including `D + K`). -/
theorem ckgLStarSite_gibbsState_eq_zero {d q : ℕ} {Λ : Finset (Site d)}
    (D : Op d q Λ) (hD : D.IsHermitian) {x : Site d} (hx : x ∈ Λ) :
    ckgLStarSite D hx (gibbsState D) = 0 := by
  unfold ckgLStarSite
  simp only [LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun u _ => ?_
  exact (proof_core_sitewise_ckg_stationarity_and_detailed_balance D (onSitePauli hx u)
    hD (onSitePauli_isHermitian hx u)).1

/-- Sitewise Heisenberg Gibbs expectation vanishing for every finite Hermitian `D` (incl. `D + K`). -/
theorem trace_gibbsState_mul_ckgLHeisSite_eq_zero {d q : ℕ} {Λ : Finset (Site d)}
    (D : Op d q Λ) (hD : D.IsHermitian) {x : Site d} (hx : x ∈ Λ) (O : Op d q Λ) :
    (gibbsState D * ckgLHeisSite D hx O).trace = 0 := by
  unfold ckgLHeisSite
  simp only [LinearMap.sum_apply, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun u _ => ?_
  exact (proof_core_sitewise_ckg_stationarity_and_detailed_balance D (onSitePauli hx u)
    hD (onSitePauli_isHermitian hx u)).2.1 O

/-- Full CKG Schrödinger Gibbs stationarity `L_*[D](σ(D)) = 0` for every Hermitian `D`. -/
theorem ckgLStar_gibbsState_eq_zero {d q : ℕ} {Λ : Finset (Site d)}
    (D : Op d q Λ) (hD : D.IsHermitian) :
    ckgLStar D (gibbsState D) = 0 := by
  unfold ckgLStar
  simp only [LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun x _ => ckgLStarSite_gibbsState_eq_zero D hD x.2

/-- Full CKG Heisenberg Gibbs expectation vanishing `Tr(σ(D) L[D](O)) = 0`. -/
theorem trace_gibbsState_mul_ckgLHeis_eq_zero {d q : ℕ} {Λ : Finset (Site d)}
    (D : Op d q Λ) (hD : D.IsHermitian) (O : Op d q Λ) :
    (gibbsState D * ckgLHeis D O).trace = 0 := by
  unfold ckgLHeis
  simp only [LinearMap.sum_apply, Matrix.mul_sum, Matrix.trace_sum]
  exact Finset.sum_eq_zero fun x _ => trace_gibbsState_mul_ckgLHeisSite_eq_zero D hD x.2 O

end PauliHermitian

end QuantumThermalization
