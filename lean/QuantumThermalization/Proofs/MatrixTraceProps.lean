-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Defs.GaussianCKG
public import QuantumThermalization.Proofs.SpinAlgebraProps
public import QuantumThermalization.Proofs.GibbsBounds

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Matrix Trace-Norm, Partial-Trace, and Operator-Norm Helpers

Unconditional pure-Mathlib lemmas on `Matrix n n ℂ` and `Op d q Λ`:
1. Operator norm inequalities (`opNorm_mul_le`, `opNorm_conjTranspose`, `opNorm_le_one_of_isUnitaryMat`,
   `norm_entry_le_opNorm`, `norm_mulVec_le_opNorm`);
2. Trace norm for Hermitian matrices (`trNorm_eq_sum_abs_eigenvalues`, `trNorm_nonneg_of_herm`,
   `trNorm_neg_of_herm`, `trNorm_posSemidef_eq_trace`, `trNorm_isState`, `trNorm_eq_re_trace_mul_unitary`,
   `norm_trace_mul_le_opNorm_mul_trNorm_herm`, `trNorm_add_le_herm`, `trNorm_sub_le`,
   `re_trace_conj_ge_of_inv_opNorm`);
3. Partial trace duality and state preservation (`trace_mul_partialTrace`, `partialTrace_add`,
   `partialTrace_sub`, `partialTrace_isHermitian`, `partialTrace_posSemidef`,
   `partialTrace_trace`, `partialTrace_isState`), and `embedOp_trans`.
-/

@[expose] public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

section OpNormBasics

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma opNorm_nonneg (A : Matrix n n ℂ) : 0 ≤ opNorm A :=
  norm_nonneg A

lemma opNorm_add_le (A B : Matrix n n ℂ) : opNorm (A + B) ≤ opNorm A + opNorm B :=
  norm_add_le A B

lemma opNorm_sub_le (A B : Matrix n n ℂ) : opNorm (A - B) ≤ opNorm A + opNorm B :=
  norm_sub_le A B

lemma opNorm_neg (A : Matrix n n ℂ) : opNorm (-A) = opNorm A :=
  norm_neg A

lemma opNorm_mul_le (A B : Matrix n n ℂ) : opNorm (A * B) ≤ opNorm A * opNorm B :=
  norm_mul_le A B

lemma opNorm_conjTranspose (A : Matrix n n ℂ) : opNorm Aᴴ = opNorm A := by
  unfold opNorm
  simpa [Matrix.star_eq_conjTranspose] using norm_star A

lemma opNorm_smul (c : ℂ) (A : Matrix n n ℂ) : opNorm (c • A) = ‖c‖ * opNorm A :=
  norm_smul c A

lemma opNorm_one_le : opNorm (1 : Matrix n n ℂ) ≤ 1 := by
  unfold opNorm
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  have h1 : (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (1 : Matrix n n ℂ)) v = v := by
    ext i
    change ((1 : Matrix n n ℂ) *ᵥ v.ofLp) i = v.ofLp i
    simp
  rw [h1, one_mul]

lemma opNorm_le_one_of_isUnitaryMat {U : Matrix n n ℂ} (hU : IsUnitaryMat U) :
    opNorm U ≤ 1 := by
  have hsq : (opNorm U) ^ 2 ≤ 1 := by
    have hcs : opNorm (Uᴴ * U) = opNorm U * opNorm U := by
      unfold opNorm
      simpa [Matrix.star_eq_conjTranspose] using CStarRing.norm_star_mul_self (x := U)
    rw [hU.1] at hcs
    calc (opNorm U) ^ 2 = opNorm U * opNorm U := sq _
      _ = opNorm (1 : Matrix n n ℂ) := hcs.symm
      _ ≤ 1 := opNorm_one_le
  nlinarith [opNorm_nonneg U]

lemma opNorm_eigenvectorUnitary_le {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    opNorm (hA.eigenvectorUnitary : Matrix n n ℂ) ≤ 1 :=
  opNorm_le_one_of_isUnitaryMat
    ⟨Unitary.coe_star_mul_self hA.eigenvectorUnitary,
     Unitary.coe_mul_star_self hA.eigenvectorUnitary⟩

lemma opNorm_diagonal_le (d : n → ℂ) (M : ℝ) (hM : 0 ≤ M) (hd : ∀ i, ‖d i‖ ≤ M) :
    opNorm (Matrix.diagonal d) ≤ M := by
  unfold opNorm
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro v
  have hsq : ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Matrix.diagonal d)) v‖ ^ 2 ≤
      (M * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hmul : ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Matrix.diagonal d)) v).ofLp i =
        d i * v.ofLp i := by
      change (Matrix.diagonal d *ᵥ v.ofLp) i = d i * v.ofLp i
      simp [Matrix.mulVec_diagonal]
    rw [hmul, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hd i) 2) (sq_nonneg _)
  nlinarith [norm_nonneg ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Matrix.diagonal d)) v),
    mul_nonneg hM (norm_nonneg v)]

lemma norm_entry_le_opNorm (A : Matrix n n ℂ) (i j : n) : ‖A i j‖ ≤ opNorm A := by
  let ej : EuclideanSpace ℂ n := EuclideanSpace.single j (1 : ℂ)
  have hej_norm : ‖ej‖ = 1 := by simp [ej]
  have hle : ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A) ej‖ ≤ opNorm A * ‖ej‖ := by
    unfold opNorm
    rw [Matrix.cstar_norm_def]
    exact ContinuousLinearMap.le_opNorm _ ej
  rw [hej_norm, mul_one] at hle
  have hcoord : ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A) ej).ofLp i = A i j := by
    change ∑ k : n, A i k * ej.ofLp k = A i j
    rw [Finset.sum_eq_single j]
    · simp [ej]
    · intro k _ hk; simp [ej, EuclideanSpace.single, hk]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hpi : ‖A i j‖ ≤ ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A) ej‖ := by
    rw [← hcoord]
    exact PiLp.norm_apply_le _ i
  exact le_trans hpi hle

lemma norm_mulVec_le_opNorm (A : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A) v‖ ≤ opNorm A * ‖v‖ := by
  unfold opNorm
  rw [Matrix.cstar_norm_def]
  exact ContinuousLinearMap.le_opNorm _ v

end OpNormBasics

section TraceNormHermitian

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For a Hermitian matrix `M`, `trNorm M = ∑ i, |hM.eigenvalues i|`. -/
theorem trNorm_eq_sum_abs_eigenvalues {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    trNorm M = ∑ i : n, |hM.eigenvalues i| := by
  unfold trNorm
  have hMM : Mᴴ * M = hM.cfc (fun x : ℝ => x ^ 2) := by
    rw [hM.eq]
    have hspec : M = (hM.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) *
        (hM.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
        using hM.spectral_theorem
    unfold Matrix.IsHermitian.cfc
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
    conv_lhs => rw [hspec]
    have hUhU : (hM.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
        (hM.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
      Unitary.coe_star_mul_self hM.eigenvectorUnitary
    calc ((hM.eigenvectorUnitary : Matrix n n ℂ) *
            Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) *
            (hM.eigenvectorUnitary : Matrix n n ℂ)ᴴ) *
          ((hM.eigenvectorUnitary : Matrix n n ℂ) *
            Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) *
            (hM.eigenvectorUnitary : Matrix n n ℂ)ᴴ)
        = (hM.eigenvectorUnitary : Matrix n n ℂ) *
            Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) *
            ((hM.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hM.eigenvectorUnitary : Matrix n n ℂ)) *
            Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) *
            (hM.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by simp only [Matrix.mul_assoc]
      _ = (hM.eigenvectorUnitary : Matrix n n ℂ) *
            (Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) *
              Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ))) *
            (hM.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
          rw [hUhU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (hM.eigenvectorUnitary : Matrix n n ℂ) *
            Matrix.diagonal (fun i => ((hM.eigenvalues i ^ 2 : ℝ) : ℂ)) *
            (hM.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
          congr 2; ext i j
          by_cases hij : i = j <;> simp [hij, sq]
  rw [hMM, ← hM.cfc_eq]
  have hcomp : cfc Real.sqrt (cfc (fun x : ℝ => x ^ 2) M) =
      cfc (fun x : ℝ => |x|) M := by
    rw [← cfc_comp (g := Real.sqrt) (f := fun x : ℝ => x ^ 2) (a := M)
      (hg := Real.continuous_sqrt.continuousOn)
      (hf := (continuous_pow 2).continuousOn)
      (ha := hM.isSelfAdjoint)]
    congr 1; funext x; exact Real.sqrt_sq_eq_abs x
  rw [hcomp, hM.cfc_eq]
  unfold Matrix.IsHermitian.cfc
  simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
  rw [Matrix.trace_mul_cycle, ← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self,
    Matrix.one_mul, Matrix.trace_diagonal]
  simp

lemma trNorm_nonneg_of_herm {M : Matrix n n ℂ} (hM : M.IsHermitian) : 0 ≤ trNorm M := by
  rw [trNorm_eq_sum_abs_eigenvalues hM]
  exact Finset.sum_nonneg fun i _ => abs_nonneg _

lemma trNorm_posSemidef_eq_trace {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    trNorm M = Complex.re M.trace := by
  rw [trNorm_eq_sum_abs_eigenvalues hM.isHermitian]
  have htr : M.trace = ∑ i : n, (hM.isHermitian.eigenvalues i : ℂ) := by
    have h := hM.isHermitian.trace_eq_sum_eigenvalues
    simpa [RCLike.ofReal_real_eq_id] using h
  rw [htr, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.ofReal_re, abs_of_nonneg (hM.eigenvalues_nonneg i)]

lemma trNorm_isState {ρ : Matrix n n ℂ} (hρ : IsState ρ) : trNorm ρ = 1 := by
  rw [trNorm_posSemidef_eq_trace hρ.1, hρ.2, Complex.one_re]

/-- For every Hermitian `M`, there is a Hermitian unitary `U` (`opNorm U ≤ 1`) achieving
`trNorm M = Re Tr(U * M)`. -/
theorem trNorm_eq_re_trace_mul_unitary {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    ∃ U : Matrix n n ℂ, U.IsHermitian ∧ IsUnitaryMat U ∧ opNorm U ≤ 1 ∧
      trNorm M = Complex.re (U * M).trace := by
  let V : Matrix n n ℂ := hM.eigenvectorUnitary
  have hVVh : V * Vᴴ = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hVhV : Vᴴ * V = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  let sgn : n → ℝ := fun i => if 0 ≤ hM.eigenvalues i then 1 else -1
  let Dsgn : Matrix n n ℂ := Matrix.diagonal (fun i => (sgn i : ℂ))
  let U : Matrix n n ℂ := V * Dsgn * Vᴴ
  have hDsgn_herm : Dsgnᴴ = Dsgn := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Dsgn, Matrix.conjTranspose_apply]
    · simp [Dsgn, Matrix.conjTranspose_apply, hij, Ne.symm hij]
  have hDsgn_sq : Dsgn * Dsgn = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Dsgn, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      dsimp only [sgn]; split_ifs <;> norm_num
    · simp [Dsgn, hij]
  have hU_herm : U.IsHermitian := by
    change (V * Dsgn * Vᴴ)ᴴ = V * Dsgn * Vᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hDsgn_herm, Matrix.mul_assoc]
  have hU_unit : IsUnitaryMat U := by
    have hmul : U * U = 1 := by
      calc (V * Dsgn * Vᴴ) * (V * Dsgn * Vᴴ)
          = V * Dsgn * (Vᴴ * V) * Dsgn * Vᴴ := by simp only [Matrix.mul_assoc]
        _ = V * (Dsgn * Dsgn) * Vᴴ := by rw [hVhV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hDsgn_sq, Matrix.mul_one, hVVh]
    exact ⟨by rw [hU_herm.eq]; exact hmul, by rw [hU_herm.eq]; exact hmul⟩
  refine ⟨U, hU_herm, hU_unit, opNorm_le_one_of_isUnitaryMat hU_unit, ?_⟩
  rw [trNorm_eq_sum_abs_eigenvalues hM]
  have hspec : M = V * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * Vᴴ := by
    simpa [V, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hM.spectral_theorem
  have hUM : U * M = V * Matrix.diagonal (fun i => ((|hM.eigenvalues i| : ℝ) : ℂ)) * Vᴴ := by
    conv_lhs => rw [hspec]
    calc (V * Dsgn * Vᴴ) * (V * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * Vᴴ)
        = V * Dsgn * (Vᴴ * V) * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * Vᴴ := by
            simp only [Matrix.mul_assoc]
      _ = V * (Dsgn * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ))) * Vᴴ := by
            rw [hVhV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun i => ((|hM.eigenvalues i| : ℝ) : ℂ)) * Vᴴ := by
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij
              simp only [Dsgn, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
              dsimp only [sgn]
              split_ifs with h
              · simp [abs_of_nonneg h]
              · push Not at h; simp [abs_of_neg h]
            · simp [Dsgn, hij]
  rw [hUM, Matrix.trace_mul_cycle, hVhV, Matrix.one_mul, Matrix.trace_diagonal]
  simp

/-- Dual trace bound: `‖Tr(A * M)‖ ≤ opNorm A * trNorm M` for arbitrary `A` and Hermitian `M`. -/
theorem norm_trace_mul_le_opNorm_mul_trNorm_herm (A : Matrix n n ℂ)
    {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    ‖(A * M).trace‖ ≤ opNorm A * trNorm M := by
  let V : Matrix n n ℂ := hM.eigenvectorUnitary
  have hspec : M = V * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * Vᴴ := by
    simpa [V, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hM.spectral_theorem
  have htr : (A * M).trace = ∑ i : n, (Vᴴ * A * V) i i * (hM.eigenvalues i : ℂ) := by
    conv_lhs => rw [hspec]
    calc (A * (V * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * Vᴴ)).trace
        = ((A * V * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ))) * Vᴴ).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Vᴴ * (A * V * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)))).trace :=
            Matrix.trace_mul_comm _ _
      _ = ((Vᴴ * A * V) * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ))).trace := by
            simp only [Matrix.mul_assoc]
      _ = ∑ i : n, (Vᴴ * A * V) i i * (hM.eigenvalues i : ℂ) := by
            simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [htr, trNorm_eq_sum_abs_eigenvalues hM, Finset.mul_sum]
  calc ‖∑ i : n, (Vᴴ * A * V) i i * (hM.eigenvalues i : ℂ)‖
      ≤ ∑ i : n, ‖(Vᴴ * A * V) i i * (hM.eigenvalues i : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ i : n, opNorm A * |hM.eigenvalues i| := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        have hV : opNorm V ≤ 1 := opNorm_eigenvectorUnitary_le hM
        have hVh : opNorm Vᴴ ≤ 1 := by rw [opNorm_conjTranspose]; exact hV
        calc ‖(Vᴴ * A * V) i i‖ ≤ opNorm (Vᴴ * A * V) := norm_entry_le_opNorm _ i i
          _ ≤ opNorm (Vᴴ * A) * opNorm V := opNorm_mul_le _ _
          _ ≤ (opNorm Vᴴ * opNorm A) * opNorm V :=
              mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _)
          _ ≤ (1 * opNorm A) * 1 := by
              have h1 : opNorm Vᴴ * opNorm A ≤ 1 * opNorm A :=
                mul_le_mul_of_nonneg_right hVh (opNorm_nonneg A)
              exact mul_le_mul h1 hV (opNorm_nonneg V) (by linarith [opNorm_nonneg A])
          _ = opNorm A := by ring

lemma abs_re_trace_mul_le_opNorm_mul_trNorm (A : Matrix n n ℂ)
    {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    |Complex.re (A * M).trace| ≤ opNorm A * trNorm M :=
  le_trans (Complex.abs_re_le_norm _) (norm_trace_mul_le_opNorm_mul_trNorm_herm A hM)

/-- Triangle inequality for `trNorm` on Hermitian matrices. -/
theorem trNorm_add_le_herm {M N : Matrix n n ℂ} (hM : M.IsHermitian) (hN : N.IsHermitian) :
    trNorm (M + N) ≤ trNorm M + trNorm N := by
  obtain ⟨U, _, _, hU1, hUeq⟩ := trNorm_eq_re_trace_mul_unitary (hM.add hN)
  rw [hUeq, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  have h1 : Complex.re (U * M).trace ≤ trNorm M :=
    le_trans (le_trans (le_abs_self _) (abs_re_trace_mul_le_opNorm_mul_trNorm U hM))
      (by nlinarith [trNorm_nonneg_of_herm hM])
  have h2 : Complex.re (U * N).trace ≤ trNorm N :=
    le_trans (le_trans (le_abs_self _) (abs_re_trace_mul_le_opNorm_mul_trNorm U hN))
      (by nlinarith [trNorm_nonneg_of_herm hN])
  linarith

lemma trNorm_neg_of_herm {M : Matrix n n ℂ} (_hM : M.IsHermitian) : trNorm (-M) = trNorm M := by
  unfold trNorm
  simp

theorem trNorm_sub_le {M N : Matrix n n ℂ} (hM : M.IsHermitian) (hN : N.IsHermitian) :
    trNorm (M - N) ≤ trNorm M + trNorm N := by
  rw [sub_eq_add_neg]
  calc trNorm (M + -N) ≤ trNorm M + trNorm (-N) := trNorm_add_le_herm hM hN.neg
    _ = trNorm M + trNorm N := by rw [trNorm_neg_of_herm hN]

/-- Lower bound `M⁻¹ ^ 2 ≤ Re Tr(Osᴴ * Os * ρ)` for any invertible `Os` with `opNorm OsInv ≤ M`
and any quantum state `ρ`. -/
theorem re_trace_conj_ge_of_inv_opNorm {Os OsInv ρ : Matrix n n ℂ} {M : ℝ}
    (hM : 0 < M) (hInv : OsInv * Os = 1) (hNorm : opNorm OsInv ≤ M) (hρ : IsState ρ) :
    M⁻¹ ^ 2 ≤ Complex.re (Osᴴ * Os * ρ).trace := by
  let hρH := hρ.1.isHermitian
  let V : Matrix n n ℂ := hρH.eigenvectorUnitary
  have hspec : ρ = V * Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ)) * Vᴴ := by
    simpa [V, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hρH.spectral_theorem
  have htr : (Osᴴ * Os * ρ).trace =
      ∑ i : n, ((Os * V)ᴴ * (Os * V)) i i * (hρH.eigenvalues i : ℂ) := by
    conv_lhs => rw [hspec]
    calc (Osᴴ * Os * (V * Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ)) * Vᴴ)).trace
        = ((Osᴴ * Os * V * Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ))) * Vᴴ).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Vᴴ * (Osᴴ * Os * V * Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ)))).trace :=
            Matrix.trace_mul_comm _ _
      _ = (((Os * V)ᴴ * (Os * V)) * Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ))).trace := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = ∑ i : n, ((Os * V)ᴴ * (Os * V)) i i * (hρH.eigenvalues i : ℂ) := by
            simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  have hdiag_norm : ∀ i : n,
      Complex.re (((Os * V)ᴴ * (Os * V)) i i) =
        ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Os * V)) (EuclideanSpace.single i 1)‖ ^ 2 := by
    intro i
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hcoord : ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Os * V))
        (EuclideanSpace.single i (1 : ℂ))).ofLp j = (Os * V) j i := by
      change ∑ k : n, (Os * V) j k * (EuclideanSpace.single i (1 : ℂ)).ofLp k = (Os * V) j i
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [EuclideanSpace.single, hk]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hcoord, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rfl
  have hdiag_ge : ∀ i : n, M⁻¹ ^ 2 ≤ Complex.re (((Os * V)ᴴ * (Os * V)) i i) := by
    intro i
    rw [hdiag_norm i]
    let ei : EuclideanSpace ℂ n := EuclideanSpace.single i (1 : ℂ)
    let vi : EuclideanSpace ℂ n := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) V) ei
    have hvi_norm : ‖vi‖ = 1 := by
      have hsq : ‖vi‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hcol : ∀ j, vi.ofLp j = V j i := fun j => by
          change ∑ k : n, V j k * ei.ofLp k = V j i
          rw [Finset.sum_eq_single i]
          · simp [ei]
          · intro k _ hk; simp [ei, EuclideanSpace.single, hk]
          · intro h; exact absurd (Finset.mem_univ i) h
        have hVhV : (Vᴴ * V) i i = 1 := by
          have h1 : Vᴴ * V = 1 := by
            simpa [V, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hρH.eigenvectorUnitary
          rw [h1]; simp
        have hre := congrArg Complex.re hVhV
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
          Complex.one_re] at hre
        calc ∑ j : n, ‖vi.ofLp j‖ ^ 2
            = ∑ j : n, (star (V j i) * V j i).re := by
                apply Finset.sum_congr rfl; intro j _
                rw [hcol j, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
                  Complex.ofReal_re]
          _ = 1 := hre
      nlinarith [norm_nonneg vi]
    have hrec : (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) OsInv)
        ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Os * V)) ei) = vi := by
      ext j
      change (OsInv *ᵥ ((Os * V) *ᵥ ei.ofLp)) j = (V *ᵥ ei.ofLp) j
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hInv, Matrix.one_mul]
    have h1 : (1 : ℝ) ≤ M * ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Os * V)) ei‖ := by
      calc (1 : ℝ) = ‖vi‖ := hvi_norm.symm
        _ = ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) OsInv)
              ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Os * V)) ei)‖ := by rw [hrec]
        _ ≤ opNorm OsInv * ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Os * V)) ei‖ :=
            norm_mulVec_le_opNorm OsInv _
        _ ≤ M * ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Os * V)) ei‖ :=
            mul_le_mul_of_nonneg_right hNorm (norm_nonneg _)
    have hge : M⁻¹ ≤ ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Os * V)) ei‖ := by
      rw [inv_le_iff_one_le_mul₀' hM]; exact h1
    exact pow_le_pow_left₀ (inv_nonneg.mpr hM.le) hge 2
  have hsum_ev : ∑ i : n, hρH.eigenvalues i = 1 := by
    have h := congrArg Complex.re hρH.trace_eq_sum_eigenvalues
    rw [hρ.2, Complex.one_re, Complex.re_sum] at h
    simpa [RCLike.ofReal_real_eq_id] using h.symm
  rw [htr, Complex.re_sum]
  calc M⁻¹ ^ 2 = ∑ i : n, M⁻¹ ^ 2 * hρH.eigenvalues i := by
        rw [← Finset.mul_sum, hsum_ev, mul_one]
    _ ≤ ∑ i : n, (((Os * V)ᴴ * (Os * V)) i i * (hρH.eigenvalues i : ℂ)).re := by
        apply Finset.sum_le_sum
        intro i _
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        exact mul_le_mul_of_nonneg_right (hdiag_ge i) (hρ.1.eigenvalues_nonneg i)

end TraceNormHermitian

section PartialTraceProps

variable {d q : ℕ}

lemma partialTrace_add {X Λ : Finset (Site d)} (M N : Op d q Λ) :
    partialTrace (X := X) (M + N) = partialTrace (X := X) M + partialTrace (X := X) N := by
  ext a b
  simp [partialTrace, Finset.sum_add_distrib]

lemma partialTrace_sub {X Λ : Finset (Site d)} (M N : Op d q Λ) :
    partialTrace (X := X) (M - N) = partialTrace (X := X) M - partialTrace (X := X) N := by
  ext a b
  simp [partialTrace, Finset.sum_sub_distrib]

lemma partialTrace_isHermitian {X Λ : Finset (Site d)} {M : Op d q Λ} (hM : M.IsHermitian) :
    (partialTrace (X := X) M).IsHermitian := by
  ext a b
  simp only [partialTrace, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum]
  apply Finset.sum_congr rfl
  intro c _
  have h := congr_fun (congr_fun hM.eq (mergeConfig a c)) (mergeConfig b c)
  simpa [Matrix.conjTranspose_apply] using h

lemma partialTrace_trace {X Λ : Finset (Site d)} (hX : X ⊆ Λ) (M : Op d q Λ) :
    (partialTrace (X := X) M).trace = M.trace := by
  let e : Config d q X × Config d q (Λ \ X) ≃ Config d q Λ :=
    { toFun := fun p => mergeConfig p.1 p.2
      invFun := fun f => (fun x => f ⟨x.1, hX x.2⟩, fun y => f ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)
      left_inv := fun ⟨a, c⟩ => by
        ext x
        · simp [mergeConfig, x.2]
        · have hx : x.1 ∉ X := (Finset.mem_sdiff.mp x.2).2
          simp [mergeConfig, hx]
      right_inv := fun f => by
        funext i
        dsimp only [mergeConfig]
        split_ifs <;> rfl }
  simp only [Matrix.trace, Matrix.diag, partialTrace, Matrix.of_apply]
  symm
  rw [← Equiv.sum_comp e (fun g => M g g), Fintype.sum_prod_type]
  rfl

lemma partialTrace_posSemidef {X Λ : Finset (Site d)} (hX : X ⊆ Λ) {M : Op d q Λ}
    (hM : M.PosSemidef) : (partialTrace (X := X) M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨partialTrace_isHermitian hM.isHermitian, fun v => ?_⟩
  let e : Config d q X × Config d q (Λ \ X) ≃ Config d q Λ :=
    { toFun := fun p => mergeConfig p.1 p.2
      invFun := fun f => (fun x => f ⟨x.1, hX x.2⟩, fun y => f ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)
      left_inv := fun ⟨a, c⟩ => by
        ext x
        · simp [mergeConfig, x.2]
        · have hx : x.1 ∉ X := (Finset.mem_sdiff.mp x.2).2
          simp [mergeConfig, hx]
      right_inv := fun f => by
        funext i
        dsimp only [mergeConfig]
        split_ifs <;> rfl }
  let vc (c : Config d q (Λ \ X)) : Config d q Λ → ℂ := fun g =>
    if (e.symm g).2 = c then v (e.symm g).1 else 0
  have hvc_eval : ∀ (c : Config d q (Λ \ X)) (a : Config d q X) (c' : Config d q (Λ \ X)),
      vc c (e (a, c')) = if c' = c then v a else 0 := fun c a c' => by
    dsimp only [vc]
    rw [e.symm_apply_apply]
  have hterm : ∀ c : Config d q (Λ \ X),
      star (vc c) ⬝ᵥ M *ᵥ vc c =
      ∑ a : Config d q X, ∑ b : Config d q X,
        star (v a) * (M (mergeConfig a c) (mergeConfig b c) * v b) := by
    intro c
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single c]
    · rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_eq_single c]
      · rw [hvc_eval, hvc_eval]; simp [e]
      · intro c' _ hc'; simp [hvc_eval, hc']
      · intro h; exact absurd (Finset.mem_univ c) h
    · intro c' _ hc'
      apply Finset.sum_eq_zero; intro g _
      simp [hvc_eval, hc']
    · intro h; exact absurd (Finset.mem_univ c) h
  have hquad : star v ⬝ᵥ (partialTrace (X := X) M) *ᵥ v =
      ∑ c : Config d q (Λ \ X), star (vc c) ⬝ᵥ M *ᵥ vc c := by
    simp_rw [hterm]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, partialTrace, Matrix.of_apply,
      Finset.sum_mul, Finset.mul_sum]
    trans ∑ a : Config d q X, ∑ c : Config d q (Λ \ X), ∑ b : Config d q X,
        star (v a) * (M (mergeConfig a c) (mergeConfig b c) * v b)
    · apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
    · exact Finset.sum_comm
  rw [hquad]
  exact Finset.sum_nonneg fun c _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 (vc c)

lemma partialTrace_isState {X Λ : Finset (Site d)} (hX : X ⊆ Λ) {ρ : Op d q Λ}
    (hρ : IsState ρ) : IsState (partialTrace (X := X) ρ) :=
  ⟨partialTrace_posSemidef hX hρ.1, by rw [partialTrace_trace hX, hρ.2]⟩

/-- Exact partial-trace duality: `Tr(A * Tr_{Λ \ X}(M)) = Tr((A ⊗ I_{Λ \ X}) * M)`. -/
theorem trace_mul_partialTrace {X Λ : Finset (Site d)} (hX : X ⊆ Λ)
    (A : Op d q X) (M : Op d q Λ) :
    (A * partialTrace (X := X) M).trace = (embedOp hX A * M).trace := by
  let e : Config d q X × Config d q (Λ \ X) ≃ Config d q Λ :=
    { toFun := fun p => mergeConfig p.1 p.2
      invFun := fun f => (fun x => f ⟨x.1, hX x.2⟩, fun y => f ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)
      left_inv := fun ⟨a, c⟩ => by
        ext x
        · simp [mergeConfig, x.2]
        · have hx : x.1 ∉ X := (Finset.mem_sdiff.mp x.2).2
          simp [mergeConfig, hx]
      right_inv := fun f => by
        funext i
        dsimp only [mergeConfig]
        split_ifs <;> rfl }
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTrace, Matrix.of_apply]
  symm
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  have hinner : ∀ c : Config d q (Λ \ X),
      ∑ g : Config d q Λ, embedOp hX A (e (a, c)) g * M g (e (a, c)) =
      ∑ b : Config d q X, A a b * M (mergeConfig b c) (mergeConfig a c) := by
    intro c
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_eq_single c]
    · simp only [e, Equiv.coe_fn_mk, embedOp, Matrix.of_apply]
      have hout : ∀ i : Λ, i.1 ∉ X → mergeConfig a c i = mergeConfig b c i := fun i hi => by
        simp [mergeConfig, hi]
      rw [ite_eq_left_iff.mpr fun hn => absurd hout hn]
      have ha : (fun x : X => mergeConfig a c ⟨x.1, hX x.2⟩) = a := by
        funext x; simp [mergeConfig, x.2]
      have hb : (fun x : X => mergeConfig b c ⟨x.1, hX x.2⟩) = b := by
        funext x; simp [mergeConfig, x.2]
      rw [ha, hb]
    · intro c' _ hc'
      simp only [e, Equiv.coe_fn_mk, embedOp, Matrix.of_apply]
      have hnot : ¬ ∀ i : Λ, i.1 ∉ X → mergeConfig a c i = mergeConfig b c' i := by
        intro hall
        apply hc'
        funext y
        have hy := hall ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩ (Finset.mem_sdiff.mp y.2).2
        simpa [mergeConfig, (Finset.mem_sdiff.mp y.2).2] using hy.symm
      rw [ite_eq_right_iff.mpr fun h => absurd h hnot, zero_mul]
    · intro h; exact absurd (Finset.mem_univ c) h
  calc ∑ c : Config d q (Λ \ X), ∑ g : Config d q Λ, embedOp hX A (e (a, c)) g * M g (e (a, c))
      = ∑ c : Config d q (Λ \ X), ∑ b : Config d q X,
          A a b * M (mergeConfig b c) (mergeConfig a c) :=
        Finset.sum_congr rfl fun c _ => hinner c
    _ = ∑ b : Config d q X, ∑ c : Config d q (Λ \ X),
          A a b * M (mergeConfig b c) (mergeConfig a c) := Finset.sum_comm
    _ = ∑ b : Config d q X, A a b * ∑ c : Config d q (Λ \ X),
          M (mergeConfig b c) (mergeConfig a c) :=
        Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm

/-- Transitivity of `embedOp`: if `X ⊆ Y ⊆ Λ`, then `embedOp hX A = embedOp hY (embedOp hXY A)`. -/
lemma embedOp_trans {X Y Λ : Finset (Site d)} (hXY : X ⊆ Y) (hY : Y ⊆ Λ) (A : Op d q X) :
    embedOp (hXY.trans hY) A = embedOp hY (embedOp hXY A) := by
  ext a b
  simp only [embedOp, Matrix.of_apply]
  split_ifs with h1 h2 h3 h2' h3'
  · rfl
  · exfalso; exact h3 fun i hi => h1 ⟨i.1, hY i.2⟩ hi
  · exfalso; exact h2 fun i hi => h1 i fun hx => hi (hXY hx)
  · exfalso; apply h1; intro i hi
    by_cases hiY : i.1 ∈ Y
    · exact h3' ⟨i.1, hiY⟩ hi
    · exact h2' i hiY
  · rfl
  · rfl

end PartialTraceProps

end QuantumThermalization
