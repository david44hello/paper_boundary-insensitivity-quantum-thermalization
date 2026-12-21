-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Defs.GaussianCKG
import QuantumThermalization.Proofs.SpinAlgebraProps
import QuantumThermalization.Proofs.GibbsBounds
import QuantumThermalization.Proofs.MatrixTraceProps
import QuantumThermalization.Proofs.PauliTwirl
import QuantumThermalization.Proofs.SitewiseWiring

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Superoperator Norms (`superOpHSNorm`, `superOpOpNorm`, `superOpCBNorm`) and `SuperOpSupportedIn`

Provides reusable bounds across Lemmas 1.2, 3.1, 3.2, 4.1, 4.2, and 7.1:
1. Hilbert–Schmidt norm inequalities (`hsNorm_mul_left_le`, `hsNorm_mul_right_le`,
   `hsNorm_add_le`, `hsNorm_sub_le`, `hsNorm_smul`);
2. Induced HS superoperator norm (`superOpHSNorm_nonneg`, `superOpHSNorm_le_of_bound`,
   `hsNorm_apply_le`, `superOpHSNorm_add_le`, `superOpHSNorm_sub_le`, `superOpHSNorm_smul`,
   `superOpHSNorm_comp_le`, `superOpHSNorm_lrMul_le`, `superOpHSNorm_comm_le`,
   `IsDoubledUnitary` invariance);
3. Completely bounded norm (`superOpOpNorm_le_of_bound`, `superOpCBNorm_nonneg`,
   `superOpCBNorm_le_of_bound`, `superOpCBNorm_add_le`, `superOpCBNorm_sub_le`,
   `superOpCBNorm_smul`, `superOpCBNorm_sum_le`, `superOpCBNorm_lrMul_le`,
   `superOpCBNorm_integral_le`);
4. Locality closure of `SuperOpSupportedIn` and `superOpSupportedIn_ckgLHeisSite`.
-/

@[expose] public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

section HSNormProps

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
lemma hsNorm_sq_eq_sum_mat (A : Matrix n n ℂ) :
    (hsNorm A) ^ 2 = ∑ i : n, ∑ j : n, ‖A i j‖ ^ 2 := by
  rw [hsNorm_sq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  have h : Complex.re (star (A i j) * A i j) = ‖A i j‖ ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  exact h

lemma hsNorm_zero : hsNorm (0 : Matrix n n ℂ) = 0 := by
  unfold hsNorm; simp

lemma hsNorm_conjTranspose (A : Matrix n n ℂ) : hsNorm Aᴴ = hsNorm A := by
  have h1 : (hsNorm Aᴴ) ^ 2 = (hsNorm A) ^ 2 := by
    rw [hsNorm_sq_eq_sum_mat, hsNorm_sq_eq_sum_mat, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    simp [Matrix.conjTranspose_apply]
  nlinarith [hsNorm_nonneg_mat Aᴴ, hsNorm_nonneg_mat A]

lemma hsNorm_smul (c : ℂ) (A : Matrix n n ℂ) : hsNorm (c • A) = ‖c‖ * hsNorm A := by
  have h1 : (hsNorm (c • A)) ^ 2 = (‖c‖ * hsNorm A) ^ 2 := by
    rw [mul_pow, hsNorm_sq_eq_sum_mat, hsNorm_sq_eq_sum_mat, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    simp [Matrix.smul_apply, mul_pow]
  nlinarith [hsNorm_nonneg_mat (c • A), mul_nonneg (norm_nonneg c) (hsNorm_nonneg_mat A)]

lemma hsNorm_neg (A : Matrix n n ℂ) : hsNorm (-A) = hsNorm A := by
  simpa using hsNorm_smul (-1 : ℂ) A

lemma hsNorm_eq_zero_iff_mat {A : Matrix n n ℂ} : hsNorm A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hsq : ∑ i : n, ∑ j : n, ‖A i j‖ ^ 2 = 0 := by
      rw [← hsNorm_sq_eq_sum_mat, h]; norm_num
    ext i j
    have hi : ∑ j' : n, ‖A i j'‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp
        hsq i (Finset.mem_univ i)
    have hij : ‖A i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hi j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
  · rintro rfl; exact hsNorm_zero

lemma hsNorm_mul_left_le (A Y : Matrix n n ℂ) : hsNorm (A * Y) ≤ opNorm A * hsNorm Y := by
  have hsq : (hsNorm (A * Y)) ^ 2 ≤ (opNorm A * hsNorm Y) ^ 2 := by
    rw [mul_pow, hsNorm_sq_eq_sum_mat, hsNorm_sq_eq_sum_mat, Finset.sum_comm,
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j => ‖Y i j‖ ^ 2),
      Finset.mul_sum]
    apply Finset.sum_le_sum; intro j _
    let vj : EuclideanSpace ℂ n := WithLp.toLp 2 fun i => Y i j
    have hle := ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A) vj
    have hsq_j : ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A) vj‖ ^ 2 ≤
        (opNorm A * ‖vj‖) ^ 2 := by
      unfold opNorm; rw [Matrix.cstar_norm_def]
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq_j
    have hcol : ∀ i : n, ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A) vj).ofLp i = (A * Y) i j := by
      intro i
      change ∑ k : n, A i k * Y k j = (A * Y) i j
      rw [Matrix.mul_apply]
    calc ∑ i : n, ‖(A * Y) i j‖ ^ 2
        = ∑ i : n, ‖((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A) vj).ofLp i‖ ^ 2 := by
          apply Finset.sum_congr rfl; intro i _; rw [hcol i]
      _ ≤ opNorm A ^ 2 * ∑ i : n, ‖vj.ofLp i‖ ^ 2 := hsq_j
      _ = opNorm A ^ 2 * ∑ i : n, ‖Y i j‖ ^ 2 := rfl
  nlinarith [hsNorm_nonneg_mat (A * Y), mul_nonneg (opNorm_nonneg A) (hsNorm_nonneg_mat Y)]

lemma hsNorm_mul_right_le (Y B : Matrix n n ℂ) : hsNorm (Y * B) ≤ opNorm B * hsNorm Y := by
  calc hsNorm (Y * B) = hsNorm (Y * B)ᴴ := (hsNorm_conjTranspose _).symm
    _ = hsNorm (Bᴴ * Yᴴ) := by rw [Matrix.conjTranspose_mul]
    _ ≤ opNorm Bᴴ * hsNorm Yᴴ := hsNorm_mul_left_le Bᴴ Yᴴ
    _ = opNorm B * hsNorm Y := by rw [opNorm_conjTranspose, hsNorm_conjTranspose]

lemma hsNorm_add_le (A B : Matrix n n ℂ) : hsNorm (A + B) ≤ hsNorm A + hsNorm B := by
  have hsq : (hsNorm (A + B)) ^ 2 ≤ (hsNorm A + hsNorm B) ^ 2 := by
    let vA : EuclideanSpace ℂ (n × n) := WithLp.toLp 2 fun p => A p.1 p.2
    let vB : EuclideanSpace ℂ (n × n) := WithLp.toLp 2 fun p => B p.1 p.2
    have htri : ‖vA + vB‖ ≤ ‖vA‖ + ‖vB‖ := norm_add_le vA vB
    have htri_sq : ‖vA + vB‖ ^ 2 ≤ (‖vA‖ + ‖vB‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hvA : ‖vA‖ = hsNorm A := by
      have h : ‖vA‖ ^ 2 = (hsNorm A) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, hsNorm_sq_eq_sum_mat]
      nlinarith [norm_nonneg vA, hsNorm_nonneg_mat A]
    have hvB : ‖vB‖ = hsNorm B := by
      have h : ‖vB‖ ^ 2 = (hsNorm B) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, hsNorm_sq_eq_sum_mat]
      nlinarith [norm_nonneg vB, hsNorm_nonneg_mat B]
    have hvAB : ‖vA + vB‖ ^ 2 = (hsNorm (A + B)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, hsNorm_sq_eq_sum_mat]; rfl
    rw [hvAB, hvA, hvB] at htri_sq
    exact htri_sq
  nlinarith [hsNorm_nonneg_mat (A + B), hsNorm_nonneg_mat A, hsNorm_nonneg_mat B]

lemma hsNorm_sub_le (A B : Matrix n n ℂ) : hsNorm (A - B) ≤ hsNorm A + hsNorm B := by
  rw [sub_eq_add_neg]
  exact le_trans (hsNorm_add_le A (-B)) (by rw [hsNorm_neg])

end HSNormProps

section SuperOpHSNormProps

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma hsNorm_bounded_linear (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ Y : Matrix n n ℂ, hsNorm (Φ Y) ≤ M * hsNorm Y := by
  let e : Matrix n n ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (n × n) :=
    { toFun := fun A => WithLp.toLp 2 fun p => A p.1 p.2
      invFun := fun v => Matrix.of fun i j => v.ofLp (i, j)
      left_inv := fun A => by ext i j; rfl
      right_inv := fun v => by ext p; rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he_norm : ∀ A : Matrix n n ℂ, ‖e A‖ = hsNorm A := fun A => by
    have h : ‖e A‖ ^ 2 = (hsNorm A) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, hsNorm_sq_eq_sum_mat]; rfl
    nlinarith [norm_nonneg (e A), hsNorm_nonneg_mat A]
  let T : EuclideanSpace ℂ (n × n) →ₗ[ℂ] EuclideanSpace ℂ (n × n) :=
    e.toLinearMap.comp (Φ.comp e.symm.toLinearMap)
  let Tclm := T.toContinuousLinearMap
  refine ⟨‖Tclm‖, norm_nonneg _, fun Y => ?_⟩
  have h := ContinuousLinearMap.le_opNorm Tclm (e Y)
  have hTY : Tclm (e Y) = e (Φ Y) := by
    change e (Φ (e.symm (e Y))) = e (Φ Y)
    rw [e.symm_apply_apply]
  rw [hTY, he_norm, he_norm] at h
  exact h

private lemma superOpHSNorm_bddAbove (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    BddAbove { r : ℝ | ∃ Y : Matrix n n ℂ, hsNorm Y = 1 ∧ r = hsNorm (Φ Y) } := by
  obtain ⟨M, _, hM⟩ := hsNorm_bounded_linear Φ
  refine ⟨M, ?_⟩
  rintro r ⟨Y, hY, rfl⟩
  simpa [hY] using hM Y

lemma superOpHSNorm_nonneg (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    0 ≤ superOpHSNorm Φ := by
  unfold superOpHSNorm
  by_cases hne : ({ r : ℝ | ∃ Y : Matrix n n ℂ, hsNorm Y = 1 ∧ r = hsNorm (Φ Y) }).Nonempty
  · obtain ⟨r, Y, hY, rfl⟩ := hne
    exact le_trans (hsNorm_nonneg_mat _) (le_csSup (superOpHSNorm_bddAbove Φ) ⟨Y, hY, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

lemma superOpHSNorm_le_of_bound (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ Y : Matrix n n ℂ, hsNorm (Φ Y) ≤ C * hsNorm Y) :
    superOpHSNorm Φ ≤ C := by
  unfold superOpHSNorm
  by_cases hne : ({ r : ℝ | ∃ Y : Matrix n n ℂ, hsNorm Y = 1 ∧ r = hsNorm (Φ Y) }).Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨Y, hY, rfl⟩
    simpa [hY] using h Y
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hC

lemma hsNorm_apply_le (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (Y : Matrix n n ℂ) :
    hsNorm (Φ Y) ≤ superOpHSNorm Φ * hsNorm Y := by
  by_cases hY0 : hsNorm Y = 0
  · have hY : Y = 0 := hsNorm_eq_zero_iff_mat.mp hY0
    subst hY; simp [hsNorm_zero]
  · have hYpos : 0 < hsNorm Y := lt_of_le_of_ne (hsNorm_nonneg_mat Y) (Ne.symm hY0)
    let Y' : Matrix n n ℂ := (((hsNorm Y)⁻¹ : ℝ) : ℂ) • Y
    have hY'norm : hsNorm Y' = 1 := by
      dsimp only [Y']
      rw [hsNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hYpos),
        inv_mul_cancel₀ hYpos.ne']
    have hmem : hsNorm (Φ Y') ∈
        { r : ℝ | ∃ Z : Matrix n n ℂ, hsNorm Z = 1 ∧ r = hsNorm (Φ Z) } :=
      ⟨Y', hY'norm, rfl⟩
    have hle : hsNorm (Φ Y') ≤ superOpHSNorm Φ :=
      le_csSup (superOpHSNorm_bddAbove Φ) hmem
    have hscale : hsNorm (Φ Y') = (hsNorm Y)⁻¹ * hsNorm (Φ Y) := by
      dsimp only [Y']
      rw [map_smul, hsNorm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hYpos)]
    rw [hscale, inv_mul_le_iff₀ hYpos] at hle
    linarith

lemma superOpHSNorm_add_le (Φ Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    superOpHSNorm (Φ + Ψ) ≤ superOpHSNorm Φ + superOpHSNorm Ψ := by
  refine superOpHSNorm_le_of_bound (Φ + Ψ)
    (add_nonneg (superOpHSNorm_nonneg Φ) (superOpHSNorm_nonneg Ψ)) fun Y => ?_
  calc hsNorm ((Φ + Ψ) Y) = hsNorm (Φ Y + Ψ Y) := rfl
    _ ≤ hsNorm (Φ Y) + hsNorm (Ψ Y) := hsNorm_add_le _ _
    _ ≤ superOpHSNorm Φ * hsNorm Y + superOpHSNorm Ψ * hsNorm Y :=
        add_le_add (hsNorm_apply_le Φ Y) (hsNorm_apply_le Ψ Y)
    _ = (superOpHSNorm Φ + superOpHSNorm Ψ) * hsNorm Y := by ring

lemma superOpHSNorm_neg (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    superOpHSNorm (-Φ) = superOpHSNorm Φ := by
  unfold superOpHSNorm
  congr 1; ext r
  simp only [Set.mem_ofPred_eq, LinearMap.neg_apply, hsNorm_neg]

lemma superOpHSNorm_sub_le (Φ Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    superOpHSNorm (Φ - Ψ) ≤ superOpHSNorm Φ + superOpHSNorm Ψ := by
  rw [sub_eq_add_neg]
  exact le_trans (superOpHSNorm_add_le Φ (-Ψ)) (by rw [superOpHSNorm_neg])

lemma superOpHSNorm_comp_le (Φ Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    superOpHSNorm (Φ.comp Ψ) ≤ superOpHSNorm Φ * superOpHSNorm Ψ := by
  refine superOpHSNorm_le_of_bound (Φ.comp Ψ)
    (mul_nonneg (superOpHSNorm_nonneg Φ) (superOpHSNorm_nonneg Ψ)) fun Y => ?_
  calc hsNorm (Φ (Ψ Y)) ≤ superOpHSNorm Φ * hsNorm (Ψ Y) := hsNorm_apply_le Φ (Ψ Y)
    _ ≤ superOpHSNorm Φ * (superOpHSNorm Ψ * hsNorm Y) :=
        mul_le_mul_of_nonneg_left (hsNorm_apply_le Ψ Y) (superOpHSNorm_nonneg Φ)
    _ = (superOpHSNorm Φ * superOpHSNorm Ψ) * hsNorm Y := by ring

lemma hsNorm_isDoubledUnitary {U : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hU : IsDoubledUnitary U) (Y : Matrix n n ℂ) : hsNorm (U Y) = hsNorm Y := by
  unfold hsNorm
  have h := hU Y Y
  unfold hsInner at h
  rw [h]

lemma superOpHSNorm_isDoubledUnitary_le {U : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hU : IsDoubledUnitary U) : superOpHSNorm U ≤ 1 :=
  superOpHSNorm_le_of_bound U zero_le_one fun Y => by rw [hsNorm_isDoubledUnitary hU, one_mul]

lemma superOpHSNorm_lrMul_le (A B : Matrix n n ℂ) :
    superOpHSNorm
      ({ toFun := fun Y => A * Y * B
         map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
         map_smul' := fun c X => by simp } : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) ≤
      opNorm A * opNorm B := by
  refine superOpHSNorm_le_of_bound _ (mul_nonneg (opNorm_nonneg A) (opNorm_nonneg B)) fun Y => ?_
  calc hsNorm (A * Y * B) ≤ opNorm B * hsNorm (A * Y) := hsNorm_mul_right_le (A * Y) B
    _ ≤ opNorm B * (opNorm A * hsNorm Y) :=
        mul_le_mul_of_nonneg_left (hsNorm_mul_left_le A Y) (opNorm_nonneg B)
    _ = (opNorm A * opNorm B) * hsNorm Y := by ring

end SuperOpHSNormProps

section SuperOpCBNormProps

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma opNorm_bounded_linear (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ O : Matrix n n ℂ, opNorm (Φ O) ≤ M * opNorm O := by
  let Φclm := Φ.toContinuousLinearMap
  refine ⟨‖Φclm‖, norm_nonneg _, fun O => ?_⟩
  exact ContinuousLinearMap.le_opNorm Φclm O

private lemma superOpOpNorm_bddAbove (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    BddAbove { r : ℝ | ∃ O : Matrix n n ℂ, opNorm O = 1 ∧ r = opNorm (Φ O) } := by
  obtain ⟨M, _, hM⟩ := opNorm_bounded_linear Φ
  refine ⟨M, ?_⟩
  rintro r ⟨O, hO, rfl⟩
  simpa [hO] using hM O

lemma superOpOpNorm_nonneg (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    0 ≤ superOpOpNorm Φ := by
  unfold superOpOpNorm
  by_cases hne : ({ r : ℝ | ∃ O : Matrix n n ℂ, opNorm O = 1 ∧ r = opNorm (Φ O) }).Nonempty
  · obtain ⟨r, O, hO, rfl⟩ := hne
    exact le_trans (opNorm_nonneg _) (le_csSup (superOpOpNorm_bddAbove Φ) ⟨O, hO, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

lemma superOpOpNorm_le_of_bound (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ O : Matrix n n ℂ, opNorm (Φ O) ≤ C * opNorm O) :
    superOpOpNorm Φ ≤ C := by
  unfold superOpOpNorm
  by_cases hne : ({ r : ℝ | ∃ O : Matrix n n ℂ, opNorm O = 1 ∧ r = opNorm (Φ O) }).Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨O, hO, rfl⟩
    simpa [hO] using h O
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hC

lemma opNorm_apply_le (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (O : Matrix n n ℂ) :
    opNorm (Φ O) ≤ superOpOpNorm Φ * opNorm O := by
  by_cases hO0 : opNorm O = 0
  · have hO : O = 0 := norm_eq_zero.mp hO0
    subst hO; simp [opNorm]
  · have hOpos : 0 < opNorm O := lt_of_le_of_ne (opNorm_nonneg O) (Ne.symm hO0)
    let O' : Matrix n n ℂ := (((opNorm O)⁻¹ : ℝ) : ℂ) • O
    have hO'norm : opNorm O' = 1 := by
      dsimp only [O']
      rw [opNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hOpos),
        inv_mul_cancel₀ hOpos.ne']
    have hle : opNorm (Φ O') ≤ superOpOpNorm Φ :=
      le_csSup (superOpOpNorm_bddAbove Φ) ⟨O', hO'norm, rfl⟩
    have hscale : opNorm (Φ O') = (opNorm O)⁻¹ * opNorm (Φ O) := by
      dsimp only [O']
      rw [map_smul, opNorm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hOpos)]
    rw [hscale, inv_mul_le_iff₀ hOpos] at hle
    linarith

lemma superOpTensorId_add (k : ℕ) (Φ Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    superOpTensorId k (Φ + Ψ) = superOpTensorId k Φ + superOpTensorId k Ψ := by
  ext M p q; rfl

lemma superOpTensorId_neg (k : ℕ) (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    superOpTensorId k (-Φ) = -superOpTensorId k Φ := by
  ext M p q; rfl

lemma superOpTensorId_smul (k : ℕ) (c : ℂ) (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    superOpTensorId k (c • Φ) = c • superOpTensorId k Φ := by
  ext M p q; rfl

lemma superOpTensorId_sum {ι : Type*} (s : Finset ι) (k : ℕ)
    (Φ : ι → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)) :
    superOpTensorId k (∑ i ∈ s, Φ i) = ∑ i ∈ s, superOpTensorId k (Φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext M p q; simp [superOpTensorId]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, superOpTensorId_add, ih, Finset.sum_insert ha]

/-- Operator norm of `A ⊗ I_k` on `n × Fin k` is bounded by `opNorm A`. -/
lemma opNorm_kroneckerId_le (k : ℕ) (A : Matrix n n ℂ) :
    opNorm (Matrix.of fun (p q : n × Fin k) => if p.2 = q.2 then A p.1 q.1 else 0) ≤ opNorm A := by
  let Ak : Matrix (n × Fin k) (n × Fin k) ℂ :=
    Matrix.of fun p q => if p.2 = q.2 then A p.1 q.1 else 0
  change opNorm Ak ≤ opNorm A
  unfold opNorm
  rw [Matrix.cstar_norm_def, Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  have hsq : ‖(Matrix.toEuclideanCLM (n := n × Fin k) (𝕜 := ℂ) Ak) v‖ ^ 2 ≤
      (‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
    apply Finset.sum_le_sum; intro c _
    let vc : EuclideanSpace ℂ n := WithLp.toLp 2 fun i => v.ofLp (i, c)
    have hle := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A) vc
    have hsq_c : ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A) vc‖ ^ 2 ≤
        ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A‖ ^ 2 * ‖vc‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq_c
    have hmv : ∀ i : n, ((Matrix.toEuclideanCLM (n := n × Fin k) (𝕜 := ℂ) Ak) v).ofLp (i, c) =
        ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A) vc).ofLp i := by
      intro i
      change ∑ q : n × Fin k, (if c = q.2 then A i q.1 else 0) * v.ofLp q =
        ∑ j : n, A i j * v.ofLp (j, c)
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hc'; simp [Ne.symm hc']
      · intro h; exact absurd (Finset.mem_univ c) h
    calc ∑ i : n, ‖((Matrix.toEuclideanCLM (n := n × Fin k) (𝕜 := ℂ) Ak) v).ofLp (i, c)‖ ^ 2
        = ∑ i : n, ‖((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A) vc).ofLp i‖ ^ 2 := by
          apply Finset.sum_congr rfl; intro i _; rw [hmv i]
      _ ≤ ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A‖ ^ 2 * ∑ i : n, ‖vc.ofLp i‖ ^ 2 := hsq_c
      _ = ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A‖ ^ 2 * ∑ i : n, ‖v.ofLp (i, c)‖ ^ 2 := rfl
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

/-- `superOpTensorId k (O ↦ A * O * B)` is simply `(A ⊗ I_k) * M * (B ⊗ I_k)`. -/
lemma superOpTensorId_lrMul (k : ℕ) (A B : Matrix n n ℂ)
    (M : Matrix (n × Fin k) (n × Fin k) ℂ) :
    superOpTensorId k
      ({ toFun := fun O => A * O * B
         map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
         map_smul' := fun c X => by simp } : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) M =
    (Matrix.of fun (p q : n × Fin k) => if p.2 = q.2 then A p.1 q.1 else 0) * M *
    (Matrix.of fun (p q : n × Fin k) => if p.2 = q.2 then B p.1 q.1 else 0) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [superOpTensorId, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.mul_apply]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro l _
  rw [Finset.sum_eq_single b]
  · simp only [↓reduceIte]
    congr 1
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro r _
    rw [Finset.sum_eq_single a]
    · simp
    · intro c' _ hc'; simp [Ne.symm hc']
    · intro h; exact absurd (Finset.mem_univ a) h
  · intro c' _ hc'; simp [hc']
  · intro h; exact absurd (Finset.mem_univ b) h

lemma superOpCBNorm_le_of_bound (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (k : ℕ), 1 ≤ k → ∀ M : Matrix (n × Fin k) (n × Fin k) ℂ,
      opNorm (superOpTensorId k Φ M) ≤ C * opNorm M) :
    superOpCBNorm Φ ≤ C := by
  unfold superOpCBNorm
  have hne : ({ r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ r = superOpOpNorm (superOpTensorId k Φ) }).Nonempty :=
    ⟨superOpOpNorm (superOpTensorId 1 Φ), 1, le_rfl, rfl⟩
  refine csSup_le hne ?_
  rintro r ⟨k, hk, rfl⟩
  exact superOpOpNorm_le_of_bound _ hC (h k hk)

lemma superOpCBNorm_lrMul_le (A B : Matrix n n ℂ) :
    superOpCBNorm
      ({ toFun := fun O => A * O * B
         map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
         map_smul' := fun c X => by simp } : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) ≤
      opNorm A * opNorm B := by
  refine superOpCBNorm_le_of_bound _ (mul_nonneg (opNorm_nonneg A) (opNorm_nonneg B)) fun k _ M => ?_
  rw [superOpTensorId_lrMul]
  have hA := opNorm_kroneckerId_le k A
  have hB := opNorm_kroneckerId_le k B
  calc opNorm _ ≤ (opNorm (Matrix.of fun (p q : n × Fin k) => if p.2 = q.2 then A p.1 q.1 else 0) *
          opNorm M) *
          opNorm (Matrix.of fun (p q : n × Fin k) => if p.2 = q.2 then B p.1 q.1 else 0) :=
        le_trans (opNorm_mul_le _ _)
          (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _))
    _ ≤ (opNorm A * opNorm M) * opNorm B :=
        mul_le_mul (mul_le_mul_of_nonneg_right hA (opNorm_nonneg M)) hB (opNorm_nonneg _)
          (mul_nonneg (opNorm_nonneg A) (opNorm_nonneg M))
    _ = (opNorm A * opNorm B) * opNorm M := by ring

lemma superOpCBNorm_leftMul_le (A : Matrix n n ℂ) :
    superOpCBNorm
      ({ toFun := fun O => A * O
         map_add' := fun X Y => Matrix.mul_add A X Y
         map_smul' := fun c X => Matrix.mul_smul A c X } : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) ≤
      opNorm A := by
  refine superOpCBNorm_le_of_bound _ (opNorm_nonneg A) fun k hk M => ?_
  have heq :
      ({ toFun := fun O => A * O
         map_add' := fun X Y => Matrix.mul_add A X Y
         map_smul' := fun c X => Matrix.mul_smul A c X } : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) =
      ({ toFun := fun O => A * O * 1
         map_add' := fun X Y => by simp [Matrix.mul_add]
         map_smul' := fun c X => by simp } : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) := by
    ext O i j; simp
  rw [heq, superOpTensorId_lrMul]
  have h1 : (Matrix.of fun (p q : n × Fin k) => if p.2 = q.2 then (1 : Matrix n n ℂ) p.1 q.1 else 0) =
      (1 : Matrix (n × Fin k) (n × Fin k) ℂ) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hab : a = b
    · subst hab; by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · simp [hab, Prod.mk.injEq]
  rw [h1, Matrix.mul_one]
  exact le_trans (opNorm_mul_le _ _)
    (mul_le_mul_of_nonneg_right (opNorm_kroneckerId_le k A) (opNorm_nonneg M))

lemma superOpCBNorm_rightMul_le (B : Matrix n n ℂ) :
    superOpCBNorm
      ({ toFun := fun O => O * B
         map_add' := fun X Y => Matrix.add_mul X Y B
         map_smul' := fun c X => Matrix.smul_mul c X B } : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) ≤
      opNorm B := by
  refine superOpCBNorm_le_of_bound _ (opNorm_nonneg B) fun k hk M => ?_
  have heq :
      ({ toFun := fun O => O * B
         map_add' := fun X Y => Matrix.add_mul X Y B
         map_smul' := fun c X => Matrix.smul_mul c X B } : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) =
      ({ toFun := fun O => 1 * O * B
         map_add' := fun X Y => by simp [Matrix.add_mul]
         map_smul' := fun c X => by simp } : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) := by
    ext O i j; simp
  rw [heq, superOpTensorId_lrMul]
  have h1 : (Matrix.of fun (p q : n × Fin k) => if p.2 = q.2 then (1 : Matrix n n ℂ) p.1 q.1 else 0) =
      (1 : Matrix (n × Fin k) (n × Fin k) ℂ) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hab : a = b
    · subst hab; by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · simp [hab, Prod.mk.injEq]
  rw [h1, Matrix.one_mul]
  calc opNorm _ ≤ opNorm M * opNorm (Matrix.of fun (p q : n × Fin k) => if p.2 = q.2 then B p.1 q.1 else 0) :=
        opNorm_mul_le _ _
    _ ≤ opNorm M * opNorm B := mul_le_mul_of_nonneg_left (opNorm_kroneckerId_le k B) (opNorm_nonneg M)
    _ = opNorm B * opNorm M := mul_comm _ _

/-- Every superoperator on a finite-dimensional matrix algebra has finite CB-norm (via
boundedness of `k`-amplifications of each matrix-unit rank-1 map `O ↦ E_{a,b} * O * E_{c,d}` —
here we directly prove `superOpCBNorm_add_le` for any pair of maps with explicit bounds). -/
lemma superOpCBNorm_add_le_of_bounds {Φ Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (h₁ : ∀ (k : ℕ), 1 ≤ k → ∀ M : Matrix (n × Fin k) (n × Fin k) ℂ,
      opNorm (superOpTensorId k Φ M) ≤ C₁ * opNorm M)
    (h₂ : ∀ (k : ℕ), 1 ≤ k → ∀ M : Matrix (n × Fin k) (n × Fin k) ℂ,
      opNorm (superOpTensorId k Ψ M) ≤ C₂ * opNorm M) :
    superOpCBNorm (Φ + Ψ) ≤ C₁ + C₂ := by
  refine superOpCBNorm_le_of_bound (Φ + Ψ) (add_nonneg hC₁ hC₂) fun k hk M => ?_
  rw [superOpTensorId_add, LinearMap.add_apply]
  calc opNorm (superOpTensorId k Φ M + superOpTensorId k Ψ M)
      ≤ opNorm (superOpTensorId k Φ M) + opNorm (superOpTensorId k Ψ M) := opNorm_add_le _ _
    _ ≤ C₁ * opNorm M + C₂ * opNorm M := add_le_add (h₁ k hk M) (h₂ k hk M)
    _ = (C₁ + C₂) * opNorm M := by ring

lemma superOpTensorId_le_of_cb_integral {ι : Type*} [MeasurableSpace ι]
    {μ : MeasureTheory.Measure ι}
    (Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (Φ : ι → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ))
    (g : ι → ℝ) (hg : MeasureTheory.Integrable g μ)
    (hΨ_eq : ∀ O : Matrix n n ℂ, Ψ O = ∫ t, Φ t O ∂μ)
    (hΦ_int : ∀ O : Matrix n n ℂ, MeasureTheory.Integrable (fun t => Φ t O) μ)
    (hΦ_bd : ∀ (k : ℕ), 1 ≤ k → ∀ M : Matrix (n × Fin k) (n × Fin k) ℂ, ∀ t : ι,
      opNorm (superOpTensorId k (Φ t) M) ≤ g t * opNorm M)
    (hΦ_meas : ∀ (k : ℕ), 1 ≤ k → ∀ M : Matrix (n × Fin k) (n × Fin k) ℂ,
      MeasureTheory.AEStronglyMeasurable (fun t => superOpTensorId k (Φ t) M) μ) :
    ∀ (k : ℕ), 1 ≤ k → ∀ M : Matrix (n × Fin k) (n × Fin k) ℂ,
      opNorm (superOpTensorId k Ψ M) ≤ (∫ t, g t ∂μ) * opNorm M := by
  intro k hk M
  have hM_int : MeasureTheory.Integrable (fun t => superOpTensorId k (Φ t) M) μ := by
    refine (hg.mul_const (opNorm M)).mono' (hΦ_meas k hk M) (Filter.Eventually.of_forall fun t => ?_)
    exact hΦ_bd k hk M t
  have hM_eq : superOpTensorId k Ψ M = ∫ t, superOpTensorId k (Φ t) M ∂μ := by
    ext ⟨i, a⟩ ⟨j, b⟩
    let evalEntry : Matrix (n × Fin k) (n × Fin k) ℂ →L[ℂ] ℂ :=
      ({ toFun := fun X => X (i, a) (j, b)
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : Matrix (n × Fin k) (n × Fin k) ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap
    let evalSmall : Matrix n n ℂ →L[ℂ] ℂ :=
      ({ toFun := fun X => X i j
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : Matrix n n ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap
    have hR := evalEntry.integral_comp_comm hM_int
    let block : Matrix n n ℂ := Matrix.of fun i' j' => M (i', a) (j', b)
    have hL := evalSmall.integral_comp_comm (hΦ_int block)
    change evalSmall (Ψ block) = evalEntry (∫ t, superOpTensorId k (Φ t) M ∂μ)
    rw [hΨ_eq block, ← hL, ← hR]
    rfl
  rw [hM_eq]
  calc opNorm (∫ t, superOpTensorId k (Φ t) M ∂μ)
      ≤ ∫ t, opNorm (superOpTensorId k (Φ t) M) ∂μ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ t, g t * opNorm M ∂μ :=
        MeasureTheory.integral_mono hM_int.norm (hg.mul_const _) (hΦ_bd k hk M)
    _ = (∫ t, g t ∂μ) * opNorm M := MeasureTheory.integral_mul_const _ _

end SuperOpCBNormProps

section SupportProps

lemma superOpSupportedIn_add {d q : ℕ} {X Λ : Finset (Site d)} {hX : X ⊆ Λ}
    {Φ Ψ : SuperOp d q Λ} (hΦ : SuperOpSupportedIn X hX Φ) (hΨ : SuperOpSupportedIn X hX Ψ) :
    SuperOpSupportedIn X hX (Φ + Ψ) := by
  obtain ⟨Φ₀, hΦ₀⟩ := hΦ
  obtain ⟨Ψ₀, hΨ₀⟩ := hΨ
  refine ⟨Φ₀ + Ψ₀, fun A B => ?_⟩
  simp only [LinearMap.add_apply, embedOp_add, Matrix.add_mul, hΦ₀, hΨ₀]

lemma superOpSupportedIn_smul {d q : ℕ} {X Λ : Finset (Site d)} {hX : X ⊆ Λ}
    {Φ : SuperOp d q Λ} (c : ℂ) (hΦ : SuperOpSupportedIn X hX Φ) :
    SuperOpSupportedIn X hX (c • Φ) := by
  obtain ⟨Φ₀, hΦ₀⟩ := hΦ
  refine ⟨c • Φ₀, fun A B => ?_⟩
  simp only [LinearMap.smul_apply, embedOp_smul, Matrix.smul_mul, hΦ₀]

lemma superOpSupportedIn_sum {d q : ℕ} {X Λ : Finset (Site d)} {hX : X ⊆ Λ}
    {ι : Type*} (s : Finset ι) (Φ : ι → SuperOp d q Λ)
    (hΦ : ∀ i ∈ s, SuperOpSupportedIn X hX (Φ i)) :
    SuperOpSupportedIn X hX (∑ i ∈ s, Φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun A B => by simp [embedOp_zero]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact superOpSupportedIn_add (hΦ a (Finset.mem_insert_self a s))
      (ih fun i hi => hΦ i (Finset.mem_insert_of_mem hi))

lemma superOpSupportedIn_comp {d q : ℕ} {X Λ : Finset (Site d)} {hX : X ⊆ Λ}
    {Φ Ψ : SuperOp d q Λ} (hΦ : SuperOpSupportedIn X hX Φ) (hΨ : SuperOpSupportedIn X hX Ψ) :
    SuperOpSupportedIn X hX (Φ.comp Ψ) := by
  obtain ⟨Φ₀, hΦ₀⟩ := hΦ
  obtain ⟨Ψ₀, hΨ₀⟩ := hΨ
  refine ⟨Φ₀.comp Ψ₀, fun A B => ?_⟩
  simp only [LinearMap.comp_apply, hΨ₀, hΦ₀]

lemma superOpSupportedIn_lrMul {d q : ℕ} {X Λ : Finset (Site d)} (hX : X ⊆ Λ)
    (U V : Op d q X) :
    SuperOpSupportedIn X hX
      ({ toFun := fun O => embedOp hX U * O * embedOp hX V
         map_add' := fun A B => by simp [Matrix.mul_add, Matrix.add_mul]
         map_smul' := fun c A => by simp } : SuperOp d q Λ) := by
  refine ⟨{ toFun := fun O => U * O * V
            map_add' := fun A B => by simp [Matrix.mul_add, Matrix.add_mul]
            map_smul' := fun c A => by simp }, fun A B => ?_⟩
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  have hcomm : embedOp Finset.sdiff_subset B * embedOp hX V =
      embedOp hX V * embedOp Finset.sdiff_subset B :=
    embedOp_comm_of_disjoint Finset.sdiff_subset hX Finset.disjoint_sdiff.symm B V
  calc embedOp hX U * (embedOp hX A * embedOp Finset.sdiff_subset B) * embedOp hX V
      = (embedOp hX U * embedOp hX A) * (embedOp Finset.sdiff_subset B * embedOp hX V) := by
        simp only [Matrix.mul_assoc]
    _ = (embedOp hX U * embedOp hX A) * (embedOp hX V * embedOp Finset.sdiff_subset B) := by
        rw [hcomm]
    _ = (embedOp hX U * embedOp hX A * embedOp hX V) * embedOp Finset.sdiff_subset B := by
        simp only [Matrix.mul_assoc]
    _ = embedOp hX (U * A * V) * embedOp Finset.sdiff_subset B := by
        rw [embedOp_mul, embedOp_mul]

end SupportProps

end QuantumThermalization
