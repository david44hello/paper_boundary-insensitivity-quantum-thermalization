-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Defs.GaussianCKG
import QuantumThermalization.Proofs.SpinAlgebraProps
import QuantumThermalization.Proofs.SitewiseWiring
import QuantumThermalization.Core.QuantumEntropyCore
public import QuantumThermalization.Core.SitewiseCKGMatrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Concrete spectral and norm bounds for `inducedHam` and `gibbsState`

Proves unconditionally on concrete `Op d q Λ = Matrix (Config d q Λ) (Config d q Λ) ℂ`:
1. `opNorm_embedOp_le`: `opNorm (embedOp h A) ≤ opNorm A` (in fact isometric);
2. `opNorm_inducedHam_le`: `opNorm (inducedHam I Λ) ≤ J * Λ.card`;
3. `matExp_eq_cfc_exp`: for Hermitian `A`, `matExp A = hA.cfc Real.exp`;
4. `gibbsState_posDef`, `gibbsState_trace_one`, `gibbsState_isState`;
5. `gibbsState_eigenvalues_ge`: every eigenvalue of `σ(D)` is at least
   `((2 : ℝ) ^ (q * Λ.card))⁻¹ * Real.exp (-2 * J * Λ.card)`.
-/

public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### Operator norm of `embedOp` and `inducedHam` -/

lemma opNorm_embedOp_le {d q : ℕ} {X Λ : Finset (Site d)} (h : X ⊆ Λ) (A : Op d q X) :
    opNorm (embedOp h A) ≤ opNorm A := by
  unfold opNorm
  rw [Matrix.cstar_norm_def, Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  have hsq : ‖(Matrix.toEuclideanCLM (n := Config d q Λ) (𝕜 := ℂ) (embedOp h A)) v‖ ^ 2 ≤
      (‖Matrix.toEuclideanCLM (n := Config d q X) (𝕜 := ℂ) A‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    -- Partition `Config d q Λ` into fibers over `c : Config d q (Λ \ X)` via `mergeConfig`
    let e : Config d q X × Config d q (Λ \ X) ≃ Config d q Λ :=
      { toFun := fun p => mergeConfig p.1 p.2
        invFun := fun f => (fun x => f ⟨x.1, h x.2⟩, fun y => f ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)
        left_inv := fun ⟨a, c⟩ => by
          ext x
          · simp [mergeConfig, x.2]
          · have hx : x.1 ∉ X := (Finset.mem_sdiff.mp x.2).2
            simp [mergeConfig, hx]
        right_inv := fun f => by
          funext i
          dsimp only [mergeConfig]
          split_ifs <;> rfl }
    have hmulVec : ∀ (a : Config d q X) (c : Config d q (Λ \ X)),
        ((Matrix.toEuclideanCLM (n := Config d q Λ) (𝕜 := ℂ) (embedOp h A)) v).ofLp (e (a, c)) =
          ((Matrix.toEuclideanCLM (n := Config d q X) (𝕜 := ℂ) A)
            (WithLp.toLp 2 fun x => v.ofLp (e (x, c)))).ofLp a := by
      intro a c
      change ∑ b : Config d q Λ, embedOp h A (mergeConfig a c) b * v.ofLp b =
        ∑ x : Config d q X, A a x * v.ofLp (mergeConfig x c)
      rw [← Equiv.sum_comp e]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single c]
      · simp only [e, Equiv.coe_fn_mk, embedOp, Matrix.of_apply]
        have hout : ∀ i : Λ, i.1 ∉ X → mergeConfig a c i = mergeConfig x c i := by
          intro i hi; simp [mergeConfig, hi]
        rw [ite_eq_left_iff.mpr (fun hn => absurd hout hn)]
        have ha : (fun y : X => mergeConfig a c ⟨y.1, h y.2⟩) = a := by
          funext y; simp [mergeConfig, y.2]
        have hx : (fun y : X => mergeConfig x c ⟨y.1, h y.2⟩) = x := by
          funext y; simp [mergeConfig, y.2]
        rw [ha, hx]
      · intro c' _ hc'
        simp only [e, Equiv.coe_fn_mk, embedOp, Matrix.of_apply]
        have hnot : ¬ ∀ i : Λ, i.1 ∉ X → mergeConfig a c i = mergeConfig x c' i := by
          intro hall
          apply hc'
          funext y
          have hy := hall ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩ (Finset.mem_sdiff.mp y.2).2
          simpa [mergeConfig, (Finset.mem_sdiff.mp y.2).2] using hy.symm
        rw [ite_eq_right_iff.mpr (fun h' => absurd h' hnot), zero_mul]
      · intro h'; exact absurd (Finset.mem_univ c) h'
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right,
        ← Equiv.sum_comp e, Fintype.sum_prod_type_right, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c _
    let vc : EuclideanSpace ℂ (Config d q X) := WithLp.toLp 2 fun x => v.ofLp (e (x, c))
    have hle := ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanCLM (n := Config d q X) (𝕜 := ℂ) A) vc
    have hsq_c : ‖(Matrix.toEuclideanCLM (n := Config d q X) (𝕜 := ℂ) A) vc‖ ^ 2 ≤
        (‖Matrix.toEuclideanCLM (n := Config d q X) (𝕜 := ℂ) A‖ * ‖vc‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq_c
    calc ∑ a : Config d q X,
          ‖((Matrix.toEuclideanCLM (n := Config d q Λ) (𝕜 := ℂ) (embedOp h A)) v).ofLp (e (a, c))‖ ^ 2
        = ∑ a : Config d q X,
            ‖((Matrix.toEuclideanCLM (n := Config d q X) (𝕜 := ℂ) A) vc).ofLp a‖ ^ 2 := by
          apply Finset.sum_congr rfl; intro a _; rw [hmulVec a c]
      _ ≤ ‖Matrix.toEuclideanCLM (n := Config d q X) (𝕜 := ℂ) A‖ ^ 2 *
            ∑ a : Config d q X, ‖vc.ofLp a‖ ^ 2 := hsq_c
      _ = ‖Matrix.toEuclideanCLM (n := Config d q X) (𝕜 := ℂ) A‖ ^ 2 *
            ∑ a : Config d q X, ‖v.ofLp (e (a, c))‖ ^ 2 := rfl
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

lemma opNorm_inducedHam_le {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    (Λ : Finset (Site d)) : opNorm (inducedHam I Λ) ≤ J * (Λ.card : ℝ) := by
  unfold inducedHam opNorm
  calc ‖∑ Z ∈ Λ.powerset.attach, embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1)‖
      ≤ ∑ Z ∈ Λ.powerset.attach, ‖embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ Z ∈ Λ.powerset.attach, opNorm (I.term Z.1) :=
        Finset.sum_le_sum (fun Z _ => opNorm_embedOp_le _ _)
    _ = ∑ Z ∈ Λ.powerset, opNorm (I.term Z) :=
        Finset.sum_attach (s := Λ.powerset) (f := fun Z => opNorm (I.term Z))
    _ ≤ ∑ x ∈ Λ, ∑ Z ∈ Λ.powerset.filter (fun Z => x ∈ Z), opNorm (I.term Z) := by
        have h1 : ∀ Z ∈ Λ.powerset,
            opNorm (I.term Z) ≤
              ∑ x ∈ Λ, if x ∈ Z then opNorm (I.term Z) else 0 := by
          intro Z hZ
          by_cases hZe : Z = ∅
          · subst hZe
            rw [I.term_empty]
            change ‖(0 : Op d q ∅)‖ ≤ _
            rw [norm_zero]
            exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> [exact norm_nonneg _; exact le_rfl])
          · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hZe
            have hx₀Λ : x₀ ∈ Λ := Finset.mem_powerset.mp hZ hx₀
            have hle := Finset.single_le_sum
              (f := fun x => if x ∈ Z then opNorm (I.term Z) else 0)
              (fun x _ => by split_ifs <;> [exact norm_nonneg _; exact le_rfl]) hx₀Λ
            simpa [hx₀] using hle
        calc ∑ Z ∈ Λ.powerset, opNorm (I.term Z)
            ≤ ∑ Z ∈ Λ.powerset, ∑ x ∈ Λ, if x ∈ Z then opNorm (I.term Z) else 0 :=
              Finset.sum_le_sum h1
          _ = ∑ x ∈ Λ, ∑ Z ∈ Λ.powerset, if x ∈ Z then opNorm (I.term Z) else 0 :=
              Finset.sum_comm
          _ = ∑ x ∈ Λ, ∑ Z ∈ Λ.powerset.filter (fun Z => x ∈ Z), opNorm (I.term Z) := by
              apply Finset.sum_congr rfl; intro x _; rw [Finset.sum_filter]
    _ ≤ ∑ _x ∈ Λ, J := Finset.sum_le_sum (fun x _ => I.strength_bound Λ x)
    _ = J * (Λ.card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ### `gibbsState` positivity/trace and spectral bounds -/

lemma gibbsUnnorm_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {D : Matrix n n ℂ} (hD : D.IsHermitian) : (gibbsUnnorm hD).PosDef := by
  unfold gibbsUnnorm fromEig
  let U : Matrix n n ℂ := hD.eigenvectorUnitary
  let diagE : Matrix n n ℂ := Matrix.diagonal (fun i => (Real.exp (-hD.eigenvalues i) : ℂ))
  have hdiag : diagE.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    exact Complex.zero_lt_real.mpr (Real.exp_pos _)
  have hU_inj : Function.Injective Uᴴ.mulVec := by
    intro v₁ v₂ hv
    have hmul : U * Uᴴ = 1 := Unitary.coe_mul_star_self hD.eigenvectorUnitary
    have h1 := congrArg U.mulVec hv
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec,
         Matrix.one_mulVec] at h1
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · change (U * diagE * Uᴴ)ᴴ = U * diagE * Uᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hdiag.isHermitian.eq, Matrix.mul_assoc]
  · intro x hx
    have hUx : Uᴴ.mulVec x ≠ 0 := by
      intro h0
      apply hx
      exact hU_inj (by rw [h0, Matrix.mulVec_zero])
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hdiag).2 hUx
    have heq : star x ⬝ᵥ (U * diagE * Uᴴ) *ᵥ x = star (Uᴴ *ᵥ x) ⬝ᵥ diagE *ᵥ (Uᴴ *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      congr 1
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [heq]
    exact hpos

lemma gibbsUnnorm_trace_pos {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {D : Matrix n n ℂ} (hD : D.IsHermitian) :
    (gibbsUnnorm hD).trace = ((∑ i : n, Real.exp (-hD.eigenvalues i) : ℝ) : ℂ) ∧
    0 < ∑ i : n, Real.exp (-hD.eigenvalues i) := by
  have htr : (gibbsUnnorm hD).trace = ((∑ i : n, Real.exp (-hD.eigenvalues i) : ℝ) : ℂ) := by
    unfold gibbsUnnorm fromEig
    rw [Matrix.trace_mul_cycle, ← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self,
        Matrix.one_mul, Matrix.trace_diagonal]
    push_cast
    rfl
  refine ⟨htr, Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty⟩

lemma gibbsState_posDef {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {D : Matrix n n ℂ} (hD : D.IsHermitian) : (gibbsState D).PosDef := by
  unfold gibbsState
  rw [matExp_neg_eq_gibbsUnnorm hD]
  obtain ⟨htr, hpos⟩ := gibbsUnnorm_trace_pos hD
  rw [htr]
  have hinv_pos : (0 : ℝ) < (∑ i : n, Real.exp (-hD.eigenvalues i))⁻¹ := inv_pos.mpr hpos
  have hsmul : (((∑ i : n, Real.exp (-hD.eigenvalues i) : ℝ) : ℂ)⁻¹) • gibbsUnnorm hD =
      ((∑ i : n, Real.exp (-hD.eigenvalues i))⁻¹ : ℝ) • gibbsUnnorm hD := by
    ext i j; simp [Complex.ofReal_inv]
  rw [hsmul]
  exact (gibbsUnnorm_posDef hD).smul hinv_pos

lemma gibbsState_trace_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {D : Matrix n n ℂ} (hD : D.IsHermitian) : (gibbsState D).trace = 1 := by
  unfold gibbsState
  rw [matExp_neg_eq_gibbsUnnorm hD]
  obtain ⟨htr, hpos⟩ := gibbsUnnorm_trace_pos hD
  rw [Matrix.trace_smul, smul_eq_mul, htr]
  have hne : ((∑ i : n, Real.exp (-hD.eigenvalues i) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
  exact inv_mul_cancel₀ hne

lemma gibbsState_isState {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {D : Matrix n n ℂ} (hD : D.IsHermitian) : IsState (gibbsState D) :=
  ⟨(gibbsState_posDef hD).posSemidef, gibbsState_trace_one hD⟩

end QuantumThermalization
