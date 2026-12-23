-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Core.FactPackages
import QuantumThermalization.Core.LocalLogMatrix
import QuantumThermalization.Core.RankDoublingCore
import QuantumThermalization.Proofs.MatrixTraceProps
import QuantumThermalization.Proofs.SemigroupDuhamel
import QuantumThermalization.Proofs.EntropyPath.TraceAlgebra
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Derivatives of matrix functions along a line of Hermitian matrices

The derivative of `t ↦ g(Y + t Z)` at `t = 0` has the divided differences of `g` as multipliers in
an eigenbasis of `Y`. The proof compares the eigenbases of `Y` and `Y + t Z` entry by entry.
-/

public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder Topology

section Line

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
private lemma line_hermitian {Y Z : Matrix n n ℂ} (hY : Y.IsHermitian) (hZ : Z.IsHermitian)
    (t : ℝ) : (Y + (t : ℂ) • Z).IsHermitian := by
  refine hY.add ?_
  change ((t : ℂ) • Z)ᴴ = _
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hZ.eq]

/-- Functional calculus in any orthonormal eigenbasis. -/
private lemma cfc_of_diagonalization {Y U : Matrix n n ℂ} {y : n → ℝ} (hYh : Y.IsHermitian)
    (hU : IsUnitaryMat U) (hY : Y = U * Matrix.diagonal (fun i => (y i : ℂ)) * Uᴴ) (g : ℝ → ℝ) :
    cfc g Y = U * Matrix.diagonal (fun i => (g (y i) : ℂ)) * Uᴴ := by
  set V : Matrix n n ℂ := (hYh.eigenvectorUnitary : Matrix n n ℂ) with hV
  have hV1 : Vᴴ * V = 1 := Matrix.UnitaryGroup.star_mul_self hYh.eigenvectorUnitary
  have hV2 : V * Vᴴ = 1 := mul_eq_one_comm.1 hV1
  have hspec := cfc_eq_spectral_poly hYh (fun u => u)
  rw [cfc_id_eq_poly hYh] at hspec
  have hinter : Matrix.diagonal (fun i => ((hYh.eigenvalues i : ℝ) : ℂ)) * (Vᴴ * U) =
      (Vᴴ * U) * Matrix.diagonal (fun i => (y i : ℂ)) := by
    have h1 : Vᴴ * Y * U = Matrix.diagonal (fun i => ((hYh.eigenvalues i : ℝ) : ℂ)) * (Vᴴ * U) := by
      calc Vᴴ * Y * U = (Vᴴ * V) * Matrix.diagonal (fun i => ((hYh.eigenvalues i : ℝ) : ℂ)) *
            (Vᴴ * U) := by
            conv_lhs => rw [hspec]
            simp only [Matrix.mul_assoc]; rfl
        _ = _ := by rw [hV1, Matrix.one_mul]
    have h2 : Vᴴ * Y * U = (Vᴴ * U) * Matrix.diagonal (fun i => (y i : ℂ)) := by
      calc Vᴴ * Y * U = (Vᴴ * U) * Matrix.diagonal (fun i => (y i : ℂ)) * (Uᴴ * U) := by
            conv_lhs => rw [hY]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU.1, Matrix.mul_one]
    rw [← h1, h2]
  have hg : Matrix.diagonal (fun i => ((g (hYh.eigenvalues i) : ℝ) : ℂ)) * (Vᴴ * U) =
      (Vᴴ * U) * Matrix.diagonal (fun i => (g (y i) : ℂ)) := by
    ext i j
    have h := congrFun (congrFun hinter i) j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h ⊢
    by_cases h0 : (Vᴴ * U) i j = 0
    · rw [h0]; simp
    · have heq : ((hYh.eigenvalues i : ℝ) : ℂ) = (y j : ℂ) :=
        mul_right_cancel₀ h0 (by rw [h, mul_comm])
      have : hYh.eigenvalues i = y j := by exact_mod_cast heq
      rw [this, mul_comm]
  rw [cfc_eq_spectral_poly hYh g]
  change V * _ * Vᴴ = _
  calc V * Matrix.diagonal (fun i => ((g (hYh.eigenvalues i) : ℝ) : ℂ)) * Vᴴ
      = V * (Matrix.diagonal (fun i => ((g (hYh.eigenvalues i) : ℝ) : ℂ)) * (Vᴴ * U)) * Uᴴ := by
        simp only [Matrix.mul_assoc, hU.2, Matrix.mul_one]
    _ = (V * Vᴴ) * U * Matrix.diagonal (fun i => (g (y i) : ℂ)) * Uᴴ := by
        rw [hg]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hV2, Matrix.one_mul]

/-- Difference of a function at two Hermitian matrices, seen in both eigenbases. -/
private lemma mixed_basis_entry {Y B U W : Matrix n n ℂ} {y b : n → ℝ} (hYh : Y.IsHermitian)
    (hBh : B.IsHermitian) (hU : IsUnitaryMat U) (hW : IsUnitaryMat W)
    (hY : Y = U * Matrix.diagonal (fun i => (y i : ℂ)) * Uᴴ)
    (hB : B = W * Matrix.diagonal (fun i => (b i : ℂ)) * Wᴴ) (g : ℝ → ℝ) (i j : n) :
    (Uᴴ * (cfc g B - cfc g Y) * W) i j = ((g (b j) - g (y i) : ℝ) : ℂ) * (Uᴴ * W) i j := by
  have h1 : Uᴴ * cfc g B * W = (Uᴴ * W) * Matrix.diagonal (fun i => (g (b i) : ℂ)) := by
    rw [cfc_of_diagonalization hBh hW hB g]
    calc _ = (Uᴴ * W) * Matrix.diagonal (fun i => (g (b i) : ℂ)) * (Wᴴ * W) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hW.1, Matrix.mul_one]
  have h2 : Uᴴ * cfc g Y * W = Matrix.diagonal (fun i => (g (y i) : ℂ)) * (Uᴴ * W) := by
    rw [cfc_of_diagonalization hYh hU hY g]
    calc _ = (Uᴴ * U) * Matrix.diagonal (fun i => (g (y i) : ℂ)) * (Uᴴ * W) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU.1, Matrix.one_mul]
  rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2, Matrix.sub_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  push_cast; ring

private lemma opNorm_conj_entry_le {U W : Matrix n n ℂ} (hU : IsUnitaryMat U) (hW : IsUnitaryMat W)
    (Z : Matrix n n ℂ) (i j : n) : ‖(Uᴴ * Z * W) i j‖ ≤ opNorm Z := by
  refine (norm_entry_le_opNorm _ i j).trans ?_
  have h1 := opNorm_le_one_of_isUnitaryMat hU
  have h2 := opNorm_le_one_of_isUnitaryMat hW
  unfold opNorm at *
  calc ‖Uᴴ * Z * W‖ ≤ ‖Uᴴ‖ * ‖Z‖ * ‖W‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖Z‖ * 1 := by
        have h3 : ‖Uᴴ‖ ≤ 1 := by rw [← Matrix.star_eq_conjTranspose, norm_star]; exact h1
        gcongr
    _ = ‖Z‖ := by ring

/-- The matrix of difference quotients in the two eigenbases. -/
private noncomputable def quotientMat (g : ℝ → ℝ) (y : n → ℝ) (U : Matrix n n ℂ) {Y Z : Matrix n n ℂ}
    (hY : Y.IsHermitian) (hZ : Z.IsHermitian) (t : ℝ) : Matrix n n ℂ :=
  let hB := line_hermitian hY hZ t
  let W : Matrix n n ℂ := hB.eigenvectorUnitary
  Matrix.of (fun i j => ((dslope g (y i) (hB.eigenvalues j) : ℝ) : ℂ) * (Uᴴ * Z * W) i j) * (Wᴴ * U)

private lemma quotient_eq {Y Z U : Matrix n n ℂ} {y : n → ℝ} (hYh : Y.IsHermitian)
    (hZ : Z.IsHermitian) (hU : IsUnitaryMat U)
    (hY : Y = U * Matrix.diagonal (fun i => (y i : ℂ)) * Uᴴ) (g : ℝ → ℝ) (t : ℝ) :
    cfc g (Y + (t : ℂ) • Z) - cfc g Y = (t : ℂ) • (U * quotientMat g y U hYh hZ t * Uᴴ) := by
  set hB := line_hermitian hYh hZ t
  set W : Matrix n n ℂ := (hB.eigenvectorUnitary : Matrix n n ℂ) with hWdef
  have hW1 : Wᴴ * W = 1 := Matrix.UnitaryGroup.star_mul_self hB.eigenvectorUnitary
  have hW2 : W * Wᴴ = 1 := mul_eq_one_comm.1 hW1
  have hBspec : Y + (t : ℂ) • Z =
      W * Matrix.diagonal (fun i => ((hB.eigenvalues i : ℝ) : ℂ)) * Wᴴ := by
    have h := cfc_eq_spectral_poly hB (fun u => u)
    rw [cfc_id_eq_poly hB] at h
    exact h
  have hentry : Uᴴ * (cfc g (Y + (t : ℂ) • Z) - cfc g Y) * W = (t : ℂ) •
      Matrix.of (fun i j => ((dslope g (y i) (hB.eigenvalues j) : ℝ) : ℂ) * (Uᴴ * Z * W) i j) := by
    ext i j
    rw [mixed_basis_entry hYh hB hU ⟨hW1, hW2⟩ hY hBspec g i j]
    have h1 := mixed_basis_entry hYh hB hU ⟨hW1, hW2⟩ hY hBspec (fun u => u) i j
    rw [cfc_id_eq_poly hB, cfc_id_eq_poly hYh, add_sub_cancel_left, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at h1
    have h2 : g (hB.eigenvalues j) - g (y i) =
        (hB.eigenvalues j - y i) * dslope g (y i) (hB.eigenvalues j) := by
      rw [← smul_eq_mul, sub_smul_dslope]
    rw [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, h2]
    push_cast at h1 ⊢
    linear_combination (-((dslope g (y i) (hB.eigenvalues j) : ℝ) : ℂ)) * h1
  calc cfc g (Y + (t : ℂ) • Z) - cfc g Y
      = (U * Uᴴ) * (cfc g (Y + (t : ℂ) • Z) - cfc g Y) * (W * Wᴴ) * (U * Uᴴ) := by
        rw [hU.2, hW2]; simp
    _ = U * (Uᴴ * (cfc g (Y + (t : ℂ) • Z) - cfc g Y) * W) * (Wᴴ * U) * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hentry]
        simp only [quotientMat, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        rfl

private lemma quotient_entry_bound {Y Z U : Matrix n n ℂ} {y : n → ℝ} (hYh : Y.IsHermitian)
    (hZ : Z.IsHermitian) (hU : IsUnitaryMat U)
    (hY : Y = U * Matrix.diagonal (fun i => (y i : ℂ)) * Uᴴ) {g : ℝ → ℝ} (i k : n)
    {t δ ε M : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε) (hM : 0 ≤ M) (ht : |t| ≤ 1)
    (hnear : ∀ b : ℝ, |b - y k| < δ → |dslope g (y i) b - dslope g (y i) (y k)| ≤ ε)
    (hfar : ∀ b : ℝ, |b| ≤ opNorm Y + opNorm Z → |dslope g (y i) b - dslope g (y i) (y k)| ≤ M) :
    ‖quotientMat g y U hYh hZ t i k - ((dslope g (y i) (y k) : ℝ) : ℂ) * (Uᴴ * Z * U) i k‖ ≤
      Fintype.card n * opNorm Z * (ε + M * opNorm Z / δ * |t|) := by
  set hB := line_hermitian hYh hZ t
  set W : Matrix n n ℂ := (hB.eigenvectorUnitary : Matrix n n ℂ) with hWdef
  have hW1 : Wᴴ * W = 1 := Matrix.UnitaryGroup.star_mul_self hB.eigenvectorUnitary
  have hW : IsUnitaryMat W := ⟨hW1, mul_eq_one_comm.1 hW1⟩
  have hBspec : Y + (t : ℂ) • Z =
      W * Matrix.diagonal (fun i => ((hB.eigenvalues i : ℝ) : ℂ)) * Wᴴ := by
    have h := cfc_eq_spectral_poly hB (fun u => u)
    rw [cfc_id_eq_poly hB] at h
    exact h
  have hZ0 : 0 ≤ opNorm Z := norm_nonneg _
  have hsplit : (Uᴴ * Z * U) i k = ∑ j, (Uᴴ * Z * W) i j * (Wᴴ * U) j k := by
    have h : (Uᴴ * Z * W) * (Wᴴ * U) = Uᴴ * Z * U := by
      calc _ = Uᴴ * Z * (W * Wᴴ) * U := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hW.2, Matrix.mul_one]
    rw [← Matrix.mul_apply, h]
  have hquot : quotientMat g y U hYh hZ t i k =
      ∑ j, ((dslope g (y i) (hB.eigenvalues j) : ℝ) : ℂ) * (Uᴴ * Z * W) i j * (Wᴴ * U) j k := by
    change (Matrix.of (fun i j => ((dslope g (y i) (hB.eigenvalues j) : ℝ) : ℂ) *
      (Uᴴ * Z * W) i j) * (Wᴴ * U)) i k = _
    rw [Matrix.mul_apply]
    rfl
  have hdiff : quotientMat g y U hYh hZ t i k - ((dslope g (y i) (y k) : ℝ) : ℂ) * (Uᴴ * Z * U) i k =
      ∑ j, ((dslope g (y i) (hB.eigenvalues j) - dslope g (y i) (y k) : ℝ) : ℂ) *
        (Uᴴ * Z * W) i j * (Wᴴ * U) j k := by
    rw [hsplit, hquot, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  rw [hdiff]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ j ∈ Finset.univ, ‖((dslope g (y i) (hB.eigenvalues j) - dslope g (y i) (y k) : ℝ) : ℂ) *
      (Uᴴ * Z * W) i j * (Wᴴ * U) j k‖ ≤ opNorm Z * (ε + M * opNorm Z / δ * |t|) := by
    intro j _
    set β := hB.eigenvalues j with hβ
    set w := ‖(Wᴴ * U) j k‖ with hw
    have hw0 : 0 ≤ w := norm_nonneg _
    have hw1 : w ≤ 1 := by
      have h := opNorm_conj_entry_le hW hU (1 : Matrix n n ℂ) j k
      rw [Matrix.mul_one] at h
      exact h.trans opNorm_one_le
    have hgap : |β - y k| * w ≤ |t| * opNorm Z := by
      have h1 := mixed_basis_entry hB hYh hW hU hBspec hY (fun u => u) j k
      rw [cfc_id_eq_poly hB, cfc_id_eq_poly hYh, sub_add_cancel_left, ← smul_neg, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at h1
      have h2 := congrArg norm h1
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs] at h2
      rw [abs_sub_comm, ← hw] at h2
      rw [← h2]
      refine mul_le_mul_of_nonneg_left ((opNorm_conj_entry_le hW hU (-Z) j k).trans ?_) (abs_nonneg t)
      unfold opNorm; rw [norm_neg]
    have hβle : |β| ≤ opNorm Y + opNorm Z := by
      refine (eigenvalues_abs_le_opNorm hB j).trans ?_
      unfold opNorm
      calc ‖Y + (t : ℂ) • Z‖ ≤ ‖Y‖ + ‖(t : ℂ) • Z‖ := norm_add_le _ _
        _ ≤ ‖Y‖ + 1 * ‖Z‖ := by
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]; gcongr
        _ = _ := by rw [one_mul]
    have hprod : |dslope g (y i) β - dslope g (y i) (y k)| * w ≤ ε + M * opNorm Z / δ * |t| := by
      have hrest : 0 ≤ M * opNorm Z / δ * |t| := by positivity
      by_cases hclose : |β - y k| < δ
      · calc _ ≤ ε * 1 := mul_le_mul (hnear β hclose) hw1 hw0 hε
          _ ≤ _ := by linarith
      · push Not at hclose
        have h1 : w ≤ |t| * opNorm Z / δ := by
          rw [le_div_iff₀ hδ]
          calc w * δ ≤ w * |β - y k| := mul_le_mul_of_nonneg_left hclose hw0
            _ ≤ _ := by rw [mul_comm]; exact hgap
        calc _ ≤ M * (|t| * opNorm Z / δ) := mul_le_mul (hfar β hβle) h1 hw0 hM
          _ = M * opNorm Z / δ * |t| := by ring
          _ ≤ _ := by linarith
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ = ‖(Uᴴ * Z * W) i j‖ * (|dslope g (y i) β - dslope g (y i) (y k)| * w) := by ring
      _ ≤ opNorm Z * (ε + M * opNorm Z / δ * |t|) :=
          mul_le_mul (opNorm_conj_entry_le hU hW Z i j) hprod
            (mul_nonneg (abs_nonneg _) hw0) hZ0
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans (le_of_eq ?_)
  rw [nsmul_eq_mul, Finset.card_univ]; ring

private lemma tendsto_quotient_entry {Y Z U : Matrix n n ℂ} {y : n → ℝ} (hYh : Y.IsHermitian)
    (hZ : Z.IsHermitian) (hU : IsUnitaryMat U)
    (hY : Y = U * Matrix.diagonal (fun i => (y i : ℂ)) * Uᴴ) {g : ℝ → ℝ} (hg : Continuous g)
    (hd : ∀ i, DifferentiableAt ℝ g (y i)) (i k : n) :
    Filter.Tendsto (fun t => quotientMat g y U hYh hZ t i k) (𝓝[≠] 0)
      (𝓝 (((dslope g (y i) (y k) : ℝ) : ℂ) * (Uᴴ * Z * U) i k)) := by
  have hcont : Continuous (dslope g (y i)) := by
    rw [continuous_iff_continuousAt]
    intro b
    by_cases hb : b = y i
    · rw [hb]; exact continuousAt_dslope_same.2 (hd i)
    · exact (continuousAt_dslope_of_ne hb).2 hg.continuousAt
  set r := opNorm Y + opNorm Z with hr
  obtain ⟨M, hMb⟩ := (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn
    (f := fun b => dslope g (y i) b - dslope g (y i) (y k)) (by fun_prop)
  have hfar : ∀ b : ℝ, |b| ≤ r → |dslope g (y i) b - dslope g (y i) (y k)| ≤ max M 0 :=
    fun b hb => (hMb b (abs_le.1 hb)).trans (le_max_left _ _)
  have hZ0 : 0 ≤ opNorm Z := norm_nonneg _
  set c : ℝ := Fintype.card n * opNorm Z with hc
  have hc0 : 0 ≤ c := by positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := y k))
    (ε / (2 * (c + 1))) (by positivity)
  have hsmall : Filter.Tendsto (fun t : ℝ => c * (max M 0 * opNorm Z / δ * |t|)) (𝓝[≠] 0)
      (𝓝 (c * (max M 0 * opNorm Z / δ * |0|))) :=
    ((by fun_prop : Continuous (fun t : ℝ => c * (max M 0 * opNorm Z / δ * |t|))).tendsto 0).mono_left
      nhdsWithin_le_nhds
  rw [abs_zero, mul_zero, mul_zero] at hsmall
  have hone : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| ≤ 1 := by
    refine nhdsWithin_le_nhds ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    exact ht.le
  filter_upwards [hone, hsmall.eventually (gt_mem_nhds (half_pos hε))] with t ht1 ht2
  rw [dist_eq_norm]
  have hb := quotient_entry_bound hYh hZ hU hY (g := g) i k hδ
    (by positivity : 0 ≤ ε / (2 * (c + 1))) (le_max_right M 0) ht1
    (fun b hb => (hnear (by rw [Real.dist_eq]; exact hb)).le) hfar
  refine hb.trans_lt ?_
  have h1 : c * (ε / (2 * (c + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  rw [← hc, mul_add]
  linarith

/-- The derivative of `t ↦ g(Y + t Z)` at `t = 0` in an eigenbasis `U` of `Y`. -/
theorem hasDerivAt_cfc_line {Y Z U : Matrix n n ℂ} {y : n → ℝ} (hYh : Y.IsHermitian)
    (hZ : Z.IsHermitian) (hU : IsUnitaryMat U)
    (hY : Y = U * Matrix.diagonal (fun i => (y i : ℂ)) * Uᴴ) {g : ℝ → ℝ} (hg : Continuous g)
    (hd : ∀ i, DifferentiableAt ℝ g (y i)) :
    HasDerivAt (fun t : ℝ => cfc g (Y + (t : ℂ) • Z))
      (U * Matrix.of (fun i k => ((dslope g (y i) (y k) : ℝ) : ℂ) * (Uᴴ * Z * U) i k) * Uᴴ) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hX : Filter.Tendsto (fun t => quotientMat g y U hYh hZ t) (𝓝[≠] 0)
      (𝓝 (Matrix.of (fun i k => ((dslope g (y i) (y k) : ℝ) : ℂ) * (Uᴴ * Z * U) i k))) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun k =>
      tendsto_quotient_entry hYh hZ hU hY hg hd i k
  have hcont : Continuous (fun X : Matrix n n ℂ => U * X * Uᴴ) := by fun_prop
  refine ((hcont.tendsto _).comp hX).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have h0 : Y + ((0 : ℝ) : ℂ) • Z = Y := by simp
  rw [zero_add, h0, quotient_eq hYh hZ hU hY g t, ← Complex.coe_smul, smul_smul]
  push_cast
  rw [inv_mul_cancel₀ ht0, one_smul]
  rfl

end Line

private lemma continuous_fEntDeriv : Continuous fEntDeriv := by
  have h : fEntDeriv = fun u : ℝ => 4 * (u * Real.log u) + 2 * u := by
    funext u
    unfold fEntDeriv
    rw [Real.log_pow]; push_cast; ring
  rw [h]
  exact (continuous_const.mul Real.continuous_mul_log).add (continuous_const.mul continuous_id)

private lemma hasDerivAt_fEntDeriv {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt fEntDeriv (2 * Real.log (u ^ 2) + 6) u :=
  hasDerivAt_entropyDensityDeriv hu

private lemma dslope_fEntDeriv {a b : ℝ} (ha : a ≠ 0) :
    dslope fEntDeriv a b = fEntDivDiff a b := by
  unfold fEntDivDiff
  by_cases hab : a = b
  · subst hab
    rw [dslope_same, ite_eq_left rfl, ite_eq_right ha, (hasDerivAt_fEntDeriv ha).deriv]
  · rw [dslope_of_ne _ (Ne.symm hab), ite_eq_right hab, slope_def_field, ← neg_div_neg_eq, neg_sub, neg_sub]

private theorem second_trace_derivative {m : ℕ} (Y Z₁ U : Matrix (Fin m) (Fin m) ℂ)
    (y : Fin m → ℝ) (hY : Y.IsHermitian) (hZ : Z₁.IsHermitian) (hU : IsUnitaryMat U)
    (hdiag : Y = U * Matrix.diagonal (fun i => (y i : ℂ)) * Uᴴ) (hy : ∀ i : Fin m, y i ≠ 0) :
    let Zhat := Uᴴ * Z₁ * U
    HasDerivAt
      (fun t : ℝ => Complex.re (hsInner Z₁ (cfc fEntDeriv (Y + (t : ℂ) • Z₁))))
      (∑ j : Fin m, ∑ k : Fin m, ‖Zhat j k‖ ^ 2 * fEntDivDiff (y j) (y k)) 0 := by
  intro Zhat
  have hline := hasDerivAt_cfc_line hY hZ hU hdiag continuous_fEntDeriv
    (fun i => (hasDerivAt_fEntDeriv (hy i)).differentiableAt)
  let ℓ : Matrix (Fin m) (Fin m) ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun X => Complex.re (hsInner Z₁ X)
      map_add' := fun X X' => by simp [hsInner, Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c X => by
        rw [← Complex.coe_smul]
        simp [hsInner, Matrix.trace_smul] }
  have hcomp := (LinearMap.toContinuousLinearMap ℓ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  refine hcomp.congr_deriv ?_
  change Complex.re (hsInner Z₁ (U * _ * Uᴴ)) = _
  have htrace : hsInner Z₁ (U * Matrix.of (fun i k => ((dslope fEntDeriv (y i) (y k) : ℝ) : ℂ) *
        (Uᴴ * Z₁ * U) i k) * Uᴴ) =
      ∑ j : Fin m, ∑ k : Fin m, ((‖Zhat j k‖ ^ 2 * fEntDivDiff (y j) (y k) : ℝ) : ℂ) := by
    have h1 : hsInner Z₁ (U * Matrix.of (fun i k => ((dslope fEntDeriv (y i) (y k) : ℝ) : ℂ) *
          (Uᴴ * Z₁ * U) i k) * Uᴴ) =
        (Zhatᴴ * Matrix.of (fun i k => ((dslope fEntDeriv (y i) (y k) : ℝ) : ℂ) *
          (Uᴴ * Z₁ * U) i k)).trace := by
      unfold hsInner
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Zhat, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    rw [h1, Matrix.trace, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_apply, Matrix.of_apply, dslope_fEntDeriv (hy j)]
    have h2 : star (Zhat j k) * Zhat j k = ((‖Zhat j k‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    change star (Zhat j k) * ((fEntDivDiff (y j) (y k) : ℂ) * Zhat j k) = _
    rw [Complex.ofReal_mul, ← h2]; ring
  rw [htrace, ← Complex.ofReal_re (∑ j : Fin m, ∑ k : Fin m, _)]
  push_cast
  rfl

/-- The first and second derivative of the trace function `t ↦ Tr f(Y + t Z)`, `f(u) = u² log u²`. -/
theorem rankDoublingInputs_proved : TraceDerivativeFacts where
  daleckii_krein_first_deriv := by
    intro m Y Z₁ hY hZ
    have hline : HasDerivWithinAt (fun t : ℝ => Y + (t : ℂ) • Z₁) Z₁ Set.univ 0 := by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
      have h2 := (h1.smul_const Z₁).const_add Y
      rw [one_smul] at h2
      exact h2.hasDerivWithinAt
    have h := hasDerivWithinAt_re_trace_cfc (f := fEntScalar) (f' := fEntDeriv)
      (fun x => hasDerivAt_entropyDensity x) (Set.mem_univ (0 : ℝ))
      (fun s _ => line_hermitian hY hZ s) hline
    rw [hasDerivWithinAt_univ] at h
    refine h.congr_deriv ?_
    have h0 : Y + ((0 : ℝ) : ℂ) • Z₁ = Y := by simp
    rw [h0]
    unfold hsInner
    rw [hZ.eq, Matrix.trace_mul_comm]
  daleckii_krein_second_deriv := by
    intro m Y Z₁ U y hY hZ hU hdiag hy
    exact second_trace_derivative Y Z₁ U y hY hZ hU hdiag hy

end QuantumThermalization
