-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Defs.GaussianCKG
public import QuantumThermalization.Defs.ExternalInputs
public import QuantumThermalization.Proofs.PauliTwirl
import QuantumThermalization.Proofs.LatticeCore
import QuantumThermalization.Proofs.SitewiseWiring

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Duhamel Real-Time Evolution, Unbounded Exterior Ball-Cut, and Hastings–Wen Locality

Derives from ONLY the unperturbed `LR.hamiltonian_lr_comm` and non-lattice `SF.hwFactor`:
1. `matExp_imag_isUnitary`, `opNorm_alphaConj_imag`, `alphaConj_add_of_commute`,
   `alphaConj_embedOp`, `opNorm_alphaConj_sub_le_duhamel`;
2. `inducedHam_split_ball`: decoupling `inducedHam I Λ = D_B + D_out + D_cross` with
   crossing terms bounded in total norm by `J * (2(r + r₀) + 1)^d`;
3. `hamiltonian_lr_cut_proved`: unbounded exterior-`K` ball cut
   `‖α_{it}^{D+K}(O) - α_{it}^{D_B}(O)‖ ≤ C |t| e^{v |t| - c r} ‖O‖` (for Lemma 1.2);
4. `perturbed_exterior_cut_and_hwFactor_proved`: `K`-independent Hastings–Wen localized
   factor `OsB = hwFactor (inducedHam I B) V_B s` with `‖Os - embedOp OsB‖ ≤ C_sf e^{-c_sf r}`
   (for Lemma 2.2).
-/

@[expose] public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

section DuhamelCore

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `matExp ((i t) • D)` is unitary for every Hermitian `D` and real `t`. -/
lemma matExp_imag_isUnitary {D : Matrix n n ℂ} (hD : D.IsHermitian) (t : ℝ) :
    IsUnitaryMat (matExp ((Complex.I * (t : ℂ)) • D)) := by
  rw [matExp_smul_eq_fromEig hD]
  let U : Matrix n n ℂ := hD.eigenvectorUnitary
  have hUUh : U * Uᴴ = 1 := Unitary.coe_mul_star_self hD.eigenvectorUnitary
  have hUhU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hD.eigenvectorUnitary
  let d : n → ℂ := fun i => Complex.exp (Complex.I * (t : ℂ) * (hD.eigenvalues i : ℂ))
  have hd_star : ∀ i, star (d i) * d i = 1 := fun i => by
    dsimp only [d]
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [← Complex.exp_add]
    have h0 : -(Complex.I * (t : ℂ) * (hD.eigenvalues i : ℂ)) +
        Complex.I * (t : ℂ) * (hD.eigenvalues i : ℂ) = 0 := by ring
    convert Complex.exp_zero using 2
    ring
  have hd_mul : ∀ i, d i * star (d i) = 1 := fun i => by rw [mul_comm]; exact hd_star i
  have hD_conj : (Matrix.diagonal d)ᴴ = Matrix.diagonal (fun i => star (d i)) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
  have hfrom_conj : (fromEig hD (Matrix.diagonal d))ᴴ =
      fromEig hD (Matrix.diagonal (fun i => star (d i))) := by
    unfold fromEig
    change (U * Matrix.diagonal d * Uᴴ)ᴴ = U * Matrix.diagonal (fun i => star (d i)) * Uᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hD_conj, Matrix.mul_assoc]
  constructor
  · rw [hfrom_conj]; unfold fromEig
    calc U * Matrix.diagonal (fun i => star (d i)) * Uᴴ * (U * Matrix.diagonal d * Uᴴ)
        = U * Matrix.diagonal (fun i => star (d i)) * (Uᴴ * U) * Matrix.diagonal d * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => star (d i)) * Matrix.diagonal d) * Uᴴ := by
            rw [hUhU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᴴ := by
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij
              rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
              exact hd_star i
            · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hUUh]
  · rw [hfrom_conj]; unfold fromEig
    calc U * Matrix.diagonal d * Uᴴ * (U * Matrix.diagonal (fun i => star (d i)) * Uᴴ)
        = U * Matrix.diagonal d * (Uᴴ * U) * Matrix.diagonal (fun i => star (d i)) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal (fun i => star (d i))) * Uᴴ := by
            rw [hUhU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᴴ := by
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij
              rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
              exact hd_mul i
            · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hUUh]

lemma opNorm_alphaConj_imag_le {D : Matrix n n ℂ} (hD : D.IsHermitian) (t : ℝ)
    (M : Matrix n n ℂ) :
    opNorm (alphaConj D (Complex.I * (t : ℂ)) M) ≤ opNorm M := by
  unfold alphaConj
  have h1 : opNorm (matExp ((Complex.I * (t : ℂ)) • D)) ≤ 1 :=
    opNorm_le_one_of_isUnitaryMat (matExp_imag_isUnitary hD t)
  have h2 : opNorm (matExp ((-(Complex.I * (t : ℂ))) • D)) ≤ 1 := by
    have hneg : -(Complex.I * (t : ℂ)) = Complex.I * ((-t : ℝ) : ℂ) := by push_cast; ring
    rw [hneg]
    exact opNorm_le_one_of_isUnitaryMat (matExp_imag_isUnitary hD (-t))
  calc opNorm (matExp ((Complex.I * (t : ℂ)) • D) * M * matExp ((-(Complex.I * (t : ℂ))) • D))
      ≤ (opNorm (matExp ((Complex.I * (t : ℂ)) • D)) * opNorm M) *
          opNorm (matExp ((-(Complex.I * (t : ℂ))) • D)) :=
        le_trans (opNorm_mul_le _ _)
          (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _))
    _ ≤ (1 * opNorm M) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 (opNorm_nonneg _)) h2
          (opNorm_nonneg _) (by linarith [opNorm_nonneg M])
    _ = opNorm M := by ring

lemma alphaConj_zero_time (D M : Matrix n n ℂ) : alphaConj D 0 M = M := by
  unfold alphaConj matExp
  simp

lemma alphaConj_add_time (D M : Matrix n n ℂ) (w₁ w₂ : ℂ) :
    alphaConj D (w₁ + w₂) M = alphaConj D w₁ (alphaConj D w₂ M) := by
  unfold alphaConj matExp
  have hcomm1 : Commute (w₁ • D) (w₂ • D) := by
    change (w₁ • D) * (w₂ • D) = (w₂ • D) * (w₁ • D)
    simp [smul_smul, mul_comm]
  have hcomm2 : Commute ((-w₁) • D) ((-w₂) • D) := by
    change ((-w₁) • D) * ((-w₂) • D) = ((-w₂) • D) * ((-w₁) • D)
    simp [smul_smul, mul_comm]
  rw [add_smul, neg_add, add_smul, Matrix.exp_add_of_commute _ _ hcomm1,
    Matrix.exp_add_of_commute _ _ hcomm2]
  have hcomm3 : NormedSpace.exp ((-w₁) • D) * NormedSpace.exp ((-w₂) • D) =
      NormedSpace.exp ((-w₂) • D) * NormedSpace.exp ((-w₁) • D) := by
    rw [← Matrix.exp_add_of_commute _ _ hcomm2, add_comm,
      Matrix.exp_add_of_commute _ _ hcomm2.symm]
  rw [hcomm3]
  simp only [Matrix.mul_assoc]

lemma opNorm_alphaConj_imag_eq {D : Matrix n n ℂ} (hD : D.IsHermitian) (t : ℝ)
    (M : Matrix n n ℂ) :
    opNorm (alphaConj D (Complex.I * (t : ℂ)) M) = opNorm M := by
  apply le_antisymm (opNorm_alphaConj_imag_le hD t M)
  have hinv : alphaConj D (Complex.I * ((-t : ℝ) : ℂ)) (alphaConj D (Complex.I * (t : ℂ)) M) = M := by
    rw [← alphaConj_add_time]
    have h0 : Complex.I * ((-t : ℝ) : ℂ) + Complex.I * (t : ℂ) = 0 := by push_cast; ring
    rw [h0, alphaConj_zero_time]
  calc opNorm M
      = opNorm (alphaConj D (Complex.I * ((-t : ℝ) : ℂ)) (alphaConj D (Complex.I * (t : ℂ)) M)) := by
        rw [hinv]
    _ ≤ opNorm (alphaConj D (Complex.I * (t : ℂ)) M) :=
        opNorm_alphaConj_imag_le hD (-t) _

lemma alphaConj_comm_eq_alphaConj {D : Matrix n n ℂ} (hD : D.IsHermitian) (t : ℝ)
    (A B : Matrix n n ℂ) :
    opNorm (alphaConj D (Complex.I * (t : ℂ)) A * B - B * alphaConj D (Complex.I * (t : ℂ)) A) =
    opNorm (A * alphaConj D (Complex.I * ((-t : ℝ) : ℂ)) B -
      alphaConj D (Complex.I * ((-t : ℝ) : ℂ)) B * A) := by
  have hmul : ∀ X Y : Matrix n n ℂ,
      alphaConj D (Complex.I * ((-t : ℝ) : ℂ)) (X * Y) =
      alphaConj D (Complex.I * ((-t : ℝ) : ℂ)) X * alphaConj D (Complex.I * ((-t : ℝ) : ℂ)) Y := by
    intro X Y
    unfold alphaConj matExp
    have hinv : NormedSpace.exp (-(Complex.I * ((-t : ℝ) : ℂ)) • D) *
        NormedSpace.exp ((Complex.I * ((-t : ℝ) : ℂ)) • D) = 1 := by
      have hcomm : Commute (-(Complex.I * ((-t : ℝ) : ℂ)) • D) ((Complex.I * ((-t : ℝ) : ℂ)) • D) := by
        change _ * _ = _ * _; simp [smul_smul]
      rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, neg_add_cancel, zero_smul,
        NormedSpace.exp_zero]
    calc NormedSpace.exp ((Complex.I * ((-t : ℝ) : ℂ)) • D) * (X * Y) *
            NormedSpace.exp (-(Complex.I * ((-t : ℝ) : ℂ)) • D)
        = NormedSpace.exp ((Complex.I * ((-t : ℝ) : ℂ)) • D) * X * 1 * Y *
            NormedSpace.exp (-(Complex.I * ((-t : ℝ) : ℂ)) • D) := by
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = NormedSpace.exp ((Complex.I * ((-t : ℝ) : ℂ)) • D) * X *
            (NormedSpace.exp (-(Complex.I * ((-t : ℝ) : ℂ)) • D) *
              NormedSpace.exp ((Complex.I * ((-t : ℝ) : ℂ)) • D)) * Y *
            NormedSpace.exp (-(Complex.I * ((-t : ℝ) : ℂ)) • D) := by rw [hinv]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hsub : ∀ X Y : Matrix n n ℂ,
      alphaConj D (Complex.I * ((-t : ℝ) : ℂ)) (X - Y) =
      alphaConj D (Complex.I * ((-t : ℝ) : ℂ)) X - alphaConj D (Complex.I * ((-t : ℝ) : ℂ)) Y := by
    intro X Y; unfold alphaConj; rw [Matrix.mul_sub, Matrix.sub_mul]
  have hback : alphaConj D (Complex.I * ((-t : ℝ) : ℂ)) (alphaConj D (Complex.I * (t : ℂ)) A) = A := by
    rw [← alphaConj_add_time]
    have h0 : Complex.I * ((-t : ℝ) : ℂ) + Complex.I * (t : ℂ) = 0 := by push_cast; ring
    rw [h0, alphaConj_zero_time]
  rw [← opNorm_alphaConj_imag_eq hD (-t), hsub, hmul, hmul, hback]

/-- If `B` commutes with both `A` and `O`, then `alphaConj (A + B) w O = alphaConj A w O`. -/
lemma alphaConj_add_of_commute {A B O : Matrix n n ℂ} (w : ℂ)
    (hAB : A * B = B * A) (hBO : B * O = O * B) :
    alphaConj (A + B) w O = alphaConj A w O := by
  unfold alphaConj matExp
  have h1 : Commute (w • A) (w • B) := by
    change (w • A) * (w • B) = (w • B) * (w • A)
    simp [hAB]
  have h2 : Commute ((-w) • A) ((-w) • B) := by
    change ((-w) • A) * ((-w) • B) = ((-w) • B) * ((-w) • A)
    simp [hAB]
  have hBO_exp : NormedSpace.exp (w • B) * O = O * NormedSpace.exp (w • B) :=
    Commute.exp_left (by change (w • B) * O = O * (w • B); simp [hBO])
  have hBinv : NormedSpace.exp (w • B) * NormedSpace.exp ((-w) • B) = 1 := by
    have hcb : Commute (w • B) ((-w) • B) := by
      change _ * _ = _ * _; simp [smul_smul]
    rw [← Matrix.exp_add_of_commute _ _ hcb, ← add_smul, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero]
  have h2swap : NormedSpace.exp ((-w) • A) * NormedSpace.exp ((-w) • B) =
      NormedSpace.exp ((-w) • B) * NormedSpace.exp ((-w) • A) := by
    rw [← Matrix.exp_add_of_commute _ _ h2, add_comm,
      Matrix.exp_add_of_commute _ _ h2.symm]
  rw [smul_add, smul_add, Matrix.exp_add_of_commute _ _ h1,
    Matrix.exp_add_of_commute _ _ h2, h2swap]
  calc NormedSpace.exp (w • A) * NormedSpace.exp (w • B) * O *
          (NormedSpace.exp ((-w) • B) * NormedSpace.exp ((-w) • A))
      = NormedSpace.exp (w • A) * (NormedSpace.exp (w • B) * O) *
          (NormedSpace.exp ((-w) • B) * NormedSpace.exp ((-w) • A)) := by simp only [Matrix.mul_assoc]
    _ = NormedSpace.exp (w • A) * (O * NormedSpace.exp (w • B)) *
          (NormedSpace.exp ((-w) • B) * NormedSpace.exp ((-w) • A)) := by rw [hBO_exp]
    _ = NormedSpace.exp (w • A) * O *
          (NormedSpace.exp (w • B) * NormedSpace.exp ((-w) • B)) *
          NormedSpace.exp ((-w) • A) := by simp only [Matrix.mul_assoc]
    _ = NormedSpace.exp (w • A) * O * NormedSpace.exp ((-w) • A) := by rw [hBinv, Matrix.mul_one]

/-- `embedOp` commutes with `matExp` and `alphaConj`. -/
lemma matExp_embedOp {d q : ℕ} {X Λ : Finset (Site d)} (hX : X ⊆ Λ) (A : Op d q X) :
    matExp (embedOp hX A) = embedOp hX (matExp A) := by
  let φ : Op d q X →ₐ[ℂ] Op d q Λ :=
    { toFun := embedOp hX
      map_one' := embedOp_one hX
      map_mul' := embedOp_mul hX
      map_zero' := embedOp_zero hX
      map_add' := embedOp_add hX
      commutes' := fun c => by
        simp only [Algebra.algebraMap_eq_smul_one, embedOp_smul, embedOp_one] }
  have hcont : Continuous φ := by
    let φL : Op d q X →ₗ[ℂ] Op d q Λ := φ.toLinearMap
    exact φL.continuous_of_finiteDimensional
  have hmap : φ (NormedSpace.exp A) = NormedSpace.exp (φ A) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    dsimp only
    have hsum : Summable fun k : ℕ => ((k.factorial : ℂ)⁻¹) • A ^ k :=
      NormedSpace.expSeries_summable' (𝕂 := ℂ) A
    change φ.toLinearMap.toContinuousLinearMap (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • A ^ n) = _
    rw [φ.toLinearMap.toContinuousLinearMap.map_tsum hsum]
    congr 1; funext k
    change φ (((k.factorial : ℂ)⁻¹) • A ^ k) = ((k.factorial : ℂ)⁻¹) • (φ A) ^ k
    simp [map_smul, map_pow]
  exact hmap.symm

lemma alphaConj_embedOp {d q : ℕ} {X Λ : Finset (Site d)} (hX : X ⊆ Λ)
    (D O : Op d q X) (w : ℂ) :
    alphaConj (embedOp hX D) w (embedOp hX O) = embedOp hX (alphaConj D w O) := by
  unfold alphaConj
  rw [← embedOp_smul, ← embedOp_smul, matExp_embedOp, matExp_embedOp,
    ← embedOp_mul, ← embedOp_mul]

/-- Derivative of `s ↦ matExp ((Complex.I * s) • D)` at `s : ℝ`. -/
private lemma hasDerivAt_matExp_imag (D : Matrix n n ℂ) (s : ℝ) :
    HasDerivAt (fun r : ℝ => matExp ((Complex.I * (r : ℂ)) • D))
      ((Complex.I • D) * matExp ((Complex.I * (s : ℂ)) • D)) s ∧
    HasDerivAt (fun r : ℝ => matExp ((-(Complex.I * (r : ℂ))) • D))
      (matExp ((-(Complex.I * (s : ℂ))) • D) * ((-Complex.I) • D)) s := by
  have heq1 : (fun r : ℝ => matExp ((Complex.I * (r : ℂ)) • D)) =
      fun r : ℝ => NormedSpace.exp (r • (Complex.I • D)) := by
    funext r
    unfold matExp
    congr 1
    rw [← Complex.coe_smul, smul_smul, mul_comm]
  have heq2 : (fun r : ℝ => matExp ((-(Complex.I * (r : ℂ))) • D)) =
      fun r : ℝ => NormedSpace.exp (r • ((-Complex.I) • D)) := by
    funext r
    unfold matExp
    congr 1
    rw [← Complex.coe_smul, smul_smul]
    congr 1; ring
  constructor
  · rw [heq1]
    have hd := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Complex.I • D) s
    have hpt : NormedSpace.exp (s • (Complex.I • D)) = matExp ((Complex.I * (s : ℂ)) • D) :=
      (congrFun heq1 s).symm
    rw [hpt] at hd
    exact hd
  · rw [heq2]
    have hd := hasDerivAt_exp_smul_const (𝕂 := ℝ) ((-Complex.I) • D) s
    have hpt : NormedSpace.exp (s • ((-Complex.I) • D)) = matExp ((-(Complex.I * (s : ℂ))) • D) :=
      (congrFun heq2 s).symm
    rw [hpt] at hd
    exact hd

/-- Exact finite-dimensional Duhamel bound for real-time Heisenberg evolutions:
if `‖[(D₁ - D₂), α_{is}^{D₂}(O)]‖ ≤ B` for all `s ∈ uIcc 0 t`, then
`‖α_{it}^{D₁}(O) - α_{it}^{D₂}(O)‖ ≤ |t| * B`. -/
theorem opNorm_alphaConj_sub_le_duhamel {D₁ D₂ : Matrix n n ℂ}
    (hD₁ : D₁.IsHermitian) (_hD₂ : D₂.IsHermitian) (O : Matrix n n ℂ) (t B : ℝ) (_hB : 0 ≤ B)
    (hcomm : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      opNorm ((D₁ - D₂) * alphaConj D₂ (Complex.I * (s : ℂ)) O -
        alphaConj D₂ (Complex.I * (s : ℂ)) O * (D₁ - D₂)) ≤ B) :
    opNorm (alphaConj D₁ (Complex.I * (t : ℂ)) O - alphaConj D₂ (Complex.I * (t : ℂ)) O) ≤
      |t| * B := by
  let F : ℝ → Matrix n n ℂ := fun s =>
    alphaConj D₁ (Complex.I * ((t - s : ℝ) : ℂ)) (alphaConj D₂ (Complex.I * (s : ℂ)) O)
  let F' : ℝ → Matrix n n ℂ := fun s =>
    alphaConj D₁ (Complex.I * ((t - s : ℝ) : ℂ))
      ((-Complex.I) • ((D₁ - D₂) * alphaConj D₂ (Complex.I * (s : ℂ)) O -
        alphaConj D₂ (Complex.I * (s : ℂ)) O * (D₁ - D₂)))
  have hF0 : F 0 = alphaConj D₁ (Complex.I * (t : ℂ)) O := by
    dsimp only [F]; simp [alphaConj_zero_time]
  have hFt : F t = alphaConj D₂ (Complex.I * (t : ℂ)) O := by
    dsimp only [F]; simp [alphaConj_zero_time]
  have hderiv : ∀ s : ℝ, HasDerivAt F (F' s) s := by
    intro s
    have hL2 := (hasDerivAt_matExp_imag D₂ s).1
    have hR2 := (hasDerivAt_matExp_imag D₂ s).2
    have hA : HasDerivAt (fun r : ℝ => alphaConj D₂ (Complex.I * (r : ℂ)) O)
        (Complex.I • (D₂ * alphaConj D₂ (Complex.I * (s : ℂ)) O -
          alphaConj D₂ (Complex.I * (s : ℂ)) O * D₂)) s := by
      have h1 := (hL2.mul_const O).mul hR2
      have hval : ((Complex.I • D₂) * matExp ((Complex.I * (s : ℂ)) • D₂) * O) *
            matExp ((-(Complex.I * (s : ℂ))) • D₂) +
          (matExp ((Complex.I * (s : ℂ)) • D₂) * O) *
            (matExp ((-(Complex.I * (s : ℂ))) • D₂) * ((-Complex.I) • D₂)) =
          Complex.I • (D₂ * alphaConj D₂ (Complex.I * (s : ℂ)) O -
            alphaConj D₂ (Complex.I * (s : ℂ)) O * D₂) := by
        unfold alphaConj
        simp only [neg_smul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.mul_assoc, sub_eq_add_neg, smul_add, smul_neg]
      rwa [hval] at h1
    have hsub_t : HasDerivAt (fun r : ℝ => t - r) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub t
    have hL1 : HasDerivAt (fun r : ℝ => matExp ((Complex.I * ((t - r : ℝ) : ℂ)) • D₁))
        ((-Complex.I • D₁) * matExp ((Complex.I * ((t - s : ℝ) : ℂ)) • D₁)) s := by
      have hc := HasDerivAt.scomp s (hasDerivAt_matExp_imag D₁ (t - s)).1 hsub_t
      have hval : (-1 : ℝ) • ((Complex.I • D₁) * matExp ((Complex.I * ((t - s : ℝ) : ℂ)) • D₁)) =
          ((-Complex.I) • D₁) * matExp ((Complex.I * ((t - s : ℝ) : ℂ)) • D₁) := by
        simp
      rwa [hval] at hc
    have hR1 : HasDerivAt (fun r : ℝ => matExp ((-(Complex.I * ((t - r : ℝ) : ℂ))) • D₁))
        (matExp ((-(Complex.I * ((t - s : ℝ) : ℂ))) • D₁) * (Complex.I • D₁)) s := by
      have hc := HasDerivAt.scomp s (hasDerivAt_matExp_imag D₁ (t - s)).2 hsub_t
      have hval : (-1 : ℝ) • (matExp ((-(Complex.I * ((t - s : ℝ) : ℂ))) • D₁) * ((-Complex.I) • D₁)) =
          matExp ((-(Complex.I * ((t - s : ℝ) : ℂ))) • D₁) * (Complex.I • D₁) := by
        simp
      rwa [hval] at hc
    have hL1_comm : ((-Complex.I) • D₁) * matExp ((Complex.I * ((t - s : ℝ) : ℂ)) • D₁) =
        matExp ((Complex.I * ((t - s : ℝ) : ℂ)) • D₁) * ((-Complex.I) • D₁) := by
      have hc : Commute ((-Complex.I) • D₁) ((Complex.I * ((t - s : ℝ) : ℂ)) • D₁) := by
        change _ * _ = _ * _; simp [smul_smul, mul_comm]
      exact hc.exp_right
    have hR1_comm : matExp ((-(Complex.I * ((t - s : ℝ) : ℂ))) • D₁) * (Complex.I • D₁) =
        (Complex.I • D₁) * matExp ((-(Complex.I * ((t - s : ℝ) : ℂ))) • D₁) := by
      have hc : Commute ((-(Complex.I * ((t - s : ℝ) : ℂ))) • D₁) (Complex.I • D₁) := by
        change _ * _ = _ * _; simp [smul_smul, mul_comm]
      exact hc.exp_left
    have hfull := (hL1.mul hA).mul hR1
    refine hfull.congr_deriv ?_
    change ((-Complex.I • D₁) * matExp ((Complex.I * ((t - s : ℝ) : ℂ)) • D₁) *
            alphaConj D₂ (Complex.I * (s : ℂ)) O +
          matExp ((Complex.I * ((t - s : ℝ) : ℂ)) • D₁) *
            (Complex.I • (D₂ * alphaConj D₂ (Complex.I * (s : ℂ)) O -
              alphaConj D₂ (Complex.I * (s : ℂ)) O * D₂))) *
          matExp ((-(Complex.I * ((t - s : ℝ) : ℂ))) • D₁) +
        (matExp ((Complex.I * ((t - s : ℝ) : ℂ)) • D₁) * alphaConj D₂ (Complex.I * (s : ℂ)) O) *
          (matExp ((-(Complex.I * ((t - s : ℝ) : ℂ))) • D₁) * (Complex.I • D₁)) = F' s
    dsimp only [F']
    unfold alphaConj
    set E₁ := matExp ((Complex.I * ((t - s : ℝ) : ℂ)) • D₁)
    set E₁' := matExp ((-(Complex.I * ((t - s : ℝ) : ℂ))) • D₁)
    set A₂ := matExp ((Complex.I * (s : ℂ)) • D₂) * O * matExp ((-(Complex.I * (s : ℂ))) • D₂)
    rw [hL1_comm, hR1_comm]
    simp only [neg_smul, Matrix.mul_neg, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, smul_sub, Matrix.mul_assoc]
    abel
  have hF'_cont : Continuous F' := by
    have hcont_L1 : Continuous (fun s : ℝ => matExp ((Complex.I * ((t - s : ℝ) : ℂ)) • D₁)) :=
      continuous_iff_continuousAt.mpr fun s =>
        (HasDerivAt.scomp s (hasDerivAt_matExp_imag D₁ (t - s)).1
          (by simpa using (hasDerivAt_id s).const_sub t)).continuousAt
    have hcont_R1 : Continuous (fun s : ℝ => matExp ((-(Complex.I * ((t - s : ℝ) : ℂ))) • D₁)) :=
      continuous_iff_continuousAt.mpr fun s =>
        (HasDerivAt.scomp s (hasDerivAt_matExp_imag D₁ (t - s)).2
          (by simpa using (hasDerivAt_id s).const_sub t)).continuousAt
    have hcont_L2 : Continuous (fun s : ℝ => matExp ((Complex.I * (s : ℂ)) • D₂)) :=
      continuous_iff_continuousAt.mpr fun s => (hasDerivAt_matExp_imag D₂ s).1.continuousAt
    have hcont_R2 : Continuous (fun s : ℝ => matExp ((-(Complex.I * (s : ℂ))) • D₂)) :=
      continuous_iff_continuousAt.mpr fun s => (hasDerivAt_matExp_imag D₂ s).2.continuousAt
    have hg2 : Continuous (fun s : ℝ => alphaConj D₂ (Complex.I * (s : ℂ)) O) :=
      (hcont_L2.mul continuous_const).mul hcont_R2
    have hinner : Continuous (fun s : ℝ =>
        (-Complex.I) • ((D₁ - D₂) * alphaConj D₂ (Complex.I * (s : ℂ)) O -
          alphaConj D₂ (Complex.I * (s : ℂ)) O * (D₁ - D₂))) :=
      ((continuous_const.mul hg2).sub (hg2.mul continuous_const)).const_smul (-Complex.I)
    exact (hcont_L1.mul hinner).mul hcont_R1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hderiv s) (hF'_cont.intervalIntegrable 0 t)
  have hnorm_F' : ∀ s ∈ Set.uIcc (0 : ℝ) t, ‖F' s‖ ≤ B := by
    intro s hs
    change opNorm (F' s) ≤ B
    dsimp only [F']
    calc opNorm (alphaConj D₁ (Complex.I * ((t - s : ℝ) : ℂ)) _)
        ≤ opNorm ((-Complex.I) • ((D₁ - D₂) * alphaConj D₂ (Complex.I * (s : ℂ)) O -
            alphaConj D₂ (Complex.I * (s : ℂ)) O * (D₁ - D₂))) :=
          opNorm_alphaConj_imag_le hD₁ (t - s) _
      _ = ‖(-Complex.I : ℂ)‖ * opNorm ((D₁ - D₂) * alphaConj D₂ (Complex.I * (s : ℂ)) O -
            alphaConj D₂ (Complex.I * (s : ℂ)) O * (D₁ - D₂)) := opNorm_smul _ _
      _ = opNorm ((D₁ - D₂) * alphaConj D₂ (Complex.I * (s : ℂ)) O -
            alphaConj D₂ (Complex.I * (s : ℂ)) O * (D₁ - D₂)) := by simp
      _ ≤ B := hcomm s hs
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
    (f := F') (C := B) (fun s hs => hnorm_F' s (Set.uIoc_subset_uIcc hs))
  rw [hftc, hFt, hF0, sub_zero] at hint
  have hneg : opNorm (alphaConj D₁ (Complex.I * (t : ℂ)) O - alphaConj D₂ (Complex.I * (t : ℂ)) O) =
      ‖alphaConj D₂ (Complex.I * (t : ℂ)) O - alphaConj D₁ (Complex.I * (t : ℂ)) O‖ := by
    unfold opNorm; rw [norm_sub_rev]
  rw [hneg]
  linarith

lemma continuous_alphaConj_imag (D O : Matrix n n ℂ) :
    Continuous (fun u : ℝ => alphaConj D (Complex.I * (u : ℂ)) O) := by
  have hL : Continuous (fun u : ℝ => matExp ((Complex.I * (u : ℂ)) • D)) :=
    continuous_iff_continuousAt.mpr fun s => (hasDerivAt_matExp_imag D s).1.continuousAt
  have hR : Continuous (fun u : ℝ => matExp ((-(Complex.I * (u : ℂ))) • D)) :=
    continuous_iff_continuousAt.mpr fun s => (hasDerivAt_matExp_imag D s).2.continuousAt
  exact (hL.mul continuous_const).mul hR

end DuhamelCore

section ExteriorCut

private lemma embedOp_sum {d q : ℕ} {X Λ : Finset (Site d)} (hX : X ⊆ Λ)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Op d q X) :
    embedOp hX (∑ i ∈ s, f i) = ∑ i ∈ s, embedOp hX (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [embedOp_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, embedOp_add, ih, Finset.sum_insert ha]

/-- Decouple `inducedHam I Λ = D_B + D_out + D_cross` around `B = ball Λ x r`:
- `D_B = embedOp hB (inducedHam I B)`;
- `D_out` is Hermitian and supported in `Λ \ B`;
- `D_cross` is the sum of interaction terms crossing `∂B`, every nonzero one having all
  sites at distance `r - r₀ ≤ l1Dist x z ≤ r + r₀`, with total norm `≤ J * (2(r+r₀)+1)^d`. -/
lemma inducedHam_split_ball {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    (Λ : Finset (Site d)) (x : Site d) (r : ℕ) :
    let B := ball Λ x r
    let crossSet := Λ.powerset.filter (fun Z => ¬ Z ⊆ B ∧ ¬ Z ⊆ Λ \ B ∧ I.term Z ≠ 0)
    ∃ (D_out : Op d q (Λ \ B)), D_out.IsHermitian ∧
      inducedHam I Λ =
        embedOp (Finset.filter_subset _ _) (inducedHam I B) +
        embedOp Finset.sdiff_subset D_out +
        ∑ Z ∈ crossSet.attach,
          embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1) ∧
      (∀ Z ∈ crossSet, ∀ z ∈ Z, r - r₀ ≤ l1Dist x z ∧ l1Dist x z ≤ r + r₀) ∧
      (∑ Z ∈ crossSet, opNorm (I.term Z)) ≤ J * ((2 * (r + r₀) + 1) ^ d : ℝ) := by
  intro B crossSet
  have hBsub : B ⊆ Λ := Finset.filter_subset _ _
  have hOutSub : Λ \ B ⊆ Λ := Finset.sdiff_subset
  let D_out : Op d q (Λ \ B) := inducedHam I (Λ \ B)
  have hD_out_herm : D_out.IsHermitian := by
    unfold D_out inducedHam
    change (∑ Z ∈ (Λ \ B).powerset.attach, embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1))ᴴ = _
    rw [Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl; intro Z _
    exact (embedOp_isHermitian _ (I.term_herm Z.1)).eq
  -- Partition `Λ.powerset` into `Z ⊆ B`, `Z ⊆ Λ \ B` (with `Z ≠ ∅`), and crossing terms
  let f : Finset (Site d) → Op d q Λ := fun Z =>
    if hZ : Z ⊆ Λ then embedOp hZ (I.term Z) else 0
  have hind_eq : inducedHam I Λ = ∑ Z ∈ Λ.powerset, f Z := by
    unfold inducedHam
    rw [← Finset.sum_attach (s := Λ.powerset) (f := f)]
    apply Finset.sum_congr rfl; intro Z _
    dsimp only [f]; split_ifs with h
    · rfl
    · exact absurd (Finset.mem_powerset.mp Z.2) h
  have hDB_eq : embedOp hBsub (inducedHam I B) = ∑ Z ∈ B.powerset, f Z := by
    unfold inducedHam
    rw [embedOp_sum, ← Finset.sum_attach (s := B.powerset) (f := f)]
    apply Finset.sum_congr rfl; intro Z _
    dsimp only [f]; split_ifs with h
    · exact (embedOp_trans (Finset.mem_powerset.mp Z.2) hBsub (I.term Z.1)).symm
    · exact absurd ((Finset.mem_powerset.mp Z.2).trans hBsub) h
  have hDout_eq : embedOp hOutSub D_out = ∑ Z ∈ (Λ \ B).powerset, f Z := by
    unfold D_out inducedHam
    rw [embedOp_sum, ← Finset.sum_attach (s := (Λ \ B).powerset) (f := f)]
    apply Finset.sum_congr rfl; intro Z _
    dsimp only [f]; split_ifs with h
    · exact (embedOp_trans (Finset.mem_powerset.mp Z.2) hOutSub (I.term Z.1)).symm
    · exact absurd ((Finset.mem_powerset.mp Z.2).trans hOutSub) h
  have hCross_eq :
      (∑ Z ∈ crossSet.attach,
        embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1)) =
      ∑ Z ∈ crossSet, f Z := by
    rw [← Finset.sum_attach (s := crossSet) (f := f)]
    apply Finset.sum_congr rfl; intro Z _
    dsimp only [f]; split_ifs with h
    · rfl
    · exact absurd (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) h
  have hf_empty : f ∅ = 0 := by
    dsimp only [f]; split_ifs
    · rw [I.term_empty, embedOp_zero]
    · rfl
  have hsum_split : inducedHam I Λ =
      embedOp hBsub (inducedHam I B) + embedOp hOutSub D_out +
      ∑ Z ∈ crossSet.attach,
        embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1) := by
    rw [hind_eq, hDB_eq, hDout_eq, hCross_eq]
    have hB_pow : B.powerset = Λ.powerset.filter (fun Z => Z ⊆ B) := by
      ext Z; simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun h => ⟨h.trans hBsub, h⟩, fun h => h.2⟩
    have hOut_pow : (Λ \ B).powerset = Λ.powerset.filter (fun Z => Z ⊆ Λ \ B) := by
      ext Z; simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun h => ⟨h.trans hOutSub, h⟩, fun h => h.2⟩
    have hOut_erase : ∑ Z ∈ (Λ \ B).powerset, f Z =
        ∑ Z ∈ Λ.powerset.filter (fun Z => ¬ Z ⊆ B ∧ Z ⊆ Λ \ B), f Z := by
      rw [hOut_pow]
      have heq : Λ.powerset.filter (fun Z => ¬ Z ⊆ B ∧ Z ⊆ Λ \ B) =
          (Λ.powerset.filter (fun Z => Z ⊆ Λ \ B)).erase ∅ := by
        ext Z; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset]
        constructor
        · rintro ⟨hZ, hnotB, hOut⟩
          refine ⟨fun h0 => hnotB (by rw [h0]; exact Finset.empty_subset B), hZ, hOut⟩
        · rintro ⟨hne, hZ, hOut⟩
          refine ⟨hZ, fun hB => ?_, hOut⟩
          obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          exact (Finset.mem_sdiff.mp (hOut hz)).2 (hB hz)
      rw [heq, Finset.sum_erase_eq_sub (by simp [Finset.empty_subset]), hf_empty, sub_zero]
    have hCross_zero : ∑ Z ∈ crossSet, f Z =
        ∑ Z ∈ Λ.powerset.filter (fun Z => ¬ Z ⊆ B ∧ ¬ Z ⊆ Λ \ B), f Z := by
      apply Finset.sum_subset
      · intro Z hZ
        simp only [crossSet, Finset.mem_filter] at hZ ⊢
        exact ⟨hZ.1, hZ.2.1, hZ.2.2.1⟩
      · intro Z hZ hnot
        simp only [crossSet, Finset.mem_filter] at hZ hnot
        have h0 : I.term Z = 0 := by
          by_contra hne; exact hnot ⟨hZ.1, hZ.2.1, hZ.2.2, hne⟩
        dsimp only [f]; split_ifs
        · rw [h0, embedOp_zero]
        · rfl
    rw [hB_pow, hOut_erase, hCross_zero]
    have h1 := Finset.sum_filter_add_sum_filter_not Λ.powerset (fun Z => Z ⊆ B) f
    have h2 := Finset.sum_filter_add_sum_filter_not
      (Λ.powerset.filter (fun Z => ¬ Z ⊆ B)) (fun Z => Z ⊆ Λ \ B) f
    simp only [Finset.filter_filter] at h2
    rw [add_assoc, h2, h1]
  have hdist_cross : ∀ Z ∈ crossSet, ∀ z ∈ Z, r - r₀ ≤ l1Dist x z ∧ l1Dist x z ≤ r + r₀ := by
    intro Z hZ z hz
    have hZf := Finset.mem_filter.mp hZ
    have hZsub : Z ⊆ Λ := Finset.mem_powerset.mp hZf.1
    have hnotB : ¬ Z ⊆ B := hZf.2.1
    have hnotOut : ¬ Z ⊆ Λ \ B := hZf.2.2.1
    have hne : I.term Z ≠ 0 := hZf.2.2.2
    have hdiam : diam Z ≤ r₀ := by
      by_contra hgt; push Not at hgt; exact hne (I.term_range Z hgt)
    have hex_in : ∃ z₁ ∈ Z, z₁ ∈ B := by
      by_contra hall; push Not at hall
      exact hnotOut fun w hw => Finset.mem_sdiff.mpr ⟨hZsub hw, hall w hw⟩
    have hex_out : ∃ z₂ ∈ Z, z₂ ∉ B := by
      by_contra hall; push Not at hall
      exact hnotB fun w hw => hall w hw
    obtain ⟨z₁, hz₁Z, hz₁B⟩ := hex_in
    obtain ⟨z₂, hz₂Z, hz₂notB⟩ := hex_out
    have hxz₁ : l1Dist x z₁ ≤ r := (Finset.mem_filter.mp hz₁B).2
    have hxz₂ : r < l1Dist x z₂ := by
      by_contra hle; push Not at hle
      exact hz₂notB (Finset.mem_filter.mpr ⟨hZsub hz₂Z, hle⟩)
    have hd₁ : l1Dist z₁ z ≤ r₀ := le_trans (Finset.le_sup (b := (z₁, z))
      (f := fun p : Site d × Site d => l1Dist p.1 p.2) (Finset.mem_product.mpr ⟨hz₁Z, hz⟩)) hdiam
    have hd₂ : l1Dist z z₂ ≤ r₀ := le_trans (Finset.le_sup (b := (z, z₂))
      (f := fun p : Site d × Site d => l1Dist p.1 p.2) (Finset.mem_product.mpr ⟨hz, hz₂Z⟩)) hdiam
    have ht1 : l1Dist x z ≤ l1Dist x z₁ + l1Dist z₁ z :=
      (proof_core_lattice_and_coloring.1 d x z₁ z).2.2.1
    have ht2 : l1Dist x z₂ ≤ l1Dist x z + l1Dist z z₂ :=
      (proof_core_lattice_and_coloring.1 d x z z₂).2.2.1
    omega
  have hnorm_cross : (∑ Z ∈ crossSet, opNorm (I.term Z)) ≤ J * ((2 * (r + r₀) + 1) ^ d : ℝ) := by
    let Big := ball Λ x (r + r₀)
    have h1 : ∀ Z ∈ crossSet, opNorm (I.term Z) ≤
        ∑ z ∈ Big, if z ∈ Z then opNorm (I.term Z) else 0 := by
      intro Z hZ
      have hZf := Finset.mem_filter.mp hZ
      have hZsub : Z ⊆ Λ := Finset.mem_powerset.mp hZf.1
      have hne : Z.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        exact hZf.2.2.2 (by rw [hemp]; exact I.term_empty)
      obtain ⟨z₀, hz₀⟩ := hne
      have hz₀Big : z₀ ∈ Big := Finset.mem_filter.mpr ⟨hZsub hz₀, (hdist_cross Z hZ z₀ hz₀).2⟩
      have hle := Finset.single_le_sum
        (f := fun z => if z ∈ Z then opNorm (I.term Z) else 0)
        (fun z _ => by split_ifs <;> [exact opNorm_nonneg _; exact le_rfl]) hz₀Big
      simpa [hz₀] using hle
    calc ∑ Z ∈ crossSet, opNorm (I.term Z)
        ≤ ∑ Z ∈ crossSet, ∑ z ∈ Big, if z ∈ Z then opNorm (I.term Z) else 0 :=
          Finset.sum_le_sum h1
      _ = ∑ z ∈ Big, ∑ Z ∈ crossSet, if z ∈ Z then opNorm (I.term Z) else 0 := Finset.sum_comm
      _ ≤ ∑ z ∈ Big, ∑ Z ∈ Λ.powerset.filter (fun Z => z ∈ Z), opNorm (I.term Z) := by
          apply Finset.sum_le_sum; intro z _
          rw [← Finset.sum_filter]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro Z hZ
            simp only [crossSet, Finset.mem_filter] at hZ ⊢
            exact ⟨hZ.1.1, hZ.2⟩
          · intro Z _ _; exact opNorm_nonneg _
      _ ≤ ∑ _z ∈ Big, J := Finset.sum_le_sum fun z _ => I.strength_bound Λ z
      _ = J * (Big.card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ J * ((2 * (r + r₀) + 1) ^ d : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ I.hJ
          exact_mod_cast (proof_core_lattice_and_coloring.2.2.1 d Λ x (r + r₀))
  exact ⟨D_out, hD_out_herm, hsum_split, hdist_cross, hnorm_cross⟩

private lemma poly_exp_absorb (d : ℕ) (r₀ : ℕ) (α : ℝ) (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ,
      ((2 * (r + r₀) + 1) ^ d : ℝ) * Real.exp (-α * (r : ℝ)) ≤ C := by
  let k : ℕ := d
  let β : ℝ := α / 2
  have hβ : 0 < β := half_pos hα
  let C : ℝ := ((Nat.factorial k : ℝ) / β ^ k) * Real.exp (β * (2 * (r₀ : ℝ) + 1))
  refine ⟨C, by positivity, fun r => ?_⟩
  have hfact := Real.pow_div_factorial_le_exp (β * (2 * ((r : ℝ) + (r₀ : ℝ)) + 1)) (by positivity) k
  rw [mul_pow] at hfact
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
  have hβk_pos : (0 : ℝ) < β ^ k := by positivity
  rw [div_le_iff₀ hfac_pos] at hfact
  have hpow : ((2 * (r + r₀) + 1) ^ d : ℝ) ≤
      ((Nat.factorial k : ℝ) / β ^ k) * Real.exp (β * (2 * ((r : ℝ) + (r₀ : ℝ)) + 1)) := by
    have hcast : ((2 * (r + r₀) + 1) ^ d : ℝ) = (2 * ((r : ℝ) + (r₀ : ℝ)) + 1) ^ k := by rfl
    rw [hcast]
    calc (2 * ((r : ℝ) + (r₀ : ℝ)) + 1) ^ k
        = (β ^ k * (2 * ((r : ℝ) + (r₀ : ℝ)) + 1) ^ k) / β ^ k := by field_simp
      _ ≤ (Real.exp (β * (2 * ((r : ℝ) + (r₀ : ℝ)) + 1)) * (Nat.factorial k : ℝ)) / β ^ k :=
          div_le_div_of_nonneg_right hfact hβk_pos.le
      _ = ((Nat.factorial k : ℝ) / β ^ k) * Real.exp (β * (2 * ((r : ℝ) + (r₀ : ℝ)) + 1)) := by ring
  have hexp : Real.exp (β * (2 * ((r : ℝ) + (r₀ : ℝ)) + 1)) * Real.exp (-α * (r : ℝ)) =
      Real.exp (β * (2 * (r₀ : ℝ) + 1)) := by
    rw [← Real.exp_add]; congr 1; dsimp only [β]; ring
  calc ((2 * (r + r₀) + 1) ^ d : ℝ) * Real.exp (-α * (r : ℝ))
      ≤ (((Nat.factorial k : ℝ) / β ^ k) *
          Real.exp (β * (2 * ((r : ℝ) + (r₀ : ℝ)) + 1))) * Real.exp (-α * (r : ℝ)) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = ((Nat.factorial k : ℝ) / β ^ k) *
          (Real.exp (β * (2 * ((r : ℝ) + (r₀ : ℝ)) + 1)) * Real.exp (-α * (r : ℝ))) := by ring
    _ = C := by rw [hexp]

private lemma ball_subset_ball {d : ℕ} (Λ : Finset (Site d)) (x : Site d) {r₁ r₂ : ℕ}
    (h : r₁ ≤ r₂) : ball Λ x r₁ ⊆ ball Λ x r₂ := fun z hz => by
  have hz' := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨hz'.1, le_trans hz'.2 h⟩

/-- **Proved Unbounded Exterior Ball-Cut Bound** (derived purely from `LR.hamiltonian_lr_comm`,
`PauliTwirl`, and `opNorm_alphaConj_sub_le_duhamel`):
for any fixed observable support radius `r_obs : ℕ`, there exist `C_cut, v_cut, c_cut > 0`
(depending ONLY on `d, q, r₀, J, LR, r_obs`) such that for EVERY `I`, `Λ`, `E ⊆ Λ`, `x ∈ Λ`,
`r ≥ r_obs`, Hermitian `K` on `E` disjoint from `B_x(r)`, observable `O` on `B_x(r_obs)`,
and ALL `t : ℝ`:
`‖α_{it}^{D+K}(O) - α_{it}^{D_B}(O)‖ ≤ C_cut * |t| * exp(v_cut * |t| - c_cut * r) * ‖O‖`. -/
theorem hamiltonian_lr_cut_proved {d q r₀ : ℕ} {J : ℝ}
    (LR : LiebRobinsonInputs d q r₀ J) (r_obs : ℕ) :
    ∃ C_cut v_cut c_cut : ℝ, 0 < C_cut ∧ 0 < v_cut ∧ 0 < c_cut ∧
      ∀ (I : Interaction d q r₀ J) (Λ E : Finset (Site d)) (hE : E ⊆ Λ)
        (x : Site d) (_hx : x ∈ Λ) (r : ℕ) (_hr : r_obs ≤ r)
        (K : Op d q E) (O : Op d q (ball Λ x r_obs)) (t : ℝ),
        K.IsHermitian → Disjoint (ball Λ x r) E →
        let D := inducedHam I Λ + embedOp hE K
        let DB := embedOp (Finset.filter_subset _ _) (inducedHam I (ball Λ x r))
        let Oe := embedOp (Finset.filter_subset _ _) O
        opNorm (alphaConj D (Complex.I * (t : ℂ)) Oe - alphaConj DB (Complex.I * (t : ℂ)) Oe) ≤
          C_cut * |t| * Real.exp (v_cut * |t| - c_cut * (r : ℝ)) * opNorm O := by
  have hC_lr := LR.hC_lr
  have hv_lr := LR.hv_lr
  have hc_lr := LR.hc_lr
  let c_cut : ℝ := LR.c_lr / 2
  have hc_cut : 0 < c_cut := half_pos hc_lr
  obtain ⟨C_abs, hC_abs, habs⟩ := poly_exp_absorb d r₀ (LR.c_lr / 2) hc_cut
  let vol_r0 : ℝ := ((2 * r₀ + 1) ^ d : ℝ)
  let vol_obs : ℝ := ((2 * r_obs + 1) ^ d : ℝ)
  let C_cut : ℝ := 2 * (max J 1) * C_abs * vol_r0 * LR.C_lr * vol_obs *
    Real.exp (LR.c_lr * ((r₀ : ℝ) + (r_obs : ℝ)))
  have hC_cut : 0 < C_cut := by positivity
  refine ⟨C_cut, LR.v_lr, c_cut, hC_cut, hv_lr, hc_cut, ?_⟩
  intro I Λ E hE x hx r hr K O t hK hDisjBE
  dsimp only
  let B := ball Λ x r
  have hBsub : B ⊆ Λ := Finset.filter_subset _ _
  have hObsSubB : ball Λ x r_obs ⊆ B := ball_subset_ball Λ x hr
  let D := inducedHam I Λ + embedOp hE K
  let DB := embedOp hBsub (inducedHam I B)
  let Oe := embedOp (Finset.filter_subset _ _) O
  obtain ⟨D_out, hD_out_herm, hsplit, hdist_cross, hnorm_cross⟩ := inducedHam_split_ball I Λ x r
  let crossSet := Λ.powerset.filter (fun Z => ¬ Z ⊆ B ∧ ¬ Z ⊆ Λ \ B ∧ I.term Z ≠ 0)
  let D_cross : Op d q Λ := ∑ Z ∈ crossSet.attach,
    embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1)
  let D_dec : Op d q Λ := DB + embedOp Finset.sdiff_subset D_out + embedOp hE K
  have hD_eq : D = D_dec + D_cross := by
    change inducedHam I Λ + embedOp hE K =
      (embedOp hBsub (inducedHam I B) + embedOp Finset.sdiff_subset D_out + embedOp hE K) +
      D_cross
    rw [hsplit]
    have h1 : embedOp (Finset.filter_subset _ _) (inducedHam I (ball Λ x r)) =
        embedOp hBsub (inducedHam I B) := rfl
    have h2 : ∑ Z ∈ (Λ.powerset.filter (fun Z => ¬ Z ⊆ ball Λ x r ∧ ¬ Z ⊆ Λ \ ball Λ x r ∧ I.term Z ≠ 0)).attach,
        embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1) = D_cross := rfl
    rw [h1, h2]; abel
  have hD_sub : D - D_dec = D_cross := by rw [hD_eq]; abel
  have hDB_herm : (inducedHam I B).IsHermitian := by
    unfold inducedHam
    change (∑ Z ∈ B.powerset.attach, embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1))ᴴ = _
    rw [Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl; intro Z _
    exact (embedOp_isHermitian _ (I.term_herm Z.1)).eq
  have hD_herm : D.IsHermitian := by
    have hI : (inducedHam I Λ).IsHermitian := by
      unfold inducedHam
      change (∑ Z ∈ Λ.powerset.attach, embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1))ᴴ = _
      rw [Matrix.conjTranspose_sum]
      apply Finset.sum_congr rfl; intro Z _
      exact (embedOp_isHermitian _ (I.term_herm Z.1)).eq
    exact hI.add (embedOp_isHermitian hE hK)
  have hD_dec_herm : D_dec.IsHermitian :=
    ((embedOp_isHermitian hBsub hDB_herm).add (embedOp_isHermitian Finset.sdiff_subset hD_out_herm)).add
      (embedOp_isHermitian hE hK)
  -- Show `alphaConj D_dec (i s) Oe = alphaConj DB (i s) Oe` for ALL `s : ℝ`
  have hdec_eq : ∀ s : ℝ, alphaConj D_dec (Complex.I * (s : ℂ)) Oe =
      alphaConj DB (Complex.I * (s : ℂ)) Oe := by
    intro s
    have hD_dec_assoc : D_dec = DB + (embedOp Finset.sdiff_subset D_out + embedOp hE K) := by
      dsimp only [D_dec]; abel
    rw [hD_dec_assoc]
    apply alphaConj_add_of_commute
    · rw [Matrix.mul_add, Matrix.add_mul,
        embedOp_comm_of_disjoint hBsub Finset.sdiff_subset Finset.disjoint_sdiff,
        embedOp_comm_of_disjoint hBsub hE hDisjBE]
    · have hOe_eq : Oe = embedOp hBsub (embedOp hObsSubB O) :=
        embedOp_trans hObsSubB hBsub O
      rw [hOe_eq, Matrix.add_mul, Matrix.mul_add,
        embedOp_comm_of_disjoint Finset.sdiff_subset hBsub Finset.disjoint_sdiff.symm,
        embedOp_comm_of_disjoint hE hBsub hDisjBE.symm]
  change opNorm (alphaConj D (Complex.I * (t : ℂ)) Oe - alphaConj DB (Complex.I * (t : ℂ)) Oe) ≤ _
  rw [← hdec_eq t]
  -- Apply Duhamel on `D` vs `D_dec`!
  let Bnd : ℝ := C_cut * Real.exp (LR.v_lr * |t| - c_cut * (r : ℝ)) * opNorm O
  have hBnd_nonneg : 0 ≤ Bnd :=
    mul_nonneg (mul_nonneg hC_cut.le (Real.exp_pos _).le) (opNorm_nonneg O)
  have hduhamel := opNorm_alphaConj_sub_le_duhamel hD_herm hD_dec_herm Oe t Bnd hBnd_nonneg ?_
  · calc opNorm (alphaConj D (Complex.I * (t : ℂ)) Oe - alphaConj D_dec (Complex.I * (t : ℂ)) Oe)
        ≤ |t| * Bnd := hduhamel
      _ = C_cut * |t| * Real.exp (LR.v_lr * |t| - c_cut * (r : ℝ)) * opNorm O := by
          dsimp only [Bnd]; ring
  · intro s hs
    have hs_abs : |s| ≤ |t| := by
      rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1, abs_of_nonneg (le_trans h1 h2)]; exact h2
      · rw [abs_of_nonpos h2, abs_of_nonpos (le_trans h1 h2)]; linarith
    rw [hD_sub, hdec_eq s]
    -- Expand `D_cross` as a sum over `Z ∈ crossSet`
    let A : Op d q Λ := alphaConj DB (Complex.I * (s : ℂ)) Oe
    have hA_emb : A = embedOp hBsub (alphaConj (inducedHam I B) (Complex.I * (s : ℂ))
        (embedOp hObsSubB O)) := by
      have hOe_tr : Oe = embedOp hBsub (embedOp hObsSubB O) :=
        embedOp_trans hObsSubB hBsub O
      change alphaConj (embedOp hBsub (inducedHam I B)) (Complex.I * (s : ℂ)) Oe = _
      rw [hOe_tr, alphaConj_embedOp]
    -- Bound each crossing term `[embedOp _ (I.term Z), A]` via `opNorm_comm_embedOp_le_sum_pauli`!
    have hZ_term : ∀ Z (hZ : Z ∈ crossSet),
        opNorm (embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp hZ).1) (I.term Z) * A -
          A * embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp hZ).1) (I.term Z)) ≤
        2 * opNorm (I.term Z) * vol_r0 * LR.C_lr * opNorm O * vol_obs *
          Real.exp (LR.v_lr * |t| - LR.c_lr * ((r : ℝ) - (r₀ : ℝ) - (r_obs : ℝ))) := by
      intro Z hZ
      have hZsub : Z ⊆ Λ := Finset.mem_powerset.mp (Finset.mem_filter.mp hZ).1
      have hpauli := opNorm_comm_embedOp_le_sum_pauli hZsub (I.term Z) A
      have hZcard : (Z.card : ℝ) ≤ vol_r0 := by
        have hZf := Finset.mem_filter.mp hZ
        have hdiam : diam Z ≤ r₀ := by
          by_contra hgt; push Not at hgt; exact hZf.2.2.2 (I.term_range Z hgt)
        rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
        · simp [vol_r0]; positivity
        · have hZsubBall : Z ⊆ ball Λ z₀ r₀ := fun z hz => by
            refine Finset.mem_filter.mpr ⟨hZsub hz, le_trans ?_ hdiam⟩
            exact Finset.le_sup (b := (z₀, z)) (f := fun p : Site d × Site d => l1Dist p.1 p.2)
              (Finset.mem_product.mpr ⟨hz₀, hz⟩)
          have hle_nat : Z.card ≤ (2 * r₀ + 1) ^ d :=
            le_trans (Finset.card_le_card hZsubBall) (proof_core_lattice_and_coloring.2.2.1 d Λ z₀ r₀)
          dsimp only [vol_r0]
          exact_mod_cast hle_nat
      have hper_site : ∀ z ∈ Z.attach,
          ((4 : ℝ) ^ q)⁻¹ * ∑ u : Fin (4 ^ q),
            opNorm (A * onSitePauli (hZsub z.2) u - onSitePauli (hZsub z.2) u * A) ≤
          LR.C_lr * opNorm O * vol_obs *
            Real.exp (LR.v_lr * |t| - LR.c_lr * ((r : ℝ) - (r₀ : ℝ) - (r_obs : ℝ))) := by
        intro z _
        have hdist_xz : r - r₀ ≤ l1Dist x z.1 := (hdist_cross Z hZ z.1 z.2).1
        have h4pos : (0 : ℝ) < (4 : ℝ) ^ q := by positivity
        have hper_u : ∀ u : Fin (4 ^ q),
            opNorm (A * onSitePauli (hZsub z.2) u - onSitePauli (hZsub z.2) u * A) ≤
            LR.C_lr * opNorm O * vol_obs *
              Real.exp (LR.v_lr * |t| - LR.c_lr * ((r : ℝ) - (r₀ : ℝ) - (r_obs : ℝ))) := by
          intro u
          by_cases hzB : z.1 ∈ B
          · -- `z ∈ B`: apply `LR.hamiltonian_lr_comm` INSIDE `B`!
            have hpauli_emb : onSitePauli (hZsub z.2) u =
                embedOp hBsub (embedOp (Finset.singleton_subset_iff.mpr hzB)
                  (pauliAtSingleton z.1 u)) := by
              rw [onSitePauli_eq_embedOp (hZsub z.2) u,
                ← embedOp_trans (Finset.singleton_subset_iff.mpr hzB) hBsub]
            have hembed_sub : ∀ (M₁ M₂ : Op d q B),
                embedOp hBsub M₁ - embedOp hBsub M₂ = embedOp hBsub (M₁ - M₂) := fun M₁ M₂ => by
              rw [sub_eq_add_neg, sub_eq_add_neg, embedOp_add]
              congr 1
              simpa using (embedOp_smul hBsub (-1 : ℂ) M₂).symm
            rw [hA_emb, hpauli_emb, ← embedOp_mul, ← embedOp_mul, hembed_sub]
            have hle_B := opNorm_embedOp_le hBsub
              (alphaConj (inducedHam I B) (Complex.I * (s : ℂ)) (embedOp hObsSubB O) *
                embedOp (Finset.singleton_subset_iff.mpr hzB) (pauliAtSingleton z.1 u) -
              embedOp (Finset.singleton_subset_iff.mpr hzB) (pauliAtSingleton z.1 u) *
                alphaConj (inducedHam I B) (Complex.I * (s : ℂ)) (embedOp hObsSubB O))
            have hlr := LR.hamiltonian_lr_comm I B (ball Λ x r_obs) hObsSubB O z.1 hzB
              (pauliAtSingleton z.1 u) s (pauliAtSingleton_isUnitaryMat z.1 u)
            refine le_trans hle_B (le_trans hlr ?_)
            have hsum_obs : ∑ w ∈ ball Λ x r_obs,
                Real.exp (LR.v_lr * |s| - LR.c_lr * (l1Dist w z.1 : ℝ)) ≤
                vol_obs * Real.exp (LR.v_lr * |t| - LR.c_lr * ((r : ℝ) - (r₀ : ℝ) - (r_obs : ℝ))) := by
              have hterm_obs : ∀ w ∈ ball Λ x r_obs,
                  Real.exp (LR.v_lr * |s| - LR.c_lr * (l1Dist w z.1 : ℝ)) ≤
                  Real.exp (LR.v_lr * |t| - LR.c_lr * ((r : ℝ) - (r₀ : ℝ) - (r_obs : ℝ))) := by
                intro w hw
                apply Real.exp_le_exp.mpr
                have hxw : l1Dist x w ≤ r_obs := (Finset.mem_filter.mp hw).2
                have htri : l1Dist x z.1 ≤ l1Dist x w + l1Dist w z.1 :=
                  (proof_core_lattice_and_coloring.1 d x w z.1).2.2.1
                have hnat : r ≤ l1Dist w z.1 + r₀ + r_obs := by omega
                have hreal : (r : ℝ) ≤ (l1Dist w z.1 : ℝ) + (r₀ : ℝ) + (r_obs : ℝ) := by
                  exact_mod_cast hnat
                nlinarith
              calc ∑ w ∈ ball Λ x r_obs, Real.exp (LR.v_lr * |s| - LR.c_lr * (l1Dist w z.1 : ℝ))
                  ≤ ∑ _w ∈ ball Λ x r_obs,
                      Real.exp (LR.v_lr * |t| - LR.c_lr * ((r : ℝ) - (r₀ : ℝ) - (r_obs : ℝ))) :=
                    Finset.sum_le_sum hterm_obs
                _ = ((ball Λ x r_obs).card : ℝ) *
                      Real.exp (LR.v_lr * |t| - LR.c_lr * ((r : ℝ) - (r₀ : ℝ) - (r_obs : ℝ))) := by
                    simp [Finset.sum_const, nsmul_eq_mul]
                _ ≤ vol_obs *
                      Real.exp (LR.v_lr * |t| - LR.c_lr * ((r : ℝ) - (r₀ : ℝ) - (r_obs : ℝ))) := by
                    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
                    dsimp only [vol_obs]
                    exact_mod_cast (proof_core_lattice_and_coloring.2.2.1 d Λ x r_obs)
            calc LR.C_lr * opNorm O *
                    ∑ w ∈ ball Λ x r_obs, Real.exp (LR.v_lr * |s| - LR.c_lr * (l1Dist w z.1 : ℝ))
                ≤ LR.C_lr * opNorm O *
                    (vol_obs * Real.exp (LR.v_lr * |t| - LR.c_lr * ((r : ℝ) - (r₀ : ℝ) - (r_obs : ℝ)))) :=
                  mul_le_mul_of_nonneg_left hsum_obs (mul_nonneg hC_lr.le (opNorm_nonneg O))
              _ = LR.C_lr * opNorm O * vol_obs *
                    Real.exp (LR.v_lr * |t| - LR.c_lr * ((r : ℝ) - (r₀ : ℝ) - (r_obs : ℝ))) := by ring
          · -- `z ∉ B`: `A` is supported in `B`, so `[A, onSitePauli z u] = 0`!
            have hdisj_z : Disjoint B {z.1} := Finset.disjoint_singleton_right.mpr hzB
            rw [hA_emb, onSitePauli_eq_embedOp (hZsub z.2) u,
              embedOp_comm_of_disjoint hBsub (Finset.singleton_subset_iff.mpr (hZsub z.2)) hdisj_z,
              sub_self]
            have h0 : opNorm (0 : Op d q Λ) = 0 := by simp [opNorm]
            rw [h0]
            exact mul_nonneg (mul_nonneg (mul_nonneg hC_lr.le (opNorm_nonneg O)) (by positivity))
              (Real.exp_pos _).le
        calc ((4 : ℝ) ^ q)⁻¹ * ∑ u : Fin (4 ^ q),
                opNorm (A * onSitePauli (hZsub z.2) u - onSitePauli (hZsub z.2) u * A)
            ≤ ((4 : ℝ) ^ q)⁻¹ * ∑ _u : Fin (4 ^ q),
                (LR.C_lr * opNorm O * vol_obs *
                  Real.exp (LR.v_lr * |t| - LR.c_lr * ((r : ℝ) - (r₀ : ℝ) - (r_obs : ℝ)))) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => hper_u u) (by positivity)
          _ = LR.C_lr * opNorm O * vol_obs *
                Real.exp (LR.v_lr * |t| - LR.c_lr * ((r : ℝ) - (r₀ : ℝ) - (r_obs : ℝ))) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; field_simp
      calc opNorm (embedOp hZsub (I.term Z) * A - A * embedOp hZsub (I.term Z))
          ≤ 2 * opNorm (I.term Z) * ∑ z ∈ Z.attach,
              ((4 : ℝ) ^ q)⁻¹ * ∑ u : Fin (4 ^ q),
                opNorm (A * onSitePauli (hZsub z.2) u - onSitePauli (hZsub z.2) u * A) := hpauli
        _ ≤ 2 * opNorm (I.term Z) * ∑ _z ∈ Z.attach,
              (LR.C_lr * opNorm O * vol_obs *
                Real.exp (LR.v_lr * |t| - LR.c_lr * ((r : ℝ) - (r₀ : ℝ) - (r_obs : ℝ)))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_site) (by linarith [opNorm_nonneg (I.term Z)])
        _ = 2 * opNorm (I.term Z) * (Z.card : ℝ) * LR.C_lr * opNorm O * vol_obs *
              Real.exp (LR.v_lr * |t| - LR.c_lr * ((r : ℝ) - (r₀ : ℝ) - (r_obs : ℝ))) := by
            rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]; ring
        _ ≤ 2 * opNorm (I.term Z) * vol_r0 * LR.C_lr * opNorm O * vol_obs *
              Real.exp (LR.v_lr * |t| - LR.c_lr * ((r : ℝ) - (r₀ : ℝ) - (r_obs : ℝ))) := by
            have hnonneg : 0 ≤ LR.C_lr * opNorm O * vol_obs *
                Real.exp (LR.v_lr * |t| - LR.c_lr * ((r : ℝ) - (r₀ : ℝ) - (r_obs : ℝ))) :=
              mul_nonneg (mul_nonneg (mul_nonneg hC_lr.le (opNorm_nonneg O)) (by positivity))
                (Real.exp_pos _).le
            have h1 : 2 * opNorm (I.term Z) * (Z.card : ℝ) ≤ 2 * opNorm (I.term Z) * vol_r0 :=
              mul_le_mul_of_nonneg_left hZcard (by linarith [opNorm_nonneg (I.term Z)])
            calc _ = (2 * opNorm (I.term Z) * (Z.card : ℝ)) *
                    (LR.C_lr * opNorm O * vol_obs *
                      Real.exp (LR.v_lr * |t| - LR.c_lr * ((r : ℝ) - (r₀ : ℝ) - (r_obs : ℝ)))) := by ring
              _ ≤ (2 * opNorm (I.term Z) * vol_r0) *
                    (LR.C_lr * opNorm O * vol_obs *
                      Real.exp (LR.v_lr * |t| - LR.c_lr * ((r : ℝ) - (r₀ : ℝ) - (r_obs : ℝ)))) :=
                  mul_le_mul_of_nonneg_right h1 hnonneg
              _ = _ := by ring
    -- Sum over `Z ∈ crossSet` and absorb `(2(r + r₀) + 1)^d * exp(-(c_lr/2) r) ≤ C_abs`!
    let g : {Z // Z ∈ crossSet} → Op d q Λ := fun Z =>
      embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1) * A -
        A * embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1)
    have hcomm_sum : D_cross * A - A * D_cross = ∑ Z ∈ crossSet.attach, g Z := by
      dsimp only [D_cross, g]
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [hcomm_sum]
    let S_cross : ℝ := ∑ Z ∈ crossSet, opNorm (I.term Z)
    let E_lr : ℝ := Real.exp (LR.v_lr * |t| - LR.c_lr * ((r : ℝ) - (r₀ : ℝ) - (r_obs : ℝ)))
    let K_fac : ℝ := vol_r0 * LR.C_lr * opNorm O * vol_obs
    have hK_fac_nn : 0 ≤ K_fac :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hC_lr.le) (opNorm_nonneg O)) (by positivity)
    have hsum_le : opNorm (∑ Z ∈ crossSet.attach, g Z) ≤ 2 * S_cross * K_fac * E_lr := by
      have hterm_le : ∀ Z ∈ crossSet.attach, opNorm (g Z) ≤ opNorm (I.term Z.1) * (2 * K_fac * E_lr) := by
        intro Z _
        have h := hZ_term Z.1 Z.2
        have heq : 2 * opNorm (I.term Z.1) * vol_r0 * LR.C_lr * opNorm O * vol_obs *
            Real.exp (LR.v_lr * |t| - LR.c_lr * ((r : ℝ) - (r₀ : ℝ) - (r_obs : ℝ))) =
            opNorm (I.term Z.1) * (2 * K_fac * E_lr) := by dsimp only [K_fac, E_lr]; ring
        linarith
      calc opNorm (∑ Z ∈ crossSet.attach, g Z)
          ≤ ∑ Z ∈ crossSet.attach, opNorm (g Z) := norm_sum_le crossSet.attach g
        _ ≤ ∑ Z ∈ crossSet.attach, (opNorm (I.term Z.1) * (2 * K_fac * E_lr)) :=
            Finset.sum_le_sum hterm_le
        _ = (∑ Z ∈ crossSet.attach, opNorm (I.term Z.1)) * (2 * K_fac * E_lr) :=
            (Finset.sum_mul _ _ _).symm
        _ = S_cross * (2 * K_fac * E_lr) := by
            congr 1; exact Finset.sum_attach crossSet (fun Z => opNorm (I.term Z))
        _ = 2 * S_cross * K_fac * E_lr := by ring
    have hexp_split :
        E_lr = Real.exp (LR.c_lr * ((r₀ : ℝ) + (r_obs : ℝ))) *
          Real.exp (-(LR.c_lr / 2) * (r : ℝ)) * Real.exp (LR.v_lr * |t| - c_cut * (r : ℝ)) := by
      dsimp only [E_lr]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; dsimp only [c_cut]; ring
    have hJle : J ≤ max J 1 := le_max_left J 1
    have hS_le : S_cross ≤ J * ((2 * (r + r₀) + 1) ^ d : ℝ) := by
      exact hnorm_cross
    have hE_nn : 0 ≤ E_lr := (Real.exp_pos _).le
    have hrest_nn : 0 ≤ K_fac * Real.exp (LR.c_lr * ((r₀ : ℝ) + (r_obs : ℝ))) *
        Real.exp (LR.v_lr * |t| - c_cut * (r : ℝ)) :=
      mul_nonneg (mul_nonneg hK_fac_nn (Real.exp_pos _).le) (Real.exp_pos _).le
    have hfinal : 2 * S_cross * K_fac * E_lr ≤ Bnd := by
      have h1 : 2 * S_cross ≤ 2 * (J * ((2 * (r + r₀) + 1) ^ d : ℝ)) :=
        mul_le_mul_of_nonneg_left hS_le zero_le_two
      have hstep1 : 2 * S_cross * K_fac * E_lr ≤
          2 * (J * ((2 * (r + r₀) + 1) ^ d : ℝ)) * K_fac * E_lr :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hK_fac_nn) hE_nn
      have hstep2 : 2 * (J * ((2 * (r + r₀) + 1) ^ d : ℝ)) * K_fac * E_lr =
          2 * J * (((2 * (r + r₀) + 1) ^ d : ℝ) * Real.exp (-(LR.c_lr / 2) * (r : ℝ))) *
          (K_fac * Real.exp (LR.c_lr * ((r₀ : ℝ) + (r_obs : ℝ))) *
            Real.exp (LR.v_lr * |t| - c_cut * (r : ℝ))) := by
        rw [hexp_split]
        set a1 : ℝ := ((2 * (r + r₀) + 1) ^ d : ℝ)
        set a2 : ℝ := Real.exp (LR.c_lr * ((r₀ : ℝ) + (r_obs : ℝ)))
        set a3 : ℝ := Real.exp (-(LR.c_lr / 2) * (r : ℝ))
        set a4 : ℝ := Real.exp (LR.v_lr * |t| - c_cut * (r : ℝ))
        ring
      have h3a : 2 * J * (((2 * (r + r₀) + 1) ^ d : ℝ) * Real.exp (-(LR.c_lr / 2) * (r : ℝ))) ≤
          2 * (max J 1) * C_abs :=
        mul_le_mul (mul_le_mul_of_nonneg_left hJle zero_le_two) (habs r)
          (mul_nonneg (by positivity) (Real.exp_pos _).le) (by positivity)
      have h3b := mul_le_mul_of_nonneg_right h3a hrest_nn
      have h3eq : 2 * (max J 1) * C_abs *
          (K_fac * Real.exp (LR.c_lr * ((r₀ : ℝ) + (r_obs : ℝ))) *
            Real.exp (LR.v_lr * |t| - c_cut * (r : ℝ))) = Bnd := by
        dsimp only [Bnd, C_cut, K_fac]; ring
      linarith
    exact le_trans hsum_le hfinal

end ExteriorCut

section SpectralFlowLocality

private lemma sinh_pos_of_pos {y : ℝ} (hy : 0 < y) : 0 < Real.sinh y := by
  rw [Real.sinh_eq]
  have hlt : -y < y := by linarith
  linarith [Real.exp_lt_exp.mpr hlt]

private lemma hwDensity_nonneg (u : ℝ) : 0 ≤ hwDensity u := by
  unfold hwDensity
  by_cases hu : u = 0
  · subst hu; simp
  · have hpos : 0 < Real.pi * |u| / 2 := by
      have habs : 0 < |u| := abs_pos.mpr hu
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    have hsh : 0 < Real.sinh (Real.pi * |u| / 2) := sinh_pos_of_pos hpos
    have hgt : Real.sinh (Real.pi * |u| / 2) < Real.cosh (Real.pi * |u| / 2) := by
      rw [Real.sinh_eq, Real.cosh_eq]
      have hexp : 0 < Real.exp (-(Real.pi * |u| / 2)) := Real.exp_pos _
      linarith
    have hge1 : 1 ≤ Real.cosh (Real.pi * |u| / 2) / Real.sinh (Real.pi * |u| / 2) :=
      (one_le_div hsh).mpr hgt.le
    exact mul_nonneg (by positivity) (Real.log_nonneg hge1)

private lemma hwDensity_le_exp_of_one_le {u : ℝ} (hu : 1 ≤ |u|) :
    hwDensity u ≤ (8 / Real.pi) * Real.exp (-Real.pi * |u|) := by
  unfold hwDensity
  set x : ℝ := Real.pi * |u| / 2
  have hx : 1 ≤ x := by
    have hpi : (2 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_three
    dsimp only [x]; nlinarith
  have hsh : 0 < Real.sinh x := sinh_pos_of_pos (by linarith)
  have hch : 0 < Real.cosh x := Real.cosh_pos x
  have hlog : Real.log (Real.cosh x / Real.sinh x) ≤ Real.cosh x / Real.sinh x - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hch hsh)
  have hdiff : Real.cosh x / Real.sinh x - 1 =
      2 * Real.exp (-2 * x) / (1 - Real.exp (-2 * x)) := by
    rw [Real.cosh_eq, Real.sinh_eq]
    have hexp_pos : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    have h1 : Real.exp x - Real.exp (-x) ≠ 0 := by
      have : 0 < Real.exp x - Real.exp (-x) := by
        have hlt : -x < x := by linarith
        linarith [Real.exp_lt_exp.mpr hlt]
      exact this.ne'
    have h2 : 1 - Real.exp (-2 * x) ≠ 0 := by
      have : Real.exp (-2 * x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have hratio_exp : Real.exp (-2 * x) = Real.exp (-x) / Real.exp x := by
      rw [eq_div_iff hexp_pos, ← Real.exp_add]; congr 1; ring
    rw [hratio_exp] at h2 ⊢
    field_simp
    ring
  have he2 : Real.exp (-2 * x) ≤ 1 / 2 := by
    have h3 : (3 : ℝ) ≤ Real.exp (2 * x) := by
      have := Real.add_one_le_exp (2 * x)
      linarith
    have hinv : Real.exp (-2 * x) = (Real.exp (2 * x))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hinv]
    have hpos : (0 : ℝ) < Real.exp (2 * x) := Real.exp_pos _
    rw [inv_le_iff_one_le_mul₀ hpos]
    linarith
  have hden : 1 / 2 ≤ 1 - Real.exp (-2 * x) := by linarith
  have hbound : Real.cosh x / Real.sinh x - 1 ≤ 4 * Real.exp (-2 * x) := by
    rw [hdiff]
    have hnum_nn : 0 ≤ 2 * Real.exp (-2 * x) := by positivity
    calc 2 * Real.exp (-2 * x) / (1 - Real.exp (-2 * x))
        ≤ 2 * Real.exp (-2 * x) / (1 / 2) :=
          div_le_div_of_nonneg_left hnum_nn (by norm_num) hden
      _ = 4 * Real.exp (-2 * x) := by ring
  have h2x : -2 * x = -Real.pi * |u| := by dsimp only [x]; ring
  rw [h2x] at hbound
  have hpi : 0 < Real.pi := Real.pi_pos
  calc (2 / Real.pi) * Real.log (Real.cosh x / Real.sinh x)
      ≤ (2 / Real.pi) * (4 * Real.exp (-Real.pi * |u|)) :=
        mul_le_mul_of_nonneg_left (le_trans hlog hbound) (by positivity)
    _ = (8 / Real.pi) * Real.exp (-Real.pi * |u|) := by ring

private lemma hwDensity_le_rpow_of_le_one {u : ℝ} (hu0 : 0 < |u|) (hu1 : |u| ≤ 1) :
    hwDensity u ≤
      ((4 / Real.pi) * Real.sqrt (4 * Real.exp 2 / Real.pi)) * |u| ^ (-(1 / 2 : ℝ)) := by
  unfold hwDensity
  set x : ℝ := Real.pi * |u| / 2
  have hx_pos : 0 < x := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hx_le2 : x ≤ 2 := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    dsimp only [x]; nlinarith
  have hsh_ge : x / 2 ≤ Real.sinh x := by
    rw [Real.sinh_eq]
    have h1 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
    have h2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hch_le : Real.cosh x ≤ Real.exp 2 := by
    rw [Real.cosh_eq]
    have h1 : Real.exp x ≤ Real.exp 2 := Real.exp_le_exp.mpr hx_le2
    have h2 : Real.exp (-x) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hratio : Real.cosh x / Real.sinh x ≤ (4 * Real.exp 2 / Real.pi) / |u| := by
    have h1 : Real.cosh x / Real.sinh x ≤ Real.exp 2 / (x / 2) :=
      div_le_div₀ (Real.exp_pos 2).le hch_le (by linarith) hsh_ge
    have h2 : Real.exp 2 / (x / 2) = (4 * Real.exp 2 / Real.pi) / |u| := by
      dsimp only [x]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hu' : |u| ≠ 0 := hu0.ne'
      field_simp; ring
    linarith
  have hz_pos : 0 < Real.cosh x / Real.sinh x :=
    div_pos (Real.cosh_pos x) (sinh_pos_of_pos hx_pos)
  have hlog_sqrt : Real.log (Real.cosh x / Real.sinh x) ≤
      2 * Real.sqrt (Real.cosh x / Real.sinh x) := by
    have hsq : Real.sqrt (Real.cosh x / Real.sinh x) ^ 2 = Real.cosh x / Real.sinh x :=
      Real.sq_sqrt hz_pos.le
    have h1 : Real.log (Real.cosh x / Real.sinh x) =
        2 * Real.log (Real.sqrt (Real.cosh x / Real.sinh x)) := by
      rw [← hsq, Real.log_pow]; norm_num
    have h2 : Real.log (Real.sqrt (Real.cosh x / Real.sinh x)) ≤
        Real.sqrt (Real.cosh x / Real.sinh x) := by
      have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hz_pos)
      linarith
    linarith
  have hsqrt_le : Real.sqrt (Real.cosh x / Real.sinh x) ≤
      Real.sqrt (4 * Real.exp 2 / Real.pi) * |u| ^ (-(1 / 2 : ℝ)) := by
    calc Real.sqrt (Real.cosh x / Real.sinh x)
        ≤ Real.sqrt ((4 * Real.exp 2 / Real.pi) / |u|) := Real.sqrt_le_sqrt hratio
      _ = Real.sqrt (4 * Real.exp 2 / Real.pi) / Real.sqrt |u| :=
          Real.sqrt_div (by positivity) |u|
      _ = Real.sqrt (4 * Real.exp 2 / Real.pi) * |u| ^ (-(1 / 2 : ℝ)) := by
          rw [div_eq_mul_inv, Real.sqrt_eq_rpow |u|, ← Real.rpow_neg hu0.le]
  calc (2 / Real.pi) * Real.log (Real.cosh x / Real.sinh x)
      ≤ (2 / Real.pi) * (2 * (Real.sqrt (4 * Real.exp 2 / Real.pi) * |u| ^ (-(1 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left (le_trans hlog_sqrt (by linarith)) (by positivity)
    _ = ((4 / Real.pi) * Real.sqrt (4 * Real.exp 2 / Real.pi)) * |u| ^ (-(1 / 2 : ℝ)) := by ring

private lemma hwDensity_integrable :
    MeasureTheory.Integrable hwDensity := by
  let C0 : ℝ := (4 / Real.pi) * Real.sqrt (4 * Real.exp 2 / Real.pi)
  have hC0 : 0 ≤ C0 := by positivity
  let g : ℝ → ℝ := fun u =>
    if |u| ≤ 1 then C0 * |u| ^ (-(1 / 2 : ℝ)) else (8 / Real.pi) * Real.exp (-Real.pi * |u|)
  have hg_int : MeasureTheory.Integrable g := by
    have hIoc : MeasureTheory.IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) := by
      have hi : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) MeasureTheory.volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      exact hi.1
    have hIcc_pos : MeasureTheory.IntegrableOn (fun u : ℝ => |u| ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) := by
      refine hIoc.congr_fun (fun u hu => ?_) measurableSet_Ioc
      rw [abs_of_pos hu.1]
    have hIco_neg : MeasureTheory.IntegrableOn (fun u : ℝ => |u| ^ (-(1 / 2 : ℝ))) (Set.Ico (-1) 0) := by
      have hneg := hIcc_pos.comp_neg
      have himg : -Set.Ioc (0 : ℝ) 1 = Set.Ico (-1 : ℝ) 0 := by
        ext u; simp only [Set.mem_neg, Set.mem_Ioc, Set.mem_Ico]
        constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      rw [himg] at hneg
      refine hneg.congr_fun (fun u _ => by simp [abs_neg]) measurableSet_Ico
    have hIcc : MeasureTheory.IntegrableOn (fun u : ℝ => |u| ^ (-(1 / 2 : ℝ))) (Set.Icc (-1) 1) := by
      have hunion : Set.Icc (-1 : ℝ) 1 = (Set.Ico (-1 : ℝ) 0 ∪ Set.Ioc 0 1) ∪ {0} := by
        ext u; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ico, Set.mem_Ioc, Set.mem_singleton_iff]
        constructor
        · rintro ⟨h1, h2⟩
          rcases lt_trichotomy u 0 with h | rfl | h
          · exact Or.inl (Or.inl ⟨h1, h⟩)
          · exact Or.inr rfl
          · exact Or.inl (Or.inr ⟨h, h2⟩)
        · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | rfl) <;> constructor <;> linarith
      rw [hunion]
      exact (hIco_neg.union hIcc_pos).union (MeasureTheory.integrableOn_singleton (hx := by simp))
    have h1 : MeasureTheory.IntegrableOn (fun u : ℝ => C0 * |u| ^ (-(1 / 2 : ℝ))) (Set.Icc (-1) 1) :=
      hIcc.const_mul C0
    have hIoi : MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (-Real.pi * u)) (Set.Ioi 1) :=
      integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) 1
    have hIoi_abs : MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (-Real.pi * |u|)) (Set.Ioi 1) := by
      refine hIoi.congr_fun (fun u hu => ?_) measurableSet_Ioi
      rw [abs_of_pos (lt_trans zero_lt_one hu)]
    have hIio_abs : MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (-Real.pi * |u|)) (Set.Iio (-1)) := by
      have hneg := hIoi_abs.comp_neg
      have himg : -Set.Ioi (1 : ℝ) = Set.Iio (-1 : ℝ) := by
        ext u; simp only [Set.mem_neg, Set.mem_Ioi, Set.mem_Iio]
        constructor <;> intro h <;> linarith
      rw [himg] at hneg
      refine hneg.congr_fun (fun u _ => by simp [abs_neg]) measurableSet_Iio
    have hcompl : MeasureTheory.IntegrableOn (fun u : ℝ => (8 / Real.pi) * Real.exp (-Real.pi * |u|))
        (Set.Icc (-1 : ℝ) 1)ᶜ := by
      have heq : (Set.Icc (-1 : ℝ) 1)ᶜ = Set.Iio (-1 : ℝ) ∪ Set.Ioi 1 := by
        ext u; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
        push Not; constructor
        · intro h; by_cases h1 : u < -1
          · exact Or.inl h1
          · exact Or.inr (h (by linarith))
        · rintro (h | h) h1 <;> linarith
      rw [heq]
      exact (hIio_abs.union hIoi_abs).const_mul (8 / Real.pi)
    have hset : {u : ℝ | |u| ≤ 1} = Set.Icc (-1 : ℝ) 1 := by
      ext u; simp [abs_le]
    have hg_ind : g = (Set.Icc (-1 : ℝ) 1).indicator (fun u => C0 * |u| ^ (-(1 / 2 : ℝ))) +
        (Set.Icc (-1 : ℝ) 1)ᶜ.indicator (fun u => (8 / Real.pi) * Real.exp (-Real.pi * |u|)) := by
      funext u
      dsimp only [g]
      by_cases hu : |u| ≤ 1
      · have hmem : u ∈ Set.Icc (-1 : ℝ) 1 := by rw [← hset]; exact hu
        simp [hu, Set.indicator_of_mem hmem, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem)]
      · have hmem : u ∉ Set.Icc (-1 : ℝ) 1 := by rw [← hset]; exact hu
        simp [hu, Set.indicator_of_notMem hmem, Set.indicator_of_mem (Set.mem_compl hmem)]
    rw [hg_ind]
    exact (h1.integrable_indicator measurableSet_Icc).add
      (hcompl.integrable_indicator measurableSet_Icc.compl)
  have hmeas : MeasureTheory.AEStronglyMeasurable hwDensity MeasureTheory.volume := by
    apply Measurable.aestronglyMeasurable
    unfold hwDensity
    fun_prop
  refine hg_int.mono' hmeas (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hwDensity_nonneg u)]
  dsimp only [g]
  split_ifs with h
  · by_cases hu0 : u = 0
    · subst hu0; simp [hwDensity]
    · exact hwDensity_le_rpow_of_le_one (abs_pos.mpr hu0) h
  · push Not at h
    exact hwDensity_le_exp_of_one_le h.le

private lemma hwDensity_tail_integral_le {T : ℝ} (hT : 1 ≤ T) :
    ∫ u in {u : ℝ | |u| ≤ T}ᶜ, hwDensity u ≤ (16 / Real.pi ^ 2) * Real.exp (-Real.pi * T) := by
  have hcompl : {u : ℝ | |u| ≤ T}ᶜ = Set.Iio (-T) ∪ Set.Ioi T := by
    ext u; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    push Not; constructor
    · intro h
      rcases lt_or_ge u 0 with hu | hu
      · left; rw [abs_of_neg hu] at h; linarith
      · right; rw [abs_of_nonneg hu] at h; linarith
    · rintro (h | h)
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
  have hdisj : Disjoint (Set.Iio (-T)) (Set.Ioi T) :=
    Set.disjoint_left.mpr fun u h1 h2 => by
      simp only [Set.mem_Iio, Set.mem_Ioi] at h1 h2; linarith
  have hIoi : MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (-Real.pi * u)) (Set.Ioi T) :=
    integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) T
  have hIoi_val : ∫ u in Set.Ioi T, Real.exp (-Real.pi * u) = Real.exp (-Real.pi * T) / Real.pi := by
    have h := integral_exp_mul_Ioi (a := -Real.pi) (by linarith [Real.pi_pos]) T
    rw [h]; ring
  have hIoi_hw : ∫ u in Set.Ioi T, hwDensity u ≤ (8 / Real.pi ^ 2) * Real.exp (-Real.pi * T) := by
    have hle : ∫ u in Set.Ioi T, hwDensity u ≤
        ∫ u in Set.Ioi T, (8 / Real.pi) * Real.exp (-Real.pi * u) := by
      apply MeasureTheory.setIntegral_mono_on hwDensity_integrable.integrableOn
        (hIoi.const_mul _) measurableSet_Ioi
      intro u hu
      have habs : |u| = u := abs_of_pos (lt_trans (by linarith) hu)
      have h1 : 1 ≤ |u| := by rw [habs]; linarith [Set.mem_Ioi.mp hu]
      simpa [habs] using hwDensity_le_exp_of_one_le h1
    rw [MeasureTheory.integral_const_mul, hIoi_val] at hle
    calc ∫ u in Set.Ioi T, hwDensity u
        ≤ (8 / Real.pi) * (Real.exp (-Real.pi * T) / Real.pi) := hle
      _ = (8 / Real.pi ^ 2) * Real.exp (-Real.pi * T) := by ring
  have hIio_hw : ∫ u in Set.Iio (-T), hwDensity u = ∫ u in Set.Ioi T, hwDensity u := by
    rw [← MeasureTheory.integral_indicator measurableSet_Iio,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    rw [← MeasureTheory.integral_sub_left_eq_self ((Set.Iio (-T)).indicator hwDensity)
      MeasureTheory.volume (0 : ℝ)]
    congr 1; funext u
    rw [zero_sub]
    by_cases hu : T < u
    · have h1 : -u ∈ Set.Iio (-T) := by simp only [Set.mem_Iio]; linarith
      have h2 : u ∈ Set.Ioi T := hu
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      unfold hwDensity; simp [abs_neg]
    · have h1 : -u ∉ Set.Iio (-T) := by simp only [Set.mem_Iio]; linarith
      have h2 : u ∉ Set.Ioi T := hu
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  rw [hcompl, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
    hwDensity_integrable.integrableOn hwDensity_integrable.integrableOn, hIio_hw]
  calc (∫ u in Set.Ioi T, hwDensity u) + (∫ u in Set.Ioi T, hwDensity u)
      ≤ (8 / Real.pi ^ 2) * Real.exp (-Real.pi * T) +
        (8 / Real.pi ^ 2) * Real.exp (-Real.pi * T) := add_le_add hIoi_hw hIoi_hw
    _ = (16 / Real.pi ^ 2) * Real.exp (-Real.pi * T) := by ring

/-- **Proved Perturbed Unbounded Exterior Ball-Cut Bound** for `D + K + t V` vs `D_B + t V`:
uses only `LR.hamiltonian_lr_comm`, `PauliTwirl`, and our 2-step Duhamel (`alphaConj_comm_eq_alphaConj`
+ `opNorm_alphaConj_sub_le_duhamel`). -/
theorem perturbed_exterior_cut_proved {d q r₀ : ℕ} {J : ℝ}
    (LR : LiebRobinsonInputs d q r₀ J) (r_V : ℕ) (J_V : ℝ) (hJV : 0 ≤ J_V) :
    ∃ C_p v_p c_p : ℝ, 0 < C_p ∧ 0 < v_p ∧ 0 < c_p ∧
      ∀ (I : Interaction d q r₀ J) (Λ E : Finset (Site d)) (hE : E ⊆ Λ)
        (y : Site d) (_hy : y ∈ Λ) (r : ℕ) (_hr : r_V ≤ r)
        (K : Op d q E) (V : Op d q (ball Λ y r_V)) (t u : ℝ),
        K.IsHermitian → V.IsHermitian → opNorm V ≤ J_V → |t| ≤ 1 →
        Disjoint (ball Λ y r) E →
        let M₁ := inducedHam I Λ + embedOp hE K
        let DB := embedOp (Finset.filter_subset _ _) (inducedHam I (ball Λ y r))
        let Ve := embedOp (Finset.filter_subset _ _) V
        opNorm (alphaConj (M₁ + (t : ℂ) • Ve) (Complex.I * (u : ℂ)) Ve -
          alphaConj (DB + (t : ℂ) • Ve) (Complex.I * (u : ℂ)) Ve) ≤
          C_p * |u| * (1 + 2 * J_V * |u|) * Real.exp (v_p * |u| - c_p * (r : ℝ)) := by
  have hC_lr := LR.hC_lr
  have hv_lr := LR.hv_lr
  have hc_lr := LR.hc_lr
  let c_p : ℝ := LR.c_lr / 2
  have hc_p : 0 < c_p := half_pos hc_lr
  obtain ⟨C_abs, hC_abs, habs⟩ := poly_exp_absorb d r₀ (LR.c_lr / 2) hc_p
  let vol_r0 : ℝ := ((2 * r₀ + 1) ^ d : ℝ)
  let vol_rv : ℝ := ((2 * r_V + 1) ^ d : ℝ)
  let C_p : ℝ := 2 * (max J 1) * C_abs * vol_r0 * LR.C_lr * (max J_V 1) * vol_rv *
    Real.exp (LR.c_lr * ((r₀ : ℝ) + (r_V : ℝ)))
  have hC_p : 0 < C_p := by positivity
  refine ⟨C_p, LR.v_lr, c_p, hC_p, hv_lr, hc_p, ?_⟩
  intro I Λ E hE y hy r hr K V t u hK hV hVnorm ht hDisjBE
  dsimp only
  let B := ball Λ y r
  have hBsub : B ⊆ Λ := Finset.filter_subset _ _
  have hVsubB : ball Λ y r_V ⊆ B := ball_subset_ball Λ y hr
  let M₁ := inducedHam I Λ + embedOp hE K
  let DB := embedOp hBsub (inducedHam I B)
  let Ve := embedOp (Finset.filter_subset _ _) V
  have hVe_herm : Ve.IsHermitian := embedOp_isHermitian _ hV
  have htVe_herm : ((t : ℂ) • Ve).IsHermitian := by
    change (((t : ℝ) : ℂ) • Ve)ᴴ = _
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hVe_herm.eq]
  have hVe_norm : opNorm Ve ≤ J_V := le_trans (opNorm_embedOp_le _ V) hVnorm
  obtain ⟨D_out, hD_out_herm, hsplit, hdist_cross, hnorm_cross⟩ := inducedHam_split_ball I Λ y r
  let crossSet := Λ.powerset.filter (fun Z => ¬ Z ⊆ B ∧ ¬ Z ⊆ Λ \ B ∧ I.term Z ≠ 0)
  let D_cross : Op d q Λ := ∑ Z ∈ crossSet.attach,
    embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1)
  let D_dec : Op d q Λ := DB + embedOp Finset.sdiff_subset D_out + embedOp hE K
  have hM₁_eq : M₁ = D_dec + D_cross := by
    change inducedHam I Λ + embedOp hE K =
      (embedOp hBsub (inducedHam I B) + embedOp Finset.sdiff_subset D_out + embedOp hE K) +
      D_cross
    rw [hsplit]
    have h1 : embedOp (Finset.filter_subset _ _) (inducedHam I (ball Λ y r)) =
        embedOp hBsub (inducedHam I B) := rfl
    have h2 : ∑ Z ∈ (Λ.powerset.filter (fun Z => ¬ Z ⊆ ball Λ y r ∧ ¬ Z ⊆ Λ \ ball Λ y r ∧ I.term Z ≠ 0)).attach,
        embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1) = D_cross := rfl
    rw [h1, h2]; abel
  have hsub_cross : (M₁ + (t : ℂ) • Ve) - (D_dec + (t : ℂ) • Ve) = D_cross := by
    rw [hM₁_eq]; abel
  have hDB_herm : (inducedHam I B).IsHermitian := by
    unfold inducedHam
    change (∑ Z ∈ B.powerset.attach, embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1))ᴴ = _
    rw [Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl; intro Z _
    exact (embedOp_isHermitian _ (I.term_herm Z.1)).eq
  have hM₁_herm : M₁.IsHermitian := by
    have hI : (inducedHam I Λ).IsHermitian := by
      unfold inducedHam
      change (∑ Z ∈ Λ.powerset.attach, embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1))ᴴ = _
      rw [Matrix.conjTranspose_sum]
      apply Finset.sum_congr rfl; intro Z _
      exact (embedOp_isHermitian _ (I.term_herm Z.1)).eq
    exact hI.add (embedOp_isHermitian hE hK)
  have hD_dec_herm : D_dec.IsHermitian :=
    ((embedOp_isHermitian hBsub hDB_herm).add (embedOp_isHermitian Finset.sdiff_subset hD_out_herm)).add
      (embedOp_isHermitian hE hK)
  have hDBt_herm : (DB + (t : ℂ) • Ve).IsHermitian :=
    (embedOp_isHermitian hBsub hDB_herm).add htVe_herm
  have hVe_eq_B : Ve = embedOp hBsub (embedOp hVsubB V) := embedOp_trans hVsubB hBsub V
  have hDBt_eq_B : DB + (t : ℂ) • Ve =
      embedOp hBsub (inducedHam I B + (t : ℂ) • embedOp hVsubB V) := by
    dsimp only [DB]
    rw [hVe_eq_B, ← embedOp_smul, ← embedOp_add]
  have hdec_eq : ∀ s : ℝ, alphaConj (D_dec + (t : ℂ) • Ve) (Complex.I * (s : ℂ)) Ve =
      alphaConj (DB + (t : ℂ) • Ve) (Complex.I * (s : ℂ)) Ve := by
    intro s
    have hassoc : D_dec + (t : ℂ) • Ve =
        (DB + (t : ℂ) • Ve) + (embedOp Finset.sdiff_subset D_out + embedOp hE K) := by
      dsimp only [D_dec]; abel
    rw [hassoc]
    apply alphaConj_add_of_commute
    · rw [hDBt_eq_B, Matrix.mul_add, Matrix.add_mul,
        embedOp_comm_of_disjoint hBsub Finset.sdiff_subset Finset.disjoint_sdiff,
        embedOp_comm_of_disjoint hBsub hE hDisjBE]
    · rw [hVe_eq_B, Matrix.add_mul, Matrix.mul_add,
        embedOp_comm_of_disjoint Finset.sdiff_subset hBsub Finset.disjoint_sdiff.symm,
        embedOp_comm_of_disjoint hE hBsub hDisjBE.symm]
  change opNorm (alphaConj (M₁ + (t : ℂ) • Ve) (Complex.I * (u : ℂ)) Ve -
    alphaConj (DB + (t : ℂ) • Ve) (Complex.I * (u : ℂ)) Ve) ≤ _
  rw [← hdec_eq u]
  let Bnd : ℝ := C_p * (1 + 2 * J_V * |u|) * Real.exp (LR.v_lr * |u| - c_p * (r : ℝ))
  have hBnd_nn : 0 ≤ Bnd := by positivity
  have hduhamel := opNorm_alphaConj_sub_le_duhamel (hM₁_herm.add htVe_herm)
    (hD_dec_herm.add htVe_herm) Ve u Bnd hBnd_nn ?_
  · calc opNorm _ ≤ |u| * Bnd := hduhamel
      _ = C_p * |u| * (1 + 2 * J_V * |u|) * Real.exp (LR.v_lr * |u| - c_p * (r : ℝ)) := by
          dsimp only [Bnd]; ring
  · intro s hs
    have hs_abs : |s| ≤ |u| := by
      rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1, abs_of_nonneg (le_trans h1 h2)]; exact h2
      · rw [abs_of_nonpos h2, abs_of_nonpos (le_trans h1 h2)]; linarith
    rw [hsub_cross, hdec_eq s]
    let A : Op d q Λ := alphaConj (DB + (t : ℂ) • Ve) (Complex.I * (s : ℂ)) Ve
    have hA_emb : A = embedOp hBsub (alphaConj (inducedHam I B + (t : ℂ) • embedOp hVsubB V)
        (Complex.I * (s : ℂ)) (embedOp hVsubB V)) := by
      change alphaConj (DB + (t : ℂ) • Ve) (Complex.I * (s : ℂ)) Ve = _
      rw [hDBt_eq_B, hVe_eq_B, alphaConj_embedOp]
    let E_lr : ℝ := Real.exp (LR.v_lr * |u| - LR.c_lr * ((r : ℝ) - (r₀ : ℝ) - (r_V : ℝ)))
    let B_site : ℝ := (1 + 2 * J_V * |u|) * LR.C_lr * (max J_V 1) * vol_rv * E_lr
    have hZ_term : ∀ Z (hZ : Z ∈ crossSet),
        opNorm (embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp hZ).1) (I.term Z) * A -
          A * embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp hZ).1) (I.term Z)) ≤
        2 * opNorm (I.term Z) * vol_r0 * B_site := by
      intro Z hZ
      have hZsub : Z ⊆ Λ := Finset.mem_powerset.mp (Finset.mem_filter.mp hZ).1
      have hpauli := opNorm_comm_embedOp_le_sum_pauli hZsub (I.term Z) A
      have hZcard : (Z.card : ℝ) ≤ vol_r0 := by
        have hZf := Finset.mem_filter.mp hZ
        have hdiam : diam Z ≤ r₀ := by
          by_contra hgt; push Not at hgt; exact hZf.2.2.2 (I.term_range Z hgt)
        rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
        · simp [vol_r0]; positivity
        · have hZsubBall : Z ⊆ ball Λ z₀ r₀ := fun z hz => by
            refine Finset.mem_filter.mpr ⟨hZsub hz, le_trans ?_ hdiam⟩
            exact Finset.le_sup (b := (z₀, z)) (f := fun p : Site d × Site d => l1Dist p.1 p.2)
              (Finset.mem_product.mpr ⟨hz₀, hz⟩)
          have hle_nat : Z.card ≤ (2 * r₀ + 1) ^ d :=
            le_trans (Finset.card_le_card hZsubBall) (proof_core_lattice_and_coloring.2.2.1 d Λ z₀ r₀)
          dsimp only [vol_r0]; exact_mod_cast hle_nat
      have hper_site : ∀ z ∈ Z.attach,
          ((4 : ℝ) ^ q)⁻¹ * ∑ w : Fin (4 ^ q),
            opNorm (A * onSitePauli (hZsub z.2) w - onSitePauli (hZsub z.2) w * A) ≤ B_site := by
        intro z _
        have hdist_yz : r - r₀ ≤ l1Dist y z.1 := (hdist_cross Z hZ z.1 z.2).1
        have hper_w : ∀ w : Fin (4 ^ q),
            opNorm (A * onSitePauli (hZsub z.2) w - onSitePauli (hZsub z.2) w * A) ≤ B_site := by
          intro w
          let Wz : Op d q Λ := onSitePauli (hZsub z.2) w
          by_cases hzB : z.1 ∈ B
          · -- Unperturbed LR bound inside `B` for ANY `τ` with `|τ| ≤ |u|`!
            have hpauli_emb : Wz = embedOp hBsub (embedOp (Finset.singleton_subset_iff.mpr hzB)
                (pauliAtSingleton z.1 w)) := by
              dsimp only [Wz]
              rw [onSitePauli_eq_embedOp (hZsub z.2) w,
                ← embedOp_trans (Finset.singleton_subset_iff.mpr hzB) hBsub]
            have hembed_sub : ∀ (X₁ X₂ : Op d q B),
                embedOp hBsub X₁ - embedOp hBsub X₂ = embedOp hBsub (X₁ - X₂) := fun X₁ X₂ => by
              rw [sub_eq_add_neg, sub_eq_add_neg, embedOp_add]
              congr 1; simpa using (embedOp_smul hBsub (-1 : ℂ) X₂).symm
            have hbase_lr : ∀ τ : ℝ, |τ| ≤ |u| →
                opNorm (Ve * alphaConj DB (Complex.I * (τ : ℂ)) Wz -
                  alphaConj DB (Complex.I * (τ : ℂ)) Wz * Ve) ≤
                LR.C_lr * (max J_V 1) * vol_rv * E_lr := by
              intro τ hτ
              have hcomm_eq :
                  opNorm (alphaConj DB (Complex.I * ((-τ : ℝ) : ℂ)) Ve * Wz -
                    Wz * alphaConj DB (Complex.I * ((-τ : ℝ) : ℂ)) Ve) =
                  opNorm (Ve * alphaConj DB (Complex.I * (τ : ℂ)) Wz -
                    alphaConj DB (Complex.I * (τ : ℂ)) Wz * Ve) := by
                have h := alphaConj_comm_eq_alphaConj (embedOp_isHermitian hBsub hDB_herm) (-τ) Ve Wz
                simpa [neg_neg] using h
              rw [← hcomm_eq]
              have hV_ev : alphaConj DB (Complex.I * ((-τ : ℝ) : ℂ)) Ve =
                  embedOp hBsub (alphaConj (inducedHam I B) (Complex.I * ((-τ : ℝ) : ℂ))
                    (embedOp hVsubB V)) := by
                dsimp only [DB]; rw [hVe_eq_B, alphaConj_embedOp]
              rw [hV_ev, hpauli_emb, ← embedOp_mul, ← embedOp_mul, hembed_sub]
              have hle_B := opNorm_embedOp_le hBsub
                (alphaConj (inducedHam I B) (Complex.I * ((-τ : ℝ) : ℂ)) (embedOp hVsubB V) *
                  embedOp (Finset.singleton_subset_iff.mpr hzB) (pauliAtSingleton z.1 w) -
                embedOp (Finset.singleton_subset_iff.mpr hzB) (pauliAtSingleton z.1 w) *
                  alphaConj (inducedHam I B) (Complex.I * ((-τ : ℝ) : ℂ)) (embedOp hVsubB V))
              have hlr := LR.hamiltonian_lr_comm I B (ball Λ y r_V) hVsubB V z.1 hzB
                (pauliAtSingleton z.1 w) (-τ) (pauliAtSingleton_isUnitaryMat z.1 w)
              have hsum_v : ∑ v ∈ ball Λ y r_V,
                  Real.exp (LR.v_lr * |-τ| - LR.c_lr * (l1Dist v z.1 : ℝ)) ≤ vol_rv * E_lr := by
                have hterm : ∀ v ∈ ball Λ y r_V,
                    Real.exp (LR.v_lr * |-τ| - LR.c_lr * (l1Dist v z.1 : ℝ)) ≤ E_lr := by
                  intro v hv
                  apply Real.exp_le_exp.mpr
                  rw [abs_neg]
                  have hyv : l1Dist y v ≤ r_V := (Finset.mem_filter.mp hv).2
                  have htri : l1Dist y z.1 ≤ l1Dist y v + l1Dist v z.1 :=
                    (proof_core_lattice_and_coloring.1 d y v z.1).2.2.1
                  have hnat : r ≤ l1Dist v z.1 + r₀ + r_V := by omega
                  have hreal : (r : ℝ) ≤ (l1Dist v z.1 : ℝ) + (r₀ : ℝ) + (r_V : ℝ) := by
                    exact_mod_cast hnat
                  nlinarith
                calc ∑ v ∈ ball Λ y r_V, Real.exp (LR.v_lr * |-τ| - LR.c_lr * (l1Dist v z.1 : ℝ))
                    ≤ ∑ _v ∈ ball Λ y r_V, E_lr := Finset.sum_le_sum hterm
                  _ = ((ball Λ y r_V).card : ℝ) * E_lr := by simp [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ vol_rv * E_lr := mul_le_mul_of_nonneg_right
                      (by dsimp only [vol_rv]; exact_mod_cast (proof_core_lattice_and_coloring.2.2.1 d Λ y r_V))
                      (Real.exp_pos _).le
              have hV_le : opNorm V ≤ max J_V 1 := le_trans hVnorm (le_max_left _ _)
              calc opNorm _ ≤ LR.C_lr * opNorm V *
                      ∑ v ∈ ball Λ y r_V, Real.exp (LR.v_lr * |-τ| - LR.c_lr * (l1Dist v z.1 : ℝ)) :=
                    le_trans hle_B hlr
                _ ≤ LR.C_lr * (max J_V 1) * (vol_rv * E_lr) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hV_le hC_lr.le) hsum_v
                      (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity)
                _ = LR.C_lr * (max J_V 1) * vol_rv * E_lr := by ring
            -- Now apply `alphaConj_comm_eq_alphaConj` + inner Duhamel for `DB + t Ve` vs `DB` on `Wz`!
            have hswap := alphaConj_comm_eq_alphaConj hDBt_herm s Ve Wz
            have hinner_duh :
                opNorm (alphaConj (DB + (t : ℂ) • Ve) (Complex.I * ((-s : ℝ) : ℂ)) Wz -
                  alphaConj DB (Complex.I * ((-s : ℝ) : ℂ)) Wz) ≤
                |u| * (LR.C_lr * (max J_V 1) * vol_rv * E_lr) := by
              have hduh := opNorm_alphaConj_sub_le_duhamel hDBt_herm
                (embedOp_isHermitian hBsub hDB_herm) Wz (-s)
                (LR.C_lr * (max J_V 1) * vol_rv * E_lr) (by positivity) (by
                  intro τ hτ
                  have hτ_abs : |τ| ≤ |u| := by
                    have h1 : |τ| ≤ |-s| := by
                      rcases Set.mem_uIcc.mp hτ with ⟨ha, hb⟩ | ⟨ha, hb⟩
                      · rw [abs_of_nonneg ha, abs_of_nonneg (le_trans ha hb)]; exact hb
                      · rw [abs_of_nonpos hb, abs_of_nonpos (le_trans ha hb)]; linarith
                    rw [abs_neg] at h1; exact le_trans h1 hs_abs
                  have hdiff_H : (DB + (t : ℂ) • Ve) - DB = (t : ℂ) • Ve := by abel
                  rw [hdiff_H, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, opNorm_smul]
                  have htnorm : ‖(t : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real] using ht
                  calc ‖(t : ℂ)‖ * opNorm (Ve * alphaConj DB (Complex.I * (τ : ℂ)) Wz -
                          alphaConj DB (Complex.I * (τ : ℂ)) Wz * Ve)
                      ≤ 1 * (LR.C_lr * (max J_V 1) * vol_rv * E_lr) :=
                        mul_le_mul htnorm (hbase_lr τ hτ_abs) (opNorm_nonneg _) zero_le_one
                    _ = LR.C_lr * (max J_V 1) * vol_rv * E_lr := one_mul _)
              rw [abs_neg] at hduh
              exact le_trans hduh (mul_le_mul_of_nonneg_right hs_abs (by positivity))
            -- Combine via triangle inequality: `[Ve, α_{-is}^{DB+tVe}(Wz)] = [Ve, α_{-is}^{DB}(Wz)] + [Ve, Δ]`
            let Δ : Op d q Λ := alphaConj (DB + (t : ℂ) • Ve) (Complex.I * ((-s : ℝ) : ℂ)) Wz -
              alphaConj DB (Complex.I * ((-s : ℝ) : ℂ)) Wz
            have hsplit_comm :
                Ve * alphaConj (DB + (t : ℂ) • Ve) (Complex.I * ((-s : ℝ) : ℂ)) Wz -
                  alphaConj (DB + (t : ℂ) • Ve) (Complex.I * ((-s : ℝ) : ℂ)) Wz * Ve =
                (Ve * alphaConj DB (Complex.I * ((-s : ℝ) : ℂ)) Wz -
                  alphaConj DB (Complex.I * ((-s : ℝ) : ℂ)) Wz * Ve) +
                (Ve * Δ - Δ * Ve) := by
              dsimp only [Δ]; simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
            have hΔ_comm : opNorm (Ve * Δ - Δ * Ve) ≤
                2 * J_V * |u| * (LR.C_lr * (max J_V 1) * vol_rv * E_lr) := by
              calc opNorm (Ve * Δ - Δ * Ve)
                  ≤ opNorm (Ve * Δ) + opNorm (Δ * Ve) := opNorm_sub_le _ _
                _ ≤ opNorm Ve * opNorm Δ + opNorm Δ * opNorm Ve :=
                    add_le_add (opNorm_mul_le _ _) (opNorm_mul_le _ _)
                _ = 2 * opNorm Ve * opNorm Δ := by ring
                _ ≤ 2 * J_V * (|u| * (LR.C_lr * (max J_V 1) * vol_rv * E_lr)) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hVe_norm zero_le_two) hinner_duh
                      (opNorm_nonneg _) (by positivity)
                _ = 2 * J_V * |u| * (LR.C_lr * (max J_V 1) * vol_rv * E_lr) := by ring
            have hbase_s := hbase_lr (-s) (by rwa [abs_neg])
            calc opNorm (A * Wz - Wz * A)
                = opNorm (Ve * alphaConj (DB + (t : ℂ) • Ve) (Complex.I * ((-s : ℝ) : ℂ)) Wz -
                    alphaConj (DB + (t : ℂ) • Ve) (Complex.I * ((-s : ℝ) : ℂ)) Wz * Ve) := hswap
              _ ≤ opNorm (Ve * alphaConj DB (Complex.I * ((-s : ℝ) : ℂ)) Wz -
                    alphaConj DB (Complex.I * ((-s : ℝ) : ℂ)) Wz * Ve) +
                  opNorm (Ve * Δ - Δ * Ve) := by rw [hsplit_comm]; exact opNorm_add_le _ _
              _ ≤ LR.C_lr * (max J_V 1) * vol_rv * E_lr +
                  2 * J_V * |u| * (LR.C_lr * (max J_V 1) * vol_rv * E_lr) :=
                  add_le_add hbase_s hΔ_comm
              _ = B_site := by dsimp only [B_site]; ring
          · -- `z ∉ B`: `A` is supported in `B`, so `[A, Wz] = 0`!
            have hdisj_z : Disjoint B {z.1} := Finset.disjoint_singleton_right.mpr hzB
            rw [hA_emb, onSitePauli_eq_embedOp (hZsub z.2) w,
              embedOp_comm_of_disjoint hBsub (Finset.singleton_subset_iff.mpr (hZsub z.2)) hdisj_z,
              sub_self]
            have h0 : opNorm (0 : Op d q Λ) = 0 := by simp [opNorm]
            rw [h0]; dsimp only [B_site]; positivity
        calc ((4 : ℝ) ^ q)⁻¹ * ∑ w : Fin (4 ^ q),
                opNorm (A * onSitePauli (hZsub z.2) w - onSitePauli (hZsub z.2) w * A)
            ≤ ((4 : ℝ) ^ q)⁻¹ * ∑ _w : Fin (4 ^ q), B_site :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hper_w w) (by positivity)
          _ = B_site := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; field_simp
      calc opNorm (embedOp hZsub (I.term Z) * A - A * embedOp hZsub (I.term Z))
          ≤ 2 * opNorm (I.term Z) * ∑ z ∈ Z.attach,
              ((4 : ℝ) ^ q)⁻¹ * ∑ w : Fin (4 ^ q),
                opNorm (A * onSitePauli (hZsub z.2) w - onSitePauli (hZsub z.2) w * A) := hpauli
        _ ≤ 2 * opNorm (I.term Z) * ∑ _z ∈ Z.attach, B_site :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_site) (by linarith [opNorm_nonneg (I.term Z)])
        _ = 2 * opNorm (I.term Z) * (Z.card : ℝ) * B_site := by
            rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]; ring
        _ ≤ 2 * opNorm (I.term Z) * vol_r0 * B_site := by
            have hBnn : 0 ≤ B_site := by dsimp only [B_site]; positivity
            have h1 : 2 * opNorm (I.term Z) * (Z.card : ℝ) ≤ 2 * opNorm (I.term Z) * vol_r0 :=
              mul_le_mul_of_nonneg_left hZcard (by linarith [opNorm_nonneg (I.term Z)])
            exact mul_le_mul_of_nonneg_right h1 hBnn
    let g : {Z // Z ∈ crossSet} → Op d q Λ := fun Z =>
      embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1) * A -
        A * embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1)
    have hcomm_sum : D_cross * A - A * D_cross = ∑ Z ∈ crossSet.attach, g Z := by
      dsimp only [D_cross, g]
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [hcomm_sum]
    let S_cross : ℝ := ∑ Z ∈ crossSet, opNorm (I.term Z)
    have hsum_le : opNorm (∑ Z ∈ crossSet.attach, g Z) ≤ 2 * S_cross * vol_r0 * B_site := by
      calc opNorm (∑ Z ∈ crossSet.attach, g Z)
          ≤ ∑ Z ∈ crossSet.attach, opNorm (g Z) := norm_sum_le crossSet.attach g
        _ ≤ ∑ Z ∈ crossSet.attach, (opNorm (I.term Z.1) * (2 * vol_r0 * B_site)) := by
            apply Finset.sum_le_sum; intro Z _
            have h := hZ_term Z.1 Z.2; linarith
        _ = (∑ Z ∈ crossSet.attach, opNorm (I.term Z.1)) * (2 * vol_r0 * B_site) :=
            (Finset.sum_mul _ _ _).symm
        _ = S_cross * (2 * vol_r0 * B_site) := by
            congr 1; exact Finset.sum_attach crossSet (fun Z => opNorm (I.term Z))
        _ = 2 * S_cross * vol_r0 * B_site := by ring
    have hexp_split :
        E_lr = Real.exp (LR.c_lr * ((r₀ : ℝ) + (r_V : ℝ))) *
          Real.exp (-(LR.c_lr / 2) * (r : ℝ)) * Real.exp (LR.v_lr * |u| - c_p * (r : ℝ)) := by
      dsimp only [E_lr]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [c_p]; ring
    have hJle : J ≤ max J 1 := le_max_left J 1
    have hBsite_nn : 0 ≤ B_site := by dsimp only [B_site]; positivity
    have hK_nn : 0 ≤ vol_r0 * ((1 + 2 * J_V * |u|) * LR.C_lr * (max J_V 1) * vol_rv) *
        Real.exp (LR.c_lr * ((r₀ : ℝ) + (r_V : ℝ))) * Real.exp (LR.v_lr * |u| - c_p * (r : ℝ)) := by
      positivity
    have hfinal : 2 * S_cross * vol_r0 * B_site ≤ Bnd := by
      have h1 : 2 * S_cross ≤ 2 * (J * ((2 * (r + r₀) + 1) ^ d : ℝ)) :=
        mul_le_mul_of_nonneg_left hnorm_cross zero_le_two
      have hstep1 : 2 * S_cross * vol_r0 * B_site ≤
          2 * (J * ((2 * (r + r₀) + 1) ^ d : ℝ)) * vol_r0 * B_site :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) hBsite_nn
      have hstep2 : 2 * (J * ((2 * (r + r₀) + 1) ^ d : ℝ)) * vol_r0 * B_site =
          2 * J * (((2 * (r + r₀) + 1) ^ d : ℝ) * Real.exp (-(LR.c_lr / 2) * (r : ℝ))) *
          (vol_r0 * ((1 + 2 * J_V * |u|) * LR.C_lr * (max J_V 1) * vol_rv) *
            Real.exp (LR.c_lr * ((r₀ : ℝ) + (r_V : ℝ))) * Real.exp (LR.v_lr * |u| - c_p * (r : ℝ))) := by
        dsimp only [B_site]; rw [hexp_split]
        set a1 : ℝ := ((2 * (r + r₀) + 1) ^ d : ℝ)
        set a2 : ℝ := Real.exp (LR.c_lr * ((r₀ : ℝ) + (r_V : ℝ)))
        set a3 : ℝ := Real.exp (-(LR.c_lr / 2) * (r : ℝ))
        set a4 : ℝ := Real.exp (LR.v_lr * |u| - c_p * (r : ℝ))
        ring
      have h3a : 2 * J * (((2 * (r + r₀) + 1) ^ d : ℝ) * Real.exp (-(LR.c_lr / 2) * (r : ℝ))) ≤
          2 * (max J 1) * C_abs :=
        mul_le_mul (mul_le_mul_of_nonneg_left hJle zero_le_two) (habs r)
          (mul_nonneg (by positivity) (Real.exp_pos _).le) (by positivity)
      have h3b := mul_le_mul_of_nonneg_right h3a hK_nn
      have h3eq : 2 * (max J 1) * C_abs *
          (vol_r0 * ((1 + 2 * J_V * |u|) * LR.C_lr * (max J_V 1) * vol_rv) *
            Real.exp (LR.c_lr * ((r₀ : ℝ) + (r_V : ℝ))) * Real.exp (LR.v_lr * |u| - c_p * (r : ℝ))) =
          Bnd := by
        dsimp only [Bnd, C_p]; ring
      linarith
    exact le_trans hsum_le hfinal

/-- **Proved `K`-Independent Hastings–Wen Localized Spectral-Flow Factor** (derived purely
from `LR.hamiltonian_lr_comm` and non-lattice `SF : SpectralFlowInputs`):
replaces the old lattice-level `spectral_flow_factor` field with a 100% proved theorem! -/
theorem spectral_flow_factor_proved {d q r₀ : ℕ} {J : ℝ}
    (LR : LiebRobinsonInputs d q r₀ J) (SF : SpectralFlowInputs)
    (r_V : ℕ) (J_V : ℝ) (hJV : 0 ≤ J_V) :
    ∃ C_sf c_sf : ℝ, 0 < C_sf ∧ 0 < c_sf ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d))
        (y : Site d) (_hy : y ∈ Λ) (r : ℕ) (_hr : r_V ≤ r)
        (V : Op d q (ball Λ y r_V)) (s : ℝ),
        V.IsHermitian → opNorm V ≤ J_V → |s| ≤ 1 →
        let B := ball Λ y r
        let hB : B ⊆ Λ := Finset.filter_subset _ _
        let D := inducedHam I Λ
        let Vs : Op d q Λ := ((s : ℂ)) • embedOp (Finset.filter_subset _ _) V
        ∃ (OsB OsBInv : Op d q B),
          OsB * OsBInv = 1 ∧ OsBInv * OsB = 1 ∧
          opNorm OsB ≤ Real.exp (J_V / 2) ∧ opNorm OsBInv ≤ Real.exp (J_V / 2) ∧
          ∀ (E : Finset (Site d)) (hE : E ⊆ Λ) (K : Op d q E),
            K.IsHermitian → Disjoint B E →
            ∃ (Os OsInv : Op d q Λ),
              Os * OsInv = 1 ∧ OsInv * Os = 1 ∧
              matExp (-((D + embedOp hE K) + Vs)) =
                Os * matExp (-(D + embedOp hE K)) * Osᴴ ∧
              opNorm Os ≤ Real.exp (J_V / 2) ∧ opNorm OsInv ≤ Real.exp (J_V / 2) ∧
              opNorm (Os - embedOp hB OsB) ≤ C_sf * Real.exp (-c_sf * (r : ℝ)) := by
  obtain ⟨C_p, v_p, c_p, hC_p, hv_p, hc_p, hpert⟩ := perturbed_exterior_cut_proved LR r_V J_V hJV
  let C_hw : ℝ := ∫ u : ℝ, hwDensity u
  have hC_hw_nn : 0 ≤ C_hw := MeasureTheory.integral_nonneg hwDensity_nonneg
  let α : ℝ := c_p / (2 * (v_p + 1))
  have hα : 0 < α := by positivity
  let c_sf : ℝ := min (Real.pi * α) (c_p / 2)
  have hc_sf : 0 < c_sf := lt_min (mul_pos Real.pi_pos hα) (half_pos hc_p)
  let r_thr : ℕ := Nat.ceil (1 / α)
  let K_in : ℝ := (1 / 2 : ℝ) * Real.exp J_V *
    (C_hw * C_p * (1 + 4 * J_V) + 2 * J_V * (16 / Real.pi ^ 2))
  have hK_in_nn : 0 ≤ K_in := by positivity
  let C_sf : ℝ := max (2 * Real.exp (J_V / 2) * Real.exp (c_sf * (r_thr : ℝ))) (K_in + 1)
  have hC_sf : 0 < C_sf := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_sf, c_sf, hC_sf, hc_sf, ?_⟩
  intro I Λ y hy r hr V s hV hVnorm hs
  dsimp only
  let B := ball Λ y r
  have hB : B ⊆ Λ := Finset.filter_subset _ _
  have hVsubB : ball Λ y r_V ⊆ B := ball_subset_ball Λ y hr
  let D := inducedHam I Λ
  let Ve : Op d q Λ := embedOp (Finset.filter_subset _ _) V
  let Vs : Op d q Λ := ((s : ℂ)) • Ve
  let MB : Op d q B := inducedHam I B
  let VB : Op d q B := embedOp hVsubB V
  have hMB_herm : MB.IsHermitian := by
    unfold MB inducedHam
    change (∑ Z ∈ B.powerset.attach, embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1))ᴴ = _
    rw [Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl; intro Z _
    exact (embedOp_isHermitian _ (I.term_herm Z.1)).eq
  have hVB_herm : VB.IsHermitian := embedOp_isHermitian hVsubB hV
  have hVB_norm : opNorm VB ≤ J_V := le_trans (opNorm_embedOp_le hVsubB V) hVnorm
  have hVe_herm : Ve.IsHermitian := embedOp_isHermitian _ hV
  have hVe_norm : opNorm Ve ≤ J_V := le_trans (opNorm_embedOp_le _ V) hVnorm
  let OsB : Op d q B := SF.hwFactor MB VB s
  let OsBInv : Op d q B := SF.hwFactorInv MB VB s
  refine ⟨OsB, OsBInv,
    SF.hwFactor_mul_inv MB VB s hMB_herm hVB_herm hs,
    SF.hwFactor_inv_mul MB VB s hMB_herm hVB_herm hs,
    le_trans (SF.hwFactor_opNorm MB VB s hMB_herm hVB_herm hs) (Real.exp_le_exp.mpr (by linarith)),
    le_trans (SF.hwFactorInv_opNorm MB VB s hMB_herm hVB_herm hs) (Real.exp_le_exp.mpr (by linarith)),
    ?_⟩
  intro E hE K hK hDisjBE
  let M₁ : Op d q Λ := D + embedOp hE K
  have hM₁_herm : M₁.IsHermitian := by
    have hD_herm : D.IsHermitian := by
      unfold D inducedHam
      change (∑ Z ∈ Λ.powerset.attach, embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1))ᴴ = _
      rw [Matrix.conjTranspose_sum]
      apply Finset.sum_congr rfl; intro Z _
      exact (embedOp_isHermitian _ (I.term_herm Z.1)).eq
    exact hD_herm.add (embedOp_isHermitian hE hK)
  let Os : Op d q Λ := SF.hwFactor M₁ Ve s
  let OsInv : Op d q Λ := SF.hwFactorInv M₁ Ve s
  refine ⟨Os, OsInv,
    SF.hwFactor_mul_inv M₁ Ve s hM₁_herm hVe_herm hs,
    SF.hwFactor_inv_mul M₁ Ve s hM₁_herm hVe_herm hs,
    SF.hwFactor_exp M₁ Ve s hM₁_herm hVe_herm hs,
    le_trans (SF.hwFactor_opNorm M₁ Ve s hM₁_herm hVe_herm hs) (Real.exp_le_exp.mpr (by linarith)),
    le_trans (SF.hwFactorInv_opNorm M₁ Ve s hM₁_herm hVe_herm hs) (Real.exp_le_exp.mpr (by linarith)),
    ?_⟩
  -- Bound `opNorm (Os - embedOp hB OsB)`!
  by_cases hr_small : r < r_thr
  · have htriv : opNorm (Os - embedOp hB OsB) ≤ 2 * Real.exp (J_V / 2) := by
      calc opNorm (Os - embedOp hB OsB)
          ≤ opNorm Os + opNorm (embedOp hB OsB) := opNorm_sub_le _ _
        _ ≤ Real.exp (J_V / 2) + Real.exp (J_V / 2) := by
            apply add_le_add
            · exact le_trans (SF.hwFactor_opNorm M₁ Ve s hM₁_herm hVe_herm hs)
                (Real.exp_le_exp.mpr (by linarith))
            · exact le_trans (opNorm_embedOp_le hB OsB)
                (le_trans (SF.hwFactor_opNorm MB VB s hMB_herm hVB_herm hs)
                  (Real.exp_le_exp.mpr (by linarith)))
        _ = 2 * Real.exp (J_V / 2) := by ring
    have hr_le : (r : ℝ) ≤ (r_thr : ℝ) := by exact_mod_cast hr_small.le
    have hexp_ge : 1 ≤ Real.exp (c_sf * (r_thr : ℝ)) * Real.exp (-c_sf * (r : ℝ)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    have hC1 : 2 * Real.exp (J_V / 2) * Real.exp (c_sf * (r_thr : ℝ)) ≤ C_sf := le_max_left _ _
    calc opNorm (Os - embedOp hB OsB)
        ≤ 2 * Real.exp (J_V / 2) := htriv
      _ ≤ 2 * Real.exp (J_V / 2) * (Real.exp (c_sf * (r_thr : ℝ)) * Real.exp (-c_sf * (r : ℝ))) := by
          nlinarith [Real.exp_pos (J_V / 2)]
      _ = (2 * Real.exp (J_V / 2) * Real.exp (c_sf * (r_thr : ℝ))) * Real.exp (-c_sf * (r : ℝ)) := by ring
      _ ≤ C_sf * Real.exp (-c_sf * (r : ℝ)) :=
          mul_le_mul_of_nonneg_right hC1 (Real.exp_pos _).le
  · push Not at hr_small
    let T : ℝ := α * (r : ℝ)
    have hT_ge1 : 1 ≤ T := by
      have h1 : 1 / α ≤ (r_thr : ℝ) := Nat.le_ceil (1 / α)
      have h2 : (r_thr : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_small
      have h3 : 1 / α ≤ (r : ℝ) := le_trans h1 h2
      dsimp only [T]
      rw [div_le_iff₀ hα] at h3; linarith
    have hT_pos : 0 < T := by linarith
    let DB : Op d q Λ := embedOp hB MB
    have hDB_herm : DB.IsHermitian := embedOp_isHermitian hB hMB_herm
    have hOsB_emb : embedOp hB OsB = SF.hwFactor DB Ve s := by
      have hVe_eq : Ve = embedOp hB VB := embedOp_trans hVsubB hB V
      dsimp only [OsB, DB]
      rw [hVe_eq, SF.hwFactor_embedOp hB MB VB s hMB_herm hVB_herm hs]
    rw [hOsB_emb]
    let ε : ℝ := (C_hw * C_p * (1 + 4 * J_V) + 2 * J_V * (16 / Real.pi ^ 2)) *
      Real.exp (-c_sf * (r : ℝ))
    have hε_nn : 0 ≤ ε := by positivity
    have hfilt : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        opNorm (hwFilter (M₁ + (t : ℂ) • Ve) Ve - hwFilter (DB + (t : ℂ) • Ve) Ve) ≤ ε := by
      intro t ht
      have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨ht.1, ht.2⟩
      have htVe_herm : ((t : ℂ) • Ve).IsHermitian := by
        change (((t : ℝ) : ℂ) • Ve)ᴴ = _
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hVe_herm.eq]
      have hH1 : (M₁ + (t : ℂ) • Ve).IsHermitian := hM₁_herm.add htVe_herm
      have hH2 : (DB + (t : ℂ) • Ve).IsHermitian := hDB_herm.add htVe_herm
      let f₁ : ℝ → Op d q Λ := fun u =>
        (hwDensity u : ℂ) • alphaConj (M₁ + (t : ℂ) • Ve) (Complex.I * (u : ℂ)) Ve
      let f₂ : ℝ → Op d q Λ := fun u =>
        (hwDensity u : ℂ) • alphaConj (DB + (t : ℂ) • Ve) (Complex.I * (u : ℂ)) Ve
      have hf₁_int : MeasureTheory.Integrable f₁ := by
        have hdom : MeasureTheory.Integrable (fun u : ℝ => hwDensity u * J_V) :=
          hwDensity_integrable.mul_const J_V
        have hmeas : MeasureTheory.AEStronglyMeasurable f₁ MeasureTheory.volume := by
          have h1 : MeasureTheory.AEStronglyMeasurable (fun u : ℝ => (hwDensity u : ℂ))
              MeasureTheory.volume :=
            Complex.continuous_ofReal.comp_aestronglyMeasurable
              hwDensity_integrable.aestronglyMeasurable
          exact h1.smul (continuous_alphaConj_imag _ _).aestronglyMeasurable
        refine hdom.mono' hmeas (Filter.Eventually.of_forall fun u => ?_)
        dsimp only [f₁]
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hwDensity_nonneg u)]
        have hnorm : ‖alphaConj (M₁ + (t : ℂ) • Ve) (Complex.I * (u : ℂ)) Ve‖ ≤ J_V :=
          le_trans (opNorm_alphaConj_imag_le hH1 u Ve) hVe_norm
        exact mul_le_mul_of_nonneg_left hnorm (hwDensity_nonneg u)
      have hf₂_int : MeasureTheory.Integrable f₂ := by
        have hdom : MeasureTheory.Integrable (fun u : ℝ => hwDensity u * J_V) :=
          hwDensity_integrable.mul_const J_V
        have hmeas : MeasureTheory.AEStronglyMeasurable f₂ MeasureTheory.volume := by
          have h1 : MeasureTheory.AEStronglyMeasurable (fun u : ℝ => (hwDensity u : ℂ))
              MeasureTheory.volume :=
            Complex.continuous_ofReal.comp_aestronglyMeasurable
              hwDensity_integrable.aestronglyMeasurable
          exact h1.smul (continuous_alphaConj_imag _ _).aestronglyMeasurable
        refine hdom.mono' hmeas (Filter.Eventually.of_forall fun u => ?_)
        dsimp only [f₂]
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hwDensity_nonneg u)]
        have hnorm : ‖alphaConj (DB + (t : ℂ) • Ve) (Complex.I * (u : ℂ)) Ve‖ ≤ J_V :=
          le_trans (opNorm_alphaConj_imag_le hH2 u Ve) hVe_norm
        exact mul_le_mul_of_nonneg_left hnorm (hwDensity_nonneg u)
      have hdiff_int : hwFilter (M₁ + (t : ℂ) • Ve) Ve - hwFilter (DB + (t : ℂ) • Ve) Ve =
          ∫ u : ℝ, (f₁ u - f₂ u) := (MeasureTheory.integral_sub hf₁_int hf₂_int).symm
      have hnorm_le : opNorm (hwFilter (M₁ + (t : ℂ) • Ve) Ve - hwFilter (DB + (t : ℂ) • Ve) Ve) ≤
          ∫ u : ℝ, ‖f₁ u - f₂ u‖ := by
        rw [hdiff_int]; exact MeasureTheory.norm_integral_le_integral_norm _
      have hS_meas : MeasurableSet {u : ℝ | |u| ≤ T} :=
        isClosed_le continuous_abs continuous_const |>.measurableSet
      have hsplit_int : ∫ u : ℝ, ‖f₁ u - f₂ u‖ =
          (∫ u in {u : ℝ | |u| ≤ T}, ‖f₁ u - f₂ u‖) +
          (∫ u in {u : ℝ | |u| ≤ T}ᶜ, ‖f₁ u - f₂ u‖) :=
        (MeasureTheory.integral_add_compl hS_meas (hf₁_int.sub hf₂_int).norm).symm
      -- Bound inner integral `|u| ≤ T`:
      have hT_exp : T * (1 + 2 * J_V * T) ≤ (1 + 4 * J_V) * Real.exp T := by
        have h1 : T ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
        have h2 : T ^ 2 ≤ 2 * Real.exp T := by
          have := Real.pow_div_factorial_le_exp T hT_pos.le 2
          norm_num [Nat.factorial] at this; linarith
        nlinarith [Real.exp_pos T]
      have hinner_pt : ∀ u ∈ {u : ℝ | |u| ≤ T},
          ‖f₁ u - f₂ u‖ ≤ hwDensity u * (C_p * (1 + 4 * J_V) * Real.exp (-c_sf * (r : ℝ))) := by
        intro u hu
        have huT : |u| ≤ T := hu
        dsimp only [f₁, f₂]
        rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hwDensity_nonneg u)]
        apply mul_le_mul_of_nonneg_left _ (hwDensity_nonneg u)
        have hp := hpert I Λ E hE y hy r hr K V t u hK hV hVnorm ht_abs hDisjBE
        have hpoly_u : |u| * (1 + 2 * J_V * |u|) ≤ T * (1 + 2 * J_V * T) :=
          mul_le_mul huT (by nlinarith [abs_nonneg u]) (by positivity) hT_pos.le
        have hexp_u : Real.exp (v_p * |u| - c_p * (r : ℝ)) ≤
            Real.exp (v_p * T - c_p * (r : ℝ)) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have hcombine : Real.exp T * Real.exp (v_p * T - c_p * (r : ℝ)) ≤
            Real.exp (-c_sf * (r : ℝ)) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hcsf_le : c_sf ≤ c_p / 2 := min_le_right _ _
          have hT_eq : (v_p + 1) * T = (c_p / 2) * (r : ℝ) := by
            dsimp only [T, α]; field_simp
          nlinarith [Nat.cast_nonneg (α := ℝ) r]
        calc opNorm (alphaConj (M₁ + (t : ℂ) • Ve) (Complex.I * (u : ℂ)) Ve -
              alphaConj (DB + (t : ℂ) • Ve) (Complex.I * (u : ℂ)) Ve)
            ≤ C_p * |u| * (1 + 2 * J_V * |u|) * Real.exp (v_p * |u| - c_p * (r : ℝ)) := hp
          _ = C_p * (|u| * (1 + 2 * J_V * |u|)) * Real.exp (v_p * |u| - c_p * (r : ℝ)) := by ring
          _ ≤ C_p * ((1 + 4 * J_V) * Real.exp T) * Real.exp (v_p * T - c_p * (r : ℝ)) := by
              apply mul_le_mul _ hexp_u (Real.exp_pos _).le (by positivity)
              exact mul_le_mul_of_nonneg_left (le_trans hpoly_u hT_exp) hC_p.le
          _ = C_p * (1 + 4 * J_V) * (Real.exp T * Real.exp (v_p * T - c_p * (r : ℝ))) := by ring
          _ ≤ C_p * (1 + 4 * J_V) * Real.exp (-c_sf * (r : ℝ)) :=
              mul_le_mul_of_nonneg_left hcombine (by positivity)
      have hinner_int : ∫ u in {u : ℝ | |u| ≤ T}, ‖f₁ u - f₂ u‖ ≤
          C_hw * C_p * (1 + 4 * J_V) * Real.exp (-c_sf * (r : ℝ)) := by
        have h1 : ∫ u in {u : ℝ | |u| ≤ T}, ‖f₁ u - f₂ u‖ ≤
            ∫ u in {u : ℝ | |u| ≤ T},
              hwDensity u * (C_p * (1 + 4 * J_V) * Real.exp (-c_sf * (r : ℝ))) :=
          MeasureTheory.setIntegral_mono_on (hf₁_int.sub hf₂_int).norm.integrableOn
            (hwDensity_integrable.mul_const _).integrableOn hS_meas hinner_pt
        rw [MeasureTheory.integral_mul_const] at h1
        have h2 : ∫ u in {u : ℝ | |u| ≤ T}, hwDensity u ≤ C_hw :=
          MeasureTheory.setIntegral_le_integral hwDensity_integrable
            (Filter.Eventually.of_forall hwDensity_nonneg)
        calc ∫ u in {u : ℝ | |u| ≤ T}, ‖f₁ u - f₂ u‖
            ≤ (∫ u in {u : ℝ | |u| ≤ T}, hwDensity u) *
                (C_p * (1 + 4 * J_V) * Real.exp (-c_sf * (r : ℝ))) := h1
          _ ≤ C_hw * (C_p * (1 + 4 * J_V) * Real.exp (-c_sf * (r : ℝ))) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = C_hw * C_p * (1 + 4 * J_V) * Real.exp (-c_sf * (r : ℝ)) := by ring
      -- Bound outer integral `|u| > T`:
      have houter_pt : ∀ u ∈ {u : ℝ | |u| ≤ T}ᶜ, ‖f₁ u - f₂ u‖ ≤ hwDensity u * (2 * J_V) := by
        intro u _
        dsimp only [f₁, f₂]
        rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hwDensity_nonneg u)]
        apply mul_le_mul_of_nonneg_left _ (hwDensity_nonneg u)
        calc opNorm (alphaConj (M₁ + (t : ℂ) • Ve) (Complex.I * (u : ℂ)) Ve -
              alphaConj (DB + (t : ℂ) • Ve) (Complex.I * (u : ℂ)) Ve)
            ≤ opNorm (alphaConj (M₁ + (t : ℂ) • Ve) (Complex.I * (u : ℂ)) Ve) +
              opNorm (alphaConj (DB + (t : ℂ) • Ve) (Complex.I * (u : ℂ)) Ve) := opNorm_sub_le _ _
          _ ≤ J_V + J_V := add_le_add
              (le_trans (opNorm_alphaConj_imag_le hH1 u Ve) hVe_norm)
              (le_trans (opNorm_alphaConj_imag_le hH2 u Ve) hVe_norm)
          _ = 2 * J_V := by ring
      have houter_int : ∫ u in {u : ℝ | |u| ≤ T}ᶜ, ‖f₁ u - f₂ u‖ ≤
          2 * J_V * (16 / Real.pi ^ 2) * Real.exp (-c_sf * (r : ℝ)) := by
        have h1 : ∫ u in {u : ℝ | |u| ≤ T}ᶜ, ‖f₁ u - f₂ u‖ ≤
            ∫ u in {u : ℝ | |u| ≤ T}ᶜ, hwDensity u * (2 * J_V) :=
          MeasureTheory.setIntegral_mono_on (hf₁_int.sub hf₂_int).norm.integrableOn
            (hwDensity_integrable.mul_const _).integrableOn hS_meas.compl houter_pt
        rw [MeasureTheory.integral_mul_const] at h1
        have h2 := hwDensity_tail_integral_le hT_ge1
        have hexp_T : Real.exp (-Real.pi * T) ≤ Real.exp (-c_sf * (r : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hcsf_le : c_sf ≤ Real.pi * α := min_le_left _ _
          dsimp only [T]; nlinarith [Nat.cast_nonneg (α := ℝ) r]
        calc ∫ u in {u : ℝ | |u| ≤ T}ᶜ, ‖f₁ u - f₂ u‖
            ≤ (∫ u in {u : ℝ | |u| ≤ T}ᶜ, hwDensity u) * (2 * J_V) := h1
          _ ≤ ((16 / Real.pi ^ 2) * Real.exp (-Real.pi * T)) * (2 * J_V) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ ≤ ((16 / Real.pi ^ 2) * Real.exp (-c_sf * (r : ℝ))) * (2 * J_V) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_T (by positivity)) (by positivity)
          _ = 2 * J_V * (16 / Real.pi ^ 2) * Real.exp (-c_sf * (r : ℝ)) := by ring
      calc opNorm (hwFilter (M₁ + (t : ℂ) • Ve) Ve - hwFilter (DB + (t : ℂ) • Ve) Ve)
          ≤ (∫ u in {u : ℝ | |u| ≤ T}, ‖f₁ u - f₂ u‖) +
            (∫ u in {u : ℝ | |u| ≤ T}ᶜ, ‖f₁ u - f₂ u‖) := by rw [← hsplit_int]; exact hnorm_le
        _ ≤ C_hw * C_p * (1 + 4 * J_V) * Real.exp (-c_sf * (r : ℝ)) +
            2 * J_V * (16 / Real.pi ^ 2) * Real.exp (-c_sf * (r : ℝ)) :=
            add_le_add hinner_int houter_int
        _ = ε := by dsimp only [ε]; ring
    have hduhamel := SF.hwFactor_duhamel_compare M₁ DB Ve ε hM₁_herm hDB_herm hVe_herm hε_nn hfilt s hs
    have hC2 : K_in ≤ C_sf := le_trans (by linarith) (le_max_right _ _)
    calc opNorm (SF.hwFactor M₁ Ve s - SF.hwFactor DB Ve s)
        ≤ (1 / 2 : ℝ) * Real.exp (opNorm Ve) * ε := hduhamel
      _ ≤ (1 / 2 : ℝ) * Real.exp J_V * ε :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hVe_norm) (by norm_num)) hε_nn
      _ = K_in * Real.exp (-c_sf * (r : ℝ)) := by dsimp only [K_in, ε]; ring
      _ ≤ C_sf * Real.exp (-c_sf * (r : ℝ)) :=
          mul_le_mul_of_nonneg_right hC2 (Real.exp_pos _).le

end SpectralFlowLocality

end QuantumThermalization
