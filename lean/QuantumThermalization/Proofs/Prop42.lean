-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Defs.ExternalInputs
import QuantumThermalization.Proofs.LatticeCore
import QuantumThermalization.Proofs.SpinAlgebraProps
import QuantumThermalization.Proofs.GibbsBounds
import QuantumThermalization.Proofs.MatrixTraceProps
import QuantumThermalization.Proofs.SitewiseWiring
import QuantumThermalization.Proofs.PauliTwirl
import QuantumThermalization.Proofs.SuperOpNorms
import QuantumThermalization.Proofs.SuperTwirl
import QuantumThermalization.Proofs.ExteriorCut
import QuantumThermalization.Proofs.CKGIntegralRep
import QuantumThermalization.Proofs.EntropyTreeCore
import QuantumThermalization.Proofs.Lemma12
import QuantumThermalization.Proofs.SemigroupDuhamel
import QuantumThermalization.Proofs.Prop63
import QuantumThermalization.Proofs.Theorem33

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Proposition 4.2 (Excitation comparison and CDL Condition 6.3)

Proves both parts of Proposition 4.2 across all `m ≥ 1` independent tensor copies
(including arbitrary entangled complex inputs `Y : TensorOp m d q Λ`):
1. Single-copy Hermitian excitation comparison via `EntropyTreeCore.two_scale_excitation_comparison`
   on `transportedExcitationSpace hD hT` (probe from `hLem41`; tail from Lemma 1.2(a) +
   `IsFirstTransport` + dyadic ball-excitation telescoping).
2. Extension from Hermitian `Y` to all complex `Y : Op d q Λ` via `Y = A + i B` and the exact
   symmetry `ckgDirichletSite D hx Yᴴ = ckgDirichletSite D hx Y` (`z ↦ -1 - z`).
3. Tensor-copy lift to all `m ≥ 1` independent copies via exact copy-slicing
   `tensorDirichlet D Y = ∑_c ∑_{g₁, g₂} ckgDirichlet D (copySlice c Y g₁ g₂)`.
4. Part (2) (measure-integrated CDL Condition 6.3 on `m ≥ 1` copies) for `p₀ = d + 2`
   via dyadic ball-excitation telescoping, `IsFirstTransport` (from Theorem 3.3), copy-slicing,
   and finite measurable partitioning of `ι` over `(c, x) ∈ Fin m × Λ`.
-/

@[expose] public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### Section 1: Elementary scalar decay and CKG Dirichlet form properties -/

section ScalarAndDirichlet

/-- Uniform polynomial-vs-stretched-exponential absorption:
`u^m * exp(-α * u^θ) ≤ max 1 (N! / α^N)` for all `u ≥ 0`, `α > 0`, `θ > 0`, `m : ℕ`. -/
private lemma pow_mul_exp_neg_rpow_le (m : ℕ) {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 ≤ u → u ^ m * Real.exp (-α * u ^ θ) ≤ C := by
  let N : ℕ := Nat.ceil ((m : ℝ) / θ)
  let C : ℝ := max 1 ((Nat.factorial N : ℝ) / α ^ N)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC, fun u hu => ?_⟩
  by_cases hu1 : u ≤ 1
  · have hpow : u ^ m ≤ 1 := pow_le_one₀ hu hu1
    have hexp : Real.exp (-α * u ^ θ) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have h1 : 0 ≤ u ^ θ := Real.rpow_nonneg hu θ
      nlinarith
    calc u ^ m * Real.exp (-α * u ^ θ)
        ≤ 1 * 1 := mul_le_mul hpow hexp (Real.exp_pos _).le zero_le_one
      _ = 1 := mul_one 1
      _ ≤ C := le_max_left _ _
  · push Not at hu1
    have hNθ : (m : ℝ) ≤ (N : ℝ) * θ := by
      have h1 : (m : ℝ) / θ ≤ (N : ℝ) := Nat.le_ceil _
      exact (div_le_iff₀ hθ).mp h1
    have hpow : u ^ m ≤ (u ^ θ) ^ N := by
      rw [← Real.rpow_natCast u m, ← Real.rpow_natCast (u ^ θ) N, ← Real.rpow_mul hu]
      apply Real.rpow_le_rpow_of_exponent_le hu1.le
      linarith
    have hfact := Real.pow_div_factorial_le_exp (α * u ^ θ) (by positivity) N
    rw [mul_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial N : ℝ))] at hfact
    have hexp_inv : (u ^ θ) ^ N * Real.exp (-α * u ^ θ) ≤ (Nat.factorial N : ℝ) / α ^ N := by
      rw [show -α * u ^ θ = -(α * u ^ θ) by ring, Real.exp_neg]
      rw [le_div_iff₀ (pow_pos hα N)]
      have h1 : (u ^ θ) ^ N * (Real.exp (α * u ^ θ))⁻¹ * α ^ N =
          (α ^ N * (u ^ θ) ^ N) * (Real.exp (α * u ^ θ))⁻¹ := by ring
      rw [h1, mul_inv_le_iff₀ (Real.exp_pos _), mul_comm (Nat.factorial N : ℝ)]
      exact hfact
    calc u ^ m * Real.exp (-α * u ^ θ)
        ≤ (u ^ θ) ^ N * Real.exp (-α * u ^ θ) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ ≤ (Nat.factorial N : ℝ) / α ^ N := hexp_inv
      _ ≤ C := le_max_right _ _

/-- For `0 < θ ≤ 1` and `u ≥ 0`, `u ^ θ ≤ u + 1`. -/
private lemma rpow_le_add_one {θ u : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hu : 0 ≤ u) :
    u ^ θ ≤ u + 1 := by
  by_cases hu1 : u ≤ 1
  · have h1 : u ^ θ ≤ 1 ^ θ := Real.rpow_le_rpow hu hu1 hθ0.le
    rw [Real.one_rpow] at h1
    linarith
  · push Not at hu1
    have h1 : u ^ θ ≤ u ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1.le hθ1
    rw [Real.rpow_one] at h1
    linarith

/-- Subadditivity `(1 + r) ^ θ ≤ r ^ θ + 1` for `r : ℕ`, `0 < θ ≤ 1`. -/
private lemma nat_add_one_rpow_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (r : ℕ) :
    (1 + (r : ℝ)) ^ θ ≤ (r : ℝ) ^ θ + 1 := by
  by_cases hr0 : r = 0
  · subst hr0; simp [Real.zero_rpow hθ0.ne']
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have hrpos : (0 : ℝ) < (r : ℝ) := by linarith
    have hdiv : (1 + (r : ℝ)) ^ θ = (r : ℝ) ^ θ * (1 + ((r : ℝ))⁻¹) ^ θ := by
      rw [← Real.mul_rpow hrpos.le (by positivity)]
      congr 1; field_simp [hrpos.ne']; ring
    have hinv : (1 + ((r : ℝ))⁻¹) ^ θ ≤ 1 + ((r : ℝ))⁻¹ := by
      have hle1 : (1 + ((r : ℝ))⁻¹) ^ θ ≤ (1 + ((r : ℝ))⁻¹) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [inv_pos.mpr hrpos]) hθ1
      rwa [Real.rpow_one] at hle1
    have hrp_div : (r : ℝ) ^ θ * ((r : ℝ))⁻¹ ≤ 1 := by
      have hle : (r : ℝ) ^ θ ≤ (r : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hge1 hθ1
      rw [Real.rpow_one] at hle
      rw [mul_inv_le_iff₀ hrpos]; linarith
    rw [hdiv]
    calc (r : ℝ) ^ θ * (1 + ((r : ℝ))⁻¹) ^ θ
        ≤ (r : ℝ) ^ θ * (1 + ((r : ℝ))⁻¹) :=
          mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hrpos.le _)
      _ = (r : ℝ) ^ θ + (r : ℝ) ^ θ * ((r : ℝ))⁻¹ := by ring
      _ ≤ (r : ℝ) ^ θ + 1 := by linarith

private lemma ckgMuDensity_pos (p : ℝ × ℝ) : 0 < ckgMuDensity p := by
  unfold ckgMuDensity ckgGamma
  exact mul_pos (Real.exp_pos _) (inv_pos.mpr (Real.cosh_pos _))

/-- Continuity of `p ↦ ckgMuDensity p * (hsNorm (ckgB D hx u p.1 p.2 Y))^2` for Hermitian `D`. -/
private lemma continuous_ckgB_integrand {d q : ℕ} {Λ : Finset (Site d)}
    {D : Op d q Λ} (hD : D.IsHermitian) {x : Site d} (hx : x ∈ Λ)
    (u : Fin (4 ^ q)) (Y : Op d q Λ) :
    Continuous (fun p : ℝ × ℝ => ckgMuDensity p * (hsNorm (ckgB D hx u p.1 p.2 Y)) ^ 2) := by
  have hmu : Continuous ckgMuDensity := by
    unfold ckgMuDensity ckgGamma
    exact (Real.continuous_exp.comp (by fun_prop)).mul
      (Continuous.inv₀ (by fun_prop) (fun _ => (Real.cosh_pos _).ne'))
  have hmatExp_c : ∀ (f : ℝ × ℝ → ℂ), Continuous f →
      Continuous (fun p : ℝ × ℝ => matExp (f p • D)) := by
    intro f hf
    have heq : (fun p : ℝ × ℝ => matExp (f p • D)) =
        fun p : ℝ × ℝ => (hD.eigenvectorUnitary : Op d q Λ) *
          Matrix.diagonal (fun i => Complex.exp (f p * (hD.eigenvalues i : ℂ))) *
          (hD.eigenvectorUnitary : Op d q Λ)ᴴ := by
      funext p; exact matExp_smul_eq_fromEig hD (f p)
    rw [heq]
    have hdiag : Continuous (fun p : ℝ × ℝ =>
        Matrix.diagonal (fun i : Config d q Λ => Complex.exp (f p * (hD.eigenvalues i : ℂ)))) := by
      refine continuous_matrix fun i j => ?_
      by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq]; exact Complex.continuous_exp.comp (hf.mul continuous_const)
      · simp only [Matrix.diagonal_apply_ne _ hij]; exact continuous_const
    exact (continuous_const.mul hdiag).mul continuous_const
  have hJ : Continuous (fun p : ℝ × ℝ => adFunc D (fun k => ckgFilter ckgFilterConst k p.2) (onSitePauli hx u)) := by
    unfold adFunc; simp only [hD, ↓reduceDIte]
    have hM : Continuous (fun p : ℝ × ℝ => Matrix.of fun i j : Config d q Λ =>
        (ckgFilter ckgFilterConst (hD.eigenvalues i - hD.eigenvalues j) p.2 : ℂ) *
        ((hD.eigenvectorUnitary : Op d q Λ)ᴴ * onSitePauli hx u * (hD.eigenvectorUnitary : Op d q Λ)) i j) := by
      refine continuous_matrix fun i j => ?_
      unfold ckgFilter; fun_prop
    exact (continuous_const.mul hM).mul continuous_const
  have hL : Continuous (fun p : ℝ × ℝ =>
      alphaConj D (Complex.I * (p.1 : ℂ)) (adFunc D (fun k => ckgFilter ckgFilterConst k p.2) (onSitePauli hx u))) := by
    unfold alphaConj
    exact ((hmatExp_c _ (by fun_prop)).mul hJ).mul (hmatExp_c _ (by fun_prop))
  have hR : Continuous (fun p : ℝ × ℝ =>
      alphaConj D (Complex.I * (p.1 : ℂ) + (1 / 2 : ℂ))
        (adFunc D (fun k => ckgFilter ckgFilterConst k p.2) (onSitePauli hx u))) := by
    unfold alphaConj
    exact ((hmatExp_c _ (by fun_prop)).mul hJ).mul (hmatExp_c _ (by fun_prop))
  have hB : Continuous (fun p : ℝ × ℝ => ckgB D hx u p.1 p.2 Y) := by
    change Continuous (fun p : ℝ × ℝ =>
      alphaConj D (Complex.I * (p.1 : ℂ)) (adFunc D (fun k => ckgFilter ckgFilterConst k p.2) (onSitePauli hx u)) * Y -
      Y * alphaConj D (Complex.I * (p.1 : ℂ) + (1 / 2 : ℂ))
        (adFunc D (fun k => ckgFilter ckgFilterConst k p.2) (onSitePauli hx u)))
    exact (hL.mul continuous_const).sub (continuous_const.mul hR)
  have hhs_sq : Continuous (fun M : Op d q Λ => (hsNorm M) ^ 2) := by
    have heq : (fun M : Op d q Λ => (hsNorm M) ^ 2) =
        fun M : Op d q Λ => ∑ i : Config d q Λ, ∑ j : Config d q Λ, ‖M i j‖ ^ 2 := by
      funext M; exact hsNorm_sq_eq_sum_mat M
    rw [heq]
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact ((continuous_apply_apply i j).norm).pow 2
  exact hmu.mul (hhs_sq.comp hB)

/-- Integrability of the sitewise CKG Dirichlet integrand for any `Y` when the `superOpHSNorm`
integrand is integrable. -/
private lemma integrable_ckgB_of_superOp {d q : ℕ} {Λ : Finset (Site d)}
    {D : Op d q Λ} (hD : D.IsHermitian) {x : Site d} (hx : x ∈ Λ)
    (u : Fin (4 ^ q)) (Y : Op d q Λ)
    (hint : MeasureTheory.Integrable (fun p : ℝ × ℝ =>
      ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2)) ^ 2)) :
    MeasureTheory.Integrable (fun p : ℝ × ℝ =>
      ckgMuDensity p * (hsNorm (ckgB D hx u p.1 p.2 Y)) ^ 2) := by
  refine (hint.mul_const ((hsNorm Y) ^ 2)).mono'
    (continuous_ckgB_integrand hD hx u Y).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_)
  have hnn : 0 ≤ ckgMuDensity p * (hsNorm (ckgB D hx u p.1 p.2 Y)) ^ 2 :=
    mul_nonneg (ckgMuDensity_pos p).le (sq_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hle : (hsNorm (ckgB D hx u p.1 p.2 Y)) ^ 2 ≤
      (superOpHSNorm (ckgBLin D hx u p.1 p.2)) ^ 2 * (hsNorm Y) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (hsNorm_nonneg_mat _) (hsNorm_apply_le _ Y) 2
  calc ckgMuDensity p * (hsNorm (ckgB D hx u p.1 p.2 Y)) ^ 2
      ≤ ckgMuDensity p * ((superOpHSNorm (ckgBLin D hx u p.1 p.2)) ^ 2 * (hsNorm Y) ^ 2) :=
        mul_le_mul_of_nonneg_left hle (ckgMuDensity_pos p).le
    _ = ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2)) ^ 2 * (hsNorm Y) ^ 2 := by ring

private lemma ckgDirichletSite_nonneg {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ)
    {x : Site d} (hx : x ∈ Λ) (Y : Op d q Λ) :
    0 ≤ ckgDirichletSite D hx Y := by
  unfold ckgDirichletSite
  refine Finset.sum_nonneg fun u _ => MeasureTheory.integral_nonneg fun p =>
    mul_nonneg (ckgMuDensity_pos p).le (sq_nonneg _)

private lemma ckgDirichlet_nonneg {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ)
    (Y : Op d q Λ) : 0 ≤ ckgDirichlet D Y :=
  Finset.sum_nonneg fun x _ => ckgDirichletSite_nonneg D x.2 Y

private lemma ckgDirichletSite_smul {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ)
    {x : Site d} (hx : x ∈ Λ) (a : ℂ) (Y : Op d q Λ) :
    ckgDirichletSite D hx (a • Y) = ‖a‖ ^ 2 * ckgDirichletSite D hx Y := by
  unfold ckgDirichletSite ckgB
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← MeasureTheory.integral_const_mul]
  congr 1; funext p
  rw [map_smul, hsNorm_smul, mul_pow]
  ring

private lemma ckgDirichletOn_smul {d q : ℕ} {Λ B : Finset (Site d)} (hB : B ⊆ Λ)
    (D : Op d q Λ) (a : ℂ) (Y : Op d q Λ) :
    ckgDirichletOn hB D (a • Y) = ‖a‖ ^ 2 * ckgDirichletOn hB D Y := by
  unfold ckgDirichletOn
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => ckgDirichletSite_smul D (hB x.2) a Y

/-- Pointwise Hermitian-conjugation symmetry of the CKG annihilator integrand under `z ↦ -1 - z`. -/
private lemma ckgB_conjTranspose_pointwise {d q : ℕ} {Λ : Finset (Site d)}
    {D : Op d q Λ} (hD : D.IsHermitian) {x : Site d} (hx : x ∈ Λ)
    (u : Fin (4 ^ q)) (v z : ℝ) (Y : Op d q Λ) :
    ckgMuDensity (v, z) * (hsNorm (ckgB D hx u v z Yᴴ)) ^ 2 =
      ckgMuDensity (v, -1 - z) * (hsNorm (ckgB D hx u v (-1 - z) Y)) ^ 2 := by
  let U : Op d q Λ := onSitePauli hx u
  have hU : U.IsHermitian := onSitePauli_isHermitian hx u
  let Jz := adFunc D (fun k => ckgFilter ckgFilterConst k z) U
  let L := alphaConj D (Complex.I * (v : ℂ)) Jz
  let R := alphaConj D (Complex.I * (v : ℂ) + (1 / 2 : ℂ)) Jz
  let Jz' := adFunc D (fun k => ckgFilter ckgFilterConst k (-1 - z)) U
  let L' := alphaConj D (Complex.I * (v : ℂ)) Jz'
  let R' := alphaConj D (Complex.I * (v : ℂ) + (1 / 2 : ℂ)) Jz'
  have htoEig_H : ∀ M : Op d q Λ, toEig hD Mᴴ = (toEig hD M)ᴴ := fun M => by
    unfold toEig
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hU_eig : ∀ i j : Config d q Λ, (starRingEnd ℂ) (toEig hD U j i) = toEig hD U i j := fun i j => by
    have h1 : (toEig hD U)ᴴ = toEig hD U := by rw [← htoEig_H, hU.eq]
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using congrFun (congrFun h1 i) j
  have htoEig_J : ∀ w : ℝ, toEig hD (adFunc D (fun k => ckgFilter ckgFilterConst k w) U) =
      Matrix.of fun i j =>
        (ckgFilter ckgFilterConst (hD.eigenvalues i - hD.eigenvalues j) w : ℂ) *
          toEig hD U i j := fun w => by
    unfold adFunc
    simp only [hD, ↓reduceDIte]
    exact toEig_fromEig hD _
  have htoEig_alpha : ∀ (w : ℂ) (M : Op d q Λ),
      toEig hD (alphaConj D w M) =
        Matrix.of fun i j =>
          Complex.exp (w * ((hD.eigenvalues i - hD.eigenvalues j : ℝ) : ℂ)) * toEig hD M i j := by
    intro w M
    rw [alphaConj_eq_alphaOp hD w M]
    unfold alphaOp
    exact toEig_fromEig hD _
  have hfilter_shift : ∀ k : ℝ,
      ckgFilter ckgFilterConst (-k) z =
        Real.exp (k / 2) * Real.exp ((2 * z + 1) / 4) * ckgFilter ckgFilterConst k (-1 - z) := by
    intro k
    unfold ckgFilter
    have hrearr :
        Real.exp (k / 2) * Real.exp ((2 * z + 1) / 4) *
          (ckgFilterConst * Real.exp (-((-1 - z) - k) ^ 2 / 4)) =
        ckgFilterConst * (Real.exp (k / 2) * Real.exp ((2 * z + 1) / 4) *
          Real.exp (-((-1 - z) - k) ^ 2 / 4)) := by ring
    rw [hrearr, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  have hLH : Lᴴ = (Real.exp ((2 * z + 1) / 4) : ℂ) • R' := by
    rw [← fromEig_toEig hD Lᴴ, ← fromEig_toEig hD ((Real.exp ((2 * z + 1) / 4) : ℂ) • R')]
    congr 1
    rw [htoEig_H, show toEig hD ((Real.exp ((2 * z + 1) / 4) : ℂ) • R') =
        (Real.exp ((2 * z + 1) / 4) : ℂ) • toEig hD R' by simp [toEig]]
    ext i j
    simp only [L, R', Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
      htoEig_alpha, htoEig_J, Jz, Jz', Matrix.of_apply, star_mul', Complex.star_def,
      ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [hU_eig i j]
    have hk : hD.eigenvalues j - hD.eigenvalues i = -(hD.eigenvalues i - hD.eigenvalues j) := by ring
    rw [hk, hfilter_shift (hD.eigenvalues i - hD.eigenvalues j)]
    push_cast
    have hexp_eq :
        Complex.exp (-Complex.I * (v : ℂ) * (-((hD.eigenvalues i : ℂ) - (hD.eigenvalues j : ℂ)))) *
          Complex.exp (((hD.eigenvalues i : ℂ) - (hD.eigenvalues j : ℂ)) / 2) =
        Complex.exp ((Complex.I * (v : ℂ) + 1 / 2) * ((hD.eigenvalues i : ℂ) - (hD.eigenvalues j : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc Complex.exp (-Complex.I * (v : ℂ) * (-((hD.eigenvalues i : ℂ) - (hD.eigenvalues j : ℂ)))) *
            (Complex.exp (((hD.eigenvalues i : ℂ) - (hD.eigenvalues j : ℂ)) / 2) *
              Complex.exp ((2 * (z : ℂ) + 1) / 4) *
              (ckgFilter ckgFilterConst (hD.eigenvalues i - hD.eigenvalues j) (-1 - z) : ℂ) *
              toEig hD U i j)
        = Complex.exp ((2 * (z : ℂ) + 1) / 4) *
            ((Complex.exp (-Complex.I * (v : ℂ) * (-((hD.eigenvalues i : ℂ) - (hD.eigenvalues j : ℂ)))) *
              Complex.exp (((hD.eigenvalues i : ℂ) - (hD.eigenvalues j : ℂ)) / 2)) *
              ((ckgFilter ckgFilterConst (hD.eigenvalues i - hD.eigenvalues j) (-1 - z) : ℂ) *
                toEig hD U i j)) := by ring
      _ = _ := by rw [hexp_eq]
  have hRH : Rᴴ = (Real.exp ((2 * z + 1) / 4) : ℂ) • L' := by
    rw [← fromEig_toEig hD Rᴴ, ← fromEig_toEig hD ((Real.exp ((2 * z + 1) / 4) : ℂ) • L')]
    congr 1
    rw [htoEig_H, show toEig hD ((Real.exp ((2 * z + 1) / 4) : ℂ) • L') =
        (Real.exp ((2 * z + 1) / 4) : ℂ) • toEig hD L' by simp [toEig]]
    ext i j
    simp only [R, L', Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
      htoEig_alpha, htoEig_J, Jz, Jz', Matrix.of_apply, star_mul', Complex.star_def,
      ← Complex.exp_conj, map_mul, map_add, map_div₀, map_one, Complex.conj_I, Complex.conj_ofReal]
    rw [hU_eig i j]
    have hk : hD.eigenvalues j - hD.eigenvalues i = -(hD.eigenvalues i - hD.eigenvalues j) := by ring
    rw [hk, hfilter_shift (hD.eigenvalues i - hD.eigenvalues j)]
    have hconj2 : (starRingEnd ℂ) (2 : ℂ) = (2 : ℂ) := map_ofNat (starRingEnd ℂ) 2
    rw [hconj2]
    push_cast
    have hexp_eq :
        Complex.exp ((-Complex.I * (v : ℂ) + 1 / 2) * (-((hD.eigenvalues i : ℂ) - (hD.eigenvalues j : ℂ)))) *
          Complex.exp (((hD.eigenvalues i : ℂ) - (hD.eigenvalues j : ℂ)) / 2) =
        Complex.exp (Complex.I * (v : ℂ) * ((hD.eigenvalues i : ℂ) - (hD.eigenvalues j : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc Complex.exp ((-Complex.I * (v : ℂ) + 1 / 2) * (-((hD.eigenvalues i : ℂ) - (hD.eigenvalues j : ℂ)))) *
            (Complex.exp (((hD.eigenvalues i : ℂ) - (hD.eigenvalues j : ℂ)) / 2) *
              Complex.exp ((2 * (z : ℂ) + 1) / 4) *
              (ckgFilter ckgFilterConst (hD.eigenvalues i - hD.eigenvalues j) (-1 - z) : ℂ) *
              toEig hD U i j)
        = Complex.exp ((2 * (z : ℂ) + 1) / 4) *
            ((Complex.exp ((-Complex.I * (v : ℂ) + 1 / 2) * (-((hD.eigenvalues i : ℂ) - (hD.eigenvalues j : ℂ)))) *
              Complex.exp (((hD.eigenvalues i : ℂ) - (hD.eigenvalues j : ℂ)) / 2)) *
              ((ckgFilter ckgFilterConst (hD.eigenvalues i - hD.eigenvalues j) (-1 - z) : ℂ) *
                toEig hD U i j)) := by ring
      _ = _ := by rw [hexp_eq]
  have hB_conj : (ckgB D hx u v z Yᴴ)ᴴ =
      (-(Real.exp ((2 * z + 1) / 4) : ℂ)) • ckgB D hx u v (-1 - z) Y := by
    change (L * Yᴴ - Yᴴ * R)ᴴ = (-(Real.exp ((2 * z + 1) / 4) : ℂ)) • (L' * Y - Y * R')
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hLH, hRH, Matrix.mul_smul, Matrix.smul_mul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hnorm_eq : (hsNorm (ckgB D hx u v z Yᴴ)) ^ 2 =
      Real.exp ((2 * z + 1) / 2) * (hsNorm (ckgB D hx u v (-1 - z) Y)) ^ 2 := by
    rw [← hsNorm_conjTranspose (ckgB D hx u v z Yᴴ), hB_conj, hsNorm_smul, mul_pow,
      norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      ← Real.exp_nat_mul]
    congr 2; ring
  rw [hnorm_eq]
  unfold ckgMuDensity ckgGamma
  have hgamma : Real.exp (-(z + 1) ^ 2 / 2) * Real.exp ((2 * z + 1) / 2) =
      Real.exp (-((-1 - z) + 1) ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-(z + 1) ^ 2 / 2) * (Real.cosh (2 * Real.pi * v))⁻¹ *
          (Real.exp ((2 * z + 1) / 2) * (hsNorm (ckgB D hx u v (-1 - z) Y)) ^ 2)
      = (Real.exp (-(z + 1) ^ 2 / 2) * Real.exp ((2 * z + 1) / 2)) *
          (Real.cosh (2 * Real.pi * v))⁻¹ * (hsNorm (ckgB D hx u v (-1 - z) Y)) ^ 2 := by ring
    _ = Real.exp (-((-1 - z) + 1) ^ 2 / 2) * (Real.cosh (2 * Real.pi * v))⁻¹ *
          (hsNorm (ckgB D hx u v (-1 - z) Y)) ^ 2 := by rw [hgamma]

/-- Exact symmetry `ckgDirichletSite D hx Yᴴ = ckgDirichletSite D hx Y` for Hermitian `D`
when the `superOpHSNorm` integrands are integrable. -/
private lemma ckgDirichletSite_conjTranspose {d q : ℕ} {Λ : Finset (Site d)}
    {D : Op d q Λ} (hD : D.IsHermitian) {x : Site d} (hx : x ∈ Λ) (Y : Op d q Λ)
    (hint : ∀ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
      MeasureTheory.Integrable (fun p : ℝ × ℝ =>
        ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2)) ^ 2)) :
    ckgDirichletSite D hx Yᴴ = ckgDirichletSite D hx Y := by
  unfold ckgDirichletSite
  refine Finset.sum_congr rfl fun u hu => ?_
  have h1 := integrable_ckgB_of_superOp hD hx u Yᴴ (hint u hu)
  have h2 := integrable_ckgB_of_superOp hD hx u Y (hint u hu)
  rw [MeasureTheory.Measure.volume_eq_prod] at h1 h2 ⊢
  rw [MeasureTheory.integral_prod _ h1, MeasureTheory.integral_prod _ h2]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  have hpt : (fun z : ℝ => ckgMuDensity (v, z) * (hsNorm (ckgB D hx u v z Yᴴ)) ^ 2) =
      fun z : ℝ => ckgMuDensity (v, -1 - z) * (hsNorm (ckgB D hx u v (-1 - z) Y)) ^ 2 := by
    funext z; exact ckgB_conjTranspose_pointwise hD hx u v z Y
  rw [hpt]
  exact MeasureTheory.integral_sub_left_eq_self
    (fun z : ℝ => ckgMuDensity (v, z) * (hsNorm (ckgB D hx u v z Y)) ^ 2)
    MeasureTheory.volume (-1 : ℝ)

/-- Parallelogram decomposition of `ckgDirichletSite` for `Y = A + I • B` with `A, B` Hermitian. -/
private lemma ckgDirichletSite_add_I_smul {d q : ℕ} {Λ : Finset (Site d)}
    {D : Op d q Λ} (hD : D.IsHermitian) {x : Site d} (hx : x ∈ Λ)
    {A B : Op d q Λ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hint : ∀ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
      MeasureTheory.Integrable (fun p : ℝ × ℝ =>
        ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2)) ^ 2)) :
    ckgDirichletSite D hx (A + Complex.I • B) =
      ckgDirichletSite D hx A + ckgDirichletSite D hx B := by
  have hconj : (A + Complex.I • B)ᴴ = A - Complex.I • B := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_I, hA.eq, hB.eq, neg_smul, sub_eq_add_neg]
  have hsym : ckgDirichletSite D hx (A - Complex.I • B) =
      ckgDirichletSite D hx (A + Complex.I • B) := by
    rw [← hconj]; exact ckgDirichletSite_conjTranspose hD hx (A + Complex.I • B) hint
  have hpara : ckgDirichletSite D hx (A + Complex.I • B) + ckgDirichletSite D hx (A - Complex.I • B) =
      2 * ckgDirichletSite D hx A + 2 * ckgDirichletSite D hx B := by
    unfold ckgDirichletSite
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hi1 := integrable_ckgB_of_superOp hD hx u (A + Complex.I • B) (hint u hu)
    have hi2 := integrable_ckgB_of_superOp hD hx u (A - Complex.I • B) (hint u hu)
    have hiA := integrable_ckgB_of_superOp hD hx u A (hint u hu)
    have hiB := integrable_ckgB_of_superOp hD hx u B (hint u hu)
    rw [← MeasureTheory.integral_add hi1 hi2, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_add (hiA.const_mul 2) (hiB.const_mul 2)]
    congr 1; funext p
    have hlin1 : ckgB D hx u p.1 p.2 (A + Complex.I • B) =
        ckgB D hx u p.1 p.2 A + Complex.I • ckgB D hx u p.1 p.2 B := by
      change ckgBLin D hx u p.1 p.2 (A + Complex.I • B) = _
      rw [map_add, map_smul]; rfl
    have hlin2 : ckgB D hx u p.1 p.2 (A - Complex.I • B) =
        ckgB D hx u p.1 p.2 A - Complex.I • ckgB D hx u p.1 p.2 B := by
      change ckgBLin D hx u p.1 p.2 (A - Complex.I • B) = _
      rw [map_sub, map_smul]; rfl
    rw [hlin1, hlin2]
    set X := ckgB D hx u p.1 p.2 A
    set Z := ckgB D hx u p.1 p.2 B
    have hpar_mat : (hsNorm (X + Complex.I • Z)) ^ 2 + (hsNorm (X - Complex.I • Z)) ^ 2 =
        2 * (hsNorm X) ^ 2 + 2 * (hsNorm Z) ^ 2 := by
      rw [hsNorm_sq_eq_sum_mat, hsNorm_sq_eq_sum_mat, hsNorm_sq_eq_sum_mat, hsNorm_sq_eq_sum_mat,
        ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
      ring
    linear_combination ckgMuDensity p * hpar_mat
  linarith

/-- Hilbert–Schmidt orthogonality `(hsNorm (A + I • B)) ^ 2 = (hsNorm A) ^ 2 + (hsNorm B) ^ 2`
for Hermitian `A, B`. -/
private lemma hsNorm_sq_add_I_smul_of_herm {n : Type*} [Fintype n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (hsNorm (A + Complex.I • B)) ^ 2 = (hsNorm A) ^ 2 + (hsNorm B) ^ 2 := by
  rw [hsNorm_sq, hsNorm_sq, hsNorm_sq]
  have htr_im : ((A * B).trace).im = 0 := by
    have hconj : star (A * B).trace = (A * B).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]
    have him := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  have hba_eq : (B * A).trace = (A * B).trace := Matrix.trace_mul_comm B A
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
    hA.eq, hB.eq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_add,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, hba_eq]
  have hI : (-Complex.I) * Complex.I = 1 := by simp
  rw [hI, one_mul]
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.neg_re,
    Complex.neg_im, htr_im]
  ring

/-- `ckgBLin` on a ball Hamiltonian `embedOp hB (inducedHam I B)` is supported in `B`. -/
private lemma superOpSupportedIn_ckgBLin_embedOp {d q : ℕ} {B Λ : Finset (Site d)} (hB : B ⊆ Λ)
    {M_B : Op d q B} (hMB : M_B.IsHermitian) {x : Site d} (hxB : x ∈ B)
    (u : Fin (4 ^ q)) (v z : ℝ) :
    SuperOpSupportedIn B hB (ckgBLin (embedOp hB M_B) (hB hxB) u v z) := by
  have hpauli : onSitePauli (hB hxB) u = embedOp hB (onSitePauli hxB u) := by
    rw [onSitePauli_eq_embedOp (hB hxB) u, onSitePauli_eq_embedOp hxB u,
      ← embedOp_trans (Finset.singleton_subset_iff.mpr hxB) hB]
  let J0 : Op d q B := adFunc M_B (fun k => ckgFilter ckgFilterConst k z) (onSitePauli hxB u)
  let L0 : Op d q B := alphaConj M_B (Complex.I * (v : ℂ)) J0
  let R0 : Op d q B := alphaConj M_B (Complex.I * (v : ℂ) + (1 / 2 : ℂ)) J0
  have hJ : adFunc (embedOp hB M_B) (fun k => ckgFilter ckgFilterConst k z) (onSitePauli (hB hxB) u) =
      embedOp hB J0 := by
    rw [hpauli]; exact adFunc_ckgFilter_embedOp hB hMB (onSitePauli hxB u) z
  have hL : alphaConj (embedOp hB M_B) (Complex.I * (v : ℂ)) (embedOp hB J0) = embedOp hB L0 :=
    alphaConj_embedOp hB M_B J0 _
  have hR : alphaConj (embedOp hB M_B) (Complex.I * (v : ℂ) + (1 / 2 : ℂ)) (embedOp hB J0) =
      embedOp hB R0 := alphaConj_embedOp hB M_B J0 _
  let leftMap : SuperOp d q Λ :=
    { toFun := fun Y => embedOp hB L0 * Y * embedOp hB (1 : Op d q B)
      map_add' := fun a b => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c a => by simp }
  let rightMap : SuperOp d q Λ :=
    { toFun := fun Y => embedOp hB (1 : Op d q B) * Y * embedOp hB R0
      map_add' := fun a b => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c a => by simp }
  have heq : ckgBLin (embedOp hB M_B) (hB hxB) u v z = leftMap + (-1 : ℂ) • rightMap := by
    ext Y i j
    unfold ckgBLin ckgBCoupling
    simp only [hJ, hL, hR, leftMap, rightMap, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.coe_mk, AddHom.coe_mk, embedOp_one, Matrix.mul_one, Matrix.one_mul,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [heq]
  exact superOpSupportedIn_add (superOpSupportedIn_lrMul hB L0 1)
    (superOpSupportedIn_smul (-1 : ℂ) (superOpSupportedIn_lrMul hB 1 R0))

end ScalarAndDirichlet

/-! ### Section 2: `seqTwirl`, `prodP`, `ballExc` on all `Op d q Λ`, and the vacuum-killing bound -/

section BallExcAndLocalKill

private def p42SplitCfg {d q : ℕ} {Λ S : Finset (Site d)} (hS : S ⊆ Λ) :
    Config d q Λ ≃ Config d q S × Config d q (Λ \ S) where
  toFun c := (fun x => c ⟨x.1, hS x.2⟩, fun y => c ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)
  invFun p := mergeConfig p.1 p.2
  left_inv c := by funext i; simp only [mergeConfig]; split_ifs <;> rfl
  right_inv p := by
    ext x
    · simp [mergeConfig, x.2]
    · have hx : x.1 ∉ S := (Finset.mem_sdiff.mp x.2).2; simp [mergeConfig, hx]

private lemma p42_embedOp_mul_sdiff {d q : ℕ} {Λ S : Finset (Site d)} (hS : S ⊆ Λ)
    (A : Op d q S) (B : Op d q (Λ \ S)) (u v : Config d q Λ) :
    (embedOp hS A * embedOp (Finset.sdiff_subset (s := Λ) (t := S)) B) u v =
      A ((p42SplitCfg hS u).1) ((p42SplitCfg hS v).1) *
        B ((p42SplitCfg hS u).2) ((p42SplitCfg hS v).2) := by
  simp only [Matrix.mul_apply, embedOp, Matrix.of_apply]
  let c₀ : Config d q Λ := mergeConfig (p42SplitCfg hS v).1 (p42SplitCfg hS u).2
  rw [Finset.sum_eq_single c₀]
  · have h1 : ∀ i : Λ, i.1 ∉ S → u i = c₀ i := fun i hi => by
      simp [c₀, mergeConfig, hi, p42SplitCfg]
    have h2 : ∀ i : Λ, i.1 ∉ Λ \ S → c₀ i = v i := fun i hi => by
      have hiS : i.1 ∈ S := by by_contra hnot; exact hi (Finset.mem_sdiff.mpr ⟨i.2, hnot⟩)
      simp [c₀, mergeConfig, hiS, p42SplitCfg]
    rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
      ite_eq_left_iff.mpr (fun hn => absurd h2 hn)]
    congr 1
    · congr 1; funext x; simp [c₀, mergeConfig, x.2, p42SplitCfg]
    · congr 1; funext y
      have hy : y.1 ∉ S := (Finset.mem_sdiff.mp y.2).2
      simp [c₀, mergeConfig, hy, p42SplitCfg]
  · intro c _ hne
    by_cases h1 : ∀ i : Λ, i.1 ∉ S → u i = c i
    · have h2 : ¬∀ i : Λ, i.1 ∉ Λ \ S → c i = v i := by
        intro h2; apply hne; funext i
        by_cases hi : i.1 ∈ S
        · have hi' : i.1 ∉ Λ \ S := fun h => (Finset.mem_sdiff.mp h).2 hi
          simp [c₀, mergeConfig, hi, p42SplitCfg, h2 i hi']
        · simp [c₀, mergeConfig, hi, p42SplitCfg, (h1 i hi).symm]
      rw [ite_eq_right_iff.mpr (fun h => absurd h h2), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Multiplicativity of `hsNorm` across a tensor factorization `A_S ⊗ B_{Λ \ S}`. -/
private lemma hsNorm_embedOp_mul_sdiff {d q : ℕ} {Λ S : Finset (Site d)} (hS : S ⊆ Λ)
    (A : Op d q S) (B : Op d q (Λ \ S)) :
    hsNorm (embedOp hS A * embedOp (Finset.sdiff_subset (s := Λ) (t := S)) B) =
      hsNorm A * hsNorm B := by
  have hsq : (hsNorm (embedOp hS A * embedOp Finset.sdiff_subset B)) ^ 2 =
      (hsNorm A * hsNorm B) ^ 2 := by
    rw [mul_pow, hsNorm_sq_eq_sum_mat, hsNorm_sq_eq_sum_mat, hsNorm_sq_eq_sum_mat]
    simp_rw [p42_embedOp_mul_sdiff hS A B, norm_mul, mul_pow]
    rw [Fintype.sum_equiv (p42SplitCfg hS) _ (fun p => ∑ v : Config d q Λ,
      ‖A p.1 (p42SplitCfg hS v).1‖ ^ 2 * ‖B p.2 (p42SplitCfg hS v).2‖ ^ 2) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ (x₁ : Config d q S) (x₂ : Config d q (Λ \ S)),
        (∑ v : Config d q Λ, ‖A x₁ (p42SplitCfg hS v).1‖ ^ 2 * ‖B x₂ (p42SplitCfg hS v).2‖ ^ 2) =
        (∑ y₁ : Config d q S, ‖A x₁ y₁‖ ^ 2) * (∑ y₂ : Config d q (Λ \ S), ‖B x₂ y₂‖ ^ 2) := by
      intro x₁ x₂
      rw [Fintype.sum_equiv (p42SplitCfg hS) _ (fun p => ‖A x₁ p.1‖ ^ 2 * ‖B x₂ p.2‖ ^ 2) (fun _ => rfl),
        Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      dsimp only
      exact (Finset.mul_sum Finset.univ (fun y₂ => ‖B x₂ y₂‖ ^ 2) (‖A x₁ y₁‖ ^ 2)).symm
    have hstep :
        (∑ x₁ : Config d q S, ∑ x₂ : Config d q (Λ \ S),
          ∑ v : Config d q Λ, ‖A x₁ (p42SplitCfg hS v).1‖ ^ 2 * ‖B x₂ (p42SplitCfg hS v).2‖ ^ 2) =
        ∑ x₁ : Config d q S, ∑ x₂ : Config d q (Λ \ S),
          (∑ y₁ : Config d q S, ‖A x₁ y₁‖ ^ 2) * (∑ y₂ : Config d q (Λ \ S), ‖B x₂ y₂‖ ^ 2) :=
      Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => hinner x₁ x₂
    rw [hstep]
    have hstep2 :
        (∑ x₁ : Config d q S, ∑ x₂ : Config d q (Λ \ S),
          (∑ y₁ : Config d q S, ‖A x₁ y₁‖ ^ 2) * (∑ y₂ : Config d q (Λ \ S), ‖B x₂ y₂‖ ^ 2)) =
        (∑ x₁ : Config d q S, ∑ y₁ : Config d q S, ‖A x₁ y₁‖ ^ 2) *
        (∑ x₂ : Config d q (Λ \ S), ∑ y₂ : Config d q (Λ \ S), ‖B x₂ y₂‖ ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₁ _ => (Finset.mul_sum ..).symm
    exact hstep2
  nlinarith [hsNorm_nonneg_mat (embedOp hS A * embedOp Finset.sdiff_subset B),
    mul_nonneg (hsNorm_nonneg_mat A) (hsNorm_nonneg_mat B)]

private lemma hsNorm_one_op {d q : ℕ} (S : Finset (Site d)) :
    hsNorm (1 : Op d q S) = Real.sqrt ((2 : ℝ) ^ (q * S.card)) := by
  unfold hsNorm
  rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.trace_one, Fintype.card_pi,
    Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← pow_mul]
  congr 1
  rw [show (((2 ^ (q * S.card) : ℕ) : ℂ)) = (((2 : ℝ) ^ (q * S.card) : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re]

/-- Exact norm identity for a local superoperator `Ψ` supported on `S₀ ⊆ S ⊆ Λ` acting on
a `seqTwirl S.toList` state: `‖Ψ (seqTwirl S.toList M)‖₂ = ‖Ψ (bellState Λ)‖₂ * ‖seqTwirl S.toList M‖₂`. -/
private lemma hsNorm_supportedIn_seqTwirl {d q : ℕ} {Λ S₀ S : Finset (Site d)}
    (hS₀ : S₀ ⊆ Λ) (hS : S ⊆ Λ) (hS₀S : S₀ ⊆ S)
    {Ψ : SuperOp d q Λ} (hΨ : SuperOpSupportedIn S₀ hS₀ Ψ) (M : Op d q Λ) :
    hsNorm (Ψ (seqTwirl S.toList M)) = hsNorm (Ψ (bellState Λ)) * hsNorm (seqTwirl S.toList M) := by
  obtain ⟨Ψ₀, hΨ₀⟩ := hΨ
  obtain ⟨N, hN⟩ := seqTwirl_mem_support_off S.toList (fun z hz => hS (Finset.mem_toList.mp hz)) M
  have hS_eq : Λ \ S.toList.toFinset = Λ \ S := by rw [Finset.toList_toFinset]
  have hsub_off : Λ \ S.toList.toFinset ⊆ Λ \ S₀ := by
    rw [hS_eq]
    intro z hz
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz).1, fun h => (Finset.mem_sdiff.mp hz).2 (hS₀S h)⟩
  let N' : Op d q (Λ \ S₀) := embedOp hsub_off N
  have hseq_fac : seqTwirl S.toList M =
      embedOp hS₀ (1 : Op d q S₀) * embedOp Finset.sdiff_subset N' := by
    rw [hN, embedOp_one, Matrix.one_mul]
    exact embedOp_trans hsub_off Finset.sdiff_subset N
  have hbell_fac : bellState Λ =
      ((Real.sqrt ((2 : ℝ) ^ (q * Λ.card)))⁻¹ : ℂ) •
        (embedOp hS₀ (1 : Op d q S₀) * embedOp Finset.sdiff_subset (1 : Op d q (Λ \ S₀))) := by
    unfold bellState; rw [embedOp_one, embedOp_one, Matrix.one_mul]
  have hLHS : hsNorm (Ψ (seqTwirl S.toList M)) = hsNorm (Ψ₀ 1) * hsNorm N' := by
    rw [hseq_fac, hΨ₀, hsNorm_embedOp_mul_sdiff]
  have hseq_norm : hsNorm (seqTwirl S.toList M) = Real.sqrt ((2 : ℝ) ^ (q * S₀.card)) * hsNorm N' := by
    rw [hseq_fac, hsNorm_embedOp_mul_sdiff, hsNorm_one_op]
  have hbell_norm : hsNorm (Ψ (bellState Λ)) =
      (Real.sqrt ((2 : ℝ) ^ (q * S₀.card)))⁻¹ * hsNorm (Ψ₀ 1) := by
    rw [hbell_fac, map_smul, hΨ₀, hsNorm_smul, hsNorm_embedOp_mul_sdiff, hsNorm_one_op]
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
    have hcard : (Λ \ S₀).card + S₀.card = Λ.card := Finset.card_sdiff_add_card_eq_card hS₀
    have hpow : (2 : ℝ) ^ (q * Λ.card) =
        (2 : ℝ) ^ (q * (Λ \ S₀).card) * (2 : ℝ) ^ (q * S₀.card) := by
      rw [← pow_add, ← mul_add, hcard]
    rw [hpow, Real.sqrt_mul (by positivity)]
    have hpos1 : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ (q * (Λ \ S₀).card)) :=
      Real.sqrt_pos.mpr (by positivity)
    have hpos2 : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ (q * S₀.card)) :=
      Real.sqrt_pos.mpr (by positivity)
    field_simp [hpos1.ne', hpos2.ne']
  rw [hLHS, hbell_norm, hseq_norm]
  have hpos : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ (q * S₀.card)) := Real.sqrt_pos.mpr (by positivity)
  field_simp [hpos.ne']

/-- Single-site `bellProj i` is a Hilbert–Schmidt contraction. -/
private lemma hsNorm_bellProj_le {d q : ℕ} {Λ : Finset (Site d)} (i : Site d) (M : Op d q Λ) :
    hsNorm (bellProj i M) ≤ hsNorm M := by
  have hpyth : (hsNorm M) ^ 2 = (hsNorm (bellProj i M)) ^ 2 + (hsNorm (M - bellProj i M)) ^ 2 := by
    have h1 : hsInner (bellProj i M) (M - bellProj i M) = 0 := by
      unfold hsInner
      rw [Matrix.mul_sub, Matrix.trace_sub]
      change hsInner (bellProj i M) M - hsInner (bellProj i M) (bellProj i M) = 0
      rw [bellProj_symm i M (bellProj i M), bellProj_idem i M, bellProj_symm i M M, sub_self]
    have h2 : hsInner (M - bellProj i M) (bellProj i M) = 0 := by
      have hconj : star (hsInner (bellProj i M) (M - bellProj i M)) =
          hsInner (M - bellProj i M) (bellProj i M) := by
        simp [hsInner, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul]
      rw [← hconj, h1, star_zero]
    rw [hsNorm_sq, hsNorm_sq, hsNorm_sq]
    have hsplit : M = bellProj i M + (M - bellProj i M) := by abel
    conv_lhs => rw [hsplit]
    change Complex.re (hsInner (bellProj i M + (M - bellProj i M)) (bellProj i M + (M - bellProj i M))) = _
    unfold hsInner
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
    change Complex.re (hsInner (bellProj i M) (bellProj i M) + hsInner (bellProj i M) (M - bellProj i M) +
      (hsInner (M - bellProj i M) (bellProj i M) + hsInner (M - bellProj i M) (M - bellProj i M))) = _
    rw [h1, h2, add_zero, zero_add, Complex.add_re]
    rfl
  nlinarith [hsNorm_nonneg_mat (bellProj i M), hsNorm_nonneg_mat M,
    sq_nonneg (hsNorm (M - bellProj i M))]

/-- `seqTwirl L` is a Hilbert–Schmidt contraction for any list `L`. -/
private lemma hsNorm_seqTwirl_le {d q : ℕ} {Λ : Finset (Site d)} (L : List (Site d))
    (M : Op d q Λ) : hsNorm (seqTwirl L M) ≤ hsNorm M := by
  induction L with
  | nil => exact le_rfl
  | cons x xs ih =>
    dsimp only [seqTwirl]
    exact le_trans (hsNorm_bellProj_le x (seqTwirl xs M)) ih

/-- `seqTwirl L` as a `ℂ`-linear superoperator. -/
private noncomputable def seqTwirlLin {d q : ℕ} {Λ : Finset (Site d)} :
    List (Site d) → SuperOp d q Λ
  | [] => LinearMap.id
  | x :: xs => (bellProj x).comp (seqTwirlLin xs)

private lemma seqTwirlLin_apply {d q : ℕ} {Λ : Finset (Site d)} (L : List (Site d))
    (M : Op d q Λ) : seqTwirlLin L M = seqTwirl L M := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [seqTwirlLin, LinearMap.comp_apply, ih, seqTwirl]; rfl

private lemma seqTwirlLin_preservesHermitian {d q : ℕ} {Λ : Finset (Site d)} (L : List (Site d)) :
    PreservesHermitian (seqTwirlLin (d := d) (q := q) (Λ := Λ) L) := by
  induction L with
  | nil => intro M; rfl
  | cons x xs ih =>
    intro M
    simp only [seqTwirlLin, LinearMap.comp_apply]
    rw [ih M, bellProj_preservesHermitian x]

private lemma bellProj_seqTwirl_of_mem {d q : ℕ} {Λ : Finset (Site d)}
    (L : List (Site d)) {i : Site d} (hi : i ∈ L) (M : Op d q Λ) :
    bellProj i (seqTwirl L M) = seqTwirl L M := by
  induction L with
  | nil => cases hi
  | cons a rest ih =>
    dsimp only [seqTwirl]
    rcases List.mem_cons.mp hi with rfl | hrest
    · exact bellProj_idem i (seqTwirl rest M)
    · change bellProj i (bellProj a (seqTwirl rest M)) = bellProj a (seqTwirl rest M)
      rw [bellProj_comm, ih hrest]

private lemma seqTwirl_seqTwirl_of_subset {d q : ℕ} {Λ : Finset (Site d)}
    (L₁ L₂ : List (Site d)) (hsub : ∀ i ∈ L₁, i ∈ L₂) (M : Op d q Λ) :
    seqTwirl L₁ (seqTwirl L₂ M) = seqTwirl L₂ M := by
  induction L₁ with
  | nil => rfl
  | cons a rest ih =>
    dsimp only [seqTwirl]
    rw [ih (fun i hi => hsub i (List.mem_cons_of_mem a hi))]
    exact bellProj_seqTwirl_of_mem L₂ (hsub a (List.mem_cons_self ..)) M

/-- Transported vacuum projection `P_S = U ∘ seqTwirl S.toList ∘ Uinv` on ALL complex `Op d q Λ`. -/
private noncomputable def transportedProdP {d q : ℕ} {Λ : Finset (Site d)}
    (U Uinv : SuperOp d q Λ) (S : Finset (Site d)) : SuperOp d q Λ :=
  U.comp ((seqTwirlLin S.toList).comp Uinv)

/-- Transported ball excitation projection `V_{x, s} = I - P_{B_x(s)}` on ALL complex `Op d q Λ`. -/
private noncomputable def transportedBallExc {d q : ℕ} {Λ : Finset (Site d)}
    (U Uinv : SuperOp d q Λ) (x : Site d) (s : ℕ) : SuperOp d q Λ :=
  LinearMap.id - transportedProdP U Uinv (ball Λ x s)

private lemma transportedProdP_eq_E_prodP {d q : ℕ} {Λ : Finset (Site d)}
    {D : Op d q Λ} {C_u c_u θ_u : ℝ} {U Uinv : SuperOp d q Λ}
    (hD : D.IsHermitian) (hT : IsFirstTransport D C_u c_u θ_u U Uinv)
    (S : Finset (Site d)) (v : (transportedExcitationSpace hD hT).V) :
    ((transportedExcitationSpace hD hT).prodP S v).1 = transportedProdP U Uinv S v.1 := by
  have hgen : ∀ (L : List (Site d)),
      ((transportedExcitationSpace hD hT).prodPList L v).1 = U (seqTwirl L (Uinv v.1)) := by
    intro L
    induction L with
    | nil =>
      change v.1 = U (Uinv v.1)
      have := LinearMap.congr_fun hT.2.2.1 v.1
      simpa using this.symm
    | cons a rest ih =>
      simp only [CommutingExcitationSpace.prodPList, LinearMap.comp_apply]
      change U (bellProj a (Uinv ((transportedExcitationSpace hD hT).prodPList rest v).1)) =
        U (twirlOp {a} (seqTwirl rest (Uinv v.1)))
      rw [ih]
      have hRL : Uinv (U (seqTwirl rest (Uinv v.1))) = seqTwirl rest (Uinv v.1) := by
        have := LinearMap.congr_fun hT.2.2.2.1 (seqTwirl rest (Uinv v.1)); simpa using this
      rw [hRL]; rfl
  simpa [CommutingExcitationSpace.prodP, transportedProdP, seqTwirlLin_apply] using hgen S.toList

private lemma transportedBallExc_eq_E_ballExc {d q : ℕ} {Λ : Finset (Site d)}
    {D : Op d q Λ} {C_u c_u θ_u : ℝ} {U Uinv : SuperOp d q Λ}
    (hD : D.IsHermitian) (hT : IsFirstTransport D C_u c_u θ_u U Uinv)
    (x : Site d) (s : ℕ) (v : (transportedExcitationSpace hD hT).V) :
    ((transportedExcitationSpace hD hT).ballExc x s v).1 =
      transportedBallExc U Uinv x s v.1 := by
  change v.1 - ((transportedExcitationSpace hD hT).prodP (ball Λ x s) v).1 =
    v.1 - transportedProdP U Uinv (ball Λ x s) v.1
  rw [transportedProdP_eq_E_prodP hD hT]

private lemma transportedProdP_preservesHermitian {d q : ℕ} {Λ : Finset (Site d)}
    {D : Op d q Λ} {C_u c_u θ_u : ℝ} {U Uinv : SuperOp d q Λ}
    (hT : IsFirstTransport D C_u c_u θ_u U Uinv) (S : Finset (Site d)) :
    PreservesHermitian (transportedProdP U Uinv S) := by
  intro M
  unfold transportedProdP
  simp only [LinearMap.comp_apply]
  rw [hT.2.2.2.2.2.1, seqTwirlLin_preservesHermitian, hT.2.2.2.2.1]

private lemma transportedBallExc_preservesHermitian {d q : ℕ} {Λ : Finset (Site d)}
    {D : Op d q Λ} {C_u c_u θ_u : ℝ} {U Uinv : SuperOp d q Λ}
    (hT : IsFirstTransport D C_u c_u θ_u U Uinv) (x : Site d) (s : ℕ) :
    PreservesHermitian (transportedBallExc U Uinv x s) := by
  intro M
  unfold transportedBallExc
  simp only [LinearMap.sub_apply, LinearMap.id_apply, Matrix.conjTranspose_sub]
  rw [transportedProdP_preservesHermitian hT]

private lemma transportedQ_preservesHermitian {d q : ℕ} {Λ : Finset (Site d)}
    {D : Op d q Λ} {C_u c_u θ_u : ℝ} {U Uinv : SuperOp d q Λ}
    (hT : IsFirstTransport D C_u c_u θ_u U Uinv) (x : Site d) :
    PreservesHermitian (transportedQ U Uinv x) := by
  intro M
  unfold transportedQ transportedP
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    Matrix.conjTranspose_sub]
  rw [hT.2.2.2.2.2.1, bellProj_preservesHermitian, hT.2.2.2.2.1]

private lemma transportedProdP_comp_of_subset {d q : ℕ} {Λ S₁ S₂ : Finset (Site d)}
    {D : Op d q Λ} {C_u c_u θ_u : ℝ} {U Uinv : SuperOp d q Λ}
    (hT : IsFirstTransport D C_u c_u θ_u U Uinv) (hsub : S₁ ⊆ S₂) (Z : Op d q Λ) :
    transportedProdP U Uinv S₁ (transportedProdP U Uinv S₂ Z) =
      transportedProdP U Uinv S₂ Z := by
  unfold transportedProdP
  simp only [LinearMap.comp_apply, seqTwirlLin_apply]
  have hRL : Uinv (U (seqTwirl S₂.toList (Uinv Z))) = seqTwirl S₂.toList (Uinv Z) := by
    have := LinearMap.congr_fun hT.2.2.2.1 (seqTwirl S₂.toList (Uinv Z)); simpa using this
  rw [hRL, seqTwirl_seqTwirl_of_subset S₁.toList S₂.toList
    (fun i hi => Finset.mem_toList.mpr (hsub (Finset.mem_toList.mp hi)))]

private lemma transportedProdP_sub_eq {d q : ℕ} {Λ S₁ S₂ : Finset (Site d)}
    {D : Op d q Λ} {C_u c_u θ_u : ℝ} {U Uinv : SuperOp d q Λ}
    (hT : IsFirstTransport D C_u c_u θ_u U Uinv) (hsub : S₁ ⊆ S₂) (Z : Op d q Λ) :
    transportedProdP U Uinv S₁ Z - transportedProdP U Uinv S₂ Z =
      transportedProdP U Uinv S₁ (Z - transportedProdP U Uinv S₂ Z) := by
  rw [map_sub, transportedProdP_comp_of_subset hT hsub Z]

/-- `transportedProdP U Uinv Λ Z` is always a scalar multiple of `gibbsPurif D` (even for complex `Z`),
hence killed by any superoperator `Φ` with `Φ (gibbsPurif D) = 0`. -/
private lemma apply_transportedProdP_univ_eq_zero {d q : ℕ} {Λ : Finset (Site d)}
    {D : Op d q Λ} {C_u c_u θ_u : ℝ} {U Uinv : SuperOp d q Λ}
    (hT : IsFirstTransport D C_u c_u θ_u U Uinv)
    {Φ : SuperOp d q Λ} (hΦ0 : Φ (gibbsPurif D) = 0) (Z : Op d q Λ) :
    Φ (transportedProdP U Uinv Λ Z) = 0 := by
  unfold transportedProdP
  simp only [LinearMap.comp_apply, seqTwirlLin_apply]
  obtain ⟨N, hN⟩ := seqTwirl_mem_support_off Λ.toList (fun z hz => Finset.mem_toList.mp hz) (Uinv Z)
  have hΛ_eq : Λ \ Λ.toList.toFinset = ∅ := by rw [Finset.toList_toFinset, Finset.sdiff_self]
  let e0 : Config d q (Λ \ Λ.toList.toFinset) :=
    fun z => False.elim (Finset.notMem_empty z.1 (by simpa [hΛ_eq] using z.2))
  have hN_sc : seqTwirl Λ.toList (Uinv Z) = (N e0 e0) • (1 : Op d q Λ) := by
    rw [hN]; ext a b
    simp only [embedOp, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left_iff.mpr fun h => absurd (fun _ _ => rfl) h,
        ite_eq_left_iff.mpr fun h => absurd rfl h, mul_one]
      congr 1 <;> funext z <;> exact False.elim (Finset.notMem_empty z.1 (by simpa [hΛ_eq] using z.2))
    · rw [ite_eq_right_iff.mpr fun h => absurd h hab, mul_zero]
      have hnot : ¬ ∀ i : Λ, i.1 ∉ Λ \ Λ.toList.toFinset → a i = b i := fun h =>
        hab (funext fun i => h i (by rw [hΛ_eq]; exact Finset.notMem_empty _))
      rw [ite_eq_right_iff.mpr fun h => absurd h hnot]
  have h1_bell : (1 : Op d q Λ) = ((Real.sqrt ((2 : ℝ) ^ (q * Λ.card)) : ℝ) : ℂ) • bellState Λ := by
    unfold bellState
    rw [smul_smul]
    have hpos : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ (q * Λ.card)) := Real.sqrt_pos.mpr (by positivity)
    have hmul : ((Real.sqrt ((2 : ℝ) ^ (q * Λ.card)) : ℝ) : ℂ) *
        ((Real.sqrt ((2 : ℝ) ^ (q * Λ.card)))⁻¹ : ℂ) = 1 := by
      have hne : (Real.sqrt ((2 : ℝ) ^ (q * Λ.card)) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      field_simp [hne]
    rw [hmul, one_smul]
  rw [hN_sc, h1_bell, smul_smul, map_smul, hT.2.2.2.2.2.2.1, map_smul, hΦ0, smul_zero]

/-- **Core vacuum-killing localization bound** (shared by both Part 1 tail and Part 2 CDL 6.3):
if `Φ (gibbsPurif D) = 0`, `Φ₀` is supported in `S₀ ⊆ Λ`, `nbhd Λ S₀ r ⊆ S ⊆ Λ`, and
`hT : IsFirstTransport D C_u c_u θ_u U Uinv`, then for EVERY complex `W : Op d q Λ`:
`hsNorm (Φ (transportedProdP U Uinv S W)) ≤ 2 * (superOpHSNorm (Φ - Φ₀) + C_u * |S₀| * superOpHSNorm Φ₀ * exp(-c_u * r^{θ_u})) * hsNorm W`. -/
private lemma hsNorm_local_kill_prodP_le {d q : ℕ} {Λ S₀ S : Finset (Site d)}
    (hS₀ : S₀ ⊆ Λ) (hS : S ⊆ Λ) {r : ℕ} (hnbhd : nbhd Λ S₀ r ⊆ S)
    {D : Op d q Λ} {C_u c_u θ_u : ℝ} {U Uinv : SuperOp d q Λ}
    (hT : IsFirstTransport D C_u c_u θ_u U Uinv)
    {Φ Φ₀ : SuperOp d q Λ} (hΦ0 : Φ (gibbsPurif D) = 0)
    (hΦ₀_supp : SuperOpSupportedIn S₀ hS₀ Φ₀) (W : Op d q Λ) :
    hsNorm (Φ (transportedProdP U Uinv S W)) ≤
      2 * (superOpHSNorm (Φ - Φ₀) +
        C_u * (S₀.card : ℝ) * superOpHSNorm Φ₀ * Real.exp (-c_u * (r : ℝ) ^ θ_u)) * hsNorm W := by
  obtain ⟨Ψ₂, hΨ₂_supp, hΨ₂_err⟩ := (hT.2.2.2.2.2.2.2 S₀ hS₀ Φ₀ hΦ₀_supp r).2
  let Φ_conj : SuperOp d q Λ := Uinv.comp (Φ.comp U)
  let Φ₀_conj : SuperOp d q Λ := Uinv.comp (Φ₀.comp U)
  let ε : ℝ := superOpHSNorm (Φ - Φ₀) +
    C_u * (S₀.card : ℝ) * superOpHSNorm Φ₀ * Real.exp (-c_u * (r : ℝ) ^ θ_u)
  have hdiff_le : superOpHSNorm (Φ_conj - Ψ₂) ≤ ε := by
    have hsplit : Φ_conj - Ψ₂ = (Uinv.comp ((Φ - Φ₀).comp U)) + (Φ₀_conj - Ψ₂) := by
      ext X i j
      simp [Φ_conj, Φ₀_conj, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
        map_sub]
    have hconj_norm : superOpHSNorm (Uinv.comp ((Φ - Φ₀).comp U)) ≤ superOpHSNorm (Φ - Φ₀) := by
      refine superOpHSNorm_le_of_bound _ (superOpHSNorm_nonneg _) fun Y => ?_
      simp only [LinearMap.comp_apply]
      rw [hsNorm_isDoubledUnitary hT.2.1]
      calc hsNorm ((Φ - Φ₀) (U Y))
          ≤ superOpHSNorm (Φ - Φ₀) * hsNorm (U Y) := hsNorm_apply_le _ _
        _ = superOpHSNorm (Φ - Φ₀) * hsNorm Y := by rw [hsNorm_isDoubledUnitary hT.1]
    calc superOpHSNorm (Φ_conj - Ψ₂)
        ≤ superOpHSNorm (Uinv.comp ((Φ - Φ₀).comp U)) + superOpHSNorm (Φ₀_conj - Ψ₂) := by
          rw [hsplit]; exact superOpHSNorm_add_le _ _
      _ ≤ ε := add_le_add hconj_norm hΨ₂_err
  have hΦ_conj_bell : Φ_conj (bellState Λ) = 0 := by
    simp only [Φ_conj, LinearMap.comp_apply, hT.2.2.2.2.2.2.1, hΦ0, map_zero]
  have hΨ₂_bell : hsNorm (Ψ₂ (bellState Λ)) ≤ ε := by
    have heq : Ψ₂ (bellState Λ) = -((Φ_conj - Ψ₂) (bellState Λ)) := by
      simp [LinearMap.sub_apply, hΦ_conj_bell]
    rw [heq, hsNorm_neg]
    calc hsNorm ((Φ_conj - Ψ₂) (bellState Λ))
        ≤ superOpHSNorm (Φ_conj - Ψ₂) * hsNorm (bellState Λ) := hsNorm_apply_le _ _
      _ = superOpHSNorm (Φ_conj - Ψ₂) := by rw [hsNorm_bellState, mul_one]
      _ ≤ ε := hdiff_le
  let Z : Op d q Λ := seqTwirl S.toList (Uinv W)
  have hZ_norm : hsNorm Z ≤ hsNorm W := by
    calc hsNorm (seqTwirl S.toList (Uinv W)) ≤ hsNorm (Uinv W) := hsNorm_seqTwirl_le _ _
      _ = hsNorm W := hsNorm_isDoubledUnitary hT.2.1 W
  have hLHS : hsNorm (Φ (transportedProdP U Uinv S W)) = hsNorm (Φ_conj Z) := by
    unfold transportedProdP Φ_conj
    simp only [LinearMap.comp_apply, seqTwirlLin_apply]
    exact (hsNorm_isDoubledUnitary hT.2.1 _).symm
  have hΨ₂_Z : hsNorm (Ψ₂ Z) ≤ ε * hsNorm Z := by
    rw [hsNorm_supportedIn_seqTwirl (Finset.filter_subset _ _) hS hnbhd hΨ₂_supp]
    exact mul_le_mul_of_nonneg_right hΨ₂_bell (hsNorm_nonneg_mat Z)
  have hε_nn : 0 ≤ ε := le_trans (superOpHSNorm_nonneg _) hdiff_le
  rw [hLHS]
  calc hsNorm (Φ_conj Z)
      = hsNorm ((Φ_conj - Ψ₂) Z + Ψ₂ Z) := by
        congr 1; simp [LinearMap.sub_apply]
    _ ≤ hsNorm ((Φ_conj - Ψ₂) Z) + hsNorm (Ψ₂ Z) := hsNorm_add_le _ _
    _ ≤ superOpHSNorm (Φ_conj - Ψ₂) * hsNorm Z + ε * hsNorm Z :=
        add_le_add (hsNorm_apply_le _ Z) hΨ₂_Z
    _ ≤ ε * hsNorm Z + ε * hsNorm Z :=
        add_le_add (mul_le_mul_of_nonneg_right hdiff_le (hsNorm_nonneg_mat Z)) le_rfl
    _ = 2 * ε * hsNorm Z := by ring
    _ ≤ 2 * ε * hsNorm W := mul_le_mul_of_nonneg_left hZ_norm (by linarith)

/-- `ball Λ x (diam Λ) = Λ` whenever `x ∈ Λ`, and hence `ball Λ x s = Λ` for all `s ≥ diam Λ`. -/
private lemma ball_eq_univ_of_diam_le {d : ℕ} {Λ : Finset (Site d)} {x : Site d} (hx : x ∈ Λ)
    {s : ℕ} (hs : diam Λ ≤ s) : ball Λ x s = Λ := by
  ext z
  simp only [ball, Finset.mem_filter, and_iff_left_iff_imp]
  intro hz
  have hle : l1Dist x z ≤ diam Λ :=
    Finset.le_sup (b := (x, z)) (f := fun p : Site d × Site d => l1Dist p.1 p.2)
      (Finset.mem_product.mpr ⟨hx, hz⟩)
  exact le_trans hle hs

/-- `nbhd Λ (ball Λ x r₁) r₂ ⊆ ball Λ x (r₁ + r₂)`. -/
private lemma nbhd_ball_subset_ball {d : ℕ} (Λ : Finset (Site d)) (x : Site d) (r₁ r₂ : ℕ) :
    nbhd Λ (ball Λ x r₁) r₂ ⊆ ball Λ x (r₁ + r₂) := by
  intro z hz
  simp only [nbhd, Finset.mem_filter] at hz
  rcases hz with ⟨hzΛ, ⟨w, hw, hwz⟩⟩
  have hxw : l1Dist x w ≤ r₁ := (Finset.mem_filter.mp hw).2
  have htri : l1Dist x z ≤ l1Dist x w + l1Dist w z :=
    (proof_core_lattice_and_coloring.1 d x w z).2.2.1
  exact Finset.mem_filter.mpr ⟨hzΛ, by omega⟩

/-- Hermiticity decomposition `Z = A + I • B` with `A, B` Hermitian. -/
private lemma herm_decomp {n : Type*} [Fintype n] (Z : Matrix n n ℂ) :
    ∃ A B : Matrix n n ℂ, A.IsHermitian ∧ B.IsHermitian ∧ Z = A + Complex.I • B := by
  refine ⟨((1 / 2 : ℂ)) • (Z + Zᴴ), (-(Complex.I / 2)) • (Z - Zᴴ), ?_, ?_, ?_⟩
  · change (((1 / 2 : ℂ)) • (Z + Zᴴ))ᴴ = ((1 / 2 : ℂ)) • (Z + Zᴴ)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
    have h12 : star ((1 / 2 : ℂ)) = (1 / 2 : ℂ) := by norm_num
    rw [h12]
  · change ((-(Complex.I / 2)) • (Z - Zᴴ))ᴴ = (-(Complex.I / 2)) • (Z - Zᴴ)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    have hsc : star (-(Complex.I / 2)) = Complex.I / 2 := by
      simp [Complex.conj_I]; ring
    rw [hsc]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  · ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (1 / 2 : ℂ) * (Z i j - Zᴴ i j) * hI2

/-- Sum of `ballExc` squared norms over `Λ` for ALL complex `Z : Op d q Λ`. -/
private lemma sum_hsNorm_sq_transportedBallExc_le {d q : ℕ} {Λ : Finset (Site d)}
    {D : Op d q Λ} {C_u c_u θ_u : ℝ} {U Uinv : SuperOp d q Λ}
    (hD : D.IsHermitian) (hT : IsFirstTransport D C_u c_u θ_u U Uinv)
    (s : ℕ) (Z : Op d q Λ) :
    ∑ x ∈ Λ, (hsNorm (transportedBallExc U Uinv x s Z)) ^ 2 ≤
      ((2 * s + 1) ^ d : ℝ) * ∑ x ∈ Λ, (hsNorm (transportedQ U Uinv x Z)) ^ 2 := by
  obtain ⟨A, B, hA, hB, hZ⟩ := herm_decomp Z
  let E := transportedExcitationSpace hD hT
  have hE_A := (proof_core_excitation_comparison_and_entropy_splitting.1 d Λ E s ⟨A, hA⟩).2.2
  have hE_B := (proof_core_excitation_comparison_and_entropy_splitting.1 d Λ E s ⟨B, hB⟩).2.2
  have hnorm_E : ∀ (M : Op d q Λ) (hM : M.IsHermitian), E.normSq ⟨M, hM⟩ = (hsNorm M) ^ 2 :=
    fun M _ => (hsNorm_sq M).symm
  have hLHS : ∑ x ∈ Λ, (hsNorm (transportedBallExc U Uinv x s Z)) ^ 2 =
      (∑ x ∈ Λ, E.normSq (E.ballExc x s ⟨A, hA⟩)) +
      (∑ x ∈ Λ, E.normSq (E.ballExc x s ⟨B, hB⟩)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hZ, map_add, map_smul, hsNorm_sq_add_I_smul_of_herm
      (by change (transportedBallExc U Uinv x s A)ᴴ = _; rw [← transportedBallExc_preservesHermitian hT, hA.eq])
      (by change (transportedBallExc U Uinv x s B)ᴴ = _; rw [← transportedBallExc_preservesHermitian hT, hB.eq])]
    rw [← transportedBallExc_eq_E_ballExc hD hT x s ⟨A, hA⟩,
      ← transportedBallExc_eq_E_ballExc hD hT x s ⟨B, hB⟩,
      hnorm_E _ (E.ballExc x s ⟨A, hA⟩).2, hnorm_E _ (E.ballExc x s ⟨B, hB⟩).2]
  have hRHS : ∑ x ∈ Λ, (hsNorm (transportedQ U Uinv x Z)) ^ 2 =
      E.numEnergy ⟨A, hA⟩ + E.numEnergy ⟨B, hB⟩ := by
    unfold CommutingExcitationSpace.numEnergy
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hZ, map_add, map_smul, hsNorm_sq_add_I_smul_of_herm
      (by change (transportedQ U Uinv x A)ᴴ = _; rw [← transportedQ_preservesHermitian hT, hA.eq])
      (by change (transportedQ U Uinv x B)ᴴ = _; rw [← transportedQ_preservesHermitian hT, hB.eq])]
    have hQA : (E.Q x ⟨A, hA⟩).1 = transportedQ U Uinv x A := rfl
    have hQB : (E.Q x ⟨B, hB⟩).1 = transportedQ U Uinv x B := rfl
    rw [← hQA, ← hQB, hnorm_E _ (E.Q x ⟨A, hA⟩).2, hnorm_E _ (E.Q x ⟨B, hB⟩).2]
  rw [hLHS, hRHS, mul_add]
  exact add_le_add hE_A hE_B

end BallExcAndLocalKill

/-! ### Section 3: Tail bound and single-copy Part (1) (Hermitian → all complex `Op d q Λ`) -/

section SingleCopyPart1

/-- Single-shell vacuum-killing bound for the sitewise CKG Dirichlet form:
if `ball Λ j (s_k / 2) ⊆ S ⊆ Λ`, then
`ckgDirichletSite D hj (transportedProdP U Uinv S W) ≤ M_step * exp(-2 * c_loc * s_k^{θ_u}) * ‖W‖₂²`. -/
private lemma ckgDirichletSite_prodP_le {d q r₀ : ℕ} {J : ℝ}
    {C₁₂ c₁₂ C_u c_u θ_u C_abs_u : ℝ}
    (hC₁₂ : 0 < C₁₂) (hc₁₂ : 0 < c₁₂) (hCu : 0 < C_u) (hcu : 0 < c_u)
    (hθu0 : 0 < θ_u) (hθu1 : θ_u ≤ 1)
    (habs_u : ∀ u : ℝ, 0 ≤ u → u ^ (2 * d) * Real.exp (-c_u * u ^ θ_u) ≤ C_abs_u)
    (I' : Interaction d q r₀ J) (Λ : Finset (Site d))
    {U Uinv : SuperOp d q Λ}
    (hT : IsFirstTransport (inducedHam I' Λ) C_u c_u θ_u U Uinv)
    (h12_site : ∀ (j : Site d) (hj : j ∈ Λ) (r : ℕ),
      let D := inducedHam I' Λ
      let DB := embedOp (Finset.filter_subset _ _) (inducedHam I' (ball Λ j r))
      (∀ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
        MeasureTheory.Integrable (fun p : ℝ × ℝ =>
          ckgMuDensity p * (superOpHSNorm (ckgBLin D hj u p.1 p.2)) ^ 2) ∧
        MeasureTheory.Integrable (fun p : ℝ × ℝ =>
          ckgMuDensity p * (superOpHSNorm (ckgBLin D hj u p.1 p.2 -
            ckgBLin DB hj u p.1 p.2)) ^ 2)) ∧
      (∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
        ∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin D hj u p.1 p.2)) ^ 2) ≤ C₁₂ ^ 2 ∧
      (∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
        ∫ p : ℝ × ℝ, ckgMuDensity p *
          (superOpHSNorm (ckgBLin D hj u p.1 p.2 - ckgBLin DB hj u p.1 p.2)) ^ 2) ≤
        C₁₂ ^ 2 * Real.exp (-2 * c₁₂ * (r : ℝ)))
    (j : Site d) (hj : j ∈ Λ) (S : Finset (Site d)) (hS : S ⊆ Λ)
    (s_k : ℕ) (hball_sub : ball Λ j (s_k / 2) ⊆ S) (W : Op d q Λ) :
    let c_loc : ℝ := min (c₁₂ / 4) (c_u / (2 * (4 : ℝ) ^ θ_u))
    let M_step : ℝ := 8 * C₁₂ ^ 2 * Real.exp (3 * c₁₂) +
      32 * C_u ^ 2 * C₁₂ ^ 2 * ((3 : ℝ) ^ (2 * d) * C_abs_u) * Real.exp (2 * c_u)
    ckgDirichletSite (inducedHam I' Λ) hj (transportedProdP U Uinv S W) ≤
      M_step * Real.exp (-2 * c_loc * (s_k : ℝ) ^ θ_u) * (hsNorm W) ^ 2 := by
  intro c_loc M_step
  let D := inducedHam I' Λ
  have hD_herm : D.IsHermitian := inducedHam_isHermitian I' Λ
  let r_loc : ℕ := s_k / 4
  have hsub1 : ball Λ j (r_loc + r_loc) ⊆ ball Λ j (s_k / 2) := fun z hz =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, le_trans (Finset.mem_filter.mp hz).2 (by dsimp only [r_loc]; omega)⟩
  have hnbhd_sub : nbhd Λ (ball Λ j r_loc) r_loc ⊆ S :=
    ((nbhd_ball_subset_ball Λ j r_loc r_loc).trans hsub1).trans hball_sub
  let B := ball Λ j r_loc
  have hB : B ⊆ Λ := Finset.filter_subset _ _
  have hjB : j ∈ B := Finset.mem_filter.mpr ⟨hj, by
    rw [(proof_core_lattice_and_coloring.1 d j j j).1]; exact Nat.zero_le _⟩
  let DB := embedOp hB (inducedHam I' B)
  obtain ⟨hInt, hU_bd, hCut_bd⟩ := h12_site j hj r_loc
  have hB_card : (B.card : ℝ) ≤ ((2 * r_loc + 1) ^ d : ℝ) := by
    exact_mod_cast (proof_core_lattice_and_coloring.2.2.1 d Λ j r_loc)
  let α_u : ℝ := C_u * ((2 * r_loc + 1) ^ d : ℝ) * Real.exp (-c_u * (r_loc : ℝ) ^ θ_u)
  have hpt_u : ∀ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
      ∫ p : ℝ × ℝ, ckgMuDensity p * (hsNorm (ckgB D hj u p.1 p.2 (transportedProdP U Uinv S W))) ^ 2 ≤
      (8 * (∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin D hj u p.1 p.2 - ckgBLin DB hj u p.1 p.2)) ^ 2) +
       16 * α_u ^ 2 * ((∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin D hj u p.1 p.2)) ^ 2) +
        (∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin D hj u p.1 p.2 - ckgBLin DB hj u p.1 p.2)) ^ 2))) *
        (hsNorm W) ^ 2 := by
    intro u hu
    have hi_lhs := integrable_ckgB_of_superOp hD_herm hj u (transportedProdP U Uinv S W) (hInt u hu).1
    let fu : ℝ × ℝ → ℝ := fun p => ckgMuDensity p * (superOpHSNorm (ckgBLin D hj u p.1 p.2)) ^ 2
    let fd : ℝ × ℝ → ℝ := fun p => ckgMuDensity p * (superOpHSNorm (ckgBLin D hj u p.1 p.2 - ckgBLin DB hj u p.1 p.2)) ^ 2
    have hfu : MeasureTheory.Integrable fu := (hInt u hu).1
    have hfd : MeasureTheory.Integrable fd := (hInt u hu).2
    have hfud : MeasureTheory.Integrable (fun p => fu p + fd p) := hfu.add hfd
    have hsum_int : MeasureTheory.Integrable (fun p => (8 * fd p + 16 * α_u ^ 2 * (fu p + fd p)) * (hsNorm W) ^ 2) :=
      ((hfd.const_mul 8).add (hfud.const_mul (16 * α_u ^ 2))).mul_const _
    have hmono : ∫ p : ℝ × ℝ, ckgMuDensity p *
          (hsNorm (ckgB D hj u p.1 p.2 (transportedProdP U Uinv S W))) ^ 2 ≤
        ∫ p : ℝ × ℝ, (8 * fd p + 16 * α_u ^ 2 * (fu p + fd p)) * (hsNorm W) ^ 2 := by
      refine MeasureTheory.integral_mono hi_lhs hsum_int fun p => ?_
      have hkill := hsNorm_local_kill_prodP_le hB hS hnbhd_sub hT
        (ckgBCoupling_gibbsPurif_eq_zero hD_herm (onSitePauli hj u) p.1 p.2)
        (superOpSupportedIn_ckgBLin_embedOp hB (inducedHam_isHermitian I' B) hjB u p.1 p.2) W
      have hΦ₀_norm : superOpHSNorm (ckgBLin DB hj u p.1 p.2) ≤
          superOpHSNorm (ckgBLin D hj u p.1 p.2) +
          superOpHSNorm (ckgBLin D hj u p.1 p.2 - ckgBLin DB hj u p.1 p.2) := by
        have heq : ckgBLin DB hj u p.1 p.2 =
            ckgBLin D hj u p.1 p.2 - (ckgBLin D hj u p.1 p.2 - ckgBLin DB hj u p.1 p.2) := by abel
        conv_lhs => rw [heq]
        exact superOpHSNorm_sub_le _ _
      set d_n := superOpHSNorm (ckgBLin D hj u p.1 p.2 - ckgBLin DB hj u p.1 p.2)
      set f_n := superOpHSNorm (ckgBLin D hj u p.1 p.2)
      have hstep : hsNorm (ckgB D hj u p.1 p.2 (transportedProdP U Uinv S W)) ≤
          2 * (d_n + α_u * (f_n + d_n)) * hsNorm W := by
        refine le_trans hkill (mul_le_mul_of_nonneg_right ?_ (hsNorm_nonneg_mat W))
        apply mul_le_mul_of_nonneg_left _ zero_le_two
        apply add_le_add le_rfl
        have hmul1 : C_u * (B.card : ℝ) * superOpHSNorm (ckgBLin DB hj u p.1 p.2) *
            Real.exp (-c_u * (r_loc : ℝ) ^ θ_u) =
            (C_u * (B.card : ℝ) * Real.exp (-c_u * (r_loc : ℝ) ^ θ_u)) *
              superOpHSNorm (ckgBLin DB hj u p.1 p.2) := by ring
        rw [hmul1]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_card hCu.le)
          (Real.exp_pos _).le) hΦ₀_norm (superOpHSNorm_nonneg _) (by positivity)
      have hsq := pow_le_pow_left₀ (hsNorm_nonneg_mat _) hstep 2
      have halg : (2 * (d_n + α_u * (f_n + d_n)) * hsNorm W) ^ 2 ≤
          (8 * d_n ^ 2 + 16 * α_u ^ 2 * (f_n ^ 2 + d_n ^ 2)) * (hsNorm W) ^ 2 := by
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        have h1 : (d_n + α_u * (f_n + d_n)) ^ 2 ≤ 2 * d_n ^ 2 + 2 * (α_u * (f_n + d_n)) ^ 2 := by
          nlinarith [sq_nonneg (d_n - α_u * (f_n + d_n))]
        have h2 : (f_n + d_n) ^ 2 ≤ 2 * f_n ^ 2 + 2 * d_n ^ 2 := by
          nlinarith [sq_nonneg (f_n - d_n)]
        have h3 : (α_u * (f_n + d_n)) ^ 2 ≤ α_u ^ 2 * (2 * f_n ^ 2 + 2 * d_n ^ 2) := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        nlinarith
      have hcomb := le_trans hsq halg
      have hmu := (ckgMuDensity_pos p).le
      dsimp only [fu, fd]
      calc ckgMuDensity p * (hsNorm (ckgB D hj u p.1 p.2 (transportedProdP U Uinv S W))) ^ 2
          ≤ ckgMuDensity p * ((8 * d_n ^ 2 + 16 * α_u ^ 2 * (f_n ^ 2 + d_n ^ 2)) * (hsNorm W) ^ 2) :=
            mul_le_mul_of_nonneg_left hcomb hmu
        _ = _ := by ring
    have hrhs_eq : ∫ p : ℝ × ℝ, (8 * fd p + 16 * α_u ^ 2 * (fu p + fd p)) * (hsNorm W) ^ 2 =
        (8 * (∫ p, fd p) + 16 * α_u ^ 2 * ((∫ p, fu p) + (∫ p, fd p))) * (hsNorm W) ^ 2 := by
      rw [MeasureTheory.integral_mul_const,
        MeasureTheory.integral_add (hfd.const_mul 8) (hfud.const_mul (16 * α_u ^ 2)),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_add hfu hfd]
    rwa [hrhs_eq] at hmono
  have hsum_bd : ckgDirichletSite D hj (transportedProdP U Uinv S W) ≤
      (8 * (C₁₂ ^ 2 * Real.exp (-2 * c₁₂ * (r_loc : ℝ))) +
       16 * α_u ^ 2 * (C₁₂ ^ 2 + C₁₂ ^ 2 * Real.exp (-2 * c₁₂ * (r_loc : ℝ)))) *
        (hsNorm W) ^ 2 := by
    unfold ckgDirichletSite
    refine le_trans (Finset.sum_le_sum hpt_u) ?_
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
    exact add_le_add (mul_le_mul_of_nonneg_left hCut_bd (by norm_num))
      (mul_le_mul_of_nonneg_left (add_le_add hU_bd hCut_bd) (by positivity))
  have hr_ge : (s_k : ℝ) / 4 - 1 ≤ (r_loc : ℝ) := by
    have hdiv : s_k < 4 * (r_loc + 1) := by dsimp only [r_loc]; omega
    have hdivR : (s_k : ℝ) < 4 * ((r_loc : ℝ) + 1) := by exact_mod_cast hdiv
    linarith
  have hexp_12 : Real.exp (-2 * c₁₂ * (r_loc : ℝ)) ≤
      Real.exp (3 * c₁₂) * Real.exp (-2 * c_loc * (s_k : ℝ) ^ θ_u) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hcl : c_loc ≤ c₁₂ / 4 := min_le_left _ _
    have hrp := rpow_le_add_one hθu0 hθu1 (Nat.cast_nonneg s_k)
    have h1 : -2 * c₁₂ * (r_loc : ℝ) ≤ -2 * c₁₂ * ((s_k : ℝ) / 4 - 1) := by nlinarith
    have h3 : c_loc * (s_k : ℝ) ^ θ_u ≤ (c₁₂ / 4) * ((s_k : ℝ) + 1) :=
      mul_le_mul hcl hrp (Real.rpow_nonneg (Nat.cast_nonneg s_k) θ_u) (by positivity)
    linarith
  have hα_sq_le : α_u ^ 2 ≤ C_u ^ 2 * ((3 : ℝ) ^ (2 * d) * C_abs_u) * Real.exp (2 * c_u) *
      Real.exp (-2 * c_loc * (s_k : ℝ) ^ θ_u) := by
    dsimp only [α_u]
    rw [mul_pow, mul_pow, ← pow_mul, ← Real.exp_nat_mul]
    have hpoly : ((2 * r_loc + 1) ^ (d * 2) : ℝ) ≤
        (3 : ℝ) ^ (2 * d) * (1 + (r_loc : ℝ)) ^ (2 * d) := by
      rw [mul_comm d 2, ← mul_pow]
      have h1 : (2 * (r_loc : ℝ) + 1) ≤ 3 * (1 + (r_loc : ℝ)) := by linarith [Nat.cast_nonneg (α := ℝ) r_loc]
      calc ((2 * r_loc + 1) ^ (2 * d) : ℝ) = (2 * (r_loc : ℝ) + 1) ^ (2 * d) := rfl
        _ ≤ (3 * (1 + (r_loc : ℝ))) ^ (2 * d) := pow_le_pow_left₀ (by positivity) h1 (2 * d)
    have hsplit_exp : Real.exp (↑2 * (-c_u * (r_loc : ℝ) ^ θ_u)) =
        Real.exp (-c_u * (r_loc : ℝ) ^ θ_u) * Real.exp (-c_u * (r_loc : ℝ) ^ θ_u) := by
      rw [← Real.exp_add]; congr 1; ring
    have hrp1 := nat_add_one_rpow_le hθu0 hθu1 r_loc
    have habs_r : (1 + (r_loc : ℝ)) ^ (2 * d) * Real.exp (-c_u * (r_loc : ℝ) ^ θ_u) ≤
        C_abs_u * Real.exp c_u := by
      have hexp_shift : Real.exp (-c_u * (r_loc : ℝ) ^ θ_u) ≤
          Real.exp c_u * Real.exp (-c_u * (1 + (r_loc : ℝ)) ^ θ_u) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
      calc (1 + (r_loc : ℝ)) ^ (2 * d) * Real.exp (-c_u * (r_loc : ℝ) ^ θ_u)
          ≤ (1 + (r_loc : ℝ)) ^ (2 * d) * (Real.exp c_u * Real.exp (-c_u * (1 + (r_loc : ℝ)) ^ θ_u)) :=
            mul_le_mul_of_nonneg_left hexp_shift (by positivity)
        _ = ((1 + (r_loc : ℝ)) ^ (2 * d) * Real.exp (-c_u * (1 + (r_loc : ℝ)) ^ θ_u)) * Real.exp c_u := by ring
        _ ≤ C_abs_u * Real.exp c_u :=
            mul_le_mul_of_nonneg_right (habs_u (1 + (r_loc : ℝ)) (by positivity)) (Real.exp_pos _).le
    have hexp_cu : Real.exp (-c_u * (r_loc : ℝ) ^ θ_u) ≤
        Real.exp c_u * Real.exp (-2 * c_loc * (s_k : ℝ) ^ θ_u) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hcl2 : 2 * c_loc ≤ c_u / (4 : ℝ) ^ θ_u := by
        have h := min_le_right (c₁₂ / 4) (c_u / (2 * (4 : ℝ) ^ θ_u))
        have h4 : (0 : ℝ) < (4 : ℝ) ^ θ_u := Real.rpow_pos_of_pos (by norm_num) _
        rw [le_div_iff₀ h4]
        have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (4 : ℝ) ^ θ_u)).mp h
        linarith
      have hsk_r : ((s_k : ℝ) / 4) ^ θ_u ≤ (r_loc : ℝ) ^ θ_u + 1 := by
        have h1 : (s_k : ℝ) / 4 ≤ 1 + (r_loc : ℝ) := by linarith
        exact le_trans (Real.rpow_le_rpow (by positivity) h1 hθu0.le) hrp1
      rw [Real.div_rpow (Nat.cast_nonneg _) (by norm_num)] at hsk_r
      have hmul_cu : (c_u / (4 : ℝ) ^ θ_u) * (s_k : ℝ) ^ θ_u ≤ c_u * ((r_loc : ℝ) ^ θ_u + 1) := by
        rw [show (c_u / (4 : ℝ) ^ θ_u) * (s_k : ℝ) ^ θ_u = c_u * ((s_k : ℝ) ^ θ_u / (4 : ℝ) ^ θ_u) by ring]
        exact mul_le_mul_of_nonneg_left hsk_r hcu.le
      have hcl_sk : (2 * c_loc) * (s_k : ℝ) ^ θ_u ≤ (c_u / (4 : ℝ) ^ θ_u) * (s_k : ℝ) ^ θ_u :=
        mul_le_mul_of_nonneg_right hcl2 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      linarith
    have hC_abs_u_nn : 0 ≤ C_abs_u := by
      have h0 := habs_u 0 le_rfl
      have hnn : 0 ≤ (0 : ℝ) ^ (2 * d) * Real.exp (-c_u * (0 : ℝ) ^ θ_u) := by positivity
      linarith
    have hexp2c : Real.exp c_u * Real.exp c_u = Real.exp (2 * c_u) := by
      rw [← Real.exp_add]; congr 1; ring
    calc C_u ^ 2 * ((2 * r_loc + 1) ^ (d * 2) : ℝ) * Real.exp (↑2 * (-c_u * (r_loc : ℝ) ^ θ_u))
        ≤ C_u ^ 2 * ((3 : ℝ) ^ (2 * d) * (1 + (r_loc : ℝ)) ^ (2 * d)) *
            (Real.exp (-c_u * (r_loc : ℝ) ^ θ_u) * Real.exp (-c_u * (r_loc : ℝ) ^ θ_u)) := by
          rw [hsplit_exp]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly (sq_nonneg _)) (by positivity)
      _ = C_u ^ 2 * (3 : ℝ) ^ (2 * d) *
            ((1 + (r_loc : ℝ)) ^ (2 * d) * Real.exp (-c_u * (r_loc : ℝ) ^ θ_u)) *
            Real.exp (-c_u * (r_loc : ℝ) ^ θ_u) := by ring
      _ ≤ C_u ^ 2 * (3 : ℝ) ^ (2 * d) * (C_abs_u * Real.exp c_u) *
            (Real.exp c_u * Real.exp (-2 * c_loc * (s_k : ℝ) ^ θ_u)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left habs_r (by positivity)) hexp_cu
            (Real.exp_pos _).le (by positivity)
      _ = C_u ^ 2 * ((3 : ℝ) ^ (2 * d) * C_abs_u) * (Real.exp c_u * Real.exp c_u) *
            Real.exp (-2 * c_loc * (s_k : ℝ) ^ θ_u) := by ring
      _ = _ := by rw [hexp2c]
  have hexp_le1 : Real.exp (-2 * c₁₂ * (r_loc : ℝ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [Nat.cast_nonneg (α := ℝ) r_loc]
  refine le_trans hsum_bd (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have h1 : 8 * (C₁₂ ^ 2 * Real.exp (-2 * c₁₂ * (r_loc : ℝ))) ≤
      8 * C₁₂ ^ 2 * Real.exp (3 * c₁₂) * Real.exp (-2 * c_loc * (s_k : ℝ) ^ θ_u) := by
    have := mul_le_mul_of_nonneg_left hexp_12 (by positivity : (0 : ℝ) ≤ 8 * C₁₂ ^ 2)
    linarith
  have h2 : 16 * α_u ^ 2 * (C₁₂ ^ 2 + C₁₂ ^ 2 * Real.exp (-2 * c₁₂ * (r_loc : ℝ))) ≤
      32 * C_u ^ 2 * C₁₂ ^ 2 * ((3 : ℝ) ^ (2 * d) * C_abs_u) * Real.exp (2 * c_u) *
        Real.exp (-2 * c_loc * (s_k : ℝ) ^ θ_u) := by
    have hC_sum : C₁₂ ^ 2 + C₁₂ ^ 2 * Real.exp (-2 * c₁₂ * (r_loc : ℝ)) ≤ 2 * C₁₂ ^ 2 := by
      nlinarith [sq_nonneg C₁₂]
    calc 16 * α_u ^ 2 * (C₁₂ ^ 2 + C₁₂ ^ 2 * Real.exp (-2 * c₁₂ * (r_loc : ℝ)))
        ≤ 16 * α_u ^ 2 * (2 * C₁₂ ^ 2) := mul_le_mul_of_nonneg_left hC_sum (by positivity)
      _ = 32 * C₁₂ ^ 2 * α_u ^ 2 := by ring
      _ ≤ 32 * C₁₂ ^ 2 * (C_u ^ 2 * ((3 : ℝ) ^ (2 * d) * C_abs_u) * Real.exp (2 * c_u) *
            Real.exp (-2 * c_loc * (s_k : ℝ) ^ θ_u)) :=
          mul_le_mul_of_nonneg_left hα_sq_le (by positivity)
      _ = _ := by ring
  dsimp only [M_step]; linarith

/-- Dyadic tail bound hypothesis for `two_scale_excitation_comparison` on `transportedExcitationSpace`. -/
private lemma ckg_tail_bound_on_space {d q r₀ : ℕ} {J : ℝ}
    {C₁₂ c₁₂ C_u c_u θ_u C_abs_u C_abs_s : ℝ}
    (hC₁₂ : 0 < C₁₂) (hc₁₂ : 0 < c₁₂) (hCu : 0 < C_u) (hcu : 0 < c_u)
    (hθu0 : 0 < θ_u) (hθu1 : θ_u ≤ 1)
    (habs_u : ∀ u : ℝ, 0 ≤ u → u ^ (2 * d) * Real.exp (-c_u * u ^ θ_u) ≤ C_abs_u)
    (habs_s : ∀ u : ℝ, 0 ≤ u →
      u ^ (d + 1) * Real.exp (-min (c₁₂ / 4) (c_u / (2 * (4 : ℝ) ^ θ_u)) * u ^ θ_u) ≤ C_abs_s)
    (I' : Interaction d q r₀ J) (Λ : Finset (Site d))
    {U Uinv : SuperOp d q Λ}
    (hT : IsFirstTransport (inducedHam I' Λ) C_u c_u θ_u U Uinv)
    (h12_site : ∀ (j : Site d) (hj : j ∈ Λ) (r : ℕ),
      let D := inducedHam I' Λ
      let DB := embedOp (Finset.filter_subset _ _) (inducedHam I' (ball Λ j r))
      (∀ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
        MeasureTheory.Integrable (fun p : ℝ × ℝ =>
          ckgMuDensity p * (superOpHSNorm (ckgBLin D hj u p.1 p.2)) ^ 2) ∧
        MeasureTheory.Integrable (fun p : ℝ × ℝ =>
          ckgMuDensity p * (superOpHSNorm (ckgBLin D hj u p.1 p.2 -
            ckgBLin DB hj u p.1 p.2)) ^ 2)) ∧
      (∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
        ∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin D hj u p.1 p.2)) ^ 2) ≤ C₁₂ ^ 2 ∧
      (∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
        ∫ p : ℝ × ℝ, ckgMuDensity p *
          (superOpHSNorm (ckgBLin D hj u p.1 p.2 - ckgBLin DB hj u p.1 p.2)) ^ 2) ≤
        C₁₂ ^ 2 * Real.exp (-2 * c₁₂ * (r : ℝ))) :
    let c_loc : ℝ := min (c₁₂ / 4) (c_u / (2 * (4 : ℝ) ^ θ_u))
    let M_step : ℝ := 8 * C₁₂ ^ 2 * Real.exp (3 * c₁₂) +
      32 * C_u ^ 2 * C₁₂ ^ 2 * ((3 : ℝ) ^ (2 * d) * C_abs_u) * Real.exp (2 * c_u)
    let δ : ℝ := (2 : ℝ) ^ θ_u - 1
    let G_geom : ℝ := (1 - Real.exp (-c_loc * δ))⁻¹
    let C_tail : ℝ := max 2 (max (C₁₂ ^ 2) (2 * (2 * (5 : ℝ) ^ d * M_step * C_abs_s * G_geom)))
    let E := transportedExcitationSpace (inducedHam_isHermitian I' Λ) hT
    let eSite : Site d → E.V → ℝ := fun j v => if hj : j ∈ Λ then ckgDirichletSite (inducedHam I' Λ) hj v.1 else 0
    ∀ (R s : ℕ), 2 * R ≤ s → ∀ v : E.V,
      ∑ x ∈ Λ, ∑ j ∈ ball Λ x R, eSite j (E.ballExc x s v) ≤
        C_tail * ((2 * R + 1) ^ d : ℝ) *
          ((∑ j ∈ Λ, eSite j v) +
            Real.exp (-c_loc * (s : ℝ) ^ θ_u) * E.numEnergy v) := by
  intro c_loc M_step δ G_geom C_tail E eSite R s h2Rs v
  let D := inducedHam I' Λ
  have hD_herm : D.IsHermitian := inducedHam_isHermitian I' Λ
  have hc_loc : 0 < c_loc := lt_min (by positivity) (by positivity)
  have hC_abs_u_nn : 0 ≤ C_abs_u := by
    have h0 := habs_u 0 le_rfl; have : 0 ≤ (0 : ℝ) ^ (2 * d) * Real.exp (-c_u * (0 : ℝ) ^ θ_u) := by positivity
    linarith
  have hM_step_nn : 0 ≤ M_step := by positivity
  have hδ_pos : 0 < δ := by
    have h1 : (1 : ℝ) < (2 : ℝ) ^ θ_u := Real.one_lt_rpow (by norm_num) hθu0
    dsimp only [δ]; linarith
  have hq_lt1 : Real.exp (-c_loc * δ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hC_abs_s_nn : 0 ≤ C_abs_s := by
    have h0 := habs_s 0 le_rfl; have : 0 ≤ (0 : ℝ) ^ (d + 1) * Real.exp (-c_loc * (0 : ℝ) ^ θ_u) := by positivity
    linarith
  have hG_pos : 0 < G_geom := inv_pos.mpr (by linarith)
  have he_nn : ∀ j (w : E.V), 0 ≤ eSite j w := fun j w => by
    dsimp only [eSite]; split_ifs with hj
    · exact ckgDirichletSite_nonneg D hj w.1
    · exact le_rfl
  have hE_sum_nn : 0 ≤ ∑ j ∈ Λ, eSite j v := Finset.sum_nonneg fun j _ => he_nn j v
  have hN_nn : 0 ≤ E.numEnergy v := Finset.sum_nonneg fun j _ => E.inner_nonneg _
  have h12_unif_Y : ∀ (j : Site d) (hj : j ∈ Λ) (Z : Op d q Λ),
      ckgDirichletSite D hj Z ≤ C₁₂ ^ 2 * (hsNorm Z) ^ 2 := by
    intro j hj Z
    obtain ⟨hInt, hU_bd, _⟩ := h12_site j hj 0
    unfold ckgDirichletSite
    calc ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
            ∫ p : ℝ × ℝ, ckgMuDensity p * (hsNorm (ckgB D hj u p.1 p.2 Z)) ^ 2
        ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
            ∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin D hj u p.1 p.2)) ^ 2 * (hsNorm Z) ^ 2 := by
          refine Finset.sum_le_sum fun u hu => MeasureTheory.integral_mono
            (integrable_ckgB_of_superOp hD_herm hj u Z (hInt u hu).1)
            ((hInt u hu).1.mul_const _) (fun p => ?_)
          have hle : (hsNorm (ckgB D hj u p.1 p.2 Z)) ^ 2 ≤
              (superOpHSNorm (ckgBLin D hj u p.1 p.2)) ^ 2 * (hsNorm Z) ^ 2 := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (hsNorm_nonneg_mat _) (hsNorm_apply_le _ Z) 2
          calc ckgMuDensity p * (hsNorm (ckgB D hj u p.1 p.2 Z)) ^ 2
              ≤ ckgMuDensity p * ((superOpHSNorm (ckgBLin D hj u p.1 p.2)) ^ 2 * (hsNorm Z) ^ 2) :=
                mul_le_mul_of_nonneg_left hle (ckgMuDensity_pos p).le
            _ = _ := by ring
      _ = (∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
            ∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin D hj u p.1 p.2)) ^ 2) *
            (hsNorm Z) ^ 2 := by
          simp_rw [MeasureTheory.integral_mul_const, Finset.sum_mul]
      _ ≤ C₁₂ ^ 2 * (hsNorm Z) ^ 2 := mul_le_mul_of_nonneg_right hU_bd (sq_nonneg _)
  by_cases hs0 : s = 0
  · have hR0 : R = 0 := by omega
    subst hs0; subst hR0
    simp only [Nat.cast_zero, Real.zero_rpow hθu0.ne', mul_zero, zero_add, Real.exp_zero,
      one_mul, one_pow, mul_one]
    have hball0 := (proof_core_excitation_comparison_and_entropy_splitting.1 d Λ E 0 v).2.2
    have hball0' : ∑ x ∈ Λ, E.normSq (E.ballExc x 0 v) ≤ E.numEnergy v := by
      simpa using hball0
    calc ∑ x ∈ Λ, ∑ j ∈ ball Λ x 0, eSite j (E.ballExc x 0 v)
        = ∑ x ∈ Λ, eSite x (E.ballExc x 0 v) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hb0 : ball Λ x 0 = {x} := by
            ext z; simp only [ball, Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨_, hd⟩
              exact ((proof_core_lattice_and_coloring.1 d x z z).2.2.2.mp (Nat.eq_zero_of_le_zero hd)).symm
            · rintro rfl; exact ⟨hx, by rw [(proof_core_lattice_and_coloring.1 d z z z).1]⟩
          rw [hb0, Finset.sum_singleton]
      _ ≤ ∑ x ∈ Λ, C₁₂ ^ 2 * E.normSq (E.ballExc x 0 v) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have heq : eSite x (E.ballExc x 0 v) = ckgDirichletSite D hx (E.ballExc x 0 v).1 := by
            dsimp only [eSite]; split_ifs; rfl
          rw [heq]
          have hns : (hsNorm (E.ballExc x 0 v).1) ^ 2 = E.normSq (E.ballExc x 0 v) :=
            hsNorm_sq (E.ballExc x 0 v).1
          rw [← hns]
          exact h12_unif_Y x hx (E.ballExc x 0 v).1
      _ = C₁₂ ^ 2 * ∑ x ∈ Λ, E.normSq (E.ballExc x 0 v) := (Finset.mul_sum ..).symm
      _ ≤ C₁₂ ^ 2 * E.numEnergy v := mul_le_mul_of_nonneg_left hball0' (sq_nonneg _)
      _ ≤ C_tail * ((∑ j ∈ Λ, eSite j v) + E.numEnergy v) := by
          have hC1 : C₁₂ ^ 2 ≤ C_tail := le_trans (le_max_left _ _) (le_max_right _ _)
          nlinarith
  · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
    let K : ℕ := diam Λ + 1
    have hK_diam : diam Λ ≤ 2 ^ K * s := by
      have h1 : diam Λ < 2 ^ K := lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
      have h2 : 2 ^ K ≤ 2 ^ K * s := Nat.le_mul_of_pos_right _ hs1
      omega
    have hterm_xj : ∀ x ∈ Λ, ∀ j ∈ ball Λ x R,
        eSite j (E.ballExc x s v) ≤
          2 * eSite j v +
          2 * ∑ k ∈ Finset.range K, (2 : ℝ) ^ (k + 1) * M_step *
            Real.exp (-2 * c_loc * ((2 ^ k * s : ℕ) : ℝ) ^ θ_u) *
            E.normSq (E.ballExc x (2 ^ (k + 1) * s) v) := by
      intro x hx j hjB
      have hj : j ∈ Λ := (Finset.mem_filter.mp hjB).1
      have hxj : l1Dist x j ≤ R := (Finset.mem_filter.mp hjB).2
      have he1 : eSite j (E.ballExc x s v) = ckgDirichletSite D hj (E.ballExc x s v).1 := by
        dsimp only [eSite]; split_ifs; rfl
      have he2 : eSite j v = ckgDirichletSite D hj v.1 := by
        dsimp only [eSite]; split_ifs; rfl
      rw [he1, he2, transportedBallExc_eq_E_ballExc hD_herm hT x s v]
      unfold transportedBallExc
      simp only [LinearMap.sub_apply, LinearMap.id_apply]
      have htri2 : ckgDirichletSite D hj (v.1 - transportedProdP U Uinv (ball Λ x s) v.1) ≤
          2 * ckgDirichletSite D hj v.1 +
          2 * ckgDirichletSite D hj (transportedProdP U Uinv (ball Λ x s) v.1) := by
        obtain ⟨hInt, _, _⟩ := h12_site j hj 0
        unfold ckgDirichletSite
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun u hu => ?_
        have hi0 := integrable_ckgB_of_superOp hD_herm hj u (v.1 - transportedProdP U Uinv (ball Λ x s) v.1) (hInt u hu).1
        have hi1 := integrable_ckgB_of_superOp hD_herm hj u v.1 (hInt u hu).1
        have hi2 := integrable_ckgB_of_superOp hD_herm hj u (transportedProdP U Uinv (ball Λ x s) v.1) (hInt u hu).1
        rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
          ← MeasureTheory.integral_add (hi1.const_mul 2) (hi2.const_mul 2)]
        refine MeasureTheory.integral_mono hi0 ((hi1.const_mul 2).add (hi2.const_mul 2)) fun p => ?_
        dsimp only
        have hsub_eq : ckgB D hj u p.1 p.2 (v.1 - transportedProdP U Uinv (ball Λ x s) v.1) =
            ckgB D hj u p.1 p.2 v.1 - ckgB D hj u p.1 p.2 (transportedProdP U Uinv (ball Λ x s) v.1) :=
          map_sub (ckgBLin D hj u p.1 p.2) _ _
        rw [hsub_eq]
        have h1 := hsNorm_sub_le (ckgB D hj u p.1 p.2 v.1)
          (ckgB D hj u p.1 p.2 (transportedProdP U Uinv (ball Λ x s) v.1))
        have h2 : (hsNorm (ckgB D hj u p.1 p.2 v.1 -
            ckgB D hj u p.1 p.2 (transportedProdP U Uinv (ball Λ x s) v.1))) ^ 2 ≤
            2 * (hsNorm (ckgB D hj u p.1 p.2 v.1)) ^ 2 +
            2 * (hsNorm (ckgB D hj u p.1 p.2 (transportedProdP U Uinv (ball Λ x s) v.1))) ^ 2 := by
          nlinarith [hsNorm_nonneg_mat (ckgB D hj u p.1 p.2 v.1 -
              ckgB D hj u p.1 p.2 (transportedProdP U Uinv (ball Λ x s) v.1)),
            sq_nonneg (hsNorm (ckgB D hj u p.1 p.2 v.1) -
              hsNorm (ckgB D hj u p.1 p.2 (transportedProdP U Uinv (ball Λ x s) v.1)))]
        have hmu := (ckgMuDensity_pos p).le
        nlinarith
      refine le_trans htri2 (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ zero_le_two))
      let term : ℕ → Op d q Λ := fun k =>
        transportedProdP U Uinv (ball Λ x (2 ^ k * s)) (transportedBallExc U Uinv x (2 ^ (k + 1) * s) v.1)
      have htele : transportedProdP U Uinv (ball Λ x s) v.1 - transportedProdP U Uinv Λ v.1 =
          ∑ k ∈ Finset.range K, term k := by
        have hterm_eq : ∀ k : ℕ, term k =
            transportedProdP U Uinv (ball Λ x (2 ^ k * s)) v.1 -
            transportedProdP U Uinv (ball Λ x (2 ^ (k + 1) * s)) v.1 := fun k => by
          dsimp only [term, transportedBallExc]
          simp only [LinearMap.sub_apply, LinearMap.id_apply]
          have hsub : ball Λ x (2 ^ k * s) ⊆ ball Λ x (2 ^ (k + 1) * s) := fun z hz => by
            refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
              le_trans (Finset.mem_filter.mp hz).2 ?_⟩
            exact Nat.mul_le_mul_right s (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))
          exact (transportedProdP_sub_eq hT hsub v.1).symm
        simp_rw [hterm_eq]
        rw [Finset.sum_range_sub' (fun k => transportedProdP U Uinv (ball Λ x (2 ^ k * s)) v.1) K]
        simp only [pow_zero, one_mul, ball_eq_univ_of_diam_le hx hK_diam]
      have hcs_dir : ckgDirichletSite D hj (transportedProdP U Uinv (ball Λ x s) v.1) ≤
          ∑ k ∈ Finset.range K, (2 : ℝ) ^ (k + 1) * ckgDirichletSite D hj (term k) := by
        obtain ⟨hInt, _, _⟩ := h12_site j hj 0
        unfold ckgDirichletSite
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun u hu => ?_
        have hi_lhs := integrable_ckgB_of_superOp hD_herm hj u (transportedProdP U Uinv (ball Λ x s) v.1) (hInt u hu).1
        have hi_k : ∀ k ∈ Finset.range K, MeasureTheory.Integrable (fun p : ℝ × ℝ =>
            (2 : ℝ) ^ (k + 1) * (ckgMuDensity p * (hsNorm (ckgB D hj u p.1 p.2 (term k))) ^ 2)) :=
          fun k _ => (integrable_ckgB_of_superOp hD_herm hj u (term k) (hInt u hu).1).const_mul _
        have hrhs_eq : ∑ k ∈ Finset.range K, (2 : ℝ) ^ (k + 1) *
              ∫ p : ℝ × ℝ, ckgMuDensity p * (hsNorm (ckgB D hj u p.1 p.2 (term k))) ^ 2 =
            ∫ p : ℝ × ℝ, ∑ k ∈ Finset.range K, (2 : ℝ) ^ (k + 1) *
              (ckgMuDensity p * (hsNorm (ckgB D hj u p.1 p.2 (term k))) ^ 2) := by
          rw [MeasureTheory.integral_finsetSum _ hi_k]
          refine Finset.sum_congr rfl fun k _ => (MeasureTheory.integral_const_mul ..).symm
        rw [hrhs_eq]
        refine MeasureTheory.integral_mono hi_lhs (MeasureTheory.integrable_finsetSum _ hi_k) fun p => ?_
        have hB_eq : ckgB D hj u p.1 p.2 (transportedProdP U Uinv (ball Λ x s) v.1) =
            ∑ k ∈ Finset.range K, ckgB D hj u p.1 p.2 (term k) := by
          have h0 : ckgBLin D hj u p.1 p.2 (transportedProdP U Uinv Λ v.1) = 0 :=
            apply_transportedProdP_univ_eq_zero hT
              (ckgBCoupling_gibbsPurif_eq_zero hD_herm (onSitePauli hj u) p.1 p.2) v.1
          change ckgBLin D hj u p.1 p.2 (transportedProdP U Uinv (ball Λ x s) v.1) =
            ∑ k ∈ Finset.range K, ckgBLin D hj u p.1 p.2 (term k)
          rw [← map_sum, ← htele, map_sub, h0, sub_zero]
        rw [hB_eq]
        have htri_sum : ∀ (S_f : Finset ℕ) (f : ℕ → Op d q Λ),
            hsNorm (∑ k ∈ S_f, f k) ≤ ∑ k ∈ S_f, hsNorm (f k) := by
          intro S_f f
          induction S_f using Finset.induction_on with
          | empty => simp [hsNorm_zero]
          | insert a S_f ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            exact le_trans (hsNorm_add_le _ _) (add_le_add le_rfl ih)
        have hnorm_sum := htri_sum (Finset.range K) (fun k => ckgB D hj u p.1 p.2 (term k))
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range K)
          (fun k => Real.sqrt (((2 : ℝ) ^ (k + 1))⁻¹))
          (fun k => Real.sqrt ((2 : ℝ) ^ (k + 1)) * hsNorm (ckgB D hj u p.1 p.2 (term k)))
        have hlhs_cs : (∑ k ∈ Finset.range K, hsNorm (ckgB D hj u p.1 p.2 (term k))) ^ 2 ≤
            (∑ k ∈ Finset.range K, ((2 : ℝ) ^ (k + 1))⁻¹) *
            (∑ k ∈ Finset.range K, (2 : ℝ) ^ (k + 1) * (hsNorm (ckgB D hj u p.1 p.2 (term k))) ^ 2) := by
          have hrew1 : ∀ k ∈ Finset.range K,
              Real.sqrt (((2 : ℝ) ^ (k + 1))⁻¹) *
                (Real.sqrt ((2 : ℝ) ^ (k + 1)) * hsNorm (ckgB D hj u p.1 p.2 (term k))) =
              hsNorm (ckgB D hj u p.1 p.2 (term k)) := fun k _ => by
            rw [← mul_assoc, ← Real.sqrt_mul (by positivity), inv_mul_cancel₀ (by positivity),
              Real.sqrt_one, one_mul]
          have hrew2 : ∀ k ∈ Finset.range K,
              (Real.sqrt (((2 : ℝ) ^ (k + 1))⁻¹)) ^ 2 = ((2 : ℝ) ^ (k + 1))⁻¹ := fun k _ =>
            Real.sq_sqrt (by positivity)
          have hrew3 : ∀ k ∈ Finset.range K,
              (Real.sqrt ((2 : ℝ) ^ (k + 1)) * hsNorm (ckgB D hj u p.1 p.2 (term k))) ^ 2 =
              (2 : ℝ) ^ (k + 1) * (hsNorm (ckgB D hj u p.1 p.2 (term k))) ^ 2 := fun k _ => by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
          rw [Finset.sum_congr rfl hrew1, Finset.sum_congr rfl hrew2, Finset.sum_congr rfl hrew3] at hcs
          exact hcs
        have hgeom_le1 : ∑ k ∈ Finset.range K, ((2 : ℝ) ^ (k + 1))⁻¹ ≤ 1 := by
          have hrew : ∀ k : ℕ, ((2 : ℝ) ^ (k + 1))⁻¹ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := fun k => by
            rw [pow_succ', mul_inv, one_div, inv_pow]
          simp_rw [hrew, ← Finset.mul_sum]
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          have hnn : 0 ≤ (1 / 2 : ℝ) ^ K := by positivity
          have heq : (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ K - 1) / ((1 / 2 : ℝ) - 1)) = 1 - (1 / 2 : ℝ) ^ K := by ring
          linarith
        have hsq_final : (hsNorm (∑ k ∈ Finset.range K, ckgB D hj u p.1 p.2 (term k))) ^ 2 ≤
            ∑ k ∈ Finset.range K, (2 : ℝ) ^ (k + 1) * (hsNorm (ckgB D hj u p.1 p.2 (term k))) ^ 2 := by
          calc (hsNorm (∑ k ∈ Finset.range K, ckgB D hj u p.1 p.2 (term k))) ^ 2
              ≤ (∑ k ∈ Finset.range K, hsNorm (ckgB D hj u p.1 p.2 (term k))) ^ 2 :=
                pow_le_pow_left₀ (hsNorm_nonneg_mat _) hnorm_sum 2
            _ ≤ 1 * ∑ k ∈ Finset.range K, (2 : ℝ) ^ (k + 1) * (hsNorm (ckgB D hj u p.1 p.2 (term k))) ^ 2 :=
                le_trans hlhs_cs (mul_le_mul_of_nonneg_right hgeom_le1
                  (Finset.sum_nonneg fun k _ => by positivity))
            _ = _ := one_mul _
        calc ckgMuDensity p * (hsNorm (∑ k ∈ Finset.range K, ckgB D hj u p.1 p.2 (term k))) ^ 2
            ≤ ckgMuDensity p * ∑ k ∈ Finset.range K,
                (2 : ℝ) ^ (k + 1) * (hsNorm (ckgB D hj u p.1 p.2 (term k))) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq_final (ckgMuDensity_pos p).le
          _ = ∑ k ∈ Finset.range K, (2 : ℝ) ^ (k + 1) *
                (ckgMuDensity p * (hsNorm (ckgB D hj u p.1 p.2 (term k))) ^ 2) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      refine le_trans hcs_dir (Finset.sum_le_sum fun k _ => ?_)
      have hball_sub : ball Λ j ((2 ^ k * s) / 2) ⊆ ball Λ x (2 ^ k * s) := by
        intro z hz
        have hzf := Finset.mem_filter.mp hz
        have htri : l1Dist x z ≤ l1Dist x j + l1Dist j z :=
          (proof_core_lattice_and_coloring.1 d x j z).2.2.1
        have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have hsk : s ≤ 2 ^ k * s := Nat.le_mul_of_pos_left s (by omega)
        exact Finset.mem_filter.mpr ⟨hzf.1, by omega⟩
      have hkill_k := ckgDirichletSite_prodP_le hC₁₂ hc₁₂ hCu hcu hθu0 hθu1 habs_u I' Λ hT h12_site
        j hj (ball Λ x (2 ^ k * s)) (Finset.filter_subset _ _) (2 ^ k * s) hball_sub
        (transportedBallExc U Uinv x (2 ^ (k + 1) * s) v.1)
      have hnorm_k : (hsNorm (transportedBallExc U Uinv x (2 ^ (k + 1) * s) v.1)) ^ 2 =
          E.normSq (E.ballExc x (2 ^ (k + 1) * s) v) := by
        rw [← transportedBallExc_eq_E_ballExc hD_herm hT x (2 ^ (k + 1) * s) v, hsNorm_sq]
        rfl
      rw [hnorm_k] at hkill_k
      calc (2 : ℝ) ^ (k + 1) * ckgDirichletSite D hj (term k)
          ≤ (2 : ℝ) ^ (k + 1) * (M_step * Real.exp (-2 * c_loc * ((2 ^ k * s : ℕ) : ℝ) ^ θ_u) *
              E.normSq (E.ballExc x (2 ^ (k + 1) * s) v)) :=
            mul_le_mul_of_nonneg_left hkill_k (by positivity)
        _ = _ := by ring
    have hsum1 : ∑ x ∈ Λ, ∑ j ∈ ball Λ x R, (2 * eSite j v) ≤
        2 * ((2 * R + 1) ^ d : ℝ) * ∑ j ∈ Λ, eSite j v := by
      have hcomm : ∀ x j : Site d, l1Dist x j = l1Dist j x :=
        fun x j => (proof_core_lattice_and_coloring.1 d x j x).2.1
      have hswap : ∑ x ∈ Λ, ∑ j ∈ ball Λ x R, (2 * eSite j v) =
          2 * ∑ j ∈ Λ, ((ball Λ j R).card : ℝ) * eSite j v := by
        have h1 : ∀ x ∈ Λ, ∑ j ∈ ball Λ x R, (2 * eSite j v) =
            2 * ∑ j ∈ Λ, if l1Dist x j ≤ R then eSite j v else 0 := fun x _ => by
          rw [← Finset.mul_sum, ball, Finset.sum_filter]
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl fun j _ => ?_
        have h2 : ∑ x ∈ Λ, (if l1Dist x j ≤ R then eSite j v else 0) =
            ∑ x ∈ ball Λ j R, eSite j v := by
          rw [ball, Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => by rw [hcomm x j]
        rw [h2, Finset.sum_const, nsmul_eq_mul]
      rw [hswap, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ zero_le_two
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (he_nn j v)
      exact_mod_cast (proof_core_lattice_and_coloring.2.2.1 d Λ j R)
    have hsum2 : ∑ x ∈ Λ, ∑ j ∈ ball Λ x R,
          (2 * ∑ k ∈ Finset.range K, (2 : ℝ) ^ (k + 1) * M_step *
            Real.exp (-2 * c_loc * ((2 ^ k * s : ℕ) : ℝ) ^ θ_u) *
            E.normSq (E.ballExc x (2 ^ (k + 1) * s) v)) ≤
        2 * ((2 * R + 1) ^ d : ℝ) *
          ((2 * (5 : ℝ) ^ d * M_step * C_abs_s * G_geom) *
            Real.exp (-c_loc * (s : ℝ) ^ θ_u) * E.numEnergy v) := by
      have hcardR : ∀ x ∈ Λ, ∑ _j ∈ ball Λ x R,
          (2 * ∑ k ∈ Finset.range K, (2 : ℝ) ^ (k + 1) * M_step *
            Real.exp (-2 * c_loc * ((2 ^ k * s : ℕ) : ℝ) ^ θ_u) *
            E.normSq (E.ballExc x (2 ^ (k + 1) * s) v)) ≤
          ((2 * R + 1) ^ d : ℝ) *
          (2 * ∑ k ∈ Finset.range K, (2 : ℝ) ^ (k + 1) * M_step *
            Real.exp (-2 * c_loc * ((2 ^ k * s : ℕ) : ℝ) ^ θ_u) *
            E.normSq (E.ballExc x (2 ^ (k + 1) * s) v)) := fun x _ => by
        rw [Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right
        · exact_mod_cast (proof_core_lattice_and_coloring.2.2.1 d Λ x R)
        · exact mul_nonneg zero_le_two (Finset.sum_nonneg fun k _ =>
            mul_nonneg (by positivity) (E.inner_nonneg _))
      refine le_trans (Finset.sum_le_sum hcardR) ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      have hrew : ((2 * R + 1) ^ d : ℝ) * (2 * ∑ x ∈ Λ, ∑ k ∈ Finset.range K,
          (2 : ℝ) ^ (k + 1) * M_step * Real.exp (-2 * c_loc * ((2 ^ k * s : ℕ) : ℝ) ^ θ_u) *
            E.normSq (E.ballExc x (2 ^ (k + 1) * s) v)) =
          2 * ((2 * R + 1) ^ d : ℝ) * ∑ k ∈ Finset.range K,
            ((2 : ℝ) ^ (k + 1) * M_step * Real.exp (-2 * c_loc * ((2 ^ k * s : ℕ) : ℝ) ^ θ_u) *
              ∑ x ∈ Λ, E.normSq (E.ballExc x (2 ^ (k + 1) * s) v)) := by
        rw [Finset.sum_comm]
        have hpull : ∀ k ∈ Finset.range K,
            ∑ x ∈ Λ, (2 : ℝ) ^ (k + 1) * M_step * Real.exp (-2 * c_loc * ((2 ^ k * s : ℕ) : ℝ) ^ θ_u) *
              E.normSq (E.ballExc x (2 ^ (k + 1) * s) v) =
            (2 : ℝ) ^ (k + 1) * M_step * Real.exp (-2 * c_loc * ((2 ^ k * s : ℕ) : ℝ) ^ θ_u) *
              ∑ x ∈ Λ, E.normSq (E.ballExc x (2 ^ (k + 1) * s) v) :=
          fun k _ => (Finset.mul_sum ..).symm
        rw [Finset.sum_congr rfl hpull]; ring
      rw [hrew]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hterm_k : ∀ k ∈ Finset.range K,
          (2 : ℝ) ^ (k + 1) * M_step * Real.exp (-2 * c_loc * ((2 ^ k * s : ℕ) : ℝ) ^ θ_u) *
            (∑ x ∈ Λ, E.normSq (E.ballExc x (2 ^ (k + 1) * s) v)) ≤
          (2 * (5 : ℝ) ^ d * M_step * C_abs_s * Real.exp (-c_loc * (s : ℝ) ^ θ_u) * E.numEnergy v) *
            (Real.exp (-c_loc * δ)) ^ k := by
        intro k _
        have hball_k := (proof_core_excitation_comparison_and_entropy_splitting.1 d Λ E (2 ^ (k + 1) * s) v).2.2
        have h2s : ((2 * (2 ^ (k + 1) * s) + 1) ^ d : ℝ) ≤ (5 : ℝ) ^ d * ((2 ^ k * s : ℕ) : ℝ) ^ d := by
          have h1 : 2 * (2 ^ (k + 1) * s) + 1 ≤ 5 * (2 ^ k * s) := by
            have hpos : 1 ≤ 2 ^ k * s := Nat.mul_pos Nat.one_le_two_pow hs1
            have hpow_eq : 2 ^ (k + 1) * s = 2 * (2 ^ k * s) := by rw [pow_succ']; ring
            omega
          have h1R : ((2 * (2 ^ (k + 1) * s) + 1 : ℕ) : ℝ) ≤ 5 * ((2 ^ k * s : ℕ) : ℝ) := by
            exact_mod_cast h1
          calc ((2 * (2 ^ (k + 1) * s) + 1) ^ d : ℝ)
              = ((2 * (2 ^ (k + 1) * s) + 1 : ℕ) : ℝ) ^ d := by push_cast; rfl
            _ ≤ (5 * ((2 ^ k * s : ℕ) : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) h1R d
            _ = (5 : ℝ) ^ d * ((2 ^ k * s : ℕ) : ℝ) ^ d := mul_pow ..
        have h2k_le : (2 : ℝ) ^ k * ((2 ^ k * s : ℕ) : ℝ) ^ d ≤ ((2 ^ k * s : ℕ) : ℝ) ^ (d + 1) := by
          have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
          have h2k_le_ks : (2 : ℝ) ^ k ≤ ((2 ^ k * s : ℕ) : ℝ) := by
            push_cast; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_right h2k_le_ks (by positivity)
        have hsplit_e : Real.exp (-2 * c_loc * ((2 ^ k * s : ℕ) : ℝ) ^ θ_u) =
            Real.exp (-c_loc * ((2 ^ k * s : ℕ) : ℝ) ^ θ_u) *
            Real.exp (-c_loc * ((2 ^ k * s : ℕ) : ℝ) ^ θ_u) := by
          rw [← Real.exp_add]; congr 1; ring
        have hbern : Real.exp (-c_loc * ((2 ^ k * s : ℕ) : ℝ) ^ θ_u) ≤
            Real.exp (-c_loc * (s : ℝ) ^ θ_u) * (Real.exp (-c_loc * δ)) ^ k := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hpow_mul : ((2 ^ k * s : ℕ) : ℝ) ^ θ_u = ((2 : ℝ) ^ θ_u) ^ k * (s : ℝ) ^ θ_u := by
            rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
              Real.mul_rpow (by positivity) (Nat.cast_nonneg s),
              ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
              mul_comm (k : ℝ) θ_u, Real.rpow_mul (by norm_num), Real.rpow_natCast]
          have hbernoulli : 1 + (k : ℝ) * δ ≤ ((2 : ℝ) ^ θ_u) ^ k := by
            have h2θ : (2 : ℝ) ^ θ_u = 1 + δ := by dsimp only [δ]; ring
            rw [h2θ]
            exact one_add_mul_le_pow (by linarith) k
          have hsθ_ge1 : (1 : ℝ) ≤ (s : ℝ) ^ θ_u :=
            Real.one_le_rpow (by exact_mod_cast hs1) hθu0.le
          have hmul_s : (s : ℝ) ^ θ_u + (k : ℝ) * δ ≤ ((2 : ℝ) ^ θ_u) ^ k * (s : ℝ) ^ θ_u := by
            have h1 := mul_le_mul_of_nonneg_right hbernoulli (by linarith : (0 : ℝ) ≤ (s : ℝ) ^ θ_u)
            nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hδ_pos.le]
          rw [hpow_mul]; nlinarith
        have habs_k := habs_s ((2 ^ k * s : ℕ) : ℝ) (Nat.cast_nonneg _)
        set e_ks : ℝ := Real.exp (-c_loc * ((2 ^ k * s : ℕ) : ℝ) ^ θ_u)
        have hstep1 : (2 : ℝ) ^ (k + 1) * M_step * Real.exp (-2 * c_loc * ((2 ^ k * s : ℕ) : ℝ) ^ θ_u) *
              (∑ x ∈ Λ, E.normSq (E.ballExc x (2 ^ (k + 1) * s) v)) ≤
            (2 : ℝ) ^ (k + 1) * M_step * Real.exp (-2 * c_loc * ((2 ^ k * s : ℕ) : ℝ) ^ θ_u) *
              ((((2 * (2 ^ (k + 1) * s) + 1) ^ d : ℕ) : ℝ) * E.numEnergy v) :=
          mul_le_mul_of_nonneg_left (by simpa using hball_k) (by positivity)
        have hstep2 : (2 : ℝ) ^ (k + 1) * M_step * Real.exp (-2 * c_loc * ((2 ^ k * s : ℕ) : ℝ) ^ θ_u) *
              ((((2 * (2 ^ (k + 1) * s) + 1) ^ d : ℕ) : ℝ) * E.numEnergy v) ≤
            (2 : ℝ) ^ (k + 1) * M_step * Real.exp (-2 * c_loc * ((2 ^ k * s : ℕ) : ℝ) ^ θ_u) *
              (((5 : ℝ) ^ d * ((2 ^ k * s : ℕ) : ℝ) ^ d) * E.numEnergy v) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by simpa using h2s) hN_nn) (by positivity)
        have hstep3 : (2 : ℝ) ^ (k + 1) * M_step * Real.exp (-2 * c_loc * ((2 ^ k * s : ℕ) : ℝ) ^ θ_u) *
              (((5 : ℝ) ^ d * ((2 ^ k * s : ℕ) : ℝ) ^ d) * E.numEnergy v) ≤
            2 * (5 : ℝ) ^ d * M_step * (((2 ^ k * s : ℕ) : ℝ) ^ (d + 1) * e_ks) * e_ks * E.numEnergy v := by
          have heqL : (2 : ℝ) ^ (k + 1) * M_step * Real.exp (-2 * c_loc * ((2 ^ k * s : ℕ) : ℝ) ^ θ_u) *
              (((5 : ℝ) ^ d * ((2 ^ k * s : ℕ) : ℝ) ^ d) * E.numEnergy v) =
              2 * (5 : ℝ) ^ d * M_step * ((2 : ℝ) ^ k * ((2 ^ k * s : ℕ) : ℝ) ^ d) *
                (e_ks * e_ks * E.numEnergy v) := by
            rw [pow_succ', hsplit_e]; ring
          have heqR : 2 * (5 : ℝ) ^ d * M_step * (((2 ^ k * s : ℕ) : ℝ) ^ (d + 1) * e_ks) * e_ks * E.numEnergy v =
              2 * (5 : ℝ) ^ d * M_step * ((2 ^ k * s : ℕ) : ℝ) ^ (d + 1) *
                (e_ks * e_ks * E.numEnergy v) := by ring
          rw [heqL, heqR]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2k_le (by positivity)) (by positivity)
        have hstep4 : 2 * (5 : ℝ) ^ d * M_step * (((2 ^ k * s : ℕ) : ℝ) ^ (d + 1) * e_ks) * e_ks * E.numEnergy v ≤
            (2 * (5 : ℝ) ^ d * M_step * C_abs_s * Real.exp (-c_loc * (s : ℝ) ^ θ_u) * E.numEnergy v) *
              (Real.exp (-c_loc * δ)) ^ k := by
          have h1 := mul_le_mul (mul_le_mul_of_nonneg_left habs_k (by positivity : (0 : ℝ) ≤ 2 * (5 : ℝ) ^ d * M_step))
            hbern (Real.exp_pos _).le (by positivity)
          have h2 := mul_le_mul_of_nonneg_right h1 hN_nn
          linarith
        exact le_trans (le_trans (le_trans hstep1 hstep2) hstep3) hstep4
      calc ∑ k ∈ Finset.range K,
            (2 : ℝ) ^ (k + 1) * M_step * Real.exp (-2 * c_loc * ((2 ^ k * s : ℕ) : ℝ) ^ θ_u) *
              (∑ x ∈ Λ, E.normSq (E.ballExc x (2 ^ (k + 1) * s) v))
          ≤ ∑ k ∈ Finset.range K,
              (2 * (5 : ℝ) ^ d * M_step * C_abs_s * Real.exp (-c_loc * (s : ℝ) ^ θ_u) * E.numEnergy v) *
                (Real.exp (-c_loc * δ)) ^ k := Finset.sum_le_sum hterm_k
        _ = (2 * (5 : ℝ) ^ d * M_step * C_abs_s * Real.exp (-c_loc * (s : ℝ) ^ θ_u) * E.numEnergy v) *
              ∑ k ∈ Finset.range K, (Real.exp (-c_loc * δ)) ^ k := (Finset.mul_sum ..).symm
        _ ≤ (2 * (5 : ℝ) ^ d * M_step * C_abs_s * Real.exp (-c_loc * (s : ℝ) ^ θ_u) * E.numEnergy v) *
              G_geom := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [geom_sum_eq hq_lt1.ne]
            have hnum : 1 - (Real.exp (-c_loc * δ)) ^ K ≤ 1 := by
              have : 0 ≤ (Real.exp (-c_loc * δ)) ^ K := by positivity
              linarith
            have hden : 0 < 1 - Real.exp (-c_loc * δ) := by linarith
            rw [← neg_div_neg_eq, neg_sub, neg_sub]
            dsimp only [G_geom]
            rw [div_eq_mul_inv]
            exact mul_le_of_le_one_left (inv_nonneg.mpr hden.le) hnum
        _ = _ := by ring
    have htot : ∑ x ∈ Λ, ∑ j ∈ ball Λ x R, eSite j (E.ballExc x s v) ≤
        2 * ((2 * R + 1) ^ d : ℝ) * ∑ j ∈ Λ, eSite j v +
        2 * ((2 * R + 1) ^ d : ℝ) *
          ((2 * (5 : ℝ) ^ d * M_step * C_abs_s * G_geom) *
            Real.exp (-c_loc * (s : ℝ) ^ θ_u) * E.numEnergy v) := by
      calc ∑ x ∈ Λ, ∑ j ∈ ball Λ x R, eSite j (E.ballExc x s v)
          ≤ ∑ x ∈ Λ, ∑ j ∈ ball Λ x R,
              (2 * eSite j v +
               2 * ∑ k ∈ Finset.range K, (2 : ℝ) ^ (k + 1) * M_step *
                 Real.exp (-2 * c_loc * ((2 ^ k * s : ℕ) : ℝ) ^ θ_u) *
                 E.normSq (E.ballExc x (2 ^ (k + 1) * s) v)) :=
            Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun j hj => hterm_xj x hx j hj
        _ = (∑ x ∈ Λ, ∑ j ∈ ball Λ x R, (2 * eSite j v)) +
            (∑ x ∈ Λ, ∑ j ∈ ball Λ x R,
              (2 * ∑ k ∈ Finset.range K, (2 : ℝ) ^ (k + 1) * M_step *
                Real.exp (-2 * c_loc * ((2 ^ k * s : ℕ) : ℝ) ^ θ_u) *
                E.normSq (E.ballExc x (2 ^ (k + 1) * s) v))) := by
            simp_rw [Finset.sum_add_distrib]
        _ ≤ _ := add_le_add hsum1 hsum2
    have hC_ge2 : 2 ≤ C_tail := le_max_left _ _
    have hC_ge_tail : 2 * (2 * (5 : ℝ) ^ d * M_step * C_abs_s * G_geom) ≤ C_tail :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have h2R_nn : (0 : ℝ) ≤ ((2 * R + 1) ^ d : ℝ) := by positivity
    have hexpN_nn : 0 ≤ Real.exp (-c_loc * (s : ℝ) ^ θ_u) * E.numEnergy v := by positivity
    calc ∑ x ∈ Λ, ∑ j ∈ ball Λ x R, eSite j (E.ballExc x s v)
        ≤ 2 * ((2 * R + 1) ^ d : ℝ) * ∑ j ∈ Λ, eSite j v +
          2 * ((2 * R + 1) ^ d : ℝ) *
            ((2 * (5 : ℝ) ^ d * M_step * C_abs_s * G_geom) *
              Real.exp (-c_loc * (s : ℝ) ^ θ_u) * E.numEnergy v) := htot
      _ = 2 * (((2 * R + 1) ^ d : ℝ) * ∑ j ∈ Λ, eSite j v) +
          (2 * (2 * (5 : ℝ) ^ d * M_step * C_abs_s * G_geom)) *
            (((2 * R + 1) ^ d : ℝ) * (Real.exp (-c_loc * (s : ℝ) ^ θ_u) * E.numEnergy v)) := by ring
      _ ≤ C_tail * (((2 * R + 1) ^ d : ℝ) * ∑ j ∈ Λ, eSite j v) +
          C_tail * (((2 * R + 1) ^ d : ℝ) * (Real.exp (-c_loc * (s : ℝ) ^ θ_u) * E.numEnergy v)) :=
          add_le_add
            (mul_le_mul_of_nonneg_right hC_ge2 (mul_nonneg h2R_nn hE_sum_nn))
            (mul_le_mul_of_nonneg_right hC_ge_tail (mul_nonneg h2R_nn hexpN_nn))
      _ = C_tail * ((2 * R + 1) ^ d : ℝ) *
            ((∑ j ∈ Λ, eSite j v) + Real.exp (-c_loc * (s : ℝ) ^ θ_u) * E.numEnergy v) := by ring

/-- Single-copy Part (1) of Proposition 4.2 for ALL complex `Y : Op d q Λ`,
requiring only `hLem41`, `LR`, `FA`, `CDL`. -/
theorem prop_4_2_single_copy_from_lem_4_1 {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (LR : LiebRobinsonInputs d q r₀ J) (FA : ClassicalFourierInputs)
    (CDL : CitedCKGAndCDL d q r₀ J)
    (hLem41 : ∀ (C_u c_u θ_u : ℝ), 0 < C_u → 0 < c_u → 0 < θ_u → θ_u ≤ 1 →
      ∃ C_star : ℝ, 0 < C_star ∧
        ∀ p : ℝ, 0 < p → ∃ R₀ : ℕ, 1 ≤ R₀ ∧
          ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
            ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
              let D := partialInsertionHam I Λ y s
              ∀ (U Uinv : SuperOp d q Λ), IsFirstTransport D C_u c_u θ_u U Uinv →
                ∀ R : ℕ, R₀ ≤ R → ∀ (x : Site d), x ∈ Λ → ∀ (Y : Op d q Λ),
                  hsNorm Y = 1 →
                  ckgDirichletOn (B := ball Λ x R) (Finset.filter_subset _ _) D Y ≤
                    Real.exp (-C_star * (R : ℝ) ^ (6 * d)) →
                  (hsNorm (transportedQ U Uinv x Y)) ^ 2 ≤ (R : ℝ) ^ (-p)) :
    ∀ (C_u c_u θ_u : ℝ), 0 < C_u → 0 < c_u → 0 < θ_u → θ_u ≤ 1 →
      ∃ C : ℝ, 0 < C ∧
        ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
          ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
            let D := partialInsertionHam I Λ y s
            ∀ (U Uinv : SuperOp d q Λ), IsFirstTransport D C_u c_u θ_u U Uinv →
              ∀ (Y : Op d q Λ),
                ∑ x ∈ Λ, (hsNorm (transportedQ U Uinv x Y)) ^ 2 ≤ C * ckgDirichlet D Y := by
  obtain ⟨C₁₂, c₁₂, hC₁₂, hc₁₂, h12_a, _, _⟩ := lem_1_2_local_estimates_proved LR FA CDL
  intro C_u c_u θ_u hCu hcu hθu0 hθu1
  obtain ⟨C_star, hC_star, h41⟩ := hLem41 C_u c_u θ_u hCu hcu hθu0 hθu1
  classical
  let R_of_p : ℝ → ℕ := fun p => if hp : 0 < p then Classical.choose (h41 p hp) else 1
  have hR_ge1 : ∀ p : ℝ, 0 < p → 1 ≤ R_of_p p := fun p hp => by
    dsimp only [R_of_p]; split_ifs
    exact (Classical.choose_spec (h41 p hp)).1
  let c_loc : ℝ := min (c₁₂ / 4) (c_u / (2 * (4 : ℝ) ^ θ_u))
  have hc_loc : 0 < c_loc := lt_min (by positivity) (by positivity)
  obtain ⟨C_abs_u, hC_abs_u, habs_u⟩ := pow_mul_exp_neg_rpow_le (2 * d) hcu hθu0
  let M_step : ℝ := 8 * C₁₂ ^ 2 * Real.exp (3 * c₁₂) +
    32 * C_u ^ 2 * C₁₂ ^ 2 * ((3 : ℝ) ^ (2 * d) * C_abs_u) * Real.exp (2 * c_u)
  obtain ⟨C_abs_s, hC_abs_s, habs_s⟩ := pow_mul_exp_neg_rpow_le (d + 1) hc_loc hθu0
  let δ : ℝ := (2 : ℝ) ^ θ_u - 1
  have hδ_pos : 0 < δ := by
    have h1 : (1 : ℝ) < (2 : ℝ) ^ θ_u := Real.one_lt_rpow (by norm_num) hθu0
    dsimp only [δ]; linarith
  let G_geom : ℝ := (1 - Real.exp (-c_loc * δ))⁻¹
  let C_tail : ℝ := max 2 (max (C₁₂ ^ 2) (2 * (2 * (5 : ℝ) ^ d * M_step * C_abs_s * G_geom)))
  have hC_tail : 0 < C_tail := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨C_cmp, hC_cmp, hcmp⟩ :=
    proof_core_excitation_comparison_and_entropy_splitting.2.1
      d θ_u C_star C_tail c_loc hθu0 hθu1 hC_star hC_tail hc_loc R_of_p hR_ge1
  refine ⟨C_cmp, hC_cmp, ?_⟩
  intro I Λ hFam y hy s_ins hs_ins D U Uinv hT
  have hD_herm : D.IsHermitian := partialInsertionHam_isHermitian I Λ y s_ins
  let I' := scaleIncidentInteraction I y s_ins hs_ins
  have hD_eq : D = inducedHam I' Λ := (inducedHam_scaleIncidentInteraction I Λ y s_ins hs_ins).symm
  have hT' : IsFirstTransport (inducedHam I' Λ) C_u c_u θ_u U Uinv := hD_eq ▸ hT
  have h12_site : ∀ (j : Site d) (hj : j ∈ Λ) (r : ℕ),
      let D' := inducedHam I' Λ
      let DB := embedOp (Finset.filter_subset _ _) (inducedHam I' (ball Λ j r))
      (∀ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
        MeasureTheory.Integrable (fun p : ℝ × ℝ =>
          ckgMuDensity p * (superOpHSNorm (ckgBLin D' hj u p.1 p.2)) ^ 2) ∧
        MeasureTheory.Integrable (fun p : ℝ × ℝ =>
          ckgMuDensity p * (superOpHSNorm (ckgBLin D' hj u p.1 p.2 -
            ckgBLin DB hj u p.1 p.2)) ^ 2)) ∧
      (∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
        ∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin D' hj u p.1 p.2)) ^ 2) ≤ C₁₂ ^ 2 ∧
      (∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
        ∫ p : ℝ × ℝ, ckgMuDensity p *
          (superOpHSNorm (ckgBLin D' hj u p.1 p.2 - ckgBLin DB hj u p.1 p.2)) ^ 2) ≤
        C₁₂ ^ 2 * Real.exp (-2 * c₁₂ * (r : ℝ)) := by
    intro j hj r
    have h := h12_a I' Λ ∅ (Finset.empty_subset Λ) j hj r 0 Matrix.isHermitian_zero
      (Finset.disjoint_empty_right _)
    simp only [embedOp_zero, add_zero] at h
    refine ⟨h.1, ?_, ?_⟩
    · have hnn : 0 ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
          ∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin (inducedHam I' Λ) hj u p.1 p.2)) ^ 2 :=
        Finset.sum_nonneg fun u _ => MeasureTheory.integral_nonneg fun p =>
          mul_nonneg (ckgMuDensity_pos p).le (sq_nonneg _)
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h.2.1 2
      rwa [Real.sq_sqrt hnn] at hsq
    · have hnn : 0 ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
          ∫ p : ℝ × ℝ, ckgMuDensity p *
            (superOpHSNorm (ckgBLin (inducedHam I' Λ) hj u p.1 p.2 -
              ckgBLin (embedOp (Finset.filter_subset _ _) (inducedHam I' (ball Λ j r))) hj u p.1 p.2)) ^ 2 :=
        Finset.sum_nonneg fun u _ => MeasureTheory.integral_nonneg fun p =>
          mul_nonneg (ckgMuDensity_pos p).le (sq_nonneg _)
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h.2.2 2
      rw [Real.sq_sqrt hnn, mul_pow, ← Real.exp_nat_mul] at hsq
      convert hsq using 3; ring
  let E := transportedExcitationSpace (inducedHam_isHermitian I' Λ) hT'
  let eSite : Site d → E.V → ℝ := fun j v => if hj : j ∈ Λ then ckgDirichletSite (inducedHam I' Λ) hj v.1 else 0
  have he_nn : ∀ j v, 0 ≤ eSite j v := fun j v => by
    dsimp only [eSite]; split_ifs with hj
    · exact ckgDirichletSite_nonneg _ hj v.1
    · exact le_rfl
  have he_sum_on : ∀ (B : Finset (Site d)) (hB : B ⊆ Λ) (v : E.V),
      ∑ j ∈ B, eSite j v = ckgDirichletOn hB (inducedHam I' Λ) v.1 := by
    intro B hB v
    unfold ckgDirichletOn
    rw [← Finset.sum_attach (s := B) (f := fun j => eSite j v)]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [eSite]; split_ifs with h
    · rfl
    · exact absurd (hB j.2) h
  have hprobe : ∀ (p : ℝ), 0 < p → ∀ (R : ℕ), R_of_p p ≤ R → ∀ x ∈ Λ, ∀ v : E.V,
      E.normSq (E.Q x v) ≤
        2 * (R : ℝ) ^ (-p) * E.normSq v +
        2 * Real.exp (C_star * (R : ℝ) ^ (6 * d)) * ∑ j ∈ ball Λ x R, eSite j v := by
    intro p hp R hR x hx v
    rw [he_sum_on (ball Λ x R) (Finset.filter_subset _ _) v, ← hD_eq]
    have hnorm_v : E.normSq v = (hsNorm v.1) ^ 2 := (hsNorm_sq v.1).symm
    have hnorm_Qv : E.normSq (E.Q x v) = (hsNorm (transportedQ U Uinv x v.1)) ^ 2 :=
      (hsNorm_sq (transportedQ U Uinv x v.1)).symm
    have hQv_le_v : E.normSq (E.Q x v) ≤ E.normSq v := by
      have horth : E.inner (E.P x v) (E.Q x v) = 0 := by
        rw [E.P_symm]
        have h0 : E.P x (E.Q x v) = 0 := by simp [CommutingExcitationSpace.Q, map_sub, E.P_idem]
        rw [h0]
        have hz := E.inner_smul_left 0 (0 : E.V) v; simp at hz; rw [E.inner_symm]; exact hz
      have hadd : E.P x v + E.Q x v = v := by simp [CommutingExcitationSpace.Q]
      have hpyth : E.normSq v = E.normSq (E.P x v) + E.normSq (E.Q x v) := by
        unfold CommutingExcitationSpace.normSq
        conv_lhs => rw [← hadd]
        rw [E.inner_add_left,
          E.inner_symm (E.P x v) (E.P x v + E.Q x v), E.inner_add_left,
          E.inner_symm (E.Q x v) (E.P x v + E.Q x v), E.inner_add_left,
          E.inner_symm (E.Q x v) (E.P x v), horth]
        ring
      have hP_nn : 0 ≤ E.normSq (E.P x v) := E.inner_nonneg (E.P x v)
      linarith
    have hB_sub : ball Λ x R ⊆ Λ := Finset.filter_subset (fun y => l1Dist x y ≤ R) Λ
    by_cases hv0 : hsNorm v.1 = 0
    · have h0 : E.normSq v = 0 := by rw [hnorm_v, hv0]; norm_num
      have hQ0 : E.normSq (E.Q x v) = 0 := le_antisymm (by linarith) (E.inner_nonneg _)
      rw [hQ0, h0, mul_zero, zero_add]
      have hdir_nn : 0 ≤ ckgDirichletOn hB_sub D v.1 :=
        Finset.sum_nonneg fun j _ => ckgDirichletSite_nonneg D _ _
      positivity
    · have hvpos : 0 < hsNorm v.1 := lt_of_le_of_ne (hsNorm_nonneg_mat v.1) (Ne.symm hv0)
      let Y : Op d q Λ := (((hsNorm v.1)⁻¹ : ℝ) : ℂ) • v.1
      have hY1 : hsNorm Y = 1 := by
        dsimp only [Y]
        rw [hsNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvpos),
          inv_mul_cancel₀ hvpos.ne']
      have hY_dir : ckgDirichletOn hB_sub D Y =
          ((hsNorm v.1) ^ 2)⁻¹ * ckgDirichletOn hB_sub D v.1 := by
        dsimp only [Y]
        rw [ckgDirichletOn_smul hB_sub D (((hsNorm v.1)⁻¹ : ℝ) : ℂ) v.1,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvpos), inv_pow]
      have hY_Q : (hsNorm (transportedQ U Uinv x Y)) ^ 2 =
          ((hsNorm v.1) ^ 2)⁻¹ * E.normSq (E.Q x v) := by
        dsimp only [Y]
        rw [map_smul, hsNorm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hvpos), inv_pow, hnorm_Qv]
      by_cases hlow : ckgDirichletOn hB_sub D Y ≤
          Real.exp (-C_star * (R : ℝ) ^ (6 * d))
      · have hR' : Classical.choose (h41 p hp) ≤ R := by
          dsimp only [R_of_p] at hR; split_ifs at hR
          exact hR
        have hq := (Classical.choose_spec (h41 p hp)).2 I Λ hFam y hy s_ins hs_ins U Uinv hT R hR' x hx Y hY1 hlow
        rw [hY_Q, inv_mul_le_iff₀ (sq_pos_of_pos hvpos), ← hnorm_v] at hq
        have hdir_nn : 0 ≤ ckgDirichletOn hB_sub D v.1 :=
          Finset.sum_nonneg fun j _ => ckgDirichletSite_nonneg D _ _
        have h1 : 0 ≤ (R : ℝ) ^ (-p) * E.normSq v := mul_nonneg (by positivity) (E.inner_nonneg _)
        have h2 : 0 ≤ 2 * Real.exp (C_star * (R : ℝ) ^ (6 * d)) *
            ckgDirichletOn hB_sub D v.1 := by positivity
        linarith
      · push Not at hlow
        rw [hY_dir, lt_inv_mul_iff₀ (sq_pos_of_pos hvpos), ← hnorm_v] at hlow
        have hmul := mul_le_mul_of_nonneg_left hlow.le (Real.exp_pos (C_star * (R : ℝ) ^ (6 * d))).le
        rw [mul_left_comm, ← Real.exp_add,
          show C_star * (R : ℝ) ^ (6 * d) + -C_star * (R : ℝ) ^ (6 * d) = 0 by ring,
          Real.exp_zero, mul_one] at hmul
        have h1 : 0 ≤ 2 * (R : ℝ) ^ (-p) * E.normSq v := by
          have : 0 ≤ E.normSq v := E.inner_nonneg _; positivity
        have h2 : 0 ≤ Real.exp (C_star * (R : ℝ) ^ (6 * d)) *
            ckgDirichletOn hB_sub D v.1 :=
          mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun j _ => ckgDirichletSite_nonneg D _ _)
        linarith
  have htail := ckg_tail_bound_on_space hC₁₂ hc₁₂ hCu hcu hθu0 hθu1 habs_u habs_s I' Λ hT' h12_site
  have hherm_cmp : ∀ (Y : Op d q Λ), Y.IsHermitian →
      ∑ x ∈ Λ, (hsNorm (transportedQ U Uinv x Y)) ^ 2 ≤ C_cmp * ckgDirichlet D Y := by
    intro Y hY
    have h := hcmp Λ E eSite he_nn hprobe htail ⟨Y, hY⟩
    have hLHS : E.numEnergy ⟨Y, hY⟩ = ∑ x ∈ Λ, (hsNorm (transportedQ U Uinv x Y)) ^ 2 := by
      unfold CommutingExcitationSpace.numEnergy
      refine Finset.sum_congr rfl fun x _ => (hsNorm_sq _).symm
    have hRHS : ∑ x ∈ Λ, eSite x ⟨Y, hY⟩ = ckgDirichlet D Y := by
      rw [hD_eq]
      unfold ckgDirichlet
      rw [← Finset.sum_attach (s := Λ) (f := fun x => eSite x ⟨Y, hY⟩)]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [eSite]; split_ifs with h
      · rfl
      · exact absurd x.2 h
    rwa [hLHS, hRHS] at h
  intro Y
  obtain ⟨A, B, hA, hB, hY_eq⟩ := herm_decomp Y
  have hLHS : ∑ x ∈ Λ, (hsNorm (transportedQ U Uinv x Y)) ^ 2 =
      (∑ x ∈ Λ, (hsNorm (transportedQ U Uinv x A)) ^ 2) +
      (∑ x ∈ Λ, (hsNorm (transportedQ U Uinv x B)) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hY_eq, map_add, map_smul]
    exact hsNorm_sq_add_I_smul_of_herm
      (by change (transportedQ U Uinv x A)ᴴ = _; rw [← transportedQ_preservesHermitian hT, hA.eq])
      (by change (transportedQ U Uinv x B)ᴴ = _; rw [← transportedQ_preservesHermitian hT, hB.eq])
  have hRHS : ckgDirichlet D Y = ckgDirichlet D A + ckgDirichlet D B := by
    unfold ckgDirichlet
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hY_eq]
    have hint_x : ∀ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
        MeasureTheory.Integrable (fun p : ℝ × ℝ =>
          ckgMuDensity p * (superOpHSNorm (ckgBLin D x.2 u p.1 p.2)) ^ 2) := fun u hu => by
      have h := (h12_site x.1 x.2 0).1 u hu
      simpa [← hD_eq] using h.1
    exact ckgDirichletSite_add_I_smul hD_herm x.2 hA hB hint_x
  rw [hLHS, hRHS, mul_add]
  exact add_le_add (hherm_cmp A hA) (hherm_cmp B hB)

end SingleCopyPart1

/-! ### Section 4: Tensor-copy slicing and exact lift to `m ≥ 1` independent copies -/

section TensorCopySlicing

/-- Configurations on all copies other than `c : Fin m`. -/
private abbrev RestConfig (m d q : ℕ) (Λ : Finset (Site d)) (c : Fin m) :=
  { c' : Fin m // c' ≠ c } → Config d q Λ

private def splitCopyEquiv {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m) :
    TensorConfig m d q Λ ≃ Config d q Λ × RestConfig m d q Λ c where
  toFun f := (f c, fun c' => f c'.1)
  invFun p c' := if h : c' = c then p.1 else p.2 ⟨c', h⟩
  left_inv f := by
    funext c'; dsimp only
    split_ifs with h
    · subst h; rfl
    · rfl
  right_inv p := by
    apply Prod.ext
    · simp
    · funext x; dsimp only; split_ifs with h
      · exact absurd h x.2
      · rfl

private def mergeCopy {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m)
    (u : Config d q Λ) (g : RestConfig m d q Λ c) : TensorConfig m d q Λ :=
  (splitCopyEquiv c).symm (u, g)

private lemma update_mergeCopy {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m)
    (u u' : Config d q Λ) (g : RestConfig m d q Λ c) :
    Function.update (mergeCopy c u g) c u' = mergeCopy c u' g := by
  funext c'
  by_cases h : c' = c
  · subst h; simp [mergeCopy, splitCopyEquiv]
  · simp [mergeCopy, splitCopyEquiv, h]

/-- Extract the single-copy slice of `Y : TensorOp m d q Λ` at copy `c` with fixed exterior
configurations `g₁, g₂` on copies `c' ≠ c`. -/
private def copySlice {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m)
    (Y : TensorOp m d q Λ) (g₁ g₂ : RestConfig m d q Λ c) : Op d q Λ :=
  Matrix.of fun u v => Y (mergeCopy c u g₁) (mergeCopy c v g₂)

/-- Exact slicing identity for `hsNorm (embedCopySuperOp c Φ Y) ^ 2`. -/
private lemma hsNorm_sq_embedCopySuperOp {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m)
    (Φ : SuperOp d q Λ) (Y : TensorOp m d q Λ) :
    (hsNorm (embedCopySuperOp c Φ Y)) ^ 2 =
      ∑ g₁ : RestConfig m d q Λ c, ∑ g₂ : RestConfig m d q Λ c,
        (hsNorm (Φ (copySlice c Y g₁ g₂))) ^ 2 := by
  rw [hsNorm_sq_eq_sum_mat]
  rw [Fintype.sum_equiv (splitCopyEquiv c) _
    (fun p₁ => ∑ b : TensorConfig m d q Λ,
      ‖embedCopySuperOp c Φ Y ((splitCopyEquiv c).symm p₁) b‖ ^ 2)
    (fun a => by rw [Equiv.symm_apply_apply])]
  have hinner : ∀ p₁ : Config d q Λ × RestConfig m d q Λ c,
      (∑ b : TensorConfig m d q Λ,
        ‖embedCopySuperOp c Φ Y ((splitCopyEquiv c).symm p₁) b‖ ^ 2) =
      ∑ p₂ : Config d q Λ × RestConfig m d q Λ c,
        ‖Φ (copySlice c Y p₁.2 p₂.2) p₁.1 p₂.1‖ ^ 2 := by
    intro p₁
    refine Fintype.sum_equiv (splitCopyEquiv c) _ _ fun b => ?_
    change ‖(Φ (Matrix.of fun u v =>
      Y (Function.update (mergeCopy c p₁.1 p₁.2) c u)
        (Function.update b c v))) (mergeCopy c p₁.1 p₁.2 c) (b c)‖ ^ 2 = _
    have hb_eq : b = mergeCopy c (splitCopyEquiv c b).1 (splitCopyEquiv c b).2 :=
      ((splitCopyEquiv c).symm_apply_apply b).symm
    conv_lhs => rw [hb_eq]
    simp only [update_mergeCopy]
    have hc1 : mergeCopy c p₁.1 p₁.2 c = p₁.1 := by simp [mergeCopy, splitCopyEquiv]
    have hc2 : mergeCopy c (splitCopyEquiv c b).1 (splitCopyEquiv c b).2 c =
        (splitCopyEquiv c b).1 := by simp [mergeCopy, splitCopyEquiv]
    rw [hc1, hc2]; rfl
  simp_rw [hinner, Fintype.sum_prod_type]
  calc ∑ u : Config d q Λ, ∑ g₁ : RestConfig m d q Λ c,
          ∑ v : Config d q Λ, ∑ g₂ : RestConfig m d q Λ c,
            ‖Φ (copySlice c Y g₁ g₂) u v‖ ^ 2
      = ∑ g₁ : RestConfig m d q Λ c, ∑ u : Config d q Λ,
          ∑ g₂ : RestConfig m d q Λ c, ∑ v : Config d q Λ,
            ‖Φ (copySlice c Y g₁ g₂) u v‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ g₁ : RestConfig m d q Λ c, ∑ g₂ : RestConfig m d q Λ c,
          ∑ u : Config d q Λ, ∑ v : Config d q Λ,
            ‖Φ (copySlice c Y g₁ g₂) u v‖ ^ 2 := by
        refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_congr rfl fun g₂ _ =>
          (hsNorm_sq_eq_sum_mat _).symm

/-- `embedCopy c` algebraic properties (`0, 1, +, •, *, ᴴ`, disjoint commutation). -/
private lemma embedCopy_zero {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m) :
    embedCopy c (0 : Op d q Λ) = 0 := by ext a b; simp [embedCopy]

private lemma embedCopy_one {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m) :
    embedCopy c (1 : Op d q Λ) = 1 := by
  ext a b; simp only [embedCopy, Matrix.of_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab; simp
  · rw [ite_eq_right_iff.mpr fun h => absurd h hab]
    by_cases h : ∀ c' : Fin m, c' ≠ c → a c' = b c'
    · rw [ite_eq_left_iff.mpr fun hn => absurd h hn]
      refine ite_eq_right_iff.mpr fun hcc => False.elim <| hab (funext fun c' => ?_)
      by_cases hc' : c' = c
      · subst hc'; exact hcc
      · exact h c' hc'
    · rw [ite_eq_right_iff.mpr fun h' => absurd h' h]

private lemma embedCopy_add {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m) (A B : Op d q Λ) :
    embedCopy c (A + B) = embedCopy c A + embedCopy c B := by
  ext a b; simp only [embedCopy, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

private lemma embedCopy_smul {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m) (r : ℂ) (A : Op d q Λ) :
    embedCopy c (r • A) = r • embedCopy c A := by
  ext a b; simp only [embedCopy, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

private lemma embedCopy_conjTranspose {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m) (A : Op d q Λ) :
    (embedCopy c A)ᴴ = embedCopy c Aᴴ := by
  ext a b; simp only [embedCopy, Matrix.conjTranspose_apply, Matrix.of_apply]
  have hiff : (∀ c' : Fin m, c' ≠ c → b c' = a c') ↔ (∀ c' : Fin m, c' ≠ c → a c' = b c') :=
    ⟨fun h c' hc' => (h c' hc').symm, fun h c' hc' => (h c' hc').symm⟩
  by_cases h : ∀ c' : Fin m, c' ≠ c → a c' = b c'
  · rw [ite_eq_left_iff.mpr fun hn => absurd (hiff.mpr h) hn,
      ite_eq_left_iff.mpr fun hn => absurd h hn]
  · rw [ite_eq_right_iff.mpr fun h' => absurd (hiff.mp h') h,
      ite_eq_right_iff.mpr fun h' => absurd h' h, star_zero]

private lemma embedCopy_mul {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m) (A B : Op d q Λ) :
    embedCopy c (A * B) = embedCopy c A * embedCopy c B := by
  ext a b
  simp only [embedCopy, Matrix.of_apply, Matrix.mul_apply]
  by_cases hab : ∀ c' : Fin m, c' ≠ c → a c' = b c'
  · rw [ite_eq_left_iff.mpr fun hn => absurd hab hn]
    have hsum : ∑ k : TensorConfig m d q Λ,
        (if ∀ c' : Fin m, c' ≠ c → a c' = k c' then A (a c) (k c) else 0) *
        (if ∀ c' : Fin m, c' ≠ c → k c' = b c' then B (k c) (b c) else 0) =
        ∑ u : Config d q Λ, A (a c) u * B u (b c) := by
      have hf_inj : Function.Injective (fun u : Config d q Λ => Function.update a c u) := by
        intro u₁ u₂ h; have := congrFun h c; simpa using this
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun u => Function.update a c u)))]
      · rw [Finset.sum_image (fun u₁ _ u₂ _ h => hf_inj h)]
        refine Finset.sum_congr rfl fun u _ => ?_
        have h1 : ∀ c' : Fin m, c' ≠ c → a c' = Function.update a c u c' :=
          fun c' hc' => by simp [Function.update_of_ne hc']
        have h2 : ∀ c' : Fin m, c' ≠ c → Function.update a c u c' = b c' :=
          fun c' hc' => by simp [Function.update_of_ne hc', hab c' hc']
        rw [ite_eq_left_iff.mpr fun hn => absurd h1 hn,
          ite_eq_left_iff.mpr fun hn => absurd h2 hn, Function.update_self]
      · intro k _ hk
        have hnot : ¬ ∀ c' : Fin m, c' ≠ c → a c' = k c' := fun h => hk <|
          Finset.mem_image.mpr ⟨k c, Finset.mem_univ _, funext fun c' => by
            by_cases hc' : c' = c
            · subst hc'; simp
            · simp [Function.update_of_ne hc', h c' hc']⟩
        rw [ite_eq_right_iff.mpr fun h' => absurd h' hnot, zero_mul]
    exact hsum.symm
  · rw [ite_eq_right_iff.mpr fun h' => absurd h' hab]; symm
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : ∀ c' : Fin m, c' ≠ c → a c' = k c'
    · have h2 : ¬ ∀ c' : Fin m, c' ≠ c → k c' = b c' :=
        fun h => hab fun c' hc' => (h1 c' hc').trans (h c' hc')
      rw [ite_eq_right_iff.mpr fun h' => absurd h' h2, mul_zero]
    · rw [ite_eq_right_iff.mpr fun h' => absurd h' h1, zero_mul]

private lemma embedCopy_comm_of_ne {m d q : ℕ} {Λ : Finset (Site d)}
    {c₁ c₂ : Fin m} (hne : c₁ ≠ c₂) (A B : Op d q Λ) :
    embedCopy c₁ A * embedCopy c₂ B = embedCopy c₂ B * embedCopy c₁ A := by
  ext a b
  simp only [embedCopy, Matrix.mul_apply, Matrix.of_apply]
  let k₁ : TensorConfig m d q Λ := Function.update a c₁ (b c₁)
  let k₂ : TensorConfig m d q Λ := Function.update a c₂ (b c₂)
  by_cases hrest : ∀ c' : Fin m, c' ≠ c₁ → c' ≠ c₂ → a c' = b c'
  · have hL : ∑ k : TensorConfig m d q Λ,
        (if ∀ c' : Fin m, c' ≠ c₁ → a c' = k c' then A (a c₁) (k c₁) else 0) *
        (if ∀ c' : Fin m, c' ≠ c₂ → k c' = b c' then B (k c₂) (b c₂) else 0) =
        A (a c₁) (b c₁) * B (a c₂) (b c₂) := by
      rw [Finset.sum_eq_single k₁]
      · have h1 : ∀ c' : Fin m, c' ≠ c₁ → a c' = k₁ c' := fun c' hc' => by simp [k₁, Function.update_of_ne hc']
        have h2 : ∀ c' : Fin m, c' ≠ c₂ → k₁ c' = b c' := fun c' hc' => by
          by_cases hc1 : c' = c₁
          · subst hc1; simp [k₁]
          · simp [k₁, Function.update_of_ne hc1, hrest c' hc1 hc']
        rw [ite_eq_left_iff.mpr fun hn => absurd h1 hn,
          ite_eq_left_iff.mpr fun hn => absurd h2 hn]
        simp [k₁, Function.update_of_ne hne.symm]
      · intro k _ hk
        by_cases h1 : ∀ c' : Fin m, c' ≠ c₁ → a c' = k c'
        · have h2 : ¬ ∀ c' : Fin m, c' ≠ c₂ → k c' = b c' := fun h2 => hk (funext fun c' => by
            by_cases hc1 : c' = c₁
            · subst hc1; simp [k₁, h2 c' hne]
            · simp [k₁, Function.update_of_ne hc1, (h1 c' hc1).symm])
          rw [ite_eq_right_iff.mpr fun h' => absurd h' h2, mul_zero]
        · rw [ite_eq_right_iff.mpr fun h' => absurd h' h1, zero_mul]
      · intro h; exact absurd (Finset.mem_univ k₁) h
    have hR : ∑ k : TensorConfig m d q Λ,
        (if ∀ c' : Fin m, c' ≠ c₂ → a c' = k c' then B (a c₂) (k c₂) else 0) *
        (if ∀ c' : Fin m, c' ≠ c₁ → k c' = b c' then A (k c₁) (b c₁) else 0) =
        B (a c₂) (b c₂) * A (a c₁) (b c₁) := by
      rw [Finset.sum_eq_single k₂]
      · have h1 : ∀ c' : Fin m, c' ≠ c₂ → a c' = k₂ c' := fun c' hc' => by simp [k₂, Function.update_of_ne hc']
        have h2 : ∀ c' : Fin m, c' ≠ c₁ → k₂ c' = b c' := fun c' hc' => by
          by_cases hc2 : c' = c₂
          · subst hc2; simp [k₂]
          · simp [k₂, Function.update_of_ne hc2, hrest c' hc' hc2]
        rw [ite_eq_left_iff.mpr fun hn => absurd h1 hn,
          ite_eq_left_iff.mpr fun hn => absurd h2 hn]
        simp [k₂, Function.update_of_ne hne]
      · intro k _ hk
        by_cases h1 : ∀ c' : Fin m, c' ≠ c₂ → a c' = k c'
        · have h2 : ¬ ∀ c' : Fin m, c' ≠ c₁ → k c' = b c' := fun h2 => hk (funext fun c' => by
            by_cases hc2 : c' = c₂
            · subst hc2; simp [k₂, h2 c' hne.symm]
            · simp [k₂, Function.update_of_ne hc2, (h1 c' hc2).symm])
          rw [ite_eq_right_iff.mpr fun h' => absurd h' h2, mul_zero]
        · rw [ite_eq_right_iff.mpr fun h' => absurd h' h1, zero_mul]
      · intro h; exact absurd (Finset.mem_univ k₂) h
    rw [hL, hR, mul_comm]
  · have hL : ∑ k : TensorConfig m d q Λ,
        (if ∀ c' : Fin m, c' ≠ c₁ → a c' = k c' then A (a c₁) (k c₁) else 0) *
        (if ∀ c' : Fin m, c' ≠ c₂ → k c' = b c' then B (k c₂) (b c₂) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : ∀ c' : Fin m, c' ≠ c₁ → a c' = k c'
      · have h2 : ¬ ∀ c' : Fin m, c' ≠ c₂ → k c' = b c' :=
          fun h2 => hrest fun c' hc1 hc2 => (h1 c' hc1).trans (h2 c' hc2)
        rw [ite_eq_right_iff.mpr fun h' => absurd h' h2, mul_zero]
      · rw [ite_eq_right_iff.mpr fun h' => absurd h' h1, zero_mul]
    have hR : ∑ k : TensorConfig m d q Λ,
        (if ∀ c' : Fin m, c' ≠ c₂ → a c' = k c' then B (a c₂) (k c₂) else 0) *
        (if ∀ c' : Fin m, c' ≠ c₁ → k c' = b c' then A (k c₁) (b c₁) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : ∀ c' : Fin m, c' ≠ c₂ → a c' = k c'
      · have h2 : ¬ ∀ c' : Fin m, c' ≠ c₁ → k c' = b c' :=
          fun h2 => hrest fun c' hc1 hc2 => (h1 c' hc2).trans (h2 c' hc1)
        rw [ite_eq_right_iff.mpr fun h' => absurd h' h2, mul_zero]
      · rw [ite_eq_right_iff.mpr fun h' => absurd h' h1, zero_mul]
    rw [hL, hR]

private lemma matExp_embedCopy {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m) (A : Op d q Λ) :
    matExp (embedCopy c A) = embedCopy c (matExp A) := by
  let φ : Op d q Λ →ₐ[ℂ] TensorOp m d q Λ :=
    { toFun := embedCopy c
      map_one' := embedCopy_one c
      map_mul' := embedCopy_mul c
      map_zero' := embedCopy_zero c
      map_add' := embedCopy_add c
      commutes' := fun r => by simp only [Algebra.algebraMap_eq_smul_one, embedCopy_smul, embedCopy_one] }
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

private lemma alphaConj_tensorHam_embedCopy {m d q : ℕ} {Λ : Finset (Site d)}
    (c : Fin m) (D A : Op d q Λ) (w : ℂ) :
    alphaConj (tensorHam (m := m) D) w (embedCopy c A) = embedCopy c (alphaConj D w A) := by
  let D_rest : TensorOp m d q Λ := ∑ c' ∈ Finset.univ.erase c, embedCopy c' D
  have hDm : tensorHam (m := m) D = embedCopy c D + D_rest := by
    unfold tensorHam D_rest
    rw [← Finset.add_sum_erase Finset.univ (fun c' => embedCopy c' D) (Finset.mem_univ c)]
  have hcomm_D : embedCopy c D * D_rest = D_rest * embedCopy c D := by
    dsimp only [D_rest]
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun c' hc' =>
      embedCopy_comm_of_ne (Finset.ne_of_mem_erase hc').symm D D
  have hcomm_A : D_rest * embedCopy c A = embedCopy c A * D_rest := by
    dsimp only [D_rest]
    rw [Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun c' hc' =>
      embedCopy_comm_of_ne (Finset.ne_of_mem_erase hc') D A
  rw [hDm, alphaConj_add_of_commute w hcomm_D hcomm_A]
  unfold alphaConj
  rw [← embedCopy_smul, ← embedCopy_smul, matExp_embedCopy, matExp_embedCopy,
    ← embedCopy_mul, ← embedCopy_mul]

private lemma adFunc_ckgFilter_tensorHam_embedCopy {m d q : ℕ} {Λ : Finset (Site d)}
    (c : Fin m) {D : Op d q Λ} (hD : D.IsHermitian) (A : Op d q Λ) (z : ℝ) :
    adFunc (tensorHam (m := m) D) (fun k => ckgFilter ckgFilterConst k z) (embedCopy c A) =
      embedCopy c (adFunc D (fun k => ckgFilter ckgFilterConst k z) A) := by
  have hDm_herm : (tensorHam (m := m) D).IsHermitian := by
    unfold tensorHam
    change (∑ c' : Fin m, embedCopy c' D)ᴴ = _
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun c' _ => by rw [embedCopy_conjTranspose, hD.eq]
  have h1 := alphaConj_adFunc_ckgFilter_eq_integral hDm_herm (embedCopy c A) 0 z
  have h2 := alphaConj_adFunc_ckgFilter_eq_integral hD A 0 z
  simp only [Complex.ofReal_zero, mul_zero, alphaConj_zero_time, add_zero] at h1 h2
  rw [h1, h2, embedCopy_smul]
  congr 1
  let embCLM : Op d q Λ →L[ℂ] TensorOp m d q Λ :=
    ({ toFun := embedCopy c
       map_add' := embedCopy_add c
       map_smul' := embedCopy_smul c } : Op d q Λ →ₗ[ℂ] TensorOp m d q Λ).toContinuousLinearMap
  have hint := ckgFilter_integrable_time hD A 0 z
  simp only [add_zero] at hint
  have hcomm := embCLM.integral_comp_comm hint
  change _ = embCLM (∫ t : ℝ, _)
  rw [← hcomm]
  congr 1; funext t
  change (Complex.exp (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ))) •
      alphaConj (tensorHam (m := m) D) (Complex.I * (t : ℂ)) (embedCopy c A) =
    embedCopy c ((Complex.exp (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ))) •
      alphaConj D (Complex.I * (t : ℂ)) A)
  rw [embedCopy_smul, alphaConj_tensorHam_embedCopy]

private lemma embedCopy_lr_eq_embedCopySuperOp {m d q : ℕ} {Λ : Finset (Site d)}
    (c : Fin m) (L R : Op d q Λ) (Y : TensorOp m d q Λ) :
    embedCopy c L * Y - Y * embedCopy c R =
      embedCopySuperOp c
        ({ toFun := fun M => L * M - M * R
           map_add' := fun a b => by ext i j; simp [Matrix.mul_add, Matrix.add_mul]; ring
           map_smul' := fun r a => by ext i j; simp; ring } : SuperOp d q Λ) Y := by
  ext a b
  simp only [Matrix.sub_apply, Matrix.mul_apply, embedCopy, embedCopySuperOp,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  have hL : ∑ k : TensorConfig m d q Λ,
      (if ∀ c' : Fin m, c' ≠ c → a c' = k c' then L (a c) (k c) else 0) * Y k b =
      ∑ u : Config d q Λ, L (a c) u * Y (Function.update a c u) (Function.update b c (b c)) := by
    have hf_inj : Function.Injective (fun u : Config d q Λ => Function.update a c u) := by
      intro u₁ u₂ h; have := congrFun h c; simpa using this
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun u => Function.update a c u)))]
    · rw [Finset.sum_image (fun u₁ _ u₂ _ h => hf_inj h)]
      refine Finset.sum_congr rfl fun u _ => ?_
      have h1 : ∀ c' : Fin m, c' ≠ c → a c' = Function.update a c u c' :=
        fun c' hc' => by simp [Function.update_of_ne hc']
      rw [ite_eq_left_iff.mpr fun hn => absurd h1 hn, Function.update_self, Function.update_eq_self]
    · intro k _ hk
      have hnot : ¬ ∀ c' : Fin m, c' ≠ c → a c' = k c' := fun h => hk <|
        Finset.mem_image.mpr ⟨k c, Finset.mem_univ _, funext fun c' => by
          by_cases hc' : c' = c
          · subst hc'; simp
          · simp [Function.update_of_ne hc', h c' hc']⟩
      rw [ite_eq_right_iff.mpr fun h' => absurd h' hnot, zero_mul]
  have hR : ∑ k : TensorConfig m d q Λ,
      Y a k * (if ∀ c' : Fin m, c' ≠ c → k c' = b c' then R (k c) (b c) else 0) =
      ∑ v : Config d q Λ, Y (Function.update a c (a c)) (Function.update b c v) * R v (b c) := by
    have hf_inj : Function.Injective (fun v : Config d q Λ => Function.update b c v) := by
      intro v₁ v₂ h; have := congrFun h c; simpa using this
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun v => Function.update b c v)))]
    · rw [Finset.sum_image (fun v₁ _ v₂ _ h => hf_inj h)]
      refine Finset.sum_congr rfl fun v _ => ?_
      have h1 : ∀ c' : Fin m, c' ≠ c → Function.update b c v c' = b c' :=
        fun c' hc' => by simp [Function.update_of_ne hc']
      rw [ite_eq_left_iff.mpr fun hn => absurd h1 hn, Function.update_self, Function.update_eq_self]
    · intro k _ hk
      have hnot : ¬ ∀ c' : Fin m, c' ≠ c → k c' = b c' := fun h => hk <|
        Finset.mem_image.mpr ⟨k c, Finset.mem_univ _, funext fun c' => by
          by_cases hc' : c' = c
          · subst hc'; simp
          · simp [Function.update_of_ne hc', (h c' hc').symm]⟩
      rw [ite_eq_right_iff.mpr fun h' => absurd h' hnot, mul_zero]
  rw [hL, hR]

/-- **Exact copy-slicing identity for `tensorDirichlet`**:
`tensorDirichlet D Y = ∑ c, ∑ g₁, ∑ g₂, ckgDirichlet D (copySlice c Y g₁ g₂)`. -/
private lemma tensorDirichlet_eq_sum_slices {m d q : ℕ} {Λ : Finset (Site d)}
    {D : Op d q Λ} (hD : D.IsHermitian) (Y : TensorOp m d q Λ)
    (hint : ∀ (x : Site d) (hx : x ∈ Λ) (u : Fin (4 ^ q)),
      u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0) →
      MeasureTheory.Integrable (fun p : ℝ × ℝ =>
        ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2)) ^ 2)) :
    tensorDirichlet (m := m) D Y =
      ∑ c : Fin m, ∑ g₁ : RestConfig m d q Λ c, ∑ g₂ : RestConfig m d q Λ c,
        ckgDirichlet D (copySlice c Y g₁ g₂) := by
  unfold tensorDirichlet ckgDirichlet ckgDirichletSite
  refine Finset.sum_congr rfl fun c _ => ?_
  have hswap_x :
      (∑ g₁ : RestConfig m d q Λ c, ∑ g₂ : RestConfig m d q Λ c,
        ∑ x ∈ Λ.attach, ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
          ∫ p : ℝ × ℝ, ckgMuDensity p * (hsNorm (ckgB D x.2 u p.1 p.2 (copySlice c Y g₁ g₂))) ^ 2) =
      ∑ x ∈ Λ.attach, ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
        ∑ g₁ : RestConfig m d q Λ c, ∑ g₂ : RestConfig m d q Λ c,
          ∫ p : ℝ × ℝ, ckgMuDensity p * (hsNorm (ckgB D x.2 u p.1 p.2 (copySlice c Y g₁ g₂))) ^ 2 := by
    rw [Finset.sum_comm]
    calc ∑ g₂ : RestConfig m d q Λ c, ∑ g₁ : RestConfig m d q Λ c,
            ∑ x ∈ Λ.attach, ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
              ∫ p : ℝ × ℝ, ckgMuDensity p * (hsNorm (ckgB D x.2 u p.1 p.2 (copySlice c Y g₁ g₂))) ^ 2
        = ∑ g₂ : RestConfig m d q Λ c, ∑ x ∈ Λ.attach, ∑ g₁ : RestConfig m d q Λ c,
            ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
              ∫ p : ℝ × ℝ, ckgMuDensity p * (hsNorm (ckgB D x.2 u p.1 p.2 (copySlice c Y g₁ g₂))) ^ 2 :=
          Finset.sum_congr rfl fun g₂ _ => Finset.sum_comm
      _ = ∑ x ∈ Λ.attach, ∑ g₂ : RestConfig m d q Λ c, ∑ g₁ : RestConfig m d q Λ c,
            ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
              ∫ p : ℝ × ℝ, ckgMuDensity p * (hsNorm (ckgB D x.2 u p.1 p.2 (copySlice c Y g₁ g₂))) ^ 2 :=
          Finset.sum_comm
      _ = ∑ x ∈ Λ.attach, ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
            ∑ g₁ : RestConfig m d q Λ c, ∑ g₂ : RestConfig m d q Λ c,
              ∫ p : ℝ × ℝ, ckgMuDensity p * (hsNorm (ckgB D x.2 u p.1 p.2 (copySlice c Y g₁ g₂))) ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          calc ∑ g₂ : RestConfig m d q Λ c, ∑ g₁ : RestConfig m d q Λ c,
                  ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
                    ∫ p : ℝ × ℝ, ckgMuDensity p * (hsNorm (ckgB D x.2 u p.1 p.2 (copySlice c Y g₁ g₂))) ^ 2
              = ∑ g₂ : RestConfig m d q Λ c, ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
                  ∑ g₁ : RestConfig m d q Λ c,
                    ∫ p : ℝ × ℝ, ckgMuDensity p * (hsNorm (ckgB D x.2 u p.1 p.2 (copySlice c Y g₁ g₂))) ^ 2 :=
                Finset.sum_congr rfl fun g₂ _ => Finset.sum_comm
            _ = ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
                  ∑ g₂ : RestConfig m d q Λ c, ∑ g₁ : RestConfig m d q Λ c,
                    ∫ p : ℝ × ℝ, ckgMuDensity p * (hsNorm (ckgB D x.2 u p.1 p.2 (copySlice c Y g₁ g₂))) ^ 2 :=
                Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun u _ => Finset.sum_comm
  rw [hswap_x]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u hu => ?_
  have hpt : ∀ p : ℝ × ℝ,
      ckgMuDensity p * (hsNorm (
        alphaConj (tensorHam (m := m) D) (Complex.I * (p.1 : ℂ))
          (adFunc (tensorHam (m := m) D) (fun k => ckgFilter ckgFilterConst k p.2)
            (embedCopy c (onSitePauli x.2 u))) * Y -
        Y * alphaConj (tensorHam (m := m) D) (Complex.I * (p.1 : ℂ) + (1 / 2 : ℂ))
          (adFunc (tensorHam (m := m) D) (fun k => ckgFilter ckgFilterConst k p.2)
            (embedCopy c (onSitePauli x.2 u))))) ^ 2 =
      ∑ g₁ : RestConfig m d q Λ c, ∑ g₂ : RestConfig m d q Λ c,
        ckgMuDensity p * (hsNorm (ckgB D x.2 u p.1 p.2 (copySlice c Y g₁ g₂))) ^ 2 := by
    intro p
    rw [adFunc_ckgFilter_tensorHam_embedCopy c hD, alphaConj_tensorHam_embedCopy,
      alphaConj_tensorHam_embedCopy, embedCopy_lr_eq_embedCopySuperOp]
    change ckgMuDensity p * (hsNorm (embedCopySuperOp c (ckgBLin D x.2 u p.1 p.2) Y)) ^ 2 = _
    rw [hsNorm_sq_embedCopySuperOp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g₁ _ => Finset.mul_sum ..
  simp_rw [hpt]
  rw [MeasureTheory.integral_finsetSum]
  · refine Finset.sum_congr rfl fun g₁ _ => MeasureTheory.integral_finsetSum _ fun g₂ _ =>
      integrable_ckgB_of_superOp hD x.2 u (copySlice c Y g₁ g₂) (hint x.1 x.2 u hu)
  · intro g₁ _
    exact MeasureTheory.integrable_finsetSum _ fun g₂ _ =>
      integrable_ckgB_of_superOp hD x.2 u (copySlice c Y g₁ g₂) (hint x.1 x.2 u hu)

/-- **Part (1) of Proposition 4.2** on all `m ≥ 1` independent tensor copies
(including arbitrary entangled complex `Y : TensorOp m d q Λ`), requiring ONLY `hLem41`. -/
theorem prop_4_2_part1_from_lem_4_1 {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (LR : LiebRobinsonInputs d q r₀ J) (FA : ClassicalFourierInputs)
    (CDL : CitedCKGAndCDL d q r₀ J)
    (hLem41 : ∀ (C_u c_u θ_u : ℝ), 0 < C_u → 0 < c_u → 0 < θ_u → θ_u ≤ 1 →
      ∃ C_star : ℝ, 0 < C_star ∧
        ∀ p : ℝ, 0 < p → ∃ R₀ : ℕ, 1 ≤ R₀ ∧
          ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
            ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
              let D := partialInsertionHam I Λ y s
              ∀ (U Uinv : SuperOp d q Λ), IsFirstTransport D C_u c_u θ_u U Uinv →
                ∀ R : ℕ, R₀ ≤ R → ∀ (x : Site d), x ∈ Λ → ∀ (Y : Op d q Λ),
                  hsNorm Y = 1 →
                  ckgDirichletOn (B := ball Λ x R) (Finset.filter_subset _ _) D Y ≤
                    Real.exp (-C_star * (R : ℝ) ^ (6 * d)) →
                  (hsNorm (transportedQ U Uinv x Y)) ^ 2 ≤ (R : ℝ) ^ (-p)) :
    ∀ (C_u c_u θ_u : ℝ), 0 < C_u → 0 < c_u → 0 < θ_u → θ_u ≤ 1 →
      ∃ C : ℝ, 0 < C ∧
        ∀ (m : ℕ), 1 ≤ m →
          ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
            ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
              let D := partialInsertionHam I Λ y s
              ∀ (U Uinv : SuperOp d q Λ), IsFirstTransport D C_u c_u θ_u U Uinv →
                ∀ (Y : TensorOp m d q Λ),
                  ∑ c : Fin m, ∑ x ∈ Λ,
                    (hsNorm (embedCopySuperOp c (transportedQ U Uinv x) Y)) ^ 2 ≤
                    C * tensorDirichlet (m := m) D Y := by
  obtain ⟨_, _, _, _, h12_a, _, _⟩ := lem_1_2_local_estimates_proved LR FA CDL
  intro C_u c_u θ_u hCu hcu hθu0 hθu1
  obtain ⟨C, hC, hsingle⟩ := prop_4_2_single_copy_from_lem_4_1 Fam LR FA CDL hLem41
    C_u c_u θ_u hCu hcu hθu0 hθu1
  refine ⟨C, hC, ?_⟩
  intro m _ I Λ hFam y hy s hs D U Uinv hT Y
  have hD_herm : D.IsHermitian := partialInsertionHam_isHermitian I Λ y s
  let I' := scaleIncidentInteraction I y s hs
  have hD_eq : D = inducedHam I' Λ := (inducedHam_scaleIncidentInteraction I Λ y s hs).symm
  have hint : ∀ (x : Site d) (hx : x ∈ Λ) (u : Fin (4 ^ q)),
      u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0) →
      MeasureTheory.Integrable (fun p : ℝ × ℝ =>
        ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2)) ^ 2) := fun x hx u hu => by
    have h := (h12_a I' Λ ∅ (Finset.empty_subset Λ) x hx 0 0 Matrix.isHermitian_zero
      (Finset.disjoint_empty_right _)).1 u hu
    simpa [embedOp_zero, ← hD_eq] using h.1
  rw [tensorDirichlet_eq_sum_slices hD_herm Y hint, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [Finset.mul_sum]
  simp_rw [hsNorm_sq_embedCopySuperOp c]
  calc ∑ x ∈ Λ, ∑ g₁ : RestConfig m d q Λ c, ∑ g₂ : RestConfig m d q Λ c,
          (hsNorm (transportedQ U Uinv x (copySlice c Y g₁ g₂))) ^ 2
      = ∑ g₁ : RestConfig m d q Λ c, ∑ g₂ : RestConfig m d q Λ c,
          ∑ x ∈ Λ, (hsNorm (transportedQ U Uinv x (copySlice c Y g₁ g₂))) ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun g₁ _ => Finset.sum_comm
    _ ≤ ∑ g₁ : RestConfig m d q Λ c, C * ∑ g₂ : RestConfig m d q Λ c,
          ckgDirichlet D (copySlice c Y g₁ g₂) := by
        refine Finset.sum_le_sum fun g₁ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun g₂ _ => hsingle I Λ hFam y hy s hs U Uinv hT (copySlice c Y g₁ g₂)

end TensorCopySlicing

/-! ### Section 5: Single-copy quasilocal-norm bound and Part (2) (CDL Condition 6.3) -/

section QuasilocalActionEnergy

/-- Every superoperator `T : SuperOp d q Λ` is supported in `Λ`. -/
private lemma superOpSupportedIn_univ {d q : ℕ} {Λ : Finset (Site d)} (T : SuperOp d q Λ) :
    SuperOpSupportedIn Λ (Finset.Subset.refl Λ) T := by
  refine ⟨T, fun A B => ?_⟩
  have hA : ∀ M : Op d q Λ, embedOp (Finset.Subset.refl Λ) M = M := fun M => by
    ext a b; simp [embedOp]
  have hΛ_eq : Λ \ Λ = ∅ := Finset.sdiff_self Λ
  let e0 : Config d q (Λ \ Λ) :=
    fun z => False.elim (Finset.notMem_empty z.1 (by simpa [hΛ_eq] using z.2))
  have hB : embedOp (Finset.sdiff_subset (s := Λ) (t := Λ)) B = (B e0 e0) • (1 : Op d q Λ) := by
    ext a b
    simp only [embedOp, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left_iff.mpr (fun hn => absurd (fun _ _ => rfl) hn),
        ite_eq_left_iff.mpr (fun hn => absurd rfl hn), mul_one]
      congr 1 <;> funext z <;> exact False.elim (Finset.notMem_empty z.1 (by simpa [hΛ_eq] using z.2))
    · rw [ite_eq_right_iff.mpr fun h => absurd h hab, mul_zero]
      have hnot : ¬ ∀ i : Λ, i.1 ∉ Λ \ Λ → a i = b i := fun h =>
        hab (funext fun i => h i (by rw [hΛ_eq]; exact Finset.notMem_empty _))
      rw [ite_eq_right_iff.mpr fun h => absurd h hnot]
  rw [hA A, hA (T A), hB, Matrix.mul_smul, Matrix.mul_one, map_smul, Matrix.mul_smul, Matrix.mul_one]

/-- The set of finite ball-decomposition weights in `quasilocalNorm p x T` is always nonempty
for `x ∈ Λ` and bounded below by `0`. -/
private lemma quasilocalNorm_set_nonempty {d q : ℕ} {Λ : Finset (Site d)}
    (p : ℝ) {x : Site d} (hx : x ∈ Λ) (T : SuperOp d q Λ) :
    ({ val : ℝ | ∃ (R : ℕ) (Tr : ℕ → SuperOp d q Λ),
      (∀ r ≤ R, SuperOpSupportedIn (ball Λ x r) (Finset.filter_subset _ _) (Tr r)) ∧
      T = ∑ r ∈ Finset.range (R + 1), Tr r ∧
      val = ∑ r ∈ Finset.range (R + 1), (1 + (r : ℝ)) ^ p * superOpHSNorm (Tr r) }).Nonempty := by
  let R : ℕ := diam Λ
  let Tr : ℕ → SuperOp d q Λ := fun r => if r = R then T else 0
  refine ⟨∑ r ∈ Finset.range (R + 1), (1 + (r : ℝ)) ^ p * superOpHSNorm (Tr r), R, Tr, ?_, ?_, rfl⟩
  · intro r _
    dsimp only [Tr]
    split_ifs with hr
    · subst hr
      exact superOpSupportedIn_congr (Finset.Subset.refl Λ) (Finset.filter_subset _ _)
        (ball_eq_univ_of_diam_le hx le_rfl).symm (superOpSupportedIn_univ T)
    · exact ⟨0, fun A B => by ext a b; simp [embedOp, Matrix.mul_apply]⟩
  · rw [Finset.sum_eq_single R]
    · simp [Tr]
    · intro r _ hr; simp [Tr, hr]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self R)) h

/-- Single-copy quasilocal action-energy bound for ANY complex `Z : Op d q Λ`, ANY
`T : SuperOp d q Λ` with `T (gibbsPurif D) = 0`, and ANY fixed real exponent `p > d + 1`. -/
private lemma hsNorm_sq_quasilocal_le_ballExc {d q : ℕ}
    {C_u c_u θ_u : ℝ} (hCu : 0 < C_u) (hcu : 0 < c_u) (hθu0 : 0 < θ_u) (hθu1 : θ_u ≤ 1)
    (p₀ : ℝ) (hp₀ : ((d + 1 : ℕ) : ℝ) < p₀) :
    ∃ C_dec : ℝ, 0 < C_dec ∧
      ∀ (Λ : Finset (Site d)) (D : Op d q Λ) (U Uinv : SuperOp d q Λ),
        IsFirstTransport D C_u c_u θ_u U Uinv →
        let L_cut : ℕ := 2 ^ (diam Λ + 1) + 1
        ∀ (x : Site d), x ∈ Λ → ∀ (T : SuperOp d q Λ), T (gibbsPurif D) = 0 →
          ∀ (Z : Op d q Λ),
            (hsNorm (T Z)) ^ 2 ≤
              C_dec * (quasilocalNorm p₀ x T) ^ 2 *
                ∑ s ∈ Finset.range L_cut,
                  (1 + (s : ℝ)) ^ (-p₀) * (hsNorm (transportedBallExc U Uinv x s Z)) ^ 2 := by
  have hp1 : 1 < p₀ := by push_cast at hp₀; linarith
  have hp₀_pos : 0 < p₀ := lt_trans zero_lt_one hp1
  let m_p : ℕ := Nat.ceil p₀
  have hp_le_mp : p₀ ≤ (m_p : ℝ) := Nat.le_ceil p₀
  obtain ⟨C_abs, hC_abs, habs⟩ := pow_mul_exp_neg_rpow_le (d + m_p) hcu hθu0
  let C_step : ℝ := 2 * ((3 : ℝ) ^ p₀ +
    C_u * (3 : ℝ) ^ d * (3 : ℝ) ^ m_p * (C_abs * Real.exp c_u))
  have hC_step_pos : 0 < C_step := by positivity
  let C_dyad : ℝ := max 1 (C_step * (2 : ℝ) ^ p₀)
  have hC_dyad_pos : 0 < C_dyad := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hsumm : Summable (fun s : ℕ => (((s + 1 : ℕ) : ℝ) ^ p₀)⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr hp1).comp_injective Nat.succ_injective
  let S_wt : ℝ := ∑' s : ℕ, (((s + 1 : ℕ) : ℝ) ^ p₀)⁻¹
  have hSwt_pos : 0 < S_wt := by
    have h0 : 0 < (((0 + 1 : ℕ) : ℝ) ^ p₀)⁻¹ := by positivity
    exact lt_of_lt_of_le h0 (hsumm.le_tsum 0 fun _ _ => by positivity)
  let C_dec : ℝ := S_wt * C_dyad ^ 2
  refine ⟨C_dec, by positivity, ?_⟩
  intro Λ D U Uinv hT L_cut x hx T hT0 Z
  let K : ℕ := diam Λ + 1
  let rad : ℕ → ℕ := fun k => match k with | 0 => 0 | k' + 1 => 2 ^ k'
  have hrad_strict : StrictMono rad := by
    intro a b hab
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b' => exact Nat.one_le_two_pow
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' => exact Nat.pow_lt_pow_right (by norm_num) (Nat.lt_of_succ_lt_succ hab)
  have hrad_end : diam Λ ≤ rad (K + 1) := by
    change diam Λ ≤ 2 ^ (diam Λ + 1)
    exact le_of_lt (lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self)
  have hrad_doub : ∀ k : ℕ, 1 + (rad (k + 1) : ℝ) ≤ 2 * (1 + (rad k : ℝ)) := by
    intro k
    cases k with
    | zero => norm_num [rad]
    | succ k' =>
      dsimp only [rad]
      rw [pow_succ']
      push_cast; linarith
  let A_val : ℝ := Real.sqrt (C_dec * ∑ s ∈ Finset.range L_cut,
    (1 + (s : ℝ)) ^ (-p₀) * (hsNorm (transportedBallExc U Uinv x s Z)) ^ 2)
  have hA_nn : 0 ≤ A_val := Real.sqrt_nonneg _
  have hbound_decomp : ∀ val ∈ { val : ℝ | ∃ (R : ℕ) (Tr : ℕ → SuperOp d q Λ),
      (∀ r ≤ R, SuperOpSupportedIn (ball Λ x r) (Finset.filter_subset _ _) (Tr r)) ∧
      T = ∑ r ∈ Finset.range (R + 1), Tr r ∧
      val = ∑ r ∈ Finset.range (R + 1), (1 + (r : ℝ)) ^ p₀ * superOpHSNorm (Tr r) },
      hsNorm (T Z) ≤ A_val * val := by
    rintro val ⟨R, Tr, hTr_supp, hT_sum, rfl⟩
    set Q : ℝ := ∑ r ∈ Finset.range (R + 1), (1 + (r : ℝ)) ^ p₀ * superOpHSNorm (Tr r)
    have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun r _ => mul_nonneg (by positivity) (superOpHSNorm_nonneg _)
    have hT_norm : superOpHSNorm T ≤ Q := by
      have htri : ∀ (S_f : Finset ℕ) (f : ℕ → SuperOp d q Λ),
          superOpHSNorm (∑ r ∈ S_f, f r) ≤ ∑ r ∈ S_f, superOpHSNorm (f r) := by
        intro S_f f
        induction S_f using Finset.induction_on with
        | empty => exact superOpHSNorm_le_of_bound 0 le_rfl fun Y => by simp [hsNorm_zero]
        | insert a S_f ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact le_trans (superOpHSNorm_add_le _ _) (add_le_add le_rfl ih)
      rw [hT_sum]
      refine le_trans (htri _ _) (Finset.sum_le_sum fun r _ => ?_)
      have h1 : (1 : ℝ) ≤ (1 + (r : ℝ)) ^ p₀ :=
        Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) r]) hp₀_pos.le
      exact le_mul_of_one_le_left (superOpHSNorm_nonneg _) h1
    have hkill_s : ∀ (s : ℕ) (W : Op d q Λ),
        hsNorm (T (transportedProdP U Uinv (ball Λ x s) W)) ≤
          C_step * (1 + (s : ℝ)) ^ (-p₀) * Q * hsNorm W := by
      intro s W
      let L : ℕ := s / 2
      let r_buf : ℕ := s - L
      let S_lo : Finset ℕ := (Finset.range (R + 1)).filter (fun r => r ≤ L)
      let S_hi : Finset ℕ := (Finset.range (R + 1)).filter (fun r => ¬ r ≤ L)
      let Φ₀ : SuperOp d q Λ := ∑ r ∈ S_lo, Tr r
      have hΦ₀_supp : SuperOpSupportedIn (ball Λ x L) (Finset.filter_subset _ _) Φ₀ := by
        refine superOpSupportedIn_sum S_lo Tr fun r hr => ?_
        have hrf := Finset.mem_filter.mp hr
        have hrR : r ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hrf.1)
        exact superOpSupportedIn_mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          (fun z hz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
            le_trans (Finset.mem_filter.mp hz).2 hrf.2⟩) (hTr_supp r hrR)
      have hnbhd : nbhd Λ (ball Λ x L) r_buf ⊆ ball Λ x s := by
        refine (nbhd_ball_subset_ball Λ x L r_buf).trans ?_
        have heq : L + r_buf = s := by dsimp only [L, r_buf]; omega
        rw [heq]
      have htri_so : ∀ (S_f : Finset ℕ) (f : ℕ → SuperOp d q Λ),
          superOpHSNorm (∑ r ∈ S_f, f r) ≤ ∑ r ∈ S_f, superOpHSNorm (f r) := by
        intro S_f f
        induction S_f using Finset.induction_on with
        | empty => exact superOpHSNorm_le_of_bound 0 le_rfl fun Y => by simp [hsNorm_zero]
        | insert a S_f ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact le_trans (superOpHSNorm_add_le _ _) (add_le_add le_rfl ih)
      have hT_sub_Φ₀ : T - Φ₀ = ∑ r ∈ S_hi, Tr r := by
        have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (R + 1)) (fun r => r ≤ L) Tr
        rw [hT_sum, ← hsplit]; dsimp only [Φ₀, S_lo, S_hi]; abel
      have hdiff_bd : superOpHSNorm (T - Φ₀) ≤ (1 + (L : ℝ)) ^ (-p₀) * Q := by
        rw [hT_sub_Φ₀]
        calc superOpHSNorm (∑ r ∈ S_hi, Tr r)
            ≤ ∑ r ∈ S_hi, superOpHSNorm (Tr r) := htri_so S_hi Tr
          _ ≤ ∑ r ∈ S_hi, (1 + (L : ℝ)) ^ (-p₀) * ((1 + (r : ℝ)) ^ p₀ * superOpHSNorm (Tr r)) := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hrf := Finset.mem_filter.mp hr
              have hLr : (1 + (L : ℝ)) ≤ 1 + (r : ℝ) := by
                have : L ≤ r := by omega
                exact_mod_cast Nat.add_le_add_left this 1
              have hpow : (1 + (L : ℝ)) ^ p₀ ≤ (1 + (r : ℝ)) ^ p₀ :=
                Real.rpow_le_rpow (by positivity) hLr hp₀_pos.le
              have h1 : 1 ≤ (1 + (L : ℝ)) ^ (-p₀) * (1 + (r : ℝ)) ^ p₀ := by
                rw [Real.rpow_neg (by positivity), inv_mul_eq_div,
                  one_le_div (Real.rpow_pos_of_pos (by positivity) _)]
                exact hpow
              calc superOpHSNorm (Tr r)
                  = 1 * superOpHSNorm (Tr r) := (one_mul _).symm
                _ ≤ ((1 + (L : ℝ)) ^ (-p₀) * (1 + (r : ℝ)) ^ p₀) * superOpHSNorm (Tr r) :=
                    mul_le_mul_of_nonneg_right h1 (superOpHSNorm_nonneg _)
                _ = _ := by ring
          _ = (1 + (L : ℝ)) ^ (-p₀) * ∑ r ∈ S_hi, (1 + (r : ℝ)) ^ p₀ * superOpHSNorm (Tr r) :=
              (Finset.mul_sum ..).symm
          _ ≤ (1 + (L : ℝ)) ^ (-p₀) * Q := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun r _ _ => mul_nonneg (by positivity) (superOpHSNorm_nonneg _)
      have hΦ₀_norm : superOpHSNorm Φ₀ ≤ Q := by
        dsimp only [Φ₀]
        calc superOpHSNorm (∑ r ∈ S_lo, Tr r)
            ≤ ∑ r ∈ S_lo, superOpHSNorm (Tr r) := htri_so S_lo Tr
          _ ≤ ∑ r ∈ S_lo, (1 + (r : ℝ)) ^ p₀ * superOpHSNorm (Tr r) := by
              refine Finset.sum_le_sum fun r _ => le_mul_of_one_le_left (superOpHSNorm_nonneg _)
                (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) r]) hp₀_pos.le)
          _ ≤ Q := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun r _ _ => mul_nonneg (by positivity) (superOpHSNorm_nonneg _)
      have hkill := hsNorm_local_kill_prodP_le (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        hnbhd hT hT0 hΦ₀_supp W
      have hL_card : ((ball Λ x L).card : ℝ) ≤ ((2 * L + 1) ^ d : ℝ) := by
        exact_mod_cast (proof_core_lattice_and_coloring.2.2.1 d Λ x L)
      have hL_rpow : (1 + (L : ℝ)) ^ (-p₀) ≤ (3 : ℝ) ^ p₀ * (1 + (s : ℝ)) ^ (-p₀) := by
        have h3L : 1 + (s : ℝ) ≤ 3 * (1 + (L : ℝ)) := by
          have : s ≤ 2 * L + 1 := by dsimp only [L]; omega
          have hR : (s : ℝ) ≤ 2 * (L : ℝ) + 1 := by exact_mod_cast this
          linarith [Nat.cast_nonneg (α := ℝ) L]
        have hpow := Real.rpow_le_rpow (by positivity) h3L hp₀_pos.le
        rw [Real.mul_rpow (by norm_num) (by positivity)] at hpow
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
          inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos (by positivity) _)]
        have hpos_s : 0 < (1 + (s : ℝ)) ^ p₀ := Real.rpow_pos_of_pos (by positivity) _
        calc (1 : ℝ) = (1 + (s : ℝ)) ^ p₀ * ((1 + (s : ℝ)) ^ p₀)⁻¹ := (mul_inv_cancel₀ hpos_s.ne').symm
          _ ≤ ((3 : ℝ) ^ p₀ * (1 + (L : ℝ)) ^ p₀) * ((1 + (s : ℝ)) ^ p₀)⁻¹ :=
              mul_le_mul_of_nonneg_right hpow (by positivity)
          _ = (3 : ℝ) ^ p₀ * ((1 + (s : ℝ)) ^ p₀)⁻¹ * (1 + (L : ℝ)) ^ p₀ := by ring
      have hexp_s : ((2 * L + 1) ^ d : ℝ) * Real.exp (-c_u * (r_buf : ℝ) ^ θ_u) ≤
          (3 : ℝ) ^ d * (3 : ℝ) ^ m_p * (C_abs * Real.exp c_u) * (1 + (s : ℝ)) ^ (-p₀) := by
        have h2L : ((2 * L + 1) ^ d : ℝ) ≤ (3 : ℝ) ^ d * (1 + (r_buf : ℝ)) ^ d := by
          have hLr : L ≤ r_buf := by dsimp only [L, r_buf]; omega
          have h1 : (2 * (L : ℝ) + 1) ≤ 3 * (1 + (r_buf : ℝ)) := by
            have hLrR : (L : ℝ) ≤ (r_buf : ℝ) := by exact_mod_cast hLr
            linarith [Nat.cast_nonneg (α := ℝ) r_buf]
          calc ((2 * L + 1) ^ d : ℝ) = (2 * (L : ℝ) + 1) ^ d := by rfl
            _ ≤ (3 * (1 + (r_buf : ℝ))) ^ d := pow_le_pow_left₀ (by positivity) h1 d
            _ = (3 : ℝ) ^ d * (1 + (r_buf : ℝ)) ^ d := mul_pow ..
        have h1s : 1 + (s : ℝ) ≤ 3 * (1 + (r_buf : ℝ)) := by
          have : s ≤ 2 * r_buf := by dsimp only [L, r_buf]; omega
          have hR : (s : ℝ) ≤ 2 * (r_buf : ℝ) := by exact_mod_cast this
          linarith [Nat.cast_nonneg (α := ℝ) r_buf]
        have h1s_pow : (1 + (s : ℝ)) ^ p₀ ≤ (3 : ℝ) ^ m_p * (1 + (r_buf : ℝ)) ^ m_p := by
          have hle_mp : (1 + (s : ℝ)) ^ p₀ ≤ (1 + (s : ℝ)) ^ (m_p : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) s]) hp_le_mp
          rw [Real.rpow_natCast] at hle_mp
          calc (1 + (s : ℝ)) ^ p₀ ≤ (1 + (s : ℝ)) ^ m_p := hle_mp
            _ ≤ (3 * (1 + (r_buf : ℝ))) ^ m_p := pow_le_pow_left₀ (by positivity) h1s m_p
            _ = (3 : ℝ) ^ m_p * (1 + (r_buf : ℝ)) ^ m_p := mul_pow ..
        have hrp1 := nat_add_one_rpow_le hθu0 hθu1 r_buf
        have hexp_shift : Real.exp (-c_u * (r_buf : ℝ) ^ θ_u) ≤
            Real.exp c_u * Real.exp (-c_u * (1 + (r_buf : ℝ)) ^ θ_u) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
        have hpos_s : 0 < (1 + (s : ℝ)) ^ p₀ := Real.rpow_pos_of_pos (by positivity) _
        rw [Real.rpow_neg (by positivity)]
        have hmul : ((2 * L + 1) ^ d : ℝ) * Real.exp (-c_u * (r_buf : ℝ) ^ θ_u) * (1 + (s : ℝ)) ^ p₀ ≤
            (3 : ℝ) ^ d * (3 : ℝ) ^ m_p * (C_abs * Real.exp c_u) := by
          calc ((2 * L + 1) ^ d : ℝ) * Real.exp (-c_u * (r_buf : ℝ) ^ θ_u) * (1 + (s : ℝ)) ^ p₀
              ≤ ((3 : ℝ) ^ d * (1 + (r_buf : ℝ)) ^ d) *
                  (Real.exp c_u * Real.exp (-c_u * (1 + (r_buf : ℝ)) ^ θ_u)) *
                  ((3 : ℝ) ^ m_p * (1 + (r_buf : ℝ)) ^ m_p) := by
                exact mul_le_mul (mul_le_mul h2L hexp_shift (Real.exp_pos _).le (by positivity))
                  h1s_pow hpos_s.le (by positivity)
            _ = (3 : ℝ) ^ d * (3 : ℝ) ^ m_p *
                  ((1 + (r_buf : ℝ)) ^ (d + m_p) * Real.exp (-c_u * (1 + (r_buf : ℝ)) ^ θ_u)) *
                  Real.exp c_u := by
                have hpow2 : (1 + (r_buf : ℝ)) ^ d * (1 + (r_buf : ℝ)) ^ m_p =
                    (1 + (r_buf : ℝ)) ^ (d + m_p) := (pow_add _ _ _).symm
                linear_combination (3 : ℝ) ^ d * (3 : ℝ) ^ m_p * Real.exp c_u *
                  Real.exp (-c_u * (1 + (r_buf : ℝ)) ^ θ_u) * hpow2
            _ ≤ (3 : ℝ) ^ d * (3 : ℝ) ^ m_p * C_abs * Real.exp c_u := by
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (habs (1 + (r_buf : ℝ)) (by positivity)) (by positivity))
                  (Real.exp_pos _).le
            _ = _ := by ring
        calc ((2 * L + 1) ^ d : ℝ) * Real.exp (-c_u * (r_buf : ℝ) ^ θ_u)
            = (((2 * L + 1) ^ d : ℝ) * Real.exp (-c_u * (r_buf : ℝ) ^ θ_u) * (1 + (s : ℝ)) ^ p₀) *
                ((1 + (s : ℝ)) ^ p₀)⁻¹ := by field_simp [hpos_s.ne']
          _ ≤ (3 : ℝ) ^ d * (3 : ℝ) ^ m_p * (C_abs * Real.exp c_u) * ((1 + (s : ℝ)) ^ p₀)⁻¹ :=
              mul_le_mul_of_nonneg_right hmul (by positivity)
      refine le_trans hkill (mul_le_mul_of_nonneg_right ?_ (hsNorm_nonneg_mat W))
      have hterm2 : C_u * ((ball Λ x L).card : ℝ) * superOpHSNorm Φ₀ * Real.exp (-c_u * (r_buf : ℝ) ^ θ_u) ≤
          C_u * (3 : ℝ) ^ d * (3 : ℝ) ^ m_p * (C_abs * Real.exp c_u) *
            (1 + (s : ℝ)) ^ (-p₀) * Q := by
        calc C_u * ((ball Λ x L).card : ℝ) * superOpHSNorm Φ₀ * Real.exp (-c_u * (r_buf : ℝ) ^ θ_u)
            ≤ C_u * ((2 * L + 1) ^ d : ℝ) * Q * Real.exp (-c_u * (r_buf : ℝ) ^ θ_u) := by
              exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hL_card hCu.le)
                hΦ₀_norm (superOpHSNorm_nonneg _) (by positivity)) (Real.exp_pos _).le
          _ = C_u * (((2 * L + 1) ^ d : ℝ) * Real.exp (-c_u * (r_buf : ℝ) ^ θ_u)) * Q := by ring
          _ ≤ C_u * ((3 : ℝ) ^ d * (3 : ℝ) ^ m_p * (C_abs * Real.exp c_u) *
                (1 + (s : ℝ)) ^ (-p₀)) * Q :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_s hCu.le) hQ_nn
          _ = _ := by ring
      have hterm1 : superOpHSNorm (T - Φ₀) ≤ (3 : ℝ) ^ p₀ * (1 + (s : ℝ)) ^ (-p₀) * Q :=
        le_trans hdiff_bd (mul_le_mul_of_nonneg_right hL_rpow hQ_nn)
      have hsum12 := add_le_add hterm1 hterm2
      have h2 := mul_le_mul_of_nonneg_left hsum12 zero_le_two
      refine le_trans h2 ?_
      dsimp only [C_step]
      exact le_of_eq (by ring)
    let pieces : ℕ → Op d q Λ := fun k => match k with
      | 0 => transportedBallExc U Uinv x (rad 0) Z
      | k' + 1 => transportedProdP U Uinv (ball Λ x (rad k'))
          (transportedBallExc U Uinv x (rad (k' + 1)) Z)
    have htele : Z - transportedProdP U Uinv Λ Z = ∑ k ∈ Finset.range (K + 2), pieces k := by
      rw [Finset.sum_range_succ']
      dsimp only [pieces]
      have hinner : ∀ k' : ℕ,
          transportedProdP U Uinv (ball Λ x (rad k')) (transportedBallExc U Uinv x (rad (k' + 1)) Z) =
          transportedProdP U Uinv (ball Λ x (rad k')) Z -
          transportedProdP U Uinv (ball Λ x (rad (k' + 1))) Z := fun k' => by
        unfold transportedBallExc; simp only [LinearMap.sub_apply, LinearMap.id_apply]
        have hsub : ball Λ x (rad k') ⊆ ball Λ x (rad (k' + 1)) := fun z hz =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
            le_trans (Finset.mem_filter.mp hz).2 (hrad_strict.monotone (Nat.le_succ k'))⟩
        exact (transportedProdP_sub_eq hT hsub Z).symm
      simp_rw [hinner]
      rw [Finset.sum_range_sub' (fun k' => transportedProdP U Uinv (ball Λ x (rad k')) Z) (K + 1),
        ball_eq_univ_of_diam_le hx hrad_end]
      unfold transportedBallExc; simp only [LinearMap.sub_apply, LinearMap.id_apply]
      abel
    have hTZ_eq : T Z = ∑ k ∈ Finset.range (K + 2), T (pieces k) := by
      have h0 := apply_transportedProdP_univ_eq_zero hT hT0 Z
      rw [← map_sum, ← htele, map_sub, h0, sub_zero]
    have hpiece_bd : ∀ k ∈ Finset.range (K + 2),
        hsNorm (T (pieces k)) ≤
          C_dyad * Q * (1 + (rad k : ℝ)) ^ (-p₀) * hsNorm (transportedBallExc U Uinv x (rad k) Z) := by
      intro k _
      cases k with
      | zero =>
        dsimp only [pieces, rad]
        simp only [Nat.cast_zero, add_zero, Real.one_rpow, mul_one]
        calc hsNorm (T (transportedBallExc U Uinv x 0 Z))
            ≤ superOpHSNorm T * hsNorm (transportedBallExc U Uinv x 0 Z) := hsNorm_apply_le T _
          _ ≤ Q * hsNorm (transportedBallExc U Uinv x 0 Z) :=
              mul_le_mul_of_nonneg_right hT_norm (hsNorm_nonneg_mat _)
          _ = 1 * (Q * hsNorm (transportedBallExc U Uinv x 0 Z)) := (one_mul _).symm
          _ ≤ C_dyad * (Q * hsNorm (transportedBallExc U Uinv x 0 Z)) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hQ_nn (hsNorm_nonneg_mat _))
          _ = C_dyad * Q * hsNorm (transportedBallExc U Uinv x 0 Z) := by ring
      | succ k' =>
        dsimp only [pieces]
        have hk := hkill_s (rad k') (transportedBallExc U Uinv x (rad (k' + 1)) Z)
        have hdoub : (1 + (rad k' : ℝ)) ^ (-p₀) ≤ (2 : ℝ) ^ p₀ * (1 + (rad (k' + 1) : ℝ)) ^ (-p₀) := by
          have h1 := hrad_doub k'
          have hpow := Real.rpow_le_rpow (by positivity) h1 hp₀_pos.le
          rw [Real.mul_rpow (by norm_num) (by positivity)] at hpow
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
            inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos (by positivity) _)]
          have hpos : 0 < (1 + (rad (k' + 1) : ℝ)) ^ p₀ := Real.rpow_pos_of_pos (by positivity) _
          calc (1 : ℝ) = (1 + (rad (k' + 1) : ℝ)) ^ p₀ * ((1 + (rad (k' + 1) : ℝ)) ^ p₀)⁻¹ :=
                (mul_inv_cancel₀ hpos.ne').symm
            _ ≤ ((2 : ℝ) ^ p₀ * (1 + (rad k' : ℝ)) ^ p₀) * ((1 + (rad (k' + 1) : ℝ)) ^ p₀)⁻¹ :=
                mul_le_mul_of_nonneg_right hpow (by positivity)
            _ = (2 : ℝ) ^ p₀ * ((1 + (rad (k' + 1) : ℝ)) ^ p₀)⁻¹ * (1 + (rad k' : ℝ)) ^ p₀ := by ring
        have hC_ge : C_step * (2 : ℝ) ^ p₀ ≤ C_dyad := le_max_right _ _
        calc hsNorm (T (transportedProdP U Uinv (ball Λ x (rad k'))
                (transportedBallExc U Uinv x (rad (k' + 1)) Z)))
            ≤ C_step * (1 + (rad k' : ℝ)) ^ (-p₀) * Q *
                hsNorm (transportedBallExc U Uinv x (rad (k' + 1)) Z) := hk
          _ ≤ C_step * ((2 : ℝ) ^ p₀ * (1 + (rad (k' + 1) : ℝ)) ^ (-p₀)) * Q *
                hsNorm (transportedBallExc U Uinv x (rad (k' + 1)) Z) := by
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hdoub hC_step_pos.le) hQ_nn) (hsNorm_nonneg_mat _)
          _ = (C_step * (2 : ℝ) ^ p₀) * Q * (1 + (rad (k' + 1) : ℝ)) ^ (-p₀) *
                hsNorm (transportedBallExc U Uinv x (rad (k' + 1)) Z) := by ring
          _ ≤ C_dyad * Q * (1 + (rad (k' + 1) : ℝ)) ^ (-p₀) *
                hsNorm (transportedBallExc U Uinv x (rad (k' + 1)) Z) := by
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hC_ge hQ_nn) (by positivity)) (hsNorm_nonneg_mat _)
    have htri_sum : ∀ (S_f : Finset ℕ) (f : ℕ → Op d q Λ),
        hsNorm (∑ k ∈ S_f, f k) ≤ ∑ k ∈ S_f, hsNorm (f k) := by
      intro S_f f
      induction S_f using Finset.induction_on with
      | empty => simp [hsNorm_zero]
      | insert a S_f ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact le_trans (hsNorm_add_le _ _) (add_le_add le_rfl ih)
    have hTZ_le : hsNorm (T Z) ≤
        C_dyad * Q * ∑ k ∈ Finset.range (K + 2),
          (1 + (rad k : ℝ)) ^ (-p₀) * hsNorm (transportedBallExc U Uinv x (rad k) Z) := by
      rw [hTZ_eq, Finset.mul_sum]
      refine le_trans (htri_sum _ _) (Finset.sum_le_sum fun k hk => ?_)
      have h := hpiece_bd k hk
      linarith
    have hsq_TZ : (hsNorm (T Z)) ^ 2 ≤ (A_val * Q) ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (K + 2))
        (fun k => (1 + (rad k : ℝ)) ^ (-p₀ / 2))
        (fun k => (1 + (rad k : ℝ)) ^ (-p₀ / 2) * hsNorm (transportedBallExc U Uinv x (rad k) Z))
      have hrew1 : ∀ k ∈ Finset.range (K + 2),
          (1 + (rad k : ℝ)) ^ (-p₀ / 2) *
            ((1 + (rad k : ℝ)) ^ (-p₀ / 2) * hsNorm (transportedBallExc U Uinv x (rad k) Z)) =
          (1 + (rad k : ℝ)) ^ (-p₀) * hsNorm (transportedBallExc U Uinv x (rad k) Z) := fun k _ => by
        rw [← mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + (rad k : ℝ))]
        congr 2; ring
      have hrew2 : ∀ k ∈ Finset.range (K + 2),
          ((1 + (rad k : ℝ)) ^ (-p₀ / 2)) ^ 2 = (1 + (rad k : ℝ)) ^ (-p₀) := fun k _ => by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring
      have hrew3 : ∀ k ∈ Finset.range (K + 2),
          ((1 + (rad k : ℝ)) ^ (-p₀ / 2) * hsNorm (transportedBallExc U Uinv x (rad k) Z)) ^ 2 =
          (1 + (rad k : ℝ)) ^ (-p₀) * (hsNorm (transportedBallExc U Uinv x (rad k) Z)) ^ 2 := fun k _ => by
        rw [mul_pow, hrew2 k (by assumption)]
      rw [Finset.sum_congr rfl hrew1, Finset.sum_congr rfl hrew2, Finset.sum_congr rfl hrew3] at hcs
      have himg_sub : (Finset.range (K + 2)).image rad ⊆ Finset.range L_cut := by
        intro s hs
        rcases Finset.mem_image.mp hs with ⟨k, hk, rfl⟩
        have hk' : k ≤ K + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hle : rad k ≤ rad (K + 1) := hrad_strict.monotone hk'
        have hrK : rad (K + 1) = 2 ^ K := rfl
        rw [hrK] at hle
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
      have hwt_le : ∑ k ∈ Finset.range (K + 2), (1 + (rad k : ℝ)) ^ (-p₀) ≤ S_wt := by
        rw [← Finset.sum_image (f := fun s : ℕ => (1 + (s : ℝ)) ^ (-p₀))
          (fun a _ b _ h => hrad_strict.injective h)]
        have hrew : ∀ s : ℕ, (1 + (s : ℝ)) ^ (-p₀) = (((s + 1 : ℕ) : ℝ) ^ p₀)⁻¹ := fun s => by
          rw [Real.rpow_neg (by positivity)]; congr 2; push_cast; ring
        simp_rw [hrew]
        exact hsumm.sum_le_tsum _ fun _ _ => by positivity
      have hball_le : ∑ k ∈ Finset.range (K + 2),
            (1 + (rad k : ℝ)) ^ (-p₀) * (hsNorm (transportedBallExc U Uinv x (rad k) Z)) ^ 2 ≤
          ∑ s ∈ Finset.range L_cut,
            (1 + (s : ℝ)) ^ (-p₀) * (hsNorm (transportedBallExc U Uinv x s Z)) ^ 2 := by
        rw [← Finset.sum_image (f := fun s : ℕ =>
            (1 + (s : ℝ)) ^ (-p₀) * (hsNorm (transportedBallExc U Uinv x s Z)) ^ 2)
          (fun a _ b _ h => hrad_strict.injective h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun s _ _ => by positivity
      have hAsq : A_val ^ 2 = C_dec * ∑ s ∈ Finset.range L_cut,
          (1 + (s : ℝ)) ^ (-p₀) * (hsNorm (transportedBallExc U Uinv x s Z)) ^ 2 :=
        Real.sq_sqrt (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun s _ => mul_nonneg (by positivity) (sq_nonneg _)))
      calc (hsNorm (T Z)) ^ 2
          ≤ (C_dyad * Q * ∑ k ∈ Finset.range (K + 2),
              (1 + (rad k : ℝ)) ^ (-p₀) * hsNorm (transportedBallExc U Uinv x (rad k) Z)) ^ 2 :=
            pow_le_pow_left₀ (hsNorm_nonneg_mat _) hTZ_le 2
        _ = C_dyad ^ 2 * Q ^ 2 * (∑ k ∈ Finset.range (K + 2),
              (1 + (rad k : ℝ)) ^ (-p₀) * hsNorm (transportedBallExc U Uinv x (rad k) Z)) ^ 2 := by ring
        _ ≤ C_dyad ^ 2 * Q ^ 2 *
            ((∑ k ∈ Finset.range (K + 2), (1 + (rad k : ℝ)) ^ (-p₀)) *
             (∑ k ∈ Finset.range (K + 2),
               (1 + (rad k : ℝ)) ^ (-p₀) * (hsNorm (transportedBallExc U Uinv x (rad k) Z)) ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ ≤ C_dyad ^ 2 * Q ^ 2 * (S_wt * ∑ s ∈ Finset.range L_cut,
              (1 + (s : ℝ)) ^ (-p₀) * (hsNorm (transportedBallExc U Uinv x s Z)) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hwt_le hball_le
              (Finset.sum_nonneg fun _ _ => by positivity) hSwt_pos.le) (by positivity)
        _ = (A_val * Q) ^ 2 := by rw [mul_pow, hAsq]; dsimp only [C_dec]; ring
    nlinarith [hsNorm_nonneg_mat (T Z), mul_nonneg hA_nn hQ_nn]
  have hinf_le : hsNorm (T Z) ≤ A_val * quasilocalNorm p₀ x T := by
    by_cases hA0 : A_val = 0
    · obtain ⟨val₀, hval₀⟩ := quasilocalNorm_set_nonempty p₀ hx T
      have hle := hbound_decomp val₀ hval₀
      rw [hA0, zero_mul] at hle ⊢
      exact hle
    · have hApos : 0 < A_val := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hdiv : hsNorm (T Z) / A_val ≤ quasilocalNorm p₀ x T := by
        unfold quasilocalNorm
        refine le_csInf (quasilocalNorm_set_nonempty p₀ hx T) fun val hval => ?_
        rw [div_le_iff₀ hApos]
        linarith [hbound_decomp val hval]
      rwa [div_le_iff₀ hApos, mul_comm] at hdiv
  have hsq := pow_le_pow_left₀ (hsNorm_nonneg_mat _) hinf_le 2
  have hAsq : A_val ^ 2 = C_dec * ∑ s ∈ Finset.range L_cut,
      (1 + (s : ℝ)) ^ (-p₀) * (hsNorm (transportedBallExc U Uinv x s Z)) ^ 2 :=
    Real.sq_sqrt (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun s _ => mul_nonneg (by positivity) (sq_nonneg _)))
  rw [mul_pow, hAsq] at hsq
  linarith

end QuasilocalActionEnergy

/-! ### Section 6: Full Proposition 4.2 (both parts, all `m ≥ 1` copies) -/

section Prop42Main

/-- **Strengthened Proposition 4.2 Part (2) for ALL fixed exponents `p > d + 1`**:
for EVERY fixed real `p > d + 1`, there exists `C > 0` (independent of `m ≥ 1`, `(I, Λ)`,
`y`, `s`, `(ι, μ)`, `T`, `Msq`, and arbitrary entangled `Y : TensorOp m d q Λ`) such that
the measure-integrated CDL Condition 6.3 bound eq. (4.3) holds at exponent `p`. -/
theorem prop_4_2_all_large_exponents {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (LR : LiebRobinsonInputs d q r₀ J) (FA : ClassicalFourierInputs)
    (CDL : CitedCKGAndCDL d q r₀ J)
    (hThm33 : ∃ C c θ : ℝ, 0 < C ∧ 0 < c ∧ 0 < θ ∧ θ ≤ 1 ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
        ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ∃ U Uinv : SuperOp d q Λ,
            IsFirstTransport (partialInsertionHam I Λ y s) C c θ U Uinv)
    (hLem41 : ∀ (C_u c_u θ_u : ℝ), 0 < C_u → 0 < c_u → 0 < θ_u → θ_u ≤ 1 →
      ∃ C_star : ℝ, 0 < C_star ∧
        ∀ p : ℝ, 0 < p → ∃ R₀ : ℕ, 1 ≤ R₀ ∧
          ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
            ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
              let D := partialInsertionHam I Λ y s
              ∀ (U Uinv : SuperOp d q Λ), IsFirstTransport D C_u c_u θ_u U Uinv →
                ∀ R : ℕ, R₀ ≤ R → ∀ (x : Site d), x ∈ Λ → ∀ (Y : Op d q Λ),
                  hsNorm Y = 1 →
                  ckgDirichletOn (B := ball Λ x R) (Finset.filter_subset _ _) D Y ≤
                    Real.exp (-C_star * (R : ℝ) ^ (6 * d)) →
                  (hsNorm (transportedQ U Uinv x Y)) ^ 2 ≤ (R : ℝ) ^ (-p)) :
    ∀ (p₀ : ℝ), ((d + 1 : ℕ) : ℝ) < p₀ →
      ∃ C : ℝ, 0 < C ∧
        ∀ (m : ℕ), 1 ≤ m →
          ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
            ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
              let D := partialInsertionHam I Λ y s
              ∀ (ι : Type) [MeasurableSpace ι] (μ : MeasureTheory.Measure ι)
                (copy : ι → Fin m) (center : ι → Site d)
                (T : ι → SuperOp d q Λ) (Msq : ℝ),
                0 ≤ Msq →
                (∀ l, center l ∈ Λ ∧ T l (gibbsPurif D) = 0) →
                (∀ (c : Fin m) (x : Site d), x ∈ Λ →
                  MeasurableSet { l : ι | copy l = c ∧ center l = x } ∧
                  MeasureTheory.IntegrableOn
                    (fun l => (quasilocalNorm p₀ x (T l)) ^ 2)
                    { l : ι | copy l = c ∧ center l = x } μ ∧
                  ∫ l in { l : ι | copy l = c ∧ center l = x },
                    (quasilocalNorm p₀ x (T l)) ^ 2 ∂μ ≤ Msq) →
                ∀ (Y : TensorOp m d q Λ),
                  MeasureTheory.Integrable
                    (fun l => (hsNorm (embedCopySuperOp (copy l) (T l) Y)) ^ 2) μ →
                  ∫ l, (hsNorm (embedCopySuperOp (copy l) (T l) Y)) ^ 2 ∂μ ≤
                    C * Msq * tensorDirichlet (m := m) D Y := by
  obtain ⟨_, _, _, _, h12_a, _, _⟩ := lem_1_2_local_estimates_proved LR FA CDL
  obtain ⟨C_33, c_33, θ_33, hC33, hc33, hθ33_0, hθ33_1, h33⟩ := hThm33
  obtain ⟨C_cmp33, hC_cmp33, hpart1_33⟩ :=
    prop_4_2_single_copy_from_lem_4_1 Fam LR FA CDL hLem41 C_33 c_33 θ_33 hC33 hc33 hθ33_0 hθ33_1
  intro p₀ hp₀_gt
  obtain ⟨C_dec, hC_dec, hql_bd⟩ :=
    hsNorm_sq_quasilocal_le_ballExc (d := d) (q := q) hC33 hc33 hθ33_0 hθ33_1 p₀ hp₀_gt
  have hq_gt1 : 1 < p₀ - (d : ℝ) := by push_cast at hp₀_gt; linarith
  have hsumm_p : Summable (fun s : ℕ => (((s + 1 : ℕ) : ℝ) ^ (p₀ - (d : ℝ)))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr hq_gt1).comp_injective Nat.succ_injective
  let S_p : ℝ := ∑' s : ℕ, (((s + 1 : ℕ) : ℝ) ^ (p₀ - (d : ℝ)))⁻¹
  have hSp_pos : 0 < S_p := by
    have h0 : 0 < (((0 + 1 : ℕ) : ℝ) ^ (p₀ - (d : ℝ)))⁻¹ := by positivity
    exact lt_of_lt_of_le h0 (hsumm_p.le_tsum 0 fun _ _ => by positivity)
  let C_part2 : ℝ := C_dec * (2 : ℝ) ^ d * S_p * C_cmp33
  refine ⟨C_part2, by positivity, ?_⟩
  intro m _ I Λ hFam y hy s hs D ι _ μ copy center T Msq hMsq hT_props hM_bd Y hY_int
  have hD_herm : D.IsHermitian := partialInsertionHam_isHermitian I Λ y s
  let I' := scaleIncidentInteraction I y s hs
  have hD_eq : D = inducedHam I' Λ := (inducedHam_scaleIncidentInteraction I Λ y s hs).symm
  obtain ⟨U, Uinv, hT⟩ := h33 I Λ hFam y hy s hs
  let L_cut : ℕ := 2 ^ (diam Λ + 1) + 1
  let S : Fin m × Site d → Set ι := fun p => { l : ι | copy l = p.1 ∧ center l = p.2 }
  let idx : Finset (Fin m × Site d) := Finset.univ ×ˢ Λ
  have hunion : (⋃ p ∈ idx, S p) = Set.univ := by
    ext l
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, idx, Finset.mem_product, Finset.mem_univ,
      true_and, S, Set.mem_ofPred_eq]
    exact ⟨(copy l, center l), (hT_props l).1, rfl, rfl⟩
  have hdisj : Set.PairwiseDisjoint (↑idx : Set (Fin m × Site d)) S := by
    intro p₁ _ p₂ _ hne
    change Disjoint (S p₁) (S p₂)
    rw [Set.disjoint_left]
    intro l hl₁ hl₂
    exact hne (Prod.ext (hl₁.1.symm.trans hl₂.1) (hl₁.2.symm.trans hl₂.2))
  have hmeas : ∀ p ∈ idx, MeasurableSet (S p) := fun p hp =>
    (hM_bd p.1 p.2 (Finset.mem_product.mp hp).2).1
  have hint_on : ∀ p ∈ idx, MeasureTheory.IntegrableOn
      (fun l => (hsNorm (embedCopySuperOp (copy l) (T l) Y)) ^ 2) (S p) μ :=
    fun p _ => hY_int.integrableOn
  have hsplit_int : ∫ l, (hsNorm (embedCopySuperOp (copy l) (T l) Y)) ^ 2 ∂μ =
      ∑ p ∈ idx, ∫ l in S p, (hsNorm (embedCopySuperOp (copy l) (T l) Y)) ^ 2 ∂μ := by
    rw [← MeasureTheory.setIntegral_univ, ← hunion]
    exact MeasureTheory.integral_biUnion_finset idx hmeas hdisj hint_on
  let K_cx : Fin m → Site d → ℝ := fun c x =>
    C_dec * ∑ r ∈ Finset.range L_cut, (1 + (r : ℝ)) ^ (-p₀) *
      ∑ g₁ : RestConfig m d q Λ c, ∑ g₂ : RestConfig m d q Λ c,
        (hsNorm (transportedBallExc U Uinv x r (copySlice c Y g₁ g₂))) ^ 2
  have hK_nn : ∀ c x, 0 ≤ K_cx c x := fun c x =>
    mul_nonneg hC_dec.le (Finset.sum_nonneg fun r _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun g₁ _ => Finset.sum_nonneg fun g₂ _ => sq_nonneg _))
  have hpiece_le : ∀ p ∈ idx,
      ∫ l in S p, (hsNorm (embedCopySuperOp (copy l) (T l) Y)) ^ 2 ∂μ ≤
        Msq * K_cx p.1 p.2 := by
    intro ⟨c, x⟩ hp
    have hx : x ∈ Λ := (Finset.mem_product.mp hp).2
    obtain ⟨hSm, hql_int, hql_le⟩ := hM_bd c x hx
    have hpt : ∀ l ∈ S (c, x),
        (hsNorm (embedCopySuperOp (copy l) (T l) Y)) ^ 2 ≤
          (quasilocalNorm p₀ x (T l)) ^ 2 * K_cx c x := by
      intro l hl
      rw [hl.1, hsNorm_sq_embedCopySuperOp c]
      have hslice : ∀ (g₁ g₂ : RestConfig m d q Λ c),
          (hsNorm (T l (copySlice c Y g₁ g₂))) ^ 2 ≤
            C_dec * (quasilocalNorm p₀ x (T l)) ^ 2 *
              ∑ r ∈ Finset.range L_cut,
                (1 + (r : ℝ)) ^ (-p₀) *
                  (hsNorm (transportedBallExc U Uinv x r (copySlice c Y g₁ g₂))) ^ 2 :=
        fun g₁ g₂ => hql_bd Λ D U Uinv hT x hx (T l) (hT_props l).2 (copySlice c Y g₁ g₂)
      calc ∑ g₁ : RestConfig m d q Λ c, ∑ g₂ : RestConfig m d q Λ c,
              (hsNorm (T l (copySlice c Y g₁ g₂))) ^ 2
          ≤ ∑ g₁ : RestConfig m d q Λ c, ∑ g₂ : RestConfig m d q Λ c,
              (C_dec * (quasilocalNorm p₀ x (T l)) ^ 2 *
                ∑ r ∈ Finset.range L_cut, (1 + (r : ℝ)) ^ (-p₀) *
                  (hsNorm (transportedBallExc U Uinv x r (copySlice c Y g₁ g₂))) ^ 2) :=
            Finset.sum_le_sum fun g₁ _ => Finset.sum_le_sum fun g₂ _ => hslice g₁ g₂
        _ = C_dec * (quasilocalNorm p₀ x (T l)) ^ 2 *
              ∑ g₁ : RestConfig m d q Λ c, ∑ g₂ : RestConfig m d q Λ c,
                ∑ r ∈ Finset.range L_cut, (1 + (r : ℝ)) ^ (-p₀) *
                  (hsNorm (transportedBallExc U Uinv x r (copySlice c Y g₁ g₂))) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g₁ _ => (Finset.mul_sum ..).symm
        _ = (quasilocalNorm p₀ x (T l)) ^ 2 * K_cx c x := by
            dsimp only [K_cx]
            have hswap :
                (∑ g₁ : RestConfig m d q Λ c, ∑ g₂ : RestConfig m d q Λ c,
                  ∑ r ∈ Finset.range L_cut, (1 + (r : ℝ)) ^ (-p₀) *
                    (hsNorm (transportedBallExc U Uinv x r (copySlice c Y g₁ g₂))) ^ 2) =
                ∑ r ∈ Finset.range L_cut, (1 + (r : ℝ)) ^ (-p₀) *
                  ∑ g₁ : RestConfig m d q Λ c, ∑ g₂ : RestConfig m d q Λ c,
                    (hsNorm (transportedBallExc U Uinv x r (copySlice c Y g₁ g₂))) ^ 2 := by
              have h1 : ∀ g₁ : RestConfig m d q Λ c,
                  (∑ g₂ : RestConfig m d q Λ c, ∑ r ∈ Finset.range L_cut,
                    (1 + (r : ℝ)) ^ (-p₀) * (hsNorm (transportedBallExc U Uinv x r (copySlice c Y g₁ g₂))) ^ 2) =
                  ∑ r ∈ Finset.range L_cut, ∑ g₂ : RestConfig m d q Λ c,
                    (1 + (r : ℝ)) ^ (-p₀) * (hsNorm (transportedBallExc U Uinv x r (copySlice c Y g₁ g₂))) ^ 2 :=
                fun g₁ => Finset.sum_comm
              simp_rw [h1]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun g₁ _ => (Finset.mul_sum ..).symm
            rw [hswap]; ring
    have hmono := MeasureTheory.setIntegral_mono_on (hint_on (c, x) hp) (hql_int.mul_const (K_cx c x)) hSm hpt
    rw [MeasureTheory.integral_mul_const] at hmono
    exact le_trans hmono (mul_le_mul_of_nonneg_right hql_le (hK_nn c x))
  have hint_12 : ∀ (x : Site d) (hx : x ∈ Λ) (u : Fin (4 ^ q)),
      u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0) →
      MeasureTheory.Integrable (fun p : ℝ × ℝ =>
        ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2)) ^ 2) := fun x hx u hu => by
    have h := (h12_a I' Λ ∅ (Finset.empty_subset Λ) x hx 0 0 Matrix.isHermitian_zero
      (Finset.disjoint_empty_right _)).1 u hu
    simpa [embedOp_zero, ← hD_eq] using h.1
  have hsum_K : ∑ p ∈ idx, K_cx p.1 p.2 ≤ C_part2 * tensorDirichlet (m := m) D Y := by
    dsimp only [idx]
    rw [Finset.sum_product, tensorDirichlet_eq_sum_slices hD_herm Y hint_12, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    dsimp only [K_cx]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hpull_r : ∑ r ∈ Finset.range L_cut, ∑ x ∈ Λ,
          (1 + (r : ℝ)) ^ (-p₀) *
            ∑ g₁ : RestConfig m d q Λ c, ∑ g₂ : RestConfig m d q Λ c,
              (hsNorm (transportedBallExc U Uinv x r (copySlice c Y g₁ g₂))) ^ 2 =
        ∑ r ∈ Finset.range L_cut, (1 + (r : ℝ)) ^ (-p₀) *
          ∑ g₁ : RestConfig m d q Λ c, ∑ g₂ : RestConfig m d q Λ c,
            ∑ x ∈ Λ, (hsNorm (transportedBallExc U Uinv x r (copySlice c Y g₁ g₂))) ^ 2 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun g₁ _ => Finset.sum_comm
    rw [hpull_r]
    have hr_le : ∀ r ∈ Finset.range L_cut,
        (1 + (r : ℝ)) ^ (-p₀) *
          ∑ g₁ : RestConfig m d q Λ c, ∑ g₂ : RestConfig m d q Λ c,
            ∑ x ∈ Λ, (hsNorm (transportedBallExc U Uinv x r (copySlice c Y g₁ g₂))) ^ 2 ≤
        (2 : ℝ) ^ d * (((r + 1 : ℕ) : ℝ) ^ (p₀ - (d : ℝ)))⁻¹ *
          (C_cmp33 * ∑ g₁ : RestConfig m d q Λ c, ∑ g₂ : RestConfig m d q Λ c,
            ckgDirichlet D (copySlice c Y g₁ g₂)) := by
      intro r _
      have h2r : ((2 * r + 1) ^ d : ℝ) ≤ (2 : ℝ) ^ d * (1 + (r : ℝ)) ^ d := by
        rw [← mul_pow]
        calc ((2 * r + 1) ^ d : ℝ) = ((2 * r + 1 : ℕ) : ℝ) ^ d := by push_cast; rfl
          _ ≤ (2 * (1 + (r : ℝ))) ^ d := pow_le_pow_left₀ (by positivity) (by push_cast; linarith) d
      have hrpow : (1 + (r : ℝ)) ^ (-p₀) * (1 + (r : ℝ)) ^ d =
          (((r + 1 : ℕ) : ℝ) ^ (p₀ - (d : ℝ)))⁻¹ := by
        rw [← Real.rpow_natCast (1 + (r : ℝ)) d, ← Real.rpow_add (by positivity)]
        have h1 : 1 + (r : ℝ) = ((r + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [h1, ← Real.rpow_neg (by positivity)]
        congr 1; ring
      have hslice_sum :
          ∑ g₁ : RestConfig m d q Λ c, ∑ g₂ : RestConfig m d q Λ c,
            ∑ x ∈ Λ, (hsNorm (transportedBallExc U Uinv x r (copySlice c Y g₁ g₂))) ^ 2 ≤
          ((2 * r + 1) ^ d : ℝ) * (C_cmp33 * ∑ g₁ : RestConfig m d q Λ c, ∑ g₂ : RestConfig m d q Λ c,
            ckgDirichlet D (copySlice c Y g₁ g₂)) := by
        calc ∑ g₁ : RestConfig m d q Λ c, ∑ g₂ : RestConfig m d q Λ c,
                ∑ x ∈ Λ, (hsNorm (transportedBallExc U Uinv x r (copySlice c Y g₁ g₂))) ^ 2
            ≤ ∑ g₁ : RestConfig m d q Λ c, ∑ g₂ : RestConfig m d q Λ c,
                (((2 * r + 1) ^ d : ℝ) * ∑ x ∈ Λ,
                  (hsNorm (transportedQ U Uinv x (copySlice c Y g₁ g₂))) ^ 2) :=
              Finset.sum_le_sum fun g₁ _ => Finset.sum_le_sum fun g₂ _ =>
                sum_hsNorm_sq_transportedBallExc_le hD_herm hT r (copySlice c Y g₁ g₂)
          _ ≤ ∑ g₁ : RestConfig m d q Λ c, ∑ g₂ : RestConfig m d q Λ c,
                (((2 * r + 1) ^ d : ℝ) * (C_cmp33 * ckgDirichlet D (copySlice c Y g₁ g₂))) :=
              Finset.sum_le_sum fun g₁ _ => Finset.sum_le_sum fun g₂ _ =>
                mul_le_mul_of_nonneg_left (hpart1_33 I Λ hFam y hy s hs U Uinv hT _) (by positivity)
          _ = _ := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun g₁ _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
      have hdir_c_nn : 0 ≤ C_cmp33 * ∑ g₁ : RestConfig m d q Λ c, ∑ g₂ : RestConfig m d q Λ c,
          ckgDirichlet D (copySlice c Y g₁ g₂) :=
        mul_nonneg hC_cmp33.le (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          ckgDirichlet_nonneg D _)
      calc (1 + (r : ℝ)) ^ (-p₀) * ∑ g₁, ∑ g₂, ∑ x ∈ Λ,
              (hsNorm (transportedBallExc U Uinv x r (copySlice c Y g₁ g₂))) ^ 2
          ≤ (1 + (r : ℝ)) ^ (-p₀) * (((2 * r + 1) ^ d : ℝ) * (C_cmp33 * ∑ g₁, ∑ g₂,
              ckgDirichlet D (copySlice c Y g₁ g₂))) :=
            mul_le_mul_of_nonneg_left hslice_sum (by positivity)
        _ ≤ (1 + (r : ℝ)) ^ (-p₀) * (((2 : ℝ) ^ d * (1 + (r : ℝ)) ^ d) * (C_cmp33 * ∑ g₁, ∑ g₂,
              ckgDirichlet D (copySlice c Y g₁ g₂))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2r hdir_c_nn) (by positivity)
        _ = (2 : ℝ) ^ d * ((1 + (r : ℝ)) ^ (-p₀) * (1 + (r : ℝ)) ^ d) *
              (C_cmp33 * ∑ g₁, ∑ g₂, ckgDirichlet D (copySlice c Y g₁ g₂)) := by ring
        _ = _ := by rw [hrpow]
    have hdir_c_nn : 0 ≤ C_cmp33 * ∑ g₁ : RestConfig m d q Λ c, ∑ g₂ : RestConfig m d q Λ c,
        ckgDirichlet D (copySlice c Y g₁ g₂) :=
      mul_nonneg hC_cmp33.le (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        ckgDirichlet_nonneg D _)
    calc C_dec * ∑ r ∈ Finset.range L_cut, (1 + (r : ℝ)) ^ (-p₀) *
            ∑ g₁, ∑ g₂, ∑ x ∈ Λ, (hsNorm (transportedBallExc U Uinv x r (copySlice c Y g₁ g₂))) ^ 2
        ≤ C_dec * ∑ r ∈ Finset.range L_cut,
            (2 : ℝ) ^ d * (((r + 1 : ℕ) : ℝ) ^ (p₀ - (d : ℝ)))⁻¹ *
              (C_cmp33 * ∑ g₁, ∑ g₂, ckgDirichlet D (copySlice c Y g₁ g₂)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hr_le) hC_dec.le
      _ = C_dec * (2 : ℝ) ^ d * (∑ r ∈ Finset.range L_cut, (((r + 1 : ℕ) : ℝ) ^ (p₀ - (d : ℝ)))⁻¹) *
            (C_cmp33 * ∑ g₁, ∑ g₂, ckgDirichlet D (copySlice c Y g₁ g₂)) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
      _ ≤ C_dec * (2 : ℝ) ^ d * S_p *
            (C_cmp33 * ∑ g₁, ∑ g₂, ckgDirichlet D (copySlice c Y g₁ g₂)) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (hsumm_p.sum_le_tsum (Finset.range L_cut) fun _ _ => by positivity) (by positivity)) hdir_c_nn
      _ = C_part2 * ∑ g₁, ∑ g₂, ckgDirichlet D (copySlice c Y g₁ g₂) := by
          dsimp only [C_part2]; ring
  calc ∫ l, (hsNorm (embedCopySuperOp (copy l) (T l) Y)) ^ 2 ∂μ
      = ∑ p ∈ idx, ∫ l in S p, (hsNorm (embedCopySuperOp (copy l) (T l) Y)) ^ 2 ∂μ := hsplit_int
    _ ≤ ∑ p ∈ idx, Msq * K_cx p.1 p.2 := Finset.sum_le_sum hpiece_le
    _ = Msq * ∑ p ∈ idx, K_cx p.1 p.2 := (Finset.mul_sum ..).symm
    _ ≤ Msq * (C_part2 * tensorDirichlet (m := m) D Y) :=
        mul_le_mul_of_nonneg_left hsum_K hMsq
    _ = C_part2 * Msq * tensorDirichlet (m := m) D Y := by ring

/-- **Proof of Proposition 4.2 (Excitation comparison and CDL Condition 6.3)** from
Theorem 3.3 (`hThm33`), Lemma 4.1 (`hLem41`), and Lemma 1.2 (`LR, FA, CDL`), matching the
exact locked signature of `prop_4_2_excitation_comparison` in `Paper/Statements.lean`. -/
theorem prop_4_2_excitation_comparison_from_lem_4_1 {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (LR : LiebRobinsonInputs d q r₀ J) (FA : ClassicalFourierInputs)
    (_QI : QuantumInfoInputs d q) (_SF : SpectralFlowInputs)
    (CDL : CitedCKGAndCDL d q r₀ J) (_hScreen : HasExpScreening Fam)
    (hThm33 : ∃ C c θ : ℝ, 0 < C ∧ 0 < c ∧ 0 < θ ∧ θ ≤ 1 ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
        ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ∃ U Uinv : SuperOp d q Λ,
            IsFirstTransport (partialInsertionHam I Λ y s) C c θ U Uinv)
    (hLem41 : ∀ (C_u c_u θ_u : ℝ), 0 < C_u → 0 < c_u → 0 < θ_u → θ_u ≤ 1 →
      ∃ C_star : ℝ, 0 < C_star ∧
        ∀ p : ℝ, 0 < p → ∃ R₀ : ℕ, 1 ≤ R₀ ∧
          ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
            ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
              let D := partialInsertionHam I Λ y s
              ∀ (U Uinv : SuperOp d q Λ), IsFirstTransport D C_u c_u θ_u U Uinv →
                ∀ R : ℕ, R₀ ≤ R → ∀ (x : Site d), x ∈ Λ → ∀ (Y : Op d q Λ),
                  hsNorm Y = 1 →
                  ckgDirichletOn (B := ball Λ x R) (Finset.filter_subset _ _) D Y ≤
                    Real.exp (-C_star * (R : ℝ) ^ (6 * d)) →
                  (hsNorm (transportedQ U Uinv x Y)) ^ 2 ≤ (R : ℝ) ^ (-p)) :
    ∀ (C_u c_u θ_u : ℝ), 0 < C_u → 0 < c_u → 0 < θ_u → θ_u ≤ 1 →
      ∃ (C p₀ : ℝ), 0 < C ∧ ((d + 1 : ℕ) : ℝ) < p₀ ∧
        (∀ (m : ℕ), 1 ≤ m →
          ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
            ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
              let D := partialInsertionHam I Λ y s
              ∀ (U Uinv : SuperOp d q Λ), IsFirstTransport D C_u c_u θ_u U Uinv →
                ∀ (Y : TensorOp m d q Λ),
                  ∑ c : Fin m, ∑ x ∈ Λ,
                    (hsNorm (embedCopySuperOp c (transportedQ U Uinv x) Y)) ^ 2 ≤
                    C * tensorDirichlet (m := m) D Y) ∧
        (∀ (m : ℕ), 1 ≤ m →
          ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
            ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
              let D := partialInsertionHam I Λ y s
              ∀ (ι : Type) [MeasurableSpace ι] (μ : MeasureTheory.Measure ι)
                (copy : ι → Fin m) (center : ι → Site d)
                (T : ι → SuperOp d q Λ) (Msq : ℝ),
                0 ≤ Msq →
                (∀ l, center l ∈ Λ ∧ T l (gibbsPurif D) = 0) →
                (∀ (c : Fin m) (x : Site d), x ∈ Λ →
                  MeasurableSet { l : ι | copy l = c ∧ center l = x } ∧
                  MeasureTheory.IntegrableOn
                    (fun l => (quasilocalNorm p₀ x (T l)) ^ 2)
                    { l : ι | copy l = c ∧ center l = x } μ ∧
                  ∫ l in { l : ι | copy l = c ∧ center l = x },
                    (quasilocalNorm p₀ x (T l)) ^ 2 ∂μ ≤ Msq) →
                ∀ (Y : TensorOp m d q Λ),
                  MeasureTheory.Integrable
                    (fun l => (hsNorm (embedCopySuperOp (copy l) (T l) Y)) ^ 2) μ →
                  ∫ l, (hsNorm (embedCopySuperOp (copy l) (T l) Y)) ^ 2 ∂μ ≤
                    C * Msq * tensorDirichlet (m := m) D Y) := by
  obtain ⟨_, _, _, _, h12_a, _, _⟩ := lem_1_2_local_estimates_proved LR FA CDL
  let p₀ : ℝ := (d : ℝ) + 2
  have hp₀_gt : ((d + 1 : ℕ) : ℝ) < p₀ := by dsimp only [p₀]; push_cast; linarith
  obtain ⟨C_part2, hC_part2_pos, hpart2⟩ :=
    prop_4_2_all_large_exponents Fam LR FA CDL hThm33 hLem41 p₀ hp₀_gt
  intro C_u c_u θ_u hCu hcu hθu0 hθu1
  obtain ⟨C_part1, hC_part1, hpart1⟩ :=
    prop_4_2_part1_from_lem_4_1 Fam LR FA CDL hLem41 C_u c_u θ_u hCu hcu hθu0 hθu1
  let C : ℝ := max C_part1 C_part2
  have hC_pos : 0 < C := lt_of_lt_of_le hC_part1 (le_max_left _ _)
  have hdir_nonneg : ∀ {m : ℕ} (I : Interaction d q r₀ J) (Λ : Finset (Site d))
      (y : Site d) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (Y : TensorOp m d q Λ),
      0 ≤ tensorDirichlet (m := m) (partialInsertionHam I Λ y s) Y := by
    intro m I Λ y s hs Y
    let D := partialInsertionHam I Λ y s
    have hD_herm : D.IsHermitian := partialInsertionHam_isHermitian I Λ y s
    let I' := scaleIncidentInteraction I y s hs
    have hD_eq : D = inducedHam I' Λ := (inducedHam_scaleIncidentInteraction I Λ y s hs).symm
    have hint : ∀ (x : Site d) (hx : x ∈ Λ) (u : Fin (4 ^ q)),
        u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0) →
        MeasureTheory.Integrable (fun p : ℝ × ℝ =>
          ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2)) ^ 2) := fun x hx u hu => by
      have h := (h12_a I' Λ ∅ (Finset.empty_subset Λ) x hx 0 0 Matrix.isHermitian_zero
        (Finset.disjoint_empty_right _)).1 u hu
      simpa [embedOp_zero, ← hD_eq] using h.1
    rw [tensorDirichlet_eq_sum_slices hD_herm Y hint]
    exact Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun g₁ _ => Finset.sum_nonneg fun g₂ _ =>
      ckgDirichlet_nonneg D _
  refine ⟨C, p₀, hC_pos, hp₀_gt, ?_, ?_⟩
  · intro m hm I Λ hFam y hy s hs D U Uinv hT Y
    exact le_trans (hpart1 m hm I Λ hFam y hy s hs U Uinv hT Y)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hdir_nonneg I Λ y s hs Y))
  · intro m hm I Λ hFam y hy s hs D ι _ μ copy center T Msq hMsq hT_props hM_bd Y hY_int
    exact le_trans (hpart2 m hm I Λ hFam y hy s hs ι μ copy center T Msq hMsq hT_props hM_bd Y hY_int)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hMsq)
        (hdir_nonneg I Λ y s hs Y))

/-- Convenience wrapper deriving `hThm33` from `hLem32` via `thm_3_3_first_transport_unitary_from_lem_3_2`. -/
theorem prop_4_2_excitation_comparison_from_lem_3_2_and_lem_4_1 {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (LR : LiebRobinsonInputs d q r₀ J) (FA : ClassicalFourierInputs)
    (QI : QuantumInfoInputs d q) (SF : SpectralFlowInputs)
    (CDL : CitedCKGAndCDL d q r₀ J) (hScreen : HasExpScreening Fam)
    (hLem32 : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
        ∀ (x : Site d), x ∈ Λ →
          let Ω (s : ℝ) : Op d q Λ := gibbsPurif (partialInsertionHam I Λ x s)
          ∃ G : ℝ → SuperOp d q Λ,
            (∀ X : Op d q Λ, ContinuousOn (fun s => G s X) (Set.Icc (0 : ℝ) 1)) ∧
            (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Ω (G s (Ω s)) s) ∧
            (∀ s ∈ Set.Icc (0 : ℝ) 1, PreservesHermitian (G s)) ∧
            (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X Y, hsInner (G s X) Y = -hsInner X (G s Y)) ∧
            (∀ r : ℕ, ∃ Gr : ℝ → SuperOp d q Λ,
              (∀ X : Op d q Λ, ContinuousOn (fun s => Gr s X) (Set.Icc (0 : ℝ) 1)) ∧
              (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X Y, hsInner (Gr s X) Y = -hsInner X (Gr s Y)) ∧
              (∀ s ∈ Set.Icc (0 : ℝ) 1,
                SuperOpSupportedIn (ball Λ x r) (Finset.filter_subset _ _) (Gr s) ∧
                superOpHSNorm (G s - Gr s) ≤
                  C * Real.exp (-c * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹)))))
    (hLem41 : ∀ (C_u c_u θ_u : ℝ), 0 < C_u → 0 < c_u → 0 < θ_u → θ_u ≤ 1 →
      ∃ C_star : ℝ, 0 < C_star ∧
        ∀ p : ℝ, 0 < p → ∃ R₀ : ℕ, 1 ≤ R₀ ∧
          ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
            ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
              let D := partialInsertionHam I Λ y s
              ∀ (U Uinv : SuperOp d q Λ), IsFirstTransport D C_u c_u θ_u U Uinv →
                ∀ R : ℕ, R₀ ≤ R → ∀ (x : Site d), x ∈ Λ → ∀ (Y : Op d q Λ),
                  hsNorm Y = 1 →
                  ckgDirichletOn (B := ball Λ x R) (Finset.filter_subset _ _) D Y ≤
                    Real.exp (-C_star * (R : ℝ) ^ (6 * d)) →
                  (hsNorm (transportedQ U Uinv x Y)) ^ 2 ≤ (R : ℝ) ^ (-p)) :
    ∀ (C_u c_u θ_u : ℝ), 0 < C_u → 0 < c_u → 0 < θ_u → θ_u ≤ 1 →
      ∃ (C p₀ : ℝ), 0 < C ∧ ((d + 1 : ℕ) : ℝ) < p₀ ∧
        (∀ (m : ℕ), 1 ≤ m →
          ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
            ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
              let D := partialInsertionHam I Λ y s
              ∀ (U Uinv : SuperOp d q Λ), IsFirstTransport D C_u c_u θ_u U Uinv →
                ∀ (Y : TensorOp m d q Λ),
                  ∑ c : Fin m, ∑ x ∈ Λ,
                    (hsNorm (embedCopySuperOp c (transportedQ U Uinv x) Y)) ^ 2 ≤
                    C * tensorDirichlet (m := m) D Y) ∧
        (∀ (m : ℕ), 1 ≤ m →
          ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
            ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
              let D := partialInsertionHam I Λ y s
              ∀ (ι : Type) [MeasurableSpace ι] (μ : MeasureTheory.Measure ι)
                (copy : ι → Fin m) (center : ι → Site d)
                (T : ι → SuperOp d q Λ) (Msq : ℝ),
                0 ≤ Msq →
                (∀ l, center l ∈ Λ ∧ T l (gibbsPurif D) = 0) →
                (∀ (c : Fin m) (x : Site d), x ∈ Λ →
                  MeasurableSet { l : ι | copy l = c ∧ center l = x } ∧
                  MeasureTheory.IntegrableOn
                    (fun l => (quasilocalNorm p₀ x (T l)) ^ 2)
                    { l : ι | copy l = c ∧ center l = x } μ ∧
                  ∫ l in { l : ι | copy l = c ∧ center l = x },
                    (quasilocalNorm p₀ x (T l)) ^ 2 ∂μ ≤ Msq) →
                ∀ (Y : TensorOp m d q Λ),
                  MeasureTheory.Integrable
                    (fun l => (hsNorm (embedCopySuperOp (copy l) (T l) Y)) ^ 2) μ →
                  ∫ l, (hsNorm (embedCopySuperOp (copy l) (T l) Y)) ^ 2 ∂μ ≤
                    C * Msq * tensorDirichlet (m := m) D Y) :=
  prop_4_2_excitation_comparison_from_lem_4_1 Fam LR FA QI SF CDL hScreen
    (thm_3_3_first_transport_unitary_from_lem_3_2 Fam LR hLem32) hLem41

end Prop42Main

end QuantumThermalization
