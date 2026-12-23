-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Core.PairEstimates
import QuantumThermalization.Proofs.QuasiLocal.NormCalculus
import QuantumThermalization.Proofs.QuasiLocal.AnyCenter
import QuantumThermalization.Proofs.QuasiLocal.Evolution
import QuantumThermalization.Proofs.EntropyPath.NormFacts
import QuantumThermalization.Proofs.EntropyPath.CopyFilters
import QuantumThermalization.Proofs.SpinAlgebraProps
import QuantumThermalization.Proofs.SuperOpNorms
import QuantumThermalization.Proofs.PauliTwirl
import QuantumThermalization.Proofs.ExteriorCut
import QuantumThermalization.Proofs.SitewiseWiring
import QuantumThermalization.Proofs.HyperbolicFourier
import QuantumThermalization.Proofs.CKGIntegralRep
import QuantumThermalization.Proofs.SemigroupDuhamel
import QuantumThermalization.Proofs.Theorem33
import QuantumThermalization.Core.LocalLogFilter
import all QuantumThermalization.Proofs.Lemma21
import all QuantumThermalization.Proofs.Theorem72
import QuantumThermalization.Proofs.Theorem72Assembly
import QuantumThermalization.Proofs.Theorem72Sec6End

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp

/-!
# Three locality estimates of Chen, Ding and Lu

The modular bound for the potential `sech(ad_D / 4) P`, the locality of the filtered weighted
commutators, and the bound for the weighted jump matrices of one site (arXiv:2610.31571v2,
Appendix C).
-/

public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder
open MeasureTheory

variable {d q : ℕ} {Λ : Finset (Site d)}

/-! ### The weight `(1 + |t|)^s e^{-|t|}` -/

private noncomputable def polyExp (s t : ℝ) : ℝ := (1 + |t|) ^ s * Real.exp (-|t|)

private lemma polyExp_nonneg (s t : ℝ) : 0 ≤ polyExp s t := by unfold polyExp; positivity

private lemma polyExp_integrable {s : ℝ} (hs : 0 ≤ s) : Integrable (polyExp s) := by
  set m := ⌈s + 2⌉₊ with hm
  have hcont : Continuous (polyExp s) := by
    unfold polyExp
    exact ((continuous_const.add continuous_abs).rpow_const fun _ => Or.inr hs).mul
      (Real.continuous_exp.comp continuous_abs.neg)
  refine (integrable_inv_one_add_sq.const_mul ((m.factorial : ℝ) * Real.exp 1)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (polyExp_nonneg s t), ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  have ha : 0 ≤ |t| := abs_nonneg t
  have h1 : (1 : ℝ) + t ^ 2 ≤ (1 + |t|) ^ (2 : ℝ) := by
    rw [Real.rpow_two]; nlinarith [sq_abs t]
  have h2 : (1 + |t|) ^ s * (1 + t ^ 2) ≤ (1 + |t|) ^ m := by
    calc (1 + |t|) ^ s * (1 + t ^ 2) ≤ (1 + |t|) ^ s * (1 + |t|) ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 + |t|) ^ (s + 2) := (Real.rpow_add (by positivity) s 2).symm
      _ ≤ (1 + |t|) ^ (m : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil _)
      _ = (1 + |t|) ^ m := Real.rpow_natCast _ _
  have h3 : (1 + |t|) ^ m ≤ (m.factorial : ℝ) * Real.exp (1 + |t|) := by
    have h := Real.pow_div_factorial_le_exp (x := 1 + |t|) (by positivity) m
    rwa [div_le_iff₀' (by positivity)] at h
  calc polyExp s t * (1 + t ^ 2)
      = ((1 + |t|) ^ s * (1 + t ^ 2)) * Real.exp (-|t|) := by unfold polyExp; ring
    _ ≤ ((m.factorial : ℝ) * Real.exp (1 + |t|)) * Real.exp (-|t|) :=
        mul_le_mul_of_nonneg_right (h2.trans h3) (Real.exp_pos _).le
    _ = (m.factorial : ℝ) * Real.exp 1 := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h := Real.exp_one_lt_d9; linarith

/-! ### Estimates from the two locality bounds of the evolution -/

/-- The evolution bound of `quasilocalNorm_evolution_le` at one center. -/
private def EvolutionBound (D : Op d q Λ) (p : ℝ) (x : Site d) (C : ℝ) : Prop :=
  ∀ (T : SuperOp d q Λ) (t : ℝ),
    quasilocalNorm p x ((timeConj D t).comp (T.comp (timeConj D (-t)))) ≤
      C * (1 + |t|) ^ (p + (d : ℝ) + 2) * quasilocalNorm (p + (d : ℝ) + 2) x T

/-- The commutator bound of `quasilocalNorm_commutator_le` at one center. -/
private def CommutatorBound (D : Op d q Λ) (p : ℝ) (x : Site d) (C : ℝ) : Prop :=
  ∀ T : SuperOp d q Λ, quasilocalNorm p x ((commOp D).comp T - T.comp (commOp D)) ≤
    C * quasilocalNorm (p + (d : ℝ)) x T

private lemma leftMul_evolved_le {D : Op d q Λ} (hD : D.IsHermitian) {p : ℝ} {x : Site d} {C : ℝ}
    (h : EvolutionBound D p x C) (A : Op d q Λ) (t : ℝ) :
    quasilocalNorm p x (leftMulOp (alphaConj D (Complex.I * (t : ℂ)) A)) ≤
      C * (1 + |t|) ^ (p + (d : ℝ) + 2) * quasilocalNorm (p + (d : ℝ) + 2) x (leftMulOp A) := by
  rw [← timeConj_apply, leftMulOp_timeConj hD]
  exact h _ t

/-- The difference `α_{it}(P) - α_{-it}(P)` is of order `t` in the quasi-local norm. -/
private lemma leftMul_evolved_sub_le {D : Op d q Λ} (hD : D.IsHermitian) {p : ℝ} (hp : 0 ≤ p)
    {x : Site d} (hx : x ∈ Λ) {C₁ C₂ : ℝ} (hC₁ : 0 < C₁)
    (hev : EvolutionBound D p x C₁) (hco : CommutatorBound D (p + (d : ℝ) + 2) x C₂)
    (P : Op d q Λ) {t : ℝ} (ht : 0 ≤ t) :
    quasilocalNorm p x (leftMulOp (alphaConj D (Complex.I * (t : ℂ)) P -
        alphaConj D (-(Complex.I * (t : ℂ))) P)) ≤
      2 * t * (C₁ * C₂ * (1 + t) ^ (p + (d : ℝ) + 2) *
        quasilocalNorm (p + 2 * (d : ℝ) + 2) x (leftMulOp P)) := by
  set M := quasilocalNorm (p + 2 * (d : ℝ) + 2) x (leftMulOp P) with hM
  set Q : Op d q Λ := commOp D P with hQ
  let G : ℝ → Op d q Λ := fun u => Complex.I • alphaConj D (Complex.I * (u : ℂ)) Q
  have hGcont : Continuous G := (continuous_alphaConj_imag D Q).const_smul Complex.I
  have hderiv : ∀ u : ℝ, HasDerivAt (fun v : ℝ => alphaConj D (Complex.I * (v : ℂ)) P) (G u) u :=
    fun u => hasDerivAt_alphaConj_imag hD P u
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -t) (b := t)
    (fun u _ => hderiv u) (hGcont.intervalIntegrable _ _)
  have hneg : -(Complex.I * (t : ℂ)) = Complex.I * ((-t : ℝ) : ℂ) := by push_cast; ring
  rw [hneg, ← hftc, intervalIntegral.integral_of_le (by linarith)]
  have hQnorm : quasilocalNorm (p + (d : ℝ) + 2) x (leftMulOp Q) ≤ C₂ * M := by
    rw [hQ, leftMulOp_commOp]
    have h := hco (leftMulOp P)
    have hexp : p + (d : ℝ) + 2 + (d : ℝ) = p + 2 * (d : ℝ) + 2 := by ring
    rwa [hexp] at h
  have hM0 : 0 ≤ M := quasilocalNorm_nonneg _ _ _
  have hs : 0 ≤ p + (d : ℝ) + 2 := by positivity
  have hb : ∀ u ∈ Set.Ioc (-t) t, quasilocalNorm p x (leftMulOp (G u)) ≤
      C₁ * C₂ * (1 + t) ^ (p + (d : ℝ) + 2) * M := by
    intro u hu
    change quasilocalNorm p x (leftMulOp (Complex.I • alphaConj D (Complex.I * (u : ℂ)) Q)) ≤ _
    rw [leftMulOp_smul_arg, quasilocalNorm_smul p hx, Complex.norm_I, one_mul]
    have hu' : |u| ≤ t := abs_le.mpr ⟨hu.1.le, hu.2⟩
    calc _ ≤ C₁ * (1 + |u|) ^ (p + (d : ℝ) + 2) *
            quasilocalNorm (p + (d : ℝ) + 2) x (leftMulOp Q) := leftMul_evolved_le hD hev Q u
      _ ≤ C₁ * (1 + t) ^ (p + (d : ℝ) + 2) * (C₂ * M) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hC₁.le) hQnorm
            (quasilocalNorm_nonneg _ _ _) (by positivity)
          exact Real.rpow_le_rpow (by positivity) (by linarith) hs
      _ = _ := by ring
  have hint : IntegrableOn G (Set.Ioc (-t) t) := hGcont.integrableOn_Ioc
  refine (quasilocalNorm_leftMul_integral_le p hx hint (integrable_const _)
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hb))).trans ?_
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
    ENNReal.toReal_ofReal (by linarith)]
  exact le_of_eq (by ring)

/-- `tanh(ad_D / 4) P` costs `2 d + 2` powers in the quasi-local norm. -/
private lemma leftMul_tanh_le (FA : HyperbolicFourierFacts) {D : Op d q Λ} (hD : D.IsHermitian)
    {p : ℝ} (hp : 0 ≤ p) {x : Site d} (hx : x ∈ Λ) {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hev : EvolutionBound D p x C₁) (hco : CommutatorBound D (p + (d : ℝ) + 2) x C₂)
    (P : Op d q Λ) :
    quasilocalNorm p x (leftMulOp (adFunc D (fun a => Real.tanh (a / 4)) P)) ≤
      2 * ((3 * C₁ * C₂ + 8 * C₁) * ∫ t in Set.Ioi (0 : ℝ), polyExp (p + (d : ℝ) + 2) t) *
        quasilocalNorm (p + 2 * (d : ℝ) + 2) x (leftMulOp P) := by
  set M := quasilocalNorm (p + 2 * (d : ℝ) + 2) x (leftMulOp P) with hM
  have hM0 : 0 ≤ M := quasilocalNorm_nonneg _ _ _
  have hs : 0 ≤ p + (d : ℝ) + 2 := by positivity
  set K := 3 * C₁ * C₂ + 8 * C₁ with hK
  have hK0 : 0 < K := by positivity
  have hb : ∀ t ∈ Set.Ioi (0 : ℝ), quasilocalNorm p x (leftMulOp
      (((Real.sinh (2 * Real.pi * t))⁻¹ : ℂ) •
        (alphaConj D (Complex.I * (t : ℂ)) P - alphaConj D (-(Complex.I * (t : ℂ))) P))) ≤
      K * M * polyExp (p + (d : ℝ) + 2) t := by
    intro t ht
    have ht0 : 0 < t := ht
    have hsh : 0 < Real.sinh (2 * Real.pi * t) :=
      lt_of_lt_of_le (mul_pos Real.pi_pos ht0) (sinh_two_pi_ge_linear ht0.le)
    rw [leftMulOp_smul_arg, quasilocalNorm_smul p hx, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hsh]
    set E := (1 + t) ^ (p + (d : ℝ) + 2) with hE
    have hE0 : 0 < E := by positivity
    have hpe : polyExp (p + (d : ℝ) + 2) t = E * Real.exp (-t) := by
      unfold polyExp; rw [abs_of_pos ht0]
    rw [hpe]
    rcases le_total t 1 with ht1 | ht1
    · have hinv : (Real.sinh (2 * Real.pi * t))⁻¹ ≤ (Real.pi * t)⁻¹ :=
        inv_anti₀ (mul_pos Real.pi_pos ht0) (sinh_two_pi_ge_linear ht0.le)
      have hd := leftMul_evolved_sub_le hD hp hx hC₁ hev hco P ht0.le
      have hexp : 1 ≤ 3 * Real.exp (-t) := by
        have h1 : Real.exp 1 * Real.exp (-t) = Real.exp (1 - t) := by
          rw [← Real.exp_add]; congr 1
        have h2 : 1 ≤ Real.exp (1 - t) := Real.one_le_exp (by linarith)
        have h3 := mul_le_mul_of_nonneg_right exp_one_le_three (Real.exp_pos (-t)).le
        linarith
      have hpi : 2 / Real.pi ≤ 1 := by
        rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
      calc (Real.sinh (2 * Real.pi * t))⁻¹ * _
          ≤ (Real.pi * t)⁻¹ * (2 * t * (C₁ * C₂ * E * M)) :=
            mul_le_mul hinv hd (quasilocalNorm_nonneg _ _ _) (by positivity)
        _ = (2 / Real.pi) * (C₁ * C₂ * E * M) := by
            have := Real.pi_pos.ne'; field_simp
        _ ≤ 1 * (C₁ * C₂ * E * M) := mul_le_mul_of_nonneg_right hpi (by positivity)
        _ ≤ (3 * Real.exp (-t)) * (C₁ * C₂ * E * M) :=
            mul_le_mul_of_nonneg_right hexp (by positivity)
        _ = (3 * C₁ * C₂) * M * (E * Real.exp (-t)) := by ring
        _ ≤ K * M * (E * Real.exp (-t)) := by
            have : 3 * C₁ * C₂ ≤ K := by rw [hK]; linarith
            gcongr
    · have hinv : (Real.sinh (2 * Real.pi * t))⁻¹ ≤ 4 * Real.exp (-t) := by
        have h1 := inv_anti₀ (by positivity) (sinh_two_pi_ge_exp ht1)
        have h2 : ((1 / 4 : ℝ) * Real.exp (2 * Real.pi * t))⁻¹ =
            4 * Real.exp (-(2 * Real.pi * t)) := by
          rw [mul_inv, Real.exp_neg]; norm_num
        rw [h2] at h1
        refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
        nlinarith [Real.pi_gt_three]
      have hone : ∀ v : ℝ, |v| = t →
          quasilocalNorm p x (leftMulOp (alphaConj D (Complex.I * (v : ℂ)) P)) ≤ C₁ * E * M := by
        intro v hv
        have h := leftMul_evolved_le hD hev P v
        rw [hv] at h
        refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact quasilocalNorm_mono_exp (by linarith [Nat.cast_nonneg (α := ℝ) d]) hx _
      have hneg : -(Complex.I * (t : ℂ)) = Complex.I * ((-t : ℝ) : ℂ) := by push_cast; ring
      have hd : quasilocalNorm p x (leftMulOp (alphaConj D (Complex.I * (t : ℂ)) P -
          alphaConj D (-(Complex.I * (t : ℂ))) P)) ≤ 2 * (C₁ * E * M) := by
        have hsub : leftMulOp (alphaConj D (Complex.I * (t : ℂ)) P -
            alphaConj D (-(Complex.I * (t : ℂ))) P) =
            leftMulOp (alphaConj D (Complex.I * (t : ℂ)) P) -
              leftMulOp (alphaConj D (Complex.I * ((-t : ℝ) : ℂ)) P) := by
          rw [hneg]; ext1 Y; exact Matrix.sub_mul _ _ Y
        rw [hsub]
        have h := quasilocalNorm_sub_le p hx (leftMulOp (alphaConj D (Complex.I * (t : ℂ)) P))
          (leftMulOp (alphaConj D (Complex.I * ((-t : ℝ) : ℂ)) P))
        have h1 := hone t (abs_of_pos ht0)
        have h2 := hone (-t) (by rw [abs_neg, abs_of_pos ht0])
        linarith
      calc (Real.sinh (2 * Real.pi * t))⁻¹ * _
          ≤ (4 * Real.exp (-t)) * (2 * (C₁ * E * M)) :=
            mul_le_mul hinv hd (quasilocalNorm_nonneg _ _ _) (by positivity)
        _ = (8 * C₁) * M * (E * Real.exp (-t)) := by ring
        _ ≤ K * M * (E * Real.exp (-t)) := by
            have : 8 * C₁ ≤ K := by rw [hK]; nlinarith [mul_pos hC₁ hC₂]
            gcongr
  have hN := quasilocalNorm_leftMul_integral_le p hx (ckgHc_integrable_time hD P)
    (((polyExp_integrable hs).integrableOn (s := Set.Ioi (0 : ℝ))).const_mul (K * M))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hb))
  rw [← adFunc_tanh_eq_integral FA hD P, leftMulOp_smul_arg, quasilocalNorm_smul p hx,
    integral_const_mul] at hN
  have hhalf : ‖(Complex.I / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [hhalf] at hN
  calc _ = 2 * (1 / 2 * quasilocalNorm p x
        (leftMulOp (adFunc D (fun a => Real.tanh (a / 4)) P))) := by ring
    _ ≤ 2 * (K * M * ∫ t in Set.Ioi (0 : ℝ), polyExp (p + (d : ℝ) + 2) t) :=
        mul_le_mul_of_nonneg_left hN (by norm_num)
    _ = _ := by ring

/-! ### The modular bound for the potential -/

/-- `e^{-a/4} sech(a/4) = 1 - tanh(a/4)` for the energy differences of `D`. -/
private lemma alphaConj_quarter_adFunc_sech {n : Type*} [Fintype n] [DecidableEq n]
    {D : Matrix n n ℂ} (hD : D.IsHermitian) (P : Matrix n n ℂ) :
    alphaConj D (-(1 / 4 : ℂ)) (adFunc D (fun a => (Real.cosh (a / 4))⁻¹) P) =
      P - adFunc D (fun a => Real.tanh (a / 4)) P := by
  rw [alphaConj_eq_alphaOp hD]
  unfold alphaOp
  rw [← fromEig_toEig hD (P - adFunc D (fun a => Real.tanh (a / 4)) P)]
  congr 1
  have hsub : toEig hD (P - adFunc D (fun a => Real.tanh (a / 4)) P) =
      toEig hD P - toEig hD (adFunc D (fun a => Real.tanh (a / 4)) P) := by
    unfold toEig; simp [Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub, toEig_adFunc hD, toEig_adFunc hD]
  ext i j
  simp only [Matrix.of_apply, Matrix.sub_apply]
  set a := hD.eigenvalues i - hD.eigenvalues j
  have h := exp_neg_mul_cosh_inv (a / 4)
  have hexp : Complex.exp (-(1 / 4 : ℂ) * ((a : ℝ) : ℂ)) = ((Real.exp (-(a / 4)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [hexp, ← mul_assoc, ← Complex.ofReal_mul, h]
  push_cast; ring

/-- CDL Lemma C.6 for the Hamiltonian of an interaction and a center in the region. -/
private lemma modular_potential_center_mem (FA : HyperbolicFourierFacts) (d q r₀ : ℕ) (J : ℝ)
    (p : ℝ) (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)) (x : Site d), x ∈ Λ →
      ∀ P : Op d q Λ, P.IsHermitian →
        quasilocalNorm p x (weightedCommOp (gibbsState (inducedHam I Λ))
          (adFunc (inducedHam I Λ) (fun a => (Real.cosh (a / 4))⁻¹) P)) ≤
            C * quasilocalNorm (p + 2 * (d : ℝ) + 2) x (leftMulOp P) := by
  obtain ⟨C₁, hC₁, hev⟩ := quasilocalNorm_evolution_le d q r₀ J p hp
  obtain ⟨C₂, hC₂, hco⟩ := quasilocalNorm_commutator_le d q r₀ J (p + (d : ℝ) + 2) (by positivity)
  set S := 2 * ((3 * C₁ * C₂ + 8 * C₁) * ∫ t in Set.Ioi (0 : ℝ), polyExp (p + (d : ℝ) + 2) t)
    with hS
  have hS0 : 0 ≤ S := by
    have h : 0 ≤ ∫ t in Set.Ioi (0 : ℝ), polyExp (p + (d : ℝ) + 2) t :=
      integral_nonneg fun t => polyExp_nonneg _ t
    positivity
  refine ⟨2 * (1 + S), by positivity, fun I Λ x hx P hP => ?_⟩
  have hD := inducedHam_isHermitian I Λ
  have hf : (adFunc (inducedHam I Λ) (fun a => (Real.cosh (a / 4))⁻¹) P).IsHermitian :=
    adFunc_isHermitian_of_even hD hP fun a => by rw [neg_div, Real.cosh_neg]
  have h1 := quasilocalNorm_weightedCommOp_le_leftMul p hx hD hf
  rw [alphaConj_quarter_adFunc_sech hD] at h1
  have h2 := leftMul_tanh_le FA hD hp hx hC₁ hC₂ (hev I Λ x hx) (hco I Λ x hx) P
  rw [← hS] at h2
  have h3 : quasilocalNorm p x (leftMulOp P) ≤
      quasilocalNorm (p + 2 * (d : ℝ) + 2) x (leftMulOp P) :=
    quasilocalNorm_mono_exp (by linarith [Nat.cast_nonneg (α := ℝ) d]) hx _
  have hsub : leftMulOp (P - adFunc (inducedHam I Λ) (fun a => Real.tanh (a / 4)) P) =
      leftMulOp P - leftMulOp (adFunc (inducedHam I Λ) (fun a => Real.tanh (a / 4)) P) := by
    ext1 Y; exact Matrix.sub_mul _ _ Y
  have h4 := quasilocalNorm_sub_le p hx (leftMulOp P)
    (leftMulOp (adFunc (inducedHam I Λ) (fun a => Real.tanh (a / 4)) P))
  rw [hsub] at h1
  linarith

/-- CDL Lemma C.6 for the Hamiltonian of an interaction and any center. -/
private lemma modular_potential_any_center (d q r₀ : ℕ) (J : ℝ) (p : ℝ) (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)) (x : Site d),
      ∀ P : Op d q Λ, P.IsHermitian →
        quasilocalNorm p x (weightedCommOp (gibbsState (inducedHam I Λ))
          (adFunc (inducedHam I Λ) (fun a => (Real.cosh (a / 4))⁻¹) P)) ≤
            C * quasilocalNorm (p + 2 * (d : ℝ) + 2) x (leftMulOp P) := by
  have FA := classicalFourierInputs_proved
  obtain ⟨C, hC, hmem⟩ := modular_potential_center_mem FA d q r₀ J p hp
  refine ⟨C, hC, fun I Λ x => ?_⟩
  by_cases hx : x ∈ Λ
  · exact hmem I Λ x hx
  -- Add the center to the region and switch off all interaction terms at the center.
  have hbig : ∀ Λ' : Finset (Site d), x ∈ Λ' → ∀ P : Op d q (Λ'.erase x), P.IsHermitian →
      quasilocalNorm p x (weightedCommOp (gibbsState (inducedHam I (Λ'.erase x)))
        (adFunc (inducedHam I (Λ'.erase x)) (fun a => (Real.cosh (a / 4))⁻¹) P)) ≤
          C * quasilocalNorm (p + 2 * (d : ℝ) + 2) x (leftMulOp P) := by
    intro Λ' hx' P hP
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hsub : Λ'.erase x ⊆ Λ' := Finset.erase_subset x Λ'
    have hD := inducedHam_isHermitian I (Λ'.erase x)
    have hham : inducedHam (scaleIncidentInteraction I x 0 h0) Λ' =
        embedOp hsub (inducedHam I (Λ'.erase x)) := by
      rw [inducedHam_scaleIncidentInteraction, partialInsertionHam_zero_eq_embedOp I Λ' hx']
    have h1 := hmem (scaleIncidentInteraction I x 0 h0) Λ' x hx' (embedOp hsub P)
      (embedOp_isHermitian hsub hP)
    rw [hham] at h1
    have h2 : adFunc (embedOp hsub (inducedHam I (Λ'.erase x)))
        (fun a => (Real.cosh (a / 4))⁻¹) (embedOp hsub P) =
        embedOp hsub (adFunc (inducedHam I (Λ'.erase x)) (fun a => (Real.cosh (a / 4))⁻¹) P) :=
      adFunc_sech_embedOp FA hsub hD P
    rw [h2] at h1
    calc _ ≤ _ := quasilocalNorm_weightedCommOp_le_embedOp hsub p hx' hD _
      _ ≤ _ := h1
      _ ≤ _ := mul_le_mul_of_nonneg_left (quasilocalNorm_leftMulOp_embedOp_le hsub _ x P) hC.le
  have h := hbig (insert x Λ) (Finset.mem_insert_self x Λ)
  rwa [Finset.erase_insert hx] at h

/-- CDL Lemma C.6: uniform modular multiplier bound for `f = sech(ad_D / 4) P`, with a constant
that depends only on `(d, q, r₀, J, p)`. -/
theorem cdl_lem_c6_modular_potential_proved {d q r₀ : ℕ} {J : ℝ} : ∀ (p : ℝ), 0 ≤ p →
    ∃ C_mod : ℝ, 0 < C_mod ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d))
        (x y : Site d) (s : ℝ), y ∈ Λ → s ∈ Set.Icc (0 : ℝ) 1 →
        ∀ (P : Op d q Λ), P.IsHermitian →
          let D := partialInsertionHam I Λ y s
          let f := adFunc D (fun a => (Real.cosh (a / 4))⁻¹) P
          quasilocalNorm p x (weightedCommOp (gibbsState D) f) ≤
            C_mod * quasilocalNorm (p + 2 * (d : ℝ) + 2) x (leftMulOp P) := by
  intro p hp
  obtain ⟨C, hC, h⟩ := modular_potential_any_center d q r₀ J p hp
  refine ⟨C, hC, fun I Λ x y s _ hs P hP => ?_⟩
  have h1 := h (scaleIncidentInteraction I y s hs) Λ x P hP
  rw [inducedHam_scaleIncidentInteraction] at h1
  exact h1

/-! ### The filtered weighted commutators -/

/-- CDL (C.31): locality of the filtered weighted commutators. -/
theorem cdlFilterLocality_proved (d q r₀ : ℕ) (J : ℝ) : CDLFilterLocality d q r₀ J := by
  intro p hp
  obtain ⟨C₁, hC₁, hev⟩ := quasilocalNorm_evolution_le d q r₀ J p hp.le
  obtain ⟨C₂, hC₂, hco₂⟩ := quasilocalNorm_commutator_le d q r₀ J (p + (d : ℝ) + 2) (by positivity)
  obtain ⟨C₃, hC₃, hco₃⟩ :=
    quasilocalNorm_commutator_le d q r₀ J (p + (d : ℝ) + 2 + (d : ℝ)) (by positivity)
  refine ⟨C₁ * (1 + C₂ * C₃), by positivity, fun I Λ y hy T _ t => ?_⟩
  have hne : Nonempty (Config d q Λ) := ⟨fun _ => ⟨0, by positivity⟩⟩
  have hD := inducedHam_isHermitian I Λ
  set D := inducedHam I Λ
  dsimp only
  set W := weightedCommOp (gibbsState D) T with hW
  set M := quasilocalNorm (p + 3 * (d : ℝ) + 2) y W with hM
  have hM0 : 0 ≤ M := quasilocalNorm_nonneg _ _ _
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  -- The double commutator.
  set W₂ := weightedCommOp (gibbsState D) (T + (1 / 4 : ℂ) • commOp D (commOp D T)) with hW₂
  have hW₂norm : quasilocalNorm (p + (d : ℝ) + 2) y W₂ ≤ (1 + C₂ * C₃) * M := by
    set R₁ := weightedCommOp (gibbsState D) (commOp D T) with hR₁
    set R₂ := weightedCommOp (gibbsState D) (commOp D (commOp D T)) with hR₂
    have h1 : quasilocalNorm (p + (d : ℝ) + 2 + (d : ℝ)) y R₁ ≤ C₃ * M := by
      have h := hco₃ I Λ y hy W
      have hexp : p + (d : ℝ) + 2 + (d : ℝ) + (d : ℝ) = p + 3 * (d : ℝ) + 2 := by ring
      rw [hexp] at h
      rw [hR₁, weightedCommOp_commOp hD]
      exact h
    have h2 : quasilocalNorm (p + (d : ℝ) + 2) y R₂ ≤ C₂ * (C₃ * M) := by
      rw [hR₂, weightedCommOp_commOp hD]
      exact (hco₂ I Λ y hy R₁).trans (mul_le_mul_of_nonneg_left h1 hC₂.le)
    have h3 : quasilocalNorm (p + (d : ℝ) + 2) y W ≤ M :=
      quasilocalNorm_mono_exp (by linarith) hy _
    have h4 : W₂ = W + (1 / 4 : ℂ) • R₂ := by
      rw [hW₂, weightedCommOp_add_arg, weightedCommOp_smul_arg]
    have h5 := quasilocalNorm_add_le (p + (d : ℝ) + 2) hy W ((1 / 4 : ℂ) • R₂)
    rw [quasilocalNorm_smul _ hy] at h5
    have hq : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    rw [hq] at h5
    rw [h4]
    have h6 : 0 ≤ C₂ * (C₃ * M) := by positivity
    linarith
  have hfil : weightedCommOp (gibbsState D) (entFilter D t T) =
      (timeConj D (-(t / 2))).comp (W₂.comp (timeConj D (-(-(t / 2))))) :=
    weightedCommOp_timeConj hD (-(t / 2)) _
  rw [hfil]
  have hhalf : |(-(t / 2))| ≤ |t| := by
    rw [abs_neg, abs_div, abs_two]; linarith [abs_nonneg t]
  calc _ ≤ C₁ * (1 + |(-(t / 2))|) ^ (p + (d : ℝ) + 2) * quasilocalNorm (p + (d : ℝ) + 2) y W₂ :=
        hev I Λ y hy W₂ (-(t / 2))
    _ ≤ C₁ * (1 + |t|) ^ (p + (d : ℝ) + 2) * ((1 + C₂ * C₃) * M) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hC₁.le) hW₂norm
          (quasilocalNorm_nonneg _ _ _) (by positivity)
        exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    _ = _ := by ring

/-! ### The weighted jumps of one site -/

/-- The Gaussian-filtered jumps of one site are quasi-local uniformly in the frequency. -/
private lemma leftMul_jump_le {D : Op d q Λ} (hD : D.IsHermitian) {p : ℝ} (hp : 0 ≤ p)
    {y : Site d} (hy : y ∈ Λ) {C₁ : ℝ} (hC₁ : 0 < C₁) (hev : EvolutionBound D p y C₁)
    (u : Fin (4 ^ q)) (w : ℝ) :
    quasilocalNorm p y (leftMulOp
      (adFunc D (fun k => ckgFilter ckgFilterConst k w) (onSitePauli hy u))) ≤
      ckgFilterConst / Real.sqrt Real.pi * (3 * C₁ * ∫ t : ℝ, polyExp (p + (d : ℝ) + 2) t) := by
  have hs : 0 ≤ p + (d : ℝ) + 2 := by positivity
  have hc0 : 0 ≤ ckgFilterConst / Real.sqrt Real.pi :=
    div_nonneg ckgFilterConst_pos.le (Real.sqrt_nonneg _)
  rw [adFunc_ckgFilter_eq_integral hD, leftMulOp_smul_arg, quasilocalNorm_smul p hy,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]
  refine mul_le_mul_of_nonneg_left ?_ hc0
  have hint : Integrable (fun t : ℝ =>
      (Complex.exp (-(t : ℂ) ^ 2 - Complex.I * (w : ℂ) * (t : ℂ))) •
        alphaConj D (Complex.I * (t : ℂ)) (onSitePauli hy u)) := by
    simpa only [add_zero] using ckgFilter_integrable_time hD (onSitePauli hy u) 0 w
  rw [← integral_const_mul]
  refine quasilocalNorm_leftMul_integral_le p hy hint
    ((polyExp_integrable hs).const_mul (3 * C₁)) (Filter.Eventually.of_forall fun t => ?_)
  rw [leftMulOp_smul_arg, quasilocalNorm_smul p hy, Complex.norm_exp]
  have hre : (-(t : ℂ) ^ 2 - Complex.I * (w : ℂ) * (t : ℂ)).re = -(t ^ 2) := by
    simp [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, sq]
  rw [hre]
  have h1 : quasilocalNorm p y
      (leftMulOp (alphaConj D (Complex.I * (t : ℂ)) (onSitePauli hy u))) ≤
      C₁ * (1 + |t|) ^ (p + (d : ℝ) + 2) := by
    refine (leftMul_evolved_le hD hev _ t).trans ?_
    calc _ ≤ C₁ * (1 + |t|) ^ (p + (d : ℝ) + 2) * 1 :=
          mul_le_mul_of_nonneg_left (quasilocalNorm_leftMul_onSitePauli_le _ hy u) (by positivity)
      _ = _ := mul_one _
  have h2 : Real.exp (-(t ^ 2)) ≤ 3 * Real.exp (-|t|) := by
    calc Real.exp (-(t ^ 2)) ≤ Real.exp (1 + -|t|) :=
          Real.exp_le_exp.mpr (by nlinarith [sq_abs t, sq_nonneg (|t| - 1), abs_nonneg t])
      _ = Real.exp 1 * Real.exp (-|t|) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right exp_one_le_three (Real.exp_pos _).le
  calc _ ≤ (3 * Real.exp (-|t|)) * (C₁ * (1 + |t|) ^ (p + (d : ℝ) + 2)) :=
        mul_le_mul h2 h1 (quasilocalNorm_nonneg _ _ _) (by positivity)
    _ = 3 * C₁ * polyExp (p + (d : ℝ) + 2) t := by unfold polyExp; ring

section WeightedJump

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `σ^{1/4} M σ^{-1/4} = α_{-1/4}(M)`. -/
private lemma gibbs_quarter_conj [Nonempty n] {D : Matrix n n ℂ} (hD : D.IsHermitian)
    (M : Matrix n n ℂ) :
    cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) (gibbsState D) * M *
      cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) (gibbsState D) = alphaConj D (-(1 / 4 : ℂ)) M := by
  obtain ⟨Z, hZ, hZeq, _⟩ := gibbsState_eq_cfc hD
  rw [gibbsState_rpow_eq_smul_matExp hD, gibbsState_rpow_eq_smul_matExp hD, hZeq,
    Complex.ofReal_re, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Complex.ofReal_mul, ← Real.rpow_add hZ]
  have h0 : -(1 / 4 : ℝ) + -(-1 / 4 : ℝ) = 0 := by ring
  rw [h0, Real.rpow_zero, Complex.ofReal_one, one_smul]
  unfold alphaConj
  have h1 : -(((1 / 4 : ℝ)) : ℂ) = -(1 / 4 : ℂ) := by push_cast; ring
  have h2 : -(((-1 / 4 : ℝ)) : ℂ) = - -(1 / 4 : ℂ) := by push_cast; ring
  rw [h1, h2]

private lemma ckgWeightedJump_eq [Nonempty n] {D : Matrix n n ℂ} (hD : D.IsHermitian)
    (u : Matrix n n ℂ) (z : ℝ) :
    ckgWeightedJump D u z = alphaConj D (-(1 / 4 : ℂ))
      (adFunc D (fun k => ckgFilter ckgFilterConst k z) u)ᴴ :=
  gibbs_quarter_conj hD _

/-- `α_{-1/4}(A) = e^{z/2 + 1/4} J(-z-1)` for the weighted jump `A`. -/
private lemma alphaConj_weightedJump [Nonempty n] {D u : Matrix n n ℂ} (hD : D.IsHermitian)
    (hu : u.IsHermitian) (z : ℝ) :
    alphaConj D (-(1 / 4 : ℂ)) (ckgWeightedJump D u z) =
      ((Real.exp (z / 2 + 1 / 4) : ℝ) : ℂ) •
        adFunc D (fun k => ckgFilter ckgFilterConst k (-z - 1)) u := by
  rw [ckgWeightedJump_eq hD, alphaConj_add hD, adFunc_ckgFilter_conjTranspose hD hu]
  have h0 : -(1 / 4 : ℂ) + -(1 / 4 : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h0, alphaConj_adFunc_ckgFilter hD]
  have h1 : (-1 / 2 : ℝ) * -z + (-1 / 2) ^ 2 = z / 2 + 1 / 4 := by ring
  have h2 : -z + 2 * (-1 / 2 : ℝ) = -z - 1 := by ring
  rw [h1, h2]

/-- `α_{-1/4}(A*) = J(z)` for the weighted jump `A`. -/
private lemma alphaConj_weightedJump_adjoint [Nonempty n] {D : Matrix n n ℂ}
    (hD : D.IsHermitian) (u : Matrix n n ℂ) (z : ℝ) :
    alphaConj D (-(1 / 4 : ℂ)) (ckgWeightedJump D u z)ᴴ =
      adFunc D (fun k => ckgFilter ckgFilterConst k z) u := by
  rw [ckgWeightedJump_eq hD, alphaConj_conjTranspose hD, Matrix.conjTranspose_conjTranspose,
    alphaConj_add hD]
  have h0 : -(1 / 4 : ℂ) + -star (-(1 / 4 : ℂ)) = 0 := by simp
  rw [h0, alphaConj_zero hD]

private lemma ckgPairJump_isHermitian_aux (D u : Matrix n n ℂ) (r : Fin 2) (z : ℝ) :
    (ckgPairJump D u r z).IsHermitian := by
  unfold ckgPairJump
  dsimp only
  set A := ckgWeightedJump D u z
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  congr 1
  split_ifs
  · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
      add_comm]
    congr 1; simp
  · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose,
      ← neg_sub A Aᴴ, smul_neg, ← neg_smul]
    congr 1; simp

end WeightedJump

/-- The two Gaussian factors that remain after the modular shift. -/
private lemma sqrt_ckgGamma_bounds (z : ℝ) :
    Real.sqrt (ckgGamma z / 2) ≤ Real.exp (-(z + 1) ^ 2 / 4) ∧
      Real.sqrt (ckgGamma z / 2) * Real.exp (z / 2 + 1 / 4) ≤ Real.exp (-z ^ 2 / 4) := by
  have h1 : Real.sqrt (ckgGamma z / 2) ≤ Real.exp (-(z + 1) ^ 2 / 4) := by
    rw [Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_nat_mul]
    have h : ((2 : ℕ) : ℝ) * (-(z + 1) ^ 2 / 4) = -(z + 1) ^ 2 / 2 := by push_cast; ring
    rw [h]
    change Real.exp (-(z + 1) ^ 2 / 2) / 2 ≤ _
    linarith [Real.exp_pos (-(z + 1) ^ 2 / 2)]
  refine ⟨h1, ?_⟩
  calc _ ≤ Real.exp (-(z + 1) ^ 2 / 4) * Real.exp (z / 2 + 1 / 4) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (-z ^ 2 / 4) := by rw [← Real.exp_add]; congr 1; ring

/-- The weighted commutator of one weighted jump matrix decays like a Gaussian. -/
private lemma weightedComm_pairJump_le {D : Op d q Λ} (hD : D.IsHermitian) {p : ℝ}
    {y : Site d} (hy : y ∈ Λ) {K : ℝ} (hK : 0 ≤ K) (u : Fin (4 ^ q))
    (hJ : ∀ w : ℝ, quasilocalNorm p y (leftMulOp
      (adFunc D (fun k => ckgFilter ckgFilterConst k w) (onSitePauli hy u))) ≤ K)
    (r : Fin 2) (z : ℝ) :
    quasilocalNorm p y (weightedCommOp (gibbsState D) (ckgPairJump D (onSitePauli hy u) r z)) ≤
      2 * K * (Real.exp (-z ^ 2 / 4) + Real.exp (-(z + 1) ^ 2 / 4)) := by
  have hne : Nonempty (Config d q Λ) := ⟨fun _ => ⟨0, by positivity⟩⟩
  refine (quasilocalNorm_weightedCommOp_le_leftMul p hy hD
    (ckgPairJump_isHermitian_aux D _ r z)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  set A := ckgWeightedJump D (onSitePauli hy u) z with hA
  set g := Real.sqrt (ckgGamma z / 2) with hg
  have hg0 : 0 ≤ g := Real.sqrt_nonneg _
  set X := adFunc D (fun k => ckgFilter ckgFilterConst k (-z - 1)) (onSitePauli hy u) with hX
  set X' := adFunc D (fun k => ckgFilter ckgFilterConst k z) (onSitePauli hy u) with hX'
  set e := Real.exp (z / 2 + 1 / 4) with he
  have he0 : 0 < e := Real.exp_pos _
  have h1 : alphaConj D (-(1 / 4 : ℂ)) A = (e : ℂ) • X :=
    alphaConj_weightedJump hD (onSitePauli_isHermitian hy u) z
  have h2 : alphaConj D (-(1 / 4 : ℂ)) Aᴴ = X' := alphaConj_weightedJump_adjoint hD _ z
  let L : Op d q Λ →ₗ[ℂ] SuperOp d q Λ :=
    { toFun := fun M => leftMulOp (alphaConj D (-(1 / 4 : ℂ)) M)
      map_add' := fun M N => by
        rw [← leftMulOp_add_arg]; congr 1; simp [alphaConj, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c M => by
        rw [RingHom.id_apply, ← leftMulOp_smul_arg]; congr 1; simp [alphaConj] }
  have hLA : L A = (e : ℂ) • leftMulOp X := by
    change leftMulOp (alphaConj D (-(1 / 4 : ℂ)) A) = _
    rw [h1, leftMulOp_smul_arg]
  have hLA' : L Aᴴ = leftMulOp X' := by
    change leftMulOp (alphaConj D (-(1 / 4 : ℂ)) Aᴴ) = _
    rw [h2]
  have hNA : quasilocalNorm p y (L A) ≤ e * K := by
    rw [hLA, quasilocalNorm_smul p hy, Complex.norm_real, Real.norm_eq_abs, abs_of_pos he0]
    exact mul_le_mul_of_nonneg_left (hJ _) he0.le
  have hNA' : quasilocalNorm p y (L Aᴴ) ≤ K := by rw [hLA']; exact hJ _
  have hmain : quasilocalNorm p y (L (ckgPairJump D (onSitePauli hy u) r z)) ≤
      g * (1 / 2 * (e * K + K)) := by
    unfold ckgPairJump
    dsimp only
    rw [← hA, ← hg, map_smul, quasilocalNorm_smul p hy, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hg0]
    refine mul_le_mul_of_nonneg_left ?_ hg0
    split_ifs
    · rw [map_smul, map_add, quasilocalNorm_smul p hy]
      have h := quasilocalNorm_add_le p hy (L A) (L Aᴴ)
      have hn : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [hn]; linarith
    · rw [map_smul, map_sub, quasilocalNorm_smul p hy]
      have h := quasilocalNorm_sub_le p hy (L A) (L Aᴴ)
      have hn : ‖(1 / (2 * Complex.I) : ℂ)‖ = 1 / 2 := by simp
      rw [hn]; linarith
  refine hmain.trans ?_
  obtain ⟨hb1, hb2⟩ := sqrt_ckgGamma_bounds z
  rw [← hg] at hb1 hb2
  rw [← he] at hb2
  have h3 := mul_le_mul_of_nonneg_right hb1 hK
  have h4 := mul_le_mul_of_nonneg_right hb2 hK
  have h5 : 0 ≤ Real.exp (-(z + 1) ^ 2 / 4) * K := by positivity
  have h6 : 0 ≤ Real.exp (-z ^ 2 / 4) * K := by positivity
  have h7 : g * (1 / 2 * (e * K + K)) = 1 / 2 * (g * e * K) + 1 / 2 * (g * K) := by ring
  rw [h7]
  linarith

/-- CDL Lemma C.5, second display: the weighted commutators of the weighted jumps of one site
have uniformly bounded integrated squared quasi-local norm. -/
theorem cdlJumpBound_proved (d q r₀ : ℕ) (J : ℝ) : CDLJumpBound d q r₀ J := by
  intro p hp
  obtain ⟨C₁, hC₁, hev⟩ := quasilocalNorm_evolution_le d q r₀ J p hp.le
  set K := ckgFilterConst / Real.sqrt Real.pi *
    (3 * C₁ * ∫ t : ℝ, polyExp (p + (d : ℝ) + 2) t) with hKdef
  have hK : 0 ≤ K := by
    have h1 : 0 ≤ ∫ t : ℝ, polyExp (p + (d : ℝ) + 2) t :=
      integral_nonneg fun t => polyExp_nonneg _ t
    have h2 : 0 < ckgFilterConst := ckgFilterConst_pos
    positivity
  let g : ℝ → ℝ := fun z =>
    8 * K ^ 2 * (Real.exp (-(1 / 2) * z ^ 2) + Real.exp (-(1 / 2) * (z + 1) ^ 2))
  have hgauss : Integrable (fun z : ℝ => Real.exp (-(1 / 2) * z ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hgint : Integrable g := (hgauss.add (hgauss.comp_add_right 1)).const_mul _
  have hg0 : ∀ z, 0 ≤ g z := fun z => by dsimp only [g]; positivity
  have hG : 0 ≤ ∫ z, g z := integral_nonneg hg0
  refine ⟨(4 ^ q : ℕ) * (2 * ∫ z, g z) + 1, by positivity, fun I Λ y hy => ?_⟩
  have hD := inducedHam_isHermitian I Λ
  dsimp only
  have hterm : ∀ (u : Fin (4 ^ q)) (r : Fin 2), ∫ z : ℝ,
      (quasilocalNorm p y (weightedCommOp (gibbsState (inducedHam I Λ))
        (ckgPairJump (inducedHam I Λ) (onSitePauli hy u) r z))) ^ 2 ≤ ∫ z, g z := by
    intro u r
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => sq_nonneg _) hgint
      (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    have h := weightedComm_pairJump_le hD hy hK u
      (fun w => leftMul_jump_le hD hp.le hy hC₁ (hev I Λ y hy) u w) r z
    set a := Real.exp (-z ^ 2 / 4) with ha
    set b := Real.exp (-(z + 1) ^ 2 / 4) with hb
    have ha2 : Real.exp (-(1 / 2) * z ^ 2) = a ^ 2 := by
      rw [ha, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hb2 : Real.exp (-(1 / 2) * (z + 1) ^ 2) = b ^ 2 := by
      rw [hb, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc _ ≤ (2 * K * (a + b)) ^ 2 := pow_le_pow_left₀ (quasilocalNorm_nonneg _ _ _) h 2
      _ ≤ 8 * K ^ 2 * (a ^ 2 + b ^ 2) := by
          nlinarith [mul_nonneg (sq_nonneg K) (sq_nonneg (a - b))]
      _ = g z := by dsimp only [g]; rw [ha2, hb2]
  calc _ ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0), ∑ _r : Fin 2, ∫ z, g z :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun r _ => hterm u r
    _ ≤ ∑ _u : Fin (4 ^ q), ∑ _r : Fin 2, ∫ z, g z :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => Finset.sum_nonneg fun _ _ => hG
    _ = (4 ^ q : ℕ) * (2 * ∫ z, g z) := by simp
    _ ≤ _ := by linarith

end QuantumThermalization
