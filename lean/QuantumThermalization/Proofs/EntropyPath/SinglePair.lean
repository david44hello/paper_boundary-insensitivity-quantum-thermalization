-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Core.PairEstimates
import QuantumThermalization.Proofs.SpinAlgebraProps
import QuantumThermalization.Proofs.SuperOpNorms
import QuantumThermalization.Proofs.ExteriorCut
import QuantumThermalization.Proofs.SemigroupDuhamel
import QuantumThermalization.Proofs.Theorem72
import QuantumThermalization.Proofs.EntropyPath.CopyFilters
import QuantumThermalization.Proofs.EntropyPath.NormFacts

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The entropy derivative of one pair on independent copies

The pair bound of Chen, Ding and Lu (arXiv:2610.31571v2, (C.29)) and the locality of the filtered
weighted commutators (C.31) give one family of filters for a pair `(V, C)`, which serves all
numbers of copies and all vectors at the same time. The two integrals of the pair bound are
balanced with the factor `√(a_C / a_V)`, where `a_V` and `a_C` are the quasi-local norms of the
weighted commutators of `V` and `C`.
-/

public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### The weight `(1 + t²)^{-N}` -/

/-- The weight of the pair bound. -/
private noncomputable def pairWeight (N : ℕ) (t : ℝ) : ℝ := ((1 + t ^ 2) ^ N)⁻¹

private lemma pairWeight_pos (N : ℕ) (t : ℝ) : 0 < pairWeight N t := by
  unfold pairWeight; positivity

private lemma continuous_pairWeight (N : ℕ) : Continuous (pairWeight N) := by
  unfold pairWeight
  exact Continuous.inv₀ (by fun_prop) (fun t => by positivity)

private lemma pairWeight_mul_growth_le {N : ℕ} {p₁ : ℝ} (hp₁ : 0 ≤ p₁) (hN : p₁ + 1 ≤ N) (t : ℝ) :
    pairWeight N t * ((1 + |t|) ^ p₁) ^ 2 ≤ 2 ^ p₁ * (1 + t ^ 2)⁻¹ := by
  have hb : (1 : ℝ) ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
  have hb0 : (0 : ℝ) < 1 + t ^ 2 := by linarith
  have ha0 : (0 : ℝ) ≤ 1 + |t| := by positivity
  have h1 : ((1 + |t|) ^ p₁) ^ 2 = ((1 + |t|) ^ 2) ^ p₁ := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ha0, ← Real.rpow_mul ha0,
      mul_comm]
  have h2 : (1 + |t|) ^ 2 ≤ 2 * (1 + t ^ 2) := by
    nlinarith [sq_nonneg (1 - |t|), sq_abs t]
  have h3 : ((1 + |t|) ^ 2) ^ p₁ ≤ 2 ^ p₁ * (1 + t ^ 2) ^ p₁ := by
    rw [← Real.mul_rpow (by norm_num) hb0.le]
    exact Real.rpow_le_rpow (by positivity) h2 hp₁
  have h4 : (1 + t ^ 2) ^ p₁ ≤ (1 + t ^ 2) ^ N * (1 + t ^ 2)⁻¹ := by
    have h5 : (1 + t ^ 2) ^ p₁ ≤ (1 + t ^ 2) ^ ((N : ℝ) - 1) :=
      Real.rpow_le_rpow_of_exponent_le hb (by linarith)
    rwa [Real.rpow_sub hb0, Real.rpow_one, Real.rpow_natCast, div_eq_mul_inv] at h5
  rw [h1]
  unfold pairWeight
  rw [inv_mul_le_iff₀ (by positivity)]
  calc ((1 + |t|) ^ 2) ^ p₁ ≤ 2 ^ p₁ * (1 + t ^ 2) ^ p₁ := h3
    _ ≤ 2 ^ p₁ * ((1 + t ^ 2) ^ N * (1 + t ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = (1 + t ^ 2) ^ N * (2 ^ p₁ * (1 + t ^ 2)⁻¹) := by ring

/-- A continuous function of growth `(1 + |t|)^{2 p₁}` is integrable against the weight. -/
private lemma integrable_pairWeight_mul {N : ℕ} {p₁ : ℝ} (hp₁ : 0 ≤ p₁) (hN : p₁ + 1 ≤ N)
    {F : ℝ → ℝ} (hF : Continuous F) {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ t, |F t| ≤ M * ((1 + |t|) ^ p₁) ^ 2) :
    MeasureTheory.Integrable (fun t => pairWeight N t * F t) := by
  refine MeasureTheory.Integrable.mono' (integrable_inv_one_add_sq.const_mul (M * 2 ^ p₁))
    ((continuous_pairWeight N).mul hF).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pairWeight_pos N t)]
  calc pairWeight N t * |F t| ≤ pairWeight N t * (M * ((1 + |t|) ^ p₁) ^ 2) :=
        mul_le_mul_of_nonneg_left (hle t) (pairWeight_pos N t).le
    _ = M * (pairWeight N t * ((1 + |t|) ^ p₁) ^ 2) := by ring
    _ ≤ M * (2 ^ p₁ * (1 + t ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left (pairWeight_mul_growth_le hp₁ hN t) hM
    _ = M * 2 ^ p₁ * (1 + t ^ 2)⁻¹ := by ring

private lemma one_le_growth {p₁ : ℝ} (hp₁ : 0 ≤ p₁) (t : ℝ) : 1 ≤ (1 + |t|) ^ p₁ :=
  Real.one_le_rpow (by linarith [abs_nonneg t]) hp₁

private lemma continuous_growth {p₁ : ℝ} (hp₁ : 0 ≤ p₁) :
    Continuous (fun t : ℝ => (1 + |t|) ^ p₁) :=
  Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hp₁)

private lemma integral_pos_of_continuous {F : ℝ → ℝ} (hc : Continuous F)
    (hi : MeasureTheory.Integrable F) (hpos : ∀ t, 0 < F t) : 0 < ∫ t, F t :=
  MeasureTheory.integral_pos_of_integrable_nonneg_nonzero (x := (0 : ℝ)) hc hi
    (fun t => (hpos t).le) (hpos 0).ne'

/-- The three integrability facts for a nonnegative function of growth `(1 + |t|)^{p₁}`. -/
private lemma integrable_pairWeight_all {N : ℕ} {p₁ : ℝ} (hp₁ : 0 ≤ p₁) (hN : p₁ + 1 ≤ N)
    {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ t, 0 ≤ g t) {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ t, g t ≤ M * (1 + |t|) ^ p₁) :
    MeasureTheory.Integrable (pairWeight N) ∧
    MeasureTheory.Integrable (fun t => pairWeight N t * g t) ∧
    MeasureTheory.Integrable (fun t => pairWeight N t * (g t) ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := integrable_pairWeight_mul hp₁ hN (F := fun _ => 1) continuous_const zero_le_one
      (fun t => by
        have := one_le_growth hp₁ t
        rw [abs_one, one_mul]; nlinarith)
    simpa using h
  · refine integrable_pairWeight_mul hp₁ hN hg hM fun t => ?_
    have h1 := one_le_growth hp₁ t
    rw [abs_of_nonneg (hg0 t)]
    refine le_trans (hle t) (mul_le_mul_of_nonneg_left ?_ hM)
    nlinarith
  · refine integrable_pairWeight_mul hp₁ hN (hg.pow 2) (sq_nonneg M) fun t => ?_
    rw [abs_of_nonneg (sq_nonneg _), ← mul_pow]
    exact pow_le_pow_left₀ (hg0 t) (hle t) 2

/-- Cauchy-Schwarz for a weight of positive total mass. -/
private lemma sq_integral_weight_le {ρ g : ℝ → ℝ} (hρ : ∀ t, 0 ≤ ρ t)
    (hi : MeasureTheory.Integrable ρ) (hig : MeasureTheory.Integrable (fun t => ρ t * g t))
    (hig2 : MeasureTheory.Integrable (fun t => ρ t * (g t) ^ 2)) (h0 : 0 < ∫ t, ρ t) :
    (∫ t, ρ t * g t) ^ 2 ≤ (∫ t, ρ t) * ∫ t, ρ t * (g t) ^ 2 := by
  set I₀ := ∫ t, ρ t with hI₀
  set I₁ := ∫ t, ρ t * g t with hI₁
  set I₂ := ∫ t, ρ t * (g t) ^ 2 with hI₂
  have hnn : 0 ≤ ∫ t, ρ t * (I₀ * g t - I₁) ^ 2 :=
    MeasureTheory.integral_nonneg fun t => mul_nonneg (hρ t) (sq_nonneg _)
  have hexp : ∫ t, ρ t * (I₀ * g t - I₁) ^ 2 =
      I₀ ^ 2 * I₂ - 2 * I₀ * I₁ * I₁ + I₁ ^ 2 * I₀ := by
    have hfun : (fun t => ρ t * (I₀ * g t - I₁) ^ 2) = fun t =>
        (I₀ ^ 2 * (ρ t * (g t) ^ 2) - 2 * I₀ * I₁ * (ρ t * g t)) + I₁ ^ 2 * ρ t := by
      funext t; ring
    have hsub : MeasureTheory.Integrable (fun t =>
        I₀ ^ 2 * (ρ t * (g t) ^ 2) - 2 * I₀ * I₁ * (ρ t * g t)) :=
      (hig2.const_mul _).sub (hig.const_mul _)
    rw [hfun, MeasureTheory.integral_add hsub (hi.const_mul _),
      MeasureTheory.integral_sub (hig2.const_mul _) (hig.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul]
  rw [hexp] at hnn
  have h1 : 0 ≤ I₀ * (I₀ * I₂ - I₁ ^ 2) := by nlinarith
  have h2 := nonneg_of_mul_nonneg_right h1 h0
  linarith

/-- The product of the two weighted integrals after balancing with the factor `χ`. -/
private lemma mul_integral_weight_le {ρ g h : ℝ → ℝ} (hρ : ∀ t, 0 ≤ ρ t)
    (hi : MeasureTheory.Integrable ρ) (h0 : 0 < ∫ t, ρ t)
    (hig : MeasureTheory.Integrable (fun t => ρ t * g t))
    (hig2 : MeasureTheory.Integrable (fun t => ρ t * (g t) ^ 2))
    (hih : MeasureTheory.Integrable (fun t => ρ t * h t))
    (hih2 : MeasureTheory.Integrable (fun t => ρ t * (h t) ^ 2)) {χ : ℝ} (hχ : 0 < χ) :
    (∫ t, ρ t * g t) * (∫ t, ρ t * h t) ≤
      (1 / 2 : ℝ) * ∫ t, (∫ s, ρ s) * ρ t * ((χ * g t) ^ 2 + (χ⁻¹ * h t) ^ 2) := by
  have hg := sq_integral_weight_le hρ hi hig hig2 h0
  have hh := sq_integral_weight_le hρ hi hih hih2 h0
  set I₀ := ∫ t, ρ t with hI₀
  set a := ∫ t, ρ t * g t with ha
  set b := ∫ t, ρ t * h t with hb
  have hexp : ∫ t, I₀ * ρ t * ((χ * g t) ^ 2 + (χ⁻¹ * h t) ^ 2) =
      χ ^ 2 * (I₀ * ∫ t, ρ t * (g t) ^ 2) + χ⁻¹ ^ 2 * (I₀ * ∫ t, ρ t * (h t) ^ 2) := by
    have hfun : (fun t => I₀ * ρ t * ((χ * g t) ^ 2 + (χ⁻¹ * h t) ^ 2)) = fun t =>
        (χ ^ 2 * I₀) * (ρ t * (g t) ^ 2) + (χ⁻¹ ^ 2 * I₀) * (ρ t * (h t) ^ 2) := by
      funext t; ring
    rw [hfun, MeasureTheory.integral_add (hig2.const_mul _) (hih2.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    ring
  rw [hexp]
  have h1 : χ ^ 2 * a ^ 2 ≤ χ ^ 2 * (I₀ * ∫ t, ρ t * (g t) ^ 2) :=
    mul_le_mul_of_nonneg_left hg (sq_nonneg _)
  have h2 : χ⁻¹ ^ 2 * b ^ 2 ≤ χ⁻¹ ^ 2 * (I₀ * ∫ t, ρ t * (h t) ^ 2) :=
    mul_le_mul_of_nonneg_left hh (sq_nonneg _)
  have h3 : a * b = (χ * a) * (χ⁻¹ * b) := by field_simp
  nlinarith [sq_nonneg (χ * a - χ⁻¹ * b)]

/-! ### Continuity of the filtered weighted commutators -/

private lemma continuous_hsNorm {n : Type*} [Fintype n] :
    Continuous (fun Y : Matrix n n ℂ => hsNorm Y) := by
  unfold hsNorm
  exact Real.continuous_sqrt.comp (Complex.continuous_re.comp
    ((continuous_id.matrix_conjTranspose.matrix_mul continuous_id).matrix_trace))

private lemma continuous_entFilter {n : Type*} [Fintype n] [DecidableEq n] (D T : Matrix n n ℂ) :
    Continuous (fun t : ℝ => entFilter D t T) := by
  unfold entFilter
  exact (continuous_alphaConj_imag D (T + (1 / 4 : ℂ) • commOp D (commOp D T))).comp
    (continuous_id.div_const 2).neg

private lemma continuous_embedCopySuperOp_weightedCommOp {m d q : ℕ} {Λ : Finset (Site d)}
    (c : Fin m) (σ : Op d q Λ) (Y : TensorOp m d q Λ) :
    Continuous (fun T : Op d q Λ => embedCopySuperOp c (weightedCommOp σ T) Y) := by
  let Φ : Op d q Λ →ₗ[ℂ] TensorOp m d q Λ :=
    { toFun := fun T => embedCopySuperOp c (weightedCommOp σ T) Y
      map_add' := fun A B => by
        rw [weightedCommOp_add_arg, embedCopySuperOp_add, LinearMap.add_apply]
      map_smul' := fun r A => by
        rw [weightedCommOp_smul_arg, embedCopySuperOp_smul, LinearMap.smul_apply, RingHom.id_apply] }
  exact Φ.continuous_of_finiteDimensional

/-! ### Data of one pair -/

/-- The two filtered weighted commutators in the pair bound on `m` copies. -/
private lemma abs_pairEntDeriv_le_of_pairBound {N : ℕ} {C_N : ℝ}
    (hCN : ∀ {m d q : ℕ} {Λ : Finset (Site d)} (D V C Y : TensorOp m d q Λ),
      D.IsHermitian → V.IsHermitian → Cᴴ = -C → Y.IsHermitian →
      |matPairEntDeriv D V C Y| ≤ C_N *
        (∫ t : ℝ, ((1 + t ^ 2) ^ N)⁻¹ *
          hsNorm (weightedCommOp (gibbsState D) (entFilter D t V) Y)) *
        (∫ t : ℝ, ((1 + t ^ 2) ^ N)⁻¹ *
          hsNorm (weightedCommOp (gibbsState D) (entFilter D t C) Y)))
    {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m) {D V C : Op d q Λ} {Y : TensorOp m d q Λ}
    (hD : D.IsHermitian) (hV : V.IsHermitian) (hC : Cᴴ = -C) (hY : Y.IsHermitian) :
    |pairEntDeriv c D V C Y| ≤ C_N *
      (∫ t : ℝ, pairWeight N t *
        hsNorm (embedCopySuperOp c (weightedCommOp (gibbsState D) (entFilter D t V)) Y)) *
      (∫ t : ℝ, pairWeight N t *
        hsNorm (embedCopySuperOp c (weightedCommOp (gibbsState D) (entFilter D t C)) Y)) := by
  have h := hCN (tensorHam (m := m) D) (embedCopy c V) (embedCopy c C) Y
    (tensorHam_isHermitian hD) (embedCopy_isHermitian c hV)
    (by rw [embedCopy_conjTranspose, hC, embedCopy_neg]) hY
  rw [matPairEntDeriv_copies c hD] at h
  simp only [entFilter_copies, weightedCommOp_copies c hD] at h
  exact h

private lemma hsNorm_embedCopySuperOp_le_quasilocalNorm {m d q : ℕ} {Λ : Finset (Site d)}
    (c : Fin m) {p : ℝ} (hp : 0 ≤ p) {y : Site d} (hy : y ∈ Λ) (T : SuperOp d q Λ)
    {Y : TensorOp m d q Λ} (hY : hsNorm Y = 1) :
    hsNorm (embedCopySuperOp c T Y) ≤ quasilocalNorm p y T := by
  have h := hsNorm_embedCopySuperOp_le c T Y
  rw [hY, mul_one] at h
  exact h.trans (superOpHSNorm_le_quasilocalNorm hp hy T)

/-- One pair, from the pair bound and the locality of the filters, with explicit constants. -/
private lemma single_pair_core {d q : ℕ} {Λ : Finset (Site d)} {N : ℕ} {C_N κ p p₁ : ℝ}
    (hC_N : 0 < C_N) (hκ : 0 < κ) (hp : 0 ≤ p) (hp₁ : 0 ≤ p₁) (hN : p₁ + 1 ≤ N)
    (hCN : ∀ {m d q : ℕ} {Λ : Finset (Site d)} (D V C Y : TensorOp m d q Λ),
      D.IsHermitian → V.IsHermitian → Cᴴ = -C → Y.IsHermitian →
      |matPairEntDeriv D V C Y| ≤ C_N *
        (∫ t : ℝ, ((1 + t ^ 2) ^ N)⁻¹ *
          hsNorm (weightedCommOp (gibbsState D) (entFilter D t V) Y)) *
        (∫ t : ℝ, ((1 + t ^ 2) ^ N)⁻¹ *
          hsNorm (weightedCommOp (gibbsState D) (entFilter D t C) Y)))
    {D V C : Op d q Λ} (hD : D.IsHermitian) (hV : V.IsHermitian) (hC : Cᴴ = -C)
    {y : Site d} (hy : y ∈ Λ) {aV aC : ℝ} (haV : 0 ≤ aV) (haC : 0 ≤ aC)
    (hVle : ∀ t : ℝ, quasilocalNorm p y (weightedCommOp (gibbsState D) (entFilter D t V)) ≤
      κ * (1 + |t|) ^ p₁ * aV)
    (hCle : ∀ t : ℝ, quasilocalNorm p y (weightedCommOp (gibbsState D) (entFilter D t C)) ≤
      κ * (1 + |t|) ^ p₁ * aC) :
    ∃ (P Q : ℝ → Op d q Λ) (w : ℝ → ℝ),
      (∀ α, 0 ≤ w α) ∧
      (∀ {m : ℕ}, 1 ≤ m → ∀ (c : Fin m) (Y : TensorOp m d q Λ),
        Y.IsHermitian → hsNorm Y = 1 →
        MeasureTheory.Integrable (fun α : ℝ => w α *
          ((hsNorm (embedCopySuperOp c (weightedCommOp (gibbsState D) (P α)) Y)) ^ 2 +
           (hsNorm (embedCopySuperOp c (weightedCommOp (gibbsState D) (Q α)) Y)) ^ 2)) ∧
        |pairEntDeriv c D V C Y| ≤
          (1 / 2 : ℝ) * ∫ α : ℝ, w α *
            ((hsNorm (embedCopySuperOp c (weightedCommOp (gibbsState D) (P α)) Y)) ^ 2 +
             (hsNorm (embedCopySuperOp c (weightedCommOp (gibbsState D) (Q α)) Y)) ^ 2)) ∧
      MeasureTheory.Integrable (fun α : ℝ => w α *
        ((quasilocalNorm p y (weightedCommOp (gibbsState D) (P α))) ^ 2 +
         (quasilocalNorm p y (weightedCommOp (gibbsState D) (Q α))) ^ 2)) ∧
      ∫ α : ℝ, w α *
        ((quasilocalNorm p y (weightedCommOp (gibbsState D) (P α))) ^ 2 +
         (quasilocalNorm p y (weightedCommOp (gibbsState D) (Q α))) ^ 2) ≤
        (2 * C_N * (∫ t, pairWeight N t) *
          (∫ t, pairWeight N t * ((1 + |t|) ^ p₁) ^ 2) * κ ^ 2) * aV * aC := by
  have hg_cont : ∀ {T : Op d q Λ} {m : ℕ} (c : Fin m) (Y : TensorOp m d q Λ), Continuous (fun t =>
      hsNorm (embedCopySuperOp c (weightedCommOp (gibbsState D) (entFilter D t T)) Y)) :=
    fun {T} {m} c Y => continuous_hsNorm.comp
      ((continuous_embedCopySuperOp_weightedCommOp c (gibbsState D) Y).comp
        (continuous_entFilter D T))
  have hgV : ∀ {m : ℕ} (c : Fin m) (Y : TensorOp m d q Λ), hsNorm Y = 1 → ∀ t,
      hsNorm (embedCopySuperOp c (weightedCommOp (gibbsState D) (entFilter D t V)) Y) ≤
        κ * aV * (1 + |t|) ^ p₁ := fun c Y hY1 t =>
    ((hsNorm_embedCopySuperOp_le_quasilocalNorm c hp hy _ hY1).trans (hVle t)).trans_eq (by ring)
  have hgC : ∀ {m : ℕ} (c : Fin m) (Y : TensorOp m d q Λ), hsNorm Y = 1 → ∀ t,
      hsNorm (embedCopySuperOp c (weightedCommOp (gibbsState D) (entFilter D t C)) Y) ≤
        κ * aC * (1 + |t|) ^ p₁ := fun c Y hY1 t =>
    ((hsNorm_embedCopySuperOp_le_quasilocalNorm c hp hy _ hY1).trans (hCle t)).trans_eq (by ring)
  rcases (mul_nonneg haV haC).eq_or_lt with hzero | hpos
  · -- one of the two strengths vanishes, so the entropy derivative vanishes
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => le_rfl, ?_, by simp, ?_⟩
    · intro m _ c Y hYh hY1
      refine ⟨by simp, ?_⟩
      have hle := abs_pairEntDeriv_le_of_pairBound hCN c hD hV hC hYh
      have hprod : (∫ t : ℝ, pairWeight N t *
            hsNorm (embedCopySuperOp c (weightedCommOp (gibbsState D) (entFilter D t V)) Y)) = 0 ∨
          (∫ t : ℝ, pairWeight N t *
            hsNorm (embedCopySuperOp c (weightedCommOp (gibbsState D) (entFilter D t C)) Y)) = 0 := by
        rcases mul_eq_zero.mp hzero.symm with h0 | h0
        · left
          have hall : ∀ t, hsNorm (embedCopySuperOp c
              (weightedCommOp (gibbsState D) (entFilter D t V)) Y) = 0 := fun t =>
            le_antisymm ((hgV c Y hY1 t).trans_eq (by rw [h0]; ring)) (hsNorm_nonneg_mat _)
          simp [hall]
        · right
          have hall : ∀ t, hsNorm (embedCopySuperOp c
              (weightedCommOp (gibbsState D) (entFilter D t C)) Y) = 0 := fun t =>
            le_antisymm ((hgC c Y hY1 t).trans_eq (by rw [h0]; ring)) (hsNorm_nonneg_mat _)
          simp [hall]
      have hle0 : |pairEntDeriv c D V C Y| ≤ 0 := by
        refine hle.trans_eq ?_
        rcases hprod with h0 | h0 <;> rw [h0] <;> ring
      simpa using hle0
    · rw [mul_assoc _ aV aC, ← hzero]
      simp
  · -- balance the two filters
    have hVpos : 0 < aV := pos_of_mul_pos_left hpos haC
    have hCpos : 0 < aC := pos_of_mul_pos_right hpos haV
    set χ : ℝ := Real.sqrt (aC / aV) with hχdef
    have hχ : 0 < χ := Real.sqrt_pos.mpr (div_pos hCpos hVpos)
    have hχsq : χ ^ 2 = aC / aV := Real.sq_sqrt (div_pos hCpos hVpos).le
    have hsqV : (χ * (κ * aV)) ^ 2 = κ ^ 2 * (aV * aC) := by
      rw [mul_pow, hχsq]; field_simp
    have hsqC : (χ⁻¹ * (κ * aC)) ^ 2 = κ ^ 2 * (aV * aC) := by
      rw [mul_pow, inv_pow, hχsq]; field_simp
    obtain ⟨hiρ, -, hiG⟩ := integrable_pairWeight_all hp₁ hN
      (g := fun t => (1 + |t|) ^ p₁) (continuous_growth hp₁) (fun t => by positivity)
      zero_le_one (fun t => by rw [one_mul])
    have hI₀ : 0 < ∫ t, pairWeight N t :=
      integral_pos_of_continuous (continuous_pairWeight N) hiρ (pairWeight_pos N)
    have hscale : ∀ {r : ℝ}, 0 < r → ∀ {m : ℕ} (c : Fin m) (T : Op d q Λ) (Y : TensorOp m d q Λ),
        hsNorm (embedCopySuperOp c (weightedCommOp (gibbsState D) ((r : ℂ) • T)) Y) =
          r * hsNorm (embedCopySuperOp c (weightedCommOp (gibbsState D) T) Y) := by
      intro r hr m c T Y
      rw [weightedCommOp_smul_arg, embedCopySuperOp_smul, LinearMap.smul_apply, hsNorm_smul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    have hqscale : ∀ {r : ℝ}, 0 < r → ∀ T : Op d q Λ,
        quasilocalNorm p y (weightedCommOp (gibbsState D) ((r : ℂ) • T)) ≤
          r * quasilocalNorm p y (weightedCommOp (gibbsState D) T) := by
      intro r hr T
      have h := quasilocalNorm_smul_le p hy (r : ℂ) (weightedCommOp (gibbsState D) T)
      rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, ← weightedCommOp_smul_arg] at h
    have hqcont : ∀ (r : ℂ) (T : Op d q Λ), Continuous (fun t =>
        quasilocalNorm p y (weightedCommOp (gibbsState D) (r • entFilter D t T))) := fun r T =>
      (continuous_quasilocalNorm_weightedCommOp p hy (gibbsState D)).1.comp
        ((continuous_entFilter D T).const_smul r)
    have hqV : ∀ t, quasilocalNorm p y
        (weightedCommOp (gibbsState D) ((χ : ℂ) • entFilter D t V)) ≤
        χ * (κ * aV) * (1 + |t|) ^ p₁ := fun t =>
      ((hqscale hχ _).trans (mul_le_mul_of_nonneg_left (hVle t) hχ.le)).trans_eq (by ring)
    have hqC : ∀ t, quasilocalNorm p y
        (weightedCommOp (gibbsState D) (((χ⁻¹ : ℝ) : ℂ) • entFilter D t C)) ≤
        χ⁻¹ * (κ * aC) * (1 + |t|) ^ p₁ := fun t =>
      ((hqscale (inv_pos.mpr hχ) _).trans
        (mul_le_mul_of_nonneg_left (hCle t) (inv_pos.mpr hχ).le)).trans_eq (by ring)
    have hiqV := (integrable_pairWeight_all hp₁ hN (hqcont _ V)
      (fun t => quasilocalNorm_nonneg _ _ _) (by positivity) hqV).2.2
    have hiqC := (integrable_pairWeight_all hp₁ hN (hqcont _ C)
      (fun t => quasilocalNorm_nonneg _ _ _) (by positivity) hqC).2.2
    have hiq : MeasureTheory.Integrable (fun t => C_N * (∫ s, pairWeight N s) * pairWeight N t *
        ((quasilocalNorm p y (weightedCommOp (gibbsState D) ((χ : ℂ) • entFilter D t V))) ^ 2 +
         (quasilocalNorm p y
          (weightedCommOp (gibbsState D) (((χ⁻¹ : ℝ) : ℂ) • entFilter D t C))) ^ 2)) := by
      refine ((hiqV.add hiqC).const_mul (C_N * ∫ s, pairWeight N s)).congr
        (Filter.Eventually.of_forall fun t => ?_)
      simp only [Pi.add_apply]; ring
    refine ⟨fun t => (χ : ℂ) • entFilter D t V, fun t => ((χ⁻¹ : ℝ) : ℂ) • entFilter D t C,
      fun t => C_N * (∫ s, pairWeight N s) * pairWeight N t,
      fun t => mul_nonneg (mul_nonneg hC_N.le hI₀.le) (pairWeight_pos N t).le, ?_, hiq, ?_⟩
    · intro m _ c Y hYh hY1
      simp only [hscale hχ, hscale (inv_pos.mpr hχ)]
      obtain ⟨-, hig, hig2⟩ := integrable_pairWeight_all hp₁ hN (hg_cont (T := V) c Y)
        (fun t => hsNorm_nonneg_mat _) (by positivity) (hgV c Y hY1)
      obtain ⟨-, hih, hih2⟩ := integrable_pairWeight_all hp₁ hN (hg_cont (T := C) c Y)
        (fun t => hsNorm_nonneg_mat _) (by positivity) (hgC c Y hY1)
      constructor
      · refine ((hig2.const_mul (C_N * (∫ s, pairWeight N s) * χ ^ 2)).add
          (hih2.const_mul (C_N * (∫ s, pairWeight N s) * χ⁻¹ ^ 2))).congr
          (Filter.Eventually.of_forall fun t => ?_)
        simp only [Pi.add_apply]; ring
      · have hle := abs_pairEntDeriv_le_of_pairBound hCN c hD hV hC hYh
        have hbal := mul_integral_weight_le (fun t => (pairWeight_pos N t).le) hiρ hI₀
          hig hig2 hih hih2 hχ
        rw [mul_assoc] at hle
        refine (hle.trans (mul_le_mul_of_nonneg_left hbal hC_N.le)).trans_eq ?_
        rw [mul_left_comm, ← MeasureTheory.integral_const_mul]
        congr 1
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        ring
    · have hmono := MeasureTheory.integral_mono hiq
        (hiG.const_mul (2 * C_N * (∫ s, pairWeight N s) * κ ^ 2 * (aV * aC))) (fun t => by
          have h1 := pow_le_pow_left₀ (quasilocalNorm_nonneg _ _ _) (hqV t) 2
          have h2 := pow_le_pow_left₀ (quasilocalNorm_nonneg _ _ _) (hqC t) 2
          rw [mul_pow, hsqV] at h1
          rw [mul_pow, hsqC] at h2
          have hw : 0 ≤ C_N * (∫ s, pairWeight N s) * pairWeight N t :=
            mul_nonneg (mul_nonneg hC_N.le hI₀.le) (pairWeight_pos N t).le
          exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hw).trans_eq (by ring))
      rw [MeasureTheory.integral_const_mul] at hmono
      exact hmono.trans_eq (by ring)

theorem cdl_lem_c3_single_pair_proved {d q r₀ : ℕ} {J : ℝ} (h29 : CDLPairBound)
    (h31 : CDLFilterLocality d q r₀ J) : ∀ (p : ℝ), 0 < p →
    ∃ C_c3 : ℝ, 0 < C_c3 ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)) (z : Site d), z ∈ Λ →
        ∀ (s₀ : ℝ), s₀ ∈ Set.Icc (0 : ℝ) 1 →
          let D₀ := partialInsertionHam I Λ z s₀
          let σ₀ := gibbsState D₀
          ∀ (y : Site d), y ∈ Λ →
            ∀ (V C : Op d q Λ), V.IsHermitian → Cᴴ = -C →
              ∃ (P Q : ℝ → Op d q Λ) (w : ℝ → ℝ),
                (∀ α, 0 ≤ w α) ∧
                (∀ {m : ℕ}, 1 ≤ m → ∀ (c : Fin m) (Y : TensorOp m d q Λ),
                  Y.IsHermitian → hsNorm Y = 1 →
                  MeasureTheory.Integrable (fun α : ℝ => w α *
                    ((hsNorm (embedCopySuperOp c (weightedCommOp σ₀ (P α)) Y)) ^ 2 +
                     (hsNorm (embedCopySuperOp c (weightedCommOp σ₀ (Q α)) Y)) ^ 2)) ∧
                  |pairEntDeriv c D₀ V C Y| ≤
                    (1 / 2 : ℝ) * ∫ α : ℝ, w α *
                      ((hsNorm (embedCopySuperOp c (weightedCommOp σ₀ (P α)) Y)) ^ 2 +
                       (hsNorm (embedCopySuperOp c (weightedCommOp σ₀ (Q α)) Y)) ^ 2)) ∧
                MeasureTheory.Integrable (fun α : ℝ => w α *
                  ((quasilocalNorm p y (weightedCommOp σ₀ (P α))) ^ 2 +
                   (quasilocalNorm p y (weightedCommOp σ₀ (Q α))) ^ 2)) ∧
                ∫ α : ℝ, w α *
                  ((quasilocalNorm p y (weightedCommOp σ₀ (P α))) ^ 2 +
                   (quasilocalNorm p y (weightedCommOp σ₀ (Q α))) ^ 2) ≤
                  C_c3 * quasilocalNorm (p + 3 * (d : ℝ) + 2) y (weightedCommOp σ₀ V) *
                    quasilocalNorm (p + 3 * (d : ℝ) + 2) y (weightedCommOp σ₀ C) := by
  intro p hp
  have hp₁ : 0 ≤ p + (d : ℝ) + 2 := by positivity
  have hN : (p + (d : ℝ) + 2) + 1 ≤ ((⌈p⌉₊ + d + 4 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.le_ceil p]
  have hN5 : 5 ≤ ⌈p⌉₊ + d + 4 := by
    have := Nat.ceil_pos.mpr hp; omega
  obtain ⟨C_N, hC_N, hCN⟩ := h29 _ hN5
  obtain ⟨κ, hκ, hloc⟩ := h31 p hp
  have hint := integrable_pairWeight_all hp₁ hN (g := fun t => (1 + |t|) ^ (p + (d : ℝ) + 2))
    (continuous_growth hp₁) (fun t => by positivity)
    zero_le_one (fun t => by rw [one_mul])
  have hI₀ : 0 < ∫ t, pairWeight (⌈p⌉₊ + d + 4) t :=
    integral_pos_of_continuous (continuous_pairWeight _) hint.1 (pairWeight_pos _)
  have hI₁ : 0 < ∫ t, pairWeight (⌈p⌉₊ + d + 4) t * ((1 + |t|) ^ (p + (d : ℝ) + 2)) ^ 2 :=
    integral_pos_of_continuous ((continuous_pairWeight _).mul ((continuous_growth hp₁).pow 2))
      hint.2.2 (fun t => mul_pos (pairWeight_pos _ t) (by positivity))
  refine ⟨2 * C_N * (∫ t, pairWeight (⌈p⌉₊ + d + 4) t) *
    (∫ t, pairWeight (⌈p⌉₊ + d + 4) t * ((1 + |t|) ^ (p + (d : ℝ) + 2)) ^ 2) * κ ^ 2,
    by positivity, ?_⟩
  intro I Λ z hz s₀ hs₀ D₀ σ₀ y hy V C hV hC
  have hD : D₀.IsHermitian := partialInsertionHam_isHermitian I Λ z s₀
  have hloc' : ∀ T : Op d q Λ, (T.IsHermitian ∨ Tᴴ = -T) → ∀ t : ℝ,
      quasilocalNorm p y (weightedCommOp (gibbsState D₀) (entFilter D₀ t T)) ≤
        κ * (1 + |t|) ^ (p + (d : ℝ) + 2) *
          quasilocalNorm (p + 3 * (d : ℝ) + 2) y (weightedCommOp (gibbsState D₀) T) := by
    intro T hT t
    have h := hloc (scaleIncidentInteraction I z s₀ hs₀) Λ y hy T hT t
    rw [inducedHam_scaleIncidentInteraction] at h
    exact h
  exact single_pair_core hC_N hκ hp.le hp₁ hN hCN hD hV hC hy
    (quasilocalNorm_nonneg _ _ _) (quasilocalNorm_nonneg _ _ _)
    (hloc' V (Or.inl hV)) (hloc' C (Or.inr hC))

end QuantumThermalization
