-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Core.PairFilters
import QuantumThermalization.Core.LocalLogMatrix
import QuantumThermalization.Core.RankDoublingCore
import QuantumThermalization.Proofs.EntropyPath.Copies
import QuantumThermalization.Proofs.EntropyPath.LogDerivative
import QuantumThermalization.Proofs.EntropyPath.TraceAlgebra
import QuantumThermalization.Proofs.SpinAlgebraProps
import QuantumThermalization.Proofs.Theorem72
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.NoncommRing

/-!
# The derivative of the relative entropy along an insertion on one copy

Let `Y(s)` and the purified Gibbs state `Ω(s)` of `m` independent copies move by the same step, a
commutator plus integrated pair terms on copy `c`. Then the relative entropy of `Y(s)²` to the
Gibbs state has a derivative, and it is the integral of the entropy derivatives of the pairs. The
commutator part does not contribute.
-/

public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The relative entropy of a square -/

private lemma cfc_sq_eq_mul_self {Y : Matrix n n ℂ} (hY : Y.IsHermitian) :
    cfc (fun u : ℝ => u ^ 2) Y = Y * Y := by
  rw [cfc_pow_id (R := ℝ) Y 2 hY.isSelfAdjoint, pow_two]

private lemma cfc_mul_self_arg {Y : Matrix n n ℂ} (hY : Y.IsHermitian) (g : ℝ → ℝ) :
    cfc g (Y * Y) = cfc (fun u : ℝ => g (u ^ 2)) Y := by
  have hfin : (spectrum ℝ Y).Finite := Matrix.finite_real_spectrum
  rw [← cfc_sq_eq_mul_self hY]
  exact (cfc_comp g (fun u : ℝ => u ^ 2) Y hY.isSelfAdjoint
    ((hfin.image _).continuousOn _) (hfin.continuousOn _)).symm

private lemma mul_self_mul_matLog {Y : Matrix n n ℂ} (hY : Y.IsHermitian) :
    Y * Y * matLog (Y * Y) = cfc fEntScalar Y := by
  unfold matLog
  rw [cfc_mul_self_arg hY, ← cfc_sq_eq_mul_self hY, cfc_mul_cfc_poly hY]
  rfl

private lemma relEnt_mul_self {Y : Matrix n n ℂ} (hY : Y.IsHermitian) (σ : Matrix n n ℂ) :
    relEnt (Y * Y) σ =
      Complex.re (cfc fEntScalar Y).trace - Complex.re (Y * Y * matLog σ).trace := by
  unfold relEnt
  rw [Matrix.mul_sub, mul_self_mul_matLog hY, Matrix.trace_sub, Complex.sub_re]

/-- The real part of the trace as a continuous real linear functional. -/
private noncomputable def reTr : Matrix n n ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => Complex.re A.trace
      map_add' := fun A B => by simp [Matrix.trace_add]
      map_smul' := fun r A => by simp [Matrix.trace_smul] }

omit [DecidableEq n] in
private lemma reTr_apply(A : Matrix n n ℂ) : reTr A = Complex.re A.trace := rfl

private lemma hasDerivWithinAt_relEnt_mul_self {S : Set ℝ} {s₀ : ℝ} (hs₀ : s₀ ∈ S)
    {Y σ : ℝ → Matrix n n ℂ} {Y' L' : Matrix n n ℂ} (hH : ∀ s ∈ S, (Y s).IsHermitian)
    (hY : HasDerivWithinAt Y Y' S s₀)
    (hL : HasDerivWithinAt (fun s => matLog (σ s)) L' S s₀) :
    HasDerivWithinAt (fun s => relEnt (Y s * Y s) (σ s))
      (Complex.re (cfc fEntDeriv (Y s₀) * Y').trace -
        Complex.re ((Y' * Y s₀ + Y s₀ * Y') * matLog (σ s₀)).trace -
        Complex.re (Y s₀ * Y s₀ * L').trace) S s₀ := by
  have h1 := hasDerivWithinAt_re_trace_cfc (f := fEntScalar) (f' := fEntDeriv)
    hasDerivAt_entropyDensity hs₀ hH hY
  have h2 := reTr.hasFDerivAt.comp_hasDerivWithinAt s₀ ((hY.mul hY).mul hL)
  have h3 := h1.sub h2
  have hval : Complex.re (cfc fEntDeriv (Y s₀) * Y').trace -
      reTr ((Y' * Y s₀ + Y s₀ * Y') * matLog (σ s₀) + Y s₀ * Y s₀ * L') =
      Complex.re (cfc fEntDeriv (Y s₀) * Y').trace -
        Complex.re ((Y' * Y s₀ + Y s₀ * Y') * matLog (σ s₀)).trace -
        Complex.re (Y s₀ * Y s₀ * L').trace := by
    rw [reTr_apply, Matrix.trace_add, Complex.add_re, sub_sub]
  have h4 := h3.congr_deriv hval
  exact h4.congr (fun s hs => relEnt_mul_self (hH s hs) (σ s)) (relEnt_mul_self (hH s₀ hs₀) (σ s₀))

/-! ### Linear functionals of a pair step -/

private lemma clm_pairStep {d : ℕ} (φ : Matrix n n ℂ →L[ℝ] ℝ) {Λ : Finset (Site d)} {K : ℕ}
    (W : Matrix n n ℂ) {V C : Site d → Fin K → ℝ → Matrix n n ℂ} {X : Matrix n n ℂ}
    (hint : ∀ y ∈ Λ, ∀ j, MeasureTheory.Integrable
      (fun ω : ℝ => V y j ω * X * C y j ω - C y j ω * X * V y j ω)) :
    φ (pairStep Λ K W V C X) = φ (commOp W X) +
      ∑ y ∈ Λ, ∑ j : Fin K, ∫ ω : ℝ, φ (V y j ω * X * C y j ω - C y j ω * X * V y j ω) := by
  unfold pairStep
  rw [map_add, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => (φ.integral_comp_comm (hint y hy j)).symm

/-- Two functionals of two pair steps with the same index sets, taken together. -/
private lemma clm_pairStep_add {d : ℕ} {n' : Type*} [Fintype n'] [DecidableEq n']
    (φ : Matrix n n ℂ →L[ℝ] ℝ) (φ' : Matrix n' n' ℂ →L[ℝ] ℝ) {Λ : Finset (Site d)} {K : ℕ}
    (W : Matrix n n ℂ) {V C : Site d → Fin K → ℝ → Matrix n n ℂ} {X : Matrix n n ℂ}
    (W' : Matrix n' n' ℂ) {V' C' : Site d → Fin K → ℝ → Matrix n' n' ℂ} {X' : Matrix n' n' ℂ}
    (hint : ∀ y ∈ Λ, ∀ j, MeasureTheory.Integrable
      (fun ω : ℝ => V y j ω * X * C y j ω - C y j ω * X * V y j ω))
    (hint' : ∀ y ∈ Λ, ∀ j, MeasureTheory.Integrable
      (fun ω : ℝ => V' y j ω * X' * C' y j ω - C' y j ω * X' * V' y j ω)) :
    φ (pairStep Λ K W V C X) + φ' (pairStep Λ K W' V' C' X') =
      (φ (commOp W X) + φ' (commOp W' X')) +
      ∑ y ∈ Λ, ∑ j : Fin K, ∫ ω : ℝ,
        (φ (V y j ω * X * C y j ω - C y j ω * X * V y j ω) +
          φ' (V' y j ω * X' * C' y j ω - C' y j ω * X' * V' y j ω)) := by
  rw [clm_pairStep φ W hint, clm_pairStep φ' W' hint', add_add_add_comm]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (MeasureTheory.integral_add (φ.integrable_comp (hint y hy j))
    (φ'.integrable_comp (hint' y hy j))).symm

/-! ### Small facts on functional calculus and the purification -/

private lemma cfc_mul_comm_self {Y : Matrix n n ℂ} (hY : Y.IsHermitian) (f : ℝ → ℝ) :
    cfc f Y * Y = Y * cfc f Y := by
  have h := cfc_commute_cfc f (fun u : ℝ => u) Y
  rwa [cfc_id' ℝ Y hY.isSelfAdjoint] at h

omit [DecidableEq n] in
private lemma re_hsInner_comm_of_isHermitian{G : Matrix n n ℂ} (hG : G.IsHermitian)
    (X : Matrix n n ℂ) : Complex.re (hsInner X G) = Complex.re (G * X).trace := by
  unfold hsInner
  have h : (Xᴴ * G).trace = star (G * X).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hG.eq]
  rw [h]
  exact Complex.conj_re _

private lemma gibbsPurif_mul_self' [Nonempty n] {D : Matrix n n ℂ} (hD : D.IsHermitian) :
    gibbsPurif D * gibbsPurif D = gibbsState D := by
  have hσ := (gibbsState_posDef_and_log hD).2.1
  unfold gibbsPurif
  rw [cfc_mul_cfc_poly hσ.isHermitian]
  conv_rhs => rw [← cfc_id' ℝ (gibbsState D) hσ.isHermitian.isSelfAdjoint]
  rw [cfc_eq_spectral_poly hσ.isHermitian, cfc_eq_spectral_poly hσ.isHermitian]
  congr 3
  funext i
  rw [Real.mul_self_sqrt (hσ.eigenvalues_pos i).le]

/-! ### The two functionals of the entropy derivative -/

/-- The part of the entropy derivative that is linear in the derivative of the amplitude. -/
private noncomputable def ampFun (Y₀ G L : Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X =>
        Complex.re (G * X).trace - Complex.re ((X * Y₀ + Y₀ * X) * L).trace
      map_add' := fun X X' => by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
        ring
      map_smul' := fun r X => by
        simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, Matrix.trace_smul,
          Complex.smul_re, smul_eq_mul, RingHom.id_apply]
        ring }

omit [DecidableEq n] in
private lemma ampFun_apply(Y₀ G L X : Matrix n n ℂ) :
    ampFun Y₀ G L X =
      Complex.re (G * X).trace - Complex.re ((X * Y₀ + Y₀ * X) * L).trace := rfl

section Copies

variable {m d q : ℕ} {Λ : Finset (Site d)}

/-- The part of the entropy derivative that is linear in the derivative of the purified Gibbs
state of copy `c`. -/
private noncomputable def refFun (c : Fin m) {σ : Op d q Λ} (hσ : σ.IsHermitian) (Ω : Op d q Λ)
    (Q : TensorOp m d q Λ) : Op d q Λ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun R =>
        -Complex.re (Q * embedCopy c (logFrechetDeriv σ (R * Ω + Ω * R))).trace
      map_add' := fun R R' => by
        have h : (R + R') * Ω + Ω * (R + R') = (R * Ω + Ω * R) + (R' * Ω + Ω * R') := by
          noncomm_ring
        rw [h, logFrechetDeriv_add hσ, embedCopy_add, Matrix.mul_add, Matrix.trace_add,
          Complex.add_re, neg_add]
      map_smul' := fun r R => by
        have h : (r • R) * Ω + Ω * (r • R) = (r : ℂ) • (R * Ω + Ω * R) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
          ext i j
          simp [mul_add]
        rw [h, logFrechetDeriv_smul hσ, embedCopy_smul, Matrix.mul_smul, Matrix.trace_smul]
        simp }

private lemma refFun_apply (c : Fin m) {σ : Op d q Λ} (hσ : σ.IsHermitian) (Ω : Op d q Λ)
    (Q : TensorOp m d q Λ) (R : Op d q Λ) :
    refFun c hσ Ω Q R =
      -Complex.re (Q * embedCopy c (logFrechetDeriv σ (R * Ω + Ω * R))).trace := rfl

/-- The commutator part of the step does not change the entropy. -/
private lemma commutator_part_eq_zero (c : Fin m) {σ Ω : Op d q Λ} (hσ : σ.PosDef)
    (hΩ : Ω * Ω = σ) (W : Op d q Λ) {Y₀ G B L : TensorOp m d q Λ} (hG : G * Y₀ = Y₀ * G)
    (hL : L = embedCopy c (matLog σ) + B)
    (hB : ∀ A : Op d q Λ, B * embedCopy c A = embedCopy c A * B) :
    ampFun Y₀ G L (commOp (embedCopy c W) Y₀) +
      refFun c hσ.isHermitian Ω (Y₀ * Y₀) (commOp W Ω) = 0 := by
  have hamp : commOp (embedCopy c W) Y₀ = embedCopy c W * Y₀ - Y₀ * embedCopy c W := rfl
  have hsq : commOp W Ω * Ω + Ω * commOp W Ω = W * σ - σ * W := by
    change (W * Ω - Ω * W) * Ω + Ω * (W * Ω - Ω * W) = _
    rw [← hΩ]
    noncomm_ring
  have hlog : embedCopy c (logFrechetDeriv σ (W * σ - σ * W)) =
      embedCopy c W * L - L * embedCopy c W := by
    rw [logFrechetDeriv_comm hσ, embedCopy_sub, embedCopy_mul, embedCopy_mul, hL, mul_add,
      add_mul, hB]
    abel
  rw [ampFun_apply, refFun_apply, hsq, hlog, hamp, trace_comm_commuting hG]
  have h := congrArg Complex.re (trace_comm_leibniz (embedCopy c W) Y₀ L)
  rw [Complex.add_re, Complex.zero_re] at h
  rw [Complex.zero_re]
  linarith

/-- The contribution of one pair is the entropy derivative of that pair. -/
private lemma pair_part_eq_pairEntDeriv (c : Fin m) {D : Op d q Λ}
    (hσ : (gibbsState D).IsHermitian) (V C : Op d q Λ) {Y₀ B L : TensorOp m d q Λ}
    (hY₀ : Y₀.IsHermitian) (hL : L = embedCopy c (matLog (gibbsState D)) + B)
    (hB : ∀ A : Op d q Λ, B * embedCopy c A = embedCopy c A * B) :
    ampFun Y₀ (cfc fEntDeriv Y₀) L
        (embedCopy c V * Y₀ * embedCopy c C - embedCopy c C * Y₀ * embedCopy c V) +
      refFun c hσ (gibbsPurif D) (Y₀ * Y₀) (V * gibbsPurif D * C - C * gibbsPurif D * V) =
      pairEntDeriv c D V C Y₀ := by
  rw [ampFun_apply, refFun_apply, hL, Matrix.mul_add, Matrix.trace_add,
    trace_pair_commuting (hB V) (hB C), add_zero, ← sub_eq_add_neg,
    ← re_hsInner_comm_of_isHermitian (cfc_isHermitian_poly hY₀ fEntDeriv)]
  rfl

/-! ### The path of the reference state -/

private lemma op_nonempty_config : Nonempty (Config d q Λ) :=
  ⟨fun _ => ⟨0, by positivity⟩⟩

/-- The logarithm of the Gibbs state of the copies: a moving term on copy `c` plus a fixed term. -/
private lemma matLog_gibbsState_oneMoving (c : Fin m) {Do : Fin m → Op d q Λ}
    (hDo : ∀ c', (Do c').IsHermitian) {D₁ : Op d q Λ} (hD₁ : D₁.IsHermitian) :
    matLog (gibbsState (∑ c', embedCopy c' (if c' = c then D₁ else Do c'))) =
      embedCopy c (matLog (gibbsState D₁)) +
        ∑ c' ∈ Finset.univ.erase c, embedCopy c' (matLog (gibbsState (Do c'))) := by
  have hherm : ∀ c', (if c' = c then D₁ else Do c').IsHermitian := by
    intro c'
    split_ifs
    · exact hD₁
    · exact hDo c'
  rw [matLog_gibbsState_sum_embedCopy hherm, ← Finset.add_sum_erase _ _ (Finset.mem_univ c),
    ite_eq_left rfl]
  congr 1
  exact Finset.sum_congr rfl fun c' hc' => by rw [ite_eq_right (Finset.ne_of_mem_erase hc')]

private lemma sum_erase_comm_embedCopy (c : Fin m) (F : Fin m → Op d q Λ) (A : Op d q Λ) :
    (∑ c' ∈ Finset.univ.erase c, embedCopy c' (F c')) * embedCopy c A =
      embedCopy c A * ∑ c' ∈ Finset.univ.erase c, embedCopy c' (F c') := by
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c' hc' =>
    embedCopy_comm_of_ne (Finset.ne_of_mem_erase hc') (F c') A

/-- `embedCopy c` as a continuous real linear map. -/
private noncomputable def embedCopyCLM (c : Fin m) : Op d q Λ →L[ℝ] TensorOp m d q Λ :=
  (LinearMap.toContinuousLinearMap
    ({ toFun := embedCopy c
       map_add' := embedCopy_add c
       map_smul' := embedCopy_smul c } : Op d q Λ →ₗ[ℂ] TensorOp m d q Λ)).restrictScalars ℝ

private lemma embedCopyCLM_apply (c : Fin m) (A : Op d q Λ) :
    embedCopyCLM c A = embedCopy c A := rfl

/-- The derivative of the logarithm of the Gibbs state, from the derivative of the purification. -/
private lemma hasDerivWithinAt_matLog_of_purif {D₀ V : Op d q Λ} (hD₀ : D₀.IsHermitian)
    (hV : V.IsHermitian) {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1) {R : Op d q Λ}
    (h : HasDerivWithinAt (fun s : ℝ => gibbsPurif (D₀ + (s : ℂ) • V)) R (Set.Icc 0 1) s₀) :
    HasDerivWithinAt (fun s : ℝ => matLog (gibbsState (D₀ + (s : ℂ) • V)))
      (logFrechetDeriv (gibbsState (D₀ + (s₀ : ℂ) • V))
        (R * gibbsPurif (D₀ + (s₀ : ℂ) • V) + gibbsPurif (D₀ + (s₀ : ℂ) • V) * R))
      (Set.Icc 0 1) s₀ := by
  have : Nonempty (Config d q Λ) := op_nonempty_config
  have hherm : ∀ s : ℝ, (D₀ + (s : ℂ) • V).IsHermitian := by
    intro s
    refine hD₀.add ?_
    change ((s : ℂ) • V)ᴴ = (s : ℂ) • V
    rw [Matrix.conjTranspose_smul, hV.eq]
    congr 1
    exact Complex.conj_ofReal s
  refine hasDerivWithinAt_matLog_gibbsState hD₀ hV hs₀ ?_
  have hsq := h.mul h
  exact hsq.congr (fun s _ => (gibbsPurif_mul_self' (hherm s)).symm)
    (gibbsPurif_mul_self' (hherm s₀)).symm

end Copies

/-! ### The entropy derivative along the insertion -/

theorem cdl_lem_c3_path_deriv_proved {d q r₀ : ℕ} {J : ℝ} :
    ∀ {m : ℕ} (_hm : 1 ≤ m) (c : Fin m)
    (I : Interaction d q r₀ J) (Λ : Finset (Site d)) (z : Site d) (_hz : z ∈ Λ)
    (s₀ : ℝ) (_hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1)
    (D_other : Fin m → Op d q Λ) (_hD_other : ∀ c', (D_other c').IsHermitian)
    (Y : ℝ → TensorOp m d q Λ) (W' : Op d q Λ) (K : ℕ)
    (V C : Site d → Fin K → ℝ → Op d q Λ),
    let D (s : ℝ) : Op d q Λ := partialInsertionHam I Λ z s
    let Dm (s : ℝ) : TensorOp m d q Λ :=
      ∑ c' : Fin m, embedCopy c' (if c' = c then D s else D_other c')
    (∀ s ∈ Set.Icc (0 : ℝ) 1, (Y s).IsHermitian ∧ hsNorm (Y s) = 1) →
    W'ᴴ = -W' →
    (∀ y ∈ Λ, ∀ j ω, (V y j ω).IsHermitian ∧ (C y j ω)ᴴ = -(C y j ω)) →
    (∀ y ∈ Λ, ∀ j, MeasureTheory.Integrable (fun ω : ℝ => opNorm (V y j ω) * opNorm (C y j ω))) →
    (∀ y ∈ Λ, ∀ j, ∀ Z : TensorOp m d q Λ, MeasureTheory.Integrable (fun ω : ℝ =>
      embedCopy c (V y j ω) * Z * embedCopy c (C y j ω) -
      embedCopy c (C y j ω) * Z * embedCopy c (V y j ω))) →
    (∀ y ∈ Λ, ∀ j, MeasureTheory.Integrable
      (fun ω : ℝ => pairEntDeriv c (D s₀) (V y j ω) (C y j ω) (Y s₀))) →
    let Gstep (Z : TensorOp m d q Λ) : TensorOp m d q Λ :=
      commOp (embedCopy c W') Z +
      ∑ y ∈ Λ, ∑ j : Fin K, ∫ ω : ℝ,
        (embedCopy c (V y j ω) * Z * embedCopy c (C y j ω) -
         embedCopy c (C y j ω) * Z * embedCopy c (V y j ω))
    HasDerivWithinAt Y (Gstep (Y s₀)) (Set.Icc (0 : ℝ) 1) s₀ →
    HasDerivWithinAt (fun s => gibbsPurif (Dm s)) (Gstep (gibbsPurif (Dm s₀))) (Set.Icc (0 : ℝ) 1) s₀ →
    HasDerivWithinAt (fun s => relEnt (Y s * Y s) (gibbsState (Dm s)))
      (∑ y ∈ Λ, ∑ j : Fin K, ∫ ω : ℝ, pairEntDeriv c (D s₀) (V y j ω) (C y j ω) (Y s₀))
      (Set.Icc (0 : ℝ) 1) s₀ := by
  intro m _hm c I Λ z _hz s₀ hs₀ Do hDo Y W' K V C D Dm hY _hW' _hVC _hint_norm hint _hint_pair
    Gstep hY_deriv hΩ_deriv
  have : Nonempty (Config d q Λ) := op_nonempty_config
  -- the path on one copy
  have hD : ∀ s, (D s).IsHermitian := fun s => partialInsertionHam_isHermitian I Λ z s
  obtain ⟨hint_one, hΩ_one⟩ := oneCopy_of_copies c hD hDo K W' V C hint hΩ_deriv
  have hlin : ∀ s : ℝ, D s =
      (inducedHam I Λ - incidentTerms I Λ z) + (s : ℂ) • incidentTerms I Λ z := by
    intro s
    change inducedHam I Λ - ((1 - s : ℝ) : ℂ) • incidentTerms I Λ z = _
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    abel
  have hσ : (gibbsState (D s₀)).PosDef := (gibbsState_posDef_and_log (hD s₀)).2.1
  -- the logarithm of the Gibbs state on one copy and on all copies
  have hlog_one : HasDerivWithinAt (fun s => matLog (gibbsState (D s)))
      (logFrechetDeriv (gibbsState (D s₀))
        (pairStep Λ K W' V C (gibbsPurif (D s₀)) * gibbsPurif (D s₀) +
          gibbsPurif (D s₀) * pairStep Λ K W' V C (gibbsPurif (D s₀))))
      (Set.Icc 0 1) s₀ := by
    simp only [hlin] at hΩ_one ⊢
    exact hasDerivWithinAt_matLog_of_purif
      ((inducedHam_isHermitian I Λ).sub (incidentTerms_isHermitian I Λ z))
      (incidentTerms_isHermitian I Λ z) hs₀ hΩ_one
  let B : TensorOp m d q Λ :=
    ∑ c' ∈ Finset.univ.erase c, embedCopy c' (matLog (gibbsState (Do c')))
  have hlog_all : ∀ s, matLog (gibbsState (Dm s)) = embedCopy c (matLog (gibbsState (D s))) + B :=
    fun s => matLog_gibbsState_oneMoving c hDo (hD s)
  have hB : ∀ A : Op d q Λ, B * embedCopy c A = embedCopy c A * B :=
    fun A => sum_erase_comm_embedCopy c (fun c' => matLog (gibbsState (Do c'))) A
  have hlog_deriv := (((embedCopyCLM (m := m) c).hasFDerivAt.comp_hasDerivWithinAt s₀
    hlog_one).add_const B).congr (fun s _ => hlog_all s) (hlog_all s₀)
  -- the entropy
  have hent := hasDerivWithinAt_relEnt_mul_self (σ := fun s => gibbsState (Dm s)) hs₀
    (fun s hs => (hY s hs).1) hY_deriv hlog_deriv
  refine hent.congr_deriv ?_
  have hY₀ := (hY s₀ hs₀).1
  have hsum := clm_pairStep_add (K := K)
    (ampFun (Y s₀) (cfc fEntDeriv (Y s₀)) (matLog (gibbsState (Dm s₀))))
    (refFun c hσ.isHermitian (gibbsPurif (D s₀)) (Y s₀ * Y s₀))
    (embedCopy c W') W' (fun y hy j => hint y hy j (Y s₀)) hint_one
  rw [commutator_part_eq_zero c hσ (gibbsPurif_mul_self' (hD s₀)) W'
    (cfc_mul_comm_self hY₀ fEntDeriv) (hlog_all s₀) hB, zero_add] at hsum
  simp only [pair_part_eq_pairEntDeriv c hσ.isHermitian _ _ hY₀ (hlog_all s₀) hB] at hsum
  rw [← hsum, ampFun_apply, refFun_apply, ← sub_eq_add_neg]
  rfl

end QuantumThermalization
