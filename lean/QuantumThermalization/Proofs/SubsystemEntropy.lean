-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Defs.SpinAlgebra
import all QuantumThermalization.Proofs.EntropyPath.TraceAlgebra
import all QuantumThermalization.Proofs.EntropyInequalities
import QuantumThermalization.Core.LocalLogMatrix
import QuantumThermalization.Core.QuantumEntropyCore
import QuantumThermalization.Proofs.MatrixTraceProps
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entropy change on a subsystem, and three facts on matrix order

1. The logarithm is monotone on positive definite matrices. This is Mathlib's `CFC.log_le_log`.
2. Two states with the same reduced state on `Λ \ S` have entropies that differ by at most
   `2 |S| q log 2`. Let `T` be the normalized partial trace over `S` and `c = 4 ^ (q |S|)`. For a
   positive definite state `ρ` the relative entropy of `ρ` to `T ρ` is the difference of their
   entropies, so it is nonnegative, and `ρ ≤ c T ρ` with the monotone logarithm bounds it by
   `log c`. The general case follows by mixing with the maximally mixed state.
3. `Tr exp` is monotone: the first-order remainder of the convex function `exp` is nonnegative, and
   the first-order term `Tr (exp A (B - A))` is a trace of a product of positive matrices.
4. If `‖A* A - 1‖ ≤ ε < 1/2`, the unitary polar factor of `A` is `ε`-close to `A`.
-/

public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### Monotonicity of the logarithm -/

/-- Löwner–Heinz operator monotonicity of `log` on positive definite matrices. -/
theorem lowner_log_mono_proved : ∀ {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ), A.PosDef → B.PosDef → A ≤ B →
      matLog A ≤ matLog B := by
  intro n _ _ A B hA _ hAB
  exact CFC.log_le_log hAB hA.isStrictlyPositive

/-! ### Monotonicity of the trace exponential -/

/-- Klein / Peierls–Bogoliubov eigenvalue monotonicity (`A ≤ B → Re Tr e^A ≤ Re Tr e^B`). -/
theorem klein_trace_exp_mono_proved : ∀ {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ), A.IsHermitian → B.IsHermitian → A ≤ B →
      Complex.re (matExp A).trace ≤ Complex.re (matExp B).trace := by
  intro n _ _ A B hA hB hAB
  rw [matExp_eq_cfc_exp hA, matExp_eq_cfc_exp hB]
  have hrem := trace_remainder_eq hA hB Real.exp Real.exp
  have hrem0 : 0 ≤ ∑ i, ∑ j, ‖overlap hA hB i j‖ ^ 2 *
      (Real.exp (hB.eigenvalues j) - Real.exp (hA.eigenvalues i) -
        Real.exp (hA.eigenvalues i) * (hB.eigenvalues j - hA.eigenvalues i)) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (sq_nonneg _) ?_
    have h1 := mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (hB.eigenvalues j - hA.eigenvalues i))
      (Real.exp_pos (hA.eigenvalues i)).le
    rw [← Real.exp_add, add_sub_cancel] at h1
    linarith
  have hlin : 0 ≤ Complex.re (cfc Real.exp A * (B - A)).trace :=
    trace_mul_posSemidef_nonneg (cfc_posSemidef_of_nonneg hA fun _ => (Real.exp_pos _).le)
      (Matrix.le_iff.mp hAB)
  linarith

/-! ### The polar factor of a nearly unitary matrix -/

section Polar

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Eigenvalues of a Hermitian matrix close to `1` are close to `1`. -/
private lemma abs_eigenvalues_sub_one_le {H : Matrix n n ℂ} (hH : H.IsHermitian) (i : n) :
    |hH.eigenvalues i - 1| ≤ opNorm (H - 1) := by
  set V : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ) with hV
  have h1 : (Vᴴ * (H - 1) * V) i i = ((hH.eigenvalues i - 1 : ℝ) : ℂ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV, conj_eigU_mul hH, Matrix.mul_assoc,
      conj_mul_eigU hH, Matrix.mul_one, Matrix.sub_apply, Matrix.diagonal_apply_eq,
      Matrix.one_apply_eq]
    push_cast
    rfl
  have h2 := norm_entry_le_opNorm (Vᴴ * (H - 1) * V) i i
  rw [h1, Complex.norm_real, Real.norm_eq_abs] at h2
  have hVn : opNorm V ≤ 1 := opNorm_eigenvectorUnitary_le hH
  have hVn' : opNorm Vᴴ ≤ 1 := by rwa [opNorm_conjTranspose]
  calc |hH.eigenvalues i - 1| ≤ opNorm (Vᴴ * (H - 1) * V) := h2
    _ ≤ opNorm (Vᴴ * (H - 1)) * opNorm V := opNorm_mul_le _ _
    _ ≤ opNorm (Vᴴ * (H - 1)) := mul_le_of_le_one_right (opNorm_nonneg _) hVn
    _ ≤ opNorm Vᴴ * opNorm (H - 1) := opNorm_mul_le _ _
    _ ≤ opNorm (H - 1) := mul_le_of_le_one_left (opNorm_nonneg _) hVn'

private lemma abs_sqrt_sub_one_le {t : ℝ} (ht : 0 ≤ t) : |Real.sqrt t - 1| ≤ |t - 1| := by
  have h0 := Real.sqrt_nonneg t
  have h1 : t - 1 = (Real.sqrt t - 1) * (Real.sqrt t + 1) := by
    have h2 := Real.mul_self_sqrt ht
    linarith
  rw [h1, abs_mul, abs_of_nonneg (by linarith : 0 ≤ Real.sqrt t + 1)]
  exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)

end Polar

/-- Matrix polar decomposition proximity for near-unitary operators (`‖A - U‖ ≤ ‖A*A - I‖`). -/
theorem polar_factor_near_unitary_proved : ∀ {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (ε : ℝ), 0 ≤ ε → ε < 1 / 2 → opNorm (Aᴴ * A - 1) ≤ ε →
      ∃ U : Matrix n n ℂ, IsUnitaryMat U ∧ opNorm (A - U) ≤ ε := by
  intro n _ _ A ε hε hε2 hA
  set H : Matrix n n ℂ := Aᴴ * A with hHdef
  have hH : H.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  have heig : ∀ i, |hH.eigenvalues i - 1| ≤ ε := fun i =>
    (abs_eigenvalues_sub_one_le hH i).trans hA
  have hpos : ∀ i, 0 < hH.eigenvalues i := fun i => by
    have h := (abs_le.mp (heig i)).1
    linarith
  set R : Matrix n n ℂ := cfc (fun t : ℝ => (Real.sqrt t)⁻¹) H with hR
  set S : Matrix n n ℂ := cfc Real.sqrt H with hS
  have hRh : Rᴴ = R := cfc_isHermitian_poly hH _
  have hRS : R * S = 1 := by
    rw [hR, hS, cfc_mul_cfc_poly hH, ← cfc_one_eq_poly hH]
    exact cfc_congr_eig_poly hH fun i => inv_mul_cancel₀ (Real.sqrt_pos.2 (hpos i)).ne'
  have hRHR : R * H * R = 1 := by
    have h1 : R * H = cfc (fun t : ℝ => (Real.sqrt t)⁻¹ * t) H := by
      rw [← cfc_mul_cfc_poly hH (fun t => (Real.sqrt t)⁻¹) (fun t => t), cfc_id_eq_poly hH]
    rw [h1, hR, cfc_mul_cfc_poly hH, ← cfc_one_eq_poly hH]
    refine cfc_congr_eig_poly hH fun i => ?_
    have h2 := Real.sqrt_pos.2 (hpos i)
    have h3 := Real.mul_self_sqrt (hpos i).le
    field_simp
    nlinarith
  have hU1 : (A * R)ᴴ * (A * R) = 1 := by
    rw [Matrix.conjTranspose_mul, hRh, ← hRHR, hHdef]
    simp only [Matrix.mul_assoc]
  have hU : IsUnitaryMat (A * R) := ⟨hU1, mul_eq_one_comm.mp hU1⟩
  refine ⟨A * R, hU, ?_⟩
  have hdiff : A - A * R = (A * R) * (S - 1) := by
    rw [Matrix.mul_sub, Matrix.mul_assoc, hRS, Matrix.mul_one, Matrix.mul_one]
  have hS1 : opNorm (S - 1) ≤ ε := by
    have h1 : S - 1 = cfc (fun t : ℝ => Real.sqrt t - 1) H := by
      have h2 := cfc_add_poly hH (fun t => Real.sqrt t - 1) (fun _ => 1)
      simp only [sub_add_cancel] at h2
      rw [cfc_one_eq_poly hH] at h2
      rw [hS, h2, add_sub_cancel_right]
    rw [h1]
    exact opNorm_cfc_le_poly hH _ hε fun i =>
      (abs_sqrt_sub_one_le (hpos i).le).trans (heig i)
  rw [hdiff]
  exact (opNorm_mul_le _ _).trans
    ((mul_le_of_le_one_left (opNorm_nonneg _) (opNorm_le_one_of_isUnitaryMat hU)).trans hS1)

/-! ### Entropy change on a subsystem -/

private lemma relEnt_nonneg {n : Type*} [Fintype n] [DecidableEq n] {ρ σ : Matrix n n ℂ}
    (hρ : IsState ρ) (hσ : σ.PosDef) (h1 : σ.trace = 1) : 0 ≤ relEnt ρ σ := by
  have h := quantum_pinsker_proved ρ σ hρ hσ h1
  have h2 := sq_nonneg (trNorm (ρ - σ))
  linarith

private lemma relEnt_eq_sub {n : Type*} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ) :
    relEnt ρ σ = Complex.re (ρ * matLog ρ).trace - Complex.re (ρ * matLog σ).trace := by
  unfold relEnt
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]

private lemma matLog_smul_posDef {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.PosDef) {c : ℝ} (hc : 0 < c) :
    matLog ((c : ℂ) • A) = ((Real.log c : ℝ) : ℂ) • (1 : Matrix n n ℂ) + matLog A := by
  have h := CFC.log_smul' A hc hA.isStrictlyPositive
  rw [Algebra.algebraMap_eq_smul_one] at h
  rw [Complex.coe_smul, Complex.coe_smul]
  exact h

section Twirl

variable {d q : ℕ} {Λ S : Finset (Site d)}

/-- A matrix that commutes with every Pauli word on `S` is a fixed point of the twirl. -/
private lemma twirlOp_eq_self_of_comm (hS : S ⊆ Λ) {A : Op d q Λ}
    (h : ∀ w : S → Fin (4 ^ q), Commute (pauliWordOp hS w) A) : twirlOp S A = A := by
  rw [← twirlOp_eq_avg_pauliWord hS A]
  have hterm : ∀ w : S → Fin (4 ^ q), pauliWordOp hS w * A * pauliWordOp hS w = A := fun w => by
    rw [(h w).eq, Matrix.mul_assoc, pauliWordOp_mul_self hS w, Matrix.mul_one]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, ← pow_mul]
  push_cast
  rw [inv_mul_cancel₀ (by positivity), one_smul]

private lemma twirlOp_matLog_twirlOp (hS : S ⊆ Λ) (ρ : Op d q Λ) :
    twirlOp S (matLog (twirlOp S ρ)) = matLog (twirlOp S ρ) :=
  twirlOp_eq_self_of_comm hS fun w =>
    (Commute.cfc_real (twirlOp_comm_pauliWord hS w ρ).symm Real.log).symm

private lemma twirlOp_posDef (hS : S ⊆ Λ) {ρ : Op d q Λ} (hρ : ρ.PosDef) :
    (twirlOp S ρ).PosDef := by
  have hc : (0 : ℝ) < ((4 : ℝ) ^ (q * S.card))⁻¹ := by positivity
  have h1 := (Matrix.le_iff.mp (twirlOp_order_le hS hρ.posSemidef)).smul
    (Complex.zero_le_real.mpr hc.le)
  have h2 := (hρ.smul (Complex.zero_lt_real.mpr hc)).add_posSemidef h1
  convert h2 using 1
  rw [smul_sub, add_sub_cancel, smul_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (by positivity), Complex.ofReal_one, one_smul]

private lemma trace_mul_matLog_twirlOp (hS : S ⊆ Λ) (ρ : Op d q Λ) :
    (ρ * matLog (twirlOp S ρ)).trace = (twirlOp S ρ * matLog (twirlOp S ρ)).trace := by
  conv_lhs => rw [← twirlOp_matLog_twirlOp hS ρ]
  exact (twirlOp_trace_mul_comm hS ρ _).symm

/-- The twirl over `S` changes the entropy of a positive definite state by at most
`2 |S| q log 2`, and never lowers it. -/
private lemma entropy_twirlOp (hS : S ⊆ Λ) {ρ : Op d q Λ} (hρ : ρ.PosDef) (h1 : ρ.trace = 1) :
    Complex.re (twirlOp S ρ * matLog (twirlOp S ρ)).trace ≤ Complex.re (ρ * matLog ρ).trace ∧
      Complex.re (ρ * matLog ρ).trace ≤
        Complex.re (twirlOp S ρ * matLog (twirlOp S ρ)).trace +
          2 * (S.card : ℝ) * (q : ℝ) * Real.log 2 := by
  have hτ := twirlOp_posDef hS hρ
  have hc : (0 : ℝ) < (4 : ℝ) ^ (q * S.card) := by positivity
  constructor
  · have h := relEnt_nonneg ⟨hρ.posSemidef, h1⟩ hτ ((twirlOp_trace hS ρ).trans h1)
    rw [relEnt_eq_sub, trace_mul_matLog_twirlOp hS] at h
    linarith
  · have hle := lowner_log_mono_proved _ _ hρ (hτ.smul (Complex.zero_lt_real.mpr hc))
      (twirlOp_order_le hS hρ.posSemidef)
    rw [matLog_smul_posDef hτ hc] at hle
    have h := trace_mul_posSemidef_nonneg hρ.posSemidef (Matrix.le_iff.mp hle)
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add, Matrix.mul_smul,
      Matrix.mul_one, Matrix.trace_smul, h1, trace_mul_matLog_twirlOp hS, smul_eq_mul, mul_one,
      Complex.sub_re, Complex.add_re, Complex.ofReal_re] at h
    have hlog : Real.log ((4 : ℝ) ^ (q * S.card)) = 2 * (S.card : ℝ) * (q : ℝ) * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, Real.log_pow]
      push_cast
      ring
    linarith

/-- Two positive definite states with the same twirl have nearly the same entropy. -/
private lemma abs_entropy_sub_le_of_posDef (hS : S ⊆ Λ) {ρ₁ ρ₂ : Op d q Λ} (h₁ : ρ₁.PosDef)
    (h₂ : ρ₂.PosDef) (ht₁ : ρ₁.trace = 1) (ht₂ : ρ₂.trace = 1)
    (h : twirlOp S ρ₁ = twirlOp S ρ₂) :
    |Complex.re (ρ₁ * matLog ρ₁).trace - Complex.re (ρ₂ * matLog ρ₂).trace| ≤
      2 * (S.card : ℝ) * (q : ℝ) * Real.log 2 := by
  obtain ⟨ha, hb⟩ := entropy_twirlOp hS h₁ ht₁
  obtain ⟨hc, hd⟩ := entropy_twirlOp hS h₂ ht₂
  rw [h] at ha hb
  rw [abs_le]
  constructor <;> linarith

end Twirl

section Mixing

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma spectrum_subset_Icc {ρ : Matrix n n ℂ} (hρ : IsState ρ) :
    spectrum ℝ ρ ⊆ Set.Icc (0 : ℝ) 1 := by
  rw [hρ.1.isHermitian.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  exact ⟨hρ.1.eigenvalues_nonneg i, eigenvalue_le_one hρ i⟩

/-- The entropy is continuous on the set of states. -/
private lemma tendsto_entropy {α : Type*} {l : Filter α} {a : α → Matrix n n ℂ}
    {ρ : Matrix n n ℂ} (hlim : Filter.Tendsto a l (nhds ρ)) (ha : ∀ᶠ x in l, IsState (a x))
    (hρ : IsState ρ) :
    Filter.Tendsto (fun x => Complex.re (a x * matLog (a x)).trace) l
      (nhds (Complex.re (ρ * matLog ρ).trace)) := by
  have hcfc : ∀ {σ : Matrix n n ℂ}, IsState σ →
      σ * matLog σ = cfc (fun u : ℝ => u * Real.log u) σ := fun {σ} hσ => by
    unfold matLog
    rw [← cfc_mul_cfc_poly hσ.1.isHermitian (fun u => u) Real.log,
      cfc_id_eq_poly hσ.1.isHermitian]
  have h1 : Filter.Tendsto (fun x => cfc (fun u : ℝ => u * Real.log u) (a x)) l
      (nhds (cfc (fun u : ℝ => u * Real.log u) ρ)) :=
    hlim.cfc isCompact_Icc _ (ha.mono fun _ hx => spectrum_subset_Icc hx)
      (ha.mono fun _ hx => hx.1.isHermitian) (spectrum_subset_Icc hρ) hρ.1.isHermitian
      Real.continuous_mul_log.continuousOn
  have hcont : Continuous fun M : Matrix n n ℂ => Complex.re M.trace :=
    Complex.continuous_re.comp (Continuous.matrix_trace continuous_id)
  rw [hcfc hρ]
  refine ((hcont.tendsto _).comp h1).congr' (ha.mono fun x hx => ?_)
  simp only [Function.comp_apply, hcfc hx]

/-- The mixture `(1 - δ) ρ + δ μ`. -/
private noncomputable def mix (ρ μ : Matrix n n ℂ) (δ : ℝ) : Matrix n n ℂ :=
  ((1 - δ : ℝ) : ℂ) • ρ + ((δ : ℝ) : ℂ) • μ

omit [Fintype n] [DecidableEq n] in
private lemma mix_posDef {ρ μ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hμ : μ.PosDef) {δ : ℝ}
    (h0 : 0 < δ) (h1 : δ ≤ 1) : (mix ρ μ δ).PosDef :=
  (hμ.smul (Complex.zero_lt_real.mpr h0)).posSemidef_add
    (hρ.smul (Complex.zero_le_real.mpr (sub_nonneg.2 h1)))

omit [DecidableEq n] in
private lemma mix_trace {ρ μ : Matrix n n ℂ} (hρ : ρ.trace = 1) (hμ : μ.trace = 1) (δ : ℝ) :
    (mix ρ μ δ).trace = 1 := by
  unfold mix
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hρ, hμ, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one, ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one]

omit [Fintype n] [DecidableEq n] in
private lemma tendsto_mix (ρ μ : Matrix n n ℂ) :
    Filter.Tendsto (mix ρ μ) (nhdsWithin 0 (Set.Ioi 0)) (nhds ρ) := by
  have hc : Continuous (mix ρ μ) := by unfold mix; fun_prop
  have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h0 : mix ρ μ 0 = ρ := by simp [mix]
  rwa [h0] at h

private lemma tendsto_entropy_mix {ρ μ : Matrix n n ℂ} (hρ : IsState ρ) (hμ : μ.PosDef)
    (hμ1 : μ.trace = 1) :
    Filter.Tendsto (fun δ => Complex.re (mix ρ μ δ * matLog (mix ρ μ δ)).trace)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Complex.re (ρ * matLog ρ).trace)) := by
  refine tendsto_entropy (tendsto_mix ρ μ) ?_ hρ
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ
  exact ⟨(mix_posDef hρ.1 hμ hδ.1 hδ.2).posSemidef, mix_trace hρ.2 hμ1 δ⟩

end Mixing

private lemma twirlOp_mix {d q : ℕ} {Λ : Finset (Site d)} (S : Finset (Site d))
    (ρ μ : Op d q Λ) (δ : ℝ) : twirlOp S (mix ρ μ δ) = mix (twirlOp S ρ) (twirlOp S μ) δ := by
  change twirlOpLin S (mix ρ μ δ) = mix (twirlOpLin S ρ) (twirlOpLin S μ) δ
  unfold mix
  rw [map_add, map_smul, map_smul]

/-- Araki–Lieb subsystem entropy bound: two states with identical reduced state on `Λ \ S`
have von Neumann entropies differing by at most `2 |S| q log 2`. -/
theorem araki_lieb_subsystem_proved {d q : ℕ} : ∀ (Λ S : Finset (Site d)) (_hS : S ⊆ Λ)
    (ρ₁ ρ₂ : Op d q Λ), IsState ρ₁ → IsState ρ₂ →
      partialTrace (X := Λ \ S) ρ₁ = partialTrace (X := Λ \ S) ρ₂ →
      |relEnt ρ₁ (gibbsState (0 : Op d q Λ)) - relEnt ρ₂ (gibbsState (0 : Op d q Λ))| ≤
        2 * (S.card : ℝ) * (q : ℝ) * Real.log 2 := by
  intro Λ S hS ρ₁ ρ₂ h₁ h₂ hpt
  rw [relEnt_gibbsState_zero h₁, relEnt_gibbsState_zero h₂, add_sub_add_right_eq_sub]
  have hT : twirlOp S ρ₁ = twirlOp S ρ₂ := by
    unfold twirlOp
    rw [hpt]
  obtain ⟨-, hμ, hμ1, -⟩ := gibbsState_posDef_and_log (Matrix.isHermitian_zero (n := Config d q Λ)
    (α := ℂ))
  refine le_of_tendsto ((tendsto_entropy_mix h₁ hμ hμ1).sub (tendsto_entropy_mix h₂ hμ hμ1)).abs ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ
  exact abs_entropy_sub_le_of_posDef hS (mix_posDef h₁.1 hμ hδ.1 hδ.2)
    (mix_posDef h₂.1 hμ hδ.1 hδ.2) (mix_trace h₁.2 hμ1 δ) (mix_trace h₂.2 hμ1 δ)
    (by rw [twirlOp_mix, twirlOp_mix, hT])

end QuantumThermalization
