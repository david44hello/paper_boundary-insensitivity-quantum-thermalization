-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.MeanInequalities
public import QuantumThermalization.Core.LocalLogFilter
public import QuantumThermalization.Core.RankDoublingCore
public import QuantumThermalization.Core.FactPackages

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Lemma 2.1 (Local logarithm test)

Completes `proof_lem_2_1_local_logarithm_test` against the locked Gate 1 signature,
building on `Core/LocalLogFilter` and `Core/LocalLogMatrix`:
1. Filtered letters `X_u`, Pauli-word factorization, and filtered-word telescoping
   `(eq:staticword)–(eq:staticjump)`.
2. Regularized state `ρ` order bounds and `ad_{log ρ}^j` tail bounds `(eq:statictails)`.
3. Explicit `C^2` smoothing kernel `ψ(t) = (35/32)(1 - t²)^3` on `[-1, 1]`, strip
   function `F_X(w) = ρ^w α_w(X) ρ^{1 - w}`, Schatten interpolation `‖ρ^w A ρ^{1-w}‖₁ ≤ ‖A‖`,
   `ULift`-polymorphic `QI.complex_strip_csc2_integral`, and Taylor shift to `[T, U] ρ`.
4. Final assembly via `local_log_exterior_penalty` and `local_log_scale_optimization`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

namespace QuantumThermalization

/-! ### Section 1: Bochner `trNorm` integral bound and filtered Pauli words `(eq:staticword)–(eq:staticjump)` -/

section FilteredWordTelescoping

private lemma continuous_trNorm_21 {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (fun M : Matrix n n ℂ => trNorm M) := by
  rw [continuous_iff_continuousAt]
  intro M
  rw [Metric.continuousAt_iff]
  intro ε hε
  let Cdim : ℝ := (Fintype.card n : ℝ) + 1
  have hCdim : 0 < Cdim := by positivity
  refine ⟨ε / Cdim, div_pos hε hCdim, fun N hMN => ?_⟩
  rw [Real.dist_eq]
  have hdiff_le : ∀ A B : Matrix n n ℂ, trNorm A - trNorm B ≤ trNorm (A - B) := fun A B => by
    have h := trNorm_add_le (A - B) B; rw [sub_add_cancel] at h; linarith only [h]
  have htr_op : ∀ X : Matrix n n ℂ, trNorm X ≤ (Fintype.card n : ℝ) * opNorm X := by
    intro X
    have h1 : trNorm (X * 1) ≤ hsNorm X * hsNorm (1 : Matrix n n ℂ) := trNorm_mul_le_hsNorm_mul_hsNorm X 1
    rw [Matrix.mul_one] at h1
    have hhs1 : hsNorm (1 : Matrix n n ℂ) = Real.sqrt (Fintype.card n : ℝ) := by
      have hsq : (hsNorm (1 : Matrix n n ℂ)) ^ 2 = (Fintype.card n : ℝ) := by
        rw [hsNorm_sq_eq_sum_21]
        have hrow : ∀ a : n, ∑ b : n, ‖(1 : Matrix n n ℂ) a b‖ ^ 2 = 1 := by
          intro a; rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hba; simp [Ne.symm hba]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp [hrow]
      have := congr_arg Real.sqrt hsq
      rwa [Real.sqrt_sq (hsNorm_nonneg_21 _)] at this
    have hhsX : hsNorm X ≤ opNorm X * hsNorm (1 : Matrix n n ℂ) := by
      simpa [Matrix.mul_one] using hsNorm_mul_le_opNorm_mul_hsNorm_21 X 1
    have hmul := h1.trans (mul_le_mul_of_nonneg_right hhsX (hsNorm_nonneg_21 _))
    rw [hhs1, mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _), mul_comm] at hmul
    exact hmul
  have habs : |trNorm N - trNorm M| ≤ (Fintype.card n : ℝ) * dist N M := by
    rw [abs_le]
    have hnm : trNorm (N - M) ≤ (Fintype.card n : ℝ) * dist N M := by
      rw [dist_eq_norm]; exact htr_op (N - M)
    have hmn : trNorm (M - N) ≤ (Fintype.card n : ℝ) * dist N M := by
      rw [dist_comm, dist_eq_norm]; exact htr_op (M - N)
    exact ⟨by linarith only [hdiff_le M N, hmn], by linarith only [hdiff_le N M, hnm]⟩
  calc |trNorm N - trNorm M| ≤ (Fintype.card n : ℝ) * dist N M := habs
    _ < Cdim * (ε / Cdim) := by
        have h1 : (Fintype.card n : ℝ) * dist N M ≤ Cdim * dist N M :=
          mul_le_mul_of_nonneg_right (by dsimp only [Cdim]; linarith) dist_nonneg
        exact lt_of_le_of_lt h1 (mul_lt_mul_of_pos_left hMN hCdim)
    _ = ε := mul_div_cancel₀ ε hCdim.ne'

lemma trNorm_setIntegral_le {n : Type*} [Fintype n] [DecidableEq n]
    {s : Set ℝ} (hs : MeasurableSet s) {f : ℝ → Matrix n n ℂ}
    (hf : IntegrableOn f s) (hfn : IntegrableOn (fun t => trNorm (f t)) s) :
    trNorm (∫ t in s, f t) ≤ ∫ t in s, trNorm (f t) := by
  obtain ⟨V, hV_norm, htr⟩ := exists_polar_contraction_21 (∫ t in s, f t)
  rw [htr]
  let φ : Matrix n n ℂ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => Complex.re (V * M).trace
        map_add' := fun A B => by rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
        map_smul' := fun r A => by
          simp only [RingHom.id_apply]
          rw [show r • A = ((r : ℂ)) • A from rfl, Matrix.mul_smul, Matrix.trace_smul,
            smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring }
  have hcomm := φ.integral_comp_comm hf
  change φ (∫ t in s, f t) ≤ _
  rw [← hcomm]
  refine MeasureTheory.setIntegral_mono_on (φ.integrable_comp hf) hfn hs fun t _ => ?_
  dsimp only [φ, Function.comp_def, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  exact (trace_re_mul_le_opNorm_mul_trNorm V (f t)).trans
    ((mul_le_mul_of_nonneg_right hV_norm (trNorm_nonneg _)).trans (one_mul _).le)

/-- Absolute normalization constant `a₀ = (c_ckg * 2 √π)⁻¹` such that `a₀ ∫ J_u(z) dz = u`. -/
noncomputable def ckgLetterNorm : ℝ :=
  (ckgFilterConst * 2 * Real.sqrt Real.pi)⁻¹

lemma ckgLetterNorm_pos : 0 < ckgLetterNorm := by
  unfold ckgLetterNorm ckgFilterConst; positivity

/-- Truncated Gaussian-filtered letter `X_u = a₀ ∫_{-L}^L J_u(z) dz` (and `1` for `u = 0`). -/
noncomputable def filteredLetter {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ)
    {x : Site d} (hx : x ∈ Λ) (u : Fin (4 ^ q)) (L : ℝ) : Op d q Λ :=
  if u = 0 then (1 : Op d q Λ)
  else ((ckgLetterNorm : ℝ) : ℂ) • ∫ z in Set.Icc (-L) L, ckgJump D hx u z

lemma onSitePauli_zero_eq_one {d q : ℕ} {Λ : Finset (Site d)} {x : Site d} (hx : x ∈ Λ) :
    onSitePauli hx 0 = (1 : Op d q Λ) := by
  have hp0 : ∀ a b : Fin (2 ^ q), pauliQ q 0 a b = if a = b then 1 else 0 := by
    intro a b
    have h := congr_fun (congr_fun (pauliWordOp_zero (d := d) (q := q) (Λ := ({x} : Finset (Site d)))
      (B := ({x} : Finset (Site d))) Finset.Subset.rfl) (fun _ => a)) (fun _ => b)
    simp only [pauliWordOp, Matrix.of_apply, Matrix.one_apply] at h
    have hcond : ∀ i : ({x} : Finset (Site d)), i.1 ∉ ({x} : Finset (Site d)) → a = b :=
      fun i hi => absurd i.2 hi
    rw [ite_eq_left_iff.mpr (fun hn => absurd hcond hn)] at h
    have hprod : (∏ _y : ({x} : Finset (Site d)), pauliQ q 0 a b) = pauliQ q 0 a b := by
      simp
    rw [hprod] at h
    by_cases hab : a = b
    · subst hab; simpa using h
    · have hne : (fun _ : ({x} : Finset (Site d)) => a) ≠ (fun _ : ({x} : Finset (Site d)) => b) :=
        fun heq => hab (congr_fun heq ⟨x, Finset.mem_singleton_self x⟩)
      rw [ite_eq_right_iff.mpr (fun hn => absurd hn hne)] at h
      rw [ite_eq_right_iff.mpr (fun hn => absurd hn hab)]
      exact h
  ext a b
  simp only [onSitePauli, Matrix.of_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    have hcond : ∀ i : Λ, i.1 ≠ x → a i = a i := fun _ _ => rfl
    rw [ite_eq_left_iff.mpr (fun hn => absurd hcond hn),
      ite_eq_left_iff.mpr (fun hn => absurd rfl hn), hp0,
      ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]
  · rw [ite_eq_right_iff.mpr (fun hn => absurd hn hab)]
    by_cases hcond : ∀ i : Λ, i.1 ≠ x → a i = b i
    · rw [ite_eq_left_iff.mpr (fun hn => absurd hcond hn), hp0]
      have hne : a ⟨x, hx⟩ ≠ b ⟨x, hx⟩ := by
        intro heq; apply hab; funext i
        by_cases hix : i.1 = x
        · have hi : i = ⟨x, hx⟩ := Subtype.ext hix
          rw [hi, heq]
        · exact hcond i hix
      rw [ite_eq_right_iff.mpr (fun hn => absurd hn hne)]
    · rw [ite_eq_right_iff.mpr (fun hn => absurd hn hcond)]

/-- Integral of `ckgJump D hx u z` over all `z : ℝ` recovers `onSitePauli hx u` up to `ckgLetterNorm`. -/
lemma integral_ckgJump_eq {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    (Λ : Finset (Site d)) {x : Site d} (hx : x ∈ Λ) (u : Fin (4 ^ q)) :
    let D := inducedHam I Λ
    Integrable (fun z : ℝ => ckgJump D hx u z) ∧
    ((ckgLetterNorm : ℝ) : ℂ) • ∫ z : ℝ, ckgJump D hx u z = onSitePauli hx u := by
  intro D
  have hD : D.IsHermitian := inducedHam_isHermitian_21 I Λ
  let U : Op d q Λ := hD.eigenvectorUnitary
  let ev := hD.eigenvalues
  let B0 := Uᴴ * onSitePauli hx u * U
  have hU1 : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff.mp hD.eigenvectorUnitary.property)
  have hint_entry : ∀ i j : Config d q Λ,
      Integrable (fun z : ℝ => (ckgFilter ckgFilterConst (ev i - ev j) z : ℂ) * B0 i j) := by
    intro i j
    have hg := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).comp_sub_right (ev i - ev j)
    have hreal : Integrable (fun z : ℝ => ckgFilter ckgFilterConst (ev i - ev j) z) := by
      refine (hg.const_mul ckgFilterConst).congr (Filter.Eventually.of_forall fun z => ?_)
      unfold ckgFilter; dsimp only [Function.comp_def]; congr 2; ring
    exact (Complex.ofRealCLM.integrable_comp hreal).mul_const (B0 i j)
  have hmat_sum : ∀ z : ℝ, ckgJump D hx u z =
      U * (∑ i, ∑ j, ((ckgFilter ckgFilterConst (ev i - ev j) z : ℂ) * B0 i j) •
        Matrix.single i j (1 : ℂ)) * Uᴴ := by
    intro z
    unfold ckgJump; simp only [adFunc, hD, ↓reduceDIte]
    congr 1; congr 1; ext a b
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp [Matrix.single, U, ev, B0]
      · intro j _ hjb; simp [Matrix.single, hjb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hia; refine Finset.sum_eq_zero fun j _ => ?_; simp [Matrix.single, hia]
    · intro h; exact absurd (Finset.mem_univ _) h
  let conjCLM : Op d q Λ →L[ℂ] Op d q Λ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X => U * X * Uᴴ
        map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c X => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
  have hint_inner : Integrable (fun z : ℝ =>
      ∑ i, ∑ j, ((ckgFilter ckgFilterConst (ev i - ev j) z : ℂ) * B0 i j) •
        Matrix.single i j (1 : ℂ)) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hint_entry i j).smul_const _
  have hint_J : Integrable (fun z : ℝ => ckgJump D hx u z) := by
    have hfun : (fun z : ℝ => ckgJump D hx u z) = fun z => conjCLM (∑ i, ∑ j,
        ((ckgFilter ckgFilterConst (ev i - ev j) z : ℂ) * B0 i j) •
          Matrix.single i j (1 : ℂ)) := funext hmat_sum
    rw [hfun]
    exact conjCLM.integrable_comp hint_inner
  refine ⟨hint_J, ?_⟩
  have hint_eq : ∫ z : ℝ, ckgJump D hx u z =
      U * (∑ i, ∑ j, (∫ z : ℝ, (ckgFilter ckgFilterConst (ev i - ev j) z : ℂ) * B0 i j) •
        Matrix.single i j (1 : ℂ)) * Uᴴ := by
    have hfun : (fun z : ℝ => ckgJump D hx u z) = fun z => conjCLM (∑ i, ∑ j,
        ((ckgFilter ckgFilterConst (ev i - ev j) z : ℂ) * B0 i j) •
          Matrix.single i j (1 : ℂ)) := funext hmat_sum
    rw [hfun, conjCLM.integral_comp_comm hint_inner]
    change U * _ * Uᴴ = _
    congr 1; congr 1
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hint_entry i j).smul_const _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hint_entry i j).smul_const _]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact integral_smul_const _ _
  have hscalar : ∀ k : ℝ, ∫ z : ℝ, (ckgFilter ckgFilterConst k z : ℂ) =
      ((ckgFilterConst * 2 * Real.sqrt Real.pi : ℝ) : ℂ) := by
    intro k
    have hg : ∫ z : ℝ, Real.exp (-(z - k) ^ 2 / 4) = 2 * Real.sqrt Real.pi := by
      have h1 := integral_gaussian (1 / 4 : ℝ)
      have hsub : ∫ z : ℝ, Real.exp (-(1 / 4 : ℝ) * (z - k) ^ 2) =
          ∫ z : ℝ, Real.exp (-(1 / 4 : ℝ) * z ^ 2) :=
        MeasureTheory.integral_sub_right_eq_self (fun z : ℝ => Real.exp (-(1 / 4 : ℝ) * z ^ 2)) k
      have heq : (fun z : ℝ => Real.exp (-(z - k) ^ 2 / 4)) =
          fun z : ℝ => Real.exp (-(1 / 4 : ℝ) * (z - k) ^ 2) := by
        funext z; congr 1; ring
      rw [heq, hsub]
      have h1' : ∫ z : ℝ, Real.exp (-(1 / 4 : ℝ) * z ^ 2) = Real.sqrt (Real.pi / (1 / 4 : ℝ)) := by
        simpa [neg_mul] using h1
      rw [h1', show Real.pi / (1 / 4 : ℝ) = 4 * Real.pi by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    have hreal : ∫ z : ℝ, ckgFilter ckgFilterConst k z = ckgFilterConst * 2 * Real.sqrt Real.pi := by
      unfold ckgFilter
      rw [integral_const_mul, hg]; ring
    have hcomp := Complex.ofRealCLM.integral_comp_comm (φ := fun z : ℝ => ckgFilter ckgFilterConst k z)
      (by
        have hg' := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).comp_sub_right k
        refine (hg'.const_mul ckgFilterConst).congr (Filter.Eventually.of_forall fun z => ?_)
        unfold ckgFilter; dsimp only [Function.comp_def]; congr 2; ring)
    simpa [hreal] using hcomp
  rw [hint_eq]
  have hsum_val : (∑ i, ∑ j, (∫ z : ℝ, (ckgFilter ckgFilterConst (ev i - ev j) z : ℂ) * B0 i j) •
      Matrix.single i j (1 : ℂ)) = ((ckgFilterConst * 2 * Real.sqrt Real.pi : ℝ) : ℂ) • B0 := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp only [Matrix.single, Matrix.of_apply, and_self, ↓reduceIte, mul_one]
        rw [integral_mul_const, hscalar]
      · intro j _ hjb; simp [Matrix.single, hjb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hia; refine Finset.sum_eq_zero fun j _ => ?_; simp [Matrix.single, hia]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum_val, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have hne : ((ckgFilterConst * 2 * Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by unfold ckgFilterConst; positivity)
  have hcancel : ((ckgLetterNorm : ℝ) : ℂ) * ((ckgFilterConst * 2 * Real.sqrt Real.pi : ℝ) : ℂ) = 1 := by
    unfold ckgLetterNorm; push_cast at hne ⊢; exact inv_mul_cancel₀ hne
  rw [hcancel, one_smul]
  calc U * B0 * Uᴴ = (U * Uᴴ) * onSitePauli hx u * (U * Uᴴ) := by simp only [B0, Matrix.mul_assoc]
    _ = onSitePauli hx u := by rw [hU1, Matrix.one_mul, Matrix.mul_one]

/-- Tail bound for a single filtered letter `filteredLetter D hx u L - onSitePauli hx u`. -/
lemma opNorm_filteredLetter_sub_pauli_le {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    (Λ : Finset (Site d)) {x : Site d} (hx : x ∈ Λ) (u : Fin (4 ^ q)) {L : ℝ} (hL : 0 ≤ L) :
    let c₁ : ℝ := (4 * J * ((1 + (2 * r₀ + 1) ^ d : ℕ) : ℝ) + 1)⁻¹
    let C_tail : ℝ := 4 * ckgLetterNorm * ckgFilterConst * Real.exp (c₁ ^ 2) * c₁⁻¹
    opNorm (filteredLetter (inducedHam I Λ) hx u L - onSitePauli hx u) ≤
      C_tail * Real.exp (-c₁ * L) := by
  intro c₁ C_tail
  have hc₁_pos : 0 < c₁ := inv_pos.mpr (by have := I.hJ; positivity)
  have hckg_pos : 0 < ckgFilterConst := by unfold ckgFilterConst; positivity
  by_cases hu : u = 0
  · subst hu
    simp only [filteredLetter, ↓reduceIte, onSitePauli_zero_eq_one, sub_self]
    unfold opNorm; rw [norm_zero]
    have := ckgLetterNorm_pos
    positivity
  · simp only [filteredLetter, hu, ↓reduceIte]
    obtain ⟨hint_J, hrec⟩ := integral_ckgJump_eq I Λ hx u
    rw [← hrec, ← smul_sub]
    have hsplit : (∫ z in Set.Icc (-L) L, ckgJump (inducedHam I Λ) hx u z) -
        (∫ z : ℝ, ckgJump (inducedHam I Λ) hx u z) =
        -(∫ z in (Set.Icc (-L) L)ᶜ, ckgJump (inducedHam I Λ) hx u z) := by
      have hadd := MeasureTheory.integral_add_compl (s := Set.Icc (-L) L) measurableSet_Icc hint_J
      rw [← hadd]; abel
    rw [hsplit, smul_neg]
    unfold opNorm; rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ckgLetterNorm_pos]
    have hcompl_eq : (Set.Icc (-L) L)ᶜ = Set.Iio (-L) ∪ Set.Ioi L := by
      ext z
      simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
      constructor
      · intro h
        by_cases h1 : z < -L
        · exact Or.inl h1
        · right; push Not at h1; exact lt_of_not_ge fun h2 => h ⟨h1, h2⟩
      · intro h hcc
        rcases h with h1 | h2
        · linarith only [h1, hcc.1]
        · linarith only [h2, hcc.2]
    have hdom_ioi : IntegrableOn (fun z : ℝ => 2 * ckgFilterConst * Real.exp (c₁ ^ 2) * Real.exp (-c₁ * z))
        (Set.Ioi L) :=
      (integrableOn_exp_mul_Ioi (by linarith only [hc₁_pos]) L).const_mul _
    have hdom_iio : IntegrableOn (fun z : ℝ => 2 * ckgFilterConst * Real.exp (c₁ ^ 2) * Real.exp (c₁ * z))
        (Set.Iio (-L)) :=
      ((integrableOn_exp_mul_Iic hc₁_pos (-L)).mono_set Set.Iio_subset_Iic_self).const_mul _
    have hint_ioi : ∫ z in Set.Ioi L, Real.exp (-c₁ * z) = c₁⁻¹ * Real.exp (-c₁ * L) := by
      have hderiv : ∀ x ∈ Set.Ici L,
          HasDerivAt (fun t : ℝ => -c₁⁻¹ * Real.exp (-c₁ * t)) (Real.exp (-c₁ * x)) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ => -c₁ * t) (-c₁) x := by
          simpa using (hasDerivAt_id x).const_mul (-c₁)
        have h2 := h1.exp.const_mul (-c₁⁻¹)
        convert h2 using 1; field_simp [hc₁_pos.ne']
      have hlim : Filter.Tendsto (fun t : ℝ => -c₁⁻¹ * Real.exp (-c₁ * t)) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun t : ℝ => -c₁ * t) Filter.atTop Filter.atBot :=
          Filter.Tendsto.const_mul_atTop_of_neg (by linarith only [hc₁_pos]) Filter.tendsto_id
        simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-c₁⁻¹)
      have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
        hderiv (integrableOn_exp_mul_Ioi (by linarith only [hc₁_pos]) L) hlim
      simpa using hftc
    have hint_iio : ∫ z in Set.Iio (-L), Real.exp (c₁ * z) = c₁⁻¹ * Real.exp (-c₁ * L) := by
      have hneg : ∫ z in Set.Iio (-L), Real.exp (c₁ * z) = ∫ z in Set.Ioi L, Real.exp (-c₁ * z) := by
        rw [← MeasureTheory.integral_indicator measurableSet_Iio,
          ← MeasureTheory.integral_indicator measurableSet_Ioi,
          ← MeasureTheory.integral_neg_eq_self]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ Set.Ioi L
        · have hz' : -z ∈ Set.Iio (-L) := by simp at hz ⊢; linarith only [hz]
          simp [Set.indicator_of_mem hz, Set.indicator_of_mem hz']
        · have hz' : -z ∉ Set.Iio (-L) := by simp at hz ⊢; linarith only [hz]
          simp [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz']
      rw [hneg, hint_ioi]
    have hcompl_le : ‖∫ z in (Set.Icc (-L) L)ᶜ, ckgJump (inducedHam I Λ) hx u z‖ ≤
        4 * ckgFilterConst * Real.exp (c₁ ^ 2) * c₁⁻¹ * Real.exp (-c₁ * L) := by
      rw [hcompl_eq, MeasureTheory.setIntegral_union
        (Set.disjoint_left.mpr fun z hz1 hz2 => by simp at hz1 hz2; linarith only [hz1, hz2, hL])
        measurableSet_Ioi hint_J.integrableOn hint_J.integrableOn]
      have htri := norm_add_le
        (∫ z in Set.Iio (-L), ckgJump (inducedHam I Λ) hx u z)
        (∫ z in Set.Ioi L, ckgJump (inducedHam I Λ) hx u z)
      have hb1 : ‖∫ z in Set.Iio (-L), ckgJump (inducedHam I Λ) hx u z‖ ≤
          2 * ckgFilterConst * Real.exp (c₁ ^ 2) * c₁⁻¹ * Real.exp (-c₁ * L) := by
        refine (norm_integral_le_integral_norm _).trans ?_
        refine (MeasureTheory.setIntegral_mono_on hint_J.norm.integrableOn hdom_iio
          measurableSet_Iio fun z hz => ?_).trans_eq ?_
        · have hdec := opNorm_ckgJump_exp_decay I Λ hx u z
          dsimp only at hdec
          have hneg : z ≤ 0 := by simp at hz; linarith only [hz, hL]
          rw [abs_of_nonpos hneg, show -c₁ * -z = c₁ * z by ring] at hdec
          exact hdec
        · rw [integral_const_mul, hint_iio]; ring
      have hb2 : ‖∫ z in Set.Ioi L, ckgJump (inducedHam I Λ) hx u z‖ ≤
          2 * ckgFilterConst * Real.exp (c₁ ^ 2) * c₁⁻¹ * Real.exp (-c₁ * L) := by
        refine (norm_integral_le_integral_norm _).trans ?_
        refine (MeasureTheory.setIntegral_mono_on hint_J.norm.integrableOn hdom_ioi
          measurableSet_Ioi fun z hz => ?_).trans_eq ?_
        · have hdec := opNorm_ckgJump_exp_decay I Λ hx u z
          dsimp only at hdec
          have hpos : 0 ≤ z := by simp at hz; linarith only [hz, hL]
          rw [abs_of_nonneg hpos] at hdec
          exact hdec
        · rw [integral_const_mul, hint_ioi]; ring
      linarith only [htri, hb1, hb2]
    calc ckgLetterNorm * ‖∫ z in (Set.Icc (-L) L)ᶜ, _‖
        ≤ ckgLetterNorm * (4 * ckgFilterConst * Real.exp (c₁ ^ 2) * c₁⁻¹ * Real.exp (-c₁ * L)) :=
          mul_le_mul_of_nonneg_left hcompl_le ckgLetterNorm_pos.le
      _ = C_tail * Real.exp (-c₁ * L) := by dsimp only [C_tail]; ring

lemma alphaConj_one_21 {n : Type*} [Fintype n] [DecidableEq n]
    {D : Matrix n n ℂ} (hD : D.IsHermitian) (w : ℂ) :
    alphaConj D w (1 : Matrix n n ℂ) = 1 := by
  let U : Matrix n n ℂ := hD.eigenvectorUnitary
  have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hD.eigenvectorUnitary.property
  have hU2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hD.eigenvectorUnitary.property
  unfold alphaConj
  rw [Matrix.mul_one, matExp_smul_spectral hD w, matExp_smul_spectral hD (-w)]
  calc
    U * Matrix.diagonal (fun i => Complex.exp (w * (hD.eigenvalues i : ℂ))) * Uᴴ *
        (U * Matrix.diagonal (fun i => Complex.exp ((-w) * (hD.eigenvalues i : ℂ))) * Uᴴ)
      = U * (Matrix.diagonal (fun i => Complex.exp (w * (hD.eigenvalues i : ℂ))) * (Uᴴ * U) *
          Matrix.diagonal (fun i => Complex.exp ((-w) * (hD.eigenvalues i : ℂ)))) * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U * (1 : Matrix n n ℂ) * Uᴴ := by
        rw [hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        congr 2; ext i j; simp [Matrix.diagonal, Matrix.one_apply, ← Complex.exp_add]
    _ = 1 := by rw [Matrix.mul_one, hU1]

/-- Strip operator-norm bound for a single filtered letter:
for `0 ≤ w.re ≤ 1` and `1 ≤ L`, `opNorm (alphaConj D w (filteredLetter D hx u L)) ≤ exp (2 * L + 1)`. -/
lemma opNorm_alphaConj_filteredLetter_le {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    (Λ : Finset (Site d)) {x : Site d} (hx : x ∈ Λ) (u : Fin (4 ^ q))
    {L : ℝ} (hL : 1 ≤ L) {w : ℂ} (hw0 : 0 ≤ w.re) (hw1 : w.re ≤ 1) :
    opNorm (alphaConj (inducedHam I Λ) w (filteredLetter (inducedHam I Λ) hx u L)) ≤
      Real.exp (2 * L + 1) := by
  let D := inducedHam I Λ
  have hD : D.IsHermitian := inducedHam_isHermitian_21 I Λ
  have hckg_pos : 0 < ckgFilterConst := by unfold ckgFilterConst; positivity
  by_cases hu : u = 0
  · subst hu
    simp only [filteredLetter, ↓reduceIte]
    rw [alphaConj_one_21 hD w]
    have hnorm1 : opNorm (1 : Op d q Λ) ≤ 1 := by
      unfold opNorm; rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        simp [Matrix.toEuclideanLin]
    exact hnorm1.trans (Real.one_le_exp (by linarith only [hL]))
  · simp only [filteredLetter, hu, ↓reduceIte]
    obtain ⟨hint_J, _⟩ := integral_ckgJump_eq I Λ hx u
    let alphaCLM : Op d q Λ →L[ℂ] Op d q Λ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun X => alphaConj D w X
          map_add' := fun A B => by unfold alphaConj; rw [Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun c A => by unfold alphaConj; rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
    have hpull : alphaConj D w (((ckgLetterNorm : ℝ) : ℂ) • ∫ z in Set.Icc (-L) L, ckgJump D hx u z) =
        ((ckgLetterNorm : ℝ) : ℂ) • ∫ z in Set.Icc (-L) L, alphaConj D w (ckgJump D hx u z) := by
      change alphaCLM (((ckgLetterNorm : ℝ) : ℂ) • ∫ z in Set.Icc (-L) L, ckgJump D hx u z) = _
      rw [map_smul, ← alphaCLM.integral_comp_comm hint_J.integrableOn]; rfl
    rw [hpull]
    unfold opNorm
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ckgLetterNorm_pos]
    have hpt : ∀ z ∈ Set.Icc (-L) L,
        ‖alphaConj D w (ckgJump D hx u z)‖ ≤ ckgFilterConst * Real.exp (L + 1) := by
      intro z hz
      have hw_eq : w = Complex.I * (w.im : ℂ) + ((w.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [hw_eq, ← alphaConj_add hD]
      unfold ckgJump
      rw [alphaConj_adFunc_ckgFilter hD ckgFilterConst w.re z (onSitePauli hx u)]
      have hsmul : ∀ (c : ℂ) (M : Op d q Λ),
          alphaConj D (Complex.I * (w.im : ℂ)) (c • M) = c • alphaConj D (Complex.I * (w.im : ℂ)) M := by
        intro c M; unfold alphaConj; rw [Matrix.mul_smul, Matrix.smul_mul]
      rw [hsmul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hnorm_im : ‖alphaConj D (Complex.I * (w.im : ℂ))
          (adFunc D (fun k => ckgFilter ckgFilterConst k (z + 2 * w.re)) (onSitePauli hx u))‖ ≤
          ckgFilterConst := by
        have h1 := opNorm_alphaConj_imag hD w.im
          (adFunc D (fun k => ckgFilter ckgFilterConst k (z + 2 * w.re)) (onSitePauli hx u))
        have h2 := opNorm_adFunc_ckgFilter_le hD ckgFilterConst (z + 2 * w.re) (onSitePauli hx u)
        rw [abs_of_pos hckg_pos] at h2
        exact h1.le.trans (h2.trans ((mul_le_mul_of_nonneg_left (opNorm_onSitePauli_le_one hx u)
          hckg_pos.le).trans (mul_one _).le))
      have hexp : Real.exp (w.re * z + w.re ^ 2) ≤ Real.exp (L + 1) := by
        refine Real.exp_le_exp.mpr ?_
        have hz2 : z ≤ L := hz.2
        have h1 : w.re * z ≤ w.re * L := mul_le_mul_of_nonneg_left hz2 hw0
        have h2 : w.re * L ≤ L := by nlinarith only [hw1, hL]
        have h3 : w.re ^ 2 ≤ 1 := by nlinarith only [hw0, hw1]
        linarith only [h1, h2, h3]
      exact (mul_le_mul hexp hnorm_im (norm_nonneg _) (Real.exp_pos _).le).trans_eq (mul_comm _ _)
    have hint_norm : ‖∫ z in Set.Icc (-L) L, alphaConj D w (ckgJump D hx u z)‖ ≤
        (2 * L) * (ckgFilterConst * Real.exp (L + 1)) := by
      have hfin : MeasureTheory.volume (Set.Icc (-L) L) < ⊤ := by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
      have hint_a : IntegrableOn (fun z : ℝ => alphaConj D w (ckgJump D hx u z)) (Set.Icc (-L) L) :=
        alphaCLM.integrable_comp hint_J.integrableOn
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (MeasureTheory.setIntegral_mono_on hint_a.norm (integrableOn_const hfin.ne)
        measurableSet_Icc hpt).trans_eq ?_
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith only [hL])]
      ring
    have hcoeff : ckgLetterNorm * (2 * L) * ckgFilterConst ≤ L := by
      unfold ckgLetterNorm
      have hpi1 : (1 : ℝ) ≤ Real.sqrt Real.pi := by
        have h1 : (1 : ℝ) ≤ Real.pi := by linarith only [Real.two_le_pi]
        have hsq := Real.sq_sqrt Real.pi_pos.le
        nlinarith only [h1, hsq, Real.sqrt_nonneg Real.pi]
      have hmul : (ckgFilterConst * 2 * Real.sqrt Real.pi)⁻¹ * (2 * L) * ckgFilterConst =
          L / Real.sqrt Real.pi := by
        field_simp [hckg_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
      rw [hmul, div_le_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)]
      nlinarith only [hpi1, hL]
    have hL_exp : L ≤ Real.exp L := by linarith only [Real.add_one_le_exp L]
    calc ckgLetterNorm * ‖∫ z in Set.Icc (-L) L, _‖
        ≤ ckgLetterNorm * ((2 * L) * (ckgFilterConst * Real.exp (L + 1))) :=
          mul_le_mul_of_nonneg_left hint_norm ckgLetterNorm_pos.le
      _ = (ckgLetterNorm * (2 * L) * ckgFilterConst) * Real.exp (L + 1) := by ring
      _ ≤ L * Real.exp (L + 1) := mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
      _ ≤ Real.exp L * Real.exp (L + 1) := mul_le_mul_of_nonneg_right hL_exp (Real.exp_pos _).le
      _ = Real.exp (2 * L + 1) := by rw [← Real.exp_add]; congr 1; ring

/-- Single filtered-letter commutator against `ν = Y * Yᴴ`:
for `L ≥ 1`, `|v| ≤ L^3`, assuming `(eq:staticpoint)` on `|z| ≤ L + 3`:
`trNorm (α_{iv}(X_u) ν - ν α_{1 + iv}(X_u)) ≤ 4 * L * ckgLetterNorm * exp(L + 1) * exp(-(1/2) * L^4)`. -/
lemma trNorm_filteredLetter_comm_nu_le {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    (Λ B : Finset (Site d)) (hB : B ⊆ Λ) {L : ℝ} (hL : 1 ≤ L)
    (Y : Op d q Λ) (hY : hsNorm Y = 1)
    {x : Site d} (hx : x ∈ B) (u : Fin (4 ^ q)) {v : ℝ}
    (hpt : u ≠ 0 → ∀ z : ℝ, |z| ≤ L + 3 →
      hsNorm (ckgB (inducedHam I Λ) (hB hx) u v z Y) ≤ Real.exp (-(1 / 2 : ℝ) * L ^ 4)) :
    let D := inducedHam I Λ
    let ν := Y * Yᴴ
    let Xu := filteredLetter D (hB hx) u L
    trNorm (alphaConj D (Complex.I * (v : ℂ)) Xu * ν - ν * alphaConj D (1 + Complex.I * (v : ℂ)) Xu) ≤
      4 * ckgLetterNorm * L * Real.exp (L + 1) * Real.exp (-(1 / 2 : ℝ) * L ^ 4) := by
  intro D ν Xu
  have hD : D.IsHermitian := inducedHam_isHermitian_21 I Λ
  by_cases hu : u = 0
  · subst hu
    have hXu : Xu = 1 := by simp [Xu, filteredLetter]
    rw [hXu, alphaConj_one_21 hD, alphaConj_one_21 hD, Matrix.one_mul, Matrix.mul_one, sub_self]
    have htr0 : trNorm (0 : Op d q Λ) = 0 := by
      have := trNorm_smul (0 : ℂ) (0 : Op d q Λ); simpa using this
    rw [htr0]; have := ckgLetterNorm_pos; positivity
  · have hXu : Xu = ((ckgLetterNorm : ℝ) : ℂ) • ∫ z in Set.Icc (-L) L, ckgJump D (hB hx) u z := by
      simp [Xu, filteredLetter, hu]
    obtain ⟨hint_J, _⟩ := integral_ckgJump_eq I Λ (hB hx) u
    let FCLM : Op d q Λ →L[ℂ] Op d q Λ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M => alphaConj D (Complex.I * (v : ℂ)) M * ν -
            ν * alphaConj D (1 + Complex.I * (v : ℂ)) M
          map_add' := fun A B => by
            unfold alphaConj; simp only [Matrix.mul_add, Matrix.add_mul]; abel
          map_smul' := fun c A => by
            unfold alphaConj; simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub]; rfl }
    have hpull : alphaConj D (Complex.I * (v : ℂ)) Xu * ν -
          ν * alphaConj D (1 + Complex.I * (v : ℂ)) Xu =
        ((ckgLetterNorm : ℝ) : ℂ) • ∫ z in Set.Icc (-L) L, FCLM (ckgJump D (hB hx) u z) := by
      change FCLM Xu = _
      rw [hXu, map_smul, ← FCLM.integral_comp_comm hint_J.integrableOn]
    rw [hpull, trNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ckgLetterNorm_pos]
    have hint_F : IntegrableOn (fun z : ℝ => FCLM (ckgJump D (hB hx) u z)) (Set.Icc (-L) L) :=
      FCLM.integrable_comp hint_J.integrableOn
    have hpt_z : ∀ z ∈ Set.Icc (-L) L,
        trNorm (FCLM (ckgJump D (hB hx) u z)) ≤
          2 * Real.exp (L + 1) * Real.exp (-(1 / 2 : ℝ) * L ^ 4) := by
      intro z hz
      have hz_abs : |z| ≤ L := abs_le.mpr hz
      have hz1 : |z| ≤ L + 3 := by linarith only [hz_abs]
      have hz2 : |-z - 2| ≤ L + 3 := by
        have h1 := abs_add_le (-z) (-2 : ℝ)
        rw [abs_neg, show |(-2 : ℝ)| = 2 by norm_num] at h1
        have heq : -z - 2 = -z + -2 := by ring
        rw [heq]; linarith only [h1, hz_abs]
      have hcomm := trNorm_ckgJump_comm_nu_le I Λ B hB Y hY hx hz_abs (hpt hu z hz1) (hpt hu (-z - 2) hz2)
      have hrew : FCLM (ckgJump D (hB hx) u z) =
          alphaConj D (Complex.I * (v : ℂ)) (ckgJump D (hB hx) u z) * ν -
          ν * alphaConj D 1 (alphaConj D (Complex.I * (v : ℂ)) (ckgJump D (hB hx) u z)) := by
        dsimp only [FCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
        rw [alphaConj_add hD]
      rw [hrew]
      have h1e : (1 : ℝ) ≤ Real.exp (L + 1) := Real.one_le_exp (by linarith only [hL])
      exact hcomm.trans (mul_le_mul_of_nonneg_right (by linarith only [h1e]) (Real.exp_pos _).le)
    have hfin : MeasureTheory.volume (Set.Icc (-L) L) < ⊤ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    have hint_tr : IntegrableOn (fun z : ℝ => trNorm (FCLM (ckgJump D (hB hx) u z))) (Set.Icc (-L) L) := by
      have hmeas : AEStronglyMeasurable (fun z : ℝ => trNorm (FCLM (ckgJump D (hB hx) u z)))
          (MeasureTheory.volume.restrict (Set.Icc (-L) L)) :=
        continuous_trNorm_21.comp_aestronglyMeasurable hint_F.aestronglyMeasurable
      refine (integrableOn_const hfin.ne (C := 2 * Real.exp (L + 1) * Real.exp (-(1 / 2 : ℝ) * L ^ 4))).mono'
        hmeas ((MeasureTheory.ae_restrict_mem measurableSet_Icc).mono fun z hz => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (trNorm_nonneg _)]
      exact hpt_z z hz
    have hint_le : trNorm (∫ z in Set.Icc (-L) L, FCLM (ckgJump D (hB hx) u z)) ≤
        (2 * L) * (2 * Real.exp (L + 1) * Real.exp (-(1 / 2 : ℝ) * L ^ 4)) := by
      refine (trNorm_setIntegral_le measurableSet_Icc hint_F hint_tr).trans ?_
      refine (MeasureTheory.setIntegral_mono_on hint_tr (integrableOn_const hfin.ne)
        measurableSet_Icc hpt_z).trans_eq ?_
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith only [hL])]
      ring
    calc ckgLetterNorm * trNorm (∫ z in Set.Icc (-L) L, FCLM (ckgJump D (hB hx) u z))
        ≤ ckgLetterNorm * ((2 * L) * (2 * Real.exp (L + 1) * Real.exp (-(1 / 2 : ℝ) * L ^ 4))) :=
          mul_le_mul_of_nonneg_left hint_le ckgLetterNorm_pos.le
      _ = 4 * ckgLetterNorm * L * Real.exp (L + 1) * Real.exp (-(1 / 2 : ℝ) * L ^ 4) := by ring

/-- Factor `pauliWordOp hB w` as the ordered list product of single-site Paulis over `B.attach.toList`. -/
lemma pauliWordOp_eq_list_prod {d q : ℕ} {Λ B : Finset (Site d)} (hB : B ⊆ Λ)
    (w : B → Fin (4 ^ q)) :
    pauliWordOp hB w = (B.attach.toList.map fun x => onSitePauli (hB x.2) (w x)).prod := by
  have hgen : ∀ (l : List { x : Site d // x ∈ B }), l.Nodup →
      (l.map fun x => onSitePauli (hB x.2) (w x)).prod =
      Matrix.of fun a b =>
        if ∀ i : Λ, (∃ x ∈ l, x.1 = i.1) ∨ a i = b i then
          (l.map fun x => pauliQ q (w x) (a ⟨x.1, hB x.2⟩) (b ⟨x.1, hB x.2⟩)).prod
        else 0 := by
    intro l hnd
    induction l with
    | nil =>
      ext a b
      simp only [List.map_nil, List.prod_nil, Matrix.one_apply, Matrix.of_apply, List.not_mem_nil,
        false_and, exists_false, false_or]
      by_cases hab : a = b
      · subst hab; simp
      · have hnot : ¬∀ i : Λ, a i = b i := fun h => hab (funext h)
        rw [ite_eq_right_iff.mpr (fun h => absurd h hab),
          ite_eq_right_iff.mpr (fun h => absurd h hnot)]
    | cons x xs ih =>
      rcases List.nodup_cons.mp hnd with ⟨hx_not, hxs_nd⟩
      rw [List.map_cons, List.prod_cons, ih hxs_nd]
      ext a b
      simp only [Matrix.mul_apply, onSitePauli, Matrix.of_apply, List.map_cons, List.prod_cons]
      let c₀ : Config d q Λ := fun i => if i.1 = x.1 then b i else a i
      have hsum : ∑ c : Config d q Λ,
          (if ∀ i : Λ, i.1 ≠ x.1 → a i = c i then pauliQ q (w x) (a ⟨x.1, hB x.2⟩) (c ⟨x.1, hB x.2⟩) else 0) *
          (if ∀ i : Λ, (∃ y ∈ xs, y.1 = i.1) ∨ c i = b i then
              (xs.map fun y => pauliQ q (w y) (c ⟨y.1, hB y.2⟩) (b ⟨y.1, hB y.2⟩)).prod else 0) =
          if ∀ i : Λ, (∃ y ∈ x :: xs, y.1 = i.1) ∨ a i = b i then
            pauliQ q (w x) (a ⟨x.1, hB x.2⟩) (b ⟨x.1, hB x.2⟩) *
              (xs.map fun y => pauliQ q (w y) (a ⟨y.1, hB y.2⟩) (b ⟨y.1, hB y.2⟩)).prod
          else 0 := by
        by_cases hcond : ∀ i : Λ, (∃ y ∈ x :: xs, y.1 = i.1) ∨ a i = b i
        · rw [ite_eq_left_iff.mpr (fun hn => absurd hcond hn)]
          rw [Finset.sum_eq_single c₀]
          · have h1 : ∀ i : Λ, i.1 ≠ x.1 → a i = c₀ i := fun i hi => by simp [c₀, hi]
            have h2 : ∀ i : Λ, (∃ y ∈ xs, y.1 = i.1) ∨ c₀ i = b i := by
              intro i
              by_cases hix : i.1 = x.1
              · right; simp [c₀, hix]
              · rcases hcond i with ⟨y, hy, hyi⟩ | hab
                · rcases List.mem_cons.mp hy with rfl | hyxs
                  · exact absurd hyi.symm hix
                  · left; exact ⟨y, hyxs, hyi⟩
                · right; simp [c₀, hix, hab]
            rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
              ite_eq_left_iff.mpr (fun hn => absurd h2 hn)]
            have hcx : c₀ ⟨x.1, hB x.2⟩ = b ⟨x.1, hB x.2⟩ := by simp [c₀]
            rw [hcx]
            congr 1
            refine congr_arg List.prod (List.map_congr_left fun y hy => ?_)
            have hne : y.1 ≠ x.1 := fun heq => hx_not (by
              have : x = y := Subtype.ext heq.symm
              rwa [this])
            simp [c₀, hne]
          · intro c _ hc
            by_cases h1 : ∀ i : Λ, i.1 ≠ x.1 → a i = c i
            · have hcx : c ⟨x.1, hB x.2⟩ ≠ b ⟨x.1, hB x.2⟩ := by
                intro heq; apply hc; funext i
                by_cases hix : i.1 = x.1
                · have hi : i = ⟨x.1, hB x.2⟩ := Subtype.ext hix
                  rw [hi, heq]; simp [c₀]
                · simp [c₀, hix, (h1 i hix).symm]
              have h2 : ¬∀ i : Λ, (∃ y ∈ xs, y.1 = i.1) ∨ c i = b i := by
                intro h2
                rcases h2 ⟨x.1, hB x.2⟩ with ⟨y, hy, hyx⟩ | hcb
                · exact hx_not (by have : x = y := Subtype.ext hyx.symm; rwa [this])
                · exact hcx hcb
              rw [ite_eq_right_iff.mpr (fun hn => absurd hn h2), mul_zero]
            · rw [ite_eq_right_iff.mpr (fun hn => absurd hn h1), zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_right_iff.mpr (fun hn => absurd hn hcond)]
          refine Finset.sum_eq_zero fun c _ => ?_
          by_cases h1 : ∀ i : Λ, i.1 ≠ x.1 → a i = c i
          · have h2 : ¬∀ i : Λ, (∃ y ∈ xs, y.1 = i.1) ∨ c i = b i := by
              intro h2; apply hcond; intro i
              by_cases hix : i.1 = x.1
              · left; exact ⟨x, List.mem_cons_self .., hix.symm⟩
              · rcases h2 i with ⟨y, hy, hyi⟩ | hcb
                · left; exact ⟨y, List.mem_cons_of_mem _ hy, hyi⟩
                · right; exact (h1 i hix).trans hcb
            rw [ite_eq_right_iff.mpr (fun hn => absurd hn h2), mul_zero]
          · rw [ite_eq_right_iff.mpr (fun hn => absurd hn h1), zero_mul]
      exact hsum
  rw [hgen B.attach.toList (Finset.nodup_toList B.attach)]
  ext a b
  simp only [pauliWordOp, Matrix.of_apply]
  have hiff : (∀ i : Λ, i.1 ∉ B → a i = b i) ↔
      (∀ i : Λ, (∃ x ∈ B.attach.toList, x.1 = i.1) ∨ a i = b i) := by
    constructor
    · intro h i
      by_cases hiB : i.1 ∈ B
      · left; exact ⟨⟨i.1, hiB⟩, Finset.mem_toList.mpr (Finset.mem_attach B _), rfl⟩
      · right; exact h i hiB
    · intro h i hiB
      rcases h i with ⟨x, _, hxi⟩ | hab
      · exact absurd (hxi ▸ x.2) hiB
      · exact hab
  by_cases hc : ∀ i : Λ, i.1 ∉ B → a i = b i
  · rw [ite_eq_left_iff.mpr (fun hn => absurd hc hn),
      ite_eq_left_iff.mpr (fun hn => absurd (hiff.mp hc) hn)]
    have hprod : (∏ x : B, pauliQ q (w x) (a ⟨x.1, hB x.2⟩) (b ⟨x.1, hB x.2⟩)) =
        ∏ x ∈ B.attach, pauliQ q (w x) (a ⟨x.1, hB x.2⟩) (b ⟨x.1, hB x.2⟩) := rfl
    rw [hprod]
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  · rw [ite_eq_right_iff.mpr (fun hn => absurd hn hc),
      ite_eq_right_iff.mpr (fun hn => absurd (hiff.mpr hn) hc)]

/-- Filtered Pauli word `X` approximating `pauliWordOp hB w`. -/
noncomputable def filteredWord {d q : ℕ} {Λ B : Finset (Site d)} (D : Op d q Λ)
    (hB : B ⊆ Λ) (w : B → Fin (4 ^ q)) (L : ℝ) : Op d q Λ :=
  (B.attach.toList.map fun x => filteredLetter D (hB x.2) (w x) L).prod

/-- List product telescoping in `opNorm`. -/
private lemma opNorm_list_prod_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    (xs ys : List (Matrix n n ℂ)) {M_x M_y δ : ℝ}
    (hlen : xs.length = ys.length)
    (hMx : 1 ≤ M_x) (_hMy : 1 ≤ M_y) (hδ : 0 ≤ δ)
    (hx_bd : ∀ a ∈ xs, opNorm a ≤ M_x)
    (hy_bd : ∀ b ∈ ys, opNorm b ≤ M_y)
    (hdiff : ∀ i (hi : i < xs.length), opNorm (xs[i] - ys[i]'(hlen ▸ hi)) ≤ δ) :
    opNorm (xs.prod - ys.prod) ≤ (xs.length : ℝ) * (max M_x M_y) ^ xs.length * δ := by
  have hprod_bd : ∀ (l : List (Matrix n n ℂ)) (M : ℝ), 1 ≤ M → (∀ a ∈ l, opNorm a ≤ M) →
      opNorm l.prod ≤ M ^ l.length := by
    intro l M hM hl
    induction l with
    | nil =>
      simp only [List.prod_nil, List.length_nil, pow_zero]
      unfold opNorm; rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Matrix.toEuclideanLin]
    | cons a as ih =>
      rw [List.prod_cons, List.length_cons, pow_succ']
      exact (norm_mul_le a as.prod).trans
        (mul_le_mul (hl a (List.mem_cons_self ..)) (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
          (norm_nonneg _) (by linarith only [hM]))
  let M : ℝ := max M_x M_y
  have hM1 : 1 ≤ M := le_trans hMx (le_max_left _ _)
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [opNorm]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : as.length = bs.length := Nat.succ.inj hlen
      rw [List.prod_cons, List.prod_cons]
      have hsplit : a * as.prod - b * bs.prod = (a - b) * as.prod + b * (as.prod - bs.prod) := by
        rw [Matrix.sub_mul, Matrix.mul_sub]; abel
      rw [hsplit]
      have htri := norm_add_le ((a - b) * as.prod) (b * (as.prod - bs.prod))
      have h1 : opNorm ((a - b) * as.prod) ≤ M ^ as.length * δ := by
        have hab : opNorm (a - b) ≤ δ := hdiff 0 (Nat.zero_lt_succ _)
        have has : opNorm as.prod ≤ M ^ as.length :=
          hprod_bd as M hM1 fun x hx => (hx_bd x (List.mem_cons_of_mem _ hx)).trans (le_max_left _ _)
        exact (norm_mul_le _ _).trans ((mul_le_mul hab has (norm_nonneg _) hδ).trans_eq (mul_comm _ _))
      have h2 : opNorm (b * (as.prod - bs.prod)) ≤ (as.length : ℝ) * M ^ (as.length + 1) * δ := by
        have hb : opNorm b ≤ M := (hy_bd b (List.mem_cons_self ..)).trans (le_max_right _ _)
        have hih := ih bs hlen'
          (fun x hx => hx_bd x (List.mem_cons_of_mem _ hx))
          (fun y hy => hy_bd y (List.mem_cons_of_mem _ hy))
          (fun i hi => hdiff (i + 1) (Nat.succ_lt_succ hi))
        calc opNorm (b * (as.prod - bs.prod))
            ≤ opNorm b * opNorm (as.prod - bs.prod) := norm_mul_le _ _
          _ ≤ M * ((as.length : ℝ) * M ^ as.length * δ) :=
              mul_le_mul hb hih (norm_nonneg _) (by linarith only [hM1])
          _ = (as.length : ℝ) * M ^ (as.length + 1) * δ := by rw [pow_succ']; ring
      have hpow_le : M ^ as.length ≤ M ^ (as.length + 1) := by
        rw [pow_succ']
        have hnn : 0 ≤ M ^ as.length := by positivity
        nlinarith only [hM1, hnn]
      have h1' : opNorm ((a - b) * as.prod) ≤ M ^ (as.length + 1) * δ :=
        h1.trans (mul_le_mul_of_nonneg_right hpow_le hδ)
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      unfold opNorm at h1' h2 ⊢
      linarith only [htri, h1', h2]

/-- List product telescoping in `trNorm` for `(∏ α_{iv}(X_j)) ν - ν (∏ α_{1+iv}(X_j))`. -/
private lemma trNorm_list_prod_comm_le {n : Type*} [Fintype n] [DecidableEq n]
    (as bs : List (Matrix n n ℂ)) (ν : Matrix n n ℂ) {M δ : ℝ}
    (hlen : as.length = bs.length)
    (hM : 1 ≤ M) (hδ : 0 ≤ δ)
    (ha_bd : ∀ a ∈ as, opNorm a ≤ M)
    (hb_bd : ∀ b ∈ bs, opNorm b ≤ M)
    (hcomm : ∀ i (hi : i < as.length), trNorm (as[i] * ν - ν * bs[i]'(hlen ▸ hi)) ≤ δ) :
    trNorm (as.prod * ν - ν * bs.prod) ≤ (as.length : ℝ) * M ^ as.length * δ := by
  have hprod_bd : ∀ (l : List (Matrix n n ℂ)), (∀ a ∈ l, opNorm a ≤ M) → opNorm l.prod ≤ M ^ l.length := by
    intro l hl
    induction l with
    | nil =>
      simp only [List.prod_nil, List.length_nil, pow_zero]
      unfold opNorm; rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Matrix.toEuclideanLin]
    | cons a l' ih =>
      rw [List.prod_cons, List.length_cons, pow_succ']
      exact (norm_mul_le a l'.prod).trans
        (mul_le_mul (hl a (List.mem_cons_self ..)) (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
          (norm_nonneg _) (by linarith only [hM]))
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil =>
      simp only [List.prod_nil, Matrix.one_mul, Matrix.mul_one, sub_self, List.length_nil,
        Nat.cast_zero, zero_mul]
      have h0 : trNorm (0 : Matrix n n ℂ) = 0 := by
        have := trNorm_smul (0 : ℂ) (0 : Matrix n n ℂ); simpa using this
      rw [h0]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : as.length = bs.length := Nat.succ.inj hlen
      rw [List.prod_cons, List.prod_cons]
      have hsplit : a * as.prod * ν - ν * (b * bs.prod) =
          a * (as.prod * ν - ν * bs.prod) + (a * ν - ν * b) * bs.prod := by
        rw [Matrix.mul_sub, Matrix.sub_mul]; simp only [Matrix.mul_assoc]; abel
      rw [hsplit]
      have htri := trNorm_add_le (a * (as.prod * ν - ν * bs.prod)) ((a * ν - ν * b) * bs.prod)
      have h1 : trNorm (a * (as.prod * ν - ν * bs.prod)) ≤ (as.length : ℝ) * M ^ (as.length + 1) * δ := by
        have ha : opNorm a ≤ M := ha_bd a (List.mem_cons_self ..)
        have hih := ih bs hlen'
          (fun x hx => ha_bd x (List.mem_cons_of_mem _ hx))
          (fun y hy => hb_bd y (List.mem_cons_of_mem _ hy))
          (fun i hi => hcomm (i + 1) (Nat.succ_lt_succ hi))
        calc trNorm (a * (as.prod * ν - ν * bs.prod))
            ≤ opNorm a * trNorm (as.prod * ν - ν * bs.prod) := trNorm_mul_le_opNorm_mul_trNorm_21 _ _
          _ ≤ M * ((as.length : ℝ) * M ^ as.length * δ) :=
              mul_le_mul ha hih (trNorm_nonneg _) (by linarith only [hM])
          _ = (as.length : ℝ) * M ^ (as.length + 1) * δ := by rw [pow_succ']; ring
      have h2 : trNorm ((a * ν - ν * b) * bs.prod) ≤ M ^ (as.length + 1) * δ := by
        have hab : trNorm (a * ν - ν * b) ≤ δ := hcomm 0 (Nat.zero_lt_succ _)
        have hbs : opNorm bs.prod ≤ M ^ bs.length :=
          hprod_bd bs fun y hy => hb_bd y (List.mem_cons_of_mem _ hy)
        rw [← hlen'] at hbs
        have hpow_le : M ^ as.length ≤ M ^ (as.length + 1) := by
          rw [pow_succ']
          have hnn : 0 ≤ M ^ as.length := by positivity
          nlinarith only [hM, hnn]
        calc trNorm ((a * ν - ν * b) * bs.prod)
            ≤ trNorm (a * ν - ν * b) * opNorm bs.prod := trNorm_mul_le_trNorm_mul_opNorm_21 _ _
          _ ≤ δ * M ^ (as.length + 1) := mul_le_mul hab (hbs.trans hpow_le) (norm_nonneg _) hδ
          _ = M ^ (as.length + 1) * δ := mul_comm _ _
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith only [htri, h1, h2]

lemma alphaConj_list_prod {n : Type*} [Fintype n] [DecidableEq n]
    {D : Matrix n n ℂ} (hD : D.IsHermitian) (w : ℂ) (l : List (Matrix n n ℂ)) :
    alphaConj D w l.prod = (l.map (alphaConj D w)).prod := by
  induction l with
  | nil => simp [alphaConj_one_21 hD w]
  | cons a as ih => simp [alphaConj_mul hD w, ih]

lemma trNorm_eq_trace_re_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) : trNorm A = A.trace.re := by
  unfold trNorm
  have hA2 : Aᴴ * A = A * A := by rw [hA.isHermitian.eq]
  rw [hA2]
  have hsq : cfc Real.sqrt (A * A) = A := by
    have h1 : A * A = cfc (fun t : ℝ => t * t) A := by
      conv_lhs => rw [← cfc_id_eq_poly hA.isHermitian]
      exact cfc_mul_cfc_poly hA.isHermitian _ _
    have h2 : cfc Real.sqrt (A * A) = cfc (fun t : ℝ => Real.sqrt (t * t)) A := by
      rw [h1]
      exact (cfc_comp (f := fun t : ℝ => t * t) (g := Real.sqrt) A
        (hg := Real.continuous_sqrt.continuousOn) (hf := (continuous_id.mul continuous_id).continuousOn)).symm
    rw [h2]
    have h3 : cfc (fun t : ℝ => Real.sqrt (t * t)) A = cfc (fun t : ℝ => t) A :=
      cfc_congr_eig_poly hA.isHermitian fun i => by
        rw [← sq, Real.sqrt_sq (hA.eigenvalues_nonneg i)]
    rw [h3, cfc_id_eq_poly hA.isHermitian]
  rw [hsq]

lemma rho_sub_nu_trNorm_le {d q : ℕ} {Λ Bplus : Finset (Site d)} (hBp : Bplus ⊆ Λ)
    {Y : Op d q Λ} (hY : hsNorm Y = 1) {ε : ℝ} (hε : 0 < ε) :
    let ν := Y * Yᴴ
    let ρ := ((1 - 2 * ε : ℝ) : ℂ) • ν +
      (ε : ℂ) • twirlOp Bplus ν +
      ((ε / ((2 : ℝ) ^ (q * Λ.card)) : ℝ) : ℂ) • (1 : Op d q Λ)
    ν.PosSemidef ∧ ν.trace = 1 ∧ trNorm (ρ - ν) ≤ 4 * ε := by
  intro ν ρ
  have hν_psd : ν.PosSemidef := by
    simpa [ν, Matrix.conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self Yᴴ
  have hν_tr : ν.trace = 1 := by
    have hre_eq : Complex.re (Yᴴ * Y).trace = ∑ i, ∑ j, ‖Y i j‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [Complex.mul_re, RCLike.star_def, Complex.conj_re, Complex.conj_im]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have h1 : (hsNorm Y) ^ 2 = Complex.re (Yᴴ * Y).trace := by
      unfold hsNorm; rw [Real.sq_sqrt]
      rw [hre_eq]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have htr_re : ν.trace.re = 1 := by
      dsimp only [ν]; rw [Matrix.trace_mul_comm, ← h1, hY]; norm_num
    have htr_im : ν.trace.im = 0 := by
      have hconj : star ν.trace = ν.trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      have h2 := congr_arg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at h2; linarith only [h2]
    exact Complex.ext htr_re htr_im
  refine ⟨hν_psd, hν_tr, ?_⟩
  have hsp : ρ - ν =
      ((-(2 * ε) : ℝ) : ℂ) • ν + (ε : ℂ) • twirlOp Bplus ν +
      ((ε / ((2 : ℝ) ^ (q * Λ.card)) : ℝ) : ℂ) • (1 : Op d q Λ) := by
    dsimp only [ρ]; push_cast; rw [sub_smul, one_smul, neg_smul]; abel
  rw [hsp]
  have ht1 := trNorm_add_le (((-(2 * ε) : ℝ) : ℂ) • ν + (ε : ℂ) • twirlOp Bplus ν)
    (((ε / ((2 : ℝ) ^ (q * Λ.card)) : ℝ) : ℂ) • (1 : Op d q Λ))
  have ht2 := trNorm_add_le (((-(2 * ε) : ℝ) : ℂ) • ν) ((ε : ℂ) • twirlOp Bplus ν)
  have hn1 : trNorm (((-(2 * ε) : ℝ) : ℂ) • ν) = 2 * ε := by
    rw [trNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith only [hε]),
      trNorm_eq_trace_re_of_posSemidef hν_psd, hν_tr, Complex.one_re, mul_one]
  have hn2 : trNorm ((ε : ℂ) • twirlOp Bplus ν) = ε := by
    rw [trNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε,
      trNorm_eq_trace_re_of_posSemidef (twirlOp_posSemidef hBp hν_psd),
      twirlOp_trace hBp ν, hν_tr, Complex.one_re, mul_one]
  have hn3 : trNorm (((ε / ((2 : ℝ) ^ (q * Λ.card)) : ℝ) : ℂ) • (1 : Op d q Λ)) = ε := by
    rw [trNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      trNorm_eq_trace_re_of_posSemidef Matrix.PosSemidef.one]
    have htr1 : ((1 : Op d q Λ).trace).re = (2 : ℝ) ^ (q * Λ.card) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.one_apply, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, Fintype.card_pi, Finset.prod_const, Fintype.card_fin, Fintype.card_coe,
        nsmul_eq_mul, mul_one]
      rw [show (((2 ^ q) ^ Λ.card : ℕ) : ℂ) = (((2 : ℝ) ^ (q * Λ.card) : ℝ) : ℂ) by
        rw [← pow_mul]; push_cast; rfl, Complex.ofReal_re]
    rw [htr1, div_mul_cancel₀ _ (by positivity)]
  linarith only [ht1, ht2, hn1, hn2, hn3]

private lemma opNorm_list_prod_le_poly {n : Type*} [Fintype n] [DecidableEq n]
    (l : List (Matrix n n ℂ)) {M : ℝ} (hM : 0 ≤ M) (hl : ∀ a ∈ l, opNorm a ≤ M) :
    opNorm l.prod ≤ M ^ l.length := by
  induction l with
  | nil =>
    simp only [List.prod_nil, List.length_nil, pow_zero]
    unfold opNorm; rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Matrix.toEuclideanLin]
  | cons a as ih =>
    rw [List.prod_cons, List.length_cons, pow_succ']
    exact (norm_mul_le a as.prod).trans
      (mul_le_mul (hl a (List.mem_cons_self ..)) (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
        (norm_nonneg _) hM)

lemma filteredWord_strip_norm_le {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    (Λ B : Finset (Site d)) (hB : B ⊆ Λ) {L : ℝ} (hL : 20 ≤ L) (hB_le : (B.card : ℝ) ≤ L)
    (w : B → Fin (4 ^ q)) {z : ℂ} (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1) :
    opNorm (alphaConj (inducedHam I Λ) z (filteredWord (inducedHam I Λ) hB w L)) ≤
      Real.exp (3 * L ^ 2) := by
  let D := inducedHam I Λ
  have hD : D.IsHermitian := inducedHam_isHermitian_21 I Λ
  have hL1 : 1 ≤ L := by linarith only [hL]
  unfold filteredWord
  rw [alphaConj_list_prod hD z]
  have hbd := opNorm_list_prod_le_poly
    ((B.attach.toList.map fun x => filteredLetter D (hB x.2) (w x) L).map (alphaConj D z))
    (Real.exp_pos (2 * L + 1)).le fun a ha => by
      rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
      rcases List.mem_map.mp hb with ⟨x, _, rfl⟩
      exact opNorm_alphaConj_filteredLetter_le I Λ (hB x.2) (w x) hL1 hz0 hz1
  simp only [List.length_map, Finset.length_toList, Finset.card_attach] at hbd
  rw [← Real.exp_nat_mul] at hbd
  refine hbd.trans (Real.exp_le_exp.mpr ?_)
  nlinarith only [hB_le, hL]

/-- Filtered-word bounds `(eq:staticword)–(eq:staticjump)` for any Pauli word `U = pauliWordOp hB w`. -/
lemma filteredWord_bounds {d q r₀ : ℕ} {J : ℝ} :
    let c₁ : ℝ := (4 * max J 0 * ((1 + (2 * r₀ + 1) ^ d : ℕ) : ℝ) + 1)⁻¹
    let C_tail : ℝ := 4 * ckgLetterNorm * ckgFilterConst * Real.exp (c₁ ^ 2) * c₁⁻¹
    ∃ L₂ : ℝ, 1 ≤ L₂ ∧
      ∀ (I : Interaction d q r₀ J) (Λ B Bplus : Finset (Site d)) (hB : B ⊆ Λ),
        IsAdmissibleBPlus I Λ B Bplus → ∀ (L : ℝ) (Y : Op d q Λ),
        L₂ ≤ L → 1 ≤ B.card → (B.card : ℝ) ≤ L → hsNorm Y = 1 →
        ckgDirichletOn hB (inducedHam I Λ) Y ≤ Real.exp (-(L ^ 6)) →
        let D := inducedHam I Λ
        let ν := Y * Yᴴ
        let ε := Real.exp (-(L ^ 4))
        let ρ := ((1 - 2 * ε : ℝ) : ℂ) • ν +
          (ε : ℂ) • twirlOp Bplus ν +
          ((ε / ((2 : ℝ) ^ (q * Λ.card)) : ℝ) : ℂ) • (1 : Op d q Λ)
        ∀ w : B → Fin (4 ^ q),
          let U := pauliWordOp hB w
          let X := filteredWord D hB w L
          opNorm (X - U) ≤ 4 * C_tail * (B.card : ℝ) * Real.exp (-c₁ * L) ∧
          (∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → opNorm (alphaConj D z X) ≤ Real.exp (3 * L ^ 2)) ∧
          (∀ v : ℝ, |v| ≤ L ^ 3 →
            trNorm (alphaConj D (Complex.I * (v : ℂ)) X * ρ -
              ρ * alphaConj D (1 + Complex.I * (v : ℂ)) X) ≤ Real.exp (-(1 / 4 : ℝ) * L ^ 4)) := by
  intro c₁ C_tail
  obtain ⟨L₁, hL1_ge1, hpt_all⟩ := ckgB_dirichlet_pointwise (d := d) (q := q) (r₀ := r₀) (J := J)
  have hc₁_pos : 0 < c₁ := inv_pos.mpr (by positivity)
  have hckg_pos : 0 < ckgFilterConst := by unfold ckgFilterConst; positivity
  have hCtail_pos : 0 < C_tail := by have := ckgLetterNorm_pos; positivity
  let L₂ : ℝ := max L₁ (max 20 (max (4 * (Real.log (2 * C_tail / c₁ + 1) + 4) / c₁)
    (4 * Real.log (4 * ckgLetterNorm + 16) + 20)))
  refine ⟨L₂, le_trans hL1_ge1 (le_max_left _ _), ?_⟩
  intro I Λ B Bplus hB hBp L Y hL _hB_pos hB_le hY hDir D ν ε ρ w U X
  have hL_geL1 : L₁ ≤ L := le_trans (le_max_left _ _) hL
  have hL_ge20 : 20 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL_ge1 : 1 ≤ L := by linarith only [hL_ge20]
  have hD : D.IsHermitian := inducedHam_isHermitian_21 I Λ
  have hJ_eq : max J 0 = J := max_eq_left I.hJ
  have hc₁_eq : (4 * J * ((1 + (2 * r₀ + 1) ^ d : ℕ) : ℝ) + 1)⁻¹ = c₁ := by simp [c₁, hJ_eq]
  obtain ⟨_, _, hρ_sub_ν⟩ := rho_sub_nu_trNorm_le hBp.2.1 hY (Real.exp_pos (-(L ^ 4)))
  -- Part 1: `opNorm (X - U) ≤ 4 * C_tail * B.card * exp(-c₁ * L)`.
  have h1_part : opNorm (X - U) ≤ 4 * C_tail * (B.card : ℝ) * Real.exp (-c₁ * L) := by
    let xs := B.attach.toList.map fun x => filteredLetter D (hB x.2) (w x) L
    let ys := B.attach.toList.map fun x => onSitePauli (hB x.2) (w x)
    have hX_eq : X = xs.prod := rfl
    have hU_eq : U = ys.prod := pauliWordOp_eq_list_prod hB w
    have hlen_xs : xs.length = B.card := by simp [xs]
    have hlen_eq : xs.length = ys.length := by simp [xs, ys]
    let δ_let : ℝ := C_tail * Real.exp (-c₁ * L)
    have hδ_let_nn : 0 ≤ δ_let := by positivity
    have hdiff_i : ∀ i (hi : i < xs.length), opNorm (xs[i] - ys[i]'(hlen_eq ▸ hi)) ≤ δ_let := by
      intro i hi
      simp only [xs, ys, List.getElem_map]
      have h := opNorm_filteredLetter_sub_pauli_le I Λ (hB (B.attach.toList[i]'(by simpa [xs] using hi)).2)
        (w (B.attach.toList[i]'(by simpa [xs] using hi))) (by linarith only [hL_ge1])
      simpa only [hc₁_eq] using h
    have hx_bd : ∀ a ∈ xs, opNorm a ≤ 1 + δ_let := by
      intro a ha
      rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
      have hsub := opNorm_filteredLetter_sub_pauli_le I Λ (hB x.2) (w x) (by linarith only [hL_ge1])
      simp only [hc₁_eq] at hsub
      have htri := norm_add_le (filteredLetter D (hB x.2) (w x) L - onSitePauli (hB x.2) (w x))
        (onSitePauli (hB x.2) (w x))
      rw [sub_add_cancel] at htri
      have hp := opNorm_onSitePauli_le_one (hB x.2) (w x)
      unfold opNorm at hsub hp ⊢; linarith only [htri, hsub, hp]
    have hy_bd : ∀ b ∈ ys, opNorm b ≤ 1 := by
      intro b hb
      rcases List.mem_map.mp hb with ⟨x, _, rfl⟩
      exact opNorm_onSitePauli_le_one (hB x.2) (w x)
    have htele := opNorm_list_prod_sub_le xs ys hlen_eq (by linarith only [hδ_let_nn]) le_rfl
      hδ_let_nn hx_bd hy_bd hdiff_i
    rw [max_eq_left (by linarith only [hδ_let_nn]), hlen_xs] at htele
    have hpow_le4 : (1 + δ_let) ^ B.card ≤ 4 := by
      have h1 : 1 + δ_let ≤ Real.exp δ_let := by linarith only [Real.add_one_le_exp δ_let]
      have h2 : (1 + δ_let) ^ B.card ≤ Real.exp ((B.card : ℝ) * δ_let) := by
        calc (1 + δ_let) ^ B.card ≤ (Real.exp δ_let) ^ B.card :=
              pow_le_pow_left₀ (by linarith only [hδ_let_nn]) h1 B.card
          _ = Real.exp ((B.card : ℝ) * δ_let) := by rw [← Real.exp_nat_mul]
      have hbd1 : (B.card : ℝ) * δ_let ≤ 1 := by
        have hL_c1 : 4 * (Real.log (2 * C_tail / c₁ + 1) + 4) / c₁ ≤ L :=
          le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hL
        have hc1L : 4 * (Real.log (2 * C_tail / c₁ + 1) + 4) ≤ c₁ * L := by
          have := mul_le_mul_of_nonneg_left hL_c1 hc₁_pos.le
          rwa [mul_div_cancel₀ _ hc₁_pos.ne'] at this
        have hlog_nn : 0 ≤ Real.log (2 * C_tail / c₁ + 1) := by
          have hpos : (0 : ℝ) < 2 * C_tail / c₁ := by positivity
          exact Real.log_nonneg (by linarith only [hpos])
        have hC_exp : 2 * C_tail / c₁ ≤ Real.exp (c₁ * L / 2) := by
          have hlog : Real.log (2 * C_tail / c₁ + 1) ≤ c₁ * L / 2 := by linarith only [hc1L, hlog_nn]
          calc 2 * C_tail / c₁ ≤ 2 * C_tail / c₁ + 1 := by linarith
            _ = Real.exp (Real.log (2 * C_tail / c₁ + 1)) := (Real.exp_log (by positivity)).symm
            _ ≤ Real.exp (c₁ * L / 2) := Real.exp_le_exp.mpr hlog
        have hlin : c₁ * L / 2 ≤ Real.exp (c₁ * L / 2) := by
          linarith only [Real.add_one_le_exp (c₁ * L / 2)]
        have hmul_eq : L * C_tail * Real.exp (-c₁ * L) =
            (2 * C_tail / c₁) * (c₁ * L / 2) * Real.exp (-c₁ * L) := by
          field_simp [hc₁_pos.ne']
        have hL_bd : L * δ_let ≤ 1 := by
          dsimp only [δ_let]
          rw [← mul_assoc, hmul_eq]
          calc (2 * C_tail / c₁) * (c₁ * L / 2) * Real.exp (-c₁ * L)
              ≤ Real.exp (c₁ * L / 2) * Real.exp (c₁ * L / 2) * Real.exp (-c₁ * L) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hC_exp hlin (by positivity) (Real.exp_pos _).le) (Real.exp_pos _).le
            _ = Real.exp (c₁ * L / 2 + c₁ * L / 2 + -c₁ * L) := by
                rw [← Real.exp_add, ← Real.exp_add]
            _ = 1 := by rw [show c₁ * L / 2 + c₁ * L / 2 + -c₁ * L = 0 by ring, Real.exp_zero]
        exact (mul_le_mul_of_nonneg_right hB_le hδ_let_nn).trans hL_bd
      have he1 : Real.exp 1 ≤ 4 := by
        have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
          linarith only [Real.add_one_le_exp (-1 / 2 : ℝ)]
        have he_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          rw [show (1 / 2 : ℝ) = -(-1 / 2 : ℝ) by ring, Real.exp_neg]
          rw [inv_le_comm₀ (Real.exp_pos _) zero_lt_two]
          linarith only [hhalf]
        have heq : Real.exp (1 : ℝ) = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
          rw [← Real.exp_add]; norm_num
        rw [heq]; nlinarith only [he_half, Real.exp_pos (1 / 2 : ℝ)]
      exact h2.trans ((Real.exp_le_exp.mpr hbd1).trans he1)
    rw [hX_eq, hU_eq]
    calc opNorm (xs.prod - ys.prod)
        ≤ (B.card : ℝ) * (1 + δ_let) ^ B.card * δ_let := htele
      _ ≤ (B.card : ℝ) * 4 * δ_let :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le4 (Nat.cast_nonneg _)) hδ_let_nn
      _ = 4 * C_tail * (B.card : ℝ) * Real.exp (-c₁ * L) := by dsimp only [δ_let]; ring
  -- Part 2: Strip norm bound `opNorm (alphaConj D z X) ≤ Real.exp (3 * L ^ 2)` for `0 ≤ z.re ≤ 1`.
  have h2_part : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → opNorm (alphaConj D z X) ≤ Real.exp (3 * L ^ 2) :=
    fun z hz0 hz1 => filteredWord_strip_norm_le I Λ B hB hL_ge20 hB_le w hz0 hz1
  -- Part 3: Boundary jump bound `trNorm (α_{iv}(X) ρ - ρ α_{1+iv}(X)) ≤ exp(-(1/4) L^4)` for `|v| ≤ L^3`.
  have h3_part : ∀ v : ℝ, |v| ≤ L ^ 3 →
      trNorm (alphaConj D (Complex.I * (v : ℂ)) X * ρ -
        ρ * alphaConj D (1 + Complex.I * (v : ℂ)) X) ≤ Real.exp (-(1 / 4 : ℝ) * L ^ 4) := by
    intro v hv
    let as := B.attach.toList.map fun x =>
      alphaConj D (Complex.I * (v : ℂ)) (filteredLetter D (hB x.2) (w x) L)
    let bs := B.attach.toList.map fun x =>
      alphaConj D (1 + Complex.I * (v : ℂ)) (filteredLetter D (hB x.2) (w x) L)
    have hXa : alphaConj D (Complex.I * (v : ℂ)) X = as.prod := by
      dsimp only [X, filteredWord, as]; rw [alphaConj_list_prod hD, List.map_map]; rfl
    have hXb : alphaConj D (1 + Complex.I * (v : ℂ)) X = bs.prod := by
      dsimp only [X, filteredWord, bs]; rw [alphaConj_list_prod hD, List.map_map]; rfl
    have hlen_as : as.length = B.card := by simp [as]
    have hlen_eq : as.length = bs.length := by simp [as, bs]
    let δ_ν : ℝ := 4 * ckgLetterNorm * L * Real.exp (L + 1) * Real.exp (-(1 / 2 : ℝ) * L ^ 4)
    have hδ_ν_nn : 0 ≤ δ_ν := by have := ckgLetterNorm_pos; positivity
    have hcomm_ν : trNorm (alphaConj D (Complex.I * (v : ℂ)) X * ν -
        ν * alphaConj D (1 + Complex.I * (v : ℂ)) X) ≤
        (B.card : ℝ) * Real.exp (3 * L ^ 2) * δ_ν := by
      rw [hXa, hXb]
      have htele := trNorm_list_prod_comm_le as bs ν hlen_eq
        (M := Real.exp (2 * L + 1)) (Real.one_le_exp (by linarith only [hL_ge1]))
        hδ_ν_nn
        (fun a ha => by
          rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
          exact opNorm_alphaConj_filteredLetter_le I Λ (hB x.2) (w x) hL_ge1
            (w := Complex.I * (v : ℂ)) (by rw [Complex.mul_re]; simp) (by rw [Complex.mul_re]; simp))
        (fun b hb => by
          rcases List.mem_map.mp hb with ⟨x, _, rfl⟩
          exact opNorm_alphaConj_filteredLetter_le I Λ (hB x.2) (w x) hL_ge1
            (w := 1 + Complex.I * (v : ℂ))
            (by rw [Complex.add_re, Complex.mul_re]; simp)
            (by rw [Complex.add_re, Complex.mul_re]; simp))
        (fun i hi => by
          simp only [as, bs, List.getElem_map]
          let x := B.attach.toList[i]'(by simpa [as] using hi)
          exact trNorm_filteredLetter_comm_nu_le I Λ B hB hL_ge1 Y hY x.2 (w x)
            (fun hu z hz => hpt_all I Λ B hB L Y hL_geL1 hY hDir x.1 x.2 (w x) hu v z hv hz))
      rw [hlen_as, ← Real.exp_nat_mul] at htele
      refine htele.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hB_le, hL_ge20]))
          (Nat.cast_nonneg _)) hδ_ν_nn)
    -- Replace `ν` by `ρ` at cost `2 * exp(3 L^2) * trNorm (ρ - ν) ≤ 8 * exp(3 L^2) * exp(-L^4)`
    have hsplit : alphaConj D (Complex.I * (v : ℂ)) X * ρ - ρ * alphaConj D (1 + Complex.I * (v : ℂ)) X =
        (alphaConj D (Complex.I * (v : ℂ)) X * ν - ν * alphaConj D (1 + Complex.I * (v : ℂ)) X) +
        (alphaConj D (Complex.I * (v : ℂ)) X * (ρ - ν) - (ρ - ν) * alphaConj D (1 + Complex.I * (v : ℂ)) X) := by
      rw [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hsplit]
    have ht1 := trNorm_add_le
      (alphaConj D (Complex.I * (v : ℂ)) X * ν - ν * alphaConj D (1 + Complex.I * (v : ℂ)) X)
      (alphaConj D (Complex.I * (v : ℂ)) X * (ρ - ν) - (ρ - ν) * alphaConj D (1 + Complex.I * (v : ℂ)) X)
    have ht2 : trNorm (alphaConj D (Complex.I * (v : ℂ)) X * (ρ - ν) -
        (ρ - ν) * alphaConj D (1 + Complex.I * (v : ℂ)) X) ≤ 8 * Real.exp (3 * L ^ 2) * ε := by
      have hs := trNorm_add_le (alphaConj D (Complex.I * (v : ℂ)) X * (ρ - ν))
        (-((ρ - ν) * alphaConj D (1 + Complex.I * (v : ℂ)) X))
      have hneg : trNorm (-((ρ - ν) * alphaConj D (1 + Complex.I * (v : ℂ)) X)) =
          trNorm ((ρ - ν) * alphaConj D (1 + Complex.I * (v : ℂ)) X) := by
        simpa using trNorm_smul (-1 : ℂ) ((ρ - ν) * alphaConj D (1 + Complex.I * (v : ℂ)) X)
      rw [sub_eq_add_neg]
      have hm1 : trNorm (alphaConj D (Complex.I * (v : ℂ)) X * (ρ - ν)) ≤ Real.exp (3 * L ^ 2) * (4 * ε) :=
        (trNorm_mul_le_opNorm_mul_trNorm_21 _ _).trans
          (mul_le_mul (h2_part _ (by simp) (by simp)) hρ_sub_ν (trNorm_nonneg _) (Real.exp_pos _).le)
      have hm2 : trNorm ((ρ - ν) * alphaConj D (1 + Complex.I * (v : ℂ)) X) ≤ (4 * ε) * Real.exp (3 * L ^ 2) :=
        (trNorm_mul_le_trNorm_mul_opNorm_21 _ _).trans
          (mul_le_mul hρ_sub_ν (h2_part _ (by simp) (by simp)) (norm_nonneg _) (by positivity))
      linarith only [hs, hneg, hm1, hm2]
    have hlog_ckg : Real.log (4 * ckgLetterNorm + 16) ≤ L / 4 := by
      have h1 : 4 * Real.log (4 * ckgLetterNorm + 16) + 20 ≤ L₂ :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
      linarith only [h1, hL]
    have hckg_exp : 4 * ckgLetterNorm + 8 ≤ Real.exp (L / 4) := by
      have h1 : 4 * ckgLetterNorm + 8 ≤ 4 * ckgLetterNorm + 16 := by linarith
      have h2 : 4 * ckgLetterNorm + 16 = Real.exp (Real.log (4 * ckgLetterNorm + 16)) :=
        (Real.exp_log (by have := ckgLetterNorm_pos; linarith)).symm
      rw [h2] at h1
      exact h1.trans (Real.exp_le_exp.mpr hlog_ckg)
    have hL2_exp : L ^ 2 ≤ Real.exp (2 * L) := by
      have h1 : L ≤ Real.exp L := by linarith only [Real.add_one_le_exp L]
      have h2 := pow_le_pow_left₀ (by linarith only [hL_ge1]) h1 2
      rw [sq (Real.exp L), ← Real.exp_add, show L + L = 2 * L by ring] at h2
      exact h2
    have hcomb1 : (B.card : ℝ) * Real.exp (3 * L ^ 2) * δ_ν ≤
        (1 / 2 : ℝ) * Real.exp (-(1 / 4 : ℝ) * L ^ 4) := by
      dsimp only [δ_ν]
      have hBL : (B.card : ℝ) * L ≤ L ^ 2 := by nlinarith only [hB_le, hL_ge1]
      have hckg1 : 4 * ckgLetterNorm ≤ Real.exp (L / 4) := by linarith only [hckg_exp]
      have hexp_arg : 3 * L ^ 2 + (L / 4) + (2 * L) + (L + 1) - (1 / 2 : ℝ) * L ^ 4 ≤
          -(1 / 4 : ℝ) * L ^ 4 - 1 := by
        have hL2 : 400 ≤ L ^ 2 := by nlinarith only [hL_ge20]
        have hL4 : 400 * L ^ 2 ≤ L ^ 4 := by nlinarith only [hL2]
        nlinarith only [hL_ge20, hL2, hL4]
      have he1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos 1)]
        linarith only [Real.add_one_le_exp (1 : ℝ)]
      calc (B.card : ℝ) * Real.exp (3 * L ^ 2) *
            (4 * ckgLetterNorm * L * Real.exp (L + 1) * Real.exp (-(1 / 2 : ℝ) * L ^ 4))
          = ((B.card : ℝ) * L) * (4 * ckgLetterNorm) * Real.exp (3 * L ^ 2) *
              Real.exp (L + 1) * Real.exp (-(1 / 2 : ℝ) * L ^ 4) := by ring
        _ ≤ Real.exp (2 * L) * Real.exp (L / 4) * Real.exp (3 * L ^ 2) *
              Real.exp (L + 1) * Real.exp (-(1 / 2 : ℝ) * L ^ 4) := by
            have h1 := mul_le_mul (hBL.trans hL2_exp) hckg1 (by have := ckgLetterNorm_pos; positivity) (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = Real.exp (3 * L ^ 2 + (L / 4) + (2 * L) + (L + 1) - (1 / 2 : ℝ) * L ^ 4) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(1 / 4 : ℝ) * L ^ 4 - 1) := Real.exp_le_exp.mpr hexp_arg
        _ = Real.exp (-1 : ℝ) * Real.exp (-(1 / 4 : ℝ) * L ^ 4) := by
            rw [sub_eq_add_neg, Real.exp_add, mul_comm]
        _ ≤ (1 / 2 : ℝ) * Real.exp (-(1 / 4 : ℝ) * L ^ 4) :=
            mul_le_mul_of_nonneg_right he1 (Real.exp_pos _).le
    have hcomb2 : 8 * Real.exp (3 * L ^ 2) * ε ≤ (1 / 2 : ℝ) * Real.exp (-(1 / 4 : ℝ) * L ^ 4) := by
      have h8 : (8 : ℝ) ≤ Real.exp (L / 4) := by
        have hpos := ckgLetterNorm_pos
        linarith only [hckg_exp, hpos]
      have hexp_arg : 3 * L ^ 2 + L / 4 - L ^ 4 ≤ -(1 / 4 : ℝ) * L ^ 4 - 1 := by
        have hL2 : 400 ≤ L ^ 2 := by nlinarith only [hL_ge20]
        have hL4 : 400 * L ^ 2 ≤ L ^ 4 := by nlinarith only [hL2]
        nlinarith only [hL_ge20, hL2, hL4]
      have he1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos 1)]
        linarith only [Real.add_one_le_exp (1 : ℝ)]
      calc 8 * Real.exp (3 * L ^ 2) * ε
          ≤ Real.exp (L / 4) * Real.exp (3 * L ^ 2) * Real.exp (-(L ^ 4)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = Real.exp (3 * L ^ 2 + L / 4 - L ^ 4) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(1 / 4 : ℝ) * L ^ 4 - 1) := Real.exp_le_exp.mpr hexp_arg
        _ = Real.exp (-1 : ℝ) * Real.exp (-(1 / 4 : ℝ) * L ^ 4) := by
            rw [sub_eq_add_neg, Real.exp_add, mul_comm]
        _ ≤ (1 / 2 : ℝ) * Real.exp (-(1 / 4 : ℝ) * L ^ 4) :=
            mul_le_mul_of_nonneg_right he1 (Real.exp_pos _).le
    linarith only [ht1, hcomm_ν, ht2, hcomb1, hcomb2]
  exact ⟨h1_part, h2_part, h3_part⟩

end FilteredWordTelescoping

/-! ### Section 2: Regularized state `ρ` order bounds and `ad_{log ρ}^j` tail bounds `(eq:statictails)` -/

section LogRhoTails

/-- Elementary tail bound for `k ≥ 1`: if `k ≤ Λ₀ ≤ |s|`, then
`|s|^k ≤ Λ₀^k * exp(-Λ₀) * (exp s + exp (-s))`. -/
lemma pow_mul_exp_neg_tail {k : ℕ} (hk : 1 ≤ k) {Λ₀ s : ℝ} (hΛ : (k : ℝ) ≤ Λ₀) (hs : Λ₀ ≤ |s|) :
    |s| ^ k ≤ Λ₀ ^ k * Real.exp (-Λ₀) * (Real.exp s + Real.exp (-s)) := by
  let f (x : ℝ) : ℝ := x ^ k * Real.exp (-x)
  have hderiv : ∀ x : ℝ, HasDerivAt f (x ^ (k - 1) * ((k : ℝ) - x) * Real.exp (-x)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => t ^ k) ((k : ℝ) * x ^ (k - 1)) x := hasDerivAt_pow k x
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_id x).neg.exp
    have h3 := h1.mul h2
    convert h3 using 1
    have hpow : x ^ k = x ^ (k - 1) * x := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [hpow]; ring
  have hanti : AntitoneOn f (Set.Ici (k : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici (k : ℝ))
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hderiv x).deriv]
    have hkx : (k : ℝ) < x := Set.mem_Ioi.mp hx
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hx_nn : 0 ≤ x := by linarith only [hkx, hk_nn]
    have hsub : (k : ℝ) - x ≤ 0 := by linarith only [hkx]
    have h1 : x ^ (k - 1) * ((k : ℝ) - x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hx_nn _) hsub
    exact mul_nonpos_of_nonpos_of_nonneg h1 (Real.exp_pos _).le
  have hfle : f |s| ≤ f Λ₀ := hanti hΛ (hΛ.trans hs) hs
  have hexp_abs : Real.exp |s| ≤ Real.exp s + Real.exp (-s) := by
    by_cases h : 0 ≤ s
    · rw [abs_of_nonneg h]; linarith only [Real.exp_pos (-s)]
    · rw [abs_of_neg (not_le.mp h)]; linarith only [Real.exp_pos s]
  have hΛ_nn : 0 ≤ Λ₀ := le_trans (Nat.cast_nonneg k) hΛ
  calc |s| ^ k = f |s| * Real.exp |s| := by
        dsimp only [f]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ f Λ₀ * (Real.exp s + Real.exp (-s)) :=
        mul_le_mul hfle hexp_abs (Real.exp_pos _).le (by dsimp only [f]; positivity)

/-- Regularized state `ρ` is positive definite of trace `1` whenever `0 < ε ≤ 1/4`. -/
lemma rho_posDef_and_trace {d q : ℕ} {Λ Bplus : Finset (Site d)} (hBp : Bplus ⊆ Λ)
    {Y : Op d q Λ} (hY : hsNorm Y = 1) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) :
    let ν := Y * Yᴴ
    let ρ := ((1 - 2 * ε : ℝ) : ℂ) • ν +
      (ε : ℂ) • twirlOp Bplus ν +
      ((ε / ((2 : ℝ) ^ (q * Λ.card)) : ℝ) : ℂ) • (1 : Op d q Λ)
    ρ.PosDef ∧ ρ.trace = 1 := by
  intro ν ρ
  obtain ⟨hν_psd, hν_tr, _⟩ := rho_sub_nu_trNorm_le hBp hY hε_pos
  have h1 : (((1 - 2 * ε : ℝ) : ℂ) • ν).PosSemidef :=
    hν_psd.smul (Complex.zero_le_real.mpr (by linarith only [hε_le]))
  have h2 : ((ε : ℂ) • twirlOp Bplus ν).PosSemidef :=
    (twirlOp_posSemidef hBp hν_psd).smul (Complex.zero_le_real.mpr hε_pos.le)
  have h3 : (((ε / ((2 : ℝ) ^ (q * Λ.card)) : ℝ) : ℂ) • (1 : Op d q Λ)).PosDef :=
    Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr (by positivity))
  have hρ_pd : ρ.PosDef := by
    have hsum : (((1 - 2 * ε : ℝ) : ℂ) • ν + (ε : ℂ) • twirlOp Bplus ν).PosSemidef := h1.add h2
    have hadd := h3.add_posSemidef hsum
    rwa [add_comm] at hadd
  refine ⟨hρ_pd, ?_⟩
  dsimp only [ρ]
  rw [Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    hν_tr, twirlOp_trace hBp ν, hν_tr]
  have htr1 : (1 : Op d q Λ).trace = (((2 : ℝ) ^ (q * Λ.card) : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.one_apply, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_pi, Finset.prod_const, Fintype.card_fin, Fintype.card_coe,
      nsmul_eq_mul, mul_one]
    rw [← pow_mul]; push_cast; rfl
  rw [htr1, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  push_cast
  have hne : ((2 : ℂ) ^ (q * Λ.card)) ≠ 0 := by positivity
  field_simp [hne]; ring

lemma embedOp_comm_twirlOp {d q : ℕ} {Λ Bplus : Finset (Site d)} (hBp : Bplus ⊆ Λ)
    (Q₀ : Op d q Bplus) (A : Op d q Λ) :
    embedOp hBp Q₀ * twirlOp Bplus A = twirlOp Bplus A * embedOp hBp Q₀ := by
  unfold twirlOp
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  exact embedOp_comm_of_disjoint_21 hBp Finset.sdiff_subset disjoint_sdiff_self_right Q₀ _

/-- If `A.PosSemidef` and `Q * A = A * Q`, then `Q * A * Qᴴ ≤ (opNorm Q)^2 • A`. -/
lemma conj_le_opNorm_sq_smul_of_comm {n : Type*} [Fintype n] [DecidableEq n]
    {A Q : Matrix n n ℂ} (hA : A.PosSemidef) (hcomm : Q * A = A * Q) :
    Q * A * Qᴴ ≤ (((opNorm Q) ^ 2 : ℝ) : ℂ) • A := by
  let U : Matrix n n ℂ := hA.isHermitian.eigenvectorUnitary
  let a : n → ℝ := hA.isHermitian.eigenvalues
  have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.isHermitian.eigenvectorUnitary.property
  have hU2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.property
  have hspec : A = U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ := by
    simpa [U, a, Function.comp_def, Matrix.star_eq_conjTranspose] using hA.isHermitian.spectral_theorem
  let S : Matrix n n ℂ := cfc Real.sqrt A
  have hSH : S.IsHermitian := cfc_isHermitian_poly hA.isHermitian Real.sqrt
  have hS_sq : S * S = A := by
    dsimp only [S]
    rw [cfc_mul_cfc_poly hA.isHermitian]
    exact (cfc_congr_eig_poly hA.isHermitian fun i =>
      Real.mul_self_sqrt (hA.eigenvalues_nonneg i)).trans (cfc_id_eq_poly hA.isHermitian)
  have hQ_comm_S : Q * S = S * Q := by
    let B : Matrix n n ℂ := Uᴴ * Q * U
    have hB_comm : B * Matrix.diagonal (fun i => (a i : ℂ)) =
        Matrix.diagonal (fun i => (a i : ℂ)) * B := by
      have h1 : Uᴴ * (Q * A) * U = Uᴴ * (A * Q) * U := by rw [hcomm]
      have hL : Uᴴ * (Q * A) * U = B * Matrix.diagonal (fun i => (a i : ℂ)) := by
        conv_lhs => rw [hspec]
        calc Uᴴ * (Q * (U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ)) * U
            = (Uᴴ * Q * U) * Matrix.diagonal (fun i => (a i : ℂ)) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
          _ = B * Matrix.diagonal (fun i => (a i : ℂ)) := by rw [hU2, Matrix.mul_one]
      have hR : Uᴴ * (A * Q) * U = Matrix.diagonal (fun i => (a i : ℂ)) * B := by
        conv_lhs => rw [hspec]
        calc Uᴴ * (U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ * Q) * U
            = (Uᴴ * U) * Matrix.diagonal (fun i => (a i : ℂ)) * (Uᴴ * Q * U) := by simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun i => (a i : ℂ)) * B := by rw [hU2, Matrix.one_mul]
      rw [← hL, ← hR, h1]
    have hB_sqrt : B * Matrix.diagonal (fun i => (Real.sqrt (a i) : ℂ)) =
        Matrix.diagonal (fun i => (Real.sqrt (a i) : ℂ)) * B := by
      ext i j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases haij : a i = a j
      · rw [haij, mul_comm]
      · have h0 : B i j = 0 := by
          have hent := congr_fun (congr_fun hB_comm i) j
          simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hent
          have hsub : ((a j - a i : ℝ) : ℂ) * B i j = 0 := by
            push_cast; linear_combination hent
          have hne : ((a j - a i : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm haij))
          exact (mul_eq_zero.mp hsub).resolve_left hne
        simp [h0]
    have hS_spec : S = U * Matrix.diagonal (fun i => (Real.sqrt (a i) : ℂ)) * Uᴴ := by
      simpa [S, U, a] using cfc_eq_spectral_poly hA.isHermitian Real.sqrt
    have hQ_spec : Q = U * B * Uᴴ := by
      calc Q = 1 * Q * 1 := by simp
        _ = (U * Uᴴ) * Q * (U * Uᴴ) := by rw [hU1]
        _ = U * B * Uᴴ := by simp only [B, Matrix.mul_assoc]
    rw [hQ_spec, hS_spec]
    calc U * B * Uᴴ * (U * Matrix.diagonal (fun i => (Real.sqrt (a i) : ℂ)) * Uᴴ)
        = U * (B * (Uᴴ * U) * Matrix.diagonal (fun i => (Real.sqrt (a i) : ℂ))) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (B * Matrix.diagonal (fun i => (Real.sqrt (a i) : ℂ))) * Uᴴ := by rw [hU2, Matrix.mul_one]
      _ = U * (Matrix.diagonal (fun i => (Real.sqrt (a i) : ℂ)) * B) * Uᴴ := by rw [hB_sqrt]
      _ = U * (Matrix.diagonal (fun i => (Real.sqrt (a i) : ℂ)) * (Uᴴ * U) * B) * Uᴴ := by rw [hU2, Matrix.mul_one]
      _ = U * Matrix.diagonal (fun i => (Real.sqrt (a i) : ℂ)) * Uᴴ * (U * B * Uᴴ) := by simp only [Matrix.mul_assoc]
  have hfact : Q * A * Qᴴ = S * (Q * Qᴴ) * S := by
    rw [← hS_sq, ← Matrix.mul_assoc Q S S, hQ_comm_S, Matrix.mul_assoc, Matrix.mul_assoc]
    have h2 : S * Qᴴ = Qᴴ * S := by
      have h := congr_arg Matrix.conjTranspose hQ_comm_S
      rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hSH.eq] at h
    rw [h2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc S Q Qᴴ]
  rw [Matrix.le_iff, hfact, ← hS_sq]
  -- Show `((opNorm Q)^2 • (S * S) - S * (Q * Qᴴ) * S).PosSemidef` directly via `S * ((opNorm Q)^2 • 1 - Q * Qᴴ) * S`!
  have hmid : (((opNorm Q) ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - Q * Qᴴ |> Matrix.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    have hH : ((((opNorm Q) ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - Q * Qᴴ).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    refine ⟨hH, fun x => ?_⟩
    let v : EuclideanSpace ℂ n := WithLp.toLp 2 x
    have h1 : star x ⬝ᵥ ((((opNorm Q) ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - Q * Qᴴ) *ᵥ x =
        (((opNorm Q) ^ 2 * ‖v‖ ^ 2 - ‖Matrix.toEuclideanLin Qᴴ v‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
      have hv_norm : star x ⬝ᵥ x = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
        have hi := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
        rw [EuclideanSpace.inner_eq_star_dotProduct] at hi
        simpa [dotProduct, v, mul_comm] using hi
      have hQv : star x ⬝ᵥ (Q * Qᴴ) *ᵥ x = ((‖Matrix.toEuclideanLin Qᴴ v‖ ^ 2 : ℝ) : ℂ) := by
        have hi := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (Matrix.toEuclideanLin Qᴴ v)
        rw [EuclideanSpace.inner_eq_star_dotProduct] at hi
        simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow] at hi
        rw [← hi]
        simp only [dotProduct, Pi.star_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply, v]
        calc ∑ i : n, star (x i) * ∑ j : n, (∑ k : n, Q i k * star (Q j k)) * x j
            = ∑ i : n, ∑ j : n, ∑ k : n, star (x i) * (Q i k * star (Q j k) * x j) := by
                simp_rw [Finset.sum_mul, Finset.mul_sum]
          _ = ∑ i : n, ∑ k : n, ∑ j : n, star (x i) * (Q i k * star (Q j k) * x j) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ k : n, ∑ i : n, ∑ j : n, star (x i) * (Q i k * star (Q j k) * x j) :=
                Finset.sum_comm
          _ = ∑ k : n, ∑ i : n, ∑ j : n, (star (Q j k) * x j) * (Q i k * star (x i)) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => by ring
          _ = ∑ k : n, (∑ j : n, star (Q j k) * x j) * star (∑ i : n, star (Q i k) * x i) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [star_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by simp only [star_mul', star_star]
      rw [hv_norm, hQv]; push_cast; ring
    rw [h1, Complex.zero_le_real]
    have hQh_norm : ‖(Matrix.toEuclideanLin Qᴴ).toContinuousLinearMap‖ = opNorm Q := by
      have h : ‖(Matrix.toEuclideanLin Qᴴ).toContinuousLinearMap‖ = ‖Qᴴ‖ := (Matrix.l2_opNorm_def Qᴴ).symm
      rw [h]; unfold opNorm; rw [show Qᴴ = star Q from rfl, norm_star]
    have hstep : ‖Matrix.toEuclideanLin Qᴴ v‖ ≤ opNorm Q * ‖v‖ := by
      have h := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin Qᴴ).toContinuousLinearMap v
      rwa [hQh_norm] at h
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hstep 2
    rw [mul_pow] at hsq
    linarith only [hsq]
  have heq : (((opNorm Q) ^ 2 : ℝ) : ℂ) • (S * S) - S * (Q * Qᴴ) * S =
      S * ((((opNorm Q) ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - Q * Qᴴ) * Sᴴ := by
    rw [hSH.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  rw [heq]
  exact hmid.mul_mul_conjTranspose_same S

/-- Operator order bound `Q * ρ * Qᴴ ≤ (2 * 4^{q |Bplus|} * ε⁻¹ * opNorm Q ^ 2) • ρ`
for any `Q = embedOp hBp Q₀` supported on `Bplus`. -/
lemma opOrder_conj_rho_le {d q : ℕ} {Λ Bplus : Finset (Site d)} (hBp : Bplus ⊆ Λ)
    {Y : Op d q Λ} (hY : hsNorm Y = 1) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4)
    (Q₀ : Op d q Bplus) :
    let ν := Y * Yᴴ
    let ρ := ((1 - 2 * ε : ℝ) : ℂ) • ν +
      (ε : ℂ) • twirlOp Bplus ν +
      ((ε / ((2 : ℝ) ^ (q * Λ.card)) : ℝ) : ℂ) • (1 : Op d q Λ)
    let Q := embedOp hBp Q₀
    let K_ρ : ℝ := 2 * (4 : ℝ) ^ (q * Bplus.card) * ε⁻¹
    Q * ρ * Qᴴ ≤ ((K_ρ * (opNorm Q) ^ 2 : ℝ) : ℂ) • ρ := by
  intro ν ρ Q K_ρ
  obtain ⟨hν_psd, _, _⟩ := rho_sub_nu_trNorm_le hBp hY hε_pos
  have htw_psd : (twirlOp Bplus ν).PosSemidef := twirlOp_posSemidef hBp hν_psd
  have hQ_comm_tw : Q * twirlOp Bplus ν = twirlOp Bplus ν * Q := embedOp_comm_twirlOp hBp Q₀ ν
  have hQ_comm_1 : Q * (1 : Op d q Λ) = (1 : Op d q Λ) * Q := by simp
  have h1_ord : ν ≤ (((4 : ℝ) ^ (q * Bplus.card) : ℝ) : ℂ) • twirlOp Bplus ν :=
    twirlOp_order_le hBp hν_psd
  have hconj_mono : ∀ {A B : Op d q Λ}, A ≤ B → Q * A * Qᴴ ≤ Q * B * Qᴴ := by
    intro A B hAB
    rw [Matrix.le_iff] at hAB ⊢
    have heq : Q * B * Qᴴ - Q * A * Qᴴ = Q * (B - A) * Qᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [heq]; exact hAB.mul_mul_conjTranspose_same Q
  have hQν : Q * ν * Qᴴ ≤ (((4 : ℝ) ^ (q * Bplus.card) * (opNorm Q) ^ 2 : ℝ) : ℂ) • twirlOp Bplus ν := by
    have h1 := hconj_mono h1_ord
    rw [Matrix.mul_smul, Matrix.smul_mul] at h1
    have h2 := conj_le_opNorm_sq_smul_of_comm htw_psd hQ_comm_tw
    have h3 : (((4 : ℝ) ^ (q * Bplus.card) : ℝ) : ℂ) • (Q * twirlOp Bplus ν * Qᴴ) ≤
        (((4 : ℝ) ^ (q * Bplus.card) : ℝ) : ℂ) • ((((opNorm Q) ^ 2 : ℝ) : ℂ) • twirlOp Bplus ν) := by
      rw [Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.mp h2).smul (by positivity)
    rw [smul_smul, ← Complex.ofReal_mul] at h3
    exact h1.trans h3
  have hQtw : Q * twirlOp Bplus ν * Qᴴ ≤ (((opNorm Q) ^ 2 : ℝ) : ℂ) • twirlOp Bplus ν :=
    conj_le_opNorm_sq_smul_of_comm htw_psd hQ_comm_tw
  have hQ1 : Q * (1 : Op d q Λ) * Qᴴ ≤ (((opNorm Q) ^ 2 : ℝ) : ℂ) • (1 : Op d q Λ) :=
    conj_le_opNorm_sq_smul_of_comm Matrix.PosSemidef.one hQ_comm_1
  -- Combine the 3 terms of `Q * ρ * Qᴴ`:
  have hexp : Q * ρ * Qᴴ =
      ((1 - 2 * ε : ℝ) : ℂ) • (Q * ν * Qᴴ) +
      (ε : ℂ) • (Q * twirlOp Bplus ν * Qᴴ) +
      ((ε / ((2 : ℝ) ^ (q * Λ.card)) : ℝ) : ℂ) • (Q * (1 : Op d q Λ) * Qᴴ) := by
    dsimp only [ρ]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hexp]
  have hsmul_le : ∀ {c : ℝ} {A B : Op d q Λ}, 0 ≤ c → A ≤ B → (c : ℂ) • A ≤ (c : ℂ) • B := by
    intro c A B hc hAB; rw [Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.mp hAB).smul (Complex.zero_le_real.mpr hc)
  have hadd_le : ∀ {A₁ B₁ A₂ B₂ : Op d q Λ}, A₁ ≤ B₁ → A₂ ≤ B₂ → A₁ + A₂ ≤ B₁ + B₂ := by
    intro A₁ B₁ A₂ B₂ h1 h2
    rw [Matrix.le_iff] at h1 h2 ⊢
    have : (B₁ + B₂) - (A₁ + A₂) = (B₁ - A₁) + (B₂ - A₂) := by abel
    rw [this]; exact h1.add h2
  have hstep1 := hadd_le
    (hadd_le (hsmul_le (c := 1 - 2 * ε) (by linarith only [hε_le]) hQν)
      (hsmul_le (c := ε) hε_pos.le hQtw))
    (hsmul_le (c := ε / ((2 : ℝ) ^ (q * Λ.card))) (by positivity) hQ1)
  have h4ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ (q * Bplus.card) := one_le_pow₀ (by norm_num)
  have hK_ge1 : (1 : ℝ) ≤ K_ρ := by
    dsimp only [K_ρ]
    have hε_inv : (4 : ℝ) ≤ ε⁻¹ := by
      rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 4) hε_pos]; linarith only [hε_le]
    nlinarith only [h4ge1, hε_inv]
  have hcoeff_tw : (1 - 2 * ε) * ((4 : ℝ) ^ (q * Bplus.card) * (opNorm Q) ^ 2) + ε * (opNorm Q) ^ 2 ≤
      (K_ρ * (opNorm Q) ^ 2) * ε := by
    have hKε : K_ρ * ε = 2 * (4 : ℝ) ^ (q * Bplus.card) := by
      dsimp only [K_ρ]; field_simp [hε_pos.ne']
    have hq2 : 0 ≤ (opNorm Q) ^ 2 := sq_nonneg _
    have h1 : (1 - 2 * ε) * (4 : ℝ) ^ (q * Bplus.card) + ε ≤ 2 * (4 : ℝ) ^ (q * Bplus.card) := by
      nlinarith only [h4ge1, hε_pos, hε_le]
    nlinarith only [h1, hKε, hq2]
  have hstep2 :
      ((1 - 2 * ε : ℝ) : ℂ) • ((((4 : ℝ) ^ (q * Bplus.card) * (opNorm Q) ^ 2 : ℝ) : ℂ) • twirlOp Bplus ν) +
      (ε : ℂ) • ((((opNorm Q) ^ 2 : ℝ) : ℂ) • twirlOp Bplus ν) +
      ((ε / ((2 : ℝ) ^ (q * Λ.card)) : ℝ) : ℂ) • ((((opNorm Q) ^ 2 : ℝ) : ℂ) • (1 : Op d q Λ)) ≤
      ((K_ρ * (opNorm Q) ^ 2 : ℝ) : ℂ) • ρ := by
    rw [Matrix.le_iff]
    have hdiff : ((K_ρ * (opNorm Q) ^ 2 : ℝ) : ℂ) • ρ -
        (((1 - 2 * ε : ℝ) : ℂ) • ((((4 : ℝ) ^ (q * Bplus.card) * (opNorm Q) ^ 2 : ℝ) : ℂ) • twirlOp Bplus ν) +
         (ε : ℂ) • ((((opNorm Q) ^ 2 : ℝ) : ℂ) • twirlOp Bplus ν) +
         ((ε / ((2 : ℝ) ^ (q * Λ.card)) : ℝ) : ℂ) • ((((opNorm Q) ^ 2 : ℝ) : ℂ) • (1 : Op d q Λ))) =
        ((((K_ρ * (opNorm Q) ^ 2) * (1 - 2 * ε) : ℝ) : ℂ) • ν) +
        (((((K_ρ * (opNorm Q) ^ 2) * ε - ((1 - 2 * ε) * ((4 : ℝ) ^ (q * Bplus.card) * (opNorm Q) ^ 2) +
            ε * (opNorm Q) ^ 2) : ℝ) : ℂ) • twirlOp Bplus ν)) +
        ((((((K_ρ - 1) * (opNorm Q) ^ 2) * (ε / ((2 : ℝ) ^ (q * Λ.card))) : ℝ) : ℂ) • (1 : Op d q Λ))) := by
      dsimp only [ρ]
      simp only [smul_add, smul_smul]
      ext a b
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [hdiff]
    refine ((hν_psd.smul (Complex.zero_le_real.mpr (by
        have hK0 : 0 ≤ K_ρ := by linarith only [hK_ge1]
        have h12 : 0 ≤ 1 - 2 * ε := by linarith only [hε_le]
        positivity))).add
      (htw_psd.smul (Complex.zero_le_real.mpr (by linarith only [hcoeff_tw])))).add
      (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by
        have hKm : 0 ≤ K_ρ - 1 := by linarith only [hK_ge1]
        positivity)))
  exact hstep1.trans hstep2

/-- **`ad_{log ρ}^j` tail bound `(eq:statictails)`:**
for any positive definite state `ρ` (`ρ.trace = 1`) and any matrix `Q` obeying
`Q * ρ * Qᴴ ≤ (K * opNorm Q ^ 2) • ρ` (`1 ≤ K`), with `Λ₀ := max 4 (Real.log K)`:
for `j = 1, 2`, `trNorm ((adMat (matLog ρ))^[j] Q * ρ) ≤ 2 * Λ₀ ^ j * opNorm Q`. -/
lemma adMat_matLog_tail_bound_poly {n : Type*} [Fintype n] [DecidableEq n]
    {ρ Q : Matrix n n ℂ} (hρ_pos : ρ.PosDef) (hρ_tr : ρ.trace = 1)
    {K : ℝ} (hK : 1 ≤ K) (hord : Q * ρ * Qᴴ ≤ ((K * (opNorm Q) ^ 2 : ℝ) : ℂ) • ρ)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 2) :
    let Λ₀ : ℝ := max 4 (Real.log K)
    trNorm ((adMat (matLog ρ))^[j] Q * ρ) ≤ 2 * Λ₀ ^ j * opNorm Q := by
  intro Λ₀
  have hΛ4 : 4 ≤ Λ₀ := le_max_left _ _
  have hΛ_log : Real.log K ≤ Λ₀ := le_max_right _ _
  let U : Matrix n n ℂ := hρ_pos.isHermitian.eigenvectorUnitary
  let p : n → ℝ := hρ_pos.isHermitian.eigenvalues
  have hp_pos : ∀ i : n, 0 < p i := hρ_pos.eigenvalues_pos
  have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hρ_pos.isHermitian.eigenvectorUnitary.property
  have hU2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hρ_pos.isHermitian.eigenvectorUnitary.property
  let ρsqrt : Matrix n n ℂ := cfc Real.sqrt ρ
  let ρinvSqrt : Matrix n n ℂ := cfc (fun t : ℝ => (Real.sqrt t)⁻¹) ρ
  have hρsqrt_H : ρsqrt.IsHermitian := cfc_isHermitian_poly hρ_pos.isHermitian Real.sqrt
  have hρinvSqrt_H : ρinvSqrt.IsHermitian := cfc_isHermitian_poly hρ_pos.isHermitian _
  have hρsqrt_sq : ρsqrt * ρsqrt = ρ := by
    dsimp only [ρsqrt]; rw [cfc_mul_cfc_poly hρ_pos.isHermitian]
    exact (cfc_congr_eig_poly hρ_pos.isHermitian fun i =>
      Real.mul_self_sqrt (hp_pos i).le).trans (cfc_id_eq_poly hρ_pos.isHermitian)
  have hρ_cancel : ρinvSqrt * ρ * ρinvSqrt = 1 := by
    dsimp only [ρinvSqrt]
    have h1 : cfc (fun t : ℝ => (Real.sqrt t)⁻¹) ρ * ρ =
        cfc (fun t : ℝ => (Real.sqrt t)⁻¹ * t) ρ := by
      conv_lhs => arg 2; rw [← cfc_id_eq_poly hρ_pos.isHermitian]
      exact cfc_mul_cfc_poly hρ_pos.isHermitian _ _
    rw [h1, cfc_mul_cfc_poly hρ_pos.isHermitian]
    refine (cfc_congr_eig_poly hρ_pos.isHermitian fun i => ?_).trans (cfc_one_eq_poly hρ_pos.isHermitian)
    have hsq := Real.sq_sqrt (hp_pos i).le
    have hne : Real.sqrt (p i) ≠ 0 := (Real.sqrt_pos.mpr (hp_pos i)).ne'
    have hpi : hρ_pos.isHermitian.eigenvalues i = p i := rfl
    rw [hpi]; field_simp [hne]; exact hsq.symm
  -- Bound `opNorm (ρinvSqrt * Q * ρsqrt) ≤ √K * opNorm Q` from `hord`!
  have hop_conj : opNorm (ρinvSqrt * Q * ρsqrt) ≤ Real.sqrt K * opNorm Q := by
    have hM_le : (ρinvSqrt * Q * ρsqrt) * (ρinvSqrt * Q * ρsqrt)ᴴ ≤
        ((K * (opNorm Q) ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
      have hprod : (ρinvSqrt * Q * ρsqrt) * (ρinvSqrt * Q * ρsqrt)ᴴ =
          ρinvSqrt * (Q * ρ * Qᴴ) * ρinvSqrtᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hρsqrt_H.eq, hρinvSqrt_H.eq]
        calc ρinvSqrt * Q * ρsqrt * (ρsqrt * (Qᴴ * ρinvSqrt))
            = ρinvSqrt * (Q * (ρsqrt * ρsqrt) * Qᴴ) * ρinvSqrt := by simp only [Matrix.mul_assoc]
          _ = ρinvSqrt * (Q * ρ * Qᴴ) * ρinvSqrt := by rw [hρsqrt_sq]
      rw [hprod, Matrix.le_iff]
      have h1 : (((K * (opNorm Q) ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) -
          ρinvSqrt * (Q * ρ * Qᴴ) * ρinvSqrtᴴ) =
          ρinvSqrt * (((K * (opNorm Q) ^ 2 : ℝ) : ℂ) • ρ - Q * ρ * Qᴴ) * ρinvSqrtᴴ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hρinvSqrt_H.eq, hρ_cancel]
      rw [h1]
      exact (Matrix.le_iff.mp hord).mul_mul_conjTranspose_same ρinvSqrt
    -- For any `X`, `X * Xᴴ ≤ C • 1` implies `opNorm X ≤ √C`!
    have hX_le : opNorm (ρinvSqrt * Q * ρsqrt) ≤ Real.sqrt (K * (opNorm Q) ^ 2) := by
      let X := ρinvSqrt * Q * ρsqrt
      have hXh : opNorm Xᴴ ≤ Real.sqrt (K * (opNorm Q) ^ 2) := by
        unfold opNorm; rw [Matrix.l2_opNorm_def]
        refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
        have hsq : ‖Matrix.toEuclideanLin Xᴴ v‖ ^ 2 ≤ (Real.sqrt (K * (opNorm Q) ^ 2) * ‖v‖) ^ 2 := by
          have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp hM_le)).2 v.ofLp
          have hval : star v.ofLp ⬝ᵥ (((K * (opNorm Q) ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - X * Xᴴ) *ᵥ v.ofLp =
              ((K * (opNorm Q) ^ 2 * ‖v‖ ^ 2 - ‖Matrix.toEuclideanLin Xᴴ v‖ ^ 2 : ℝ) : ℂ) := by
            simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
              dotProduct_smul, smul_eq_mul]
            have hv_n : star v.ofLp ⬝ᵥ v.ofLp = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
              have hi := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
              rw [EuclideanSpace.inner_eq_star_dotProduct] at hi
              simpa [dotProduct, mul_comm] using hi
            have hXv : star v.ofLp ⬝ᵥ (X * Xᴴ) *ᵥ v.ofLp = ((‖Matrix.toEuclideanLin Xᴴ v‖ ^ 2 : ℝ) : ℂ) := by
              have hi := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (Matrix.toEuclideanLin Xᴴ v)
              rw [EuclideanSpace.inner_eq_star_dotProduct] at hi
              simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow] at hi
              rw [← hi]
              simp only [dotProduct, Pi.star_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
                Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply]
              calc ∑ i : n, star (v.ofLp i) * ∑ j : n, (∑ k : n, X i k * star (X j k)) * v.ofLp j
                  = ∑ i : n, ∑ j : n, ∑ k : n, star (v.ofLp i) * (X i k * star (X j k) * v.ofLp j) := by
                      simp_rw [Finset.sum_mul, Finset.mul_sum]
                _ = ∑ i : n, ∑ k : n, ∑ j : n, star (v.ofLp i) * (X i k * star (X j k) * v.ofLp j) :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ k : n, ∑ i : n, ∑ j : n, star (v.ofLp i) * (X i k * star (X j k) * v.ofLp j) :=
                      Finset.sum_comm
                _ = ∑ k : n, ∑ i : n, ∑ j : n, (star (X j k) * v.ofLp j) * (X i k * star (v.ofLp i)) :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                        Finset.sum_congr rfl fun _ _ => by ring
                _ = ∑ k : n, (∑ j : n, star (X j k) * v.ofLp j) * star (∑ i : n, star (X i k) * v.ofLp i) := by
                      refine Finset.sum_congr rfl fun k _ => ?_
                      rw [star_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
                      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by simp only [star_mul', star_star]
            rw [hv_n, hXv]; push_cast; ring
          rw [hval, Complex.zero_le_real] at hpsd
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          linarith only [hpsd]
        have hsqrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (norm_nonneg _),
          Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] at hsqrt
      have heq : opNorm X = opNorm Xᴴ := by
        unfold opNorm; rw [show Xᴴ = star X from rfl, norm_star]
      rw [heq]; exact hXh
    have hq_nn : 0 ≤ opNorm Q := norm_nonneg Q
    rw [Real.sqrt_mul (by linarith only [hK]), Real.sqrt_sq hq_nn] at hX_le
    exact hX_le
  -- Now work in the eigenbasis `U` of `ρ`!
  let Qhat : Matrix n n ℂ := Uᴴ * Q * U
  have hhs_ρsqrt : hsNorm ρsqrt = 1 := by
    have hsq : (hsNorm ρsqrt) ^ 2 = 1 := by
      unfold hsNorm; rw [Real.sq_sqrt, hρsqrt_H.eq, hρsqrt_sq, hρ_tr, Complex.one_re]
      rw [hρsqrt_H.eq, hρsqrt_sq, hρ_tr, Complex.one_re]; exact zero_le_one
    nlinarith only [hsq, hsNorm_nonneg_21 ρsqrt]
  -- Three moment bounds for `w i l := p l * ‖Qhat i l‖ ^ 2`:
  -- (0) `∑ i, ∑ l, p l * ‖Qhat i l‖ ^ 2 = (hsNorm (Q * ρsqrt)) ^ 2 ≤ (opNorm Q) ^ 2`
  -- (1) `∑ i, ∑ l, p i * ‖Qhat i l‖ ^ 2 = (hsNorm (ρsqrt * Q)) ^ 2 ≤ (opNorm Q) ^ 2`
  -- (-1) `∑ i, ∑ l, (p l ^ 2 / p i) * ‖Qhat i l‖ ^ 2 = (hsNorm (ρinvSqrt * Q * ρ)) ^ 2 ≤ K * (opNorm Q) ^ 2`
  have hhs_unitary : ∀ M : Matrix n n ℂ, hsNorm (U * M * Uᴴ) = hsNorm M := by
    intro M
    have hsq : (hsNorm (U * M * Uᴴ)) ^ 2 = (hsNorm M) ^ 2 := by
      have hre : ∀ X : Matrix n n ℂ, (hsNorm X) ^ 2 = (Xᴴ * X).trace.re := by
        intro X
        have h1 : (Xᴴ * X).trace.re = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp only [Complex.mul_re, RCLike.star_def, Complex.conj_re, Complex.conj_im]
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [hsNorm_sq_eq_sum_21, h1]
      rw [hre, hre, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      have htr : ((U * (Mᴴ * Uᴴ)) * (U * M * Uᴴ)).trace = (Mᴴ * M).trace := by
        calc (U * (Mᴴ * Uᴴ) * (U * M * Uᴴ)).trace
            = (U * (Mᴴ * (Uᴴ * U) * M) * Uᴴ).trace := by simp only [Matrix.mul_assoc]
          _ = (U * (Mᴴ * M) * Uᴴ).trace := by rw [hU2, Matrix.mul_one]
          _ = (Uᴴ * U * (Mᴴ * M)).trace := by rw [Matrix.trace_mul_cycle]
          _ = (Mᴴ * M).trace := by rw [hU2, Matrix.one_mul]
      rw [htr]
    nlinarith only [hsq, hsNorm_nonneg_21 (U * M * Uᴴ), hsNorm_nonneg_21 M]
  have hQ_spec : Q = U * Qhat * Uᴴ := by
    calc Q = 1 * Q * 1 := by simp
      _ = (U * Uᴴ) * Q * (U * Uᴴ) := by rw [hU1]
      _ = U * Qhat * Uᴴ := by simp only [Qhat, Matrix.mul_assoc]
  have hρ_spec : ρ = U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ := by
    simpa [U, p, Function.comp_def, Matrix.star_eq_conjTranspose] using hρ_pos.isHermitian.spectral_theorem
  have hρsqrt_spec : ρsqrt = U * Matrix.diagonal (fun i => (Real.sqrt (p i) : ℂ)) * Uᴴ := by
    simpa [ρsqrt, U, p] using cfc_eq_spectral_poly hρ_pos.isHermitian Real.sqrt
  have hρinv_spec : ρinvSqrt = U * Matrix.diagonal (fun i => ((Real.sqrt (p i))⁻¹ : ℂ)) * Uᴴ := by
    simpa [ρinvSqrt, U, p] using cfc_eq_spectral_poly hρ_pos.isHermitian (fun t : ℝ => (Real.sqrt t)⁻¹)
  have hm0 : ∑ i : n, ∑ l : n, p l * ‖Qhat i l‖ ^ 2 ≤ (opNorm Q) ^ 2 := by
    have heq : Q * ρsqrt = U * (Qhat * Matrix.diagonal (fun i => (Real.sqrt (p i) : ℂ))) * Uᴴ := by
      rw [hQ_spec, hρsqrt_spec]
      calc U * Qhat * Uᴴ * (U * Matrix.diagonal (fun i => (Real.sqrt (p i) : ℂ)) * Uᴴ)
          = U * (Qhat * (Uᴴ * U) * Matrix.diagonal (fun i => (Real.sqrt (p i) : ℂ))) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (Qhat * Matrix.diagonal (fun i => (Real.sqrt (p i) : ℂ))) * Uᴴ := by rw [hU2, Matrix.mul_one]
    have hhs : hsNorm (Q * ρsqrt) ≤ opNorm Q :=
      (hsNorm_mul_le_opNorm_mul_hsNorm_21 Q ρsqrt).trans (by rw [hhs_ρsqrt, mul_one])
    have hsq := pow_le_pow_left₀ (hsNorm_nonneg_21 _) hhs 2
    rw [heq, hhs_unitary, hsNorm_sq_eq_sum_21] at hsq
    refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_).trans_le hsq
    simp only [Matrix.mul_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hp_pos l).le, mul_comm]
  have hm1 : ∑ i : n, ∑ l : n, p i * ‖Qhat i l‖ ^ 2 ≤ (opNorm Q) ^ 2 := by
    have heq : ρsqrt * Q = U * (Matrix.diagonal (fun i => (Real.sqrt (p i) : ℂ)) * Qhat) * Uᴴ := by
      rw [hQ_spec, hρsqrt_spec]
      calc U * Matrix.diagonal (fun i => (Real.sqrt (p i) : ℂ)) * Uᴴ * (U * Qhat * Uᴴ)
          = U * (Matrix.diagonal (fun i => (Real.sqrt (p i) : ℂ)) * (Uᴴ * U) * Qhat) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => (Real.sqrt (p i) : ℂ)) * Qhat) * Uᴴ := by rw [hU2, Matrix.mul_one]
    have hhs : hsNorm (ρsqrt * Q) ≤ opNorm Q :=
      (hsNorm_mul_le_hsNorm_mul_opNorm_21 ρsqrt Q).trans (by rw [hhs_ρsqrt, one_mul])
    have hsq := pow_le_pow_left₀ (hsNorm_nonneg_21 _) hhs 2
    rw [heq, hhs_unitary, hsNorm_sq_eq_sum_21] at hsq
    refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_).trans_le hsq
    simp only [Matrix.diagonal_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hp_pos i).le]
  have hm_neg1 : ∑ i : n, ∑ l : n, (p l ^ 2 / p i) * ‖Qhat i l‖ ^ 2 ≤ K * (opNorm Q) ^ 2 := by
    have hprod : ρinvSqrt * Q * ρ = (ρinvSqrt * Q * ρsqrt) * ρsqrt := by
      simp only [← hρsqrt_sq, Matrix.mul_assoc]
    have hhs : hsNorm (ρinvSqrt * Q * ρ) ≤ Real.sqrt K * opNorm Q := by
      rw [hprod]
      exact (hsNorm_mul_le_opNorm_mul_hsNorm_21 _ ρsqrt).trans (by rw [hhs_ρsqrt, mul_one]; exact hop_conj)
    have hsq := pow_le_pow_left₀ (hsNorm_nonneg_21 _) hhs 2
    rw [mul_pow, Real.sq_sqrt (by linarith only [hK])] at hsq
    have heq : ρinvSqrt * Q * ρ =
        U * (Matrix.diagonal (fun i => ((Real.sqrt (p i))⁻¹ : ℂ)) * Qhat *
          Matrix.diagonal (fun l => (p l : ℂ))) * Uᴴ := by
      rw [hρinv_spec, hQ_spec, hρ_spec]
      calc U * Matrix.diagonal (fun i => ((Real.sqrt (p i))⁻¹ : ℂ)) * Uᴴ * (U * Qhat * Uᴴ) *
            (U * Matrix.diagonal (fun l => (p l : ℂ)) * Uᴴ)
          = U * (Matrix.diagonal (fun i => ((Real.sqrt (p i))⁻¹ : ℂ)) * (Uᴴ * U) * Qhat * (Uᴴ * U) *
              Matrix.diagonal (fun l => (p l : ℂ))) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => ((Real.sqrt (p i))⁻¹ : ℂ)) * Qhat *
              Matrix.diagonal (fun l => (p l : ℂ))) * Uᴴ := by rw [hU2, Matrix.mul_one, Matrix.mul_one]
    rw [heq, hhs_unitary, hsNorm_sq_eq_sum_21] at hsq
    refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_).trans_le hsq
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (hp_pos l), mul_pow, inv_pow,
      Real.sq_sqrt (hp_pos i).le]
    ring
  -- Express `(hsNorm ((adMat (matLog ρ))^[j] Q * ρsqrt))^2` in the eigenbasis `U`!
  have hlog_spec : matLog ρ = U * Matrix.diagonal (fun i => (Real.log (p i) : ℂ)) * Uᴴ := by
    simpa [matLog, U, p] using cfc_eq_spectral_poly hρ_pos.isHermitian Real.log
  have hlog_iter : (adMat (matLog ρ))^[j] Q =
      U * (Matrix.of fun i l => ((Real.log (p i) - Real.log (p l) : ℝ) : ℂ) ^ j * Qhat i l) * Uᴴ := by
    have hgen : ∀ m : ℕ, (adMat (matLog ρ))^[m] Q =
        U * (Matrix.of fun i l => ((Real.log (p i) - Real.log (p l) : ℝ) : ℂ) ^ m * Qhat i l) * Uᴴ := by
      intro m; induction m with
      | zero =>
        simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
        have hM : (Matrix.of fun i l => Qhat i l) = Qhat := by ext i l; rfl
        rw [hM]; exact hQ_spec
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih]; unfold adMat
        let M : Matrix n n ℂ := Matrix.of fun i l => ((Real.log (p i) - Real.log (p l) : ℝ) : ℂ) ^ m * Qhat i l
        have h1 : matLog ρ * (U * M * Uᴴ) = U * (Matrix.diagonal (fun i => (Real.log (p i) : ℂ)) * M) * Uᴴ := by
          rw [hlog_spec]
          calc U * Matrix.diagonal (fun i => (Real.log (p i) : ℂ)) * Uᴴ * (U * M * Uᴴ)
              = U * (Matrix.diagonal (fun i => (Real.log (p i) : ℂ)) * (Uᴴ * U) * M) * Uᴴ := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [hU2, Matrix.mul_one]
        have h2 : (U * M * Uᴴ) * matLog ρ = U * (M * Matrix.diagonal (fun i => (Real.log (p i) : ℂ))) * Uᴴ := by
          rw [hlog_spec]
          calc U * M * Uᴴ * (U * Matrix.diagonal (fun i => (Real.log (p i) : ℂ)) * Uᴴ)
              = U * (M * (Uᴴ * U) * Matrix.diagonal (fun i => (Real.log (p i) : ℂ))) * Uᴴ := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [hU2, Matrix.mul_one]
        rw [h1, h2, ← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 1; congr 1; ext i l
        simp only [M, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply, pow_succ]
        push_cast; ring
    exact hgen j
  have hhs_ad_sq : (hsNorm ((adMat (matLog ρ))^[j] Q * ρsqrt)) ^ 2 =
      ∑ i : n, ∑ l : n, p l * ‖Qhat i l‖ ^ 2 * |Real.log (p i / p l)| ^ (2 * j) := by
    have heq : (adMat (matLog ρ))^[j] Q * ρsqrt =
        U * ((Matrix.of fun i l => ((Real.log (p i) - Real.log (p l) : ℝ) : ℂ) ^ j * Qhat i l) *
          Matrix.diagonal (fun l => (Real.sqrt (p l) : ℂ))) * Uᴴ := by
      rw [hlog_iter, hρsqrt_spec]
      calc U * (Matrix.of fun i l => ((Real.log (p i) - Real.log (p l) : ℝ) : ℂ) ^ j * Qhat i l) * Uᴴ *
            (U * Matrix.diagonal (fun l => (Real.sqrt (p l) : ℂ)) * Uᴴ)
          = U * ((Matrix.of fun i l => ((Real.log (p i) - Real.log (p l) : ℝ) : ℂ) ^ j * Qhat i l) *
              (Uᴴ * U) * Matrix.diagonal (fun l => (Real.sqrt (p l) : ℂ))) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU2, Matrix.mul_one]
    rw [heq, hhs_unitary, hsNorm_sq_eq_sum_21]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [Matrix.mul_diagonal, Matrix.of_apply, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hp_pos l).le,
      ← pow_mul, Real.log_div (hp_pos i).ne' (hp_pos l).ne']
    rw [mul_comm j 2]; ring
  have hpt_s : ∀ i l : n,
      |Real.log (p i / p l)| ^ (2 * j) ≤
        Λ₀ ^ (2 * j) + Λ₀ ^ (2 * j) * Real.exp (-Λ₀) * (p i / p l + p l / p i) := by
    intro i l
    let s : ℝ := Real.log (p i / p l)
    have hexp_s : Real.exp s = p i / p l := Real.exp_log (div_pos (hp_pos i) (hp_pos l))
    have hexp_ns : Real.exp (-s) = p l / p i := by
      rw [Real.exp_neg, hexp_s, inv_div]
    by_cases hle : |s| ≤ Λ₀
    · have h1 : |s| ^ (2 * j) ≤ Λ₀ ^ (2 * j) := pow_le_pow_left₀ (abs_nonneg _) hle (2 * j)
      have h2 : 0 ≤ Λ₀ ^ (2 * j) * Real.exp (-Λ₀) * (p i / p l + p l / p i) := by
        have := hp_pos i; have := hp_pos l; positivity
      linarith only [h1, h2]
    · have h2j_le : ((2 * j : ℕ) : ℝ) ≤ Λ₀ := by
        have : (2 * j : ℕ) ≤ 4 := by omega
        have hcast : ((2 * j : ℕ) : ℝ) ≤ 4 := by exact_mod_cast this
        linarith only [hcast, hΛ4]
      have htail := pow_mul_exp_neg_tail (k := 2 * j) (by omega) h2j_le (le_of_not_ge hle)
      rw [hexp_s, hexp_ns] at htail
      have hnn : 0 ≤ Λ₀ ^ (2 * j) := by positivity
      linarith only [htail, hnn]
  have hsum_le : (hsNorm ((adMat (matLog ρ))^[j] Q * ρsqrt)) ^ 2 ≤ 4 * Λ₀ ^ (2 * j) * (opNorm Q) ^ 2 := by
    rw [hhs_ad_sq]
    have h1 : ∑ i : n, ∑ l : n, p l * ‖Qhat i l‖ ^ 2 * |Real.log (p i / p l)| ^ (2 * j) ≤
        Λ₀ ^ (2 * j) * (∑ i : n, ∑ l : n, p l * ‖Qhat i l‖ ^ 2) +
        Λ₀ ^ (2 * j) * Real.exp (-Λ₀) *
          ((∑ i : n, ∑ l : n, p i * ‖Qhat i l‖ ^ 2) +
           (∑ i : n, ∑ l : n, (p l ^ 2 / p i) * ‖Qhat i l‖ ^ 2)) := by
      calc ∑ i : n, ∑ l : n, p l * ‖Qhat i l‖ ^ 2 * |Real.log (p i / p l)| ^ (2 * j)
          ≤ ∑ i : n, ∑ l : n,
              (Λ₀ ^ (2 * j) * (p l * ‖Qhat i l‖ ^ 2) +
               Λ₀ ^ (2 * j) * Real.exp (-Λ₀) *
                 (p i * ‖Qhat i l‖ ^ 2 + (p l ^ 2 / p i) * ‖Qhat i l‖ ^ 2)) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => by
              have hpt := mul_le_mul_of_nonneg_left (hpt_s i l) (mul_nonneg (hp_pos l).le (sq_nonneg ‖Qhat i l‖))
              have hcancel1 : p l * ‖Qhat i l‖ ^ 2 * (p i / p l) = p i * ‖Qhat i l‖ ^ 2 := by
                field_simp [(hp_pos l).ne']
              have hcancel2 : p l * ‖Qhat i l‖ ^ 2 * (p l / p i) = (p l ^ 2 / p i) * ‖Qhat i l‖ ^ 2 := by
                ring
              have hrew : p l * ‖Qhat i l‖ ^ 2 *
                    (Λ₀ ^ (2 * j) + Λ₀ ^ (2 * j) * Real.exp (-Λ₀) * (p i / p l + p l / p i)) =
                  Λ₀ ^ (2 * j) * (p l * ‖Qhat i l‖ ^ 2) +
                  Λ₀ ^ (2 * j) * Real.exp (-Λ₀) *
                    (p i * ‖Qhat i l‖ ^ 2 + (p l ^ 2 / p i) * ‖Qhat i l‖ ^ 2) := by
                have h1' : p l * ‖Qhat i l‖ ^ 2 * (Λ₀ ^ (2 * j) + Λ₀ ^ (2 * j) * Real.exp (-Λ₀) * (p i / p l + p l / p i)) =
                    Λ₀ ^ (2 * j) * (p l * ‖Qhat i l‖ ^ 2) +
                    Λ₀ ^ (2 * j) * Real.exp (-Λ₀) *
                      (p l * ‖Qhat i l‖ ^ 2 * (p i / p l) + p l * ‖Qhat i l‖ ^ 2 * (p l / p i)) := by ring
                rw [h1', hcancel1, hcancel2]
              exact hpt.trans_eq hrew
        _ = _ := by
            simp_rw [Finset.sum_add_distrib]
            congr 1
            · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
            · symm
              rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun l _ => by ring
    have hK_exp : Real.exp (-Λ₀) * (1 + K) ≤ 2 := by
      have he : Real.exp (-Λ₀) ≤ K⁻¹ := by
        rw [Real.exp_neg, ← Real.exp_log (by linarith only [hK] : 0 < K)]
        exact inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr hΛ_log)
      have h1K : 1 + K ≤ 2 * K := by linarith only [hK]
      calc Real.exp (-Λ₀) * (1 + K) ≤ K⁻¹ * (2 * K) :=
            mul_le_mul he h1K (by linarith only [hK]) (by positivity)
        _ = 2 := by field_simp [(by linarith only [hK] : K ≠ 0)]
    have hΛ_nn : 0 ≤ Λ₀ ^ (2 * j) := by positivity
    have hq_nn : 0 ≤ (opNorm Q) ^ 2 := sq_nonneg _
    have h2 : Λ₀ ^ (2 * j) * (∑ i : n, ∑ l : n, p l * ‖Qhat i l‖ ^ 2) ≤
        Λ₀ ^ (2 * j) * (opNorm Q) ^ 2 := mul_le_mul_of_nonneg_left hm0 hΛ_nn
    have h3 : Λ₀ ^ (2 * j) * Real.exp (-Λ₀) *
        ((∑ i : n, ∑ l : n, p i * ‖Qhat i l‖ ^ 2) +
         (∑ i : n, ∑ l : n, (p l ^ 2 / p i) * ‖Qhat i l‖ ^ 2)) ≤
        2 * Λ₀ ^ (2 * j) * (opNorm Q) ^ 2 := by
      have hsum_m : (∑ i : n, ∑ l : n, p i * ‖Qhat i l‖ ^ 2) +
          (∑ i : n, ∑ l : n, (p l ^ 2 / p i) * ‖Qhat i l‖ ^ 2) ≤ (1 + K) * (opNorm Q) ^ 2 := by
        linarith only [hm1, hm_neg1]
      calc Λ₀ ^ (2 * j) * Real.exp (-Λ₀) * ((∑ i, ∑ l, p i * ‖Qhat i l‖ ^ 2) +
              (∑ i, ∑ l, (p l ^ 2 / p i) * ‖Qhat i l‖ ^ 2))
          ≤ Λ₀ ^ (2 * j) * Real.exp (-Λ₀) * ((1 + K) * (opNorm Q) ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_m (by positivity)
        _ = (Real.exp (-Λ₀) * (1 + K)) * (Λ₀ ^ (2 * j) * (opNorm Q) ^ 2) := by ring
        _ ≤ 2 * (Λ₀ ^ (2 * j) * (opNorm Q) ^ 2) :=
            mul_le_mul_of_nonneg_right hK_exp (mul_nonneg hΛ_nn hq_nn)
        _ = 2 * Λ₀ ^ (2 * j) * (opNorm Q) ^ 2 := by ring
    linarith only [h1, h2, h3, mul_nonneg hΛ_nn hq_nn]
  have hhs_le : hsNorm ((adMat (matLog ρ))^[j] Q * ρsqrt) ≤ 2 * Λ₀ ^ j * opNorm Q := by
    have hsq : (2 * Λ₀ ^ j * opNorm Q) ^ 2 = 4 * Λ₀ ^ (2 * j) * (opNorm Q) ^ 2 := by
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm j 2]; ring
    have hnn : 0 ≤ 2 * Λ₀ ^ j * opNorm Q := by have : 0 ≤ opNorm Q := norm_nonneg Q; positivity
    nlinarith only [hsum_le, hsq, hsNorm_nonneg_21 ((adMat (matLog ρ))^[j] Q * ρsqrt), hnn]
  have hsplit_ρ : (adMat (matLog ρ))^[j] Q * ρ = ((adMat (matLog ρ))^[j] Q * ρsqrt) * ρsqrt := by
    rw [Matrix.mul_assoc, hρsqrt_sq]
  rw [hsplit_ρ]
  exact (trNorm_mul_le_hsNorm_mul_hsNorm _ ρsqrt).trans (by rw [hhs_ρsqrt, mul_one]; exact hhs_le)

/-- `pauliWordOp hB w` is supported on `Bplus` (whenever `B ⊆ Bplus ⊆ Λ`). -/
lemma pauliWordOp_supported_Bplus {d q : ℕ} {Λ B Bplus : Finset (Site d)}
    (hB : B ⊆ Λ) (hBBp : B ⊆ Bplus) (hBpΛ : Bplus ⊆ Λ) (w : B → Fin (4 ^ q)) :
    pauliWordOp hB w = embedOp hBpΛ (pauliWordOp hBBp w) := by
  ext a b
  simp only [pauliWordOp, embedOp, Matrix.of_apply]
  by_cases hBp_eq : ∀ i : Λ, i.1 ∉ Bplus → a i = b i
  · rw [ite_eq_left_iff.mpr (fun hn => absurd hBp_eq hn)]
    by_cases hB_in : ∀ i : Bplus, i.1 ∉ B → a ⟨i.1, hBpΛ i.2⟩ = b ⟨i.1, hBpΛ i.2⟩
    · have hB_all : ∀ i : Λ, i.1 ∉ B → a i = b i := fun i hi => by
        by_cases hiBp : i.1 ∈ Bplus
        · exact hB_in ⟨i.1, hiBp⟩ hi
        · exact hBp_eq i hiBp
      rw [ite_eq_left_iff.mpr (fun hn => absurd hB_in hn),
        ite_eq_left_iff.mpr (fun hn => absurd hB_all hn)]
    · have hB_all : ¬∀ i : Λ, i.1 ∉ B → a i = b i := fun h => hB_in fun i hi => h ⟨i.1, hBpΛ i.2⟩ hi
      rw [ite_eq_right_iff.mpr (fun hn => absurd hn hB_in),
        ite_eq_right_iff.mpr (fun hn => absurd hn hB_all)]
  · have hB_all : ¬∀ i : Λ, i.1 ∉ B → a i = b i :=
      fun h => hBp_eq fun i hi => h i (fun hiB => hi (hBBp hiB))
    rw [ite_eq_right_iff.mpr (fun hn => absurd hn hBp_eq),
      ite_eq_right_iff.mpr (fun hn => absurd hn hB_all)]

/-- `adMat (inducedHam I Λ) (pauliWordOp hB w)` is supported on `Bplus` for any admissible `Bplus`,
with `opNorm ≤ 2 * B.card * J`. -/
lemma adMat_pauliWordOp_supported_Bplus {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    {Λ B Bplus : Finset (Site d)} (hB : B ⊆ Λ) (hBp : IsAdmissibleBPlus I Λ B Bplus)
    (w : B → Fin (4 ^ q)) :
    ∃ Q₀ : Op d q Bplus,
      adMat (inducedHam I Λ) (pauliWordOp hB w) = embedOp hBp.2.1 Q₀ ∧
      opNorm (adMat (inducedHam I Λ) (pauliWordOp hB w)) ≤ 2 * (B.card : ℝ) * J := by
  let U := pauliWordOp hB w
  let UB : Op d q B := pauliWordOp Finset.Subset.rfl w
  have hU_eq : U = embedOp hB UB := pauliWordOp_supported_Bplus hB Finset.Subset.rfl hB w
  have hUB_norm : opNorm UB ≤ 1 := by
    have hunit : IsUnitaryMat UB := pauliWordOp_isUnitary Finset.Subset.rfl w
    have h1 := opNorm_unitary_mul_21 hunit (1 : Op d q B)
    rw [Matrix.mul_one] at h1; rw [h1]
    unfold opNorm; rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Matrix.toEuclideanLin]
  have hnorm_bd : opNorm (adMat (inducedHam I Λ) U) ≤ 2 * (B.card : ℝ) * J := by
    rw [hU_eq]
    have h1 := opNorm_adMat_iter_embedOp_le I Λ hB UB 1
    -- Even better: `adMat_embedOp_decomp` directly gives `2 * B.card * J * opNorm UB ≤ 2 * B.card * J`!
    -- Wait: let's just sum the nonzero terms in `Bplus` directly!
    let Zs : Finset (Finset (Site d)) :=
      Λ.powerset.filter (fun Z => ¬Disjoint Z B ∧ I.term Z ≠ 0)
    have hsub : Zs ⊆ Λ.powerset := Finset.filter_subset _ _
    have had_sum : adMat (inducedHam I Λ) (embedOp hB UB) =
        ∑ Z ∈ Zs.attach,
          (embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1) * embedOp hB UB -
           embedOp hB UB * embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1)) := by
      unfold adMat inducedHam
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      let fZ (Z : Finset (Site d)) : Op d q Λ :=
        if h : Z ∈ Λ.powerset then
          embedOp (Finset.mem_powerset.mp h) (I.term Z) * embedOp hB UB -
          embedOp hB UB * embedOp (Finset.mem_powerset.mp h) (I.term Z)
        else 0
      have hL : (∑ Z ∈ Λ.powerset.attach,
          (embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1) * embedOp hB UB -
           embedOp hB UB * embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1))) =
          ∑ Z ∈ Λ.powerset, fZ Z := by
        rw [← Finset.sum_attach (s := Λ.powerset) (f := fZ)]
        refine Finset.sum_congr rfl fun Z _ => by simp only [fZ, Z.2, ↓reduceDIte]
      have hR : (∑ Z ∈ Zs.attach,
          (embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1) * embedOp hB UB -
           embedOp hB UB * embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1))) =
          ∑ Z ∈ Zs, fZ Z := by
        rw [← Finset.sum_attach (s := Zs) (f := fZ)]
        refine Finset.sum_congr rfl fun Z _ => by simp only [fZ, hsub Z.2, ↓reduceDIte]
      rw [hL, hR]; symm
      refine Finset.sum_subset hsub fun Z hZ hnot => ?_
      simp only [fZ, hZ, ↓reduceDIte]
      simp only [Zs, Finset.mem_filter, hZ, true_and, not_and, not_not] at hnot
      by_cases hdisj : Disjoint Z B
      · rw [embedOp_comm_of_disjoint_21 (Finset.mem_powerset.mp hZ) hB hdisj, sub_self]
      · have h0 : I.term Z = 0 := hnot hdisj
        have hemb0 : embedOp (Finset.mem_powerset.mp hZ) (I.term Z) = 0 := by
          rw [h0]; ext a b; simp [embedOp]
        rw [hemb0, Matrix.zero_mul, Matrix.mul_zero, sub_self]
    rw [had_sum]
    have htri : opNorm (∑ Z ∈ Zs.attach,
        (embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1) * embedOp hB UB -
         embedOp hB UB * embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1))) ≤
        ∑ Z ∈ Zs.attach, (2 * opNorm (I.term Z.1)) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun Z _ => ?_)
      have hsub := norm_sub_le
        (embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1) * embedOp hB UB)
        (embedOp hB UB * embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1))
      have hm1 : opNorm (embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1) * embedOp hB UB) ≤
          opNorm (I.term Z.1) :=
        (norm_mul_le _ _).trans ((mul_le_mul (opNorm_embedOp_le_21 _ _)
          ((opNorm_embedOp_le_21 _ _).trans hUB_norm) (norm_nonneg _) (norm_nonneg _)).trans (mul_one _).le)
      have hm2 : opNorm (embedOp hB UB * embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1)) ≤
          opNorm (I.term Z.1) :=
        (norm_mul_le _ _).trans ((mul_le_mul ((opNorm_embedOp_le_21 _ _).trans hUB_norm)
          (opNorm_embedOp_le_21 _ _) (norm_nonneg _) zero_le_one).trans (one_mul _).le)
      unfold opNorm at hm1 hm2 ⊢; linarith only [hsub, hm1, hm2]
    have hsum_Zs : ∑ Z ∈ Zs, opNorm (I.term Z) ≤ (B.card : ℝ) * J := by
      calc ∑ Z ∈ Zs, opNorm (I.term Z)
          ≤ ∑ Z ∈ Zs, ∑ y ∈ B, (if y ∈ Z then opNorm (I.term Z) else 0) := by
            refine Finset.sum_le_sum fun Z hZ => ?_
            have hnd := (Finset.mem_filter.mp hZ).2.1
            rw [Finset.not_disjoint_iff] at hnd
            obtain ⟨y₀, hy₀Z, hy₀B⟩ := hnd
            have hle := Finset.single_le_sum (s := B) (a := y₀)
              (f := fun y => if y ∈ Z then opNorm (I.term Z) else 0)
              (fun y _ => by split_ifs <;> [exact norm_nonneg _; exact le_rfl]) hy₀B
            simpa [hy₀Z] using hle
        _ = ∑ y ∈ B, ∑ Z ∈ Zs, (if y ∈ Z then opNorm (I.term Z) else 0) := Finset.sum_comm
        _ ≤ ∑ y ∈ B, ∑ Z ∈ Λ.powerset.filter (fun Z => y ∈ Z), opNorm (I.term Z) := by
            refine Finset.sum_le_sum fun y _ => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun Z hZ => ?_) (fun _ _ _ => norm_nonneg _)
            simp only [Finset.mem_filter, Zs] at hZ ⊢; exact ⟨hZ.1.1, hZ.2⟩
        _ ≤ ∑ _y ∈ B, J := Finset.sum_le_sum fun y _ => I.strength_bound Λ y
        _ = (B.card : ℝ) * J := by simp [nsmul_eq_mul]
    refine htri.trans ?_
    rw [Finset.sum_attach (s := Zs) (f := fun Z => 2 * opNorm (I.term Z)), ← Finset.mul_sum]
    linarith only [hsum_Zs]
  -- Support on `Bplus`:
  let Zs : Finset (Finset (Site d)) :=
    Λ.powerset.filter (fun Z => ¬Disjoint Z B ∧ I.term Z ≠ 0)
  have hsub : Zs ⊆ Λ.powerset := Finset.filter_subset _ _
  obtain ⟨hB_Bp, hBpΛ, _, hZ_mem_Bp⟩ := hBp
  let Q₀ : Op d q Bplus :=
    ∑ Z ∈ Zs.attach,
      let hZ_Bp : Z.1 ⊆ Bplus := hZ_mem_Bp Z.1 (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1)
        (Finset.mem_filter.mp Z.2).2.1 (Finset.mem_filter.mp Z.2).2.2
      embedOp hZ_Bp (I.term Z.1) * embedOp hB_Bp UB - embedOp hB_Bp UB * embedOp hZ_Bp (I.term Z.1)
  refine ⟨Q₀, ?_, hnorm_bd⟩
  have hemb_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Op d q Bplus),
      embedOp hBpΛ (∑ i ∈ s, f i) = ∑ i ∈ s, embedOp hBpΛ (f i) := by
    intro ι s f; ext a b
    simp only [embedOp, Matrix.of_apply, Matrix.sum_apply]
    split_ifs <;> simp
  change adMat (inducedHam I Λ) U = embedOp hBpΛ Q₀
  dsimp only [Q₀]
  rw [hemb_sum, hU_eq]
  unfold adMat inducedHam
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  let fZ (Z : Finset (Site d)) : Op d q Λ :=
    if h : Z ∈ Λ.powerset then
      embedOp (Finset.mem_powerset.mp h) (I.term Z) * embedOp hB UB -
      embedOp hB UB * embedOp (Finset.mem_powerset.mp h) (I.term Z)
    else 0
  have hL : (∑ Z ∈ Λ.powerset.attach,
      (embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1) * embedOp hB UB -
       embedOp hB UB * embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1))) =
      ∑ Z ∈ Λ.powerset, fZ Z := by
    rw [← Finset.sum_attach (s := Λ.powerset) (f := fZ)]
    refine Finset.sum_congr rfl fun Z _ => by simp only [fZ, Z.2, ↓reduceDIte]
  have hR : (∑ Z ∈ Zs.attach,
      embedOp hBpΛ
        (embedOp (hZ_mem_Bp Z.1 (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1)
            (Finset.mem_filter.mp Z.2).2.1 (Finset.mem_filter.mp Z.2).2.2) (I.term Z.1) *
          embedOp hB_Bp UB -
         embedOp hB_Bp UB *
          embedOp (hZ_mem_Bp Z.1 (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1)
            (Finset.mem_filter.mp Z.2).2.1 (Finset.mem_filter.mp Z.2).2.2) (I.term Z.1))) =
      ∑ Z ∈ Zs, fZ Z := by
    rw [← Finset.sum_attach (s := Zs) (f := fZ)]
    refine Finset.sum_congr rfl fun Z _ => ?_
    simp only [fZ, hsub Z.2, ↓reduceDIte]
    rw [← embedOp_sub_21, ← embedOp_mul_21, ← embedOp_mul_21, embedOp_trans_21, embedOp_trans_21]
  rw [hL, hR]; symm
  refine Finset.sum_subset hsub fun Z hZ hnot => ?_
  simp only [fZ, hZ, ↓reduceDIte]
  simp only [Zs, Finset.mem_filter, hZ, true_and, not_and, not_not] at hnot
  by_cases hdisj : Disjoint Z B
  · rw [embedOp_comm_of_disjoint_21 (Finset.mem_powerset.mp hZ) hB hdisj, sub_self]
  · have h0 : I.term Z = 0 := hnot hdisj
    have hemb0 : embedOp (Finset.mem_powerset.mp hZ) (I.term Z) = 0 := by
      rw [h0]; ext a b; simp [embedOp]
    rw [hemb0, Matrix.zero_mul, Matrix.mul_zero, sub_self]

end LogRhoTails

/-! ### Section 3: `ULift` bridges, Schatten strip interpolation, and `C^2` smoothing kernel -/

section StripAndBump

/-- `opNorm` is preserved under `ULift` reindexing. -/
lemma opNorm_reindex_ulift_21.{u} {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    opNorm (Matrix.reindex (Equiv.ulift.{u}).symm (Equiv.ulift.{u}).symm A) = opNorm A := by
  unfold opNorm; rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    let w : EuclideanSpace ℂ n := WithLp.toLp 2 fun i => v (Equiv.ulift.symm i)
    have hw : ‖w‖ = ‖v‖ := by
      have hsq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact Equiv.ulift.{u}.symm.sum_comp (fun x => ‖v x‖ ^ 2)
      have := congr_arg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this
    have himg : ‖Matrix.toEuclideanLin (Matrix.reindex Equiv.ulift.symm Equiv.ulift.symm A) v‖ =
        ‖Matrix.toEuclideanLin A w‖ := by
      have hsq : ‖Matrix.toEuclideanLin (Matrix.reindex Equiv.ulift.symm Equiv.ulift.symm A) v‖ ^ 2 =
          ‖Matrix.toEuclideanLin A w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Equiv.ulift.{u}.symm.sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 2
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
        rw [← Equiv.ulift.{u}.symm.sum_comp]; rfl
      have := congr_arg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this
    change ‖Matrix.toEuclideanLin (Matrix.reindex Equiv.ulift.symm Equiv.ulift.symm A) v‖ ≤ _
    rw [himg, ← hw]
    exact ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin A).toContinuousLinearMap w
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
    let v : EuclideanSpace ℂ (ULift.{u} n) := WithLp.toLp 2 fun i => w (Equiv.ulift i)
    have hv : ‖v‖ = ‖w‖ := by
      have hsq : ‖v‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact Equiv.ulift.{u}.sum_comp (fun x => ‖w x‖ ^ 2)
      have := congr_arg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this
    have himg : ‖Matrix.toEuclideanLin A w‖ =
        ‖Matrix.toEuclideanLin (Matrix.reindex Equiv.ulift.symm Equiv.ulift.symm A) v‖ := by
      have hsq : ‖Matrix.toEuclideanLin A w‖ ^ 2 =
          ‖Matrix.toEuclideanLin (Matrix.reindex Equiv.ulift.symm Equiv.ulift.symm A) v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Equiv.ulift.{u}.symm.sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 2
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
        rw [← Equiv.ulift.{u}.symm.sum_comp]; rfl
      have := congr_arg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this
    change ‖Matrix.toEuclideanLin A w‖ ≤ _
    rw [himg, ← hv]
    exact ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanLin (Matrix.reindex Equiv.ulift.symm Equiv.ulift.symm A)).toContinuousLinearMap v

/-- `trNorm` is preserved under `ULift` reindexing. -/
lemma trNorm_reindex_ulift.{u} {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    trNorm (Matrix.reindex (Equiv.ulift.{u}).symm (Equiv.ulift.{u}).symm M) = trNorm M := by
  let e : ULift.{u} n ≃ n := Equiv.ulift
  apply le_antisymm
  · obtain ⟨V', hV'_norm, htr⟩ := exists_polar_contraction_21 (Matrix.reindex e.symm e.symm M)
    rw [htr]
    let V : Matrix n n ℂ := Matrix.reindex e e V'
    have hV_norm : opNorm V ≤ 1 := by
      have hre : Matrix.reindex e.symm e.symm V = V' := by ext i j; simp [V, e]
      rw [← opNorm_reindex_ulift_21.{u} V, hre]; exact hV'_norm
    have htr_eq : (V' * Matrix.reindex e.symm e.symm M).trace = (V * M).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, V, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_symm]
      rw [← e.symm.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← e.symm.sum_comp]
      refine Finset.sum_congr rfl fun j _ => by simp
    rw [htr_eq]
    exact (trace_re_mul_le_opNorm_mul_trNorm V M).trans
      ((mul_le_mul_of_nonneg_right hV_norm (trNorm_nonneg M)).trans (one_mul _).le)
  · obtain ⟨V, hV_norm, htr⟩ := exists_polar_contraction_21 M
    rw [htr]
    let V' : Matrix (ULift.{u} n) (ULift.{u} n) ℂ := Matrix.reindex e.symm e.symm V
    have hV'_norm : opNorm V' ≤ 1 := by rw [opNorm_reindex_ulift_21.{u} V]; exact hV_norm
    have htr_eq : (V * M).trace = (V' * Matrix.reindex e.symm e.symm M).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, V', Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_symm]
      rw [← e.symm.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← e.symm.sum_comp]
      refine Finset.sum_congr rfl fun j _ => by simp
    rw [htr_eq]
    exact (trace_re_mul_le_opNorm_mul_trNorm V' (Matrix.reindex e.symm e.symm M)).trans
      ((mul_le_mul_of_nonneg_right hV'_norm (trNorm_nonneg _)).trans (one_mul _).le)

/-- `ULift` bridge for `QI.complex_strip_csc2_integral` on `Type 0` matrices. -/
lemma strip_csc2_type0 {d q : ℕ} (QI : MatrixInequalityFacts d q)
    {n : Type} [Fintype n] [DecidableEq n]
    (G G' : ℂ → Matrix n n ℂ) (M x : ℝ)
    (hM : 0 < M) (hx0 : 0 < x) (hx1 : x < 1 / 2)
    (hG : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 1 → HasDerivAt G (G' w) w ∧ trNorm (G w) ≤ M) :
    trNorm (G' x) ≤
      (Real.pi / 2) * ∫ v : ℝ,
        trNorm (G (Complex.I * (v : ℂ)) - G (1 + Complex.I * (v : ℂ))) /
          (Real.sin (Real.pi * x) ^ 2 + Real.sinh (Real.pi * v) ^ 2) := by
  let e : ULift n ≃ n := Equiv.ulift
  let liftCLM : Matrix n n ℂ →L[ℂ] Matrix (ULift n) (ULift n) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A => Matrix.reindex e.symm e.symm A
        map_add' := fun A B => by ext i j; simp
        map_smul' := fun c A => by ext i j; simp }
  let Glift (w : ℂ) := liftCLM (G w)
  let G'lift (w : ℂ) := liftCLM (G' w)
  have hGlift : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 1 → HasDerivAt Glift (G'lift w) w ∧ trNorm (Glift w) ≤ M := by
    intro w hw0 hw1
    obtain ⟨hd, hb⟩ := hG w hw0 hw1
    refine ⟨liftCLM.hasFDerivAt.comp_hasDerivAt w hd, ?_⟩
    change trNorm (Matrix.reindex e.symm e.symm (G w)) ≤ M
    rw [trNorm_reindex_ulift]; exact hb
  have hstrip := QI.complex_strip_csc2_integral Glift G'lift M x hM hx0 hx1 hGlift
  have hL : trNorm (G'lift x) = trNorm (G' x) := trNorm_reindex_ulift (G' x)
  have hR : ∀ v : ℝ, trNorm (Glift (Complex.I * (v : ℂ)) - Glift (1 + Complex.I * (v : ℂ))) =
      trNorm (G (Complex.I * (v : ℂ)) - G (1 + Complex.I * (v : ℂ))) := by
    intro v
    have hsub : Glift (Complex.I * (v : ℂ)) - Glift (1 + Complex.I * (v : ℂ)) =
        Matrix.reindex e.symm e.symm (G (Complex.I * (v : ℂ)) - G (1 + Complex.I * (v : ℂ))) := by
      ext i j; simp [Glift, liftCLM]
    rw [hsub, trNorm_reindex_ulift]
  rw [hL] at hstrip
  simpa only [hR] using hstrip

/-- Universe-polymorphic helper: if a real polynomial `P` matches `f` on every eigenvalue of a
Hermitian matrix `A`, then `cfc f A = Polynomial.aeval A (P.map (algebraMap ℝ ℂ))`. -/
private lemma cfc_eq_aeval_poly {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) {f : ℝ → ℝ} {P : Polynomial ℝ}
    (hP : ∀ i, Polynomial.eval (hA.eigenvalues i) P = f (hA.eigenvalues i)) :
    cfc f A = Polynomial.aeval A (P.map (algebraMap ℝ ℂ)) := by
  let U : Matrix m m ℂ := hA.eigenvectorUnitary
  have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.property
  have hU2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.property
  have hspec : A = U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Function.comp_def, Matrix.star_eq_conjTranspose] using hA.spectral_theorem
  have hpow : ∀ k : ℕ, A ^ k = U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ) ^ k) * Uᴴ := by
    intro k; induction k with
    | zero => simp [hU1]
    | succ k ih =>
      rw [pow_succ, ih]; conv_lhs => arg 2; rw [hspec]
      calc U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ) ^ k) * Uᴴ *
            (U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ)
          = U * (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ) ^ k) * (Uᴴ * U) *
              Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ) ^ (k + 1)) * Uᴴ := by
            rw [hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]; rfl
  have haeval : ∀ Q : Polynomial ℝ, Polynomial.aeval A (Q.map (algebraMap ℝ ℂ)) =
      U * Matrix.diagonal (fun i => ((Polynomial.eval (hA.eigenvalues i) Q : ℝ) : ℂ)) * Uᴴ := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add p q ihp ihq =>
      simp only [Polynomial.map_add, map_add, ihp, ihq]
      rw [← Matrix.add_mul, ← Matrix.mul_add]
      congr 1; congr 1; ext i j
      simp only [Matrix.add_apply, Matrix.diagonal, Matrix.of_apply, Polynomial.eval_add, Complex.ofReal_add]
      split_ifs <;> simp
    | monomial k c =>
      rw [Polynomial.map_monomial, Polynomial.aeval_monomial, hpow k,
        ← Algebra.smul_def, ← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 1; congr 1; ext i j
      simp only [Matrix.smul_apply, Matrix.diagonal, Matrix.of_apply, smul_eq_mul,
        Polynomial.eval_monomial, Complex.ofReal_mul, Complex.ofReal_pow, Complex.coe_algebraMap]
      split_ifs <;> simp
  rw [cfc_eq_spectral_poly hA, haeval P]
  congr 1; congr 1; ext i j
  simp only [Matrix.diagonal, Matrix.of_apply]
  split_ifs with hij
  · subst hij
    exact congr_arg Complex.ofReal (hP i).symm
  · rfl

/-- Spectral functional calculus commutes with `ULift` reindexing for ANY `f : ℝ → ℝ`
and any Hermitian matrix `M`. -/
lemma cfc_reindex_ulift.{u} {n : Type} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) (f : ℝ → ℝ) :
    cfc f (Matrix.reindex (Equiv.ulift.{u}).symm (Equiv.ulift.{u}).symm M) =
      Matrix.reindex (Equiv.ulift.{u}).symm (Equiv.ulift.{u}).symm (cfc f M) := by
  let e : ULift.{u} n ≃ n := Equiv.ulift
  let lift : Matrix n n ℂ → Matrix (ULift.{u} n) (ULift.{u} n) ℂ := Matrix.reindex e.symm e.symm
  let liftAlg : Matrix n n ℂ ≃ₐ[ℂ] Matrix (ULift.{u} n) (ULift.{u} n) ℂ :=
    Matrix.reindexAlgEquiv ℂ ℂ e.symm
  have hM_lift : (lift M).IsHermitian := by
    ext i j; simp only [lift, Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hM.eq (e i)) (e j)
  let S : Finset ℝ := (Finset.univ.image hM.eigenvalues) ∪ (Finset.univ.image hM_lift.eigenvalues)
  let P : Polynomial ℝ := Lagrange.interpolate S id f
  have hP_eval : ∀ x ∈ S, Polynomial.eval x P = f x := fun x hx =>
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) hx
  have h1 := cfc_eq_aeval_poly hM
    (fun i => hP_eval _ (Finset.mem_union_left _ (Finset.mem_image_of_mem hM.eigenvalues (Finset.mem_univ i))))
  have h2 := cfc_eq_aeval_poly hM_lift
    (fun i => hP_eval _ (Finset.mem_union_right _ (Finset.mem_image_of_mem hM_lift.eigenvalues (Finset.mem_univ i))))
  rw [h1, h2]
  change Polynomial.aeval (liftAlg M) (P.map (algebraMap ℝ ℂ)) =
    liftAlg (Polynomial.aeval M (P.map (algebraMap ℝ ℂ)))
  exact Polynomial.aeval_algHom_apply liftAlg M (P.map (algebraMap ℝ ℂ))

/-- `ULift` bridge for `QI.klein_trace_exp_mono` on `Type 0` matrices. -/
lemma klein_type0 {d q : ℕ} (QI : MatrixInequalityFacts d q)
    {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A ≤ B) :
    Complex.re (matExp A).trace ≤ Complex.re (matExp B).trace := by
  let e : ULift n ≃ n := Equiv.ulift
  let lift : Matrix n n ℂ → Matrix (ULift n) (ULift n) ℂ := Matrix.reindex e.symm e.symm
  have hH : ∀ X : Matrix n n ℂ, X.IsHermitian → (lift X).IsHermitian := fun X hX => by
    ext i j; simp only [lift, Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    have h := congr_fun (congr_fun hX.eq (e i)) (e j)
    simpa [Matrix.conjTranspose_apply] using h
  have hle : lift A ≤ lift B := by
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec] at hAB ⊢
    refine ⟨(hH B hB).sub (hH A hA), fun x => ?_⟩
    have h := hAB.2 (fun i => x (e.symm i))
    have heq : star x ⬝ᵥ (lift B - lift A) *ᵥ x =
        star (fun i => x (e.symm i)) ⬝ᵥ (B - A) *ᵥ (fun i => x (e.symm i)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, lift, Matrix.sub_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
      rw [← e.symm.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; rw [← e.symm.sum_comp]
      refine Finset.sum_congr rfl fun j _ => by simp
    rwa [heq]
  have htr_exp : ∀ X : Matrix n n ℂ, X.IsHermitian → (matExp (lift X)).trace = (matExp X).trace := by
    intro X hX
    have htr_eq : ∀ M : Matrix n n ℂ, (lift M).trace = M.trace := fun M => by
      simp only [Matrix.trace, Matrix.diag, lift, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [← e.symm.sum_comp]; refine Finset.sum_congr rfl fun i _ => by simp
    rw [matExp_eq_cfc_exp (hH X hX), matExp_eq_cfc_exp hX, cfc_reindex_ulift hX Real.exp, htr_eq]
  have h := QI.klein_trace_exp_mono (lift A) (lift B) (hH A hA) (hH B hB) hle
  rwa [htr_exp A hA, htr_exp B hB] at h

/-- `ULift` bridge for `QI.quantum_pinsker` on `Type 0` matrices. -/
lemma pinsker_type0 {d q : ℕ} (QI : MatrixInequalityFacts d q)
    {n : Type} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ)
    (hρ : IsState ρ) (hσ_pos : σ.PosDef) (hσ_tr : σ.trace = 1) :
    (trNorm (ρ - σ)) ^ 2 ≤ 2 * relEnt ρ σ := by
  let e : ULift n ≃ n := Equiv.ulift
  let lift : Matrix n n ℂ → Matrix (ULift n) (ULift n) ℂ := Matrix.reindex e.symm e.symm
  have htr_eq : ∀ M : Matrix n n ℂ, (lift M).trace = M.trace := fun M => by
    simp only [Matrix.trace, Matrix.diag, lift, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← e.symm.sum_comp]; refine Finset.sum_congr rfl fun i _ => by simp
  have hpsd_lift : ∀ M : Matrix n n ℂ, M.PosSemidef → (lift M).PosSemidef := fun M hM => by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
    refine ⟨by ext i j; simp only [lift, Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
               simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hM.1.eq (e i)) (e j), fun x => ?_⟩
    have h := hM.2 (fun i => x (e.symm i))
    have heq : star x ⬝ᵥ lift M *ᵥ x = star (fun i => x (e.symm i)) ⬝ᵥ M *ᵥ (fun i => x (e.symm i)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, lift, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
      rw [← e.symm.sum_comp]; refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; rw [← e.symm.sum_comp]; refine Finset.sum_congr rfl fun j _ => by simp
    rwa [heq]
  have hpd_lift : (lift σ).PosDef := by
    have hσH : (lift σ).IsHermitian := (hpsd_lift σ hσ_pos.posSemidef).isHermitian
    rw [Matrix.posDef_iff_dotProduct_mulVec] at hσ_pos ⊢
    refine ⟨hσH, fun x hx => ?_⟩
    have hx' : (fun i => x (e.symm i)) ≠ 0 := fun h0 => hx (funext fun j => by
      have := congr_fun h0 (e j); simpa using this)
    have h := hσ_pos.2 hx'
    have heq : star x ⬝ᵥ lift σ *ᵥ x = star (fun i => x (e.symm i)) ⬝ᵥ σ *ᵥ (fun i => x (e.symm i)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, lift, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
      rw [← e.symm.sum_comp]; refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; rw [← e.symm.sum_comp]; refine Finset.sum_congr rfl fun j _ => by simp
    rwa [heq]
  have hlog_lift : ∀ M : Matrix n n ℂ, M.IsHermitian → matLog (lift M) = lift (matLog M) := fun M hM =>
    cfc_reindex_ulift hM Real.log
  have hrel : relEnt (lift ρ) (lift σ) = relEnt ρ σ := by
    unfold relEnt
    rw [hlog_lift ρ hρ.1.isHermitian, hlog_lift σ hσ_pos.isHermitian]
    have hmul : lift ρ * (lift (matLog ρ) - lift (matLog σ)) = lift (ρ * (matLog ρ - matLog σ)) := by
      ext i j; simp only [lift, Matrix.mul_apply, Matrix.sub_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_symm]
      rw [← e.symm.sum_comp]; refine Finset.sum_congr rfl fun k _ => by simp
    rw [hmul, htr_eq]
  have htr_sub : trNorm (lift ρ - lift σ) = trNorm (ρ - σ) := by
    have hsub : lift ρ - lift σ = lift (ρ - σ) := by ext i j; simp [lift]
    rw [hsub]; exact trNorm_reindex_ulift (ρ - σ)
  have h := QI.quantum_pinsker (lift ρ) (lift σ)
    ⟨hpsd_lift ρ hρ.1, by rw [htr_eq, hρ.2]⟩ hpd_lift (by rw [htr_eq, hσ_tr])
  rwa [htr_sub, hrel] at h

/-- Elementary Schatten strip interpolation: for any positive definite state `ρ` (`ρ.trace = 1`),
any `0 ≤ w.re ≤ 1`, and any matrix `A`,
`trNorm (matExp (w • matLog ρ) * A * matExp ((1 - w) • matLog ρ)) ≤ opNorm A`. -/
lemma trNorm_rho_rpow_mul_le {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ_pos : ρ.PosDef) (hρ_tr : ρ.trace = 1)
    {w : ℂ} (hw0 : 0 ≤ w.re) (hw1 : w.re ≤ 1) (A : Matrix n n ℂ) :
    trNorm (matExp (w • matLog ρ) * A * matExp ((1 - w) • matLog ρ)) ≤ opNorm A := by
  let θ : ℝ := w.re
  have hθ0 : 0 ≤ θ := hw0
  have hθ1 : 0 ≤ 1 - θ := by linarith only [hw1]
  have hlogH : (matLog ρ).IsHermitian := cfc_isHermitian_poly hρ_pos.isHermitian Real.log
  let U : Matrix n n ℂ := hρ_pos.isHermitian.eigenvectorUnitary
  let p : n → ℝ := hρ_pos.isHermitian.eigenvalues
  have hp_pos : ∀ i : n, 0 < p i := hρ_pos.eigenvalues_pos
  have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hρ_pos.isHermitian.eigenvectorUnitary.property
  have hU2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hρ_pos.isHermitian.eigenvectorUnitary.property
  have hsum_p : ∑ i : n, p i = 1 := by
    have h := cfc_trace_re_eq_sum_poly hρ_pos.isHermitian (fun u : ℝ => u)
    rw [cfc_id_eq_poly hρ_pos.isHermitian, hρ_tr, Complex.one_re] at h
    exact h.symm
  have hexp_spec : ∀ z : ℂ, matExp (z • matLog ρ) =
      U * Matrix.diagonal (fun i => Complex.exp (z * (Real.log (p i) : ℂ))) * Uᴴ := by
    intro z
    have hlog_s : matLog ρ = U * Matrix.diagonal (fun i => (Real.log (p i) : ℂ)) * Uᴴ := by
      simpa [matLog, U, p] using cfc_eq_spectral_poly hρ_pos.isHermitian Real.log
    let uU : (Matrix n n ℂ)ˣ := ⟨U, Uᴴ, hU1, hU2⟩
    have hz : z • matLog ρ = (uU : Matrix n n ℂ) *
        Matrix.diagonal (fun i => z * (Real.log (p i) : ℂ)) * (↑(uU⁻¹) : Matrix n n ℂ) := by
      rw [hlog_s, ← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 1; congr 1; ext i j; simp [Matrix.diagonal, Matrix.smul_apply]
    unfold matExp; rw [hz, Matrix.exp_units_conj]
    change U * matExp (Matrix.diagonal (fun i => z * (Real.log (p i) : ℂ))) * Uᴴ = _
    unfold matExp; rw [Matrix.exp_diagonal, Pi.exp_def]; simp [Complex.exp_eq_exp_ℂ]
  obtain ⟨V, hV_norm, htr⟩ := exists_polar_contraction_21 (matExp (w • matLog ρ) * A * matExp ((1 - w) • matLog ρ))
  rw [htr]
  let Ahat : Matrix n n ℂ := Uᴴ * A * U
  let Vhat : Matrix n n ℂ := Uᴴ * V * U
  have hU_unit : IsUnitaryMat U := ⟨hU2, hU1⟩
  have hUh_unit : IsUnitaryMat Uᴴ := ⟨by simpa [Matrix.conjTranspose_conjTranspose] using hU1,
    by simpa [Matrix.conjTranspose_conjTranspose] using hU2⟩
  have hAhat_op : opNorm Ahat = opNorm A := by
    dsimp only [Ahat]; rw [opNorm_mul_unitary_21 hU_unit, opNorm_unitary_mul_21 hUh_unit]
  have hVhat_op : opNorm Vhat ≤ 1 := by
    dsimp only [Vhat]; rw [opNorm_mul_unitary_21 hU_unit, opNorm_unitary_mul_21 hUh_unit]; exact hV_norm
  have htr_sum : (V * (matExp (w • matLog ρ) * A * matExp ((1 - w) • matLog ρ))).trace =
      ∑ i : n, ∑ j : n,
        Complex.exp (w * (Real.log (p i) : ℂ)) * Complex.exp ((1 - w) * (Real.log (p j) : ℂ)) *
          Vhat j i * Ahat i j := by
    have hV_spec : V = U * Vhat * Uᴴ := by
      calc V = 1 * V * 1 := by simp
        _ = (U * Uᴴ) * V * (U * Uᴴ) := by rw [hU1]
        _ = U * Vhat * Uᴴ := by simp only [Vhat, Matrix.mul_assoc]
    have hA_spec : A = U * Ahat * Uᴴ := by
      calc A = 1 * A * 1 := by simp
        _ = (U * Uᴴ) * A * (U * Uᴴ) := by rw [hU1]
        _ = U * Ahat * Uᴴ := by simp only [Ahat, Matrix.mul_assoc]
    rw [hexp_spec w, hexp_spec (1 - w), hV_spec, hA_spec]
    have hprod :
        U * Vhat * Uᴴ * (U * Matrix.diagonal (fun i => Complex.exp (w * (Real.log (p i) : ℂ))) * Uᴴ *
          (U * Ahat * Uᴴ) * (U * Matrix.diagonal (fun j => Complex.exp ((1 - w) * (Real.log (p j) : ℂ))) * Uᴴ)) =
        U * (Vhat * Matrix.diagonal (fun i => Complex.exp (w * (Real.log (p i) : ℂ))) * Ahat *
          Matrix.diagonal (fun j => Complex.exp ((1 - w) * (Real.log (p j) : ℂ)))) * Uᴴ := by
      calc _ = U * (Vhat * (Uᴴ * U) * Matrix.diagonal (fun i => Complex.exp (w * (Real.log (p i) : ℂ))) *
              (Uᴴ * U) * Ahat * (Uᴴ * U) *
              Matrix.diagonal (fun j => Complex.exp ((1 - w) * (Real.log (p j) : ℂ)))) * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU2, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]
    rw [hprod, Matrix.trace_mul_cycle, hU2, Matrix.one_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.diagonal, Matrix.of_apply, mul_ite, ite_mul, mul_zero, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  -- Bound `|Re Tr| ≤ ∑_{i, j} p_i^θ p_j^{1-θ} ‖Vhat j i‖ ‖Ahat i j‖` and apply Cauchy-Schwarz + Young!
  have hnorm_sum : Complex.re (V * (matExp (w • matLog ρ) * A * matExp ((1 - w) • matLog ρ))).trace ≤
      ∑ i : n, ∑ j : n, (p i ^ θ * p j ^ (1 - θ)) * (‖Vhat j i‖ * ‖Ahat i j‖) := by
    rw [htr_sum]
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)))
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
    have hre1 : (w * (Real.log (p i) : ℂ)).re = θ * Real.log (p i) := by simp [θ]
    have hre2 : ((1 - w) * (Real.log (p j) : ℂ)).re = (1 - θ) * Real.log (p j) := by simp [θ]
    rw [hre1, hre2, mul_comm θ, ← Real.rpow_def_of_pos (hp_pos i),
      mul_comm (1 - θ), ← Real.rpow_def_of_pos (hp_pos j), mul_assoc]
  -- Row/column sum-of-squares bound for any matrix `B`:
  have hrow_col : ∀ B : Matrix n n ℂ,
      (∀ i : n, ∑ j : n, ‖B i j‖ ^ 2 ≤ (opNorm B) ^ 2) ∧
      (∀ j : n, ∑ i : n, ‖B i j‖ ^ 2 ≤ (opNorm B) ^ 2) := by
    intro B
    have hcol : ∀ (M : Matrix n n ℂ) (j : n), ∑ i : n, ‖M i j‖ ^ 2 ≤ (opNorm M) ^ 2 := by
      intro M j
      let ej : EuclideanSpace ℂ n := WithLp.toLp 2 (fun k => if k = j then (1 : ℂ) else 0)
      have hej : ‖ej‖ = 1 := by
        have hsq : ‖ej‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single j]
          · simp [ej]
          · intro k _ hkj; simp [ej, hkj]
          · intro h; exact absurd (Finset.mem_univ _) h
        nlinarith only [hsq, norm_nonneg ej]
      have himg : ∑ i : n, ‖M i j‖ ^ 2 = ‖Matrix.toEuclideanLin M ej‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 2
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, ej]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [himg]
      have hstep : ‖Matrix.toEuclideanLin M ej‖ ≤ opNorm M := by
        have h := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin M).toContinuousLinearMap ej
        have hn : ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖ = opNorm M := (Matrix.l2_opNorm_def M).symm
        rwa [hej, mul_one, hn] at h
      exact pow_le_pow_left₀ (norm_nonneg _) hstep 2
    refine ⟨fun i => ?_, hcol B⟩
    have h := hcol Bᴴ i
    have hBn : opNorm Bᴴ = opNorm B := by unfold opNorm; rw [show Bᴴ = star B from rfl, norm_star]
    rw [hBn] at h
    refine (Finset.sum_congr rfl fun j _ => ?_).trans_le h
    simp [Matrix.conjTranspose_apply]
  -- Weighted Young bound for any matrix `B`:
  -- `∑ i, ∑ j, p_i^θ p_j^{1-θ} ‖B i j‖^2 ≤ (opNorm B)^2`!
  have hyoung : ∀ B : Matrix n n ℂ,
      ∑ i : n, ∑ j : n, (p i ^ θ * p j ^ (1 - θ)) * ‖B i j‖ ^ 2 ≤ (opNorm B) ^ 2 := by
    intro B
    have hpt : ∀ i j : n, p i ^ θ * p j ^ (1 - θ) ≤ θ * p i + (1 - θ) * p j := fun i j =>
      Real.geom_mean_le_arith_mean2_weighted hθ0 hθ1 (hp_pos i).le (hp_pos j).le (by ring)
    calc ∑ i : n, ∑ j : n, (p i ^ θ * p j ^ (1 - θ)) * ‖B i j‖ ^ 2
        ≤ ∑ i : n, ∑ j : n, (θ * p i + (1 - θ) * p j) * ‖B i j‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (hpt i j) (sq_nonneg _)
      _ = θ * (∑ i : n, p i * (∑ j : n, ‖B i j‖ ^ 2)) +
          (1 - θ) * (∑ j : n, p j * (∑ i : n, ‖B i j‖ ^ 2)) := by
          simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
          congr 1; rw [Finset.sum_comm]
          congr 1; refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
      _ ≤ θ * (∑ i : n, p i * (opNorm B) ^ 2) + (1 - θ) * (∑ j : n, p j * (opNorm B) ^ 2) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left ((hrow_col B).1 i) (hp_pos i).le) hθ0)
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left ((hrow_col B).2 j) (hp_pos j).le) hθ1)
      _ = (opNorm B) ^ 2 := by
          simp_rw [← Finset.sum_mul, hsum_p, one_mul]; ring
  have hV_y : ∑ i : n, ∑ j : n, (p i ^ θ * p j ^ (1 - θ)) * ‖Vhat j i‖ ^ 2 ≤ 1 := by
    have h := hyoung Vhatᴴ
    have hVhn : opNorm Vhatᴴ ≤ 1 := by
      unfold opNorm at hVhat_op ⊢; rwa [show Vhatᴴ = star Vhat from rfl, norm_star]
    have h1 : (opNorm Vhatᴴ) ^ 2 ≤ 1 := by
      have hnn : 0 ≤ opNorm Vhatᴴ := norm_nonneg _
      nlinarith only [hVhn, hnn]
    refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_).trans_le (h.trans h1)
    simp [Matrix.conjTranspose_apply]
  -- Cauchy-Schwarz on `∑ i, ∑ j`:
  have hA_y := hyoung Ahat
  rw [hAhat_op] at hA_y
  have hp_rpow_nn : ∀ i j : n, 0 ≤ p i ^ θ * p j ^ (1 - θ) := fun i j =>
    mul_nonneg (Real.rpow_nonneg (hp_pos i).le _) (Real.rpow_nonneg (hp_pos j).le _)
  have hcs : (∑ i : n, ∑ j : n, (p i ^ θ * p j ^ (1 - θ)) * (‖Vhat j i‖ * ‖Ahat i j‖)) ^ 2 ≤
      (∑ i : n, ∑ j : n, (p i ^ θ * p j ^ (1 - θ)) * ‖Vhat j i‖ ^ 2) *
      (∑ i : n, ∑ j : n, (p i ^ θ * p j ^ (1 - θ)) * ‖Ahat i j‖ ^ 2) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (n × n))
      (fun q => Real.sqrt (p q.1 ^ θ * p q.2 ^ (1 - θ)) * ‖Vhat q.2 q.1‖)
      (fun q => Real.sqrt (p q.1 ^ θ * p q.2 ^ (1 - θ)) * ‖Ahat q.1 q.2‖)
    simp only [Fintype.sum_prod_type] at h1
    have hL : (∑ i : n, ∑ j : n, (p i ^ θ * p j ^ (1 - θ)) * (‖Vhat j i‖ * ‖Ahat i j‖)) =
        ∑ i : n, ∑ j : n, (Real.sqrt (p i ^ θ * p j ^ (1 - θ)) * ‖Vhat j i‖) *
          (Real.sqrt (p i ^ θ * p j ^ (1 - θ)) * ‖Ahat i j‖) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      calc (p i ^ θ * p j ^ (1 - θ)) * (‖Vhat j i‖ * ‖Ahat i j‖)
          = (Real.sqrt (p i ^ θ * p j ^ (1 - θ)) * Real.sqrt (p i ^ θ * p j ^ (1 - θ))) *
              (‖Vhat j i‖ * ‖Ahat i j‖) := by rw [Real.mul_self_sqrt (hp_rpow_nn i j)]
        _ = _ := by ring
    have hR1 : (∑ i : n, ∑ j : n, (Real.sqrt (p i ^ θ * p j ^ (1 - θ)) * ‖Vhat j i‖) ^ 2) =
        ∑ i : n, ∑ j : n, (p i ^ θ * p j ^ (1 - θ)) * ‖Vhat j i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [mul_pow, Real.sq_sqrt (hp_rpow_nn i j)]
    have hR2 : (∑ i : n, ∑ j : n, (Real.sqrt (p i ^ θ * p j ^ (1 - θ)) * ‖Ahat i j‖) ^ 2) =
        ∑ i : n, ∑ j : n, (p i ^ θ * p j ^ (1 - θ)) * ‖Ahat i j‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [mul_pow, Real.sq_sqrt (hp_rpow_nn i j)]
    rw [hL, ← hR1, ← hR2]
    exact h1
  have hsum_nn : 0 ≤ ∑ i : n, ∑ j : n, (p i ^ θ * p j ^ (1 - θ)) * (‖Vhat j i‖ * ‖Ahat i j‖) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hp_rpow_nn i j) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hprod_le : (∑ i : n, ∑ j : n, (p i ^ θ * p j ^ (1 - θ)) * (‖Vhat j i‖ * ‖Ahat i j‖)) ^ 2 ≤
      (opNorm A) ^ 2 := by
    have h1 := hcs.trans (mul_le_mul hV_y hA_y
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (hp_rpow_nn i j) (sq_nonneg _)) zero_le_one)
    linarith only [h1]
  have hle_op : ∑ i : n, ∑ j : n, (p i ^ θ * p j ^ (1 - θ)) * (‖Vhat j i‖ * ‖Ahat i j‖) ≤ opNorm A := by
    have hA_nn : 0 ≤ opNorm A := norm_nonneg A
    nlinarith only [hprod_le, hsum_nn, hA_nn]
  exact hnorm_sum.trans hle_op

end StripAndBump

end QuantumThermalization
