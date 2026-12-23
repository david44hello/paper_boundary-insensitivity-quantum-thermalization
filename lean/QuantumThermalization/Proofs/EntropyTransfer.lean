-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Defs.SpinAlgebra
import QuantumThermalization.Core.QuantumEntropyCore
import QuantumThermalization.Proofs.SpinAlgebraProps
import all QuantumThermalization.Proofs.EntropyTransfer.Typical

import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From Rényi-2 contraction on all tensor powers to relative entropy contraction

Proves `cdl_thm_3_3_tensor_renyi2_to_relent_proved`: if every tensor power of a channel `Φ`
with faithful fixed state `σ` contracts the sandwiched Rényi-2 divergence to `σ^{⊗ m}` by one
common factor `a ∈ (0, 1]`, then `Φ` contracts the relative entropy to `σ` by the factor `a`.

1. A one-shot inequality for a single positive map and four projections (`one_shot`). The input
   state is cut by two likely projections `Q P`, the output is tested on the effect `Q' P' Q'`.
   Only constant lower bounds on the probabilities are needed, no trace-norm convergence.
2. The typical projections of `Typical.lean` on `m` copies, the limit `m → ∞`, then `ε → 0`.
-/

public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### Part 1: The one-shot inequality -/

section OneShot

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Parallelogram bound `X X* ≤ 2 Y Y* + 2 (X - Y)(X - Y)*`. -/
private lemma parallelogram_posSemidef (X Y : Matrix n n ℂ) :
    ((2 : ℂ) • (Y * Yᴴ) + (2 : ℂ) • ((X - Y) * (X - Y)ᴴ) - X * Xᴴ).PosSemidef := by
  have h : (2 : ℂ) • (Y * Yᴴ) + (2 : ℂ) • ((X - Y) * (X - Y)ᴴ) - X * Xᴴ =
      (X - (2 : ℂ) • Y) * (X - (2 : ℂ) • Y)ᴴ := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul]
    have h2 : star (2 : ℂ) = 2 := by simp
    rw [h2]
    module
  rw [h]
  exact Matrix.posSemidef_self_mul_conjTranspose _

private lemma IsProj.one_sub {R : Matrix n n ℂ} (hR : IsProj R) : IsProj (1 - R) := by
  refine ⟨Matrix.isHermitian_one.sub hR.1, ?_⟩
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, hR.2]
  simp

omit [DecidableEq n] in
private lemma IsProj.posSemidef {R : Matrix n n ℂ} (hR : IsProj R) : R.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self R
  rwa [hR.1.eq, hR.2] at h

omit [DecidableEq n] in
private lemma IsProj.matHsNormSq_mul {R : Matrix n n ℂ} (hR : IsProj R) (X : Matrix n n ℂ) :
    matHsNormSq (R * X) = (R * (X * Xᴴ)).trace.re := by
  unfold matHsNormSq
  rw [Matrix.conjTranspose_mul, hR.1.eq]
  have h : Xᴴ * R * (R * X) = Xᴴ * (R * X) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc R R X, hR.2]
  rw [h, Matrix.trace_mul_comm, Matrix.mul_assoc]

private lemma IsProj.matHsNormSq_mul_le {R : Matrix n n ℂ} (hR : IsProj R) (X : Matrix n n ℂ) :
    matHsNormSq (R * X) ≤ matHsNormSq X := by
  have h1 := matHsNormSq_nonneg ((1 - R) * X)
  rw [hR.one_sub.matHsNormSq_mul, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re,
    Matrix.one_mul, ← hR.matHsNormSq_mul] at h1
  have h2 : (X * Xᴴ).trace.re = matHsNormSq X := by
    unfold matHsNormSq; rw [Matrix.trace_mul_comm]
  linarith

omit [DecidableEq n] in
private lemma matHsNormSq_add_le (A B : Matrix n n ℂ) :
    matHsNormSq (A + B) ≤ 2 * matHsNormSq A + 2 * matHsNormSq B := by
  rw [matHsNormSq_eq_sum, matHsNormSq_eq_sum, matHsNormSq_eq_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.add_apply, Complex.add_re, Complex.add_im]
  nlinarith [sq_nonneg ((A j i).re - (B j i).re), sq_nonneg ((A j i).im - (B j i).im)]

omit [DecidableEq n] in
private lemma trace_self_mul_conjTranspose_re (X : Matrix n n ℂ) :
    (X * Xᴴ).trace.re = matHsNormSq X := by
  unfold matHsNormSq; rw [Matrix.trace_mul_comm]

/-- Gentle cut: two likely projections change a square root of the state only a little. -/
private lemma gentle_cut {P Q X : Matrix n n ℂ} {δ : ℝ} (hP : IsProj P) (hQ : IsProj Q)
    (hP1 : ((1 - P) * (X * Xᴴ)).trace.re ≤ δ) (hQ1 : ((1 - Q) * (X * Xᴴ)).trace.re ≤ δ) :
    matHsNormSq (X - Q * P * X) ≤ 4 * δ := by
  have hsplit : X - Q * P * X = (1 - Q) * X + Q * ((1 - P) * X) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc]
    abel
  rw [hsplit]
  have h1 := matHsNormSq_add_le ((1 - Q) * X) (Q * ((1 - P) * X))
  have h2 := hQ.matHsNormSq_mul_le ((1 - P) * X)
  rw [hP.one_sub.matHsNormSq_mul] at h2
  rw [hQ.one_sub.matHsNormSq_mul] at h1
  linarith

/-- A positive trace-preserving map followed by an effect is a functional between `0` and
the trace on positive semidefinite matrices. -/
private lemma effect_functional_bounds {E : Matrix n n ℂ} (hE : E.PosSemidef)
    (hE1 : (1 - E).PosSemidef) (Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hΨ : ∀ ρ, IsState ρ → IsState (Ψ ρ)) {Z : Matrix n n ℂ} (hZ : Z.PosSemidef) :
    0 ≤ (E * Ψ Z).trace.re ∧ (E * Ψ Z).trace.re ≤ Z.trace.re := by
  have htr := Complex.nonneg_iff.mp hZ.trace_nonneg
  have htrZ : Z.trace = (Z.trace.re : ℂ) := Complex.ext rfl (by simpa using htr.2.symm)
  rcases eq_or_lt_of_le htr.1 with h0 | hpos
  · have hZ0 : Z = 0 := hZ.trace_eq_zero_iff.mp (by rw [htrZ, ← h0]; simp)
    subst hZ0
    simp
  · set t : ℝ := Z.trace.re with ht
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hst : IsState (((t⁻¹ : ℝ) : ℂ) • Z) := by
      refine ⟨hZ.smul (by exact_mod_cast (inv_pos.mpr hpos).le), ?_⟩
      rw [Matrix.trace_smul, htrZ, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne']
      simp
    have hω := hΨ _ hst
    have hback : Z = (t : ℂ) • (((t⁻¹ : ℝ) : ℂ) • Z) := by
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne']; simp
    have hval : (E * Ψ Z).trace.re = t * (E * Ψ (((t⁻¹ : ℝ) : ℂ) • Z)).trace.re := by
      conv_lhs => rw [hback]
      rw [map_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have h1 := trace_mul_posSemidef_nonneg hE hω.1
    have h2 := trace_mul_posSemidef_nonneg hE1 hω.1
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, Matrix.one_mul, hω.2,
      Complex.one_re] at h2
    rw [hval]
    exact ⟨mul_nonneg hpos.le h1, by nlinarith⟩

/-- `exp D̃₂(ω ‖ σ)` is the squared Hilbert–Schmidt norm of `σ^{-1/4} ω σ^{-1/4}`. -/
private lemma exp_renyi2_eq {ω σ : Matrix n n ℂ} (hω : IsState ω) (hσ : σ.PosDef)
    (hσ1 : σ.trace = 1) :
    Real.exp (renyi2 ω σ) =
      matHsNormSq (posDefRpow hσ (-(1 / 4 : ℝ)) * ω * posDefRpow hσ (-(1 / 4 : ℝ))) := by
  have hrpow_eq : posDefRpow hσ (-(1 / 4 : ℝ)) = cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) σ := by
    unfold posDefRpow; rw [hσ.isHermitian.cfc_eq]; congr 1; funext t; ring_nf
  have hhs_eq : (hsNorm (cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) σ * ω *
      cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) σ)) ^ 2 =
      matHsNormSq (posDefRpow hσ (-(1 / 4 : ℝ)) * ω * posDefRpow hσ (-(1 / 4 : ℝ))) := by
    rw [hrpow_eq, hsNorm_sq]; rfl
  have hone := effect_cauchy_schwarz_renyi2 (E := (1 : Matrix n n ℂ)) (ω := ω)
    Matrix.PosSemidef.one (by rw [sub_self]; exact Matrix.PosSemidef.zero) hσ
  rw [Matrix.one_mul, Matrix.one_mul, hω.2, hσ1, Complex.one_re] at hone
  unfold renyi2
  rw [Real.exp_log (by rw [hhs_eq]; linarith), hhs_eq]

/-- One-shot transfer: a map contracting `D̃₂(· ‖ σ)` by `a`, tested on the state cut by
`Q P` and on the effect `Q' P' Q'`. -/
private lemma one_shot {ρ σ : Matrix n n ℂ} (hρ : IsState ρ) (hσ : σ.PosDef) (hσ1 : σ.trace = 1)
    (Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) {a : ℝ} (ha : 0 < a)
    (hΨ : ∀ ω, IsState ω → IsState (Ψ ω) ∧ renyi2 (Ψ ω) σ ≤ a * renyi2 ω σ)
    {P Q P' Q' : Matrix n n ℂ} (hP : IsProj P) (hQ : IsProj Q) (hP' : IsProj P')
    (hQ' : IsProj Q')
    (hP1 : ((1 - P) * ρ).trace.re ≤ 1 / 48) (hQ1 : ((1 - Q) * ρ).trace.re ≤ 1 / 48)
    (hP1' : ((1 - P') * Ψ ρ).trace.re ≤ 1 / 48) (hQ1' : ((1 - Q') * Ψ ρ).trace.re ≤ 1 / 48)
    (x y x' y' : ℝ)
    (hx : (((Real.exp x : ℝ) : ℂ) • 1 - P * ρ * P).PosSemidef)
    (hy : (((Real.exp y : ℝ) : ℂ) • σ - Q).PosSemidef)
    (hx' : (((Real.exp x' : ℝ) : ℂ) • Ψ ρ - P').PosSemidef)
    (hy' : (((Real.exp y' : ℝ) : ℂ) • 1 - Q' * σ * Q').PosSemidef) :
    -(2 * Real.log 8) ≤ a * (Real.log 8 + x + y) + (x' + y') := by
  have hρ' : IsState (Ψ ρ) := (hΨ ρ hρ).1
  -- The effect `E = Q' P' Q'`.
  set E : Matrix n n ℂ := Q' * P' * Q' with hEdef
  have hE : E.PosSemidef := by
    have h := hP'.posSemidef.conjTranspose_mul_mul_same Q'
    rwa [hQ'.1.eq] at h
  have hE1 : (1 - E).PosSemidef := by
    have h := hP'.one_sub.posSemidef.conjTranspose_mul_mul_same Q'
    rw [hQ'.1.eq] at h
    have h2 := hQ'.one_sub.posSemidef.add h
    have h3 : 1 - Q' + Q' * (1 - P') * Q' = 1 - E := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQ'.2, hEdef]; abel
    rwa [h3] at h2
  have hfun := fun {Z : Matrix n n ℂ} (hZ : Z.PosSemidef) =>
    effect_functional_bounds hE hE1 Ψ (fun ω hω => (hΨ ω hω).1) hZ
  -- Probability of `E` in the output of the uncut state.
  have hEρ : 5 / 12 ≤ (E * Ψ ρ).trace.re := by
    obtain ⟨X, hX⟩ := exists_eq_mul_conjTranspose hρ'.1
    have hD := gentle_cut hQ' hP' (X := X) (δ := 1 / 48)
      (by rw [← hX]; exact hQ1') (by rw [← hX]; exact hP1')
    have hsum := matHsNormSq_add_le (P' * Q' * X) (X - P' * Q' * X)
    rw [add_sub_cancel, ← trace_self_mul_conjTranspose_re X, ← hX, hρ'.2, Complex.one_re] at hsum
    have hval : matHsNormSq (P' * Q' * X) = (E * Ψ ρ).trace.re := by
      rw [Matrix.mul_assoc, hP'.matHsNormSq_mul, Matrix.conjTranspose_mul, hQ'.1.eq, hEdef]
      have h1 : P' * (Q' * X * (Xᴴ * Q')) = (P' * Q' * Ψ ρ) * Q' := by
        rw [hX]; simp only [Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [hval] at hsum
    linarith
  -- The cut input `Y Y*` with `Y = Q P √ρ`.
  obtain ⟨X, hX⟩ := exists_eq_mul_conjTranspose hρ.1
  have hD := gentle_cut hP hQ (X := X) (δ := 1 / 48)
    (by rw [← hX]; exact hP1) (by rw [← hX]; exact hQ1)
  set Y : Matrix n n ℂ := Q * P * X with hY
  have hYY : Y * Yᴴ = Q * (P * ρ * P) * Q := by
    rw [hY, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP.1.eq, hQ.1.eq, hX]
    simp only [Matrix.mul_assoc]
  have hYpsd : (Y * Yᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose _
  have hEY : 1 / 8 ≤ (E * Ψ (Y * Yᴴ)).trace.re := by
    have h1 := (hfun (parallelogram_posSemidef X Y)).1
    have h2 := (hfun (Matrix.posSemidef_self_mul_conjTranspose (X - Y))).2
    rw [trace_self_mul_conjTranspose_re] at h2
    rw [← hX, map_sub, map_add, map_smul, map_smul, Matrix.mul_sub, Matrix.mul_add,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, Complex.sub_re, Complex.add_re, smul_eq_mul, smul_eq_mul] at h1
    have h3 : ∀ z : ℂ, (2 * z).re = 2 * z.re := fun z => by simp
    rw [h3, h3] at h1
    linarith
  set t : ℝ := (Y * Yᴴ).trace.re with ht
  have ht8 : 1 / 8 ≤ t := hEY.trans (hfun hYpsd).2
  have htpos : 0 < t := by linarith
  have ht1 : t ≤ 1 := by
    have h1 : t = matHsNormSq Y := trace_self_mul_conjTranspose_re Y
    have h2 : matHsNormSq X = 1 := by
      rw [← trace_self_mul_conjTranspose_re, ← hX, hρ.2, Complex.one_re]
    rw [h1, hY, Matrix.mul_assoc, ← h2]
    exact (hQ.matHsNormSq_mul_le _).trans (hP.matHsNormSq_mul_le _)
  have htC : (Y * Yᴴ).trace = (t : ℂ) :=
    Complex.ext rfl (by simpa using (Complex.nonneg_iff.mp hYpsd.trace_nonneg).2.symm)
  -- The normalized cut state.
  set ν : Matrix n n ℂ := ((t⁻¹ : ℝ) : ℂ) • (Y * Yᴴ) with hν
  have hνst : IsState ν := by
    refine ⟨hYpsd.smul (by exact_mod_cast (inv_pos.mpr htpos).le), ?_⟩
    rw [hν, Matrix.trace_smul, htC, smul_eq_mul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ htpos.ne']
    simp
  have hEν : 1 / 8 ≤ (E * Ψ ν).trace.re := by
    rw [hν, map_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have h1 : 1 ≤ t⁻¹ := (one_le_inv₀ htpos).mpr ht1
    nlinarith
  -- Order bound `ν ≤ 8 e^{x + y} σ`.
  have hord : (((8 * Real.exp (x + y) : ℝ) : ℂ) • σ - ν).PosSemidef := by
    have h1 : (((Real.exp x : ℝ) : ℂ) • Q - Y * Yᴴ).PosSemidef := by
      have h := hx.conjTranspose_mul_mul_same Q
      rwa [hQ.1.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hQ.2, ← hYY] at h
    have h2 : (((Real.exp (x + y) : ℝ) : ℂ) • σ - Y * Yᴴ).PosSemidef := by
      have h := (hy.smul (show (0 : ℂ) ≤ ((Real.exp x : ℝ) : ℂ) by
        exact_mod_cast (Real.exp_pos x).le)).add h1
      have he : ((Real.exp x : ℝ) : ℂ) • (((Real.exp y : ℝ) : ℂ) • σ - Q) +
          (((Real.exp x : ℝ) : ℂ) • Q - Y * Yᴴ) =
          ((Real.exp (x + y) : ℝ) : ℂ) • σ - Y * Yᴴ := by
        rw [smul_sub, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]; abel
      rwa [he] at h
    have h3 : t⁻¹ ≤ 8 := by
      rw [inv_le_comm₀ htpos (by norm_num)]; linarith
    have h4 := (h2.smul (show (0 : ℂ) ≤ ((t⁻¹ : ℝ) : ℂ) by
      exact_mod_cast (inv_pos.mpr htpos).le)).add
      (hσ.posSemidef.smul (show (0 : ℂ) ≤ (((8 - t⁻¹) * Real.exp (x + y) : ℝ) : ℂ) by
        exact_mod_cast mul_nonneg (by linarith) (Real.exp_pos _).le))
    have he : ((t⁻¹ : ℝ) : ℂ) • (((Real.exp (x + y) : ℝ) : ℂ) • σ - Y * Yᴴ) +
        (((8 - t⁻¹) * Real.exp (x + y) : ℝ) : ℂ) • σ =
        ((8 * Real.exp (x + y) : ℝ) : ℂ) • σ - ν := by
      rw [smul_sub, smul_smul, ← Complex.ofReal_mul, sub_add_eq_add_sub, ← add_smul,
        ← Complex.ofReal_add, hν]
      congr 3
      ring
    rwa [he] at h4
  have h8 : (8 : ℝ) * Real.exp (x + y) = Real.exp (Real.log 8 + x + y) := by
    rw [add_assoc, Real.exp_add (Real.log 8), Real.exp_log (by norm_num)]
  have hRν : renyi2 ν σ ≤ Real.log 8 + x + y := by
    have h := renyi2_exp_le_of_matrix_le hνst.1 hσ hord
    rw [← exp_renyi2_eq hνst hσ hσ1, hνst.2, Complex.one_re, mul_one, h8, Real.exp_le_exp] at h
    exact h
  -- Weight of the effect in the reference state.
  have hEσ : (E * σ).trace.re ≤ Real.exp (x' + y') := by
    have h1 : (E * σ).trace.re = (P' * (Q' * σ * Q')).trace.re := by
      have h : (P' * (Q' * σ * Q')).trace = ((P' * Q' * σ) * Q').trace := by
        simp only [Matrix.mul_assoc]
      rw [hEdef, h, Matrix.trace_mul_comm (P' * Q' * σ) Q']
      simp only [Matrix.mul_assoc]
    have h2 := trace_mul_posSemidef_nonneg hP'.posSemidef hy'
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul] at h2
    have h3 := (Complex.nonneg_iff.mp hx'.trace_nonneg).1
    rw [Matrix.trace_sub, Matrix.trace_smul, hρ'.2, smul_eq_mul, mul_one, Complex.sub_re,
      Complex.ofReal_re] at h3
    rw [h1, Real.exp_add]
    nlinarith [Real.exp_pos y']
  have hCS := effect_cauchy_schwarz_renyi2 (ω := Ψ ν) hE hE1 hσ
  rw [← exp_renyi2_eq (hΨ ν hνst).1 hσ hσ1] at hCS
  have hR : renyi2 (Ψ ν) σ ≤ a * (Real.log 8 + x + y) :=
    (hΨ ν hνst).2.trans (mul_le_mul_of_nonneg_left hRν ha.le)
  have hfin : Real.exp (-(2 * Real.log 8)) ≤
      Real.exp (a * (Real.log 8 + x + y) + (x' + y')) := by
    have h1 : Real.exp (-(2 * Real.log 8)) = (1 / 8 : ℝ) ^ 2 := by
      rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log (by norm_num)]; norm_num
    rw [h1, Real.exp_add]
    calc (1 / 8 : ℝ) ^ 2 ≤ (E * Ψ ν).trace.re ^ 2 := by nlinarith
      _ ≤ Real.exp (renyi2 (Ψ ν) σ) * (E * σ).trace.re := hCS
      _ ≤ Real.exp (a * (Real.log 8 + x + y)) * Real.exp (x' + y') :=
          mul_le_mul (Real.exp_le_exp.mpr hR) hEσ
            (trace_mul_posSemidef_nonneg hE hσ.posSemidef) (Real.exp_pos _).le
  exact Real.exp_le_exp.mp hfin

end OneShot

/-! ### Part 2: The limit of many copies -/

section Assembly

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma tpow_posDef (m : ℕ) {A : Matrix n n ℂ} (hA : A.PosDef) : (tpow m A).PosDef := by
  have hinv : tpow m A * tpow m A⁻¹ = 1 := by
    rw [tpow_mul, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),
      tpow_one]
  exact (tpow_posSemidef m hA.posSemidef).posDef_iff_isUnit.mpr
    (IsUnit.of_mul_eq_one _ hinv)

private lemma isState_of_tpow_one {A : Matrix n n ℂ} (hA : IsState (tpow 1 A)) : IsState A := by
  have hsub : A = (tpow 1 A).submatrix (fun i _ => i) (fun i _ => i) := by
    ext i j; simp [tpow]
  refine ⟨?_, by simpa [tpow_trace] using hA.2⟩
  rw [hsub]
  exact hA.1.submatrix _

private lemma relEnt_eq_sub (ρ σ : Matrix n n ℂ) :
    relEnt ρ σ = -(ρ * matLog σ).trace.re - -(ρ * matLog ρ).trace.re := by
  unfold relEnt
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  ring

private lemma le_of_linear_bound {Dout Din a C : ℝ} (ha : 0 < a)
    (h : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      (m : ℝ) * (Dout - a * Din - 2 * (1 + a) * ε) ≤ C) :
    Dout ≤ a * Din := by
  by_contra hlt
  push Not at hlt
  set gap : ℝ := Dout - a * Din with hgap
  have hgap0 : 0 < gap := by linarith
  obtain ⟨M, hM⟩ := h (gap / (4 * (1 + a))) (by positivity)
  have hval : gap - 2 * (1 + a) * (gap / (4 * (1 + a))) = gap / 2 := by
    field_simp; ring
  rw [hval] at hM
  obtain ⟨K, hK⟩ := exists_nat_gt (C / (gap / 2))
  rw [div_lt_iff₀ (by positivity)] at hK
  have h1 := hM (max M K) (le_max_left _ _)
  have h2 : (K : ℝ) ≤ ((max M K : ℕ) : ℝ) := by exact_mod_cast le_max_right M K
  nlinarith

/-- Rényi-2 contraction on all tensor powers gives relative entropy contraction, for matrices
over an arbitrary finite index type. -/
private theorem relEnt_contraction_of_tpow_renyi2 (σ : Matrix n n ℂ)
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (Φm : ∀ m : ℕ, Matrix (Fin m → n) (Fin m → n) ℂ →ₗ[ℂ] Matrix (Fin m → n) (Fin m → n) ℂ)
    {a : ℝ} (hσ : σ.PosDef) (hσ1 : σ.trace = 1) (ha : 0 < a)
    (hprod : ∀ m : ℕ, 1 ≤ m → ∀ A : Matrix n n ℂ, Φm m (tpow m A) = tpow m (Φ A))
    (hcontr : ∀ m : ℕ, 1 ≤ m → ∀ ω, IsState ω → IsState (Φm m ω) ∧
      renyi2 (Φm m ω) (tpow m σ) ≤ a * renyi2 ω (tpow m σ))
    {ρ : Matrix n n ℂ} (hρ : IsState ρ) :
    relEnt (Φ ρ) σ ≤ a * relEnt ρ σ := by
  have hρ' : IsState (Φ ρ) := isState_of_tpow_one (by
    rw [← hprod 1 le_rfl]; exact (hcontr 1 le_rfl _ (tpow_isState 1 hρ)).1)
  refine le_of_linear_bound (C := 2 * Real.log 8 + a * Real.log 8) ha fun ε hε => ?_
  have hδ : (0 : ℝ) < 1 / 48 := by norm_num
  obtain ⟨M₁, h₁, hP⟩ := typical_projections hρ hρ.1 (Or.inr rfl) hε hδ
  obtain ⟨M₂, _, hQ⟩ := typical_projections hρ hσ.posSemidef (Or.inl hσ) hε hδ
  obtain ⟨M₃, _, hP'⟩ := typical_projections hρ' hρ'.1 (Or.inr rfl) hε hδ
  obtain ⟨M₄, _, hQ'⟩ := typical_projections hρ' hσ.posSemidef (Or.inl hσ) hε hδ
  refine ⟨M₁ + M₂ + M₃ + M₄, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := by omega
  obtain ⟨P, hPp, hP1, hPx⟩ := (hP m (by omega)).2
  obtain ⟨Q, hQp, hQ1, hQy⟩ := (hQ m (by omega)).1
  obtain ⟨P', hPp', hP1', hPx'⟩ := (hP' m (by omega)).1
  obtain ⟨Q', hQp', hQ1', hQy'⟩ := (hQ' m (by omega)).2
  have hmain := one_shot (tpow_isState m hρ) (tpow_posDef m hσ)
    (by rw [tpow_trace, hσ1, one_pow]) (Φm m) ha (hcontr m hm1) hPp hQp hPp' hQp' hP1 hQ1
    (by rw [hprod m hm1]; exact hP1') (by rw [hprod m hm1]; exact hQ1') _ _ _ _ hPx hQy
    (by rw [hprod m hm1]; exact hPx') hQy'
  rw [relEnt_eq_sub, relEnt_eq_sub]
  linarith

end Assembly

/-- For a faithful state `σ` fixed by `Φ`, if the tensor powers `Φm m` of `Φ` preserve states
and contract the sandwiched Rényi-2 divergence to `σ^{⊗ m}` by a common factor `a ∈ (0, 1]` for
all `m ≥ 1`, then `Φ` contracts the relative entropy to `σ` by the factor `a`. -/
theorem cdl_thm_3_3_tensor_renyi2_to_relent_proved {d q : ℕ} :
    ∀ (Λ : Finset (Site d)) (σ : Op d q Λ)
    (Φ : SuperOp d q Λ) (Φm : ∀ m : ℕ, TensorSuperOp m d q Λ) (a : ℝ),
    σ.PosDef → σ.trace = 1 → Φ σ = σ → 0 < a → a ≤ 1 →
    (∀ (m : ℕ), 1 ≤ m → ∀ (A : Fin m → Op d q Λ),
      Φm m (Matrix.of fun u v => ∏ c : Fin m, A c (u c) (v c)) =
        Matrix.of fun u v => ∏ c : Fin m, (Φ (A c)) (u c) (v c)) →
    (∀ (m : ℕ), 1 ≤ m → ∀ (ρ_m : TensorOp m d q Λ), IsState ρ_m →
      IsState (Φm m ρ_m) ∧
      renyi2 (Φm m ρ_m) (tensorProdOp (m := m) σ) ≤
        a * renyi2 ρ_m (tensorProdOp (m := m) σ)) →
    ∀ (ρ : Op d q Λ), IsState ρ → relEnt (Φ ρ) σ ≤ a * relEnt ρ σ := by
  intro Λ σ Φ Φm a hσ hσ1 _ ha _ hprod hcontr ρ hρ
  exact relEnt_contraction_of_tpow_renyi2 σ Φ Φm hσ hσ1 ha
    (fun m hm A => hprod m hm (fun _ => A)) hcontr hρ

end QuantumThermalization
