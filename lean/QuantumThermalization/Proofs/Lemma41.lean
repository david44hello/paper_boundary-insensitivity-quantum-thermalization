-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Defs.ExternalInputs
import QuantumThermalization.Core.LocalLogMatrix
import QuantumThermalization.Core.LocalLogFilter
import QuantumThermalization.Core.LocalLogStrip
import QuantumThermalization.Proofs.LatticeCore
import QuantumThermalization.Proofs.SpinAlgebraProps
import QuantumThermalization.Proofs.GibbsBounds
import QuantumThermalization.Proofs.SitewiseWiring
import QuantumThermalization.Proofs.MatrixTraceProps
import QuantumThermalization.Proofs.SuperOpNorms
import QuantumThermalization.Proofs.ExteriorCut
import QuantumThermalization.Proofs.CKGIntegralRep
import QuantumThermalization.Proofs.SemigroupDuhamel
import QuantumThermalization.Proofs.Lemma21
import QuantumThermalization.Proofs.Lemma22
import QuantumThermalization.Proofs.Prop63

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Lemma 4.1 (Low-energy probe)

Proves `lem_4_1_low_energy_probe_proved` against the locked Gate 1 signature:
1. Exact Pauli-word expansion of any superoperator `Φ` with `SuperOpSupportedIn B hB Φ`,
   and quadratic trace form `(hsNorm (Φ M))² = Re ∑ u v, c u v * Tr(Mᴴ P_u M P_v)`
   with `‖c u v‖ ≤ (superOpHSNorm Φ)²`.
2. Ball locality of `ckgJump` (from `hamiltonian_lr_cut_proved LR 0` and
   `alphaConj_adFunc_ckgFilter_eq_integral`), plus `alphaConj D (-1/2)` intertwining,
   operator-norm, and locality bounds for `filteredLetter` and `filteredWord`.
3. Single Pauli-pair comparison `‖(Yᴴ * P_u * Y * P_v).trace - (Ωᴴ * P_u * Ω * P_v).trace‖`
   combining Lemma 2.1 (`local_logarithm_test_core`), Lemma 2.2 (`lem_2_2_one_insertion_proved`),
   and `ckgB_dirichlet_pointwise` via `scaleIncidentInteraction`.
4. Polylogarithmic scale choice `r_loc(R)` and `L_cut(R)` yielding
   `(hsNorm (transportedQ U Uinv x Y))² ≤ R^{-p}` for all `R ≥ R₀(p)` with a single
   `C_star` independent of `p`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

namespace QuantumThermalization

/-! ### Section 1: Pauli-word superoperator basis and quadratic trace expansion -/

section PauliSuperOpBasis

private lemma embedOp_sum_41 {d q : ℕ} {X Λ : Finset (Site d)} (hX : X ⊆ Λ)
    {ι : Type*} (s : Finset ι) (f : ι → Op d q X) :
    embedOp hX (∑ i ∈ s, f i) = ∑ i ∈ s, embedOp hX (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [embedOp_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, embedOp_add, ih]

private lemma pauliWordOp_eq_embedOp {d q : ℕ} {Λ B : Finset (Site d)} (hB : B ⊆ Λ)
    (w : B → Fin (4 ^ q)) :
    pauliWordOp hB w = embedOp hB (pauliWordOp (Finset.Subset.refl B) w) := by
  ext a b
  simp only [pauliWordOp, embedOp, Matrix.of_apply]
  by_cases h : ∀ i : Λ, i.1 ∉ B → a i = b i
  · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), ite_eq_left_iff.mpr (fun hn => absurd h hn)]
    have htriv : ∀ i : B, i.1 ∉ B → a ⟨i.1, hB i.2⟩ = b ⟨i.1, hB i.2⟩ := fun i hi => absurd i.2 hi
    rw [ite_eq_left_iff.mpr (fun hn => absurd htriv hn)]
  · rw [ite_eq_right_iff.mpr (fun hn => absurd hn h), ite_eq_right_iff.mpr (fun hn => absurd hn h)]

private lemma pauliWordOp_twirl_sum_all {d q : ℕ} (B : Finset (Site d)) (A : Op d q B) :
    ∑ w : B → Fin (4 ^ q),
      pauliWordOp (Finset.Subset.refl B) w * A * pauliWordOp (Finset.Subset.refl B) w =
      ((2 : ℂ) ^ (q * B.card)) • (A.trace • (1 : Op d q B)) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.mul_apply, pauliWordOp, Matrix.of_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Matrix.trace, Matrix.diag]
  have htriv : ∀ (x y : Config d q B), (∀ i : B, i.1 ∉ B → x i = y i) := fun _ _ i hi => absurd i.2 hi
  simp_rw [ite_eq_left_iff.mpr (fun hn => absurd (htriv _ _) hn)]
  calc ∑ w : B → Fin (4 ^ q),
        ∑ c : Config d q B,
          (∑ c' : Config d q B,
            (∏ x : B, pauliQ q (w x) (a x) (c' x)) * A c' c) *
          (∏ x : B, pauliQ q (w x) (c x) (b x))
      = ∑ c : Config d q B, ∑ c' : Config d q B, A c' c *
          ∑ w : B → Fin (4 ^ q),
            ∏ x : B, (pauliQ q (w x) (a x) (c' x) * pauliQ q (w x) (c x) (b x)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.prod_mul_distrib]; ring
    _ = ∑ c : Config d q B, ∑ c' : Config d q B, A c' c *
          ∏ x : B, (if a x = b x ∧ c' x = c x then ((2 : ℂ) ^ q) else 0) := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
        congr 1
        rw [← Fintype.prod_sum (fun (x : B) (u : Fin (4 ^ q)) =>
          pauliQ q u (a x) (c' x) * pauliQ q u (c x) (b x))]
        refine Finset.prod_congr rfl fun x _ => pauliQ_twirl_sum q (a x) (c' x) (c x) (b x)
    _ = ((2 : ℂ) ^ (q * B.card)) * ((∑ c : Config d q B, A c c) * if a = b then 1 else 0) := by
        by_cases hab : a = b
        · subst hab
          rw [ite_eq_left_iff.mpr (fun hn => absurd rfl hn), mul_one, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_eq_single c]
          · simp only [true_and, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
              ← pow_mul, mul_comm]
          · intro c' _ hc'
            have hex : ∃ x : B, c' x ≠ c x := by
              by_contra hall; apply hc'; funext x; by_contra hne; exact hall ⟨x, hne⟩
            rcases hex with ⟨x₀, hx₀⟩
            rw [Finset.prod_eq_zero (Finset.mem_univ x₀) (by simp [hx₀]), mul_zero]
          · intro h; exact absurd (Finset.mem_univ c) h
        · rw [ite_eq_right_iff.mpr (fun hn => absurd hn hab), mul_zero, mul_zero]
          refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun c' _ => ?_
          have hex : ∃ x : B, a x ≠ b x := by
            by_contra hall; apply hab; funext x; by_contra hne; exact hall ⟨x, hne⟩
          rcases hex with ⟨x₀, hx₀⟩
          rw [Finset.prod_eq_zero (Finset.mem_univ x₀) (by simp [hx₀]), mul_zero]

private lemma pauliQ_trace_mul (q : ℕ) (u v : Fin (4 ^ q)) :
    (pauliQ q u * pauliQ q v).trace = if u = v then ((2 : ℂ) ^ q) else 0 := by
  let e : Fin (4 ^ q) ≃ Fin (2 ^ q) × Fin (2 ^ q) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_prod, ← mul_pow])
  let M : Matrix (Fin (4 ^ q)) (Fin (4 ^ q)) ℂ :=
    Matrix.of fun w p => ((Real.sqrt ((2 : ℝ) ^ q))⁻¹ : ℂ) * pauliQ q w (e p).1 (e p).2
  have hsq2 : (((Real.sqrt ((2 : ℝ) ^ q))⁻¹ : ℂ) * ((Real.sqrt ((2 : ℝ) ^ q))⁻¹ : ℂ)) * ((2 : ℂ) ^ q) = 1 := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
    have hne : ((2 : ℂ) ^ q) ≠ 0 := by positivity
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hpos.le]
    push_cast; exact inv_mul_cancel₀ hne
  have hM_star : ∀ w p, star (M w p) = ((Real.sqrt ((2 : ℝ) ^ q))⁻¹ : ℂ) * pauliQ q w (e p).2 (e p).1 := by
    intro w p
    have hH := pauliQ_isHermitian_local q w
    have h1 : (starRingEnd ℂ) (pauliQ q w (e p).1 (e p).2) = pauliQ q w (e p).2 (e p).1 := by
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using congr_fun (congr_fun hH.eq (e p).2) (e p).1
    simp only [M, Matrix.of_apply, star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal, h1, mul_comm]
  have hMhM : Mᴴ * M = 1 := by
    ext p r
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hM_star]
    simp only [M, Matrix.of_apply]
    have hpull : ∑ w : Fin (4 ^ q),
        (((Real.sqrt ((2 : ℝ) ^ q))⁻¹ : ℂ) * pauliQ q w (e p).2 (e p).1) *
        (((Real.sqrt ((2 : ℝ) ^ q))⁻¹ : ℂ) * pauliQ q w (e r).1 (e r).2) =
        (((Real.sqrt ((2 : ℝ) ^ q))⁻¹ : ℂ) * ((Real.sqrt ((2 : ℝ) ^ q))⁻¹ : ℂ)) *
        ∑ w : Fin (4 ^ q), pauliQ q w (e p).2 (e p).1 * pauliQ q w (e r).1 (e r).2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => by ring
    rw [hpull, pauliQ_twirl_sum]
    by_cases hpr : p = r
    · subst hpr; simp [hsq2]
    · have hne : ¬((e p).2 = (e r).2 ∧ (e p).1 = (e r).1) := fun ⟨h2, h1⟩ =>
        hpr (e.injective (Prod.ext h1 h2))
      simp [hpr, hne]
  have hMMh : M * Mᴴ = 1 := mul_eq_one_comm.mp hMhM
  have hent := congr_fun (congr_fun hMMh u) v
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hM_star] at hent
  simp only [M, Matrix.of_apply] at hent
  have hpull : ∑ p : Fin (4 ^ q),
      (((Real.sqrt ((2 : ℝ) ^ q))⁻¹ : ℂ) * pauliQ q u (e p).1 (e p).2) *
      (((Real.sqrt ((2 : ℝ) ^ q))⁻¹ : ℂ) * pauliQ q v (e p).2 (e p).1) =
      (((Real.sqrt ((2 : ℝ) ^ q))⁻¹ : ℂ) * ((Real.sqrt ((2 : ℝ) ^ q))⁻¹ : ℂ)) *
      (pauliQ q u * pauliQ q v).trace := by
    calc ∑ p : Fin (4 ^ q),
          (((Real.sqrt ((2 : ℝ) ^ q))⁻¹ : ℂ) * pauliQ q u (e p).1 (e p).2) *
          (((Real.sqrt ((2 : ℝ) ^ q))⁻¹ : ℂ) * pauliQ q v (e p).2 (e p).1)
        = ∑ p : Fin (4 ^ q), (((Real.sqrt ((2 : ℝ) ^ q))⁻¹ : ℂ) * ((Real.sqrt ((2 : ℝ) ^ q))⁻¹ : ℂ)) *
            (pauliQ q u (e p).1 (e p).2 * pauliQ q v (e p).2 (e p).1) :=
          Finset.sum_congr rfl fun p _ => by ring
      _ = (((Real.sqrt ((2 : ℝ) ^ q))⁻¹ : ℂ) * ((Real.sqrt ((2 : ℝ) ^ q))⁻¹ : ℂ)) *
            ∑ p : Fin (4 ^ q), pauliQ q u (e p).1 (e p).2 * pauliQ q v (e p).2 (e p).1 :=
          (Finset.mul_sum _ _ _).symm
      _ = (((Real.sqrt ((2 : ℝ) ^ q))⁻¹ : ℂ) * ((Real.sqrt ((2 : ℝ) ^ q))⁻¹ : ℂ)) *
            ∑ ab : Fin (2 ^ q) × Fin (2 ^ q), pauliQ q u ab.1 ab.2 * pauliQ q v ab.2 ab.1 := by
          rw [Equiv.sum_comp e (fun ab : Fin (2 ^ q) × Fin (2 ^ q) => pauliQ q u ab.1 ab.2 * pauliQ q v ab.2 ab.1)]
      _ = _ := by
          congr 1; rw [Fintype.sum_prod_type]
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [hpull] at hent
  have hmul := congr_arg (((2 : ℂ) ^ q) * ·) hent
  rw [← mul_assoc, mul_comm ((2 : ℂ) ^ q), hsq2, one_mul] at hmul
  simpa using hmul

private lemma pauliWordOp_hsInner_local {d q : ℕ} (B : Finset (Site d))
    (u v : B → Fin (4 ^ q)) :
    hsInner (pauliWordOp (Finset.Subset.refl B) u) (pauliWordOp (Finset.Subset.refl B) v) =
      if u = v then ((2 : ℂ) ^ (q * B.card)) else 0 := by
  unfold hsInner
  rw [(pauliWordOp_isHermitian (Finset.Subset.refl B) u).eq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauliWordOp, Matrix.of_apply]
  have htriv : ∀ (x y : Config d q B), (∀ i : B, i.1 ∉ B → x i = y i) := fun _ _ i hi => absurd i.2 hi
  simp_rw [ite_eq_left_iff.mpr (fun hn => absurd (htriv _ _) hn), ← Finset.prod_mul_distrib]
  have hstep1 : ∀ a : Config d q B,
      ∑ b : Config d q B, ∏ x : B, (pauliQ q (u x) (a x) (b x) * pauliQ q (v x) (b x) (a x)) =
      ∏ x : B, ∑ j : Fin (2 ^ q), (pauliQ q (u x) (a x) j * pauliQ q (v x) j (a x)) := fun a =>
    (Fintype.prod_sum (fun (x : B) (j : Fin (2 ^ q)) =>
      pauliQ q (u x) (a x) j * pauliQ q (v x) j (a x))).symm
  simp_rw [hstep1]
  rw [← Fintype.prod_sum (fun (x : B) (i : Fin (2 ^ q)) =>
    ∑ j : Fin (2 ^ q), pauliQ q (u x) i j * pauliQ q (v x) j i)]
  have hfac : ∀ x : B, (∑ i : Fin (2 ^ q), ∑ j : Fin (2 ^ q), pauliQ q (u x) i j * pauliQ q (v x) j i) =
      if u x = v x then ((2 : ℂ) ^ q) else 0 := fun x => by
    simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply] using pauliQ_trace_mul q (u x) (v x)
  simp_rw [hfac]
  by_cases huv : u = v
  · subst huv
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← pow_mul]
  · rw [ite_eq_right_iff.mpr (fun hn => absurd hn huv)]
    have hex : ∃ x : B, u x ≠ v x := by
      by_contra hall; apply huv; funext x; by_contra hne; exact hall ⟨x, hne⟩
    rcases hex with ⟨x₀, hx₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ x₀) (by simp [hx₀])

private lemma hsNorm_pauliWordOp_local {d q : ℕ} (B : Finset (Site d)) (w : B → Fin (4 ^ q)) :
    hsNorm (pauliWordOp (Finset.Subset.refl B) w) = Real.sqrt ((2 : ℝ) ^ (q * B.card)) := by
  unfold hsNorm
  have h := pauliWordOp_hsInner_local B w w
  simp only [↓reduceIte, hsInner] at h
  rw [h, show ((2 : ℂ) ^ (q * B.card)) = (((2 : ℝ) ^ (q * B.card) : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re]

private lemma pauliWordOp_basis_expand_local {d q : ℕ} (B : Finset (Site d)) (X : Op d q B) :
    X = (((2 : ℂ) ^ (q * B.card))⁻¹) •
      ∑ w : B → Fin (4 ^ q), hsInner (pauliWordOp (Finset.Subset.refl B) w) X •
        pauliWordOp (Finset.Subset.refl B) w := by
  let P : (B → Fin (4 ^ q)) → Op d q B := pauliWordOp (Finset.Subset.refl B)
  ext a b
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hsInner]
  have hsum : ∑ w : B → Fin (4 ^ q), ((P w)ᴴ * X).trace * P w a b =
      ((2 : ℂ) ^ (q * B.card)) * X a b := by
    have h1 : ∀ w : B → Fin (4 ^ q), ((P w)ᴴ * X).trace =
        ∑ c : Config d q B, ∑ c' : Config d q B, P w c c' * X c' c := fun w => by
      rw [(pauliWordOp_isHermitian (Finset.Subset.refl B) w).eq]
      simp [P, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    simp_rw [h1]
    calc ∑ w : B → Fin (4 ^ q), (∑ c : Config d q B, ∑ c' : Config d q B, P w c c' * X c' c) * P w a b
        = ∑ c : Config d q B, ∑ w : B → Fin (4 ^ q),
            (∑ c' : Config d q B, P w c c' * X c' c) * P w a b := by
          simp_rw [Finset.sum_mul]; exact Finset.sum_comm
      _ = ∑ c : Config d q B, ∑ c' : Config d q B, X c' c *
            ∑ w : B → Fin (4 ^ q), P w c c' * P w a b := by
          refine Finset.sum_congr rfl fun c _ => ?_
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c' _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => by ring
      _ = ∑ c : Config d q B, ∑ c' : Config d q B, X c' c *
            ∏ x : B, (if c x = b x ∧ c' x = a x then ((2 : ℂ) ^ q) else 0) := by
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
          congr 1
          have htriv : ∀ (x y : Config d q B), (∀ i : B, i.1 ∉ B → x i = y i) := fun _ _ i hi => absurd i.2 hi
          simp_rw [P, pauliWordOp, Matrix.of_apply, ite_eq_left_iff.mpr (fun hn => absurd (htriv _ _) hn),
            ← Finset.prod_mul_distrib]
          have hps := (Fintype.prod_sum (fun (x : B) (u : Fin (4 ^ q)) =>
            pauliQ q u (c x) (c' x) * pauliQ q u (a x) (b x))).symm
          refine hps.trans ?_
          refine Finset.prod_congr rfl fun x _ => pauliQ_twirl_sum q (c x) (c' x) (a x) (b x)
      _ = ((2 : ℂ) ^ (q * B.card)) * X a b := by
          rw [Finset.sum_eq_single b]
          · rw [Finset.sum_eq_single a]
            · simp [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← pow_mul, mul_comm]
            · intro c' _ hc'
              have hex : ∃ x : B, c' x ≠ a x := by
                by_contra hall; apply hc'; funext x; by_contra hne; exact hall ⟨x, hne⟩
              rcases hex with ⟨x₀, hx₀⟩
              rw [Finset.prod_eq_zero (Finset.mem_univ x₀) (by simp [hx₀]), mul_zero]
            · intro h; exact absurd (Finset.mem_univ a) h
          · intro c _ hc
            refine Finset.sum_eq_zero fun c' _ => ?_
            have hex : ∃ x : B, c x ≠ b x := by
              by_contra hall; apply hc; funext x; by_contra hne; exact hall ⟨x, hne⟩
            rcases hex with ⟨x₀, hx₀⟩
            rw [Finset.prod_eq_zero (Finset.mem_univ x₀) (by simp [hx₀]), mul_zero]
          · intro h; exact absurd (Finset.mem_univ b) h
  rw [hsum]
  have h2ne : ((2 : ℂ) ^ (q * B.card)) ≠ 0 := by positivity
  field_simp [h2ne]

private lemma norm_hsInner_le_hsNorm_mul_hsNorm {n : Type} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) : ‖hsInner A B‖ ≤ hsNorm A * hsNorm B := by
  unfold hsInner
  have h1 := norm_trace_mul_le_opNorm_mul_trNorm (1 : Matrix n n ℂ) (Aᴴ * B)
  rw [Matrix.one_mul] at h1
  have hop1 : opNorm (1 : Matrix n n ℂ) ≤ 1 := by
    unfold opNorm; rw [Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp [Matrix.toEuclideanLin]
  have htr := trNorm_mul_le_hsNorm_mul_hsNorm Aᴴ B
  rw [hsNorm_conjTranspose_21] at htr
  exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_right hop1 (trNorm_nonneg _))
    (by rw [one_mul]; exact htr))

/-- Pauli-word superoperator expansion coefficient `c u v`. -/
private noncomputable def pauliSuperOpCoeff {d q : ℕ} (B : Finset (Site d))
    (Φ₀ : SuperOp d q B) (u v : B → Fin (4 ^ q)) : ℂ :=
  (((2 : ℂ) ^ (q * B.card)) ^ 3)⁻¹ *
    ∑ w : B → Fin (4 ^ q),
      hsInner (pauliWordOp (Finset.Subset.refl B) u * pauliWordOp (Finset.Subset.refl B) w *
        pauliWordOp (Finset.Subset.refl B) v) (Φ₀ (pauliWordOp (Finset.Subset.refl B) w))

/-- Generic rank-1 Pauli-like contraction identity (abstracted over `(n, ι)` to avoid `whnf` on `Config`). -/
private lemma pauli_double_sum_id_gen {n ι : Type} [Fintype n] [DecidableEq n]
    [Fintype ι] [DecidableEq ι] (P : ι → Matrix n n ℂ) (N : ℂ) (hN_ne : N ≠ 0)
    (hH : ∀ w, (P w).IsHermitian)
    (hexp : ∀ X : Matrix n n ℂ, X = N⁻¹ • ∑ w : ι, hsInner (P w) X • P w)
    (htwirl : ∀ X : Matrix n n ℂ, ∑ u : ι, P u * X * P u = N • X.trace • (1 : Matrix n n ℂ))
    (horth : ∀ u v : ι, hsInner (P u) (P v) = if u = v then N else 0)
    (w₀ a b : ι) :
    ∑ u : ι, ∑ v : ι, ((N ^ 3)⁻¹ * hsInner (P u * P b * P v) (P a)) • (P u * P w₀ * P v) =
    if w₀ = b then P a else 0 := by
  have hstep : ∀ u v : ι, hsInner (P u * P b * P v) (P a) = (P v * (P b * P u * P a)).trace := fun u v => by
    unfold hsInner
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (hH u).eq, (hH b).eq, (hH v).eq]
    simp only [Matrix.mul_assoc]
  simp_rw [hstep, mul_smul, ← Finset.smul_sum]
  have hv_sum : ∀ u : ι,
      ∑ v : ι, (P v * (P b * P u * P a)).trace • P v = N • (P b * P u * P a) := fun u => by
    have h2 := congr_arg (N • ·) (hexp (P b * P u * P a))
    rw [smul_smul, mul_inv_cancel₀ hN_ne, one_smul] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun v _ => ?_
    congr 1; unfold hsInner; rw [(hH v).eq]
  have hstep1 : ∑ u : ι, ∑ v : ι, (P v * (P b * P u * P a)).trace • (P u * P w₀ * P v) =
      N • ∑ u : ι, P u * P w₀ * (P b * P u * P a) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hpull : ∑ v : ι, (P v * (P b * P u * P a)).trace • (P u * P w₀ * P v) =
        (P u * P w₀) * ∑ v : ι, (P v * (P b * P u * P a)).trace • P v := by
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by simp only [Matrix.mul_smul, Matrix.mul_assoc]
    rw [hpull, hv_sum u, Matrix.mul_smul]
  have hstep2 : ∑ u : ι, P u * P w₀ * (P b * P u * P a) =
      (∑ u : ι, P u * (P w₀ * P b) * P u) * P a := by
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun u _ => by simp only [Matrix.mul_assoc]
  have htr_wb : (P w₀ * P b).trace = if w₀ = b then N else 0 := by
    have h := horth w₀ b
    unfold hsInner at h
    rwa [(hH w₀).eq] at h
  rw [hstep1, hstep2, htwirl (P w₀ * P b), htr_wb]
  split_ifs
  · rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul, smul_smul, smul_smul]
    have h1 : (N ^ 3)⁻¹ * N * N * N = 1 := by field_simp [hN_ne]
    rw [h1, one_smul]
  · simp only [zero_smul, Matrix.zero_mul, smul_zero]

/-- Helper: rank-1 Pauli-word contraction identity. -/
private lemma pauliWordOp_double_sum_id {d q : ℕ} (B : Finset (Site d))
    (w₀ a b : B → Fin (4 ^ q)) :
    ∑ u : B → Fin (4 ^ q), ∑ v : B → Fin (4 ^ q),
      ((((2 : ℂ) ^ (q * B.card)) ^ 3)⁻¹ *
        hsInner (pauliWordOp (Finset.Subset.refl B) u * pauliWordOp (Finset.Subset.refl B) b *
          pauliWordOp (Finset.Subset.refl B) v) (pauliWordOp (Finset.Subset.refl B) a)) •
        (pauliWordOp (Finset.Subset.refl B) u * pauliWordOp (Finset.Subset.refl B) w₀ *
          pauliWordOp (Finset.Subset.refl B) v) =
    if w₀ = b then pauliWordOp (Finset.Subset.refl B) a else 0 :=
  pauli_double_sum_id_gen (pauliWordOp (Finset.Subset.refl B)) ((2 : ℂ) ^ (q * B.card))
    (by positivity) (pauliWordOp_isHermitian (Finset.Subset.refl B))
    (pauliWordOp_basis_expand_local B) (pauliWordOp_twirl_sum_all B)
    (pauliWordOp_hsInner_local B) w₀ a b

/-- Helper: Pauli-word operator-sum expansion verified on a single Pauli basis element `P w₀`. -/
private lemma superOp_pauli_expansion_on_basis {d q : ℕ} (B : Finset (Site d))
    (Φ₀ : SuperOp d q B) (w₀ : B → Fin (4 ^ q)) :
    Φ₀ (pauliWordOp (Finset.Subset.refl B) w₀) =
      ∑ u : B → Fin (4 ^ q), ∑ v : B → Fin (4 ^ q),
        pauliSuperOpCoeff B Φ₀ u v •
          (pauliWordOp (Finset.Subset.refl B) u * pauliWordOp (Finset.Subset.refl B) w₀ *
            pauliWordOp (Finset.Subset.refl B) v) := by
  let P : (B → Fin (4 ^ q)) → Op d q B := pauliWordOp (Finset.Subset.refl B)
  let N : ℂ := (2 : ℂ) ^ (q * B.card)
  have hc_exp : ∀ u v : B → Fin (4 ^ q),
      pauliSuperOpCoeff B Φ₀ u v = ∑ w : B → Fin (4 ^ q), ∑ a : B → Fin (4 ^ q),
        (N⁻¹ * hsInner (P a) (Φ₀ (P w))) * ((N ^ 3)⁻¹ * hsInner (P u * P w * P v) (P a)) := by
    intro u v
    unfold pauliSuperOpCoeff
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    conv_lhs => rw [pauliWordOp_basis_expand_local B (Φ₀ (P w))]
    have hlin : hsInner (P u * P w * P v) (N⁻¹ • ∑ a : B → Fin (4 ^ q), hsInner (P a) (Φ₀ (P w)) • P a) =
        N⁻¹ * ∑ a : B → Fin (4 ^ q), hsInner (P a) (Φ₀ (P w)) * hsInner (P u * P w * P v) (P a) := by
      unfold hsInner
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum, Matrix.trace_sum]
      congr 1; refine Finset.sum_congr rfl fun a _ => by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [hlin, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  symm
  calc ∑ u : B → Fin (4 ^ q), ∑ v : B → Fin (4 ^ q), pauliSuperOpCoeff B Φ₀ u v • (P u * P w₀ * P v)
      = ∑ w : B → Fin (4 ^ q), ∑ a : B → Fin (4 ^ q),
          (N⁻¹ * hsInner (P a) (Φ₀ (P w))) •
            ∑ u : B → Fin (4 ^ q), ∑ v : B → Fin (4 ^ q),
              ((N ^ 3)⁻¹ * hsInner (P u * P w * P v) (P a)) • (P u * P w₀ * P v) := by
        simp_rw [hc_exp, Finset.sum_smul]
        have hsw_vw : ∀ u : B → Fin (4 ^ q),
            ∑ v : B → Fin (4 ^ q), ∑ w : B → Fin (4 ^ q), ∑ a : B → Fin (4 ^ q),
              ((N⁻¹ * hsInner (P a) (Φ₀ (P w))) * ((N ^ 3)⁻¹ * hsInner (P u * P w * P v) (P a))) •
                (P u * P w₀ * P v) =
            ∑ w : B → Fin (4 ^ q), ∑ v : B → Fin (4 ^ q), ∑ a : B → Fin (4 ^ q),
              ((N⁻¹ * hsInner (P a) (Φ₀ (P w))) * ((N ^ 3)⁻¹ * hsInner (P u * P w * P v) (P a))) •
                (P u * P w₀ * P v) := fun _ => Finset.sum_comm
        simp_rw [hsw_vw]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        have hswap1 : ∀ u : B → Fin (4 ^ q),
            ∑ v : B → Fin (4 ^ q), ∑ a : B → Fin (4 ^ q),
              ((N⁻¹ * hsInner (P a) (Φ₀ (P w))) * ((N ^ 3)⁻¹ * hsInner (P u * P w * P v) (P a))) •
                (P u * P w₀ * P v) =
            ∑ a : B → Fin (4 ^ q), ∑ v : B → Fin (4 ^ q),
              ((N⁻¹ * hsInner (P a) (Φ₀ (P w))) * ((N ^ 3)⁻¹ * hsInner (P u * P w * P v) (P a))) •
                (P u * P w₀ * P v) := fun _ => Finset.sum_comm
        simp_rw [hswap1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun v _ => by rw [mul_smul]
    _ = ∑ w : B → Fin (4 ^ q), ∑ a : B → Fin (4 ^ q),
          (N⁻¹ * hsInner (P a) (Φ₀ (P w))) • (if w₀ = w then P a else 0) := by
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun a _ => by
          rw [pauliWordOp_double_sum_id B w₀ a w]
    _ = ∑ a : B → Fin (4 ^ q), (N⁻¹ * hsInner (P a) (Φ₀ (P w₀))) • P a := by
        rw [Finset.sum_eq_single w₀]
        · refine Finset.sum_congr rfl fun a _ => by simp only [↓reduceIte]
        · intro w _ hw
          refine Finset.sum_eq_zero fun a _ => by
            rw [if_neg (Ne.symm hw), smul_zero]
        · intro h; exact absurd (Finset.mem_univ w₀) h
    _ = N⁻¹ • ∑ a : B → Fin (4 ^ q), hsInner (P a) (Φ₀ (P w₀)) • P a := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun a _ => by rw [mul_smul]
    _ = Φ₀ (P w₀) := (pauliWordOp_basis_expand_local B (Φ₀ (P w₀))).symm

private lemma hsNorm_unitary_mul_unitary {n : Type} [Fintype n] [DecidableEq n]
    {U W V : Matrix n n ℂ} (hU : IsUnitaryMat U) (hV : IsUnitaryMat V) :
    hsNorm (U * W * V) = hsNorm W := by
  have htr : ((U * W * V)ᴴ * (U * W * V)).trace = (Wᴴ * W).trace := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc (Vᴴ * (Wᴴ * Uᴴ) * (U * W * V)).trace
        = (Vᴴ * (Wᴴ * (Uᴴ * U) * W) * V).trace := by congr 1; simp only [Matrix.mul_assoc]
      _ = (Vᴴ * (Wᴴ * W) * V).trace := by rw [hU.1, Matrix.mul_one]
      _ = (Vᴴ * ((Wᴴ * W) * V)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Wᴴ * W) * V * Vᴴ).trace := by rw [Matrix.trace_mul_comm]
      _ = ((Wᴴ * W) * (V * Vᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = (Wᴴ * W).trace := by rw [hV.2, Matrix.mul_one]
  unfold hsNorm
  rw [htr]

private lemma hsNorm_pauliWordOp_triple {d q : ℕ} (B : Finset (Site d))
    (u w v : B → Fin (4 ^ q)) :
    hsNorm (pauliWordOp (Finset.Subset.refl B) u * pauliWordOp (Finset.Subset.refl B) w *
      pauliWordOp (Finset.Subset.refl B) v) = Real.sqrt ((2 : ℝ) ^ (q * B.card)) := by
  rw [hsNorm_unitary_mul_unitary (pauliWordOp_isUnitary (Finset.Subset.refl B) u)
    (pauliWordOp_isUnitary (Finset.Subset.refl B) v)]
  exact hsNorm_pauliWordOp_local B w

/-- Exact Pauli-word operator-sum expansion of any local superoperator `Φ₀ : SuperOp d q B`
with coefficient bound `‖pauliSuperOpCoeff B Φ₀ u v‖ ≤ superOpHSNorm Φ₀`. -/
private lemma superOp_pauli_expansion_local {d q : ℕ} (B : Finset (Site d))
    (Φ₀ : SuperOp d q B) :
    (∀ u v, ‖pauliSuperOpCoeff B Φ₀ u v‖ ≤ superOpHSNorm Φ₀) ∧
    (∀ X : Op d q B, Φ₀ X = ∑ u : B → Fin (4 ^ q), ∑ v : B → Fin (4 ^ q),
      pauliSuperOpCoeff B Φ₀ u v •
        (pauliWordOp (Finset.Subset.refl B) u * X * pauliWordOp (Finset.Subset.refl B) v)) := by
  have hcard_w : (Fintype.card (B → Fin (4 ^ q)) : ℝ) = ((2 : ℝ) ^ (q * B.card)) ^ 2 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    push_cast
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul]
    congr 1; ring
  constructor
  · intro u v
    unfold pauliSuperOpCoeff
    rw [norm_mul, norm_inv, norm_pow, norm_pow]
    simp only [Complex.norm_ofNat]
    have hsum_le : ‖∑ w : B → Fin (4 ^ q),
        hsInner (pauliWordOp (Finset.Subset.refl B) u * pauliWordOp (Finset.Subset.refl B) w *
          pauliWordOp (Finset.Subset.refl B) v) (Φ₀ (pauliWordOp (Finset.Subset.refl B) w))‖ ≤
        ((2 : ℝ) ^ (q * B.card)) ^ 3 * superOpHSNorm Φ₀ := by
      calc ‖∑ w : B → Fin (4 ^ q),
            hsInner (pauliWordOp (Finset.Subset.refl B) u * pauliWordOp (Finset.Subset.refl B) w *
              pauliWordOp (Finset.Subset.refl B) v) (Φ₀ (pauliWordOp (Finset.Subset.refl B) w))‖
          ≤ ∑ w : B → Fin (4 ^ q),
            ‖hsInner (pauliWordOp (Finset.Subset.refl B) u * pauliWordOp (Finset.Subset.refl B) w *
              pauliWordOp (Finset.Subset.refl B) v) (Φ₀ (pauliWordOp (Finset.Subset.refl B) w))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ w : B → Fin (4 ^ q), (2 : ℝ) ^ (q * B.card) * superOpHSNorm Φ₀ := by
            refine Finset.sum_le_sum fun w _ => ?_
            have hcs := norm_hsInner_le_hsNorm_mul_hsNorm
              (pauliWordOp (Finset.Subset.refl B) u * pauliWordOp (Finset.Subset.refl B) w *
                pauliWordOp (Finset.Subset.refl B) v) (Φ₀ (pauliWordOp (Finset.Subset.refl B) w))
            have hΦw : hsNorm (Φ₀ (pauliWordOp (Finset.Subset.refl B) w)) ≤
                superOpHSNorm Φ₀ * Real.sqrt ((2 : ℝ) ^ (q * B.card)) := by
              have h := hsNorm_apply_le Φ₀ (pauliWordOp (Finset.Subset.refl B) w)
              rwa [hsNorm_pauliWordOp_local B w] at h
            rw [hsNorm_pauliWordOp_triple B u w v] at hcs
            calc ‖hsInner (pauliWordOp (Finset.Subset.refl B) u * pauliWordOp (Finset.Subset.refl B) w *
                    pauliWordOp (Finset.Subset.refl B) v) (Φ₀ (pauliWordOp (Finset.Subset.refl B) w))‖
                ≤ Real.sqrt ((2 : ℝ) ^ (q * B.card)) * (superOpHSNorm Φ₀ * Real.sqrt ((2 : ℝ) ^ (q * B.card))) :=
                  le_trans hcs (mul_le_mul_of_nonneg_left hΦw (Real.sqrt_nonneg _))
              _ = (Real.sqrt ((2 : ℝ) ^ (q * B.card)) * Real.sqrt ((2 : ℝ) ^ (q * B.card))) * superOpHSNorm Φ₀ := by ring
              _ = (2 : ℝ) ^ (q * B.card) * superOpHSNorm Φ₀ := by rw [Real.mul_self_sqrt (by positivity)]
        _ = (Fintype.card (B → Fin (4 ^ q)) : ℝ) * ((2 : ℝ) ^ (q * B.card) * superOpHSNorm Φ₀) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ((2 : ℝ) ^ (q * B.card)) ^ 3 * superOpHSNorm Φ₀ := by rw [hcard_w]; ring
    calc (((2 : ℝ) ^ (q * B.card)) ^ 3)⁻¹ *
          ‖∑ w : B → Fin (4 ^ q),
            hsInner (pauliWordOp (Finset.Subset.refl B) u * pauliWordOp (Finset.Subset.refl B) w *
              pauliWordOp (Finset.Subset.refl B) v) (Φ₀ (pauliWordOp (Finset.Subset.refl B) w))‖
        ≤ (((2 : ℝ) ^ (q * B.card)) ^ 3)⁻¹ * (((2 : ℝ) ^ (q * B.card)) ^ 3 * superOpHSNorm Φ₀) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = superOpHSNorm Φ₀ := by field_simp
  · intro X
    conv_lhs => rw [pauliWordOp_basis_expand_local B X]
    rw [map_smul, map_sum]
    simp_rw [map_smul, superOp_pauli_expansion_on_basis B Φ₀]
    rw [Finset.smul_sum]
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    conv_rhs => rw [pauliWordOp_basis_expand_local B X]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => by
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul, smul_smul]; congr 1; ring

/-- Any matrix `M : Op d q Λ` decomposes into product matrices across `B ⊆ Λ` and `Λ \ B`. -/
private lemma matrix_eq_sum_embedOp_prod {d q : ℕ} {Λ B : Finset (Site d)} (hB : B ⊆ Λ)
    (M : Op d q Λ) :
    M = ∑ x : Config d q B, ∑ y : Config d q B,
        ∑ a : Config d q (Λ \ B), ∑ b : Config d q (Λ \ B),
          M (mergeConfig x a) (mergeConfig y b) •
            (embedOp hB (Matrix.single x y (1 : ℂ)) *
              embedOp (Finset.sdiff_subset (s := Λ) (t := B)) (Matrix.single a b (1 : ℂ))) := by
  let splitB (c : Config d q Λ) : Config d q B := fun z => c ⟨z.1, hB z.2⟩
  let splitO (c : Config d q Λ) : Config d q (Λ \ B) := fun z => c ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩
  have hmerge : ∀ c : Config d q Λ, mergeConfig (splitB c) (splitO c) = c := fun c => by
    funext i; simp only [mergeConfig, splitB, splitO]; split_ifs <;> rfl
  have hprod_entry : ∀ (x y : Config d q B) (a b : Config d q (Λ \ B)) (u v : Config d q Λ),
      (embedOp hB (Matrix.single x y (1 : ℂ)) *
        embedOp (Finset.sdiff_subset (s := Λ) (t := B)) (Matrix.single a b (1 : ℂ))) u v =
      if splitB u = x ∧ splitB v = y ∧ splitO u = a ∧ splitO v = b then 1 else 0 := by
    intro x y a b u v
    simp only [Matrix.mul_apply, embedOp, Matrix.of_apply]
    let c₀ : Config d q Λ := mergeConfig (splitB v) (splitO u)
    rw [Finset.sum_eq_single c₀]
    · have h1 : ∀ i : Λ, i.1 ∉ B → u i = c₀ i := fun i hi => by simp [c₀, mergeConfig, hi, splitO]
      have h2 : ∀ i : Λ, i.1 ∉ Λ \ B → c₀ i = v i := fun i hi => by
        have hiB : i.1 ∈ B := by by_contra hnot; exact hi (Finset.mem_sdiff.mpr ⟨i.2, hnot⟩)
        simp only [c₀, mergeConfig, hiB, ↓reduceDIte, splitB]
      rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
        ite_eq_left_iff.mpr (fun hn => absurd h2 hn)]
      have hc0B : (fun z : B => c₀ ⟨z.1, hB z.2⟩) = splitB v := by funext z; simp [c₀, mergeConfig, z.2]
      have hc0O : (fun z : {w // w ∈ Λ \ B} => c₀ ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩) = splitO u := by
        funext z; have hz : z.1 ∉ B := (Finset.mem_sdiff.mp z.2).2; simp [c₀, mergeConfig, hz]
      rw [hc0B, hc0O]
      simp only [Matrix.single, Matrix.of_apply]
      split_ifs <;> simp_all [splitB, splitO]
    · intro c _ hc
      by_cases h1 : ∀ i : Λ, i.1 ∉ B → u i = c i
      · have h2 : ¬∀ i : Λ, i.1 ∉ Λ \ B → c i = v i := by
          intro h2; apply hc; funext i
          by_cases hi : i.1 ∈ B
          · have hi' : i.1 ∉ Λ \ B := fun h => (Finset.mem_sdiff.mp h).2 hi
            simp only [c₀, mergeConfig, hi, ↓reduceDIte, splitB, h2 i hi']
          · simp only [c₀, mergeConfig, hi, ↓reduceDIte, splitO, (h1 i hi).symm]
        rw [ite_eq_right_iff.mpr (fun hn => absurd hn h2), mul_zero]
      · rw [ite_eq_right_iff.mpr (fun hn => absurd hn h1), zero_mul]
    · intro h; exact absurd (Finset.mem_univ c₀) h
  ext u v
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hprod_entry]
  rw [Finset.sum_eq_single (splitB u)]
  · rw [Finset.sum_eq_single (splitB v)]
    · rw [Finset.sum_eq_single (splitO u)]
      · rw [Finset.sum_eq_single (splitO v)]
        · simp [hmerge]
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha; refine Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro y _ hy; refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by simp [Ne.symm hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun a _ =>
      Finset.sum_eq_zero fun b _ => by simp [Ne.symm hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Any `Φ` with `SuperOpSupportedIn B hB Φ` has an explicit Pauli-word expansion on `Λ`
with `‖c u v‖ ≤ superOpHSNorm Φ` and preserves support under HS-adjoint. -/
private lemma superOpSupportedIn_pauli_expansion {d q : ℕ} {Λ B : Finset (Site d)} (hB : B ⊆ Λ)
    {Φ : SuperOp d q Λ} (hΦ : SuperOpSupportedIn B hB Φ) :
    ∃ c : (B → Fin (4 ^ q)) → (B → Fin (4 ^ q)) → ℂ,
      (∀ u v, ‖c u v‖ ≤ superOpHSNorm Φ) ∧
      (∀ M : Op d q Λ, Φ M = ∑ u : B → Fin (4 ^ q), ∑ v : B → Fin (4 ^ q),
        c u v • (pauliWordOp hB u * M * pauliWordOp hB v)) := by
  obtain ⟨Φ₀, hΦ₀⟩ := hΦ
  obtain ⟨hc_le, hexp⟩ := superOp_pauli_expansion_local B Φ₀
  -- Show `superOpHSNorm Φ₀ ≤ superOpHSNorm Φ` via embedding with rank-1 exterior factor!
  have hnorm_le : superOpHSNorm Φ₀ ≤ superOpHSNorm Φ := by
    let a₀ : Config d q (Λ \ B) := fun _ => ⟨0, by positivity⟩
    let E₀ : Op d q (Λ \ B) := Matrix.single a₀ a₀ (1 : ℂ)
    have hs_emb : ∀ A : Op d q B,
        hsNorm (embedOp hB A * embedOp (Finset.sdiff_subset (s := Λ) (t := B)) E₀) = hsNorm A := by
      intro A
      have hsq : (hsNorm (embedOp hB A * embedOp Finset.sdiff_subset E₀)) ^ 2 = (hsNorm A) ^ 2 := by
        rw [hsNorm_sq_eq_sum_21, hsNorm_sq_eq_sum_21]
        let splitEquiv : Config d q Λ ≃ Config d q B × Config d q (Λ \ B) :=
          { toFun := fun c => (fun z => c ⟨z.1, hB z.2⟩, fun z => c ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩)
            invFun := fun p => mergeConfig p.1 p.2
            left_inv := fun c => by funext i; simp only [mergeConfig]; split_ifs <;> rfl
            right_inv := fun p => by
              ext z
              · simp [mergeConfig, z.2]
              · have hz : z.1 ∉ B := (Finset.mem_sdiff.mp z.2).2; simp [mergeConfig, hz] }
        rw [← Equiv.sum_comp splitEquiv.symm, Fintype.sum_prod_type]
        simp_rw [← Equiv.sum_comp splitEquiv.symm, Fintype.sum_prod_type]
        have hent : ∀ (x y : Config d q B) (a b : Config d q (Λ \ B)),
            (embedOp hB A * embedOp Finset.sdiff_subset E₀) (mergeConfig x a) (mergeConfig y b) =
              if a = a₀ ∧ b = a₀ then A x y else 0 := by
          intro x y a b
          simp only [Matrix.mul_apply, embedOp, Matrix.of_apply]
          rw [Finset.sum_eq_single (mergeConfig y a)]
          · have h1 : ∀ i : Λ, i.1 ∉ B → mergeConfig x a i = mergeConfig y a i := fun i hi => by
              simp [mergeConfig, hi]
            have h2 : ∀ i : Λ, i.1 ∉ Λ \ B → mergeConfig y a i = mergeConfig y b i := fun i hi => by
              have hiB : i.1 ∈ B := by by_contra hnot; exact hi (Finset.mem_sdiff.mpr ⟨i.2, hnot⟩)
              simp [mergeConfig, hiB]
            rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
              ite_eq_left_iff.mpr (fun hn => absurd h2 hn)]
            have hA1 : (fun z : B => mergeConfig x a ⟨z.1, hB z.2⟩) = x := by funext z; simp [mergeConfig, z.2]
            have hA2 : (fun z : B => mergeConfig y a ⟨z.1, hB z.2⟩) = y := by funext z; simp [mergeConfig, z.2]
            have hE1 : (fun z : {w // w ∈ Λ \ B} => mergeConfig y a ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩) = a := by
              funext z; have hz : z.1 ∉ B := (Finset.mem_sdiff.mp z.2).2; simp [mergeConfig, hz]
            have hE2 : (fun z : {w // w ∈ Λ \ B} => mergeConfig y b ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩) = b := by
              funext z; have hz : z.1 ∉ B := (Finset.mem_sdiff.mp z.2).2; simp [mergeConfig, hz]
            rw [hA1, hA2, hE1, hE2]
            simp only [E₀, Matrix.single, Matrix.of_apply]
            by_cases ha : a = a₀
            · by_cases hb : b = a₀
              · subst ha hb; simp only [and_self, ↓reduceIte, mul_one]
              · subst ha; simp only [hb, Ne.symm hb, and_false, ↓reduceIte, mul_zero]
            · simp only [ha, Ne.symm ha, false_and, ↓reduceIte, mul_zero]
          · intro c _ hc
            by_cases h1 : ∀ i : Λ, i.1 ∉ B → mergeConfig x a i = c i
            · have h2 : ¬∀ i : Λ, i.1 ∉ Λ \ B → c i = mergeConfig y b i := by
                intro h2; apply hc; funext i
                by_cases hi : i.1 ∈ B
                · have hi' : i.1 ∉ Λ \ B := fun h => (Finset.mem_sdiff.mp h).2 hi
                  have hci := h2 i hi'
                  simp only [mergeConfig, hi, ↓reduceDIte] at hci ⊢
                  exact hci
                · have hci := h1 i hi
                  simp only [mergeConfig, hi, ↓reduceDIte] at hci ⊢
                  exact hci.symm
              rw [ite_eq_right_iff.mpr (fun hn => absurd hn h2), mul_zero]
            · rw [ite_eq_right_iff.mpr (fun hn => absurd hn h1), zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hsymm : ∀ p : Config d q B × Config d q (Λ \ B),
            splitEquiv.symm p = mergeConfig p.1 p.2 := fun _ => rfl
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single a₀]
        · refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_eq_single a₀]
          · rw [hsymm, hsymm, hent]; simp only [and_self, ↓reduceIte]
          · intro b _ hb; rw [hsymm, hsymm, hent, if_neg (fun h => hb h.2)]; simp only [norm_zero, zero_pow two_ne_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a _ ha
          refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun b _ => ?_
          rw [hsymm, hsymm, hent, if_neg (fun h => ha h.1)]; simp only [norm_zero, zero_pow two_ne_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h1 := hsNorm_nonneg_21 (embedOp hB A * embedOp Finset.sdiff_subset E₀)
      have h2 := hsNorm_nonneg_21 A
      nlinarith
    refine superOpHSNorm_le_of_bound Φ₀ (superOpHSNorm_nonneg Φ) fun A => ?_
    calc hsNorm (Φ₀ A) = hsNorm (embedOp hB (Φ₀ A) * embedOp Finset.sdiff_subset E₀) := (hs_emb (Φ₀ A)).symm
      _ = hsNorm (Φ (embedOp hB A * embedOp Finset.sdiff_subset E₀)) := by rw [← hΦ₀ A E₀]
      _ ≤ superOpHSNorm Φ * hsNorm (embedOp hB A * embedOp Finset.sdiff_subset E₀) := hsNorm_apply_le Φ _
      _ = superOpHSNorm Φ * hsNorm A := by rw [hs_emb A]
  let c : (B → Fin (4 ^ q)) → (B → Fin (4 ^ q)) → ℂ := pauliSuperOpCoeff B Φ₀
  refine ⟨c, fun u v => (hc_le u v).trans hnorm_le, fun M => ?_⟩
  let Ψ : SuperOp d q Λ :=
    ∑ u : B → Fin (4 ^ q), ∑ v : B → Fin (4 ^ q),
      c u v • ({ toFun := fun X => pauliWordOp hB u * X * pauliWordOp hB v
                 map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
                 map_smul' := fun r X => by simp [Matrix.mul_smul, Matrix.smul_mul] } : SuperOp d q Λ)
  have hagree : ∀ (A : Op d q B) (E : Op d q (Λ \ B)),
      Φ (embedOp hB A * embedOp Finset.sdiff_subset E) =
        Ψ (embedOp hB A * embedOp Finset.sdiff_subset E) := by
    intro A E
    rw [hΦ₀ A E, hexp A]
    simp only [Ψ, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [embedOp_sum_41 hB, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [embedOp_sum_41 hB, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [embedOp_smul hB, Matrix.smul_mul, embedOp_mul hB, embedOp_mul hB,
      ← pauliWordOp_eq_embedOp hB u, ← pauliWordOp_eq_embedOp hB v]
    congr 1
    have hcomm := pauliWordOp_comm_embedOp_sdiff hB v E
    calc pauliWordOp hB u * embedOp hB A * pauliWordOp hB v * embedOp Finset.sdiff_subset E
        = pauliWordOp hB u * embedOp hB A * (pauliWordOp hB v * embedOp Finset.sdiff_subset E) := by
            simp only [Matrix.mul_assoc]
      _ = pauliWordOp hB u * embedOp hB A * (embedOp Finset.sdiff_subset E * pauliWordOp hB v) := by
            rw [hcomm]
      _ = pauliWordOp hB u * (embedOp hB A * embedOp Finset.sdiff_subset E) * pauliWordOp hB v := by
            simp only [Matrix.mul_assoc]
  have heq : Φ M = Ψ M := by
    conv_lhs => rw [matrix_eq_sum_embedOp_prod hB M]
    conv_rhs => rw [matrix_eq_sum_embedOp_prod hB M]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hagree]
  simpa only [Ψ, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk] using heq

/-- Quadratic trace expansion for any `Φ` with `SuperOpSupportedIn B hB Φ`:
`(hsNorm (Φ M))² = Re ∑ u v, c u v * Tr(Mᴴ * pauliWordOp hB u * M * pauliWordOp hB v)`
with `‖c u v‖ ≤ (superOpHSNorm Φ)²`. -/
private lemma hsNorm_sq_superOpSupportedIn_pauli {d q : ℕ} {Λ B : Finset (Site d)} (hB : B ⊆ Λ)
    {Φ : SuperOp d q Λ} (hΦ : SuperOpSupportedIn B hB Φ) :
    ∃ c : (B → Fin (4 ^ q)) → (B → Fin (4 ^ q)) → ℂ,
      (∀ u v, ‖c u v‖ ≤ (superOpHSNorm Φ) ^ 2) ∧
      (∀ M : Op d q Λ, (hsNorm (Φ M)) ^ 2 =
        Complex.re (∑ u : B → Fin (4 ^ q), ∑ v : B → Fin (4 ^ q),
          c u v * (Mᴴ * pauliWordOp hB u * M * pauliWordOp hB v).trace)) := by
  obtain ⟨c₁, _, hΦ_exp⟩ := superOpSupportedIn_pauli_expansion hB hΦ
  let Φadj : SuperOp d q Λ :=
    ∑ u : B → Fin (4 ^ q), ∑ v : B → Fin (4 ^ q),
      star (c₁ u v) • ({ toFun := fun X => pauliWordOp hB u * X * pauliWordOp hB v
                         map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
                         map_smul' := fun r X => by simp [Matrix.mul_smul, Matrix.smul_mul] } : SuperOp d q Λ)
  have hadj : ∀ X Y : Op d q Λ, hsInner (Φadj X) Y = hsInner X (Φ Y) := by
    intro X Y
    rw [hΦ_exp Y]
    simp only [Φadj, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk]
    unfold hsInner
    rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Matrix.conjTranspose_smul, star_star, Matrix.smul_mul, Matrix.trace_smul,
      Matrix.mul_smul, Matrix.trace_smul]
    congr 1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      (pauliWordOp_isHermitian hB u).eq, (pauliWordOp_isHermitian hB v).eq]
    rw [show pauliWordOp hB v * (Xᴴ * pauliWordOp hB u) * Y =
        (pauliWordOp hB v * Xᴴ * pauliWordOp hB u) * Y by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm,
      show Y * (pauliWordOp hB v * Xᴴ * pauliWordOp hB u) =
        (Y * pauliWordOp hB v) * (Xᴴ * pauliWordOp hB u) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hadj_supp : SuperOpSupportedIn B hB Φadj := by
    refine superOpSupportedIn_sum _ _ fun u _ => superOpSupportedIn_sum _ _ fun v _ =>
      superOpSupportedIn_smul _ ?_
    have h1 := superOpSupportedIn_lrMul hB (pauliWordOp (Finset.Subset.refl B) u)
      (pauliWordOp (Finset.Subset.refl B) v)
    simpa only [← pauliWordOp_eq_embedOp hB u, ← pauliWordOp_eq_embedOp hB v] using h1
  have hadj_norm : superOpHSNorm Φadj ≤ superOpHSNorm Φ := by
    refine superOpHSNorm_le_of_bound Φadj (superOpHSNorm_nonneg Φ) fun X => ?_
    by_cases h0 : hsNorm (Φadj X) = 0
    · rw [h0]; exact mul_nonneg (superOpHSNorm_nonneg Φ) (hsNorm_nonneg_21 X)
    · have hpos : 0 < hsNorm (Φadj X) := lt_of_le_of_ne (hsNorm_nonneg_21 _) (Ne.symm h0)
      have hsq : (hsNorm (Φadj X)) ^ 2 = Complex.re (hsInner X (Φ (Φadj X))) := by
        rw [← hadj X (Φadj X)]; exact hsNorm_sq (Φadj X)
      have hcs : Complex.re (hsInner X (Φ (Φadj X))) ≤ hsNorm X * hsNorm (Φ (Φadj X)) := by
        unfold hsInner
        have h1 := trace_re_mul_le_opNorm_mul_trNorm (1 : Op d q Λ) (Xᴴ * Φ (Φadj X))
        rw [Matrix.one_mul] at h1
        have hop1 : opNorm (1 : Op d q Λ) ≤ 1 := by
          unfold opNorm; rw [Matrix.l2_opNorm_def]
          exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp [Matrix.toEuclideanLin]
        have htr := trNorm_mul_le_hsNorm_mul_hsNorm Xᴴ (Φ (Φadj X))
        rw [hsNorm_conjTranspose_21] at htr
        exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_right hop1 (trNorm_nonneg _))
          (by rw [one_mul]; exact htr))
      have h2 := hsNorm_apply_le Φ (Φadj X)
      have h3 : (hsNorm (Φadj X)) ^ 2 ≤ superOpHSNorm Φ * hsNorm X * hsNorm (Φadj X) := by
        have h4 := le_trans hcs (mul_le_mul_of_nonneg_left h2 (hsNorm_nonneg_21 X))
        rw [← hsq] at h4; linarith only [h4]
      nlinarith only [h3, hpos]
  let ΦQ : SuperOp d q Λ := Φadj.comp Φ
  have hΦQ_supp : SuperOpSupportedIn B hB ΦQ := superOpSupportedIn_comp hadj_supp hΦ
  have hΦQ_norm : superOpHSNorm ΦQ ≤ (superOpHSNorm Φ) ^ 2 := by
    calc superOpHSNorm ΦQ ≤ superOpHSNorm Φadj * superOpHSNorm Φ := superOpHSNorm_comp_le Φadj Φ
      _ ≤ superOpHSNorm Φ * superOpHSNorm Φ := mul_le_mul_of_nonneg_right hadj_norm (superOpHSNorm_nonneg Φ)
      _ = (superOpHSNorm Φ) ^ 2 := (sq _).symm
  obtain ⟨c, hc_le, hΦQ_exp⟩ := superOpSupportedIn_pauli_expansion hB hΦQ_supp
  refine ⟨c, fun u v => (hc_le u v).trans hΦQ_norm, fun M => ?_⟩
  have h1 : (hsNorm (Φ M)) ^ 2 = Complex.re (hsInner M (ΦQ M)) := by
    rw [show ΦQ M = Φadj (Φ M) from rfl]
    have h2 : hsInner (Φ M) (Φ M) = hsInner M (Φadj (Φ M)) := by
      have hconj : star (hsInner (Φadj (Φ M)) M) = hsInner M (Φadj (Φ M)) := by
        simp [hsInner, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul]
      have hself : star (hsInner (Φ M) (Φ M)) = hsInner (Φ M) (Φ M) := by
        simp [hsInner, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul]
      rw [← hconj, hadj (Φ M) M, hself]
    rw [← h2]; exact hsNorm_sq (Φ M)
  rw [h1, hΦQ_exp M]
  congr 1
  unfold hsInner
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  congr 1; simp only [Matrix.mul_assoc]

end PauliSuperOpBasis

/-! ### Section 2: `ckgJump` ball cut and `alphaConj D (-1/2)` intertwining & locality -/

section FilteredIntertwine

/-- Uniform `ckgJump` ball locality from `hamiltonian_lr_cut_proved LR 0` and
`alphaConj_adFunc_ckgFilter_eq_integral` (independent of `z : ℝ`). -/
private lemma opNorm_ckgJump_sub_ball_le {d q r₀ : ℕ} {J : ℝ}
    (LR : LiebRobinsonInputs d q r₀ J) :
    ∃ C_j c_j : ℝ, 0 < C_j ∧ 0 < c_j ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)) (x : Site d) (hx : x ∈ Λ)
        (r : ℕ) (u : Fin (4 ^ q)) (z : ℝ),
        let B := ball Λ x r
        have hxB : x ∈ B := Finset.mem_filter.mpr ⟨hx, by simp [l1Dist]⟩
        opNorm (ckgJump (inducedHam I Λ) hx u z -
          embedOp (Finset.filter_subset _ _) (ckgJump (inducedHam I B) hxB u z)) ≤
          C_j * Real.exp (-c_j * (r : ℝ)) := by
  obtain ⟨C_cut, v_cut, c_cut, hC_cut, hv_cut, hc_cut, hcut⟩ := hamiltonian_lr_cut_proved LR 0
  have hint_gauss : Integrable (fun t : ℝ => Real.exp (-t ^ 2) * (|t| * Real.exp (v_cut * |t|))) := by
    have hdom : Integrable (fun t : ℝ => Real.exp ((v_cut + 1) ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
    refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : |t| ≤ Real.exp |t| := by linarith only [Real.add_one_le_exp |t|]
    have h2 : -(t ^ 2) + (v_cut + 1) * |t| ≤ (v_cut + 1) ^ 2 / 2 - (1 / 2 : ℝ) * t ^ 2 := by
      have hsq : 0 ≤ (|t| - (v_cut + 1)) ^ 2 := sq_nonneg _
      have ht2 : |t| ^ 2 = t ^ 2 := sq_abs t
      nlinarith only [hsq, ht2]
    calc Real.exp (-t ^ 2) * (|t| * Real.exp (v_cut * |t|))
        ≤ Real.exp (-t ^ 2) * (Real.exp |t| * Real.exp (v_cut * |t|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp (-t ^ 2 + (v_cut + 1) * |t|) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((v_cut + 1) ^ 2 / 2 - (1 / 2 : ℝ) * t ^ 2) := Real.exp_le_exp.mpr h2
      _ = Real.exp ((v_cut + 1) ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
          rw [sub_eq_add_neg, Real.exp_add, neg_mul]
  let I_g : ℝ := ∫ t : ℝ, Real.exp (-t ^ 2) * (|t| * Real.exp (v_cut * |t|))
  have hIg_nn : 0 ≤ I_g := integral_nonneg fun t => by positivity
  let C_j : ℝ := (ckgFilterConst / Real.sqrt Real.pi) * C_cut * (I_g + 1)
  have hCj_pos : 0 < C_j := by
    have := ckgFilterConst_pos; positivity
  refine ⟨C_j, c_cut, hCj_pos, hc_cut, ?_⟩
  intro I Λ x hx r u z B hxB
  have hD : (inducedHam I Λ).IsHermitian := inducedHam_isHermitian I Λ
  have hDB : (inducedHam I B).IsHermitian := inducedHam_isHermitian I B
  have hB_sub : B ⊆ Λ := Finset.filter_subset _ _
  have hDB_emb_H : (embedOp hB_sub (inducedHam I B)).IsHermitian := embedOp_isHermitian hB_sub hDB
  have hjump_emb : embedOp hB_sub (ckgJump (inducedHam I B) hxB u z) =
      adFunc (embedOp hB_sub (inducedHam I B)) (fun k => ckgFilter ckgFilterConst k z) (onSitePauli hx u) := by
    unfold ckgJump
    rw [← adFunc_ckgFilter_embedOp hB_sub hDB (onSitePauli hxB u) z]
    congr 1
    rw [onSitePauli_eq_embedOp hxB u, onSitePauli_eq_embedOp hx u]
    exact (embedOp_trans (Finset.singleton_subset_iff.mpr hxB) hB_sub _).symm
  change opNorm (ckgJump (inducedHam I Λ) hx u z - embedOp hB_sub (ckgJump (inducedHam I B) hxB u z)) ≤ _
  rw [hjump_emb]
  have hrep1 := alphaConj_adFunc_ckgFilter_eq_integral hD (onSitePauli hx u) 0 z
  have hrep2 := alphaConj_adFunc_ckgFilter_eq_integral hDB_emb_H (onSitePauli hx u) 0 z
  rw [show Complex.I * ((0 : ℝ) : ℂ) = 0 by simp, alphaConj_zero hD] at hrep1
  rw [show Complex.I * ((0 : ℝ) : ℂ) = 0 by simp, alphaConj_zero hDB_emb_H] at hrep2
  change opNorm (adFunc (inducedHam I Λ) (fun k => ckgFilter ckgFilterConst k z) (onSitePauli hx u) -
    adFunc (embedOp hB_sub (inducedHam I B)) (fun k => ckgFilter ckgFilterConst k z) (onSitePauli hx u)) ≤ _
  rw [hrep1, hrep2, ← smul_sub,
    ← integral_sub (ckgFilter_integrable_time hD (onSitePauli hx u) 0 z)
      (ckgFilter_integrable_time hDB_emb_H (onSitePauli hx u) 0 z)]
  unfold opNorm
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos ckgFilterConst_pos (Real.sqrt_pos.mpr Real.pi_pos))]
  have hball0 : ball Λ x 0 = {x} := by
    ext w; simp only [ball, Finset.mem_filter, Finset.mem_singleton, Nat.le_zero]
    exact ⟨fun ⟨_, h⟩ => ((proof_core_lattice_and_coloring.1 d x w x).2.2.2.mp h).symm,
      fun h => by rw [h]; exact ⟨hx, (proof_core_lattice_and_coloring.1 d x x x).1⟩⟩
  have hx0 : x ∈ ball Λ x 0 := by rw [hball0]; exact Finset.mem_singleton_self x
  let O₀ : Op d q (ball Λ x 0) := onSitePauli hx0 u
  have hO₀_emb : embedOp (Finset.filter_subset _ _) O₀ = onSitePauli hx u := by
    rw [show O₀ = onSitePauli hx0 u from rfl, onSitePauli_eq_embedOp hx0 u, onSitePauli_eq_embedOp hx u]
    exact (embedOp_trans (Finset.singleton_subset_iff.mpr hx0) (Finset.filter_subset _ _) _).symm
  have hO₀_norm : opNorm O₀ ≤ 1 := opNorm_onSitePauli_le_one hx0 u
  let g : ℝ → Op d q Λ := fun t =>
    Complex.exp (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ)) •
        alphaConj (inducedHam I Λ) (Complex.I * ((t + 0 : ℝ) : ℂ)) (onSitePauli hx u) -
      Complex.exp (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ)) •
        alphaConj (embedOp hB_sub (inducedHam I B)) (Complex.I * ((t + 0 : ℝ) : ℂ)) (onSitePauli hx u)
  have hpt : ∀ t : ℝ,
      ‖g t‖ ≤ (C_cut * Real.exp (-c_cut * (r : ℝ))) * (Real.exp (-t ^ 2) * (|t| * Real.exp (v_cut * |t|))) := by
    intro t
    dsimp only [g]
    rw [← smul_sub, add_zero, norm_smul]
    have hexp_norm : ‖Complex.exp (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ))‖ = Real.exp (-t ^ 2) := by
      rw [Complex.norm_exp]; congr 1
      simp [Complex.sub_re, Complex.mul_re, sq]
    rw [hexp_norm]
    have hct := hcut I Λ ∅ (Finset.empty_subset Λ) x hx r (Nat.zero_le r) 0 O₀ t
      Matrix.isHermitian_zero (Finset.disjoint_empty_right _)
    rw [embedOp_zero, add_zero, hO₀_emb] at hct
    have hct1 : ‖alphaConj (inducedHam I Λ) (Complex.I * (t : ℂ)) (onSitePauli hx u) -
        alphaConj (embedOp hB_sub (inducedHam I B)) (Complex.I * (t : ℂ)) (onSitePauli hx u)‖ ≤
        C_cut * |t| * Real.exp (v_cut * |t| - c_cut * (r : ℝ)) :=
      le_trans hct (mul_le_of_le_one_right (by positivity) hO₀_norm)
    calc Real.exp (-t ^ 2) * ‖alphaConj (inducedHam I Λ) (Complex.I * (t : ℂ)) (onSitePauli hx u) -
          alphaConj (embedOp hB_sub (inducedHam I B)) (Complex.I * (t : ℂ)) (onSitePauli hx u)‖
        ≤ Real.exp (-t ^ 2) * (C_cut * |t| * Real.exp (v_cut * |t| - c_cut * (r : ℝ))) :=
          mul_le_mul_of_nonneg_left hct1 (Real.exp_pos _).le
      _ = (C_cut * Real.exp (-c_cut * (r : ℝ))) * (Real.exp (-t ^ 2) * (|t| * Real.exp (v_cut * |t|))) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
  have hint_diff : Integrable g :=
    (ckgFilter_integrable_time hD (onSitePauli hx u) 0 z).sub
      (ckgFilter_integrable_time hDB_emb_H (onSitePauli hx u) 0 z)
  have hint_le : ‖∫ t : ℝ, g t‖ ≤ (C_cut * Real.exp (-c_cut * (r : ℝ))) * I_g := by
    refine (norm_integral_le_integral_norm g).trans ?_
    refine (integral_mono hint_diff.norm (hint_gauss.const_mul _) hpt).trans_eq ?_
    rw [integral_const_mul]
  change (ckgFilterConst / Real.sqrt Real.pi) * ‖∫ t : ℝ, g t‖ ≤ _
  calc (ckgFilterConst / Real.sqrt Real.pi) * ‖∫ t : ℝ, g t‖
      ≤ (ckgFilterConst / Real.sqrt Real.pi) * ((C_cut * Real.exp (-c_cut * (r : ℝ))) * I_g) :=
        mul_le_mul_of_nonneg_left hint_le (by have := ckgFilterConst_pos; positivity)
    _ ≤ (ckgFilterConst / Real.sqrt Real.pi) * ((C_cut * Real.exp (-c_cut * (r : ℝ))) * (I_g + 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by have := ckgFilterConst_pos; positivity)
        exact mul_le_mul_of_nonneg_left (by linarith only) (by positivity)
    _ = C_j * Real.exp (-c_cut * (r : ℝ)) := by dsimp only [C_j]; ring

/-- Single-letter `alphaConj D (-1/2)` bounds: norm, intertwining with `Y`, and ball cut. -/
private lemma alphaConj_negHalf_filteredLetter_bounds {d q r₀ : ℕ} {J : ℝ}
    (I : Interaction d q r₀ J) (Λ B₂ : Finset (Site d)) (hB₂ : B₂ ⊆ Λ)
    {x : Site d} (hxB₂ : x ∈ B₂) (u : Fin (4 ^ q))
    {L_cut : ℝ} (hLcut : 1 ≤ L_cut)
    {C_j c_j : ℝ} (hCj : 0 < C_j) (hcj : 0 < c_j) {r_sep : ℕ}
    (hball_sub : ball Λ x r_sep ⊆ B₂)
    (hjump_cut : ∀ (Λ' : Finset (Site d)) (hx' : x ∈ Λ') (z : ℝ),
      let B' := ball Λ' x r_sep
      have hxB' : x ∈ B' := Finset.mem_filter.mpr ⟨hx', by simp [l1Dist]⟩
      opNorm (ckgJump (inducedHam I Λ') hx' u z -
        embedOp (Finset.filter_subset _ _) (ckgJump (inducedHam I B') hxB' u z)) ≤
        C_j * Real.exp (-c_j * (r_sep : ℝ)))
    (Y : Op d q Λ) {ε_pt : ℝ} (hε_nn : 0 ≤ ε_pt)
    (hpt : u ≠ 0 → ∀ z : ℝ, |z| ≤ L_cut + 2 →
      hsNorm (ckgB (inducedHam I Λ) (hB₂ hxB₂) u 0 z Y) ≤ ε_pt) :
    let D := inducedHam I Λ
    let D₂ := inducedHam I B₂
    let Xu := filteredLetter D (hB₂ hxB₂) u L_cut
    let Xu₂ := filteredLetter D₂ hxB₂ u L_cut
    opNorm (alphaConj D (-(1 / 2 : ℂ)) Xu) ≤ Real.exp (2 * L_cut + 1) ∧
    hsNorm (alphaConj D (-(1 / 2 : ℂ)) Xu * Y - Y * Xu) ≤
      2 * L_cut * ckgLetterNorm * Real.exp (L_cut / 2 + 1) * ε_pt ∧
    opNorm (alphaConj D (-(1 / 2 : ℂ)) Xu - embedOp hB₂ (alphaConj D₂ (-(1 / 2 : ℂ)) Xu₂)) ≤
      4 * L_cut * ckgLetterNorm * Real.exp (L_cut / 2 + 1) * C_j * Real.exp (-c_j * (r_sep : ℝ)) := by
  intro D D₂ Xu Xu₂
  have hD : D.IsHermitian := inducedHam_isHermitian I Λ
  have hD₂ : D₂.IsHermitian := inducedHam_isHermitian I B₂
  have hckg_pos : 0 < ckgFilterConst := ckgFilterConst_pos
  have hshift : ∀ (n : Type) [Fintype n] [DecidableEq n] (H A : Matrix n n ℂ), H.IsHermitian →
      ∀ z : ℝ, alphaConj H (-(1 / 2 : ℂ)) (adFunc H (fun k => ckgFilter ckgFilterConst k z) A) =
        ((Real.exp (-z / 2 + 1 / 4) : ℝ) : ℂ) • adFunc H (fun k => ckgFilter ckgFilterConst k (z - 1)) A := by
    intro n _ _ H A hH z
    have h1 := alphaConj_adFunc_ckgFilter hH ckgFilterConst (-1 / 2 : ℝ) z A
    convert h1 using 2
    · push_cast; ring
    · congr 1; ring
    · congr 1; ext k; congr 1; ring
  by_cases hu : u = 0
  · subst hu
    have hXu : Xu = 1 := by simp [Xu, filteredLetter]
    have hXu₂ : Xu₂ = 1 := by simp [Xu₂, filteredLetter]
    rw [hXu, hXu₂, alphaConj_one_21 hD, alphaConj_one_21 hD₂, embedOp_one hB₂,
      Matrix.one_mul, Matrix.mul_one, sub_self, sub_self, hsNorm_zero]
    have hop1 : opNorm (1 : Op d q Λ) ≤ 1 := by
      unfold opNorm; rw [Matrix.l2_opNorm_def]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp [Matrix.toEuclideanLin]
    have hop0 : opNorm (0 : Op d q Λ) = 0 := by unfold opNorm; exact norm_zero
    rw [hop0]
    exact ⟨hop1.trans (Real.one_le_exp (by linarith only [hLcut])),
      by have := ckgLetterNorm_pos; positivity,
      by have := ckgLetterNorm_pos; positivity⟩
  · have hXu : Xu = ((ckgLetterNorm : ℝ) : ℂ) • ∫ z in Set.Icc (-L_cut) L_cut, ckgJump D (hB₂ hxB₂) u z := by
      simp [Xu, filteredLetter, hu]
    have hXu₂ : Xu₂ = ((ckgLetterNorm : ℝ) : ℂ) • ∫ z in Set.Icc (-L_cut) L_cut, ckgJump D₂ hxB₂ u z := by
      simp [Xu₂, filteredLetter, hu]
    obtain ⟨hint_J, _⟩ := integral_ckgJump_eq I Λ (hB₂ hxB₂) u
    obtain ⟨hint_J₂, _⟩ := integral_ckgJump_eq I B₂ hxB₂ u
    let alphaCLM : Op d q Λ →L[ℂ] Op d q Λ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M => alphaConj D (-(1 / 2 : ℂ)) M
          map_add' := fun A B => by unfold alphaConj; rw [Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun c A => by unfold alphaConj; rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
    let alphaCLM₂ : Op d q B₂ →L[ℂ] Op d q B₂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M => alphaConj D₂ (-(1 / 2 : ℂ)) M
          map_add' := fun A B => by unfold alphaConj; rw [Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun c A => by unfold alphaConj; rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
    let embCLM : Op d q B₂ →L[ℂ] Op d q Λ :=
      LinearMap.toContinuousLinearMap
        { toFun := embedOp hB₂
          map_add' := embedOp_add hB₂
          map_smul' := embedOp_smul hB₂ }
    have hαXu : alphaConj D (-(1 / 2 : ℂ)) Xu =
        ((ckgLetterNorm : ℝ) : ℂ) • ∫ z in Set.Icc (-L_cut) L_cut,
          ((Real.exp (-z / 2 + 1 / 4) : ℝ) : ℂ) • ckgJump D (hB₂ hxB₂) u (z - 1) := by
      change alphaCLM Xu = _
      rw [hXu, map_smul, ← alphaCLM.integral_comp_comm hint_J.integrableOn]
      congr 1; refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun z _ => ?_
      change alphaConj D (-(1 / 2 : ℂ)) (adFunc D (fun k => ckgFilter ckgFilterConst k z) (onSitePauli (hB₂ hxB₂) u)) = _
      exact hshift _ D (onSitePauli (hB₂ hxB₂) u) hD z
    have hαXu₂ : embedOp hB₂ (alphaConj D₂ (-(1 / 2 : ℂ)) Xu₂) =
        ((ckgLetterNorm : ℝ) : ℂ) • ∫ z in Set.Icc (-L_cut) L_cut,
          ((Real.exp (-z / 2 + 1 / 4) : ℝ) : ℂ) • embedOp hB₂ (ckgJump D₂ hxB₂ u (z - 1)) := by
      change embCLM (alphaCLM₂ Xu₂) = _
      rw [hXu₂, map_smul, map_smul, ← alphaCLM₂.integral_comp_comm hint_J₂.integrableOn,
        ← embCLM.integral_comp_comm (alphaCLM₂.integrable_comp hint_J₂.integrableOn)]
      congr 1; refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun z _ => ?_
      change embedOp hB₂ (alphaConj D₂ (-(1 / 2 : ℂ)) (adFunc D₂ (fun k => ckgFilter ckgFilterConst k z) (onSitePauli hxB₂ u))) = _
      rw [hshift _ D₂ (onSitePauli hxB₂ u) hD₂ z, embedOp_smul hB₂]; rfl
    have hfin : MeasureTheory.volume (Set.Icc (-L_cut) L_cut) < ⊤ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    have hvol : MeasureTheory.volume.real (Set.Icc (-L_cut) L_cut) = 2 * L_cut := by
      rw [MeasureTheory.Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith only [hLcut])]; ring
    have hexp_z : ∀ z ∈ Set.Icc (-L_cut) L_cut, Real.exp (-z / 2 + 1 / 4) ≤ Real.exp (L_cut / 2 + 1) :=
      fun z hz => Real.exp_le_exp.mpr (by linarith only [hz.1])
    have hint_s : IntegrableOn (fun z : ℝ => ((Real.exp (-z / 2 + 1 / 4) : ℝ) : ℂ) •
        ckgJump D (hB₂ hxB₂) u (z - 1)) (Set.Icc (-L_cut) L_cut) := by
      refine (alphaCLM.integrable_comp hint_J.integrableOn).congr (Filter.Eventually.of_forall fun z => ?_)
      change alphaConj D (-(1 / 2 : ℂ)) (adFunc D (fun k => ckgFilter ckgFilterConst k z) (onSitePauli (hB₂ hxB₂) u)) = _
      exact hshift _ D (onSitePauli (hB₂ hxB₂) u) hD z
    refine ⟨?_, ?_, ?_⟩
    · -- Part 1: `opNorm (alphaConj D (-1/2) Xu) ≤ exp (2 * L_cut + 1)`
      rw [hαXu]
      unfold opNorm
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ckgLetterNorm_pos]
      have hpt1 : ∀ z ∈ Set.Icc (-L_cut) L_cut,
          ‖((Real.exp (-z / 2 + 1 / 4) : ℝ) : ℂ) • ckgJump D (hB₂ hxB₂) u (z - 1)‖ ≤
            ckgFilterConst * Real.exp (L_cut / 2 + 1) := by
        intro z hz
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have hJle : ‖ckgJump D (hB₂ hxB₂) u (z - 1)‖ ≤ ckgFilterConst := by
          have h1 := opNorm_adFunc_ckgFilter_le hD ckgFilterConst (z - 1) (onSitePauli (hB₂ hxB₂) u)
          rw [abs_of_pos hckg_pos] at h1
          exact h1.trans ((mul_le_mul_of_nonneg_left (opNorm_onSitePauli_le_one (hB₂ hxB₂) u)
            hckg_pos.le).trans (mul_one _).le)
        calc Real.exp (-z / 2 + 1 / 4) * ‖ckgJump D (hB₂ hxB₂) u (z - 1)‖
            ≤ Real.exp (L_cut / 2 + 1) * ckgFilterConst :=
              mul_le_mul (hexp_z z hz) hJle (norm_nonneg _) (Real.exp_pos _).le
          _ = ckgFilterConst * Real.exp (L_cut / 2 + 1) := mul_comm _ _
      have hint_le : ‖∫ z in Set.Icc (-L_cut) L_cut,
            ((Real.exp (-z / 2 + 1 / 4) : ℝ) : ℂ) • ckgJump D (hB₂ hxB₂) u (z - 1)‖ ≤
          (2 * L_cut) * (ckgFilterConst * Real.exp (L_cut / 2 + 1)) := by
        refine (norm_integral_le_integral_norm _).trans ?_
        have hconst1 : IntegrableOn (fun _ : ℝ => ckgFilterConst * Real.exp (L_cut / 2 + 1))
            (Set.Icc (-L_cut) L_cut) := integrableOn_const hfin.ne
        refine (MeasureTheory.setIntegral_mono_on hint_s.norm hconst1
          measurableSet_Icc hpt1).trans_eq ?_
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, hvol]
      have hcoeff : ckgLetterNorm * (2 * L_cut) * ckgFilterConst ≤ L_cut := by
        unfold ckgLetterNorm
        have hpi1 : (1 : ℝ) ≤ Real.sqrt Real.pi := by
          have h1 : (1 : ℝ) ≤ Real.pi := by linarith only [Real.two_le_pi]
          have hsq := Real.sq_sqrt Real.pi_pos.le
          nlinarith only [h1, hsq, Real.sqrt_nonneg Real.pi]
        have hmul : (ckgFilterConst * 2 * Real.sqrt Real.pi)⁻¹ * (2 * L_cut) * ckgFilterConst =
            L_cut / Real.sqrt Real.pi := by
          field_simp [hckg_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
        rw [hmul, div_le_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)]
        nlinarith only [hpi1, hLcut]
      have hL_exp : L_cut ≤ Real.exp L_cut := by linarith only [Real.add_one_le_exp L_cut]
      calc ckgLetterNorm * ‖∫ z in Set.Icc (-L_cut) L_cut, _‖
          ≤ ckgLetterNorm * ((2 * L_cut) * (ckgFilterConst * Real.exp (L_cut / 2 + 1))) :=
            mul_le_mul_of_nonneg_left hint_le ckgLetterNorm_pos.le
        _ = (ckgLetterNorm * (2 * L_cut) * ckgFilterConst) * Real.exp (L_cut / 2 + 1) := by ring
        _ ≤ L_cut * Real.exp (L_cut / 2 + 1) := mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
        _ ≤ Real.exp L_cut * Real.exp (L_cut / 2 + 1) := mul_le_mul_of_nonneg_right hL_exp (Real.exp_pos _).le
        _ = Real.exp (L_cut + (L_cut / 2 + 1)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (2 * L_cut + 1) := Real.exp_le_exp.mpr (by linarith only [hLcut])
    · -- Part 2: `hsNorm (alphaConj D (-1/2) Xu * Y - Y * Xu) ≤ 2 * L_cut * ckgLetterNorm * exp (L_cut/2 + 1) * ε_pt`
      let intCLM : Op d q Λ →L[ℂ] Op d q Λ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun M => alphaConj D (-(1 / 2 : ℂ)) M * Y - Y * M
            map_add' := fun A B => by unfold alphaConj; simp only [Matrix.mul_add, Matrix.add_mul]; abel
            map_smul' := fun c A => by unfold alphaConj; simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub]; rfl }
      have hpull : alphaConj D (-(1 / 2 : ℂ)) Xu * Y - Y * Xu =
          ((ckgLetterNorm : ℝ) : ℂ) • ∫ z in Set.Icc (-L_cut) L_cut, intCLM (ckgJump D (hB₂ hxB₂) u z) := by
        change intCLM Xu = _
        rw [hXu, map_smul, ← intCLM.integral_comp_comm hint_J.integrableOn]
      rw [hpull, hsNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ckgLetterNorm_pos]
      have hint_I : IntegrableOn (fun z : ℝ => intCLM (ckgJump D (hB₂ hxB₂) u z)) (Set.Icc (-L_cut) L_cut) :=
        intCLM.integrable_comp hint_J.integrableOn
      have hpt2 : ∀ z ∈ Set.Icc (-L_cut) L_cut,
          hsNorm (intCLM (ckgJump D (hB₂ hxB₂) u z)) ≤ Real.exp (L_cut / 2 + 1) * ε_pt := by
        intro z hz
        -- Show `intCLM (J_z) = exp(-z/2 + 1/4) • ckgB D hx u 0 (z - 1) Y`!
        have hid : intCLM (ckgJump D (hB₂ hxB₂) u z) =
            ((Real.exp (-z / 2 + 1 / 4) : ℝ) : ℂ) • ckgB D (hB₂ hxB₂) u 0 (z - 1) Y := by
          change alphaConj D (-(1 / 2 : ℂ)) (adFunc D (fun k => ckgFilter ckgFilterConst k z) (onSitePauli (hB₂ hxB₂) u)) * Y -
            Y * ckgJump D (hB₂ hxB₂) u z = _
          rw [hshift _ D (onSitePauli (hB₂ hxB₂) u) hD z]
          have hright : ((Real.exp (-z / 2 + 1 / 4) : ℝ) : ℂ) •
              alphaConj D (Complex.I * ((0 : ℝ) : ℂ) + (1 / 2 : ℂ)) (ckgJump D (hB₂ hxB₂) u (z - 1)) =
              ckgJump D (hB₂ hxB₂) u z := by
            have h1 : Complex.I * ((0 : ℝ) : ℂ) + (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
            rw [h1]
            unfold ckgJump
            rw [alphaConj_adFunc_ckgFilter hD ckgFilterConst (1 / 2 : ℝ) (z - 1) (onSitePauli (hB₂ hxB₂) u),
              smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
            have harg : -z / 2 + 1 / 4 + ((1 / 2 : ℝ) * (z - 1) + (1 / 2 : ℝ) ^ 2) = 0 := by ring
            have hzarg : z - 1 + 2 * (1 / 2 : ℝ) = z := by ring
            rw [harg, Real.exp_zero, hzarg]; simp
          have hleft : alphaConj D (Complex.I * ((0 : ℝ) : ℂ)) (ckgJump D (hB₂ hxB₂) u (z - 1)) =
              ckgJump D (hB₂ hxB₂) u (z - 1) := by
            rw [show Complex.I * ((0 : ℝ) : ℂ) = 0 by simp, alphaConj_zero hD]
          change _ = ((Real.exp (-z / 2 + 1 / 4) : ℝ) : ℂ) •
            (alphaConj D (Complex.I * ((0 : ℝ) : ℂ)) (ckgJump D (hB₂ hxB₂) u (z - 1)) * Y -
             Y * alphaConj D (Complex.I * ((0 : ℝ) : ℂ) + (1 / 2 : ℂ)) (ckgJump D (hB₂ hxB₂) u (z - 1)))
          rw [hleft, smul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul, hright]; rfl
        rw [hid, hsNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have hz1 : |z - 1| ≤ L_cut + 2 := by
          rw [abs_le]; constructor <;> linarith only [hz.1, hz.2]
        exact mul_le_mul (hexp_z z hz) (hpt hu (z - 1) hz1) (hsNorm_nonneg_21 _) (Real.exp_pos _).le
      let toVec : Op d q Λ →L[ℝ] EuclideanSpace ℂ (Config d q Λ × Config d q Λ) :=
        LinearMap.toContinuousLinearMap
          { toFun := fun M => WithLp.toLp 2 (fun p : Config d q Λ × Config d q Λ => M p.1 p.2)
            map_add' := fun A B => by ext ⟨a, b⟩; rfl
            map_smul' := fun r A => by ext ⟨a, b⟩; rfl }
      have htoVec_norm : ∀ M : Op d q Λ, ‖toVec M‖ = hsNorm M := fun M => by
        have hsq : ‖toVec M‖ ^ 2 = (hsNorm M) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, hsNorm_sq_eq_sum_21]; rfl
        nlinarith only [hsq, norm_nonneg (toVec M), hsNorm_nonneg_21 M]
      have hint_hs : hsNorm (∫ z in Set.Icc (-L_cut) L_cut, intCLM (ckgJump D (hB₂ hxB₂) u z)) ≤
          (2 * L_cut) * (Real.exp (L_cut / 2 + 1) * ε_pt) := by
        rw [← htoVec_norm, ← toVec.integral_comp_comm hint_I]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hint_v := (toVec.integrable_comp hint_I).norm
        have hconst : IntegrableOn (fun _ : ℝ => Real.exp (L_cut / 2 + 1) * ε_pt) (Set.Icc (-L_cut) L_cut) :=
          integrableOn_const hfin.ne
        refine (MeasureTheory.setIntegral_mono_on hint_v hconst
          measurableSet_Icc fun z hz => ?_).trans_eq ?_
        · exact (htoVec_norm _).le.trans (hpt2 z hz)
        · rw [MeasureTheory.setIntegral_const, smul_eq_mul, hvol]
      calc ckgLetterNorm * hsNorm (∫ z in Set.Icc (-L_cut) L_cut, _)
          ≤ ckgLetterNorm * ((2 * L_cut) * (Real.exp (L_cut / 2 + 1) * ε_pt)) :=
            mul_le_mul_of_nonneg_left hint_hs ckgLetterNorm_pos.le
        _ = 2 * L_cut * ckgLetterNorm * Real.exp (L_cut / 2 + 1) * ε_pt := by ring
    · -- Part 3: ball locality of `alphaConj D (-1/2) Xu`
      rw [hαXu, hαXu₂, ← smul_sub]
      have hint2 : IntegrableOn (fun z : ℝ => ((Real.exp (-z / 2 + 1 / 4) : ℝ) : ℂ) •
          embedOp hB₂ (ckgJump D₂ hxB₂ u (z - 1))) (Set.Icc (-L_cut) L_cut) := by
        refine (embCLM.integrable_comp (alphaCLM₂.integrable_comp hint_J₂.integrableOn)).congr
          (Filter.Eventually.of_forall fun z => ?_)
        change embedOp hB₂ (alphaConj D₂ (-(1 / 2 : ℂ)) (adFunc D₂ (fun k => ckgFilter ckgFilterConst k z) (onSitePauli hxB₂ u))) = _
        rw [hshift _ D₂ (onSitePauli hxB₂ u) hD₂ z, embedOp_smul hB₂]; rfl
      rw [← MeasureTheory.integral_sub hint_s hint2]
      unfold opNorm
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ckgLetterNorm_pos]
      have hball_eq : ball B₂ x r_sep = ball Λ x r_sep := by
        ext w; simp only [ball, Finset.mem_filter]
        exact ⟨fun ⟨hwB, hd⟩ => ⟨hB₂ hwB, hd⟩, fun ⟨hwΛ, hd⟩ =>
          ⟨hball_sub (Finset.mem_filter.mpr ⟨hwΛ, hd⟩), hd⟩⟩
      have hpt3 : ∀ z ∈ Set.Icc (-L_cut) L_cut,
          ‖((Real.exp (-z / 2 + 1 / 4) : ℝ) : ℂ) • ckgJump D (hB₂ hxB₂) u (z - 1) -
            ((Real.exp (-z / 2 + 1 / 4) : ℝ) : ℂ) • embedOp hB₂ (ckgJump D₂ hxB₂ u (z - 1))‖ ≤
            Real.exp (L_cut / 2 + 1) * (2 * C_j * Real.exp (-c_j * (r_sep : ℝ))) := by
        intro z hz
        rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have hc1 := hjump_cut Λ (hB₂ hxB₂) (z - 1)
        have hc2 := hjump_cut B₂ hxB₂ (z - 1)
        have hmid_eq : embedOp (Finset.filter_subset _ _)
              (ckgJump (inducedHam I (ball Λ x r_sep)) (Finset.mem_filter.mpr ⟨hB₂ hxB₂, by simp [l1Dist]⟩) u (z - 1)) =
            embedOp hB₂ (embedOp (Finset.filter_subset _ _)
              (ckgJump (inducedHam I (ball B₂ x r_sep)) (Finset.mem_filter.mpr ⟨hxB₂, by simp [l1Dist]⟩) u (z - 1))) := by
          have hgen : ∀ {S₁ S₂ : Finset (Site d)} (h₁ : S₁ ⊆ Λ) (h₂ : S₂ ⊆ B₂)
              (hx₁ : x ∈ S₁) (hx₂ : x ∈ S₂), S₂ = S₁ →
              embedOp h₁ (ckgJump (inducedHam I S₁) hx₁ u (z - 1)) =
                embedOp hB₂ (embedOp h₂ (ckgJump (inducedHam I S₂) hx₂ u (z - 1))) := by
            rintro S₁ S₂ h₁ h₂ hx₁ hx₂ rfl
            exact embedOp_trans h₂ hB₂ _
          exact hgen (Finset.filter_subset _ _) (Finset.filter_subset _ _) _ _ hball_eq
        have hdiff_le : opNorm (ckgJump D (hB₂ hxB₂) u (z - 1) - embedOp hB₂ (ckgJump D₂ hxB₂ u (z - 1))) ≤
            2 * C_j * Real.exp (-c_j * (r_sep : ℝ)) := by
          have hsp : ckgJump D (hB₂ hxB₂) u (z - 1) - embedOp hB₂ (ckgJump D₂ hxB₂ u (z - 1)) =
              (ckgJump D (hB₂ hxB₂) u (z - 1) - embedOp (Finset.filter_subset _ _)
                (ckgJump (inducedHam I (ball Λ x r_sep)) (Finset.mem_filter.mpr ⟨hB₂ hxB₂, by simp [l1Dist]⟩) u (z - 1))) -
              embedOp hB₂ (ckgJump D₂ hxB₂ u (z - 1) - embedOp (Finset.filter_subset _ _)
                (ckgJump (inducedHam I (ball B₂ x r_sep)) (Finset.mem_filter.mpr ⟨hxB₂, by simp [l1Dist]⟩) u (z - 1))) := by
            rw [← embedOp_sub_21 hB₂, ← hmid_eq]; abel
          rw [hsp]
          have h2 : opNorm (embedOp hB₂ (ckgJump D₂ hxB₂ u (z - 1) - embedOp (Finset.filter_subset _ _)
              (ckgJump (inducedHam I (ball B₂ x r_sep)) (Finset.mem_filter.mpr ⟨hxB₂, by simp [l1Dist]⟩) u (z - 1)))) ≤
              C_j * Real.exp (-c_j * (r_sep : ℝ)) :=
            le_trans (opNorm_embedOp_le hB₂ _) hc2
          calc opNorm _ ≤ opNorm _ + opNorm _ := opNorm_sub_le _ _
            _ ≤ C_j * Real.exp (-c_j * (r_sep : ℝ)) + C_j * Real.exp (-c_j * (r_sep : ℝ)) := add_le_add hc1 h2
            _ = 2 * C_j * Real.exp (-c_j * (r_sep : ℝ)) := by ring
        exact mul_le_mul (hexp_z z hz) hdiff_le (norm_nonneg _) (Real.exp_pos _).le
      have hint_le : ‖∫ z in Set.Icc (-L_cut) L_cut,
            (((Real.exp (-z / 2 + 1 / 4) : ℝ) : ℂ) • ckgJump D (hB₂ hxB₂) u (z - 1) -
             ((Real.exp (-z / 2 + 1 / 4) : ℝ) : ℂ) • embedOp hB₂ (ckgJump D₂ hxB₂ u (z - 1)))‖ ≤
          (2 * L_cut) * (Real.exp (L_cut / 2 + 1) * (2 * C_j * Real.exp (-c_j * (r_sep : ℝ)))) := by
        refine (norm_integral_le_integral_norm _).trans ?_
        have hconst3 : IntegrableOn
            (fun _ : ℝ => Real.exp (L_cut / 2 + 1) * (2 * C_j * Real.exp (-c_j * (r_sep : ℝ))))
            (Set.Icc (-L_cut) L_cut) := integrableOn_const hfin.ne
        refine (MeasureTheory.setIntegral_mono_on (hint_s.sub hint2).norm hconst3
          measurableSet_Icc hpt3).trans_eq ?_
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, hvol]
      calc ckgLetterNorm * ‖∫ z in Set.Icc (-L_cut) L_cut, _‖
          ≤ ckgLetterNorm * ((2 * L_cut) * (Real.exp (L_cut / 2 + 1) * (2 * C_j * Real.exp (-c_j * (r_sep : ℝ))))) :=
            mul_le_mul_of_nonneg_left hint_le ckgLetterNorm_pos.le
        _ = 4 * L_cut * ckgLetterNorm * Real.exp (L_cut / 2 + 1) * C_j * Real.exp (-c_j * (r_sep : ℝ)) := by ring

/-- Telescoping list-product lemma for `opNorm (A.prod - B.prod)`. -/
private lemma opNorm_list_prod_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    (l₁ l₂ : List (Matrix n n ℂ)) (hlen : l₁.length = l₂.length) {M δ : ℝ}
    (hM : 1 ≤ M) (hδ : 0 ≤ δ)
    (hb₁ : ∀ A ∈ l₁, opNorm A ≤ M) (hb₂ : ∀ B ∈ l₂, opNorm B ≤ M)
    (hdiff : ∀ i (h₁ : i < l₁.length) (h₂ : i < l₂.length), opNorm (l₁[i] - l₂[i]) ≤ δ) :
    opNorm (l₁.prod - l₂.prod) ≤ (l₁.length : ℝ) * M ^ l₁.length * δ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp [opNorm]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : as.length = bs.length := Nat.succ.inj hlen
      have hprod_le : ∀ (l : List (Matrix n n ℂ)), (∀ X ∈ l, opNorm X ≤ M) → opNorm l.prod ≤ M ^ l.length := by
        intro l hl; induction l with
        | nil =>
          simp only [List.prod_nil, List.length_nil, pow_zero]
          unfold opNorm; rw [Matrix.l2_opNorm_def]
          exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp [Matrix.toEuclideanLin]
        | cons x xs ihx =>
          rw [List.prod_cons, List.length_cons, pow_succ']
          exact le_trans (opNorm_mul_le x xs.prod)
            (mul_le_mul (hl x (List.mem_cons_self ..)) (ihx fun y hy => hl y (List.mem_cons_of_mem _ hy))
              (opNorm_nonneg _) (by positivity))
      have hsp : (a :: as).prod - (b :: bs).prod = (a - b) * as.prod + b * (as.prod - bs.prod) := by
        simp only [List.prod_cons, Matrix.sub_mul, Matrix.mul_sub]; abel
      rw [hsp]
      have h1 : opNorm ((a - b) * as.prod) ≤ M ^ as.length * δ := by
        calc opNorm ((a - b) * as.prod) ≤ opNorm (a - b) * opNorm as.prod := opNorm_mul_le _ _
          _ ≤ δ * M ^ as.length :=
              mul_le_mul (hdiff 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
                (hprod_le as fun X hX => hb₁ X (List.mem_cons_of_mem _ hX)) (opNorm_nonneg _) hδ
          _ = M ^ as.length * δ := mul_comm _ _
      have h2 : opNorm (b * (as.prod - bs.prod)) ≤ M * ((as.length : ℝ) * M ^ as.length * δ) := by
        have hih := ih bs hlen' (fun X hX => hb₁ X (List.mem_cons_of_mem _ hX))
          (fun X hX => hb₂ X (List.mem_cons_of_mem _ hX))
          (fun i h₁ h₂ => hdiff (i + 1) (Nat.succ_lt_succ h₁) (Nat.succ_lt_succ h₂))
        exact le_trans (opNorm_mul_le _ _)
          (mul_le_mul (hb₂ b (List.mem_cons_self ..)) hih (opNorm_nonneg _) (by positivity))
      have hM_pow : M ^ as.length ≤ M ^ (as.length + 1) := by
        rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hM
      calc opNorm ((a - b) * as.prod + b * (as.prod - bs.prod))
          ≤ opNorm ((a - b) * as.prod) + opNorm (b * (as.prod - bs.prod)) := opNorm_add_le _ _
        _ ≤ M ^ as.length * δ + M * ((as.length : ℝ) * M ^ as.length * δ) := add_le_add h1 h2
        _ ≤ M ^ (as.length + 1) * δ + (as.length : ℝ) * M ^ (as.length + 1) * δ := by
            rw [pow_succ']
            have ha := mul_le_mul_of_nonneg_right hM_pow hδ
            rw [pow_succ'] at ha
            linarith only [ha]
        _ = ((as.length + 1 : ℕ) : ℝ) * M ^ (as.length + 1) * δ := by push_cast; ring

/-- Telescoping list-product intertwining lemma for `hsNorm (lA.prod * Y - Y * lB.prod)`. -/
private lemma hsNorm_list_prod_intertwine_le {n : Type*} [Fintype n] [DecidableEq n]
    (lA lB : List (Matrix n n ℂ)) (hlen : lA.length = lB.length) (Y : Matrix n n ℂ)
    {M δ : ℝ} (hM : 1 ≤ M) (hδ : 0 ≤ δ)
    (hA : ∀ A ∈ lA, opNorm A ≤ M) (hB : ∀ B ∈ lB, opNorm B ≤ M)
    (hint : ∀ i (h₁ : i < lA.length) (h₂ : i < lB.length), hsNorm (lA[i] * Y - Y * lB[i]) ≤ δ) :
    hsNorm (lA.prod * Y - Y * lB.prod) ≤ (lA.length : ℝ) * M ^ lA.length * δ := by
  induction lA generalizing lB with
  | nil =>
    cases lB with
    | nil => simp [hsNorm_zero]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases lB with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : as.length = bs.length := Nat.succ.inj hlen
      have hprod_le : ∀ (l : List (Matrix n n ℂ)), (∀ X ∈ l, opNorm X ≤ M) → opNorm l.prod ≤ M ^ l.length := by
        intro l hl; induction l with
        | nil =>
          simp only [List.prod_nil, List.length_nil, pow_zero]
          unfold opNorm; rw [Matrix.l2_opNorm_def]
          exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp [Matrix.toEuclideanLin]
        | cons x xs ihx =>
          rw [List.prod_cons, List.length_cons, pow_succ']
          exact le_trans (opNorm_mul_le x xs.prod)
            (mul_le_mul (hl x (List.mem_cons_self ..)) (ihx fun y hy => hl y (List.mem_cons_of_mem _ hy))
              (opNorm_nonneg _) (by positivity))
      have hsp : (a :: as).prod * Y - Y * (b :: bs).prod =
          a * (as.prod * Y - Y * bs.prod) + (a * Y - Y * b) * bs.prod := by
        simp only [List.prod_cons, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
      rw [hsp]
      have h1 : hsNorm (a * (as.prod * Y - Y * bs.prod)) ≤ M * ((as.length : ℝ) * M ^ as.length * δ) := by
        have hih := ih bs hlen' (fun X hX => hA X (List.mem_cons_of_mem _ hX))
          (fun X hX => hB X (List.mem_cons_of_mem _ hX))
          (fun i h₁ h₂ => hint (i + 1) (Nat.succ_lt_succ h₁) (Nat.succ_lt_succ h₂))
        exact le_trans (hsNorm_mul_le_opNorm_mul_hsNorm_21 a _)
          (mul_le_mul (hA a (List.mem_cons_self ..)) hih (hsNorm_nonneg_21 _) (by positivity))
      have h2 : hsNorm ((a * Y - Y * b) * bs.prod) ≤ M ^ as.length * δ := by
        calc hsNorm ((a * Y - Y * b) * bs.prod) ≤ hsNorm (a * Y - Y * b) * opNorm bs.prod :=
              hsNorm_mul_le_hsNorm_mul_opNorm_21 _ _
          _ ≤ δ * M ^ bs.length :=
              mul_le_mul (hint 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
                (hprod_le bs fun X hX => hB X (List.mem_cons_of_mem _ hX)) (opNorm_nonneg _) hδ
          _ = M ^ as.length * δ := by rw [hlen', mul_comm]
      have hM_pow : M ^ as.length ≤ M ^ (as.length + 1) := by
        rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hM
      calc hsNorm (a * (as.prod * Y - Y * bs.prod) + (a * Y - Y * b) * bs.prod)
          ≤ hsNorm (a * (as.prod * Y - Y * bs.prod)) + hsNorm ((a * Y - Y * b) * bs.prod) :=
            hsNorm_add_le_21 _ _
        _ ≤ M * ((as.length : ℝ) * M ^ as.length * δ) + M ^ as.length * δ := add_le_add h1 h2
        _ ≤ (as.length : ℝ) * M ^ (as.length + 1) * δ + M ^ (as.length + 1) * δ := by
            rw [pow_succ']
            have ha := mul_le_mul_of_nonneg_right hM_pow hδ
            rw [pow_succ'] at ha
            linarith only [ha]
        _ = ((as.length + 1 : ℕ) : ℝ) * M ^ (as.length + 1) * δ := by push_cast; ring

end FilteredIntertwine

/-! ### Section 3: Gibbs identities, partial-insertion screening, and Pauli-pair trace comparison -/

section PauliPairCompare

/-- Shifting a Hermitian Hamiltonian by a real scalar leaves `gibbsState` unchanged. -/
private lemma gibbsState_sub_scalar {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    {D : Matrix n n ℂ} (hD : D.IsHermitian) (c : ℝ) :
    gibbsState (D - ((c : ℝ) : ℂ) • (1 : Matrix n n ℂ)) = gibbsState D := by
  unfold gibbsState
  have hexp : matExp (-(D - ((c : ℝ) : ℂ) • (1 : Matrix n n ℂ))) =
      ((Real.exp c : ℝ) : ℂ) • matExp (-D) := by
    let hU := hD.eigenvectorUnitary
    have hU1 : (hU : Matrix n n ℂ) * (hU : Matrix n n ℂ)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU.property
    have hU2 : (hU : Matrix n n ℂ)ᴴ * (hU : Matrix n n ℂ) = 1 := Matrix.mem_unitaryGroup_iff'.mp hU.property
    let uU : (Matrix n n ℂ)ˣ := ⟨(hU : Matrix n n ℂ), (hU : Matrix n n ℂ)ᴴ, hU1, hU2⟩
    have hspecD : D = (uU : Matrix n n ℂ) * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) * (↑uU⁻¹ : Matrix n n ℂ) := by
      simpa [uU, hU, Function.comp_def, Matrix.star_eq_conjTranspose] using hD.spectral_theorem
    have hspec1 : (1 : Matrix n n ℂ) = (uU : Matrix n n ℂ) * Matrix.diagonal (fun _ : n => (1 : ℂ)) * (↑uU⁻¹ : Matrix n n ℂ) := by
      simp [uU, hU1]
    have hnegDc : -(D - ((c : ℝ) : ℂ) • (1 : Matrix n n ℂ)) =
        (uU : Matrix n n ℂ) * Matrix.diagonal (fun i => ((-(hD.eigenvalues i) + c : ℝ) : ℂ)) * (↑uU⁻¹ : Matrix n n ℂ) := by
      calc -(D - ((c : ℝ) : ℂ) • (1 : Matrix n n ℂ))
          = -((uU : Matrix n n ℂ) * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) * (↑uU⁻¹ : Matrix n n ℂ) -
              ((c : ℝ) : ℂ) • ((uU : Matrix n n ℂ) * Matrix.diagonal (fun _ : n => (1 : ℂ)) * (↑uU⁻¹ : Matrix n n ℂ))) := by
            rw [← hspecD, ← hspec1]
        _ = (uU : Matrix n n ℂ) *
              (-(Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) -
                ((c : ℝ) : ℂ) • Matrix.diagonal (fun _ : n => (1 : ℂ)))) * (↑uU⁻¹ : Matrix n n ℂ) := by
            rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = _ := by
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij; simp [Matrix.diagonal]; ring
            · simp [Matrix.diagonal, hij]
    unfold matExp
    rw [hnegDc, Matrix.exp_units_conj, Matrix.exp_diagonal, Pi.exp_def,
      show -D = (-1 : ℂ) • D by simp, show NormedSpace.exp ((-1 : ℂ) • D) = matExp ((-1 : ℂ) • D) from rfl,
      matExp_smul_spectral hD (-1)]
    calc (uU : Matrix n n ℂ) * Matrix.diagonal (fun i => NormedSpace.exp ((-(hD.eigenvalues i) + c : ℝ) : ℂ)) * (↑uU⁻¹ : Matrix n n ℂ)
        = (uU : Matrix n n ℂ) * (((Real.exp c : ℝ) : ℂ) •
            Matrix.diagonal (fun i => Complex.exp ((-1 : ℂ) * (hD.eigenvalues i : ℂ)))) * (↑uU⁻¹ : Matrix n n ℂ) := by
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ↓reduceIte,
              ← Complex.exp_eq_exp_ℂ]
            rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
          · simp [Matrix.diagonal, hij]
      _ = ((Real.exp c : ℝ) : ℂ) • ((hU : Matrix n n ℂ) *
            Matrix.diagonal (fun i => Complex.exp ((-1 : ℂ) * (hD.eigenvalues i : ℂ))) * (hU : Matrix n n ℂ)ᴴ) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]; rfl
  rw [hexp, Matrix.trace_smul, smul_eq_mul, mul_inv, smul_smul]
  have hne : ((Real.exp c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos c).ne'
  rw [show ((Real.exp c : ℝ) : ℂ)⁻¹ * (matExp (-D)).trace⁻¹ * ((Real.exp c : ℝ) : ℂ) =
      (matExp (-D)).trace⁻¹ by field_simp [hne]]

/-- Exact Gibbs purification trace identity:
`Tr(Ωᴴ * A * Ω * B) = Tr(σ * A * alphaConj D (-1/2) B)` for Hermitian `D`. -/
private lemma gibbsPurif_trace_alphaConj {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    {D : Matrix n n ℂ} (hD : D.IsHermitian) (A B : Matrix n n ℂ) :
    ((gibbsPurif D)ᴴ * A * gibbsPurif D * B).trace =
      (gibbsState D * A * alphaConj D (-(1 / 2 : ℂ)) B).trace := by
  have hσH : (gibbsState D).IsHermitian := (gibbsState_posDef hD).isHermitian
  have hΩH : (gibbsPurif D).IsHermitian := cfc_isHermitian_poly hσH Real.sqrt
  obtain ⟨Z, hZpos, hZeq, hσ_cfc⟩ := gibbsState_eq_cfc hD
  have hΩ_eq : gibbsPurif D = ((Real.sqrt Z⁻¹ : ℝ) : ℂ) • matExp ((-(1 / 2 : ℂ)) • D) := by
    unfold gibbsPurif
    rw [cfc_gibbsState_eq_fromEig hD Z hσ_cfc Real.sqrt Real.continuous_sqrt.continuousOn,
      matExp_smul_spectral hD (-(1 / 2 : ℂ))]
    unfold fromEig
    dsimp only
    calc (hD.eigenvectorUnitary : Matrix n n ℂ) *
            Matrix.diagonal (fun i => ((Real.sqrt (Z⁻¹ * Real.exp (-hD.eigenvalues i)) : ℝ) : ℂ)) *
            (hD.eigenvectorUnitary : Matrix n n ℂ)ᴴ
        = (hD.eigenvectorUnitary : Matrix n n ℂ) * (((Real.sqrt Z⁻¹ : ℝ) : ℂ) •
            Matrix.diagonal (fun i => Complex.exp (-(1 / 2 : ℂ) * (hD.eigenvalues i : ℂ)))) *
            (hD.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
          congr 2; ext i j; by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ↓reduceIte]
            rw [Real.sqrt_mul (inv_nonneg.mpr hZpos.le), ← Real.exp_half]
            push_cast; congr 1; congr 1; ring
          · simp [Matrix.diagonal, hij]
      _ = _ := by rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [hΩH.eq, hΩ_eq]
  have hsqZ : ((Real.sqrt Z⁻¹ : ℝ) : ℂ) * ((Real.sqrt Z⁻¹ : ℝ) : ℂ) = (matExp (-D)).trace⁻¹ := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (inv_nonneg.mpr hZpos.le), Complex.ofReal_inv, hZeq]
  have hexp_inv : matExp ((1 / 2 : ℂ) • D) * matExp (-D) = matExp ((-(1 / 2 : ℂ)) • D) := by
    rw [matExp_smul_spectral hD (1 / 2), show -D = (-1 : ℂ) • D by simp, matExp_smul_spectral hD (-1),
      matExp_smul_spectral hD (-(1 / 2 : ℂ))]
    have hU2 : (hD.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hD.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hD.eigenvectorUnitary.property
    calc (hD.eigenvectorUnitary : Matrix n n ℂ) *
            Matrix.diagonal (fun i => Complex.exp ((1 / 2 : ℂ) * (hD.eigenvalues i : ℂ))) *
            (hD.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
          ((hD.eigenvectorUnitary : Matrix n n ℂ) *
            Matrix.diagonal (fun i => Complex.exp ((-1 : ℂ) * (hD.eigenvalues i : ℂ))) *
            (hD.eigenvectorUnitary : Matrix n n ℂ)ᴴ)
        = (hD.eigenvectorUnitary : Matrix n n ℂ) *
            (Matrix.diagonal (fun i => Complex.exp ((1 / 2 : ℂ) * (hD.eigenvalues i : ℂ))) *
              ((hD.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hD.eigenvectorUnitary : Matrix n n ℂ)) *
              Matrix.diagonal (fun i => Complex.exp ((-1 : ℂ) * (hD.eigenvalues i : ℂ)))) *
            (hD.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (hD.eigenvectorUnitary : Matrix n n ℂ) *
            Matrix.diagonal (fun i => Complex.exp (-(1 / 2 : ℂ) * (hD.eigenvalues i : ℂ))) *
            (hD.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
          rw [hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 2; ext i j; by_cases hij : i = j
          · subst hij; simp only [Matrix.diagonal, Matrix.of_apply, ↓reduceIte, ← Complex.exp_add]
            congr 1; ring
          · simp [Matrix.diagonal, hij]
  unfold gibbsState alphaConj
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, hsqZ, neg_neg]
  congr 1
  calc (matExp ((-(1 / 2 : ℂ)) • D) * A * matExp ((-(1 / 2 : ℂ)) • D) * B).trace
      = (matExp ((-(1 / 2 : ℂ)) • D) * (A * matExp ((-(1 / 2 : ℂ)) • D) * B)).trace := by
        simp only [Matrix.mul_assoc]
    _ = (A * matExp ((-(1 / 2 : ℂ)) • D) * B * matExp ((-(1 / 2 : ℂ)) • D)).trace := by
        rw [Matrix.trace_mul_comm]
    _ = (A * matExp ((-(1 / 2 : ℂ)) • D) * B * (matExp ((1 / 2 : ℂ) • D) * matExp (-D))).trace := by
        rw [hexp_inv]
    _ = (matExp (-D) * A * (matExp ((-(1 / 2 : ℂ)) • D) * B * matExp ((1 / 2 : ℂ) • D))).trace := by
        rw [show A * matExp ((-(1 / 2 : ℂ)) • D) * B * (matExp ((1 / 2 : ℂ) • D) * matExp (-D)) =
          (A * (matExp ((-(1 / 2 : ℂ)) • D) * B * matExp ((1 / 2 : ℂ) • D))) * matExp (-D) by
          simp only [Matrix.mul_assoc]]
        rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]

private lemma hsNorm_gibbsPurif_eq_one {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    {D : Matrix n n ℂ} (hD : D.IsHermitian) : hsNorm (gibbsPurif D) = 1 := by
  have hsq : (hsNorm (gibbsPurif D)) ^ 2 = 1 := by
    have htr := gibbsPurif_trace_alphaConj hD (1 : Matrix n n ℂ) (1 : Matrix n n ℂ)
    rw [Matrix.mul_one, Matrix.mul_one, alphaConj_one_21 hD, Matrix.mul_one, Matrix.mul_one,
      gibbsState_trace_one hD] at htr
    rw [hsNorm_sq, htr]; simp
  nlinarith only [hsq, hsNorm_nonneg_21 (gibbsPurif D)]

/-- Rewrite `partialInsertionHam I Λ y s` as a single ball perturbation of `inducedHam I Λ`
on `ball Λ y r₀` of norm `≤ J` and parameter `s - 1 ∈ [-1, 1]`. -/
private lemma partialInsertionHam_eq_ball_pert {d q r₀ : ℕ} {J : ℝ}
    (I : Interaction d q r₀ J) (Λ : Finset (Site d)) {y : Site d} (hy : y ∈ Λ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∃ V : Op d q (ball Λ y r₀),
      V.IsHermitian ∧ opNorm V ≤ J ∧ |s - 1| ≤ 1 ∧
      partialInsertionHam I Λ y s =
        inducedHam I Λ + (((s - 1 : ℝ) : ℂ)) • embedOp (Finset.filter_subset _ _) V := by
  let S_inc := Λ.powerset.filter (fun Z => y ∈ Z ∧ diam Z ≤ r₀)
  have hsub_ball : ∀ Z ∈ S_inc, Z ⊆ ball Λ y r₀ := by
    intro Z hZ w hw
    have h1 := Finset.mem_filter.mp hZ
    have hZΛ : Z ⊆ Λ := Finset.mem_powerset.mp h1.1
    refine Finset.mem_filter.mpr ⟨hZΛ hw, ?_⟩
    have hdiam : l1Dist y w ≤ diam Z := by
      unfold diam
      have hmem : (y, w) ∈ Z ×ˢ Z := Finset.mem_product.mpr ⟨h1.2.1, hw⟩
      exact Finset.le_sup (f := fun p : Site d × Site d => l1Dist p.1 p.2) hmem
    exact le_trans hdiam h1.2.2
  let V : Op d q (ball Λ y r₀) :=
    ∑ Z ∈ S_inc.attach, embedOp (hsub_ball Z.1 Z.2) (I.term Z.1)
  have hVH : V.IsHermitian := by
    change (∑ Z ∈ S_inc.attach, embedOp (hsub_ball Z.1 Z.2) (I.term Z.1))ᴴ = _
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun Z _ => (embedOp_isHermitian _ (I.term_herm Z.1)).eq
  have hVnorm : opNorm V ≤ J := by
    calc opNorm V ≤ ∑ Z ∈ S_inc.attach, opNorm (embedOp (hsub_ball Z.1 Z.2) (I.term Z.1)) :=
          norm_sum_le _ _
      _ ≤ ∑ Z ∈ S_inc.attach, opNorm (I.term Z.1) :=
          Finset.sum_le_sum fun Z _ => opNorm_embedOp_le _ _
      _ = ∑ Z ∈ S_inc, opNorm (I.term Z) := Finset.sum_attach S_inc (fun Z => opNorm (I.term Z))
      _ ≤ ∑ Z ∈ Λ.powerset.filter (fun Z => y ∈ Z), opNorm (I.term Z) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun Z hZ => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hZ).1, (Finset.mem_filter.mp hZ).2.1⟩)
            (fun _ _ _ => opNorm_nonneg _)
      _ ≤ J := I.strength_bound Λ y
  have hs1 : |s - 1| ≤ 1 := abs_le.mpr ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
  have hinc_eq : incidentTerms I Λ y = embedOp (Finset.filter_subset _ _) V := by
    unfold incidentTerms
    change _ = embedOp (Finset.filter_subset _ _) (∑ Z ∈ S_inc.attach, embedOp (hsub_ball Z.1 Z.2) (I.term Z.1))
    rw [embedOp_sum_41 (Finset.filter_subset _ _)]
    have hfilt : ∑ Z ∈ (Λ.powerset.filter (fun Z => y ∈ Z)).attach,
          embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1) =
        ∑ Z ∈ S_inc.attach,
          embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1) := by
      have h1 : ∀ (s : Finset (Finset (Site d))) (hs : ∀ Z ∈ s, Z ⊆ Λ),
          ∑ Z ∈ s.attach, embedOp (hs Z.1 Z.2) (I.term Z.1) =
            ∑ Z ∈ s, if hZ : Z ⊆ Λ then embedOp hZ (I.term Z) else 0 := fun s hs => by
        rw [← Finset.sum_attach s]; refine Finset.sum_congr rfl fun Z _ => by simp [hs Z.1 Z.2]
      rw [h1 (Λ.powerset.filter (fun Z => y ∈ Z)) (fun Z hZ => Finset.mem_powerset.mp (Finset.mem_filter.mp hZ).1),
        h1 S_inc (fun Z hZ => Finset.mem_powerset.mp (Finset.mem_filter.mp hZ).1)]
      symm
      refine Finset.sum_subset
        (fun Z hZ => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hZ).1, (Finset.mem_filter.mp hZ).2.1⟩) ?_
      intro Z hZ hnot
      have hZm := Finset.mem_filter.mp hZ
      have hgt : r₀ < diam Z := by
        by_contra hle; push Not at hle
        exact hnot (Finset.mem_filter.mpr ⟨hZm.1, hZm.2, hle⟩)
      simp [Finset.mem_powerset.mp hZm.1, I.term_range Z hgt, embedOp_zero]
    rw [hfilt]
    refine Finset.sum_congr rfl fun Z _ => embedOp_trans (hsub_ball Z.1 Z.2) (Finset.filter_subset _ _) (I.term Z.1)
  refine ⟨V, hVH, hVnorm, hs1, ?_⟩
  unfold partialInsertionHam
  rw [hinc_eq]
  have hsc : -((1 - s : ℝ) : ℂ) = ((s - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [sub_eq_add_neg, ← neg_smul, hsc]

/-- Single Pauli-pair trace comparison `‖(Yᴴ P_u Y P_v).trace - (Ωᴴ P_u Ω P_v).trace‖`
combining intertwining, Lemma 2.1, `ckgJump` ball cut, and Lemma 2.2 screening. -/
private lemma pauli_pair_trace_diff_le {d q r₀ : ℕ} {J : ℝ}
    (I : Interaction d q r₀ J) (Λ : Finset (Site d))
    (x : Site d) (hx : x ∈ Λ) (R r_loc : ℕ) (hR4 : 4 ≤ R) (hr_le : r_loc ≤ R / 4)
    (Y : Op d q Λ) (hY : hsNorm Y = 1)
    (L_cut : ℝ) (hLcut : 1 ≤ L_cut)
    {K : Op d q (Λ \ ball Λ x R)} (hK_H : K.IsHermitian)
    {ε_21 ε_scr ε_pt C_j c_j : ℝ}
    (hε21_nn : 0 ≤ ε_21) (hεscr_nn : 0 ≤ ε_scr) (hεpt_nn : 0 ≤ ε_pt)
    (hCj : 0 < C_j) (hcj : 0 < c_j)
    (h21 : trNorm (Y * Yᴴ - gibbsState (inducedHam I Λ - embedOp Finset.sdiff_subset K)) ≤ ε_21)
    (hscr : trNorm (partialTrace (X := ball Λ x (R / 2))
        (gibbsState (inducedHam I Λ - embedOp Finset.sdiff_subset K) - gibbsState (inducedHam I Λ))) ≤ ε_scr)
    (hjump_cut : ∀ (Λ' : Finset (Site d)) (z : Site d) (hz' : z ∈ Λ') (u : Fin (4 ^ q)) (t : ℝ),
      let B' := ball Λ' z (R / 4)
      have hzB' : z ∈ B' := Finset.mem_filter.mpr ⟨hz', by simp [l1Dist]⟩
      opNorm (ckgJump (inducedHam I Λ') hz' u t -
        embedOp (Finset.filter_subset _ _) (ckgJump (inducedHam I B') hzB' u t)) ≤
        C_j * Real.exp (-c_j * ((R / 4 : ℕ) : ℝ)))
    (hpt : ∀ z (hz : z ∈ ball Λ x r_loc), ∀ (u : Fin (4 ^ q)), u ≠ 0 → ∀ t : ℝ, |t| ≤ L_cut + 2 →
      hsNorm (ckgB (inducedHam I Λ) ((Finset.filter_subset _ _ : ball Λ x r_loc ⊆ Λ) hz) u 0 t Y) ≤ ε_pt)
    (u v : ball Λ x r_loc → Fin (4 ^ q)) :
    let D := inducedHam I Λ
    let Ω := gibbsPurif D
    let B_loc := ball Λ x r_loc
    let hBloc : B_loc ⊆ Λ := Finset.filter_subset _ _
    let b : ℕ := B_loc.card
    let c₁ : ℝ := (4 * J * ((1 + (2 * r₀ + 1) ^ d : ℕ) : ℝ) + 1)⁻¹
    let C_tail : ℝ := 4 * ckgLetterNorm * ckgFilterConst * Real.exp (c₁ ^ 2) * c₁⁻¹
    let M : ℝ := Real.exp (2 * L_cut + 1)
    ‖(Yᴴ * pauliWordOp hBloc u * Y * pauliWordOp hBloc v).trace -
      (Ωᴴ * pauliWordOp hBloc u * Ω * pauliWordOp hBloc v).trace‖ ≤
      2 * (b : ℝ) * (1 + C_tail) ^ b * (C_tail * Real.exp (-c₁ * L_cut)) +
      (b : ℝ) * (M + C_tail) ^ b * (2 * L_cut * ckgLetterNorm * Real.exp (L_cut / 2 + 1) * ε_pt) +
      M ^ b * (ε_21 + ε_scr) +
      2 * (b : ℝ) * M ^ b *
        (4 * L_cut * ckgLetterNorm * Real.exp (L_cut / 2 + 1) * C_j * Real.exp (-c_j * ((R / 4 : ℕ) : ℝ))) := by
  intro D Ω B_loc hBloc b c₁ C_tail M
  have hD : D.IsHermitian := inducedHam_isHermitian I Λ
  haveI : Nonempty (Config d q Λ) := ⟨fun _ => ⟨0, by positivity⟩⟩
  let B₂ : Finset (Site d) := ball Λ x (R / 2)
  have hB₂ : B₂ ⊆ Λ := Finset.filter_subset _ _
  have hBloc_B₂ : B_loc ⊆ B₂ := fun z hz => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hz).1, le_trans (Finset.mem_filter.mp hz).2 (by omega)⟩
  let D₂ : Op d q B₂ := inducedHam I B₂
  have hD₂ : D₂.IsHermitian := inducedHam_isHermitian I B₂
  let Pu := pauliWordOp hBloc u
  let Pv := pauliWordOp hBloc v
  let Xv := filteredWord D hBloc v L_cut
  let Xv₂ := filteredWord D₂ hBloc_B₂ v L_cut
  let σ := gibbsState D
  let σK := gibbsState (D - embedOp Finset.sdiff_subset K)
  have hPu_norm : opNorm Pu ≤ 1 := by
    have hU := pauliWordOp_isUnitary hBloc u
    have h1 := opNorm_unitary_mul_21 hU (1 : Op d q Λ)
    rw [Matrix.mul_one] at h1
    have hop1 : opNorm (1 : Op d q Λ) ≤ 1 := by
      unfold opNorm; rw [Matrix.l2_opNorm_def]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp [Matrix.toEuclideanLin]
    linarith only [h1, hop1]
  have hCtail_nn : 0 ≤ C_tail := by
    have := ckgLetterNorm_pos; have := ckgFilterConst_pos; have := I.hJ; positivity
  have hM_ge1 : 1 ≤ M := Real.one_le_exp (by linarith only [hLcut])
  have hσ_st : IsState σ := gibbsState_isState hD
  have hσK_H : (D - embedOp Finset.sdiff_subset K).IsHermitian :=
    hD.sub (embedOp_isHermitian Finset.sdiff_subset hK_H)
  have hσK_st : IsState σK := gibbsState_isState hσK_H
  have hΩ_norm : hsNorm Ω = 1 := hsNorm_gibbsPurif_eq_one hD
  -- Letterwise bounds on `B_loc`!
  have hball_z_sub : ∀ z ∈ B_loc, ball Λ z (R / 4) ⊆ B₂ := fun z hz w hw => by
    have hxz := (Finset.mem_filter.mp hz).2
    have hzw := (Finset.mem_filter.mp hw).2
    have htri := (proof_core_lattice_and_coloring.1 d x z w).2.2.1
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, by omega⟩
  have hletter_all : ∀ z : B_loc,
      opNorm (filteredLetter D (hBloc z.2) (v z) L_cut - onSitePauli (hBloc z.2) (v z)) ≤
        C_tail * Real.exp (-c₁ * L_cut) ∧
      opNorm (filteredLetter D (hBloc z.2) (v z) L_cut) ≤ 1 + C_tail ∧
      opNorm (alphaConj D (-(1 / 2 : ℂ)) (filteredLetter D (hBloc z.2) (v z) L_cut)) ≤ M ∧
      opNorm (alphaConj D₂ (-(1 / 2 : ℂ)) (filteredLetter D₂ (hBloc_B₂ z.2) (v z) L_cut)) ≤ M ∧
      hsNorm (alphaConj D (-(1 / 2 : ℂ)) (filteredLetter D (hBloc z.2) (v z) L_cut) * Y -
        Y * filteredLetter D (hBloc z.2) (v z) L_cut) ≤
        2 * L_cut * ckgLetterNorm * Real.exp (L_cut / 2 + 1) * ε_pt ∧
      opNorm (alphaConj D (-(1 / 2 : ℂ)) (filteredLetter D (hBloc z.2) (v z) L_cut) -
        embedOp hB₂ (alphaConj D₂ (-(1 / 2 : ℂ)) (filteredLetter D₂ (hBloc_B₂ z.2) (v z) L_cut))) ≤
        4 * L_cut * ckgLetterNorm * Real.exp (L_cut / 2 + 1) * C_j * Real.exp (-c_j * ((R / 4 : ℕ) : ℝ)) := by
    intro z
    have htail := opNorm_filteredLetter_sub_pauli_le I Λ (hBloc z.2) (v z) (by linarith only [hLcut])
    have hexp1 : Real.exp (-c₁ * L_cut) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have hc1 : 0 < c₁ := inv_pos.mpr (by have := I.hJ; positivity); nlinarith only [hc1, hLcut])
    have hXnorm : opNorm (filteredLetter D (hBloc z.2) (v z) L_cut) ≤ 1 + C_tail := by
      have h1 : filteredLetter D (hBloc z.2) (v z) L_cut =
          onSitePauli (hBloc z.2) (v z) + (filteredLetter D (hBloc z.2) (v z) L_cut - onSitePauli (hBloc z.2) (v z)) := by abel
      rw [h1]
      exact (opNorm_add_le _ _).trans (add_le_add (opNorm_onSitePauli_le_one _ _)
        (htail.trans (mul_le_of_le_one_right hCtail_nn hexp1)))
    have hneg := alphaConj_negHalf_filteredLetter_bounds I Λ B₂ hB₂ (hBloc_B₂ z.2) (v z) hLcut hCj hcj
      (hball_z_sub z.1 z.2) (fun Λ' hz' t => hjump_cut Λ' z.1 hz' (v z) t) Y hεpt_nn
      (fun hu t ht => hpt z.1 z.2 (v z) hu t ht)
    have hneg2 := (alphaConj_negHalf_filteredLetter_bounds I B₂ B₂ (Finset.Subset.refl B₂) (hBloc_B₂ z.2) (v z)
      hLcut hCj hcj (Finset.filter_subset _ _) (fun Λ' hz' t => hjump_cut Λ' z.1 hz' (v z) t)
      (0 : Op d q B₂) le_rfl (fun _ _ _ => by simp [ckgB, ckgBLin, ckgBCoupling, hsNorm_zero])).1
    exact ⟨htail, hXnorm, hneg.1, hneg2, hneg.2.1, hneg.2.2⟩
  -- Word-level bounds from list telescoping!
  have hXv_sub_Pv : opNorm (Xv - Pv) ≤ (b : ℝ) * (1 + C_tail) ^ b * (C_tail * Real.exp (-c₁ * L_cut)) := by
    dsimp only [Pv]
    rw [pauliWordOp_eq_list_prod hBloc v]
    unfold Xv filteredWord
    have h := opNorm_list_prod_sub_le (M := 1 + C_tail)
      (B_loc.attach.toList.map fun z => filteredLetter D (hBloc z.2) (v z) L_cut)
      (B_loc.attach.toList.map fun z => onSitePauli (hBloc z.2) (v z))
      (by simp) (by linarith only [hCtail_nn]) (mul_nonneg hCtail_nn (Real.exp_pos _).le)
      (fun A hA => by rcases List.mem_map.mp hA with ⟨z, _, rfl⟩; exact (hletter_all z).2.1)
      (fun A hA => by rcases List.mem_map.mp hA with ⟨z, _, rfl⟩; exact (opNorm_onSitePauli_le_one _ _).trans (by linarith only [hCtail_nn]))
      (fun i h₁ h₂ => by
        simp only [List.getElem_map]
        exact (hletter_all (B_loc.attach.toList[i]'(by simpa using h₁))).1)
    simpa [b] using h
  have hαXv_norm : opNorm (alphaConj D (-(1 / 2 : ℂ)) Xv) ≤ M ^ b := by
    unfold Xv filteredWord
    rw [alphaConj_list_prod hD]
    have hprod_le : ∀ (l : List (Op d q Λ)), (∀ A ∈ l, opNorm A ≤ M) → opNorm l.prod ≤ M ^ l.length := by
      intro l hl; induction l with
      | nil =>
        simp only [List.prod_nil, List.length_nil, pow_zero]
        unfold opNorm; rw [Matrix.l2_opNorm_def]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp [Matrix.toEuclideanLin]
      | cons a as ih =>
        rw [List.prod_cons, List.length_cons, pow_succ']
        exact le_trans (opNorm_mul_le _ _)
          (mul_le_mul (hl a (List.mem_cons_self ..)) (ih fun X hX => hl X (List.mem_cons_of_mem _ hX))
            (opNorm_nonneg _) (by positivity))
    have h := hprod_le ((B_loc.attach.toList.map fun z => filteredLetter D (hBloc z.2) (v z) L_cut).map
        (alphaConj D (-(1 / 2 : ℂ)))) fun A hA => by
      rcases List.mem_map.mp hA with ⟨B', hB', rfl⟩
      rcases List.mem_map.mp hB' with ⟨z, _, rfl⟩
      exact (hletter_all z).2.2.1
    simpa [b] using h
  have hαXv₂_norm : opNorm (alphaConj D₂ (-(1 / 2 : ℂ)) Xv₂) ≤ M ^ b := by
    unfold Xv₂ filteredWord
    rw [alphaConj_list_prod hD₂]
    have hprod_le : ∀ (l : List (Op d q B₂)), (∀ A ∈ l, opNorm A ≤ M) → opNorm l.prod ≤ M ^ l.length := by
      intro l hl; induction l with
      | nil =>
        simp only [List.prod_nil, List.length_nil, pow_zero]
        unfold opNorm; rw [Matrix.l2_opNorm_def]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp [Matrix.toEuclideanLin]
      | cons a as ih =>
        rw [List.prod_cons, List.length_cons, pow_succ']
        exact le_trans (opNorm_mul_le _ _)
          (mul_le_mul (hl a (List.mem_cons_self ..)) (ih fun X hX => hl X (List.mem_cons_of_mem _ hX))
            (opNorm_nonneg _) (by positivity))
    have h := hprod_le ((B_loc.attach.toList.map fun z => filteredLetter D₂ (hBloc_B₂ z.2) (v z) L_cut).map
        (alphaConj D₂ (-(1 / 2 : ℂ)))) fun A hA => by
      rcases List.mem_map.mp hA with ⟨B', hB', rfl⟩
      rcases List.mem_map.mp hB' with ⟨z, _, rfl⟩
      exact (hletter_all z).2.2.2.1
    simpa [b] using h
  have hint_Xv : hsNorm (alphaConj D (-(1 / 2 : ℂ)) Xv * Y - Y * Xv) ≤
      (b : ℝ) * (M + C_tail) ^ b * (2 * L_cut * ckgLetterNorm * Real.exp (L_cut / 2 + 1) * ε_pt) := by
    unfold Xv filteredWord
    rw [alphaConj_list_prod hD, List.map_map]
    have hδ_nn : 0 ≤ 2 * L_cut * ckgLetterNorm * Real.exp (L_cut / 2 + 1) * ε_pt := by
      have := ckgLetterNorm_pos; positivity
    have h := hsNorm_list_prod_intertwine_le (M := M + C_tail)
      (B_loc.attach.toList.map fun z => alphaConj D (-(1 / 2 : ℂ)) (filteredLetter D (hBloc z.2) (v z) L_cut))
      (B_loc.attach.toList.map fun z => filteredLetter D (hBloc z.2) (v z) L_cut)
      (by simp) Y (by linarith only [hM_ge1, hCtail_nn]) hδ_nn
      (fun A hA => by rcases List.mem_map.mp hA with ⟨z, _, rfl⟩; exact (hletter_all z).2.2.1.trans (by linarith only [hCtail_nn]))
      (fun A hA => by rcases List.mem_map.mp hA with ⟨z, _, rfl⟩; exact (hletter_all z).2.1.trans (by linarith only [hM_ge1]))
      (fun i h₁ h₂ => by
        simp only [List.getElem_map]
        exact (hletter_all (B_loc.attach.toList[i]'(by simpa using h₁))).2.2.2.2.1)
    simpa only [List.length_map, Finset.length_toList, Finset.card_attach, b, Function.comp_def] using h
  have hloc_Xv : opNorm (alphaConj D (-(1 / 2 : ℂ)) Xv - embedOp hB₂ (alphaConj D₂ (-(1 / 2 : ℂ)) Xv₂)) ≤
      (b : ℝ) * M ^ b *
        (4 * L_cut * ckgLetterNorm * Real.exp (L_cut / 2 + 1) * C_j * Real.exp (-c_j * ((R / 4 : ℕ) : ℝ))) := by
    unfold Xv Xv₂ filteredWord
    rw [alphaConj_list_prod hD, alphaConj_list_prod hD₂, List.map_map, List.map_map]
    have hemb_prod : ∀ l : List (Op d q B₂), embedOp hB₂ l.prod = (l.map (embedOp hB₂)).prod := by
      intro l; induction l with
      | nil => simp [embedOp_one]
      | cons a as ih => simp [embedOp_mul, ih]
    rw [hemb_prod, List.map_map]
    have hδ_nn : 0 ≤ 4 * L_cut * ckgLetterNorm * Real.exp (L_cut / 2 + 1) * C_j * Real.exp (-c_j * ((R / 4 : ℕ) : ℝ)) := by
      have := ckgLetterNorm_pos; positivity
    have h := opNorm_list_prod_sub_le
      (B_loc.attach.toList.map fun z => alphaConj D (-(1 / 2 : ℂ)) (filteredLetter D (hBloc z.2) (v z) L_cut))
      (B_loc.attach.toList.map fun z => embedOp hB₂ (alphaConj D₂ (-(1 / 2 : ℂ)) (filteredLetter D₂ (hBloc_B₂ z.2) (v z) L_cut)))
      (by simp) hM_ge1 hδ_nn
      (fun A hA => by rcases List.mem_map.mp hA with ⟨z, _, rfl⟩; exact (hletter_all z).2.2.1)
      (fun A hA => by rcases List.mem_map.mp hA with ⟨z, _, rfl⟩; exact (opNorm_embedOp_le hB₂ _).trans (hletter_all z).2.2.2.1)
      (fun i h₁ h₂ => by
        simp only [List.getElem_map]
        exact (hletter_all (B_loc.attach.toList[i]'(by simpa using h₁))).2.2.2.2.2)
    simpa only [List.length_map, Finset.length_toList, Finset.card_attach, b, Function.comp_def] using h
  -- Now chain the 6 triangle-inequality steps!
  have htr_cs : ∀ (A B : Op d q Λ), ‖(Aᴴ * B).trace‖ ≤ hsNorm A * hsNorm B := fun A B => by
    have h1 := norm_trace_mul_le_opNorm_mul_trNorm (1 : Op d q Λ) (Aᴴ * B)
    rw [Matrix.one_mul] at h1
    have hop1 : opNorm (1 : Op d q Λ) ≤ 1 := by
      unfold opNorm; rw [Matrix.l2_opNorm_def]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp [Matrix.toEuclideanLin]
    have htr := trNorm_mul_le_hsNorm_mul_hsNorm Aᴴ B
    rw [hsNorm_conjTranspose_21] at htr
    exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_right hop1 (trNorm_nonneg _)) (by rw [one_mul]; exact htr))
  -- Step 1: `Yᴴ P_u Y P_v` vs `Yᴴ P_u Y X_v`
  have hs1 : ‖(Yᴴ * Pu * Y * Pv).trace - (Yᴴ * Pu * Y * Xv).trace‖ ≤ opNorm (Xv - Pv) := by
    rw [← Matrix.trace_sub, show Yᴴ * Pu * Y * Pv - Yᴴ * Pu * Y * Xv = (Puᴴ * Y)ᴴ * (Y * (Pv - Xv)) by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.mul_sub]; simp only [Matrix.mul_assoc]]
    refine (htr_cs _ _).trans ?_
    have hA : hsNorm (Puᴴ * Y) ≤ 1 := by
      calc hsNorm (Puᴴ * Y) ≤ opNorm Puᴴ * hsNorm Y := hsNorm_mul_le_opNorm_mul_hsNorm_21 _ _
        _ = opNorm Pu * 1 := by dsimp only [Pu]; rw [(pauliWordOp_isHermitian hBloc u).eq, hY]
        _ ≤ 1 := by linarith only [hPu_norm]
    have hB : hsNorm (Y * (Pv - Xv)) ≤ opNorm (Xv - Pv) := by
      calc hsNorm (Y * (Pv - Xv)) ≤ hsNorm Y * opNorm (Pv - Xv) := hsNorm_mul_le_hsNorm_mul_opNorm_21 _ _
        _ = opNorm (Xv - Pv) := by
            rw [hY, one_mul, show Pv - Xv = -(Xv - Pv) by abel]; unfold opNorm; exact norm_neg _
    exact (mul_le_mul hA hB (hsNorm_nonneg_21 _) zero_le_one).trans (by rw [one_mul])
  -- Step 2: `Yᴴ P_u Y X_v` vs `(Y Yᴴ * P_u * α_{-1/2}(X_v)).trace`
  have hs2 : ‖(Yᴴ * Pu * Y * Xv).trace - (Y * Yᴴ * Pu * alphaConj D (-(1 / 2 : ℂ)) Xv).trace‖ ≤
      hsNorm (alphaConj D (-(1 / 2 : ℂ)) Xv * Y - Y * Xv) := by
    have heq : (Y * Yᴴ * Pu * alphaConj D (-(1 / 2 : ℂ)) Xv).trace =
        (Yᴴ * Pu * (alphaConj D (-(1 / 2 : ℂ)) Xv * Y)).trace := by
      rw [show Y * Yᴴ * Pu * alphaConj D (-(1 / 2 : ℂ)) Xv = Y * (Yᴴ * Pu * alphaConj D (-(1 / 2 : ℂ)) Xv) by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [heq, ← Matrix.trace_sub,
      show Yᴴ * Pu * Y * Xv - Yᴴ * Pu * (alphaConj D (-(1 / 2 : ℂ)) Xv * Y) =
        -((Puᴴ * Y)ᴴ * (alphaConj D (-(1 / 2 : ℂ)) Xv * Y - Y * Xv)) by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_sub]; simp only [Matrix.mul_assoc]; abel,
      Matrix.trace_neg, norm_neg]
    refine (htr_cs _ _).trans ?_
    have hA : hsNorm (Puᴴ * Y) ≤ 1 := by
      calc hsNorm (Puᴴ * Y) ≤ opNorm Puᴴ * hsNorm Y := hsNorm_mul_le_opNorm_mul_hsNorm_21 _ _
        _ = opNorm Pu * 1 := by dsimp only [Pu]; rw [(pauliWordOp_isHermitian hBloc u).eq, hY]
        _ ≤ 1 := by linarith only [hPu_norm]
    exact (mul_le_mul_of_nonneg_right hA (hsNorm_nonneg_21 _)).trans (by rw [one_mul])
  -- Step 3: `(Y Yᴴ * P_u * α_{-1/2}(X_v)).trace` vs `(σK * P_u * α_{-1/2}(X_v)).trace`
  have hs3 : ‖(Y * Yᴴ * Pu * alphaConj D (-(1 / 2 : ℂ)) Xv).trace -
        (σK * Pu * alphaConj D (-(1 / 2 : ℂ)) Xv).trace‖ ≤ M ^ b * ε_21 := by
    rw [← Matrix.trace_sub,
      show Y * Yᴴ * Pu * alphaConj D (-(1 / 2 : ℂ)) Xv - σK * Pu * alphaConj D (-(1 / 2 : ℂ)) Xv =
        (Y * Yᴴ - σK) * (Pu * alphaConj D (-(1 / 2 : ℂ)) Xv) by
        rw [Matrix.sub_mul]; simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    calc ‖((Pu * alphaConj D (-(1 / 2 : ℂ)) Xv) * (Y * Yᴴ - σK)).trace‖
        ≤ opNorm (Pu * alphaConj D (-(1 / 2 : ℂ)) Xv) * trNorm (Y * Yᴴ - σK) :=
          norm_trace_mul_le_opNorm_mul_trNorm _ _
      _ ≤ (1 * M ^ b) * ε_21 :=
          mul_le_mul ((opNorm_mul_le _ _).trans (mul_le_mul hPu_norm hαXv_norm (opNorm_nonneg _) zero_le_one))
            h21 (trNorm_nonneg _) (by positivity)
      _ = M ^ b * ε_21 := by ring
  -- Step 4: replace `α_{-1/2}(X_v)` by `embedOp hB₂ (α_{-1/2}^{D₂}(X_{v,2}))` in `σK`
  have hs4 : ‖(σK * Pu * alphaConj D (-(1 / 2 : ℂ)) Xv).trace -
        (σK * Pu * embedOp hB₂ (alphaConj D₂ (-(1 / 2 : ℂ)) Xv₂)).trace‖ ≤
      opNorm (alphaConj D (-(1 / 2 : ℂ)) Xv - embedOp hB₂ (alphaConj D₂ (-(1 / 2 : ℂ)) Xv₂)) := by
    rw [← Matrix.trace_sub,
      show σK * Pu * alphaConj D (-(1 / 2 : ℂ)) Xv - σK * Pu * embedOp hB₂ (alphaConj D₂ (-(1 / 2 : ℂ)) Xv₂) =
        σK * (Pu * (alphaConj D (-(1 / 2 : ℂ)) Xv - embedOp hB₂ (alphaConj D₂ (-(1 / 2 : ℂ)) Xv₂))) by
        rw [Matrix.mul_sub, Matrix.mul_sub]; simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    calc ‖_‖ ≤ opNorm (Pu * (alphaConj D (-(1 / 2 : ℂ)) Xv - embedOp hB₂ (alphaConj D₂ (-(1 / 2 : ℂ)) Xv₂))) *
            trNorm σK := norm_trace_mul_le_opNorm_mul_trNorm _ _
      _ ≤ (1 * opNorm _) * 1 := by
          rw [trNorm_isState hσK_st]
          exact mul_le_mul_of_nonneg_right ((opNorm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right hPu_norm (opNorm_nonneg _))) zero_le_one
      _ = opNorm _ := by ring
  -- Step 5: screening `σK` vs `σ` on `B₂`!
  have hs5 : ‖(σK * Pu * embedOp hB₂ (alphaConj D₂ (-(1 / 2 : ℂ)) Xv₂)).trace -
        (σ * Pu * embedOp hB₂ (alphaConj D₂ (-(1 / 2 : ℂ)) Xv₂)).trace‖ ≤ M ^ b * ε_scr := by
    have hPu_B₂ : Pu = embedOp hB₂ (pauliWordOp hBloc_B₂ u) := by
      dsimp only [Pu]
      rw [pauliWordOp_eq_embedOp hBloc u, pauliWordOp_eq_embedOp hBloc_B₂ u]
      exact embedOp_trans hBloc_B₂ hB₂ _
    let O_B₂ : Op d q B₂ := pauliWordOp hBloc_B₂ u * alphaConj D₂ (-(1 / 2 : ℂ)) Xv₂
    have hPu_B₂_norm : opNorm (pauliWordOp hBloc_B₂ u) ≤ 1 := by
      have hU := pauliWordOp_isUnitary hBloc_B₂ u
      have h1 := opNorm_unitary_mul_21 hU (1 : Op d q B₂)
      rw [Matrix.mul_one] at h1
      have hop1 : opNorm (1 : Op d q B₂) ≤ 1 := by
        unfold opNorm; rw [Matrix.l2_opNorm_def]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp [Matrix.toEuclideanLin]
      linarith only [h1, hop1]
    have hOB₂_norm : opNorm O_B₂ ≤ M ^ b := by
      calc opNorm O_B₂ ≤ opNorm (pauliWordOp hBloc_B₂ u) * opNorm (alphaConj D₂ (-(1 / 2 : ℂ)) Xv₂) :=
            opNorm_mul_le _ _
        _ ≤ 1 * M ^ b := mul_le_mul hPu_B₂_norm hαXv₂_norm (opNorm_nonneg _) zero_le_one
        _ = M ^ b := one_mul _
    rw [← Matrix.trace_sub, hPu_B₂,
      show σK * embedOp hB₂ (pauliWordOp hBloc_B₂ u) * embedOp hB₂ (alphaConj D₂ (-(1 / 2 : ℂ)) Xv₂) -
          σ * embedOp hB₂ (pauliWordOp hBloc_B₂ u) * embedOp hB₂ (alphaConj D₂ (-(1 / 2 : ℂ)) Xv₂) =
        (σK - σ) * embedOp hB₂ O_B₂ by
        rw [embedOp_mul hB₂, Matrix.sub_mul]; simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm, ← trace_mul_partialTrace hB₂ O_B₂ (σK - σ)]
    exact (norm_trace_mul_le_opNorm_mul_trNorm _ _).trans
      (mul_le_mul hOB₂_norm hscr (trNorm_nonneg _) (by positivity))
  -- Step 6: replace `embedOp hB₂ (α_{-1/2}^{D₂}(X_{v,2}))` back by `α_{-1/2}(X_v)` in `σ`, then `X_v` back by `P_v` in `Ω`!
  have hs6 : ‖(σ * Pu * embedOp hB₂ (alphaConj D₂ (-(1 / 2 : ℂ)) Xv₂)).trace -
        (σ * Pu * alphaConj D (-(1 / 2 : ℂ)) Xv).trace‖ ≤
      opNorm (alphaConj D (-(1 / 2 : ℂ)) Xv - embedOp hB₂ (alphaConj D₂ (-(1 / 2 : ℂ)) Xv₂)) := by
    rw [← Matrix.trace_sub,
      show σ * Pu * embedOp hB₂ (alphaConj D₂ (-(1 / 2 : ℂ)) Xv₂) - σ * Pu * alphaConj D (-(1 / 2 : ℂ)) Xv =
        -(σ * (Pu * (alphaConj D (-(1 / 2 : ℂ)) Xv - embedOp hB₂ (alphaConj D₂ (-(1 / 2 : ℂ)) Xv₂)))) by
        rw [Matrix.mul_sub, Matrix.mul_sub]; simp only [Matrix.mul_assoc]; abel,
      Matrix.trace_neg, norm_neg, Matrix.trace_mul_comm]
    calc ‖_‖ ≤ opNorm (Pu * (alphaConj D (-(1 / 2 : ℂ)) Xv - embedOp hB₂ (alphaConj D₂ (-(1 / 2 : ℂ)) Xv₂))) *
            trNorm σ := norm_trace_mul_le_opNorm_mul_trNorm _ _
      _ ≤ (1 * opNorm _) * 1 := by
          rw [trNorm_isState hσ_st]
          exact mul_le_mul_of_nonneg_right ((opNorm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right hPu_norm (opNorm_nonneg _))) zero_le_one
      _ = opNorm _ := by ring
  have hs7 : ‖(σ * Pu * alphaConj D (-(1 / 2 : ℂ)) Xv).trace - (Ωᴴ * Pu * Ω * Pv).trace‖ ≤ opNorm (Xv - Pv) := by
    rw [← gibbsPurif_trace_alphaConj hD Pu Xv, ← Matrix.trace_sub,
      show Ωᴴ * Pu * Ω * Xv - Ωᴴ * Pu * Ω * Pv = (Puᴴ * Ω)ᴴ * (Ω * (Xv - Pv)) by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.mul_sub]; simp only [Matrix.mul_assoc]]
    refine (htr_cs _ _).trans ?_
    have hA : hsNorm (Puᴴ * Ω) ≤ 1 := by
      calc hsNorm (Puᴴ * Ω) ≤ opNorm Puᴴ * hsNorm Ω := hsNorm_mul_le_opNorm_mul_hsNorm_21 _ _
        _ = opNorm Pu * 1 := by dsimp only [Pu]; rw [(pauliWordOp_isHermitian hBloc u).eq, hΩ_norm]
        _ ≤ 1 := by linarith only [hPu_norm]
    have hB : hsNorm (Ω * (Xv - Pv)) ≤ opNorm (Xv - Pv) := by
      calc hsNorm (Ω * (Xv - Pv)) ≤ hsNorm Ω * opNorm (Xv - Pv) := hsNorm_mul_le_hsNorm_mul_opNorm_21 _ _
        _ = opNorm (Xv - Pv) := by rw [hΩ_norm, one_mul]
    exact (mul_le_mul hA hB (hsNorm_nonneg_21 _) zero_le_one).trans (by rw [one_mul])
  -- Combine all 7 triangle steps!
  have htot : ‖(Yᴴ * Pu * Y * Pv).trace - (Ωᴴ * Pu * Ω * Pv).trace‖ ≤
      2 * opNorm (Xv - Pv) +
      hsNorm (alphaConj D (-(1 / 2 : ℂ)) Xv * Y - Y * Xv) +
      M ^ b * (ε_21 + ε_scr) +
      2 * opNorm (alphaConj D (-(1 / 2 : ℂ)) Xv - embedOp hB₂ (alphaConj D₂ (-(1 / 2 : ℂ)) Xv₂)) := by
    have hsplit : (Yᴴ * Pu * Y * Pv).trace - (Ωᴴ * Pu * Ω * Pv).trace =
        ((Yᴴ * Pu * Y * Pv).trace - (Yᴴ * Pu * Y * Xv).trace) +
        ((Yᴴ * Pu * Y * Xv).trace - (Y * Yᴴ * Pu * alphaConj D (-(1 / 2 : ℂ)) Xv).trace) +
        ((Y * Yᴴ * Pu * alphaConj D (-(1 / 2 : ℂ)) Xv).trace - (σK * Pu * alphaConj D (-(1 / 2 : ℂ)) Xv).trace) +
        ((σK * Pu * alphaConj D (-(1 / 2 : ℂ)) Xv).trace - (σK * Pu * embedOp hB₂ (alphaConj D₂ (-(1 / 2 : ℂ)) Xv₂)).trace) +
        ((σK * Pu * embedOp hB₂ (alphaConj D₂ (-(1 / 2 : ℂ)) Xv₂)).trace - (σ * Pu * embedOp hB₂ (alphaConj D₂ (-(1 / 2 : ℂ)) Xv₂)).trace) +
        ((σ * Pu * embedOp hB₂ (alphaConj D₂ (-(1 / 2 : ℂ)) Xv₂)).trace - (σ * Pu * alphaConj D (-(1 / 2 : ℂ)) Xv).trace) +
        ((σ * Pu * alphaConj D (-(1 / 2 : ℂ)) Xv).trace - (Ωᴴ * Pu * Ω * Pv).trace) := by ring
    rw [hsplit]
    let d1 := (Yᴴ * Pu * Y * Pv).trace - (Yᴴ * Pu * Y * Xv).trace
    let d2 := (Yᴴ * Pu * Y * Xv).trace - (Y * Yᴴ * Pu * alphaConj D (-(1 / 2 : ℂ)) Xv).trace
    let d3 := (Y * Yᴴ * Pu * alphaConj D (-(1 / 2 : ℂ)) Xv).trace - (σK * Pu * alphaConj D (-(1 / 2 : ℂ)) Xv).trace
    let d4 := (σK * Pu * alphaConj D (-(1 / 2 : ℂ)) Xv).trace - (σK * Pu * embedOp hB₂ (alphaConj D₂ (-(1 / 2 : ℂ)) Xv₂)).trace
    let d5 := (σK * Pu * embedOp hB₂ (alphaConj D₂ (-(1 / 2 : ℂ)) Xv₂)).trace - (σ * Pu * embedOp hB₂ (alphaConj D₂ (-(1 / 2 : ℂ)) Xv₂)).trace
    let d6 := (σ * Pu * embedOp hB₂ (alphaConj D₂ (-(1 / 2 : ℂ)) Xv₂)).trace - (σ * Pu * alphaConj D (-(1 / 2 : ℂ)) Xv).trace
    let d7 := (σ * Pu * alphaConj D (-(1 / 2 : ℂ)) Xv).trace - (Ωᴴ * Pu * Ω * Pv).trace
    have htri7 : ‖d1 + d2 + d3 + d4 + d5 + d6 + d7‖ ≤
        ‖d1‖ + ‖d2‖ + ‖d3‖ + ‖d4‖ + ‖d5‖ + ‖d6‖ + ‖d7‖ :=
      calc ‖d1 + d2 + d3 + d4 + d5 + d6 + d7‖
          ≤ ‖d1 + d2 + d3 + d4 + d5 + d6‖ + ‖d7‖ := norm_add_le _ _
        _ ≤ ‖d1 + d2 + d3 + d4 + d5‖ + ‖d6‖ + ‖d7‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ ‖d1 + d2 + d3 + d4‖ + ‖d5‖ + ‖d6‖ + ‖d7‖ := add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
        _ ≤ ‖d1 + d2 + d3‖ + ‖d4‖ + ‖d5‖ + ‖d6‖ + ‖d7‖ := add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl
        _ ≤ ‖d1 + d2‖ + ‖d3‖ + ‖d4‖ + ‖d5‖ + ‖d6‖ + ‖d7‖ := add_le_add (add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl) le_rfl
        _ ≤ ‖d1‖ + ‖d2‖ + ‖d3‖ + ‖d4‖ + ‖d5‖ + ‖d6‖ + ‖d7‖ := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl
    change ‖d1 + d2 + d3 + d4 + d5 + d6 + d7‖ ≤ _
    linarith only [htri7, hs1, hs2, hs3, hs4, hs5, hs6, hs7]
  linarith only [htot, hXv_sub_Pv, hint_Xv, hloc_Xv]

end PauliPairCompare

/-! ### Section 4: Asymptotic polylog absorption and main proof of Lemma 4.1 -/

section Assembly

/-- Elementary bound `(log R)^m ≤ K * R^(1/4)` for all `R ≥ 1`. -/
private lemma log_pow_le_rpow_quarter (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R → (Real.log R) ^ m ≤ K * R ^ (1 / 4 : ℝ) := by
  let K : ℝ := (4 * ((m : ℝ) + 1)) ^ m
  refine ⟨K, by positivity, fun R hR => ?_⟩
  have hlog_nn : 0 ≤ Real.log R := Real.log_nonneg hR
  have hstep : Real.log R ≤ (4 * ((m : ℝ) + 1)) * R ^ (1 / (4 * ((m : ℝ) + 1))) := by
    have h1 : Real.log (R ^ (1 / (4 * ((m : ℝ) + 1)))) ≤ R ^ (1 / (4 * ((m : ℝ) + 1))) := by
      have hpos : 0 < R ^ (1 / (4 * ((m : ℝ) + 1))) := Real.rpow_pos_of_pos (by linarith only [hR]) _
      linarith only [Real.log_le_sub_one_of_pos hpos]
    rw [Real.log_rpow (by linarith only [hR])] at h1
    have hpos : 0 < 4 * ((m : ℝ) + 1) := by positivity
    have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
    rw [← mul_assoc, mul_one_div_cancel hpos.ne', one_mul] at h2
    exact h2
  calc (Real.log R) ^ m
      ≤ ((4 * ((m : ℝ) + 1)) * R ^ (1 / (4 * ((m : ℝ) + 1)))) ^ m :=
        pow_le_pow_left₀ hlog_nn hstep m
    _ = K * (R ^ (1 / (4 * ((m : ℝ) + 1)))) ^ m := mul_pow _ _ _
    _ = K * R ^ ((m : ℝ) / (4 * ((m : ℝ) + 1))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [hR])]; congr 2; ring
    _ ≤ K * R ^ (1 / 4 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le hR
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith only

/-- Pure real-number asymptotic bound for Step 6 of Lemma 4.1 (extracted to keep `whnf` heartbeats low). -/
private lemma lem_4_1_pair_err_le_qtr {d q m_b deg_poly R b : ℕ}
    {C_u c_21 c_scr a_scr C_scr C_j c_j c₁ C_tail C_b C_L c_dec W_coef E_coeff Pref p L_21 L_cut : ℝ}
    (hCu : 0 < C_u) (hc₁_pos : 0 < c₁) (hCtail_pos : 0 < C_tail)
    (hCb_pos : 0 < C_b) (hCL_ge1 : 1 ≤ C_L) (hCj : 0 < C_j) (hCscr : 0 < C_scr)
    (hcdec_pos : 0 < c_dec) (hW_pos : 0 < W_coef) (hPref_pos : 0 < Pref) (hp : 0 < p)
    (hR16 : 16 ≤ R) (hlogR_ge1 : 1 ≤ Real.log (R : ℝ))
    (hLcut_ge1 : 1 ≤ L_cut) (hLcut_eq : L_cut = C_L * (Real.log (R : ℝ)) ^ (m_b + 1))
    (hb_le : (b : ℝ) ≤ C_b * (Real.log (R : ℝ)) ^ m_b)
    (hR_le_L21 : (R : ℝ) ≤ L_21)
    (hE_le_qtr : E_coeff * (Real.log (R : ℝ)) ^ (2 * m_b + 2) ≤ (c_dec / 4) * (R : ℝ))
    (hP_le_qtr : Real.log (Pref + 2) + ((deg_poly : ℝ) + p + 10) * Real.log (R : ℝ) ≤ (c_dec / 4) * (R : ℝ))
    (hW_eq : W_coef = 2 * (q : ℝ) * Real.log 4 + Real.log (1 + C_tail) + 2)
    (hCL_lb : (2 * C_b * W_coef + p + 10 + Real.log (16 * (1 + C_u) ^ 2 * (1 + C_tail) + 1)) / c₁ ≤ C_L)
    (hE_eq : E_coeff = C_b * (2 * (q : ℝ) * Real.log 4 + 4 * C_L + 4 + Real.log (1 + C_tail)) + 2 * C_L + 10)
    (hPref_eq : Pref = 32 * (1 + C_u) ^ 2 * (1 + C_tail) * (1 + ckgLetterNorm) * (1 + C_j) *
      (1 + C_scr) * (1 + C_b) * (1 + C_L) * (3 : ℝ) ^ (d * (Nat.ceil a_scr + 1)))
    (hcdec_21 : c_dec ≤ c_21) (hcdec_scr : c_dec ≤ c_scr / 2)
    (hcdec_j : c_dec ≤ c_j / 4) (hcdec_qtr : c_dec ≤ 1 / 4)
    (hdeg_ge : d * (Nat.ceil a_scr + 1) ≤ deg_poly) :
    let M_w : ℝ := Real.exp (2 * L_cut + 1)
    let ε_21 : ℝ := Real.exp (-c_21 * L_21)
    let ε_scr : ℝ := C_scr * ((3 : ℝ) ^ d * (R : ℝ) ^ d) ^ a_scr * Real.exp (-c_scr * ((R : ℝ) / 2))
    let ε_pt : ℝ := Real.exp (-(1 / 2 : ℝ) * L_21 ^ 4)
    (1 + C_u) ^ 2 * (4 : ℝ) ^ (2 * q * b) *
      (2 * (b : ℝ) * (1 + C_tail) ^ b * (C_tail * Real.exp (-c₁ * L_cut)) +
       (b : ℝ) * (M_w + C_tail) ^ b * (2 * L_cut * ckgLetterNorm * Real.exp (L_cut / 2 + 1) * ε_pt) +
       M_w ^ b * (ε_21 + ε_scr) +
       2 * (b : ℝ) * M_w ^ b *
         (4 * L_cut * ckgLetterNorm * Real.exp (L_cut / 2 + 1) * C_j * Real.exp (-c_j * ((R / 4 : ℕ) : ℝ)))) ≤
      (1 / 4 : ℝ) * (R : ℝ) ^ (-p) := by
  intro M_w ε_21 ε_scr ε_pt
  have hR_real : (16 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR16
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_real]
  have h4_eq : (4 : ℝ) ^ (2 * q * b) = Real.exp ((b : ℝ) * (2 * (q : ℝ) * Real.log 4)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
    congr 1; push_cast; ring
  have h1Ct_pow : (1 + C_tail) ^ b = Real.exp ((b : ℝ) * Real.log (1 + C_tail)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith only [hCtail_pos])]; ring
  have hM_pow : M_w ^ b = Real.exp ((b : ℝ) * (2 * L_cut + 1)) := by
    dsimp only [M_w]; rw [← Real.exp_nat_mul]
  have hMCt_pow : (M_w + C_tail) ^ b ≤ Real.exp ((b : ℝ) * (2 * L_cut + 2 + Real.log (1 + C_tail))) := by
    have h1 : M_w + C_tail ≤ Real.exp (2 * L_cut + 2 + Real.log (1 + C_tail)) := by
      rw [Real.exp_add, Real.exp_log (by linarith only [hCtail_pos])]
      have hM1 : (1 : ℝ) ≤ M_w := Real.one_le_exp (by linarith only [hLcut_ge1])
      have hM2 : M_w ≤ Real.exp (2 * L_cut + 2) := Real.exp_le_exp.mpr (by linarith only)
      nlinarith only [hM1, hM2, hCtail_pos]
    calc (M_w + C_tail) ^ b ≤ (Real.exp (2 * L_cut + 2 + Real.log (1 + C_tail))) ^ b :=
          pow_le_pow_left₀ (by positivity) h1 b
      _ = Real.exp ((b : ℝ) * (2 * L_cut + 2 + Real.log (1 + C_tail))) := (Real.exp_nat_mul _ _).symm
  have hR_negp_eq : (R : ℝ) ^ (-p) = Real.exp (-p * Real.log (R : ℝ)) := by
    rw [Real.rpow_def_of_pos hR_pos, mul_comm]
  have hterm1 : (1 + C_u) ^ 2 * (4 : ℝ) ^ (2 * q * b) *
      (2 * (b : ℝ) * (1 + C_tail) ^ b * (C_tail * Real.exp (-c₁ * L_cut))) ≤ (1 / 16 : ℝ) * (R : ℝ) ^ (-p) := by
    have hb_exp : (b : ℝ) ≤ Real.exp (b : ℝ) := by linarith only [Real.add_one_le_exp (b : ℝ)]
    have hpref : 32 * (1 + C_u) ^ 2 * C_tail ≤ Real.exp (Real.log (16 * (1 + C_u) ^ 2 * (1 + C_tail) + 1) + 1) := by
      rw [Real.exp_add, Real.exp_log (by positivity)]
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      have h2 : 32 * (1 + C_u) ^ 2 * C_tail ≤ (16 * (1 + C_u) ^ 2 * (1 + C_tail) + 1) * 2 := by
        nlinarith only [sq_nonneg (1 + C_u), hCtail_pos]
      exact h2.trans (mul_le_mul_of_nonneg_left he1 (by positivity))
    have hexp_sum : (b : ℝ) * (2 * (q : ℝ) * Real.log 4) + (b : ℝ) + (b : ℝ) * Real.log (1 + C_tail) +
          Real.log (16 * (1 + C_u) ^ 2 * (1 + C_tail) + 1) + 1 - c₁ * L_cut ≤ -p * Real.log (R : ℝ) := by
      have hc1L : (2 * C_b * W_coef + p + 10 + Real.log (16 * (1 + C_u) ^ 2 * (1 + C_tail) + 1)) *
          (Real.log (R : ℝ)) ^ (m_b + 1) ≤ c₁ * L_cut := by
        have h1 := (div_le_iff₀ hc₁_pos).mp hCL_lb
        have h2 : 2 * C_b * W_coef + p + 10 + Real.log (16 * (1 + C_u) ^ 2 * (1 + C_tail) + 1) ≤ c₁ * C_L := by linarith only [h1]
        calc _ ≤ (c₁ * C_L) * (Real.log (R : ℝ)) ^ (m_b + 1) := mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = c₁ * L_cut := by rw [hLcut_eq]; ring
      have hpow_ge1 : (1 : ℝ) ≤ (Real.log (R : ℝ)) ^ m_b := one_le_pow₀ hlogR_ge1
      have hpow_succ : (Real.log (R : ℝ)) ^ (m_b + 1) = (Real.log (R : ℝ)) ^ m_b * Real.log (R : ℝ) := pow_succ _ _
      have hbW : (b : ℝ) * W_coef ≤ C_b * W_coef * (Real.log (R : ℝ)) ^ (m_b + 1) := by
        calc (b : ℝ) * W_coef ≤ (C_b * (Real.log (R : ℝ)) ^ m_b) * W_coef := mul_le_mul_of_nonneg_right hb_le hW_pos.le
          _ = C_b * W_coef * (Real.log (R : ℝ)) ^ m_b := by ring
          _ ≤ C_b * W_coef * ((Real.log (R : ℝ)) ^ m_b * Real.log (R : ℝ)) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith only [hpow_ge1]) hlogR_ge1) (mul_nonneg hCb_pos.le hW_pos.le)
          _ = C_b * W_coef * (Real.log (R : ℝ)) ^ (m_b + 1) := by rw [hpow_succ]
      have hlog16_nn : 0 ≤ Real.log (16 * (1 + C_u) ^ 2 * (1 + C_tail) + 1) :=
        Real.log_nonneg (by nlinarith only [sq_nonneg (1 + C_u), hCtail_pos])
      have hpow_geR : Real.log (R : ℝ) ≤ (Real.log (R : ℝ)) ^ (m_b + 1) := by
        rw [hpow_succ]; nlinarith only [hpow_ge1, hlogR_ge1]
      have h1_le_pow : (1 : ℝ) ≤ (Real.log (R : ℝ)) ^ (m_b + 1) := one_le_pow₀ hlogR_ge1
      have h1_term : (b : ℝ) * W_coef ≤ 2 * C_b * W_coef * (Real.log (R : ℝ)) ^ (m_b + 1) := by
        have : 0 ≤ C_b * W_coef * (Real.log (R : ℝ)) ^ (m_b + 1) := by positivity
        linarith only [hbW, this]
      have h2_term : (p + 10 + Real.log (16 * (1 + C_u) ^ 2 * (1 + C_tail) + 1)) * Real.log (R : ℝ) ≤
          (p + 10 + Real.log (16 * (1 + C_u) ^ 2 * (1 + C_tail) + 1)) * (Real.log (R : ℝ)) ^ (m_b + 1) :=
        mul_le_mul_of_nonneg_left hpow_geR (by linarith only [hp, hlog16_nn])
      have h3_term : p * Real.log (R : ℝ) + Real.log (16 * (1 + C_u) ^ 2 * (1 + C_tail) + 1) + 1 ≤
          (p + 10 + Real.log (16 * (1 + C_u) ^ 2 * (1 + C_tail) + 1)) * Real.log (R : ℝ) := by
        nlinarith only [hlogR_ge1, hp, hlog16_nn]
      have hsum_comb : (b : ℝ) * W_coef + p * Real.log (R : ℝ) + Real.log (16 * (1 + C_u) ^ 2 * (1 + C_tail) + 1) + 1 ≤ c₁ * L_cut := by
        linarith only [hc1L, h1_term, h2_term, h3_term]
      rw [hW_eq] at hsum_comb
      have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg _
      linarith only [hsum_comb, hb_nn]
    rw [h4_eq, h1Ct_pow, hR_negp_eq]
    calc (1 + C_u) ^ 2 * Real.exp ((b : ℝ) * (2 * (q : ℝ) * Real.log 4)) *
          (2 * (b : ℝ) * Real.exp ((b : ℝ) * Real.log (1 + C_tail)) * (C_tail * Real.exp (-c₁ * L_cut)))
        = (1 / 16 : ℝ) * (32 * (1 + C_u) ^ 2 * C_tail) * (b : ℝ) *
            Real.exp ((b : ℝ) * (2 * (q : ℝ) * Real.log 4)) *
            Real.exp ((b : ℝ) * Real.log (1 + C_tail)) * Real.exp (-c₁ * L_cut) := by ring
      _ ≤ (1 / 16 : ℝ) * Real.exp (Real.log (16 * (1 + C_u) ^ 2 * (1 + C_tail) + 1) + 1) * Real.exp (b : ℝ) *
            Real.exp ((b : ℝ) * (2 * (q : ℝ) * Real.log 4)) *
            Real.exp ((b : ℝ) * Real.log (1 + C_tail)) * Real.exp (-c₁ * L_cut) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact mul_le_mul (mul_le_mul_of_nonneg_left hpref (by norm_num)) hb_exp (Nat.cast_nonneg _) (by positivity)
      _ = (1 / 16 : ℝ) * Real.exp ((b : ℝ) * (2 * (q : ℝ) * Real.log 4) + (b : ℝ) +
            (b : ℝ) * Real.log (1 + C_tail) + Real.log (16 * (1 + C_u) ^ 2 * (1 + C_tail) + 1) + 1 - c₁ * L_cut) := by
          rw [mul_assoc (1 / 16 : ℝ), mul_assoc (1 / 16 : ℝ), mul_assoc (1 / 16 : ℝ), mul_assoc (1 / 16 : ℝ),
            ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 2; ring
      _ ≤ (1 / 16 : ℝ) * Real.exp (-p * Real.log (R : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_sum) (by norm_num)
  have hE_dom : (b : ℝ) * (2 * (q : ℝ) * Real.log 4 + 2 * L_cut + 2 + Real.log (1 + C_tail)) +
      L_cut / 2 + 1 + (b : ℝ) + L_cut ≤ E_coeff * (Real.log (R : ℝ)) ^ (2 * m_b + 2) := by
    have hpow_ge : (Real.log (R : ℝ)) ^ m_b ≤ (Real.log (R : ℝ)) ^ (2 * m_b + 2) :=
      pow_le_pow_right₀ hlogR_ge1 (by omega)
    have hpow_L : (Real.log (R : ℝ)) ^ (m_b + 1) ≤ (Real.log (R : ℝ)) ^ (2 * m_b + 2) :=
      pow_le_pow_right₀ hlogR_ge1 (by omega)
    have hpow_bL : (Real.log (R : ℝ)) ^ m_b * (Real.log (R : ℝ)) ^ (m_b + 1) ≤ (Real.log (R : ℝ)) ^ (2 * m_b + 2) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hlogR_ge1 (by omega)
    have hpow1 : (1 : ℝ) ≤ (Real.log (R : ℝ)) ^ (2 * m_b + 2) := one_le_pow₀ hlogR_ge1
    have hbL : (b : ℝ) * L_cut ≤ C_b * C_L * (Real.log (R : ℝ)) ^ (2 * m_b + 2) := by
      rw [hLcut_eq]
      calc (b : ℝ) * (C_L * (Real.log (R : ℝ)) ^ (m_b + 1))
          ≤ (C_b * (Real.log (R : ℝ)) ^ m_b) * (C_L * (Real.log (R : ℝ)) ^ (m_b + 1)) :=
            mul_le_mul hb_le le_rfl (by positivity) (by positivity)
        _ = C_b * C_L * ((Real.log (R : ℝ)) ^ m_b * (Real.log (R : ℝ)) ^ (m_b + 1)) := by ring
        _ ≤ C_b * C_L * (Real.log (R : ℝ)) ^ (2 * m_b + 2) := mul_le_mul_of_nonneg_left hpow_bL (by positivity)
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hlogCt_nn : 0 ≤ Real.log (1 + C_tail) := Real.log_nonneg (by linarith only [hCtail_pos])
    have hb_const : (b : ℝ) * (2 * (q : ℝ) * Real.log 4 + 3 + Real.log (1 + C_tail)) ≤
        C_b * (2 * (q : ℝ) * Real.log 4 + 3 + Real.log (1 + C_tail)) * (Real.log (R : ℝ)) ^ (2 * m_b + 2) := by
      calc _ ≤ (C_b * (Real.log (R : ℝ)) ^ m_b) * (2 * (q : ℝ) * Real.log 4 + 3 + Real.log (1 + C_tail)) :=
            mul_le_mul_of_nonneg_right hb_le (by positivity)
        _ = C_b * (2 * (q : ℝ) * Real.log 4 + 3 + Real.log (1 + C_tail)) * (Real.log (R : ℝ)) ^ m_b := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow_ge (by positivity)
    have hL_le : (3 / 2 : ℝ) * L_cut ≤ 2 * C_L * (Real.log (R : ℝ)) ^ (2 * m_b + 2) := by
      rw [hLcut_eq]
      have h1 : (3 / 2 : ℝ) * (C_L * (Real.log (R : ℝ)) ^ (m_b + 1)) ≤ 2 * C_L * (Real.log (R : ℝ)) ^ (m_b + 1) := by
        nlinarith only [hCL_ge1, pow_nonneg (by linarith only [hlogR_ge1] : (0 : ℝ) ≤ Real.log (R : ℝ)) (m_b + 1)]
      exact h1.trans (mul_le_mul_of_nonneg_left hpow_L (by positivity))
    rw [hE_eq]
    have hsurp : 0 ≤ C_b * (2 * C_L + 1) * (Real.log (R : ℝ)) ^ (2 * m_b + 2) := by positivity
    linarith only [hbL, hb_const, hL_le, hpow1, hsurp]
  have hPref_exp : ∀ (X : ℝ), 0 ≤ X → X ≤ Pref → X ≤ Real.exp (Real.log (Pref + 2)) := fun X _ hX => by
    rw [Real.exp_log (by linarith only [hPref_pos])]; linarith only [hX]
  have hterm2 : (1 + C_u) ^ 2 * (4 : ℝ) ^ (2 * q * b) *
      ((b : ℝ) * (M_w + C_tail) ^ b * (2 * L_cut * ckgLetterNorm * Real.exp (L_cut / 2 + 1) * ε_pt)) ≤
      (1 / 16 : ℝ) * (R : ℝ) ^ (-p) := by
    have h32_le : 32 * (1 + C_u) ^ 2 * ckgLetterNorm ≤ Pref := by
      rw [hPref_eq]
      have h1 : (1 : ℝ) ≤ (1 + C_tail) := by linarith only [hCtail_pos]
      have h2 : (1 : ℝ) ≤ (1 + C_j) := by linarith only [hCj]
      have h3 : (1 : ℝ) ≤ (1 + C_scr) := by linarith only [hCscr]
      have h4 : (1 : ℝ) ≤ (1 + C_b) := by linarith only [hCb_pos]
      have h5 : (1 : ℝ) ≤ (1 + C_L) := by linarith only [hCL_ge1]
      have h6 : (1 : ℝ) ≤ (3 : ℝ) ^ (d * (Nat.ceil a_scr + 1)) := one_le_pow₀ (by norm_num)
      have h7 : ckgLetterNorm ≤ 1 + ckgLetterNorm := by linarith only
      have hmul : (1 : ℝ) ≤ (1 + C_tail) * (1 + C_j) * (1 + C_scr) * (1 + C_b) * (1 + C_L) * (3 : ℝ) ^ (d * (Nat.ceil a_scr + 1)) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3) h4) h5) h6
      calc 32 * (1 + C_u) ^ 2 * ckgLetterNorm
          = (32 * (1 + C_u) ^ 2) * ckgLetterNorm * 1 := by ring
        _ ≤ (32 * (1 + C_u) ^ 2) * (1 + ckgLetterNorm) *
              ((1 + C_tail) * (1 + C_j) * (1 + C_scr) * (1 + C_b) * (1 + C_L) * (3 : ℝ) ^ (d * (Nat.ceil a_scr + 1))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h7 (by positivity)) hmul zero_le_one (by have := ckgLetterNorm_pos; positivity)
        _ = _ := by ring
    have hb_exp : (b : ℝ) ≤ Real.exp (b : ℝ) := by linarith only [Real.add_one_le_exp (b : ℝ)]
    have hL_exp : L_cut ≤ Real.exp L_cut := by linarith only [Real.add_one_le_exp L_cut]
    have hpt_dec : c_dec * (R : ℝ) ≤ (1 / 2 : ℝ) * L_21 ^ 4 := by
      have h2 : L_21 ≤ L_21 ^ 4 := by
        calc L_21 = L_21 ^ 1 := (pow_one _).symm
          _ ≤ L_21 ^ 4 := pow_le_pow_right₀ (by linarith only [hR_le_L21, hR_real]) (by norm_num)
      nlinarith only [hR_le_L21, h2, hcdec_qtr, hR_real]
    rw [h4_eq, hR_negp_eq]
    calc (1 + C_u) ^ 2 * Real.exp ((b : ℝ) * (2 * (q : ℝ) * Real.log 4)) *
          ((b : ℝ) * (M_w + C_tail) ^ b * (2 * L_cut * ckgLetterNorm * Real.exp (L_cut / 2 + 1) * Real.exp (-(1 / 2 : ℝ) * L_21 ^ 4)))
        = (1 / 16 : ℝ) * (32 * (1 + C_u) ^ 2 * ckgLetterNorm) * (b : ℝ) * L_cut *
            Real.exp ((b : ℝ) * (2 * (q : ℝ) * Real.log 4)) * (M_w + C_tail) ^ b *
            Real.exp (L_cut / 2 + 1) * Real.exp (-(1 / 2 : ℝ) * L_21 ^ 4) := by ring
      _ ≤ (1 / 16 : ℝ) * Real.exp (Real.log (Pref + 2)) * Real.exp (b : ℝ) * Real.exp L_cut *
            Real.exp ((b : ℝ) * (2 * (q : ℝ) * Real.log 4)) *
            Real.exp ((b : ℝ) * (2 * L_cut + 2 + Real.log (1 + C_tail))) *
            Real.exp (L_cut / 2 + 1) * Real.exp (-c_dec * (R : ℝ)) := by
          apply mul_le_mul _ (Real.exp_le_exp.mpr (by linarith only [hpt_dec])) (Real.exp_pos _).le (by positivity)
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          apply mul_le_mul _ hMCt_pow (by positivity) (by positivity)
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          apply mul_le_mul _ hL_exp (by linarith only [hLcut_ge1]) (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hPref_exp _ (by have := ckgLetterNorm_pos; positivity) h32_le) (by norm_num))
            hb_exp (Nat.cast_nonneg _) (by positivity)
      _ = (1 / 16 : ℝ) * Real.exp (Real.log (Pref + 2) +
            ((b : ℝ) * (2 * (q : ℝ) * Real.log 4 + 2 * L_cut + 2 + Real.log (1 + C_tail)) +
              L_cut / 2 + 1 + (b : ℝ) + L_cut) - c_dec * (R : ℝ)) := by
          rw [mul_assoc (1 / 16 : ℝ), mul_assoc (1 / 16 : ℝ), mul_assoc (1 / 16 : ℝ),
            mul_assoc (1 / 16 : ℝ), mul_assoc (1 / 16 : ℝ), mul_assoc (1 / 16 : ℝ),
            ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 2; ring
      _ ≤ (1 / 16 : ℝ) * Real.exp (-p * Real.log (R : ℝ)) := by
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
          have hdeg_nn : 0 ≤ (deg_poly : ℝ) := Nat.cast_nonneg _
          nlinarith only [hE_dom, hE_le_qtr, hP_le_qtr, hlogR_ge1, hdeg_nn, hp, hcdec_pos, hR_pos]
  have hterm3 : (1 + C_u) ^ 2 * (4 : ℝ) ^ (2 * q * b) * (M_w ^ b * (ε_21 + ε_scr)) ≤
      (1 / 16 : ℝ) * (R : ℝ) ^ (-p) := by
    have h21_dec : ε_21 ≤ Real.exp (-c_dec * (R : ℝ)) := by
      apply Real.exp_le_exp.mpr; nlinarith only [hcdec_21, hR_le_L21, hcdec_pos, hR_pos]
    have hscr_dec : ε_scr ≤ C_scr * (3 : ℝ) ^ (d * (Nat.ceil a_scr + 1)) * (R : ℝ) ^ deg_poly * Real.exp (-c_dec * (R : ℝ)) := by
      dsimp only [ε_scr]
      have ha_le : a_scr ≤ ((Nat.ceil a_scr + 1 : ℕ) : ℝ) := by
        have := Nat.le_ceil a_scr; push_cast; linarith only [this]
      have hbase_ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ d * (R : ℝ) ^ d :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith only [hR_real]))
      have hpow_a : ((3 : ℝ) ^ d * (R : ℝ) ^ d) ^ a_scr ≤
          (3 : ℝ) ^ (d * (Nat.ceil a_scr + 1)) * (R : ℝ) ^ deg_poly := by
        calc ((3 : ℝ) ^ d * (R : ℝ) ^ d) ^ a_scr
            ≤ ((3 : ℝ) ^ d * (R : ℝ) ^ d) ^ ((Nat.ceil a_scr + 1 : ℕ) : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hbase_ge1 ha_le
          _ = ((3 : ℝ) ^ d * (R : ℝ) ^ d) ^ (Nat.ceil a_scr + 1) := Real.rpow_natCast _ _
          _ = (3 : ℝ) ^ (d * (Nat.ceil a_scr + 1)) * (R : ℝ) ^ (d * (Nat.ceil a_scr + 1)) := by
              rw [mul_pow, ← pow_mul, ← pow_mul]
          _ ≤ (3 : ℝ) ^ (d * (Nat.ceil a_scr + 1)) * (R : ℝ) ^ deg_poly :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hR_real]) hdeg_ge) (by positivity)
      have hexp_s : Real.exp (-c_scr * ((R : ℝ) / 2)) ≤ Real.exp (-c_dec * (R : ℝ)) := by
        apply Real.exp_le_exp.mpr; nlinarith only [hcdec_scr, hR_pos]
      calc C_scr * ((3 : ℝ) ^ d * (R : ℝ) ^ d) ^ a_scr * Real.exp (-c_scr * ((R : ℝ) / 2))
          ≤ C_scr * ((3 : ℝ) ^ (d * (Nat.ceil a_scr + 1)) * (R : ℝ) ^ deg_poly) * Real.exp (-c_dec * (R : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_a hCscr.le) hexp_s (Real.exp_pos _).le (by positivity)
        _ = C_scr * (3 : ℝ) ^ (d * (Nat.ceil a_scr + 1)) * (R : ℝ) ^ deg_poly * Real.exp (-c_dec * (R : ℝ)) := by ring
    have hsum_eps : ε_21 + ε_scr ≤ (1 + C_scr) * (3 : ℝ) ^ (d * (Nat.ceil a_scr + 1)) * (R : ℝ) ^ deg_poly * Real.exp (-c_dec * (R : ℝ)) := by
      have h1_le : (1 : ℝ) ≤ (3 : ℝ) ^ (d * (Nat.ceil a_scr + 1)) * (R : ℝ) ^ deg_poly :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith only [hR_real]))
      have he_nn : 0 ≤ Real.exp (-c_dec * (R : ℝ)) := (Real.exp_pos _).le
      nlinarith only [h21_dec, hscr_dec, h1_le, he_nn]
    have h16_le : 16 * (1 + C_u) ^ 2 * (1 + C_scr) * (3 : ℝ) ^ (d * (Nat.ceil a_scr + 1)) ≤ Pref := by
      rw [hPref_eq]
      have h1 : (1 : ℝ) ≤ (1 + C_tail) := by linarith only [hCtail_pos]
      have h2 : (1 : ℝ) ≤ (1 + ckgLetterNorm) := by have := ckgLetterNorm_pos; linarith only [this]
      have h3 : (1 : ℝ) ≤ (1 + C_j) := by linarith only [hCj]
      have h4 : (1 : ℝ) ≤ (1 + C_b) := by linarith only [hCb_pos]
      have h5 : (1 : ℝ) ≤ (1 + C_L) := by linarith only [hCL_ge1]
      have hmul : (1 : ℝ) ≤ (1 + C_tail) * (1 + ckgLetterNorm) * (1 + C_j) * (1 + C_b) * (1 + C_L) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le h1 h2) h3) h4) h5
      calc 16 * (1 + C_u) ^ 2 * (1 + C_scr) * (3 : ℝ) ^ (d * (Nat.ceil a_scr + 1))
          ≤ 32 * (1 + C_u) ^ 2 * (1 + C_scr) * (3 : ℝ) ^ (d * (Nat.ceil a_scr + 1)) * 1 := by
            have : 0 ≤ (1 + C_u) ^ 2 * (1 + C_scr) * (3 : ℝ) ^ (d * (Nat.ceil a_scr + 1)) := by positivity
            linarith only [this]
        _ ≤ 32 * (1 + C_u) ^ 2 * (1 + C_scr) * (3 : ℝ) ^ (d * (Nat.ceil a_scr + 1)) *
              ((1 + C_tail) * (1 + ckgLetterNorm) * (1 + C_j) * (1 + C_b) * (1 + C_L)) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = _ := by ring
    have hRdeg_eq : (R : ℝ) ^ deg_poly = Real.exp ((deg_poly : ℝ) * Real.log (R : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hR_pos, mul_comm]
    rw [h4_eq, hM_pow, hR_negp_eq]
    calc (1 + C_u) ^ 2 * Real.exp ((b : ℝ) * (2 * (q : ℝ) * Real.log 4)) *
          (Real.exp ((b : ℝ) * (2 * L_cut + 1)) * (ε_21 + ε_scr))
        ≤ (1 / 16 : ℝ) * (16 * (1 + C_u) ^ 2 * (1 + C_scr) * (3 : ℝ) ^ (d * (Nat.ceil a_scr + 1))) *
            (R : ℝ) ^ deg_poly * Real.exp ((b : ℝ) * (2 * (q : ℝ) * Real.log 4)) *
            Real.exp ((b : ℝ) * (2 * L_cut + 1)) * Real.exp (-c_dec * (R : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hsum_eps (by positivity : (0 : ℝ) ≤ (1 + C_u) ^ 2 *
            Real.exp ((b : ℝ) * (2 * (q : ℝ) * Real.log 4)) * Real.exp ((b : ℝ) * (2 * L_cut + 1)))
          linarith only [this]
      _ ≤ (1 / 16 : ℝ) * Real.exp (Real.log (Pref + 2)) * Real.exp ((deg_poly : ℝ) * Real.log (R : ℝ)) *
            Real.exp ((b : ℝ) * (2 * (q : ℝ) * Real.log 4)) *
            Real.exp ((b : ℝ) * (2 * L_cut + 1)) * Real.exp (-c_dec * (R : ℝ)) := by
          rw [← hRdeg_eq]
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left (hPref_exp _ (by positivity) h16_le) (by norm_num)
      _ = (1 / 16 : ℝ) * Real.exp (Real.log (Pref + 2) + (deg_poly : ℝ) * Real.log (R : ℝ) +
            (b : ℝ) * (2 * (q : ℝ) * Real.log 4 + 2 * L_cut + 1) - c_dec * (R : ℝ)) := by
          rw [mul_assoc (1 / 16 : ℝ), mul_assoc (1 / 16 : ℝ), mul_assoc (1 / 16 : ℝ), mul_assoc (1 / 16 : ℝ),
            ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 2; ring
      _ ≤ (1 / 16 : ℝ) * Real.exp (-p * Real.log (R : ℝ)) := by
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
          have hlogCt_nn : 0 ≤ Real.log (1 + C_tail) := Real.log_nonneg (by linarith only [hCtail_pos])
          have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg _
          nlinarith only [hE_dom, hE_le_qtr, hP_le_qtr, hlogR_ge1, hlogCt_nn, hb_nn, hLcut_ge1, hp, hcdec_pos, hR_pos]
  have hterm4 : (1 + C_u) ^ 2 * (4 : ℝ) ^ (2 * q * b) *
      (2 * (b : ℝ) * M_w ^ b *
        (4 * L_cut * ckgLetterNorm * Real.exp (L_cut / 2 + 1) * C_j * Real.exp (-c_j * ((R / 4 : ℕ) : ℝ)))) ≤
      (1 / 16 : ℝ) * (R : ℝ) ^ (-p) := by
    have h128_le : 128 * (1 + C_u) ^ 2 * ckgLetterNorm * C_j ≤ 4 * Pref := by
      rw [hPref_eq]
      have h1 : (1 : ℝ) ≤ (1 + C_tail) := by linarith only [hCtail_pos]
      have h2 : (1 : ℝ) ≤ (1 + C_scr) := by linarith only [hCscr]
      have h3 : (1 : ℝ) ≤ (1 + C_b) := by linarith only [hCb_pos]
      have h4 : (1 : ℝ) ≤ (1 + C_L) := by linarith only [hCL_ge1]
      have h5 : (1 : ℝ) ≤ (3 : ℝ) ^ (d * (Nat.ceil a_scr + 1)) := one_le_pow₀ (by norm_num)
      have hmul : (1 : ℝ) ≤ (1 + C_tail) * (1 + C_scr) * (1 + C_b) * (1 + C_L) * (3 : ℝ) ^ (d * (Nat.ceil a_scr + 1)) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le h1 h2) h3) h4) h5
      have hck : ckgLetterNorm * C_j ≤ (1 + ckgLetterNorm) * (1 + C_j) := by
        have := ckgLetterNorm_pos; nlinarith only [this, hCj]
      calc 128 * (1 + C_u) ^ 2 * ckgLetterNorm * C_j
          = (128 * (1 + C_u) ^ 2) * (ckgLetterNorm * C_j) * 1 := by ring
        _ ≤ (128 * (1 + C_u) ^ 2) * ((1 + ckgLetterNorm) * (1 + C_j)) *
              ((1 + C_tail) * (1 + C_scr) * (1 + C_b) * (1 + C_L) * (3 : ℝ) ^ (d * (Nat.ceil a_scr + 1))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hck (by positivity)) hmul zero_le_one (by have := ckgLetterNorm_pos; positivity)
        _ = _ := by ring
    have hb_exp : (b : ℝ) ≤ Real.exp (b : ℝ) := by linarith only [Real.add_one_le_exp (b : ℝ)]
    have hL_exp : L_cut ≤ Real.exp L_cut := by linarith only [Real.add_one_le_exp L_cut]
    have hcj_R_clean : (3 / 4 : ℝ) * c_dec * (R : ℝ) ≤ c_j * ((R / 4 : ℕ) : ℝ) := by
      have hnat : 3 * R ≤ 16 * (R / 4) := by omega
      have hcast : 3 * (R : ℝ) ≤ 16 * ((R / 4 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hc4 : 4 * c_dec ≤ c_j := by linarith only [hcdec_j]
      nlinarith only [hcast, hc4, hcdec_pos, hR_pos]
    have h128_exp' : 128 * (1 + C_u) ^ 2 * ckgLetterNorm * C_j ≤ Real.exp (Real.log (Pref + 2) + 2) := by
      rw [Real.exp_add, Real.exp_log (by linarith only [hPref_pos])]
      have he2 : (4 : ℝ) ≤ Real.exp 2 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        rw [h2]; nlinarith only [h1]
      nlinarith only [h128_le, he2, hPref_pos]
    rw [h4_eq, hM_pow, hR_negp_eq]
    calc (1 + C_u) ^ 2 * Real.exp ((b : ℝ) * (2 * (q : ℝ) * Real.log 4)) *
          (2 * (b : ℝ) * Real.exp ((b : ℝ) * (2 * L_cut + 1)) *
            (4 * L_cut * ckgLetterNorm * Real.exp (L_cut / 2 + 1) * C_j * Real.exp (-c_j * ((R / 4 : ℕ) : ℝ))))
        = (1 / 16 : ℝ) * (128 * (1 + C_u) ^ 2 * ckgLetterNorm * C_j) * (b : ℝ) * L_cut *
            Real.exp ((b : ℝ) * (2 * (q : ℝ) * Real.log 4)) * Real.exp ((b : ℝ) * (2 * L_cut + 1)) *
            Real.exp (L_cut / 2 + 1) * Real.exp (-c_j * ((R / 4 : ℕ) : ℝ)) := by ring
      _ ≤ (1 / 16 : ℝ) * Real.exp (Real.log (Pref + 2) + 2) * Real.exp (b : ℝ) * Real.exp L_cut *
            Real.exp ((b : ℝ) * (2 * (q : ℝ) * Real.log 4)) * Real.exp ((b : ℝ) * (2 * L_cut + 1)) *
            Real.exp (L_cut / 2 + 1) * Real.exp (-(3 / 4 : ℝ) * c_dec * (R : ℝ)) := by
          apply mul_le_mul _ (Real.exp_le_exp.mpr (by linarith only [hcj_R_clean])) (Real.exp_pos _).le (by positivity)
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          apply mul_le_mul _ hL_exp (by linarith only [hLcut_ge1]) (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left h128_exp' (by norm_num)) hb_exp (Nat.cast_nonneg _) (by positivity)
      _ = (1 / 16 : ℝ) * Real.exp (Real.log (Pref + 2) + 2 +
            ((b : ℝ) * (2 * (q : ℝ) * Real.log 4 + 2 * L_cut + 1) + L_cut / 2 + 1 + (b : ℝ) + L_cut) -
            (3 / 4 : ℝ) * c_dec * (R : ℝ)) := by
          rw [mul_assoc (1 / 16 : ℝ), mul_assoc (1 / 16 : ℝ), mul_assoc (1 / 16 : ℝ),
            mul_assoc (1 / 16 : ℝ), mul_assoc (1 / 16 : ℝ), mul_assoc (1 / 16 : ℝ),
            ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 2; ring
      _ ≤ (1 / 16 : ℝ) * Real.exp (-p * Real.log (R : ℝ)) := by
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
          have hlogCt_nn : 0 ≤ Real.log (1 + C_tail) := Real.log_nonneg (by linarith only [hCtail_pos])
          have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg _
          have hdeg_nn : 0 ≤ (deg_poly : ℝ) := Nat.cast_nonneg _
          nlinarith only [hE_dom, hE_le_qtr, hP_le_qtr, hlogR_ge1, hlogCt_nn, hb_nn, hdeg_nn, hp, hcdec_pos, hR_pos]
  linarith only [hterm1, hterm2, hterm3, hterm4]

private lemma bellProj_supportedIn_41 {d q : ℕ} {Λ : Finset (Site d)} {x : Site d} (hx : x ∈ Λ) :
    SuperOpSupportedIn ({x} : Finset (Site d)) (Finset.singleton_subset_iff.mpr hx)
      (bellProj (q := q) (Λ := Λ) x) := by
  refine ⟨bellProj (q := q) (Λ := {x}) x, fun A E => ?_⟩
  change twirlOp {x} (embedOp _ A * embedOp _ E) = embedOp _ (twirlOp {x} A) * embedOp _ E
  rw [twirlOp_singleton_eq_pauli_avg hx, twirlOp_singleton_eq_pauli_avg (Finset.mem_singleton_self x),
    embedOp_smul, Matrix.smul_mul, embedOp_sum_41, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [embedOp_mul, embedOp_mul]
  have hcomm : onSitePauli hx u * embedOp Finset.sdiff_subset E =
      embedOp Finset.sdiff_subset E * onSitePauli hx u := by
    rw [onSitePauli_eq_embedOp hx u]
    exact embedOp_comm_of_disjoint (Finset.singleton_subset_iff.mpr hx) Finset.sdiff_subset
      (Finset.disjoint_singleton_left.mpr (by simp)) _ _
  have heq1 : embedOp (Finset.singleton_subset_iff.mpr hx) (onSitePauli (Finset.mem_singleton_self x) u) =
      onSitePauli hx u := by
    ext i j
    simp only [embedOp, onSitePauli, Matrix.of_apply]
    by_cases h1 : ∀ k : Λ, k.1 ∉ ({x} : Finset (Site d)) → i k = j k
    · have h2 : ∀ k : Λ, k.1 ≠ x → i k = j k := fun k hk => h1 k (by simpa using hk)
      rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn), ite_eq_left_iff.mpr (fun hn => absurd h2 hn)]
      rw [ite_eq_left_iff.mpr (fun hn => absurd (fun k hk => absurd (Finset.mem_singleton.mp k.2) hk) hn)]
    · have h2 : ¬∀ k : Λ, k.1 ≠ x → i k = j k := fun h => h1 (fun k hk => h k (by simpa using hk))
      rw [ite_eq_right_iff.mpr (fun hn => absurd hn h1), ite_eq_right_iff.mpr (fun hn => absurd hn h2)]
  rw [heq1]
  calc onSitePauli hx u * (embedOp (Finset.singleton_subset_iff.mpr hx) A * embedOp Finset.sdiff_subset E) * onSitePauli hx u
      = onSitePauli hx u * embedOp (Finset.singleton_subset_iff.mpr hx) A *
          (embedOp Finset.sdiff_subset E * onSitePauli hx u) := by simp only [Matrix.mul_assoc]
    _ = onSitePauli hx u * embedOp (Finset.singleton_subset_iff.mpr hx) A *
          (onSitePauli hx u * embedOp Finset.sdiff_subset E) := by rw [← hcomm]
    _ = onSitePauli hx u * embedOp (Finset.singleton_subset_iff.mpr hx) A *
          onSitePauli hx u * embedOp Finset.sdiff_subset E := by simp only [Matrix.mul_assoc]

private lemma superOpHSNorm_bellProj_le_one_41 {d q : ℕ} {Λ : Finset (Site d)} (x : Site d) :
    superOpHSNorm (bellProj (d := d) (q := q) (Λ := Λ) x) ≤ 1 := by
  refine superOpHSNorm_le_of_bound _ zero_le_one fun M => ?_
  rw [one_mul]
  have h1 : (hsNorm (bellProj x M)) ^ 2 ≤ (hsNorm M) ^ 2 := by
    have hsq : (hsNorm M) ^ 2 = (hsNorm (bellProj x M)) ^ 2 + (hsNorm (M - bellProj x M)) ^ 2 := by
      have horth : hsInner (bellProj x M) (M - bellProj x M) = 0 := by
        rw [show hsInner (bellProj x M) (M - bellProj x M) =
          hsInner (bellProj x M) M - hsInner (bellProj x M) (bellProj x M) by
          simp [hsInner, Matrix.mul_sub, Matrix.trace_sub]]
        rw [bellProj_symm x M (bellProj x M), bellProj_idem x M, ← bellProj_symm x M M, sub_self]
      have hadd : M = bellProj x M + (M - bellProj x M) := by abel
      conv_lhs => rw [hadd]
      rw [hsNorm_sq, hsNorm_sq, hsNorm_sq]
      unfold hsInner at horth
      rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, horth]
      have horth2 : ((M - bellProj x M)ᴴ * bellProj x M).trace = 0 := by
        have h := congr_arg star horth
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          star_zero] at h
        exact h
      rw [horth2]; simp
    nlinarith only [hsq, sq_nonneg (hsNorm (M - bellProj x M))]
  nlinarith only [h1, hsNorm_nonneg_21 (bellProj x M), hsNorm_nonneg_21 M]

private lemma superOpHSNorm_transportedQ_le_one_41 {d q : ℕ} {Λ : Finset (Site d)}
    {U Uinv : SuperOp d q Λ} (hU : IsDoubledUnitary U) (hUinv : IsDoubledUnitary Uinv)
    (hUUinv : U.comp Uinv = LinearMap.id) (x : Site d) :
    superOpHSNorm (transportedQ U Uinv x) ≤ 1 := by
  refine superOpHSNorm_le_of_bound _ zero_le_one fun M => ?_
  rw [one_mul]
  have h1 : transportedQ U Uinv x M = U (Uinv M - bellProj x (Uinv M)) := by
    simp only [transportedQ, transportedP, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
    have h2 : U (Uinv M) = M := LinearMap.congr_fun hUUinv M
    rw [map_sub, h2]
  rw [h1, hsNorm_isDoubledUnitary hU]
  have hsq : (hsNorm (Uinv M)) ^ 2 = (hsNorm (bellProj x (Uinv M))) ^ 2 + (hsNorm (Uinv M - bellProj x (Uinv M))) ^ 2 := by
    have horth : hsInner (bellProj x (Uinv M)) (Uinv M - bellProj x (Uinv M)) = 0 := by
      rw [show hsInner (bellProj x (Uinv M)) (Uinv M - bellProj x (Uinv M)) =
        hsInner (bellProj x (Uinv M)) (Uinv M) - hsInner (bellProj x (Uinv M)) (bellProj x (Uinv M)) by
        simp [hsInner, Matrix.mul_sub, Matrix.trace_sub]]
      rw [bellProj_symm x (Uinv M) (bellProj x (Uinv M)), bellProj_idem x (Uinv M),
        ← bellProj_symm x (Uinv M) (Uinv M), sub_self]
    have hadd : Uinv M = bellProj x (Uinv M) + (Uinv M - bellProj x (Uinv M)) := by abel
    conv_lhs => rw [hadd]
    rw [hsNorm_sq, hsNorm_sq, hsNorm_sq]
    unfold hsInner at horth
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, horth]
    have horth2 : ((Uinv M - bellProj x (Uinv M))ᴴ * bellProj x (Uinv M)).trace = 0 := by
      have h := congr_arg star horth
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        star_zero] at h
      exact h
    rw [horth2]; simp
  rw [hsNorm_isDoubledUnitary hUinv] at hsq
  change hsNorm (Uinv M - bellProj x (Uinv M)) ≤ hsNorm M
  nlinarith only [hsq, sq_nonneg (hsNorm (bellProj x (Uinv M))),
    hsNorm_nonneg_21 (Uinv M - bellProj x (Uinv M)), hsNorm_nonneg_21 M]

/-- **Lemma 4.1 (Low-energy probe):** proved directly against the exact locked Gate 1 signature! -/
theorem lem_4_1_low_energy_probe_proved {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (LR : LiebRobinsonInputs d q r₀ J) (_FA : ClassicalFourierInputs)
    (QI : QuantumInfoInputs d q) (SF : SpectralFlowInputs)
    (_CDL : CitedCKGAndCDL d q r₀ J) (hScreen : HasExpScreening Fam) :
    ∀ (C_u c_u θ_u : ℝ), 0 < C_u → 0 < c_u → 0 < θ_u → θ_u ≤ 1 →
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
                  (hsNorm (transportedQ U Uinv x Y)) ^ 2 ≤ (R : ℝ) ^ (-p) := by
  intro C_u c_u θ_u hCu hcu hθu0 hθu1
  -- Pull universal constants from Lemma 2.1, `ckgB_dirichlet_pointwise`, `ckgJump` cut, and Lemma 2.2!
  obtain ⟨c_21, c0_21, L0_21, hc21, hc021, hL021, hLem21⟩ :=
    local_logarithm_test_core (d := d) (q := q) (r₀ := r₀) (J := J) QI
  obtain ⟨L1_pt, hL1_ge1, hpt_all⟩ :=
    ckgB_dirichlet_pointwise (d := d) (q := q) (r₀ := r₀) (J := J)
  obtain ⟨C_j, c_j, hCj, hcj, hjump_cut⟩ := opNorm_ckgJump_sub_ball_le LR
  -- Note: `J` might not satisfy `0 ≤ J` unless an `I` exists; if `J < 0`, `Fam.mem` is vacuous!
  by_cases hJ_nn : 0 ≤ J
  · obtain ⟨C_scr, c_scr, a_scr, hCscr, hcscr, hascr, hLem22⟩ :=
      lem_2_2_one_insertion_proved Fam LR SF hScreen r₀ J hJ_nn
    -- Single `C_star` chosen BEFORE `p`!
    let A_L : ℝ := max (3 ^ d / c0_21) (max L0_21 L1_pt)
    have hAL_ge1 : 1 ≤ A_L := le_trans hL021 (le_trans (le_max_left _ _) (le_max_right _ _))
    let C_star : ℝ := A_L ^ 6
    have hCstar_pos : 0 < C_star := by positivity
    refine ⟨C_star, hCstar_pos, ?_⟩
    intro p hp
    -- Choose polylog scales for `r_loc(R)` and `L_cut(R)`!
    let c₁ : ℝ := (4 * J * ((1 + (2 * r₀ + 1) ^ d : ℕ) : ℝ) + 1)⁻¹
    have hc₁_pos : 0 < c₁ := inv_pos.mpr (by positivity)
    let C_tail : ℝ := 4 * ckgLetterNorm * ckgFilterConst * Real.exp (c₁ ^ 2) * c₁⁻¹
    have hCtail_pos : 0 < C_tail := by have := ckgLetterNorm_pos; have := ckgFilterConst_pos; positivity
    -- Integer exponent `k_inv ≥ 1 / θ_u` so `((2 p / c_u) * log R + const)^{k_inv} ≥ ((...) / c_u)^{1/θ_u}`!
    let k_inv : ℕ := Nat.ceil (1 / θ_u) + 1
    have hk_inv_ge : 1 / θ_u ≤ (k_inv : ℝ) := by
      have := Nat.le_ceil (1 / θ_u); dsimp only [k_inv]; push_cast; linarith only [this]
    have hθ_kinv : (1 : ℝ) ≤ (k_inv : ℝ) * θ_u := by
      have := mul_le_mul_of_nonneg_right hk_inv_ge hθu0.le
      rwa [one_div_mul_cancel hθu0.ne'] at this
    -- Define `A_r := max 1 ((p + 2 + Real.log (16 * (C_u + 1))) / c_u) + 1`!
    let A_r : ℝ := max 1 ((p + 2 + Real.log (16 * (C_u + 1))) / c_u) + 1
    have hAr_ge2 : 2 ≤ A_r := by dsimp only [A_r]; linarith only [le_max_left (1 : ℝ) ((p + 2 + Real.log (16 * (C_u + 1))) / c_u)]
    -- For `R ≥ 3`, `r_loc := Nat.ceil ((A_r * log R) ^ k_inv)`.
    -- Then `|B_loc| ≤ (2 r_loc + 1)^d ≤ C_b * (log R)^{d * k_inv}`!
    let m_b : ℕ := d * k_inv
    let C_b : ℝ := (5 * A_r ^ k_inv) ^ d
    have hCb_pos : 0 < C_b := by positivity
    -- Set `L_cut(R) := C_L * (log R)^{m_b + 1}` with `C_L` large enough that `c₁ * L_cut` beats all `b` factors + `p log R`!
    let W_coef : ℝ := 2 * (q : ℝ) * Real.log 4 + Real.log (1 + C_tail) + 2
    have hW_pos : 0 < W_coef := by
      have h1 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have h2 : 0 ≤ Real.log (1 + C_tail) := Real.log_nonneg (by linarith only [hCtail_pos])
      dsimp only [W_coef]; positivity
    let C_L : ℝ := max 1 ((2 * C_b * W_coef + p + 10 + Real.log (16 * (1 + C_u) ^ 2 * (1 + C_tail) + 1)) / c₁)
    have hCL_ge1 : 1 ≤ C_L := le_max_left _ _
    obtain ⟨K_log1, hKlog1, hlog_b⟩ := log_pow_le_rpow_quarter (2 * m_b + 2)
    obtain ⟨K_log2, hKlog2, hlog_r⟩ := log_pow_le_rpow_quarter k_inv
    obtain ⟨K_log3, hKlog3, hlog_L⟩ := log_pow_le_rpow_quarter (m_b + 1)
    let c_dec : ℝ := min (min c_21 (c_scr / 2)) (min (c_j / 4) (1 / 4 : ℝ))
    have hcdec_pos : 0 < c_dec := by positivity
    let Pref : ℝ := 32 * (1 + C_u) ^ 2 * (1 + C_tail) * (1 + ckgLetterNorm) * (1 + C_j) * (1 + C_scr) *
      (1 + C_b) * (1 + C_L) * (3 : ℝ) ^ (d * (Nat.ceil a_scr + 1))
    have hPref_pos : 0 < Pref := by have := ckgLetterNorm_pos; positivity
    let E_coeff : ℝ := C_b * (2 * (q : ℝ) * Real.log 4 + 4 * C_L + 4 + Real.log (1 + C_tail)) + 2 * C_L + 10
    have hEcoeff_pos : 0 < E_coeff := by
      have h1 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have h2 : 0 ≤ Real.log (1 + C_tail) := Real.log_nonneg (by linarith only [hCtail_pos])
      dsimp only [E_coeff]; positivity
    let deg_poly : ℕ := d * (Nat.ceil a_scr + 1) + Nat.ceil p + 4
    -- Thresholds so `R^{1/4}` beats `E_coeff * K_log1 / (c_dec / 2)`, `R^{3/4}` beats `log Pref + deg_poly * log R`, etc.
    let B_r : ℝ := (16 * A_r ^ k_inv * K_log2 + 16) ^ 2
    let B_L : ℝ := (4 * C_L * K_log3 + 8) ^ 2
    let B_E : ℝ := (4 * E_coeff * K_log1 / c_dec + 4) ^ 2
    let B_P : ℝ := (4 * (Real.log (Pref + 2) + (deg_poly : ℝ) + p + 10) / c_dec + 16) ^ 2
    let R₀ : ℕ := max 100 (max (Nat.ceil B_r) (max (Nat.ceil B_L) (max (Nat.ceil B_E) (Nat.ceil B_P))))
    have hR0_ge100 : 100 ≤ R₀ := le_max_left _ _
    refine ⟨R₀, by omega, ?_⟩
    intro I Λ hFam y hy s hs D U Uinv hFirst R hR x hx Y hY hDir
    have hD_herm : D.IsHermitian := partialInsertionHam_isHermitian I Λ y s
    haveI : Nonempty (Config d q Λ) := ⟨fun _ => ⟨0, by positivity⟩⟩
    have hR_ge100 : 100 ≤ R := le_trans hR0_ge100 hR
    have hR_real : (100 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge100
    have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_real]
    have hlogR_ge1 : (1 : ℝ) ≤ Real.log (R : ℝ) := by
      have h1 : Real.exp 1 ≤ (R : ℝ) := by linarith only [Real.exp_one_lt_d9, hR_real]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (R : ℝ) := Real.log_le_log (Real.exp_pos 1) h1
    have hR_sqrt_ge : ∀ (X : ℝ), (X : ℝ) ≤ (R₀ : ℝ) → ∀ (a : ℝ), 0 ≤ a → a ^ 2 ≤ X → a ≤ Real.sqrt (R : ℝ) := by
      intro X hX a ha ha2
      have hR_geX : X ≤ (R : ℝ) := le_trans hX (by exact_mod_cast hR)
      exact Real.le_sqrt_of_sq_le (le_trans ha2 hR_geX)
    have hR_qtr_le_half : (R : ℝ) ^ (1 / 4 : ℝ) * (R : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (R : ℝ) := by
      rw [← Real.rpow_add hR_pos, Real.sqrt_eq_rpow]; congr 1; norm_num
    have hsqrt_le_R : Real.sqrt (R : ℝ) * Real.sqrt (R : ℝ) = (R : ℝ) := Real.mul_self_sqrt hR_pos.le
    have hR_rpow_qtr_pos : 0 < (R : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hR_pos _
    have hR_qtr_le_R : (R : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt (R : ℝ) := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_real]) (by norm_num)
    -- Step 1: Realize `D = inducedHam I' Λ` with `I' = scaleIncidentInteraction I y s hs`!
    let I' := scaleIncidentInteraction I y s hs
    have hD_eq : D = inducedHam I' Λ := (inducedHam_scaleIncidentInteraction I Λ y s hs).symm
    -- Step 2: Apply Lemma 2.1 (`hLem21`) to `(I', Λ, B, Bplus, L_21, Y)` where `B = ball Λ x R`, `L_21 = A_L * R^d`!
    let B : Finset (Site d) := ball Λ x R
    have hB_sub : B ⊆ Λ := Finset.filter_subset _ _
    have hB_card_ge1 : 1 ≤ B.card := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, by simp [l1Dist]⟩⟩
    have hB_card_le : (B.card : ℝ) ≤ (3 : ℝ) ^ d * (R : ℝ) ^ d := by
      have hc := proof_core_lattice_and_coloring.2.2.1 d Λ x R
      have hlin : (2 * (R : ℝ) + 1) ≤ 3 * (R : ℝ) := by linarith only [hR_real]
      calc (B.card : ℝ) ≤ ((2 * R + 1 : ℕ) : ℝ) ^ d := by exact_mod_cast hc
        _ = (2 * (R : ℝ) + 1) ^ d := by push_cast; rfl
        _ ≤ (3 * (R : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) hlin d
        _ = (3 : ℝ) ^ d * (R : ℝ) ^ d := mul_pow _ _ _
    let L_21 : ℝ := A_L * (R : ℝ) ^ d
    have hRd_geR : (R : ℝ) ≤ (R : ℝ) ^ d := by
      calc (R : ℝ) = (R : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (R : ℝ) ^ d := pow_le_pow_right₀ (by linarith only [hR_real]) Fam.hd
    have hL21_ge_L0 : L0_21 ≤ L_21 := by
      have h1 : L0_21 ≤ A_L := le_trans (le_max_left _ _) (le_max_right _ _)
      have h2 : (1 : ℝ) ≤ (R : ℝ) ^ d := one_le_pow₀ (by linarith only [hR_real])
      nlinarith only [h1, h2, hL021]
    have hL21_ge_L1 : L1_pt ≤ L_21 := by
      have h1 : L1_pt ≤ A_L := le_trans (le_max_right _ _) (le_max_right _ _)
      have h2 : (1 : ℝ) ≤ (R : ℝ) ^ d := one_le_pow₀ (by linarith only [hR_real])
      nlinarith only [h1, h2, hL1_ge1]
    have hB_le_c0L : (B.card : ℝ) ≤ c0_21 * L_21 := by
      have h1 : (3 : ℝ) ^ d / c0_21 ≤ A_L := le_max_left _ _
      have h2 : (3 : ℝ) ^ d ≤ c0_21 * A_L := (div_le_iff₀ hc021).mp h1 |> fun h => by linarith only [h]
      have h3 : (3 : ℝ) ^ d * (R : ℝ) ^ d ≤ c0_21 * (A_L * (R : ℝ) ^ d) := by
        have := mul_le_mul_of_nonneg_right h2 (pow_nonneg hR_pos.le d); linarith only [this]
      exact hB_card_le.trans h3
    have hL21_pow6 : L_21 ^ 6 = C_star * (R : ℝ) ^ (6 * d) := by
      dsimp only [L_21, C_star]; rw [mul_pow, ← pow_mul, mul_comm d 6]
    have hDir_I' : ckgDirichletOn hB_sub (inducedHam I' Λ) Y ≤ Real.exp (-(L_21 ^ 6)) := by
      rw [← hD_eq, hL21_pow6, ← neg_mul]; exact hDir
    let Bplus := interactionClosure Λ B r₀
    have hBp_adm : IsAdmissibleBPlus I' Λ B Bplus := by
      refine ⟨fun z hz => Finset.mem_filter.mpr ⟨hB_sub hz, ⟨z, hz, by simp [l1Dist]⟩⟩,
        Finset.filter_subset _ _, Finset.Subset.refl _, fun Z hZΛ hnd hne w hw => ?_⟩
      obtain ⟨u, huZ, huB⟩ := Finset.not_disjoint_iff.mp hnd
      have hdiam : diam Z ≤ r₀ := by
        by_contra hgt; push Not at hgt; exact hne (I'.term_range Z hgt)
      have hdist : l1Dist u w ≤ diam Z := by
        unfold diam
        have hmem : (u, w) ∈ Z ×ˢ Z := Finset.mem_product.mpr ⟨huZ, hw⟩
        exact Finset.le_sup (f := fun p : Site d × Site d => l1Dist p.1 p.2) hmem
      exact Finset.mem_filter.mpr ⟨hZΛ hw, ⟨u, huB, le_trans hdist hdiam⟩⟩
    obtain ⟨_, K, hK_H, h21_raw⟩ := hLem21 I' Λ B Bplus hB_sub hBp_adm L_21 Y
      hL21_ge_L0 hB_card_ge1 hB_le_c0L hY hDir_I'
    let B₂ : Finset (Site d) := ball Λ x (R / 2)
    have hB₂_sub : B₂ ⊆ Λ := Finset.filter_subset _ _
    have hscr_bd : trNorm (partialTrace (X := B₂)
        (gibbsState (inducedHam I' Λ - embedOp Finset.sdiff_subset K) - gibbsState (inducedHam I' Λ))) ≤
        C_scr * ((3 : ℝ) ^ d * (R : ℝ) ^ d) ^ a_scr * Real.exp (-c_scr * ((R : ℝ) / 2)) := by
      by_cases hE_ne : (Λ \ B).Nonempty
      · obtain ⟨V_pert, hVH, hVnorm, hs1, hD_pert⟩ := partialInsertionHam_eq_ball_pert I Λ hy hs
        have hB₂_ne : B₂.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, by simp [l1Dist]⟩⟩
        have hdisj : Disjoint B₂ (Λ \ B) := Finset.disjoint_left.mpr fun w hw1 hw2 => by
          have hwB : w ∈ B := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw1).1,
            le_trans (Finset.mem_filter.mp hw1).2 (Nat.div_le_self R 2)⟩
          exact (Finset.mem_sdiff.mp hw2).2 hwB
        have hK_neg_H : (-K).IsHermitian := hK_H.neg
        have hscr0 := hLem22 I Λ hFam y hy V_pert (s - 1) hVH hVnorm hs1 B₂ (Λ \ B) hB₂_sub
          Finset.sdiff_subset hB₂_ne hE_ne hdisj (-K) hK_neg_H
        have hD_eq_pert : inducedHam I' Λ = inducedHam I Λ + (((s - 1 : ℝ) : ℂ)) • embedOp (Finset.filter_subset _ _) V_pert := by
          rw [← hD_eq]; exact hD_pert
        have heq_sub : inducedHam I' Λ - embedOp Finset.sdiff_subset K =
            inducedHam I Λ + (((s - 1 : ℝ) : ℂ)) • embedOp (Finset.filter_subset _ _) V_pert +
              embedOp Finset.sdiff_subset (-K) := by
          rw [hD_eq_pert, show embedOp Finset.sdiff_subset (-K) = -embedOp Finset.sdiff_subset K by
            simpa using embedOp_smul Finset.sdiff_subset (-1 : ℂ) K]; abel
        rw [heq_sub, hD_eq_pert]
        refine hscr0.trans ?_
        have hdist_ge : (R : ℝ) / 2 ≤ (setDist B₂ (Λ \ B) : ℝ) := by
          obtain ⟨w₁, hw₁, w₂, hw₂, hdist⟩ := (proof_core_lattice_and_coloring.2.1 d B₂ (Λ \ B) hB₂_ne hE_ne).2
          have h1 : l1Dist x w₁ ≤ R / 2 := (Finset.mem_filter.mp hw₁).2
          have h2 : R < l1Dist x w₂ := by
            by_contra hle; push Not at hle
            exact (Finset.mem_sdiff.mp hw₂).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hw₂).1, hle⟩)
          have htri := (proof_core_lattice_and_coloring.1 d x w₁ w₂).2.2.1
          have hnat : R ≤ 2 * setDist B₂ (Λ \ B) := by omega
          have hcast : (R : ℝ) ≤ 2 * (setDist B₂ (Λ \ B) : ℝ) := by exact_mod_cast hnat
          linarith only [hcast]
        have hB₂_card : (B₂.card : ℝ) ≤ (3 : ℝ) ^ d * (R : ℝ) ^ d := by
          have hle : B₂.card ≤ B.card := Finset.card_le_card fun w hw =>
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, le_trans (Finset.mem_filter.mp hw).2 (Nat.div_le_self R 2)⟩
          exact le_trans (by exact_mod_cast hle) hB_card_le
        exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hB₂_card hascr) hCscr.le)
          (Real.exp_le_exp.mpr (by nlinarith only [hcscr, hdist_ge])) (Real.exp_pos _).le (by positivity)
      · rw [Finset.not_nonempty_iff_eq_empty] at hE_ne
        let c₀ : Config d q (Λ \ B) := fun z => False.elim (by rw [hE_ne] at z; exact Finset.notMem_empty z.1 z.2)
        have huniq : ∀ a : Config d q (Λ \ B), a = c₀ := fun a => by
          funext z; exact False.elim (by rw [hE_ne] at z; exact Finset.notMem_empty z.1 z.2)
        have hK_real : (K c₀ c₀).im = 0 := by
          have hst : star (K c₀ c₀) = K c₀ c₀ := congr_fun (congr_fun hK_H.eq c₀) c₀
          have him := congr_arg Complex.im hst; simp at him; linarith
        have hK_sc : embedOp (Finset.sdiff_subset (s := Λ) (t := B)) K =
            ((K c₀ c₀).re : ℂ) • (1 : Op d q Λ) := by
          ext a b
          simp only [embedOp, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          have hiff : (∀ i : Λ, i.1 ∉ Λ \ B → a i = b i) ↔ a = b := by
            constructor
            · intro h; funext i; exact h i (by rw [hE_ne]; exact Finset.notMem_empty _)
            · rintro rfl _ _; rfl
          by_cases hab : a = b
          · subst hab
            rw [ite_eq_left_iff.mpr (fun hn => absurd (hiff.mpr rfl) hn),
              ite_eq_left_iff.mpr (fun hn => absurd rfl hn), mul_one]
            rw [huniq (fun x => a ⟨x.1, Finset.sdiff_subset x.2⟩)]
            exact Complex.ext rfl (by simp [hK_real])
          · rw [ite_eq_right_iff.mpr (fun hn => absurd (hiff.mp hn) hab),
              ite_eq_right_iff.mpr (fun hn => absurd hn hab), mul_zero]
        rw [hK_sc, gibbsState_sub_scalar (inducedHam_isHermitian I' Λ), sub_self]
        have hpt0 : partialTrace (X := B₂) (0 : Op d q Λ) = 0 := by ext a b; simp [partialTrace]
        rw [hpt0, show trNorm (0 : Op d q B₂) = 0 by
          have := trNorm_smul (0 : ℂ) (0 : Op d q B₂); simpa using this]
        positivity
    let r_loc : ℕ := Nat.ceil ((A_r * Real.log (R : ℝ)) ^ k_inv)
    have hr_loc_ge : (A_r * Real.log (R : ℝ)) ^ k_inv ≤ (r_loc : ℝ) := Nat.le_ceil _
    have hr_loc_le : (r_loc : ℝ) ≤ 2 * A_r ^ k_inv * (Real.log (R : ℝ)) ^ k_inv := by
      have h1 : (r_loc : ℝ) < (A_r * Real.log (R : ℝ)) ^ k_inv + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (1 : ℝ) ≤ (A_r * Real.log (R : ℝ)) ^ k_inv := one_le_pow₀ (by nlinarith only [hAr_ge2, hlogR_ge1])
      rw [mul_pow] at h1 h2; linarith only [h1, h2]
    have hr_loc_le_qtr : r_loc ≤ R / 4 := by
      have hB : B_r ≤ (R₀ : ℝ) := le_trans (Nat.le_ceil B_r)
        (by exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _))
      have hle_sqrt : 16 * A_r ^ k_inv * K_log2 + 16 ≤ Real.sqrt (R : ℝ) :=
        hR_sqrt_ge B_r hB _ (by positivity) le_rfl
      have h1 : (r_loc : ℝ) ≤ 2 * A_r ^ k_inv * (K_log2 * (R : ℝ) ^ (1 / 4 : ℝ)) :=
        hr_loc_le.trans (mul_le_mul_of_nonneg_left (hlog_r (R : ℝ) (by linarith only [hR_real])) (by positivity))
      have h2 : 8 * (r_loc : ℝ) + 4 ≤ (R : ℝ) := by
        have h3 : 16 * A_r ^ k_inv * K_log2 * (R : ℝ) ^ (1 / 4 : ℝ) + 4 ≤ Real.sqrt (R : ℝ) * Real.sqrt (R : ℝ) := by
          have ha : 16 * A_r ^ k_inv * K_log2 * (R : ℝ) ^ (1 / 4 : ℝ) ≤
              (Real.sqrt (R : ℝ) - 16) * Real.sqrt (R : ℝ) := by
            have h1' : 16 * A_r ^ k_inv * K_log2 ≤ Real.sqrt (R : ℝ) - 16 := by linarith only [hle_sqrt]
            have hnn1 : 0 ≤ Real.sqrt (R : ℝ) - 16 := by
              have : 0 ≤ 16 * A_r ^ k_inv * K_log2 := by positivity
              linarith only [h1', this]
            exact mul_le_mul h1' hR_qtr_le_R hR_rpow_qtr_pos.le hnn1
          have hb : (1 : ℝ) ≤ Real.sqrt (R : ℝ) := by
            have : 0 ≤ 16 * A_r ^ k_inv * K_log2 := by positivity
            linarith only [hle_sqrt, this]
          nlinarith only [ha, hb]
        rw [hsqrt_le_R] at h3; linarith only [h1, h3]
      have hnat : 8 * r_loc + 4 ≤ R := by exact_mod_cast h2
      omega
    let B_loc : Finset (Site d) := ball Λ x r_loc
    have hBloc : B_loc ⊆ Λ := Finset.filter_subset _ _
    let b : ℕ := B_loc.card
    have hb_le : (b : ℝ) ≤ C_b * (Real.log (R : ℝ)) ^ m_b := by
      have hc := proof_core_lattice_and_coloring.2.2.1 d Λ x r_loc
      have h1 : (2 * (r_loc : ℝ) + 1) ≤ 5 * A_r ^ k_inv * (Real.log (R : ℝ)) ^ k_inv := by
        have hpow1 : (1 : ℝ) ≤ A_r ^ k_inv * (Real.log (R : ℝ)) ^ k_inv :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hAr_ge2])) (one_le_pow₀ hlogR_ge1)
        linarith only [hr_loc_le, hpow1]
      calc (b : ℝ) ≤ ((2 * r_loc + 1 : ℕ) : ℝ) ^ d := by exact_mod_cast hc
        _ = (2 * (r_loc : ℝ) + 1) ^ d := by push_cast; rfl
        _ ≤ (5 * A_r ^ k_inv * (Real.log (R : ℝ)) ^ k_inv) ^ d := pow_le_pow_left₀ (by positivity) h1 d
        _ = C_b * (Real.log (R : ℝ)) ^ m_b := by rw [mul_pow, ← pow_mul, mul_comm k_inv d]
    let L_cut : ℝ := C_L * (Real.log (R : ℝ)) ^ (m_b + 1)
    have hLcut_ge1 : 1 ≤ L_cut := by
      have h1 : (1 : ℝ) ≤ (Real.log (R : ℝ)) ^ (m_b + 1) := one_le_pow₀ hlogR_ge1
      nlinarith only [hCL_ge1, h1]
    have hLcut_le_L21 : L_cut + 2 ≤ L_21 := by
      have hB : B_L ≤ (R₀ : ℝ) := le_trans (Nat.le_ceil B_L)
        (by exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      have hle_sqrt : 4 * C_L * K_log3 + 8 ≤ Real.sqrt (R : ℝ) :=
        hR_sqrt_ge B_L hB _ (by positivity) le_rfl
      have h1 : L_cut ≤ C_L * (K_log3 * (R : ℝ) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hlog_L (R : ℝ) (by linarith only [hR_real])) (by positivity)
      have h2 : L_cut + 2 ≤ (R : ℝ) := by
        have h3 : C_L * K_log3 * (R : ℝ) ^ (1 / 4 : ℝ) + 2 ≤ Real.sqrt (R : ℝ) * Real.sqrt (R : ℝ) := by
          have ha : C_L * K_log3 * (R : ℝ) ^ (1 / 4 : ℝ) ≤ (Real.sqrt (R : ℝ) - 8) * Real.sqrt (R : ℝ) := by
            have h1' : C_L * K_log3 ≤ Real.sqrt (R : ℝ) - 8 := by
              have : 0 ≤ C_L * K_log3 := by positivity
              linarith only [hle_sqrt, this]
            have hnn1 : 0 ≤ Real.sqrt (R : ℝ) - 8 := by
              have : 0 ≤ C_L * K_log3 := by positivity
              linarith only [h1', this]
            exact mul_le_mul h1' hR_qtr_le_R hR_rpow_qtr_pos.le hnn1
          have hb : (1 : ℝ) ≤ Real.sqrt (R : ℝ) := by
            have : 0 ≤ C_L * K_log3 := by positivity
            linarith only [hle_sqrt, this]
          nlinarith only [ha, hb]
        rw [hsqrt_le_R] at h3; linarith only [h1, h3]
      calc L_cut + 2 ≤ (R : ℝ) := h2
        _ ≤ (R : ℝ) ^ d := hRd_geR
        _ ≤ A_L * (R : ℝ) ^ d := le_mul_of_one_le_left (pow_nonneg hR_pos.le d) hAL_ge1
    -- Localize `transportedQ U Uinv x` to `Q_loc` supported on `B_loc = ball Λ x r_loc`!
    have hbell_supp := bellProj_supportedIn_41 (q := q) hx
    have hbell_norm := superOpHSNorm_bellProj_le_one_41 (d := d) (q := q) (Λ := Λ) x
    obtain ⟨Ψ, hΨ_supp, hΨ_err⟩ := (hFirst.2.2.2.2.2.2.2 {x} (Finset.singleton_subset_iff.mpr hx)
      (bellProj x) hbell_supp r_loc).1
    have hnbhd_eq : nbhd Λ {x} r_loc = B_loc := by
      ext z; simp only [nbhd, B_loc, ball, Finset.mem_filter, Finset.mem_singleton, exists_eq_left]
    have hΨ_supp' : SuperOpSupportedIn B_loc hBloc Ψ := by
      obtain ⟨Ψ₀, hΨ₀⟩ := hΨ_supp
      have hgen : ∀ {S₁ S₂ : Finset (Site d)} (h₁ : S₁ ⊆ Λ) (h₂ : S₂ ⊆ Λ), S₁ = S₂ →
          SuperOpSupportedIn S₁ h₁ Ψ → SuperOpSupportedIn S₂ h₂ Ψ := by rintro S₁ S₂ h₁ h₂ rfl h; exact h
      exact hgen (Finset.filter_subset _ _) hBloc hnbhd_eq ⟨Ψ₀, hΨ₀⟩
    let Q_loc : SuperOp d q Λ := LinearMap.id - Ψ
    have hQloc_supp : SuperOpSupportedIn B_loc hBloc Q_loc := by
      have hid_supp : SuperOpSupportedIn B_loc hBloc (LinearMap.id : SuperOp d q Λ) :=
        ⟨LinearMap.id, fun A E => rfl⟩
      have heq : Q_loc = LinearMap.id + (-1 : ℂ) • Ψ := by
        dsimp only [Q_loc]; ext M; simp [sub_eq_add_neg]
      rw [heq]
      exact superOpSupportedIn_add hid_supp (superOpSupportedIn_smul (-1 : ℂ) hΨ_supp')
    have hQ_tail : superOpHSNorm (transportedQ U Uinv x - Q_loc) ≤ C_u * Real.exp (-c_u * (r_loc : ℝ) ^ θ_u) := by
      have heq : transportedQ U Uinv x - Q_loc = -(transportedP U Uinv x - Ψ) := by
        dsimp only [Q_loc, transportedQ, transportedP]; abel
      rw [heq, superOpHSNorm_neg]
      have h1 : C_u * (({x} : Finset (Site d)).card : ℝ) * superOpHSNorm (bellProj (d := d) (q := q) (Λ := Λ) x) *
            Real.exp (-c_u * (r_loc : ℝ) ^ θ_u) ≤ C_u * Real.exp (-c_u * (r_loc : ℝ) ^ θ_u) := by
        simp only [Finset.card_singleton, Nat.cast_one, mul_one]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hCu.le hbell_norm) (Real.exp_pos _).le
      exact hΨ_err.trans h1
    have hQ_tail_Rp : C_u * Real.exp (-c_u * (r_loc : ℝ) ^ θ_u) ≤ (1 / 8 : ℝ) * (R : ℝ) ^ (-p / 2) := by
      have hr_pow : A_r * Real.log (R : ℝ) ≤ (r_loc : ℝ) ^ θ_u := by
        have h1 : (A_r * Real.log (R : ℝ)) ^ ((k_inv : ℝ) * θ_u) ≤ (r_loc : ℝ) ^ θ_u := by
          rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
          exact Real.rpow_le_rpow (by positivity) hr_loc_ge hθu0.le
        have h2 : A_r * Real.log (R : ℝ) ≤ (A_r * Real.log (R : ℝ)) ^ ((k_inv : ℝ) * θ_u) := by
          conv_lhs => rw [← Real.rpow_one (A_r * Real.log (R : ℝ))]
          exact Real.rpow_le_rpow_of_exponent_le (by nlinarith only [hAr_ge2, hlogR_ge1]) hθ_kinv
        exact h2.trans h1
      have hcu_r : p * Real.log (R : ℝ) + Real.log (16 * (C_u + 1)) ≤ c_u * (r_loc : ℝ) ^ θ_u := by
        have hAr1 : (p + 2 + Real.log (16 * (C_u + 1))) / c_u ≤ A_r := by
          dsimp only [A_r]; linarith only [le_max_right (1 : ℝ) ((p + 2 + Real.log (16 * (C_u + 1))) / c_u)]
        have h1 : p + 2 + Real.log (16 * (C_u + 1)) ≤ c_u * A_r := by
          have := (div_le_iff₀ hcu).mp hAr1; linarith only [this]
        have h2 : (p + 2 + Real.log (16 * (C_u + 1))) * Real.log (R : ℝ) ≤ c_u * (r_loc : ℝ) ^ θ_u := by
          calc (p + 2 + Real.log (16 * (C_u + 1))) * Real.log (R : ℝ)
              ≤ (c_u * A_r) * Real.log (R : ℝ) := mul_le_mul_of_nonneg_right h1 (by linarith only [hlogR_ge1])
            _ = c_u * (A_r * Real.log (R : ℝ)) := by ring
            _ ≤ c_u * (r_loc : ℝ) ^ θ_u := mul_le_mul_of_nonneg_left hr_pow hcu.le
        have hlog16_nn : 0 ≤ Real.log (16 * (C_u + 1)) := Real.log_nonneg (by linarith only [hCu])
        nlinarith only [h2, hlogR_ge1, hlog16_nn]
      have hR_negp : (R : ℝ) ^ (-p / 2) = Real.exp ((-p / 2) * Real.log (R : ℝ)) := by
        rw [Real.rpow_def_of_pos hR_pos, mul_comm]
      rw [hR_negp]
      have hexp_le : Real.exp (-c_u * (r_loc : ℝ) ^ θ_u) ≤ (16 * (C_u + 1))⁻¹ * Real.exp (-p * Real.log (R : ℝ)) := by
        rw [← Real.exp_log (by linarith only [hCu] : (0 : ℝ) < 16 * (C_u + 1)), ← Real.exp_neg, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [hcu_r])
      have hexp_half : Real.exp (-p * Real.log (R : ℝ)) ≤ Real.exp ((-p / 2) * Real.log (R : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith only [hp, hlogR_ge1])
      have hratio : C_u * (16 * (C_u + 1))⁻¹ ≤ 1 / 8 := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hCu]
      calc C_u * Real.exp (-c_u * (r_loc : ℝ) ^ θ_u)
          ≤ C_u * ((16 * (C_u + 1))⁻¹ * Real.exp (-p * Real.log (R : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_le hCu.le
        _ = (C_u * (16 * (C_u + 1))⁻¹) * Real.exp (-p * Real.log (R : ℝ)) := by ring
        _ ≤ (1 / 8 : ℝ) * Real.exp ((-p / 2) * Real.log (R : ℝ)) :=
            mul_le_mul hratio hexp_half (Real.exp_pos _).le (by norm_num)
    -- Step 5: Bound `|‖Q_loc Y‖₂² - ‖Q_loc Ω‖₂²|` via Pauli-pair quadratic trace expansion!
    have hQloc_norm : superOpHSNorm Q_loc ≤ 1 + C_u := by
      have hQ_norm := superOpHSNorm_transportedQ_le_one_41 hFirst.1 hFirst.2.1 hFirst.2.2.1 x
      have hsub : Q_loc = transportedQ U Uinv x - (transportedQ U Uinv x - Q_loc) := by abel
      rw [hsub]
      have hexp1 : Real.exp (-c_u * (r_loc : ℝ) ^ θ_u) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith only [hcu, Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) r_loc) θ_u])
      exact (superOpHSNorm_sub_le _ _).trans
        (add_le_add hQ_norm (hQ_tail.trans (mul_le_of_le_one_right hCu.le hexp1)))
    obtain ⟨cQ, hcQ_le, hQ_exp⟩ := hsNorm_sq_superOpSupportedIn_pauli hBloc hQloc_supp
    let Ω := gibbsPurif D
    have hΩ_eq : Ω = gibbsPurif (inducedHam I' Λ) := by dsimp only [Ω]; rw [hD_eq]
    have hQΩ_zero : transportedQ U Uinv x Ω = 0 := by
      have hUinvΩ : Uinv Ω = bellState Λ := by
        dsimp only [Ω]
        rw [← hFirst.2.2.2.2.2.2.1]
        exact LinearMap.congr_fun hFirst.2.2.2.1 (bellState Λ)
      simp only [transportedQ, transportedP, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
        hUinvΩ, bellProj_bellState hx, hFirst.2.2.2.2.2.2.1]
      exact sub_self _
    have hQloc_Ω : hsNorm (Q_loc Ω) ≤ (1 / 8 : ℝ) * (R : ℝ) ^ (-p / 2) := by
      have h1 : Q_loc Ω = -(transportedQ U Uinv x - Q_loc) Ω := by
        simp [hQΩ_zero]
      rw [h1, hsNorm_neg]
      calc hsNorm ((transportedQ U Uinv x - Q_loc) Ω)
          ≤ superOpHSNorm (transportedQ U Uinv x - Q_loc) * hsNorm Ω := hsNorm_apply_le _ _
        _ ≤ (1 / 8 : ℝ) * (R : ℝ) ^ (-p / 2) * 1 := by
            rw [hsNorm_gibbsPurif_eq_one hD_herm]
            exact mul_le_mul_of_nonneg_right (hQ_tail.trans hQ_tail_Rp) zero_le_one
        _ = (1 / 8 : ℝ) * (R : ℝ) ^ (-p / 2) := mul_one _
    -- Bound each Pauli-pair difference via `pauli_pair_trace_diff_le`!
    have hpt_on_Bloc : ∀ (z : Site d) (hz : z ∈ B_loc) (u : Fin (4 ^ q)), u ≠ 0 → ∀ t : ℝ, |t| ≤ L_cut + 2 →
        hsNorm (ckgB (inducedHam I' Λ) (hBloc hz) u 0 t Y) ≤ Real.exp (-(1 / 2 : ℝ) * L_21 ^ 4) := by
      intro z hz u hu t ht
      have hzB : z ∈ B := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
        le_trans (Finset.mem_filter.mp hz).2 (le_trans hr_loc_le_qtr (Nat.div_le_self R 4))⟩
      exact hpt_all I' Λ B hB_sub L_21 Y hL21_ge_L1 hY hDir_I' z hzB u hu 0 t
        (by simp; positivity) (by linarith only [ht, hLcut_le_L21])
    let ε_21 : ℝ := Real.exp (-c_21 * L_21)
    let ε_scr : ℝ := C_scr * ((3 : ℝ) ^ d * (R : ℝ) ^ d) ^ a_scr * Real.exp (-c_scr * ((R : ℝ) / 2))
    let ε_pt : ℝ := Real.exp (-(1 / 2 : ℝ) * L_21 ^ 4)
    let M_w : ℝ := Real.exp (2 * L_cut + 1)
    let pair_err : ℝ :=
      2 * (b : ℝ) * (1 + C_tail) ^ b * (C_tail * Real.exp (-c₁ * L_cut)) +
      (b : ℝ) * (M_w + C_tail) ^ b * (2 * L_cut * ckgLetterNorm * Real.exp (L_cut / 2 + 1) * ε_pt) +
      M_w ^ b * (ε_21 + ε_scr) +
      2 * (b : ℝ) * M_w ^ b *
        (4 * L_cut * ckgLetterNorm * Real.exp (L_cut / 2 + 1) * C_j * Real.exp (-c_j * ((R / 4 : ℕ) : ℝ)))
    have hpair_all : ∀ u v : B_loc → Fin (4 ^ q),
        ‖(Yᴴ * pauliWordOp hBloc u * Y * pauliWordOp hBloc v).trace -
          (Ωᴴ * pauliWordOp hBloc u * Ω * pauliWordOp hBloc v).trace‖ ≤ pair_err := by
      intro u v
      rw [hΩ_eq]
      exact pauli_pair_trace_diff_le I' Λ x hx R r_loc (by omega) hr_loc_le_qtr Y hY L_cut hLcut_ge1
        hK_H (Real.exp_pos _).le (by positivity) (Real.exp_pos _).le hCj hcj h21_raw hscr_bd
        (fun Λ' z hz' u' t => hjump_cut I' Λ' z hz' (R / 4) u' t) hpt_on_Bloc u v
    have hdiff_Q : |(hsNorm (Q_loc Y)) ^ 2 - (hsNorm (Q_loc Ω)) ^ 2| ≤
        (1 + C_u) ^ 2 * ((4 : ℝ) ^ (2 * q * b)) * pair_err := by
      rw [hQ_exp Y, hQ_exp Ω, ← Complex.sub_re]
      refine le_trans (Complex.abs_re_le_norm _) ?_
      rw [← Finset.sum_sub_distrib]
      have hcard_uv : (Fintype.card (B_loc → Fin (4 ^ q)) : ℝ) * (Fintype.card (B_loc → Fin (4 ^ q)) : ℝ) =
          (4 : ℝ) ^ (2 * q * b) := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
        push_cast
        rw [← pow_mul, ← pow_add]; congr 1; ring
      calc ‖∑ u : B_loc → Fin (4 ^ q),
            ((∑ v, cQ u v * (Yᴴ * pauliWordOp hBloc u * Y * pauliWordOp hBloc v).trace) -
             (∑ v, cQ u v * (Ωᴴ * pauliWordOp hBloc u * Ω * pauliWordOp hBloc v).trace))‖
          ≤ ∑ u : B_loc → Fin (4 ^ q), ∑ v : B_loc → Fin (4 ^ q),
              ‖cQ u v‖ * ‖(Yᴴ * pauliWordOp hBloc u * Y * pauliWordOp hBloc v).trace -
                (Ωᴴ * pauliWordOp hBloc u * Ω * pauliWordOp hBloc v).trace‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
            rw [← Finset.sum_sub_distrib]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
            rw [← mul_sub, norm_mul]
        _ ≤ ∑ u : B_loc → Fin (4 ^ q), ∑ v : B_loc → Fin (4 ^ q), (1 + C_u) ^ 2 * pair_err := by
            refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
            have hc1 : ‖cQ u v‖ ≤ (1 + C_u) ^ 2 :=
              (hcQ_le u v).trans (pow_le_pow_left₀ (superOpHSNorm_nonneg _) hQloc_norm 2)
            exact mul_le_mul hc1 (hpair_all u v) (norm_nonneg _) (by positivity)
        _ = (1 + C_u) ^ 2 * ((4 : ℝ) ^ (2 * q * b)) * pair_err := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            rw [← mul_assoc, hcard_uv]; ring
    -- Step 6: Show `(1 + C_u)^2 * 4^(2 q b) * pair_err ≤ (1 / 4) * R^(-p)` via `lem_4_1_pair_err_le_qtr`!
    have hE_le_qtr : E_coeff * (Real.log (R : ℝ)) ^ (2 * m_b + 2) ≤ (c_dec / 4) * (R : ℝ) := by
      have hB : B_E ≤ (R₀ : ℝ) := le_trans (Nat.le_ceil B_E)
        (by exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
      have hle_sqrt : 4 * E_coeff * K_log1 / c_dec + 4 ≤ Real.sqrt (R : ℝ) :=
        hR_sqrt_ge B_E hB _ (by positivity) le_rfl
      have h1 : E_coeff * K_log1 ≤ (c_dec / 4) * Real.sqrt (R : ℝ) := by
        have h2 : 4 * E_coeff * K_log1 / c_dec ≤ Real.sqrt (R : ℝ) := by linarith only [hle_sqrt]
        have h3 := (div_le_iff₀ hcdec_pos).mp h2
        linarith only [h3]
      calc E_coeff * (Real.log (R : ℝ)) ^ (2 * m_b + 2)
          ≤ E_coeff * (K_log1 * (R : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hlog_b (R : ℝ) (by linarith only [hR_real])) hEcoeff_pos.le
        _ = (E_coeff * K_log1) * (R : ℝ) ^ (1 / 4 : ℝ) := by ring
        _ ≤ ((c_dec / 4) * Real.sqrt (R : ℝ)) * Real.sqrt (R : ℝ) :=
            mul_le_mul h1 hR_qtr_le_R hR_rpow_qtr_pos.le (by positivity)
        _ = (c_dec / 4) * (Real.sqrt (R : ℝ) * Real.sqrt (R : ℝ)) := by ring
        _ = (c_dec / 4) * (R : ℝ) := by rw [hsqrt_le_R]
    have hP_le_qtr : Real.log (Pref + 2) + ((deg_poly : ℝ) + p + 10) * Real.log (R : ℝ) ≤ (c_dec / 4) * (R : ℝ) := by
      have hB : B_P ≤ (R₀ : ℝ) := le_trans (Nat.le_ceil B_P)
        (by exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
      have hlogPref_nn : 0 ≤ Real.log (Pref + 2) := Real.log_nonneg (by linarith only [hPref_pos])
      have hle_sqrt : 4 * (Real.log (Pref + 2) + (deg_poly : ℝ) + p + 10) / c_dec + 16 ≤ Real.sqrt (R : ℝ) :=
        hR_sqrt_ge B_P hB _ (by positivity) le_rfl
      have hlog_le_sqrt : Real.log (R : ℝ) ≤ Real.sqrt (R : ℝ) := by
        have h3 : Real.log ((R : ℝ) ^ (1 / 4 : ℝ)) ≤ (R : ℝ) ^ (1 / 4 : ℝ) := by
          linarith only [Real.log_le_sub_one_of_pos hR_rpow_qtr_pos]
        rw [Real.log_rpow hR_pos] at h3
        have h4 : 4 * (R : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt (R : ℝ) := by
          have h5 : (4 : ℝ) ≤ (R : ℝ) ^ (1 / 4 : ℝ) := by
            have hq_nn : 0 ≤ 4 * (Real.log (Pref + 2) + (deg_poly : ℝ) + p + 10) / c_dec := by positivity
            have h16 : (16 : ℝ) ≤ Real.sqrt (R : ℝ) := by linarith only [hle_sqrt, hq_nn]
            nlinarith only [h16, hR_qtr_le_half, hR_rpow_qtr_pos]
          nlinarith only [h5, hR_qtr_le_half]
        linarith only [h3, h4]
      have h1 : Real.log (Pref + 2) + (deg_poly : ℝ) + p + 10 ≤ (c_dec / 4) * Real.sqrt (R : ℝ) := by
        have h2 := (div_le_iff₀ hcdec_pos).mp (by linarith only [hle_sqrt] : 4 * (Real.log (Pref + 2) + (deg_poly : ℝ) + p + 10) / c_dec ≤ Real.sqrt (R : ℝ))
        linarith only [h2]
      calc Real.log (Pref + 2) + ((deg_poly : ℝ) + p + 10) * Real.log (R : ℝ)
          ≤ (Real.log (Pref + 2) + (deg_poly : ℝ) + p + 10) * Real.log (R : ℝ) := by nlinarith only [hlogR_ge1, hlogPref_nn]
        _ ≤ ((c_dec / 4) * Real.sqrt (R : ℝ)) * Real.sqrt (R : ℝ) :=
            mul_le_mul h1 hlog_le_sqrt (by linarith only [hlogR_ge1]) (by positivity)
        _ = (c_dec / 4) * (R : ℝ) := by rw [mul_assoc, hsqrt_le_R]
    have hdiff_le_qtr : |(hsNorm (Q_loc Y)) ^ 2 - (hsNorm (Q_loc Ω)) ^ 2| ≤ (1 / 4 : ℝ) * (R : ℝ) ^ (-p) := by
      have hR_le_L21 : (R : ℝ) ≤ L_21 :=
        hRd_geR.trans (le_mul_of_one_le_left (pow_nonneg hR_pos.le d) hAL_ge1)
      have hstep6 := lem_4_1_pair_err_le_qtr (d := d) (q := q) (m_b := m_b) (deg_poly := deg_poly)
        (R := R) (b := b) (c_j := c_j)
        hCu hc₁_pos hCtail_pos hCb_pos hCL_ge1 hCj hCscr hcdec_pos hW_pos hPref_pos hp
        (by omega) hlogR_ge1 hLcut_ge1 rfl hb_le hR_le_L21 hE_le_qtr hP_le_qtr
        rfl (le_max_right _ _) rfl rfl
        (le_trans (min_le_left _ _) (min_le_left _ _))
        (le_trans (min_le_left _ _) (min_le_right _ _))
        (le_trans (min_le_right _ _) (min_le_left _ _))
        (le_trans (min_le_right _ _) (min_le_right _ _))
        (by dsimp only [deg_poly]; omega)
      exact hdiff_Q.trans hstep6
    -- Step 7: Conclude `(hsNorm (transportedQ U Uinv x Y))^2 ≤ R^(-p)`!
    have hQlocY_sq : (hsNorm (Q_loc Y)) ^ 2 ≤ (1 / 2 : ℝ) * (R : ℝ) ^ (-p) := by
      have hsq_half : ((R : ℝ) ^ (-p / 2)) ^ 2 = (R : ℝ) ^ (-p) := by
        rw [sq, ← Real.rpow_add hR_pos]; congr 1; ring
      have hΩ_sq : (hsNorm (Q_loc Ω)) ^ 2 ≤ (1 / 64 : ℝ) * (R : ℝ) ^ (-p) := by
        calc (hsNorm (Q_loc Ω)) ^ 2 ≤ ((1 / 8 : ℝ) * (R : ℝ) ^ (-p / 2)) ^ 2 :=
              pow_le_pow_left₀ (hsNorm_nonneg_21 _) hQloc_Ω 2
          _ = (1 / 64 : ℝ) * ((R : ℝ) ^ (-p / 2)) ^ 2 := by ring
          _ = (1 / 64 : ℝ) * (R : ℝ) ^ (-p) := by rw [hsq_half]
      have h1 : (hsNorm (Q_loc Y)) ^ 2 - (hsNorm (Q_loc Ω)) ^ 2 ≤ (1 / 4 : ℝ) * (R : ℝ) ^ (-p) :=
        (le_abs_self _).trans hdiff_le_qtr
      have hRp_nn : 0 ≤ (R : ℝ) ^ (-p) := (Real.rpow_pos_of_pos hR_pos _).le
      linarith only [h1, hΩ_sq, hRp_nn]
    have hQY_tri : hsNorm (transportedQ U Uinv x Y) ≤ hsNorm (Q_loc Y) + (1 / 8 : ℝ) * (R : ℝ) ^ (-p / 2) := by
      have hsp : transportedQ U Uinv x Y = Q_loc Y + (transportedQ U Uinv x - Q_loc) Y := by simp
      rw [hsp]
      have htailY : hsNorm ((transportedQ U Uinv x - Q_loc) Y) ≤ (1 / 8 : ℝ) * (R : ℝ) ^ (-p / 2) := by
        calc hsNorm ((transportedQ U Uinv x - Q_loc) Y)
            ≤ superOpHSNorm (transportedQ U Uinv x - Q_loc) * hsNorm Y := hsNorm_apply_le _ _
          _ ≤ (1 / 8 : ℝ) * (R : ℝ) ^ (-p / 2) * 1 := by
              rw [hY]; exact mul_le_mul_of_nonneg_right (hQ_tail.trans hQ_tail_Rp) zero_le_one
          _ = (1 / 8 : ℝ) * (R : ℝ) ^ (-p / 2) := mul_one _
      exact (hsNorm_add_le_21 _ _).trans (add_le_add le_rfl htailY)
    have hsq_half : ((R : ℝ) ^ (-p / 2)) ^ 2 = (R : ℝ) ^ (-p) := by
      rw [sq, ← Real.rpow_add hR_pos]; congr 1; ring
    have hRp_nn : 0 ≤ (R : ℝ) ^ (-p) := (Real.rpow_pos_of_pos hR_pos _).le
    have h2ab : (hsNorm (Q_loc Y) + (1 / 8 : ℝ) * (R : ℝ) ^ (-p / 2)) ^ 2 ≤
        2 * (hsNorm (Q_loc Y)) ^ 2 + 2 * ((1 / 8 : ℝ) * (R : ℝ) ^ (-p / 2)) ^ 2 := by
      nlinarith only [sq_nonneg (hsNorm (Q_loc Y) - (1 / 8 : ℝ) * (R : ℝ) ^ (-p / 2))]
    -- Tighten `(1 / 2) * 2 = 1`: actually `2 * (1/4 + 1/64) + 2 * (1/64) = 1/2 + 4/64 < 1`!
    have hQlocY_sq' : (hsNorm (Q_loc Y)) ^ 2 ≤ (3 / 8 : ℝ) * (R : ℝ) ^ (-p) := by
      have hΩ_sq : (hsNorm (Q_loc Ω)) ^ 2 ≤ (1 / 64 : ℝ) * (R : ℝ) ^ (-p) := by
        calc (hsNorm (Q_loc Ω)) ^ 2 ≤ ((1 / 8 : ℝ) * (R : ℝ) ^ (-p / 2)) ^ 2 :=
              pow_le_pow_left₀ (hsNorm_nonneg_21 _) hQloc_Ω 2
          _ = (1 / 64 : ℝ) * ((R : ℝ) ^ (-p / 2)) ^ 2 := by ring
          _ = (1 / 64 : ℝ) * (R : ℝ) ^ (-p) := by rw [hsq_half]
      have h1 : (hsNorm (Q_loc Y)) ^ 2 - (hsNorm (Q_loc Ω)) ^ 2 ≤ (1 / 4 : ℝ) * (R : ℝ) ^ (-p) :=
        (le_abs_self _).trans hdiff_le_qtr
      linarith only [h1, hΩ_sq, hRp_nn]
    calc (hsNorm (transportedQ U Uinv x Y)) ^ 2
        ≤ (hsNorm (Q_loc Y) + (1 / 8 : ℝ) * (R : ℝ) ^ (-p / 2)) ^ 2 :=
          pow_le_pow_left₀ (hsNorm_nonneg_21 _) hQY_tri 2
      _ ≤ 2 * (hsNorm (Q_loc Y)) ^ 2 + 2 * ((1 / 8 : ℝ) * (R : ℝ) ^ (-p / 2)) ^ 2 := h2ab
      _ = 2 * (hsNorm (Q_loc Y)) ^ 2 + (1 / 32 : ℝ) * (R : ℝ) ^ (-p) := by
          rw [mul_pow, hsq_half]; ring
      _ ≤ 2 * ((3 / 8 : ℝ) * (R : ℝ) ^ (-p)) + (1 / 32 : ℝ) * (R : ℝ) ^ (-p) := by
          linarith only [hQlocY_sq']
      _ ≤ (R : ℝ) ^ (-p) := by linarith only [hRp_nn]
  · -- Vacuous case `J < 0`: `I.hJ : 0 ≤ J` is impossible!
    refine ⟨1, zero_lt_one, fun _ _ => ⟨1, le_rfl, fun I _ _ => absurd I.hJ hJ_nn⟩⟩

end Assembly

end QuantumThermalization
