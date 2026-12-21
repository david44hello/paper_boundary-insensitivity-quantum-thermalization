-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Defs.GaussianCKG
public import QuantumThermalization.Proofs.MatrixTraceProps
import QuantumThermalization.Proofs.SitewiseWiring

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Site Pauli Unitarity, Exact Pauli-Average Twirl, and Commutator Telescoping

Pure-Mathlib identities on concrete `Op d q Λ`:
1. `onSitePauli_isUnitaryMat` and `onSitePauli_mul_self`;
2. `twirlOp_singleton_eq_pauli_avg`:
   `twirlOp {x} M = (4^q)⁻¹ • ∑ u : Fin (4^q), onSitePauli hx u * M * onSitePauli hx u`;
3. `opNorm_twirlOp_singleton_le`, `opNorm_sub_twirlOp_singleton_le`, `twirlOp_empty`,
   `twirlOp_insert`, `twirlOp_singleton_comm_onSitePauli`, `embedOp_comm_of_disjoint`;
4. `opNorm_comm_embedOp_le_sum_pauli`:
   `opNorm (embedOp hZ M * A - A * embedOp hZ M) ≤
      2 * opNorm M * ∑ z ∈ Z.attach, ((4 : ℝ) ^ q)⁻¹ *
        ∑ u : Fin (4 ^ q), opNorm (A * onSitePauli (hZ z.2) u - onSitePauli (hZ z.2) u * A)`.
-/

@[expose] public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

section PauliBasics

private lemma pauli1_mul_self (w : Fin 4) : pauli1 w * pauli1 w = 1 := by
  fin_cases w <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli1, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauli1_twirl_entry (a b c d : Fin 2) :
    ∑ w : Fin 4, pauli1 w a c * pauli1 w d b =
      if a = b ∧ c = d then (2 : ℂ) else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [pauli1, Fin.sum_univ_four] <;> ring

private lemma fin_pow_eq_iff_digits {b q : ℕ} (hb : 1 ≤ b) (x y : Fin (b ^ q)) :
    x = y ↔ ∀ j : Fin q, (x.val / b ^ j.val) % b = (y.val / b ^ j.val) % b := by
  constructor
  · intro h j; rw [h]
  · intro h
    ext
    have hlt1 : x.val < b ^ q := x.isLt
    have hlt2 : y.val < b ^ q := y.isLt
    have h' : ∀ j : Fin q, (x.val / b ^ j.val) % b = (y.val / b ^ j.val) % b := h
    generalize x.val = xv at hlt1 h' ⊢
    generalize y.val = yv at hlt2 h' ⊢
    clear x y h
    induction q generalizing xv yv with
    | zero =>
      simp only [pow_zero, Nat.lt_one_iff] at hlt1 hlt2
      omega
    | succ k ih =>
      have h0 : xv % b = yv % b := by
        simpa using h' ⟨0, Nat.succ_pos k⟩
      have hdiv : xv / b = yv / b := by
        apply ih
        · exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [pow_succ, mul_comm] using hlt1)
        · exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [pow_succ, mul_comm] using hlt2)
        · intro j
          have hj := h' ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
          simpa [pow_succ', Nat.div_div_eq_div_mul] using hj
      have hx_eq := Nat.div_add_mod xv b
      have hy_eq := Nat.div_add_mod yv b
      rw [hdiv, h0] at hx_eq
      linarith

private noncomputable def finPow4Equiv (q : ℕ) : Fin (4 ^ q) ≃ (Fin q → Fin 4) := by
  refine Equiv.ofBijective
    (fun u j => ⟨(u.val / 4 ^ j.val) % 4, Nat.mod_lt _ (by decide)⟩) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [Fintype.card_pi]⟩
  intro u v huv
  rw [fin_pow_eq_iff_digits (by decide)]
  intro j
  exact congrArg Fin.val (congrFun huv j)

private noncomputable def finPow2Equiv (q : ℕ) : Fin (2 ^ q) ≃ (Fin q → Fin 2) := by
  refine Equiv.ofBijective
    (fun a j => ⟨(a.val / 2 ^ j.val) % 2, Nat.mod_lt _ (by decide)⟩) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [Fintype.card_pi]⟩
  intro a b hab
  rw [fin_pow_eq_iff_digits (by decide)]
  intro j
  exact congrArg Fin.val (congrFun hab j)

lemma pauliQ_mul_self (q : ℕ) (u : Fin (4 ^ q)) : pauliQ q u * pauliQ q u = 1 := by
  ext a b
  simp only [Matrix.mul_apply, pauliQ, Matrix.of_apply, Matrix.one_apply]
  have hprod : ∀ c : Fin (2 ^ q),
      (∏ j : Fin q, pauli1 ⟨(u.val / 4 ^ j.val) % 4, Nat.mod_lt _ (by decide)⟩
        (finPow2Equiv q a j) (finPow2Equiv q c j)) *
      (∏ j : Fin q, pauli1 ⟨(u.val / 4 ^ j.val) % 4, Nat.mod_lt _ (by decide)⟩
        (finPow2Equiv q c j) (finPow2Equiv q b j)) =
      ∏ j : Fin q,
        pauli1 ⟨(u.val / 4 ^ j.val) % 4, Nat.mod_lt _ (by decide)⟩
          (finPow2Equiv q a j) (finPow2Equiv q c j) *
        pauli1 ⟨(u.val / 4 ^ j.val) % 4, Nat.mod_lt _ (by decide)⟩
          (finPow2Equiv q c j) (finPow2Equiv q b j) := fun c =>
    (Finset.prod_mul_distrib).symm
  change ∑ c : Fin (2 ^ q),
    (∏ j : Fin q, pauli1 ⟨(u.val / 4 ^ j.val) % 4, Nat.mod_lt _ (by decide)⟩
      (finPow2Equiv q a j) (finPow2Equiv q c j)) *
    (∏ j : Fin q, pauli1 ⟨(u.val / 4 ^ j.val) % 4, Nat.mod_lt _ (by decide)⟩
      (finPow2Equiv q c j) (finPow2Equiv q b j)) = if a = b then 1 else 0
  simp_rw [hprod]
  rw [← Equiv.sum_comp (finPow2Equiv q).symm]
  simp_rw [Equiv.apply_symm_apply]
  have hps := (Fintype.prod_sum (fun (j : Fin q) (c : Fin 2) =>
    pauli1 ⟨(u.val / 4 ^ j.val) % 4, Nat.mod_lt _ (by decide)⟩ (finPow2Equiv q a j) c *
    pauli1 ⟨(u.val / 4 ^ j.val) % 4, Nat.mod_lt _ (by decide)⟩ c (finPow2Equiv q b j))).symm
  rw [hps]
  have hterm : ∀ j : Fin q,
      ∑ c : Fin 2,
        pauli1 ⟨(u.val / 4 ^ j.val) % 4, Nat.mod_lt _ (by decide)⟩ (finPow2Equiv q a j) c *
        pauli1 ⟨(u.val / 4 ^ j.val) % 4, Nat.mod_lt _ (by decide)⟩ c (finPow2Equiv q b j) =
      if finPow2Equiv q a j = finPow2Equiv q b j then (1 : ℂ) else 0 := by
    intro j
    have h := congr_fun (congr_fun (pauli1_mul_self
      ⟨(u.val / 4 ^ j.val) % 4, Nat.mod_lt _ (by decide)⟩)
      (finPow2Equiv q a j)) (finPow2Equiv q b j)
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  simp_rw [hterm]
  by_cases hab : a = b
  · subst hab; simp
  · have hne : ∃ j : Fin q, finPow2Equiv q a j ≠ finPow2Equiv q b j := by
      by_contra hall
      push Not at hall
      exact hab ((finPow2Equiv q).injective (funext hall))
    obtain ⟨j₀, hj₀⟩ := hne
    rw [ite_eq_right_iff.mpr fun h => absurd h hab]
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right_iff.mpr fun h => absurd h hj₀)

/-- Single-site Pauli matrix on `{x}` (before embedding into `Λ`). -/
def pauliAtSingleton {d q : ℕ} (x : Site d) (u : Fin (4 ^ q)) : Op d q {x} :=
  Matrix.of fun a b =>
    pauliQ q u (a ⟨x, Finset.mem_singleton_self x⟩) (b ⟨x, Finset.mem_singleton_self x⟩)

lemma onSitePauli_eq_embedOp {d q : ℕ} {Λ : Finset (Site d)} {x : Site d} (hx : x ∈ Λ)
    (u : Fin (4 ^ q)) :
    onSitePauli hx u = embedOp (Finset.singleton_subset_iff.mpr hx) (pauliAtSingleton x u) := by
  ext a b
  simp only [onSitePauli, embedOp, pauliAtSingleton, Matrix.of_apply, Finset.mem_singleton]

lemma pauliAtSingleton_isUnitaryMat {d q : ℕ} (x : Site d) (u : Fin (4 ^ q)) :
    IsUnitaryMat (pauliAtSingleton (d := d) x u) := by
  let e : Config d q {x} ≃ Fin (2 ^ q) :=
    { toFun := fun f => f ⟨x, Finset.mem_singleton_self x⟩
      invFun := fun v _ => v
      left_inv := fun f => by
        funext ⟨y, hy⟩
        have hyx : y = x := Finset.mem_singleton.mp hy
        subst hyx; rfl
      right_inv := fun _ => rfl }
  have hH : (pauliAtSingleton (d := d) x u).IsHermitian := by
    ext a b
    have h := congr_fun (congr_fun (pauliQ_isHermitian q u).eq (e a)) (e b)
    simpa [pauliAtSingleton, e, Matrix.conjTranspose_apply] using h
  have hsq : pauliAtSingleton (d := d) x u * pauliAtSingleton (d := d) x u = 1 := by
    ext a b
    simp only [Matrix.mul_apply, pauliAtSingleton, Matrix.of_apply, Matrix.one_apply]
    rw [← Equiv.sum_comp e.symm]
    have h := congr_fun (congr_fun (pauliQ_mul_self q u) (e a)) (e b)
    simp only [Matrix.mul_apply, Matrix.one_apply] at h
    have heq : (if a = b then (1 : ℂ) else 0) = if e a = e b then (1 : ℂ) else 0 := by
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab, e.injective.ne hab]
    rw [heq, ← h]
    rfl
  exact ⟨by rw [hH.eq]; exact hsq, by rw [hH.eq]; exact hsq⟩

lemma onSitePauli_mul_self {d q : ℕ} {Λ : Finset (Site d)} {x : Site d} (hx : x ∈ Λ)
    (u : Fin (4 ^ q)) : onSitePauli hx u * onSitePauli hx u = 1 := by
  rw [onSitePauli_eq_embedOp hx u, ← embedOp_mul]
  have hsq : pauliAtSingleton (d := d) x u * pauliAtSingleton (d := d) x u = 1 := by
    have h := (pauliAtSingleton_isUnitaryMat (d := d) x u).1
    have hH : (pauliAtSingleton (d := d) x u).IsHermitian := by
      ext a b
      have hp := congr_fun (congr_fun (pauliQ_isHermitian q u).eq
        (a ⟨x, Finset.mem_singleton_self x⟩)) (b ⟨x, Finset.mem_singleton_self x⟩)
      simpa [pauliAtSingleton, Matrix.conjTranspose_apply] using hp
    rwa [hH.eq] at h
  rw [hsq, embedOp_one]

lemma onSitePauli_isUnitaryMat {d q : ℕ} {Λ : Finset (Site d)} {x : Site d} (hx : x ∈ Λ)
    (u : Fin (4 ^ q)) : IsUnitaryMat (onSitePauli hx u) :=
  ⟨by rw [(onSitePauli_isHermitian hx u).eq]; exact onSitePauli_mul_self hx u,
   by rw [(onSitePauli_isHermitian hx u).eq]; exact onSitePauli_mul_self hx u⟩

lemma opNorm_onSitePauli_le_one {d q : ℕ} {Λ : Finset (Site d)} {x : Site d} (hx : x ∈ Λ)
    (u : Fin (4 ^ q)) : opNorm (onSitePauli hx u) ≤ 1 :=
  opNorm_le_one_of_isUnitaryMat (onSitePauli_isUnitaryMat hx u)

lemma embedOp_comm_of_disjoint {d q : ℕ} {X Y Λ : Finset (Site d)}
    (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (hDisj : Disjoint X Y)
    (A : Op d q X) (B : Op d q Y) :
    embedOp hX A * embedOp hY B = embedOp hY B * embedOp hX A := by
  ext a b
  simp only [Matrix.mul_apply, embedOp, Matrix.of_apply]
  by_cases hout : ∀ i : Λ, i.1 ∉ X → i.1 ∉ Y → a i = b i
  · -- Unique intermediate configuration `c₁` (takes `b` on `X`, `a` off `X`) and `c₂` (`a` on `X`, `b` off `X`)
    let c₁ : Config d q Λ := fun i => if i.1 ∈ X then b i else a i
    let c₂ : Config d q Λ := fun i => if i.1 ∈ Y then b i else a i
    have hlhs : ∑ c : Config d q Λ,
        (if ∀ i : Λ, i.1 ∉ X → a i = c i then
          A (fun x => a ⟨x.1, hX x.2⟩) (fun x => c ⟨x.1, hX x.2⟩) else 0) *
        (if ∀ i : Λ, i.1 ∉ Y → c i = b i then
          B (fun y => c ⟨y.1, hY y.2⟩) (fun y => b ⟨y.1, hY y.2⟩) else 0) =
        A (fun x => a ⟨x.1, hX x.2⟩) (fun x => b ⟨x.1, hX x.2⟩) *
        B (fun y => a ⟨y.1, hY y.2⟩) (fun y => b ⟨y.1, hY y.2⟩) := by
      rw [Finset.sum_eq_single c₁]
      · have h1 : ∀ i : Λ, i.1 ∉ X → a i = c₁ i := fun i hi => by simp [c₁, hi]
        have h2 : ∀ i : Λ, i.1 ∉ Y → c₁ i = b i := fun i hi => by
          dsimp only [c₁]; split_ifs with hiX
          · rfl
          · exact hout i hiX hi
        rw [ite_eq_left_iff.mpr fun hn => absurd h1 hn, ite_eq_left_iff.mpr fun hn => absurd h2 hn]
        congr 1
        · congr 1; funext x; simp [c₁, x.2]
        · congr 1; funext y
          have hyX : y.1 ∉ X := Finset.disjoint_right.mp hDisj y.2
          simp [c₁, hyX]
      · intro c _ hc
        have hnot : ¬ ((∀ i : Λ, i.1 ∉ X → a i = c i) ∧ (∀ i : Λ, i.1 ∉ Y → c i = b i)) := by
          rintro ⟨h1, h2⟩
          apply hc; funext i
          dsimp only [c₁]; split_ifs with hiX
          · exact h2 i (Finset.disjoint_left.mp hDisj hiX)
          · exact (h1 i hiX).symm
        by_cases h1 : ∀ i : Λ, i.1 ∉ X → a i = c i
        · have h2 : ¬ ∀ i : Λ, i.1 ∉ Y → c i = b i := fun h2 => hnot ⟨h1, h2⟩
          rw [ite_eq_right_iff.mpr fun h => absurd h h2, mul_zero]
        · rw [ite_eq_right_iff.mpr fun h => absurd h h1, zero_mul]
      · intro h; exact absurd (Finset.mem_univ c₁) h
    have hrhs : ∑ c : Config d q Λ,
        (if ∀ i : Λ, i.1 ∉ Y → a i = c i then
          B (fun y => a ⟨y.1, hY y.2⟩) (fun y => c ⟨y.1, hY y.2⟩) else 0) *
        (if ∀ i : Λ, i.1 ∉ X → c i = b i then
          A (fun x => c ⟨x.1, hX x.2⟩) (fun x => b ⟨x.1, hX x.2⟩) else 0) =
        B (fun y => a ⟨y.1, hY y.2⟩) (fun y => b ⟨y.1, hY y.2⟩) *
        A (fun x => a ⟨x.1, hX x.2⟩) (fun x => b ⟨x.1, hX x.2⟩) := by
      rw [Finset.sum_eq_single c₂]
      · have h1 : ∀ i : Λ, i.1 ∉ Y → a i = c₂ i := fun i hi => by simp [c₂, hi]
        have h2 : ∀ i : Λ, i.1 ∉ X → c₂ i = b i := fun i hi => by
          dsimp only [c₂]; split_ifs with hiY
          · rfl
          · exact hout i hi hiY
        rw [ite_eq_left_iff.mpr fun hn => absurd h1 hn, ite_eq_left_iff.mpr fun hn => absurd h2 hn]
        congr 1
        · congr 1; funext y; simp [c₂, y.2]
        · congr 1; funext x
          have hxY : x.1 ∉ Y := Finset.disjoint_left.mp hDisj x.2
          simp [c₂, hxY]
      · intro c _ hc
        have hnot : ¬ ((∀ i : Λ, i.1 ∉ Y → a i = c i) ∧ (∀ i : Λ, i.1 ∉ X → c i = b i)) := by
          rintro ⟨h1, h2⟩
          apply hc; funext i
          dsimp only [c₂]; split_ifs with hiY
          · exact h2 i (Finset.disjoint_right.mp hDisj hiY)
          · exact (h1 i hiY).symm
        by_cases h1 : ∀ i : Λ, i.1 ∉ Y → a i = c i
        · have h2 : ¬ ∀ i : Λ, i.1 ∉ X → c i = b i := fun h2 => hnot ⟨h1, h2⟩
          rw [ite_eq_right_iff.mpr fun h => absurd h h2, mul_zero]
        · rw [ite_eq_right_iff.mpr fun h => absurd h h1, zero_mul]
      · intro h; exact absurd (Finset.mem_univ c₂) h
    rw [hlhs, hrhs, mul_comm]
  · push Not at hout
    obtain ⟨i₀, hi₀X, hi₀Y, hne⟩ := hout
    have h0L : ∑ c : Config d q Λ,
        (if ∀ i : Λ, i.1 ∉ X → a i = c i then
          A (fun x => a ⟨x.1, hX x.2⟩) (fun x => c ⟨x.1, hX x.2⟩) else 0) *
        (if ∀ i : Λ, i.1 ∉ Y → c i = b i then
          B (fun y => c ⟨y.1, hY y.2⟩) (fun y => b ⟨y.1, hY y.2⟩) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro c _
      by_cases h1 : ∀ i : Λ, i.1 ∉ X → a i = c i
      · have h2 : ¬ ∀ i : Λ, i.1 ∉ Y → c i = b i := fun h2 => hne ((h1 i₀ hi₀X).trans (h2 i₀ hi₀Y))
        rw [ite_eq_right_iff.mpr fun h => absurd h h2, mul_zero]
      · rw [ite_eq_right_iff.mpr fun h => absurd h h1, zero_mul]
    have h0R : ∑ c : Config d q Λ,
        (if ∀ i : Λ, i.1 ∉ Y → a i = c i then
          B (fun y => a ⟨y.1, hY y.2⟩) (fun y => c ⟨y.1, hY y.2⟩) else 0) *
        (if ∀ i : Λ, i.1 ∉ X → c i = b i then
          A (fun x => c ⟨x.1, hX x.2⟩) (fun x => b ⟨x.1, hX x.2⟩) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro c _
      by_cases h1 : ∀ i : Λ, i.1 ∉ Y → a i = c i
      · have h2 : ¬ ∀ i : Λ, i.1 ∉ X → c i = b i := fun h2 => hne ((h1 i₀ hi₀Y).trans (h2 i₀ hi₀X))
        rw [ite_eq_right_iff.mpr fun h => absurd h h2, mul_zero]
      · rw [ite_eq_right_iff.mpr fun h => absurd h h1, zero_mul]
    rw [h0L, h0R]

lemma pauliQ_twirl_entry (q : ℕ) (a b c d : Fin (2 ^ q)) :
    ∑ u : Fin (4 ^ q), pauliQ q u a c * pauliQ q u d b =
      if a = b ∧ c = d then ((2 : ℂ) ^ q) else 0 := by
  change ∑ u : Fin (4 ^ q),
    (∏ j : Fin q, pauli1 (finPow4Equiv q u j) (finPow2Equiv q a j) (finPow2Equiv q c j)) *
    (∏ j : Fin q, pauli1 (finPow4Equiv q u j) (finPow2Equiv q d j) (finPow2Equiv q b j)) = _
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Equiv.sum_comp (finPow4Equiv q).symm]
  simp_rw [Equiv.apply_symm_apply]
  have hps := (Fintype.prod_sum (fun (j : Fin q) (w : Fin 4) =>
    pauli1 w (finPow2Equiv q a j) (finPow2Equiv q c j) *
    pauli1 w (finPow2Equiv q d j) (finPow2Equiv q b j))).symm
  rw [hps]
  simp_rw [pauli1_twirl_entry]
  by_cases h : a = b ∧ c = d
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · rw [ite_eq_right_iff.mpr fun hn => absurd hn h]
    have hex : ∃ j : Fin q, ¬ (finPow2Equiv q a j = finPow2Equiv q b j ∧
        finPow2Equiv q c j = finPow2Equiv q d j) := by
      by_contra hall
      push Not at hall
      exact h ⟨(finPow2Equiv q).injective (funext fun j => (hall j).1),
               (finPow2Equiv q).injective (funext fun j => (hall j).2)⟩
    obtain ⟨j₀, hj₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right_iff.mpr fun hn => absurd hn hj₀)

/-- Exact single-site Pauli-average representation of `twirlOp {x}`. -/
theorem twirlOp_singleton_eq_pauli_avg {d q : ℕ} {Λ : Finset (Site d)} {x : Site d} (hx : x ∈ Λ)
    (M : Op d q Λ) :
    twirlOp ({x} : Finset (Site d)) M =
      (((4 : ℂ) ^ q)⁻¹) • ∑ u : Fin (4 ^ q), onSitePauli hx u * M * onSitePauli hx u := by
  have hinter : Λ ∩ {x} = {x} := Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hx)
  have hsdiff_mem : ∀ i : Λ, i.1 ∉ Λ \ {x} ↔ i.1 = x := fun i => by
    simp [Finset.mem_sdiff, i.2]
  ext a b
  simp only [twirlOp, hinter, Finset.card_singleton, mul_one, embedOp, partialTrace,
    Matrix.smul_apply, Matrix.of_apply, Matrix.sum_apply, smul_eq_mul]
  -- Evaluate the Pauli sum entrywise
  have hterm : ∀ u : Fin (4 ^ q),
      (onSitePauli hx u * M * onSitePauli hx u) a b =
      ∑ v : Fin (2 ^ q), ∑ w : Fin (2 ^ q),
        pauliQ q u (a ⟨x, hx⟩) v *
        M (Function.update a ⟨x, hx⟩ v) (Function.update b ⟨x, hx⟩ w) *
        pauliQ q u w (b ⟨x, hx⟩) := by
    intro u
    simp only [Matrix.mul_apply, onSitePauli, Matrix.of_apply]
    have h1 : ∀ c' : Config d q Λ,
        (∑ c : Config d q Λ,
          (if ∀ i : Λ, i.1 ≠ x → a i = c i then pauliQ q u (a ⟨x, hx⟩) (c ⟨x, hx⟩) else 0) *
          M c c') =
        ∑ v : Fin (2 ^ q), pauliQ q u (a ⟨x, hx⟩) v * M (Function.update a ⟨x, hx⟩ v) c' := by
      intro c'
      let S : Finset (Config d q Λ) :=
        Finset.univ.image (fun v : Fin (2 ^ q) => Function.update a ⟨x, hx⟩ v)
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · rw [Finset.sum_image]
        · apply Finset.sum_congr rfl; intro v _
          have hupd : ∀ i : Λ, i.1 ≠ x → a i = Function.update a ⟨x, hx⟩ v i := fun i hi => by
            have hne : i ≠ ⟨x, hx⟩ := fun h => hi (congrArg Subtype.val h)
            simp [Function.update, hne]
          rw [ite_eq_left_iff.mpr fun hn => absurd hupd hn, Function.update_self]
        · intro v₁ _ v₂ _ heq
          have := congrFun heq ⟨x, hx⟩
          simpa [Function.update_self] using this
      · intro c _ hcS
        have hnot : ¬ ∀ i : Λ, i.1 ≠ x → a i = c i := by
          intro hall
          apply hcS
          refine Finset.mem_image.mpr ⟨c ⟨x, hx⟩, Finset.mem_univ _, ?_⟩
          funext i
          by_cases hi : i = ⟨x, hx⟩
          · subst hi; simp
          · have hi' : i.1 ≠ x := fun h => hi (Subtype.ext h)
            simp [Function.update, hi, hall i hi']
        rw [ite_eq_right_iff.mpr fun hn => absurd hn hnot, zero_mul]
    have h2 : ∑ c' : Config d q Λ,
        (∑ c : Config d q Λ,
          (if ∀ i : Λ, i.1 ≠ x → a i = c i then pauliQ q u (a ⟨x, hx⟩) (c ⟨x, hx⟩) else 0) *
          M c c') *
        (if ∀ i : Λ, i.1 ≠ x → c' i = b i then pauliQ q u (c' ⟨x, hx⟩) (b ⟨x, hx⟩) else 0) =
        ∑ w : Fin (2 ^ q),
          (∑ v : Fin (2 ^ q), pauliQ q u (a ⟨x, hx⟩) v *
            M (Function.update a ⟨x, hx⟩ v) (Function.update b ⟨x, hx⟩ w)) *
          pauliQ q u w (b ⟨x, hx⟩) := by
      simp_rw [h1]
      let S' : Finset (Config d q Λ) :=
        Finset.univ.image (fun w : Fin (2 ^ q) => Function.update b ⟨x, hx⟩ w)
      rw [← Finset.sum_subset (Finset.subset_univ S')]
      · rw [Finset.sum_image]
        · apply Finset.sum_congr rfl; intro w _
          have hupd : ∀ i : Λ, i.1 ≠ x → Function.update b ⟨x, hx⟩ w i = b i := fun i hi => by
            have hne : i ≠ ⟨x, hx⟩ := fun h => hi (congrArg Subtype.val h)
            simp [Function.update, hne]
          rw [ite_eq_left_iff.mpr fun hn => absurd hupd hn, Function.update_self]
        · intro w₁ _ w₂ _ heq
          have := congrFun heq ⟨x, hx⟩
          simpa [Function.update_self] using this
      · intro c' _ hc'S
        have hnot : ¬ ∀ i : Λ, i.1 ≠ x → c' i = b i := by
          intro hall
          apply hc'S
          refine Finset.mem_image.mpr ⟨c' ⟨x, hx⟩, Finset.mem_univ _, ?_⟩
          funext i
          by_cases hi : i = ⟨x, hx⟩
          · subst hi; simp
          · have hi' : i.1 ≠ x := fun h => hi (Subtype.ext h)
            simp [Function.update, hi, (hall i hi').symm]
        rw [ite_eq_right_iff.mpr fun hn => absurd hn hnot, mul_zero]
    calc ∑ c' : Config d q Λ,
            (∑ c : Config d q Λ,
              (if ∀ i : Λ, i.1 ≠ x → a i = c i then pauliQ q u (a ⟨x, hx⟩) (c ⟨x, hx⟩) else 0) *
              M c c') *
            (if ∀ i : Λ, i.1 ≠ x → c' i = b i then pauliQ q u (c' ⟨x, hx⟩) (b ⟨x, hx⟩) else 0)
        = ∑ w : Fin (2 ^ q),
            (∑ v : Fin (2 ^ q), pauliQ q u (a ⟨x, hx⟩) v *
              M (Function.update a ⟨x, hx⟩ v) (Function.update b ⟨x, hx⟩ w)) *
            pauliQ q u w (b ⟨x, hx⟩) := h2
      _ = ∑ v : Fin (2 ^ q), ∑ w : Fin (2 ^ q),
            pauliQ q u (a ⟨x, hx⟩) v *
            M (Function.update a ⟨x, hx⟩ v) (Function.update b ⟨x, hx⟩ w) *
            pauliQ q u w (b ⟨x, hx⟩) := by
          simp_rw [Finset.sum_mul]
          exact Finset.sum_comm
  have hrhs_sum : (∑ u : Fin (4 ^ q), (onSitePauli hx u * M * onSitePauli hx u) a b) =
      if a ⟨x, hx⟩ = b ⟨x, hx⟩ then
        ((2 : ℂ) ^ q) *
          ∑ v : Fin (2 ^ q), M (Function.update a ⟨x, hx⟩ v) (Function.update b ⟨x, hx⟩ v)
      else 0 := by
    simp_rw [hterm]
    trans ∑ v : Fin (2 ^ q), ∑ w : Fin (2 ^ q),
        M (Function.update a ⟨x, hx⟩ v) (Function.update b ⟨x, hx⟩ w) *
        (∑ u : Fin (4 ^ q), pauliQ q u (a ⟨x, hx⟩) v * pauliQ q u w (b ⟨x, hx⟩))
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro v _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro w _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u _; ring
    · simp_rw [pauliQ_twirl_entry]
      by_cases hab : a ⟨x, hx⟩ = b ⟨x, hx⟩
      · rw [ite_eq_left_iff.mpr fun hn => absurd hab hn, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro v _
        rw [Finset.sum_eq_single v]
        · simp [hab, mul_comm]
        · intro w _ hw; simp [Ne.symm hw]
        · intro h; exact absurd (Finset.mem_univ v) h
      · rw [ite_eq_right_iff.mpr fun hn => absurd hn hab]
        apply Finset.sum_eq_zero; intro v _
        apply Finset.sum_eq_zero; intro w _
        simp [hab]
  rw [hrhs_sum]
  -- Match LHS `mergeConfig` sum with `∑ v : Fin (2^q), M (update a x v) (update b x v)`
  have hcond : (∀ i : Λ, i.1 ∉ Λ \ {x} → a i = b i) ↔ a ⟨x, hx⟩ = b ⟨x, hx⟩ := by
    constructor
    · intro h; exact h ⟨x, hx⟩ (by simp)
    · intro h i hi
      have hix : i = ⟨x, hx⟩ := Subtype.ext ((hsdiff_mem i).mp hi)
      rwa [hix]
  have hpow : ((4 : ℂ) ^ q)⁻¹ * (2 : ℂ) ^ q = ((2 : ℂ) ^ q)⁻¹ := by
    have h4 : (4 : ℂ) ^ q = (2 : ℂ) ^ q * (2 : ℂ) ^ q := by
      rw [← mul_pow]; norm_num
    have h2ne : (2 : ℂ) ^ q ≠ 0 := pow_ne_zero q (by norm_num)
    rw [h4, mul_inv, mul_assoc, inv_mul_cancel₀ h2ne, mul_one]
  by_cases hab : a ⟨x, hx⟩ = b ⟨x, hx⟩
  · rw [ite_eq_left_iff.mpr fun hn => absurd (hcond.mpr hab) hn,
      ite_eq_left_iff.mpr fun hn => absurd hab hn, ← mul_assoc, hpow]
    congr 1
    let e : Config d q (Λ \ (Λ \ {x})) ≃ Fin (2 ^ q) :=
      { toFun := fun c => c ⟨x, by simp [hx]⟩
        invFun := fun v _ => v
        left_inv := fun c => by
          funext ⟨y, hy⟩
          have hyx : y = x := by
            have h1 := Finset.mem_sdiff.mp hy
            by_contra hne
            exact h1.2 (Finset.mem_sdiff.mpr ⟨h1.1, by simp [hne]⟩)
          subst hyx; rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp e.symm]
    apply Finset.sum_congr rfl; intro v _
    congr 1
    · funext i
      dsimp only [mergeConfig, e, Equiv.coe_fn_symm_mk]
      by_cases hi : i.1 ∈ Λ \ {x}
      · have hne : i ≠ ⟨x, hx⟩ := fun h => by
          have := (Finset.mem_sdiff.mp hi).2; simp [h] at this
        simp [hi, Function.update, hne]
      · have heq : i = ⟨x, hx⟩ := Subtype.ext ((hsdiff_mem i).mp hi)
        subst heq; simp [hi]
    · funext i
      dsimp only [mergeConfig, e, Equiv.coe_fn_symm_mk]
      by_cases hi : i.1 ∈ Λ \ {x}
      · have hne : i ≠ ⟨x, hx⟩ := fun h => by
          have := (Finset.mem_sdiff.mp hi).2; simp [h] at this
        simp [hi, Function.update, hne]
      · have heq : i = ⟨x, hx⟩ := Subtype.ext ((hsdiff_mem i).mp hi)
        subst heq; simp [hi]
  · rw [ite_eq_right_iff.mpr fun hn => absurd (hcond.mp hn) hab,
      ite_eq_right_iff.mpr fun hn => absurd hn hab, mul_zero, mul_zero]

lemma opNorm_twirlOp_singleton_le {d q : ℕ} {Λ : Finset (Site d)} {x : Site d} (hx : x ∈ Λ)
    (M : Op d q Λ) : opNorm (twirlOp ({x} : Finset (Site d)) M) ≤ opNorm M := by
  rw [twirlOp_singleton_eq_pauli_avg hx M, opNorm_smul]
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ q := by positivity
  have hnorm_c : ‖(((4 : ℂ) ^ q)⁻¹)‖ = ((4 : ℝ) ^ q)⁻¹ := by
    rw [norm_inv, norm_pow]; norm_num
  rw [hnorm_c]
  have hsum : opNorm (∑ u : Fin (4 ^ q), onSitePauli hx u * M * onSitePauli hx u) ≤
      ((4 : ℝ) ^ q) * opNorm M := by
    calc opNorm (∑ u : Fin (4 ^ q), onSitePauli hx u * M * onSitePauli hx u)
        ≤ ∑ u : Fin (4 ^ q), opNorm (onSitePauli hx u * M * onSitePauli hx u) := norm_sum_le _ _
      _ ≤ ∑ _u : Fin (4 ^ q), opNorm M := by
          apply Finset.sum_le_sum; intro u _
          have hu := opNorm_onSitePauli_le_one hx u
          calc opNorm (onSitePauli hx u * M * onSitePauli hx u)
              ≤ (opNorm (onSitePauli hx u) * opNorm M) * opNorm (onSitePauli hx u) :=
                le_trans (opNorm_mul_le _ _)
                  (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _))
            _ ≤ (1 * opNorm M) * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_right hu (opNorm_nonneg _)) hu
                  (opNorm_nonneg _) (by linarith [opNorm_nonneg M])
            _ = opNorm M := by ring
      _ = ((4 : ℝ) ^ q) * opNorm M := by simp [Finset.sum_const, nsmul_eq_mul]
  calc ((4 : ℝ) ^ q)⁻¹ * opNorm (∑ u : Fin (4 ^ q), onSitePauli hx u * M * onSitePauli hx u)
      ≤ ((4 : ℝ) ^ q)⁻¹ * (((4 : ℝ) ^ q) * opNorm M) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = opNorm M := by field_simp

lemma opNorm_sub_twirlOp_singleton_le {d q : ℕ} {Λ : Finset (Site d)} {x : Site d} (hx : x ∈ Λ)
    (M : Op d q Λ) :
    opNorm (M - twirlOp ({x} : Finset (Site d)) M) ≤
      ((4 : ℝ) ^ q)⁻¹ * ∑ u : Fin (4 ^ q),
        opNorm (M * onSitePauli hx u - onSitePauli hx u * M) := by
  rw [twirlOp_singleton_eq_pauli_avg hx M]
  have h4ne : ((4 : ℂ) ^ q) ≠ 0 := pow_ne_zero q (by norm_num)
  have hdecomp : M - (((4 : ℂ) ^ q)⁻¹) • ∑ u : Fin (4 ^ q), onSitePauli hx u * M * onSitePauli hx u =
      (((4 : ℂ) ^ q)⁻¹) • ∑ u : Fin (4 ^ q),
        (M * onSitePauli hx u - onSitePauli hx u * M) * onSitePauli hx u := by
    have hM_avg : M = (((4 : ℂ) ^ q)⁻¹) • ∑ _u : Fin (4 ^ q), M := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      have hcast : (((4 : ℂ) ^ q)⁻¹) * ((4 ^ q : ℕ) : ℂ) = 1 := by
        push_cast; exact inv_mul_cancel₀ h4ne
      rw [hcast, one_smul]
    conv_lhs => arg 1; rw [hM_avg]
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl; intro u _
    rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, onSitePauli_mul_self hx u, Matrix.mul_one]
  rw [hdecomp, opNorm_smul]
  have hnorm_c : ‖(((4 : ℂ) ^ q)⁻¹)‖ = ((4 : ℝ) ^ q)⁻¹ := by
    rw [norm_inv, norm_pow]; norm_num
  rw [hnorm_c]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc opNorm (∑ u : Fin (4 ^ q), (M * onSitePauli hx u - onSitePauli hx u * M) * onSitePauli hx u)
      ≤ ∑ u : Fin (4 ^ q),
          opNorm ((M * onSitePauli hx u - onSitePauli hx u * M) * onSitePauli hx u) :=
        norm_sum_le _ _
    _ ≤ ∑ u : Fin (4 ^ q), opNorm (M * onSitePauli hx u - onSitePauli hx u * M) := by
        apply Finset.sum_le_sum; intro u _
        calc opNorm ((M * onSitePauli hx u - onSitePauli hx u * M) * onSitePauli hx u)
            ≤ opNorm (M * onSitePauli hx u - onSitePauli hx u * M) * opNorm (onSitePauli hx u) :=
              opNorm_mul_le _ _
          _ ≤ opNorm (M * onSitePauli hx u - onSitePauli hx u * M) * 1 :=
              mul_le_mul_of_nonneg_left (opNorm_onSitePauli_le_one hx u) (opNorm_nonneg _)
          _ = opNorm (M * onSitePauli hx u - onSitePauli hx u * M) := mul_one _

/-- Twirling a single site `x` commutes with multiplying by any Pauli at a different site `y ≠ x`. -/
lemma twirlOp_singleton_comm_onSitePauli {d q : ℕ} {Λ : Finset (Site d)} {x y : Site d}
    (hx : x ∈ Λ) (hy : y ∈ Λ) (hxy : x ≠ y) (u : Fin (4 ^ q)) (M : Op d q Λ) :
    twirlOp ({x} : Finset (Site d)) M * onSitePauli hy u -
      onSitePauli hy u * twirlOp ({x} : Finset (Site d)) M =
    twirlOp ({x} : Finset (Site d)) (M * onSitePauli hy u - onSitePauli hy u * M) := by
  rw [twirlOp_singleton_eq_pauli_avg hx M, twirlOp_singleton_eq_pauli_avg hx]
  have hcomm : ∀ v : Fin (4 ^ q), onSitePauli hx v * onSitePauli hy u =
      onSitePauli hy u * onSitePauli hx v := fun v => by
    rw [onSitePauli_eq_embedOp hx v, onSitePauli_eq_embedOp hy u]
    exact embedOp_comm_of_disjoint _ _ (Finset.disjoint_singleton.mpr hxy) _ _
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl; intro v _
  rw [Matrix.mul_sub, Matrix.sub_mul]
  congr 1
  · calc onSitePauli hx v * M * onSitePauli hx v * onSitePauli hy u
        = onSitePauli hx v * M * (onSitePauli hx v * onSitePauli hy u) := by
            simp only [Matrix.mul_assoc]
      _ = onSitePauli hx v * M * (onSitePauli hy u * onSitePauli hx v) := by rw [hcomm v]
      _ = onSitePauli hx v * (M * onSitePauli hy u) * onSitePauli hx v := by
            simp only [Matrix.mul_assoc]
  · calc onSitePauli hy u * (onSitePauli hx v * M * onSitePauli hx v)
        = (onSitePauli hy u * onSitePauli hx v) * M * onSitePauli hx v := by
            simp only [Matrix.mul_assoc]
      _ = (onSitePauli hx v * onSitePauli hy u) * M * onSitePauli hx v := by rw [← hcomm v]
      _ = onSitePauli hx v * (onSitePauli hy u * M) * onSitePauli hx v := by
            simp only [Matrix.mul_assoc]

/-- Sequential single-site twirl over a list of sites `xs` inside `Λ`. -/
noncomputable def seqTwirl {d q : ℕ} {Λ : Finset (Site d)} :
    List (Site d) → Op d q Λ → Op d q Λ
  | [], M => M
  | x :: xs, M => twirlOp ({x} : Finset (Site d)) (seqTwirl xs M)

lemma seqTwirl_comm_onSitePauli {d q : ℕ} {Λ : Finset (Site d)} :
    ∀ (xs : List (Site d)) (_hxs : ∀ x ∈ xs, x ∈ Λ) {y : Site d} (hy : y ∈ Λ)
      (_hyxs : y ∉ xs) (u : Fin (4 ^ q)) (M : Op d q Λ),
      seqTwirl xs M * onSitePauli hy u - onSitePauli hy u * seqTwirl xs M =
      seqTwirl xs (M * onSitePauli hy u - onSitePauli hy u * M)
  | [], _, _, _, _, _, _ => rfl
  | x :: xs, hxs, y, hy, hyxs, u, M => by
    have hx : x ∈ Λ := hxs x (List.mem_cons_self ..)
    have hxs' : ∀ z ∈ xs, z ∈ Λ := fun z hz => hxs z (List.mem_cons_of_mem x hz)
    have hxy : x ≠ y := fun h => hyxs (h ▸ List.mem_cons_self ..)
    have hyxs' : y ∉ xs := fun h => hyxs (List.mem_cons_of_mem x h)
    dsimp only [seqTwirl]
    rw [twirlOp_singleton_comm_onSitePauli hx hy hxy u (seqTwirl xs M),
      seqTwirl_comm_onSitePauli xs hxs' hy hyxs' u M]

lemma opNorm_seqTwirl_le {d q : ℕ} {Λ : Finset (Site d)} :
    ∀ (xs : List (Site d)) (_hxs : ∀ x ∈ xs, x ∈ Λ) (M : Op d q Λ),
      opNorm (seqTwirl xs M) ≤ opNorm M
  | [], _, _ => le_rfl
  | x :: xs, hxs, M => by
    have hx : x ∈ Λ := hxs x (List.mem_cons_self ..)
    have hxs' : ∀ z ∈ xs, z ∈ Λ := fun z hz => hxs z (List.mem_cons_of_mem x hz)
    exact le_trans (opNorm_twirlOp_singleton_le hx _) (opNorm_seqTwirl_le xs hxs' M)

lemma seqTwirl_mem_support_off {d q : ℕ} {Λ : Finset (Site d)} :
    ∀ (xs : List (Site d)) (_hxs : ∀ x ∈ xs, x ∈ Λ) (M : Op d q Λ),
      ∃ N : Op d q (Λ \ xs.toFinset),
        seqTwirl xs M = embedOp Finset.sdiff_subset N
  | [], _, M => by
    refine ⟨Matrix.of fun a b => M (fun i => a ⟨i.1, by simp [i.2]⟩)
      (fun i => b ⟨i.1, by simp [i.2]⟩), ?_⟩
    ext a b
    simp only [seqTwirl, embedOp, Matrix.of_apply, List.toFinset_nil, Finset.sdiff_empty]
    rw [ite_eq_left_iff.mpr fun hn => absurd (fun i hi => absurd i.2 hi) hn]
    rfl
  | x :: xs, hxs, M => by
    have hx : x ∈ Λ := hxs x (List.mem_cons_self ..)
    have hxs' : ∀ z ∈ xs, z ∈ Λ := fun z hz => hxs z (List.mem_cons_of_mem x hz)
    obtain ⟨N, hN⟩ := seqTwirl_mem_support_off xs hxs' M
    dsimp only [seqTwirl]
    rw [hN]
    -- `twirlOp {x} (embedOp _ N)` is supported on `Λ \ (insert x xs.toFinset)`
    let S' : Finset (Site d) := Λ \ (x :: xs).toFinset
    have hS'sub : S' ⊆ Λ \ {x} := by
      intro z hz
      rw [Finset.mem_sdiff] at hz ⊢
      refine ⟨hz.1, ?_⟩
      intro hzx
      exact hz.2 (by simp [Finset.mem_singleton.mp hzx])
    -- Check that `twirlOp {x} (embedOp _ N)` equals `embedOp Finset.sdiff_subset N'` where `N'` is its restriction to `S'`
    let N' : Op d q S' := Matrix.of fun a b =>
      twirlOp ({x} : Finset (Site d)) (embedOp Finset.sdiff_subset N)
        (fun i => if hi : i.1 ∈ S' then a ⟨i.1, hi⟩ else ⟨0, by positivity⟩)
        (fun i => if hi : i.1 ∈ S' then b ⟨i.1, hi⟩ else ⟨0, by positivity⟩)
    refine ⟨N', ?_⟩
    -- Prove entrywise equality using the Pauli-average formula on `embedOp _ N`!
    have hzero : ∀ (a b : Config d q Λ), (∃ i : Λ, i.1 ∉ S' ∧ a i ≠ b i) →
        twirlOp ({x} : Finset (Site d)) (embedOp Finset.sdiff_subset N) a b = 0 := by
      rintro a b ⟨i₀, hi₀, hne⟩
      by_cases hi₀x : i₀.1 = x
      · -- Entry vanishes because `twirlOp {x}` requires `a x = b x`
        have hix : i₀ = ⟨x, hx⟩ := Subtype.ext hi₀x
        subst hix
        rw [twirlOp]
        simp only [embedOp, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        have hnot : ¬ ∀ i : Λ, i.1 ∉ Λ \ {x} → a i = b i := by
          intro hall; exact hne (hall ⟨x, hx⟩ (by simp))
        rw [ite_eq_right_iff.mpr fun hn => absurd hn hnot, mul_zero]
      · -- `i₀.1 ∈ xs.toFinset` and `i₀.1 ≠ x`, so every term in Pauli avg at `x` vanishes!
        have hi₀xs : i₀.1 ∈ xs.toFinset := by
          by_contra hnot
          apply hi₀
          simp [S', Finset.mem_sdiff, i₀.2, hi₀x, hnot]
        rw [twirlOp_singleton_eq_pauli_avg hx]
        simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
        rw [Finset.sum_eq_zero]
        · simp
        · intro u _
          simp only [Matrix.mul_apply, onSitePauli, embedOp, Matrix.of_apply]
          apply Finset.sum_eq_zero; intro c' _
          rw [Finset.sum_mul]
          apply Finset.sum_eq_zero; intro c _
          by_cases h1 : ∀ i : Λ, i.1 ≠ x → a i = c i
          · by_cases h2 : ∀ i : Λ, i.1 ∉ Λ \ xs.toFinset → c i = c' i
            · by_cases h3 : ∀ i : Λ, i.1 ≠ x → c' i = b i
              · exfalso
                have hc1 : a i₀ = c i₀ := h1 i₀ hi₀x
                have hc2 : c i₀ = c' i₀ := h2 i₀ (by simp [Finset.mem_sdiff, hi₀xs])
                have hc3 : c' i₀ = b i₀ := h3 i₀ hi₀x
                exact hne (hc1.trans (hc2.trans hc3))
              · rw [ite_eq_right_iff.mpr fun hn => absurd hn h3, mul_zero]
            · rw [ite_eq_right_iff.mpr fun hn => absurd hn h2, mul_zero, zero_mul]
          · rw [ite_eq_right_iff.mpr fun hn => absurd hn h1, zero_mul, zero_mul]
    have hdiag : ∀ (a b : Config d q Λ), (∀ i : Λ, i.1 ∉ S' → a i = b i) →
        twirlOp ({x} : Finset (Site d)) (embedOp Finset.sdiff_subset N) a b =
        twirlOp ({x} : Finset (Site d)) (embedOp Finset.sdiff_subset N)
          (fun i => if hi : i.1 ∈ S' then a i else ⟨0, by positivity⟩)
          (fun i => if hi : i.1 ∈ S' then b i else ⟨0, by positivity⟩) := by
      intro a b hall
      let a' : Config d q Λ := fun i => if hi : i.1 ∈ S' then a i else ⟨0, by positivity⟩
      let b' : Config d q Λ := fun i => if hi : i.1 ∈ S' then b i else ⟨0, by positivity⟩
      have haxbx : a ⟨x, hx⟩ = b ⟨x, hx⟩ := hall ⟨x, hx⟩ (by simp [S'])
      have ha'x : a' ⟨x, hx⟩ = b' ⟨x, hx⟩ := by simp [a', b', S']
      have hinter : Λ ∩ {x} = {x} := Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hx)
      have hcond_eq : ∀ g₁ g₂ : Config d q Λ,
          (∀ i : Λ, i.1 ∉ Λ \ {x} → g₁ i = g₂ i) ↔ g₁ ⟨x, hx⟩ = g₂ ⟨x, hx⟩ := fun g₁ g₂ => by
        constructor
        · intro h; exact h ⟨x, hx⟩ (by simp)
        · intro h i hi
          have hix : i = ⟨x, hx⟩ := by
            apply Subtype.ext
            by_contra hne; exact hi (Finset.mem_sdiff.mpr ⟨i.2, by simp [hne]⟩)
          rwa [hix]
      simp only [twirlOp, hinter, Finset.card_singleton, mul_one, embedOp, partialTrace,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      rw [ite_eq_left_iff.mpr fun hn => absurd ((hcond_eq a b).mpr haxbx) hn,
        ite_eq_left_iff.mpr fun hn => absurd ((hcond_eq a' b').mpr ha'x) hn]
      congr 1
      apply Finset.sum_congr rfl; intro c _
      -- Compare `embedOp (Λ \ xs.toFinset) N (mergeConfig _ c) (mergeConfig _ c)`
      have hagree1 : ∀ i : Λ, i.1 ∉ Λ \ xs.toFinset →
          mergeConfig (fun z : ↥(Λ \ {x}) => a ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩) c i =
          mergeConfig (fun z : ↥(Λ \ {x}) => b ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩) c i := by
        intro i hi
        dsimp only [mergeConfig]
        split_ifs with hix
        · have hiS' : i.1 ∉ S' := by
            intro hmem; apply hi
            exact Finset.mem_sdiff.mpr ⟨i.2, fun hxs_m =>
              (Finset.mem_sdiff.mp hmem).2 (by simp [hxs_m])⟩
          exact hall i hiS'
        · rfl
      have hagree2 : ∀ i : Λ, i.1 ∉ Λ \ xs.toFinset →
          mergeConfig (fun z : ↥(Λ \ {x}) => a' ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩) c i =
          mergeConfig (fun z : ↥(Λ \ {x}) => b' ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩) c i := by
        intro i hi
        dsimp only [mergeConfig]
        split_ifs with hix
        · have hiS' : i.1 ∉ S' := by
            intro hmem; apply hi
            exact Finset.mem_sdiff.mpr ⟨i.2, fun hxs_m =>
              (Finset.mem_sdiff.mp hmem).2 (by simp [hxs_m])⟩
          simp [a', b', hiS']
        · rfl
      rw [ite_eq_left_iff.mpr fun hn => absurd hagree1 hn,
        ite_eq_left_iff.mpr fun hn => absurd hagree2 hn]
      congr 1
      · funext z
        dsimp only [mergeConfig]
        by_cases hzx : z.1 ∈ Λ \ {x}
        · have hzS' : z.1 ∈ S' := by
            have hz1 := Finset.mem_sdiff.mp z.2
            have hz2 := Finset.mem_sdiff.mp hzx
            exact Finset.mem_sdiff.mpr ⟨hz1.1, by simp [hz1.2, Finset.mem_singleton.not.mp hz2.2]⟩
          simp [hzx, hzS']
        · simp [hzx]
      · funext z
        dsimp only [mergeConfig]
        by_cases hzx : z.1 ∈ Λ \ {x}
        · have hzS' : z.1 ∈ S' := by
            have hz1 := Finset.mem_sdiff.mp z.2
            have hz2 := Finset.mem_sdiff.mp hzx
            exact Finset.mem_sdiff.mpr ⟨hz1.1, by simp [hz1.2, Finset.mem_singleton.not.mp hz2.2]⟩
          simp [hzx, hzS']
        · simp [hzx]
    ext a b
    simp only [embedOp, N', Matrix.of_apply]
    by_cases hall : ∀ i : Λ, i.1 ∉ S' → a i = b i
    · rw [ite_eq_left_iff.mpr fun hn => absurd hall hn]
      exact hdiag a b hall
    · rw [ite_eq_right_iff.mpr fun hn => absurd hn hall]
      push Not at hall
      exact hzero a b hall

/-- Telescoping norm bound for `A - seqTwirl xs A` along a `Nodup` list of sites `xs` in `Λ`. -/
lemma opNorm_sub_seqTwirl_le {d q : ℕ} {Λ : Finset (Site d)} :
    ∀ (xs : List (Site d)) (_hnodup : xs.Nodup) (hxs : ∀ x ∈ xs, x ∈ Λ) (A : Op d q Λ),
      opNorm (A - seqTwirl xs A) ≤
        ∑ x ∈ xs.toFinset.attach,
          ((4 : ℝ) ^ q)⁻¹ * ∑ u : Fin (4 ^ q),
            opNorm (A * onSitePauli (hxs x.1 (List.mem_toFinset.mp x.2)) u -
              onSitePauli (hxs x.1 (List.mem_toFinset.mp x.2)) u * A)
  | [], _, _, A => by
    simp [seqTwirl, opNorm]
  | x :: xs, hnodup, hxs, A => by
    have hx : x ∈ Λ := hxs x (List.mem_cons_self ..)
    have hxs' : ∀ z ∈ xs, z ∈ Λ := fun z hz => hxs z (List.mem_cons_of_mem x hz)
    have hxnot : x ∉ xs := (List.nodup_cons.mp hnodup).1
    have hnodup' : xs.Nodup := (List.nodup_cons.mp hnodup).2
    have hih := opNorm_sub_seqTwirl_le xs hnodup' hxs' A
    have hstep : opNorm (seqTwirl xs A - twirlOp ({x} : Finset (Site d)) (seqTwirl xs A)) ≤
        ((4 : ℝ) ^ q)⁻¹ * ∑ u : Fin (4 ^ q),
          opNorm (A * onSitePauli hx u - onSitePauli hx u * A) := by
      calc opNorm (seqTwirl xs A - twirlOp ({x} : Finset (Site d)) (seqTwirl xs A))
          ≤ ((4 : ℝ) ^ q)⁻¹ * ∑ u : Fin (4 ^ q),
              opNorm (seqTwirl xs A * onSitePauli hx u - onSitePauli hx u * seqTwirl xs A) :=
            opNorm_sub_twirlOp_singleton_le hx (seqTwirl xs A)
        _ ≤ ((4 : ℝ) ^ q)⁻¹ * ∑ u : Fin (4 ^ q),
              opNorm (A * onSitePauli hx u - onSitePauli hx u * A) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Finset.sum_le_sum; intro u _
            rw [seqTwirl_comm_onSitePauli xs hxs' hx hxnot u A]
            exact opNorm_seqTwirl_le xs hxs' _
    have htri : opNorm (A - seqTwirl (x :: xs) A) ≤
        opNorm (A - seqTwirl xs A) +
        opNorm (seqTwirl xs A - twirlOp ({x} : Finset (Site d)) (seqTwirl xs A)) := by
      have heq : A - seqTwirl (x :: xs) A =
          (A - seqTwirl xs A) + (seqTwirl xs A - twirlOp ({x} : Finset (Site d)) (seqTwirl xs A)) := by
        dsimp only [seqTwirl]; abel
      rw [heq]; exact opNorm_add_le _ _
    -- Rewrite the RHS sum over `(x :: xs).toFinset.attach` as `x`-term + `xs.toFinset.attach`
    have hsum_eq :
        ∑ z ∈ (x :: xs).toFinset.attach,
          ((4 : ℝ) ^ q)⁻¹ * ∑ u : Fin (4 ^ q),
            opNorm (A * onSitePauli (hxs z.1 (List.mem_toFinset.mp z.2)) u -
              onSitePauli (hxs z.1 (List.mem_toFinset.mp z.2)) u * A) =
        ((4 : ℝ) ^ q)⁻¹ * ∑ u : Fin (4 ^ q),
          opNorm (A * onSitePauli hx u - onSitePauli hx u * A) +
        ∑ z ∈ xs.toFinset.attach,
          ((4 : ℝ) ^ q)⁻¹ * ∑ u : Fin (4 ^ q),
            opNorm (A * onSitePauli (hxs' z.1 (List.mem_toFinset.mp z.2)) u -
              onSitePauli (hxs' z.1 (List.mem_toFinset.mp z.2)) u * A) := by
      let f : Site d → ℝ := fun z =>
        if hz : z ∈ Λ then
          ((4 : ℝ) ^ q)⁻¹ * ∑ u : Fin (4 ^ q),
            opNorm (A * onSitePauli hz u - onSitePauli hz u * A)
        else 0
      have hL : ∑ z ∈ (x :: xs).toFinset.attach,
          ((4 : ℝ) ^ q)⁻¹ * ∑ u : Fin (4 ^ q),
            opNorm (A * onSitePauli (hxs z.1 (List.mem_toFinset.mp z.2)) u -
              onSitePauli (hxs z.1 (List.mem_toFinset.mp z.2)) u * A) =
          ∑ z ∈ (x :: xs).toFinset, f z := by
        rw [← Finset.sum_attach (s := (x :: xs).toFinset) (f := f)]
        apply Finset.sum_congr rfl; intro z _
        dsimp only [f]; split_ifs with h
        · rfl
        · exact absurd (hxs z.1 (List.mem_toFinset.mp z.2)) h
      have hR : ∑ z ∈ xs.toFinset.attach,
          ((4 : ℝ) ^ q)⁻¹ * ∑ u : Fin (4 ^ q),
            opNorm (A * onSitePauli (hxs' z.1 (List.mem_toFinset.mp z.2)) u -
              onSitePauli (hxs' z.1 (List.mem_toFinset.mp z.2)) u * A) =
          ∑ z ∈ xs.toFinset, f z := by
        rw [← Finset.sum_attach (s := xs.toFinset) (f := f)]
        apply Finset.sum_congr rfl; intro z _
        dsimp only [f]; split_ifs with h
        · rfl
        · exact absurd (hxs' z.1 (List.mem_toFinset.mp z.2)) h
      rw [hL, hR, List.toFinset_cons, Finset.sum_insert (by simpa using hxnot)]
      dsimp only [f]; split_ifs
      rfl
    linarith

/-- **Multi-site commutator bound via Pauli-twirl telescoping:**
for ANY `Z ⊆ Λ`, `M : Op d q Z`, and `A : Op d q Λ`,
`‖[embedOp hZ M, A]‖ ≤ 2 ‖M‖ ∑_{z ∈ Z} (4^q)⁻¹ ∑_u ‖[A, onSitePauli z u]‖`. -/
theorem opNorm_comm_embedOp_le_sum_pauli {d q : ℕ} {Z Λ : Finset (Site d)}
    (hZ : Z ⊆ Λ) (M : Op d q Z) (A : Op d q Λ) :
    opNorm (embedOp hZ M * A - A * embedOp hZ M) ≤
      2 * opNorm M * ∑ z ∈ Z.attach,
        ((4 : ℝ) ^ q)⁻¹ * ∑ u : Fin (4 ^ q),
          opNorm (A * onSitePauli (hZ z.2) u - onSitePauli (hZ z.2) u * A) := by
  let xs := Z.toList
  have hnodup : xs.Nodup := Finset.nodup_toList Z
  have htoFin : xs.toFinset = Z := by ext z; simp [xs]
  have hxs : ∀ x ∈ xs, x ∈ Λ := fun x hx => hZ (Finset.mem_toList.mp hx)
  obtain ⟨N, hN⟩ := seqTwirl_mem_support_off xs hxs A
  have hDisj : Disjoint Z (Λ \ xs.toFinset) := by
    rw [htoFin]; exact Finset.disjoint_sdiff
  have hcomm : embedOp hZ M * seqTwirl xs A = seqTwirl xs A * embedOp hZ M := by
    rw [hN]; exact embedOp_comm_of_disjoint hZ Finset.sdiff_subset hDisj M N
  have hdiff : embedOp hZ M * A - A * embedOp hZ M =
      embedOp hZ M * (A - seqTwirl xs A) - (A - seqTwirl xs A) * embedOp hZ M := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hcomm]; abel
  have hle : opNorm (embedOp hZ M * A - A * embedOp hZ M) ≤
      2 * opNorm M * opNorm (A - seqTwirl xs A) := by
    rw [hdiff]
    have hM := opNorm_embedOp_le hZ M
    calc opNorm (embedOp hZ M * (A - seqTwirl xs A) - (A - seqTwirl xs A) * embedOp hZ M)
        ≤ opNorm (embedOp hZ M * (A - seqTwirl xs A)) +
          opNorm ((A - seqTwirl xs A) * embedOp hZ M) := opNorm_sub_le _ _
      _ ≤ opNorm (embedOp hZ M) * opNorm (A - seqTwirl xs A) +
          opNorm (A - seqTwirl xs A) * opNorm (embedOp hZ M) :=
          add_le_add (opNorm_mul_le _ _) (opNorm_mul_le _ _)
      _ ≤ opNorm M * opNorm (A - seqTwirl xs A) +
          opNorm (A - seqTwirl xs A) * opNorm M :=
          add_le_add (mul_le_mul_of_nonneg_right hM (opNorm_nonneg _))
            (mul_le_mul_of_nonneg_left hM (opNorm_nonneg _))
      _ = 2 * opNorm M * opNorm (A - seqTwirl xs A) := by ring
  have hsum := opNorm_sub_seqTwirl_le xs hnodup hxs A
  have hsum_eq :
      ∑ x ∈ xs.toFinset.attach,
        ((4 : ℝ) ^ q)⁻¹ * ∑ u : Fin (4 ^ q),
          opNorm (A * onSitePauli (hxs x.1 (List.mem_toFinset.mp x.2)) u -
            onSitePauli (hxs x.1 (List.mem_toFinset.mp x.2)) u * A) =
      ∑ z ∈ Z.attach,
        ((4 : ℝ) ^ q)⁻¹ * ∑ u : Fin (4 ^ q),
          opNorm (A * onSitePauli (hZ z.2) u - onSitePauli (hZ z.2) u * A) := by
    let f : Site d → ℝ := fun z =>
      if hz : z ∈ Λ then
        ((4 : ℝ) ^ q)⁻¹ * ∑ u : Fin (4 ^ q),
          opNorm (A * onSitePauli hz u - onSitePauli hz u * A)
      else 0
    have h1 : ∑ x ∈ xs.toFinset.attach,
        ((4 : ℝ) ^ q)⁻¹ * ∑ u : Fin (4 ^ q),
          opNorm (A * onSitePauli (hxs x.1 (List.mem_toFinset.mp x.2)) u -
            onSitePauli (hxs x.1 (List.mem_toFinset.mp x.2)) u * A) =
        ∑ z ∈ xs.toFinset, f z := by
      rw [← Finset.sum_attach (s := xs.toFinset) (f := f)]
      apply Finset.sum_congr rfl; intro x _
      dsimp only [f]; split_ifs with h
      · rfl
      · exact absurd (hxs x.1 (List.mem_toFinset.mp x.2)) h
    have h2 : ∑ z ∈ Z.attach,
        ((4 : ℝ) ^ q)⁻¹ * ∑ u : Fin (4 ^ q),
          opNorm (A * onSitePauli (hZ z.2) u - onSitePauli (hZ z.2) u * A) =
        ∑ z ∈ Z, f z := by
      rw [← Finset.sum_attach (s := Z) (f := f)]
      apply Finset.sum_congr rfl; intro z _
      dsimp only [f]; split_ifs with h
      · rfl
      · exact absurd (hZ z.2) h
    rw [h1, h2, htoFin]
  rw [hsum_eq] at hsum
  exact le_trans hle (mul_le_mul_of_nonneg_left hsum (by linarith [opNorm_nonneg M]))

end PauliBasics

end QuantumThermalization
