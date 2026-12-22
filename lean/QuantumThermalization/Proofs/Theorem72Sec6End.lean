-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Core.FactPackages
public import QuantumThermalization.Proofs.Theorem72
public import QuantumThermalization.Proofs.Theorem72Assembly
public import QuantumThermalization.Proofs.PauliTwirl
import QuantumThermalization.Proofs.LatticeCore
import QuantumThermalization.Proofs.SpinAlgebraProps
import QuantumThermalization.Proofs.GibbsBounds
import QuantumThermalization.Proofs.MatrixTraceProps
import QuantumThermalization.Proofs.SitewiseWiring
import QuantumThermalization.Proofs.SuperOpNorms
import QuantumThermalization.Proofs.SuperTwirl
import QuantumThermalization.Proofs.ExteriorCut
import QuantumThermalization.Proofs.SemigroupDuhamel
import QuantumThermalization.Proofs.Lemma12

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 7.2 Section 6 Completion: Uniform Local Second-Transport Generator

Proves `second_transport_local_generator_exists`: given `Fam, LR, FA, CDL` and the locked
`Lemma 7.1` input `hLem71`, produces uniform `(C_g, c_g, θ_g, C_p, c_p, θ_p)` such that for
every `(I, Λ)` in `Fam`, nonempty subregion `A ⊆ Λ`, and `z ∈ A`, setting
`I_A := restrictInteraction I A` and `D_Λ s := partialInsertionHam I_A Λ z s`, there exist
`W, f, P : ℝ → Op d q Λ` with:
- `W s` skew-Hermitian, `f s` and `P s` Hermitian, `f s = -(1/2) • adFunc (D_Λ s) sechFn (P s)`;
- uniform `opNorm (P s) ≤ C_p` and stretched-exponential ball approximants on `ball Λ z R`;
- `G s := secondTransportGen (D_Λ s) (W s) (f s)` satisfies every hypothesis of
  `unitary_ode_path_Icc` (continuity, `gibbsPurif` derivative, Hermiticity preservation,
  skew-adjointness, and continuous skew-adjoint ball approximants `Gr` on `ball Λ z r`
  with HS error `≤ C_g * exp(-c_g * r ^ θ_g)`).
-/

public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

section SecondTransportSec6End

/-! #### 1. Exponential shell sums & `SuperOpSupportedIn` algebra -/

lemma shell_sum_exp_dist_le (d : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C_sh : ℝ, 0 < C_sh ∧
      (∀ (A : Finset (Site d)) (z : Site d) (R₀ : ℕ),
        ∑ x ∈ A, Real.exp (-c * ((l1Dist x z - R₀ : ℕ) : ℝ)) ≤
          C_sh * ((2 * R₀ + 3 : ℝ) ^ d)) ∧
      (∀ (A : Finset (Site d)) (z : Site d) (R₁ R₂ : ℕ), R₁ ≤ R₂ →
        ∑ x ∈ A \ ball A z R₂, Real.exp (-c * ((l1Dist x z - R₁ : ℕ) : ℝ)) ≤
          C_sh * ((2 * R₂ + 3 : ℝ) ^ d) * Real.exp (-c * ((R₂ - R₁ : ℕ) : ℝ))) := by
  have hsumm : Summable (fun m : ℕ => ((1 + (m : ℝ)) ^ d) * Real.exp (-c * (m : ℝ))) := by
    simpa [Real.rpow_natCast, Real.rpow_one] using summable_rpow_mul_exp_neg_rpow (p := (d : ℝ)) hc one_pos
  let S : ℝ := ∑' m : ℕ, ((1 + (m : ℝ)) ^ d) * Real.exp (-c * (m : ℝ))
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ => by positivity
  let C_sh : ℝ := S + 1
  have hpart1 : ∀ (A : Finset (Site d)) (z : Site d) (R₀ : ℕ),
      ∑ x ∈ A, Real.exp (-c * ((l1Dist x z - R₀ : ℕ) : ℝ)) ≤
        C_sh * ((2 * R₀ + 3 : ℝ) ^ d) := fun A z R₀ => by
    let M : ℕ := A.sup (fun x => l1Dist x z - R₀)
    have hfib : ∑ x ∈ A, Real.exp (-c * ((l1Dist x z - R₀ : ℕ) : ℝ)) =
        ∑ m ∈ Finset.range (M + 1),
          ((A.filter (fun x => l1Dist x z - R₀ = m)).card : ℝ) * Real.exp (-c * (m : ℝ)) := by
      have h1 := (Finset.sum_fiberwise_of_maps_to (s := A) (t := Finset.range (M + 1))
        (g := fun x => l1Dist x z - R₀)
        (f := fun x => Real.exp (-c * ((l1Dist x z - R₀ : ℕ) : ℝ)))
        (fun x hx => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun x => l1Dist x z - R₀) hx)))).symm
      rw [h1]
      apply Finset.sum_congr rfl; intro m _
      have h2 : ∑ x ∈ A.filter (fun x => l1Dist x z - R₀ = m), Real.exp (-c * ((l1Dist x z - R₀ : ℕ) : ℝ)) =
          ∑ _x ∈ A.filter (fun x => l1Dist x z - R₀ = m), Real.exp (-c * (m : ℝ)) :=
        Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
      rw [h2, Finset.sum_const, nsmul_eq_mul]
    rw [hfib]
    have hcard : ∀ m : ℕ, ((A.filter (fun x => l1Dist x z - R₀ = m)).card : ℝ) ≤
        ((2 * R₀ + 3 : ℝ) ^ d) * ((1 + (m : ℝ)) ^ d) := fun m => by
      have hsub : A.filter (fun x => l1Dist x z - R₀ = m) ⊆ ball A z (R₀ + m) := by
        intro x hx
        have hxA := (Finset.mem_filter.mp hx).1
        have hxm := (Finset.mem_filter.mp hx).2
        refine Finset.mem_filter.mpr ⟨hxA, ?_⟩
        rw [(proof_core_lattice_and_coloring.1 d z x x).2.1]
        omega
      have hc1 : (A.filter (fun x => l1Dist x z - R₀ = m)).card ≤ (2 * (R₀ + m) + 1) ^ d :=
        le_trans (Finset.card_le_card hsub) (proof_core_lattice_and_coloring.2.2.1 d A z (R₀ + m))
      have hc1R : ((A.filter (fun x => l1Dist x z - R₀ = m)).card : ℝ) ≤ ((2 * (R₀ + m) + 1 : ℝ) ^ d) := by
        exact_mod_cast hc1
      have hbase : (2 * (R₀ + m) + 1 : ℝ) ≤ (2 * R₀ + 3 : ℝ) * (1 + (m : ℝ)) := by
        have hR : (0 : ℝ) ≤ (R₀ : ℝ) := Nat.cast_nonneg _
        have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
        nlinarith
      calc ((A.filter (fun x => l1Dist x z - R₀ = m)).card : ℝ)
          ≤ ((2 * (R₀ + m) + 1 : ℝ) ^ d) := hc1R
        _ ≤ ((2 * R₀ + 3 : ℝ) * (1 + (m : ℝ))) ^ d := pow_le_pow_left₀ (by positivity) hbase d
        _ = ((2 * R₀ + 3 : ℝ) ^ d) * ((1 + (m : ℝ)) ^ d) := mul_pow _ _ d
    calc ∑ m ∈ Finset.range (M + 1),
            ((A.filter (fun x => l1Dist x z - R₀ = m)).card : ℝ) * Real.exp (-c * (m : ℝ))
        ≤ ∑ m ∈ Finset.range (M + 1),
            (((2 * R₀ + 3 : ℝ) ^ d) * ((1 + (m : ℝ)) ^ d)) * Real.exp (-c * (m : ℝ)) :=
          Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (hcard m) (Real.exp_pos _).le
      _ = ((2 * R₀ + 3 : ℝ) ^ d) * ∑ m ∈ Finset.range (M + 1),
            ((1 + (m : ℝ)) ^ d) * Real.exp (-c * (m : ℝ)) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
      _ ≤ ((2 * R₀ + 3 : ℝ) ^ d) * S :=
          mul_le_mul_of_nonneg_left (hsumm.sum_le_tsum (Finset.range (M + 1)) fun _ _ => by positivity) (by positivity)
      _ ≤ C_sh * ((2 * R₀ + 3 : ℝ) ^ d) := by
          dsimp only [C_sh]; nlinarith [show (0 : ℝ) ≤ (2 * R₀ + 3 : ℝ) ^ d by positivity]
  refine ⟨C_sh, by positivity, hpart1, fun A z R₁ R₂ hR => ?_⟩
  have hterm : ∀ x ∈ A \ ball A z R₂,
      Real.exp (-c * ((l1Dist x z - R₁ : ℕ) : ℝ)) =
        Real.exp (-c * ((l1Dist x z - R₂ : ℕ) : ℝ)) * Real.exp (-c * ((R₂ - R₁ : ℕ) : ℝ)) := fun x hx => by
    have hxA := (Finset.mem_sdiff.mp hx).1
    have hxnot := (Finset.mem_sdiff.mp hx).2
    have hgt : R₂ < l1Dist x z := by
      by_contra hle; push_neg at hle
      apply hxnot; refine Finset.mem_filter.mpr ⟨hxA, ?_⟩
      rwa [(proof_core_lattice_and_coloring.1 d z x x).2.1]
    have hnat : l1Dist x z - R₁ = (l1Dist x z - R₂) + (R₂ - R₁) := by omega
    rw [hnat, Nat.cast_add, mul_add, Real.exp_add]
  calc ∑ x ∈ A \ ball A z R₂, Real.exp (-c * ((l1Dist x z - R₁ : ℕ) : ℝ))
      = (∑ x ∈ A \ ball A z R₂, Real.exp (-c * ((l1Dist x z - R₂ : ℕ) : ℝ))) *
          Real.exp (-c * ((R₂ - R₁ : ℕ) : ℝ)) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl hterm
    _ ≤ (∑ x ∈ A, Real.exp (-c * ((l1Dist x z - R₂ : ℕ) : ℝ))) *
          Real.exp (-c * ((R₂ - R₁ : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => (Real.exp_pos _).le)
          (Real.exp_pos _).le
    _ ≤ (C_sh * ((2 * R₂ + 3 : ℝ) ^ d)) * Real.exp (-c * ((R₂ - R₁ : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (hpart1 A z R₂) (Real.exp_pos _).le

lemma superOpSupportedIn_add_t72 {d q : ℕ} {S Λ : Finset (Site d)} (hS : S ⊆ Λ)
    {Φ₁ Φ₂ : SuperOp d q Λ} (h₁ : SuperOpSupportedIn S hS Φ₁) (h₂ : SuperOpSupportedIn S hS Φ₂) :
    SuperOpSupportedIn S hS (Φ₁ + Φ₂) := by
  obtain ⟨Φ₁₀, hΦ₁₀⟩ := h₁; obtain ⟨Φ₂₀, hΦ₂₀⟩ := h₂
  refine ⟨Φ₁₀ + Φ₂₀, fun A B => ?_⟩
  simp only [LinearMap.add_apply, hΦ₁₀, hΦ₂₀, embedOp_add, Matrix.add_mul]

lemma superOpSupportedIn_neg_t72 {d q : ℕ} {S Λ : Finset (Site d)} (hS : S ⊆ Λ)
    {Φ : SuperOp d q Λ} (h : SuperOpSupportedIn S hS Φ) :
    SuperOpSupportedIn S hS (-Φ) := by
  simpa using superOpSupportedIn_sub_t72 hS (superOpSupportedIn_zero_t72 hS) h

lemma superOpSupportedIn_comp_t72 {d q : ℕ} {S Λ : Finset (Site d)} (hS : S ⊆ Λ)
    {Φ₁ Φ₂ : SuperOp d q Λ} (h₁ : SuperOpSupportedIn S hS Φ₁) (h₂ : SuperOpSupportedIn S hS Φ₂) :
    SuperOpSupportedIn S hS (Φ₁.comp Φ₂) := by
  obtain ⟨Φ₁₀, hΦ₁₀⟩ := h₁; obtain ⟨Φ₂₀, hΦ₂₀⟩ := h₂
  refine ⟨Φ₁₀.comp Φ₂₀, fun A B => ?_⟩
  simp only [LinearMap.comp_apply, hΦ₂₀, hΦ₁₀]

lemma superOpSupportedIn_sum_t72 {d q : ℕ} {S Λ : Finset (Site d)} (hS : S ⊆ Λ)
    {ι : Type*} (s : Finset ι) (Φ : ι → SuperOp d q Λ)
    (h : ∀ i ∈ s, SuperOpSupportedIn S hS (Φ i)) :
    SuperOpSupportedIn S hS (∑ i ∈ s, Φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using superOpSupportedIn_zero_t72 hS
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact superOpSupportedIn_add_t72 hS (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma superOpSupportedIn_commOp_t72 {d q : ℕ} {S Λ : Finset (Site d)} (hS : S ⊆ Λ)
    (W₀ : Op d q S) : SuperOpSupportedIn S hS (commOp (embedOp hS W₀)) := by
  refine ⟨commOp W₀, fun A B => ?_⟩
  have hc := embedOp_comm_of_disjoint hS Finset.sdiff_subset disjoint_sdiff_self_right W₀ B
  unfold commOp; simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [show embedOp hS (W₀ * A - A * W₀) = embedOp hS (W₀ * A) - embedOp hS (A * W₀) by
      rw [sub_eq_add_neg, embedOp_add,
        show embedOp hS (-(A * W₀)) = -embedOp hS (A * W₀) by simpa using embedOp_smul hS (-1 : ℂ) _,
        ← sub_eq_add_neg],
    embedOp_mul, embedOp_mul, Matrix.sub_mul, Matrix.mul_assoc (embedOp hS W₀),
    Matrix.mul_assoc (embedOp hS A), ← hc, ← Matrix.mul_assoc (embedOp hS A)]

lemma superOpSupportedIn_symMulOp_t72 {d q : ℕ} {S Λ : Finset (Site d)} (hS : S ⊆ Λ)
    (f₀ : Op d q S) : SuperOpSupportedIn S hS (symMulOp (embedOp hS f₀)) := by
  refine ⟨symMulOp f₀, fun A B => ?_⟩
  have hc := embedOp_comm_of_disjoint hS Finset.sdiff_subset disjoint_sdiff_self_right f₀ B
  unfold symMulOp; simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [embedOp_smul, embedOp_add, embedOp_mul, embedOp_mul, Matrix.smul_mul, Matrix.add_mul,
    Matrix.mul_assoc (embedOp hS f₀), Matrix.mul_assoc (embedOp hS A), ← hc, ← Matrix.mul_assoc (embedOp hS A)]

/-- If `f₀` is supported on `B₁` and `T` is supported on `B₂` with `Disjoint B₁ B₂`, then
`symMulOp (embedOp hB₁ f₀)` commutes with `T`. -/
lemma superOpSupportedIn_comm_symMulOp {d q : ℕ} {B₁ B₂ Λ : Finset (Site d)}
    (hB₁ : B₁ ⊆ Λ) (hB₂ : B₂ ⊆ Λ) (hdisj : Disjoint B₁ B₂)
    (f₀ : Op d q B₁) {T : SuperOp d q Λ} (hT : SuperOpSupportedIn B₂ hB₂ T) :
    (symMulOp (embedOp hB₁ f₀)).comp T = T.comp (symMulOp (embedOp hB₁ f₀)) := by
  obtain ⟨T₀, hT₀⟩ := hT
  have hB₁_c : B₁ ⊆ Λ \ B₂ := Finset.subset_sdiff.mpr ⟨hB₁, hdisj⟩
  let f_c : Op d q (Λ \ B₂) := embedOp hB₁_c f₀
  have hf_eq : embedOp hB₁ f₀ = embedOp Finset.sdiff_subset f_c :=
    embedOp_trans hB₁_c Finset.sdiff_subset f₀
  have hsym_prod : ∀ (M : Op d q B₂) (C : Op d q (Λ \ B₂)),
      symMulOp (embedOp hB₁ f₀) (embedOp hB₂ M * embedOp Finset.sdiff_subset C) =
        embedOp hB₂ M * embedOp Finset.sdiff_subset (symMulOp f_c C) := fun M C => by
    rw [hf_eq]
    have hc := embedOp_comm_of_disjoint hB₂ Finset.sdiff_subset disjoint_sdiff_self_right M f_c
    unfold symMulOp; simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [embedOp_smul, embedOp_add, embedOp_mul, embedOp_mul, Matrix.mul_smul, Matrix.mul_add]
    congr 1; congr 1
    · rw [← Matrix.mul_assoc, ← hc, Matrix.mul_assoc]
    · rw [Matrix.mul_assoc]
  have hprod : ∀ (A : Op d q B₂) (C : Op d q (Λ \ B₂)),
      ((symMulOp (embedOp hB₁ f₀)).comp T) (embedOp hB₂ A * embedOp Finset.sdiff_subset C) =
      (T.comp (symMulOp (embedOp hB₁ f₀))) (embedOp hB₂ A * embedOp Finset.sdiff_subset C) := fun A C => by
    simp only [LinearMap.comp_apply, hT₀, hsym_prod]
  have hsingle : ∀ (a b : Config d q Λ),
      Matrix.single a b (1 : ℂ) =
        embedOp hB₂ (Matrix.single (fun x : B₂ => a ⟨x.1, hB₂ x.2⟩) (fun x : B₂ => b ⟨x.1, hB₂ x.2⟩) (1 : ℂ)) *
        embedOp Finset.sdiff_subset
          (Matrix.single (fun y : ↥(Λ \ B₂) => a ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)
            (fun y : ↥(Λ \ B₂) => b ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) (1 : ℂ)) := fun a b => by
    ext r₁ r₂
    simp only [Matrix.single_apply, Matrix.mul_apply, embedOp, Matrix.of_apply]
    let c₀ : Config d q Λ := fun k => if k.1 ∈ B₂ then b k else a k
    rw [Finset.sum_eq_single c₀]
    · by_cases hr1 : r₁ = a
      · by_cases hr2 : r₂ = b
        · subst hr1; subst hr2
          have h1 : ∀ i : Λ, i.1 ∉ B₂ → r₁ i = c₀ i := fun i hi => by simp [c₀, hi]
          have h2 : ∀ i : Λ, i.1 ∉ Λ \ B₂ → c₀ i = r₂ i := fun i hi => by
            have hiB : i.1 ∈ B₂ := by by_contra hn; exact hi (Finset.mem_sdiff.mpr ⟨i.2, hn⟩)
            simp [c₀, hiB]
          have hc1 : (fun x : B₂ => c₀ ⟨x.1, hB₂ x.2⟩) = fun x => r₂ ⟨x.1, hB₂ x.2⟩ := by funext x; simp [c₀, x.2]
          have hc2 : (fun y : ↥(Λ \ B₂) => c₀ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) =
              fun y => r₁ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩ := by
            funext y; simp [c₀, (Finset.mem_sdiff.mp y.2).2]
          rw [ite_eq_left_iff.mpr fun h => absurd h1 h, ite_eq_left_iff.mpr fun h => absurd h2 h, hc1, hc2]
          simp
        · rw [ite_eq_right_iff.mpr fun h => absurd h.2.symm hr2]
          by_cases h1 : ∀ i : Λ, i.1 ∉ B₂ → r₁ i = c₀ i
          · by_cases h2 : ∀ i : Λ, i.1 ∉ Λ \ B₂ → c₀ i = r₂ i
            · rw [ite_eq_left_iff.mpr fun h => absurd h1 h, ite_eq_left_iff.mpr fun h => absurd h2 h]
              have hne : (fun y : ↥(Λ \ B₂) => b ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) ≠
                  (fun y : ↥(Λ \ B₂) => r₂ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) := by
                intro heq; apply hr2; funext k
                by_cases hk : k.1 ∈ B₂
                · have h' := h2 k fun hm => (Finset.mem_sdiff.mp hm).2 hk
                  simp only [c₀, hk, ↓reduceIte] at h'; exact h'.symm
                · exact (congr_fun heq ⟨k.1, Finset.mem_sdiff.mpr ⟨k.2, hk⟩⟩).symm
              simp [hne]
            · rw [ite_eq_right_iff.mpr fun h => absurd h h2, mul_zero]
          · rw [ite_eq_right_iff.mpr fun h => absurd h h1, zero_mul]
      · rw [ite_eq_right_iff.mpr fun h => absurd h.1.symm hr1]
        by_cases h1 : ∀ i : Λ, i.1 ∉ B₂ → r₁ i = c₀ i
        · rw [ite_eq_left_iff.mpr fun h => absurd h1 h]
          have hne : (fun x : B₂ => a ⟨x.1, hB₂ x.2⟩) ≠ (fun x : B₂ => r₁ ⟨x.1, hB₂ x.2⟩) := by
            intro heq; apply hr1; funext k
            by_cases hk : k.1 ∈ B₂
            · exact (congr_fun heq ⟨k.1, hk⟩).symm
            · have h' := h1 k hk; simp only [c₀, hk, ↓reduceIte] at h'; exact h'
          simp [hne]
        · rw [ite_eq_right_iff.mpr fun h => absurd h h1, zero_mul]
    · intro w _ hw
      by_cases h1 : ∀ i : Λ, i.1 ∉ B₂ → r₁ i = w i
      · by_cases h2 : ∀ i : Λ, i.1 ∉ Λ \ B₂ → w i = r₂ i
        · rw [ite_eq_left_iff.mpr fun h => absurd h1 h, ite_eq_left_iff.mpr fun h => absurd h2 h]
          by_cases hwb : (fun x : B₂ => b ⟨x.1, hB₂ x.2⟩) = (fun x => w ⟨x.1, hB₂ x.2⟩)
          · by_cases hwa : (fun y : ↥(Λ \ B₂) => a ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) =
                (fun y => w ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)
            · exfalso; apply hw; funext k; dsimp only [c₀]; split_ifs with hk
              · exact (congr_fun hwb ⟨k.1, hk⟩).symm
              · exact (congr_fun hwa ⟨k.1, Finset.mem_sdiff.mpr ⟨k.2, hk⟩⟩).symm
            · simp [hwa]
          · simp [hwb]
        · rw [ite_eq_right_iff.mpr fun h => absurd h h2, mul_zero]
      · rw [ite_eq_right_iff.mpr fun h => absurd h h1, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ c₀) hm
  ext Y r₁ r₂
  have hY : Y = ∑ a : Config d q Λ, ∑ b : Config d q Λ, Y a b • Matrix.single a b (1 : ℂ) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [hb]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    · intro a _ ha; apply Finset.sum_eq_zero; intro b _; simp [ha]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  conv_lhs => rw [hY]
  conv_rhs => rw [hY]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  congr 1
  exact congr_arg (fun M : Op d q Λ => M r₁ r₂) (by rw [hsingle a b]; exact hprod _ _)

/-! #### 2. `liftSuperOpT72` preservation properties -/

lemma liftSuperOpT72_embedOp {d q : ℕ} {A Λ : Finset (Site d)} (hA : A ⊆ Λ)
    (Φ₀ : SuperOp d q A) (M : Op d q A) :
    liftSuperOpT72 hA Φ₀ (embedOp hA M) = embedOp hA (Φ₀ M) := by
  ext i j
  simp only [liftSuperOpT72, LinearMap.coe_mk, AddHom.coe_mk, embedOp, Matrix.of_apply]
  by_cases hEq : ∀ k : Λ, k.1 ∉ A → i k = j k
  · rw [ite_eq_left_iff.mpr fun h => absurd hEq h]
    have hslice : (Matrix.of fun (a b : Config d q A) =>
        if ∀ k : Λ, k.1 ∉ A →
          mergeConfig a (fun y : ↥(Λ \ A) => i ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) k =
          mergeConfig b (fun y : ↥(Λ \ A) => j ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) k
        then M (fun x => mergeConfig a (fun y : ↥(Λ \ A) => i ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) ⟨x.1, hA x.2⟩)
               (fun x => mergeConfig b (fun y : ↥(Λ \ A) => j ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) ⟨x.1, hA x.2⟩)
        else 0) = M := by
      ext a b; simp only [Matrix.of_apply]
      have hall : ∀ k : Λ, k.1 ∉ A →
          mergeConfig a (fun y : ↥(Λ \ A) => i ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) k =
          mergeConfig b (fun y : ↥(Λ \ A) => j ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) k := fun k hk => by
        simp [mergeConfig, hk, hEq k hk]
      rw [ite_eq_left_iff.mpr fun h => absurd hall h]
      have ha : (fun x : A => mergeConfig a (fun y : ↥(Λ \ A) => i ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) ⟨x.1, hA x.2⟩) = a := by
        funext x; simp [mergeConfig, x.2]
      have hb : (fun x : A => mergeConfig b (fun y : ↥(Λ \ A) => j ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) ⟨x.1, hA x.2⟩) = b := by
        funext x; simp [mergeConfig, x.2]
      rw [ha, hb]
    rw [hslice]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hEq]
    have hslice0 : (Matrix.of fun (a b : Config d q A) =>
        if ∀ k : Λ, k.1 ∉ A →
          mergeConfig a (fun y : ↥(Λ \ A) => i ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) k =
          mergeConfig b (fun y : ↥(Λ \ A) => j ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) k
        then M (fun x => mergeConfig a (fun y : ↥(Λ \ A) => i ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) ⟨x.1, hA x.2⟩)
               (fun x => mergeConfig b (fun y : ↥(Λ \ A) => j ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) ⟨x.1, hA x.2⟩)
        else 0) = 0 := by
      ext a b; simp only [Matrix.of_apply, Matrix.zero_apply]
      have hnot : ¬ ∀ k : Λ, k.1 ∉ A →
          mergeConfig a (fun y : ↥(Λ \ A) => i ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) k =
          mergeConfig b (fun y : ↥(Λ \ A) => j ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) k := fun hall =>
        hEq fun k hk => by simpa [mergeConfig, hk] using hall k hk
      rw [ite_eq_right_iff.mpr fun h => absurd h hnot]
    rw [hslice0, map_zero, Matrix.zero_apply]

lemma liftSuperOpT72_sub {d q : ℕ} {A Λ : Finset (Site d)} (hA : A ⊆ Λ)
    (Φ₁ Φ₂ : SuperOp d q A) :
    liftSuperOpT72 hA (Φ₁ - Φ₂) = liftSuperOpT72 hA Φ₁ - liftSuperOpT72 hA Φ₂ := by
  ext M i j; simp [liftSuperOpT72]

lemma liftSuperOpT72_continuousOn {d q : ℕ} {A Λ : Finset (Site d)} (hA : A ⊆ Λ)
    {Φ : ℝ → SuperOp d q A} {S : Set ℝ}
    (hcont : ∀ X : Op d q A, ContinuousOn (fun s => Φ s X) S) (Y : Op d q Λ) :
    ContinuousOn (fun s => liftSuperOpT72 hA (Φ s) Y) S := by
  refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
  let slice : Op d q A := Matrix.of fun a b =>
    Y (mergeConfig a (fun y : ↥(Λ \ A) => i ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩))
      (mergeConfig b (fun y : ↥(Λ \ A) => j ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩))
  exact (continuousOn_pi.mp (continuousOn_pi.mp (hcont slice)
    (fun x => i ⟨x.1, hA x.2⟩))) (fun x => j ⟨x.1, hA x.2⟩)

lemma liftSuperOpT72_hsInner {d q : ℕ} {A Λ : Finset (Site d)} (hA : A ⊆ Λ)
    (Φ₀ : SuperOp d q A) (X Y : Op d q Λ) :
    hsInner (liftSuperOpT72 hA Φ₀ X) Y =
      ∑ c₁ : Config d q (Λ \ A), ∑ c₂ : Config d q (Λ \ A),
        hsInner (Φ₀ (Matrix.of fun a b => X (mergeConfig a c₁) (mergeConfig b c₂)))
          (Matrix.of fun a b => Y (mergeConfig a c₁) (mergeConfig b c₂)) := by
  unfold hsInner
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    liftSuperOpT72, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  let e : Config d q A × Config d q (Λ \ A) ≃ Config d q Λ :=
    { toFun := fun p => mergeConfig p.1 p.2
      invFun := fun i => (fun x => i ⟨x.1, hA x.2⟩, fun y => i ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)
      left_inv := fun ⟨a, c⟩ => Prod.ext (by funext x; simp [mergeConfig, x.2])
        (by funext y; simp [mergeConfig, (Finset.mem_sdiff.mp y.2).2])
      right_inv := fun i => by funext k; dsimp only [mergeConfig]; split_ifs with hk <;> rfl }
  have hsum_e : ∀ f : Config d q Λ → ℂ,
      ∑ i : Config d q Λ, f i = ∑ a : Config d q A, ∑ c : Config d q (Λ \ A), f (mergeConfig a c) := fun f => by
    rw [← e.sum_comp, Fintype.sum_prod_type]; rfl
  have hstep : ∑ i : Config d q Λ, ∑ j : Config d q Λ,
        star (Φ₀ (Matrix.of fun a b =>
          X (mergeConfig a (fun y => j ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩))
            (mergeConfig b (fun y => i ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)))
          (fun x => j ⟨x.1, hA x.2⟩) (fun x => i ⟨x.1, hA x.2⟩)) * Y j i =
      ∑ a : Config d q A, ∑ c₂ : Config d q (Λ \ A),
        ∑ b : Config d q A, ∑ c₁ : Config d q (Λ \ A),
          star (Φ₀ (Matrix.of fun a' b' => X (mergeConfig a' c₁) (mergeConfig b' c₂)) b a) *
            Y (mergeConfig b c₁) (mergeConfig a c₂) := by
    rw [hsum_e]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro c₂ _
    rw [hsum_e]
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c₁ _
    have ha : (fun x : A => mergeConfig a c₂ ⟨x.1, hA x.2⟩) = a := by funext x; simp [mergeConfig, x.2]
    have hb : (fun x : A => mergeConfig b c₁ ⟨x.1, hA x.2⟩) = b := by funext x; simp [mergeConfig, x.2]
    have hc1 : (fun y : ↥(Λ \ A) => mergeConfig b c₁ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) = c₁ := by
      funext y; simp [mergeConfig, (Finset.mem_sdiff.mp y.2).2]
    have hc2 : (fun y : ↥(Λ \ A) => mergeConfig a c₂ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) = c₂ := by
      funext y; simp [mergeConfig, (Finset.mem_sdiff.mp y.2).2]
    rw [ha, hb, hc1, hc2]
  rw [hstep]
  calc ∑ a : Config d q A, ∑ c₂ : Config d q (Λ \ A), ∑ b : Config d q A, ∑ c₁ : Config d q (Λ \ A),
          star (Φ₀ (Matrix.of fun a' b' => X (mergeConfig a' c₁) (mergeConfig b' c₂)) b a) *
            Y (mergeConfig b c₁) (mergeConfig a c₂)
      = ∑ c₂ : Config d q (Λ \ A), ∑ a : Config d q A, ∑ c₁ : Config d q (Λ \ A), ∑ b : Config d q A,
          star (Φ₀ (Matrix.of fun a' b' => X (mergeConfig a' c₁) (mergeConfig b' c₂)) b a) *
            Y (mergeConfig b c₁) (mergeConfig a c₂) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro c₂ _
        apply Finset.sum_congr rfl; intro a _
        exact Finset.sum_comm
    _ = ∑ c₂ : Config d q (Λ \ A), ∑ c₁ : Config d q (Λ \ A), ∑ a : Config d q A, ∑ b : Config d q A,
          star (Φ₀ (Matrix.of fun a' b' => X (mergeConfig a' c₁) (mergeConfig b' c₂)) b a) *
            Y (mergeConfig b c₁) (mergeConfig a c₂) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c₁ : Config d q (Λ \ A), ∑ c₂ : Config d q (Λ \ A), ∑ a : Config d q A, ∑ b : Config d q A,
          star (Φ₀ (Matrix.of fun a' b' => X (mergeConfig a' c₁) (mergeConfig b' c₂)) b a) *
            Y (mergeConfig b c₁) (mergeConfig a c₂) := Finset.sum_comm

lemma liftSuperOpT72_skew {d q : ℕ} {A Λ : Finset (Site d)} (hA : A ⊆ Λ)
    {Φ₀ : SuperOp d q A} (hskew : ∀ X Y, hsInner (Φ₀ X) Y = -hsInner X (Φ₀ Y))
    (X Y : Op d q Λ) :
    hsInner (liftSuperOpT72 hA Φ₀ X) Y = -hsInner X (liftSuperOpT72 hA Φ₀ Y) := by
  have h1 := liftSuperOpT72_hsInner hA Φ₀ X Y
  have h2 : hsInner X (liftSuperOpT72 hA Φ₀ Y) =
      ∑ c₁ : Config d q (Λ \ A), ∑ c₂ : Config d q (Λ \ A),
        hsInner (Matrix.of fun a b => X (mergeConfig a c₁) (mergeConfig b c₂))
          (Φ₀ (Matrix.of fun a b => Y (mergeConfig a c₁) (mergeConfig b c₂))) := by
    have hconj : ∀ {n : Type} [Fintype n] (U V : Matrix n n ℂ), hsInner U V = star (hsInner V U) := fun U V => by
      unfold hsInner
      have hst : ((Vᴴ * U)ᴴ).trace = star (Vᴴ * U).trace := by
        simp [Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hst
      exact hst
    rw [hconj X (liftSuperOpT72 hA Φ₀ Y), liftSuperOpT72_hsInner hA Φ₀ Y X, star_sum]
    apply Finset.sum_congr rfl; intro c₁ _
    rw [star_sum]
    apply Finset.sum_congr rfl; intro c₂ _
    exact (hconj _ _).symm
  rw [h1, h2, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro c₁ _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro c₂ _
  exact hskew _ _

lemma superOpHSNorm_liftSuperOpT72_le {d q : ℕ} {A Λ : Finset (Site d)} (hA : A ⊆ Λ)
    (Φ₀ : SuperOp d q A) :
    superOpHSNorm (liftSuperOpT72 hA Φ₀) ≤ superOpHSNorm Φ₀ := by
  refine superOpHSNorm_le_of_bound (liftSuperOpT72 hA Φ₀) (superOpHSNorm_nonneg Φ₀) fun M => ?_
  have hsq : (hsNorm (liftSuperOpT72 hA Φ₀ M)) ^ 2 ≤ (superOpHSNorm Φ₀ * hsNorm M) ^ 2 := by
    rw [hsNorm_sq]
    have h1 := liftSuperOpT72_hsInner hA Φ₀ M (liftSuperOpT72 hA Φ₀ M)
    have hslice_eq : ∀ c₁ c₂ : Config d q (Λ \ A),
        (Matrix.of fun a b => (liftSuperOpT72 hA Φ₀ M) (mergeConfig a c₁) (mergeConfig b c₂)) =
          Φ₀ (Matrix.of fun a b => M (mergeConfig a c₁) (mergeConfig b c₂)) := fun c₁ c₂ => by
      ext a b; simp only [liftSuperOpT72, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
      have ha : (fun x : A => mergeConfig a c₁ ⟨x.1, hA x.2⟩) = a := by funext x; simp [mergeConfig, x.2]
      have hb : (fun x : A => mergeConfig b c₂ ⟨x.1, hA x.2⟩) = b := by funext x; simp [mergeConfig, x.2]
      have hc1 : (fun y : ↥(Λ \ A) => mergeConfig a c₁ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) = c₁ := by
        funext y; simp [mergeConfig, (Finset.mem_sdiff.mp y.2).2]
      have hc2 : (fun y : ↥(Λ \ A) => mergeConfig b c₂ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) = c₂ := by
        funext y; simp [mergeConfig, (Finset.mem_sdiff.mp y.2).2]
      rw [ha, hb, hc1, hc2]
    have hM_sq : (hsNorm M) ^ 2 =
        ∑ c₁ : Config d q (Λ \ A), ∑ c₂ : Config d q (Λ \ A),
          (hsNorm (Matrix.of fun a b => M (mergeConfig a c₁) (mergeConfig b c₂))) ^ 2 := by
      have hid := liftSuperOpT72_hsInner hA (LinearMap.id : SuperOp d q A) M M
      have hlid : liftSuperOpT72 hA (LinearMap.id : SuperOp d q A) M = M := by
        ext i j; simp only [liftSuperOpT72, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply, Matrix.of_apply]
        have hi : mergeConfig (fun x : A => i ⟨x.1, hA x.2⟩) (fun y : ↥(Λ \ A) => i ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) = i := by
          funext k; dsimp only [mergeConfig]; split_ifs with hk <;> rfl
        have hj : mergeConfig (fun x : A => j ⟨x.1, hA x.2⟩) (fun y : ↥(Λ \ A) => j ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) = j := by
          funext k; dsimp only [mergeConfig]; split_ifs with hk <;> rfl
        rw [hi, hj]
      rw [hlid] at hid
      rw [hsNorm_sq]
      change Complex.re (hsInner M M) = _
      rw [hid, Complex.re_sum]
      apply Finset.sum_congr rfl; intro c₁ _
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl; intro c₂ _
      simp only [LinearMap.id_apply]
      exact (hsNorm_sq _).symm
    change Complex.re (hsInner (liftSuperOpT72 hA Φ₀ M) (liftSuperOpT72 hA Φ₀ M)) ≤ _
    rw [h1, Complex.re_sum, mul_pow, hM_sq, Finset.mul_sum]
    apply Finset.sum_le_sum; intro c₁ _
    rw [Complex.re_sum, Finset.mul_sum]
    apply Finset.sum_le_sum; intro c₂ _
    rw [hslice_eq c₁ c₂]
    have hre : Complex.re (hsInner (Φ₀ (Matrix.of fun a b => M (mergeConfig a c₁) (mergeConfig b c₂)))
        (Φ₀ (Matrix.of fun a b => M (mergeConfig a c₁) (mergeConfig b c₂)))) =
        (hsNorm (Φ₀ (Matrix.of fun a b => M (mergeConfig a c₁) (mergeConfig b c₂)))) ^ 2 := (hsNorm_sq _).symm
    rw [hre, ← mul_pow]
    exact pow_le_pow_left₀ (hsNorm_nonneg_mat _) (hsNorm_apply_le Φ₀ _) 2
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (hsNorm_nonneg_mat _),
    Real.sqrt_sq (mul_nonneg (superOpHSNorm_nonneg _) (hsNorm_nonneg_mat _))] at h1

lemma liftSuperOpT72_supportedIn {d q : ℕ} {B A Λ : Finset (Site d)}
    (hBA : B ⊆ A) (hA : A ⊆ Λ) {Φ₀ : SuperOp d q A} (hΦ : SuperOpSupportedIn B hBA Φ₀) :
    SuperOpSupportedIn B (hBA.trans hA) (liftSuperOpT72 hA Φ₀) := by
  obtain ⟨Ψ, hΨ⟩ := hΦ
  refine ⟨Ψ, fun M C => ?_⟩
  have hAC : A \ B ⊆ Λ \ B := Finset.sdiff_subset_sdiff hA (Finset.Subset.refl B)
  have hLA : Λ \ A ⊆ Λ \ B := Finset.sdiff_subset_sdiff (Finset.Subset.refl Λ) hBA
  -- Check entrywise on `r₁, r₂ : Config d q Λ`!
  ext r₁ r₂
  simp only [liftSuperOpT72, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  let c₁ : Config d q (Λ \ A) := fun y => r₁ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩
  let c₂ : Config d q (Λ \ A) := fun y => r₂ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩
  let C_ab : Op d q (A \ B) := Matrix.of fun u v =>
    C (fun y => if hy : y.1 ∈ A \ B then u ⟨y.1, hy⟩
        else c₁ ⟨y.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp y.2).1,
          fun hmem => hy (Finset.mem_sdiff.mpr ⟨hmem, (Finset.mem_sdiff.mp y.2).2⟩)⟩⟩)
      (fun y => if hy : y.1 ∈ A \ B then v ⟨y.1, hy⟩
        else c₂ ⟨y.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp y.2).1,
          fun hmem => hy (Finset.mem_sdiff.mpr ⟨hmem, (Finset.mem_sdiff.mp y.2).2⟩)⟩⟩)
  have hprod_eval : ∀ (Z : Op d q B) (x₁ x₂ : Config d q Λ),
      (embedOp (hBA.trans hA) Z * embedOp Finset.sdiff_subset C) x₁ x₂ =
        Z (fun x => x₁ ⟨x.1, hA (hBA x.2)⟩) (fun x => x₂ ⟨x.1, hA (hBA x.2)⟩) *
        C (fun y => x₁ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) (fun y => x₂ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) := by
    intro Z x₁ x₂
    simp only [Matrix.mul_apply, embedOp, Matrix.of_apply]
    let w₀ : Config d q Λ := fun k => if k.1 ∈ B then x₂ k else x₁ k
    rw [Finset.sum_eq_single w₀]
    · have h1 : ∀ k : Λ, k.1 ∉ B → x₁ k = w₀ k := fun k hk => by simp [w₀, hk]
      have h2 : ∀ k : Λ, k.1 ∉ Λ \ B → w₀ k = x₂ k := fun k hk => by
        have hkB : k.1 ∈ B := by by_contra hn; exact hk (Finset.mem_sdiff.mpr ⟨k.2, hn⟩)
        simp [w₀, hkB]
      rw [ite_eq_left_iff.mpr fun h => absurd h1 h, ite_eq_left_iff.mpr fun h => absurd h2 h]
      have ha : (fun x : B => w₀ ⟨x.1, hA (hBA x.2)⟩) = fun x => x₂ ⟨x.1, hA (hBA x.2)⟩ := by
        funext x; simp [w₀, x.2]
      have hc : (fun y : ↥(Λ \ B) => w₀ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) =
          fun y => x₁ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩ := by
        funext y; simp [w₀, (Finset.mem_sdiff.mp y.2).2]
      rw [ha, hc]
    · intro w _ hw
      by_cases h1 : ∀ k : Λ, k.1 ∉ B → x₁ k = w k
      · by_cases h2 : ∀ k : Λ, k.1 ∉ Λ \ B → w k = x₂ k
        · exfalso; apply hw; funext k; dsimp only [w₀]; split_ifs with hk
          · exact h2 k fun hm => (Finset.mem_sdiff.mp hm).2 hk
          · exact (h1 k hk).symm
        · rw [ite_eq_right_iff.mpr fun h => absurd h h2, mul_zero]
      · rw [ite_eq_right_iff.mpr fun h => absurd h h1, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ w₀) hm
  have hprod_evalA : ∀ (Z : Op d q B) (a b : Config d q A),
      (embedOp hBA Z * embedOp Finset.sdiff_subset C_ab) a b =
        Z (fun x => a ⟨x.1, hBA x.2⟩) (fun x => b ⟨x.1, hBA x.2⟩) *
        C_ab (fun y => a ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) (fun y => b ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) := by
    intro Z a b
    simp only [Matrix.mul_apply, embedOp, Matrix.of_apply]
    let w₀ : Config d q A := fun k => if k.1 ∈ B then b k else a k
    rw [Finset.sum_eq_single w₀]
    · have h1 : ∀ k : A, k.1 ∉ B → a k = w₀ k := fun k hk => by simp [w₀, hk]
      have h2 : ∀ k : A, k.1 ∉ A \ B → w₀ k = b k := fun k hk => by
        have hkB : k.1 ∈ B := by by_contra hn; exact hk (Finset.mem_sdiff.mpr ⟨k.2, hn⟩)
        simp [w₀, hkB]
      rw [ite_eq_left_iff.mpr fun h => absurd h1 h, ite_eq_left_iff.mpr fun h => absurd h2 h]
      have ha : (fun x : B => w₀ ⟨x.1, hBA x.2⟩) = fun x => b ⟨x.1, hBA x.2⟩ := by funext x; simp [w₀, x.2]
      have hc : (fun y : ↥(A \ B) => w₀ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) =
          fun y => a ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩ := by
        funext y; simp [w₀, (Finset.mem_sdiff.mp y.2).2]
      rw [ha, hc]
    · intro w _ hw
      by_cases h1 : ∀ k : A, k.1 ∉ B → a k = w k
      · by_cases h2 : ∀ k : A, k.1 ∉ A \ B → w k = b k
        · exfalso; apply hw; funext k; dsimp only [w₀]; split_ifs with hk
          · exact h2 k fun hm => (Finset.mem_sdiff.mp hm).2 hk
          · exact (h1 k hk).symm
        · rw [ite_eq_right_iff.mpr fun h => absurd h h2, mul_zero]
      · rw [ite_eq_right_iff.mpr fun h => absurd h h1, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ w₀) hm
  have hslice_eq : (Matrix.of fun a b =>
      (embedOp (hBA.trans hA) M * embedOp Finset.sdiff_subset C) (mergeConfig a c₁) (mergeConfig b c₂)) =
      embedOp hBA M * embedOp Finset.sdiff_subset C_ab := by
    ext a b; simp only [Matrix.of_apply]
    rw [hprod_eval M, hprod_evalA M]
    congr 1
    · congr 1 <;> (funext x; simp [mergeConfig, hBA x.2])
    · dsimp only [C_ab]; simp only [Matrix.of_apply]
      congr 1
      · funext y; dsimp only [mergeConfig]
        by_cases hyA : y.1 ∈ A
        · have hyAB : y.1 ∈ A \ B := Finset.mem_sdiff.mpr ⟨hyA, (Finset.mem_sdiff.mp y.2).2⟩
          simp [hyA, hyAB]
        · have hyAB : y.1 ∉ A \ B := fun h => hyA (Finset.mem_sdiff.mp h).1
          simp [hyA, hyAB]
      · funext y; dsimp only [mergeConfig]
        by_cases hyA : y.1 ∈ A
        · have hyAB : y.1 ∈ A \ B := Finset.mem_sdiff.mpr ⟨hyA, (Finset.mem_sdiff.mp y.2).2⟩
          simp [hyA, hyAB]
        · have hyAB : y.1 ∉ A \ B := fun h => hyA (Finset.mem_sdiff.mp h).1
          simp [hyA, hyAB]
  rw [hslice_eq, hΨ M C_ab, hprod_evalA (Ψ M), hprod_eval (Ψ M)]
  congr 1
  dsimp only [C_ab]; simp only [Matrix.of_apply]
  congr 1 <;> (funext y; dsimp only [c₁, c₂]; split_ifs <;> rfl)

/-! #### 3. Localization of `[symMulOp f, -ckgParent D]` -/

lemma superOpHSNorm_comm_symMulOp_le {n : Type*} [Fintype n] [DecidableEq n]
    (f : Matrix n n ℂ) (T : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    superOpHSNorm ((symMulOp f).comp T - T.comp (symMulOp f)) ≤
      2 * opNorm f * superOpHSNorm T := by
  have hsym_norm : superOpHSNorm (symMulOp f) ≤ opNorm f := by
    refine superOpHSNorm_le_of_bound (symMulOp f) (opNorm_nonneg f) fun Y => ?_
    unfold symMulOp; simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [hsNorm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have h1 := hsNorm_mul_left_le f Y
    have h2 := hsNorm_mul_right_le Y f
    have h3 := hsNorm_add_le (f * Y) (Y * f)
    linarith
  calc superOpHSNorm ((symMulOp f).comp T - T.comp (symMulOp f))
      ≤ superOpHSNorm ((symMulOp f).comp T) + superOpHSNorm (T.comp (symMulOp f)) :=
        superOpHSNorm_sub_le _ _
    _ ≤ superOpHSNorm (symMulOp f) * superOpHSNorm T + superOpHSNorm T * superOpHSNorm (symMulOp f) :=
        add_le_add (superOpHSNorm_comp_le _ _) (superOpHSNorm_comp_le _ _)
    _ ≤ opNorm f * superOpHSNorm T + superOpHSNorm T * opNorm f :=
        add_le_add (mul_le_mul_of_nonneg_right hsym_norm (superOpHSNorm_nonneg _))
          (mul_le_mul_of_nonneg_left hsym_norm (superOpHSNorm_nonneg _))
    _ = 2 * opNorm f * superOpHSNorm T := by ring

set_option maxHeartbeats 600000 in
/-- Uniform stretched-exponential ball-cut bound for `[M_f, -A[D]]` on `A` using
`f_r = seqTwirl (A \ ball A z (r/3)).toList f` and `A_r = ∑_{x ∈ ball A z (2r/3)} A_x[D_{B_x(r - 2r/3)}]`. -/
theorem comm_symMulOp_ckgParent_loc_error {d q r₀ : ℕ} {J : ℝ}
    (LR : PropagationFacts d q r₀ J) (FA : HyperbolicFourierFacts)
    (CDL : SamplerFacts d q r₀ J)
    (C_f c_f θ_f : ℝ) (hCf : 0 < C_f) (hcf : 0 < c_f) (hθf0 : 0 < θ_f) (hθf1 : θ_f ≤ 1) :
    ∃ C_c c_c : ℝ, 0 < C_c ∧ 0 < c_c ∧
      ∀ (I : Interaction d q r₀ J) (A : Finset (Site d)) (z : Site d), z ∈ A →
        ∀ (f : Op d q A), opNorm f ≤ C_f →
          (∀ r : ℕ, opNorm (f - seqTwirl (A \ ball A z r).toList f) ≤
            C_f * Real.exp (-c_f * (r : ℝ) ^ θ_f)) →
          ∀ (r : ℕ),
            let D := inducedHam I A
            let r₁ := r / 3
            let r₂ := (2 * r) / 3
            let f_r := seqTwirl (A \ ball A z r₁).toList f
            let A_r : SuperOp d q A :=
              ∑ x ∈ (ball A z r₂).attach,
                ckgParentSite (embedOp (Finset.filter_subset _ _) (inducedHam I (ball A x.1 (r - r₂))))
                  (Finset.filter_subset _ _ x.2)
            let G_comm : SuperOp d q A := (symMulOp f).comp (-ckgParent D) - (-ckgParent D).comp (symMulOp f)
            let G_loc : SuperOp d q A := (symMulOp f_r).comp (-A_r) - (-A_r).comp (symMulOp f_r)
            SuperOpSupportedIn (ball A z r) (Finset.filter_subset _ _) G_loc ∧
            superOpHSNorm (G_comm - G_loc) ≤ C_c * Real.exp (-c_c * (r : ℝ) ^ θ_f) := by
  obtain ⟨C_p, c_p, hCp, hcp, hparent_bd⟩ := superOpHSNorm_ckgParentSite_bounds LR FA CDL
  obtain ⟨C_sh, hCsh, hsh1, hsh2⟩ := shell_sum_exp_dist_le d hcp
  obtain ⟨K_p1, hKp1, hpoly1⟩ := poly_mul_exp_neg_le_const d (by positivity : 0 < c_p / 2)
  have hsumm_f : Summable (fun k : ℕ => ((2 * (k : ℝ) + 5) ^ d) * Real.exp (-(c_f / 2) * (k : ℝ) ^ θ_f)) := by
    have hbase := summable_rpow_mul_exp_neg_rpow (p := (d : ℝ)) (by positivity : 0 < c_f / 2) hθf0
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hbase.mul_left ((5 : ℝ) ^ d))
    have h1 : (2 * (k : ℝ) + 5) ^ d ≤ (5 : ℝ) ^ d * (1 + (k : ℝ)) ^ d := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) d
    rw [Real.rpow_natCast]
    calc ((2 * (k : ℝ) + 5) ^ d) * Real.exp (-(c_f / 2) * (k : ℝ) ^ θ_f)
        ≤ ((5 : ℝ) ^ d * (1 + (k : ℝ)) ^ d) * Real.exp (-(c_f / 2) * (k : ℝ) ^ θ_f) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (5 : ℝ) ^ d * ((1 + (k : ℝ)) ^ d * Real.exp (-(c_f / 2) * (k : ℝ) ^ θ_f)) := by ring
  let S_f : ℝ := ∑' k : ℕ, ((2 * (k : ℝ) + 5) ^ d) * Real.exp (-(c_f / 2) * (k : ℝ) ^ θ_f)
  have hSf_nn : 0 ≤ S_f := tsum_nonneg fun _ => by positivity
  let c_c : ℝ := min (c_p / 8) (c_f / 10)
  have hcc : 0 < c_c := lt_min (by positivity) (by positivity)
  let K_body : ℝ :=
    2 * C_f * C_p * ((2 : ℝ) ^ d) * K_p1 +
    2 * C_f * C_p * Real.exp c_p * C_sh * ((2 : ℝ) ^ d) * K_p1 +
    4 * C_f * C_p * Real.exp c_p * C_sh * S_f
  let C_c : ℝ := (K_body + 2 * C_f * C_p * (3 : ℝ) ^ d +
    2 * C_f * C_p * Real.exp c_p * C_sh * K_p1 +
    4 * C_f * C_p * Real.exp c_p * C_sh * S_f) * Real.exp (c_c * 3) + 1
  refine ⟨C_c, c_c, by positivity, hcc, ?_⟩
  intro I A z hz f hf_norm hf_tail r D r₁ r₂ f_r A_r G_comm G_loc
  have hD : D.IsHermitian := inducedHam_isHermitian I A
  have hr₁_le_r₂ : r₁ ≤ r₂ := by dsimp only [r₁, r₂]; omega
  have hr₂_le_r : r₂ ≤ r := by dsimp only [r₁, r₂]; omega
  have hxs_r₁ : ∀ x ∈ (A \ ball A z r₁).toList, x ∈ A := fun x hx =>
    (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).1
  -- Support of `G_loc` in `ball A z r`:
  have hsupp_fr : SuperOpSupportedIn (ball A z r) (Finset.filter_subset _ _) (symMulOp f_r) := by
    obtain ⟨N, hN⟩ := seqTwirl_mem_support_off (A \ ball A z r₁).toList hxs_r₁ f
    have hsub_sdiff : A \ (A \ ball A z r₁).toList.toFinset ⊆ ball A z r := by
      intro x hx
      have hxA := (Finset.mem_sdiff.mp hx).1
      have hxnot := (Finset.mem_sdiff.mp hx).2
      have hxb : x ∈ ball A z r₁ := by
        by_contra hnb
        exact hxnot (List.mem_toFinset.mpr (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hxA, hnb⟩)))
      exact Finset.mem_filter.mpr ⟨hxA, le_trans (Finset.mem_filter.mp hxb).2 (by omega)⟩
    have h1 := superOpSupportedIn_symMulOp_t72 Finset.sdiff_subset N
    rw [← hN] at h1
    exact superOpSupportedIn_mono Finset.sdiff_subset (Finset.filter_subset _ _) hsub_sdiff h1
  have hsupp_Ar : SuperOpSupportedIn (ball A z r) (Finset.filter_subset _ _) A_r := by
    apply superOpSupportedIn_sum_t72 (Finset.filter_subset _ _)
    intro x _
    have hxA : x.1 ∈ A := (Finset.mem_filter.mp x.2).1
    have hxz : l1Dist z x.1 ≤ r₂ := (Finset.mem_filter.mp x.2).2
    have hbx_sub : ball A x.1 (r - r₂) ⊆ ball A z r := by
      intro u hu
      have huA := (Finset.mem_filter.mp hu).1
      have hxu := (Finset.mem_filter.mp hu).2
      refine Finset.mem_filter.mpr ⟨huA, ?_⟩
      have htri := (proof_core_lattice_and_coloring.1 d z x.1 u).2.2.1
      omega
    have hx_in_b : x.1 ∈ ball A x.1 (r - r₂) := Finset.mem_filter.mpr ⟨hxA, by rw [(proof_core_lattice_and_coloring.1 d x.1 x.1 x.1).1]; omega⟩
    have h1 := superOpSupportedIn_ckgParentSite FA (Finset.filter_subset _ _)
      (inducedHam_isHermitian I (ball A x.1 (r - r₂))) hx_in_b
    exact superOpSupportedIn_mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hbx_sub h1
  have hsupp_Gloc : SuperOpSupportedIn (ball A z r) (Finset.filter_subset _ _) G_loc :=
    superOpSupportedIn_sub_t72 _
      (superOpSupportedIn_comp_t72 _ hsupp_fr (superOpSupportedIn_neg_t72 _ hsupp_Ar))
      (superOpSupportedIn_comp_t72 _ (superOpSupportedIn_neg_t72 _ hsupp_Ar) hsupp_fr)
  refine ⟨hsupp_Gloc, ?_⟩
  -- Split `G_comm - G_loc = Part1 + Part2` where
  -- `Part1 = [symMulOp f_r, -(ckgParent D - A_r)]` and `Part2 = [symMulOp (f - f_r), -ckgParent D]`!
  have hsym_sub : ∀ a b : Op d q A, symMulOp (a - b) = symMulOp a - symMulOp b := fun a b => by
    ext X i j; simp [symMulOp, Matrix.sub_mul, Matrix.mul_sub]; ring
  have hsplit_G : G_comm - G_loc =
      ((symMulOp f_r).comp (-(ckgParent D - A_r)) - (-(ckgParent D - A_r)).comp (symMulOp f_r)) +
      ((symMulOp (f - f_r)).comp (-ckgParent D) - (-ckgParent D).comp (symMulOp (f - f_r))) := by
    ext X i j
    simp only [G_comm, G_loc, hsym_sub, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.neg_apply, map_sub, map_neg, Matrix.sub_apply,
      Matrix.add_apply, Matrix.neg_apply]
    ring
  rw [hsplit_G]
  -- Helper: `[symMulOp g, ckgParent D]` for ANY `g` supported in `ball A z R`!
  have hcomm_supp_bound : ∀ (R : ℕ) (g : Op d q A),
      (∃ g₀ : Op d q (ball A z R), g = embedOp (Finset.filter_subset _ _) g₀) →
      superOpHSNorm ((symMulOp g).comp (-ckgParent D) - (-ckgParent D).comp (symMulOp g)) ≤
        2 * opNorm g * C_p * Real.exp c_p * C_sh * ((2 * R + 3 : ℝ) ^ d) := by
    intro R g ⟨g₀, hg₀⟩
    have hneg_comm : (symMulOp g).comp (-ckgParent D) - (-ckgParent D).comp (symMulOp g) =
        -(((symMulOp g).comp (ckgParent D) - (ckgParent D).comp (symMulOp g))) := by
      ext X i j; simp [LinearMap.comp_apply]; ring
    rw [hneg_comm, superOpHSNorm_neg, ckgParent_eq_sum_sites D]
    have hsum_comm : (symMulOp g).comp (∑ x ∈ A.attach, ckgParentSite D x.2) -
        (∑ x ∈ A.attach, ckgParentSite D x.2).comp (symMulOp g) =
        ∑ x ∈ A.attach, ((symMulOp g).comp (ckgParentSite D x.2) - (ckgParentSite D x.2).comp (symMulOp g)) := by
      ext X i j; simp [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, Finset.sum_sub_distrib]
    rw [hsum_comm]
    refine le_trans (superOpHSNorm_sum_le _ _) ?_
    have hsite : ∀ x ∈ A.attach,
        superOpHSNorm ((symMulOp g).comp (ckgParentSite D x.2) - (ckgParentSite D x.2).comp (symMulOp g)) ≤
          2 * opNorm g * C_p * Real.exp c_p * Real.exp (-c_p * ((l1Dist x.1 z - R : ℕ) : ℝ)) := fun x _ => by
      by_cases hnear : l1Dist x.1 z ≤ R
      · have hzero : l1Dist x.1 z - R = 0 := Nat.sub_eq_zero_of_le hnear
        rw [hzero, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
        have h1 := le_trans (superOpHSNorm_comm_symMulOp_le g (ckgParentSite D x.2))
          (mul_le_mul_of_nonneg_left (hparent_bd I A x.1 x.2 0).1 (mul_nonneg zero_le_two (opNorm_nonneg g)))
        have hexp1 : (1 : ℝ) ≤ Real.exp c_p := Real.one_le_exp hcp.le
        nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (opNorm_nonneg g)) hCp.le]
      · have hgt : R < l1Dist x.1 z := not_le.mp hnear
        let ρ : ℕ := l1Dist x.1 z - R - 1
        let DB := embedOp (Finset.filter_subset _ _) (inducedHam I (ball A x.1 ρ))
        have hx_in_b : x.1 ∈ ball A x.1 ρ := Finset.mem_filter.mpr ⟨x.2, by rw [(proof_core_lattice_and_coloring.1 d x.1 x.1 x.1).1]; omega⟩
        have hdisj : Disjoint (ball A z R) (ball A x.1 ρ) := by
          rw [Finset.disjoint_left]; intro u hu1 hu2
          have hd1 := (Finset.mem_filter.mp hu1).2
          have hd2 := (Finset.mem_filter.mp hu2).2
          have htri := (proof_core_lattice_and_coloring.1 d x.1 u z).2.2.1
          have hsym := (proof_core_lattice_and_coloring.1 d z u u).2.1
          omega
        have hcomm0 : (symMulOp g).comp (ckgParentSite DB x.2) = (ckgParentSite DB x.2).comp (symMulOp g) := by
          rw [hg₀]
          exact superOpSupportedIn_comm_symMulOp (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj g₀
            (superOpSupportedIn_ckgParentSite FA (Finset.filter_subset _ _) (inducedHam_isHermitian I _) hx_in_b)
        have hdiff_eq : (symMulOp g).comp (ckgParentSite D x.2) - (ckgParentSite D x.2).comp (symMulOp g) =
            (symMulOp g).comp (ckgParentSite D x.2 - ckgParentSite DB x.2) -
            (ckgParentSite D x.2 - ckgParentSite DB x.2).comp (symMulOp g) := by
          have h0 : (symMulOp g).comp (ckgParentSite DB x.2) - (ckgParentSite DB x.2).comp (symMulOp g) = 0 :=
            sub_eq_zero.mpr hcomm0
          ext X i j
          have h0ij := congr_arg (fun T : SuperOp d q A => T X i j) h0
          simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.zero_apply, Matrix.sub_apply,
            Matrix.zero_apply, map_sub] at h0ij ⊢
          linear_combination h0ij
        rw [hdiff_eq]
        have h1 := le_trans (superOpHSNorm_comm_symMulOp_le g _)
          (mul_le_mul_of_nonneg_left (hparent_bd I A x.1 x.2 ρ).2 (mul_nonneg zero_le_two (opNorm_nonneg g)))
        have hexp_ρ : Real.exp (-c_p * (ρ : ℝ)) = Real.exp c_p * Real.exp (-c_p * ((l1Dist x.1 z - R : ℕ) : ℝ)) := by
          rw [← Real.exp_add]; congr 1
          have hnat : l1Dist x.1 z - R = ρ + 1 := by dsimp only [ρ]; omega
          rw [hnat, Nat.cast_add, Nat.cast_one]; ring
        rw [hexp_ρ] at h1; linarith
    calc ∑ x ∈ A.attach, superOpHSNorm ((symMulOp g).comp (ckgParentSite D x.2) - (ckgParentSite D x.2).comp (symMulOp g))
        ≤ ∑ x ∈ A.attach, 2 * opNorm g * C_p * Real.exp c_p * Real.exp (-c_p * ((l1Dist x.1 z - R : ℕ) : ℝ)) :=
          Finset.sum_le_sum hsite
      _ = (2 * opNorm g * C_p * Real.exp c_p) * ∑ x ∈ A, Real.exp (-c_p * ((l1Dist x z - R : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum]; congr 1; exact Finset.sum_attach A (fun x => Real.exp (-c_p * ((l1Dist x z - R : ℕ) : ℝ)))
      _ ≤ (2 * opNorm g * C_p * Real.exp c_p) * (C_sh * ((2 * R + 3 : ℝ) ^ d)) :=
          mul_le_mul_of_nonneg_left (hsh1 A z R)
            (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (opNorm_nonneg g)) hCp.le) (Real.exp_pos _).le)
      _ = 2 * opNorm g * C_p * Real.exp c_p * C_sh * ((2 * R + 3 : ℝ) ^ d) := by ring
  -- Part 2 bound: telescope `f - f_r` over `k ∈ Ico r₁ L` where `L = max r₁ (diam A + 1)`!
  have hpart2 : superOpHSNorm ((symMulOp (f - f_r)).comp (-ckgParent D) - (-ckgParent D).comp (symMulOp (f - f_r))) ≤
      4 * C_f * C_p * Real.exp c_p * C_sh * S_f * Real.exp (-(c_f / 2) * (r₁ : ℝ) ^ θ_f) := by
    let L : ℕ := max r₁ (diam A + 1)
    have hr₁L : r₁ ≤ L := le_max_left _ _
    let fk : ℕ → Op d q A := fun k =>
      if k < L then seqTwirl (A \ ball A z k).toList f else f
    have hfk_r1 : fk r₁ = f_r := by
      dsimp only [fk]
      by_cases hlt : r₁ < L
      · simp [hlt, f_r]
      · have heq : diam A + 1 ≤ r₁ := by dsimp only [L] at hlt; omega
        have hall : ball A z r₁ = A := ball_eq_univ_of_diam_le hz (by omega)
        simp [hlt, f_r, hall, seqTwirl]
    have hfk_L : fk L = f := by simp [fk]
    have htele : f - f_r = ∑ k ∈ Finset.Ico r₁ L, (fk (k + 1) - fk k) := by
      rw [← hfk_L, ← hfk_r1]
      have hgen : ∀ n : ℕ, r₁ ≤ n → ∑ k ∈ Finset.Ico r₁ n, (fk (k + 1) - fk k) = fk n - fk r₁ := by
        intro n; induction n with
        | zero => intro h; have hr0 : r₁ = 0 := by omega
                  simp only [hr0, Finset.Ico_self, Finset.sum_empty, sub_self]
        | succ n ih =>
          intro h
          by_cases heq : r₁ = n + 1
          · rw [heq]; simp
          · have hle : r₁ ≤ n := by omega
            rw [Finset.sum_Ico_succ_top hle, ih hle]; abel
      exact (hgen L hr₁L).symm
    have hsym_sum : ∀ (s : Finset ℕ) (g : ℕ → Op d q A),
        (symMulOp (∑ k ∈ s, g k)).comp (-ckgParent D) - (-ckgParent D).comp (symMulOp (∑ k ∈ s, g k)) =
          ∑ k ∈ s, ((symMulOp (g k)).comp (-ckgParent D) - (-ckgParent D).comp (symMulOp (g k))) := fun s g => by
      have hsym0 : symMulOp (∑ k ∈ s, g k) = ∑ k ∈ s, symMulOp (g k) := by
        ext X i j; simp [symMulOp, Matrix.sum_mul, Matrix.mul_sum, Finset.sum_add_distrib, Finset.smul_sum]
      rw [hsym0]
      ext X i j
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.neg_apply,
        map_sum, Finset.sum_sub_distrib, Matrix.sub_apply, Matrix.sum_apply, Matrix.neg_apply, Finset.sum_neg_distrib]
    rw [htele, hsym_sum]
    refine le_trans (superOpHSNorm_sum_le _ _) ?_
    have hk_bd : ∀ k ∈ Finset.Ico r₁ L,
        superOpHSNorm ((symMulOp (fk (k + 1) - fk k)).comp (-ckgParent D) -
          (-ckgParent D).comp (symMulOp (fk (k + 1) - fk k))) ≤
        (4 * C_f * C_p * Real.exp c_p * C_sh * Real.exp (-(c_f / 2) * (r₁ : ℝ) ^ θ_f)) *
          (((2 * (k : ℝ) + 5) ^ d) * Real.exp (-(c_f / 2) * (k : ℝ) ^ θ_f)) := fun k hk => by
      have hk_ge : r₁ ≤ k := (Finset.mem_Ico.mp hk).1
      have hk_lt : k < L := (Finset.mem_Ico.mp hk).2
      have hδ_supp : ∃ g₀ : Op d q (ball A z (k + 1)),
          fk (k + 1) - fk k = embedOp (Finset.filter_subset _ _) g₀ := by
        have hsupp_seq : ∀ m : ℕ, m ≤ k + 1 →
            ∃ g₀ : Op d q (ball A z (k + 1)),
              seqTwirl (A \ ball A z m).toList f = embedOp (Finset.filter_subset _ _) g₀ := fun m hm => by
          have hxs_m : ∀ x ∈ (A \ ball A z m).toList, x ∈ A := fun x hx =>
            (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).1
          obtain ⟨N, hN⟩ := seqTwirl_mem_support_off (A \ ball A z m).toList hxs_m f
          have hsub : A \ (A \ ball A z m).toList.toFinset ⊆ ball A z (k + 1) := by
            intro x hx
            have hxA := (Finset.mem_sdiff.mp hx).1
            have hxnot := (Finset.mem_sdiff.mp hx).2
            have hxb : x ∈ ball A z m := by
              by_contra hnb
              exact hxnot (List.mem_toFinset.mpr (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hxA, hnb⟩)))
            exact Finset.mem_filter.mpr ⟨hxA, le_trans (Finset.mem_filter.mp hxb).2 hm⟩
          have hbk : ball A z (k + 1) ⊆ A := Finset.filter_subset _ _
          refine ⟨embedOp hsub N, ?_⟩
          change seqTwirl (A \ ball A z m).toList f = embedOp hbk (embedOp hsub N)
          rw [hN, ← embedOp_trans hsub hbk N]
        obtain ⟨g1, hg1⟩ : ∃ g₀ : Op d q (ball A z (k + 1)), fk (k + 1) = embedOp (Finset.filter_subset _ _) g₀ := by
          dsimp only [fk]
          by_cases hlt1 : k + 1 < L
          · simp only [hlt1, ↓reduceIte]; exact hsupp_seq (k + 1) le_rfl
          · simp only [hlt1, ↓reduceIte]
            have hge : diam A + 1 ≤ k + 1 := by dsimp only [L] at hk_lt hlt1; omega
            have hall : ball A z (k + 1) = A := ball_eq_univ_of_diam_le hz (by omega)
            refine ⟨Matrix.of fun a b => f (fun i => a ⟨i.1, by rw [hall]; exact i.2⟩)
              (fun i => b ⟨i.1, by rw [hall]; exact i.2⟩), ?_⟩
            ext a b; simp only [embedOp, Matrix.of_apply]
            have h0 : ∀ i : A, i.1 ∉ ball A z (k + 1) → a i = b i := fun i hi => by
              exfalso; apply hi; rw [hall]; exact i.2
            simp only [ball] at h0
            rw [ite_eq_left_iff.mpr fun h => absurd h0 h]
            congr 1 <;> (funext i; rfl)
        obtain ⟨g2, hg2⟩ : ∃ g₀ : Op d q (ball A z (k + 1)), fk k = embedOp (Finset.filter_subset _ _) g₀ := by
          simp only [fk, hk_lt, ↓reduceIte]; exact hsupp_seq k (Nat.le_succ k)
        have hbk : ball A z (k + 1) ⊆ A := Finset.filter_subset _ _
        refine ⟨g1 - g2, ?_⟩
        change fk (k + 1) - fk k = embedOp hbk (g1 - g2)
        have hg1' : fk (k + 1) = embedOp hbk g1 := hg1
        have hg2' : fk k = embedOp hbk g2 := hg2
        rw [hg1', hg2', show g1 - g2 = g1 + -g2 from sub_eq_add_neg g1 g2, embedOp_add hbk,
          show embedOp hbk (-g2) = -embedOp hbk g2 by simpa using embedOp_smul hbk (-1 : ℂ) _,
          ← sub_eq_add_neg]
      have hδ_norm : opNorm (fk (k + 1) - fk k) ≤ 2 * C_f * Real.exp (-c_f * (k : ℝ) ^ θ_f) := by
        have hfk_tail : ∀ m : ℕ, opNorm (f - fk m) ≤ C_f * Real.exp (-c_f * (m : ℝ) ^ θ_f) := fun m => by
          dsimp only [fk]; split_ifs
          · exact hf_tail m
          · rw [sub_self, show opNorm (0 : Op d q A) = 0 from norm_zero]; positivity
        rw [show fk (k + 1) - fk k = (f - fk k) - (f - fk (k + 1)) by abel]
        have hmono : Real.exp (-c_f * ((k + 1 : ℕ) : ℝ) ^ θ_f) ≤ Real.exp (-c_f * (k : ℝ) ^ θ_f) :=
          Real.exp_le_exp.mpr (by
            have hpow : (k : ℝ) ^ θ_f ≤ ((k + 1 : ℕ) : ℝ) ^ θ_f :=
              Real.rpow_le_rpow (Nat.cast_nonneg k) (by push_cast; linarith) hθf0.le
            nlinarith)
        calc opNorm ((f - fk k) - (f - fk (k + 1)))
            ≤ opNorm (f - fk k) + opNorm (f - fk (k + 1)) := opNorm_sub_le _ _
          _ ≤ C_f * Real.exp (-c_f * (k : ℝ) ^ θ_f) + C_f * Real.exp (-c_f * ((k + 1 : ℕ) : ℝ) ^ θ_f) :=
              add_le_add (hfk_tail k) (hfk_tail (k + 1))
          _ ≤ C_f * Real.exp (-c_f * (k : ℝ) ^ θ_f) + C_f * Real.exp (-c_f * (k : ℝ) ^ θ_f) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hmono hCf.le)
          _ = 2 * C_f * Real.exp (-c_f * (k : ℝ) ^ θ_f) := by ring
      have hexp_sp : Real.exp (-c_f * (k : ℝ) ^ θ_f) ≤
          Real.exp (-(c_f / 2) * (r₁ : ℝ) ^ θ_f) * Real.exp (-(c_f / 2) * (k : ℝ) ^ θ_f) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have hpow : (r₁ : ℝ) ^ θ_f ≤ (k : ℝ) ^ θ_f :=
          Real.rpow_le_rpow (Nat.cast_nonneg r₁) (by exact_mod_cast hk_ge) hθf0.le
        nlinarith
      have h1 := hcomm_supp_bound (k + 1) (fk (k + 1) - fk k) hδ_supp
      have h2k : (2 * ((k + 1 : ℕ) : ℝ) + 3) = 2 * (k : ℝ) + 5 := by push_cast; ring
      rw [h2k] at h1
      calc superOpHSNorm _ ≤ 2 * opNorm (fk (k + 1) - fk k) * C_p * Real.exp c_p * C_sh * ((2 * (k : ℝ) + 5) ^ d) := h1
        _ ≤ 2 * (2 * C_f * Real.exp (-c_f * (k : ℝ) ^ θ_f)) * C_p * Real.exp c_p * C_sh * ((2 * (k : ℝ) + 5) ^ d) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_norm zero_le_two) hCp.le)
              (Real.exp_pos _).le) hCsh.le) (by positivity)
        _ ≤ 2 * (2 * C_f * (Real.exp (-(c_f / 2) * (r₁ : ℝ) ^ θ_f) * Real.exp (-(c_f / 2) * (k : ℝ) ^ θ_f))) *
              C_p * Real.exp c_p * C_sh * ((2 * (k : ℝ) + 5) ^ d) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hexp_sp (by positivity)) zero_le_two) hCp.le)
              (Real.exp_pos _).le) hCsh.le) (by positivity)
        _ = (4 * C_f * C_p * Real.exp c_p * C_sh * Real.exp (-(c_f / 2) * (r₁ : ℝ) ^ θ_f)) *
              (((2 * (k : ℝ) + 5) ^ d) * Real.exp (-(c_f / 2) * (k : ℝ) ^ θ_f)) := by ring
    calc ∑ k ∈ Finset.Ico r₁ L, superOpHSNorm _
        ≤ ∑ k ∈ Finset.Ico r₁ L, (4 * C_f * C_p * Real.exp c_p * C_sh * Real.exp (-(c_f / 2) * (r₁ : ℝ) ^ θ_f)) *
            (((2 * (k : ℝ) + 5) ^ d) * Real.exp (-(c_f / 2) * (k : ℝ) ^ θ_f)) := Finset.sum_le_sum hk_bd
      _ = (4 * C_f * C_p * Real.exp c_p * C_sh * Real.exp (-(c_f / 2) * (r₁ : ℝ) ^ θ_f)) *
            ∑ k ∈ Finset.Ico r₁ L, ((2 * (k : ℝ) + 5) ^ d) * Real.exp (-(c_f / 2) * (k : ℝ) ^ θ_f) := by
          rw [← Finset.mul_sum]
      _ ≤ (4 * C_f * C_p * Real.exp c_p * C_sh * Real.exp (-(c_f / 2) * (r₁ : ℝ) ^ θ_f)) * S_f :=
          mul_le_mul_of_nonneg_left (hsumm_f.sum_le_tsum (Finset.Ico r₁ L) fun _ _ => by positivity) (by positivity)
      _ = 4 * C_f * C_p * Real.exp c_p * C_sh * S_f * Real.exp (-(c_f / 2) * (r₁ : ℝ) ^ θ_f) := by ring
  -- Part 1 bound: split `ckgParent D - A_r` into `ball A z r₂` (near) and `A \ ball A z r₂` (far)!
  have hfr_norm : opNorm f_r ≤ C_f := le_trans (opNorm_seqTwirl_le _ hxs_r₁ f) hf_norm
  have hpart1 : superOpHSNorm ((symMulOp f_r).comp (-(ckgParent D - A_r)) - (-(ckgParent D - A_r)).comp (symMulOp f_r)) ≤
      2 * C_f * C_p * ((2 * r₂ + 1) ^ d : ℝ) * Real.exp (-c_p * ((r - r₂ : ℕ) : ℝ)) +
      2 * C_f * C_p * Real.exp c_p * C_sh * ((2 * r₂ + 3 : ℝ) ^ d) * Real.exp (-c_p * ((r₂ - r₁ : ℕ) : ℝ)) := by
    have hneg_c : (symMulOp f_r).comp (-(ckgParent D - A_r)) - (-(ckgParent D - A_r)).comp (symMulOp f_r) =
        -((symMulOp f_r).comp (ckgParent D - A_r) - (ckgParent D - A_r).comp (symMulOp f_r)) := by
      ext X i j; simp [LinearMap.comp_apply]; ring
    rw [hneg_c, superOpHSNorm_neg, ckgParent_eq_sum_sites D]
    -- Split `∑ x ∈ A.attach` into `ball A z r₂` and `A \ ball A z r₂`!
    have hA_split : (∑ x ∈ A.attach, ckgParentSite D x.2) - A_r =
        (∑ x ∈ (ball A z r₂).attach,
          (ckgParentSite D (Finset.filter_subset _ _ x.2) -
            ckgParentSite (embedOp (Finset.filter_subset _ _) (inducedHam I (ball A x.1 (r - r₂))))
              (Finset.filter_subset _ _ x.2))) +
        (∑ x ∈ (A \ ball A z r₂).attach, ckgParentSite D (Finset.sdiff_subset x.2)) := by
      ext X i j
      simp only [A_r, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply,
        Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply]
      have h1 : ∀ (s : Finset (Site d)) (hs : s ⊆ A) (F : ∀ x ∈ A, SuperOp d q A),
          (∑ x ∈ s.attach, F x.1 (hs x.2) X i j) =
            ∑ x ∈ s, if hx : x ∈ A then F x hx X i j else 0 := fun s hs F => by
        rw [← Finset.sum_attach s (fun x => if hx : x ∈ A then F x hx X i j else 0)]
        apply Finset.sum_congr rfl; intro x _; simp [hs x.2]
      rw [h1 A (Finset.Subset.refl A) (fun x hx => ckgParentSite D hx),
        h1 (A \ ball A z r₂) Finset.sdiff_subset (fun x hx => ckgParentSite D hx)]
      have hdisj : Disjoint (ball A z r₂) (A \ ball A z r₂) := disjoint_sdiff_self_right
      have hunion : ball A z r₂ ∪ (A \ ball A z r₂) = A := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
      have hsum_A : (∑ x ∈ A, if hx : x ∈ A then ckgParentSite D hx X i j else 0) =
          (∑ x ∈ ball A z r₂, if hx : x ∈ A then ckgParentSite D hx X i j else 0) +
          (∑ x ∈ A \ ball A z r₂, if hx : x ∈ A then ckgParentSite D hx X i j else 0) := by
        rw [← Finset.sum_union hdisj, hunion]
      rw [hsum_A, ← h1 (ball A z r₂) (Finset.filter_subset _ _) (fun x hx => ckgParentSite D hx)]
      simp only [Finset.sum_sub_distrib]; ring
    rw [hA_split]
    have hcomm_add : ∀ T₁ T₂ : SuperOp d q A,
        (symMulOp f_r).comp (T₁ + T₂) - (T₁ + T₂).comp (symMulOp f_r) =
          ((symMulOp f_r).comp T₁ - T₁.comp (symMulOp f_r)) +
          ((symMulOp f_r).comp T₂ - T₂.comp (symMulOp f_r)) := fun T₁ T₂ => by
      ext X i j; simp [LinearMap.comp_apply]; ring
    rw [hcomm_add]
    apply le_trans (superOpHSNorm_add_le _ _)
    apply add_le_add
    · -- Near terms `x ∈ ball A z r₂`:
      have hsum_c : (symMulOp f_r).comp (∑ x ∈ (ball A z r₂).attach,
            (ckgParentSite D (Finset.filter_subset _ _ x.2) -
              ckgParentSite (embedOp (Finset.filter_subset _ _) (inducedHam I (ball A x.1 (r - r₂))))
                (Finset.filter_subset _ _ x.2))) -
          (∑ x ∈ (ball A z r₂).attach,
            (ckgParentSite D (Finset.filter_subset _ _ x.2) -
              ckgParentSite (embedOp (Finset.filter_subset _ _) (inducedHam I (ball A x.1 (r - r₂))))
                (Finset.filter_subset _ _ x.2))).comp (symMulOp f_r) =
          ∑ x ∈ (ball A z r₂).attach,
            ((symMulOp f_r).comp (ckgParentSite D (Finset.filter_subset _ _ x.2) -
                ckgParentSite (embedOp (Finset.filter_subset _ _) (inducedHam I (ball A x.1 (r - r₂))))
                  (Finset.filter_subset _ _ x.2)) -
             (ckgParentSite D (Finset.filter_subset _ _ x.2) -
                ckgParentSite (embedOp (Finset.filter_subset _ _) (inducedHam I (ball A x.1 (r - r₂))))
                  (Finset.filter_subset _ _ x.2)).comp (symMulOp f_r)) := by
        ext X i j; simp [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, Finset.sum_sub_distrib]
      rw [hsum_c]
      refine le_trans (superOpHSNorm_sum_le _ _) ?_
      calc ∑ x ∈ (ball A z r₂).attach, superOpHSNorm _
          ≤ ∑ _x ∈ (ball A z r₂).attach, (2 * C_f * C_p * Real.exp (-c_p * ((r - r₂ : ℕ) : ℝ))) := by
            apply Finset.sum_le_sum; intro x _
            have h1 := superOpHSNorm_comm_symMulOp_le f_r
              (ckgParentSite D (Finset.filter_subset _ _ x.2) -
                ckgParentSite (embedOp (Finset.filter_subset _ _) (inducedHam I (ball A x.1 (r - r₂))))
                  (Finset.filter_subset _ _ x.2))
            have h2 := (hparent_bd I A x.1 (Finset.filter_subset _ _ x.2) (r - r₂)).2
            calc superOpHSNorm _ ≤ 2 * opNorm f_r * superOpHSNorm _ := h1
              _ ≤ 2 * C_f * (C_p * Real.exp (-c_p * ((r - r₂ : ℕ) : ℝ))) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hfr_norm zero_le_two) h2 (superOpHSNorm_nonneg _) (by positivity)
              _ = 2 * C_f * C_p * Real.exp (-c_p * ((r - r₂ : ℕ) : ℝ)) := by ring
        _ = ((ball A z r₂).card : ℝ) * (2 * C_f * C_p * Real.exp (-c_p * ((r - r₂ : ℕ) : ℝ))) := by
            rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
        _ ≤ ((2 * r₂ + 1) ^ d : ℝ) * (2 * C_f * C_p * Real.exp (-c_p * ((r - r₂ : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast proof_core_lattice_and_coloring.2.2.1 d A z r₂) (by positivity)
        _ = 2 * C_f * C_p * ((2 * r₂ + 1) ^ d : ℝ) * Real.exp (-c_p * ((r - r₂ : ℕ) : ℝ)) := by ring
    · -- Far terms `x ∈ A \ ball A z r₂`:
      have hsum_c : (symMulOp f_r).comp (∑ x ∈ (A \ ball A z r₂).attach, ckgParentSite D (Finset.sdiff_subset x.2)) -
          (∑ x ∈ (A \ ball A z r₂).attach, ckgParentSite D (Finset.sdiff_subset x.2)).comp (symMulOp f_r) =
          ∑ x ∈ (A \ ball A z r₂).attach,
            ((symMulOp f_r).comp (ckgParentSite D (Finset.sdiff_subset x.2)) -
              (ckgParentSite D (Finset.sdiff_subset x.2)).comp (symMulOp f_r)) := by
        ext X i j; simp [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, Finset.sum_sub_distrib]
      rw [hsum_c]
      refine le_trans (superOpHSNorm_sum_le _ _) ?_
      obtain ⟨N, hN⟩ := seqTwirl_mem_support_off (A \ ball A z r₁).toList hxs_r₁ f
      have hfar : ∀ x ∈ (A \ ball A z r₂).attach,
          superOpHSNorm ((symMulOp f_r).comp (ckgParentSite D (Finset.sdiff_subset x.2)) -
            (ckgParentSite D (Finset.sdiff_subset x.2)).comp (symMulOp f_r)) ≤
          2 * C_f * C_p * Real.exp c_p * Real.exp (-c_p * ((l1Dist x.1 z - r₁ : ℕ) : ℝ)) := fun x _ => by
        have hxA := (Finset.mem_sdiff.mp x.2).1
        have hxnot := (Finset.mem_sdiff.mp x.2).2
        have hgt : r₂ < l1Dist x.1 z := by
          by_contra hle; push_neg at hle
          apply hxnot; refine Finset.mem_filter.mpr ⟨hxA, ?_⟩
          rwa [(proof_core_lattice_and_coloring.1 d z x.1 x.1).2.1]
        let ρ : ℕ := l1Dist x.1 z - r₁ - 1
        let DB := embedOp (Finset.filter_subset _ _) (inducedHam I (ball A x.1 ρ))
        have hx_in_b : x.1 ∈ ball A x.1 ρ := Finset.mem_filter.mpr ⟨hxA, by rw [(proof_core_lattice_and_coloring.1 d x.1 x.1 x.1).1]; omega⟩
        have hdisj : Disjoint (A \ (A \ ball A z r₁).toList.toFinset) (ball A x.1 ρ) := by
          rw [Finset.disjoint_left]; intro u hu1 hu2
          have huA := (Finset.mem_sdiff.mp hu1).1
          have hunot := (Finset.mem_sdiff.mp hu1).2
          have hub : u ∈ ball A z r₁ := by
            by_contra hnb
            exact hunot (List.mem_toFinset.mpr (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨huA, hnb⟩)))
          have hd1 := (Finset.mem_filter.mp hub).2
          have hd2 := (Finset.mem_filter.mp hu2).2
          have htri := (proof_core_lattice_and_coloring.1 d x.1 u z).2.2.1
          have hsym := (proof_core_lattice_and_coloring.1 d z u u).2.1
          omega
        have hcomm0 : (symMulOp f_r).comp (ckgParentSite DB (Finset.sdiff_subset x.2)) =
            (ckgParentSite DB (Finset.sdiff_subset x.2)).comp (symMulOp f_r) := by
          dsimp only [f_r]; rw [hN]
          exact superOpSupportedIn_comm_symMulOp Finset.sdiff_subset (Finset.filter_subset _ _) hdisj N
            (superOpSupportedIn_ckgParentSite FA (Finset.filter_subset _ _) (inducedHam_isHermitian I _) hx_in_b)
        have hdiff_eq : (symMulOp f_r).comp (ckgParentSite D (Finset.sdiff_subset x.2)) -
              (ckgParentSite D (Finset.sdiff_subset x.2)).comp (symMulOp f_r) =
            (symMulOp f_r).comp (ckgParentSite D (Finset.sdiff_subset x.2) -
                ckgParentSite DB (Finset.sdiff_subset x.2)) -
            (ckgParentSite D (Finset.sdiff_subset x.2) -
                ckgParentSite DB (Finset.sdiff_subset x.2)).comp (symMulOp f_r) := by
          have h0 : (symMulOp f_r).comp (ckgParentSite DB (Finset.sdiff_subset x.2)) -
              (ckgParentSite DB (Finset.sdiff_subset x.2)).comp (symMulOp f_r) = 0 := sub_eq_zero.mpr hcomm0
          ext X i j
          have h0ij := congr_arg (fun T : SuperOp d q A => T X i j) h0
          simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.zero_apply, Matrix.sub_apply,
            Matrix.zero_apply, map_sub] at h0ij ⊢
          linear_combination h0ij
        rw [hdiff_eq]
        have h1 := superOpHSNorm_comm_symMulOp_le f_r
          (ckgParentSite D (Finset.sdiff_subset x.2) - ckgParentSite DB (Finset.sdiff_subset x.2))
        have h2 := (hparent_bd I A x.1 (Finset.sdiff_subset x.2) ρ).2
        have hexp_ρ : Real.exp (-c_p * (ρ : ℝ)) = Real.exp c_p * Real.exp (-c_p * ((l1Dist x.1 z - r₁ : ℕ) : ℝ)) := by
          rw [← Real.exp_add]; congr 1
          have hnat : l1Dist x.1 z - r₁ = ρ + 1 := by dsimp only [ρ]; omega
          rw [hnat, Nat.cast_add, Nat.cast_one]; ring
        calc superOpHSNorm _ ≤ 2 * opNorm f_r * superOpHSNorm _ := h1
          _ ≤ 2 * C_f * (C_p * Real.exp (-c_p * (ρ : ℝ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hfr_norm zero_le_two) h2 (superOpHSNorm_nonneg _) (by positivity)
          _ = 2 * C_f * C_p * Real.exp c_p * Real.exp (-c_p * ((l1Dist x.1 z - r₁ : ℕ) : ℝ)) := by rw [hexp_ρ]; ring
      calc ∑ x ∈ (A \ ball A z r₂).attach, superOpHSNorm _
          ≤ ∑ x ∈ (A \ ball A z r₂).attach, 2 * C_f * C_p * Real.exp c_p * Real.exp (-c_p * ((l1Dist x.1 z - r₁ : ℕ) : ℝ)) :=
            Finset.sum_le_sum hfar
        _ = (2 * C_f * C_p * Real.exp c_p) * ∑ x ∈ A \ ball A z r₂, Real.exp (-c_p * ((l1Dist x z - r₁ : ℕ) : ℝ)) := by
            rw [← Finset.mul_sum]; congr 1
            exact Finset.sum_attach (A \ ball A z r₂) (fun x => Real.exp (-c_p * ((l1Dist x z - r₁ : ℕ) : ℝ)))
        _ ≤ (2 * C_f * C_p * Real.exp c_p) * (C_sh * ((2 * r₂ + 3 : ℝ) ^ d) * Real.exp (-c_p * ((r₂ - r₁ : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (hsh2 A z r₁ r₂ hr₁_le_r₂) (by positivity)
        _ = 2 * C_f * C_p * Real.exp c_p * C_sh * ((2 * r₂ + 3 : ℝ) ^ d) * Real.exp (-c_p * ((r₂ - r₁ : ℕ) : ℝ)) := by ring
  -- Combine Part 1 and Part 2: case split on `r < 3` vs `3 ≤ r`!
  refine le_trans (superOpHSNorm_add_le _ _) (le_trans (add_le_add hpart1 hpart2) ?_)
  by_cases hr3 : r < 3
  · have hr2_le2 : r₂ ≤ 2 := by dsimp only [r₂]; omega
    have hr_pow : (r : ℝ) ^ θ_f ≤ 3 := by
      have hr3R : (r : ℝ) ≤ 3 := by exact_mod_cast hr3.le
      calc (r : ℝ) ^ θ_f ≤ (3 : ℝ) ^ θ_f := Real.rpow_le_rpow (Nat.cast_nonneg r) hr3R hθf0.le
        _ ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hθf1
        _ = 3 := Real.rpow_one _
    have hexp_ge : Real.exp (-c_c * 3) ≤ Real.exp (-c_c * (r : ℝ) ^ θ_f) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hbd_each :
        2 * C_f * C_p * ((2 * r₂ + 1) ^ d : ℝ) * Real.exp (-c_p * ((r - r₂ : ℕ) : ℝ)) +
        2 * C_f * C_p * Real.exp c_p * C_sh * ((2 * r₂ + 3 : ℝ) ^ d) * Real.exp (-c_p * ((r₂ - r₁ : ℕ) : ℝ)) +
        4 * C_f * C_p * Real.exp c_p * C_sh * S_f * Real.exp (-(c_f / 2) * (r₁ : ℝ) ^ θ_f) ≤
        C_c * Real.exp (-c_c * 3) := by
      have he1 : Real.exp (-c_p * ((r - r₂ : ℕ) : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (r - r₂)])
      have he2 : Real.exp (-c_p * ((r₂ - r₁ : ℕ) : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (r₂ - r₁)])
      have he3 : Real.exp (-(c_f / 2) * (r₁ : ℝ) ^ θ_f) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) r₁) θ_f])
      have hp1 : ((2 * r₂ + 1) ^ d : ℝ) ≤ (3 : ℝ) ^ d := by
        have h1 : (2 * r₂ + 1 : ℝ) ≤ 5 := by have : r₂ ≤ 1 := by dsimp only [r₂]; omega
                                             exact_mod_cast (show 2 * r₂ + 1 ≤ 5 by omega)
        have h2 : r₂ ≤ 1 := by dsimp only [r₂]; omega
        have h3 : (2 * r₂ + 1 : ℝ) ≤ 3 := by exact_mod_cast (show 2 * r₂ + 1 ≤ 3 by omega)
        exact_mod_cast pow_le_pow_left₀ (by positivity) h3 d
      have hp2 : ((2 * r₂ + 3 : ℝ) ^ d) ≤ (5 : ℝ) ^ d := by
        have h2 : r₂ ≤ 1 := by dsimp only [r₂]; omega
        have h3 : (2 * r₂ + 3 : ℝ) ≤ 5 := by exact_mod_cast (show 2 * r₂ + 3 ≤ 5 by omega)
        exact pow_le_pow_left₀ (by positivity) h3 d
      -- Note `2 * r₂ + 3 ≤ 2 * 0 + 7 = 7`, and `((2 * 0 + 7)^d) * exp 0 ≤ K_p1` so `(5 : ℝ)^d ≤ K_p1`!
      have h5_le : ((5 : ℝ) ^ d) ≤ K_p1 := by
        have h0 := hpoly1 0; simp only [Nat.cast_zero, mul_zero, zero_add, neg_zero, Real.exp_zero, mul_one] at h0
        exact le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (5 : ℝ) ≤ 7) d) h0
      have hterm1 : 2 * C_f * C_p * ((2 * r₂ + 1) ^ d : ℝ) * Real.exp (-c_p * ((r - r₂ : ℕ) : ℝ)) ≤
          2 * C_f * C_p * (3 : ℝ) ^ d := by
        calc _ ≤ 2 * C_f * C_p * ((3 : ℝ) ^ d) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hp1 (by positivity)) he1 (Real.exp_pos _).le (by positivity)
          _ = 2 * C_f * C_p * (3 : ℝ) ^ d := by ring
      have hterm2 : 2 * C_f * C_p * Real.exp c_p * C_sh * ((2 * r₂ + 3 : ℝ) ^ d) * Real.exp (-c_p * ((r₂ - r₁ : ℕ) : ℝ)) ≤
          2 * C_f * C_p * Real.exp c_p * C_sh * K_p1 := by
        calc _ ≤ 2 * C_f * C_p * Real.exp c_p * C_sh * K_p1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left (le_trans hp2 h5_le) (by positivity)) he2 (Real.exp_pos _).le (by positivity)
          _ = 2 * C_f * C_p * Real.exp c_p * C_sh * K_p1 := by ring
      have hterm3 : 4 * C_f * C_p * Real.exp c_p * C_sh * S_f * Real.exp (-(c_f / 2) * (r₁ : ℝ) ^ θ_f) ≤
          4 * C_f * C_p * Real.exp c_p * C_sh * S_f := by
        calc _ ≤ 4 * C_f * C_p * Real.exp c_p * C_sh * S_f * 1 :=
              mul_le_mul_of_nonneg_left he3 (by positivity)
          _ = _ := by ring
      have hC_cancel : (K_body + 2 * C_f * C_p * (3 : ℝ) ^ d +
          2 * C_f * C_p * Real.exp c_p * C_sh * K_p1 +
          4 * C_f * C_p * Real.exp c_p * C_sh * S_f) ≤ C_c * Real.exp (-c_c * 3) := by
        dsimp only [C_c]
        have hmul : Real.exp (c_c * 3) * Real.exp (-c_c * 3) = 1 := by
          rw [← Real.exp_add]; simp
        have hpos1 : 0 < Real.exp (-c_c * 3) := Real.exp_pos _
        rw [add_mul, mul_assoc _ (Real.exp (c_c * 3)) (Real.exp (-c_c * 3)), hmul, mul_one]; linarith
      have hK_nn : 0 ≤ K_body := by positivity
      calc 2 * C_f * C_p * ((2 * r₂ + 1) ^ d : ℝ) * Real.exp (-c_p * ((r - r₂ : ℕ) : ℝ)) +
            2 * C_f * C_p * Real.exp c_p * C_sh * ((2 * r₂ + 3 : ℝ) ^ d) * Real.exp (-c_p * ((r₂ - r₁ : ℕ) : ℝ)) +
            4 * C_f * C_p * Real.exp c_p * C_sh * S_f * Real.exp (-(c_f / 2) * (r₁ : ℝ) ^ θ_f)
          ≤ 2 * C_f * C_p * (3 : ℝ) ^ d + 2 * C_f * C_p * Real.exp c_p * C_sh * K_p1 +
            4 * C_f * C_p * Real.exp c_p * C_sh * S_f := add_le_add (add_le_add hterm1 hterm2) hterm3
        _ ≤ K_body + (2 * C_f * C_p * (3 : ℝ) ^ d + 2 * C_f * C_p * Real.exp c_p * C_sh * K_p1 +
            4 * C_f * C_p * Real.exp c_p * C_sh * S_f) := le_add_of_nonneg_left hK_nn
        _ = K_body + 2 * C_f * C_p * (3 : ℝ) ^ d + 2 * C_f * C_p * Real.exp c_p * C_sh * K_p1 +
            4 * C_f * C_p * Real.exp c_p * C_sh * S_f := by ring
        _ ≤ C_c * Real.exp (-c_c * 3) := hC_cancel
    exact le_trans hbd_each (mul_le_mul_of_nonneg_left hexp_ge (by positivity))
  · have hr_ge3 : 3 ≤ r := not_lt.mp hr3
    have hr_pow_le : (r : ℝ) ^ θ_f ≤ (r : ℝ) := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
      calc (r : ℝ) ^ θ_f ≤ (r : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 hθf1
        _ = (r : ℝ) := Real.rpow_one _
    have hdiff1 : (r : ℝ) / 4 ≤ ((r - r₂ : ℕ) : ℝ) := by
      have hnat : r ≤ 4 * (r - r₂) := by dsimp only [r₂]; omega
      have hR : (r : ℝ) ≤ 4 * ((r - r₂ : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hdiff2 : (r : ℝ) / 4 ≤ ((r₂ - r₁ : ℕ) : ℝ) := by
      have hnat : r ≤ 4 * (r₂ - r₁) := by
        dsimp only [r₁, r₂]
        set q := r / 3
        set rem := r % 3
        have hdiv : 3 * q + rem = r := Nat.div_add_mod r 3
        have hrem : rem < 3 := Nat.mod_lt r (by norm_num)
        have hq1 : 1 ≤ q := by omega
        have h2 : 2 * r / 3 = 2 * q + (2 * rem) / 3 := by
          have : 2 * r = 2 * rem + 3 * (2 * q) := by omega
          rw [this, Nat.add_mul_div_left _ _ (by norm_num : 0 < 3), add_comm]
        rw [h2]
        have hcases : rem = 0 ∨ rem = 1 ∨ rem = 2 := by omega
        rcases hcases with h0 | h1 | h2' <;> omega
      have hR : (r : ℝ) ≤ 4 * ((r₂ - r₁ : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hr1_ge : (r : ℝ) / 5 ≤ (r₁ : ℝ) := by
      have hdiv := Nat.div_add_mod r 3
      have hmod := Nat.mod_lt r (by norm_num : 0 < 3)
      have hnat : r ≤ 5 * r₁ := by dsimp only [r₁]; omega
      have hR : (r : ℝ) ≤ 5 * (r₁ : ℝ) := by exact_mod_cast hnat
      linarith
    have hpow1_le : ((2 * r₂ + 1) ^ d : ℝ) ≤ (2 : ℝ) ^ d * ((2 * ((r - r₂ : ℕ) : ℝ) + 7) ^ d) := by
      rw [← mul_pow]
      have h1 : (2 * r₂ + 1 : ℝ) ≤ 2 * (2 * ((r - r₂ : ℕ) : ℝ) + 7) := by
        have hnat : 2 * r₂ + 1 ≤ 4 * (r - r₂) + 14 := by dsimp only [r₂]; omega
        have hR : ((2 * r₂ + 1 : ℕ) : ℝ) ≤ ((4 * (r - r₂) + 14 : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hR; linarith
      exact_mod_cast pow_le_pow_left₀ (by positivity) h1 d
    have hpow2_le : ((2 * r₂ + 3 : ℝ) ^ d) ≤ (2 : ℝ) ^ d * ((2 * ((r₂ - r₁ : ℕ) : ℝ) + 7) ^ d) := by
      rw [← mul_pow]
      have h1 : (2 * r₂ + 3 : ℝ) ≤ 2 * (2 * ((r₂ - r₁ : ℕ) : ℝ) + 7) := by
        have hnat : 2 * r₂ + 3 ≤ 4 * (r₂ - r₁) + 14 := by dsimp only [r₁, r₂]; omega
        have hR : ((2 * r₂ + 3 : ℕ) : ℝ) ≤ ((4 * (r₂ - r₁) + 14 : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hR; linarith
      exact pow_le_pow_left₀ (by positivity) h1 d
    have hexp1_sp : Real.exp (-c_p * ((r - r₂ : ℕ) : ℝ)) =
        Real.exp (-(c_p / 2) * ((r - r₂ : ℕ) : ℝ)) * Real.exp (-(c_p / 2) * ((r - r₂ : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp2_sp : Real.exp (-c_p * ((r₂ - r₁ : ℕ) : ℝ)) =
        Real.exp (-(c_p / 2) * ((r₂ - r₁ : ℕ) : ℝ)) * Real.exp (-(c_p / 2) * ((r₂ - r₁ : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hcc1 : c_c ≤ c_p / 8 := min_le_left _ _
    have hcc2 : c_c ≤ c_f / 10 := min_le_right _ _
    have hexp_d1 : Real.exp (-(c_p / 2) * ((r - r₂ : ℕ) : ℝ)) ≤ Real.exp (-c_c * (r : ℝ) ^ θ_f) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) r) θ_f])
    have hexp_d2 : Real.exp (-(c_p / 2) * ((r₂ - r₁ : ℕ) : ℝ)) ≤ Real.exp (-c_c * (r : ℝ) ^ θ_f) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) r) θ_f])
    have hexp_r1 : Real.exp (-(c_f / 2) * (r₁ : ℝ) ^ θ_f) ≤ Real.exp (-c_c * (r : ℝ) ^ θ_f) := by
      apply Real.exp_le_exp.mpr
      have h1 : ((r : ℝ) / 5) ^ θ_f ≤ (r₁ : ℝ) ^ θ_f :=
        Real.rpow_le_rpow (by positivity) hr1_ge hθf0.le
      have h5 : (1 / 5 : ℝ) ≤ (1 / 5 : ℝ) ^ θ_f := by
        have hle5 : (5 : ℝ) ^ θ_f ≤ (5 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hθf1
        rw [Real.rpow_one] at hle5
        rw [one_div, Real.inv_rpow (by norm_num)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) hle5
      rw [div_eq_mul_inv, Real.mul_rpow (Nat.cast_nonneg _) (by positivity), mul_comm, ← one_div] at h1
      have hpow_ge : (1 / 5 : ℝ) * (r : ℝ) ^ θ_f ≤ (r₁ : ℝ) ^ θ_f :=
        le_trans (mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) r) θ_f)) h1
      nlinarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) r) θ_f]
    have ht1 : 2 * C_f * C_p * ((2 * r₂ + 1) ^ d : ℝ) * Real.exp (-c_p * ((r - r₂ : ℕ) : ℝ)) ≤
        2 * C_f * C_p * ((2 : ℝ) ^ d) * K_p1 * Real.exp (-c_c * (r : ℝ) ^ θ_f) := by
      rw [hexp1_sp]
      calc _ ≤ 2 * C_f * C_p * ((2 : ℝ) ^ d * ((2 * ((r - r₂ : ℕ) : ℝ) + 7) ^ d)) *
              (Real.exp (-(c_p / 2) * ((r - r₂ : ℕ) : ℝ)) * Real.exp (-(c_p / 2) * ((r - r₂ : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow1_le (by positivity)) (by positivity)
        _ = 2 * C_f * C_p * ((2 : ℝ) ^ d) *
              (((2 * ((r - r₂ : ℕ) : ℝ) + 7) ^ d) * Real.exp (-(c_p / 2) * ((r - r₂ : ℕ) : ℝ))) *
              Real.exp (-(c_p / 2) * ((r - r₂ : ℕ) : ℝ)) := by ring
        _ ≤ 2 * C_f * C_p * ((2 : ℝ) ^ d) * K_p1 * Real.exp (-c_c * (r : ℝ) ^ θ_f) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hpoly1 (r - r₂)) (by positivity)) hexp_d1 (Real.exp_pos _).le (by positivity)
    have ht2 : 2 * C_f * C_p * Real.exp c_p * C_sh * ((2 * r₂ + 3 : ℝ) ^ d) * Real.exp (-c_p * ((r₂ - r₁ : ℕ) : ℝ)) ≤
        2 * C_f * C_p * Real.exp c_p * C_sh * ((2 : ℝ) ^ d) * K_p1 * Real.exp (-c_c * (r : ℝ) ^ θ_f) := by
      rw [hexp2_sp]
      calc _ ≤ 2 * C_f * C_p * Real.exp c_p * C_sh * ((2 : ℝ) ^ d * ((2 * ((r₂ - r₁ : ℕ) : ℝ) + 7) ^ d)) *
              (Real.exp (-(c_p / 2) * ((r₂ - r₁ : ℕ) : ℝ)) * Real.exp (-(c_p / 2) * ((r₂ - r₁ : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow2_le (by positivity)) (by positivity)
        _ = 2 * C_f * C_p * Real.exp c_p * C_sh * ((2 : ℝ) ^ d) *
              (((2 * ((r₂ - r₁ : ℕ) : ℝ) + 7) ^ d) * Real.exp (-(c_p / 2) * ((r₂ - r₁ : ℕ) : ℝ))) *
              Real.exp (-(c_p / 2) * ((r₂ - r₁ : ℕ) : ℝ)) := by ring
        _ ≤ 2 * C_f * C_p * Real.exp c_p * C_sh * ((2 : ℝ) ^ d) * K_p1 * Real.exp (-c_c * (r : ℝ) ^ θ_f) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hpoly1 (r₂ - r₁)) (by positivity)) hexp_d2 (Real.exp_pos _).le (by positivity)
    have ht3 : 4 * C_f * C_p * Real.exp c_p * C_sh * S_f * Real.exp (-(c_f / 2) * (r₁ : ℝ) ^ θ_f) ≤
        4 * C_f * C_p * Real.exp c_p * C_sh * S_f * Real.exp (-c_c * (r : ℝ) ^ θ_f) :=
      mul_le_mul_of_nonneg_left hexp_r1 (by positivity)
    have hK_le_C : K_body ≤ C_c := by
      dsimp only [C_c]
      have h1 : (1 : ℝ) ≤ Real.exp (c_c * 3) := Real.one_le_exp (by positivity)
      have hnn : 0 ≤ K_body := by positivity
      have hadd : 0 ≤ 2 * C_f * C_p * (3 : ℝ) ^ d + 2 * C_f * C_p * Real.exp c_p * C_sh * K_p1 +
          4 * C_f * C_p * Real.exp c_p * C_sh * S_f := by positivity
      nlinarith
    calc _ ≤ K_body * Real.exp (-c_c * (r : ℝ) ^ θ_f) := by dsimp only [K_body]; linarith
      _ ≤ C_c * Real.exp (-c_c * (r : ℝ) ^ θ_f) := mul_le_mul_of_nonneg_right hK_le_C (Real.exp_pos _).le

/-! #### 4. Main Section 6 Theorem: `second_transport_local_generator_exists` -/

lemma adFunc_sech_embedOp (FA : HyperbolicFourierFacts)
    {d q : ℕ} {A Λ : Finset (Site d)} (hA : A ⊆ Λ)
    {D_A : Op d q A} (hDA : D_A.IsHermitian) (P_A : Op d q A) :
    adFunc (embedOp hA D_A) sechFn (embedOp hA P_A) = embedOp hA (adFunc D_A sechFn P_A) := by
  have hD : (embedOp hA D_A).IsHermitian := embedOp_isHermitian hA hDA
  rw [adFunc_sech_eq_integral FA hD, adFunc_sech_eq_integral FA hDA, embedOp_smul]
  congr 1
  let embCLM : Op d q A →L[ℂ] Op d q Λ :=
    ({ toFun := embedOp hA
       map_add' := embedOp_add hA
       map_smul' := embedOp_smul hA } : Op d q A →ₗ[ℂ] Op d q Λ).toContinuousLinearMap
  have hint : MeasureTheory.Integrable (fun v : ℝ =>
      (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) • alphaConj D_A (Complex.I * (v : ℂ)) P_A) := by
    have hcont : Continuous (fun v : ℝ =>
        (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) • alphaConj D_A (Complex.I * (v : ℂ)) P_A) :=
      (Complex.continuous_ofReal.comp ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).inv₀
        fun v => (Real.cosh_pos _).ne')).smul (continuous_alphaConj_imag D_A P_A)
    refine (integrable_inv_cosh_two_pi.mul_const (opNorm P_A)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
    exact mul_le_mul_of_nonneg_left (opNorm_alphaConj_imag_le hDA v P_A) (inv_nonneg.mpr (Real.cosh_pos _).le)
  have hcomm := embCLM.integral_comp_comm hint
  have hemb_eval : ∀ M : Op d q A, embCLM M = embedOp hA M := fun M => by
    simp only [embCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  change _ = embCLM (∫ v : ℝ, _)
  rw [← hcomm]
  congr 1; funext v
  rw [hemb_eval, embedOp_smul, alphaConj_embedOp hA D_A P_A]

set_option maxHeartbeats 800000 in
/-- Uniform local second-transport generator on every subregion `A ⊆ Λ` and center `z ∈ A`
for `I_A := restrictInteraction I A`, supplying all hypotheses of `unitary_ode_path_Icc`
and CDL Appendix C (`cdl_lem_c6_modular_potential`, `cdl_lem_c2_c5_decomp`, `quasilocalNorm_leftMulOp_of_ball_approx`). -/
theorem second_transport_local_generator_exists {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (LR : PropagationFacts d q r₀ J) (FA : HyperbolicFourierFacts)
    (CDL : SamplerFacts d q r₀ J)
    (hLem71 :
      (∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
          ∀ (y : Site d) (_hy : y ∈ Λ) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
            let D := partialInsertionHam I Λ y s
            let σ := gibbsState D
            ∀ (x : Site d) (_hx : x ∈ Λ) (r : ℕ) (O : Op d q (ball Λ x r)) (t : ℝ),
              C * (1 + (r : ℝ)) ≤ t →
              let Oe := embedOp (Finset.filter_subset _ _) O
              let centered := Oe - (σ * Oe).trace • (1 : Op d q Λ)
              opNorm (evolveHeis D t centered) ≤ C * Real.exp (-c * Real.sqrt t) * opNorm O) ∧
      (∀ (C_x c_x θ_x : ℝ), 0 < C_x → 0 < c_x → 0 < θ_x → θ_x ≤ 1 →
        ∃ C_p c_p θ_p : ℝ, 0 < C_p ∧ 0 < c_p ∧ 0 < θ_p ∧ θ_p ≤ 1 ∧
          ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
            ∀ (y : Site d) (_hy : y ∈ Λ) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
              let D := partialInsertionHam I Λ y s
              let σ := gibbsState D
              ∀ (x : Site d) (_hx : x ∈ Λ) (X : Op d q Λ),
                (σ * X).trace = 0 → opNorm X ≤ C_x →
                (∀ r : ℕ, ∃ Xr : Op d q (ball Λ x r),
                  opNorm (X - embedOp (Finset.filter_subset _ _) Xr) ≤
                    C_x * Real.exp (-c_x * (r : ℝ) ^ θ_x)) →
                MeasureTheory.IntegrableOn (fun t : ℝ => evolveHeis D t X) (Set.Ici (0 : ℝ)) ∧
                let P : Op d q Λ := ∫ t in Set.Ici (0 : ℝ), evolveHeis D t X
                opNorm P ≤ C_p ∧
                ∀ R : ℕ, ∃ PR : Op d q (ball Λ x R),
                  opNorm (P - embedOp (Finset.filter_subset _ _) PR) ≤
                    C_p * Real.exp (-c_p * (R : ℝ) ^ θ_p))) :
    ∃ (C_g c_g θ_g C_p c_p θ_p : ℝ),
      0 < C_g ∧ 0 < c_g ∧ 0 < θ_g ∧ θ_g ≤ 1 ∧
      0 < C_p ∧ 0 < c_p ∧ 0 < θ_p ∧ θ_p ≤ 1 ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
        ∀ (A : Finset (Site d)) (hA : A ⊆ Λ) (z : Site d), z ∈ A →
          let I_A := restrictInteraction I A
          let D_Λ (s : ℝ) : Op d q Λ := partialInsertionHam I_A Λ z s
          ∃ (W f P : ℝ → Op d q Λ),
            (∀ s ∈ Set.Icc (0 : ℝ) 1, (W s)ᴴ = -W s ∧ (f s).IsHermitian ∧ (P s).IsHermitian ∧
              f s = -(1 / 2 : ℂ) • adFunc (D_Λ s) sechFn (P s)) ∧
            (∀ s ∈ Set.Icc (0 : ℝ) 1,
              opNorm (P s) ≤ C_p ∧
              ∀ R : ℕ, ∃ PR : Op d q (ball Λ z R),
                opNorm (P s - embedOp (Finset.filter_subset _ _) PR) ≤
                  C_p * Real.exp (-c_p * (R : ℝ) ^ θ_p)) ∧
            let G (s : ℝ) : SuperOp d q Λ := secondTransportGen (D_Λ s) (W s) (f s)
            (∀ X : Op d q Λ, ContinuousOn (fun s => G s X) (Set.Icc (0 : ℝ) 1)) ∧
            (∀ s ∈ Set.Icc (0 : ℝ) 1,
              HasDerivAt (fun t => gibbsPurif (D_Λ t)) (G s (gibbsPurif (D_Λ s))) s) ∧
            (∀ s ∈ Set.Icc (0 : ℝ) 1, PreservesHermitian (G s)) ∧
            (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X Y, hsInner (G s X) Y = -hsInner X (G s Y)) ∧
            (∀ r : ℕ, ∃ Gr : ℝ → SuperOp d q Λ,
              (∀ X : Op d q Λ, ContinuousOn (fun s => Gr s X) (Set.Icc (0 : ℝ) 1)) ∧
              (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X Y, hsInner (Gr s X) Y = -hsInner X (Gr s Y)) ∧
              (∀ s ∈ Set.Icc (0 : ℝ) 1,
                SuperOpSupportedIn (ball Λ z r) (Finset.filter_subset _ _) (Gr s) ∧
                superOpHSNorm (G s - Gr s) ≤ C_g * Real.exp (-c_g * (r : ℝ) ^ θ_g))) := by
  obtain ⟨C_71, c_71, hC71, hc71, h71a⟩ := hLem71.1
  obtain ⟨C_ge, c_ge, hCge, hcge, hge_lr⟩ := opNorm_sub_seqTwirl_adFunc_gEff LR FA
  obtain ⟨C_w, c_w, hCw, hcw, hw_lr⟩ := opNorm_sub_seqTwirl_adFunc_wFn LR FA
  let Jp : ℝ := max J 1
  have hJp_pos : 0 < Jp := lt_of_lt_of_le zero_lt_one (le_max_right J 1)
  have hJ_le_Jp : J ≤ Jp := le_max_left J 1
  let C_x : ℝ := (C_ge * ((2 * r₀ + 1) ^ d : ℝ) * Jp + 4 * Jp + 1) * Real.exp (c_ge * (r₀ : ℝ))
  have hCx_pos : 0 < C_x := by positivity
  obtain ⟨C_p1, c_p, θ_p, hCp1, hcp, hθp0, hθp1, h71b⟩ := hLem71.2 C_x c_ge 1 hCx_pos hcge one_pos le_rfl
  obtain ⟨C_P_norm, hCPnorm, hPnorm_bd⟩ := opNorm_poisson_le_of_exp_tails Fam CDL C_71 c_71 C_x c_ge hC71 hc71 hCx_pos hcge h71a
  let C_p : ℝ := max C_p1 C_P_norm
  have hCp_pos : 0 < C_p := lt_of_lt_of_le hCp1 (le_max_left _ _)
  obtain ⟨C_f, c_f, hCf, hcf, hf_lr⟩ := f_ball_approx_from_P LR FA C_p c_p θ_p hCp_pos hcp hθp0 hθp1
  obtain ⟨C_c, c_c, hCc, hcc, hcomm_lr⟩ := comm_symMulOp_ckgParent_loc_error LR FA CDL C_f c_f θ_p hCf hcf hθp0 hθp1
  let θ_g : ℝ := θ_p
  let c_g : ℝ := min c_w c_c
  have hcg_pos : 0 < c_g := lt_min hcw hcc
  -- Uniform `W` tail constant: `2 * (C_w * (2 r₀ + 1)^d * Jp + 4 * (2 * Jp)) * exp(c_w * (r₀ + 1))`!
  let K_w : ℝ := (2 * C_w * ((2 * r₀ + 1) ^ d : ℝ) * Jp + 8 * Jp) * Real.exp (c_w * ((r₀ : ℝ) + 1))
  let C_g : ℝ := K_w + C_c
  refine ⟨C_g, c_g, θ_g, C_p, c_p, θ_p, by positivity, hcg_pos, hθp0, hθp1, hCp_pos, hcp, hθp0, hθp1, ?_⟩
  intro I Λ hFam A hA z hz I_A D_Λ
  have hFamA : Fam.mem I A := Fam.closed_subregion I Λ A hFam hA ⟨z, hz⟩
  haveI : Nonempty (Config d q A) := ⟨fun _ => ⟨0, by positivity⟩⟩
  haveI : Nonempty (Config d q Λ) := ⟨fun _ => ⟨0, by positivity⟩⟩
  let D_A : ℝ → Op d q A := fun s => partialInsertionHam I A z s
  let V_A : Op d q A := incidentTerms I A z
  have hVA_herm : V_A.IsHermitian := incidentTerms_isHermitian I A z
  have hVA_norm : opNorm V_A ≤ J := opNorm_incidentTerms_le I A z
  have hDA_herm : ∀ s : ℝ, (D_A s).IsHermitian := fun s => partialInsertionHam_isHermitian I A z s
  have hDA_eq_DΛ : ∀ s : ℝ, D_Λ s = embedOp hA (D_A s) := fun s => partialInsertionHam_restrictInteraction I hA z s
  have hDA_cont : ContinuousOn D_A (Set.Icc (0 : ℝ) 1) := by
    have hlin : D_A = fun s : ℝ => (inducedHam I A - V_A) + (s : ℂ) • V_A := by
      funext s; exact partialInsertionHam_eq_linear I A z s
    rw [hlin]
    let smCLM : ℂ →L[ℂ] Op d q A := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) V_A
    exact continuousOn_const.add (smCLM.continuous.comp Complex.continuous_ofReal).continuousOn
  let X_A : ℝ → Op d q A := fun s => V_A - (gibbsState (D_A s) * V_A).trace • (1 : Op d q A)
  let X_eff : ℝ → Op d q A := fun s => adFunc (D_A s) gEffFn (X_A s)
  let W_A : ℝ → Op d q A := fun s => adFunc (D_A s) wFn (X_A s)
  let P_A : ℝ → Op d q A := fun s => ∫ t in Set.Ici (0 : ℝ), evolveHeis (D_A s) t (X_eff s)
  let f_A : ℝ → Op d q A := fun s => -(1 / 2 : ℂ) • adFunc (D_A s) sechFn (P_A s)
  -- Key algebraic simplifications for `X_eff` and `W_A`!
  have had_one : ∀ (s : ℝ) (fn : ℝ → ℝ), adFunc (D_A s) fn (1 : Op d q A) = (fn 0 : ℂ) • (1 : Op d q A) := fun s fn => by
    have hDs := hDA_herm s
    unfold adFunc; simp only [hDs, ↓reduceDIte, Matrix.mul_one]
    have hU := Matrix.mem_unitaryGroup_iff'.mp hDs.eigenvectorUnitary.2
    have hU2 := Matrix.mem_unitaryGroup_iff.mp hDs.eigenvectorUnitary.2
    have h1 : (hDs.eigenvectorUnitary : Op d q A)ᴴ * (hDs.eigenvectorUnitary : Op d q A) = 1 := hU
    rw [h1]
    have hM : (Matrix.of fun i j => (fn (hDs.eigenvalues i - hDs.eigenvalues j) : ℂ) * (1 : Op d q A) i j) =
        (fn 0 : ℂ) • (1 : Op d q A) := by
      ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs with hij
      · subst hij; simp
      · simp
    have hU2' : (hDs.eigenvectorUnitary : Op d q A) * (hDs.eigenvectorUnitary : Op d q A)ᴴ = 1 := hU2
    rw [hM, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU2']
  have had_sub_smul : ∀ (s : ℝ) (fn : ℝ → ℝ) (A₁ A₂ : Op d q A) (c : ℂ),
      adFunc (D_A s) fn (A₁ - c • A₂) = adFunc (D_A s) fn A₁ - c • adFunc (D_A s) fn A₂ := fun s fn A₁ A₂ c => by
    have hDs := hDA_herm s
    unfold adFunc; simp only [hDs, ↓reduceDIte]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j
    simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]; ring
  have hXeff_eq : ∀ s : ℝ, X_eff s = adFunc (D_A s) gEffFn V_A - (gibbsState (D_A s) * V_A).trace • (1 : Op d q A) := fun s => by
    dsimp only [X_eff, X_A]
    rw [had_sub_smul, had_one, gEffFn_zero]; simp
  have hWA_eq : ∀ s : ℝ, W_A s = adFunc (D_A s) wFn V_A := fun s => by
    dsimp only [W_A, X_A]
    rw [had_sub_smul, had_one, wFn_zero]; simp
  -- Hermiticity, trace-zero, norm, and ball-tail properties of `X_eff s` for `s ∈ [0, 1]`:
  have htr_le : ∀ (s : ℝ) (M : Op d q A), ‖(gibbsState (D_A s) * M).trace‖ ≤ opNorm M := fun s M => by
    rw [Matrix.trace_mul_comm]
    have hst := gibbsState_isState (hDA_herm s)
    have h1 := norm_trace_mul_le_opNorm_mul_trNorm_herm M hst.1.isHermitian
    rwa [trNorm_isState hst, mul_one] at h1
  have htr_real : ∀ s : ℝ, ((gibbsState (D_A s) * V_A).trace).im = 0 := fun s => by
    have hst := (gibbsState_isState (hDA_herm s)).1.isHermitian
    have hconj : star (gibbsState (D_A s) * V_A).trace = (gibbsState (D_A s) * V_A).trace := by
      have h1 : ((gibbsState (D_A s) * V_A)ᴴ).trace = star (gibbsState (D_A s) * V_A).trace := by
        simp [Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply]
      rw [← h1, Matrix.conjTranspose_mul, hst.eq, hVA_herm.eq, Matrix.trace_mul_comm]
    exact Complex.conj_eq_iff_im.mp hconj
  have hXA_herm : ∀ s : ℝ, (X_A s).IsHermitian := fun s => by
    dsimp only [X_A]
    refine hVA_herm.sub ?_
    change (((gibbsState (D_A s) * V_A).trace) • (1 : Op d q A))ᴴ = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
      Complex.conj_eq_iff_im.mpr (htr_real s)]
  have hXeff_herm : ∀ s : ℝ, (X_eff s).IsHermitian := fun s =>
    adFunc_isHermitian_of_even (hDA_herm s) (hXA_herm s) gEffFn_neg
  have hWA_skew : ∀ s : ℝ, (W_A s)ᴴ = -W_A s := fun s =>
    adFunc_skewHermitian_of_odd (hDA_herm s) (hXA_herm s) wFn_neg
  have hXeff_tr0 : ∀ s : ℝ, (gibbsState (D_A s) * X_eff s).trace = 0 := fun s => by
    dsimp only [X_eff]
    rw [trace_gibbsState_mul_adFunc (hDA_herm s) gEffFn, gEffFn_zero, Complex.ofReal_one, one_mul]
    dsimp only [X_A]
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
      gibbsState_trace_one (hDA_herm s), smul_eq_mul, mul_one, sub_self]
  have hXeff_norm : ∀ s : ℝ, opNorm (X_eff s) ≤ 2 * J := fun s => by
    rw [hXeff_eq s]
    have h1 := le_trans (opNorm_adFunc_gEff_le FA (hDA_herm s) V_A) hVA_norm
    have h2 : opNorm ((gibbsState (D_A s) * V_A).trace • (1 : Op d q A)) ≤ J := by
      rw [opNorm_smul]
      have h1_le : opNorm (1 : Op d q A) ≤ 1 := by
        rw [opNorm]; exact norm_one.le
      calc ‖(gibbsState (D_A s) * V_A).trace‖ * opNorm (1 : Op d q A)
          ≤ ‖(gibbsState (D_A s) * V_A).trace‖ * 1 := mul_le_mul_of_nonneg_left h1_le (norm_nonneg _)
        _ = ‖(gibbsState (D_A s) * V_A).trace‖ := mul_one _
        _ ≤ J := le_trans (htr_le s V_A) hVA_norm
    linarith [opNorm_sub_le (adFunc (D_A s) gEffFn V_A) ((gibbsState (D_A s) * V_A).trace • (1 : Op d q A))]
  -- Support of `V_A` in `ball A z r₀` via `V₀ := incidentTerms I (ball A z r₀) z`!
  let V₀ : Op d q (ball A z r₀) := incidentTerms I (ball A z r₀) z
  have hV₀_norm : opNorm V₀ ≤ J := opNorm_incidentTerms_le I (ball A z r₀) z
  have hV₀_eq : V_A = embedOp (Finset.filter_subset _ _) V₀ := by
    have hball_sub_A : ball A z r₀ ⊆ A := Finset.filter_subset _ _
    have hterm_zero : ∀ Z ∈ A.powerset.filter (fun Z => z ∈ Z), ¬ Z ⊆ ball A z r₀ → I.term Z = 0 := fun Z hZ hnot => by
      have hZA : Z ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hZ).1
      have hzZ : z ∈ Z := (Finset.mem_filter.mp hZ).2
      rw [Finset.not_subset] at hnot
      obtain ⟨w, hwZ, hwnot⟩ := hnot
      have hgt : r₀ < l1Dist z w := by
        by_contra hle; push_neg at hle
        exact hwnot (Finset.mem_filter.mpr ⟨hZA hwZ, hle⟩)
      have hdiam : l1Dist z w ≤ diam Z := by
        unfold diam
        exact Finset.le_sup (f := fun p : Site d × Site d => l1Dist p.1 p.2) (b := (z, w))
          (Finset.mem_product.mpr ⟨hzZ, hwZ⟩)
      exact I.term_range Z (lt_of_lt_of_le hgt hdiam)
    have hemb_sum : ∀ {ι : Type} (s : Finset ι) (g : ι → Op d q (ball A z r₀)),
        embedOp hball_sub_A (∑ i ∈ s, g i) = ∑ i ∈ s, embedOp hball_sub_A (g i) := fun s g => by
      classical
      induction s using Finset.induction_on with
      | empty => simp [embedOp_zero]
      | insert a s ha ih => rw [Finset.sum_insert ha, embedOp_add hball_sub_A, ih, Finset.sum_insert ha]
    dsimp only [V_A, V₀, incidentTerms]
    have hRHS := hemb_sum ((ball A z r₀).powerset.filter (fun Z => z ∈ Z)).attach
      (fun (Z : { Z // Z ∈ (ball A z r₀).powerset.filter (fun Z => z ∈ Z) }) =>
        embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1))
    change _ = embedOp hball_sub_A (∑ Z ∈ ((ball A z r₀).powerset.filter (fun Z => z ∈ Z)).attach,
      embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1))
    rw [hRHS]
    have hL : ∑ Z ∈ (A.powerset.filter (fun Z => z ∈ Z)).attach,
          embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1) =
        ∑ Z ∈ A.powerset.filter (fun Z => z ∈ Z),
          if hZ : Z ⊆ A then embedOp hZ (I.term Z) else 0 := by
      rw [← Finset.sum_attach (A.powerset.filter (fun Z => z ∈ Z))
        (fun Z => if hZ : Z ⊆ A then embedOp hZ (I.term Z) else 0)]
      apply Finset.sum_congr rfl; intro Z _
      simp [Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1]
    have hR : ∑ Z ∈ ((ball A z r₀).powerset.filter (fun Z => z ∈ Z)).attach,
          embedOp hball_sub_A (embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1)) =
        ∑ Z ∈ (ball A z r₀).powerset.filter (fun Z => z ∈ Z),
          if hZ : Z ⊆ A then embedOp hZ (I.term Z) else 0 := by
      rw [← Finset.sum_attach ((ball A z r₀).powerset.filter (fun Z => z ∈ Z))
        (fun Z => if hZ : Z ⊆ A then embedOp hZ (I.term Z) else 0)]
      apply Finset.sum_congr rfl; intro Z _
      have hZB : Z.1 ⊆ ball A z r₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1
      have hZA : Z.1 ⊆ A := hZB.trans hball_sub_A
      simp only [hZA, ↓reduceDIte]
      exact (embedOp_trans hZB hball_sub_A (I.term Z.1)).symm
    rw [hL, hR]
    symm
    apply Finset.sum_subset (Finset.filter_subset_filter _ (Finset.powerset_mono.mpr hball_sub_A))
    intro Z hZ hZnot
    have hnot : ¬ Z ⊆ ball A z r₀ := fun h =>
      hZnot (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h, (Finset.mem_filter.mp hZ).2⟩)
    split_ifs with hZA
    · rw [hterm_zero Z hZ hnot, embedOp_zero]
    · rfl
  -- Ball tails of `X_eff s` around `z` in `A` for `s ∈ [0, 1]`:
  have hXeff_tails : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∀ r : ℕ, ∃ Xr : Op d q (ball A z r),
        opNorm (X_eff s - embedOp (Finset.filter_subset _ _) Xr) ≤ C_x * Real.exp (-c_ge * (r : ℝ)) := by
    intro s hs r
    let xs := (A \ ball A z r).toList
    have hxs : ∀ y ∈ xs, y ∈ A := fun y hy => (Finset.mem_sdiff.mp (Finset.mem_toList.mp hy)).1
    obtain ⟨N, hN⟩ := seqTwirl_mem_support_off xs hxs (X_eff s)
    have hsub : A \ xs.toFinset ⊆ ball A z r := by
      intro x hx
      have hxA := (Finset.mem_sdiff.mp hx).1
      have hxnot := (Finset.mem_sdiff.mp hx).2
      by_contra hnb
      exact hxnot (List.mem_toFinset.mpr (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hxA, hnb⟩)))
    have hbr : ball A z r ⊆ A := Finset.filter_subset _ _
    refine ⟨embedOp hsub N, ?_⟩
    change opNorm (X_eff s - embedOp hbr (embedOp hsub N)) ≤ _
    rw [← embedOp_trans hsub hbr N, ← hN]
    by_cases hr0 : r < r₀
    · have htriv : opNorm (X_eff s - seqTwirl xs (X_eff s)) ≤ 4 * J :=
        le_trans (opNorm_sub_seqTwirl_le_two xs hxs (X_eff s)) (by linarith [hXeff_norm s])
      have hexp : Real.exp (c_ge * (r₀ : ℝ)) * Real.exp (-c_ge * (r : ℝ)) ≥ 1 := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by
          have hrle : (r : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr0.le
          nlinarith)
      have hC_ge : 4 * J ≤ C_x * Real.exp (-c_ge * (r : ℝ)) := by
        dsimp only [C_x]
        have hpos1 : 0 ≤ C_ge * ((2 * r₀ + 1) ^ d : ℝ) * Jp + 1 := by positivity
        have h4 : 4 * J ≤ 4 * Jp := by linarith
        have hsum : 4 * Jp ≤ C_ge * ((2 * r₀ + 1) ^ d : ℝ) * Jp + 4 * Jp + 1 := by linarith
        calc 4 * J ≤ 4 * Jp := h4
          _ = 4 * Jp * 1 := by ring
          _ ≤ (C_ge * ((2 * r₀ + 1) ^ d : ℝ) * Jp + 4 * Jp + 1) *
                (Real.exp (c_ge * (r₀ : ℝ)) * Real.exp (-c_ge * (r : ℝ))) :=
              mul_le_mul hsum hexp zero_le_one (by positivity)
          _ = _ := by ring
      exact le_trans htriv hC_ge
    · have hr0_le : r₀ ≤ r := not_lt.mp hr0
      have hfix1 : seqTwirl xs ((gibbsState (D_A s) * V_A).trace • (1 : Op d q A)) =
          (gibbsState (D_A s) * V_A).trace • (1 : Op d q A) := by
        rw [seqTwirl_smul xs hxs]
        congr 1
        have h1_emb : (1 : Op d q A) = embedOp (Finset.empty_subset A) (1 : Op d q ∅) := (embedOp_one _).symm
        rw [h1_emb]
        exact seqTwirl_fixes_embedOp (Finset.empty_subset A) xs hxs (fun _ _ => Finset.notMem_empty _) 1
      have hdiff_eq : X_eff s - seqTwirl xs (X_eff s) =
          adFunc (D_A s) gEffFn V_A - seqTwirl xs (adFunc (D_A s) gEffFn V_A) := by
        rw [hXeff_eq s, seqTwirl_sub xs hxs, hfix1]; abel
      rw [hdiff_eq, hV₀_eq]
      let I_s : Interaction d q r₀ J := scaleIncidentInteraction I z s hs
      have hDs_eq : D_A s = inducedHam I_s A := (inducedHam_scaleIncidentInteraction I A z s hs).symm
      rw [hDs_eq]
      have hlr := hge_lr I_s A z r₀ r hr0_le V₀
      have hexp_shift : Real.exp (-c_ge * ((r - r₀ : ℕ) : ℝ)) =
          Real.exp (c_ge * (r₀ : ℝ)) * Real.exp (-c_ge * (r : ℝ)) := by
        rw [← Real.exp_add]; congr 1
        have hsubR : ((r - r₀ : ℕ) : ℝ) = (r : ℝ) - (r₀ : ℝ) := Nat.cast_sub hr0_le
        rw [hsubR]; ring
      refine le_trans hlr ?_
      rw [hexp_shift]
      have h1 : C_ge * ((2 * r₀ + 1) ^ d : ℝ) * opNorm V₀ ≤ C_ge * ((2 * r₀ + 1) ^ d : ℝ) * Jp :=
        mul_le_mul_of_nonneg_left (le_trans hV₀_norm hJ_le_Jp) (by positivity)
      have h2 : C_ge * ((2 * r₀ + 1) ^ d : ℝ) * Jp ≤ C_ge * ((2 * r₀ + 1) ^ d : ℝ) * Jp + 4 * Jp + 1 := by
        linarith [hJp_pos]
      dsimp only [C_x]
      calc C_ge * ((2 * r₀ + 1) ^ d : ℝ) * opNorm V₀ * (Real.exp (c_ge * (r₀ : ℝ)) * Real.exp (-c_ge * (r : ℝ)))
          ≤ (C_ge * ((2 * r₀ + 1) ^ d : ℝ) * Jp + 4 * Jp + 1) * (Real.exp (c_ge * (r₀ : ℝ)) * Real.exp (-c_ge * (r : ℝ))) :=
            mul_le_mul_of_nonneg_right (le_trans h1 h2) (by positivity)
        _ = _ := by ring
  -- Apply Lemma 7.1(b) and `opNorm_poisson_le_of_exp_tails` to `X_eff s` on `A` for `s ∈ [0, 1]`!
  have hXeff_Cx : ∀ s ∈ Set.Icc (0 : ℝ) 1, opNorm (X_eff s) ≤ C_x := fun s _ => by
    have h1 : 2 * J ≤ 4 * Jp := by linarith [I.hJ]
    have h2 : (1 : ℝ) ≤ Real.exp (c_ge * (r₀ : ℝ)) := Real.one_le_exp (by positivity)
    dsimp only [C_x]
    have hnn : 0 ≤ C_ge * ((2 * r₀ + 1) ^ d : ℝ) * Jp + 4 * Jp + 1 := by positivity
    nlinarith [hXeff_norm s, show 0 ≤ C_ge * ((2 * r₀ + 1) ^ d : ℝ) * Jp by positivity]
  have hPA_71b : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      MeasureTheory.IntegrableOn (fun t : ℝ => evolveHeis (D_A s) t (X_eff s)) (Set.Ici (0 : ℝ)) ∧
      ∀ R : ℕ, ∃ PR : Op d q (ball A z R),
        opNorm (P_A s - embedOp (Finset.filter_subset _ _) PR) ≤ C_p * Real.exp (-c_p * (R : ℝ) ^ θ_p) := fun s hs => by
    have h7 := h71b I A hFamA z hz s hs z hz (X_eff s) (hXeff_tr0 s) (hXeff_Cx s hs)
      (fun r => by simpa [Real.rpow_one] using hXeff_tails s hs r)
    refine ⟨h7.1, fun R => ?_⟩
    obtain ⟨PR, hPR⟩ := h7.2.2 R
    exact ⟨PR, le_trans hPR (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩
  have hPA_norm : ∀ s ∈ Set.Icc (0 : ℝ) 1, opNorm (P_A s) ≤ C_p := fun s hs =>
    le_trans (hPnorm_bd I A hFamA z hz s hs (X_eff s) (hXeff_tr0 s) (hXeff_Cx s hs)
      (hXeff_tails s hs) (hPA_71b s hs).1) (le_max_right _ _)
  -- Hermiticity of `P_A s` and `f_A s`:
  have hPA_herm : ∀ s ∈ Set.Icc (0 : ℝ) 1, (P_A s).IsHermitian := fun s hs => by
    let starCLM : Op d q A →L[ℝ] Op d q A :=
      LinearMap.mkContinuous
        { toFun := Matrix.conjTranspose
          map_add' := Matrix.conjTranspose_add
          map_smul' := fun r M => by ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul] } 1
        fun M => by rw [one_mul]; exact (opNorm_conjTranspose M).le
    unfold Matrix.IsHermitian
    change starCLM (∫ t in Set.Ici (0 : ℝ), evolveHeis (D_A s) t (X_eff s)) =
      ∫ t in Set.Ici (0 : ℝ), evolveHeis (D_A s) t (X_eff s)
    rw [← starCLM.integral_comp_comm (hPA_71b s hs).1]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ici; intro t _
    change (expSuperOp (ckgLHeis (D_A s)) t (X_eff s))ᴴ = expSuperOp (ckgLHeis (D_A s)) t (X_eff s)
    rw [← evolveHeis_preservesHermitian (hDA_herm s) t, (hXeff_herm s).eq]
  have hfA_herm : ∀ s ∈ Set.Icc (0 : ℝ) 1, (f_A s).IsHermitian := fun s hs => by
    dsimp only [f_A]
    have h1 := adFunc_isHermitian_of_even (hDA_herm s) (hPA_herm s hs) sechFn_neg
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
      show (starRingEnd ℂ) (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) by simp only [map_neg, map_div₀, map_one, map_ofNat], h1.eq]
  -- Continuity of `X_eff`, `W_A`, `P_A`, `f_A` on `Set.Icc (0 : ℝ) 1`:
  have hXeff_cont : ContinuousOn X_eff (Set.Icc (0 : ℝ) 1) := by
    have heq : X_eff = fun s => adFunc (D_A s) gEffFn V_A - (gibbsState (D_A s) * V_A).trace • (1 : Op d q A) :=
      funext hXeff_eq
    rw [heq]
    have h1 := continuousOn_adFunc_gEff FA hDA_cont (fun s _ => hDA_herm s) (continuousOn_const (c := V_A))
    have hσ_cont : ContinuousOn (fun s => gibbsState (D_A s)) (Set.Icc (0 : ℝ) 1) := by
      have h1' := continuousOn_gibbsState_rpow hDA_cont (fun s _ => hDA_herm s) 1
      refine h1'.congr fun s _ => ?_
      dsimp only; symm
      rw [gibbsState_rpow_eq_smul_matExp (hDA_herm s) 1]
      obtain ⟨Z, hZpos, hZeq, _⟩ := gibbsState_eq_cfc (hDA_herm s)
      rw [hZeq, Complex.ofReal_re, Real.rpow_neg_one, Complex.ofReal_inv, Complex.ofReal_one, neg_one_smul]
      unfold gibbsState; rw [hZeq]
    have htr_cont : ContinuousOn (fun s => (gibbsState (D_A s) * V_A).trace) (Set.Icc (0 : ℝ) 1) := by
      unfold Matrix.trace Matrix.diag
      exact continuousOn_finsetSum _ fun i _ =>
        (continuousOn_pi.mp (continuousOn_pi.mp (hσ_cont.mul continuousOn_const) i)) i
    let sm1CLM : ℂ →L[ℂ] Op d q A := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (1 : Op d q A)
    exact h1.sub (sm1CLM.continuous.comp_continuousOn htr_cont)
  have hWA_cont : ContinuousOn W_A (Set.Icc (0 : ℝ) 1) := by
    have heq : W_A = fun s => adFunc (D_A s) wFn V_A := funext hWA_eq
    rw [heq]
    exact continuousOn_adFunc_wFn FA hDA_cont (fun s _ => hDA_herm s) (continuousOn_const (c := V_A))
  have hPA_cont : ContinuousOn P_A (Set.Icc (0 : ℝ) 1) := by
    let T0 : ℝ := C_71 * (1 + (diam A : ℝ))
    have hT0_pos : 0 < T0 := by positivity
    let bnd : ℝ → ℝ := fun t => if t < T0 then 2 * J else C_71 * Real.exp (-c_71 * Real.sqrt t) * (2 * J)
    have hbnd_int : MeasureTheory.IntegrableOn bnd (Set.Ici (0 : ℝ)) := by
      have h1 : MeasureTheory.IntegrableOn (fun _ : ℝ => 2 * J) (Set.Ico (0 : ℝ) T0) :=
        MeasureTheory.integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
      have h2_base : MeasureTheory.IntegrableOn (fun t : ℝ => C_71 * Real.exp (-c_71 * Real.sqrt t) * (2 * J)) (Set.Ici 0) :=
        ((integrableOn_exp_neg_sqrt_Ici hc71).1.const_mul C_71).mul_const (2 * J)
      have h2 : MeasureTheory.IntegrableOn (fun t : ℝ => C_71 * Real.exp (-c_71 * Real.sqrt t) * (2 * J)) (Set.Ici T0) :=
        h2_base.mono_set (Set.Ici_subset_Ici.mpr hT0_pos.le)
      have hu : Set.Ici (0 : ℝ) = Set.Ico (0 : ℝ) T0 ∪ Set.Ici T0 := (Set.Ico_union_Ici_eq_Ici hT0_pos.le).symm
      rw [hu]
      exact (h1.congr_fun (fun t ht => by simp [bnd, ht.2]) measurableSet_Ico).union
        (h2.congr_fun (fun t ht => by simp [bnd, not_lt.mpr ht]) measurableSet_Ici)
    have hOs_norm_fn : ∀ (s : ℝ) (O_s : Op d q (ball A z (diam A))),
        (∀ a b, O_s a b = X_eff s (fun i => a ⟨i.1, by rw [ball_eq_univ_of_diam_le hz le_rfl]; exact i.2⟩)
          (fun i => b ⟨i.1, by rw [ball_eq_univ_of_diam_le hz le_rfl]; exact i.2⟩)) →
        opNorm O_s ≤ 2 * J := fun s O_s hOs => by
      have hballA : ball A z (diam A) = A := ball_eq_univ_of_diam_le hz le_rfl
      have hbi : opNorm O_s ≤ opNorm (X_eff s) := by
        rw [opNorm, opNorm, Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
        apply ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _)
        intro v
        let e : Config d q A ≃ Config d q (ball A z (diam A)) :=
          { toFun := fun a i => a ⟨i.1, (Finset.mem_filter.mp i.2).1⟩
            invFun := fun a i => a ⟨i.1, by rw [hballA]; exact i.2⟩
            left_inv := fun _ => by funext i; rfl
            right_inv := fun _ => by funext i; rfl }
        let w : EuclideanSpace ℂ (Config d q A) := WithLp.toLp 2 (fun a => v.ofLp (e a))
        have hwn : ‖w‖ = ‖v‖ := by
          rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
          exact e.sum_comp (fun c => ‖v.ofLp c‖ ^ 2)
        have hMv : ‖Matrix.toEuclideanLin O_s v‖ = ‖Matrix.toEuclideanLin (X_eff s) w‖ := by
          rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
          rw [← e.sum_comp (fun c => ‖(Matrix.toEuclideanLin O_s v).ofLp c‖ ^ 2)]
          apply Finset.sum_congr rfl; intro a _
          congr 1; congr 1
          change ∑ c : Config d q (ball A z (diam A)), O_s (e a) c * v.ofLp c =
            ∑ b : Config d q A, X_eff s a b * v.ofLp (e b)
          rw [← e.sum_comp (fun c => O_s (e a) c * v.ofLp c)]
          apply Finset.sum_congr rfl; intro b _
          rw [hOs (e a) (e b)]; rfl
        change ‖Matrix.toEuclideanLin O_s v‖ ≤ _
        rw [hMv, ← hwn]
        exact ContinuousLinearMap.le_opNorm ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (X_eff s)) w
      exact le_trans hbi (hXeff_norm s)
    refine MeasureTheory.continuousOn_of_dominated (bound := bnd) (fun s _ => ?_) (fun s hs => ?_) hbnd_int ?_
    · exact (continuous_iff_continuousAt.mpr fun t =>
        (expSuperOp_hasDerivAt (ckgLHeis (D_A s)) t (X_eff s)).continuousAt).aestronglyMeasurable
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
      by_cases hlt : t < T0
      · simp only [bnd, hlt, ↓reduceIte]
        exact le_trans (opNorm_evolveHeis_le CDL (hDA_herm s) ht (X_eff s)) (hXeff_norm s)
      · have hge : T0 ≤ t := not_lt.mp hlt
        simp only [bnd, hlt, ↓reduceIte]
        have hballA : ball A z (diam A) = A := ball_eq_univ_of_diam_le hz le_rfl
        let O_s : Op d q (ball A z (diam A)) := Matrix.of fun a b =>
          X_eff s (fun i => a ⟨i.1, by rw [hballA]; exact i.2⟩) (fun i => b ⟨i.1, by rw [hballA]; exact i.2⟩)
        have hOs_eq : embedOp (Finset.filter_subset _ _) O_s = X_eff s := by
          ext a b; simp only [embedOp, Matrix.of_apply, O_s]
          have hall : ∀ i : A, i.1 ∉ ball A z (diam A) → a i = b i := fun i hi => by
            exfalso; apply hi; rw [hballA]; exact i.2
          simp only [ball] at hall
          rw [ite_eq_left_iff.mpr fun h => absurd hall h]
          congr 1 <;> (funext i; rfl)
        have hOs_cent : embedOp (Finset.filter_subset _ _) O_s -
            (gibbsState (D_A s) * embedOp (Finset.filter_subset _ _) O_s).trace • (1 : Op d q A) = X_eff s := by
          rw [hOs_eq, hXeff_tr0 s, zero_smul, sub_zero]
        have hOs_norm : opNorm O_s ≤ 2 * J := hOs_norm_fn s O_s (fun _ _ => rfl)
        have h71 := h71a I A hFamA z hz s hs z hz (diam A) O_s t hge
        change opNorm (evolveHeis (D_A s) t (embedOp (Finset.filter_subset _ _) O_s -
            (gibbsState (D_A s) * embedOp (Finset.filter_subset _ _) O_s).trace • (1 : Op d q A))) ≤ _ at h71
        rw [hOs_cent] at h71
        exact le_trans h71 (mul_le_mul_of_nonneg_left hOs_norm (by positivity))
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t _
      exact continuousOn_evolveHeis FA hDA_cont (fun s _ => hDA_herm s) hXeff_cont t
  have hfA_cont : ContinuousOn f_A (Set.Icc (0 : ℝ) 1) :=
    (continuousOn_adFunc_sech FA hDA_cont (fun s _ => hDA_herm s) hPA_cont).const_smul (-(1 / 2 : ℂ))
  -- Poisson equation on `A`: `ckgLHeis (D_A s) (P_A s) = -adFunc (D_A s) gEffFn (X_A s)` for `s ∈ [0, 1]`!
  have hPoissonA : ∀ s ∈ Set.Icc (0 : ℝ) 1, ckgLHeis (D_A s) (P_A s) = -X_eff s := fun s hs => by
    refine ckgLHeis_poisson_integral (D_A s) (X_eff s) (hPA_71b s hs).1 ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hballA : ball A z (diam A) = A := ball_eq_univ_of_diam_le hz le_rfl
    let T0 : ℝ := C_71 * (1 + (diam A : ℝ))
    have hev : ∀ᶠ t : ℝ in Filter.atTop, ‖evolveHeis (D_A s) t (X_eff s)‖ ≤ C_71 * Real.exp (-c_71 * Real.sqrt t) * (2 * J) := by
      filter_upwards [Filter.eventually_ge_atTop T0] with t ht
      let O_s : Op d q (ball A z (diam A)) := Matrix.of fun a b =>
        X_eff s (fun i => a ⟨i.1, by rw [hballA]; exact i.2⟩) (fun i => b ⟨i.1, by rw [hballA]; exact i.2⟩)
      have hOs_eq : embedOp (Finset.filter_subset _ _) O_s = X_eff s := by
        ext a b; simp only [embedOp, Matrix.of_apply, O_s]
        have hall : ∀ i : A, i.1 ∉ ball A z (diam A) → a i = b i := fun i hi => by
          exfalso; apply hi; rw [hballA]; exact i.2
        simp only [ball] at hall
        rw [ite_eq_left_iff.mpr fun h => absurd hall h]
        congr 1 <;> (funext i; rfl)
      have hOs_cent : embedOp (Finset.filter_subset _ _) O_s -
          (gibbsState (D_A s) * embedOp (Finset.filter_subset _ _) O_s).trace • (1 : Op d q A) = X_eff s := by
        rw [hOs_eq, hXeff_tr0 s, zero_smul, sub_zero]
      have h71 := h71a I A hFamA z hz s hs z hz (diam A) O_s t ht
      change opNorm (evolveHeis (D_A s) t (embedOp (Finset.filter_subset _ _) O_s -
          (gibbsState (D_A s) * embedOp (Finset.filter_subset _ _) O_s).trace • (1 : Op d q A))) ≤ _ at h71
      rw [hOs_cent] at h71
      have hOs_norm : opNorm O_s ≤ 2 * J := by
        have hbi : opNorm O_s ≤ opNorm (X_eff s) := by
          rw [opNorm, opNorm, Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
          apply ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _)
          intro v
          let e : Config d q A ≃ Config d q (ball A z (diam A)) :=
            { toFun := fun a i => a ⟨i.1, (Finset.mem_filter.mp i.2).1⟩
              invFun := fun a i => a ⟨i.1, by rw [hballA]; exact i.2⟩
              left_inv := fun _ => by funext i; rfl
              right_inv := fun _ => by funext i; rfl }
          let w : EuclideanSpace ℂ (Config d q A) := WithLp.toLp 2 (fun a => v.ofLp (e a))
          have hwn : ‖w‖ = ‖v‖ := by
            rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
            exact e.sum_comp (fun c => ‖v.ofLp c‖ ^ 2)
          have hMv : ‖Matrix.toEuclideanLin O_s v‖ = ‖Matrix.toEuclideanLin (X_eff s) w‖ := by
            rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
            rw [← e.sum_comp (fun c => ‖(Matrix.toEuclideanLin O_s v).ofLp c‖ ^ 2)]
            apply Finset.sum_congr rfl; intro a _
            congr 1; congr 1
            change ∑ c : Config d q (ball A z (diam A)), O_s (e a) c * v.ofLp c =
              ∑ b : Config d q A, X_eff s a b * v.ofLp (e b)
            rw [← e.sum_comp (fun c => O_s (e a) c * v.ofLp c)]
            apply Finset.sum_congr rfl; intro b _; rfl
          change ‖Matrix.toEuclideanLin O_s v‖ ≤ _
          rw [hMv, ← hwn]
          exact ContinuousLinearMap.le_opNorm ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (X_eff s)) w
        exact le_trans hbi (hXeff_norm s)
      exact le_trans h71 (mul_le_mul_of_nonneg_left hOs_norm (by positivity))
    have h0_lim : Filter.Tendsto (fun t : ℝ => C_71 * Real.exp (-c_71 * Real.sqrt t) * (2 * J)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun t : ℝ => Real.exp (-c_71 * Real.sqrt t)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp ((Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Real.tendsto_sqrt_atTop))
      simpa using (h1.const_mul C_71).mul_const (2 * J)
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) hev h0_lim
  -- Lift `W_A, f_A, P_A` to `Λ` via `embedOp hA`!
  let W : ℝ → Op d q Λ := fun s => embedOp hA (W_A s)
  let f : ℝ → Op d q Λ := fun s => embedOp hA (f_A s)
  let P : ℝ → Op d q Λ := fun s => embedOp hA (P_A s)
  refine ⟨W, f, P, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Hermiticity / skew-Hermiticity & `f s = -(1/2) • adFunc (D_Λ s) sechFn (P s)`:
    intro s hs
    refine ⟨?_, embedOp_isHermitian hA (hfA_herm s hs), embedOp_isHermitian hA (hPA_herm s hs), ?_⟩
    · dsimp only [W]
      rw [embedOp_conjTranspose, hWA_skew s]
      simpa using embedOp_smul hA (-1 : ℂ) (W_A s)
    · dsimp only [f, P, f_A]
      rw [hDA_eq_DΛ s, adFunc_sech_embedOp FA hA (hDA_herm s), embedOp_smul]
  · -- Uniform `opNorm (P s) ≤ C_p` and ball approximants in `ball Λ z R`:
    intro s hs
    refine ⟨le_trans (opNorm_embedOp_le hA (P_A s)) (hPA_norm s hs), fun R => ?_⟩
    obtain ⟨PR, hPR⟩ := (hPA_71b s hs).2 R
    have hsub : ball A z R ⊆ ball Λ z R := fun u hu =>
      Finset.mem_filter.mpr ⟨hA (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
    have hbΛ : ball Λ z R ⊆ Λ := Finset.filter_subset _ _
    have hbA : ball A z R ⊆ A := Finset.filter_subset _ _
    refine ⟨embedOp hsub PR, ?_⟩
    dsimp only [P]
    change opNorm (embedOp hA (P_A s) - embedOp hbΛ (embedOp hsub PR)) ≤ _
    rw [← embedOp_trans hsub hbΛ PR,
      show embedOp hA (P_A s) - embedOp (hsub.trans hbΛ) PR =
        embedOp hA (P_A s - embedOp hbA PR) by
        rw [show P_A s - embedOp hbA PR = P_A s + -embedOp hbA PR from sub_eq_add_neg _ _,
          embedOp_add hA,
          show embedOp hA (-embedOp hbA PR) = -embedOp hA (embedOp hbA PR) by
            simpa using embedOp_smul hA (-1 : ℂ) _,
          ← embedOp_trans hbA hA PR, ← sub_eq_add_neg]]
    exact le_trans (opNorm_embedOp_le hA _) hPR
  · -- Continuity of `G s X` on `[0, 1]`:
    intro X
    have hG_eq : ∀ s : ℝ, secondTransportGen (D_Λ s) (W s) (f s) =
        liftSuperOpT72 hA (secondTransportGen (D_A s) (W_A s) (f_A s)) := fun s => by
      dsimp only [W, f]; rw [hDA_eq_DΛ s]
      exact secondTransportGen_embedOp_eq_liftSuperOp FA hA (hDA_herm s) (W_A s) (f_A s)
    simp_rw [hG_eq]
    refine liftSuperOpT72_continuousOn hA (fun Y => ?_) X
    unfold secondTransportGen
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply]
    have h1 : ContinuousOn (fun s => commOp (W_A s) Y) (Set.Icc (0 : ℝ) 1) :=
      (hWA_cont.mul continuousOn_const).sub (continuousOn_const.mul hWA_cont)
    have hA_Y : ContinuousOn (fun s => -ckgParent (D_A s) Y) (Set.Icc (0 : ℝ) 1) :=
      (continuousOn_ckgParent FA hDA_cont (fun s _ => hDA_herm s) Y).neg
    have h2 : ContinuousOn (fun s => symMulOp (f_A s) (-ckgParent (D_A s) Y)) (Set.Icc (0 : ℝ) 1) :=
      ((hfA_cont.mul hA_Y).add (hA_Y.mul hfA_cont)).const_smul (1 / 2 : ℂ)
    have hM_Y : ContinuousOn (fun s => symMulOp (f_A s) Y) (Set.Icc (0 : ℝ) 1) :=
      ((hfA_cont.mul continuousOn_const).add (continuousOn_const.mul hfA_cont)).const_smul (1 / 2 : ℂ)
    have h3 : ContinuousOn (fun s => -ckgParent (D_A s) (symMulOp (f_A s) Y)) (Set.Icc (0 : ℝ) 1) :=
      (continuousOn_linearMap_apply (fun Z => continuousOn_ckgParent FA hDA_cont (fun s _ => hDA_herm s) Z) hM_Y).neg
    exact h1.add (h2.sub h3)
  · -- Derivative of `gibbsPurif (D_Λ t)` at `s ∈ [0, 1]`:
    intro s hs
    have hdA : HasDerivAt (fun t => gibbsPurif (D_A t))
        (secondTransportGen (D_A s) (W_A s) (f_A s) (gibbsPurif (D_A s))) s := by
      have h0 := hasDerivAt_gibbsPurif_eq_secondTransportGen
        ((inducedHam_isHermitian I A).sub hVA_herm) hVA_herm s
        (by
          have hDs : (inducedHam I A - V_A) + (s : ℂ) • V_A = D_A s := (partialInsertionHam_eq_linear I A z s).symm
          simpa only [hDs] using hPoissonA s hs)
      have hfun : (fun t : ℝ => gibbsPurif ((inducedHam I A - V_A) + (t : ℂ) • V_A)) = fun t : ℝ => gibbsPurif (D_A t) := by
        funext t; congr 1; exact (partialInsertionHam_eq_linear I A z t).symm
      dsimp only at h0
      rw [hfun] at h0
      have hDs : (inducedHam I A - V_A) + (s : ℂ) • V_A = D_A s := (partialInsertionHam_eq_linear I A z s).symm
      exact h0.congr_deriv (by simp only [hDs]; rfl)
    let c_scale : ℂ := (((2 : ℝ) ^ (-(1 / 2 : ℝ) * (q * (Λ \ A).card : ℝ)) : ℝ) : ℂ)
    let embCLM : Op d q A →L[ℝ] Op d q Λ :=
      LinearMap.mkContinuous
        { toFun := fun M => c_scale • embedOp hA M
          map_add' := fun M₁ M₂ => by rw [embedOp_add, smul_add]
          map_smul' := fun r M => by
            change c_scale • embedOp hA ((r : ℂ) • M) = (r : ℂ) • (c_scale • embedOp hA M)
            rw [embedOp_smul, smul_comm] } ‖c_scale‖
        fun M => by
          change opNorm (c_scale • embedOp hA M) ≤ ‖c_scale‖ * opNorm M
          rw [opNorm_smul]
          exact mul_le_mul_of_nonneg_left (opNorm_embedOp_le hA M) (norm_nonneg _)
    have hpurif_eq : ∀ t : ℝ, gibbsPurif (D_Λ t) = embCLM (gibbsPurif (D_A t)) := fun t => by
      have h1 := gibbsState_rpow_embedOp hA (hDA_herm t) (1 / 2)
      have hsq : ∀ {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ),
          cfc Real.sqrt M = cfc (fun x : ℝ => x ^ (1 / 2 : ℝ)) M := fun M => by
        congr 1; funext x; exact Real.sqrt_eq_rpow x
      unfold gibbsPurif
      rw [hDA_eq_DΛ t, hsq, hsq, h1]
      change (((2 : ℝ) ^ (-(1 / 2 * ((q * (Λ \ A).card : ℕ) : ℝ))) : ℝ) : ℂ) •
          embedOp hA (cfc (fun x : ℝ => x ^ (1 / 2 : ℝ)) (gibbsState (D_A t))) =
        c_scale • embedOp hA (cfc (fun x : ℝ => x ^ (1 / 2 : ℝ)) (gibbsState (D_A t)))
      dsimp only [c_scale]
      congr 1; congr 1; congr 1; push_cast; ring
    have hdΛ := embCLM.hasFDerivAt.comp_hasDerivAt s hdA
    change HasDerivAt (fun t : ℝ => embCLM (gibbsPurif (D_A t))) _ s at hdΛ
    have hfun : (fun t => embCLM (gibbsPurif (D_A t))) = fun t => gibbsPurif (D_Λ t) :=
      funext fun t => (hpurif_eq t).symm
    rw [hfun] at hdΛ
    refine hdΛ.congr_deriv ?_
    have hG_lift := secondTransportGen_embedOp_eq_liftSuperOp FA hA (hDA_herm s) (W_A s) (f_A s)
    dsimp only [W, f]; rw [hDA_eq_DΛ s, hG_lift, ← hDA_eq_DΛ s, hpurif_eq s]
    change c_scale • embedOp hA (secondTransportGen (D_A s) (W_A s) (f_A s) (gibbsPurif (D_A s))) =
      liftSuperOpT72 hA (secondTransportGen (D_A s) (W_A s) (f_A s)) (c_scale • embedOp hA (gibbsPurif (D_A s)))
    rw [map_smul, liftSuperOpT72_embedOp]
  · -- `PreservesHermitian (G s)`:
    intro s hs
    exact secondTransportGen_preservesHermitian (partialInsertionHam_isHermitian I_A Λ z s)
      (by dsimp only [W]; rw [embedOp_conjTranspose, hWA_skew s]; simpa using embedOp_smul hA (-1 : ℂ) _)
      (embedOp_isHermitian hA (hfA_herm s hs))
  · -- Skew-adjointness of `G s`:
    intro s hs
    exact secondTransportGen_skew (partialInsertionHam_isHermitian I_A Λ z s)
      (by dsimp only [W]; rw [embedOp_conjTranspose, hWA_skew s]; simpa using embedOp_smul hA (-1 : ℂ) _)
      (embedOp_isHermitian hA (hfA_herm s hs))
  · -- Continuous skew-adjoint ball approximants `Gr` on `ball Λ z r` with HS error `≤ C_g * exp(-c_g * r ^ θ_g)`:
    intro r
    let r₁ := r / 3
    let r₂ := (2 * r) / 3
    let xs_r := (A \ ball A z r).toList
    let xs_r1 := (A \ ball A z r₁).toList
    have hxs_r : ∀ y ∈ xs_r, y ∈ A := fun y hy => (Finset.mem_sdiff.mp (Finset.mem_toList.mp hy)).1
    have hxs_r1 : ∀ y ∈ xs_r1, y ∈ A := fun y hy => (Finset.mem_sdiff.mp (Finset.mem_toList.mp hy)).1
    let W_r : ℝ → Op d q A := fun s => seqTwirl xs_r (W_A s)
    let f_r : ℝ → Op d q A := fun s => seqTwirl xs_r1 (f_A s)
    let A_r : ℝ → SuperOp d q A := fun s =>
      ∑ x ∈ (ball A z r₂).attach,
        ckgParentSite (embedOp (Finset.filter_subset _ _) (partialInsertionHam I (ball A x.1 (r - r₂)) z s))
          (Finset.filter_subset _ _ x.2)
    let G_A_r : ℝ → SuperOp d q A := fun s =>
      commOp (W_r s) + ((symMulOp (f_r s)).comp (-A_r s) - (-A_r s).comp (symMulOp (f_r s)))
    refine ⟨fun s => liftSuperOpT72 hA (G_A_r s), ?_, ?_, ?_⟩
    · -- Continuity of `liftSuperOpT72 hA (G_A_r s) X`:
      intro X
      refine liftSuperOpT72_continuousOn hA (fun Y => ?_) X
      have hWr_cont : ContinuousOn W_r (Set.Icc (0 : ℝ) 1) := seqTwirl_continuousOn xs_r hxs_r hWA_cont
      have hfr_cont : ContinuousOn f_r (Set.Icc (0 : ℝ) 1) := seqTwirl_continuousOn xs_r1 hxs_r1 hfA_cont
      have hAr_cont : ∀ Z : Op d q A, ContinuousOn (fun s => A_r s Z) (Set.Icc (0 : ℝ) 1) := fun Z => by
        dsimp only [A_r]; simp only [LinearMap.sum_apply]
        refine continuousOn_finsetSum _ fun x _ => continuousOn_ckgParentSite FA ?_ ?_ _ Z
        · have hbx : ball A x.1 (r - r₂) ⊆ A := Finset.filter_subset _ _
          have hlin : (fun s : ℝ => embedOp hbx (partialInsertionHam I (ball A x.1 (r - r₂)) z s)) =
              fun s : ℝ => embedOp hbx (inducedHam I (ball A x.1 (r - r₂)) - incidentTerms I (ball A x.1 (r - r₂)) z) +
                (s : ℂ) • embedOp hbx (incidentTerms I (ball A x.1 (r - r₂)) z) := by
            funext s; rw [partialInsertionHam_eq_linear, embedOp_add hbx, embedOp_smul hbx]
          change ContinuousOn (fun s : ℝ => embedOp hbx (partialInsertionHam I (ball A x.1 (r - r₂)) z s)) _
          rw [hlin]
          let smx : ℂ →L[ℂ] Op d q A := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ)
            (embedOp hbx (incidentTerms I (ball A x.1 (r - r₂)) z))
          exact continuousOn_const.add (smx.continuous.comp Complex.continuous_ofReal).continuousOn
        · intro s _; exact embedOp_isHermitian _ (partialInsertionHam_isHermitian I _ z s)
      dsimp only [G_A_r]
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply]
      have h1 : ContinuousOn (fun s => commOp (W_r s) Y) (Set.Icc (0 : ℝ) 1) :=
        (hWr_cont.mul continuousOn_const).sub (continuousOn_const.mul hWr_cont)
      have hA_Y : ContinuousOn (fun s => -A_r s Y) (Set.Icc (0 : ℝ) 1) := (hAr_cont Y).neg
      have h2 : ContinuousOn (fun s => symMulOp (f_r s) (-A_r s Y)) (Set.Icc (0 : ℝ) 1) :=
        ((hfr_cont.mul hA_Y).add (hA_Y.mul hfr_cont)).const_smul (1 / 2 : ℂ)
      have hM_Y : ContinuousOn (fun s => symMulOp (f_r s) Y) (Set.Icc (0 : ℝ) 1) :=
        ((hfr_cont.mul continuousOn_const).add (continuousOn_const.mul hfr_cont)).const_smul (1 / 2 : ℂ)
      have h3 : ContinuousOn (fun s => -A_r s (symMulOp (f_r s) Y)) (Set.Icc (0 : ℝ) 1) :=
        (continuousOn_linearMap_apply hAr_cont hM_Y).neg
      exact h1.add (h2.sub h3)
    · -- Skew-adjointness of `liftSuperOpT72 hA (G_A_r s)`:
      intro s hs X Y
      refine liftSuperOpT72_skew hA (fun U V => ?_) X Y
      have hWr_skew : (W_r s)ᴴ = -W_r s := by
        dsimp only [W_r]; rw [seqTwirl_conjTranspose xs_r hxs_r, hWA_skew s]
        simpa using seqTwirl_smul xs_r hxs_r (-1 : ℂ) (W_A s)
      have hfr_herm : (f_r s).IsHermitian := by
        dsimp only [f_r]; change (seqTwirl xs_r1 (f_A s))ᴴ = _
        rw [seqTwirl_conjTranspose xs_r1 hxs_r1, (hfA_herm s hs).eq]
      have hAr_sa : ∀ M₁ M₂ : Op d q A, hsInner M₁ (A_r s M₂) = hsInner (A_r s M₁) M₂ := fun M₁ M₂ => by
        dsimp only [A_r]; simp only [LinearMap.sum_apply]
        have h1 : ∀ (t : Finset { x // x ∈ ball A z r₂ }) (g : { x // x ∈ ball A z r₂ } → Op d q A),
            hsInner M₁ (∑ i ∈ t, g i) = ∑ i ∈ t, hsInner M₁ (g i) := fun t g => by
          unfold hsInner; rw [Matrix.mul_sum, Matrix.trace_sum]
        have h2 : ∀ (t : Finset { x // x ∈ ball A z r₂ }) (g : { x // x ∈ ball A z r₂ } → Op d q A),
            hsInner (∑ i ∈ t, g i) M₂ = ∑ i ∈ t, hsInner (g i) M₂ := fun t g => by
          unfold hsInner; rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum]
        rw [h1, h2]
        apply Finset.sum_congr rfl; intro x _
        exact ckgParentSite_selfAdjoint (embedOp_isHermitian _ (partialInsertionHam_isHermitian I _ z s)) _ M₁ M₂
      have hcomm_skew : ∀ M₁ M₂ : Op d q A,
          hsInner (((symMulOp (f_r s)).comp (-A_r s) - (-A_r s).comp (symMulOp (f_r s))) M₁) M₂ =
          -hsInner M₁ (((symMulOp (f_r s)).comp (-A_r s) - (-A_r s).comp (symMulOp (f_r s))) M₂) := fun M₁ M₂ => by
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply]
        have hsubL : ∀ P Q R : Op d q A, hsInner (P - Q) R = hsInner P R - hsInner Q R := fun P Q R => by
          unfold hsInner; rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub]
        have hsubR : ∀ P Q R : Op d q A, hsInner P (Q - R) = hsInner P Q - hsInner P R := fun P Q R => by
          unfold hsInner; rw [Matrix.mul_sub, Matrix.trace_sub]
        have hnegL : ∀ P Q : Op d q A, hsInner (-P) Q = -hsInner P Q := fun P Q => by
          unfold hsInner; rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.trace_neg]
        have hnegR : ∀ P Q : Op d q A, hsInner P (-Q) = -hsInner P Q := fun P Q => by
          unfold hsInner; rw [Matrix.mul_neg, Matrix.trace_neg]
        have hM_sa := symMulOp_selfAdjoint hfr_herm
        have hL1 : hsInner (symMulOp (f_r s) (-(A_r s) M₁)) M₂ = -hsInner (A_r s M₁) (symMulOp (f_r s) M₂) := by
          rw [hM_sa, hnegL]
        have hL2 : hsInner (-(A_r s) (symMulOp (f_r s) M₁)) M₂ = -hsInner (A_r s (symMulOp (f_r s) M₁)) M₂ := hnegL _ _
        have hR1 : hsInner M₁ (symMulOp (f_r s) (-(A_r s) M₂)) = -hsInner (A_r s (symMulOp (f_r s) M₁)) M₂ := by
          rw [← hM_sa, hnegR, hAr_sa]
        have hR2 : hsInner M₁ (-(A_r s) (symMulOp (f_r s) M₂)) = -hsInner (A_r s M₁) (symMulOp (f_r s) M₂) := by
          rw [hnegR, hAr_sa]
        rw [hsubL, hsubR, hL1, hL2, hR1, hR2]; ring
      dsimp only [G_A_r]; simp only [LinearMap.add_apply]
      have haddL : ∀ P Q R : Op d q A, hsInner (P + Q) R = hsInner P R + hsInner Q R := fun P Q R => by
        unfold hsInner; rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add]
      have haddR : ∀ P Q R : Op d q A, hsInner P (Q + R) = hsInner P Q + hsInner P R := fun P Q R => by
        unfold hsInner; rw [Matrix.mul_add, Matrix.trace_add]
      rw [haddL, haddR, commOp_skew hWr_skew, hcomm_skew]; ring
    · -- Support in `ball Λ z r` and HS error `≤ C_g * exp(-c_g * r ^ θ_g)`:
      intro s hs
      let I_s : Interaction d q r₀ J := scaleIncidentInteraction I z s hs
      have hDA_s : D_A s = inducedHam I_s A := (inducedHam_scaleIncidentInteraction I A z s hs).symm
      have hAr_eq : A_r s = ∑ x ∈ (ball A z r₂).attach,
          ckgParentSite (embedOp (Finset.filter_subset _ _) (inducedHam I_s (ball A x.1 (r - r₂))))
            (Finset.filter_subset _ _ x.2) := by
        dsimp only [A_r]
        apply Finset.sum_congr rfl; intro x _
        rw [inducedHam_scaleIncidentInteraction I (ball A x.1 (r - r₂)) z s hs]
      have hfA_lr := hf_lr I_s A z (P_A s) (hPA_norm s hs) (hPA_71b s hs).2
      have hcomm_res := hcomm_lr I_s A z hz (f_A s) (by simpa [f_A, hDA_s] using hfA_lr.1)
        (fun r' => by simpa [f_A, hDA_s] using hfA_lr.2 r') r
      -- Support of `G_A_r s` in `ball A z r`, lifted to `ball Λ z r`:
      have hsupp_Wr : SuperOpSupportedIn (ball A z r) (Finset.filter_subset _ _) (commOp (W_r s)) := by
        obtain ⟨N, hN⟩ := seqTwirl_mem_support_off xs_r hxs_r (W_A s)
        have hsub : A \ xs_r.toFinset ⊆ ball A z r := by
          intro x hx; have hxA := (Finset.mem_sdiff.mp hx).1; have hxnot := (Finset.mem_sdiff.mp hx).2
          by_contra hnb
          exact hxnot (List.mem_toFinset.mpr (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hxA, hnb⟩)))
        have h1 := superOpSupportedIn_commOp_t72 Finset.sdiff_subset N
        rw [← hN] at h1
        exact superOpSupportedIn_mono Finset.sdiff_subset (Finset.filter_subset _ _) hsub h1
      have hsupp_GA : SuperOpSupportedIn (ball A z r) (Finset.filter_subset _ _) (G_A_r s) := by
        dsimp only [G_A_r]; rw [hAr_eq]
        exact superOpSupportedIn_add_t72 (Finset.filter_subset _ _) hsupp_Wr hcomm_res.1
      have hball_sub_Λ : ball A z r ⊆ ball Λ z r := fun u hu =>
        Finset.mem_filter.mpr ⟨hA (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
      have hsupp_GΛ : SuperOpSupportedIn (ball Λ z r) (Finset.filter_subset _ _) (liftSuperOpT72 hA (G_A_r s)) :=
        superOpSupportedIn_mono ((Finset.filter_subset _ _).trans hA) (Finset.filter_subset _ _) hball_sub_Λ
          (liftSuperOpT72_supportedIn (Finset.filter_subset _ _) hA hsupp_GA)
      refine ⟨hsupp_GΛ, ?_⟩
      -- HS error bound via `superOpHSNorm_liftSuperOpT72_le`:
      have hG_lift : secondTransportGen (D_Λ s) (W s) (f s) - liftSuperOpT72 hA (G_A_r s) =
          liftSuperOpT72 hA (secondTransportGen (D_A s) (W_A s) (f_A s) - G_A_r s) := by
        dsimp only [W, f]; rw [hDA_eq_DΛ s, secondTransportGen_embedOp_eq_liftSuperOp FA hA (hDA_herm s),
          liftSuperOpT72_sub]
      rw [hG_lift]
      refine le_trans (superOpHSNorm_liftSuperOpT72_le hA _) ?_
      have hsplit_A : secondTransportGen (D_A s) (W_A s) (f_A s) - G_A_r s =
          commOp (W_A s - W_r s) +
          (((symMulOp (f_A s)).comp (-ckgParent (D_A s)) - (-ckgParent (D_A s)).comp (symMulOp (f_A s))) -
           ((symMulOp (f_r s)).comp (-A_r s) - (-A_r s).comp (symMulOp (f_r s)))) := by
        unfold secondTransportGen; dsimp only [G_A_r]
        ext X i j
        simp only [commOp, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_apply, Matrix.add_apply]; ring
      rw [hsplit_A]
      refine le_trans (superOpHSNorm_add_le _ _) ?_
      have hcommW_le : superOpHSNorm (commOp (W_A s - W_r s)) ≤ 2 * opNorm (W_A s - W_r s) := by
        refine superOpHSNorm_le_of_bound (commOp (W_A s - W_r s)) (mul_nonneg zero_le_two (opNorm_nonneg _)) fun Y => ?_
        unfold commOp; simp only [LinearMap.coe_mk, AddHom.coe_mk]
        have h1 := hsNorm_mul_left_le (W_A s - W_r s) Y
        have h2 := hsNorm_mul_right_le Y (W_A s - W_r s)
        have h3 := hsNorm_sub_le ((W_A s - W_r s) * Y) (Y * (W_A s - W_r s))
        linarith
      have hW_tail : 2 * opNorm (W_A s - W_r s) ≤ K_w * Real.exp (-c_g * (r : ℝ) ^ θ_g) := by
        have hcg_w : c_g ≤ c_w := min_le_left _ _
        have hpow_le : (r : ℝ) ^ θ_g ≤ (r : ℝ) + 1 := by
          by_cases hr0 : r = 0
          · subst hr0; rw [Nat.cast_zero, Real.zero_rpow hθp0.ne']; norm_num
          · have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr0
            have h1 : (r : ℝ) ^ θ_g ≤ (r : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 hθp1
            rw [Real.rpow_one] at h1; linarith
        by_cases hr0 : r < r₀
        · have hWA_norm : opNorm (W_A s) ≤ 2 * J := by
            rw [hWA_eq s, adFunc_wFn_eq_integral FA (hDA_herm s), opNorm_smul]
            have h2I : ‖2 * Complex.I‖ = 2 := by rw [norm_mul, Complex.norm_I, mul_one]; norm_num
            rw [h2I]
            have hcont_sub : Continuous (fun u : ℝ => alphaConj (D_A s) (Complex.I * (u : ℂ)) V_A -
                alphaConj (D_A s) (-(Complex.I * (u : ℂ))) V_A) := by
              have hneg : (fun u : ℝ => alphaConj (D_A s) (-(Complex.I * (u : ℂ))) V_A) =
                  fun u => alphaConj (D_A s) (Complex.I * ((-u : ℝ) : ℂ)) V_A := by
                funext u; congr 1; push_cast; ring
              exact (continuous_alphaConj_imag (D_A s) V_A).sub
                (by rw [hneg]; exact (continuous_alphaConj_imag (D_A s) V_A).comp continuous_neg)
            have hinner_bd : ∀ v : ℝ, 0 < v →
                ‖∫ u in (0 : ℝ)..v, (alphaConj (D_A s) (Complex.I * (u : ℂ)) V_A -
                  alphaConj (D_A s) (-(Complex.I * (u : ℂ))) V_A)‖ ≤ v * (2 * opNorm V_A) := fun v hv0 => by
              have h' := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := v)
                (f := fun u => alphaConj (D_A s) (Complex.I * (u : ℂ)) V_A -
                  alphaConj (D_A s) (-(Complex.I * (u : ℂ))) V_A)
                (C := 2 * opNorm V_A) fun u _ => by
                  rw [show -(Complex.I * (u : ℂ)) = Complex.I * ((-u : ℝ) : ℂ) by push_cast; ring]
                  change opNorm (alphaConj (D_A s) (Complex.I * (u : ℂ)) V_A -
                    alphaConj (D_A s) (Complex.I * ((-u : ℝ) : ℂ)) V_A) ≤ 2 * opNorm V_A
                  linarith [opNorm_sub_le (alphaConj (D_A s) (Complex.I * (u : ℂ)) V_A)
                    (alphaConj (D_A s) (Complex.I * ((-u : ℝ) : ℂ)) V_A),
                    opNorm_alphaConj_imag_le (hDA_herm s) u V_A,
                    opNorm_alphaConj_imag_le (hDA_herm s) (-u) V_A]
              simpa [sub_zero, abs_of_pos hv0, mul_comm] using h'
            have hint_w : MeasureTheory.IntegrableOn (fun v : ℝ =>
                ‖(((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) •
                  ∫ u in (0 : ℝ)..v, (alphaConj (D_A s) (Complex.I * (u : ℂ)) V_A -
                    alphaConj (D_A s) (-(Complex.I * (u : ℂ))) V_A)‖) (Set.Ioi (0 : ℝ)) := by
              have h0 : Continuous (fun v : ℝ => ∫ u in (0 : ℝ)..v, (alphaConj (D_A s) (Complex.I * (u : ℂ)) V_A -
                  alphaConj (D_A s) (-(Complex.I * (u : ℂ))) V_A)) :=
                continuous_iff_continuousAt.mpr fun v =>
                  (intervalIntegral.integral_hasDerivAt_right
                    (hcont_sub.intervalIntegrable (μ := MeasureTheory.volume) 0 v)
                    (hcont_sub.stronglyMeasurableAtFilter MeasureTheory.volume (nhds v))
                    hcont_sub.continuousAt).continuousAt
              have h1 : Continuous (fun v : ℝ => (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ)) :=
                Complex.continuous_ofReal.comp ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).inv₀
                  fun v => (Real.cosh_pos _).ne')
              refine ((integrableOn_mul_inv_cosh_two_pi.mul_const (2 * opNorm V_A)).mono'
                (h1.smul h0).norm.aestronglyMeasurable ?_)
              filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with v hv
              have hv0 : 0 < v := hv
              rw [norm_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
              calc (Real.cosh (2 * Real.pi * v))⁻¹ * ‖∫ u in (0 : ℝ)..v, _‖
                  ≤ (Real.cosh (2 * Real.pi * v))⁻¹ * (v * (2 * opNorm V_A)) :=
                    mul_le_mul_of_nonneg_left (hinner_bd v hv0) (inv_nonneg.mpr (Real.cosh_pos _).le)
                _ = v * (Real.cosh (2 * Real.pi * v))⁻¹ * (2 * opNorm V_A) := by ring
            have hle := le_trans (MeasureTheory.norm_integral_le_integral_norm _)
              (MeasureTheory.integral_mono_ae hint_w (integrableOn_mul_inv_cosh_two_pi.mul_const (2 * opNorm V_A)) ?_)
            · rw [MeasureTheory.integral_mul_const] at hle
              have hI_le : ∫ v in Set.Ioi (0 : ℝ), v * (Real.cosh (2 * Real.pi * v))⁻¹ ≤ 1 / 2 := by
                have hpt_pi : ∀ v ∈ Set.Ioi (0 : ℝ),
                    v * (Real.cosh (2 * Real.pi * v))⁻¹ ≤ (2 / Real.pi) * Real.exp (-Real.pi * v) := fun v hv => by
                  have hpi_v : Real.pi * v ≤ Real.exp (Real.pi * v) := by linarith [Real.add_one_le_exp (Real.pi * v)]
                  have hcosh : (Real.cosh (2 * Real.pi * v))⁻¹ ≤ 2 * Real.exp (-(2 * Real.pi) * v) := by
                    have hc := cosh_two_pi_ge_exp v; rw [abs_of_pos hv] at hc
                    have h1 := inv_anti₀ (by positivity) hc
                    have heq : ((1 / 2 : ℝ) * Real.exp (2 * Real.pi * v))⁻¹ = 2 * Real.exp (-(2 * Real.pi) * v) := by
                      rw [mul_inv, inv_div, div_one, ← Real.exp_neg]; congr 2; ring
                    rwa [heq] at h1
                  have hsplit : Real.exp (-(2 * Real.pi) * v) = Real.exp (-Real.pi * v) * Real.exp (-Real.pi * v) := by
                    rw [← Real.exp_add]; congr 1; ring
                  have hv_exp : v * Real.exp (-Real.pi * v) ≤ (Real.pi)⁻¹ := by
                    have hmul := mul_le_mul_of_nonneg_right hpi_v (Real.exp_pos (-Real.pi * v)).le
                    rw [← Real.exp_add, show Real.pi * v + -Real.pi * v = 0 by ring, Real.exp_zero] at hmul
                    have hle1 : Real.pi * (v * Real.exp (-Real.pi * v)) ≤ 1 := by linarith
                    have hle2 := (le_div_iff₀' Real.pi_pos).mpr hle1
                    rwa [one_div] at hle2
                  calc v * (Real.cosh (2 * Real.pi * v))⁻¹
                      ≤ v * (2 * Real.exp (-(2 * Real.pi) * v)) := mul_le_mul_of_nonneg_left hcosh hv.le
                    _ = 2 * (v * Real.exp (-Real.pi * v)) * Real.exp (-Real.pi * v) := by rw [hsplit]; ring
                    _ ≤ 2 * (Real.pi)⁻¹ * Real.exp (-Real.pi * v) :=
                        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv_exp zero_le_two) (Real.exp_pos _).le
                    _ = (2 / Real.pi) * Real.exp (-Real.pi * v) := by rw [div_eq_mul_inv]
                have hdom_pi : MeasureTheory.IntegrableOn (fun v : ℝ => (2 / Real.pi) * Real.exp (-Real.pi * v)) (Set.Ioi 0) :=
                  (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) 0).const_mul (2 / Real.pi)
                have hint_le := MeasureTheory.setIntegral_mono_on integrableOn_mul_inv_cosh_two_pi hdom_pi measurableSet_Ioi hpt_pi
                rw [MeasureTheory.integral_const_mul, integral_exp_neg_mul_Ioi Real.pi_pos, mul_zero, Real.exp_zero, mul_one] at hint_le
                have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
                have hpi_sq : (4 : ℝ) ≤ Real.pi * Real.pi := by nlinarith
                have h2_le : (2 / Real.pi) * (Real.pi)⁻¹ ≤ 1 / 2 := by
                  rw [div_eq_mul_inv, mul_assoc, ← mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
                  linarith
                exact le_trans hint_le h2_le
              calc 2 * opNorm (∫ v in Set.Ioi (0 : ℝ), _)
                  ≤ 2 * ((∫ v in Set.Ioi (0 : ℝ), v * (Real.cosh (2 * Real.pi * v))⁻¹) * (2 * opNorm V_A)) :=
                    mul_le_mul_of_nonneg_left hle zero_le_two
                _ ≤ 2 * ((1 / 2 : ℝ) * (2 * J)) := by
                    apply mul_le_mul_of_nonneg_left _ zero_le_two
                    exact mul_le_mul hI_le (by linarith) (mul_nonneg zero_le_two (opNorm_nonneg _)) (by norm_num)
                _ = 2 * J := by ring
            · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with v hv
              have hv0 : 0 < v := hv
              rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
              calc (Real.cosh (2 * Real.pi * v))⁻¹ * ‖∫ u in (0 : ℝ)..v, _‖
                  ≤ (Real.cosh (2 * Real.pi * v))⁻¹ * (v * (2 * opNorm V_A)) :=
                    mul_le_mul_of_nonneg_left (hinner_bd v hv0) (inv_nonneg.mpr (Real.cosh_pos _).le)
                _ = v * (Real.cosh (2 * Real.pi * v))⁻¹ * (2 * opNorm V_A) := by ring
          have htriv : 2 * opNorm (W_A s - W_r s) ≤ 8 * J :=
            le_trans (mul_le_mul_of_nonneg_left (opNorm_sub_seqTwirl_le_two xs_r hxs_r (W_A s)) zero_le_two) (by linarith)
          have hexp : Real.exp (c_w * ((r₀ : ℝ) + 1)) * Real.exp (-c_g * (r : ℝ) ^ θ_g) ≥ 1 := by
            rw [← Real.exp_add]; apply Real.one_le_exp
            have hrle : (r : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr0.le
            nlinarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) r) θ_g]
          dsimp only [K_w]
          have h8 : 8 * J ≤ 2 * C_w * ((2 * r₀ + 1) ^ d : ℝ) * Jp + 8 * Jp := by
            have hnn : 0 ≤ 2 * C_w * ((2 * r₀ + 1) ^ d : ℝ) * Jp := by positivity
            linarith
          calc 2 * opNorm (W_A s - W_r s) ≤ 8 * J := htriv
            _ = (8 * J) * 1 := by ring
            _ ≤ (2 * C_w * ((2 * r₀ + 1) ^ d : ℝ) * Jp + 8 * Jp) *
                  (Real.exp (c_w * ((r₀ : ℝ) + 1)) * Real.exp (-c_g * (r : ℝ) ^ θ_g)) :=
                mul_le_mul h8 hexp zero_le_one (by positivity)
            _ = _ := by ring
        · have hr0_le : r₀ ≤ r := not_lt.mp hr0
          dsimp only [W_r]; rw [hWA_eq s, hV₀_eq, hDA_s]
          have hlr := hw_lr I_s A z r₀ r hr0_le V₀
          have hexp_le : Real.exp (-c_w * ((r - r₀ : ℕ) : ℝ)) ≤
              Real.exp (c_w * ((r₀ : ℝ) + 1)) * Real.exp (-c_g * (r : ℝ) ^ θ_g) := by
            rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
            have hsubR : ((r - r₀ : ℕ) : ℝ) = (r : ℝ) - (r₀ : ℝ) := Nat.cast_sub hr0_le
            rw [hsubR]
            nlinarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) r) θ_g]
          dsimp only [K_w]
          have hcoef : 2 * (C_w * ((2 * r₀ + 1) ^ d : ℝ) * opNorm V₀) ≤
              2 * C_w * ((2 * r₀ + 1) ^ d : ℝ) * Jp + 8 * Jp := by
            have h1 : 2 * C_w * ((2 * r₀ + 1) ^ d : ℝ) * opNorm V₀ ≤ 2 * C_w * ((2 * r₀ + 1) ^ d : ℝ) * Jp :=
              mul_le_mul_of_nonneg_left (le_trans hV₀_norm hJ_le_Jp) (by positivity)
            linarith [hJp_pos]
          calc 2 * opNorm (adFunc (inducedHam I_s A) wFn (embedOp (Finset.filter_subset _ _) V₀) - seqTwirl xs_r _)
              ≤ 2 * (C_w * ((2 * r₀ + 1) ^ d : ℝ) * opNorm V₀ * Real.exp (-c_w * ((r - r₀ : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_left hlr zero_le_two
            _ = (2 * (C_w * ((2 * r₀ + 1) ^ d : ℝ) * opNorm V₀)) * Real.exp (-c_w * ((r - r₀ : ℕ) : ℝ)) := by ring
            _ ≤ (2 * C_w * ((2 * r₀ + 1) ^ d : ℝ) * Jp + 8 * Jp) *
                  (Real.exp (c_w * ((r₀ : ℝ) + 1)) * Real.exp (-c_g * (r : ℝ) ^ θ_g)) :=
                mul_le_mul hcoef hexp_le (Real.exp_pos _).le (by positivity)
            _ = _ := by ring
      have hcomm_bd : superOpHSNorm
          (((symMulOp (f_A s)).comp (-ckgParent (D_A s)) - (-ckgParent (D_A s)).comp (symMulOp (f_A s))) -
           ((symMulOp (f_r s)).comp (-A_r s) - (-A_r s).comp (symMulOp (f_r s)))) ≤
          C_c * Real.exp (-c_g * (r : ℝ) ^ θ_g) := by
        rw [hDA_s, hAr_eq]
        have hcg_c : c_g ≤ c_c := min_le_right _ _
        have hexp_le : Real.exp (-c_c * (r : ℝ) ^ θ_p) ≤ Real.exp (-c_g * (r : ℝ) ^ θ_g) :=
          Real.exp_le_exp.mpr (by dsimp only [θ_g]; nlinarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) r) θ_p])
        exact le_trans hcomm_res.2 (mul_le_mul_of_nonneg_left hexp_le hCc.le)
      dsimp only [C_g]
      linarith

end SecondTransportSec6End

end QuantumThermalization


