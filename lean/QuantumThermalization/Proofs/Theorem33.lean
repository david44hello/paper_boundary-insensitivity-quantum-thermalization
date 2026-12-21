-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Defs.ExternalInputs
import QuantumThermalization.Proofs.LatticeCore
import QuantumThermalization.Proofs.SpinAlgebraProps
import QuantumThermalization.Proofs.GibbsBounds
import QuantumThermalization.Proofs.PauliTwirl
import QuantumThermalization.Proofs.SitewiseWiring
import QuantumThermalization.Proofs.SuperOpNorms
import QuantumThermalization.Proofs.SuperTwirl
import QuantumThermalization.Proofs.Lemma31

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Theorem 3.3 (First-transport doubled unitary frame)

Proves `thm_3_3_first_transport_unitary_from_lem_3_2` unconditionally from:
- `lem_3_1_ordered_sparse_products_proved` (`Lemma 3.1`);
- `proof_core_lattice_and_coloring` (residue coloring `colorKey`);
- `LR.picard_lindelof_unitary_ode`;
- the statement of Lemma 3.2 (`local_infinitesimal_lift`).

Also exports the reusable `liftSuperOp` (tensor extension `Φ₀ ⊗ Id_{Λ \ A}`),
`gibbsPurif_embedOp`, and `gibbsPurif_zero_eq_bellState` lemmas needed for Theorem 1.1's
polylog purification preparation circuit.
-/

@[expose] public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

section LiftAndGibbsPurif

/-- Matrix unit `E_{a, b}` in `Matrix n n ℂ`. -/
private def t33MatUnit {n : Type*} [DecidableEq n] (a b : n) : Matrix n n ℂ :=
  Matrix.of fun i j => if i = a ∧ j = b then 1 else 0

private lemma t33_matrix_eq_sum_matUnit {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    M = ∑ a : n, ∑ b : n, M a b • t33MatUnit a b := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, t33MatUnit, Matrix.of_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro a _ ha
    apply Finset.sum_eq_zero; intro b _; simp [Ne.symm ha]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Lift a superoperator `Φ₀ : SuperOp d q A` (`A ⊆ Λ`) to `Φ₀ ⊗ Id_{Λ \ A}` on `Op d q Λ`. -/
def liftSuperOp {d q : ℕ} {A Λ : Finset (Site d)} (hA : A ⊆ Λ) (Φ₀ : SuperOp d q A) :
    SuperOp d q Λ where
  toFun M :=
    Matrix.of fun i j =>
      let c₁ : Config d q (Λ \ A) := fun y => i ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩
      let c₂ : Config d q (Λ \ A) := fun y => j ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩
      let slice : Op d q A := Matrix.of fun a b => M (mergeConfig a c₁) (mergeConfig b c₂)
      Φ₀ slice (fun x => i ⟨x.1, hA x.2⟩) (fun x => j ⟨x.1, hA x.2⟩)
  map_add' M₁ M₂ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply]
    change (Φ₀ ((Matrix.of fun a b => M₁ (mergeConfig a _) (mergeConfig b _)) +
      (Matrix.of fun a b => M₂ (mergeConfig a _) (mergeConfig b _)))) _ _ = _
    rw [map_add]; rfl
  map_smul' r M := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    change (Φ₀ (r • Matrix.of fun a b => M (mergeConfig a _) (mergeConfig b _))) _ _ = _
    rw [map_smul]; rfl

private lemma mergeConfig_split {d q : ℕ} {A Λ : Finset (Site d)} (hA : A ⊆ Λ) (i : Config d q Λ) :
    mergeConfig (fun x : A => i ⟨x.1, hA x.2⟩)
      (fun y : ↥(Λ \ A) => i ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) = i := by
  funext k; dsimp only [mergeConfig]; split_ifs <;> rfl

private lemma liftSuperOp_action {d q : ℕ} {A Λ : Finset (Site d)} (hA : A ⊆ Λ)
    (Φ₀ : SuperOp d q A) (X : Op d q A) (Y : Op d q (Λ \ A)) :
    liftSuperOp hA Φ₀ (embedOp hA X * embedOp Finset.sdiff_subset Y) =
      embedOp hA (Φ₀ X) * embedOp Finset.sdiff_subset Y := by
  have hprod : ∀ (Z : Op d q A) (i j : Config d q Λ),
      (embedOp hA Z * embedOp Finset.sdiff_subset Y) i j =
        Z (fun x => i ⟨x.1, hA x.2⟩) (fun x => j ⟨x.1, hA x.2⟩) *
        Y (fun y => i ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)
          (fun y => j ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) := by
    intro Z i j
    simp only [Matrix.mul_apply, embedOp, Matrix.of_apply]
    let c₀ : Config d q Λ := fun k => if k.1 ∈ A then j k else i k
    rw [Finset.sum_eq_single c₀]
    · have h1 : ∀ k : Λ, k.1 ∉ A → i k = c₀ k := fun k hk => by simp [c₀, hk]
      have h2 : ∀ k : Λ, k.1 ∉ Λ \ A → c₀ k = j k := fun k hk => by
        have hkA : k.1 ∈ A := by by_contra hnot; exact hk (Finset.mem_sdiff.mpr ⟨k.2, hnot⟩)
        simp [c₀, hkA]
      rw [ite_eq_left_iff.mpr fun h => absurd h1 h, ite_eq_left_iff.mpr fun h => absurd h2 h]
      congr 1
      · congr 1; funext x; simp [c₀, x.2]
      · congr 1; funext y; simp [c₀, (Finset.mem_sdiff.mp y.2).2]
    · intro c _ hc
      by_cases h1 : ∀ k : Λ, k.1 ∉ A → i k = c k
      · by_cases h2 : ∀ k : Λ, k.1 ∉ Λ \ A → c k = j k
        · exfalso; apply hc; funext k; dsimp only [c₀]; split_ifs with hk
          · exact (h2 k fun hm => (Finset.mem_sdiff.mp hm).2 hk)
          · exact (h1 k hk).symm
        · rw [ite_eq_right_iff.mpr fun h => absurd h h2, mul_zero]
      · rw [ite_eq_right_iff.mpr fun h => absurd h h1, zero_mul]
    · intro h; exact absurd (Finset.mem_univ c₀) h
  ext i j
  rw [hprod (Φ₀ X) i j]
  simp only [liftSuperOp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  have hslice : (Matrix.of fun a b =>
      (embedOp hA X * embedOp Finset.sdiff_subset Y)
        (mergeConfig a (fun y => i ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩))
        (mergeConfig b (fun y => j ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩))) =
      Y (fun y => i ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)
        (fun y => j ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) • X := by
    ext a b
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hprod X]
    have ha : (fun x : A => mergeConfig a (fun y => i ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) ⟨x.1, hA x.2⟩) = a := by
      funext x; simp [mergeConfig, x.2]
    have hb : (fun x : A => mergeConfig b (fun y => j ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) ⟨x.1, hA x.2⟩) = b := by
      funext x; simp [mergeConfig, x.2]
    have hc1 : (fun y : ↥(Λ \ A) => mergeConfig a (fun y' => i ⟨y'.1, (Finset.mem_sdiff.mp y'.2).1⟩)
        ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) = fun y => i ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩ := by
      funext y; simp [mergeConfig, (Finset.mem_sdiff.mp y.2).2]
    have hc2 : (fun y : ↥(Λ \ A) => mergeConfig b (fun y' => j ⟨y'.1, (Finset.mem_sdiff.mp y'.2).1⟩)
        ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) = fun y => j ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩ := by
      funext y; simp [mergeConfig, (Finset.mem_sdiff.mp y.2).2]
    rw [ha, hb, hc1, hc2, mul_comm]
  rw [hslice, map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]

lemma liftSuperOp_supportedIn {d q : ℕ} {A Λ : Finset (Site d)} (hA : A ⊆ Λ) (Φ₀ : SuperOp d q A) :
    SuperOpSupportedIn A hA (liftSuperOp hA Φ₀) :=
  ⟨Φ₀, liftSuperOp_action hA Φ₀⟩

lemma liftSuperOp_supportedIn_sub {d q : ℕ} {B A Λ : Finset (Site d)}
    (hBA : B ⊆ A) (hA : A ⊆ Λ) {Φ₀ : SuperOp d q A}
    (hΦ₀ : SuperOpSupportedIn B hBA Φ₀) :
    SuperOpSupportedIn B (hBA.trans hA) (liftSuperOp hA Φ₀) := by
  obtain ⟨Ψ₀, hΨ₀⟩ := hΦ₀
  refine ⟨Ψ₀, fun X Y => ?_⟩
  have hsub1 : A \ B ⊆ Λ \ B := fun z hz =>
    Finset.mem_sdiff.mpr ⟨hA (Finset.mem_sdiff.mp hz).1, (Finset.mem_sdiff.mp hz).2⟩
  have hsub2 : Λ \ A ⊆ Λ \ B := fun z hz =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz).1, fun h => (Finset.mem_sdiff.mp hz).2 (hBA h)⟩
  -- Check on matrix units of `Y`!
  have hunit : ∀ (a b : Config d q (Λ \ B)),
      liftSuperOp hA Φ₀ (embedOp (hBA.trans hA) X * embedOp Finset.sdiff_subset (t33MatUnit a b)) =
        embedOp (hBA.trans hA) (Ψ₀ X) * embedOp Finset.sdiff_subset (t33MatUnit a b) := by
    intro a b
    let E1 : Op d q (A \ B) :=
      t33MatUnit (fun z => a ⟨z.1, hsub1 z.2⟩) (fun z => b ⟨z.1, hsub1 z.2⟩)
    let E2 : Op d q (Λ \ A) :=
      t33MatUnit (fun z => a ⟨z.1, hsub2 z.2⟩) (fun z => b ⟨z.1, hsub2 z.2⟩)
    have hfac : embedOp (hBA.trans hA) X * embedOp Finset.sdiff_subset (t33MatUnit a b) =
        embedOp hA (embedOp hBA X * embedOp Finset.sdiff_subset E1) *
          embedOp Finset.sdiff_subset E2 := by
      ext i j
      simp only [Matrix.mul_apply, embedOp, Matrix.of_apply, t33MatUnit]
      -- Both sides equal `X(i|_B, j|_B) * 1_{i|_{A\B} = a|_{A\B}} * 1_{j|_{A\B} = b|_{A\B}} * 1_{i|_{Λ\A} = a|_{Λ\A}} * 1_{j|_{Λ\A} = b|_{Λ\A}}`!
      have hprod_eval : ∀ (S : Finset (Site d)) (hS : S ⊆ Λ) (P : Op d q S) (Q : Op d q (Λ \ S)),
          (embedOp hS P * embedOp Finset.sdiff_subset Q) i j =
            P (fun z => i ⟨z.1, hS z.2⟩) (fun z => j ⟨z.1, hS z.2⟩) *
            Q (fun z => i ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩)
              (fun z => j ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩) := by
        intro S hS P Q
        simp only [Matrix.mul_apply, embedOp, Matrix.of_apply]
        let c₀ : Config d q Λ := fun k => if k.1 ∈ S then j k else i k
        rw [Finset.sum_eq_single c₀]
        · have h1 : ∀ k : Λ, k.1 ∉ S → i k = c₀ k := fun k hk => by simp [c₀, hk]
          have h2 : ∀ k : Λ, k.1 ∉ Λ \ S → c₀ k = j k := fun k hk => by
            have hkS : k.1 ∈ S := by by_contra hnot; exact hk (Finset.mem_sdiff.mpr ⟨k.2, hnot⟩)
            simp [c₀, hkS]
          rw [ite_eq_left_iff.mpr fun h => absurd h1 h, ite_eq_left_iff.mpr fun h => absurd h2 h]
          congr 1
          · congr 1; funext x; simp [c₀, x.2]
          · congr 1; funext y; simp [c₀, (Finset.mem_sdiff.mp y.2).2]
        · intro c _ hc
          by_cases h1 : ∀ k : Λ, k.1 ∉ S → i k = c k
          · by_cases h2 : ∀ k : Λ, k.1 ∉ Λ \ S → c k = j k
            · exfalso; apply hc; funext k; dsimp only [c₀]; split_ifs with hk
              · exact h2 k fun hm => (Finset.mem_sdiff.mp hm).2 hk
              · exact (h1 k hk).symm
            · rw [ite_eq_right_iff.mpr fun h => absurd h h2, mul_zero]
          · rw [ite_eq_right_iff.mpr fun h => absurd h h1, zero_mul]
        · intro h; exact absurd (Finset.mem_univ c₀) h
      have hprod_evalA : ∀ (iA jA : Config d q A),
          (embedOp hBA X * embedOp Finset.sdiff_subset E1) iA jA =
            X (fun z => iA ⟨z.1, hBA z.2⟩) (fun z => jA ⟨z.1, hBA z.2⟩) *
            E1 (fun z => iA ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩)
               (fun z => jA ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩) := by
        intro iA jA
        simp only [Matrix.mul_apply, embedOp, Matrix.of_apply]
        let c₀ : Config d q A := fun k => if k.1 ∈ B then jA k else iA k
        rw [Finset.sum_eq_single c₀]
        · have h1 : ∀ k : A, k.1 ∉ B → iA k = c₀ k := fun k hk => by simp [c₀, hk]
          have h2 : ∀ k : A, k.1 ∉ A \ B → c₀ k = jA k := fun k hk => by
            have hkB : k.1 ∈ B := by by_contra hnot; exact hk (Finset.mem_sdiff.mpr ⟨k.2, hnot⟩)
            simp [c₀, hkB]
          rw [ite_eq_left_iff.mpr fun h => absurd h1 h, ite_eq_left_iff.mpr fun h => absurd h2 h]
          congr 1
          · congr 1; funext x; simp [c₀, x.2]
          · congr 1; funext y; simp [c₀, (Finset.mem_sdiff.mp y.2).2]
        · intro c _ hc
          by_cases h1 : ∀ k : A, k.1 ∉ B → iA k = c k
          · by_cases h2 : ∀ k : A, k.1 ∉ A \ B → c k = jA k
            · exfalso; apply hc; funext k; dsimp only [c₀]; split_ifs with hk
              · exact h2 k fun hm => (Finset.mem_sdiff.mp hm).2 hk
              · exact (h1 k hk).symm
            · rw [ite_eq_right_iff.mpr fun h => absurd h h2, mul_zero]
          · rw [ite_eq_right_iff.mpr fun h => absurd h h1, zero_mul]
        · intro h; exact absurd (Finset.mem_univ c₀) h
      have hL := hprod_eval B (hBA.trans hA) X (t33MatUnit a b)
      have hR := hprod_eval A hA (embedOp hBA X * embedOp Finset.sdiff_subset E1) E2
      change (embedOp (hBA.trans hA) X * embedOp Finset.sdiff_subset (t33MatUnit a b)) i j =
        (embedOp hA (embedOp hBA X * embedOp Finset.sdiff_subset E1) * embedOp Finset.sdiff_subset E2) i j
      rw [hL, hR, hprod_evalA, mul_assoc]
      congr 1
      dsimp only [E1, E2, t33MatUnit, Matrix.of_apply]
      by_cases hfull : (fun z : ↥(Λ \ B) => i ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩) = a ∧
          (fun z : ↥(Λ \ B) => j ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩) = b
      · rcases hfull with ⟨hi_eq, hj_eq⟩
        have h1 : (fun z : ↥(A \ B) => i ⟨z.1, hA (Finset.mem_sdiff.mp z.2).1⟩) = fun z => a ⟨z.1, hsub1 z.2⟩ := by
          funext z; exact congrFun hi_eq ⟨z.1, hsub1 z.2⟩
        have h2 : (fun z : ↥(A \ B) => j ⟨z.1, hA (Finset.mem_sdiff.mp z.2).1⟩) = fun z => b ⟨z.1, hsub1 z.2⟩ := by
          funext z; exact congrFun hj_eq ⟨z.1, hsub1 z.2⟩
        have h3 : (fun z : ↥(Λ \ A) => i ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩) = fun z => a ⟨z.1, hsub2 z.2⟩ := by
          funext z; exact congrFun hi_eq ⟨z.1, hsub2 z.2⟩
        have h4 : (fun z : ↥(Λ \ A) => j ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩) = fun z => b ⟨z.1, hsub2 z.2⟩ := by
          funext z; exact congrFun hj_eq ⟨z.1, hsub2 z.2⟩
        simp [hi_eq, hj_eq, h1, h2, h3, h4]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hfull]
        by_cases h12 : (fun z : ↥(A \ B) => i ⟨z.1, hA (Finset.mem_sdiff.mp z.2).1⟩) = (fun z => a ⟨z.1, hsub1 z.2⟩) ∧
            (fun z : ↥(A \ B) => j ⟨z.1, hA (Finset.mem_sdiff.mp z.2).1⟩) = (fun z => b ⟨z.1, hsub1 z.2⟩)
        · by_cases h34 : (fun z : ↥(Λ \ A) => i ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩) = (fun z => a ⟨z.1, hsub2 z.2⟩) ∧
              (fun z : ↥(Λ \ A) => j ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩) = (fun z => b ⟨z.1, hsub2 z.2⟩)
          · exfalso; apply hfull; constructor
            · funext z; by_cases hzA : z.1 ∈ A
              · exact congrFun h12.1 ⟨z.1, Finset.mem_sdiff.mpr ⟨hzA, (Finset.mem_sdiff.mp z.2).2⟩⟩
              · exact congrFun h34.1 ⟨z.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp z.2).1, hzA⟩⟩
            · funext z; by_cases hzA : z.1 ∈ A
              · exact congrFun h12.2 ⟨z.1, Finset.mem_sdiff.mpr ⟨hzA, (Finset.mem_sdiff.mp z.2).2⟩⟩
              · exact congrFun h34.2 ⟨z.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp z.2).1, hzA⟩⟩
          · rw [ite_eq_right_iff.mpr fun h => absurd h h34, mul_zero]
        · rw [ite_eq_right_iff.mpr fun h => absurd h h12, zero_mul]
    have hfac2 : embedOp (hBA.trans hA) (Ψ₀ X) * embedOp Finset.sdiff_subset (t33MatUnit a b) =
        embedOp hA (embedOp hBA (Ψ₀ X) * embedOp Finset.sdiff_subset E1) *
          embedOp Finset.sdiff_subset E2 := by
      -- Same proof as `hfac`, with `Ψ₀ X` in place of `X`!
      have hfac_any : ∀ (W : Op d q B),
          embedOp (hBA.trans hA) W * embedOp Finset.sdiff_subset (t33MatUnit a b) =
            embedOp hA (embedOp hBA W * embedOp Finset.sdiff_subset E1) *
              embedOp Finset.sdiff_subset E2 := by
        intro W
        ext i j
        have hprod_eval : ∀ (S : Finset (Site d)) (hS : S ⊆ Λ) (P : Op d q S) (Q : Op d q (Λ \ S)),
            (embedOp hS P * embedOp Finset.sdiff_subset Q) i j =
              P (fun z => i ⟨z.1, hS z.2⟩) (fun z => j ⟨z.1, hS z.2⟩) *
              Q (fun z => i ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩)
                (fun z => j ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩) := by
          intro S hS P Q
          simp only [Matrix.mul_apply, embedOp, Matrix.of_apply]
          let c₀ : Config d q Λ := fun k => if k.1 ∈ S then j k else i k
          rw [Finset.sum_eq_single c₀]
          · have h1 : ∀ k : Λ, k.1 ∉ S → i k = c₀ k := fun k hk => by simp [c₀, hk]
            have h2 : ∀ k : Λ, k.1 ∉ Λ \ S → c₀ k = j k := fun k hk => by
              have hkS : k.1 ∈ S := by by_contra hnot; exact hk (Finset.mem_sdiff.mpr ⟨k.2, hnot⟩)
              simp [c₀, hkS]
            rw [ite_eq_left_iff.mpr fun h => absurd h1 h, ite_eq_left_iff.mpr fun h => absurd h2 h]
            congr 1
            · congr 1; funext x; simp [c₀, x.2]
            · congr 1; funext y; simp [c₀, (Finset.mem_sdiff.mp y.2).2]
          · intro c _ hc
            by_cases h1 : ∀ k : Λ, k.1 ∉ S → i k = c k
            · by_cases h2 : ∀ k : Λ, k.1 ∉ Λ \ S → c k = j k
              · exfalso; apply hc; funext k; dsimp only [c₀]; split_ifs with hk
                · exact h2 k fun hm => (Finset.mem_sdiff.mp hm).2 hk
                · exact (h1 k hk).symm
              · rw [ite_eq_right_iff.mpr fun h => absurd h h2, mul_zero]
            · rw [ite_eq_right_iff.mpr fun h => absurd h h1, zero_mul]
          · intro h; exact absurd (Finset.mem_univ c₀) h
        have hprod_evalA : ∀ (iA jA : Config d q A),
            (embedOp hBA W * embedOp Finset.sdiff_subset E1) iA jA =
              W (fun z => iA ⟨z.1, hBA z.2⟩) (fun z => jA ⟨z.1, hBA z.2⟩) *
              E1 (fun z => iA ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩)
                 (fun z => jA ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩) := by
          intro iA jA
          simp only [Matrix.mul_apply, embedOp, Matrix.of_apply]
          let c₀ : Config d q A := fun k => if k.1 ∈ B then jA k else iA k
          rw [Finset.sum_eq_single c₀]
          · have h1 : ∀ k : A, k.1 ∉ B → iA k = c₀ k := fun k hk => by simp [c₀, hk]
            have h2 : ∀ k : A, k.1 ∉ A \ B → c₀ k = jA k := fun k hk => by
              have hkB : k.1 ∈ B := by by_contra hnot; exact hk (Finset.mem_sdiff.mpr ⟨k.2, hnot⟩)
              simp [c₀, hkB]
            rw [ite_eq_left_iff.mpr fun h => absurd h1 h, ite_eq_left_iff.mpr fun h => absurd h2 h]
            congr 1
            · congr 1; funext x; simp [c₀, x.2]
            · congr 1; funext y; simp [c₀, (Finset.mem_sdiff.mp y.2).2]
          · intro c _ hc
            by_cases h1 : ∀ k : A, k.1 ∉ B → iA k = c k
            · by_cases h2 : ∀ k : A, k.1 ∉ A \ B → c k = jA k
              · exfalso; apply hc; funext k; dsimp only [c₀]; split_ifs with hk
                · exact h2 k fun hm => (Finset.mem_sdiff.mp hm).2 hk
                · exact (h1 k hk).symm
              · rw [ite_eq_right_iff.mpr fun h => absurd h h2, mul_zero]
            · rw [ite_eq_right_iff.mpr fun h => absurd h h1, zero_mul]
          · intro h; exact absurd (Finset.mem_univ c₀) h
        rw [hprod_eval B (hBA.trans hA) W (t33MatUnit a b),
          hprod_eval A hA (embedOp hBA W * embedOp Finset.sdiff_subset E1) E2, hprod_evalA, mul_assoc]
        congr 1
        dsimp only [E1, E2, t33MatUnit, Matrix.of_apply]
        by_cases hfull : (fun z : ↥(Λ \ B) => i ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩) = a ∧
            (fun z : ↥(Λ \ B) => j ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩) = b
        · rcases hfull with ⟨hi_eq, hj_eq⟩
          have h1 : (fun z : ↥(A \ B) => i ⟨z.1, hA (Finset.mem_sdiff.mp z.2).1⟩) = (fun z => a ⟨z.1, hsub1 z.2⟩) := by
            funext z; exact congrFun hi_eq ⟨z.1, hsub1 z.2⟩
          have h2 : (fun z : ↥(A \ B) => j ⟨z.1, hA (Finset.mem_sdiff.mp z.2).1⟩) = (fun z => b ⟨z.1, hsub1 z.2⟩) := by
            funext z; exact congrFun hj_eq ⟨z.1, hsub1 z.2⟩
          have h3 : (fun z : ↥(Λ \ A) => i ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩) = (fun z => a ⟨z.1, hsub2 z.2⟩) := by
            funext z; exact congrFun hi_eq ⟨z.1, hsub2 z.2⟩
          have h4 : (fun z : ↥(Λ \ A) => j ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩) = (fun z => b ⟨z.1, hsub2 z.2⟩) := by
            funext z; exact congrFun hj_eq ⟨z.1, hsub2 z.2⟩
          simp [hi_eq, hj_eq, h1, h2, h3, h4]
        · rw [ite_eq_right_iff.mpr fun h => absurd h hfull]
          by_cases h12 : (fun z : ↥(A \ B) => i ⟨z.1, hA (Finset.mem_sdiff.mp z.2).1⟩) = (fun z => a ⟨z.1, hsub1 z.2⟩) ∧
              (fun z : ↥(A \ B) => j ⟨z.1, hA (Finset.mem_sdiff.mp z.2).1⟩) = (fun z => b ⟨z.1, hsub1 z.2⟩)
          · by_cases h34 : (fun z : ↥(Λ \ A) => i ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩) = (fun z => a ⟨z.1, hsub2 z.2⟩) ∧
                (fun z : ↥(Λ \ A) => j ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩) = (fun z => b ⟨z.1, hsub2 z.2⟩)
            · exfalso; apply hfull; constructor
              · funext z; by_cases hzA : z.1 ∈ A
                · exact congrFun h12.1 ⟨z.1, Finset.mem_sdiff.mpr ⟨hzA, (Finset.mem_sdiff.mp z.2).2⟩⟩
                · exact congrFun h34.1 ⟨z.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp z.2).1, hzA⟩⟩
              · funext z; by_cases hzA : z.1 ∈ A
                · exact congrFun h12.2 ⟨z.1, Finset.mem_sdiff.mpr ⟨hzA, (Finset.mem_sdiff.mp z.2).2⟩⟩
                · exact congrFun h34.2 ⟨z.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp z.2).1, hzA⟩⟩
            · rw [ite_eq_right_iff.mpr fun h => absurd h h34, mul_zero]
          · rw [ite_eq_right_iff.mpr fun h => absurd h h12, zero_mul]
      exact hfac_any (Ψ₀ X)
    rw [hfac, liftSuperOp_action, hΨ₀, hfac2]
  let embY : Op d q (Λ \ B) →ₗ[ℂ] Op d q Λ :=
    { toFun := embedOp Finset.sdiff_subset, map_add' := embedOp_add _, map_smul' := embedOp_smul _ }
  change liftSuperOp hA Φ₀ (embedOp (hBA.trans hA) X * embY Y) =
    embedOp (hBA.trans hA) (Ψ₀ X) * embY Y
  rw [t33_matrix_eq_sum_matUnit Y, map_sum, Matrix.mul_sum, map_sum, Matrix.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [map_sum, Matrix.mul_sum, map_sum, Matrix.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  rw [map_smul, Matrix.mul_smul, map_smul, Matrix.mul_smul]
  exact congrArg (Y a b • ·) (hunit a b)

lemma liftSuperOp_sub {d q : ℕ} {A Λ : Finset (Site d)} (hA : A ⊆ Λ) (Φ₁ Φ₂ : SuperOp d q A) :
    liftSuperOp hA (Φ₁ - Φ₂) = liftSuperOp hA Φ₁ - liftSuperOp hA Φ₂ := by
  ext M i j; simp [liftSuperOp]

lemma liftSuperOp_continuousOn {d q : ℕ} {A Λ : Finset (Site d)} (hA : A ⊆ Λ)
    (G : ℝ → SuperOp d q A) (S : Set ℝ)
    (hcont : ∀ X : Op d q A, ContinuousOn (fun s => G s X) S) (M : Op d q Λ) :
    ContinuousOn (fun s => liftSuperOp hA (G s) M) S := by
  refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
  dsimp only [liftSuperOp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  have hc := hcont (Matrix.of fun a b =>
    M (mergeConfig a (fun y => i ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩))
      (mergeConfig b (fun y => j ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)))
  exact ((continuous_apply _).comp (continuous_apply _)).comp_continuousOn hc

lemma liftSuperOp_preservesHermitian {d q : ℕ} {A Λ : Finset (Site d)} (hA : A ⊆ Λ)
    {Φ₀ : SuperOp d q A} (hH : PreservesHermitian Φ₀) :
    PreservesHermitian (liftSuperOp hA Φ₀) := by
  intro M
  ext i j
  have hsl : (Matrix.of fun (a b : Config d q A) =>
        Mᴴ (mergeConfig a (fun y : ↥(Λ \ A) => i ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩))
           (mergeConfig b (fun y : ↥(Λ \ A) => j ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩))) =
      (Matrix.of fun (a b : Config d q A) =>
        M (mergeConfig a (fun y : ↥(Λ \ A) => j ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩))
          (mergeConfig b (fun y : ↥(Λ \ A) => i ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)))ᴴ := by
    ext a b; simp [Matrix.conjTranspose_apply]
  change (Φ₀ (Matrix.of fun (a b : Config d q A) =>
        Mᴴ (mergeConfig a (fun y : ↥(Λ \ A) => i ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩))
           (mergeConfig b (fun y : ↥(Λ \ A) => j ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩))))
        (fun x => i ⟨x.1, hA x.2⟩) (fun x => j ⟨x.1, hA x.2⟩) =
      star ((Φ₀ (Matrix.of fun (a b : Config d q A) =>
        M (mergeConfig a (fun y : ↥(Λ \ A) => j ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩))
          (mergeConfig b (fun y : ↥(Λ \ A) => i ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩))))
        (fun x => j ⟨x.1, hA x.2⟩) (fun x => i ⟨x.1, hA x.2⟩))
  rw [hsl, hH]; rfl

private def splitConfigEquiv {d q : ℕ} {A Λ : Finset (Site d)} (hA : A ⊆ Λ) :
    Config d q Λ ≃ Config d q A × Config d q (Λ \ A) where
  toFun i := (fun x => i ⟨x.1, hA x.2⟩, fun y => i ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)
  invFun p := mergeConfig p.1 p.2
  left_inv i := mergeConfig_split hA i
  right_inv p := Prod.ext
    (funext fun x => by simp [mergeConfig, x.2])
    (funext fun y => by simp [mergeConfig, (Finset.mem_sdiff.mp y.2).2])

lemma liftSuperOp_skew {d q : ℕ} {A Λ : Finset (Site d)} (hA : A ⊆ Λ)
    {Φ₀ : SuperOp d q A} (hskew : ∀ X Y : Op d q A, hsInner (Φ₀ X) Y = -hsInner X (Φ₀ Y)) :
    ∀ M N : Op d q Λ, hsInner (liftSuperOp hA Φ₀ M) N = -hsInner M (liftSuperOp hA Φ₀ N) := by
  intro M N
  let e := splitConfigEquiv (q := q) hA
  have hhs_eq : ∀ P Q : Op d q Λ, hsInner P Q =
      ∑ c₁ : Config d q (Λ \ A), ∑ c₂ : Config d q (Λ \ A),
        hsInner (Matrix.of fun a b => P (mergeConfig a c₁) (mergeConfig b c₂))
                (Matrix.of fun a b => Q (mergeConfig a c₁) (mergeConfig b c₂)) := by
    intro P Q
    unfold hsInner
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    have h1 : ∑ i : Config d q Λ, ∑ j : Config d q Λ, star (P j i) * Q j i =
        ∑ p : Config d q A × Config d q (Λ \ A), ∑ p' : Config d q A × Config d q (Λ \ A),
          star (P (mergeConfig p'.1 p'.2) (mergeConfig p.1 p.2)) *
            Q (mergeConfig p'.1 p'.2) (mergeConfig p.1 p.2) := by
      refine Fintype.sum_equiv e _ _ fun i => ?_
      refine Fintype.sum_equiv e _ _ fun j => ?_
      have hi : mergeConfig (e i).1 (e i).2 = i := mergeConfig_split hA i
      have hj : mergeConfig (e j).1 (e j).2 = j := mergeConfig_split hA j
      rw [hi, hj]
    rw [h1]
    simp only [Fintype.sum_prod_type]
    calc ∑ a₂, ∑ c₂, ∑ a₁, ∑ c₁, star (P (mergeConfig a₁ c₁) (mergeConfig a₂ c₂)) * Q (mergeConfig a₁ c₁) (mergeConfig a₂ c₂)
        = ∑ c₂, ∑ a₂, ∑ c₁, ∑ a₁, star (P (mergeConfig a₁ c₁) (mergeConfig a₂ c₂)) * Q (mergeConfig a₁ c₁) (mergeConfig a₂ c₂) := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro c₂ _
          apply Finset.sum_congr rfl; intro a₂ _; exact Finset.sum_comm
      _ = ∑ c₂, ∑ c₁, ∑ a₂, ∑ a₁, star (P (mergeConfig a₁ c₁) (mergeConfig a₂ c₂)) * Q (mergeConfig a₁ c₁) (mergeConfig a₂ c₂) := by
          apply Finset.sum_congr rfl; intro c₂ _; exact Finset.sum_comm
      _ = ∑ c₁, ∑ c₂, ∑ a₂, ∑ a₁, star (P (mergeConfig a₁ c₁) (mergeConfig a₂ c₂)) * Q (mergeConfig a₁ c₁) (mergeConfig a₂ c₂) :=
          Finset.sum_comm
  rw [hhs_eq (liftSuperOp hA Φ₀ M) N, hhs_eq M (liftSuperOp hA Φ₀ N)]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro c₁ _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro c₂ _
  have hsl : ∀ K : Op d q Λ,
      (Matrix.of fun a b => (liftSuperOp hA Φ₀ K) (mergeConfig a c₁) (mergeConfig b c₂)) =
      Φ₀ (Matrix.of fun a b => K (mergeConfig a c₁) (mergeConfig b c₂)) := fun K => by
    ext a b
    simp only [liftSuperOp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    have h1 : (fun y : ↥(Λ \ A) => mergeConfig a c₁ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) = c₁ := by
      funext y; simp [mergeConfig, (Finset.mem_sdiff.mp y.2).2]
    have h2 : (fun y : ↥(Λ \ A) => mergeConfig b c₂ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) = c₂ := by
      funext y; simp [mergeConfig, (Finset.mem_sdiff.mp y.2).2]
    have h3 : (fun x : A => mergeConfig a c₁ ⟨x.1, hA x.2⟩) = a := by funext x; simp [mergeConfig, x.2]
    have h4 : (fun x : A => mergeConfig b c₂ ⟨x.1, hA x.2⟩) = b := by funext x; simp [mergeConfig, x.2]
    rw [h1, h2, h3, h4]
  rw [hsl M, hsl N]
  exact hskew _ _

lemma superOpHSNorm_liftSuperOp_le {d q : ℕ} {A Λ : Finset (Site d)} (hA : A ⊆ Λ)
    (Φ₀ : SuperOp d q A) :
    superOpHSNorm (liftSuperOp hA Φ₀) ≤ superOpHSNorm Φ₀ := by
  refine superOpHSNorm_le_of_bound _ (superOpHSNorm_nonneg _) fun M => ?_
  let e := splitConfigEquiv (q := q) hA
  have hsq : ∀ K : Op d q Λ, (hsNorm K) ^ 2 =
      ∑ c₁ : Config d q (Λ \ A), ∑ c₂ : Config d q (Λ \ A),
        (hsNorm (Matrix.of fun a b => K (mergeConfig a c₁) (mergeConfig b c₂))) ^ 2 := by
    intro K
    rw [hsNorm_sq_eq_sum_mat]
    simp_rw [hsNorm_sq_eq_sum_mat, Matrix.of_apply]
    have h1 : ∑ i : Config d q Λ, ∑ j : Config d q Λ, ‖K i j‖ ^ 2 =
        ∑ p : Config d q A × Config d q (Λ \ A), ∑ p' : Config d q A × Config d q (Λ \ A),
          ‖K (mergeConfig p.1 p.2) (mergeConfig p'.1 p'.2)‖ ^ 2 := by
      refine Fintype.sum_equiv e _ _ fun i => ?_
      refine Fintype.sum_equiv e _ _ fun j => ?_
      have hi : mergeConfig (e i).1 (e i).2 = i := mergeConfig_split hA i
      have hj : mergeConfig (e j).1 (e j).2 = j := mergeConfig_split hA j
      rw [hi, hj]
    rw [h1]
    simp only [Fintype.sum_prod_type]
    calc ∑ a₁, ∑ c₁, ∑ a₂, ∑ c₂, ‖K (mergeConfig a₁ c₁) (mergeConfig a₂ c₂)‖ ^ 2
        = ∑ c₁, ∑ a₁, ∑ c₂, ∑ a₂, ‖K (mergeConfig a₁ c₁) (mergeConfig a₂ c₂)‖ ^ 2 := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro c₁ _
          apply Finset.sum_congr rfl; intro a₁ _; exact Finset.sum_comm
      _ = ∑ c₁, ∑ c₂, ∑ a₁, ∑ a₂, ‖K (mergeConfig a₁ c₁) (mergeConfig a₂ c₂)‖ ^ 2 := by
          apply Finset.sum_congr rfl; intro c₁ _; exact Finset.sum_comm
  have hle_sq : (hsNorm (liftSuperOp hA Φ₀ M)) ^ 2 ≤ (superOpHSNorm Φ₀ * hsNorm M) ^ 2 := by
    rw [hsq (liftSuperOp hA Φ₀ M), mul_pow, hsq M, Finset.mul_sum]
    apply Finset.sum_le_sum; intro c₁ _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro c₂ _
    have hsl : (Matrix.of fun a b => (liftSuperOp hA Φ₀ M) (mergeConfig a c₁) (mergeConfig b c₂)) =
        Φ₀ (Matrix.of fun a b => M (mergeConfig a c₁) (mergeConfig b c₂)) := by
      ext a b
      simp only [liftSuperOp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
      have h1 : (fun y : ↥(Λ \ A) => mergeConfig a c₁ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) = c₁ := by
        funext y; simp [mergeConfig, (Finset.mem_sdiff.mp y.2).2]
      have h2 : (fun y : ↥(Λ \ A) => mergeConfig b c₂ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) = c₂ := by
        funext y; simp [mergeConfig, (Finset.mem_sdiff.mp y.2).2]
      have h3 : (fun x : A => mergeConfig a c₁ ⟨x.1, hA x.2⟩) = a := by funext x; simp [mergeConfig, x.2]
      have h4 : (fun x : A => mergeConfig b c₂ ⟨x.1, hA x.2⟩) = b := by funext x; simp [mergeConfig, x.2]
      rw [h1, h2, h3, h4]
    rw [hsl, ← mul_pow]
    exact pow_le_pow_left₀ (hsNorm_nonneg_mat _) (hsNorm_apply_le Φ₀ _) 2
  nlinarith [hsNorm_nonneg_mat (liftSuperOp hA Φ₀ M),
    mul_nonneg (superOpHSNorm_nonneg Φ₀) (hsNorm_nonneg_mat M)]

lemma gibbsPurif_zero_eq_bellState {d q : ℕ} (Λ : Finset (Site d)) :
    gibbsPurif (0 : Op d q Λ) = bellState Λ := by
  haveI : Nonempty (Config d q Λ) := ⟨fun _ => ⟨0, by positivity⟩⟩
  obtain ⟨Z, hZpos, hZeq, hσ⟩ := gibbsState_eq_cfc (Matrix.isHermitian_zero (n := Config d q Λ))
  have hZval : Z = (2 : ℝ) ^ (q * Λ.card) := by
    have htr : (matExp (-(0 : Op d q Λ))).trace = (((2 : ℝ) ^ (q * Λ.card) : ℝ) : ℂ) := by
      simp only [neg_zero, matExp, NormedSpace.exp_zero, Matrix.trace_one, Fintype.card_pi,
        Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      rw [← pow_mul]; push_cast; ring
    have hre := congrArg Complex.re htr
    have h1 := congrArg Complex.re hZeq
    simp only [Complex.ofReal_re] at hre h1
    linarith
  have hzero : (0 : Op d q Λ).IsHermitian := Matrix.isHermitian_zero
  unfold gibbsPurif bellState
  rw [cfc_gibbsState_eq_fromEig hzero Z hσ Real.sqrt Real.continuous_sqrt.continuousOn]
  have hev0 : ∀ i : Config d q Λ, hzero.eigenvalues i = 0 := by
    intro i
    have hmem := Matrix.IsHermitian.eigenvalues_mem_spectrum_real hzero i
    rw [spectrum.zero_eq] at hmem
    exact Set.mem_singleton_iff.mp hmem
  unfold fromEig
  have hdiag : (Matrix.diagonal fun i : Config d q Λ =>
      (Real.sqrt (Z⁻¹ * Real.exp (-hzero.eigenvalues i)) : ℂ)) =
      ((Real.sqrt ((2 : ℝ) ^ (q * Λ.card)))⁻¹ : ℂ) • (1 : Op d q Λ) := by
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, hev0, neg_zero, Real.exp_zero, mul_one, hZval,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Real.sqrt_inv, Complex.ofReal_inv]
    · simp [hij]
  dsimp only
  rw [hdiag, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hu : (hzero.eigenvectorUnitary : Op d q Λ) * (hzero.eigenvectorUnitary : Op d q Λ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hzero.eigenvectorUnitary.2
  rw [hu]

lemma gibbsPurif_embedOp {d q : ℕ} {A Λ : Finset (Site d)} (hA : A ⊆ Λ)
    (D : Op d q A) (hD : D.IsHermitian) :
    gibbsPurif (embedOp hA D) =
      embedOp hA (gibbsPurif D) * embedOp Finset.sdiff_subset (bellState (Λ \ A)) := by
  haveI : Nonempty (Config d q A) := ⟨fun _ => ⟨0, by positivity⟩⟩
  haveI : Nonempty (Config d q Λ) := ⟨fun _ => ⟨0, by positivity⟩⟩
  let φstar : Op d q A →⋆ₐ[ℂ] Op d q Λ :=
    { toFun := embedOp hA
      map_one' := embedOp_one hA
      map_mul' := embedOp_mul hA
      map_zero' := embedOp_zero hA
      map_add' := embedOp_add hA
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, embedOp_smul, embedOp_one]
      map_star' := fun X => by
        change embedOp hA Xᴴ = (embedOp hA X)ᴴ
        exact (embedOp_conjTranspose hA X).symm }
  have hD_emb_herm : (embedOp hA D).IsHermitian := embedOp_isHermitian hA hD
  obtain ⟨Z, hZpos, hZeq, hσ⟩ := gibbsState_eq_cfc hD
  obtain ⟨ZΛ, hZΛpos, hZΛeq, hσΛ⟩ := gibbsState_eq_cfc hD_emb_herm
  have hD_exp : matExp (-(embedOp hA D)) = embedOp hA (matExp (-D)) := by
    have hmeA : matExp (-D) = cfc (fun x : ℝ => Real.exp (-x)) D := by
      rw [matExp_neg_eq_gibbsUnnorm hD, hD.cfc_eq]
      unfold gibbsUnnorm fromEig Matrix.IsHermitian.cfc
      simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      rfl
    have hmeΛ : matExp (-(embedOp hA D)) = cfc (fun x : ℝ => Real.exp (-x)) (embedOp hA D) := by
      rw [matExp_neg_eq_gibbsUnnorm hD_emb_herm, hD_emb_herm.cfc_eq]
      unfold gibbsUnnorm fromEig Matrix.IsHermitian.cfc
      simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      rfl
    rw [hmeA, hmeΛ]
    exact (StarAlgHom.map_cfc φstar (fun x : ℝ => Real.exp (-x)) D
      (hφ := φstar.toLinearMap.continuous_of_finiteDimensional)).symm
  have htr : (embedOp hA (matExp (-D))).trace =
      (((2 : ℝ) ^ (q * (Λ \ A).card) : ℝ) : ℂ) * (matExp (-D)).trace := by
    let e := splitConfigEquiv (q := q) hA
    simp only [Matrix.trace, Matrix.diag]
    have hsum : ∑ i : Config d q Λ, embedOp hA (matExp (-D)) i i =
        ∑ p : Config d q A × Config d q (Λ \ A),
          embedOp hA (matExp (-D)) (mergeConfig p.1 p.2) (mergeConfig p.1 p.2) :=
      Fintype.sum_equiv e _ _ fun i => by
        have hi : mergeConfig (e i).1 (e i).2 = i := mergeConfig_split hA i
        rw [hi]
    rw [hsum, Fintype.sum_prod_type]
    have hterm : ∀ (a : Config d q A) (c : Config d q (Λ \ A)),
        embedOp hA (matExp (-D)) (mergeConfig a c) (mergeConfig a c) = matExp (-D) a a := fun a c => by
      dsimp only [embedOp]
      rw [Matrix.of_apply, ite_eq_left_iff.mpr fun h => absurd (fun _ _ => rfl) h]
      have ha : (fun x : A => mergeConfig a c ⟨x.1, hA x.2⟩) = a := by funext x; simp [mergeConfig, x.2]
      rw [ha]
    have hsum_c : ∀ a : Config d q A,
        ∑ _c : Config d q (Λ \ A), matExp (-D) a a =
          (((2 : ℝ) ^ (q * (Λ \ A).card) : ℝ) : ℂ) * matExp (-D) a a := fun a => by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
        Finset.prod_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← pow_mul]
      push_cast; rfl
    simp_rw [hterm, hsum_c, ← Finset.mul_sum]
  have hZΛ_val : ZΛ = (2 : ℝ) ^ (q * (Λ \ A).card) * Z := by
    rw [hD_exp, htr, hZeq] at hZΛeq
    have hre := congrArg Complex.re hZΛeq
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
    exact hre.symm
  have hgpA : gibbsPurif D = cfc (fun x : ℝ => Real.sqrt (Z⁻¹ * Real.exp (-x))) D := by
    unfold gibbsPurif
    rw [hσ, ← cfc_comp (g := Real.sqrt) (f := fun x : ℝ => Z⁻¹ * Real.exp (-x)) (a := D)
      (hg := Real.continuous_sqrt.continuousOn)
      (hf := (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).continuousOn)
      (ha := hD.isSelfAdjoint)]
    rfl
  have hgpΛ : gibbsPurif (embedOp hA D) =
      cfc (fun x : ℝ => Real.sqrt (ZΛ⁻¹ * Real.exp (-x))) (embedOp hA D) := by
    unfold gibbsPurif
    rw [hσΛ, ← cfc_comp (g := Real.sqrt) (f := fun x : ℝ => ZΛ⁻¹ * Real.exp (-x)) (a := embedOp hA D)
      (hg := Real.continuous_sqrt.continuousOn)
      (hf := (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).continuousOn)
      (ha := hD_emb_herm.isSelfAdjoint)]
    rfl
  have hmap : embedOp hA (gibbsPurif D) =
      cfc (fun x : ℝ => Real.sqrt (Z⁻¹ * Real.exp (-x))) (embedOp hA D) := by
    rw [hgpA]
    change φstar (cfc (fun x : ℝ => Real.sqrt (Z⁻¹ * Real.exp (-x))) D) = _
    exact StarAlgHom.map_cfc φstar _ D (hφ := φstar.toLinearMap.continuous_of_finiteDimensional)
  have hscale : cfc (fun x : ℝ => Real.sqrt (ZΛ⁻¹ * Real.exp (-x))) (embedOp hA D) =
      ((Real.sqrt ((2 : ℝ) ^ (q * (Λ \ A).card)))⁻¹ : ℂ) •
        cfc (fun x : ℝ => Real.sqrt (Z⁻¹ * Real.exp (-x))) (embedOp hA D) := by
    have hfun : (fun x : ℝ => Real.sqrt (ZΛ⁻¹ * Real.exp (-x))) =
        fun x : ℝ => (Real.sqrt ((2 : ℝ) ^ (q * (Λ \ A).card)))⁻¹ * Real.sqrt (Z⁻¹ * Real.exp (-x)) := by
      funext x
      rw [hZΛ_val, mul_inv, mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_inv]
    rw [hfun]
    have hcm := cfc_const_mul (R := ℝ) (r := (Real.sqrt ((2 : ℝ) ^ (q * (Λ \ A).card)))⁻¹)
      (f := fun x : ℝ => Real.sqrt (Z⁻¹ * Real.exp (-x))) (a := embedOp hA D)
      (hf := (Real.continuous_sqrt.comp
        (continuous_const.mul (Real.continuous_exp.comp continuous_neg))).continuousOn)
    rw [hcm]; ext i j; simp [Complex.real_smul, Complex.ofReal_inv]
  rw [hgpΛ, hscale, ← hmap]
  unfold bellState
  rw [embedOp_smul, embedOp_one, Matrix.mul_smul, Matrix.mul_one]

lemma partialInsertionHam_zero_eq_embedOp {d q r₀ : ℕ} {J : ℝ}
    (I : Interaction d q r₀ J) (A : Finset (Site d)) {x : Site d} (hx : x ∈ A) :
    partialInsertionHam I A x 0 =
      embedOp (Finset.erase_subset x A) (inducedHam I (A.erase x)) := by
  unfold partialInsertionHam inducedHam incidentTerms
  simp only [sub_zero, Complex.ofReal_one, one_smul]
  have hdisj : Disjoint (A.powerset.filter (fun Z => x ∉ Z)) (A.powerset.filter (fun Z => x ∈ Z)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
  have hunion : A.powerset.filter (fun Z => x ∉ Z) ∪ A.powerset.filter (fun Z => x ∈ Z) = A.powerset := by
    ext Z; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hsum_all : ∑ Z ∈ A.powerset.attach, embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1) =
      (∑ Z ∈ (A.powerset.filter (fun Z => x ∉ Z)).attach,
        embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1)) +
      (∑ Z ∈ (A.powerset.filter (fun Z => x ∈ Z)).attach,
        embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1)) := by
    let f : Finset (Site d) → Op d q A := fun Z =>
      if hZ : Z ⊆ A then embedOp hZ (I.term Z) else 0
    have h1 : ∑ Z ∈ A.powerset.attach, embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1) =
        ∑ Z ∈ A.powerset, f Z := by
      rw [← Finset.sum_attach (s := A.powerset) (f := f)]
      apply Finset.sum_congr rfl; intro Z _
      have hZ : Z.1 ⊆ A := Finset.mem_powerset.mp Z.2
      simp only [f, hZ, ↓reduceDIte]
    have h2 : ∑ Z ∈ (A.powerset.filter (fun Z => x ∉ Z)).attach,
        embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1) =
        ∑ Z ∈ A.powerset.filter (fun Z => x ∉ Z), f Z := by
      rw [← Finset.sum_attach (s := A.powerset.filter (fun Z => x ∉ Z)) (f := f)]
      apply Finset.sum_congr rfl; intro Z _
      have hZ : Z.1 ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1
      simp only [f, hZ, ↓reduceDIte]
    have h3 : ∑ Z ∈ (A.powerset.filter (fun Z => x ∈ Z)).attach,
        embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1) =
        ∑ Z ∈ A.powerset.filter (fun Z => x ∈ Z), f Z := by
      rw [← Finset.sum_attach (s := A.powerset.filter (fun Z => x ∈ Z)) (f := f)]
      apply Finset.sum_congr rfl; intro Z _
      have hZ : Z.1 ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1
      simp only [f, hZ, ↓reduceDIte]
    rw [h1, h2, h3, ← Finset.sum_union hdisj, hunion]
  rw [hsum_all, add_sub_cancel_right]
  have hpow_eq : A.powerset.filter (fun Z => x ∉ Z) = (A.erase x).powerset := by
    ext Z; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
  let emb : Op d q (A.erase x) →ₗ[ℂ] Op d q A :=
    { toFun := embedOp (Finset.erase_subset x A)
      map_add' := embedOp_add _
      map_smul' := embedOp_smul _ }
  change _ = emb (∑ Z ∈ (A.erase x).powerset.attach, embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1))
  rw [map_sum]
  let g : Finset (Site d) → Op d q A := fun Z =>
    if hZ : Z ⊆ A then embedOp hZ (I.term Z) else 0
  have hL : ∑ Z ∈ (A.powerset.filter (fun Z => x ∉ Z)).attach,
      embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1) =
      ∑ Z ∈ A.powerset.filter (fun Z => x ∉ Z), g Z := by
    rw [← Finset.sum_attach (s := A.powerset.filter (fun Z => x ∉ Z)) (f := g)]
    apply Finset.sum_congr rfl; intro Z _
    have hZ : Z.1 ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1
    simp only [g, hZ, ↓reduceDIte]
  have hR : ∑ Z ∈ (A.erase x).powerset.attach,
      emb (embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1)) =
      ∑ Z ∈ (A.erase x).powerset, g Z := by
    rw [← Finset.sum_attach (s := (A.erase x).powerset) (f := g)]
    apply Finset.sum_congr rfl; intro Z _
    have hZe : Z.1 ⊆ A.erase x := Finset.mem_powerset.mp Z.2
    have hZA : Z.1 ⊆ A := hZe.trans (Finset.erase_subset x A)
    simp only [g, hZA, ↓reduceDIte, emb, LinearMap.coe_mk, AddHom.coe_mk]
    exact (embedOp_trans hZe (Finset.erase_subset x A) (I.term Z.1)).symm
  rw [hL, hR, hpow_eq]

lemma partialInsertionHam_one {d q r₀ : ℕ} {J : ℝ}
    (I : Interaction d q r₀ J) (A : Finset (Site d)) (x : Site d) :
    partialInsertionHam I A x 1 = inducedHam I A := by
  simp [partialInsertionHam]

lemma inducedHam_empty {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J) :
    inducedHam I ∅ = 0 := by
  unfold inducedHam
  have h0 : ∑ Z ∈ (∅ : Finset (Site d)).powerset.attach,
      embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1) =
      embedOp (Finset.Subset.refl ∅) (I.term ∅) := by
    rw [Finset.sum_eq_single ⟨∅, Finset.mem_powerset.mpr (Finset.Subset.refl ∅)⟩]
    · intro Z _ hZ; exfalso; apply hZ; ext1; exact Finset.subset_empty.mp (Finset.mem_powerset.mp Z.2)
    · intro h; exact absurd (Finset.mem_attach _ _) h
  rw [h0, I.term_empty, embedOp_zero]

end LiftAndGibbsPurif

section Theorem33Main

/-- **Proof of Theorem 3.3 (First-transport doubled unitary frame)** from Lemma 3.2,
Lemma 3.1, residue coloring (`LatticeCore`), and `LR.picard_lindelof_unitary_ode`. -/
theorem thm_3_3_first_transport_unitary_from_lem_3_2 {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (LR : LiebRobinsonInputs d q r₀ J)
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
                  C * Real.exp (-c * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹))))) :
    ∃ C c θ : ℝ, 0 < C ∧ 0 < c ∧ 0 < θ ∧ θ ≤ 1 ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
        ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ∃ U Uinv : SuperOp d q Λ,
            IsFirstTransport (partialInsertionHam I Λ y s) C c θ U Uinv := by
  obtain ⟨C_g, c_g, hCg, hcg, h32⟩ := hLem32
  have hd1 : 1 ≤ d := Fam.hd
  let θ : ℝ := ((6 * d : ℕ) : ℝ)⁻¹
  have hθ0 : 0 < θ := by dsimp only [θ]; positivity
  have hθ1 : θ ≤ 1 := by
    dsimp only [θ]
    have h6d : (1 : ℝ) ≤ ((6 * d : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 6 * d by omega)
    exact inv_le_one_of_one_le₀ h6d
  obtain ⟨sep, hsep1, h31_cls⟩ := lem_3_1_ordered_sparse_products_proved.1 C_g c_g θ hCg hcg hθ0 hθ1
  let M_cls : ℕ := sep ^ d + 1
  have hM_cls : 1 ≤ M_cls := by omega
  obtain ⟨C', c', hC', hc', h31⟩ := h31_cls M_cls hM_cls
  refine ⟨C', c', θ, hC', hc', hθ0, hθ1, ?_⟩
  intro I Λ hFam y hy s hs
  -- Color `Λ.erase y` into `≤ sep ^ d` residue classes via `colorKey sep`, then append `[y]`!
  let Λ' := Λ.erase y
  let keys : List (Fin d → ℤ) := (Λ'.image (colorKey sep)).toList
  let bulkClasses : List (List (Site d)) :=
    keys.map fun k => (Λ'.filter (fun x => colorKey sep x = k)).toList
  let classes : List (List (Site d)) := bulkClasses ++ [[y]]
  have hkeys_len : keys.length ≤ sep ^ d := by
    dsimp only [keys]
    rw [Finset.length_toList]
    exact (proof_core_lattice_and_coloring.2.2.2.2.1 d sep (by omega)).2 Λ'
  have hcls_len : classes.length ≤ M_cls := by
    simp only [classes, bulkClasses, List.length_append, List.length_map, List.length_singleton, M_cls]
    omega
  have hcls_ok : ∀ cls ∈ classes, cls.Nodup ∧ (∀ x ∈ cls, x ∈ Λ) ∧
      (∀ x ∈ cls, ∀ z ∈ cls, x ≠ z → sep ≤ l1Dist x z) := by
    intro cls hcls
    simp only [classes, List.mem_append, List.mem_singleton] at hcls
    rcases hcls with hbulk | rfl
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hbulk
      refine ⟨Finset.nodup_toList _, fun x hx => ?_, fun x hx z hz hne => ?_⟩
      · exact Finset.erase_subset y Λ (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).1
      · exact (proof_core_lattice_and_coloring.2.2.2.2.1 d sep (by omega)).1 x z hne
          ((Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2.trans
            (Finset.mem_filter.mp (Finset.mem_toList.mp hz)).2.symm)
    · refine ⟨List.nodup_singleton y, fun x hx => ?_, fun x hx z hz hne => ?_⟩
      · rw [List.mem_singleton.mp hx]; exact hy
      · rw [List.mem_singleton.mp hx, List.mem_singleton.mp hz] at hne; exact absurd rfl hne
  let bulkCenters : List (Site d) := bulkClasses.flatten
  have hbulk_nodup : bulkCenters.Nodup := by
    -- Disjoint color classes of `Λ'`, each `Nodup`!
    have hkeys_nd : keys.Nodup := Finset.nodup_toList _
    have hpair : ∀ k₁ k₂ : Fin d → ℤ, k₁ ≠ k₂ →
        List.Disjoint (Λ'.filter (fun x => colorKey sep x = k₁)).toList
          (Λ'.filter (fun x => colorKey sep x = k₂)).toList := fun k₁ k₂ hne x hx1 hx2 => by
      have e1 := (Finset.mem_filter.mp (Finset.mem_toList.mp hx1)).2
      have e2 := (Finset.mem_filter.mp (Finset.mem_toList.mp hx2)).2
      exact hne (e1.symm.trans e2)
    have hgen : ∀ ks : List (Fin d → ℤ), ks.Nodup →
        (ks.map fun k => (Λ'.filter (fun x => colorKey sep x = k)).toList).flatten.Nodup := by
      intro ks; induction ks with
      | nil => intro _; simp
      | cons k rest ih =>
        intro hnd
        obtain ⟨hk_not, hrest_nd⟩ := List.nodup_cons.mp hnd
        rw [List.map_cons, List.flatten_cons, List.nodup_append]
        refine ⟨Finset.nodup_toList _, ih hrest_nd, fun x hx1 z hz2 heq => ?_⟩
        subst heq
        obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hz2
        obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hl
        have hne : k ≠ k' := fun heq => hk_not (heq ▸ hk')
        exact hpair k k' hne hx1 hxl
    exact hgen keys hkeys_nd
  have hbulk_mem_iff : ∀ x : Site d, x ∈ bulkCenters ↔ x ∈ Λ' := fun x => by
    simp only [bulkCenters, bulkClasses, List.mem_flatten, List.mem_map]
    constructor
    · rintro ⟨_, ⟨k, _, rfl⟩, hx⟩
      exact (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).1
    · intro hx
      refine ⟨(Λ'.filter (fun z => colorKey sep z = colorKey sep x)).toList,
        ⟨colorKey sep x, Finset.mem_toList.mpr (Finset.mem_image_of_mem _ hx), rfl⟩,
        Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hx, rfl⟩)⟩
  have hy_not_bulk : y ∉ bulkCenters := fun h => (Finset.mem_erase.mp ((hbulk_mem_iff y).mp h)).1 rfl
  let centers : List (Site d) := classes.flatten
  have hcenters_eq : centers = bulkCenters ++ [y] := by
    simp [centers, classes, bulkCenters, List.flatten_append]
  have hcenters_nodup : centers.Nodup := by
    rw [hcenters_eq, List.nodup_append]
    exact ⟨hbulk_nodup, List.nodup_singleton y, fun x hx1 z hz2 heq => by
      subst heq; rw [List.mem_singleton.mp hz2] at hx1; exact hy_not_bulk hx1⟩
  -- For each site `x` in `bulkCenters`, let `prefixSet x` be the prefix of `bulkCenters` up to and including `x`!
  -- Build step unitaries `(V_step x, Vinv_step x)` by inducting along `bulkCenters`!
  have hstep_full : ∀ (A : Finset (Site d)) (hA : A ⊆ Λ) (x : Site d) (hx : x ∈ Λ) (hxA : x ∉ A),
      ∃ V Vinv : SuperOp d q Λ,
        IsDoubledUnitary V ∧ IsDoubledUnitary Vinv ∧
        V.comp Vinv = LinearMap.id ∧ Vinv.comp V = LinearMap.id ∧
        PreservesHermitian V ∧ PreservesHermitian Vinv ∧
        V (gibbsPurif (embedOp hA (inducedHam I A))) =
          gibbsPurif (embedOp (Finset.insert_subset hx hA) (inducedHam I (insert x A))) ∧
        ∀ r : ℕ, ∃ Vr : SuperOp d q Λ,
          IsDoubledUnitary Vr ∧
          SuperOpSupportedIn (ball Λ x r) (Finset.filter_subset _ _) Vr ∧
          superOpHSNorm (V - Vr) ≤ C_g * Real.exp (-c_g * (r : ℝ) ^ θ) := by
    intro A hA x hx hxA
    let A' := insert x A
    have hA' : A' ⊆ Λ := Finset.insert_subset hx hA
    have hxA' : x ∈ A' := Finset.mem_insert_self x A
    have hFamA' : Fam.mem I A' := Fam.closed_subregion I Λ A' hFam hA' ⟨x, hxA'⟩
    obtain ⟨GA, hGA_cont, hGA_deriv, hGA_herm, hGA_skew, hGA_loc⟩ := h32 I A' hFamA' x hxA'
    let Ω_Λ : ℝ → Op d q Λ := fun t => gibbsPurif (embedOp hA' (partialInsertionHam I A' x t))
    let G_Λ : ℝ → SuperOp d q Λ := fun t => liftSuperOp hA' (GA t)
    have hΩ_factor : ∀ t : ℝ, Ω_Λ t =
        embedOp hA' (gibbsPurif (partialInsertionHam I A' x t)) *
          embedOp Finset.sdiff_subset (bellState (Λ \ A')) := fun t =>
      gibbsPurif_embedOp hA' (partialInsertionHam I A' x t) (partialInsertionHam_isHermitian I A' x t)
    have hΩ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Ω_Λ (G_Λ t (Ω_Λ t)) t := by
      intro t ht
      let hlin : Op d q A' →L[ℂ] Op d q Λ :=
        ({ toFun := fun X => embedOp hA' X * embedOp Finset.sdiff_subset (bellState (Λ \ A'))
           map_add' := fun X Y => by rw [embedOp_add, Matrix.add_mul]
           map_smul' := fun c X => by rw [embedOp_smul, Matrix.smul_mul]; rfl } :
          Op d q A' →ₗ[ℂ] Op d q Λ).toContinuousLinearMap
      have hcomp := (hlin.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hGA_deriv t ht)
      have heq_fun : ((hlin.restrictScalars ℝ) ∘ fun u => gibbsPurif (partialInsertionHam I A' x u)) = Ω_Λ := by
        funext u; exact (hΩ_factor u).symm
      rw [heq_fun] at hcomp
      have hval : (hlin.restrictScalars ℝ) (GA t (gibbsPurif (partialInsertionHam I A' x t))) = G_Λ t (Ω_Λ t) := by
        rw [hΩ_factor t]; exact (liftSuperOp_action hA' (GA t) _ _).symm
      rwa [hval] at hcomp
    have hG_loc : ∀ r : ℕ, ∃ Gr : ℝ → SuperOp d q Λ,
        (∀ X : Op d q Λ, ContinuousOn (fun t => Gr t X) (Set.Icc (0 : ℝ) 1)) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ X Y, hsInner (Gr t X) Y = -hsInner X (Gr t Y)) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          SuperOpSupportedIn (ball Λ x r) (Finset.filter_subset _ _) (Gr t) ∧
          superOpHSNorm (G_Λ t - Gr t) ≤ C_g * Real.exp (-c_g * (r : ℝ) ^ θ)) := by
      intro r
      obtain ⟨GAr, hGAr_cont, hGAr_skew, hGAr_bd⟩ := hGA_loc r
      refine ⟨fun t => liftSuperOp hA' (GAr t),
        fun X => liftSuperOp_continuousOn hA' GAr _ hGAr_cont X,
        fun t ht => liftSuperOp_skew hA' (hGAr_skew t ht),
        fun t ht => ?_⟩
      have hball_sub : ball A' x r ⊆ ball Λ x r := fun z hz =>
        Finset.mem_filter.mpr ⟨hA' (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2⟩
      constructor
      · exact superOpSupportedIn_mono ((Finset.filter_subset _ _).trans hA') (Finset.filter_subset _ _)
          hball_sub (liftSuperOp_supportedIn_sub (Finset.filter_subset _ _) hA' (hGAr_bd t ht).1)
      · dsimp only [G_Λ]
        rw [← liftSuperOp_sub]
        exact le_trans (superOpHSNorm_liftSuperOp_le hA' _) (hGAr_bd t ht).2
    obtain ⟨V, Vinv, hVu, hVinv_u, hLR, hRL, hVH, hVinvH, hV01, hVloc⟩ :=
      LR.picard_lindelof_unitary_ode Λ x Ω_Λ G_Λ C_g c_g θ hCg hcg hθ0 hθ1
        (fun X => liftSuperOp_continuousOn hA' GA _ hGA_cont X)
        hΩ_deriv (fun t ht => liftSuperOp_preservesHermitian hA' (hGA_herm t ht))
        (fun t ht => liftSuperOp_skew hA' (hGA_skew t ht)) hG_loc
    have hΩ0 : Ω_Λ 0 = gibbsPurif (embedOp hA (inducedHam I A)) := by
      dsimp only [Ω_Λ]
      rw [partialInsertionHam_zero_eq_embedOp I A' hxA']
      have her : A'.erase x = A := Finset.erase_insert hxA
      have hgen : ∀ (B : Finset (Site d)) (hB : B ⊆ A') (heq : B = A),
          embedOp hA' (embedOp hB (inducedHam I B)) = embedOp hA (inducedHam I A) := by
        rintro B hB rfl; exact (embedOp_trans hB hA' (inducedHam I B)).symm
      rw [hgen (A'.erase x) (Finset.erase_subset x A') her]
    have hΩ1 : Ω_Λ 1 = gibbsPurif (embedOp hA' (inducedHam I A')) := by
      dsimp only [Ω_Λ]; rw [partialInsertionHam_one]
    rw [hΩ0, hΩ1] at hV01
    exact ⟨V, Vinv, hVu, hVinv_u, hLR, hRL, hVH, hVinvH, hV01,
      fun r => let ⟨Vr, _, h1, _, _, _, h2, _, h3, _⟩ := hVloc r; ⟨Vr, h1, h2, h3⟩⟩
  -- Build the final partial step `(V_y, Vinv_y)` for site `y` at parameter `s ∈ [0, 1]`!
  have hstep_y : ∃ Vy VyInv : SuperOp d q Λ,
      IsDoubledUnitary Vy ∧ IsDoubledUnitary VyInv ∧
      Vy.comp VyInv = LinearMap.id ∧ VyInv.comp Vy = LinearMap.id ∧
      PreservesHermitian Vy ∧ PreservesHermitian VyInv ∧
      Vy (gibbsPurif (embedOp (Finset.erase_subset y Λ) (inducedHam I Λ'))) =
        gibbsPurif (partialInsertionHam I Λ y s) ∧
      ∀ r : ℕ, ∃ Vr : SuperOp d q Λ,
        IsDoubledUnitary Vr ∧
        SuperOpSupportedIn (ball Λ y r) (Finset.filter_subset _ _) Vr ∧
        superOpHSNorm (Vy - Vr) ≤ C_g * Real.exp (-c_g * (r : ℝ) ^ θ) := by
    obtain ⟨Gy, hGy_cont, hGy_deriv, hGy_herm, hGy_skew, hGy_loc⟩ := h32 I Λ hFam y hy
    let Ω_y : ℝ → Op d q Λ := fun t => gibbsPurif (partialInsertionHam I Λ y (s * t))
    let G_y : ℝ → SuperOp d q Λ := fun t => (s : ℂ) • Gy (s * t)
    have hs0 : 0 ≤ s := hs.1
    have hs1 : s ≤ 1 := hs.2
    have hmaps : Set.MapsTo (fun t : ℝ => s * t) (Set.Icc 0 1) (Set.Icc 0 1) := fun t ht =>
      ⟨mul_nonneg hs0 ht.1, mul_le_one₀ hs1 ht.1 ht.2⟩
    have hΩy_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Ω_y (G_y t (Ω_y t)) t := by
      intro t ht
      have hd1 := hGy_deriv (s * t) (hmaps ht)
      have hd2 : HasDerivAt (fun u : ℝ => s * u) s t := by
        simpa using (hasDerivAt_id t).const_mul s
      have hcomp := HasDerivAt.scomp t hd1 hd2
      have hsm : s • Gy (s * t) (gibbsPurif (partialInsertionHam I Λ y (s * t))) = G_y t (Ω_y t) := by
        dsimp only [G_y, Ω_y]; simp [Complex.real_smul]
      rwa [hsm] at hcomp
    have hGy_loc' : ∀ r : ℕ, ∃ Gr : ℝ → SuperOp d q Λ,
        (∀ X : Op d q Λ, ContinuousOn (fun t => Gr t X) (Set.Icc (0 : ℝ) 1)) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ X Y, hsInner (Gr t X) Y = -hsInner X (Gr t Y)) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          SuperOpSupportedIn (ball Λ y r) (Finset.filter_subset _ _) (Gr t) ∧
          superOpHSNorm (G_y t - Gr t) ≤ C_g * Real.exp (-c_g * (r : ℝ) ^ θ)) := by
      intro r
      obtain ⟨Gyr, hGyr_cont, hGyr_skew, hGyr_bd⟩ := hGy_loc r
      refine ⟨fun t => (s : ℂ) • Gyr (s * t), fun X => ?_, fun t ht X Y => ?_, fun t ht => ?_⟩
      · exact continuousOn_const.smul
          ((hGyr_cont X).comp (continuousOn_const.mul continuousOn_id) hmaps)
      · have hsk := hGyr_skew (s * t) (hmaps ht) X Y
        simp only [LinearMap.smul_apply, hsInner, Matrix.conjTranspose_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.trace_smul, Complex.star_def, Complex.conj_ofReal]
        rw [show (Xᴴ * Gyr (s * t) Y).trace = hsInner X (Gyr (s * t) Y) from rfl,
          show ((Gyr (s * t) X)ᴴ * Y).trace = hsInner (Gyr (s * t) X) Y from rfl, hsk]
        simp
      · constructor
        · exact superOpSupportedIn_smul (s : ℂ) (hGyr_bd (s * t) (hmaps ht)).1
        · dsimp only [G_y]
          have hsm : (s : ℂ) • Gy (s * t) - (s : ℂ) • Gyr (s * t) = (s : ℂ) • (Gy (s * t) - Gyr (s * t)) :=
            (smul_sub (s : ℂ) _ _).symm
          rw [hsm]
          have hnorm_sm : superOpHSNorm ((s : ℂ) • (Gy (s * t) - Gyr (s * t))) ≤
              s * superOpHSNorm (Gy (s * t) - Gyr (s * t)) :=
            superOpHSNorm_le_of_bound _ (mul_nonneg hs0 (superOpHSNorm_nonneg _)) fun Y => by
              rw [LinearMap.smul_apply, hsNorm_smul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg hs0, mul_assoc]
              exact mul_le_mul_of_nonneg_left (hsNorm_apply_le _ Y) hs0
          exact le_trans hnorm_sm (le_trans (mul_le_of_le_one_left (superOpHSNorm_nonneg _) hs1)
            (hGyr_bd (s * t) (hmaps ht)).2)
    obtain ⟨Vy, VyInv, hVu, hVinv_u, hLR, hRL, hVH, hVinvH, hV01, hVloc⟩ :=
      LR.picard_lindelof_unitary_ode Λ y Ω_y G_y C_g c_g θ hCg hcg hθ0 hθ1
        (fun X => continuousOn_const.smul
          ((hGy_cont X).comp (continuousOn_const.mul continuousOn_id) hmaps))
        hΩy_deriv
        (fun t ht X => by
          dsimp only [G_y]; simp only [LinearMap.smul_apply, Matrix.conjTranspose_smul,
            Complex.star_def, Complex.conj_ofReal, hGy_herm (s * t) (hmaps ht) X])
        (fun t ht X Y => by
          have hsk := hGy_skew (s * t) (hmaps ht) X Y
          simp only [G_y, LinearMap.smul_apply, hsInner, Matrix.conjTranspose_smul, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.trace_smul, Complex.star_def, Complex.conj_ofReal]
          rw [show (Xᴴ * Gy (s * t) Y).trace = hsInner X (Gy (s * t) Y) from rfl,
            show ((Gy (s * t) X)ᴴ * Y).trace = hsInner (Gy (s * t) X) Y from rfl, hsk]; simp)
        hGy_loc'
    have hΩ0 : Ω_y 0 = gibbsPurif (embedOp (Finset.erase_subset y Λ) (inducedHam I Λ')) := by
      dsimp only [Ω_y, Λ']; rw [mul_zero, partialInsertionHam_zero_eq_embedOp I Λ hy]
    have hΩ1 : Ω_y 1 = gibbsPurif (partialInsertionHam I Λ y s) := by
      dsimp only [Ω_y]; rw [mul_one]
    rw [hΩ0, hΩ1] at hV01
    exact ⟨Vy, VyInv, hVu, hVinv_u, hLR, hRL, hVH, hVinvH, hV01,
      fun r => let ⟨Vr, _, h1, _, _, _, h2, _, h3, _⟩ := hVloc r; ⟨Vr, h1, h2, h3⟩⟩
  -- Now construct the family `V, Vinv : Site d → SuperOp d q Λ` along `bulkCenters` by list induction!
  have hbulk_family : ∀ (L : List (Site d)) (_hnd : L.Nodup) (hmem : ∀ x ∈ L, x ∈ Λ'),
      ∃ V Vinv : Site d → SuperOp d q Λ,
        (∀ x ∈ L, IsDoubledUnitary (V x) ∧ IsDoubledUnitary (Vinv x) ∧
          (V x).comp (Vinv x) = LinearMap.id ∧ (Vinv x).comp (V x) = LinearMap.id ∧
          PreservesHermitian (V x) ∧ PreservesHermitian (Vinv x)) ∧
        (∀ x ∈ L, ∀ r : ℕ, ∃ Vr : SuperOp d q Λ,
          IsDoubledUnitary Vr ∧
          SuperOpSupportedIn (ball Λ x r) (Finset.filter_subset _ _) Vr ∧
          superOpHSNorm (V x - Vr) ≤ C_g * Real.exp (-c_g * (r : ℝ) ^ θ)) ∧
        (L.foldl (fun acc x => (V x).comp acc) LinearMap.id) (bellState Λ) =
          gibbsPurif (embedOp (fun z hz => Finset.erase_subset y Λ (hmem z (List.mem_toFinset.mp hz)))
            (inducedHam I L.toFinset)) := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
      intro _ _
      refine ⟨fun _ => LinearMap.id, fun _ => LinearMap.id,
        fun _ h => absurd h (by simp), fun _ h => absurd h (by simp), ?_⟩
      simp only [List.foldl_nil, LinearMap.id_apply, List.toFinset_nil, inducedHam_empty]
      change bellState Λ = gibbsPurif (embedOp (Finset.empty_subset Λ) (0 : Op d q ∅))
      rw [embedOp_zero, gibbsPurif_zero_eq_bellState]
    | append_singleton rest x ih =>
      intro hnd hmem
      have hnd_r : rest.Nodup := (List.nodup_append.mp hnd).1
      have hx_not : x ∉ rest := fun h => (List.nodup_append.mp hnd).2.2 x h x (List.mem_singleton_self x) rfl
      have hmem_r : ∀ z ∈ rest, z ∈ Λ' := fun z hz => hmem z (List.mem_append_left _ hz)
      have hx_Λ' : x ∈ Λ' := hmem x (List.mem_append_right _ (List.mem_singleton_self x))
      have hx_Λ : x ∈ Λ := Finset.erase_subset y Λ hx_Λ'
      obtain ⟨Vr, Vrinv, hVr_u, hVr_loc, hVr_bell⟩ := ih hnd_r hmem_r
      have hA_sub : rest.toFinset ⊆ Λ := fun z hz => Finset.erase_subset y Λ (hmem_r z (List.mem_toFinset.mp hz))
      have hx_not_fin : x ∉ rest.toFinset := by simpa [List.mem_toFinset] using hx_not
      obtain ⟨Vx, Vxinv, hVx_u, hVxinv_u, hVx_R, hVx_L, hVx_H, hVxinv_H, hVx_map, hVx_loc⟩ :=
        hstep_full rest.toFinset hA_sub x hx_Λ hx_not_fin
      let V : Site d → SuperOp d q Λ := fun z => if z = x then Vx else Vr z
      let Vinv : Site d → SuperOp d q Λ := fun z => if z = x then Vxinv else Vrinv z
      have hfold_rest : rest.foldl (fun acc z => (V z).comp acc) LinearMap.id =
          rest.foldl (fun acc z => (Vr z).comp acc) LinearMap.id := by
        have hgen : ∀ (K : List (Site d)) (init : SuperOp d q Λ), (∀ z ∈ K, z ≠ x) →
            K.foldl (fun acc z => (V z).comp acc) init = K.foldl (fun acc z => (Vr z).comp acc) init := by
          intro K; induction K with
          | nil => intro _ _; rfl
          | cons a as iha =>
            intro init hne
            have ha : a ≠ x := hne a (List.mem_cons_self ..)
            simp only [List.foldl_cons, V, if_neg ha]
            exact iha _ fun z hz => hne z (List.mem_cons_of_mem a hz)
        exact hgen rest LinearMap.id fun z hz heq => hx_not (heq ▸ hz)
      refine ⟨V, Vinv, ?_, ?_, ?_⟩
      · intro z hz
        rcases List.mem_append.mp hz with hzr | hzx
        · have hne : z ≠ x := fun heq => hx_not (heq ▸ hzr)
          simpa only [V, Vinv, if_neg hne] using hVr_u z hzr
        · rw [List.mem_singleton.mp hzx]
          simpa only [V, Vinv, ↓reduceIte] using ⟨hVx_u, hVxinv_u, hVx_R, hVx_L, hVx_H, hVxinv_H⟩
      · intro z hz
        rcases List.mem_append.mp hz with hzr | hzx
        · have hne : z ≠ x := fun heq => hx_not (heq ▸ hzr)
          simpa only [V, if_neg hne] using hVr_loc z hzr
        · rw [List.mem_singleton.mp hzx]
          simpa only [V, ↓reduceIte] using hVx_loc
      · rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hfold_rest]
        simp only [V, ↓reduceIte, LinearMap.comp_apply, hVr_bell, hVx_map]
        have hfin_eq : (rest ++ [x]).toFinset = insert x rest.toFinset := by
          ext z; simp [List.mem_toFinset, Finset.mem_insert, or_comm]
        have hgen : ∀ (B : Finset (Site d)) (hB : B ⊆ Λ) (heq : B = insert x rest.toFinset),
            gibbsPurif (embedOp (Finset.insert_subset hx_Λ hA_sub) (inducedHam I (insert x rest.toFinset))) =
              gibbsPurif (embedOp hB (inducedHam I B)) := by
          rintro B hB rfl; rfl
        exact hgen (rest ++ [x]).toFinset _ hfin_eq
  obtain ⟨Vb, Vbinv, hVb_u, hVb_loc, hVb_bell⟩ :=
    hbulk_family bulkCenters hbulk_nodup (fun x hx => (hbulk_mem_iff x).mp hx)
  obtain ⟨Vy, Vyinv, hVy_u, hVyinv_u, hVy_R, hVy_L, hVy_H, hVyinv_H, hVy_map, hVy_loc⟩ := hstep_y
  let V : Site d → SuperOp d q Λ := fun z => if z = y then Vy else Vb z
  let Vinv : Site d → SuperOp d q Λ := fun z => if z = y then Vyinv else Vbinv z
  have hV_props : ∀ x ∈ centers, IsDoubledUnitary (V x) ∧ IsDoubledUnitary (Vinv x) ∧
      (V x).comp (Vinv x) = LinearMap.id ∧ (Vinv x).comp (V x) = LinearMap.id ∧
      PreservesHermitian (V x) ∧ PreservesHermitian (Vinv x) := by
    intro x hx
    rw [hcenters_eq, List.mem_append, List.mem_singleton] at hx
    rcases hx with hxb | rfl
    · have hne : x ≠ y := fun heq => hy_not_bulk (heq ▸ hxb)
      simpa only [V, Vinv, if_neg hne] using hVb_u x hxb
    · simpa only [V, Vinv, ↓reduceIte] using ⟨hVy_u, hVyinv_u, hVy_R, hVy_L, hVy_H, hVyinv_H⟩
  have hV_loc : ∀ x ∈ centers, ∀ r : ℕ, ∃ Vr : SuperOp d q Λ,
      IsDoubledUnitary Vr ∧
      SuperOpSupportedIn (ball Λ x r) (Finset.filter_subset _ _) Vr ∧
      superOpHSNorm (V x - Vr) ≤ C_g * Real.exp (-c_g * (r : ℝ) ^ θ) := by
    intro x hx
    rw [hcenters_eq, List.mem_append, List.mem_singleton] at hx
    rcases hx with hxb | rfl
    · have hne : x ≠ y := fun heq => hy_not_bulk (heq ▸ hxb)
      simpa only [V, if_neg hne] using hVb_loc x hxb
    · simpa only [V, ↓reduceIte] using hVy_loc
  let U : SuperOp d q Λ := centers.foldl (fun acc x => (V x).comp acc) LinearMap.id
  let Uinv : SuperOp d q Λ := centers.reverse.foldl (fun acc x => (Vinv x).comp acc) LinearMap.id
  -- Verify `U, Uinv` algebraic properties by list induction!
  have halg : ∀ (L : List (Site d)), (∀ x ∈ L, x ∈ centers) →
      let UL := L.foldl (fun acc x => (V x).comp acc) LinearMap.id
      let ULinv := L.reverse.foldl (fun acc x => (Vinv x).comp acc) LinearMap.id
      IsDoubledUnitary UL ∧ IsDoubledUnitary ULinv ∧
      UL.comp ULinv = LinearMap.id ∧ ULinv.comp UL = LinearMap.id ∧
      PreservesHermitian UL ∧ PreservesHermitian ULinv := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
      intro _
      exact ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
    | append_singleton rest x ih =>
      intro hL
      have hrest := ih fun z hz => hL z (List.mem_append_left _ hz)
      have hx := hV_props x (hL x (List.mem_append_right _ (List.mem_singleton_self x)))
      dsimp only at hrest ⊢
      have hU_eq : (rest ++ [x]).foldl (fun acc z => (V z).comp acc) LinearMap.id =
          (V x).comp (rest.foldl (fun acc z => (V z).comp acc) LinearMap.id) := by
        simp [List.foldl_append]
      have hUinv_eq : (rest ++ [x]).reverse.foldl (fun acc z => (Vinv z).comp acc) LinearMap.id =
          (rest.reverse.foldl (fun acc z => (Vinv z).comp acc) LinearMap.id).comp (Vinv x) := by
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.foldl_cons]
        have hgen : ∀ (K : List (Site d)) (A B : SuperOp d q Λ),
            K.foldl (fun acc z => (Vinv z).comp acc) (A.comp B) =
            (K.foldl (fun acc z => (Vinv z).comp acc) A).comp B := by
          intro K; induction K with
          | nil => intro A B; rfl
          | cons a as iha => intro A B; simp only [List.foldl_cons, ← LinearMap.comp_assoc]; exact iha _ _
        simpa using hgen rest.reverse LinearMap.id (Vinv x)
      rw [hU_eq, hUinv_eq]
      let Urest : SuperOp d q Λ := rest.foldl (fun acc z => (V z).comp acc) LinearMap.id
      let UrestInv : SuperOp d q Λ := rest.reverse.foldl (fun acc z => (Vinv z).comp acc) LinearMap.id
      change IsDoubledUnitary ((V x).comp Urest) ∧ IsDoubledUnitary (UrestInv.comp (Vinv x)) ∧
        ((V x).comp Urest).comp (UrestInv.comp (Vinv x)) = LinearMap.id ∧
        (UrestInv.comp (Vinv x)).comp ((V x).comp Urest) = LinearMap.id ∧
        PreservesHermitian ((V x).comp Urest) ∧ PreservesHermitian (UrestInv.comp (Vinv x))
      refine ⟨fun X Y => by simp only [LinearMap.comp_apply]; rw [hx.1, hrest.1],
        fun X Y => by simp only [LinearMap.comp_apply]; rw [hrest.2.1, hx.2.1],
        ?_, ?_,
        fun X => by simp only [LinearMap.comp_apply]; rw [hrest.2.2.2.2.1, hx.2.2.2.2.1],
        fun X => by simp only [LinearMap.comp_apply]; rw [hx.2.2.2.2.2, hrest.2.2.2.2.2]⟩
      · calc ((V x).comp Urest).comp (UrestInv.comp (Vinv x))
            = (V x).comp ((Urest.comp UrestInv).comp (Vinv x)) := by ext M i j; rfl
          _ = (V x).comp (LinearMap.id.comp (Vinv x)) := by rw [hrest.2.2.1]
          _ = (V x).comp (Vinv x) := by rw [LinearMap.id_comp]
          _ = LinearMap.id := hx.2.2.1
      · calc (UrestInv.comp (Vinv x)).comp ((V x).comp Urest)
            = UrestInv.comp (((Vinv x).comp (V x)).comp Urest) := by ext M i j; rfl
          _ = UrestInv.comp (LinearMap.id.comp Urest) := by rw [hx.2.2.2.1]
          _ = UrestInv.comp Urest := by rw [LinearMap.id_comp]
          _ = LinearMap.id := hrest.2.2.2.1
  have hU_alg := halg centers fun _ h => h
  -- Verify `U (bellState Λ) = gibbsPurif (partialInsertionHam I Λ y s)`!
  have hU_bell : U (bellState Λ) = gibbsPurif (partialInsertionHam I Λ y s) := by
    dsimp only [U]
    rw [hcenters_eq, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hfold_b : bulkCenters.foldl (fun acc z => (V z).comp acc) LinearMap.id =
        bulkCenters.foldl (fun acc z => (Vb z).comp acc) LinearMap.id := by
      have hgen : ∀ (K : List (Site d)) (init : SuperOp d q Λ), (∀ z ∈ K, z ≠ y) →
          K.foldl (fun acc z => (V z).comp acc) init = K.foldl (fun acc z => (Vb z).comp acc) init := by
        intro K; induction K with
        | nil => intro _ _; rfl
        | cons a as iha =>
          intro init hne
          have ha : a ≠ y := hne a (List.mem_cons_self ..)
          simp only [List.foldl_cons, V, if_neg ha]
          exact iha _ fun z hz => hne z (List.mem_cons_of_mem a hz)
      exact hgen bulkCenters LinearMap.id fun z hz heq => hy_not_bulk (heq ▸ hz)
    rw [hfold_b]
    simp only [V, ↓reduceIte, LinearMap.comp_apply, hVb_bell]
    have hfin_Λ' : bulkCenters.toFinset = Λ' := by
      ext z; simp [List.mem_toFinset, hbulk_mem_iff]
    have hgen : ∀ (B : Finset (Site d)) (hB : B ⊆ Λ) (heq : B = Λ'),
        gibbsPurif (embedOp hB (inducedHam I B)) =
          gibbsPurif (embedOp (Finset.erase_subset y Λ) (inducedHam I Λ')) := by
      rintro B hB rfl; rfl
    rw [hgen bulkCenters.toFinset _ hfin_Λ', hVy_map]
  -- Assemble `IsFirstTransport` using `Lemma 3.1`!
  refine ⟨U, Uinv, hU_alg.1, hU_alg.2.1, hU_alg.2.2.1, hU_alg.2.2.2.1,
    hU_alg.2.2.2.2.1, hU_alg.2.2.2.2.2, hU_bell, ?_⟩
  intro S hS Φ hΦ r
  have hloc := (h31 Λ S hS classes hcls_len hcls_ok).1 V Vinv
    (fun x hx => let h := hV_props x hx; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
    hV_loc Φ hΦ r
  exact ⟨hloc.2, hloc.1⟩

end Theorem33Main

end QuantumThermalization
