-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Defs.GaussianCKG
import QuantumThermalization.Proofs.SpinAlgebraProps
import QuantumThermalization.Proofs.GibbsBounds
import QuantumThermalization.Proofs.MatrixTraceProps
import QuantumThermalization.Proofs.PauliTwirl
import QuantumThermalization.Proofs.SitewiseWiring
import QuantumThermalization.Proofs.SuperOpNorms

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Doubled-Lattice Pauli Twirl, Site Commutator Seminorm, and Disjoint SuperOp Commutation

Builds the doubled-space counterpart of `Proofs/PauliTwirl.lean` for Lemma 3.1:
1. `lrPauli hx u v`: left-right on-site Pauli doubled unitary `X ↦ P_{x,u} X P_{x,v}`;
2. `siteSuperTwirl hx Φ`: single-site doubled Pauli average `(4^q)⁻² ∑ u v, P_{u,v} ∘ Φ ∘ P_{u,v}`;
3. `siteCommSeminorm hx Φ`: `(4^q)⁻² ∑ u v, ‖Φ ∘ P_{u,v} - P_{u,v} ∘ Φ‖_{2→2}`;
4. `seqSuperTwirl` and `superOpSupportedIn_seqSuperTwirl`: sequential twirl onto any `S ⊆ Λ`,
   with error `≤ ∑_{z ∈ Λ \ S} siteCommSeminorm hz Φ`;
5. `superOp_comm_of_disjoint`: superoperators supported on disjoint subsets of `Λ` commute;
6. `isDoubledUnitary_inv_approx`: if `V, Vinv` are mutually inverse doubled unitaries and `Vr` is
   a doubled unitary supported on `B`, then `Vr` has a doubled-unitary inverse `VrInv` supported
   on `B` with `‖Vinv - VrInv‖_{2→2} ≤ ‖V - Vr‖_{2→2}`.
-/

@[expose] public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

section BasisAndDisjointComm

/-- Single matrix unit `E_{a, b}` in `Matrix n n ℂ`. -/
private def matUnit {n : Type*} [DecidableEq n] (a b : n) : Matrix n n ℂ :=
  Matrix.of fun i j => if i = a ∧ j = b then 1 else 0

private lemma matrix_eq_sum_matUnit {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    M = ∑ a : n, ∑ b : n, M a b • matUnit a b := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matUnit, Matrix.of_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro a _ ha
    apply Finset.sum_eq_zero; intro b _; simp [Ne.symm ha]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma superOpSupportedIn_congr {d q : ℕ} {X Y Λ : Finset (Site d)}
    (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (heq : X = Y) {Φ : SuperOp d q Λ}
    (hΦ : SuperOpSupportedIn X hX Φ) : SuperOpSupportedIn Y hY Φ := by
  subst heq; exact hΦ

/-- Every matrix unit on `Λ` factors as `embedOp hX E_X * embedOp sdiff E_{Λ\X}`. -/
private lemma matUnit_factor {d q : ℕ} {X Λ : Finset (Site d)} (hX : X ⊆ Λ)
    (a b : Config d q Λ) :
    matUnit a b =
      embedOp hX (matUnit (fun x : X => a ⟨x.1, hX x.2⟩) (fun x : X => b ⟨x.1, hX x.2⟩)) *
      embedOp Finset.sdiff_subset
        (matUnit (fun y : ↥(Λ \ X) => a ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)
          (fun y : ↥(Λ \ X) => b ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)) := by
  ext i j
  simp only [matUnit, embedOp, Matrix.of_apply, Matrix.mul_apply]
  let c₀ : Config d q Λ := fun k => if k.1 ∈ X then b k else a k
  have hsum : ∑ c : Config d q Λ,
      (if ∀ k : Λ, k.1 ∉ X → i k = c k then
        (if (fun x : X => i ⟨x.1, hX x.2⟩) = (fun x : X => a ⟨x.1, hX x.2⟩) ∧
            (fun x : X => c ⟨x.1, hX x.2⟩) = (fun x : X => b ⟨x.1, hX x.2⟩) then (1 : ℂ) else 0)
      else 0) *
      (if ∀ k : Λ, k.1 ∉ Λ \ X → c k = j k then
        (if (fun y : ↥(Λ \ X) => c ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) =
              (fun y : ↥(Λ \ X) => a ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) ∧
            (fun y : ↥(Λ \ X) => j ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) =
              (fun y : ↥(Λ \ X) => b ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) then (1 : ℂ) else 0)
      else 0) =
      if i = a ∧ j = b then 1 else 0 := by
    by_cases hij : i = a ∧ j = b
    · rcases hij with ⟨rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl⟩, Finset.sum_eq_single c₀]
      · have h1 : ∀ k : Λ, k.1 ∉ X → i k = c₀ k := fun k hk => by simp [c₀, hk]
        have h2 : (fun x : X => c₀ ⟨x.1, hX x.2⟩) = (fun x : X => j ⟨x.1, hX x.2⟩) := by
          funext x; simp [c₀, x.2]
        have h3 : ∀ k : Λ, k.1 ∉ Λ \ X → c₀ k = j k := fun k hk => by
          have hkX : k.1 ∈ X := by
            by_contra hnot; exact hk (Finset.mem_sdiff.mpr ⟨k.2, hnot⟩)
          simp [c₀, hkX]
        have h4 : (fun y : ↥(Λ \ X) => c₀ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) =
            (fun y : ↥(Λ \ X) => i ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) := by
          funext y; simp [c₀, (Finset.mem_sdiff.mp y.2).2]
        rw [if_pos h1, if_pos ⟨rfl, h2⟩, if_pos h3, if_pos ⟨h4, rfl⟩, mul_one]
      · intro c _ hc
        by_cases h1 : ∀ k : Λ, k.1 ∉ X → i k = c k
        · by_cases h2 : (fun x : X => c ⟨x.1, hX x.2⟩) = (fun x : X => j ⟨x.1, hX x.2⟩)
          · exfalso; apply hc; funext k; dsimp only [c₀]
            split_ifs with hk
            · exact congrFun h2 ⟨k.1, hk⟩
            · exact (h1 k hk).symm
          · rw [if_pos h1, if_neg (fun h => h2 h.2), zero_mul]
        · rw [if_neg h1, zero_mul]
      · intro h; exact absurd (Finset.mem_univ c₀) h
    · rw [if_neg hij]
      apply Finset.sum_eq_zero; intro c _
      by_cases h1 : ∀ k : Λ, k.1 ∉ X → i k = c k
      · by_cases h2 : (fun x : X => i ⟨x.1, hX x.2⟩) = (fun x : X => a ⟨x.1, hX x.2⟩) ∧
            (fun x : X => c ⟨x.1, hX x.2⟩) = (fun x : X => b ⟨x.1, hX x.2⟩)
        · by_cases h3 : ∀ k : Λ, k.1 ∉ Λ \ X → c k = j k
          · by_cases h4 : (fun y : ↥(Λ \ X) => c ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) =
                (fun y : ↥(Λ \ X) => a ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) ∧
              (fun y : ↥(Λ \ X) => j ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) =
                (fun y : ↥(Λ \ X) => b ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)
            · exfalso; apply hij; constructor
              · funext k; by_cases hk : k.1 ∈ X
                · exact congrFun h2.1 ⟨k.1, hk⟩
                · exact (h1 k hk).trans (congrFun h4.1 ⟨k.1, Finset.mem_sdiff.mpr ⟨k.2, hk⟩⟩)
              · funext k; by_cases hk : k.1 ∈ X
                · have hk' : k.1 ∉ Λ \ X := fun hm => (Finset.mem_sdiff.mp hm).2 hk
                  exact (h3 k hk').symm.trans (congrFun h2.2 ⟨k.1, hk⟩)
                · exact congrFun h4.2 ⟨k.1, Finset.mem_sdiff.mpr ⟨k.2, hk⟩⟩
            · rw [if_pos h1, if_pos h2, if_pos h3, if_neg h4, mul_zero]
          · rw [if_pos h1, if_pos h2, if_neg h3, mul_zero]
        · rw [if_pos h1, if_neg h2, zero_mul]
      · rw [if_neg h1, zero_mul]
  exact hsum.symm

/-- Two superoperators supported on disjoint regions `A, B ⊆ Λ` commute! -/
theorem superOp_comm_of_disjoint {d q : ℕ} {A B Λ : Finset (Site d)}
    (hA : A ⊆ Λ) (hB : B ⊆ Λ) (hDisj : Disjoint A B)
    {Φ Ψ : SuperOp d q Λ} (hΦ : SuperOpSupportedIn A hA Φ) (hΨ : SuperOpSupportedIn B hB Ψ) :
    Φ.comp Ψ = Ψ.comp Φ := by
  obtain ⟨Φ₀, hΦ₀⟩ := hΦ
  obtain ⟨Ψ₀, hΨ₀⟩ := hΨ
  have hBsub : B ⊆ Λ \ A := Finset.subset_sdiff.mpr ⟨hB, hDisj.symm⟩
  have hAsub : A ⊆ Λ \ B := Finset.subset_sdiff.mpr ⟨hA, hDisj⟩
  have hCsubA : (Λ \ A) \ B ⊆ Λ \ A := Finset.sdiff_subset
  have hCsubB : (Λ \ A) \ B ⊆ Λ \ B := by
    intro z hz; exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz).1).1,
      (Finset.mem_sdiff.mp hz).2⟩
  have hunit : ∀ (a b : Config d q Λ), Φ (Ψ (matUnit a b)) = Ψ (Φ (matUnit a b)) := by
    intro a b
    let EA : Op d q A := matUnit (fun x : A => a ⟨x.1, hA x.2⟩) (fun x : A => b ⟨x.1, hA x.2⟩)
    let EB : Op d q B := matUnit (fun x : B => a ⟨x.1, hB x.2⟩) (fun x : B => b ⟨x.1, hB x.2⟩)
    let EC : Op d q ((Λ \ A) \ B) :=
      matUnit (fun x : ↥((Λ \ A) \ B) => a ⟨x.1, (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp x.2).1).1⟩)
        (fun x : ↥((Λ \ A) \ B) => b ⟨x.1, (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp x.2).1).1⟩)
    have hfacA : matUnit a b = embedOp hA EA * embedOp Finset.sdiff_subset
        (embedOp hBsub EB * embedOp hCsubA EC) := by
      rw [matUnit_factor hA a b]
      congr 1
      have hsub := matUnit_factor (X := B) (Λ := Λ \ A) hBsub
        (fun y : ↥(Λ \ A) => a ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)
        (fun y : ↥(Λ \ A) => b ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)
      exact congrArg (embedOp Finset.sdiff_subset) hsub
    have hfacB : ∀ (XA : Op d q A) (XB : Op d q B),
        embedOp hA XA * embedOp Finset.sdiff_subset (embedOp hBsub XB * embedOp hCsubA EC) =
        embedOp hB XB * embedOp Finset.sdiff_subset (embedOp hAsub XA * embedOp hCsubB EC) := by
      intro XA XB
      rw [embedOp_mul, embedOp_mul, ← embedOp_trans hBsub Finset.sdiff_subset XB,
        ← embedOp_trans hCsubA Finset.sdiff_subset EC,
        ← embedOp_trans hAsub Finset.sdiff_subset XA,
        ← embedOp_trans hCsubB Finset.sdiff_subset EC]
      have hcommAB : embedOp hA XA * embedOp hB XB = embedOp hB XB * embedOp hA XA :=
        embedOp_comm_of_disjoint hA hB hDisj XA XB
      calc embedOp hA XA * (embedOp hB XB * embedOp (hCsubA.trans Finset.sdiff_subset) EC)
          = (embedOp hA XA * embedOp hB XB) * embedOp (hCsubA.trans Finset.sdiff_subset) EC := by
            simp only [Matrix.mul_assoc]
        _ = (embedOp hB XB * embedOp hA XA) * embedOp (hCsubB.trans Finset.sdiff_subset) EC := by
            rw [hcommAB]
        _ = embedOp hB XB * (embedOp hA XA * embedOp (hCsubB.trans Finset.sdiff_subset) EC) := by
            simp only [Matrix.mul_assoc]
    calc Φ (Ψ (matUnit a b))
        = Φ (Ψ (embedOp hB EB * embedOp Finset.sdiff_subset (embedOp hAsub EA * embedOp hCsubB EC))) := by
          rw [hfacA, hfacB]
      _ = Φ (embedOp hB (Ψ₀ EB) * embedOp Finset.sdiff_subset (embedOp hAsub EA * embedOp hCsubB EC)) := by
          rw [hΨ₀]
      _ = Φ (embedOp hA EA * embedOp Finset.sdiff_subset (embedOp hBsub (Ψ₀ EB) * embedOp hCsubA EC)) := by
          rw [hfacB]
      _ = embedOp hA (Φ₀ EA) * embedOp Finset.sdiff_subset (embedOp hBsub (Ψ₀ EB) * embedOp hCsubA EC) := by
          rw [hΦ₀]
      _ = embedOp hB (Ψ₀ EB) * embedOp Finset.sdiff_subset (embedOp hAsub (Φ₀ EA) * embedOp hCsubB EC) := by
          rw [hfacB]
      _ = Ψ (embedOp hB EB * embedOp Finset.sdiff_subset (embedOp hAsub (Φ₀ EA) * embedOp hCsubB EC)) := by
          rw [← hΨ₀]
      _ = Ψ (embedOp hA (Φ₀ EA) * embedOp Finset.sdiff_subset (embedOp hBsub EB * embedOp hCsubA EC)) := by
          rw [hfacB]
      _ = Ψ (Φ (matUnit a b)) := by rw [← hΦ₀, ← hfacA]
  ext M i j
  change Φ (Ψ M) i j = Ψ (Φ M) i j
  rw [matrix_eq_sum_matUnit M]
  simp only [map_sum, map_smul, hunit]

/-- Support monotonicity: `SuperOpSupportedIn X hX Φ` and `X ⊆ Y` implies `SuperOpSupportedIn Y hY Φ`. -/
theorem superOpSupportedIn_mono {d q : ℕ} {X Y Λ : Finset (Site d)}
    (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (hXY : X ⊆ Y) {Φ : SuperOp d q Λ}
    (hΦ : SuperOpSupportedIn X hX Φ) : SuperOpSupportedIn Y hY Φ := by
  obtain ⟨Φ₀, hΦ₀⟩ := hΦ
  -- Lift `Φ₀ : SuperOp d q X` to `Ψ₀ : SuperOp d q Y` by acting on `X ⊆ Y` and fixing `Y \ X`!
  let Ψ₀ : SuperOp d q Y :=
    { toFun := fun M =>
        ∑ a : Config d q Y, ∑ b : Config d q Y, M a b •
          (embedOp hXY (Φ₀ (matUnit (fun x : X => a ⟨x.1, hXY x.2⟩) (fun x : X => b ⟨x.1, hXY x.2⟩))) *
           embedOp Finset.sdiff_subset
             (matUnit (fun z : ↥(Y \ X) => a ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩)
               (fun z : ↥(Y \ X) => b ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩)))
      map_add' := fun M₁ M₂ => by
        simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c M => by
        simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, ← Finset.smul_sum] }
  refine ⟨Ψ₀, fun A B => ?_⟩
  have hsub1 : Y \ X ⊆ Λ \ X := fun z hz =>
    Finset.mem_sdiff.mpr ⟨hY (Finset.mem_sdiff.mp hz).1, (Finset.mem_sdiff.mp hz).2⟩
  have hsub2 : Λ \ Y ⊆ Λ \ X := fun z hz =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz).1, fun h => (Finset.mem_sdiff.mp hz).2 (hXY h)⟩
  have hunit : ∀ (a b : Config d q Y),
      Φ (embedOp hY (matUnit a b) * embedOp Finset.sdiff_subset B) =
      embedOp hY (Ψ₀ (matUnit a b)) * embedOp Finset.sdiff_subset B := by
    intro a b
    let EA : Op d q X := matUnit (fun x : X => a ⟨x.1, hXY x.2⟩) (fun x : X => b ⟨x.1, hXY x.2⟩)
    let EC : Op d q (Y \ X) :=
      matUnit (fun z : ↥(Y \ X) => a ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩)
        (fun z : ↥(Y \ X) => b ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩)
    have hΨu : Ψ₀ (matUnit a b) = embedOp hXY (Φ₀ EA) * embedOp Finset.sdiff_subset EC := by
      simp only [Ψ₀, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp [matUnit, EA, EC]
        · intro b' _ hb'; simp [matUnit, hb']
        · intro h; exact absurd (Finset.mem_univ b) h
      · intro a' _ ha'
        apply Finset.sum_eq_zero; intro b' _; simp [matUnit, ha']
      · intro h; exact absurd (Finset.mem_univ a) h
    have hfac : embedOp hY (matUnit a b) * embedOp Finset.sdiff_subset B =
        embedOp hX EA * embedOp Finset.sdiff_subset (embedOp hsub1 EC * embedOp hsub2 B) := by
      rw [matUnit_factor hXY a b, embedOp_mul, embedOp_mul,
        ← embedOp_trans hXY hY EA, ← embedOp_trans Finset.sdiff_subset hY EC,
        ← embedOp_trans hsub1 Finset.sdiff_subset EC, ← embedOp_trans hsub2 Finset.sdiff_subset B]
      simp only [Matrix.mul_assoc]
    rw [hfac, hΦ₀, hΨu, embedOp_mul, embedOp_mul,
      ← embedOp_trans hXY hY (Φ₀ EA), ← embedOp_trans Finset.sdiff_subset hY EC,
      ← embedOp_trans hsub1 Finset.sdiff_subset EC, ← embedOp_trans hsub2 Finset.sdiff_subset B]
    simp only [Matrix.mul_assoc]
  rw [matrix_eq_sum_matUnit A]
  let embY : Op d q Y →ₗ[ℂ] Op d q Λ :=
    { toFun := embedOp hY, map_add' := embedOp_add hY, map_smul' := embedOp_smul hY }
  change Φ (embY _ * embedOp Finset.sdiff_subset B) = embY (Ψ₀ _) * embedOp Finset.sdiff_subset B
  rw [map_sum, Finset.sum_mul, map_sum, map_sum, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro a _
  rw [map_sum, Finset.sum_mul, map_sum, map_sum, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro b _
  rw [map_smul, Matrix.smul_mul, map_smul, map_smul, map_smul, Matrix.smul_mul]
  exact congrArg (A a b • ·) (hunit a b)

end BasisAndDisjointComm

section SiteSuperTwirl

/-- Doubled-unitary left-right Pauli conjugation `X ↦ P_{x,u} X P_{x,v}` at site `x ∈ Λ`. -/
def lrPauli {d q : ℕ} {Λ : Finset (Site d)} {x : Site d} (hx : x ∈ Λ)
    (u v : Fin (4 ^ q)) : SuperOp d q Λ where
  toFun X := onSitePauli hx u * X * onSitePauli hx v
  map_add' A B := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by simp

lemma lrPauli_isDoubledUnitary {d q : ℕ} {Λ : Finset (Site d)} {x : Site d} (hx : x ∈ Λ)
    (u v : Fin (4 ^ q)) : IsDoubledUnitary (lrPauli hx u v) := by
  intro X Y
  unfold hsInner lrPauli
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  have hu := onSitePauli_isUnitaryMat hx u
  have hv := onSitePauli_isUnitaryMat hx v
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc ((onSitePauli hx v)ᴴ * (Xᴴ * (onSitePauli hx u)ᴴ) * (onSitePauli hx u * Y * onSitePauli hx v)).trace
      = ((onSitePauli hx v)ᴴ * Xᴴ * ((onSitePauli hx u)ᴴ * onSitePauli hx u) * Y * onSitePauli hx v).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((onSitePauli hx v)ᴴ * Xᴴ * Y * onSitePauli hx v).trace := by
        rw [hu.1, Matrix.mul_one]
    _ = (onSitePauli hx v * ((onSitePauli hx v)ᴴ * Xᴴ * Y)).trace := Matrix.trace_mul_comm _ _
    _ = ((onSitePauli hx v * (onSitePauli hx v)ᴴ) * Xᴴ * Y).trace := by simp only [Matrix.mul_assoc]
    _ = (Xᴴ * Y).trace := by rw [hv.2, Matrix.one_mul]

lemma lrPauli_comp_self {d q : ℕ} {Λ : Finset (Site d)} {x : Site d} (hx : x ∈ Λ)
    (u v : Fin (4 ^ q)) : (lrPauli hx u v).comp (lrPauli hx u v) = LinearMap.id := by
  ext X i j
  simp only [LinearMap.comp_apply, LinearMap.id_apply, lrPauli, LinearMap.coe_mk, AddHom.coe_mk]
  have hu : onSitePauli hx u * onSitePauli hx u = 1 := by
    have h1 := (onSitePauli_isUnitaryMat hx u).1
    rwa [(onSitePauli_isHermitian hx u).eq] at h1
  have hv : onSitePauli hx v * onSitePauli hx v = 1 := by
    have h1 := (onSitePauli_isUnitaryMat hx v).1
    rwa [(onSitePauli_isHermitian hx v).eq] at h1
  have heq : onSitePauli hx u * (onSitePauli hx u * X * onSitePauli hx v) * onSitePauli hx v = X := by
    calc onSitePauli hx u * (onSitePauli hx u * X * onSitePauli hx v) * onSitePauli hx v
        = (onSitePauli hx u * onSitePauli hx u) * X * (onSitePauli hx v * onSitePauli hx v) := by
          simp only [Matrix.mul_assoc]
      _ = X := by rw [hu, hv, Matrix.one_mul, Matrix.mul_one]
  rw [heq]

lemma lrPauli_supportedIn_singleton {d q : ℕ} {Λ : Finset (Site d)} {x : Site d} (hx : x ∈ Λ)
    (u v : Fin (4 ^ q)) :
    SuperOpSupportedIn ({x} : Finset (Site d)) (Finset.singleton_subset_iff.mpr hx) (lrPauli hx u v) := by
  have heq : lrPauli hx u v =
      { toFun := fun O => embedOp (Finset.singleton_subset_iff.mpr hx) (pauliAtSingleton x u) * O *
          embedOp (Finset.singleton_subset_iff.mpr hx) (pauliAtSingleton x v)
        map_add' := fun a b => by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c a => by simp } := by
    ext O i j
    simp only [lrPauli, LinearMap.coe_mk, AddHom.coe_mk, ← onSitePauli_eq_embedOp hx]
  rw [heq]
  exact superOpSupportedIn_lrMul (Finset.singleton_subset_iff.mpr hx)
    (pauliAtSingleton x u) (pauliAtSingleton x v)

/-- Single-site doubled Pauli twirl `T_x(Φ) = (4^q)⁻² ∑ u v, P_{x,u,v} ∘ Φ ∘ P_{x,u,v}`. -/
noncomputable def siteSuperTwirl {d q : ℕ} {Λ : Finset (Site d)} {x : Site d} (hx : x ∈ Λ)
    (Φ : SuperOp d q Λ) : SuperOp d q Λ :=
  (((4 : ℂ) ^ q) ^ 2)⁻¹ •
    ∑ u : Fin (4 ^ q), ∑ v : Fin (4 ^ q),
      (lrPauli hx u v).comp (Φ.comp (lrPauli hx u v))

/-- Site-`x` doubled commutator seminorm `d_x(Φ) = (4^q)⁻² ∑ u v, ‖Φ ∘ P_{u,v} - P_{u,v} ∘ Φ‖_{2→2}`. -/
noncomputable def siteCommSeminorm {d q : ℕ} {Λ : Finset (Site d)} {x : Site d} (hx : x ∈ Λ)
    (Φ : SuperOp d q Λ) : ℝ :=
  (((4 : ℝ) ^ q) ^ 2)⁻¹ *
    ∑ u : Fin (4 ^ q), ∑ v : Fin (4 ^ q),
      superOpHSNorm (Φ.comp (lrPauli hx u v) - (lrPauli hx u v).comp Φ)

lemma siteCommSeminorm_nonneg {d q : ℕ} {Λ : Finset (Site d)} {x : Site d} (hx : x ∈ Λ)
    (Φ : SuperOp d q Λ) : 0 ≤ siteCommSeminorm hx Φ := by
  unfold siteCommSeminorm
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => superOpHSNorm_nonneg _)

lemma siteCommSeminorm_le_two_norm {d q : ℕ} {Λ : Finset (Site d)} {x : Site d} (hx : x ∈ Λ)
    (Φ : SuperOp d q Λ) : siteCommSeminorm hx Φ ≤ 2 * superOpHSNorm Φ := by
  unfold siteCommSeminorm
  have hterm : ∀ u v : Fin (4 ^ q),
      superOpHSNorm (Φ.comp (lrPauli hx u v) - (lrPauli hx u v).comp Φ) ≤ 2 * superOpHSNorm Φ := by
    intro u v
    have hU := superOpHSNorm_isDoubledUnitary_le (lrPauli_isDoubledUnitary hx u v)
    calc superOpHSNorm (Φ.comp (lrPauli hx u v) - (lrPauli hx u v).comp Φ)
        ≤ superOpHSNorm (Φ.comp (lrPauli hx u v)) + superOpHSNorm ((lrPauli hx u v).comp Φ) :=
          superOpHSNorm_sub_le _ _
      _ ≤ superOpHSNorm Φ * superOpHSNorm (lrPauli hx u v) +
          superOpHSNorm (lrPauli hx u v) * superOpHSNorm Φ :=
          add_le_add (superOpHSNorm_comp_le _ _) (superOpHSNorm_comp_le _ _)
      _ ≤ superOpHSNorm Φ * 1 + 1 * superOpHSNorm Φ :=
          add_le_add (mul_le_mul_of_nonneg_left hU (superOpHSNorm_nonneg Φ))
            (mul_le_mul_of_nonneg_right hU (superOpHSNorm_nonneg Φ))
      _ = 2 * superOpHSNorm Φ := by ring
  calc (((4 : ℝ) ^ q) ^ 2)⁻¹ * ∑ u : Fin (4 ^ q), ∑ v : Fin (4 ^ q),
          superOpHSNorm (Φ.comp (lrPauli hx u v) - (lrPauli hx u v).comp Φ)
      ≤ (((4 : ℝ) ^ q) ^ 2)⁻¹ * ∑ _u : Fin (4 ^ q), ∑ _v : Fin (4 ^ q), (2 * superOpHSNorm Φ) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hterm u v) (by positivity)
    _ = 2 * superOpHSNorm Φ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h4 : (4 : ℝ) ^ q ≠ 0 := by positivity
        push_cast; field_simp [h4]

lemma siteCommSeminorm_eq_zero_of_supportedIn {d q : ℕ} {S Λ : Finset (Site d)} (hS : S ⊆ Λ)
    {x : Site d} (hx : x ∈ Λ) (hxS : x ∉ S) {Φ : SuperOp d q Λ}
    (hΦ : SuperOpSupportedIn S hS Φ) : siteCommSeminorm hx Φ = 0 := by
  unfold siteCommSeminorm
  have h0 : ∀ u v : Fin (4 ^ q),
      superOpHSNorm (Φ.comp (lrPauli hx u v) - (lrPauli hx u v).comp Φ) = 0 := by
    intro u v
    have hdisj : Disjoint S ({x} : Finset (Site d)) := Finset.disjoint_singleton_right.mpr hxS
    have hcomm := superOp_comm_of_disjoint hS (Finset.singleton_subset_iff.mpr hx) hdisj
      hΦ (lrPauli_supportedIn_singleton hx u v)
    rw [hcomm, sub_self]
    exact le_antisymm (superOpHSNorm_le_of_bound 0 le_rfl fun Y => by simp [hsNorm_zero])
      (superOpHSNorm_nonneg 0)
  simp [h0]

lemma superOpHSNorm_sub_siteSuperTwirl_le {d q : ℕ} {Λ : Finset (Site d)} {x : Site d} (hx : x ∈ Λ)
    (Φ : SuperOp d q Λ) :
    superOpHSNorm (Φ - siteSuperTwirl hx Φ) ≤ siteCommSeminorm hx Φ := by
  have h4 : ((4 : ℂ) ^ q) ^ 2 ≠ 0 := by positivity
  refine superOpHSNorm_le_of_bound _ (siteCommSeminorm_nonneg hx Φ) fun Y => ?_
  have hpt : (Φ - siteSuperTwirl hx Φ) Y =
      (((4 : ℂ) ^ q) ^ 2)⁻¹ • ∑ u : Fin (4 ^ q), ∑ v : Fin (4 ^ q),
        lrPauli hx u v ((lrPauli hx u v (Φ Y)) - Φ (lrPauli hx u v Y)) := by
    unfold siteSuperTwirl
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
    have h1 : ∑ u : Fin (4 ^ q), ∑ v : Fin (4 ^ q),
        lrPauli hx u v (lrPauli hx u v (Φ Y) - Φ (lrPauli hx u v Y)) =
        (((4 : ℂ) ^ q) ^ 2) • Φ Y -
          ∑ u : Fin (4 ^ q), ∑ v : Fin (4 ^ q), lrPauli hx u v (Φ (lrPauli hx u v Y)) := by
      have hterm : ∀ u v : Fin (4 ^ q),
          lrPauli hx u v (lrPauli hx u v (Φ Y) - Φ (lrPauli hx u v Y)) =
          Φ Y - lrPauli hx u v (Φ (lrPauli hx u v Y)) := fun u v => by
        rw [map_sub]
        have hid : lrPauli hx u v (lrPauli hx u v (Φ Y)) = Φ Y := by
          have := LinearMap.congr_fun (lrPauli_comp_self hx u v) (Φ Y); simpa using this
        rw [hid]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      congr 1; push_cast; ring
    rw [h1, smul_sub, smul_smul, inv_mul_cancel₀ h4, one_smul]
  rw [hpt, hsNorm_smul]
  have hnorm_c : ‖((((4 : ℂ) ^ q) ^ 2)⁻¹)‖ = (((4 : ℝ) ^ q) ^ 2)⁻¹ := by
    rw [norm_inv, norm_pow, norm_pow]; norm_num
  rw [hnorm_c]
  have hhs_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Op d q Λ),
      hsNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, hsNorm (f i) := by
    intro ι s f; classical
    induction s using Finset.induction_on with
    | empty => simp [hsNorm_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact le_trans (hsNorm_add_le _ _) (add_le_add le_rfl ih)
  have hsum_le : hsNorm (∑ u : Fin (4 ^ q), ∑ v : Fin (4 ^ q),
      lrPauli hx u v (lrPauli hx u v (Φ Y) - Φ (lrPauli hx u v Y))) ≤
      (∑ u : Fin (4 ^ q), ∑ v : Fin (4 ^ q),
        superOpHSNorm (Φ.comp (lrPauli hx u v) - (lrPauli hx u v).comp Φ)) * hsNorm Y := by
    rw [Finset.sum_mul]
    refine le_trans (hhs_sum _ _) (Finset.sum_le_sum fun u _ => ?_)
    rw [Finset.sum_mul]
    refine le_trans (hhs_sum _ _) (Finset.sum_le_sum fun v _ => ?_)
    rw [hsNorm_isDoubledUnitary (lrPauli_isDoubledUnitary hx u v)]
    have hneg : lrPauli hx u v (Φ Y) - Φ (lrPauli hx u v Y) =
        -((Φ.comp (lrPauli hx u v) - (lrPauli hx u v).comp Φ) Y) := by
      simp [LinearMap.sub_apply, LinearMap.comp_apply]
    rw [hneg, hsNorm_neg]
    exact hsNorm_apply_le _ Y
  unfold siteCommSeminorm
  calc (((4 : ℝ) ^ q) ^ 2)⁻¹ * hsNorm _
      ≤ (((4 : ℝ) ^ q) ^ 2)⁻¹ * ((∑ u : Fin (4 ^ q), ∑ v : Fin (4 ^ q),
          superOpHSNorm (Φ.comp (lrPauli hx u v) - (lrPauli hx u v).comp Φ)) * hsNorm Y) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = _ := by ring

lemma siteSuperTwirl_supportedIn_erase {d q : ℕ} {Λ : Finset (Site d)} {x : Site d} (hx : x ∈ Λ)
    (Φ : SuperOp d q Λ) :
    SuperOpSupportedIn (Λ \ {x}) Finset.sdiff_subset (siteSuperTwirl hx Φ) := by
  -- Every linear map `Op d q Λ →ₗ[ℂ] Op d q Λ` is a linear combination of `X ↦ E_{a,c} * X * E_{d,b}`!
  have hspan : Φ = ∑ a : Config d q Λ, ∑ b : Config d q Λ, ∑ c : Config d q Λ, ∑ e : Config d q Λ,
      (Φ (matUnit c e) a b) •
        ({ toFun := fun X => matUnit a c * X * matUnit e b
           map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
           map_smul' := fun r X => by simp } : SuperOp d q Λ) := by
    apply LinearMap.ext; intro X
    ext i j
    have hX : X = ∑ c : Config d q Λ, ∑ e : Config d q Λ, X c e • matUnit c e :=
      matrix_eq_sum_matUnit X
    conv_lhs => rw [hX]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    symm
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · apply Finset.sum_congr rfl; intro c _
        apply Finset.sum_congr rfl; intro e _
        have hmul : (matUnit i c * X * matUnit e j) i j = X c e := by
          simp only [Matrix.mul_apply, matUnit, Matrix.of_apply]
          rw [Finset.sum_eq_single e]
          · rw [Finset.sum_eq_single c]
            · simp
            · intro k _ hk; simp [hk]
            · intro h; exact absurd (Finset.mem_univ c) h
          · intro l _ hl; simp [hl]
          · intro h; exact absurd (Finset.mem_univ e) h
        rw [hmul]; ring
      · intro b _ hb
        apply Finset.sum_eq_zero; intro c _
        apply Finset.sum_eq_zero; intro e _
        have h0 : (matUnit i c * X * matUnit e b) i j = 0 := by
          simp only [Matrix.mul_apply, matUnit, Matrix.of_apply]
          apply Finset.sum_eq_zero; intro l _; simp [Ne.symm hb]
        rw [h0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro a _ ha
      apply Finset.sum_eq_zero; intro b _
      apply Finset.sum_eq_zero; intro c _
      apply Finset.sum_eq_zero; intro e _
      have h0 : (matUnit a c * X * matUnit e b) i j = 0 := by
        simp only [Matrix.mul_apply, matUnit, Matrix.of_apply]
        apply Finset.sum_eq_zero; intro l _
        apply mul_eq_zero_of_left
        apply Finset.sum_eq_zero; intro k _; simp [Ne.symm ha]
      rw [h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  -- `siteSuperTwirl hx` is linear in `Φ`, and on `X ↦ A * X * B` it gives `X ↦ twirlOp {x} A * X * twirlOp {x} B`!
  have htwirl_lr : ∀ A B : Op d q Λ,
      siteSuperTwirl hx
        ({ toFun := fun X => A * X * B
           map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
           map_smul' := fun r X => by simp } : SuperOp d q Λ) =
      { toFun := fun X => twirlOp ({x} : Finset (Site d)) A * X * twirlOp ({x} : Finset (Site d)) B
        map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun r X => by simp } := by
    intro A B
    ext X i j
    unfold siteSuperTwirl lrPauli
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [twirlOp_singleton_eq_pauli_avg hx A, twirlOp_singleton_eq_pauli_avg hx B]
    have hL : ((((4 : ℂ) ^ q)⁻¹ • ∑ u : Fin (4 ^ q), onSitePauli hx u * A * onSitePauli hx u) * X *
        (((4 : ℂ) ^ q)⁻¹ • ∑ v : Fin (4 ^ q), onSitePauli hx v * B * onSitePauli hx v)) =
        (((4 : ℂ) ^ q) ^ 2)⁻¹ • ∑ u : Fin (4 ^ q), ∑ v : Fin (4 ^ q),
          onSitePauli hx u * (A * (onSitePauli hx u * X * onSitePauli hx v) * B) * onSitePauli hx v := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      have hsq : (((4 : ℂ) ^ q)⁻¹ * ((4 : ℂ) ^ q)⁻¹) = (((4 : ℂ) ^ q) ^ 2)⁻¹ := by
        rw [sq, mul_inv]
      rw [hsq]
      congr 1
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro v _
      simp only [Matrix.mul_assoc]
    rw [hL]
  have htwirl_add : ∀ Φ₁ Φ₂ : SuperOp d q Λ,
      siteSuperTwirl hx (Φ₁ + Φ₂) = siteSuperTwirl hx Φ₁ + siteSuperTwirl hx Φ₂ := fun Φ₁ Φ₂ => by
    unfold siteSuperTwirl
    simp only [LinearMap.add_comp, LinearMap.comp_add, Finset.sum_add_distrib, smul_add]
  have htwirl_smul : ∀ (c : ℂ) (Φ₁ : SuperOp d q Λ),
      siteSuperTwirl hx (c • Φ₁) = c • siteSuperTwirl hx Φ₁ := fun c Φ₁ => by
    unfold siteSuperTwirl
    simp only [LinearMap.smul_comp, LinearMap.comp_smul, ← Finset.smul_sum]
    exact smul_comm _ _ _
  have htwirl_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → SuperOp d q Λ),
      siteSuperTwirl hx (∑ k ∈ s, f k) = ∑ k ∈ s, siteSuperTwirl hx (f k) := by
    intro ι s f; classical
    induction s using Finset.induction_on with
    | empty =>
      ext X i j; simp [siteSuperTwirl]
    | insert k s hk ih =>
      rw [Finset.sum_insert hk, htwirl_add, ih, Finset.sum_insert hk]
  have htwirl_supp : ∀ A B : Op d q Λ,
      SuperOpSupportedIn (Λ \ {x}) Finset.sdiff_subset
        (siteSuperTwirl hx
          ({ toFun := fun X => A * X * B
             map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
             map_smul' := fun r X => by simp } : SuperOp d q Λ)) := by
    intro A B
    rw [htwirl_lr A B]
    have htw : ∀ M : Op d q Λ, twirlOp ({x} : Finset (Site d)) M =
        embedOp Finset.sdiff_subset
          (((2 : ℂ) ^ (q * (Λ ∩ {x}).card))⁻¹ • partialTrace (X := Λ \ {x}) M) := fun M => by
      unfold twirlOp; rw [embedOp_smul]
    simp_rw [htw]
    exact superOpSupportedIn_lrMul Finset.sdiff_subset _ _
  rw [hspan, htwirl_sum]
  refine superOpSupportedIn_sum _ _ fun a _ => ?_
  rw [htwirl_sum]
  refine superOpSupportedIn_sum _ _ fun b _ => ?_
  rw [htwirl_sum]
  refine superOpSupportedIn_sum _ _ fun c _ => ?_
  rw [htwirl_sum]
  refine superOpSupportedIn_sum _ _ fun e _ => ?_
  rw [htwirl_smul]
  exact superOpSupportedIn_smul _ (htwirl_supp _ _)

/-- `siteSuperTwirl` is contractive in `superOpHSNorm`! -/
lemma superOpHSNorm_siteSuperTwirl_le {d q : ℕ} {Λ : Finset (Site d)} {x : Site d} (hx : x ∈ Λ)
    (Ψ : SuperOp d q Λ) :
    superOpHSNorm (siteSuperTwirl hx Ψ) ≤ superOpHSNorm Ψ := by
  refine superOpHSNorm_le_of_bound _ (superOpHSNorm_nonneg _) fun Y => ?_
  unfold siteSuperTwirl
  rw [LinearMap.smul_apply, hsNorm_smul]
  have hnorm_c : ‖((((4 : ℂ) ^ q) ^ 2)⁻¹)‖ = (((4 : ℝ) ^ q) ^ 2)⁻¹ := by
    rw [norm_inv, norm_pow, norm_pow]; norm_num
  rw [hnorm_c]
  have hhs_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Op d q Λ),
      hsNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, hsNorm (f i) := by
    intro ι s f; classical
    induction s using Finset.induction_on with
    | empty => simp [hsNorm_zero]
    | insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk]
      exact le_trans (hsNorm_add_le _ _) (add_le_add le_rfl ih)
  have hsum_le : hsNorm ((∑ u : Fin (4 ^ q), ∑ v : Fin (4 ^ q),
      (lrPauli hx u v).comp (Ψ.comp (lrPauli hx u v))) Y) ≤
      (((4 : ℝ) ^ q) ^ 2) * (superOpHSNorm Ψ * hsNorm Y) := by
    simp only [LinearMap.sum_apply]
    refine le_trans (hhs_sum _ _) ?_
    have hinner : ∀ u : Fin (4 ^ q),
        hsNorm (∑ v : Fin (4 ^ q), ((lrPauli hx u v).comp (Ψ.comp (lrPauli hx u v))) Y) ≤
        ((4 : ℝ) ^ q) * (superOpHSNorm Ψ * hsNorm Y) := by
      intro u
      refine le_trans (hhs_sum _ _) ?_
      calc ∑ v : Fin (4 ^ q), hsNorm (((lrPauli hx u v).comp (Ψ.comp (lrPauli hx u v))) Y)
          ≤ ∑ _v : Fin (4 ^ q), (superOpHSNorm Ψ * hsNorm Y) := by
            apply Finset.sum_le_sum; intro v _
            rw [LinearMap.comp_apply, LinearMap.comp_apply,
              hsNorm_isDoubledUnitary (lrPauli_isDoubledUnitary hx u v)]
            calc hsNorm (Ψ (lrPauli hx u v Y))
                ≤ superOpHSNorm Ψ * hsNorm (lrPauli hx u v Y) := hsNorm_apply_le _ _
              _ = superOpHSNorm Ψ * hsNorm Y := by
                  rw [hsNorm_isDoubledUnitary (lrPauli_isDoubledUnitary hx u v)]
        _ = ((4 : ℝ) ^ q) * (superOpHSNorm Ψ * hsNorm Y) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    calc ∑ u : Fin (4 ^ q), hsNorm _
        ≤ ∑ _u : Fin (4 ^ q), (((4 : ℝ) ^ q) * (superOpHSNorm Ψ * hsNorm Y)) :=
          Finset.sum_le_sum fun u _ => hinner u
      _ = (((4 : ℝ) ^ q) ^ 2) * (superOpHSNorm Ψ * hsNorm Y) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have h4pos : (0 : ℝ) < ((4 : ℝ) ^ q) ^ 2 := by positivity
  calc (((4 : ℝ) ^ q) ^ 2)⁻¹ * hsNorm _
      ≤ (((4 : ℝ) ^ q) ^ 2)⁻¹ * ((((4 : ℝ) ^ q) ^ 2) * (superOpHSNorm Ψ * hsNorm Y)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = superOpHSNorm Ψ * hsNorm Y := by field_simp [h4pos.ne']

/-- `siteCommSeminorm` does not increase under `siteSuperTwirl` at any other site! -/
lemma siteCommSeminorm_siteSuperTwirl_le {d q : ℕ} {Λ : Finset (Site d)}
    {x y : Site d} (hx : x ∈ Λ) (hy : y ∈ Λ) (hxy : x ≠ y) (Φ : SuperOp d q Λ) :
    siteCommSeminorm hy (siteSuperTwirl hx Φ) ≤ siteCommSeminorm hy Φ := by
  have hcomm_lr : ∀ u v a b : Fin (4 ^ q),
      (lrPauli hx u v).comp (lrPauli hy a b) = (lrPauli hy a b).comp (lrPauli hx u v) := fun u v a b =>
    superOp_comm_of_disjoint (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_subset_iff.mpr hy)
      (Finset.disjoint_singleton.mpr hxy)
      (lrPauli_supportedIn_singleton hx u v) (lrPauli_supportedIn_singleton hy a b)
  unfold siteCommSeminorm
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum; intro a _
  apply Finset.sum_le_sum; intro b _
  have hrew : (siteSuperTwirl hx Φ).comp (lrPauli hy a b) - (lrPauli hy a b).comp (siteSuperTwirl hx Φ) =
      siteSuperTwirl hx (Φ.comp (lrPauli hy a b) - (lrPauli hy a b).comp Φ) := by
    apply LinearMap.ext; intro Y
    unfold siteSuperTwirl
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      map_smul, map_sum, map_sub]
    rw [← smul_sub]
    congr 1
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro u _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro v _
    have hc1 := LinearMap.congr_fun (hcomm_lr u v a b) Y
    have hc2 := LinearMap.congr_fun (hcomm_lr u v a b) (Φ (lrPauli hx u v Y))
    simp only [LinearMap.comp_apply] at hc1 hc2
    rw [hc1, hc2]
  rw [hrew]
  exact superOpHSNorm_siteSuperTwirl_le hx _

/-- Intersection of two `SuperOpSupportedIn` regions `X, Y ⊆ Λ`: if `Φ` is supported in BOTH `X`
and `Y`, then `Φ` is supported in `X ∩ Y`!
Proof: `Φ` commutes with `lrPauli` outside `X ∩ Y`, and in fact `siteSuperTwirl` preserves support! -/
lemma superOpSupportedIn_siteSuperTwirl_of_supportedIn {d q : ℕ} {S Λ : Finset (Site d)} (hS : S ⊆ Λ)
    {x : Site d} (hx : x ∈ Λ) {Φ : SuperOp d q Λ} (hΦ : SuperOpSupportedIn S hS Φ) :
    SuperOpSupportedIn (S \ {x}) (Finset.sdiff_subset.trans hS) (siteSuperTwirl hx Φ) := by
  -- Use `siteSuperTwirl hx Φ` directly on `A_{S\{x}} ⊗ B_{Λ\(S\{x})}`!
  by_cases hxS : x ∈ S
  · obtain ⟨Φ₀, hΦ₀⟩ := hΦ
    have hxs_mem : x ∈ S := hxS
    let Φ₀' : SuperOp d q S := siteSuperTwirl hxs_mem Φ₀
    have hΦ₀'_supp := siteSuperTwirl_supportedIn_erase hxs_mem Φ₀
    obtain ⟨Ψ₀, hΨ₀⟩ := hΦ₀'_supp
    refine ⟨Ψ₀, fun A B => ?_⟩
    -- Express `siteSuperTwirl hx Φ` in terms of `Φ₀'` on `S`!
    have hsub1 : ({x} : Finset (Site d)) ⊆ Λ \ (S \ {x}) :=
      Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hx, by simp⟩)
    have hsub2 : Λ \ S ⊆ Λ \ (S \ {x}) := fun z hz =>
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz).1, fun h => (Finset.mem_sdiff.mp hz).2 (Finset.mem_sdiff.mp h).1⟩
    have hBunit : ∀ a b : Config d q (Λ \ (S \ {x})),
        siteSuperTwirl hx Φ (embedOp (Finset.sdiff_subset.trans hS) A *
          embedOp Finset.sdiff_subset (matUnit a b)) =
        embedOp (Finset.sdiff_subset.trans hS) (Ψ₀ A) *
          embedOp Finset.sdiff_subset (matUnit a b) := by
      intro a b
      let Ex : Op d q ({x} : Finset (Site d)) :=
        matUnit (fun z : ({x} : Finset (Site d)) => a ⟨z.1, hsub1 z.2⟩)
          (fun z : ({x} : Finset (Site d)) => b ⟨z.1, hsub1 z.2⟩)
      let Erest : Op d q ((Λ \ (S \ {x})) \ {x}) :=
        matUnit (fun z : ↥((Λ \ (S \ {x})) \ {x}) => a ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩)
          (fun z : ↥((Λ \ (S \ {x})) \ {x}) => b ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩)
      have hset_eq : (Λ \ (S \ {x})) \ {x} = Λ \ S := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hzΛ, hnot⟩, hzx⟩; exact ⟨hzΛ, fun hzS => hnot ⟨hzS, hzx⟩⟩
        · rintro ⟨hzΛ, hnotS⟩; exact ⟨⟨hzΛ, fun h => hnotS h.1⟩, fun h => hnotS (h ▸ hxS)⟩
      let Erest' : Op d q (Λ \ S) := cast (by rw [hset_eq]) Erest
      have hErest_emb : embedOp ((Finset.sdiff_subset (t := ({x} : Finset (Site d)))).trans
          (Finset.sdiff_subset (s := Λ) (t := S \ {x}))) Erest =
          embedOp Finset.sdiff_subset Erest' := by
        have hgen : ∀ (A B : Finset (Site d)) (hA : A ⊆ Λ) (hB : B ⊆ Λ) (heq : A = B) (M : Op d q A),
            embedOp hA M = embedOp hB (cast (by rw [heq]) M) := by
          intro A B hA hB heq M; subst heq; rfl
        exact hgen _ _ _ _ hset_eq Erest
      have hx_in_S : ({x} : Finset (Site d)) ⊆ S := Finset.singleton_subset_iff.mpr hxS
      have hprod_eq : embedOp (Finset.sdiff_subset.trans hS) A *
            embedOp Finset.sdiff_subset (matUnit a b) =
          embedOp hS (embedOp Finset.sdiff_subset A * embedOp hx_in_S Ex) *
            embedOp Finset.sdiff_subset Erest' := by
        rw [matUnit_factor hsub1 a b, embedOp_mul, embedOp_mul,
          ← embedOp_trans hsub1 Finset.sdiff_subset Ex,
          ← embedOp_trans Finset.sdiff_subset Finset.sdiff_subset Erest,
          ← embedOp_trans Finset.sdiff_subset hS A, ← embedOp_trans hx_in_S hS Ex, hErest_emb]
        simp only [Matrix.mul_assoc]
      have hprod_eq2 : embedOp (Finset.sdiff_subset.trans hS) (Ψ₀ A) *
            embedOp Finset.sdiff_subset (matUnit a b) =
          embedOp hS (embedOp Finset.sdiff_subset (Ψ₀ A) * embedOp hx_in_S Ex) *
            embedOp Finset.sdiff_subset Erest' := by
        rw [matUnit_factor hsub1 a b, embedOp_mul, embedOp_mul,
          ← embedOp_trans hsub1 Finset.sdiff_subset Ex,
          ← embedOp_trans Finset.sdiff_subset Finset.sdiff_subset Erest,
          ← embedOp_trans Finset.sdiff_subset hS (Ψ₀ A), ← embedOp_trans hx_in_S hS Ex, hErest_emb]
        simp only [Matrix.mul_assoc]
      rw [hprod_eq, hprod_eq2]
      have hstep : ∀ u v : Fin (4 ^ q),
          lrPauli hx u v (Φ (lrPauli hx u v
            (embedOp hS (embedOp Finset.sdiff_subset A * embedOp hx_in_S Ex) *
              embedOp Finset.sdiff_subset Erest'))) =
          embedOp hS (lrPauli hxs_mem u v (Φ₀ (lrPauli hxs_mem u v
            (embedOp Finset.sdiff_subset A * embedOp hx_in_S Ex)))) *
            embedOp Finset.sdiff_subset Erest' := by
        intro u v
        have hpu : onSitePauli hx u = embedOp hS (onSitePauli hxs_mem u) := by
          rw [onSitePauli_eq_embedOp hx u, onSitePauli_eq_embedOp hxs_mem u,
            ← embedOp_trans hx_in_S hS]
        have hpv : onSitePauli hx v = embedOp hS (onSitePauli hxs_mem v) := by
          rw [onSitePauli_eq_embedOp hx v, onSitePauli_eq_embedOp hxs_mem v,
            ← embedOp_trans hx_in_S hS]
        have hcomm_v : embedOp Finset.sdiff_subset Erest' * embedOp hS (onSitePauli hxs_mem v) =
            embedOp hS (onSitePauli hxs_mem v) * embedOp Finset.sdiff_subset Erest' :=
          embedOp_comm_of_disjoint Finset.sdiff_subset hS Finset.disjoint_sdiff.symm Erest' _
        unfold lrPauli
        simp only [LinearMap.coe_mk, AddHom.coe_mk, hpu, hpv]
        set X0 := embedOp Finset.sdiff_subset A * embedOp hx_in_S Ex
        have hin : embedOp hS (onSitePauli hxs_mem u) * (embedOp hS X0 * embedOp Finset.sdiff_subset Erest') *
            embedOp hS (onSitePauli hxs_mem v) =
            embedOp hS (onSitePauli hxs_mem u * X0 * onSitePauli hxs_mem v) *
              embedOp Finset.sdiff_subset Erest' := by
          calc _ = (embedOp hS (onSitePauli hxs_mem u) * embedOp hS X0) *
                  (embedOp Finset.sdiff_subset Erest' * embedOp hS (onSitePauli hxs_mem v)) := by
                simp only [Matrix.mul_assoc]
            _ = (embedOp hS (onSitePauli hxs_mem u) * embedOp hS X0) *
                  (embedOp hS (onSitePauli hxs_mem v) * embedOp Finset.sdiff_subset Erest') := by rw [hcomm_v]
            _ = (embedOp hS (onSitePauli hxs_mem u) * embedOp hS X0 * embedOp hS (onSitePauli hxs_mem v)) *
                  embedOp Finset.sdiff_subset Erest' := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [← embedOp_mul, ← embedOp_mul]
        rw [hin, hΦ₀]
        set Y0 := Φ₀ (onSitePauli hxs_mem u * X0 * onSitePauli hxs_mem v)
        calc _ = (embedOp hS (onSitePauli hxs_mem u) * embedOp hS Y0) *
                (embedOp Finset.sdiff_subset Erest' * embedOp hS (onSitePauli hxs_mem v)) := by
              simp only [Matrix.mul_assoc]
          _ = (embedOp hS (onSitePauli hxs_mem u) * embedOp hS Y0) *
                (embedOp hS (onSitePauli hxs_mem v) * embedOp Finset.sdiff_subset Erest') := by rw [hcomm_v]
          _ = (embedOp hS (onSitePauli hxs_mem u) * embedOp hS Y0 * embedOp hS (onSitePauli hxs_mem v)) *
                embedOp Finset.sdiff_subset Erest' := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [← embedOp_mul, ← embedOp_mul]
      have hembed_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Op d q S),
          embedOp hS (∑ i ∈ s, f i) = ∑ i ∈ s, embedOp hS (f i) := by
        intro ι s f; classical
        induction s using Finset.induction_on with
        | empty => simp [embedOp_zero]
        | insert k s hk ih => rw [Finset.sum_insert hk, embedOp_add, ih, Finset.sum_insert hk]
      have hfull : siteSuperTwirl hx Φ
          (embedOp hS (embedOp Finset.sdiff_subset A * embedOp hx_in_S Ex) *
            embedOp Finset.sdiff_subset Erest') =
          embedOp hS (Φ₀' (embedOp Finset.sdiff_subset A * embedOp hx_in_S Ex)) *
            embedOp Finset.sdiff_subset Erest' := by
        dsimp only [Φ₀']
        unfold siteSuperTwirl
        simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
        rw [embedOp_smul, Matrix.smul_mul]
        congr 1
        rw [hembed_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro u _
        rw [hembed_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro v _
        exact hstep u v
      rw [hfull]
      have hEx_sdiff : embedOp hx_in_S Ex = embedOp (Finset.sdiff_subset (s := S) (t := S \ {x}))
          (cast (by
            have : S \ (S \ {x}) = {x} := by
              ext z; simp only [Finset.mem_sdiff, Finset.mem_singleton]
              constructor
              · rintro ⟨hzS, hnot⟩; by_contra hne; exact hnot ⟨hzS, hne⟩
              · rintro rfl; exact ⟨hxS, fun h => h.2 rfl⟩
            rw [this]) Ex) := by
        have hSdiff : S \ (S \ {x}) = {x} := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_singleton]
          constructor
          · rintro ⟨hzS, hnot⟩; by_contra hne; exact hnot ⟨hzS, hne⟩
          · rintro rfl; exact ⟨hxS, fun h => h.2 rfl⟩
        have hgen : ∀ (A B : Finset (Site d)) (hA : A ⊆ S) (hB : B ⊆ S) (heq : A = B) (M : Op d q B),
            embedOp hB M = embedOp hA (cast (by rw [heq]) M) := by
          intro A B hA hB heq M; subst heq; rfl
        exact hgen _ _ _ _ hSdiff Ex
      rw [hEx_sdiff, hΨ₀]
    rw [matrix_eq_sum_matUnit B]
    let embS : Op d q (Λ \ (S \ {x})) →ₗ[ℂ] Op d q Λ :=
      { toFun := embedOp Finset.sdiff_subset
        map_add' := embedOp_add _
        map_smul' := embedOp_smul _ }
    change siteSuperTwirl hx Φ (embedOp (Finset.sdiff_subset.trans hS) A * embS _) =
      embedOp (Finset.sdiff_subset.trans hS) (Ψ₀ A) * embS _
    rw [map_sum, Matrix.mul_sum, map_sum, Matrix.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [map_sum, Matrix.mul_sum, map_sum, Matrix.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    rw [map_smul, Matrix.mul_smul, map_smul, Matrix.mul_smul]
    exact congrArg (B a b • ·) (hBunit a b)
  · -- `x ∉ S`: `S \ {x} = S` and `siteSuperTwirl hx Φ = Φ`!
    have hSdiff : S \ {x} = S := Finset.sdiff_singleton_eq_erase x S |>.trans (Finset.erase_eq_of_notMem hxS)
    have hfix : siteSuperTwirl hx Φ = Φ := by
      apply LinearMap.ext; intro X
      unfold siteSuperTwirl
      simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
      have hcomm : ∀ u v : Fin (4 ^ q), lrPauli hx u v (Φ (lrPauli hx u v X)) = Φ X := by
        intro u v
        have hdisj : Disjoint S ({x} : Finset (Site d)) := Finset.disjoint_singleton_right.mpr hxS
        have hc := superOp_comm_of_disjoint hS (Finset.singleton_subset_iff.mpr hx) hdisj
          hΦ (lrPauli_supportedIn_singleton hx u v)
        have h1 := LinearMap.congr_fun hc (lrPauli hx u v X)
        have h2 := LinearMap.congr_fun (lrPauli_comp_self hx u v) X
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2
        rw [← h1, h2]
      simp_rw [hcomm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
      have h4 : ((4 : ℂ) ^ q) ^ 2 ≠ 0 := by positivity
      have hmul1 : (((4 : ℂ) ^ q) ^ 2)⁻¹ * ((4 ^ q : ℕ) : ℂ) * ((4 ^ q : ℕ) : ℂ) = 1 := by
        push_cast; field_simp [h4]
      rw [hmul1, one_smul]
    rw [hfix]
    exact superOpSupportedIn_congr hS (Finset.sdiff_subset.trans hS) hSdiff.symm hΦ

/-- Sequential doubled Pauli twirl over a list of sites in `Λ`: outputs a superoperator supported
in `Λ \ S` with `‖Φ - seqSuperTwirl S Φ‖_{2→2} ≤ ∑_{z ∈ S} siteCommSeminorm z Φ`! -/
theorem exists_superOp_supportedIn_with_seminorm_bound {d q : ℕ} {Λ S : Finset (Site d)}
    (hS : S ⊆ Λ) (Φ : SuperOp d q Λ) :
    ∃ Ψ : SuperOp d q Λ,
      SuperOpSupportedIn S hS Ψ ∧
      superOpHSNorm (Φ - Ψ) ≤ ∑ z ∈ (Λ \ S).attach, siteCommSeminorm (Finset.mem_sdiff.mp z.2).1 Φ := by
  -- Induct on `T := Λ \ S` (eliminating one site at a time via `siteSuperTwirl`)!
  have hgen : ∀ (T : Finset (Site d)) (hT : T ⊆ Λ) (Ψ₀ : SuperOp d q Λ),
      SuperOpSupportedIn (Λ \ T) Finset.sdiff_subset Ψ₀ →
      ∀ (U : Finset (Site d)) (hU : U ⊆ Λ), Disjoint T U →
      ∃ Ψ : SuperOp d q Λ,
        SuperOpSupportedIn (Λ \ (T ∪ U)) Finset.sdiff_subset Ψ ∧
        superOpHSNorm (Ψ₀ - Ψ) ≤ ∑ z ∈ U.attach, siteCommSeminorm (hU z.2) Ψ₀ := by
    intro T hT Ψ₀ hΨ₀ U
    induction U using Finset.induction_on generalizing T Ψ₀ with
    | empty =>
      intro _ _
      refine ⟨Ψ₀, ?_, ?_⟩
      · exact superOpSupportedIn_congr Finset.sdiff_subset Finset.sdiff_subset (by simp) hΨ₀
      · simp only [sub_self, Finset.attach_empty, Finset.sum_empty]
        exact superOpHSNorm_le_of_bound 0 le_rfl fun _ => by simp [hsNorm_zero]
    | insert x U hxU ih =>
      intro hU hDisj
      have hxΛ : x ∈ Λ := hU (Finset.mem_insert_self x U)
      have hUsub : U ⊆ Λ := fun z hz => hU (Finset.mem_insert_of_mem hz)
      let Ψ₁ : SuperOp d q Λ := siteSuperTwirl hxΛ Ψ₀
      have hΨ₁_supp : SuperOpSupportedIn (Λ \ insert x T) Finset.sdiff_subset Ψ₁ := by
        have h1 := superOpSupportedIn_siteSuperTwirl_of_supportedIn Finset.sdiff_subset hxΛ hΨ₀
        have heq : (Λ \ T) \ {x} = Λ \ insert x T := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]
          tauto
        exact superOpSupportedIn_congr (Finset.sdiff_subset.trans Finset.sdiff_subset)
          Finset.sdiff_subset heq h1
      have hT'sub : insert x T ⊆ Λ := Finset.insert_subset_iff.mpr ⟨hxΛ, hT⟩
      have hDisj' : Disjoint (insert x T) U :=
        Finset.disjoint_insert_left.mpr ⟨hxU, (Finset.disjoint_insert_right.mp hDisj).2⟩
      obtain ⟨Ψ, hΨ_supp, hΨ_err⟩ := ih (insert x T) hT'sub Ψ₁ hΨ₁_supp hUsub hDisj'
      have hunion_eq : insert x T ∪ U = T ∪ insert x U := by
        ext z; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      refine ⟨Ψ, ?_, ?_⟩
      · exact superOpSupportedIn_congr Finset.sdiff_subset Finset.sdiff_subset
          (by rw [hunion_eq]) hΨ_supp
      · have hstep1 : superOpHSNorm (Ψ₀ - Ψ₁) ≤ siteCommSeminorm hxΛ Ψ₀ :=
          superOpHSNorm_sub_siteSuperTwirl_le hxΛ Ψ₀
        have hstep2 : ∑ z ∈ U.attach, siteCommSeminorm (hUsub z.2) Ψ₁ ≤
            ∑ z ∈ U.attach, siteCommSeminorm (hUsub z.2) Ψ₀ := by
          apply Finset.sum_le_sum; intro z _
          have hxz : x ≠ z.1 := fun h => hxU (h ▸ z.2)
          exact siteCommSeminorm_siteSuperTwirl_le hxΛ (hUsub z.2) hxz Ψ₀
        have hsum_ins : ∑ z ∈ (insert x U).attach, siteCommSeminorm (hU z.2) Ψ₀ =
            siteCommSeminorm hxΛ Ψ₀ + ∑ z ∈ U.attach, siteCommSeminorm (hUsub z.2) Ψ₀ := by
          let f : Site d → ℝ := fun z => if hz : z ∈ Λ then siteCommSeminorm hz Ψ₀ else 0
          have hL : ∑ z ∈ (insert x U).attach, siteCommSeminorm (hU z.2) Ψ₀ =
              ∑ z ∈ insert x U, f z := by
            rw [← Finset.sum_attach (s := insert x U) (f := f)]
            apply Finset.sum_congr rfl; intro z _; dsimp only [f]; rw [dif_pos (hU z.2)]
          have hR : ∑ z ∈ U.attach, siteCommSeminorm (hUsub z.2) Ψ₀ = ∑ z ∈ U, f z := by
            rw [← Finset.sum_attach (s := U) (f := f)]
            apply Finset.sum_congr rfl; intro z _; dsimp only [f]; rw [dif_pos (hUsub z.2)]
          rw [hL, hR, Finset.sum_insert hxU]; dsimp only [f]; rw [dif_pos hxΛ]
        have htri : Ψ₀ - Ψ = (Ψ₀ - Ψ₁) + (Ψ₁ - Ψ) := by abel
        calc superOpHSNorm (Ψ₀ - Ψ)
            ≤ superOpHSNorm (Ψ₀ - Ψ₁) + superOpHSNorm (Ψ₁ - Ψ) := by
              rw [htri]; exact superOpHSNorm_add_le _ _
          _ ≤ siteCommSeminorm hxΛ Ψ₀ + ∑ z ∈ U.attach, siteCommSeminorm (hUsub z.2) Ψ₁ :=
              add_le_add hstep1 hΨ_err
          _ ≤ siteCommSeminorm hxΛ Ψ₀ + ∑ z ∈ U.attach, siteCommSeminorm (hUsub z.2) Ψ₀ :=
              add_le_add le_rfl hstep2
          _ = ∑ z ∈ (insert x U).attach, siteCommSeminorm (hU z.2) Ψ₀ := hsum_ins.symm
  -- Apply `hgen` with `T = ∅` and `U = Λ \ S`!
  have hΦ_all_Λ : SuperOpSupportedIn Λ (Finset.Subset.refl Λ) Φ := by
    refine ⟨Φ, fun A B => ?_⟩
    have hBscalar : embedOp (Finset.sdiff_subset (s := Λ) (t := Λ)) B =
        (B (fun x => absurd (Finset.mem_sdiff.mp x.2).1 (Finset.mem_sdiff.mp x.2).2)
           (fun x => absurd (Finset.mem_sdiff.mp x.2).1 (Finset.mem_sdiff.mp x.2).2)) • (1 : Op d q Λ) := by
      ext i j
      simp only [embedOp, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        rw [if_pos (fun _ _ => rfl), if_pos rfl, mul_one]
        congr 1 <;> funext x <;> exact absurd (Finset.mem_sdiff.mp x.2).1 (Finset.mem_sdiff.mp x.2).2
      · rw [if_neg hij, mul_zero]
        have hnot : ¬ ∀ k : Λ, k.1 ∉ Λ \ Λ → i k = j k := fun h =>
          hij (funext fun k => h k (by simp))
        rw [if_neg hnot]
    have hAeq : ∀ M : Op d q Λ, embedOp (Finset.Subset.refl Λ) M = M := fun M => by
      ext i j; simp [embedOp]
    rw [hAeq A, hAeq (Φ A), hBscalar, Matrix.mul_smul, Matrix.mul_one, map_smul, Matrix.mul_smul,
      Matrix.mul_one]
  have hΦ_all : SuperOpSupportedIn (Λ \ ∅) Finset.sdiff_subset Φ :=
    superOpSupportedIn_congr (Finset.Subset.refl Λ) Finset.sdiff_subset Finset.sdiff_empty.symm hΦ_all_Λ
  obtain ⟨Ψ, hΨ_supp, hΨ_err⟩ := hgen ∅ (Finset.empty_subset Λ) Φ hΦ_all (Λ \ S) Finset.sdiff_subset
    (Finset.disjoint_empty_left _)
  have hS_eq : Λ \ (∅ ∪ (Λ \ S)) = S := by
    ext z; simp only [Finset.mem_sdiff, Finset.empty_union]
    exact ⟨fun ⟨hzΛ, hnot⟩ => by by_contra hzS; exact hnot ⟨hzΛ, hzS⟩,
           fun hzS => ⟨hS hzS, fun h => h.2 hzS⟩⟩
  exact ⟨Ψ, superOpSupportedIn_congr Finset.sdiff_subset hS hS_eq hΨ_supp, hΨ_err⟩

/-- Every doubled unitary `Vr` supported on `B ⊆ Λ` has a doubled-unitary inverse `VrInv`
supported on `B` (`Vr.comp VrInv = id` and `VrInv.comp Vr = id`)! -/
theorem exists_inv_of_isDoubledUnitary_supportedIn {d q : ℕ} {B Λ : Finset (Site d)} (hB : B ⊆ Λ)
    {Vr : SuperOp d q Λ} (hVr_u : IsDoubledUnitary Vr) (hVr_s : SuperOpSupportedIn B hB Vr) :
    ∃ VrInv : SuperOp d q Λ, IsDoubledUnitary VrInv ∧ SuperOpSupportedIn B hB VrInv ∧
      Vr.comp VrInv = LinearMap.id ∧ VrInv.comp Vr = LinearMap.id := by
  obtain ⟨Φ₀, hΦ₀⟩ := hVr_s
  -- `Φ₀` is injective on `Op d q B` (since `Vr` is isometric and `embedOp hB` is injective/scaled-isometric!)
  have hΦ₀_inj : Function.Injective Φ₀ := by
    intro X₁ X₂ hEq
    have h1 : Vr (embedOp hB (X₁ - X₂)) = 0 := by
      have hmul : embedOp hB (X₁ - X₂) = embedOp hB (X₁ - X₂) * embedOp Finset.sdiff_subset (1 : Op d q (Λ \ B)) := by
        rw [embedOp_one, Matrix.mul_one]
      rw [hmul, hΦ₀, map_sub, hEq, sub_self, embedOp_zero, Matrix.zero_mul]
    have hnorm : hsNorm (embedOp hB (X₁ - X₂)) = 0 := by
      rw [← hsNorm_isDoubledUnitary hVr_u, h1, hsNorm_zero]
    have hzero : embedOp hB (X₁ - X₂) = 0 := hsNorm_eq_zero_iff_mat.mp hnorm
    -- `embedOp hB` is injective since `Config d q (Λ \ B)` is nonempty!
    haveI : Nonempty (Config d q (Λ \ B)) := ⟨fun _ => ⟨0, by positivity⟩⟩
    obtain ⟨c₀⟩ := ‹Nonempty (Config d q (Λ \ B))›
    have hsub0 : X₁ - X₂ = 0 := by
      ext a b
      have hij := congrFun (congrFun hzero (mergeConfig a c₀)) (mergeConfig b c₀)
      simp only [embedOp, Matrix.of_apply, Matrix.zero_apply] at hij
      have hout : ∀ i : Λ, i.1 ∉ B → mergeConfig a c₀ i = mergeConfig b c₀ i := fun i hi => by
        simp [mergeConfig, hi]
      rw [if_pos hout] at hij
      have ha : (fun x : B => mergeConfig a c₀ ⟨x.1, hB x.2⟩) = a := by funext x; simp [mergeConfig, x.2]
      have hb : (fun x : B => mergeConfig b c₀ ⟨x.1, hB x.2⟩) = b := by funext x; simp [mergeConfig, x.2]
      rwa [ha, hb] at hij
    exact sub_eq_zero.mp hsub0
  let e₀ : Op d q B ≃ₗ[ℂ] Op d q B := LinearEquiv.ofInjectiveEndo Φ₀ hΦ₀_inj
  let VrInv : SuperOp d q Λ :=
    { toFun := fun M =>
        ∑ a : Config d q Λ, ∑ b : Config d q Λ, M a b •
          (embedOp hB (e₀.symm (matUnit (fun x : B => a ⟨x.1, hB x.2⟩) (fun x : B => b ⟨x.1, hB x.2⟩))) *
           embedOp Finset.sdiff_subset
             (matUnit (fun y : ↥(Λ \ B) => a ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)
               (fun y : ↥(Λ \ B) => b ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)))
      map_add' := fun M₁ M₂ => by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c M => by
        simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, ← Finset.smul_sum] }
  have hVrInv_s : ∀ (A : Op d q B) (C : Op d q (Λ \ B)),
      VrInv (embedOp hB A * embedOp Finset.sdiff_subset C) =
      embedOp hB (e₀.symm A) * embedOp Finset.sdiff_subset C := by
    intro A C
    have hunit : ∀ (a b : Config d q B) (c d' : Config d q (Λ \ B)),
        VrInv (embedOp hB (matUnit a b) * embedOp Finset.sdiff_subset (matUnit c d')) =
        embedOp hB (e₀.symm (matUnit a b)) * embedOp Finset.sdiff_subset (matUnit c d') := by
      intro a b c d'
      have h1 : (fun x : B => mergeConfig a c ⟨x.1, hB x.2⟩) = a := by
        funext x; simp [mergeConfig, x.2]
      have h2 : (fun x : B => mergeConfig b d' ⟨x.1, hB x.2⟩) = b := by
        funext x; simp [mergeConfig, x.2]
      have h3 : (fun y : ↥(Λ \ B) => mergeConfig a c ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) = c := by
        funext y; simp [mergeConfig, (Finset.mem_sdiff.mp y.2).2]
      have h4 : (fun y : ↥(Λ \ B) => mergeConfig b d' ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) = d' := by
        funext y; simp [mergeConfig, (Finset.mem_sdiff.mp y.2).2]
      have hfac : embedOp hB (matUnit a b) * embedOp Finset.sdiff_subset (matUnit c d') =
          matUnit (mergeConfig a c) (mergeConfig b d') := by
        rw [matUnit_factor hB (mergeConfig a c) (mergeConfig b d'), h1, h2, h3, h4]
      rw [hfac]
      simp only [VrInv, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single (mergeConfig a c)]
      · rw [Finset.sum_eq_single (mergeConfig b d')]
        · simp only [matUnit, Matrix.of_apply, and_self, ↓reduceIte, one_smul]
          rw [h1, h2, h3, h4]
        · intro b' _ hb'; simp [matUnit, hb']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a' _ ha'
        apply Finset.sum_eq_zero; intro b' _; simp [matUnit, ha']
      · intro h; exact absurd (Finset.mem_univ _) h
    let embB : Op d q B →ₗ[ℂ] Op d q Λ :=
      { toFun := embedOp hB, map_add' := embedOp_add hB, map_smul' := embedOp_smul hB }
    let embC : Op d q (Λ \ B) →ₗ[ℂ] Op d q Λ :=
      { toFun := embedOp Finset.sdiff_subset, map_add' := embedOp_add _, map_smul' := embedOp_smul _ }
    have hAunit : ∀ (a b : Config d q B),
        VrInv (embB (matUnit a b) * embC C) = embB (e₀.symm (matUnit a b)) * embC C := by
      intro a b
      rw [matrix_eq_sum_matUnit C]
      rw [map_sum, Matrix.mul_sum, map_sum, Matrix.mul_sum]
      apply Finset.sum_congr rfl; intro c _
      rw [map_sum, Matrix.mul_sum, map_sum, Matrix.mul_sum]
      apply Finset.sum_congr rfl; intro d' _
      rw [map_smul, Matrix.mul_smul, map_smul, Matrix.mul_smul]
      exact congrArg (C c d' • ·) (hunit a b c d')
    change VrInv (embB A * embC C) = embB (e₀.symm A) * embC C
    rw [matrix_eq_sum_matUnit A]
    rw [map_sum, Finset.sum_mul, map_sum, map_sum, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    rw [map_sum, Finset.sum_mul, map_sum, map_sum, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro b _
    rw [map_smul, Matrix.smul_mul, map_smul, map_smul, map_smul, Matrix.smul_mul]
    exact congrArg (A a b • ·) (hAunit a b)
  have hcomp1 : Vr.comp VrInv = LinearMap.id := by
    apply LinearMap.ext; intro M
    change Vr (VrInv M) = M
    conv_lhs => rw [matrix_eq_sum_matUnit M]
    conv_rhs => rw [matrix_eq_sum_matUnit M]
    simp only [map_sum, map_smul]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    congr 1
    rw [matUnit_factor hB a b, hVrInv_s, hΦ₀]
    change embedOp hB (e₀ (e₀.symm _)) * _ = _
    rw [e₀.apply_symm_apply]
  have hcomp2 : VrInv.comp Vr = LinearMap.id := by
    apply LinearMap.ext; intro M
    change VrInv (Vr M) = M
    conv_lhs => rw [matrix_eq_sum_matUnit M]
    conv_rhs => rw [matrix_eq_sum_matUnit M]
    simp only [map_sum, map_smul]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    congr 1
    rw [matUnit_factor hB a b, hΦ₀, hVrInv_s]
    change embedOp hB (e₀.symm (e₀ _)) * _ = _
    rw [e₀.symm_apply_apply]
  have hVrInv_u : IsDoubledUnitary VrInv := fun X Y => by
    have h1 := hVr_u (VrInv X) (VrInv Y)
    have hx : Vr (VrInv X) = X := by
      have := LinearMap.congr_fun hcomp1 X; simpa using this
    have hy : Vr (VrInv Y) = Y := by
      have := LinearMap.congr_fun hcomp1 Y; simpa using this
    rw [hx, hy] at h1
    exact h1.symm
  exact ⟨VrInv, hVrInv_u, ⟨e₀.symm.toLinearMap, hVrInv_s⟩, hcomp1, hcomp2⟩

end SiteSuperTwirl

end QuantumThermalization
