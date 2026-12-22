-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Core.FactPackages
public import QuantumThermalization.Proofs.Theorem72
import QuantumThermalization.Proofs.LatticeCore
import QuantumThermalization.Proofs.SpinAlgebraProps
import QuantumThermalization.Proofs.GibbsBounds
import QuantumThermalization.Proofs.MatrixTraceProps
import QuantumThermalization.Proofs.PauliTwirl
import QuantumThermalization.Proofs.SitewiseWiring
import QuantumThermalization.Proofs.SuperOpNorms
import QuantumThermalization.Proofs.SuperTwirl
import QuantumThermalization.Proofs.Lemma31
import QuantumThermalization.Proofs.Theorem33
import QuantumThermalization.Proofs.Prop63

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Theorem 7.2 Sections 7–8 (Uniform Tensor-Power L² LSI and MLSI from Section 6)

Proves `thm_7_2_uniform_tensor_l2_lsi_and_mlsi_from_sec6`, yielding
`HasUniformTensorL2LSI Fam ∧ HasUniformMLSI Fam` from three premises: the statement of Theorem 3.3
(`hThm33_in`), Part (1) of Proposition 4.2 (`hProp42_in`) and the second-transport local generator of Section 6
(`hSec6`). `Proofs/PaperResults.lean` supplies all three. The proof uses `Theorem72` and `Lemma31`:
1. `restrictInt72F` and partial-insertion telescoping identities;
2. Multi-copy tensor superoperator products (`copyProd`), unitary frame conjugation,
   and `embedCopySuperOp` differentiation / Bochner integral decomposition;
3. Lattice swap bound for ball excitation energies and reduction of the `D = 0`
   base case into the first-transport frame;
4. Color-class suffix sparse transport (`Lemma 3.1`) and step-unitary approximation;
5. Pointwise-in-`s` relative-entropy derivative bound via Appendix C
   (`cdl_lem_c2_c5_decomp`, `cdl_lem_c3_path_deriv`, `cdl_lem_c3_single_pair`,
   `cdl_lem_c6_modular_potential`) + MVT on `Set.Icc 0 1`;
6. Telescoping over sites and copies, base-case assembly, `Proposition 4.2` Part (1),
   and `hasUniformMLSI_of_hasUniformTensorL2LSI`.
-/

@[expose] public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### Section 1: Restricted Interaction and Insertion Telescoping Identities -/

section RestrictAndInsertion

noncomputable def restrictInt72F {d q r₀ : ℕ} {J : ℝ}
    (I : Interaction d q r₀ J) (A : Finset (Site d)) : Interaction d q r₀ J where
  hq := I.hq
  hJ := I.hJ
  term Z := if Z ⊆ A then I.term Z else 0
  term_herm Z := by split_ifs; exact I.term_herm Z; exact Matrix.isHermitian_zero
  term_empty := by simp [I.term_empty]
  term_range Z hZ := by split_ifs; exact I.term_range Z hZ; rfl
  strength_bound Λ x := by
    refine le_trans (Finset.sum_le_sum fun Z _ => ?_) (I.strength_bound Λ x)
    split_ifs
    · exact le_rfl
    · change ‖(0 : Op d q Z)‖ ≤ opNorm (I.term Z); rw [norm_zero]; exact opNorm_nonneg _

private lemma inducedHam_restrictInt72F_empty {d q r₀ : ℕ} {J : ℝ}
    (I : Interaction d q r₀ J) (Λ : Finset (Site d)) :
    inducedHam (restrictInt72F I ∅) Λ = 0 := by
  unfold inducedHam
  apply Finset.sum_eq_zero
  intro Z _
  dsimp only [restrictInt72F]
  split_ifs with hZ
  · have hZe : Z.1 = ∅ := Finset.subset_empty.mp hZ
    have ht : I.term Z.1 = 0 := by rw [hZe]; exact I.term_empty
    rw [ht, embedOp_zero]
  · rw [embedOp_zero]

private lemma inducedHam_restrictInt72F_self {d q r₀ : ℕ} {J : ℝ}
    (I : Interaction d q r₀ J) (Λ : Finset (Site d)) :
    inducedHam (restrictInt72F I Λ) Λ = inducedHam I Λ := by
  unfold inducedHam
  apply Finset.sum_congr rfl
  intro Z _
  have hZ : Z.1 ⊆ Λ := Finset.mem_powerset.mp Z.2
  dsimp only [restrictInt72F]
  simp only [hZ, ↓reduceIte]

private lemma partialInsertionHam_one_72f {d q r₀ : ℕ} {J : ℝ}
    (I : Interaction d q r₀ J) (Λ : Finset (Site d)) (z : Site d) :
    partialInsertionHam I Λ z 1 = inducedHam I Λ := by
  unfold partialInsertionHam
  simp

private lemma partialInsertionHam_restrictInt72F_zero {d q r₀ : ℕ} {J : ℝ}
    (I : Interaction d q r₀ J) (Λ A : Finset (Site d)) (z : Site d) :
    partialInsertionHam (restrictInt72F I A) Λ z 0 =
      inducedHam (restrictInt72F I (A.erase z)) Λ := by
  unfold partialInsertionHam inducedHam incidentTerms
  simp only [sub_zero, Complex.ofReal_one, one_smul]
  have h1 :
      (∑ Z ∈ Λ.powerset.attach,
          embedOp (Finset.mem_powerset.mp Z.2) ((restrictInt72F I A).term Z.1)) =
      ∑ Z ∈ Λ.powerset,
        if hZ : Z ⊆ Λ then embedOp hZ ((restrictInt72F I A).term Z) else 0 := by
    rw [← Finset.sum_attach (s := Λ.powerset)]
    apply Finset.sum_congr rfl; intro Z _
    simp only [Finset.mem_powerset.mp Z.2, ↓reduceDIte]
  have h2 :
      (∑ Z ∈ (Λ.powerset.filter (fun Z => z ∈ Z)).attach,
          embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1)
            ((restrictInt72F I A).term Z.1)) =
      ∑ Z ∈ Λ.powerset.filter (fun Z => z ∈ Z),
        if hZ : Z ⊆ Λ then embedOp hZ ((restrictInt72F I A).term Z) else 0 := by
    rw [← Finset.sum_attach (s := Λ.powerset.filter (fun Z => z ∈ Z))]
    apply Finset.sum_congr rfl; intro Z _
    simp only [Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1, ↓reduceDIte]
  have h3 :
      (∑ Z ∈ Λ.powerset.attach,
          embedOp (Finset.mem_powerset.mp Z.2) ((restrictInt72F I (A.erase z)).term Z.1)) =
      ∑ Z ∈ Λ.powerset,
        if hZ : Z ⊆ Λ then embedOp hZ ((restrictInt72F I (A.erase z)).term Z) else 0 := by
    rw [← Finset.sum_attach (s := Λ.powerset)]
    apply Finset.sum_congr rfl; intro Z _
    simp only [Finset.mem_powerset.mp Z.2, ↓reduceDIte]
  rw [h1, h2, h3, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro Z hZmem
  have hZ : Z ⊆ Λ := Finset.mem_powerset.mp hZmem
  simp only [hZ, ↓reduceDIte]
  by_cases hz : z ∈ Z
  · simp only [hz, ↓reduceIte, sub_self]
    have hnot : ¬ Z ⊆ A.erase z := fun h => (Finset.mem_erase.mp (h hz)).1 rfl
    dsimp only [restrictInt72F]
    simp only [hnot, ↓reduceIte, embedOp_zero]
  · simp only [hz, ↓reduceIte, sub_zero]
    dsimp only [restrictInt72F]
    have hiff : Z ⊆ A ↔ Z ⊆ A.erase z := by
      constructor
      · intro h u hu
        exact Finset.mem_erase.mpr ⟨fun heq => hz (heq ▸ hu), h hu⟩
      · intro h u hu
        exact Finset.erase_subset z A (h hu)
    by_cases hZA : Z ⊆ A
    · simp only [hZA, hiff.mp hZA, ↓reduceIte]
    · have hZA' : ¬ Z ⊆ A.erase z := fun h => hZA (hiff.mpr h)
      simp only [hZA, hZA', ↓reduceIte]

end RestrictAndInsertion

/-! ### Section 2: Multi-Copy Products, Frame Conjugation, and `embedCopySuperOp` Calculus -/

section CopyProdAndCalculus

private def copyProdList {m d q : ℕ} {Λ : Finset (Site d)}
    (L : List (Fin m)) (F : Fin m → SuperOp d q Λ) : TensorSuperOp m d q Λ :=
  L.foldl (fun acc c => (embedCopySuperOp c (F c)).comp acc) LinearMap.id

private def copyProd {m d q : ℕ} {Λ : Finset (Site d)}
    (F : Fin m → SuperOp d q Λ) : TensorSuperOp m d q Λ :=
  copyProdList (List.finRange m) F

private lemma copyProdList_nil {m d q : ℕ} {Λ : Finset (Site d)} (F : Fin m → SuperOp d q Λ) :
    copyProdList (Λ := Λ) [] F = LinearMap.id := rfl

private lemma copyProdList_append_singleton {m d q : ℕ} {Λ : Finset (Site d)}
    (L : List (Fin m)) (c : Fin m) (F : Fin m → SuperOp d q Λ) :
    copyProdList (Λ := Λ) (L ++ [c]) F = (embedCopySuperOp c (F c)).comp (copyProdList L F) := by
  simp [copyProdList, List.foldl_append]

private lemma copyProdList_id {m d q : ℕ} {Λ : Finset (Site d)} (L : List (Fin m)) :
    copyProdList (m := m) (d := d) (q := q) (Λ := Λ) L (fun _ => LinearMap.id) = LinearMap.id := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton rest c ih =>
    rw [copyProdList_append_singleton, ih, embedCopySuperOp_id, LinearMap.id_comp]

private lemma copyProd_id {m d q : ℕ} {Λ : Finset (Site d)} :
    copyProd (m := m) (d := d) (q := q) (Λ := Λ) (fun _ => LinearMap.id) = LinearMap.id :=
  copyProdList_id _

private lemma copyProdList_isDoubledUnitary {m d q : ℕ} {Λ : Finset (Site d)}
    (L : List (Fin m)) (F : Fin m → SuperOp d q Λ)
    (hF : ∀ c ∈ L, IsDoubledUnitary (F c)) :
    IsDoubledUnitary (copyProdList L F) := by
  induction L using List.reverseRecOn with
  | nil => intro X Y; rfl
  | append_singleton rest c ih =>
    rw [copyProdList_append_singleton]
    have hrest := ih fun c' hc' => hF c' (List.mem_append_left _ hc')
    have hc := embedCopySuperOp_isDoubledUnitary (m := m) c
      (hF c (List.mem_append_right _ (List.mem_singleton_self c)))
    intro X Y
    simp only [LinearMap.comp_apply]
    rw [hc, hrest]

private lemma copyProd_isDoubledUnitary {m d q : ℕ} {Λ : Finset (Site d)}
    (F : Fin m → SuperOp d q Λ) (hF : ∀ c, IsDoubledUnitary (F c)) :
    IsDoubledUnitary (copyProd F) :=
  copyProdList_isDoubledUnitary _ F (fun c _ => hF c)

private lemma copyProdList_preservesHermitian {m d q : ℕ} {Λ : Finset (Site d)}
    (L : List (Fin m)) (F : Fin m → SuperOp d q Λ)
    (hF : ∀ c ∈ L, PreservesHermitian (F c)) :
    PreservesHermitian (copyProdList L F) := by
  induction L using List.reverseRecOn with
  | nil => intro X; rfl
  | append_singleton rest c ih =>
    rw [copyProdList_append_singleton]
    have hrest := ih fun c' hc' => hF c' (List.mem_append_left _ hc')
    have hc := embedCopySuperOp_preservesHermitian (m := m) c
      (hF c (List.mem_append_right _ (List.mem_singleton_self c)))
    intro X
    simp only [LinearMap.comp_apply]
    rw [hrest, hc]

private lemma copyProd_preservesHermitian {m d q : ℕ} {Λ : Finset (Site d)}
    (F : Fin m → SuperOp d q Λ) (hF : ∀ c, PreservesHermitian (F c)) :
    PreservesHermitian (copyProd F) :=
  copyProdList_preservesHermitian _ F (fun c _ => hF c)

private lemma copyProdList_comm_embedCopySuperOp {m d q : ℕ} {Λ : Finset (Site d)}
    (L : List (Fin m)) (F : Fin m → SuperOp d q Λ) (c : Fin m) (hc : c ∉ L) (Φ : SuperOp d q Λ) :
    (copyProdList L F).comp (embedCopySuperOp c Φ) =
      (embedCopySuperOp c Φ).comp (copyProdList L F) := by
  induction L using List.reverseRecOn with
  | nil => simp [copyProdList]
  | append_singleton rest a ih =>
    rw [copyProdList_append_singleton]
    have hca : c ≠ a := fun heq => hc (by simp [heq])
    have hc_rest : c ∉ rest := fun h => hc (List.mem_append_left _ h)
    calc ((embedCopySuperOp a (F a)).comp (copyProdList rest F)).comp (embedCopySuperOp c Φ)
        = (embedCopySuperOp a (F a)).comp ((copyProdList rest F).comp (embedCopySuperOp c Φ)) := rfl
      _ = (embedCopySuperOp a (F a)).comp ((embedCopySuperOp c Φ).comp (copyProdList rest F)) := by
          rw [ih hc_rest]
      _ = ((embedCopySuperOp a (F a)).comp (embedCopySuperOp c Φ)).comp (copyProdList rest F) := rfl
      _ = ((embedCopySuperOp c Φ).comp (embedCopySuperOp a (F a))).comp (copyProdList rest F) := by
          rw [embedCopySuperOp_comm_of_ne hca.symm]
      _ = (embedCopySuperOp c Φ).comp ((embedCopySuperOp a (F a)).comp (copyProdList rest F)) := rfl

private lemma copyProdList_comp {m d q : ℕ} {Λ : Finset (Site d)}
    (L : List (Fin m)) (hnd : L.Nodup) (F G : Fin m → SuperOp d q Λ) :
    copyProdList L (fun c => (F c).comp (G c)) =
      (copyProdList L F).comp (copyProdList L G) := by
  induction L using List.reverseRecOn with
  | nil => simp [copyProdList]
  | append_singleton rest a ih =>
    have hnd_r : rest.Nodup := (List.nodup_append.mp hnd).1
    have ha_not : a ∉ rest := fun h => (List.nodup_append.mp hnd).2.2 a h a (List.mem_singleton_self a) rfl
    rw [copyProdList_append_singleton, copyProdList_append_singleton, copyProdList_append_singleton,
      ih hnd_r, embedCopySuperOp_comp]
    calc ((embedCopySuperOp a (F a)).comp (embedCopySuperOp a (G a))).comp
            ((copyProdList rest F).comp (copyProdList rest G))
        = (embedCopySuperOp a (F a)).comp
            (((embedCopySuperOp a (G a)).comp (copyProdList rest F)).comp (copyProdList rest G)) := rfl
      _ = (embedCopySuperOp a (F a)).comp
            (((copyProdList rest F).comp (embedCopySuperOp a (G a))).comp (copyProdList rest G)) := by
          rw [← copyProdList_comm_embedCopySuperOp rest F a ha_not (G a)]
      _ = ((embedCopySuperOp a (F a)).comp (copyProdList rest F)).comp
            ((embedCopySuperOp a (G a)).comp (copyProdList rest G)) := rfl

private lemma copyProd_comp {m d q : ℕ} {Λ : Finset (Site d)}
    (F G : Fin m → SuperOp d q Λ) :
    copyProd (Λ := Λ) (fun c => (F c).comp (G c)) = (copyProd F).comp (copyProd G) :=
  copyProdList_comp (List.finRange m) (List.nodup_finRange m) F G

private lemma copyProdList_update_eq {m d q : ℕ} {Λ : Finset (Site d)}
    (L : List (Fin m)) (hnd : L.Nodup) (c : Fin m) (hc : c ∈ L)
    (F : Fin m → SuperOp d q Λ) (Φ : SuperOp d q Λ) :
    copyProdList L (Function.update F c Φ) =
      (embedCopySuperOp c Φ).comp (copyProdList L (Function.update F c LinearMap.id)) := by
  induction L using List.reverseRecOn with
  | nil => exact absurd hc (by simp)
  | append_singleton rest a ih =>
    have hnd_r : rest.Nodup := (List.nodup_append.mp hnd).1
    have ha_not : a ∉ rest := fun h => (List.nodup_append.mp hnd).2.2 a h a (List.mem_singleton_self a) rfl
    rw [copyProdList_append_singleton, copyProdList_append_singleton]
    by_cases hca : a = c
    · subst hca
      simp only [Function.update_self, embedCopySuperOp_id, LinearMap.id_comp]
      have hcongr : ∀ (K : List (Fin m)), a ∉ K →
          copyProdList K (Function.update F a Φ) = copyProdList K (Function.update F a LinearMap.id) := by
        intro K; induction K using List.reverseRecOn with
        | nil => intro _; rfl
        | append_singleton r b ihr =>
          intro haK
          have hba : b ≠ a := fun heq => haK (by simp [heq])
          rw [copyProdList_append_singleton, copyProdList_append_singleton,
            Function.update_of_ne hba, Function.update_of_ne hba,
            ihr (fun h => haK (List.mem_append_left _ h))]
      rw [hcongr rest ha_not]
    · have hc_rest : c ∈ rest := by
        rcases List.mem_append.mp hc with h | h
        · exact h
        · exact absurd (List.mem_singleton.mp h).symm hca
      rw [Function.update_of_ne hca, Function.update_of_ne hca, ih hnd_r hc_rest]
      calc (embedCopySuperOp a (F a)).comp
              ((embedCopySuperOp c Φ).comp (copyProdList rest (Function.update F c LinearMap.id)))
          = ((embedCopySuperOp a (F a)).comp (embedCopySuperOp c Φ)).comp
              (copyProdList rest (Function.update F c LinearMap.id)) := rfl
        _ = ((embedCopySuperOp c Φ).comp (embedCopySuperOp a (F a))).comp
              (copyProdList rest (Function.update F c LinearMap.id)) := by
            rw [embedCopySuperOp_comm_of_ne hca]
        _ = (embedCopySuperOp c Φ).comp
              ((embedCopySuperOp a (F a)).comp (copyProdList rest (Function.update F c LinearMap.id))) := rfl

private lemma copyProd_update_eq {m d q : ℕ} {Λ : Finset (Site d)}
    (c : Fin m) (F : Fin m → SuperOp d q Λ) (Φ : SuperOp d q Λ) :
    copyProd (Λ := Λ) (Function.update F c Φ) =
      (embedCopySuperOp c Φ).comp (copyProd (Function.update F c LinearMap.id)) :=
  copyProdList_update_eq (List.finRange m) (List.nodup_finRange m) c (List.mem_finRange c) F Φ

private lemma copyProd_conj_embedCopySuperOp {m d q : ℕ} {Λ : Finset (Site d)}
    (c : Fin m) (F Finv : Fin m → SuperOp d q Λ)
    (hinv : ∀ c', (F c').comp (Finv c') = LinearMap.id) (Φ : SuperOp d q Λ) :
    (copyProd F).comp ((embedCopySuperOp c Φ).comp (copyProd Finv)) =
      embedCopySuperOp c ((F c).comp (Φ.comp (Finv c))) := by
  have h1 : copyProd F = (embedCopySuperOp c (F c)).comp (copyProd (Function.update F c LinearMap.id)) := by
    have := copyProd_update_eq c F (F c)
    simpa [Function.update_eq_self] using this
  have h2 : copyProd Finv = (embedCopySuperOp c (Finv c)).comp (copyProd (Function.update Finv c LinearMap.id)) := by
    have := copyProd_update_eq c Finv (Finv c)
    simpa [Function.update_eq_self] using this
  have hcomm : ∀ (G : Fin m → SuperOp d q Λ) (Ψ : SuperOp d q Λ),
      (copyProd (Function.update G c LinearMap.id)).comp (embedCopySuperOp c Ψ) =
        (embedCopySuperOp c Ψ).comp (copyProd (Function.update G c LinearMap.id)) := by
    intro G Ψ
    have hgen : ∀ (L : List (Fin m)),
        (copyProdList L (Function.update G c LinearMap.id)).comp (embedCopySuperOp c Ψ) =
          (embedCopySuperOp c Ψ).comp (copyProdList L (Function.update G c LinearMap.id)) := by
      intro L; induction L using List.reverseRecOn with
      | nil => simp [copyProdList]
      | append_singleton rest a ih =>
        rw [copyProdList_append_singleton]
        by_cases hac : a = c
        · subst hac
          simp only [Function.update_self, embedCopySuperOp_id, LinearMap.id_comp]
          exact ih
        · rw [Function.update_of_ne hac]
          calc ((embedCopySuperOp a (G a)).comp (copyProdList rest (Function.update G c LinearMap.id))).comp
                  (embedCopySuperOp c Ψ)
              = (embedCopySuperOp a (G a)).comp
                  ((copyProdList rest (Function.update G c LinearMap.id)).comp (embedCopySuperOp c Ψ)) := rfl
            _ = (embedCopySuperOp a (G a)).comp
                  ((embedCopySuperOp c Ψ).comp (copyProdList rest (Function.update G c LinearMap.id))) := by rw [ih]
            _ = ((embedCopySuperOp a (G a)).comp (embedCopySuperOp c Ψ)).comp
                  (copyProdList rest (Function.update G c LinearMap.id)) := rfl
            _ = ((embedCopySuperOp c Ψ).comp (embedCopySuperOp a (G a))).comp
                  (copyProdList rest (Function.update G c LinearMap.id)) := by
                rw [embedCopySuperOp_comm_of_ne hac]
            _ = (embedCopySuperOp c Ψ).comp
                  ((embedCopySuperOp a (G a)).comp (copyProdList rest (Function.update G c LinearMap.id))) := rfl
    exact hgen (List.finRange m)
  have hcancel : (copyProd (Function.update F c LinearMap.id)).comp
      (copyProd (Function.update Finv c LinearMap.id)) = LinearMap.id := by
    rw [← copyProd_comp]
    have hfun : (fun c' => (Function.update F c LinearMap.id c').comp
        (Function.update Finv c LinearMap.id c')) = fun _ => LinearMap.id := by
      funext c'; by_cases hc' : c' = c
      · subst hc'; simp
      · simp [Function.update_of_ne hc', hinv c']
    rw [hfun, copyProd_id]
  rw [h1, h2]
  calc ((embedCopySuperOp c (F c)).comp (copyProd (Function.update F c LinearMap.id))).comp
          ((embedCopySuperOp c Φ).comp
            ((embedCopySuperOp c (Finv c)).comp (copyProd (Function.update Finv c LinearMap.id))))
      = (embedCopySuperOp c (F c)).comp
          (((copyProd (Function.update F c LinearMap.id)).comp
            (embedCopySuperOp c (Φ.comp (Finv c)))).comp
            (copyProd (Function.update Finv c LinearMap.id))) := by
        rw [embedCopySuperOp_comp]; rfl
    _ = (embedCopySuperOp c (F c)).comp
          (((embedCopySuperOp c (Φ.comp (Finv c))).comp
            (copyProd (Function.update F c LinearMap.id))).comp
            (copyProd (Function.update Finv c LinearMap.id))) := by
        rw [hcomm F (Φ.comp (Finv c))]
    _ = (embedCopySuperOp c (F c)).comp
          ((embedCopySuperOp c (Φ.comp (Finv c))).comp
            ((copyProd (Function.update F c LinearMap.id)).comp
              (copyProd (Function.update Finv c LinearMap.id)))) := rfl
    _ = (embedCopySuperOp c (F c)).comp (embedCopySuperOp c (Φ.comp (Finv c))) := by
        rw [hcancel, LinearMap.comp_id]
    _ = embedCopySuperOp c ((F c).comp (Φ.comp (Finv c))) := by
        rw [← embedCopySuperOp_comp]

private lemma copyProd_congr {m d q : ℕ} {Λ : Finset (Site d)}
    {F G : Fin m → SuperOp d q Λ} (h : ∀ c, F c = G c) :
    copyProd F = copyProd G := by
  have : F = G := funext h; rw [this]

private lemma mat_eq_sum_units_72f {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    M = ∑ a : n, ∑ b : n, M a b • (Matrix.of fun i j => if i = a ∧ j = b then (1 : ℂ) else 0) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hm; exact absurd (Finset.mem_univ j) hm
  · intro a _ ha; apply Finset.sum_eq_zero; intro b _; simp [Ne.symm ha]
  · intro hm; exact absurd (Finset.mem_univ i) hm

private lemma hasDerivWithinAt_embedCopySuperOp {m d q : ℕ} {Λ : Finset (Site d)}
    (c : Fin m) (U : ℝ → SuperOp d q Λ) (G : SuperOp d q Λ) (s₀ : ℝ)
    (hU : ∀ X : Op d q Λ, HasDerivWithinAt (fun t => U t X) (G (U s₀ X)) (Set.Icc (0 : ℝ) 1) s₀)
    (Z : TensorOp m d q Λ) :
    HasDerivWithinAt (fun t => embedCopySuperOp c (U t) Z)
      (embedCopySuperOp c G (embedCopySuperOp c (U s₀) Z)) (Set.Icc (0 : ℝ) 1) s₀ := by
  let E : TensorConfig m d q Λ → TensorConfig m d q Λ → TensorOp m d q Λ :=
    fun a b => Matrix.of fun i j => if i = a ∧ j = b then (1 : ℂ) else 0
  let slice : TensorConfig m d q Λ → TensorConfig m d q Λ → Op d q Λ :=
    fun a b => Matrix.of fun u v => Z (Function.update a c u) (Function.update b c v)
  have hfun : (fun t => embedCopySuperOp c (U t) Z) =
      fun t => ∑ a : TensorConfig m d q Λ, ∑ b : TensorConfig m d q Λ,
        ((U t (slice a b)) (a c) (b c)) • E a b := by
    funext t
    conv_lhs => rw [mat_eq_sum_units_72f (embedCopySuperOp c (U t) Z)]
    rfl
  have hder : embedCopySuperOp c G (embedCopySuperOp c (U s₀) Z) =
      ∑ a : TensorConfig m d q Λ, ∑ b : TensorConfig m d q Λ,
        ((G (U s₀ (slice a b))) (a c) (b c)) • E a b := by
    rw [← LinearMap.comp_apply, ← embedCopySuperOp_comp]
    conv_lhs => rw [mat_eq_sum_units_72f (embedCopySuperOp c (G.comp (U s₀)) Z)]
    rfl
  rw [hfun, hder]
  refine HasDerivWithinAt.fun_sum fun a _ => HasDerivWithinAt.fun_sum fun b _ => ?_
  let eval : Op d q Λ →L[ℂ] ℂ :=
    ({ toFun := fun M => M (a c) (b c)
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Op d q Λ →ₗ[ℂ] ℂ).toContinuousLinearMap
  have hscalar : HasDerivWithinAt (fun t => (U t (slice a b)) (a c) (b c))
      ((G (U s₀ (slice a b))) (a c) (b c)) (Set.Icc (0 : ℝ) 1) s₀ :=
    (eval.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt s₀ (hU (slice a b))
  let smulE : ℂ →L[ℂ] TensorOp m d q Λ :=
    ({ toFun := fun z => z • E a b
       map_add' := fun z₁ z₂ => add_smul z₁ z₂ (E a b)
       map_smul' := fun r z => by simp [smul_smul] } : ℂ →ₗ[ℂ] TensorOp m d q Λ).toContinuousLinearMap
  exact (smulE.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt s₀ hscalar

private lemma embedCopySuperOp_commOp_eq {m d q : ℕ} {Λ : Finset (Site d)}
    (c : Fin m) (W' : Op d q Λ) (Z : TensorOp m d q Λ) :
    embedCopySuperOp c (commOp W') Z = commOp (embedCopy c W') Z := by
  let L_op : SuperOp d q Λ :=
    { toFun := fun X => W' * X * 1
      map_add' := fun A B => by simp [Matrix.mul_add]
      map_smul' := fun r A => by simp }
  let R_op : SuperOp d q Λ :=
    { toFun := fun X => 1 * X * W'
      map_add' := fun A B => by simp [Matrix.add_mul]
      map_smul' := fun r A => by simp }
  have hcomm : commOp W' = L_op - R_op := by
    ext X i j; simp [commOp, L_op, R_op]
  rw [hcomm, embedCopySuperOp_sub, LinearMap.sub_apply,
    embedCopySuperOp_lrMul c W' 1 Z, embedCopySuperOp_lrMul c 1 W' Z,
    embedCopy_one, Matrix.mul_one, Matrix.one_mul]
  rfl

private lemma embedCopySuperOp_decomp_eq {m d q : ℕ} {Λ : Finset (Site d)}
    (c : Fin m) (G : SuperOp d q Λ) (W' : Op d q Λ) (K : ℕ)
    (V C : Site d → Fin K → ℝ → Op d q Λ)
    (hG : ∀ X : Op d q Λ, G X = commOp W' X +
      ∑ y ∈ Λ, ∑ j : Fin K, ∫ ω : ℝ, (V y j ω * X * C y j ω - C y j ω * X * V y j ω))
    (hInt1 : ∀ y ∈ Λ, ∀ j (X : Op d q Λ), MeasureTheory.Integrable
      (fun ω : ℝ => V y j ω * X * C y j ω - C y j ω * X * V y j ω))
    (hInt2 : ∀ y ∈ Λ, ∀ j (Z : TensorOp m d q Λ), MeasureTheory.Integrable
      (fun ω : ℝ => embedCopy c (V y j ω) * Z * embedCopy c (C y j ω) -
        embedCopy c (C y j ω) * Z * embedCopy c (V y j ω)))
    (Z : TensorOp m d q Λ) :
    embedCopySuperOp c G Z =
      commOp (embedCopy c W') Z +
      ∑ y ∈ Λ, ∑ j : Fin K, ∫ ω : ℝ,
        (embedCopy c (V y j ω) * Z * embedCopy c (C y j ω) -
         embedCopy c (C y j ω) * Z * embedCopy c (V y j ω)) := by
  ext a b
  let slice : Op d q Λ := Matrix.of fun u v => Z (Function.update a c u) (Function.update b c v)
  let evalSmall : Op d q Λ →L[ℂ] ℂ :=
    ({ toFun := fun M => M (a c) (b c)
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Op d q Λ →ₗ[ℂ] ℂ).toContinuousLinearMap
  let evalBig : TensorOp m d q Λ →L[ℂ] ℂ :=
    ({ toFun := fun M => M a b
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : TensorOp m d q Λ →ₗ[ℂ] ℂ).toContinuousLinearMap
  change (G slice) (a c) (b c) =
    (commOp (embedCopy c W') Z +
      ∑ y ∈ Λ, ∑ j : Fin K, ∫ ω : ℝ,
        (embedCopy c (V y j ω) * Z * embedCopy c (C y j ω) -
         embedCopy c (C y j ω) * Z * embedCopy c (V y j ω))) a b
  rw [hG slice]
  simp only [Matrix.add_apply, Matrix.sum_apply]
  congr 1
  · exact congrFun (congrFun (embedCopySuperOp_commOp_eq c W' Z) a) b
  · apply Finset.sum_congr rfl; intro y hy
    apply Finset.sum_congr rfl; intro j _
    change evalSmall (∫ ω : ℝ, (V y j ω * slice * C y j ω - C y j ω * slice * V y j ω)) =
      evalBig (∫ ω : ℝ, (embedCopy c (V y j ω) * Z * embedCopy c (C y j ω) -
        embedCopy c (C y j ω) * Z * embedCopy c (V y j ω)))
    rw [← evalSmall.integral_comp_comm (hInt1 y hy j slice),
      ← evalBig.integral_comp_comm (hInt2 y hy j Z)]
    apply MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    let T1 : SuperOp d q Λ :=
      { toFun := fun X => V y j ω * X * C y j ω
        map_add' := fun A B => by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun r A => by simp }
    let T2 : SuperOp d q Λ :=
      { toFun := fun X => C y j ω * X * V y j ω
        map_add' := fun A B => by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun r A => by simp }
    have h1 := congrFun (congrFun (embedCopySuperOp_lrMul c (V y j ω) (C y j ω) Z) a) b
    have h2 := congrFun (congrFun (embedCopySuperOp_lrMul c (C y j ω) (V y j ω) Z) a) b
    change (T1 slice) (a c) (b c) - (T2 slice) (a c) (b c) =
      (embedCopy c (V y j ω) * Z * embedCopy c (C y j ω)) a b -
      (embedCopy c (C y j ω) * Z * embedCopy c (V y j ω)) a b
    rw [← h1, ← h2]; rfl

end CopyProdAndCalculus

/-! ### Section 3: Lattice Ball-Energy Swap and Base-Case Reduction -/

section LatticeSwapAndBaseCase

private lemma inv_sq_sum_le_two_72f (N : ℕ) :
    ∑ r ∈ Finset.range N, (((r : ℝ) + 1) ^ 2)⁻¹ ≤ 2 := by
  cases N with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_add, one_pow, inv_one, Nat.cast_add, Nat.cast_one]
    suffices h : ∑ k ∈ Finset.range m, (((k : ℝ) + 1 + 1) ^ 2)⁻¹ ≤ 1 by linarith
    have htele : ∀ n : ℕ,
        ∑ k ∈ Finset.range n, (((k : ℝ) + 1 + 1) ^ 2)⁻¹ ≤ 1 - ((n : ℝ) + 1)⁻¹ := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hstep : (((k : ℝ) + 1 + 1) ^ 2)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹ := by
          have hdiff : ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹ =
              (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ := by
            field_simp; ring
          rw [hdiff]
          exact inv_anti₀ (mul_pos hk1 hk2) (by nlinarith)
        push_cast
        have hstep' : (((k : ℝ) + 1 + 1) ^ 2)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 1 + 1)⁻¹ := by
          convert hstep using 2; ring
        linarith
    have h1 := htele m
    have hpos : (0 : ℝ) ≤ ((m : ℝ) + 1)⁻¹ := by positivity
    linarith

private lemma sum_ballExc_swap_le {d : ℕ} (Λ : Finset (Site d))
    (f : Site d → ℝ) (hf : ∀ x ∈ Λ, 0 ≤ f x) :
    ∑ y ∈ Λ, ∑ s ∈ Finset.range (diam Λ + 2),
      (1 + (s : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) * ∑ x ∈ ball Λ y s, f x ≤
      (2 : ℝ) ^ (d + 1) * ∑ x ∈ Λ, f x := by
  rw [Finset.sum_comm]
  have hinner : ∀ s ∈ Finset.range (diam Λ + 2),
      ∑ y ∈ Λ, (1 + (s : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) * ∑ x ∈ ball Λ y s, f x ≤
        (2 : ℝ) ^ d * (((s : ℝ) + 1) ^ 2)⁻¹ * ∑ x ∈ Λ, f x := by
    intro s _
    rw [← Finset.mul_sum]
    have hswap : ∑ y ∈ Λ, ∑ x ∈ ball Λ y s, f x = ∑ x ∈ Λ, ((ball Λ x s).card : ℝ) * f x := by
      have hfilt : ∀ y ∈ Λ, ∑ x ∈ ball Λ y s, f x = ∑ x ∈ Λ, if l1Dist y x ≤ s then f x else 0 :=
        fun y _ => Finset.sum_filter _ _
      rw [Finset.sum_congr rfl hfilt, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      have hcomm : ∀ y ∈ Λ, (if l1Dist y x ≤ s then f x else 0) =
          if l1Dist x y ≤ s then f x else 0 := fun y _ => by
        rw [(proof_core_lattice_and_coloring.1 d y x y).2.1]
      rw [Finset.sum_congr rfl hcomm, ← Finset.sum_filter]
      change ∑ _y ∈ ball Λ x s, f x = _
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hswap]
    have hcard : ∀ x ∈ Λ, ((ball Λ x s).card : ℝ) * f x ≤
        (2 : ℝ) ^ d * (1 + (s : ℝ)) ^ d * f x := by
      intro x hx
      have h1 : (ball Λ x s).card ≤ (2 * s + 1) ^ d :=
        proof_core_lattice_and_coloring.2.2.1 d Λ x s
      have h2 : ((ball Λ x s).card : ℝ) ≤ ((2 * s + 1 : ℕ) : ℝ) ^ d := by exact_mod_cast h1
      have h3 : ((2 * s + 1 : ℕ) : ℝ) ^ d ≤ (2 : ℝ) ^ d * (1 + (s : ℝ)) ^ d := by
        rw [← mul_pow]
        apply pow_le_pow_left₀ (by positivity)
        push_cast; linarith
      exact mul_le_mul_of_nonneg_right (le_trans h2 h3) (hf x hx)
    have hsum_le : ∑ x ∈ Λ, ((ball Λ x s).card : ℝ) * f x ≤
        (2 : ℝ) ^ d * (1 + (s : ℝ)) ^ d * ∑ x ∈ Λ, f x := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hcard
    have hrpos : (0 : ℝ) < 1 + (s : ℝ) := by positivity
    have hpow : (1 + (s : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) * ((2 : ℝ) ^ d * (1 + (s : ℝ)) ^ d) =
        (2 : ℝ) ^ d * (((s : ℝ) + 1) ^ 2)⁻¹ := by
      rw [Real.rpow_neg hrpos.le, Real.rpow_natCast, pow_add, show 1 + (s : ℝ) = (s : ℝ) + 1 by ring]
      field_simp
    calc (1 + (s : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) * ∑ x ∈ Λ, ((ball Λ x s).card : ℝ) * f x
        ≤ (1 + (s : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) * ((2 : ℝ) ^ d * (1 + (s : ℝ)) ^ d * ∑ x ∈ Λ, f x) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((1 + (s : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) * ((2 : ℝ) ^ d * (1 + (s : ℝ)) ^ d)) * ∑ x ∈ Λ, f x := by
          ring
      _ = (2 : ℝ) ^ d * (((s : ℝ) + 1) ^ 2)⁻¹ * ∑ x ∈ Λ, f x := by rw [hpow]
  calc ∑ s ∈ Finset.range (diam Λ + 2),
        ∑ y ∈ Λ, (1 + (s : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) * ∑ x ∈ ball Λ y s, f x
      ≤ ∑ s ∈ Finset.range (diam Λ + 2), (2 : ℝ) ^ d * (((s : ℝ) + 1) ^ 2)⁻¹ * ∑ x ∈ Λ, f x :=
        Finset.sum_le_sum hinner
    _ = (2 : ℝ) ^ d * (∑ s ∈ Finset.range (diam Λ + 2), (((s : ℝ) + 1) ^ 2)⁻¹) * ∑ x ∈ Λ, f x := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ (2 : ℝ) ^ d * 2 * ∑ x ∈ Λ, f x := by
        have hnn : 0 ≤ ∑ x ∈ Λ, f x := Finset.sum_nonneg hf
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (inv_sq_sum_le_two_72f _) (by positivity)) hnn
    _ = (2 : ℝ) ^ (d + 1) * ∑ x ∈ Λ, f x := by rw [pow_succ]

private lemma bellProj_supportedIn_72f {d q : ℕ} {Λ : Finset (Site d)} {x : Site d} (hx : x ∈ Λ) :
    SuperOpSupportedIn ({x} : Finset (Site d)) (Finset.singleton_subset_iff.mpr hx)
      (bellProj (q := q) (Λ := Λ) x) := by
  refine ⟨bellProj (q := q) (Λ := {x}) x, fun A E => ?_⟩
  change twirlOp {x} (embedOp _ A * embedOp _ E) = embedOp _ (twirlOp {x} A) * embedOp _ E
  have hsum_emb : ∀ (s : Finset (Fin (4 ^ q))) (f : Fin (4 ^ q) → Op d q {x}),
      embedOp (Finset.singleton_subset_iff.mpr hx) (∑ u ∈ s, f u) =
        ∑ u ∈ s, embedOp (Finset.singleton_subset_iff.mpr hx) (f u) := by
    intro s f; classical
    induction s using Finset.induction_on with
    | empty => simp [embedOp_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, embedOp_add, ih]
  rw [twirlOp_singleton_eq_pauli_avg hx, twirlOp_singleton_eq_pauli_avg (Finset.mem_singleton_self x),
    embedOp_smul, Matrix.smul_mul, hsum_emb, Matrix.sum_mul]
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
    _ = onSitePauli hx u * embedOp (Finset.singleton_subset_iff.mpr hx) A * onSitePauli hx u *
          embedOp Finset.sdiff_subset E := by simp only [Matrix.mul_assoc]

private lemma quasilocalNorm_id_sub_bellProj_le {d q : ℕ} {Λ : Finset (Site d)}
    (p : ℝ) {x : Site d} (hx : x ∈ Λ) :
    quasilocalNorm p x (LinearMap.id - bellProj (q := q) (Λ := Λ) x) ≤ 2 := by
  have hball0 : ball Λ x 0 = {x} := by
    ext y; simp only [ball, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro ⟨_, hd⟩
      exact ((proof_core_lattice_and_coloring.1 d x y x).2.2.2.mp (Nat.le_zero.mp hd)).symm
    · intro hy; rw [hy]
      exact ⟨hx, (proof_core_lattice_and_coloring.1 d x x x).1.le⟩
  have hsupp_id : SuperOpSupportedIn ({x} : Finset (Site d)) (Finset.singleton_subset_iff.mpr hx)
      (LinearMap.id : SuperOp d q Λ) := ⟨LinearMap.id, fun _ _ => rfl⟩
  have hsupp_neg : SuperOpSupportedIn ({x} : Finset (Site d)) (Finset.singleton_subset_iff.mpr hx)
      ((-1 : ℂ) • bellProj (q := q) (Λ := Λ) x) :=
    superOpSupportedIn_smul (-1 : ℂ) (bellProj_supportedIn_72f hx)
  have hsupp_diff : SuperOpSupportedIn (ball Λ x 0) (Finset.filter_subset _ _)
      (LinearMap.id - bellProj (q := q) (Λ := Λ) x) := by
    have heq : LinearMap.id - bellProj (q := q) (Λ := Λ) x =
        LinearMap.id + (-1 : ℂ) • bellProj (q := q) (Λ := Λ) x := by
      ext X i j; simp [sub_eq_add_neg]
    rw [heq]
    exact superOpSupportedIn_congr (Finset.singleton_subset_iff.mpr hx) (Finset.filter_subset _ _)
      hball0.symm (superOpSupportedIn_add hsupp_id hsupp_neg)
  have hql := quasilocalNorm_le_of_decomp p x (LinearMap.id - bellProj x) 0
    (fun _ => LinearMap.id - bellProj x)
    (fun r hr => by have : r = 0 := Nat.le_zero.mp hr; subst this; exact hsupp_diff)
    (by simp)
  simp only [zero_add, Finset.sum_range_one, Nat.cast_zero, add_zero, Real.one_rpow, one_mul] at hql
  have hnorm_id : superOpHSNorm (LinearMap.id : SuperOp d q Λ) ≤ 1 :=
    superOpHSNorm_le_of_bound _ zero_le_one fun Y => by rw [LinearMap.id_apply, one_mul]
  have hnorm_bp : superOpHSNorm (bellProj (q := q) (Λ := Λ) x) ≤ 1 :=
    superOpHSNorm_le_of_bound _ zero_le_one fun Y => by
      change hsNorm (twirlOpLin {x} Y) ≤ 1 * hsNorm Y
      rw [one_mul]
      exact twirlOpLin_hsNorm_le (Finset.singleton_subset_iff.mpr hx) Y
  exact le_trans hql (le_trans (superOpHSNorm_sub_le _ _) (by linarith))

end LatticeSwapAndBaseCase

/-! ### Section 4: Color-Class Suffixes and Sparse Transport Helpers -/

section SparseSuffixHelpers

private lemma suffix_classes_of_drop {α : Type*} (classes : List (List α)) (j : ℕ) :
    ∃ classes' : List (List α),
      classes'.length ≤ classes.length ∧
      classes'.flatten = classes.flatten.drop j ∧
      ∀ cls' ∈ classes', ∃ cls ∈ classes, ∃ t : ℕ, cls' = cls.drop t := by
  induction classes generalizing j with
  | nil =>
    exact ⟨[], le_rfl, by simp, fun _ h => absurd h (by simp)⟩
  | cons cls rest ih =>
    by_cases hj : j < cls.length
    · refine ⟨cls.drop j :: rest, le_rfl, ?_, ?_⟩
      · rw [List.flatten_cons, List.flatten_cons, List.drop_append_of_le_length hj.le]
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hcr
        · exact ⟨cls, List.mem_cons_self .., j, rfl⟩
        · exact ⟨c, List.mem_cons_of_mem cls hcr, 0, by simp⟩
    · have hjle : cls.length ≤ j := Nat.le_of_not_lt hj
      obtain ⟨rest', hlen, hflat, hmem⟩ := ih (j - cls.length)
      refine ⟨rest', le_trans hlen (Nat.le_succ _), ?_, ?_⟩
      · rw [List.flatten_cons, List.drop_append, List.drop_eq_nil_of_le hjle,
          List.nil_append, hflat]
      · intro c hc
        obtain ⟨c₀, hc₀, t, rfl⟩ := hmem c hc
        exact ⟨c₀, List.mem_cons_of_mem cls hc₀, t, rfl⟩

private lemma step_unitary_approx_comp {d q : ℕ} {Λ : Finset (Site d)} {z : Site d}
    {U1 Us : SuperOp d q Λ} {ε : ℝ}
    (_hU1 : IsDoubledUnitary U1) (hUs : IsDoubledUnitary Us)
    (r : ℕ)
    (h1 : ∃ Ur1 : SuperOp d q Λ, IsDoubledUnitary Ur1 ∧
      SuperOpSupportedIn (ball Λ z r) (Finset.filter_subset _ _) Ur1 ∧
      superOpHSNorm (U1 - Ur1) ≤ ε)
    (h2 : ∃ Urs : SuperOp d q Λ, IsDoubledUnitary Urs ∧
      SuperOpSupportedIn (ball Λ z r) (Finset.filter_subset _ _) Urs ∧
      superOpHSNorm (Us - Urs) ≤ ε) :
    ∃ W_r : SuperOp d q Λ, IsDoubledUnitary W_r ∧
      SuperOpSupportedIn (ball Λ z r) (Finset.filter_subset _ _) W_r ∧
      superOpHSNorm (U1.comp (hsAdjoint Us) - W_r) ≤ 2 * ε := by
  obtain ⟨Ur1, hUr1_u, hUr1_s, hUr1_bd⟩ := h1
  obtain ⟨Urs, hUrs_u, hUrs_s, hUrs_bd⟩ := h2
  obtain ⟨UrsInv, hUrsInv_u, hUrsInv_s, hR, _⟩ :=
    exists_inv_of_isDoubledUnitary_supportedIn (Finset.filter_subset _ _) hUrs_u hUrs_s
  obtain ⟨hUs_L, _, hUs_adj_u⟩ := hsAdjoint_comp_of_isDoubledUnitary hUs
  have hinv_bd : superOpHSNorm (hsAdjoint Us - UrsInv) ≤ ε := by
    have hfac : hsAdjoint Us - UrsInv = (hsAdjoint Us).comp ((Urs - Us).comp UrsInv) := by
      ext X i j
      have hL1 : hsAdjoint Us (Us (UrsInv X)) = UrsInv X := by
        have := LinearMap.congr_fun hUs_L (UrsInv X); simpa using this
      have hR1 : Urs (UrsInv X) = X := by
        have := LinearMap.congr_fun hR X; simpa using this
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, hR1, hL1]
    rw [hfac]
    have h1n : superOpHSNorm (hsAdjoint Us) ≤ 1 := superOpHSNorm_isDoubledUnitary_le hUs_adj_u
    have h2n : superOpHSNorm UrsInv ≤ 1 := superOpHSNorm_isDoubledUnitary_le hUrsInv_u
    have hneg : superOpHSNorm (Urs - Us) = superOpHSNorm (Us - Urs) := by
      rw [← superOpHSNorm_neg, neg_sub]
    calc superOpHSNorm ((hsAdjoint Us).comp ((Urs - Us).comp UrsInv))
        ≤ superOpHSNorm (hsAdjoint Us) * superOpHSNorm ((Urs - Us).comp UrsInv) :=
          superOpHSNorm_comp_le _ _
      _ ≤ 1 * (superOpHSNorm (Urs - Us) * superOpHSNorm UrsInv) :=
          mul_le_mul h1n (superOpHSNorm_comp_le _ _) (superOpHSNorm_nonneg _) zero_le_one
      _ ≤ 1 * (superOpHSNorm (Urs - Us) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2n (superOpHSNorm_nonneg _)) zero_le_one
      _ = superOpHSNorm (Us - Urs) := by rw [hneg]; ring
      _ ≤ ε := hUrs_bd
  refine ⟨Ur1.comp UrsInv, fun X Y => by simp only [LinearMap.comp_apply]; rw [hUr1_u, hUrsInv_u],
    superOpSupportedIn_comp hUr1_s hUrsInv_s, ?_⟩
  have hsplit : U1.comp (hsAdjoint Us) - Ur1.comp UrsInv =
      (U1 - Ur1).comp (hsAdjoint Us) + Ur1.comp (hsAdjoint Us - UrsInv) := by
    ext X i j; simp [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub]
  rw [hsplit]
  have hA : superOpHSNorm ((U1 - Ur1).comp (hsAdjoint Us)) ≤ ε := by
    calc superOpHSNorm ((U1 - Ur1).comp (hsAdjoint Us))
        ≤ superOpHSNorm (U1 - Ur1) * superOpHSNorm (hsAdjoint Us) := superOpHSNorm_comp_le _ _
      _ ≤ superOpHSNorm (U1 - Ur1) * 1 :=
          mul_le_mul_of_nonneg_left (superOpHSNorm_isDoubledUnitary_le hUs_adj_u) (superOpHSNorm_nonneg _)
      _ = superOpHSNorm (U1 - Ur1) := mul_one _
      _ ≤ ε := hUr1_bd
  have hB : superOpHSNorm (Ur1.comp (hsAdjoint Us - UrsInv)) ≤ ε := by
    calc superOpHSNorm (Ur1.comp (hsAdjoint Us - UrsInv))
        ≤ superOpHSNorm Ur1 * superOpHSNorm (hsAdjoint Us - UrsInv) := superOpHSNorm_comp_le _ _
      _ ≤ 1 * superOpHSNorm (hsAdjoint Us - UrsInv) :=
          mul_le_mul_of_nonneg_right (superOpHSNorm_isDoubledUnitary_le hUr1_u) (superOpHSNorm_nonneg _)
      _ = superOpHSNorm (hsAdjoint Us - UrsInv) := one_mul _
      _ ≤ ε := hinv_bd
  linarith [superOpHSNorm_add_le ((U1 - Ur1).comp (hsAdjoint Us)) (Ur1.comp (hsAdjoint Us - UrsInv))]

private lemma foldl_doubled_unitary_props {d q : ℕ} {Λ : Finset (Site d)}
    (L : List (Site d)) (V Vinv : Site d → SuperOp d q Λ)
    (hV : ∀ x ∈ L, IsDoubledUnitary (V x) ∧ IsDoubledUnitary (Vinv x) ∧
      (V x).comp (Vinv x) = LinearMap.id ∧ (Vinv x).comp (V x) = LinearMap.id ∧
      PreservesHermitian (V x) ∧ PreservesHermitian (Vinv x)) :
    let U := L.foldl (fun acc x => (V x).comp acc) LinearMap.id
    let Uinv := L.reverse.foldl (fun acc x => (Vinv x).comp acc) LinearMap.id
    IsDoubledUnitary U ∧ IsDoubledUnitary Uinv ∧
    U.comp Uinv = LinearMap.id ∧ Uinv.comp U = LinearMap.id ∧
    PreservesHermitian U ∧ PreservesHermitian Uinv := by
  induction L using List.reverseRecOn with
  | nil =>
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  | append_singleton rest x ih =>
    have hrest := ih fun z hz => hV z (List.mem_append_left _ hz)
    have hx := hV x (List.mem_append_right _ (List.mem_singleton_self x))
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
    set Urest := rest.foldl (fun acc z => (V z).comp acc) LinearMap.id
    set UrestInv := rest.reverse.foldl (fun acc z => (Vinv z).comp acc) LinearMap.id
    refine ⟨fun X Y => by simp only [LinearMap.comp_apply]; rw [hx.1, hrest.1],
      fun X Y => by simp only [LinearMap.comp_apply]; rw [hrest.2.1, hx.2.1],
      ?_, ?_,
      fun X => by simp only [LinearMap.comp_apply]; rw [hrest.2.2.2.2.1, hx.2.2.2.2.1],
      fun X => by simp only [LinearMap.comp_apply]; rw [hx.2.2.2.2.2, hrest.2.2.2.2.2]⟩
    · calc ((V x).comp Urest).comp (UrestInv.comp (Vinv x))
          = (V x).comp ((Urest.comp UrestInv).comp (Vinv x)) := rfl
        _ = (V x).comp (LinearMap.id.comp (Vinv x)) := by rw [hrest.2.2.1]
        _ = (V x).comp (Vinv x) := by rw [LinearMap.id_comp]
        _ = LinearMap.id := hx.2.2.1
    · calc (UrestInv.comp (Vinv x)).comp ((V x).comp Urest)
          = UrestInv.comp (((Vinv x).comp (V x)).comp Urest) := rfl
        _ = UrestInv.comp (LinearMap.id.comp Urest) := by rw [hx.2.2.2.1]
        _ = UrestInv.comp Urest := by rw [LinearMap.id_comp]
        _ = LinearMap.id := hrest.2.2.2.1

private lemma foldl_comp_right {d q : ℕ} {Λ : Finset (Site d)}
    (L : List (Site d)) (V : Site d → SuperOp d q Λ) (A : SuperOp d q Λ) :
    L.foldl (fun acc x => (V x).comp acc) A =
      (L.foldl (fun acc x => (V x).comp acc) LinearMap.id).comp A := by
  induction L generalizing A with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, LinearMap.comp_id]
    rw [ih ((V a).comp A), ih (V a)]
    rfl

end SparseSuffixHelpers

/-! ### Section 5: Continuity of `pairEntDeriv` and Single-Step MVT Entropy Bound -/

section SingleStepEntropyBound

private lemma pairEntDeriv_continuous {m d q : ℕ} {Λ : Finset (Site d)}
    (c : Fin m) (D₀ f : Op d q Λ) (Y : TensorOp m d q Λ)
    (L : ℝ → Op d q Λ) (hL : Continuous L) :
    Continuous (fun ω : ℝ => pairEntDeriv c D₀ (L ω) (L ω * f - f * L ω) Y) := by
  let embCLM : Op d q Λ →L[ℂ] TensorOp m d q Λ :=
    ({ toFun := embedCopy c
       map_add' := embedCopy_add c
       map_smul' := embedCopy_smul c } : Op d q Λ →ₗ[ℂ] TensorOp m d q Λ).toContinuousLinearMap
  have hC : Continuous (fun ω => L ω * f - f * L ω) :=
    (hL.mul continuous_const).sub (continuous_const.mul hL)
  have hδY : Continuous (fun ω =>
      embedCopy c (L ω) * Y * embedCopy c (L ω * f - f * L ω) -
      embedCopy c (L ω * f - f * L ω) * Y * embedCopy c (L ω)) :=
    (((embCLM.continuous.comp hL).mul continuous_const).mul (embCLM.continuous.comp hC)).sub
      (((embCLM.continuous.comp hC).mul continuous_const).mul (embCLM.continuous.comp hL))
  have hδΩ : Continuous (fun ω =>
      L ω * gibbsPurif D₀ * (L ω * f - f * L ω) -
      (L ω * f - f * L ω) * gibbsPurif D₀ * L ω) :=
    ((hL.mul continuous_const).mul hC).sub ((hC.mul continuous_const).mul hL)
  have hδσ : Continuous (fun ω =>
      (L ω * gibbsPurif D₀ * (L ω * f - f * L ω) -
        (L ω * f - f * L ω) * gibbsPurif D₀ * L ω) * gibbsPurif D₀ +
      gibbsPurif D₀ * (L ω * gibbsPurif D₀ * (L ω * f - f * L ω) -
        (L ω * f - f * L ω) * gibbsPurif D₀ * L ω)) :=
    (hδΩ.mul continuous_const).add (continuous_const.mul hδΩ)
  let trBig : TensorOp m d q Λ →L[ℂ] ℂ :=
    ({ toFun := Matrix.trace
       map_add' := Matrix.trace_add
       map_smul' := Matrix.trace_smul } : TensorOp m d q Λ →ₗ[ℂ] ℂ).toContinuousLinearMap
  let starBig : TensorOp m d q Λ →L[ℝ] TensorOp m d q Λ :=
    ({ toFun := Matrix.conjTranspose
       map_add' := Matrix.conjTranspose_add
       map_smul' := fun r A => by ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul] } :
      TensorOp m d q Λ →ₗ[ℝ] TensorOp m d q Λ).toContinuousLinearMap
  let logFD : Op d q Λ →L[ℂ] Op d q Λ :=
    ({ toFun := logFrechetDeriv (gibbsState D₀)
       map_add' := fun H₁ H₂ => by
         unfold logFrechetDeriv
         split_ifs with hσ
         · dsimp only
           rw [Matrix.mul_add, Matrix.add_mul]
           have hM : (Matrix.of fun i j =>
               (logDivDiff (hσ.eigenvalues i) (hσ.eigenvalues j) : ℂ) *
                 ((hσ.eigenvectorUnitary : Op d q Λ)ᴴ * H₁ * (hσ.eigenvectorUnitary : Op d q Λ) +
                  (hσ.eigenvectorUnitary : Op d q Λ)ᴴ * H₂ * (hσ.eigenvectorUnitary : Op d q Λ)) i j) =
             (Matrix.of fun i j =>
               (logDivDiff (hσ.eigenvalues i) (hσ.eigenvalues j) : ℂ) *
                 ((hσ.eigenvectorUnitary : Op d q Λ)ᴴ * H₁ * (hσ.eigenvectorUnitary : Op d q Λ)) i j) +
             (Matrix.of fun i j =>
               (logDivDiff (hσ.eigenvalues i) (hσ.eigenvalues j) : ℂ) *
                 ((hσ.eigenvectorUnitary : Op d q Λ)ᴴ * H₂ * (hσ.eigenvectorUnitary : Op d q Λ)) i j) := by
             ext i j; simp [mul_add]
           rw [hM, Matrix.mul_add, Matrix.add_mul]
         · simp
       map_smul' := fun r H => by
         unfold logFrechetDeriv
         split_ifs with hσ
         · dsimp only
           simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul]
           have hM : (Matrix.of fun i j =>
               (logDivDiff (hσ.eigenvalues i) (hσ.eigenvalues j) : ℂ) *
                 (r • ((hσ.eigenvectorUnitary : Op d q Λ)ᴴ * H * (hσ.eigenvectorUnitary : Op d q Λ))) i j) =
             r • (Matrix.of fun i j =>
               (logDivDiff (hσ.eigenvalues i) (hσ.eigenvalues j) : ℂ) *
                 ((hσ.eigenvectorUnitary : Op d q Λ)ᴴ * H * (hσ.eigenvectorUnitary : Op d q Λ)) i j) := by
             ext i j; simp; ring
           rw [hM, Matrix.mul_smul, Matrix.smul_mul]
         · simp } : Op d q Λ →ₗ[ℂ] Op d q Λ).toContinuousLinearMap
  unfold pairEntDeriv hsInner
  have ht1 : Continuous (fun ω => Complex.re (trBig ((starBig
      (embedCopy c (L ω) * Y * embedCopy c (L ω * f - f * L ω) -
       embedCopy c (L ω * f - f * L ω) * Y * embedCopy c (L ω))) * cfc fEntDeriv Y))) :=
    Complex.continuous_re.comp (trBig.continuous.comp ((starBig.continuous.comp hδY).mul continuous_const))
  have ht2 : Continuous (fun ω => Complex.re (trBig
      (((embedCopy c (L ω) * Y * embedCopy c (L ω * f - f * L ω) -
         embedCopy c (L ω * f - f * L ω) * Y * embedCopy c (L ω)) * Y +
        Y * (embedCopy c (L ω) * Y * embedCopy c (L ω * f - f * L ω) -
         embedCopy c (L ω * f - f * L ω) * Y * embedCopy c (L ω))) *
        embedCopy c (matLog (gibbsState D₀))))) :=
    Complex.continuous_re.comp (trBig.continuous.comp
      (((hδY.mul continuous_const).add (continuous_const.mul hδY)).mul continuous_const))
  have ht3 : Continuous (fun ω => Complex.re (trBig
      ((Y * Y) * embCLM (logFD
        ((L ω * gibbsPurif D₀ * (L ω * f - f * L ω) -
          (L ω * f - f * L ω) * gibbsPurif D₀ * L ω) * gibbsPurif D₀ +
         gibbsPurif D₀ * (L ω * gibbsPurif D₀ * (L ω * f - f * L ω) -
          (L ω * f - f * L ω) * gibbsPurif D₀ * L ω)))))) :=
    Complex.continuous_re.comp (trBig.continuous.comp
      (continuous_const.mul (embCLM.continuous.comp (logFD.continuous.comp hδσ))))
  exact (ht1.sub ht2).sub ht3

private lemma weightedCommOp_smul_72f {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Matrix n n ℂ) (r : ℂ) (T : Matrix n n ℂ) :
    weightedCommOp σ (r • T) = r • weightedCommOp σ T := by
  ext Y i j
  simp [weightedCommOp]
  ring

/-- Single-step MVT relative-entropy increment along one site insertion on copy `c`. -/
private lemma single_step_ent_diff_le {m d q r₀ : ℕ} {J : ℝ}
    (hm : 1 ≤ m) (c : Fin m)
    (CDL : SamplerFacts d q r₀ J)
    (I_A : Interaction d q r₀ J) (Λ : Finset (Site d)) (z : Site d) (hz : z ∈ Λ)
    (D_other : Fin m → Op d q Λ) (hD_other : ∀ c', (D_other c').IsHermitian)
    (D_fin : Op d q Λ)
    (U_fin U_fin_inv : SuperOp d q Λ)
    (_hUfin_u : IsDoubledUnitary U_fin) (hUfin_inv_u : IsDoubledUnitary U_fin_inv)
    (_hUfin_LR : U_fin.comp U_fin_inv = LinearMap.id)
    (hUfin_RL : U_fin_inv.comp U_fin = LinearMap.id)
    (hUfin_bell : U_fin (bellState Λ) = gibbsPurif D_fin)
    (W_tail W_tail_inv : ℝ → SuperOp d q Λ)
    (hW_u : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsDoubledUnitary (W_tail s) ∧ IsDoubledUnitary (W_tail_inv s) ∧
      (W_tail s).comp (W_tail_inv s) = LinearMap.id ∧ (W_tail_inv s).comp (W_tail s) = LinearMap.id)
    (hW_map : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      W_tail s (gibbsPurif (partialInsertionHam I_A Λ z s)) = gibbsPurif D_fin)
    (F_other F_other_inv : Fin m → SuperOp d q Λ)
    (hFother_u : ∀ c', IsDoubledUnitary (F_other c') ∧ IsDoubledUnitary (F_other_inv c') ∧
      (F_other c').comp (F_other_inv c') = LinearMap.id ∧
      (F_other_inv c').comp (F_other c') = LinearMap.id)
    (Y_path : ℝ → TensorOp m d q Λ) (Y_bell : TensorOp m d q Λ)
    (hY_herm_norm : ∀ s ∈ Set.Icc (0 : ℝ) 1, (Y_path s).IsHermitian ∧ hsNorm (Y_path s) = 1)
    (hY_rel : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Y_path s = copyProd (Function.update F_other_inv c (W_tail_inv s))
        (copyProd (fun _ => U_fin) Y_bell))
    (W f P : ℝ → Op d q Λ)
    (hWfP : ∀ s ∈ Set.Icc (0 : ℝ) 1, (W s)ᴴ = -W s ∧ (f s).IsHermitian ∧ (P s).IsHermitian ∧
      f s = -(1 / 2 : ℂ) • adFunc (partialInsertionHam I_A Λ z s) sechFn (P s))
    (hY_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt Y_path
        (embedCopySuperOp c (secondTransportGen (partialInsertionHam I_A Λ z s) (W s) (f s)) (Y_path s))
        (Set.Icc (0 : ℝ) 1) s)
    (hΩ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      let Dm (t : ℝ) := ∑ c' : Fin m, embedCopy c' (if c' = c then partialInsertionHam I_A Λ z t else D_other c')
      HasDerivWithinAt (fun t => gibbsPurif (Dm t))
        (embedCopySuperOp c (secondTransportGen (partialInsertionHam I_A Λ z s) (W s) (f s)) (gibbsPurif (Dm s)))
        (Set.Icc (0 : ℝ) 1) s)
    -- Pre-packaged uniform constants (independent of `m, I_A, Λ, z, Y_path`):
    (p₂ p₃ p₄ : ℝ) (hp₂ : 0 < p₂) (hp₃_eq : p₃ = p₂ + 3 * (d : ℝ) + 2)
    (hp₄_eq : p₄ = p₃ + ((d + 2 : ℕ) : ℝ))
    (C_dec C_conj_fin C_conj_tail C_c3 C_c5 C_f_uni : ℝ)
    (hC_dec : 0 < C_dec) (hC_cf : 0 < C_conj_fin) (hC_ct : 0 < C_conj_tail)
    (hC_c3 : 0 < C_c3) (_hC_c5 : 0 < C_c5) (hC_f : 0 < C_f_uni)
    (hDec : ∀ (y : Site d), y ∈ Λ → ∀ (T0 : SuperOp d q Λ), T0 (bellState Λ) = 0 →
      (hsNorm (embedCopySuperOp c T0 Y_bell)) ^ 2 ≤
        C_dec * (quasilocalNorm ((d + 3 : ℕ) : ℝ) y T0) ^ 2 *
          ∑ s ∈ Finset.range (diam Λ + 2),
            (1 + (s : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) *
              ∑ x ∈ ball Λ y s, (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj x) Y_bell)) ^ 2)
    (hConjFin : ∀ (y : Site d), y ∈ Λ → ∀ (T : SuperOp d q Λ),
      quasilocalNorm ((d + 3 : ℕ) : ℝ) y (U_fin_inv.comp (T.comp U_fin)) ≤
        C_conj_fin * quasilocalNorm (((d + 3 : ℕ) : ℝ) + (d : ℝ)) y T)
    (hConjTail : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ (y : Site d), y ∈ Λ → ∀ (T : SuperOp d q Λ),
      quasilocalNorm (((d + 3 : ℕ) : ℝ) + (d : ℝ)) y ((W_tail s).comp (T.comp (W_tail_inv s))) ≤
        C_conj_tail * quasilocalNorm p₂ y T)
    (hf_ql : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      quasilocalNorm p₄ z (weightedCommOp (gibbsState (partialInsertionHam I_A Λ z s)) (f s)) ≤ C_f_uni)
    (hC3 : ∀ s₀ ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Λ, ∀ (V C : Op d q Λ), V.IsHermitian → Cᴴ = -C →
      let D₀ := partialInsertionHam I_A Λ z s₀
      let σ₀ := gibbsState D₀
      ∃ (P_f Q_f : ℝ → Op d q Λ) (w : ℝ → ℝ),
        (∀ α, 0 ≤ w α) ∧
        (MeasureTheory.Integrable (fun α : ℝ => w α *
          ((hsNorm (embedCopySuperOp c (weightedCommOp σ₀ (P_f α)) (Y_path s₀))) ^ 2 +
           (hsNorm (embedCopySuperOp c (weightedCommOp σ₀ (Q_f α)) (Y_path s₀))) ^ 2)) ∧
         |pairEntDeriv c D₀ V C (Y_path s₀)| ≤
           (1 / 2 : ℝ) * ∫ α : ℝ, w α *
             ((hsNorm (embedCopySuperOp c (weightedCommOp σ₀ (P_f α)) (Y_path s₀))) ^ 2 +
              (hsNorm (embedCopySuperOp c (weightedCommOp σ₀ (Q_f α)) (Y_path s₀))) ^ 2)) ∧
        MeasureTheory.Integrable (fun α : ℝ => w α *
          ((quasilocalNorm p₂ y (weightedCommOp σ₀ (P_f α))) ^ 2 +
           (quasilocalNorm p₂ y (weightedCommOp σ₀ (Q_f α))) ^ 2)) ∧
        ∫ α : ℝ, w α *
          ((quasilocalNorm p₂ y (weightedCommOp σ₀ (P_f α))) ^ 2 +
           (quasilocalNorm p₂ y (weightedCommOp σ₀ (Q_f α))) ^ 2) ≤
          C_c3 * quasilocalNorm p₃ y (weightedCommOp σ₀ V) *
            quasilocalNorm p₃ y (weightedCommOp σ₀ C))
    (K_ckg : ℕ)
    (hC2C5 : ∀ s₀ ∈ Set.Icc (0 : ℝ) 1,
      let D₀ := partialInsertionHam I_A Λ z s₀
      let σ₀ := gibbsState D₀
      ∃ L : Site d → Fin K_ckg → ℝ → Op d q Λ,
        (∀ y ∈ Λ, ∀ j, Continuous (fun ω : ℝ => L y j ω)) ∧
        (∀ y ∈ Λ, ∀ j ω, (L y j ω).IsHermitian) ∧
        (∀ y ∈ Λ, ∀ j, MeasureTheory.Integrable (fun ω : ℝ => (opNorm (L y j ω)) ^ 2)) ∧
        (∀ y ∈ Λ, ∀ j, MeasureTheory.Integrable
          (fun ω : ℝ => (quasilocalNorm p₄ y (weightedCommOp σ₀ (L y j ω))) ^ 2)) ∧
        (∀ y ∈ Λ, ∑ j : Fin K_ckg, ∫ ω : ℝ,
          (quasilocalNorm p₄ y (weightedCommOp σ₀ (L y j ω))) ^ 2 ≤ C_c5) ∧
        (∃ W' : Op d q Λ, W'ᴴ = -W' ∧
          ∀ Z : Op d q Λ,
            secondTransportGen D₀ (W s₀) (f s₀) Z = commOp W' Z +
              ∑ y ∈ Λ, ∑ j : Fin K_ckg, ∫ ω : ℝ,
                let C_op := L y j ω * f s₀ - f s₀ * L y j ω
                (L y j ω * Z * C_op - C_op * Z * L y j ω))) :
    let Dm (t : ℝ) := ∑ c' : Fin m, embedCopy c' (if c' = c then partialInsertionHam I_A Λ z t else D_other c')
    let C_step := C_dec * (C_conj_fin * C_conj_tail) ^ 2 * C_c3 * (3 : ℝ) ^ p₃ * C_f_uni * C_c5
    relEnt (Y_path 1 * Y_path 1) (gibbsState (Dm 1)) -
      relEnt (Y_path 0 * Y_path 0) (gibbsState (Dm 0)) ≤
      C_step * ∑ y ∈ Λ, (1 + (l1Dist y z : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) *
        ∑ s ∈ Finset.range (diam Λ + 2),
          (1 + (s : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) *
            ∑ x ∈ ball Λ y s, (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj x) Y_bell)) ^ 2 := by
  intro Dm C_step
  have : Nonempty (Config d q Λ) := ⟨fun _ => ⟨0, by positivity⟩⟩
  let E_ball : Site d → ℝ := fun y =>
    ∑ s ∈ Finset.range (diam Λ + 2),
      (1 + (s : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) *
        ∑ x ∈ ball Λ y s, (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj x) Y_bell)) ^ 2
  have hE_nn : ∀ y, 0 ≤ E_ball y := fun y =>
    Finset.sum_nonneg fun s _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => sq_nonneg _)
  let M_bd : ℝ := C_step * ∑ y ∈ Λ, (1 + (l1Dist y z : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) * E_ball y
  let F_ent : ℝ → ℝ := fun t => relEnt (Y_path t * Y_path t) (gibbsState (Dm t))
  -- Establish derivative bound `‖F_ent'(s₀)‖ ≤ M_bd` for every `s₀ ∈ Set.Icc 0 1`!
  have hderiv_bd : ∀ s₀ ∈ Set.Icc (0 : ℝ) 1, ∃ dF : ℝ,
      HasDerivWithinAt F_ent dF (Set.Icc (0 : ℝ) 1) s₀ ∧ ‖dF‖ ≤ M_bd := by
    intro s₀ hs₀
    let D₀ := partialInsertionHam I_A Λ z s₀
    let σ₀ := gibbsState D₀
    have hD₀_herm : D₀.IsHermitian := partialInsertionHam_isHermitian I_A Λ z s₀
    have hσ₀_pos : σ₀.PosDef := gibbsState_posDef hD₀_herm
    obtain ⟨hWs₀, hfs₀, _, _⟩ := hWfP s₀ hs₀
    obtain ⟨L, hL_cont, hL_herm, hL_int_op, hL_int_ql, hL_sum_bd, W', hW'_skew, hG_decomp⟩ :=
      hC2C5 s₀ hs₀
    let C_op : Site d → Fin K_ckg → ℝ → Op d q Λ := fun y j ω => L y j ω * f s₀ - f s₀ * L y j ω
    have hC_skew : ∀ y ∈ Λ, ∀ j ω, (C_op y j ω)ᴴ = -(C_op y j ω) := by
      intro y hy j ω
      dsimp only [C_op]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        (hL_herm y hy j ω).eq, hfs₀.eq, neg_sub]
    have hC_op_le : ∀ y j ω, opNorm (C_op y j ω) ≤ 2 * opNorm (f s₀) * opNorm (L y j ω) := by
      intro y j ω
      dsimp only [C_op]
      have h1 := opNorm_mul_le (L y j ω) (f s₀)
      have h2 := opNorm_mul_le (f s₀) (L y j ω)
      have h3 := opNorm_sub_le (L y j ω * f s₀) (f s₀ * L y j ω)
      nlinarith [opNorm_nonneg (f s₀), opNorm_nonneg (L y j ω)]
    -- Integrability of `opNorm L * opNorm C`
    have hInt_VC_norm : ∀ y ∈ Λ, ∀ j,
        MeasureTheory.Integrable (fun ω : ℝ => opNorm (L y j ω) * opNorm (C_op y j ω)) := by
      intro y hy j
      have hcont : Continuous (fun ω => opNorm (L y j ω) * opNorm (C_op y j ω)) := by
        have hCcont : Continuous (fun ω => C_op y j ω) :=
          ((hL_cont y hy j).mul continuous_const).sub (continuous_const.mul (hL_cont y hy j))
        exact (continuous_norm.comp (hL_cont y hy j)).mul (continuous_norm.comp hCcont)
      refine ((hL_int_op y hy j).const_mul (2 * opNorm (f s₀))).mono' hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (opNorm_nonneg _) (opNorm_nonneg _))]
      have h1 := hC_op_le y j ω
      nlinarith [opNorm_nonneg (L y j ω), opNorm_nonneg (f s₀)]
    -- Integrability of single-copy pair action
    have hInt_small : ∀ y ∈ Λ, ∀ j (X : Op d q Λ),
        MeasureTheory.Integrable (fun ω : ℝ => L y j ω * X * C_op y j ω - C_op y j ω * X * L y j ω) := by
      intro y hy j X
      have hCcont : Continuous (fun ω => C_op y j ω) :=
        ((hL_cont y hy j).mul continuous_const).sub (continuous_const.mul (hL_cont y hy j))
      have hcont : Continuous (fun ω => L y j ω * X * C_op y j ω - C_op y j ω * X * L y j ω) :=
        (((hL_cont y hy j).mul continuous_const).mul hCcont).sub
          ((hCcont.mul continuous_const).mul (hL_cont y hy j))
      refine ((hInt_VC_norm y hy j).const_mul (2 * opNorm X)).mono' hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => ?_)
      change opNorm (L y j ω * X * C_op y j ω - C_op y j ω * X * L y j ω) ≤ _
      have h1 : opNorm (L y j ω * X * C_op y j ω) ≤ opNorm (L y j ω) * opNorm X * opNorm (C_op y j ω) :=
        le_trans (opNorm_mul_le _ _) (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _))
      have h2 : opNorm (C_op y j ω * X * L y j ω) ≤ opNorm (C_op y j ω) * opNorm X * opNorm (L y j ω) :=
        le_trans (opNorm_mul_le _ _) (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _))
      have h3 := opNorm_sub_le (L y j ω * X * C_op y j ω) (C_op y j ω * X * L y j ω)
      linarith
    -- Integrability of multi-copy pair action
    let embCLM : Op d q Λ →L[ℂ] TensorOp m d q Λ :=
      ({ toFun := embedCopy c
         map_add' := embedCopy_add c
         map_smul' := embedCopy_smul c } : Op d q Λ →ₗ[ℂ] TensorOp m d q Λ).toContinuousLinearMap
    have hInt_big : ∀ y ∈ Λ, ∀ j (Z : TensorOp m d q Λ),
        MeasureTheory.Integrable (fun ω : ℝ =>
          embedCopy c (L y j ω) * Z * embedCopy c (C_op y j ω) -
          embedCopy c (C_op y j ω) * Z * embedCopy c (L y j ω)) := by
      intro y hy j Z
      have hCcont : Continuous (fun ω => C_op y j ω) :=
        ((hL_cont y hy j).mul continuous_const).sub (continuous_const.mul (hL_cont y hy j))
      have hcont : Continuous (fun ω =>
          embedCopy c (L y j ω) * Z * embedCopy c (C_op y j ω) -
          embedCopy c (C_op y j ω) * Z * embedCopy c (L y j ω)) :=
        (((embCLM.continuous.comp (hL_cont y hy j)).mul continuous_const).mul
          (embCLM.continuous.comp hCcont)).sub
        (((embCLM.continuous.comp hCcont).mul continuous_const).mul
          (embCLM.continuous.comp (hL_cont y hy j)))
      refine ((hInt_VC_norm y hy j).const_mul (2 * ‖embCLM‖ ^ 2 * opNorm Z)).mono'
        hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
      change opNorm _ ≤ _
      have heL : opNorm (embedCopy c (L y j ω)) ≤ ‖embCLM‖ * opNorm (L y j ω) :=
        embCLM.le_opNorm (L y j ω)
      have heC : opNorm (embedCopy c (C_op y j ω)) ≤ ‖embCLM‖ * opNorm (C_op y j ω) :=
        embCLM.le_opNorm (C_op y j ω)
      have h1 : opNorm (embedCopy c (L y j ω) * Z * embedCopy c (C_op y j ω)) ≤
          ‖embCLM‖ ^ 2 * opNorm Z * (opNorm (L y j ω) * opNorm (C_op y j ω)) := by
        calc opNorm (embedCopy c (L y j ω) * Z * embedCopy c (C_op y j ω))
            ≤ opNorm (embedCopy c (L y j ω)) * opNorm Z * opNorm (embedCopy c (C_op y j ω)) :=
              le_trans (opNorm_mul_le _ _) (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _))
          _ ≤ (‖embCLM‖ * opNorm (L y j ω)) * opNorm Z * (‖embCLM‖ * opNorm (C_op y j ω)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right heL (opNorm_nonneg Z)) heC
                (opNorm_nonneg _) (mul_nonneg (mul_nonneg (norm_nonneg _) (opNorm_nonneg _)) (opNorm_nonneg _))
          _ = ‖embCLM‖ ^ 2 * opNorm Z * (opNorm (L y j ω) * opNorm (C_op y j ω)) := by ring
      have h2 : opNorm (embedCopy c (C_op y j ω) * Z * embedCopy c (L y j ω)) ≤
          ‖embCLM‖ ^ 2 * opNorm Z * (opNorm (L y j ω) * opNorm (C_op y j ω)) := by
        calc opNorm (embedCopy c (C_op y j ω) * Z * embedCopy c (L y j ω))
            ≤ opNorm (embedCopy c (C_op y j ω)) * opNorm Z * opNorm (embedCopy c (L y j ω)) :=
              le_trans (opNorm_mul_le _ _) (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _))
          _ ≤ (‖embCLM‖ * opNorm (C_op y j ω)) * opNorm Z * (‖embCLM‖ * opNorm (L y j ω)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right heC (opNorm_nonneg Z)) heL
                (opNorm_nonneg _) (mul_nonneg (mul_nonneg (norm_nonneg _) (opNorm_nonneg _)) (opNorm_nonneg _))
          _ = ‖embCLM‖ ^ 2 * opNorm Z * (opNorm (L y j ω) * opNorm (C_op y j ω)) := by ring
      have h3 := opNorm_sub_le (embedCopy c (L y j ω) * Z * embedCopy c (C_op y j ω))
        (embedCopy c (C_op y j ω) * Z * embedCopy c (L y j ω))
      linarith
    -- Pointwise bound on `|pairEntDeriv c D₀ (L y j ω) (C_op y j ω) (Y_path s₀)|`!
    have hpair_bd : ∀ y ∈ Λ, ∀ j ω,
        |pairEntDeriv c D₀ (L y j ω) (C_op y j ω) (Y_path s₀)| ≤
          (C_dec * (C_conj_fin * C_conj_tail) ^ 2 * C_c3 * (3 : ℝ) ^ p₃ * C_f_uni) *
            (1 + (l1Dist y z : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) * E_ball y *
            (quasilocalNorm p₄ y (weightedCommOp σ₀ (L y j ω))) ^ 2 := by
      intro y hy j ω
      obtain ⟨P_f, Q_f, w, hw_nn, ⟨hInt_hs, hEnt_le⟩, hInt_ql, hql_int_le⟩ :=
        hC3 s₀ hs₀ y hy (L y j ω) (C_op y j ω) (hL_herm y hy j ω) (hC_skew y hy j ω)
      -- Pointwise bound for any `R_A := weightedCommOp σ₀ A` via unitary conjugation + `hDec`:
      have hhs_sq_le : ∀ A : Op d q Λ,
          (hsNorm (embedCopySuperOp c (weightedCommOp σ₀ A) (Y_path s₀))) ^ 2 ≤
            C_dec * (C_conj_fin * C_conj_tail) ^ 2 *
              (quasilocalNorm p₂ y (weightedCommOp σ₀ A)) ^ 2 * E_ball y := by
        intro A
        let F_A : Fin m → SuperOp d q Λ := fun c' =>
          U_fin_inv.comp ((Function.update F_other c (W_tail s₀)) c')
        let F_Ainv : Fin m → SuperOp d q Λ := fun c' =>
          ((Function.update F_other_inv c (W_tail_inv s₀)) c').comp U_fin
        have hFA_u : ∀ c', IsDoubledUnitary (F_A c') := fun c' => by
          intro X Y'
          simp only [F_A, LinearMap.comp_apply]
          rw [hUfin_inv_u]
          by_cases hc' : c' = c
          · subst hc'; simp only [Function.update_self]; exact (hW_u s₀ hs₀).1 X Y'
          · simp only [Function.update_of_ne hc']; exact (hFother_u c').1 X Y'
        have hFA_inv : ∀ c', (F_A c').comp (F_Ainv c') = LinearMap.id := fun c' => by
          dsimp only [F_A, F_Ainv]
          let M1 : SuperOp d q Λ := (Function.update F_other c (W_tail s₀)) c'
          let M2 : SuperOp d q Λ := (Function.update F_other_inv c (W_tail_inv s₀)) c'
          have hmid : M1.comp M2 = LinearMap.id := by
            dsimp only [M1, M2]
            by_cases hc' : c' = c
            · subst hc'; simp [(hW_u s₀ hs₀).2.2.1]
            · simp [Function.update_of_ne hc', (hFother_u c').2.2.1]
          calc (U_fin_inv.comp M1).comp (M2.comp U_fin)
              = U_fin_inv.comp ((M1.comp M2).comp U_fin) := rfl
            _ = U_fin_inv.comp (LinearMap.id.comp U_fin) := by rw [hmid]
            _ = U_fin_inv.comp U_fin := by rw [LinearMap.id_comp]
            _ = LinearMap.id := hUfin_RL
        have hY_eq : Y_path s₀ = copyProd F_Ainv Y_bell := by
          rw [hY_rel s₀ hs₀, ← LinearMap.comp_apply, ← copyProd_comp]
        let T0 : SuperOp d q Λ :=
          (F_A c).comp ((weightedCommOp σ₀ A).comp (F_Ainv c))
        have hhs_eq : hsNorm (embedCopySuperOp c (weightedCommOp σ₀ A) (Y_path s₀)) =
            hsNorm (embedCopySuperOp c T0 Y_bell) := by
          rw [hY_eq, ← hsNorm_isDoubledUnitary (copyProd_isDoubledUnitary F_A hFA_u)]
          change hsNorm (((copyProd F_A).comp ((embedCopySuperOp c (weightedCommOp σ₀ A)).comp (copyProd F_Ainv))) Y_bell) = _
          rw [copyProd_conj_embedCopySuperOp c F_A F_Ainv hFA_inv (weightedCommOp σ₀ A)]
        have hT0_eq : T0 = U_fin_inv.comp
            (((W_tail s₀).comp ((weightedCommOp σ₀ A).comp (W_tail_inv s₀))).comp U_fin) := by
          dsimp only [T0, F_A, F_Ainv]
          simp only [Function.update_self]
          rfl
        have hT0_bell : T0 (bellState Λ) = 0 := by
          rw [hT0_eq]
          simp only [LinearMap.comp_apply, hUfin_bell]
          have hW_inv_map : W_tail_inv s₀ (gibbsPurif D_fin) = gibbsPurif D₀ := by
            rw [← hW_map s₀ hs₀]
            have := LinearMap.congr_fun (hW_u s₀ hs₀).2.2.2 (gibbsPurif D₀)
            simpa using this
          rw [hW_inv_map, weightedCommOp_gibbsPurif_eq_zero hD₀_herm A, map_zero, map_zero]
        have hql_T0 : quasilocalNorm ((d + 3 : ℕ) : ℝ) y T0 ≤
            C_conj_fin * C_conj_tail * quasilocalNorm p₂ y (weightedCommOp σ₀ A) := by
          rw [hT0_eq]
          calc quasilocalNorm ((d + 3 : ℕ) : ℝ) y
                (U_fin_inv.comp (((W_tail s₀).comp ((weightedCommOp σ₀ A).comp (W_tail_inv s₀))).comp U_fin))
              ≤ C_conj_fin * quasilocalNorm (((d + 3 : ℕ) : ℝ) + (d : ℝ)) y
                  ((W_tail s₀).comp ((weightedCommOp σ₀ A).comp (W_tail_inv s₀))) :=
                hConjFin y hy _
            _ ≤ C_conj_fin * (C_conj_tail * quasilocalNorm p₂ y (weightedCommOp σ₀ A)) :=
                mul_le_mul_of_nonneg_left (hConjTail s₀ hs₀ y hy _) hC_cf.le
            _ = C_conj_fin * C_conj_tail * quasilocalNorm p₂ y (weightedCommOp σ₀ A) := by ring
        rw [hhs_eq]
        refine le_trans (hDec y hy T0 hT0_bell) ?_
        have hsq : (quasilocalNorm ((d + 3 : ℕ) : ℝ) y T0) ^ 2 ≤
            (C_conj_fin * C_conj_tail) ^ 2 * (quasilocalNorm p₂ y (weightedCommOp σ₀ A)) ^ 2 := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (quasilocalNorm_nonneg _ _ _) hql_T0 2
        have h1 := mul_le_mul_of_nonneg_left hsq hC_dec.le
        have h2 := mul_le_mul_of_nonneg_right h1 (hE_nn y)
        calc C_dec * (quasilocalNorm ((d + 3 : ℕ) : ℝ) y T0) ^ 2 * E_ball y
            ≤ C_dec * ((C_conj_fin * C_conj_tail) ^ 2 *
                (quasilocalNorm p₂ y (weightedCommOp σ₀ A)) ^ 2) * E_ball y := h2
          _ = C_dec * (C_conj_fin * C_conj_tail) ^ 2 *
                (quasilocalNorm p₂ y (weightedCommOp σ₀ A)) ^ 2 * E_ball y := by ring
      have hα_le : ∀ α : ℝ,
          w α * ((hsNorm (embedCopySuperOp c (weightedCommOp σ₀ (P_f α)) (Y_path s₀))) ^ 2 +
                 (hsNorm (embedCopySuperOp c (weightedCommOp σ₀ (Q_f α)) (Y_path s₀))) ^ 2) ≤
          (C_dec * (C_conj_fin * C_conj_tail) ^ 2 * E_ball y) *
            (w α * ((quasilocalNorm p₂ y (weightedCommOp σ₀ (P_f α))) ^ 2 +
                    (quasilocalNorm p₂ y (weightedCommOp σ₀ (Q_f α))) ^ 2)) := by
        intro α
        have hP := hhs_sq_le (P_f α)
        have hQ := hhs_sq_le (Q_f α)
        have hsum : (hsNorm (embedCopySuperOp c (weightedCommOp σ₀ (P_f α)) (Y_path s₀))) ^ 2 +
            (hsNorm (embedCopySuperOp c (weightedCommOp σ₀ (Q_f α)) (Y_path s₀))) ^ 2 ≤
            (C_dec * (C_conj_fin * C_conj_tail) ^ 2 * E_ball y) *
              ((quasilocalNorm p₂ y (weightedCommOp σ₀ (P_f α))) ^ 2 +
               (quasilocalNorm p₂ y (weightedCommOp σ₀ (Q_f α))) ^ 2) := by
          linarith
        calc w α * _
            ≤ w α * ((C_dec * (C_conj_fin * C_conj_tail) ^ 2 * E_ball y) * _) :=
              mul_le_mul_of_nonneg_left hsum (hw_nn α)
          _ = (C_dec * (C_conj_fin * C_conj_tail) ^ 2 * E_ball y) * (w α * _) := by ring
      have hint_mono :
          ∫ α : ℝ, w α * ((hsNorm (embedCopySuperOp c (weightedCommOp σ₀ (P_f α)) (Y_path s₀))) ^ 2 +
                          (hsNorm (embedCopySuperOp c (weightedCommOp σ₀ (Q_f α)) (Y_path s₀))) ^ 2) ≤
          (C_dec * (C_conj_fin * C_conj_tail) ^ 2 * E_ball y) *
            ∫ α : ℝ, w α * ((quasilocalNorm p₂ y (weightedCommOp σ₀ (P_f α))) ^ 2 +
                            (quasilocalNorm p₂ y (weightedCommOp σ₀ (Q_f α))) ^ 2) := by
        rw [← MeasureTheory.integral_const_mul]
        exact MeasureTheory.integral_mono hInt_hs (hInt_ql.const_mul _) hα_le
      -- Bound `quasilocalNorm p₃ y (weightedCommOp σ₀ (C_op y j ω))` via `weightedCommOp_comm` + `quasilocalNorm_comm_le`:
      have hp₃_nn : 0 ≤ p₃ := by rw [hp₃_eq]; positivity
      have hcomm_C : quasilocalNorm p₃ y (weightedCommOp σ₀ (C_op y j ω)) ≤
          2 * (3 : ℝ) ^ p₃ * (1 + (l1Dist y z : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) *
            quasilocalNorm p₄ y (weightedCommOp σ₀ (L y j ω)) * C_f_uni := by
        dsimp only [C_op]
        rw [weightedCommOp_comm hσ₀_pos]
        have h1 := quasilocalNorm_comm_le hy hz hp₃_nn (by positivity : (0 : ℝ) ≤ ((d + 2 : ℕ) : ℝ))
          (weightedCommOp σ₀ (L y j ω)) (weightedCommOp σ₀ (f s₀))
        rw [← hp₄_eq] at h1
        refine le_trans h1 ?_
        exact mul_le_mul_of_nonneg_left (hf_ql s₀ hs₀)
          (mul_nonneg (by positivity) (quasilocalNorm_nonneg _ _ _))
      have hL_mono : quasilocalNorm p₃ y (weightedCommOp σ₀ (L y j ω)) ≤
          quasilocalNorm p₄ y (weightedCommOp σ₀ (L y j ω)) :=
        quasilocalNorm_mono_exp (by rw [hp₄_eq]; linarith [Nat.cast_nonneg (α := ℝ) (d + 2)]) hy _
      have hprod_le :
          quasilocalNorm p₃ y (weightedCommOp σ₀ (L y j ω)) *
            quasilocalNorm p₃ y (weightedCommOp σ₀ (C_op y j ω)) ≤
          2 * (3 : ℝ) ^ p₃ * (1 + (l1Dist y z : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) * C_f_uni *
            (quasilocalNorm p₄ y (weightedCommOp σ₀ (L y j ω))) ^ 2 := by
        have h1 := mul_le_mul hL_mono hcomm_C (quasilocalNorm_nonneg _ _ _) (quasilocalNorm_nonneg _ _ _)
        calc quasilocalNorm p₃ y (weightedCommOp σ₀ (L y j ω)) *
              quasilocalNorm p₃ y (weightedCommOp σ₀ (C_op y j ω))
            ≤ quasilocalNorm p₄ y (weightedCommOp σ₀ (L y j ω)) *
              (2 * (3 : ℝ) ^ p₃ * (1 + (l1Dist y z : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) *
                quasilocalNorm p₄ y (weightedCommOp σ₀ (L y j ω)) * C_f_uni) := h1
          _ = 2 * (3 : ℝ) ^ p₃ * (1 + (l1Dist y z : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) * C_f_uni *
              (quasilocalNorm p₄ y (weightedCommOp σ₀ (L y j ω))) ^ 2 := by ring
      have hfac_nn : 0 ≤ C_dec * (C_conj_fin * C_conj_tail) ^ 2 * E_ball y :=
        mul_nonneg (mul_nonneg hC_dec.le (sq_nonneg _)) (hE_nn y)
      calc |pairEntDeriv c D₀ (L y j ω) (C_op y j ω) (Y_path s₀)|
          ≤ (1 / 2 : ℝ) * ((C_dec * (C_conj_fin * C_conj_tail) ^ 2 * E_ball y) *
              (C_c3 * quasilocalNorm p₃ y (weightedCommOp σ₀ (L y j ω)) *
                quasilocalNorm p₃ y (weightedCommOp σ₀ (C_op y j ω)))) := by
            refine le_trans hEnt_le (mul_le_mul_of_nonneg_left ?_ (by norm_num))
            exact le_trans hint_mono (mul_le_mul_of_nonneg_left hql_int_le hfac_nn)
        _ ≤ (1 / 2 : ℝ) * ((C_dec * (C_conj_fin * C_conj_tail) ^ 2 * E_ball y) *
              (C_c3 * (2 * (3 : ℝ) ^ p₃ * (1 + (l1Dist y z : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) * C_f_uni *
                (quasilocalNorm p₄ y (weightedCommOp σ₀ (L y j ω))) ^ 2))) := by
            have h3 : C_c3 * quasilocalNorm p₃ y (weightedCommOp σ₀ (L y j ω)) *
                quasilocalNorm p₃ y (weightedCommOp σ₀ (C_op y j ω)) ≤
                C_c3 * (2 * (3 : ℝ) ^ p₃ * (1 + (l1Dist y z : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) * C_f_uni *
                  (quasilocalNorm p₄ y (weightedCommOp σ₀ (L y j ω))) ^ 2) := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod_le hC_c3.le
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hfac_nn) (by norm_num)
        _ = (C_dec * (C_conj_fin * C_conj_tail) ^ 2 * C_c3 * (3 : ℝ) ^ p₃ * C_f_uni) *
              (1 + (l1Dist y z : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) * E_ball y *
              (quasilocalNorm p₄ y (weightedCommOp σ₀ (L y j ω))) ^ 2 := by ring
    -- Integrability of `pairEntDeriv` from continuity + domination by `hL_int_ql`!
    have hInt_pair : ∀ y ∈ Λ, ∀ j, MeasureTheory.Integrable
        (fun ω : ℝ => pairEntDeriv c D₀ (L y j ω) (C_op y j ω) (Y_path s₀)) := by
      intro y hy j
      have hcont := pairEntDeriv_continuous c D₀ (f s₀) (Y_path s₀) (L y j) (hL_cont y hy j)
      refine ((hL_int_ql y hy j).const_mul
        ((C_dec * (C_conj_fin * C_conj_tail) ^ 2 * C_c3 * (3 : ℝ) ^ p₃ * C_f_uni) *
          (1 + (l1Dist y z : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) * E_ball y)).mono'
        hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs]
      exact hpair_bd y hy j ω
    -- Apply `CDL.cdl_lem_c3_path_deriv`!
    have hY_d : HasDerivWithinAt Y_path
        (embedCopySuperOp c (secondTransportGen D₀ (W s₀) (f s₀)) (Y_path s₀))
        (Set.Icc (0 : ℝ) 1) s₀ := hY_deriv s₀ hs₀
    have hΩ_d : HasDerivWithinAt (fun t => gibbsPurif (Dm t))
        (embedCopySuperOp c (secondTransportGen D₀ (W s₀) (f s₀)) (gibbsPurif (Dm s₀)))
        (Set.Icc (0 : ℝ) 1) s₀ := hΩ_deriv s₀ hs₀
    rw [embedCopySuperOp_decomp_eq c (secondTransportGen D₀ (W s₀) (f s₀)) W' K_ckg L C_op
      hG_decomp hInt_small hInt_big (Y_path s₀)] at hY_d
    rw [embedCopySuperOp_decomp_eq c (secondTransportGen D₀ (W s₀) (f s₀)) W' K_ckg L C_op
      hG_decomp hInt_small hInt_big (gibbsPurif (Dm s₀))] at hΩ_d
    have hF_deriv := CDL.cdl_lem_c3_path_deriv hm c I_A Λ z hz s₀ hs₀ D_other hD_other
      Y_path W' K_ckg L C_op hY_herm_norm hW'_skew
      (fun y hy j ω => ⟨hL_herm y hy j ω, hC_skew y hy j ω⟩)
      hInt_VC_norm hInt_big hInt_pair hY_d hΩ_d
    refine ⟨∑ y ∈ Λ, ∑ j : Fin K_ckg, ∫ ω : ℝ, pairEntDeriv c D₀ (L y j ω) (C_op y j ω) (Y_path s₀),
      hF_deriv, ?_⟩
    rw [Real.norm_eq_abs]
    calc |∑ y ∈ Λ, ∑ j : Fin K_ckg, ∫ ω : ℝ, pairEntDeriv c D₀ (L y j ω) (C_op y j ω) (Y_path s₀)|
        ≤ ∑ y ∈ Λ, |∑ j : Fin K_ckg, ∫ ω : ℝ, pairEntDeriv c D₀ (L y j ω) (C_op y j ω) (Y_path s₀)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y ∈ Λ, ∑ j : Fin K_ckg, |∫ ω : ℝ, pairEntDeriv c D₀ (L y j ω) (C_op y j ω) (Y_path s₀)| :=
          Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y ∈ Λ, ∑ j : Fin K_ckg,
            ∫ ω : ℝ, |pairEntDeriv c D₀ (L y j ω) (C_op y j ω) (Y_path s₀)| :=
          Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun j _ =>
            MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∑ y ∈ Λ, ∑ j : Fin K_ckg,
            ∫ ω : ℝ, ((C_dec * (C_conj_fin * C_conj_tail) ^ 2 * C_c3 * (3 : ℝ) ^ p₃ * C_f_uni) *
              (1 + (l1Dist y z : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) * E_ball y) *
              (quasilocalNorm p₄ y (weightedCommOp σ₀ (L y j ω))) ^ 2 := by
          refine Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun j _ => ?_
          exact MeasureTheory.integral_mono (hInt_pair y hy j).abs
            ((hL_int_ql y hy j).const_mul _) (hpair_bd y hy j)
      _ = ∑ y ∈ Λ, ((C_dec * (C_conj_fin * C_conj_tail) ^ 2 * C_c3 * (3 : ℝ) ^ p₃ * C_f_uni) *
            (1 + (l1Dist y z : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) * E_ball y) *
            ∑ j : Fin K_ckg, ∫ ω : ℝ, (quasilocalNorm p₄ y (weightedCommOp σ₀ (L y j ω))) ^ 2 := by
          apply Finset.sum_congr rfl; intro y _
          simp_rw [MeasureTheory.integral_const_mul]
          rw [← Finset.mul_sum]
      _ ≤ ∑ y ∈ Λ, ((C_dec * (C_conj_fin * C_conj_tail) ^ 2 * C_c3 * (3 : ℝ) ^ p₃ * C_f_uni) *
            (1 + (l1Dist y z : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) * E_ball y) * C_c5 := by
          refine Finset.sum_le_sum fun y hy => ?_
          exact mul_le_mul_of_nonneg_left (hL_sum_bd y hy)
            (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (hE_nn y))
      _ = M_bd := by
          dsimp only [M_bd, C_step]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro y _; ring
  -- Apply MVT on `Set.Icc (0 : ℝ) 1`!
  classical
  choose dF hdF_deriv hdF_bd using fun s : Set.Icc (0 : ℝ) 1 => hderiv_bd s.1 s.2
  let dF_ext : ℝ → ℝ := fun s => if hs : s ∈ Set.Icc (0 : ℝ) 1 then dF ⟨s, hs⟩ else 0
  have hdiff : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt F_ent (dF_ext s) (Set.Icc (0 : ℝ) 1) s :=
    fun s hs => by dsimp only [dF_ext]; simp only [hs, ↓reduceDIte]; exact hdF_deriv ⟨s, hs⟩
  have hbd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖dF_ext s‖ ≤ M_bd :=
    fun s hs => by dsimp only [dF_ext]; simp only [hs, ↓reduceDIte]; exact hdF_bd ⟨s, hs⟩
  have hcont : ContinuousOn F_ent (Set.Icc (0 : ℝ) 1) := fun s hs =>
    (hdiff s hs).continuousWithinAt
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := F_ent) (f' := dF_ext) (s := Set.Icc (0 : ℝ) 1) (C := M_bd)
    hdiff hbd (convex_Icc (0 : ℝ) 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simp only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt
  exact le_trans (le_abs_self _) hmvt

end SingleStepEntropyBound

/-! ### Section 6: Final Assembly of Theorem 7.2 from Section 6 -/

section FinalAssembly

/-- Packaged second-transport data for a fixed finite system `(I, Λ)`:
color-class ordered centers, smooth insertion ODE paths `U_k`, suffix products `U_suff`,
and tail unitaries `W_tail` with uniform `quasilocalNorm` conjugation bounds. -/
private structure SecondTransportData {d q r₀ : ℕ} {J : ℝ}
    (I : Interaction d q r₀ J) (Λ : Finset (Site d))
    (C_p c_p θ_p p₁ p₂ C_conj_tail : ℝ) where
  centers : List (Site d)
  centers_nodup : centers.Nodup
  centers_mem_iff : ∀ x : Site d, x ∈ centers ↔ x ∈ Λ
  W_k : Fin centers.length → ℝ → Op d q Λ
  f_k : Fin centers.length → ℝ → Op d q Λ
  P_k : Fin centers.length → ℝ → Op d q Λ
  U_k : Fin centers.length → ℝ → SuperOp d q Λ
  U_suff : ℕ → SuperOp d q Λ
  U_suff_inv : ℕ → SuperOp d q Λ
  W_tail : Fin centers.length → ℝ → SuperOp d q Λ
  W_tail_inv : Fin centers.length → ℝ → SuperOp d q Λ
  hWfP_k : ∀ k : Fin centers.length, ∀ s ∈ Set.Icc (0 : ℝ) 1,
    let D_k := partialInsertionHam (restrictInt72F I (centers.take (k.val + 1)).toFinset) Λ centers[k.val] s
    (W_k k s)ᴴ = -W_k k s ∧ (f_k k s).IsHermitian ∧ (P_k k s).IsHermitian ∧
    f_k k s = -(1 / 2 : ℂ) • adFunc D_k sechFn (P_k k s)
  hP_loc_k : ∀ k : Fin centers.length, ∀ s ∈ Set.Icc (0 : ℝ) 1,
    opNorm (P_k k s) ≤ C_p ∧
    ∀ R : ℕ, ∃ PR : Op d q (ball Λ centers[k.val] R),
      opNorm (P_k k s - embedOp (Finset.filter_subset _ _) PR) ≤
        C_p * Real.exp (-c_p * (R : ℝ) ^ θ_p)
  hU0_k : ∀ k : Fin centers.length, U_k k 0 = LinearMap.id
  hU_d_k : ∀ k : Fin centers.length, ∀ X : Op d q Λ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
    let D_k := partialInsertionHam (restrictInt72F I (centers.take (k.val + 1)).toFinset) Λ centers[k.val] s
    HasDerivWithinAt (fun t => U_k k t X) (secondTransportGen D_k (W_k k s) (f_k k s) (U_k k s X))
      (Set.Icc (0 : ℝ) 1) s
  hU_p_k : ∀ k : Fin centers.length, ∀ s ∈ Set.Icc (0 : ℝ) 1,
    let D_k (t : ℝ) := partialInsertionHam (restrictInt72F I (centers.take (k.val + 1)).toFinset) Λ centers[k.val] t
    IsDoubledUnitary (U_k k s) ∧ PreservesHermitian (U_k k s) ∧
    U_k k s (gibbsPurif (D_k 0)) = gibbsPurif (D_k s)
  hU_suff_props : ∀ j : ℕ,
    IsDoubledUnitary (U_suff j) ∧ IsDoubledUnitary (U_suff_inv j) ∧
    (U_suff j).comp (U_suff_inv j) = LinearMap.id ∧
    (U_suff_inv j).comp (U_suff j) = LinearMap.id ∧
    PreservesHermitian (U_suff j) ∧ PreservesHermitian (U_suff_inv j)
  hU_suff_step_inv : ∀ k : Fin centers.length,
    U_suff_inv k.val = (hsAdjoint (U_k k 1)).comp (U_suff_inv (k.val + 1))
  hU_suff_N : U_suff centers.length = LinearMap.id ∧ U_suff_inv centers.length = LinearMap.id
  hU_full_bell : U_suff 0 (bellState Λ) = gibbsPurif (inducedHam I Λ)
  hW_tail_inv_def : ∀ k : Fin centers.length, ∀ s : ℝ,
    W_tail_inv k s = (U_k k s).comp ((hsAdjoint (U_k k 1)).comp (U_suff_inv (k.val + 1)))
  hW_tail_props : ∀ k : Fin centers.length, ∀ s ∈ Set.Icc (0 : ℝ) 1,
    let D_k := partialInsertionHam (restrictInt72F I (centers.take (k.val + 1)).toFinset) Λ centers[k.val] s
    IsDoubledUnitary (W_tail k s) ∧ IsDoubledUnitary (W_tail_inv k s) ∧
    (W_tail k s).comp (W_tail_inv k s) = LinearMap.id ∧
    (W_tail_inv k s).comp (W_tail k s) = LinearMap.id ∧
    PreservesHermitian (W_tail k s) ∧ PreservesHermitian (W_tail_inv k s) ∧
    W_tail k s (gibbsPurif D_k) = gibbsPurif (inducedHam I Λ)
  hW_tail_conj_ql : ∀ k : Fin centers.length, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Λ, ∀ (T : SuperOp d q Λ),
    quasilocalNorm p₁ y ((W_tail k s).comp (T.comp (W_tail_inv k s))) ≤
      C_conj_tail * quasilocalNorm p₂ y T
  hU_full_conj_ql : ∀ y ∈ Λ, ∀ (T : SuperOp d q Λ),
    quasilocalNorm p₁ y ((U_suff 0).comp (T.comp (U_suff_inv 0))) ≤
      C_conj_tail * quasilocalNorm p₂ y T

private lemma prefSet_succ_props {d : ℕ} {centers : List (Site d)} (hnd : centers.Nodup)
    (k : Fin centers.length) :
    centers[k.val] ∈ (centers.take (k.val + 1)).toFinset ∧
    ((centers.take (k.val + 1)).toFinset).erase centers[k.val] = (centers.take k.val).toFinset := by
  have htake : centers.take (k.val + 1) = centers.take k.val ++ [centers[k.val]] :=
    List.take_succ_eq_append_getElem k.isLt
  have hmem : centers[k.val] ∈ (centers.take (k.val + 1)).toFinset := by
    rw [htake, List.mem_toFinset]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have hnot : centers[k.val] ∉ centers.take k.val := by
    have hnd_t : (centers.take (k.val + 1)).Nodup := hnd.take
    rw [htake, List.nodup_append] at hnd_t
    intro h
    exact hnd_t.2.2 _ h _ (List.mem_singleton_self _) rfl
  refine ⟨hmem, ?_⟩
  ext x
  simp only [Finset.mem_erase, List.mem_toFinset, htake, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨hne, hx | rfl⟩
    · exact hx
    · exact absurd rfl hne
  · intro hx
    exact ⟨fun heq => hnot (heq ▸ hx), Or.inl hx⟩

/-- Build the `SecondTransportData` for a given `(I, Λ)` from the Section 6 generator premise
and `Lemma 3.1` sparse-product bounds. -/
private lemma build_second_transport_data {d q r₀ : ℕ} {J : ℝ}
    (I : Interaction d q r₀ J) (Λ : Finset (Site d))
    (C_g c_g θ_g C_p c_p θ_p C_sp c_sp p₁ p₂ C_conj_tail : ℝ) (sep : ℕ)
    (hCg : 0 < C_g) (hcg : 0 < c_g) (hθg0 : 0 < θ_g) (hθg1 : θ_g ≤ 1)
    (hsep1 : 1 ≤ sep)
    (hgen : ∀ (A : Finset (Site d)) (_hA : A ⊆ Λ) (z : Site d), z ∈ A →
      let I_A := restrictInt72F I A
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
            superOpHSNorm (G s - Gr s) ≤ C_g * Real.exp (-c_g * (r : ℝ) ^ θ_g))))
    (hLem31 : ∀ (S : Finset (Site d)) (hS : S ⊆ Λ) (classes : List (List (Site d))),
      classes.length ≤ sep ^ d + 1 →
      (∀ cls ∈ classes, cls.Nodup ∧ (∀ x ∈ cls, x ∈ Λ) ∧
        (∀ x ∈ cls, ∀ y ∈ cls, x ≠ y → sep ≤ l1Dist x y)) →
      let centers := classes.flatten
      ∀ (V Vinv : Site d → SuperOp d q Λ),
        (∀ x ∈ centers, IsDoubledUnitary (V x) ∧ IsDoubledUnitary (Vinv x) ∧
          (V x).comp (Vinv x) = LinearMap.id ∧ (Vinv x).comp (V x) = LinearMap.id) →
        (∀ x ∈ centers, ∀ r : ℕ, ∃ Vr : SuperOp d q Λ,
          IsDoubledUnitary Vr ∧
          SuperOpSupportedIn (ball Λ x r) (Finset.filter_subset _ _) Vr ∧
          superOpHSNorm (V x - Vr) ≤ 2 * C_g * Real.exp (-c_g * (r : ℝ) ^ θ_g)) →
        let U := centers.foldl (fun acc x => (V x).comp acc) LinearMap.id
        let Uinv := centers.reverse.foldl (fun acc x => (Vinv x).comp acc) LinearMap.id
        ∀ (Φ : SuperOp d q Λ), SuperOpSupportedIn S hS Φ → ∀ (r : ℕ),
          ∃ Ψ₂ : SuperOp d q Λ,
            SuperOpSupportedIn (nbhd Λ S r) (Finset.filter_subset _ _) Ψ₂ ∧
            superOpHSNorm ((U.comp (Φ.comp Uinv)) - Ψ₂) ≤
              C_sp * (S.card : ℝ) * superOpHSNorm Φ * Real.exp (-c_sp * (r : ℝ) ^ θ_g))
    (hConjTail_all : ∀ (V Vinv : SuperOp d q Λ),
      IsDoubledUnitary V → IsDoubledUnitary Vinv →
      (∀ (S : Finset (Site d)) (hS : S ⊆ Λ) (Φ : SuperOp d q Λ),
        SuperOpSupportedIn S hS Φ → ∀ r : ℕ,
          ∃ Ψ : SuperOp d q Λ,
            SuperOpSupportedIn (nbhd Λ S r) (Finset.filter_subset _ _) Ψ ∧
            superOpHSNorm ((V.comp (Φ.comp Vinv)) - Ψ) ≤
              C_sp * (S.card : ℝ) * superOpHSNorm Φ * Real.exp (-c_sp * (r : ℝ) ^ θ_g)) →
      ∀ (y : Site d), y ∈ Λ → ∀ (T : SuperOp d q Λ),
        quasilocalNorm p₁ y (V.comp (T.comp Vinv)) ≤ C_conj_tail * quasilocalNorm p₂ y T) :
    Nonempty (SecondTransportData I Λ C_p c_p θ_p p₁ p₂ C_conj_tail) := by
  let keys : List (Fin d → ℤ) := (Λ.image (colorKey sep)).toList
  have hkeys_nd : keys.Nodup := Finset.nodup_toList _
  have hkeys_len : keys.length ≤ sep ^ d := by
    rw [Finset.length_toList]
    exact (proof_core_lattice_and_coloring.2.2.2.2.1 d sep (by omega)).2 Λ
  let classes : List (List (Site d)) :=
    keys.map fun k => (Λ.filter (fun x => colorKey sep x = k)).toList
  have hcls_len : classes.length ≤ sep ^ d + 1 := by
    dsimp only [classes]; rw [List.length_map]; omega
  have hcls_ok : ∀ cls ∈ classes, cls.Nodup ∧ (∀ x ∈ cls, x ∈ Λ) ∧
      (∀ x ∈ cls, ∀ y ∈ cls, x ≠ y → sep ≤ l1Dist x y) := by
    intro cls hcls
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hcls
    refine ⟨Finset.nodup_toList _, fun x hx => (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).1,
      fun x hx y hy hne => ?_⟩
    have ex := (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2
    have ey := (Finset.mem_filter.mp (Finset.mem_toList.mp hy)).2
    exact (proof_core_lattice_and_coloring.2.2.2.2.1 d sep (by omega)).1 x y hne (ex.trans ey.symm)
  let centers : List (Site d) := classes.flatten
  have hcenters_nodup : centers.Nodup := by
    have hpair : ∀ k₁ k₂ : Fin d → ℤ, k₁ ≠ k₂ →
        List.Disjoint (Λ.filter (fun x => colorKey sep x = k₁)).toList
          (Λ.filter (fun x => colorKey sep x = k₂)).toList := fun k₁ k₂ hne x hx1 hx2 => by
      have e1 := (Finset.mem_filter.mp (Finset.mem_toList.mp hx1)).2
      have e2 := (Finset.mem_filter.mp (Finset.mem_toList.mp hx2)).2
      exact hne (e1.symm.trans e2)
    have hgen : ∀ ks : List (Fin d → ℤ), ks.Nodup →
        (ks.map fun k => (Λ.filter (fun x => colorKey sep x = k)).toList).flatten.Nodup := by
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
        exact hpair k k' (fun h => hk_not (h ▸ hk')) hx1 hxl
    exact hgen keys hkeys_nd
  have hcenters_mem_iff : ∀ x : Site d, x ∈ centers ↔ x ∈ Λ := fun x => by
    simp only [centers, classes, List.mem_flatten, List.mem_map]
    constructor
    · rintro ⟨_, ⟨k, _, rfl⟩, hx⟩
      exact (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).1
    · intro hx
      refine ⟨(Λ.filter (fun z => colorKey sep z = colorKey sep x)).toList,
        ⟨colorKey sep x, Finset.mem_toList.mpr (Finset.mem_image_of_mem _ hx), rfl⟩,
        Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hx, rfl⟩)⟩
  have hcenters_toFinset : centers.toFinset = Λ := by
    ext x; simp [List.mem_toFinset, hcenters_mem_iff]
  have hpref_sub : ∀ j, (centers.take j).toFinset ⊆ Λ := fun j x hx =>
    (hcenters_mem_iff x).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  have hstep_ode : ∀ k : Fin centers.length,
      let A_k := (centers.take (k.val + 1)).toFinset
      let z_k := centers[k.val]
      let D_k (s : ℝ) := partialInsertionHam (restrictInt72F I A_k) Λ z_k s
      ∃ (W f P : ℝ → Op d q Λ) (U : ℝ → SuperOp d q Λ),
        (∀ s ∈ Set.Icc (0 : ℝ) 1, (W s)ᴴ = -W s ∧ (f s).IsHermitian ∧ (P s).IsHermitian ∧
          f s = -(1 / 2 : ℂ) • adFunc (D_k s) sechFn (P s)) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, opNorm (P s) ≤ C_p ∧
          ∀ R : ℕ, ∃ PR : Op d q (ball Λ z_k R),
            opNorm (P s - embedOp (Finset.filter_subset _ _) PR) ≤
              C_p * Real.exp (-c_p * (R : ℝ) ^ θ_p)) ∧
        U 0 = LinearMap.id ∧
        (∀ X : Op d q Λ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt (fun t => U t X) (secondTransportGen (D_k s) (W s) (f s) (U s X))
            (Set.Icc (0 : ℝ) 1) s) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1,
          IsDoubledUnitary (U s) ∧ PreservesHermitian (U s) ∧
          U s (gibbsPurif (D_k 0)) = gibbsPurif (D_k s)) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ r : ℕ, ∃ Ur : SuperOp d q Λ,
          IsDoubledUnitary Ur ∧
          SuperOpSupportedIn (ball Λ z_k r) (Finset.filter_subset _ _) Ur ∧
          superOpHSNorm (U s - Ur) ≤ C_g * Real.exp (-c_g * (r : ℝ) ^ θ_g)) := by
    intro k
    obtain ⟨W, f, P, hWfP, hP_loc, hG_cont, hΩ_d, hG_H, hG_sk, hG_loc⟩ :=
      hgen (centers.take (k.val + 1)).toFinset (hpref_sub (k.val + 1)) centers[k.val]
        (prefSet_succ_props hcenters_nodup k).1
    obtain ⟨U, hU0, hU_d, hU_p, hU_loc⟩ :=
      unitary_ode_path_Icc Λ centers[k.val]
        (fun s => gibbsPurif (partialInsertionHam (restrictInt72F I (centers.take (k.val + 1)).toFinset) Λ centers[k.val] s))
        (fun s => secondTransportGen (partialInsertionHam (restrictInt72F I (centers.take (k.val + 1)).toFinset) Λ centers[k.val] s) (W s) (f s))
        C_g c_g θ_g hCg hcg hθg0 hθg1 hG_cont hΩ_d hG_H hG_sk hG_loc
    exact ⟨W, f, P, U, hWfP, hP_loc, hU0, hU_d, hU_p, hU_loc⟩
  classical
  choose W_k f_k P_k U_k hWfP_k hP_loc_k hU0_k hU_d_k hU_p_k hU_loc_k using hstep_ode
  let V_full : Site d → SuperOp d q Λ := fun x =>
    if h : ∃ k : Fin centers.length, centers[k.val] = x then U_k h.choose 1 else LinearMap.id
  let V_full_inv : Site d → SuperOp d q Λ := fun x => hsAdjoint (V_full x)
  have hV_full_at : ∀ k : Fin centers.length, V_full centers[k.val] = U_k k 1 := by
    intro k
    have hex : ∃ k' : Fin centers.length, centers[k'.val] = centers[k.val] := ⟨k, rfl⟩
    dsimp only [V_full]
    simp only [hex, ↓reduceDIte]
    have heq : hex.choose = k := Fin.ext ((List.Nodup.getElem_inj_iff hcenters_nodup).mp hex.choose_spec)
    rw [heq]
  have hV_full_props : ∀ x ∈ centers,
      IsDoubledUnitary (V_full x) ∧ IsDoubledUnitary (V_full_inv x) ∧
      (V_full x).comp (V_full_inv x) = LinearMap.id ∧
      (V_full_inv x).comp (V_full x) = LinearMap.id ∧
      PreservesHermitian (V_full x) ∧ PreservesHermitian (V_full_inv x) := by
    intro x hx
    obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp hx
    let kf : Fin centers.length := ⟨k, hk_lt⟩
    rw [show centers[k] = centers[kf.val] from rfl]
    have hEq : V_full centers[kf.val] = U_k kf 1 := hV_full_at kf
    have h1 := hU_p_k kf 1 (Set.right_mem_Icc.mpr zero_le_one)
    obtain ⟨hL, hR, hAdj_u⟩ := hsAdjoint_comp_of_isDoubledUnitary h1.1
    have hAdj_H := hsAdjoint_preservesHermitian h1.1 h1.2.1
    dsimp only [V_full_inv]
    rw [hEq]
    exact ⟨h1.1, hAdj_u, hR, hL, h1.2.1, hAdj_H⟩
  have hV_full_loc : ∀ x ∈ centers, ∀ r : ℕ, ∃ Vr : SuperOp d q Λ,
      IsDoubledUnitary Vr ∧
      SuperOpSupportedIn (ball Λ x r) (Finset.filter_subset _ _) Vr ∧
      superOpHSNorm (V_full x - Vr) ≤ 2 * C_g * Real.exp (-c_g * (r : ℝ) ^ θ_g) := by
    intro x hx r
    obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp hx
    let kf : Fin centers.length := ⟨k, hk_lt⟩
    rw [show centers[k] = centers[kf.val] from rfl, hV_full_at kf]
    obtain ⟨Ur, h1, h2, h3⟩ := hU_loc_k kf 1 (Set.right_mem_Icc.mpr zero_le_one) r
    exact ⟨Ur, h1, h2, le_trans h3 (by nlinarith [Real.exp_pos (-c_g * (r : ℝ) ^ θ_g)])⟩
  let U_suff : ℕ → SuperOp d q Λ := fun j =>
    (centers.drop j).foldl (fun acc x => (V_full x).comp acc) LinearMap.id
  let U_suff_inv : ℕ → SuperOp d q Λ := fun j =>
    (centers.drop j).reverse.foldl (fun acc x => (V_full_inv x).comp acc) LinearMap.id
  have hU_suff_props : ∀ j : ℕ,
      IsDoubledUnitary (U_suff j) ∧ IsDoubledUnitary (U_suff_inv j) ∧
      (U_suff j).comp (U_suff_inv j) = LinearMap.id ∧
      (U_suff_inv j).comp (U_suff j) = LinearMap.id ∧
      PreservesHermitian (U_suff j) ∧ PreservesHermitian (U_suff_inv j) := fun j =>
    foldl_doubled_unitary_props (centers.drop j) V_full V_full_inv
      (fun x hx => hV_full_props x (List.mem_of_mem_drop hx))
  have hU_suff_step : ∀ k : Fin centers.length,
      U_suff k.val = (U_suff (k.val + 1)).comp (U_k k 1) ∧
      U_suff_inv k.val = (hsAdjoint (U_k k 1)).comp (U_suff_inv (k.val + 1)) := by
    intro k
    have hdrop : centers.drop k.val = centers[k.val] :: centers.drop (k.val + 1) :=
      List.drop_eq_getElem_cons k.isLt
    constructor
    · dsimp only [U_suff]
      rw [hdrop, List.foldl_cons, LinearMap.comp_id, hV_full_at k, foldl_comp_right]
    · dsimp only [U_suff_inv]
      rw [hdrop, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [V_full_inv]; rw [hV_full_at k]
  have hU_suff_N : U_suff centers.length = LinearMap.id ∧ U_suff_inv centers.length = LinearMap.id := by
    dsimp only [U_suff, U_suff_inv]; simp
  have hU_suff_map : ∀ j ≤ centers.length,
      U_suff j (gibbsPurif (inducedHam (restrictInt72F I (centers.take j).toFinset) Λ)) =
        gibbsPurif (inducedHam I Λ) := by
    intro j hj
    induction hrem : centers.length - j generalizing j with
    | zero =>
      have hjN : j = centers.length := by omega
      subst hjN
      rw [hU_suff_N.1, LinearMap.id_apply, List.take_length, hcenters_toFinset, inducedHam_restrictInt72F_self]
    | succ t ih =>
      have hjlt : j < centers.length := by omega
      let kf : Fin centers.length := ⟨j, hjlt⟩
      have h0 := partialInsertionHam_restrictInt72F_zero I Λ (centers.take (j + 1)).toFinset centers[j]
      rw [(prefSet_succ_props hcenters_nodup kf).2] at h0
      have h1 := partialInsertionHam_one_72f (restrictInt72F I (centers.take (j + 1)).toFinset) Λ centers[j]
      have hUk := (hU_p_k kf 1 (Set.right_mem_Icc.mpr zero_le_one)).2.2
      change U_k kf 1 (gibbsPurif (partialInsertionHam (restrictInt72F I (centers.take (j + 1)).toFinset) Λ centers[j] 0)) =
        gibbsPurif (partialInsertionHam (restrictInt72F I (centers.take (j + 1)).toFinset) Λ centers[j] 1) at hUk
      rw [h0, h1] at hUk
      rw [(hU_suff_step kf).1, LinearMap.comp_apply, hUk]
      exact ih (j + 1) (by omega) (by omega)
  have hU_full_bell : U_suff 0 (bellState Λ) = gibbsPurif (inducedHam I Λ) := by
    have h := hU_suff_map 0 (Nat.zero_le _)
    rw [List.take_zero, List.toFinset_nil, inducedHam_restrictInt72F_empty, gibbsPurif_zero_eq_bellState] at h
    exact h
  let W_tail : Fin centers.length → ℝ → SuperOp d q Λ := fun k s =>
    (U_suff (k.val + 1)).comp ((U_k k 1).comp (hsAdjoint (U_k k s)))
  let W_tail_inv : Fin centers.length → ℝ → SuperOp d q Λ := fun k s =>
    (U_k k s).comp ((hsAdjoint (U_k k 1)).comp (U_suff_inv (k.val + 1)))
  have hW_tail_props : ∀ k : Fin centers.length, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      let D_k := partialInsertionHam (restrictInt72F I (centers.take (k.val + 1)).toFinset) Λ centers[k.val] s
      IsDoubledUnitary (W_tail k s) ∧ IsDoubledUnitary (W_tail_inv k s) ∧
      (W_tail k s).comp (W_tail_inv k s) = LinearMap.id ∧
      (W_tail_inv k s).comp (W_tail k s) = LinearMap.id ∧
      PreservesHermitian (W_tail k s) ∧ PreservesHermitian (W_tail_inv k s) ∧
      W_tail k s (gibbsPurif D_k) = gibbsPurif (inducedHam I Λ) := by
    intro k s hs
    have hsuff := hU_suff_props (k.val + 1)
    have h1 := hU_p_k k 1 (Set.right_mem_Icc.mpr zero_le_one)
    have hs_p := hU_p_k k s hs
    obtain ⟨h1L, h1R, h1adj_u⟩ := hsAdjoint_comp_of_isDoubledUnitary h1.1
    obtain ⟨hsL, hsR, hsadj_u⟩ := hsAdjoint_comp_of_isDoubledUnitary hs_p.1
    have h1adj_H := hsAdjoint_preservesHermitian h1.1 h1.2.1
    have hsadj_H := hsAdjoint_preservesHermitian hs_p.1 hs_p.2.1
    refine ⟨fun X Y' => by simp only [W_tail, LinearMap.comp_apply]; rw [hsuff.1, h1.1, hsadj_u],
      fun X Y' => by simp only [W_tail_inv, LinearMap.comp_apply]; rw [hs_p.1, h1adj_u, hsuff.2.1],
      ?_, ?_,
      fun X => by simp only [W_tail, LinearMap.comp_apply]; rw [hsadj_H, h1.2.1, hsuff.2.2.2.2.1],
      fun X => by simp only [W_tail_inv, LinearMap.comp_apply]; rw [hsuff.2.2.2.2.2, h1adj_H, hs_p.2.1],
      ?_⟩
    · calc ((U_suff (k.val + 1)).comp ((U_k k 1).comp (hsAdjoint (U_k k s)))).comp
            ((U_k k s).comp ((hsAdjoint (U_k k 1)).comp (U_suff_inv (k.val + 1))))
          = (U_suff (k.val + 1)).comp ((U_k k 1).comp (((hsAdjoint (U_k k s)).comp (U_k k s)).comp
              ((hsAdjoint (U_k k 1)).comp (U_suff_inv (k.val + 1))))) := rfl
        _ = (U_suff (k.val + 1)).comp (((U_k k 1).comp (hsAdjoint (U_k k 1))).comp (U_suff_inv (k.val + 1))) := by
            rw [hsL, LinearMap.id_comp]; rfl
        _ = (U_suff (k.val + 1)).comp (U_suff_inv (k.val + 1)) := by rw [h1R, LinearMap.id_comp]
        _ = LinearMap.id := hsuff.2.2.1
    · calc ((U_k k s).comp ((hsAdjoint (U_k k 1)).comp (U_suff_inv (k.val + 1)))).comp
            ((U_suff (k.val + 1)).comp ((U_k k 1).comp (hsAdjoint (U_k k s))))
          = (U_k k s).comp ((hsAdjoint (U_k k 1)).comp (((U_suff_inv (k.val + 1)).comp (U_suff (k.val + 1))).comp
              ((U_k k 1).comp (hsAdjoint (U_k k s))))) := rfl
        _ = (U_k k s).comp ((((hsAdjoint (U_k k 1)).comp (U_k k 1)).comp (hsAdjoint (U_k k s)))) := by
            rw [hsuff.2.2.2.1, LinearMap.id_comp]; rfl
        _ = (U_k k s).comp (hsAdjoint (U_k k s)) := by rw [h1L, LinearMap.id_comp]
        _ = LinearMap.id := hsR
    · dsimp only [W_tail]
      simp only [LinearMap.comp_apply]
      have hstep_s : hsAdjoint (U_k k s)
          (gibbsPurif (partialInsertionHam (restrictInt72F I (centers.take (k.val + 1)).toFinset) Λ centers[k.val] s)) =
          gibbsPurif (partialInsertionHam (restrictInt72F I (centers.take (k.val + 1)).toFinset) Λ centers[k.val] 0) := by
        rw [← hs_p.2.2]
        have := LinearMap.congr_fun hsL
          (gibbsPurif (partialInsertionHam (restrictInt72F I (centers.take (k.val + 1)).toFinset) Λ centers[k.val] 0))
        simpa using this
      rw [hstep_s, h1.2.2]
      dsimp only
      rw [partialInsertionHam_one_72f]
      exact hU_suff_map (k.val + 1) k.isLt
  have hW_tail_conj_ql : ∀ k : Fin centers.length, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Λ, ∀ (T : SuperOp d q Λ),
      quasilocalNorm p₁ y ((W_tail k s).comp (T.comp (W_tail_inv k s))) ≤
        C_conj_tail * quasilocalNorm p₂ y T := by
    intro k s hs y hy T
    have hWp := hW_tail_props k s hs
    refine hConjTail_all (W_tail k s) (W_tail_inv k s) hWp.1 hWp.2.1 ?_ y hy T
    intro S hS Φ hΦ r
    obtain ⟨suff_cls, hsuff_len, hsuff_flat, hsuff_mem⟩ := suffix_classes_of_drop classes (k.val + 1)
    let cls_tail : List (List (Site d)) := [centers[k.val]] :: suff_cls
    have hcls_t_len : cls_tail.length ≤ sep ^ d + 1 := by
      dsimp only [cls_tail]
      rw [List.length_cons]
      have : classes.length ≤ sep ^ d := by dsimp only [classes]; rw [List.length_map]; exact hkeys_len
      omega
    have hcls_t_ok : ∀ cls ∈ cls_tail, cls.Nodup ∧ (∀ x ∈ cls, x ∈ Λ) ∧
        (∀ x ∈ cls, ∀ z ∈ cls, x ≠ z → sep ≤ l1Dist x z) := by
      intro cls hcls
      rcases List.mem_cons.mp hcls with rfl | hrest
      · refine ⟨List.nodup_singleton _, fun x hx => ?_, fun x hx z hz hne => ?_⟩
        · rw [List.mem_singleton.mp hx]
          exact (hcenters_mem_iff _).mp (List.getElem_mem k.isLt)
        · rw [List.mem_singleton.mp hx, List.mem_singleton.mp hz] at hne
          exact absurd rfl hne
      · obtain ⟨cls₀, hcls₀, t, rfl⟩ := hsuff_mem cls hrest
        have h0 := hcls_ok cls₀ hcls₀
        exact ⟨h0.1.drop, fun x hx => h0.2.1 x (List.mem_of_mem_drop hx),
          fun x hx z hz hne => h0.2.2 x (List.mem_of_mem_drop hx) z (List.mem_of_mem_drop hz) hne⟩
    let V_t : Site d → SuperOp d q Λ := fun x =>
      if x = centers[k.val] then (U_k k 1).comp (hsAdjoint (U_k k s)) else V_full x
    let V_t_inv : Site d → SuperOp d q Λ := fun x =>
      if x = centers[k.val] then (U_k k s).comp (hsAdjoint (U_k k 1)) else V_full_inv x
    have hflat_eq : cls_tail.flatten = centers[k.val] :: centers.drop (k.val + 1) := by
      simp [cls_tail, hsuff_flat, centers]
    have hz_not_drop : centers[k.val] ∉ centers.drop (k.val + 1) := by
      have hnd : (centers.drop k.val).Nodup := hcenters_nodup.drop
      rw [List.drop_eq_getElem_cons k.isLt, List.nodup_cons] at hnd
      exact hnd.1
    have hVt_u : ∀ x ∈ cls_tail.flatten, IsDoubledUnitary (V_t x) ∧ IsDoubledUnitary (V_t_inv x) ∧
        (V_t x).comp (V_t_inv x) = LinearMap.id ∧ (V_t_inv x).comp (V_t x) = LinearMap.id := by
      intro x hx
      rw [hflat_eq, List.mem_cons] at hx
      rcases hx with rfl | hdrop
      · simp only [V_t, V_t_inv, ↓reduceIte]
        have h1 := hU_p_k k 1 (Set.right_mem_Icc.mpr zero_le_one)
        have h2 := hU_p_k k s hs
        obtain ⟨h1L, h1R, h1a⟩ := hsAdjoint_comp_of_isDoubledUnitary h1.1
        obtain ⟨h2L, h2R, h2a⟩ := hsAdjoint_comp_of_isDoubledUnitary h2.1
        refine ⟨fun X Y' => by simp only [LinearMap.comp_apply]; rw [h1.1, h2a],
          fun X Y' => by simp only [LinearMap.comp_apply]; rw [h2.1, h1a], ?_, ?_⟩
        · calc ((U_k k 1).comp (hsAdjoint (U_k k s))).comp ((U_k k s).comp (hsAdjoint (U_k k 1)))
              = (U_k k 1).comp (((hsAdjoint (U_k k s)).comp (U_k k s)).comp (hsAdjoint (U_k k 1))) := rfl
            _ = (U_k k 1).comp (hsAdjoint (U_k k 1)) := by rw [h2L, LinearMap.id_comp]
            _ = LinearMap.id := h1R
        · calc ((U_k k s).comp (hsAdjoint (U_k k 1))).comp ((U_k k 1).comp (hsAdjoint (U_k k s)))
              = (U_k k s).comp (((hsAdjoint (U_k k 1)).comp (U_k k 1)).comp (hsAdjoint (U_k k s))) := rfl
            _ = (U_k k s).comp (hsAdjoint (U_k k s)) := by rw [h1L, LinearMap.id_comp]
            _ = LinearMap.id := h2R
      · have hne : x ≠ centers[k.val] := fun h => hz_not_drop (h ▸ hdrop)
        simp only [V_t, V_t_inv, hne, ↓reduceIte]
        have hfp := hV_full_props x (List.mem_of_mem_drop hdrop)
        exact ⟨hfp.1, hfp.2.1, hfp.2.2.1, hfp.2.2.2.1⟩
    have hVt_loc : ∀ x ∈ cls_tail.flatten, ∀ r' : ℕ, ∃ Vr : SuperOp d q Λ,
        IsDoubledUnitary Vr ∧
        SuperOpSupportedIn (ball Λ x r') (Finset.filter_subset _ _) Vr ∧
        superOpHSNorm (V_t x - Vr) ≤ 2 * C_g * Real.exp (-c_g * (r' : ℝ) ^ θ_g) := by
      intro x hx r'
      rw [hflat_eq, List.mem_cons] at hx
      rcases hx with rfl | hdrop
      · simp only [V_t, ↓reduceIte]
        have hres := step_unitary_approx_comp
          (hU_p_k k 1 (Set.right_mem_Icc.mpr zero_le_one)).1 (hU_p_k k s hs).1 r'
          (hU_loc_k k 1 (Set.right_mem_Icc.mpr zero_le_one) r')
          (hU_loc_k k s hs r')
        simpa only [mul_assoc] using hres
      · have hne : x ≠ centers[k.val] := fun h => hz_not_drop (h ▸ hdrop)
        simp only [V_t, hne, ↓reduceIte]
        exact hV_full_loc x (List.mem_of_mem_drop hdrop) r'
    have hU_eq : cls_tail.flatten.foldl (fun acc x => (V_t x).comp acc) LinearMap.id = W_tail k s := by
      rw [hflat_eq, List.foldl_cons, LinearMap.comp_id]
      simp only [V_t, ↓reduceIte]
      have hcongr : ∀ (L : List (Site d)) (init : SuperOp d q Λ), (∀ x ∈ L, x ≠ centers[k.val]) →
          L.foldl (fun acc x => (V_t x).comp acc) init = L.foldl (fun acc x => (V_full x).comp acc) init := by
        intro L; induction L with
        | nil => intro _ _; rfl
        | cons a as iha =>
          intro init hne
          have ha : a ≠ centers[k.val] := hne a (List.mem_cons_self ..)
          simp only [List.foldl_cons, V_t, ha, ↓reduceIte]
          exact iha _ fun z hz => hne z (List.mem_cons_of_mem a hz)
      rw [hcongr (centers.drop (k.val + 1)) _ (fun x hx h => hz_not_drop (h ▸ hx)), foldl_comp_right]
    have hUinv_eq : cls_tail.flatten.reverse.foldl (fun acc x => (V_t_inv x).comp acc) LinearMap.id =
        W_tail_inv k s := by
      rw [hflat_eq, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [V_t_inv, ↓reduceIte]
      have hcongr : ∀ (L : List (Site d)) (init : SuperOp d q Λ), (∀ x ∈ L, x ≠ centers[k.val]) →
          L.foldl (fun acc x => (V_t_inv x).comp acc) init =
            L.foldl (fun acc x => (V_full_inv x).comp acc) init := by
        intro L; induction L with
        | nil => intro _ _; rfl
        | cons a as iha =>
          intro init hne
          have ha : a ≠ centers[k.val] := hne a (List.mem_cons_self ..)
          simp only [List.foldl_cons, V_t_inv, ha, ↓reduceIte]
          exact iha _ fun z hz => hne z (List.mem_cons_of_mem a hz)
      rw [hcongr (centers.drop (k.val + 1)).reverse _
        (fun x hx h => hz_not_drop (h ▸ (List.mem_reverse.mp hx)))]
      rfl
    have hres := hLem31 S hS cls_tail hcls_t_len hcls_t_ok V_t V_t_inv hVt_u hVt_loc Φ hΦ r
    rwa [hU_eq, hUinv_eq] at hres
  have hU_full_conj_ql : ∀ y ∈ Λ, ∀ (T : SuperOp d q Λ),
      quasilocalNorm p₁ y ((U_suff 0).comp (T.comp (U_suff_inv 0))) ≤
        C_conj_tail * quasilocalNorm p₂ y T := by
    intro y hy T
    have hUp := hU_suff_props 0
    refine hConjTail_all (U_suff 0) (U_suff_inv 0) hUp.1 hUp.2.1 ?_ y hy T
    intro S hS Φ hΦ r
    have hres := hLem31 S hS classes hcls_len hcls_ok V_full V_full_inv
      (fun x hx => let h := hV_full_props x hx; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
      hV_full_loc Φ hΦ r
    simpa only [U_suff, U_suff_inv, List.drop_zero, centers] using hres
  exact ⟨{
    centers := centers
    centers_nodup := hcenters_nodup
    centers_mem_iff := hcenters_mem_iff
    W_k := W_k
    f_k := f_k
    P_k := P_k
    U_k := U_k
    U_suff := U_suff
    U_suff_inv := U_suff_inv
    W_tail := W_tail
    W_tail_inv := W_tail_inv
    hWfP_k := hWfP_k
    hP_loc_k := hP_loc_k
    hU0_k := hU0_k
    hU_d_k := hU_d_k
    hU_p_k := hU_p_k
    hU_suff_props := hU_suff_props
    hU_suff_step_inv := fun k => (hU_suff_step k).2
    hU_suff_N := hU_suff_N
    hU_full_bell := hU_full_bell
    hW_tail_inv_def := fun _ _ => rfl
    hW_tail_props := hW_tail_props
    hW_tail_conj_ql := hW_tail_conj_ql
    hU_full_conj_ql := hU_full_conj_ql
  }⟩

/-- Base-case `D = 0` relative entropy reduced into the first-transport frame `Y_bell`. -/
private lemma base_case_first_transport_le {m d q : ℕ}
    (hd : 1 ≤ d) (Λ : Finset (Site d)) (RD : TraceDerivativeFacts)
    (D : Op d q Λ) (U_fin U_fin_inv U_full U_full_inv : SuperOp d q Λ)
    (hUfin_inv_u : IsDoubledUnitary U_fin_inv)
    (hUfin_RL : U_fin_inv.comp U_fin = LinearMap.id)
    (hUfin_bell : U_fin (bellState Λ) = gibbsPurif D)
    (hUfull_u : IsDoubledUnitary U_full) (hUfull_inv_u : IsDoubledUnitary U_full_inv)
    (hUfull_LR : U_full.comp U_full_inv = LinearMap.id)
    (hUfull_RL : U_full_inv.comp U_full = LinearMap.id)
    (hUfull_inv_H : PreservesHermitian U_full_inv)
    (hUfull_bell : U_full (bellState Λ) = gibbsPurif D)
    (Y Y_bell : TensorOp m d q Λ)
    (hY_herm : Y.IsHermitian) (hY_norm : hsNorm Y = 1)
    (hY_eq_Ufin : Y = copyProd (fun _ => U_fin) Y_bell)
    (p₁ p₂ C_dec C_conj_fin C_conj_tail : ℝ)
    (hC_dec : 0 < C_dec) (hC_cf : 0 < C_conj_fin) (hC_ct : 0 < C_conj_tail)
    (hDec : ∀ (c : Fin m) (x : Site d), x ∈ Λ → ∀ (T0 : SuperOp d q Λ), T0 (bellState Λ) = 0 →
      (hsNorm (embedCopySuperOp c T0 Y_bell)) ^ 2 ≤
        C_dec * (quasilocalNorm ((d + 3 : ℕ) : ℝ) x T0) ^ 2 *
          ∑ s ∈ Finset.range (diam Λ + 2),
            (1 + (s : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) *
              ∑ z ∈ ball Λ x s, (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj z) Y_bell)) ^ 2)
    (hConjFin : ∀ (x : Site d), x ∈ Λ → ∀ (T : SuperOp d q Λ),
      quasilocalNorm ((d + 3 : ℕ) : ℝ) x (U_fin_inv.comp (T.comp U_fin)) ≤
        C_conj_fin * quasilocalNorm p₁ x T)
    (hConjFull : ∀ (x : Site d), x ∈ Λ → ∀ (T : SuperOp d q Λ),
      quasilocalNorm p₁ x (U_full.comp (T.comp U_full_inv)) ≤
        C_conj_tail * quasilocalNorm p₂ x T) :
    let Y_start := copyProd (fun _ => U_full_inv) Y
    let C_base_0 := (q : ℝ) * Real.log 2 + 2 * (2 + Real.log 2)
    relEnt (Y_start * Y_start) (gibbsState (0 : TensorOp m d q Λ)) ≤
      (C_base_0 * C_dec * (2 * C_conj_fin * C_conj_tail) ^ 2 * (2 : ℝ) ^ (d + 1)) *
        ∑ c : Fin m, ∑ x ∈ Λ,
          (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj x) Y_bell)) ^ 2 := by
  intro Y_start C_base_0
  have hC_base_0_pos : 0 < C_base_0 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp only [C_base_0]; positivity
  have hY_start_herm : Y_start.IsHermitian := by
    change (copyProd (fun _ => U_full_inv) Y)ᴴ = _
    rw [← copyProd_preservesHermitian (fun _ => U_full_inv) (fun _ => hUfull_inv_H) Y, hY_herm.eq]
  have hY_start_norm : hsNorm Y_start = 1 := by
    rw [hsNorm_isDoubledUnitary (copyProd_isDoubledUnitary (fun _ => U_full_inv) (fun _ => hUfull_inv_u)),
      hY_norm]
  have h0 := base_case_zero_tensor_l2_lsi hd Λ RD Y_start hY_start_herm hY_start_norm
  let F_b : Fin m → SuperOp d q Λ := fun _ => U_fin_inv.comp U_full
  let F_binv : Fin m → SuperOp d q Λ := fun _ => U_full_inv.comp U_fin
  have hFb_u : ∀ c', IsDoubledUnitary (F_b c') := fun _ X Y' => by
    simp only [F_b, LinearMap.comp_apply]; rw [hUfin_inv_u, hUfull_u]
  have hFb_inv : ∀ c', (F_b c').comp (F_binv c') = LinearMap.id := fun _ => by
    calc (U_fin_inv.comp U_full).comp (U_full_inv.comp U_fin)
        = U_fin_inv.comp ((U_full.comp U_full_inv).comp U_fin) := rfl
      _ = U_fin_inv.comp (LinearMap.id.comp U_fin) := by rw [hUfull_LR]
      _ = U_fin_inv.comp U_fin := by rw [LinearMap.id_comp]
      _ = LinearMap.id := hUfin_RL
  have hYs_eq : Y_start = copyProd F_binv Y_bell := by
    dsimp only [Y_start]; rw [hY_eq_Ufin, ← LinearMap.comp_apply, ← copyProd_comp]
  have hinv_b : U_full_inv (gibbsPurif D) = bellState Λ := by
    rw [← hUfull_bell]
    have := LinearMap.congr_fun hUfull_RL (bellState Λ)
    simpa using this
  have hper_copy : ∀ c : Fin m,
      ∑ x ∈ Λ, (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj x) Y_start)) ^ 2 ≤
        C_dec * (2 * C_conj_fin * C_conj_tail) ^ 2 * (2 : ℝ) ^ (d + 1) *
          ∑ x ∈ Λ, (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj x) Y_bell)) ^ 2 := by
    intro c
    have hper_site : ∀ x ∈ Λ,
        (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj x) Y_start)) ^ 2 ≤
          C_dec * (2 * C_conj_fin * C_conj_tail) ^ 2 *
            ∑ s ∈ Finset.range (diam Λ + 2),
              (1 + (s : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) *
                ∑ z ∈ ball Λ x s, (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj z) Y_bell)) ^ 2 := by
      intro x hx
      let T_mid : SuperOp d q Λ := U_full.comp ((LinearMap.id - bellProj x).comp U_full_inv)
      let T0_b : SuperOp d q Λ := U_fin_inv.comp (T_mid.comp U_fin)
      have hhs_eq : hsNorm (embedCopySuperOp c (LinearMap.id - bellProj x) Y_start) =
          hsNorm (embedCopySuperOp c T0_b Y_bell) := by
        rw [hYs_eq, ← hsNorm_isDoubledUnitary (copyProd_isDoubledUnitary F_b hFb_u)]
        have h1 : copyProd F_b (embedCopySuperOp c (LinearMap.id - bellProj x) (copyProd F_binv Y_bell)) =
            embedCopySuperOp c ((F_b c).comp ((LinearMap.id - bellProj x).comp (F_binv c))) Y_bell := by
          change ((copyProd F_b).comp ((embedCopySuperOp c (LinearMap.id - bellProj x)).comp (copyProd F_binv))) Y_bell = _
          rw [copyProd_conj_embedCopySuperOp c F_b F_binv hFb_inv (LinearMap.id - bellProj x)]
        rw [h1]
        rfl
      have hT0_bell : T0_b (bellState Λ) = 0 := by
        dsimp only [T0_b, T_mid]
        simp only [LinearMap.comp_apply, hUfin_bell, hinv_b, LinearMap.sub_apply,
          LinearMap.id_apply, bellProj_bellState hx, sub_self, map_zero]
      have hql_mid : quasilocalNorm p₁ x T_mid ≤ C_conj_tail * 2 :=
        le_trans (hConjFull x hx (LinearMap.id - bellProj x))
          (mul_le_mul_of_nonneg_left (quasilocalNorm_id_sub_bellProj_le p₂ hx) hC_ct.le)
      have hql_T0 : quasilocalNorm ((d + 3 : ℕ) : ℝ) x T0_b ≤ 2 * C_conj_fin * C_conj_tail := by
        calc quasilocalNorm ((d + 3 : ℕ) : ℝ) x T0_b
            ≤ C_conj_fin * quasilocalNorm p₁ x T_mid := hConjFin x hx T_mid
          _ ≤ C_conj_fin * (C_conj_tail * 2) := mul_le_mul_of_nonneg_left hql_mid hC_cf.le
          _ = 2 * C_conj_fin * C_conj_tail := by ring
      rw [hhs_eq]
      refine le_trans (hDec c x hx T0_b hT0_bell) ?_
      have hsq : (quasilocalNorm ((d + 3 : ℕ) : ℝ) x T0_b) ^ 2 ≤ (2 * C_conj_fin * C_conj_tail) ^ 2 :=
        pow_le_pow_left₀ (quasilocalNorm_nonneg _ _ _) hql_T0 2
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hC_dec.le)
        (Finset.sum_nonneg fun s _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    calc ∑ x ∈ Λ, (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj x) Y_start)) ^ 2
        ≤ ∑ x ∈ Λ, C_dec * (2 * C_conj_fin * C_conj_tail) ^ 2 *
            ∑ s ∈ Finset.range (diam Λ + 2),
              (1 + (s : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) *
                ∑ z ∈ ball Λ x s, (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj z) Y_bell)) ^ 2 :=
          Finset.sum_le_sum hper_site
      _ = C_dec * (2 * C_conj_fin * C_conj_tail) ^ 2 *
            ∑ x ∈ Λ, ∑ s ∈ Finset.range (diam Λ + 2),
              (1 + (s : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) *
                ∑ z ∈ ball Λ x s, (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj z) Y_bell)) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ C_dec * (2 * C_conj_fin * C_conj_tail) ^ 2 *
            ((2 : ℝ) ^ (d + 1) * ∑ z ∈ Λ, (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj z) Y_bell)) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (sum_ballExc_swap_le Λ (fun z => (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj z) Y_bell)) ^ 2)
              (fun _ _ => sq_nonneg _))
            (by positivity)
      _ = C_dec * (2 * C_conj_fin * C_conj_tail) ^ 2 * (2 : ℝ) ^ (d + 1) *
            ∑ x ∈ Λ, (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj x) Y_bell)) ^ 2 := by ring
  calc relEnt (Y_start * Y_start) (gibbsState (0 : TensorOp m d q Λ))
      ≤ C_base_0 * ∑ c : Fin m, ∑ x ∈ Λ,
          (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj x) Y_start)) ^ 2 := h0
    _ ≤ C_base_0 * ∑ c : Fin m,
          (C_dec * (2 * C_conj_fin * C_conj_tail) ^ 2 * (2 : ℝ) ^ (d + 1) *
            ∑ x ∈ Λ, (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj x) Y_bell)) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hper_copy c) hC_base_0_pos.le
    _ = (C_base_0 * C_dec * (2 * C_conj_fin * C_conj_tail) ^ 2 * (2 : ℝ) ^ (d + 1)) *
          ∑ c : Fin m, ∑ x ∈ Λ,
            (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj x) Y_bell)) ^ 2 := by
        rw [← Finset.mul_sum]; ring

/-- Single-copy telescoping across all `centers.length` site insertions on copy `c : Fin m`. -/
private lemma single_copy_telescope_le {m d q r₀ : ℕ} {J : ℝ}
    (hm : 1 ≤ m) (c : Fin m)
    (CDL : SamplerFacts d q r₀ J)
    (I : Interaction d q r₀ J) (Λ : Finset (Site d))
    (C_p c_p θ_p p₂ p₃ p₄ p₅ : ℝ)
    (hp₂ : 0 < p₂) (hp₃_eq : p₃ = p₂ + 3 * (d : ℝ) + 2)
    (hp₄_eq : p₄ = p₃ + ((d + 2 : ℕ) : ℝ)) (hp₅_eq : p₅ = p₄ + 2 * (d : ℝ) + 2)
    (C_dec C_conj_fin C_conj_tail C_c3 C_c5 C_mod C_ql_p S_lat : ℝ)
    (hC_dec : 0 < C_dec) (hC_cf : 0 < C_conj_fin) (hC_ct : 0 < C_conj_tail)
    (hC_c3 : 0 < C_c3) (hC_c5 : 0 < C_c5) (hC_mod : 0 < C_mod) (hC_qlp : 0 < C_ql_p)
    (hS_lat : 0 < S_lat)
    (hLat : ∀ (y : Site d), ∑ z ∈ Λ, (1 + (l1Dist z y : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) ≤ S_lat)
    (data : SecondTransportData I Λ C_p c_p θ_p (((d + 3 : ℕ) : ℝ) + (d : ℝ)) p₂ C_conj_tail)
    (U_fin U_fin_inv : SuperOp d q Λ)
    (hUfin_u : IsDoubledUnitary U_fin) (hUfin_inv_u : IsDoubledUnitary U_fin_inv)
    (hUfin_LR : U_fin.comp U_fin_inv = LinearMap.id)
    (hUfin_RL : U_fin_inv.comp U_fin = LinearMap.id)
    (hUfin_bell : U_fin (bellState Λ) = gibbsPurif (inducedHam I Λ))
    (Y Y_bell : TensorOp m d q Λ)
    (hY_herm : Y.IsHermitian) (hY_norm : hsNorm Y = 1)
    (hY_eq_Ufin : Y = copyProd (fun _ => U_fin) Y_bell)
    (hDec : ∀ (y : Site d), y ∈ Λ → ∀ (T0 : SuperOp d q Λ), T0 (bellState Λ) = 0 →
      (hsNorm (embedCopySuperOp c T0 Y_bell)) ^ 2 ≤
        C_dec * (quasilocalNorm ((d + 3 : ℕ) : ℝ) y T0) ^ 2 *
          ∑ s ∈ Finset.range (diam Λ + 2),
            (1 + (s : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) *
              ∑ x ∈ ball Λ y s, (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj x) Y_bell)) ^ 2)
    (hConjFin : ∀ (y : Site d), y ∈ Λ → ∀ (T : SuperOp d q Λ),
      quasilocalNorm ((d + 3 : ℕ) : ℝ) y (U_fin_inv.comp (T.comp U_fin)) ≤
        C_conj_fin * quasilocalNorm (((d + 3 : ℕ) : ℝ) + (d : ℝ)) y T)
    (hC3_all : ∀ (I_A : Interaction d q r₀ J) (z : Site d), z ∈ Λ → ∀ s₀ ∈ Set.Icc (0 : ℝ) 1,
      let D₀ := partialInsertionHam I_A Λ z s₀
      let σ₀ := gibbsState D₀
      ∀ (y : Site d), y ∈ Λ → ∀ (V C : Op d q Λ), V.IsHermitian → Cᴴ = -C →
        ∃ (P Q : ℝ → Op d q Λ) (w : ℝ → ℝ),
          (∀ α, 0 ≤ w α) ∧
          (∀ (Y' : TensorOp m d q Λ), Y'.IsHermitian → hsNorm Y' = 1 →
            MeasureTheory.Integrable (fun α : ℝ => w α *
              ((hsNorm (embedCopySuperOp c (weightedCommOp σ₀ (P α)) Y')) ^ 2 +
               (hsNorm (embedCopySuperOp c (weightedCommOp σ₀ (Q α)) Y')) ^ 2)) ∧
            |pairEntDeriv c D₀ V C Y'| ≤
              (1 / 2 : ℝ) * ∫ α : ℝ, w α *
                ((hsNorm (embedCopySuperOp c (weightedCommOp σ₀ (P α)) Y')) ^ 2 +
                 (hsNorm (embedCopySuperOp c (weightedCommOp σ₀ (Q α)) Y')) ^ 2)) ∧
          MeasureTheory.Integrable (fun α : ℝ => w α *
            ((quasilocalNorm p₂ y (weightedCommOp σ₀ (P α))) ^ 2 +
             (quasilocalNorm p₂ y (weightedCommOp σ₀ (Q α))) ^ 2)) ∧
          ∫ α : ℝ, w α *
            ((quasilocalNorm p₂ y (weightedCommOp σ₀ (P α))) ^ 2 +
             (quasilocalNorm p₂ y (weightedCommOp σ₀ (Q α))) ^ 2) ≤
            C_c3 * quasilocalNorm p₃ y (weightedCommOp σ₀ V) *
              quasilocalNorm p₃ y (weightedCommOp σ₀ C))
    (K_ckg : ℕ)
    (hC2C5_all : ∀ (I_A : Interaction d q r₀ J) (z : Site d), z ∈ Λ → ∀ s₀ ∈ Set.Icc (0 : ℝ) 1,
      let D₀ := partialInsertionHam I_A Λ z s₀
      let σ₀ := gibbsState D₀
      ∃ L : Site d → Fin K_ckg → ℝ → Op d q Λ,
        (∀ y ∈ Λ, ∀ j, Continuous (fun ω : ℝ => L y j ω)) ∧
        (∀ y ∈ Λ, ∀ j ω, (L y j ω).IsHermitian) ∧
        (∀ y ∈ Λ, ∀ j, MeasureTheory.Integrable (fun ω : ℝ => (opNorm (L y j ω)) ^ 2)) ∧
        (∀ y ∈ Λ, ∀ j, MeasureTheory.Integrable
          (fun ω : ℝ => (quasilocalNorm p₄ y (weightedCommOp σ₀ (L y j ω))) ^ 2)) ∧
        (∀ y ∈ Λ, ∑ j : Fin K_ckg, ∫ ω : ℝ,
          (quasilocalNorm p₄ y (weightedCommOp σ₀ (L y j ω))) ^ 2 ≤ C_c5) ∧
        (∀ (W f : Op d q Λ), Wᴴ = -W → f.IsHermitian →
          ∃ W' : Op d q Λ, W'ᴴ = -W' ∧
            ∀ Z : Op d q Λ,
              secondTransportGen D₀ W f Z = commOp W' Z +
                ∑ y ∈ Λ, ∑ j : Fin K_ckg, ∫ ω : ℝ,
                  let C_op := L y j ω * f - f * L y j ω
                  (L y j ω * Z * C_op - C_op * Z * L y j ω)))
    (hC6_all : ∀ (I_A : Interaction d q r₀ J) (z : Site d) (s : ℝ), z ∈ Λ → s ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (P : Op d q Λ), P.IsHermitian →
        quasilocalNorm p₄ z (weightedCommOp (gibbsState (partialInsertionHam I_A Λ z s))
          (adFunc (partialInsertionHam I_A Λ z s) sechFn P)) ≤
          C_mod * quasilocalNorm p₅ z (leftMulOp P))
    (hQL_P_all : ∀ (z : Site d), z ∈ Λ → ∀ (P : Op d q Λ), opNorm P ≤ C_p →
      (∀ R : ℕ, ∃ PR : Op d q (ball Λ z R),
        opNorm (P - embedOp (Finset.filter_subset _ _) PR) ≤ C_p * Real.exp (-c_p * (R : ℝ) ^ θ_p)) →
      quasilocalNorm p₅ z (leftMulOp P) ≤ C_ql_p) :
    let D := inducedHam I Λ
    let Y_cp (j : ℕ) := copyProd (fun c' : Fin m => if c'.val < j then LinearMap.id else data.U_suff_inv 0) Y
    let Dm_cp (j : ℕ) := ∑ c' : Fin m, embedCopy c' (if c'.val < j then D else 0)
    let C_f_uni := (1 / 2 : ℝ) * C_mod * C_ql_p
    let C_step := C_dec * (C_conj_fin * C_conj_tail) ^ 2 * C_c3 * (3 : ℝ) ^ p₃ * C_f_uni * C_c5
    relEnt (Y_cp (c.val + 1) * Y_cp (c.val + 1)) (gibbsState (Dm_cp (c.val + 1))) -
      relEnt (Y_cp c.val * Y_cp c.val) (gibbsState (Dm_cp c.val)) ≤
      (C_step * S_lat * (2 : ℝ) ^ (d + 1)) * ∑ x ∈ Λ,
        (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj x) Y_bell)) ^ 2 := by
  intro D Y_cp Dm_cp C_f_uni C_step
  have hC_f : 0 < C_f_uni := by dsimp only [C_f_uni]; positivity
  have hD_herm : D.IsHermitian := inducedHam_isHermitian I Λ
  let N := data.centers.length
  let prefSet : ℕ → Finset (Site d) := fun j => (data.centers.take j).toFinset
  have hpref_zero : prefSet 0 = ∅ := by simp [prefSet]
  have hpref_N : prefSet N = Λ := by
    dsimp only [prefSet, N]
    rw [List.take_length]
    ext x; simp [List.mem_toFinset, data.centers_mem_iff]
  let D_other : Fin m → Op d q Λ := fun c' => if c'.val < c.val then D else 0
  have hD_other_H : ∀ c', (D_other c').IsHermitian := fun c' => by
    dsimp only [D_other]; split_ifs
    · exact hD_herm
    · exact Matrix.isHermitian_zero
  let F_other : Fin m → SuperOp d q Λ := fun c' => if c'.val < c.val then LinearMap.id else data.U_suff 0
  let F_other_inv : Fin m → SuperOp d q Λ := fun c' => if c'.val < c.val then LinearMap.id else data.U_suff_inv 0
  have hFother_u : ∀ c', IsDoubledUnitary (F_other c') ∧ IsDoubledUnitary (F_other_inv c') ∧
      (F_other c').comp (F_other_inv c') = LinearMap.id ∧
      (F_other_inv c').comp (F_other c') = LinearMap.id := fun c' => by
    dsimp only [F_other, F_other_inv]; split_ifs
    · exact ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
    · have h := data.hU_suff_props 0; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  let Y_site : ℕ → TensorOp m d q Λ := fun j =>
    copyProd (Function.update F_other_inv c (data.U_suff_inv j)) Y
  let Dm_site : ℕ → TensorOp m d q Λ := fun j =>
    ∑ c' : Fin m, embedCopy c' (if c' = c then inducedHam (restrictInt72F I (prefSet j)) Λ else D_other c')
  have hY_site_0 : Y_site 0 = Y_cp c.val := by
    dsimp only [Y_site, Y_cp]
    congr 1; apply copyProd_congr; intro c'
    by_cases hc' : c' = c
    · subst hc'; simp
    · simp [Function.update_of_ne hc', F_other_inv]
  have hDm_site_0 : Dm_site 0 = Dm_cp c.val := by
    dsimp only [Dm_site, Dm_cp]
    apply Finset.sum_congr rfl; intro c' _
    by_cases hc' : c' = c
    · subst hc'; simp [hpref_zero, inducedHam_restrictInt72F_empty]
    · simp [hc', D_other]
  have hY_site_N : Y_site N = Y_cp (c.val + 1) := by
    dsimp only [Y_site, Y_cp]
    congr 1; apply copyProd_congr; intro c'
    by_cases hc' : c' = c
    · subst hc'; simp only [Function.update_self, Nat.lt_succ_self, ↓reduceIte]; exact data.hU_suff_N.2
    · have hlt : c'.val < c.val + 1 ↔ c'.val < c.val := by
        have hne : c'.val ≠ c.val := fun h => hc' (Fin.ext h)
        omega
      simp [Function.update_of_ne hc', F_other_inv, hlt]
  have hDm_site_N : Dm_site N = Dm_cp (c.val + 1) := by
    dsimp only [Dm_site, Dm_cp]
    apply Finset.sum_congr rfl; intro c' _
    by_cases hc' : c' = c
    · subst hc'; simp [hpref_N, inducedHam_restrictInt72F_self, D]
    · have hlt : c'.val < c.val + 1 ↔ c'.val < c.val := by
        have hne : c'.val ≠ c.val := fun h => hc' (Fin.ext h)
        omega
      simp [hc', D_other, hlt]
  have hsite_step : ∀ k : Fin N,
      relEnt (Y_site (k.val + 1) * Y_site (k.val + 1)) (gibbsState (Dm_site (k.val + 1))) -
        relEnt (Y_site k.val * Y_site k.val) (gibbsState (Dm_site k.val)) ≤
        C_step * ∑ y ∈ Λ, (1 + (l1Dist y data.centers[k.val] : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) *
          ∑ s ∈ Finset.range (diam Λ + 2),
            (1 + (s : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) *
              ∑ x ∈ ball Λ y s, (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj x) Y_bell)) ^ 2 := by
    intro k
    let I_k := restrictInt72F I (prefSet (k.val + 1))
    let z_k := data.centers[k.val]
    have hz_k : z_k ∈ Λ := (data.centers_mem_iff z_k).mp (List.getElem_mem k.isLt)
    let Y_p : ℝ → TensorOp m d q Λ := fun s =>
      copyProd (Function.update F_other_inv c (data.W_tail_inv k s)) Y
    let Dm_p : ℝ → TensorOp m d q Λ := fun s =>
      ∑ c' : Fin m, embedCopy c' (if c' = c then partialInsertionHam I_k Λ z_k s else D_other c')
    have hYp_0 : Y_p 0 = Y_site k.val := by
      dsimp only [Y_p, Y_site]
      congr 1; apply copyProd_congr; intro c'
      by_cases hc' : c' = c
      · subst hc'
        simp only [Function.update_self, data.hW_tail_inv_def k 0, data.hU0_k k, LinearMap.id_comp]
        exact (data.hU_suff_step_inv k).symm
      · simp [Function.update_of_ne hc']
    have hYp_1 : Y_p 1 = Y_site (k.val + 1) := by
      dsimp only [Y_p, Y_site]
      congr 1; apply copyProd_congr; intro c'
      by_cases hc' : c' = c
      · subst hc'
        simp only [Function.update_self, data.hW_tail_inv_def k 1]
        obtain ⟨_, h1R, _⟩ := hsAdjoint_comp_of_isDoubledUnitary
          (data.hU_p_k k 1 (Set.right_mem_Icc.mpr zero_le_one)).1
        calc (data.U_k k 1).comp ((hsAdjoint (data.U_k k 1)).comp (data.U_suff_inv (k.val + 1)))
            = ((data.U_k k 1).comp (hsAdjoint (data.U_k k 1))).comp (data.U_suff_inv (k.val + 1)) := rfl
          _ = data.U_suff_inv (k.val + 1) := by rw [h1R, LinearMap.id_comp]
      · simp [Function.update_of_ne hc']
    have hDmp_0 : Dm_p 0 = Dm_site k.val := by
      dsimp only [Dm_p, Dm_site]
      apply Finset.sum_congr rfl; intro c' _
      by_cases hc' : c' = c
      · subst hc'
        simp only [↓reduceIte, I_k, z_k]
        rw [partialInsertionHam_restrictInt72F_zero, (prefSet_succ_props data.centers_nodup k).2]
      · simp [hc']
    have hDmp_1 : Dm_p 1 = Dm_site (k.val + 1) := by
      dsimp only [Dm_p, Dm_site]
      apply Finset.sum_congr rfl; intro c' _
      by_cases hc' : c' = c
      · subst hc'; simp only [↓reduceIte, I_k, z_k, partialInsertionHam_one_72f]
      · simp [hc']
    let Z_const : TensorOp m d q Λ :=
      embedCopySuperOp c ((hsAdjoint (data.U_k k 1)).comp (data.U_suff_inv (k.val + 1)))
        (copyProd (Function.update F_other_inv c LinearMap.id) Y)
    have hYp_eq_U : ∀ s : ℝ, Y_p s = embedCopySuperOp c (data.U_k k s) Z_const := fun s => by
      dsimp only [Y_p, Z_const]
      rw [data.hW_tail_inv_def k s, copyProd_update_eq c F_other_inv _, embedCopySuperOp_comp]; rfl
    have hYp_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt Y_p
          (embedCopySuperOp c (secondTransportGen (partialInsertionHam I_k Λ z_k s) (data.W_k k s) (data.f_k k s)) (Y_p s))
          (Set.Icc (0 : ℝ) 1) s := by
      intro s hs
      have hd := hasDerivWithinAt_embedCopySuperOp c (data.U_k k)
        (secondTransportGen (partialInsertionHam I_k Λ z_k s) (data.W_k k s) (data.f_k k s)) s
        (fun X => data.hU_d_k k X s hs) Z_const
      simpa only [← hYp_eq_U] using hd
    have hΩp_eq_U : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        gibbsPurif (Dm_p s) = embedCopySuperOp c (data.U_k k s) (gibbsPurif (Dm_p 0)) := by
      intro s hs
      have hH : ∀ t : ℝ, ∀ c' : Fin m,
          (if c' = c then partialInsertionHam I_k Λ z_k t else D_other c').IsHermitian := fun t c' => by
        split_ifs
        · exact partialInsertionHam_isHermitian I_k Λ z_k t
        · exact hD_other_H c'
      dsimp only [Dm_p]
      rw [gibbsPurif_sum_embedCopy (hH s), gibbsPurif_sum_embedCopy (hH 0),
        embedCopySuperOp_apply_prodMat]
      congr 1; funext c'
      by_cases hc' : c' = c
      · subst hc'
        simp only [↓reduceIte, Function.update_self]
        exact ((data.hU_p_k k s hs).2.2).symm
      · simp only [hc', ↓reduceIte, Function.update_of_ne hc']
    have hΩp_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t => gibbsPurif (Dm_p t))
          (embedCopySuperOp c (secondTransportGen (partialInsertionHam I_k Λ z_k s) (data.W_k k s) (data.f_k k s))
            (gibbsPurif (Dm_p s))) (Set.Icc (0 : ℝ) 1) s := by
      intro s hs
      have hd := hasDerivWithinAt_embedCopySuperOp c (data.U_k k)
        (secondTransportGen (partialInsertionHam I_k Λ z_k s) (data.W_k k s) (data.f_k k s)) s
        (fun X => data.hU_d_k k X s hs) (gibbsPurif (Dm_p 0))
      rw [← hΩp_eq_U s hs] at hd
      exact hd.congr hΩp_eq_U (hΩp_eq_U s hs)
    have hYp_herm_norm : ∀ s ∈ Set.Icc (0 : ℝ) 1, (Y_p s).IsHermitian ∧ hsNorm (Y_p s) = 1 := by
      intro s hs
      have hWp := data.hW_tail_props k s hs
      have hF_H : ∀ c', PreservesHermitian (Function.update F_other_inv c (data.W_tail_inv k s) c') := fun c' => by
        by_cases hc' : c' = c
        · subst hc'; simp [hWp.2.2.2.2.2.1]
        · simp only [Function.update_of_ne hc', F_other_inv]
          split_ifs
          · intro X; rfl
          · exact (data.hU_suff_props 0).2.2.2.2.2
      have hF_u : ∀ c', IsDoubledUnitary (Function.update F_other_inv c (data.W_tail_inv k s) c') := fun c' => by
        by_cases hc' : c' = c
        · subst hc'; simp [hWp.2.1]
        · simp only [Function.update_of_ne hc']; exact (hFother_u c').2.1
      constructor
      · change (copyProd _ Y)ᴴ = _
        rw [← copyProd_preservesHermitian _ hF_H Y, hY_herm.eq]
      · rw [hsNorm_isDoubledUnitary (copyProd_isDoubledUnitary _ hF_u), hY_norm]
    have hf_ql_k : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        quasilocalNorm p₄ z_k (weightedCommOp (gibbsState (partialInsertionHam I_k Λ z_k s)) (data.f_k k s)) ≤
          C_f_uni := by
      intro s hs
      obtain ⟨_, _, hPs_H, hfs_eq⟩ := data.hWfP_k k s hs
      obtain ⟨hPs_norm, hPs_loc⟩ := data.hP_loc_k k s hs
      rw [hfs_eq, weightedCommOp_smul_72f]
      have hsm := quasilocalNorm_smul_le p₄ hz_k (-(1 / 2 : ℂ))
        (weightedCommOp (gibbsState (partialInsertionHam I_k Λ z_k s))
          (adFunc (partialInsertionHam I_k Λ z_k s) sechFn (data.P_k k s)))
      have hnorm_half : ‖(-(1 / 2 : ℂ))‖ = (1 / 2 : ℝ) := by norm_num
      rw [hnorm_half] at hsm
      have hc6 := hC6_all I_k z_k s hz_k hs (data.P_k k s) hPs_H
      have hqlp := hQL_P_all z_k hz_k (data.P_k k s) hPs_norm hPs_loc
      calc quasilocalNorm p₄ z_k _
          ≤ (1 / 2 : ℝ) * quasilocalNorm p₄ z_k _ := hsm
        _ ≤ (1 / 2 : ℝ) * (C_mod * quasilocalNorm p₅ z_k (leftMulOp (data.P_k k s))) :=
            mul_le_mul_of_nonneg_left hc6 (by norm_num)
        _ ≤ (1 / 2 : ℝ) * (C_mod * C_ql_p) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqlp hC_mod.le) (by norm_num)
        _ = C_f_uni := by dsimp only [C_f_uni]; ring
    have hstep_res := single_step_ent_diff_le hm c CDL I_k Λ z_k hz_k D_other hD_other_H D
      U_fin U_fin_inv hUfin_u hUfin_inv_u hUfin_LR hUfin_RL hUfin_bell
      (data.W_tail k) (data.W_tail_inv k)
      (fun s hs => let h := data.hW_tail_props k s hs; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
      (fun s hs => (data.hW_tail_props k s hs).2.2.2.2.2.2)
      F_other F_other_inv hFother_u Y_p Y_bell hYp_herm_norm
      (fun s _ => by dsimp only [Y_p]; rw [hY_eq_Ufin])
      (data.W_k k) (data.f_k k) (data.P_k k) (data.hWfP_k k) hYp_deriv hΩp_deriv
      p₂ p₃ p₄ hp₂ hp₃_eq hp₄_eq
      C_dec C_conj_fin C_conj_tail C_c3 C_c5 C_f_uni
      hC_dec hC_cf hC_ct hC_c3 hC_c5 hC_f
      hDec hConjFin (data.hW_tail_conj_ql k) hf_ql_k
      (fun s₀ hs₀ y hy V C hV hC => by
        obtain ⟨P_f, Q_f, w, hw, hpair, hInt_ql, hql_bd⟩ := hC3_all I_k z_k hz_k s₀ hs₀ y hy V C hV hC
        have hYh := hYp_herm_norm s₀ hs₀
        exact ⟨P_f, Q_f, w, hw, hpair (Y_p s₀) hYh.1 hYh.2, hInt_ql, hql_bd⟩)
      K_ckg
      (fun s₀ hs₀ => by
        obtain ⟨L, h1, h2, h3, h4, h5, h6⟩ := hC2C5_all I_k z_k hz_k s₀ hs₀
        have hW := data.hWfP_k k s₀ hs₀
        exact ⟨L, h1, h2, h3, h4, h5, h6 (data.W_k k s₀) (data.f_k k s₀) hW.1 hW.2.1⟩)
    dsimp only at hstep_res
    change relEnt (Y_p 1 * Y_p 1) (gibbsState (Dm_p 1)) -
        relEnt (Y_p 0 * Y_p 0) (gibbsState (Dm_p 0)) ≤ _ at hstep_res
    rw [hYp_0, hYp_1, hDmp_0, hDmp_1] at hstep_res
    exact hstep_res
  have htele_site :
      relEnt (Y_site N * Y_site N) (gibbsState (Dm_site N)) -
        relEnt (Y_site 0 * Y_site 0) (gibbsState (Dm_site 0)) =
      ∑ k : Fin N,
        (relEnt (Y_site (k.val + 1) * Y_site (k.val + 1)) (gibbsState (Dm_site (k.val + 1))) -
         relEnt (Y_site k.val * Y_site k.val) (gibbsState (Dm_site k.val))) := by
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      relEnt (Y_site (k + 1) * Y_site (k + 1)) (gibbsState (Dm_site (k + 1))) -
      relEnt (Y_site k * Y_site k) (gibbsState (Dm_site k))) N]
    exact (Finset.sum_range_sub (fun k => relEnt (Y_site k * Y_site k) (gibbsState (Dm_site k))) N).symm
  rw [← hY_site_N, ← hDm_site_N, ← hY_site_0, ← hDm_site_0, htele_site]
  have hsum_k :
      ∑ k : Fin N,
        (relEnt (Y_site (k.val + 1) * Y_site (k.val + 1)) (gibbsState (Dm_site (k.val + 1))) -
         relEnt (Y_site k.val * Y_site k.val) (gibbsState (Dm_site k.val))) ≤
      C_step * ∑ y ∈ Λ, (∑ k : Fin N, (1 + (l1Dist y data.centers[k.val] : ℝ)) ^ (-((d + 2 : ℕ) : ℝ))) *
        ∑ s ∈ Finset.range (diam Λ + 2),
          (1 + (s : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) *
            ∑ x ∈ ball Λ y s, (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj x) Y_bell)) ^ 2 := by
    calc ∑ k : Fin N, _
        ≤ ∑ k : Fin N, C_step * ∑ y ∈ Λ, (1 + (l1Dist y data.centers[k.val] : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) *
            ∑ s ∈ Finset.range (diam Λ + 2),
              (1 + (s : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) *
                ∑ x ∈ ball Λ y s, (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj x) Y_bell)) ^ 2 :=
          Finset.sum_le_sum fun k _ => hsite_step k
      _ = C_step * ∑ k : Fin N, ∑ y ∈ Λ, (1 + (l1Dist y data.centers[k.val] : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) *
            ∑ s ∈ Finset.range (diam Λ + 2),
              (1 + (s : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) *
                ∑ x ∈ ball Λ y s, (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj x) Y_bell)) ^ 2 := by
          rw [← Finset.mul_sum]
      _ = C_step * ∑ y ∈ Λ, (∑ k : Fin N, (1 + (l1Dist y data.centers[k.val] : ℝ)) ^ (-((d + 2 : ℕ) : ℝ))) *
            ∑ s ∈ Finset.range (diam Λ + 2),
              (1 + (s : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) *
                ∑ x ∈ ball Λ y s, (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj x) Y_bell)) ^ 2 := by
          congr 1; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro y _; rw [Finset.sum_mul]
  have hlat_k : ∀ y ∈ Λ,
      ∑ k : Fin N, (1 + (l1Dist y data.centers[k.val] : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) ≤ S_lat := by
    intro y _
    have hbij : ∑ k : Fin N, (1 + (l1Dist y data.centers[k.val] : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) =
        ∑ z ∈ Λ, (1 + (l1Dist z y : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) := by
      refine Finset.sum_nbij (fun k : Fin N => data.centers[k.val])
        (fun k _ => (data.centers_mem_iff _).mp (List.getElem_mem k.isLt)) ?_ ?_ ?_
      · intro k₁ _ k₂ _ heq
        exact Fin.ext ((List.Nodup.getElem_inj_iff data.centers_nodup).mp heq)
      · intro z hz
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ((data.centers_mem_iff z).mpr hz)
        exact ⟨⟨idx, hidx⟩, Finset.mem_univ _, rfl⟩
      · intro k _
        rw [(proof_core_lattice_and_coloring.1 d y data.centers[k.val] y).2.1]
    rw [hbij]
    exact hLat y
  refine le_trans hsum_k ?_
  calc C_step * ∑ y ∈ Λ, (∑ k : Fin N, (1 + (l1Dist y data.centers[k.val] : ℝ)) ^ (-((d + 2 : ℕ) : ℝ))) *
        ∑ s ∈ Finset.range (diam Λ + 2),
          (1 + (s : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) *
            ∑ x ∈ ball Λ y s, (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj x) Y_bell)) ^ 2
      ≤ C_step * ∑ y ∈ Λ, S_lat *
        ∑ s ∈ Finset.range (diam Λ + 2),
          (1 + (s : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) *
            ∑ x ∈ ball Λ y s, (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj x) Y_bell)) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y hy => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right (hlat_k y hy)
          (Finset.sum_nonneg fun s _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    _ = C_step * S_lat * ∑ y ∈ Λ,
        ∑ s ∈ Finset.range (diam Λ + 2),
          (1 + (s : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) *
            ∑ x ∈ ball Λ y s, (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj x) Y_bell)) ^ 2 := by
        rw [← Finset.mul_sum]; ring
    _ ≤ C_step * S_lat * ((2 : ℝ) ^ (d + 1) *
          ∑ x ∈ Λ, (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj x) Y_bell)) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (sum_ballExc_swap_le Λ (fun x => (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj x) Y_bell)) ^ 2)
            (fun _ _ => sq_nonneg _))
          (by positivity)
    _ = (C_step * S_lat * (2 : ℝ) ^ (d + 1)) *
          ∑ x ∈ Λ, (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj x) Y_bell)) ^ 2 := by ring

/-- **Theorem 7.2 (Sections 7–8)**: Uniform tensor-power `L²` LSI and uniform MLSI
from the statement of Theorem 3.3 (`hThm33_in`), Part (1) of Proposition 4.2 (`hProp42_in`) and the Section 6
second-transport local generator (`hSec6`). -/
theorem thm_7_2_uniform_tensor_l2_lsi_and_mlsi_from_sec6 {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (RD : TraceDerivativeFacts)
    (FA : HyperbolicFourierFacts)
    (CDL : SamplerFacts d q r₀ J)
    (hThm33_in :
      ∃ C c θ : ℝ, 0 < C ∧ 0 < c ∧ 0 < θ ∧ θ ≤ 1 ∧
        ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
          ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
            ∃ U Uinv : SuperOp d q Λ,
              IsFirstTransport (partialInsertionHam I Λ y s) C c θ U Uinv)
    (hProp42_in :
      ∀ (C_u c_u θ_u : ℝ), 0 < C_u → 0 < c_u → 0 < θ_u → θ_u ≤ 1 →
        ∃ (C : ℝ), 0 < C ∧
          ∀ (m : ℕ), 1 ≤ m →
            ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
              ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
                let D := partialInsertionHam I Λ y s
                ∀ (U Uinv : SuperOp d q Λ), IsFirstTransport D C_u c_u θ_u U Uinv →
                  ∀ (Y : TensorOp m d q Λ),
                    ∑ c : Fin m, ∑ x ∈ Λ,
                      (hsNorm (embedCopySuperOp c (transportedQ U Uinv x) Y)) ^ 2 ≤
                      C * tensorDirichlet (m := m) D Y)
    (hSec6 :
      ∃ (C_g c_g θ_g C_p c_p θ_p : ℝ),
        0 < C_g ∧ 0 < c_g ∧ 0 < θ_g ∧ θ_g ≤ 1 ∧
        0 < C_p ∧ 0 < c_p ∧ 0 < θ_p ∧ θ_p ≤ 1 ∧
        ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
          ∀ (A : Finset (Site d)) (hA : A ⊆ Λ) (z : Site d), z ∈ A →
            let I_A := restrictInt72F I A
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
                  superOpHSNorm (G s - Gr s) ≤ C_g * Real.exp (-c_g * (r : ℝ) ^ θ_g)))) :
    HasUniformTensorL2LSI Fam ∧ HasUniformMLSI Fam := by
  have hTensor : HasUniformTensorL2LSI Fam := by
    obtain ⟨C_g, c_g, θ_g, C_p, c_p, θ_p, hCg, hcg, hθg0, hθg1, hCp, hcp, hθp0, _, hgen_sec6⟩ := hSec6
    obtain ⟨C_u, c_u, θ_u, hCu, hcu, hθu0, hθu1, hThm33⟩ := hThm33_in
    obtain ⟨C_42, hC42, hProp42_1⟩ := hProp42_in C_u c_u θ_u hCu hcu hθu0 hθu1
    obtain ⟨sep, hsep1, hLem31_sep⟩ :=
      lem_3_1_ordered_sparse_products_proved.1 (2 * C_g) c_g θ_g (by positivity) hcg hθg0 hθg1
    obtain ⟨C_sp, c_sp, hCsp, hcsp, hLem31⟩ := hLem31_sep (sep ^ d + 1) (by omega)
    obtain ⟨S_lat, hS_lat, hLat⟩ := proof_core_lattice_and_coloring.2.2.2.2.2 d
    obtain ⟨C_dec, hC_dec, hDec_all⟩ := hsNorm_embedCopySuperOp_le_ballExc (d := d) (q := q)
    let p₀ : ℝ := ((d + 3 : ℕ) : ℝ)
    let p₁ : ℝ := p₀ + (d : ℝ)
    let p₂ : ℝ := p₁ + (d : ℝ)
    let p₃ : ℝ := p₂ + 3 * (d : ℝ) + 2
    let p₄ : ℝ := p₃ + ((d + 2 : ℕ) : ℝ)
    let p₅ : ℝ := p₄ + 2 * (d : ℝ) + 2
    have hp₀_nn : 0 ≤ p₀ := by dsimp only [p₀]; positivity
    have hp₁_nn : 0 ≤ p₁ := by dsimp only [p₁, p₀]; positivity
    have hp₂_pos : 0 < p₂ := by dsimp only [p₂, p₁, p₀]; positivity
    have hp₄_pos : 0 < p₄ := by dsimp only [p₄, p₃, p₂, p₁, p₀]; positivity
    have hp₅_nn : 0 ≤ p₅ := by dsimp only [p₅, p₄, p₃, p₂, p₁, p₀]; positivity
    obtain ⟨C_conj_fin, hC_cf, hConjFin_all⟩ :=
      quasilocalNorm_conj_le (d := d) (q := q) p₀ C_u c_u θ_u hp₀_nn hCu hcu hθu0
    obtain ⟨C_conj_tail, hC_ct, hConjTail_all⟩ :=
      quasilocalNorm_conj_le (d := d) (q := q) p₁ C_sp c_sp θ_g hp₁_nn hCsp hcsp hθg0
    obtain ⟨C_c3, hC_c3, hC3_all⟩ := CDL.cdl_lem_c3_single_pair p₂ hp₂_pos
    obtain ⟨K_ckg, C_c5, hC_c5, hC2C5_all⟩ := CDL.cdl_lem_c2_c5_decomp p₄ hp₄_pos
    obtain ⟨C_mod, hC_mod, hC6_all⟩ := CDL.cdl_lem_c6_modular_potential p₄ hp₄_pos.le
    obtain ⟨C_ql_p, hC_qlp, hQL_P_all⟩ :=
      quasilocalNorm_leftMulOp_of_ball_approx (d := d) (q := q) p₅ C_p c_p θ_p hp₅_nn hCp hcp hθp0
    let C_f_uni : ℝ := (1 / 2 : ℝ) * C_mod * C_ql_p
    let C_step : ℝ := C_dec * (C_conj_fin * C_conj_tail) ^ 2 * C_c3 * (3 : ℝ) ^ p₃ * C_f_uni * C_c5
    let C_base_0 : ℝ := (q : ℝ) * Real.log 2 + 2 * (2 + Real.log 2)
    have hC_base_0_pos : 0 < C_base_0 := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      dsimp only [C_base_0]; positivity
    let C_base_eff : ℝ := C_base_0 * C_dec * (2 * C_conj_fin * C_conj_tail) ^ 2 * (2 : ℝ) ^ (d + 1)
    let C_trans_eff : ℝ := C_step * S_lat * (2 : ℝ) ^ (d + 1)
    let C_final : ℝ := (C_base_eff + C_trans_eff) * C_42
    have hC_final_pos : 0 < C_final := by
      have : 0 < C_f_uni := by dsimp only [C_f_uni]; positivity
      have : 0 < C_step := by dsimp only [C_step]; positivity
      have : 0 < C_base_eff := by dsimp only [C_base_eff]; positivity
      have : 0 < C_trans_eff := by dsimp only [C_trans_eff]; positivity
      dsimp only [C_final]; positivity
    refine ⟨C_final, hC_final_pos, ?_⟩
    intro m hm I Λ hFam D Y hY_herm hY_norm
    obtain ⟨y₀, hy₀⟩ := Fam.nonempty_of_mem I Λ hFam
    obtain ⟨U_fin, U_fin_inv, hFirst⟩ :=
      hThm33 I Λ hFam y₀ hy₀ 1 (Set.right_mem_Icc.mpr zero_le_one)
    rw [partialInsertionHam_one_72f] at hFirst
    obtain ⟨hUfin_u, hUfin_inv_u, hUfin_LR, hUfin_RL, hUfin_H, hUfin_inv_H, hUfin_bell, hUfin_loc⟩ := hFirst
    let Y_bell : TensorOp m d q Λ := copyProd (fun _ => U_fin_inv) Y
    have hY_eq_Ufin : Y = copyProd (fun _ => U_fin) Y_bell := by
      dsimp only [Y_bell]
      rw [← LinearMap.comp_apply, ← copyProd_comp]
      have hfun : (fun _ : Fin m => U_fin.comp U_fin_inv) = fun _ => LinearMap.id := by
        funext _; exact hUfin_LR
      rw [hfun, copyProd_id, LinearMap.id_apply]
    obtain ⟨data⟩ := build_second_transport_data I Λ C_g c_g θ_g C_p c_p θ_p C_sp c_sp p₁ p₂ C_conj_tail sep
      hCg hcg hθg0 hθg1 hsep1 (hgen_sec6 I Λ hFam)
      (fun S hS cls hlen hok V Vinv hVu hVloc Φ hΦ r =>
        ((hLem31 Λ S hS cls hlen hok).1 V Vinv hVu hVloc Φ hΦ r).2)
      (hConjTail_all Λ)
    have hConjFin_Λ : ∀ (x : Site d), x ∈ Λ → ∀ (T : SuperOp d q Λ),
        quasilocalNorm p₀ x (U_fin_inv.comp (T.comp U_fin)) ≤ C_conj_fin * quasilocalNorm p₁ x T :=
      fun x hx T => hConjFin_all Λ U_fin_inv U_fin hUfin_inv_u hUfin_u
        (fun S hS Φ hΦ r => (hUfin_loc S hS Φ hΦ r).2) x hx T
    let Y_start : TensorOp m d q Λ := copyProd (fun _ => data.U_suff_inv 0) Y
    have hbase_le :
        relEnt (Y_start * Y_start) (gibbsState (0 : TensorOp m d q Λ)) ≤
          C_base_eff * ∑ c : Fin m, ∑ x ∈ Λ,
            (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj x) Y_bell)) ^ 2 := by
      have hUp := data.hU_suff_props 0
      exact base_case_first_transport_le Fam.hd Λ RD D U_fin U_fin_inv (data.U_suff 0) (data.U_suff_inv 0)
        hUfin_inv_u hUfin_RL hUfin_bell hUp.1 hUp.2.1 hUp.2.2.1 hUp.2.2.2.1 hUp.2.2.2.2.2 data.hU_full_bell
        Y Y_bell hY_herm hY_norm hY_eq_Ufin p₁ p₂ C_dec C_conj_fin C_conj_tail hC_dec hC_cf hC_ct
        (fun c x hx T0 hT0 => hDec_all Λ c x hx T0 hT0 Y_bell) hConjFin_Λ data.hU_full_conj_ql
    let Y_cp : ℕ → TensorOp m d q Λ := fun j =>
      copyProd (fun c' : Fin m => if c'.val < j then LinearMap.id else data.U_suff_inv 0) Y
    let Dm_cp : ℕ → TensorOp m d q Λ := fun j =>
      ∑ c' : Fin m, embedCopy c' (if c'.val < j then D else 0)
    have hY_cp_0 : Y_cp 0 = Y_start := by
      dsimp only [Y_cp, Y_start]; simp
    have hDm_cp_0 : Dm_cp 0 = 0 := by
      dsimp only [Dm_cp]; apply Finset.sum_eq_zero; intro c' _; simp [embedCopy_zero]
    have hY_cp_m : Y_cp m = Y := by
      dsimp only [Y_cp]
      have hfun : (fun c' : Fin m => if c'.val < m then (LinearMap.id : SuperOp d q Λ) else data.U_suff_inv 0) =
          fun _ => LinearMap.id := by funext c'; simp [c'.isLt]
      rw [hfun, copyProd_id, LinearMap.id_apply]
    have hDm_cp_m : Dm_cp m = tensorHam (m := m) D := by
      dsimp only [Dm_cp, tensorHam]
      apply Finset.sum_congr rfl; intro c' _; simp [c'.isLt]
    have hcopy_step : ∀ c : Fin m,
        relEnt (Y_cp (c.val + 1) * Y_cp (c.val + 1)) (gibbsState (Dm_cp (c.val + 1))) -
          relEnt (Y_cp c.val * Y_cp c.val) (gibbsState (Dm_cp c.val)) ≤
          C_trans_eff * ∑ x ∈ Λ,
            (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj x) Y_bell)) ^ 2 := fun c =>
      single_copy_telescope_le hm c CDL I Λ C_p c_p θ_p p₂ p₃ p₄ p₅ hp₂_pos rfl rfl rfl
        C_dec C_conj_fin C_conj_tail C_c3 C_c5 C_mod C_ql_p S_lat
        hC_dec hC_cf hC_ct hC_c3 hC_c5 hC_mod hC_qlp hS_lat (hLat Λ) data
        U_fin U_fin_inv hUfin_u hUfin_inv_u hUfin_LR hUfin_RL hUfin_bell
        Y Y_bell hY_herm hY_norm hY_eq_Ufin
        (fun y hy T0 hT0 => hDec_all Λ c y hy T0 hT0 Y_bell) hConjFin_Λ
        (fun I_A z hz s₀ hs₀ y hy V C hV hC => by
          obtain ⟨P_f, Q_f, w, hw, hpair, hInt_ql, hql_bd⟩ := hC3_all I_A Λ z hz s₀ hs₀ y hy V C hV hC
          exact ⟨P_f, Q_f, w, hw, fun Y' hY' hY'n => hpair hm c Y' hY' hY'n, hInt_ql, hql_bd⟩)
        K_ckg
        (fun I_A z hz s₀ hs₀ => hC2C5_all I_A Λ z hz s₀ hs₀)
        (fun I_A z s hz hs P hP => hC6_all I_A Λ z z s hz hs P hP)
        (fun z hz P hPn hPl => hQL_P_all Λ z hz P hPn hPl)
    have htele_copy :
        relEnt (Y * Y) (gibbsState (tensorHam (m := m) D)) -
          relEnt (Y_start * Y_start) (gibbsState (0 : TensorOp m d q Λ)) =
        ∑ c : Fin m,
          (relEnt (Y_cp (c.val + 1) * Y_cp (c.val + 1)) (gibbsState (Dm_cp (c.val + 1))) -
           relEnt (Y_cp c.val * Y_cp c.val) (gibbsState (Dm_cp c.val))) := by
      rw [← hY_cp_m, ← hDm_cp_m, ← hY_cp_0, ← hDm_cp_0,
        Fin.sum_univ_eq_sum_range (fun j =>
          relEnt (Y_cp (j + 1) * Y_cp (j + 1)) (gibbsState (Dm_cp (j + 1))) -
          relEnt (Y_cp j * Y_cp j) (gibbsState (Dm_cp j))) m]
      exact (Finset.sum_range_sub (fun j => relEnt (Y_cp j * Y_cp j) (gibbsState (Dm_cp j))) m).symm
    have htrans_total :
        relEnt (Y * Y) (gibbsState (tensorHam (m := m) D)) -
          relEnt (Y_start * Y_start) (gibbsState (0 : TensorOp m d q Λ)) ≤
        C_trans_eff * ∑ c : Fin m, ∑ x ∈ Λ,
          (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj x) Y_bell)) ^ 2 := by
      rw [htele_copy, Finset.mul_sum]
      exact Finset.sum_le_sum fun c _ => hcopy_step c
    have hexc_eq :
        ∑ c : Fin m, ∑ x ∈ Λ, (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj x) Y_bell)) ^ 2 =
        ∑ c : Fin m, ∑ x ∈ Λ, (hsNorm (embedCopySuperOp c (transportedQ U_fin U_fin_inv x) Y)) ^ 2 := by
      apply Finset.sum_congr rfl; intro c _
      apply Finset.sum_congr rfl; intro x _
      have hQ_conj : transportedQ U_fin U_fin_inv x =
          U_fin.comp ((LinearMap.id - bellProj x).comp U_fin_inv) := by
        ext X i j
        have h1 : U_fin (U_fin_inv X) = X := by
          have := LinearMap.congr_fun hUfin_LR X; simpa using this
        simp [transportedQ, transportedP, map_sub, h1]
      have hnorm_eq :
          hsNorm (embedCopySuperOp c (transportedQ U_fin U_fin_inv x) Y) =
            hsNorm (embedCopySuperOp c (LinearMap.id - bellProj x) Y_bell) := by
        rw [hQ_conj, hY_eq_Ufin]
        have hconj := copyProd_conj_embedCopySuperOp c (fun _ => U_fin) (fun _ => U_fin_inv)
          (fun _ => hUfin_LR) (LinearMap.id - bellProj x)
        have hL : embedCopySuperOp c (U_fin.comp ((LinearMap.id - bellProj x).comp U_fin_inv))
            (copyProd (fun _ => U_fin) Y_bell) =
            copyProd (fun _ => U_fin) (embedCopySuperOp c (LinearMap.id - bellProj x) Y_bell) := by
          rw [← hconj]
          simp only [LinearMap.comp_apply]
          congr 2
          rw [← LinearMap.comp_apply, ← copyProd_comp]
          have hfun : (fun _ : Fin m => U_fin_inv.comp U_fin) = fun _ => LinearMap.id := by
            funext _; exact hUfin_RL
          rw [hfun, copyProd_id, LinearMap.id_apply]
        rw [hL, hsNorm_isDoubledUnitary (copyProd_isDoubledUnitary (fun _ => U_fin) (fun _ => hUfin_u))]
      rw [hnorm_eq]
    have hP42 : ∑ c : Fin m, ∑ x ∈ Λ,
        (hsNorm (embedCopySuperOp c (transportedQ U_fin U_fin_inv x) Y)) ^ 2 ≤
        C_42 * tensorDirichlet (m := m) D Y := by
      have hFirst_1 : IsFirstTransport (partialInsertionHam I Λ y₀ 1) C_u c_u θ_u U_fin U_fin_inv := by
        rw [partialInsertionHam_one_72f]
        exact ⟨hUfin_u, hUfin_inv_u, hUfin_LR, hUfin_RL, hUfin_H, hUfin_inv_H, hUfin_bell, hUfin_loc⟩
      have h := hProp42_1 m hm I Λ hFam y₀ hy₀ 1 (Set.right_mem_Icc.mpr zero_le_one) U_fin U_fin_inv hFirst_1 Y
      simpa only [partialInsertionHam_one_72f] using h
    calc relEnt (Y * Y) (gibbsState (tensorHam (m := m) D))
        ≤ (C_base_eff + C_trans_eff) * ∑ c : Fin m, ∑ x ∈ Λ,
            (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj x) Y_bell)) ^ 2 := by
          linarith [hbase_le, htrans_total]
      _ = (C_base_eff + C_trans_eff) * ∑ c : Fin m, ∑ x ∈ Λ,
            (hsNorm (embedCopySuperOp c (transportedQ U_fin U_fin_inv x) Y)) ^ 2 := by
          rw [hexc_eq]
      _ ≤ (C_base_eff + C_trans_eff) * (C_42 * tensorDirichlet (m := m) D Y) :=
          mul_le_mul_of_nonneg_left hP42 (by positivity)
      _ = C_final * tensorDirichlet (m := m) D Y := by dsimp only [C_final]; ring
  exact ⟨hTensor, hasUniformMLSI_of_hasUniformTensorL2LSI Fam FA CDL hTensor⟩

end FinalAssembly

end QuantumThermalization
