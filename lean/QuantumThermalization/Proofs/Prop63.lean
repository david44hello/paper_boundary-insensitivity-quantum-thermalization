-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Core.FactPackages
import QuantumThermalization.Proofs.LatticeCore
import QuantumThermalization.Proofs.SpinAlgebraProps
import QuantumThermalization.Proofs.GibbsBounds
import QuantumThermalization.Proofs.MatrixTraceProps
import QuantumThermalization.Proofs.SitewiseWiring
import QuantumThermalization.Proofs.PauliTwirl
import QuantumThermalization.Proofs.SuperOpNorms
import QuantumThermalization.Proofs.SuperTwirl
import QuantumThermalization.Proofs.EntropyTreeCore
import QuantumThermalization.Proofs.RankDoubling
import QuantumThermalization.Proofs.Lemma62
import QuantumThermalization.Proofs.Theorem33

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Proposition 6.3 (Preliminary polylog L² LSI)

Constructs the `CommutingExcitationSpace d Λ` of Hermitian matrices on `Λ` equipped with
the transported local vacuum projections `P_x = U ∘ bellProj x ∘ Uinv`, transfers Lemma 6.1
(rank doubling) from `Fin m` to `Config d q Λ`, and applies `binary_tree_entropy_splitting`
(`EntropyTreeCore.lean`) together with Lemma 6.2 (`Lemma62.lean`), Lemma 5.1, Proposition 4.2,
and Theorem 3.3 to prove `prop_6_3_preliminary_polylog_lsi_from_inputs`.
-/

@[expose] public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

section TransportedExcitationSpace

/-- Real submodule of Hermitian operators on `Λ`. -/
def hermSubmodule (d q : ℕ) (Λ : Finset (Site d)) : Submodule ℝ (Op d q Λ) where
  carrier := { X : Op d q Λ | X.IsHermitian }
  add_mem' hX hY := hX.add hY
  zero_mem' := Matrix.isHermitian_zero
  smul_mem' c X hX := by
    change ((c : ℂ) • X).IsHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hX.eq]

abbrev HermOp (d q : ℕ) (Λ : Finset (Site d)) : Type :=
  ↥(hermSubmodule d q Λ)

lemma hsInner_real_of_hermitian {n : Type*} [Fintype n]
    {X Y : Matrix n n ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    Complex.re (hsInner X Y) = Complex.re (hsInner Y X) := by
  unfold hsInner
  rw [hX.eq, hY.eq, Matrix.trace_mul_comm]

lemma twirlOp_singleton_of_notMem {d q : ℕ} {Λ : Finset (Site d)} {x : Site d}
    (hx : x ∉ Λ) (A : Op d q Λ) : twirlOp ({x} : Finset (Site d)) A = A := by
  unfold twirlOp
  have hne : Λ ∩ {x} = ∅ := by
    ext z; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro hz rfl; exact hx hz
  have hsd : Λ \ {x} = Λ := Finset.sdiff_singleton_eq_erase x Λ |>.trans (Finset.erase_eq_of_notMem hx)
  simp only [hne, Finset.card_empty, mul_zero, pow_zero, inv_one, one_smul]
  ext a b
  simp only [embedOp, partialTrace, Matrix.of_apply]
  have hall : ∀ i : Λ, i.1 ∉ Λ \ {x} → a i = b i := fun i hi => by
    rw [hsd] at hi; exact absurd i.2 hi
  rw [ite_eq_left_iff.mpr fun h => absurd hall h]
  have hhem : Λ \ (Λ \ {x}) = ∅ := by rw [hsd, Finset.sdiff_self]
  let c₀ : Config d q (Λ \ (Λ \ {x})) := fun z =>
    False.elim (Finset.notMem_empty z.1 (by simpa [hhem] using z.2))
  rw [Finset.sum_eq_single c₀]
  · congr 1 <;> funext i <;> dsimp only [mergeConfig] <;>
      (have hi : i.1 ∈ Λ \ {x} := by rw [hsd]; exact i.2) <;> simp [hi]
  · intro c _ hc
    exfalso; apply hc; funext z
    exact False.elim (Finset.notMem_empty z.1 (by simpa [hhem] using z.2))
  · intro h; exact absurd (Finset.mem_univ c₀) h

lemma bellProj_preservesHermitian {d q : ℕ} {Λ : Finset (Site d)} (x : Site d) :
    PreservesHermitian (bellProj (d := d) (q := q) (Λ := Λ) x) := by
  intro M
  change twirlOp {x} Mᴴ = (twirlOp {x} M)ᴴ
  by_cases hx : x ∈ Λ
  · rw [twirlOp_singleton_eq_pauli_avg hx Mᴴ, twirlOp_singleton_eq_pauli_avg hx M]
    rw [Matrix.conjTranspose_smul, star_inv₀]
    have h4 : star ((4 : ℂ) ^ q) = (4 : ℂ) ^ q := by simp
    rw [h4]; congr 1
    rw [Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl; intro u _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (onSitePauli_isHermitian hx u).eq,
      Matrix.mul_assoc]
  · rw [twirlOp_singleton_of_notMem hx Mᴴ, twirlOp_singleton_of_notMem hx M]

lemma bellProj_idem {d q : ℕ} {Λ : Finset (Site d)} (x : Site d) (M : Op d q Λ) :
    bellProj x (bellProj x M) = bellProj x M := by
  change twirlOp {x} (twirlOp {x} M) = twirlOp {x} M
  by_cases hx : x ∈ Λ
  · rw [twirlOp_singleton_eq_pauli_avg hx (twirlOp {x} M)]
    have hcomm : ∀ u : Fin (4 ^ q), onSitePauli hx u * twirlOp {x} M * onSitePauli hx u = twirlOp {x} M := by
      intro u
      have hdisj : Disjoint ({x} : Finset (Site d)) (Λ \ {x}) := Finset.disjoint_singleton_left.mpr (by simp)
      have hc : onSitePauli hx u * twirlOp {x} M = twirlOp {x} M * onSitePauli hx u := by
        unfold twirlOp
        rw [Matrix.mul_smul, Matrix.smul_mul, onSitePauli_eq_embedOp hx u]
        congr 1
        exact embedOp_comm_of_disjoint (Finset.singleton_subset_iff.mpr hx) Finset.sdiff_subset hdisj _ _
      rw [hc, Matrix.mul_assoc, onSitePauli_mul_self hx u, Matrix.mul_one]
    simp_rw [hcomm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have h4 : ((4 : ℂ) ^ q) ≠ 0 := by positivity
    have h1 : ((4 : ℂ) ^ q)⁻¹ * ((4 ^ q : ℕ) : ℂ) = 1 := by push_cast; field_simp [h4]
    rw [h1, one_smul]
  · rw [twirlOp_singleton_of_notMem hx, twirlOp_singleton_of_notMem hx]

lemma bellProj_symm {d q : ℕ} {Λ : Finset (Site d)} (x : Site d) (A B : Op d q Λ) :
    hsInner (bellProj x A) B = hsInner A (bellProj x B) := by
  change hsInner (twirlOp {x} A) B = hsInner A (twirlOp {x} B)
  unfold hsInner twirlOp
  have hsc : star (((2 : ℂ) ^ (q * (Λ ∩ {x}).card))⁻¹) = ((2 : ℂ) ^ (q * (Λ ∩ {x}).card))⁻¹ := by
    simp
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul, hsc]
  congr 1
  rw [embedOp_conjTranspose]
  have h1 : (embedOp (Finset.sdiff_subset (s := Λ) (t := {x})) (partialTrace (X := Λ \ {x}) A)ᴴ * B).trace =
      ((partialTrace (X := Λ \ {x}) A)ᴴ * partialTrace (X := Λ \ {x}) B).trace :=
    (trace_mul_partialTrace (Finset.sdiff_subset (s := Λ) (t := {x})) (partialTrace (X := Λ \ {x}) A)ᴴ B).symm
  have h2 : (Aᴴ * embedOp (Finset.sdiff_subset (s := Λ) (t := {x})) (partialTrace (X := Λ \ {x}) B)).trace =
      (partialTrace (X := Λ \ {x}) B * partialTrace (X := Λ \ {x}) Aᴴ).trace := by
    rw [Matrix.trace_mul_comm]
    exact (trace_mul_partialTrace (Finset.sdiff_subset (s := Λ) (t := {x})) (partialTrace (X := Λ \ {x}) B) Aᴴ).symm
  have hptH : partialTrace (X := Λ \ {x}) Aᴴ = (partialTrace (X := Λ \ {x}) A)ᴴ := by
    ext a b; simp [partialTrace, Matrix.conjTranspose_apply]
  rw [h1, h2, hptH, Matrix.trace_mul_comm]

lemma bellProj_comm {d q : ℕ} {Λ : Finset (Site d)} (x y : Site d) (M : Op d q Λ) :
    bellProj x (bellProj y M) = bellProj y (bellProj x M) := by
  change twirlOp {x} (twirlOp {y} M) = twirlOp {y} (twirlOp {x} M)
  by_cases hxy : x = y
  · subst hxy; rfl
  by_cases hx : x ∈ Λ
  · by_cases hy : y ∈ Λ
    · rw [twirlOp_singleton_eq_pauli_avg hx (twirlOp {y} M),
        twirlOp_singleton_eq_pauli_avg hy (twirlOp {x} M)]
      have hL : ∑ u : Fin (4 ^ q), onSitePauli hx u * twirlOp {y} M * onSitePauli hx u =
          twirlOp {y} (∑ u : Fin (4 ^ q), onSitePauli hx u * M * onSitePauli hx u) := by
        rw [show twirlOp {y} (∑ u : Fin (4 ^ q), onSitePauli hx u * M * onSitePauli hx u) =
            twirlOpLin {y} (∑ u : Fin (4 ^ q), onSitePauli hx u * M * onSitePauli hx u) from rfl,
          map_sum]
        apply Finset.sum_congr rfl; intro u _
        change onSitePauli hx u * twirlOp {y} M * onSitePauli hx u =
          twirlOp {y} (onSitePauli hx u * M * onSitePauli hx u)
        rw [twirlOp_singleton_eq_pauli_avg hy M, twirlOp_singleton_eq_pauli_avg hy]
        rw [Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        rw [Matrix.mul_sum, Matrix.sum_mul]
        apply Finset.sum_congr rfl; intro v _
        have hc : onSitePauli hx u * onSitePauli hy v = onSitePauli hy v * onSitePauli hx u := by
          rw [onSitePauli_eq_embedOp hx u, onSitePauli_eq_embedOp hy v]
          exact embedOp_comm_of_disjoint (Finset.singleton_subset_iff.mpr hx)
            (Finset.singleton_subset_iff.mpr hy) (Finset.disjoint_singleton.mpr hxy) _ _
        calc onSitePauli hx u * (onSitePauli hy v * M * onSitePauli hy v) * onSitePauli hx u
            = (onSitePauli hx u * onSitePauli hy v) * M * (onSitePauli hy v * onSitePauli hx u) := by
              simp only [Matrix.mul_assoc]
          _ = (onSitePauli hy v * onSitePauli hx u) * M * (onSitePauli hx u * onSitePauli hy v) := by
              rw [hc]
          _ = onSitePauli hy v * (onSitePauli hx u * M * onSitePauli hx u) * onSitePauli hy v := by
              simp only [Matrix.mul_assoc]
      rw [hL, show ((4 : ℂ) ^ q)⁻¹ • twirlOp {y} (∑ u : Fin (4 ^ q), onSitePauli hx u * M * onSitePauli hx u) =
        twirlOpLin {y} (((4 : ℂ) ^ q)⁻¹ • ∑ u : Fin (4 ^ q), onSitePauli hx u * M * onSitePauli hx u) from
          (map_smul (twirlOpLin {y}) _ _).symm]
      change twirlOp {y} _ = _
      rw [← twirlOp_singleton_eq_pauli_avg hx M, twirlOp_singleton_eq_pauli_avg hy (twirlOp {x} M)]
    · rw [twirlOp_singleton_of_notMem hy, twirlOp_singleton_of_notMem hy]
  · rw [twirlOp_singleton_of_notMem hx, twirlOp_singleton_of_notMem hx]

lemma bellProj_bellState {d q : ℕ} {Λ : Finset (Site d)} {x : Site d} (hx : x ∈ Λ) :
    bellProj x (bellState (d := d) (q := q) Λ) = bellState (d := d) (q := q) Λ := by
  change twirlOp {x} (bellState (d := d) (q := q) Λ) = bellState (d := d) (q := q) Λ
  rw [twirlOp_singleton_eq_pauli_avg hx]
  unfold bellState
  have hterm : ∀ u : Fin (4 ^ q),
      onSitePauli hx u * (((Real.sqrt ((2 : ℝ) ^ (q * Λ.card)))⁻¹ : ℂ) • (1 : Op d q Λ)) * onSitePauli hx u =
      ((Real.sqrt ((2 : ℝ) ^ (q * Λ.card)))⁻¹ : ℂ) • (1 : Op d q Λ) := fun u => by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, onSitePauli_mul_self hx u]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have h4 : ((4 : ℂ) ^ q) ≠ 0 := by positivity
  have h1 : ((4 : ℂ) ^ q)⁻¹ * ((4 ^ q : ℕ) : ℂ) = 1 := by push_cast; field_simp [h4]
  rw [h1, one_smul]

lemma hsNorm_bellState {d q : ℕ} (Λ : Finset (Site d)) :
    hsNorm (bellState (d := d) (q := q) Λ) = 1 := by
  unfold bellState
  rw [hsNorm_smul]
  have h1 : hsNorm (1 : Op d q Λ) = Real.sqrt ((2 : ℝ) ^ (q * Λ.card)) := by
    unfold hsNorm
    rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.trace_one, Fintype.card_pi,
      Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← pow_mul]
    congr 1
    rw [show (((2 ^ (q * Λ.card) : ℕ) : ℂ)) = (((2 : ℝ) ^ (q * Λ.card) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  rw [h1, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'

lemma cfc_real_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).IsHermitian := by
  rw [hA.cfc_eq f]
  unfold Matrix.IsHermitian.cfc
  simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
  change ((hA.eigenvectorUnitary : Matrix n n ℂ) * _ * (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ)ᴴ = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]
  congr 2
  ext i j; by_cases hij : i = j
  · subst hij; simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]

/-- Construct the `CommutingExcitationSpace d Λ` for a first-transport frame `(U, Uinv)`. -/
noncomputable abbrev transportedExcitationSpace {d q : ℕ} {Λ : Finset (Site d)}
    {D : Op d q Λ} {C_u c_u θ_u : ℝ} {U Uinv : SuperOp d q Λ}
    (hD : D.IsHermitian) (hT : IsFirstTransport D C_u c_u θ_u U Uinv) :
    CommutingExcitationSpace d Λ where
  V := HermOp d q Λ
  instAdd := inferInstance
  instMod := inferInstance
  inner X Y := Complex.re (hsInner X.1 Y.1)
  inner_symm X Y := hsInner_real_of_hermitian X.2 Y.2
  inner_add_left X Y Z := by
    change Complex.re (hsInner (X.1 + Y.1) Z.1) = _
    unfold hsInner
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  inner_smul_left c X Y := by
    change Complex.re (hsInner ((c : ℂ) • X.1) Y.1) = _
    unfold hsInner
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, Complex.star_def,
      Complex.conj_ofReal, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  inner_nonneg X := by
    have hsq := hsNorm_sq X.1
    rw [show Complex.re (hsInner X.1 X.1) = Complex.re (X.1ᴴ * X.1).trace from rfl, ← hsq]
    exact sq_nonneg _
  inner_eq_zero X h0 := by
    apply Subtype.ext
    have hsq := hsNorm_sq X.1
    have hnsq : (hsNorm X.1) ^ 2 = 0 := by rw [hsq]; exact h0
    exact hsNorm_eq_zero_iff_mat.mp (sq_eq_zero_iff.mp hnsq)
  P i :=
    { toFun := fun X => ⟨transportedP U Uinv i X.1, by
        change (transportedP U Uinv i X.1).IsHermitian
        unfold transportedP
        simp only [LinearMap.comp_apply, Matrix.IsHermitian]
        rw [← hT.2.2.2.2.1, ← bellProj_preservesHermitian i, ← hT.2.2.2.2.2.1, X.2.eq]⟩
      map_add' := fun X Y => Subtype.ext (by
        change transportedP U Uinv i (X.1 + Y.1) = transportedP U Uinv i X.1 + transportedP U Uinv i Y.1
        rw [map_add])
      map_smul' := fun c X => Subtype.ext (by
        change transportedP U Uinv i ((c : ℂ) • X.1) = (c : ℂ) • transportedP U Uinv i X.1
        rw [map_smul]) }
  P_idem i X := Subtype.ext (by
    change transportedP U Uinv i (transportedP U Uinv i X.1) = transportedP U Uinv i X.1
    unfold transportedP
    simp only [LinearMap.comp_apply]
    have hRL : Uinv (U (bellProj i (Uinv X.1))) = bellProj i (Uinv X.1) := by
      have := LinearMap.congr_fun hT.2.2.2.1 (bellProj i (Uinv X.1)); simpa using this
    rw [hRL, bellProj_idem])
  P_symm i X Y := by
    change Complex.re (hsInner (transportedP U Uinv i X.1) Y.1) =
      Complex.re (hsInner X.1 (transportedP U Uinv i Y.1))
    unfold transportedP
    simp only [LinearMap.comp_apply]
    have h1 : hsInner (U (bellProj i (Uinv X.1))) Y.1 = hsInner (bellProj i (Uinv X.1)) (Uinv Y.1) := by
      have hLR : U (Uinv Y.1) = Y.1 := by
        have := LinearMap.congr_fun hT.2.2.1 Y.1; simpa using this
      conv_lhs => rw [← hLR]
      exact hT.1 _ _
    have h2 : hsInner X.1 (U (bellProj i (Uinv Y.1))) = hsInner (Uinv X.1) (bellProj i (Uinv Y.1)) := by
      have hLR : U (Uinv X.1) = X.1 := by
        have := LinearMap.congr_fun hT.2.2.1 X.1; simpa using this
      conv_lhs => rw [← hLR]
      exact hT.1 _ _
    rw [h1, h2, bellProj_symm]
  P_comm i j X := Subtype.ext (by
    change transportedP U Uinv i (transportedP U Uinv j X.1) =
      transportedP U Uinv j (transportedP U Uinv i X.1)
    unfold transportedP
    simp only [LinearMap.comp_apply]
    have h1 : Uinv (U (bellProj j (Uinv X.1))) = bellProj j (Uinv X.1) := by
      have := LinearMap.congr_fun hT.2.2.2.1 (bellProj j (Uinv X.1)); simpa using this
    have h2 : Uinv (U (bellProj i (Uinv X.1))) = bellProj i (Uinv X.1) := by
      have := LinearMap.congr_fun hT.2.2.2.1 (bellProj i (Uinv X.1)); simpa using this
    rw [h1, h2, bellProj_comm])
  omega := ⟨gibbsPurif D, by
    change (gibbsPurif D).IsHermitian
    have : Nonempty (Config d q Λ) := ⟨fun _ => ⟨0, by positivity⟩⟩
    exact cfc_real_isHermitian (gibbsState_posDef hD).isHermitian Real.sqrt⟩
  omega_norm := by
    change Complex.re (hsInner (gibbsPurif D) (gibbsPurif D)) = 1
    rw [← hT.2.2.2.2.2.2.1, hT.1]
    have hsq := hsNorm_sq (bellState (d := d) (q := q) Λ)
    rw [show Complex.re (hsInner (bellState Λ) (bellState Λ)) =
        Complex.re ((bellState Λ)ᴴ * bellState Λ).trace from rfl, ← hsq, hsNorm_bellState, one_pow]
  P_omega i hi := Subtype.ext (by
    change transportedP U Uinv i (gibbsPurif D) = gibbsPurif D
    unfold transportedP
    simp only [LinearMap.comp_apply, ← hT.2.2.2.2.2.2.1]
    have hRL : Uinv (U (bellState Λ)) = bellState Λ := by
      have := LinearMap.congr_fun hT.2.2.2.1 (bellState Λ); simpa using this
    rw [hRL, bellProj_bellState hi])
  joint_vacuum X hfix := by
    let M : Op d q Λ := Uinv X.1
    have hM_herm : M.IsHermitian := by
      dsimp only [M]; rw [Matrix.IsHermitian, ← hT.2.2.2.2.2.1, X.2.eq]
    have hM_fix : ∀ i ∈ Λ, twirlOp ({i} : Finset (Site d)) M = M := by
      intro i hi
      have h1 := congrArg Subtype.val (hfix i hi)
      change U (bellProj i M) = X.1 at h1
      have h2 := congrArg Uinv h1
      have hRL : Uinv (U (bellProj i M)) = bellProj i M := by
        have := LinearMap.congr_fun hT.2.2.2.1 (bellProj i M); simpa using this
      rw [hRL] at h2
      exact h2
    have hseq_fix : seqTwirl Λ.toList M = M := by
      have hgen : ∀ L : List (Site d), (∀ z ∈ L, z ∈ Λ) → seqTwirl L M = M := by
        intro L; induction L with
        | nil => intro _; rfl
        | cons z rest ih =>
          intro hL
          dsimp only [seqTwirl]
          rw [ih (fun w hw => hL w (List.mem_cons_of_mem z hw)), hM_fix z (hL z (List.mem_cons_self ..))]
      exact hgen Λ.toList fun z hz => Finset.mem_toList.mp hz
    obtain ⟨N, hN⟩ := seqTwirl_mem_support_off Λ.toList (fun z hz => Finset.mem_toList.mp hz) M
    rw [hseq_fix] at hN
    have hΛ_eq : Λ \ Λ.toList.toFinset = ∅ := by
      rw [Finset.toList_toFinset, Finset.sdiff_self]
    have hM_sc : ∃ c : ℂ, M = c • (1 : Op d q Λ) := by
      let e0 : Config d q (Λ \ Λ.toList.toFinset) :=
        fun z => False.elim (Finset.notMem_empty z.1 (by simpa [hΛ_eq] using z.2))
      refine ⟨N e0 e0, ?_⟩
      rw [hN]; ext a b
      simp only [embedOp, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hab : a = b
      · subst hab
        rw [ite_eq_left_iff.mpr fun h => absurd (fun _ _ => rfl) h,
          ite_eq_left_iff.mpr fun h => absurd rfl h, mul_one]
        congr 1 <;> funext z <;> exact False.elim (Finset.notMem_empty z.1 (by simpa [hΛ_eq] using z.2))
      · rw [ite_eq_right_iff.mpr fun h => absurd h hab, mul_zero]
        have hnot : ¬ ∀ i : Λ, i.1 ∉ Λ \ Λ.toList.toFinset → a i = b i := fun h =>
          hab (funext fun i => h i (by rw [hΛ_eq]; exact Finset.notMem_empty _))
        rw [ite_eq_right_iff.mpr fun h => absurd h hnot]
    obtain ⟨c, hc⟩ := hM_sc
    have hc_real : c = (Complex.re c : ℂ) := by
      haveI : Nonempty (Config d q Λ) := ⟨fun _ => ⟨0, by positivity⟩⟩
      let i0 : Config d q Λ := Classical.arbitrary _
      have hdiag := congrFun (congrFun hM_herm.eq i0) i0
      rw [hc] at hdiag
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one, Complex.star_def] at hdiag
      apply Complex.ext
      · rfl
      · have him := congrArg Complex.im hdiag
        simp only [Complex.conj_im] at him
        simp only [Complex.ofReal_im]; linarith
    let r_sc : ℝ := Complex.re c * Real.sqrt ((2 : ℝ) ^ (q * Λ.card))
    refine ⟨r_sc, Subtype.ext ?_⟩
    have hM_bell : M = (r_sc : ℂ) • bellState Λ := by
      rw [hc, hc_real]
      unfold bellState
      rw [smul_smul]
      congr 1
      dsimp only [r_sc]
      have hpos : 0 < Real.sqrt ((2 : ℝ) ^ (q * Λ.card)) := Real.sqrt_pos.mpr (by positivity)
      push_cast; field_simp [hpos.ne']
    have hLR : U M = X.1 := by
      dsimp only [M]; have := LinearMap.congr_fun hT.2.2.1 X.1; simpa using this
    change X.1 = (r_sc : ℂ) • gibbsPurif D
    rw [← hLR, hM_bell, map_smul, hT.2.2.2.2.2.2.1]

/-- Helper: polynomial evaluation equals `cfc` for any Hermitian matrix on a finite type. -/
private lemma cfc_poly_eval_gen {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (p : Polynomial ℝ) :
    cfc (fun u : ℝ => p.eval u) A = Polynomial.aeval A p := by
  have hspec : ∀ f : ℝ → ℝ, cfc f A =
      (hA.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *
        (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := fun f => by
    rw [hA.cfc_eq f]; simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose, Function.comp_def]
  have hU : (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hU' : (hA.eigenvectorUnitary : Matrix n n ℂ) * (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ = 1 :=
    Unitary.coe_mul_star_self hA.eigenvectorUnitary
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, ← hp, ← hq, hspec, hspec, hspec]
    simp only [Polynomial.eval_add, Complex.ofReal_add]
    rw [← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  | monomial k a =>
    simp only [Polynomial.eval_monomial, Polynomial.aeval_monomial]
    have hpow : ∀ m : ℕ, A ^ m =
        (hA.eigenvectorUnitary : Matrix n n ℂ) *
          Matrix.diagonal (fun i => ((hA.eigenvalues i ^ m : ℝ) : ℂ)) *
          (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
      intro m; induction m with
      | zero => simp [pow_zero, hU']
      | succ m ih =>
        rw [pow_succ, ih]
        have hA_eq : A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
            Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
            (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
          simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
            using hA.spectral_theorem
        calc (hA.eigenvectorUnitary : Matrix n n ℂ) *
              Matrix.diagonal (fun i => ((hA.eigenvalues i ^ m : ℝ) : ℂ)) *
              (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * A
            = (hA.eigenvectorUnitary : Matrix n n ℂ) *
              Matrix.diagonal (fun i => ((hA.eigenvalues i ^ m : ℝ) : ℂ)) *
              (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
              ((hA.eigenvectorUnitary : Matrix n n ℂ) *
                Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
                (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ) := by rw [← hA_eq]
          _ = (hA.eigenvectorUnitary : Matrix n n ℂ) *
                (Matrix.diagonal (fun i => ((hA.eigenvalues i ^ m : ℝ) : ℂ)) *
                  Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))) *
                (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ, hU, Matrix.one_mul]
          _ = _ := by
              congr 2; ext i j; by_cases hij : i = j
              · subst hij; simp [Matrix.diagonal_mul_diagonal, pow_succ]
              · simp [hij]
    have halg : (algebraMap ℝ (Matrix n n ℂ) a) * A ^ k = (a : ℂ) • A ^ k := by
      rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
      ext i j; simp [Complex.real_smul]
    rw [hspec, halg, hpow k, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j; by_cases hij : i = j
    · subst hij; simp [Matrix.diagonal_apply_eq]
    · simp [hij]

/-- Transfer Lemma 6.1 (rank doubling) from `Fin m` to `Op d q Λ` via `Fintype.equivFin`. -/
private lemma rank_doubling_op {d q : ℕ} {Λ : Finset (Site d)}
    (RD : TraceDerivativeFacts) (σ X Z₁ : Op d q Λ)
    (hσ : σ.PosDef) (hσ_tr : σ.trace = 1) (hX : X.IsHermitian) (hZ : Z₁.IsHermitian) :
    let dF := if hsNorm X = 0 then 0 else
      let Xhat := ((hsNorm X)⁻¹ : ℂ) • X
      let G := matLog (Xhat * Xhat) * Xhat +
        ((1 / 2 : ℂ)) • ((-matLog σ) * Xhat + Xhat * (-matLog σ))
      2 * hsNorm X * Complex.re (hsInner Z₁ G)
    homEnt σ (X + Z₁) ≤
      homEnt σ X + dF + homEnt σ Z₁ + (2 + Real.log 2) * (hsNorm Z₁) ^ 2 := by
  let m := Fintype.card (Config d q Λ)
  let e : Config d q Λ ≃ Fin m := Fintype.equivFin (Config d q Λ)
  let φ : Op d q Λ ≃⋆ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ :=
    { toFun := Matrix.reindex e e
      invFun := Matrix.reindex e.symm e.symm
      left_inv := fun A => by ext i j; simp [Matrix.reindex_apply]
      right_inv := fun A => by ext i j; simp [Matrix.reindex_apply]
      map_mul' := fun A B => by
        ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
        exact Fintype.sum_equiv e _ _ fun k => by simp
      map_add' := fun A B => by ext i j; simp [Matrix.reindex_apply]
      map_smul' := fun c A => by ext i j; simp [Matrix.reindex_apply]
      map_star' := fun A => by ext i j; simp [Matrix.reindex_apply, Matrix.conjTranspose_apply] }
  have htr_φ : ∀ A : Op d q Λ, (φ A).trace = A.trace := fun A => by
    simp only [Matrix.trace, Matrix.diag, φ, StarAlgEquiv.coe_mk, Equiv.coe_fn_mk,
      Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv e.symm _ _ fun i => by simp
  have hhs_φ : ∀ A B : Op d q Λ, hsInner (φ A) (φ B) = hsInner A B := fun A B => by
    unfold hsInner
    rw [show (φ A)ᴴ = φ (Aᴴ) from (map_star φ A).symm, ← map_mul φ, htr_φ]
  have hnorm_φ : ∀ A : Op d q Λ, hsNorm (φ A) = hsNorm A := fun A => by
    unfold hsNorm
    rw [show (φ A)ᴴ = φ (Aᴴ) from (map_star φ A).symm, ← map_mul φ, htr_φ]
  have hlog_φ : ∀ A : Op d q Λ, A.IsHermitian → matLog (φ A) = φ (matLog A) := fun A hA => by
    unfold matLog
    have hφA : (φ A).IsHermitian := by
      rw [Matrix.IsHermitian, show (φ A)ᴴ = φ Aᴴ from (map_star φ A).symm, hA.eq]
    let S : Finset ℝ := Finset.univ.image hA.eigenvalues ∪ Finset.univ.image hφA.eigenvalues
    let p : Polynomial ℝ := Lagrange.interpolate S id Real.log
    have hp : ∀ x ∈ S, p.eval x = Real.log x := fun x hx =>
      Lagrange.eval_interpolate_at_node Real.log (Set.injOn_id _) hx
    have hA_eq : cfc Real.log A = cfc (fun u : ℝ => p.eval u) A := by
      rw [hA.cfc_eq, hA.cfc_eq]
      unfold Matrix.IsHermitian.cfc; congr 2; ext i
      have hmem : hA.eigenvalues i ∈ S :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      simp [hp _ hmem]
    have hφA_eq : cfc Real.log (φ A) = cfc (fun u : ℝ => p.eval u) (φ A) := by
      rw [hφA.cfc_eq, hφA.cfc_eq]
      unfold Matrix.IsHermitian.cfc; congr 2; ext i
      have hmem : hφA.eigenvalues i ∈ S :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      simp [hp _ hmem]
    rw [hA_eq, hφA_eq, cfc_poly_eval_gen hA p, cfc_poly_eval_gen hφA p]
    have hφ_aeval : ∀ q : Polynomial ℝ, φ (Polynomial.aeval A q) = Polynomial.aeval (φ A) q := by
      intro q; induction q using Polynomial.induction_on' with
      | add q1 q2 h1 h2 => rw [map_add, map_add, map_add, h1, h2]
      | monomial k a =>
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
          Matrix.one_mul]
        rw [show (a : ℝ) • A ^ k = ((a : ℂ)) • A ^ k by ext i j; simp [Complex.real_smul],
          show (a : ℝ) • (φ A) ^ k = ((a : ℂ)) • (φ A) ^ k by ext i j; simp [Complex.real_smul],
          map_smul φ, map_pow φ]
    exact (hφ_aeval p).symm
  have hhom_φ : ∀ A : Op d q Λ, A.IsHermitian → homEnt (φ σ) (φ A) = homEnt σ A := fun A hA => by
    unfold homEnt
    rw [hnorm_φ A]
    split_ifs with h0
    · rfl
    · dsimp only
      congr 1
      have hAA_h : (A * A).IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hA.eq]
      have hsc_h : ((((hsNorm A) ^ 2 : ℝ) : ℂ)⁻¹ • (A * A)).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_inv₀, Complex.star_def,
          Complex.conj_ofReal, hAA_h.eq]
      have heq : (φ A * φ A) * (matLog ((((hsNorm A) ^ 2 : ℝ) : ℂ)⁻¹ • (φ A * φ A)) - matLog (φ σ)) =
          φ ((A * A) * (matLog ((((hsNorm A) ^ 2 : ℝ) : ℂ)⁻¹ • (A * A)) - matLog σ)) := by
        rw [← map_mul φ, ← map_smul φ, hlog_φ _ hsc_h, hlog_φ σ hσ.isHermitian, ← map_sub φ, ← map_mul φ]
      rw [heq, htr_φ]
  have hσ_pd : (φ σ).PosDef := by
    have hσ_h : (φ σ).IsHermitian := by
      rw [Matrix.IsHermitian, show (φ σ)ᴴ = φ σᴴ from (map_star φ σ).symm, hσ.isHermitian.eq]
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hσ_h, fun {v} hv => ?_⟩
    let w : Config d q Λ → ℂ := fun k => v (e k)
    have hw_ne : w ≠ 0 := fun h => hv (funext fun i => by
      have := congrFun h (e.symm i); simpa [w] using this)
    have heq : star v ⬝ᵥ (φ σ).mulVec v = star w ⬝ᵥ σ.mulVec w := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, φ, StarAlgEquiv.coe_mk, Equiv.coe_fn_mk,
        Matrix.reindex_apply, Matrix.submatrix_apply]
      refine Fintype.sum_equiv e.symm _ (fun k => star (w k) * ∑ l, σ k l * w l) fun i => ?_
      congr 1
      · simp [w]
      · refine Fintype.sum_equiv e.symm _ (fun l => σ (e.symm i) l * w l) fun j => ?_
        simp [w]
    rw [heq]; exact (Matrix.posDef_iff_dotProduct_mulVec.mp hσ).2 hw_ne
  have hX_h : (φ X).IsHermitian := by
    rw [Matrix.IsHermitian, show (φ X)ᴴ = φ Xᴴ from (map_star φ X).symm, hX.eq]
  have hZ_h : (φ Z₁).IsHermitian := by
    rw [Matrix.IsHermitian, show (φ Z₁)ᴴ = φ Z₁ᴴ from (map_star φ Z₁).symm, hZ.eq]
  have hrd := proof_lem_6_1_rank_doubling RD (φ σ) (φ X) (φ Z₁) hσ_pd (by rw [htr_φ, hσ_tr]) hX_h hZ_h
  dsimp only at hrd ⊢
  rw [← map_add φ, hhom_φ (X + Z₁) (hX.add hZ), hhom_φ X hX, hhom_φ Z₁ hZ,
    hnorm_φ X, hnorm_φ Z₁] at hrd
  have hdF_eq :
      (if hsNorm X = 0 then 0 else
        2 * hsNorm X * Complex.re (hsInner (φ Z₁)
          (matLog ((((hsNorm X)⁻¹ : ℂ) • φ X) * (((hsNorm X)⁻¹ : ℂ) • φ X)) *
            (((hsNorm X)⁻¹ : ℂ) • φ X) +
          ((1 / 2 : ℂ)) • ((-matLog (φ σ)) * (((hsNorm X)⁻¹ : ℂ) • φ X) +
            (((hsNorm X)⁻¹ : ℂ) • φ X) * (-matLog (φ σ)))))) =
      (if hsNorm X = 0 then 0 else
        2 * hsNorm X * Complex.re (hsInner Z₁
          (matLog ((((hsNorm X)⁻¹ : ℂ) • X) * (((hsNorm X)⁻¹ : ℂ) • X)) *
            (((hsNorm X)⁻¹ : ℂ) • X) +
          ((1 / 2 : ℂ)) • ((-matLog σ) * (((hsNorm X)⁻¹ : ℂ) • X) +
            (((hsNorm X)⁻¹ : ℂ) • X) * (-matLog σ))))) := by
    split_ifs with h0
    · rfl
    · congr 2
      have hXh : ((((hsNorm X)⁻¹ : ℂ) • X) * (((hsNorm X)⁻¹ : ℂ) • X)).IsHermitian := by
        have h1 : (((hsNorm X)⁻¹ : ℂ) • X).IsHermitian := by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_inv₀, Complex.star_def,
            Complex.conj_ofReal, hX.eq]
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, h1.eq]
      have hG_eq :
          matLog ((((hsNorm X)⁻¹ : ℂ) • φ X) * (((hsNorm X)⁻¹ : ℂ) • φ X)) * (((hsNorm X)⁻¹ : ℂ) • φ X) +
          ((1 / 2 : ℂ)) • ((-matLog (φ σ)) * (((hsNorm X)⁻¹ : ℂ) • φ X) +
            (((hsNorm X)⁻¹ : ℂ) • φ X) * (-matLog (φ σ))) =
          φ (matLog ((((hsNorm X)⁻¹ : ℂ) • X) * (((hsNorm X)⁻¹ : ℂ) • X)) * (((hsNorm X)⁻¹ : ℂ) • X) +
          ((1 / 2 : ℂ)) • ((-matLog σ) * (((hsNorm X)⁻¹ : ℂ) • X) +
            (((hsNorm X)⁻¹ : ℂ) • X) * (-matLog σ))) := by
        rw [← map_smul φ, ← map_mul φ, hlog_φ _ hXh, hlog_φ σ hσ.isHermitian, ← map_neg φ,
          ← map_mul φ, ← map_mul φ, ← map_mul φ, ← map_add φ, ← map_smul φ, ← map_add φ]
      rw [hG_eq, hhs_φ]
  rwa [hdF_eq] at hrd

private lemma homEnt_smul_real {n : Type*} [Fintype n] [DecidableEq n]
    (σ X : Matrix n n ℂ) (c : ℝ) :
    homEnt σ ((c : ℂ) • X) = c ^ 2 * homEnt σ X := by
  unfold homEnt
  by_cases hc : c = 0
  · subst hc; simp [hsNorm_zero]
  by_cases hv : hsNorm X = 0
  · rw [hsNorm_smul, hv, mul_zero, ite_eq_left_iff.mpr fun h => absurd rfl h,
      ite_eq_left_iff.mpr fun h => absurd rfl h, mul_zero]
  · have hne : hsNorm ((c : ℂ) • X) ≠ 0 := by
      rw [hsNorm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_ne_zero (abs_ne_zero.mpr hc) hv
    rw [ite_eq_right_iff.mpr fun h => absurd h hne, ite_eq_right_iff.mpr fun h => absurd h hv]
    dsimp only
    have hsq_eq : (hsNorm ((c : ℂ) • X)) ^ 2 = c ^ 2 * (hsNorm X) ^ 2 := by
      rw [hsNorm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hmul_eq : ((c : ℂ) • X) * ((c : ℂ) • X) = ((c ^ 2 : ℝ) : ℂ) • (X * X) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; push_cast; ring
    have hnorm_eq : ((((hsNorm ((c : ℂ) • X)) ^ 2 : ℝ) : ℂ))⁻¹ • (((c : ℂ) • X) * ((c : ℂ) • X)) =
        ((((hsNorm X) ^ 2 : ℝ) : ℂ))⁻¹ • (X * X) := by
      rw [hsq_eq, hmul_eq, smul_smul]
      congr 1
      have hc2 : (c ^ 2 : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 hc
      have hv2 : ((hsNorm X) ^ 2 : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 hv
      push_cast; field_simp [hc2, hv2]
    rw [hnorm_eq, hmul_eq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma matLog_sq_comm {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    matLog (X * X) * X = X * matLog (X * X) := by
  have hXX : (X * X).IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hX.eq]
  let S : Finset ℝ := Finset.univ.image hXX.eigenvalues
  let p : Polynomial ℝ := Lagrange.interpolate S id Real.log
  have hp : ∀ x ∈ S, p.eval x = Real.log x := fun x hx =>
    Lagrange.eval_interpolate_at_node Real.log (Set.injOn_id _) hx
  have hlog : matLog (X * X) = Polynomial.aeval (X * X) p := by
    unfold matLog
    rw [← cfc_poly_eval_gen hXX p, hXX.cfc_eq, hXX.cfc_eq]
    unfold Matrix.IsHermitian.cfc; congr 2; ext i
    simp [hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))]
  rw [hlog]
  have hcomm_pow : ∀ k : ℕ, (X * X) ^ k * X = X * (X * X) ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      calc (X * X) ^ k * (X * X) * X
          = ((X * X) ^ k * X) * (X * X) := by simp only [Matrix.mul_assoc]
        _ = (X * (X * X) ^ k) * (X * X) := by rw [ih]
        _ = X * ((X * X) ^ k * (X * X)) := by simp only [Matrix.mul_assoc]
  induction p using Polynomial.induction_on' with
  | add p1 p2 h1 h2 => rw [map_add, Matrix.add_mul, Matrix.mul_add, h1, h2]
  | monomial k a =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, hcomm_pow k]

end TransportedExcitationSpace

section Prop63Main

set_option maxHeartbeats 600000 in
/-- **Proof of Proposition 6.3 (Preliminary polylog L² LSI)** from Lemma 6.1, Lemma 6.2,
`EntropyTreeCore`, Lemma 5.1, Proposition 4.2, and Theorem 3.3. -/
theorem prop_6_3_preliminary_polylog_lsi_from_inputs {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (RD : TraceDerivativeFacts) (QI : MatrixInequalityFacts d q)
    (hScreen : HasExpScreening Fam)
    (hThm33 : ∃ C c θ : ℝ, 0 < C ∧ 0 < c ∧ 0 < θ ∧ θ ≤ 1 ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
        ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ∃ U Uinv : SuperOp d q Λ,
            IsFirstTransport (partialInsertionHam I Λ y s) C c θ U Uinv)
    (hProp42_part1 : ∀ (C_u c_u θ_u : ℝ), 0 < C_u → 0 < c_u → 0 < θ_u → θ_u ≤ 1 →
      ∃ C : ℝ, 0 < C ∧
        ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
          ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
            let D := partialInsertionHam I Λ y s
            ∀ (U Uinv : SuperOp d q Λ), IsFirstTransport D C_u c_u θ_u U Uinv →
              ∀ (Y : Op d q Λ),
                ∑ x ∈ Λ, (hsNorm (transportedQ U Uinv x Y)) ^ 2 ≤ C * ckgDirichlet D Y)
    (hLem51 : ∀ (C_u c_u θ_u : ℝ), 0 < C_u → 0 < c_u → 0 < θ_u → θ_u ≤ 1 →
      ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧
        ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
          ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
            let D := partialInsertionHam I Λ y s
            let σ := gibbsState D
            let ell := Real.log (2 * (Λ.card : ℝ))
            ∀ (U Uinv : SuperOp d q Λ), IsFirstTransport D C_u c_u θ_u U Uinv →
              ∃ r : ℕ, (r : ℝ) ≤ C * (1 + ell) ^ k ∧
                ∀ (i : Site d), i ∈ Λ → ∀ (X : Op d q Λ),
                  X.IsHermitian → transportedP U Uinv i X = X → hsNorm X = 1 →
                  let G := matLog (X * X) * X +
                    ((1 / 2 : ℂ)) • ((-matLog σ) * X + X * (-matLog σ))
                  hsNorm (transportedQ U Uinv i G) ≤
                    C * (1 + ell) ^ k *
                      Real.sqrt (∑ j ∈ ball Λ i r, (hsNorm (transportedQ U Uinv j X)) ^ 2) +
                    C * ((Λ.card : ℝ) ^ (-10 : ℤ))) :
    (∀ (C_u c_u θ_u : ℝ), 0 < C_u → 0 < c_u → 0 < θ_u → θ_u ≤ 1 →
      ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧
        ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
          ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
            let D := partialInsertionHam I Λ y s
            ∀ (U Uinv : SuperOp d q Λ), IsFirstTransport D C_u c_u θ_u U Uinv →
              ∀ (Y : Op d q Λ), Y.IsHermitian →
                homEnt (gibbsState D) Y ≤
                  C * (1 + Real.log (2 * (Λ.card : ℝ))) ^ k *
                    (∑ x ∈ Λ, (hsNorm (transportedQ U Uinv x Y)) ^ 2) ∧
                (∑ x ∈ Λ, (hsNorm (transportedQ U Uinv x Y)) ^ 2) ≤
                  C * ckgDirichlet D Y) ∧
    (∃ C' k' : ℝ, 0 < C' ∧ 0 ≤ k' ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
        ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          let D := partialInsertionHam I Λ y s
          ∀ (Y : Op d q Λ), Y.IsHermitian →
            homEnt (gibbsState D) Y ≤
              C' * (1 + Real.log (2 * (Λ.card : ℝ))) ^ k' * ckgDirichlet D Y) := by
  have hPart1 : ∀ (C_u c_u θ_u : ℝ), 0 < C_u → 0 < c_u → 0 < θ_u → θ_u ≤ 1 →
      ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧
        ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
          ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
            let D := partialInsertionHam I Λ y s
            ∀ (U Uinv : SuperOp d q Λ), IsFirstTransport D C_u c_u θ_u U Uinv →
              ∀ (Y : Op d q Λ), Y.IsHermitian →
                homEnt (gibbsState D) Y ≤
                  C * (1 + Real.log (2 * (Λ.card : ℝ))) ^ k *
                    (∑ x ∈ Λ, (hsNorm (transportedQ U Uinv x Y)) ^ 2) ∧
                (∑ x ∈ Λ, (hsNorm (transportedQ U Uinv x Y)) ^ 2) ≤
                  C * ckgDirichlet D Y := by
    intro C_u c_u θ_u hCu hcu hθu0 hθu1
    obtain ⟨C_51, k_51, hC51, hk51, h51⟩ := hLem51 C_u c_u θ_u hCu hcu hθu0 hθu1
    obtain ⟨C_62, k_62, hC62, hk62, h62⟩ :=
      lem_6_2_terminal_sector_entropy_proved Fam QI hScreen C_u c_u θ_u hCu hcu hθu0 hθu1
    obtain ⟨C_42, hC42, h42⟩ := hProp42_part1 C_u c_u θ_u hCu hcu hθu0 hθu1
    let k : ℝ := max k_62 (((d + 1 : ℕ) : ℝ) * k_51)
    have hk_nn : 0 ≤ k := le_trans hk62 (le_max_left _ _)
    let C_tree : ℝ := C_62 + 2 * (2 + Real.log 2) +
      C_51 * (1 + (2 * C_51 + 1) ^ d) + C_51
    let C : ℝ := max C_42 C_tree
    have hC_pos : 0 < C := lt_of_lt_of_le hC42 (le_max_left _ _)
    refine ⟨C, k, hC_pos, hk_nn, ?_⟩
    intro I Λ hFam y hy s hs D U Uinv hT Y hY
    have hD_herm : D.IsHermitian := partialInsertionHam_isHermitian I Λ y s
    have hΛ_ne : Λ.Nonempty := Fam.nonempty_of_mem I Λ hFam
    have hΛ_ge1 : (1 : ℝ) ≤ (Λ.card : ℝ) := by exact_mod_cast hΛ_ne.card_pos
    let ell : ℝ := Real.log (2 * (Λ.card : ℝ))
    have hell_nn : 0 ≤ ell := Real.log_nonneg (by linarith)
    have h1ell_ge1 : 1 ≤ 1 + ell := by linarith
    obtain ⟨r, hr_le, hgrad_bd⟩ := h51 I Λ hFam y hy s hs U Uinv hT
    let E := transportedExcitationSpace hD_herm hT
    let σ := gibbsState D
    haveI : Nonempty (Config d q Λ) := ⟨fun _ => ⟨0, by positivity⟩⟩
    obtain ⟨Z, hZpos, hZeq, hσ_cfc⟩ := gibbsState_eq_cfc hD_herm
    have hσ_pd : σ.PosDef := gibbsState_posDef hD_herm
    have hσ_tr : σ.trace = 1 := gibbsState_trace_one hD_herm
    let Fent : HermOp d q Λ → ℝ := fun v => homEnt σ v.1
    let gradF : HermOp d q Λ → HermOp d q Λ := fun v =>
      ⟨matLog (v.1 * v.1) * v.1 + ((1 / 2 : ℂ)) • ((-matLog σ) * v.1 + v.1 * (-matLog σ)), by
        change (matLog (v.1 * v.1) * v.1 + ((1 / 2 : ℂ)) • ((-matLog σ) * v.1 + v.1 * (-matLog σ))).IsHermitian
        have hvv : (v.1 * v.1).IsHermitian := by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, v.2.eq]
        have hlvv : (matLog (v.1 * v.1)).IsHermitian := cfc_real_isHermitian hvv Real.log
        have hcomm_v : matLog (v.1 * v.1) * v.1 = v.1 * matLog (v.1 * v.1) := matLog_sq_comm v.2
        have hlσ : (matLog σ).IsHermitian := cfc_real_isHermitian hσ_pd.isHermitian Real.log
        rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hlvv.eq, v.2.eq,
          hcomm_v, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_neg, hlσ.eq, v.2.eq]
        have hhalf : star ((1 / 2 : ℂ)) = (1 / 2 : ℂ) := by norm_num
        rw [hhalf, add_comm ((-matLog σ) * v.1) (v.1 * (-matLog σ))]⟩
    have hF0 : Fent 0 = 0 := by
      change homEnt σ (0 : Op d q Λ) = 0; simp [homEnt, hsNorm_zero]
    have hFsmul : ∀ (c : ℝ) (v : E.V), Fent (c • v) = c ^ 2 * Fent v := fun c v =>
      homEnt_smul_real σ v.1 c
    have hω_sq : gibbsPurif D * gibbsPurif D = σ := by
      change gibbsPurif D * gibbsPurif D = gibbsState D
      unfold gibbsPurif
      have h1 := cfc_gibbsState_eq_fromEig hD_herm Z hσ_cfc Real.sqrt Real.continuous_sqrt.continuousOn
      have h2 := cfc_gibbsState_eq_fromEig hD_herm Z hσ_cfc id continuous_id.continuousOn
      have h2' : gibbsState D = fromEig hD_herm (Matrix.diagonal fun i => ((Z⁻¹ * Real.exp (-hD_herm.eigenvalues i) : ℝ) : ℂ)) := by
        rw [← cfc_id' ℝ (gibbsState D)]; exact h2
      rw [h1, h2']
      unfold fromEig
      have hU : (hD_herm.eigenvectorUnitary : Op d q Λ)ᴴ * (hD_herm.eigenvectorUnitary : Op d q Λ) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp hD_herm.eigenvectorUnitary.2
      calc (hD_herm.eigenvectorUnitary : Op d q Λ) * _ * (hD_herm.eigenvectorUnitary : Op d q Λ)ᴴ *
            ((hD_herm.eigenvectorUnitary : Op d q Λ) * _ * (hD_herm.eigenvectorUnitary : Op d q Λ)ᴴ)
          = (hD_herm.eigenvectorUnitary : Op d q Λ) *
              ((Matrix.diagonal fun i => (Real.sqrt (Z⁻¹ * Real.exp (-hD_herm.eigenvalues i)) : ℂ)) *
               (Matrix.diagonal fun i => (Real.sqrt (Z⁻¹ * Real.exp (-hD_herm.eigenvalues i)) : ℂ))) *
              (hD_herm.eigenvectorUnitary : Op d q Λ)ᴴ := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (hD_herm.eigenvectorUnitary : Op d q Λ)ᴴ,
              hU, Matrix.one_mul]
        _ = _ := by
            congr 2; ext i j; by_cases hij : i = j
            · subst hij
              simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, ← Complex.ofReal_mul]
              rw [Real.mul_self_sqrt (by positivity)]
            · simp [hij]
    have hω_herm : (gibbsPurif D).IsHermitian := (transportedExcitationSpace hD_herm hT).omega.2
    have hFom : Fent E.omega = 0 := by
      change homEnt σ (gibbsPurif D) = 0
      unfold homEnt
      have hn1 : hsNorm (gibbsPurif D) = 1 := by
        have h1 : (hsNorm (gibbsPurif D)) ^ 2 = 1 := by rw [hsNorm_sq]; exact E.omega_norm
        nlinarith [hsNorm_nonneg_mat (gibbsPurif D)]
      rw [hn1, ite_eq_right_iff.mpr (by norm_num)]
      dsimp only
      rw [one_pow, Complex.ofReal_one, inv_one, one_smul, hω_sq, sub_self,
        Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
    have hGom : gradF E.omega = 0 := Subtype.ext (by
      change matLog (gibbsPurif D * gibbsPurif D) * gibbsPurif D +
        ((1 / 2 : ℂ)) • ((-matLog σ) * gibbsPurif D + gibbsPurif D * (-matLog σ)) = 0
      have hcomm : matLog σ * gibbsPurif D = gibbsPurif D * matLog σ := by
        rw [← hω_sq]; exact matLog_sq_comm hω_herm
      rw [hω_sq, Matrix.neg_mul, Matrix.mul_neg, ← hcomm]
      ext i j; simp; ring)
    have hGneg : gradF (-E.omega) = 0 := Subtype.ext (by
      change matLog ((-gibbsPurif D) * (-gibbsPurif D)) * (-gibbsPurif D) +
        ((1 / 2 : ℂ)) • ((-matLog σ) * (-gibbsPurif D) + (-gibbsPurif D) * (-matLog σ)) = 0
      have h1 := congrArg Subtype.val hGom
      change matLog (gibbsPurif D * gibbsPurif D) * gibbsPurif D +
        ((1 / 2 : ℂ)) • ((-matLog σ) * gibbsPurif D + gibbsPurif D * (-matLog σ)) = 0 at h1
      have heq : matLog ((-gibbsPurif D) * (-gibbsPurif D)) * (-gibbsPurif D) +
          ((1 / 2 : ℂ)) • ((-matLog σ) * (-gibbsPurif D) + (-gibbsPurif D) * (-matLog σ)) =
          -(matLog (gibbsPurif D * gibbsPurif D) * gibbsPurif D +
            ((1 / 2 : ℂ)) • ((-matLog σ) * gibbsPurif D + gibbsPurif D * (-matLog σ))) := by
        ext i j; simp; ring
      rw [heq, h1, neg_zero])
    let A_grad : ℝ := C_51 * (1 + ell) ^ k_51
    let B_grad : ℝ := C_51 * ((Λ.card : ℝ) ^ (-10 : ℤ))
    let L_leaf : ℝ := C_62 * (1 + ell) ^ k_62
    have htree := proof_core_excitation_comparison_and_entropy_splitting.2.2.2.1 d Λ E
      Fent gradF A_grad B_grad L_leaf r (by positivity) (by positivity) (by positivity)
      hF0 hFsmul hFom hGom hGneg
      (fun X Z => by
        have h := rank_doubling_op RD σ X.1 Z.1 hσ_pd hσ_tr X.2 Z.2
        have hnormX : E.norm X = hsNorm X.1 := rfl
        have hnsqZ : E.normSq Z = (hsNorm Z.1) ^ 2 := by
          change Complex.re (hsInner Z.1 Z.1) = (hsNorm Z.1) ^ 2
          rw [hsNorm_sq]; rfl
        have hsmulX : (((hsNorm X.1)⁻¹ • X : HermOp d q Λ) : Op d q Λ) = ((hsNorm X.1)⁻¹ : ℂ) • X.1 := by
          change ((hsNorm X.1)⁻¹ : ℝ) • X.1 = ((hsNorm X.1)⁻¹ : ℂ) • X.1
          ext a b; simp [Complex.real_smul]
        rw [hnormX, hnsqZ]
        change homEnt σ (X.1 + Z.1) ≤ homEnt σ X.1 +
          (if hsNorm X.1 = 0 then 0 else
            2 * hsNorm X.1 * Complex.re (hsInner Z.1 (gradF ((hsNorm X.1)⁻¹ • X)).1)) +
          homEnt σ Z.1 + (2 + Real.log 2) * (hsNorm Z.1) ^ 2
        dsimp only [gradF]
        rw [hsmulX]
        exact h)
      (fun i hi X hPX hXn => by
        have hnorm_eq : ∀ v : E.V, E.norm v = hsNorm v.1 := fun v => by
          unfold CommutingExcitationSpace.norm hsNorm; rfl
        have hnsq_eq : ∀ v : E.V, E.normSq v = (hsNorm v.1) ^ 2 := fun v => by
          unfold CommutingExcitationSpace.normSq; rw [hsNorm_sq]; rfl
        rw [hnorm_eq] at hXn ⊢
        simp_rw [hnsq_eq]
        exact hgrad_bd i hi X.1 X.2 (congrArg Subtype.val hPX) hXn)
      (fun S hS V hVQ hVP hVn => by
        have hnorm_eq : E.norm V = hsNorm V.1 := by unfold CommutingExcitationSpace.norm hsNorm; rfl
        rw [hnorm_eq] at hVn
        have h := h62 I Λ hFam y hy s hs U Uinv hT S hS V.1 V.2 hVn
          (fun i hi => congrArg Subtype.val (hVQ i hi))
          (fun i hi => congrArg Subtype.val (hVP i hi))
        dsimp only [L_leaf, Fent, ell]; linarith)
      ⟨Y, hY⟩
    have hpref : L_leaf + 2 * (2 + Real.log 2) + A_grad * (1 + ((2 * r + 1) ^ d : ℝ)) +
        B_grad * (Λ.card : ℝ) ≤ C * (1 + ell) ^ k := by
      have hk_ge_62 : (1 + ell) ^ k_62 ≤ (1 + ell) ^ k :=
        Real.rpow_le_rpow_of_exponent_le h1ell_ge1 (le_max_left _ _)
      have hk_ge_51 : (1 + ell) ^ k_51 ≤ (1 + ell) ^ k := by
        have hle : k_51 ≤ ((d + 1 : ℕ) : ℝ) * k_51 := by
          have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
          nlinarith
        exact Real.rpow_le_rpow_of_exponent_le h1ell_ge1 (le_trans hle (le_max_right _ _))
      have hk_ge_0 : (1 : ℝ) ≤ (1 + ell) ^ k := Real.one_le_rpow h1ell_ge1 hk_nn
      have h1ell_51 : 1 ≤ (1 + ell) ^ k_51 := Real.one_le_rpow h1ell_ge1 hk51
      have h2r_le : (2 * (r : ℝ) + 1) ^ d ≤ (2 * C_51 + 1) ^ d * ((1 + ell) ^ k_51) ^ d := by
        rw [← mul_pow]
        apply pow_le_pow_left₀ (by positivity)
        nlinarith [hr_le, h1ell_51]
      have hA_term : A_grad * (1 + ((2 * r + 1) ^ d : ℝ)) ≤
          C_51 * (1 + (2 * C_51 + 1) ^ d) * (1 + ell) ^ k := by
        have hpow_d : (1 + ell) ^ k_51 * ((1 + ell) ^ k_51) ^ d =
            (1 + ell) ^ (((d + 1 : ℕ) : ℝ) * k_51) := by
          rw [← Real.rpow_natCast ((1 + ell) ^ k_51) d, ← Real.rpow_mul (by positivity),
            ← Real.rpow_add (by positivity)]
          congr 1; push_cast; ring
        have hpow_le : (1 + ell) ^ (((d + 1 : ℕ) : ℝ) * k_51) ≤ (1 + ell) ^ k :=
          Real.rpow_le_rpow_of_exponent_le h1ell_ge1 (le_max_right _ _)
        calc A_grad * (1 + ((2 * r + 1) ^ d : ℝ))
            = C_51 * (1 + ell) ^ k_51 * (1 + (2 * (r : ℝ) + 1) ^ d) := by
              dsimp only [A_grad]
          _ ≤ C_51 * (1 + ell) ^ k_51 * (1 + (2 * C_51 + 1) ^ d * ((1 + ell) ^ k_51) ^ d) :=
              mul_le_mul_of_nonneg_left (add_le_add le_rfl h2r_le) (by positivity)
          _ = C_51 * (1 + ell) ^ k_51 + C_51 * (2 * C_51 + 1) ^ d *
                ((1 + ell) ^ k_51 * ((1 + ell) ^ k_51) ^ d) := by ring
          _ ≤ C_51 * (1 + ell) ^ k + C_51 * (2 * C_51 + 1) ^ d * (1 + ell) ^ k := by
              rw [hpow_d]
              exact add_le_add (mul_le_mul_of_nonneg_left hk_ge_51 hC51.le)
                (mul_le_mul_of_nonneg_left hpow_le (by positivity))
          _ = C_51 * (1 + (2 * C_51 + 1) ^ d) * (1 + ell) ^ k := by ring
      have hB_term : B_grad * (Λ.card : ℝ) ≤ C_51 * (1 + ell) ^ k := by
        have hpow_le1 : ((Λ.card : ℝ) ^ (-10 : ℤ)) * (Λ.card : ℝ) ≤ 1 := by
          rw [zpow_neg, show (10 : ℤ) = ((10 : ℕ) : ℤ) by rfl, zpow_natCast]
          have h10 : (Λ.card : ℝ) ≤ (Λ.card : ℝ) ^ 10 := by
            calc (Λ.card : ℝ) = (Λ.card : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ (Λ.card : ℝ) ^ 10 := pow_le_pow_right₀ hΛ_ge1 (by norm_num)
          rw [inv_mul_le_iff₀ (by positivity), mul_one]; exact h10
        calc B_grad * (Λ.card : ℝ) = C_51 * (((Λ.card : ℝ) ^ (-10 : ℤ)) * (Λ.card : ℝ)) := by
              dsimp only [B_grad]; ring
          _ ≤ C_51 * 1 := mul_le_mul_of_nonneg_left hpow_le1 hC51.le
          _ ≤ C_51 * (1 + ell) ^ k := mul_le_mul_of_nonneg_left hk_ge_0 hC51.le
      have hL_term : L_leaf ≤ C_62 * (1 + ell) ^ k :=
        mul_le_mul_of_nonneg_left hk_ge_62 hC62.le
      have hlog_term : 2 * (2 + Real.log 2) ≤ 2 * (2 + Real.log 2) * (1 + ell) ^ k := by
        have hpos : 0 ≤ 2 * (2 + Real.log 2) := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
        exact le_mul_of_one_le_right hpos hk_ge_0
      have hCtree_le : C_tree ≤ C := le_max_right _ _
      calc L_leaf + 2 * (2 + Real.log 2) + A_grad * (1 + ((2 * r + 1) ^ d : ℝ)) + B_grad * (Λ.card : ℝ)
          ≤ C_62 * (1 + ell) ^ k + 2 * (2 + Real.log 2) * (1 + ell) ^ k +
            C_51 * (1 + (2 * C_51 + 1) ^ d) * (1 + ell) ^ k + C_51 * (1 + ell) ^ k := by linarith
        _ = C_tree * (1 + ell) ^ k := by dsimp only [C_tree]; ring
        _ ≤ C * (1 + ell) ^ k := mul_le_mul_of_nonneg_right hCtree_le (by positivity)
    have hE_num : E.numEnergy ⟨Y, hY⟩ = ∑ x ∈ Λ, (hsNorm (transportedQ U Uinv x Y)) ^ 2 := by
      unfold CommutingExcitationSpace.numEnergy CommutingExcitationSpace.normSq
      apply Finset.sum_congr rfl; intro x _
      change Complex.re (hsInner (transportedQ U Uinv x Y) (transportedQ U Uinv x Y)) = _
      rw [hsNorm_sq]; rfl
    constructor
    · rw [hE_num] at htree
      exact le_trans htree (mul_le_mul_of_nonneg_right hpref
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    · exact le_trans (h42 I Λ hFam y hy s hs U Uinv hT Y)
        (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun u _ =>
            MeasureTheory.integral_nonneg fun p => mul_nonneg
              (mul_nonneg (ckgGamma_pos p.2).le (inv_nonneg.mpr (Real.cosh_pos _).le)) (sq_nonneg _)))
  refine ⟨hPart1, ?_⟩
  obtain ⟨C_u, c_u, θ_u, hCu, hcu, hθu0, hθu1, h33⟩ := hThm33
  obtain ⟨C, k, hC, hk, h1⟩ := hPart1 C_u c_u θ_u hCu hcu hθu0 hθu1
  refine ⟨C * C, k, by positivity, hk, ?_⟩
  intro I Λ hFam y hy s hs D Y hY
  obtain ⟨U, Uinv, hT⟩ := h33 I Λ hFam y hy s hs
  obtain ⟨ha, hb⟩ := h1 I Λ hFam y hy s hs U Uinv hT Y hY
  have h1ell : 0 ≤ (1 + Real.log (2 * (Λ.card : ℝ))) ^ k := by
    have hΛ1 : (1 : ℝ) ≤ (Λ.card : ℝ) := by exact_mod_cast (Fam.nonempty_of_mem I Λ hFam).card_pos
    have hlog : 0 ≤ Real.log (2 * (Λ.card : ℝ)) := Real.log_nonneg (by linarith)
    positivity
  calc homEnt (gibbsState (partialInsertionHam I Λ y s)) Y
      ≤ C * (1 + Real.log (2 * (Λ.card : ℝ))) ^ k *
          (∑ x ∈ Λ, (hsNorm (transportedQ U Uinv x Y)) ^ 2) := ha
    _ ≤ C * (1 + Real.log (2 * (Λ.card : ℝ))) ^ k * (C * ckgDirichlet (partialInsertionHam I Λ y s) Y) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = C * C * (1 + Real.log (2 * (Λ.card : ℝ))) ^ k * ckgDirichlet (partialInsertionHam I Λ y s) Y := by ring

end Prop63Main

end QuantumThermalization
