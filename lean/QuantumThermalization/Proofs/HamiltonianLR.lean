-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Defs.GaussianCKG
import QuantumThermalization.Core.LocalGradLR
import QuantumThermalization.Proofs.ExteriorCut
import QuantumThermalization.Proofs.GibbsBounds
import QuantumThermalization.Proofs.LatticeCore
import QuantumThermalization.Proofs.MatrixTraceProps
import QuantumThermalization.Proofs.PauliTwirl
import QuantumThermalization.Proofs.SpinAlgebraProps
import QuantumThermalization.Proofs.Theorem33

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Lieb-Robinson bound for finite-range Hamiltonians

The evolution under `D = inducedHam I Λ` is compared with the evolution under
`D' = partialInsertionHam I Λ y 0`, which contains no term that touches `y`. Under `D'` the
commutator with an operator at `y` does not grow. The difference of the two evolutions is
bounded by Duhamel and by the commutator bound for the single interaction terms at `y`.
This gives the bound for two on-site Paulis. Pauli averaging on both sides then gives the
bound for a general observable and a general one-site unitary.
-/

public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

/-- `‖A B - B A‖` does not depend on the order of the two factors. -/
private lemma opNorm_comm_swap {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) :
    opNorm (A * B - B * A) = opNorm (B * A - A * B) := by
  unfold opNorm
  exact norm_sub_rev _ _

/-- `‖A B - B A‖ ≤ 2` when both factors have norm at most one. -/
private lemma opNorm_comm_le_two {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (hA : opNorm A ≤ 1) (hB : opNorm B ≤ 1) : opNorm (A * B - B * A) ≤ 2 := by
  have h1 : opNorm (A * B - B * A) ≤ opNorm A * opNorm B + opNorm B * opNorm A :=
    (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
  have hA0 : 0 ≤ opNorm A := norm_nonneg _
  have hB0 : 0 ≤ opNorm B := norm_nonneg _
  nlinarith

/-- The commutator with a sum is bounded by the sum of the commutators. -/
private lemma opNorm_sum_comm_le {n ι : Type*} [Fintype n] [DecidableEq n] (s : Finset ι)
    (f : ι → Matrix n n ℂ) (M : Matrix n n ℂ) :
    opNorm ((∑ i ∈ s, f i) * M - M * ∑ i ∈ s, f i) ≤ ∑ i ∈ s, opNorm (M * f i - f i * M) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (opNorm_comm_swap (f i) M).le

/-- Two sites of the support of a nonzero interaction term have distance at most `r₀`. -/
private lemma l1Dist_le_range {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    {Z : Finset (Site d)} (hZ : I.term Z ≠ 0) {y z : Site d} (hy : y ∈ Z) (hz : z ∈ Z) :
    l1Dist y z ≤ r₀ := by
  have hdiam : diam Z ≤ r₀ := not_lt.mp fun hlt => hZ (I.term_range Z hlt)
  have hmem : (y, z) ∈ Z ×ˢ Z := Finset.mem_product.mpr ⟨hy, hz⟩
  exact (Finset.le_sup (f := fun p : Site d × Site d => l1Dist p.1 p.2) hmem).trans hdiam

/-- Moving from the nearest point of `Z` to a given point of `Z` costs a factor at most `3`. -/
private lemma exp_dist_le_three_mul {r₀ m n : ℕ} (a : ℝ) (h : n ≤ m + r₀) :
    Real.exp (a - ((r₀ + 1 : ℕ) : ℝ)⁻¹ * (m : ℝ)) ≤
      3 * Real.exp (a - ((r₀ + 1 : ℕ) : ℝ)⁻¹ * (n : ℝ)) := by
  have hpos : (0 : ℝ) < ((r₀ + 1 : ℕ) : ℝ) := by positivity
  have hcast : (n : ℝ) ≤ (m : ℝ) + (r₀ : ℝ) := by exact_mod_cast h
  have hstep : ((r₀ + 1 : ℕ) : ℝ)⁻¹ * (n : ℝ) ≤ ((r₀ + 1 : ℕ) : ℝ)⁻¹ * (m : ℝ) + 1 := by
    have h1 : ((r₀ + 1 : ℕ) : ℝ)⁻¹ * (n : ℝ) ≤ ((r₀ + 1 : ℕ) : ℝ)⁻¹ * ((m : ℝ) + ((r₀ + 1 : ℕ) : ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hpos.le)
      push_cast
      linarith
    rwa [mul_add, inv_mul_cancel₀ hpos.ne'] at h1
  calc Real.exp (a - ((r₀ + 1 : ℕ) : ℝ)⁻¹ * (m : ℝ))
      ≤ Real.exp (1 + (a - ((r₀ + 1 : ℕ) : ℝ)⁻¹ * (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp 1 * Real.exp (a - ((r₀ + 1 : ℕ) : ℝ)⁻¹ * (n : ℝ)) := Real.exp_add _ _
    _ ≤ 3 * Real.exp (a - ((r₀ + 1 : ℕ) : ℝ)⁻¹ * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (Real.exp_pos _).le

/-- Commutator of an evolved Pauli at `x` with one interaction term that contains `y`. -/
private lemma pauli_term_comm_le {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    (Λ : Finset (Site d)) {x y : Site d} (hx : x ∈ Λ) (u : Fin (4 ^ q))
    {Z : Finset (Site d)} (hZ : Z ⊆ Λ) (hyZ : y ∈ Z) (s : ℝ) :
    let M := alphaConj (inducedHam I Λ) (Complex.I * (s : ℂ)) (onSitePauli hx u)
    opNorm (M * embedOp hZ (I.term Z) - embedOp hZ (I.term Z) * M) ≤
      6 * opNorm (I.term Z) * Real.exp ((8 * J * ((2 * r₀ + 1) ^ d : ℝ) + 1) * |s| -
        ((r₀ + 1 : ℕ) : ℝ)⁻¹ * (l1Dist x y : ℝ)) := by
  intro M
  by_cases h0 : I.term Z = 0
  · rw [h0, embedOp_zero, Matrix.mul_zero, Matrix.zero_mul, sub_zero]
    have hz : opNorm (0 : Op d q Λ) = 0 := norm_zero
    have hz' : opNorm (0 : Op d q Z) = 0 := norm_zero
    rw [hz, hz', mul_zero, zero_mul]
  · have hne : Z.Nonempty := ⟨y, hyZ⟩
    have hbase := hamiltonian_lr_comm_pure I Λ hx u hZ hne h0 s
    dsimp only at hbase
    have hdist : l1Dist x y ≤ Z.inf' hne (fun z => l1Dist z x) + r₀ := by
      obtain ⟨z₀, hz₀, heq⟩ := Finset.exists_mem_eq_inf' hne (fun z => l1Dist z x)
      rw [heq]
      have h1 := (proof_core_lattice_and_coloring.1 d x z₀ y).2.2.1
      have h2 := (proof_core_lattice_and_coloring.1 d x z₀ z₀).2.1
      have h3 := l1Dist_le_range I h0 hz₀ hyZ
      omega
    have hexp := exp_dist_le_three_mul ((8 * J * ((2 * r₀ + 1) ^ d : ℝ) + 1) * |s|) hdist
    have hT : 0 ≤ opNorm (I.term Z) := norm_nonneg _
    calc _ ≤ _ := hbase
      _ ≤ 2 * opNorm (I.term Z) * (3 * Real.exp ((8 * J * ((2 * r₀ + 1) ^ d : ℝ) + 1) * |s| -
            ((r₀ + 1 : ℕ) : ℝ)⁻¹ * (l1Dist x y : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by ring

/-- Commutator of an evolved Pauli at `x` with all interaction terms that contain `y`. -/
private lemma pauli_incident_comm_le {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    (Λ : Finset (Site d)) {x y : Site d} (hx : x ∈ Λ) (u : Fin (4 ^ q)) (s : ℝ) :
    let M := alphaConj (inducedHam I Λ) (Complex.I * (s : ℂ)) (onSitePauli hx u)
    opNorm (incidentTerms I Λ y * M - M * incidentTerms I Λ y) ≤
      6 * J * Real.exp ((8 * J * ((2 * r₀ + 1) ^ d : ℝ) + 1) * |s| -
        ((r₀ + 1 : ℕ) : ℝ)⁻¹ * (l1Dist x y : ℝ)) := by
  intro M
  set E : ℝ := Real.exp ((8 * J * ((2 * r₀ + 1) ^ d : ℝ) + 1) * |s| -
    ((r₀ + 1 : ℕ) : ℝ)⁻¹ * (l1Dist x y : ℝ)) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  unfold incidentTerms
  refine (opNorm_sum_comm_le _ _ M).trans ?_
  calc _ ≤ ∑ Z ∈ (Λ.powerset.filter (fun Z => y ∈ Z)).attach, 6 * opNorm (I.term Z.1) * E :=
        Finset.sum_le_sum fun Z _ =>
          pauli_term_comm_le I Λ hx u (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1)
            (Finset.mem_filter.mp Z.2).2 s
    _ = 6 * (∑ Z ∈ Λ.powerset.filter (fun Z => y ∈ Z), opNorm (I.term Z)) * E := by
        rw [Finset.sum_attach (Λ.powerset.filter (fun Z => y ∈ Z))
          (fun Z => 6 * opNorm (I.term Z) * E), ← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ 6 * J * E :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (I.strength_bound Λ y) (by norm_num)) hE0

/-- Under the Hamiltonian without the terms at `y`, a Pauli at `y` does not move. -/
private lemma alphaConj_partialInsertion_pauli {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    (Λ : Finset (Site d)) {y : Site d} (hy : y ∈ Λ) (u : Fin (4 ^ q)) (w : ℂ) :
    alphaConj (partialInsertionHam I Λ y 0) w (onSitePauli hy u) = onSitePauli hy u := by
  have hcomm : partialInsertionHam I Λ y 0 * onSitePauli hy u =
      onSitePauli hy u * partialInsertionHam I Λ y 0 := by
    rw [partialInsertionHam_zero_eq_embedOp I Λ hy, onSitePauli_eq_embedOp hy u]
    exact embedOp_comm_of_disjoint _ _
      (Finset.disjoint_singleton_right.mpr (Finset.notMem_erase y Λ)) _ _
  have h := alphaConj_add_of_commute (A := 0) (B := partialInsertionHam I Λ y 0)
    (O := onSitePauli hy u) w (by rw [Matrix.zero_mul, Matrix.mul_zero]) hcomm
  rw [zero_add] at h
  rw [h]
  unfold alphaConj matExp
  rw [smul_zero, smul_zero, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one]

/-- Two on-site Paulis at time zero. -/
private lemma pauli_pauli_static {d q : ℕ} (r₀ : ℕ) {Λ : Finset (Site d)} {x y : Site d}
    (hx : x ∈ Λ) (hy : y ∈ Λ) (u u' : Fin (4 ^ q)) :
    opNorm (onSitePauli hx u * onSitePauli hy u' - onSitePauli hy u' * onSitePauli hx u) ≤
      2 * Real.exp (-(((r₀ + 1 : ℕ) : ℝ)⁻¹ * (l1Dist x y : ℝ))) := by
  by_cases hxy : x = y
  · subst hxy
    rw [(proof_core_lattice_and_coloring.1 d x x x).1, Nat.cast_zero, mul_zero, neg_zero,
      Real.exp_zero, mul_one]
    exact opNorm_comm_le_two (opNorm_onSitePauli_le_one hx u) (opNorm_onSitePauli_le_one hy u')
  · have h0 : onSitePauli hx u * onSitePauli hy u' - onSitePauli hy u' * onSitePauli hx u = 0 := by
      rw [onSitePauli_eq_embedOp hx u, onSitePauli_eq_embedOp hy u', sub_eq_zero]
      exact embedOp_comm_of_disjoint _ _ (Finset.disjoint_singleton.mpr hxy) _ _
    have hz : opNorm (0 : Op d q Λ) = 0 := norm_zero
    rw [h0, hz]
    positivity

/-- Lieb-Robinson bound for two on-site Paulis. -/
theorem pauli_pauli_lr {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    (Λ : Finset (Site d)) {x y : Site d} (hx : x ∈ Λ) (hy : y ∈ Λ)
    (u u' : Fin (4 ^ q)) (t : ℝ) :
    let M := alphaConj (inducedHam I Λ) (Complex.I * (t : ℂ)) (onSitePauli hx u)
    opNorm (M * onSitePauli hy u' - onSitePauli hy u' * M) ≤
      2 * Real.exp ((8 * J * ((2 * r₀ + 1) ^ d : ℝ) + 1 + 6 * J) * |t| -
        ((r₀ + 1 : ℕ) : ℝ)⁻¹ * (l1Dist x y : ℝ)) := by
  intro M
  have hJ := I.hJ
  set v : ℝ := 8 * J * ((2 * r₀ + 1) ^ d : ℝ) + 1 with hv
  have hv0 : 0 ≤ v := by positivity
  set δ : ℝ := ((r₀ + 1 : ℕ) : ℝ)⁻¹ * (l1Dist x y : ℝ) with hδ
  set E : ℝ := Real.exp (v * |t| - δ) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hD := inducedHam_isHermitian I Λ
  have hD' := partialInsertionHam_isHermitian I Λ y 0
  set P := onSitePauli hx u with hP
  set Q := onSitePauli hy u' with hQ
  let M' := alphaConj (partialInsertionHam I Λ y 0) (Complex.I * (t : ℂ)) P
  -- the evolution without the terms at `y`
  have hM' : opNorm (M' * Q - Q * M') ≤ 2 * E := by
    have h1 := alphaConj_comm_eq_alphaConj hD' t P Q
    rw [alphaConj_partialInsertion_pauli I Λ hy u'] at h1
    refine (h1.trans_le (pauli_pauli_static r₀ hx hy u u')).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have : 0 ≤ v * |t| := mul_nonneg hv0 (abs_nonneg t)
    linarith
  -- comparison of the two evolutions
  have hdiff : partialInsertionHam I Λ y 0 - inducedHam I Λ = -incidentTerms I Λ y := by
    unfold partialInsertionHam
    rw [sub_zero, Complex.ofReal_one, one_smul]
    abel
  have hduh : opNorm (M' - M) ≤ |t| * (6 * J * E) := by
    refine opNorm_alphaConj_sub_le_duhamel hD' hD P t (6 * J * E) (by positivity) fun s hs => ?_
    have hst : |s| ≤ |t| := by
      have := Set.abs_sub_left_of_mem_uIcc hs
      simpa using this
    have hbd := pauli_incident_comm_le (y := y) I Λ hx u s
    dsimp only at hbd
    rw [hdiff, Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add, neg_add_eq_sub, opNorm_comm_swap]
    refine hbd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    have := mul_le_mul_of_nonneg_left hst hv0
    linarith
  have hQ1 : opNorm Q ≤ 1 := opNorm_onSitePauli_le_one hy u'
  have hQ0 : 0 ≤ opNorm Q := norm_nonneg _
  have hsplit : M * Q - Q * M = (M' * Q - Q * M') - ((M' - M) * Q - Q * (M' - M)) := by
    rw [Matrix.sub_mul, Matrix.mul_sub]; abel
  have hrest : opNorm ((M' - M) * Q - Q * (M' - M)) ≤ 2 * (|t| * (6 * J * E)) := by
    have h1 : opNorm ((M' - M) * Q - Q * (M' - M)) ≤
        opNorm (M' - M) * opNorm Q + opNorm Q * opNorm (M' - M) :=
      (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    have h0 : 0 ≤ opNorm (M' - M) := norm_nonneg _
    nlinarith
  have hexp : E * (6 * J * |t| + 1) ≤ Real.exp ((v + 6 * J) * |t| - δ) := by
    have h1 : Real.exp ((v + 6 * J) * |t| - δ) = E * Real.exp (6 * J * |t|) := by
      rw [hE, ← Real.exp_add]; congr 1; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hE0.le
  calc opNorm (M * Q - Q * M)
      ≤ opNorm (M' * Q - Q * M') + opNorm ((M' - M) * Q - Q * (M' - M)) := by
        rw [hsplit]; exact norm_sub_le _ _
    _ ≤ 2 * E + 2 * (|t| * (6 * J * E)) := add_le_add hM' hrest
    _ = 2 * (E * (6 * J * |t| + 1)) := by ring
    _ ≤ 2 * Real.exp ((v + 6 * J) * |t| - δ) := mul_le_mul_of_nonneg_left hexp (by norm_num)

/-- Pauli averaging: if all on-site Pauli commutators of `A` at `z ∈ Z` are at most `b z`,
then `‖[embedOp M, A]‖ ≤ 2 ‖M‖ ∑_{z ∈ Z} b z`. -/
private lemma opNorm_comm_embedOp_le_of_pauli {d q : ℕ} {Z Λ : Finset (Site d)} (hZ : Z ⊆ Λ)
    (M : Op d q Z) (A : Op d q Λ) (b : Site d → ℝ)
    (hb : ∀ z (hz : z ∈ Z) (u : Fin (4 ^ q)),
      opNorm (A * onSitePauli (hZ hz) u - onSitePauli (hZ hz) u * A) ≤ b z) :
    opNorm (embedOp hZ M * A - A * embedOp hZ M) ≤ 2 * opNorm M * ∑ z ∈ Z, b z := by
  refine (opNorm_comm_embedOp_le_sum_pauli hZ M A).trans ?_
  have hM : 0 ≤ opNorm M := norm_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Finset.sum_attach Z b]
  refine Finset.sum_le_sum fun z _ => ?_
  have h4 : (0 : ℝ) < (4 : ℝ) ^ q := by positivity
  rw [inv_mul_le_iff₀ h4]
  refine (Finset.sum_le_sum fun u _ => hb z.1 z.2 u).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rfl

theorem hamiltonian_lr_comm_proved {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    (Λ X : Finset (Site d)) (hX : X ⊆ Λ) (O : Op d q X) (y : Site d) (hy : y ∈ Λ)
    (W : Op d q {y}) (t : ℝ) (hW : IsUnitaryMat W) :
    let D := inducedHam I Λ
    let Oe := alphaConj D (Complex.I * (t : ℂ)) (embedOp hX O)
    let Wy := embedOp (Finset.singleton_subset_iff.mpr hy) W
    opNorm (Oe * Wy - Wy * Oe) ≤ 8 * opNorm O * ∑ z ∈ X,
      Real.exp ((8 * max J 0 * ((2 * r₀ + 1) ^ d : ℝ) + 6 * max J 0 + 1) * |t| -
        ((r₀ + 1 : ℕ) : ℝ)⁻¹ * (l1Dist z y : ℝ)) := by
  intro D Oe Wy
  have hD : D.IsHermitian := inducedHam_isHermitian I Λ
  rw [max_eq_left I.hJ]
  set E : Site d → ℝ := fun z =>
    Real.exp ((8 * J * ((2 * r₀ + 1) ^ d : ℝ) + 6 * J + 1) * |t| -
      ((r₀ + 1 : ℕ) : ℝ)⁻¹ * (l1Dist z y : ℝ)) with hE
  let Y : Op d q Λ := alphaConj D (Complex.I * ((-t : ℝ) : ℂ)) Wy
  -- one Pauli of `X` against the evolved one-site unitary
  have hPauli : ∀ z (hz : z ∈ X) (u : Fin (4 ^ q)),
      opNorm (Y * onSitePauli (hX hz) u - onSitePauli (hX hz) u * Y) ≤ 4 * E z := by
    intro z hz u
    have hswap := alphaConj_comm_eq_alphaConj hD t (onSitePauli (hX hz) u) Wy
    rw [opNorm_comm_swap, ← hswap, opNorm_comm_swap]
    have hsite := opNorm_comm_embedOp_le_of_pauli (Finset.singleton_subset_iff.mpr hy) W
      (alphaConj D (Complex.I * (t : ℂ)) (onSitePauli (hX hz) u)) (fun _ => 2 * E z)
      (fun y' hy' u' => by
        obtain rfl : y' = y := Finset.mem_singleton.mp hy'
        refine (pauli_pauli_lr I Λ (hX hz) hy u u' t).trans_eq ?_
        simp only [hE]
        congr 3
        ring)
    refine hsite.trans ?_
    rw [Finset.sum_singleton]
    have hW1 : opNorm W ≤ 1 := opNorm_le_one_of_isUnitaryMat hW
    have hE0 : 0 < E z := Real.exp_pos _
    nlinarith
  calc opNorm (Oe * Wy - Wy * Oe)
      = opNorm (embedOp hX O * Y - Y * embedOp hX O) := alphaConj_comm_eq_alphaConj hD t _ _
    _ ≤ 2 * opNorm O * ∑ z ∈ X, 4 * E z :=
        opNorm_comm_embedOp_le_of_pauli hX O Y (fun z => 4 * E z) hPauli
    _ = 8 * opNorm O * ∑ z ∈ X, E z := by rw [← Finset.mul_sum]; ring

end QuantumThermalization
