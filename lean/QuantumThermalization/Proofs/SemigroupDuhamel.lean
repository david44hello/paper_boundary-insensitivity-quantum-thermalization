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
import QuantumThermalization.Proofs.ExteriorCut
import QuantumThermalization.Proofs.CKGIntegralRep
import QuantumThermalization.Proofs.Lemma12
import QuantumThermalization.Core.QuantumEntropyCore

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CKG Semigroup Algebra, Duhamel Comparison, Volume Bounds, and Local Neighborhood Cut

Provides the shared semigroup engine used by Lemma 7.1, Theorem 7.2, and Theorem 1.1:
1. `scaleIncidentInteraction`: realizes `partialInsertionHam I Λ y s` (`s ∈ [0, 1]`) as an
   honest `Interaction d q r₀ J` so Lemma 1.2 and Lemma 2.1 apply uniformly to partial insertions;
2. `opNorm_apply_le_superOpCBNorm`: extracts `opNorm (Φ O) ≤ superOpCBNorm Φ * opNorm O`;
3. `expSuperOp` semigroup rules (`expSuperOp_zero`, `expSuperOp_add`, `expSuperOp_hasDerivAt`,
   `expSuperOp_fixed`, `opNorm_expSuperOp_sub_le_duhamel`);
4. CKG stationarity, unitality, trace duality (`trace_mul_evolveHeis`, `evolveState_gibbsState`,
   `evolveHeis_one`, `opNorm_evolveHeis_le`, `evolveHeis_embedOp`);
5. Volume-linear Rényi-2 and relative-entropy bounds (`renyi2_le_of_opNorm_le`,
   `relEnt_le_of_opNorm_le`) and Rényi-2-to-trace-norm (`trNorm_sq_le_exp_renyi2_sub_one`);
6. `evolveHeis_region_cut`: uniform Lieb–Robinson / Duhamel neighborhood cut. It compares the semigroup of
   the site generators `ckgLHeisSite (inducedHam I Λ + embedOp hE K)` over `S` with
   `evolveHeis (inducedHam I B)`, where `B = nbhd Λ X R ⊆ S` and the local cut ball of every site of `S` is
   disjoint from `E`. `evolveHeis_full_cut` is the case `S = Λ`, `E = ∅`.
-/

@[expose] public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### 1. Partial Insertion as an Honest `Interaction d q r₀ J` -/

/-- Rescaling all terms incident to `y` by `s ∈ [0, 1]` yields a valid `Interaction d q r₀ J`
whose induced Hamiltonian on any region `Λ` is identically `partialInsertionHam I Λ y s`. -/
noncomputable def scaleIncidentInteraction {d q r₀ : ℕ} {J : ℝ}
    (I : Interaction d q r₀ J) (y : Site d) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Interaction d q r₀ J where
  hq := I.hq
  hJ := I.hJ
  term Z := if y ∈ Z then (s : ℂ) • I.term Z else I.term Z
  term_herm Z := by
    split_ifs
    · change ((s : ℂ) • I.term Z)ᴴ = (s : ℂ) • I.term Z
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (I.term_herm Z).eq]
    · exact I.term_herm Z
  term_empty := by simp [I.term_empty]
  term_range Z hZ := by
    split_ifs
    · rw [I.term_range Z hZ, smul_zero]
    · exact I.term_range Z hZ
  strength_bound Λ x := by
    refine le_trans (Finset.sum_le_sum fun Z _ => ?_) (I.strength_bound Λ x)
    split_ifs
    · rw [opNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_left (opNorm_nonneg _) hs.2
    · exact le_rfl

theorem inducedHam_scaleIncidentInteraction {d q r₀ : ℕ} {J : ℝ}
    (I : Interaction d q r₀ J) (Λ : Finset (Site d)) (y : Site d)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    inducedHam (scaleIncidentInteraction I y s hs) Λ = partialInsertionHam I Λ y s := by
  unfold inducedHam partialInsertionHam incidentTerms scaleIncidentInteraction
  dsimp only
  have hinc :
      ∑ Z ∈ (Λ.powerset.filter (fun Z => y ∈ Z)).attach,
        embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1) =
      ∑ Z ∈ Λ.powerset.attach,
        if y ∈ Z.1 then embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij (fun Z => ⟨Z.1, (Finset.mem_filter.mp Z.2).1⟩) ?_ ?_ ?_ ?_
    · intro Z _
      exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp Z.2).2⟩
    · intro Z₁ _ Z₂ _ h
      exact Subtype.ext (congrArg (fun p : {Z // Z ∈ Λ.powerset} => p.1) h)
    · intro Z hZ
      have hZm := Finset.mem_filter.mp hZ
      exact ⟨⟨Z.1, Finset.mem_filter.mpr ⟨Z.2, hZm.2⟩⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
    · intro Z _; rfl
  rw [hinc, Finset.smul_sum]
  change ∑ Z ∈ Λ.powerset.attach, embedOp (Finset.mem_powerset.mp Z.2)
      (if y ∈ Z.1 then (s : ℂ) • I.term Z.1 else I.term Z.1) =
    (∑ Z ∈ Λ.powerset.attach, embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1)) -
    ∑ Z ∈ Λ.powerset.attach, ((1 - s : ℝ) : ℂ) •
      if y ∈ Z.1 then embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1) else 0
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro Z _
  by_cases hy : y ∈ Z.1
  · simp only [hy, ↓reduceIte, embedOp_smul]
    ext a b; simp [Complex.ofReal_sub]; ring
  · simp [hy]

theorem partialInsertionHam_eq_inducedHam_of_notMem {d q r₀ : ℕ} {J : ℝ}
    (I : Interaction d q r₀ J) {Λ : Finset (Site d)} {y : Site d} (hy : y ∉ Λ) (s : ℝ) :
    partialInsertionHam I Λ y s = inducedHam I Λ := by
  unfold partialInsertionHam incidentTerms
  have hemp : Λ.powerset.filter (fun Z => y ∈ Z) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro Z hZ hyZ
    exact hy (Finset.mem_powerset.mp hZ hyZ)
  have hsum0 : ∑ Z ∈ (Λ.powerset.filter (fun Z => y ∈ Z)).attach,
      embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1) = 0 := by
    apply Finset.sum_eq_zero; intro Z _
    exact False.elim (Finset.notMem_empty Z.1 (by simpa [hemp] using Z.2))
  rw [hsum0, smul_zero, sub_zero]

/-! ### 2. Extracting `opNorm` from `superOpCBNorm` -/

private lemma opNorm_idKronecker_le {n : Type*} [Fintype n] [DecidableEq n]
    (k : ℕ) (B : Matrix (Fin k) (Fin k) ℂ) :
    opNorm (Matrix.of fun (p q : n × Fin k) => if p.1 = q.1 then B p.2 q.2 else 0) ≤ opNorm B := by
  let M : Matrix (n × Fin k) (n × Fin k) ℂ :=
    Matrix.of fun p q => if p.1 = q.1 then B p.2 q.2 else 0
  unfold opNorm
  rw [Matrix.cstar_norm_def, Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  have hsq : ‖(Matrix.toEuclideanCLM (n := n × Fin k) (𝕜 := ℂ) M) v‖ ^ 2 ≤
      (‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ) B‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    let vi : EuclideanSpace ℂ (Fin k) := WithLp.toLp 2 fun a => v.ofLp (i, a)
    have hle := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ) B) vi
    have hsqi : ‖(Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ) B) vi‖ ^ 2 ≤
        (‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ) B‖ * ‖vi‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsqi
    have hcoord : ∀ a : Fin k,
        ((Matrix.toEuclideanCLM (n := n × Fin k) (𝕜 := ℂ) M) v).ofLp (i, a) =
          ((Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ) B) vi).ofLp a := fun a => by
      change ∑ q : n × Fin k, M (i, a) q * v.ofLp q = ∑ b : Fin k, B a b * vi.ofLp b
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · apply Finset.sum_congr rfl; intro b _; simp [M, vi]
      · intro j _ hji; apply Finset.sum_eq_zero; intro b _; simp [M, Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    calc ∑ a : Fin k, ‖((Matrix.toEuclideanCLM (n := n × Fin k) (𝕜 := ℂ) M) v).ofLp (i, a)‖ ^ 2
        = ∑ a : Fin k, ‖((Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ) B) vi).ofLp a‖ ^ 2 := by
          apply Finset.sum_congr rfl; intro a _; rw [hcoord a]
      _ ≤ ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ) B‖ ^ 2 * ∑ a : Fin k, ‖vi.ofLp a‖ ^ 2 := hsqi
      _ = ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ) B‖ ^ 2 * ∑ a : Fin k, ‖v.ofLp (i, a)‖ ^ 2 := rfl
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

private lemma opNorm_block_le {n : Type*} [Fintype n] [DecidableEq n]
    {k : ℕ} (M : Matrix (n × Fin k) (n × Fin k) ℂ) (i j : n) :
    opNorm (Matrix.of fun (a b : Fin k) => M (i, a) (j, b)) ≤ opNorm M := by
  let B : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun a b => M (i, a) (j, b)
  unfold opNorm
  rw [Matrix.cstar_norm_def, Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  let w : EuclideanSpace ℂ (n × Fin k) :=
    WithLp.toLp 2 fun p => if p.1 = j then v.ofLp p.2 else 0
  have hw_norm : ‖w‖ = ‖v‖ := by
    have hsq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
        Finset.sum_eq_single j]
      · apply Finset.sum_congr rfl; intro a _; simp [w]
      · intro r _ hr; apply Finset.sum_eq_zero; intro a _; simp [w, hr]
      · intro h; exact absurd (Finset.mem_univ j) h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hle := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (n := n × Fin k) (𝕜 := ℂ) M) w
  rw [hw_norm] at hle
  have hBv : ‖(Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ) B) v‖ ≤
      ‖(Matrix.toEuclideanCLM (n := n × Fin k) (𝕜 := ℂ) M) w‖ := by
    have hsq : ‖(Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ) B) v‖ ^ 2 ≤
        ‖(Matrix.toEuclideanCLM (n := n × Fin k) (𝕜 := ℂ) M) w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have hcoord : ∀ a : Fin k,
          ((Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ) B) v).ofLp a =
            ((Matrix.toEuclideanCLM (n := n × Fin k) (𝕜 := ℂ) M) w).ofLp (i, a) := fun a => by
        change ∑ b : Fin k, B a b * v.ofLp b = ∑ q : n × Fin k, M (i, a) q * w.ofLp q
        rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
        · apply Finset.sum_congr rfl; intro b _; simp [B, w]
        · intro r _ hr; apply Finset.sum_eq_zero; intro b _; simp [w, hr]
        · intro h; exact absurd (Finset.mem_univ j) h
      calc ∑ a : Fin k, ‖((Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ) B) v).ofLp a‖ ^ 2
          = ∑ a : Fin k, ‖((Matrix.toEuclideanCLM (n := n × Fin k) (𝕜 := ℂ) M) w).ofLp (i, a)‖ ^ 2 := by
            apply Finset.sum_congr rfl; intro a _; rw [hcoord a]
        _ ≤ ∑ r : n, ∑ a : Fin k,
              ‖((Matrix.toEuclideanCLM (n := n × Fin k) (𝕜 := ℂ) M) w).ofLp (r, a)‖ ^ 2 :=
            Finset.single_le_sum
              (f := fun r : n => ∑ a : Fin k,
                ‖((Matrix.toEuclideanCLM (n := n × Fin k) (𝕜 := ℂ) M) w).ofLp (r, a)‖ ^ 2)
              (fun r _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  exact le_trans hBv hle

set_option maxHeartbeats 400000 in
theorem bddAbove_superOpCBNorm_set {n : Type*} [Fintype n] [DecidableEq n]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    BddAbove { r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ r = superOpOpNorm (superOpTensorId k Φ) } := by
  let E : n → n → Matrix n n ℂ := fun i j => Matrix.of fun a b => if a = i ∧ b = j then 1 else 0
  refine ⟨∑ i : n, ∑ j : n, opNorm (Φ (E i j)), ?_⟩
  rintro r ⟨k, _, rfl⟩
  apply superOpOpNorm_le_of_bound _ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => opNorm_nonneg _)
  intro M
  let term : n → n → Matrix (n × Fin k) (n × Fin k) ℂ := fun i j =>
    (Matrix.of fun (p q : n × Fin k) => if p.2 = q.2 then (Φ (E i j)) p.1 q.1 else 0) *
    (Matrix.of fun (p q : n × Fin k) => if p.1 = q.1 then M (i, p.2) (j, q.2) else 0)
  have hdecomp : superOpTensorId k Φ M = ∑ i : n, ∑ j : n, term i j := by
    ext ⟨r₁, a⟩ ⟨r₂, b⟩
    simp only [superOpTensorId, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      Matrix.sum_apply, term, Matrix.mul_apply]
    have hmat : (Matrix.of fun i' j' => M (i', a) (j', b)) =
        ∑ i : n, ∑ j : n, M (i, a) (j, b) • E i j := by
      ext u v
      simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, E, smul_eq_mul]
      rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single v]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · intro h; exact absurd (Finset.mem_univ v) h
      · intro i _ hi; apply Finset.sum_eq_zero; intro j _; simp [Ne.symm hi]
      · intro h; exact absurd (Finset.mem_univ u) h
    rw [hmat, map_sum]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [Fintype.sum_prod_type, Finset.sum_eq_single r₂]
    · rw [Finset.sum_eq_single a]
      · simp [mul_comm]
      · intro c _ hc; simp [Ne.symm hc]
      · intro h; exact absurd (Finset.mem_univ a) h
    · intro u _ hu; apply Finset.sum_eq_zero; intro c _; simp [hu]
    · intro h; exact absurd (Finset.mem_univ r₂) h
  rw [hdecomp, Finset.sum_mul]
  calc opNorm (∑ i : n, ∑ j : n, term i j)
      ≤ ∑ i : n, opNorm (∑ j : n, term i j) := norm_sum_le _ _
    _ ≤ ∑ i : n, (∑ j : n, opNorm (Φ (E i j))) * opNorm M := by
        apply Finset.sum_le_sum; intro i _
        rw [Finset.sum_mul]
        calc opNorm (∑ j : n, term i j)
            ≤ ∑ j : n, opNorm (term i j) := norm_sum_le _ _
          _ ≤ ∑ j : n, opNorm (Φ (E i j)) * opNorm M := by
              apply Finset.sum_le_sum; intro j _
              dsimp only [term]
              calc opNorm (_ * _)
                  ≤ opNorm _ * opNorm _ := opNorm_mul_le _ _
                _ ≤ opNorm (Φ (E i j)) * opNorm M :=
                    mul_le_mul (opNorm_kroneckerId_le k (Φ (E i j)))
                      (le_trans (opNorm_idKronecker_le k (Matrix.of fun a b => M (i, a) (j, b)))
                        (opNorm_block_le M i j))
                      (opNorm_nonneg _) (opNorm_nonneg _)

theorem opNorm_apply_le_superOpCBNorm {n : Type*} [Fintype n] [DecidableEq n]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (O : Matrix n n ℂ) :
    opNorm (Φ O) ≤ superOpCBNorm Φ * opNorm O := by
  have h1 : superOpOpNorm (superOpTensorId 1 Φ) ≤ superOpCBNorm Φ :=
    le_csSup (bddAbove_superOpCBNorm_set Φ) ⟨1, le_rfl, rfl⟩
  let M : Matrix (n × Fin 1) (n × Fin 1) ℂ := Matrix.of fun p q => O p.1 q.1
  have hMO : opNorm M ≤ opNorm O := by
    have hEq : M = Matrix.of fun (p q : n × Fin 1) => if p.2 = q.2 then O p.1 q.1 else 0 := by
      ext ⟨i, a⟩ ⟨j, b⟩
      have hab : a = b := Subsingleton.elim a b
      simp [M, hab]
    rw [hEq]; exact opNorm_kroneckerId_le 1 O
  have hΦM : opNorm (Φ O) ≤ opNorm (superOpTensorId 1 Φ M) := by
    unfold opNorm
    rw [Matrix.cstar_norm_def, Matrix.cstar_norm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    let w : EuclideanSpace ℂ (n × Fin 1) := WithLp.toLp 2 fun p => v.ofLp p.1
    have hw_norm : ‖w‖ = ‖v‖ := by
      have hsq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_eq_single (0 : Fin 1)]
        · intro a _ ha; exact absurd (Subsingleton.elim a 0) ha
        · intro h; exact absurd (Finset.mem_univ 0) h
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hle := ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanCLM (n := n × Fin 1) (𝕜 := ℂ) (superOpTensorId 1 Φ M)) w
    rw [hw_norm] at hle
    have hEqv : ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Φ O)) v‖ =
        ‖(Matrix.toEuclideanCLM (n := n × Fin 1) (𝕜 := ℂ) (superOpTensorId 1 Φ M)) w‖ := by
      have hsq : ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Φ O)) v‖ ^ 2 =
          ‖(Matrix.toEuclideanCLM (n := n × Fin 1) (𝕜 := ℂ) (superOpTensorId 1 Φ M)) w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_eq_single (0 : Fin 1)]
        · congr 1; congr 1
          change ∑ j : n, (Φ O) i j * v.ofLp j =
            ∑ q : n × Fin 1, (superOpTensorId 1 Φ M) (i, 0) q * w.ofLp q
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.sum_eq_single (0 : Fin 1)]
          · have hOeq : (Matrix.of fun i' j' => M (i', 0) (j', 0)) = O := by ext u v; rfl
            simp [superOpTensorId, hOeq, w]
          · intro a _ ha; exact absurd (Subsingleton.elim a 0) ha
          · intro h; exact absurd (Finset.mem_univ 0) h
        · intro a _ ha; exact absurd (Subsingleton.elim a 0) ha
        · intro h; exact absurd (Finset.mem_univ 0) h
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    rw [hEqv]; exact hle
  calc opNorm (Φ O)
      ≤ opNorm (superOpTensorId 1 Φ M) := hΦM
    _ ≤ superOpOpNorm (superOpTensorId 1 Φ) * opNorm M := opNorm_apply_le _ M
    _ ≤ superOpCBNorm Φ * opNorm O :=
        mul_le_mul h1 hMO (opNorm_nonneg _) (le_trans (superOpOpNorm_nonneg _) h1)

/-! ### 3. Semigroup Algebra and MVT Duhamel Comparison -/

section ExpSuperOp

variable {n : Type} [Fintype n] [DecidableEq n]

private lemma clm_exp_add_of_commute {A B : Matrix n n ℂ →L[ℂ] Matrix n n ℂ} (h : Commute A B) :
    NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B := by
  letI : NormedAlgebra ℚ (Matrix n n ℂ →L[ℂ] Matrix n n ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ (Matrix n n ℂ →L[ℂ] Matrix n n ℂ)
  exact NormedSpace.exp_add_of_commute (𝔸 := Matrix n n ℂ →L[ℂ] Matrix n n ℂ) h

lemma hasDerivAt_complex_to_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {f' : E} {t : ℝ} (hf : HasDerivAt f f' (t : ℂ)) :
    HasDerivAt (fun s : ℝ => f (s : ℂ)) f' t := by
  have h1 := hf.hasFDerivAt.restrictScalars ℝ
  have h2 := h1.comp t Complex.ofRealCLM.hasFDerivAt
  have heq : ContinuousLinearMap.toSpanSingleton ℝ f' =
      (ContinuousLinearMap.toSpanSingleton ℂ f').restrictScalars ℝ ∘L Complex.ofRealCLM := by
    ext r; simp
  rw [hasDerivAt_iff_hasFDerivAt, heq]
  exact h2

lemma expSuperOp_zero (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (X : Matrix n n ℂ) :
    expSuperOp Φ 0 X = X := by
  unfold expSuperOp
  have h0 : ((0 : ℝ) : ℂ) • LinearMap.toContinuousLinearMap Φ = 0 := by
    ext Y i j; simp
  rw [h0, NormedSpace.exp_zero]
  rfl

lemma expSuperOp_add (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (s t : ℝ) (X : Matrix n n ℂ) :
    expSuperOp Φ (s + t) X = expSuperOp Φ s (expSuperOp Φ t X) := by
  unfold expSuperOp
  let F : Matrix n n ℂ →L[ℂ] Matrix n n ℂ := LinearMap.toContinuousLinearMap Φ
  have hcomm : Commute ((s : ℂ) • F) ((t : ℂ) • F) := by
    change ((s : ℂ) • F) * ((t : ℂ) • F) = ((t : ℂ) • F) * ((s : ℂ) • F)
    ext Y i j
    change ((s : ℂ) • F ((t : ℂ) • F Y)) i j = ((t : ℂ) • F ((s : ℂ) • F Y)) i j
    simp; ring
  have hadd : ((s + t : ℝ) : ℂ) • F = (s : ℂ) • F + (t : ℂ) • F := by
    ext Y i j
    change (((s + t : ℝ) : ℂ) • F Y) i j = ((s : ℂ) • F Y + (t : ℂ) • F Y) i j
    simp; ring
  have hexp : NormedSpace.exp ((s : ℂ) • F + (t : ℂ) • F) =
      NormedSpace.exp ((s : ℂ) • F) * NormedSpace.exp ((t : ℂ) • F) :=
    clm_exp_add_of_commute hcomm
  change (NormedSpace.exp (((s + t : ℝ) : ℂ) • F)) X =
    (NormedSpace.exp ((s : ℂ) • F)) ((NormedSpace.exp ((t : ℂ) • F)) X)
  rw [hadd, hexp]
  rfl

lemma expSuperOp_comm_gen (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (t : ℝ) (X : Matrix n n ℂ) :
    Φ (expSuperOp Φ t X) = expSuperOp Φ t (Φ X) := by
  unfold expSuperOp
  let F : Matrix n n ℂ →L[ℂ] Matrix n n ℂ := LinearMap.toContinuousLinearMap Φ
  have hcomm : Commute F ((t : ℂ) • F) := by
    change F * ((t : ℂ) • F) = ((t : ℂ) • F) * F
    ext Y i j
    change (F ((t : ℂ) • F Y)) i j = ((t : ℂ) • F (F Y)) i j
    simp
  have h : Commute F (NormedSpace.exp ((t : ℂ) • F)) := hcomm.exp_right
  change (F * NormedSpace.exp ((t : ℂ) • F)) X = (NormedSpace.exp ((t : ℂ) • F) * F) X
  rw [h]

lemma expSuperOp_hasDerivAt_complex (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (z : ℂ) (X : Matrix n n ℂ) :
    HasDerivAt (fun w : ℂ => (NormedSpace.exp (w • LinearMap.toContinuousLinearMap Φ)) X)
      (Φ ((NormedSpace.exp (z • LinearMap.toContinuousLinearMap Φ)) X)) z := by
  let F : Matrix n n ℂ →L[ℂ] Matrix n n ℂ := LinearMap.toContinuousLinearMap Φ
  have hC : HasDerivAt (fun w : ℂ => NormedSpace.exp (w • F))
      (NormedSpace.exp (z • F) * F) z :=
    hasDerivAt_exp_smul_const F z
  have hX := hC.clm_apply (hasDerivAt_const z X)
  have hzero : (NormedSpace.exp (z • F)) 0 = 0 := map_zero _
  rw [hzero, add_zero] at hX
  have hcomm : Commute F (z • F) := by
    change F * (z • F) = (z • F) * F
    ext Y i j
    change (F (z • F Y)) i j = (z • F (F Y)) i j
    simp
  have hswap : (NormedSpace.exp (z • F) * F) X = Φ ((NormedSpace.exp (z • F)) X) := by
    have h := hcomm.exp_right
    change (NormedSpace.exp (z • F) * F) X = (F * NormedSpace.exp (z • F)) X
    exact congrFun (congrArg DFunLike.coe h.symm) X
  rwa [hswap] at hX

lemma expSuperOp_hasDerivAt_sub_complex (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (t z : ℂ) (X : Matrix n n ℂ) :
    HasDerivAt (fun w : ℂ => (NormedSpace.exp ((t - w) • LinearMap.toContinuousLinearMap Φ)) X)
      (-(Φ ((NormedSpace.exp ((t - z) • LinearMap.toContinuousLinearMap Φ)) X))) z := by
  let F : Matrix n n ℂ →L[ℂ] Matrix n n ℂ := LinearMap.toContinuousLinearMap Φ
  have hsplit : ∀ w : ℂ, NormedSpace.exp ((t - w) • F) =
      NormedSpace.exp (t • F) * NormedSpace.exp (w • (-F)) := fun w => by
    have hcomm : Commute (t • F) (w • (-F)) := by
      change (t • F) * (w • (-F)) = (w • (-F)) * (t • F)
      ext Y i j
      change (t • F (w • (-F Y))) i j = (w • (-F (t • F Y))) i j
      simp; ring
    have hadd : (t - w) • F = t • F + w • (-F) := by
      ext Y i j; change ((t - w) • F Y) i j = (t • F Y + w • (-F Y)) i j; simp; ring
    rw [hadd]
    exact clm_exp_add_of_commute hcomm
  have hneg : HasDerivAt (fun w : ℂ => (NormedSpace.exp (w • (-F))) X)
      ((-Φ) ((NormedSpace.exp (z • (-F))) X)) z := by
    have h := expSuperOp_hasDerivAt_complex (-Φ) z X
    have hF : LinearMap.toContinuousLinearMap (-Φ) = -F := rfl
    rwa [hF] at h
  have hleft := (NormedSpace.exp (t • F)).hasFDerivAt.comp_hasDerivAt z hneg
  have heq : (fun w : ℂ => (NormedSpace.exp ((t - w) • F)) X) =
      (fun w : ℂ => (NormedSpace.exp (t • F)) ((NormedSpace.exp (w • (-F))) X)) := by
    funext w; rw [hsplit w]; rfl
  have hderiv_eq : (NormedSpace.exp (t • F)) ((-Φ) ((NormedSpace.exp (z • (-F))) X)) =
      -(Φ ((NormedSpace.exp ((t - z) • F)) X)) := by
    rw [LinearMap.neg_apply, map_neg]
    congr 1
    have hcomm : Commute F (t • F) := by
      change F * (t • F) = (t • F) * F
      ext Y i j; change (F (t • F Y)) i j = (t • F (F Y)) i j; simp
    have hcomm_e := hcomm.exp_right
    have h1 : (NormedSpace.exp (t • F)) (Φ ((NormedSpace.exp (z • (-F))) X)) =
        Φ ((NormedSpace.exp (t • F)) ((NormedSpace.exp (z • (-F))) X)) := by
      change (NormedSpace.exp (t • F) * F) _ = (F * NormedSpace.exp (t • F)) _
      exact congrFun (congrArg DFunLike.coe hcomm_e.symm) _
    rw [h1, hsplit z]; rfl
  rw [heq, ← hderiv_eq]
  exact hleft

lemma expSuperOp_hasDerivAt (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (t : ℝ) (X : Matrix n n ℂ) :
    HasDerivAt (fun s : ℝ => expSuperOp Φ s X) (Φ (expSuperOp Φ t X)) t :=
  hasDerivAt_complex_to_real (expSuperOp_hasDerivAt_complex Φ (t : ℂ) X)

lemma expSuperOp_fixed (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (X : Matrix n n ℂ)
    (hX : Φ X = 0) (t : ℝ) : expSuperOp Φ t X = X := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r : ℝ => expSuperOp Φ r X) 0 s := fun s => by
    have h := expSuperOp_hasDerivAt Φ s X
    rw [expSuperOp_comm_gen, hX, map_zero] at h
    exact h
  have hconst := is_const_of_deriv_eq_zero
    (fun s => (hderiv s).differentiableAt)
    (fun s => (hderiv s).deriv) t 0
  rwa [expSuperOp_zero] at hconst

/-- MVT Duhamel comparison for two linear semigroup generators `L₁, L₂`. -/
theorem opNorm_expSuperOp_sub_le_duhamel
    (L₁ L₂ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (X : Matrix n n ℂ) {t M : ℝ}
    (ht : 0 ≤ t) (hM : 0 ≤ M)
    (hL₁_contr : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ Z : Matrix n n ℂ, opNorm (expSuperOp L₁ s Z) ≤ opNorm Z)
    (hdiff : ∀ s ∈ Set.Icc (0 : ℝ) t, opNorm ((L₁ - L₂) (expSuperOp L₂ s X)) ≤ M) :
    opNorm (expSuperOp L₁ t X - expSuperOp L₂ t X) ≤ M * t := by
  let F₁ : Matrix n n ℂ →L[ℂ] Matrix n n ℂ := LinearMap.toContinuousLinearMap L₁
  let F₂ : Matrix n n ℂ →L[ℂ] Matrix n n ℂ := LinearMap.toContinuousLinearMap L₂
  let g : ℝ → Matrix n n ℂ := fun s => expSuperOp L₁ (t - s) (expSuperOp L₂ s X)
  have hsplit : ∀ w : ℂ, NormedSpace.exp (((t : ℂ) - w) • F₁) =
      NormedSpace.exp ((t : ℂ) • F₁) * NormedSpace.exp (w • (-F₁)) := fun w => by
    have hcomm : Commute ((t : ℂ) • F₁) (w • (-F₁)) := by
      change ((t : ℂ) • F₁) * (w • (-F₁)) = (w • (-F₁)) * ((t : ℂ) • F₁)
      ext Y i j
      change ((t : ℂ) • F₁ (w • (-F₁ Y))) i j = (w • (-F₁ ((t : ℂ) • F₁ Y))) i j
      simp; ring
    have hadd : ((t : ℂ) - w) • F₁ = (t : ℂ) • F₁ + w • (-F₁) := by
      ext Y i j; change (((t : ℂ) - w) • F₁ Y) i j = ((t : ℂ) • F₁ Y + w • (-F₁ Y)) i j; simp; ring
    rw [hadd]
    exact clm_exp_add_of_commute hcomm
  have hg_deriv : ∀ s : ℝ,
      HasDerivAt g (expSuperOp L₁ (t - s) ((L₂ - L₁) (expSuperOp L₂ s X))) s := by
    intro s
    have h1C_neg : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • (-F₁)))
        (NormedSpace.exp ((s : ℂ) • (-F₁)) * (-F₁)) (s : ℂ) :=
      hasDerivAt_exp_smul_const (-F₁) (s : ℂ)
    have h1C : HasDerivAt (fun z : ℂ => NormedSpace.exp (((t : ℂ) - z) • F₁))
        (NormedSpace.exp ((t : ℂ) • F₁) * (NormedSpace.exp ((s : ℂ) • (-F₁)) * (-F₁))) (s : ℂ) := by
      have h := h1C_neg.const_mul (NormedSpace.exp ((t : ℂ) • F₁))
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall hsplit)
    have h2C : HasDerivAt (fun z : ℂ => (NormedSpace.exp (z • F₂)) X)
        (L₂ ((NormedSpace.exp ((s : ℂ) • F₂)) X)) (s : ℂ) :=
      expSuperOp_hasDerivAt_complex L₂ (s : ℂ) X
    have hclmC := h1C.clm_apply h2C
    have hR := hasDerivAt_complex_to_real hclmC
    have hEq : (NormedSpace.exp ((t : ℂ) • F₁) * (NormedSpace.exp ((s : ℂ) • (-F₁)) * (-F₁)))
          ((NormedSpace.exp ((s : ℂ) • F₂)) X) +
        (NormedSpace.exp (((t : ℂ) - (s : ℂ)) • F₁)) (L₂ ((NormedSpace.exp ((s : ℂ) • F₂)) X)) =
        expSuperOp L₁ (t - s) ((L₂ - L₁) (expSuperOp L₂ s X)) := by
      have hts : ((t : ℂ) - (s : ℂ)) = ((t - s : ℝ) : ℂ) := by push_cast; rfl
      have h1_eq : (NormedSpace.exp ((t : ℂ) • F₁) * (NormedSpace.exp ((s : ℂ) • (-F₁)) * (-F₁)))
            ((NormedSpace.exp ((s : ℂ) • F₂)) X) =
          -(expSuperOp L₁ (t - s) (L₁ (expSuperOp L₂ s X))) := by
        rw [← mul_assoc, ← hsplit (s : ℂ), hts]
        change (NormedSpace.exp (((t - s : ℝ) : ℂ) • F₁)) (-(F₁ (expSuperOp L₂ s X))) = _
        rw [map_neg]; rfl
      rw [h1_eq, hts]
      change -(expSuperOp L₁ (t - s) (L₁ (expSuperOp L₂ s X))) +
          expSuperOp L₁ (t - s) (L₂ (expSuperOp L₂ s X)) =
        expSuperOp L₁ (t - s) (L₂ (expSuperOp L₂ s X) - L₁ (expSuperOp L₂ s X))
      rw [map_sub, add_comm, ← sub_eq_add_neg]
    rw [hEq] at hR
    exact hR.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by
      have htr : ((t : ℂ) - (r : ℂ)) = ((t - r : ℝ) : ℂ) := by push_cast; rfl
      change expSuperOp L₁ (t - r) (expSuperOp L₂ r X) =
        (NormedSpace.exp (((t : ℂ) - (r : ℂ)) • F₁)) ((NormedSpace.exp ((r : ℂ) • F₂)) X)
      rw [htr]; rfl)
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖expSuperOp L₁ (t - s) ((L₂ - L₁) (expSuperOp L₂ s X))‖ ≤ M := fun s hs => by
    have hts : t - s ∈ Set.Icc (0 : ℝ) t := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    calc opNorm (expSuperOp L₁ (t - s) ((L₂ - L₁) (expSuperOp L₂ s X)))
        ≤ opNorm ((L₂ - L₁) (expSuperOp L₂ s X)) := hL₁_contr (t - s) hts _
      _ = opNorm (-((L₁ - L₂) (expSuperOp L₂ s X))) := by
          congr 1; simp [LinearMap.sub_apply]
      _ = opNorm ((L₁ - L₂) (expSuperOp L₂ s X)) := opNorm_neg _
      _ ≤ M := hdiff s hs
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun s => expSuperOp L₁ (t - s) ((L₂ - L₁) (expSuperOp L₂ s X)))
    (s := Set.Icc (0 : ℝ) t) (C := M)
    (fun s hs => (hg_deriv s).hasDerivWithinAt)
    hbound (convex_Icc 0 t) ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
  have hg0 : g 0 = expSuperOp L₁ t X := by simp [g, expSuperOp_zero]
  have hgt : g t = expSuperOp L₂ t X := by simp [g, expSuperOp_zero]
  rw [hg0, hgt, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht] at hmvt
  simpa [opNorm, norm_sub_rev] using hmvt

end ExpSuperOp

/-! ### 4. CKG Stationarity, Unitality, Trace Duality, and Subsystem Embedding -/

lemma evolveHeis_one {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ) (t : ℝ) :
    evolveHeis D t 1 = 1 :=
  expSuperOp_fixed (ckgLHeis D) 1 (ckgLHeis_one D) t

lemma evolveState_gibbsState {d q : ℕ} {Λ : Finset (Site d)} {D : Op d q Λ} (hD : D.IsHermitian)
    (t : ℝ) : evolveState D t (gibbsState D) = gibbsState D := by
  apply expSuperOp_fixed (ckgLStar D) (gibbsState D)
  unfold ckgLStar
  simp only [LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun x _ => ckgLStarSite_gibbsState_eq_zero D hD x.2

lemma trace_mul_ckgLHeis {d q : ℕ} {Λ : Finset (Site d)} {D : Op d q Λ} (hD : D.IsHermitian)
    (ρ O : Op d q Λ) : (ρ * ckgLHeis D O).trace = (ckgLStar D ρ * O).trace := by
  unfold ckgLHeis ckgLStar
  simp only [LinearMap.sum_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
  apply Finset.sum_congr rfl; intro x _
  unfold ckgLHeisSite ckgLStarSite
  simp only [LinearMap.sum_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
  apply Finset.sum_congr rfl; intro u _
  exact trace_mul_ckgLHeisCoupling_eq hD (onSitePauli x.2 u) ρ O

theorem trace_mul_evolveHeis {d q : ℕ} {Λ : Finset (Site d)} {D : Op d q Λ} (hD : D.IsHermitian)
    (t : ℝ) (ρ O : Op d q Λ) :
    (ρ * evolveHeis D t O).trace = (evolveState D t ρ * O).trace := by
  let Fstar : Op d q Λ →L[ℂ] Op d q Λ := LinearMap.toContinuousLinearMap (ckgLStar D)
  let Fheis : Op d q Λ →L[ℂ] Op d q Λ := LinearMap.toContinuousLinearMap (ckgLHeis D)
  let trCLM : Op d q Λ →L[ℂ] ℂ :=
    ({ toFun := Matrix.trace
       map_add' := Matrix.trace_add
       map_smul' := fun c A => by simp [Matrix.trace_smul] } : Op d q Λ →ₗ[ℂ] ℂ).toContinuousLinearMap
  let f : ℝ → ℂ := fun s => (evolveState D s ρ * evolveHeis D (t - s) O).trace
  have hderiv : ∀ s : ℝ, HasDerivAt f 0 s := by
    intro s
    have h1C : HasDerivAt (fun z : ℂ => (NormedSpace.exp (z • Fstar)) ρ)
        (ckgLStar D ((NormedSpace.exp ((s : ℂ) • Fstar)) ρ)) (s : ℂ) :=
      expSuperOp_hasDerivAt_complex (ckgLStar D) (s : ℂ) ρ
    have h2C : HasDerivAt (fun z : ℂ => (NormedSpace.exp (((t : ℂ) - z) • Fheis)) O)
        (-ckgLHeis D ((NormedSpace.exp (((t : ℂ) - (s : ℂ)) • Fheis)) O)) (s : ℂ) :=
      expSuperOp_hasDerivAt_sub_complex (ckgLHeis D) (t : ℂ) (s : ℂ) O
    have hmulC := h1C.mul h2C
    have htrC := trCLM.hasFDerivAt.comp_hasDerivAt (s : ℂ) hmulC
    have htrR := htrC.comp_ofReal
    have hzero : trCLM (ckgLStar D ((NormedSpace.exp ((s : ℂ) • Fstar)) ρ) *
          (NormedSpace.exp (((t : ℂ) - (s : ℂ)) • Fheis)) O +
        (NormedSpace.exp ((s : ℂ) • Fstar)) ρ *
          (-ckgLHeis D ((NormedSpace.exp (((t : ℂ) - (s : ℂ)) • Fheis)) O))) = 0 := by
      have hts : ((t : ℂ) - (s : ℂ)) = ((t - s : ℝ) : ℂ) := by push_cast; rfl
      rw [hts]
      change (ckgLStar D (evolveState D s ρ) * evolveHeis D (t - s) O +
        evolveState D s ρ * (-ckgLHeis D (evolveHeis D (t - s) O))).trace = 0
      rw [Matrix.mul_neg, Matrix.trace_add, Matrix.trace_neg, ← trace_mul_ckgLHeis hD, add_neg_cancel]
    rw [hzero] at htrR
    exact htrR.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by
      have htr : ((t : ℂ) - (r : ℂ)) = ((t - r : ℝ) : ℂ) := by push_cast; rfl
      change (evolveState D r ρ * evolveHeis D (t - r) O).trace =
        ((NormedSpace.exp ((r : ℂ) • Fstar)) ρ * (NormedSpace.exp (((t : ℂ) - (r : ℂ)) • Fheis)) O).trace
      rw [htr]; rfl)
  have hconst := is_const_of_deriv_eq_zero
    (fun s => (hderiv s).differentiableAt)
    (fun s => (hderiv s).deriv) 0 t
  simpa [f, evolveState, evolveHeis, expSuperOp_zero] using hconst

lemma trace_gibbsState_mul_evolveHeis {d q : ℕ} {Λ : Finset (Site d)} {D : Op d q Λ}
    (hD : D.IsHermitian) (t : ℝ) (O : Op d q Λ) :
    (gibbsState D * evolveHeis D t O).trace = (gibbsState D * O).trace := by
  rw [trace_mul_evolveHeis hD, evolveState_gibbsState hD]

lemma opNorm_evolveHeis_le {d q r₀ : ℕ} {J : ℝ} (CDL : SamplerFacts d q r₀ J)
    {Λ : Finset (Site d)} {D : Op d q Λ} (hD : D.IsHermitian) {t : ℝ} (ht : 0 ≤ t) (O : Op d q Λ) :
    opNorm (evolveHeis D t O) ≤ opNorm O := by
  have hcb : superOpCBNorm (expSuperOp (ckgLHeis D) t) ≤ 1 :=
    CDL.ckg_subset_heis_contractive Λ Λ (Finset.Subset.refl Λ) D hD t ht
  have hle := opNorm_apply_le_superOpCBNorm (expSuperOp (ckgLHeis D) t) O
  exact le_trans hle (by nlinarith [opNorm_nonneg O])

/-- Embedded subsystem CKG evolution coincides with embedding the subsystem's own `evolveHeis`. -/
theorem evolveHeis_embedOp {d q : ℕ} (FA : HyperbolicFourierFacts)
    {B Λ : Finset (Site d)} (hB : B ⊆ Λ) {D_B : Op d q B} (hDB : D_B.IsHermitian)
    (t : ℝ) (O : Op d q B) :
    expSuperOp (∑ x ∈ B.attach, ckgLHeisSite (embedOp hB D_B) (hB x.2)) t (embedOp hB O) =
      embedOp hB (evolveHeis D_B t O) := by
  let L_emb : SuperOp d q Λ := ∑ x ∈ B.attach, ckgLHeisSite (embedOp hB D_B) (hB x.2)
  have hL_act : ∀ A : Op d q B, L_emb (embedOp hB A) = embedOp hB (ckgLHeis D_B A) := by
    intro A
    unfold L_emb ckgLHeis
    simp only [LinearMap.sum_apply]
    let embL : Op d q B →ₗ[ℂ] Op d q Λ :=
      { toFun := embedOp hB, map_add' := embedOp_add hB, map_smul' := embedOp_smul hB }
    change _ = embL (∑ x ∈ B.attach, ckgLHeisSite D_B x.2 A)
    rw [map_sum]
    apply Finset.sum_congr rfl; intro x _
    have hsup := superOpSupportedIn_ckgLHeisSite FA hB hDB x.2
    -- Note `superOpSupportedIn_ckgLHeisSite` gives witness `ckgLHeisSite D_B x.2`
    -- Directly evaluate at `C = 1` using `ckgLHeisSite` decomposition:
    unfold ckgLHeisSite
    simp only [LinearMap.sum_apply]
    change _ = embL (∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
      ckgLHeisCoupling D_B (onSitePauli x.2 u) A)
    rw [map_sum]
    apply Finset.sum_congr rfl; intro u _
    have hu_emb : onSitePauli (hB x.2) u = embedOp hB (onSitePauli x.2 u) := by
      rw [onSitePauli_eq_embedOp (hB x.2) u, onSitePauli_eq_embedOp x.2 u,
        ← embedOp_trans (Finset.singleton_subset_iff.mpr x.2) hB]
    change ckgLHeisCoupling (embedOp hB D_B) (onSitePauli (hB x.2) u) (embedOp hB A) =
      embedOp hB (ckgLHeisCoupling D_B (onSitePauli x.2 u) A)
    rw [hu_emb]
    unfold ckgLHeisCoupling
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
    have hj := ckgJumpHeisMap_embedOp_action hB hDB (onSitePauli x.2 u) A 1
    simp only [embedOp_one, Matrix.mul_one] at hj
    rw [ckgHc_op_embedOp FA hB hDB, ckgR_op_embedOp hB hDB, hj, embedOp_add, embedOp_add]
    congr 1
    · congr 1
      rw [embedOp_smul]
      congr 1
      rw [sub_eq_add_neg, sub_eq_add_neg, embedOp_add, embedOp_mul]
      congr 1
      have hneg : embedOp hB (-(A * ckgHc_op D_B (onSitePauli x.2 u))) =
          -embedOp hB (A * ckgHc_op D_B (onSitePauli x.2 u)) := by
        simpa using embedOp_smul hB (-1 : ℂ) (A * ckgHc_op D_B (onSitePauli x.2 u))
      rw [hneg, embedOp_mul]
    · rw [embedOp_smul, embedOp_add, embedOp_mul, embedOp_mul]
  let g : ℝ → Op d q Λ := fun s => expSuperOp L_emb (t - s) (embedOp hB (evolveHeis D_B s O))
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    let F₁ : Op d q Λ →L[ℂ] Op d q Λ := LinearMap.toContinuousLinearMap L_emb
    let F₂ : Op d q B →L[ℂ] Op d q B := LinearMap.toContinuousLinearMap (ckgLHeis D_B)
    let embCLM : Op d q B →L[ℂ] Op d q Λ :=
      ({ toFun := embedOp hB
         map_add' := embedOp_add hB
         map_smul' := embedOp_smul hB } : Op d q B →ₗ[ℂ] Op d q Λ).toContinuousLinearMap
    have hsplit : ∀ w : ℂ, NormedSpace.exp (((t : ℂ) - w) • F₁) =
        NormedSpace.exp ((t : ℂ) • F₁) * NormedSpace.exp (w • (-F₁)) := fun w => by
      have hcomm : Commute ((t : ℂ) • F₁) (w • (-F₁)) := by
        change ((t : ℂ) • F₁) * (w • (-F₁)) = (w • (-F₁)) * ((t : ℂ) • F₁)
        ext Y i j
        change ((t : ℂ) • F₁ (w • (-F₁ Y))) i j = (w • (-F₁ ((t : ℂ) • F₁ Y))) i j
        simp [map_smul, map_neg]; ring
      have hadd : ((t : ℂ) - w) • F₁ = (t : ℂ) • F₁ + w • (-F₁) := by
        ext Y i j; change (((t : ℂ) - w) • F₁ Y) i j = ((t : ℂ) • F₁ Y + w • (-F₁ Y)) i j; simp; ring
      rw [hadd]
      exact clm_exp_add_of_commute hcomm
    have h1C : HasDerivAt (fun z : ℂ => NormedSpace.exp (((t : ℂ) - z) • F₁))
        (NormedSpace.exp ((t : ℂ) • F₁) * (NormedSpace.exp ((s : ℂ) • (-F₁)) * (-F₁))) (s : ℂ) := by
      have h := (hasDerivAt_exp_smul_const (-F₁) (s : ℂ)).const_mul (NormedSpace.exp ((t : ℂ) • F₁))
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall hsplit)
    have h2C : HasDerivAt (fun z : ℂ => embCLM ((NormedSpace.exp (z • F₂)) O))
        (embCLM (ckgLHeis D_B ((NormedSpace.exp ((s : ℂ) • F₂)) O))) (s : ℂ) :=
      embCLM.hasFDerivAt.comp_hasDerivAt (s : ℂ) (expSuperOp_hasDerivAt_complex (ckgLHeis D_B) (s : ℂ) O)
    have hclmC := h1C.clm_apply h2C
    have hR := hasDerivAt_complex_to_real hclmC
    have hzero : (NormedSpace.exp ((t : ℂ) • F₁) * (NormedSpace.exp ((s : ℂ) • (-F₁)) * (-F₁)))
          (embCLM ((NormedSpace.exp ((s : ℂ) • F₂)) O)) +
        (NormedSpace.exp (((t : ℂ) - (s : ℂ)) • F₁))
          (embCLM (ckgLHeis D_B ((NormedSpace.exp ((s : ℂ) • F₂)) O))) = 0 := by
      have hts : ((t : ℂ) - (s : ℂ)) = ((t - s : ℝ) : ℂ) := by push_cast; rfl
      have h1_eq : (NormedSpace.exp ((t : ℂ) • F₁) * (NormedSpace.exp ((s : ℂ) • (-F₁)) * (-F₁)))
            (embCLM ((NormedSpace.exp ((s : ℂ) • F₂)) O)) =
          -(expSuperOp L_emb (t - s) (L_emb (embedOp hB (evolveHeis D_B s O)))) := by
        rw [← mul_assoc, ← hsplit (s : ℂ), hts]
        change (NormedSpace.exp (((t - s : ℝ) : ℂ) • F₁)) (-(F₁ (embedOp hB (evolveHeis D_B s O)))) = _
        rw [map_neg]; rfl
      rw [h1_eq, hts]
      change -(expSuperOp L_emb (t - s) (L_emb (embedOp hB (evolveHeis D_B s O)))) +
        expSuperOp L_emb (t - s) (embedOp hB (ckgLHeis D_B (evolveHeis D_B s O))) = 0
      rw [hL_act, neg_add_cancel]
    rw [hzero] at hR
    exact hR.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by
      have htr : ((t : ℂ) - (r : ℂ)) = ((t - r : ℝ) : ℂ) := by push_cast; rfl
      change expSuperOp L_emb (t - r) (embedOp hB (evolveHeis D_B r O)) =
        (NormedSpace.exp (((t : ℂ) - (r : ℂ)) • F₁)) (embCLM ((NormedSpace.exp ((r : ℂ) • F₂)) O))
      rw [htr]; rfl)
  have hconst := is_const_of_deriv_eq_zero
    (fun s => (hg_deriv s).differentiableAt)
    (fun s => (hg_deriv s).deriv) 0 t
  simpa [g, evolveHeis, expSuperOp_zero] using hconst

/-- Any `ckgLHeisSite` supported on a region `S` disjoint from `T` annihilates operators supported on `T`. -/
lemma ckgLHeisSite_disjoint_eq_zero {d q : ℕ} (FA : HyperbolicFourierFacts)
    {S T Λ : Finset (Site d)} (hS : S ⊆ Λ) (hT : T ⊆ Λ) (hdisj : Disjoint S T)
    {M_S : Op d q S} (hMS : M_S.IsHermitian) {x : Site d} (hxS : x ∈ S) (O : Op d q T) :
    ckgLHeisSite (embedOp hS M_S) (hS hxS) (embedOp hT O) = 0 := by
  have hT_sub : T ⊆ Λ \ S := Finset.subset_sdiff.mpr ⟨hT, hdisj.symm⟩
  have hO_eq : embedOp hT O =
      embedOp hS (1 : Op d q S) * embedOp Finset.sdiff_subset (embedOp hT_sub O) := by
    rw [embedOp_one, Matrix.one_mul, ← embedOp_trans hT_sub Finset.sdiff_subset]
  rw [hO_eq]
  obtain ⟨Φ₀, hΦ₀⟩ := superOpSupportedIn_ckgLHeisSite FA hS hMS hxS
  -- Actually `superOpSupportedIn_ckgLHeisSite` has witness `ckgLHeisSite M_S hxS`, so prove directly:
  have hact := hΦ₀ 1 (embedOp hT_sub O)
  have hΦ₀_1 : embedOp hS (Φ₀ 1) = 0 := by
    have h1 := hΦ₀ 1 1
    simp only [embedOp_one, Matrix.mul_one] at h1
    rw [← h1]
    exact ckgLHeisSite_one (embedOp hS M_S) (hS hxS)
  rw [hact, hΦ₀_1, Matrix.zero_mul]

/-! ### 5. Volume-Linear Rényi-2 & Relative Entropy Bounds and Trace Norm -/

lemma eigenvalues_abs_le_opNorm {n : Type*} [Fintype n] [DecidableEq n]
    {D : Matrix n n ℂ} (hD : D.IsHermitian) (i : n) :
    |hD.eigenvalues i| ≤ opNorm D := by
  let U : Matrix n n ℂ := hD.eigenvectorUnitary
  have hspec : D = U * Matrix.diagonal (fun k => (hD.eigenvalues k : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hD.spectral_theorem
  have hU_mul : Uᴴ * D * U = Matrix.diagonal (fun k => (hD.eigenvalues k : ℂ)) := by
    have h1 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hD.eigenvectorUnitary
    calc Uᴴ * D * U = (Uᴴ * U) * Matrix.diagonal (fun k => (hD.eigenvalues k : ℂ)) * (Uᴴ * U) := by
          conv_lhs => rw [hspec]
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun k => (hD.eigenvalues k : ℂ)) := by rw [h1, Matrix.one_mul, Matrix.mul_one]
  have hdiag : ‖(Uᴴ * D * U) i i‖ = |hD.eigenvalues i| := by
    rw [hU_mul, Matrix.diagonal_apply_eq, Complex.norm_real, Real.norm_eq_abs]
  have hU1 : opNorm U ≤ 1 := opNorm_eigenvectorUnitary_le hD
  have hUh1 : opNorm Uᴴ ≤ 1 := by rw [opNorm_conjTranspose]; exact hU1
  calc |hD.eigenvalues i| = ‖(Uᴴ * D * U) i i‖ := hdiag.symm
    _ ≤ opNorm (Uᴴ * D * U) := norm_entry_le_opNorm _ i i
    _ ≤ opNorm (Uᴴ * D) * opNorm U := opNorm_mul_le _ _
    _ ≤ (opNorm Uᴴ * opNorm D) * opNorm U :=
        mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _)
    _ ≤ (1 * opNorm D) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hUh1 (opNorm_nonneg D)) hU1
          (opNorm_nonneg U) (by linarith [opNorm_nonneg D])
    _ = opNorm D := by ring

/-- Lower bound on `gibbsState D` in Loewner order: `c • 1 ≤ gibbsState D` where
`c = ((2 : ℝ) ^ (q * Λ.card) * Real.exp (2 * M))⁻¹` whenever `opNorm D ≤ M`. -/
theorem gibbsState_ge_scalar_one {d q : ℕ} {Λ : Finset (Site d)}
    {D : Op d q Λ} (hD : D.IsHermitian) {M : ℝ} (hM : opNorm D ≤ M) :
    let b : ℝ := (2 : ℝ) ^ (q * Λ.card) * Real.exp (2 * M)
    ((b : ℂ) • gibbsState D - (1 : Op d q Λ)).PosSemidef := by
  intro b
  haveI : Nonempty (Config d q Λ) := ⟨fun _ => ⟨0, by positivity⟩⟩
  obtain ⟨Z, hZpos, hZeq, hσ_cfc⟩ := gibbsState_eq_cfc hD
  have hcard : (Fintype.card (Config d q Λ) : ℝ) = (2 : ℝ) ^ (q * Λ.card) := by
    rw [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      ← pow_mul]
    push_cast; rfl
  have hZ_le : Z ≤ (2 : ℝ) ^ (q * Λ.card) * Real.exp M := by
    obtain ⟨htr, _⟩ := gibbsUnnorm_trace_pos hD
    rw [matExp_neg_eq_gibbsUnnorm hD, htr] at hZeq
    have hZ_sum : Z = ∑ i : Config d q Λ, Real.exp (-hD.eigenvalues i) :=
      Complex.ofReal_injective hZeq.symm
    rw [hZ_sum]
    calc ∑ i : Config d q Λ, Real.exp (-hD.eigenvalues i)
        ≤ ∑ _i : Config d q Λ, Real.exp M := Finset.sum_le_sum fun i _ =>
          Real.exp_le_exp.mpr (by linarith [(abs_le.mp (le_trans (eigenvalues_abs_le_opNorm hD i) hM)).1])
      _ = (Fintype.card (Config d q Λ) : ℝ) * Real.exp M := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (2 : ℝ) ^ (q * Λ.card) * Real.exp M := by rw [hcard]
  have hσ_eig : gibbsState D =
      (hD.eigenvectorUnitary : Op d q Λ) *
        Matrix.diagonal (fun i => ((Z⁻¹ * Real.exp (-hD.eigenvalues i) : ℝ) : ℂ)) *
        (hD.eigenvectorUnitary : Op d q Λ)ᴴ := by
    have h := cfc_gibbsState_eq_fromEig hD Z hσ_cfc id continuous_id.continuousOn
    rw [← cfc_id' ℝ (gibbsState D)]; exact h
  have hU' : (hD.eigenvectorUnitary : Op d q Λ) * (hD.eigenvectorUnitary : Op d q Λ)ᴴ = 1 :=
    Unitary.coe_mul_star_self hD.eigenvectorUnitary
  have hdiff : (b : ℂ) • gibbsState D - 1 =
      (hD.eigenvectorUnitary : Op d q Λ) *
        Matrix.diagonal (fun i => ((b * (Z⁻¹ * Real.exp (-hD.eigenvalues i)) - 1 : ℝ) : ℂ)) *
        (hD.eigenvectorUnitary : Op d q Λ)ᴴ := by
    rw [hσ_eig, ← Matrix.smul_mul, ← Matrix.mul_smul]
    conv_lhs => rw [show (1 : Op d q Λ) = (hD.eigenvectorUnitary : Op d q Λ) *
      (1 : Op d q Λ) * (hD.eigenvectorUnitary : Op d q Λ)ᴴ by rw [Matrix.mul_one, hU']]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.diagonal_apply_eq]
    · simp [hij]
  rw [hdiff]
  have hdiag_psd : (Matrix.diagonal fun i : Config d q Λ =>
      ((b * (Z⁻¹ * Real.exp (-hD.eigenvalues i)) - 1 : ℝ) : ℂ)).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    change (0 : ℂ) ≤ ((b * (Z⁻¹ * Real.exp (-hD.eigenvalues i)) - 1 : ℝ) : ℂ)
    rw [Complex.zero_le_real]
    have hev : -M ≤ -hD.eigenvalues i := by
      linarith [(abs_le.mp (le_trans (eigenvalues_abs_le_opNorm hD i) hM)).2]
    have h1 : Real.exp (-M) ≤ Real.exp (-hD.eigenvalues i) := Real.exp_le_exp.mpr hev
    have h2 : (2 : ℝ) ^ (q * Λ.card) * Real.exp M * Z⁻¹ ≥ 1 := by
      rw [ge_iff_le, ← div_eq_mul_inv, one_le_div hZpos]; exact hZ_le
    have h3 : b * (Z⁻¹ * Real.exp (-hD.eigenvalues i)) ≥ 1 := by
      calc b * (Z⁻¹ * Real.exp (-hD.eigenvalues i))
          = ((2 : ℝ) ^ (q * Λ.card) * Real.exp M * Z⁻¹) * (Real.exp M * Real.exp (-hD.eigenvalues i)) := by
            dsimp only [b]; rw [show 2 * M = M + M by ring, Real.exp_add]; ring
        _ ≥ 1 * (Real.exp M * Real.exp (-M)) := by
            apply mul_le_mul h2 (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
              (by positivity) (by linarith)
        _ = 1 := by rw [one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith
  have hconj := hdiag_psd.mul_mul_conjTranspose_same (hD.eigenvectorUnitary : Op d q Λ)
  simpa [Matrix.mul_assoc] using hconj

/-- Volume-linear upper bound on sandwiched Rényi-2 divergence:
`renyi2 ρ (gibbsState D) ≤ q * |Λ| * log 2 + 2 * M` whenever `opNorm D ≤ M` and `IsState ρ`. -/
theorem renyi2_le_of_opNorm_le {d q : ℕ} {Λ : Finset (Site d)}
    {D ρ : Op d q Λ} (hD : D.IsHermitian) {M : ℝ} (hM : opNorm D ≤ M) (hρ : IsState ρ) :
    renyi2 ρ (gibbsState D) ≤ (q : ℝ) * (Λ.card : ℝ) * Real.log 2 + 2 * M := by
  haveI : Nonempty (Config d q Λ) := ⟨fun _ => ⟨0, by positivity⟩⟩
  let b : ℝ := (2 : ℝ) ^ (q * Λ.card) * Real.exp (2 * M)
  have hb_pos : 0 < b := by positivity
  have h1_ge_ρ : ((1 : Op d q Λ) - ρ).PosSemidef := by
    have hspec : ρ = (hρ.1.isHermitian.eigenvectorUnitary : Op d q Λ) *
        Matrix.diagonal (fun i => (hρ.1.isHermitian.eigenvalues i : ℂ)) *
        (hρ.1.isHermitian.eigenvectorUnitary : Op d q Λ)ᴴ := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
        using hρ.1.isHermitian.spectral_theorem
    have hU' : (hρ.1.isHermitian.eigenvectorUnitary : Op d q Λ) *
        (hρ.1.isHermitian.eigenvectorUnitary : Op d q Λ)ᴴ = 1 :=
      Unitary.coe_mul_star_self hρ.1.isHermitian.eigenvectorUnitary
    have hdiff : (1 : Op d q Λ) - ρ =
        (hρ.1.isHermitian.eigenvectorUnitary : Op d q Λ) *
          Matrix.diagonal (fun i => ((1 - hρ.1.isHermitian.eigenvalues i : ℝ) : ℂ)) *
          (hρ.1.isHermitian.eigenvectorUnitary : Op d q Λ)ᴴ := by
      have h1U : (1 : Op d q Λ) = (hρ.1.isHermitian.eigenvectorUnitary : Op d q Λ) * 1 *
          (hρ.1.isHermitian.eigenvectorUnitary : Op d q Λ)ᴴ := by rw [Matrix.mul_one, hU']
      calc (1 : Op d q Λ) - ρ
          = (hρ.1.isHermitian.eigenvectorUnitary : Op d q Λ) * 1 *
              (hρ.1.isHermitian.eigenvectorUnitary : Op d q Λ)ᴴ -
            (hρ.1.isHermitian.eigenvectorUnitary : Op d q Λ) *
              Matrix.diagonal (fun i => (hρ.1.isHermitian.eigenvalues i : ℂ)) *
              (hρ.1.isHermitian.eigenvectorUnitary : Op d q Λ)ᴴ :=
            congrArg₂ (· - ·) h1U hspec
        _ = _ := by
            rw [← Matrix.sub_mul, ← Matrix.mul_sub]
            congr 2; ext i j; by_cases hij : i = j
            · subst hij; simp [Matrix.diagonal_apply_eq]
            · simp [hij]
    rw [hdiff]
    have hdiag : (Matrix.diagonal fun i => ((1 - hρ.1.isHermitian.eigenvalues i : ℝ) : ℂ)).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      change (0 : ℂ) ≤ ((1 - hρ.1.isHermitian.eigenvalues i : ℝ) : ℂ)
      rw [Complex.zero_le_real]
      have htr : ∑ j : Config d q Λ, hρ.1.isHermitian.eigenvalues j = 1 := by
        have h := congrArg Complex.re hρ.1.isHermitian.trace_eq_sum_eigenvalues
        have h1 : Complex.re ρ.trace = 1 := by rw [hρ.2, Complex.one_re]
        rw [h1, Complex.re_sum] at h
        simpa using h.symm
      have hle1 : hρ.1.isHermitian.eigenvalues i ≤ 1 := by
        rw [← htr]
        exact Finset.single_le_sum (fun j _ => hρ.1.eigenvalues_nonneg j) (Finset.mem_univ i)
      linarith
    simpa [Matrix.mul_assoc] using hdiag.mul_mul_conjTranspose_same (hρ.1.isHermitian.eigenvectorUnitary : Op d q Λ)
  have hle : ((b : ℂ) • gibbsState D - ρ).PosSemidef := by
    have heq : (b : ℂ) • gibbsState D - ρ = ((b : ℂ) • gibbsState D - 1) + (1 - ρ) := by abel
    rw [heq]
    exact (gibbsState_ge_scalar_one hD hM).add h1_ge_ρ
  have hσ_pd : (gibbsState D).PosDef := gibbsState_posDef hD
  have hcore := renyi2_exp_le_of_matrix_le hρ.1 hσ_pd hle
  rw [hρ.2, Complex.one_re, mul_one] at hcore
  have hrpow_eq : posDefRpow hσ_pd (-(1 / 4 : ℝ)) =
      cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) (gibbsState D) := by
    unfold posDefRpow
    rw [hσ_pd.isHermitian.cfc_eq]
    congr 1; funext t; ring_nf
  have hhs_eq : (hsNorm (cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) (gibbsState D) * ρ *
      cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) (gibbsState D))) ^ 2 =
      matHsNormSq (posDefRpow hσ_pd (-(1 / 4 : ℝ)) * ρ * posDefRpow hσ_pd (-(1 / 4 : ℝ))) := by
    rw [hrpow_eq, hsNorm_sq]; rfl
  have hpos_hs : 0 < (hsNorm (cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) (gibbsState D) * ρ *
      cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) (gibbsState D))) ^ 2 := by
    rw [hhs_eq]
    have htr1 := trNorm_sq_le_renyi2_exp_sub_one hρ.1 hσ_pd hρ.2 (gibbsState_trace_one hD)
      (by simp : (1 : Op d q Λ)ᴴ * 1 = 1) (by simp : (1 : Op d q Λ) * 1ᴴ = 1)
    nlinarith [sq_nonneg (((1 : Op d q Λ) * (ρ - gibbsState D)).trace.re)]
  unfold renyi2
  calc Real.log ((hsNorm _) ^ 2)
      ≤ Real.log b := Real.log_le_log hpos_hs (by rwa [hhs_eq])
    _ = (q : ℝ) * (Λ.card : ℝ) * Real.log 2 + 2 * M := by
        dsimp only [b]
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
        push_cast; ring

/-- Volume-linear upper bound on relative entropy `relEnt ρ (gibbsState D)` when `opNorm D ≤ M`. -/
theorem relEnt_le_of_opNorm_le {d q : ℕ} {Λ : Finset (Site d)}
    {D ρ : Op d q Λ} (hD : D.IsHermitian) {M : ℝ} (hM : opNorm D ≤ M) (hρ : IsState ρ) :
    relEnt ρ (gibbsState D) ≤ (q : ℝ) * (Λ.card : ℝ) * Real.log 2 + 2 * M := by
  haveI : Nonempty (Config d q Λ) := ⟨fun _ => ⟨0, by positivity⟩⟩
  unfold relEnt
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  -- Part 1: `Re Tr(ρ log ρ) ≤ 0` since every eigenvalue of `ρ` lies in `[0, 1]`.
  have hpart1 : Complex.re (ρ * matLog ρ).trace ≤ 0 := by
    have hρH := hρ.1.isHermitian
    have hspec : ρ = (hρH.eigenvectorUnitary : Op d q Λ) *
        Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ)) *
        (hρH.eigenvectorUnitary : Op d q Λ)ᴴ := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
        using hρH.spectral_theorem
    have hlog : matLog ρ = (hρH.eigenvectorUnitary : Op d q Λ) *
        Matrix.diagonal (fun i => (Real.log (hρH.eigenvalues i) : ℂ)) *
        (hρH.eigenvectorUnitary : Op d q Λ)ᴴ := by
      unfold matLog; rw [hρH.cfc_eq]
      simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
        Matrix.star_eq_conjTranspose, Function.comp_def]
    have hU : (hρH.eigenvectorUnitary : Op d q Λ)ᴴ * (hρH.eigenvectorUnitary : Op d q Λ) = 1 :=
      Unitary.coe_star_mul_self hρH.eigenvectorUnitary
    have htr : (ρ * matLog ρ).trace =
        ∑ i : Config d q Λ, ((hρH.eigenvalues i * Real.log (hρH.eigenvalues i) : ℝ) : ℂ) := by
      have hmul_eq : ρ * matLog ρ =
          (hρH.eigenvectorUnitary : Op d q Λ) * Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ)) *
            (hρH.eigenvectorUnitary : Op d q Λ)ᴴ *
          ((hρH.eigenvectorUnitary : Op d q Λ) * Matrix.diagonal (fun i => (Real.log (hρH.eigenvalues i) : ℂ)) *
            (hρH.eigenvectorUnitary : Op d q Λ)ᴴ) := congrArg₂ (· * ·) hspec hlog
      rw [hmul_eq]
      calc ((hρH.eigenvectorUnitary : Op d q Λ) * _ * (hρH.eigenvectorUnitary : Op d q Λ)ᴴ *
            ((hρH.eigenvectorUnitary : Op d q Λ) * _ * (hρH.eigenvectorUnitary : Op d q Λ)ᴴ)).trace
          = ((hρH.eigenvectorUnitary : Op d q Λ) *
              (Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ)) *
               Matrix.diagonal (fun i => (Real.log (hρH.eigenvalues i) : ℂ))) *
              (hρH.eigenvectorUnitary : Op d q Λ)ᴴ).trace := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (hρH.eigenvectorUnitary : Op d q Λ)ᴴ, hU, Matrix.one_mul]
        _ = (Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ)) *
             Matrix.diagonal (fun i => (Real.log (hρH.eigenvalues i) : ℂ))).trace := by
            rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul]
        _ = _ := by
            simp [Matrix.trace, Matrix.diag]
    rw [htr, Complex.re_sum]
    apply Finset.sum_nonpos; intro i _
    rw [Complex.ofReal_re]
    have hnn : 0 ≤ hρH.eigenvalues i := hρ.1.eigenvalues_nonneg i
    have hle1 : hρH.eigenvalues i ≤ 1 := by
      have htr1 : ∑ j : Config d q Λ, hρH.eigenvalues j = 1 := by
        have h := congrArg Complex.re hρH.trace_eq_sum_eigenvalues
        rw [hρ.2, Complex.one_re, Complex.re_sum] at h
        simpa using h.symm
      rw [← htr1]
      exact Finset.single_le_sum (fun j _ => hρ.1.eigenvalues_nonneg j) (Finset.mem_univ i)
    by_cases h0 : hρH.eigenvalues i = 0
    · simp [h0]
    · exact mul_nonpos_of_nonneg_of_nonpos hnn (Real.log_nonpos hnn hle1)
  -- Part 2: `-Re Tr(ρ log σ) ≤ log b` since `b • σ ≥ 1`, hence `λ_i(σ) ≥ b⁻¹`, hence `-log λ_i(σ) ≤ log b`.
  have hpart2 : -Complex.re (ρ * matLog (gibbsState D)).trace ≤
      (q : ℝ) * (Λ.card : ℝ) * Real.log 2 + 2 * M := by
    let b : ℝ := (2 : ℝ) ^ (q * Λ.card) * Real.exp (2 * M)
    have hb_pos : 0 < b := by positivity
    have hσ_pd : (gibbsState D).PosDef := gibbsState_posDef hD
    have hσH := hσ_pd.isHermitian
    let U : Op d q Λ := hσH.eigenvectorUnitary
    have hlog : matLog (gibbsState D) = U *
        Matrix.diagonal (fun i => (Real.log (hσH.eigenvalues i) : ℂ)) * Uᴴ := by
      unfold matLog; rw [hσH.cfc_eq]
      simp [U, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
        Matrix.star_eq_conjTranspose, Function.comp_def]
    have htr : (ρ * matLog (gibbsState D)).trace =
        ∑ i : Config d q Λ, (Uᴴ * ρ * U) i i * (Real.log (hσH.eigenvalues i) : ℂ) := by
      rw [hlog]
      calc (ρ * (U * Matrix.diagonal (fun i => (Real.log (hσH.eigenvalues i) : ℂ)) * Uᴴ)).trace
          = ((ρ * U * Matrix.diagonal (fun i => (Real.log (hσH.eigenvalues i) : ℂ))) * Uᴴ).trace := by
            simp only [Matrix.mul_assoc]
        _ = (Uᴴ * (ρ * U * Matrix.diagonal (fun i => (Real.log (hσH.eigenvalues i) : ℂ)))).trace :=
            Matrix.trace_mul_comm _ _
        _ = ((Uᴴ * ρ * U) * Matrix.diagonal (fun i => (Real.log (hσH.eigenvalues i) : ℂ))).trace := by
            simp only [Matrix.mul_assoc]
        _ = _ := by simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
    have hρU_psd : (Uᴴ * ρ * U).PosSemidef := hρ.1.conjTranspose_mul_mul_same U
    have hdiag_nn : ∀ i, 0 ≤ Complex.re ((Uᴴ * ρ * U) i i) := fun i => by
      have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρU_psd).2 (Pi.single i 1)
      have heq : star (Pi.single i (1 : ℂ)) ⬝ᵥ (Uᴴ * ρ * U).mulVec (Pi.single i 1) = (Uᴴ * ρ * U) i i := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [heq] at h
      exact (Complex.le_def.mp h).1
    have hdiag_sum : ∑ i : Config d q Λ, Complex.re ((Uᴴ * ρ * U) i i) = 1 := by
      have h1 : (Uᴴ * ρ * U).trace = 1 := by
        rw [Matrix.trace_mul_cycle, show U * Uᴴ = 1 from Unitary.coe_mul_star_self hσH.eigenvectorUnitary,
          Matrix.one_mul, hρ.2]
      have hre := congrArg Complex.re h1
      simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using hre
    have hev_ge : ∀ i, b⁻¹ ≤ hσH.eigenvalues i := fun i => by
      have hpsd := gibbsState_ge_scalar_one hD hM
      let ei : Config d q Λ → ℂ := U.mulVec (Pi.single i 1)
      have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 ei
      have hspec : gibbsState D = U * Matrix.diagonal (fun k => (hσH.eigenvalues k : ℂ)) * Uᴴ := by
        simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
          using hσH.spectral_theorem
      have hUhU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hσH.eigenvectorUnitary
      have heq : star ei ⬝ᵥ ((b : ℂ) • gibbsState D - 1).mulVec ei =
          ((b * hσH.eigenvalues i - 1 : ℝ) : ℂ) := by
        have h1 : star ei ⬝ᵥ (gibbsState D).mulVec ei = (hσH.eigenvalues i : ℂ) := by
          dsimp only [ei]
          have hconj : Uᴴ * gibbsState D * U = Matrix.diagonal (fun k => (hσH.eigenvalues k : ℂ)) := by
            conv_lhs => rw [hspec]
            calc Uᴴ * (U * Matrix.diagonal (fun k => (hσH.eigenvalues k : ℂ)) * Uᴴ) * U
                = (Uᴴ * U) * Matrix.diagonal (fun k => (hσH.eigenvalues k : ℂ)) * (Uᴴ * U) := by
                  simp only [Matrix.mul_assoc]
              _ = Matrix.diagonal (fun k => (hσH.eigenvalues k : ℂ)) := by
                  rw [hUhU, Matrix.one_mul, Matrix.mul_one]
          calc star (U *ᵥ Pi.single i 1) ⬝ᵥ gibbsState D *ᵥ (U *ᵥ Pi.single i 1)
              = (star (Pi.single i 1) ᵥ* Uᴴ) ⬝ᵥ (gibbsState D * U) *ᵥ Pi.single i 1 := by
                rw [Matrix.star_mulVec, Matrix.mulVec_mulVec]
            _ = star (Pi.single i 1) ⬝ᵥ (Uᴴ * (gibbsState D * U)) *ᵥ Pi.single i 1 := by
                rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
            _ = star (Pi.single i 1) ⬝ᵥ (Uᴴ * gibbsState D * U) *ᵥ Pi.single i 1 := by
                rw [Matrix.mul_assoc]
            _ = star (Pi.single i 1) ⬝ᵥ (Matrix.diagonal (fun k => (hσH.eigenvalues k : ℂ))) *ᵥ Pi.single i 1 := by
                rw [hconj]
            _ = (hσH.eigenvalues i : ℂ) := by simp [dotProduct, Matrix.mulVec, Pi.single_apply]
        have h2 : star ei ⬝ᵥ (1 : Op d q Λ).mulVec ei = 1 := by
          dsimp only [ei]
          calc star (U *ᵥ Pi.single i 1) ⬝ᵥ (1 : Op d q Λ) *ᵥ (U *ᵥ Pi.single i 1)
              = (star (Pi.single i 1) ᵥ* Uᴴ) ⬝ᵥ U *ᵥ Pi.single i 1 := by
                rw [Matrix.one_mulVec, Matrix.star_mulVec]
            _ = star (Pi.single i 1) ⬝ᵥ (Uᴴ * U) *ᵥ Pi.single i 1 := by
                rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
            _ = star (Pi.single i 1) ⬝ᵥ Pi.single i 1 := by rw [hUhU, Matrix.one_mulVec]
            _ = 1 := by simp [dotProduct, Pi.single_apply]
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, h1, h2]
        push_cast; rfl
      rw [heq] at hq
      have hre := (Complex.le_def.mp hq).1
      simp only [Complex.zero_re, Complex.ofReal_re] at hre
      rw [inv_le_iff_one_le_mul₀ hb_pos]; linarith
    have hneg_log : -Complex.re (ρ * matLog (gibbsState D)).trace ≤ Real.log b := by
      rw [htr, Complex.re_sum, ← Finset.sum_neg_distrib]
      calc ∑ i : Config d q Λ, -Complex.re ((Uᴴ * ρ * U) i i * (Real.log (hσH.eigenvalues i) : ℂ))
          = ∑ i : Config d q Λ, Complex.re ((Uᴴ * ρ * U) i i) * (-Real.log (hσH.eigenvalues i)) := by
            apply Finset.sum_congr rfl; intro i _
            rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; ring
        _ ≤ ∑ i : Config d q Λ, Complex.re ((Uᴴ * ρ * U) i i) * Real.log b := by
            apply Finset.sum_le_sum; intro i _
            apply mul_le_mul_of_nonneg_left _ (hdiag_nn i)
            have hle_log : Real.log b⁻¹ ≤ Real.log (hσH.eigenvalues i) :=
              Real.log_le_log (inv_pos.mpr hb_pos) (hev_ge i)
            rw [Real.log_inv] at hle_log; linarith
        _ = (∑ i : Config d q Λ, Complex.re ((Uᴴ * ρ * U) i i)) * Real.log b :=
            (Finset.sum_mul _ _ _).symm
        _ = Real.log b := by rw [hdiag_sum, one_mul]
    have hlogb : Real.log b = (q : ℝ) * (Λ.card : ℝ) * Real.log 2 + 2 * M := by
      dsimp only [b]
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
      push_cast; ring
    linarith
  linarith

/-- Trace-norm bound directly from sandwiched Rényi-2 divergence:
`(trNorm (ρ - σ)) ^ 2 ≤ Real.exp (renyi2 ρ σ) - 1`. -/
theorem trNorm_sq_le_exp_renyi2_sub_one {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : IsState ρ) (hσ : σ.PosDef) (hσ1 : σ.trace = 1) :
    (trNorm (ρ - σ)) ^ 2 ≤ Real.exp (renyi2 ρ σ) - 1 := by
  obtain ⟨S, _, hSu, _, hStr⟩ := trNorm_eq_re_trace_mul_unitary (hρ.1.isHermitian.sub hσ.isHermitian)
  rw [hStr]
  have hcore := trNorm_sq_le_renyi2_exp_sub_one hρ.1 hσ hρ.2 hσ1 hSu.1 hSu.2
  have hrpow_eq : posDefRpow hσ (-(1 / 4 : ℝ)) = cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) σ := by
    unfold posDefRpow; rw [hσ.isHermitian.cfc_eq]; congr 1; funext t; ring_nf
  have hhs_eq : (hsNorm (cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) σ * ρ *
      cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) σ)) ^ 2 =
      matHsNormSq (posDefRpow hσ (-(1 / 4 : ℝ)) * ρ * posDefRpow hσ (-(1 / 4 : ℝ))) := by
    rw [hrpow_eq, hsNorm_sq]; rfl
  have hpos : 0 < (hsNorm (cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) σ * ρ *
      cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) σ)) ^ 2 := by
    rw [hhs_eq]; nlinarith [sq_nonneg ((S * (ρ - σ)).trace.re)]
  unfold renyi2
  rw [Real.exp_log hpos, hhs_eq]
  exact hcore

/-- Elementary convexity bound `exp x - 1 ≤ 2 * x` on `[0, 1]`. -/
lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x - 1 ≤ 2 * x := by
  have hconv : Real.exp x ≤ (1 - x) * Real.exp 0 + x * Real.exp 1 := by
    have h1 := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      (show 0 ≤ 1 - x by linarith) hx0 (by ring)
    simpa [smul_eq_mul] using h1
  have he : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  rw [Real.exp_zero, mul_one] at hconv
  nlinarith

/-! ### 6. Uniform Semigroup Neighborhood Cut (`evolveHeis_region_cut`, `evolveHeis_full_cut`) -/

/-- Stationarity of `gibbsState D` under any subset sum `∑_{x ∈ S} L_x[D]` (valid for arbitrary
Hermitian `D`, including `inducedHam I Λ + embedOp hE K`). -/
theorem trace_gibbsState_mul_expSuperOp_subset {d q : ℕ} {S Λ : Finset (Site d)} (hS : S ⊆ Λ)
    {D : Op d q Λ} (hD : D.IsHermitian) (t : ℝ) (O : Op d q Λ) :
    (gibbsState D * expSuperOp (∑ x ∈ S.attach, ckgLHeisSite D (hS x.2)) t O).trace =
      (gibbsState D * O).trace := by
  let LS : SuperOp d q Λ := ∑ x ∈ S.attach, ckgLHeisSite D (hS x.2)
  let LS_star : SuperOp d q Λ := ∑ x ∈ S.attach, ckgLStarSite D (hS x.2)
  have hdual : ∀ ρ A : Op d q Λ, (ρ * LS A).trace = (LS_star ρ * A).trace := fun ρ A => by
    unfold LS LS_star
    simp only [LinearMap.sum_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
    apply Finset.sum_congr rfl; intro x _
    unfold ckgLHeisSite ckgLStarSite
    simp only [LinearMap.sum_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
    apply Finset.sum_congr rfl; intro u _
    exact trace_mul_ckgLHeisCoupling_eq hD (onSitePauli (hS x.2) u) ρ A
  have hstat : LS_star (gibbsState D) = 0 := by
    unfold LS_star
    simp only [LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun x _ => ckgLStarSite_gibbsState_eq_zero D hD (hS x.2)
  let f : ℝ → ℂ := fun s => (gibbsState D * expSuperOp LS s O).trace
  have hderiv : ∀ s : ℝ, HasDerivAt f 0 s := fun s => by
    let F_LS : Op d q Λ →L[ℂ] Op d q Λ := LinearMap.toContinuousLinearMap LS
    let trCLM : Op d q Λ →L[ℂ] ℂ :=
      ({ toFun := fun A => (gibbsState D * A).trace
         map_add' := fun A B => by rw [Matrix.mul_add, Matrix.trace_add]
         map_smul' := fun c A => by
           simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply] } :
        Op d q Λ →ₗ[ℂ] ℂ).toContinuousLinearMap
    have hC := trCLM.hasFDerivAt.comp_hasDerivAt (s : ℂ) (expSuperOp_hasDerivAt_complex LS (s : ℂ) O)
    have hR := hC.comp_ofReal
    have h0 : trCLM (LS ((NormedSpace.exp ((s : ℂ) • F_LS)) O)) = 0 := by
      change (gibbsState D * LS (expSuperOp LS s O)).trace = 0
      rw [hdual, hstat, Matrix.zero_mul, Matrix.trace_zero]
    rw [h0] at hR
    exact hR.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => rfl)
  have hconst := is_const_of_deriv_eq_zero
    (fun s => (hderiv s).differentiableAt)
    (fun s => (hderiv s).deriv) t 0
  simpa [f, expSuperOp_zero] using hconst

set_option maxHeartbeats 800000 in
/-- General uniform neighborhood cut comparing `expSuperOp (∑_{x ∈ S} ckgLHeisSite (D + K) x) t`
against `embedOp _ (evolveHeis (inducedHam I B) t)` where `B = nbhd Λ X R ⊆ S ⊆ Λ` and every
site `z ∈ S` has its local cut ball disjoint from `E`. -/
theorem evolveHeis_region_cut {d q r₀ : ℕ} {J : ℝ}
    (LR : PropagationFacts d q r₀ J) (FA : HyperbolicFourierFacts)
    (CDL : SamplerFacts d q r₀ J) :
    ∃ C_cut v_cut c_cut : ℝ, 0 < C_cut ∧ 0 < v_cut ∧ 0 < c_cut ∧
      ∀ (I : Interaction d q r₀ J) (Λ X S E : Finset (Site d))
        (hX : X ⊆ Λ) (hS : S ⊆ Λ) (hE : E ⊆ Λ) (R : ℕ) (K : Op d q E) (O : Op d q X) (t : ℝ),
        K.IsHermitian → 0 ≤ t →
        let B := nbhd Λ X R
        B ⊆ S →
        (∀ z ∈ S, Disjoint (ball Λ z (if setDist {z} X ≤ R / 2 then R / 2 else setDist {z} X / 2 - 1)) E) →
        let D := inducedHam I Λ + embedOp hE K
        let D_B := inducedHam I B
        let LS : SuperOp d q Λ := ∑ x ∈ S.attach, ckgLHeisSite D (hS x.2)
        let hXB : X ⊆ B := fun z hz => Finset.mem_filter.mpr
          ⟨hX hz, ⟨z, hz, by simp [l1Dist]⟩⟩
        opNorm (expSuperOp LS t (embedOp hX O) -
          embedOp (Finset.filter_subset _ _) (evolveHeis D_B t (embedOp hXB O))) ≤
          C_cut * (X.card : ℝ) * opNorm O * (1 + t) *
            Real.exp (v_cut * t - c_cut * (R : ℝ)) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, _, hL_cut, hLR⟩ := lem_1_2_local_estimates_proved LR FA CDL
  obtain ⟨S_lat, hS_lat, hlat_sum⟩ := proof_core_lattice_and_coloring.2.2.2.2.2 d
  have hpoly_bd : ∃ K_poly : ℝ, 0 < K_poly ∧
      ∀ u : ℝ, 0 ≤ u → (1 + u) ^ (d + 2) * Real.exp (-(c₁ / 8) * u) ≤ K_poly := by
    let α : ℝ := c₁ / (8 * ((d + 2 : ℕ) : ℝ))
    have hα : 0 < α := by positivity
    refine ⟨(1 + α⁻¹) ^ (d + 2), by positivity, fun u hu => ?_⟩
    have h1 : α * u ≤ Real.exp (α * u) := le_trans (by linarith) (Real.add_one_le_exp (α * u))
    have h2 : 1 + u ≤ (1 + α⁻¹) * Real.exp (α * u) := by
      have he1 : 1 ≤ Real.exp (α * u) := Real.one_le_exp (by positivity)
      have h3 : u ≤ α⁻¹ * Real.exp (α * u) := by
        rw [inv_mul_eq_div, le_div_iff₀ hα]; linarith
      nlinarith
    have hpow : (1 + u) ^ (d + 2) ≤ (1 + α⁻¹) ^ (d + 2) * (Real.exp (α * u)) ^ (d + 2) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h2 _
    have hexp : (Real.exp (α * u)) ^ (d + 2) * Real.exp (-(c₁ / 8) * u) = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      have harg : ((d + 2 : ℕ) : ℝ) * (α * u) + -(c₁ / 8) * u = 0 := by
        dsimp only [α]; field_simp; ring
      rw [harg, Real.exp_zero]
    calc (1 + u) ^ (d + 2) * Real.exp (-(c₁ / 8) * u)
        ≤ (1 + α⁻¹) ^ (d + 2) * (Real.exp (α * u)) ^ (d + 2) * Real.exp (-(c₁ / 8) * u) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ = (1 + α⁻¹) ^ (d + 2) * ((Real.exp (α * u)) ^ (d + 2) * Real.exp (-(c₁ / 8) * u)) := by ring
      _ = (1 + α⁻¹) ^ (d + 2) := by rw [hexp, mul_one]
  obtain ⟨K_poly, hK_poly, hpoly⟩ := hpoly_bd
  let c_cut : ℝ := c₁ / 16
  let v_cut : ℝ := C₁
  let C_inner : ℝ := 2 * C₁ * S_lat * K_poly * Real.exp (2 * c₁)
  let C_outer : ℝ := (2 * C₁ * Real.exp (2 * c₁) + 2 * C₁ ^ 2 * K_poly * Real.exp (2 * c₁)) *
    S_lat * K_poly
  let C_cut : ℝ := max (2 * Real.exp (4 * c_cut)) (C_inner + C_outer)
  refine ⟨C_cut, v_cut, c_cut, lt_of_lt_of_le (by positivity) (le_max_left _ _), hC₁, by positivity, ?_⟩
  intro I Λ X S E hX hS hE R K O t hK ht B hBS hDisjS D D_B LS hXB
  have hD_herm : D.IsHermitian := (inducedHam_isHermitian I Λ).add (embedOp_isHermitian hE hK)
  have hDB_herm : D_B.IsHermitian := inducedHam_isHermitian I B
  have hB_sub : B ⊆ Λ := Finset.filter_subset _ _
  have hLS_one : LS 1 = 0 := by
    unfold LS; simp only [LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun x _ => ckgLHeisSite_one D (hS x.2)
  have hLS_contr : ∀ s : ℝ, 0 ≤ s → ∀ Z : Op d q Λ, opNorm (expSuperOp LS s Z) ≤ opNorm Z := by
    intro s hs Z
    have hcb := CDL.ckg_subset_heis_contractive Λ S hS D hD_herm s hs
    exact le_trans (opNorm_apply_le_superOpCBNorm _ Z) (by nlinarith [opNorm_nonneg Z])
  have hv_pos : 0 < v_cut := hC₁
  have hc_pos : 0 < c_cut := by positivity
  have hCin_pos : 0 < C_inner := by positivity
  have hCout_pos : 0 < C_outer := by positivity
  have hC_nn : 0 ≤ C_cut := le_trans (by positivity) (le_max_left _ _)
  by_cases hXne : X.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hXne
    subst hXne
    have hO_sc : ∃ c : ℂ, embedOp hX O = c • (1 : Op d q Λ) ∧
        embedOp hXB O = c • (1 : Op d q B) := by
      let e0 : Config d q ∅ := fun z => absurd z.2 (Finset.notMem_empty _)
      refine ⟨O e0 e0, ?_, ?_⟩
      · ext a b; simp only [embedOp, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases hab : a = b
        · subst hab
          rw [ite_eq_left_iff.mpr fun h => absurd (fun _ _ => rfl) h,
            ite_eq_left_iff.mpr fun h => absurd rfl h, mul_one]
          congr 1 <;> funext z <;> exact absurd z.2 (Finset.notMem_empty _)
        · rw [ite_eq_right_iff.mpr fun h => absurd h hab, mul_zero]
          have hnot : ¬ ∀ i : Λ, i.1 ∉ (∅ : Finset (Site d)) → a i = b i := fun h =>
            hab (funext fun i => h i (Finset.notMem_empty _))
          rw [ite_eq_right_iff.mpr fun h => absurd h hnot]
      · ext a b; simp only [embedOp, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases hab : a = b
        · subst hab
          rw [ite_eq_left_iff.mpr fun h => absurd (fun _ _ => rfl) h,
            ite_eq_left_iff.mpr fun h => absurd rfl h, mul_one]
          congr 1 <;> funext z <;> exact absurd z.2 (Finset.notMem_empty _)
        · rw [ite_eq_right_iff.mpr fun h => absurd h hab, mul_zero]
          have hnot : ¬ ∀ i : B, i.1 ∉ (∅ : Finset (Site d)) → a i = b i := fun h =>
            hab (funext fun i => h i (Finset.notMem_empty _))
          rw [ite_eq_right_iff.mpr fun h => absurd h hnot]
    obtain ⟨c, hcΛ, hcB⟩ := hO_sc
    change opNorm (expSuperOp LS t (embedOp hX O) -
      embedOp hB_sub (evolveHeis D_B t (embedOp hXB O))) ≤ _
    rw [hcΛ, hcB, map_smul, show evolveHeis D_B t (c • 1) = c • evolveHeis D_B t 1 from map_smul _ c 1,
      expSuperOp_fixed LS 1 hLS_one, evolveHeis_one D_B t,
      embedOp_smul, embedOp_one, sub_self]
    change ‖(0 : Op d q Λ)‖ ≤ _
    rw [norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC_nn (Nat.cast_nonneg _)) (opNorm_nonneg _))
      (by linarith)) (Real.exp_pos _).le
  have hXcard1 : (1 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hXne.card_pos
  by_cases hR4 : R < 4
  · have htri : opNorm (expSuperOp LS t (embedOp hX O) -
        embedOp hB_sub (evolveHeis D_B t (embedOp hXB O))) ≤ 2 * opNorm O := by
      calc opNorm (expSuperOp LS t (embedOp hX O) -
              embedOp hB_sub (evolveHeis D_B t (embedOp hXB O)))
          ≤ opNorm (expSuperOp LS t (embedOp hX O)) +
              opNorm (embedOp hB_sub (evolveHeis D_B t (embedOp hXB O))) := opNorm_sub_le _ _
        _ ≤ opNorm (embedOp hX O) + opNorm (evolveHeis D_B t (embedOp hXB O)) :=
            add_le_add (hLS_contr t ht _) (opNorm_embedOp_le _ _)
        _ ≤ opNorm O + opNorm (embedOp hXB O) :=
            add_le_add (opNorm_embedOp_le _ _) (opNorm_evolveHeis_le CDL hDB_herm ht _)
        _ ≤ opNorm O + opNorm O := add_le_add le_rfl (opNorm_embedOp_le _ _)
        _ = 2 * opNorm O := by ring
    have hexp_ge : Real.exp (-4 * c_cut) ≤ Real.exp (v_cut * t - c_cut * (R : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hRle : (R : ℝ) ≤ 4 := by exact_mod_cast hR4.le
      have hvt : 0 ≤ v_cut * t := mul_nonneg hC₁.le ht
      nlinarith
    have hC_ge : 2 * Real.exp (4 * c_cut) ≤ C_cut := le_max_left _ _
    have h1t : 1 ≤ 1 + t := by linarith
    calc opNorm (expSuperOp LS t (embedOp hX O) -
            embedOp hB_sub (evolveHeis D_B t (embedOp hXB O)))
        ≤ 2 * opNorm O := htri
      _ = 2 * Real.exp (4 * c_cut) * 1 * opNorm O * 1 * Real.exp (-4 * c_cut) := by
          have hexp1 : Real.exp (4 * c_cut) * Real.exp (-4 * c_cut) = 1 := by
            rw [← Real.exp_add]; simp
          calc 2 * opNorm O = 2 * 1 * opNorm O := by ring
            _ = 2 * (Real.exp (4 * c_cut) * Real.exp (-4 * c_cut)) * opNorm O := by rw [hexp1]
            _ = 2 * Real.exp (4 * c_cut) * 1 * opNorm O * 1 * Real.exp (-4 * c_cut) := by ring
      _ ≤ C_cut * (X.card : ℝ) * opNorm O * (1 + t) * Real.exp (v_cut * t - c_cut * (R : ℝ)) := by
          have h1 : 2 * Real.exp (4 * c_cut) * 1 ≤ C_cut * (X.card : ℝ) :=
            mul_le_mul hC_ge hXcard1 zero_le_one hC_nn
          have h2 : 2 * Real.exp (4 * c_cut) * 1 * opNorm O ≤ C_cut * (X.card : ℝ) * opNorm O :=
            mul_le_mul_of_nonneg_right h1 (opNorm_nonneg _)
          have h3 : 2 * Real.exp (4 * c_cut) * 1 * opNorm O * 1 ≤
              C_cut * (X.card : ℝ) * opNorm O * (1 + t) :=
            mul_le_mul h2 h1t zero_le_one (mul_nonneg (mul_nonneg hC_nn (Nat.cast_nonneg _)) (opNorm_nonneg _))
          exact mul_le_mul h3 hexp_ge (Real.exp_pos _).le
            (mul_nonneg (mul_nonneg (mul_nonneg hC_nn (Nat.cast_nonneg _)) (opNorm_nonneg _)) (by linarith))
  push Not at hR4
  let DB_emb : Op d q Λ := embedOp hB_sub D_B
  let L₂ : SuperOp d q Λ := ∑ x ∈ B.attach, ckgLHeisSite DB_emb (hB_sub x.2)
  have hL₂_evol : ∀ s : ℝ, expSuperOp L₂ s (embedOp hX O) =
      embedOp hB_sub (evolveHeis D_B s (embedOp hXB O)) := fun s => by
    have hO_eq : embedOp hX O = embedOp hB_sub (embedOp hXB O) :=
      (embedOp_trans hXB hB_sub O)
    rw [hO_eq]
    exact evolveHeis_embedOp FA hB_sub hDB_herm s (embedOp hXB O)
  change opNorm (expSuperOp LS t (embedOp hX O) -
    embedOp hB_sub (evolveHeis D_B t (embedOp hXB O))) ≤ _
  rw [← hL₂_evol t]
  -- Helper: for any `F : Finset (Site d)` where every `z ∈ F` has `setDist {z} X ≥ R / 2`,
  -- `∑ z ∈ F, ∑ x ∈ X, exp(-(c₁ / 4) * l1Dist x z) ≤ |X| * S_lat * K_poly * exp(-c_cut * R)`.
  have hsum_tail : ∀ (F : Finset (Site d)),
      (∀ z ∈ F, R / 2 < setDist {z} X) →
      ∑ z ∈ F, ∑ x ∈ X, Real.exp (-(c₁ / 4) * (l1Dist x z : ℝ)) ≤
        (X.card : ℝ) * S_lat * K_poly * Real.exp (-c_cut * (R : ℝ)) := by
    intro F hF
    rw [Finset.sum_comm]
    calc ∑ x ∈ X, ∑ z ∈ F, Real.exp (-(c₁ / 4) * (l1Dist x z : ℝ))
        ≤ ∑ x ∈ X, S_lat * K_poly * Real.exp (-c_cut * (R : ℝ)) := by
          apply Finset.sum_le_sum; intro x hx
          have hterm : ∀ z ∈ F, Real.exp (-(c₁ / 4) * (l1Dist x z : ℝ)) ≤
              K_poly * Real.exp (-c_cut * (R : ℝ)) * (1 + (l1Dist z x : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) := by
            intro z hz
            have hdz_gt := hF z hz
            have hle_dist : setDist {z} X ≤ l1Dist z x :=
              (proof_core_lattice_and_coloring.2.1 d {z} X (Finset.singleton_nonempty _) hXne).1 z
                (Finset.mem_singleton_self z) x hx
            have hR_le : (R : ℝ) / 2 ≤ (l1Dist z x : ℝ) := by
              have hnat : R ≤ 2 * l1Dist z x := by omega
              have h' : (R : ℝ) ≤ 2 * (l1Dist z x : ℝ) := by exact_mod_cast hnat
              linarith
            have hsym : l1Dist x z = l1Dist z x := (proof_core_lattice_and_coloring.1 d x z z).2.1
            rw [hsym]
            have hp := hpoly (l1Dist z x : ℝ) (Nat.cast_nonneg _)
            have hpos1 : 0 < (1 + (l1Dist z x : ℝ)) ^ (d + 2) := by positivity
            have hinv : Real.exp (-(c₁ / 8) * (l1Dist z x : ℝ)) ≤
                K_poly * (1 + (l1Dist z x : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) := by
              rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
                le_div_iff₀ hpos1, mul_comm]; exact hp
            have hsplit : Real.exp (-(c₁ / 4) * (l1Dist z x : ℝ)) ≤
                Real.exp (-c_cut * (R : ℝ)) * Real.exp (-(c₁ / 8) * (l1Dist z x : ℝ)) := by
              rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
              dsimp only [c_cut]; nlinarith
            calc Real.exp (-(c₁ / 4) * (l1Dist z x : ℝ))
                ≤ Real.exp (-c_cut * (R : ℝ)) * Real.exp (-(c₁ / 8) * (l1Dist z x : ℝ)) := hsplit
              _ ≤ Real.exp (-c_cut * (R : ℝ)) * (K_poly * (1 + (l1Dist z x : ℝ)) ^ (-((d + 2 : ℕ) : ℝ))) :=
                  mul_le_mul_of_nonneg_left hinv (Real.exp_pos _).le
              _ = K_poly * Real.exp (-c_cut * (R : ℝ)) * (1 + (l1Dist z x : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) := by ring
          calc ∑ z ∈ F, Real.exp (-(c₁ / 4) * (l1Dist x z : ℝ))
              ≤ ∑ z ∈ F, K_poly * Real.exp (-c_cut * (R : ℝ)) *
                  (1 + (l1Dist z x : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) := Finset.sum_le_sum hterm
            _ = K_poly * Real.exp (-c_cut * (R : ℝ)) *
                  ∑ z ∈ F, (1 + (l1Dist z x : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) := (Finset.mul_sum _ _ _).symm
            _ ≤ K_poly * Real.exp (-c_cut * (R : ℝ)) * S_lat :=
                mul_le_mul_of_nonneg_left (hlat_sum F x) (by positivity)
            _ = S_lat * K_poly * Real.exp (-c_cut * (R : ℝ)) := by ring
      _ = (X.card : ℝ) * S_lat * K_poly * Real.exp (-c_cut * (R : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  let M : ℝ := (C_inner + C_outer) * (X.card : ℝ) * opNorm O * Real.exp (v_cut * t - c_cut * (R : ℝ))
  have hM_nn : 0 ≤ M := mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (opNorm_nonneg _)) (Real.exp_pos _).le
  have hduhamel := opNorm_expSuperOp_sub_le_duhamel LS L₂ (embedOp hX O) ht hM_nn
    (fun s hs Z => hLS_contr s hs.1 Z)
    (fun s hs => by
      rw [hL₂_evol s]
      let Z_B : Op d q B := evolveHeis D_B s (embedOp hXB O)
      let Z : Op d q Λ := embedOp hB_sub Z_B
      have hZB_norm : opNorm Z_B ≤ opNorm O :=
        le_trans (opNorm_evolveHeis_le CDL hDB_herm hs.1 _) (opNorm_embedOp_le hXB O)
      have hZ_norm : opNorm Z ≤ opNorm O := le_trans (opNorm_embedOp_le hB_sub Z_B) hZB_norm
      have hLdiff : (LS - L₂) Z =
          ∑ z ∈ S.attach,
            if z.1 ∈ B then (ckgLHeisSite D (hS z.2) - ckgLHeisSite DB_emb (hS z.2)) Z
            else ckgLHeisSite D (hS z.2) Z := by
        change LS Z - L₂ Z = _
        unfold LS L₂
        simp only [LinearMap.sum_apply]
        have hBsum : ∑ x ∈ B.attach, ckgLHeisSite DB_emb (hB_sub x.2) Z =
            ∑ z ∈ S.attach, if z.1 ∈ B then ckgLHeisSite DB_emb (hS z.2) Z else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_nbij (fun x => ⟨x.1, hBS x.2⟩) ?_ ?_ ?_ ?_
          · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, x.2⟩
          · intro x₁ _ x₂ _ h; exact Subtype.ext (congrArg (fun p : {z // z ∈ S} => p.1) h)
          · intro z hz
            have hzm := Finset.mem_filter.mp hz
            exact ⟨⟨z.1, hzm.2⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
          · intro x _; rfl
        rw [hBsum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro z _
        split_ifs <;> simp [LinearMap.sub_apply]
      rw [hLdiff]
      let term : {z // z ∈ S} → Op d q Λ := fun z =>
        if z.1 ∈ B then (ckgLHeisSite D (hS z.2) - ckgLHeisSite DB_emb (hS z.2)) Z
        else ckgLHeisSite D (hS z.2) Z
      have hpart : ∑ z ∈ S.attach, term z =
          (∑ z ∈ S.attach.filter (fun z => setDist {z.1} X ≤ R / 2), term z) +
          (∑ z ∈ S.attach.filter (fun z => ¬ setDist {z.1} X ≤ R / 2), term z) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [hpart]
      -- Helper: `ckgLHeisSite (embedOp hB_sub M_B) (hB_sub hzB) (embedOp hB_sub A) = embedOp hB_sub (ckgLHeisSite M_B hzB A)`
      have hsite_emb : ∀ (M_B : Op d q B), M_B.IsHermitian → ∀ {z : Site d} (hzB : z ∈ B) (A : Op d q B),
          ckgLHeisSite (embedOp hB_sub M_B) (hB_sub hzB) (embedOp hB_sub A) =
            embedOp hB_sub (ckgLHeisSite M_B hzB A) := by
        intro M_B hMB z hzB A
        unfold ckgLHeisSite; simp only [LinearMap.sum_apply]
        let embL : Op d q B →ₗ[ℂ] Op d q Λ :=
          { toFun := embedOp hB_sub, map_add' := embedOp_add hB_sub, map_smul' := embedOp_smul hB_sub }
        change _ = embL (∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
          ckgLHeisCoupling M_B (onSitePauli hzB u) A)
        rw [map_sum]; apply Finset.sum_congr rfl; intro u _
        have hu_emb : onSitePauli (hB_sub hzB) u = embedOp hB_sub (onSitePauli hzB u) := by
          rw [onSitePauli_eq_embedOp (hB_sub hzB) u, onSitePauli_eq_embedOp hzB u,
            ← embedOp_trans (Finset.singleton_subset_iff.mpr hzB) hB_sub]
        change ckgLHeisCoupling (embedOp hB_sub M_B) (onSitePauli (hB_sub hzB) u) (embedOp hB_sub A) =
          embedOp hB_sub (ckgLHeisCoupling M_B (onSitePauli hzB u) A)
        rw [hu_emb]
        unfold ckgLHeisCoupling; simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
        have hj := ckgJumpHeisMap_embedOp_action hB_sub hMB (onSitePauli hzB u) A 1
        simp only [embedOp_one, Matrix.mul_one] at hj
        rw [ckgHc_op_embedOp FA hB_sub hMB, ckgR_op_embedOp hB_sub hMB, hj, embedOp_add, embedOp_add]
        congr 1
        · congr 1; rw [embedOp_smul]; congr 1
          rw [sub_eq_add_neg, sub_eq_add_neg, embedOp_add, embedOp_mul]
          congr 1
          have hneg : embedOp hB_sub (-(A * ckgHc_op M_B (onSitePauli hzB u))) =
              -embedOp hB_sub (A * ckgHc_op M_B (onSitePauli hzB u)) := by
            simpa using embedOp_smul hB_sub (-1 : ℂ) (A * ckgHc_op M_B (onSitePauli hzB u))
          rw [hneg, embedOp_mul]
        · rw [embedOp_smul, embedOp_add, embedOp_mul, embedOp_mul]
      -- Part A: inner zone `setDist {z} X ≤ R / 2`
      have hPartA : opNorm (∑ z ∈ S.attach.filter (fun z => setDist {z.1} X ≤ R / 2), term z) ≤
          C_inner * (X.card : ℝ) * opNorm O * Real.exp (v_cut * t - c_cut * (R : ℝ)) := by
        have htermA : ∀ z ∈ S.attach.filter (fun z => setDist {z.1} X ≤ R / 2),
            opNorm (term z) ≤ 2 * C₁ * opNorm O * Real.exp (-c₁ * ((R / 2 : ℕ) : ℝ)) := by
          intro z hz
          have hdz : setDist {z.1} X ≤ R / 2 := (Finset.mem_filter.mp hz).2
          obtain ⟨z', hz', x₀, hx₀, hzx₀⟩ :=
            proof_core_lattice_and_coloring.2.1 d {z.1} X (Finset.singleton_nonempty _) hXne |>.2
          rw [Finset.mem_singleton.mp hz'] at hzx₀
          have hzB : z.1 ∈ B := Finset.mem_filter.mpr
            ⟨hS z.2, ⟨x₀, hx₀, by
              have hsym := (proof_core_lattice_and_coloring.1 d x₀ z.1 z.1).2.1; omega⟩⟩
          have hball_sub : ball Λ z.1 (R / 2) ⊆ B := by
            intro w hw
            have hwm := Finset.mem_filter.mp hw
            refine Finset.mem_filter.mpr ⟨hwm.1, ⟨x₀, hx₀, ?_⟩⟩
            have htri := (proof_core_lattice_and_coloring.1 d x₀ z.1 w).2.2.1
            have hsym := (proof_core_lattice_and_coloring.1 d x₀ z.1 w).2.1
            omega
          have hball_eq : ball B z.1 (R / 2) = ball Λ z.1 (R / 2) := by
            ext w; simp only [ball, Finset.mem_filter]
            exact ⟨fun ⟨hwB, hd⟩ => ⟨hB_sub hwB, hd⟩, fun ⟨hwΛ, hd⟩ => ⟨hball_sub (Finset.mem_filter.mpr ⟨hwΛ, hd⟩), hd⟩⟩
          have hdisj_ball : Disjoint (ball Λ z.1 (R / 2)) E := by
            have h := hDisjS z.1 z.2; simpa [hdz] using h
          have hcut1 := (hL_cut I Λ E hE z.1 (hS z.2) (R / 2) K hK hdisj_ball).2
          have hcut2_B := (hL_cut I B ∅ (Finset.empty_subset B) z.1 hzB (R / 2) 0
            Matrix.isHermitian_zero (Finset.disjoint_empty_right _)).2
          have hDB_add0 : inducedHam I B + embedOp (Finset.empty_subset B) (0 : Op d q ∅) = D_B := by
            rw [embedOp_zero, add_zero]
          rw [hDB_add0] at hcut2_B
          let Dloc_Λ : Op d q Λ := embedOp (Finset.filter_subset _ _) (inducedHam I (ball Λ z.1 (R / 2)))
          let Dloc_B : Op d q B := embedOp (Finset.filter_subset _ _) (inducedHam I (ball B z.1 (R / 2)))
          have hDloc_eq : Dloc_Λ = embedOp hB_sub Dloc_B := by
            have hgen : ∀ {S₁ S₂ : Finset (Site d)} (h₁ : S₁ ⊆ Λ) (h₂ : S₂ ⊆ B), S₂ = S₁ →
                embedOp h₁ (inducedHam I S₁) = embedOp hB_sub (embedOp h₂ (inducedHam I S₂)) := by
              rintro S₁ S₂ h₁ h₂ rfl
              exact embedOp_trans h₂ hB_sub (inducedHam I S₂)
            exact hgen (Finset.filter_subset _ _) (Finset.filter_subset _ _) hball_eq
          have hloc_match : ckgLHeisSite Dloc_Λ (hS z.2) Z =
              embedOp hB_sub (ckgLHeisSite Dloc_B hzB Z_B) := by
            rw [hDloc_eq]
            exact hsite_emb Dloc_B (embedOp_isHermitian _ (inducedHam_isHermitian I _)) hzB Z_B
          have hDB_match : ckgLHeisSite DB_emb (hS z.2) Z =
              embedOp hB_sub (ckgLHeisSite D_B hzB Z_B) :=
            hsite_emb D_B hDB_herm hzB Z_B
          dsimp only [term]
          rw [if_pos hzB, LinearMap.sub_apply]
          have htri : ckgLHeisSite D (hS z.2) Z - ckgLHeisSite DB_emb (hS z.2) Z =
              (ckgLHeisSite D (hS z.2) - ckgLHeisSite Dloc_Λ (hS z.2)) Z -
              embedOp hB_sub ((ckgLHeisSite D_B hzB - ckgLHeisSite Dloc_B hzB) Z_B) := by
            rw [LinearMap.sub_apply, LinearMap.sub_apply, sub_eq_add_neg (ckgLHeisSite D_B hzB Z_B),
              embedOp_add]
            have hneg : embedOp hB_sub (-(ckgLHeisSite Dloc_B hzB Z_B)) =
                -embedOp hB_sub (ckgLHeisSite Dloc_B hzB Z_B) := by
              simpa using embedOp_smul hB_sub (-1 : ℂ) (ckgLHeisSite Dloc_B hzB Z_B)
            rw [hneg, ← sub_eq_add_neg, ← hloc_match, ← hDB_match]; abel
          rw [htri]
          have h1 := le_trans (opNorm_apply_le_superOpCBNorm _ Z)
            (mul_le_mul hcut1 hZ_norm (opNorm_nonneg _) (by positivity))
          have h2 := le_trans (opNorm_embedOp_le hB_sub _)
            (le_trans (opNorm_apply_le_superOpCBNorm _ Z_B)
              (mul_le_mul hcut2_B hZB_norm (opNorm_nonneg _) (by positivity)))
          calc opNorm (_ - _) ≤ opNorm _ + opNorm _ := opNorm_sub_le _ _
            _ ≤ C₁ * Real.exp (-c₁ * ((R / 2 : ℕ) : ℝ)) * opNorm O +
                C₁ * Real.exp (-c₁ * ((R / 2 : ℕ) : ℝ)) * opNorm O := add_le_add h1 h2
            _ = 2 * C₁ * opNorm O * Real.exp (-c₁ * ((R / 2 : ℕ) : ℝ)) := by ring
        have hcardA : (S.attach.filter (fun z => setDist {z.1} X ≤ R / 2)).card ≤
            X.card * (2 * (R / 2) + 1) ^ d := by
          have hsub : (S.attach.filter (fun z => setDist {z.1} X ≤ R / 2)).image Subtype.val ⊆
              nbhd Λ X (R / 2) := by
            intro w hw
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
            have hdz := (Finset.mem_filter.mp hz).2
            obtain ⟨z', hz', x₀, hx₀, hzx₀⟩ :=
              proof_core_lattice_and_coloring.2.1 d {z.1} X (Finset.singleton_nonempty _) hXne |>.2
            rw [Finset.mem_singleton.mp hz'] at hzx₀
            exact Finset.mem_filter.mpr ⟨hS z.2, ⟨x₀, hx₀, by
              have hsym := (proof_core_lattice_and_coloring.1 d x₀ z.1 z.1).2.1; omega⟩⟩
          calc (S.attach.filter (fun z => setDist {z.1} X ≤ R / 2)).card
              = ((S.attach.filter (fun z => setDist {z.1} X ≤ R / 2)).image Subtype.val).card :=
                (Finset.card_image_of_injective _ Subtype.val_injective).symm
            _ ≤ (nbhd Λ X (R / 2)).card := Finset.card_le_card hsub
            _ ≤ X.card * (2 * (R / 2) + 1) ^ d := proof_core_lattice_and_coloring.2.2.2.1 d Λ X (R / 2)
        calc opNorm (∑ z ∈ S.attach.filter (fun z => setDist {z.1} X ≤ R / 2), term z)
            ≤ ∑ z ∈ S.attach.filter (fun z => setDist {z.1} X ≤ R / 2), opNorm (term z) :=
              norm_sum_le _ _
          _ ≤ ∑ _z ∈ S.attach.filter (fun z => setDist {z.1} X ≤ R / 2),
                2 * C₁ * opNorm O * Real.exp (-c₁ * ((R / 2 : ℕ) : ℝ)) :=
              Finset.sum_le_sum htermA
          _ = ((S.attach.filter (fun z => setDist {z.1} X ≤ R / 2)).card : ℝ) *
                (2 * C₁ * opNorm O * Real.exp (-c₁ * ((R / 2 : ℕ) : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (X.card : ℝ) * ((2 * (R / 2) + 1 : ℕ) : ℝ) ^ d *
                (2 * C₁ * opNorm O * Real.exp (-c₁ * ((R / 2 : ℕ) : ℝ))) := by
              apply mul_le_mul_of_nonneg_right _
                (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hC₁.le) (opNorm_nonneg _)) (Real.exp_pos _).le)
              have hcast : ((S.attach.filter (fun z => setDist {z.1} X ≤ R / 2)).card : ℝ) ≤
                  ((X.card * (2 * (R / 2) + 1) ^ d : ℕ) : ℝ) := by exact_mod_cast hcardA
              simpa [Nat.cast_mul, Nat.cast_pow] using hcast
          _ ≤ C_inner * (X.card : ℝ) * opNorm O * Real.exp (v_cut * t - c_cut * (R : ℝ)) := by
              have hR2 : (R : ℝ) / 2 - 1 ≤ ((R / 2 : ℕ) : ℝ) := by
                have : R ≤ 2 * (R / 2) + 1 := by omega
                have h' : (R : ℝ) ≤ 2 * ((R / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
                linarith
              have h2R : ((2 * (R / 2) + 1 : ℕ) : ℝ) ^ d ≤ (1 + (R : ℝ)) ^ (d + 2) := by
                have h1 : ((2 * (R / 2) + 1 : ℕ) : ℝ) ≤ 1 + (R : ℝ) := by
                  have : 2 * (R / 2) + 1 ≤ R + 1 := by omega
                  have h' : ((2 * (R / 2) + 1 : ℕ) : ℝ) ≤ ((R + 1 : ℕ) : ℝ) := by exact_mod_cast this
                  push_cast at h' ⊢; linarith
                calc ((2 * (R / 2) + 1 : ℕ) : ℝ) ^ d
                    ≤ (1 + (R : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) h1 d
                  _ ≤ (1 + (R : ℝ)) ^ (d + 2) := pow_le_pow_right₀ (by linarith) (by omega)
              have hpolyR := hpoly (R : ℝ) (Nat.cast_nonneg R)
              have hS1 : 1 ≤ S_lat := by
                have h0 := hlat_sum {0} 0
                simp [l1Dist] at h0; linarith
              have hexp_le : Real.exp (-c₁ * ((R / 2 : ℕ) : ℝ)) ≤
                  Real.exp (2 * c₁) * Real.exp (-(c₁ / 8) * (R : ℝ)) * Real.exp (v_cut * t - c_cut * (R : ℝ)) := by
                rw [← Real.exp_add, ← Real.exp_add]
                apply Real.exp_le_exp.mpr
                dsimp only [v_cut, c_cut]
                have hvt : 0 ≤ C₁ * t := mul_nonneg hC₁.le ht
                have hR_ge : (4 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR4
                nlinarith
              calc (X.card : ℝ) * ((2 * (R / 2) + 1 : ℕ) : ℝ) ^ d *
                    (2 * C₁ * opNorm O * Real.exp (-c₁ * ((R / 2 : ℕ) : ℝ)))
                  ≤ (X.card : ℝ) * (1 + (R : ℝ)) ^ (d + 2) *
                      (2 * C₁ * opNorm O * (Real.exp (2 * c₁) * Real.exp (-(c₁ / 8) * (R : ℝ)) *
                        Real.exp (v_cut * t - c_cut * (R : ℝ)))) := by
                    apply mul_le_mul (mul_le_mul_of_nonneg_left h2R (Nat.cast_nonneg _))
                      (mul_le_mul_of_nonneg_left hexp_le
                        (mul_nonneg (mul_nonneg (by positivity) hC₁.le) (opNorm_nonneg _)))
                      (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hC₁.le) (opNorm_nonneg _)) (Real.exp_pos _).le)
                      (mul_nonneg (Nat.cast_nonneg _) (by positivity))
                _ = 2 * C₁ * ((1 + (R : ℝ)) ^ (d + 2) * Real.exp (-(c₁ / 8) * (R : ℝ))) *
                      Real.exp (2 * c₁) * (X.card : ℝ) * opNorm O *
                      Real.exp (v_cut * t - c_cut * (R : ℝ)) := by ring
                _ ≤ 2 * C₁ * K_poly * Real.exp (2 * c₁) * (X.card : ℝ) * opNorm O *
                      Real.exp (v_cut * t - c_cut * (R : ℝ)) := by
                    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
                    apply mul_le_mul_of_nonneg_right _ (opNorm_nonneg _)
                    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
                    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
                    exact mul_le_mul_of_nonneg_left hpolyR (by positivity)
                _ ≤ C_inner * (X.card : ℝ) * opNorm O * Real.exp (v_cut * t - c_cut * (R : ℝ)) := by
                    dsimp only [C_inner]
                    have hle : 2 * C₁ * K_poly * Real.exp (2 * c₁) ≤
                        2 * C₁ * S_lat * K_poly * Real.exp (2 * c₁) := by
                      have hpos : 0 ≤ 2 * C₁ * K_poly * Real.exp (2 * c₁) := by positivity
                      calc 2 * C₁ * K_poly * Real.exp (2 * c₁)
                          = (2 * C₁ * K_poly * Real.exp (2 * c₁)) * 1 := (mul_one _).symm
                        _ ≤ (2 * C₁ * K_poly * Real.exp (2 * c₁)) * S_lat :=
                            mul_le_mul_of_nonneg_left hS1 hpos
                        _ = 2 * C₁ * S_lat * K_poly * Real.exp (2 * c₁) := by ring
                    exact mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))
                        (opNorm_nonneg _)) (Real.exp_pos _).le
      -- Part B: outer zone `setDist {z} X > R / 2`: twirl `Z_B` ONLY on `T_z = ball B z (dz / 2 - 1)`!
      have hPartB : opNorm (∑ z ∈ S.attach.filter (fun z => ¬ setDist {z.1} X ≤ R / 2), term z) ≤
          C_outer * (X.card : ℝ) * opNorm O * Real.exp (v_cut * t - c_cut * (R : ℝ)) := by
        have htermB : ∀ z ∈ S.attach.filter (fun z => ¬ setDist {z.1} X ≤ R / 2),
            opNorm (term z) ≤
              (2 * C₁ * Real.exp (2 * c₁) + 2 * C₁ ^ 2 * K_poly * Real.exp (2 * c₁)) *
                opNorm O * Real.exp (v_cut * t) *
                ∑ x ∈ X, Real.exp (-(c₁ / 4) * (l1Dist x z.1 : ℝ)) := by
          intro z hz
          have hdz_not : ¬ setDist {z.1} X ≤ R / 2 := (Finset.mem_filter.mp hz).2
          have hdz_gt : R / 2 < setDist {z.1} X := Nat.lt_of_not_ge hdz_not
          let dz : ℕ := setDist {z.1} X
          let kz : ℕ := dz / 2 - 1
          let Tz : Finset (Site d) := ball B z.1 kz
          let Z_B_tw : Op d q B := seqTwirl Tz.toList Z_B
          let Z_tw : Op d q Λ := embedOp hB_sub Z_B_tw
          have hZ_B_tw_norm : opNorm Z_B_tw ≤ opNorm O :=
            le_trans (opNorm_seqTwirl_le _ (fun w hw => (Finset.mem_filter.mp (Finset.mem_toList.mp hw)).1) Z_B) hZB_norm
          have hZ_tw_norm : opNorm Z_tw ≤ opNorm O :=
            le_trans (opNorm_embedOp_le hB_sub Z_B_tw) hZ_B_tw_norm
          -- `Z_tw` is supported on `B \ Tz`, which is disjoint from `ball Λ z.1 kz`!
          obtain ⟨Z_loc, hZ_loc⟩ := seqTwirl_mem_support_off Tz.toList
            (fun w hw => (Finset.mem_filter.mp (Finset.mem_toList.mp hw)).1) Z_B
          have hTz_sdiff : B \ Tz.toList.toFinset = B \ Tz := by rw [Finset.toList_toFinset]
          have hdisj_loc : Disjoint (ball Λ z.1 kz) (B \ Tz.toList.toFinset) := by
            rw [hTz_sdiff, Finset.disjoint_left]
            intro w hw1 hw2
            have hwB := (Finset.mem_sdiff.mp hw2).1
            have hwNot := (Finset.mem_sdiff.mp hw2).2
            exact hwNot (Finset.mem_filter.mpr ⟨hwB, (Finset.mem_filter.mp hw1).2⟩)
          have hZ_tw_emb : Z_tw = embedOp (Finset.sdiff_subset.trans hB_sub) Z_loc := by
            dsimp only [Z_tw, Z_B_tw]; rw [hZ_loc, embedOp_trans Finset.sdiff_subset hB_sub Z_loc]
          -- Local cut of `ckgLHeisSite D (hS z.2)` to `ball Λ z.1 kz` kills `Z_tw`!
          have hdisj_E : Disjoint (ball Λ z.1 kz) E := by
            have h := hDisjS z.1 z.2; simpa [hdz_not, dz, kz] using h
          have hcutD := hL_cut I Λ E hE z.1 (hS z.2) kz K hK hdisj_E
          let Dloc_z : Op d q Λ := embedOp (Finset.filter_subset _ _) (inducedHam I (ball Λ z.1 kz))
          have hkillD : ckgLHeisSite Dloc_z (hS z.2) Z_tw = 0 := by
            rw [hZ_tw_emb]
            have hz_ball : z.1 ∈ ball Λ z.1 kz := Finset.mem_filter.mpr ⟨hS z.2, by simp [l1Dist]⟩
            exact ckgLHeisSite_disjoint_eq_zero FA (Finset.filter_subset _ _)
              (Finset.sdiff_subset.trans hB_sub) hdisj_loc (inducedHam_isHermitian I _) hz_ball Z_loc
          have hD_tw : opNorm (ckgLHeisSite D (hS z.2) Z_tw) ≤ C₁ * Real.exp (-c₁ * (kz : ℝ)) * opNorm O := by
            have heq : ckgLHeisSite D (hS z.2) Z_tw = (ckgLHeisSite D (hS z.2) - ckgLHeisSite Dloc_z (hS z.2)) Z_tw := by
              rw [LinearMap.sub_apply, hkillD, sub_zero]
            rw [heq]
            exact le_trans (opNorm_apply_le_superOpCBNorm _ Z_tw)
              (mul_le_mul hcutD.2 hZ_tw_norm (opNorm_nonneg _) (by positivity))
          -- Twirl error `opNorm (Z_B - Z_B_tw)` via LR on `B`!
          have htw_err : opNorm (Z_B - Z_B_tw) ≤
              C₁ * K_poly * Real.exp (2 * c₁) * opNorm O * Real.exp (v_cut * t) *
                ∑ x ∈ X, Real.exp (-(c₁ / 4) * (l1Dist x z.1 : ℝ)) := by
            have hseq_raw := opNorm_sub_seqTwirl_le Tz.toList (Finset.nodup_toList Tz)
              (fun w hw => (Finset.mem_filter.mp (Finset.mem_toList.mp hw)).1) Z_B
            have hseq : opNorm (Z_B - Z_B_tw) ≤
                ∑ w ∈ Tz, C₁ * opNorm O * ∑ x ∈ X, Real.exp (C₁ * t - c₁ * (l1Dist x w : ℝ)) := by
              refine le_trans hseq_raw ?_
              have hsum_attach : ∑ w ∈ Tz.toList.toFinset.attach,
                    ((4 : ℝ) ^ q)⁻¹ * ∑ u : Fin (4 ^ q),
                      opNorm (Z_B * onSitePauli (Finset.mem_filter.mp (Finset.mem_toList.mp (List.mem_toFinset.mp w.2))).1 u -
                        onSitePauli (Finset.mem_filter.mp (Finset.mem_toList.mp (List.mem_toFinset.mp w.2))).1 u * Z_B) ≤
                  ∑ w ∈ Tz.toList.toFinset.attach,
                    C₁ * opNorm O * ∑ x ∈ X, Real.exp (C₁ * t - c₁ * (l1Dist x w.1 : ℝ)) := by
                apply Finset.sum_le_sum; intro w _
                have hwB : w.1 ∈ B := (Finset.mem_filter.mp (Finset.mem_toList.mp (List.mem_toFinset.mp w.2))).1
                have hu_bd : ∀ u : Fin (4 ^ q),
                    opNorm (Z_B * onSitePauli hwB u - onSitePauli hwB u * Z_B) ≤
                      C₁ * opNorm O * ∑ x ∈ X, Real.exp (C₁ * t - c₁ * (l1Dist x w.1 : ℝ)) := fun u => by
                  have hlr_w := (hLR I B X hXB O w.1 hwB (pauliAtSingleton w.1 u) s
                    (pauliAtSingleton_isUnitaryMat w.1 u)).1 hs.1
                  rw [← onSitePauli_eq_embedOp hwB u] at hlr_w
                  refine le_trans hlr_w (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC₁.le (opNorm_nonneg _)))
                  apply Finset.sum_le_sum; intro x _
                  exact Real.exp_le_exp.mpr (by nlinarith [hs.2])
                calc ((4 : ℝ) ^ q)⁻¹ * ∑ u : Fin (4 ^ q),
                        opNorm (Z_B * onSitePauli hwB u - onSitePauli hwB u * Z_B)
                    ≤ ((4 : ℝ) ^ q)⁻¹ * ∑ _u : Fin (4 ^ q),
                        (C₁ * opNorm O * ∑ x ∈ X, Real.exp (C₁ * t - c₁ * (l1Dist x w.1 : ℝ))) :=
                      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => hu_bd u) (by positivity)
                  _ = ((4 : ℝ) ^ q)⁻¹ * (((4 ^ q : ℕ) : ℝ) *
                        (C₁ * opNorm O * ∑ x ∈ X, Real.exp (C₁ * t - c₁ * (l1Dist x w.1 : ℝ)))) := by
                      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  _ = C₁ * opNorm O * ∑ x ∈ X, Real.exp (C₁ * t - c₁ * (l1Dist x w.1 : ℝ)) := by
                      push_cast; field_simp
              refine le_trans hsum_attach ?_
              rw [Finset.sum_attach (s := Tz.toList.toFinset)
                (f := fun w => C₁ * opNorm O * ∑ x ∈ X, Real.exp (C₁ * t - c₁ * (l1Dist x w : ℝ))),
                Finset.toList_toFinset]
            calc opNorm (Z_B - Z_B_tw)
                ≤ ∑ w ∈ Tz, C₁ * opNorm O * ∑ x ∈ X, Real.exp (C₁ * t - c₁ * (l1Dist x w : ℝ)) := hseq
              _ = C₁ * opNorm O * ∑ x ∈ X, ∑ w ∈ Tz, Real.exp (C₁ * t - c₁ * (l1Dist x w : ℝ)) := by
                  rw [← Finset.mul_sum, Finset.sum_comm]
              _ ≤ C₁ * opNorm O * ∑ x ∈ X,
                    K_poly * Real.exp (2 * c₁) * Real.exp (v_cut * t) *
                      Real.exp (-(c₁ / 4) * (l1Dist x z.1 : ℝ)) := by
                  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC₁.le (opNorm_nonneg _))
                  apply Finset.sum_le_sum; intro x hx
                  have hdz_le : dz ≤ l1Dist x z.1 := by
                    have h1 := (proof_core_lattice_and_coloring.2.1 d {z.1} X
                      (Finset.singleton_nonempty _) hXne).1 z.1 (Finset.mem_singleton_self _) x hx
                    have hsym := (proof_core_lattice_and_coloring.1 d x z.1 z.1).2.1
                    omega
                  have hterm_w : ∀ w ∈ Tz,
                      Real.exp (C₁ * t - c₁ * (l1Dist x w : ℝ)) ≤
                        Real.exp (v_cut * t) * Real.exp (-(c₁ / 2) * (l1Dist x z.1 : ℝ)) := fun w hw => by
                    have hwz : l1Dist z.1 w ≤ kz := (Finset.mem_filter.mp hw).2
                    have htri := (proof_core_lattice_and_coloring.1 d x w z.1).2.2.1
                    have hsym := (proof_core_lattice_and_coloring.1 d z.1 w w).2.1
                    have hxw : (l1Dist x z.1 : ℝ) / 2 ≤ (l1Dist x w : ℝ) := by
                      have hnat : l1Dist x z.1 ≤ 2 * l1Dist x w := by omega
                      have h' : (l1Dist x z.1 : ℝ) ≤ 2 * (l1Dist x w : ℝ) := by exact_mod_cast hnat
                      linarith
                    rw [← Real.exp_add]
                    apply Real.exp_le_exp.mpr
                    dsimp only [v_cut]; nlinarith
                  have hTz_card : (Tz.card : ℝ) ≤ (1 + (l1Dist x z.1 : ℝ)) ^ (d + 2) := by
                    have hc := proof_core_lattice_and_coloring.2.2.1 d B z.1 kz
                    have h1 : (2 * kz + 1 : ℕ) ≤ 1 + l1Dist x z.1 := by omega
                    have h2 : ((2 * kz + 1 : ℕ) : ℝ) ≤ 1 + (l1Dist x z.1 : ℝ) := by
                      have h' : ((2 * kz + 1 : ℕ) : ℝ) ≤ ((1 + l1Dist x z.1 : ℕ) : ℝ) := by exact_mod_cast h1
                      push_cast at h' ⊢; linarith
                    calc (Tz.card : ℝ) ≤ ((2 * kz + 1 : ℕ) : ℝ) ^ d := by exact_mod_cast hc
                      _ ≤ (1 + (l1Dist x z.1 : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) h2 d
                      _ ≤ (1 + (l1Dist x z.1 : ℝ)) ^ (d + 2) := pow_le_pow_right₀ (by linarith) (by omega)
                  have hpoly_xz := hpoly (l1Dist x z.1 : ℝ) (Nat.cast_nonneg _)
                  calc ∑ w ∈ Tz, Real.exp (C₁ * t - c₁ * (l1Dist x w : ℝ))
                      ≤ ∑ _w ∈ Tz, Real.exp (v_cut * t) * Real.exp (-(c₁ / 2) * (l1Dist x z.1 : ℝ)) :=
                        Finset.sum_le_sum hterm_w
                    _ = (Tz.card : ℝ) * (Real.exp (v_cut * t) * Real.exp (-(c₁ / 2) * (l1Dist x z.1 : ℝ))) := by
                        rw [Finset.sum_const, nsmul_eq_mul]
                    _ ≤ (1 + (l1Dist x z.1 : ℝ)) ^ (d + 2) *
                          (Real.exp (v_cut * t) * Real.exp (-(c₁ / 2) * (l1Dist x z.1 : ℝ))) :=
                        mul_le_mul_of_nonneg_right hTz_card (by positivity)
                    _ ≤ ((1 + (l1Dist x z.1 : ℝ)) ^ (d + 2) * Real.exp (-(c₁ / 8) * (l1Dist x z.1 : ℝ))) *
                          Real.exp (2 * c₁) * Real.exp (v_cut * t) * Real.exp (-(c₁ / 4) * (l1Dist x z.1 : ℝ)) := by
                        have hsplit : Real.exp (-(c₁ / 2) * (l1Dist x z.1 : ℝ)) ≤
                            Real.exp (-(c₁ / 8) * (l1Dist x z.1 : ℝ)) * Real.exp (2 * c₁) *
                              Real.exp (-(c₁ / 4) * (l1Dist x z.1 : ℝ)) := by
                          rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.mpr
                          have hnn : 0 ≤ (l1Dist x z.1 : ℝ) := Nat.cast_nonneg _; nlinarith
                        have hmul := mul_le_mul_of_nonneg_left hsplit (Real.exp_pos (v_cut * t)).le
                        have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ (1 + (l1Dist x z.1 : ℝ)) ^ (d + 2))
                        linarith
                    _ ≤ K_poly * Real.exp (2 * c₁) * Real.exp (v_cut * t) *
                          Real.exp (-(c₁ / 4) * (l1Dist x z.1 : ℝ)) := by
                        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
                        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
                        apply mul_le_mul_of_nonneg_right hpoly_xz (Real.exp_pos _).le
              _ = C₁ * K_poly * Real.exp (2 * c₁) * opNorm O * Real.exp (v_cut * t) *
                    ∑ x ∈ X, Real.exp (-(c₁ / 4) * (l1Dist x z.1 : ℝ)) := by
                  rw [← Finset.mul_sum]; ring
          -- Also `exp(-c₁ * kz) ≤ exp(2 * c₁) * exp(v_cut * t) * ∑ x ∈ X, exp(-(c₁ / 4) * l1Dist x z)`!
          have hkz_bound : Real.exp (-c₁ * (kz : ℝ)) ≤
              Real.exp (2 * c₁) * Real.exp (v_cut * t) * ∑ x ∈ X, Real.exp (-(c₁ / 4) * (l1Dist x z.1 : ℝ)) := by
            obtain ⟨z', hz', x₀, hx₀, hzx₀⟩ :=
              proof_core_lattice_and_coloring.2.1 d {z.1} X (Finset.singleton_nonempty _) hXne |>.2
            rw [Finset.mem_singleton.mp hz'] at hzx₀
            have hsym := (proof_core_lattice_and_coloring.1 d x₀ z.1 z.1).2.1
            have hkz_ge : (dz : ℝ) / 2 - 2 ≤ (kz : ℝ) := by
              have hnat : dz ≤ 2 * kz + 3 := by omega
              have h' : (dz : ℝ) ≤ 2 * (kz : ℝ) + 3 := by exact_mod_cast hnat
              linarith
            have h1 : Real.exp (-c₁ * (kz : ℝ)) ≤
                Real.exp (2 * c₁) * Real.exp (v_cut * t) * Real.exp (-(c₁ / 4) * (l1Dist x₀ z.1 : ℝ)) := by
              rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.mpr
              have hvt : 0 ≤ v_cut * t := mul_nonneg hC₁.le ht
              have heq_nat : l1Dist x₀ z.1 = dz := hsym.trans hzx₀
              have heq : (l1Dist x₀ z.1 : ℝ) = (dz : ℝ) := by exact_mod_cast heq_nat
              rw [heq]; nlinarith
            have h2 : Real.exp (-(c₁ / 4) * (l1Dist x₀ z.1 : ℝ)) ≤
                ∑ x ∈ X, Real.exp (-(c₁ / 4) * (l1Dist x z.1 : ℝ)) :=
              Finset.single_le_sum (f := fun x => Real.exp (-(c₁ / 4) * (l1Dist x z.1 : ℝ)))
                (fun x _ => (Real.exp_pos _).le) hx₀
            exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
          -- Now bound `opNorm (ckgLHeisSite D (hS z.2) Z)`!
          have hD_Z : opNorm (ckgLHeisSite D (hS z.2) Z) ≤
              (C₁ * Real.exp (2 * c₁) + C₁ ^ 2 * K_poly * Real.exp (2 * c₁)) *
                opNorm O * Real.exp (v_cut * t) * ∑ x ∈ X, Real.exp (-(c₁ / 4) * (l1Dist x z.1 : ℝ)) := by
            have hsplit : ckgLHeisSite D (hS z.2) Z =
                ckgLHeisSite D (hS z.2) Z_tw + ckgLHeisSite D (hS z.2) (embedOp hB_sub (Z_B - Z_B_tw)) := by
              have hZ_eq : Z = Z_tw + embedOp hB_sub (Z_B - Z_B_tw) := by
                dsimp only [Z, Z_tw]
                rw [sub_eq_add_neg, embedOp_add, show embedOp hB_sub (-Z_B_tw) = -embedOp hB_sub Z_B_tw by
                  simpa using embedOp_smul hB_sub (-1 : ℂ) Z_B_tw]
                abel
              conv_lhs => rw [hZ_eq, map_add]
            rw [hsplit]
            have h1 : opNorm (ckgLHeisSite D (hS z.2) Z_tw) ≤
                C₁ * Real.exp (2 * c₁) * opNorm O * Real.exp (v_cut * t) *
                  ∑ x ∈ X, Real.exp (-(c₁ / 4) * (l1Dist x z.1 : ℝ)) := by
              calc opNorm (ckgLHeisSite D (hS z.2) Z_tw)
                  ≤ C₁ * Real.exp (-c₁ * (kz : ℝ)) * opNorm O := hD_tw
                _ ≤ C₁ * (Real.exp (2 * c₁) * Real.exp (v_cut * t) *
                      ∑ x ∈ X, Real.exp (-(c₁ / 4) * (l1Dist x z.1 : ℝ))) * opNorm O :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkz_bound hC₁.le) (opNorm_nonneg _)
                _ = _ := by ring
            have h2 : opNorm (ckgLHeisSite D (hS z.2) (embedOp hB_sub (Z_B - Z_B_tw))) ≤
                C₁ ^ 2 * K_poly * Real.exp (2 * c₁) * opNorm O * Real.exp (v_cut * t) *
                  ∑ x ∈ X, Real.exp (-(c₁ / 4) * (l1Dist x z.1 : ℝ)) := by
              calc opNorm (ckgLHeisSite D (hS z.2) (embedOp hB_sub (Z_B - Z_B_tw)))
                  ≤ superOpCBNorm (ckgLHeisSite D (hS z.2)) * opNorm (embedOp hB_sub (Z_B - Z_B_tw)) :=
                    opNorm_apply_le_superOpCBNorm _ _
                _ ≤ C₁ * opNorm (Z_B - Z_B_tw) :=
                    mul_le_mul hcutD.1 (opNorm_embedOp_le hB_sub _) (opNorm_nonneg _) hC₁.le
                _ ≤ C₁ * (C₁ * K_poly * Real.exp (2 * c₁) * opNorm O * Real.exp (v_cut * t) *
                      ∑ x ∈ X, Real.exp (-(c₁ / 4) * (l1Dist x z.1 : ℝ))) :=
                    mul_le_mul_of_nonneg_left htw_err hC₁.le
                _ = _ := by ring
            calc opNorm (_ + _) ≤ opNorm _ + opNorm _ := opNorm_add_le _ _
              _ ≤ _ := by linarith
          dsimp only [term]
          by_cases hzB : z.1 ∈ B
          · rw [if_pos hzB, LinearMap.sub_apply]
            have hcutB := hL_cut I B ∅ (Finset.empty_subset B) z.1 hzB kz 0
              Matrix.isHermitian_zero (Finset.disjoint_empty_right _)
            have hDB_add0 : inducedHam I B + embedOp (Finset.empty_subset B) (0 : Op d q ∅) = D_B := by
              rw [embedOp_zero, add_zero]
            rw [hDB_add0] at hcutB
            let Dloc_zB : Op d q B := embedOp (Finset.filter_subset _ _) (inducedHam I (ball B z.1 kz))
            have hdisj_locB : Disjoint (ball B z.1 kz) (B \ Tz.toList.toFinset) := by
              rw [hTz_sdiff]; exact Finset.disjoint_sdiff
            have hkillB : ckgLHeisSite Dloc_zB hzB Z_B_tw = 0 := by
              dsimp only [Z_B_tw]; rw [hZ_loc]
              have hz_ballB : z.1 ∈ ball B z.1 kz := Finset.mem_filter.mpr ⟨hzB, by simp [l1Dist]⟩
              exact ckgLHeisSite_disjoint_eq_zero FA (Finset.filter_subset _ _)
                Finset.sdiff_subset hdisj_locB (inducedHam_isHermitian I _) hz_ballB Z_loc
            have hB_tw : opNorm (ckgLHeisSite D_B hzB Z_B_tw) ≤ C₁ * Real.exp (-c₁ * (kz : ℝ)) * opNorm O := by
              have heq : ckgLHeisSite D_B hzB Z_B_tw = (ckgLHeisSite D_B hzB - ckgLHeisSite Dloc_zB hzB) Z_B_tw := by
                rw [LinearMap.sub_apply, hkillB, sub_zero]
              rw [heq]
              exact le_trans (opNorm_apply_le_superOpCBNorm _ Z_B_tw)
                (mul_le_mul hcutB.2 hZ_B_tw_norm (opNorm_nonneg _) (by positivity))
            have hDB_Z : opNorm (ckgLHeisSite DB_emb (hS z.2) Z) ≤
                (C₁ * Real.exp (2 * c₁) + C₁ ^ 2 * K_poly * Real.exp (2 * c₁)) *
                  opNorm O * Real.exp (v_cut * t) * ∑ x ∈ X, Real.exp (-(c₁ / 4) * (l1Dist x z.1 : ℝ)) := by
              rw [hsite_emb D_B hDB_herm hzB Z_B]
              refine le_trans (opNorm_embedOp_le hB_sub _) ?_
              have hsplit : ckgLHeisSite D_B hzB Z_B =
                  ckgLHeisSite D_B hzB Z_B_tw + ckgLHeisSite D_B hzB (Z_B - Z_B_tw) := by
                rw [← map_add, add_sub_cancel]
              rw [hsplit]
              have h1 : opNorm (ckgLHeisSite D_B hzB Z_B_tw) ≤
                  C₁ * Real.exp (2 * c₁) * opNorm O * Real.exp (v_cut * t) *
                    ∑ x ∈ X, Real.exp (-(c₁ / 4) * (l1Dist x z.1 : ℝ)) := by
                calc opNorm (ckgLHeisSite D_B hzB Z_B_tw)
                    ≤ C₁ * Real.exp (-c₁ * (kz : ℝ)) * opNorm O := hB_tw
                  _ ≤ C₁ * (Real.exp (2 * c₁) * Real.exp (v_cut * t) *
                        ∑ x ∈ X, Real.exp (-(c₁ / 4) * (l1Dist x z.1 : ℝ))) * opNorm O :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkz_bound hC₁.le) (opNorm_nonneg _)
                  _ = _ := by ring
              have h2 : opNorm (ckgLHeisSite D_B hzB (Z_B - Z_B_tw)) ≤
                  C₁ ^ 2 * K_poly * Real.exp (2 * c₁) * opNorm O * Real.exp (v_cut * t) *
                    ∑ x ∈ X, Real.exp (-(c₁ / 4) * (l1Dist x z.1 : ℝ)) := by
                calc opNorm (ckgLHeisSite D_B hzB (Z_B - Z_B_tw))
                    ≤ superOpCBNorm (ckgLHeisSite D_B hzB) * opNorm (Z_B - Z_B_tw) :=
                      opNorm_apply_le_superOpCBNorm _ _
                  _ ≤ C₁ * opNorm (Z_B - Z_B_tw) := mul_le_mul_of_nonneg_right hcutB.1 (opNorm_nonneg _)
                  _ ≤ C₁ * (C₁ * K_poly * Real.exp (2 * c₁) * opNorm O * Real.exp (v_cut * t) *
                        ∑ x ∈ X, Real.exp (-(c₁ / 4) * (l1Dist x z.1 : ℝ))) :=
                      mul_le_mul_of_nonneg_left htw_err hC₁.le
                  _ = _ := by ring
              calc opNorm (_ + _) ≤ opNorm _ + opNorm _ := opNorm_add_le _ _
                _ ≤ _ := by linarith
            calc opNorm (_ - _) ≤ opNorm _ + opNorm _ := opNorm_sub_le _ _
              _ ≤ _ := by linarith
          · rw [if_neg hzB]
            have hsum_nn : 0 ≤ ∑ x ∈ X, Real.exp (-(c₁ / 4) * (l1Dist x z.1 : ℝ)) :=
              Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
            have hnn : 0 ≤ (C₁ * Real.exp (2 * c₁) + C₁ ^ 2 * K_poly * Real.exp (2 * c₁)) *
                opNorm O * Real.exp (v_cut * t) * ∑ x ∈ X, Real.exp (-(c₁ / 4) * (l1Dist x z.1 : ℝ)) :=
              mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (opNorm_nonneg _)) (Real.exp_pos _).le) hsum_nn
            linarith
        let F_out : Finset (Site d) := S.filter (fun z => ¬ setDist {z} X ≤ R / 2)
        have hsum_F : ∑ z ∈ S.attach.filter (fun z => ¬ setDist {z.1} X ≤ R / 2),
              ∑ x ∈ X, Real.exp (-(c₁ / 4) * (l1Dist x z.1 : ℝ)) =
            ∑ z ∈ F_out, ∑ x ∈ X, Real.exp (-(c₁ / 4) * (l1Dist x z : ℝ)) := by
          refine Finset.sum_nbij Subtype.val ?_ ?_ ?_ ?_
          · intro z hz; exact Finset.mem_filter.mpr ⟨z.2, (Finset.mem_filter.mp hz).2⟩
          · intro z₁ _ z₂ _ h; exact Subtype.ext h
          · intro w hw
            have hwm := Finset.mem_filter.mp hw
            exact ⟨⟨w, hwm.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hwm.2⟩, rfl⟩
          · intro z _; rfl
        have htail := hsum_tail F_out fun z hz => Nat.lt_of_not_ge (Finset.mem_filter.mp hz).2
        calc opNorm (∑ z ∈ S.attach.filter (fun z => ¬ setDist {z.1} X ≤ R / 2), term z)
            ≤ ∑ z ∈ S.attach.filter (fun z => ¬ setDist {z.1} X ≤ R / 2), opNorm (term z) :=
              norm_sum_le _ _
          _ ≤ ∑ z ∈ S.attach.filter (fun z => ¬ setDist {z.1} X ≤ R / 2),
                (2 * C₁ * Real.exp (2 * c₁) + 2 * C₁ ^ 2 * K_poly * Real.exp (2 * c₁)) *
                  opNorm O * Real.exp (v_cut * t) *
                  ∑ x ∈ X, Real.exp (-(c₁ / 4) * (l1Dist x z.1 : ℝ)) := Finset.sum_le_sum htermB
          _ = (2 * C₁ * Real.exp (2 * c₁) + 2 * C₁ ^ 2 * K_poly * Real.exp (2 * c₁)) *
                opNorm O * Real.exp (v_cut * t) *
                ∑ z ∈ F_out, ∑ x ∈ X, Real.exp (-(c₁ / 4) * (l1Dist x z : ℝ)) := by
              rw [← Finset.mul_sum, hsum_F]
          _ ≤ (2 * C₁ * Real.exp (2 * c₁) + 2 * C₁ ^ 2 * K_poly * Real.exp (2 * c₁)) *
                opNorm O * Real.exp (v_cut * t) *
                ((X.card : ℝ) * S_lat * K_poly * Real.exp (-c_cut * (R : ℝ))) :=
              mul_le_mul_of_nonneg_left htail
                (mul_nonneg (mul_nonneg (by positivity) (opNorm_nonneg _)) (Real.exp_pos _).le)
          _ = C_outer * (X.card : ℝ) * opNorm O * Real.exp (v_cut * t - c_cut * (R : ℝ)) := by
              dsimp only [C_outer]
              rw [sub_eq_add_neg, Real.exp_add]; ring
      calc opNorm (_ + _) ≤ opNorm _ + opNorm _ := opNorm_add_le _ _
        _ ≤ C_inner * (X.card : ℝ) * opNorm O * Real.exp (v_cut * t - c_cut * (R : ℝ)) +
            C_outer * (X.card : ℝ) * opNorm O * Real.exp (v_cut * t - c_cut * (R : ℝ)) :=
            add_le_add hPartA hPartB
        _ = M := by dsimp only [M]; ring)
  calc opNorm (expSuperOp LS t (embedOp hX O) - expSuperOp L₂ t (embedOp hX O))
      ≤ M * t := hduhamel
    _ ≤ M * (1 + t) := mul_le_mul_of_nonneg_left (by linarith) hM_nn
    _ ≤ C_cut * (X.card : ℝ) * opNorm O * (1 + t) * Real.exp (v_cut * t - c_cut * (R : ℝ)) := by
        dsimp only [M]
        have hC_ge : C_inner + C_outer ≤ C_cut := le_max_right _ _
        calc (C_inner + C_outer) * (X.card : ℝ) * opNorm O *
              Real.exp (v_cut * t - c_cut * (R : ℝ)) * (1 + t)
            = (C_inner + C_outer) * (X.card : ℝ) * opNorm O * (1 + t) *
                Real.exp (v_cut * t - c_cut * (R : ℝ)) := by ring
          _ ≤ C_cut * (X.card : ℝ) * opNorm O * (1 + t) *
                Real.exp (v_cut * t - c_cut * (R : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hC_ge (by positivity))
                    (opNorm_nonneg _)) (by linarith)) (Real.exp_pos _).le

/-- Specialization of `evolveHeis_region_cut` to the full lattice `S = Λ` with `E = ∅, K = 0`
(used by Lemma 7.1 for regional relaxation and Poisson integral). -/
theorem evolveHeis_full_cut {d q r₀ : ℕ} {J : ℝ}
    (LR : PropagationFacts d q r₀ J) (FA : HyperbolicFourierFacts)
    (CDL : SamplerFacts d q r₀ J) :
    ∃ C_cut v_cut c_cut : ℝ, 0 < C_cut ∧ 0 < v_cut ∧ 0 < c_cut ∧
      ∀ (I : Interaction d q r₀ J) (Λ X : Finset (Site d))
        (hX : X ⊆ Λ) (R : ℕ) (O : Op d q X) (t : ℝ),
        0 ≤ t →
        let B := nbhd Λ X R
        let D := inducedHam I Λ
        let D_B := inducedHam I B
        let hXB : X ⊆ B := fun z hz => Finset.mem_filter.mpr
          ⟨hX hz, ⟨z, hz, by simp [l1Dist]⟩⟩
        opNorm (evolveHeis D t (embedOp hX O) -
          embedOp (Finset.filter_subset _ _) (evolveHeis D_B t (embedOp hXB O))) ≤
          C_cut * (X.card : ℝ) * opNorm O * (1 + t) *
            Real.exp (v_cut * t - c_cut * (R : ℝ)) := by
  obtain ⟨C_cut, v_cut, c_cut, hC, hv, hc, hreg⟩ := evolveHeis_region_cut LR FA CDL
  refine ⟨C_cut, v_cut, c_cut, hC, hv, hc, ?_⟩
  intro I Λ X hX R O t ht B D D_B hXB
  have h := hreg I Λ X Λ ∅ hX (Finset.Subset.refl Λ) (Finset.empty_subset Λ) R 0 O t
    Matrix.isHermitian_zero ht (Finset.filter_subset _ _) (fun _ _ => Finset.disjoint_empty_right _)
  have hD_eq : inducedHam I Λ + embedOp (Finset.empty_subset Λ) (0 : Op d q ∅) = D := by
    rw [embedOp_zero, add_zero]
  simpa [hD_eq, evolveHeis, ckgLHeis] using h

end QuantumThermalization
