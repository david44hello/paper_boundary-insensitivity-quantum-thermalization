-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Defs.SpinAlgebra
public import QuantumThermalization.Defs.GaussianCKG
import QuantumThermalization.Proofs.SemigroupLR.Static
import all QuantumThermalization.Proofs.SemigroupDuhamel
import QuantumThermalization.Proofs.PauliTwirl
import QuantumThermalization.Proofs.GibbsBounds
import QuantumThermalization.Proofs.MatrixTraceProps
import QuantumThermalization.Proofs.LatticeCore
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Finite propagation speed of a contraction semigroup with quasi-local generator

Commutators of the evolved operator with Pauli matrices are bounded with an exponential weight.
The bound improves itself along the evolution and does not need that single terms of the generator
generate contractions.
-/

public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

section Derivative

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The derivative of `r ↦ e^{(t-r)L} C e^{rL} X`. -/
private lemma hasDerivAt_sandwich (L C : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (t s : ℝ)
    (X : Matrix n n ℂ) :
    HasDerivAt (fun r : ℝ => expSuperOp L (t - r) (C (expSuperOp L r X)))
      (expSuperOp L (t - s) (C (L (expSuperOp L s X)) - L (C (expSuperOp L s X)))) s := by
  let F : Matrix n n ℂ →L[ℂ] Matrix n n ℂ := LinearMap.toContinuousLinearMap L
  let CC : Matrix n n ℂ →L[ℂ] Matrix n n ℂ := LinearMap.toContinuousLinearMap C
  have hsplit : ∀ w : ℂ, NormedSpace.exp (((t : ℂ) - w) • F) =
      NormedSpace.exp ((t : ℂ) • F) * NormedSpace.exp (w • (-F)) := fun w => by
    have hcomm : Commute ((t : ℂ) • F) (w • (-F)) := by
      change ((t : ℂ) • F) * (w • (-F)) = (w • (-F)) * ((t : ℂ) • F)
      ext Y i j
      change ((t : ℂ) • F (w • (-F Y))) i j = (w • (-F ((t : ℂ) • F Y))) i j
      simp; ring
    have hadd : ((t : ℂ) - w) • F = (t : ℂ) • F + w • (-F) := by
      ext Y i j; change (((t : ℂ) - w) • F Y) i j = ((t : ℂ) • F Y + w • (-F Y)) i j; simp; ring
    rw [hadd]
    exact clm_exp_add_of_commute hcomm
  have h1neg : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • (-F)))
      (NormedSpace.exp ((s : ℂ) • (-F)) * (-F)) (s : ℂ) :=
    hasDerivAt_exp_smul_const (-F) (s : ℂ)
  have h1 : HasDerivAt (fun z : ℂ => NormedSpace.exp (((t : ℂ) - z) • F))
      (NormedSpace.exp ((t : ℂ) • F) * (NormedSpace.exp ((s : ℂ) • (-F)) * (-F))) (s : ℂ) :=
    (h1neg.const_mul (NormedSpace.exp ((t : ℂ) • F))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hsplit)
  have h2 : HasDerivAt (fun z : ℂ => CC ((NormedSpace.exp (z • F)) X))
      (CC (L ((NormedSpace.exp ((s : ℂ) • F)) X))) (s : ℂ) :=
    CC.hasFDerivAt.comp_hasDerivAt (s : ℂ) (expSuperOp_hasDerivAt_complex L (s : ℂ) X)
  have hR := hasDerivAt_complex_to_real (h1.clm_apply h2)
  have hts : ((t : ℂ) - (s : ℂ)) = ((t - s : ℝ) : ℂ) := by push_cast; rfl
  have hEq : (NormedSpace.exp ((t : ℂ) • F) * (NormedSpace.exp ((s : ℂ) • (-F)) * (-F)))
        (CC ((NormedSpace.exp ((s : ℂ) • F)) X)) +
      (NormedSpace.exp (((t : ℂ) - (s : ℂ)) • F)) (CC (L ((NormedSpace.exp ((s : ℂ) • F)) X))) =
      expSuperOp L (t - s) (C (L (expSuperOp L s X)) - L (C (expSuperOp L s X))) := by
    have h1_eq : (NormedSpace.exp ((t : ℂ) • F) * (NormedSpace.exp ((s : ℂ) • (-F)) * (-F)))
          (CC ((NormedSpace.exp ((s : ℂ) • F)) X)) =
        -(expSuperOp L (t - s) (L (C (expSuperOp L s X)))) := by
      rw [← mul_assoc, ← hsplit (s : ℂ), hts]
      change (NormedSpace.exp (((t - s : ℝ) : ℂ) • F)) (-(F (C (expSuperOp L s X)))) = _
      rw [map_neg]; rfl
    rw [h1_eq, hts]
    change -(expSuperOp L (t - s) (L (C (expSuperOp L s X)))) +
        expSuperOp L (t - s) (C (L (expSuperOp L s X))) = _
    rw [map_sub, add_comm, ← sub_eq_add_neg]
  rw [hEq] at hR
  exact hR.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by
    have htr : ((t : ℂ) - (r : ℂ)) = ((t - r : ℝ) : ℂ) := by push_cast; rfl
    change expSuperOp L (t - r) (C (expSuperOp L r X)) =
      (NormedSpace.exp (((t : ℂ) - (r : ℂ)) • F)) (CC ((NormedSpace.exp ((r : ℂ) • F)) X))
    rw [htr]; rfl)

end Derivative

section Propagation

variable {d q : ℕ} {Λ : Finset (Site d)}

/-- Right minus left multiplication by `P`, as a linear map. -/
private noncomputable def commRight (P : Op d q Λ) : SuperOp d q Λ where
  toFun A := A * P - P * A
  map_add' A B := by simp only [Matrix.add_mul, Matrix.mul_add]; abel
  map_smul' c A := by simp only [Matrix.smul_mul, Matrix.mul_smul, RingHom.id_apply, smul_sub]

private lemma opNorm_commRight_le (A P : Op d q Λ) (hP : opNorm P ≤ 1) :
    opNorm (A * P - P * A) ≤ 2 * opNorm A := by
  unfold opNorm at *
  have hA := norm_nonneg A
  calc ‖A * P - P * A‖ ≤ ‖A * P‖ + ‖P * A‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * ‖P‖ + ‖P‖ * ‖A‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ ‖A‖ * 1 + 1 * ‖A‖ := by gcongr
    _ = 2 * ‖A‖ := by ring

/-- One round of the self-improving bound. -/
private lemma pauliComm_step (L : SuperOp d q Λ) (a : Site d → ℝ) {v B K : ℝ}
    (hv : 0 < v) (hB : 0 ≤ B) (hK : 0 ≤ K) (ha : ∀ z ∈ Λ, 0 ≤ a z)
    (hcontr : ∀ t : ℝ, 0 ≤ t → ∀ Z, opNorm (expSuperOp L t Z) ≤ opNorm Z)
    (hstat : ∀ (A : Op d q Λ) (K : ℝ), 0 ≤ K → PauliCommLe A a K →
      ∀ z (hz : z ∈ Λ) u, opNorm (commDefect L (onSitePauli hz u) A) ≤ v * K * a z)
    (O : Op d q Λ) (h0 : PauliCommLe O a B)
    (hround : ∀ s : ℝ, 0 ≤ s → PauliCommLe (expSuperOp L s O) a (K * Real.exp (2 * v * s)))
    {t : ℝ} (ht : 0 ≤ t) :
    PauliCommLe (expSuperOp L t O) a ((B + K / 2) * Real.exp (2 * v * t)) := by
  intro z hz u
  set P := onSitePauli hz u with hP
  have haz := ha z hz
  set f : ℝ → Op d q Λ := fun s => expSuperOp L (t - s) (commRight P (expSuperOp L s O)) with hf
  set f' : ℝ → Op d q Λ := fun s => expSuperOp L (t - s)
    (commRight P (L (expSuperOp L s O)) - L (commRight P (expSuperOp L s O))) with hf'
  have hderiv : ∀ s, HasDerivAt f (f' s) s := fun s => hasDerivAt_sandwich L (commRight P) t s O
  set b : ℝ → ℝ := fun s => B * a z + K / 2 * a z * (Real.exp (2 * v * s) - 1) with hb
  have hbderiv : ∀ s, HasDerivAt b (v * K * a z * Real.exp (2 * v * s)) s := fun s => by
    have h1 : HasDerivAt (fun x : ℝ => 2 * v * x) (2 * v) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * v)
    have h2 := ((h1.exp.sub_const 1).const_mul (K / 2 * a z)).const_add (B * a z)
    refine h2.congr_deriv ?_
    ring
  have hstart : ‖f 0‖ ≤ b 0 := by
    have h1 : f 0 = expSuperOp L t (O * P - P * O) := by
      simp only [hf, sub_zero, expSuperOp_zero]; rfl
    have h2 : b 0 = B * a z := by simp [hb]
    rw [h1, h2]
    exact (hcontr t ht _).trans (h0 z hz u)
  have hbound : ∀ s ∈ Set.Ico (0 : ℝ) t, ‖f' s‖ ≤ v * K * a z * Real.exp (2 * v * s) := by
    intro s hs
    have h1 := hstat (expSuperOp L s O) (K * Real.exp (2 * v * s)) (by positivity)
      (hround s hs.1) z hz u
    calc ‖f' s‖ ≤ opNorm (commRight P (L (expSuperOp L s O)) - L (commRight P (expSuperOp L s O))) :=
          hcontr (t - s) (by linarith [hs.2]) _
      _ ≤ v * (K * Real.exp (2 * v * s)) * a z := h1
      _ = v * K * a z * Real.exp (2 * v * s) := by ring
  have hmain := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := t)
    (fun s _ => (hderiv s).continuousAt.continuousWithinAt)
    (fun s _ => (hderiv s).hasDerivWithinAt) hstart hbderiv hbound (Set.right_mem_Icc.2 ht)
  have hend : f t = expSuperOp L t O * P - P * expSuperOp L t O := by
    simp only [hf, sub_self, expSuperOp_zero]; rfl
  rw [hend] at hmain
  refine hmain.trans ?_
  have hexp : 1 ≤ Real.exp (2 * v * t) := Real.one_le_exp (by positivity)
  have h1 : B * a z ≤ B * a z * Real.exp (2 * v * t) :=
    le_mul_of_one_le_right (mul_nonneg hB haz) hexp
  have h2 : 0 ≤ K / 2 * a z := by positivity
  simp only [hb]
  nlinarith

/-- Weighted commutators grow at most exponentially along the evolution. -/
private lemma pauliComm_expSuperOp_le (L : SuperOp d q Λ) (a : Site d → ℝ) {v B ε : ℝ}
    (hv : 0 < v) (hB : 0 ≤ B) (hε : 0 < ε) (ha : ∀ z ∈ Λ, ε ≤ a z)
    (hcontr : ∀ t : ℝ, 0 ≤ t → ∀ Z, opNorm (expSuperOp L t Z) ≤ opNorm Z)
    (hstat : ∀ (A : Op d q Λ) (K : ℝ), 0 ≤ K → PauliCommLe A a K →
      ∀ z (hz : z ∈ Λ) u, opNorm (commDefect L (onSitePauli hz u) A) ≤ v * K * a z)
    (O : Op d q Λ) (h0 : PauliCommLe O a B) {t : ℝ} (ht : 0 ≤ t) :
    PauliCommLe (expSuperOp L t O) a (2 * B * Real.exp (2 * v * t)) := by
  set M : ℝ := 2 * opNorm O / ε with hM
  have hM0 : 0 ≤ M := by
    have : 0 ≤ opNorm O := norm_nonneg _
    positivity
  have ha0 : ∀ z ∈ Λ, 0 ≤ a z := fun z hz => hε.le.trans (ha z hz)
  have hrounds : ∀ k : ℕ, ∀ s : ℝ, 0 ≤ s →
      PauliCommLe (expSuperOp L s O) a ((2 * B + M * (1 / 2) ^ k) * Real.exp (2 * v * s)) := by
    intro k
    induction k with
    | zero =>
      intro s hs z hz u
      have hexp : 1 ≤ Real.exp (2 * v * s) := Real.one_le_exp (by positivity)
      have haz := ha z hz
      have h1 : 2 * opNorm O = M * ε := by rw [hM]; field_simp
      calc _ ≤ 2 * opNorm (expSuperOp L s O) :=
            opNorm_commRight_le _ _ (opNorm_onSitePauli_le_one hz u)
        _ ≤ 2 * opNorm O := by linarith [hcontr s hs O]
        _ = M * ε := h1
        _ ≤ M * a z := by gcongr
        _ ≤ (2 * B + M * (1 / 2) ^ 0) * 1 * a z := by
            have : 0 ≤ B * a z := mul_nonneg hB (ha0 z hz)
            rw [pow_zero]; nlinarith
        _ ≤ (2 * B + M * (1 / 2) ^ 0) * Real.exp (2 * v * s) * a z := by
            have := ha0 z hz
            gcongr
    | succ k ih =>
      intro s hs
      have h := pauliComm_step L a hv hB (K := 2 * B + M * (1 / 2) ^ k) (by positivity) ha0 hcontr
        hstat O h0 ih hs
      have heq : B + (2 * B + M * (1 / 2) ^ k) / 2 = 2 * B + M * (1 / 2) ^ (k + 1) := by
        rw [pow_succ]; ring
      rwa [heq] at h
  intro z hz u
  have hlim : Filter.Tendsto
      (fun k : ℕ => (2 * B + M * (1 / 2) ^ k) * Real.exp (2 * v * t) * a z) Filter.atTop
      (nhds ((2 * B + M * 0) * Real.exp (2 * v * t) * a z)) := by
    have hp : Filter.Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact ((((hp.const_mul M).const_add (2 * B)).mul_const _).mul_const _)
  have h := ge_of_tendsto' hlim fun k => hrounds k t ht z hz u
  simpa using h

private lemma l1Dist_triangle_real (x y z : Site d) :
    (l1Dist x z : ℝ) ≤ (l1Dist x y : ℝ) + (l1Dist y z : ℝ) := by
  exact_mod_cast (proof_core_lattice_and_coloring.1 d x y z).2.2.1

private lemma l1Dist_symm' (x y : Site d) : l1Dist x y = l1Dist y x :=
  (proof_core_lattice_and_coloring.1 d x y x).2.1

private lemma l1Dist_self' (x : Site d) : l1Dist x x = 0 :=
  (proof_core_lattice_and_coloring.1 d x x x).1

end Propagation

/-- Finite propagation speed for contraction semigroups generated by sums of centered terms with
exponentially decaying shells. The constants depend only on `d`, `C_sh` and `c_sh`. -/
theorem duhamel_semigroup_lr_proved (d q : ℕ) : ∀ (C_sh c_sh : ℝ), 0 < C_sh → 0 < c_sh →
    ∃ C_p v_p c_p : ℝ, 0 < C_p ∧ 0 < v_p ∧ 0 < c_p ∧
      ∀ (Λ X : Finset (Site d)) (hX : X ⊆ Λ) (L_site : ∀ x ∈ Λ, SuperOp d q Λ),
        (∀ x (hx : x ∈ Λ), superOpCBNorm (L_site x hx) ≤ C_sh) →
        (∀ (S : Finset (Site d)) (hS : S ⊆ Λ) (t : ℝ), 0 ≤ t →
          superOpCBNorm (expSuperOp (∑ x ∈ S.attach, L_site x.1 (hS x.2)) t) ≤ 1) →
        (∀ x (hx : x ∈ Λ) (j : ℕ), ∃ Φ : SuperOp d q Λ,
          SuperOpSupportedIn (ball Λ x j) (Finset.filter_subset _ _) Φ ∧
          Φ 1 = 0 ∧ superOpCBNorm (L_site x hx - Φ) ≤ C_sh * Real.exp (-c_sh * (j : ℝ))) →
        ∀ (O : Op d q X) (y : Site d) (hy : y ∈ Λ) (W : Op d q {y}) (t : ℝ),
          0 ≤ t → IsUnitaryMat W →
          let Ltot := ∑ x ∈ Λ.attach, L_site x.1 x.2
          let Oe := expSuperOp Ltot t (embedOp hX O)
          let Wy := embedOp (Finset.singleton_subset_iff.mpr hy) W
          opNorm (Oe * Wy - Wy * Oe) ≤
            C_p * opNorm O * ∑ z ∈ X, Real.exp (v_p * t - c_p * (l1Dist z y : ℝ)) := by
  intro C_sh c_sh hC hc
  obtain ⟨v, hv, hstatic⟩ := commDefect_sum_le d hC hc
  refine ⟨8, 2 * v, c_sh / 4, by norm_num, by positivity, by positivity, ?_⟩
  intro Λ X hX L_site hnorm hcontr hshell O y hy W t ht hW
  set L : SuperOp d q Λ := ∑ x ∈ Λ.attach, L_site x.1 x.2 with hL
  intro Ltot Oe Wy
  have hLcontr : ∀ s : ℝ, 0 ≤ s → ∀ Z, opNorm (expSuperOp L s Z) ≤ opNorm Z := by
    intro s hs Z
    have h1 := hcontr Λ (Finset.Subset.refl Λ) s hs
    calc opNorm (expSuperOp L s Z) ≤ superOpCBNorm (expSuperOp L s) * opNorm Z :=
          opNorm_apply_le_superOpCBNorm _ _
      _ ≤ 1 * opNorm Z := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = opNorm Z := one_mul _
  have hO0 : 0 ≤ opNorm O := norm_nonneg _
  have hkey : ∀ ε : ℝ, 0 < ε → opNorm (Oe * Wy - Wy * Oe) ≤
      8 * opNorm O * Real.exp (2 * v * t) *
        (ε + ∑ x ∈ X, Real.exp (-(c_sh / 4) * (l1Dist x y : ℝ))) := by
    intro ε hε
    set a : Site d → ℝ := fun w => ε + ∑ x ∈ X, Real.exp (-(c_sh / 4) * (l1Dist x w : ℝ)) with ha
    have hsum0 : ∀ w, 0 ≤ ∑ x ∈ X, Real.exp (-(c_sh / 4) * (l1Dist x w : ℝ)) := fun w =>
      Finset.sum_nonneg fun x _ => (Real.exp_pos _).le
    have haε : ∀ w, ε ≤ a w := fun w => by simp only [ha]; linarith [hsum0 w]
    have ha0 : ∀ w, 0 ≤ a w := fun w => hε.le.trans (haε w)
    have hgrowth : ∀ w z, a w ≤ Real.exp (c_sh / 4 * (l1Dist w z : ℝ)) * a z := by
      intro w z
      have hone : 1 ≤ Real.exp (c_sh / 4 * (l1Dist w z : ℝ)) := Real.one_le_exp (by positivity)
      simp only [ha]
      rw [mul_add, Finset.mul_sum]
      refine add_le_add (le_mul_of_one_le_left hε.le hone) (Finset.sum_le_sum fun x _ => ?_)
      rw [← Real.exp_add, Real.exp_le_exp]
      have h1 := l1Dist_triangle_real x w z
      nlinarith
    have hstart : PauliCommLe (embedOp hX O) a (2 * opNorm O) := by
      intro w hw u
      by_cases hwX : w ∈ X
      · have h1 : (1 : ℝ) ≤ a w := by
          have h2 : Real.exp (-(c_sh / 4) * (l1Dist w w : ℝ)) ≤
              ∑ x ∈ X, Real.exp (-(c_sh / 4) * (l1Dist x w : ℝ)) :=
            Finset.single_le_sum (f := fun x => Real.exp (-(c_sh / 4) * (l1Dist x w : ℝ)))
              (fun x _ => (Real.exp_pos _).le) hwX
          rw [l1Dist_self'] at h2
          simp only [Nat.cast_zero, mul_zero, Real.exp_zero] at h2
          simp only [ha]; linarith
        calc _ ≤ 2 * opNorm (embedOp hX O) :=
              opNorm_commRight_le _ _ (opNorm_onSitePauli_le_one hw u)
          _ ≤ 2 * opNorm O := by linarith [opNorm_embedOp_le hX O]
          _ ≤ 2 * opNorm O * a w := le_mul_of_one_le_right (by positivity) h1
      · have hdis : Disjoint X {w} := Finset.disjoint_singleton_right.2 hwX
        rw [onSitePauli_eq_embedOp hw u,
          embedOp_comm_of_disjoint hX (Finset.singleton_subset_iff.mpr hw) hdis, sub_self]
        have : opNorm (0 : Op d q Λ) = 0 := norm_zero
        rw [this]
        have := ha0 w
        positivity
    have hstat := hstatic Λ L_site hnorm hshell a ha0 hgrowth
    have hevolved := pauliComm_expSuperOp_le L a hv (by positivity : 0 ≤ 2 * opNorm O) hε
      (fun z _ => haε z) hLcontr hstat (embedOp hX O) hstart ht
    have hpauli := opNorm_comm_embedOp_le_sum_pauli (Finset.singleton_subset_iff.mpr hy) W Oe
    have hswap : opNorm (Oe * Wy - Wy * Oe) = opNorm (Wy * Oe - Oe * Wy) := by
      unfold opNorm; rw [norm_sub_rev]
    rw [hswap]
    refine hpauli.trans ?_
    have hWn : opNorm W ≤ 1 := opNorm_le_one_of_isUnitaryMat hW
    have hterm : ∀ z ∈ ({y} : Finset (Site d)).attach, ((4 : ℝ) ^ q)⁻¹ * ∑ u : Fin (4 ^ q),
        opNorm (Oe * onSitePauli ((Finset.singleton_subset_iff.mpr hy) z.2) u -
          onSitePauli ((Finset.singleton_subset_iff.mpr hy) z.2) u * Oe) ≤
        2 * (2 * opNorm O) * Real.exp (2 * v * t) * a y := by
      intro z _
      have hzy : z.1 = y := Finset.mem_singleton.1 z.2
      have hle : ∑ u : Fin (4 ^ q),
          opNorm (Oe * onSitePauli ((Finset.singleton_subset_iff.mpr hy) z.2) u -
            onSitePauli ((Finset.singleton_subset_iff.mpr hy) z.2) u * Oe) ≤
          ∑ _u : Fin (4 ^ q), 2 * (2 * opNorm O) * Real.exp (2 * v * t) * a y := by
        refine Finset.sum_le_sum fun u _ => ?_
        have h := hevolved z.1 ((Finset.singleton_subset_iff.mpr hy) z.2) u
        have hay : a z.1 = a y := congrArg a hzy
        rw [hay] at h
        exact h
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
      have h4 : (0 : ℝ) < 4 ^ q := by positivity
      calc _ ≤ ((4 : ℝ) ^ q)⁻¹ * (((4 ^ q : ℕ) : ℝ) *
            (2 * (2 * opNorm O) * Real.exp (2 * v * t) * a y)) := by gcongr
        _ = _ := by push_cast; field_simp
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_attach, Finset.card_singleton, one_smul] at hsum
    have hbound0 : 0 ≤ 2 * (2 * opNorm O) * Real.exp (2 * v * t) * a y := by
      have := ha0 y
      positivity
    calc _ ≤ 2 * 1 * (2 * (2 * opNorm O) * Real.exp (2 * v * t) * a y) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hWn zero_le_two) hsum
            (Finset.sum_nonneg fun z _ => mul_nonneg (by positivity)
              (Finset.sum_nonneg fun u _ => norm_nonneg _)) (by norm_num)
      _ = 8 * opNorm O * Real.exp (2 * v * t) * a y := by ring
  have hlim : Filter.Tendsto (fun ε : ℝ => 8 * opNorm O * Real.exp (2 * v * t) *
      (ε + ∑ x ∈ X, Real.exp (-(c_sh / 4) * (l1Dist x y : ℝ)))) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (8 * opNorm O * Real.exp (2 * v * t) *
        (0 + ∑ x ∈ X, Real.exp (-(c_sh / 4) * (l1Dist x y : ℝ))))) := by
    refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact (Continuous.tendsto (by fun_prop) 0)
  have hfinal := ge_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin hkey)
  refine hfinal.trans (le_of_eq ?_)
  rw [zero_add, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Real.exp_add]
  congr 1
  ring

end QuantumThermalization
