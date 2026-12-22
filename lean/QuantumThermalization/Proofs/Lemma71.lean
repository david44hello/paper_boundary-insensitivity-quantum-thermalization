-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Core.FactPackages
import QuantumThermalization.Proofs.LatticeCore
import QuantumThermalization.Proofs.SpinAlgebraProps
import QuantumThermalization.Proofs.GibbsBounds
import QuantumThermalization.Proofs.MatrixTraceProps
import QuantumThermalization.Proofs.SitewiseWiring
import QuantumThermalization.Proofs.SuperOpNorms
import QuantumThermalization.Proofs.SemigroupDuhamel

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Lemma 7.1 (Regional relaxation and Poisson integral)

Proves both parts of Lemma 7.1 from Proposition 6.3 (preliminary polylog `L²` LSI),
`SemigroupDuhamel` (`scaleIncidentInteraction`, `evolveHeis_full_cut`, `renyi2_le_of_opNorm_le`,
`trNorm_sq_le_exp_renyi2_sub_one`), and `CDL.cdl_lem_2_1_single`.
-/

@[expose] public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

section HelperBounds

/-- Duality of `opNorm` against quantum states: if `‖Tr(ρ A)‖ ≤ M` for all states `ρ`,
then `opNorm A ≤ 2 * M`. -/
lemma opNorm_le_two_mul_of_trace_state {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hstate : ∀ ρ : Matrix n n ℂ, IsState ρ → ‖(ρ * A).trace‖ ≤ M) :
    opNorm A ≤ 2 * M := by
  have hherm : ∀ H : Matrix n n ℂ, H.IsHermitian →
      (∀ ρ : Matrix n n ℂ, IsState ρ → ‖(ρ * H).trace‖ ≤ M) → opNorm H ≤ M := by
    intro H hH hHst
    let U : Matrix n n ℂ := hH.eigenvectorUnitary
    have hUhU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    have hspec : H = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
        using hH.spectral_theorem
    have hev : ∀ i : n, ‖(hH.eigenvalues i : ℂ)‖ ≤ M := fun i => by
      let D_i : Matrix n n ℂ := Matrix.diagonal fun k => if k = i then (1 : ℂ) else 0
      let ρ_i : Matrix n n ℂ := U * D_i * Uᴴ
      have hDi_psd : D_i.PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]; intro k; split_ifs <;> simp
      have hρi_psd : ρ_i.PosSemidef := by
        simpa [ρ_i, Matrix.mul_assoc] using hDi_psd.mul_mul_conjTranspose_same U
      have hρi_tr : ρ_i.trace = 1 := by
        dsimp only [ρ_i]
        rw [Matrix.trace_mul_cycle, hUhU, Matrix.one_mul, Matrix.trace_diagonal]
        simp [D_i]
      have htr_val : (ρ_i * H).trace = (hH.eigenvalues i : ℂ) := by
        dsimp only [ρ_i]
        conv_lhs => rw [hspec]
        calc (U * D_i * Uᴴ * (U * Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ)) * Uᴴ)).trace
            = (U * (D_i * Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ))) * Uᴴ).trace := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc Uᴴ U, hUhU, Matrix.one_mul]
          _ = (D_i * Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ))).trace := by
              rw [Matrix.trace_mul_cycle, hUhU, Matrix.one_mul]
          _ = (hH.eigenvalues i : ℂ) := by
              simp [D_i, Matrix.trace, Matrix.diag]
      rw [← htr_val]
      exact hHst ρ_i ⟨hρi_psd, hρi_tr⟩
    have hU1 : opNorm U ≤ 1 := opNorm_eigenvectorUnitary_le hH
    have hUh1 : opNorm Uᴴ ≤ 1 := by rw [opNorm_conjTranspose]; exact hU1
    have hdiag_le : opNorm (Matrix.diagonal fun i => (hH.eigenvalues i : ℂ)) ≤ M :=
      opNorm_diagonal_le _ M hM hev
    rw [hspec]
    calc opNorm (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ)
        ≤ opNorm (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))) * opNorm Uᴴ := opNorm_mul_le _ _
      _ ≤ (opNorm U * opNorm (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)))) * opNorm Uᴴ :=
          mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _)
      _ ≤ (1 * M) * 1 :=
          mul_le_mul (mul_le_mul hU1 hdiag_le (opNorm_nonneg _) zero_le_one) hUh1
            (opNorm_nonneg _) (by linarith)
      _ = M := by ring
  let A₁ : Matrix n n ℂ := ((1 / 2 : ℂ)) • (A + Aᴴ)
  let A₂ : Matrix n n ℂ := (-(Complex.I / 2)) • (A - Aᴴ)
  have hA_eq : A = A₁ + Complex.I • A₂ := by
    ext i j; dsimp only [A₁, A₂]; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (1 / 2 : ℂ) * (A i j - Aᴴ i j) * hI2
  have hA₁_h : A₁.IsHermitian := by
    change (((1 / 2 : ℂ)) • (A + Aᴴ))ᴴ = ((1 / 2 : ℂ)) • (A + Aᴴ)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
      add_comm]
    have h12 : star ((1 / 2 : ℂ)) = (1 / 2 : ℂ) := by norm_num
    rw [h12]
  have hA₂_h : A₂.IsHermitian := by
    change ((-(Complex.I / 2)) • (A - Aᴴ))ᴴ = (-(Complex.I / 2)) • (A - Aᴴ)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    have hsc : star (-(Complex.I / 2)) = Complex.I / 2 := by simp; ring
    rw [hsc]; ext i j; simp; ring
  have hstar_tr : ∀ ρ : Matrix n n ℂ, IsState ρ → (ρ * Aᴴ).trace = star (ρ * A).trace := fun ρ hρ => by
    have h1 : ((ρ * A)ᴴ).trace = star (ρ * A).trace := by
      simp [Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply]
    rw [← h1, Matrix.conjTranspose_mul, hρ.1.isHermitian.eq, Matrix.trace_mul_comm]
  have hA₁_bd : opNorm A₁ ≤ M := hherm A₁ hA₁_h fun ρ hρ => by
    have htr : (ρ * A₁).trace = ((1 / 2 : ℂ)) * ((ρ * A).trace + star (ρ * A).trace) := by
      dsimp only [A₁]; rw [Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add,
        hstar_tr ρ hρ]; rfl
    rw [htr, norm_mul]
    have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h12]
    calc (1 / 2 : ℝ) * ‖(ρ * A).trace + star (ρ * A).trace‖
        ≤ (1 / 2 : ℝ) * (‖(ρ * A).trace‖ + ‖star (ρ * A).trace‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ = ‖(ρ * A).trace‖ := by rw [norm_star]; ring
      _ ≤ M := hstate ρ hρ
  have hA₂_bd : opNorm A₂ ≤ M := hherm A₂ hA₂_h fun ρ hρ => by
    have htr : (ρ * A₂).trace = (-(Complex.I / 2)) * ((ρ * A).trace - star (ρ * A).trace) := by
      dsimp only [A₂]; rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub,
        hstar_tr ρ hρ]; rfl
    rw [htr, norm_mul]
    have h12 : ‖-(Complex.I / 2)‖ = 1 / 2 := by simp [norm_neg, norm_div]
    rw [h12]
    calc (1 / 2 : ℝ) * ‖(ρ * A).trace - star (ρ * A).trace‖
        ≤ (1 / 2 : ℝ) * (‖(ρ * A).trace‖ + ‖star (ρ * A).trace‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
      _ = ‖(ρ * A).trace‖ := by rw [norm_star]; ring
      _ ≤ M := hstate ρ hρ
  rw [hA_eq]
  calc opNorm (A₁ + Complex.I • A₂)
      ≤ opNorm A₁ + opNorm (Complex.I • A₂) := opNorm_add_le _ _
    _ = opNorm A₁ + opNorm A₂ := by rw [opNorm_smul Complex.I A₂, Complex.norm_I, one_mul]
    _ ≤ 2 * M := by linarith

/-- Isometric lower bound `opNorm A ≤ opNorm (embedOp h A)`. -/
lemma opNorm_le_opNorm_embedOp {d q : ℕ} {X Λ : Finset (Site d)} (h : X ⊆ Λ) (A : Op d q X) :
    opNorm A ≤ opNorm (embedOp h A) := by
  let c₀ : Config d q (Λ \ X) := fun _ => ⟨0, by positivity⟩
  unfold opNorm
  rw [Matrix.cstar_norm_def, Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  let w : EuclideanSpace ℂ (Config d q Λ) :=
    WithLp.toLp 2 fun f =>
      if ∀ (i : Λ) (hi : i.1 ∉ X), f i = c₀ ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩ then
        v.ofLp (fun x => f ⟨x.1, h x.2⟩)
      else 0
  let e : Config d q X × Config d q (Λ \ X) ≃ Config d q Λ :=
    { toFun := fun p => mergeConfig p.1 p.2
      invFun := fun f => (fun x => f ⟨x.1, h x.2⟩, fun y => f ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)
      left_inv := fun ⟨a, c⟩ => by
        ext x
        · simp [mergeConfig, x.2]
        · have hx : x.1 ∉ X := (Finset.mem_sdiff.mp x.2).2; simp [mergeConfig, hx]
      right_inv := fun f => by funext i; dsimp only [mergeConfig]; split_ifs <;> rfl }
  have hw_eval : ∀ (a : Config d q X) (c : Config d q (Λ \ X)),
      w.ofLp (e (a, c)) = if c = c₀ then v.ofLp a else 0 := fun a c => by
    dsimp only [w, e, Equiv.coe_fn_mk]
    have hiff : (∀ (i : Λ) (hi : i.1 ∉ X),
        mergeConfig a c i = c₀ ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩) ↔ c = c₀ := by
      constructor
      · intro hall; funext y
        have hy := hall ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩ (Finset.mem_sdiff.mp y.2).2
        simpa [mergeConfig, (Finset.mem_sdiff.mp y.2).2] using hy
      · rintro rfl i hi; simp [mergeConfig, hi]
    by_cases hc : c = c₀
    · rw [if_pos (hiff.mpr hc), if_pos hc]
      have hmerge : (fun x : X => mergeConfig a c ⟨x.1, h x.2⟩) = a :=
        funext fun x => by simp [mergeConfig, x.2]
      rw [hmerge]
    · rw [if_neg (fun h' => hc (hiff.mp h')), if_neg hc]
  have hw_norm : ‖w‖ = ‖v‖ := by
    have hsq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp e, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_eq_single c₀]
      · simp [hw_eval]
      · intro c _ hc; simp [hw_eval, hc]
      · intro hm; exact absurd (Finset.mem_univ c₀) hm
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hle := ContinuousLinearMap.le_opNorm
    (Matrix.toEuclideanCLM (n := Config d q Λ) (𝕜 := ℂ) (embedOp h A)) w
  rw [hw_norm] at hle
  have hAv_le : ‖(Matrix.toEuclideanCLM (n := Config d q X) (𝕜 := ℂ) A) v‖ ≤
      ‖(Matrix.toEuclideanCLM (n := Config d q Λ) (𝕜 := ℂ) (embedOp h A)) w‖ := by
    have hsq : ‖(Matrix.toEuclideanCLM (n := Config d q X) (𝕜 := ℂ) A) v‖ ^ 2 ≤
        ‖(Matrix.toEuclideanCLM (n := Config d q Λ) (𝕜 := ℂ) (embedOp h A)) w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp e, Fintype.sum_prod_type]
      apply Finset.sum_le_sum; intro a _
      have hcoord : ((Matrix.toEuclideanCLM (n := Config d q Λ) (𝕜 := ℂ) (embedOp h A)) w).ofLp (e (a, c₀)) =
          ((Matrix.toEuclideanCLM (n := Config d q X) (𝕜 := ℂ) A) v).ofLp a := by
        change ∑ b : Config d q Λ, embedOp h A (mergeConfig a c₀) b * w.ofLp b =
          ∑ x : Config d q X, A a x * v.ofLp x
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.sum_eq_single c₀]
        · rw [hw_eval x c₀, if_pos rfl]
          simp only [e, Equiv.coe_fn_mk, embedOp, Matrix.of_apply]
          have hout : ∀ i : Λ, i.1 ∉ X → mergeConfig a c₀ i = mergeConfig x c₀ i := fun i hi => by
            simp [mergeConfig, hi]
          rw [if_pos hout]
          congr 1; congr 1 <;> funext y <;> simp [mergeConfig, y.2]
        · intro c _ hc; rw [hw_eval x c, if_neg hc, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ c₀) hm
      rw [← hcoord]
      exact Finset.single_le_sum
        (f := fun c : Config d q (Λ \ X) =>
          ‖((Matrix.toEuclideanCLM (n := Config d q Λ) (𝕜 := ℂ) (embedOp h A)) w).ofLp (e (a, c))‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ c₀)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  exact le_trans hAv_le hle

lemma homEnt_eq_relEnt_of_hsNorm_one {n : Type*} [Fintype n] [DecidableEq n]
    {σ Y : Matrix n n ℂ} (hY : hsNorm Y = 1) :
    homEnt σ Y = relEnt (Y * Y) σ := by
  unfold homEnt relEnt
  rw [hY, ite_eq_right_iff.mpr (by norm_num)]
  dsimp only
  rw [one_pow, Complex.ofReal_one, inv_one, one_smul]

/-- Elementary bound: for any `k ≥ 0`, `∃ K > 0, ∀ t ≥ 1, (1 + log t) ^ k ≤ K * t ^ (1/4)`. -/
lemma one_add_log_rpow_le_rpow_quarter (k : ℝ) (hk : 0 ≤ k) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 1 ≤ t → (1 + Real.log t) ^ k ≤ K * t ^ (1 / 4 : ℝ) := by
  by_cases hk0 : k = 0
  · subst hk0; refine ⟨1, zero_lt_one, fun t ht => ?_⟩
    rw [Real.rpow_zero, one_mul]; exact Real.one_le_rpow ht (by norm_num)
  have hkpos : 0 < k := lt_of_le_of_ne hk (Ne.symm hk0)
  let α : ℝ := 1 / (4 * k)
  have hα : 0 < α := by positivity
  refine ⟨(1 + α⁻¹) ^ k, by positivity, fun t ht => ?_⟩
  have hlog : Real.log t ≤ α⁻¹ * t ^ α := by
    have htα : 0 < t ^ α := Real.rpow_pos_of_pos (by linarith) α
    have h1 := Real.log_le_sub_one_of_pos htα
    rw [Real.log_rpow (by linarith)] at h1
    rw [inv_mul_eq_div, le_div_iff₀ hα]; linarith
  have h1t : 1 ≤ t ^ α := Real.one_le_rpow ht hα.le
  have hsum : 1 + Real.log t ≤ (1 + α⁻¹) * t ^ α := by nlinarith
  calc (1 + Real.log t) ^ k
      ≤ ((1 + α⁻¹) * t ^ α) ^ k := Real.rpow_le_rpow (by linarith [Real.log_nonneg ht]) hsum hk
    _ = (1 + α⁻¹) ^ k * (t ^ α) ^ k := Real.mul_rpow (by positivity) (by positivity)
    _ = (1 + α⁻¹) ^ k * t ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_mul (by linarith)]
        congr 2; dsimp only [α]; field_simp

/-- Elementary stretched-exponential decay vs `(1 + t)^m`: for `c > 0`, `θ > 0`, `m : ℕ`,
`∃ K > 0, ∀ t ≥ 0, (1 + t)^m * exp(-c * t^θ) ≤ K`. -/
lemma poly_mul_exp_neg_rpow_le (m : ℕ) {c θ : ℝ} (hc : 0 < c) (hθ0 : 0 < θ) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 ≤ t → (1 + t) ^ m * Real.exp (-c * t ^ θ) ≤ K := by
  let N : ℕ := max m (Nat.ceil ((m : ℝ) / θ) + 1)
  have hN_pos : 0 < N := lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _)
  have hmN : m ≤ N := le_max_left _ _
  have hNθ : (m : ℝ) ≤ (N : ℝ) * θ := by
    have h1 : (m : ℝ) / θ ≤ (Nat.ceil ((m : ℝ) / θ) : ℝ) := Nat.le_ceil _
    have h2 : (m : ℝ) ≤ (Nat.ceil ((m : ℝ) / θ) : ℝ) * θ := (div_le_iff₀ hθ0).mp h1
    have h3 : (Nat.ceil ((m : ℝ) / θ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) (le_max_right m _)
    nlinarith
  let α : ℝ := c / (N : ℝ)
  have hα : 0 < α := by positivity
  refine ⟨(2 * (1 + α⁻¹)) ^ N, by positivity, fun t ht => ?_⟩
  have h1 : 1 + t ^ θ ≤ (1 + α⁻¹) * Real.exp (α * t ^ θ) := by
    have hlin : α * t ^ θ ≤ Real.exp (α * t ^ θ) :=
      le_trans (by linarith) (Real.add_one_le_exp (α * t ^ θ))
    have he1 : 1 ≤ Real.exp (α * t ^ θ) := Real.one_le_exp (by positivity)
    have h2 : t ^ θ ≤ α⁻¹ * Real.exp (α * t ^ θ) := by
      rw [inv_mul_eq_div, le_div_iff₀ hα]; linarith
    nlinarith
  have hpow_le : (1 + t) ^ m ≤ 2 ^ N * (1 + t ^ θ) ^ N := by
    by_cases ht1 : t ≤ 1
    · calc (1 + t) ^ m ≤ 2 ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
        _ ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hmN
        _ ≤ 2 ^ N * (1 + t ^ θ) ^ N := le_mul_of_one_le_right (by positivity)
            (one_le_pow₀ (by linarith [Real.rpow_nonneg ht θ]))
    · push Not at ht1
      have ht_le : (1 + t) ^ m ≤ (2 * t) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      rw [mul_pow] at ht_le
      have htm : t ^ m ≤ (t ^ θ) ^ N := by
        rw [← Real.rpow_natCast t m, ← Real.rpow_natCast (t ^ θ) N, ← Real.rpow_mul (by linarith)]
        exact Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
      have htm2 : (t ^ θ) ^ N ≤ (1 + t ^ θ) ^ N :=
        pow_le_pow_left₀ (Real.rpow_nonneg ht θ) (by linarith) N
      calc (1 + t) ^ m ≤ 2 ^ m * t ^ m := ht_le
        _ ≤ 2 ^ N * (1 + t ^ θ) ^ N :=
            mul_le_mul (pow_le_pow_right₀ (by norm_num) hmN) (le_trans htm htm2)
              (by positivity) (by positivity)
  have hexp_pow : (Real.exp (α * t ^ θ)) ^ N * Real.exp (-c * t ^ θ) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have harg : (N : ℝ) * (α * t ^ θ) + -c * t ^ θ = 0 := by
      dsimp only [α]; field_simp; ring
    rw [harg, Real.exp_zero]
  calc (1 + t) ^ m * Real.exp (-c * t ^ θ)
      ≤ 2 ^ N * (1 + t ^ θ) ^ N * Real.exp (-c * t ^ θ) :=
        mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
    _ ≤ 2 ^ N * ((1 + α⁻¹) * Real.exp (α * t ^ θ)) ^ N * Real.exp (-c * t ^ θ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 N) (by positivity))
          (Real.exp_pos _).le
    _ = (2 * (1 + α⁻¹)) ^ N * ((Real.exp (α * t ^ θ)) ^ N * Real.exp (-c * t ^ θ)) := by
        rw [mul_pow, mul_pow]; ring
    _ = (2 * (1 + α⁻¹)) ^ N := by rw [hexp_pow, mul_one]

/-- `fun t => ((1 + t) ^ 2)⁻¹` is integrable on `Set.Ici 0` with integral `≤ 1`. -/
lemma integrableOn_inv_one_add_sq_Ici :
    MeasureTheory.IntegrableOn (fun t : ℝ => ((1 + t) ^ 2)⁻¹) (Set.Ici (0 : ℝ)) ∧
    ∫ t in Set.Ici (0 : ℝ), ((1 + t) ^ 2)⁻¹ ≤ 1 := by
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => -((1 + x)⁻¹)) (((1 + t) ^ 2)⁻¹) t := fun t ht => by
    have hne : 1 + t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
    have h2 := h1.inv hne
    have h3 := h2.neg
    have heq : -(-1 / (1 + t) ^ 2) = ((1 + t) ^ 2)⁻¹ := by field_simp
    rw [heq] at h3
    exact h3
  have htend : Filter.Tendsto (fun x : ℝ => -((1 + x)⁻¹)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ => 1 + x) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left Filter.atTop 1 Filter.tendsto_id
    have h2 : Filter.Tendsto (fun x : ℝ => (1 + x)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp h1
    simpa using h2.neg
  have hcont : ContinuousWithinAt (fun x : ℝ => -((1 + x)⁻¹)) (Set.Ici (0 : ℝ)) 0 :=
    (hderiv 0 (le_rfl : (0 : ℝ) ∈ Set.Ici (0 : ℝ))).continuousAt.continuousWithinAt
  have hint_ioi : MeasureTheory.IntegrableOn (fun t : ℝ => ((1 + t) ^ 2)⁻¹) (Set.Ioi (0 : ℝ)) :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg hcont
      (fun t ht => hderiv t (le_of_lt ht))
      (fun t _ => by positivity) htend
  have hint_ici : MeasureTheory.IntegrableOn (fun t : ℝ => ((1 + t) ^ 2)⁻¹) (Set.Ici (0 : ℝ)) :=
    hint_ioi.congr_set_ae MeasureTheory.Ioi_ae_eq_Ici.symm
  refine ⟨hint_ici, ?_⟩
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont
    (fun t ht => hderiv t (le_of_lt ht)) hint_ioi htend
  rw [hval]; norm_num

end HelperBounds

section Lemma71Main

set_option maxHeartbeats 600000 in
/-- Part (a) of Lemma 7.1 (Regional relaxation) from Proposition 6.3. -/
theorem lem_7_1_part_a_from_prop63 {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (LR : PropagationFacts d q r₀ J) (FA : HyperbolicFourierFacts)
    (CDL : SamplerFacts d q r₀ J)
    (hProp63_part2 : ∃ C' k' : ℝ, 0 < C' ∧ 0 ≤ k' ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
        ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          let D := partialInsertionHam I Λ y s
          ∀ (Y : Op d q Λ), Y.IsHermitian →
            homEnt (gibbsState D) Y ≤
              C' * (1 + Real.log (2 * (Λ.card : ℝ))) ^ k' * ckgDirichlet D Y) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
        ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          let D := partialInsertionHam I Λ y s
          let σ := gibbsState D
          ∀ (x : Site d) (_hx : x ∈ Λ) (r : ℕ) (O : Op d q (ball Λ x r)) (t : ℝ),
            C * (1 + (r : ℝ)) ≤ t →
            let Oe := embedOp (Finset.filter_subset _ _) O
            let centered := Oe - (σ * Oe).trace • (1 : Op d q Λ)
            opNorm (evolveHeis D t centered) ≤ C * Real.exp (-c * Real.sqrt t) * opNorm O := by
  obtain ⟨C_lsi, k_lsi, hC_lsi, hk_lsi, hlsi⟩ := hProp63_part2
  obtain ⟨C_cut, v_cut, c_cut, hC_cut, hv_cut, hc_cut, hcut⟩ := evolveHeis_full_cut LR FA CDL
  by_cases htriv : True
  swap
  · exact absurd trivial htriv
  · let K_r : ℝ := max 1 (2 * v_cut / c_cut + 2)
    have hKr_ge1 : 1 ≤ K_r := le_max_left _ _
    have hKr_vc : 2 * v_cut / c_cut + 2 ≤ K_r := le_max_right _ _
    -- Volume constant for `B = nbhd Λ (ball Λ x r) R_ball` when `r + 1 ≤ t` and `R_ball = ceil(K_r * t)`:
    -- `r + R_ball ≤ t + K_r * t + 1 ≤ (K_r + 2) * (1 + t)`, so `2*(r+R_ball)+1 ≤ (2*K_r + 5) * (1 + t)`!
    let A_vol : ℝ := (2 * K_r + 5) ^ d
    have hAvol_pos : 0 < A_vol := by positivity
    -- Bound `(1 + log(2 * |B|))^k_lsi ≤ K_C₂ * t^(1/4)` for all `t ≥ 1`!
    obtain ⟨K_q, hKq_pos, hKq⟩ := one_add_log_rpow_le_rpow_quarter k_lsi hk_lsi
    let M_log : ℝ := 1 + Real.log (2 * A_vol) + (d : ℝ)
    have hMlog_ge1 : 1 ≤ M_log := by
      have h1 : 1 ≤ 2 * A_vol := by
        have : 1 ≤ A_vol := one_le_pow₀ (by linarith)
        linarith
      have hlog_nn : 0 ≤ Real.log (2 * A_vol) := Real.log_nonneg h1
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      linarith
    let K_C₂ : ℝ := C_lsi * M_log ^ k_lsi * K_q * (2 : ℝ) ^ (1 / 4 : ℝ)
    have hKC₂_pos : 0 < K_C₂ := by positivity
    let c_rate : ℝ := min (1 / K_C₂) (c_cut / 2)
    have hc_rate : 0 < c_rate := by positivity
    -- Absorb `(1 + t)^d * exp(-c_rate * √t)` and `(1 + t)^(d+1) * exp(-c_cut * t)`!
    obtain ⟨K_vol_abs, hKva_pos, hKva⟩ := poly_mul_exp_neg_rpow_le d (c := c_rate) (θ := 1 / 2) hc_rate (by norm_num)
    obtain ⟨K_cut_abs, hKca_pos, hKca⟩ := poly_mul_exp_neg_rpow_le (d + 1) (c := c_cut / 2) (θ := 1) (by positivity) zero_lt_one
    let C_vol_lin : ℝ := ((q : ℝ) * Real.log 2 + 2 * max 0 J) * A_vol
    have hCvl_nn : 0 ≤ C_vol_lin := by
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      positivity
    let M_ren : ℝ := C_vol_lin * K_vol_abs
    let T_ren : ℝ := max 1 (((Real.log (max 1 M_ren) + 1) / c_rate) ^ 2 + 1)
    let C_cut_eff : ℝ := C_cut * (3 : ℝ) ^ d * K_cut_abs
    let C_out : ℝ := max T_ren (4 * (C_cut_eff + Real.sqrt (2 * (M_ren + 1))))
    let c_out : ℝ := c_rate / 2
    refine ⟨C_out, c_out, lt_of_lt_of_le (by positivity) (le_max_left _ _), by positivity, ?_⟩
    intro I Λ hFam y hy s hs D σ x hx r O t ht_ge Oe centered
    have hD_herm : D.IsHermitian := partialInsertionHam_isHermitian I Λ y s
    have hT_ge1 : 1 ≤ T_ren := le_max_left _ _
    have hCout_geT : T_ren ≤ C_out := le_max_left _ _
    have ht_geT : T_ren ≤ t := by
      have h1r : (1 : ℝ) ≤ 1 + (r : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) r]
      nlinarith
    have ht_ge1 : 1 ≤ t := le_trans hT_ge1 ht_geT
    have hr_le_t : (r : ℝ) ≤ t := by
      have h1 : 1 ≤ C_out := le_trans hT_ge1 hCout_geT
      nlinarith
    have hI_J : 0 ≤ J := I.hJ
    -- Realize `D = inducedHam I' Λ` via `scaleIncidentInteraction`!
    let I' := scaleIncidentInteraction I y s hs
    have hD_eq : D = inducedHam I' Λ := (inducedHam_scaleIncidentInteraction I Λ y s hs).symm
    let X : Finset (Site d) := ball Λ x r
    have hX_sub : X ⊆ Λ := Finset.filter_subset _ _
    have hxX : x ∈ X := Finset.mem_filter.mpr ⟨hx, by simp [l1Dist]⟩
    let R_ball : ℕ := Nat.ceil (K_r * t)
    let B : Finset (Site d) := nbhd Λ X R_ball
    have hB_sub : B ⊆ Λ := Finset.filter_subset _ _
    have hXB : X ⊆ B := fun z hz => Finset.mem_filter.mpr ⟨hX_sub hz, ⟨z, hz, by simp [l1Dist]⟩⟩
    have hxB : x ∈ B := hXB hxX
    have hB_ne : B.Nonempty := ⟨x, hxB⟩
    have hFamB : Fam.mem I B := Fam.closed_subregion I Λ B hFam hB_sub hB_ne
    let D_B : Op d q B := inducedHam I' B
    have hDB_herm : D_B.IsHermitian := inducedHam_isHermitian I' B
    have hDB_eq_part : D_B = partialInsertionHam I B y s :=
      inducedHam_scaleIncidentInteraction I B y s hs
    -- Bound `|B| ≤ A_vol * (1 + t)^d`!
    have hB_in_ball : B ⊆ ball Λ x (r + R_ball) := by
      intro z hz
      obtain ⟨hzΛ, w, hwX, hzw⟩ := Finset.mem_filter.mp hz
      have hxw : l1Dist x w ≤ r := (Finset.mem_filter.mp hwX).2
      have htri := (proof_core_lattice_and_coloring.1 d x w z).2.2.1
      exact Finset.mem_filter.mpr ⟨hzΛ, by omega⟩
    have hB_card : (B.card : ℝ) ≤ A_vol * (1 + t) ^ d := by
      have hc1 : B.card ≤ (2 * (r + R_ball) + 1) ^ d :=
        le_trans (Finset.card_le_card hB_in_ball) (proof_core_lattice_and_coloring.2.2.1 d Λ x (r + R_ball))
      have hRb_le : (R_ball : ℝ) ≤ K_r * t + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hlin : (2 * ((r : ℝ) + (R_ball : ℝ)) + 1) ≤ (2 * K_r + 5) * (1 + t) := by
        nlinarith [hr_le_t, hRb_le, hKr_ge1, ht_ge1]
      calc (B.card : ℝ) ≤ ((2 * (r + R_ball) + 1 : ℕ) : ℝ) ^ d := by exact_mod_cast hc1
        _ = (2 * ((r : ℝ) + (R_ball : ℝ)) + 1) ^ d := by push_cast; rfl
        _ ≤ ((2 * K_r + 5) * (1 + t)) ^ d := pow_le_pow_left₀ (by positivity) hlin d
        _ = A_vol * (1 + t) ^ d := by rw [mul_pow]
    -- `L²` LSI on `B` from `hProp63_part2`!
    let C₂ : ℝ := C_lsi * (1 + Real.log (2 * (B.card : ℝ))) ^ k_lsi
    have hB_card1 : (1 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hB_ne.card_pos
    have hC₂_pos : 0 < C₂ := by
      have hlog : 0 ≤ Real.log (2 * (B.card : ℝ)) := Real.log_nonneg (by linarith)
      positivity
    have hLSI_B : ∀ Y : Op d q B, Y.IsHermitian → hsNorm Y = 1 →
        relEnt (Y * Y) (gibbsState D_B) ≤ C₂ * ckgDirichlet D_B Y := by
      intro Y hY hYn
      rw [← homEnt_eq_relEnt_of_hsNorm_one hYn]
      by_cases hyB : y ∈ B
      · rw [hDB_eq_part]
        exact hlsi I B hFamB y hyB s hs Y hY
      · have hDB_ind : D_B = partialInsertionHam I B x 1 := by
          rw [hDB_eq_part, partialInsertionHam_eq_inducedHam_of_notMem I hyB s]
          unfold partialInsertionHam; simp
        rw [hDB_ind]
        exact hlsi I B hFamB x hxB 1 ⟨zero_le_one, le_rfl⟩ Y hY
    -- Upper bound `C₂ ≤ K_C₂ * t ^ (1/4)` -> `2 * t / C₂ ≥ 2 * c_rate * √t`!
    have hC₂_le : C₂ ≤ K_C₂ * t ^ (1 / 4 : ℝ) := by
      have hlog_B : 1 + Real.log (2 * (B.card : ℝ)) ≤ M_log * (1 + Real.log (1 + t)) := by
        have h1 : Real.log (2 * (B.card : ℝ)) ≤ Real.log (2 * A_vol * (1 + t) ^ d) :=
          Real.log_le_log (by positivity) (by linarith)
        have h2 : Real.log (2 * A_vol * (1 + t) ^ d) = Real.log (2 * A_vol) + (d : ℝ) * Real.log (1 + t) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        rw [h2] at h1
        have hlog1t : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
        have hlog2A : 0 ≤ Real.log (2 * A_vol) := Real.log_nonneg (by
          have : 1 ≤ A_vol := one_le_pow₀ (by linarith); linarith)
        have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        dsimp only [M_log]; nlinarith
      have h1t_le : (1 + t) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ) := by
        rw [← Real.mul_rpow (by positivity) (by linarith)]
        exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      calc C₂ = C_lsi * (1 + Real.log (2 * (B.card : ℝ))) ^ k_lsi := rfl
        _ ≤ C_lsi * (M_log * (1 + Real.log (1 + t))) ^ k_lsi :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * (B.card : ℝ))])
                hlog_B hk_lsi) hC_lsi.le
        _ = C_lsi * M_log ^ k_lsi * (1 + Real.log (1 + t)) ^ k_lsi := by
            rw [Real.mul_rpow (by linarith) (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + t)])]; ring
        _ ≤ C_lsi * M_log ^ k_lsi * (K_q * (1 + t) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hKq (1 + t) (by linarith)) (by positivity)
        _ ≤ C_lsi * M_log ^ k_lsi * (K_q * ((2 : ℝ) ^ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1t_le hKq_pos.le) (by positivity)
        _ = K_C₂ * t ^ (1 / 4 : ℝ) := by dsimp only [K_C₂]; ring
    have hrate_ge : 2 * c_rate * Real.sqrt t ≤ 2 * t / C₂ := by
      have hc1 : c_rate ≤ 1 / K_C₂ := min_le_left _ _
      have hsq : Real.sqrt t * t ^ (1 / 4 : ℝ) ≤ t := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith)]
        have h34 : (1 / 2 : ℝ) + (1 / 4 : ℝ) ≤ 1 := by norm_num
        calc t ^ ((1 / 2 : ℝ) + (1 / 4 : ℝ)) ≤ t ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le ht_ge1 h34
          _ = t := Real.rpow_one t
      rw [le_div_iff₀ hC₂_pos]
      calc 2 * c_rate * Real.sqrt t * C₂
          ≤ 2 * (1 / K_C₂) * Real.sqrt t * (K_C₂ * t ^ (1 / 4 : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc1 (by norm_num)) (Real.sqrt_nonneg _))
              hC₂_le hC₂_pos.le (by positivity)
        _ = 2 * (Real.sqrt t * t ^ (1 / 4 : ℝ)) := by field_simp
        _ ≤ 2 * t := by linarith
    -- Bound 1: Ball cut error `opNorm (evolveHeis D t Oe - embedOp hB_sub (evolveHeis D_B t (embedOp hXB O)))`
    have hball_cut : opNorm (evolveHeis D t Oe - embedOp hB_sub (evolveHeis D_B t (embedOp hXB O))) ≤
        C_cut_eff * Real.exp (-c_out * Real.sqrt t) * opNorm O := by
      have h1 := hcut I' Λ X hX_sub R_ball O t (by linarith)
      rw [← hD_eq] at h1
      have hX_card : (X.card : ℝ) ≤ (3 : ℝ) ^ d * (1 + t) ^ d := by
        have hc := proof_core_lattice_and_coloring.2.2.1 d Λ x r
        have hlin : (2 * (r : ℝ) + 1) ≤ 3 * (1 + t) := by linarith [hr_le_t]
        calc (X.card : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) ^ d := by exact_mod_cast hc
          _ = (2 * (r : ℝ) + 1) ^ d := by push_cast; rfl
          _ ≤ (3 * (1 + t)) ^ d := pow_le_pow_left₀ (by positivity) hlin d
          _ = (3 : ℝ) ^ d * (1 + t) ^ d := mul_pow _ _ _
      have hexp_cut : Real.exp (v_cut * t - c_cut * (R_ball : ℝ)) ≤
          Real.exp (-(c_cut / 2) * t) * Real.exp (-c_out * Real.sqrt t) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have hRb_ge : K_r * t ≤ (R_ball : ℝ) := Nat.le_ceil _
        have h1 : 2 * v_cut + 2 * c_cut ≤ c_cut * K_r := by
          have := mul_le_mul_of_nonneg_left hKr_vc hc_cut.le
          have hcancel : c_cut * (2 * v_cut / c_cut + 2) = 2 * v_cut + 2 * c_cut := by field_simp
          linarith
        have hsq_le : Real.sqrt t ≤ t := by
          have : Real.sqrt t ≤ Real.sqrt (t * t) := Real.sqrt_le_sqrt (by nlinarith)
          rwa [Real.sqrt_mul_self (by linarith)] at this
        have hc_out_le : c_out ≤ c_cut / 4 := by
          dsimp only [c_out, c_rate]; linarith [min_le_right (1 / K_C₂) (c_cut / 2)]
        have h1t : (2 * v_cut + 2 * c_cut) * t ≤ c_cut * (R_ball : ℝ) := by
          have hmul1 : (2 * v_cut + 2 * c_cut) * t ≤ (c_cut * K_r) * t :=
            mul_le_mul_of_nonneg_right h1 (by linarith only [ht_ge1])
          have hmul2 : c_cut * (K_r * t) ≤ c_cut * (R_ball : ℝ) :=
            mul_le_mul_of_nonneg_left hRb_ge hc_cut.le
          linarith only [hmul1, hmul2]
        have hco_t : c_out * Real.sqrt t ≤ (c_cut / 4) * t :=
          mul_le_mul hc_out_le hsq_le (Real.sqrt_nonneg _) (by linarith only [hc_cut])
        have hvt_nn : 0 ≤ v_cut * t := mul_nonneg hv_cut.le (by linarith only [ht_ge1])
        have hct_nn : 0 ≤ c_cut * t := mul_nonneg hc_cut.le (by linarith only [ht_ge1])
        linarith only [h1t, hco_t, hvt_nn, hct_nn]
      have hpoly_cut := hKca t (by linarith)
      rw [Real.rpow_one] at hpoly_cut
      calc opNorm (evolveHeis D t Oe - embedOp hB_sub (evolveHeis D_B t (embedOp hXB O)))
          ≤ C_cut * (X.card : ℝ) * opNorm O * (1 + t) * Real.exp (v_cut * t - c_cut * (R_ball : ℝ)) := h1
        _ ≤ C_cut * ((3 : ℝ) ^ d * (1 + t) ^ d) * opNorm O * (1 + t) *
              (Real.exp (-(c_cut / 2) * t) * Real.exp (-c_out * Real.sqrt t)) := by
            apply mul_le_mul _ hexp_cut (Real.exp_pos _).le
              (mul_nonneg (mul_nonneg (mul_nonneg hC_cut.le (by positivity)) (opNorm_nonneg O)) (by linarith))
            apply mul_le_mul_of_nonneg_right _ (by linarith)
            apply mul_le_mul_of_nonneg_right _ (opNorm_nonneg _)
            exact mul_le_mul_of_nonneg_left hX_card hC_cut.le
        _ = C_cut * (3 : ℝ) ^ d * ((1 + t) ^ (d + 1) * Real.exp (-(c_cut / 2) * t)) *
              Real.exp (-c_out * Real.sqrt t) * opNorm O := by rw [pow_succ]; ring
        _ ≤ C_cut * (3 : ℝ) ^ d * K_cut_abs * Real.exp (-c_out * Real.sqrt t) * opNorm O := by
            apply mul_le_mul_of_nonneg_right _ (opNorm_nonneg _)
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_left hpoly_cut (by positivity)
    -- Bound 2: For ANY state `ρ` on `Λ`, `‖Tr(ρ * evolveHeis D t Oe) - Tr(σ_B * O_B)‖ ≤ err * opNorm O`!
    let σ_B : Op d q B := gibbsState D_B
    let O_B : Op d q B := embedOp hXB O
    have hstate_approx : ∀ ρ : Op d q Λ, IsState ρ →
        ‖(ρ * evolveHeis D t Oe).trace - (σ_B * O_B).trace‖ ≤
          (C_cut_eff + Real.sqrt (2 * (M_ren + 1))) * Real.exp (-c_out * Real.sqrt t) * opNorm O := by
      intro ρ hρ
      let ρ_B : Op d q B := partialTrace (X := B) ρ
      have hρB : IsState ρ_B := partialTrace_isState hB_sub hρ
      have htr_emb : (ρ * embedOp hB_sub (evolveHeis D_B t O_B)).trace =
          (evolveState D_B t ρ_B * O_B).trace := by
        rw [Matrix.trace_mul_comm, ← trace_mul_partialTrace hB_sub (evolveHeis D_B t O_B) ρ,
          Matrix.trace_mul_comm, trace_mul_evolveHeis hDB_herm t ρ_B O_B]
      have hsplit : (ρ * evolveHeis D t Oe).trace - (σ_B * O_B).trace =
          (ρ * (evolveHeis D t Oe - embedOp hB_sub (evolveHeis D_B t O_B))).trace +
          ((evolveState D_B t ρ_B - σ_B) * O_B).trace := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub, htr_emb]; ring
      rw [hsplit]
      -- First piece: ball cut!
      have hpiece1 : ‖(ρ * (evolveHeis D t Oe - embedOp hB_sub (evolveHeis D_B t O_B))).trace‖ ≤
          C_cut_eff * Real.exp (-c_out * Real.sqrt t) * opNorm O := by
        rw [Matrix.trace_mul_comm]
        calc ‖((evolveHeis D t Oe - embedOp hB_sub (evolveHeis D_B t O_B)) * ρ).trace‖
            ≤ opNorm (evolveHeis D t Oe - embedOp hB_sub (evolveHeis D_B t O_B)) * trNorm ρ :=
              norm_trace_mul_le_opNorm_mul_trNorm_herm _ hρ.1.isHermitian
          _ = opNorm (evolveHeis D t Oe - embedOp hB_sub (evolveHeis D_B t O_B)) := by
              rw [trNorm_isState hρ, mul_one]
          _ ≤ C_cut_eff * Real.exp (-c_out * Real.sqrt t) * opNorm O := hball_cut
      -- Second piece: Rényi-2 mixing on `B`!
      have hren_t : renyi2 (evolveState D_B t ρ_B) σ_B ≤ M_ren * Real.exp (-c_rate * Real.sqrt t) := by
        have hcdl := CDL.cdl_lem_2_1_single B D_B C₂ hDB_herm hC₂_pos hLSI_B ρ_B hρB t (by linarith)
        have hren0 := renyi2_le_of_opNorm_le hDB_herm (opNorm_inducedHam_le I' B) hρB
        have hren0_le : renyi2 ρ_B σ_B ≤ C_vol_lin * (1 + t) ^ d := by
          have hJ_le : J ≤ max 0 J := le_max_right 0 J
          calc renyi2 ρ_B σ_B ≤ (q : ℝ) * (B.card : ℝ) * Real.log 2 + 2 * (J * (B.card : ℝ)) := hren0
            _ ≤ ((q : ℝ) * Real.log 2 + 2 * max 0 J) * (B.card : ℝ) := by
                have hB_nn : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _; nlinarith
            _ ≤ ((q : ℝ) * Real.log 2 + 2 * max 0 J) * (A_vol * (1 + t) ^ d) :=
                mul_le_mul_of_nonneg_left hB_card (by
                  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num); positivity)
            _ = C_vol_lin * (1 + t) ^ d := by dsimp only [C_vol_lin]; ring
        have hexp_mon : Real.exp (-2 * t / C₂) ≤ Real.exp (-c_rate * Real.sqrt t) * Real.exp (-c_rate * Real.sqrt t) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
          have : -2 * t / C₂ = -(2 * t / C₂) := by ring
          linarith [hrate_ge]
        have hva := hKva t (by linarith)
        rw [← Real.sqrt_eq_rpow] at hva
        calc renyi2 (evolveState D_B t ρ_B) σ_B
            ≤ Real.exp (-2 * t / C₂) * renyi2 ρ_B σ_B := hcdl
          _ ≤ Real.exp (-2 * t / C₂) * (C_vol_lin * (1 + t) ^ d) :=
              mul_le_mul_of_nonneg_left hren0_le (Real.exp_pos _).le
          _ ≤ (Real.exp (-c_rate * Real.sqrt t) * Real.exp (-c_rate * Real.sqrt t)) *
                (C_vol_lin * (1 + t) ^ d) :=
              mul_le_mul_of_nonneg_right hexp_mon (by positivity)
          _ = C_vol_lin * ((1 + t) ^ d * Real.exp (-c_rate * Real.sqrt t)) *
                Real.exp (-c_rate * Real.sqrt t) := by ring
          _ ≤ C_vol_lin * K_vol_abs * Real.exp (-c_rate * Real.sqrt t) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hva hCvl_nn) (Real.exp_pos _).le
      have hren_le1 : renyi2 (evolveState D_B t ρ_B) σ_B ≤ 1 := by
        have hT2 : ((Real.log (max 1 M_ren) + 1) / c_rate) ^ 2 ≤ t := by
          have : ((Real.log (max 1 M_ren) + 1) / c_rate) ^ 2 + 1 ≤ T_ren := le_max_right _ _
          linarith
        have hsq_ge : (Real.log (max 1 M_ren) + 1) / c_rate ≤ Real.sqrt t := by
          have hnn : 0 ≤ (Real.log (max 1 M_ren) + 1) / c_rate := by
            have hlog_nn : 0 ≤ Real.log (max 1 M_ren) := Real.log_nonneg (le_max_left _ _)
            positivity
          calc (Real.log (max 1 M_ren) + 1) / c_rate
              = Real.sqrt (((Real.log (max 1 M_ren) + 1) / c_rate) ^ 2) := (Real.sqrt_sq hnn).symm
            _ ≤ Real.sqrt t := Real.sqrt_le_sqrt hT2
        have hc_sq : Real.log (max 1 M_ren) + 1 ≤ c_rate * Real.sqrt t := by
          rwa [div_le_iff₀ hc_rate, mul_comm] at hsq_ge
        have hexp_inv : Real.exp (-c_rate * Real.sqrt t) ≤ (max 1 M_ren)⁻¹ := by
          rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 M_ren)), ← Real.exp_neg]
          apply Real.exp_le_exp.mpr; linarith
        calc renyi2 (evolveState D_B t ρ_B) σ_B
            ≤ M_ren * Real.exp (-c_rate * Real.sqrt t) := hren_t
          _ ≤ (max 1 M_ren) * (max 1 M_ren)⁻¹ :=
              mul_le_mul (le_max_right 1 M_ren) hexp_inv (Real.exp_pos _).le (le_trans zero_le_one (le_max_left _ _))
          _ = 1 := mul_inv_cancel₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
      haveI : Nonempty (Config d q B) := ⟨fun _ => ⟨0, by positivity⟩⟩
      have hρt_st : IsState (evolveState D_B t ρ_B) :=
        CDL.ckg_evolve_preserves_state B D_B hDB_herm ρ_B hρB t (by linarith)
      have hσB_pd : σ_B.PosDef := gibbsState_posDef hDB_herm
      have hσB_tr : σ_B.trace = 1 := gibbsState_trace_one hDB_herm
      have htr_sq := trNorm_sq_le_exp_renyi2_sub_one hρt_st hσB_pd hσB_tr
      have hren_nn : 0 ≤ renyi2 (evolveState D_B t ρ_B) σ_B := by
        have h1 : 1 ≤ Real.exp (renyi2 (evolveState D_B t ρ_B) σ_B) := by
          nlinarith [sq_nonneg (trNorm (evolveState D_B t ρ_B - σ_B))]
        rwa [Real.one_le_exp_iff] at h1
      have htr_le : trNorm (evolveState D_B t ρ_B - σ_B) ≤
          Real.sqrt (2 * (M_ren + 1)) * Real.exp (-c_out * Real.sqrt t) := by
        have hsq_bd : (trNorm (evolveState D_B t ρ_B - σ_B)) ^ 2 ≤
            (Real.sqrt (2 * (M_ren + 1)) * Real.exp (-c_out * Real.sqrt t)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
          have h2c : (2 : ℕ) * (-c_out * Real.sqrt t) = -c_rate * Real.sqrt t := by
            dsimp only [c_out]; push_cast; ring
          rw [h2c]
          calc (trNorm (evolveState D_B t ρ_B - σ_B)) ^ 2
              ≤ Real.exp (renyi2 (evolveState D_B t ρ_B) σ_B) - 1 := htr_sq
            _ ≤ 2 * renyi2 (evolveState D_B t ρ_B) σ_B := exp_sub_one_le_two_mul hren_nn hren_le1
            _ ≤ 2 * (M_ren * Real.exp (-c_rate * Real.sqrt t)) := mul_le_mul_of_nonneg_left hren_t (by norm_num)
            _ ≤ 2 * (M_ren + 1) * Real.exp (-c_rate * Real.sqrt t) := by
                nlinarith [Real.exp_pos (-c_rate * Real.sqrt t)]
        exact (sq_le_sq₀ (trNorm_nonneg_of_herm (hρt_st.1.isHermitian.sub hσB_pd.isHermitian))
          (by positivity)).mp hsq_bd
      have hpiece2 : ‖((evolveState D_B t ρ_B - σ_B) * O_B).trace‖ ≤
          Real.sqrt (2 * (M_ren + 1)) * Real.exp (-c_out * Real.sqrt t) * opNorm O := by
        rw [Matrix.trace_mul_comm]
        calc ‖(O_B * (evolveState D_B t ρ_B - σ_B)).trace‖
            ≤ opNorm O_B * trNorm (evolveState D_B t ρ_B - σ_B) :=
              norm_trace_mul_le_opNorm_mul_trNorm_herm O_B (hρt_st.1.isHermitian.sub hσB_pd.isHermitian)
          _ ≤ opNorm O * (Real.sqrt (2 * (M_ren + 1)) * Real.exp (-c_out * Real.sqrt t)) :=
              mul_le_mul (opNorm_embedOp_le hXB O) htr_le
                (trNorm_nonneg_of_herm (hρt_st.1.isHermitian.sub hσB_pd.isHermitian)) (opNorm_nonneg _)
          _ = Real.sqrt (2 * (M_ren + 1)) * Real.exp (-c_out * Real.sqrt t) * opNorm O := by ring
      calc ‖(ρ * (evolveHeis D t Oe - embedOp hB_sub (evolveHeis D_B t O_B))).trace +
              ((evolveState D_B t ρ_B - σ_B) * O_B).trace‖
          ≤ ‖(ρ * (evolveHeis D t Oe - embedOp hB_sub (evolveHeis D_B t O_B))).trace‖ +
            ‖((evolveState D_B t ρ_B - σ_B) * O_B).trace‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    -- Combine `ρ` and `σ` via `opNorm_le_two_mul_of_trace_state`!
    haveI : Nonempty (Config d q Λ) := ⟨fun _ => ⟨0, by positivity⟩⟩
    have hσ_st : IsState σ := gibbsState_isState hD_herm
    have hσ_approx := hstate_approx σ hσ_st
    rw [trace_gibbsState_mul_evolveHeis hD_herm t Oe] at hσ_approx
    have hdual : opNorm (evolveHeis D t centered) ≤
        2 * (2 * ((C_cut_eff + Real.sqrt (2 * (M_ren + 1))) * Real.exp (-c_out * Real.sqrt t) * opNorm O)) := by
      apply opNorm_le_two_mul_of_trace_state _
        (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (opNorm_nonneg O)))
      intro ρ hρ
      have hcent_tr : (ρ * evolveHeis D t centered).trace =
          ((ρ * evolveHeis D t Oe).trace - (σ_B * O_B).trace) -
          ((σ * Oe).trace - (σ_B * O_B).trace) := by
        dsimp only [centered]
        unfold evolveHeis
        rw [map_sub, map_smul, show expSuperOp (ckgLHeis D) t 1 = 1 from evolveHeis_one D t,
          Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
          hρ.2, smul_eq_mul, mul_one]
        ring
      rw [hcent_tr]
      calc ‖((ρ * evolveHeis D t Oe).trace - (σ_B * O_B).trace) - ((σ * Oe).trace - (σ_B * O_B).trace)‖
          ≤ ‖(ρ * evolveHeis D t Oe).trace - (σ_B * O_B).trace‖ +
            ‖(σ * Oe).trace - (σ_B * O_B).trace‖ := norm_sub_le _ _
        _ ≤ _ := by linarith [hstate_approx ρ hρ, hσ_approx]
    have hCout_ge : 4 * (C_cut_eff + Real.sqrt (2 * (M_ren + 1))) ≤ C_out := le_max_right _ _
    calc opNorm (evolveHeis D t centered)
        ≤ 4 * (C_cut_eff + Real.sqrt (2 * (M_ren + 1))) * Real.exp (-c_out * Real.sqrt t) * opNorm O := by linarith
      _ ≤ C_out * Real.exp (-c_out * Real.sqrt t) * opNorm O :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hCout_ge (Real.exp_pos _).le) (opNorm_nonneg _)

/-- Helper 1 for Lemma 7.1(b): stretched-exponential decay and Bochner integrability on `[0, ∞)`. -/
private lemma lem_7_1_part_b_decay {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (CDL : SamplerFacts d q r₀ J)
    {C_a c_a C_x c_x θ_x : ℝ} (hCa : 0 < C_a) (hca : 0 < c_a)
    (hCx : 0 < C_x) (hcx : 0 < c_x) (hθx0 : 0 < θ_x) (hθx1 : θ_x ≤ 1)
    (hA : ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
      ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
        let D := partialInsertionHam I Λ y s
        let σ := gibbsState D
        ∀ (x : Site d) (_hx : x ∈ Λ) (r : ℕ) (O : Op d q (ball Λ x r)) (t : ℝ),
          C_a * (1 + (r : ℝ)) ≤ t →
          let Oe := embedOp (Finset.filter_subset _ _) O
          let centered := Oe - (σ * Oe).trace • (1 : Op d q Λ)
          opNorm (evolveHeis D t centered) ≤ C_a * Real.exp (-c_a * Real.sqrt t) * opNorm O)
    {I : Interaction d q r₀ J} {Λ : Finset (Site d)} (hFam : Fam.mem I Λ)
    {y : Site d} (hy : y ∈ Λ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    {x : Site d} (hx : x ∈ Λ) {X : Op d q Λ}
    (hσX : (gibbsState (partialInsertionHam I Λ y s) * X).trace = 0)
    (hX_norm : opNorm X ≤ C_x)
    (hX_tail : ∀ r : ℕ, ∃ Xr : Op d q (ball Λ x r),
      opNorm (X - embedOp (Finset.filter_subset _ _) Xr) ≤
        C_x * Real.exp (-c_x * (r : ℝ) ^ θ_x)) :
    let θ_p : ℝ := min (1 / 2 : ℝ) θ_x
    let c_dec : ℝ := min c_a (c_x * (1 / (4 * C_a)) ^ θ_x)
    let C_dec : ℝ := max (C_x * Real.exp (c_dec * (max 1 (4 * C_a)) ^ θ_p)) (2 * C_a * C_x + 2 * C_x)
    ∀ t : ℝ, 0 ≤ t →
      opNorm (evolveHeis (partialInsertionHam I Λ y s) t X) ≤ C_dec * Real.exp (-c_dec * t ^ θ_p) := by
  intro θ_p c_dec C_dec t ht
  set D := partialInsertionHam I Λ y s
  set σ := gibbsState D
  have hθp_pos : 0 < θ_p := lt_min (by norm_num) hθx0
  have hθp_le_half : θ_p ≤ 1 / 2 := min_le_left _ _
  have hθp_le_x : θ_p ≤ θ_x := min_le_right _ _
  have hc_dec : 0 < c_dec := by positivity
  have hC_dec : 0 < C_dec := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hD_herm : D.IsHermitian := partialInsertionHam_isHermitian I Λ y s
  have hσ_st : IsState σ := gibbsState_isState hD_herm
  by_cases ht_small : t < max 1 (4 * C_a)
  · have hle1 : opNorm (evolveHeis D t X) ≤ C_x := le_trans (opNorm_evolveHeis_le CDL hD_herm ht X) hX_norm
    have hexp : Real.exp (-c_dec * (max 1 (4 * C_a)) ^ θ_p) ≤ Real.exp (-c_dec * t ^ θ_p) := by
      apply Real.exp_le_exp.mpr
      have hrp : t ^ θ_p ≤ (max 1 (4 * C_a)) ^ θ_p := Real.rpow_le_rpow ht ht_small.le hθp_pos.le
      nlinarith
    calc opNorm (evolveHeis D t X) ≤ C_x := hle1
      _ = C_x * Real.exp (c_dec * (max 1 (4 * C_a)) ^ θ_p) *
            Real.exp (-c_dec * (max 1 (4 * C_a)) ^ θ_p) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ C_dec * Real.exp (-c_dec * t ^ θ_p) :=
          mul_le_mul (le_max_left _ _) hexp (Real.exp_pos _).le hC_dec.le
  · push Not at ht_small
    have ht_ge1 : 1 ≤ t := le_trans (le_max_left _ _) ht_small
    have ht_ge4 : 4 * C_a ≤ t := le_trans (le_max_right _ _) ht_small
    let r : ℕ := Nat.floor (t / (2 * C_a))
    have hr_le : (r : ℝ) ≤ t / (2 * C_a) := Nat.floor_le (by positivity)
    have hr_ge : t / (4 * C_a) ≤ (r : ℝ) := by
      have hfl := Nat.lt_floor_add_one (t / (2 * C_a))
      have h1 : 1 ≤ t / (4 * C_a) := by rw [one_le_div (by positivity)]; exact ht_ge4
      have h2 : t / (2 * C_a) = 2 * (t / (4 * C_a)) := by field_simp; ring
      linarith
    have hCar_le : C_a * (1 + (r : ℝ)) ≤ t := by
      have h1 : C_a * (r : ℝ) ≤ t / 2 := by
        have := mul_le_mul_of_nonneg_left hr_le hCa.le
        have hc : C_a * (t / (2 * C_a)) = t / 2 := by field_simp
        linarith
      linarith
    obtain ⟨Xr, hXr⟩ := hX_tail r
    let Xe : Op d q Λ := embedOp (Finset.filter_subset _ _) Xr
    have hXr_norm : opNorm Xr ≤ 2 * C_x := by
      have h1 : opNorm Xe ≤ opNorm X + opNorm (X - Xe) := by
        have hEq : Xe = X - (X - Xe) := by abel
        calc opNorm Xe = opNorm (X - (X - Xe)) := congrArg opNorm hEq
          _ ≤ opNorm X + opNorm (X - Xe) := opNorm_sub_le _ _
      have h2 : opNorm (X - Xe) ≤ C_x := le_trans hXr (mul_le_of_le_one_right hCx.le
        (Real.exp_le_one_iff.mpr (by nlinarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) r) θ_x])))
      exact le_trans (opNorm_le_opNorm_embedOp (Finset.filter_subset _ _) Xr) (by linarith only [h1, h2, hX_norm])
    have htr_Xe : ‖(σ * Xe).trace‖ ≤ C_x * Real.exp (-c_x * (r : ℝ) ^ θ_x) := by
      have heq : (σ * Xe).trace = -((X - Xe) * σ).trace := by
        rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_mul_comm X σ, hσX,
          Matrix.trace_mul_comm Xe σ]; ring
      rw [heq, norm_neg]
      calc ‖((X - Xe) * σ).trace‖ ≤ opNorm (X - Xe) * trNorm σ :=
            norm_trace_mul_le_opNorm_mul_trNorm_herm _ hσ_st.1.isHermitian
        _ = opNorm (X - Xe) := by rw [trNorm_isState hσ_st, mul_one]
        _ ≤ C_x * Real.exp (-c_x * (r : ℝ) ^ θ_x) := hXr
    let cent := Xe - (σ * Xe).trace • (1 : Op d q Λ)
    have hX_split : X = cent + ((X - Xe) + (σ * Xe).trace • (1 : Op d q Λ)) := by
      dsimp only [cent]; abel
    have hev_add : evolveHeis D t X = evolveHeis D t cent +
        evolveHeis D t ((X - Xe) + (σ * Xe).trace • (1 : Op d q Λ)) := by
      conv_lhs => rw [hX_split]
      exact map_add (expSuperOp (ckgLHeis D) t) _ _
    rw [hev_add]
    have hterm1 : opNorm (evolveHeis D t cent) ≤ 2 * C_a * C_x * Real.exp (-c_dec * t ^ θ_p) := by
      have h1 := hA I Λ hFam y hy s hs x hx r Xr t hCar_le
      have hexp : Real.exp (-c_a * Real.sqrt t) ≤ Real.exp (-c_dec * t ^ θ_p) := by
        apply Real.exp_le_exp.mpr
        have ht_rp : t ^ θ_p ≤ Real.sqrt t := by
          rw [Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow_of_exponent_le ht_ge1 hθp_le_half
        have hc1 : c_dec ≤ c_a := min_le_left _ _
        nlinarith [Real.rpow_nonneg ht θ_p]
      calc opNorm (evolveHeis D t cent)
          ≤ C_a * Real.exp (-c_a * Real.sqrt t) * opNorm Xr := h1
        _ ≤ C_a * Real.exp (-c_dec * t ^ θ_p) * (2 * C_x) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp hCa.le) hXr_norm (opNorm_nonneg _) (by positivity)
        _ = 2 * C_a * C_x * Real.exp (-c_dec * t ^ θ_p) := by ring
    have hterm2 : opNorm (evolveHeis D t ((X - Xe) + (σ * Xe).trace • (1 : Op d q Λ))) ≤
        2 * C_x * Real.exp (-c_dec * t ^ θ_p) := by
      have hexp : Real.exp (-c_x * (r : ℝ) ^ θ_x) ≤ Real.exp (-c_dec * t ^ θ_p) := by
        apply Real.exp_le_exp.mpr
        have hr_pow : (1 / (4 * C_a)) ^ θ_x * t ^ θ_x ≤ (r : ℝ) ^ θ_x := by
          rw [← Real.mul_rpow (by positivity) ht]
          exact Real.rpow_le_rpow (by positivity) (by rw [one_div_mul_eq_div]; exact hr_ge) hθx0.le
        have ht_pow : t ^ θ_p ≤ t ^ θ_x := Real.rpow_le_rpow_of_exponent_le ht_ge1 hθp_le_x
        have hc2 : c_dec ≤ c_x * (1 / (4 * C_a)) ^ θ_x := min_le_right _ _
        nlinarith [Real.rpow_nonneg ht θ_p]
      calc opNorm (evolveHeis D t ((X - Xe) + (σ * Xe).trace • (1 : Op d q Λ)))
          ≤ opNorm ((X - Xe) + (σ * Xe).trace • (1 : Op d q Λ)) := opNorm_evolveHeis_le CDL hD_herm ht _
        _ ≤ opNorm (X - Xe) + opNorm ((σ * Xe).trace • (1 : Op d q Λ)) := opNorm_add_le _ _
        _ ≤ C_x * Real.exp (-c_x * (r : ℝ) ^ θ_x) + ‖(σ * Xe).trace‖ * 1 := by
            rw [opNorm_smul]
            exact add_le_add hXr (mul_le_mul_of_nonneg_left opNorm_one_le (norm_nonneg _))
        _ ≤ 2 * C_x * Real.exp (-c_x * (r : ℝ) ^ θ_x) := by linarith
        _ ≤ 2 * C_x * Real.exp (-c_dec * t ^ θ_p) := mul_le_mul_of_nonneg_left hexp (by positivity)
    calc opNorm (evolveHeis D t cent + evolveHeis D t ((X - Xe) + (σ * Xe).trace • (1 : Op d q Λ)))
        ≤ opNorm (evolveHeis D t cent) + opNorm (evolveHeis D t ((X - Xe) + (σ * Xe).trace • (1 : Op d q Λ))) :=
          opNorm_add_le _ _
      _ ≤ (2 * C_a * C_x + 2 * C_x) * Real.exp (-c_dec * t ^ θ_p) := by linarith
      _ ≤ C_dec * Real.exp (-c_dec * t ^ θ_p) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- Helper 2 for Lemma 7.1(b): finite-window `[0, T]` ball approximation for `4 ≤ R`. -/
private lemma lem_7_1_part_b_window_bd {d q r₀ : ℕ} {J : ℝ}
    (CDL : SamplerFacts d q r₀ J)
    {C_cut v_cut c_cut C_x c_x θ_x θ_p c_T c_p K_R1 K_R2 : ℝ}
    (hC_cut : 0 < C_cut) (hv_cut : 0 < v_cut) (hc_cut : 0 < c_cut)
    (hCx : 0 < C_x) (hcx : 0 < c_x) (hθx0 : 0 < θ_x) (hθp0 : 0 < θ_p)
    (hθp1 : θ_p ≤ 1) (hθpx : θ_p ≤ θ_x)
    (hcT_eq : c_T = c_cut / (8 * v_cut))
    (hcp2 : c_p ≤ c_x / 8 ^ θ_x / 2) (hcp3 : c_p ≤ c_cut / 16)
    (hR1 : ∀ t : ℝ, 0 ≤ t → (1 + t) ^ 1 * Real.exp (-(c_x / 8 ^ θ_x / 2) * t ^ θ_x) ≤ K_R1)
    (hR2 : ∀ t : ℝ, 0 ≤ t → (1 + t) ^ (d + 2) * Real.exp (-(c_cut / 16) * t ^ (1 : ℝ)) ≤ K_R2)
    (hcut : ∀ (I' : Interaction d q r₀ J) (Λ X : Finset (Site d)) (hX : X ⊆ Λ)
      (R : ℕ) (O : Op d q X) (t : ℝ), 0 ≤ t →
      opNorm (evolveHeis (inducedHam I' Λ) t (embedOp hX O) -
        embedOp (Finset.filter_subset _ _) (evolveHeis (inducedHam I' (nbhd Λ X R)) t
          (embedOp (fun z hz => Finset.mem_filter.mpr ⟨hX hz, ⟨z, hz, by simp [l1Dist]⟩⟩) O))) ≤
        C_cut * (X.card : ℝ) * opNorm O * (1 + t) * Real.exp (v_cut * t - c_cut * (R : ℝ)))
    {I' : Interaction d q r₀ J} {Λ : Finset (Site d)} {x : Site d}
    {X : Op d q Λ} (hX_norm : opNorm X ≤ C_x)
    {R : ℕ} (hR4 : 4 ≤ R)
    {Xr : Op d q (ball Λ x (R / 4))}
    (hXr : opNorm (X - embedOp (Finset.filter_subset _ _) Xr) ≤
      C_x * Real.exp (-c_x * ((R / 4 : ℕ) : ℝ) ^ θ_x)) :
    let D := inducedHam I' Λ
    let B : Finset (Site d) := ball Λ x R
    let hB_sub : B ⊆ Λ := Finset.filter_subset _ _
    let hrB : ball Λ x (R / 4) ⊆ B := fun z hz => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hz).1, le_trans (Finset.mem_filter.mp hz).2 (by omega)⟩
    let D_B : Op d q B := inducedHam I' B
    let T : ℝ := c_T * (R : ℝ)
    opNorm ((∫ t in Set.Icc (0 : ℝ) T, evolveHeis D t X) -
      ∫ t in Set.Icc (0 : ℝ) T, embedOp hB_sub (evolveHeis D_B t (embedOp hrB Xr))) ≤
      (c_T * C_x * K_R1 + 2 * C_cut * (3 : ℝ) ^ d * (2 * C_x) * max 1 c_T ^ 2 * K_R2 * Real.exp c_cut) *
        Real.exp (-c_p * (R : ℝ) ^ θ_p) := by
  intro D B hB_sub hrB D_B T
  have hD_herm : D.IsHermitian := inducedHam_isHermitian I' Λ
  have hR_ge4 : (4 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR4
  have hcT_pos : 0 < c_T := by rw [hcT_eq]; positivity
  have hT_pos : 0 < T := by positivity
  let r : ℕ := R / 4
  let Xe : Op d q Λ := embedOp (Finset.filter_subset _ _) Xr
  let embCLM : Op d q B →L[ℝ] Op d q Λ :=
    ({ toFun := embedOp hB_sub
       map_add' := embedOp_add hB_sub
       map_smul' := fun c A => by
         change embedOp hB_sub ((c : ℂ) • A) = (c : ℂ) • embedOp hB_sub A
         exact embedOp_smul hB_sub (c : ℂ) A } : Op d q B →ₗ[ℝ] Op d q Λ).toContinuousLinearMap
  have hcont_ev : Continuous (fun t : ℝ => evolveHeis D t X) :=
    continuous_iff_continuousAt.mpr fun t => (expSuperOp_hasDerivAt (ckgLHeis D) t X).continuousAt
  have hcont_B : Continuous (fun t : ℝ => evolveHeis D_B t (embedOp hrB Xr)) :=
    continuous_iff_continuousAt.mpr fun t => (expSuperOp_hasDerivAt (ckgLHeis D_B) t _).continuousAt
  have hint_Icc : MeasureTheory.IntegrableOn (fun t : ℝ => evolveHeis D t X) (Set.Icc (0 : ℝ) T) :=
    hcont_ev.integrableOn_Icc
  have hint_emb : MeasureTheory.IntegrableOn
      (fun t : ℝ => embedOp hB_sub (evolveHeis D_B t (embedOp hrB Xr))) (Set.Icc (0 : ℝ) T) :=
    (embCLM.continuous.comp hcont_B).integrableOn_Icc
  rw [← MeasureTheory.integral_sub hint_Icc hint_emb]
  have hXr_norm : opNorm Xr ≤ 2 * C_x := by
    have h1 : opNorm Xe ≤ opNorm X + opNorm (X - Xe) := by
      have hEq : Xe = X - (X - Xe) := by abel
      calc opNorm Xe = opNorm (X - (X - Xe)) := congrArg opNorm hEq
        _ ≤ opNorm X + opNorm (X - Xe) := opNorm_sub_le _ _
    have h2 : opNorm (X - Xe) ≤ C_x := le_trans hXr (mul_le_of_le_one_right hCx.le
      (Real.exp_le_one_iff.mpr (by nlinarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) r) θ_x])))
    exact le_trans (opNorm_le_opNorm_embedOp (Finset.filter_subset _ _) Xr) (by linarith only [h1, h2, hX_norm])
  set R_mid : ℕ := R / 2
  set B_mid : Finset (Site d) := nbhd Λ (ball Λ x r) R_mid
  have hBmid_sub_B : B_mid ⊆ B := by
    intro z hz
    obtain ⟨hzΛ, w, hw, hzw⟩ := Finset.mem_filter.mp hz
    have hxw := (Finset.mem_filter.mp hw).2
    have htri := (proof_core_lattice_and_coloring.1 d x w z).2.2.1
    exact Finset.mem_filter.mpr ⟨hzΛ, by omega⟩
  have hBmid_eq : nbhd B (ball Λ x r) R_mid = B_mid := by
    ext z; simp only [B_mid, nbhd, Finset.mem_filter]
    exact ⟨fun ⟨hzB, h⟩ => ⟨hB_sub hzB, h⟩, fun ⟨hzΛ, h⟩ =>
      ⟨hBmid_sub_B (Finset.mem_filter.mpr ⟨hzΛ, h⟩), h⟩⟩
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖evolveHeis D t X - embedOp hB_sub (evolveHeis D_B t (embedOp hrB Xr))‖ ≤
        C_x * Real.exp (-c_x * (r : ℝ) ^ θ_x) +
        2 * C_cut * ((ball Λ x r).card : ℝ) * (2 * C_x) * (1 + T) *
          Real.exp (v_cut * T - c_cut * (R_mid : ℝ)) := by
    intro t ht
    have h1 : opNorm (evolveHeis D t (X - Xe)) ≤ C_x * Real.exp (-c_x * (r : ℝ) ^ θ_x) :=
      le_trans (opNorm_evolveHeis_le CDL hD_herm ht.1 _) hXr
    have hcutΛ := hcut I' Λ (ball Λ x r) (Finset.filter_subset _ _) R_mid Xr t ht.1
    have hcutB := hcut I' B (ball Λ x r) hrB R_mid Xr t ht.1
    have hBmid_match : embedOp (Finset.filter_subset _ _)
          (evolveHeis (inducedHam I' B_mid) t (embedOp (fun z hz => Finset.mem_filter.mpr
            ⟨(Finset.filter_subset _ _) hz, ⟨z, hz, by simp [l1Dist]⟩⟩) Xr)) =
        embedOp hB_sub (embedOp (Finset.filter_subset _ _)
          (evolveHeis (inducedHam I' (nbhd B (ball Λ x r) R_mid)) t
            (embedOp (fun z hz => Finset.mem_filter.mpr ⟨hrB hz, ⟨z, hz, by simp [l1Dist]⟩⟩) Xr))) := by
      have hgen : ∀ {S₁ S₂ : Finset (Site d)} (h₁ : S₁ ⊆ Λ) (h₂ : S₂ ⊆ B)
          (hr₁ : ball Λ x r ⊆ S₁) (hr₂ : ball Λ x r ⊆ S₂), S₂ = S₁ →
          embedOp h₁ (evolveHeis (inducedHam I' S₁) t (embedOp hr₁ Xr)) =
            embedOp hB_sub (embedOp h₂ (evolveHeis (inducedHam I' S₂) t (embedOp hr₂ Xr))) := by
        rintro S₁ S₂ h₁ h₂ hr₁ hr₂ rfl
        exact embedOp_trans h₂ hB_sub _
      exact hgen (Finset.filter_subset _ _) (Finset.filter_subset _ _) _ _ hBmid_eq
    have hcut2 : opNorm (evolveHeis D t Xe - embedOp hB_sub (evolveHeis D_B t (embedOp hrB Xr))) ≤
        2 * C_cut * ((ball Λ x r).card : ℝ) * (2 * C_x) * (1 + T) *
          Real.exp (v_cut * T - c_cut * (R_mid : ℝ)) := by
      have htri : opNorm (evolveHeis D t Xe - embedOp hB_sub (evolveHeis D_B t (embedOp hrB Xr))) ≤
          opNorm (evolveHeis D t Xe - embedOp (Finset.filter_subset _ _)
            (evolveHeis (inducedHam I' B_mid) t (embedOp (fun z hz => Finset.mem_filter.mpr
              ⟨(Finset.filter_subset _ _) hz, ⟨z, hz, by simp [l1Dist]⟩⟩) Xr))) +
          opNorm (embedOp hB_sub (evolveHeis D_B t (embedOp hrB Xr) -
            embedOp (Finset.filter_subset _ _)
              (evolveHeis (inducedHam I' (nbhd B (ball Λ x r) R_mid)) t
                (embedOp (fun z hz => Finset.mem_filter.mpr ⟨hrB hz, ⟨z, hz, by simp [l1Dist]⟩⟩) Xr)))) := by
        have heq : evolveHeis D t Xe - embedOp hB_sub (evolveHeis D_B t (embedOp hrB Xr)) =
            (evolveHeis D t Xe - embedOp (Finset.filter_subset _ _)
              (evolveHeis (inducedHam I' B_mid) t (embedOp (fun z hz => Finset.mem_filter.mpr
                ⟨(Finset.filter_subset _ _) hz, ⟨z, hz, by simp [l1Dist]⟩⟩) Xr))) -
            embedOp hB_sub (evolveHeis D_B t (embedOp hrB Xr) -
              embedOp (Finset.filter_subset _ _)
                (evolveHeis (inducedHam I' (nbhd B (ball Λ x r) R_mid)) t
                  (embedOp (fun z hz => Finset.mem_filter.mpr ⟨hrB hz, ⟨z, hz, by simp [l1Dist]⟩⟩) Xr))) := by
          rw [sub_eq_add_neg (evolveHeis D_B t _), embedOp_add,
            show embedOp hB_sub (-_) = -embedOp hB_sub _ by simpa using embedOp_smul hB_sub (-1 : ℂ) _,
            ← hBmid_match]
          abel
        rw [heq]; exact opNorm_sub_le _ _
      have hmono : C_cut * ((ball Λ x r).card : ℝ) * opNorm Xr * (1 + t) *
            Real.exp (v_cut * t - c_cut * (R_mid : ℝ)) ≤
          C_cut * ((ball Λ x r).card : ℝ) * (2 * C_x) * (1 + T) *
            Real.exp (v_cut * T - c_cut * (R_mid : ℝ)) := by
        apply mul_le_mul _ (Real.exp_le_exp.mpr (by nlinarith [ht.2])) (Real.exp_pos _).le (by positivity)
        apply mul_le_mul _ (by linarith [ht.2]) (by linarith [ht.1]) (by positivity)
        exact mul_le_mul_of_nonneg_left hXr_norm (by positivity)
      have hb1 := le_trans hcutΛ hmono
      have hb2 := le_trans (opNorm_embedOp_le hB_sub _) (le_trans hcutB hmono)
      calc opNorm (evolveHeis D t Xe - embedOp hB_sub (evolveHeis D_B t (embedOp hrB Xr)))
          ≤ opNorm (evolveHeis D t Xe - embedOp (Finset.filter_subset _ _)
              (evolveHeis (inducedHam I' B_mid) t (embedOp (fun z hz => Finset.mem_filter.mpr
                ⟨(Finset.filter_subset _ _) hz, ⟨z, hz, by simp [l1Dist]⟩⟩) Xr))) +
            opNorm (embedOp hB_sub (evolveHeis D_B t (embedOp hrB Xr) -
              embedOp (Finset.filter_subset _ _)
                (evolveHeis (inducedHam I' (nbhd B (ball Λ x r) R_mid)) t
                  (embedOp (fun z hz => Finset.mem_filter.mpr ⟨hrB hz, ⟨z, hz, by simp [l1Dist]⟩⟩) Xr)))) := htri
        _ ≤ C_cut * ((ball Λ x r).card : ℝ) * (2 * C_x) * (1 + T) *
              Real.exp (v_cut * T - c_cut * (R_mid : ℝ)) +
            C_cut * ((ball Λ x r).card : ℝ) * (2 * C_x) * (1 + T) *
              Real.exp (v_cut * T - c_cut * (R_mid : ℝ)) := add_le_add hb1 hb2
        _ = 2 * C_cut * ((ball Λ x r).card : ℝ) * (2 * C_x) * (1 + T) *
              Real.exp (v_cut * T - c_cut * (R_mid : ℝ)) := by ring
    have hsplit : evolveHeis D t X - embedOp hB_sub (evolveHeis D_B t (embedOp hrB Xr)) =
        evolveHeis D t (X - Xe) + (evolveHeis D t Xe - embedOp hB_sub (evolveHeis D_B t (embedOp hrB Xr))) := by
      have hsub_ev : evolveHeis D t (X - Xe) = evolveHeis D t X - evolveHeis D t Xe :=
        map_sub (expSuperOp (ckgLHeis D) t) X Xe
      rw [hsub_ev]; abel
    change opNorm (evolveHeis D t X - embedOp hB_sub (evolveHeis D_B t (embedOp hrB Xr))) ≤ _
    rw [hsplit]
    exact le_trans (opNorm_add_le _ _) (add_le_add h1 hcut2)
  have hvol_Icc : MeasureTheory.volume.real (Set.Icc (0 : ℝ) T) = T := by
    rw [MeasureTheory.Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith only [hT_pos]), sub_zero]
  have hbound_int : opNorm (∫ t in Set.Icc (0 : ℝ) T,
        (evolveHeis D t X - embedOp hB_sub (evolveHeis D_B t (embedOp hrB Xr)))) ≤
      T * (C_x * Real.exp (-c_x * (r : ℝ) ^ θ_x) +
        2 * C_cut * ((ball Λ x r).card : ℝ) * (2 * C_x) * (1 + T) *
          Real.exp (v_cut * T - c_cut * (R_mid : ℝ))) := by
    calc opNorm (∫ t in Set.Icc (0 : ℝ) T, _)
        ≤ ∫ t in Set.Icc (0 : ℝ) T, ‖evolveHeis D t X - embedOp hB_sub (evolveHeis D_B t (embedOp hrB Xr))‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ _t in Set.Icc (0 : ℝ) T,
            (C_x * Real.exp (-c_x * (r : ℝ) ^ θ_x) +
              2 * C_cut * ((ball Λ x r).card : ℝ) * (2 * C_x) * (1 + T) *
                Real.exp (v_cut * T - c_cut * (R_mid : ℝ))) :=
          MeasureTheory.setIntegral_mono_on (hint_Icc.sub hint_emb).norm
            (MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
            measurableSet_Icc hpt
      _ = T * _ := by rw [MeasureTheory.setIntegral_const, smul_eq_mul, hvol_Icc]
  have hterm1 : T * (C_x * Real.exp (-c_x * (r : ℝ) ^ θ_x)) ≤
      c_T * C_x * K_R1 * Real.exp (-c_p * (R : ℝ) ^ θ_p) := by
    have hr_ge8 : (R : ℝ) / 8 ≤ (r : ℝ) := by
      have hnat : R ≤ 8 * r := by omega
      have h' : (R : ℝ) ≤ 8 * (r : ℝ) := by exact_mod_cast hnat
      linarith only [h']
    have hr_pow : (R : ℝ) ^ θ_x / (8 : ℝ) ^ θ_x ≤ (r : ℝ) ^ θ_x := by
      rw [← Real.div_rpow (by linarith only [hR_ge4]) (by norm_num)]
      exact Real.rpow_le_rpow (by positivity) hr_ge8 hθx0.le
    have hR_rp : (R : ℝ) ^ θ_p ≤ (R : ℝ) ^ θ_x :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge4]) hθpx
    have hexp1 : Real.exp (-c_x * (r : ℝ) ^ θ_x) ≤
        Real.exp (-(c_x / 8 ^ θ_x / 2) * (R : ℝ) ^ θ_x) * Real.exp (-c_p * (R : ℝ) ^ θ_p) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have h1 : c_x * ((R : ℝ) ^ θ_x / (8 : ℝ) ^ θ_x) ≤ c_x * (r : ℝ) ^ θ_x :=
        mul_le_mul_of_nonneg_left hr_pow hcx.le
      have h2 : c_x * ((R : ℝ) ^ θ_x / (8 : ℝ) ^ θ_x) = (c_x / 8 ^ θ_x) * (R : ℝ) ^ θ_x := by ring
      have h3 : c_p * (R : ℝ) ^ θ_p ≤ (c_x / 8 ^ θ_x / 2) * (R : ℝ) ^ θ_x :=
        mul_le_mul hcp2 hR_rp (Real.rpow_nonneg (by linarith only [hR_ge4]) θ_p) (by positivity)
      linarith only [h1, h2, h3]
    have hR1_bd := hR1 (R : ℝ) (by linarith only [hR_ge4])
    rw [pow_one] at hR1_bd
    calc T * (C_x * Real.exp (-c_x * (r : ℝ) ^ θ_x))
        = c_T * C_x * ((R : ℝ) * Real.exp (-c_x * (r : ℝ) ^ θ_x)) := by dsimp only [T]; ring
      _ ≤ c_T * C_x * ((1 + (R : ℝ)) * (Real.exp (-(c_x / 8 ^ θ_x / 2) * (R : ℝ) ^ θ_x) *
            Real.exp (-c_p * (R : ℝ) ^ θ_p))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul (by linarith only) hexp1 (Real.exp_pos _).le (by linarith only [hR_ge4])
      _ = c_T * C_x * ((1 + (R : ℝ)) * Real.exp (-(c_x / 8 ^ θ_x / 2) * (R : ℝ) ^ θ_x)) *
            Real.exp (-c_p * (R : ℝ) ^ θ_p) := by ring
      _ ≤ c_T * C_x * K_R1 * Real.exp (-c_p * (R : ℝ) ^ θ_p) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR1_bd (by positivity)) (Real.exp_pos _).le
  have hterm2 : T * (2 * C_cut * ((ball Λ x r).card : ℝ) * (2 * C_x) * (1 + T) *
        Real.exp (v_cut * T - c_cut * (R_mid : ℝ))) ≤
      2 * C_cut * (3 : ℝ) ^ d * (2 * C_x) * max 1 c_T ^ 2 * K_R2 * Real.exp c_cut *
        Real.exp (-c_p * (R : ℝ) ^ θ_p) := by
    have hcard_r : ((ball Λ x r).card : ℝ) ≤ (3 : ℝ) ^ d * (1 + (R : ℝ)) ^ d := by
      have hc := proof_core_lattice_and_coloring.2.2.1 d Λ x r
      have hrle : (r : ℝ) ≤ (R : ℝ) := by exact_mod_cast Nat.div_le_self R 4
      have hlin : 2 * (r : ℝ) + 1 ≤ 3 * (1 + (R : ℝ)) := by linarith only [hrle]
      calc ((ball Λ x r).card : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) ^ d := by exact_mod_cast hc
        _ = (2 * (r : ℝ) + 1) ^ d := by push_cast; rfl
        _ ≤ (3 * (1 + (R : ℝ))) ^ d := pow_le_pow_left₀ (by positivity) hlin d
        _ = (3 : ℝ) ^ d * (1 + (R : ℝ)) ^ d := mul_pow _ _ _
    have hT1T : T * (1 + T) ≤ max 1 c_T ^ 2 * (1 + (R : ℝ)) ^ 2 := by
      have hTle : T ≤ max 1 c_T * (1 + (R : ℝ)) := by
        dsimp only [T]
        calc c_T * (R : ℝ) ≤ max 1 c_T * (R : ℝ) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith only [hR_ge4])
          _ ≤ max 1 c_T * (1 + (R : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith only) (le_trans zero_le_one (le_max_left _ _))
      have h1Tle : 1 + T ≤ max 1 c_T * (1 + (R : ℝ)) := by
        dsimp only [T]
        have h1 : 1 ≤ max 1 c_T := le_max_left _ _
        have h2 : c_T * (R : ℝ) ≤ max 1 c_T * (R : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith only [hR_ge4])
        linarith only [h1, h2]
      calc T * (1 + T) ≤ (max 1 c_T * (1 + (R : ℝ))) * (max 1 c_T * (1 + (R : ℝ))) :=
            mul_le_mul hTle h1Tle (by linarith only [hT_pos]) (by positivity)
        _ = max 1 c_T ^ 2 * (1 + (R : ℝ)) ^ 2 := by ring
    have hexp2 : Real.exp (v_cut * T - c_cut * (R_mid : ℝ)) ≤
        Real.exp c_cut * Real.exp (-(c_cut / 16) * (R : ℝ)) * Real.exp (-c_p * (R : ℝ) ^ θ_p) := by
      rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hRmid : (R : ℝ) / 2 - 1 ≤ (R_mid : ℝ) := by
        have hnat : R ≤ 2 * R_mid + 1 := by omega
        have h' : (R : ℝ) ≤ 2 * (R_mid : ℝ) + 1 := by exact_mod_cast hnat
        linarith only [h']
      have hcRm : c_cut * ((R : ℝ) / 2 - 1) ≤ c_cut * (R_mid : ℝ) :=
        mul_le_mul_of_nonneg_left hRmid hc_cut.le
      have hvT : v_cut * T = (c_cut / 8) * (R : ℝ) := by dsimp only [T]; rw [hcT_eq]; field_simp
      have hR_pow : (R : ℝ) ^ θ_p ≤ (R : ℝ) := by
        calc (R : ℝ) ^ θ_p ≤ (R : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge4]) hθp1
          _ = (R : ℝ) := Real.rpow_one _
      have hcpR : c_p * (R : ℝ) ^ θ_p ≤ (c_cut / 16) * (R : ℝ) :=
        mul_le_mul hcp3 hR_pow (Real.rpow_nonneg (by linarith only [hR_ge4]) θ_p) (by positivity)
      have hcR_nn : 0 ≤ c_cut * (R : ℝ) := mul_nonneg hc_cut.le (by linarith only [hR_ge4])
      linarith only [hcRm, hvT, hcpR, hcR_nn]
    have hR2_bd := hR2 (R : ℝ) (by linarith only [hR_ge4])
    rw [Real.rpow_one] at hR2_bd
    calc T * (2 * C_cut * ((ball Λ x r).card : ℝ) * (2 * C_x) * (1 + T) *
            Real.exp (v_cut * T - c_cut * (R_mid : ℝ)))
        = 2 * C_cut * (2 * C_x) * ((ball Λ x r).card : ℝ) * (T * (1 + T)) *
            Real.exp (v_cut * T - c_cut * (R_mid : ℝ)) := by ring
      _ ≤ 2 * C_cut * (2 * C_x) * ((3 : ℝ) ^ d * (1 + (R : ℝ)) ^ d) *
            (max 1 c_T ^ 2 * (1 + (R : ℝ)) ^ 2) *
            (Real.exp c_cut * Real.exp (-(c_cut / 16) * (R : ℝ)) * Real.exp (-c_p * (R : ℝ) ^ θ_p)) := by
          apply mul_le_mul _ hexp2 (Real.exp_pos _).le (by positivity)
          apply mul_le_mul _ hT1T (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hcard_r (by positivity)
      _ = 2 * C_cut * (3 : ℝ) ^ d * (2 * C_x) * max 1 c_T ^ 2 *
            ((1 + (R : ℝ)) ^ (d + 2) * Real.exp (-(c_cut / 16) * (R : ℝ))) *
            Real.exp c_cut * Real.exp (-c_p * (R : ℝ) ^ θ_p) := by rw [pow_add]; ring
      _ ≤ 2 * C_cut * (3 : ℝ) ^ d * (2 * C_x) * max 1 c_T ^ 2 * K_R2 * Real.exp c_cut *
            Real.exp (-c_p * (R : ℝ) ^ θ_p) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left hR2_bd (by positivity)
  linarith only [hbound_int, hterm1, hterm2]

/-- Helper 3a for Lemma 7.1(b): tail `[T, ∞)` bound for `4 ≤ R`. -/
private lemma lem_7_1_part_b_tail_bd {d q : ℕ}
    {θ_p C_dec c_dec K_int c_T c_p : ℝ}
    (hθp0 : 0 < θ_p) (hCdec : 0 < C_dec) (hcdec : 0 < c_dec) (hcT_pos : 0 < c_T)
    (hcp1 : c_p ≤ (c_dec / 2) * c_T ^ θ_p)
    (hKint : ∀ t : ℝ, 0 ≤ t → (1 + t) ^ 2 * Real.exp (-(c_dec / 2) * t ^ θ_p) ≤ K_int)
    (hint_inv : MeasureTheory.IntegrableOn (fun t : ℝ => ((1 + t) ^ 2)⁻¹) (Set.Ici (0 : ℝ)))
    (hint_le1 : ∫ t in Set.Ici (0 : ℝ), ((1 + t) ^ 2)⁻¹ ≤ 1)
    {Λ : Finset (Site d)} {D X : Op d q Λ}
    (hdecay : ∀ t : ℝ, 0 ≤ t → opNorm (evolveHeis D t X) ≤ C_dec * Real.exp (-c_dec * t ^ θ_p))
    (hint_X : MeasureTheory.IntegrableOn (fun t : ℝ => evolveHeis D t X) (Set.Ici (0 : ℝ)))
    {R : ℕ} (hR4 : 4 ≤ R) :
    opNorm (∫ t in Set.Ioi (c_T * (R : ℝ)), evolveHeis D t X) ≤
      C_dec * K_int * Real.exp (-c_p * (R : ℝ) ^ θ_p) := by
  have hR_ge4 : (4 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR4
  let T : ℝ := c_T * (R : ℝ)
  have hT_pos : 0 < T := by positivity
  have hint_Ioi : MeasureTheory.IntegrableOn (fun t : ℝ => evolveHeis D t X) (Set.Ioi T) :=
    hint_X.mono_set (fun t ht => le_trans hT_pos.le (Set.mem_Ioi.mp ht).le)
  have hKint_nn : 0 ≤ K_int := le_trans (by positivity) (hKint 0 le_rfl)
  have hdom_T : ∀ t ∈ Set.Ioi T, ‖evolveHeis D t X‖ ≤
      (C_dec * K_int * Real.exp (-(c_dec / 2) * T ^ θ_p)) * ((1 + t) ^ 2)⁻¹ := fun t ht => by
    have htT : T < t := Set.mem_Ioi.mp ht
    have ht0 : 0 ≤ t := le_trans hT_pos.le htT.le
    have h1 := hdecay t ht0
    have h2 := hKint t ht0
    have hpos : 0 < (1 + t) ^ 2 := by positivity
    have hsplit : Real.exp (-c_dec * t ^ θ_p) =
        Real.exp (-(c_dec / 2) * t ^ θ_p) * Real.exp (-(c_dec / 2) * t ^ θ_p) := by
      rw [← Real.exp_add]; congr 1; ring
    have hfirst : Real.exp (-(c_dec / 2) * t ^ θ_p) ≤ Real.exp (-(c_dec / 2) * T ^ θ_p) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.rpow_le_rpow hT_pos.le htT.le hθp0.le])
    have hsecond : Real.exp (-(c_dec / 2) * t ^ θ_p) ≤ K_int * ((1 + t) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]; exact h2
    calc ‖evolveHeis D t X‖ ≤ C_dec * (Real.exp (-(c_dec / 2) * t ^ θ_p) *
            Real.exp (-(c_dec / 2) * t ^ θ_p)) := by rw [← hsplit]; exact h1
      _ ≤ C_dec * (Real.exp (-(c_dec / 2) * T ^ θ_p) * (K_int * ((1 + t) ^ 2)⁻¹)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hfirst hsecond (Real.exp_pos _).le (Real.exp_pos _).le) hCdec.le
      _ = (C_dec * K_int * Real.exp (-(c_dec / 2) * T ^ θ_p)) * ((1 + t) ^ 2)⁻¹ := by ring
  have hint_inv_T : MeasureTheory.IntegrableOn (fun t : ℝ => ((1 + t) ^ 2)⁻¹) (Set.Ioi T) :=
    hint_inv.mono_set fun t ht => le_trans hT_pos.le (Set.mem_Ioi.mp ht).le
  have hexp_T : Real.exp (-(c_dec / 2) * T ^ θ_p) ≤ Real.exp (-c_p * (R : ℝ) ^ θ_p) := by
    apply Real.exp_le_exp.mpr
    have hTpow : T ^ θ_p = c_T ^ θ_p * (R : ℝ) ^ θ_p := Real.mul_rpow hcT_pos.le (by linarith)
    rw [hTpow]
    nlinarith [hcp1, Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ (R : ℝ)) θ_p]
  calc opNorm (∫ t in Set.Ioi T, evolveHeis D t X)
      ≤ ∫ t in Set.Ioi T, ‖evolveHeis D t X‖ := MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioi T, (C_dec * K_int * Real.exp (-(c_dec / 2) * T ^ θ_p)) * ((1 + t) ^ 2)⁻¹ :=
        MeasureTheory.setIntegral_mono_on hint_Ioi.norm (hint_inv_T.const_mul _) measurableSet_Ioi hdom_T
    _ = (C_dec * K_int * Real.exp (-(c_dec / 2) * T ^ θ_p)) * ∫ t in Set.Ioi T, ((1 + t) ^ 2)⁻¹ :=
        MeasureTheory.integral_const_mul _ _
    _ ≤ (C_dec * K_int * Real.exp (-(c_dec / 2) * T ^ θ_p)) * ∫ t in Set.Ici (0 : ℝ), ((1 + t) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left
          (MeasureTheory.setIntegral_mono_set hint_inv (Filter.Eventually.of_forall fun _ => by positivity)
            (Filter.Eventually.of_forall fun t ht => le_trans hT_pos.le (Set.mem_Ioi.mp ht).le))
          (by positivity)
    _ ≤ (C_dec * K_int * Real.exp (-(c_dec / 2) * T ^ θ_p)) * 1 :=
        mul_le_mul_of_nonneg_left hint_le1 (by positivity)
    _ ≤ C_dec * K_int * Real.exp (-c_p * (R : ℝ) ^ θ_p) := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_left hexp_T (by positivity)

/-- Helper 3b: pull `embedOp` inside a Bochner integral on `[0, T]` without unfolding `Op d q Λ` in the caller. -/
private lemma embedOp_integral_Icc_71 {d q : ℕ} {B Λ : Finset (Site d)} (hB : B ⊆ Λ)
    {T : ℝ} {f : ℝ → Op d q B} (hf : MeasureTheory.IntegrableOn f (Set.Icc (0 : ℝ) T)) :
    embedOp hB (∫ t in Set.Icc (0 : ℝ) T, f t) = ∫ t in Set.Icc (0 : ℝ) T, embedOp hB (f t) := by
  let embCLM : Op d q B →L[ℝ] Op d q Λ :=
    ({ toFun := embedOp hB
       map_add' := embedOp_add hB
       map_smul' := fun c A => by
         change embedOp hB ((c : ℂ) • A) = (c : ℂ) • embedOp hB A
         exact embedOp_smul hB (c : ℂ) A } : Op d q B →ₗ[ℝ] Op d q Λ).toContinuousLinearMap
  exact (embCLM.integral_comp_comm hf).symm

/-- Helper 3c: split `[0, ∞)` Bochner integral at `T ≥ 0`. -/
private lemma integral_Ici_split_71 {d q : ℕ} {Λ : Finset (Site d)}
    {T : ℝ} (hT : 0 ≤ T) {f : ℝ → Op d q Λ}
    (hf_Icc : MeasureTheory.IntegrableOn f (Set.Icc (0 : ℝ) T))
    (hf_Ioi : MeasureTheory.IntegrableOn f (Set.Ioi T)) :
    (∫ t in Set.Ici (0 : ℝ), f t) = (∫ t in Set.Icc (0 : ℝ) T, f t) + (∫ t in Set.Ioi T, f t) := by
  have hunion : Set.Ici (0 : ℝ) = Set.Icc (0 : ℝ) T ∪ Set.Ioi T :=
    (Set.Icc_union_Ioi_eq_Ici hT).symm
  have hdisj : Disjoint (Set.Icc (0 : ℝ) T) (Set.Ioi T) :=
    Set.disjoint_left.mpr fun t ht1 ht2 => not_lt.mpr ht1.2 ht2
  rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hf_Icc hf_Ioi]

/-- Helper 3 for Lemma 7.1(b): assemble tail `[T, ∞)` and finite window `[0, T]` for `4 ≤ R`. -/
private lemma lem_7_1_part_b_large_R {d q r₀ : ℕ} {J : ℝ}
    (CDL : SamplerFacts d q r₀ J)
    {C_cut v_cut c_cut C_x c_x θ_x θ_p C_dec c_dec K_int c_T c_p K_R1 K_R2 C_p : ℝ}
    (hC_cut : 0 < C_cut) (hv_cut : 0 < v_cut) (hc_cut : 0 < c_cut)
    (hCx : 0 < C_x) (hcx : 0 < c_x) (hθx0 : 0 < θ_x)
    (hθp0 : 0 < θ_p) (hθp1 : θ_p ≤ 1) (hθpx : θ_p ≤ θ_x)
    (hCdec : 0 < C_dec) (_hcdec : 0 < c_dec) (_hKint_pos : 0 < K_int)
    (hcT_eq : c_T = c_cut / (8 * v_cut))
    (hcp1 : c_p ≤ (c_dec / 2) * c_T ^ θ_p) (hcp2 : c_p ≤ c_x / 8 ^ θ_x / 2) (hcp3 : c_p ≤ c_cut / 16)
    (hKint : ∀ t : ℝ, 0 ≤ t → (1 + t) ^ 2 * Real.exp (-(c_dec / 2) * t ^ θ_p) ≤ K_int)
    (hint_inv : MeasureTheory.IntegrableOn (fun t : ℝ => ((1 + t) ^ 2)⁻¹) (Set.Ici (0 : ℝ)))
    (hint_le1 : ∫ t in Set.Ici (0 : ℝ), ((1 + t) ^ 2)⁻¹ ≤ 1)
    (hR1 : ∀ t : ℝ, 0 ≤ t → (1 + t) ^ 1 * Real.exp (-(c_x / 8 ^ θ_x / 2) * t ^ θ_x) ≤ K_R1)
    (hR2 : ∀ t : ℝ, 0 ≤ t → (1 + t) ^ (d + 2) * Real.exp (-(c_cut / 16) * t ^ (1 : ℝ)) ≤ K_R2)
    (hCp2_le : C_dec * K_int + c_T * C_x * K_R1 +
      2 * C_cut * (3 : ℝ) ^ d * (2 * C_x) * max 1 c_T ^ 2 * K_R2 * Real.exp c_cut ≤ C_p)
    (hcut : ∀ (I' : Interaction d q r₀ J) (Λ X : Finset (Site d)) (hX : X ⊆ Λ)
      (R : ℕ) (O : Op d q X) (t : ℝ), 0 ≤ t →
      opNorm (evolveHeis (inducedHam I' Λ) t (embedOp hX O) -
        embedOp (Finset.filter_subset _ _) (evolveHeis (inducedHam I' (nbhd Λ X R)) t
          (embedOp (fun z hz => Finset.mem_filter.mpr ⟨hX hz, ⟨z, hz, by simp [l1Dist]⟩⟩) O))) ≤
        C_cut * (X.card : ℝ) * opNorm O * (1 + t) * Real.exp (v_cut * t - c_cut * (R : ℝ)))
    {I' : Interaction d q r₀ J} {Λ : Finset (Site d)} {x : Site d}
    {X : Op d q Λ} (hX_norm : opNorm X ≤ C_x)
    (hdecay : ∀ t : ℝ, 0 ≤ t → opNorm (evolveHeis (inducedHam I' Λ) t X) ≤ C_dec * Real.exp (-c_dec * t ^ θ_p))
    (hint_X : MeasureTheory.IntegrableOn (fun t : ℝ => evolveHeis (inducedHam I' Λ) t X) (Set.Ici (0 : ℝ)))
    {R : ℕ} (hR4 : 4 ≤ R)
    {Xr : Op d q (ball Λ x (R / 4))}
    (hXr : opNorm (X - embedOp (Finset.filter_subset _ _) Xr) ≤
      C_x * Real.exp (-c_x * ((R / 4 : ℕ) : ℝ) ^ θ_x)) :
    ∃ PR : Op d q (ball Λ x R),
      opNorm ((∫ t in Set.Ici (0 : ℝ), evolveHeis (inducedHam I' Λ) t X) -
        embedOp (Finset.filter_subset _ _) PR) ≤
        C_p * Real.exp (-c_p * (R : ℝ) ^ θ_p) := by
  have hR_ge4 : (4 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR4
  have hcT_pos : 0 < c_T := by rw [hcT_eq]; positivity
  have hT_pos : 0 < c_T * (R : ℝ) := by positivity
  have hrB : ball Λ x (R / 4) ⊆ ball Λ x R := fun z hz => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hz).1, le_trans (Finset.mem_filter.mp hz).2 (by omega)⟩
  refine ⟨∫ t in Set.Icc (0 : ℝ) (c_T * (R : ℝ)), evolveHeis (inducedHam I' (ball Λ x R)) t (embedOp hrB Xr), ?_⟩
  have hcont_ev : Continuous (fun t : ℝ => evolveHeis (inducedHam I' Λ) t X) :=
    continuous_iff_continuousAt.mpr fun t => (expSuperOp_hasDerivAt (ckgLHeis (inducedHam I' Λ)) t X).continuousAt
  have hcont_B : Continuous (fun t : ℝ => evolveHeis (inducedHam I' (ball Λ x R)) t (embedOp hrB Xr)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (expSuperOp_hasDerivAt (ckgLHeis (inducedHam I' (ball Λ x R))) t _).continuousAt
  have hB_sub : ball Λ x R ⊆ Λ := Finset.filter_subset _ _
  have hPR_emb := embedOp_integral_Icc_71 (T := c_T * (R : ℝ)) hB_sub hcont_B.integrableOn_Icc
  have hP_split := integral_Ici_split_71 (T := c_T * (R : ℝ)) hT_pos.le hcont_ev.integrableOn_Icc
    (hint_X.mono_set (fun t ht => le_trans hT_pos.le (Set.mem_Ioi.mp ht).le))
  change opNorm ((∫ t in Set.Ici (0 : ℝ), evolveHeis (inducedHam I' Λ) t X) -
      embedOp hB_sub (∫ t in Set.Icc (0 : ℝ) (c_T * (R : ℝ)),
        evolveHeis (inducedHam I' (ball Λ x R)) t (embedOp hrB Xr))) ≤ _
  rw [hP_split, hPR_emb, add_sub_right_comm]
  have htail_bd := lem_7_1_part_b_tail_bd hθp0 hCdec _hcdec hcT_pos hcp1 hKint hint_inv hint_le1 hdecay hint_X hR4
  have hfin_bd := lem_7_1_part_b_window_bd (I' := I') (c_p := c_p) CDL hC_cut hv_cut hc_cut hCx hcx hθx0 hθp0 hθp1 hθpx
    hcT_eq hcp2 hcp3 hR1 hR2 hcut hX_norm hR4 hXr
  have htri := opNorm_add_le
    ((∫ t in Set.Icc (0 : ℝ) (c_T * (R : ℝ)), evolveHeis (inducedHam I' Λ) t X) -
      ∫ t in Set.Icc (0 : ℝ) (c_T * (R : ℝ)),
        embedOp hB_sub (evolveHeis (inducedHam I' (ball Λ x R)) t (embedOp hrB Xr)))
    (∫ t in Set.Ioi (c_T * (R : ℝ)), evolveHeis (inducedHam I' Λ) t X)
  have hsum := add_le_add hfin_bd htail_bd
  have hring :
      (c_T * C_x * K_R1 + 2 * C_cut * (3 : ℝ) ^ d * (2 * C_x) * max 1 c_T ^ 2 * K_R2 * Real.exp c_cut) *
        Real.exp (-c_p * (R : ℝ) ^ θ_p) +
      C_dec * K_int * Real.exp (-c_p * (R : ℝ) ^ θ_p) =
      (C_dec * K_int + c_T * C_x * K_R1 +
        2 * C_cut * (3 : ℝ) ^ d * (2 * C_x) * max 1 c_T ^ 2 * K_R2 * Real.exp c_cut) *
        Real.exp (-c_p * (R : ℝ) ^ θ_p) := by ring
  exact le_trans htri (le_trans hsum (by rw [hring]; exact mul_le_mul_of_nonneg_right hCp2_le (Real.exp_pos _).le))

/-- Part (b) of Lemma 7.1 (Poisson integral) from Part (a) and `evolveHeis_full_cut`. -/
theorem lem_7_1_part_b_from_part_a {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (LR : PropagationFacts d q r₀ J) (FA : HyperbolicFourierFacts)
    (CDL : SamplerFacts d q r₀ J)
    (hPartA : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
        ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          let D := partialInsertionHam I Λ y s
          let σ := gibbsState D
          ∀ (x : Site d) (_hx : x ∈ Λ) (r : ℕ) (O : Op d q (ball Λ x r)) (t : ℝ),
            C * (1 + (r : ℝ)) ≤ t →
            let Oe := embedOp (Finset.filter_subset _ _) O
            let centered := Oe - (σ * Oe).trace • (1 : Op d q Λ)
            opNorm (evolveHeis D t centered) ≤ C * Real.exp (-c * Real.sqrt t) * opNorm O) :
    ∀ (C_x c_x θ_x : ℝ), 0 < C_x → 0 < c_x → 0 < θ_x → θ_x ≤ 1 →
      ∃ C_p c_p θ_p : ℝ, 0 < C_p ∧ 0 < c_p ∧ 0 < θ_p ∧ θ_p ≤ 1 ∧
        ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
          ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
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
                  C_p * Real.exp (-c_p * (R : ℝ) ^ θ_p) := by
  obtain ⟨C_cut, v_cut, c_cut, hC_cut, hv_cut, hc_cut, hcut⟩ := evolveHeis_full_cut LR FA CDL
  obtain ⟨C_a, c_a, hCa, hca, hA⟩ := hPartA
  intro C_x c_x θ_x hCx hcx hθx0 hθx1
  let θ_p : ℝ := min (1 / 2 : ℝ) θ_x
  have hθp_pos : 0 < θ_p := lt_min (by norm_num) hθx0
  have hθp_le1 : θ_p ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have hθp_le_x : θ_p ≤ θ_x := min_le_right _ _
  let c_dec : ℝ := min c_a (c_x * (1 / (4 * C_a)) ^ θ_x)
  have hc_dec : 0 < c_dec := by positivity
  let C_dec : ℝ := max (C_x * Real.exp (c_dec * (max 1 (4 * C_a)) ^ θ_p)) (2 * C_a * C_x + 2 * C_x)
  have hC_dec : 0 < C_dec := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  obtain ⟨K_int, hKint_pos, hKint⟩ := poly_mul_exp_neg_rpow_le 2 (c := c_dec / 2) (θ := θ_p) (by positivity) hθp_pos
  obtain ⟨hint_inv, hint_le1⟩ := integrableOn_inv_one_add_sq_Ici
  let c_T : ℝ := c_cut / (8 * v_cut)
  have hcT_pos : 0 < c_T := by positivity
  obtain ⟨c_p, hc_p_eq⟩ : ∃ x : ℝ, x = min (min ((c_dec / 2) * c_T ^ θ_p) (c_x / 8 ^ θ_x / 2)) (c_cut / 16) := ⟨_, rfl⟩
  have hcp_pos : 0 < c_p := by rw [hc_p_eq]; positivity
  have hcp1 : c_p ≤ (c_dec / 2) * c_T ^ θ_p := by rw [hc_p_eq]; exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hcp2 : c_p ≤ c_x / 8 ^ θ_x / 2 := by rw [hc_p_eq]; exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hcp3 : c_p ≤ c_cut / 16 := by rw [hc_p_eq]; exact min_le_right _ _
  obtain ⟨K_R1, hKR1, hR1⟩ := poly_mul_exp_neg_rpow_le 1 (c := c_x / 8 ^ θ_x / 2) (θ := θ_x) (by positivity) hθx0
  obtain ⟨K_R2, hKR2, hR2⟩ := poly_mul_exp_neg_rpow_le (d + 2) (c := c_cut / 16) (θ := 1) (by positivity) zero_lt_one
  obtain ⟨C_p1, hCp1_eq⟩ : ∃ x : ℝ, x = C_dec * K_int * Real.exp (4 * c_p) := ⟨_, rfl⟩
  obtain ⟨C_p2, hCp2_eq⟩ : ∃ x : ℝ, x = C_dec * K_int + c_T * C_x * K_R1 +
    2 * C_cut * (3 : ℝ) ^ d * (2 * C_x) * max 1 c_T ^ 2 * K_R2 * Real.exp c_cut := ⟨_, rfl⟩
  obtain ⟨C_p, hCp_eq⟩ : ∃ x : ℝ, x = max C_p1 C_p2 := ⟨_, rfl⟩
  have hCp_pos : 0 < C_p := by rw [hCp_eq]; exact lt_of_lt_of_le (by rw [hCp1_eq]; positivity) (le_max_left _ _)
  have hCp1_le : C_p1 ≤ C_p := by rw [hCp_eq]; exact le_max_left _ _
  have hCp2_le : C_p2 ≤ C_p := by rw [hCp_eq]; exact le_max_right _ _
  refine ⟨C_p, c_p, θ_p, hCp_pos, hcp_pos, hθp_pos, hθp_le1, ?_⟩
  intro I Λ hFam y hy s hs D σ x hx X hσX hX_norm hX_tail
  have hdecay : ∀ t : ℝ, 0 ≤ t → opNorm (evolveHeis D t X) ≤ C_dec * Real.exp (-c_dec * t ^ θ_p) :=
    lem_7_1_part_b_decay Fam CDL hCa hca hCx hcx hθx0 hθx1 hA hFam hy hs hx hσX hX_norm hX_tail
  have hcont_ev : Continuous (fun t : ℝ => evolveHeis D t X) :=
    continuous_iff_continuousAt.mpr fun t => (expSuperOp_hasDerivAt (ckgLHeis D) t X).continuousAt
  have hdom : ∀ t ∈ Set.Ici (0 : ℝ), ‖evolveHeis D t X‖ ≤ (C_dec * K_int) * ((1 + t) ^ 2)⁻¹ := by
    intro t ht
    have ht0 : 0 ≤ t := Set.mem_Ici.mp ht
    have h1 := hdecay t ht0
    have h2 := hKint t ht0
    have hpos : 0 < (1 + t) ^ 2 := by positivity
    have h3 : Real.exp (-c_dec * t ^ θ_p) ≤ K_int * ((1 + t) ^ 2)⁻¹ := by
      have hexp_le : Real.exp (-c_dec * t ^ θ_p) ≤ Real.exp (-(c_dec / 2) * t ^ θ_p) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.rpow_nonneg ht0 θ_p])
      rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
      exact le_trans (mul_le_mul_of_nonneg_left hexp_le hpos.le) h2
    calc ‖evolveHeis D t X‖ = opNorm (evolveHeis D t X) := rfl
      _ ≤ C_dec * Real.exp (-c_dec * t ^ θ_p) := h1
      _ ≤ C_dec * (K_int * ((1 + t) ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h3 hC_dec.le
      _ = (C_dec * K_int) * ((1 + t) ^ 2)⁻¹ := by ring
  have hint_X : MeasureTheory.IntegrableOn (fun t : ℝ => evolveHeis D t X) (Set.Ici (0 : ℝ)) := by
    refine (hint_inv.const_mul (C_dec * K_int)).mono' hcont_ev.aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
    exact hdom t ht
  refine ⟨hint_X, ?_⟩
  intro P
  have hP_norm : opNorm P ≤ C_dec * K_int := by
    calc opNorm P = ‖∫ t in Set.Ici (0 : ℝ), evolveHeis D t X‖ := rfl
      _ ≤ ∫ t in Set.Ici (0 : ℝ), ‖evolveHeis D t X‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ici (0 : ℝ), (C_dec * K_int) * ((1 + t) ^ 2)⁻¹ :=
          MeasureTheory.setIntegral_mono_on hint_X.norm (hint_inv.const_mul _) measurableSet_Ici hdom
      _ = (C_dec * K_int) * ∫ t in Set.Ici (0 : ℝ), ((1 + t) ^ 2)⁻¹ :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ (C_dec * K_int) * 1 := mul_le_mul_of_nonneg_left hint_le1 (by positivity)
      _ = C_dec * K_int := mul_one _
  refine ⟨(hP_norm.trans ?_).trans hCp1_le, fun R => ?_⟩
  · rw [hCp1_eq]
    exact le_mul_of_one_le_right (mul_pos hC_dec hKint_pos).le (Real.one_le_exp (by positivity))
  by_cases hR4 : R < 4
  · refine ⟨0, ?_⟩
    have h0 : embedOp (Finset.filter_subset _ _) (0 : Op d q (ball Λ x R)) = 0 := embedOp_zero _
    change opNorm (P - embedOp (Finset.filter_subset _ _) (0 : Op d q (ball Λ x R))) ≤ _
    rw [h0, sub_zero]
    have hexp_ge : Real.exp (-4 * c_p) ≤ Real.exp (-c_p * (R : ℝ) ^ θ_p) := by
      apply Real.exp_le_exp.mpr
      have hR_le : (R : ℝ) ^ θ_p ≤ 4 := by
        have h1 : (R : ℝ) ≤ 4 := by exact_mod_cast hR4.le
        calc (R : ℝ) ^ θ_p ≤ (4 : ℝ) ^ θ_p := Real.rpow_le_rpow (Nat.cast_nonneg R) h1 hθp_pos.le
          _ ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hθp_le1
          _ = 4 := Real.rpow_one 4
      nlinarith
    calc opNorm P ≤ C_dec * K_int := hP_norm
      _ = C_p1 * Real.exp (-4 * c_p) := by rw [hCp1_eq, mul_assoc, ← Real.exp_add]; simp
      _ ≤ C_p * Real.exp (-c_p * (R : ℝ) ^ θ_p) :=
          mul_le_mul hCp1_le hexp_ge (Real.exp_pos _).le hCp_pos.le
  push Not at hR4
  obtain ⟨Xr, hXr⟩ := hX_tail (R / 4)
  let I' := scaleIncidentInteraction I y s hs
  have hD_eq : D = inducedHam I' Λ := (inducedHam_scaleIncidentInteraction I Λ y s hs).symm
  have hdecay' : ∀ t : ℝ, 0 ≤ t → opNorm (evolveHeis (inducedHam I' Λ) t X) ≤ C_dec * Real.exp (-c_dec * t ^ θ_p) := by
    rw [← hD_eq]; exact hdecay
  have hint_X' : MeasureTheory.IntegrableOn (fun t : ℝ => evolveHeis (inducedHam I' Λ) t X) (Set.Ici (0 : ℝ)) := by
    rw [← hD_eq]; exact hint_X
  have hCp2_le' : C_dec * K_int + c_T * C_x * K_R1 +
      2 * C_cut * (3 : ℝ) ^ d * (2 * C_x) * max 1 c_T ^ 2 * K_R2 * Real.exp c_cut ≤ C_p := by
    rwa [← hCp2_eq]
  have hres := lem_7_1_part_b_large_R (C_p := C_p) CDL hC_cut hv_cut hc_cut hCx hcx hθx0 hθp_pos hθp_le1 hθp_le_x
    hC_dec hc_dec hKint_pos rfl hcp1 hcp2 hcp3 hKint hint_inv hint_le1 hR1 hR2
    hCp2_le' hcut hX_norm hdecay' hint_X' hR4 hXr
  rwa [← hD_eq] at hres

/-- **Proof of Lemma 7.1 (Regional relaxation and Poisson integral)** from Proposition 6.3. -/
theorem lem_7_1_regional_relaxation_and_poisson_from_prop63 {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (LR : PropagationFacts d q r₀ J) (FA : HyperbolicFourierFacts)
    (CDL : SamplerFacts d q r₀ J)
    (hProp63_part2 : ∃ C' k' : ℝ, 0 < C' ∧ 0 ≤ k' ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
        ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          let D := partialInsertionHam I Λ y s
          ∀ (Y : Op d q Λ), Y.IsHermitian →
            homEnt (gibbsState D) Y ≤
              C' * (1 + Real.log (2 * (Λ.card : ℝ))) ^ k' * ckgDirichlet D Y) :
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
        ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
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
          ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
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
                  C_p * Real.exp (-c_p * (R : ℝ) ^ θ_p)) :=
  have hA := lem_7_1_part_a_from_prop63 Fam LR FA CDL hProp63_part2
  ⟨hA, lem_7_1_part_b_from_part_a Fam LR FA CDL hA⟩

end Lemma71Main

end QuantumThermalization
