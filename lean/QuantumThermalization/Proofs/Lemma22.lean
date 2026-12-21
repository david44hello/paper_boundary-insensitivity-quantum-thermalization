-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Defs.GaussianCKG
public import QuantumThermalization.Defs.ExternalInputs
import QuantumThermalization.Proofs.LatticeCore
import QuantumThermalization.Proofs.SpinAlgebraProps
import QuantumThermalization.Proofs.GibbsBounds
import QuantumThermalization.Proofs.SitewiseWiring
import QuantumThermalization.Proofs.MatrixTraceProps
import QuantumThermalization.Proofs.ExteriorCut

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Lemma 2.2 (One insertion)

Proves `proof_lem_2_2_one_insertion` from `SpectralFlowInputs` and `HasExpScreening Fam`
on concrete `Op d q Λ = Matrix (Config d q Λ) (Config d q Λ) ℂ` for an arbitrary
restriction-closed family `Fam : SystemFamily d q r₀ J`, arbitrary fixed perturbation
radius `r_V : ℕ`, and arbitrary norm bound `J_V ≥ 0`.
-/

public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

section Helpers

private lemma trace_mul_im_eq_zero_of_herm {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace.im = 0 := by
  have hstar : star (A * B).trace = (A * B).trace := by
    calc star (A * B).trace = (A * B)ᴴ.trace := (Matrix.trace_conjTranspose (A * B)).symm
      _ = (Bᴴ * Aᴴ).trace := by rw [Matrix.conjTranspose_mul]
      _ = (B * A).trace := by rw [hA.eq, hB.eq]
      _ = (A * B).trace := Matrix.trace_mul_comm B A
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

private lemma real_ratio_sub_abs_le {N₁ N₂ D₁ D₂ B d₀ : ℝ}
    (hd₀ : 0 < d₀) (hB : 0 ≤ B) (hN₂ : |N₂| ≤ B) (hD₁ : d₀ ≤ D₁) (hD₂ : d₀ ≤ D₂) :
    |N₁ / D₁ - N₂ / D₂| ≤ |N₁ - N₂| / d₀ + (B / d₀ ^ 2) * |D₁ - D₂| := by
  have hD₁pos : 0 < D₁ := lt_of_lt_of_le hd₀ hD₁
  have hD₂pos : 0 < D₂ := lt_of_lt_of_le hd₀ hD₂
  have hdiff : N₁ / D₁ - N₂ / D₂ = (N₁ - N₂) / D₁ + N₂ * (D₂ - D₁) / (D₁ * D₂) := by
    field_simp; ring
  rw [hdiff]
  calc |(N₁ - N₂) / D₁ + N₂ * (D₂ - D₁) / (D₁ * D₂)|
      ≤ |(N₁ - N₂) / D₁| + |N₂ * (D₂ - D₁) / (D₁ * D₂)| := abs_add_le _ _
    _ = |N₁ - N₂| / D₁ + |N₂| * |D₁ - D₂| / (D₁ * D₂) := by
        rw [abs_div, abs_div, abs_mul, abs_sub_comm D₂ D₁,
          abs_of_pos hD₁pos, abs_of_pos (mul_pos hD₁pos hD₂pos)]
    _ ≤ |N₁ - N₂| / d₀ + B * |D₁ - D₂| / (d₀ * d₀) := by
        apply add_le_add
        · exact div_le_div_of_nonneg_left (abs_nonneg _) hd₀ hD₁
        · have hnum : |N₂| * |D₁ - D₂| ≤ B * |D₁ - D₂| :=
            mul_le_mul_of_nonneg_right hN₂ (abs_nonneg _)
          have hden : d₀ * d₀ ≤ D₁ * D₂ :=
            mul_le_mul hD₁ hD₂ hd₀.le hD₁pos.le
          exact le_trans (div_le_div_of_nonneg_right hnum (mul_pos hD₁pos hD₂pos).le)
            (div_le_div_of_nonneg_left (mul_nonneg hB (abs_nonneg _)) (mul_pos hd₀ hd₀) hden)
    _ = |N₁ - N₂| / d₀ + (B / d₀ ^ 2) * |D₁ - D₂| := by ring

/-- Explicit polynomial-times-exponential absorption: for any `d : ℕ`, `a ≥ 0`, `α > 0`,
there exists `C > 0` such that `(1 + (2r + 1)^d)^a * exp(-α r) ≤ C` for all `r : ℕ`. -/
private lemma poly_ball_exp_bound (d : ℕ) (a α : ℝ) (_ha : 0 ≤ a) (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ,
      (1 + ((2 * r + 1) ^ d : ℝ)) ^ a * Real.exp (-α * (r : ℝ)) ≤ C := by
  let m : ℕ := Nat.ceil a
  let k : ℕ := d * m
  let β : ℝ := α / 2
  have hβ : 0 < β := half_pos hα
  let C : ℝ := (2 : ℝ) ^ m * ((Nat.factorial k : ℝ) / β ^ k) * Real.exp β
  have hCpos : 0 < C := by positivity
  refine ⟨C, hCpos, fun r => ?_⟩
  have hbase : 1 ≤ (1 + ((2 * r + 1) ^ d : ℝ)) := by
    have : (0 : ℝ) ≤ ((2 * r + 1) ^ d : ℝ) := by positivity
    linarith
  have hrpow : (1 + ((2 * r + 1) ^ d : ℝ)) ^ a ≤ (1 + ((2 * r + 1) ^ d : ℝ)) ^ (m : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hbase (Nat.le_ceil a)
  have hpow_le : (1 + ((2 * r + 1) ^ d : ℝ)) ^ m ≤ (2 : ℝ) ^ m * ((2 * (r : ℝ) + 1) ^ k) := by
    have h1 : 1 + ((2 * r + 1) ^ d : ℝ) ≤ 2 * (2 * (r : ℝ) + 1) ^ d := by
      have hge1 : (1 : ℝ) ≤ (2 * (r : ℝ) + 1) ^ d := by
        exact one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) r])
      linarith
    calc (1 + ((2 * r + 1) ^ d : ℝ)) ^ m
        ≤ (2 * (2 * (r : ℝ) + 1) ^ d) ^ m := pow_le_pow_left₀ (by linarith) h1 m
      _ = (2 : ℝ) ^ m * (((2 * (r : ℝ) + 1) ^ d) ^ m) := mul_pow _ _ _
      _ = (2 : ℝ) ^ m * ((2 * (r : ℝ) + 1) ^ k) := by rw [← pow_mul]
  have hfact : (β * (2 * (r : ℝ) + 1)) ^ k / (Nat.factorial k : ℝ) ≤
      Real.exp (β * (2 * (r : ℝ) + 1)) :=
    Real.pow_div_factorial_le_exp _ (by positivity) k
  have hpow_exp : (2 * (r : ℝ) + 1) ^ k ≤
      ((Nat.factorial k : ℝ) / β ^ k) * Real.exp (β * (2 * (r : ℝ) + 1)) := by
    rw [mul_pow] at hfact
    have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
    have hβk_pos : (0 : ℝ) < β ^ k := by positivity
    rw [div_le_iff₀ hfac_pos] at hfact
    calc (2 * (r : ℝ) + 1) ^ k
        = (β ^ k * (2 * (r : ℝ) + 1) ^ k) / β ^ k := by field_simp
      _ ≤ (Real.exp (β * (2 * (r : ℝ) + 1)) * (Nat.factorial k : ℝ)) / β ^ k :=
          div_le_div_of_nonneg_right hfact hβk_pos.le
      _ = ((Nat.factorial k : ℝ) / β ^ k) * Real.exp (β * (2 * (r : ℝ) + 1)) := by ring
  have hexp_mul : Real.exp (β * (2 * (r : ℝ) + 1)) * Real.exp (-α * (r : ℝ)) = Real.exp β := by
    rw [← Real.exp_add]
    congr 1; dsimp only [β]; ring
  calc (1 + ((2 * r + 1) ^ d : ℝ)) ^ a * Real.exp (-α * (r : ℝ))
      ≤ (1 + ((2 * r + 1) ^ d : ℝ)) ^ (m : ℝ) * Real.exp (-α * (r : ℝ)) :=
        mul_le_mul_of_nonneg_right hrpow (Real.exp_pos _).le
    _ = (1 + ((2 * r + 1) ^ d : ℝ)) ^ m * Real.exp (-α * (r : ℝ)) := by rw [Real.rpow_natCast]
    _ ≤ ((2 : ℝ) ^ m * (2 * (r : ℝ) + 1) ^ k) * Real.exp (-α * (r : ℝ)) :=
        mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
    _ ≤ ((2 : ℝ) ^ m * (((Nat.factorial k : ℝ) / β ^ k) *
          Real.exp (β * (2 * (r : ℝ) + 1)))) * Real.exp (-α * (r : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left hpow_exp (by positivity)
    _ = (2 : ℝ) ^ m * ((Nat.factorial k : ℝ) / β ^ k) *
          (Real.exp (β * (2 * (r : ℝ) + 1)) * Real.exp (-α * (r : ℝ))) := by ring
    _ = C := by rw [hexp_mul]

/-- Spectral-flow expectation identity: if `matExp (-(D₀ + Vs)) = Os * matExp (-D₀) * Osᴴ`
with `Os * OsInv = 1` and `opNorm OsInv ≤ M`, then for any Hermitian `A` and Hermitian `D₀`,
`Re Tr(A * σ(D₀ + Vs)) = Re Tr((Osᴴ * A * Os) * σ(D₀)) / Re Tr((Osᴴ * Os) * σ(D₀))`. -/
private lemma re_trace_gibbsState_spectral_flow {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {D₀ Vs Os OsInv A : Matrix n n ℂ} {M : ℝ}
    (hD₀ : D₀.IsHermitian) (hA : A.IsHermitian) (hM : 0 < M)
    (hInv : OsInv * Os = 1) (hNorm : opNorm OsInv ≤ M)
    (hflow : matExp (-(D₀ + Vs)) = Os * matExp (-D₀) * Osᴴ) :
    Complex.re (A * gibbsState (D₀ + Vs)).trace =
      Complex.re ((Osᴴ * A * Os) * gibbsState D₀).trace /
      Complex.re ((Osᴴ * Os) * gibbsState D₀).trace := by
  have hσ₀ : IsState (gibbsState D₀) := gibbsState_isState hD₀
  have hZ₀_ne : (matExp (-D₀)).trace ≠ 0 := by
    rw [matExp_neg_eq_gibbsUnnorm hD₀]
    obtain ⟨htr, hpos⟩ := gibbsUnnorm_trace_pos hD₀
    rw [htr]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have hmat_eq : matExp (-D₀) = (matExp (-D₀)).trace • gibbsState D₀ := by
    unfold gibbsState
    rw [smul_smul, mul_inv_cancel₀ hZ₀_ne, one_smul]
  have hflow_σ : matExp (-(D₀ + Vs)) = (matExp (-D₀)).trace • (Os * gibbsState D₀ * Osᴴ) := by
    have h1 : Os * matExp (-D₀) * Osᴴ = Os * ((matExp (-D₀)).trace • gibbsState D₀) * Osᴴ :=
      congrArg (fun M => Os * M * Osᴴ) hmat_eq
    rw [hflow, h1, Matrix.mul_smul, Matrix.smul_mul]
  have htr_num : (Os * gibbsState D₀ * Osᴴ).trace = (Osᴴ * Os * gibbsState D₀).trace := by
    calc (Os * gibbsState D₀ * Osᴴ).trace
        = (Osᴴ * (Os * gibbsState D₀)).trace := Matrix.trace_mul_comm _ _
      _ = (Osᴴ * Os * gibbsState D₀).trace := by rw [Matrix.mul_assoc]
  have hden_im : (Osᴴ * Os * gibbsState D₀).trace.im = 0 :=
    trace_mul_im_eq_zero_of_herm (Matrix.isHermitian_conjTranspose_mul_self Os) hσ₀.1.isHermitian
  have hden_re_pos : 0 < (Osᴴ * Os * gibbsState D₀).trace.re :=
    lt_of_lt_of_le (by positivity) (re_trace_conj_ge_of_inv_opNorm hM hInv hNorm hσ₀)
  have hden_eq_real : (Osᴴ * Os * gibbsState D₀).trace =
      (((Osᴴ * Os * gibbsState D₀).trace.re : ℝ) : ℂ) :=
    Complex.ext rfl (by simp [hden_im])
  have hden_ne : (Osᴴ * Os * gibbsState D₀).trace ≠ 0 := by
    rw [hden_eq_real]
    exact Complex.ofReal_ne_zero.mpr hden_re_pos.ne'
  have hσs : gibbsState (D₀ + Vs) =
      ((Osᴴ * Os * gibbsState D₀).trace)⁻¹ • (Os * gibbsState D₀ * Osᴴ) := by
    change (matExp (-(D₀ + Vs))).trace⁻¹ • matExp (-(D₀ + Vs)) = _
    rw [hflow_σ, Matrix.trace_smul, smul_eq_mul, htr_num, mul_inv, smul_smul]
    congr 1
    field_simp [hZ₀_ne, hden_ne]
  have hAOs_herm : (Osᴴ * A * Os).IsHermitian := by
    change (Osᴴ * A * Os)ᴴ = Osᴴ * A * Os
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hA.eq, Matrix.mul_assoc]
  have hA_tr : (A * (Os * gibbsState D₀ * Osᴴ)).trace = ((Osᴴ * A * Os) * gibbsState D₀).trace := by
    calc (A * (Os * gibbsState D₀ * Osᴴ)).trace
        = ((A * Os * gibbsState D₀) * Osᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Osᴴ * (A * Os * gibbsState D₀)).trace := Matrix.trace_mul_comm _ _
      _ = ((Osᴴ * A * Os) * gibbsState D₀).trace := by simp only [Matrix.mul_assoc]
  rw [hσs, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hA_tr]
  conv_lhs => rw [hden_eq_real]
  rw [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, inv_mul_eq_div]

private lemma config_nonempty (d q : ℕ) (Λ : Finset (Site d)) : Nonempty (Config d q Λ) :=
  ⟨fun _ => ⟨0, by positivity⟩⟩

end Helpers

/-- **Proof of Lemma 2.2 (One insertion):** exponential screening on any restriction-closed
family `Fam` persists upon adding `s V` (`|s| ≤ 1`, `‖V‖ ≤ J_V`, `supp V ⊆ B_y(r_V)`). -/
theorem lem_2_2_one_insertion_proved {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J) (LR : LiebRobinsonInputs d q r₀ J)
    (SF : SpectralFlowInputs)
    (hScreen : HasExpScreening Fam) (r_V : ℕ) (J_V : ℝ) (hJV : 0 ≤ J_V) :
    ∃ C c a : ℝ, 0 < C ∧ 0 < c ∧ 0 ≤ a ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
        ∀ (y : Site d) (_hy : y ∈ Λ) (V : Op d q (ball Λ y r_V)) (s : ℝ),
          V.IsHermitian → opNorm V ≤ J_V → |s| ≤ 1 →
          ∀ (X E : Finset (Site d)) (_hX : X ⊆ Λ) (hE : E ⊆ Λ),
            X.Nonempty → E.Nonempty → Disjoint X E →
            ∀ (K : Op d q E), K.IsHermitian →
              let Ds := inducedHam I Λ + ((s : ℂ)) • embedOp (Finset.filter_subset _ _) V
              trNorm (partialTrace (X := X) (gibbsState (Ds + embedOp hE K) - gibbsState Ds)) ≤
                C * (X.card : ℝ) ^ a * Real.exp (-c * (setDist X E : ℝ)) := by
  obtain ⟨C₀, c₀, a₀, hC₀, hc₀, ha₀, hScr⟩ := hScreen
  obtain ⟨C_sf, c_sf, hC_sf, hc_sf, hSF⟩ := spectral_flow_factor_proved LR SF r_V J_V hJV
  let c : ℝ := min (c₀ / 12) (c_sf / 8)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hc_le_c0_12 : c ≤ c₀ / 12 := min_le_left _ _
  have hc_le_csf_8 : c ≤ c_sf / 8 := min_le_right _ _
  obtain ⟨C_poly, hC_poly_pos, hpoly⟩ := poly_ball_exp_bound d a₀ (c₀ / 2) ha₀ (by positivity)
  let R_thr : ℕ := max (8 * r_V + 48) 48
  let M : ℝ := Real.exp (J_V / 2)
  have hM_pos : 0 < M := Real.exp_pos _
  have hM_ge1 : 1 ≤ M := Real.one_le_exp (by linarith)
  let d₀ : ℝ := M⁻¹ ^ 2
  have hd₀_pos : 0 < d₀ := by positivity
  let K_err : ℝ := (2 * M * C_sf) * (1 / d₀ + (M ^ 2) / d₀ ^ 2)
  have hK_err_nonneg : 0 ≤ K_err := by positivity
  let K_scr : ℝ := (M ^ 2 / d₀ + M ^ 4 / d₀ ^ 2) * C₀ * C_poly * Real.exp (c₀ / 6)
  have hK_scr_pos : 0 < K_scr := by positivity
  let C : ℝ := max (2 * Real.exp (c * (R_thr : ℝ)))
    (max (2 * C₀ * Real.exp (c₀ / 2)) (2 * K_err * Real.exp (c_sf) + K_scr))
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, c, a₀, hC_pos, hc, ha₀, ?_⟩
  intro I Λ hFam y hy V s hV hVnorm hs X E hX hE hXne hEne hDisj K hK
  have : Nonempty (Config d q Λ) := config_nonempty d q Λ
  have : Nonempty (Config d q X) := config_nonempty d q X
  set D := inducedHam I Λ
  set Vs : Op d q Λ := ((s : ℂ)) • embedOp (Finset.filter_subset _ _) V
  set Ds := D + Vs
  have hD_herm : D.IsHermitian := inducedHam_isHermitian I Λ
  have hBvSub : ball Λ y r_V ⊆ Λ := Finset.filter_subset _ _
  have hVs_herm : Vs.IsHermitian := by
    change ((((s : ℝ) : ℂ) • embedOp hBvSub V))ᴴ = ((s : ℝ) : ℂ) • embedOp hBvSub V
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      embedOp_conjTranspose, hV.eq]
  have hDs_herm : Ds.IsHermitian := hD_herm.add hVs_herm
  have hK_emb_herm : (embedOp hE K).IsHermitian := embedOp_isHermitian hE hK
  have hDsK_herm : (Ds + embedOp hE K).IsHermitian := hDs_herm.add hK_emb_herm
  have hXcard_ge1 : (1 : ℝ) ≤ (X.card : ℝ) := by
    exact_mod_cast Finset.one_le_card.mpr hXne
  have hXpow_ge1 : (1 : ℝ) ≤ (X.card : ℝ) ^ a₀ := Real.one_le_rpow hXcard_ge1 ha₀
  set R := setDist X E
  -- Case 1: Bounded distance `R < R_thr`
  by_cases hRsmall : R < R_thr
  · have hst1 : IsState (partialTrace (X := X) (gibbsState (Ds + embedOp hE K))) :=
      partialTrace_isState hX (gibbsState_isState hDsK_herm)
    have hst2 : IsState (partialTrace (X := X) (gibbsState Ds)) :=
      partialTrace_isState hX (gibbsState_isState hDs_herm)
    have htr2 : trNorm (partialTrace (X := X) (gibbsState (Ds + embedOp hE K) - gibbsState Ds)) ≤ 2 := by
      rw [partialTrace_sub]
      calc trNorm (partialTrace (X := X) (gibbsState (Ds + embedOp hE K)) -
              partialTrace (X := X) (gibbsState Ds))
          ≤ trNorm (partialTrace (X := X) (gibbsState (Ds + embedOp hE K))) +
            trNorm (partialTrace (X := X) (gibbsState Ds)) :=
            trNorm_sub_le hst1.1.isHermitian hst2.1.isHermitian
        _ = 1 + 1 := by rw [trNorm_isState hst1, trNorm_isState hst2]
        _ = 2 := by norm_num
    have hRle : (R : ℝ) ≤ (R_thr : ℝ) := by exact_mod_cast hRsmall.le
    have hexp_ge : 1 ≤ Real.exp (c * (R_thr : ℝ)) * Real.exp (-c * (R : ℝ)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    have hC1 : 2 * Real.exp (c * (R_thr : ℝ)) ≤ C := le_max_left _ _
    calc trNorm (partialTrace (X := X) (gibbsState (Ds + embedOp hE K) - gibbsState Ds))
        ≤ 2 := htr2
      _ ≤ 2 * (Real.exp (c * (R_thr : ℝ)) * Real.exp (-c * (R : ℝ))) := by linarith
      _ = (2 * Real.exp (c * (R_thr : ℝ))) * 1 * Real.exp (-c * (R : ℝ)) := by ring
      _ ≤ C * (X.card : ℝ) ^ a₀ * Real.exp (-c * (R : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact mul_le_mul hC1 hXpow_ge1 zero_le_one hC_pos.le
  -- Now `R_thr ≤ R`
  push Not at hRsmall
  have hR_ge_rv : 8 * r_V + 48 ≤ R := le_trans (le_max_left _ _) hRsmall
  have hR_ge_48 : 48 ≤ R := le_trans (le_max_right _ _) hRsmall
  -- Split on whether `setDist {y} E ≤ R / 3`
  by_cases hyE : setDist {y} E ≤ R / 3
  · -- Case 2: Defect `y` is close to `E`; merge `B_y(r_V)` into `E' = E ∪ ball Λ y r_V`
    let Bv := ball Λ y r_V
    let E' := E ∪ Bv
    have hE'sub : E' ⊆ Λ := Finset.union_subset hE (Finset.filter_subset _ _)
    have hE'ne : E'.Nonempty := hEne.mono Finset.subset_union_left
    obtain ⟨y0, hy0, e₀, he₀E, he₀_eq⟩ :=
      (proof_core_lattice_and_coloring.2.1 d ({y} : Finset (Site d)) E (Finset.singleton_nonempty y) hEne).2
    have hy0_eq : y0 = y := Finset.mem_singleton.mp hy0
    rw [hy0_eq] at he₀_eq
    have hye₀ : l1Dist y e₀ ≤ R / 3 := by rwa [he₀_eq]
    have hdist_E' : ∀ x ∈ X, ∀ z ∈ E', R / 2 ≤ l1Dist x z := by
      intro x hx z hz
      rcases Finset.mem_union.mp hz with hzE | hzB
      · have hle : R ≤ l1Dist x z :=
          (proof_core_lattice_and_coloring.2.1 d X E hXne hEne).1 x hx z hzE
        omega
      · have hyz : l1Dist y z ≤ r_V := (Finset.mem_filter.mp hzB).2
        have hzy : l1Dist z y ≤ r_V := by
          rw [(proof_core_lattice_and_coloring.1 d z y y).2.1]; exact hyz
        have hxe₀ : R ≤ l1Dist x e₀ :=
          (proof_core_lattice_and_coloring.2.1 d X E hXne hEne).1 x hx e₀ he₀E
        have htri1 : l1Dist x e₀ ≤ l1Dist x z + l1Dist z e₀ :=
          (proof_core_lattice_and_coloring.1 d x z e₀).2.2.1
        have htri2 : l1Dist z e₀ ≤ l1Dist z y + l1Dist y e₀ :=
          (proof_core_lattice_and_coloring.1 d z y e₀).2.2.1
        omega
    have hDisj' : Disjoint X E' := by
      rw [Finset.disjoint_left]
      intro x hxX hxE'
      have hge := hdist_E' x hxX x hxE'
      rw [(proof_core_lattice_and_coloring.1 d x x x).1] at hge
      omega
    have hsetDist' : R / 2 ≤ setDist X E' := by
      obtain ⟨x, hxX, z, hzE', hxz⟩ := (proof_core_lattice_and_coloring.2.1 d X E' hXne hE'ne).2
      rw [← hxz]; exact hdist_E' x hxX z hzE'
    -- Lift `Vs` and `embedOp hE K` to `E'`
    let VsE' : Op d q E' := ((s : ℂ)) • embedOp (Finset.subset_union_right (s₁ := E) (s₂ := Bv)) V
    let KE' : Op d q E' := embedOp (Finset.subset_union_left (s₁ := E) (s₂ := Bv)) K
    have hVs_eq : Vs = embedOp hE'sub VsE' := by
      change ((s : ℂ)) • embedOp hBvSub V = embedOp hE'sub VsE'
      dsimp only [VsE']
      rw [embedOp_smul, ← embedOp_trans (Finset.subset_union_right (s₁ := E) (s₂ := Bv)) hE'sub V]
    have hK_eq : embedOp hE K = embedOp hE'sub KE' := by
      dsimp only [KE']
      rw [← embedOp_trans (Finset.subset_union_left (s₁ := E) (s₂ := Bv)) hE'sub K]
    have hVsE'_herm : VsE'.IsHermitian := by
      change ((((s : ℝ) : ℂ) • embedOp _ V))ᴴ = _
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        (embedOp_isHermitian _ hV).eq]
    have hKE'_herm : KE'.IsHermitian := embedOp_isHermitian _ hK
    have h1 := hScr I Λ hFam X E' hX hE'sub hXne hE'ne hDisj' (VsE' + KE') (hVsE'_herm.add hKE'_herm)
    have h2 := hScr I Λ hFam X E' hX hE'sub hXne hE'ne hDisj' VsE' hVsE'_herm
    have hDsK_eq : Ds + embedOp hE K = D + embedOp hE'sub (VsE' + KE') := by
      rw [embedOp_add, ← hVs_eq, ← hK_eq, add_assoc]
    have hDs_eq : Ds = D + embedOp hE'sub VsE' := by
      rw [← hVs_eq]
    have hsplit : partialTrace (X := X) (gibbsState (Ds + embedOp hE K) - gibbsState Ds) =
        partialTrace (X := X) (gibbsState (Ds + embedOp hE K) - gibbsState D) -
        partialTrace (X := X) (gibbsState Ds - gibbsState D) := by
      rw [← partialTrace_sub]; congr 1; abel
    have htri : trNorm (partialTrace (X := X) (gibbsState (Ds + embedOp hE K) - gibbsState Ds)) ≤
        2 * C₀ * (X.card : ℝ) ^ a₀ * Real.exp (-c₀ * (setDist X E' : ℝ)) := by
      rw [hsplit]
      have hH1 : (partialTrace (X := X) (gibbsState (Ds + embedOp hE K) - gibbsState D)).IsHermitian :=
        partialTrace_isHermitian ((gibbsState_isState hDsK_herm).1.isHermitian.sub
          (gibbsState_isState hD_herm).1.isHermitian)
      have hH2 : (partialTrace (X := X) (gibbsState Ds - gibbsState D)).IsHermitian :=
        partialTrace_isHermitian ((gibbsState_isState hDs_herm).1.isHermitian.sub
          (gibbsState_isState hD_herm).1.isHermitian)
      calc trNorm _ ≤ trNorm (partialTrace (X := X) (gibbsState (Ds + embedOp hE K) - gibbsState D)) +
              trNorm (partialTrace (X := X) (gibbsState Ds - gibbsState D)) := trNorm_sub_le hH1 hH2
        _ ≤ C₀ * (X.card : ℝ) ^ a₀ * Real.exp (-c₀ * (setDist X E' : ℝ)) +
            C₀ * (X.card : ℝ) ^ a₀ * Real.exp (-c₀ * (setDist X E' : ℝ)) := by
            rw [hDsK_eq, hDs_eq]; exact add_le_add h1 h2
        _ = 2 * C₀ * (X.card : ℝ) ^ a₀ * Real.exp (-c₀ * (setDist X E' : ℝ)) := by ring
    have hRhalf : ((R : ℝ) - 1) / 2 ≤ (setDist X E' : ℝ) := by
      have hnat : R ≤ 2 * (R / 2) + 1 := by omega
      have h1 : (R : ℝ) ≤ 2 * ((R / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
      have h2 : ((R / 2 : ℕ) : ℝ) ≤ (setDist X E' : ℝ) := by exact_mod_cast hsetDist'
      linarith
    have hexp_cmp : Real.exp (-c₀ * (setDist X E' : ℝ)) ≤
        Real.exp (c₀ / 2) * Real.exp (-c * (R : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hc2 : c ≤ c₀ / 2 := le_trans hc_le_c0_12 (by linarith)
      nlinarith [Nat.cast_nonneg (α := ℝ) R]
    have hC2 : 2 * C₀ * Real.exp (c₀ / 2) ≤ C :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    calc trNorm (partialTrace (X := X) (gibbsState (Ds + embedOp hE K) - gibbsState Ds))
        ≤ 2 * C₀ * (X.card : ℝ) ^ a₀ * Real.exp (-c₀ * (setDist X E' : ℝ)) := htri
      _ ≤ 2 * C₀ * (X.card : ℝ) ^ a₀ * (Real.exp (c₀ / 2) * Real.exp (-c * (R : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_cmp (by positivity)
      _ = (2 * C₀ * Real.exp (c₀ / 2)) * (X.card : ℝ) ^ a₀ * Real.exp (-c * (R : ℝ)) := by ring
      _ ≤ C * (X.card : ℝ) ^ a₀ * Real.exp (-c * (R : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_right hC2 (by positivity)
  · -- Case 3: Defect `y` is far from `E` (`R / 3 < setDist {y} E`); apply spectral flow on `B = B_y(R/8)`
    push Not at hyE
    let r : ℕ := R / 8
    have hr_ge : r_V ≤ r := by omega
    let B : Finset (Site d) := ball Λ y r
    have hBsub : B ⊆ Λ := Finset.filter_subset _ _
    have hdist_BE : ∀ z ∈ B, ∀ e ∈ E, R / 6 ≤ l1Dist z e := by
      intro z hz e he
      have hyz : l1Dist y z ≤ r := (Finset.mem_filter.mp hz).2
      have hye : setDist {y} E ≤ l1Dist y e :=
        (proof_core_lattice_and_coloring.2.1 d {y} E (Finset.singleton_nonempty y) hEne).1
          y (Finset.mem_singleton_self y) e he
      have htri : l1Dist y e ≤ l1Dist y z + l1Dist z e :=
        (proof_core_lattice_and_coloring.1 d y z e).2.2.1
      omega
    have hDisjBE : Disjoint B E := by
      rw [Finset.disjoint_left]
      intro z hzB hzE
      have hge := hdist_BE z hzB z hzE
      rw [(proof_core_lattice_and_coloring.1 d z z z).1] at hge
      omega
    let XB : Finset (Site d) := X ∪ B
    have hXBsub : XB ⊆ Λ := Finset.union_subset hX hBsub
    have hXBne : XB.Nonempty := hXne.mono Finset.subset_union_left
    have hDisjXBE : Disjoint XB E := Finset.disjoint_union_left.mpr ⟨hDisj, hDisjBE⟩
    have hsetDist_XB : R / 6 ≤ setDist XB E := by
      obtain ⟨z, hzXB, e, heE, hze⟩ := (proof_core_lattice_and_coloring.2.1 d XB E hXBne hEne).2
      rw [← hze]
      rcases Finset.mem_union.mp hzXB with hzX | hzB
      · have hR : R ≤ l1Dist z e :=
          (proof_core_lattice_and_coloring.2.1 d X E hXne hEne).1 z hzX e heE
        omega
      · exact hdist_BE z hzB e heE
    -- Obtain the ONE common `K`-independent localized spectral-flow factor `(OsB, OsBInv)` on `B`
    obtain ⟨OsB, OsBInv, hOsB_mul, hOsB_mul', hOsB_norm, hOsBInv_norm, hSF_K⟩ :=
      hSF I Λ y hy r hr_ge V s hV hVnorm hs
    -- Apply `hSF_K` to `K` and to `0`
    obtain ⟨Os₁, Os₁Inv, _, hOs₁_inv, hflow₁, hOs₁_norm, hOs₁Inv_norm, hOs₁_err⟩ :=
      hSF_K E hE K hK hDisjBE
    obtain ⟨Os₀, Os₀Inv, _, hOs₀_inv, hflow₀, hOs₀_norm, hOs₀Inv_norm, hOs₀_err⟩ :=
      hSF_K E hE 0 Matrix.isHermitian_zero hDisjBE
    have hDK_eq : Ds + embedOp hE K = (D + embedOp hE K) + Vs := by dsimp only [Ds]; abel
    have hD0_eq : D + embedOp hE (0 : Op d q E) = D := by rw [embedOp_zero, add_zero]
    rw [hD0_eq] at hflow₀
    -- Choose sign unitary `A : Op d q X` achieving `trNorm (partialTrace (σ(Ds+K) - σ(Ds)))`
    have hDiff_herm : (partialTrace (X := X) (gibbsState (Ds + embedOp hE K) - gibbsState Ds)).IsHermitian :=
      partialTrace_isHermitian ((gibbsState_isState hDsK_herm).1.isHermitian.sub
        (gibbsState_isState hDs_herm).1.isHermitian)
    obtain ⟨A, hA_herm, _, hA_norm, htr_eq⟩ := trNorm_eq_re_trace_mul_unitary hDiff_herm
    let Ae : Op d q Λ := embedOp hX A
    have hAe_herm : Ae.IsHermitian := embedOp_isHermitian hX hA_herm
    have hAe_norm : opNorm Ae ≤ 1 := le_trans (opNorm_embedOp_le hX A) hA_norm
    let OsBe : Op d q Λ := embedOp hBsub OsB
    let OsBeInv : Op d q Λ := embedOp hBsub OsBInv
    have hOsBe_inv : OsBeInv * OsBe = 1 := by
      dsimp only [OsBeInv, OsBe]
      rw [← embedOp_mul, hOsB_mul', embedOp_one]
    have hOsBe_norm : opNorm OsBe ≤ M := le_trans (opNorm_embedOp_le hBsub OsB) hOsB_norm
    have hOsBeInv_norm : opNorm OsBeInv ≤ M := le_trans (opNorm_embedOp_le hBsub OsBInv) hOsBInv_norm
    -- Express the trace norm as a difference of real ratios
    have htr_re : trNorm (partialTrace (X := X) (gibbsState (Ds + embedOp hE K) - gibbsState Ds)) =
        Complex.re (Ae * gibbsState (Ds + embedOp hE K)).trace -
        Complex.re (Ae * gibbsState Ds).trace := by
      rw [htr_eq, trace_mul_partialTrace hX A, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    have hDK_herm : (D + embedOp hE K).IsHermitian := hD_herm.add hK_emb_herm
    have hratio₁ : Complex.re (Ae * gibbsState (Ds + embedOp hE K)).trace =
        Complex.re ((Os₁ᴴ * Ae * Os₁) * gibbsState (D + embedOp hE K)).trace /
        Complex.re ((Os₁ᴴ * Os₁) * gibbsState (D + embedOp hE K)).trace := by
      rw [hDK_eq]
      exact re_trace_gibbsState_spectral_flow hDK_herm hAe_herm hM_pos hOs₁_inv hOs₁Inv_norm hflow₁
    have hratio₀ : Complex.re (Ae * gibbsState Ds).trace =
        Complex.re ((Os₀ᴴ * Ae * Os₀) * gibbsState D).trace /
        Complex.re ((Os₀ᴴ * Os₀) * gibbsState D).trace :=
      re_trace_gibbsState_spectral_flow hD_herm hAe_herm hM_pos hOs₀_inv hOs₀Inv_norm hflow₀
    -- Helper to bound replacing `Os` by `OsBe` inside `Re Tr(Osᴴ * Ae * Os * σ) / Re Tr(Osᴴ * Os * σ)`
    have hrep_err : ∀ (Os OsInv : Op d q Λ) (ρ : Op d q Λ),
        IsState ρ → OsInv * Os = 1 → opNorm Os ≤ M → opNorm OsInv ≤ M →
        opNorm (Os - OsBe) ≤ C_sf * Real.exp (-c_sf * (r : ℝ)) →
        |Complex.re ((Osᴴ * Ae * Os) * ρ).trace / Complex.re ((Osᴴ * Os) * ρ).trace -
         Complex.re ((OsBeᴴ * Ae * OsBe) * ρ).trace / Complex.re ((OsBeᴴ * OsBe) * ρ).trace| ≤
          K_err * Real.exp (-c_sf * (r : ℝ)) := by
      intro Os OsInv ρ hρ hInv hOsn hOsinvn hOserr
      have hD₁ : d₀ ≤ Complex.re ((Osᴴ * Os) * ρ).trace :=
        re_trace_conj_ge_of_inv_opNorm hM_pos hInv hOsinvn hρ
      have hD₂ : d₀ ≤ Complex.re ((OsBeᴴ * OsBe) * ρ).trace :=
        re_trace_conj_ge_of_inv_opNorm hM_pos hOsBe_inv hOsBeInv_norm hρ
      have hN₂ : |Complex.re ((OsBeᴴ * Ae * OsBe) * ρ).trace| ≤ M ^ 2 := by
        calc |Complex.re ((OsBeᴴ * Ae * OsBe) * ρ).trace|
            ≤ opNorm (OsBeᴴ * Ae * OsBe) * trNorm ρ :=
              abs_re_trace_mul_le_opNorm_mul_trNorm _ hρ.1.isHermitian
          _ = opNorm (OsBeᴴ * Ae * OsBe) := by rw [trNorm_isState hρ, mul_one]
          _ ≤ (opNorm OsBeᴴ * opNorm Ae) * opNorm OsBe :=
              le_trans (opNorm_mul_le _ _)
                (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _))
          _ ≤ (M * 1) * M := by
              rw [opNorm_conjTranspose]
              have h1 : opNorm OsBe * opNorm Ae ≤ M * 1 :=
                mul_le_mul hOsBe_norm hAe_norm (opNorm_nonneg _) hM_pos.le
              exact mul_le_mul h1 hOsBe_norm (opNorm_nonneg _) (by positivity)
          _ = M ^ 2 := by ring
      have hdiff_num : |Complex.re ((Osᴴ * Ae * Os) * ρ).trace -
            Complex.re ((OsBeᴴ * Ae * OsBe) * ρ).trace| ≤
          2 * M * C_sf * Real.exp (-c_sf * (r : ℝ)) := by
        rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.sub_mul]
        have hdecomp : Osᴴ * Ae * Os - OsBeᴴ * Ae * OsBe =
            (Os - OsBe)ᴴ * Ae * Os + OsBeᴴ * Ae * (Os - OsBe) := by
          rw [Matrix.conjTranspose_sub]
          simp only [Matrix.sub_mul, Matrix.mul_sub]
          abel
        calc |Complex.re ((Osᴴ * Ae * Os - OsBeᴴ * Ae * OsBe) * ρ).trace|
            ≤ opNorm (Osᴴ * Ae * Os - OsBeᴴ * Ae * OsBe) * trNorm ρ :=
              abs_re_trace_mul_le_opNorm_mul_trNorm _ hρ.1.isHermitian
          _ = opNorm (Osᴴ * Ae * Os - OsBeᴴ * Ae * OsBe) := by rw [trNorm_isState hρ, mul_one]
          _ ≤ opNorm ((Os - OsBe)ᴴ * Ae * Os) + opNorm (OsBeᴴ * Ae * (Os - OsBe)) := by
              rw [hdecomp]; exact opNorm_add_le _ _
          _ ≤ (opNorm (Os - OsBe) * 1) * M + (M * 1) * opNorm (Os - OsBe) := by
              apply add_le_add
              · calc opNorm ((Os - OsBe)ᴴ * Ae * Os)
                    ≤ (opNorm (Os - OsBe)ᴴ * opNorm Ae) * opNorm Os :=
                      le_trans (opNorm_mul_le _ _)
                        (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _))
                  _ ≤ (opNorm (Os - OsBe) * 1) * M := by
                      rw [opNorm_conjTranspose]
                      exact mul_le_mul
                        (mul_le_mul_of_nonneg_left hAe_norm (opNorm_nonneg _))
                        hOsn (opNorm_nonneg _) (mul_nonneg (opNorm_nonneg _) zero_le_one)
              · calc opNorm (OsBeᴴ * Ae * (Os - OsBe))
                    ≤ (opNorm OsBeᴴ * opNorm Ae) * opNorm (Os - OsBe) :=
                      le_trans (opNorm_mul_le _ _)
                        (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _))
                  _ ≤ (M * 1) * opNorm (Os - OsBe) := by
                      rw [opNorm_conjTranspose]
                      exact mul_le_mul_of_nonneg_right
                        (mul_le_mul hOsBe_norm hAe_norm (opNorm_nonneg _) hM_pos.le)
                        (opNorm_nonneg _)
          _ = 2 * M * opNorm (Os - OsBe) := by ring
          _ ≤ 2 * M * (C_sf * Real.exp (-c_sf * (r : ℝ))) :=
              mul_le_mul_of_nonneg_left hOserr (by positivity)
          _ = 2 * M * C_sf * Real.exp (-c_sf * (r : ℝ)) := by ring
      have hdiff_den : |Complex.re ((Osᴴ * Os) * ρ).trace -
            Complex.re ((OsBeᴴ * OsBe) * ρ).trace| ≤
          2 * M * C_sf * Real.exp (-c_sf * (r : ℝ)) := by
        rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.sub_mul]
        have hdecomp : Osᴴ * Os - OsBeᴴ * OsBe =
            (Os - OsBe)ᴴ * Os + OsBeᴴ * (Os - OsBe) := by
          rw [Matrix.conjTranspose_sub]
          simp only [Matrix.sub_mul, Matrix.mul_sub]
          abel
        calc |Complex.re ((Osᴴ * Os - OsBeᴴ * OsBe) * ρ).trace|
            ≤ opNorm (Osᴴ * Os - OsBeᴴ * OsBe) * trNorm ρ :=
              abs_re_trace_mul_le_opNorm_mul_trNorm _ hρ.1.isHermitian
          _ = opNorm (Osᴴ * Os - OsBeᴴ * OsBe) := by rw [trNorm_isState hρ, mul_one]
          _ ≤ opNorm ((Os - OsBe)ᴴ * Os) + opNorm (OsBeᴴ * (Os - OsBe)) := by
              rw [hdecomp]; exact opNorm_add_le _ _
          _ ≤ opNorm (Os - OsBe) * M + M * opNorm (Os - OsBe) := by
              apply add_le_add
              · calc opNorm ((Os - OsBe)ᴴ * Os)
                    ≤ opNorm (Os - OsBe)ᴴ * opNorm Os := opNorm_mul_le _ _
                  _ ≤ opNorm (Os - OsBe) * M := by
                      rw [opNorm_conjTranspose]
                      exact mul_le_mul_of_nonneg_left hOsn (opNorm_nonneg _)
              · calc opNorm (OsBeᴴ * (Os - OsBe))
                    ≤ opNorm OsBeᴴ * opNorm (Os - OsBe) := opNorm_mul_le _ _
                  _ ≤ M * opNorm (Os - OsBe) := by
                      rw [opNorm_conjTranspose]
                      exact mul_le_mul_of_nonneg_right hOsBe_norm (opNorm_nonneg _)
          _ = 2 * M * opNorm (Os - OsBe) := by ring
          _ ≤ 2 * M * (C_sf * Real.exp (-c_sf * (r : ℝ))) :=
              mul_le_mul_of_nonneg_left hOserr (by positivity)
          _ = 2 * M * C_sf * Real.exp (-c_sf * (r : ℝ)) := by ring
      calc |Complex.re ((Osᴴ * Ae * Os) * ρ).trace / Complex.re ((Osᴴ * Os) * ρ).trace -
              Complex.re ((OsBeᴴ * Ae * OsBe) * ρ).trace / Complex.re ((OsBeᴴ * OsBe) * ρ).trace|
          ≤ |Complex.re ((Osᴴ * Ae * Os) * ρ).trace -
              Complex.re ((OsBeᴴ * Ae * OsBe) * ρ).trace| / d₀ +
            (M ^ 2 / d₀ ^ 2) * |Complex.re ((Osᴴ * Os) * ρ).trace -
              Complex.re ((OsBeᴴ * OsBe) * ρ).trace| :=
            real_ratio_sub_abs_le hd₀_pos (by positivity) hN₂ hD₁ hD₂
        _ ≤ (2 * M * C_sf * Real.exp (-c_sf * (r : ℝ))) / d₀ +
            (M ^ 2 / d₀ ^ 2) * (2 * M * C_sf * Real.exp (-c_sf * (r : ℝ))) := by
            apply add_le_add
            · exact div_le_div_of_nonneg_right hdiff_num hd₀_pos.le
            · exact mul_le_mul_of_nonneg_left hdiff_den (by positivity)
        _ = K_err * Real.exp (-c_sf * (r : ℝ)) := by dsimp only [K_err]; ring
    have herr₁ := hrep_err Os₁ Os₁Inv (gibbsState (D + embedOp hE K))
      (gibbsState_isState hDK_herm) hOs₁_inv hOs₁_norm hOs₁Inv_norm hOs₁_err
    have herr₀ := hrep_err Os₀ Os₀Inv (gibbsState D)
      (gibbsState_isState hD_herm) hOs₀_inv hOs₀_norm hOs₀Inv_norm hOs₀_err
    -- Now compare the two `OsBe` ratios using `hScreen` on `XB = X ∪ B`!
    let A_XB : Op d q XB := embedOp Finset.subset_union_left A
    let OsB_XB : Op d q XB := embedOp Finset.subset_union_right OsB
    let Num_XB : Op d q XB := OsB_XBᴴ * A_XB * OsB_XB
    let Den_XB : Op d q XB := OsB_XBᴴ * OsB_XB
    have hOsB_emb : embedOp hXBsub OsB_XB = OsBe :=
      (embedOp_trans Finset.subset_union_right hXBsub OsB).symm
    have hA_emb : embedOp hXBsub A_XB = Ae :=
      (embedOp_trans Finset.subset_union_left hXBsub A).symm
    have hNum_emb : embedOp hXBsub Num_XB = OsBeᴴ * Ae * OsBe := by
      dsimp only [Num_XB]
      rw [embedOp_mul, embedOp_mul, ← embedOp_conjTranspose, hOsB_emb, hA_emb]
    have hDen_emb : embedOp hXBsub Den_XB = OsBeᴴ * OsBe := by
      dsimp only [Den_XB]
      rw [embedOp_mul, ← embedOp_conjTranspose, hOsB_emb]
    have hNum_norm : opNorm Num_XB ≤ M ^ 2 := by
      have h1 : opNorm OsB_XB ≤ M := le_trans (opNorm_embedOp_le _ OsB) hOsB_norm
      have h2 : opNorm A_XB ≤ 1 := le_trans (opNorm_embedOp_le _ A) hA_norm
      calc opNorm (OsB_XBᴴ * A_XB * OsB_XB)
          ≤ (opNorm OsB_XBᴴ * opNorm A_XB) * opNorm OsB_XB :=
            le_trans (opNorm_mul_le _ _)
              (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _))
        _ ≤ (M * 1) * M := by
            rw [opNorm_conjTranspose]
            exact mul_le_mul (mul_le_mul h1 h2 (opNorm_nonneg _) hM_pos.le)
              h1 (opNorm_nonneg _) (by positivity)
        _ = M ^ 2 := by ring
    have hDen_norm : opNorm Den_XB ≤ M ^ 2 := by
      have h1 : opNorm OsB_XB ≤ M := le_trans (opNorm_embedOp_le _ OsB) hOsB_norm
      calc opNorm (OsB_XBᴴ * OsB_XB) ≤ opNorm OsB_XBᴴ * opNorm OsB_XB := opNorm_mul_le _ _
        _ ≤ M * M := by rw [opNorm_conjTranspose]; exact mul_le_mul h1 h1 (opNorm_nonneg _) hM_pos.le
        _ = M ^ 2 := by ring
    have hScr_XB := hScr I Λ hFam XB E hXBsub hE hXBne hEne hDisjXBE K hK
    have hDiffXB_herm : (partialTrace (X := XB) (gibbsState (D + embedOp hE K) - gibbsState D)).IsHermitian :=
      partialTrace_isHermitian ((gibbsState_isState hDK_herm).1.isHermitian.sub
        (gibbsState_isState hD_herm).1.isHermitian)
    have hNum_diff : |Complex.re ((OsBeᴴ * Ae * OsBe) * gibbsState (D + embedOp hE K)).trace -
          Complex.re ((OsBeᴴ * Ae * OsBe) * gibbsState D).trace| ≤
        M ^ 2 * (C₀ * (XB.card : ℝ) ^ a₀ * Real.exp (-c₀ * (setDist XB E : ℝ))) := by
      rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub, ← hNum_emb,
        ← trace_mul_partialTrace hXBsub Num_XB]
      exact le_trans (abs_re_trace_mul_le_opNorm_mul_trNorm Num_XB hDiffXB_herm)
        (mul_le_mul hNum_norm hScr_XB (trNorm_nonneg_of_herm hDiffXB_herm) (by positivity))
    have hDen_diff : |Complex.re ((OsBeᴴ * OsBe) * gibbsState (D + embedOp hE K)).trace -
          Complex.re ((OsBeᴴ * OsBe) * gibbsState D).trace| ≤
        M ^ 2 * (C₀ * (XB.card : ℝ) ^ a₀ * Real.exp (-c₀ * (setDist XB E : ℝ))) := by
      rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub, ← hDen_emb,
        ← trace_mul_partialTrace hXBsub Den_XB]
      exact le_trans (abs_re_trace_mul_le_opNorm_mul_trNorm Den_XB hDiffXB_herm)
        (mul_le_mul hDen_norm hScr_XB (trNorm_nonneg_of_herm hDiffXB_herm) (by positivity))
    have hN₂_B : |Complex.re ((OsBeᴴ * Ae * OsBe) * gibbsState D).trace| ≤ M ^ 2 := by
      have hσD := gibbsState_isState hD_herm
      calc |Complex.re ((OsBeᴴ * Ae * OsBe) * gibbsState D).trace|
          ≤ opNorm (OsBeᴴ * Ae * OsBe) * trNorm (gibbsState D) :=
            abs_re_trace_mul_le_opNorm_mul_trNorm _ hσD.1.isHermitian
        _ = opNorm (OsBeᴴ * Ae * OsBe) := by rw [trNorm_isState hσD, mul_one]
        _ = opNorm (embedOp hXBsub Num_XB) := by rw [hNum_emb]
        _ ≤ opNorm Num_XB := opNorm_embedOp_le hXBsub Num_XB
        _ ≤ M ^ 2 := hNum_norm
    have hmid_err :
        |Complex.re ((OsBeᴴ * Ae * OsBe) * gibbsState (D + embedOp hE K)).trace /
           Complex.re ((OsBeᴴ * OsBe) * gibbsState (D + embedOp hE K)).trace -
         Complex.re ((OsBeᴴ * Ae * OsBe) * gibbsState D).trace /
           Complex.re ((OsBeᴴ * OsBe) * gibbsState D).trace| ≤
          (M ^ 2 / d₀ + M ^ 4 / d₀ ^ 2) *
            (C₀ * (XB.card : ℝ) ^ a₀ * Real.exp (-c₀ * (setDist XB E : ℝ))) := by
      have hD₁ := re_trace_conj_ge_of_inv_opNorm hM_pos hOsBe_inv hOsBeInv_norm
        (gibbsState_isState hDK_herm)
      have hD₂ := re_trace_conj_ge_of_inv_opNorm hM_pos hOsBe_inv hOsBeInv_norm
        (gibbsState_isState hD_herm)
      calc _ ≤ |Complex.re ((OsBeᴴ * Ae * OsBe) * gibbsState (D + embedOp hE K)).trace -
                Complex.re ((OsBeᴴ * Ae * OsBe) * gibbsState D).trace| / d₀ +
              (M ^ 2 / d₀ ^ 2) * |Complex.re ((OsBeᴴ * OsBe) * gibbsState (D + embedOp hE K)).trace -
                Complex.re ((OsBeᴴ * OsBe) * gibbsState D).trace| :=
            real_ratio_sub_abs_le hd₀_pos (by positivity) hN₂_B hD₁ hD₂
        _ ≤ (M ^ 2 * (C₀ * (XB.card : ℝ) ^ a₀ * Real.exp (-c₀ * (setDist XB E : ℝ)))) / d₀ +
            (M ^ 2 / d₀ ^ 2) * (M ^ 2 * (C₀ * (XB.card : ℝ) ^ a₀ * Real.exp (-c₀ * (setDist XB E : ℝ)))) := by
            apply add_le_add
            · exact div_le_div_of_nonneg_right hNum_diff hd₀_pos.le
            · exact mul_le_mul_of_nonneg_left hDen_diff (by positivity)
        _ = (M ^ 2 / d₀ + M ^ 4 / d₀ ^ 2) *
              (C₀ * (XB.card : ℝ) ^ a₀ * Real.exp (-c₀ * (setDist XB E : ℝ))) := by ring
    -- Bound `(XB.card : ℝ) ^ a₀ * exp(-c₀ * setDist XB E)` by `C_poly * exp(c₀/6) * |X|^a₀ * exp(-c * R)`
    have hXB_card : (XB.card : ℝ) ≤ (X.card : ℝ) * (1 + ((2 * r + 1) ^ d : ℝ)) := by
      have h1 : XB.card ≤ X.card + B.card := Finset.card_union_le X B
      have h2 : B.card ≤ (2 * r + 1) ^ d := proof_core_lattice_and_coloring.2.2.1 d Λ y r
      have h3 : (XB.card : ℝ) ≤ (X.card : ℝ) + ((2 * r + 1) ^ d : ℝ) := by
        exact_mod_cast le_trans h1 (Nat.add_le_add_left h2 _)
      have hball_nn : (0 : ℝ) ≤ ((2 * r + 1) ^ d : ℝ) := by positivity
      nlinarith only [h3, hXcard_ge1, hball_nn]
    have hXB_pow : (XB.card : ℝ) ^ a₀ ≤ (X.card : ℝ) ^ a₀ * (1 + ((2 * r + 1) ^ d : ℝ)) ^ a₀ := by
      calc (XB.card : ℝ) ^ a₀
          ≤ ((X.card : ℝ) * (1 + ((2 * r + 1) ^ d : ℝ))) ^ a₀ :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hXB_card ha₀
        _ = (X.card : ℝ) ^ a₀ * (1 + ((2 * r + 1) ^ d : ℝ)) ^ a₀ :=
            Real.mul_rpow (Nat.cast_nonneg _) (by positivity)
    have hexp_XB : Real.exp (-c₀ * (setDist XB E : ℝ)) ≤
        Real.exp (c₀ / 6) * Real.exp (-(c₀ / 2) * (r : ℝ)) * Real.exp (-c * (R : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hr_le : (r : ℝ) ≤ (R : ℝ) / 8 := by
        have hnat : 8 * r ≤ R := Nat.mul_div_le R 8
        have h1 : 8 * (r : ℝ) ≤ (R : ℝ) := by exact_mod_cast hnat
        linarith
      have hXB_ge : ((R : ℝ) - 5) / 6 ≤ (setDist XB E : ℝ) := by
        have hnat : R ≤ 6 * (R / 6) + 5 := by omega
        have h1 : (R : ℝ) ≤ 6 * ((R / 6 : ℕ) : ℝ) + 5 := by exact_mod_cast hnat
        have h2 : ((R / 6 : ℕ) : ℝ) ≤ (setDist XB E : ℝ) := by exact_mod_cast hsetDist_XB
        linarith
      have hR48 : (48 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge_48
      nlinarith only [hr_le, hXB_ge, hR48, hc₀, hc_le_c0_12]
    have hexp_sf : Real.exp (-c_sf * (r : ℝ)) ≤ Real.exp c_sf * Real.exp (-c * (R : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hr_ge_R : (R : ℝ) / 8 - 1 ≤ (r : ℝ) := by
        have hnat : R ≤ 8 * r + 7 := by omega
        have h1 : (R : ℝ) ≤ 8 * (r : ℝ) + 7 := by exact_mod_cast hnat
        linarith
      have hR_nn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
      nlinarith only [hr_ge_R, hR_nn, hc_sf, hc_le_csf_8]
    have hmid_final :
        |Complex.re ((OsBeᴴ * Ae * OsBe) * gibbsState (D + embedOp hE K)).trace /
           Complex.re ((OsBeᴴ * OsBe) * gibbsState (D + embedOp hE K)).trace -
         Complex.re ((OsBeᴴ * Ae * OsBe) * gibbsState D).trace /
           Complex.re ((OsBeᴴ * OsBe) * gibbsState D).trace| ≤
          K_scr * (X.card : ℝ) ^ a₀ * Real.exp (-c * (R : ℝ)) := by
      calc _ ≤ (M ^ 2 / d₀ + M ^ 4 / d₀ ^ 2) *
              (C₀ * ((X.card : ℝ) ^ a₀ * (1 + ((2 * r + 1) ^ d : ℝ)) ^ a₀) *
                (Real.exp (c₀ / 6) * Real.exp (-(c₀ / 2) * (r : ℝ)) * Real.exp (-c * (R : ℝ)))) := by
            apply le_trans hmid_err
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply mul_le_mul (mul_le_mul_of_nonneg_left hXB_pow hC₀.le) hexp_XB
              (Real.exp_pos _).le (by positivity)
        _ = (M ^ 2 / d₀ + M ^ 4 / d₀ ^ 2) * C₀ * Real.exp (c₀ / 6) *
              ((1 + ((2 * r + 1) ^ d : ℝ)) ^ a₀ * Real.exp (-(c₀ / 2) * (r : ℝ))) *
              (X.card : ℝ) ^ a₀ * Real.exp (-c * (R : ℝ)) := by ring
        _ ≤ (M ^ 2 / d₀ + M ^ 4 / d₀ ^ 2) * C₀ * Real.exp (c₀ / 6) *
              C_poly * (X.card : ℝ) ^ a₀ * Real.exp (-c * (R : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left (hpoly r) (by positivity)
        _ = K_scr * (X.card : ℝ) ^ a₀ * Real.exp (-c * (R : ℝ)) := by dsimp only [K_scr]; ring
    have hC3 : 2 * K_err * Real.exp c_sf + K_scr ≤ C :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have htotal : trNorm (partialTrace (X := X) (gibbsState (Ds + embedOp hE K) - gibbsState Ds)) ≤
        2 * K_err * Real.exp (-c_sf * (r : ℝ)) +
        K_scr * (X.card : ℝ) ^ a₀ * Real.exp (-c * (R : ℝ)) := by
      rw [htr_re, hratio₁, hratio₀]
      set a1 := Complex.re ((Os₁ᴴ * Ae * Os₁) * gibbsState (D + embedOp hE K)).trace /
        Complex.re ((Os₁ᴴ * Os₁) * gibbsState (D + embedOp hE K)).trace
      set b1 := Complex.re ((OsBeᴴ * Ae * OsBe) * gibbsState (D + embedOp hE K)).trace /
        Complex.re ((OsBeᴴ * OsBe) * gibbsState (D + embedOp hE K)).trace
      set b0 := Complex.re ((OsBeᴴ * Ae * OsBe) * gibbsState D).trace /
        Complex.re ((OsBeᴴ * OsBe) * gibbsState D).trace
      set a0 := Complex.re ((Os₀ᴴ * Ae * Os₀) * gibbsState D).trace /
        Complex.re ((Os₀ᴴ * Os₀) * gibbsState D).trace
      have hdecomp : a1 - a0 = (a1 - b1) + (b1 - b0) + (b0 - a0) := by ring
      calc a1 - a0 ≤ |a1 - a0| := le_abs_self _
        _ ≤ |a1 - b1| + |b1 - b0| + |b0 - a0| := by
            rw [hdecomp]
            exact le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
        _ = |a1 - b1| + |b1 - b0| + |a0 - b0| := by rw [abs_sub_comm b0 a0]
        _ ≤ K_err * Real.exp (-c_sf * (r : ℝ)) +
            K_scr * (X.card : ℝ) ^ a₀ * Real.exp (-c * (R : ℝ)) +
            K_err * Real.exp (-c_sf * (r : ℝ)) :=
            add_le_add (add_le_add herr₁ hmid_final) herr₀
        _ = 2 * K_err * Real.exp (-c_sf * (r : ℝ)) +
            K_scr * (X.card : ℝ) ^ a₀ * Real.exp (-c * (R : ℝ)) := by ring
    calc trNorm (partialTrace (X := X) (gibbsState (Ds + embedOp hE K) - gibbsState Ds))
        ≤ 2 * K_err * Real.exp (-c_sf * (r : ℝ)) +
          K_scr * (X.card : ℝ) ^ a₀ * Real.exp (-c * (R : ℝ)) := htotal
      _ ≤ 2 * K_err * (Real.exp c_sf * Real.exp (-c * (R : ℝ))) * (X.card : ℝ) ^ a₀ +
          K_scr * (X.card : ℝ) ^ a₀ * Real.exp (-c * (R : ℝ)) := by
          refine add_le_add ?_ le_rfl
          have h1 : 2 * K_err * Real.exp (-c_sf * (r : ℝ)) ≤
              2 * K_err * (Real.exp c_sf * Real.exp (-c * (R : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_sf (by positivity)
          have h2 : 2 * K_err * (Real.exp c_sf * Real.exp (-c * (R : ℝ))) ≤
              2 * K_err * (Real.exp c_sf * Real.exp (-c * (R : ℝ))) * (X.card : ℝ) ^ a₀ :=
            le_mul_of_one_le_right (by positivity) hXpow_ge1
          exact le_trans h1 h2
      _ = (2 * K_err * Real.exp c_sf + K_scr) * (X.card : ℝ) ^ a₀ * Real.exp (-c * (R : ℝ)) := by ring
      _ ≤ C * (X.card : ℝ) ^ a₀ * Real.exp (-c * (R : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_right hC3 (by positivity)

end QuantumThermalization
