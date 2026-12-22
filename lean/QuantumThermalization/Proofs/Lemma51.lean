-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Core.FactPackages

import QuantumThermalization.Core.LocalGradMat
import QuantumThermalization.Proofs.Lemma21
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Lemma 5.1 (Local entropy gradient near a local vacuum)

Proves `proof_lem_5_1_local_entropy_gradient` from ONLY `(Fam, QI, hScreen)` using:
1. `Core/LocalGradVac` (`ckgDirichletOn_local_vacuum_le` and `hsNorm_sub_twirlOp_sq_le`).
2. `Core/LocalGradMat` (matrix log replacement, Powers–Størmer, Bhatia–Kittaneh, exterior commutation).
3. `Proofs/Lemma21` (`local_logarithm_test_core QI`).
-/

@[expose] public section

open Finset
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

namespace QuantumThermalization

section Lemma51Subproofs

private lemma superOpSupportedIn_congr_l51 {d q : ℕ} {Λ S₁ S₂ : Finset (Site d)}
    (h : S₁ = S₂) (h₁ : S₁ ⊆ Λ) (h₂ : S₂ ⊆ Λ) {Φ : SuperOp d q Λ}
    (hsupp : SuperOpSupportedIn S₁ h₁ Φ) : SuperOpSupportedIn S₂ h₂ Φ := by
  subst h; exact hsupp

/-- Operator-norm estimates for the local/exterior split in `bound_via_ext_l51`. -/
private lemma bound_via_ext_opnorms_l51 {d q : ℕ} (QI : MatrixInequalityFacts d q)
    {Λ B : Finset (Site d)} (hB_sub : B ⊆ Λ)
    {D_loc : Op d q Λ} {D_ext₀ : Op d q (Λ \ B)}
    {Jp C_Bcard ell θ : ℝ} {p_θ : ℕ}
    (hJp_nn : 0 ≤ Jp) (hCBcard_nn : 0 ≤ C_Bcard)
    (hn_ge1 : (1 : ℝ) ≤ (Λ.card : ℝ))
    (hell_nn : 0 ≤ ell) (h1ell_ge1 : 1 ≤ 1 + ell)
    (hθ_eq : θ = Real.exp (-60 * ell)) (hθ_le : θ ≤ 1 / 16)
    (hB_card_le : (B.card : ℝ) ≤ C_Bcard * (1 + ell) ^ (d * p_θ))
    (hDloc_op : opNorm D_loc ≤ (B.card : ℝ) * Jp)
    (hDext_op : opNorm (embedOp Finset.sdiff_subset D_ext₀) ≤ (Λ.card : ℝ) * Jp)
    {t : Op d q Λ} (ht_pd : t.PosDef) (ht_tr : t.trace = 1)
    (ht_lo : ((θ / (2 * (2 : ℝ) ^ (q * Λ.card)) : ℝ) : ℂ) • (1 : Op d q Λ) ≤ t)
    (hTt_le : twirlOp B t ≤ ((2 * θ⁻¹ : ℝ) : ℂ) • t) :
    let C_Bterm : ℝ := (q : ℝ) * C_Bcard * Real.log 4 + Real.log 2 + 61 + C_Bcard * Jp
    (∃ logTt₀ : Op d q (Λ \ B), matLog (twirlOp B t) = embedOp Finset.sdiff_subset logTt₀) ∧
    opNorm (matLog t - matLog (twirlOp B t) + D_loc) ≤ C_Bterm * (1 + ell) ^ (d * p_θ + 1) ∧
    opNorm (matLog (twirlOp B t) + embedOp Finset.sdiff_subset D_ext₀) ≤
      (65 + (q : ℝ) + Jp) * ((Λ.card : ℝ) + (1 + ell)) := by
  intro C_Bterm
  let dim : ℝ := (2 : ℝ) ^ (q * Λ.card)
  have hdim_pos : 0 < dim := by dsimp only [dim]; positivity
  have hdim_ge1 : 1 ≤ dim := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hθ_pos : 0 < θ := by rw [hθ_eq]; exact Real.exp_pos _
  let D_ext : Op d q Λ := embedOp Finset.sdiff_subset D_ext₀
  have hTt_lo : ((θ / (2 * dim) : ℝ) : ℂ) • (1 : Op d q Λ) ≤ twirlOp B t := by
    have h := twirlOp_mono_l51 hB_sub ht_lo
    have hsm : twirlOp B (((θ / (2 * dim) : ℝ) : ℂ) • (1 : Op d q Λ)) =
        ((θ / (2 * dim) : ℝ) : ℂ) • (1 : Op d q Λ) := by
      change twirlOpLin B (((θ / (2 * dim) : ℝ) : ℂ) • (1 : Op d q Λ)) = _
      rw [map_smul]; change _ • twirlOp B 1 = _; rw [twirlOp_one_l51 hB_sub]
    rwa [hsm] at h
  have hTt_pd : (twirlOp B t).PosDef := by
    have hpd_lo : (((θ / (2 * dim) : ℝ) : ℂ) • (1 : Op d q Λ)).PosDef :=
      Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr (by positivity))
    have hsum : twirlOp B t =
        ((θ / (2 * dim) : ℝ) : ℂ) • (1 : Op d q Λ) + (twirlOp B t - ((θ / (2 * dim) : ℝ) : ℂ) • (1 : Op d q Λ)) := by abel
    rw [hsum]; exact hpd_lo.add_posSemidef (Matrix.le_iff.mp hTt_lo)
  have hTt_tr : (twirlOp B t).trace = 1 := by rw [twirlOp_trace hB_sub, ht_tr]
  have hTt_le1 : twirlOp B t ≤ (1 : Op d q Λ) :=
    psd_le_one_of_trace_one_l51 (twirlOp_posSemidef hB_sub ht_pd.posSemidef) hTt_tr
  refine ⟨matLog_twirlOp_eq_embedOp_sdiff_l51 hB_sub hTt_pd.isHermitian, ?_, ?_⟩
  · have ht_le_Tt : t ≤ (((4 : ℝ) ^ (q * B.card) : ℝ) : ℂ) • twirlOp B t := by
      have h := twirlOp_order_le hB_sub ht_pd.posSemidef
      simpa [Complex.ofReal_pow] using h
    have hlog_diff := opNorm_matLog_sub_le_l51 QI ht_pd hTt_pd
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4))
      (by
        have h1 : 16 ≤ θ⁻¹ := (le_inv_comm₀ (by norm_num) hθ_pos).mpr (by linarith only [hθ_le])
        linarith only [h1])
      ht_le_Tt hTt_le
    have hlog1 : Real.log ((4 : ℝ) ^ (q * B.card)) ≤ (q : ℝ) * C_Bcard * Real.log 4 * (1 + ell) ^ (d * p_θ + 1) := by
      rw [Real.log_pow, Nat.cast_mul]
      have hpow : (1 + ell) ^ (d * p_θ) ≤ (1 + ell) ^ (d * p_θ + 1) := pow_le_pow_right₀ h1ell_ge1 (Nat.le_succ _)
      have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      calc (q : ℝ) * (B.card : ℝ) * Real.log 4
          ≤ (q : ℝ) * (C_Bcard * (1 + ell) ^ (d * p_θ)) * Real.log 4 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_card_le (Nat.cast_nonneg q)) hlog4
        _ = (q : ℝ) * C_Bcard * Real.log 4 * (1 + ell) ^ (d * p_θ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
    have hlog2 : Real.log (2 * θ⁻¹) ≤ (Real.log 2 + 61) * (1 + ell) ^ (d * p_θ + 1) := by
      rw [Real.log_mul (by norm_num) (inv_pos.mpr hθ_pos).ne', Real.log_inv, hθ_eq, Real.log_exp]
      have h1 : 1 + ell ≤ (1 + ell) ^ (d * p_θ + 1) := by
        calc 1 + ell = (1 + ell) ^ 1 := (pow_one _).symm
          _ ≤ _ := pow_le_pow_right₀ h1ell_ge1 (by omega)
      have h2 : (1 : ℝ) ≤ (1 + ell) ^ (d * p_θ + 1) := one_le_pow₀ h1ell_ge1
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      nlinarith only [h1, h2, hlog2_nn, hell_nn]
    have hDloc' : opNorm D_loc ≤ C_Bcard * Jp * (1 + ell) ^ (d * p_θ + 1) := by
      have hpow : (1 + ell) ^ (d * p_θ) ≤ (1 + ell) ^ (d * p_θ + 1) := pow_le_pow_right₀ h1ell_ge1 (Nat.le_succ _)
      calc opNorm D_loc ≤ (B.card : ℝ) * Jp := hDloc_op
        _ ≤ (C_Bcard * (1 + ell) ^ (d * p_θ)) * Jp := mul_le_mul_of_nonneg_right hB_card_le hJp_nn
        _ = C_Bcard * Jp * (1 + ell) ^ (d * p_θ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
    have htri := norm_add_le (matLog t - matLog (twirlOp B t)) D_loc
    have hmax : max (Real.log ((4 : ℝ) ^ (q * B.card))) (Real.log (2 * θ⁻¹)) ≤
        ((q : ℝ) * C_Bcard * Real.log 4 + Real.log 2 + 61) * (1 + ell) ^ (d * p_θ + 1) :=
      max_le (hlog1.trans (by
        have hnn : 0 ≤ (Real.log 2 + 61) * (1 + ell) ^ (d * p_θ + 1) := by
          have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num); positivity
        linarith only [hnn]))
        (hlog2.trans (by
          have hnn : 0 ≤ (q : ℝ) * C_Bcard * Real.log 4 * (1 + ell) ^ (d * p_θ + 1) := by
            have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num); positivity
          linarith only [hnn]))
    change ‖(matLog t - matLog (twirlOp B t)) + D_loc‖ ≤ _
    dsimp only [C_Bterm]
    have hlog_d' : ‖matLog t - matLog (twirlOp B t)‖ ≤ max (Real.log ((4 : ℝ) ^ (q * B.card))) (Real.log (2 * θ⁻¹)) := hlog_diff
    have hDloc'' : ‖D_loc‖ ≤ C_Bcard * Jp * (1 + ell) ^ (d * p_θ + 1) := hDloc'
    linarith only [htri, hlog_d', hmax, hDloc'']
  · have hlogTt := opNorm_matLog_le_of_bounds_l51 hTt_pd (by positivity)
      ((div_le_one (by positivity)).mpr (by linarith only [hθ_le, hdim_ge1])) hTt_lo hTt_le1
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h1
        _ = 1 := Real.log_exp 1
    have hlog_bd : Real.log (θ / (2 * dim))⁻¹ ≤ (65 + (q : ℝ)) * ((Λ.card : ℝ) + (1 + ell)) := by
      rw [inv_div, Real.log_div (by positivity) hθ_pos.ne', Real.log_mul (by norm_num) hdim_pos.ne',
        hθ_eq, Real.log_exp]
      have hlogdim : Real.log dim ≤ (q : ℝ) * (Λ.card : ℝ) := by
        dsimp only [dim]; rw [Real.log_pow, Nat.cast_mul]
        nlinarith only [hlog2_le1, show 0 ≤ (q : ℝ) * (Λ.card : ℝ) by positivity]
      nlinarith only [hlogdim, hlog2_le1, hell_nn, hn_ge1, show (0 : ℝ) ≤ (q : ℝ) by positivity]
    have htri := norm_add_le (matLog (twirlOp B t)) D_ext
    change ‖matLog (twirlOp B t) + D_ext‖ ≤ _
    have hDext' : ‖D_ext‖ ≤ Jp * (Λ.card : ℝ) := hDext_op.trans_eq (mul_comm _ _)
    have hlogTt' : ‖matLog (twirlOp B t)‖ ≤ Real.log (θ / (2 * dim))⁻¹ := hlogTt
    nlinarith only [htri, hlogTt', hlog_bd, hDext', hell_nn, hJp_nn]

/-- Reusable exterior-commutation bound on `hsNorm (Q_i ((matLog t + D) * Z))`
for any faithful state `t` with `(θ / (2 dim)) • 1 ≤ t`, `twirlOp B t ≤ (2 θ⁻¹) • t`,
and any operator `Z` with `Q_i Z = 0`, `hsNorm Z ≤ 1`. -/
private lemma bound_via_ext_l51 {d q : ℕ} (QI : MatrixInequalityFacts d q)
    {Λ B : Finset (Site d)} (hB_sub : B ⊆ Λ)
    {Q_i Q_B : SuperOp d q Λ} (hQB_supp : SuperOpSupportedIn B hB_sub Q_B)
    {D D_loc : Op d q Λ} {D_ext₀ : Op d q (Λ \ B)}
    (hD_split : D = D_loc + embedOp Finset.sdiff_subset D_ext₀)
    {C_u Jp C_Bcard C_damp ell θ : ℝ} {p_θ : ℕ}
    (hCu : 0 < C_u) (hJp_nn : 0 ≤ Jp) (hCBcard_nn : 0 ≤ C_Bcard)
    (_hCdamp_pos : 0 < C_damp) (hCd_ge2 : 2 ≤ C_damp)
    (hn_ge1 : (1 : ℝ) ≤ (Λ.card : ℝ)) (_h2n_ge2 : (2 : ℝ) ≤ 2 * (Λ.card : ℝ))
    (hell_nn : 0 ≤ ell) (h1ell_ge1 : 1 ≤ 1 + ell)
    (hθ_eq : θ = Real.exp (-60 * ell)) (hθ_le : θ ≤ 1 / 16)
    (hB_card_le : (B.card : ℝ) ≤ C_Bcard * (1 + ell) ^ (d * p_θ))
    (hDloc_op : opNorm D_loc ≤ (B.card : ℝ) * Jp)
    (hDext_op : opNorm (embedOp Finset.sdiff_subset D_ext₀) ≤ (Λ.card : ℝ) * Jp)
    (hQ_contr : ∀ Y : Op d q Λ, hsNorm (Q_i Y) ≤ 2 * hsNorm Y)
    (hQi_QB_err : superOpHSNorm (Q_i - Q_B) ≤ C_u * Real.exp (-100 * ell))
    (hn_exp_le : (Λ.card : ℝ) * Real.exp (-100 * ell) ≤ (Λ.card : ℝ) ^ (-10 : ℤ))
    (hdamp1 : (1 + ell) * Real.exp (-60 * ell) ≤ C_damp * (Λ.card : ℝ) ^ (-10 : ℤ))
    (hlog2_ell : Real.log 2 ≤ ell)
    {t : Op d q Λ} (ht_pd : t.PosDef) (ht_tr : t.trace = 1)
    (ht_lo : ((θ / (2 * (2 : ℝ) ^ (q * Λ.card)) : ℝ) : ℂ) • (1 : Op d q Λ) ≤ t)
    (hTt_le : twirlOp B t ≤ ((2 * θ⁻¹ : ℝ) : ℂ) • t)
    {Z : Op d q Λ} (hQZ : Q_i Z = 0) (hZ_le : hsNorm Z ≤ 1) :
    let C_Bterm : ℝ := (q : ℝ) * C_Bcard * Real.log 4 + Real.log 2 + 61 + C_Bcard * Jp
    hsNorm (Q_i ((matLog t + D) * Z)) ≤
      2 * C_Bterm * (1 + ell) ^ (d * p_θ + 1) * hsNorm Z +
      2 * C_u * (65 + (q : ℝ) + Jp) * C_damp * (Λ.card : ℝ) ^ (-10 : ℤ) := by
  intro C_Bterm
  let D_ext : Op d q Λ := embedOp Finset.sdiff_subset D_ext₀
  obtain ⟨⟨logTt₀, hlogTt_emb⟩, hloc_op, hext_op⟩ :=
    bound_via_ext_opnorms_l51 QI hB_sub hJp_nn hCBcard_nn hn_ge1 hell_nn h1ell_ge1
      hθ_eq hθ_le hB_card_le hDloc_op hDext_op ht_pd ht_tr ht_lo hTt_le
  have hsplit : (matLog t + D) * Z =
      (matLog t - matLog (twirlOp B t) + D_loc) * Z + (matLog (twirlOp B t) + D_ext) * Z := by
    rw [hD_split]; simp only [Matrix.add_mul, Matrix.sub_mul]; abel
  rw [hsplit, map_add]
  have htri := hsNorm_add_le_l51
    (Q_i ((matLog t - matLog (twirlOp B t) + D_loc) * Z))
    (Q_i ((matLog (twirlOp B t) + D_ext) * Z))
  have hloc_hs : hsNorm (Q_i ((matLog t - matLog (twirlOp B t) + D_loc) * Z)) ≤
      2 * C_Bterm * (1 + ell) ^ (d * p_θ + 1) * hsNorm Z := by
    calc hsNorm (Q_i ((matLog t - matLog (twirlOp B t) + D_loc) * Z))
        ≤ 2 * hsNorm ((matLog t - matLog (twirlOp B t) + D_loc) * Z) := hQ_contr _
      _ ≤ 2 * (opNorm (matLog t - matLog (twirlOp B t) + D_loc) * hsNorm Z) :=
          mul_le_mul_of_nonneg_left (hsNorm_mul_le_opNorm_mul_hsNorm_21 _ _) (by norm_num)
      _ ≤ 2 * (C_Bterm * (1 + ell) ^ (d * p_θ + 1) * hsNorm Z) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hloc_op (hsNorm_nonneg_21 _)) (by norm_num)
      _ = _ := by ring
  let M_ext : Op d q Λ := matLog (twirlOp B t) + D_ext
  obtain ⟨M_ext₀, hM_ext₀⟩ : ∃ M₀ : Op d q (Λ \ B), M_ext = embedOp Finset.sdiff_subset M₀ := by
    refine ⟨logTt₀ + D_ext₀, ?_⟩
    dsimp only [M_ext, D_ext]; rw [hlogTt_emb]
    ext a b; simp only [embedOp, Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp
  have hext_hs : hsNorm (Q_i (M_ext * Z)) ≤
      2 * C_u * (65 + (q : ℝ) + Jp) * C_damp * (Λ.card : ℝ) ^ (-10 : ℤ) := by
    have h1 : hsNorm (Q_i (M_ext * Z)) ≤ 2 * superOpHSNorm (Q_i - Q_B) * opNorm M_ext * hsNorm Z := by
      rw [hM_ext₀]; exact hsNorm_Q_leftMul_ext_le_l51 hB_sub hQB_supp hQZ M_ext₀
    have hsum_damp : ((Λ.card : ℝ) + (1 + ell)) * Real.exp (-100 * ell) ≤
        C_damp * (Λ.card : ℝ) ^ (-10 : ℤ) := by
      have h2'' : (1 + ell) * Real.exp (-100 * ell) ≤ (1 / 2) * C_damp * (Λ.card : ℝ) ^ (-10 : ℤ) := by
        have hsplit' : Real.exp (-100 * ell) = Real.exp (-40 * ell) * Real.exp (-60 * ell) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hsplit']
        have hle40 : Real.exp (-40 * ell) ≤ 1 / 2 := by
          calc Real.exp (-40 * ell) ≤ Real.exp (-Real.log 2) :=
                Real.exp_le_exp.mpr (by linarith only [hlog2_ell, hell_nn])
            _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
        calc (1 + ell) * (Real.exp (-40 * ell) * Real.exp (-60 * ell))
            = Real.exp (-40 * ell) * ((1 + ell) * Real.exp (-60 * ell)) := by ring
          _ ≤ (1 / 2) * (C_damp * (Λ.card : ℝ) ^ (-10 : ℤ)) :=
              mul_le_mul hle40 hdamp1 (by positivity) (by norm_num)
          _ = _ := by ring
      have h1'' : (Λ.card : ℝ) * Real.exp (-100 * ell) ≤ (1 / 2) * C_damp * (Λ.card : ℝ) ^ (-10 : ℤ) :=
        hn_exp_le.trans (by nlinarith only [hCd_ge2, show (0 : ℝ) ≤ (Λ.card : ℝ) ^ (-10 : ℤ) by positivity])
      linarith only [h1'', h2'']
    have hM_nn : 0 ≤ opNorm M_ext := norm_nonneg M_ext
    have hstep1 : 2 * superOpHSNorm (Q_i - Q_B) * opNorm M_ext ≤
        2 * (C_u * Real.exp (-100 * ell)) * ((65 + (q : ℝ) + Jp) * ((Λ.card : ℝ) + (1 + ell))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hQi_QB_err (by norm_num)) hext_op hM_nn (by positivity)
    have hstep2 : 2 * superOpHSNorm (Q_i - Q_B) * opNorm M_ext * hsNorm Z ≤
        2 * (C_u * Real.exp (-100 * ell)) * ((65 + (q : ℝ) + Jp) * ((Λ.card : ℝ) + (1 + ell))) * 1 :=
      mul_le_mul hstep1 hZ_le (hsNorm_nonneg_21 Z) (by positivity)
    have hstep3 : 2 * (C_u * Real.exp (-100 * ell)) * ((65 + (q : ℝ) + Jp) * ((Λ.card : ℝ) + (1 + ell))) * 1 ≤
        2 * C_u * (65 + (q : ℝ) + Jp) * C_damp * (Λ.card : ℝ) ^ (-10 : ℤ) := by
      have heq : 2 * (C_u * Real.exp (-100 * ell)) * ((65 + (q : ℝ) + Jp) * ((Λ.card : ℝ) + (1 + ell))) * 1 =
          2 * C_u * (65 + (q : ℝ) + Jp) * (((Λ.card : ℝ) + (1 + ell)) * Real.exp (-100 * ell)) := by ring
      rw [heq]
      exact (mul_le_mul_of_nonneg_left hsum_damp (by positivity)).trans_eq (by ring)
    exact (h1.trans hstep2).trans hstep3
  linarith only [htri, hloc_hs, hext_hs]

/-- Case 1 (`1/2 ≤ δ`): direct log replacement `p_X → t` and exterior subtraction on `X`. -/
private lemma case1_large_delta_l51 {d q : ℕ} (_QI : MatrixInequalityFacts d q)
    {Λ B : Finset (Site d)} (hB_sub : B ⊆ Λ)
    {Q_i : SuperOp d q Λ} {D X : Op d q Λ} (hX_herm : X.IsHermitian) (hX_hs : hsNorm X = 1)
    (_hQX : Q_i X = 0)
    {C_u Jp C_Bterm C_damp ell θ : ℝ} {p_θ : ℕ}
    (_hCu : 0 < C_u) (_hJp_nn : 0 ≤ Jp) (hCdamp_pos : 0 < C_damp)
    (hell_nn : 0 ≤ ell) (h1ell_ge1 : 1 ≤ 1 + ell)
    (hθ_eq : θ = Real.exp (-60 * ell)) (hθ_le : θ ≤ 1 / 16)
    (hQ_contr : ∀ Y : Op d q Λ, hsNorm (Q_i Y) ≤ 2 * hsNorm Y)
    (hdamp2_sq : (1 + ell) ^ 2 * Real.exp (-60 * ell) ≤ (C_damp * (Λ.card : ℝ) ^ (-10 : ℤ)) ^ 2)
    (hbound_ext : ∀ (t : Op d q Λ), t.PosDef → t.trace = 1 →
      ((θ / (2 * (2 : ℝ) ^ (q * Λ.card)) : ℝ) : ℂ) • (1 : Op d q Λ) ≤ t →
      twirlOp B t ≤ ((2 * θ⁻¹ : ℝ) : ℂ) • t →
      hsNorm (Q_i ((matLog t + D) * X)) ≤
        2 * C_Bterm * (1 + ell) ^ (d * p_θ + 1) * hsNorm X +
        2 * C_u * (65 + (q : ℝ) + Jp) * C_damp * (Λ.card : ℝ) ^ (-10 : ℤ)) :
    hsNorm (Q_i ((matLog (X * X) + D) * X)) ≤
      2 * C_Bterm * (1 + ell) ^ (d * p_θ + 1) +
      (2 * Real.sqrt (10 * (120 + 6) ^ 2 + 120 ^ 2 * 3) * C_damp +
        2 * C_u * (65 + (q : ℝ) + Jp) * C_damp) * (Λ.card : ℝ) ^ (-10 : ℤ) := by
  let dim : ℝ := (2 : ℝ) ^ (q * Λ.card)
  have hdim_pos : 0 < dim := by dsimp only [dim]; positivity
  have hθ_pos : 0 < θ := by rw [hθ_eq]; exact Real.exp_pos _
  let p_X : Op d q Λ := X * Xᴴ
  have hpX_eq : p_X = X * X := by dsimp only [p_X]; rw [hX_herm.eq]
  have hpX_psd : p_X.PosSemidef := by
    simpa [p_X, Matrix.conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self Xᴴ
  have hpX_tr : p_X.trace = 1 := by
    have hsq : (hsNorm X) ^ 2 = 1 := by rw [hX_hs, one_pow]
    have h1 : Complex.re p_X.trace = 1 := by
      dsimp only [p_X]; rw [Matrix.trace_mul_comm]
      have htr : Complex.re (Xᴴ * X).trace = ∑ a, ∑ b, ‖X a b‖ ^ 2 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [htr, ← hsNorm_sq_eq_sum_21, hsq]
    have him : Complex.im p_X.trace = 0 := by
      have h := congr_arg star (Matrix.trace_conjTranspose p_X)
      rw [hpX_psd.isHermitian.eq, star_involutive] at h
      have h2 := congr_arg Complex.im h; simp at h2; linarith only [h2]
    exact Complex.ext h1 him
  let I_mix : Op d q Λ := ((dim⁻¹ : ℝ) : ℂ) • (1 : Op d q Λ)
  have hImix_pd : I_mix.PosDef := Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr (inv_pos.mpr hdim_pos))
  have hImix_tr : I_mix.trace = 1 := by
    dsimp only [I_mix]; rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    have hcard : (Fintype.card (Config d q Λ) : ℂ) = (dim : ℂ) := by
      simp [Config, Fintype.card_pi, Fintype.card_fin, pow_mul, dim]
    rw [hcard, ← Complex.ofReal_mul, inv_mul_cancel₀ hdim_pos.ne', Complex.ofReal_one]
  let α : ℝ := (1 + 2 * θ)⁻¹
  have hα_pos : 0 < α := inv_pos.mpr (by positivity)
  have hα_ge : 1 / 2 ≤ α := by
    dsimp only [α]; rw [one_div, inv_le_inv₀ (by norm_num) (by positivity)]; linarith only [hθ_le]
  let t : Op d q Λ := (α : ℂ) • (p_X + (θ : ℂ) • (twirlOp B p_X + I_mix))
  have ht_lo : ((θ / (2 * dim) : ℝ) : ℂ) • (1 : Op d q Λ) ≤ t := by
    rw [Matrix.le_iff]
    have h1 : t - ((θ / (2 * dim) : ℝ) : ℂ) • (1 : Op d q Λ) =
        (α : ℂ) • p_X + ((α * θ : ℝ) : ℂ) • twirlOp B p_X +
          (((α * θ - θ / 2) * dim⁻¹ : ℝ) : ℂ) • (1 : Op d q Λ) := by
      dsimp only [t, I_mix]; push_cast
      ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [h1]
    exact ((hpX_psd.smul (Complex.zero_le_real.mpr hα_pos.le)).add
      ((twirlOp_posSemidef hB_sub hpX_psd).smul (Complex.zero_le_real.mpr (by positivity)))).add
      (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (mul_nonneg (by nlinarith only [hα_ge, hθ_pos]) (by positivity))))
  have ht_pd : t.PosDef := by
    have hpd_lo : (((θ / (2 * dim) : ℝ) : ℂ) • (1 : Op d q Λ)).PosDef :=
      Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr (by positivity))
    have hsum : t = ((θ / (2 * dim) : ℝ) : ℂ) • (1 : Op d q Λ) + (t - ((θ / (2 * dim) : ℝ) : ℂ) • (1 : Op d q Λ)) := by abel
    rw [hsum]; exact hpd_lo.add_posSemidef (Matrix.le_iff.mp ht_lo)
  have ht_tr : t.trace = 1 := by
    dsimp only [t]; rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_add,
      hpX_tr, twirlOp_trace hB_sub, hpX_tr, hImix_tr, smul_eq_mul, smul_eq_mul]
    dsimp only [α]; push_cast
    have hne : (1 + 2 * θ : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 1 + 2 * θ).ne'
    field_simp [hne]; ring
  have hpX_le_2t : p_X ≤ (2 : ℂ) • t := by
    rw [Matrix.le_iff]
    have h1 : (2 : ℂ) • t - p_X =
        ((2 * α - 1 : ℝ) : ℂ) • p_X + ((2 * α * θ : ℝ) : ℂ) • (twirlOp B p_X + I_mix) := by
      dsimp only [t]; push_cast
      ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [h1]
    exact (hpX_psd.smul (Complex.zero_le_real.mpr (by linarith only [hα_ge]))).add
      (((twirlOp_posSemidef hB_sub hpX_psd).add hImix_pd.posSemidef).smul
        (Complex.zero_le_real.mpr (by positivity)))
  have hTt_le : twirlOp B t ≤ ((2 * θ⁻¹ : ℝ) : ℂ) • t := by
    have hTI : twirlOp B I_mix = I_mix := by
      dsimp only [I_mix]; change twirlOpLin B (((dim⁻¹ : ℝ) : ℂ) • (1 : Op d q Λ)) = _
      rw [map_smul]; change _ • twirlOp B 1 = _; rw [twirlOp_one_l51 hB_sub]
    have hTt_eq : twirlOp B t = (α : ℂ) • (((1 + θ : ℝ) : ℂ) • twirlOp B p_X + (θ : ℂ) • I_mix) := by
      dsimp only [t]
      change twirlOpLin B ((α : ℂ) • (p_X + (θ : ℂ) • (twirlOp B p_X + I_mix))) = _
      rw [map_smul, map_add, map_smul, map_add]
      change (α : ℂ) • (twirlOp B p_X + (θ : ℂ) • (twirlOp B (twirlOp B p_X) + twirlOp B I_mix)) = _
      rw [twirlOp_idemp_l51 hB_sub hB_sub Finset.Subset.rfl, hTI]; push_cast
      ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [Matrix.le_iff, hTt_eq]
    have h1 : ((2 * θ⁻¹ : ℝ) : ℂ) • t - (α : ℂ) • (((1 + θ : ℝ) : ℂ) • twirlOp B p_X + (θ : ℂ) • I_mix) =
        ((2 * θ⁻¹ * α : ℝ) : ℂ) • p_X + ((α * (1 - θ) : ℝ) : ℂ) • twirlOp B p_X +
          ((α * (2 - θ) : ℝ) : ℂ) • I_mix := by
      dsimp only [t]; push_cast
      ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have hθne : (θ : ℂ) ≠ 0 := by exact_mod_cast hθ_pos.ne'
      field_simp [hθne]; ring
    rw [h1]
    exact ((hpX_psd.smul (Complex.zero_le_real.mpr (by positivity))).add
      ((twirlOp_posSemidef hB_sub hpX_psd).smul (Complex.zero_le_real.mpr (mul_nonneg hα_pos.le (by linarith only [hθ_le]))))).add
      (hImix_pd.posSemidef.smul (Complex.zero_le_real.mpr (mul_nonneg hα_pos.le (by linarith only [hθ_le]))))
  have htr_diff : trNorm (p_X - t) ≤ 4 * θ := by
    have hdiff : p_X - t = ((2 * α * θ : ℝ) : ℂ) • p_X + ((-(α * θ) : ℝ) : ℂ) • (twirlOp B p_X + I_mix) := by
      dsimp only [t]; push_cast
      ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have h1 : 1 - α = 2 * α * θ := by dsimp only [α]; field_simp [(by positivity : (0 : ℝ) < 1 + 2 * θ).ne']; ring
      have h1c : (1 : ℂ) - (α : ℂ) = 2 * (α : ℂ) * (θ : ℂ) := by exact_mod_cast h1
      linear_combination p_X a b * h1c
    rw [hdiff]
    have hnn1 : 0 ≤ 2 * α * θ := mul_nonneg (mul_nonneg (by norm_num) hα_pos.le) hθ_pos.le
    have hnn2 : 0 ≤ α * θ := mul_nonneg hα_pos.le hθ_pos.le
    have h1 : trNorm (((2 * α * θ : ℝ) : ℂ) • p_X + ((-(α * θ) : ℝ) : ℂ) • (twirlOp B p_X + I_mix)) ≤
        2 * α * θ + α * θ * (1 + 1) :=
      (trNorm_add_le (((2 * α * θ : ℝ) : ℂ) • p_X)
          (((-(α * θ) : ℝ) : ℂ) • (twirlOp B p_X + I_mix))).trans (add_le_add
        (by rw [trNorm_smul, Complex.norm_real, Real.norm_of_nonneg hnn1,
          trNorm_posSemidef_l51 hpX_psd, hpX_tr, Complex.one_re, mul_one])
        (by
          rw [trNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hnn2]
          have hsum := (trNorm_add_le (twirlOp B p_X) I_mix).trans_eq (by
            rw [trNorm_posSemidef_l51 (twirlOp_posSemidef hB_sub hpX_psd), twirlOp_trace hB_sub, hpX_tr,
              trNorm_posSemidef_l51 hImix_pd.posSemidef, hImix_tr, Complex.one_re])
          exact mul_le_mul_of_nonneg_left hsum hnn2))
    have hα_le1 : α ≤ 1 := by dsimp only [α]; exact inv_le_one_of_one_le₀ (by linarith only [hθ_pos])
    have hαθ : α * θ ≤ θ := mul_le_of_le_one_left hθ_pos.le hα_le1
    have hsum_eq : 2 * α * θ + α * θ * (1 + 1) = 4 * (α * θ) := by ring
    linarith only [h1, hsum_eq, hαθ]
  let L_rep : ℝ := 120 * (1 + ell)
  have hlog_rep := matrix_log_replacement_l51 hpX_psd ht_pd hpX_tr ht_tr rfl
    (L := L_rep) (M := 2) (by dsimp only [L_rep]; linarith only [hell_nn]) (by norm_num) hpX_le_2t
  have hps := powers_stormer_trNorm_l51 hpX_psd ht_pd.posSemidef
  have hrep_hs : hsNorm ((matLog p_X - matLog t) * X) ≤
      Real.sqrt (10 * (120 + 6) ^ 2 + 120 ^ 2 * 3) * C_damp * (Λ.card : ℝ) ^ (-10 : ℤ) := by
    have hL1 : 2 + L_rep ≤ (120 + 6) * (1 + ell) := by dsimp only [L_rep]; linarith only [h1ell_ge1]
    have hL2 : (2 + L_rep) ^ 2 ≤ (120 + 6) ^ 2 * (1 + ell) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hL1 2; rwa [mul_pow] at this
    have hexpL : Real.exp (-L_rep) ≤ Real.exp (-60 * ell) :=
      Real.exp_le_exp.mpr (by dsimp only [L_rep]; linarith only [hell_nn])
    have h1 : (2 + L_rep) ^ 2 * (hsNorm (cfc Real.sqrt p_X - cfc Real.sqrt t)) ^ 2 ≤
        (120 + 6) ^ 2 * (1 + ell) ^ 2 * (4 * Real.exp (-60 * ell)) := by
      rw [← hθ_eq]; exact mul_le_mul hL2 (hps.trans htr_diff) (sq_nonneg _) (by positivity)
    have h2 : L_rep ^ 2 * Real.exp (-L_rep) * (2 + 1) ≤
        120 ^ 2 * 3 * ((1 + ell) ^ 2 * Real.exp (-60 * ell)) := by
      dsimp only [L_rep]; rw [mul_pow]
      have := mul_le_mul_of_nonneg_left hexpL (by positivity : 0 ≤ (120 : ℝ) ^ 2 * (1 + ell) ^ 2 * (2 + 1))
      linarith only [this]
    have hnn : 0 ≤ 6 * (120 + 6) ^ 2 * ((1 + ell) ^ 2 * Real.exp (-60 * ell)) := by positivity
    have hsq_le : (hsNorm ((matLog p_X - matLog t) * X)) ^ 2 ≤
        (Real.sqrt (10 * (120 + 6) ^ 2 + 120 ^ 2 * 3) * C_damp * (Λ.card : ℝ) ^ (-10 : ℤ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have hsum : (hsNorm ((matLog p_X - matLog t) * X)) ^ 2 ≤
          (10 * (120 + 6) ^ 2 + 120 ^ 2 * 3) * ((1 + ell) ^ 2 * Real.exp (-60 * ell)) := by
        linarith only [hlog_rep, h1, h2, hnn]
      exact hsum.trans ((mul_le_mul_of_nonneg_left hdamp2_sq (by positivity)).trans_eq (by ring))
    nlinarith only [hsq_le, hsNorm_nonneg_21 ((matLog p_X - matLog t) * X),
      show 0 ≤ Real.sqrt (10 * (120 + 6) ^ 2 + 120 ^ 2 * 3) * C_damp * (Λ.card : ℝ) ^ (-10 : ℤ) by positivity]
  have hsplit_X : (matLog (X * X) + D) * X = (matLog p_X - matLog t) * X + (matLog t + D) * X := by
    rw [hpX_eq]; simp only [Matrix.add_mul, Matrix.sub_mul]; abel
  rw [hsplit_X, map_add]
  have htri := hsNorm_add_le_l51
    (Q_i ((matLog p_X - matLog t) * X))
    (Q_i ((matLog t + D) * X))
  have hext := hbound_ext t ht_pd ht_tr ht_lo hTt_le
  rw [hX_hs, mul_one] at hext
  have hrep2 : hsNorm (Q_i ((matLog p_X - matLog t) * X)) ≤
      2 * Real.sqrt (10 * (120 + 6) ^ 2 + 120 ^ 2 * 3) * C_damp * (Λ.card : ℝ) ^ (-10 : ℤ) :=
    (hQ_contr _).trans ((mul_le_mul_of_nonneg_left hrep_hs (by norm_num)).trans_eq (by ring))
  linarith only [htri, hrep2, hext]

/-- Piece 3 of Case 2 (extracted over opaque `n` for fast compilation):
linear-in-`δ` bound on `hsNorm ((matLog t - matLog ρ) * A)` via Bhatia–Kittaneh + log replacement. -/
private lemma piece3_log_rho_l51 {d q : ℕ} (QI : MatrixInequalityFacts d q)
    {n : Type} [Fintype n] [DecidableEq n]
    {X A Ahat ρ t : Matrix n n ℂ}
    (hρ_pd : ρ.PosDef) (hρ_tr : ρ.trace = 1)
    (ht_pd : t.PosDef) (ht_tr : t.trace = 1)
    {C_damp ell θ δ n_real : ℝ} (hCdamp_pos : 0 < C_damp)
    (hell_nn : 0 ≤ ell) (h1ell_ge1 : 1 ≤ 1 + ell)
    (hθ_eq : θ = Real.exp (-60 * ell)) (hθ_le : θ ≤ 1 / 16) (hδ_nn : 0 ≤ δ) (hn_nn : 0 ≤ n_real)
    (hAhat_sub_X : hsNorm (Ahat - X) ≤ 2 * δ)
    (hρ_sub_pA : trNorm (ρ - Ahat * Ahatᴴ) ≤ 4 * θ)
    (htr_pX_t : trNorm (X * Xᴴ - t) ≤ 10 * θ)
    (hρ_le_t : ρ ≤ ((2 * θ⁻¹ : ℝ) : ℂ) • t)
    (hAA_le_2ρ : A * Aᴴ ≤ (2 : ℂ) • ρ)
    (hdamp2_sq : (1 + ell) ^ 2 * Real.exp (-60 * ell) ≤ (C_damp * n_real) ^ 2) :
    hsNorm ((matLog t - matLog ρ) * A) ≤
      8 * (180 + 6) * (1 + ell) * δ +
      Real.sqrt (2 * ((180 + 6) ^ 2 * 60 + 180 ^ 2 * 3)) * C_damp * n_real := by
  have hθ_pos : 0 < θ := by rw [hθ_eq]; exact Real.exp_pos _
  let p_A : Matrix n n ℂ := Ahat * Ahatᴴ
  let p_X : Matrix n n ℂ := X * Xᴴ
  have hpA_psd : p_A.PosSemidef := by
    simpa [p_A, Matrix.conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self Ahatᴴ
  have hpX_psd : p_X.PosSemidef := by
    simpa [p_X, Matrix.conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self Xᴴ
  have hsqrt_diff : (hsNorm (cfc Real.sqrt ρ - cfc Real.sqrt t)) ^ 2 ≤ 16 * δ ^ 2 + 60 * θ := by
    have h1 : hsNorm (cfc Real.sqrt ρ - cfc Real.sqrt p_A) ≤ 2 * Real.sqrt θ := by
      have hps := (powers_stormer_trNorm_l51 hρ_pd.posSemidef hpA_psd).trans hρ_sub_pA
      have hsq : (hsNorm (cfc Real.sqrt ρ - cfc Real.sqrt p_A)) ^ 2 ≤ (2 * Real.sqrt θ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hθ_pos.le]; linarith only [hps]
      nlinarith only [hsq, hsNorm_nonneg_21 (cfc Real.sqrt ρ - cfc Real.sqrt p_A), Real.sqrt_nonneg θ]
    have h2 : hsNorm (cfc Real.sqrt p_A - cfc Real.sqrt p_X) ≤ 2 * Real.sqrt 2 * δ := by
      have hlip := abs_hs_lipschitz_l51 QI Ahatᴴ Xᴴ
      rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose] at hlip
      have hsub : Ahatᴴ - Xᴴ = (Ahat - X)ᴴ := (Matrix.conjTranspose_sub Ahat X).symm
      rw [hsub, hsNorm_conjTranspose_l51] at hlip
      exact hlip.trans ((mul_le_mul_of_nonneg_left hAhat_sub_X (Real.sqrt_nonneg 2)).trans_eq (by ring))
    have h3 : hsNorm (cfc Real.sqrt p_X - cfc Real.sqrt t) ≤ Real.sqrt 10 * Real.sqrt θ := by
      have hps := (powers_stormer_trNorm_l51 hpX_psd ht_pd.posSemidef).trans htr_pX_t
      have hsq : (hsNorm (cfc Real.sqrt p_X - cfc Real.sqrt t)) ^ 2 ≤ (Real.sqrt 10 * Real.sqrt θ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hθ_pos.le]; exact hps
      have hnn : 0 ≤ Real.sqrt 10 * Real.sqrt θ := mul_nonneg (Real.sqrt_nonneg 10) (Real.sqrt_nonneg θ)
      nlinarith only [hsq, hsNorm_nonneg_21 (cfc Real.sqrt p_X - cfc Real.sqrt t), hnn]
    have htri : hsNorm (cfc Real.sqrt ρ - cfc Real.sqrt t) ≤
        2 * Real.sqrt 2 * δ + (2 + Real.sqrt 10) * Real.sqrt θ := by
      have hsp : cfc Real.sqrt ρ - cfc Real.sqrt t =
          (cfc Real.sqrt ρ - cfc Real.sqrt p_A) + (cfc Real.sqrt p_A - cfc Real.sqrt p_X) +
          (cfc Real.sqrt p_X - cfc Real.sqrt t) := by abel
      rw [hsp]
      have ht := (hsNorm_add_le_l51
        ((cfc Real.sqrt ρ - cfc Real.sqrt p_A) + (cfc Real.sqrt p_A - cfc Real.sqrt p_X))
        (cfc Real.sqrt p_X - cfc Real.sqrt t)).trans
        (add_le_add (hsNorm_add_le_l51
          (cfc Real.sqrt ρ - cfc Real.sqrt p_A) (cfc Real.sqrt p_A - cfc Real.sqrt p_X)) le_rfl)
      linarith only [ht, h1, h2, h3]
    have hsq := pow_le_pow_left₀ (hsNorm_nonneg_21 _) htri 2
    have hab : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b => by nlinarith [sq_nonneg (a - b)]
    have hsq2 := hab (2 * Real.sqrt 2 * δ) ((2 + Real.sqrt 10) * Real.sqrt θ)
    have hA2 : 2 * (2 * Real.sqrt 2 * δ) ^ 2 = 16 * δ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
    have hB2 : 2 * ((2 + Real.sqrt 10) * Real.sqrt θ) ^ 2 ≤ 60 * θ := by
      rw [mul_pow, Real.sq_sqrt hθ_pos.le]
      have hs10 : Real.sqrt 10 ≤ 4 := by
        have h : Real.sqrt 10 ^ 2 ≤ 4 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith only [h, Real.sqrt_nonneg 10]
      have hsq10 : (2 + Real.sqrt 10) ^ 2 ≤ 30 := by
        have h1 : (2 + Real.sqrt 10) ^ 2 = 4 + 4 * Real.sqrt 10 + 10 := by
          have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10); nlinarith only [this]
        linarith only [h1, hs10]
      nlinarith only [hsq10, hθ_pos]
    linarith only [hsq, hsq2, hA2, hB2]
  let L_rep2 : ℝ := 180 * (1 + ell)
  have hsqrt_ρ_sq : cfc Real.sqrt ρ * (cfc Real.sqrt ρ)ᴴ = ρ := by
    rw [(cfc_isHermitian_poly hρ_pd.isHermitian _).eq, cfc_mul_cfc_poly hρ_pd.isHermitian]
    rw [cfc_congr_eig_poly hρ_pd.isHermitian (g := fun x : ℝ => x) fun a => Real.mul_self_sqrt (hρ_pd.eigenvalues_pos a).le]
    exact cfc_id_eq_poly hρ_pd.isHermitian
  have hlog_rep2 := matrix_log_replacement_l51 hρ_pd.posSemidef ht_pd hρ_tr ht_tr hsqrt_ρ_sq
    (L := L_rep2) (M := 2 * θ⁻¹) (by dsimp only [L_rep2]; linarith only [hell_nn]) (by positivity) hρ_le_t
  have hA_le_ρ : (hsNorm ((matLog t - matLog ρ) * A)) ^ 2 ≤
      2 * (hsNorm ((matLog ρ - matLog t) * cfc Real.sqrt ρ)) ^ 2 := by
    have hM_h : (matLog t - matLog ρ).IsHermitian :=
      (cfc_isHermitian_poly ht_pd.isHermitian _).sub (cfc_isHermitian_poly hρ_pd.isHermitian _)
    have h1 := hsNorm_mul_sq_le_of_psd_le_l51 hM_h (by norm_num : (0 : ℝ) ≤ 2) hAA_le_2ρ
    have h2 : Complex.re ((matLog t - matLog ρ) * ρ * (matLog t - matLog ρ)).trace =
        (hsNorm ((matLog ρ - matLog t) * cfc Real.sqrt ρ)) ^ 2 := by
      have hneg : matLog t - matLog ρ = -(matLog ρ - matLog t) := by abel
      have hM2_h : (matLog ρ - matLog t).IsHermitian :=
        (cfc_isHermitian_poly hρ_pd.isHermitian _).sub (cfc_isHermitian_poly ht_pd.isHermitian _)
      rw [hneg, neg_mul, mul_neg, neg_mul, neg_neg]
      unfold hsNorm
      have htr_nn : 0 ≤ Complex.re (((matLog ρ - matLog t) * cfc Real.sqrt ρ)ᴴ *
          ((matLog ρ - matLog t) * cfc Real.sqrt ρ)).trace := by
        have htr : Complex.re (((matLog ρ - matLog t) * cfc Real.sqrt ρ)ᴴ *
            ((matLog ρ - matLog t) * cfc Real.sqrt ρ)).trace =
            ∑ a, ∑ b, ‖((matLog ρ - matLog t) * cfc Real.sqrt ρ) a b‖ ^ 2 := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        rw [htr]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [Real.sq_sqrt htr_nn, Matrix.conjTranspose_mul, hM2_h.eq]
      congr 1
      symm
      calc ((cfc Real.sqrt ρ)ᴴ * (matLog ρ - matLog t) * ((matLog ρ - matLog t) * cfc Real.sqrt ρ)).trace
          = ((matLog ρ - matLog t) * ((matLog ρ - matLog t) * cfc Real.sqrt ρ) * (cfc Real.sqrt ρ)ᴴ).trace := by
              rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = ((matLog ρ - matLog t) * (matLog ρ - matLog t) * (cfc Real.sqrt ρ * (cfc Real.sqrt ρ)ᴴ)).trace := by
              simp only [Matrix.mul_assoc]
        _ = ((matLog ρ - matLog t) * ρ * (matLog ρ - matLog t)).trace := by
              rw [hsqrt_ρ_sq, Matrix.mul_assoc, Matrix.trace_mul_comm]
    rwa [h2] at h1
  have hL1 : 2 + L_rep2 ≤ (180 + 6) * (1 + ell) := by dsimp only [L_rep2]; linarith only [h1ell_ge1]
  have hL2 : (2 + L_rep2) ^ 2 ≤ (180 + 6) ^ 2 * (1 + ell) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hL1 2; rwa [mul_pow] at this
  have hexp_tail : Real.exp (-L_rep2) * (2 * θ⁻¹ + 1) ≤ 3 * Real.exp (-60 * ell) := by
    have hθinv_ge1 : 1 ≤ θ⁻¹ := (one_le_inv₀ hθ_pos).mpr (by linarith only [hθ_le])
    have hθinv_eq : θ⁻¹ = Real.exp (60 * ell) := by rw [hθ_eq, ← Real.exp_neg]; congr 1; ring
    have h1 : 2 * θ⁻¹ + 1 ≤ 3 * Real.exp (60 * ell) := by linarith only [hθinv_ge1, hθinv_eq]
    have h2 : Real.exp (-L_rep2) * Real.exp (60 * ell) ≤ Real.exp (-60 * ell) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by dsimp only [L_rep2]; linarith only [hell_nn])
    calc Real.exp (-L_rep2) * (2 * θ⁻¹ + 1)
        ≤ Real.exp (-L_rep2) * (3 * Real.exp (60 * ell)) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 3 * (Real.exp (-L_rep2) * Real.exp (60 * ell)) := by ring
      _ ≤ 3 * Real.exp (-60 * ell) := mul_le_mul_of_nonneg_left h2 (by norm_num)
  have hsq_A : (hsNorm ((matLog t - matLog ρ) * A)) ^ 2 ≤
      (8 * (180 + 6) * (1 + ell) * δ) ^ 2 +
      (Real.sqrt (2 * ((180 + 6) ^ 2 * 60 + 180 ^ 2 * 3)) * C_damp * n_real) ^ 2 := by
    have h1 : (2 + L_rep2) ^ 2 * (hsNorm (cfc Real.sqrt ρ - cfc Real.sqrt t)) ^ 2 ≤
        (180 + 6) ^ 2 * (1 + ell) ^ 2 * (16 * δ ^ 2 + 60 * Real.exp (-60 * ell)) := by
      rw [← hθ_eq]; exact mul_le_mul hL2 hsqrt_diff (sq_nonneg _) (by positivity)
    have h2 : L_rep2 ^ 2 * Real.exp (-L_rep2) * (2 * θ⁻¹ + 1) ≤
        180 ^ 2 * 3 * ((1 + ell) ^ 2 * Real.exp (-60 * ell)) := by
      dsimp only [L_rep2]; rw [mul_pow, mul_assoc]
      exact (mul_le_mul_of_nonneg_left hexp_tail (by positivity)).trans_eq (by ring)
    have h3 : 2 * ((180 + 6) ^ 2 * (1 + ell) ^ 2 * (16 * δ ^ 2)) ≤ (8 * (180 + 6) * (1 + ell) * δ) ^ 2 := by
      have : (0 : ℝ) ≤ 32 * (180 + 6) ^ 2 * (1 + ell) ^ 2 * δ ^ 2 := by positivity
      linarith only [this]
    have h4 : 2 * ((180 + 6) ^ 2 * 60 + 180 ^ 2 * 3) * ((1 + ell) ^ 2 * Real.exp (-60 * ell)) ≤
        (Real.sqrt (2 * ((180 + 6) ^ 2 * 60 + 180 ^ 2 * 3)) * C_damp * n_real) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      exact (mul_le_mul_of_nonneg_left hdamp2_sq (by positivity)).trans_eq (by ring)
    linarith only [hA_le_ρ, hlog_rep2, h1, h2, h3, h4]
  have ha : 0 ≤ 8 * (180 + 6) * (1 + ell) * δ := by positivity
  have hb : 0 ≤ Real.sqrt (2 * ((180 + 6) ^ 2 * 60 + 180 ^ 2 * 3)) * C_damp * n_real := by positivity
  have hsq_sum : (8 * (180 + 6) * (1 + ell) * δ) ^ 2 +
      (Real.sqrt (2 * ((180 + 6) ^ 2 * 60 + 180 ^ 2 * 3)) * C_damp * n_real) ^ 2 ≤
      (8 * (180 + 6) * (1 + ell) * δ +
        Real.sqrt (2 * ((180 + 6) ^ 2 * 60 + 180 ^ 2 * 3)) * C_damp * n_real) ^ 2 := by nlinarith only [ha, hb]
  nlinarith only [hsq_A, hsq_sum, hsNorm_nonneg_21 ((matLog t - matLog ρ) * A), ha, hb]

/-- Pure scalar helper for `hdir_Ahat`: bounds the local-vacuum CKG Dirichlet prefactor by `exp(-L^6)`. -/
private lemma dirichlet_scalar_bound_l51 {d p_θ b R₁ : ℕ}
    {C_vac c_vac c_u θ_u L M_pref S_req K_R C_upoly : ℝ}
    (hCvac_pos : 0 < C_vac) (hcvac_pos : 0 < c_vac) (hcu : 0 < c_u) (hθu_pos : 0 < θ_u)
    (hpθ_pos : 1 ≤ p_θ) (hpθ_mul : 1 ≤ (p_θ : ℝ) * θ_u)
    (hKR_ge1 : 1 ≤ K_R) (hKR_vac : 1 / c_vac ≤ K_R) (hKR_u : 1 / c_u ≤ K_R)
    (hSreq_ge1 : 1 ≤ S_req) (hSreq_eq : S_req = L ^ 6 + M_pref + 1)
    (hMpref_eq : M_pref = 2 * C_vac * (((2 * b + 1) ^ d : ℕ) : ℝ) * (1 + C_upoly))
    (hCupoly_eq : C_upoly = (3 : ℝ) ^ (2 * d) * ((2 : ℝ) ^ (2 * d * p_θ) * (1 + (((2 * d * p_θ : ℕ) : ℝ) / c_u) ^ (2 * d * p_θ))))
    (hR₁_eq : R₁ = Nat.ceil ((K_R * S_req) ^ p_θ)) :
    C_vac * (((2 * b + 1) ^ d : ℕ) : ℝ) *
      (Real.exp (-c_vac * (R₁ : ℝ)) +
        (((2 * R₁ + 1) ^ d : ℕ) : ℝ) ^ 2 * Real.exp (-2 * c_u * (R₁ : ℝ) ^ θ_u)) ≤
      Real.exp (-(L ^ 6)) := by
  have hCupoly_pos : 0 < C_upoly := by rw [hCupoly_eq]; positivity
  have hR₁_ceil : (K_R * S_req) ^ p_θ ≤ (R₁ : ℝ) := by rw [hR₁_eq]; exact Nat.le_ceil _
  have hR₁_ge1 : (1 : ℝ) ≤ (R₁ : ℝ) :=
    (one_le_pow₀ (by nlinarith only [hKR_ge1, hSreq_ge1])).trans hR₁_ceil
  have hpoly_u : (((2 * R₁ + 1) ^ d : ℕ) : ℝ) ^ 2 * Real.exp (-c_u * (R₁ : ℝ) ^ θ_u) ≤ C_upoly := by
    have h1 : (((2 * R₁ + 1) ^ d : ℕ) : ℝ) ^ 2 ≤ (3 : ℝ) ^ (2 * d) * (R₁ : ℝ) ^ (2 * d) := by
      have h2 : ((2 * R₁ + 1 : ℕ) : ℝ) ≤ 3 * (R₁ : ℝ) := by push_cast; linarith only [hR₁_ge1]
      have h3 := pow_le_pow_left₀ (by positivity) h2 (2 * d)
      rw [mul_pow] at h3
      calc (((2 * R₁ + 1) ^ d : ℕ) : ℝ) ^ 2 = ((2 * R₁ + 1 : ℕ) : ℝ) ^ (2 * d) := by
            push_cast; rw [← pow_mul, mul_comm d 2]
        _ ≤ (3 : ℝ) ^ (2 * d) * (R₁ : ℝ) ^ (2 * d) := h3
    have h2 : (R₁ : ℝ) ≤ (1 + (R₁ : ℝ) ^ θ_u) ^ p_θ := by
      have hru : (R₁ : ℝ) ≤ ((R₁ : ℝ) ^ θ_u) ^ p_θ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        calc (R₁ : ℝ) = (R₁ : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR₁_ge1 (by rw [mul_comm]; exact hpθ_mul)
      exact hru.trans (pow_le_pow_left₀ (by positivity) (by linarith) p_θ)
    have h3 : (R₁ : ℝ) ^ (2 * d) ≤ (1 + (R₁ : ℝ) ^ θ_u) ^ (2 * d * p_θ) := by
      have h := pow_le_pow_left₀ (by positivity) h2 (2 * d)
      rwa [← pow_mul, mul_comm p_θ (2 * d)] at h
    have hpe := poly_exp_bound_l51 (2 * d * p_θ) hcu (u := (R₁ : ℝ) ^ θ_u) (Real.rpow_nonneg (by positivity) θ_u)
    calc (((2 * R₁ + 1) ^ d : ℕ) : ℝ) ^ 2 * Real.exp (-c_u * (R₁ : ℝ) ^ θ_u)
        ≤ (3 : ℝ) ^ (2 * d) * ((1 + (R₁ : ℝ) ^ θ_u) ^ (2 * d * p_θ) * Real.exp (-c_u * (R₁ : ℝ) ^ θ_u)) := by
          have h13 : (((2 * R₁ + 1) ^ d : ℕ) : ℝ) ^ 2 ≤ (3 : ℝ) ^ (2 * d) * (1 + (R₁ : ℝ) ^ θ_u) ^ (2 * d * p_θ) :=
            h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
          exact (mul_le_mul_of_nonneg_right h13 (Real.exp_pos _).le).trans_eq (by ring)
      _ ≤ C_upoly := by rw [hCupoly_eq]; exact mul_le_mul_of_nonneg_left hpe (by positivity)
  have hexp_R1_vac : Real.exp (-c_vac * (R₁ : ℝ)) ≤ Real.exp (-M_pref) * Real.exp (-(L ^ 6)) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hge_pow : K_R * S_req ≤ (K_R * S_req) ^ p_θ := by
      calc K_R * S_req = (K_R * S_req) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ (by nlinarith only [hKR_ge1, hSreq_ge1]) hpθ_pos
    have hge : K_R * S_req ≤ (R₁ : ℝ) := hge_pow.trans hR₁_ceil
    have hcv : S_req ≤ c_vac * (R₁ : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hKR_vac (by linarith only [hSreq_ge1])).trans hge) hcvac_pos.le
      rwa [← mul_assoc, mul_one_div_cancel hcvac_pos.ne', one_mul] at h2
    linarith only [hcv, hSreq_eq]
  have hexp_R1_u : Real.exp (-c_u * (R₁ : ℝ) ^ θ_u) ≤ Real.exp (-M_pref) * Real.exp (-(L ^ 6)) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hge : K_R * S_req ≤ (R₁ : ℝ) ^ θ_u := by
      have h1 : ((K_R * S_req) ^ p_θ) ^ θ_u ≤ (R₁ : ℝ) ^ θ_u :=
        Real.rpow_le_rpow (by positivity) hR₁_ceil hθu_pos.le
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
      have h2 : K_R * S_req ≤ (K_R * S_req) ^ ((p_θ : ℝ) * θ_u) := by
        calc K_R * S_req = (K_R * S_req) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by nlinarith only [hKR_ge1, hSreq_ge1]) hpθ_mul
      exact h2.trans h1
    have hcu' : S_req ≤ c_u * (R₁ : ℝ) ^ θ_u := by
      have h2 := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hKR_u (by linarith only [hSreq_ge1])).trans hge) hcu.le
      rwa [← mul_assoc, mul_one_div_cancel hcu.ne', one_mul] at h2
    linarith only [hcu', hSreq_eq]
  have h2exp_u : (((2 * R₁ + 1) ^ d : ℕ) : ℝ) ^ 2 * Real.exp (-2 * c_u * (R₁ : ℝ) ^ θ_u) ≤
      C_upoly * (Real.exp (-M_pref) * Real.exp (-(L ^ 6))) := by
    have hsplit : Real.exp (-2 * c_u * (R₁ : ℝ) ^ θ_u) =
        Real.exp (-c_u * (R₁ : ℝ) ^ θ_u) * Real.exp (-c_u * (R₁ : ℝ) ^ θ_u) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul hpoly_u hexp_R1_u (Real.exp_pos _).le hCupoly_pos.le
  have hMexp : M_pref * Real.exp (-M_pref) ≤ 1 := by
    have h1 : M_pref ≤ Real.exp M_pref := by linarith only [Real.add_one_le_exp M_pref]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-M_pref)).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
  calc C_vac * (((2 * b + 1) ^ d : ℕ) : ℝ) *
        (Real.exp (-c_vac * (R₁ : ℝ)) +
          (((2 * R₁ + 1) ^ d : ℕ) : ℝ) ^ 2 * Real.exp (-2 * c_u * (R₁ : ℝ) ^ θ_u))
      ≤ C_vac * (((2 * b + 1) ^ d : ℕ) : ℝ) *
        (Real.exp (-M_pref) * Real.exp (-(L ^ 6)) +
          C_upoly * (Real.exp (-M_pref) * Real.exp (-(L ^ 6)))) :=
        mul_le_mul_of_nonneg_left (add_le_add hexp_R1_vac h2exp_u) (by positivity)
    _ = (M_pref / 2) * Real.exp (-M_pref) * Real.exp (-(L ^ 6)) := by rw [hMpref_eq]; ring
    _ ≤ (M_pref * Real.exp (-M_pref)) * Real.exp (-(L ^ 6)) := by
        have hnn : 0 ≤ (M_pref / 2) * Real.exp (-M_pref) * Real.exp (-(L ^ 6)) := by rw [hMpref_eq]; positivity
        linarith only [hnn]
    _ ≤ 1 * Real.exp (-(L ^ 6)) := mul_le_mul_of_nonneg_right hMexp (Real.exp_pos _).le
    _ = Real.exp (-(L ^ 6)) := one_mul _

/-- Operator norm bound on `T_ρ = matLog ρ + D` (shared by Pieces 4 and 5 of Case 2). -/
private lemma opNorm_T_rho_le_l51 {d q : ℕ}
    {Λ Bplus : Finset (Site d)} (hBp_sub : Bplus ⊆ Λ)
    {D p_A ρ : Op d q Λ} (hpA_psd : p_A.PosSemidef) (hρ_pd : ρ.PosDef) (hρ_tr : ρ.trace = 1)
    {Jp L ε : ℝ} (hε_eq : ε = Real.exp (-(L ^ 4))) (hε_le : ε ≤ 1 / 4)
    (hρ_eq : ρ = ((1 - 2 * ε : ℝ) : ℂ) • p_A + (ε : ℂ) • twirlOp Bplus p_A +
      ((ε / (2 : ℝ) ^ (q * Λ.card) : ℝ) : ℂ) • (1 : Op d q Λ))
    (hD_op : opNorm D ≤ Jp * (Λ.card : ℝ)) :
    opNorm (matLog ρ + D) ≤ L ^ 4 + ((q : ℝ) + Jp) * (Λ.card : ℝ) := by
  let dim : ℝ := (2 : ℝ) ^ (q * Λ.card)
  have hdim_pos : 0 < dim := by dsimp only [dim]; positivity
  have hdim_ge1 : 1 ≤ dim := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hε_pos : 0 < ε := by rw [hε_eq]; exact Real.exp_pos _
  have hρ_lo : ((ε / dim : ℝ) : ℂ) • (1 : Op d q Λ) ≤ ρ := by
    rw [Matrix.le_iff]
    have h1 : ρ - ((ε / dim : ℝ) : ℂ) • (1 : Op d q Λ) =
        ((1 - 2 * ε : ℝ) : ℂ) • p_A + (ε : ℂ) • twirlOp Bplus p_A := by rw [hρ_eq]; abel
    rw [h1]
    exact (hpA_psd.smul (Complex.zero_le_real.mpr (by linarith only [hε_le]))).add
      ((twirlOp_posSemidef hBp_sub hpA_psd).smul (Complex.zero_le_real.mpr hε_pos.le))
  have hρ_le1 : ρ ≤ (1 : Op d q Λ) := psd_le_one_of_trace_one_l51 hρ_pd.posSemidef hρ_tr
  have hlogρ := opNorm_matLog_le_of_bounds_l51 hρ_pd (by positivity)
    ((div_le_one hdim_pos).mpr (by linarith only [hε_le, hdim_ge1])) hρ_lo hρ_le1
  have hlog_bd : Real.log (ε / dim)⁻¹ ≤ L ^ 4 + (q : ℝ) * (Λ.card : ℝ) := by
    rw [inv_div, Real.log_div hdim_pos.ne' hε_pos.ne', hε_eq, Real.log_exp]
    have hlogdim : Real.log dim ≤ (q : ℝ) * (Λ.card : ℝ) := by
      dsimp only [dim]; rw [Real.log_pow, Nat.cast_mul]
      have hlog2 : Real.log 2 ≤ 1 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h1
          _ = 1 := Real.log_exp 1
      nlinarith only [hlog2, show 0 ≤ (q : ℝ) * (Λ.card : ℝ) by positivity]
    linarith only [hlogdim]
  have htri := norm_add_le (matLog ρ) D
  change ‖matLog ρ + D‖ ≤ _
  have h1 : ‖matLog ρ‖ ≤ Real.log (ε / dim)⁻¹ := hlogρ
  have h2 : ‖D‖ ≤ Jp * (Λ.card : ℝ) := hD_op
  linarith only [htri, h1, hlog_bd, h2]

/-- Piece 4 of Case 2 (extracted for fast compilation under default heartbeats). -/
private lemma piece4_W_rho_l51 {d q : ℕ}
    {Λ B : Finset (Site d)} (hB_sub : B ⊆ Λ)
    {Q_i : SuperOp d q Λ} {D A ρ : Op d q Λ} (hD_herm : D.IsHermitian) (hρ_pd : ρ.PosDef)
    {Jp C_L C_damp ell L c_21 : ℝ} {k_L m_damp : ℕ}
    (hJp_nn : 0 ≤ Jp) (hCL_pos : 0 < C_L) (hCdamp_pos : 0 < C_damp)
    (hCd_ge1 : 1 ≤ C_damp) (hell_nn : 0 ≤ ell) (h1ell_ge1 : 1 ≤ 1 + ell)
    (hL_nn : 0 ≤ L) (hL_ge_ell : 200 * (1 + ell) ≤ c_21 * L) (hL_le : L ≤ C_L * (1 + ell) ^ k_L)
    (hm_ge : 4 * k_L ≤ m_damp)
    (hTρ_op : opNorm (matLog ρ + D) ≤ L ^ 4 + ((q : ℝ) + Jp) * (Λ.card : ℝ))
    (hQ_contr : ∀ Y : Op d q Λ, hsNorm (Q_i Y) ≤ 2 * hsNorm Y)
    (hn_exp_le : (Λ.card : ℝ) * Real.exp (-100 * ell) ≤ (Λ.card : ℝ) ^ (-10 : ℤ))
    (hexp_le_n : ∀ m : ℕ, 10 ≤ m → Real.exp (-(m : ℝ) * ell) ≤ (Λ.card : ℝ) ^ (-10 : ℤ))
    (hpe_m : (1 + ell) ^ m_damp * Real.exp (-40 * ell) ≤ C_damp)
    (hAA_le_2ρ : A * Aᴴ ≤ (2 : ℂ) • ρ)
    (hWρ_tr : trNorm (((matLog ρ + D) - twirlOp B (matLog ρ + D)) * ρ) ≤ Real.exp (-c_21 * L)) :
    hsNorm (Q_i (((matLog ρ + D) - twirlOp B (matLog ρ + D)) * A)) ≤
      4 * Real.sqrt (C_L ^ 4 + (q : ℝ) + Jp + 1) * C_damp * (Λ.card : ℝ) ^ (-10 : ℤ) := by
  let T_ρ : Op d q Λ := matLog ρ + D
  let W_ρ : Op d q Λ := T_ρ - twirlOp B T_ρ
  have hL4_le : L ^ 4 ≤ C_L ^ 4 * (1 + ell) ^ (4 * k_L) := by
    have h := pow_le_pow_left₀ hL_nn hL_le 4
    rw [mul_pow, ← pow_mul, mul_comm k_L 4] at h; exact h
  have hTρ_h : T_ρ.IsHermitian := (cfc_isHermitian_poly hρ_pd.isHermitian _).add hD_herm
  have hWρ_h : W_ρ.IsHermitian := hTρ_h.sub (twirlOp_isHermitian hB_sub hTρ_h)
  have hWρ_op : opNorm W_ρ ≤ 2 * (L ^ 4 + ((q : ℝ) + Jp) * (Λ.card : ℝ)) := by
    dsimp only [W_ρ]
    have htri := norm_sub_le T_ρ (twirlOp B T_ρ)
    have htw := twirlOp_opNorm_le_l51 hB_sub T_ρ
    change ‖T_ρ - twirlOp B T_ρ‖ ≤ _
    have h1 : ‖T_ρ‖ ≤ L ^ 4 + ((q : ℝ) + Jp) * (Λ.card : ℝ) := hTρ_op
    have h2 : ‖twirlOp B T_ρ‖ ≤ ‖T_ρ‖ := htw
    linarith only [htri, h1, h2]
  have hsq_W : (hsNorm (W_ρ * A)) ^ 2 ≤ 2 * opNorm W_ρ * trNorm (W_ρ * ρ) := by
    have h1 := hsNorm_mul_sq_le_of_psd_le_l51 hWρ_h (by norm_num : (0 : ℝ) ≤ 2) hAA_le_2ρ
    have htr : Complex.re (W_ρ * ρ * W_ρ).trace ≤ opNorm W_ρ * trNorm (W_ρ * ρ) := by
      have hcyc : (W_ρ * ρ * W_ρ).trace = (W_ρ * (W_ρ * ρ)).trace := by rw [Matrix.trace_mul_comm]
      rw [hcyc]; exact trace_re_mul_le_opNorm_mul_trNorm W_ρ (W_ρ * ρ)
    linarith only [h1, htr]
  have hexp_200 : Real.exp (-c_21 * L) ≤ Real.exp (-200 * ell) :=
    Real.exp_le_exp.mpr (by linarith only [hL_ge_ell])
  have hbd_prod : (L ^ 4 + ((q : ℝ) + Jp) * (Λ.card : ℝ)) * Real.exp (-200 * ell) ≤
      (C_L ^ 4 + (q : ℝ) + Jp + 1) * (C_damp * (Λ.card : ℝ) ^ (-10 : ℤ)) ^ 2 := by
    have hsplit1 : Real.exp (-200 * ell) = Real.exp (-40 * ell) * Real.exp (-160 * ell) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 : L ^ 4 * Real.exp (-200 * ell) ≤ C_L ^ 4 * (C_damp * (Λ.card : ℝ) ^ (-10 : ℤ)) ^ 2 := by
      have hpow : (1 + ell) ^ (4 * k_L) ≤ (1 + ell) ^ m_damp := pow_le_pow_right₀ h1ell_ge1 hm_ge
      have hexp160 : Real.exp (-160 * ell) ≤ ((Λ.card : ℝ) ^ (-10 : ℤ)) ^ 2 := by
        have h := hexp_le_n 10 le_rfl
        have h2 : Real.exp (-160 * ell) ≤ Real.exp (-20 * ell) := Real.exp_le_exp.mpr (by linarith only [hell_nn])
        have h3 : Real.exp (-20 * ell) = (Real.exp (-10 * ell)) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        exact h2.trans (h3 ▸ pow_le_pow_left₀ (Real.exp_pos _).le (by simpa using h) 2)
      have hCd_sq : C_damp ≤ C_damp ^ 2 := by nlinarith only [hCd_ge1]
      rw [hsplit1, mul_pow]
      calc L ^ 4 * (Real.exp (-40 * ell) * Real.exp (-160 * ell))
          ≤ (C_L ^ 4 * (1 + ell) ^ m_damp) * (Real.exp (-40 * ell) * Real.exp (-160 * ell)) :=
            mul_le_mul_of_nonneg_right (hL4_le.trans (mul_le_mul_of_nonneg_left hpow (by positivity))) (by positivity)
        _ = C_L ^ 4 * (((1 + ell) ^ m_damp * Real.exp (-40 * ell)) * Real.exp (-160 * ell)) := by ring
        _ ≤ C_L ^ 4 * (C_damp * ((Λ.card : ℝ) ^ (-10 : ℤ)) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hpe_m hexp160 (Real.exp_pos _).le hCdamp_pos.le) (by positivity)
        _ ≤ C_L ^ 4 * (C_damp ^ 2 * ((Λ.card : ℝ) ^ (-10 : ℤ)) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCd_sq (sq_nonneg _)) (by positivity)
    have h2 : ((q : ℝ) + Jp) * (Λ.card : ℝ) * Real.exp (-200 * ell) ≤
        ((q : ℝ) + Jp) * (C_damp * (Λ.card : ℝ) ^ (-10 : ℤ)) ^ 2 := by
      have hsp : Real.exp (-200 * ell) = Real.exp (-100 * ell) * Real.exp (-100 * ell) := by
        rw [← Real.exp_add]; congr 1; ring
      have h100 := hexp_le_n 100 (by omega)
      have hn100 : (Λ.card : ℝ) * Real.exp (-200 * ell) ≤ ((Λ.card : ℝ) ^ (-10 : ℤ)) ^ 2 := by
        rw [hsp, ← mul_assoc, sq]
        exact mul_le_mul hn_exp_le (by simpa using h100) (Real.exp_pos _).le (by positivity)
      have hCd2 : 1 ≤ C_damp ^ 2 := by nlinarith only [hCd_ge1]
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (hn100.trans (by nlinarith only [hCd2, show 0 ≤ ((Λ.card : ℝ) ^ (-10 : ℤ)) ^ 2 by positivity]))
        (by positivity)
    have h3 : (0 : ℝ) ≤ 1 * (C_damp * (Λ.card : ℝ) ^ (-10 : ℤ)) ^ 2 := by positivity
    linarith only [h1, h2, h3]
  have hsq_fin : (hsNorm (W_ρ * A)) ^ 2 ≤
      (2 * Real.sqrt (C_L ^ 4 + (q : ℝ) + Jp + 1) * C_damp * (Λ.card : ℝ) ^ (-10 : ℤ)) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have h1 : 2 * opNorm W_ρ * trNorm (W_ρ * ρ) ≤
        4 * ((L ^ 4 + ((q : ℝ) + Jp) * (Λ.card : ℝ)) * Real.exp (-200 * ell)) := by
      have h := mul_le_mul hWρ_op (hWρ_tr.trans hexp_200) (trNorm_nonneg _) (by positivity)
      linarith only [h]
    exact hsq_W.trans (h1.trans ((mul_le_mul_of_nonneg_left hbd_prod (by norm_num)).trans_eq (by ring)))
  have hnorm_W : hsNorm (W_ρ * A) ≤
      2 * Real.sqrt (C_L ^ 4 + (q : ℝ) + Jp + 1) * C_damp * (Λ.card : ℝ) ^ (-10 : ℤ) := by
    nlinarith only [hsq_fin, hsNorm_nonneg_21 (W_ρ * A),
      show 0 ≤ 2 * Real.sqrt (C_L ^ 4 + (q : ℝ) + Jp + 1) * C_damp * (Λ.card : ℝ) ^ (-10 : ℤ) by positivity]
  calc hsNorm (Q_i (W_ρ * A)) ≤ 2 * hsNorm (W_ρ * A) := hQ_contr _
    _ ≤ _ := by linarith only [hnorm_W]

/-- Piece 5 of Case 2 (extracted for fast compilation under default heartbeats). -/
private lemma piece5_twirl_rho_l51 {d q : ℕ}
    {Λ B : Finset (Site d)} (hB_sub : B ⊆ Λ)
    {Q_i Q_B : SuperOp d q Λ} (hQB_supp : SuperOpSupportedIn B hB_sub Q_B)
    {T_ρ A : Op d q Λ} (hQA : Q_i A = 0) (hA_le1 : hsNorm A ≤ 1)
    {C_u Jp C_L C_damp ell L : ℝ} {k_L : ℕ}
    (hCu : 0 < C_u) (hJp_nn : 0 ≤ Jp) (hCL_pos : 0 < C_L)
    (hCd_ge1 : 1 ≤ C_damp) (hell_nn : 0 ≤ ell) (hL_nn : 0 ≤ L)
    (hL_le : L ≤ C_L * (1 + ell) ^ k_L)
    (hTρ_op : opNorm T_ρ ≤ L ^ 4 + ((q : ℝ) + Jp) * (Λ.card : ℝ))
    (hQi_QB_err : superOpHSNorm (Q_i - Q_B) ≤ C_u * Real.exp (-100 * ell))
    (hn_exp_le : (Λ.card : ℝ) * Real.exp (-100 * ell) ≤ (Λ.card : ℝ) ^ (-10 : ℤ))
    (hdamp_4kL : (1 + ell) ^ (4 * k_L) * Real.exp (-60 * ell) ≤ C_damp * (Λ.card : ℝ) ^ (-10 : ℤ)) :
    hsNorm (Q_i (twirlOp B T_ρ * A)) ≤
      2 * C_u * (C_L ^ 4 + (q : ℝ) + Jp + 1) * C_damp * (Λ.card : ℝ) ^ (-10 : ℤ) := by
  have hL4_le : L ^ 4 ≤ C_L ^ 4 * (1 + ell) ^ (4 * k_L) := by
    have h := pow_le_pow_left₀ hL_nn hL_le 4
    rw [mul_pow, ← pow_mul, mul_comm k_L 4] at h; exact h
  obtain ⟨M₅, hM₅⟩ := twirlOp_eq_embedOp_sdiff_l51 B T_ρ
  have h1 : hsNorm (Q_i (twirlOp B T_ρ * A)) ≤
      2 * superOpHSNorm (Q_i - Q_B) * opNorm (twirlOp B T_ρ) * hsNorm A := by
    rw [hM₅]; exact hsNorm_Q_leftMul_ext_le_l51 hB_sub hQB_supp hQA M₅
  have hprod_le : (L ^ 4 + ((q : ℝ) + Jp) * (Λ.card : ℝ)) * Real.exp (-100 * ell) ≤
      (C_L ^ 4 + (q : ℝ) + Jp + 1) * C_damp * (Λ.card : ℝ) ^ (-10 : ℤ) := by
    have h1' : L ^ 4 * Real.exp (-100 * ell) ≤ C_L ^ 4 * C_damp * (Λ.card : ℝ) ^ (-10 : ℤ) := by
      have hle : Real.exp (-100 * ell) ≤ Real.exp (-60 * ell) := Real.exp_le_exp.mpr (by linarith only [hell_nn])
      calc L ^ 4 * Real.exp (-100 * ell)
          ≤ (C_L ^ 4 * (1 + ell) ^ (4 * k_L)) * Real.exp (-60 * ell) :=
            mul_le_mul hL4_le hle (Real.exp_pos _).le (by positivity)
        _ = C_L ^ 4 * ((1 + ell) ^ (4 * k_L) * Real.exp (-60 * ell)) := by ring
        _ ≤ C_L ^ 4 * (C_damp * (Λ.card : ℝ) ^ (-10 : ℤ)) := mul_le_mul_of_nonneg_left hdamp_4kL (by positivity)
        _ = _ := by ring
    have h2' : ((q : ℝ) + Jp) * (Λ.card : ℝ) * Real.exp (-100 * ell) ≤
        ((q : ℝ) + Jp) * C_damp * (Λ.card : ℝ) ^ (-10 : ℤ) := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hn_exp_le (by positivity)).trans
        (by nlinarith only [hCd_ge1, show 0 ≤ ((q : ℝ) + Jp) * (Λ.card : ℝ) ^ (-10 : ℤ) by positivity])
    have h3' : 0 ≤ 1 * C_damp * (Λ.card : ℝ) ^ (-10 : ℤ) := by positivity
    linarith only [h1', h2', h3']
  have htw_op : opNorm (twirlOp B T_ρ) ≤ L ^ 4 + ((q : ℝ) + Jp) * (Λ.card : ℝ) :=
    (twirlOp_opNorm_le_l51 hB_sub T_ρ).trans hTρ_op
  have htw_nn : 0 ≤ opNorm (twirlOp B T_ρ) := norm_nonneg (twirlOp B T_ρ)
  have hstep1 : 2 * superOpHSNorm (Q_i - Q_B) * opNorm (twirlOp B T_ρ) ≤
      2 * (C_u * Real.exp (-100 * ell)) * (L ^ 4 + ((q : ℝ) + Jp) * (Λ.card : ℝ)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hQi_QB_err (by norm_num)) htw_op htw_nn (by positivity)
  have hstep2 : 2 * superOpHSNorm (Q_i - Q_B) * opNorm (twirlOp B T_ρ) * hsNorm A ≤
      2 * (C_u * Real.exp (-100 * ell)) * (L ^ 4 + ((q : ℝ) + Jp) * (Λ.card : ℝ)) * 1 :=
    mul_le_mul hstep1 hA_le1 (hsNorm_nonneg_21 A) (by positivity)
  have hstep3 : 2 * (C_u * Real.exp (-100 * ell)) * (L ^ 4 + ((q : ℝ) + Jp) * (Λ.card : ℝ)) * 1 ≤
      2 * C_u * (C_L ^ 4 + (q : ℝ) + Jp + 1) * C_damp * (Λ.card : ℝ) ^ (-10 : ℤ) := by
    have heq : 2 * (C_u * Real.exp (-100 * ell)) * (L ^ 4 + ((q : ℝ) + Jp) * (Λ.card : ℝ)) * 1 =
        2 * C_u * ((L ^ 4 + ((q : ℝ) + Jp) * (Λ.card : ℝ)) * Real.exp (-100 * ell)) := by ring
    rw [heq]
    exact (mul_le_mul_of_nonneg_left hprod_le (by positivity)).trans_eq (by ring)
  exact (h1.trans hstep2).trans hstep3

/-- Case 2 (`δ < 1/2`): common mixture with `A` + Lemma 2.1 + Bhatia–Kittaneh linear-in-`δ` bound. -/
private lemma case2_small_delta_l51 {d q : ℕ} (QI : MatrixInequalityFacts d q)
    {Λ B Bplus : Finset (Site d)} (hB_sub : B ⊆ Λ) (hBp_sub : Bplus ⊆ Λ) (hB_Bp : B ⊆ Bplus)
    {Q_i Q_B : SuperOp d q Λ} (hQB_supp : SuperOpSupportedIn B hB_sub Q_B)
    {D X A : Op d q Λ} (hX_herm : X.IsHermitian) (hX_hs : hsNorm X = 1)
    (hQA : Q_i A = 0) (_hQB' : Q_i (X - A) = 0)
    (hA_le1 : hsNorm A ≤ 1) (hδ_small : hsNorm (X - A) < 1 / 2)
    {C_u Jp C_Bterm C_L C_damp ell θ L c_21 : ℝ} {p_θ k_L m_damp : ℕ}
    (hCu : 0 < C_u) (hJp_nn : 0 ≤ Jp) (hCL_pos : 0 < C_L) (hCdamp_pos : 0 < C_damp)
    (hCd_ge1 : 1 ≤ C_damp) (hn_ge1 : (1 : ℝ) ≤ (Λ.card : ℝ))
    (hell_nn : 0 ≤ ell) (h1ell_ge1 : 1 ≤ 1 + ell)
    (hθ_eq : θ = Real.exp (-60 * ell)) (hθ_le : θ ≤ 1 / 16)
    (hL_ge1 : 1 ≤ L) (hL_ge60 : 60 * (1 + ell) ≤ L)
    (hL_ge_ell : 200 * (1 + ell) ≤ c_21 * L) (hL_le : L ≤ C_L * (1 + ell) ^ k_L)
    (hm_ge : 4 * k_L ≤ m_damp)
    (hD_op : opNorm D ≤ Jp * (Λ.card : ℝ))
    (hQ_contr : ∀ Y : Op d q Λ, hsNorm (Q_i Y) ≤ 2 * hsNorm Y)
    (hQi_QB_err : superOpHSNorm (Q_i - Q_B) ≤ C_u * Real.exp (-100 * ell))
    (hn_exp_le : (Λ.card : ℝ) * Real.exp (-100 * ell) ≤ (Λ.card : ℝ) ^ (-10 : ℤ))
    (hexp_le_n : ∀ m : ℕ, 10 ≤ m → Real.exp (-(m : ℝ) * ell) ≤ (Λ.card : ℝ) ^ (-10 : ℤ))
    (hdamp_4kL : (1 + ell) ^ (4 * k_L) * Real.exp (-60 * ell) ≤ C_damp * (Λ.card : ℝ) ^ (-10 : ℤ))
    (hdamp2_sq : (1 + ell) ^ 2 * Real.exp (-60 * ell) ≤ (C_damp * (Λ.card : ℝ) ^ (-10 : ℤ)) ^ 2)
    (hpe_m : (1 + ell) ^ m_damp * Real.exp (-40 * ell) ≤ C_damp)
    (hbound_ext_B' : ∀ (t : Op d q Λ), t.PosDef → t.trace = 1 →
      ((θ / (2 * (2 : ℝ) ^ (q * Λ.card)) : ℝ) : ℂ) • (1 : Op d q Λ) ≤ t →
      twirlOp B t ≤ ((2 * θ⁻¹ : ℝ) : ℂ) • t →
      hsNorm (Q_i ((matLog t + D) * (X - A))) ≤
        2 * C_Bterm * (1 + ell) ^ (d * p_θ + 1) * hsNorm (X - A) +
        2 * C_u * (65 + (q : ℝ) + Jp) * C_damp * (Λ.card : ℝ) ^ (-10 : ℤ))
    (hD_herm : D.IsHermitian)
    (hWρ_tr :
      let Ahat : Op d q Λ := (((hsNorm A)⁻¹ : ℝ) : ℂ) • A
      let ν := Ahat * Ahatᴴ
      let ε := Real.exp (-(L ^ 4))
      let ρ := ((1 - 2 * ε : ℝ) : ℂ) • ν + (ε : ℂ) • twirlOp Bplus ν +
        ((ε / (2 : ℝ) ^ (q * Λ.card) : ℝ) : ℂ) • (1 : Op d q Λ)
      let T := matLog ρ + D
      let W := T - twirlOp B T
      trNorm (W * ρ) ≤ Real.exp (-c_21 * L)) :
    hsNorm (Q_i ((matLog (X * X) + D) * X)) ≤
      (2 * C_Bterm * (1 + ell) ^ (d * p_θ + 1) + 16 * (180 + 6) * (1 + ell)) * hsNorm (X - A) +
      (2 * C_u * (65 + (q : ℝ) + Jp) * C_damp +
        2 * C_u * (C_L ^ 4 + (q : ℝ) + Jp + 1) * C_damp +
        2 * Real.sqrt (10 * (120 + 6) ^ 2 + 120 ^ 2 * 3) * C_damp +
        2 * Real.sqrt (2 * ((180 + 6) ^ 2 * 60 + 180 ^ 2 * 3)) * C_damp +
        4 * Real.sqrt (C_L ^ 4 + (q : ℝ) + Jp + 1) * C_damp) * (Λ.card : ℝ) ^ (-10 : ℤ) := by
  let B' : Op d q Λ := X - A
  let δ : ℝ := hsNorm B'
  let dim : ℝ := (2 : ℝ) ^ (q * Λ.card)
  have hdim_pos : 0 < dim := by dsimp only [dim]; positivity
  have hdim_ge1 : 1 ≤ dim := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hθ_pos : 0 < θ := by rw [hθ_eq]; exact Real.exp_pos _
  have hA_gt_half : 1 / 2 < hsNorm A := by
    have htri : hsNorm X ≤ hsNorm A + hsNorm B' := by
      have h : X = A + B' := by dsimp only [B']; abel
      rw [h]; exact hsNorm_add_le_l51 A B'
    rw [hX_hs] at htri; linarith only [htri, hδ_small]
  have hA_pos : 0 < hsNorm A := by linarith only [hA_gt_half]
  let Ahat : Op d q Λ := (((hsNorm A)⁻¹ : ℝ) : ℂ) • A
  have hAhat_hs : hsNorm Ahat = 1 := by
    dsimp only [Ahat]; rw [hsNorm_smul_l51, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hA_pos.le), inv_mul_cancel₀ hA_pos.ne']
  have hAhat_sub_X : hsNorm (Ahat - X) ≤ 2 * δ := by
    have hsplit : Ahat - X = (Ahat - A) + (-B') := by dsimp only [B']; abel
    rw [hsplit]
    have htri := hsNorm_add_le_l51 (Ahat - A) (-B')
    rw [hsNorm_neg_l51] at htri
    have hAA : hsNorm (Ahat - A) = 1 - hsNorm A := by
      have hsc : Ahat - A = ((((hsNorm A)⁻¹ - 1 : ℝ) : ℂ)) • A := by
        dsimp only [Ahat]; push_cast; rw [sub_smul, one_smul]
      rw [hsc, hsNorm_smul_l51, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr ((one_le_inv₀ hA_pos).mpr hA_le1)),
        sub_mul, inv_mul_cancel₀ hA_pos.ne', one_mul]
    have h1mA : 1 - hsNorm A ≤ δ := by
      have htri' : hsNorm X ≤ hsNorm A + hsNorm B' := by
        have h : X = A + B' := by dsimp only [B']; abel
        rw [h]; exact hsNorm_add_le_l51 A B'
      rw [hX_hs] at htri'; dsimp only [δ]; linarith only [htri']
    linarith only [htri, hAA, h1mA]
  let p_X : Op d q Λ := X * Xᴴ
  have hpX_eq : p_X = X * X := by dsimp only [p_X]; rw [hX_herm.eq]
  have hpX_psd : p_X.PosSemidef := by
    simpa [p_X, Matrix.conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self Xᴴ
  have hpX_tr : p_X.trace = 1 := by
    have hsq : (hsNorm X) ^ 2 = 1 := by rw [hX_hs, one_pow]
    have h1 : Complex.re p_X.trace = 1 := by
      dsimp only [p_X]; rw [Matrix.trace_mul_comm]
      have htr : Complex.re (Xᴴ * X).trace = ∑ a, ∑ b, ‖X a b‖ ^ 2 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [htr, ← hsNorm_sq_eq_sum_21, hsq]
    have him : Complex.im p_X.trace = 0 := by
      have h := congr_arg star (Matrix.trace_conjTranspose p_X)
      rw [hpX_psd.isHermitian.eq, star_involutive] at h
      have h2 := congr_arg Complex.im h; simp at h2; linarith only [h2]
    exact Complex.ext h1 him
  let I_mix : Op d q Λ := ((dim⁻¹ : ℝ) : ℂ) • (1 : Op d q Λ)
  have hImix_pd : I_mix.PosDef := Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr (inv_pos.mpr hdim_pos))
  have hImix_tr : I_mix.trace = 1 := by
    dsimp only [I_mix]; rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    have hcard : (Fintype.card (Config d q Λ) : ℂ) = (dim : ℂ) := by
      simp [Config, Fintype.card_pi, Fintype.card_fin, pow_mul, dim]
    rw [hcard, ← Complex.ofReal_mul, inv_mul_cancel₀ hdim_pos.ne', Complex.ofReal_one]
  let p_A : Op d q Λ := Ahat * Ahatᴴ
  let ε : ℝ := Real.exp (-(L ^ 4))
  let ρ : Op d q Λ := ((1 - 2 * ε : ℝ) : ℂ) • p_A + (ε : ℂ) • twirlOp Bplus p_A +
    ((ε / dim : ℝ) : ℂ) • (1 : Op d q Λ)
  let T_ρ : Op d q Λ := matLog ρ + D
  let W_ρ : Op d q Λ := T_ρ - twirlOp B T_ρ
  have hε_pos : 0 < ε := Real.exp_pos _
  have hε_le_θ : ε ≤ θ := by
    rw [hθ_eq]; dsimp only [ε]; refine Real.exp_le_exp.mpr ?_
    have hL4 : L ≤ L ^ 4 := by calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 4 := pow_le_pow_right₀ hL_ge1 (by omega)
    linarith only [hL_ge60, hL4, hell_nn]
  have hε_le : ε ≤ 1 / 4 := hε_le_θ.trans (by linarith only [hθ_le])
  obtain ⟨hpA_psd', hpA_tr', hρ_sub_pA'⟩ := rho_sub_nu_trNorm_le hBp_sub hAhat_hs hε_pos
  obtain ⟨hρ_pd', hρ_tr'⟩ := rho_posDef_and_trace hBp_sub hAhat_hs hε_pos hε_le
  have hpA_psd : p_A.PosSemidef := hpA_psd'
  have hpA_tr : p_A.trace = 1 := hpA_tr'
  have hρ_sub_pA : trNorm (ρ - p_A) ≤ 4 * ε := hρ_sub_pA'
  have hρ_pd : ρ.PosDef := hρ_pd'
  have hρ_tr : ρ.trace = 1 := hρ_tr'
  -- Build common mixture `t`!
  let α : ℝ := (1 + 5 * θ)⁻¹
  have hα_pos : 0 < α := inv_pos.mpr (by positivity)
  have hα_ge : 1 / 2 ≤ α := by
    dsimp only [α]; rw [one_div, inv_le_inv₀ (by norm_num) (by positivity)]; linarith only [hθ_le]
  let t : Op d q Λ := (α : ℂ) • (p_X + (θ : ℂ) • (twirlOp B p_X + p_A + twirlOp B p_A + twirlOp Bplus p_A + I_mix))
  have ht_lo : ((θ / (2 * dim) : ℝ) : ℂ) • (1 : Op d q Λ) ≤ t := by
    rw [Matrix.le_iff]
    have h1 : t - ((θ / (2 * dim) : ℝ) : ℂ) • (1 : Op d q Λ) =
        (α : ℂ) • p_X +
        ((α * θ : ℝ) : ℂ) • (twirlOp B p_X + p_A + twirlOp B p_A + twirlOp Bplus p_A) +
        (((α * θ - θ / 2) * dim⁻¹ : ℝ) : ℂ) • (1 : Op d q Λ) := by
      dsimp only [t, I_mix]; push_cast
      ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [h1]
    have hsum_psd : (twirlOp B p_X + p_A + twirlOp B p_A + twirlOp Bplus p_A).PosSemidef :=
      (((twirlOp_posSemidef hB_sub hpX_psd).add hpA_psd).add
        (twirlOp_posSemidef hB_sub hpA_psd)).add (twirlOp_posSemidef hBp_sub hpA_psd)
    exact ((hpX_psd.smul (Complex.zero_le_real.mpr hα_pos.le)).add
      (hsum_psd.smul (Complex.zero_le_real.mpr (by positivity)))).add
      (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (mul_nonneg (by nlinarith only [hα_ge, hθ_pos]) (by positivity))))
  have ht_pd : t.PosDef := by
    have hpd_lo : (((θ / (2 * dim) : ℝ) : ℂ) • (1 : Op d q Λ)).PosDef :=
      Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr (by positivity))
    have hsum : t = ((θ / (2 * dim) : ℝ) : ℂ) • (1 : Op d q Λ) + (t - ((θ / (2 * dim) : ℝ) : ℂ) • (1 : Op d q Λ)) := by abel
    rw [hsum]; exact hpd_lo.add_posSemidef (Matrix.le_iff.mp ht_lo)
  have ht_tr : t.trace = 1 := by
    dsimp only [t]
    simp only [Matrix.trace_smul, Matrix.trace_add, hpX_tr, twirlOp_trace hB_sub,
      twirlOp_trace hBp_sub, hpA_tr, hImix_tr, smul_eq_mul]
    dsimp only [α]; push_cast
    have hne : (1 + 5 * θ : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 1 + 5 * θ).ne'
    field_simp [hne]; ring
  have hpX_le_2t : p_X ≤ (2 : ℂ) • t := by
    rw [Matrix.le_iff]
    have h1 : (2 : ℂ) • t - p_X =
        ((2 * α - 1 : ℝ) : ℂ) • p_X +
        ((2 * α * θ : ℝ) : ℂ) • (twirlOp B p_X + p_A + twirlOp B p_A + twirlOp Bplus p_A + I_mix) := by
      dsimp only [t]; push_cast
      ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [h1]
    have hsum_psd : (twirlOp B p_X + p_A + twirlOp B p_A + twirlOp Bplus p_A + I_mix).PosSemidef :=
      ((((twirlOp_posSemidef hB_sub hpX_psd).add hpA_psd).add
        (twirlOp_posSemidef hB_sub hpA_psd)).add (twirlOp_posSemidef hBp_sub hpA_psd)).add hImix_pd.posSemidef
    exact (hpX_psd.smul (Complex.zero_le_real.mpr (by linarith only [hα_ge]))).add
      (hsum_psd.smul (Complex.zero_le_real.mpr (by positivity)))
  have hTt_le : twirlOp B t ≤ ((2 * θ⁻¹ : ℝ) : ℂ) • t := by
    have hTI : twirlOp B I_mix = I_mix := by
      dsimp only [I_mix]; change twirlOpLin B (((dim⁻¹ : ℝ) : ℂ) • (1 : Op d q Λ)) = _
      rw [map_smul]; change _ • twirlOp B 1 = _; rw [twirlOp_one_l51 hB_sub]
    have hTt_eq : twirlOp B t = (α : ℂ) •
        (((1 + θ : ℝ) : ℂ) • twirlOp B p_X + ((2 * θ : ℝ) : ℂ) • twirlOp B p_A +
          (θ : ℂ) • twirlOp Bplus p_A + (θ : ℂ) • I_mix) := by
      dsimp only [t]
      change twirlOpLin B ((α : ℂ) • (p_X + (θ : ℂ) • (twirlOp B p_X + p_A + twirlOp B p_A + twirlOp Bplus p_A + I_mix))) = _
      simp only [map_smul, map_add]
      change (α : ℂ) • (twirlOp B p_X + (θ : ℂ) • (twirlOp B (twirlOp B p_X) + twirlOp B p_A +
        twirlOp B (twirlOp B p_A) + twirlOp B (twirlOp Bplus p_A) + twirlOp B I_mix)) = _
      rw [twirlOp_idemp_l51 hB_sub hB_sub Finset.Subset.rfl,
        twirlOp_idemp_l51 hB_sub hB_sub Finset.Subset.rfl,
        twirlOp_idemp_l51 hB_sub hBp_sub hB_Bp, hTI]
      push_cast; ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [Matrix.le_iff, hTt_eq]
    have h1 : ((2 * θ⁻¹ : ℝ) : ℂ) • t - (α : ℂ) •
        (((1 + θ : ℝ) : ℂ) • twirlOp B p_X + ((2 * θ : ℝ) : ℂ) • twirlOp B p_A +
          (θ : ℂ) • twirlOp Bplus p_A + (θ : ℂ) • I_mix) =
        ((2 * θ⁻¹ * α : ℝ) : ℂ) • p_X + ((α * (1 - θ) : ℝ) : ℂ) • twirlOp B p_X +
        ((2 * α : ℝ) : ℂ) • p_A + ((2 * α * (1 - θ) : ℝ) : ℂ) • twirlOp B p_A +
        ((α * (2 - θ) : ℝ) : ℂ) • twirlOp Bplus p_A + ((α * (2 - θ) : ℝ) : ℂ) • I_mix := by
      dsimp only [t]; push_cast
      ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have hθne : (θ : ℂ) ≠ 0 := by exact_mod_cast hθ_pos.ne'
      field_simp [hθne]; ring
    rw [h1]
    exact (((((hpX_psd.smul (Complex.zero_le_real.mpr (by positivity))).add
      ((twirlOp_posSemidef hB_sub hpX_psd).smul (Complex.zero_le_real.mpr (mul_nonneg hα_pos.le (by linarith only [hθ_le]))))).add
      (hpA_psd.smul (Complex.zero_le_real.mpr (by positivity)))).add
      ((twirlOp_posSemidef hB_sub hpA_psd).smul (Complex.zero_le_real.mpr (mul_nonneg (by positivity) (by linarith only [hθ_le]))))).add
      ((twirlOp_posSemidef hBp_sub hpA_psd).smul (Complex.zero_le_real.mpr (mul_nonneg hα_pos.le (by linarith only [hθ_le]))))).add
      (hImix_pd.posSemidef.smul (Complex.zero_le_real.mpr (mul_nonneg hα_pos.le (by linarith only [hθ_le]))))
  have hρ_le_t : ρ ≤ ((2 * θ⁻¹ : ℝ) : ℂ) • t := by
    rw [Matrix.le_iff]
    have h1 : ((2 * θ⁻¹ : ℝ) : ℂ) • t - ρ =
        ((2 * θ⁻¹ * α : ℝ) : ℂ) • p_X + ((2 * α : ℝ) : ℂ) • twirlOp B p_X +
        ((2 * α - (1 - 2 * ε) : ℝ) : ℂ) • p_A + ((2 * α : ℝ) : ℂ) • twirlOp B p_A +
        ((2 * α - ε : ℝ) : ℂ) • twirlOp Bplus p_A + ((2 * α - ε : ℝ) : ℂ) • I_mix := by
      dsimp only [t, ρ, I_mix]; push_cast
      ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have hθne : (θ : ℂ) ≠ 0 := by exact_mod_cast hθ_pos.ne'
      field_simp [hθne]; ring
    rw [h1]
    exact (((((hpX_psd.smul (Complex.zero_le_real.mpr (by positivity))).add
      ((twirlOp_posSemidef hB_sub hpX_psd).smul (Complex.zero_le_real.mpr (by positivity)))).add
      (hpA_psd.smul (Complex.zero_le_real.mpr (by linarith only [hα_ge, hε_pos])))).add
      ((twirlOp_posSemidef hB_sub hpA_psd).smul (Complex.zero_le_real.mpr (by positivity)))).add
      ((twirlOp_posSemidef hBp_sub hpA_psd).smul (Complex.zero_le_real.mpr (by linarith only [hα_ge, hε_le])))).add
      (hImix_pd.posSemidef.smul (Complex.zero_le_real.mpr (by linarith only [hα_ge, hε_le])))
  have hAA_le_2ρ : A * Aᴴ ≤ (2 : ℂ) • ρ := by
    have hAA_eq : A * Aᴴ = ((hsNorm A ^ 2 : ℝ) : ℂ) • p_A := by
      dsimp only [p_A, Ahat]
      have hstar : star (((hsNorm A)⁻¹ : ℝ) : ℂ) = (((hsNorm A)⁻¹ : ℝ) : ℂ) := by simp
      rw [Matrix.conjTranspose_smul, hstar, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
      have hc : ((hsNorm A ^ 2 : ℝ) : ℂ) * (((hsNorm A)⁻¹ : ℝ) : ℂ) * (((hsNorm A)⁻¹ : ℝ) : ℂ) = 1 := by
        push_cast; field_simp [hA_pos.ne']
      rw [hc, one_smul]
    rw [hAA_eq, Matrix.le_iff]
    have h1 : (2 : ℂ) • ρ - ((hsNorm A ^ 2 : ℝ) : ℂ) • p_A =
        ((2 * (1 - 2 * ε) - hsNorm A ^ 2 : ℝ) : ℂ) • p_A +
        ((2 * ε : ℝ) : ℂ) • twirlOp Bplus p_A + ((2 * ε : ℝ) : ℂ) • I_mix := by
      dsimp only [ρ, I_mix]; push_cast
      ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [h1]
    have hAsq : hsNorm A ^ 2 ≤ 1 := by nlinarith only [hA_le1, hA_pos]
    exact ((hpA_psd.smul (Complex.zero_le_real.mpr (by linarith only [hε_le, hAsq]))).add
      ((twirlOp_posSemidef hBp_sub hpA_psd).smul (Complex.zero_le_real.mpr (by positivity)))).add
      (hImix_pd.posSemidef.smul (Complex.zero_le_real.mpr (by positivity)))
  have htr_pX_t : trNorm (p_X - t) ≤ 10 * θ := by
    have hdiff : p_X - t = ((5 * α * θ : ℝ) : ℂ) • p_X +
        ((-(α * θ) : ℝ) : ℂ) • (twirlOp B p_X + p_A + twirlOp B p_A + twirlOp Bplus p_A + I_mix) := by
      dsimp only [t]; push_cast
      ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have h1 : 1 - α = 5 * α * θ := by dsimp only [α]; field_simp [(by positivity : (0 : ℝ) < 1 + 5 * θ).ne']; ring
      have h1c : (1 : ℂ) - (α : ℂ) = 5 * (α : ℂ) * (θ : ℂ) := by exact_mod_cast h1
      linear_combination p_X a b * h1c
    rw [hdiff]
    have hsum_tr : trNorm (twirlOp B p_X + p_A + twirlOp B p_A + twirlOp Bplus p_A + I_mix) ≤ 5 := by
      have h1 := trNorm_add_le (twirlOp B p_X + p_A + twirlOp B p_A + twirlOp Bplus p_A) I_mix
      have h2 := trNorm_add_le (twirlOp B p_X + p_A + twirlOp B p_A) (twirlOp Bplus p_A)
      have h3 := trNorm_add_le (twirlOp B p_X + p_A) (twirlOp B p_A)
      have h4 := trNorm_add_le (twirlOp B p_X) p_A
      have ht1 : trNorm (twirlOp B p_X) = 1 := by
        rw [trNorm_posSemidef_l51 (twirlOp_posSemidef hB_sub hpX_psd), twirlOp_trace hB_sub, hpX_tr, Complex.one_re]
      have ht2 : trNorm p_A = 1 := by rw [trNorm_posSemidef_l51 hpA_psd, hpA_tr, Complex.one_re]
      have ht3 : trNorm (twirlOp B p_A) = 1 := by
        rw [trNorm_posSemidef_l51 (twirlOp_posSemidef hB_sub hpA_psd), twirlOp_trace hB_sub, hpA_tr, Complex.one_re]
      have ht4 : trNorm (twirlOp Bplus p_A) = 1 := by
        rw [trNorm_posSemidef_l51 (twirlOp_posSemidef hBp_sub hpA_psd), twirlOp_trace hBp_sub, hpA_tr, Complex.one_re]
      have ht5 : trNorm I_mix = 1 := by rw [trNorm_posSemidef_l51 hImix_pd.posSemidef, hImix_tr, Complex.one_re]
      linarith only [h1, h2, h3, h4, ht1, ht2, ht3, ht4, ht5]
    have hnn1 : 0 ≤ 5 * α * θ := mul_nonneg (mul_nonneg (by norm_num) hα_pos.le) hθ_pos.le
    have hnn2 : 0 ≤ α * θ := mul_nonneg hα_pos.le hθ_pos.le
    have h1 : trNorm (((5 * α * θ : ℝ) : ℂ) • p_X +
        ((-(α * θ) : ℝ) : ℂ) • (twirlOp B p_X + p_A + twirlOp B p_A + twirlOp Bplus p_A + I_mix)) ≤
        5 * α * θ + α * θ * 5 :=
      (trNorm_add_le (((5 * α * θ : ℝ) : ℂ) • p_X)
          (((-(α * θ) : ℝ) : ℂ) • (twirlOp B p_X + p_A + twirlOp B p_A + twirlOp Bplus p_A + I_mix))).trans (add_le_add
        (by rw [trNorm_smul, Complex.norm_real, Real.norm_of_nonneg hnn1,
          trNorm_posSemidef_l51 hpX_psd, hpX_tr, Complex.one_re, mul_one])
        (by
          rw [trNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hnn2]
          exact mul_le_mul_of_nonneg_left hsum_tr hnn2))
    have hα_le1 : α ≤ 1 := by dsimp only [α]; exact inv_le_one_of_one_le₀ (by linarith only [hθ_pos])
    have hαθ : α * θ ≤ θ := mul_le_of_le_one_left hθ_pos.le hα_le1
    have hsum_eq : 5 * α * θ + α * θ * 5 = 10 * (α * θ) := by ring
    linarith only [h1, hsum_eq, hαθ]
  -- 5-piece decomposition!
  have hsplit5 : (matLog (X * X) + D) * X =
      (matLog p_X - matLog t) * X + (matLog t + D) * B' +
      (matLog t - matLog ρ) * A + W_ρ * A + twirlOp B T_ρ * A := by
    have hXA : X = A + B' := by dsimp only [B']; abel
    rw [hpX_eq]; dsimp only [W_ρ, T_ρ]
    calc (matLog (X * X) + D) * X
        = (matLog (X * X) - matLog t) * X + (matLog t + D) * (A + B') := by
            rw [← hXA]; simp only [Matrix.add_mul, Matrix.sub_mul]; abel
      _ = (matLog (X * X) - matLog t) * X + (matLog t + D) * B' +
          (matLog t - matLog ρ) * A + (matLog ρ + D - twirlOp B (matLog ρ + D)) * A +
          twirlOp B (matLog ρ + D) * A := by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul]; abel
  -- Piece 1: `(matLog p_X - matLog t) * X`
  have hP1 : hsNorm (Q_i ((matLog p_X - matLog t) * X)) ≤
      2 * Real.sqrt (10 * (120 + 6) ^ 2 + 120 ^ 2 * 3) * C_damp * (Λ.card : ℝ) ^ (-10 : ℤ) := by
    let L_rep : ℝ := 120 * (1 + ell)
    have hlog_rep := matrix_log_replacement_l51 hpX_psd ht_pd hpX_tr ht_tr rfl
      (L := L_rep) (M := 2) (by dsimp only [L_rep]; linarith only [hell_nn]) (by norm_num) hpX_le_2t
    have hps := powers_stormer_trNorm_l51 hpX_psd ht_pd.posSemidef
    have hL1 : 2 + L_rep ≤ (120 + 6) * (1 + ell) := by dsimp only [L_rep]; linarith only [h1ell_ge1]
    have hL2 : (2 + L_rep) ^ 2 ≤ (120 + 6) ^ 2 * (1 + ell) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hL1 2; rwa [mul_pow] at this
    have hexpL : Real.exp (-L_rep) ≤ Real.exp (-60 * ell) :=
      Real.exp_le_exp.mpr (by dsimp only [L_rep]; linarith only [hell_nn])
    have h1 : (2 + L_rep) ^ 2 * (hsNorm (cfc Real.sqrt p_X - cfc Real.sqrt t)) ^ 2 ≤
        (120 + 6) ^ 2 * (1 + ell) ^ 2 * (10 * Real.exp (-60 * ell)) := by
      rw [← hθ_eq]; exact mul_le_mul hL2 (hps.trans htr_pX_t) (sq_nonneg _) (by positivity)
    have h2 : L_rep ^ 2 * Real.exp (-L_rep) * (2 + 1) ≤
        120 ^ 2 * 3 * ((1 + ell) ^ 2 * Real.exp (-60 * ell)) := by
      dsimp only [L_rep]; rw [mul_pow]
      have := mul_le_mul_of_nonneg_left hexpL (by positivity : 0 ≤ (120 : ℝ) ^ 2 * (1 + ell) ^ 2 * (2 + 1))
      linarith only [this]
    have hsq : (hsNorm ((matLog p_X - matLog t) * X)) ^ 2 ≤
        (Real.sqrt (10 * (120 + 6) ^ 2 + 120 ^ 2 * 3) * C_damp * (Λ.card : ℝ) ^ (-10 : ℤ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have hsum : (hsNorm ((matLog p_X - matLog t) * X)) ^ 2 ≤
          (10 * (120 + 6) ^ 2 + 120 ^ 2 * 3) * ((1 + ell) ^ 2 * Real.exp (-60 * ell)) := by
        linarith only [hlog_rep, h1, h2]
      exact hsum.trans ((mul_le_mul_of_nonneg_left hdamp2_sq (by positivity)).trans_eq (by ring))
    have hnorm : hsNorm ((matLog p_X - matLog t) * X) ≤
        Real.sqrt (10 * (120 + 6) ^ 2 + 120 ^ 2 * 3) * C_damp * (Λ.card : ℝ) ^ (-10 : ℤ) := by
      nlinarith only [hsq, hsNorm_nonneg_21 ((matLog p_X - matLog t) * X),
        show 0 ≤ Real.sqrt (10 * (120 + 6) ^ 2 + 120 ^ 2 * 3) * C_damp * (Λ.card : ℝ) ^ (-10 : ℤ) by positivity]
    calc hsNorm (Q_i ((matLog p_X - matLog t) * X)) ≤ 2 * hsNorm ((matLog p_X - matLog t) * X) := hQ_contr _
      _ ≤ _ := by linarith only [hnorm]
  -- Piece 2: `(matLog t + D) * B'`
  have hP2 : hsNorm (Q_i ((matLog t + D) * B')) ≤
      2 * C_Bterm * (1 + ell) ^ (d * p_θ + 1) * δ +
      2 * C_u * (65 + (q : ℝ) + Jp) * C_damp * (Λ.card : ℝ) ^ (-10 : ℤ) :=
    hbound_ext_B' t ht_pd ht_tr ht_lo hTt_le
  -- Piece 3: `(matLog t - matLog ρ) * A` (linear in `δ` via `piece3_log_rho_l51`!)
  have hP3 : hsNorm (Q_i ((matLog t - matLog ρ) * A)) ≤
      16 * (180 + 6) * (1 + ell) * δ +
      2 * Real.sqrt (2 * ((180 + 6) ^ 2 * 60 + 180 ^ 2 * 3)) * C_damp * (Λ.card : ℝ) ^ (-10 : ℤ) := by
    have hnorm_A := piece3_log_rho_l51 QI hρ_pd hρ_tr ht_pd ht_tr hCdamp_pos hell_nn h1ell_ge1
      hθ_eq hθ_le (hsNorm_nonneg_21 B') (by positivity) hAhat_sub_X
      (hρ_sub_pA.trans (by linarith only [hε_le_θ])) htr_pX_t hρ_le_t hAA_le_2ρ hdamp2_sq
    calc hsNorm (Q_i ((matLog t - matLog ρ) * A)) ≤ 2 * hsNorm ((matLog t - matLog ρ) * A) := hQ_contr _
      _ ≤ _ := by linarith only [hnorm_A]
  -- Pieces 4 & 5 via `opNorm_T_rho_le_l51`, `piece4_W_rho_l51`, `piece5_twirl_rho_l51`!
  have hL_nn : 0 ≤ L := by linarith only [hL_ge1]
  have hTρ_op := opNorm_T_rho_le_l51 hBp_sub hpA_psd hρ_pd hρ_tr rfl hε_le rfl hD_op
  have hP4 := piece4_W_rho_l51 hB_sub hD_herm hρ_pd hJp_nn hCL_pos hCdamp_pos hCd_ge1
    hell_nn h1ell_ge1 hL_nn hL_ge_ell hL_le hm_ge hTρ_op hQ_contr hn_exp_le hexp_le_n hpe_m
    hAA_le_2ρ hWρ_tr
  have hP5 := piece5_twirl_rho_l51 hB_sub hQB_supp hQA hA_le1 hCu hJp_nn hCL_pos hCd_ge1
    hell_nn hL_nn hL_le hTρ_op hQi_QB_err hn_exp_le hdamp_4kL
  -- Sum all 5 pieces!
  rw [hsplit5, map_add, map_add, map_add, map_add]
  have htot := (hsNorm_add_le_l51
      (Q_i ((matLog p_X - matLog t) * X) + Q_i ((matLog t + D) * B') +
        Q_i ((matLog t - matLog ρ) * A) + Q_i (W_ρ * A))
      (Q_i (twirlOp B T_ρ * A))).trans (add_le_add
    ((hsNorm_add_le_l51
        (Q_i ((matLog p_X - matLog t) * X) + Q_i ((matLog t + D) * B') + Q_i ((matLog t - matLog ρ) * A))
        (Q_i (W_ρ * A))).trans (add_le_add
      ((hsNorm_add_le_l51
          (Q_i ((matLog p_X - matLog t) * X) + Q_i ((matLog t + D) * B'))
          (Q_i ((matLog t - matLog ρ) * A))).trans (add_le_add
        ((hsNorm_add_le_l51
            (Q_i ((matLog p_X - matLog t) * X))
            (Q_i ((matLog t + D) * B'))).trans (add_le_add hP1 hP2)) hP3)) hP4)) hP5)
  linarith only [htot]

/-- Pure-scalar polynomial-vs-exponential damping bounds used in Lemma 5.1. -/
private lemma damping_bounds_l51 {n_card : ℝ} {m_damp : ℕ}
    (hn_ge1 : (1 : ℝ) ≤ n_card) (hm_ge4 : 4 ≤ m_damp) :
    let ell : ℝ := Real.log (2 * n_card)
    let C_damp : ℝ := (2 : ℝ) ^ m_damp * (1 + ((m_damp : ℝ) / 40) ^ m_damp)
    (∀ m : ℕ, 10 ≤ m → Real.exp (-(m : ℝ) * ell) ≤ n_card ^ (-10 : ℤ)) ∧
    n_card * Real.exp (-100 * ell) ≤ n_card ^ (-10 : ℤ) ∧
    (1 + ell) ^ m_damp * Real.exp (-40 * ell) ≤ C_damp ∧
    (∀ m : ℕ, m ≤ m_damp → (1 + ell) ^ m * Real.exp (-60 * ell) ≤ C_damp * n_card ^ (-10 : ℤ)) ∧
    (1 + ell) ^ 2 * Real.exp (-60 * ell) ≤ (C_damp * n_card ^ (-10 : ℤ)) ^ 2 ∧
    Real.exp (-60 * ell) ≤ 1 / 16 := by
  intro ell C_damp
  have hn_pos : 0 < n_card := by linarith only [hn_ge1]
  have h2n_ge2 : (2 : ℝ) ≤ 2 * n_card := by linarith only [hn_ge1]
  have hlog2_ell : Real.log 2 ≤ ell := Real.log_le_log (by norm_num) h2n_ge2
  have hell_nn : 0 ≤ ell := (Real.log_nonneg (by norm_num)).trans hlog2_ell
  have h1ell_ge1 : 1 ≤ 1 + ell := by linarith only [hell_nn]
  have hCd_ge2 : 2 ≤ C_damp := by
    dsimp only [C_damp]
    have h1 : (16 : ℝ) ≤ (2 : ℝ) ^ m_damp := by
      calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (2 : ℝ) ^ m_damp := pow_le_pow_right₀ (by norm_num) hm_ge4
    have h2 : (1 : ℝ) ≤ 1 + ((m_damp : ℝ) / 40) ^ m_damp := by
      have : (0 : ℝ) ≤ ((m_damp : ℝ) / 40) ^ m_damp := by positivity
      linarith only [this]
    nlinarith only [h1, h2]
  have hCd_ge1 : 1 ≤ C_damp := by linarith only [hCd_ge2]
  have hCdamp_pos : 0 < C_damp := by linarith only [hCd_ge2]
  have hexp_ell : Real.exp (-ell) = (2 * n_card)⁻¹ := by
    dsimp only [ell]; rw [Real.exp_neg, Real.exp_log (by positivity)]
  have hexp_le_n : ∀ m : ℕ, 10 ≤ m → Real.exp (-(m : ℝ) * ell) ≤ n_card ^ (-10 : ℤ) := fun m hm => by
    have h1 : Real.exp (-(m : ℝ) * ell) ≤ Real.exp (-10 * ell) :=
      Real.exp_le_exp.mpr (by nlinarith only [hell_nn, show (10 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm])
    have h2 : Real.exp (-10 * ell) = (Real.exp (-ell)) ^ (10 : ℕ) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h3 : (2 * n_card)⁻¹ ≤ n_card⁻¹ := inv_anti₀ hn_pos (by linarith only [hn_pos])
    have h4 : (n_card⁻¹) ^ (10 : ℕ) = n_card ^ (-10 : ℤ) := by
      rw [inv_pow, ← zpow_natCast, ← zpow_neg]; rfl
    calc Real.exp (-(m : ℝ) * ell) ≤ Real.exp (-10 * ell) := h1
      _ = ((2 * n_card)⁻¹) ^ (10 : ℕ) := by rw [h2, hexp_ell]
      _ ≤ (n_card⁻¹) ^ (10 : ℕ) := pow_le_pow_left₀ (by positivity) h3 10
      _ = n_card ^ (-10 : ℤ) := h4
  have hn_exp_le : n_card * Real.exp (-100 * ell) ≤ n_card ^ (-10 : ℤ) := by
    have hsplit : Real.exp (-100 * ell) = Real.exp (-ell) * Real.exp (-99 * ell) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, hexp_ell]
    have h1 : n_card * (2 * n_card)⁻¹ = 1 / 2 := by field_simp [hn_pos.ne']
    calc n_card * ((2 * n_card)⁻¹ * Real.exp (-99 * ell))
        = (n_card * (2 * n_card)⁻¹) * Real.exp (-99 * ell) := by ring
      _ = (1 / 2) * Real.exp (-99 * ell) := by rw [h1]
      _ ≤ 1 * Real.exp (-99 * ell) := mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le
      _ = Real.exp (-((99 : ℕ) : ℝ) * ell) := by norm_num
      _ ≤ n_card ^ (-10 : ℤ) := hexp_le_n 99 (by omega)
  have hpe_m : (1 + ell) ^ m_damp * Real.exp (-40 * ell) ≤ C_damp :=
    poly_exp_bound_l51 m_damp (by norm_num : (0 : ℝ) < 40) hell_nn
  have hdamp_le : ∀ m : ℕ, m ≤ m_damp →
      (1 + ell) ^ m * Real.exp (-60 * ell) ≤ C_damp * n_card ^ (-10 : ℤ) := fun m hm => by
    have hpow : (1 + ell) ^ m ≤ (1 + ell) ^ m_damp := pow_le_pow_right₀ h1ell_ge1 hm
    have hsplit : Real.exp (-60 * ell) = Real.exp (-40 * ell) * Real.exp (-20 * ell) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    calc (1 + ell) ^ m * (Real.exp (-40 * ell) * Real.exp (-20 * ell))
        ≤ (1 + ell) ^ m_damp * (Real.exp (-40 * ell) * Real.exp (-20 * ell)) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = ((1 + ell) ^ m_damp * Real.exp (-40 * ell)) * Real.exp (-20 * ell) := by ring
      _ ≤ C_damp * Real.exp (-((20 : ℕ) : ℝ) * ell) :=
          mul_le_mul_of_nonneg_right hpe_m (Real.exp_pos _).le
      _ ≤ C_damp * n_card ^ (-10 : ℤ) := mul_le_mul_of_nonneg_left (hexp_le_n 20 (by omega)) hCdamp_pos.le
  have hdamp2_sq : (1 + ell) ^ 2 * Real.exp (-60 * ell) ≤ (C_damp * n_card ^ (-10 : ℤ)) ^ 2 := by
    have hpow : (1 + ell) ^ 2 ≤ (1 + ell) ^ m_damp := pow_le_pow_right₀ h1ell_ge1 (by omega)
    have hsplit : Real.exp (-60 * ell) = Real.exp (-40 * ell) * Real.exp (-20 * ell) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp20 : Real.exp (-20 * ell) = (Real.exp (-10 * ell)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hCd_sq : C_damp ≤ C_damp ^ 2 := by nlinarith only [hCd_ge1]
    have hn10 := hexp_le_n 10 le_rfl
    rw [hsplit, hexp20, mul_pow]
    calc (1 + ell) ^ 2 * (Real.exp (-40 * ell) * Real.exp (-10 * ell) ^ 2)
        ≤ (1 + ell) ^ m_damp * (Real.exp (-40 * ell) * Real.exp (-10 * ell) ^ 2) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = ((1 + ell) ^ m_damp * Real.exp (-40 * ell)) * Real.exp (-10 * ell) ^ 2 := by ring
      _ ≤ C_damp * Real.exp (-10 * ell) ^ 2 := mul_le_mul_of_nonneg_right hpe_m (sq_nonneg _)
      _ ≤ C_damp ^ 2 * (n_card ^ (-10 : ℤ)) ^ 2 :=
          mul_le_mul hCd_sq (pow_le_pow_left₀ (Real.exp_pos _).le (by simpa using hn10) 2) (sq_nonneg _) (sq_nonneg _)
  have hθ_le : Real.exp (-60 * ell) ≤ 1 / 16 := by
    have h2 : -60 * ell ≤ -4 * Real.log 2 := by nlinarith only [hlog2_ell, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    calc Real.exp (-60 * ell) ≤ Real.exp (-4 * Real.log 2) := Real.exp_le_exp.mpr h2
      _ = (Real.exp (Real.log 2)) ^ (-4 : ℤ) := by
          rw [zpow_neg, show (4 : ℤ) = (4 : ℕ) by rfl, zpow_natCast, ← Real.exp_nat_mul, ← Real.exp_neg]
          congr 1; push_cast; ring
      _ = (2 : ℝ) ^ (-4 : ℤ) := by rw [Real.exp_log (by norm_num)]
      _ = 1 / 16 := by norm_num
  exact ⟨hexp_le_n, hn_exp_le, hpe_m, hdamp_le, hdamp2_sq, hθ_le⟩

/-- Construct the ball-supported approximation `Q_B` to `transportedQ U Uinv i` on `ball Λ i b`. -/
private lemma build_QB_l51 {d q : ℕ} {Λ : Finset (Site d)} {D : Op d q Λ}
    {C_u c_u θ_u ell : ℝ} (hCu : 0 < C_u)
    {U Uinv : SuperOp d q Λ} (hFT : IsFirstTransport D C_u c_u θ_u U Uinv)
    {i : Site d} (hi : i ∈ Λ) {b : ℕ} (hB_sub : ball Λ i b ⊆ Λ)
    (hb_exp : Real.exp (-c_u * (b : ℝ) ^ θ_u) ≤ Real.exp (-100 * ell)) :
    (∀ Y : Op d q Λ, hsNorm (transportedQ U Uinv i Y) ≤ 2 * hsNorm Y) ∧
    ∃ Q_B : SuperOp d q Λ,
      SuperOpSupportedIn (ball Λ i b) hB_sub Q_B ∧
      superOpHSNorm (transportedQ U Uinv i - Q_B) ≤ C_u * Real.exp (-100 * ell) := by
  rcases hFT with ⟨hU_du, hUinv_du, _, _, _, _, _, hFT_loc⟩
  have hU_hs : ∀ M : Op d q Λ, hsNorm (U M) = hsNorm M := fun M => by
    unfold hsNorm; rw [show ((U M)ᴴ * U M).trace = hsInner (U M) (U M) from rfl, hU_du M M]; rfl
  have hUinv_hs : ∀ M : Op d q Λ, hsNorm (Uinv M) = hsNorm M := fun M => by
    unfold hsNorm; rw [show ((Uinv M)ᴴ * Uinv M).trace = hsInner (Uinv M) (Uinv M) from rfl, hUinv_du M M]; rfl
  have hQ_contr : ∀ Y : Op d q Λ, hsNorm (transportedQ U Uinv i Y) ≤ 2 * hsNorm Y := fun Y => by
    simp only [transportedQ, LinearMap.sub_apply, LinearMap.id_apply, transportedP, LinearMap.comp_apply]
    have h1 := hsNorm_sub_le_l51 Y (U (bellProj i (Uinv Y)))
    rw [hU_hs] at h1
    have h2 : hsNorm (bellProj i (Uinv Y)) ≤ hsNorm Y :=
      (twirlOp_hsNorm_le_l51 (Finset.singleton_subset_iff.mpr hi) _).trans_eq (hUinv_hs Y)
    linarith only [h1, h2]
  have hnbhd_eq_B : nbhd Λ ({i} : Finset (Site d)) b = ball Λ i b := by ext z; simp [nbhd, ball]
  obtain ⟨⟨Ψ₁, hΨ₁_supp, hΨ₁_err⟩, _⟩ :=
    hFT_loc ({i} : Finset (Site d)) (Finset.singleton_subset_iff.mpr hi) (bellProj i) (bellProj_supported_l51 hi) b
  refine ⟨hQ_contr, LinearMap.id - Ψ₁, ?_, ?_⟩
  · obtain ⟨Φ₁, hΦ₁⟩ := superOpSupportedIn_congr_l51 hnbhd_eq_B (Finset.filter_subset _ _) hB_sub hΨ₁_supp
    refine ⟨LinearMap.id - Φ₁, fun M₁ M₂ => ?_⟩
    simp only [LinearMap.sub_apply, LinearMap.id_apply, hΦ₁ M₁ M₂]
    rw [← embedOp_sub_21, Matrix.sub_mul]
  · have hdiff_eq : transportedQ U Uinv i - (LinearMap.id - Ψ₁) = -(U.comp ((bellProj i).comp Uinv) - Ψ₁) := by
      ext Y; simp [transportedQ, transportedP]
    have hneg_sup : ∀ Φ : SuperOp d q Λ, superOpHSNorm (-Φ) = superOpHSNorm Φ := fun Φ => by
      unfold superOpHSNorm; congr 1; ext r; simp [hsNorm_neg_l51]
    rw [hdiff_eq, hneg_sup]
    have hbp_sup : superOpHSNorm (bellProj (d := d) (q := q) (Λ := Λ) i) ≤ 1 := by
      unfold superOpHSNorm
      refine csSup_le ⟨hsNorm (bellProj i (bellState (d := d) (q := q) Λ)),
        bellState (d := d) (q := q) Λ, hsNorm_bellState_l51 Λ, rfl⟩ ?_
      intro r hr; rcases hr with ⟨Y, hY, rfl⟩
      exact (twirlOp_hsNorm_le_l51 (Finset.singleton_subset_iff.mpr hi) Y).trans_eq hY
    have h1 := hΨ₁_err
    simp only [Finset.card_singleton, Nat.cast_one, mul_one] at h1
    calc superOpHSNorm (U.comp ((bellProj i).comp Uinv) - Ψ₁)
        ≤ C_u * superOpHSNorm (bellProj i) * Real.exp (-c_u * (b : ℝ) ^ θ_u) := h1
      _ ≤ C_u * 1 * Real.exp (-c_u * (b : ℝ) ^ θ_u) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbp_sup hCu.le) (Real.exp_pos _).le
      _ = C_u * Real.exp (-c_u * (b : ℝ) ^ θ_u) := by ring
      _ ≤ C_u * Real.exp (-100 * ell) := mul_le_mul_of_nonneg_left hb_exp hCu.le

/-- **Lemma 5.1** (Local entropy gradient near a local vacuum):
exact locked signature from `Paper/Statements.lean`. -/
theorem proof_lem_5_1_local_entropy_gradient {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (QI : MatrixInequalityFacts d q) (_hScreen : HasExpScreening Fam) :
    ∀ (C_u c_u θ_u : ℝ), 0 < C_u → 0 < c_u → 0 < θ_u → θ_u ≤ 1 →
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
                    C * ((Λ.card : ℝ) ^ (-10 : ℤ)) := by
  intro C_u c_u θ_u hCu hcu hθu_pos _hθu_le
  obtain ⟨c_21, c₀_21, L₀_21, hc21_pos, hc021_pos, hL021_ge1, hL21⟩ :=
    local_logarithm_test_core (d := d) (q := q) (r₀ := r₀) (J := J) QI
  obtain ⟨C_vac, c_vac, hCvac_pos, hcvac_pos, hVac⟩ :=
    ckgDirichletOn_local_vacuum_le (d := d) (q := q) (r₀ := r₀) (J := J) (θ_u := θ_u) hCu hcu
  let p_θ : ℕ := max 1 (Nat.ceil (1 / θ_u))
  have hpθ_pos : 1 ≤ p_θ := le_max_left _ _
  have hpθ_ge : 1 / θ_u ≤ (p_θ : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hpθ_mul : 1 ≤ (p_θ : ℝ) * θ_u := by
    have h := mul_le_mul_of_nonneg_right hpθ_ge hθu_pos.le
    rwa [one_div_mul_cancel hθu_pos.ne'] at h
  let Jp : ℝ := max J 0
  let K_b : ℝ := max 1 (100 / c_u)
  have hKb_ge1 : 1 ≤ K_b := le_max_left _ _
  let C_b : ℝ := K_b ^ p_θ + 1
  have hCb_pos : 0 < C_b := by positivity
  let C_2b : ℝ := 2 * C_b + 1
  let C_Bcard : ℝ := C_2b ^ d
  let k_L : ℕ := d * p_θ + 1
  let C_L : ℝ := max 2 (max 60 (max L₀_21 (max (C_Bcard / c₀_21) (200 / c_21)))) + 1
  have hCL_pos : 0 < C_L := by positivity
  let k_up : ℕ := 2 * d * p_θ
  let C_upoly : ℝ := (3 : ℝ) ^ (2 * d) * ((2 : ℝ) ^ k_up * (1 + ((k_up : ℝ) / c_u) ^ k_up))
  have hCupoly_pos : 0 < C_upoly := by positivity
  let C_M : ℝ := 2 * C_vac * C_Bcard * (1 + C_upoly) + 1
  let k_S : ℕ := 6 * k_L
  let C_S : ℝ := C_L ^ 6 + C_M + 1
  let K_R : ℝ := max 1 (max (1 / c_vac) (1 / c_u))
  have hKR_ge1 : 1 ≤ K_R := le_max_left _ _
  let k_r : ℕ := p_θ * k_S
  let C_r : ℝ := C_b + 2 * ((K_R * C_S) ^ p_θ + 1)
  have hCr_pos : 0 < C_r := by positivity
  let m_damp : ℕ := max 4 (4 * k_L)
  let C_damp : ℝ := (2 : ℝ) ^ m_damp * (1 + ((m_damp : ℝ) / 40) ^ m_damp)
  have hCdamp_pos : 0 < C_damp := by positivity
  have hCd_ge2 : 2 ≤ C_damp := by
    dsimp only [C_damp]
    have h1 : (16 : ℝ) ≤ (2 : ℝ) ^ m_damp := by
      calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (2 : ℝ) ^ m_damp := pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
    have h2 : (1 : ℝ) ≤ 1 + ((m_damp : ℝ) / 40) ^ m_damp := by
      have : (0 : ℝ) ≤ ((m_damp : ℝ) / 40) ^ m_damp := by positivity
      linarith only [this]
    nlinarith only [h1, h2]
  have hCd_ge1 : 1 ≤ C_damp := by linarith only [hCd_ge2]
  let k_nat : ℕ := max k_r (d * p_θ + 2)
  let C_Bterm : ℝ := (q : ℝ) * C_Bcard * Real.log 4 + Real.log 2 + 61 + C_Bcard * Jp
  let C_grad_lin : ℝ := 2 * C_Bterm + 16 * (180 + 6)
  let C_err : ℝ :=
    2 * C_u * (65 + (q : ℝ) + Jp) * C_damp +
    2 * C_u * (C_L ^ 4 + (q : ℝ) + Jp + 1) * C_damp +
    2 * Real.sqrt (10 * (120 + 6) ^ 2 + 120 ^ 2 * 3) * C_damp +
    2 * Real.sqrt (2 * ((180 + 6) ^ 2 * 60 + 180 ^ 2 * 3)) * C_damp +
    4 * Real.sqrt (C_L ^ 4 + (q : ℝ) + Jp + 1) * C_damp +
    10
  let C_fin : ℝ := max C_r (max (4 * C_grad_lin + 4 * C_Bterm + 20) (4 * C_err + 20))
  refine ⟨C_fin, (k_nat : ℝ), by positivity, Nat.cast_nonneg _, ?_⟩
  intro I Λ hFam y _hy s hs D σ ell U Uinv hFT
  have hΛ_ne : Λ.Nonempty := Fam.nonempty_of_mem I Λ hFam
  have hn_ge1 : (1 : ℝ) ≤ (Λ.card : ℝ) := by exact_mod_cast hΛ_ne.card_pos
  have h2n_ge2 : (2 : ℝ) ≤ 2 * (Λ.card : ℝ) := by linarith only [hn_ge1]
  have hlog2_ell : Real.log 2 ≤ ell := Real.log_le_log (by norm_num) h2n_ge2
  have hell_pos : 0 < ell := Real.log_pos (by linarith only [h2n_ge2])
  have hell_nn : 0 ≤ ell := hell_pos.le
  have h1ell_ge1 : 1 ≤ 1 + ell := by linarith only [hell_nn]
  have hJp : Jp = J := max_eq_left I.hJ
  let I_s : Interaction d q r₀ J := scaledInteraction I y hs.1 hs.2
  have hD_eq : D = inducedHam I_s Λ := (inducedHam_scaledInteraction I Λ y hs.1 hs.2).symm
  have hD_herm : D.IsHermitian := by rw [hD_eq]; exact inducedHam_isHermitian_21 I_s Λ
  let b : ℕ := Nat.ceil ((K_b * (1 + ell)) ^ p_θ)
  have hb_le : (b : ℝ) ≤ C_b * (1 + ell) ^ p_θ := by
    have h1 : (b : ℝ) < (K_b * (1 + ell)) ^ p_θ + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [mul_pow] at h1
    have hpow_ge1 : (1 : ℝ) ≤ (1 + ell) ^ p_θ := one_le_pow₀ h1ell_ge1
    dsimp only [C_b]; nlinarith only [h1, hpow_ge1]
  have hb_2_le : ((2 * b + 1 : ℕ) : ℝ) ≤ C_2b * (1 + ell) ^ p_θ := by
    have hpow_ge1 : (1 : ℝ) ≤ (1 + ell) ^ p_θ := one_le_pow₀ h1ell_ge1
    push_cast; dsimp only [C_2b]; nlinarith only [hb_le, hpow_ge1]
  have hBvol_le : (((2 * b + 1) ^ d : ℕ) : ℝ) ≤ C_Bcard * (1 + ell) ^ (d * p_θ) := by
    have h1 : (((2 * b + 1) ^ d : ℕ) : ℝ) = ((2 * b + 1 : ℕ) : ℝ) ^ d := by push_cast; rfl
    rw [h1, mul_comm d p_θ, pow_mul]
    have hpow := pow_le_pow_left₀ (by positivity) hb_2_le d
    rw [mul_pow] at hpow; exact hpow
  have hb_exp : Real.exp (-c_u * (b : ℝ) ^ θ_u) ≤ Real.exp (-100 * ell) := by
    have hge_rpow : ((K_b * (1 + ell)) ^ p_θ) ^ θ_u ≤ (b : ℝ) ^ θ_u :=
      Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) hθu_pos.le
    have hbase_ge1 : 1 ≤ K_b * (1 + ell) := by nlinarith only [hKb_ge1, h1ell_ge1]
    have hrpow_id : ((K_b * (1 + ell)) ^ p_θ) ^ θ_u = (K_b * (1 + ell)) ^ ((p_θ : ℝ) * θ_u) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hlin_le : K_b * (1 + ell) ≤ (K_b * (1 + ell)) ^ ((p_θ : ℝ) * θ_u) := by
      calc K_b * (1 + ell) = (K_b * (1 + ell)) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hbase_ge1 hpθ_mul
    have hcu_ge : 100 * ell ≤ c_u * (b : ℝ) ^ θ_u := by
      have h1 : 100 / c_u ≤ K_b := le_max_right _ _
      have h2 : 100 * (1 + ell) ≤ c_u * (K_b * (1 + ell)) := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 + ell)) hcu.le
        have hcancel : c_u * (100 / c_u * (1 + ell)) = 100 * (1 + ell) := by field_simp [hcu.ne']
        linarith only [this, hcancel]
      have h3 : K_b * (1 + ell) ≤ (b : ℝ) ^ θ_u := hlin_le.trans (hrpow_id ▸ hge_rpow)
      nlinarith only [h2, h3, hcu]
    exact Real.exp_le_exp.mpr (by linarith only [hcu_ge])
  let L : ℝ := max 2 (max (60 * (1 + ell))
    (max L₀_21 (max ((((2 * b + 1) ^ d : ℕ) : ℝ) / c₀_21) (200 * (1 + ell) / c_21))))
  have hL_ge2 : 2 ≤ L := le_max_left _ _
  have hL_ge60 : 60 * (1 + ell) ≤ L := le_trans (le_max_left _ _) (le_max_right _ _)
  have hL_ge_L0 : L₀_21 ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hL_ge1 : 1 ≤ L := by linarith only [hL_ge2]
  have hL_ge_B : (((2 * b + 1) ^ d : ℕ) : ℝ) ≤ c₀_21 * L := by
    have h1 : (((2 * b + 1) ^ d : ℕ) : ℝ) / c₀_21 ≤ L :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have h2 := mul_le_mul_of_nonneg_left h1 hc021_pos.le
    rwa [mul_div_cancel₀ _ hc021_pos.ne'] at h2
  have hL_ge_ell : 200 * (1 + ell) ≤ c_21 * L := by
    have h1 : 200 * (1 + ell) / c_21 ≤ L :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have h2 := mul_le_mul_of_nonneg_left h1 hc21_pos.le
    rwa [mul_div_cancel₀ _ hc21_pos.ne'] at h2
  have hL_le : L ≤ C_L * (1 + ell) ^ k_L := by
    have hpow_ge1 : (1 : ℝ) ≤ (1 + ell) ^ k_L := one_le_pow₀ h1ell_ge1
    have hpow_B : (1 + ell) ^ (d * p_θ) ≤ (1 + ell) ^ k_L := pow_le_pow_right₀ h1ell_ge1 (Nat.le_succ _)
    have hpow_1 : 1 + ell ≤ (1 + ell) ^ k_L := by
      calc 1 + ell = (1 + ell) ^ 1 := (pow_one _).symm
        _ ≤ (1 + ell) ^ k_L := pow_le_pow_right₀ h1ell_ge1 (by omega)
    have hmax_le : max 2 (max 60 (max L₀_21 (max (C_Bcard / c₀_21) (200 / c_21)))) ≤ C_L := by
      dsimp only [C_L]; linarith
    refine max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ ?_)))
    · have h1 : (2 : ℝ) ≤ C_L := (le_max_left _ _).trans hmax_le
      nlinarith only [h1, hpow_ge1, hCL_pos]
    · have h1 : (60 : ℝ) ≤ C_L := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hmax_le
      exact mul_le_mul h1 hpow_1 (by positivity) hCL_pos.le
    · have h1 : L₀_21 ≤ C_L :=
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hmax_le
      nlinarith only [h1, hpow_ge1, hCL_pos]
    · have h1 : C_Bcard / c₀_21 ≤ C_L :=
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))).trans hmax_le
      have h2 : (((2 * b + 1) ^ d : ℕ) : ℝ) / c₀_21 ≤ (C_Bcard / c₀_21) * (1 + ell) ^ (d * p_θ) := by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hBvol_le hc021_pos.le
      exact h2.trans (mul_le_mul h1 hpow_B (by positivity) hCL_pos.le)
    · have h1 : 200 / c_21 ≤ C_L :=
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))).trans hmax_le
      have h2 : 200 * (1 + ell) / c_21 = (200 / c_21) * (1 + ell) := by ring
      rw [h2]; exact mul_le_mul h1 hpow_1 (by positivity) hCL_pos.le
  let M_pref : ℝ := 2 * C_vac * (((2 * b + 1) ^ d : ℕ) : ℝ) * (1 + C_upoly)
  have hMpref_le : M_pref ≤ C_M * (1 + ell) ^ (d * p_θ) := by
    have h1 : 2 * C_vac * C_Bcard * (1 + C_upoly) ≤ C_M := by dsimp only [C_M]; linarith
    calc M_pref ≤ 2 * C_vac * (C_Bcard * (1 + ell) ^ (d * p_θ)) * (1 + C_upoly) := by
          dsimp only [M_pref]; exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hBvol_le (by positivity)) (by positivity)
      _ = (2 * C_vac * C_Bcard * (1 + C_upoly)) * (1 + ell) ^ (d * p_θ) := by ring
      _ ≤ C_M * (1 + ell) ^ (d * p_θ) := mul_le_mul_of_nonneg_right h1 (by positivity)
  let S_req : ℝ := L ^ 6 + M_pref + 1
  have hSreq_ge1 : 1 ≤ S_req := by
    have h0 : 0 ≤ L ^ 6 + M_pref := by dsimp only [M_pref]; positivity
    dsimp only [S_req]; linarith only [h0]
  have hSreq_le : S_req ≤ C_S * (1 + ell) ^ k_S := by
    have hL6 : L ^ 6 ≤ C_L ^ 6 * (1 + ell) ^ k_S := by
      have h := pow_le_pow_left₀ (by positivity) hL_le 6
      rw [mul_pow, ← pow_mul, mul_comm k_L 6] at h; exact h
    have hM6 : M_pref ≤ C_M * (1 + ell) ^ k_S := hMpref_le.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1ell_ge1 (by dsimp only [k_S, k_L]; omega)) (by positivity))
    have h16 : (1 : ℝ) ≤ 1 * (1 + ell) ^ k_S := by rw [one_mul]; exact one_le_pow₀ h1ell_ge1
    dsimp only [S_req, C_S]; linarith only [hL6, hM6, h16]
  let R₁ : ℕ := Nat.ceil ((K_R * S_req) ^ p_θ)
  have hR₁_ge1 : (1 : ℝ) ≤ (R₁ : ℝ) :=
    (one_le_pow₀ (by nlinarith only [hKR_ge1, hSreq_ge1])).trans (Nat.le_ceil _)
  have hR₁_le : (R₁ : ℝ) ≤ ((K_R * C_S) ^ p_θ + 1) * (1 + ell) ^ k_r := by
    have h1 : (R₁ : ℝ) < (K_R * S_req) ^ p_θ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (K_R * S_req) ^ p_θ ≤ (K_R * C_S) ^ p_θ * (1 + ell) ^ k_r := by
      have h := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hSreq_le (by linarith only [hKR_ge1] : (0 : ℝ) ≤ K_R)) p_θ
      calc (K_R * S_req) ^ p_θ ≤ (K_R * (C_S * (1 + ell) ^ k_S)) ^ p_θ := h
        _ = ((K_R * C_S) * (1 + ell) ^ k_S) ^ p_θ := by congr 1; ring
        _ = (K_R * C_S) ^ p_θ * ((1 + ell) ^ k_S) ^ p_θ := mul_pow _ _ _
        _ = (K_R * C_S) ^ p_θ * (1 + ell) ^ k_r := by rw [← pow_mul, mul_comm k_S p_θ]
    have hpow_ge1 : (1 : ℝ) ≤ (1 + ell) ^ k_r := one_le_pow₀ h1ell_ge1
    nlinarith only [h1, h2, hpow_ge1]
  let r : ℕ := b + 2 * R₁
  have hr_le : (r : ℝ) ≤ C_fin * (1 + ell) ^ (k_nat : ℝ) := by
    have h1 : (r : ℝ) ≤ C_r * (1 + ell) ^ k_r := by
      have hpb : (1 + ell) ^ p_θ ≤ (1 + ell) ^ k_r :=
        pow_le_pow_right₀ h1ell_ge1 (Nat.le_mul_of_pos_right p_θ (by dsimp only [k_S, k_L]; positivity))
      have hble' : (b : ℝ) ≤ C_b * (1 + ell) ^ k_r := hb_le.trans (mul_le_mul_of_nonneg_left hpb hCb_pos.le)
      have hcast : (r : ℝ) = (b : ℝ) + 2 * (R₁ : ℝ) := by dsimp only [r]; push_cast; ring
      have hdist : C_r * (1 + ell) ^ k_r =
          C_b * (1 + ell) ^ k_r + 2 * (((K_R * C_S) ^ p_θ + 1) * (1 + ell) ^ k_r) := by dsimp only [C_r]; ring
      rw [hcast, hdist]; linarith only [hble', hR₁_le]
    have hCr_le : C_r ≤ C_fin := le_max_left _ _
    have hpow : (1 + ell) ^ k_r ≤ (1 + ell) ^ (k_nat : ℝ) := by
      rw [Real.rpow_natCast]; exact pow_le_pow_right₀ h1ell_ge1 (le_max_left _ _)
    exact h1.trans (mul_le_mul hCr_le hpow (by positivity) (by positivity))
  refine ⟨r, hr_le, ?_⟩
  intro i hi X hX_herm hPX hX_hs G
  have hQX : transportedQ U Uinv i X = 0 := by simp [transportedQ, LinearMap.sub_apply, hPX]
  have hU_hs : ∀ M : Op d q Λ, hsNorm (U M) = hsNorm M := fun M => by
    unfold hsNorm; rw [show ((U M)ᴴ * U M).trace = hsInner (U M) (U M) from rfl, hFT.1 M M]; rfl
  have hUinv_hs : ∀ M : Op d q Λ, hsNorm (Uinv M) = hsNorm M := fun M => by
    unfold hsNorm; rw [show ((Uinv M)ᴴ * Uinv M).trace = hsInner (Uinv M) (Uinv M) from rfl, hFT.2.1 M M]; rfl
  have hgrad_red : hsNorm (transportedQ U Uinv i G) ≤
      hsNorm (transportedQ U Uinv i ((matLog (X * X) + D) * X)) :=
    hsNorm_Q_grad_le_l51 hD_herm hFT.2.2.2.2.1 hFT.2.2.2.2.2.1 hi hX_herm hPX
  -- Build `Q_B` supported on `B = ball Λ i b`!
  let B : Finset (Site d) := ball Λ i b
  have hB_sub : B ⊆ Λ := Finset.filter_subset _ _
  have hi_B : i ∈ B := Finset.mem_filter.mpr ⟨hi, by simp [l1Dist]⟩
  have hB_card_ge1 : 1 ≤ B.card := Finset.card_pos.mpr ⟨i, hi_B⟩
  have hB_card_le : (B.card : ℝ) ≤ C_Bcard * (1 + ell) ^ (d * p_θ) :=
    (show (B.card : ℝ) ≤ (((2 * b + 1) ^ d : ℕ) : ℝ) by
      exact_mod_cast proof_core_lattice_and_coloring.2.2.1 d Λ i b).trans hBvol_le
  obtain ⟨hQ_contr, Q_B, hQB_supp, hQi_QB_err⟩ := build_QB_l51 hCu hFT hi hB_sub hb_exp
  obtain ⟨D_loc, D_ext₀, hD_split, hDloc_op, hDext_op⟩ := inducedHam_split_loc_ext_l51 I_s Λ B hB_sub
  rw [← hD_eq] at hD_split
  rw [← hJp] at hDloc_op hDext_op
  -- Damping lemmas!
  obtain ⟨hexp_le_n, hn_exp_le, hpe_m, hdamp_le, hdamp2_sq, hθ_le⟩ :=
    damping_bounds_l51 hn_ge1 (le_max_left 4 (4 * k_L))
  let θ : ℝ := Real.exp (-60 * ell)
  -- Define `A`, `B'`, `δ`, `S_grad`!
  let A : Op d q Λ := U (twirlOp (ball Λ i r) (Uinv X))
  let B' : Op d q Λ := X - A
  let δ : ℝ := hsNorm B'
  let S_grad : ℝ := Real.sqrt (∑ j ∈ ball Λ i r, (hsNorm (transportedQ U Uinv j X)) ^ 2)
  have hδ_le_S : δ ≤ S_grad := by
    have hδ_sq : δ ^ 2 ≤ ∑ j ∈ ball Λ i r, (hsNorm (transportedQ U Uinv j X)) ^ 2 := by
      have hB'_eq : B' = U (Uinv X - twirlOp (ball Λ i r) (Uinv X)) := by
        dsimp only [B', A]; rw [map_sub, show U (Uinv X) = X from congr_fun (congr_arg DFunLike.coe hFT.2.2.1) X]
      dsimp only [δ]; rw [hB'_eq, hU_hs]
      refine (hsNorm_sub_twirlOp_sq_le (Finset.filter_subset _ _) (Uinv X)).trans_eq ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      have hQj : transportedQ U Uinv j X = U (Uinv X - bellProj j (Uinv X)) := by
        simp only [transportedQ, LinearMap.sub_apply, LinearMap.id_apply, transportedP,
          LinearMap.comp_apply, map_sub]
        rw [show U (Uinv X) = X from congr_fun (congr_arg DFunLike.coe hFT.2.2.1) X]
      rw [hQj, hU_hs]
    calc δ = Real.sqrt (δ ^ 2) := (Real.sqrt_sq (hsNorm_nonneg_21 _)).symm
      _ ≤ S_grad := Real.sqrt_le_sqrt hδ_sq
  have hQA : transportedQ U Uinv i A = 0 := by
    have hi_r : ({i} : Finset (Site d)) ⊆ ball Λ i r :=
      Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hi, by simp [l1Dist]⟩)
    have hPA : transportedP U Uinv i A = A := by
      simp only [transportedP, LinearMap.comp_apply, A]
      rw [show Uinv (U (twirlOp (ball Λ i r) (Uinv X))) = twirlOp (ball Λ i r) (Uinv X) from
        congr_fun (congr_arg DFunLike.coe hFT.2.2.2.1) _]
      congr 1; exact twirlOp_idemp_l51 (Finset.singleton_subset_iff.mpr hi) (Finset.filter_subset _ _) hi_r _
    simp [transportedQ, LinearMap.sub_apply, hPA]
  have hQB' : transportedQ U Uinv i B' = 0 := by dsimp only [B']; rw [map_sub, hQX, hQA, sub_self]
  have hdamp1 : (1 + ell) * Real.exp (-60 * ell) ≤ C_damp * (Λ.card : ℝ) ^ (-10 : ℤ) := by
    simpa only [pow_one] using hdamp_le 1 (by omega)
  have hCB_nn : 0 ≤ C_Bterm := by
    dsimp only [C_Bterm]; have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num); positivity
  have hpow1 : (1 + ell) ^ (d * p_θ + 1) ≤ (1 + ell) ^ (k_nat : ℝ) := by
    rw [Real.rpow_natCast]; exact pow_le_pow_right₀ h1ell_ge1 (by dsimp only [k_nat]; omega)
  have hpow2 : 1 + ell ≤ (1 + ell) ^ (k_nat : ℝ) := by
    rw [Real.rpow_natCast]
    calc 1 + ell = (1 + ell) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ h1ell_ge1 (by dsimp only [k_nat]; omega)
  -- Dispatch to Case 1 or Case 2!
  by_cases hδ_big : 1 / 2 ≤ δ
  · have hc1 := case1_large_delta_l51 QI hB_sub hX_herm hX_hs hQX hCu (by positivity : 0 ≤ Jp) hCdamp_pos
      hell_nn h1ell_ge1 rfl hθ_le hQ_contr hdamp2_sq
      (fun t ht_pd ht_tr ht_lo hTt_le =>
        bound_via_ext_l51 QI hB_sub hQB_supp hD_split hCu (by positivity) (by positivity)
          hCdamp_pos hCd_ge2 hn_ge1 h2n_ge2 hell_nn h1ell_ge1 rfl hθ_le hB_card_le hDloc_op
          hDext_op hQ_contr hQi_QB_err hn_exp_le hdamp1 hlog2_ell ht_pd ht_tr ht_lo hTt_le hQX hX_hs.le)
    have h1_le_2S : 1 ≤ 2 * S_grad := by linarith only [hδ_big, hδ_le_S]
    have hCB_le : 4 * C_Bterm ≤ C_fin := by
      have h1 : 4 * C_Bterm ≤ 4 * C_grad_lin + 4 * C_Bterm + 20 := by
        have : 0 ≤ C_grad_lin := by dsimp only [C_grad_lin]; linarith only [hCB_nn]
        linarith only [this]
      exact h1.trans (le_trans (le_max_left _ _) (le_max_right _ _))
    have hmain : 2 * C_Bterm * (1 + ell) ^ (d * p_θ + 1) ≤ C_fin * (1 + ell) ^ (k_nat : ℝ) * S_grad := by
      calc 2 * C_Bterm * (1 + ell) ^ (d * p_θ + 1)
          ≤ 2 * C_Bterm * (1 + ell) ^ (k_nat : ℝ) * (2 * S_grad) := by
            have h1 := mul_le_mul_of_nonneg_left hpow1 (by positivity : 0 ≤ 2 * C_Bterm)
            nlinarith only [h1, h1_le_2S, show 0 ≤ 2 * C_Bterm * (1 + ell) ^ (k_nat : ℝ) by positivity]
        _ = (4 * C_Bterm) * (1 + ell) ^ (k_nat : ℝ) * S_grad := by ring
        _ ≤ C_fin * (1 + ell) ^ (k_nat : ℝ) * S_grad :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCB_le (by positivity)) (Real.sqrt_nonneg _)
    have herr_le : (2 * Real.sqrt (10 * (120 + 6) ^ 2 + 120 ^ 2 * 3) * C_damp +
        2 * C_u * (65 + (q : ℝ) + Jp) * C_damp) * (Λ.card : ℝ) ^ (-10 : ℤ) ≤
        C_fin * (Λ.card : ℝ) ^ (-10 : ℤ) := by
      have h1 : 2 * Real.sqrt (10 * (120 + 6) ^ 2 + 120 ^ 2 * 3) * C_damp +
          2 * C_u * (65 + (q : ℝ) + Jp) * C_damp ≤ C_err := by
        dsimp only [C_err]
        have ha : 0 ≤ 2 * C_u * (C_L ^ 4 + (q : ℝ) + Jp + 1) * C_damp := by positivity
        have hb : 0 ≤ 2 * Real.sqrt (2 * ((180 + 6) ^ 2 * 60 + 180 ^ 2 * 3)) * C_damp := by positivity
        have hc : 0 ≤ 4 * Real.sqrt (C_L ^ 4 + (q : ℝ) + Jp + 1) * C_damp := by positivity
        linarith only [ha, hb, hc]
      have h2 : C_err ≤ C_fin :=
        (show C_err ≤ 4 * C_err + 20 by
          have hnn : 0 ≤ C_err := by dsimp only [C_err]; positivity
          linarith only [hnn]).trans
          (le_trans (le_max_right _ _) (le_max_right _ _))
      exact mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
    linarith only [hgrad_red, hc1, hmain, herr_le]
  · push Not at hδ_big
    have hA_le1 : hsNorm A ≤ 1 := by
      dsimp only [A]; rw [hU_hs]
      exact (twirlOp_hsNorm_le_l51 (Finset.filter_subset _ _) _).trans_eq (by rw [hUinv_hs, hX_hs])
    have hA_pos : 0 < hsNorm A := by
      have htri : hsNorm X ≤ hsNorm A + hsNorm B' := by
        have h : X = A + B' := by dsimp only [B']; abel
        rw [h]; exact hsNorm_add_le_l51 A B'
      rw [hX_hs] at htri; dsimp only [δ] at hδ_big; linarith only [htri, hδ_big]
    let Ahat : Op d q Λ := (((hsNorm A)⁻¹ : ℝ) : ℂ) • A
    have hAhat_hs : hsNorm Ahat = 1 := by
      dsimp only [Ahat]; rw [hsNorm_smul_l51, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hA_pos.le), inv_mul_cancel₀ hA_pos.ne']
    let Bplus : Finset (Site d) := interactionClosure Λ B r₀
    have hBp_adm : IsAdmissibleBPlus I_s Λ B Bplus := isAdmissibleBPlus_interactionClosure_l51 I_s Λ B hB_sub
    have hdir_Ahat : ckgDirichletOn hB_sub D Ahat ≤ Real.exp (-(L ^ 6)) := by
      have hFT' : IsFirstTransport (inducedHam I_s Λ) C_u c_u θ_u U Uinv := by
        rw [← hD_eq]; exact hFT
      have hvac_A := hVac I_s Λ hi b R₁ r le_rfl U Uinv hFT' ((((hsNorm A)⁻¹ : ℝ) : ℂ) • X)
      have hAhat_eq : U (twirlOp (ball Λ i r) (Uinv ((((hsNorm A)⁻¹ : ℝ) : ℂ) • X))) = Ahat := by
        simp only [map_smul, Ahat, A]
        change U (twirlOpLin (ball Λ i r) ((((hsNorm A)⁻¹ : ℝ) : ℂ) • Uinv X)) = _
        rw [map_smul, map_smul]; rfl
      dsimp only at hvac_A
      rw [← hD_eq, hAhat_eq, hAhat_hs, one_pow, mul_one] at hvac_A
      exact hvac_A.trans (dirichlet_scalar_bound_l51 hCvac_pos hcvac_pos hcu hθu_pos hpθ_pos hpθ_mul
        hKR_ge1 (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_trans (le_max_right _ _) (le_max_right _ _)) hSreq_ge1 rfl rfl rfl rfl)
    have hB_le_c0L : (B.card : ℝ) ≤ c₀_21 * L :=
      (show (B.card : ℝ) ≤ (((2 * b + 1) ^ d : ℕ) : ℝ) by
        exact_mod_cast proof_core_lattice_and_coloring.2.2.1 d Λ i b).trans hL_ge_B
    have h21_out := hL21 I_s Λ B Bplus hB_sub hBp_adm L Ahat hL_ge_L0 hB_card_ge1 hB_le_c0L hAhat_hs
      (by rw [← hD_eq]; exact hdir_Ahat)
    dsimp only at h21_out; rw [← hD_eq] at h21_out
    have hD_op : opNorm D ≤ Jp * (Λ.card : ℝ) := by
      obtain ⟨D_loc', D_ext₀', hDsp', hDloc', hDext'⟩ := inducedHam_split_loc_ext_l51 I_s Λ ∅ (Finset.empty_subset Λ)
      simp only [Finset.card_empty, Nat.cast_zero, zero_mul] at hDloc'
      rw [hD_eq, hDsp', hJp]
      exact (norm_add_le D_loc' (embedOp Finset.sdiff_subset D_ext₀')).trans
        (by
          have h1 : ‖D_loc'‖ ≤ 0 := hDloc'
          have h2 : ‖embedOp Finset.sdiff_subset D_ext₀'‖ ≤ (Λ.card : ℝ) * J := hDext'
          linarith only [h1, h2])
    have hc2 := case2_small_delta_l51 QI hB_sub hBp_adm.2.1 hBp_adm.1 hQB_supp hX_herm hX_hs
      hQA hQB' hA_le1 hδ_big hCu (by positivity) hCL_pos hCdamp_pos hCd_ge1 hn_ge1 hell_nn h1ell_ge1
      rfl hθ_le hL_ge1 hL_ge60 hL_ge_ell hL_le (le_max_right _ _) hD_op hQ_contr hQi_QB_err
      hn_exp_le hexp_le_n (hdamp_le (4 * k_L) (le_max_right _ _)) hdamp2_sq hpe_m
      (fun t ht_pd ht_tr ht_lo hTt_le =>
        bound_via_ext_l51 QI hB_sub hQB_supp hD_split hCu (by positivity) (by positivity)
          hCdamp_pos hCd_ge2 hn_ge1 h2n_ge2 hell_nn h1ell_ge1 rfl hθ_le hB_card_le hDloc_op
          hDext_op hQ_contr hQi_QB_err hn_exp_le hdamp1 hlog2_ell ht_pd ht_tr ht_lo hTt_le hQB'
          (by dsimp only [δ] at hδ_big; linarith only [hδ_big]))
      hD_herm h21_out.1
    have hgl_le : C_grad_lin ≤ C_fin := by
      have h1 : C_grad_lin ≤ 4 * C_grad_lin + 4 * C_Bterm + 20 := by
        have : 0 ≤ C_grad_lin := by dsimp only [C_grad_lin]; linarith only [hCB_nn]
        linarith only [this, hCB_nn]
      exact h1.trans (le_trans (le_max_left _ _) (le_max_right _ _))
    have hlin_le : (2 * C_Bterm * (1 + ell) ^ (d * p_θ + 1) + 16 * (180 + 6) * (1 + ell)) * δ ≤
        C_fin * (1 + ell) ^ (k_nat : ℝ) * S_grad := by
      have hcoeff : 2 * C_Bterm * (1 + ell) ^ (d * p_θ + 1) + 16 * (180 + 6) * (1 + ell) ≤
          C_grad_lin * (1 + ell) ^ (k_nat : ℝ) := by
        dsimp only [C_grad_lin]
        have h1 := mul_le_mul_of_nonneg_left hpow1 (by positivity : 0 ≤ 2 * C_Bterm)
        have h2 := mul_le_mul_of_nonneg_left hpow2 (by norm_num : (0 : ℝ) ≤ 16 * (180 + 6))
        linarith only [h1, h2]
      calc (2 * C_Bterm * (1 + ell) ^ (d * p_θ + 1) + 16 * (180 + 6) * (1 + ell)) * δ
          ≤ (C_grad_lin * (1 + ell) ^ (k_nat : ℝ)) * S_grad :=
            mul_le_mul hcoeff hδ_le_S (hsNorm_nonneg_21 _)
              (mul_nonneg (by dsimp only [C_grad_lin]; linarith only [hCB_nn]) (by positivity))
        _ ≤ C_fin * (1 + ell) ^ (k_nat : ℝ) * S_grad :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgl_le (by positivity)) (Real.sqrt_nonneg _)
    have herr_le : (2 * C_u * (65 + (q : ℝ) + Jp) * C_damp +
        2 * C_u * (C_L ^ 4 + (q : ℝ) + Jp + 1) * C_damp +
        2 * Real.sqrt (10 * (120 + 6) ^ 2 + 120 ^ 2 * 3) * C_damp +
        2 * Real.sqrt (2 * ((180 + 6) ^ 2 * 60 + 180 ^ 2 * 3)) * C_damp +
        4 * Real.sqrt (C_L ^ 4 + (q : ℝ) + Jp + 1) * C_damp) * (Λ.card : ℝ) ^ (-10 : ℤ) ≤
        C_fin * (Λ.card : ℝ) ^ (-10 : ℤ) := by
      have h1 : 2 * C_u * (65 + (q : ℝ) + Jp) * C_damp +
          2 * C_u * (C_L ^ 4 + (q : ℝ) + Jp + 1) * C_damp +
          2 * Real.sqrt (10 * (120 + 6) ^ 2 + 120 ^ 2 * 3) * C_damp +
          2 * Real.sqrt (2 * ((180 + 6) ^ 2 * 60 + 180 ^ 2 * 3)) * C_damp +
          4 * Real.sqrt (C_L ^ 4 + (q : ℝ) + Jp + 1) * C_damp ≤ C_err := by
        dsimp only [C_err]; linarith
      have h2 : C_err ≤ C_fin :=
        (show C_err ≤ 4 * C_err + 20 by
          have hnn : 0 ≤ C_err := by dsimp only [C_err]; positivity
          linarith only [hnn]).trans
          (le_trans (le_max_right _ _) (le_max_right _ _))
      exact mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
    linarith only [hgrad_red, hc2, hlin_le, herr_le]

end Lemma51Subproofs

end QuantumThermalization
