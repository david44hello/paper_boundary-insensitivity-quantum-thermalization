-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Core.PairFilters
import QuantumThermalization.Core.LocalLogMatrix
import QuantumThermalization.Proofs.Theorem72
import QuantumThermalization.Proofs.Theorem72Assembly
import QuantumThermalization.Proofs.EntropyPath.Copies
import QuantumThermalization.Proofs.EntropyPath.LogDerivative
import QuantumThermalization.Proofs.EntropyPath.TraceAlgebra
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Pair terms, filters and weighted commutators on independent copies -/

public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### Weighted commutators and filters -/

theorem weightedCommOp_gibbsState {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {D : Matrix n n ℂ} (hD : D.IsHermitian) (T Y : Matrix n n ℂ) :
    weightedCommOp (gibbsState D) T Y =
      alphaConj D (-(1 / 4 : ℂ)) T * Y - Y * alphaConj D (1 / 4 : ℂ) T := by
  set Z : ℝ := Complex.re (matExp (-D)).trace
  have hZpos : 0 < Z := (gibbsState_posDef_and_log hD).1
  have hpos : cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) (gibbsState D) =
      ((Z ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) • matExp ((-(1 / 4 : ℂ)) • D) := by
    rw [gibbsState_rpow_eq_smul_matExp hD]
    congr 3
    push_cast
    ring
  have hneg : cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) (gibbsState D) =
      ((Z ^ (1 / 4 : ℝ) : ℝ) : ℂ) • matExp ((1 / 4 : ℂ) • D) := by
    rw [gibbsState_rpow_eq_smul_matExp hD]
    congr 3
    · ring
    · push_cast
      ring
  have hs : ((Z ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ((Z ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hZpos, add_neg_cancel, Real.rpow_zero,
      Complex.ofReal_one]
  have hs' : ((Z ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) * ((Z ^ (1 / 4 : ℝ) : ℝ) : ℂ) = 1 := by
    rw [mul_comm, hs]
  simp only [weightedCommOp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hpos, hneg]
  simp only [alphaConj, neg_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs, hs', one_smul]

/-- A commutator with the sum Hamiltonian acts on one copy only. -/
private lemma commOp_tensorHam_embedCopy {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m)
    (D T : Op d q Λ) :
    commOp (tensorHam (m := m) D) (embedCopy c T) = embedCopy c (commOp D T) := by
  change tensorHam D * embedCopy c T - embedCopy c T * tensorHam D =
    embedCopy c (D * T - T * D)
  rw [tensorHam, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single c]
  · rw [embedCopy_sub, embedCopy_mul, embedCopy_mul]
  · intro c' _ hne
    rw [embedCopy_comm_of_ne hne, sub_self]
  · intro h
    exact absurd (Finset.mem_univ c) h

theorem entFilter_copies {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m) (D T : Op d q Λ) (t : ℝ) :
    entFilter (tensorHam (m := m) D) t (embedCopy c T) = embedCopy c (entFilter D t T) := by
  unfold entFilter
  rw [commOp_tensorHam_embedCopy, commOp_tensorHam_embedCopy, ← embedCopy_smul, ← embedCopy_add,
    alphaConj_embedCopy]

private lemma nonempty_config (d q : ℕ) (Λ : Finset (Site d)) : Nonempty (Config d q Λ) :=
  ⟨fun _ => ⟨0, by positivity⟩⟩

private lemma nonempty_tensorConfig (m d q : ℕ) (Λ : Finset (Site d)) :
    Nonempty (TensorConfig m d q Λ) :=
  ⟨fun _ _ => ⟨0, by positivity⟩⟩

/-- A superoperator `Z ↦ A Z - Z B` acting on copy `c`. -/
private lemma embedCopySuperOp_mul_sub_mul {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m)
    (Φ : SuperOp d q Λ) (A B : Op d q Λ) (hΦ : ∀ Z, Φ Z = A * Z - Z * B) (Y : TensorOp m d q Λ) :
    embedCopySuperOp c Φ Y = embedCopy c A * Y - Y * embedCopy c B := by
  let L : SuperOp d q Λ :=
    { toFun := fun Z => A * Z * 1
      map_add' := fun X Y => by simp [Matrix.mul_add]
      map_smul' := fun r X => by simp }
  let R : SuperOp d q Λ :=
    { toFun := fun Z => 1 * Z * B
      map_add' := fun X Y => by simp [Matrix.add_mul]
      map_smul' := fun r X => by simp }
  have hsplit : Φ = L - R := by
    refine LinearMap.ext fun Z => ?_
    rw [hΦ]
    change A * Z - Z * B = A * Z * 1 - 1 * Z * B
    rw [Matrix.mul_one, Matrix.one_mul]
  have hL : embedCopySuperOp c L Y = embedCopy c A * Y * embedCopy c 1 :=
    embedCopySuperOp_lrMul c A 1 Y
  have hR : embedCopySuperOp c R Y = embedCopy c 1 * Y * embedCopy c B :=
    embedCopySuperOp_lrMul c 1 B Y
  rw [hsplit, embedCopySuperOp_sub, LinearMap.sub_apply, hL, hR, embedCopy_one, Matrix.mul_one,
    Matrix.one_mul]

theorem weightedCommOp_copies {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m) {D : Op d q Λ}
    (hD : D.IsHermitian) (T : Op d q Λ) :
    weightedCommOp (gibbsState (tensorHam (m := m) D)) (embedCopy c T) =
      embedCopySuperOp c (weightedCommOp (gibbsState D) T) := by
  have := nonempty_config d q Λ
  have := nonempty_tensorConfig m d q Λ
  refine LinearMap.ext fun Y => ?_
  rw [weightedCommOp_gibbsState (tensorHam_isHermitian hD), alphaConj_embedCopy,
    alphaConj_embedCopy]
  exact (embedCopySuperOp_mul_sub_mul c _ _ _ (weightedCommOp_gibbsState hD T) Y).symm

/-! ### The derivative of the exponential on copies -/

/-- The square of the purification is the Gibbs state. -/
private lemma gibbsPurif_mul_self {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {D : Matrix n n ℂ} (hD : D.IsHermitian) : gibbsPurif D * gibbsPurif D = gibbsState D := by
  have hpd : (gibbsState D).PosDef := (gibbsState_posDef_and_log hD).2.1
  have hH : (gibbsState D).IsHermitian := hpd.isHermitian
  unfold gibbsPurif
  rw [← cfc_mul Real.sqrt Real.sqrt (gibbsState D) (Real.continuous_sqrt.continuousOn)
    (Real.continuous_sqrt.continuousOn)]
  conv_rhs => rw [← cfc_id ℝ (gibbsState D) hH.isSelfAdjoint]
  refine cfc_congr fun x hx => ?_
  exact Real.mul_self_sqrt (spectrum_nonneg_of_nonneg
    (Matrix.nonneg_iff_posSemidef.mpr hpd.posSemidef) hx)

/-- The derivative of the exponential for `S + E L`, where `S` commutes with the image of a
multiplicative linear embedding `E`. -/
private lemma expDuhamel_embedCopy {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m)
    (S : TensorOp m d q Λ) (hS : ∀ A : Op d q Λ, S * embedCopy c A = embedCopy c A * S)
    (L X : Op d q Λ) :
    expDuhamel (embedCopy c L + S) (embedCopy c X) = matExp S * embedCopy c (expDuhamel L X) := by
  let _ : NormedAlgebra ℚ (TensorOp m d q Λ) := NormedAlgebra.restrictScalars ℚ ℂ (TensorOp m d q Λ)
  have hexp : ∀ r : ℂ, matExp (r • (embedCopy c L + S)) =
      matExp (r • S) * embedCopy c (matExp (r • L)) := by
    intro r
    have hcomm : Commute (r • S) (r • embedCopy c L) :=
      ((show Commute S (embedCopy c L) from hS L).smul_left r).smul_right r
    rw [← matExp_embedCopy, embedCopy_smul, add_comm, smul_add]
    exact NormedSpace.exp_add_of_commute (𝔸 := TensorOp m d q Λ) hcomm
  have hcommE : ∀ (r : ℂ) (A : Op d q Λ),
      embedCopy c A * matExp (r • S) = matExp (r • S) * embedCopy c A := by
    intro r A
    exact ((show Commute (embedCopy c A) S from (hS A).symm).smul_right r).exp_right
  have hsum : ∀ τ : ℝ, matExp ((τ : ℂ) • S) * matExp (((1 - τ : ℝ) : ℂ) • S) = matExp S := by
    intro τ
    have hcomm : Commute ((τ : ℂ) • S) (((1 - τ : ℝ) : ℂ) • S) :=
      ((Commute.refl S).smul_left _).smul_right _
    have h := (NormedSpace.exp_add_of_commute (𝔸 := TensorOp m d q Λ) hcomm).symm
    rw [← add_smul] at h
    have h1 : (τ : ℂ) + ((1 - τ : ℝ) : ℂ) = 1 := by push_cast; ring
    rw [h1, one_smul] at h
    exact h
  let F : Op d q Λ →ₗ[ℂ] TensorOp m d q Λ :=
    { toFun := fun A => matExp S * embedCopy c A
      map_add' := fun A B => by rw [embedCopy_add, Matrix.mul_add]
      map_smul' := fun r A => by rw [embedCopy_smul, Matrix.mul_smul]; rfl }
  let Fc : Op d q Λ →L[ℂ] TensorOp m d q Λ := F.toContinuousLinearMap
  have hint : IntervalIntegrable (fun τ : ℝ =>
      matExp ((τ : ℂ) • L) * X * matExp (((1 - τ : ℝ) : ℂ) • L)) MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    refine Continuous.mul (Continuous.mul ?_ continuous_const) ?_
    · exact matExp_continuous.comp (Complex.continuous_ofReal.smul continuous_const)
    · exact matExp_continuous.comp
        ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul
          continuous_const)
  have hpull := Fc.intervalIntegral_comp_comm hint
  change _ = Fc (expDuhamel L X)
  unfold expDuhamel
  rw [← hpull]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  change matExp ((τ : ℂ) • (embedCopy c L + S)) * embedCopy c X *
      matExp (((1 - τ : ℝ) : ℂ) • (embedCopy c L + S)) =
    matExp S * embedCopy c (matExp ((τ : ℂ) • L) * X * matExp (((1 - τ : ℝ) : ℂ) • L))
  rw [hexp, hexp, embedCopy_mul, embedCopy_mul, ← hsum τ]
  set P := matExp ((τ : ℂ) • S)
  set Q := matExp (((1 - τ : ℝ) : ℂ) • S)
  set A := embedCopy c (matExp ((τ : ℂ) • L))
  set B := embedCopy c (matExp (((1 - τ : ℝ) : ℂ) • L))
  have hX : embedCopy c X * Q = Q * embedCopy c X := hcommE _ X
  have hA : A * Q = Q * A := hcommE _ _
  calc P * A * embedCopy c X * (Q * B)
      = P * A * (embedCopy c X * Q) * B := by simp only [Matrix.mul_assoc]
    _ = P * (A * Q) * embedCopy c X * B := by rw [hX]; simp only [Matrix.mul_assoc]
    _ = P * Q * (A * embedCopy c X * B) := by rw [hA]; simp only [Matrix.mul_assoc]

/-! ### Splitting off one copy -/

/-- The product with `A` in every copy other than `c` and `1` in copy `c`. -/
private lemma prodMat_const_split {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m) (A : Op d q Λ) :
    ∃ R : TensorOp m d q Λ, prodMat (fun _ => A) = R * embedCopy c A ∧
      ∀ B : Op d q Λ, R * embedCopy c B = embedCopy c B * R := by
  refine ⟨prodMat (Function.update (fun _ => A) c 1), ?_, fun B => ?_⟩
  · rw [embedCopy_eq_prodMat, prodMat_mul]
    congr 1
    funext c'
    by_cases h : c' = c
    · subst h; simp
    · simp [Function.update_of_ne h]
  · rw [embedCopy_eq_prodMat, prodMat_mul, prodMat_mul]
    congr 1
    funext c'
    by_cases h : c' = c
    · subst h; simp
    · simp [Function.update_of_ne h]

/-- The logarithm of the Gibbs state of the copies splits into copy `c` and a part that commutes
with every operator on copy `c`. -/
private lemma matLog_tensorHam_split {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m) {D : Op d q Λ}
    (hD : D.IsHermitian) :
    ∃ S : TensorOp m d q Λ, matLog (gibbsState (tensorHam (m := m) D)) =
        embedCopy c (matLog (gibbsState D)) + S ∧
      ∀ A : Op d q Λ, S * embedCopy c A = embedCopy c A * S := by
  refine ⟨∑ c' ∈ Finset.univ.erase c, embedCopy c' (matLog (gibbsState D)), ?_, fun A => ?_⟩
  · unfold tensorHam
    rw [matLog_gibbsState_sum_embedCopy fun _ => hD]
    exact (Finset.add_sum_erase Finset.univ (fun c' => embedCopy c' (matLog (gibbsState D)))
      (Finset.mem_univ c)).symm
  · rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c' hc' =>
      embedCopy_comm_of_ne (Finset.ne_of_mem_erase hc') _ _

/-- The direction `δΩ Ω + Ω δΩ` on the copies, with the commuting factor `R` pulled out. -/
private lemma pair_direction_copies {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m)
    (R : TensorOp m d q Λ) (hR : ∀ B : Op d q Λ, R * embedCopy c B = embedCopy c B * R)
    (V C W : Op d q Λ) :
    (embedCopy c V * (R * embedCopy c W) * embedCopy c C -
          embedCopy c C * (R * embedCopy c W) * embedCopy c V) * (R * embedCopy c W) +
        (R * embedCopy c W) * (embedCopy c V * (R * embedCopy c W) * embedCopy c C -
          embedCopy c C * (R * embedCopy c W) * embedCopy c V) =
      R * R * embedCopy c ((V * W * C - C * W * V) * W + W * (V * W * C - C * W * V)) := by
  have h1 : ∀ A B : Op d q Λ, embedCopy c A * (R * embedCopy c W) * embedCopy c B =
      R * embedCopy c (A * W * B) := by
    intro A B
    rw [← Matrix.mul_assoc, ← hR A, embedCopy_mul, embedCopy_mul]
    simp only [Matrix.mul_assoc]
  have h2 : ∀ A B : Op d q Λ, (R * embedCopy c A) * (R * embedCopy c B) =
      R * R * embedCopy c (A * B) := by
    intro A B
    calc (R * embedCopy c A) * (R * embedCopy c B)
        = R * (embedCopy c A * R) * embedCopy c B := by simp only [Matrix.mul_assoc]
      _ = R * R * embedCopy c (A * B) := by
          rw [← hR A, embedCopy_mul]; simp only [Matrix.mul_assoc]
  rw [h1, h1, ← Matrix.mul_sub, ← embedCopy_sub, h2, h2, ← Matrix.mul_add, ← embedCopy_add]

/-- The derivative of the logarithm on the copies is the one on copy `c`. -/
private lemma logFrechetDeriv_copies {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m) {D : Op d q Λ}
    (hD : D.IsHermitian) (V C : Op d q Λ) :
    logFrechetDeriv (gibbsState (tensorHam (m := m) D))
        ((embedCopy c V * gibbsPurif (tensorHam (m := m) D) * embedCopy c C -
            embedCopy c C * gibbsPurif (tensorHam (m := m) D) * embedCopy c V) *
              gibbsPurif (tensorHam (m := m) D) +
          gibbsPurif (tensorHam (m := m) D) *
            (embedCopy c V * gibbsPurif (tensorHam (m := m) D) * embedCopy c C -
              embedCopy c C * gibbsPurif (tensorHam (m := m) D) * embedCopy c V)) =
      embedCopy c (logFrechetDeriv (gibbsState D)
        ((V * gibbsPurif D * C - C * gibbsPurif D * V) * gibbsPurif D +
          gibbsPurif D * (V * gibbsPurif D * C - C * gibbsPurif D * V))) := by
  have := nonempty_config d q Λ
  have := nonempty_tensorConfig m d q Λ
  have hDm : (tensorHam (m := m) D).IsHermitian := tensorHam_isHermitian hD
  have hpd : (gibbsState D).PosDef := (gibbsState_posDef_and_log hD).2.1
  have hpdm : (gibbsState (tensorHam (m := m) D)).PosDef := (gibbsState_posDef_and_log hDm).2.1
  obtain ⟨S, hlog, hS⟩ := matLog_tensorHam_split c hD
  obtain ⟨R, hprod, hR⟩ := prodMat_const_split c (gibbsPurif D)
  have hΩ : gibbsPurif (tensorHam (m := m) D) = R * embedCopy c (gibbsPurif D) := by
    rw [← hprod]
    exact gibbsPurif_sum_embedCopy fun _ => hD
  -- the factor `e^S` equals `R * R`
  have hexpS : matExp S * embedCopy c (gibbsState D) = R * R * embedCopy c (gibbsState D) := by
    let _ : NormedAlgebra ℚ (TensorOp m d q Λ) :=
      NormedAlgebra.restrictScalars ℚ ℂ (TensorOp m d q Λ)
    have hcomm : Commute S (embedCopy c (matLog (gibbsState D))) := hS _
    have h1 : matExp (S + embedCopy c (matLog (gibbsState D))) =
        matExp S * matExp (embedCopy c (matLog (gibbsState D))) :=
      NormedSpace.exp_add_of_commute (𝔸 := TensorOp m d q Λ) hcomm
    rw [add_comm, ← hlog, matExp_matLog_eq_self hpdm, matExp_embedCopy,
      matExp_matLog_eq_self hpd] at h1
    rw [← h1, ← gibbsPurif_mul_self hDm, hΩ, ← gibbsPurif_mul_self hD, embedCopy_mul]
    calc R * embedCopy c (gibbsPurif D) * (R * embedCopy c (gibbsPurif D))
        = R * (embedCopy c (gibbsPurif D) * R) * embedCopy c (gibbsPurif D) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [← hR]; simp only [Matrix.mul_assoc]
  have hexpS' : matExp S = R * R := by
    have hdet : IsUnit (gibbsState D).det := hpd.isUnit.map Matrix.detMonoidHom
    have hinv : embedCopy (m := m) c (gibbsState D) * embedCopy c (gibbsState D)⁻¹ = 1 := by
      rw [← embedCopy_mul, Matrix.mul_nonsing_inv _ hdet, embedCopy_one]
    calc matExp S = matExp S * embedCopy c (gibbsState D) * embedCopy c (gibbsState D)⁻¹ := by
          rw [Matrix.mul_assoc, hinv, Matrix.mul_one]
      _ = R * R := by rw [hexpS, Matrix.mul_assoc, hinv, Matrix.mul_one]
  rw [hΩ, pair_direction_copies c R hR V C (gibbsPurif D)]
  set H₀ := (V * gibbsPurif D * C - C * gibbsPurif D * V) * gibbsPurif D +
    gibbsPurif D * (V * gibbsPurif D * C - C * gibbsPurif D * V)
  have hDuh : R * R * embedCopy c H₀ = expDuhamel (matLog (gibbsState (tensorHam (m := m) D)))
      (embedCopy c (logFrechetDeriv (gibbsState D) H₀)) := by
    rw [hlog, expDuhamel_embedCopy c S hS, (logFrechetDeriv_expDuhamel hpd H₀).2, hexpS']
  rw [hDuh, (logFrechetDeriv_expDuhamel hpdm _).1]

theorem matPairEntDeriv_copies {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m) {D : Op d q Λ}
    (hD : D.IsHermitian) (V C : Op d q Λ) (Y : TensorOp m d q Λ) :
    matPairEntDeriv (tensorHam (m := m) D) (embedCopy c V) (embedCopy c C) Y =
      pairEntDeriv c D V C Y := by
  obtain ⟨S, hlog, hS⟩ := matLog_tensorHam_split c hD
  have h2 : (((embedCopy c V * Y * embedCopy c C - embedCopy c C * Y * embedCopy c V) * Y +
        Y * (embedCopy c V * Y * embedCopy c C - embedCopy c C * Y * embedCopy c V)) *
          matLog (gibbsState (tensorHam (m := m) D))).trace =
      (((embedCopy c V * Y * embedCopy c C - embedCopy c C * Y * embedCopy c V) * Y +
        Y * (embedCopy c V * Y * embedCopy c C - embedCopy c C * Y * embedCopy c V)) *
          embedCopy c (matLog (gibbsState D))).trace := by
    rw [hlog, Matrix.mul_add, Matrix.trace_add, trace_pair_commuting (hS V) (hS C), add_zero]
  unfold matPairEntDeriv pairEntDeriv
  dsimp only
  rw [h2, logFrechetDeriv_copies c hD V C]

end QuantumThermalization
