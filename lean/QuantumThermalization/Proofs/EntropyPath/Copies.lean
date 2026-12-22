-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Core.PairFilters
import QuantumThermalization.Core.LocalLogMatrix
import QuantumThermalization.Proofs.GibbsBounds
import QuantumThermalization.Proofs.SitewiseWiring
import QuantumThermalization.Proofs.Theorem72
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Gibbs states of independent copies and the slice onto one copy -/

public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### The logarithm of the Gibbs state of a sum over copies -/

private lemma nonempty_config {d q : ℕ} {Λ : Finset (Site d)} : Nonempty (Config d q Λ) :=
  ⟨fun _ => ⟨0, by positivity⟩⟩

private lemma nonempty_tensorConfig {m d q : ℕ} {Λ : Finset (Site d)} :
    Nonempty (TensorConfig m d q Λ) :=
  ⟨fun _ _ => ⟨0, by positivity⟩⟩

/-- The partition function of independent copies is the product of the partition functions. -/
private lemma re_trace_matExp_sum_embedCopy {m d q : ℕ} {Λ : Finset (Site d)}
    {D : Fin m → Op d q Λ} (hD : ∀ c, (D c).IsHermitian) :
    Complex.re (matExp (-(∑ c, embedCopy c (D c)))).trace =
      ∏ c, Complex.re (matExp (-D c)).trace := by
  have : Nonempty (Config d q Λ) := nonempty_config
  have hneg : -(∑ c : Fin m, embedCopy c (D c)) = ∑ c : Fin m, embedCopy c (-D c) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ => (embedCopy_neg c (D c)).symm
  have hreal : ∀ c : Fin m, (matExp (-D c)).trace =
      ((Complex.re (matExp (-D c)).trace : ℝ) : ℂ) := by
    intro c
    obtain ⟨htr, _⟩ := gibbsUnnorm_trace_pos (hD c)
    rw [matExp_neg_eq_gibbsUnnorm (hD c), htr, Complex.ofReal_re]
  rw [hneg, matExp_sum_embedCopy, prodMat_trace]
  have hEq : (∏ c : Fin m, (matExp (-D c)).trace) =
      ((∏ c : Fin m, Complex.re (matExp (-D c)).trace : ℝ) : ℂ) := by
    push_cast
    exact Finset.prod_congr rfl fun c _ => hreal c
  rw [hEq, Complex.ofReal_re]

theorem matLog_gibbsState_sum_embedCopy {m d q : ℕ} {Λ : Finset (Site d)} {D : Fin m → Op d q Λ}
    (hD : ∀ c, (D c).IsHermitian) :
    matLog (gibbsState (∑ c, embedCopy c (D c))) =
      ∑ c, embedCopy c (matLog (gibbsState (D c))) := by
  have : Nonempty (Config d q Λ) := nonempty_config
  have : Nonempty (TensorConfig m d q Λ) := nonempty_tensorConfig
  rw [(gibbsState_posDef_and_log (sum_embedCopy_isHermitian hD)).2.2.2,
    re_trace_matExp_sum_embedCopy hD,
    Real.log_prod (fun c _ => (gibbsState_posDef_and_log (hD c)).1.ne')]
  have hone : ∀ c : Fin m, embedCopy c (matLog (gibbsState (D c))) =
      -embedCopy c (D c) -
        ((Real.log (Complex.re (matExp (-D c)).trace) : ℝ) : ℂ) • (1 : TensorOp m d q Λ) := by
    intro c
    rw [(gibbsState_posDef_and_log (hD c)).2.2.2, embedCopy_sub, embedCopy_neg, embedCopy_smul,
      embedCopy_one]
  rw [Finset.sum_congr rfl fun c _ => hone c, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_smul, Complex.ofReal_sum]

/-! ### The slice onto one copy -/

/-- The diagonal entries of the purification of a Gibbs state are not zero. -/
private lemma gibbsPurif_diag_ne_zero {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {D : Matrix n n ℂ} (hD : D.IsHermitian) (w : n) : gibbsPurif D w w ≠ 0 := by
  have hσ := (gibbsState_posDef_and_log hD).2.1
  have hpd : (gibbsPurif D).PosDef := by
    unfold gibbsPurif
    rw [cfc_eq_spectral_poly hσ.isHermitian]
    have hdiag : (Matrix.diagonal fun i : n =>
        ((Real.sqrt (hσ.isHermitian.eigenvalues i) : ℝ) : ℂ)).PosDef := by
      rw [Matrix.posDef_diagonal_iff]
      intro i
      exact Complex.pos_iff.mpr ⟨Real.sqrt_pos.mpr (hσ.eigenvalues_pos i), rfl⟩
    have hinj : Function.Injective
        ((hσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ).mulVec := by
      intro v v' h
      have hU : (hσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
          (hσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ = 1 :=
        Matrix.mem_unitaryGroup_iff.mp hσ.isHermitian.eigenvectorUnitary.property
      have := congrArg (hσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ).mulVec h
      simpa [Matrix.mulVec_mulVec, hU] using this
    have := hdiag.conjTranspose_mul_mul_same hinj
    rwa [Matrix.conjTranspose_conjTranspose] at this
  exact (hpd.diag_pos (i := w)).ne'

/-- Restriction of an operator on `m` copies to copy `c`, all other copies in the state `w`. -/
private noncomputable def sliceLin{m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m) (w : TensorConfig m d q Λ)
    (κ : ℂ) : TensorOp m d q Λ →ₗ[ℂ] Op d q Λ where
  toFun M := Matrix.of fun u v => κ⁻¹ * M (Function.update w c u) (Function.update w c v)
  map_add' M N := by ext u v; simp [mul_add]
  map_smul' r M := by ext u v; simp; ring

private lemma sliceLin_prodMat {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m)
    (w : TensorConfig m d q Λ) {κ : ℂ} (hκ : κ ≠ 0) (F : Fin m → Op d q Λ)
    (hF : ∏ c' ∈ Finset.univ.erase c, F c' (w c') (w c') = κ) (A B : Op d q Λ) :
    sliceLin c w κ (embedCopy c A * prodMat F * embedCopy c B) = A * F c * B := by
  rw [embedCopy_eq_prodMat, embedCopy_eq_prodMat, prodMat_mul, prodMat_mul]
  ext u v
  change κ⁻¹ * (∏ c' : Fin m, _) = _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c)]
  have hrest : ∏ c' ∈ Finset.univ.erase c,
      (Function.update (fun _ => (1 : Op d q Λ)) c A c' * F c' *
        Function.update (fun _ => (1 : Op d q Λ)) c B c')
        (Function.update w c u c') (Function.update w c v c') = κ := by
    rw [← hF]
    refine Finset.prod_congr rfl fun c' hc' => ?_
    have hne : c' ≠ c := Finset.ne_of_mem_erase hc'
    simp [Function.update_of_ne hne]
  rw [hrest]
  simp only [Function.update_self]
  field_simp

/-- One continuous linear map takes the purified state of the copies, with arbitrary matrices on
the left and on the right of copy `c`, to the same product on one copy. -/
private lemma exists_slice {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m)
    {Do : Fin m → Op d q Λ} (hDo : ∀ c', (Do c').IsHermitian) :
    ∃ S : TensorOp m d q Λ →L[ℝ] Op d q Λ, ∀ D₁ : Op d q Λ, D₁.IsHermitian →
      ∀ A B : Op d q Λ,
        S (embedCopy c A * gibbsPurif (∑ c', embedCopy c' (if c' = c then D₁ else Do c')) *
          embedCopy c B) = A * gibbsPurif D₁ * B := by
  have : Nonempty (Config d q Λ) := nonempty_config
  obtain ⟨w⟩ : Nonempty (TensorConfig m d q Λ) := nonempty_tensorConfig
  let κ : ℂ := ∏ c' ∈ Finset.univ.erase c, gibbsPurif (Do c') (w c') (w c')
  have hκ : κ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun c' _ => gibbsPurif_diag_ne_zero (hDo c') (w c')
  refine ⟨(sliceLin c w κ).toContinuousLinearMap.restrictScalars ℝ, fun D₁ hD₁ A B => ?_⟩
  have hherm : ∀ c', (if c' = c then D₁ else Do c').IsHermitian := by
    intro c'
    split_ifs
    · exact hD₁
    · exact hDo c'
  rw [gibbsPurif_sum_embedCopy hherm]
  have h := sliceLin_prodMat c w hκ (fun c' => gibbsPurif (if c' = c then D₁ else Do c'))
    (Finset.prod_congr rfl fun c' hc' => by rw [ite_eq_right (Finset.ne_of_mem_erase hc')]) A B
  simpa using h

theorem oneCopy_of_copies {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m) {D : ℝ → Op d q Λ}
    {Do : Fin m → Op d q Λ}
    (hD : ∀ s, (D s).IsHermitian) (hDo : ∀ c', (Do c').IsHermitian) {S : Set ℝ} {s₀ : ℝ}
    (K : ℕ) (W : Op d q Λ) (V C : Site d → Fin K → ℝ → Op d q Λ)
    (hint : ∀ y ∈ Λ, ∀ j, ∀ Z : TensorOp m d q Λ, MeasureTheory.Integrable (fun ω : ℝ =>
      embedCopy c (V y j ω) * Z * embedCopy c (C y j ω) -
      embedCopy c (C y j ω) * Z * embedCopy c (V y j ω)))
    (h : HasDerivWithinAt
      (fun s => gibbsPurif (∑ c', embedCopy c' (if c' = c then D s else Do c')))
      (pairStep Λ K (embedCopy c W) (fun y j ω => embedCopy c (V y j ω))
        (fun y j ω => embedCopy c (C y j ω))
        (gibbsPurif (∑ c', embedCopy c' (if c' = c then D s₀ else Do c')))) S s₀) :
    (∀ y ∈ Λ, ∀ j, MeasureTheory.Integrable (fun ω : ℝ =>
      V y j ω * gibbsPurif (D s₀) * C y j ω - C y j ω * gibbsPurif (D s₀) * V y j ω)) ∧
    HasDerivWithinAt (fun s => gibbsPurif (D s))
      (pairStep Λ K W V C (gibbsPurif (D s₀))) S s₀ := by
  obtain ⟨T, hT⟩ := exists_slice c hDo
  have hpair : ∀ y j ω,
      T (embedCopy c (V y j ω) *
          gibbsPurif (∑ c', embedCopy c' (if c' = c then D s₀ else Do c')) *
          embedCopy c (C y j ω) -
        embedCopy c (C y j ω) *
          gibbsPurif (∑ c', embedCopy c' (if c' = c then D s₀ else Do c')) *
          embedCopy c (V y j ω)) =
      V y j ω * gibbsPurif (D s₀) * C y j ω - C y j ω * gibbsPurif (D s₀) * V y j ω := by
    intro y j ω
    rw [map_sub, hT _ (hD s₀), hT _ (hD s₀)]
  have hone : ∀ s, T (gibbsPurif (∑ c', embedCopy c' (if c' = c then D s else Do c'))) =
      gibbsPurif (D s) := by
    intro s
    have := hT (D s) (hD s) 1 1
    simpa only [embedCopy_one, one_mul, mul_one] using this
  have hcomm : T (commOp (embedCopy c W)
      (gibbsPurif (∑ c', embedCopy c' (if c' = c then D s₀ else Do c')))) =
      commOp W (gibbsPurif (D s₀)) := by
    change T (_ * _ - _ * _) = W * _ - _ * W
    have h1 := hT (D s₀) (hD s₀) W 1
    have h2 := hT (D s₀) (hD s₀) 1 W
    simp only [embedCopy_one, one_mul, mul_one] at h1 h2
    rw [map_sub, h1, h2]
  refine ⟨fun y hy j => ?_, ?_⟩
  · have := T.integrable_comp (hint y hy j
      (gibbsPurif (∑ c', embedCopy c' (if c' = c then D s₀ else Do c'))))
    simpa only [hpair] using this
  · have hd := T.hasFDerivAt.comp_hasDerivWithinAt s₀ h
    have hval : T (pairStep Λ K (embedCopy c W) (fun y j ω => embedCopy c (V y j ω))
        (fun y j ω => embedCopy c (C y j ω))
        (gibbsPurif (∑ c', embedCopy c' (if c' = c then D s₀ else Do c')))) =
        pairStep Λ K W V C (gibbsPurif (D s₀)) := by
      unfold pairStep
      rw [map_add, hcomm, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← T.integral_comp_comm (hint y hy j _)]
      simp only [hpair]
    rw [hval] at hd
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => (hone s).symm)
      (hone s₀).symm

end QuantumThermalization
