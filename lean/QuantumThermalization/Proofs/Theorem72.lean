-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Defs.ExternalInputs
public import QuantumThermalization.Core.SitewiseCKGMatrix
import QuantumThermalization.Proofs.LatticeCore
import QuantumThermalization.Proofs.SpinAlgebraProps
import QuantumThermalization.Proofs.GibbsBounds
import QuantumThermalization.Proofs.MatrixTraceProps
import QuantumThermalization.Proofs.SitewiseWiring
import QuantumThermalization.Proofs.PauliTwirl
import QuantumThermalization.Proofs.SuperOpNorms
import QuantumThermalization.Proofs.SuperTwirl
import QuantumThermalization.Proofs.ExteriorCut
import QuantumThermalization.Proofs.CKGIntegralRep
import QuantumThermalization.Proofs.SemigroupDuhamel
import QuantumThermalization.Proofs.Lemma12
import QuantumThermalization.Proofs.Lemma31
import QuantumThermalization.Proofs.EntropyTreeCore
import QuantumThermalization.Proofs.RankDoubling
import QuantumThermalization.Proofs.Theorem33
import QuantumThermalization.Proofs.Prop63

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Theorem 7.2 (Uniform tensor-power L² LSI and MLSI)

Proves `thm_7_2_uniform_tensor_l2_lsi_and_mlsi_from_inputs` yielding
`HasUniformTensorL2LSI Fam ∧ HasUniformMLSI Fam` from the locked statements of
Proposition 4.2 (`hProp42`) and Lemma 7.1 (`hLem71`), together with the cited
CKG/CDL inputs, Lieb–Robinson bounds, classical Fourier transforms, and rank doubling.

Structure:
1. Tensor algebra (`prodMat`, `embedCopy`, `embedCopySuperOp`, `tensorHam`, `tensorLStar`)
   and `HasUniformTensorL2LSI Fam → HasUniformMLSI Fam` via `CDL.cdl_lem_2_1_tensor` and
   `CDL.cdl_thm_3_3_tensor_renyi2_to_relent`;
2. Product-state base case at `D = 0` on `m` copies via `EntropyTreeCore.binary_tree_entropy_splitting`
   with `A_grad = 0, B_grad = 0, L_leaf = q * log 2`;
3. Quasilocal norm algebra (`quasilocalNorm_comm_le`, `quasilocalNorm_conj_le`) and the
   pointwise action–energy inequality for centered quasilocal superoperators;
4. Continuous unitary ODE path propagator on `[0, 1]` via Mathlib `ODE.PicardLindelof`;
5. Exact Fréchet derivative of `gibbsPurif`, Fourier filters `g_eff` and `w_fn`, and the
   second-transport identity `secondTransportGen D W f (gibbsPurif D) = Ω'`;
6. Continuity and uniform stretched-exponential ball approximants for `X_eff`, `P`, `f`, `W`,
   `ckgParentSite`, and `secondTransportGen`;
7. Color-class ordered second transport and pointwise-in-`s` relative-entropy derivative bound
   via Appendix C (`cdl_lem_c2_c5_decomp`, `cdl_lem_c3_path_deriv`, `cdl_lem_c3_single_pair`,
   `cdl_lem_c6_modular_potential`) + MVT telescoping;
8. Assembly of `thm_7_2_uniform_tensor_l2_lsi_and_mlsi_from_inputs`.
-/

@[expose] public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### Section 1: Tensor Algebra and `HasUniformTensorL2LSI → HasUniformMLSI` -/

section TensorAlgebra

/-- Tensor product of `m` single-copy operators `⨂_{c : Fin m} A c`. -/
def prodMat {m d q : ℕ} {Λ : Finset (Site d)} (A : Fin m → Op d q Λ) :
    TensorOp m d q Λ :=
  Matrix.of fun u v => ∏ c : Fin m, A c (u c) (v c)

lemma tensorProdOp_eq_prodMat {m d q : ℕ} {Λ : Finset (Site d)} (A : Op d q Λ) :
    tensorProdOp (m := m) A = prodMat (fun _ => A) := rfl

lemma prodMat_one {m d q : ℕ} {Λ : Finset (Site d)} :
    prodMat (m := m) (d := d) (q := q) (Λ := Λ) (fun _ => 1) = 1 := by
  ext u v
  simp only [prodMat, Matrix.of_apply, Matrix.one_apply]
  by_cases huv : u = v
  · subst huv; simp
  · rw [if_neg huv]
    obtain ⟨c, hc⟩ : ∃ c : Fin m, u c ≠ v c := by
      by_contra hall; push_neg at hall; exact huv (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ c) (if_neg hc)

lemma prodMat_mul {m d q : ℕ} {Λ : Finset (Site d)} (A B : Fin m → Op d q Λ) :
    prodMat A * prodMat B = prodMat (fun c => A c * B c) := by
  ext u v
  simp only [prodMat, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl; intro f _
  rw [Finset.prod_mul_distrib]

lemma prodMat_conjTranspose {m d q : ℕ} {Λ : Finset (Site d)} (A : Fin m → Op d q Λ) :
    (prodMat A)ᴴ = prodMat (fun c => (A c)ᴴ) := by
  ext u v
  simp only [prodMat, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]

lemma prodMat_trace {m d q : ℕ} {Λ : Finset (Site d)} (A : Fin m → Op d q Λ) :
    (prodMat A).trace = ∏ c : Fin m, (A c).trace := by
  simp only [Matrix.trace, Matrix.diag, prodMat, Matrix.of_apply]
  exact (Fintype.prod_sum (fun c w => A c w w)).symm

lemma embedCopy_eq_prodMat {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m) (A : Op d q Λ) :
    embedCopy c A = prodMat (Function.update (fun _ => (1 : Op d q Λ)) c A) := by
  ext u v
  simp only [embedCopy, prodMat, Matrix.of_apply]
  by_cases hall : ∀ c' : Fin m, c' ≠ c → u c' = v c'
  · rw [if_pos hall]
    rw [Finset.prod_eq_single c]
    · simp
    · intro c' _ hne; simp [Function.update_of_ne hne, hall c' hne]
    · intro h; exact absurd (Finset.mem_univ c) h
  · rw [if_neg hall]
    push_neg at hall
    obtain ⟨c', hne, hneq⟩ := hall
    exact (Finset.prod_eq_zero (Finset.mem_univ c')
      (by simp [Function.update_of_ne hne, Matrix.one_apply, hneq])).symm

lemma embedCopy_zero {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m) :
    embedCopy c (0 : Op d q Λ) = 0 := by
  ext u v; simp [embedCopy]

lemma embedCopy_one {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m) :
    embedCopy c (1 : Op d q Λ) = 1 := by
  rw [embedCopy_eq_prodMat]
  have : Function.update (fun _ : Fin m => (1 : Op d q Λ)) c 1 = fun _ => 1 := by
    ext c' i j; by_cases h : c' = c <;> simp [h]
  rw [this, prodMat_one]

lemma embedCopy_add {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m) (A B : Op d q Λ) :
    embedCopy c (A + B) = embedCopy c A + embedCopy c B := by
  ext u v; simp only [embedCopy, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

lemma embedCopy_sub {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m) (A B : Op d q Λ) :
    embedCopy c (A - B) = embedCopy c A - embedCopy c B := by
  ext u v; simp only [embedCopy, Matrix.of_apply, Matrix.sub_apply]; split_ifs <;> simp

lemma embedCopy_neg {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m) (A : Op d q Λ) :
    embedCopy c (-A) = -embedCopy c A := by
  ext u v; simp only [embedCopy, Matrix.of_apply, Matrix.neg_apply]; split_ifs <;> simp

lemma embedCopy_smul {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m) (r : ℂ) (A : Op d q Λ) :
    embedCopy c (r • A) = r • embedCopy c A := by
  ext u v; simp only [embedCopy, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

lemma embedCopy_conjTranspose {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m) (A : Op d q Λ) :
    (embedCopy c A)ᴴ = embedCopy c Aᴴ := by
  rw [embedCopy_eq_prodMat, prodMat_conjTranspose, embedCopy_eq_prodMat]
  congr 1; funext c'; by_cases h : c' = c <;> simp [h]

lemma embedCopy_isHermitian {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m) {A : Op d q Λ}
    (hA : A.IsHermitian) : (embedCopy c A).IsHermitian := by
  rw [Matrix.IsHermitian, embedCopy_conjTranspose, hA.eq]

lemma embedCopy_mul {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m) (A B : Op d q Λ) :
    embedCopy c (A * B) = embedCopy c A * embedCopy c B := by
  rw [embedCopy_eq_prodMat, embedCopy_eq_prodMat, embedCopy_eq_prodMat, prodMat_mul]
  congr 1; funext c'; by_cases h : c' = c <;> simp [h]

lemma embedCopy_comm_of_ne {m d q : ℕ} {Λ : Finset (Site d)} {c₁ c₂ : Fin m} (hne : c₁ ≠ c₂)
    (A B : Op d q Λ) :
    embedCopy c₁ A * embedCopy c₂ B = embedCopy c₂ B * embedCopy c₁ A := by
  rw [embedCopy_eq_prodMat, embedCopy_eq_prodMat, prodMat_mul, prodMat_mul]
  congr 1; funext c'
  by_cases h1 : c' = c₁
  · subst h1; simp [hne]
  · by_cases h2 : c' = c₂
    · subst h2; simp [h1]
    · simp [h1, h2]

lemma matExp_embedCopy {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m) (A : Op d q Λ) :
    matExp (embedCopy c A) = embedCopy c (matExp A) := by
  let φ : Op d q Λ →ₐ[ℂ] TensorOp m d q Λ :=
    { toFun := embedCopy c
      map_one' := embedCopy_one c
      map_mul' := embedCopy_mul c
      map_zero' := embedCopy_zero c
      map_add' := embedCopy_add c
      commutes' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          embedCopy_smul, embedCopy_one] }
  have hcont : Continuous φ := φ.toLinearMap.continuous_of_finiteDimensional
  letI : NormedAlgebra ℚ (Op d q Λ) := NormedAlgebra.restrictScalars ℚ ℂ (Op d q Λ)
  letI : NormedAlgebra ℚ (TensorOp m d q Λ) := NormedAlgebra.restrictScalars ℚ ℂ (TensorOp m d q Λ)
  let φℚ : Op d q Λ →ₐ[ℚ] TensorOp m d q Λ := φ.restrictScalars ℚ
  have hmap := NormedSpace.map_exp (𝔸 := Op d q Λ) (𝔹 := TensorOp m d q Λ) φℚ hcont A
  exact hmap.symm

lemma matExp_sum_embedCopy {m d q : ℕ} {Λ : Finset (Site d)} (A : Fin m → Op d q Λ) :
    matExp (∑ c : Fin m, embedCopy c (A c)) = prodMat (fun c => matExp (A c)) := by
  have hfin : ∀ s : Finset (Fin m),
      matExp (∑ c ∈ s, embedCopy c (A c)) =
        prodMat (fun c => if c ∈ s then matExp (A c) else 1) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty, Finset.notMem_empty, ↓reduceIte, prodMat_one]
      exact NormedSpace.exp_zero
    | cons a s ha ih =>
      rw [Finset.sum_cons]
      have hcomm : Commute (embedCopy a (A a)) (∑ c ∈ s, embedCopy c (A c)) := by
        change embedCopy a (A a) * (∑ c ∈ s, embedCopy c (A c)) =
          (∑ c ∈ s, embedCopy c (A c)) * embedCopy a (A a)
        rw [Matrix.mul_sum, Matrix.sum_mul]
        apply Finset.sum_congr rfl; intro c hc
        exact embedCopy_comm_of_ne (fun heq => ha (by rwa [heq])) (A a) (A c)
      have hexp : matExp (embedCopy a (A a) + ∑ c ∈ s, embedCopy c (A c)) =
          matExp (embedCopy a (A a)) * matExp (∑ c ∈ s, embedCopy c (A c)) := by
        letI : NormedAlgebra ℚ (TensorOp m d q Λ) :=
          NormedAlgebra.restrictScalars ℚ ℂ (TensorOp m d q Λ)
        exact NormedSpace.exp_add_of_commute (𝔸 := TensorOp m d q Λ) hcomm
      rw [hexp, matExp_embedCopy, ih, embedCopy_eq_prodMat, prodMat_mul]
      congr 1; funext c
      by_cases hca : c = a
      · subst hca; simp [ha]
      · simp [hca]
  simpa using hfin Finset.univ

lemma gibbsState_sum_embedCopy {m d q : ℕ} {Λ : Finset (Site d)} (D : Fin m → Op d q Λ) :
    gibbsState (∑ c : Fin m, embedCopy c (D c)) = prodMat (fun c => gibbsState (D c)) := by
  unfold gibbsState
  have hneg : -(∑ c : Fin m, embedCopy c (D c)) = ∑ c : Fin m, embedCopy c (-D c) := by
    rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro c _; rw [embedCopy_neg]
  rw [hneg, matExp_sum_embedCopy, prodMat_trace]
  ext u v
  simp only [prodMat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib]

lemma gibbsState_tensorHam {m d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ) :
    gibbsState (tensorHam (m := m) D) = tensorProdOp (m := m) (gibbsState D) :=
  gibbsState_sum_embedCopy (fun _ => D)

lemma sum_embedCopy_isHermitian {m d q : ℕ} {Λ : Finset (Site d)} {D : Fin m → Op d q Λ}
    (hD : ∀ c, (D c).IsHermitian) : (∑ c : Fin m, embedCopy c (D c)).IsHermitian := by
  change (∑ c : Fin m, embedCopy c (D c))ᴴ = _
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl; intro c _
  exact (embedCopy_isHermitian c (hD c)).eq

lemma tensorHam_isHermitian {m d q : ℕ} {Λ : Finset (Site d)} {D : Op d q Λ}
    (hD : D.IsHermitian) : (tensorHam (m := m) D).IsHermitian :=
  sum_embedCopy_isHermitian (fun _ => hD)

lemma gibbsPurif_eq_smul_matExp {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {D : Matrix n n ℂ} (hD : D.IsHermitian) :
    gibbsPurif D =
      ((Real.sqrt (Complex.re (matExp (-D)).trace))⁻¹ : ℂ) • matExp (-(1 / 2 : ℂ) • D) := by
  obtain ⟨Z, hZpos, hZeq, hσ_cfc⟩ := gibbsState_eq_cfc hD
  have hZre : Complex.re (matExp (-D)).trace = Z := by
    rw [hZeq, Complex.ofReal_re]
  rw [hZre]
  unfold gibbsPurif
  have h1 := cfc_gibbsState_eq_fromEig hD Z hσ_cfc Real.sqrt Real.continuous_sqrt.continuousOn
  rw [h1]
  have h2 := matExp_smul_eq_fromEig hD (-(1 / 2 : ℂ))
  rw [h2]
  unfold fromEig
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  have hdiag :
      (Matrix.diagonal fun i => (Real.sqrt (Z⁻¹ * Real.exp (-hD.eigenvalues i)) : ℂ)) =
      ((Real.sqrt Z)⁻¹ : ℂ) •
        Matrix.diagonal fun i => Complex.exp (-(1 / 2 : ℂ) * (hD.eigenvalues i : ℂ)) := by
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
      rw [Real.sqrt_mul (inv_nonneg.mpr hZpos.le), Real.sqrt_inv, ← Real.exp_half]
      have hexp : Complex.exp (-(1 / 2 : ℂ) * (hD.eigenvalues i : ℂ)) =
          (Real.exp (-hD.eigenvalues i / 2) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [hexp, Complex.ofReal_mul, Complex.ofReal_inv]
    · simp [Matrix.diagonal_apply_ne _ hij]
  rw [hdiag]

lemma gibbsPurif_sum_embedCopy {m d q : ℕ} {Λ : Finset (Site d)} {D : Fin m → Op d q Λ}
    (hD : ∀ c, (D c).IsHermitian) :
    gibbsPurif (∑ c : Fin m, embedCopy c (D c)) = prodMat (fun c => gibbsPurif (D c)) := by
  haveI : Nonempty (Config d q Λ) := ⟨fun _ => ⟨0, by positivity⟩⟩
  haveI : Nonempty (TensorConfig m d q Λ) := ⟨fun _ _ => ⟨0, by positivity⟩⟩
  have hDm := sum_embedCopy_isHermitian hD
  rw [gibbsPurif_eq_smul_matExp hDm]
  have hneg : -(∑ c : Fin m, embedCopy c (D c)) = ∑ c : Fin m, embedCopy c (-D c) := by
    rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro c _; rw [embedCopy_neg]
  have hhalf : -(1 / 2 : ℂ) • (∑ c : Fin m, embedCopy c (D c)) =
      ∑ c : Fin m, embedCopy c (-(1 / 2 : ℂ) • D c) := by
    rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intro c _; rw [embedCopy_smul]
  have htr_pos : ∀ c : Fin m, (matExp (-D c)).trace =
      ((Complex.re (matExp (-D c)).trace : ℝ) : ℂ) ∧ 0 < Complex.re (matExp (-D c)).trace := by
    intro c
    obtain ⟨htr, hpos⟩ := gibbsUnnorm_trace_pos (hD c)
    rw [matExp_neg_eq_gibbsUnnorm (hD c), htr, Complex.ofReal_re]
    exact ⟨rfl, hpos⟩
  have htr_prod : Complex.re (matExp (-(∑ c : Fin m, embedCopy c (D c)))).trace =
      ∏ c : Fin m, Complex.re (matExp (-D c)).trace := by
    rw [hneg, matExp_sum_embedCopy, prodMat_trace]
    have hEq : (∏ c : Fin m, (matExp (-D c)).trace) =
        ((∏ c : Fin m, Complex.re (matExp (-D c)).trace : ℝ) : ℂ) := by
      push_cast; apply Finset.prod_congr rfl; intro c _; exact (htr_pos c).1
    rw [hEq, Complex.ofReal_re]
  rw [htr_prod, hhalf, matExp_sum_embedCopy]
  have hsqrt_prod : Real.sqrt (∏ c : Fin m, Complex.re (matExp (-D c)).trace) =
      ∏ c : Fin m, Real.sqrt (Complex.re (matExp (-D c)).trace) := by
    have hgen : ∀ s : Finset (Fin m),
        Real.sqrt (∏ c ∈ s, Complex.re (matExp (-D c)).trace) =
          ∏ c ∈ s, Real.sqrt (Complex.re (matExp (-D c)).trace) := by
      intro s; induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.prod_cons, Real.sqrt_mul (htr_pos a).2.le, ih]
    exact hgen Finset.univ
  rw [hsqrt_prod]
  ext u v
  simp only [prodMat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  have hrhs : ∀ c : Fin m, gibbsPurif (D c) (u c) (v c) =
      ((Real.sqrt (Complex.re (matExp (-D c)).trace))⁻¹ : ℂ) *
        matExp (-(1 / 2 : ℂ) • D c) (u c) (v c) := fun c => by
    rw [gibbsPurif_eq_smul_matExp (hD c)]; rfl
  simp_rw [hrhs, Finset.prod_mul_distrib]
  congr 1
  push_cast
  rw [Finset.prod_inv_distrib]

lemma embedCopySuperOp_apply_prodMat {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m)
    (Φ : SuperOp d q Λ) (A : Fin m → Op d q Λ) :
    embedCopySuperOp c Φ (prodMat A) = prodMat (Function.update A c (Φ (A c))) := by
  ext u v
  simp only [embedCopySuperOp, LinearMap.coe_mk, AddHom.coe_mk, prodMat, Matrix.of_apply]
  have hslice : (Matrix.of fun a b =>
      ∏ c' : Fin m, A c' (Function.update u c a c') (Function.update v c b c')) =
      (∏ c' ∈ Finset.univ.erase c, A c' (u c') (v c')) • A c := by
    ext a b
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c)]
    simp only [Function.update_self]
    rw [mul_comm]
    congr 1
    apply Finset.prod_congr rfl; intro c' hc'
    have hne : c' ≠ c := (Finset.mem_erase.mp hc').1
    simp [Function.update_of_ne hne]
  rw [hslice, map_smul, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c)]
  simp only [Function.update_self]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl; intro c' hc'
  have hne : c' ≠ c := (Finset.mem_erase.mp hc').1
  simp [Function.update_of_ne hne]

lemma embedCopySuperOp_id {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m) :
    embedCopySuperOp (m := m) (d := d) (q := q) (Λ := Λ) c LinearMap.id = LinearMap.id := by
  ext M u v
  simp [embedCopySuperOp, Function.update_eq_self]

lemma embedCopySuperOp_comp {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m)
    (Φ Ψ : SuperOp d q Λ) :
    embedCopySuperOp c (Φ.comp Ψ) = (embedCopySuperOp c Φ).comp (embedCopySuperOp c Ψ) := by
  ext M u v
  simp only [embedCopySuperOp, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  have hinner : (Matrix.of fun a b =>
      (Ψ (Matrix.of fun a' b' =>
        M (Function.update (Function.update u c a) c a')
          (Function.update (Function.update v c b) c b')))
        (Function.update u c a c) (Function.update v c b c)) =
      Ψ (Matrix.of fun a' b' => M (Function.update u c a') (Function.update v c b')) := by
    ext a b; simp [Matrix.of_apply, Function.update_idem, Function.update_self]
  rw [hinner]

lemma embedCopySuperOp_add {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m)
    (Φ Ψ : SuperOp d q Λ) :
    embedCopySuperOp c (Φ + Ψ) = embedCopySuperOp c Φ + embedCopySuperOp c Ψ := by
  ext M u v; rfl

lemma embedCopySuperOp_sub {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m)
    (Φ Ψ : SuperOp d q Λ) :
    embedCopySuperOp c (Φ - Ψ) = embedCopySuperOp c Φ - embedCopySuperOp c Ψ := by
  ext M u v; rfl

lemma embedCopySuperOp_smul {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m)
    (r : ℂ) (Φ : SuperOp d q Λ) :
    embedCopySuperOp c (r • Φ) = r • embedCopySuperOp c Φ := by
  ext M u v; rfl

lemma embedCopySuperOp_sum {m d q : ℕ} {Λ : Finset (Site d)} {ι : Type*} (s : Finset ι)
    (c : Fin m) (Φ : ι → SuperOp d q Λ) :
    embedCopySuperOp c (∑ i ∈ s, Φ i) = ∑ i ∈ s, embedCopySuperOp c (Φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext M u v; simp [embedCopySuperOp]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, embedCopySuperOp_add, ih]

lemma embedCopySuperOp_comm_of_ne {m d q : ℕ} {Λ : Finset (Site d)} {c₁ c₂ : Fin m} (hne : c₁ ≠ c₂)
    (Φ Ψ : SuperOp d q Λ) :
    (embedCopySuperOp c₁ Φ).comp (embedCopySuperOp c₂ Ψ) =
      (embedCopySuperOp c₂ Ψ).comp (embedCopySuperOp c₁ Φ) := by
  -- Check on every matrix unit `prodMat (fun c => E_{a c, b c})`!
  have hunit : ∀ (a b : TensorConfig m d q Λ),
      let E : TensorOp m d q Λ := Matrix.of fun u v => if u = a ∧ v = b then 1 else 0
      (embedCopySuperOp c₁ Φ) ((embedCopySuperOp c₂ Ψ) E) =
        (embedCopySuperOp c₂ Ψ) ((embedCopySuperOp c₁ Φ) E) := by
    intro a b
    let Eu : Fin m → Op d q Λ := fun c => Matrix.of fun x y => if x = a c ∧ y = b c then 1 else 0
    have hE : (Matrix.of fun u v : TensorConfig m d q Λ => if u = a ∧ v = b then (1 : ℂ) else 0) =
        prodMat Eu := by
      ext u v
      simp only [prodMat, Eu, Matrix.of_apply]
      by_cases h : u = a ∧ v = b
      · rcases h with ⟨rfl, rfl⟩; simp
      · rw [if_neg h]
        have hex : ∃ c : Fin m, ¬ (u c = a c ∧ v c = b c) := by
          by_contra hall; push_neg at hall
          exact h ⟨funext fun c => (hall c).1, funext fun c => (hall c).2⟩
        obtain ⟨c, hc⟩ := hex
        exact (Finset.prod_eq_zero (Finset.mem_univ c) (if_neg hc)).symm
    change (embedCopySuperOp c₁ Φ) ((embedCopySuperOp c₂ Ψ) _) =
      (embedCopySuperOp c₂ Ψ) ((embedCopySuperOp c₁ Φ) _)
    rw [hE, embedCopySuperOp_apply_prodMat, embedCopySuperOp_apply_prodMat,
      embedCopySuperOp_apply_prodMat, embedCopySuperOp_apply_prodMat]
    congr 1; funext c
    by_cases h1 : c = c₁
    · subst h1; simp [hne, Function.update_of_ne hne]
    · by_cases h2 : c = c₂
      · subst h2; simp [h1, Ne.symm hne]
      · simp [h1, h2]
  ext M u v
  have hM : M = ∑ a : TensorConfig m d q Λ, ∑ b : TensorConfig m d q Λ,
      M a b • (Matrix.of fun u' v' => if u' = a ∧ v' = b then (1 : ℂ) else 0) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro a _ ha; apply Finset.sum_eq_zero; intro b _; simp [Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ i) h
  conv_lhs => rw [hM]
  conv_rhs => rw [hM]
  simp only [LinearMap.comp_apply, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [hunit a b]

lemma embedCopySuperOp_lrMul {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m)
    (A B : Op d q Λ) (M : TensorOp m d q Λ) :
    embedCopySuperOp c
      ({ toFun := fun Z => A * Z * B
         map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
         map_smul' := fun r X => by simp } : SuperOp d q Λ) M =
      embedCopy c A * M * embedCopy c B := by
  ext u v
  simp only [embedCopySuperOp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.mul_apply]
  have h1 : ∀ w : TensorConfig m d q Λ,
      (∑ x : TensorConfig m d q Λ, embedCopy c A u x * M x w) =
      ∑ a : Config d q Λ, A (u c) a * M (Function.update u c a) w := by
    intro w
    simp only [embedCopy, Matrix.of_apply]
    have hite : ∀ x : TensorConfig m d q Λ,
        (if ∀ c' : Fin m, c' ≠ c → u c' = x c' then A (u c) (x c) else 0) * M x w =
        if ∀ c' : Fin m, c' ≠ c → u c' = x c' then A (u c) (x c) * M x w else 0 := fun x => by
      split_ifs <;> simp
    simp_rw [hite, ← Finset.sum_filter]
    refine Finset.sum_nbij (fun x => x c) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro x hx y hy hxy
      funext c'; by_cases hc : c' = c
      · subst hc; exact hxy
      · exact ((Finset.mem_filter.mp hx).2 c' hc).symm.trans ((Finset.mem_filter.mp hy).2 c' hc)
    · intro a _
      refine ⟨Function.update u c a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c' hne => ?_⟩, ?_⟩
      · simp [Function.update_of_ne hne]
      · simp
    · intro x hx
      have hupd : Function.update u c (x c) = x := by
        funext c'; by_cases hc : c' = c
        · subst hc; simp
        · simp [Function.update_of_ne hc, (Finset.mem_filter.mp hx).2 c' hc]
      rw [hupd]
  have h2 : (∑ w : TensorConfig m d q Λ, (embedCopy c A * M) u w * embedCopy c B w v) =
      ∑ b : Config d q Λ,
        (∑ a : Config d q Λ, A (u c) a * M (Function.update u c a) (Function.update v c b)) * B b (v c) := by
    have hstep : ∀ w : TensorConfig m d q Λ, (embedCopy c A * M) u w * embedCopy c B w v =
        if ∀ c' : Fin m, c' ≠ c → w c' = v c' then
          (∑ a : Config d q Λ, A (u c) a * M (Function.update u c a) w) * B (w c) (v c)
        else 0 := fun w => by
      rw [Matrix.mul_apply, h1 w]
      simp only [embedCopy, Matrix.of_apply]
      split_ifs <;> simp
    simp_rw [hstep, ← Finset.sum_filter]
    refine Finset.sum_nbij (fun w => w c) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro w₁ hw₁ w₂ hw₂ hEq
      funext c'; by_cases hc : c' = c
      · subst hc; exact hEq
      · exact ((Finset.mem_filter.mp hw₁).2 c' hc).trans ((Finset.mem_filter.mp hw₂).2 c' hc).symm
    · intro b _
      refine ⟨Function.update v c b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c' hne => ?_⟩, ?_⟩
      · simp [Function.update_of_ne hne]
      · simp
    · intro w hw
      have hupd : Function.update v c (w c) = w := by
        funext c'; by_cases hc : c' = c
        · subst hc; simp
        · simp [Function.update_of_ne hc, (Finset.mem_filter.mp hw).2 c' hc]
      rw [hupd]
  exact h2.symm

lemma embedCopySuperOp_isDoubledUnitary {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m)
    {U : SuperOp d q Λ} (hU : IsDoubledUnitary U) :
    IsDoubledUnitary (embedCopySuperOp c U) := by
  intro X Y
  unfold hsInner
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    embedCopySuperOp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  -- Partition `TensorConfig m d q Λ` into `(u c, u_rest)`!
  let Rest := { c' : Fin m // c' ≠ c } → Config d q Λ
  let merge (a : Config d q Λ) (r : Rest) : TensorConfig m d q Λ :=
    fun c' => if h : c' = c then a else r ⟨c', h⟩
  let e : Config d q Λ × Rest ≃ TensorConfig m d q Λ :=
    { toFun := fun p => merge p.1 p.2
      invFun := fun f => (f c, fun c' => f c'.1)
      left_inv := fun ⟨a, r⟩ => by
        apply Prod.ext
        · simp [merge]
        · funext c' x; simp [merge, c'.2]
      right_inv := fun f => by
        funext c'; dsimp only [merge]; split_ifs with h
        · subst h; rfl
        · rfl }
  have hupd : ∀ (a a' : Config d q Λ) (r : Rest),
      Function.update (merge a r) c a' = merge a' r := fun a a' r => by
    funext c'; dsimp only [merge]; by_cases h : c' = c
    · subst h; simp
    · simp [Function.update_of_ne h, h]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
  conv_rhs => rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl; intro r₂ _
  have hinner : ∀ (f : Config d q Λ → TensorConfig m d q Λ → ℂ),
      ∑ a : Config d q Λ, ∑ w : TensorConfig m d q Λ, f a w =
      ∑ r₁ : Rest, ∑ a : Config d q Λ, ∑ b : Config d q Λ, f a (merge b r₁) := by
    intro f
    have h1 : ∀ a : Config d q Λ, ∑ w : TensorConfig m d q Λ, f a w =
        ∑ r₁ : Rest, ∑ b : Config d q Λ, f a (merge b r₁) := fun a => by
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]; rfl
    simp_rw [h1]; exact Finset.sum_comm
  rw [hinner, hinner]
  apply Finset.sum_congr rfl; intro r₁ _
  let Xr : Op d q Λ := Matrix.of fun b a => X (merge b r₁) (merge a r₂)
  let Yr : Op d q Λ := Matrix.of fun b a => Y (merge b r₁) (merge a r₂)
  have hEq : hsInner (U Xr) (U Yr) = hsInner Xr Yr := hU Xr Yr
  unfold hsInner at hEq
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply] at hEq
  have hL : (∑ a : Config d q Λ, ∑ b : Config d q Λ,
      star ((U (Matrix.of fun u' v' => X (Function.update (merge b r₁) c u') (Function.update (merge a r₂) c v')))
          (merge b r₁ c) (merge a r₂ c)) *
      (U (Matrix.of fun u' v' => Y (Function.update (merge b r₁) c u') (Function.update (merge a r₂) c v')))
          (merge b r₁ c) (merge a r₂ c)) =
      ∑ a : Config d q Λ, ∑ b : Config d q Λ, star ((U Xr) b a) * (U Yr) b a := by
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    have hXeq : (Matrix.of fun u' v' => X (Function.update (merge b r₁) c u') (Function.update (merge a r₂) c v')) = Xr := by
      ext u' v'; simp [Xr, hupd]
    have hYeq : (Matrix.of fun u' v' => Y (Function.update (merge b r₁) c u') (Function.update (merge a r₂) c v')) = Yr := by
      ext u' v'; simp [Yr, hupd]
    have hmc1 : merge b r₁ c = b := by simp [merge]
    have hmc2 : merge a r₂ c = a := by simp [merge]
    rw [hXeq, hYeq, hmc1, hmc2]
  exact hL.trans hEq

lemma embedCopySuperOp_preservesHermitian {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m)
    {Φ : SuperOp d q Λ} (hΦ : PreservesHermitian Φ) :
    PreservesHermitian (embedCopySuperOp c Φ) := by
  intro M
  ext u v
  have hslice : (Matrix.of fun a b => Mᴴ (Function.update u c a) (Function.update v c b)) =
      (Matrix.of fun a b => M (Function.update v c a) (Function.update u c b))ᴴ := by
    ext a b; simp [Matrix.conjTranspose_apply]
  change (Φ (Matrix.of fun a b => Mᴴ (Function.update u c a) (Function.update v c b))) (u c) (v c) =
    star ((Φ (Matrix.of fun a b => M (Function.update v c a) (Function.update u c b))) (v c) (u c))
  rw [hslice, hΦ, Matrix.conjTranspose_apply]

lemma alphaConj_embedCopy {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m)
    (D : Op d q Λ) (w : ℂ) (A : Op d q Λ) :
    alphaConj (tensorHam (m := m) D) w (embedCopy c A) = embedCopy c (alphaConj D w A) := by
  unfold alphaConj tensorHam
  have h1 : w • (∑ c' : Fin m, embedCopy c' D) = ∑ c' : Fin m, embedCopy c' (w • D) := by
    rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intro c' _; rw [embedCopy_smul]
  have h2 : (-w) • (∑ c' : Fin m, embedCopy c' D) = ∑ c' : Fin m, embedCopy c' ((-w) • D) := by
    rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intro c' _; rw [embedCopy_smul]
  rw [h1, h2, matExp_sum_embedCopy, matExp_sum_embedCopy, embedCopy_eq_prodMat,
    prodMat_mul, prodMat_mul, embedCopy_eq_prodMat]
  congr 1; funext c'
  by_cases h : c' = c
  · subst h; simp
  · simp only [Function.update_of_ne h, Matrix.mul_one]
    have hcomm : Commute (w • D) ((-w) • D) := by
      change (w • D) * ((-w) • D) = ((-w) • D) * (w • D); simp
    letI : NormedAlgebra ℚ (Op d q Λ) := NormedAlgebra.restrictScalars ℚ ℂ (Op d q Λ)
    have hadd : matExp (w • D) * matExp ((-w) • D) = matExp (w • D + (-w) • D) :=
      (NormedSpace.exp_add_of_commute (𝔸 := Op d q Λ) hcomm).symm
    rw [hadd, show w • D + (-w) • D = 0 by simp, matExp, NormedSpace.exp_zero]

lemma adFunc_ckgFilter_tensorHam_embedCopy {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m)
    {D : Op d q Λ} (hD : D.IsHermitian) (u : Op d q Λ) (z : ℝ) :
    adFunc (tensorHam (m := m) D) (fun k => ckgFilter ckgFilterConst k z) (embedCopy c u) =
      embedCopy c (adFunc D (fun k => ckgFilter ckgFilterConst k z) u) := by
  have hDm : (tensorHam (m := m) D).IsHermitian := tensorHam_isHermitian hD
  have h1 := alphaConj_adFunc_ckgFilter_eq_integral hDm (embedCopy c u) 0 z
  have h2 := alphaConj_adFunc_ckgFilter_eq_integral hD u 0 z
  simp only [Complex.ofReal_zero, mul_zero, alphaConj_zero_time, add_zero] at h1 h2
  rw [h1, h2, embedCopy_smul]
  congr 1
  let embCLM : Op d q Λ →L[ℂ] TensorOp m d q Λ :=
    ({ toFun := embedCopy c
       map_add' := embedCopy_add c
       map_smul' := embedCopy_smul c } : Op d q Λ →ₗ[ℂ] TensorOp m d q Λ).toContinuousLinearMap
  have hint := ckgFilter_integrable_time hD u 0 z
  simp only [add_zero] at hint
  have hcomm := embCLM.integral_comp_comm hint
  change ∫ t : ℝ, (Complex.exp (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ))) •
      alphaConj (tensorHam (m := m) D) (Complex.I * (t : ℂ)) (embedCopy c u) =
    embCLM (∫ t : ℝ, (Complex.exp (-((t : ℂ) ^ 2) - Complex.I * (z : ℂ) * (t : ℂ))) •
      alphaConj D (Complex.I * (t : ℂ)) u)
  rw [← hcomm]
  apply MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  change _ = embedCopy c _
  rw [embedCopy_smul, alphaConj_embedCopy]

lemma ckgJumpHeisMap_tensorHam_embedCopy {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m)
    {D : Op d q Λ} (hD : D.IsHermitian) (u : Op d q Λ) (O : TensorOp m d q Λ) :
    ckgJumpHeisMap (tensorHam (m := m) D) (embedCopy c u) O =
      embedCopySuperOp c (ckgJumpHeisMap D u) O := by
  have hDm : (tensorHam (m := m) D).IsHermitian := tensorHam_isHermitian hD
  have hgamma_int : MeasureTheory.Integrable ckgGamma := by
    unfold ckgGamma
    have h1 : (fun z : ℝ => Real.exp (-(z + 1) ^ 2 / 2)) =
        fun z : ℝ => Real.exp (-(1 / 2 : ℝ) * (z - (-1)) ^ 2) := by funext z; congr 1; ring
    rw [h1]
    exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right (-1)
  have hint_gen : ∀ {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ)
      (hM : M.IsHermitian) (v X : Matrix n n ℂ),
      MeasureTheory.Integrable (fun z : ℝ => (ckgGamma z : ℂ) •
        ((adFunc M (fun k => ckgFilter ckgFilterConst k z) v)ᴴ * X *
          adFunc M (fun k => ckgFilter ckgFilterConst k z) v)) := by
    intro n _ _ M hM v X
    have hJz_cont : Continuous (fun z : ℝ => adFunc M (fun k => ckgFilter ckgFilterConst k z) v) := by
      unfold adFunc; simp only [hM, ↓reduceDIte]
      have hMat : Continuous (fun z : ℝ => Matrix.of fun i j =>
          (ckgFilter ckgFilterConst (hM.eigenvalues i - hM.eigenvalues j) z : ℂ) *
          ((hM.eigenvectorUnitary : Matrix n n ℂ)ᴴ * v * (hM.eigenvectorUnitary : Matrix n n ℂ)) i j) := by
        refine continuous_matrix fun i j => ?_; unfold ckgFilter; fun_prop
      exact (continuous_const.mul hMat).mul continuous_const
    have hcont : Continuous (fun z : ℝ => (ckgGamma z : ℂ) •
        ((adFunc M (fun k => ckgFilter ckgFilterConst k z) v)ᴴ * X *
          adFunc M (fun k => ckgFilter ckgFilterConst k z) v)) := by
      have hg : Continuous (fun z : ℝ => (ckgGamma z : ℂ)) := by unfold ckgGamma; fun_prop
      have hstar : Continuous (fun z : ℝ => (adFunc M (fun k => ckgFilter ckgFilterConst k z) v)ᴴ) := by
        simpa [Matrix.star_eq_conjTranspose] using hJz_cont.star
      exact hg.smul ((hstar.mul continuous_const).mul hJz_cont)
    refine (hgamma_int.mul_const ((ckgFilterConst * opNorm v) ^ 2 * opNorm X)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ckgGamma_pos z)]
    apply mul_le_mul_of_nonneg_left _ (ckgGamma_pos z).le
    have hJnorm : opNorm (adFunc M (fun k => ckgFilter ckgFilterConst k z) v) ≤
        ckgFilterConst * opNorm v := by
      simpa [alphaConj_zero_time] using opNorm_alphaConj_ckgFilter_le hM v 0 z
    calc opNorm _ ≤ (opNorm (adFunc M (fun k => ckgFilter ckgFilterConst k z) v)ᴴ * opNorm X) *
            opNorm (adFunc M (fun k => ckgFilter ckgFilterConst k z) v) :=
          le_trans (opNorm_mul_le _ _)
            (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _))
      _ = opNorm (adFunc M (fun k => ckgFilter ckgFilterConst k z) v) *
          opNorm (adFunc M (fun k => ckgFilter ckgFilterConst k z) v) * opNorm X := by
          rw [opNorm_conjTranspose]; ring
      _ ≤ (ckgFilterConst * opNorm v) * (ckgFilterConst * opNorm v) * opNorm X :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hJnorm hJnorm (opNorm_nonneg _)
              (mul_nonneg ckgFilterConst_pos.le (opNorm_nonneg _)))
            (opNorm_nonneg X)
      _ = (ckgFilterConst * opNorm v) ^ 2 * opNorm X := by ring
  rw [ckgJumpHeisMap_eq_integral hDm]
  ext i j
  let slice : Op d q Λ := Matrix.of fun a b => O (Function.update i c a) (Function.update j c b)
  change (∫ z : ℝ, (ckgGamma z : ℂ) •
      ((adFunc (tensorHam (m := m) D) (fun k => ckgFilter ckgFilterConst k z) (embedCopy c u))ᴴ * O *
        adFunc (tensorHam (m := m) D) (fun k => ckgFilter ckgFilterConst k z) (embedCopy c u))) i j =
    (ckgJumpHeisMap D u slice) (i c) (j c)
  rw [ckgJumpHeisMap_eq_integral hD]
  let evalTensor : TensorOp m d q Λ →L[ℂ] ℂ :=
    ({ toFun := fun M => M i j
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : TensorOp m d q Λ →ₗ[ℂ] ℂ).toContinuousLinearMap
  let evalOp : Op d q Λ →L[ℂ] ℂ :=
    ({ toFun := fun M => M (i c) (j c)
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Op d q Λ →ₗ[ℂ] ℂ).toContinuousLinearMap
  have h1 := evalTensor.integral_comp_comm (hint_gen (tensorHam (m := m) D) hDm (embedCopy c u) O)
  have h2 := evalOp.integral_comp_comm (hint_gen D hD u slice)
  change evalTensor _ = evalOp _
  rw [← h1, ← h2]
  apply MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  change ((ckgGamma z : ℂ) •
      ((adFunc (tensorHam (m := m) D) (fun k => ckgFilter ckgFilterConst k z) (embedCopy c u))ᴴ * O *
        adFunc (tensorHam (m := m) D) (fun k => ckgFilter ckgFilterConst k z) (embedCopy c u))) i j =
    ((ckgGamma z : ℂ) •
      ((adFunc D (fun k => ckgFilter ckgFilterConst k z) u)ᴴ * slice *
        adFunc D (fun k => ckgFilter ckgFilterConst k z) u)) (i c) (j c)
  rw [adFunc_ckgFilter_tensorHam_embedCopy c hD u z, embedCopy_conjTranspose]
  set J := adFunc D (fun k => ckgFilter ckgFilterConst k z) u
  have hlr := congrFun (congrFun (embedCopySuperOp_lrMul c Jᴴ J O).symm i) j
  simp only [Matrix.smul_apply, smul_eq_mul]
  congr 1

lemma ckgR_op_tensorHam_embedCopy {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m)
    {D : Op d q Λ} (hD : D.IsHermitian) (u : Op d q Λ) :
    ckgR_op (tensorHam (m := m) D) (embedCopy c u) = embedCopy c (ckgR_op D u) := by
  unfold ckgR_op
  rw [ckgJumpHeisMap_tensorHam_embedCopy c hD u 1, ← prodMat_one, embedCopySuperOp_apply_prodMat,
    embedCopy_eq_prodMat]

lemma ckgHc_op_tensorHam_embedCopy (FA : ClassicalFourierInputs)
    {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m)
    {D : Op d q Λ} (hD : D.IsHermitian) (u : Op d q Λ) :
    ckgHc_op (tensorHam (m := m) D) (embedCopy c u) = embedCopy c (ckgHc_op D u) := by
  have hDm : (tensorHam (m := m) D).IsHermitian := tensorHam_isHermitian hD
  unfold ckgHc_op
  rw [ckgR_op_tensorHam_embedCopy c hD u, adFunc_tanh_eq_integral FA hDm, adFunc_tanh_eq_integral FA hD]
  let embCLM : Op d q Λ →L[ℂ] TensorOp m d q Λ :=
    ({ toFun := embedCopy c
       map_add' := embedCopy_add c
       map_smul' := embedCopy_smul c } : Op d q Λ →ₗ[ℂ] TensorOp m d q Λ).toContinuousLinearMap
  have hint := ckgHc_integrable_time hD (ckgR_op D u)
  have hcomm := embCLM.integral_comp_comm hint
  change _ = embCLM (∫ t in Set.Ioi (0 : ℝ), _)
  rw [← hcomm]
  apply MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  change _ = embedCopy c _
  rw [embedCopy_smul, embedCopy_sub, alphaConj_embedCopy, alphaConj_embedCopy]

lemma ckgLHeisCoupling_tensorHam_embedCopy (FA : ClassicalFourierInputs)
    {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m)
    {D : Op d q Λ} (hD : D.IsHermitian) (u : Op d q Λ) (O : TensorOp m d q Λ) :
    ckgLHeisCoupling (tensorHam (m := m) D) (embedCopy c u) O =
      embedCopySuperOp c (ckgLHeisCoupling D u) O := by
  unfold ckgLHeisCoupling
  simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
    embedCopySuperOp_add, ckgHc_op_tensorHam_embedCopy FA c hD u,
    ckgR_op_tensorHam_embedCopy c hD u, ckgJumpHeisMap_tensorHam_embedCopy c hD u]
  congr 1
  · congr 1
    have hL := embedCopySuperOp_lrMul c (ckgHc_op D u) 1 O
    have hR := embedCopySuperOp_lrMul c 1 (ckgHc_op D u) O
    simp only [embedCopy_one, Matrix.mul_one, Matrix.one_mul] at hL hR
    ext i j
    simp only [embedCopySuperOp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.of_apply, smul_eq_mul]
    congr 1
    have hLij := congrFun (congrFun hL i) j
    have hRij := congrFun (congrFun hR i) j
    simp only [embedCopySuperOp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      Matrix.mul_one, Matrix.one_mul] at hLij hRij
    rw [hLij, hRij]
  · have hL := embedCopySuperOp_lrMul c (ckgR_op D u) 1 O
    have hR := embedCopySuperOp_lrMul c 1 (ckgR_op D u) O
    simp only [embedCopy_one, Matrix.mul_one, Matrix.one_mul] at hL hR
    ext i j
    simp only [embedCopySuperOp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply,
      Matrix.add_apply, Matrix.of_apply, smul_eq_mul]
    congr 1
    have hLij := congrFun (congrFun hL i) j
    have hRij := congrFun (congrFun hR i) j
    simp only [embedCopySuperOp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      Matrix.mul_one, Matrix.one_mul] at hLij hRij
    rw [hLij, hRij]

lemma trace_embedCopySuperOp_dual {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m)
    {Φ Ψ : SuperOp d q Λ} (hdual : ∀ X Y : Op d q Λ, (Φ X * Y).trace = (X * Ψ Y).trace)
    (ρ O : TensorOp m d q Λ) :
    (embedCopySuperOp c Φ ρ * O).trace = (ρ * embedCopySuperOp c Ψ O).trace := by
  let Rest := { c' : Fin m // c' ≠ c } → Config d q Λ
  let merge (a : Config d q Λ) (r : Rest) : TensorConfig m d q Λ :=
    fun c' => if h : c' = c then a else r ⟨c', h⟩
  let e : Config d q Λ × Rest ≃ TensorConfig m d q Λ :=
    { toFun := fun p => merge p.1 p.2
      invFun := fun f => (f c, fun c' => f c'.1)
      left_inv := fun ⟨a, r⟩ => by
        apply Prod.ext
        · simp [merge]
        · funext c' x; simp [merge, c'.2]
      right_inv := fun f => by
        funext c'; dsimp only [merge]; split_ifs with h
        · subst h; rfl
        · rfl }
  have hupd : ∀ (a a' : Config d q Λ) (r : Rest),
      Function.update (merge a r) c a' = merge a' r := fun a a' r => by
    funext c'; dsimp only [merge]; by_cases h : c' = c
    · subst h; simp
    · simp [Function.update_of_ne h, h]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, embedCopySuperOp, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.of_apply]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
  conv_rhs => rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl; intro r₁ _
  have hinner : ∀ (f : Config d q Λ → TensorConfig m d q Λ → ℂ),
      ∑ a : Config d q Λ, ∑ w : TensorConfig m d q Λ, f a w =
      ∑ r₂ : Rest, ∑ a : Config d q Λ, ∑ b : Config d q Λ, f a (merge b r₂) := by
    intro f
    have h1 : ∀ a : Config d q Λ, ∑ w : TensorConfig m d q Λ, f a w =
        ∑ r₂ : Rest, ∑ b : Config d q Λ, f a (merge b r₂) := fun a => by
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]; rfl
    simp_rw [h1]; exact Finset.sum_comm
  rw [hinner, hinner]
  apply Finset.sum_congr rfl; intro r₂ _
  let Xr : Op d q Λ := Matrix.of fun a b => ρ (merge a r₁) (merge b r₂)
  let Yr : Op d q Λ := Matrix.of fun b a => O (merge b r₂) (merge a r₁)
  have hd := hdual Xr Yr
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply] at hd
  have hL : (∑ a : Config d q Λ, ∑ b : Config d q Λ,
      (Φ (Matrix.of fun u' v' => ρ (Function.update (merge a r₁) c u') (Function.update (merge b r₂) c v')))
        (merge a r₁ c) (merge b r₂ c) * O (merge b r₂) (merge a r₁)) =
      ∑ a : Config d q Λ, ∑ b : Config d q Λ, (Φ Xr) a b * Yr b a := by
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    have hXeq : (Matrix.of fun u' v' => ρ (Function.update (merge a r₁) c u') (Function.update (merge b r₂) c v')) = Xr := by
      ext u' v'; simp [Xr, hupd]
    simp [hXeq, Yr, merge]
  have hR : (∑ a : Config d q Λ, ∑ b : Config d q Λ,
      ρ (merge a r₁) (merge b r₂) *
      (Ψ (Matrix.of fun u' v' => O (Function.update (merge b r₂) c u') (Function.update (merge a r₁) c v')))
        (merge b r₂ c) (merge a r₁ c)) =
      ∑ a : Config d q Λ, ∑ b : Config d q Λ, Xr a b * (Ψ Yr) b a := by
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    have hYeq : (Matrix.of fun u' v' => O (Function.update (merge b r₂) c u') (Function.update (merge a r₁) c v')) = Yr := by
      ext u' v'; simp [Yr, hupd]
    simp [hYeq, Xr, merge]
  dsimp only [e, Equiv.coe_fn_mk]
  rw [hL, hR]; exact hd

lemma ckgLStarCoupling_tensorHam_embedCopy (FA : ClassicalFourierInputs)
    {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m)
    {D : Op d q Λ} (hD : D.IsHermitian) (u : Op d q Λ) (ρ : TensorOp m d q Λ) :
    ckgLStarCoupling (tensorHam (m := m) D) (embedCopy c u) ρ =
      embedCopySuperOp c (ckgLStarCoupling D u) ρ := by
  have hDm : (tensorHam (m := m) D).IsHermitian := tensorHam_isHermitian hD
  have htr : ∀ O : TensorOp m d q Λ,
      (ckgLStarCoupling (tensorHam (m := m) D) (embedCopy c u) ρ * O).trace =
        (embedCopySuperOp c (ckgLStarCoupling D u) ρ * O).trace := fun O => by
    rw [← trace_mul_ckgLHeisCoupling_eq hDm, ckgLHeisCoupling_tensorHam_embedCopy FA c hD u O]
    exact (trace_embedCopySuperOp_dual c
      (fun X Y => (trace_mul_ckgLHeisCoupling_eq hD u X Y).symm) ρ O).symm
  let Δ := ckgLStarCoupling (tensorHam (m := m) D) (embedCopy c u) ρ -
    embedCopySuperOp c (ckgLStarCoupling D u) ρ
  have h0 : (Δ * Δᴴ).trace = 0 := by
    dsimp only [Δ]; rw [Matrix.sub_mul, Matrix.trace_sub, htr Δᴴ, sub_self]
  have h0' : (Δᴴ * Δ).trace = 0 := by rw [Matrix.trace_mul_comm]; exact h0
  have hnsq : (hsNorm Δ) ^ 2 = 0 := by rw [hsNorm_sq, h0', Complex.zero_re]
  exact sub_eq_zero.mp (hsNorm_eq_zero_iff_mat.mp (sq_eq_zero_iff.mp hnsq))

lemma tensorLStar_eq_sum_embedCopySuperOp (FA : ClassicalFourierInputs)
    {m d q : ℕ} {Λ : Finset (Site d)} {D : Op d q Λ} (hD : D.IsHermitian) :
    tensorLStar (m := m) D = ∑ c : Fin m, embedCopySuperOp c (ckgLStar D) := by
  ext ρ
  unfold tensorLStar ckgLStar ckgLStarSite
  simp only [LinearMap.sum_apply, embedCopySuperOp_sum]
  change (∑ c : Fin m, ∑ x ∈ Λ.attach, ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
      ckgLStarCoupling (tensorHam (m := m) D) (embedCopy c (onSitePauli x.2 u)) ρ) _ _ =
    (∑ c : Fin m, ∑ x ∈ Λ.attach, ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
      embedCopySuperOp c (ckgLStarCoupling D (onSitePauli x.2 u)) ρ) _ _
  have hmat : (∑ c : Fin m, ∑ x ∈ Λ.attach, ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
      ckgLStarCoupling (tensorHam (m := m) D) (embedCopy c (onSitePauli x.2 u)) ρ) =
    ∑ c : Fin m, ∑ x ∈ Λ.attach, ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
      embedCopySuperOp c (ckgLStarCoupling D (onSitePauli x.2 u)) ρ := by
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro u _
    exact ckgLStarCoupling_tensorHam_embedCopy FA c hD (onSitePauli x.2 u) ρ
  rw [hmat]

/-- Tensor-power Schrödinger evolution acts as the tensor product of single-copy evolutions
on product matrices `prodMat A`. -/
theorem tensorEvolveState_prodMat (FA : ClassicalFourierInputs)
    {m d q : ℕ} {Λ : Finset (Site d)} {D : Op d q Λ} (hD : D.IsHermitian)
    (t : ℝ) (A : Fin m → Op d q Λ) :
    tensorEvolveState (m := m) D t (prodMat A) =
      prodMat (fun c => evolveState D t (A c)) := by
  have hL : tensorLStar (m := m) D = ∑ c : Fin m, embedCopySuperOp c (ckgLStar D) :=
    tensorLStar_eq_sum_embedCopySuperOp FA hD
  let g : ℝ → TensorOp m d q Λ := fun s => prodMat (fun c => evolveState D s (A c))
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (tensorLStar (m := m) D (g s)) s := by
    intro s
    have hcoord : ∀ (u v : TensorConfig m d q Λ),
        HasDerivAt (fun r : ℝ => g r u v) ((tensorLStar (m := m) D (g s)) u v) s := by
      intro u v
      have hfactor : ∀ c : Fin m,
          HasDerivAt (fun r : ℝ => evolveState D r (A c) (u c) (v c))
            ((ckgLStar D (evolveState D s (A c))) (u c) (v c)) s := fun c => by
        let evalUV : Op d q Λ →L[ℂ] ℂ :=
          ({ toFun := fun M => M (u c) (v c)
             map_add' := fun _ _ => rfl
             map_smul' := fun _ _ => rfl } : Op d q Λ →ₗ[ℂ] ℂ).toContinuousLinearMap
        exact (evalUV.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
          (expSuperOp_hasDerivAt (ckgLStar D) s (A c))
      have hprod : HasDerivAt (fun r : ℝ => g r u v)
          (∑ c : Fin m, (∏ c' ∈ Finset.univ.erase c, evolveState D s (A c') (u c') (v c')) *
            ((ckgLStar D (evolveState D s (A c))) (u c) (v c))) s := by
        have hp := HasDerivAt.finsetProd (u := (Finset.univ : Finset (Fin m)))
          (fun c _ => hfactor c)
        refine hp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
        change g r u v = (∏ c : Fin m, fun r' : ℝ => evolveState D r' (A c) (u c) (v c)) r
        simp [g, prodMat, Finset.prod_apply]
      refine hprod.congr_deriv ?_
      rw [hL]
      simp only [LinearMap.sum_apply, Matrix.sum_apply]
      apply Finset.sum_congr rfl; intro c _
      dsimp only [g]
      rw [embedCopySuperOp_apply_prodMat]
      simp only [prodMat, Matrix.of_apply]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c), Function.update_self, mul_comm]
      congr 1
      apply Finset.prod_congr rfl; intro c' hc'
      rw [Function.update_of_ne (Finset.mem_erase.mp hc').1]
    -- Assemble matrix-valued `HasDerivAt` from entrywise `HasDerivAt`
    let matUnit : TensorConfig m d q Λ → TensorConfig m d q Λ → TensorOp m d q Λ :=
      fun u v => Matrix.of fun a b => if a = u ∧ b = v then 1 else 0
    have hsum_eq : ∀ r : ℝ, g r = ∑ u : TensorConfig m d q Λ, ∑ v : TensorConfig m d q Λ,
        (g r u v) • matUnit u v := fun r => by
      ext a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matUnit, Matrix.of_apply]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro v _ hv; simp [Ne.symm hv]
        · intro h; exact absurd (Finset.mem_univ b) h
      · intro u _ hu; apply Finset.sum_eq_zero; intro v _; simp [Ne.symm hu]
      · intro h; exact absurd (Finset.mem_univ a) h
    have hsum_deriv : HasDerivAt
        (fun r : ℝ => ∑ u : TensorConfig m d q Λ, ∑ v : TensorConfig m d q Λ,
          (g r u v) • matUnit u v)
        (∑ u : TensorConfig m d q Λ, ∑ v : TensorConfig m d q Λ,
          ((tensorLStar (m := m) D (g s)) u v) • matUnit u v) s := by
      apply HasDerivAt.fun_sum; intro u _
      apply HasDerivAt.fun_sum; intro v _
      exact (hcoord u v).smul_const (matUnit u v)
    have hrhs_eq : (∑ u : TensorConfig m d q Λ, ∑ v : TensorConfig m d q Λ,
        ((tensorLStar (m := m) D (g s)) u v) • matUnit u v) = tensorLStar (m := m) D (g s) := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matUnit, Matrix.of_apply]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro v _ hv; simp [Ne.symm hv]
        · intro h; exact absurd (Finset.mem_univ b) h
      · intro u _ hu; apply Finset.sum_eq_zero; intro v _; simp [Ne.symm hu]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hrhs_eq] at hsum_deriv
    exact hsum_deriv.congr_of_eventuallyEq (Filter.Eventually.of_forall hsum_eq)
  -- Differentiate `h(s) = expSuperOp (tensorLStar D) (t - s) (g s)` via matrix-unit basis!
  let matUnit : TensorConfig m d q Λ → TensorConfig m d q Λ → TensorOp m d q Λ :=
    fun u v => Matrix.of fun a b => if a = u ∧ b = v then 1 else 0
  have hdecomp : ∀ M : TensorOp m d q Λ,
      M = ∑ u : TensorConfig m d q Λ, ∑ v : TensorConfig m d q Λ, (M u v) • matUnit u v := fun M => by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matUnit, Matrix.of_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro v _ hv; simp [Ne.symm hv]
      · intro h; exact absurd (Finset.mem_univ b) h
    · intro u _ hu; apply Finset.sum_eq_zero; intro v _; simp [Ne.symm hu]
    · intro h; exact absurd (Finset.mem_univ a) h
  let h : ℝ → TensorOp m d q Λ := fun s => expSuperOp (tensorLStar (m := m) D) (t - s) (g s)
  have hh_deriv : ∀ s : ℝ, HasDerivAt h 0 s := by
    intro s
    have hcoord : ∀ (u v : TensorConfig m d q Λ),
        HasDerivAt (fun r : ℝ => g r u v) ((tensorLStar (m := m) D (g s)) u v) s := fun u v => by
      let evalUV : TensorOp m d q Λ →L[ℂ] ℂ :=
        ({ toFun := fun M => M u v
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl } : TensorOp m d q Λ →ₗ[ℂ] ℂ).toContinuousLinearMap
      exact (evalUV.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hg_deriv s)
    have hexp_sub : ∀ (u v : TensorConfig m d q Λ),
        HasDerivAt (fun r : ℝ => expSuperOp (tensorLStar (m := m) D) (t - r) (matUnit u v))
          (-(tensorLStar (m := m) D (expSuperOp (tensorLStar (m := m) D) (t - s) (matUnit u v)))) s := by
      intro u v
      have hC := expSuperOp_hasDerivAt_sub_complex (tensorLStar (m := m) D) (t : ℂ) (s : ℂ) (matUnit u v)
      have hR := hasDerivAt_complex_to_real hC
      have hts : ((t : ℂ) - (s : ℂ)) = ((t - s : ℝ) : ℂ) := by push_cast; rfl
      rw [hts] at hR
      refine hR.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
      have htr : ((t : ℂ) - (r : ℂ)) = ((t - r : ℝ) : ℂ) := by push_cast; rfl
      dsimp only; rw [htr]; rfl
    have hsum_d : HasDerivAt
        (fun r : ℝ => ∑ u : TensorConfig m d q Λ, ∑ v : TensorConfig m d q Λ,
          (g r u v) • expSuperOp (tensorLStar (m := m) D) (t - r) (matUnit u v))
        (∑ u : TensorConfig m d q Λ, ∑ v : TensorConfig m d q Λ,
          ((tensorLStar (m := m) D (g s)) u v • expSuperOp (tensorLStar (m := m) D) (t - s) (matUnit u v) +
           (g s u v) • (-(tensorLStar (m := m) D (expSuperOp (tensorLStar (m := m) D) (t - s) (matUnit u v)))))) s := by
      apply HasDerivAt.fun_sum; intro u _
      apply HasDerivAt.fun_sum; intro v _
      exact ((hcoord u v).smul (hexp_sub u v)).congr_deriv (add_comm _ _)
    have hh_eq : ∀ r : ℝ,
        h r = ∑ u : TensorConfig m d q Λ, ∑ v : TensorConfig m d q Λ,
          (g r u v) • expSuperOp (tensorLStar (m := m) D) (t - r) (matUnit u v) := fun r => by
      dsimp only [h]
      conv_lhs => rw [hdecomp (g r)]
      simp only [map_sum, map_smul]
    have hzero : (∑ u : TensorConfig m d q Λ, ∑ v : TensorConfig m d q Λ,
          ((tensorLStar (m := m) D (g s)) u v • expSuperOp (tensorLStar (m := m) D) (t - s) (matUnit u v) +
           (g s u v) • (-(tensorLStar (m := m) D (expSuperOp (tensorLStar (m := m) D) (t - s) (matUnit u v)))))) = 0 := by
      have h1 : (∑ u : TensorConfig m d q Λ, ∑ v : TensorConfig m d q Λ,
          (tensorLStar (m := m) D (g s)) u v • expSuperOp (tensorLStar (m := m) D) (t - s) (matUnit u v)) =
          expSuperOp (tensorLStar (m := m) D) (t - s) (tensorLStar (m := m) D (g s)) := by
        conv_rhs => rw [hdecomp (tensorLStar (m := m) D (g s))]
        simp only [map_sum, map_smul]
      have h2 : (∑ u : TensorConfig m d q Λ, ∑ v : TensorConfig m d q Λ,
          (g s u v) • (-(tensorLStar (m := m) D (expSuperOp (tensorLStar (m := m) D) (t - s) (matUnit u v))))) =
          -(tensorLStar (m := m) D (expSuperOp (tensorLStar (m := m) D) (t - s) (g s))) := by
        conv_rhs => rw [hdecomp (g s)]
        simp only [map_sum, map_smul, Finset.sum_neg_distrib, smul_neg]
      simp_rw [Finset.sum_add_distrib]
      rw [h1, h2, expSuperOp_comm_gen, add_neg_cancel]
    rw [hzero] at hsum_d
    exact hsum_d.congr_of_eventuallyEq (Filter.Eventually.of_forall hh_eq)
  have hconst := is_const_of_deriv_eq_zero
    (fun s => (hh_deriv s).differentiableAt)
    (fun s => (hh_deriv s).deriv) 0 t
  simpa [h, g, tensorEvolveState, evolveState, expSuperOp_zero] using hconst

/-- **Part A of Theorem 7.2**: uniform tensor-power `L²` LSI implies uniform MLSI
(with rate `c = 2 / C₂`) via `CDL.cdl_lem_2_1_tensor` and `CDL.cdl_thm_3_3_tensor_renyi2_to_relent`. -/
theorem hasUniformMLSI_of_hasUniformTensorL2LSI {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (FA : ClassicalFourierInputs) (CDL : CitedCKGAndCDL d q r₀ J)
    (hLSI : HasUniformTensorL2LSI Fam) :
    HasUniformMLSI Fam := by
  obtain ⟨C₂, hC₂, hlsi⟩ := hLSI
  refine ⟨2 / C₂, by positivity, ?_⟩
  intro I Λ hFam D ρ hρ t ht
  have : Nonempty (Config d q Λ) := ⟨fun _ => ⟨0, by positivity⟩⟩
  have hD : D.IsHermitian := inducedHam_isHermitian I Λ
  have ha_pos : 0 < Real.exp (-2 * t / C₂) := Real.exp_pos _
  have ha_le1 : Real.exp (-2 * t / C₂) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by rw [div_le_iff₀ hC₂]; linarith)
  have hres := CDL.cdl_thm_3_3_tensor_renyi2_to_relent Λ (gibbsState D)
    (expSuperOp (ckgLStar D) t) (fun m => expSuperOp (tensorLStar (m := m) D) t)
    (Real.exp (-2 * t / C₂))
    (gibbsState_posDef hD) (gibbsState_trace_one hD)
    (evolveState_gibbsState hD t) ha_pos ha_le1
    (fun m _ A => tensorEvolveState_prodMat FA hD t A)
    (fun m hm ρ_m hρm => by
      refine ⟨CDL.ckg_tensor_evolve_preserves_state m hm Λ D hD ρ_m hρm t ht, ?_⟩
      rw [← gibbsState_tensorHam D]
      exact CDL.cdl_lem_2_1_tensor m hm Λ D C₂ hD hC₂ (hlsi m hm I Λ hFam) ρ_m hρm t ht)
    ρ hρ
  have hexp_eq : -2 * t / C₂ = -(2 / C₂) * t := by ring
  simpa only [evolveState, hexp_eq] using hres

end TensorAlgebra

/-! ### Section 2: Product-State Base Case (`D = 0` on `m` Copies) -/

section ZeroBaseCase

private lemma cfc_poly_eval_t72 {n : Type*} [Fintype n] [DecidableEq n]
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
    have hpow : ∀ r : ℕ, A ^ r =
        (hA.eigenvectorUnitary : Matrix n n ℂ) *
          Matrix.diagonal (fun i => ((hA.eigenvalues i ^ r : ℝ) : ℂ)) *
          (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
      intro r; induction r with
      | zero => simp [pow_zero, hU']
      | succ r ih =>
        rw [pow_succ, ih]
        have hA_eq : A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
            Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
            (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
          simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
            using hA.spectral_theorem
        calc (hA.eigenvectorUnitary : Matrix n n ℂ) *
              Matrix.diagonal (fun i => ((hA.eigenvalues i ^ r : ℝ) : ℂ)) *
              (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * A
            = (hA.eigenvectorUnitary : Matrix n n ℂ) *
              Matrix.diagonal (fun i => ((hA.eigenvalues i ^ r : ℝ) : ℂ)) *
              (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
              ((hA.eigenvectorUnitary : Matrix n n ℂ) *
                Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
                (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ) := by rw [← hA_eq]
          _ = (hA.eigenvectorUnitary : Matrix n n ℂ) *
                (Matrix.diagonal (fun i => ((hA.eigenvalues i ^ r : ℝ) : ℂ)) *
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

private lemma matLog_sq_comm_t72 {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    matLog (X * X) * X = X * matLog (X * X) := by
  have hXX : (X * X).IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hX.eq]
  let S : Finset ℝ := Finset.univ.image hXX.eigenvalues
  let p : Polynomial ℝ := Lagrange.interpolate S id Real.log
  have hp : ∀ x ∈ S, p.eval x = Real.log x := fun x hx =>
    Lagrange.eval_interpolate_at_node Real.log (Set.injOn_id _) hx
  have hlog : matLog (X * X) = Polynomial.aeval (X * X) p := by
    unfold matLog
    rw [← cfc_poly_eval_t72 hXX p, hXX.cfc_eq, hXX.cfc_eq]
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

private lemma homEnt_smul_real_t72 {n : Type*} [Fintype n] [DecidableEq n]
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

/-- Transfer Lemma 6.1 (rank doubling) from `Fin N` to any finite matrix space `Matrix n n ℂ`. -/
private lemma rank_doubling_gen {n : Type*} [Fintype n] [DecidableEq n]
    (RD : RankDoublingInputs) (σ X Z₁ : Matrix n n ℂ)
    (hσ : σ.PosDef) (hσ_tr : σ.trace = 1) (hX : X.IsHermitian) (hZ : Z₁.IsHermitian) :
    let dF := if hsNorm X = 0 then 0 else
      let Xhat := ((hsNorm X)⁻¹ : ℂ) • X
      let G := matLog (Xhat * Xhat) * Xhat +
        ((1 / 2 : ℂ)) • ((-matLog σ) * Xhat + Xhat * (-matLog σ))
      2 * hsNorm X * Complex.re (hsInner Z₁ G)
    homEnt σ (X + Z₁) ≤
      homEnt σ X + dF + homEnt σ Z₁ + (2 + Real.log 2) * (hsNorm Z₁) ^ 2 := by
  let N := Fintype.card n
  let e : n ≃ Fin N := Fintype.equivFin n
  let φ : Matrix n n ℂ ≃⋆ₐ[ℂ] Matrix (Fin N) (Fin N) ℂ :=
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
  have htr_φ : ∀ A : Matrix n n ℂ, (φ A).trace = A.trace := fun A => by
    simp only [Matrix.trace, Matrix.diag, φ, StarAlgEquiv.coe_mk, Equiv.coe_fn_mk,
      Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv e.symm _ _ fun i => by simp
  have hhs_φ : ∀ A B : Matrix n n ℂ, hsInner (φ A) (φ B) = hsInner A B := fun A B => by
    unfold hsInner
    rw [show (φ A)ᴴ = φ (Aᴴ) from (map_star φ A).symm, ← map_mul φ, htr_φ]
  have hnorm_φ : ∀ A : Matrix n n ℂ, hsNorm (φ A) = hsNorm A := fun A => by
    unfold hsNorm
    rw [show (φ A)ᴴ = φ (Aᴴ) from (map_star φ A).symm, ← map_mul φ, htr_φ]
  have hlog_φ : ∀ A : Matrix n n ℂ, A.IsHermitian → matLog (φ A) = φ (matLog A) := fun A hA => by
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
    rw [hA_eq, hφA_eq, cfc_poly_eval_t72 hA p, cfc_poly_eval_t72 hφA p]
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
  have hhom_φ : ∀ A : Matrix n n ℂ, A.IsHermitian → homEnt (φ σ) (φ A) = homEnt σ A := fun A hA => by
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
    let w : n → ℂ := fun k => v (e k)
    have hw_ne : w ≠ 0 := fun h => hv (funext fun i => by
      have := congrFun h (e.symm i); simpa [w] using this)
    have heq : star v ⬝ᵥ (φ σ).mulVec v = star w ⬝ᵥ σ.mulVec w := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, φ, StarAlgEquiv.coe_mk, Equiv.coe_fn_mk,
        Matrix.reindex_apply]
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

/-- Real submodule of Hermitian operators on `m` copies of `Λ`. -/
def hermTensorSubmodule (m d q : ℕ) (Λ : Finset (Site d)) : Submodule ℝ (TensorOp m d q Λ) where
  carrier := { X : TensorOp m d q Λ | X.IsHermitian }
  add_mem' hX hY := hX.add hY
  zero_mem' := Matrix.isHermitian_zero
  smul_mem' c X hX := by
    change ((c : ℂ) • X).IsHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hX.eq]

abbrev HermTensorOp (m d q : ℕ) (Λ : Finset (Site d)) : Type :=
  ↥(hermTensorSubmodule m d q Λ)

/-- `embedCopySuperOp c (bellProj x)` equals the Pauli average over `embedCopy c (onSitePauli hx u)`. -/
lemma embedCopySuperOp_bellProj_eq_pauli_avg {m d q : ℕ} {Λ : Finset (Site d)}
    (c : Fin m) {x : Site d} (hx : x ∈ Λ) (M : TensorOp m d q Λ) :
    embedCopySuperOp c (bellProj x) M =
      ((4 : ℂ) ^ q)⁻¹ • ∑ u : Fin (4 ^ q),
        embedCopy c (onSitePauli hx u) * M * embedCopy c (onSitePauli hx u) := by
  have hfun : bellProj (d := d) (q := q) (Λ := Λ) x =
      ((4 : ℂ) ^ q)⁻¹ • ∑ u : Fin (4 ^ q),
        ({ toFun := fun Z => onSitePauli hx u * Z * onSitePauli hx u
           map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
           map_smul' := fun r X => by simp } : SuperOp d q Λ) := by
    ext A a b
    change twirlOp {x} A a b = _
    rw [twirlOp_singleton_eq_pauli_avg hx A]
    simp [LinearMap.sum_apply, Matrix.smul_apply, Matrix.sum_apply]
  rw [hfun, embedCopySuperOp_smul, embedCopySuperOp_sum]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply]
  congr 1
  apply Finset.sum_congr rfl; intro u _
  exact embedCopySuperOp_lrMul c (onSitePauli hx u) (onSitePauli hx u) M

/-- Commutant characterization of `embedCopySuperOp c (bellProj x) M = M`. -/
lemma embedCopySuperOp_bellProj_fixed_iff {m d q : ℕ} {Λ : Finset (Site d)}
    (c : Fin m) {x : Site d} (hx : x ∈ Λ) (M : TensorOp m d q Λ) :
    embedCopySuperOp c (bellProj x) M = M ↔
      ∀ u : Fin (4 ^ q), embedCopy c (onSitePauli hx u) * M = M * embedCopy c (onSitePauli hx u) := by
  constructor
  · intro hfix u
    rw [← hfix]
    have hcomm : ∀ A : Op d q Λ, onSitePauli hx u * bellProj x A = bellProj x A * onSitePauli hx u := by
      intro A
      change onSitePauli hx u * twirlOp {x} A = twirlOp {x} A * onSitePauli hx u
      unfold twirlOp
      rw [Matrix.mul_smul, Matrix.smul_mul, onSitePauli_eq_embedOp hx u]
      congr 1
      exact embedOp_comm_of_disjoint (Finset.singleton_subset_iff.mpr hx)
        Finset.sdiff_subset (Finset.disjoint_singleton_left.mpr (by simp)) _ _
    have hL := embedCopySuperOp_lrMul c (onSitePauli hx u) 1 (embedCopySuperOp c (bellProj x) M)
    have hR := embedCopySuperOp_lrMul c 1 (onSitePauli hx u) (embedCopySuperOp c (bellProj x) M)
    simp only [embedCopy_one, Matrix.mul_one, Matrix.one_mul] at hL hR
    rw [← hL, ← hR, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← embedCopySuperOp_comp, ← embedCopySuperOp_comp]
    congr 2; ext A a b; exact congrFun (congrFun (hcomm A) a) b
  · intro hcomm
    rw [embedCopySuperOp_bellProj_eq_pauli_avg c hx M]
    have hterm : ∀ u : Fin (4 ^ q),
        embedCopy c (onSitePauli hx u) * M * embedCopy c (onSitePauli hx u) = M := fun u => by
      rw [hcomm u, Matrix.mul_assoc, ← embedCopy_mul, onSitePauli_mul_self hx u,
        embedCopy_one, Matrix.mul_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have h4 : ((4 : ℂ) ^ q) ≠ 0 := by positivity
    have h1 : ((4 : ℂ) ^ q)⁻¹ * ((4 ^ q : ℕ) : ℂ) = 1 := by push_cast; field_simp [h4]
    rw [h1, one_smul]

/-- `embedCopySuperOp c (bellProj x)` is self-adjoint in `hsInner`. -/
lemma embedCopySuperOp_bellProj_symm {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m)
    (x : Site d) (A B : TensorOp m d q Λ) :
    hsInner (embedCopySuperOp c (bellProj x) A) B =
      hsInner A (embedCopySuperOp c (bellProj x) B) := by
  unfold hsInner
  rw [← embedCopySuperOp_preservesHermitian c (bellProj_preservesHermitian x) A]
  exact trace_embedCopySuperOp_dual c
    (fun X Y => by
      have h := bellProj_symm x Xᴴ Y
      unfold hsInner at h
      rw [bellProj_preservesHermitian x X, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_conjTranspose] at h
      exact h) Aᴴ B

/-- Entrywise characterization of `embedCopySuperOp c (bellProj x) M = M`:
`M u v = 0` whenever `u c ⟨x, hx⟩ ≠ v c ⟨x, hx⟩`, and diagonal on `(c, x)` is independent of its spin value. -/
lemma embedCopySuperOp_bellProj_entry {m d q : ℕ} {Λ : Finset (Site d)}
    (c : Fin m) {x : Site d} (hx : x ∈ Λ) {M : TensorOp m d q Λ}
    (hfix : embedCopySuperOp c (bellProj x) M = M) (u v : TensorConfig m d q Λ) :
    (u c ⟨x, hx⟩ ≠ v c ⟨x, hx⟩ → M u v = 0) ∧
    (∀ s : Fin (2 ^ q),
      M (Function.update u c (Function.update (u c) ⟨x, hx⟩ s))
        (Function.update v c (Function.update (v c) ⟨x, hx⟩ s)) =
      M (Function.update u c (Function.update (u c) ⟨x, hx⟩ ⟨0, by positivity⟩))
        (Function.update v c (Function.update (v c) ⟨x, hx⟩ ⟨0, by positivity⟩))) := by
  let slice : Op d q Λ := Matrix.of fun a b => M (Function.update u c a) (Function.update v c b)
  have htwirl : ∀ a b : Config d q Λ, twirlOp ({x} : Finset (Site d)) slice a b = slice a b := by
    intro a b
    have h1 := congrFun (congrFun hfix (Function.update u c a)) (Function.update v c b)
    change (twirlOp ({x} : Finset (Site d))
      (Matrix.of fun a' b' => M (Function.update (Function.update u c a) c a')
        (Function.update (Function.update v c b) c b')))
      (Function.update u c a c) (Function.update v c b c) = M (Function.update u c a) (Function.update v c b) at h1
    have hmat : (Matrix.of fun a' b' => M (Function.update (Function.update u c a) c a')
        (Function.update (Function.update v c b) c b')) = slice := by
      ext a' b'; simp [slice, Function.update_idem]
    rw [hmat, Function.update_self, Function.update_self] at h1
    exact h1
  constructor
  · intro hne
    have h := htwirl (u c) (v c)
    simp only [slice, Matrix.of_apply, Function.update_eq_self] at h
    rw [← h]
    unfold twirlOp embedOp
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    have hnot : ¬ ∀ i : Λ, i.1 ∉ Λ \ {x} → u c i = v c i := fun hall =>
      hne (hall ⟨x, hx⟩ (by simp))
    rw [ite_eq_right_iff.mpr fun h' => absurd h' hnot, mul_zero]
  · intro s
    let s0 : Fin (2 ^ q) := ⟨0, by positivity⟩
    have hs := htwirl (Function.update (u c) ⟨x, hx⟩ s) (Function.update (v c) ⟨x, hx⟩ s)
    have hs0 := htwirl (Function.update (u c) ⟨x, hx⟩ s0) (Function.update (v c) ⟨x, hx⟩ s0)
    simp only [slice, Matrix.of_apply] at hs hs0
    rw [← hs, ← hs0]
    unfold twirlOp embedOp
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    congr 1
    have hcond : (∀ i : Λ, i.1 ∉ Λ \ {x} →
        Function.update (u c) ⟨x, hx⟩ s i = Function.update (v c) ⟨x, hx⟩ s i) ↔
        (∀ i : Λ, i.1 ∉ Λ \ {x} →
        Function.update (u c) ⟨x, hx⟩ s0 i = Function.update (v c) ⟨x, hx⟩ s0 i) := by
      constructor <;> intro hall i hi
      · have hix : i = ⟨x, hx⟩ := by
          apply Subtype.ext; by_contra hne; exact hi (Finset.mem_sdiff.mpr ⟨i.2, by simpa using hne⟩)
        subst hix; simp
      · have hix : i = ⟨x, hx⟩ := by
          apply Subtype.ext; by_contra hne; exact hi (Finset.mem_sdiff.mpr ⟨i.2, by simpa using hne⟩)
        subst hix; simp
    by_cases h1 : ∀ i : Λ, i.1 ∉ Λ \ {x} →
        Function.update (u c) ⟨x, hx⟩ s i = Function.update (v c) ⟨x, hx⟩ s i
    · rw [ite_eq_left_iff.mpr fun hn => absurd h1 hn,
        ite_eq_left_iff.mpr fun hn => absurd (hcond.mp h1) hn]
      congr 1 <;> funext i <;>
        (have hne : (⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ : Λ) ≠ ⟨x, hx⟩ := by
          intro heq; exact (Finset.mem_sdiff.mp i.2).2 (by simpa using congrArg Subtype.val heq)) <;>
        simp [Function.update_of_ne hne]
    · rw [ite_eq_right_iff.mpr fun h' => absurd h' h1,
        ite_eq_right_iff.mpr fun h' => absurd (hcond.mpr h') h1]

/-- `gibbsState (0 : Matrix n n ℂ)` is the maximally mixed state `(card n)⁻¹ • 1`. -/
lemma gibbsState_zero_eq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    gibbsState (0 : Matrix n n ℂ) = ((Fintype.card n : ℂ)⁻¹) • (1 : Matrix n n ℂ) := by
  unfold gibbsState matExp
  rw [neg_zero, NormedSpace.exp_zero, Matrix.trace_one]

/-- `matLog (gibbsState 0)` equals `-log(card n) • 1`. -/
lemma matLog_gibbsState_zero {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    matLog (gibbsState (0 : Matrix n n ℂ)) =
      ((-Real.log (Fintype.card n : ℝ) : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  have h0 : (0 : Matrix n n ℂ).IsHermitian := Matrix.isHermitian_zero
  obtain ⟨Z, hZpos, hZeq, hσ_cfc⟩ := gibbsState_eq_cfc h0
  have hZcard : Z = (Fintype.card n : ℝ) := by
    unfold matExp at hZeq
    rw [neg_zero, NormedSpace.exp_zero, Matrix.trace_one] at hZeq
    exact Complex.ofReal_injective (by simpa using hZeq.symm)
  have hev0 : ∀ i : n, h0.eigenvalues i = 0 := fun i => by
    have hle := eigenvalues_abs_le_opNorm h0 i
    have hnorm0 : opNorm (0 : Matrix n n ℂ) = 0 := norm_zero
    rw [hnorm0] at hle; exact abs_nonpos_iff.mp hle
  have hcont : ContinuousOn Real.log (Set.range fun i : n => Z⁻¹ * Real.exp (-h0.eigenvalues i)) := by
    intro x hx; rcases Set.mem_range.mp hx with ⟨i, rfl⟩
    exact (Real.continuousAt_log (mul_pos (inv_pos.mpr hZpos) (Real.exp_pos _)).ne').continuousWithinAt
  unfold matLog
  rw [cfc_gibbsState_eq_fromEig h0 Z hσ_cfc Real.log hcont]
  unfold fromEig
  have hdiag : (Matrix.diagonal fun i : n => (Real.log (Z⁻¹ * Real.exp (-h0.eigenvalues i)) : ℂ)) =
      ((-Real.log (Fintype.card n : ℝ) : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one, hev0, neg_zero, Real.exp_zero, mul_one, Real.log_inv, hZcard]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  rw [hdiag]; dsimp only
  have hU : (h0.eigenvectorUnitary : Matrix n n ℂ) * (h0.eigenvectorUnitary : Matrix n n ℂ)ᴴ = 1 :=
    Unitary.coe_mul_star_self h0.eigenvectorUnitary
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]

private lemma homEnt_eq_relEnt_t72 {n : Type*} [Fintype n] [DecidableEq n]
    {σ Y : Matrix n n ℂ} (hY : hsNorm Y = 1) :
    homEnt σ Y = relEnt (Y * Y) σ := by
  unfold homEnt relEnt
  rw [hY, ite_eq_right_iff.mpr (by norm_num)]
  dsimp only
  rw [one_pow, Complex.ofReal_one, inv_one, one_smul]

/-- Standalone leaf bound at `D = 0`: if `V` is Hermitian with `hsNorm V = 1` and
`embedCopySuperOp c (bellProj x) V = V` for all `(c, x) ∉ S_pairs`, then
`relEnt (V * V) (gibbsState 0) ≤ (q * log 2) * S_pairs.card`. -/
private lemma leaf_zero_ent_le {m d q : ℕ} {Λ : Finset (Site d)}
    (S_pairs : Finset (Fin m × ↥Λ)) (V : TensorOp m d q Λ)
    (hV : V.IsHermitian) (hVhs : hsNorm V = 1)
    (hVfix : ∀ p ∈ (Finset.univ : Finset (Fin m × ↥Λ)) \ S_pairs,
      embedCopySuperOp p.1 (bellProj p.2.1) V = V) :
    relEnt (V * V) (gibbsState (0 : TensorOp m d q Λ)) ≤
      ((q : ℝ) * Real.log 2) * (S_pairs.card : ℝ) := by
  haveI : Nonempty (Config d q Λ) := ⟨fun _ => ⟨0, by positivity⟩⟩
  haveI : Nonempty (TensorConfig m d q Λ) := ⟨fun _ _ => ⟨0, by positivity⟩⟩
  let σ₀ : TensorOp m d q Λ := gibbsState (0 : TensorOp m d q Λ)
  let ρ : TensorOp m d q Λ := V * V
  let R_pairs : Finset (Fin m × ↥Λ) := Finset.univ \ S_pairs
  have hcard_tc : (Fintype.card (TensorConfig m d q Λ) : ℝ) = (2 : ℝ) ^ (m * q * Λ.card) := by
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      ← pow_mul, ← pow_mul]
    push_cast; congr 1; ring
  have hlogσ₀ : -matLog σ₀ = (((m * q * Λ.card : ℝ) * Real.log 2 : ℝ) : ℂ) • (1 : TensorOp m d q Λ) := by
    dsimp only [σ₀]
    rw [matLog_gibbsState_zero, hcard_tc, Real.log_pow]
    ext a b; simp [Matrix.smul_apply]
  have hρ_psd : ρ.PosSemidef := by
    have hEq : ρ = Vᴴ * V := by dsimp only [ρ]; rw [hV.eq]
    rw [hEq]; exact Matrix.posSemidef_conjTranspose_mul_self V
  have hρ_tr : ρ.trace = 1 := by
    have hsq : (hsNorm V) ^ 2 = 1 := by rw [hVhs, one_pow]
    rw [hsNorm_sq, hV.eq] at hsq
    have hre_eq : ρ.trace = ((Complex.re ρ.trace : ℝ) : ℂ) := by
      have hh := hρ_psd.isHermitian
      have hspec : ρ.trace = ∑ i, (hh.eigenvalues i : ℂ) := by
        have htr : ρ.trace = (Matrix.diagonal fun i => (hh.eigenvalues i : ℂ)).trace := by
          conv_lhs => rw [hh.spectral_theorem]
          rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
            Unitary.coe_star_mul_self, Matrix.one_mul]; rfl
        simpa [Matrix.trace_diagonal] using htr
      rw [hspec]; simp [Complex.re_sum]
    rw [hre_eq]; exact_mod_cast hsq
  have hR_card : S_pairs.card + R_pairs.card = m * Λ.card := by
    have := Finset.card_add_card_compl S_pairs
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at this
    exact this
  have hρ_fix : ∀ p ∈ R_pairs, embedCopySuperOp p.1 (bellProj p.2.1) ρ = ρ := by
    intro ⟨c, x⟩ hp
    have hVc := (embedCopySuperOp_bellProj_fixed_iff c x.2 V).mp (hVfix (c, x) hp)
    rw [embedCopySuperOp_bellProj_fixed_iff c x.2 ρ]
    intro u; dsimp only [ρ]
    calc embedCopy c (onSitePauli x.2 u) * (V * V)
        = (embedCopy c (onSitePauli x.2 u) * V) * V := (Matrix.mul_assoc ..).symm
      _ = (V * embedCopy c (onSitePauli x.2 u)) * V := by rw [hVc u]
      _ = V * (embedCopy c (onSitePauli x.2 u) * V) := Matrix.mul_assoc ..
      _ = V * (V * embedCopy c (onSitePauli x.2 u)) := by rw [hVc u]
      _ = (V * V) * embedCopy c (onSitePauli x.2 u) := (Matrix.mul_assoc ..).symm
  let CS := S_pairs → Fin (2 ^ q)
  let CR := R_pairs → Fin (2 ^ q)
  let mergeSR (a : CS) (r : CR) : TensorConfig m d q Λ := fun c x =>
    if h : (c, x) ∈ S_pairs then a ⟨(c, x), h⟩
    else r ⟨(c, x), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
  let eSR : CS × CR ≃ TensorConfig m d q Λ :=
    { toFun := fun p => mergeSR p.1 p.2
      invFun := fun f => (fun p => f p.1.1 p.1.2, fun p => f p.1.1 p.1.2)
      left_inv := fun ⟨a, r⟩ => by
        apply Prod.ext
        · funext p; simp [mergeSR, p.2]
        · funext p; have hp : p.1 ∉ S_pairs := (Finset.mem_sdiff.mp p.2).2; simp [mergeSR, hp]
      right_inv := fun f => by funext c x; dsimp only [mergeSR]; split_ifs <;> rfl }
  let r0 : CR := fun _ => ⟨0, by positivity⟩
  have hρ_factor : ∀ (a b : CS) (r₁ r₂ : CR),
      ρ (mergeSR a r₁) (mergeSR b r₂) =
        if r₁ = r₂ then ρ (mergeSR a r0) (mergeSR b r0) else 0 := by
    intro a b r₁ r₂
    by_cases hr : r₁ = r₂
    · subst hr
      rw [ite_eq_left_iff.mpr fun h => absurd rfl h]
      have hstep : ∀ (T : Finset (Fin m × ↥Λ)), T ⊆ R_pairs →
          ∀ (w₁ w₂ : TensorConfig m d q Λ),
            (∀ p ∈ T, w₁ p.1 p.2 = w₂ p.1 p.2) →
            ρ w₁ w₂ = ρ (fun c i => if (c, i) ∈ T then ⟨0, by positivity⟩ else w₁ c i)
              (fun c i => if (c, i) ∈ T then ⟨0, by positivity⟩ else w₂ c i) := by
        intro T
        induction T using Finset.cons_induction with
        | empty => intro _ w₁ w₂ _; simp
        | cons p T hp ih =>
          intro hsub w₁ w₂ hsame
          have hpR : p ∈ R_pairs := hsub (Finset.mem_cons_self _ _)
          have hTsub : T ⊆ R_pairs := fun q hq => hsub (Finset.mem_cons_of_mem hq)
          let w₁' : TensorConfig m d q Λ := fun c' i' => if (c', i') ∈ T then ⟨0, by positivity⟩ else w₁ c' i'
          let w₂' : TensorConfig m d q Λ := fun c' i' => if (c', i') ∈ T then ⟨0, by positivity⟩ else w₂ c' i'
          have h1 := ih hTsub w₁ w₂ fun q hq => hsame q (Finset.mem_cons_of_mem hq)
          have h2 := (embedCopySuperOp_bellProj_entry p.1 p.2.2 (hρ_fix p hpR) w₁' w₂').2 (w₁' p.1 p.2)
          have hsame_p : w₁' p.1 p.2 = w₂' p.1 p.2 := by
            dsimp only [w₁', w₂']
            rw [ite_eq_right_iff.mpr fun h => absurd h hp, ite_eq_right_iff.mpr fun h => absurd h hp]
            exact hsame p (Finset.mem_cons_self _ _)
          have hupd1 : Function.update w₁' p.1 (Function.update (w₁' p.1) p.2 (w₁' p.1 p.2)) = w₁' := by
            funext c' i'; by_cases hc : c' = p.1
            · subst hc; simp [Function.update_eq_self]
            · simp [Function.update_of_ne hc]
          have hupd2 : Function.update w₂' p.1 (Function.update (w₂' p.1) p.2 (w₁' p.1 p.2)) = w₂' := by
            rw [hsame_p]; funext c' i'; by_cases hc : c' = p.1
            · subst hc; simp [Function.update_eq_self]
            · simp [Function.update_of_ne hc]
          have hupd3 : Function.update w₁' p.1 (Function.update (w₁' p.1) p.2 ⟨0, by positivity⟩) =
              fun c' i' => if (c', i') ∈ Finset.cons p T hp then ⟨0, by positivity⟩ else w₁ c' i' := by
            funext c' i'; by_cases hc : c' = p.1
            · subst hc; simp only [Function.update_self]
              by_cases hx : i' = p.2
              · subst hx; simp
              · have hne : (p.1, i') ≠ p := fun h => hx (congrArg Prod.snd h)
                simp [Function.update_of_ne hx, w₁', Finset.mem_cons, hne]
            · have hne : (c', i') ≠ p := fun h => hc (congrArg Prod.fst h)
              simp [Function.update_of_ne hc, w₁', Finset.mem_cons, hne]
          have hupd4 : Function.update w₂' p.1 (Function.update (w₂' p.1) p.2 ⟨0, by positivity⟩) =
              fun c' i' => if (c', i') ∈ Finset.cons p T hp then ⟨0, by positivity⟩ else w₂ c' i' := by
            funext c' i'; by_cases hc : c' = p.1
            · subst hc; simp only [Function.update_self]
              by_cases hx : i' = p.2
              · subst hx; simp
              · have hne : (p.1, i') ≠ p := fun h => hx (congrArg Prod.snd h)
                simp [Function.update_of_ne hx, w₂', Finset.mem_cons, hne]
            · have hne : (c', i') ≠ p := fun h => hc (congrArg Prod.fst h)
              simp [Function.update_of_ne hc, w₂', Finset.mem_cons, hne]
          rw [hupd1, hupd2, hupd3, hupd4] at h2
          exact h1.trans h2
      have hfin := hstep R_pairs (Finset.Subset.refl _) (mergeSR a r₁) (mergeSR b r₁) (by
        intro p hp; have hpS : p ∉ S_pairs := (Finset.mem_sdiff.mp hp).2; simp [mergeSR, hpS])
      have heq1 : (fun c i => if (c, i) ∈ R_pairs then ⟨0, by positivity⟩ else mergeSR a r₁ c i) = mergeSR a r0 := by
        funext c i; dsimp only [mergeSR, r0]
        by_cases hS : (c, i) ∈ S_pairs
        · have hR : (c, i) ∉ R_pairs := fun h => (Finset.mem_sdiff.mp h).2 hS; simp [hS, hR]
        · have hR : (c, i) ∈ R_pairs := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hS⟩; simp [hS, hR]
      have heq2 : (fun c i => if (c, i) ∈ R_pairs then ⟨0, by positivity⟩ else mergeSR b r₁ c i) = mergeSR b r0 := by
        funext c i; dsimp only [mergeSR, r0]
        by_cases hS : (c, i) ∈ S_pairs
        · have hR : (c, i) ∉ R_pairs := fun h => (Finset.mem_sdiff.mp h).2 hS; simp [hS, hR]
        · have hR : (c, i) ∈ R_pairs := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hS⟩; simp [hS, hR]
      rw [heq1, heq2] at hfin; exact hfin
    · rw [ite_eq_right_iff.mpr fun h => absurd h hr]
      obtain ⟨p, hne⟩ : ∃ p : R_pairs, r₁ p ≠ r₂ p := by
        by_contra hall; push_neg at hall; exact hr (funext hall)
      have hpS : p.1 ∉ S_pairs := (Finset.mem_sdiff.mp p.2).2
      have hdiff : mergeSR a r₁ p.1.1 p.1.2 ≠ mergeSR b r₂ p.1.1 p.1.2 := by
        simpa [mergeSR, hpS] using hne
      exact (embedCopySuperOp_bellProj_entry p.1.1 p.1.2.2 (hρ_fix p.1 p.2) _ _).1 hdiff
  let dR : ℝ := (2 : ℝ) ^ (q * R_pairs.card)
  have hdR_pos : 0 < dR := by dsimp only [dR]; positivity
  have hcard_CR : (Fintype.card CR : ℝ) = dR := by
    dsimp only [CR, dR]
    rw [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      ← pow_mul]
    push_cast; rfl
  let ρS : Matrix CS CS ℂ := Matrix.of fun a b => (dR : ℂ) * ρ (mergeSR a r0) (mergeSR b r0)
  have hρS_psd : ρS.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · ext a b
      simp only [ρS, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul',
        Complex.star_def, Complex.conj_ofReal]
      have hh := congrFun (congrFun hρ_psd.isHermitian.eq (mergeSR a r0)) (mergeSR b r0)
      simp only [Matrix.conjTranspose_apply, Complex.star_def] at hh
      rw [hh, mul_comm]
    · let w : TensorConfig m d q Λ → ℂ := fun f =>
        if (fun p : R_pairs => f p.1.1 p.1.2) = r0 then v (fun p : S_pairs => f p.1.1 p.1.2) else 0
      have hw_eval : ∀ (a : CS) (r : CR), w (mergeSR a r) = if r = r0 then v a else 0 := fun a r => by
        dsimp only [w]
        have h1 : (fun p : R_pairs => mergeSR a r p.1.1 p.1.2) = r := by
          funext p; have hp : p.1 ∉ S_pairs := (Finset.mem_sdiff.mp p.2).2; simp [mergeSR, hp]
        have h2 : (fun p : S_pairs => mergeSR a r p.1.1 p.1.2) = a := by
          funext p; simp [mergeSR, p.2]
        rw [h1, h2]
      have hdot : star v ⬝ᵥ ρS.mulVec v = (dR : ℂ) * (star w ⬝ᵥ ρ.mulVec w) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, ρS, Matrix.of_apply]
        rw [← Equiv.sum_comp eSR, Fintype.sum_prod_type, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_eq_single r0]
        · simp only [eSR, Equiv.coe_fn_mk, hw_eval, ↓reduceIte]
          rw [← Equiv.sum_comp eSR, Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum,
            Finset.mul_sum]
          apply Finset.sum_congr rfl; intro b _
          rw [Finset.sum_eq_single r0]
          · simp only [eSR, Equiv.coe_fn_mk, hw_eval, ↓reduceIte]; ring
          · intro r _ hr; simp [eSR, hw_eval, hr]
          · intro hm; exact absurd (Finset.mem_univ r0) hm
        · intro r _ hr; simp [eSR, hw_eval, hr]
        · intro hm; exact absurd (Finset.mem_univ r0) hm
      rw [hdot]
      have hnn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ_psd).2 w
      have hdR_nn : (0 : ℂ) ≤ (dR : ℂ) := by exact_mod_cast hdR_pos.le
      exact mul_nonneg hdR_nn hnn
  have hρS_tr : ρS.trace = 1 := by
    have htr1 : ρ.trace = ∑ a : CS, ∑ r : CR, ρ (mergeSR a r) (mergeSR a r) := by
      simp only [Matrix.trace, Matrix.diag]
      rw [← Equiv.sum_comp eSR, Fintype.sum_prod_type]; rfl
    have htr2 : ρ.trace = (Fintype.card CR : ℂ) * ∑ a : CS, ρ (mergeSR a r0) (mergeSR a r0) := by
      rw [htr1]
      have hsum : ∀ a : CS, ∑ r : CR, ρ (mergeSR a r) (mergeSR a r) =
          (Fintype.card CR : ℂ) * ρ (mergeSR a r0) (mergeSR a r0) := fun a => by
        have hc : ∀ r : CR, ρ (mergeSR a r) (mergeSR a r) = ρ (mergeSR a r0) (mergeSR a r0) :=
          fun r => by simpa using hρ_factor a a r r
        simp_rw [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp_rw [hsum, ← Finset.mul_sum]
    simp only [Matrix.trace, Matrix.diag, ρS, Matrix.of_apply, ← Finset.mul_sum]
    have hcard_CR_c : (Fintype.card CR : ℂ) = (dR : ℂ) := by exact_mod_cast hcard_CR
    rw [← hcard_CR_c, ← htr2, hρ_tr]
  -- Compute `Re Tr(ρ * matLog ρ) ≤ -log dR` via eigenbasis `US ⊗ 1_CR`!
  have hρ_ent_le : Complex.re (ρ * matLog ρ).trace ≤ -Real.log dR := by
    let US : Matrix CS CS ℂ := hρS_psd.isHermitian.eigenvectorUnitary
    let evS : CS → ℝ := hρS_psd.isHermitian.eigenvalues
    have hUS_mul : USᴴ * US = 1 := Unitary.coe_star_mul_self hρS_psd.isHermitian.eigenvectorUnitary
    have hUS_mul' : US * USᴴ = 1 := Unitary.coe_mul_star_self hρS_psd.isHermitian.eigenvectorUnitary
    have hρS_spec : ρS = US * Matrix.diagonal (fun a => (evS a : ℂ)) * USᴴ := by
      simpa [US, evS, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
        using hρS_psd.isHermitian.spectral_theorem
    let Ubig : TensorOp m d q Λ := Matrix.of fun u v =>
      let p := eSR.symm u; let q' := eSR.symm v
      if p.2 = q'.2 then US p.1 q'.1 else 0
    let diagBig : TensorOp m d q Λ :=
      Matrix.diagonal fun u => ((evS (eSR.symm u).1 / dR : ℝ) : ℂ)
    have hUbig_u1 : Ubigᴴ * Ubig = 1 := by
      ext u v
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Ubig, Matrix.of_apply, Matrix.one_apply]
      rw [← Equiv.sum_comp eSR, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply]
      by_cases hr : (eSR.symm u).2 = (eSR.symm v).2
      · rw [Finset.sum_comm, Finset.sum_eq_single (eSR.symm u).2]
        · have hsum : (∑ a : CS, star (US a (eSR.symm u).1) * US a (eSR.symm v).1) =
              (USᴴ * US) (eSR.symm u).1 (eSR.symm v).1 := by
            simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
          simp only [hr, ↓reduceIte]
          rw [hsum, hUS_mul, Matrix.one_apply]
          by_cases ha : (eSR.symm u).1 = (eSR.symm v).1
          · have huv : u = v := eSR.symm.injective (Prod.ext ha hr); simp [ha, huv]
          · have huv : u ≠ v := fun h => ha (congrArg Prod.fst (congrArg eSR.symm h)); simp [ha, huv]
        · intro r _ hne; apply Finset.sum_eq_zero; intro a _; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · have huv : u ≠ v := fun h => hr (congrArg Prod.snd (congrArg eSR.symm h))
        rw [ite_eq_right_iff.mpr fun h => absurd h huv]
        apply Finset.sum_eq_zero; intro a _
        apply Finset.sum_eq_zero; intro r _
        by_cases h1 : r = (eSR.symm u).2
        · subst h1; simp [hr]
        · simp [h1]
    have hUbig_u2 : Ubig * Ubigᴴ = 1 := by
      ext u v
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Ubig, Matrix.of_apply, Matrix.one_apply]
      rw [← Equiv.sum_comp eSR, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply]
      by_cases hr : (eSR.symm u).2 = (eSR.symm v).2
      · rw [Finset.sum_comm, Finset.sum_eq_single (eSR.symm u).2]
        · have hsum : (∑ a : CS, US (eSR.symm u).1 a * star (US (eSR.symm v).1 a)) =
              (US * USᴴ) (eSR.symm u).1 (eSR.symm v).1 := by
            simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
          simp only [hr, ↓reduceIte]
          rw [hsum, hUS_mul', Matrix.one_apply]
          by_cases ha : (eSR.symm u).1 = (eSR.symm v).1
          · have huv : u = v := eSR.symm.injective (Prod.ext ha hr); simp [ha, huv]
          · have huv : u ≠ v := fun h => ha (congrArg Prod.fst (congrArg eSR.symm h)); simp [ha, huv]
        · intro r _ hne; apply Finset.sum_eq_zero; intro a _; simp [Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · have huv : u ≠ v := fun h => hr (congrArg Prod.snd (congrArg eSR.symm h))
        rw [ite_eq_right_iff.mpr fun h => absurd h huv]
        apply Finset.sum_eq_zero; intro a _
        apply Finset.sum_eq_zero; intro r _
        by_cases h1 : (eSR.symm u).2 = r
        · subst h1; simp [Ne.symm hr]
        · simp [h1]
    have hρ_diag : ρ = Ubig * diagBig * Ubigᴴ := by
      ext u v
      have hu : u = mergeSR (eSR.symm u).1 (eSR.symm u).2 := (eSR.apply_symm_apply u).symm
      have hv : v = mergeSR (eSR.symm v).1 (eSR.symm v).2 := (eSR.apply_symm_apply v).symm
      conv_lhs => rw [hu, hv, hρ_factor]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Ubig, diagBig, Matrix.of_apply,
        Matrix.diagonal_apply]
      have hsum_rhs :
          ∑ x : TensorConfig m d q Λ,
            (∑ w : TensorConfig m d q Λ,
              (if (eSR.symm u).2 = (eSR.symm w).2 then US (eSR.symm u).1 (eSR.symm w).1 else 0) *
              (if w = x then ((evS (eSR.symm w).1 / dR : ℝ) : ℂ) else 0)) *
            star (if (eSR.symm v).2 = (eSR.symm x).2 then US (eSR.symm v).1 (eSR.symm x).1 else 0) =
          if (eSR.symm u).2 = (eSR.symm v).2 then
            ((dR : ℂ)⁻¹) * (US * Matrix.diagonal (fun a => (evS a : ℂ)) * USᴴ) (eSR.symm u).1 (eSR.symm v).1
          else 0 := by
        have hinner : ∀ x : TensorConfig m d q Λ,
            (∑ w : TensorConfig m d q Λ,
              (if (eSR.symm u).2 = (eSR.symm w).2 then US (eSR.symm u).1 (eSR.symm w).1 else 0) *
              (if w = x then ((evS (eSR.symm w).1 / dR : ℝ) : ℂ) else 0)) =
            (if (eSR.symm u).2 = (eSR.symm x).2 then US (eSR.symm u).1 (eSR.symm x).1 else 0) *
              ((evS (eSR.symm x).1 / dR : ℝ) : ℂ) := fun x => by
          rw [Finset.sum_eq_single x]
          · simp
          · intro w _ hwx; simp [hwx]
          · intro hm; exact absurd (Finset.mem_univ x) hm
        simp_rw [hinner]
        rw [← Equiv.sum_comp eSR, Fintype.sum_prod_type]
        simp only [Equiv.symm_apply_apply]
        by_cases hr : (eSR.symm u).2 = (eSR.symm v).2
        · rw [ite_eq_left_iff.mpr fun h => absurd hr h, Finset.sum_comm,
            Finset.sum_eq_single (eSR.symm u).2]
          · simp only [hr, ↓reduceIte, Matrix.mul_apply, Matrix.diagonal_apply,
              Matrix.conjTranspose_apply, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.sum_eq_single a]
            · simp [div_eq_mul_inv]; ring
            · intro b _ hba; simp [hba]
            · intro hm; exact absurd (Finset.mem_univ a) hm
          · intro r _ hne; apply Finset.sum_eq_zero; intro a _; simp [Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [ite_eq_right_iff.mpr fun h => absurd h hr]
          apply Finset.sum_eq_zero; intro a _
          apply Finset.sum_eq_zero; intro r _
          by_cases h1 : (eSR.symm u).2 = r
          · subst h1; simp [Ne.symm hr]
          · simp [h1]
      rw [hsum_rhs, ← hρS_spec]
      by_cases hr : (eSR.symm u).2 = (eSR.symm v).2
      · simp only [hr, ↓reduceIte, ρS, Matrix.of_apply]
        have hdR_ne : (dR : ℂ) ≠ 0 := by exact_mod_cast hdR_pos.ne'
        field_simp [hdR_ne]
      · simp [hr]
    let S_ev : Finset ℝ :=
      Finset.univ.image hρ_psd.isHermitian.eigenvalues ∪
      Finset.univ.image (fun u : TensorConfig m d q Λ => evS (eSR.symm u).1 / dR)
    let p : Polynomial ℝ := Lagrange.interpolate S_ev id Real.log
    have hp : ∀ t ∈ S_ev, p.eval t = Real.log t := fun t ht =>
      Lagrange.eval_interpolate_at_node Real.log (Set.injOn_id _) ht
    have hlogρ : matLog ρ = Ubig * Matrix.diagonal (fun u => (Real.log (evS (eSR.symm u).1 / dR) : ℂ)) * Ubigᴴ := by
      have h1 : matLog ρ = Polynomial.aeval ρ p := by
        unfold matLog
        rw [← cfc_poly_eval_t72 hρ_psd.isHermitian p, hρ_psd.isHermitian.cfc_eq, hρ_psd.isHermitian.cfc_eq]
        unfold Matrix.IsHermitian.cfc; congr 2; ext k
        simp [hp _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))]
      have hpow : ∀ k : ℕ, ρ ^ k =
          Ubig * Matrix.diagonal (fun u => (((evS (eSR.symm u).1 / dR) ^ k : ℝ) : ℂ)) * Ubigᴴ := by
        intro k; induction k with
        | zero => simp [pow_zero, hUbig_u2]
        | succ k ih =>
          rw [pow_succ, ih]
          conv_lhs => rw [hρ_diag]
          calc Ubig * Matrix.diagonal (fun u => (((evS (eSR.symm u).1 / dR) ^ k : ℝ) : ℂ)) * Ubigᴴ *
                (Ubig * diagBig * Ubigᴴ)
              = Ubig * (Matrix.diagonal (fun u => (((evS (eSR.symm u).1 / dR) ^ k : ℝ) : ℂ)) * diagBig) * Ubigᴴ := by
                simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Ubigᴴ Ubig, hUbig_u1, Matrix.one_mul]
            _ = _ := by
                have hdm : Matrix.diagonal (fun u => (((evS (eSR.symm u).1 / dR) ^ k : ℝ) : ℂ)) * diagBig =
                    Matrix.diagonal (fun u => (((evS (eSR.symm u).1 / dR) ^ (k + 1) : ℝ) : ℂ)) := by
                  ext u v; by_cases huv : u = v
                  · subst huv; simp [diagBig, pow_succ]
                  · simp [diagBig, huv]
                rw [hdm]
      have haeval : ∀ q : Polynomial ℝ,
          Polynomial.aeval ρ q =
            Ubig * Matrix.diagonal (fun u => ((q.eval (evS (eSR.symm u).1 / dR) : ℝ) : ℂ)) * Ubigᴴ := by
        intro q; induction q using Polynomial.induction_on' with
        | add q1 q2 h1 h2 =>
          rw [map_add, h1, h2, ← Matrix.add_mul, ← Matrix.mul_add]
          have hda : Matrix.diagonal (fun u => ((q1.eval (evS (eSR.symm u).1 / dR) : ℝ) : ℂ)) +
              Matrix.diagonal (fun u => ((q2.eval (evS (eSR.symm u).1 / dR) : ℝ) : ℂ)) =
              Matrix.diagonal (fun u => (((q1 + q2).eval (evS (eSR.symm u).1 / dR) : ℝ) : ℂ)) := by
            ext u v; by_cases huv : u = v <;> simp [huv]
          rw [hda]
        | monomial k a =>
          simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
            Matrix.one_mul]
          rw [show (a : ℝ) • ρ ^ k = (a : ℂ) • ρ ^ k by ext i j; simp [Complex.real_smul],
            hpow k, ← Matrix.smul_mul, ← Matrix.mul_smul]
          have hds : (a : ℂ) • Matrix.diagonal (fun u => (((evS (eSR.symm u).1 / dR) ^ k : ℝ) : ℂ)) =
              Matrix.diagonal (fun u => (((Polynomial.monomial k a).eval (evS (eSR.symm u).1 / dR) : ℝ) : ℂ)) := by
            ext u v; by_cases huv : u = v
            · subst huv; simp [Polynomial.eval_monomial]
            · simp [huv]
          rw [hds]
      rw [h1, haeval p]
      have hdp : Matrix.diagonal (fun u => ((p.eval (evS (eSR.symm u).1 / dR) : ℝ) : ℂ)) =
          Matrix.diagonal (fun u => (Real.log (evS (eSR.symm u).1 / dR) : ℂ)) := by
        ext u v; by_cases huv : u = v
        · subst huv
          simp [hp _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))]
        · simp [huv]
      rw [hdp]
    have htr_val : Complex.re (ρ * matLog ρ).trace = ∑ a : CS, evS a * Real.log (evS a / dR) := by
      have hmul : ρ * matLog ρ =
          Ubig * Matrix.diagonal (fun u => ((evS (eSR.symm u).1 / dR * Real.log (evS (eSR.symm u).1 / dR) : ℝ) : ℂ)) * Ubigᴴ := by
        rw [hlogρ, hρ_diag]
        calc (Ubig * diagBig * Ubigᴴ) *
              (Ubig * Matrix.diagonal (fun u => (Real.log (evS (eSR.symm u).1 / dR) : ℂ)) * Ubigᴴ)
            = Ubig * (diagBig * Matrix.diagonal (fun u => (Real.log (evS (eSR.symm u).1 / dR) : ℂ))) * Ubigᴴ := by
              simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Ubigᴴ Ubig, hUbig_u1, Matrix.one_mul]
          _ = _ := by
              have hdm : diagBig * Matrix.diagonal (fun u => (Real.log (evS (eSR.symm u).1 / dR) : ℂ)) =
                  Matrix.diagonal (fun u => ((evS (eSR.symm u).1 / dR * Real.log (evS (eSR.symm u).1 / dR) : ℝ) : ℂ)) := by
                ext u v; by_cases huv : u = v
                · subst huv; simp [diagBig]
                · simp [diagBig, huv]
              rw [hdm]
      rw [hmul, Matrix.trace_mul_cycle, hUbig_u1, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
      simp only [Complex.ofReal_re]
      rw [← Equiv.sum_comp eSR, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_CR]
      field_simp [hdR_pos.ne']
    rw [htr_val]
    have hev_nn : ∀ a : CS, 0 ≤ evS a := fun a => hρS_psd.eigenvalues_nonneg a
    have hev_sum : ∑ a : CS, evS a = 1 := by
      have htr : ρS.trace = ∑ a : CS, (evS a : ℂ) := by
        rw [hρS_spec, Matrix.trace_mul_cycle, hUS_mul, Matrix.one_mul, Matrix.trace_diagonal]
      have hre := congrArg Complex.re (hρS_tr.symm.trans htr)
      simpa [Complex.re_sum] using hre.symm
    have hev_le1 : ∀ a : CS, evS a ≤ 1 := fun a => by
      rw [← hev_sum]
      exact Finset.single_le_sum (fun b _ => hev_nn b) (Finset.mem_univ a)
    have hterm_le : ∀ a : CS, evS a * Real.log (evS a / dR) ≤ evS a * (-Real.log dR) := fun a => by
      by_cases ha : evS a = 0
      · simp [ha]
      · have hapos : 0 < evS a := lt_of_le_of_ne (hev_nn a) (Ne.symm ha)
        rw [Real.log_div hapos.ne' hdR_pos.ne']
        have hlog_le0 : Real.log (evS a) ≤ 0 := Real.log_nonpos hapos.le (hev_le1 a)
        nlinarith
    calc ∑ a : CS, evS a * Real.log (evS a / dR)
        ≤ ∑ a : CS, evS a * (-Real.log dR) := Finset.sum_le_sum fun a _ => hterm_le a
      _ = (∑ a : CS, evS a) * (-Real.log dR) := (Finset.sum_mul ..).symm
      _ = -Real.log dR := by rw [hev_sum, one_mul]
  change relEnt ρ σ₀ ≤ _
  unfold relEnt
  rw [sub_eq_add_neg, Matrix.mul_add, Matrix.trace_add, Complex.add_re, hlogσ₀,
    Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hρ_tr, smul_eq_mul, mul_one,
    Complex.ofReal_re]
  have hlogdR : Real.log dR = ((q * R_pairs.card : ℕ) : ℝ) * Real.log 2 := by
    dsimp only [dR]; rw [Real.log_pow]
  have hdiff_card : (m * q * Λ.card : ℝ) - ((q * R_pairs.card : ℕ) : ℝ) = (q : ℝ) * (S_pairs.card : ℝ) := by
    have h1 : (S_pairs.card : ℝ) + (R_pairs.card : ℝ) = (m : ℝ) * (Λ.card : ℝ) := by exact_mod_cast hR_card
    push_cast; nlinarith
  have hcomb : (m * q * Λ.card : ℝ) * Real.log 2 - Real.log dR = (q : ℝ) * Real.log 2 * (S_pairs.card : ℝ) := by
    rw [hlogdR]; linear_combination Real.log 2 * hdiff_card
  linarith [hρ_ent_le, hcomb]

set_option maxHeartbeats 600000 in
/-- **Product-state base case (`D = 0` on `m` copies)**:
for any `m ≥ 1`, `d ≥ 1`, `Λ : Finset (Site d)`, and Hermitian unit-HS `Y₀ : TensorOp m d q Λ`,
`relEnt (Y₀ * Y₀) (gibbsState 0) ≤ (q * log 2 + 2 * (2 + log 2)) * ∑ c, ∑ x ∈ Λ, ‖embedCopySuperOp c (bellQ x) Y₀‖₂²`. -/
theorem base_case_zero_tensor_l2_lsi {m d q : ℕ} (hd : 1 ≤ d) (Λ : Finset (Site d))
    (RD : RankDoublingInputs) (Y₀ : TensorOp m d q Λ)
    (hY₀ : Y₀.IsHermitian) (hY₀_norm : hsNorm Y₀ = 1) :
    relEnt (Y₀ * Y₀) (gibbsState (0 : TensorOp m d q Λ)) ≤
      ((q : ℝ) * Real.log 2 + 2 * (2 + Real.log 2)) *
        ∑ c : Fin m, ∑ x ∈ Λ,
          (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj x) Y₀)) ^ 2 := by
  haveI : Nonempty (Config d q Λ) := ⟨fun _ => ⟨0, by positivity⟩⟩
  haveI : Nonempty (TensorConfig m d q Λ) := ⟨fun _ _ => ⟨0, by positivity⟩⟩
  let i0 : Fin d := ⟨0, hd⟩
  let M : ℕ := 1 + 2 * ∑ x ∈ Λ, Int.natAbs (x i0)
  let shiftSite : Fin m → Site d → Site d := fun c x j =>
    if j = i0 then x j + (c.val : ℤ) * (M : ℤ) else x j
  have hshift_inj : ∀ c₁ c₂ : Fin m, ∀ x₁ ∈ Λ, ∀ x₂ ∈ Λ,
      shiftSite c₁ x₁ = shiftSite c₂ x₂ → c₁ = c₂ ∧ x₁ = x₂ := by
    intro c₁ c₂ x₁ hx₁ x₂ hx₂ heq
    have h0 := congrFun heq i0
    simp only [shiftSite, ↓reduceIte] at h0
    have hb1 : |(x₁ i0 : ℤ)| ≤ (∑ x ∈ Λ, Int.natAbs (x i0) : ℤ) := by
      have hle : Int.natAbs (x₁ i0) ≤ ∑ x ∈ Λ, Int.natAbs (x i0) :=
        Finset.single_le_sum (f := fun x : Site d => Int.natAbs (x i0)) (fun _ _ => Nat.zero_le _) hx₁
      have : (Int.natAbs (x₁ i0) : ℤ) = |x₁ i0| := Int.natCast_natAbs (x₁ i0)
      rw [← this]; exact_mod_cast hle
    have hb2 : |(x₂ i0 : ℤ)| ≤ (∑ x ∈ Λ, Int.natAbs (x i0) : ℤ) := by
      have hle : Int.natAbs (x₂ i0) ≤ ∑ x ∈ Λ, Int.natAbs (x i0) :=
        Finset.single_le_sum (f := fun x : Site d => Int.natAbs (x i0)) (fun _ _ => Nat.zero_le _) hx₂
      have : (Int.natAbs (x₂ i0) : ℤ) = |x₂ i0| := Int.natCast_natAbs (x₂ i0)
      rw [← this]; exact_mod_cast hle
    have hM_gt : |x₁ i0 - x₂ i0| < (M : ℤ) := by
      have htri := abs_sub (x₁ i0) (x₂ i0)
      have hM_eq : (M : ℤ) = 1 + 2 * (∑ x ∈ Λ, Int.natAbs (x i0) : ℤ) := by dsimp only [M]; push_cast; rfl
      linarith
    have hc_eq : c₁ = c₂ := by
      apply Fin.ext; by_contra hne
      have hdiff : ((c₂.val : ℤ) - (c₁.val : ℤ)) * (M : ℤ) = x₁ i0 - x₂ i0 := by linarith
      have habs : |(c₂.val : ℤ) - (c₁.val : ℤ)| * (M : ℤ) = |x₁ i0 - x₂ i0| := by
        rw [← abs_of_nonneg (Int.natCast_nonneg M), ← abs_mul, hdiff]
      have hge1 : 1 ≤ |(c₂.val : ℤ) - (c₁.val : ℤ)| := by
        have hnz : (c₂.val : ℤ) - (c₁.val : ℤ) ≠ 0 := by omega
        exact Int.one_le_abs hnz
      have hM_pos : (0 : ℤ) < (M : ℤ) := by dsimp only [M]; omega
      nlinarith
    subst hc_eq
    refine ⟨rfl, funext fun j => ?_⟩
    have hj := congrFun heq j
    dsimp only [shiftSite] at hj
    by_cases hji : j = i0
    · subst hji; simp only [↓reduceIte] at hj; linarith
    · simpa [hji] using hj
  let Λm : Finset (Site d) := (Finset.univ ×ˢ Λ).image (fun p : Fin m × Site d => shiftSite p.1 p.2)
  classical
  let projOf : Site d → TensorSuperOp m d q Λ := fun z =>
    if h : ∃ p : Fin m × Site d, p.2 ∈ Λ ∧ shiftSite p.1 p.2 = z then
      embedCopySuperOp (Classical.choose h).1 (bellProj (Classical.choose h).2)
    else LinearMap.id
  have hprojOf_shift : ∀ (c : Fin m) {x : Site d} (hx : x ∈ Λ),
      projOf (shiftSite c x) = embedCopySuperOp c (bellProj x) := by
    intro c x hx
    have hex : ∃ p : Fin m × Site d, p.2 ∈ Λ ∧ shiftSite p.1 p.2 = shiftSite c x :=
      ⟨(c, x), hx, rfl⟩
    dsimp only [projOf]
    split_ifs
    · have hsp := Classical.choose_spec hex
      have hEq := hshift_inj (Classical.choose hex).1 c (Classical.choose hex).2 hsp.1 x hx hsp.2
      rw [hEq.1, hEq.2]
  have hprojOf_herm : ∀ z : Site d, PreservesHermitian (projOf z) := fun z => by
    dsimp only [projOf]; split_ifs
    · exact embedCopySuperOp_preservesHermitian _ (bellProj_preservesHermitian _)
    · exact fun _ => rfl
  have hprojOf_idem : ∀ z : Site d, ∀ M : TensorOp m d q Λ, projOf z (projOf z M) = projOf z M := fun z M => by
    dsimp only [projOf]; split_ifs
    · rw [← LinearMap.comp_apply, ← embedCopySuperOp_comp]
      congr 2; ext A a b; exact congrFun (congrFun (bellProj_idem _ A) a) b
    · rfl
  have hprojOf_symm : ∀ z : Site d, ∀ A B : TensorOp m d q Λ,
      hsInner (projOf z A) B = hsInner A (projOf z B) := fun z A B => by
    dsimp only [projOf]; split_ifs
    · exact embedCopySuperOp_bellProj_symm _ _ A B
    · rfl
  have hprojOf_comm : ∀ z₁ z₂ : Site d, ∀ M : TensorOp m d q Λ,
      projOf z₁ (projOf z₂ M) = projOf z₂ (projOf z₁ M) := fun z₁ z₂ M => by
    dsimp only [projOf]; split_ifs with h1 h2
    · by_cases hc : (Classical.choose h1).1 = (Classical.choose h2).1
      · rw [hc, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
          ← embedCopySuperOp_comp, ← embedCopySuperOp_comp]
        congr 2; ext A a b; exact congrFun (congrFun (bellProj_comm _ _ A) a) b
      · rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, embedCopySuperOp_comm_of_ne hc]
    · rfl
    · rfl
    · rfl
  let ω : TensorOp m d q Λ := tensorProdOp (m := m) (bellState Λ)
  have hω_herm : ω.IsHermitian := by
    change (prodMat (fun _ => bellState Λ))ᴴ = prodMat (fun _ => bellState Λ)
    rw [prodMat_conjTranspose]; congr 1; funext c
    unfold bellState; rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_inv₀,
      Complex.star_def, Complex.conj_ofReal]
  have hω_norm : hsNorm ω = 1 := by
    have hsq : (hsNorm ω) ^ 2 = 1 := by
      rw [hsNorm_sq]
      change Complex.re ((prodMat (fun _ => bellState Λ))ᴴ * prodMat (fun _ => bellState Λ)).trace = 1
      rw [prodMat_conjTranspose, prodMat_mul, prodMat_trace]
      have hterm : ((bellState (d := d) (q := q) Λ)ᴴ * bellState (d := d) (q := q) Λ).trace = 1 := by
        unfold bellState
        rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
          Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
          ← pow_mul]
        have hst : star (((Real.sqrt ((2 : ℝ) ^ (q * Λ.card))) : ℂ)⁻¹) = ((Real.sqrt ((2 : ℝ) ^ (q * Λ.card))) : ℂ)⁻¹ := by
          simp
        rw [smul_eq_mul, smul_eq_mul, hst, ← mul_assoc, ← mul_inv, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (by positivity)]
        have hcast : (((2 ^ (q * Λ.card) : ℕ) : ℂ)) = (((2 : ℝ) ^ (q * Λ.card) : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast]
        exact inv_mul_cancel₀ (by positivity)
      simp [hterm]
    nlinarith [hsNorm_nonneg_mat ω]
  have hω_eq_sc : ω = ((Real.sqrt ((2 : ℝ) ^ (m * q * Λ.card)))⁻¹ : ℂ) • (1 : TensorOp m d q Λ) := by
    have hprod_sc : prodMat (fun _ : Fin m => bellState Λ) =
        (((Real.sqrt ((2 : ℝ) ^ (q * Λ.card)))⁻¹ : ℂ) ^ m) • (1 : TensorOp m d q Λ) := by
      rw [← prodMat_one]; ext u v
      simp only [prodMat, bellState, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    change prodMat (fun _ : Fin m => bellState Λ) = _
    rw [hprod_sc]; congr 1
    have hpow : (Real.sqrt ((2 : ℝ) ^ (q * Λ.card))) ^ m = Real.sqrt ((2 : ℝ) ^ (m * q * Λ.card)) := by
      have hgen : ∀ k : ℕ, ∀ a : ℝ, 0 ≤ a → (Real.sqrt a) ^ k = Real.sqrt (a ^ k) := by
        intro k a ha; induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, pow_succ, ih, ← Real.sqrt_mul (pow_nonneg ha k)]
      rw [hgen m _ (by positivity), ← pow_mul]; congr 2; ring
    have hinv_c : (((Real.sqrt ((2 : ℝ) ^ (q * Λ.card))) : ℂ)⁻¹) ^ m =
        ((((Real.sqrt ((2 : ℝ) ^ (q * Λ.card))) ^ m : ℝ) : ℂ))⁻¹ := by
      rw [inv_pow, ← Complex.ofReal_pow]
    rw [hinv_c, hpow]
  let E : CommutingExcitationSpace d Λm :=
    { V := HermTensorOp m d q Λ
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
      P z :=
        { toFun := fun X => ⟨projOf z X.1, by
            change (projOf z X.1).IsHermitian
            rw [Matrix.IsHermitian, ← hprojOf_herm z, X.2.eq]⟩
          map_add' := fun X Y => Subtype.ext (map_add (projOf z) X.1 Y.1)
          map_smul' := fun c X => Subtype.ext (by
            change projOf z ((c : ℂ) • X.1) = (c : ℂ) • projOf z X.1
            rw [map_smul]) }
      P_idem z X := Subtype.ext (hprojOf_idem z X.1)
      P_symm z X Y := by
        change Complex.re (hsInner (projOf z X.1) Y.1) = Complex.re (hsInner X.1 (projOf z Y.1))
        rw [hprojOf_symm]
      P_comm z₁ z₂ X := Subtype.ext (hprojOf_comm z₁ z₂ X.1)
      omega := ⟨ω, hω_herm⟩
      omega_norm := by
        change Complex.re (hsInner ω ω) = 1
        rw [show Complex.re (hsInner ω ω) = Complex.re (ωᴴ * ω).trace from rfl, ← hsNorm_sq,
          hω_norm, one_pow]
      P_omega z hz := Subtype.ext (by
        obtain ⟨⟨c, x⟩, hcx, rfl⟩ := Finset.mem_image.mp hz
        have hx : x ∈ Λ := (Finset.mem_product.mp hcx).2
        change projOf (shiftSite c x) ω = ω
        rw [hprojOf_shift c hx]
        dsimp only [ω]
        rw [tensorProdOp_eq_prodMat, embedCopySuperOp_apply_prodMat]
        congr 1; funext c'; by_cases h : c' = c
        · subst h; simp [bellProj_bellState hx]
        · simp [h])
      joint_vacuum X hfix := by
        have hfix_all : ∀ (c : Fin m) {x : Site d} (hx : x ∈ Λ),
            embedCopySuperOp c (bellProj x) X.1 = X.1 := fun c x hx => by
          have hz : shiftSite c x ∈ Λm :=
            Finset.mem_image.mpr ⟨(c, x), Finset.mem_product.mpr ⟨Finset.mem_univ c, hx⟩, rfl⟩
          have h1 := congrArg Subtype.val (hfix (shiftSite c x) hz)
          simpa [hprojOf_shift c hx] using h1
        let u0 : TensorConfig m d q Λ := fun _ _ => ⟨0, by positivity⟩
        have hX_sc : X.1 = (X.1 u0 u0) • (1 : TensorOp m d q Λ) := by
          ext u v
          simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          by_cases huv : u = v
          · subst huv
            rw [ite_eq_left_iff.mpr fun h => absurd rfl h, mul_one]
            have hstep : ∀ (S : Finset (Fin m × ↥Λ)) (w : TensorConfig m d q Λ),
                X.1 w w = X.1 (fun c i => if (c, i) ∈ S then ⟨0, by positivity⟩ else w c i)
                  (fun c i => if (c, i) ∈ S then ⟨0, by positivity⟩ else w c i) := by
              intro S
              induction S using Finset.cons_induction with
              | empty => intro w; simp
              | cons p S hp ih =>
                intro w
                rcases p with ⟨c, x⟩
                let w1 : TensorConfig m d q Λ := fun c' i' =>
                  if (c', i') ∈ S then ⟨0, by positivity⟩ else w c' i'
                have h1 := ih w
                have h2 := (embedCopySuperOp_bellProj_entry c x.2 (hfix_all c x.2) w1 w1).2 (w1 c x)
                have hupd1 : Function.update w1 c (Function.update (w1 c) x (w1 c x)) = w1 := by
                  funext c' i'; by_cases hc : c' = c
                  · subst hc; simp [Function.update_eq_self]
                  · simp [Function.update_of_ne hc]
                have hupd2 : Function.update w1 c (Function.update (w1 c) x ⟨0, by positivity⟩) =
                    fun c' i' => if (c', i') ∈ Finset.cons (c, x) S hp then ⟨0, by positivity⟩ else w c' i' := by
                  funext c' i'; by_cases hc : c' = c
                  · subst hc; simp only [Function.update_self]
                    by_cases hx : i' = x
                    · subst hx; simp
                    · simp [w1, hx]
                  · simp [w1, hc]
                rw [hupd1, hupd2] at h2
                exact h1.trans h2
            simpa [u0] using hstep Finset.univ u
          · rw [ite_eq_right_iff.mpr fun h => absurd h huv, mul_zero]
            obtain ⟨c, x, hne⟩ : ∃ (c : Fin m) (x : Λ), u c x ≠ v c x := by
              by_contra hall; push_neg at hall
              exact huv (funext fun c => funext fun x => hall c x)
            exact (embedCopySuperOp_bellProj_entry c x.2 (hfix_all c x.2) u v).1 hne
        have hreal : X.1 u0 u0 = (Complex.re (X.1 u0 u0) : ℂ) := by
          have hdiag := congrFun (congrFun X.2.eq u0) u0
          simp only [Matrix.conjTranspose_apply, Complex.star_def] at hdiag
          apply Complex.ext
          · rfl
          · have him := congrArg Complex.im hdiag
            simp only [Complex.conj_im] at him
            simp only [Complex.ofReal_im]; linarith
        refine ⟨Complex.re (X.1 u0 u0) * Real.sqrt ((2 : ℝ) ^ (m * q * Λ.card)), Subtype.ext ?_⟩
        change X.1 = ((Complex.re (X.1 u0 u0) * Real.sqrt ((2 : ℝ) ^ (m * q * Λ.card)) : ℝ) : ℂ) • ω
        rw [hω_eq_sc, smul_smul]
        conv_lhs => rw [hX_sc, hreal]
        congr 1
        have hpos : 0 < Real.sqrt ((2 : ℝ) ^ (m * q * Λ.card)) := Real.sqrt_pos.mpr (by positivity)
        push_cast; field_simp [hpos.ne'] }
  let σ₀ : TensorOp m d q Λ := gibbsState (0 : TensorOp m d q Λ)
  have hσ₀_pd : σ₀.PosDef := gibbsState_posDef Matrix.isHermitian_zero
  have hσ₀_tr : σ₀.trace = 1 := gibbsState_trace_one Matrix.isHermitian_zero
  have hcard_tc : (Fintype.card (TensorConfig m d q Λ) : ℝ) = (2 : ℝ) ^ (m * q * Λ.card) := by
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      ← pow_mul, ← pow_mul]
    push_cast; congr 1; ring
  have hlogσ₀ : -matLog σ₀ = (((m * q * Λ.card : ℝ) * Real.log 2 : ℝ) : ℂ) • (1 : TensorOp m d q Λ) := by
    dsimp only [σ₀]
    rw [matLog_gibbsState_zero, hcard_tc, Real.log_pow]
    ext a b; simp [Matrix.smul_apply]
  let Fent : E.V → ℝ := fun v => homEnt σ₀ v.1
  let gradF : E.V → E.V := fun v =>
    ⟨matLog (v.1 * v.1) * v.1 + ((1 / 2 : ℂ)) • ((-matLog σ₀) * v.1 + v.1 * (-matLog σ₀)), by
      change (matLog (v.1 * v.1) * v.1 + ((1 / 2 : ℂ)) • ((-matLog σ₀) * v.1 + v.1 * (-matLog σ₀))).IsHermitian
      have hvv : (v.1 * v.1).IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, v.2.eq]
      have hlvv : (matLog (v.1 * v.1)).IsHermitian := cfc_real_isHermitian hvv Real.log
      have hcomm_v : matLog (v.1 * v.1) * v.1 = v.1 * matLog (v.1 * v.1) := matLog_sq_comm_t72 v.2
      have hlσ : (matLog σ₀).IsHermitian := cfc_real_isHermitian hσ₀_pd.isHermitian Real.log
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hlvv.eq, v.2.eq,
        hcomm_v, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_neg, hlσ.eq, v.2.eq]
      have hhalf : star ((1 / 2 : ℂ)) = (1 / 2 : ℂ) := by norm_num
      rw [hhalf, add_comm ((-matLog σ₀) * v.1) (v.1 * (-matLog σ₀))]⟩
  have hω_sq : ω * ω = σ₀ := by
    rw [hω_eq_sc, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    dsimp only [σ₀]
    rw [gibbsState_zero_eq]
    congr 1
    have hcard_c : (Fintype.card (TensorConfig m d q Λ) : ℂ) = (((2 : ℝ) ^ (m * q * Λ.card) : ℝ) : ℂ) := by
      exact_mod_cast hcard_tc
    rw [hcard_c, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by positivity), Complex.ofReal_inv]
  have hF0 : Fent 0 = 0 := by change homEnt σ₀ (0 : TensorOp m d q Λ) = 0; simp [homEnt, hsNorm_zero]
  have hFsmul : ∀ (c : ℝ) (v : E.V), Fent (c • v) = c ^ 2 * Fent v := fun c v =>
    homEnt_smul_real_t72 σ₀ v.1 c
  have hFom : Fent E.omega = 0 := by
    change homEnt σ₀ ω = 0
    unfold homEnt
    rw [hω_norm, ite_eq_right_iff.mpr (by norm_num)]
    dsimp only; rw [one_pow, Complex.ofReal_one, inv_one, one_smul, hω_sq, sub_self,
      Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
  have hGom : gradF E.omega = 0 := Subtype.ext (by
    change matLog (ω * ω) * ω + ((1 / 2 : ℂ)) • ((-matLog σ₀) * ω + ω * (-matLog σ₀)) = 0
    have hcomm : matLog σ₀ * ω = ω * matLog σ₀ := by rw [← hω_sq]; exact matLog_sq_comm_t72 hω_herm
    rw [hω_sq, Matrix.neg_mul, Matrix.mul_neg, ← hcomm]; ext a b; simp; ring)
  have hGneg : gradF (-E.omega) = 0 := Subtype.ext (by
    change matLog ((-ω) * (-ω)) * (-ω) + ((1 / 2 : ℂ)) • ((-matLog σ₀) * (-ω) + (-ω) * (-matLog σ₀)) = 0
    have hcomm : matLog σ₀ * ω = ω * matLog σ₀ := by rw [← hω_sq]; exact matLog_sq_comm_t72 hω_herm
    rw [neg_mul_neg, hω_sq, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg, neg_neg, ← hcomm]
    ext a b; simp; ring)
  have hRank : ∀ X Z : E.V,
      Fent (X + Z) ≤ Fent X +
        (if E.norm X = 0 then 0 else 2 * E.norm X * E.inner Z (gradF ((E.norm X)⁻¹ • X))) +
        Fent Z + (2 + Real.log 2) * E.normSq Z := fun X Z => by
    have hn_eq : ∀ W : E.V, E.norm W = hsNorm W.1 := fun W => by
      change Real.sqrt (Complex.re (hsInner W.1 W.1)) = hsNorm W.1; rfl
    have hsq_eq : ∀ W : E.V, E.normSq W = (hsNorm W.1) ^ 2 := fun W => by
      change Complex.re (hsInner W.1 W.1) = (hsNorm W.1) ^ 2
      rw [hsNorm_sq]; rfl
    have hsmul_val : ∀ (r : ℝ) (W : E.V), (r • W).1 = (r : ℂ) • W.1 := fun r W => by
      change r • W.1 = (r : ℂ) • W.1; ext a b; simp [Complex.real_smul]
    have hrd := rank_doubling_gen RD σ₀ X.1 Z.1 hσ₀_pd hσ₀_tr X.2 Z.2
    change homEnt σ₀ (X.1 + Z.1) ≤
      homEnt σ₀ X.1 +
      (if E.norm X = 0 then 0 else 2 * E.norm X * Complex.re (hsInner Z.1 (gradF ((E.norm X)⁻¹ • X)).1)) +
      homEnt σ₀ Z.1 + (2 + Real.log 2) * E.normSq Z
    simp only [hn_eq, hsq_eq, gradF, hsmul_val, Complex.ofReal_inv]
    exact hrd
  have hGrad : ∀ i ∈ Λm, ∀ X : E.V, E.P i X = X → E.norm X = 1 →
      E.norm (E.Q i (gradF X)) ≤
        0 * Real.sqrt (∑ j ∈ ball Λm i 0, E.normSq (E.Q j X)) + 0 := by
    intro i hi X hPX _
    obtain ⟨⟨c, x⟩, hcx, rfl⟩ := Finset.mem_image.mp hi
    have hx : x ∈ Λ := (Finset.mem_product.mp hcx).2
    have hXfix : embedCopySuperOp c (bellProj x) X.1 = X.1 := by
      have h1 := congrArg Subtype.val hPX
      simpa [E, hprojOf_shift c hx] using h1
    have hXcomm := (embedCopySuperOp_bellProj_fixed_iff c hx X.1).mp hXfix
    have hGcomm : ∀ u : Fin (4 ^ q),
        embedCopy c (onSitePauli hx u) * (gradF X).1 = (gradF X).1 * embedCopy c (onSitePauli hx u) := by
      intro u
      set Pu := embedCopy c (onSitePauli hx u)
      have hXX : (X.1 * X.1).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, X.2.eq]
      let S_ev : Finset ℝ := Finset.univ.image hXX.eigenvalues
      let p : Polynomial ℝ := Lagrange.interpolate S_ev id Real.log
      have hp : ∀ t ∈ S_ev, p.eval t = Real.log t := fun t ht =>
        Lagrange.eval_interpolate_at_node Real.log (Set.injOn_id _) ht
      have hlog : matLog (X.1 * X.1) = Polynomial.aeval (X.1 * X.1) p := by
        unfold matLog
        rw [← cfc_poly_eval_t72 hXX p, hXX.cfc_eq, hXX.cfc_eq]
        unfold Matrix.IsHermitian.cfc; congr 2; ext k
        simp [hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))]
      have hXX_comm : Pu * (X.1 * X.1) = (X.1 * X.1) * Pu := by
        calc Pu * (X.1 * X.1) = (Pu * X.1) * X.1 := (Matrix.mul_assoc ..).symm
          _ = (X.1 * Pu) * X.1 := by rw [hXcomm u]
          _ = X.1 * (Pu * X.1) := Matrix.mul_assoc ..
          _ = X.1 * (X.1 * Pu) := by rw [hXcomm u]
          _ = (X.1 * X.1) * Pu := (Matrix.mul_assoc ..).symm
      have hpow_comm : ∀ k : ℕ, Pu * (X.1 * X.1) ^ k = (X.1 * X.1) ^ k * Pu := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ]
          calc Pu * ((X.1 * X.1) ^ k * (X.1 * X.1))
              = (Pu * (X.1 * X.1) ^ k) * (X.1 * X.1) := (Matrix.mul_assoc ..).symm
            _ = ((X.1 * X.1) ^ k * Pu) * (X.1 * X.1) := by rw [ih]
            _ = (X.1 * X.1) ^ k * (Pu * (X.1 * X.1)) := Matrix.mul_assoc ..
            _ = (X.1 * X.1) ^ k * ((X.1 * X.1) * Pu) := by rw [hXX_comm]
            _ = (X.1 * X.1) ^ k * (X.1 * X.1) * Pu := (Matrix.mul_assoc ..).symm
      have hlog_comm : Pu * matLog (X.1 * X.1) = matLog (X.1 * X.1) * Pu := by
        rw [hlog]
        induction p using Polynomial.induction_on' with
        | add p1 p2 h1 h2 => rw [map_add, Matrix.mul_add, Matrix.add_mul, h1, h2]
        | monomial k a =>
          simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
            Matrix.one_mul, Matrix.mul_smul, hpow_comm k]
      change Pu * (matLog (X.1 * X.1) * X.1 + ((1 / 2 : ℂ)) • ((-matLog σ₀) * X.1 + X.1 * (-matLog σ₀))) =
        (matLog (X.1 * X.1) * X.1 + ((1 / 2 : ℂ)) • ((-matLog σ₀) * X.1 + X.1 * (-matLog σ₀))) * Pu
      rw [hlogσ₀]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_add, Matrix.add_mul]
      congr 1
      · calc Pu * (matLog (X.1 * X.1) * X.1)
            = (Pu * matLog (X.1 * X.1)) * X.1 := (Matrix.mul_assoc ..).symm
          _ = (matLog (X.1 * X.1) * Pu) * X.1 := by rw [hlog_comm]
          _ = matLog (X.1 * X.1) * (Pu * X.1) := Matrix.mul_assoc ..
          _ = matLog (X.1 * X.1) * (X.1 * Pu) := by rw [hXcomm u]
          _ = matLog (X.1 * X.1) * X.1 * Pu := (Matrix.mul_assoc ..).symm
      · rw [hXcomm u]
    have hGfix : embedCopySuperOp c (bellProj x) (gradF X).1 = (gradF X).1 :=
      (embedCopySuperOp_bellProj_fixed_iff c hx (gradF X).1).mpr hGcomm
    have hQ0 : E.Q (shiftSite c x) (gradF X) = 0 := Subtype.ext (by
      change (gradF X).1 - projOf (shiftSite c x) (gradF X).1 = 0
      rw [hprojOf_shift c hx, hGfix, sub_self])
    rw [hQ0]
    have h0 : E.norm (0 : E.V) = 0 := by
      change Real.sqrt (Complex.re (hsInner (0 : TensorOp m d q Λ) 0)) = 0
      simp [hsInner]
    rw [h0]; linarith
  have hLeaf : ∀ S : Finset (Site d), S ⊆ Λm → ∀ V : E.V,
      (∀ i ∈ S, E.Q i V = V) → (∀ i ∈ Λm \ S, E.P i V = V) → E.norm V = 1 →
      Fent V ≤ ((q : ℝ) * Real.log 2) * (S.card : ℝ) := by
    intro S hSsub V _ hPvac hVnorm
    have hVhs : hsNorm V.1 = 1 := by
      change Real.sqrt (Complex.re (hsInner V.1 V.1)) = 1 at hVnorm; exact hVnorm
    let S_pairs : Finset (Fin m × ↥Λ) :=
      Finset.univ.filter (fun p : Fin m × ↥Λ => shiftSite p.1 p.2.1 ∈ S)
    have hS_card : S_pairs.card = S.card := by
      refine Finset.card_bij (fun p _ => shiftSite p.1 p.2.1) ?_ ?_ ?_
      · intro p hp; exact (Finset.mem_filter.mp hp).2
      · intro p₁ _ p₂ _ heq
        have h := hshift_inj p₁.1 p₂.1 p₁.2.1 p₁.2.2 p₂.2.1 p₂.2.2 heq
        exact Prod.ext h.1 (Subtype.ext h.2)
      · intro z hz
        obtain ⟨⟨c, x⟩, hcx, rfl⟩ := Finset.mem_image.mp (hSsub hz)
        exact ⟨(c, ⟨x, (Finset.mem_product.mp hcx).2⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩
    have hF_eq : Fent V = relEnt (V.1 * V.1) σ₀ := homEnt_eq_relEnt_t72 hVhs
    rw [hF_eq, ← hS_card]
    refine leaf_zero_ent_le S_pairs V.1 V.2 hVhs fun p hp => ?_
    have hz_mem : shiftSite p.1 p.2.1 ∈ Λm \ S := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr
        ⟨(p.1, p.2.1), Finset.mem_product.mpr ⟨Finset.mem_univ p.1, p.2.2⟩, rfl⟩, ?_⟩
      intro hzS; exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzS⟩)
    have h1 := congrArg Subtype.val (hPvac (shiftSite p.1 p.2.1) hz_mem)
    simpa [E, hprojOf_shift p.1 p.2.2] using h1
  have htree := proof_core_excitation_comparison_and_entropy_splitting.2.2.2.1
    d Λm E Fent gradF 0 0 ((q : ℝ) * Real.log 2) 0
    le_rfl le_rfl (mul_nonneg (Nat.cast_nonneg q) (Real.log_nonneg (by norm_num)))
    hF0 hFsmul hFom hGom hGneg hRank hGrad hLeaf ⟨Y₀, hY₀⟩
  have hF_Y₀ : Fent ⟨Y₀, hY₀⟩ = relEnt (Y₀ * Y₀) σ₀ := homEnt_eq_relEnt_t72 hY₀_norm
  have hnum_eq : E.numEnergy ⟨Y₀, hY₀⟩ =
      ∑ c : Fin m, ∑ x ∈ Λ, (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj x) Y₀)) ^ 2 := by
    change ∑ i ∈ (Finset.univ ×ˢ Λ).image (fun p : Fin m × Site d => shiftSite p.1 p.2),
        Complex.re (hsInner (Y₀ - projOf i Y₀) (Y₀ - projOf i Y₀)) = _
    rw [Finset.sum_image (fun p₁ hp₁ p₂ hp₂ heq => by
        have h := hshift_inj p₁.1 p₂.1 p₁.2 (Finset.mem_product.mp hp₁).2 p₂.2 (Finset.mem_product.mp hp₂).2 heq
        exact Prod.ext h.1 h.2),
      Finset.sum_product]
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro x hx
    rw [hprojOf_shift c hx, show Complex.re (hsInner (Y₀ - embedCopySuperOp c (bellProj x) Y₀)
        (Y₀ - embedCopySuperOp c (bellProj x) Y₀)) =
      (hsNorm (Y₀ - embedCopySuperOp c (bellProj x) Y₀)) ^ 2 by rw [hsNorm_sq]; rfl]
    congr 2
    rw [embedCopySuperOp_sub, embedCopySuperOp_id]; rfl
  rw [hF_Y₀, hnum_eq] at htree
  simpa only [zero_mul, add_zero] using htree

end ZeroBaseCase

/-! ### Section 3: Quasilocal Norm Algebra and Pointwise Action–Energy Bound -/

section QuasilocalNormAlgebra

lemma ball_eq_univ_of_diam_le {d : ℕ} {Λ : Finset (Site d)} {x : Site d} (hx : x ∈ Λ)
    {r : ℕ} (hr : diam Λ ≤ r) : ball Λ x r = Λ := by
  ext z
  simp only [ball, Finset.mem_filter, and_iff_left_iff_imp]
  intro hz
  have hle : l1Dist x z ≤ diam Λ := by
    unfold diam
    exact Finset.le_sup (f := fun p : Site d × Site d => l1Dist p.1 p.2) (b := (x, z))
      (Finset.mem_product.mpr ⟨hx, hz⟩)
  exact le_trans hle hr

lemma superOpSupportedIn_univ {d q : ℕ} (Λ : Finset (Site d)) (Φ : SuperOp d q Λ) :
    SuperOpSupportedIn Λ (Finset.Subset.refl Λ) Φ := by
  refine ⟨Φ, fun A B => ?_⟩
  have hA : embedOp (Finset.Subset.refl Λ) A = A := by
    ext a b; simp [embedOp]
  have hΦA : embedOp (Finset.Subset.refl Λ) (Φ A) = Φ A := by
    ext a b; simp [embedOp]
  have hB : ∃ c : ℂ, embedOp (Finset.sdiff_subset (s := Λ) (t := Λ)) B = c • (1 : Op d q Λ) := by
    have hem : Λ \ Λ = ∅ := Finset.sdiff_self Λ
    let e0 : Config d q (Λ \ Λ) := fun z => False.elim (Finset.notMem_empty z.1 (by simpa [hem] using z.2))
    refine ⟨B e0 e0, ?_⟩
    ext a b
    simp only [embedOp, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left_iff.mpr fun h => absurd (fun _ _ => rfl) h,
        ite_eq_left_iff.mpr fun h => absurd rfl h, mul_one]
      congr 1 <;> funext z <;> exact False.elim (Finset.notMem_empty z.1 (by simpa [hem] using z.2))
    · rw [ite_eq_right_iff.mpr fun h => absurd h hab, mul_zero]
      have hnot : ¬ ∀ i : Λ, i.1 ∉ Λ \ Λ → a i = b i := fun hall =>
        hab (funext fun i => hall i (by rw [hem]; exact Finset.notMem_empty _))
      rw [ite_eq_right_iff.mpr fun h => absurd h hnot]
  obtain ⟨c, hc⟩ := hB
  rw [hA, hΦA, hc, Matrix.mul_smul, Matrix.mul_one, map_smul, Matrix.mul_smul, Matrix.mul_one]

lemma superOpSupportedIn_zero_t72 {d q : ℕ} {S Λ : Finset (Site d)} (hS : S ⊆ Λ) :
    SuperOpSupportedIn S hS (0 : SuperOp d q Λ) :=
  ⟨0, fun _ _ => by simp [embedOp_zero]⟩

lemma superOpSupportedIn_sub_t72 {d q : ℕ} {S Λ : Finset (Site d)} (hS : S ⊆ Λ)
    {Φ Ψ : SuperOp d q Λ} (hΦ : SuperOpSupportedIn S hS Φ) (hΨ : SuperOpSupportedIn S hS Ψ) :
    SuperOpSupportedIn S hS (Φ - Ψ) := by
  obtain ⟨Φ₀, hΦ₀⟩ := hΦ
  obtain ⟨Ψ₀, hΨ₀⟩ := hΨ
  refine ⟨Φ₀ - Ψ₀, fun A B => ?_⟩
  simp only [LinearMap.sub_apply, hΦ₀ A B, hΨ₀ A B]
  rw [sub_eq_add_neg, sub_eq_add_neg, embedOp_add, Matrix.add_mul]
  congr 1
  have hneg : embedOp hS (-Ψ₀ A) = -embedOp hS (Ψ₀ A) := by
    simpa using embedOp_smul hS (-1 : ℂ) (Ψ₀ A)
  rw [hneg, Matrix.neg_mul]

lemma superOpSupportedIn_leftMulOp {d q : ℕ} {S Λ : Finset (Site d)} (hS : S ⊆ Λ)
    (A₀ : Op d q S) : SuperOpSupportedIn S hS (leftMulOp (embedOp hS A₀)) := by
  refine ⟨leftMulOp A₀, fun A B => ?_⟩
  change embedOp hS A₀ * (embedOp hS A * embedOp Finset.sdiff_subset B) =
    embedOp hS (A₀ * A) * embedOp Finset.sdiff_subset B
  rw [← Matrix.mul_assoc, embedOp_mul]

lemma quasilocalNorm_set_bddBelow {d q : ℕ} {Λ : Finset (Site d)}
    (p : ℝ) (x : Site d) (T : SuperOp d q Λ) :
    BddBelow { val : ℝ | ∃ (R : ℕ) (Tr : ℕ → SuperOp d q Λ),
      (∀ r ≤ R, SuperOpSupportedIn (ball Λ x r) (Finset.filter_subset _ _) (Tr r)) ∧
      T = ∑ r ∈ Finset.range (R + 1), Tr r ∧
      val = ∑ r ∈ Finset.range (R + 1), (1 + (r : ℝ)) ^ p * superOpHSNorm (Tr r) } := by
  refine ⟨0, ?_⟩
  rintro val ⟨R, Tr, _, _, rfl⟩
  exact Finset.sum_nonneg fun r _ => mul_nonneg (by positivity) (superOpHSNorm_nonneg _)

lemma quasilocalNorm_set_nonempty {d q : ℕ} {Λ : Finset (Site d)}
    (p : ℝ) {x : Site d} (hx : x ∈ Λ) (T : SuperOp d q Λ) :
    ({ val : ℝ | ∃ (R : ℕ) (Tr : ℕ → SuperOp d q Λ),
      (∀ r ≤ R, SuperOpSupportedIn (ball Λ x r) (Finset.filter_subset _ _) (Tr r)) ∧
      T = ∑ r ∈ Finset.range (R + 1), Tr r ∧
      val = ∑ r ∈ Finset.range (R + 1), (1 + (r : ℝ)) ^ p * superOpHSNorm (Tr r) }).Nonempty := by
  let R := diam Λ
  let Tr : ℕ → SuperOp d q Λ := fun r => if r = R then T else 0
  refine ⟨∑ r ∈ Finset.range (R + 1), (1 + (r : ℝ)) ^ p * superOpHSNorm (Tr r), R, Tr, ?_, ?_, rfl⟩
  · intro r _
    dsimp only [Tr]; split_ifs with h
    · subst h
      exact superOpSupportedIn_mono (Finset.Subset.refl Λ) (Finset.filter_subset _ _)
        (by change Λ ⊆ ball Λ x (diam Λ); rw [ball_eq_univ_of_diam_le hx le_rfl]) (superOpSupportedIn_univ Λ T)
    · exact superOpSupportedIn_zero_t72 _
  · rw [Finset.sum_eq_single R]
    · simp [Tr]
    · intro r _ hr; simp [Tr, hr]
    · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self R)) hm

lemma quasilocalNorm_nonneg {d q : ℕ} {Λ : Finset (Site d)}
    (p : ℝ) (x : Site d) (T : SuperOp d q Λ) : 0 ≤ quasilocalNorm p x T := by
  unfold quasilocalNorm
  by_cases hne : ({ val : ℝ | ∃ (R : ℕ) (Tr : ℕ → SuperOp d q Λ),
      (∀ r ≤ R, SuperOpSupportedIn (ball Λ x r) (Finset.filter_subset _ _) (Tr r)) ∧
      T = ∑ r ∈ Finset.range (R + 1), Tr r ∧
      val = ∑ r ∈ Finset.range (R + 1), (1 + (r : ℝ)) ^ p * superOpHSNorm (Tr r) }).Nonempty
  · exact le_csInf hne fun val ⟨_, _, _, _, hval⟩ => by
      rw [hval]; exact Finset.sum_nonneg fun r _ => mul_nonneg (by positivity) (superOpHSNorm_nonneg _)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

lemma quasilocalNorm_le_of_decomp {d q : ℕ} {Λ : Finset (Site d)}
    (p : ℝ) (x : Site d) (T : SuperOp d q Λ) (R : ℕ) (Tr : ℕ → SuperOp d q Λ)
    (hsupp : ∀ r ≤ R, SuperOpSupportedIn (ball Λ x r) (Finset.filter_subset _ _) (Tr r))
    (hsum : T = ∑ r ∈ Finset.range (R + 1), Tr r) :
    quasilocalNorm p x T ≤ ∑ r ∈ Finset.range (R + 1), (1 + (r : ℝ)) ^ p * superOpHSNorm (Tr r) :=
  csInf_le (quasilocalNorm_set_bddBelow p x T) ⟨R, Tr, hsupp, hsum, rfl⟩

lemma quasilocalNorm_mono_exp {d q : ℕ} {Λ : Finset (Site d)}
    {p₁ p₂ : ℝ} (hp : p₁ ≤ p₂) {x : Site d} (hx : x ∈ Λ) (T : SuperOp d q Λ) :
    quasilocalNorm p₁ x T ≤ quasilocalNorm p₂ x T := by
  apply le_csInf (quasilocalNorm_set_nonempty p₂ hx T)
  rintro val ⟨R, Tr, hsupp, hsum, rfl⟩
  refine le_trans (quasilocalNorm_le_of_decomp p₁ x T R Tr hsupp hsum) ?_
  apply Finset.sum_le_sum; intro r _
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) r]) hp)
    (superOpHSNorm_nonneg _)

lemma superOpHSNorm_sum_le {n : Type*} [Fintype n] [DecidableEq n] {ι : Type*}
    (s : Finset ι) (f : ι → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    superOpHSNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, superOpHSNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact superOpHSNorm_le_of_bound 0 le_rfl (fun _ => by simp [hsNorm_zero])
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (superOpHSNorm_add_le _ _) (add_le_add le_rfl ih)

lemma quasilocalNorm_smul_le {d q : ℕ} {Λ : Finset (Site d)}
    (p : ℝ) {x : Site d} (hx : x ∈ Λ) (c : ℂ) (T : SuperOp d q Λ) :
    quasilocalNorm p x (c • T) ≤ ‖c‖ * quasilocalNorm p x T := by
  by_cases hc : c = 0
  · subst hc; simp only [zero_smul, norm_zero, zero_mul]
    have h0 := quasilocalNorm_le_of_decomp p x (0 : SuperOp d q Λ) 0 (fun _ => 0)
      (fun _ _ => superOpSupportedIn_zero_t72 _) (by simp)
    have hhs0 : superOpHSNorm (0 : SuperOp d q Λ) = 0 :=
      le_antisymm (superOpHSNorm_le_of_bound 0 le_rfl (fun _ => by simp [hsNorm_zero])) (superOpHSNorm_nonneg 0)
    simp [hhs0] at h0
    exact h0
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  rw [← div_le_iff₀' hcpos]
  show quasilocalNorm p x (c • T) / ‖c‖ ≤ sInf _
  apply le_csInf (quasilocalNorm_set_nonempty p hx T)
  rintro val ⟨R, Tr, hsupp, hsum, rfl⟩
  rw [div_le_iff₀' hcpos]
  have hle := quasilocalNorm_le_of_decomp p x (c • T) R (fun r => c • Tr r)
    (fun r hr => superOpSupportedIn_smul c (hsupp r hr))
    (by rw [hsum, Finset.smul_sum])
  refine le_trans hle ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro r _
  have hsm : superOpHSNorm (c • Tr r) ≤ ‖c‖ * superOpHSNorm (Tr r) :=
    superOpHSNorm_le_of_bound _ (mul_nonneg (norm_nonneg c) (superOpHSNorm_nonneg _)) fun Y => by
      rw [LinearMap.smul_apply, hsNorm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hsNorm_apply_le _ Y) (norm_nonneg c)
  have hr_nn : 0 ≤ (1 + (r : ℝ)) ^ p := by positivity
  calc (1 + (r : ℝ)) ^ p * superOpHSNorm (c • Tr r)
      ≤ (1 + (r : ℝ)) ^ p * (‖c‖ * superOpHSNorm (Tr r)) := mul_le_mul_of_nonneg_left hsm hr_nn
    _ = ‖c‖ * ((1 + (r : ℝ)) ^ p * superOpHSNorm (Tr r)) := by ring

private lemma conj_mul_conj_t72 {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) (D₁ D₂ : Matrix n n ℂ) :
    (U * D₁ * Uᴴ) * (U * D₂ * Uᴴ) = U * (D₁ * D₂) * Uᴴ := by
  calc (U * D₁ * Uᴴ) * (U * D₂ * Uᴴ)
      = U * (D₁ * ((Uᴴ * U) * (D₂ * Uᴴ))) := by simp only [Matrix.mul_assoc]
    _ = U * (D₁ * D₂) * Uᴴ := by rw [hU, Matrix.one_mul]; simp only [Matrix.mul_assoc]

/-- Exact commutator identity for `weightedCommOp σ`:
`R_{[A, B]} = [R_A, R_B]` for every positive-definite `σ`. -/
lemma weightedCommOp_comm {n : Type*} [Fintype n] [DecidableEq n]
    {σ : Matrix n n ℂ} (hσ : σ.PosDef) (A B : Matrix n n ℂ) :
    weightedCommOp σ (A * B - B * A) =
      (weightedCommOp σ A).comp (weightedCommOp σ B) -
        (weightedCommOp σ B).comp (weightedCommOp σ A) := by
  have hinv1 : cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) σ * cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) σ = 1 := by
    have hh := hσ.isHermitian
    rw [hh.cfc_eq, hh.cfc_eq]
    unfold Matrix.IsHermitian.cfc
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
    have hU : (hh.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hh.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
      Unitary.coe_star_mul_self hh.eigenvectorUnitary
    have hU' : (hh.eigenvectorUnitary : Matrix n n ℂ) * (hh.eigenvectorUnitary : Matrix n n ℂ)ᴴ = 1 :=
      Unitary.coe_mul_star_self hh.eigenvectorUnitary
    change ((hh.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => ((hh.eigenvalues i ^ (1 / 4 : ℝ) : ℝ) : ℂ)) *
        (hh.eigenvectorUnitary : Matrix n n ℂ)ᴴ) *
      ((hh.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => ((hh.eigenvalues i ^ (-1 / 4 : ℝ) : ℝ) : ℂ)) *
        (hh.eigenvectorUnitary : Matrix n n ℂ)ᴴ) = 1
    rw [conj_mul_conj_t72 hU]
    have hdiag : (Matrix.diagonal (fun i => ((hh.eigenvalues i ^ (1 / 4 : ℝ) : ℝ) : ℂ)) *
        Matrix.diagonal (fun i => ((hh.eigenvalues i ^ (-1 / 4 : ℝ) : ℝ) : ℂ))) = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij
        have hpos : 0 < hh.eigenvalues i := hσ.eigenvalues_pos i
        simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
          ← Complex.ofReal_mul, ← Real.rpow_add hpos]
        have h0 : (1 / 4 : ℝ) + (-1 / 4 : ℝ) = 0 := by ring
        rw [h0, Real.rpow_zero, Complex.ofReal_one]
      · simp [hij]
    rw [hdiag, Matrix.mul_one, hU']
  have hinv2 : cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) σ * cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) σ = 1 := by
    have hh := hσ.isHermitian
    rw [hh.cfc_eq, hh.cfc_eq]
    unfold Matrix.IsHermitian.cfc
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
    have hU : (hh.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hh.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
      Unitary.coe_star_mul_self hh.eigenvectorUnitary
    have hU' : (hh.eigenvectorUnitary : Matrix n n ℂ) * (hh.eigenvectorUnitary : Matrix n n ℂ)ᴴ = 1 :=
      Unitary.coe_mul_star_self hh.eigenvectorUnitary
    change ((hh.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => ((hh.eigenvalues i ^ (-1 / 4 : ℝ) : ℝ) : ℂ)) *
        (hh.eigenvectorUnitary : Matrix n n ℂ)ᴴ) *
      ((hh.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => ((hh.eigenvalues i ^ (1 / 4 : ℝ) : ℝ) : ℂ)) *
        (hh.eigenvectorUnitary : Matrix n n ℂ)ᴴ) = 1
    rw [conj_mul_conj_t72 hU]
    have hdiag : (Matrix.diagonal (fun i => ((hh.eigenvalues i ^ (-1 / 4 : ℝ) : ℝ) : ℂ)) *
        Matrix.diagonal (fun i => ((hh.eigenvalues i ^ (1 / 4 : ℝ) : ℝ) : ℂ))) = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij
        have hpos : 0 < hh.eigenvalues i := hσ.eigenvalues_pos i
        simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
          ← Complex.ofReal_mul, ← Real.rpow_add hpos]
        have h0 : (-1 / 4 : ℝ) + (1 / 4 : ℝ) = 0 := by ring
        rw [h0, Real.rpow_zero, Complex.ofReal_one]
      · simp [hij]
    rw [hdiag, Matrix.mul_one, hU']
  set sPos := cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) σ
  set sNeg := cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) σ
  ext Y i j
  change ((sPos * (A * B - B * A) * sNeg) * Y - Y * (sNeg * (A * B - B * A) * sPos)) i j =
    ((sPos * A * sNeg) * ((sPos * B * sNeg) * Y - Y * (sNeg * B * sPos)) -
      ((sPos * B * sNeg) * Y - Y * (sNeg * B * sPos)) * (sNeg * A * sPos) -
     ((sPos * B * sNeg) * ((sPos * A * sNeg) * Y - Y * (sNeg * A * sPos)) -
      ((sPos * A * sNeg) * Y - Y * (sNeg * A * sPos)) * (sNeg * B * sPos))) i j
  have hL : sPos * (A * B - B * A) * sNeg =
      (sPos * A * sNeg) * (sPos * B * sNeg) - (sPos * B * sNeg) * (sPos * A * sNeg) := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · calc sPos * (A * B) * sNeg = sPos * A * (1 * B) * sNeg := by simp only [Matrix.one_mul, Matrix.mul_assoc]
        _ = sPos * A * ((sNeg * sPos) * B) * sNeg := by rw [hinv2]
        _ = (sPos * A * sNeg) * (sPos * B * sNeg) := by simp only [Matrix.mul_assoc]
    · calc sPos * (B * A) * sNeg = sPos * B * (1 * A) * sNeg := by simp only [Matrix.one_mul, Matrix.mul_assoc]
        _ = sPos * B * ((sNeg * sPos) * A) * sNeg := by rw [hinv2]
        _ = (sPos * B * sNeg) * (sPos * A * sNeg) := by simp only [Matrix.mul_assoc]
  have hR : sNeg * (A * B - B * A) * sPos =
      (sNeg * A * sPos) * (sNeg * B * sPos) - (sNeg * B * sPos) * (sNeg * A * sPos) := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · calc sNeg * (A * B) * sPos = sNeg * A * (1 * B) * sPos := by simp only [Matrix.one_mul, Matrix.mul_assoc]
        _ = sNeg * A * ((sPos * sNeg) * B) * sPos := by rw [hinv1]
        _ = (sNeg * A * sPos) * (sNeg * B * sPos) := by simp only [Matrix.mul_assoc]
    · calc sNeg * (B * A) * sPos = sNeg * B * (1 * A) * sPos := by simp only [Matrix.one_mul, Matrix.mul_assoc]
        _ = sNeg * B * ((sPos * sNeg) * A) * sPos := by rw [hinv1]
        _ = (sNeg * B * sPos) * (sNeg * A * sPos) := by simp only [Matrix.mul_assoc]
  have hmat :
      (sPos * (A * B - B * A) * sNeg) * Y - Y * (sNeg * (A * B - B * A) * sPos) =
      (sPos * A * sNeg) * ((sPos * B * sNeg) * Y - Y * (sNeg * B * sPos)) -
        ((sPos * B * sNeg) * Y - Y * (sNeg * B * sPos)) * (sNeg * A * sPos) -
       ((sPos * B * sNeg) * ((sPos * A * sNeg) * Y - Y * (sNeg * A * sPos)) -
        ((sPos * A * sNeg) * Y - Y * (sNeg * A * sPos)) * (sNeg * B * sPos)) := by
    rw [hL, hR]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [hmat]

/-- `weightedCommOp (gibbsState D) T` always annihilates `gibbsPurif D`. -/
lemma weightedCommOp_gibbsPurif_eq_zero {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {D : Matrix n n ℂ} (hD : D.IsHermitian) (T : Matrix n n ℂ) :
    weightedCommOp (gibbsState D) T (gibbsPurif D) = 0 := by
  have hσ := gibbsState_posDef hD
  have hh := hσ.isHermitian
  have hmul1 : cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) (gibbsState D) * gibbsPurif D =
      cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) (gibbsState D) := by
    unfold gibbsPurif
    rw [hh.cfc_eq, hh.cfc_eq, hh.cfc_eq]
    unfold Matrix.IsHermitian.cfc
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
    have hU : (hh.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hh.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
      Unitary.coe_star_mul_self hh.eigenvectorUnitary
    change ((hh.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => ((hh.eigenvalues i ^ (-1 / 4 : ℝ) : ℝ) : ℂ)) *
        (hh.eigenvectorUnitary : Matrix n n ℂ)ᴴ) *
      ((hh.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => (Real.sqrt (hh.eigenvalues i) : ℂ)) *
        (hh.eigenvectorUnitary : Matrix n n ℂ)ᴴ) =
      (hh.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => ((hh.eigenvalues i ^ (1 / 4 : ℝ) : ℝ) : ℂ)) *
        (hh.eigenvectorUnitary : Matrix n n ℂ)ᴴ
    rw [conj_mul_conj_t72 hU]
    have hdiag : (Matrix.diagonal (fun i => ((hh.eigenvalues i ^ (-1 / 4 : ℝ) : ℝ) : ℂ)) *
        Matrix.diagonal (fun i => (Real.sqrt (hh.eigenvalues i) : ℂ))) =
        Matrix.diagonal (fun i => ((hh.eigenvalues i ^ (1 / 4 : ℝ) : ℝ) : ℂ)) := by
      ext i j; by_cases hij : i = j
      · subst hij
        have hpos : 0 < hh.eigenvalues i := hσ.eigenvalues_pos i
        simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
          Real.sqrt_eq_rpow, ← Complex.ofReal_mul, ← Real.rpow_add hpos]
        norm_num
      · simp [hij]
    rw [hdiag]
  have hmul2 : gibbsPurif D * cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) (gibbsState D) =
      cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) (gibbsState D) := by
    unfold gibbsPurif
    rw [hh.cfc_eq, hh.cfc_eq, hh.cfc_eq]
    unfold Matrix.IsHermitian.cfc
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
    have hU : (hh.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hh.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
      Unitary.coe_star_mul_self hh.eigenvectorUnitary
    change ((hh.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => (Real.sqrt (hh.eigenvalues i) : ℂ)) *
        (hh.eigenvectorUnitary : Matrix n n ℂ)ᴴ) *
      ((hh.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => ((hh.eigenvalues i ^ (-1 / 4 : ℝ) : ℝ) : ℂ)) *
        (hh.eigenvectorUnitary : Matrix n n ℂ)ᴴ) =
      (hh.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => ((hh.eigenvalues i ^ (1 / 4 : ℝ) : ℝ) : ℂ)) *
        (hh.eigenvectorUnitary : Matrix n n ℂ)ᴴ
    rw [conj_mul_conj_t72 hU]
    have hdiag : (Matrix.diagonal (fun i => (Real.sqrt (hh.eigenvalues i) : ℂ)) *
        Matrix.diagonal (fun i => ((hh.eigenvalues i ^ (-1 / 4 : ℝ) : ℝ) : ℂ))) =
        Matrix.diagonal (fun i => ((hh.eigenvalues i ^ (1 / 4 : ℝ) : ℝ) : ℂ)) := by
      ext i j; by_cases hij : i = j
      · subst hij
        have hpos : 0 < hh.eigenvalues i := hσ.eigenvalues_pos i
        simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
          Real.sqrt_eq_rpow, ← Complex.ofReal_mul, ← Real.rpow_add hpos]
        norm_num
      · simp [hij]
    rw [hdiag]
  unfold weightedCommOp
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc]
  rw [hmul1, ← Matrix.mul_assoc (gibbsPurif D), hmul2, sub_self]

/-- Commutator decay in `quasilocalNorm`:
`‖[T₁, T₂]‖_{p₁, y} ≤ 2 * 3^{p₁} * (1 + l1Dist y z)^{-q} * ‖T₁‖_{p₁ + q, y} * ‖T₂‖_{p₁ + q, z}`. -/
theorem quasilocalNorm_comm_le {d q_q : ℕ} {Λ : Finset (Site d)}
    {y z : Site d} (hy : y ∈ Λ) (hz : z ∈ Λ) {p₁ q : ℝ} (hp₁ : 0 ≤ p₁) (hq : 0 ≤ q)
    (T₁ T₂ : SuperOp d q_q Λ) :
    quasilocalNorm p₁ y (T₁.comp T₂ - T₂.comp T₁) ≤
      2 * (3 : ℝ) ^ p₁ * (1 + (l1Dist y z : ℝ)) ^ (-q) *
        quasilocalNorm (p₁ + q) y T₁ * quasilocalNorm (p₁ + q) z T₂ := by
  have hfac_pos : 0 < 2 * (3 : ℝ) ^ p₁ * (1 + (l1Dist y z : ℝ)) ^ (-q) := by positivity
  -- Prove for every pair of finite decompositions of `T₁` and `T₂`, then take `sInf` twice!
  have hdecomp : ∀ (R₁ R₂ : ℕ) (A B : ℕ → SuperOp d q_q Λ),
      (∀ r₁ ≤ R₁, SuperOpSupportedIn (ball Λ y r₁) (Finset.filter_subset _ _) (A r₁)) →
      T₁ = ∑ r₁ ∈ Finset.range (R₁ + 1), A r₁ →
      (∀ r₂ ≤ R₂, SuperOpSupportedIn (ball Λ z r₂) (Finset.filter_subset _ _) (B r₂)) →
      T₂ = ∑ r₂ ∈ Finset.range (R₂ + 1), B r₂ →
      quasilocalNorm p₁ y (T₁.comp T₂ - T₂.comp T₁) ≤
        2 * (3 : ℝ) ^ p₁ * (1 + (l1Dist y z : ℝ)) ^ (-q) *
          (∑ r₁ ∈ Finset.range (R₁ + 1), (1 + (r₁ : ℝ)) ^ (p₁ + q) * superOpHSNorm (A r₁)) *
          (∑ r₂ ∈ Finset.range (R₂ + 1), (1 + (r₂ : ℝ)) ^ (p₁ + q) * superOpHSNorm (B r₂)) := by
    intro R₁ R₂ A B hA hT₁ hB hT₂
    let R := 2 * (R₁ + R₂)
    let commTerm (r₁ r₂ : ℕ) : SuperOp d q_q Λ := (A r₁).comp (B r₂) - (B r₂).comp (A r₁)
    let Tr (r : ℕ) : SuperOp d q_q Λ :=
      ∑ p ∈ ((Finset.range (R₁ + 1)) ×ˢ (Finset.range (R₂ + 1))).filter
        (fun p => l1Dist y z ≤ p.1 + p.2 ∧ 2 * (p.1 + p.2) = r), commTerm p.1 p.2
    have hdisj_zero : ∀ r₁ ≤ R₁, ∀ r₂ ≤ R₂, r₁ + r₂ < l1Dist y z → commTerm r₁ r₂ = 0 := by
      intro r₁ hr₁ r₂ hr₂ hlt
      have hdisj : Disjoint (ball Λ y r₁) (ball Λ z r₂) := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        have d1 := (Finset.mem_filter.mp hu1).2
        have d2 := (Finset.mem_filter.mp hu2).2
        have hsym := (proof_core_lattice_and_coloring.1 d z u z).2.1
        have htri := (proof_core_lattice_and_coloring.1 d y u z).2.2.1
        omega
      have hc := superOp_comm_of_disjoint (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        hdisj (hA r₁ hr₁) (hB r₂ hr₂)
      dsimp only [commTerm]; rw [hc, sub_self]
    have hTr_supp : ∀ r ≤ R, SuperOpSupportedIn (ball Λ y r) (Finset.filter_subset _ _) (Tr r) := by
      intro r _
      apply superOpSupportedIn_sum _ _ _
      intro ⟨r₁, r₂⟩ hp
      have hpm := Finset.mem_filter.mp hp
      have hr₁ : r₁ ≤ R₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hpm.1).1)
      have hr₂ : r₂ ≤ R₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hpm.1).2)
      have hdist : l1Dist y z ≤ r₁ + r₂ := hpm.2.1
      have hreq : 2 * (r₁ + r₂) = r := hpm.2.2
      have hsub1 : ball Λ y r₁ ⊆ ball Λ y r := fun u hu =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, by have := (Finset.mem_filter.mp hu).2; omega⟩
      have hsub2 : ball Λ z r₂ ⊆ ball Λ y r := fun u hu => by
        have htri := (proof_core_lattice_and_coloring.1 d y z u).2.2.1
        have := (Finset.mem_filter.mp hu).2
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, by omega⟩
      have hAr := superOpSupportedIn_mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hsub1 (hA r₁ hr₁)
      have hBr := superOpSupportedIn_mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hsub2 (hB r₂ hr₂)
      exact superOpSupportedIn_sub_t72 _ (superOpSupportedIn_comp hAr hBr) (superOpSupportedIn_comp hBr hAr)
    have hTr_sum : T₁.comp T₂ - T₂.comp T₁ = ∑ r ∈ Finset.range (R + 1), Tr r := by
      have hexp : T₁.comp T₂ - T₂.comp T₁ =
          ∑ p ∈ (Finset.range (R₁ + 1)) ×ˢ (Finset.range (R₂ + 1)), commTerm p.1 p.2 := by
        rw [hT₁, hT₂, Finset.sum_product]
        ext X a b
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
          Matrix.sub_apply, Matrix.sum_apply, commTerm]
        conv_lhs =>
          arg 1
          rw [Finset.sum_comm]
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro r₁ _
        rw [← Finset.sum_sub_distrib]
      rw [hexp]
      have hfilt : (∑ p ∈ (Finset.range (R₁ + 1)) ×ˢ (Finset.range (R₂ + 1)), commTerm p.1 p.2) =
          ∑ p ∈ ((Finset.range (R₁ + 1)) ×ˢ (Finset.range (R₂ + 1))).filter
            (fun p => l1Dist y z ≤ p.1 + p.2), commTerm p.1 p.2 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro ⟨r₁, r₂⟩ hp
        by_cases h : l1Dist y z ≤ r₁ + r₂
        · rw [ite_eq_left_iff.mpr fun hn => absurd h hn]
        · rw [ite_eq_right_iff.mpr fun h' => absurd h' h]
          exact hdisj_zero r₁ (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hp).1))
            r₂ (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hp).2)) (by omega)
      rw [hfilt]
      have hmaps : ∀ p ∈ ((Finset.range (R₁ + 1)) ×ˢ (Finset.range (R₂ + 1))).filter
          (fun p => l1Dist y z ≤ p.1 + p.2), 2 * (p.1 + p.2) ∈ Finset.range (R + 1) := by
        intro ⟨r₁, r₂⟩ hp
        have h1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
        have h2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)
        exact Finset.mem_range.mpr (by dsimp only [R]; omega)
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      apply Finset.sum_congr rfl; intro r _
      dsimp only [Tr]; rw [Finset.filter_filter]
    have hql := quasilocalNorm_le_of_decomp p₁ y (T₁.comp T₂ - T₂.comp T₁) R Tr hTr_supp hTr_sum
    refine le_trans hql ?_
    calc ∑ r ∈ Finset.range (R + 1), (1 + (r : ℝ)) ^ p₁ * superOpHSNorm (Tr r)
        ≤ ∑ r ∈ Finset.range (R + 1), (1 + (r : ℝ)) ^ p₁ *
            ∑ p ∈ ((Finset.range (R₁ + 1)) ×ˢ (Finset.range (R₂ + 1))).filter
              (fun p => l1Dist y z ≤ p.1 + p.2 ∧ 2 * (p.1 + p.2) = r),
              superOpHSNorm (commTerm p.1 p.2) :=
          Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (superOpHSNorm_sum_le _ _) (by positivity)
      _ = ∑ r ∈ Finset.range (R + 1),
            ∑ p ∈ (((Finset.range (R₁ + 1)) ×ˢ (Finset.range (R₂ + 1))).filter
              (fun p => l1Dist y z ≤ p.1 + p.2)).filter (fun p => 2 * (p.1 + p.2) = r),
              (1 + (2 * (p.1 + p.2) : ℝ)) ^ p₁ * superOpHSNorm (commTerm p.1 p.2) := by
          apply Finset.sum_congr rfl; intro r _
          rw [Finset.mul_sum, Finset.filter_filter]
          apply Finset.sum_congr rfl; intro p hp
          have hreq := (Finset.mem_filter.mp hp).2.2
          rw [← hreq]; push_cast; rfl
      _ = ∑ p ∈ ((Finset.range (R₁ + 1)) ×ˢ (Finset.range (R₂ + 1))).filter
            (fun p => l1Dist y z ≤ p.1 + p.2),
            (1 + (2 * (p.1 + p.2) : ℝ)) ^ p₁ * superOpHSNorm (commTerm p.1 p.2) := by
          refine Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => 2 * (p.1 + p.2)) ?_ _
          intro ⟨r₁, r₂⟩ hp
          have h1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
          have h2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)
          exact Finset.mem_range.mpr (by dsimp only [R]; omega)
      _ ≤ ∑ p ∈ (Finset.range (R₁ + 1)) ×ˢ (Finset.range (R₂ + 1)),
            2 * (3 : ℝ) ^ p₁ * (1 + (l1Dist y z : ℝ)) ^ (-q) *
              ((1 + (p.1 : ℝ)) ^ (p₁ + q) * superOpHSNorm (A p.1)) *
              ((1 + (p.2 : ℝ)) ^ (p₁ + q) * superOpHSNorm (B p.2)) := by
          rw [Finset.sum_filter]
          apply Finset.sum_le_sum; intro ⟨r₁, r₂⟩ _
          split_ifs with hdist
          · have hcn : superOpHSNorm (commTerm r₁ r₂) ≤ 2 * superOpHSNorm (A r₁) * superOpHSNorm (B r₂) := by
              dsimp only [commTerm]
              have h1 := superOpHSNorm_comp_le (A r₁) (B r₂)
              have h2 := superOpHSNorm_comp_le (B r₂) (A r₁)
              linarith [superOpHSNorm_sub_le ((A r₁).comp (B r₂)) ((B r₂).comp (A r₁))]
            have h12 : (1 + (r₁ : ℝ)) * (1 + (r₂ : ℝ)) ≥ 1 + (r₁ : ℝ) + (r₂ : ℝ) := by
              nlinarith [Nat.cast_nonneg (α := ℝ) r₁, Nat.cast_nonneg (α := ℝ) r₂]
            have h3 : 1 + 2 * ((r₁ : ℝ) + (r₂ : ℝ)) ≤ 3 * ((1 + (r₁ : ℝ)) * (1 + (r₂ : ℝ))) := by
              nlinarith [Nat.cast_nonneg (α := ℝ) r₁, Nat.cast_nonneg (α := ℝ) r₂]
            have hp1_le : (1 + (2 * (r₁ + r₂) : ℝ)) ^ p₁ ≤
                (3 : ℝ) ^ p₁ * ((1 + (r₁ : ℝ)) ^ p₁ * (1 + (r₂ : ℝ)) ^ p₁) := by
              calc (1 + (2 * (r₁ + r₂) : ℝ)) ^ p₁
                  ≤ (3 * ((1 + (r₁ : ℝ)) * (1 + (r₂ : ℝ)))) ^ p₁ :=
                    Real.rpow_le_rpow (by positivity) (by push_cast; linarith) hp₁
                _ = (3 : ℝ) ^ p₁ * ((1 + (r₁ : ℝ)) * (1 + (r₂ : ℝ))) ^ p₁ :=
                    Real.mul_rpow (by positivity) (by positivity)
                _ = (3 : ℝ) ^ p₁ * ((1 + (r₁ : ℝ)) ^ p₁ * (1 + (r₂ : ℝ)) ^ p₁) := by
                    rw [Real.mul_rpow (by positivity) (by positivity)]
            have hq_le : (1 : ℝ) ≤ (1 + (l1Dist y z : ℝ)) ^ (-q) *
                ((1 + (r₁ : ℝ)) ^ q * (1 + (r₂ : ℝ)) ^ q) := by
              have hdist_r : 1 + (l1Dist y z : ℝ) ≤ (1 + (r₁ : ℝ)) * (1 + (r₂ : ℝ)) := by
                have hdr : (l1Dist y z : ℝ) ≤ (r₁ : ℝ) + (r₂ : ℝ) := by exact_mod_cast hdist
                linarith
              have hpow_q : (1 + (l1Dist y z : ℝ)) ^ q ≤ (1 + (r₁ : ℝ)) ^ q * (1 + (r₂ : ℝ)) ^ q := by
                rw [← Real.mul_rpow (by positivity) (by positivity)]
                exact Real.rpow_le_rpow (by positivity) hdist_r hq
              rw [Real.rpow_neg (by positivity), inv_mul_eq_div, one_le_div (by positivity)]
              exact hpow_q
            have hprod_le : (1 + (2 * (r₁ + r₂) : ℝ)) ^ p₁ ≤
                (3 : ℝ) ^ p₁ * (1 + (l1Dist y z : ℝ)) ^ (-q) *
                  (1 + (r₁ : ℝ)) ^ (p₁ + q) * (1 + (r₂ : ℝ)) ^ (p₁ + q) := by
              have h1 := mul_le_mul hp1_le hq_le (by norm_num) (by positivity)
              rw [mul_one] at h1
              rw [Real.rpow_add (by positivity : (0 : ℝ) < 1 + (r₁ : ℝ)),
                Real.rpow_add (by positivity : (0 : ℝ) < 1 + (r₂ : ℝ))]
              linarith
            have hnnA := superOpHSNorm_nonneg (A r₁)
            have hnnB := superOpHSNorm_nonneg (B r₂)
            calc (1 + (2 * (r₁ + r₂) : ℝ)) ^ p₁ * superOpHSNorm (commTerm r₁ r₂)
                ≤ ((3 : ℝ) ^ p₁ * (1 + (l1Dist y z : ℝ)) ^ (-q) *
                    (1 + (r₁ : ℝ)) ^ (p₁ + q) * (1 + (r₂ : ℝ)) ^ (p₁ + q)) *
                  (2 * superOpHSNorm (A r₁) * superOpHSNorm (B r₂)) :=
                  mul_le_mul hprod_le hcn (superOpHSNorm_nonneg _) (by positivity)
              _ = _ := by ring
          · exact mul_nonneg (mul_nonneg (by positivity)
              (mul_nonneg (by positivity) (superOpHSNorm_nonneg _)))
              (mul_nonneg (by positivity) (superOpHSNorm_nonneg _))
      _ = 2 * (3 : ℝ) ^ p₁ * (1 + (l1Dist y z : ℝ)) ^ (-q) *
            (∑ r₁ ∈ Finset.range (R₁ + 1), (1 + (r₁ : ℝ)) ^ (p₁ + q) * superOpHSNorm (A r₁)) *
            (∑ r₂ ∈ Finset.range (R₂ + 1), (1 + (r₂ : ℝ)) ^ (p₁ + q) * superOpHSNorm (B r₂)) := by
          simp only [Finset.sum_product, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
  -- Take `sInf` over decompositions of `T₁` and `T₂`!
  have h1 : ∀ (R₁ : ℕ) (A : ℕ → SuperOp d q_q Λ),
      (∀ r₁ ≤ R₁, SuperOpSupportedIn (ball Λ y r₁) (Finset.filter_subset _ _) (A r₁)) →
      T₁ = ∑ r₁ ∈ Finset.range (R₁ + 1), A r₁ →
      quasilocalNorm p₁ y (T₁.comp T₂ - T₂.comp T₁) ≤
        2 * (3 : ℝ) ^ p₁ * (1 + (l1Dist y z : ℝ)) ^ (-q) *
          (∑ r₁ ∈ Finset.range (R₁ + 1), (1 + (r₁ : ℝ)) ^ (p₁ + q) * superOpHSNorm (A r₁)) *
          quasilocalNorm (p₁ + q) z T₂ := by
    intro R₁ A hA hT₁
    set M₁ := ∑ r₁ ∈ Finset.range (R₁ + 1), (1 + (r₁ : ℝ)) ^ (p₁ + q) * superOpHSNorm (A r₁)
    have hM₁_nn : 0 ≤ M₁ := Finset.sum_nonneg fun r₁ _ => mul_nonneg (by positivity) (superOpHSNorm_nonneg _)
    by_cases hM₁_0 : M₁ = 0
    · obtain ⟨v₂, R₂, B, hB, hT₂, rfl⟩ := quasilocalNorm_set_nonempty (p₁ + q) hz T₂
      have hle := hdecomp R₁ R₂ A B hA hT₁ hB hT₂
      change quasilocalNorm p₁ y (T₁.comp T₂ - T₂.comp T₁) ≤ _ * M₁ * _ at hle ⊢
      rw [hM₁_0, mul_zero, zero_mul] at hle ⊢
      exact hle
    · have hM₁_pos : 0 < M₁ := lt_of_le_of_ne hM₁_nn (Ne.symm hM₁_0)
      have hden_pos : 0 < 2 * (3 : ℝ) ^ p₁ * (1 + (l1Dist y z : ℝ)) ^ (-q) * M₁ := mul_pos hfac_pos hM₁_pos
      rw [← div_le_iff₀' hden_pos]
      show quasilocalNorm p₁ y (T₁.comp T₂ - T₂.comp T₁) / _ ≤ sInf _
      apply le_csInf (quasilocalNorm_set_nonempty (p₁ + q) hz T₂)
      rintro v₂ ⟨R₂, B, hB, hT₂, rfl⟩
      rw [div_le_iff₀' hden_pos]
      exact hdecomp R₁ R₂ A B hA hT₁ hB hT₂
  set N₂ := quasilocalNorm (p₁ + q) z T₂
  have hN₂_nn : 0 ≤ N₂ := quasilocalNorm_nonneg _ _ _
  by_cases hN₂_0 : N₂ = 0
  · obtain ⟨v₁, R₁, A, hA, hT₁, rfl⟩ := quasilocalNorm_set_nonempty (p₁ + q) hy T₁
    have hle := h1 R₁ A hA hT₁
    change quasilocalNorm p₁ y (T₁.comp T₂ - T₂.comp T₁) ≤ _ * N₂ at hle ⊢
    rw [hN₂_0, mul_zero] at hle ⊢
    exact hle
  · have hN₂_pos : 0 < N₂ := lt_of_le_of_ne hN₂_nn (Ne.symm hN₂_0)
    have hden_pos : 0 < 2 * (3 : ℝ) ^ p₁ * (1 + (l1Dist y z : ℝ)) ^ (-q) * N₂ := mul_pos hfac_pos hN₂_pos
    have hgoal_rew :
        2 * (3 : ℝ) ^ p₁ * (1 + (l1Dist y z : ℝ)) ^ (-q) * quasilocalNorm (p₁ + q) y T₁ * N₂ =
        (2 * (3 : ℝ) ^ p₁ * (1 + (l1Dist y z : ℝ)) ^ (-q) * N₂) * quasilocalNorm (p₁ + q) y T₁ := by ring
    rw [hgoal_rew, ← div_le_iff₀' hden_pos]
    show quasilocalNorm p₁ y (T₁.comp T₂ - T₂.comp T₁) / _ ≤ sInf _
    apply le_csInf (quasilocalNorm_set_nonempty (p₁ + q) hy T₁)
    rintro v₁ ⟨R₁, A, hA, hT₁, rfl⟩
    rw [div_le_iff₀' hden_pos]
    have hle := h1 R₁ A hA hT₁
    linarith

/-- Elementary summable bound for stretched-exponential series `∑_{r ≥ 0} (1 + r)^p exp(-c r^θ)`. -/
lemma summable_rpow_mul_exp_neg_rpow {p c θ : ℝ} (hc : 0 < c) (hθ : 0 < θ) :
    Summable (fun r : ℕ => (1 + (r : ℝ)) ^ p * Real.exp (-c * (r : ℝ) ^ θ)) := by
  -- Compare with `C * (1 + r)^{-2}`!
  let m : ℕ := Nat.ceil ((max p 0 + 2) / θ) + 1
  have hm_ge : (max p 0 + 2) ≤ (m : ℝ) * θ := by
    have h1 : (max p 0 + 2) / θ ≤ (Nat.ceil ((max p 0 + 2) / θ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((max p 0 + 2) / θ) : ℝ) ≤ (m : ℝ) := by dsimp only [m]; push_cast; linarith
    exact (div_le_iff₀ hθ).mp (le_trans h1 h2)
  let K : ℝ := (2 : ℝ) ^ (max p 0 + 2) * (Nat.factorial m : ℝ) / c ^ m + 2 ^ (max p 0)
  have hsum_inv : Summable (fun r : ℕ => K * (((r + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹) := by
    have hbase := (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).comp_injective Nat.succ_injective
    exact hbase.mul_left K
  refine Summable.of_nonneg_of_le (fun r => by positivity) (fun r => ?_) hsum_inv
  by_cases hr0 : r = 0
  · subst hr0
    simp only [Nat.cast_zero, add_zero, Real.one_rpow, one_mul, Real.zero_rpow hθ.ne',
      mul_zero, Real.exp_zero, zero_add, Nat.cast_one, inv_one, mul_one]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (max p 0) := Real.one_le_rpow (by norm_num) (le_max_right p 0)
    have h2 : 0 ≤ (2 : ℝ) ^ (max p 0 + 2) * (Nat.factorial m : ℝ) / c ^ m := by positivity
    dsimp only [K]; linarith
  · have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr0
    have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr0
    have h1r_le : 1 + (r : ℝ) ≤ 2 * (r : ℝ) := by linarith
    have hpow_le : (1 + (r : ℝ)) ^ p ≤ (2 : ℝ) ^ (max p 0) * (r : ℝ) ^ (max p 0) := by
      have h1 : (1 + (r : ℝ)) ^ p ≤ (1 + (r : ℝ)) ^ (max p 0) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left p 0)
      have h2 : (1 + (r : ℝ)) ^ (max p 0) ≤ (2 * (r : ℝ)) ^ (max p 0) :=
        Real.rpow_le_rpow (by positivity) h1r_le (le_max_right p 0)
      rw [Real.mul_rpow (by norm_num) hr_pos.le] at h2
      exact le_trans h1 h2
    have htaylor : (c * (r : ℝ) ^ θ) ^ m / (Nat.factorial m : ℝ) ≤ Real.exp (c * (r : ℝ) ^ θ) := by
      have hu : 0 ≤ c * (r : ℝ) ^ θ := mul_nonneg hc.le (Real.rpow_nonneg hr_pos.le θ)
      have hs := Real.sum_le_exp_of_nonneg hu (m + 1)
      exact le_trans (Finset.single_le_sum (fun j _ => div_nonneg (pow_nonneg hu j) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self m))) hs
    have hexp_le : Real.exp (-c * (r : ℝ) ^ θ) ≤ (Nat.factorial m : ℝ) / (c ^ m * (r : ℝ) ^ ((m : ℝ) * θ)) := by
      have heq : Real.exp (-c * (r : ℝ) ^ θ) = (Real.exp (c * (r : ℝ) ^ θ))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [heq]
      have hpos : 0 < (c * (r : ℝ) ^ θ) ^ m / (Nat.factorial m : ℝ) := by positivity
      have hinv := inv_anti₀ hpos htaylor
      rw [inv_div, mul_pow, ← Real.rpow_natCast ((r : ℝ) ^ θ) m, ← Real.rpow_mul hr_pos.le,
        mul_comm θ (m : ℝ)] at hinv
      exact hinv
    have hrm_ge : (r : ℝ) ^ (max p 0 + 2) ≤ (r : ℝ) ^ ((m : ℝ) * θ) :=
      Real.rpow_le_rpow_of_exponent_le hr_ge1 hm_ge
    have hr1_eq : ((r + 1 : ℕ) : ℝ) = 1 + (r : ℝ) := by push_cast; ring
    have hr2_le : (1 + (r : ℝ)) ^ (2 : ℝ) ≤ 4 * (r : ℝ) ^ (2 : ℝ) := by
      have h1 : (1 + (r : ℝ)) ^ (2 : ℝ) ≤ (2 * (r : ℝ)) ^ (2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h1r_le (by norm_num)
      rw [Real.mul_rpow (by norm_num) hr_pos.le] at h1
      have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      linarith
    have hcomb : (1 + (r : ℝ)) ^ p * Real.exp (-c * (r : ℝ) ^ θ) ≤
        ((2 : ℝ) ^ (max p 0 + 2) * (Nat.factorial m : ℝ) / c ^ m) * (((r + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ := by
      rw [hr1_eq]
      calc (1 + (r : ℝ)) ^ p * Real.exp (-c * (r : ℝ) ^ θ)
          ≤ ((2 : ℝ) ^ (max p 0) * (r : ℝ) ^ (max p 0)) *
              ((Nat.factorial m : ℝ) / (c ^ m * (r : ℝ) ^ ((m : ℝ) * θ))) :=
            mul_le_mul hpow_le hexp_le (Real.exp_pos _).le (by positivity)
        _ ≤ ((2 : ℝ) ^ (max p 0) * (r : ℝ) ^ (max p 0)) *
              ((Nat.factorial m : ℝ) / (c ^ m * (r : ℝ) ^ (max p 0 + 2))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
              (mul_le_mul_of_nonneg_left hrm_ge (by positivity))
        _ = ((2 : ℝ) ^ (max p 0) * (Nat.factorial m : ℝ) / c ^ m) * ((r : ℝ) ^ (2 : ℝ))⁻¹ := by
            rw [Real.rpow_add hr_pos]
            have h1 : (r : ℝ) ^ (max p 0) ≠ 0 := (Real.rpow_pos_of_pos hr_pos _).ne'
            have h2 : (r : ℝ) ^ (2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr_pos _).ne'
            have h3 : c ^ m ≠ 0 := (pow_pos hc m).ne'
            field_simp [h1, h2, h3]
        _ ≤ ((2 : ℝ) ^ (max p 0 + 2) * (Nat.factorial m : ℝ) / c ^ m) * ((1 + (r : ℝ)) ^ (2 : ℝ))⁻¹ := by
            have hinv2 : ((r : ℝ) ^ (2 : ℝ))⁻¹ ≤ 4 * ((1 + (r : ℝ)) ^ (2 : ℝ))⁻¹ := by
              rw [inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hr_pos _),
                show 4 * ((1 + (r : ℝ)) ^ (2 : ℝ))⁻¹ * (r : ℝ) ^ (2 : ℝ) =
                  (4 * (r : ℝ) ^ (2 : ℝ)) / (1 + (r : ℝ)) ^ (2 : ℝ) by ring,
                one_le_div (by positivity)]
              exact hr2_le
            have h2add : (2 : ℝ) ^ (max p 0 + 2) = (2 : ℝ) ^ (max p 0) * 4 := by
              rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
            rw [h2add]
            have hnn : 0 ≤ (2 : ℝ) ^ (max p 0) * (Nat.factorial m : ℝ) / c ^ m := by positivity
            calc ((2 : ℝ) ^ (max p 0) * (Nat.factorial m : ℝ) / c ^ m) * ((r : ℝ) ^ (2 : ℝ))⁻¹
                ≤ ((2 : ℝ) ^ (max p 0) * (Nat.factorial m : ℝ) / c ^ m) * (4 * ((1 + (r : ℝ)) ^ (2 : ℝ))⁻¹) :=
                  mul_le_mul_of_nonneg_left hinv2 hnn
              _ = ((2 : ℝ) ^ (max p 0) * 4 * (Nat.factorial m : ℝ) / c ^ m) * ((1 + (r : ℝ)) ^ (2 : ℝ))⁻¹ := by ring
    have hKge : (2 : ℝ) ^ (max p 0 + 2) * (Nat.factorial m : ℝ) / c ^ m ≤ K := by
      dsimp only [K]; linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (max p 0)]
    exact le_trans hcomb (mul_le_mul_of_nonneg_right hKge (by positivity))

/-- Stretched-exponential ball approximants give a uniform `quasilocalNorm p z (leftMulOp P)` bound. -/
theorem quasilocalNorm_leftMulOp_of_ball_approx {d q : ℕ} (p C_p c_p θ_p : ℝ)
    (hp : 0 ≤ p) (hCp : 0 < C_p) (hcp : 0 < c_p) (hθp : 0 < θ_p) :
    ∃ C_ql : ℝ, 0 < C_ql ∧
      ∀ (Λ : Finset (Site d)) (z : Site d), z ∈ Λ →
        ∀ (P : Op d q Λ), opNorm P ≤ C_p →
          (∀ r : ℕ, ∃ Pr : Op d q (ball Λ z r),
            opNorm (P - embedOp (Finset.filter_subset _ _) Pr) ≤ C_p * Real.exp (-c_p * (r : ℝ) ^ θ_p)) →
          quasilocalNorm p z (leftMulOp P) ≤ C_ql := by
  have hsumm : Summable (fun r : ℕ => (2 + (r : ℝ)) ^ p * Real.exp (-c_p * (r : ℝ) ^ θ_p)) := by
    have hbase := summable_rpow_mul_exp_neg_rpow (p := p) hcp hθp
    refine Summable.of_nonneg_of_le (fun r => by positivity) (fun r => ?_) (hbase.mul_left ((2 : ℝ) ^ p))
    have h2r : (2 + (r : ℝ)) ^ p ≤ (2 : ℝ) ^ p * (1 + (r : ℝ)) ^ p := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hp
    calc (2 + (r : ℝ)) ^ p * Real.exp (-c_p * (r : ℝ) ^ θ_p)
        ≤ ((2 : ℝ) ^ p * (1 + (r : ℝ)) ^ p) * Real.exp (-c_p * (r : ℝ) ^ θ_p) :=
          mul_le_mul_of_nonneg_right h2r (Real.exp_pos _).le
      _ = (2 : ℝ) ^ p * ((1 + (r : ℝ)) ^ p * Real.exp (-c_p * (r : ℝ) ^ θ_p)) := by ring
  let S_tail : ℝ := ∑' r : ℕ, (2 + (r : ℝ)) ^ p * Real.exp (-c_p * (r : ℝ) ^ θ_p)
  have hS_nn : 0 ≤ S_tail := tsum_nonneg fun _ => by positivity
  let C_ql : ℝ := 2 * C_p + 2 * C_p * S_tail
  refine ⟨C_ql, by positivity, fun Λ z hz P hPnorm happrox => ?_⟩
  classical
  choose Pr hPr using happrox
  let L : ℕ := diam Λ + 1
  let Q_op : ℕ → Op d q Λ
    | 0 => embedOp (Finset.filter_subset _ _) (Pr 0)
    | k + 1 =>
      if k + 1 < L then embedOp (Finset.filter_subset _ _) (Pr (k + 1)) - embedOp (Finset.filter_subset _ _) (Pr k)
      else P - embedOp (Finset.filter_subset _ _) (Pr (L - 1))
  let Tr : ℕ → SuperOp d q Λ := fun r => leftMulOp (Q_op r)
  have hTr_supp : ∀ r ≤ L, SuperOpSupportedIn (ball Λ z r) (Finset.filter_subset _ _) (Tr r) := by
    intro r hr
    cases r with
    | zero => exact superOpSupportedIn_leftMulOp _ (Pr 0)
    | succ k =>
      dsimp only [Tr, Q_op]
      split_ifs with hlt
      · have hsub : ball Λ z k ⊆ ball Λ z (k + 1) := fun u hu =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, le_trans (Finset.mem_filter.mp hu).2 (Nat.le_succ k)⟩
        have hsub_op : leftMulOp (embedOp (Finset.filter_subset _ _) (Pr (k + 1)) -
            embedOp (Finset.filter_subset _ _) (Pr k)) =
            leftMulOp (embedOp (Finset.filter_subset _ _) (Pr (k + 1))) -
            leftMulOp (embedOp (Finset.filter_subset _ _) (Pr k)) := by
          ext X a b; simp [leftMulOp, Matrix.sub_mul]
        rw [hsub_op]
        exact superOpSupportedIn_sub_t72 _ (superOpSupportedIn_leftMulOp _ (Pr (k + 1)))
          (superOpSupportedIn_mono _ _ hsub (superOpSupportedIn_leftMulOp _ (Pr k)))
      · have hrL : k + 1 = L := by omega
        rw [hrL]
        exact superOpSupportedIn_mono (Finset.Subset.refl Λ) (Finset.filter_subset _ _)
          (by change Λ ⊆ ball Λ z L; rw [ball_eq_univ_of_diam_le hz (Nat.le_succ (diam Λ))]) (superOpSupportedIn_univ Λ _)
  have hTr_sum : leftMulOp P = ∑ r ∈ Finset.range (L + 1), Tr r := by
    have hsumQ : ∑ r ∈ Finset.range (L + 1), Q_op r = P := by
      have htele : ∀ k : ℕ, k ≤ L →
          ∑ r ∈ Finset.range k, Q_op r =
            if k = 0 then 0 else embedOp (Finset.filter_subset _ _) (Pr (k - 1)) := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hk)]
          cases k with
          | zero => simp [Q_op]
          | succ j =>
            have hlt : j + 1 < L := Nat.lt_of_succ_le hk
            simp [Q_op, hlt]
      rw [Finset.sum_range_succ, htele L le_rfl]
      have hQL : Q_op L = P - embedOp (Finset.filter_subset _ _) (Pr (L - 1)) := by
        dsimp only [L, Q_op]; simp
      have hLne : L ≠ 0 := Nat.succ_ne_zero _
      rw [hQL, ite_eq_right_iff.mpr fun h => absurd h hLne]; abel
    ext X a b
    simp only [LinearMap.sum_apply, Tr, leftMulOp, LinearMap.coe_mk, AddHom.coe_mk, ← Matrix.sum_mul, hsumQ]
  have hql := quasilocalNorm_le_of_decomp p z (leftMulOp P) L Tr hTr_supp hTr_sum
  refine le_trans hql ?_
  have hhs_left : ∀ A : Op d q Λ, superOpHSNorm (leftMulOp A) ≤ opNorm A := fun A =>
    superOpHSNorm_le_of_bound _ (opNorm_nonneg A) fun Y => hsNorm_mul_left_le A Y
  rw [Finset.sum_range_succ']
  have hterm0 : (1 + ((0 : ℕ) : ℝ)) ^ p * superOpHSNorm (Tr 0) ≤ 2 * C_p := by
    simp only [Nat.cast_zero, add_zero, Real.one_rpow, one_mul, Tr, Q_op]
    have h0 := hPr 0
    have hnorm0 : opNorm (embedOp (Finset.filter_subset _ _) (Pr 0)) ≤ 2 * C_p := by
      have htri : opNorm (embedOp (Finset.filter_subset _ _) (Pr 0)) ≤
          opNorm P + opNorm (P - embedOp (Finset.filter_subset _ _) (Pr 0)) := by
        have : embedOp (Finset.filter_subset _ _) (Pr 0) =
            P - (P - embedOp (Finset.filter_subset _ _) (Pr 0)) := by abel
        conv_lhs => rw [this]
        exact opNorm_sub_le _ _
      have hexp0 : Real.exp (-c_p * ((0 : ℕ) : ℝ) ^ θ_p) = 1 := by
        simp [Real.zero_rpow hθp.ne']
      rw [hexp0, mul_one] at h0
      linarith
    exact le_trans (hhs_left _) hnorm0
  have hterm_succ : ∀ k ∈ Finset.range L,
      (1 + ((k + 1 : ℕ) : ℝ)) ^ p * superOpHSNorm (Tr (k + 1)) ≤
        2 * C_p * ((2 + (k : ℝ)) ^ p * Real.exp (-c_p * (k : ℝ) ^ θ_p)) := by
    intro k hk
    have hkL : k < L := Finset.mem_range.mp hk
    have h1k : (1 + ((k + 1 : ℕ) : ℝ)) = 2 + (k : ℝ) := by push_cast; ring
    rw [h1k]
    have hQnorm : opNorm (Q_op (k + 1)) ≤ 2 * C_p * Real.exp (-c_p * (k : ℝ) ^ θ_p) := by
      dsimp only [Q_op]
      split_ifs with hlt
      · have hsplit : embedOp (Finset.filter_subset _ _) (Pr (k + 1)) -
            embedOp (Finset.filter_subset _ _) (Pr k) =
            (P - embedOp (Finset.filter_subset _ _) (Pr k)) -
            (P - embedOp (Finset.filter_subset _ _) (Pr (k + 1))) := by abel
        rw [hsplit]
        have h1 := hPr k
        have h2 := hPr (k + 1)
        have hmono : Real.exp (-c_p * ((k + 1 : ℕ) : ℝ) ^ θ_p) ≤ Real.exp (-c_p * (k : ℝ) ^ θ_p) := by
          apply Real.exp_le_exp.mpr
          have hpow : (k : ℝ) ^ θ_p ≤ ((k + 1 : ℕ) : ℝ) ^ θ_p :=
            Real.rpow_le_rpow (Nat.cast_nonneg k) (by push_cast; linarith) hθp.le
          nlinarith
        nlinarith [opNorm_sub_le (P - embedOp (Finset.filter_subset _ _) (Pr k))
          (P - embedOp (Finset.filter_subset _ _) (Pr (k + 1))), h1, h2, hmono, hCp]
      · have hk_eq : L - 1 = k := by omega
        rw [hk_eq]
        have h1 := hPr k
        linarith [mul_pos hCp (Real.exp_pos (-c_p * (k : ℝ) ^ θ_p))]
    have h2 := le_trans (hhs_left _) hQnorm
    calc (2 + (k : ℝ)) ^ p * superOpHSNorm (Tr (k + 1))
        ≤ (2 + (k : ℝ)) ^ p * (2 * C_p * Real.exp (-c_p * (k : ℝ) ^ θ_p)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * C_p * ((2 + (k : ℝ)) ^ p * Real.exp (-c_p * (k : ℝ) ^ θ_p)) := by ring
  have hsum_le : ∑ k ∈ Finset.range L, (1 + ((k + 1 : ℕ) : ℝ)) ^ p * superOpHSNorm (Tr (k + 1)) ≤
      2 * C_p * S_tail := by
    calc ∑ k ∈ Finset.range L, (1 + ((k + 1 : ℕ) : ℝ)) ^ p * superOpHSNorm (Tr (k + 1))
        ≤ ∑ k ∈ Finset.range L, 2 * C_p * ((2 + (k : ℝ)) ^ p * Real.exp (-c_p * (k : ℝ) ^ θ_p)) :=
          Finset.sum_le_sum hterm_succ
      _ = 2 * C_p * ∑ k ∈ Finset.range L, (2 + (k : ℝ)) ^ p * Real.exp (-c_p * (k : ℝ) ^ θ_p) := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * C_p * S_tail :=
          mul_le_mul_of_nonneg_left (hsumm.sum_le_tsum (Finset.range L) fun _ _ => by positivity) (by positivity)
  dsimp only [C_ql]; linarith

set_option maxHeartbeats 400000 in
/-- Conjugation of `quasilocalNorm` by a stretched-exponentially localized doubled unitary `(V, Vinv)`:
`quasilocalNorm p₀ y (V ∘ T ∘ Vinv) ≤ C_conj * quasilocalNorm (p₀ + d) y T`. -/
theorem quasilocalNorm_conj_le {d q : ℕ} (p₀ C_v c_v θ : ℝ)
    (hp₀ : 0 ≤ p₀) (hCv : 0 < C_v) (hcv : 0 < c_v) (hθ : 0 < θ) :
    ∃ C_conj : ℝ, 0 < C_conj ∧
      ∀ (Λ : Finset (Site d)) (V Vinv : SuperOp d q Λ),
        IsDoubledUnitary V → IsDoubledUnitary Vinv →
        (∀ (S : Finset (Site d)) (hS : S ⊆ Λ) (Φ : SuperOp d q Λ),
          SuperOpSupportedIn S hS Φ → ∀ r : ℕ,
            ∃ Ψ : SuperOp d q Λ,
              SuperOpSupportedIn (nbhd Λ S r) (Finset.filter_subset _ _) Ψ ∧
              superOpHSNorm ((V.comp (Φ.comp Vinv)) - Ψ) ≤
                C_v * (S.card : ℝ) * superOpHSNorm Φ * Real.exp (-c_v * (r : ℝ) ^ θ)) →
        ∀ (y : Site d), y ∈ Λ → ∀ (T : SuperOp d q Λ),
          quasilocalNorm p₀ y (V.comp (T.comp Vinv)) ≤
            C_conj * quasilocalNorm (p₀ + (d : ℝ)) y T := by
  have hsumm : Summable (fun m : ℕ => (2 + (m : ℝ)) ^ p₀ * Real.exp (-c_v * (m : ℝ) ^ θ)) := by
    have hbase := summable_rpow_mul_exp_neg_rpow (p := p₀) hcv hθ
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) (hbase.mul_left ((2 : ℝ) ^ p₀))
    have h2m : (2 + (m : ℝ)) ^ p₀ ≤ (2 : ℝ) ^ p₀ * (1 + (m : ℝ)) ^ p₀ := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hp₀
    calc (2 + (m : ℝ)) ^ p₀ * Real.exp (-c_v * (m : ℝ) ^ θ)
        ≤ ((2 : ℝ) ^ p₀ * (1 + (m : ℝ)) ^ p₀) * Real.exp (-c_v * (m : ℝ) ^ θ) :=
          mul_le_mul_of_nonneg_right h2m (Real.exp_pos _).le
      _ = (2 : ℝ) ^ p₀ * ((1 + (m : ℝ)) ^ p₀ * Real.exp (-c_v * (m : ℝ) ^ θ)) := by ring
  let S_tail : ℝ := ∑' m : ℕ, (2 + (m : ℝ)) ^ p₀ * Real.exp (-c_v * (m : ℝ) ^ θ)
  have hS_nn : 0 ≤ S_tail := tsum_nonneg fun _ => by positivity
  let C_conj : ℝ := 1 + C_v * (2 : ℝ) ^ d * (1 + 2 * S_tail)
  refine ⟨C_conj, by positivity, fun Λ V Vinv hVu hVinvu hVloc y hy T => ?_⟩
  have hV_norm : superOpHSNorm V ≤ 1 := superOpHSNorm_isDoubledUnitary_le hVu
  have hVinv_norm : superOpHSNorm Vinv ≤ 1 := superOpHSNorm_isDoubledUnitary_le hVinvu
  -- Single-term shell bound for `Φ` supported in `ball Λ y r₀`
  have hsingle : ∀ (r₀ : ℕ) (Φ : SuperOp d q Λ),
      SuperOpSupportedIn (ball Λ y r₀) (Finset.filter_subset _ _) Φ →
      ∃ (R_out : ℕ) (Ψs : ℕ → SuperOp d q Λ),
        (∀ r ≤ R_out, SuperOpSupportedIn (ball Λ y r) (Finset.filter_subset _ _) (Ψs r)) ∧
        V.comp (Φ.comp Vinv) = ∑ r ∈ Finset.range (R_out + 1), Ψs r ∧
        ∑ r ∈ Finset.range (R_out + 1), (1 + (r : ℝ)) ^ p₀ * superOpHSNorm (Ψs r) ≤
          C_conj * (1 + (r₀ : ℝ)) ^ (p₀ + (d : ℝ)) * superOpHSNorm Φ := by
    intro r₀ Φ hΦ
    classical
    choose Ψ hΨ using hVloc (ball Λ y r₀) (Finset.filter_subset _ _) Φ hΦ
    let L : ℕ := diam Λ + 1
    let R_out : ℕ := r₀ + L
    let W := V.comp (Φ.comp Vinv)
    have hW_norm : superOpHSNorm W ≤ superOpHSNorm Φ := by
      calc superOpHSNorm (V.comp (Φ.comp Vinv))
          ≤ superOpHSNorm V * superOpHSNorm (Φ.comp Vinv) := superOpHSNorm_comp_le _ _
        _ ≤ 1 * (superOpHSNorm Φ * superOpHSNorm Vinv) :=
            mul_le_mul hV_norm (superOpHSNorm_comp_le _ _) (superOpHSNorm_nonneg _) zero_le_one
        _ ≤ 1 * (superOpHSNorm Φ * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hVinv_norm (superOpHSNorm_nonneg _)) zero_le_one
        _ = superOpHSNorm Φ := by ring
    have hnbhd_sub : ∀ m : ℕ, nbhd Λ (ball Λ y r₀) m ⊆ ball Λ y (r₀ + m) := fun m u hu => by
      obtain ⟨huΛ, v, hv, hvu⟩ := Finset.mem_filter.mp hu
      have hyv := (Finset.mem_filter.mp hv).2
      have htri := (proof_core_lattice_and_coloring.1 d y v u).2.2.1
      exact Finset.mem_filter.mpr ⟨huΛ, by omega⟩
    let shell : ℕ → SuperOp d q Λ := fun m =>
      if m = 0 then Ψ 0
      else if m < L then Ψ m - Ψ (m - 1)
      else W - Ψ (L - 1)
    let Ψs : ℕ → SuperOp d q Λ := fun r => if r < r₀ then 0 else shell (r - r₀)
    refine ⟨R_out, Ψs, ?_, ?_, ?_⟩
    · intro r hr
      dsimp only [Ψs]
      split_ifs with hlt
      · exact superOpSupportedIn_zero_t72 _
      · set m := r - r₀
        have hr_eq : r₀ + m = r := by omega
        dsimp only [shell]; split_ifs with hm0 hmlt
        · have hsub : nbhd Λ (ball Λ y r₀) 0 ⊆ ball Λ y r := by rw [← hr_eq, hm0]; exact hnbhd_sub 0
          exact superOpSupportedIn_mono _ _ hsub (hΨ 0).1
        · have hsub1 : nbhd Λ (ball Λ y r₀) m ⊆ ball Λ y r := by rw [← hr_eq]; exact hnbhd_sub m
          have hsub2 : nbhd Λ (ball Λ y r₀) (m - 1) ⊆ ball Λ y r := by
            have : ball Λ y (r₀ + (m - 1)) ⊆ ball Λ y r := fun u hu =>
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, by have := (Finset.mem_filter.mp hu).2; omega⟩
            exact (hnbhd_sub (m - 1)).trans this
          exact superOpSupportedIn_sub_t72 _
            (superOpSupportedIn_mono _ _ hsub1 (hΨ m).1)
            (superOpSupportedIn_mono _ _ hsub2 (hΨ (m - 1)).1)
        · have hdiam : diam Λ ≤ r := by omega
          exact superOpSupportedIn_mono (Finset.Subset.refl Λ) (Finset.filter_subset _ _)
            (by change Λ ⊆ ball Λ y r; rw [ball_eq_univ_of_diam_le hy hdiam]) (superOpSupportedIn_univ Λ _)
    · have hshift : ∑ r ∈ Finset.range (R_out + 1), Ψs r = ∑ m ∈ Finset.range (L + 1), shell m := by
        dsimp only [R_out, Ψs]
        rw [show r₀ + L + 1 = r₀ + (L + 1) by omega, Finset.sum_range_add]
        have hzero : ∑ i ∈ Finset.range r₀, (if i < r₀ then (0 : SuperOp d q Λ) else shell (i - r₀)) = 0 :=
          Finset.sum_eq_zero fun i hi => if_pos (Finset.mem_range.mp hi)
        rw [hzero, zero_add]
        apply Finset.sum_congr rfl; intro m _
        have hnot : ¬ (r₀ + m < r₀) := by omega
        simp [hnot]
      rw [hshift]
      have htele : ∀ k : ℕ, k ≤ L → ∑ m ∈ Finset.range k, shell m = if k = 0 then 0 else Ψ (k - 1) := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hk)]
          by_cases hk0 : k = 0
          · subst hk0; simp [shell]
          · have hklt : k < L := Nat.lt_of_succ_le hk
            simp [shell, hk0, hklt]
      rw [Finset.sum_range_succ, htele L le_rfl]
      have hLne : L ≠ 0 := Nat.succ_ne_zero _
      simp [shell, hLne, W]
    · have hshift_val : ∑ r ∈ Finset.range (R_out + 1), (1 + (r : ℝ)) ^ p₀ * superOpHSNorm (Ψs r) =
          ∑ m ∈ Finset.range (L + 1), (1 + ((r₀ + m : ℕ) : ℝ)) ^ p₀ * superOpHSNorm (shell m) := by
        dsimp only [R_out, Ψs]
        rw [show r₀ + L + 1 = r₀ + (L + 1) by omega, Finset.sum_range_add]
        have hzero : ∑ i ∈ Finset.range r₀,
            (1 + (i : ℝ)) ^ p₀ * superOpHSNorm (if i < r₀ then (0 : SuperOp d q Λ) else shell (i - r₀)) = 0 := by
          apply Finset.sum_eq_zero; intro i hi
          rw [if_pos (Finset.mem_range.mp hi)]
          have h0 : superOpHSNorm (0 : SuperOp d q Λ) = 0 :=
            le_antisymm (superOpHSNorm_le_of_bound 0 le_rfl (fun _ => by simp [hsNorm_zero])) (superOpHSNorm_nonneg 0)
          rw [h0, mul_zero]
        rw [hzero, zero_add]
        apply Finset.sum_congr rfl; intro m _
        have hnot : ¬ (r₀ + m < r₀) := by omega
        simp [hnot]
      rw [hshift_val, Finset.sum_range_succ']
      have hcard_ball : ((ball Λ y r₀).card : ℝ) ≤ (2 : ℝ) ^ d * (1 + (r₀ : ℝ)) ^ (d : ℝ) := by
        have hb : ((ball Λ y r₀).card : ℝ) ≤ ((2 * r₀ + 1) ^ d : ℝ) := by
          exact_mod_cast (proof_core_lattice_and_coloring.2.2.1 d Λ y r₀)
        have h2r : ((2 * r₀ + 1 : ℕ) : ℝ) ≤ 2 * (1 + (r₀ : ℝ)) := by push_cast; linarith
        calc ((ball Λ y r₀).card : ℝ) ≤ ((2 * r₀ + 1 : ℕ) : ℝ) ^ d := by exact_mod_cast (proof_core_lattice_and_coloring.2.2.1 d Λ y r₀)
          _ ≤ (2 * (1 + (r₀ : ℝ))) ^ d := pow_le_pow_left₀ (by positivity) h2r d
          _ = (2 : ℝ) ^ d * (1 + (r₀ : ℝ)) ^ d := mul_pow ..
          _ = (2 : ℝ) ^ d * (1 + (r₀ : ℝ)) ^ (d : ℝ) := by rw [Real.rpow_natCast]
      have h0_bd : (1 + ((r₀ + 0 : ℕ) : ℝ)) ^ p₀ * superOpHSNorm (shell 0) ≤
          (1 + C_v * (2 : ℝ) ^ d) * (1 + (r₀ : ℝ)) ^ (p₀ + (d : ℝ)) * superOpHSNorm Φ := by
        simp only [Nat.add_zero, shell, ↓reduceIte]
        have hΨ0 : superOpHSNorm (Ψ 0) ≤ (1 + C_v * ((ball Λ y r₀).card : ℝ)) * superOpHSNorm Φ := by
          have htri : superOpHSNorm (Ψ 0) ≤ superOpHSNorm W + superOpHSNorm (W - Ψ 0) := by
            have : Ψ 0 = W - (W - Ψ 0) := by abel
            conv_lhs => rw [this]
            exact superOpHSNorm_sub_le _ _
          have h0 := (hΨ 0).2
          have hexp0 : Real.exp (-c_v * ((0 : ℕ) : ℝ) ^ θ) = 1 := by simp [Real.zero_rpow hθ.ne']
          rw [hexp0, mul_one] at h0
          linarith
        have h1le : (1 : ℝ) ≤ (1 + (r₀ : ℝ)) ^ (d : ℝ) :=
          Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) r₀]) (Nat.cast_nonneg d)
        have hcoef : 1 + C_v * ((ball Λ y r₀).card : ℝ) ≤ (1 + C_v * (2 : ℝ) ^ d) * (1 + (r₀ : ℝ)) ^ (d : ℝ) := by
          nlinarith [hcard_ball, h1le]
        rw [Real.rpow_add (by positivity : (0 : ℝ) < 1 + (r₀ : ℝ))]
        calc (1 + (r₀ : ℝ)) ^ p₀ * superOpHSNorm (Ψ 0)
            ≤ (1 + (r₀ : ℝ)) ^ p₀ * ((1 + C_v * ((ball Λ y r₀).card : ℝ)) * superOpHSNorm Φ) :=
              mul_le_mul_of_nonneg_left hΨ0 (by positivity)
          _ ≤ (1 + (r₀ : ℝ)) ^ p₀ * (((1 + C_v * (2 : ℝ) ^ d) * (1 + (r₀ : ℝ)) ^ (d : ℝ)) * superOpHSNorm Φ) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef (superOpHSNorm_nonneg _)) (by positivity)
          _ = (1 + C_v * (2 : ℝ) ^ d) * ((1 + (r₀ : ℝ)) ^ p₀ * (1 + (r₀ : ℝ)) ^ (d : ℝ)) * superOpHSNorm Φ := by ring
      have hsucc_bd : ∀ m ∈ Finset.range L,
          (1 + ((r₀ + (m + 1) : ℕ) : ℝ)) ^ p₀ * superOpHSNorm (shell (m + 1)) ≤
            (2 * C_v * (2 : ℝ) ^ d * (1 + (r₀ : ℝ)) ^ (p₀ + (d : ℝ)) * superOpHSNorm Φ) *
              ((2 + (m : ℝ)) ^ p₀ * Real.exp (-c_v * (m : ℝ) ^ θ)) := by
        intro m hm
        have hmL : m < L := Finset.mem_range.mp hm
        have hpow_split : (1 + ((r₀ + (m + 1) : ℕ) : ℝ)) ^ p₀ ≤
            (1 + (r₀ : ℝ)) ^ p₀ * (2 + (m : ℝ)) ^ p₀ := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          apply Real.rpow_le_rpow (by positivity) _ hp₀
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) r₀, Nat.cast_nonneg (α := ℝ) m]
        have hsn : superOpHSNorm (shell (m + 1)) ≤
            2 * C_v * ((ball Λ y r₀).card : ℝ) * superOpHSNorm Φ * Real.exp (-c_v * (m : ℝ) ^ θ) := by
          dsimp only [shell]
          rw [ite_eq_right_iff.mpr fun h => absurd h (Nat.succ_ne_zero m)]
          split_ifs with hlt
          · simp only [Nat.add_sub_cancel]
            have hsp : Ψ (m + 1) - Ψ m = (W - Ψ m) - (W - Ψ (m + 1)) := by abel
            rw [hsp]
            have h1 := (hΨ m).2
            have h2 := (hΨ (m + 1)).2
            have hmono : Real.exp (-c_v * ((m + 1 : ℕ) : ℝ) ^ θ) ≤ Real.exp (-c_v * (m : ℝ) ^ θ) := by
              apply Real.exp_le_exp.mpr
              have hpow : (m : ℝ) ^ θ ≤ ((m + 1 : ℕ) : ℝ) ^ θ :=
                Real.rpow_le_rpow (Nat.cast_nonneg m) (by push_cast; linarith) hθ.le
              nlinarith
            have h2' : superOpHSNorm (W - Ψ (m + 1)) ≤
                C_v * ((ball Λ y r₀).card : ℝ) * superOpHSNorm Φ * Real.exp (-c_v * (m : ℝ) ^ θ) :=
              le_trans h2 (mul_le_mul_of_nonneg_left hmono
                (mul_nonneg (mul_nonneg hCv.le (Nat.cast_nonneg _)) (superOpHSNorm_nonneg _)))
            linarith [superOpHSNorm_sub_le (W - Ψ m) (W - Ψ (m + 1))]
          · have hm_eq : L - 1 = m := by omega
            rw [hm_eq]
            have h1 := (hΨ m).2
            have hnn : 0 ≤ C_v * ((ball Λ y r₀).card : ℝ) * superOpHSNorm Φ * Real.exp (-c_v * (m : ℝ) ^ θ) :=
              mul_nonneg (mul_nonneg (mul_nonneg hCv.le (Nat.cast_nonneg _)) (superOpHSNorm_nonneg _)) (Real.exp_pos _).le
            linarith
        rw [Real.rpow_add (by positivity : (0 : ℝ) < 1 + (r₀ : ℝ))]
        calc (1 + ((r₀ + (m + 1) : ℕ) : ℝ)) ^ p₀ * superOpHSNorm (shell (m + 1))
            ≤ ((1 + (r₀ : ℝ)) ^ p₀ * (2 + (m : ℝ)) ^ p₀) *
                (2 * C_v * ((ball Λ y r₀).card : ℝ) * superOpHSNorm Φ * Real.exp (-c_v * (m : ℝ) ^ θ)) :=
              mul_le_mul hpow_split hsn (superOpHSNorm_nonneg _) (by positivity)
          _ ≤ ((1 + (r₀ : ℝ)) ^ p₀ * (2 + (m : ℝ)) ^ p₀) *
                (2 * C_v * ((2 : ℝ) ^ d * (1 + (r₀ : ℝ)) ^ (d : ℝ)) * superOpHSNorm Φ * Real.exp (-c_v * (m : ℝ) ^ θ)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have h1 := mul_le_mul_of_nonneg_left hcard_ball (by positivity : (0 : ℝ) ≤ 2 * C_v)
              have h2 := mul_le_mul_of_nonneg_right h1 (superOpHSNorm_nonneg Φ)
              have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-c_v * (m : ℝ) ^ θ)).le
              linarith
          _ = _ := by ring
      have hsum_succ : ∑ m ∈ Finset.range L, (1 + ((r₀ + (m + 1) : ℕ) : ℝ)) ^ p₀ * superOpHSNorm (shell (m + 1)) ≤
          (2 * C_v * (2 : ℝ) ^ d * S_tail) * (1 + (r₀ : ℝ)) ^ (p₀ + (d : ℝ)) * superOpHSNorm Φ := by
        calc _ ≤ ∑ m ∈ Finset.range L,
                (2 * C_v * (2 : ℝ) ^ d * (1 + (r₀ : ℝ)) ^ (p₀ + (d : ℝ)) * superOpHSNorm Φ) *
                  ((2 + (m : ℝ)) ^ p₀ * Real.exp (-c_v * (m : ℝ) ^ θ)) :=
              Finset.sum_le_sum hsucc_bd
          _ = (2 * C_v * (2 : ℝ) ^ d * (1 + (r₀ : ℝ)) ^ (p₀ + (d : ℝ)) * superOpHSNorm Φ) *
                ∑ m ∈ Finset.range L, (2 + (m : ℝ)) ^ p₀ * Real.exp (-c_v * (m : ℝ) ^ θ) := by
              rw [← Finset.mul_sum]
          _ ≤ (2 * C_v * (2 : ℝ) ^ d * (1 + (r₀ : ℝ)) ^ (p₀ + (d : ℝ)) * superOpHSNorm Φ) * S_tail :=
              mul_le_mul_of_nonneg_left (hsumm.sum_le_tsum (Finset.range L) fun _ _ => by positivity)
                (mul_nonneg (by positivity) (superOpHSNorm_nonneg Φ))
          _ = _ := by ring
      dsimp only [C_conj]; linarith
  -- Sum over any decomposition of `T` and take `sInf`!
  have hCpos : 0 < C_conj := by positivity
  rw [← div_le_iff₀' hCpos]
  apply le_csInf (quasilocalNorm_set_nonempty (p₀ + (d : ℝ)) hy T)
  rintro val ⟨R, Tr, hsupp, hsum, rfl⟩
  rw [div_le_iff₀' hCpos]
  classical
  have hch : ∀ r ∈ Finset.range (R + 1),
      ∃ (R_out : ℕ) (Ψs : ℕ → SuperOp d q Λ),
        (∀ k ≤ R_out, SuperOpSupportedIn (ball Λ y k) (Finset.filter_subset _ _) (Ψs k)) ∧
        V.comp ((Tr r).comp Vinv) = ∑ k ∈ Finset.range (R_out + 1), Ψs k ∧
        ∑ k ∈ Finset.range (R_out + 1), (1 + (k : ℝ)) ^ p₀ * superOpHSNorm (Ψs k) ≤
          C_conj * (1 + (r : ℝ)) ^ (p₀ + (d : ℝ)) * superOpHSNorm (Tr r) := fun r hr =>
    hsingle r (Tr r) (hsupp r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
  choose R_out Ψs hΨs using hch
  let Rmax : ℕ := (Finset.range (R + 1)).attach.sup (fun r => R_out r.1 r.2)
  let Tot : ℕ → SuperOp d q Λ := fun k =>
    ∑ r ∈ (Finset.range (R + 1)).attach, if k ≤ R_out r.1 r.2 then Ψs r.1 r.2 k else 0
  have hTot_supp : ∀ k ≤ Rmax, SuperOpSupportedIn (ball Λ y k) (Finset.filter_subset _ _) (Tot k) := by
    intro k _
    apply superOpSupportedIn_sum _ _ _
    intro r _; split_ifs with hk
    · exact (hΨs r.1 r.2).1 k hk
    · exact superOpSupportedIn_zero_t72 _
  have hTot_sum : V.comp (T.comp Vinv) = ∑ k ∈ Finset.range (Rmax + 1), Tot k := by
    have hV_sum : V.comp (T.comp Vinv) = ∑ r ∈ (Finset.range (R + 1)).attach, V.comp ((Tr r.1).comp Vinv) := by
      rw [hsum]
      ext X a b
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
      rw [Finset.sum_attach (s := Finset.range (R + 1)) (f := fun r => V (Tr r (Vinv X)))]
    rw [hV_sum]
    dsimp only [Tot]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    rw [(hΨs r.1 r.2).2.1]
    have hle : R_out r.1 r.2 ≤ Rmax :=
      Finset.le_sup (f := fun a : {x // x ∈ Finset.range (R + 1)} => R_out a.1 a.2)
        (Finset.mem_attach _ r)
    rw [← Finset.sum_filter]
    have hfilt_eq : (Finset.range (Rmax + 1)).filter (fun k => k ≤ R_out r.1 r.2) =
        Finset.range (R_out r.1 r.2 + 1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt_eq]
  refine le_trans (quasilocalNorm_le_of_decomp p₀ y (V.comp (T.comp Vinv)) Rmax Tot hTot_supp hTot_sum) ?_
  calc ∑ k ∈ Finset.range (Rmax + 1), (1 + (k : ℝ)) ^ p₀ * superOpHSNorm (Tot k)
      ≤ ∑ k ∈ Finset.range (Rmax + 1), (1 + (k : ℝ)) ^ p₀ *
          ∑ r ∈ (Finset.range (R + 1)).attach,
            superOpHSNorm (if k ≤ R_out r.1 r.2 then Ψs r.1 r.2 k else 0) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (superOpHSNorm_sum_le _ _) (by positivity)
    _ = ∑ r ∈ (Finset.range (R + 1)).attach,
          ∑ k ∈ Finset.range (Rmax + 1),
            (1 + (k : ℝ)) ^ p₀ * superOpHSNorm (if k ≤ R_out r.1 r.2 then Ψs r.1 r.2 k else 0) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ = ∑ r ∈ (Finset.range (R + 1)).attach,
          ∑ k ∈ Finset.range (R_out r.1 r.2 + 1), (1 + (k : ℝ)) ^ p₀ * superOpHSNorm (Ψs r.1 r.2 k) := by
        apply Finset.sum_congr rfl; intro r _
        have hle : R_out r.1 r.2 ≤ Rmax :=
          Finset.le_sup (f := fun a : {x // x ∈ Finset.range (R + 1)} => R_out a.1 a.2)
            (Finset.mem_attach _ r)
        have hite : ∀ k : ℕ, (1 + (k : ℝ)) ^ p₀ * superOpHSNorm (if k ≤ R_out r.1 r.2 then Ψs r.1 r.2 k else 0) =
            if k ≤ R_out r.1 r.2 then (1 + (k : ℝ)) ^ p₀ * superOpHSNorm (Ψs r.1 r.2 k) else 0 := fun k => by
          split_ifs
          · rfl
          · have h0 : superOpHSNorm (0 : SuperOp d q Λ) = 0 :=
              le_antisymm (superOpHSNorm_le_of_bound 0 le_rfl (fun _ => by simp [hsNorm_zero])) (superOpHSNorm_nonneg 0)
            rw [h0, mul_zero]
        simp_rw [hite, ← Finset.sum_filter]
        have hfilt_eq : (Finset.range (Rmax + 1)).filter (fun k => k ≤ R_out r.1 r.2) =
            Finset.range (R_out r.1 r.2 + 1) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilt_eq]
    _ ≤ ∑ r ∈ (Finset.range (R + 1)).attach,
          C_conj * (1 + (r.1 : ℝ)) ^ (p₀ + (d : ℝ)) * superOpHSNorm (Tr r.1) :=
        Finset.sum_le_sum fun r _ => (hΨs r.1 r.2).2.2
    _ = C_conj * ∑ r ∈ Finset.range (R + 1), (1 + (r : ℝ)) ^ (p₀ + (d : ℝ)) * superOpHSNorm (Tr r) := by
        rw [Finset.sum_attach (s := Finset.range (R + 1))
          (f := fun r => C_conj * (1 + (r : ℝ)) ^ (p₀ + (d : ℝ)) * superOpHSNorm (Tr r)),
          Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r _; ring

/-- Hilbert–Schmidt norm of a tensor product `embedOp hB A * embedOp sdiff C` factors as `hsNorm A * hsNorm C`. -/
private lemma hsNorm_embedOp_mul_sdiff_t72 {d q : ℕ} {B Λ : Finset (Site d)} (hB : B ⊆ Λ)
    (A : Op d q B) (C : Op d q (Λ \ B)) :
    hsNorm (embedOp hB A * embedOp Finset.sdiff_subset C) = hsNorm A * hsNorm C := by
  have hsq : (hsNorm (embedOp hB A * embedOp Finset.sdiff_subset C)) ^ 2 = (hsNorm A * hsNorm C) ^ 2 := by
    rw [mul_pow, hsNorm_sq_eq_sum_mat, hsNorm_sq_eq_sum_mat, hsNorm_sq_eq_sum_mat]
    let e : Config d q B × Config d q (Λ \ B) ≃ Config d q Λ :=
      { toFun := fun p => mergeConfig p.1 p.2
        invFun := fun f => (fun x => f ⟨x.1, hB x.2⟩, fun y => f ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)
        left_inv := fun ⟨a, c⟩ => by
          apply Prod.ext
          · funext x; simp [mergeConfig, x.2]
          · funext y; simp [mergeConfig, (Finset.mem_sdiff.mp y.2).2]
        right_inv := fun f => by funext i; dsimp only [mergeConfig]; split_ifs <;> rfl }
    have hprod : ∀ (a₁ a₂ : Config d q B) (c₁ c₂ : Config d q (Λ \ B)),
        (embedOp hB A * embedOp Finset.sdiff_subset C) (mergeConfig a₁ c₁) (mergeConfig a₂ c₂) =
          A a₁ a₂ * C c₁ c₂ := by
      intro a₁ a₂ c₁ c₂
      simp only [Matrix.mul_apply, embedOp, Matrix.of_apply]
      rw [Finset.sum_eq_single (mergeConfig a₂ c₁)]
      · have h1 : ∀ i : Λ, i.1 ∉ B → mergeConfig a₁ c₁ i = mergeConfig a₂ c₁ i := fun i hi => by
          simp [mergeConfig, hi]
        have h2 : ∀ i : Λ, i.1 ∉ Λ \ B → mergeConfig a₂ c₁ i = mergeConfig a₂ c₂ i := fun i hi => by
          have hiB : i.1 ∈ B := by by_contra hnot; exact hi (Finset.mem_sdiff.mpr ⟨i.2, hnot⟩)
          simp [mergeConfig, hiB]
        rw [ite_eq_left_iff.mpr fun h => absurd h1 h, ite_eq_left_iff.mpr fun h => absurd h2 h]
        congr 1
        · congr 1 <;> funext x <;> simp [mergeConfig, x.2]
        · congr 1 <;> funext y <;> simp [mergeConfig, (Finset.mem_sdiff.mp y.2).2]
      · intro w _ hw
        by_cases h1 : ∀ i : Λ, i.1 ∉ B → mergeConfig a₁ c₁ i = w i
        · by_cases h2 : ∀ i : Λ, i.1 ∉ Λ \ B → w i = mergeConfig a₂ c₂ i
          · exfalso; apply hw; funext i; dsimp only [mergeConfig]; split_ifs with hi
            · simpa [mergeConfig, hi] using h2 i fun hm => (Finset.mem_sdiff.mp hm).2 hi
            · simpa [mergeConfig, hi] using (h1 i hi).symm
          · rw [ite_eq_right_iff.mpr fun h => absurd h h2, mul_zero]
        · rw [ite_eq_right_iff.mpr fun h => absurd h h1, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hinner : ∀ p : Config d q B × Config d q (Λ \ B),
        ∑ j : Config d q Λ, ‖(embedOp hB A * embedOp Finset.sdiff_subset C) (e p) j‖ ^ 2 =
        (∑ a₂ : Config d q B, ‖A p.1 a₂‖ ^ 2) * (∑ c₂ : Config d q (Λ \ B), ‖C p.2 c₂‖ ^ 2) := fun ⟨a₁, c₁⟩ => by
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      simp only [e, Equiv.coe_fn_mk, hprod, norm_mul, mul_pow]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro a₂ _
      rw [Finset.mul_sum]
    have hstep : ∀ a₁ : Config d q B,
        ∑ c₁ : Config d q (Λ \ B), ∑ j : Config d q Λ,
          ‖(embedOp hB A * embedOp Finset.sdiff_subset C) (e (a₁, c₁)) j‖ ^ 2 =
        (∑ a₂ : Config d q B, ‖A a₁ a₂‖ ^ 2) * ∑ c₁ : Config d q (Λ \ B), ∑ c₂ : Config d q (Λ \ B), ‖C c₁ c₂‖ ^ 2 := fun a₁ => by
      simp_rw [hinner (a₁, _), ← Finset.mul_sum]
    simp_rw [hstep, ← Finset.sum_mul]
  nlinarith [hsNorm_nonneg_mat (embedOp hB A * embedOp Finset.sdiff_subset C),
    mul_nonneg (hsNorm_nonneg_mat A) (hsNorm_nonneg_mat C)]

/-- Exact action of a superoperator `Φ` supported in `B ⊆ Λ` on a `twirlOp B`-fixed operator:
`hsNorm (Φ W) = hsNorm (Φ (bellState Λ)) * hsNorm W`. -/
lemma hsNorm_supportedIn_twirl_fixed {d q : ℕ} {B Λ : Finset (Site d)} (hB : B ⊆ Λ)
    {Φ : SuperOp d q Λ} (hΦ : SuperOpSupportedIn B hB Φ)
    {W : Op d q Λ} (hW : twirlOp B W = W) :
    hsNorm (Φ W) = hsNorm (Φ (bellState Λ)) * hsNorm W := by
  obtain ⟨Φ₀, hΦ₀⟩ := hΦ
  have hinter : Λ ∩ B = B := Finset.inter_eq_right.mpr hB
  let dB : ℝ := (2 : ℝ) ^ (q * B.card)
  let dΛ : ℝ := (2 : ℝ) ^ (q * Λ.card)
  let dC : ℝ := (2 : ℝ) ^ (q * (Λ \ B).card)
  have hd_prod : dB * dC = dΛ := by
    dsimp only [dB, dC, dΛ]
    rw [← pow_add, ← mul_add, add_comm B.card (Λ \ B).card, Finset.card_sdiff_add_card_eq_card hB]
  have hs1B : hsNorm (1 : Op d q B) = Real.sqrt dB := by
    unfold hsNorm; rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.trace_one, Fintype.card_pi,
      Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← pow_mul]
    congr 1
    rw [show (((2 ^ (q * B.card) : ℕ) : ℂ)) = ((dB : ℝ) : ℂ) by dsimp only [dB]; push_cast; rfl,
      Complex.ofReal_re]
  have hs1C : hsNorm (1 : Op d q (Λ \ B)) = Real.sqrt dC := by
    unfold hsNorm; rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.trace_one, Fintype.card_pi,
      Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← pow_mul]
    congr 1
    rw [show (((2 ^ (q * (Λ \ B).card) : ℕ) : ℂ)) = ((dC : ℝ) : ℂ) by dsimp only [dC]; push_cast; rfl,
      Complex.ofReal_re]
  have hbell_eq : bellState Λ = ((Real.sqrt dΛ)⁻¹ : ℂ) • (embedOp hB (1 : Op d q B) * embedOp Finset.sdiff_subset (1 : Op d q (Λ \ B))) := by
    unfold bellState; rw [embedOp_one, embedOp_one, Matrix.mul_one]
  have hΦbell : hsNorm (Φ (bellState Λ)) = (Real.sqrt dB)⁻¹ * hsNorm (Φ₀ 1) := by
    rw [hbell_eq, map_smul, hΦ₀ 1 1, hsNorm_smul, hsNorm_embedOp_mul_sdiff_t72 hB, hs1C,
      norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
    have hsqrt_prod : Real.sqrt dΛ = Real.sqrt dB * Real.sqrt dC := by
      rw [← hd_prod, Real.sqrt_mul (by positivity)]
    rw [hsqrt_prod, mul_inv]
    have hCne : Real.sqrt dC ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hCne]
  let C : Op d q (Λ \ B) := partialTrace (X := Λ \ B) W
  have hW_eq : W = ((dB : ℂ)⁻¹) • (embedOp hB (1 : Op d q B) * embedOp Finset.sdiff_subset C) := by
    rw [← hW]; unfold twirlOp; rw [hinter, embedOp_one, Matrix.one_mul]; congr 1
    dsimp only [dB]; push_cast; rfl
  have hW_norm : hsNorm W = (Real.sqrt dB)⁻¹ * hsNorm C := by
    conv_lhs => rw [hW_eq]
    rw [hsNorm_smul, hsNorm_embedOp_mul_sdiff_t72 hB, hs1B, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < dB)]
    have hBpos : 0 < Real.sqrt dB := Real.sqrt_pos.mpr (by positivity)
    have hinv : dB⁻¹ = (Real.sqrt dB)⁻¹ * (Real.sqrt dB)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    rw [hinv]; field_simp [hBpos.ne']
  have hΦW_norm : hsNorm (Φ W) = dB⁻¹ * (hsNorm (Φ₀ 1) * hsNorm C) := by
    conv_lhs => rw [hW_eq]
    rw [map_smul, hΦ₀ 1 C, hsNorm_smul, hsNorm_embedOp_mul_sdiff_t72 hB, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity : 0 < dB)]
  rw [hΦW_norm, hΦbell, hW_norm]
  have hinv : dB⁻¹ = (Real.sqrt dB)⁻¹ * (Real.sqrt dB)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  rw [hinv]; ring

/-- Slicewise `hsNorm` bound for `embedCopySuperOp c Φ`:
`hsNorm (embedCopySuperOp c Φ M) ≤ superOpHSNorm Φ * hsNorm M`. -/
lemma hsNorm_embedCopySuperOp_le {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m)
    (Φ : SuperOp d q Λ) (M : TensorOp m d q Λ) :
    hsNorm (embedCopySuperOp c Φ M) ≤ superOpHSNorm Φ * hsNorm M := by
  let Rest := { c' : Fin m // c' ≠ c } → Config d q Λ
  let merge (a : Config d q Λ) (r : Rest) : TensorConfig m d q Λ :=
    fun c' => if h : c' = c then a else r ⟨c', h⟩
  let e : Config d q Λ × Rest ≃ TensorConfig m d q Λ :=
    { toFun := fun p => merge p.1 p.2
      invFun := fun f => (f c, fun c' => f c'.1)
      left_inv := fun ⟨a, r⟩ => by apply Prod.ext <;> [simp [merge]; (funext c' x; simp [merge, c'.2])]
      right_inv := fun f => by funext c'; dsimp only [merge]; split_ifs with h <;> [subst h; skip] <;> rfl }
  have hupd : ∀ (a a' : Config d q Λ) (r : Rest), Function.update (merge a r) c a' = merge a' r :=
    fun a a' r => by
      funext c'; dsimp only [merge]; by_cases h : c' = c
      · subst h; simp
      · simp [h]
  have hsq : (hsNorm (embedCopySuperOp c Φ M)) ^ 2 ≤ (superOpHSNorm Φ * hsNorm M) ^ 2 := by
    rw [mul_pow, hsNorm_sq_eq_sum_mat, hsNorm_sq_eq_sum_mat]
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
    conv_rhs => rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro r₁ _
    have hinner : ∀ (f : Config d q Λ → TensorConfig m d q Λ → ℝ),
        ∑ a : Config d q Λ, ∑ w : TensorConfig m d q Λ, f a w =
        ∑ r₂ : Rest, ∑ a : Config d q Λ, ∑ b : Config d q Λ, f a (merge b r₂) := fun f => by
      have h1 : ∀ a : Config d q Λ, ∑ w : TensorConfig m d q Λ, f a w =
          ∑ r₂ : Rest, ∑ b : Config d q Λ, f a (merge b r₂) := fun a => by
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]; rfl
      simp_rw [h1]; exact Finset.sum_comm
    rw [hinner, hinner, Finset.mul_sum]
    apply Finset.sum_le_sum; intro r₂ _
    let Mr : Op d q Λ := Matrix.of fun a b => M (merge a r₁) (merge b r₂)
    have hslice : ∑ a : Config d q Λ, ∑ b : Config d q Λ,
        ‖embedCopySuperOp c Φ M (e (a, r₁)) (merge b r₂)‖ ^ 2 = (hsNorm (Φ Mr)) ^ 2 := by
      rw [hsNorm_sq_eq_sum_mat]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      have hMeq : (Matrix.of fun u v => M (Function.update (merge a r₁) c u) (Function.update (merge b r₂) c v)) = Mr := by
        ext u v; simp [Mr, hupd]
      dsimp only [e, Equiv.coe_fn_mk, embedCopySuperOp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
      rw [hMeq]; simp [merge]
    have hMsq : ∑ a : Config d q Λ, ∑ b : Config d q Λ, ‖M (e (a, r₁)) (merge b r₂)‖ ^ 2 = (hsNorm Mr) ^ 2 := by
      rw [hsNorm_sq_eq_sum_mat]; rfl
    rw [hslice, hMsq, ← mul_pow]
    exact pow_le_pow_left₀ (hsNorm_nonneg_mat _) (hsNorm_apply_le Φ Mr) 2
  nlinarith [hsNorm_nonneg_mat (embedCopySuperOp c Φ M),
    mul_nonneg (superOpHSNorm_nonneg Φ) (hsNorm_nonneg_mat M)]

/-- Tensor-copy version of `hsNorm_supportedIn_twirl_fixed`:
if `Φ` is supported in `B ⊆ Λ` and `embedCopySuperOp c (twirlOpLin B) W = W`, then
`hsNorm (embedCopySuperOp c Φ W) = hsNorm (Φ (bellState Λ)) * hsNorm W`. -/
lemma hsNorm_embedCopySuperOp_supportedIn_twirl_fixed {m d q : ℕ} {B Λ : Finset (Site d)}
    (hB : B ⊆ Λ) (c : Fin m) {Φ : SuperOp d q Λ} (hΦ : SuperOpSupportedIn B hB Φ)
    {W : TensorOp m d q Λ} (hW : embedCopySuperOp c (twirlOpLin B) W = W) :
    hsNorm (embedCopySuperOp c Φ W) = hsNorm (Φ (bellState Λ)) * hsNorm W := by
  let Rest := { c' : Fin m // c' ≠ c } → Config d q Λ
  let merge (a : Config d q Λ) (r : Rest) : TensorConfig m d q Λ :=
    fun c' => if h : c' = c then a else r ⟨c', h⟩
  let e : Config d q Λ × Rest ≃ TensorConfig m d q Λ :=
    { toFun := fun p => merge p.1 p.2
      invFun := fun f => (f c, fun c' => f c'.1)
      left_inv := fun ⟨a, r⟩ => by apply Prod.ext <;> [simp [merge]; (funext c' x; simp [merge, c'.2])]
      right_inv := fun f => by funext c'; dsimp only [merge]; split_ifs with h <;> [subst h; skip] <;> rfl }
  have hupd : ∀ (a a' : Config d q Λ) (r : Rest), Function.update (merge a r) c a' = merge a' r :=
    fun a a' r => by
      funext c'; dsimp only [merge]; by_cases h : c' = c
      · subst h; simp
      · simp [h]
  have hsq : (hsNorm (embedCopySuperOp c Φ W)) ^ 2 = (hsNorm (Φ (bellState Λ)) * hsNorm W) ^ 2 := by
    rw [mul_pow, hsNorm_sq_eq_sum_mat]
    conv_rhs => arg 2; rw [hsNorm_sq_eq_sum_mat]
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
    conv_rhs => rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r₁ _
    have hinner : ∀ (f : Config d q Λ → TensorConfig m d q Λ → ℝ),
        ∑ a : Config d q Λ, ∑ w : TensorConfig m d q Λ, f a w =
        ∑ r₂ : Rest, ∑ a : Config d q Λ, ∑ b : Config d q Λ, f a (merge b r₂) := fun f => by
      have h1 : ∀ a : Config d q Λ, ∑ w : TensorConfig m d q Λ, f a w =
          ∑ r₂ : Rest, ∑ b : Config d q Λ, f a (merge b r₂) := fun a => by
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]; rfl
      simp_rw [h1]; exact Finset.sum_comm
    rw [hinner, hinner, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r₂ _
    let Wr : Op d q Λ := Matrix.of fun a b => W (merge a r₁) (merge b r₂)
    have hWr_fix : twirlOp B Wr = Wr := by
      ext a b
      have h1 := congrFun (congrFun hW (merge a r₁)) (merge b r₂)
      dsimp only [embedCopySuperOp, twirlOpLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply] at h1
      have hWeq : (Matrix.of fun u v => W (Function.update (merge a r₁) c u) (Function.update (merge b r₂) c v)) = Wr := by
        ext u v; simp [Wr, hupd]
      rw [hWeq] at h1; simpa [Wr, merge] using h1
    have hslice : ∑ a : Config d q Λ, ∑ b : Config d q Λ,
        ‖embedCopySuperOp c Φ W (e (a, r₁)) (merge b r₂)‖ ^ 2 = (hsNorm (Φ Wr)) ^ 2 := by
      rw [hsNorm_sq_eq_sum_mat]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      have hWeq : (Matrix.of fun u v => W (Function.update (merge a r₁) c u) (Function.update (merge b r₂) c v)) = Wr := by
        ext u v; simp [Wr, hupd]
      dsimp only [e, Equiv.coe_fn_mk, embedCopySuperOp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
      rw [hWeq]; simp [merge]
    have hWsq : ∑ a : Config d q Λ, ∑ b : Config d q Λ, ‖W (e (a, r₁)) (merge b r₂)‖ ^ 2 = (hsNorm Wr) ^ 2 := by
      rw [hsNorm_sq_eq_sum_mat]; rfl
    rw [hslice, hWsq, ← mul_pow, hsNorm_supportedIn_twirl_fixed hB hΦ hWr_fix]
  nlinarith [hsNorm_nonneg_mat (embedCopySuperOp c Φ W),
    mul_nonneg (hsNorm_nonneg_mat (Φ (bellState Λ))) (hsNorm_nonneg_mat W)]

/-- Twirl factorization: `twirlOp (insert x B) M = bellProj x (twirlOp B M)` for `B ⊆ Λ`, `x ∈ Λ`. -/
lemma twirlOp_insert_eq_bellProj_comp {d q : ℕ} {Λ : Finset (Site d)} {x : Site d} (hx : x ∈ Λ)
    {B : Finset (Site d)} (hB : B ⊆ Λ) (M : Op d q Λ) :
    twirlOp (insert x B) M = bellProj x (twirlOp B M) := by
  by_cases hxB : x ∈ B
  · rw [Finset.insert_eq_of_mem hxB]
    -- `twirlOp B M` is already fixed by `bellProj x` since `x ∈ B`!
    change twirlOp B M = twirlOp {x} (twirlOp B M)
    rw [twirlOp_singleton_eq_pauli_avg hx]
    have hcomm : ∀ u : Fin (4 ^ q), onSitePauli hx u * twirlOp B M * onSitePauli hx u = twirlOp B M := fun u => by
      have hc : onSitePauli hx u * twirlOp B M = twirlOp B M * onSitePauli hx u := by
        unfold twirlOp; rw [Matrix.mul_smul, Matrix.smul_mul, onSitePauli_eq_embedOp hx u]; congr 1
        exact embedOp_comm_of_disjoint (Finset.singleton_subset_iff.mpr hx) Finset.sdiff_subset
          (Finset.disjoint_singleton_left.mpr (by simp [hxB])) _ _
      rw [hc, Matrix.mul_assoc, onSitePauli_mul_self hx u, Matrix.mul_one]
    simp_rw [hcomm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have h4 : ((4 : ℂ) ^ q) ≠ 0 := by positivity
    have h1 : ((4 : ℂ) ^ q)⁻¹ * ((4 ^ q : ℕ) : ℂ) = 1 := by push_cast; field_simp [h4]
    rw [h1, one_smul]
  · -- When `x ∉ B`, compute directly!
    change twirlOp (insert x B) M = twirlOp {x} (twirlOp B M)
    unfold twirlOp
    have h1 : Λ ∩ insert x B = insert x B := Finset.inter_eq_right.mpr (Finset.insert_subset hx hB)
    have h2 : Λ ∩ B = B := Finset.inter_eq_right.mpr hB
    have h3 : Λ ∩ {x} = {x} := Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hx)
    rw [h1, h2, h3, Finset.card_insert_of_notMem hxB, Finset.card_singleton, mul_one, mul_add, mul_one,
      pow_add, mul_inv, mul_comm ((2 : ℂ) ^ (q * B.card))⁻¹]
    rw [show partialTrace (X := Λ \ {x}) (((2 : ℂ) ^ (q * B.card))⁻¹ •
        embedOp (Finset.sdiff_subset (s := Λ) (t := B)) (partialTrace (X := Λ \ B) M)) =
        ((2 : ℂ) ^ (q * B.card))⁻¹ •
          partialTrace (X := Λ \ {x}) (embedOp (Finset.sdiff_subset (s := Λ) (t := B)) (partialTrace (X := Λ \ B) M))
      from by ext a b; simp [partialTrace, Finset.mul_sum],
      embedOp_smul, smul_smul]
    congr 1
    -- Compare `embedOp (Λ \ insert x B) (partialTrace (Λ \ insert x B) M)` with
    -- `embedOp (Λ \ {x}) (partialTrace (Λ \ {x}) (embedOp (Λ \ B) (partialTrace (Λ \ B) M)))`!
    ext a b
    simp only [embedOp, partialTrace, Matrix.of_apply]
    by_cases hout : ∀ i : Λ, i.1 ∉ Λ \ insert x B → a i = b i
    · rw [ite_eq_left_iff.mpr fun h => absurd hout h]
      have houtx' : ∀ i : Λ, i.1 ∉ Λ \ {x} → a i = b i := fun i hi => by
        have hix : i.1 = x := by by_contra hne; exact hi (Finset.mem_sdiff.mpr ⟨i.2, by simpa using hne⟩)
        exact hout i fun hm => (Finset.mem_sdiff.mp hm).2 (by rw [hix]; exact Finset.mem_insert_self x B)
      rw [ite_eq_left_iff.mpr fun h => absurd houtx' h]
      -- Both sums sum over spin assignments on `insert x B = {x} ∪ B`!
      have hcond_B : ∀ c : Config d q (Λ \ (Λ \ {x})),
          ∀ i : Λ, i.1 ∉ Λ \ B →
            mergeConfig (fun y : ↥(Λ \ {x}) => a ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) c i =
            mergeConfig (fun y : ↥(Λ \ {x}) => b ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) c i := fun c i hi => by
        have hiB : i.1 ∈ B := by by_contra hnot; exact hi (Finset.mem_sdiff.mpr ⟨i.2, hnot⟩)
        have hix : i.1 ≠ x := fun heq => hxB (heq ▸ hiB)
        have him : i.1 ∈ Λ \ {x} := Finset.mem_sdiff.mpr ⟨i.2, by simpa using hix⟩
        simp only [mergeConfig, him, ↓reduceDIte]
        exact hout i fun hm => (Finset.mem_sdiff.mp hm).2 (Finset.mem_insert_of_mem hiB)
      have hite_simp :
          (∑ c : Config d q (Λ \ (Λ \ {x})),
            if ∀ i : Λ, i.1 ∉ Λ \ B →
                mergeConfig (fun y : ↥(Λ \ {x}) => a ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) c i =
                mergeConfig (fun y : ↥(Λ \ {x}) => b ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) c i
            then ∑ c₁ : Config d q (Λ \ (Λ \ B)),
              M (mergeConfig (fun x₁ : ↥(Λ \ B) =>
                  mergeConfig (fun x₂ : ↥(Λ \ {x}) => a ⟨x₂.1, (Finset.mem_sdiff.mp x₂.2).1⟩) c ⟨x₁.1, (Finset.mem_sdiff.mp x₁.2).1⟩) c₁)
                (mergeConfig (fun x₁ : ↥(Λ \ B) =>
                  mergeConfig (fun x₂ : ↥(Λ \ {x}) => b ⟨x₂.1, (Finset.mem_sdiff.mp x₂.2).1⟩) c ⟨x₁.1, (Finset.mem_sdiff.mp x₁.2).1⟩) c₁)
            else 0) =
          ∑ c : Config d q (Λ \ (Λ \ {x})), ∑ c₁ : Config d q (Λ \ (Λ \ B)),
            M (mergeConfig (fun x₁ : ↥(Λ \ B) =>
                mergeConfig (fun x₂ : ↥(Λ \ {x}) => a ⟨x₂.1, (Finset.mem_sdiff.mp x₂.2).1⟩) c ⟨x₁.1, (Finset.mem_sdiff.mp x₁.2).1⟩) c₁)
              (mergeConfig (fun x₁ : ↥(Λ \ B) =>
                mergeConfig (fun x₂ : ↥(Λ \ {x}) => b ⟨x₂.1, (Finset.mem_sdiff.mp x₂.2).1⟩) c ⟨x₁.1, (Finset.mem_sdiff.mp x₁.2).1⟩) c₁) :=
        Finset.sum_congr rfl fun c _ => ite_eq_left_iff.mpr fun h => absurd (hcond_B c) h
      rw [hite_simp]
      -- Bijection `Config d q (Λ \ (Λ \ insert x B)) ≃ Config d q (Λ \ (Λ \ {x})) × Config d q (Λ \ (Λ \ B))`!
      let eIns : Config d q (Λ \ (Λ \ insert x B)) ≃
          Config d q (Λ \ (Λ \ {x})) × Config d q (Λ \ (Λ \ B)) :=
        { toFun := fun f =>
            (fun z => f ⟨z.1, by
                have hz := Finset.mem_sdiff.mp z.2
                have hzx : z.1 = x := by by_contra hne; exact hz.2 (Finset.mem_sdiff.mpr ⟨hz.1, by simpa using hne⟩)
                exact Finset.mem_sdiff.mpr ⟨hz.1, fun hm => (Finset.mem_sdiff.mp hm).2 (by rw [hzx]; exact Finset.mem_insert_self x B)⟩⟩,
             fun z => f ⟨z.1, by
                have hz := Finset.mem_sdiff.mp z.2
                have hzB : z.1 ∈ B := by by_contra hnot; exact hz.2 (Finset.mem_sdiff.mpr ⟨hz.1, hnot⟩)
                exact Finset.mem_sdiff.mpr ⟨hz.1, fun hm => (Finset.mem_sdiff.mp hm).2 (Finset.mem_insert_of_mem hzB)⟩⟩)
          invFun := fun p z =>
            if hzx : z.1 = x then
              p.1 ⟨z.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp z.2).1, fun hm => (Finset.mem_sdiff.mp hm).2 (by simp [hzx])⟩⟩
            else
              p.2 ⟨z.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp z.2).1, fun hm => by
                have hzins : z.1 ∈ insert x B := by
                  by_contra hnot; exact (Finset.mem_sdiff.mp z.2).2 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp z.2).1, hnot⟩)
                exact (Finset.mem_sdiff.mp hm).2 (Or.resolve_left (Finset.mem_insert.mp hzins) hzx)⟩⟩
          left_inv := fun f => by funext z; dsimp only; split_ifs <;> rfl
          right_inv := fun ⟨p₁, p₂⟩ => by
            apply Prod.ext
            · funext z
              have hzx : z.1 = x := by
                have hz := Finset.mem_sdiff.mp z.2
                by_contra hne; exact hz.2 (Finset.mem_sdiff.mpr ⟨hz.1, by simpa using hne⟩)
              simp only [hzx, ↓reduceDIte]
              congr 1; exact Subtype.ext hzx.symm
            · funext z
              have hzB : z.1 ∈ B := by
                have hz := Finset.mem_sdiff.mp z.2
                by_contra hnot; exact hz.2 (Finset.mem_sdiff.mpr ⟨hz.1, hnot⟩)
              have hzx : z.1 ≠ x := fun heq => hxB (heq ▸ hzB)
              simp [hzx] }
      rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eIns]
      apply Finset.sum_congr rfl; intro f _
      congr 1 <;> funext i <;>
        (dsimp only [mergeConfig, eIns, Equiv.coe_fn_mk]
         by_cases hi1 : i.1 ∈ Λ \ insert x B
         · have hnotB : i.1 ∉ B := fun h => (Finset.mem_sdiff.mp hi1).2 (Finset.mem_insert_of_mem h)
           have hnotx : i.1 ≠ x := fun h => (Finset.mem_sdiff.mp hi1).2 (by rw [h]; exact Finset.mem_insert_self x B)
           have hiB : i.1 ∈ Λ \ B := Finset.mem_sdiff.mpr ⟨i.2, hnotB⟩
           have hix : i.1 ∈ Λ \ {x} := Finset.mem_sdiff.mpr ⟨i.2, by simpa using hnotx⟩
           simp [hi1, hiB, hix]
         · by_cases hiB : i.1 ∈ Λ \ B
           · have hix : i.1 = x := by
               have hins : i.1 ∈ insert x B := by by_contra hn; exact hi1 (Finset.mem_sdiff.mpr ⟨i.2, hn⟩)
               exact Or.resolve_right (Finset.mem_insert.mp hins) (Finset.mem_sdiff.mp hiB).2
             have hnotx : i.1 ∉ Λ \ {x} := fun hm => (Finset.mem_sdiff.mp hm).2 (by simp [hix])
             simp [hi1, hiB, hnotx]
           · simp [hi1, hiB])
    · rw [ite_eq_right_iff.mpr fun h => absurd h hout]
      by_cases houtx : ∀ i : Λ, i.1 ∉ Λ \ {x} → a i = b i
      · rw [ite_eq_left_iff.mpr fun h => absurd houtx h]
        symm
        apply Finset.sum_eq_zero; intro c _
        have hnotB : ¬ ∀ i : Λ, i.1 ∉ Λ \ B →
            mergeConfig (fun y : ↥(Λ \ {x}) => a ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) c i =
            mergeConfig (fun y : ↥(Λ \ {x}) => b ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) c i := by
          intro hall; apply hout; intro i hi
          by_cases hix : i.1 = x
          · exact houtx i fun hm => (Finset.mem_sdiff.mp hm).2 (by simp [hix])
          · have hins : i.1 ∈ insert x B := by by_contra hn; exact hi (Finset.mem_sdiff.mpr ⟨i.2, hn⟩)
            have hiB : i.1 ∈ B := Or.resolve_left (Finset.mem_insert.mp hins) hix
            have hnotB : i.1 ∉ Λ \ B := fun hm => (Finset.mem_sdiff.mp hm).2 hiB
            have h1 := hall i hnotB
            have him : i.1 ∈ Λ \ {x} := Finset.mem_sdiff.mpr ⟨i.2, by simpa using hix⟩
            simpa [mergeConfig, him] using h1
        exact ite_eq_right_iff.mpr fun h => absurd h hnotB
      · exact (ite_eq_right_iff.mpr fun h => absurd h houtx).symm

lemma twirlOp_empty {d q : ℕ} {Λ : Finset (Site d)} (M : Op d q Λ) :
    twirlOp (∅ : Finset (Site d)) M = M := by
  unfold twirlOp
  simp only [Finset.inter_empty, Finset.card_empty, mul_zero, pow_zero, inv_one, one_smul]
  ext a b; simp only [embedOp, partialTrace, Matrix.of_apply]
  have hall : ∀ i : Λ, i.1 ∉ Λ \ ∅ → a i = b i := fun i hi => absurd (by simp) hi
  rw [ite_eq_left_iff.mpr fun h => absurd hall h]
  have hem : Λ \ (Λ \ ∅) = ∅ := by simp
  let c0 : Config d q (Λ \ (Λ \ ∅)) := fun z => False.elim (Finset.notMem_empty z.1 (by simpa [hem] using z.2))
  rw [Finset.sum_eq_single c0]
  · have ha : mergeConfig (fun x : ↥(Λ \ ∅) => a ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩) c0 = a := by
      funext i; simp [mergeConfig, i.2]
    have hb : mergeConfig (fun x : ↥(Λ \ ∅) => b ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩) c0 = b := by
      funext i; simp [mergeConfig, i.2]
    rw [ha, hb]
  · intro c _ hc; exfalso; apply hc; funext z
    exact False.elim (Finset.notMem_empty z.1 (by simpa [hem] using z.2))
  · intro hm; exact absurd (Finset.mem_univ c0) hm

lemma twirlOpLin_comp_of_subset {d q : ℕ} {B₁ B₂ Λ : Finset (Site d)}
    (h12 : B₁ ⊆ B₂) (h2 : B₂ ⊆ Λ) (M : Op d q Λ) :
    twirlOpLin B₁ (twirlOpLin B₂ M) = twirlOpLin B₂ M := by
  induction B₁ using Finset.cons_induction with
  | empty => exact twirlOp_empty _
  | cons x B₁ hx ih =>
    have hxB₂ : x ∈ B₂ := h12 (Finset.mem_cons_self x B₁)
    have hB₁_sub : B₁ ⊆ B₂ := fun z hz => h12 (Finset.mem_cons_of_mem hz)
    rw [Finset.cons_eq_insert]
    change twirlOp (insert x B₁) (twirlOp B₂ M) = twirlOp B₂ M
    rw [twirlOp_insert_eq_bellProj_comp (h2 hxB₂) (hB₁_sub.trans h2)]
    change bellProj x (twirlOpLin B₁ (twirlOpLin B₂ M)) = twirlOp B₂ M
    rw [ih hB₁_sub]
    have hfix := twirlOp_insert_eq_bellProj_comp (h2 hxB₂) h2 M
    rw [Finset.insert_eq_of_mem hxB₂] at hfix
    exact hfix.symm

lemma twirlOpLin_hsNorm_le {d q : ℕ} {Λ : Finset (Site d)} {B : Finset (Site d)} (hB : B ⊆ Λ)
    (M : Op d q Λ) : hsNorm (twirlOpLin B M) ≤ hsNorm M := by
  induction B using Finset.cons_induction with
  | empty => change hsNorm (twirlOp ∅ M) ≤ hsNorm M; rw [twirlOp_empty]
  | cons x B hx ih =>
    have hxΛ : x ∈ Λ := hB (Finset.mem_cons_self x B)
    have hBsub : B ⊆ Λ := fun z hz => hB (Finset.mem_cons_of_mem hz)
    rw [Finset.cons_eq_insert]
    change hsNorm (twirlOp (insert x B) M) ≤ hsNorm M
    rw [twirlOp_insert_eq_bellProj_comp hxΛ hBsub]
    have hP_contr : ∀ X : Op d q Λ, hsNorm (bellProj x X) ≤ hsNorm X := fun X => by
      have hpyth : (hsNorm X) ^ 2 = (hsNorm (bellProj x X)) ^ 2 + (hsNorm (X - bellProj x X)) ^ 2 := by
        rw [hsNorm_sq, hsNorm_sq, hsNorm_sq]
        have h1 : (Xᴴ * X).trace = ((bellProj x X + (X - bellProj x X))ᴴ * (bellProj x X + (X - bellProj x X))).trace := by
          congr 1; abel
        rw [h1, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
          Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
        have horth1 : ((bellProj x X)ᴴ * (X - bellProj x X)).trace = 0 := by
          change hsInner (bellProj x X) (X - bellProj x X) = 0
          rw [bellProj_symm, map_sub, bellProj_idem, sub_self]; simp [hsInner]
        have horth2 : ((X - bellProj x X)ᴴ * bellProj x X).trace = 0 := by
          change hsInner (X - bellProj x X) (bellProj x X) = 0
          rw [← bellProj_symm, map_sub, bellProj_idem, sub_self]; simp [hsInner]
        rw [horth1, horth2, add_zero, zero_add, Complex.add_re]
      nlinarith [hsNorm_nonneg_mat (bellProj x X), hsNorm_nonneg_mat X, sq_nonneg (hsNorm (X - bellProj x X))]
    exact le_trans (hP_contr _) (ih hBsub)

/-- Ball excitation energy bound: `‖(I - embedCopySuperOp c (twirlOpLin B)) Y‖₂² ≤ ∑_{x ∈ B} ‖(I - P_{c,x}) Y‖₂²`. -/
lemma hsNorm_sq_sub_twirlOpLin_le {m d q : ℕ} {Λ : Finset (Site d)} {B : Finset (Site d)}
    (hB : B ⊆ Λ) (c : Fin m) (Y : TensorOp m d q Λ) :
    (hsNorm (Y - embedCopySuperOp c (twirlOpLin B) Y)) ^ 2 ≤
      ∑ x ∈ B, (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj x) Y)) ^ 2 := by
  induction B using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    have hid : twirlOpLin (d := d) (q := q) (Λ := Λ) (∅ : Finset (Site d)) = LinearMap.id := by
      ext M a b; exact congrFun (congrFun (twirlOp_empty M) a) b
    rw [hid, embedCopySuperOp_id, LinearMap.id_apply, sub_self, hsNorm_zero, zero_pow (by norm_num)]
  | cons x B hx ih =>
    have hxΛ : x ∈ Λ := hB (Finset.mem_cons_self x B)
    have hBsub : B ⊆ Λ := fun z hz => hB (Finset.mem_cons_of_mem hz)
    rw [Finset.sum_cons]
    have hfac : twirlOpLin (d := d) (q := q) (Λ := Λ) (Finset.cons x B hx) = (bellProj x).comp (twirlOpLin B) := by
      ext M a b
      rw [Finset.cons_eq_insert]
      change twirlOp (insert x B) M a b = bellProj x (twirlOp B M) a b
      rw [twirlOp_insert_eq_bellProj_comp hxΛ hBsub]
    rw [hfac, embedCopySuperOp_comp, LinearMap.comp_apply]
    set Px := embedCopySuperOp c (bellProj x)
    set Qx := embedCopySuperOp c (LinearMap.id - bellProj x)
    set PB := embedCopySuperOp c (twirlOpLin B)
    have hsplit : Y - Px (PB Y) = Qx Y + Px (Y - PB Y) := by
      have hQx : Qx Y = Y - Px Y := by
        dsimp only [Qx, Px]; rw [embedCopySuperOp_sub, embedCopySuperOp_id]; rfl
      rw [hQx, map_sub]; abel
    have horth : hsInner (Qx Y) (Px (Y - PB Y)) = 0 := by
      have hQx : Qx Y = Y - Px Y := by
        dsimp only [Qx, Px]; rw [embedCopySuperOp_sub, embedCopySuperOp_id]; rfl
      rw [hQx, ← embedCopySuperOp_bellProj_symm c x]
      have h0 : Px (Y - Px Y) = 0 := by
        dsimp only [Px]; rw [map_sub, ← LinearMap.comp_apply, ← embedCopySuperOp_comp]
        have hidem : (bellProj (d := d) (q := q) (Λ := Λ) x).comp (bellProj x) = bellProj x := by
          ext A a b; exact congrFun (congrFun (bellProj_idem x A) a) b
        rw [hidem, sub_self]
      rw [h0]; simp [hsInner]
    have hpyth : (hsNorm (Y - Px (PB Y))) ^ 2 = (hsNorm (Qx Y)) ^ 2 + (hsNorm (Px (Y - PB Y))) ^ 2 := by
      rw [hsplit, hsNorm_sq, hsNorm_sq, hsNorm_sq]
      change Complex.re (hsInner (Qx Y + Px (Y - PB Y)) (Qx Y + Px (Y - PB Y))) = _
      unfold hsInner at horth ⊢
      rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, horth, add_zero]
      have horth' : ((Px (Y - PB Y))ᴴ * Qx Y).trace = 0 := by
        have h1 : (((Qx Y)ᴴ * Px (Y - PB Y))ᴴ).trace = star ((Qx Y)ᴴ * Px (Y - PB Y)).trace := by
          simp [Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, horth, star_zero] at h1
        exact h1
      rw [horth', zero_add, Complex.add_re]
    have hPx_contr : (hsNorm (Px (Y - PB Y))) ^ 2 ≤ (hsNorm (Y - PB Y)) ^ 2 := by
      have h1 := hsNorm_embedCopySuperOp_le c (bellProj x) (Y - PB Y)
      have hP1 : superOpHSNorm (bellProj (d := d) (q := q) (Λ := Λ) x) ≤ 1 := by
        refine superOpHSNorm_le_of_bound _ zero_le_one fun X => ?_
        have h := twirlOpLin_hsNorm_le (Finset.singleton_subset_iff.mpr hxΛ) X
        simpa [bellProj] using h
      have h2 : hsNorm (Px (Y - PB Y)) ≤ hsNorm (Y - PB Y) :=
        le_trans h1 (by nlinarith [hsNorm_nonneg_mat (Y - PB Y)])
      exact pow_le_pow_left₀ (hsNorm_nonneg_mat _) h2 2
    linarith [hpyth, hPx_contr, ih hBsub]

private lemma hsNorm_sum_le_t72 {n : Type*} [Fintype n] [DecidableEq n] {ι : Type*}
    (s : Finset ι) (f : ι → Matrix n n ℂ) :
    hsNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, hsNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hsNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (hsNorm_add_le _ _) (add_le_add le_rfl ih)

private lemma hsNorm_embedCopySuperOp_decomp_bound {d q m : ℕ} (Λ : Finset (Site d))
    (c : Fin m) {y : Site d} (hy : y ∈ Λ) (T0 : SuperOp d q Λ) (hT0 : T0 (bellState Λ) = 0)
    (Y₀ : TensorOp m d q Λ) (S₂ : ℝ) (hS₂ : ∀ k : ℕ, ∑ s ∈ Finset.range k, (((s + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ ≤ S₂)
    (hS₂_nn : 0 ≤ S₂) (R : ℕ) (Tr : ℕ → SuperOp d q Λ)
    (hTr_supp : ∀ r ≤ R, SuperOpSupportedIn (ball Λ y r) (Finset.filter_subset _ _) (Tr r))
    (hTr_sum : T0 = ∑ r ∈ Finset.range (R + 1), Tr r) :
    let E_ball : ℝ := ∑ s ∈ Finset.range (diam Λ + 2),
      (1 + (s : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) *
        ∑ x ∈ ball Λ y s, (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj x) Y₀)) ^ 2
    hsNorm (embedCopySuperOp c T0 Y₀) ≤
      Real.sqrt (4 * S₂ * E_ball) *
        ∑ r ∈ Finset.range (R + 1), (1 + (r : ℝ)) ^ ((d + 3 : ℕ) : ℝ) * superOpHSNorm (Tr r) := by
  intro E_ball
  let L : ℕ := diam Λ + 1
  have hE_nn : 0 ≤ E_ball := Finset.sum_nonneg fun s _ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => sq_nonneg _)
  let S : ℕ → SuperOp d q Λ := fun r =>
    if r < L then (if r ≤ R then Tr r else 0)
    else ∑ j ∈ (Finset.range (R + 1)).filter (fun j => L ≤ j), Tr j
  have hS_supp : ∀ r ≤ L, SuperOpSupportedIn (ball Λ y r) (Finset.filter_subset _ _) (S r) := by
    intro r hr
    dsimp only [S]; split_ifs with hlt hle
    · exact hTr_supp r hle
    · exact superOpSupportedIn_zero_t72 _
    · have hrL : r = L := by omega
      subst hrL
      exact superOpSupportedIn_mono (Finset.Subset.refl Λ) (Finset.filter_subset _ _)
        (by change Λ ⊆ ball Λ y L; rw [ball_eq_univ_of_diam_le hy (Nat.le_succ (diam Λ))]) (superOpSupportedIn_univ Λ _)
  have hS_sum : T0 = ∑ r ∈ Finset.range (L + 1), S r := by
    rw [hTr_sum]
    conv_rhs => rw [Finset.sum_range_succ]
    have h1 : ∑ r ∈ Finset.range L, S r = ∑ j ∈ (Finset.range (R + 1)).filter (fun j => j < L), Tr j := by
      have hlt_eq : ∀ r ∈ Finset.range L, S r = if r ≤ R then Tr r else 0 := fun r hr => by
        dsimp only [S]; rw [ite_eq_left_iff.mpr fun h => absurd (Finset.mem_range.mp hr) h]
      rw [Finset.sum_congr rfl hlt_eq, ← Finset.sum_filter]
      congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have h2 : S L = ∑ j ∈ (Finset.range (R + 1)).filter (fun j => L ≤ j), Tr j := by
      dsimp only [S]; simp
    rw [h1, h2]
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.range (R + 1)) (fun j => j < L) Tr).symm
    convert hpart using 2
    ext j; simp only [not_lt]
  have hS_M : ∑ r ∈ Finset.range (L + 1), (1 + (r : ℝ)) ^ ((d + 3 : ℕ) : ℝ) * superOpHSNorm (S r) ≤
      ∑ r ∈ Finset.range (R + 1), (1 + (r : ℝ)) ^ ((d + 3 : ℕ) : ℝ) * superOpHSNorm (Tr r) := by
    conv_lhs => rw [Finset.sum_range_succ]
    have h1 : ∑ r ∈ Finset.range L, (1 + (r : ℝ)) ^ ((d + 3 : ℕ) : ℝ) * superOpHSNorm (S r) =
        ∑ j ∈ (Finset.range (R + 1)).filter (fun j => j < L),
          (1 + (j : ℝ)) ^ ((d + 3 : ℕ) : ℝ) * superOpHSNorm (Tr j) := by
      have hlt_eq : ∀ r ∈ Finset.range L,
          (1 + (r : ℝ)) ^ ((d + 3 : ℕ) : ℝ) * superOpHSNorm (S r) =
            if r ≤ R then (1 + (r : ℝ)) ^ ((d + 3 : ℕ) : ℝ) * superOpHSNorm (Tr r) else 0 := fun r hr => by
        dsimp only [S]; rw [ite_eq_left_iff.mpr fun h => absurd (Finset.mem_range.mp hr) h]; split_ifs
        · rfl
        · have h0 : superOpHSNorm (0 : SuperOp d q Λ) = 0 :=
            le_antisymm (superOpHSNorm_le_of_bound 0 le_rfl (fun _ => by simp [hsNorm_zero])) (superOpHSNorm_nonneg 0)
          rw [h0, mul_zero]
      rw [Finset.sum_congr rfl hlt_eq, ← Finset.sum_filter]
      congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have h2 : (1 + (L : ℝ)) ^ ((d + 3 : ℕ) : ℝ) * superOpHSNorm (S L) ≤
        ∑ j ∈ (Finset.range (R + 1)).filter (fun j => L ≤ j),
          (1 + (j : ℝ)) ^ ((d + 3 : ℕ) : ℝ) * superOpHSNorm (Tr j) := by
      have hSL : S L = ∑ j ∈ (Finset.range (R + 1)).filter (fun j => L ≤ j), Tr j := by dsimp only [S]; simp
      rw [hSL]
      calc (1 + (L : ℝ)) ^ ((d + 3 : ℕ) : ℝ) * superOpHSNorm (∑ j ∈ (Finset.range (R + 1)).filter (fun j => L ≤ j), Tr j)
          ≤ (1 + (L : ℝ)) ^ ((d + 3 : ℕ) : ℝ) * ∑ j ∈ (Finset.range (R + 1)).filter (fun j => L ≤ j), superOpHSNorm (Tr j) :=
            mul_le_mul_of_nonneg_left (superOpHSNorm_sum_le _ _) (by positivity)
        _ = ∑ j ∈ (Finset.range (R + 1)).filter (fun j => L ≤ j),
              (1 + (L : ℝ)) ^ ((d + 3 : ℕ) : ℝ) * superOpHSNorm (Tr j) := Finset.mul_sum ..
        _ ≤ ∑ j ∈ (Finset.range (R + 1)).filter (fun j => L ≤ j),
              (1 + (j : ℝ)) ^ ((d + 3 : ℕ) : ℝ) * superOpHSNorm (Tr j) := by
            apply Finset.sum_le_sum; intro j hj
            have hLj : (L : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hj).2
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
              (superOpHSNorm_nonneg _)
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.range (R + 1)) (fun j => j < L)
      (fun j => (1 + (j : ℝ)) ^ ((d + 3 : ℕ) : ℝ) * superOpHSNorm (Tr j))).symm
    have hge_eq : (Finset.range (R + 1)).filter (fun j => ¬ j < L) =
        (Finset.range (R + 1)).filter (fun j => L ≤ j) := by ext j; simp
    rw [hge_eq] at hpart
    linarith
  set M := ∑ r ∈ Finset.range (L + 1), (1 + (r : ℝ)) ^ ((d + 3 : ℕ) : ℝ) * superOpHSNorm (S r)
  let twP : ℕ → TensorSuperOp m d q Λ := fun r => embedCopySuperOp c (twirlOpLin (ball Λ y r))
  have hTtwL : embedCopySuperOp c T0 (twP L Y₀) = 0 := by
    have h1 := hsNorm_embedCopySuperOp_supportedIn_twirl_fixed (Finset.Subset.refl Λ) c
      (superOpSupportedIn_univ Λ T0) (W := twP L Y₀) (by
        dsimp only [twP]
        rw [ball_eq_univ_of_diam_le hy (Nat.le_succ (diam Λ)), ← LinearMap.comp_apply,
          ← embedCopySuperOp_comp]
        congr 2; ext A a b; exact congrFun (congrFun (twirlOpLin_comp_of_subset (Finset.Subset.refl Λ) (Finset.Subset.refl Λ) A) a) b)
    rw [hT0, hsNorm_zero, zero_mul] at h1
    exact hsNorm_eq_zero_iff_mat.mp h1
  have htele_vec : embedCopySuperOp c T0 Y₀ =
      (∑ r ∈ Finset.range (L + 1), embedCopySuperOp c (S r) (Y₀ - twP r Y₀)) +
      (∑ s ∈ Finset.range L, embedCopySuperOp c (∑ r ∈ Finset.range (s + 1), S r) (twP s Y₀ - twP (s + 1) Y₀)) := by
    have h2 : ∑ s ∈ Finset.range L, embedCopySuperOp c (∑ r ∈ Finset.range (s + 1), S r) (twP s Y₀ - twP (s + 1) Y₀) =
        ∑ r ∈ Finset.range (L + 1), embedCopySuperOp c (S r) (twP r Y₀ - twP L Y₀) := by
      have hswap :
          ∑ s ∈ Finset.range L, ∑ r ∈ Finset.range (s + 1), embedCopySuperOp c (S r) (twP s Y₀ - twP (s + 1) Y₀) =
          ∑ r ∈ Finset.range L, ∑ s ∈ (Finset.range L).filter (fun s => r ≤ s),
            embedCopySuperOp c (S r) (twP s Y₀ - twP (s + 1) Y₀) := by
        have h1 : ∀ s ∈ Finset.range L,
            ∑ r ∈ Finset.range (s + 1), embedCopySuperOp c (S r) (twP s Y₀ - twP (s + 1) Y₀) =
            ∑ r ∈ Finset.range L, if r ≤ s then embedCopySuperOp c (S r) (twP s Y₀ - twP (s + 1) Y₀) else 0 := fun s hs => by
          rw [← Finset.sum_filter]; congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_range]
          have := Finset.mem_range.mp hs; omega
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro r _; rw [Finset.sum_filter]
      have hlin : ∀ s ∈ Finset.range L,
          embedCopySuperOp c (∑ r ∈ Finset.range (s + 1), S r) (twP s Y₀ - twP (s + 1) Y₀) =
          ∑ r ∈ Finset.range (s + 1), embedCopySuperOp c (S r) (twP s Y₀ - twP (s + 1) Y₀) := fun s _ => by
        rw [embedCopySuperOp_sum, LinearMap.sum_apply]
      rw [Finset.sum_congr rfl hlin, hswap]
      conv_rhs => rw [Finset.sum_range_succ, sub_self, map_zero, add_zero]
      apply Finset.sum_congr rfl; intro r hr
      have hrL : r < L := Finset.mem_range.mp hr
      rw [← map_sum]
      congr 1
      have hIco : (Finset.range L).filter (fun s => r ≤ s) = Finset.Ico r L := by
        ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hIco]
      have htel : ∀ k : ℕ, r ≤ k → ∑ s ∈ Finset.Ico r k, (twP s Y₀ - twP (s + 1) Y₀) = twP r Y₀ - twP k Y₀ := by
        intro k; induction k with
        | zero =>
          intro hk
          have hr0 : r = 0 := by omega
          simp [hr0]
        | succ k ih =>
          intro hk
          by_cases hrk : r = k + 1
          · subst hrk; simp
          · rw [Finset.sum_Ico_succ_top (by omega), ih (by omega)]; abel
      exact htel L (Nat.le_of_lt hrL)
    rw [h2, ← Finset.sum_add_distrib]
    have hmerge : ∀ r ∈ Finset.range (L + 1),
        embedCopySuperOp c (S r) (Y₀ - twP r Y₀) + embedCopySuperOp c (S r) (twP r Y₀ - twP L Y₀) =
        embedCopySuperOp c (S r) (Y₀ - twP L Y₀) := fun r _ => by
      rw [← map_add]; congr 1; abel
    rw [Finset.sum_congr rfl hmerge, ← LinearMap.sum_apply, ← embedCopySuperOp_sum, ← hS_sum,
      map_sub, hTtwL, sub_zero]
  have hterm2_bd : ∀ s ∈ Finset.range L,
      hsNorm (embedCopySuperOp c (∑ r ∈ Finset.range (s + 1), S r) (twP s Y₀ - twP (s + 1) Y₀)) ≤
        (∑ r ∈ (Finset.range (L + 1)).filter (fun r => s + 1 ≤ r), superOpHSNorm (S r)) *
          hsNorm (Y₀ - twP (s + 1) Y₀) := by
    intro s hs
    have hsL : s < L := Finset.mem_range.mp hs
    have hsupp_s : SuperOpSupportedIn (ball Λ y s) (Finset.filter_subset _ _) (∑ r ∈ Finset.range (s + 1), S r) := by
      apply superOpSupportedIn_sum _ _ _
      intro r hr
      have hrs : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hsub : ball Λ y r ⊆ ball Λ y s := fun u hu =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, le_trans (Finset.mem_filter.mp hu).2 hrs⟩
      exact superOpSupportedIn_mono _ _ hsub (hS_supp r (by omega))
    have hfix_s : twP s (twP s Y₀ - twP (s + 1) Y₀) = twP s Y₀ - twP (s + 1) Y₀ := by
      dsimp only [twP]; rw [map_sub, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
        ← embedCopySuperOp_comp, ← embedCopySuperOp_comp]
      have h1 : (twirlOpLin (d := d) (q := q) (Λ := Λ) (ball Λ y s)).comp (twirlOpLin (ball Λ y s)) =
          twirlOpLin (ball Λ y s) := by
        ext A a b; exact congrFun (congrFun (twirlOpLin_comp_of_subset (Finset.Subset.refl _) (Finset.filter_subset _ _) A) a) b
      have h2 : (twirlOpLin (d := d) (q := q) (Λ := Λ) (ball Λ y s)).comp (twirlOpLin (ball Λ y (s + 1))) =
          twirlOpLin (ball Λ y (s + 1)) := by
        have hsub : ball Λ y s ⊆ ball Λ y (s + 1) := fun u hu =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, le_trans (Finset.mem_filter.mp hu).2 (Nat.le_succ s)⟩
        ext A a b; exact congrFun (congrFun (twirlOpLin_comp_of_subset hsub (Finset.filter_subset _ _) A) a) b
      rw [h1, h2]
    rw [hsNorm_embedCopySuperOp_supportedIn_twirl_fixed (Finset.filter_subset _ _) c hsupp_s hfix_s]
    have hbell_tail : (∑ r ∈ Finset.range (s + 1), S r) (bellState Λ) =
        -(∑ r ∈ (Finset.range (L + 1)).filter (fun r => s + 1 ≤ r), S r) (bellState Λ) := by
      have htot : (∑ r ∈ Finset.range (s + 1), S r) +
          (∑ r ∈ (Finset.range (L + 1)).filter (fun r => s + 1 ≤ r), S r) = T0 := by
        rw [hS_sum]
        have hpart := Finset.sum_filter_add_sum_filter_not (Finset.range (L + 1)) (fun r => r < s + 1) S
        have h1 : (Finset.range (L + 1)).filter (fun r => r < s + 1) = Finset.range (s + 1) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
        have h2 : (Finset.range (L + 1)).filter (fun r => ¬ r < s + 1) =
            (Finset.range (L + 1)).filter (fun r => s + 1 ≤ r) := by ext r; simp
        rw [h1, h2] at hpart; exact hpart
      have h0 : ((∑ r ∈ Finset.range (s + 1), S r) +
          (∑ r ∈ (Finset.range (L + 1)).filter (fun r => s + 1 ≤ r), S r)) (bellState Λ) = 0 := by
        rw [htot, hT0]
      rw [LinearMap.add_apply] at h0
      exact eq_neg_of_add_eq_zero_left h0
    have hbell_norm : hsNorm ((∑ r ∈ Finset.range (s + 1), S r) (bellState Λ)) ≤
        ∑ r ∈ (Finset.range (L + 1)).filter (fun r => s + 1 ≤ r), superOpHSNorm (S r) := by
      rw [hbell_tail, hsNorm_neg, LinearMap.sum_apply]
      refine le_trans (hsNorm_sum_le_t72 _ _) (Finset.sum_le_sum fun r _ => ?_)
      have h1 := hsNorm_apply_le (S r) (bellState Λ)
      rwa [hsNorm_bellState, mul_one] at h1
    have htw_diff : hsNorm (twP s Y₀ - twP (s + 1) Y₀) ≤ hsNorm (Y₀ - twP (s + 1) Y₀) := by
      have hEq : twP s Y₀ - twP (s + 1) Y₀ = twP s (Y₀ - twP (s + 1) Y₀) := by
        dsimp only [twP]; rw [map_sub, ← LinearMap.comp_apply, ← embedCopySuperOp_comp]
        have hsub : ball Λ y s ⊆ ball Λ y (s + 1) := fun u hu =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, le_trans (Finset.mem_filter.mp hu).2 (Nat.le_succ s)⟩
        have h2 : (twirlOpLin (d := d) (q := q) (Λ := Λ) (ball Λ y s)).comp (twirlOpLin (ball Λ y (s + 1))) =
            twirlOpLin (ball Λ y (s + 1)) := by
          ext A a b; exact congrFun (congrFun (twirlOpLin_comp_of_subset hsub (Finset.filter_subset _ _) A) a) b
        rw [h2]
      rw [hEq]
      have h1 := hsNorm_embedCopySuperOp_le c (twirlOpLin (ball Λ y s)) (Y₀ - twP (s + 1) Y₀)
      have hP1 : superOpHSNorm (twirlOpLin (d := d) (q := q) (Λ := Λ) (ball Λ y s)) ≤ 1 :=
        superOpHSNorm_le_of_bound _ zero_le_one fun X => by
          simpa only [one_mul] using twirlOpLin_hsNorm_le (B := ball Λ y s) (Finset.filter_subset _ _) X
      exact le_trans h1 (by nlinarith [hsNorm_nonneg_mat (Y₀ - twP (s + 1) Y₀)])
    exact mul_le_mul hbell_norm htw_diff (hsNorm_nonneg_mat _)
      (Finset.sum_nonneg fun _ _ => superOpHSNorm_nonneg _)
  let tailW : ℕ → ℝ := fun s => ∑ r ∈ (Finset.range (L + 1)).filter (fun r => s ≤ r), superOpHSNorm (S r)
  have hcomb_norm : hsNorm (embedCopySuperOp c T0 Y₀) ≤
      ∑ s ∈ Finset.range (L + 1), (2 * tailW s) * hsNorm (Y₀ - twP s Y₀) := by
    rw [htele_vec]
    have htri := hsNorm_add_le
      (∑ r ∈ Finset.range (L + 1), embedCopySuperOp c (S r) (Y₀ - twP r Y₀))
      (∑ s ∈ Finset.range L, embedCopySuperOp c (∑ r ∈ Finset.range (s + 1), S r) (twP s Y₀ - twP (s + 1) Y₀))
    have h1 : hsNorm (∑ r ∈ Finset.range (L + 1), embedCopySuperOp c (S r) (Y₀ - twP r Y₀)) ≤
        ∑ s ∈ Finset.range (L + 1), tailW s * hsNorm (Y₀ - twP s Y₀) := by
      refine le_trans (hsNorm_sum_le_t72 _ _) (Finset.sum_le_sum fun s hs => ?_)
      refine le_trans (hsNorm_embedCopySuperOp_le c (S s) (Y₀ - twP s Y₀)) ?_
      apply mul_le_mul_of_nonneg_right _ (hsNorm_nonneg_mat _)
      exact Finset.single_le_sum (f := fun r => superOpHSNorm (S r))
        (fun _ _ => superOpHSNorm_nonneg _) (Finset.mem_filter.mpr ⟨hs, le_rfl⟩)
    have h2 : hsNorm (∑ s ∈ Finset.range L, embedCopySuperOp c (∑ r ∈ Finset.range (s + 1), S r) (twP s Y₀ - twP (s + 1) Y₀)) ≤
        ∑ s ∈ Finset.range (L + 1), tailW s * hsNorm (Y₀ - twP s Y₀) := by
      refine le_trans (hsNorm_sum_le_t72 _ _) (le_trans (Finset.sum_le_sum hterm2_bd) ?_)
      conv_rhs => rw [Finset.sum_range_succ']
      have h0_nn : 0 ≤ tailW 0 * hsNorm (Y₀ - twP 0 Y₀) :=
        mul_nonneg (Finset.sum_nonneg fun _ _ => superOpHSNorm_nonneg _) (hsNorm_nonneg_mat _)
      exact le_add_of_nonneg_right h0_nn
    have hadd : (∑ s ∈ Finset.range (L + 1), tailW s * hsNorm (Y₀ - twP s Y₀)) +
        (∑ s ∈ Finset.range (L + 1), tailW s * hsNorm (Y₀ - twP s Y₀)) =
        ∑ s ∈ Finset.range (L + 1), (2 * tailW s) * hsNorm (Y₀ - twP s Y₀) := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro s _; ring
    rw [← hadd]
    exact le_trans htri (add_le_add h1 h2)
  have htailW_le : ∀ s : ℕ, tailW s ≤ (1 + (s : ℝ)) ^ (-((d + 3 : ℕ) : ℝ)) * M := fun s => by
    have hpos : (0 : ℝ) < (1 + (s : ℝ)) ^ ((d + 3 : ℕ) : ℝ) := by positivity
    rw [Real.rpow_neg (by positivity), inv_mul_eq_div, le_div_iff₀ hpos]
    dsimp only [tailW, M]
    rw [Finset.sum_mul]
    calc ∑ r ∈ (Finset.range (L + 1)).filter (fun r => s ≤ r), superOpHSNorm (S r) * (1 + (s : ℝ)) ^ ((d + 3 : ℕ) : ℝ)
        ≤ ∑ r ∈ (Finset.range (L + 1)).filter (fun r => s ≤ r), (1 + (r : ℝ)) ^ ((d + 3 : ℕ) : ℝ) * superOpHSNorm (S r) := by
          apply Finset.sum_le_sum; intro r hr
          have hsr : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hr).2
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
            (superOpHSNorm_nonneg _)
      _ ≤ ∑ r ∈ Finset.range (L + 1), (1 + (r : ℝ)) ^ ((d + 3 : ℕ) : ℝ) * superOpHSNorm (S r) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            mul_nonneg (by positivity) (superOpHSNorm_nonneg _)
  let a : ℕ → ℝ := fun s => (1 + (s : ℝ)) ^ (((d + 2 : ℕ) : ℝ) / 2) * (2 * tailW s)
  let b : ℕ → ℝ := fun s => (1 + (s : ℝ)) ^ (-(((d + 2 : ℕ) : ℝ) / 2)) * hsNorm (Y₀ - twP s Y₀)
  have hcs_sq : (∑ s ∈ Finset.range (L + 1), a s * b s) ^ 2 ≤
      (∑ s ∈ Finset.range (L + 1), (a s) ^ 2) * (∑ s ∈ Finset.range (L + 1), (b s) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (L + 1)) a b
  have hab_eq : ∑ s ∈ Finset.range (L + 1), a s * b s =
      ∑ s ∈ Finset.range (L + 1), (2 * tailW s) * hsNorm (Y₀ - twP s Y₀) := by
    apply Finset.sum_congr rfl; intro s _
    dsimp only [a, b]
    have hcancel : (1 + (s : ℝ)) ^ (((d + 2 : ℕ) : ℝ) / 2) * (1 + (s : ℝ)) ^ (-(((d + 2 : ℕ) : ℝ) / 2)) = 1 := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + (s : ℝ)), add_neg_cancel, Real.rpow_zero]
    calc (1 + (s : ℝ)) ^ (((d + 2 : ℕ) : ℝ) / 2) * (2 * tailW s) *
          ((1 + (s : ℝ)) ^ (-(((d + 2 : ℕ) : ℝ) / 2)) * hsNorm (Y₀ - twP s Y₀))
        = ((1 + (s : ℝ)) ^ (((d + 2 : ℕ) : ℝ) / 2) * (1 + (s : ℝ)) ^ (-(((d + 2 : ℕ) : ℝ) / 2))) *
            ((2 * tailW s) * hsNorm (Y₀ - twP s Y₀)) := by ring
      _ = (2 * tailW s) * hsNorm (Y₀ - twP s Y₀) := by rw [hcancel, one_mul]
  have ha_sq : ∑ s ∈ Finset.range (L + 1), (a s) ^ 2 ≤ 4 * S₂ * M ^ 2 := by
    calc ∑ s ∈ Finset.range (L + 1), (a s) ^ 2
        ≤ ∑ s ∈ Finset.range (L + 1), (4 * M ^ 2) * (((s + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ := by
          apply Finset.sum_le_sum; intro s _
          dsimp only [a]
          have h1 : (1 + (s : ℝ)) ^ (((d + 2 : ℕ) : ℝ) / 2) * (2 * tailW s) ≤
              2 * M * (1 + (s : ℝ)) ^ (((d + 2 : ℕ) : ℝ) / 2 - ((d + 3 : ℕ) : ℝ)) := by
            have htw := htailW_le s
            calc (1 + (s : ℝ)) ^ (((d + 2 : ℕ) : ℝ) / 2) * (2 * tailW s)
                ≤ (1 + (s : ℝ)) ^ (((d + 2 : ℕ) : ℝ) / 2) *
                    (2 * ((1 + (s : ℝ)) ^ (-((d + 3 : ℕ) : ℝ)) * M)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htw zero_le_two) (by positivity)
              _ = 2 * M * ((1 + (s : ℝ)) ^ (((d + 2 : ℕ) : ℝ) / 2) * (1 + (s : ℝ)) ^ (-((d + 3 : ℕ) : ℝ))) := by ring
              _ = 2 * M * (1 + (s : ℝ)) ^ (((d + 2 : ℕ) : ℝ) / 2 - ((d + 3 : ℕ) : ℝ)) := by
                  rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + (s : ℝ)), sub_eq_add_neg]
          have hsq1 := pow_le_pow_left₀ (mul_nonneg (by positivity) (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => superOpHSNorm_nonneg _))) h1 2
          have hpow2 : ((1 + (s : ℝ)) ^ (((d + 2 : ℕ) : ℝ) / 2 - ((d + 3 : ℕ) : ℝ))) ^ 2 =
              (1 + (s : ℝ)) ^ (-((d + 4 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
            congr 1; push_cast; ring
          have hinv_le : (1 + (s : ℝ)) ^ (-((d + 4 : ℕ) : ℝ)) ≤ (((s + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ := by
            rw [show ((s + 1 : ℕ) : ℝ) = 1 + (s : ℝ) by push_cast; ring, ← Real.rpow_neg (by positivity)]
            apply Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) s])
            push_cast; linarith
          have hsq2 : (2 * M * (1 + (s : ℝ)) ^ (((d + 2 : ℕ) : ℝ) / 2 - ((d + 3 : ℕ) : ℝ))) ^ 2 =
              2 ^ 2 * M ^ 2 * (1 + (s : ℝ)) ^ (-((d + 4 : ℕ) : ℝ)) := by
            rw [mul_pow, mul_pow, hpow2]
          rw [hsq2] at hsq1
          calc (a s) ^ 2 ≤ 2 ^ 2 * M ^ 2 * (1 + (s : ℝ)) ^ (-((d + 4 : ℕ) : ℝ)) := hsq1
            _ ≤ 2 ^ 2 * M ^ 2 * (((s + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ :=
              mul_le_mul_of_nonneg_left hinv_le (by positivity)
            _ = (4 * M ^ 2) * (((s + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ := by ring
      _ = (4 * M ^ 2) * ∑ s ∈ Finset.range (L + 1), (((s + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ := by rw [← Finset.mul_sum]
      _ ≤ (4 * M ^ 2) * S₂ := mul_le_mul_of_nonneg_left (hS₂ (L + 1)) (by positivity)
      _ = 4 * S₂ * M ^ 2 := by ring
  have hb_sq : ∑ s ∈ Finset.range (L + 1), (b s) ^ 2 ≤ E_ball := by
    apply Finset.sum_le_sum; intro s _
    dsimp only [b]
    rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    have hexp : -(((d + 2 : ℕ) : ℝ) / 2) * (2 : ℕ) = -((d + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp]
    exact mul_le_mul_of_nonneg_left (hsNorm_sq_sub_twirlOpLin_le (Finset.filter_subset _ _) c Y₀) (by positivity)
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (superOpHSNorm_nonneg _)
  have hsq_fin : (hsNorm (embedCopySuperOp c T0 Y₀)) ^ 2 ≤ (Real.sqrt (4 * S₂ * E_ball) * M) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h1 := pow_le_pow_left₀ (hsNorm_nonneg_mat _) hcomb_norm 2
    rw [← hab_eq] at h1
    calc (hsNorm (embedCopySuperOp c T0 Y₀)) ^ 2
        ≤ (∑ s ∈ Finset.range (L + 1), (a s) ^ 2) * (∑ s ∈ Finset.range (L + 1), (b s) ^ 2) :=
          le_trans h1 hcs_sq
      _ ≤ (4 * S₂ * M ^ 2) * E_ball :=
          mul_le_mul ha_sq hb_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = 4 * S₂ * E_ball * M ^ 2 := by ring
  have hlin_M : hsNorm (embedCopySuperOp c T0 Y₀) ≤ Real.sqrt (4 * S₂ * E_ball) * M := by
    nlinarith [hsNorm_nonneg_mat (embedCopySuperOp c T0 Y₀),
      mul_nonneg (Real.sqrt_nonneg (4 * S₂ * E_ball)) hM_nn]
  exact le_trans hlin_M (mul_le_mul_of_nonneg_left hS_M (Real.sqrt_nonneg _))

/-- **Pointwise Action–Energy Inequality** (pure algebra, zero measure theory):
for every `d : ℕ`, there exists `C_dec > 0` such that for EVERY `m`, `Λ`, `c : Fin m`, `y ∈ Λ`,
every `T0 : SuperOp d q Λ` killing `bellState Λ`, and EVERY `Y₀ : TensorOp m d q Λ`,
`‖embedCopySuperOp c T0 Y₀‖₂² ≤ C_dec * ‖T0‖_{d + 3, y}² * ∑_{s ≤ diam Λ + 1} (1 + s)^{-(d+2)} ∑_{x ∈ B_y(s)} ‖Q_{c,x}^0 Y₀‖₂²`. -/
theorem hsNorm_embedCopySuperOp_le_ballExc {d q : ℕ} :
    ∃ C_dec : ℝ, 0 < C_dec ∧
      ∀ {m : ℕ} (Λ : Finset (Site d)) (c : Fin m) (y : Site d), y ∈ Λ →
        ∀ (T0 : SuperOp d q Λ), T0 (bellState Λ) = 0 →
          ∀ (Y₀ : TensorOp m d q Λ),
            (hsNorm (embedCopySuperOp c T0 Y₀)) ^ 2 ≤
              C_dec * (quasilocalNorm ((d + 3 : ℕ) : ℝ) y T0) ^ 2 *
                ∑ s ∈ Finset.range (diam Λ + 2),
                  (1 + (s : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) *
                    ∑ x ∈ ball Λ y s, (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj x) Y₀)) ^ 2 := by
  have hsumm2 : Summable (fun s : ℕ => (((s + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).comp_injective Nat.succ_injective
  let S₂ : ℝ := ∑' s : ℕ, (((s + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹
  have hS₂_pos : 0 < S₂ := by
    have h0 : 0 < (((0 + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ := by positivity
    exact lt_of_lt_of_le h0 (hsumm2.le_tsum 0 fun _ _ => by positivity)
  refine ⟨4 * S₂, by positivity, ?_⟩
  intro m Λ c y hy T0 hT0 Y₀
  let E_ball : ℝ := ∑ s ∈ Finset.range (diam Λ + 2),
    (1 + (s : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) *
      ∑ x ∈ ball Λ y s, (hsNorm (embedCopySuperOp c (LinearMap.id - bellProj x) Y₀)) ^ 2
  have hE_nn : 0 ≤ E_ball := Finset.sum_nonneg fun s _ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => sq_nonneg _)
  have hS₂_le : ∀ k : ℕ, ∑ s ∈ Finset.range k, (((s + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ ≤ S₂ := fun k =>
    hsumm2.sum_le_tsum (Finset.range k) fun _ _ => by positivity
  have hsqrt_le : hsNorm (embedCopySuperOp c T0 Y₀) ≤
      Real.sqrt (4 * S₂ * E_ball) * quasilocalNorm ((d + 3 : ℕ) : ℝ) y T0 := by
    by_cases hE0 : Real.sqrt (4 * S₂ * E_ball) = 0
    · obtain ⟨val, R, Tr, hsupp, hsum, rfl⟩ := quasilocalNorm_set_nonempty ((d + 3 : ℕ) : ℝ) hy T0
      have h1 := hsNorm_embedCopySuperOp_decomp_bound Λ c hy T0 hT0 Y₀ S₂ hS₂_le hS₂_pos.le R Tr hsupp hsum
      change hsNorm (embedCopySuperOp c T0 Y₀) ≤ Real.sqrt (4 * S₂ * E_ball) * _ at h1
      rw [hE0, zero_mul] at h1 ⊢; exact h1
    · have hEpos : 0 < Real.sqrt (4 * S₂ * E_ball) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hE0)
      rw [← div_le_iff₀' hEpos]
      show hsNorm (embedCopySuperOp c T0 Y₀) / Real.sqrt (4 * S₂ * E_ball) ≤ sInf _
      apply le_csInf (quasilocalNorm_set_nonempty ((d + 3 : ℕ) : ℝ) hy T0)
      rintro val ⟨R, Tr, hsupp, hsum, rfl⟩
      rw [div_le_iff₀' hEpos]
      exact hsNorm_embedCopySuperOp_decomp_bound Λ c hy T0 hT0 Y₀ S₂ hS₂_le hS₂_pos.le R Tr hsupp hsum
  have hsq_final := pow_le_pow_left₀ (hsNorm_nonneg_mat _) hsqrt_le 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq_final
  calc (hsNorm (embedCopySuperOp c T0 Y₀)) ^ 2
      ≤ 4 * S₂ * E_ball * (quasilocalNorm ((d + 3 : ℕ) : ℝ) y T0) ^ 2 := hsq_final
    _ = 4 * S₂ * (quasilocalNorm ((d + 3 : ℕ) : ℝ) y T0) ^ 2 * E_ball := by ring

end QuasilocalNormAlgebra

/-! ### Section 4: Continuous Unitary ODE Propagator on `[0, 1]` via `ODE.PicardLindelof` -/

section UnitaryODEPath

/-- Hilbert–Schmidt adjoint `Φ*` of a superoperator `Φ` on `Matrix n n ℂ`. -/
def hsAdjoint {n : Type*} [Fintype n] [DecidableEq n]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun Y := Matrix.of fun i j =>
    hsInner (Φ (Matrix.of fun a b => if a = i ∧ b = j then 1 else 0)) Y
  map_add' Y₁ Y₂ := by
    ext i j; simp only [Matrix.of_apply, Matrix.add_apply, hsInner, Matrix.mul_add, Matrix.trace_add]
  map_smul' c Y := by
    ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      hsInner, Matrix.mul_smul, Matrix.trace_smul]

lemma hsInner_hsAdjoint {n : Type*} [Fintype n] [DecidableEq n]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (X Y : Matrix n n ℂ) :
    hsInner (Φ X) Y = hsInner X (hsAdjoint Φ Y) := by
  let E : n → n → Matrix n n ℂ := fun i j => Matrix.of fun a b => if a = i ∧ b = j then 1 else 0
  have hX : X = ∑ i : n, ∑ j : n, X i j • E i j := by
    ext a b; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E, Matrix.of_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ b) h
    · intro i _ hi; apply Finset.sum_eq_zero; intro j _; simp [Ne.symm hi]
    · intro h; exact absurd (Finset.mem_univ a) h
  conv_lhs => rw [hX]
  simp only [map_sum, map_smul, hsInner, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    hsAdjoint, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rfl

lemma hsAdjoint_comp_of_isDoubledUnitary {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hU : IsDoubledUnitary U) :
    (hsAdjoint U).comp U = LinearMap.id ∧ U.comp (hsAdjoint U) = LinearMap.id ∧
    IsDoubledUnitary (hsAdjoint U) := by
  have hL : (hsAdjoint U).comp U = LinearMap.id := by
    ext X i j
    have hdiff : ∀ Z : Matrix n n ℂ, hsInner Z (hsAdjoint U (U X) - X) = 0 := fun Z => by
      have h1 : hsInner Z (hsAdjoint U (U X) - X) = hsInner Z (hsAdjoint U (U X)) - hsInner Z X := by
        unfold hsInner; rw [Matrix.mul_sub, Matrix.trace_sub]
      rw [h1, ← hsInner_hsAdjoint, hU, sub_self]
    have h0 := hdiff (hsAdjoint U (U X) - X)
    have hnsq : (hsNorm (hsAdjoint U (U X) - X)) ^ 2 = 0 := by rw [hsNorm_sq]; change Complex.re (hsInner _ _) = 0; rw [h0]; simp
    have heq := sub_eq_zero.mp (hsNorm_eq_zero_iff_mat.mp (sq_eq_zero_iff.mp hnsq))
    exact congrFun (congrFun heq i) j
  have hR : U.comp (hsAdjoint U) = LinearMap.id := by
    have hinj : Function.Injective U := by
      intro X₁ X₂ h
      have h1 := LinearMap.congr_fun hL X₁
      have h2 := LinearMap.congr_fun hL X₂
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2
      rw [← h1, ← h2, h]
    have hsurj : Function.Surjective U :=
      LinearMap.surjective_of_injective hinj
    ext Y i j
    obtain ⟨X, rfl⟩ := hsurj Y
    have h1 := LinearMap.congr_fun hL X
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 ⊢
    rw [h1]
  have hUinv : IsDoubledUnitary (hsAdjoint U) := fun X Y => by
    have h1 : U (hsAdjoint U X) = X := by
      have := LinearMap.congr_fun hR X; simpa using this
    rw [← hsInner_hsAdjoint, h1]
  exact ⟨hL, hR, hUinv⟩

lemma hsAdjoint_preservesHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hU : IsDoubledUnitary U) (hUH : PreservesHermitian U) :
    PreservesHermitian (hsAdjoint U) := by
  obtain ⟨hL, hR, _⟩ := hsAdjoint_comp_of_isDoubledUnitary hU
  intro X
  have h1 : U (hsAdjoint U Xᴴ) = Xᴴ := by have := LinearMap.congr_fun hR Xᴴ; simpa using this
  have h2 : U ((hsAdjoint U X)ᴴ) = Xᴴ := by
    rw [hUH]; have := LinearMap.congr_fun hR X; simp only [LinearMap.comp_apply, LinearMap.id_apply] at this; rw [this]
  have h3 := congrArg (hsAdjoint U) (h1.trans h2.symm)
  have hL1 := LinearMap.congr_fun hL (hsAdjoint U Xᴴ)
  have hL2 := LinearMap.congr_fun hL ((hsAdjoint U X)ᴴ)
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hL1 hL2
  rwa [hL1, hL2] at h3

/-- Derivative of `t ↦ Complex.re (hsInner (f t) (g t))` for differentiable matrix curves. -/
lemma hasDerivWithinAt_re_hsInner {n : Type*} [Fintype n] [DecidableEq n]
    {f g : ℝ → Matrix n n ℂ} {f' g' : Matrix n n ℂ} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) (hg : HasDerivWithinAt g g' s t) :
    HasDerivWithinAt (fun r => Complex.re (hsInner (f r) (g r)))
      (Complex.re (hsInner f' (g t)) + Complex.re (hsInner (f t) g')) s t := by
  let starCLM : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
    ({ toFun := Matrix.conjTranspose
       map_add' := Matrix.conjTranspose_add
       map_smul' := fun r A => by
         ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul] } :
      Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ).toContinuousLinearMap
  let trReCLM : Matrix n n ℂ →L[ℝ] ℝ :=
    ({ toFun := fun M => Complex.re M.trace
       map_add' := fun A B => by rw [Matrix.trace_add, Complex.add_re]
       map_smul' := fun r A => by
         change Complex.re (((r : ℂ) • A).trace) = r * Complex.re A.trace
         rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
           zero_mul, sub_zero] } : Matrix n n ℂ →ₗ[ℝ] ℝ).toContinuousLinearMap
  have hfH : HasDerivWithinAt (fun r => (f r)ᴴ) f'ᴴ s t :=
    starCLM.hasFDerivAt.comp_hasDerivWithinAt t hf
  have hmul : HasDerivWithinAt (fun r => (f r)ᴴ * g r) (f'ᴴ * g t + (f t)ᴴ * g') s t :=
    hfH.mul hg
  have htr := trReCLM.hasFDerivAt.comp_hasDerivWithinAt t hmul
  refine htr.congr_deriv ?_
  change Complex.re (f'ᴴ * g t + (f t)ᴴ * g').trace =
    Complex.re (hsInner f' (g t)) + Complex.re (hsInner (f t) g')
  rw [Matrix.trace_add, Complex.add_re]; rfl

/-- Skew-adjoint linear ODE uniqueness and norm constancy on `[a, b]`. -/
lemma skew_ode_normSq_const {n : Type*} [Fintype n] [DecidableEq n]
    {G : ℝ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {a b : ℝ} (hab : a ≤ b)
    (hskew : ∀ s ∈ Set.Icc a b, ∀ X Y, hsInner (G s X) Y = -hsInner X (G s Y))
    {Y : ℝ → Matrix n n ℂ}
    (hY : ∀ s ∈ Set.Icc a b, HasDerivWithinAt Y (G s (Y s)) (Set.Icc a b) s)
    {s : ℝ} (hs : s ∈ Set.Icc a b) :
    (hsNorm (Y s)) ^ 2 = (hsNorm (Y a)) ^ 2 := by
  have hd : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt (fun r => Complex.re (hsInner (Y r) (Y r))) 0 (Set.Icc a b) t := by
    intro t ht
    have h1 := hasDerivWithinAt_re_hsInner (hY t ht) (hY t ht)
    have h0 : Complex.re (hsInner (G t (Y t)) (Y t)) + Complex.re (hsInner (Y t) (G t (Y t))) = 0 := by
      rw [hskew t ht (Y t) (Y t), Complex.neg_re, neg_add_cancel]
    rwa [h0] at h1
  by_cases heq : a = b
  · subst heq; have hsa : s = a := le_antisymm hs.2 hs.1; rw [hsa]
  · have hlt : a < b := lt_of_le_of_ne hab heq
    have hEq : Complex.re (hsInner (Y s) (Y s)) = Complex.re (hsInner (Y a) (Y a)) :=
      (convex_Icc a b).is_const_of_fderivWithin_eq_zero
        (fun t ht => (hd t ht).hasFDerivWithinAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hd t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hlt t ht)]
          ext r; simp)
        hs (Set.left_mem_Icc.mpr hab)
    rw [hsNorm_sq, hsNorm_sq]; exact hEq

lemma skew_ode_unique {n : Type*} [Fintype n] [DecidableEq n]
    {G : ℝ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {a b : ℝ} (hab : a ≤ b)
    (hskew : ∀ s ∈ Set.Icc a b, ∀ X Y, hsInner (G s X) Y = -hsInner X (G s Y))
    {Y₁ Y₂ : ℝ → Matrix n n ℂ}
    (hY₁ : ∀ s ∈ Set.Icc a b, HasDerivWithinAt Y₁ (G s (Y₁ s)) (Set.Icc a b) s)
    (hY₂ : ∀ s ∈ Set.Icc a b, HasDerivWithinAt Y₂ (G s (Y₂ s)) (Set.Icc a b) s)
    (hinit : Y₁ a = Y₂ a) {s : ℝ} (hs : s ∈ Set.Icc a b) :
    Y₁ s = Y₂ s := by
  have hdiff : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt (fun r => Y₁ r - Y₂ r) (G t (Y₁ t - Y₂ t)) (Set.Icc a b) t := fun t ht => by
    rw [map_sub]; exact (hY₁ t ht).sub (hY₂ t ht)
  have hconst := skew_ode_normSq_const hab hskew hdiff hs
  rw [hinit, sub_self, hsNorm_zero, zero_pow (by norm_num)] at hconst
  exact sub_eq_zero.mp (hsNorm_eq_zero_iff_mat.mp (sq_eq_zero_iff.mp hconst))

/-- Glue two `HasDerivWithinAt` solutions on `[a, b]` and `[b, c]` matching at `b`. -/
lemma glue_hasDerivWithinAt_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {f₁ f₂ : ℝ → E} {g : ℝ → E → E}
    (hf₁ : ∀ t ∈ Set.Icc a b, HasDerivWithinAt f₁ (g t (f₁ t)) (Set.Icc a b) t)
    (hf₂ : ∀ t ∈ Set.Icc b c, HasDerivWithinAt f₂ (g t (f₂ t)) (Set.Icc b c) t)
    (hmatch : f₁ b = f₂ b) :
    let f : ℝ → E := fun t => if t ≤ b then f₁ t else f₂ t
    ∀ t ∈ Set.Icc a c, HasDerivWithinAt f (g t (f t)) (Set.Icc a c) t := by
  intro f t ht
  have hf_le : ∀ r ∈ Set.Icc a b, f r = f₁ r := fun r hr => if_pos hr.2
  have hf_ge : ∀ r ∈ Set.Icc b c, f r = f₂ r := fun r hr => by
    dsimp only [f]; split_ifs with hle
    · have hrb : r = b := le_antisymm hle hr.1; subst hrb; exact hmatch
    · rfl
  have h1 : ∀ r ∈ Set.Icc a b, HasDerivWithinAt f (g r (f r)) (Set.Icc a b) r := fun r hr => by
    rw [hf_le r hr]
    exact (hf₁ r hr).congr hf_le (hf_le r hr)
  have h2 : ∀ r ∈ Set.Icc b c, HasDerivWithinAt f (g r (f r)) (Set.Icc b c) r := fun r hr => by
    rw [hf_ge r hr]
    exact (hf₂ r hr).congr hf_ge (hf_ge r hr)
  have hunion : Set.Icc a b ∪ Set.Icc b c = Set.Icc a c := Set.Icc_union_Icc_eq_Icc hab hbc
  rcases lt_trichotomy t b with hlt | rfl | hgt
  · have hmem : t ∈ Set.Icc a b := ⟨ht.1, hlt.le⟩
    have hnhds : Set.Icc a b ∈ nhdsWithin t (Set.Icc a c) := by
      have hsub : Set.Icc a c ∩ Set.Iio b ⊆ Set.Icc a b := fun r ⟨hr1, hr2⟩ => ⟨hr1.1, hr2.le⟩
      exact Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Icc a c) (isOpen_Iio.mem_nhds hlt)) hsub
    exact (h1 t hmem).mono_of_mem_nhdsWithin hnhds
  · rw [← hunion]
    exact (h1 t ⟨hab, le_rfl⟩).union (h2 t ⟨le_rfl, hbc⟩)
  · have hmem : t ∈ Set.Icc b c := ⟨hgt.le, ht.2⟩
    have hnhds : Set.Icc b c ∈ nhdsWithin t (Set.Icc a c) := by
      have hsub : Set.Icc a c ∩ Set.Ioi b ⊆ Set.Icc b c := fun r ⟨hr1, hr2⟩ => ⟨hr2.le, hr1.2⟩
      exact Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Icc a c) (isOpen_Ioi.mem_nhds hgt)) hsub
    exact (h2 t hmem).mono_of_mem_nhdsWithin hnhds

/-- Global linear ODE existence on `[0, 1]` for any continuous `G : ℝ → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)`. -/
lemma linear_ode_exists_Icc {n : Type*} [Fintype n] [DecidableEq n]
    (G : ℝ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hG_cont : ∀ X : Matrix n n ℂ, ContinuousOn (fun s => G s X) (Set.Icc (0 : ℝ) 1))
    (X₀ : Matrix n n ℂ) :
    ∃ Y : ℝ → Matrix n n ℂ, Y 0 = X₀ ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt Y (G s (Y s)) (Set.Icc (0 : ℝ) 1) s := by
  -- Uniform operator-norm bound `‖G s X‖ ≤ K * ‖X‖` for `s ∈ [0, 1]` via matrix-unit basis!
  let E : n → n → Matrix n n ℂ := fun i j => Matrix.of fun a b => if a = i ∧ b = j then 1 else 0
  have hunit_bd : ∀ i j : n, ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖G s (E i j)‖ ≤ M := fun i j => by
    have hcont : ContinuousOn (fun s => ‖G s (E i j)‖) (Set.Icc (0 : ℝ) 1) :=
      (hG_cont (E i j)).norm
    obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by norm_num, by norm_num⟩ hcont
    exact ⟨‖G s₀ (E i j)‖, norm_nonneg _, fun s hs => hs₀ hs⟩
  classical
  choose Mij hMij_nn hMij_le using hunit_bd
  let K_real : ℝ := ∑ i : n, ∑ j : n, Mij i j
  have hK_nn : 0 ≤ K_real := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hMij_nn i j
  let K : NNReal := ⟨K_real, hK_nn⟩
  have hG_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X : Matrix n n ℂ, ‖G s X‖ ≤ (K : ℝ) * ‖X‖ := by
    intro s hs X
    have hX : X = ∑ i : n, ∑ j : n, X i j • E i j := by
      ext a b; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E, Matrix.of_apply]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · intro h; exact absurd (Finset.mem_univ b) h
      · intro i _ hi; apply Finset.sum_eq_zero; intro j _; simp [Ne.symm hi]
      · intro h; exact absurd (Finset.mem_univ a) h
    conv_lhs => rw [hX]
    simp only [map_sum, map_smul]
    calc ‖∑ i : n, ∑ j : n, X i j • G s (E i j)‖
        ≤ ∑ i : n, ‖∑ j : n, X i j • G s (E i j)‖ := norm_sum_le _ _
      _ ≤ ∑ i : n, ∑ j : n, ‖X i j • G s (E i j)‖ := Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ ≤ ∑ i : n, ∑ j : n, Mij i j * ‖X‖ := by
          apply Finset.sum_le_sum; intro i _
          apply Finset.sum_le_sum; intro j _
          rw [norm_smul, mul_comm]
          exact mul_le_mul (hMij_le i j s hs) (norm_entry_le_opNorm X i j) (norm_nonneg _) (hMij_nn i j)
      _ = (K : ℝ) * ‖X‖ := by
          change (∑ i : n, ∑ j : n, Mij i j * ‖X‖) = (∑ i : n, ∑ j : n, Mij i j) * ‖X‖
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_mul]
  -- Local existence on any subinterval `[a, b] ⊆ [0, 1]` with `(K : ℝ) * (b - a) ≤ 1 / 2`!
  have hlocal : ∀ (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ 1 → (K : ℝ) * (b - a) ≤ 1 / 2 →
      ∀ (x₀ : Matrix n n ℂ),
        ∃ Y : ℝ → Matrix n n ℂ, Y a = x₀ ∧
          ∀ s ∈ Set.Icc a b, HasDerivWithinAt Y (G s (Y s)) (Set.Icc a b) s := by
    intro a b ha0 hab hb1 hstep x₀
    let rad : NNReal := ⟨‖x₀‖ + 1, by positivity⟩
    let L : NNReal := ⟨(K : ℝ) * (2 * ‖x₀‖ + 1), by positivity⟩
    have hPL : IsPicardLindelof (fun t X => G t X) (⟨a, Set.left_mem_Icc.mpr hab⟩ : Set.Icc a b)
        x₀ rad 0 L K :=
      { lipschitzOnWith := fun t ht => by
          have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ha0 ht.1, le_trans ht.2 hb1⟩
          intro X _ Y _
          rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← map_sub]
          have hle : ENNReal.ofReal ‖G t (X - Y)‖ ≤ ENNReal.ofReal ((K : ℝ) * ‖X - Y‖) :=
            ENNReal.ofReal_le_ofReal (hG_bound t ht01 (X - Y))
          rw [ENNReal.ofReal_mul (NNReal.coe_nonneg K), ENNReal.ofReal_coe_nnreal] at hle
          exact hle
        continuousOn := fun X _ => (hG_cont X).mono (Set.Icc_subset_Icc ha0 hb1)
        norm_le := fun t ht X hX => by
          have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ha0 ht.1, le_trans ht.2 hb1⟩
          have hXnorm : ‖X‖ ≤ 2 * ‖x₀‖ + 1 := by
            have hd : ‖X - x₀‖ ≤ ‖x₀‖ + 1 := by
              have h1 : dist X x₀ ≤ (rad : ℝ) := Metric.mem_closedBall.mp hX
              rw [dist_eq_norm] at h1; exact h1
            have htri : ‖X‖ ≤ ‖X - x₀‖ + ‖x₀‖ := by
              have : X = (X - x₀) + x₀ := by abel
              conv_lhs => rw [this]
              exact norm_add_le _ _
            linarith
          calc ‖G t X‖ ≤ (K : ℝ) * ‖X‖ := hG_bound t ht01 X
            _ ≤ (K : ℝ) * (2 * ‖x₀‖ + 1) := mul_le_mul_of_nonneg_left hXnorm (NNReal.coe_nonneg K)
        mul_max_le := by
          change ((K : ℝ) * (2 * ‖x₀‖ + 1)) * max (b - a) (a - a) ≤ (‖x₀‖ + 1) - 0
          rw [sub_self, max_eq_left (sub_nonneg.mpr hab), sub_zero]
          have h1 : (K : ℝ) * (2 * ‖x₀‖ + 1) * (b - a) = ((K : ℝ) * (b - a)) * (2 * ‖x₀‖ + 1) := by ring
          rw [h1]
          nlinarith [norm_nonneg x₀] }
    exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  -- Subdivide `[0, 1]` into `N` equal subintervals of length `1 / N ≤ 1 / (2 K)` and glue by induction!
  let N : ℕ := Nat.ceil (2 * (K : ℝ)) + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp only [N]; positivity
  have hstep_le : (K : ℝ) * (1 / (N : ℝ)) ≤ 1 / 2 := by
    have h1 : 2 * (K : ℝ) ≤ (N : ℝ) := by
      have hceil : 2 * (K : ℝ) ≤ (Nat.ceil (2 * (K : ℝ)) : ℝ) := Nat.le_ceil _
      dsimp only [N]; push_cast; linarith
    rw [mul_one_div, div_le_iff₀ hN_pos]; linarith
  have hstep_ind : ∀ k : ℕ, k ≤ N →
      ∃ Y : ℝ → Matrix n n ℂ, Y 0 = X₀ ∧
        ∀ s ∈ Set.Icc (0 : ℝ) ((k : ℝ) / (N : ℝ)),
          HasDerivWithinAt Y (G s (Y s)) (Set.Icc (0 : ℝ) ((k : ℝ) / (N : ℝ))) s := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨fun _ => X₀, rfl, fun s hs => ?_⟩
      simp only [Nat.cast_zero, zero_div] at hs ⊢
      have hs0 : s = 0 := le_antisymm hs.2 hs.1
      subst hs0
      have hsing : Set.Icc (0 : ℝ) 0 = {0} := Set.Icc_self 0
      rw [hsing, hasDerivWithinAt_iff_tendsto_slope]
      simp [Set.diff_self]
    | succ k ih =>
      intro hk
      obtain ⟨Y₁, hY₁_0, hY₁_d⟩ := ih (Nat.le_of_succ_le hk)
      let a : ℝ := (k : ℝ) / (N : ℝ)
      let b : ℝ := ((k + 1 : ℕ) : ℝ) / (N : ℝ)
      have ha0 : 0 ≤ a := by dsimp only [a]; positivity
      have hab : a ≤ b := div_le_div_of_nonneg_right (by push_cast; linarith) hN_pos.le
      have hb1 : b ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hk)
      have hba : b - a = 1 / (N : ℝ) := by dsimp only [a, b]; push_cast; field_simp [hN_pos.ne']; ring
      obtain ⟨Y₂, hY₂_a, hY₂_d⟩ := hlocal a b ha0 hab hb1 (by rw [hba]; exact hstep_le) (Y₁ a)
      refine ⟨fun t => if t ≤ a then Y₁ t else Y₂ t, ?_, ?_⟩
      · simp [ha0, hY₁_0]
      · exact glue_hasDerivWithinAt_Icc ha0 hab hY₁_d hY₂_d hY₂_a.symm
  obtain ⟨Y, hY0, hYd⟩ := hstep_ind N le_rfl
  rw [div_self hN_pos.ne'] at hYd
  exact ⟨Y, hY0, hYd⟩

/-- Extract the restricted superoperator `Φ₀ : SuperOp d q B` from `SuperOpSupportedIn B hB Φ`
via the explicit continuous linear formula `Φ₀ A = d_{Λ \ B}⁻¹ • partialTrace (Φ (embedOp hB A))`. -/
noncomputable def restrictSuperOp {d q : ℕ} {B Λ : Finset (Site d)} (hB : B ⊆ Λ)
    (Φ : SuperOp d q Λ) : SuperOp d q B where
  toFun A := ((2 : ℂ) ^ (q * (Λ \ B).card))⁻¹ • partialTrace (X := B) (Φ (embedOp hB A))
  map_add' A₁ A₂ := by
    rw [embedOp_add, map_add]
    have hpt : ∀ X Y : Op d q Λ, partialTrace (X := B) (X + Y) = partialTrace (X := B) X + partialTrace (X := B) Y := by
      intro X Y; ext a b; simp [partialTrace, Finset.sum_add_distrib]
    rw [hpt, smul_add]
  map_smul' c A := by
    rw [embedOp_smul, map_smul]
    have hpt : ∀ (c : ℂ) (X : Op d q Λ), partialTrace (X := B) (c • X) = c • partialTrace (X := B) X := by
      intro c X; ext a b; simp [partialTrace, Finset.mul_sum]
    rw [hpt, smul_comm]; rfl

/-- Local copy of `liftSuperOp` (`Φ₀ ⊗ Id_{Λ \ B}`) for Section 4. -/
def liftSuperOpT72 {d q : ℕ} {B Λ : Finset (Site d)} (hB : B ⊆ Λ) (Φ₀ : SuperOp d q B) :
    SuperOp d q Λ where
  toFun M := Matrix.of fun i j =>
    let c₁ : Config d q (Λ \ B) := fun y => i ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩
    let c₂ : Config d q (Λ \ B) := fun y => j ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩
    let slice : Op d q B := Matrix.of fun a b => M (mergeConfig a c₁) (mergeConfig b c₂)
    Φ₀ slice (fun x => i ⟨x.1, hB x.2⟩) (fun x => j ⟨x.1, hB x.2⟩)
  map_add' M₁ M₂ := by
    ext i j; simp only [Matrix.of_apply, Matrix.add_apply]
    change (Φ₀ ((Matrix.of fun a b => M₁ (mergeConfig a _) (mergeConfig b _)) +
      (Matrix.of fun a b => M₂ (mergeConfig a _) (mergeConfig b _)))) _ _ = _
    rw [map_add]; rfl
  map_smul' r M := by
    ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    change (Φ₀ (r • Matrix.of fun a b => M (mergeConfig a _) (mergeConfig b _))) _ _ = _
    rw [map_smul]; rfl

private lemma liftSuperOpT72_action {d q : ℕ} {B Λ : Finset (Site d)} (hB : B ⊆ Λ)
    (Φ₀ : SuperOp d q B) (A : Op d q B) (C : Op d q (Λ \ B)) :
    liftSuperOpT72 hB Φ₀ (embedOp hB A * embedOp Finset.sdiff_subset C) =
      embedOp hB (Φ₀ A) * embedOp Finset.sdiff_subset C := by
  have hprod_eval : ∀ (Z : Op d q B) (r₁ r₂ : Config d q Λ),
      (embedOp hB Z * embedOp Finset.sdiff_subset C) r₁ r₂ =
        Z (fun x => r₁ ⟨x.1, hB x.2⟩) (fun x => r₂ ⟨x.1, hB x.2⟩) *
        C (fun y => r₁ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) (fun y => r₂ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) := by
    intro Z r₁ r₂
    simp only [Matrix.mul_apply, embedOp, Matrix.of_apply]
    let c₀ : Config d q Λ := fun k => if k.1 ∈ B then r₂ k else r₁ k
    rw [Finset.sum_eq_single c₀]
    · have h1 : ∀ k : Λ, k.1 ∉ B → r₁ k = c₀ k := fun k hk => by simp [c₀, hk]
      have h2 : ∀ k : Λ, k.1 ∉ Λ \ B → c₀ k = r₂ k := fun k hk => by
        have hkB : k.1 ∈ B := by by_contra hnot; exact hk (Finset.mem_sdiff.mpr ⟨k.2, hnot⟩)
        simp [c₀, hkB]
      rw [ite_eq_left_iff.mpr fun h => absurd h1 h, ite_eq_left_iff.mpr fun h => absurd h2 h]
      have ha : (fun x : B => c₀ ⟨x.1, hB x.2⟩) = fun x => r₂ ⟨x.1, hB x.2⟩ := by funext x; simp [c₀, x.2]
      have hc : (fun y : ↥(Λ \ B) => c₀ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) =
          fun y => r₁ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩ := by funext y; simp [c₀, (Finset.mem_sdiff.mp y.2).2]
      rw [ha, hc]
    · intro w _ hw
      by_cases h1 : ∀ k : Λ, k.1 ∉ B → r₁ k = w k
      · by_cases h2 : ∀ k : Λ, k.1 ∉ Λ \ B → w k = r₂ k
        · exfalso; apply hw; funext k; dsimp only [c₀]; split_ifs with hk
          · exact h2 k fun hm => (Finset.mem_sdiff.mp hm).2 hk
          · exact (h1 k hk).symm
        · rw [ite_eq_right_iff.mpr fun h => absurd h h2, mul_zero]
      · rw [ite_eq_right_iff.mpr fun h => absurd h h1, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ c₀) hm
  ext r₁ r₂
  rw [hprod_eval (Φ₀ A) r₁ r₂]
  simp only [liftSuperOpT72, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  have hslice : (Matrix.of fun a b =>
      (embedOp hB A * embedOp Finset.sdiff_subset C)
        (mergeConfig a (fun y => r₁ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩))
        (mergeConfig b (fun y => r₂ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩))) =
      C (fun y => r₁ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) (fun y => r₂ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) • A := by
    ext a b; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; rw [hprod_eval A]
    have ha : (fun x : B => mergeConfig a (fun y => r₁ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) ⟨x.1, hB x.2⟩) = a := by
      funext x; simp [mergeConfig, x.2]
    have hb : (fun x : B => mergeConfig b (fun y => r₂ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) ⟨x.1, hB x.2⟩) = b := by
      funext x; simp [mergeConfig, x.2]
    have hc1 : (fun y : ↥(Λ \ B) => mergeConfig a (fun y' => r₁ ⟨y'.1, (Finset.mem_sdiff.mp y'.2).1⟩) ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) =
        fun y => r₁ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩ := by funext y; simp [mergeConfig, (Finset.mem_sdiff.mp y.2).2]
    have hc2 : (fun y : ↥(Λ \ B) => mergeConfig b (fun y' => r₂ ⟨y'.1, (Finset.mem_sdiff.mp y'.2).1⟩) ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) =
        fun y => r₂ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩ := by funext y; simp [mergeConfig, (Finset.mem_sdiff.mp y.2).2]
    rw [ha, hb, hc1, hc2, mul_comm]
  rw [hslice, map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]

private lemma partialTrace_embedOp_t72 {d q : ℕ} {B Λ : Finset (Site d)} (hB : B ⊆ Λ) (A : Op d q B) :
    partialTrace (X := B) (embedOp hB A) = ((2 : ℂ) ^ (q * (Λ \ B).card)) • A := by
  ext u v
  simp only [partialTrace, embedOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have hall : ∀ c : Config d q (Λ \ B), (∀ i : Λ, i.1 ∉ B → mergeConfig u c i = mergeConfig v c i) :=
    fun c i hi => by simp [mergeConfig, hi]
  have hterm : ∀ c : Config d q (Λ \ B),
      (if ∀ i : Λ, i.1 ∉ B → mergeConfig u c i = mergeConfig v c i then
        A (fun x => mergeConfig u c ⟨x.1, hB x.2⟩) (fun x => mergeConfig v c ⟨x.1, hB x.2⟩)
       else 0) = A u v := fun c => by
    rw [ite_eq_left_iff.mpr fun h => absurd (hall c) h]
    have hu : (fun x : B => mergeConfig u c ⟨x.1, hB x.2⟩) = u := by funext x; simp [mergeConfig, x.2]
    have hv : (fun x : B => mergeConfig v c ⟨x.1, hB x.2⟩) = v := by funext x; simp [mergeConfig, x.2]
    rw [hu, hv]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_pi,
    Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← pow_mul]
  push_cast; rfl

lemma liftSuperOp_restrictSuperOp_eq {d q : ℕ} {B Λ : Finset (Site d)} (hB : B ⊆ Λ)
    {Φ : SuperOp d q Λ} (hΦ : SuperOpSupportedIn B hB Φ) :
    liftSuperOpT72 hB (restrictSuperOp hB Φ) = Φ := by
  obtain ⟨Φ₀, hΦ₀⟩ := hΦ
  have hreq : restrictSuperOp hB Φ = Φ₀ := by
    ext A a b
    have h1 := hΦ₀ A 1
    rw [embedOp_one, Matrix.mul_one, Matrix.mul_one] at h1
    change (((2 : ℂ) ^ (q * (Λ \ B).card))⁻¹ • partialTrace (X := B) (Φ (embedOp hB A))) a b = Φ₀ A a b
    rw [h1, partialTrace_embedOp_t72 hB (Φ₀ A), smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  rw [hreq]
  ext M i j
  let e : Config d q B × Config d q (Λ \ B) ≃ Config d q Λ :=
    { toFun := fun p => mergeConfig p.1 p.2
      invFun := fun f => (fun x => f ⟨x.1, hB x.2⟩, fun y => f ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)
      left_inv := fun ⟨a, c⟩ => by
        apply Prod.ext
        · funext x; simp [mergeConfig, x.2]
        · funext y; simp [mergeConfig, (Finset.mem_sdiff.mp y.2).2]
      right_inv := fun f => by funext k; dsimp only [mergeConfig]; split_ifs <;> rfl }
  have hM : M = ∑ p₁ : Config d q B × Config d q (Λ \ B), ∑ p₂ : Config d q B × Config d q (Λ \ B),
      M (e p₁) (e p₂) •
        (embedOp hB (Matrix.of fun a b => if a = p₁.1 ∧ b = p₂.1 then 1 else 0) *
         embedOp Finset.sdiff_subset (Matrix.of fun c₁ c₂ => if c₁ = p₁.2 ∧ c₂ = p₂.2 then 1 else 0)) := by
    ext u v
    have hprod : ∀ (p₁ p₂ : Config d q B × Config d q (Λ \ B)),
        (embedOp hB (Matrix.of fun a b => if a = p₁.1 ∧ b = p₂.1 then (1 : ℂ) else 0) *
         embedOp Finset.sdiff_subset (Matrix.of fun c₁ c₂ => if c₁ = p₁.2 ∧ c₂ = p₂.2 then (1 : ℂ) else 0)) u v =
        if u = e p₁ ∧ v = e p₂ then 1 else 0 := by
      intro p₁ p₂
      have hu : u = mergeConfig (e.symm u).1 (e.symm u).2 := (e.apply_symm_apply u).symm
      have hv : v = mergeConfig (e.symm v).1 (e.symm v).2 := (e.apply_symm_apply v).symm
      conv_lhs => rw [hu, hv]
      simp only [Matrix.mul_apply, embedOp, Matrix.of_apply]
      rw [Finset.sum_eq_single (mergeConfig (e.symm v).1 (e.symm u).2)]
      · have h1 : ∀ k : Λ, k.1 ∉ B → mergeConfig (e.symm u).1 (e.symm u).2 k = mergeConfig (e.symm v).1 (e.symm u).2 k :=
          fun k hk => by simp [mergeConfig, hk]
        have h2 : ∀ k : Λ, k.1 ∉ Λ \ B → mergeConfig (e.symm v).1 (e.symm u).2 k = mergeConfig (e.symm v).1 (e.symm v).2 k :=
          fun k hk => by
            have hkB : k.1 ∈ B := by by_contra hnot; exact hk (Finset.mem_sdiff.mpr ⟨k.2, hnot⟩)
            simp [mergeConfig, hkB]
        rw [ite_eq_left_iff.mpr fun h => absurd h1 h, ite_eq_left_iff.mpr fun h => absurd h2 h]
        have ha1 : (fun x : B => mergeConfig (e.symm u).1 (e.symm u).2 ⟨x.1, hB x.2⟩) = (e.symm u).1 := by
          funext x; simp [mergeConfig, x.2]
        have ha2 : (fun x : B => mergeConfig (e.symm v).1 (e.symm u).2 ⟨x.1, hB x.2⟩) = (e.symm v).1 := by
          funext x; simp [mergeConfig, x.2]
        have hc1 : (fun y : ↥(Λ \ B) => mergeConfig (e.symm v).1 (e.symm u).2 ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) = (e.symm u).2 := by
          funext y; simp [mergeConfig, (Finset.mem_sdiff.mp y.2).2]
        have hc2 : (fun y : ↥(Λ \ B) => mergeConfig (e.symm v).1 (e.symm v).2 ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) = (e.symm v).2 := by
          funext y; simp [mergeConfig, (Finset.mem_sdiff.mp y.2).2]
        rw [ha1, ha2, hc1, hc2]
        by_cases h : u = e p₁ ∧ v = e p₂
        · rcases h with ⟨rfl, rfl⟩; simp [e.symm_apply_apply]
        · rw [ite_eq_right_iff.mpr fun h' => absurd h' h]
          by_cases h1 : (e.symm u).1 = p₁.1 ∧ (e.symm v).1 = p₂.1
          · by_cases h2 : (e.symm u).2 = p₁.2 ∧ (e.symm v).2 = p₂.2
            · exfalso; apply h
              exact ⟨e.symm.injective (by rw [e.symm_apply_apply]; exact Prod.ext h1.1 h2.1),
                e.symm.injective (by rw [e.symm_apply_apply]; exact Prod.ext h1.2 h2.2)⟩
            · simp [h1, h2]
          · simp [h1]
      · intro w _ hw
        by_cases h1 : ∀ k : Λ, k.1 ∉ B → mergeConfig (e.symm u).1 (e.symm u).2 k = w k
        · by_cases h2 : ∀ k : Λ, k.1 ∉ Λ \ B → w k = mergeConfig (e.symm v).1 (e.symm v).2 k
          · exfalso; apply hw; funext k; dsimp only [mergeConfig]; split_ifs with hk
            · simpa [mergeConfig, hk] using h2 k fun hm => (Finset.mem_sdiff.mp hm).2 hk
            · simpa [mergeConfig, hk] using (h1 k hk).symm
          · rw [ite_eq_right_iff.mpr fun h => absurd h h2, mul_zero]
        · rw [ite_eq_right_iff.mpr fun h => absurd h h1, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hprod]
    rw [Finset.sum_eq_single (e.symm u)]
    · rw [Finset.sum_eq_single (e.symm v)]
      · simp [e.apply_symm_apply]
      · intro p₂ _ hp₂; have hne : v ≠ e p₂ := fun h => hp₂ (by rw [h, e.symm_apply_apply]); simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro p₁ _ hp₁; apply Finset.sum_eq_zero; intro p₂ _
      have hne : u ≠ e p₁ := fun h => hp₁ (by rw [h, e.symm_apply_apply]); simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  conv_lhs => rw [hM]
  conv_rhs => rw [hM]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply]
  apply Finset.sum_congr rfl; intro p₁ _
  apply Finset.sum_congr rfl; intro p₂ _
  congr 1
  rw [liftSuperOpT72_action, hΦ₀]

/-- **Continuous Unitary ODE Path Propagator on `[0, 1]`** (pure Mathlib via `ODE.PicardLindelof`):
constructs a `C¹` path `U : ℝ → SuperOp d q Λ` solving `U'(s) = G(s) ∘ U(s)`, `U(0) = Id`,
automatically doubled-unitary, Hermiticity-preserving, tracking `Ω(s)`, and inheriting
uniform ball approximants at EVERY `s ∈ [0, 1]`. -/
theorem unitary_ode_path_Icc {d q : ℕ} (Λ : Finset (Site d)) (z : Site d)
    (Ω : ℝ → Op d q Λ) (G : ℝ → SuperOp d q Λ) (C_g c_g θ : ℝ)
    (hCg : 0 < C_g) (hcg : 0 < c_g) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hG_cont : ∀ X : Op d q Λ, ContinuousOn (fun s => G s X) (Set.Icc (0 : ℝ) 1))
    (hΩ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Ω (G s (Ω s)) s)
    (hG_herm : ∀ s ∈ Set.Icc (0 : ℝ) 1, PreservesHermitian (G s))
    (hG_skew : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X Y, hsInner (G s X) Y = -hsInner X (G s Y))
    (hG_loc : ∀ r : ℕ, ∃ Gr : ℝ → SuperOp d q Λ,
      (∀ X : Op d q Λ, ContinuousOn (fun s => Gr s X) (Set.Icc (0 : ℝ) 1)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X Y, hsInner (Gr s X) Y = -hsInner X (Gr s Y)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        SuperOpSupportedIn (ball Λ z r) (Finset.filter_subset _ _) (Gr s) ∧
        superOpHSNorm (G s - Gr s) ≤ C_g * Real.exp (-c_g * (r : ℝ) ^ θ))) :
    ∃ U : ℝ → SuperOp d q Λ,
      U 0 = LinearMap.id ∧
      (∀ X : Op d q Λ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t => U t X) (G s (U s X)) (Set.Icc (0 : ℝ) 1) s) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        IsDoubledUnitary (U s) ∧ PreservesHermitian (U s) ∧ U s (Ω 0) = Ω s) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ r : ℕ, ∃ Ur : SuperOp d q Λ,
        IsDoubledUnitary Ur ∧
        SuperOpSupportedIn (ball Λ z r) (Finset.filter_subset _ _) Ur ∧
        superOpHSNorm (U s - Ur) ≤ C_g * Real.exp (-c_g * (r : ℝ) ^ θ)) := by
  -- Helper: solve skew-adjoint linear ODE on any `Matrix n n ℂ` to get a path of doubled unitaries!
  have hsolve_unitary : ∀ {n : Type} [Fintype n] [DecidableEq n]
      (H : ℝ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ),
      (∀ X, ContinuousOn (fun s => H s X) (Set.Icc (0 : ℝ) 1)) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X Y, hsInner (H s X) Y = -hsInner X (H s Y)) →
      ∃ V : ℝ → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ),
        V 0 = LinearMap.id ∧
        (∀ X, ∀ s ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt (fun t => V t X) (H s (V s X)) (Set.Icc (0 : ℝ) 1) s) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, IsDoubledUnitary (V s)) := by
    intro n _ _ H hH_cont hH_skew
    classical
    choose sol hsol0 hsold using fun X => linear_ode_exists_Icc H hH_cont X
    let V : ℝ → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) := fun s =>
      if hs : s ∈ Set.Icc (0 : ℝ) 1 then
        { toFun := fun X => sol X s
          map_add' := fun X Y => by
            have hadd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
                HasDerivWithinAt (fun r => sol X r + sol Y r) (H t (sol X t + sol Y t)) (Set.Icc (0 : ℝ) 1) t :=
              fun t ht => by rw [map_add]; exact (hsold X t ht).add (hsold Y t ht)
            exact skew_ode_unique zero_le_one hH_skew (hsold (X + Y)) hadd (by rw [hsol0, hsol0, hsol0]) hs
          map_smul' := fun c X => by
            have hsm : ∀ t ∈ Set.Icc (0 : ℝ) 1,
                HasDerivWithinAt (fun r => c • sol X r) (H t (c • sol X t)) (Set.Icc (0 : ℝ) 1) t :=
              fun t ht => by rw [map_smul]; exact (hsold X t ht).const_smul c
            exact skew_ode_unique zero_le_one hH_skew (hsold (c • X)) hsm (by rw [hsol0, hsol0]) hs }
      else LinearMap.id
    refine ⟨V, ?_, ?_, ?_⟩
    · ext X i j
      simp [V, hsol0]
    · intro X s hs
      have hcongr : ∀ t ∈ Set.Icc (0 : ℝ) 1, V t X = sol X t := fun t ht => by
        simp only [V, ht, ↓reduceDIte]; rfl
      rw [hcongr s hs]
      exact (hsold X s hs).congr hcongr (hcongr s hs)
    · intro s hs X Y
      have hnorm : ∀ Z, (hsNorm (V s Z)) ^ 2 = (hsNorm Z) ^ 2 := fun Z => by
        have hcongr : ∀ t ∈ Set.Icc (0 : ℝ) 1, V t Z = sol Z t := fun t ht => by
          simp only [V, ht, ↓reduceDIte]; rfl
        have h1 := skew_ode_normSq_const zero_le_one hH_skew (hsold Z) hs
        rwa [hsol0, ← hcongr s hs] at h1
      have hre : ∀ A B, Complex.re (hsInner (V s A) (V s B)) = Complex.re (hsInner A B) := fun A B => by
        have hp : ∀ U V' : Matrix n n ℂ,
            (hsNorm (U + V')) ^ 2 - (hsNorm U) ^ 2 - (hsNorm V') ^ 2 = 2 * Complex.re (hsInner U V') := fun U V' => by
          rw [hsNorm_sq, hsNorm_sq, hsNorm_sq]
          change Complex.re ((U + V')ᴴ * (U + V')).trace - Complex.re (Uᴴ * U).trace - Complex.re (V'ᴴ * V').trace = _
          rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
            Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Complex.add_re, Complex.add_re, Complex.add_re]
          have hsym : Complex.re (V'ᴴ * U).trace = Complex.re (Uᴴ * V').trace := by
            have hst : ((Uᴴ * V')ᴴ).trace = star (Uᴴ * V').trace := by
              simp [Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply]
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hst
            have := congrArg Complex.re hst
            simpa using this
          unfold hsInner; linarith
        have h1 := hp (V s A) (V s B)
        have h2 := hp A B
        rw [← map_add, hnorm (A + B), hnorm A, hnorm B] at h1
        linarith
      apply Complex.ext
      · exact hre X Y
      · have hI := hre X (Complex.I • Y)
        rw [map_smul] at hI
        have hsmI : ∀ A B : Matrix n n ℂ, Complex.re (hsInner A (Complex.I • B)) = -Complex.im (hsInner A B) := fun A B => by
          unfold hsInner; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
            Complex.I_re, Complex.I_im]; ring
        rw [hsmI, hsmI] at hI; linarith
  -- Solve for `U` on `Op d q Λ`!
  obtain ⟨U, hU0, hUd, hUu⟩ := hsolve_unitary G hG_cont hG_skew
  have hUH : ∀ s ∈ Set.Icc (0 : ℝ) 1, PreservesHermitian (U s) := fun s hs X => by
    let starCLM : Op d q Λ →L[ℝ] Op d q Λ :=
      ({ toFun := Matrix.conjTranspose
         map_add' := Matrix.conjTranspose_add
         map_smul' := fun r A => by ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul] } :
        Op d q Λ →ₗ[ℝ] Op d q Λ).toContinuousLinearMap
    have h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun r => (U r X)ᴴ) (G t ((U t X)ᴴ)) (Set.Icc (0 : ℝ) 1) t := fun t ht => by
      have hd := starCLM.hasFDerivAt.comp_hasDerivWithinAt t (hUd X t ht)
      change HasDerivWithinAt (fun r => (U r X)ᴴ) ((G t (U t X))ᴴ) (Set.Icc (0 : ℝ) 1) t at hd
      rwa [← hG_herm t ht (U t X)] at hd
    exact skew_ode_unique zero_le_one hG_skew (hUd Xᴴ) h1 (by simp [hU0]) hs
  have hUΩ : ∀ s ∈ Set.Icc (0 : ℝ) 1, U s (Ω 0) = Ω s := fun s hs =>
    skew_ode_unique zero_le_one hG_skew (hUd (Ω 0)) (fun t ht => (hΩ_deriv t ht).hasDerivWithinAt)
      (by simp [hU0]) hs
  -- Build ball approximants `Ur` at EVERY `s ∈ [0, 1]` via `restrictSuperOp` + `liftSuperOp` + `√(‖Δ‖² + δ²)`!
  refine ⟨U, hU0, hUd, fun s hs => ⟨hUu s hs, hUH s hs, hUΩ s hs⟩, ?_⟩
  intro s hs r
  obtain ⟨Gr, hGr_cont, hGr_skew, hGr_bd⟩ := hG_loc r
  let B := ball Λ z r
  have hB : B ⊆ Λ := Finset.filter_subset _ _
  let Gr₀ : ℝ → SuperOp d q B := fun t => restrictSuperOp hB (Gr t)
  have hGr_lift : ∀ t ∈ Set.Icc (0 : ℝ) 1, liftSuperOpT72 hB (Gr₀ t) = Gr t := fun t ht =>
    liftSuperOp_restrictSuperOp_eq hB (hGr_bd t ht).1
  have hGr₀_cont : ∀ A : Op d q B, ContinuousOn (fun t => Gr₀ t A) (Set.Icc (0 : ℝ) 1) := fun A => by
    let resCLM : Op d q Λ →L[ℂ] Op d q B :=
      ({ toFun := fun M => ((2 : ℂ) ^ (q * (Λ \ B).card))⁻¹ • partialTrace (X := B) M
         map_add' := fun X Y => by
           have : partialTrace (X := B) (X + Y) = partialTrace (X := B) X + partialTrace (X := B) Y := by
             ext a b; simp [partialTrace, Finset.sum_add_distrib]
           rw [this, smul_add]
         map_smul' := fun c X => by
           have : partialTrace (X := B) (c • X) = c • partialTrace (X := B) X := by
             ext a b; simp [partialTrace, Finset.mul_sum]
           rw [this, smul_comm]; rfl } : Op d q Λ →ₗ[ℂ] Op d q B).toContinuousLinearMap
    exact resCLM.continuous.comp_continuousOn (hGr_cont (embedOp hB A))
  have hGr₀_skew : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ A₁ A₂ : Op d q B,
      hsInner (Gr₀ t A₁) A₂ = -hsInner A₁ (Gr₀ t A₂) := by
    intro t ht A₁ A₂
    have hpt_hs : ∀ X Y : Op d q B,
        hsInner (embedOp hB X) (embedOp hB Y) = ((2 : ℂ) ^ (q * (Λ \ B).card)) * hsInner X Y := fun X Y => by
      simp only [hsInner, embedOp_conjTranspose, ← embedOp_mul]
      have h1 : (embedOp hB (Xᴴ * Y)).trace = (partialTrace (X := B) (embedOp hB (Xᴴ * Y))).trace := by
        let e : Config d q B × Config d q (Λ \ B) ≃ Config d q Λ :=
          { toFun := fun p => mergeConfig p.1 p.2
            invFun := fun f => (fun x => f ⟨x.1, hB x.2⟩, fun y => f ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)
            left_inv := fun ⟨a, c⟩ => by
              apply Prod.ext
              · funext x; simp [mergeConfig, x.2]
              · funext y; simp [mergeConfig, (Finset.mem_sdiff.mp y.2).2]
            right_inv := fun f => by funext k; dsimp only [mergeConfig]; split_ifs <;> rfl }
        simp only [Matrix.trace, Matrix.diag, partialTrace, Matrix.of_apply]
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]; rfl
      rw [h1, partialTrace_embedOp_t72 hB (Xᴴ * Y), Matrix.trace_smul, smul_eq_mul]
    have hact : ∀ X : Op d q B, Gr t (embedOp hB X) = embedOp hB (Gr₀ t X) := fun X => by
      rw [← hGr_lift t ht]
      have hl := liftSuperOpT72_action hB (Gr₀ t) X (1 : Op d q (Λ \ B))
      simpa only [embedOp_one, Matrix.mul_one] using hl
    have hsk := hGr_skew t ht (embedOp hB A₁) (embedOp hB A₂)
    rw [hact A₁, hact A₂, hpt_hs (Gr₀ t A₁) A₂, hpt_hs A₁ (Gr₀ t A₂)] at hsk
    have hne : ((2 : ℂ) ^ (q * (Λ \ B).card)) ≠ 0 := by positivity
    exact mul_left_cancel₀ hne (by linear_combination hsk)
  obtain ⟨Ur₀, hUr₀_0, hUr₀_d, hUr₀_u⟩ := hsolve_unitary Gr₀ hGr₀_cont hGr₀_skew
  let Ur : ℝ → SuperOp d q Λ := fun t => liftSuperOpT72 hB (Ur₀ t)
  have hUr_u : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsDoubledUnitary (Ur t) := fun t ht => by
    intro X Y
    let e : Config d q B × Config d q (Λ \ B) ≃ Config d q Λ :=
      { toFun := fun p => mergeConfig p.1 p.2
        invFun := fun f => (fun x => f ⟨x.1, hB x.2⟩, fun y => f ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)
        left_inv := fun ⟨a, c⟩ => by
          apply Prod.ext
          · funext x; simp [mergeConfig, x.2]
          · funext y; simp [mergeConfig, (Finset.mem_sdiff.mp y.2).2]
        right_inv := fun f => by funext k; dsimp only [mergeConfig]; split_ifs <;> rfl }
    unfold hsInner
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Ur, liftSuperOpT72, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
    conv_rhs => rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl; intro c₂ _
    have hinner : ∀ (f : Config d q B → Config d q Λ → ℂ),
        ∑ a : Config d q B, ∑ w : Config d q Λ, f a w =
        ∑ c₁ : Config d q (Λ \ B), ∑ a : Config d q B, ∑ b : Config d q B, f a (mergeConfig b c₁) := fun f => by
      have h1 : ∀ a : Config d q B, ∑ w : Config d q Λ, f a w =
          ∑ c₁ : Config d q (Λ \ B), ∑ b : Config d q B, f a (mergeConfig b c₁) := fun a => by
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]; rfl
      simp_rw [h1]; exact Finset.sum_comm
    rw [hinner, hinner]
    apply Finset.sum_congr rfl; intro c₁ _
    let Xc : Op d q B := Matrix.of fun b a => X (mergeConfig b c₁) (mergeConfig a c₂)
    let Yc : Op d q B := Matrix.of fun b a => Y (mergeConfig b c₁) (mergeConfig a c₂)
    have hEq := hUr₀_u t ht Xc Yc
    unfold hsInner at hEq
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply] at hEq
    have hL : (∑ a : Config d q B, ∑ b : Config d q B,
        star ((Ur₀ t (Matrix.of fun a' b' => X (mergeConfig a' (fun y => mergeConfig b c₁ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩))
            (mergeConfig b' (fun y => e (a, c₂) ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩))))
          (fun x => mergeConfig b c₁ ⟨x.1, hB x.2⟩) (fun x => e (a, c₂) ⟨x.1, hB x.2⟩)) *
        (Ur₀ t (Matrix.of fun a' b' => Y (mergeConfig a' (fun y => mergeConfig b c₁ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩))
            (mergeConfig b' (fun y => e (a, c₂) ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩))))
          (fun x => mergeConfig b c₁ ⟨x.1, hB x.2⟩) (fun x => e (a, c₂) ⟨x.1, hB x.2⟩)) =
        ∑ a : Config d q B, ∑ b : Config d q B, star ((Ur₀ t Xc) b a) * (Ur₀ t Yc) b a := by
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      have hb : (fun x : B => mergeConfig b c₁ ⟨x.1, hB x.2⟩) = b := by funext x; simp [mergeConfig, x.2]
      have ha : (fun x : B => e (a, c₂) ⟨x.1, hB x.2⟩) = a := by funext x; simp [e, mergeConfig, x.2]
      have hc1 : (fun y : ↥(Λ \ B) => mergeConfig b c₁ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) = c₁ := by
        funext y; simp [mergeConfig, (Finset.mem_sdiff.mp y.2).2]
      have hc2 : (fun y : ↥(Λ \ B) => e (a, c₂) ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) = c₂ := by
        funext y; simp [e, mergeConfig, (Finset.mem_sdiff.mp y.2).2]
      rw [hb, ha, hc1, hc2]
    exact hL.trans hEq
  have hUr_d : ∀ X : Op d q Λ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun u => Ur u X) (Gr t (Ur t X)) (Set.Icc (0 : ℝ) 1) t := by
    intro X t ht
    rw [← hGr_lift t ht]
    have hcoord : ∀ i j : Config d q Λ,
        HasDerivWithinAt (fun u => (Ur u X) i j) ((liftSuperOpT72 hB (Gr₀ t) (Ur t X)) i j) (Set.Icc (0 : ℝ) 1) t := by
      intro i j
      let c₁ : Config d q (Λ \ B) := fun y => i ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩
      let c₂ : Config d q (Λ \ B) := fun y => j ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩
      let slice : Op d q B := Matrix.of fun a b => X (mergeConfig a c₁) (mergeConfig b c₂)
      let evalAB : Op d q B →L[ℂ] ℂ :=
        ({ toFun := fun M => M (fun x => i ⟨x.1, hB x.2⟩) (fun x => j ⟨x.1, hB x.2⟩)
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl } : Op d q B →ₗ[ℂ] ℂ).toContinuousLinearMap
      have hd := (evalAB.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hUr₀_d slice t ht)
      have hslice_Ur : (Matrix.of fun a b => (Ur t X) (mergeConfig a c₁) (mergeConfig b c₂)) = Ur₀ t slice := by
        ext a b
        simp only [Ur, liftSuperOpT72, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
        have ha : (fun x : B => mergeConfig a c₁ ⟨x.1, hB x.2⟩) = a := by funext x; simp [mergeConfig, x.2]
        have hb : (fun x : B => mergeConfig b c₂ ⟨x.1, hB x.2⟩) = b := by funext x; simp [mergeConfig, x.2]
        have hc1 : (fun y : ↥(Λ \ B) => mergeConfig a c₁ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) = c₁ := by
          funext y; simp [mergeConfig, (Finset.mem_sdiff.mp y.2).2]
        have hc2 : (fun y : ↥(Λ \ B) => mergeConfig b c₂ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) = c₂ := by
          funext y; simp [mergeConfig, (Finset.mem_sdiff.mp y.2).2]
        rw [ha, hb, hc1, hc2]
      have hrhs : (liftSuperOpT72 hB (Gr₀ t) (Ur t X)) i j = evalAB (Gr₀ t (Ur₀ t slice)) := by
        change (Gr₀ t (Matrix.of fun a b => (Ur t X) (mergeConfig a c₁) (mergeConfig b c₂))) _ _ = _
        rw [hslice_Ur]; rfl
      rw [hrhs]; exact hd
    let E : Config d q Λ → Config d q Λ → Op d q Λ := fun a b => Matrix.of fun u v => if u = a ∧ v = b then 1 else 0
    have hdecomp : ∀ M : Op d q Λ, M = ∑ i : Config d q Λ, ∑ j : Config d q Λ, M i j • E i j := fun M => by
      ext u v; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E, Matrix.of_apply]
      rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single v]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · intro hm; exact absurd (Finset.mem_univ v) hm
      · intro i _ hi; apply Finset.sum_eq_zero; intro j _; simp [Ne.symm hi]
      · intro hm; exact absurd (Finset.mem_univ u) hm
    have hsum_d : HasDerivWithinAt
        (fun u => ∑ i : Config d q Λ, ∑ j : Config d q Λ, (Ur u X) i j • E i j)
        (∑ i : Config d q Λ, ∑ j : Config d q Λ, (liftSuperOpT72 hB (Gr₀ t) (Ur t X)) i j • E i j)
        (Set.Icc (0 : ℝ) 1) t := by
      apply HasDerivWithinAt.fun_sum; intro i _
      apply HasDerivWithinAt.fun_sum; intro j _
      exact (hcoord i j).smul_const (E i j)
    rw [← hdecomp (liftSuperOpT72 hB (Gr₀ t) (Ur t X))] at hsum_d
    exact hsum_d.congr (fun u _ => hdecomp (Ur u X)) (hdecomp (Ur t X))
  have hUr0 : Ur 0 = LinearMap.id := by
    ext X i j; simp only [Ur, hUr₀_0, liftSuperOpT72, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply, Matrix.of_apply]
    have hmerge : ∀ f : Config d q Λ, mergeConfig (fun x : B => f ⟨x.1, hB x.2⟩)
        (fun y : ↥(Λ \ B) => f ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) = f := fun f => by
      funext k; dsimp only [mergeConfig]; split_ifs <;> rfl
    rw [hmerge i, hmerge j]
  refine ⟨Ur s, hUr_u s hs, ⟨Ur₀ s, liftSuperOpT72_action hB (Ur₀ s)⟩, ?_⟩
  set ε : ℝ := C_g * Real.exp (-c_g * (r : ℝ) ^ θ)
  have hε_nn : 0 ≤ ε := by positivity
  refine superOpHSNorm_le_of_bound _ hε_nn fun X => ?_
  let Δ : ℝ → Op d q Λ := fun t => U t X - Ur t X
  have hΔ0 : Δ 0 = 0 := by simp [Δ, hU0, hUr0]
  have hΔ_bd : ∀ δ : ℝ, 0 < δ → hsNorm (Δ s) ≤ δ + ε * hsNorm X := by
    intro δ hδ
    let φ : ℝ → ℝ := fun t => Real.sqrt ((hsNorm (Δ t)) ^ 2 + δ ^ 2)
    have hφ_d : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt φ
          ((Complex.re (hsInner (Δ t) ((G t - Gr t) (U t X)))) / φ t) (Set.Icc (0 : ℝ) 1) t := by
      intro t ht
      have hΔd : HasDerivWithinAt Δ (G t (U t X) - Gr t (Ur t X)) (Set.Icc (0 : ℝ) 1) t :=
        (hUd X t ht).sub (hUr_d X t ht)
      have hsq_d := hasDerivWithinAt_re_hsInner hΔd hΔd
      have hsq_eq : ∀ u, Complex.re (hsInner (Δ u) (Δ u)) = (hsNorm (Δ u)) ^ 2 := fun u => (hsNorm_sq (Δ u)).symm
      have hsimp_d : Complex.re (hsInner (G t (U t X) - Gr t (Ur t X)) (Δ t)) +
          Complex.re (hsInner (Δ t) (G t (U t X) - Gr t (Ur t X))) =
          2 * Complex.re (hsInner (Δ t) ((G t - Gr t) (U t X))) := by
        have hsym : Complex.re (hsInner (G t (U t X) - Gr t (Ur t X)) (Δ t)) =
            Complex.re (hsInner (Δ t) (G t (U t X) - Gr t (Ur t X))) := by
          unfold hsInner
          have hst : (((Δ t)ᴴ * (G t (U t X) - Gr t (Ur t X)))ᴴ).trace =
              star ((Δ t)ᴴ * (G t (U t X) - Gr t (Ur t X))).trace := by
            simp [Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply]
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hst
          have hre := congrArg Complex.re hst
          simpa [Complex.star_def] using hre
        have hsplit : G t (U t X) - Gr t (Ur t X) = (G t - Gr t) (U t X) + Gr t (Δ t) := by
          dsimp only [Δ]; rw [LinearMap.sub_apply, map_sub]; abel
        have hGr0 : Complex.re (hsInner (Δ t) (Gr t (Δ t))) = 0 := by
          have h1 := hGr_skew t ht (Δ t) (Δ t)
          have h2 : Complex.re (hsInner (Gr t (Δ t)) (Δ t)) = Complex.re (hsInner (Δ t) (Gr t (Δ t))) := by
            unfold hsInner
            have hst : (((Δ t)ᴴ * Gr t (Δ t))ᴴ).trace = star ((Δ t)ᴴ * Gr t (Δ t)).trace := by
              simp [Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply]
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hst
            have hre := congrArg Complex.re hst
            simpa [Complex.star_def] using hre
          have hre := congrArg Complex.re h1
          rw [Complex.neg_re, h2] at hre; linarith
        rw [hsym, hsplit]
        have hadd : Complex.re (hsInner (Δ t) ((G t - Gr t) (U t X) + Gr t (Δ t))) =
            Complex.re (hsInner (Δ t) ((G t - Gr t) (U t X))) + Complex.re (hsInner (Δ t) (Gr t (Δ t))) := by
          unfold hsInner; rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
        rw [hadd, hGr0, add_zero]; ring
      rw [hsimp_d] at hsq_d
      have hsq_d' : HasDerivWithinAt (fun u => (hsNorm (Δ u)) ^ 2 + δ ^ 2)
          (2 * Complex.re (hsInner (Δ t) ((G t - Gr t) (U t X)))) (Set.Icc (0 : ℝ) 1) t := by
        have h1 := hsq_d.congr (fun u _ => (hsq_eq u).symm) (hsq_eq t).symm
        have h2 := h1.fun_add (hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) (δ ^ 2))
        simpa only [add_zero] using h2
      have hpos : (hsNorm (Δ t)) ^ 2 + δ ^ 2 ≠ 0 := by positivity
      have hrt := (hsq_d'.rpow_const (p := (1 / 2 : ℝ)) (Or.inl hpos)).congr
        (fun u _ => Real.sqrt_eq_rpow _) (Real.sqrt_eq_rpow _)
      refine hrt.congr_deriv ?_
      have hpow_neg : ((hsNorm (Δ t)) ^ 2 + δ ^ 2) ^ ((1 / 2 : ℝ) - 1) = (φ t)⁻¹ := by
        rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
          ← Real.sqrt_eq_rpow]
      rw [hpow_neg]
      ring
    have hφ_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖(Complex.re (hsInner (Δ t) ((G t - Gr t) (U t X)))) / φ t‖ ≤ ε * hsNorm X := by
      intro t ht
      have hφ_pos : 0 < φ t := Real.sqrt_pos.mpr (by positivity)
      have hcs : |Complex.re (hsInner (Δ t) ((G t - Gr t) (U t X)))| ≤
          hsNorm (Δ t) * hsNorm ((G t - Gr t) (U t X)) := by
        have h1 : |Complex.re (hsInner (Δ t) ((G t - Gr t) (U t X)))| ≤
            ‖hsInner (Δ t) ((G t - Gr t) (U t X))‖ := Complex.abs_re_le_norm _
        have h2 : ‖hsInner (Δ t) ((G t - Gr t) (U t X))‖ ≤ hsNorm (Δ t) * hsNorm ((G t - Gr t) (U t X)) := by
          let v1 : EuclideanSpace ℂ (Config d q Λ × Config d q Λ) := WithLp.toLp 2 fun p => (Δ t) p.1 p.2
          let v2 : EuclideanSpace ℂ (Config d q Λ × Config d q Λ) := WithLp.toLp 2 fun p => ((G t - Gr t) (U t X)) p.1 p.2
          have hnorm1 : ‖v1‖ = hsNorm (Δ t) := by
            have h : ‖v1‖ ^ 2 = (hsNorm (Δ t)) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, hsNorm_sq_eq_sum_mat]
            nlinarith [norm_nonneg v1, hsNorm_nonneg_mat (Δ t)]
          have hnorm2 : ‖v2‖ = hsNorm ((G t - Gr t) (U t X)) := by
            have h : ‖v2‖ ^ 2 = (hsNorm ((G t - Gr t) (U t X))) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, hsNorm_sq_eq_sum_mat]
            nlinarith [norm_nonneg v2, hsNorm_nonneg_mat ((G t - Gr t) (U t X))]
          have hinn : inner ℂ v1 v2 = hsInner (Δ t) ((G t - Gr t) (U t X)) := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
            unfold hsInner; simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Pi.star_apply]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro j _
            simp [v1, v2, mul_comm]
          rw [← hinn, ← hnorm1, ← hnorm2]
          exact norm_inner_le_norm v1 v2
        exact le_trans h1 h2
      have hGerr : hsNorm ((G t - Gr t) (U t X)) ≤ ε * hsNorm X := by
        calc hsNorm ((G t - Gr t) (U t X))
            ≤ superOpHSNorm (G t - Gr t) * hsNorm (U t X) := hsNorm_apply_le _ _
          _ = superOpHSNorm (G t - Gr t) * hsNorm X := by rw [hsNorm_isDoubledUnitary (hUu t ht)]
          _ ≤ ε * hsNorm X := mul_le_mul_of_nonneg_right (hGr_bd t ht).2 (hsNorm_nonneg_mat X)
      have hΔ_le_φ : hsNorm (Δ t) ≤ φ t := by
        have hsq : (hsNorm (Δ t)) ^ 2 ≤ (φ t) ^ 2 := by
          dsimp only [φ]; rw [Real.sq_sqrt (by positivity)]; linarith [sq_nonneg δ]
        nlinarith [hsNorm_nonneg_mat (Δ t), hφ_pos]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hφ_pos, div_le_iff₀ hφ_pos]
      calc |Complex.re (hsInner (Δ t) ((G t - Gr t) (U t X)))|
          ≤ hsNorm (Δ t) * hsNorm ((G t - Gr t) (U t X)) := hcs
        _ ≤ φ t * (ε * hsNorm X) :=
            mul_le_mul hΔ_le_φ hGerr (hsNorm_nonneg_mat _) hφ_pos.le
        _ = ε * hsNorm X * φ t := by ring
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := φ) (s := Set.Icc (0 : ℝ) 1) (C := ε * hsNorm X)
      hφ_d hφ_bd (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at hmvt
    have hφ0 : φ 0 = δ := by dsimp only [φ]; rw [hΔ0, hsNorm_zero, zero_pow (by norm_num), zero_add, Real.sqrt_sq hδ.le]
    have hΔ_le : hsNorm (Δ s) ≤ φ s := by
      have hsq : (hsNorm (Δ s)) ^ 2 ≤ (φ s) ^ 2 := by
        dsimp only [φ]; rw [Real.sq_sqrt (by positivity)]; linarith [sq_nonneg δ]
      nlinarith [hsNorm_nonneg_mat (Δ s), Real.sqrt_nonneg ((hsNorm (Δ s)) ^ 2 + δ ^ 2)]
    have h1 : φ s - δ ≤ ε * hsNorm X * s := by rw [← hφ0]; exact le_trans (le_abs_self _) hmvt
    have h2 : ε * hsNorm X * s ≤ ε * hsNorm X :=
      mul_le_of_le_one_right (mul_nonneg hε_nn (hsNorm_nonneg_mat X)) hs.2
    linarith
  change hsNorm (Δ s) ≤ ε * hsNorm X
  by_contra hgt
  push Not at hgt
  let δ := (hsNorm (Δ s) - ε * hsNorm X) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have h := hΔ_bd δ hδ
  dsimp only [δ] at h; linarith

end UnitaryODEPath

/-! ### Section 5: `gibbsPurif` Fréchet Derivative, Fourier Filters, and `secondTransportGen` Algebra -/

section SecondTransportAlgebra

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma matExp_continuous : Continuous (matExp : Matrix n n ℂ → Matrix n n ℂ) := by
  letI : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ (Matrix n n ℂ)
  exact NormedSpace.exp_continuous

lemma hasDerivAt_complex_to_real_t72 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {f' : E} {t : ℝ} (hf : HasDerivAt f f' (t : ℂ)) :
    HasDerivAt (fun r : ℝ => f (r : ℂ)) f' t := by
  have h1 := (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t Complex.ofRealCLM.hasDerivAt
  refine h1.congr_deriv ?_
  simp [Complex.ofRealCLM_apply]

lemma hasDerivAt_matExp_smul_real (A : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun r : ℝ => matExp ((r : ℂ) • A)) (matExp ((t : ℂ) • A) * A) t := by
  have hC : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • A))
      (NormedSpace.exp ((t : ℂ) • A) * A) (t : ℂ) :=
    hasDerivAt_exp_smul_const A (t : ℂ)
  exact hasDerivAt_complex_to_real_t72 hC

lemma hasDerivAt_matExp_one_sub_smul_real (A : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun r : ℝ => matExp (((1 - r : ℝ) : ℂ) • A))
      (-(A * matExp (((1 - t : ℝ) : ℂ) • A))) t := by
  have h1 := hasDerivAt_matExp_smul_real A (1 - t)
  have h2 : HasDerivAt (fun r : ℝ => 1 - r) (-1 : ℝ) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have h3 := h1.scomp t h2
  have hcomm : Commute A (((1 - t : ℝ) : ℂ) • A) := by
    change A * (((1 - t : ℝ) : ℂ) • A) = (((1 - t : ℝ) : ℂ) • A) * A
    simp [Matrix.mul_smul, Matrix.smul_mul]
  have hcomm_exp : A * matExp (((1 - t : ℝ) : ℂ) • A) = matExp (((1 - t : ℝ) : ℂ) • A) * A := by
    unfold matExp
    letI : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ (Matrix n n ℂ)
    exact hcomm.exp_right
  refine h3.congr_deriv ?_
  simp only [neg_smul, one_smul, hcomm_exp]

lemma opNorm_matExp_le_exp_opNorm (A : Matrix n n ℂ) :
    opNorm (matExp A) ≤ Real.exp (opNorm A) := by
  unfold matExp opNorm
  have hts : NormedSpace.exp A = ∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • A ^ k := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  rw [hts, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hsumm : Summable (fun k : ℕ => ‖A‖ ^ k / (k.factorial : ℝ)) := by
    simpa [Real.exp_eq_exp_ℝ] using Real.summable_pow_div_factorial ‖A‖
  have hterm_le : ∀ k : ℕ, ‖((k.factorial : ℂ)⁻¹) • A ^ k‖ ≤ ‖A‖ ^ k / (k.factorial : ℝ) := fun k => by
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    calc (k.factorial : ℝ)⁻¹ * ‖A ^ k‖
        ≤ (k.factorial : ℝ)⁻¹ * ‖A‖ ^ k := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          induction k with
          | zero =>
            simp only [pow_zero]
            exact opNorm_le_one_of_isUnitaryMat ⟨by simp, by simp⟩
          | succ m ih =>
            rw [pow_succ, pow_succ]
            exact le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
      _ = ‖A‖ ^ k / (k.factorial : ℝ) := by ring
  have hsumm_norm : Summable (fun k : ℕ => ‖((k.factorial : ℂ)⁻¹) • A ^ k‖) :=
    hsumm.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
  exact (norm_tsum_le_tsum_norm hsumm_norm).trans (hsumm_norm.tsum_le_tsum hterm_le hsumm)

lemma matExp_sub_eq_duhamel_integral (X Y : Matrix n n ℂ) :
    matExp (X + Y) - matExp X =
      ∫ τ in (0 : ℝ)..1,
        matExp ((τ : ℂ) • (X + Y)) * Y * matExp (((1 - τ : ℝ) : ℂ) • X) := by
  let g : ℝ → Matrix n n ℂ := fun τ =>
    matExp ((τ : ℂ) • (X + Y)) * matExp (((1 - τ : ℝ) : ℂ) • X)
  have hg_d : ∀ τ : ℝ, HasDerivAt g
      (matExp ((τ : ℂ) • (X + Y)) * Y * matExp (((1 - τ : ℝ) : ℂ) • X)) τ := fun τ => by
    have h1 := hasDerivAt_matExp_smul_real (X + Y) τ
    have h2 := hasDerivAt_matExp_one_sub_smul_real X τ
    have hm := h1.mul h2
    refine hm.congr_deriv ?_
    simp only [Matrix.mul_neg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  have hcont : Continuous (fun τ : ℝ =>
      matExp ((τ : ℂ) • (X + Y)) * Y * matExp (((1 - τ : ℝ) : ℂ) • X)) := by
    have h1 : Continuous (fun τ : ℝ => matExp ((τ : ℂ) • (X + Y))) :=
      matExp_continuous.comp (Complex.continuous_ofReal.smul continuous_const)
    have h2 : Continuous (fun τ : ℝ => matExp (((1 - τ : ℝ) : ℂ) • X)) :=
      matExp_continuous.comp
        ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul continuous_const)
    exact (h1.mul continuous_const).mul h2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun τ _ => hg_d τ) (hcont.intervalIntegrable 0 1)
  have hg0 : g 0 = matExp X := by
    dsimp only [g]; simp [matExp, NormedSpace.exp_zero]
  have hg1 : g 1 = matExp (X + Y) := by
    dsimp only [g]; simp [matExp, NormedSpace.exp_zero]
  rw [hftc, hg1, hg0]

lemma opNorm_matExp_sub_le (X Y : Matrix n n ℂ) :
    opNorm (matExp (X + Y) - matExp X) ≤
      opNorm Y * Real.exp (2 * opNorm X + opNorm Y) := by
  rw [matExp_sub_eq_duhamel_integral X Y]
  have hbd : ∀ τ ∈ Set.uIoc (0 : ℝ) 1,
      ‖matExp ((τ : ℂ) • (X + Y)) * Y * matExp (((1 - τ : ℝ) : ℂ) • X)‖ ≤
        opNorm Y * Real.exp (2 * opNorm X + opNorm Y) := by
    intro τ hτ
    have hτ' : τ ∈ Set.Ioc (0 : ℝ) 1 := by rwa [Set.uIoc_of_le zero_le_one] at hτ
    have h1 : opNorm (matExp ((τ : ℂ) • (X + Y))) ≤ Real.exp (opNorm X + opNorm Y) := by
      refine le_trans (opNorm_matExp_le_exp_opNorm _) (Real.exp_le_exp.mpr ?_)
      rw [opNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ'.1]
      exact le_trans (mul_le_of_le_one_left (opNorm_nonneg _) hτ'.2) (opNorm_add_le X Y)
    have h2 : opNorm (matExp (((1 - τ : ℝ) : ℂ) • X)) ≤ Real.exp (opNorm X) := by
      refine le_trans (opNorm_matExp_le_exp_opNorm _) (Real.exp_le_exp.mpr ?_)
      rw [opNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hτ'.2])]
      exact mul_le_of_le_one_left (opNorm_nonneg _) (by linarith [hτ'.1])
    calc opNorm (matExp ((τ : ℂ) • (X + Y)) * Y * matExp (((1 - τ : ℝ) : ℂ) • X))
        ≤ (opNorm (matExp ((τ : ℂ) • (X + Y))) * opNorm Y) *
            opNorm (matExp (((1 - τ : ℝ) : ℂ) • X)) :=
          le_trans (opNorm_mul_le _ _) (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _))
      _ ≤ (Real.exp (opNorm X + opNorm Y) * opNorm Y) * Real.exp (opNorm X) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (opNorm_nonneg Y)) h2
            (opNorm_nonneg _) (mul_nonneg (Real.exp_pos _).le (opNorm_nonneg Y))
      _ = opNorm Y * (Real.exp (opNorm X + opNorm Y) * Real.exp (opNorm X)) := by ring
      _ = opNorm Y * Real.exp (2 * opNorm X + opNorm Y) := by
          rw [← Real.exp_add]; congr 2; ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  change ‖∫ τ in (0 : ℝ)..1, _‖ ≤ _
  simpa [sub_zero, abs_of_pos zero_lt_one] using hint

/-- Exact Duhamel Fréchet derivative of `s ↦ matExp (A + s • B)` at any `s₀ : ℝ`. -/
theorem hasDerivAt_matExp_add_smul (A B : Matrix n n ℂ) (s₀ : ℝ) :
    let M := A + (s₀ : ℂ) • B
    HasDerivAt (fun s : ℝ => matExp (A + (s : ℂ) • B))
      (∫ τ in (0 : ℝ)..1, matExp ((τ : ℂ) • M) * B * matExp (((1 - τ : ℝ) : ℂ) • M)) s₀ := by
  intro M
  let L := ∫ τ in (0 : ℝ)..1, matExp ((τ : ℂ) • M) * B * matExp (((1 - τ : ℝ) : ℂ) • M)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K : ℝ := (opNorm B) ^ 2 * Real.exp (3 * opNorm M + opNorm B) + 1
  have hK_pos : 0 < K := by positivity
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min 1 (ε / K), lt_min zero_lt_one (div_pos hε hK_pos), ?_⟩
  intro h hh hne
  have hne0 : h ≠ 0 := by simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using hne
  rw [Real.dist_eq, sub_zero] at hh
  have hh1 : |h| ≤ 1 := le_of_lt (lt_of_lt_of_le hh (min_le_left _ _))
  have hhε : |h| < ε / K := lt_of_lt_of_le hh (min_le_right _ _)
  have hadd : A + ((s₀ + h : ℝ) : ℂ) • B = M + (h : ℂ) • B := by
    dsimp only [M]; rw [Complex.ofReal_add, add_smul, add_assoc]
  have hdiff : matExp (A + ((s₀ + h : ℝ) : ℂ) • B) - matExp (A + (s₀ : ℂ) • B) =
      (h : ℂ) • ∫ τ in (0 : ℝ)..1,
        matExp ((τ : ℂ) • (M + (h : ℂ) • B)) * B * matExp (((1 - τ : ℝ) : ℂ) • M) := by
    rw [hadd, matExp_sub_eq_duhamel_integral M ((h : ℂ) • B)]
    rw [← intervalIntegral.integral_smul]
    congr 1; funext τ
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  have hslope : h⁻¹ • (matExp (A + ((s₀ + h : ℝ) : ℂ) • B) - matExp (A + (s₀ : ℂ) • B)) =
      ∫ τ in (0 : ℝ)..1,
        matExp ((τ : ℂ) • (M + (h : ℂ) • B)) * B * matExp (((1 - τ : ℝ) : ℂ) • M) := by
    rw [hdiff]
    have hsm : (h : ℂ) • (∫ τ in (0 : ℝ)..1,
        matExp ((τ : ℂ) • (M + (h : ℂ) • B)) * B * matExp (((1 - τ : ℝ) : ℂ) • M)) =
        h • (∫ τ in (0 : ℝ)..1,
        matExp ((τ : ℂ) • (M + (h : ℂ) • B)) * B * matExp (((1 - τ : ℝ) : ℂ) • M)) := rfl
    rw [hsm, smul_smul, inv_mul_cancel₀ hne0, one_smul]
  rw [dist_eq_norm, hslope]
  have hcont1 : Continuous (fun τ : ℝ =>
      matExp ((τ : ℂ) • (M + (h : ℂ) • B)) * B * matExp (((1 - τ : ℝ) : ℂ) • M)) := by
    have h1 : Continuous (fun τ : ℝ => matExp ((τ : ℂ) • (M + (h : ℂ) • B))) :=
      matExp_continuous.comp (Complex.continuous_ofReal.smul continuous_const)
    have h2 : Continuous (fun τ : ℝ => matExp (((1 - τ : ℝ) : ℂ) • M)) :=
      matExp_continuous.comp
        ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul continuous_const)
    exact (h1.mul continuous_const).mul h2
  have hcont2 : Continuous (fun τ : ℝ =>
      matExp ((τ : ℂ) • M) * B * matExp (((1 - τ : ℝ) : ℂ) • M)) := by
    have h1 : Continuous (fun τ : ℝ => matExp ((τ : ℂ) • M)) :=
      matExp_continuous.comp (Complex.continuous_ofReal.smul continuous_const)
    have h2 : Continuous (fun τ : ℝ => matExp (((1 - τ : ℝ) : ℂ) • M)) :=
      matExp_continuous.comp
        ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul continuous_const)
    exact (h1.mul continuous_const).mul h2
  rw [← intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 1) (hcont2.intervalIntegrable 0 1)]
  have hbd : ∀ τ ∈ Set.uIoc (0 : ℝ) 1,
      ‖matExp ((τ : ℂ) • (M + (h : ℂ) • B)) * B * matExp (((1 - τ : ℝ) : ℂ) • M) -
        matExp ((τ : ℂ) • M) * B * matExp (((1 - τ : ℝ) : ℂ) • M)‖ ≤
        |h| * ((opNorm B) ^ 2 * Real.exp (3 * opNorm M + opNorm B)) := by
    intro τ hτ
    have hτ' : τ ∈ Set.Ioc (0 : ℝ) 1 := by rwa [Set.uIoc_of_le zero_le_one] at hτ
    have hfac : matExp ((τ : ℂ) • (M + (h : ℂ) • B)) * B * matExp (((1 - τ : ℝ) : ℂ) • M) -
        matExp ((τ : ℂ) • M) * B * matExp (((1 - τ : ℝ) : ℂ) • M) =
        (matExp ((τ : ℂ) • M + ((τ * h : ℝ) : ℂ) • B) - matExp ((τ : ℂ) • M)) *
          B * matExp (((1 - τ : ℝ) : ℂ) • M) := by
      have harg : (τ : ℂ) • (M + (h : ℂ) • B) = (τ : ℂ) • M + ((τ * h : ℝ) : ℂ) • B := by
        rw [smul_add, smul_smul, Complex.ofReal_mul]
      rw [harg, Matrix.sub_mul, Matrix.sub_mul]
    rw [hfac]
    have hdiff_le : opNorm (matExp ((τ : ℂ) • M + ((τ * h : ℝ) : ℂ) • B) - matExp ((τ : ℂ) • M)) ≤
        |h| * opNorm B * Real.exp (2 * opNorm M + opNorm B) := by
      refine le_trans (opNorm_matExp_sub_le _ _) ?_
      have hY : opNorm (((τ * h : ℝ) : ℂ) • B) ≤ |h| * opNorm B := by
        rw [opNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hτ'.1]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg h) hτ'.2) (opNorm_nonneg B)
      have hY1 : opNorm (((τ * h : ℝ) : ℂ) • B) ≤ opNorm B :=
        le_trans hY (mul_le_of_le_one_left (opNorm_nonneg B) hh1)
      have hX : opNorm ((τ : ℂ) • M) ≤ opNorm M := by
        rw [opNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ'.1]
        exact mul_le_of_le_one_left (opNorm_nonneg M) hτ'.2
      exact mul_le_mul hY (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (mul_nonneg (abs_nonneg h) (opNorm_nonneg B))
    have hE2 : opNorm (matExp (((1 - τ : ℝ) : ℂ) • M)) ≤ Real.exp (opNorm M) := by
      refine le_trans (opNorm_matExp_le_exp_opNorm _) (Real.exp_le_exp.mpr ?_)
      rw [opNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hτ'.2])]
      exact mul_le_of_le_one_left (opNorm_nonneg M) (by linarith [hτ'.1])
    calc opNorm ((matExp ((τ : ℂ) • M + ((τ * h : ℝ) : ℂ) • B) - matExp ((τ : ℂ) • M)) *
            B * matExp (((1 - τ : ℝ) : ℂ) • M))
        ≤ (opNorm (matExp ((τ : ℂ) • M + ((τ * h : ℝ) : ℂ) • B) - matExp ((τ : ℂ) • M)) *
            opNorm B) * opNorm (matExp (((1 - τ : ℝ) : ℂ) • M)) :=
          le_trans (opNorm_mul_le _ _) (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _))
      _ ≤ ((|h| * opNorm B * Real.exp (2 * opNorm M + opNorm B)) * opNorm B) * Real.exp (opNorm M) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hdiff_le (opNorm_nonneg B)) hE2
            (opNorm_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg h) (opNorm_nonneg B)) (Real.exp_pos _).le) (opNorm_nonneg B))
      _ = |h| * ((opNorm B) ^ 2 * (Real.exp (2 * opNorm M + opNorm B) * Real.exp (opNorm M))) := by ring
      _ = |h| * ((opNorm B) ^ 2 * Real.exp (3 * opNorm M + opNorm B)) := by
          rw [← Real.exp_add]; congr 3; ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  simp only [sub_zero, abs_of_pos zero_lt_one, mul_one] at hint
  have hlt : |h| * K < ε := (lt_div_iff₀ hK_pos).mp hhε
  have hleK : |h| * ((opNorm B) ^ 2 * Real.exp (3 * opNorm M + opNorm B)) ≤ |h| * K := by
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg h)
    dsimp only [K]; linarith
  exact lt_of_le_of_lt (le_trans hint hleK) hlt

/-- Scalar integral `∫_0^1 exp(-(τ u + (1 - τ) v) / 2) dτ = exp(-(u + v) / 4) * ckgSinhc ((u - v) / 4)`. -/
lemma integral_exp_convex_comb (u v : ℝ) :
    ∫ τ in (0 : ℝ)..1, Real.exp (-(τ * u + (1 - τ) * v) / 2) =
      Real.exp (-(u + v) / 4) * ckgSinhc ((u - v) / 4) := by
  by_cases huv : u = v
  · subst huv
    have hconst : (fun τ : ℝ => Real.exp (-(τ * u + (1 - τ) * u) / 2)) =
        fun _ => Real.exp (-u / 2) := by funext τ; congr 1; ring
    rw [hconst, intervalIntegral.integral_const, smul_eq_mul]
    have h0 : (u - u) / 4 = 0 := by ring
    rw [h0, ckgSinhc_zero]
    have h1 : -(u + u) / 4 = -u / 2 := by ring
    rw [h1]; ring
  · let a : ℝ := -(u - v) / 2
    have ha : a ≠ 0 := by dsimp only [a]; intro h; apply huv; linarith
    let F : ℝ → ℝ := fun τ => a⁻¹ * Real.exp (-(τ * u + (1 - τ) * v) / 2)
    have hF_d : ∀ τ : ℝ, HasDerivAt F (Real.exp (-(τ * u + (1 - τ) * v) / 2)) τ := fun τ => by
      have hlin : HasDerivAt (fun r : ℝ => -(r * u + (1 - r) * v) / 2) a τ := by
        have heq : (fun r : ℝ => -(r * u + (1 - r) * v) / 2) = fun r => a * r + (-v / 2) := by
          funext r; dsimp only [a]; ring
        rw [heq]
        have h1 := ((hasDerivAt_id τ).const_mul a).add_const (-v / 2)
        simpa only [id_eq, mul_one] using h1
      have hexp := hlin.exp
      have hmul := hexp.const_mul a⁻¹
      refine hmul.congr_deriv ?_
      field_simp [ha]
    have hcont : Continuous (fun τ : ℝ => Real.exp (-(τ * u + (1 - τ) * v) / 2)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hF_d τ) (hcont.intervalIntegrable 0 1)]
    dsimp only [F]
    have hF1 : -(1 * u + (1 - 1) * v) / 2 = -u / 2 := by ring
    have hF0 : -(0 * u + (1 - 0) * v) / 2 = -v / 2 := by ring
    rw [hF1, hF0]
    have htan := ckg_noncommuting_tangent huv
    have hne : u - v ≠ 0 := sub_ne_zero.mpr huv
    have hrew : a⁻¹ * Real.exp (-u / 2) - a⁻¹ * Real.exp (-v / 2) =
        (-2 : ℝ) * ((Real.exp (-u / 2) - Real.exp (-v / 2)) / (u - v)) := by
      dsimp only [a]; field_simp [hne]; ring
    rw [hrew, ← htan]; ring

private lemma toEig_adFunc {D : Matrix n n ℂ} (hD : D.IsHermitian) (g : ℝ → ℝ) (A : Matrix n n ℂ) :
    toEig hD (adFunc D g A) =
      Matrix.of fun i j => (g (hD.eigenvalues i - hD.eigenvalues j) : ℂ) * toEig hD A i j := by
  unfold adFunc
  simp only [hD, ↓reduceDIte]
  exact toEig_fromEig hD _

/-- Exact eigenbasis derivative of `s ↦ gibbsPurif (D₀ + s • V)` for Hermitian `D₀, V`. -/
theorem hasDerivAt_gibbsPurif_linear [Nonempty n] {D₀ V : Matrix n n ℂ}
    (hD₀ : D₀.IsHermitian) (hV : V.IsHermitian) (s₀ : ℝ) :
    let D (s : ℝ) := D₀ + (s : ℂ) • V
    let Ds := D s₀
    have hDs : Ds.IsHermitian := hD₀.add (by
      change ((s₀ : ℂ) • V)ᴴ = (s₀ : ℂ) • V
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hV.eq])
    let Zs := Complex.re (matExp (-Ds)).trace
    let X := V - (gibbsState Ds * V).trace • (1 : Matrix n n ℂ)
    let Ω' := fromEig hDs (Matrix.of fun i j =>
      (-(1 / 2 : ℝ) * (Real.sqrt Zs)⁻¹ *
        Real.exp (-(hDs.eigenvalues i + hDs.eigenvalues j) / 4) *
        ckgSinhc ((hDs.eigenvalues i - hDs.eigenvalues j) / 4) : ℂ) *
      toEig hDs X i j)
    HasDerivAt (fun s : ℝ => gibbsPurif (D s)) Ω' s₀ := by
  intro D Ds hDs Zs X Ω'
  have hD_herm : ∀ s : ℝ, (D s).IsHermitian := fun s =>
    hD₀.add (by
      change ((s : ℂ) • V)ᴴ = (s : ℂ) • V
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hV.eq])
  let trReCLM : Matrix n n ℂ →L[ℝ] ℝ :=
    ({ toFun := fun M => Complex.re M.trace
       map_add' := fun A B => by rw [Matrix.trace_add, Complex.add_re]
       map_smul' := fun r A => by
         change Complex.re (((r : ℂ) • A).trace) = r * Complex.re A.trace
         rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
           zero_mul, sub_zero] } : Matrix n n ℂ →ₗ[ℝ] ℝ).toContinuousLinearMap
  have hneg_eq : ∀ s : ℝ, -(D s) = (-D₀) + (s : ℂ) • (-V) := fun s => by
    dsimp only [D]; rw [neg_add, smul_neg]
  have hEneg_d : HasDerivAt (fun s : ℝ => matExp (-(D s)))
      (∫ τ in (0 : ℝ)..1, matExp ((τ : ℂ) • (-Ds)) * (-V) * matExp (((1 - τ : ℝ) : ℂ) • (-Ds))) s₀ := by
    have h1 := hasDerivAt_matExp_add_smul (-D₀) (-V) s₀
    have hM : -D₀ + (s₀ : ℂ) • (-V) = -Ds := (hneg_eq s₀).symm
    rw [hM] at h1
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => congrArg matExp (hneg_eq s))
  have hZ_d_raw := trReCLM.hasFDerivAt.comp_hasDerivAt s₀ hEneg_d
  have hZ_pos : 0 < Zs := by
    obtain ⟨Z, hZpos, hZeq, _⟩ := gibbsState_eq_cfc hDs
    dsimp only [Zs]; rw [hZeq, Complex.ofReal_re]; exact hZpos
  have hZ_eq_C : (matExp (-Ds)).trace = (Zs : ℂ) := by
    obtain ⟨Z, _, hZeq, _⟩ := gibbsState_eq_cfc hDs
    have hre : Zs = Z := by dsimp only [Zs]; rw [hZeq, Complex.ofReal_re]
    rw [hZeq, hre]
  have htr_σV_real : ((gibbsState Ds * V).trace).im = 0 := by
    have hst : ((gibbsState Ds * V)ᴴ).trace = star (gibbsState Ds * V).trace := by
      simp [Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply]
    rw [Matrix.conjTranspose_mul, hV.eq, (gibbsState_posDef hDs).isHermitian.eq,
      Matrix.trace_mul_comm] at hst
    have him := congrArg Complex.im hst
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  have htr_σV_eq : (gibbsState Ds * V).trace = (Complex.re (gibbsState Ds * V).trace : ℂ) := by
    apply Complex.ext <;> simp [htr_σV_real]
  have hZ_deriv_val : trReCLM (∫ τ in (0 : ℝ)..1,
      matExp ((τ : ℂ) • (-Ds)) * (-V) * matExp (((1 - τ : ℝ) : ℂ) • (-Ds))) =
      -(Zs * Complex.re (gibbsState Ds * V).trace) := by
    have hcont : Continuous (fun τ : ℝ =>
        matExp ((τ : ℂ) • (-Ds)) * (-V) * matExp (((1 - τ : ℝ) : ℂ) • (-Ds))) := by
      have h1 : Continuous (fun τ : ℝ => matExp ((τ : ℂ) • (-Ds))) :=
        matExp_continuous.comp (Complex.continuous_ofReal.smul continuous_const)
      have h2 : Continuous (fun τ : ℝ => matExp (((1 - τ : ℝ) : ℂ) • (-Ds))) :=
        matExp_continuous.comp
          ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul continuous_const)
      exact (h1.mul continuous_const).mul h2
    rw [← trReCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 1)]
    have hpt : ∀ τ : ℝ, trReCLM (matExp ((τ : ℂ) • (-Ds)) * (-V) * matExp (((1 - τ : ℝ) : ℂ) • (-Ds))) =
        -(Zs * Complex.re (gibbsState Ds * V).trace) := fun τ => by
      change Complex.re (matExp ((τ : ℂ) • (-Ds)) * (-V) * matExp (((1 - τ : ℝ) : ℂ) • (-Ds))).trace = _
      have hcyc : (matExp ((τ : ℂ) • (-Ds)) * (-V) * matExp (((1 - τ : ℝ) : ℂ) • (-Ds))).trace =
          -(matExp (-Ds) * V).trace := by
        rw [Matrix.trace_mul_cycle]
        have hcomm : Commute (((1 - τ : ℝ) : ℂ) • (-Ds)) ((τ : ℂ) • (-Ds)) := by
          change _ * _ = _ * _
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
        have hmul : matExp (((1 - τ : ℝ) : ℂ) • (-Ds)) * matExp ((τ : ℂ) • (-Ds)) = matExp (-Ds) := by
          unfold matExp
          letI : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ (Matrix n n ℂ)
          rw [← NormedSpace.exp_add_of_commute (𝔸 := Matrix n n ℂ) hcomm, ← add_smul]
          have h1 : ((1 - τ : ℝ) : ℂ) + (τ : ℂ) = 1 := by push_cast; ring
          rw [h1, one_smul]
        rw [hmul, Matrix.mul_neg, Matrix.trace_neg]
      rw [hcyc, Complex.neg_re]
      have hσ_mul : matExp (-Ds) * V = (Zs : ℂ) • (gibbsState Ds * V) := by
        unfold gibbsState
        rw [hZ_eq_C, Matrix.smul_mul, smul_smul,
          mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hZ_pos.ne'), one_smul]
      rw [hσ_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    simp_rw [hpt]
    simp [intervalIntegral.integral_const]
  have hZ_d : HasDerivAt (fun s : ℝ => Complex.re (matExp (-(D s))).trace)
      (-(Zs * Complex.re (gibbsState Ds * V).trace)) s₀ := by
    rw [hZ_deriv_val] at hZ_d_raw
    exact hZ_d_raw
  have hZinv_d : HasDerivAt (fun s : ℝ => (((Real.sqrt (Complex.re (matExp (-(D s))).trace))⁻¹ : ℝ) : ℂ))
      ((((1 / 2 : ℝ) * (Real.sqrt Zs)⁻¹ * Complex.re (gibbsState Ds * V).trace : ℝ) : ℂ)) s₀ := by
    have hrpow := hZ_d.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hZ_pos.ne')
    have heq_f : ∀ s : ℝ, (Complex.re (matExp (-(D s))).trace) ^ (-(1 / 2 : ℝ)) =
        (Real.sqrt (Complex.re (matExp (-(D s))).trace))⁻¹ := fun s => by
      have hZs_nn : 0 ≤ Complex.re (matExp (-(D s))).trace := by
        obtain ⟨Z, hZpos, hZeq, _⟩ := gibbsState_eq_cfc (hD_herm s)
        rw [hZeq, Complex.ofReal_re]; exact hZpos.le
      rw [Real.rpow_neg hZs_nn, ← Real.sqrt_eq_rpow]
    have hrpow' := hrpow.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => (heq_f s).symm)
    have hval : -(Zs * Complex.re (gibbsState Ds * V).trace) * -(1 / 2 : ℝ) * Zs ^ (-(1 / 2 : ℝ) - 1) =
        (1 / 2 : ℝ) * (Real.sqrt Zs)⁻¹ * Complex.re (gibbsState Ds * V).trace := by
      have hpow : Zs ^ (-(1 / 2 : ℝ) - 1) * Zs = (Real.sqrt Zs)⁻¹ := by
        have h1 : Zs = Zs ^ (1 : ℝ) := (Real.rpow_one Zs).symm
        conv_lhs => rhs; rw [h1]
        rw [← Real.rpow_add hZ_pos, show -(1 / 2 : ℝ) - 1 + 1 = -(1 / 2 : ℝ) by ring,
          Real.rpow_neg hZ_pos.le, ← Real.sqrt_eq_rpow]
      calc -(Zs * Complex.re (gibbsState Ds * V).trace) * -(1 / 2 : ℝ) * Zs ^ (-(1 / 2 : ℝ) - 1)
          = (1 / 2 : ℝ) * (Zs ^ (-(1 / 2 : ℝ) - 1) * Zs) * Complex.re (gibbsState Ds * V).trace := by ring
        _ = (1 / 2 : ℝ) * (Real.sqrt Zs)⁻¹ * Complex.re (gibbsState Ds * V).trace := by rw [hpow]
    exact (hrpow'.congr_deriv hval).ofReal_comp
  have hhalf_eq : ∀ s : ℝ, -(1 / 2 : ℂ) • D s = (-(1 / 2 : ℂ) • D₀) + (s : ℂ) • (-(1 / 2 : ℂ) • V) := fun s => by
    dsimp only [D]; rw [smul_add, smul_comm]
  have hEhalf_d : HasDerivAt (fun s : ℝ => matExp (-(1 / 2 : ℂ) • D s))
      (∫ τ in (0 : ℝ)..1,
        matExp ((τ : ℂ) • (-(1 / 2 : ℂ) • Ds)) * (-(1 / 2 : ℂ) • V) *
          matExp (((1 - τ : ℝ) : ℂ) • (-(1 / 2 : ℂ) • Ds))) s₀ := by
    have h1 := hasDerivAt_matExp_add_smul (-(1 / 2 : ℂ) • D₀) (-(1 / 2 : ℂ) • V) s₀
    have hM : -(1 / 2 : ℂ) • D₀ + (s₀ : ℂ) • (-(1 / 2 : ℂ) • V) = -(1 / 2 : ℂ) • Ds := (hhalf_eq s₀).symm
    rw [hM] at h1
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => congrArg matExp (hhalf_eq s))
  have hprod_d := hZinv_d.smul hEhalf_d
  have hcongr_Ω : ∀ s : ℝ, gibbsPurif (D s) =
      (((Real.sqrt (Complex.re (matExp (-(D s))).trace))⁻¹ : ℝ) : ℂ) • matExp (-(1 / 2 : ℂ) • D s) := fun s => by
    simpa [Complex.ofReal_inv] using gibbsPurif_eq_smul_matExp (hD_herm s)
  have hΩ_d := hprod_d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => hcongr_Ω s)
  refine hΩ_d.congr_deriv ?_
  have hcontX : Continuous (fun τ : ℝ =>
      matExp ((τ : ℂ) • (-(1 / 2 : ℂ) • Ds)) * X * matExp (((1 - τ : ℝ) : ℂ) • (-(1 / 2 : ℂ) • Ds))) := by
    have h1 : Continuous (fun τ : ℝ => matExp ((τ : ℂ) • (-(1 / 2 : ℂ) • Ds))) :=
      matExp_continuous.comp (Complex.continuous_ofReal.smul continuous_const)
    have h2 : Continuous (fun τ : ℝ => matExp (((1 - τ : ℝ) : ℂ) • (-(1 / 2 : ℂ) • Ds))) :=
      matExp_continuous.comp
        ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul continuous_const)
    exact (h1.mul continuous_const).mul h2
  have hcontV : Continuous (fun τ : ℝ =>
      matExp ((τ : ℂ) • (-(1 / 2 : ℂ) • Ds)) * V * matExp (((1 - τ : ℝ) : ℂ) • (-(1 / 2 : ℂ) • Ds))) := by
    have h1 : Continuous (fun τ : ℝ => matExp ((τ : ℂ) • (-(1 / 2 : ℂ) • Ds))) :=
      matExp_continuous.comp (Complex.continuous_ofReal.smul continuous_const)
    have h2 : Continuous (fun τ : ℝ => matExp (((1 - τ : ℝ) : ℂ) • (-(1 / 2 : ℂ) • Ds))) :=
      matExp_continuous.comp
        ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul continuous_const)
    exact (h1.mul continuous_const).mul h2
  have h1_int : ∫ τ in (0 : ℝ)..1,
      matExp ((τ : ℂ) • (-(1 / 2 : ℂ) • Ds)) * (1 : Matrix n n ℂ) *
        matExp (((1 - τ : ℝ) : ℂ) • (-(1 / 2 : ℂ) • Ds)) = matExp (-(1 / 2 : ℂ) • Ds) := by
    have hpt : ∀ τ : ℝ, matExp ((τ : ℂ) • (-(1 / 2 : ℂ) • Ds)) * (1 : Matrix n n ℂ) *
        matExp (((1 - τ : ℝ) : ℂ) • (-(1 / 2 : ℂ) • Ds)) = matExp (-(1 / 2 : ℂ) • Ds) := fun τ => by
      rw [Matrix.mul_one]
      have hcomm : Commute ((τ : ℂ) • (-(1 / 2 : ℂ) • Ds)) (((1 - τ : ℝ) : ℂ) • (-(1 / 2 : ℂ) • Ds)) := by
        change _ * _ = _ * _
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
      unfold matExp
      letI : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ (Matrix n n ℂ)
      rw [← NormedSpace.exp_add_of_commute (𝔸 := Matrix n n ℂ) hcomm, ← add_smul]
      have h1 : (τ : ℂ) + ((1 - τ : ℝ) : ℂ) = 1 := by push_cast; ring
      rw [h1, one_smul]
    simp_rw [hpt]
    simp [intervalIntegral.integral_const]
  have hcombine :
      (((Real.sqrt Zs)⁻¹ : ℝ) : ℂ) •
        (∫ τ in (0 : ℝ)..1,
          matExp ((τ : ℂ) • (-(1 / 2 : ℂ) • Ds)) * (-(1 / 2 : ℂ) • V) *
            matExp (((1 - τ : ℝ) : ℂ) • (-(1 / 2 : ℂ) • Ds))) +
      (((1 / 2 : ℝ) * (Real.sqrt Zs)⁻¹ * Complex.re (gibbsState Ds * V).trace : ℝ) : ℂ) •
          matExp (-(1 / 2 : ℂ) • Ds) =
      (-(1 / 2 : ℂ) * (((Real.sqrt Zs)⁻¹ : ℝ) : ℂ)) •
        ∫ τ in (0 : ℝ)..1,
          matExp ((τ : ℂ) • (-(1 / 2 : ℂ) • Ds)) * X *
            matExp (((1 - τ : ℝ) : ℂ) • (-(1 / 2 : ℂ) • Ds)) := by
    have hV_pull : ∫ τ in (0 : ℝ)..1,
        matExp ((τ : ℂ) • (-(1 / 2 : ℂ) • Ds)) * (-(1 / 2 : ℂ) • V) *
          matExp (((1 - τ : ℝ) : ℂ) • (-(1 / 2 : ℂ) • Ds)) =
        (-(1 / 2 : ℂ)) • ∫ τ in (0 : ℝ)..1,
          matExp ((τ : ℂ) • (-(1 / 2 : ℂ) • Ds)) * V *
            matExp (((1 - τ : ℝ) : ℂ) • (-(1 / 2 : ℂ) • Ds)) := by
      rw [← intervalIntegral.integral_smul]
      congr 1; funext τ; simp only [Matrix.mul_smul, Matrix.smul_mul]
    have hX_split : ∫ τ in (0 : ℝ)..1,
        matExp ((τ : ℂ) • (-(1 / 2 : ℂ) • Ds)) * X *
          matExp (((1 - τ : ℝ) : ℂ) • (-(1 / 2 : ℂ) • Ds)) =
        (∫ τ in (0 : ℝ)..1,
          matExp ((τ : ℂ) • (-(1 / 2 : ℂ) • Ds)) * V *
            matExp (((1 - τ : ℝ) : ℂ) • (-(1 / 2 : ℂ) • Ds))) -
        (gibbsState Ds * V).trace • matExp (-(1 / 2 : ℂ) • Ds) := by
      rw [← h1_int, ← intervalIntegral.integral_smul]
      have hcont1 : Continuous (fun τ : ℝ =>
          (gibbsState Ds * V).trace • (matExp ((τ : ℂ) • (-(1 / 2 : ℂ) • Ds)) * (1 : Matrix n n ℂ) *
            matExp (((1 - τ : ℝ) : ℂ) • (-(1 / 2 : ℂ) • Ds)))) := by
        have h1 : Continuous (fun τ : ℝ => matExp ((τ : ℂ) • (-(1 / 2 : ℂ) • Ds))) :=
          matExp_continuous.comp (Complex.continuous_ofReal.smul continuous_const)
        have h2 : Continuous (fun τ : ℝ => matExp (((1 - τ : ℝ) : ℂ) • (-(1 / 2 : ℂ) • Ds))) :=
          matExp_continuous.comp
            ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul continuous_const)
        exact ((h1.mul continuous_const).mul h2).const_smul (gibbsState Ds * V).trace
      rw [← intervalIntegral.integral_sub (hcontV.intervalIntegrable 0 1) (hcont1.intervalIntegrable 0 1)]
      congr 1; funext τ
      dsimp only [X]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hV_pull, hX_split, smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 1
    · congr 1; ring
    · congr 1
      rw [htr_σV_eq]
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
        Complex.ofReal_re]
      ring
  change (((Real.sqrt Zs)⁻¹ : ℝ) : ℂ) • (∫ τ in (0 : ℝ)..1, _) +
    (((1 / 2 : ℝ) * (Real.sqrt Zs)⁻¹ * Complex.re (gibbsState Ds * V).trace : ℝ) : ℂ) •
      matExp (-(1 / 2 : ℂ) • Ds) = Ω'
  rw [hcombine]
  apply (fromEig_toEig hDs _).symm.trans
  dsimp only [Ω']
  congr 1
  ext i j
  let U : Matrix n n ℂ := hDs.eigenvectorUnitary
  let evalIJ : Matrix n n ℂ →L[ℂ] ℂ :=
    ({ toFun := fun M => (Uᴴ * M * U) i j
       map_add' := fun A B => by simp [Matrix.mul_add, Matrix.add_mul]
       map_smul' := fun c A => by simp } : Matrix n n ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap
  change evalIJ ((-(1 / 2 : ℂ) * (((Real.sqrt Zs)⁻¹ : ℝ) : ℂ)) • ∫ τ in (0 : ℝ)..1, _) = _
  rw [map_smul, smul_eq_mul, ← evalIJ.intervalIntegral_comp_comm (hcontX.intervalIntegrable 0 1)]
  have hpt : ∀ τ : ℝ,
      evalIJ (matExp ((τ : ℂ) • (-(1 / 2 : ℂ) • Ds)) * X *
        matExp (((1 - τ : ℝ) : ℂ) • (-(1 / 2 : ℂ) • Ds))) =
      ((Real.exp (-(τ * hDs.eigenvalues i + (1 - τ) * hDs.eigenvalues j) / 2) : ℝ) : ℂ) *
        toEig hDs X i j := fun τ => by
    have h1 : matExp ((τ : ℂ) • (-(1 / 2 : ℂ) • Ds)) =
        fromEig hDs (Matrix.diagonal fun k =>
          Complex.exp (((-(τ * hDs.eigenvalues k) / 2 : ℝ) : ℂ))) := by
      rw [smul_smul, matExp_smul_eq_fromEig hDs]
      congr 2; funext k; congr 1; push_cast; ring
    have h2 : matExp (((1 - τ : ℝ) : ℂ) • (-(1 / 2 : ℂ) • Ds)) =
        fromEig hDs (Matrix.diagonal fun k =>
          Complex.exp (((-((1 - τ) * hDs.eigenvalues k) / 2 : ℝ) : ℂ))) := by
      rw [smul_smul, matExp_smul_eq_fromEig hDs]
      congr 2; funext k; congr 1; push_cast; ring
    change toEig hDs (matExp ((τ : ℂ) • (-(1 / 2 : ℂ) • Ds)) * X *
      matExp (((1 - τ : ℝ) : ℂ) • (-(1 / 2 : ℂ) • Ds))) i j = _
    rw [toEig_mul, toEig_mul, h1, h2, toEig_fromEig, toEig_fromEig]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [mul_assoc, mul_comm (toEig hDs X i j), ← mul_assoc, ← Complex.exp_add,
      ← Complex.ofReal_add, ← Complex.ofReal_exp]
    congr 2; ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    integral_exp_convex_comb]
  simp only [Matrix.of_apply]
  push_cast; ring

/-! #### Spectral multipliers `gEffFn`, `wFn`, `sechFn` and real-time Fourier representations -/

/-- Even spectral multiplier `g_eff(a) = tanh(a/4) / (a/4)` with `g_eff(0) = 1`. -/
noncomputable def gEffFn (a : ℝ) : ℝ :=
  if a = 0 then 1 else Real.tanh (a / 4) / (a / 4)

/-- Odd spectral multiplier `w(a) = -(1/4) (1 - sech(a/4)) / (a/4)` with `w(0) = 0`. -/
noncomputable def wFn (a : ℝ) : ℝ :=
  -(1 / 4 : ℝ) * (if a = 0 then 0 else (1 - (Real.cosh (a / 4))⁻¹) / (a / 4))

/-- Even spectral multiplier `sech(a/4)`. -/
noncomputable def sechFn (a : ℝ) : ℝ :=
  (Real.cosh (a / 4))⁻¹

lemma gEffFn_zero : gEffFn 0 = 1 := by simp [gEffFn]

lemma wFn_zero : wFn 0 = 0 := by simp [wFn]

lemma gEffFn_neg (a : ℝ) : gEffFn (-a) = gEffFn a := by
  unfold gEffFn
  by_cases ha : a = 0
  · subst ha; simp
  · have hna : -a ≠ 0 := neg_ne_zero.mpr ha
    rw [ite_eq_right_iff.mpr (fun h => absurd h hna), ite_eq_right_iff.mpr (fun h => absurd h ha),
      neg_div, Real.tanh_neg, neg_div_neg_eq]

lemma wFn_neg (a : ℝ) : wFn (-a) = -wFn a := by
  unfold wFn
  by_cases ha : a = 0
  · subst ha; simp
  · have hna : -a ≠ 0 := neg_ne_zero.mpr ha
    rw [ite_eq_right_iff.mpr (fun h => absurd h hna), ite_eq_right_iff.mpr (fun h => absurd h ha),
      neg_div, Real.cosh_neg]
    ring

lemma sechFn_neg (a : ℝ) : sechFn (-a) = sechFn a := by
  unfold sechFn; rw [neg_div, Real.cosh_neg]

/-- Exact §7.2 scalar algebraic identity:
`2 sinh(a/4) wFn(a) - (1/2) gEffFn(a) = -(1/2) ckgSinhc(a/4)`. -/
theorem second_transport_scalar_identity (a : ℝ) :
    2 * Real.sinh (a / 4) * wFn a - (1 / 2 : ℝ) * gEffFn a =
      -(1 / 2 : ℝ) * ckgSinhc (a / 4) := by
  by_cases ha : a = 0
  · subst ha; simp [gEffFn, wFn, ckgSinhc]
  · have hx : a / 4 ≠ 0 := div_ne_zero ha (by norm_num)
    have hch : Real.cosh (a / 4) ≠ 0 := (Real.cosh_pos _).ne'
    unfold gEffFn wFn ckgSinhc
    simp only [ha, hx, ↓reduceIte, Real.tanh_eq_sinh_div_cosh]
    field_simp [hx, hch]
    ring

lemma adFunc_isHermitian_of_even {D A : Matrix n n ℂ} (hD : D.IsHermitian)
    (hA : A.IsHermitian) {f : ℝ → ℝ} (hf : ∀ a, f (-a) = f a) :
    (adFunc D f A).IsHermitian := by
  change (adFunc D f A)ᴴ = adFunc D f A
  apply (fromEig_toEig hD _).symm.trans
  conv_rhs => rw [← fromEig_toEig hD (adFunc D f A)]
  congr 1
  have hL : toEig hD (adFunc D f A)ᴴ =
      (Matrix.of fun i j => (f (hD.eigenvalues i - hD.eigenvalues j) : ℂ) * toEig hD A i j)ᴴ := by
    rw [toEig_conjTranspose, toEig_adFunc hD]
  rw [hL, toEig_adFunc hD]
  ext i j
  change star ((f (hD.eigenvalues j - hD.eigenvalues i) : ℂ) * toEig hD A j i) =
    (f (hD.eigenvalues i - hD.eigenvalues j) : ℂ) * toEig hD A i j
  rw [star_mul', Complex.star_def, Complex.conj_ofReal]
  have hneg : hD.eigenvalues j - hD.eigenvalues i = -(hD.eigenvalues i - hD.eigenvalues j) := by ring
  rw [hneg, hf]
  have hB : star (toEig hD A j i) = toEig hD A i j :=
    congrFun (congrFun (toEig_hermitian hD hA).eq i) j
  rw [← Complex.star_def, hB, mul_comm]

lemma adFunc_skewHermitian_of_odd {D A : Matrix n n ℂ} (hD : D.IsHermitian)
    (hA : A.IsHermitian) {f : ℝ → ℝ} (hf : ∀ a, f (-a) = -f a) :
    (adFunc D f A)ᴴ = -adFunc D f A := by
  apply (fromEig_toEig hD _).symm.trans
  rw [← fromEig_toEig hD (-adFunc D f A)]
  congr 1
  have hto_neg : toEig hD (-adFunc D f A) = -toEig hD (adFunc D f A) := by unfold toEig; simp
  have hL : toEig hD (adFunc D f A)ᴴ =
      (Matrix.of fun i j => (f (hD.eigenvalues i - hD.eigenvalues j) : ℂ) * toEig hD A i j)ᴴ := by
    rw [toEig_conjTranspose, toEig_adFunc hD]
  rw [hL, hto_neg, toEig_adFunc hD]
  ext i j
  change star ((f (hD.eigenvalues j - hD.eigenvalues i) : ℂ) * toEig hD A j i) =
    -((f (hD.eigenvalues i - hD.eigenvalues j) : ℂ) * toEig hD A i j)
  rw [star_mul', Complex.star_def, Complex.conj_ofReal]
  have hneg : hD.eigenvalues j - hD.eigenvalues i = -(hD.eigenvalues i - hD.eigenvalues j) := by ring
  rw [hneg, hf, Complex.ofReal_neg]
  have hB : star (toEig hD A j i) = toEig hD A i j :=
    congrFun (congrFun (toEig_hermitian hD hA).eq i) j
  rw [← Complex.star_def, hB]; ring

lemma trace_gibbsState_mul_adFunc {D A : Matrix n n ℂ} [Nonempty n] (hD : D.IsHermitian)
    (f : ℝ → ℝ) :
    (gibbsState D * adFunc D f A).trace = (f 0 : ℂ) * (gibbsState D * A).trace := by
  obtain ⟨Z, _, _, hσ⟩ := gibbsState_eq_cfc hD
  have hσ_eig : gibbsState D =
      fromEig hD (Matrix.diagonal fun i => ((Z⁻¹ * Real.exp (-hD.eigenvalues i) : ℝ) : ℂ)) := by
    have h := cfc_gibbsState_eq_fromEig hD Z hσ id continuous_id.continuousOn
    simpa [cfc_id' ℝ (gibbsState D)] using h
  rw [← trace_toEig hD (gibbsState D * adFunc D f A), ← trace_toEig hD (gibbsState D * A),
    toEig_mul, toEig_mul, hσ_eig, toEig_fromEig, toEig_adFunc hD]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.of_apply,
    sub_self, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; ring

lemma cosh_two_pi_ge_exp (v : ℝ) :
    (1 / 2 : ℝ) * Real.exp (2 * Real.pi * |v|) ≤ Real.cosh (2 * Real.pi * v) := by
  rw [Real.cosh_eq]
  rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hv]; linarith [Real.exp_pos (-(2 * Real.pi * v))]
  · rw [abs_of_nonpos hv]
    have h1 : 2 * Real.pi * -v = -(2 * Real.pi * v) := by ring
    rw [h1]; linarith [Real.exp_pos (2 * Real.pi * v)]

lemma integrable_inv_cosh_two_pi :
    MeasureTheory.Integrable (fun v : ℝ => (Real.cosh (2 * Real.pi * v))⁻¹) := by
  have h1 : MeasureTheory.Integrable (fun v : ℝ => 2 * Real.exp (-(2 * Real.pi) * |v|)) := by
    have hpos : MeasureTheory.IntegrableOn (fun v : ℝ => 2 * Real.exp (-(2 * Real.pi) * v)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) 0).const_mul 2
    have hneg : MeasureTheory.IntegrableOn (fun v : ℝ => 2 * Real.exp (2 * Real.pi * v)) (Set.Iic 0) :=
      (integrableOn_exp_mul_Iic (by linarith [Real.pi_pos]) 0).const_mul 2
    have hunion : (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 := (Set.Iic_union_Ioi).symm
    rw [← MeasureTheory.integrableOn_univ, hunion]
    apply MeasureTheory.IntegrableOn.union
    · refine hneg.congr_fun (fun v hv => ?_) measurableSet_Iic
      rw [abs_of_nonpos hv]; ring_nf
    · refine hpos.congr_fun (fun v hv => ?_) measurableSet_Ioi
      rw [abs_of_pos hv]
  have hcont : Continuous (fun v : ℝ => (Real.cosh (2 * Real.pi * v))⁻¹) :=
    (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).inv₀
      (fun v => (Real.cosh_pos _).ne')
  refine h1.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
  have hge := cosh_two_pi_ge_exp v
  have hinv := inv_anti₀ (by positivity) hge
  have heq : ((1 / 2 : ℝ) * Real.exp (2 * Real.pi * |v|))⁻¹ = 2 * Real.exp (-(2 * Real.pi) * |v|) := by
    rw [mul_inv, inv_div, div_one, ← Real.exp_neg]; congr 2; ring
  rwa [heq] at hinv

lemma integrableOn_mul_inv_cosh_two_pi :
    MeasureTheory.IntegrableOn (fun v : ℝ => v * (Real.cosh (2 * Real.pi * v))⁻¹) (Set.Ioi (0 : ℝ)) := by
  have hdom : MeasureTheory.IntegrableOn (fun v : ℝ => 2 * Real.exp (-Real.pi * v)) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) 0).const_mul 2
  have hcont : Continuous (fun v : ℝ => v * (Real.cosh (2 * Real.pi * v))⁻¹) :=
    continuous_id.mul ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).inv₀
      (fun v => (Real.cosh_pos _).ne'))
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with v hv
  have hv0 : 0 < v := hv
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos hv0 (inv_pos.mpr (Real.cosh_pos _)))]
  have hge := cosh_two_pi_ge_exp v
  rw [abs_of_pos hv0] at hge
  have hinv : (Real.cosh (2 * Real.pi * v))⁻¹ ≤ 2 * Real.exp (-(2 * Real.pi) * v) := by
    have h1 := inv_anti₀ (by positivity) hge
    have heq : ((1 / 2 : ℝ) * Real.exp (2 * Real.pi * v))⁻¹ = 2 * Real.exp (-(2 * Real.pi) * v) := by
      rw [mul_inv, inv_div, div_one, ← Real.exp_neg]; congr 2; ring
    rwa [heq] at h1
  have hv_le : v ≤ Real.exp (Real.pi * v) := by
    have h1 := Real.add_one_le_exp (Real.pi * v)
    have hpi : (1 : ℝ) ≤ Real.pi := le_of_lt (lt_trans (by norm_num) Real.pi_gt_three)
    nlinarith
  calc v * (Real.cosh (2 * Real.pi * v))⁻¹
      ≤ Real.exp (Real.pi * v) * (2 * Real.exp (-(2 * Real.pi) * v)) :=
        mul_le_mul hv_le hinv (inv_nonneg.mpr (Real.cosh_pos _).le) (Real.exp_pos _).le
    _ = 2 * (Real.exp (Real.pi * v) * Real.exp (-(2 * Real.pi) * v)) := by ring
    _ = 2 * Real.exp (-Real.pi * v) := by rw [← Real.exp_add]; congr 2; ring

lemma integrableOn_mul_inv_sinh_two_pi :
    MeasureTheory.IntegrableOn (fun t : ℝ => t * (Real.sinh (2 * Real.pi * t))⁻¹) (Set.Ioi (0 : ℝ)) := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ht; by_cases h1 : t ≤ 1
      · exact Or.inl ⟨ht, h1⟩
      · exact Or.inr (lt_of_not_ge h1)
    · rintro (⟨h1, _⟩ | h1) <;> linarith
  have hcont_on : ContinuousOn (fun t : ℝ => t * (Real.sinh (2 * Real.pi * t))⁻¹) (Set.Ioi (0 : ℝ)) := by
    refine continuousOn_id.mul (ContinuousOn.inv₀ (by fun_prop) fun t ht => ?_)
    exact (lt_of_lt_of_le (mul_pos Real.pi_pos ht) (sinh_two_pi_ge_linear ht.le)).ne'
  rw [hunion]
  apply MeasureTheory.IntegrableOn.union
  · have hdom : MeasureTheory.IntegrableOn (fun _ : ℝ => Real.pi⁻¹) (Set.Ioc (0 : ℝ) 1) :=
      MeasureTheory.integrableOn_const (by simp)
    refine hdom.mono' ((hcont_on.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    have hsh := lt_of_lt_of_le (mul_pos Real.pi_pos ht.1) (sinh_two_pi_ge_linear ht.1.le)
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos ht.1 (inv_pos.mpr hsh))]
    have hinv := inv_anti₀ (mul_pos Real.pi_pos ht.1) (sinh_two_pi_ge_linear ht.1.le)
    calc t * (Real.sinh (2 * Real.pi * t))⁻¹
        ≤ t * (Real.pi * t)⁻¹ := mul_le_mul_of_nonneg_left hinv ht.1.le
      _ = Real.pi⁻¹ := by field_simp [Real.pi_pos.ne', ht.1.ne']
  · have hdom : MeasureTheory.IntegrableOn (fun t : ℝ => 4 * Real.exp (-Real.pi * t)) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) 1).const_mul 4
    refine hdom.mono' ((hcont_on.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 ≤ t := (Set.mem_Ioi.mp ht).le
    have hsh := lt_of_lt_of_le (by positivity) (sinh_two_pi_ge_exp ht1)
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (by linarith) (inv_pos.mpr hsh))]
    have hinv : (Real.sinh (2 * Real.pi * t))⁻¹ ≤ 4 * Real.exp (-(2 * Real.pi) * t) := by
      have h1 := inv_anti₀ (by positivity) (sinh_two_pi_ge_exp ht1)
      have heq : ((1 / 4 : ℝ) * Real.exp (2 * Real.pi * t))⁻¹ = 4 * Real.exp (-(2 * Real.pi) * t) := by
        rw [mul_inv, inv_div, div_one, ← Real.exp_neg]; congr 2; ring
      rwa [heq] at h1
    have ht_le : t ≤ Real.exp (Real.pi * t) := by
      have h1 := Real.add_one_le_exp (Real.pi * t)
      have hpi : (1 : ℝ) ≤ Real.pi := le_of_lt (lt_trans (by norm_num) Real.pi_gt_three)
      nlinarith
    calc t * (Real.sinh (2 * Real.pi * t))⁻¹
        ≤ Real.exp (Real.pi * t) * (4 * Real.exp (-(2 * Real.pi) * t)) :=
          mul_le_mul ht_le hinv (inv_nonneg.mpr hsh.le) (Real.exp_pos _).le
      _ = 4 * Real.exp (-Real.pi * t) := by rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Exact real-time integral representation of `sech(ad_D / 4)(A)` from `FA.sech_fourier_integral`. -/
theorem adFunc_sech_eq_integral (FA : ClassicalFourierInputs)
    {D : Matrix n n ℂ} (hD : D.IsHermitian) (A : Matrix n n ℂ) :
    adFunc D sechFn A =
      (2 : ℂ) • ∫ v : ℝ, (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) •
        alphaConj D (Complex.I * (v : ℂ)) A := by
  have hint : MeasureTheory.Integrable (fun v : ℝ =>
      (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) • alphaConj D (Complex.I * (v : ℂ)) A) := by
    have hcont : Continuous (fun v : ℝ =>
        (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) • alphaConj D (Complex.I * (v : ℂ)) A) := by
      have h1 : Continuous (fun v : ℝ => (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).inv₀
          (fun v => (Real.cosh_pos _).ne'))
      exact h1.smul (continuous_alphaConj_imag D A)
    refine (integrable_inv_cosh_two_pi.mul_const (opNorm A)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
    exact mul_le_mul_of_nonneg_left (opNorm_alphaConj_imag_le hD v A) (inv_nonneg.mpr (Real.cosh_pos _).le)
  let U : Matrix n n ℂ := hD.eigenvectorUnitary
  apply (fromEig_toEig hD _).symm.trans
  rw [← fromEig_toEig hD ((2 : ℂ) • _)]
  congr 1
  ext i j
  let evalIJ : Matrix n n ℂ →L[ℂ] ℂ :=
    ({ toFun := fun M => (Uᴴ * M * U) i j
       map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
       map_smul' := fun c X => by simp } : Matrix n n ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap
  have hlhs : toEig hD (adFunc D sechFn A) i j =
      (sechFn (hD.eigenvalues i - hD.eigenvalues j) : ℂ) * toEig hD A i j := by
    rw [toEig_adFunc hD]; rfl
  change toEig hD (adFunc D sechFn A) i j = evalIJ ((2 : ℂ) • ∫ v : ℝ, _)
  rw [hlhs, map_smul, smul_eq_mul, ← evalIJ.integral_comp_comm hint]
  set a : ℝ := hD.eigenvalues i - hD.eigenvalues j
  have hpt : ∀ v : ℝ, evalIJ ((((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) •
      alphaConj D (Complex.I * (v : ℂ)) A) =
      (((Real.cosh (2 * Real.pi * v))⁻¹ * Real.cos (a * v) : ℝ) : ℂ) * toEig hD A i j +
      (Complex.I * (((Real.cosh (2 * Real.pi * v))⁻¹ * Real.sin (a * v) : ℝ) : ℂ)) * toEig hD A i j := by
    intro v
    have ha1 : evalIJ (alphaConj D (Complex.I * (v : ℂ)) A) =
        Complex.exp (Complex.I * (v : ℂ) * (a : ℂ)) * toEig hD A i j := by
      change toEig hD (alphaConj D (Complex.I * (v : ℂ)) A) i j = _
      rw [alphaConj_eq_alphaOp hD]; unfold alphaOp; rw [toEig_fromEig hD]; rfl
    rw [map_smul, smul_eq_mul, ha1]
    have hexp : Complex.exp (Complex.I * (v : ℂ) * (a : ℂ)) =
        (Real.cos (a * v) : ℂ) + Complex.I * (Real.sin (a * v) : ℂ) := by
      rw [show Complex.I * (v : ℂ) * (a : ℂ) = ((a * v : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
    rw [hexp]; push_cast; ring
  simp_rw [hpt]
  have hint_cos : MeasureTheory.Integrable (fun v : ℝ => (Real.cosh (2 * Real.pi * v))⁻¹ * Real.cos (a * v)) := by
    refine integrable_inv_cosh_two_pi.mono' (by fun_prop) (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
    exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.cosh_pos _).le) (Real.abs_cos_le_one _)
  have hint_sin : MeasureTheory.Integrable (fun v : ℝ => (Real.cosh (2 * Real.pi * v))⁻¹ * Real.sin (a * v)) := by
    refine integrable_inv_cosh_two_pi.mono' (by fun_prop) (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
    exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.cosh_pos _).le) (Real.abs_sin_le_one _)
  have hsin_zero : ∫ v : ℝ, (Real.cosh (2 * Real.pi * v))⁻¹ * Real.sin (a * v) = 0 := by
    have hneg := MeasureTheory.integral_neg_eq_self
      (fun v : ℝ => (Real.cosh (2 * Real.pi * v))⁻¹ * Real.sin (a * v)) MeasureTheory.volume
    have hodd : (fun v : ℝ => (Real.cosh (2 * Real.pi * (-v)))⁻¹ * Real.sin (a * (-v))) =
        fun v => -((Real.cosh (2 * Real.pi * v))⁻¹ * Real.sin (a * v)) := by
      funext v; rw [mul_neg, mul_neg, Real.cosh_neg, Real.sin_neg, mul_neg]
    rw [hodd, MeasureTheory.integral_neg] at hneg
    linarith
  have hI1 : MeasureTheory.Integrable (fun v : ℝ =>
      (((Real.cosh (2 * Real.pi * v))⁻¹ * Real.cos (a * v) : ℝ) : ℂ) * toEig hD A i j) :=
    hint_cos.ofReal.mul_const _
  have hI2 : MeasureTheory.Integrable (fun v : ℝ =>
      (Complex.I * (((Real.cosh (2 * Real.pi * v))⁻¹ * Real.sin (a * v) : ℝ) : ℂ)) * toEig hD A i j) :=
    (hint_sin.ofReal.const_mul Complex.I).mul_const _
  rw [MeasureTheory.integral_add hI1 hI2, MeasureTheory.integral_mul_const,
    MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul]
  have hofC : (∫ v : ℝ, (((Real.cosh (2 * Real.pi * v))⁻¹ * Real.cos (a * v) : ℝ) : ℂ)) =
      ((∫ v : ℝ, (Real.cosh (2 * Real.pi * v))⁻¹ * Real.cos (a * v) : ℝ) : ℂ) := integral_ofReal
  have hofS : (∫ v : ℝ, (((Real.cosh (2 * Real.pi * v))⁻¹ * Real.sin (a * v) : ℝ) : ℂ)) =
      ((∫ v : ℝ, (Real.cosh (2 * Real.pi * v))⁻¹ * Real.sin (a * v) : ℝ) : ℂ) := integral_ofReal
  rw [hofC, hofS, hsin_zero, Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
  unfold sechFn
  rw [FA.sech_fourier_integral a]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]; ring

lemma opNorm_adFunc_sech_le (FA : ClassicalFourierInputs)
    {D : Matrix n n ℂ} (hD : D.IsHermitian) (A : Matrix n n ℂ) :
    opNorm (adFunc D sechFn A) ≤ opNorm A := by
  rw [adFunc_sech_eq_integral FA hD A, opNorm_smul]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2]
  have hnorm : opNorm (∫ v : ℝ, (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) •
      alphaConj D (Complex.I * (v : ℂ)) A) ≤
      ∫ v : ℝ, (Real.cosh (2 * Real.pi * v))⁻¹ * opNorm A := by
    refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) ?_
    refine MeasureTheory.integral_mono ?_ (integrable_inv_cosh_two_pi.mul_const _) fun v => ?_
    · have hcont : Continuous (fun v : ℝ =>
          ‖(((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) • alphaConj D (Complex.I * (v : ℂ)) A‖) := by
        have h1 : Continuous (fun v : ℝ => (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).inv₀
            (fun v => (Real.cosh_pos _).ne'))
        exact (h1.smul (continuous_alphaConj_imag D A)).norm
      refine (integrable_inv_cosh_two_pi.mul_const (opNorm A)).mono' hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_smul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
      exact mul_le_mul_of_nonneg_left (opNorm_alphaConj_imag_le hD v A) (inv_nonneg.mpr (Real.cosh_pos _).le)
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
      exact mul_le_mul_of_nonneg_left (opNorm_alphaConj_imag_le hD v A) (inv_nonneg.mpr (Real.cosh_pos _).le)
  have hval : 2 * ∫ v : ℝ, (Real.cosh (2 * Real.pi * v))⁻¹ = 1 := by
    have h0 := FA.sech_fourier_integral 0
    simp only [zero_div, Real.cosh_zero, inv_one, zero_mul, Real.cos_zero, mul_one] at h0
    exact h0.symm
  calc 2 * opNorm (∫ v : ℝ, _)
      ≤ 2 * ∫ v : ℝ, (Real.cosh (2 * Real.pi * v))⁻¹ * opNorm A := mul_le_mul_of_nonneg_left hnorm zero_le_two
    _ = (2 * ∫ v : ℝ, (Real.cosh (2 * Real.pi * v))⁻¹) * opNorm A := by
        rw [MeasureTheory.integral_mul_const]; ring
    _ = opNorm A := by rw [hval, one_mul]

/-- Exact value `16 * ∫_{t > 0} t / sinh(2πt) dt = 1` obtained by taking `a → 0` in `FA.tanh_fourier_integral`. -/
lemma sixteen_integral_t_div_sinh_eq_one (FA : ClassicalFourierInputs) :
    16 * ∫ t in Set.Ioi (0 : ℝ), t * (Real.sinh (2 * Real.pi * t))⁻¹ = 1 := by
  let F : ℝ → ℝ → ℝ := fun a t => (Real.sin (a * t) / a) * (Real.sinh (2 * Real.pi * t))⁻¹
  have hlim : Filter.Tendsto (fun a : ℝ => ∫ t in Set.Ioi (0 : ℝ), F a t)
      (nhdsWithin 0 ({0}ᶜ)) (nhds (∫ t in Set.Ioi (0 : ℝ), t * (Real.sinh (2 * Real.pi * t))⁻¹)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun t => t * (Real.sinh (2 * Real.pi * t))⁻¹) ?_ ?_ integrableOn_mul_inv_sinh_two_pi ?_
    · refine Filter.Eventually.of_forall fun a => ?_
      have hcont : ContinuousOn (F a) (Set.Ioi (0 : ℝ)) := by
        refine (Continuous.continuousOn (by fun_prop)).mul (ContinuousOn.inv₀ (by fun_prop) fun t ht => ?_)
        exact (lt_of_lt_of_le (mul_pos Real.pi_pos ht) (sinh_two_pi_ge_linear ht.le)).ne'
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · refine Filter.Eventually.of_forall fun a => ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      have hsh := lt_of_lt_of_le (mul_pos Real.pi_pos ht) (sinh_two_pi_ge_linear ht.le)
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (inv_pos.mpr hsh)]
      by_cases ha : a = 0
      · subst ha; simp; exact mul_nonneg (le_of_lt ht) (inv_nonneg.mpr hsh.le)
      · have hsin : |Real.sin (a * t)| / |a| ≤ t := by
          rw [div_le_iff₀ (abs_pos.mpr ha)]
          calc |Real.sin (a * t)| ≤ |a * t| := Real.abs_sin_le_abs
            _ = |a| * t := by rw [abs_mul, abs_of_pos ht]
            _ = t * |a| := by ring
        exact mul_le_mul_of_nonneg_right hsin (inv_nonneg.mpr hsh.le)
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      have hsin_d : HasDerivAt (fun a : ℝ => Real.sin (a * t)) t 0 := by
        have h1 := (Real.hasDerivAt_sin (0 * t)).comp 0 ((hasDerivAt_id (0 : ℝ)).mul_const t)
        simpa [Function.comp_def] using h1
      have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hsin_d
      have hslope' : Filter.Tendsto (fun a : ℝ => Real.sin (a * t) / a) (nhdsWithin 0 ({0}ᶜ)) (nhds t) := by
        refine hslope.congr' (Filter.Eventually.of_forall fun a => ?_)
        simp [smul_eq_mul, div_eq_inv_mul]
      exact hslope'.mul_const _
  have h16 : Filter.Tendsto (fun a : ℝ => 16 * ∫ t in Set.Ioi (0 : ℝ), F a t)
      (nhdsWithin 0 ({0}ᶜ)) (nhds (16 * ∫ t in Set.Ioi (0 : ℝ), t * (Real.sinh (2 * Real.pi * t))⁻¹)) :=
    hlim.const_mul 16
  have heq : ∀ a ∈ ({0}ᶜ : Set ℝ), Real.tanh (a / 4) / (a / 4) = 16 * ∫ t in Set.Ioi (0 : ℝ), F a t := by
    intro a ha
    have ha0 : a ≠ 0 := by simpa using ha
    have hF_pull : ∫ t in Set.Ioi (0 : ℝ), F a t =
        a⁻¹ * ∫ t in Set.Ioi (0 : ℝ), Real.sin (a * t) / Real.sinh (2 * Real.pi * t) := by
      rw [← MeasureTheory.integral_const_mul]
      congr 1; funext t; dsimp only [F]; ring
    rw [hF_pull, FA.tanh_fourier_integral a]
    generalize (∫ t in Set.Ioi (0 : ℝ), Real.sin (a * t) / Real.sinh (2 * Real.pi * t)) = J_int
    field_simp [ha0]; ring
  have htanh_d : HasDerivAt (fun a : ℝ => Real.tanh (a / 4)) (1 / 4 : ℝ) 0 := by
    have h1 : HasDerivAt Real.tanh 1 (0 / 4 : ℝ) := by
      have hs := Real.hasDerivAt_sinh 0
      have hc := Real.hasDerivAt_cosh 0
      have hdiv := hs.div hc (by simp)
      have h0 : HasDerivAt Real.tanh 1 0 :=
        (hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => Real.tanh_eq_sinh_div_cosh x)).congr_deriv (by simp)
      simpa using h0
    have h2 : HasDerivAt (fun a : ℝ => a / 4) (1 / 4 : ℝ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).div_const 4
    have h3 := h1.comp 0 h2
    simpa [Function.comp_def] using h3
  have htanh_lim : Filter.Tendsto (fun a : ℝ => Real.tanh (a / 4) / (a / 4))
      (nhdsWithin 0 ({0}ᶜ)) (nhds 1) := by
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp htanh_d
    have hmul := hslope.const_mul 4
    simp only [mul_one_div_cancel (by norm_num : (4 : ℝ) ≠ 0)] at hmul
    refine hmul.congr' (Filter.Eventually.of_forall fun a => ?_)
    simp only [zero_add, zero_div, Real.tanh_zero, sub_zero, smul_eq_mul]
    ring
  have h16' : Filter.Tendsto (fun a : ℝ => 16 * ∫ t in Set.Ioi (0 : ℝ), F a t)
      (nhdsWithin 0 ({0}ᶜ)) (nhds 1) :=
    htanh_lim.congr' (eventually_nhdsWithin_of_forall heq)
  have hne : Filter.NeBot (nhdsWithin (0 : ℝ) ({0}ᶜ)) := by
    rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
    intro ε hε
    exact ⟨ε / 2, by simp; linarith, by rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by linarith)]; linarith⟩
  exact tendsto_nhds_unique h16 h16'

/-- Exact real-time integral representation of `gEffFn(ad_D)(A)` from `FA.tanh_fourier_integral`. -/
theorem adFunc_gEff_eq_integral (FA : ClassicalFourierInputs)
    {D : Matrix n n ℂ} (hD : D.IsHermitian) (A : Matrix n n ℂ) :
    adFunc D gEffFn A =
      (8 : ℂ) • ∫ t in Set.Ioi (0 : ℝ),
        (((Real.sinh (2 * Real.pi * t))⁻¹ : ℝ) : ℂ) •
          ∫ u in (-t)..t, alphaConj D (Complex.I * (u : ℂ)) A := by
  have hint : MeasureTheory.IntegrableOn (fun t : ℝ =>
      (((Real.sinh (2 * Real.pi * t))⁻¹ : ℝ) : ℂ) •
        ∫ u in (-t)..t, alphaConj D (Complex.I * (u : ℂ)) A) (Set.Ioi (0 : ℝ)) := by
    have hcont_inner : Continuous (fun t : ℝ => ∫ u in (-t)..t, alphaConj D (Complex.I * (u : ℂ)) A) := by
      have h0 : Continuous (fun t : ℝ => ∫ u in (0 : ℝ)..t, alphaConj D (Complex.I * (u : ℂ)) A) :=
        continuous_iff_continuousAt.mpr fun t =>
          (intervalIntegral.integral_hasDerivAt_right
            ((continuous_alphaConj_imag D A).intervalIntegrable 0 t)
            ((continuous_alphaConj_imag D A).stronglyMeasurableAtFilter MeasureTheory.volume (nhds t))
            (continuous_alphaConj_imag D A).continuousAt).continuousAt
      have heq : (fun t : ℝ => ∫ u in (-t)..t, alphaConj D (Complex.I * (u : ℂ)) A) =
          fun t => (∫ u in (0 : ℝ)..t, alphaConj D (Complex.I * (u : ℂ)) A) -
            (∫ u in (0 : ℝ)..(-t), alphaConj D (Complex.I * (u : ℂ)) A) := by
        funext t
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          ((continuous_alphaConj_imag D A).intervalIntegrable (μ := MeasureTheory.volume) (-t) 0)
          ((continuous_alphaConj_imag D A).intervalIntegrable (μ := MeasureTheory.volume) 0 t)
        rw [intervalIntegral.integral_symm 0 (-t)] at h1
        rw [sub_eq_add_neg, add_comm]
        exact h1.symm
      rw [heq]
      exact h0.sub (h0.comp continuous_neg)
    have hcont : ContinuousOn (fun t : ℝ =>
        (((Real.sinh (2 * Real.pi * t))⁻¹ : ℝ) : ℂ) •
          ∫ u in (-t)..t, alphaConj D (Complex.I * (u : ℂ)) A) (Set.Ioi (0 : ℝ)) := by
      have h1 : ContinuousOn (fun t : ℝ => (((Real.sinh (2 * Real.pi * t))⁻¹ : ℝ) : ℂ)) (Set.Ioi 0) :=
        Complex.continuous_ofReal.continuousOn.comp
          (ContinuousOn.inv₀ (by fun_prop) fun t ht =>
            (lt_of_lt_of_le (mul_pos Real.pi_pos ht) (sinh_two_pi_ge_linear (le_of_lt ht))).ne')
          (fun _ _ => Set.mem_univ _)
      exact h1.smul hcont_inner.continuousOn
    refine (integrableOn_mul_inv_sinh_two_pi.mul_const (2 * opNorm A)).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hsh := lt_of_lt_of_le (mul_pos Real.pi_pos ht0) (sinh_two_pi_ge_linear ht0.le)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsh)]
    have hinner : ‖∫ u in (-t)..t, alphaConj D (Complex.I * (u : ℂ)) A‖ ≤ 2 * t * opNorm A := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -t) (b := t)
        (C := opNorm A) (fun u _ => opNorm_alphaConj_imag_le hD u A)
      have habs : |t - -t| = 2 * t := by rw [show t - -t = 2 * t by ring, abs_of_pos (by linarith)]
      rw [habs] at h1; linarith
    calc (Real.sinh (2 * Real.pi * t))⁻¹ * ‖∫ u in (-t)..t, alphaConj D (Complex.I * (u : ℂ)) A‖
        ≤ (Real.sinh (2 * Real.pi * t))⁻¹ * (2 * t * opNorm A) :=
          mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr hsh.le)
      _ = t * (Real.sinh (2 * Real.pi * t))⁻¹ * (2 * opNorm A) := by ring
  let U : Matrix n n ℂ := hD.eigenvectorUnitary
  apply (fromEig_toEig hD _).symm.trans
  rw [← fromEig_toEig hD ((8 : ℂ) • _)]
  congr 1
  ext i j
  let evalIJ : Matrix n n ℂ →L[ℂ] ℂ :=
    ({ toFun := fun M => (Uᴴ * M * U) i j
       map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
       map_smul' := fun c X => by simp } : Matrix n n ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap
  have hlhs : toEig hD (adFunc D gEffFn A) i j =
      (gEffFn (hD.eigenvalues i - hD.eigenvalues j) : ℂ) * toEig hD A i j := by
    rw [toEig_adFunc hD]; rfl
  change toEig hD (adFunc D gEffFn A) i j = evalIJ ((8 : ℂ) • ∫ t in Set.Ioi (0 : ℝ), _)
  rw [hlhs, map_smul, smul_eq_mul, ← evalIJ.integral_comp_comm hint]
  set a : ℝ := hD.eigenvalues i - hD.eigenvalues j
  have hinner_eval : ∀ t : ℝ,
      evalIJ (∫ u in (-t)..t, alphaConj D (Complex.I * (u : ℂ)) A) =
      ((if a = 0 then 2 * t else 2 * Real.sin (a * t) / a : ℝ) : ℂ) * toEig hD A i j := fun t => by
    rw [← evalIJ.intervalIntegral_comp_comm ((continuous_alphaConj_imag D A).intervalIntegrable (-t) t)]
    have hpt : ∀ u : ℝ, evalIJ (alphaConj D (Complex.I * (u : ℂ)) A) =
        Complex.exp (Complex.I * (u : ℂ) * (a : ℂ)) * toEig hD A i j := fun u => by
      change toEig hD (alphaConj D (Complex.I * (u : ℂ)) A) i j = _
      rw [alphaConj_eq_alphaOp hD]; unfold alphaOp; rw [toEig_fromEig hD]; rfl
    simp_rw [hpt]
    rw [intervalIntegral.integral_mul_const]
    congr 1
    by_cases ha : a = 0
    · rw [ha]; simp [intervalIntegral.integral_const]; push_cast; ring
    · rw [ite_eq_right_iff.mpr (fun h => absurd h ha)]
      have hia : Complex.I * (a : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ha)
      let F : ℝ → ℂ := fun u => (Complex.I * (a : ℂ))⁻¹ * Complex.exp (Complex.I * (u : ℂ) * (a : ℂ))
      have hF_d : ∀ u : ℝ, HasDerivAt F (Complex.exp (Complex.I * (u : ℂ) * (a : ℂ))) u := fun u => by
        have hlin : HasDerivAt (fun r : ℝ => Complex.I * (r : ℂ) * (a : ℂ)) (Complex.I * (a : ℂ)) u := by
          have h1 : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
          simpa using (h1.const_mul Complex.I).mul_const (a : ℂ)
        have hm := hlin.cexp.const_mul (Complex.I * (a : ℂ))⁻¹
        refine hm.congr_deriv ?_
        field_simp [hia]
      have hcont_exp : Continuous (fun u : ℝ => Complex.exp (Complex.I * (u : ℂ) * (a : ℂ))) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hF_d u) (hcont_exp.intervalIntegrable (-t) t)]
      dsimp only [F]
      have h1 : Complex.I * (t : ℂ) * (a : ℂ) = ((a * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have h2 : Complex.I * ((-t : ℝ) : ℂ) * (a : ℂ) = (-((a * t : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sin]
      field_simp [hia]
      ring
  have hpt_outer : ∀ t : ℝ,
      evalIJ ((((Real.sinh (2 * Real.pi * t))⁻¹ : ℝ) : ℂ) •
        ∫ u in (-t)..t, alphaConj D (Complex.I * (u : ℂ)) A) =
      (((Real.sinh (2 * Real.pi * t))⁻¹ * (if a = 0 then 2 * t else 2 * Real.sin (a * t) / a) : ℝ) : ℂ) *
        toEig hD A i j := fun t => by
    rw [map_smul, smul_eq_mul, hinner_eval t]; push_cast; ring
  simp_rw [hpt_outer]
  rw [MeasureTheory.integral_mul_const]
  have hofR : (∫ t in Set.Ioi (0 : ℝ),
      (((Real.sinh (2 * Real.pi * t))⁻¹ * (if a = 0 then 2 * t else 2 * Real.sin (a * t) / a) : ℝ) : ℂ)) =
      ((∫ t in Set.Ioi (0 : ℝ),
        (Real.sinh (2 * Real.pi * t))⁻¹ * (if a = 0 then 2 * t else 2 * Real.sin (a * t) / a) : ℝ) : ℂ) :=
    integral_ofReal
  rw [hofR]
  by_cases ha : a = 0
  · rw [ha]
    simp only [↓reduceIte, gEffFn_zero, Complex.ofReal_one]
    have hrew : (fun t : ℝ => (Real.sinh (2 * Real.pi * t))⁻¹ * (2 * t)) =
        fun t => 2 * (t * (Real.sinh (2 * Real.pi * t))⁻¹) := by funext t; ring
    rw [hrew, MeasureTheory.integral_const_mul]
    have h16 := sixteen_integral_t_div_sinh_eq_one FA
    have hval : (8 : ℂ) * ((2 * ∫ t in Set.Ioi (0 : ℝ), t * (Real.sinh (2 * Real.pi * t))⁻¹ : ℝ) : ℂ) = 1 := by
      have hr : (8 : ℝ) * (2 * ∫ t in Set.Ioi (0 : ℝ), t * (Real.sinh (2 * Real.pi * t))⁻¹) = 1 := by
        linarith
      exact_mod_cast hr
    rw [← mul_assoc, hval]
  · simp only [ha, ↓reduceIte, gEffFn]
    have hrew : (fun t : ℝ => (Real.sinh (2 * Real.pi * t))⁻¹ * (2 * Real.sin (a * t) / a)) =
        fun t => (2 / a) * (Real.sin (a * t) / Real.sinh (2 * Real.pi * t)) := by funext t; ring
    rw [hrew, MeasureTheory.integral_const_mul]
    have hval : (8 : ℝ) * ((2 / a) * ∫ t in Set.Ioi (0 : ℝ), Real.sin (a * t) / Real.sinh (2 * Real.pi * t)) =
        Real.tanh (a / 4) / (a / 4) := by
      rw [FA.tanh_fourier_integral a]
      generalize (∫ t in Set.Ioi (0 : ℝ), Real.sin (a * t) / Real.sinh (2 * Real.pi * t)) = J_int
      field_simp [ha]; ring
    have hvalC : (8 : ℂ) * (((2 / a) * ∫ t in Set.Ioi (0 : ℝ), Real.sin (a * t) / Real.sinh (2 * Real.pi * t) : ℝ) : ℂ) =
        ((Real.tanh (a / 4) / (a / 4) : ℝ) : ℂ) := by exact_mod_cast hval
    rw [← mul_assoc, hvalC]

lemma opNorm_adFunc_gEff_le (FA : ClassicalFourierInputs)
    {D : Matrix n n ℂ} (hD : D.IsHermitian) (A : Matrix n n ℂ) :
    opNorm (adFunc D gEffFn A) ≤ opNorm A := by
  rw [adFunc_gEff_eq_integral FA hD A, opNorm_smul]
  have h8 : ‖(8 : ℂ)‖ = 8 := by norm_num
  rw [h8]
  have hnorm : opNorm (∫ t in Set.Ioi (0 : ℝ),
      (((Real.sinh (2 * Real.pi * t))⁻¹ : ℝ) : ℂ) •
        ∫ u in (-t)..t, alphaConj D (Complex.I * (u : ℂ)) A) ≤
      ∫ t in Set.Ioi (0 : ℝ), t * (Real.sinh (2 * Real.pi * t))⁻¹ * (2 * opNorm A) := by
    refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) ?_
    refine MeasureTheory.integral_mono_ae ?_ (integrableOn_mul_inv_sinh_two_pi.mul_const _) ?_
    · have hcont_inner : Continuous (fun t : ℝ => ∫ u in (-t)..t, alphaConj D (Complex.I * (u : ℂ)) A) := by
        have h0 : Continuous (fun t : ℝ => ∫ u in (0 : ℝ)..t, alphaConj D (Complex.I * (u : ℂ)) A) :=
          continuous_iff_continuousAt.mpr fun t =>
            (intervalIntegral.integral_hasDerivAt_right
              ((continuous_alphaConj_imag D A).intervalIntegrable 0 t)
              ((continuous_alphaConj_imag D A).stronglyMeasurableAtFilter MeasureTheory.volume (nhds t))
              (continuous_alphaConj_imag D A).continuousAt).continuousAt
        have heq : (fun t : ℝ => ∫ u in (-t)..t, alphaConj D (Complex.I * (u : ℂ)) A) =
            fun t => (∫ u in (0 : ℝ)..t, alphaConj D (Complex.I * (u : ℂ)) A) -
              (∫ u in (0 : ℝ)..(-t), alphaConj D (Complex.I * (u : ℂ)) A) := by
          funext t
          have h1 := intervalIntegral.integral_add_adjacent_intervals
            ((continuous_alphaConj_imag D A).intervalIntegrable (μ := MeasureTheory.volume) (-t) 0)
            ((continuous_alphaConj_imag D A).intervalIntegrable (μ := MeasureTheory.volume) 0 t)
          rw [intervalIntegral.integral_symm 0 (-t)] at h1
          rw [sub_eq_add_neg, add_comm]
          exact h1.symm
        rw [heq]; exact h0.sub (h0.comp continuous_neg)
      have hcont : ContinuousOn (fun t : ℝ =>
          ‖(((Real.sinh (2 * Real.pi * t))⁻¹ : ℝ) : ℂ) •
            ∫ u in (-t)..t, alphaConj D (Complex.I * (u : ℂ)) A‖) (Set.Ioi (0 : ℝ)) := by
        have h1 : ContinuousOn (fun t : ℝ => (((Real.sinh (2 * Real.pi * t))⁻¹ : ℝ) : ℂ)) (Set.Ioi 0) :=
          Complex.continuous_ofReal.continuousOn.comp
            (ContinuousOn.inv₀ (by fun_prop) fun t ht =>
              (lt_of_lt_of_le (mul_pos Real.pi_pos ht) (sinh_two_pi_ge_linear (le_of_lt ht))).ne')
            (fun _ _ => Set.mem_univ _)
        exact (h1.smul hcont_inner.continuousOn).norm
      refine (integrableOn_mul_inv_sinh_two_pi.mul_const (2 * opNorm A)).mono'
        (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      have hsh := lt_of_lt_of_le (mul_pos Real.pi_pos ht0) (sinh_two_pi_ge_linear ht0.le)
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_smul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsh)]
      have hinner : ‖∫ u in (-t)..t, alphaConj D (Complex.I * (u : ℂ)) A‖ ≤ 2 * t * opNorm A := by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -t) (b := t)
          (C := opNorm A) (fun u _ => opNorm_alphaConj_imag_le hD u A)
        have habs : |t - -t| = 2 * t := by rw [show t - -t = 2 * t by ring, abs_of_pos (by linarith)]
        rw [habs] at h1; linarith
      calc (Real.sinh (2 * Real.pi * t))⁻¹ * ‖∫ u in (-t)..t, alphaConj D (Complex.I * (u : ℂ)) A‖
          ≤ (Real.sinh (2 * Real.pi * t))⁻¹ * (2 * t * opNorm A) :=
            mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr hsh.le)
        _ = t * (Real.sinh (2 * Real.pi * t))⁻¹ * (2 * opNorm A) := by ring
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      have hsh := lt_of_lt_of_le (mul_pos Real.pi_pos ht0) (sinh_two_pi_ge_linear ht0.le)
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsh)]
      have hinner : ‖∫ u in (-t)..t, alphaConj D (Complex.I * (u : ℂ)) A‖ ≤ 2 * t * opNorm A := by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -t) (b := t)
          (C := opNorm A) (fun u _ => opNorm_alphaConj_imag_le hD u A)
        have habs : |t - -t| = 2 * t := by rw [show t - -t = 2 * t by ring, abs_of_pos (by linarith)]
        rw [habs] at h1; linarith
      calc (Real.sinh (2 * Real.pi * t))⁻¹ * ‖∫ u in (-t)..t, alphaConj D (Complex.I * (u : ℂ)) A‖
          ≤ (Real.sinh (2 * Real.pi * t))⁻¹ * (2 * t * opNorm A) :=
            mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr hsh.le)
        _ = t * (Real.sinh (2 * Real.pi * t))⁻¹ * (2 * opNorm A) := by ring
  calc 8 * opNorm (∫ t in Set.Ioi (0 : ℝ), _)
      ≤ 8 * ∫ t in Set.Ioi (0 : ℝ), t * (Real.sinh (2 * Real.pi * t))⁻¹ * (2 * opNorm A) :=
        mul_le_mul_of_nonneg_left hnorm (by norm_num)
    _ = (16 * ∫ t in Set.Ioi (0 : ℝ), t * (Real.sinh (2 * Real.pi * t))⁻¹) * opNorm A := by
        rw [MeasureTheory.integral_mul_const]; ring
    _ = opNorm A := by rw [sixteen_integral_t_div_sinh_eq_one FA, one_mul]

/-- Exact real-time integral representation of `wFn(ad_D)(A)` from `FA.sech_fourier_integral`. -/
theorem adFunc_wFn_eq_integral (FA : ClassicalFourierInputs)
    {D : Matrix n n ℂ} (hD : D.IsHermitian) (A : Matrix n n ℂ) :
    adFunc D wFn A =
      (2 * Complex.I) • ∫ v in Set.Ioi (0 : ℝ),
        (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) •
          ∫ u in (0 : ℝ)..v,
            (alphaConj D (Complex.I * (u : ℂ)) A - alphaConj D (-(Complex.I * (u : ℂ))) A) := by
  have hcont_sub : Continuous (fun u : ℝ =>
      alphaConj D (Complex.I * (u : ℂ)) A - alphaConj D (-(Complex.I * (u : ℂ))) A) := by
    have ha := continuous_alphaConj_imag D A
    have hb : Continuous (fun u : ℝ => alphaConj D (-(Complex.I * (u : ℂ))) A) := by
      have heq : (fun u : ℝ => alphaConj D (-(Complex.I * (u : ℂ))) A) =
          fun u => alphaConj D (Complex.I * ((-u : ℝ) : ℂ)) A := by funext u; congr 1; push_cast; ring
      rw [heq]; exact ha.comp continuous_neg
    exact ha.sub hb
  have hint : MeasureTheory.IntegrableOn (fun v : ℝ =>
      (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) •
        ∫ u in (0 : ℝ)..v,
          (alphaConj D (Complex.I * (u : ℂ)) A - alphaConj D (-(Complex.I * (u : ℂ))) A))
      (Set.Ioi (0 : ℝ)) := by
    have hcont_inner : Continuous (fun v : ℝ => ∫ u in (0 : ℝ)..v,
        (alphaConj D (Complex.I * (u : ℂ)) A - alphaConj D (-(Complex.I * (u : ℂ))) A)) :=
      continuous_iff_continuousAt.mpr fun v =>
        (intervalIntegral.integral_hasDerivAt_right
          (hcont_sub.intervalIntegrable 0 v)
          (hcont_sub.stronglyMeasurableAtFilter MeasureTheory.volume (nhds v))
          hcont_sub.continuousAt).continuousAt
    have hcont : Continuous (fun v : ℝ =>
        (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) •
          ∫ u in (0 : ℝ)..v,
            (alphaConj D (Complex.I * (u : ℂ)) A - alphaConj D (-(Complex.I * (u : ℂ))) A)) := by
      have h1 : Continuous (fun v : ℝ => (((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).inv₀
          (fun v => (Real.cosh_pos _).ne'))
      exact h1.smul hcont_inner
    refine (integrableOn_mul_inv_cosh_two_pi.mul_const (2 * opNorm A)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with v hv
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
    have hinner : ‖∫ u in (0 : ℝ)..v,
        (alphaConj D (Complex.I * (u : ℂ)) A - alphaConj D (-(Complex.I * (u : ℂ))) A)‖ ≤
        v * (2 * opNorm A) := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := v)
        (f := fun u : ℝ => alphaConj D (Complex.I * (u : ℂ)) A - alphaConj D (-(Complex.I * (u : ℂ))) A)
        (C := 2 * opNorm A) fun u _ => by
          have hneg : alphaConj D (-(Complex.I * (u : ℂ))) A =
              alphaConj D (Complex.I * ((-u : ℝ) : ℂ)) A := by congr 1; push_cast; ring
          rw [hneg]
          calc opNorm _ ≤ opNorm (alphaConj D (Complex.I * (u : ℂ)) A) +
                  opNorm (alphaConj D (Complex.I * ((-u : ℝ) : ℂ)) A) := opNorm_sub_le _ _
            _ ≤ opNorm A + opNorm A :=
                add_le_add (opNorm_alphaConj_imag_le hD u A) (opNorm_alphaConj_imag_le hD (-u) A)
            _ = 2 * opNorm A := by ring
      simpa [sub_zero, abs_of_pos hv, mul_comm] using h1
    calc (Real.cosh (2 * Real.pi * v))⁻¹ * ‖∫ u in (0 : ℝ)..v, _‖
        ≤ (Real.cosh (2 * Real.pi * v))⁻¹ * (v * (2 * opNorm A)) :=
          mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr (Real.cosh_pos _).le)
      _ = v * (Real.cosh (2 * Real.pi * v))⁻¹ * (2 * opNorm A) := by ring
  let U : Matrix n n ℂ := hD.eigenvectorUnitary
  apply (fromEig_toEig hD _).symm.trans
  rw [← fromEig_toEig hD ((2 * Complex.I) • _)]
  congr 1
  ext i j
  let evalIJ : Matrix n n ℂ →L[ℂ] ℂ :=
    ({ toFun := fun M => (Uᴴ * M * U) i j
       map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
       map_smul' := fun c X => by simp } : Matrix n n ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap
  have hlhs : toEig hD (adFunc D wFn A) i j =
      (wFn (hD.eigenvalues i - hD.eigenvalues j) : ℂ) * toEig hD A i j := by
    rw [toEig_adFunc hD]; rfl
  change toEig hD (adFunc D wFn A) i j = evalIJ ((2 * Complex.I) • ∫ v in Set.Ioi (0 : ℝ), _)
  rw [hlhs, map_smul, smul_eq_mul, ← evalIJ.integral_comp_comm hint]
  set a : ℝ := hD.eigenvalues i - hD.eigenvalues j
  have hinner_eval : ∀ v : ℝ,
      evalIJ (∫ u in (0 : ℝ)..v,
        (alphaConj D (Complex.I * (u : ℂ)) A - alphaConj D (-(Complex.I * (u : ℂ))) A)) =
      (2 * Complex.I) * ((if a = 0 then (0 : ℝ) else (1 - Real.cos (a * v)) / a : ℝ) : ℂ) *
        toEig hD A i j := fun v => by
    rw [← evalIJ.intervalIntegral_comp_comm (hcont_sub.intervalIntegrable 0 v)]
    have hpt : ∀ u : ℝ, evalIJ (alphaConj D (Complex.I * (u : ℂ)) A -
        alphaConj D (-(Complex.I * (u : ℂ))) A) =
        ((2 * Complex.I) * toEig hD A i j) * (Real.sin (a * u) : ℂ) := fun u => by
      have ha1 : evalIJ (alphaConj D (Complex.I * (u : ℂ)) A) =
          Complex.exp (Complex.I * (u : ℂ) * (a : ℂ)) * toEig hD A i j := by
        change toEig hD (alphaConj D (Complex.I * (u : ℂ)) A) i j = _
        rw [alphaConj_eq_alphaOp hD]; unfold alphaOp; rw [toEig_fromEig hD]; rfl
      have ha2 : evalIJ (alphaConj D (-(Complex.I * (u : ℂ))) A) =
          Complex.exp (-(Complex.I * (u : ℂ)) * (a : ℂ)) * toEig hD A i j := by
        change toEig hD (alphaConj D (-(Complex.I * (u : ℂ))) A) i j = _
        rw [alphaConj_eq_alphaOp hD]; unfold alphaOp; rw [toEig_fromEig hD]; rfl
      rw [map_sub, ha1, ha2]
      have h1 : Complex.I * (u : ℂ) * (a : ℂ) = ((a * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have h2 : -(Complex.I * (u : ℂ)) * (a : ℂ) = ((-(a * u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
      simp [Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    have hsin_int : ∫ u in (0 : ℝ)..v, Real.sin (a * u) =
        if a = 0 then 0 else (1 - Real.cos (a * v)) / a := by
      by_cases ha : a = 0
      · rw [ha]; simp
      · rw [ite_eq_right_iff.mpr (fun h => absurd h ha)]
        let F : ℝ → ℝ := fun u => -(Real.cos (a * u)) / a
        have hF_d : ∀ u : ℝ, HasDerivAt F (Real.sin (a * u)) u := fun u => by
          have h1 := (Real.hasDerivAt_cos (a * u)).comp u ((hasDerivAt_id u).const_mul a)
          have h2 := h1.neg.div_const a
          refine h2.congr_deriv ?_
          field_simp [ha]
        have hcont_sin : Continuous (fun u : ℝ => Real.sin (a * u)) := by fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hF_d u) (hcont_sin.intervalIntegrable 0 v)]
        dsimp only [F]; simp [sub_neg_eq_add]; ring
    rw [hsin_int]; ring
  have hpt_outer : ∀ v : ℝ,
      evalIJ ((((Real.cosh (2 * Real.pi * v))⁻¹ : ℝ) : ℂ) •
        ∫ u in (0 : ℝ)..v,
          (alphaConj D (Complex.I * (u : ℂ)) A - alphaConj D (-(Complex.I * (u : ℂ))) A)) =
      (2 * Complex.I * toEig hD A i j) *
        (((Real.cosh (2 * Real.pi * v))⁻¹ *
          (if a = 0 then (0 : ℝ) else (1 - Real.cos (a * v)) / a) : ℝ) : ℂ) := fun v => by
    rw [map_smul, smul_eq_mul, hinner_eval v]; push_cast; ring
  simp_rw [hpt_outer]
  rw [MeasureTheory.integral_const_mul]
  have hofR : (∫ v in Set.Ioi (0 : ℝ),
      (((Real.cosh (2 * Real.pi * v))⁻¹ *
        (if a = 0 then (0 : ℝ) else (1 - Real.cos (a * v)) / a) : ℝ) : ℂ)) =
      ((∫ v in Set.Ioi (0 : ℝ),
        (Real.cosh (2 * Real.pi * v))⁻¹ *
          (if a = 0 then (0 : ℝ) else (1 - Real.cos (a * v)) / a) : ℝ) : ℂ) :=
    integral_ofReal
  rw [hofR]
  by_cases ha : a = 0
  · rw [ha]; simp [wFn_zero]
  · simp only [ha, ↓reduceIte, wFn]
    have hI2 : (2 * Complex.I) * (2 * Complex.I) = -4 := by
      have := Complex.I_mul_I; linear_combination 4 * this
    have heven_half : ∀ f : ℝ → ℝ, (∀ v, f (-v) = f v) → MeasureTheory.Integrable f →
        2 * ∫ v in Set.Ioi (0 : ℝ), f v = ∫ v : ℝ, f v := fun f hf hintf => by
      have hunion : (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 := Set.Iic_union_Ioi.symm
      have hrhs : ∫ v : ℝ, f v = (∫ v in Set.Iic (0 : ℝ), f v) + ∫ v in Set.Ioi (0 : ℝ), f v := by
        rw [← MeasureTheory.setIntegral_univ, hunion]
        exact MeasureTheory.setIntegral_union (Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h1 h2)
          measurableSet_Ioi hintf.integrableOn hintf.integrableOn
      have hneg_Iic : ∫ v in Set.Iic (0 : ℝ), f v = ∫ v in Set.Ioi (0 : ℝ), f v := by
        have h1 : ∫ v in Set.Iic (0 : ℝ), f v = ∫ v in Set.Iio (0 : ℝ), f v :=
          MeasureTheory.integral_Iic_eq_integral_Iio
        rw [h1, ← MeasureTheory.integral_indicator measurableSet_Iio,
          ← MeasureTheory.integral_indicator measurableSet_Ioi]
        have hneg := MeasureTheory.integral_neg_eq_self
          (fun x : ℝ => (Set.Iio (0 : ℝ)).indicator f x) MeasureTheory.volume
        rw [← hneg]
        congr 1; funext x
        by_cases hx : 0 < x
        · have hnx : -x ∈ Set.Iio (0 : ℝ) := by simp [hx]
          have hpx : x ∈ Set.Ioi (0 : ℝ) := hx
          rw [Set.indicator_of_mem hnx, Set.indicator_of_mem hpx, hf x]
        · have hnx : -x ∉ Set.Iio (0 : ℝ) := by simp; linarith
          have hpx : x ∉ Set.Ioi (0 : ℝ) := hx
          rw [Set.indicator_of_notMem hnx, Set.indicator_of_notMem hpx]
      rw [hrhs, hneg_Iic]; ring
    have hint_cos : MeasureTheory.Integrable (fun v : ℝ => (Real.cosh (2 * Real.pi * v))⁻¹ * Real.cos (a * v)) := by
      refine integrable_inv_cosh_two_pi.mono' (by fun_prop) (Filter.Eventually.of_forall fun v => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
      exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.cosh_pos _).le) (Real.abs_cos_le_one _)
    have h1_val : ∫ v in Set.Ioi (0 : ℝ), (Real.cosh (2 * Real.pi * v))⁻¹ = 1 / 4 := by
      have h0 := FA.sech_fourier_integral 0
      simp only [zero_div, Real.cosh_zero, inv_one, zero_mul, Real.cos_zero, mul_one] at h0
      have hh := heven_half (fun v => (Real.cosh (2 * Real.pi * v))⁻¹)
        (fun v => by rw [mul_neg, Real.cosh_neg]) integrable_inv_cosh_two_pi
      linarith
    have hcos_val : ∫ v in Set.Ioi (0 : ℝ), (Real.cosh (2 * Real.pi * v))⁻¹ * Real.cos (a * v) =
        (Real.cosh (a / 4))⁻¹ / 4 := by
      have h0 := FA.sech_fourier_integral a
      have hh := heven_half (fun v => (Real.cosh (2 * Real.pi * v))⁻¹ * Real.cos (a * v))
        (fun v => by rw [mul_neg, mul_neg, Real.cosh_neg, Real.cos_neg]) hint_cos
      linarith
    have hreal_int : ∫ v in Set.Ioi (0 : ℝ), (Real.cosh (2 * Real.pi * v))⁻¹ * ((1 - Real.cos (a * v)) / a) =
        a⁻¹ * ((1 - (Real.cosh (a / 4))⁻¹) / 4) := by
      have hrew : (fun v : ℝ => (Real.cosh (2 * Real.pi * v))⁻¹ * ((1 - Real.cos (a * v)) / a)) =
          fun v => a⁻¹ * ((Real.cosh (2 * Real.pi * v))⁻¹ -
            (Real.cosh (2 * Real.pi * v))⁻¹ * Real.cos (a * v)) := by funext v; ring
      rw [hrew, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_sub integrable_inv_cosh_two_pi.integrableOn hint_cos.integrableOn,
        h1_val, hcos_val]
      ring
    rw [hreal_int]
    have hvalC : (2 * Complex.I) * (2 * Complex.I * toEig hD A i j *
        ((a⁻¹ * ((1 - (Real.cosh (a / 4))⁻¹) / 4) : ℝ) : ℂ)) =
        ((-(1 / 4 : ℝ) * ((1 - (Real.cosh (a / 4))⁻¹) / (a / 4)) : ℝ) : ℂ) * toEig hD A i j := by
      have hfac : (2 * Complex.I) * (2 * Complex.I * toEig hD A i j *
          ((a⁻¹ * ((1 - (Real.cosh (a / 4))⁻¹) / 4) : ℝ) : ℂ)) =
          ((2 * Complex.I) * (2 * Complex.I)) * ((a⁻¹ * ((1 - (Real.cosh (a / 4))⁻¹) / 4) : ℝ) : ℂ) *
            toEig hD A i j := by ring
      rw [hfac, hI2]
      congr 1
      have hR : (-4 : ℝ) * (a⁻¹ * ((1 - (Real.cosh (a / 4))⁻¹) / 4)) =
          -(1 / 4 : ℝ) * ((1 - (Real.cosh (a / 4))⁻¹) / (a / 4)) := by field_simp [ha]
      exact_mod_cast hR
    exact hvalC.symm

/-! #### Parent-operator properties and exact §7.2 `secondTransportGen` identity -/

lemma ckgParent_eq_sum_couplings {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ) :
    ckgParent D =
      ∑ x ∈ Λ.attach, ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
        ckgParentCoupling D (onSitePauli x.2 u) := by
  ext Y i j
  unfold ckgParent ckgParentCoupling ckgLHeis ckgLHeisSite
  simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.mul_sum, Matrix.sum_mul, Matrix.neg_apply, Matrix.sum_apply,
    Finset.sum_neg_distrib]

lemma ckgParent_selfAdjoint {d q : ℕ} {Λ : Finset (Site d)} {D : Op d q Λ} (hD : D.IsHermitian)
    (X Y : Op d q Λ) :
    hsInner X (ckgParent D Y) = hsInner (ckgParent D X) Y := by
  rw [ckgParent_eq_sum_couplings]
  simp only [LinearMap.sum_apply]
  have h1 : ∀ {ι : Type} (s : Finset ι) (f : ι → Op d q Λ),
      hsInner X (∑ k ∈ s, f k) = ∑ k ∈ s, hsInner X (f k) := fun s f => by
    unfold hsInner; rw [Matrix.mul_sum, Matrix.trace_sum]
  have h2 : ∀ {ι : Type} (s : Finset ι) (f : ι → Op d q Λ),
      hsInner (∑ k ∈ s, f k) Y = ∑ k ∈ s, hsInner (f k) Y := fun s f => by
    unfold hsInner; rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum]
  rw [h1, h2]
  apply Finset.sum_congr rfl; intro x _
  rw [h1, h2]
  apply Finset.sum_congr rfl; intro u _
  exact (proof_core_sitewise_ckg_stationarity_and_detailed_balance D (onSitePauli x.2 u)
    hD (onSitePauli_isHermitian x.2 u)).2.2.1 X Y

lemma ckgParent_preservesHermitian {d q : ℕ} {Λ : Finset (Site d)} {D : Op d q Λ}
    (hD : D.IsHermitian) : PreservesHermitian (ckgParent D) := by
  intro X
  rw [ckgParent_eq_sum_couplings]
  simp only [LinearMap.sum_apply]
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl; intro x _
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl; intro u _
  have hu := onSitePauli_isHermitian x.2 u
  rw [ckgParentCoupling_eq_parentOp hD hu, ckgParentCoupling_eq_parentOp hD hu]
  exact (parentOp_preserves_conjTranspose hD ckgFilterConst X).symm

lemma ckgParent_gibbsPurif_eq_zero {d q : ℕ} {Λ : Finset (Site d)} {D : Op d q Λ}
    (hD : D.IsHermitian) : ckgParent D (gibbsPurif D) = 0 := by
  haveI : Nonempty (Config d q Λ) := ⟨fun _ => ⟨0, by positivity⟩⟩
  rw [ckgParent_eq_sum_couplings]
  simp only [LinearMap.sum_apply]
  apply Finset.sum_eq_zero; intro x _
  apply Finset.sum_eq_zero; intro u _
  have hu := onSitePauli_isHermitian x.2 u
  rw [ckgParentCoupling_eq_parentOp hD hu]
  obtain ⟨Z, hZpos, _, hσ⟩ := gibbsState_eq_cfc hD
  have hpurif : gibbsPurif D = ((Real.sqrt Z⁻¹ : ℝ) : ℂ) • gibbsSqrtUnnorm hD := by
    unfold gibbsPurif
    rw [cfc_gibbsState_eq_fromEig hD Z hσ Real.sqrt Real.continuous_sqrt.continuousOn]
    unfold gibbsSqrtUnnorm fromEig
    dsimp only
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
      rw [Real.sqrt_mul (inv_nonneg.mpr hZpos.le), Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul,
        Complex.ofReal_mul]
      congr 2; congr 1; ring
    · simp [hij]
  rw [hpurif]
  have hlin : parentOp hD ckgFilterConst (onSitePauli x.2 u)
      (((Real.sqrt Z⁻¹ : ℝ) : ℂ) • gibbsSqrtUnnorm hD) =
      ((Real.sqrt Z⁻¹ : ℝ) : ℂ) •
        parentOp hD ckgFilterConst (onSitePauli x.2 u) (gibbsSqrtUnnorm hD) := by
    rw [← ckgParentCoupling_eq_parentOp hD hu, ← ckgParentCoupling_eq_parentOp hD hu, map_smul]
  rw [hlin, parentOp_gibbsSqrt_eq_zero hD hu ckgFilterConst, smul_zero]

lemma commOp_skew {W : Matrix n n ℂ} (hW : Wᴴ = -W) (X Y : Matrix n n ℂ) :
    hsInner (commOp W X) Y = -hsInner X (commOp W Y) := by
  unfold hsInner commOp
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    hW, Matrix.mul_neg, Matrix.neg_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub,
    Matrix.trace_neg]
  have h1 : (Xᴴ * W * Y).trace = (Xᴴ * (W * Y)).trace := by rw [Matrix.mul_assoc]
  have h2 : (W * Xᴴ * Y).trace = (Xᴴ * (Y * W)).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  rw [h1, h2]; ring

lemma symMulOp_selfAdjoint {f : Matrix n n ℂ} (hf : f.IsHermitian) (X Y : Matrix n n ℂ) :
    hsInner (symMulOp f X) Y = hsInner X (symMulOp f Y) := by
  unfold hsInner symMulOp
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_mul, hf.eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]
  have hhalf : star (1 / 2 : ℂ) = 1 / 2 := by norm_num
  have h1 : (Xᴴ * f * Y).trace = (Xᴴ * (f * Y)).trace := by rw [Matrix.mul_assoc]
  have h2 : (f * Xᴴ * Y).trace = (Xᴴ * (Y * f)).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  rw [hhalf, h1, h2]

lemma secondTransportGen_skew {d q : ℕ} {Λ : Finset (Site d)} {D W f : Op d q Λ}
    (hD : D.IsHermitian) (hW : Wᴴ = -W) (hf : f.IsHermitian) (X Y : Op d q Λ) :
    hsInner (secondTransportGen D W f X) Y = -hsInner X (secondTransportGen D W f Y) := by
  unfold secondTransportGen
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply]
  have haddL : ∀ A B : Op d q Λ, hsInner (A + B) Y = hsInner A Y + hsInner B Y := fun A B => by
    unfold hsInner; rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add]
  have haddR : ∀ A B : Op d q Λ, hsInner X (A + B) = hsInner X A + hsInner X B := fun A B => by
    unfold hsInner; rw [Matrix.mul_add, Matrix.trace_add]
  have hsubL : ∀ A B : Op d q Λ, hsInner (A - B) Y = hsInner A Y - hsInner B Y := fun A B => by
    unfold hsInner; rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub]
  have hsubR : ∀ A B : Op d q Λ, hsInner X (A - B) = hsInner X A - hsInner X B := fun A B => by
    unfold hsInner; rw [Matrix.mul_sub, Matrix.trace_sub]
  have hnegL : ∀ A B : Op d q Λ, hsInner (-A) B = -hsInner A B := fun A B => by
    unfold hsInner; rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.trace_neg]
  have hnegR : ∀ A B : Op d q Λ, hsInner A (-B) = -hsInner A B := fun A B => by
    unfold hsInner; rw [Matrix.mul_neg, Matrix.trace_neg]
  have ht1 : hsInner (symMulOp f (-(ckgParent D X))) Y = -hsInner X (ckgParent D (symMulOp f Y)) := by
    rw [symMulOp_selfAdjoint hf, hnegL, ckgParent_selfAdjoint hD]
  have ht2 : hsInner (-(ckgParent D (symMulOp f X))) Y = -hsInner X (symMulOp f (ckgParent D Y)) := by
    rw [hnegL, ← ckgParent_selfAdjoint hD, symMulOp_selfAdjoint hf]
  have ht3 : hsInner X (symMulOp f (-(ckgParent D Y))) = -hsInner X (symMulOp f (ckgParent D Y)) := by
    rw [map_neg, hnegR]
  have ht4 : hsInner X (-(ckgParent D (symMulOp f Y))) = -hsInner X (ckgParent D (symMulOp f Y)) := by
    rw [hnegR]
  rw [haddL, haddR, hsubL, hsubR, commOp_skew hW X Y, ht1, ht2, ht3, ht4]
  ring

lemma secondTransportGen_preservesHermitian {d q : ℕ} {Λ : Finset (Site d)} {D W f : Op d q Λ}
    (hD : D.IsHermitian) (hW : Wᴴ = -W) (hf : f.IsHermitian) :
    PreservesHermitian (secondTransportGen D W f) := by
  intro X
  unfold secondTransportGen
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply,
    Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_neg]
  have hcommH : commOp W Xᴴ = (commOp W X)ᴴ := by
    unfold commOp; simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, hW, Matrix.mul_neg, Matrix.neg_mul]; abel
  have hsymH : ∀ Z : Op d q Λ, symMulOp f Zᴴ = (symMulOp f Z)ᴴ := fun Z => by
    unfold symMulOp; simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hf.eq]
    have hhalf : star (1 / 2 : ℂ) = 1 / 2 := by norm_num
    rw [hhalf, add_comm]
  have hAH := ckgParent_preservesHermitian hD
  rw [hcommH, hAH X, map_neg, map_neg, hsymH, Matrix.conjTranspose_neg,
    hsymH X, hAH (symMulOp f X)]

set_option maxHeartbeats 400000 in
/-- **Exact §7.2 Second-Transport Generator Identity:**
whenever `P` solves the Poisson equation `ckgLHeis D P = -adFunc D gEffFn X`, setting
`W = adFunc D wFn X` and `f = -(1/2) sech(ad_D / 4)(P)` gives
`secondTransportGen D W f (gibbsPurif D) = Ω'`, matching `hasDerivAt_gibbsPurif_linear`! -/
theorem secondTransportGen_gibbsPurif_eq_deriv {d q : ℕ} {Λ : Finset (Site d)}
    {D X P : Op d q Λ} (hD : D.IsHermitian)
    (hPoisson : ckgLHeis D P = -adFunc D gEffFn X) :
    let Zs := Complex.re (matExp (-D)).trace
    let W := adFunc D wFn X
    let f := -(1 / 2 : ℂ) • adFunc D sechFn P
    secondTransportGen D W f (gibbsPurif D) =
      fromEig hD (Matrix.of fun i j =>
        (-(1 / 2 : ℝ) * (Real.sqrt Zs)⁻¹ *
          Real.exp (-(hD.eigenvalues i + hD.eigenvalues j) / 4) *
          ckgSinhc ((hD.eigenvalues i - hD.eigenvalues j) / 4) : ℂ) *
        toEig hD X i j) := by
  haveI : Nonempty (Config d q Λ) := ⟨fun _ => ⟨0, by positivity⟩⟩
  intro Zs W f
  obtain ⟨Z, hZpos, hZeq, hσ⟩ := gibbsState_eq_cfc hD
  have hZs_eq : Zs = Z := by dsimp only [Zs]; rw [hZeq, Complex.ofReal_re]
  have hd_pos : ∀ i : Config d q Λ, 0 < Z⁻¹ * Real.exp (-hD.eigenvalues i) := fun i =>
    mul_pos (inv_pos.mpr hZpos) (Real.exp_pos _)
  have hcont_pos : ContinuousOn (fun t : ℝ => t ^ (1 / 4 : ℝ))
      (Set.range fun i : Config d q Λ => Z⁻¹ * Real.exp (-hD.eigenvalues i)) := by
    intro x hx; rcases Set.mem_range.mp hx with ⟨i, rfl⟩
    exact (Real.continuousAt_rpow_const _ _ (Or.inl (hd_pos i).ne')).continuousWithinAt
  have hcont_neg : ContinuousOn (fun t : ℝ => t ^ (-1 / 4 : ℝ))
      (Set.range fun i : Config d q Λ => Z⁻¹ * Real.exp (-hD.eigenvalues i)) := by
    intro x hx; rcases Set.mem_range.mp hx with ⟨i, rfl⟩
    exact (Real.continuousAt_rpow_const _ _ (Or.inl (hd_pos i).ne')).continuousWithinAt
  have hsPos : cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) (gibbsState D) =
      fromEig hD (Matrix.diagonal fun i =>
        (((Z⁻¹ ^ (1 / 4 : ℝ)) * Real.exp (-hD.eigenvalues i / 4) : ℝ) : ℂ)) := by
    rw [cfc_gibbsState_eq_fromEig hD Z hσ _ hcont_pos]
    congr 1; ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq]
      rw [Real.mul_rpow (inv_nonneg.mpr hZpos.le) (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2; congr 1; ring
    · simp [hij]
  have hsNeg : cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) (gibbsState D) =
      fromEig hD (Matrix.diagonal fun i =>
        (((Z⁻¹ ^ (-1 / 4 : ℝ)) * Real.exp (hD.eigenvalues i / 4) : ℝ) : ℂ)) := by
    rw [cfc_gibbsState_eq_fromEig hD Z hσ _ hcont_neg]
    congr 1; ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq]
      rw [Real.mul_rpow (inv_nonneg.mpr hZpos.le) (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2; congr 1; ring
    · simp [hij]
  have hΩ_eig : gibbsPurif D =
      fromEig hD (Matrix.diagonal fun i =>
        (((Real.sqrt Z)⁻¹ * Real.exp (-hD.eigenvalues i / 2) : ℝ) : ℂ)) := by
    unfold gibbsPurif
    rw [cfc_gibbsState_eq_fromEig hD Z hσ Real.sqrt Real.continuous_sqrt.continuousOn]
    congr 1; ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq]
      rw [Real.sqrt_mul (inv_nonneg.mpr hZpos.le), Real.sqrt_inv, Real.sqrt_eq_rpow (Real.exp _),
        ← Real.exp_mul]
      congr 2; congr 1; ring
    · simp [hij]
  have hZ_quart : (Z⁻¹ ^ (1 / 4 : ℝ)) * (Z⁻¹ ^ (1 / 4 : ℝ)) = (Real.sqrt Z)⁻¹ := by
    rw [← Real.rpow_add (inv_pos.mpr hZpos), show (1 / 4 : ℝ) + (1 / 4 : ℝ) = (1 / 2 : ℝ) by ring,
      ← Real.sqrt_eq_rpow, Real.sqrt_inv]
  have hto_add : ∀ A B : Op d q Λ, toEig hD (A + B) = toEig hD A + toEig hD B := fun A B => by
    unfold toEig; simp [Matrix.mul_add, Matrix.add_mul]
  have hto_sub : ∀ A B : Op d q Λ, toEig hD (A - B) = toEig hD A - toEig hD B := fun A B => by
    unfold toEig; simp [Matrix.mul_sub, Matrix.sub_mul]
  have hto_smul : ∀ (c : ℂ) (A : Op d q Λ), toEig hD (c • A) = c • toEig hD A := fun c A => by
    unfold toEig; simp
  -- Step 1: `symMulOp f (gibbsPurif D) = -(1/2) • (sPos * P * sPos)` by Sylvester identity!
  have hMfΩ : symMulOp f (gibbsPurif D) =
      -(1 / 2 : ℂ) • (cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) (gibbsState D) * P *
        cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) (gibbsState D)) := by
    apply (fromEig_toEig hD _).symm.trans
    rw [← fromEig_toEig hD (-(1 / 2 : ℂ) • _)]
    congr 1
    ext i j
    have hf_eig : toEig hD f = Matrix.of fun a b =>
        (-(1 / 2 : ℂ)) * (sechFn (hD.eigenvalues a - hD.eigenvalues b) : ℂ) * toEig hD P a b := by
      dsimp only [f]
      rw [hto_smul, toEig_adFunc hD]
      ext a b; simp [Matrix.smul_apply, smul_eq_mul, mul_assoc]
    have hto_lhs : toEig hD (symMulOp f (gibbsPurif D)) i j =
        (1 / 2 : ℂ) * (toEig hD f i j * (((Real.sqrt Z)⁻¹ * Real.exp (-hD.eigenvalues j / 2) : ℝ) : ℂ) +
          (((Real.sqrt Z)⁻¹ * Real.exp (-hD.eigenvalues i / 2) : ℝ) : ℂ) * toEig hD f i j) := by
      change toEig hD ((1 / 2 : ℂ) • (f * gibbsPurif D + gibbsPurif D * f)) i j = _
      rw [hto_smul, hto_add, toEig_mul, toEig_mul, hΩ_eig, toEig_fromEig]
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        smul_eq_mul, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    have hto_rhs : toEig hD (-(1 / 2 : ℂ) • (cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) (gibbsState D) * P *
        cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) (gibbsState D))) i j =
        -(1 / 2 : ℂ) * (((Real.sqrt Z)⁻¹ * Real.exp (-(hD.eigenvalues i + hD.eigenvalues j) / 4) : ℝ) : ℂ) *
          toEig hD P i j := by
      rw [hto_smul, toEig_mul, toEig_mul, hsPos, toEig_fromEig]
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, smul_eq_mul,
        mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      have hexp : Real.exp (-hD.eigenvalues i / 4) * Real.exp (-hD.eigenvalues j / 4) =
          Real.exp (-(hD.eigenvalues i + hD.eigenvalues j) / 4) := by
        rw [← Real.exp_add]; congr 1; ring
      have hR : (Z⁻¹ ^ (1 / 4 : ℝ) * Real.exp (-hD.eigenvalues i / 4)) *
          (Z⁻¹ ^ (1 / 4 : ℝ) * Real.exp (-hD.eigenvalues j / 4)) =
          (Real.sqrt Z)⁻¹ * Real.exp (-(hD.eigenvalues i + hD.eigenvalues j) / 4) := by
        calc _ = (Z⁻¹ ^ (1 / 4 : ℝ) * Z⁻¹ ^ (1 / 4 : ℝ)) *
              (Real.exp (-hD.eigenvalues i / 4) * Real.exp (-hD.eigenvalues j / 4)) := by ring
          _ = _ := by rw [hZ_quart, hexp]
      have hC : (((Z⁻¹ ^ (1 / 4 : ℝ) * Real.exp (-hD.eigenvalues i / 4) : ℝ) : ℂ) *
          ((Z⁻¹ ^ (1 / 4 : ℝ) * Real.exp (-hD.eigenvalues j / 4) : ℝ) : ℂ)) =
          (((Real.sqrt Z)⁻¹ * Real.exp (-(hD.eigenvalues i + hD.eigenvalues j) / 4) : ℝ) : ℂ) := by
        exact_mod_cast hR
      calc -(1 / 2 : ℂ) * (↑(Z⁻¹ ^ (1 / 4 : ℝ) * Real.exp (-hD.eigenvalues i / 4)) * toEig hD P i j *
              ↑(Z⁻¹ ^ (1 / 4 : ℝ) * Real.exp (-hD.eigenvalues j / 4)))
          = -(1 / 2 : ℂ) * (↑(Z⁻¹ ^ (1 / 4 : ℝ) * Real.exp (-hD.eigenvalues i / 4)) *
              ↑(Z⁻¹ ^ (1 / 4 : ℝ) * Real.exp (-hD.eigenvalues j / 4))) * toEig hD P i j := by ring
        _ = _ := by rw [hC]
    rw [hto_lhs, hto_rhs, hf_eig]
    simp only [Matrix.of_apply]
    have hsyl := ckg_sylvester_identity (hD.eigenvalues i) (hD.eigenvalues j)
    have hsylC : (1 / 2 : ℂ) * ((Real.exp (-hD.eigenvalues i / 2) : ℂ) + (Real.exp (-hD.eigenvalues j / 2) : ℂ)) *
        (sechFn (hD.eigenvalues i - hD.eigenvalues j) : ℂ) =
        (Real.exp (-(hD.eigenvalues i + hD.eigenvalues j) / 4) : ℂ) := by
      unfold sechFn
      have h := congrArg (fun r : ℝ => (r : ℂ)) hsyl
      simpa only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat] using h
    simp only [Complex.ofReal_mul]
    linear_combination (-(1 / 2 : ℂ) * (((Real.sqrt Z)⁻¹ : ℝ) : ℂ) * toEig hD P i j) * hsylC
  -- Step 2: `ckgParent D (symMulOp f (gibbsPurif D)) = -(1/2) • (sPos * adFunc D gEffFn X * sPos)`
  have hA_MfΩ : ckgParent D (symMulOp f (gibbsPurif D)) =
      -(1 / 2 : ℂ) • (cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) (gibbsState D) *
        adFunc D gEffFn X * cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) (gibbsState D)) := by
    rw [hMfΩ, map_smul]
    unfold ckgParent
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    have hfrom_mul : ∀ A B : Op d q Λ, fromEig hD A * fromEig hD B = fromEig hD (A * B) := fun A B => by
      have hU : (hD.eigenvectorUnitary : Op d q Λ)ᴴ * (hD.eigenvectorUnitary : Op d q Λ) = 1 :=
        Unitary.coe_star_mul_self hD.eigenvectorUnitary
      exact conj_mul_conj_t72 hU A B
    have hinv_LR : cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) (gibbsState D) *
        cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) (gibbsState D) = 1 := by
      rw [hsNeg, hsPos, hfrom_mul]
      have hdiag : (Matrix.diagonal fun i =>
          (((Z⁻¹ ^ (-1 / 4 : ℝ)) * Real.exp (hD.eigenvalues i / 4) : ℝ) : ℂ)) *
        (Matrix.diagonal fun i =>
          (((Z⁻¹ ^ (1 / 4 : ℝ)) * Real.exp (-hD.eigenvalues i / 4) : ℝ) : ℂ)) = 1 := by
        ext i j; by_cases hij : i = j
        · subst hij
          simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
          have hR : (Z⁻¹ ^ (-1 / 4 : ℝ) * Real.exp (hD.eigenvalues i / 4)) *
              (Z⁻¹ ^ (1 / 4 : ℝ) * Real.exp (-hD.eigenvalues i / 4)) = 1 := by
            calc _ = (Z⁻¹ ^ (-1 / 4 : ℝ) * Z⁻¹ ^ (1 / 4 : ℝ)) *
                  (Real.exp (hD.eigenvalues i / 4) * Real.exp (-hD.eigenvalues i / 4)) := by ring
              _ = 1 := by
                rw [← Real.rpow_add (inv_pos.mpr hZpos), ← Real.exp_add,
                  show (-1 / 4 : ℝ) + (1 / 4 : ℝ) = 0 by ring,
                  show hD.eigenvalues i / 4 + -hD.eigenvalues i / 4 = 0 by ring,
                  Real.rpow_zero, Real.exp_zero, mul_one]
          exact_mod_cast hR
        · simp [hij]
      rw [hdiag]
      unfold fromEig; dsimp only; rw [Matrix.mul_one]
      exact Unitary.coe_mul_star_self hD.eigenvectorUnitary
    have hinv_RL : cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) (gibbsState D) *
        cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) (gibbsState D) = 1 := by
      have hcomm : cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) (gibbsState D) *
          cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) (gibbsState D) =
          cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) (gibbsState D) *
          cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) (gibbsState D) := by
        rw [hsPos, hsNeg, hfrom_mul, hfrom_mul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 2; funext i; ring
      rw [hcomm, hinv_LR]
    have hcancel : cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) (gibbsState D) *
        (cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) (gibbsState D) * P *
          cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) (gibbsState D)) *
        cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) (gibbsState D) = P := by
      calc _ = (cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) (gibbsState D) *
            cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) (gibbsState D)) * P *
            (cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) (gibbsState D) *
              cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) (gibbsState D)) := by simp only [Matrix.mul_assoc]
        _ = P := by rw [hinv_LR, hinv_RL, Matrix.one_mul, Matrix.mul_one]
    rw [hcancel, hPoisson, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  -- Step 3: Put everything together in `toEig hD` using `second_transport_scalar_identity`!
  have hG_simp : secondTransportGen D W f (gibbsPurif D) =
      commOp W (gibbsPurif D) + ckgParent D (symMulOp f (gibbsPurif D)) := by
    unfold secondTransportGen
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply,
      ckgParent_gibbsPurif_eq_zero hD, neg_zero, map_zero, zero_sub, neg_neg]
  rw [hG_simp, hA_MfΩ]
  apply (fromEig_toEig hD _).symm.trans
  congr 1
  ext i j
  rw [hto_add, hto_smul, toEig_mul, toEig_mul]
  have hW_eig : toEig hD W = Matrix.of fun a b =>
      (wFn (hD.eigenvalues a - hD.eigenvalues b) : ℂ) * toEig hD X a b := toEig_adFunc hD wFn X
  have hg_eig : toEig hD (adFunc D gEffFn X) = Matrix.of fun a b =>
      (gEffFn (hD.eigenvalues a - hD.eigenvalues b) : ℂ) * toEig hD X a b := toEig_adFunc hD gEffFn X
  have hcomm_ij : toEig hD (commOp W (gibbsPurif D)) i j =
      (((Real.sqrt Z)⁻¹ * Real.exp (-(hD.eigenvalues i + hD.eigenvalues j) / 4) *
        (2 * Real.sinh ((hD.eigenvalues i - hD.eigenvalues j) / 4) *
          wFn (hD.eigenvalues i - hD.eigenvalues j)) : ℝ) : ℂ) * toEig hD X i j := by
    have hsub : toEig hD (commOp W (gibbsPurif D)) =
        toEig hD W * toEig hD (gibbsPurif D) - toEig hD (gibbsPurif D) * toEig hD W := by
      change toEig hD (W * gibbsPurif D - gibbsPurif D * W) = _
      rw [hto_sub, toEig_mul, toEig_mul]
    rw [hsub, hΩ_eig, toEig_fromEig, hW_eig]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
      mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    have hsinh : Real.exp (-hD.eigenvalues j / 2) - Real.exp (-hD.eigenvalues i / 2) =
        Real.exp (-(hD.eigenvalues i + hD.eigenvalues j) / 4) *
          (2 * Real.sinh ((hD.eigenvalues i - hD.eigenvalues j) / 4)) := by
      rw [Real.sinh_eq]
      have h1 : Real.exp (-(hD.eigenvalues i + hD.eigenvalues j) / 4) *
          Real.exp ((hD.eigenvalues i - hD.eigenvalues j) / 4) = Real.exp (-hD.eigenvalues j / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-(hD.eigenvalues i + hD.eigenvalues j) / 4) *
          Real.exp (-((hD.eigenvalues i - hD.eigenvalues j) / 4)) = Real.exp (-hD.eigenvalues i / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    have hsinhC : (Real.exp (-hD.eigenvalues j / 2) : ℂ) - (Real.exp (-hD.eigenvalues i / 2) : ℂ) =
        (Real.exp (-(hD.eigenvalues i + hD.eigenvalues j) / 4) : ℂ) *
          (2 * (Real.sinh ((hD.eigenvalues i - hD.eigenvalues j) / 4) : ℂ)) := by
      have h := congrArg (fun r : ℝ => (r : ℂ)) hsinh
      simpa only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat] using h
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
    linear_combination (((Real.sqrt Z)⁻¹ : ℝ) : ℂ) * (wFn (hD.eigenvalues i - hD.eigenvalues j) : ℂ) *
      toEig hD X i j * hsinhC
  have hpart2_ij : ((-(1 / 2 : ℂ)) • (toEig hD (cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) (gibbsState D)) *
      toEig hD (adFunc D gEffFn X) * toEig hD (cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) (gibbsState D)))) i j =
      (((Real.sqrt Z)⁻¹ * Real.exp (-(hD.eigenvalues i + hD.eigenvalues j) / 4) *
        (-(1 / 2 : ℝ) * gEffFn (hD.eigenvalues i - hD.eigenvalues j)) : ℝ) : ℂ) * toEig hD X i j := by
    rw [hsPos, toEig_fromEig, hg_eig]
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
      smul_eq_mul, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    have hexp : Real.exp (-hD.eigenvalues i / 4) * Real.exp (-hD.eigenvalues j / 4) =
        Real.exp (-(hD.eigenvalues i + hD.eigenvalues j) / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    have hR : (Z⁻¹ ^ (1 / 4 : ℝ) * Real.exp (-hD.eigenvalues i / 4)) *
        (Z⁻¹ ^ (1 / 4 : ℝ) * Real.exp (-hD.eigenvalues j / 4)) =
        (Real.sqrt Z)⁻¹ * Real.exp (-(hD.eigenvalues i + hD.eigenvalues j) / 4) := by
      calc _ = (Z⁻¹ ^ (1 / 4 : ℝ) * Z⁻¹ ^ (1 / 4 : ℝ)) *
            (Real.exp (-hD.eigenvalues i / 4) * Real.exp (-hD.eigenvalues j / 4)) := by ring
        _ = _ := by rw [hZ_quart, hexp]
    have hC : (((Z⁻¹ ^ (1 / 4 : ℝ) * Real.exp (-hD.eigenvalues i / 4) : ℝ) : ℂ) *
        ((Z⁻¹ ^ (1 / 4 : ℝ) * Real.exp (-hD.eigenvalues j / 4) : ℝ) : ℂ)) =
        (((Real.sqrt Z)⁻¹ * Real.exp (-(hD.eigenvalues i + hD.eigenvalues j) / 4) : ℝ) : ℂ) := by
      exact_mod_cast hR
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat] at hC ⊢
    linear_combination (-(1 / 2 : ℂ) * (gEffFn (hD.eigenvalues i - hD.eigenvalues j) : ℂ) *
      toEig hD X i j) * hC
  simp only [Matrix.add_apply, Matrix.of_apply]
  rw [hcomm_ij, hpart2_ij, hZs_eq]
  have hid := second_transport_scalar_identity (hD.eigenvalues i - hD.eigenvalues j)
  have hidC : (2 * (Real.sinh ((hD.eigenvalues i - hD.eigenvalues j) / 4) : ℂ) *
      (wFn (hD.eigenvalues i - hD.eigenvalues j) : ℂ) -
      (1 / 2 : ℂ) * (gEffFn (hD.eigenvalues i - hD.eigenvalues j) : ℂ)) =
      -(1 / 2 : ℂ) * (ckgSinhc ((hD.eigenvalues i - hD.eigenvalues j) / 4) : ℂ) := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) hid
    simpa only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat] using h
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  linear_combination (((Real.sqrt Z)⁻¹ : ℝ) : ℂ) *
    (Real.exp (-(hD.eigenvalues i + hD.eigenvalues j) / 4) : ℂ) * toEig hD X i j * hidC

/-- Direct §7.2 derivative identity: along `D(s) = D₀ + s • V` with `ckgLHeis (D s₀) P = -adFunc (D s₀) gEffFn X`,
`HasDerivAt (fun s => gibbsPurif (D s)) (secondTransportGen (D s₀) W f (gibbsPurif (D s₀))) s₀`. -/
theorem hasDerivAt_gibbsPurif_eq_secondTransportGen {d q : ℕ} {Λ : Finset (Site d)}
    {D₀ V P : Op d q Λ} (hD₀ : D₀.IsHermitian) (hV : V.IsHermitian) (s₀ : ℝ)
    (hPoisson :
      let Ds := D₀ + (s₀ : ℂ) • V
      let X := V - (gibbsState Ds * V).trace • (1 : Op d q Λ)
      ckgLHeis Ds P = -adFunc Ds gEffFn X) :
    let D (s : ℝ) := D₀ + (s : ℂ) • V
    let Ds := D s₀
    let X := V - (gibbsState Ds * V).trace • (1 : Op d q Λ)
    let W := adFunc Ds wFn X
    let f := -(1 / 2 : ℂ) • adFunc Ds sechFn P
    HasDerivAt (fun s : ℝ => gibbsPurif (D s)) (secondTransportGen Ds W f (gibbsPurif Ds)) s₀ := by
  haveI : Nonempty (Config d q Λ) := ⟨fun _ => ⟨0, by positivity⟩⟩
  intro D Ds X W f
  have hDs : Ds.IsHermitian := hD₀.add (by
    change ((s₀ : ℂ) • V)ᴴ = (s₀ : ℂ) • V
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hV.eq])
  have h1 := hasDerivAt_gibbsPurif_linear hD₀ hV s₀
  have h2 := secondTransportGen_gibbsPurif_eq_deriv hDs hPoisson
  exact h1.congr_deriv h2.symm

end SecondTransportAlgebra

end QuantumThermalization
