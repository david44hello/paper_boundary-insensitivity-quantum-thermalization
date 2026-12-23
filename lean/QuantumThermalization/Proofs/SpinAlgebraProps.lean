-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Defs.GaussianCKG
import QuantumThermalization.Core.QuantumEntropyCore

/-!
# Concrete matrix-algebra properties for `SpinAlgebra` and `GaussianCKG`

Proves foundational algebraic and spectral properties of our concrete spin-lattice
definitions on `Op d q Λ = Matrix (Config d q Λ) (Config d q Λ) ℂ`:
- `embedOp` preserves `0`, `1`, `+`, `•`, `*`, `ᴴ`, `IsHermitian`, and commutes on disjoint supports;
- `inducedHam`, `incidentTerms`, `partialInsertionHam` are Hermitian;
- `ckgLHeisCoupling D u 1 = 0`, `ckgLHeisSite D hx 1 = 0`, `ckgLHeis D 1 = 0` (unitality);
- `hsNorm` basic properties (`hsNorm_nonneg`, `hsNorm_sq`).
-/

public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### `embedOp` algebra -/

lemma embedOp_zero {d q : ℕ} {X Λ : Finset (Site d)} (h : X ⊆ Λ) :
    embedOp h (0 : Op d q X) = 0 := by
  ext a b
  simp [embedOp]

lemma embedOp_one {d q : ℕ} {X Λ : Finset (Site d)} (h : X ⊆ Λ) :
    embedOp h (1 : Op d q X) = 1 := by
  ext a b
  simp only [embedOp, Matrix.of_apply, Matrix.one_apply]
  by_cases hEq : a = b
  · subst hEq
    simp
  · rw [ite_eq_right_iff.mpr (fun he => absurd he hEq)]
    by_cases hout : ∀ i : Λ, i.1 ∉ X → a i = b i
    · rw [ite_eq_left_iff.mpr (fun hn => absurd hout hn)]
      apply ite_eq_right_iff.mpr
      intro hin
      exfalso
      apply hEq
      funext i
      by_cases hi : i.1 ∈ X
      · exact congrFun hin ⟨i.1, hi⟩
      · exact hout i hi
    · exact ite_eq_right_iff.mpr (fun h' => absurd h' hout)

lemma embedOp_add {d q : ℕ} {X Λ : Finset (Site d)} (h : X ⊆ Λ) (A B : Op d q X) :
    embedOp h (A + B) = embedOp h A + embedOp h B := by
  ext a b
  simp only [embedOp, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> simp

lemma embedOp_smul {d q : ℕ} {X Λ : Finset (Site d)} (h : X ⊆ Λ) (c : ℂ) (A : Op d q X) :
    embedOp h (c • A) = c • embedOp h A := by
  ext a b
  simp only [embedOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

lemma embedOp_conjTranspose {d q : ℕ} {X Λ : Finset (Site d)} (h : X ⊆ Λ) (A : Op d q X) :
    (embedOp h A)ᴴ = embedOp h Aᴴ := by
  ext a b
  simp only [embedOp, Matrix.conjTranspose_apply, Matrix.of_apply]
  have hiff : (∀ i : Λ, i.1 ∉ X → b i = a i) ↔ (∀ i : Λ, i.1 ∉ X → a i = b i) :=
    ⟨fun h' i hi => (h' i hi).symm, fun h' i hi => (h' i hi).symm⟩
  by_cases hcond : ∀ i : Λ, i.1 ∉ X → a i = b i
  · rw [ite_eq_left_iff.mpr (fun hn => absurd (hiff.mpr hcond) hn),
        ite_eq_left_iff.mpr (fun hn => absurd hcond hn)]
  · rw [ite_eq_right_iff.mpr (fun h' => absurd (hiff.mp h') hcond),
        ite_eq_right_iff.mpr (fun h' => absurd h' hcond), star_zero]

lemma embedOp_isHermitian {d q : ℕ} {X Λ : Finset (Site d)} (h : X ⊆ Λ)
    {A : Op d q X} (hA : A.IsHermitian) : (embedOp h A).IsHermitian := by
  change (embedOp h A)ᴴ = embedOp h A
  rw [embedOp_conjTranspose, hA.eq]

lemma embedOp_mul {d q : ℕ} {X Λ : Finset (Site d)} (h : X ⊆ Λ) (A B : Op d q X) :
    embedOp h (A * B) = embedOp h A * embedOp h B := by
  ext a b
  simp only [embedOp, Matrix.of_apply, Matrix.mul_apply]
  by_cases hab : ∀ i : Λ, i.1 ∉ X → a i = b i
  · rw [ite_eq_left_iff.mpr (fun hn => absurd hab hn)]
    let f : Config d q X → Config d q Λ := fun k i =>
      if hi : i.1 ∈ X then k ⟨i.1, hi⟩ else a i
    have hf_inj : Function.Injective f := by
      intro k₁ k₂ hEq
      funext x
      have hx := congrFun hEq ⟨x.1, h x.2⟩
      simpa [f, x.2] using hx
    have hsum_eq :
        ∑ c : Config d q Λ,
          (if ∀ i : Λ, i.1 ∉ X → a i = c i then
            A (fun x => a ⟨x.1, h x.2⟩) (fun x => c ⟨x.1, h x.2⟩) else 0) *
          (if ∀ i : Λ, i.1 ∉ X → c i = b i then
            B (fun x => c ⟨x.1, h x.2⟩) (fun x => b ⟨x.1, h x.2⟩) else 0) =
        ∑ k : Config d q X,
          A (fun x => a ⟨x.1, h x.2⟩) k * B k (fun x => b ⟨x.1, h x.2⟩) := by
      have hsub :
          ∑ c ∈ Finset.univ.image f,
            (if ∀ i : Λ, i.1 ∉ X → a i = c i then
              A (fun x => a ⟨x.1, h x.2⟩) (fun x => c ⟨x.1, h x.2⟩) else 0) *
            (if ∀ i : Λ, i.1 ∉ X → c i = b i then
              B (fun x => c ⟨x.1, h x.2⟩) (fun x => b ⟨x.1, h x.2⟩) else 0) =
          ∑ c : Config d q Λ,
            (if ∀ i : Λ, i.1 ∉ X → a i = c i then
              A (fun x => a ⟨x.1, h x.2⟩) (fun x => c ⟨x.1, h x.2⟩) else 0) *
            (if ∀ i : Λ, i.1 ∉ X → c i = b i then
              B (fun x => c ⟨x.1, h x.2⟩) (fun x => b ⟨x.1, h x.2⟩) else 0) := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro c _ hc_not
        have hnot : ¬ ∀ i : Λ, i.1 ∉ X → a i = c i := by
          intro hac
          apply hc_not
          refine Finset.mem_image.mpr ⟨fun x => c ⟨x.1, h x.2⟩, Finset.mem_univ _, ?_⟩
          funext i
          dsimp only [f]
          split_ifs with hi
          · rfl
          · exact hac i hi
        rw [ite_eq_right_iff.mpr (fun h' => absurd h' hnot), zero_mul]
      rw [← hsub, Finset.sum_image (fun k₁ _ k₂ _ hEq => hf_inj hEq)]
      apply Finset.sum_congr rfl
      intro k _
      have h1 : ∀ i : Λ, i.1 ∉ X → a i = f k i := fun i hi => by simp [f, hi]
      have h2 : ∀ i : Λ, i.1 ∉ X → f k i = b i := fun i hi => by simp [f, hi, hab i hi]
      rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
          ite_eq_left_iff.mpr (fun hn => absurd h2 hn)]
      have hfk : (fun x : X => f k ⟨x.1, h x.2⟩) = k := by
        funext x; simp [f, x.2]
      rw [hfk]
    exact hsum_eq.symm
  · rw [ite_eq_right_iff.mpr (fun h' => absurd h' hab)]
    symm
    apply Finset.sum_eq_zero
    intro c _
    by_cases hac : ∀ i : Λ, i.1 ∉ X → a i = c i
    · have hcb : ¬ ∀ i : Λ, i.1 ∉ X → c i = b i := by
        intro h'; exact hab (fun i hi => (hac i hi).trans (h' i hi))
      rw [ite_eq_right_iff.mpr (fun h' => absurd h' hcb), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h' => absurd h' hac), zero_mul]

lemma inducedHam_isHermitian {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    (Λ : Finset (Site d)) : (inducedHam I Λ).IsHermitian := by
  unfold inducedHam
  change (∑ Z ∈ Λ.powerset.attach, embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1))ᴴ = _
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro Z _
  exact (embedOp_isHermitian _ (I.term_herm Z.1)).eq

lemma incidentTerms_isHermitian {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    (Λ : Finset (Site d)) (x : Site d) : (incidentTerms I Λ x).IsHermitian := by
  unfold incidentTerms
  change (∑ Z ∈ (Λ.powerset.filter (fun Z => x ∈ Z)).attach,
    embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1))ᴴ = _
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro Z _
  exact (embedOp_isHermitian _ (I.term_herm Z.1)).eq

lemma partialInsertionHam_isHermitian {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    (Λ : Finset (Site d)) (y : Site d) (s : ℝ) :
    (partialInsertionHam I Λ y s).IsHermitian := by
  unfold partialInsertionHam
  have h1 := inducedHam_isHermitian I Λ
  have h2 := incidentTerms_isHermitian I Λ y
  change (inducedHam I Λ - (((1 - s : ℝ) : ℂ)) • incidentTerms I Λ y)ᴴ = _
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, h1.eq, h2.eq]

/-! ### Unitality of the Gaussian CKG Heisenberg generator (`L[D](1) = 0`) -/

lemma ckgLHeisCoupling_one {n : Type*} [Fintype n] [DecidableEq n]
    (D u : Matrix n n ℂ) : ckgLHeisCoupling D u 1 = 0 := by
  unfold ckgLHeisCoupling ckgR_op
  change Complex.I • (ckgHc_op D u * 1 - 1 * ckgHc_op D u) +
    ckgJumpHeisMap D u 1 +
    (-(1 / 2 : ℂ)) • (ckgJumpHeisMap D u 1 * 1 + 1 * ckgJumpHeisMap D u 1) = 0
  ext i j
  simp only [Matrix.mul_one, Matrix.one_mul, sub_self, smul_zero, zero_add,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
  ring

lemma ckgLHeisSite_one {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ)
    {x : Site d} (hx : x ∈ Λ) : ckgLHeisSite D hx 1 = 0 := by
  unfold ckgLHeisSite
  simp [LinearMap.sum_apply, ckgLHeisCoupling_one]

lemma ckgLHeis_one {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ) :
    ckgLHeis D 1 = 0 := by
  unfold ckgLHeis
  simp [LinearMap.sum_apply, ckgLHeisSite_one]

/-! ### Basic `hsNorm` properties -/

lemma hsNorm_nonneg_mat {n : Type*} [Fintype n] (Y : Matrix n n ℂ) : 0 ≤ hsNorm Y :=
  Real.sqrt_nonneg _

lemma hsNorm_sq {n : Type*} [Fintype n] (Y : Matrix n n ℂ) :
    (hsNorm Y) ^ 2 = Complex.re (Yᴴ * Y).trace :=
  Real.sq_sqrt (matHsNormSq_nonneg Y)

end QuantumThermalization
