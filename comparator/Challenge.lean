-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Defs.Lattice
public import QuantumThermalization.Defs.CoreTypes
public import QuantumThermalization.Defs.SpinAlgebra
public import QuantumThermalization.Defs.GaussianCKG
public import QuantumThermalization.Defs.ExternalInputs

public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

theorem core_lattice_and_coloring :
    (∀ (d : ℕ) (x y z : Site d),
      l1Dist x x = 0 ∧ l1Dist x y = l1Dist y x ∧
      l1Dist x z ≤ l1Dist x y + l1Dist y z ∧ (l1Dist x y = 0 ↔ x = y)) ∧
    (∀ (d : ℕ) (X E : Finset (Site d)), X.Nonempty → E.Nonempty →
      (∀ x ∈ X, ∀ e ∈ E, setDist X E ≤ l1Dist x e) ∧
      (∃ x ∈ X, ∃ e ∈ E, l1Dist x e = setDist X E)) ∧
    (∀ (d : ℕ) (Λ : Finset (Site d)) (x : Site d) (r : ℕ),
      (ball Λ x r).card ≤ (2 * r + 1) ^ d) ∧
    (∀ (d : ℕ) (Λ S : Finset (Site d)) (r : ℕ),
      (nbhd Λ S r).card ≤ S.card * (2 * r + 1) ^ d) ∧
    (∀ (d M : ℕ), 0 < M →
      (∀ (x y : Site d), x ≠ y → colorKey M x = colorKey M y → M ≤ l1Dist x y) ∧
      (∀ (Λ : Finset (Site d)), (Λ.image (colorKey M)).card ≤ M ^ d)) ∧
    (∀ (d : ℕ), ∃ S_lat : ℝ, 0 < S_lat ∧
      ∀ (Λ : Finset (Site d)) (y : Site d),
        ∑ x ∈ Λ, (1 + (l1Dist x y : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) ≤ S_lat) := by
  sorry

theorem core_gaussian_ckg_algebra :
    (∀ (c₀ k l z : ℝ),
      ckgGamma z * ckgFilter c₀ (-k) z * ckgFilter c₀ (-l) z =
        Real.exp ((k + l) / 2) *
          (ckgGamma (-z - 1) * ckgFilter c₀ k (-z - 1) * ckgFilter c₀ l (-z - 1))) ∧
    (∀ (c₀ k l : ℝ),
      ckgOverlap c₀ (-k) (-l) = Real.exp ((k + l) / 2) * ckgOverlap c₀ k l) ∧
    (∀ (a : ℝ),
      Real.exp (-a / 4) * (1 + Real.tanh (a / 4)) / 2 = ckgSechHalf a ∧
      Real.exp (a / 4) * (1 - Real.tanh (a / 4)) / 2 = ckgSechHalf a) ∧
    (∀ (s t I_neg_s_t I_s_neg_t : ℝ),
      I_neg_s_t = Real.exp ((s - t) / 2) * I_s_neg_t →
      -ckgSechHalf (s + t) *
        (Real.exp (t / 2) * I_neg_s_t + Real.exp (-t / 2) * I_s_neg_t) =
        -Real.exp ((t - s) / 4) * I_neg_s_t) ∧
    (∀ (r z ξ : ℝ),
      Real.exp (r * ξ) * Real.exp (-(ξ - z) ^ 2 / 4) =
        Real.exp (r * z + r ^ 2) * Real.exp (-(ξ - (z + 2 * r)) ^ 2 / 4)) ∧
    (∀ (u u' : ℝ), u ≠ u' →
      -(1 / 2 : ℝ) * Real.exp (-(u + u') / 4) * ckgSinhc ((u - u') / 4) =
        (Real.exp (-u / 2) - Real.exp (-u' / 2)) / (u - u')) ∧
    (∀ (u u' : ℝ),
      (1 / 2 : ℝ) * (Real.exp (-u / 2) + Real.exp (-u' / 2)) *
        (Real.cosh ((u - u') / 4))⁻¹ = Real.exp (-(u + u') / 4)) ∧
    (∀ (a : ℝ),
      Real.exp a * (Real.cosh a)⁻¹ = 1 + Real.tanh a ∧
      Real.exp (-a) * (Real.cosh a)⁻¹ = 1 - Real.tanh a) := by
  sorry

theorem core_log_replacement_powers_stormer_and_renyi :
    (∀ (L s : ℝ), 0 ≤ L → |s| ≤ L → |s| ≤ (2 + L) * |1 - Real.exp (-s / 2)|) ∧
    (∀ (L s : ℝ), 2 ≤ L → L ≤ |s| →
      s ^ 2 ≤ L ^ 2 * Real.exp (-L) * (Real.exp s + Real.exp (-s))) ∧
    (∀ (m k : ℕ) (w : Fin m → Fin k → ℝ) (p : Fin m → ℝ) (t : Fin k → ℝ) (L M : ℝ),
      2 ≤ L → 0 ≤ M →
      (∀ i j, 0 ≤ w i j) → (∀ i, 0 ≤ p i) → (∀ j, 0 < t j) →
      (∀ i j, p i = 0 → w i j = 0) →
      (∑ i : Fin m, ∑ j : Fin k, w i j * (p i / t j)) ≤ M →
      (∑ i : Fin m, ∑ j : Fin k, w i j * (t j / p i)) ≤ 1 →
      ∑ i : Fin m, ∑ j : Fin k, w i j * (Real.log (p i / t j)) ^ 2 ≤
        (2 + L) ^ 2 *
          (∑ i : Fin m, ∑ j : Fin k, w i j * (1 - Real.sqrt (t j / p i)) ^ 2) +
        L ^ 2 * Real.exp (-L) * (M + 1)) ∧
    (∀ (m k : ℕ) (w : Fin m → Fin k → ℝ) (y : Fin m → ℝ) (s : Fin k → ℝ),
      (∀ i j, 0 ≤ w i j) → (∑ i : Fin m, ∑ j : Fin k, w i j = 1) →
      (∀ i, 0 ≤ y i) → (∀ j, 0 < s j) →
      (∀ i j, y i = 0 → w i j = 0) →
      -2 * Real.log (∑ i : Fin m, ∑ j : Fin k, w i j * (Real.sqrt (s j) / y i)) ≤
        ∑ i : Fin m, ∑ j : Fin k, w i j * Real.log (y i ^ 2 / s j)) ∧
    (∀ (m : ℕ) (p t : Matrix (Fin m) (Fin m) ℂ) (hp : p.PosSemidef) (ht : t.PosSemidef),
      (((hp.isHermitian.cfc Real.sqrt) - (ht.isHermitian.cfc Real.sqrt)) ^ 2).trace.re ≤
        ∑ i : Fin m, |(hp.isHermitian.sub ht.isHermitian).eigenvalues i|) := by
  sorry

theorem core_rank_doubling_and_local_log_scale :
    (∀ (x y : ℝ), x ≠ y →
      fEntDivDiff x y ≤ 2 * Real.log (max (x ^ 2) (y ^ 2)) + 6) ∧
    (∀ (x : ℝ), x ≠ 0 →
      fEntDivDiff x x = 2 * Real.log (x ^ 2) + 6) ∧
    (∀ (m : ℕ) (u v w : Fin m → ℝ),
      Antitone w → (∑ i : Fin m, u i = ∑ i : Fin m, v i) →
      (∀ k : Fin m, (∑ i ∈ Finset.univ.filter (fun i => k < i), v i) ≤
        ∑ i ∈ Finset.univ.filter (fun i => k < i), u i) →
      ∑ i : Fin m, u i * w i ≤ ∑ i : Fin m, v i * w i) ∧
    (∀ (m : ℕ) (v p : Fin m → ℝ) (a : ℝ),
      0 < a → (∀ i, 0 ≤ v i) → (∀ i, 0 < p i) →
      (∑ i : Fin m, v i = a) → (∑ i : Fin m, p i = 1) →
      ∑ i : Fin m, v i * Real.log (p i) ≤ ∑ i : Fin m, v i * Real.log (v i / a)) ∧
    (∀ (m : ℕ) (s : ℕ → ℝ) (a : ℝ),
      0 < a → (∑ j : Fin (2 * m), (s j.val) ^ 2 = a) →
      ∑ i : Fin m,
        ((s (2 * i.val)) ^ 2 + (s (2 * i.val + 1)) ^ 2) *
          Real.log (((s (2 * i.val)) ^ 2 + (s (2 * i.val + 1)) ^ 2) / a) ≤
        (∑ j : Fin (2 * m), (s j.val) ^ 2 * Real.log ((s j.val) ^ 2 / a)) +
          a * Real.log 2) ∧
    (∀ (q : ℕ) (C_h C_b C_M C_s c₁ c_a : ℝ) (k : ℕ),
      1 ≤ q → 0 < C_h → 0 < C_b → 0 < C_M → 0 < C_s → 0 < c₁ → 0 < c_a →
      ∃ c c₀ L₀ : ℝ, 0 < c ∧ 0 < c₀ ∧ 1 ≤ L₀ ∧
        ∀ (L : ℝ) (b : ℕ), L₀ ≤ L → (b : ℝ) ≤ c₀ * L →
          let h := Real.exp (-c₁ * L / 3)
          let x := Real.exp (-(L ^ 3))
          let η := C_h * (1 + L) ^ k * h + C_b * (b : ℝ) * Real.exp (-c₁ * L) / h +
            C_M * Real.exp (C_M * L ^ 2) * x / h ^ 2 +
            C_s * x⁻¹ * Real.exp (-c_a * L ^ 4) +
            C_s * Real.exp (C_M * L ^ 2 - 2 * Real.pi * (L ^ 3 - 1))
          (1 + 2 * (2 : ℝ) ^ (2 * q * b)) * η ≤ Real.exp (-c * L)) := by
  sorry

theorem core_sparse_product_and_multiscale_lift :
    (∀ (α : Type) [DecidableEq α] (Λ : Finset α) (centers : List α)
      (C₂ : ℝ) (w : α → α → ℝ) (phi d0 : α → ℝ),
      centers.Nodup → (∀ x ∈ centers, x ∈ Λ) →
      0 ≤ C₂ → (∀ x y, 0 ≤ w x y) → (∀ y, 0 ≤ phi y) → (∀ y, 0 ≤ d0 y) →
      (∀ x ∈ centers, (∑ x' ∈ centers.toFinset.erase x,
        C₂ * (∑ z ∈ Λ, w x z * w x' z)) ≤ 1 / 2) →
      (∀ x ∈ centers, C₂ * (∑ y ∈ Λ, phi y * w x y) ≤ 1) →
      let step (v : α → ℝ) (x : α) (y : α) : ℝ :=
        v y + C₂ * w x y * (∑ z ∈ Λ, w x z * v z)
      let finalVec := centers.foldl step d0
      (∑ y ∈ Λ, phi y * finalVec y) ≤
        (∑ y ∈ Λ, phi y * d0 y) +
        2 * (∑ x ∈ centers.toFinset, ∑ z ∈ Λ, w x z * d0 z)) ∧
    (∀ (p : ℕ) (a C₀ c₀ h₀ : ℝ),
      1 ≤ p → 0 < a → 0 < C₀ → 0 < c₀ → 0 ≤ h₀ →
      ∃ R₀ C' c' : ℝ, 1 ≤ R₀ ∧ 0 < C' ∧ 0 < c' ∧
        ∀ (h : ℕ → ℝ),
          h 0 ≤ h₀ → (∀ k, 0 ≤ h k) →
          (∀ k, let R := fun j : ℕ => (2 : ℝ) ^ j * R₀
                let δ := fun j : ℕ => Real.exp (-a * (R j) ^ p)
                h (k + 1) ≤ C₀ * Real.exp (-c₀ * R k) + 2 * h k * (δ k) ^ 3 +
                  6 * δ k * (∑ j ∈ Finset.range k, (δ j)⁻¹ * h j)) →
          ∀ k, h k ≤ C' * Real.exp (-c' * ((2 : ℝ) ^ k * R₀))) := by
  sorry

theorem core_excitation_comparison_and_entropy_splitting :
    (∀ (d : ℕ) (Λ : Finset (Site d)) (E : CommutingExcitationSpace d Λ) (s : ℕ) (v : E.V),
      (∀ x ∈ Λ, E.Q x (E.ballExc x s v) = E.Q x v) ∧
      (∀ x ∈ Λ, E.normSq (E.ballExc x s v) ≤ ∑ i ∈ ball Λ x s, E.normSq (E.Q i v)) ∧
      (∑ x ∈ Λ, E.normSq (E.ballExc x s v)) ≤ ((2 * s + 1) ^ d : ℝ) * E.numEnergy v) ∧
    (∀ (d : ℕ) (θ C_star C_tail c_tail : ℝ),
      0 < θ → θ ≤ 1 → 0 < C_star → 0 < C_tail → 0 < c_tail →
      ∀ (R_of_p : ℝ → ℕ),
        (∀ p : ℝ, 0 < p → 1 ≤ R_of_p p) →
        ∃ C_cmp : ℝ, 0 < C_cmp ∧
          ∀ (Λ : Finset (Site d)) (E : CommutingExcitationSpace d Λ)
            (eSite : Site d → E.V → ℝ),
            (∀ x v, 0 ≤ eSite x v) →
            (∀ (p : ℝ), 0 < p → ∀ (R : ℕ), R_of_p p ≤ R → ∀ x ∈ Λ, ∀ v : E.V,
              E.normSq (E.Q x v) ≤
                2 * (R : ℝ) ^ (-p) * E.normSq v +
                2 * Real.exp (C_star * (R : ℝ) ^ (6 * d)) * ∑ j ∈ ball Λ x R, eSite j v) →
            (∀ (R s : ℕ), 2 * R ≤ s → ∀ v : E.V,
              ∑ x ∈ Λ, ∑ j ∈ ball Λ x R, eSite j (E.ballExc x s v) ≤
                C_tail * ((2 * R + 1) ^ d : ℝ) *
                  ((∑ j ∈ Λ, eSite j v) +
                    Real.exp (-c_tail * (s : ℝ) ^ θ) * E.numEnergy v)) →
            ∀ v : E.V, E.numEnergy v ≤ C_cmp * ∑ x ∈ Λ, eSite x v) ∧
    (∀ (d : ℕ) (p₀ C_dec : ℝ), ((d + 1 : ℕ) : ℝ) < p₀ → 0 < C_dec →
      ∃ C_act : ℝ, 0 < C_act ∧
        ∀ (ι : Type) [DecidableEq ι] (I : Finset ι) (Λ : Finset (Site d))
          (E : CommutingExcitationSpace d Λ) (center : ι → Site d) (w : ι → ℝ)
          (T_normSq : ι → ℝ) (Msq C_cmp E_val : ℝ),
          0 ≤ C_cmp → 0 ≤ E_val → 0 ≤ Msq →
          (∀ l ∈ I, center l ∈ Λ) →
          (∀ x ∈ Λ, (∑ l ∈ I.filter (fun l => center l = x), (w l) ^ 2) ≤ Msq) →
          (∀ v : E.V, E.numEnergy v ≤ C_cmp * E_val →
            (∀ l ∈ I, ∃ L_cut : ℕ,
              T_normSq l ≤ C_dec * (w l) ^ 2 *
                ∑ s ∈ Finset.range L_cut,
                  (1 + (s : ℝ)) ^ (-p₀) * E.normSq (E.ballExc (center l) s v)) →
            ∑ l ∈ I, T_normSq l ≤ C_act * C_cmp * Msq * E_val)) ∧
    (∀ (d : ℕ) (Λ : Finset (Site d)) (E : CommutingExcitationSpace d Λ)
      (Fent : E.V → ℝ) (gradF : E.V → E.V) (A_grad B_grad L_leaf : ℝ) (r : ℕ),
      0 ≤ A_grad → 0 ≤ B_grad → 0 ≤ L_leaf →
      Fent 0 = 0 → (∀ (c : ℝ) (v : E.V), Fent (c • v) = c ^ 2 * Fent v) →
      Fent E.omega = 0 → gradF E.omega = 0 → gradF (-E.omega) = 0 →
      (∀ X Z : E.V,
        Fent (X + Z) ≤
          Fent X +
          (if E.norm X = 0 then 0 else 2 * E.norm X * E.inner Z (gradF ((E.norm X)⁻¹ • X))) +
          Fent Z + (2 + Real.log 2) * E.normSq Z) →
      (∀ i ∈ Λ, ∀ X : E.V, E.P i X = X → E.norm X = 1 →
        E.norm (E.Q i (gradF X)) ≤
          A_grad * Real.sqrt (∑ j ∈ ball Λ i r, E.normSq (E.Q j X)) + B_grad) →
      (∀ S : Finset (Site d), S ⊆ Λ → ∀ V : E.V,
        (∀ i ∈ S, E.Q i V = V) → (∀ i ∈ Λ \ S, E.P i V = V) → E.norm V = 1 →
        Fent V ≤ L_leaf * (S.card : ℝ)) →
      ∀ v : E.V,
        Fent v ≤
          (L_leaf + 2 * (2 + Real.log 2) + A_grad * (1 + ((2 * r + 1) ^ d : ℝ)) +
            B_grad * (Λ.card : ℝ)) * E.numEnergy v) ∧
    (∀ (D_in D_out a : ℝ), 0 ≤ D_in → 0 ≤ D_out → 0 < a →
      (∀ ε : ℝ, 0 < ε →
        ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ m : ℕ, M₀ ≤ m →
          2 * (-(m : ℝ) * ε) ≤
            a * ((m : ℝ) * (D_in + 3 * ε)) - (m : ℝ) * (D_out - 2 * ε)) →
      D_out ≤ a * D_in) := by
  sorry

theorem core_sitewise_ckg_stationarity_and_detailed_balance :
    ∀ {n : Type*} [Fintype n] [DecidableEq n] (D u : Matrix n n ℂ),
      D.IsHermitian → u.IsHermitian →
      ckgLStarCoupling D u (gibbsState D) = 0 ∧
      (∀ O : Matrix n n ℂ, (gibbsState D * ckgLHeisCoupling D u O).trace = 0) ∧
      (∀ X Y : Matrix n n ℂ,
        hsInner X (ckgParentCoupling D u Y) = hsInner (ckgParentCoupling D u X) Y) ∧
      (∀ v z : ℝ, ckgBCoupling D u v z (gibbsPurif D) = 0) := by
  sorry

theorem lem_1_2_local_estimates {d q r₀ : ℕ} {J : ℝ}
    (LR : LiebRobinsonInputs d q r₀ J) (FA : ClassicalFourierInputs)
    (CDL : CitedCKGAndCDL d q r₀ J) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      (∀ (I : Interaction d q r₀ J) (Λ E : Finset (Site d)) (hE : E ⊆ Λ)
        (x : Site d) (hx : x ∈ Λ) (r : ℕ) (K : Op d q E),
        K.IsHermitian → Disjoint (ball Λ x r) E →
        let D := inducedHam I Λ + embedOp hE K
        let DB := embedOp (Finset.filter_subset _ _) (inducedHam I (ball Λ x r))
        (∀ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
          MeasureTheory.Integrable (fun p : ℝ × ℝ =>
            ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2)) ^ 2) ∧
          MeasureTheory.Integrable (fun p : ℝ × ℝ =>
            ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2 -
              ckgBLin DB hx u p.1 p.2)) ^ 2)) ∧
        Real.sqrt (∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
          ∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2)) ^ 2) ≤ C ∧
        Real.sqrt (∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
          ∫ p : ℝ × ℝ, ckgMuDensity p *
            (superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DB hx u p.1 p.2)) ^ 2) ≤
          C * Real.exp (-c * (r : ℝ))) ∧
      (∀ (I : Interaction d q r₀ J) (Λ E : Finset (Site d)) (hE : E ⊆ Λ)
        (x : Site d) (hx : x ∈ Λ) (r : ℕ) (K : Op d q E),
        K.IsHermitian → Disjoint (ball Λ x r) E →
        let D := inducedHam I Λ + embedOp hE K
        let DB := embedOp (Finset.filter_subset _ _) (inducedHam I (ball Λ x r))
        superOpCBNorm (ckgLHeisSite D hx) ≤ C ∧
        superOpCBNorm (ckgLHeisSite D hx - ckgLHeisSite DB hx) ≤ C * Real.exp (-c * (r : ℝ))) ∧
      (∀ (I : Interaction d q r₀ J) (Λ X : Finset (Site d)) (hX : X ⊆ Λ) (O : Op d q X)
        (y : Site d) (hy : y ∈ Λ) (W : Op d q {y}) (t : ℝ),
        IsUnitaryMat W →
        let D := inducedHam I Λ
        let Wy := embedOp (Finset.singleton_subset_iff.mpr hy) W
        (0 ≤ t →
          opNorm (evolveHeis D t (embedOp hX O) * Wy - Wy * evolveHeis D t (embedOp hX O)) ≤
            C * opNorm O * ∑ z ∈ X, Real.exp (C * t - c * (l1Dist z y : ℝ))) ∧
        opNorm (alphaConj D (Complex.I * (t : ℂ)) (embedOp hX O) * Wy -
          Wy * alphaConj D (Complex.I * (t : ℂ)) (embedOp hX O)) ≤
          C * opNorm O * ∑ z ∈ X, Real.exp (C * |t| - c * (l1Dist z y : ℝ))) := by
  sorry

theorem lem_2_1_local_logarithm_test {d q r₀ : ℕ} {J : ℝ}
    (LR : LiebRobinsonInputs d q r₀ J) (FA : ClassicalFourierInputs)
    (QI : QuantumInfoInputs d q) (CDL : CitedCKGAndCDL d q r₀ J) :
    ∃ c c₀ L₀ : ℝ, 0 < c ∧ 0 < c₀ ∧ 1 ≤ L₀ ∧
      ∀ (I : Interaction d q r₀ J) (Λ B Bplus : Finset (Site d)) (hB : B ⊆ Λ)
        (_hBp : IsAdmissibleBPlus I Λ B Bplus) (L : ℝ) (Y : Op d q Λ),
        L₀ ≤ L → 1 ≤ B.card → (B.card : ℝ) ≤ c₀ * L →
        hsNorm Y = 1 →
        let D := inducedHam I Λ
        ckgDirichletOn hB D Y ≤ Real.exp (-(L ^ 6)) →
        let ν := Y * Yᴴ
        let ε := Real.exp (-(L ^ 4))
        let ρ := ((1 - 2 * ε : ℝ) : ℂ) • ν +
          (ε : ℂ) • twirlOp Bplus ν +
          ((ε / ((2 : ℝ) ^ (q * Λ.card)) : ℝ) : ℂ) • (1 : Op d q Λ)
        let T := matLog ρ + D
        let W := T - twirlOp B T
        trNorm (W * ρ) ≤ Real.exp (-c * L) ∧
        ∃ K : Op d q (Λ \ B), K.IsHermitian ∧
          trNorm (ν - gibbsState (D - embedOp Finset.sdiff_subset K)) ≤ Real.exp (-c * L) := by
  sorry

theorem lem_2_2_one_insertion {d q r₀ : ℕ} {J : ℝ}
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
  sorry

theorem lem_3_1_ordered_sparse_products {d q : ℕ} :
    (∀ (C c θ : ℝ), 0 < C → 0 < c → 0 < θ → θ ≤ 1 →
      ∃ (sep : ℕ), 1 ≤ sep ∧
        ∀ (M_cls : ℕ), 1 ≤ M_cls →
          ∃ (C' c' : ℝ), 0 < C' ∧ 0 < c' ∧
            ∀ (Λ S : Finset (Site d)) (hS : S ⊆ Λ) (classes : List (List (Site d))),
              classes.length ≤ M_cls →
              (∀ cls ∈ classes, cls.Nodup ∧ (∀ x ∈ cls, x ∈ Λ) ∧
                (∀ x ∈ cls, ∀ y ∈ cls, x ≠ y → sep ≤ l1Dist x y)) →
              let centers := classes.flatten
              (∀ (V Vinv : Site d → SuperOp d q Λ),
                (∀ x ∈ centers, IsDoubledUnitary (V x) ∧ IsDoubledUnitary (Vinv x) ∧
                  (V x).comp (Vinv x) = LinearMap.id ∧ (Vinv x).comp (V x) = LinearMap.id) →
                (∀ x ∈ centers, ∀ r : ℕ, ∃ Vr : SuperOp d q Λ,
                  IsDoubledUnitary Vr ∧
                  SuperOpSupportedIn (ball Λ x r) (Finset.filter_subset _ _) Vr ∧
                  superOpHSNorm (V x - Vr) ≤ C * Real.exp (-c * (r : ℝ) ^ θ)) →
                let U := centers.foldl (fun acc x => (V x).comp acc) LinearMap.id
                let Uinv := centers.reverse.foldl (fun acc x => (Vinv x).comp acc) LinearMap.id
                ∀ (Φ : SuperOp d q Λ), SuperOpSupportedIn S hS Φ → ∀ (r : ℕ),
                  (∃ Ψ₁ : SuperOp d q Λ,
                    SuperOpSupportedIn (nbhd Λ S r) (Finset.filter_subset _ _) Ψ₁ ∧
                    superOpHSNorm ((Uinv.comp (Φ.comp U)) - Ψ₁) ≤
                      C' * (S.card : ℝ) * superOpHSNorm Φ * Real.exp (-c' * (r : ℝ) ^ θ)) ∧
                  (∃ Ψ₂ : SuperOp d q Λ,
                    SuperOpSupportedIn (nbhd Λ S r) (Finset.filter_subset _ _) Ψ₂ ∧
                    superOpHSNorm ((U.comp (Φ.comp Uinv)) - Ψ₂) ≤
                      C' * (S.card : ℝ) * superOpHSNorm Φ * Real.exp (-c' * (r : ℝ) ^ θ))) ∧
              (∀ (W : Site d → Op d q Λ),
                (∀ x ∈ centers, IsUnitaryMat (W x)) →
                (∀ x ∈ centers, ∀ r : ℕ, ∃ Wr : Op d q (ball Λ x r),
                  IsUnitaryMat Wr ∧
                  opNorm (W x - embedOp (Finset.filter_subset _ _) Wr) ≤
                    C * Real.exp (-c * (r : ℝ) ^ θ)) →
                let U_phys := centers.foldl (fun acc x => W x * acc) 1
                ∀ (O : Op d q S) (r : ℕ),
                  (∃ O₁ : Op d q (nbhd Λ S r),
                    opNorm (U_physᴴ * embedOp hS O * U_phys -
                      embedOp (Finset.filter_subset _ _) O₁) ≤
                      C' * (S.card : ℝ) * opNorm O * Real.exp (-c' * (r : ℝ) ^ θ)) ∧
                  (∃ O₂ : Op d q (nbhd Λ S r),
                    opNorm (U_phys * embedOp hS O * U_physᴴ -
                      embedOp (Finset.filter_subset _ _) O₂) ≤
                      C' * (S.card : ℝ) * opNorm O * Real.exp (-c' * (r : ℝ) ^ θ)))) ∧
    (∀ (p_out : ℝ), 0 < p_out →
      ∃ (p_in : ℝ), p_out < p_in ∧
        ∀ (C : ℝ), 0 < C →
          ∃ (sep : ℕ), 1 ≤ sep ∧
            ∀ (M_cls : ℕ), 1 ≤ M_cls →
              ∃ (C' : ℝ), 0 < C' ∧
                ∀ (Λ S : Finset (Site d)) (hS : S ⊆ Λ) (classes : List (List (Site d))),
                  classes.length ≤ M_cls →
                  (∀ cls ∈ classes, cls.Nodup ∧ (∀ x ∈ cls, x ∈ Λ) ∧
                    (∀ x ∈ cls, ∀ y ∈ cls, x ≠ y → sep ≤ l1Dist x y)) →
                  let centers := classes.flatten
                  (∀ (V Vinv : Site d → SuperOp d q Λ),
                    (∀ x ∈ centers, IsDoubledUnitary (V x) ∧ IsDoubledUnitary (Vinv x) ∧
                      (V x).comp (Vinv x) = LinearMap.id ∧ (Vinv x).comp (V x) = LinearMap.id) →
                    (∀ x ∈ centers, ∀ r : ℕ, ∃ Vr : SuperOp d q Λ,
                      IsDoubledUnitary Vr ∧
                      SuperOpSupportedIn (ball Λ x r) (Finset.filter_subset _ _) Vr ∧
                      superOpHSNorm (V x - Vr) ≤ C * (1 + (r : ℝ)) ^ (-p_in)) →
                    let U := centers.foldl (fun acc x => (V x).comp acc) LinearMap.id
                    let Uinv := centers.reverse.foldl (fun acc x => (Vinv x).comp acc) LinearMap.id
                    ∀ (Φ : SuperOp d q Λ), SuperOpSupportedIn S hS Φ → ∀ (r : ℕ),
                      (∃ Ψ₁ : SuperOp d q Λ,
                        SuperOpSupportedIn (nbhd Λ S r) (Finset.filter_subset _ _) Ψ₁ ∧
                        superOpHSNorm ((Uinv.comp (Φ.comp U)) - Ψ₁) ≤
                          C' * (S.card : ℝ) * superOpHSNorm Φ * (1 + (r : ℝ)) ^ (-p_out)) ∧
                      (∃ Ψ₂ : SuperOp d q Λ,
                        SuperOpSupportedIn (nbhd Λ S r) (Finset.filter_subset _ _) Ψ₂ ∧
                        superOpHSNorm ((U.comp (Φ.comp Uinv)) - Ψ₂) ≤
                          C' * (S.card : ℝ) * superOpHSNorm Φ * (1 + (r : ℝ)) ^ (-p_out))) ∧
                  (∀ (W : Site d → Op d q Λ),
                    (∀ x ∈ centers, IsUnitaryMat (W x)) →
                    (∀ x ∈ centers, ∀ r : ℕ, ∃ Wr : Op d q (ball Λ x r),
                      IsUnitaryMat Wr ∧
                      opNorm (W x - embedOp (Finset.filter_subset _ _) Wr) ≤
                        C * (1 + (r : ℝ)) ^ (-p_in)) →
                    let U_phys := centers.foldl (fun acc x => W x * acc) 1
                    ∀ (O : Op d q S) (r : ℕ),
                      (∃ O₁ : Op d q (nbhd Λ S r),
                        opNorm (U_physᴴ * embedOp hS O * U_phys -
                          embedOp (Finset.filter_subset _ _) O₁) ≤
                          C' * (S.card : ℝ) * opNorm O * (1 + (r : ℝ)) ^ (-p_out)) ∧
                      (∃ O₂ : Op d q (nbhd Λ S r),
                        opNorm (U_phys * embedOp hS O * U_physᴴ -
                          embedOp (Finset.filter_subset _ _) O₂) ≤
                          C' * (S.card : ℝ) * opNorm O * (1 + (r : ℝ)) ^ (-p_out)))) := by
  sorry

theorem lem_3_2_local_infinitesimal_lift {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (LR : LiebRobinsonInputs d q r₀ J) (FA : ClassicalFourierInputs)
    (QI : QuantumInfoInputs d q) (SF : SpectralFlowInputs)
    (CDL : CitedCKGAndCDL d q r₀ J) (hScreen : HasExpScreening Fam) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
        ∀ (x : Site d), x ∈ Λ →
          let Ω (s : ℝ) : Op d q Λ := gibbsPurif (partialInsertionHam I Λ x s)
          ∃ G : ℝ → SuperOp d q Λ,
            (∀ X : Op d q Λ, ContinuousOn (fun s => G s X) (Set.Icc (0 : ℝ) 1)) ∧
            (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Ω (G s (Ω s)) s) ∧
            (∀ s ∈ Set.Icc (0 : ℝ) 1, PreservesHermitian (G s)) ∧
            (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X Y, hsInner (G s X) Y = -hsInner X (G s Y)) ∧
            (∀ r : ℕ, ∃ Gr : ℝ → SuperOp d q Λ,
              (∀ X : Op d q Λ, ContinuousOn (fun s => Gr s X) (Set.Icc (0 : ℝ) 1)) ∧
              (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X Y, hsInner (Gr s X) Y = -hsInner X (Gr s Y)) ∧
              (∀ s ∈ Set.Icc (0 : ℝ) 1,
                SuperOpSupportedIn (ball Λ x r) (Finset.filter_subset _ _) (Gr s) ∧
                superOpHSNorm (G s - Gr s) ≤
                  C * Real.exp (-c * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹)))) := by
  sorry

theorem thm_3_3_first_transport_unitary {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (LR : LiebRobinsonInputs d q r₀ J) (FA : ClassicalFourierInputs)
    (QI : QuantumInfoInputs d q) (SF : SpectralFlowInputs)
    (CDL : CitedCKGAndCDL d q r₀ J) (hScreen : HasExpScreening Fam) :
    ∃ C c θ : ℝ, 0 < C ∧ 0 < c ∧ 0 < θ ∧ θ ≤ 1 ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
        ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ∃ U Uinv : SuperOp d q Λ,
            IsFirstTransport (partialInsertionHam I Λ y s) C c θ U Uinv := by
  sorry

theorem lem_4_1_low_energy_probe {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (LR : LiebRobinsonInputs d q r₀ J) (FA : ClassicalFourierInputs)
    (QI : QuantumInfoInputs d q) (SF : SpectralFlowInputs)
    (CDL : CitedCKGAndCDL d q r₀ J) (hScreen : HasExpScreening Fam) :
    ∀ (C_u c_u θ_u : ℝ), 0 < C_u → 0 < c_u → 0 < θ_u → θ_u ≤ 1 →
      ∃ C_star : ℝ, 0 < C_star ∧
        ∀ p : ℝ, 0 < p → ∃ R₀ : ℕ, 1 ≤ R₀ ∧
          ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
            ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
              let D := partialInsertionHam I Λ y s
              ∀ (U Uinv : SuperOp d q Λ), IsFirstTransport D C_u c_u θ_u U Uinv →
                ∀ R : ℕ, R₀ ≤ R → ∀ (x : Site d), x ∈ Λ → ∀ (Y : Op d q Λ),
                  hsNorm Y = 1 →
                  ckgDirichletOn (B := ball Λ x R) (Finset.filter_subset _ _) D Y ≤
                    Real.exp (-C_star * (R : ℝ) ^ (6 * d)) →
                  (hsNorm (transportedQ U Uinv x Y)) ^ 2 ≤ (R : ℝ) ^ (-p) := by
  sorry

theorem prop_4_2_excitation_comparison {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (LR : LiebRobinsonInputs d q r₀ J) (FA : ClassicalFourierInputs)
    (QI : QuantumInfoInputs d q) (SF : SpectralFlowInputs)
    (CDL : CitedCKGAndCDL d q r₀ J) (hScreen : HasExpScreening Fam) :
    ∀ (C_u c_u θ_u : ℝ), 0 < C_u → 0 < c_u → 0 < θ_u → θ_u ≤ 1 →
      ∃ (C p₀ : ℝ), 0 < C ∧ ((d + 1 : ℕ) : ℝ) < p₀ ∧
        (∀ (m : ℕ), 1 ≤ m →
          ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
            ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
              let D := partialInsertionHam I Λ y s
              ∀ (U Uinv : SuperOp d q Λ), IsFirstTransport D C_u c_u θ_u U Uinv →
                ∀ (Y : TensorOp m d q Λ),
                  ∑ c : Fin m, ∑ x ∈ Λ,
                    (hsNorm (embedCopySuperOp c (transportedQ U Uinv x) Y)) ^ 2 ≤
                    C * tensorDirichlet (m := m) D Y) ∧
        (∀ (m : ℕ), 1 ≤ m →
          ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
            ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
              let D := partialInsertionHam I Λ y s
              ∀ (ι : Type) [MeasurableSpace ι] (μ : MeasureTheory.Measure ι)
                (copy : ι → Fin m) (center : ι → Site d)
                (T : ι → SuperOp d q Λ) (Msq : ℝ),
                0 ≤ Msq →
                (∀ l, center l ∈ Λ ∧ T l (gibbsPurif D) = 0) →
                (∀ (c : Fin m) (x : Site d), x ∈ Λ →
                  MeasurableSet { l : ι | copy l = c ∧ center l = x } ∧
                  MeasureTheory.IntegrableOn
                    (fun l => (quasilocalNorm p₀ x (T l)) ^ 2)
                    { l : ι | copy l = c ∧ center l = x } μ ∧
                  ∫ l in { l : ι | copy l = c ∧ center l = x },
                    (quasilocalNorm p₀ x (T l)) ^ 2 ∂μ ≤ Msq) →
                ∀ (Y : TensorOp m d q Λ),
                  MeasureTheory.Integrable
                    (fun l => (hsNorm (embedCopySuperOp (copy l) (T l) Y)) ^ 2) μ →
                  ∫ l, (hsNorm (embedCopySuperOp (copy l) (T l) Y)) ^ 2 ∂μ ≤
                    C * Msq * tensorDirichlet (m := m) D Y) := by
  sorry

theorem lem_5_1_local_entropy_gradient {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (QI : QuantumInfoInputs d q) (hScreen : HasExpScreening Fam) :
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
  sorry

theorem lem_6_1_rank_doubling (RD : RankDoublingInputs) :
    ∀ {m : ℕ} (σ X Z₁ : Matrix (Fin m) (Fin m) ℂ),
      σ.PosDef → σ.trace = 1 → X.IsHermitian → Z₁.IsHermitian →
      let dF := if hsNorm X = 0 then 0 else
        let Xhat := ((hsNorm X)⁻¹ : ℂ) • X
        let G := matLog (Xhat * Xhat) * Xhat +
          ((1 / 2 : ℂ)) • ((-matLog σ) * Xhat + Xhat * (-matLog σ))
        2 * hsNorm X * Complex.re (hsInner Z₁ G)
      homEnt σ (X + Z₁) ≤
        homEnt σ X + dF + homEnt σ Z₁ + (2 + Real.log 2) * (hsNorm Z₁) ^ 2 := by
  sorry

theorem lem_6_2_terminal_sector_entropy {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (QI : QuantumInfoInputs d q) (hScreen : HasExpScreening Fam) :
    ∀ (C_u c_u θ_u : ℝ), 0 < C_u → 0 < c_u → 0 < θ_u → θ_u ≤ 1 →
      ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧
        ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
          ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
            let D := partialInsertionHam I Λ y s
            ∀ (U Uinv : SuperOp d q Λ), IsFirstTransport D C_u c_u θ_u U Uinv →
              ∀ (S : Finset (Site d)), S ⊆ Λ → ∀ (V : Op d q Λ),
                V.IsHermitian → hsNorm V = 1 →
                (∀ i ∈ S, transportedQ U Uinv i V = V) →
                (∀ i ∈ Λ \ S, transportedP U Uinv i V = V) →
                homEnt (gibbsState D) V ≤
                  C * (S.card : ℝ) * (1 + Real.log (2 * (Λ.card : ℝ))) ^ k := by
  sorry

theorem prop_6_3_preliminary_polylog_lsi {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (RD : RankDoublingInputs) (LR : LiebRobinsonInputs d q r₀ J)
    (FA : ClassicalFourierInputs) (QI : QuantumInfoInputs d q)
    (SF : SpectralFlowInputs) (CDL : CitedCKGAndCDL d q r₀ J)
    (hScreen : HasExpScreening Fam) :
    (∀ (C_u c_u θ_u : ℝ), 0 < C_u → 0 < c_u → 0 < θ_u → θ_u ≤ 1 →
      ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧
        ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
          ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
            let D := partialInsertionHam I Λ y s
            ∀ (U Uinv : SuperOp d q Λ), IsFirstTransport D C_u c_u θ_u U Uinv →
              ∀ (Y : Op d q Λ), Y.IsHermitian →
                homEnt (gibbsState D) Y ≤
                  C * (1 + Real.log (2 * (Λ.card : ℝ))) ^ k *
                    (∑ x ∈ Λ, (hsNorm (transportedQ U Uinv x Y)) ^ 2) ∧
                (∑ x ∈ Λ, (hsNorm (transportedQ U Uinv x Y)) ^ 2) ≤
                  C * ckgDirichlet D Y) ∧
    (∃ C' k' : ℝ, 0 < C' ∧ 0 ≤ k' ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
        ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          let D := partialInsertionHam I Λ y s
          ∀ (Y : Op d q Λ), Y.IsHermitian →
            homEnt (gibbsState D) Y ≤
              C' * (1 + Real.log (2 * (Λ.card : ℝ))) ^ k' * ckgDirichlet D Y) := by
  sorry

theorem lem_7_1_regional_relaxation_and_poisson {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (RD : RankDoublingInputs) (LR : LiebRobinsonInputs d q r₀ J)
    (FA : ClassicalFourierInputs) (QI : QuantumInfoInputs d q)
    (SF : SpectralFlowInputs) (CDL : CitedCKGAndCDL d q r₀ J)
    (hScreen : HasExpScreening Fam) :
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
              ∀ R : ℕ, ∃ PR : Op d q (ball Λ x R),
                opNorm (P - embedOp (Finset.filter_subset _ _) PR) ≤
                  C_p * Real.exp (-c_p * (R : ℝ) ^ θ_p)) := by
  sorry

theorem thm_7_2_uniform_tensor_l2_lsi_and_mlsi {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (RD : RankDoublingInputs) (LR : LiebRobinsonInputs d q r₀ J)
    (FA : ClassicalFourierInputs) (QI : QuantumInfoInputs d q)
    (SF : SpectralFlowInputs) (CDL : CitedCKGAndCDL d q r₀ J)
    (hScreen : HasExpScreening Fam) :
    HasUniformTensorL2LSI Fam ∧ HasUniformMLSI Fam := by
  sorry

theorem thm_1_1_equivalence_and_preparation {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (RD : RankDoublingInputs) (LR : LiebRobinsonInputs d q r₀ J)
    (FA : ClassicalFourierInputs) (QI : QuantumInfoInputs d q)
    (SF : SpectralFlowInputs) (CDL : CitedCKGAndCDL d q r₀ J) :
    ((HasExpScreening Fam ↔ HasUniformL2LSI Fam) ∧
     (HasUniformL2LSI Fam ↔ HasUniformTensorL2LSI Fam) ∧
     (HasUniformTensorL2LSI Fam ↔ HasUniformMLSI Fam) ∧
     (HasUniformMLSI Fam ↔ HasLogTraceMixing Fam)) ∧
    (HasExpScreening Fam → HasPolylogPurificationPrep Fam) := by
  sorry

theorem concrete_interaction_nonempty :
    ∀ (d q r₀ : ℕ) (J : ℝ), 1 ≤ q → 0 ≤ J → Nonempty (Interaction d q r₀ J) := by
  sorry

end QuantumThermalization
