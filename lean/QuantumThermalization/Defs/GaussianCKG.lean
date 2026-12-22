-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import QuantumThermalization.Defs.CoreTypes
public import QuantumThermalization.Defs.SpinAlgebra

/-!
# Concrete Gaussian CKG quantum Gibbs sampler, finite-range interactions, and circuits

Defines directly on `Op d q Λ = Matrix (Config d q Λ) (Config d q Λ) ℂ`:
- finite-range bounded-strength Hermitian interactions `Interaction d q r₀ J` and
  induced Hamiltonians `inducedHam I Λ`;
- concrete single-qubit and `q`-qubit on-site Pauli matrices `onSitePauli` (`u ≠ 0`
  enumerates the `4^q - 1` nonidentity on-site Paulis at unit rate);
- the Gaussian Chen–Kastoryano–Gilyén (CKG) jump operators `ckgJump`, loss operators
  `ckgR_site`, coherent correction `ckgHc_site`, Schrödinger generator `ckgLStar`,
  Heisenberg generator `ckgLHeis`, parent operator `ckgParent`, annihilators `ckgB`,
  and sitewise/total Dirichlet forms `ckgDirichlet`;
- independent `m`-copy tensor-sum generators, evolutions, and Dirichlet forms on
  `TensorOp m d q Λ` (supporting arbitrary entanglement across copies);
- concrete doubled-lattice ball-unitary circuits `BallCircuit Λ` of disjoint ball layers;
- the exact predicates of Theorem 1.1: `HasExpScreening`, `HasUniformL2LSI`,
  `HasUniformTensorL2LSI`, `HasUniformMLSI`, `HasLogTraceMixing`, and
  `HasPolylogPurificationPrep`.
-/

@[expose] public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### Finite-range bounded-strength Hermitian interactions -/

/-- A finite-range, bounded-strength Hermitian spin interaction on `ℤ^d` with `q ≥ 1`
qubits per site (at fixed positive inverse temperature absorbed into `D_Z`).
Empty-support scalar terms are zero; interactions may be noncommuting and need not
be translation invariant. -/
structure Interaction (d q r₀ : ℕ) (J : ℝ) where
  hq : 1 ≤ q
  hJ : 0 ≤ J
  term : ∀ Z : Finset (Site d), Op d q Z
  term_herm : ∀ Z, (term Z).IsHermitian
  term_empty : term ∅ = 0
  term_range : ∀ Z, r₀ < diam Z → term Z = 0
  strength_bound : ∀ (Λ : Finset (Site d)) (x : Site d),
    ∑ Z ∈ Λ.powerset.filter (fun Z => x ∈ Z), opNorm (term Z) ≤ J

/-- Induced Hamiltonian `D_Λ = ∑_{Z ⊆ Λ} D_Z` on a finite region `Λ ⊂ ℤ^d`. -/
def inducedHam {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    (Λ : Finset (Site d)) : Op d q Λ :=
  ∑ Z ∈ Λ.powerset.attach, embedOp (Finset.mem_powerset.mp Z.2) (I.term Z.1)

/-- Terms of `I` incident to a site `x ∈ Λ` inside `Λ`: `V_x = ∑_{Z ⊆ Λ, x ∈ Z} D_Z`. -/
def incidentTerms {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    (Λ : Finset (Site d)) (x : Site d) : Op d q Λ :=
  ∑ Z ∈ (Λ.powerset.filter (fun Z => x ∈ Z)).attach,
    embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1)

/-- One-defect partial insertion Hamiltonian `D_Λ - (1 - s) V_y` (`0 ≤ s ≤ 1`),
interpolating the interaction terms incident to a single site `y ∈ Λ`. -/
def partialInsertionHam {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    (Λ : Finset (Site d)) (y : Site d) (s : ℝ) : Op d q Λ :=
  inducedHam I Λ - (((1 - s : ℝ) : ℂ)) • incidentTerms I Λ y

/-- A restriction-closed family of finite nonempty spin systems on `ℤ^d` (`d ≥ 1`) with
uniform range `r₀` and strength `J`: each member is a pair `(I, Λ)` with `Λ.Nonempty`, and
whenever `(I, Λ)` belongs to the family and `Λ' ⊆ Λ` is nonempty, `(I, Λ')` also belongs to
the family. -/
structure SystemFamily (d q r₀ : ℕ) (J : ℝ) where
  hd : 1 ≤ d
  mem : Interaction d q r₀ J → Finset (Site d) → Prop
  nonempty_of_mem : ∀ I Λ, mem I Λ → Λ.Nonempty
  closed_subregion : ∀ I Λ Λ', mem I Λ → Λ' ⊆ Λ → Λ'.Nonempty → mem I Λ'

/-- The restriction-closed family of all finite nonempty induced regions of a single
global interaction `I` on `ℤ^d` (`1 ≤ d`). -/
def singleInteractionFamily {d q r₀ : ℕ} {J : ℝ} (hd : 1 ≤ d) (I : Interaction d q r₀ J) :
    SystemFamily d q r₀ J where
  hd := hd
  mem I' Λ := I' = I ∧ Λ.Nonempty
  nonempty_of_mem _ _ h := h.2
  closed_subregion _ _ _ h _ hne := ⟨h.1, hne⟩

/-- Admissible enlarged neighborhood `B⁺ ⊆ Λ` for Lemma 2.1: contains `B`, contains the
support of every nonzero interaction term in `Λ` meeting `B`, and lies inside the
`r₀`-neighborhood `interactionClosure Λ B r₀`. For `B ⊆ Λ` this covers both the exact union of
`B` and the incident supports, and `interactionClosure Λ B r₀`. -/
def IsAdmissibleBPlus {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    (Λ B Bplus : Finset (Site d)) : Prop :=
  B ⊆ Bplus ∧ Bplus ⊆ Λ ∧ Bplus ⊆ interactionClosure Λ B r₀ ∧
  ∀ Z ⊆ Λ, ¬ Disjoint Z B → I.term Z ≠ 0 → Z ⊆ Bplus

/-! ### Concrete on-site Pauli matrices -/

/-- The four single-qubit Pauli matrices `I, σ_x, σ_y, σ_z` indexed by `Fin 4`
(`0 ↦ I`, `1 ↦ X`, `2 ↦ Y`, `3 ↦ Z`). -/
def pauli1 (a : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  match a.val with
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | _ => !![1, 0; 0, -1]

/-- Product Pauli matrix on `q` qubits indexed by `u : Fin (4 ^ q)` via base-4 digits
(`u = 0` is the identity matrix; `u ≠ 0` enumerates the `4^q - 1` nonidentity Paulis). -/
def pauliQ (q : ℕ) (u : Fin (4 ^ q)) : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℂ :=
  Matrix.of fun a b =>
    ∏ j : Fin q,
      let digit : Fin 4 := ⟨(u.val / 4 ^ j.val) % 4, Nat.mod_lt _ (by decide)⟩
      let abit : Fin 2 := ⟨(a.val / 2 ^ j.val) % 2, Nat.mod_lt _ (by decide)⟩
      let bbit : Fin 2 := ⟨(b.val / 2 ^ j.val) % 2, Nat.mod_lt _ (by decide)⟩
      pauli1 digit abit bbit

/-- Single-site Pauli operator `u` placed at site `x ∈ Λ` (`Op d q Λ`). -/
def onSitePauli {d q : ℕ} {Λ : Finset (Site d)} {x : Site d} (hx : x ∈ Λ)
    (u : Fin (4 ^ q)) : Op d q Λ :=
  Matrix.of fun a b =>
    if ∀ i : Λ, i.1 ≠ x → a i = b i then pauliQ q u (a ⟨x, hx⟩) (b ⟨x, hx⟩) else 0

/-! ### Gaussian CKG quantum Gibbs sampler (§1.1; CKG (1.5); CDL (3.5)–(3.10)) -/

/-- Normalization constant `c_ckg = (2 / π)^{1/4} / √2` of the Gaussian frequency filter
`j_k(z) = c_ckg exp(-(z - k)² / 4)` obtained by integrating `(2/π)^{1/4}/√(2π) ∫ e^{-t²-izt+ikt} dt`. -/
noncomputable def ckgFilterConst : ℝ :=
  (2 / Real.pi) ^ (1 / 4 : ℝ) / Real.sqrt 2

/-- Complex-time Hamiltonian conjugation `α_w(O) = e^{w D} O e^{-w D}`. -/
noncomputable def alphaConj {n : Type*} [Fintype n] [DecidableEq n]
    (D : Matrix n n ℂ) (w : ℂ) (O : Matrix n n ℂ) : Matrix n n ℂ :=
  matExp (w • D) * O * matExp ((-w) • D)

/-- Spectral multiplier `f(ad_D)(A)` acting in an eigenbasis of a Hermitian matrix `D`
(multiplying eigenoperator `|e_i⟩⟨e_j|` by `f(λ_i - λ_j)`). -/
noncomputable def adFunc {n : Type*} [Fintype n] [DecidableEq n]
    (D : Matrix n n ℂ) (f : ℝ → ℝ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  if hD : D.IsHermitian then
    let U : Matrix n n ℂ := hD.eigenvectorUnitary
    let B : Matrix n n ℂ := Uᴴ * A * U
    let C : Matrix n n ℂ :=
      Matrix.of fun i j => (f (hD.eigenvalues i - hD.eigenvalues j) : ℂ) * B i j
    U * C * Uᴴ
  else 0

/-- Gaussian-filtered jump operator `J_{x,u}(z)` for Hermitian `D` (exact Bohr-frequency form
`J_{x,u}(z) = adFunc D (fun k => ckgFilter ckgFilterConst k z) (onSitePauli hx u)`). -/
noncomputable def ckgJump {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ)
    {x : Site d} (hx : x ∈ Λ) (u : Fin (4 ^ q)) (z : ℝ) : Op d q Λ :=
  adFunc D (fun k => ckgFilter ckgFilterConst k z) (onSitePauli hx u)

/-- Exact integrated jump map `ρ ↦ ∫ γ(z) J(z) ρ J(z)* dz` for a single coupling `u`
at Hermitian `D`, written in the eigenbasis of `D` via `ckgOverlap`. -/
noncomputable def ckgJumpMap {n : Type*} [Fintype n] [DecidableEq n]
    (D u : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  if hD : D.IsHermitian then
    let U : Matrix n n ℂ := hD.eigenvectorUnitary
    let B : Matrix n n ℂ := Uᴴ * u * U
    let ev := hD.eigenvalues
    { toFun := fun ρ =>
        let R := Uᴴ * ρ * U
        U * (Matrix.of fun i l =>
          ∑ j : n, ∑ k : n,
            (ckgOverlap ckgFilterConst (ev i - ev j) (ev l - ev k) : ℂ) *
              B i j * R j k * star (B l k)) * Uᴴ
      map_add' := fun ρ₁ ρ₂ => by
        have hR : Uᴴ * (ρ₁ + ρ₂) * U = Uᴴ * ρ₁ * U + Uᴴ * ρ₂ * U := by
          simp [Matrix.mul_add, Matrix.add_mul]
        dsimp only
        rw [hR]
        have hM :
            (Matrix.of fun i l =>
              ∑ j : n, ∑ k : n,
                (ckgOverlap ckgFilterConst (ev i - ev j) (ev l - ev k) : ℂ) *
                  B i j * (Uᴴ * ρ₁ * U + Uᴴ * ρ₂ * U) j k * star (B l k)) =
            (Matrix.of fun i l =>
              ∑ j : n, ∑ k : n,
                (ckgOverlap ckgFilterConst (ev i - ev j) (ev l - ev k) : ℂ) *
                  B i j * (Uᴴ * ρ₁ * U) j k * star (B l k)) +
            (Matrix.of fun i l =>
              ∑ j : n, ∑ k : n,
                (ckgOverlap ckgFilterConst (ev i - ev j) (ev l - ev k) : ℂ) *
                  B i j * (Uᴴ * ρ₂ * U) j k * star (B l k)) := by
          ext i l
          simp only [Matrix.of_apply, Matrix.add_apply]
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro k _
          ring
        rw [hM, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c ρ => by
        have hR : Uᴴ * (c • ρ) * U = c • (Uᴴ * ρ * U) := by simp
        dsimp only
        rw [hR, RingHom.id_apply]
        have hM :
            (Matrix.of fun i l =>
              ∑ j : n, ∑ k : n,
                (ckgOverlap ckgFilterConst (ev i - ev j) (ev l - ev k) : ℂ) *
                  B i j * (c • (Uᴴ * ρ * U)) j k * star (B l k)) =
            c • (Matrix.of fun i l =>
              ∑ j : n, ∑ k : n,
                (ckgOverlap ckgFilterConst (ev i - ev j) (ev l - ev k) : ℂ) *
                  B i j * (Uᴴ * ρ * U) j k * star (B l k)) := by
          ext i l
          simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
        rw [hM, Matrix.mul_smul, Matrix.smul_mul] }
  else 0

/-- Exact integrated Heisenberg jump map `O ↦ ∫ γ(z) J(z)* O J(z) dz` for a single coupling `u`
at Hermitian `D`, written in the eigenbasis of `D` via `ckgOverlap`. -/
noncomputable def ckgJumpHeisMap {n : Type*} [Fintype n] [DecidableEq n]
    (D u : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  if hD : D.IsHermitian then
    let U : Matrix n n ℂ := hD.eigenvectorUnitary
    let B : Matrix n n ℂ := Uᴴ * u * U
    let ev := hD.eigenvalues
    { toFun := fun O =>
        let A := Uᴴ * O * U
        U * (Matrix.of fun i l =>
          ∑ j : n, ∑ k : n,
            (ckgOverlap ckgFilterConst (ev j - ev i) (ev k - ev l) : ℂ) *
              star (B j i) * A j k * B k l) * Uᴴ
      map_add' := fun O₁ O₂ => by
        have hA : Uᴴ * (O₁ + O₂) * U = Uᴴ * O₁ * U + Uᴴ * O₂ * U := by
          simp [Matrix.mul_add, Matrix.add_mul]
        dsimp only
        rw [hA]
        have hM :
            (Matrix.of fun i l =>
              ∑ j : n, ∑ k : n,
                (ckgOverlap ckgFilterConst (ev j - ev i) (ev k - ev l) : ℂ) *
                  star (B j i) * (Uᴴ * O₁ * U + Uᴴ * O₂ * U) j k * B k l) =
            (Matrix.of fun i l =>
              ∑ j : n, ∑ k : n,
                (ckgOverlap ckgFilterConst (ev j - ev i) (ev k - ev l) : ℂ) *
                  star (B j i) * (Uᴴ * O₁ * U) j k * B k l) +
            (Matrix.of fun i l =>
              ∑ j : n, ∑ k : n,
                (ckgOverlap ckgFilterConst (ev j - ev i) (ev k - ev l) : ℂ) *
                  star (B j i) * (Uᴴ * O₂ * U) j k * B k l) := by
          ext i l
          simp only [Matrix.of_apply, Matrix.add_apply]
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro k _
          ring
        rw [hM, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c O => by
        have hA : Uᴴ * (c • O) * U = c • (Uᴴ * O * U) := by simp
        dsimp only
        rw [hA, RingHom.id_apply]
        have hM :
            (Matrix.of fun i l =>
              ∑ j : n, ∑ k : n,
                (ckgOverlap ckgFilterConst (ev j - ev i) (ev k - ev l) : ℂ) *
                  star (B j i) * (c • (Uᴴ * O * U)) j k * B k l) =
            c • (Matrix.of fun i l =>
              ∑ j : n, ∑ k : n,
                (ckgOverlap ckgFilterConst (ev j - ev i) (ev k - ev l) : ℂ) *
                  star (B j i) * (Uᴴ * O * U) j k * B k l) := by
          ext i l
          simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
        rw [hM, Matrix.mul_smul, Matrix.smul_mul] }
  else 0

/-- Loss operator `R_u = ∫ γ(z) J_u(z)* J_u(z) dz = ckgJumpHeisMap D u 1`. -/
noncomputable def ckgR_op {n : Type*} [Fintype n] [DecidableEq n]
    (D u : Matrix n n ℂ) : Matrix n n ℂ :=
  ckgJumpHeisMap D u 1

/-- Coherent correction `H_{c, u} = (i / 2) tanh(ad_D / 4) R_u`. -/
noncomputable def ckgHc_op {n : Type*} [Fintype n] [DecidableEq n]
    (D u : Matrix n n ℂ) : Matrix n n ℂ :=
  (Complex.I / 2) • adFunc D (fun a => Real.tanh (a / 4)) (ckgR_op D u)

/-- Single-coupling Schrödinger generator `ρ ↦ -i [H_{c,u}, ρ] + Φ_u(ρ) - (1/2) {R_u, ρ}`. -/
noncomputable def ckgLStarCoupling {n : Type*} [Fintype n] [DecidableEq n]
    (D u : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  let Hc := ckgHc_op D u
  let R := ckgR_op D u
  let commHc : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
    { toFun := fun ρ => (-Complex.I) • (Hc * ρ - ρ * Hc)
      map_add' := fun a b => by
        ext i j; simp [Matrix.mul_add, Matrix.add_mul]; ring
      map_smul' := fun c a => by
        ext i j; simp; ring }
  let antiR : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
    { toFun := fun ρ => (-(1 / 2 : ℂ)) • (R * ρ + ρ * R)
      map_add' := fun a b => by
        ext i j; simp [Matrix.mul_add, Matrix.add_mul]; ring
      map_smul' := fun c a => by
        ext i j; simp; ring }
  commHc + ckgJumpMap D u + antiR

/-- Single-coupling Heisenberg generator `O ↦ i [H_{c,u}, O] + Φ_u*(O) - (1/2) {R_u, O}`. -/
noncomputable def ckgLHeisCoupling {n : Type*} [Fintype n] [DecidableEq n]
    (D u : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  let Hc := ckgHc_op D u
  let R := ckgR_op D u
  let commHc : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
    { toFun := fun O => Complex.I • (Hc * O - O * Hc)
      map_add' := fun a b => by
        ext i j; simp [Matrix.mul_add, Matrix.add_mul]; ring
      map_smul' := fun c a => by
        ext i j; simp; ring }
  let antiR : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
    { toFun := fun O => (-(1 / 2 : ℂ)) • (R * O + O * R)
      map_add' := fun a b => by
        ext i j; simp [Matrix.mul_add, Matrix.add_mul]; ring
      map_smul' := fun c a => by
        ext i j; simp; ring }
  commHc + ckgJumpHeisMap D u + antiR

/-- Sitewise Schrödinger Lindbladian `L_{*, x}[D]` summed over all `4^q - 1` nonidentity
on-site Pauli matrices at unit rate. -/
noncomputable def ckgLStarSite {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ)
    {x : Site d} (hx : x ∈ Λ) : SuperOp d q Λ :=
  ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
    ckgLStarCoupling D (onSitePauli hx u)

/-- Sitewise Heisenberg Lindbladian `L_x[D]` summed over all `4^q - 1` nonidentity
on-site Pauli matrices at unit rate. -/
noncomputable def ckgLHeisSite {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ)
    {x : Site d} (hx : x ∈ Λ) : SuperOp d q Λ :=
  ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
    ckgLHeisCoupling D (onSitePauli hx u)

/-- Full Gaussian CKG Schrödinger generator `L_*[D] = ∑_{x ∈ Λ} L_{*, x}[D]`. -/
noncomputable def ckgLStar {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ) : SuperOp d q Λ :=
  ∑ x ∈ Λ.attach, ckgLStarSite D x.2

/-- Full Gaussian CKG Heisenberg generator `L[D] = ∑_{x ∈ Λ} L_x[D]`. -/
noncomputable def ckgLHeis {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ) : SuperOp d q Λ :=
  ∑ x ∈ Λ.attach, ckgLHeisSite D x.2

/-- Semigroup exponential `e^{t Φ}` for any superoperator `Φ` on `Matrix n n ℂ`. -/
noncomputable def expSuperOp {n : Type*} [Fintype n] [DecidableEq n]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (t : ℝ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  (NormedSpace.exp ((t : ℂ) • LinearMap.toContinuousLinearMap Φ)).toLinearMap

/-- Schrödinger evolution `e^{t L_*[D]} ρ` at time `t`. -/
noncomputable def evolveState {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ)
    (t : ℝ) (ρ : Op d q Λ) : Op d q Λ :=
  expSuperOp (ckgLStar D) t ρ

/-- Heisenberg evolution `e^{t L[D]} O` at time `t`. -/
noncomputable def evolveHeis {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ)
    (t : ℝ) (O : Op d q Λ) : Op d q Λ :=
  expSuperOp (ckgLHeis D) t O

/-- Single-coupling annihilator superoperator `B_u(v, z) Y = α_{iv}(J_u(z)) Y - Y α_{iv + 1/2}(J_u(z))`
for an arbitrary matrix coupling `u`. -/
noncomputable def ckgBCoupling {n : Type*} [Fintype n] [DecidableEq n]
    (D u : Matrix n n ℂ) (v z : ℝ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  let Jz := adFunc D (fun k => ckgFilter ckgFilterConst k z) u
  let L := alphaConj D (Complex.I * (v : ℂ)) Jz
  let R := alphaConj D (Complex.I * (v : ℂ) + (1 / 2 : ℂ)) Jz
  { toFun := fun Y => L * Y - Y * R
    map_add' := fun a b => by ext i j; simp [Matrix.mul_add, Matrix.add_mul]; ring
    map_smul' := fun c a => by ext i j; simp; ring }

/-- Linear annihilator superoperator `B_{x,u}(v, z)` on `Op d q Λ` (eq. (1.2)). -/
noncomputable def ckgBLin {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ)
    {x : Site d} (hx : x ∈ Λ) (u : Fin (4 ^ q)) (v z : ℝ) : SuperOp d q Λ :=
  ckgBCoupling D (onSitePauli hx u) v z

/-- Annihilator superoperator `B_{x,u}(v, z) Y = α_{iv}(J_{x,u}(z)) Y - Y α_{iv + 1/2}(J_{x,u}(z))`
(eq. (1.2)). -/
noncomputable def ckgB {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ)
    {x : Site d} (hx : x ∈ Λ) (u : Fin (4 ^ q)) (v z : ℝ) (Y : Op d q Λ) : Op d q Λ :=
  ckgBLin D hx u v z Y

/-- Density weight `γ(z) sech(2π v)` of the measure `dμ(v, z)` (eq. (1.2)). -/
noncomputable def ckgMuDensity (p : ℝ × ℝ) : ℝ :=
  ckgGamma p.2 * (Real.cosh (2 * Real.pi * p.1))⁻¹

/-- Sitewise Gaussian CKG Dirichlet form `E_x(Y) = ∑_{u ≠ 0} ∫ ‖B_{x,u}(v,z) Y‖₂² dμ(v,z)`. -/
noncomputable def ckgDirichletSite {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ)
    {x : Site d} (hx : x ∈ Λ) (Y : Op d q Λ) : ℝ :=
  ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
    ∫ p : ℝ × ℝ, ckgMuDensity p * (hsNorm (ckgB D hx u p.1 p.2 Y)) ^ 2

/-- Total Gaussian CKG Dirichlet form `E(Y) = ∑_{x ∈ Λ} E_x(Y)`. -/
noncomputable def ckgDirichlet {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ)
    (Y : Op d q Λ) : ℝ :=
  ∑ x ∈ Λ.attach, ckgDirichletSite D x.2 Y

/-- Regional Dirichlet form `E_B(Y) = ∑_{x ∈ B} E_x(Y)` for `B ⊆ Λ`. -/
noncomputable def ckgDirichletOn {d q : ℕ} {Λ B : Finset (Site d)} (hB : B ⊆ Λ)
    (D : Op d q Λ) (Y : Op d q Λ) : ℝ :=
  ∑ x ∈ B.attach, ckgDirichletSite D (hB x.2) Y

/-- Single-coupling KMS-weighted parent operator `A_u[D] = -Γ_σ^{1/2} L_u[D] Γ_σ^{-1/2}`. -/
noncomputable def ckgParentCoupling {n : Type*} [Fintype n] [DecidableEq n]
    (D u : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  let σ := gibbsState D
  let sPos := cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) σ
  let sNeg := cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) σ
  let γHalf : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
    { toFun := fun X => sPos * X * sPos
      map_add' := fun a b => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c a => by simp }
  let γNegHalf : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
    { toFun := fun X => sNeg * X * sNeg
      map_add' := fun a b => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c a => by simp };
  -(γHalf.comp ((ckgLHeisCoupling D u).comp γNegHalf))

/-- KMS-weighted parent operator `A[D] = -Γ_σ^{1/2} L[D] Γ_σ^{-1/2}` on `Op d q Λ`. -/
noncomputable def ckgParent {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ) : SuperOp d q Λ :=
  let σ := gibbsState D
  let sPos := cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) σ
  let sNeg := cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) σ
  let γHalf : SuperOp d q Λ :=
    { toFun := fun X => sPos * X * sPos
      map_add' := fun a b => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c a => by simp }
  let γNegHalf : SuperOp d q Λ :=
    { toFun := fun X => sNeg * X * sNeg
      map_add' := fun a b => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c a => by simp };
  -(γHalf.comp ((ckgLHeis D).comp γNegHalf))

/-- Left-multiplication superoperator `Y ↦ P * Y` on `Matrix n n ℂ`. -/
def leftMulOp {n : Type*} [Fintype n] [DecidableEq n] (P : Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun Y := P * Y
  map_add' a b := Matrix.mul_add P a b
  map_smul' c a := Matrix.mul_smul P c a

/-- Symmetrized multiplication superoperator `M_f(Y) = (1/2) (f Y + Y f)`. -/
noncomputable def symMulOp {n : Type*} [Fintype n] [DecidableEq n] (f : Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun Y := ((1 / 2 : ℂ)) • (f * Y + Y * f)
  map_add' a b := by ext i j; simp [Matrix.mul_add, Matrix.add_mul]; ring
  map_smul' c a := by ext i j; simp; ring

/-- Commutator superoperator `ad_W(Y) = W Y - Y W`. -/
def commOp {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun Y := W * Y - Y * W
  map_add' a b := by ext i j; simp [Matrix.mul_add, Matrix.add_mul]; ring
  map_smul' c a := by ext i j; simp; ring

/-- Weighted commutator `R_T(Y) = σ^{1/4} T σ^{-1/4} Y - Y σ^{-1/4} T σ^{1/4}`
(§7.3; CDL §6.1). -/
noncomputable def weightedCommOp {n : Type*} [Fintype n] [DecidableEq n]
    (σ T : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  let sPos := cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) σ
  let sNeg := cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) σ
  let L := sPos * T * sNeg
  let R := sNeg * T * sPos
  { toFun := fun Y => L * Y - Y * R
    map_add' := fun a b => by ext i j; simp [Matrix.mul_add, Matrix.add_mul]; ring
    map_smul' := fun c a => by ext i j; simp; ring }

/-- Second-transport generator `G = ad_W + [M_f, -A[D]]` (§7.2). -/
noncomputable def secondTransportGen {d q : ℕ} {Λ : Finset (Site d)}
    (D W f : Op d q Λ) : SuperOp d q Λ :=
  let Mf := symMulOp f
  let negA := -ckgParent D
  commOp W + (Mf.comp negA - negA.comp Mf)

/-- Real-time Hastings–Wen filter density `p(u) = (2/π) log coth(π|u|/2)`. -/
noncomputable def hwDensity (u : ℝ) : ℝ :=
  (2 / Real.pi) * Real.log (Real.cosh (Real.pi * |u| / 2) / Real.sinh (Real.pi * |u| / 2))

/-- Real-time Hastings–Wen filter `Φ_M(V) = ∫ p(u) e^{iuM} V e^{-iuM} du`. -/
noncomputable def hwFilter {n : Type*} [Fintype n] [DecidableEq n]
    (M V : Matrix n n ℂ) : Matrix n n ℂ :=
  ∫ u : ℝ, (hwDensity u : ℂ) • alphaConj M (Complex.I * (u : ℂ)) V

/-- Divided difference of `log` on positive reals: `a⁻¹` on the diagonal,
`(log a - log b) / (a - b)` off the diagonal. -/
noncomputable def logDivDiff (a b : ℝ) : ℝ :=
  if a = b then a⁻¹ else (Real.log a - Real.log b) / (a - b)

/-- The formula for the Fréchet derivative `D(log)_σ(H)` of the matrix logarithm in direction `H`, in
an eigenbasis of `σ`. It is the derivative for positive definite `σ` and Hermitian `H`. The definition
allows every Hermitian `σ`. -/
noncomputable def logFrechetDeriv {n : Type*} [Fintype n] [DecidableEq n]
    (σ H : Matrix n n ℂ) : Matrix n n ℂ :=
  if hσ : σ.IsHermitian then
    let U : Matrix n n ℂ := hσ.eigenvectorUnitary
    let ev := hσ.eigenvalues
    let B := Uᴴ * H * U
    U * (Matrix.of fun i j => (logDivDiff (ev i) (ev j) : ℂ) * B i j) * Uᴴ
  else 0

/-- Concrete single-pair relative-entropy derivative functional `δ_{V, C}(Y)` (CDL (C.12))
for Hermitian `V` and skew-Hermitian `C` acting on copy `c` of an `m`-copy Hermitian
amplitude `Y` relative to `σ₀ = gibbsState D₀`:
`Re ⟨δY, f'(Y)⟩ - Re Tr((δY Y + Y δY) (log σ₀)_c) - Re Tr(Y² (D(log)_{σ₀}(δσ₀))_c)`. -/
noncomputable def pairEntDeriv {m d q : ℕ} {Λ : Finset (Site d)}
    (c : Fin m) (D₀ V C : Op d q Λ) (Y : TensorOp m d q Λ) : ℝ :=
  let σ₀ := gibbsState D₀
  let Ω₀ := gibbsPurif D₀
  let δY := embedCopy c V * Y * embedCopy c C - embedCopy c C * Y * embedCopy c V
  let δΩ := V * Ω₀ * C - C * Ω₀ * V
  let δσ₀ := δΩ * Ω₀ + Ω₀ * δΩ
  Complex.re (hsInner δY (cfc fEntDeriv Y)) -
  Complex.re ((δY * Y + Y * δY) * embedCopy c (matLog σ₀)).trace -
  Complex.re ((Y * Y) * embedCopy c (logFrechetDeriv σ₀ δσ₀)).trace

/-! ### Independent `m`-copy tensor-power generator and Dirichlet form -/

/-- Tensor-sum Schrödinger generator `L_*^{(m)}` on `m` independent copies of `Λ`,
summed over copies `c : Fin m`, sites `x ∈ Λ`, and nonidentity Paulis `u ≠ 0`. -/
noncomputable def tensorLStar {m d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ) :
    TensorSuperOp m d q Λ :=
  let Dm := tensorHam (m := m) D
  ∑ c : Fin m, ∑ x ∈ Λ.attach,
    ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
      ckgLStarCoupling Dm (embedCopy c (onSitePauli x.2 u))

/-- Tensor-sum Dirichlet form `E^{(m)}(Y)` on `m` independent copies of `Λ`
(valid for arbitrary Hermitian `Y : TensorOp m d q Λ`, including states entangled across copies). -/
noncomputable def tensorDirichlet {m d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ)
    (Y : TensorOp m d q Λ) : ℝ :=
  let Dm := tensorHam (m := m) D
  ∑ c : Fin m, ∑ x ∈ Λ.attach,
    ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
      ∫ p : ℝ × ℝ,
        let Jz := adFunc Dm (fun k => ckgFilter ckgFilterConst k p.2)
          (embedCopy c (onSitePauli x.2 u))
        let Bv := alphaConj Dm (Complex.I * (p.1 : ℂ)) Jz * Y -
          Y * alphaConj Dm (Complex.I * (p.1 : ℂ) + (1 / 2 : ℂ)) Jz
        ckgMuDensity p * (hsNorm Bv) ^ 2

/-- Tensor-power Schrödinger evolution `e^{t L_*^{(m)}} ρ`. -/
noncomputable def tensorEvolveState {m d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ)
    (t : ℝ) (ρ : TensorOp m d q Λ) : TensorOp m d q Λ :=
  expSuperOp (tensorLStar (m := m) D) t ρ

/-! ### Concrete doubled-lattice ball-unitary circuits (Theorem 1.1 final assertion) -/

/-- A single parallel layer of arbitrary doubled-lattice unitary gates acting on
pairwise-disjoint balls `B_x(r)` of radius at most `R` inside `Λ`. -/
structure BallUnitaryLayer {d q : ℕ} (Λ : Finset (Site d)) (R : ℕ) where
  centers : Finset (Site d)
  centers_sub : centers ⊆ Λ
  radius : Site d → ℕ
  radius_le : ∀ x ∈ centers, radius x ≤ R
  disjoint_balls : ∀ x ∈ centers, ∀ y ∈ centers, x ≠ y →
    Disjoint (ball Λ x (radius x)) (ball Λ y (radius y))
  gate : Site d → SuperOp d q Λ
  gate_unitary : ∀ x ∈ centers, IsDoubledUnitary (gate x)
  gate_supported : ∀ x ∈ centers,
    SuperOpSupportedIn (ball Λ x (radius x)) (Finset.filter_subset _ _) (gate x)

/-- Action of a parallel layer (composition of its pairwise-disjoint ball unitaries). -/
noncomputable def applyLayer {d q : ℕ} {Λ : Finset (Site d)} {R : ℕ}
    (L : BallUnitaryLayer (q := q) Λ R) : SuperOp d q Λ :=
  L.centers.toList.foldl (fun acc x => (L.gate x).comp acc) LinearMap.id

/-- A doubled-lattice circuit of arbitrary ball unitaries with depth `layers.length`. The number
`maxRadius` is a common upper bound for the gate radii. No gate has to attain it, and there may be
no layers. -/
structure BallCircuit {d q : ℕ} (Λ : Finset (Site d)) where
  maxRadius : ℕ
  layers : List (BallUnitaryLayer (q := q) Λ maxRadius)

/-- Circuit depth (number of parallel disjoint-ball layers). -/
def BallCircuit.depth {d q : ℕ} {Λ : Finset (Site d)} (C : BallCircuit (q := q) Λ) : ℕ :=
  C.layers.length

/-- Action of a ball-unitary circuit on a Hilbert–Schmidt vector `Op d q Λ`. -/
noncomputable def applyCircuit {d q : ℕ} {Λ : Finset (Site d)}
    (C : BallCircuit (q := q) Λ) (v : Op d q Λ) : Op d q Λ :=
  C.layers.foldl (fun acc L => applyLayer L acc) v

/-! ### The exact conditions of Theorem 1.1 and Theorem 7.2 -/

/-- Condition (i) of Theorem 1.1: uniform exponential screening (eq. (1.1)) over a
restriction-closed family `Fam` of finite nonempty spin systems, disjoint nonempty
`X, E ⊆ Λ`, and every Hermitian `K` supported in `E` (arbitrary strength and range inside `E`). -/
def HasExpScreening {d q r₀ : ℕ} {J : ℝ} (Fam : SystemFamily d q r₀ J) : Prop :=
  ∃ C c a : ℝ, 0 < C ∧ 0 < c ∧ 0 ≤ a ∧
    ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
      ∀ (X E : Finset (Site d)) (_hX : X ⊆ Λ) (hE : E ⊆ Λ),
        X.Nonempty → E.Nonempty → Disjoint X E →
        ∀ (K : Op d q E), K.IsHermitian →
          let D := inducedHam I Λ
          trNorm (partialTrace (X := X) (gibbsState (D + embedOp hE K) - gibbsState D)) ≤
            C * (X.card : ℝ) ^ a * Real.exp (-c * (setDist X E : ℝ))

/-- Condition (ii) of Theorem 1.1: uniform `L²` logarithmic Sobolev inequality for all
Hermitian `Y` with `Tr Y² = 1` (`‖Y‖₂ = 1`, negative eigenvalues permitted). -/
def HasUniformL2LSI {d q r₀ : ℕ} {J : ℝ} (Fam : SystemFamily d q r₀ J) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
      let D := inducedHam I Λ
      ∀ (Y : Op d q Λ), Y.IsHermitian → hsNorm Y = 1 →
        relEnt (Y * Y) (gibbsState D) ≤ C * ckgDirichlet D Y

/-- Uniform `L²` logarithmic Sobolev inequality on all independent tensor powers `m ≥ 1`
(Theorem 7.2 / Abstract), with one constant `C` independent of volume `|Λ|` and copy count `m`,
valid for all Hermitian unit-Hilbert–Schmidt `Y` including inputs entangled across copies. -/
def HasUniformTensorL2LSI {d q r₀ : ℕ} {J : ℝ} (Fam : SystemFamily d q r₀ J) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (m : ℕ), 1 ≤ m →
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
        let D := inducedHam I Λ
        ∀ (Y : TensorOp m d q Λ), Y.IsHermitian → hsNorm Y = 1 →
          relEnt (Y * Y) (gibbsState (tensorHam (m := m) D)) ≤
            C * tensorDirichlet (m := m) D Y

/-- Condition (iii) of Theorem 1.1: uniform modified logarithmic Sobolev inequality in
entropy contraction form `D_rel(e^{t L_*} ρ ‖ σ) ≤ e^{-ct} D_rel(ρ ‖ σ)`. -/
def HasUniformMLSI {d q r₀ : ℕ} {J : ℝ} (Fam : SystemFamily d q r₀ J) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
      let D := inducedHam I Λ
      ∀ (ρ : Op d q Λ), IsState ρ → ∀ (t : ℝ), 0 ≤ t →
        relEnt (evolveState D t ρ) (gibbsState D) ≤
          Real.exp (-c * t) * relEnt ρ (gibbsState D)

/-- Condition (iv) of Theorem 1.1: uniform logarithmic trace-norm mixing
`‖e^{t L_*} ρ - σ‖₁ ≤ ε` for all states `ρ`, `0 < ε < 1`, and `t ≥ C log(2n/ε)`. -/
def HasLogTraceMixing {d q r₀ : ℕ} {J : ℝ} (Fam : SystemFamily d q r₀ J) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
      let D := inducedHam I Λ
      ∀ (ρ : Op d q Λ), IsState ρ → ∀ (ε t : ℝ), 0 < ε → ε < 1 →
        C * Real.log (2 * (Λ.card : ℝ) / ε) ≤ t →
          trNorm (evolveState D t ρ - gibbsState D) ≤ ε

/-- Theorem 1.1 final assertion: canonical purification preparation from on-site Bell pairs
on the doubled lattice within vector norm `ε` using arbitrary ball unitaries of depth
and gate radii at most `C log^k(2n/ε)` with independent positive constants `C, k`
(no elementary gate count asserted). -/
def HasPolylogPurificationPrep {d q r₀ : ℕ} {J : ℝ} (Fam : SystemFamily d q r₀ J) : Prop :=
  ∃ C k : ℝ, 0 < C ∧ 0 < k ∧
    ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
      let D := inducedHam I Λ
      ∀ (ε : ℝ), 0 < ε → ε < 1 →
        ∃ circ : BallCircuit (q := q) Λ,
          (circ.depth : ℝ) ≤ C * (Real.log (2 * (Λ.card : ℝ) / ε)) ^ k ∧
          (circ.maxRadius : ℝ) ≤ C * (Real.log (2 * (Λ.card : ℝ) / ε)) ^ k ∧
          hsNorm (applyCircuit circ (bellState Λ) - gibbsPurif D) ≤ ε

end QuantumThermalization
