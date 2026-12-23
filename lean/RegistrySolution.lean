-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Tactic.Ring
import QuantumThermalization.Paper.Statements

/-!
# Boundary insensitivity and logarithmic-time quantum thermalization

Statements of three theorems of *Boundary Insensitivity Unlocks Logarithmic-Time Quantum
Thermalization at One Temperature in Every Dimension*. The sampler is the Gaussian Gibbs sampler
of Chen, Kastoryano and Gilyén for bounded finite-range interactions of qubits on `ℤ^d`, at one
fixed temperature, which is absorbed into the interaction.

- **Theorem 1.1** (`thm_1_1_equivalence_and_preparation`): boundary insensitivity, the `L²`
  logarithmic Sobolev inequality, the same inequality on all independent copies, the modified
  logarithmic Sobolev inequality, and mixing in time `O(log (2n/ε))` are equivalent, uniformly
  over a family of finite nonempty regions that is closed under restriction. Under these conditions,
  for every `0 < ε < 1`, a circuit of ball unitaries of depth and radius at most `C (log (2n/ε))^k`
  prepares the canonical purification of the Gibbs state from on-site Bell pairs up to an error `ε`
  in the Hilbert–Schmidt norm. The circuit counts arbitrary unitaries on balls, not elementary gates.
- **Theorem 7.2** (`thm_7_2_uniform_tensor_l2_lsi_and_mlsi`): boundary insensitivity gives the
  `L²` inequality with one constant for every number of copies, also for entangled inputs, and the
  modified inequality.
- **Theorem 3.3** (`thm_3_3_first_transport_unitary`): boundary insensitivity gives quasi-local
  doubled unitaries that carry the Bell state to the purified Gibbs state, also with one site partly
  inserted.

This module proves the three statements of `RegistryChallenge` from the library
`QuantumThermalization`. The definitions are the same as there. The definitions are explained
in `WHAT_TO_READ.md`.
-/

@[expose] public section

namespace QuantumThermalizationRegistry

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### Lattice geometry and the scalar functions of the sampler -/

/-- A site of the `d`-dimensional integer lattice `ℤ^d`. -/
abbrev Site (d : ℕ) := Fin d → ℤ
/-- Lattice `ℓ¹` distance between two sites in `ℤ^d`. -/
def l1Dist {d : ℕ} (x y : Site d) : ℕ := ∑ i : Fin d, Int.natAbs (x i - y i)
/-- Lattice `ℓ¹` ball of radius `r` around `x` intersected with a finite region `Λ`. -/
def ball {d : ℕ} (Λ : Finset (Site d)) (x : Site d) (r : ℕ) : Finset (Site d) :=
  Λ.filter (fun y => l1Dist x y ≤ r)
/-- The `r`-neighborhood of a subset `S` inside a finite region `Λ`. -/
def nbhd {d : ℕ} (Λ S : Finset (Site d)) (r : ℕ) : Finset (Site d) :=
  Λ.filter (fun y => ∃ x ∈ S, l1Dist x y ≤ r)
/-- Minimum `ℓ¹` distance between two finite site sets (`0` if either set is empty). -/
def setDist {d : ℕ} (X E : Finset (Site d)) : ℕ :=
  match ((X ×ˢ E).image (fun p => l1Dist p.1 p.2)).min with
  | ⊤ => 0
  | (m : ℕ) => m
/-- Diameter of a finite site set in `ℤ^d` under `ℓ¹` distance (`0` if empty). -/
def diam {d : ℕ} (Z : Finset (Site d)) : ℕ := (Z ×ˢ Z).sup (fun p => l1Dist p.1 p.2)
/-- Gaussian CKG acceptance weight `γ(z) = exp(-(z + 1)² / 2)` (inverse temperature absorbed). -/
noncomputable def ckgGamma (z : ℝ) : ℝ := Real.exp (-(z + 1) ^ 2 / 2)
/-- Gaussian CKG frequency-filter multiplier `j_k(z) = c₀ exp(-(z - k)² / 4)`. -/
noncomputable def ckgFilter (c₀ k z : ℝ) : ℝ := c₀ * Real.exp (-(z - k) ^ 2 / 4)
/-- Gaussian CKG frequency-overlap integral `I_{k, l} = ∫ γ(z) j_k(z) j_l(z) dz`. -/
noncomputable def ckgOverlap (c₀ k l : ℝ) : ℝ :=
  ∫ z : ℝ, ckgGamma z * ckgFilter c₀ k z * ckgFilter c₀ l z

/-! ### Finite-dimensional quantum spin lattice algebra -/

/-- Spin configurations on a finite lattice region `Λ ⊂ ℤ^d` with `q` qubits per site. -/
abbrev Config (d q : ℕ) (Λ : Finset (Site d)) := Λ → Fin (2 ^ q)
/-- Operators (matrices) on the physical Hilbert space `H_Λ = ⨂_{x ∈ Λ} ℂ^{2^q}`. -/
abbrev Op (d q : ℕ) (Λ : Finset (Site d)) := Matrix (Config d q Λ) (Config d q Λ) ℂ
/-- Superoperators (doubled-space operators via vectorization) on `B(H_Λ)`. -/
abbrev SuperOp (d q : ℕ) (Λ : Finset (Site d)) := Op d q Λ →ₗ[ℂ] Op d q Λ
/-- Spin configurations on `m` independent copies of `Λ`. -/
abbrev TensorConfig (m d q : ℕ) (Λ : Finset (Site d)) := Fin m → Config d q Λ
/-- Operators on `H_Λ^{⊗ m}` (allowing arbitrary entanglement across the `m` copies). -/
abbrev TensorOp (m d q : ℕ) (Λ : Finset (Site d)) :=
  Matrix (TensorConfig m d q Λ) (TensorConfig m d q Λ) ℂ
/-- Tensor embedding `A_X ⊗ I_{Λ \ X}` of `A : Op d q X` into `Op d q Λ` for `X ⊆ Λ`. -/
def embedOp {d q : ℕ} {X Λ : Finset (Site d)} (h : X ⊆ Λ) (A : Op d q X) : Op d q Λ :=
  Matrix.of fun a b =>
    if ∀ i : Λ, i.1 ∉ X → a i = b i then
      A (fun x => a ⟨x.1, h x.2⟩) (fun x => b ⟨x.1, h x.2⟩)
    else 0
/-- Combine a spin configuration on `X ⊆ Λ` with one on `Λ \ X`. -/
def mergeConfig {d q : ℕ} {X Λ : Finset (Site d)}
    (a : Config d q X) (c : Config d q (Λ \ X)) : Config d q Λ :=
  fun i => if hi : i.1 ∈ X then a ⟨i.1, hi⟩ else c ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩
/-- For `X ⊆ Λ` this is the partial trace `Tr_{Λ \ X} : Op d q Λ → Op d q X`. It is used only for `X ⊆ Λ`, in
`HasExpScreening`. -/
def partialTrace {d q : ℕ} {X Λ : Finset (Site d)} (M : Op d q Λ) : Op d q X :=
  Matrix.of fun a b => ∑ c : Config d q (Λ \ X), M (mergeConfig a c) (mergeConfig b c)
/-- Embed an operator `A` on `Λ` into copy `c : Fin m` of `TensorOp m d q Λ`. -/
def embedCopy {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m) (A : Op d q Λ) :
    TensorOp m d q Λ :=
  Matrix.of fun a b => if ∀ c' : Fin m, c' ≠ c → a c' = b c' then A (a c) (b c) else 0
/-- Tensor-sum Hamiltonian `D^{(m)} = ∑_{c : Fin m} embedCopy c D`. -/
def tensorHam {m d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ) : TensorOp m d q Λ :=
  ∑ c : Fin m, embedCopy c D
/-- A superoperator `Φ` is supported on `X ⊆ Λ` if `Φ = Φ_X ⊗ Id_{Λ \ X}` on product operators. -/
def SuperOpSupportedIn {d q : ℕ} {Λ : Finset (Site d)} (X : Finset (Site d))
    (h : X ⊆ Λ) (Φ : SuperOp d q Λ) : Prop :=
  ∃ Φ₀ : SuperOp d q X, ∀ (A : Op d q X) (B : Op d q (Λ \ X)),
    Φ (embedOp h A * embedOp Finset.sdiff_subset B) =
      embedOp h (Φ₀ A) * embedOp Finset.sdiff_subset B
/-- C*-algebra `L²` operator norm `‖A‖_∞` on `Matrix n n ℂ`. -/
noncomputable def opNorm {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : ℝ := ‖A‖
/-- Hilbert–Schmidt inner product `⟨X, Y⟩ = Tr(X* Y)`. -/
def hsInner {n : Type*} [Fintype n] (X Y : Matrix n n ℂ) : ℂ := (Xᴴ * Y).trace
/-- Hilbert–Schmidt (Schatten 2-) norm `‖Y‖₂ = √(Re Tr(Y* Y))`. -/
noncomputable def hsNorm {n : Type*} [Fintype n] (Y : Matrix n n ℂ) : ℝ :=
  Real.sqrt (Complex.re (Yᴴ * Y).trace)
/-- Schatten 1-norm (trace norm) `‖M‖₁ = Re Tr(√(M* M))`. -/
noncomputable def trNorm {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) : ℝ :=
  Complex.re (cfc Real.sqrt (Mᴴ * M)).trace
/-- Induced Hilbert–Schmidt operator norm `‖Φ‖_{2 → 2}` on a superoperator `Φ`. -/
noncomputable def superOpHSNorm {n : Type*} [Fintype n] [DecidableEq n]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : ℝ :=
  sSup { r : ℝ | ∃ Y : Matrix n n ℂ, hsNorm Y = 1 ∧ r = hsNorm (Φ Y) }
/-- A quantum state is a positive semidefinite matrix of trace one. -/
def IsState {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1
/-- Matrix exponential `exp(A)` on the C*-algebra `Matrix n n ℂ`. -/
noncomputable def matExp {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) : Matrix n n ℂ := NormedSpace.exp A
/-- Matrix logarithm `log(A)` via Hermitian continuous functional calculus (`0 log 0 = 0`). -/
noncomputable def matLog {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) : Matrix n n ℂ := cfc Real.log A
/-- Gibbs state `σ(D) = e^{-D} / Tr(e^{-D})` at unit inverse temperature. -/
noncomputable def gibbsState {n : Type*} [Fintype n] [DecidableEq n]
    (D : Matrix n n ℂ) : Matrix n n ℂ := (matExp (-D)).trace⁻¹ • matExp (-D)
/-- Canonical Gibbs purification `Ω(D) = √(σ(D))`. -/
noncomputable def gibbsPurif {n : Type*} [Fintype n] [DecidableEq n]
    (D : Matrix n n ℂ) : Matrix n n ℂ := cfc Real.sqrt (gibbsState D)
/-- `Re Tr(ρ (log ρ - log σ))` with the natural logarithm and `0 log 0 = 0`. For a state `ρ` and a positive definite state
`σ` this is the quantum relative entropy `D_rel(ρ ‖ σ)`. Below, `σ` is always a Gibbs state of a Hermitian matrix, so it is
positive definite. For a singular `σ` the usual value `+∞` is not represented. -/
noncomputable def relEnt {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) : ℝ := Complex.re (ρ * (matLog ρ - matLog σ)).trace
/-- A superoperator `U` is a doubled unitary if it preserves the Hilbert–Schmidt inner product. -/
def IsDoubledUnitary {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  ∀ X Y : Matrix n n ℂ, hsInner (U X) (U Y) = hsInner X Y
/-- A superoperator preserves Hermiticity if `U(X*) = (U X)*` for all `X`. -/
def PreservesHermitian {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  ∀ X : Matrix n n ℂ, U (Xᴴ) = (U X)ᴴ
/-- Product-frame on-site Bell state vector `|Bell⟩ = I / √(dim H_Λ)` in Hilbert–Schmidt space. -/
noncomputable def bellState {d q : ℕ} (Λ : Finset (Site d)) : Op d q Λ :=
  ((Real.sqrt ((2 : ℝ) ^ (q * Λ.card)))⁻¹ : ℂ) • (1 : Op d q Λ)
/-- A first-transport doubled unitary frame `(U, Uinv)` for Hamiltonian `D` with
stretched-exponential locality constants `(C, c, θ)`: `U` and `Uinv` are doubled unitaries that
preserve Hermiticity and are inverse to each other, `U` maps `bellState Λ` to `gibbsPurif D`, and
the conjugations in both directions obey the bounds below. For `c > 0` and `θ > 0` this is
stretched-exponential locality. The definition does not require these signs. Theorem 3.3 gives them. -/
def IsFirstTransport {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ)
    (C c θ : ℝ) (U Uinv : SuperOp d q Λ) : Prop :=
  IsDoubledUnitary U ∧ IsDoubledUnitary Uinv ∧
  U.comp Uinv = LinearMap.id ∧ Uinv.comp U = LinearMap.id ∧
  PreservesHermitian U ∧ PreservesHermitian Uinv ∧
  U (bellState Λ) = gibbsPurif D ∧
  ∀ (S : Finset (Site d)) (hS : S ⊆ Λ) (Φ : SuperOp d q Λ),
    SuperOpSupportedIn S hS Φ → ∀ (r : ℕ),
      (∃ Ψ₁ : SuperOp d q Λ,
        SuperOpSupportedIn (nbhd Λ S r) (Finset.filter_subset _ _) Ψ₁ ∧
        superOpHSNorm ((U.comp (Φ.comp Uinv)) - Ψ₁) ≤
          C * (S.card : ℝ) * superOpHSNorm Φ * Real.exp (-c * (r : ℝ) ^ θ)) ∧
      (∃ Ψ₂ : SuperOp d q Λ,
        SuperOpSupportedIn (nbhd Λ S r) (Finset.filter_subset _ _) Ψ₂ ∧
        superOpHSNorm ((Uinv.comp (Φ.comp U)) - Ψ₂) ≤
          C * (S.card : ℝ) * superOpHSNorm Φ * Real.exp (-c * (r : ℝ) ^ θ))

/-! ### Interactions, Gaussian CKG sampler, tensor powers, and ball-unitary circuits -/

/-- A finite-range, bounded-strength Hermitian spin interaction on `ℤ^d` (`q ≥ 1` qubits/site;
fixed inverse temperature absorbed into `D_Z`; empty-support term zero). -/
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
/-- Interaction terms of `I` incident to `x ∈ Λ` inside `Λ`: `V_x = ∑_{Z ⊆ Λ, x ∈ Z} D_Z`. -/
def incidentTerms {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    (Λ : Finset (Site d)) (x : Site d) : Op d q Λ :=
  ∑ Z ∈ (Λ.powerset.filter (fun Z => x ∈ Z)).attach,
    embedOp (Finset.mem_powerset.mp (Finset.mem_filter.mp Z.2).1) (I.term Z.1)
/-- One-defect partial insertion Hamiltonian `D_Λ - (1 - s) V_y` (`0 ≤ s ≤ 1`). -/
def partialInsertionHam {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    (Λ : Finset (Site d)) (y : Site d) (s : ℝ) : Op d q Λ :=
  inducedHam I Λ - (((1 - s : ℝ) : ℂ)) • incidentTerms I Λ y
/-- A restriction-closed family of finite nonempty spin systems on `ℤ^d` (`d ≥ 1`) with uniform
range `r₀` and strength `J`. Every member `(I, Λ)` has a nonempty `Λ`. The family may have no members. -/
structure SystemFamily (d q r₀ : ℕ) (J : ℝ) where
  hd : 1 ≤ d
  mem : Interaction d q r₀ J → Finset (Site d) → Prop
  nonempty_of_mem : ∀ I Λ, mem I Λ → Λ.Nonempty
  closed_subregion : ∀ I Λ Λ', mem I Λ → Λ' ⊆ Λ → Λ'.Nonempty → mem I Λ'
/-- The restriction-closed family of all finite nonempty induced regions of one interaction `I`. -/
def singleInteractionFamily {d q r₀ : ℕ} {J : ℝ} (hd : 1 ≤ d) (I : Interaction d q r₀ J) :
    SystemFamily d q r₀ J where
  hd := hd
  mem I' Λ := I' = I ∧ Λ.Nonempty
  nonempty_of_mem _ _ h := h.2
  closed_subregion _ _ _ h _ hne := ⟨h.1, hne⟩

/-- Single-qubit Pauli matrices `I, σ_x, σ_y, σ_z` indexed by `Fin 4`. -/
def pauli1 (a : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  match a.val with
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | _ => !![1, 0; 0, -1]
/-- Product Pauli matrix on `q` qubits indexed by `u : Fin (4 ^ q)` (`u = 0` is identity). -/
def pauliQ (q : ℕ) (u : Fin (4 ^ q)) : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℂ :=
  Matrix.of fun a b =>
    ∏ j : Fin q,
      pauli1 ⟨(u.val / 4 ^ j.val) % 4, Nat.mod_lt _ (by decide)⟩
        ⟨(a.val / 2 ^ j.val) % 2, Nat.mod_lt _ (by decide)⟩
        ⟨(b.val / 2 ^ j.val) % 2, Nat.mod_lt _ (by decide)⟩
/-- Single-site Pauli operator `u` placed at site `x ∈ Λ` (`Op d q Λ`). -/
def onSitePauli {d q : ℕ} {Λ : Finset (Site d)} {x : Site d} (hx : x ∈ Λ)
    (u : Fin (4 ^ q)) : Op d q Λ :=
  Matrix.of fun a b =>
    if ∀ i : Λ, i.1 ≠ x → a i = b i then pauliQ q u (a ⟨x, hx⟩) (b ⟨x, hx⟩) else 0
/-- Gaussian frequency-filter normalization constant `c_ckg = (2 / π)^{1/4} / √2`. -/
noncomputable def ckgFilterConst : ℝ := (2 / Real.pi) ^ (1 / 4 : ℝ) / Real.sqrt 2
/-- Complex-time Hamiltonian conjugation `α_w(O) = e^{w D} O e^{-w D}`. -/
noncomputable def alphaConj {n : Type*} [Fintype n] [DecidableEq n]
    (D : Matrix n n ℂ) (w : ℂ) (O : Matrix n n ℂ) : Matrix n n ℂ :=
  matExp (w • D) * O * matExp ((-w) • D)
/-- Spectral multiplier `f(ad_D)(A)` acting in an eigenbasis of Hermitian `D`. -/
noncomputable def adFunc {n : Type*} [Fintype n] [DecidableEq n]
    (D : Matrix n n ℂ) (f : ℝ → ℝ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  if hD : D.IsHermitian then
    let U : Matrix n n ℂ := hD.eigenvectorUnitary
    let B : Matrix n n ℂ := Uᴴ * A * U
    U * (Matrix.of fun i j => (f (hD.eigenvalues i - hD.eigenvalues j) : ℂ) * B i j) * Uᴴ
  else 0
/-- Two-sided matrix multiplication superoperator `Y ↦ A * Y * B`. -/
def sandwichOp {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun Y := A * Y * B
  map_add' a b := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c a := by rw [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul]
/-- Symmetrized multiplication superoperator `M_f(Y) = (1/2) (f Y + Y f)`. -/
noncomputable def symMulOp {n : Type*} [Fintype n] [DecidableEq n] (f : Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ := (1 / 2 : ℂ) • (sandwichOp f 1 + sandwichOp 1 f)
/-- Commutator superoperator `ad_W(Y) = W Y - Y W`. -/
def commOp {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ := sandwichOp W 1 - sandwichOp 1 W
/-- The linear map `X ↦ U Y Uᴴ` with `Y i l = ∑ j k, w i j k l * (Uᴴ X U) j k`. For a unitary `U` this is the superoperator
with the entrywise kernel `w` in the basis `U`. Below, `U` is always the eigenvector unitary of a Hermitian matrix. -/
def basisKernelMap {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (w : n → n → n → n → ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X := U * (Matrix.of fun i l => ∑ j : n, ∑ k : n, w i j k l * (Uᴴ * X * U) j k) * Uᴴ
  map_add' a b := by
    have hR : Uᴴ * (a + b) * U = Uᴴ * a * U + Uᴴ * b * U := by
      rw [Matrix.mul_add, Matrix.add_mul]
    have hM : (Matrix.of fun i l => ∑ j : n, ∑ k : n, w i j k l * (Uᴴ * a * U + Uᴴ * b * U) j k) =
        (Matrix.of fun i l => ∑ j : n, ∑ k : n, w i j k l * (Uᴴ * a * U) j k) +
        (Matrix.of fun i l => ∑ j : n, ∑ k : n, w i j k l * (Uᴴ * b * U) j k) := by
      ext i l
      simp only [Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
    show U * (Matrix.of fun i l => ∑ j : n, ∑ k : n, w i j k l * (Uᴴ * (a + b) * U) j k) * Uᴴ = _
    rw [hR, hM, Matrix.mul_add, Matrix.add_mul]
  map_smul' c a := by
    have hR : Uᴴ * (c • a) * U = c • (Uᴴ * a * U) := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    have hM : (Matrix.of fun i l => ∑ j : n, ∑ k : n, w i j k l * (c • (Uᴴ * a * U)) j k) =
        c • (Matrix.of fun i l => ∑ j : n, ∑ k : n, w i j k l * (Uᴴ * a * U) j k) := by
      ext i l
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]
    show U * (Matrix.of fun i l => ∑ j : n, ∑ k : n, w i j k l * (Uᴴ * (c • a) * U) j k) * Uᴴ = _
    rw [hR, hM, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul]
/-- Integrated Schrödinger jump map `ρ ↦ ∫ γ(z) J_u(z) ρ J_u(z)* dz` in the eigenbasis of `D`. -/
noncomputable def ckgJumpMap {n : Type*} [Fintype n] [DecidableEq n]
    (D u : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  if hD : D.IsHermitian then
    let U : Matrix n n ℂ := hD.eigenvectorUnitary; let B := Uᴴ * u * U; let ev := hD.eigenvalues
    basisKernelMap U fun i j k l =>
      (ckgOverlap ckgFilterConst (ev i - ev j) (ev l - ev k) : ℂ) * B i j * star (B l k)
  else 0
/-- Integrated Heisenberg jump map `O ↦ ∫ γ(z) J_u(z)* O J_u(z) dz` in the eigenbasis of `D`. -/
noncomputable def ckgJumpHeisMap {n : Type*} [Fintype n] [DecidableEq n]
    (D u : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  if hD : D.IsHermitian then
    let U : Matrix n n ℂ := hD.eigenvectorUnitary; let B := Uᴴ * u * U; let ev := hD.eigenvalues
    basisKernelMap U fun i j k l =>
      (ckgOverlap ckgFilterConst (ev j - ev i) (ev k - ev l) : ℂ) * star (B j i) * B k l
  else 0
/-- Loss operator `R_u = ∫ γ(z) J_u(z)* J_u(z) dz = ckgJumpHeisMap D u 1`. -/
noncomputable def ckgR_op {n : Type*} [Fintype n] [DecidableEq n]
    (D u : Matrix n n ℂ) : Matrix n n ℂ := ckgJumpHeisMap D u 1
/-- Coherent correction `H_{c, u} = (i / 2) tanh(ad_D / 4) R_u`. -/
noncomputable def ckgHc_op {n : Type*} [Fintype n] [DecidableEq n]
    (D u : Matrix n n ℂ) : Matrix n n ℂ :=
  (Complex.I / 2) • adFunc D (fun a => Real.tanh (a / 4)) (ckgR_op D u)
/-- Single-coupling Schrödinger generator `ρ ↦ -i [H_{c,u}, ρ] + Φ_u(ρ) - (1/2) {R_u, ρ}`. -/
noncomputable def ckgLStarCoupling {n : Type*} [Fintype n] [DecidableEq n]
    (D u : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  (-Complex.I) • commOp (ckgHc_op D u) + ckgJumpMap D u - symMulOp (ckgR_op D u)
/-- Sitewise Schrödinger Lindbladian `L_{*, x}[D]` summed over the `4^q - 1` nonidentity Paulis. -/
noncomputable def ckgLStarSite {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ)
    {x : Site d} (hx : x ∈ Λ) : SuperOp d q Λ :=
  ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0), ckgLStarCoupling D (onSitePauli hx u)
/-- Full Gaussian CKG Schrödinger generator `L_*[D] = ∑_{x ∈ Λ} L_{*, x}[D]`. -/
noncomputable def ckgLStar {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ) : SuperOp d q Λ :=
  ∑ x ∈ Λ.attach, ckgLStarSite D x.2
/-- Semigroup exponential `e^{t Φ}` for any superoperator `Φ` on `Matrix n n ℂ`. -/
noncomputable def expSuperOp {n : Type*} [Fintype n] [DecidableEq n]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  (NormedSpace.exp ((t : ℂ) • LinearMap.toContinuousLinearMap Φ)).toLinearMap
/-- Schrödinger evolution `e^{t L_*[D]} ρ` at time `t`. -/
noncomputable def evolveState {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ)
    (t : ℝ) (ρ : Op d q Λ) : Op d q Λ := expSuperOp (ckgLStar D) t ρ
/-- Single-coupling annihilator `B_u(v, z) Y = α_{iv}(J_u(z)) Y - Y α_{iv + 1/2}(J_u(z))`. -/
noncomputable def ckgBCoupling {n : Type*} [Fintype n] [DecidableEq n]
    (D u : Matrix n n ℂ) (v z : ℝ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  let Jz := adFunc D (fun k => ckgFilter ckgFilterConst k z) u
  sandwichOp (alphaConj D (Complex.I * (v : ℂ)) Jz) 1 -
    sandwichOp 1 (alphaConj D (Complex.I * (v : ℂ) + (1 / 2 : ℂ)) Jz)
/-- Annihilator superoperator `B_{x, u}(v, z) Y` (eq. (1.2)). -/
noncomputable def ckgB {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ)
    {x : Site d} (hx : x ∈ Λ) (u : Fin (4 ^ q)) (v z : ℝ) (Y : Op d q Λ) : Op d q Λ :=
  ckgBCoupling D (onSitePauli hx u) v z Y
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
    (Y : Op d q Λ) : ℝ := ∑ x ∈ Λ.attach, ckgDirichletSite D x.2 Y
/-- Tensor-sum Dirichlet form `E^{(m)}(Y)` on `m` independent copies (including entangled `Y`). -/
noncomputable def tensorDirichlet {m d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ)
    (Y : TensorOp m d q Λ) : ℝ :=
  let Dm := tensorHam (m := m) D
  ∑ c : Fin m, ∑ x ∈ Λ.attach, ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
    ∫ p : ℝ × ℝ,
      let Jz := adFunc Dm (fun k => ckgFilter ckgFilterConst k p.2) (embedCopy c (onSitePauli x.2 u))
      let Bv := alphaConj Dm (Complex.I * (p.1 : ℂ)) Jz * Y -
        Y * alphaConj Dm (Complex.I * (p.1 : ℂ) + (1 / 2 : ℂ)) Jz
      ckgMuDensity p * (hsNorm Bv) ^ 2
/-- Parallel layer of arbitrary doubled-lattice unitaries on pairwise-disjoint balls `B_x(r)` (`r ≤ R`). -/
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
/-- Doubled-lattice circuit of arbitrary ball unitaries. `maxRadius` is a common upper bound for
the gate radii. No gate has to attain it, and there may be no layers. -/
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

/-! ### The conditions of Theorem 1.1 -/

/-- Condition (i): uniform exponential screening (eq. (1.1)) for nonempty disjoint sets `X` and `E` of sites of the
region and an arbitrary Hermitian `K` on `E`. -/
def HasExpScreening {d q r₀ : ℕ} {J : ℝ} (Fam : SystemFamily d q r₀ J) : Prop :=
  ∃ C c a : ℝ, 0 < C ∧ 0 < c ∧ 0 ≤ a ∧
    ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
      ∀ (X E : Finset (Site d)) (_hX : X ⊆ Λ) (hE : E ⊆ Λ),
        X.Nonempty → E.Nonempty → Disjoint X E → ∀ (K : Op d q E), K.IsHermitian →
          let D := inducedHam I Λ
          trNorm (partialTrace (X := X) (gibbsState (D + embedOp hE K) - gibbsState D)) ≤
            C * (X.card : ℝ) ^ a * Real.exp (-c * (setDist X E : ℝ))
/-- Condition (ii): uniform `L²` logarithmic Sobolev inequality for Hermitian `Y`, `‖Y‖₂ = 1`. -/
def HasUniformL2LSI {d q r₀ : ℕ} {J : ℝ} (Fam : SystemFamily d q r₀ J) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
      let D := inducedHam I Λ
      ∀ (Y : Op d q Λ), Y.IsHermitian → hsNorm Y = 1 →
        relEnt (Y * Y) (gibbsState D) ≤ C * ckgDirichlet D Y
/-- Uniform `L²` LSI on all independent tensor powers `m ≥ 1` (one constant `C` before `m`,
valid for arbitrary Hermitian unit amplitudes including entangled copies). -/
def HasUniformTensorL2LSI {d q r₀ : ℕ} {J : ℝ} (Fam : SystemFamily d q r₀ J) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (m : ℕ), 1 ≤ m → ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
      let D := inducedHam I Λ
      ∀ (Y : TensorOp m d q Λ), Y.IsHermitian → hsNorm Y = 1 →
        relEnt (Y * Y) (gibbsState (tensorHam (m := m) D)) ≤ C * tensorDirichlet (m := m) D Y
/-- Condition (iii): uniform MLSI in entropy contraction form `D_rel(e^{t L_*} ρ ‖ σ) ≤ e^{-ct} D_rel(ρ ‖ σ)`. -/
def HasUniformMLSI {d q r₀ : ℕ} {J : ℝ} (Fam : SystemFamily d q r₀ J) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
      let D := inducedHam I Λ
      ∀ (ρ : Op d q Λ), IsState ρ → ∀ (t : ℝ), 0 ≤ t →
        relEnt (evolveState D t ρ) (gibbsState D) ≤ Real.exp (-c * t) * relEnt ρ (gibbsState D)
/-- Condition (iv): uniform logarithmic trace-norm mixing `‖e^{t L_*} ρ - σ‖₁ ≤ ε` for `0 < ε < 1` and `t ≥ C log(2n/ε)`. -/
def HasLogTraceMixing {d q r₀ : ℕ} {J : ℝ} (Fam : SystemFamily d q r₀ J) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
      let D := inducedHam I Λ
      ∀ (ρ : Op d q Λ), IsState ρ → ∀ (ε t : ℝ), 0 < ε → ε < 1 →
        C * Real.log (2 * (Λ.card : ℝ) / ε) ≤ t →
          trNorm (evolveState D t ρ - gibbsState D) ≤ ε
/-- Theorem 1.1 final assertion: canonical purification preparation from on-site Bell pairs
within `ε` by a ball-unitary circuit of depth and max radius `≤ C log^k(2n/ε)`
(no elementary gate synthesis bound). -/
def HasPolylogPurificationPrep {d q r₀ : ℕ} {J : ℝ} (Fam : SystemFamily d q r₀ J) : Prop :=
  ∃ C k : ℝ, 0 < C ∧ 0 < k ∧
    ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
      let D := inducedHam I Λ
      ∀ (ε : ℝ), 0 < ε → ε < 1 →
        ∃ circ : BallCircuit (q := q) Λ,
          (circ.depth : ℝ) ≤ C * (Real.log (2 * (Λ.card : ℝ) / ε)) ^ k ∧
          (circ.maxRadius : ℝ) ≤ C * (Real.log (2 * (Λ.card : ℝ) / ε)) ^ k ∧
          hsNorm (applyCircuit circ (bellState Λ) - gibbsPurif D) ≤ ε

end QuantumThermalizationRegistry

end

section PrivateBridge

namespace QuantumThermalizationRegistry

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

private lemma ckgOverlap_eq :
    ckgOverlap ckgFilterConst = QuantumThermalization.ckgOverlap QuantumThermalization.ckgFilterConst := rfl
private lemma gibbsPurif_eq {n : Type*} [Fintype n] [DecidableEq n] (D : Matrix n n ℂ) :
    gibbsPurif D = QuantumThermalization.gibbsPurif D := rfl
private lemma hsNorm_eq {n : Type*} [Fintype n] (Y : Matrix n n ℂ) :
    hsNorm Y = QuantumThermalization.hsNorm Y := rfl
private lemma bellState_eq {d q : ℕ} (Λ : Finset (Site d)) :
    bellState (q := q) Λ = QuantumThermalization.bellState (q := q) Λ := rfl
private lemma ckgJumpMap_eq {n : Type*} [Fintype n] [DecidableEq n]
    (D u : Matrix n n ℂ) : ckgJumpMap D u = QuantumThermalization.ckgJumpMap D u := by
  unfold ckgJumpMap QuantumThermalization.ckgJumpMap
  split_ifs with hD
  · ext ρ i l
    simp only [basisKernelMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine congrArg (· * _) ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine congrArg (_ * ·) ?_
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [ckgOverlap_eq]; ring
  · rfl

private lemma ckgJumpHeisMap_eq {n : Type*} [Fintype n] [DecidableEq n]
    (D u : Matrix n n ℂ) : ckgJumpHeisMap D u = QuantumThermalization.ckgJumpHeisMap D u := by
  unfold ckgJumpHeisMap QuantumThermalization.ckgJumpHeisMap
  split_ifs with hD
  · ext O i l
    simp only [basisKernelMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine congrArg (· * _) ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine congrArg (_ * ·) ?_
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [ckgOverlap_eq]; ring
  · rfl

private lemma ckgR_op_eq {n : Type*} [Fintype n] [DecidableEq n] (D u : Matrix n n ℂ) :
    ckgR_op D u = QuantumThermalization.ckgR_op D u := by
  simp [ckgR_op, QuantumThermalization.ckgR_op, ckgJumpHeisMap_eq]

private lemma ckgHc_op_eq {n : Type*} [Fintype n] [DecidableEq n] (D u : Matrix n n ℂ) :
    ckgHc_op D u = QuantumThermalization.ckgHc_op D u := by
  simp [ckgHc_op, QuantumThermalization.ckgHc_op, ckgR_op_eq]; rfl

private lemma ckgLStarCoupling_eq {n : Type*} [Fintype n] [DecidableEq n] (D u : Matrix n n ℂ) :
    ckgLStarCoupling D u = QuantumThermalization.ckgLStarCoupling D u := by
  ext ρ i j
  simp [ckgLStarCoupling, QuantumThermalization.ckgLStarCoupling,
    commOp, symMulOp, sandwichOp, ckgHc_op_eq, ckgR_op_eq, ckgJumpMap_eq]
  ring

private lemma ckgLStarSite_eq {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ)
    {x : Site d} (hx : x ∈ Λ) :
    ckgLStarSite D hx = QuantumThermalization.ckgLStarSite D hx := by
  unfold ckgLStarSite QuantumThermalization.ckgLStarSite
  exact Finset.sum_congr rfl fun u _ => ckgLStarCoupling_eq D _

private lemma ckgLStar_eq {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ) :
    ckgLStar D = QuantumThermalization.ckgLStar D := by
  unfold ckgLStar QuantumThermalization.ckgLStar
  exact Finset.sum_congr rfl fun x _ => ckgLStarSite_eq D x.2

private lemma evolveState_eq {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ) (t : ℝ)
    (ρ : Op d q Λ) : evolveState D t ρ = QuantumThermalization.evolveState D t ρ := by
  simp [evolveState, QuantumThermalization.evolveState, ckgLStar_eq]; rfl

private lemma ckgBCoupling_eq {n : Type*} [Fintype n] [DecidableEq n]
    (D u : Matrix n n ℂ) (v z : ℝ) :
    ckgBCoupling D u v z = QuantumThermalization.ckgBCoupling D u v z := by
  ext Y i j
  simp [ckgBCoupling, QuantumThermalization.ckgBCoupling, sandwichOp]; rfl

private lemma ckgDirichlet_eq {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ) (Y : Op d q Λ) :
    ckgDirichlet D Y = QuantumThermalization.ckgDirichlet D Y := by
  unfold ckgDirichlet QuantumThermalization.ckgDirichlet
    ckgDirichletSite QuantumThermalization.ckgDirichletSite
    ckgB QuantumThermalization.ckgB
  simp only [ckgBCoupling_eq]; rfl

private def toLibInteraction {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J) :
    QuantumThermalization.Interaction d q r₀ J where
  hq := I.hq
  hJ := I.hJ
  term := I.term
  term_herm := I.term_herm
  term_empty := I.term_empty
  term_range := I.term_range
  strength_bound := I.strength_bound

private def fromLibInteraction {d q r₀ : ℕ} {J : ℝ}
    (I : QuantumThermalization.Interaction d q r₀ J) : Interaction d q r₀ J where
  hq := I.hq
  hJ := I.hJ
  term := I.term
  term_herm := I.term_herm
  term_empty := I.term_empty
  term_range := I.term_range
  strength_bound := I.strength_bound

private lemma fromLib_toLib_interaction {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J) :
    fromLibInteraction (toLibInteraction I) = I := by cases I; rfl

private lemma inducedHam_toLib {d q r₀ : ℕ} {J : ℝ} (I : Interaction d q r₀ J)
    (Λ : Finset (Site d)) :
    QuantumThermalization.inducedHam (toLibInteraction I) Λ = inducedHam I Λ := rfl

private def toLibFam {d q r₀ : ℕ} {J : ℝ} (Fam : SystemFamily d q r₀ J) :
    QuantumThermalization.SystemFamily d q r₀ J where
  hd := Fam.hd
  mem I Λ := Fam.mem (fromLibInteraction I) Λ
  nonempty_of_mem _ _ h := Fam.nonempty_of_mem _ _ h
  closed_subregion _ _ _ h hsub hne := Fam.closed_subregion _ _ _ h hsub hne

private def fromLibLayer {d q : ℕ} {Λ : Finset (Site d)} {R : ℕ}
    (L : QuantumThermalization.BallUnitaryLayer (q := q) Λ R) : BallUnitaryLayer (q := q) Λ R where
  centers := L.centers
  centers_sub := L.centers_sub
  radius := L.radius
  radius_le := L.radius_le
  disjoint_balls := L.disjoint_balls
  gate := L.gate
  gate_unitary := L.gate_unitary
  gate_supported := L.gate_supported

private def fromLibCircuit {d q : ℕ} {Λ : Finset (Site d)}
    (C : QuantumThermalization.BallCircuit (q := q) Λ) : BallCircuit (q := q) Λ where
  maxRadius := C.maxRadius
  layers := C.layers.map fromLibLayer

private lemma applyCircuit_fromLib {d q : ℕ} {Λ : Finset (Site d)}
    (C : QuantumThermalization.BallCircuit (q := q) Λ) (v : Op d q Λ) :
    applyCircuit (fromLibCircuit C) v = QuantumThermalization.applyCircuit C v := by
  unfold applyCircuit QuantumThermalization.applyCircuit fromLibCircuit
  dsimp only
  induction C.layers generalizing v with
  | nil => rfl
  | cons L Ls ih => exact ih _

private lemma hasExpScreening_iff {d q r₀ : ℕ} {J : ℝ} (Fam : SystemFamily d q r₀ J) :
    HasExpScreening Fam ↔ QuantumThermalization.HasExpScreening (toLibFam Fam) := by
  constructor
  · rintro ⟨C, c, a, hC, hc, ha, h⟩
    exact ⟨C, c, a, hC, hc, ha, fun I Λ hmem => h (fromLibInteraction I) Λ hmem⟩
  · rintro ⟨C, c, a, hC, hc, ha, h⟩
    refine ⟨C, c, a, hC, hc, ha, fun I Λ hmem => ?_⟩
    have hmem' : (toLibFam Fam).mem (toLibInteraction I) Λ := by
      change Fam.mem (fromLibInteraction (toLibInteraction I)) Λ
      rwa [fromLib_toLib_interaction]
    exact h (toLibInteraction I) Λ hmem'

private lemma hasUniformL2LSI_iff {d q r₀ : ℕ} {J : ℝ} (Fam : SystemFamily d q r₀ J) :
    HasUniformL2LSI Fam ↔ QuantumThermalization.HasUniformL2LSI (toLibFam Fam) := by
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, fun I Λ hmem Y hY hn => ?_⟩
    rw [← ckgDirichlet_eq]; exact h (fromLibInteraction I) Λ hmem Y hY hn
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, fun I Λ hmem Y hY hn => ?_⟩
    have hmem' : (toLibFam Fam).mem (toLibInteraction I) Λ := by
      change Fam.mem (fromLibInteraction (toLibInteraction I)) Λ
      rwa [fromLib_toLib_interaction]
    rw [ckgDirichlet_eq]; exact h (toLibInteraction I) Λ hmem' Y hY hn

private lemma hasUniformTensorL2LSI_iff {d q r₀ : ℕ} {J : ℝ} (Fam : SystemFamily d q r₀ J) :
    HasUniformTensorL2LSI Fam ↔ QuantumThermalization.HasUniformTensorL2LSI (toLibFam Fam) := by
  constructor
  · rintro ⟨C, hC, h⟩
    exact ⟨C, hC, fun m hm I Λ hmem => h m hm (fromLibInteraction I) Λ hmem⟩
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, fun m hm I Λ hmem => ?_⟩
    have hmem' : (toLibFam Fam).mem (toLibInteraction I) Λ := by
      change Fam.mem (fromLibInteraction (toLibInteraction I)) Λ
      rwa [fromLib_toLib_interaction]
    exact h m hm (toLibInteraction I) Λ hmem'

private lemma hasUniformMLSI_iff {d q r₀ : ℕ} {J : ℝ} (Fam : SystemFamily d q r₀ J) :
    HasUniformMLSI Fam ↔ QuantumThermalization.HasUniformMLSI (toLibFam Fam) := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, fun I Λ hmem ρ hρ t ht => ?_⟩
    rw [← evolveState_eq]; exact h (fromLibInteraction I) Λ hmem ρ hρ t ht
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, fun I Λ hmem ρ hρ t ht => ?_⟩
    have hmem' : (toLibFam Fam).mem (toLibInteraction I) Λ := by
      change Fam.mem (fromLibInteraction (toLibInteraction I)) Λ
      rwa [fromLib_toLib_interaction]
    rw [evolveState_eq]; exact h (toLibInteraction I) Λ hmem' ρ hρ t ht

private lemma hasLogTraceMixing_iff {d q r₀ : ℕ} {J : ℝ} (Fam : SystemFamily d q r₀ J) :
    HasLogTraceMixing Fam ↔ QuantumThermalization.HasLogTraceMixing (toLibFam Fam) := by
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, fun I Λ hmem ρ hρ ε t hε hε1 ht => ?_⟩
    rw [← evolveState_eq]; exact h (fromLibInteraction I) Λ hmem ρ hρ ε t hε hε1 ht
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, fun I Λ hmem ρ hρ ε t hε hε1 ht => ?_⟩
    have hmem' : (toLibFam Fam).mem (toLibInteraction I) Λ := by
      change Fam.mem (fromLibInteraction (toLibInteraction I)) Λ
      rwa [fromLib_toLib_interaction]
    rw [evolveState_eq]; exact h (toLibInteraction I) Λ hmem' ρ hρ ε t hε hε1 ht

private lemma hasPolylogPurificationPrep_of_lib {d q r₀ : ℕ} {J : ℝ} (Fam : SystemFamily d q r₀ J)
    (h : QuantumThermalization.HasPolylogPurificationPrep (toLibFam Fam)) :
    HasPolylogPurificationPrep Fam := by
  obtain ⟨C, k, hC, hk, hprep⟩ := h
  refine ⟨C, k, hC, hk, fun I Λ hmem ε hε hε1 => ?_⟩
  have hmem' : (toLibFam Fam).mem (toLibInteraction I) Λ := by
    change Fam.mem (fromLibInteraction (toLibInteraction I)) Λ
    rwa [fromLib_toLib_interaction]
  obtain ⟨circ, hdepth, hrad, herr⟩ := hprep (toLibInteraction I) Λ hmem' ε hε hε1
  refine ⟨fromLibCircuit circ, ?_, hrad, ?_⟩
  · simpa [BallCircuit.depth, QuantumThermalization.BallCircuit.depth, fromLibCircuit] using hdepth
  · simpa only [applyCircuit_fromLib, hsNorm_eq, bellState_eq, gibbsPurif_eq,
      inducedHam_toLib] using herr

end QuantumThermalizationRegistry

end PrivateBridge

@[expose] public section

namespace QuantumThermalizationRegistry

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### The three theorems -/

/-- **Theorem 1.1.** For every family of finite nonempty regions that is closed under restriction, the
following are equivalent, each with constants that do not depend on the region: boundary insensitivity,
the `L²` logarithmic Sobolev inequality, the same inequality on all independent copies, the modified
logarithmic Sobolev inequality, and trace-norm mixing up to `0 < ε < 1` in time `C log (2n/ε)`. Boundary insensitivity
also gives, for every `0 < ε < 1`, circuits of ball unitaries of depth and radius at most
`C (log (2n/ε))^k` that prepare the canonical purification from on-site Bell pairs up to an error `ε`
in the Hilbert–Schmidt norm. -/
theorem thm_1_1_equivalence_and_preparation {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J) :
    ((HasExpScreening Fam ↔ HasUniformL2LSI Fam) ∧
     (HasUniformL2LSI Fam ↔ HasUniformTensorL2LSI Fam) ∧
     (HasUniformTensorL2LSI Fam ↔ HasUniformMLSI Fam) ∧
     (HasUniformMLSI Fam ↔ HasLogTraceMixing Fam)) ∧
    (HasExpScreening Fam → HasPolylogPurificationPrep Fam) := by
  have hlib := QuantumThermalization.thm_1_1_equivalence_and_preparation
    (toLibFam Fam)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (hasExpScreening_iff Fam).trans (hlib.1.1.trans (hasUniformL2LSI_iff Fam).symm)
  · exact (hasUniformL2LSI_iff Fam).trans (hlib.1.2.1.trans (hasUniformTensorL2LSI_iff Fam).symm)
  · exact (hasUniformTensorL2LSI_iff Fam).trans (hlib.1.2.2.1.trans (hasUniformMLSI_iff Fam).symm)
  · exact (hasUniformMLSI_iff Fam).trans (hlib.1.2.2.2.trans (hasLogTraceMixing_iff Fam).symm)
  · intro hS
    exact hasPolylogPurificationPrep_of_lib Fam (hlib.2 ((hasExpScreening_iff Fam).mp hS))

/-- **Theorem 7.2.** Boundary insensitivity gives an `L²` logarithmic Sobolev inequality with one
constant for all regions and all numbers `m ≥ 1` of independent copies, for every Hermitian unit vector,
entangled ones included, and a uniform modified logarithmic Sobolev inequality. -/
theorem thm_7_2_uniform_tensor_l2_lsi_and_mlsi {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (hScreen : HasExpScreening Fam) :
    HasUniformTensorL2LSI Fam ∧ HasUniformMLSI Fam := by
  have hlib := QuantumThermalization.thm_7_2_uniform_tensor_l2_lsi_and_mlsi
    (toLibFam Fam)
    ((hasExpScreening_iff Fam).mp hScreen)
  exact ⟨(hasUniformTensorL2LSI_iff Fam).mpr hlib.1, (hasUniformMLSI_iff Fam).mpr hlib.2⟩

/-- **Theorem 3.3.** Boundary insensitivity gives constants `C, c > 0` and `0 < θ ≤ 1` such that for
every region of the family, every site `y` of the region and every `s ∈ [0, 1]` there is a doubled unitary that maps
the Bell state to the purified Gibbs state of the Hamiltonian with the terms at `y` scaled by `s`, with
stretched-exponential locality in both directions. The case `s = 1` is the full Hamiltonian. -/
theorem thm_3_3_first_transport_unitary {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J) (hScreen : HasExpScreening Fam) :
    ∃ C c θ : ℝ, 0 < C ∧ 0 < c ∧ 0 < θ ∧ θ ≤ 1 ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
        ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ∃ U Uinv : SuperOp d q Λ,
            IsFirstTransport (partialInsertionHam I Λ y s) C c θ U Uinv := by
  obtain ⟨C, c, θ, hC, hc, hθ, hθ1, hlib⟩ := QuantumThermalization.thm_3_3_first_transport_unitary
    (toLibFam Fam)
    ((hasExpScreening_iff Fam).mp hScreen)
  refine ⟨C, c, θ, hC, hc, hθ, hθ1, fun I Λ hmem y hy s hs => ?_⟩
  have hmem' : (toLibFam Fam).mem (toLibInteraction I) Λ := by
    change Fam.mem (fromLibInteraction (toLibInteraction I)) Λ
    rwa [fromLib_toLib_interaction]
  exact hlib (toLibInteraction I) Λ hmem' y hy s hs

end QuantumThermalizationRegistry
