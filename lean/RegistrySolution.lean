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
# Proof of Standalone Boundary Insensitivity and Quantum Thermalization Statements

Proof module discharging the standalone Palomar statements of *Boundary Insensitivity
Unlocks Logarithmic-Time Quantum Thermalization at One Temperature in Every Dimension*:
- **Theorem 1.1** (`thm_1_1_equivalence_and_preparation`): on any restriction-closed family
  of finite nonempty bounded finite-range spin systems on `ℤ^d` at one fixed temperature,
  exponential boundary insensitivity (screening) is equivalent to uniform `L²` LSI, uniform
  tensor-power `L²` LSI across all independent copies, uniform MLSI in entropy contraction
  form, and logarithmic trace-norm mixing of the Gaussian Chen–Kastoryano–Gilyén (CKG)
  sampler; under these conditions, the canonical Gibbs purification is prepared from on-site
  Bell pairs by a doubled-lattice circuit of arbitrary ball unitaries of polylogarithmic
  depth and gate radii (no elementary gate synthesis bound is claimed).
- **Theorem 7.2** (`thm_7_2_uniform_tensor_l2_lsi_and_mlsi`): uniform tensor-power `L²` LSI
  (with one constant before copy count `m ≥ 1` and arbitrary entangled inputs) and uniform
  MLSI under exponential screening.
- **Theorem 3.3** (`thm_3_3_first_transport_unitary`): first-transport doubled unitary frames
  with stretched-exponential locality for induced and one-defect partial-insertion
  Hamiltonians under exponential screening.

All six cited external-literature input bundles (`RankDoublingInputs`,
`ClassicalFourierInputs`, `QuantumInfoInputs`, `LiebRobinsonInputs`, `SpectralFlowInputs`,
`CitedCKGAndCDL`) are passed explicitly as parameters (all six for Theorems 1.1 and 7.2;
all five except `RankDoublingInputs` for Theorem 3.3); no paper-specific deduction or
equivalence is placed in any input bundle. This proof module discharges all three compared theorems from `RegistryChallenge` with
zero open proofs and only Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`), privately importing `QuantumThermalization.Paper.Statements`.
-/

@[expose] public section

namespace QuantumThermalizationRegistry

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### Lattice geometry, scalar entropy, and Gaussian CKG kernels -/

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
/-- Scalar entropy function `f(u) = u² log(u²)` (with `0 log 0 = 0`). -/
noncomputable def fEntScalar (u : ℝ) : ℝ := u ^ 2 * Real.log (u ^ 2)
/-- First derivative `f'(u) = 2 u (log(u²) + 1)` (extended continuously by `0` at `u = 0`). -/
noncomputable def fEntDeriv (u : ℝ) : ℝ := 2 * u * (Real.log (u ^ 2) + 1)
/-- Divided difference `(f')^{[1]}(x, y)` (diagonal `2 log(x²) + 6` for `x ≠ 0`, `0` at `0`). -/
noncomputable def fEntDivDiff (x y : ℝ) : ℝ :=
  if x = y then (if x = 0 then 0 else 2 * Real.log (x ^ 2) + 6)
  else (fEntDeriv x - fEntDeriv y) / (x - y)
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
/-- Superoperators on the `m`-copy tensor-power operator algebra `B(H_Λ^{⊗ m})`. -/
abbrev TensorSuperOp (m d q : ℕ) (Λ : Finset (Site d)) :=
  TensorOp m d q Λ →ₗ[ℂ] TensorOp m d q Λ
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
/-- Partial trace `Tr_{Λ \ X} : Op d q Λ → Op d q X`. -/
def partialTrace {d q : ℕ} {X Λ : Finset (Site d)} (M : Op d q Λ) : Op d q X :=
  Matrix.of fun a b => ∑ c : Config d q (Λ \ X), M (mergeConfig a c) (mergeConfig b c)
/-- Embed an operator `A` on `Λ` into copy `c : Fin m` of `TensorOp m d q Λ`. -/
def embedCopy {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m) (A : Op d q Λ) :
    TensorOp m d q Λ :=
  Matrix.of fun a b => if ∀ c' : Fin m, c' ≠ c → a c' = b c' then A (a c) (b c) else 0
/-- Embed a single-copy superoperator `Φ` into copy `c : Fin m` of `TensorSuperOp m d q Λ`. -/
def embedCopySuperOp {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m)
    (Φ : SuperOp d q Λ) : TensorSuperOp m d q Λ where
  toFun M := Matrix.of fun a b =>
    (Φ (Matrix.of fun u v => M (Function.update a c u) (Function.update b c v))) (a c) (b c)
  map_add' M₁ M₂ := by
    ext a b
    change (Φ ((Matrix.of fun u v => M₁ (Function.update a c u) (Function.update b c v)) +
      (Matrix.of fun u v => M₂ (Function.update a c u) (Function.update b c v)))) (a c) (b c) = _
    rw [map_add]; rfl
  map_smul' r M := by
    ext a b
    change (Φ (r • (Matrix.of fun u v => M (Function.update a c u) (Function.update b c v)))) (a c) (b c) = _
    rw [map_smul]; rfl
/-- Tensor product `A^{⊗ m}` of `m` identical operators on `TensorOp m d q Λ`. -/
def tensorProdOp {m d q : ℕ} {Λ : Finset (Site d)} (A : Op d q Λ) : TensorOp m d q Λ :=
  Matrix.of fun a b => ∏ c : Fin m, A (a c) (b c)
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
/-- Induced operator norm `‖Φ‖_{∞ → ∞}` on a superoperator `Φ`. -/
noncomputable def superOpOpNorm {n : Type*} [Fintype n] [DecidableEq n]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : ℝ :=
  sSup { r : ℝ | ∃ O : Matrix n n ℂ, opNorm O = 1 ∧ r = opNorm (Φ O) }
/-- Tensoring a superoperator `Φ` with the identity on an idle ancilla `Fin k`. -/
def superOpTensorId {n : Type*} [Fintype n] [DecidableEq n] (k : ℕ)
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Matrix (n × Fin k) (n × Fin k) ℂ →ₗ[ℂ] Matrix (n × Fin k) (n × Fin k) ℂ where
  toFun M := Matrix.of fun p q => (Φ (Matrix.of fun i j => M (i, p.2) (j, q.2))) p.1 q.1
  map_add' M N := by
    ext ⟨i, a⟩ ⟨j, b⟩
    change (Φ ((Matrix.of fun i' j' => M (i', a) (j', b)) +
      (Matrix.of fun i' j' => N (i', a) (j', b)))) i j = _
    rw [map_add]; rfl
  map_smul' c M := by
    ext ⟨i, a⟩ ⟨j, b⟩
    change (Φ (c • (Matrix.of fun i' j' => M (i', a) (j', b)))) i j = _
    rw [map_smul]; rfl
/-- Completely bounded operator norm `‖Φ‖_cb = sup_{k ≥ 1} ‖Φ ⊗ Id_k‖_{∞ → ∞}`. -/
noncomputable def superOpCBNorm {n : Type*} [Fintype n] [DecidableEq n]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : ℝ :=
  sSup { r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ r = superOpOpNorm (superOpTensorId k Φ) }
/-- Chen–Ding–Lu `(5.8)` quasi-local norm `‖T‖_{p, x} = inf ∑_{r ≤ R} (1 + r)^p ‖T_r‖_{2 → 2}`. -/
noncomputable def quasilocalNorm {d q : ℕ} {Λ : Finset (Site d)}
    (p : ℝ) (x : Site d) (T : SuperOp d q Λ) : ℝ :=
  sInf { val : ℝ | ∃ (R : ℕ) (Tr : ℕ → SuperOp d q Λ),
    (∀ r ≤ R, SuperOpSupportedIn (ball Λ x r) (Finset.filter_subset _ _) (Tr r)) ∧
    T = ∑ r ∈ Finset.range (R + 1), Tr r ∧
    val = ∑ r ∈ Finset.range (R + 1), (1 + (r : ℝ)) ^ p * superOpHSNorm (Tr r) }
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
/-- Quantum relative entropy `D_rel(ρ ‖ σ) = Re Tr(ρ (log ρ - log σ))` (natural log). -/
noncomputable def relEnt {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) : ℝ := Complex.re (ρ * (matLog ρ - matLog σ)).trace
/-- Sandwiched Rényi-2 divergence `D̃₂(ρ ‖ σ) = log ‖σ^{-1/4} ρ σ^{-1/4}‖₂²`. -/
noncomputable def renyi2 {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) : ℝ :=
  let s := cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) σ
  Real.log ((hsNorm (s * ρ * s)) ^ 2)
/-- Unitary matrix predicate `Uᴴ U = 1` and `U Uᴴ = 1`. -/
def IsUnitaryMat {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ) : Prop :=
  Uᴴ * U = 1 ∧ U * Uᴴ = 1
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
stretched-exponential locality constants `(C, c, θ)`: mutually inverse Hermiticity-preserving
doubled unitaries mapping `bellState Λ` to `gibbsPurif D` with stretched-exponential
conjugation locality in both directions. -/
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
range `r₀` and strength `J` (note: empty membership is syntactically allowed by `mem`). -/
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
/-- Left-multiplication superoperator `Y ↦ P * Y`. -/
def leftMulOp {n : Type*} [Fintype n] [DecidableEq n] (P : Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ := sandwichOp P 1
/-- Symmetrized multiplication superoperator `M_f(Y) = (1/2) (f Y + Y f)`. -/
noncomputable def symMulOp {n : Type*} [Fintype n] [DecidableEq n] (f : Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ := (1 / 2 : ℂ) • (sandwichOp f 1 + sandwichOp 1 f)
/-- Commutator superoperator `ad_W(Y) = W Y - Y W`. -/
def commOp {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ := sandwichOp W 1 - sandwichOp 1 W
/-- Linear superoperator acting in unitary basis `U` by entrywise kernel `w i j k l`. -/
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
/-- Single-coupling Heisenberg generator `O ↦ i [H_{c,u}, O] + Φ_u*(O) - (1/2) {R_u, O}`. -/
noncomputable def ckgLHeisCoupling {n : Type*} [Fintype n] [DecidableEq n]
    (D u : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  Complex.I • commOp (ckgHc_op D u) + ckgJumpHeisMap D u - symMulOp (ckgR_op D u)
/-- Sitewise Schrödinger Lindbladian `L_{*, x}[D]` summed over the `4^q - 1` nonidentity Paulis. -/
noncomputable def ckgLStarSite {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ)
    {x : Site d} (hx : x ∈ Λ) : SuperOp d q Λ :=
  ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0), ckgLStarCoupling D (onSitePauli hx u)
/-- Sitewise Heisenberg Lindbladian `L_x[D]` summed over the `4^q - 1` nonidentity Paulis. -/
noncomputable def ckgLHeisSite {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ)
    {x : Site d} (hx : x ∈ Λ) : SuperOp d q Λ :=
  ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0), ckgLHeisCoupling D (onSitePauli hx u)
/-- Full Gaussian CKG Schrödinger generator `L_*[D] = ∑_{x ∈ Λ} L_{*, x}[D]`. -/
noncomputable def ckgLStar {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ) : SuperOp d q Λ :=
  ∑ x ∈ Λ.attach, ckgLStarSite D x.2
/-- Full Gaussian CKG Heisenberg generator `L[D] = ∑_{x ∈ Λ} L_x[D]`. -/
noncomputable def ckgLHeis {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ) : SuperOp d q Λ :=
  ∑ x ∈ Λ.attach, ckgLHeisSite D x.2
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
/-- KMS-weighted parent operator `A[D] = -Γ_σ^{1/2} L[D] Γ_σ^{-1/2}` on `Op d q Λ`. -/
noncomputable def ckgParent {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ) : SuperOp d q Λ :=
  let σ := gibbsState D
  let sPos := cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) σ
  let sNeg := cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) σ;
  -((sandwichOp sPos sPos).comp ((ckgLHeis D).comp (sandwichOp sNeg sNeg)))
/-- Weighted commutator `R_T(Y) = σ^{1/4} T σ^{-1/4} Y - Y σ^{-1/4} T σ^{1/4}`. -/
noncomputable def weightedCommOp {n : Type*} [Fintype n] [DecidableEq n]
    (σ T : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  let sPos := cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) σ
  let sNeg := cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) σ
  sandwichOp (sPos * T * sNeg) 1 - sandwichOp 1 (sNeg * T * sPos)
/-- Second-transport generator `G = ad_W + [M_f, -A[D]]` (§7.2). -/
noncomputable def secondTransportGen {d q : ℕ} {Λ : Finset (Site d)}
    (D W f : Op d q Λ) : SuperOp d q Λ :=
  let Mf := symMulOp f; let negA := -ckgParent D
  commOp W + (Mf.comp negA - negA.comp Mf)
/-- Real-time Hastings–Wen filter density `p(u) = (2/π) log coth(π|u|/2)`. -/
noncomputable def hwDensity (u : ℝ) : ℝ :=
  (2 / Real.pi) * Real.log (Real.cosh (Real.pi * |u| / 2) / Real.sinh (Real.pi * |u| / 2))
/-- Real-time Hastings–Wen filter `Φ_M(V) = ∫ p(u) e^{iuM} V e^{-iuM} du`. -/
noncomputable def hwFilter {n : Type*} [Fintype n] [DecidableEq n]
    (M V : Matrix n n ℂ) : Matrix n n ℂ :=
  ∫ u : ℝ, (hwDensity u : ℂ) • alphaConj M (Complex.I * (u : ℂ)) V
/-- Divided difference of `log` on positive reals (`a⁻¹` on the diagonal). -/
noncomputable def logDivDiff (a b : ℝ) : ℝ :=
  if a = b then a⁻¹ else (Real.log a - Real.log b) / (a - b)
/-- Fréchet derivative `D(log)_σ(H)` of the matrix logarithm at Hermitian `σ` in direction `H`. -/
noncomputable def logFrechetDeriv {n : Type*} [Fintype n] [DecidableEq n]
    (σ H : Matrix n n ℂ) : Matrix n n ℂ :=
  if hσ : σ.IsHermitian then
    let U : Matrix n n ℂ := hσ.eigenvectorUnitary; let B := Uᴴ * H * U
    U * (Matrix.of fun i j => (logDivDiff (hσ.eigenvalues i) (hσ.eigenvalues j) : ℂ) * B i j) * Uᴴ
  else 0
/-- Single-pair relative-entropy derivative functional `δ_{V, C}(Y)` (CDL (C.12)) on copy `c`. -/
noncomputable def pairEntDeriv {m d q : ℕ} {Λ : Finset (Site d)}
    (c : Fin m) (D₀ V C : Op d q Λ) (Y : TensorOp m d q Λ) : ℝ :=
  let σ₀ := gibbsState D₀; let Ω₀ := gibbsPurif D₀
  let δY := embedCopy c V * Y * embedCopy c C - embedCopy c C * Y * embedCopy c V
  let δΩ := V * Ω₀ * C - C * Ω₀ * V; let δσ₀ := δΩ * Ω₀ + Ω₀ * δΩ
  Complex.re (hsInner δY (cfc fEntDeriv Y)) -
  Complex.re ((δY * Y + Y * δY) * embedCopy c (matLog σ₀)).trace -
  Complex.re ((Y * Y) * embedCopy c (logFrechetDeriv σ₀ δσ₀)).trace
/-- Tensor-sum Schrödinger generator `L_*^{(m)}` on `m` independent copies of `Λ`. -/
noncomputable def tensorLStar {m d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ) :
    TensorSuperOp m d q Λ :=
  let Dm := tensorHam (m := m) D
  ∑ c : Fin m, ∑ x ∈ Λ.attach, ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
    ckgLStarCoupling Dm (embedCopy c (onSitePauli x.2 u))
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
/-- Tensor-power Schrödinger evolution `e^{t L_*^{(m)}} ρ`. -/
noncomputable def tensorEvolveState {m d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ)
    (t : ℝ) (ρ : TensorOp m d q Λ) : TensorOp m d q Λ :=
  expSuperOp (tensorLStar (m := m) D) t ρ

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
/-- Doubled-lattice circuit of arbitrary ball unitaries with maximum radius `maxRadius`. -/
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

/-! ### Exact Theorem 1.1 and Theorem 7.2 predicates -/

/-- Condition (i): uniform exponential screening (eq. (1.1)) for arbitrary exterior Hermitian `K`. -/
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
/-- Condition (iv): uniform logarithmic trace-norm mixing `‖e^{t L_*} ρ - σ‖₁ ≤ ε` for `t ≥ C log(2n/ε)`. -/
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

/-! ### Six explicit cited external-literature input bundles -/

/-- Bundle 1: Daleckii–Krein first and second Fréchet trace derivatives of `u² log u²`. -/
structure RankDoublingInputs where
  daleckii_krein_first_deriv : ∀ {m : ℕ} (Y Z₁ : Matrix (Fin m) (Fin m) ℂ),
    Y.IsHermitian → Z₁.IsHermitian →
    HasDerivAt (fun t : ℝ => Complex.re (cfc fEntScalar (Y + (t : ℂ) • Z₁)).trace)
      (Complex.re (hsInner Z₁ (cfc fEntDeriv Y))) 0
  daleckii_krein_second_deriv : ∀ {m : ℕ} (Y Z₁ U : Matrix (Fin m) (Fin m) ℂ) (y : Fin m → ℝ),
    Y.IsHermitian → Z₁.IsHermitian → IsUnitaryMat U →
    Y = U * Matrix.diagonal (fun i => (y i : ℂ)) * Uᴴ → (∀ i : Fin m, y i ≠ 0) →
    let Zhat := Uᴴ * Z₁ * U
    HasDerivAt (fun t : ℝ => Complex.re (hsInner Z₁ (cfc fEntDeriv (Y + (t : ℂ) • Z₁))))
      (∑ j : Fin m, ∑ k : Fin m, ‖Zhat j k‖ ^ 2 * fEntDivDiff (y j) (y k)) 0

/-- Bundle 2: Classical 1D Fourier integral identities for `tanh(a/4)` and `sech(a/4)`. -/
structure ClassicalFourierInputs where
  tanh_fourier_integral : ∀ a : ℝ,
    Real.tanh (a / 4) = 4 * ∫ t in Set.Ioi (0 : ℝ), Real.sin (a * t) / Real.sinh (2 * Real.pi * t)
  sech_fourier_integral : ∀ a : ℝ,
    (Real.cosh (a / 4))⁻¹ = 2 * ∫ v : ℝ, (Real.cosh (2 * Real.pi * v))⁻¹ * Real.cos (a * v)

/-- Bundle 3: Finite-dimensional quantum information inequalities (Pinsker, Klein, Löwner `log`,
Fannes–Audenaert, Araki–Lieb, polar proximity, Bhatia–Kittaneh `|·|`) and Cauchy `csc²` strip bound. -/
structure QuantumInfoInputs (d q : ℕ) where
  quantum_pinsker : ∀ {n : Type*} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ),
    IsState ρ → σ.PosDef → σ.trace = 1 → (trNorm (ρ - σ)) ^ 2 ≤ 2 * relEnt ρ σ
  klein_trace_exp_mono : ∀ {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ),
    A.IsHermitian → B.IsHermitian → A ≤ B →
      Complex.re (matExp A).trace ≤ Complex.re (matExp B).trace
  lowner_log_mono : ∀ {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ),
    A.PosDef → B.PosDef → A ≤ B → matLog A ≤ matLog B
  fannes_audenaert : ∀ (Λ : Finset (Site d)) (ρ₁ ρ₂ : Op d q Λ),
    IsState ρ₁ → IsState ρ₂ → let δ := trNorm (ρ₁ - ρ₂) / 2
    |relEnt ρ₁ (gibbsState (0 : Op d q Λ)) - relEnt ρ₂ (gibbsState (0 : Op d q Λ))| ≤
      2 * δ * ((Λ.card : ℝ) * (q : ℝ) * Real.log 2) + 2 * Real.log 2
  araki_lieb_subsystem : ∀ (Λ S : Finset (Site d)) (_hS : S ⊆ Λ) (ρ₁ ρ₂ : Op d q Λ),
    IsState ρ₁ → IsState ρ₂ →
    partialTrace (X := Λ \ S) ρ₁ = partialTrace (X := Λ \ S) ρ₂ →
    |relEnt ρ₁ (gibbsState (0 : Op d q Λ)) - relEnt ρ₂ (gibbsState (0 : Op d q Λ))| ≤
      2 * (S.card : ℝ) * (q : ℝ) * Real.log 2
  polar_factor_near_unitary : ∀ {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (ε : ℝ), 0 ≤ ε → ε < 1 / 2 → opNorm (Aᴴ * A - 1) ≤ ε →
      ∃ U : Matrix n n ℂ, IsUnitaryMat U ∧ opNorm (A - U) ≤ ε
  abs_hs_lipschitz : ∀ {n : Type*} [Fintype n] [DecidableEq n] (V W : Matrix n n ℂ),
    hsNorm (cfc Real.sqrt (Vᴴ * V) - cfc Real.sqrt (Wᴴ * W)) ≤ Real.sqrt 2 * hsNorm (V - W)
  complex_strip_csc2_integral : ∀ {n : Type*} [Fintype n] [DecidableEq n]
    (G G' : ℂ → Matrix n n ℂ) (M x : ℝ), 0 < M → 0 < x → x < 1 / 2 →
    (∀ w : ℂ, 0 ≤ w.re → w.re ≤ 1 → HasDerivAt G (G' w) w ∧ trNorm (G w) ≤ M) →
    trNorm (G' x) ≤ (Real.pi / 2) * ∫ v : ℝ,
      trNorm (G (Complex.I * (v : ℂ)) - G (1 + Complex.I * (v : ℂ))) /
        (Real.sin (Real.pi * x) ^ 2 + Real.sinh (Real.pi * v) ^ 2)

/-- Bundle 4: Finite-range Lieb–Robinson commutator bound, contractive semigroup Duhamel
propagation, finite-dimensional Picard–Lindelöf unitary ODE propagation, and contraction
semigroup trace-mixing iteration. -/
structure LiebRobinsonInputs (d q r₀ : ℕ) (J : ℝ) where
  C_lr : ℝ
  v_lr : ℝ
  c_lr : ℝ
  hC_lr : 0 < C_lr
  hv_lr : 0 < v_lr
  hc_lr : 0 < c_lr
  hamiltonian_lr_comm : ∀ (I : Interaction d q r₀ J) (Λ X : Finset (Site d))
    (hX : X ⊆ Λ) (O : Op d q X) (y : Site d) (hy : y ∈ Λ) (W : Op d q {y}) (t : ℝ),
    IsUnitaryMat W →
    let Oe := alphaConj (inducedHam I Λ) (Complex.I * (t : ℂ)) (embedOp hX O)
    let Wy := embedOp (Finset.singleton_subset_iff.mpr hy) W
    opNorm (Oe * Wy - Wy * Oe) ≤
      C_lr * opNorm O * ∑ z ∈ X, Real.exp (v_lr * |t| - c_lr * (l1Dist z y : ℝ))
  duhamel_semigroup_lr : ∀ (C_sh c_sh : ℝ), 0 < C_sh → 0 < c_sh →
    ∃ C_p v_p c_p : ℝ, 0 < C_p ∧ 0 < v_p ∧ 0 < c_p ∧
      ∀ (Λ X : Finset (Site d)) (hX : X ⊆ Λ) (L_site : ∀ x ∈ Λ, SuperOp d q Λ),
        (∀ x (hx : x ∈ Λ), superOpCBNorm (L_site x hx) ≤ C_sh) →
        (∀ (S : Finset (Site d)) (hS : S ⊆ Λ) (t : ℝ), 0 ≤ t →
          superOpCBNorm (expSuperOp (∑ x ∈ S.attach, L_site x.1 (hS x.2)) t) ≤ 1) →
        (∀ x (hx : x ∈ Λ) (j : ℕ), ∃ Φ : SuperOp d q Λ,
          SuperOpSupportedIn (ball Λ x j) (Finset.filter_subset _ _) Φ ∧
          Φ 1 = 0 ∧ superOpCBNorm (L_site x hx - Φ) ≤ C_sh * Real.exp (-c_sh * (j : ℝ))) →
        ∀ (O : Op d q X) (y : Site d) (hy : y ∈ Λ) (W : Op d q {y}) (t : ℝ),
          0 ≤ t → IsUnitaryMat W →
          let Oe := expSuperOp (∑ x ∈ Λ.attach, L_site x.1 x.2) t (embedOp hX O)
          let Wy := embedOp (Finset.singleton_subset_iff.mpr hy) W
          opNorm (Oe * Wy - Wy * Oe) ≤
            C_p * opNorm O * ∑ z ∈ X, Real.exp (v_p * t - c_p * (l1Dist z y : ℝ))
  picard_lindelof_unitary_ode : ∀ (Λ : Finset (Site d)) (x : Site d)
    (Ω : ℝ → Op d q Λ) (G : ℝ → SuperOp d q Λ) (C_g c_g θ : ℝ),
    0 < C_g → 0 < c_g → 0 < θ → θ ≤ 1 →
    (∀ X : Op d q Λ, ContinuousOn (fun s => G s X) (Set.Icc (0 : ℝ) 1)) →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Ω (G s (Ω s)) s) →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, PreservesHermitian (G s)) →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X Y, hsInner (G s X) Y = -hsInner X (G s Y)) →
    (∀ r : ℕ, ∃ Gr : ℝ → SuperOp d q Λ,
      (∀ X : Op d q Λ, ContinuousOn (fun s => Gr s X) (Set.Icc (0 : ℝ) 1)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X Y, hsInner (Gr s X) Y = -hsInner X (Gr s Y)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        SuperOpSupportedIn (ball Λ x r) (Finset.filter_subset _ _) (Gr s) ∧
        superOpHSNorm (G s - Gr s) ≤ C_g * Real.exp (-c_g * (r : ℝ) ^ θ))) →
    ∃ U Uinv : SuperOp d q Λ,
      IsDoubledUnitary U ∧ IsDoubledUnitary Uinv ∧
      U.comp Uinv = LinearMap.id ∧ Uinv.comp U = LinearMap.id ∧
      PreservesHermitian U ∧ PreservesHermitian Uinv ∧ U (Ω 0) = Ω 1 ∧
      ∀ r : ℕ, ∃ Ur UrInv : SuperOp d q Λ,
        IsDoubledUnitary Ur ∧ IsDoubledUnitary UrInv ∧
        Ur.comp UrInv = LinearMap.id ∧ UrInv.comp Ur = LinearMap.id ∧
        SuperOpSupportedIn (ball Λ x r) (Finset.filter_subset _ _) Ur ∧
        SuperOpSupportedIn (ball Λ x r) (Finset.filter_subset _ _) UrInv ∧
        superOpHSNorm (U - Ur) ≤ C_g * Real.exp (-c_g * (r : ℝ) ^ θ) ∧
        superOpHSNorm (Uinv - UrInv) ≤ C_g * Real.exp (-c_g * (r : ℝ) ^ θ)
  c_iter : ℝ
  hc_iter : 0 < c_iter
  trace_mixing_iteration : ∀ (Λ : Finset (Site d)) (D : Op d q Λ) (t₀ : ℝ),
    D.IsHermitian → 0 < t₀ →
    (∀ ρ : Op d q Λ, IsState ρ → trNorm (evolveState D t₀ ρ - gibbsState D) ≤ 1 / 4) →
    ∀ (ρ : Op d q Λ), IsState ρ → ∀ (t : ℝ), 0 ≤ t →
      trNorm (evolveState D t ρ - gibbsState D) ≤ 8 * Real.exp (-c_iter * t / t₀)

/-- Bundle 5: Pure finite-dimensional (non-lattice) Hastings–Wen matrix ODE factorization
`e^{-(M₀ + s V)} = O_s e^{-M₀} O_s*`, norm bounds, functoriality, and Duhamel comparison. -/
structure SpectralFlowInputs where
  hwFactor : ∀ {n : Type} [Fintype n] [DecidableEq n],
    Matrix n n ℂ → Matrix n n ℂ → ℝ → Matrix n n ℂ
  hwFactorInv : ∀ {n : Type} [Fintype n] [DecidableEq n],
    Matrix n n ℂ → Matrix n n ℂ → ℝ → Matrix n n ℂ
  hwFactor_mul_inv : ∀ {n : Type} [Fintype n] [DecidableEq n] (M₀ V : Matrix n n ℂ) (s : ℝ),
    M₀.IsHermitian → V.IsHermitian → |s| ≤ 1 → hwFactor M₀ V s * hwFactorInv M₀ V s = 1
  hwFactor_inv_mul : ∀ {n : Type} [Fintype n] [DecidableEq n] (M₀ V : Matrix n n ℂ) (s : ℝ),
    M₀.IsHermitian → V.IsHermitian → |s| ≤ 1 → hwFactorInv M₀ V s * hwFactor M₀ V s = 1
  hwFactor_exp : ∀ {n : Type} [Fintype n] [DecidableEq n] (M₀ V : Matrix n n ℂ) (s : ℝ),
    M₀.IsHermitian → V.IsHermitian → |s| ≤ 1 →
    matExp (-(M₀ + (s : ℂ) • V)) = hwFactor M₀ V s * matExp (-M₀) * (hwFactor M₀ V s)ᴴ
  hwFactor_opNorm : ∀ {n : Type} [Fintype n] [DecidableEq n] (M₀ V : Matrix n n ℂ) (s : ℝ),
    M₀.IsHermitian → V.IsHermitian → |s| ≤ 1 → opNorm (hwFactor M₀ V s) ≤ Real.exp (opNorm V / 2)
  hwFactorInv_opNorm : ∀ {n : Type} [Fintype n] [DecidableEq n] (M₀ V : Matrix n n ℂ) (s : ℝ),
    M₀.IsHermitian → V.IsHermitian → |s| ≤ 1 →
    opNorm (hwFactorInv M₀ V s) ≤ Real.exp (opNorm V / 2)
  hwFactor_embedOp : ∀ {d q : ℕ} {B Λ : Finset (Site d)} (hB : B ⊆ Λ)
    (M_B V_B : Op d q B) (s : ℝ), M_B.IsHermitian → V_B.IsHermitian → |s| ≤ 1 →
    hwFactor (embedOp hB M_B) (embedOp hB V_B) s = embedOp hB (hwFactor M_B V_B s)
  hwFactor_duhamel_compare : ∀ {n : Type} [Fintype n] [DecidableEq n]
    (M₁ M₂ V : Matrix n n ℂ) (ε : ℝ),
    M₁.IsHermitian → M₂.IsHermitian → V.IsHermitian → 0 ≤ ε →
    (∀ t ∈ Set.Icc (-1 : ℝ) 1,
      opNorm (hwFilter (M₁ + (t : ℂ) • V) V - hwFilter (M₂ + (t : ℂ) • V) V) ≤ ε) →
    ∀ s : ℝ, |s| ≤ 1 →
      opNorm (hwFactor M₁ V s - hwFactor M₂ V s) ≤ (1 / 2 : ℝ) * Real.exp (opNorm V) * ε

/-- Bundle 6: Cited results from Chen–Kastoryano–Gilyén (`arXiv:2311.09207v2`, Thm. I.1)
and Chen–Ding–Lu (`arXiv:2610.31571v2`, Lem. 2.1, Lem. 3.1, proof-based Thm. 3.3, and
Appendix C Lemmas C.2/(C.4)/(C.9), C.3/(C.12)–(C.15)/(C.32), C.5, C.6). -/
structure CitedCKGAndCDL (d q r₀ : ℕ) (J : ℝ) where
  ckg_evolve_preserves_state : ∀ (Λ : Finset (Site d)) (D : Op d q Λ), D.IsHermitian →
    ∀ (ρ : Op d q Λ), IsState ρ → ∀ (t : ℝ), 0 ≤ t → IsState (evolveState D t ρ)
  ckg_tensor_evolve_preserves_state : ∀ (m : ℕ), 1 ≤ m →
    ∀ (Λ : Finset (Site d)) (D : Op d q Λ), D.IsHermitian →
      ∀ (ρ : TensorOp m d q Λ), IsState ρ → ∀ (t : ℝ), 0 ≤ t →
        IsState (tensorEvolveState (m := m) D t ρ)
  ckg_subset_heis_contractive : ∀ (Λ S : Finset (Site d)) (hS : S ⊆ Λ)
    (D : Op d q Λ), D.IsHermitian → ∀ (t : ℝ), 0 ≤ t →
      superOpCBNorm (expSuperOp (∑ x ∈ S.attach, ckgLHeisSite D (hS x.2)) t) ≤ 1
  cdl_lem_3_1_dirichlet : ∀ (Λ : Finset (Site d)) (D : Op d q Λ), D.IsHermitian →
    ∀ (Y : Op d q Λ), Complex.re (hsInner Y (ckgParent D Y)) = ckgDirichlet D Y
  cdl_lem_2_1_single : ∀ (Λ : Finset (Site d)) (D : Op d q Λ) (C₂ : ℝ),
    D.IsHermitian → 0 < C₂ →
    (∀ Y : Op d q Λ, Y.IsHermitian → hsNorm Y = 1 →
      relEnt (Y * Y) (gibbsState D) ≤ C₂ * ckgDirichlet D Y) →
    ∀ (ρ : Op d q Λ), IsState ρ → ∀ (t : ℝ), 0 ≤ t →
      renyi2 (evolveState D t ρ) (gibbsState D) ≤ Real.exp (-2 * t / C₂) * renyi2 ρ (gibbsState D)
  cdl_lem_2_1_tensor : ∀ (m : ℕ), 1 ≤ m → ∀ (Λ : Finset (Site d)) (D : Op d q Λ) (C₂ : ℝ),
    D.IsHermitian → 0 < C₂ →
    (∀ Y : TensorOp m d q Λ, Y.IsHermitian → hsNorm Y = 1 →
      relEnt (Y * Y) (gibbsState (tensorHam (m := m) D)) ≤ C₂ * tensorDirichlet (m := m) D Y) →
    ∀ (ρ : TensorOp m d q Λ), IsState ρ → ∀ (t : ℝ), 0 ≤ t →
      renyi2 (tensorEvolveState (m := m) D t ρ) (gibbsState (tensorHam (m := m) D)) ≤
        Real.exp (-2 * t / C₂) * renyi2 ρ (gibbsState (tensorHam (m := m) D))
  cdl_thm_3_3_tensor_renyi2_to_relent : ∀ (Λ : Finset (Site d)) (σ : Op d q Λ)
    (Φ : SuperOp d q Λ) (Φm : ∀ m : ℕ, TensorSuperOp m d q Λ) (a : ℝ),
    σ.PosDef → σ.trace = 1 → Φ σ = σ → 0 < a → a ≤ 1 →
    (∀ (m : ℕ), 1 ≤ m → ∀ (A : Fin m → Op d q Λ),
      Φm m (Matrix.of fun u v => ∏ c : Fin m, A c (u c) (v c)) =
        Matrix.of fun u v => ∏ c : Fin m, (Φ (A c)) (u c) (v c)) →
    (∀ (m : ℕ), 1 ≤ m → ∀ (ρ_m : TensorOp m d q Λ), IsState ρ_m →
      IsState (Φm m ρ_m) ∧
      renyi2 (Φm m ρ_m) (tensorProdOp (m := m) σ) ≤ a * renyi2 ρ_m (tensorProdOp (m := m) σ)) →
    ∀ (ρ : Op d q Λ), IsState ρ → relEnt (Φ ρ) σ ≤ a * relEnt ρ σ
  cdl_lem_c6_modular_potential : ∀ (p : ℝ), 0 ≤ p →
    ∃ C_mod : ℝ, 0 < C_mod ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)) (x y : Site d) (s : ℝ),
        y ∈ Λ → s ∈ Set.Icc (0 : ℝ) 1 → ∀ (P : Op d q Λ), P.IsHermitian →
          let D := partialInsertionHam I Λ y s
          let f := adFunc D (fun a => (Real.cosh (a / 4))⁻¹) P
          quasilocalNorm p x (weightedCommOp (gibbsState D) f) ≤
            C_mod * quasilocalNorm (p + 2 * (d : ℝ) + 2) x (leftMulOp P)
  cdl_lem_c2_c5_decomp : ∀ (p : ℝ), 0 < p →
    ∃ (K_ckg : ℕ) (C_c5 : ℝ), 0 < C_c5 ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)) (z : Site d), z ∈ Λ →
        ∀ (s₀ : ℝ), s₀ ∈ Set.Icc (0 : ℝ) 1 →
          let D₀ := partialInsertionHam I Λ z s₀; let σ₀ := gibbsState D₀
          ∃ L : Site d → Fin K_ckg → ℝ → Op d q Λ,
            (∀ y ∈ Λ, ∀ j, Continuous (fun ω : ℝ => L y j ω)) ∧
            (∀ y ∈ Λ, ∀ j ω, (L y j ω).IsHermitian) ∧
            (∀ y ∈ Λ, ∀ j, MeasureTheory.Integrable (fun ω : ℝ => (opNorm (L y j ω)) ^ 2)) ∧
            (∀ y ∈ Λ, ∀ j, MeasureTheory.Integrable
              (fun ω : ℝ => (quasilocalNorm p y (weightedCommOp σ₀ (L y j ω))) ^ 2)) ∧
            (∀ y ∈ Λ, ∑ j : Fin K_ckg, ∫ ω : ℝ,
              (quasilocalNorm p y (weightedCommOp σ₀ (L y j ω))) ^ 2 ≤ C_c5) ∧
            (∀ (W f : Op d q Λ), Wᴴ = -W → f.IsHermitian →
              ∃ W' : Op d q Λ, W'ᴴ = -W' ∧ ∀ Z : Op d q Λ,
                secondTransportGen D₀ W f Z = commOp W' Z +
                  ∑ y ∈ Λ, ∑ j : Fin K_ckg, ∫ ω : ℝ,
                    let C_op := L y j ω * f - f * L y j ω
                    (L y j ω * Z * C_op - C_op * Z * L y j ω))
  cdl_lem_c3_path_deriv : ∀ {m : ℕ} (_hm : 1 ≤ m) (c : Fin m)
    (I : Interaction d q r₀ J) (Λ : Finset (Site d)) (z : Site d) (_hz : z ∈ Λ)
    (s₀ : ℝ) (_hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1)
    (D_other : Fin m → Op d q Λ) (_hD_other : ∀ c', (D_other c').IsHermitian)
    (Y : ℝ → TensorOp m d q Λ) (W' : Op d q Λ) (K : ℕ) (V C : Site d → Fin K → ℝ → Op d q Λ),
    let D (s : ℝ) : Op d q Λ := partialInsertionHam I Λ z s
    let Dm (s : ℝ) : TensorOp m d q Λ :=
      ∑ c' : Fin m, embedCopy c' (if c' = c then D s else D_other c')
    (∀ s ∈ Set.Icc (0 : ℝ) 1, (Y s).IsHermitian ∧ hsNorm (Y s) = 1) → W'ᴴ = -W' →
    (∀ y ∈ Λ, ∀ j ω, (V y j ω).IsHermitian ∧ (C y j ω)ᴴ = -(C y j ω)) →
    (∀ y ∈ Λ, ∀ j, MeasureTheory.Integrable (fun ω : ℝ => opNorm (V y j ω) * opNorm (C y j ω))) →
    (∀ y ∈ Λ, ∀ j, ∀ Z : TensorOp m d q Λ, MeasureTheory.Integrable (fun ω : ℝ =>
      embedCopy c (V y j ω) * Z * embedCopy c (C y j ω) -
      embedCopy c (C y j ω) * Z * embedCopy c (V y j ω))) →
    (∀ y ∈ Λ, ∀ j, MeasureTheory.Integrable
      (fun ω : ℝ => pairEntDeriv c (D s₀) (V y j ω) (C y j ω) (Y s₀))) →
    let Gstep (Z : TensorOp m d q Λ) : TensorOp m d q Λ :=
      commOp (embedCopy c W') Z + ∑ y ∈ Λ, ∑ j : Fin K, ∫ ω : ℝ,
        (embedCopy c (V y j ω) * Z * embedCopy c (C y j ω) -
         embedCopy c (C y j ω) * Z * embedCopy c (V y j ω))
    HasDerivWithinAt Y (Gstep (Y s₀)) (Set.Icc (0 : ℝ) 1) s₀ →
    HasDerivWithinAt (fun s => gibbsPurif (Dm s)) (Gstep (gibbsPurif (Dm s₀))) (Set.Icc (0 : ℝ) 1) s₀ →
    HasDerivWithinAt (fun s => relEnt (Y s * Y s) (gibbsState (Dm s)))
      (∑ y ∈ Λ, ∑ j : Fin K, ∫ ω : ℝ, pairEntDeriv c (D s₀) (V y j ω) (C y j ω) (Y s₀))
      (Set.Icc (0 : ℝ) 1) s₀
  cdl_lem_c3_single_pair : ∀ (p : ℝ), 0 < p →
    ∃ C_c3 : ℝ, 0 < C_c3 ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)) (z : Site d), z ∈ Λ →
        ∀ (s₀ : ℝ), s₀ ∈ Set.Icc (0 : ℝ) 1 →
          let D₀ := partialInsertionHam I Λ z s₀; let σ₀ := gibbsState D₀
          ∀ (y : Site d), y ∈ Λ → ∀ (V C : Op d q Λ), V.IsHermitian → Cᴴ = -C →
            ∃ (P Q : ℝ → Op d q Λ) (w : ℝ → ℝ),
              (∀ α, 0 ≤ w α) ∧
              (∀ {m : ℕ}, 1 ≤ m → ∀ (c : Fin m) (Y : TensorOp m d q Λ),
                Y.IsHermitian → hsNorm Y = 1 →
                MeasureTheory.Integrable (fun α : ℝ => w α *
                  ((hsNorm (embedCopySuperOp c (weightedCommOp σ₀ (P α)) Y)) ^ 2 +
                   (hsNorm (embedCopySuperOp c (weightedCommOp σ₀ (Q α)) Y)) ^ 2)) ∧
                |pairEntDeriv c D₀ V C Y| ≤ (1 / 2 : ℝ) * ∫ α : ℝ, w α *
                  ((hsNorm (embedCopySuperOp c (weightedCommOp σ₀ (P α)) Y)) ^ 2 +
                   (hsNorm (embedCopySuperOp c (weightedCommOp σ₀ (Q α)) Y)) ^ 2)) ∧
              MeasureTheory.Integrable (fun α : ℝ => w α *
                ((quasilocalNorm p y (weightedCommOp σ₀ (P α))) ^ 2 +
                 (quasilocalNorm p y (weightedCommOp σ₀ (Q α))) ^ 2)) ∧
              ∫ α : ℝ, w α *
                ((quasilocalNorm p y (weightedCommOp σ₀ (P α))) ^ 2 +
                 (quasilocalNorm p y (weightedCommOp σ₀ (Q α))) ^ 2) ≤
                C_c3 * quasilocalNorm (p + 3 * (d : ℝ) + 2) y (weightedCommOp σ₀ V) *
                  quasilocalNorm (p + 3 * (d : ℝ) + 2) y (weightedCommOp σ₀ C)

end QuantumThermalizationRegistry

end

section PrivateBridge

namespace QuantumThermalizationRegistry

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

private lemma leftMulOp_eq {n : Type*} [Fintype n] [DecidableEq n] (P : Matrix n n ℂ) :
    leftMulOp P = QuantumThermalization.leftMulOp P := by
  ext Y i j; simp [leftMulOp, sandwichOp, QuantumThermalization.leftMulOp]

private lemma symMulOp_eq {n : Type*} [Fintype n] [DecidableEq n] (f : Matrix n n ℂ) :
    symMulOp f = QuantumThermalization.symMulOp f := by
  ext Y i j; simp [symMulOp, sandwichOp, QuantumThermalization.symMulOp]

private lemma commOp_eq {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ) :
    commOp W = QuantumThermalization.commOp W := by
  ext Y i j; simp [commOp, sandwichOp, QuantumThermalization.commOp]

private lemma ckgOverlap_eq :
    ckgOverlap ckgFilterConst = QuantumThermalization.ckgOverlap QuantumThermalization.ckgFilterConst := rfl
private lemma gibbsState_eq {n : Type*} [Fintype n] [DecidableEq n] (D : Matrix n n ℂ) :
    gibbsState D = QuantumThermalization.gibbsState D := rfl
private lemma gibbsPurif_eq {n : Type*} [Fintype n] [DecidableEq n] (D : Matrix n n ℂ) :
    gibbsPurif D = QuantumThermalization.gibbsPurif D := rfl
private lemma hsNorm_eq {n : Type*} [Fintype n] (Y : Matrix n n ℂ) :
    hsNorm Y = QuantumThermalization.hsNorm Y := rfl
private lemma bellState_eq {d q : ℕ} (Λ : Finset (Site d)) :
    bellState (q := q) Λ = QuantumThermalization.bellState (q := q) Λ := rfl
private lemma adFunc_eq {n : Type*} [Fintype n] [DecidableEq n]
    (D : Matrix n n ℂ) (f : ℝ → ℝ) (A : Matrix n n ℂ) :
    adFunc D f A = QuantumThermalization.adFunc D f A := rfl
private lemma quasilocalNorm_eq {d q : ℕ} {Λ : Finset (Site d)}
    (p : ℝ) (x : Site d) (T : SuperOp d q Λ) :
    quasilocalNorm p x T = QuantumThermalization.quasilocalNorm p x T := rfl
private lemma embedCopy_eq {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m) (A : Op d q Λ) :
    embedCopy c A = QuantumThermalization.embedCopy c A := rfl
private lemma embedCopySuperOp_eq {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m)
    (Φ : SuperOp d q Λ) :
    embedCopySuperOp c Φ = QuantumThermalization.embedCopySuperOp c Φ := rfl
private lemma pairEntDeriv_eq {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m)
    (D₀ V C : Op d q Λ) (Y : TensorOp m d q Λ) :
    pairEntDeriv c D₀ V C Y = QuantumThermalization.pairEntDeriv c D₀ V C Y := rfl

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

private lemma ckgLHeisCoupling_eq {n : Type*} [Fintype n] [DecidableEq n] (D u : Matrix n n ℂ) :
    ckgLHeisCoupling D u = QuantumThermalization.ckgLHeisCoupling D u := by
  ext O i j
  simp [ckgLHeisCoupling, QuantumThermalization.ckgLHeisCoupling,
    commOp, symMulOp, sandwichOp, ckgHc_op_eq, ckgR_op_eq, ckgJumpHeisMap_eq]
  ring

private lemma ckgLStarSite_eq {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ)
    {x : Site d} (hx : x ∈ Λ) :
    ckgLStarSite D hx = QuantumThermalization.ckgLStarSite D hx := by
  unfold ckgLStarSite QuantumThermalization.ckgLStarSite
  exact Finset.sum_congr rfl fun u _ => ckgLStarCoupling_eq D _

private lemma ckgLHeisSite_eq {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ)
    {x : Site d} (hx : x ∈ Λ) :
    ckgLHeisSite D hx = QuantumThermalization.ckgLHeisSite D hx := by
  unfold ckgLHeisSite QuantumThermalization.ckgLHeisSite
  exact Finset.sum_congr rfl fun u _ => ckgLHeisCoupling_eq D _

private lemma ckgLStar_eq {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ) :
    ckgLStar D = QuantumThermalization.ckgLStar D := by
  unfold ckgLStar QuantumThermalization.ckgLStar
  exact Finset.sum_congr rfl fun x _ => ckgLStarSite_eq D x.2

private lemma ckgLHeis_eq {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ) :
    ckgLHeis D = QuantumThermalization.ckgLHeis D := by
  unfold ckgLHeis QuantumThermalization.ckgLHeis
  exact Finset.sum_congr rfl fun x _ => ckgLHeisSite_eq D x.2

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

private lemma ckgParent_eq {d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ) :
    ckgParent D = QuantumThermalization.ckgParent D := by
  ext Y i j
  simp [ckgParent, QuantumThermalization.ckgParent, sandwichOp, ckgLHeis_eq]; rfl

private lemma weightedCommOp_eq {n : Type*} [Fintype n] [DecidableEq n]
    (σ T : Matrix n n ℂ) : weightedCommOp σ T = QuantumThermalization.weightedCommOp σ T := by
  ext Y i j
  simp [weightedCommOp, QuantumThermalization.weightedCommOp, sandwichOp]

private lemma secondTransportGen_eq {d q : ℕ} {Λ : Finset (Site d)} (D W f : Op d q Λ) :
    secondTransportGen D W f = QuantumThermalization.secondTransportGen D W f := by
  simp [secondTransportGen, QuantumThermalization.secondTransportGen,
    commOp_eq, symMulOp_eq, ckgParent_eq]

private lemma tensorLStar_eq {m d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ) :
    tensorLStar (m := m) D = QuantumThermalization.tensorLStar (m := m) D := by
  unfold tensorLStar QuantumThermalization.tensorLStar
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun u _ => ?_
  exact ckgLStarCoupling_eq _ _

private lemma tensorEvolveState_eq {m d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ)
    (t : ℝ) (ρ : TensorOp m d q Λ) :
    tensorEvolveState (m := m) D t ρ = QuantumThermalization.tensorEvolveState (m := m) D t ρ := by
  simp [tensorEvolveState, QuantumThermalization.tensorEvolveState, tensorLStar_eq]; rfl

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

private lemma partialInsertionHam_fromLib {d q r₀ : ℕ} {J : ℝ}
    (I : QuantumThermalization.Interaction d q r₀ J) (Λ : Finset (Site d)) (y : Site d) (s : ℝ) :
    partialInsertionHam (fromLibInteraction I) Λ y s =
      QuantumThermalization.partialInsertionHam I Λ y s := rfl

private def toLibFam {d q r₀ : ℕ} {J : ℝ} (Fam : SystemFamily d q r₀ J) :
    QuantumThermalization.SystemFamily d q r₀ J where
  hd := Fam.hd
  mem I Λ := Fam.mem (fromLibInteraction I) Λ
  nonempty_of_mem _ _ h := Fam.nonempty_of_mem _ _ h
  closed_subregion _ _ _ h hsub hne := Fam.closed_subregion _ _ _ h hsub hne

private theorem toLibRD (RD : RankDoublingInputs) : QuantumThermalization.RankDoublingInputs where
  daleckii_krein_first_deriv := RD.daleckii_krein_first_deriv
  daleckii_krein_second_deriv := RD.daleckii_krein_second_deriv

private theorem toLibFA (FA : ClassicalFourierInputs) :
    QuantumThermalization.ClassicalFourierInputs where
  tanh_fourier_integral := FA.tanh_fourier_integral
  sech_fourier_integral := FA.sech_fourier_integral

private theorem toLibQI.{u1, u2, u3, u4, u5, u6} {d q : ℕ}
    (QI : QuantumInfoInputs.{u1, u2, u3, u4, u5, u6} d q) :
    QuantumThermalization.QuantumInfoInputs.{u1, u2, u3, u4, u5, u6} d q where
  quantum_pinsker := QI.quantum_pinsker
  klein_trace_exp_mono := QI.klein_trace_exp_mono
  lowner_log_mono := QI.lowner_log_mono
  fannes_audenaert := QI.fannes_audenaert
  araki_lieb_subsystem := QI.araki_lieb_subsystem
  polar_factor_near_unitary := QI.polar_factor_near_unitary
  abs_hs_lipschitz := QI.abs_hs_lipschitz
  complex_strip_csc2_integral := QI.complex_strip_csc2_integral

private def toLibLR {d q r₀ : ℕ} {J : ℝ} (LR : LiebRobinsonInputs d q r₀ J) :
    QuantumThermalization.LiebRobinsonInputs d q r₀ J where
  C_lr := LR.C_lr
  v_lr := LR.v_lr
  c_lr := LR.c_lr
  hC_lr := LR.hC_lr
  hv_lr := LR.hv_lr
  hc_lr := LR.hc_lr
  hamiltonian_lr_comm I := LR.hamiltonian_lr_comm (fromLibInteraction I)
  duhamel_semigroup_lr := LR.duhamel_semigroup_lr
  picard_lindelof_unitary_ode := LR.picard_lindelof_unitary_ode
  c_iter := LR.c_iter
  hc_iter := LR.hc_iter
  trace_mixing_iteration Λ D t₀ hD ht₀ hstep ρ hρ t ht := by
    have hstep' : ∀ ρ : Op d q Λ, IsState ρ → trNorm (evolveState D t₀ ρ - gibbsState D) ≤ 1 / 4 := by
      intro ρ' hρ'; rw [evolveState_eq]; exact hstep ρ' hρ'
    have h := LR.trace_mixing_iteration Λ D t₀ hD ht₀ hstep' ρ hρ t ht
    rwa [evolveState_eq] at h

private def toLibSF (SF : SpectralFlowInputs) : QuantumThermalization.SpectralFlowInputs where
  hwFactor := SF.hwFactor
  hwFactorInv := SF.hwFactorInv
  hwFactor_mul_inv := SF.hwFactor_mul_inv
  hwFactor_inv_mul := SF.hwFactor_inv_mul
  hwFactor_exp := SF.hwFactor_exp
  hwFactor_opNorm := SF.hwFactor_opNorm
  hwFactorInv_opNorm := SF.hwFactorInv_opNorm
  hwFactor_embedOp := SF.hwFactor_embedOp
  hwFactor_duhamel_compare := SF.hwFactor_duhamel_compare

private theorem toLibCDL {d q r₀ : ℕ} {J : ℝ} (CDL : CitedCKGAndCDL d q r₀ J) :
    QuantumThermalization.CitedCKGAndCDL d q r₀ J where
  ckg_evolve_preserves_state Λ D hD ρ hρ t ht := by
    rw [← evolveState_eq]; exact CDL.ckg_evolve_preserves_state Λ D hD ρ hρ t ht
  ckg_tensor_evolve_preserves_state m hm Λ D hD ρ hρ t ht := by
    rw [← tensorEvolveState_eq]; exact CDL.ckg_tensor_evolve_preserves_state m hm Λ D hD ρ hρ t ht
  ckg_subset_heis_contractive Λ S hS D hD t ht := by
    have hsum : (∑ x ∈ S.attach, QuantumThermalization.ckgLHeisSite D (hS x.2)) =
        ∑ x ∈ S.attach, ckgLHeisSite D (hS x.2) :=
      Finset.sum_congr rfl fun x _ => (ckgLHeisSite_eq D _).symm
    rw [hsum]; exact CDL.ckg_subset_heis_contractive Λ S hS D hD t ht
  cdl_lem_3_1_dirichlet Λ D hD Y := by
    rw [← ckgParent_eq, ← ckgDirichlet_eq]; exact CDL.cdl_lem_3_1_dirichlet Λ D hD Y
  cdl_lem_2_1_single Λ D C₂ hD hC₂ hlsi ρ hρ t ht := by
    rw [← evolveState_eq]
    apply CDL.cdl_lem_2_1_single Λ D C₂ hD hC₂ _ ρ hρ t ht
    intro Y hY hn; rw [ckgDirichlet_eq]; exact hlsi Y hY hn
  cdl_lem_2_1_tensor m hm Λ D C₂ hD hC₂ hlsi ρ hρ t ht := by
    rw [← tensorEvolveState_eq]
    exact CDL.cdl_lem_2_1_tensor m hm Λ D C₂ hD hC₂ hlsi ρ hρ t ht
  cdl_thm_3_3_tensor_renyi2_to_relent := CDL.cdl_thm_3_3_tensor_renyi2_to_relent
  cdl_lem_c6_modular_potential p hp := by
    obtain ⟨C_mod, hC, hbound⟩ := CDL.cdl_lem_c6_modular_potential p hp
    refine ⟨C_mod, hC, fun I Λ x y s hy hs P hP => ?_⟩
    have h := hbound (fromLibInteraction I) Λ x y s hy hs P hP
    simpa only [weightedCommOp_eq, leftMulOp_eq, quasilocalNorm_eq, gibbsState_eq,
      adFunc_eq, partialInsertionHam_fromLib] using h
  cdl_lem_c2_c5_decomp p hp := by
    obtain ⟨K_ckg, C_c5, hC, hdec⟩ := CDL.cdl_lem_c2_c5_decomp p hp
    refine ⟨K_ckg, C_c5, hC, fun I Λ z hz s₀ hs₀ => ?_⟩
    obtain ⟨L, h1, h2, h3, h4, h5, h6⟩ := hdec (fromLibInteraction I) Λ z hz s₀ hs₀
    refine ⟨L, h1, h2, h3, ?_, ?_, ?_⟩
    · simpa only [weightedCommOp_eq, quasilocalNorm_eq, gibbsState_eq,
        partialInsertionHam_fromLib] using h4
    · simpa only [weightedCommOp_eq, quasilocalNorm_eq, gibbsState_eq,
        partialInsertionHam_fromLib] using h5
    · intro W f hW hf
      obtain ⟨W', hW', hZ⟩ := h6 W f hW hf
      refine ⟨W', hW', fun Z => ?_⟩
      simpa only [secondTransportGen_eq, commOp_eq, partialInsertionHam_fromLib] using hZ Z
  cdl_lem_c3_path_deriv hm c I Λ z hz s₀ hs₀ D_other hD_other Y W' K V C hY hW' hVC h1 h2 h3 h4 h5 := by
    have h4' : HasDerivWithinAt Y
        (commOp (embedCopy c W') (Y s₀) + ∑ y ∈ Λ, ∑ j : Fin K, ∫ ω : ℝ,
          (embedCopy c (V y j ω) * Y s₀ * embedCopy c (C y j ω) -
           embedCopy c (C y j ω) * Y s₀ * embedCopy c (V y j ω)))
        (Set.Icc (0 : ℝ) 1) s₀ := by
      simpa only [commOp_eq, embedCopy_eq] using h4
    have h5' : HasDerivWithinAt (fun s => gibbsPurif
          (∑ c' : Fin _, embedCopy c' (if c' = c then partialInsertionHam (fromLibInteraction I) Λ z s else D_other c')))
        (commOp (embedCopy c W') (gibbsPurif
          (∑ c' : Fin _, embedCopy c' (if c' = c then partialInsertionHam (fromLibInteraction I) Λ z s₀ else D_other c'))) +
          ∑ y ∈ Λ, ∑ j : Fin K, ∫ ω : ℝ,
            (embedCopy c (V y j ω) * gibbsPurif
              (∑ c' : Fin _, embedCopy c' (if c' = c then partialInsertionHam (fromLibInteraction I) Λ z s₀ else D_other c')) *
              embedCopy c (C y j ω) -
             embedCopy c (C y j ω) * gibbsPurif
              (∑ c' : Fin _, embedCopy c' (if c' = c then partialInsertionHam (fromLibInteraction I) Λ z s₀ else D_other c')) *
              embedCopy c (V y j ω)))
        (Set.Icc (0 : ℝ) 1) s₀ := by
      simpa only [commOp_eq, gibbsPurif_eq, embedCopy_eq, partialInsertionHam_fromLib] using h5
    exact CDL.cdl_lem_c3_path_deriv hm c (fromLibInteraction I) Λ z hz s₀ hs₀
      D_other hD_other Y W' K V C hY hW' hVC h1 h2 h3 h4' h5'
  cdl_lem_c3_single_pair p hp := by
    obtain ⟨C_c3, hC, hsp⟩ := CDL.cdl_lem_c3_single_pair p hp
    refine ⟨C_c3, hC, fun I Λ z hz s₀ hs₀ y hy V C hV hC' => ?_⟩
    obtain ⟨P, Q, w, hw, hpair, hint, hbd⟩ := hsp (fromLibInteraction I) Λ z hz s₀ hs₀ y hy V C hV hC'
    refine ⟨P, Q, w, hw, ?_, ?_, ?_⟩
    · intro m hm c Y hY hn
      simpa only [weightedCommOp_eq, hsNorm_eq, gibbsState_eq, embedCopySuperOp_eq,
        pairEntDeriv_eq, partialInsertionHam_fromLib] using hpair hm c Y hY hn
    · simpa only [weightedCommOp_eq, quasilocalNorm_eq, gibbsState_eq,
        partialInsertionHam_fromLib] using hint
    · simpa only [weightedCommOp_eq, quasilocalNorm_eq, gibbsState_eq,
        partialInsertionHam_fromLib] using hbd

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

/-! ### Compared Headline Theorems -/

/-- **Theorem 1.1** (Main Equivalence and Canonical Purification Preparation):
for any restriction-closed family `Fam : SystemFamily d q r₀ J` of finite nonempty spin
systems on `ℤ^d` (`d ≥ 1`; each interaction has `q ≥ 1` and `J ≥ 0`, fixed inverse temperature
absorbed into `D_Z`; `Fam.mem` may syntactically be empty), given the six explicit cited input
bundles `(RD, LR, FA, QI, SF, CDL)`:
1. Complete four-way equivalence `HasExpScreening Fam ↔ HasUniformL2LSI Fam ↔
   HasUniformTensorL2LSI Fam ↔ HasUniformMLSI Fam ↔ HasLogTraceMixing Fam`;
2. Under exponential screening, canonical Gibbs purification preparation from on-site Bell
   pairs on the doubled lattice by arbitrary ball unitaries of polylogarithmic depth and
   ball radii `≤ C log^k(2n/ε)` (no elementary gate synthesis bound). -/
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
  have hlib := QuantumThermalization.thm_1_1_equivalence_and_preparation
    (toLibFam Fam) (toLibRD RD) (toLibLR LR) (toLibFA FA) (toLibQI QI) (toLibSF SF) (toLibCDL CDL)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (hasExpScreening_iff Fam).trans (hlib.1.1.trans (hasUniformL2LSI_iff Fam).symm)
  · exact (hasUniformL2LSI_iff Fam).trans (hlib.1.2.1.trans (hasUniformTensorL2LSI_iff Fam).symm)
  · exact (hasUniformTensorL2LSI_iff Fam).trans (hlib.1.2.2.1.trans (hasUniformMLSI_iff Fam).symm)
  · exact (hasUniformMLSI_iff Fam).trans (hlib.1.2.2.2.trans (hasLogTraceMixing_iff Fam).symm)
  · intro hS
    exact hasPolylogPurificationPrep_of_lib Fam (hlib.2 ((hasExpScreening_iff Fam).mp hS))

/-- **Theorem 7.2** (Uniform Tensor-Power `L²` LSI and MLSI):
under exponential screening on any restriction-closed family `Fam`, given `(RD, LR, FA, QI,
SF, CDL)`, the Gaussian CKG sampler satisfies a uniform `L²` LSI on all independent tensor
powers `m ≥ 1` (with one constant `C` independent of volume `|Λ|` and copy count `m`, valid
for arbitrary Hermitian unit amplitudes including entangled copies) and a uniform MLSI in
entropy contraction form. -/
theorem thm_7_2_uniform_tensor_l2_lsi_and_mlsi {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (RD : RankDoublingInputs) (LR : LiebRobinsonInputs d q r₀ J)
    (FA : ClassicalFourierInputs) (QI : QuantumInfoInputs d q)
    (SF : SpectralFlowInputs) (CDL : CitedCKGAndCDL d q r₀ J)
    (hScreen : HasExpScreening Fam) :
    HasUniformTensorL2LSI Fam ∧ HasUniformMLSI Fam := by
  have hlib := QuantumThermalization.thm_7_2_uniform_tensor_l2_lsi_and_mlsi
    (toLibFam Fam) (toLibRD RD) (toLibLR LR) (toLibFA FA) (toLibQI QI) (toLibSF SF) (toLibCDL CDL)
    ((hasExpScreening_iff Fam).mp hScreen)
  exact ⟨(hasUniformTensorL2LSI_iff Fam).mpr hlib.1, (hasUniformMLSI_iff Fam).mpr hlib.2⟩

/-- **Theorem 3.3** (First-Transport Doubled Unitary Frame):
under exponential screening on any restriction-closed family `Fam`, given `(LR, FA, QI, SF,
CDL)`, there exist uniform stretched-exponential locality constants `(C, c, θ)` (`0 < θ ≤ 1`)
such that every `(I, Λ)` in `Fam` and every one-defect partial insertion `s ∈ [0, 1]` at
`y ∈ Λ` (including the full induced Hamiltonian at `s = 1`) admits a first-transport doubled
unitary frame `(U, Uinv)` satisfying `IsFirstTransport (partialInsertionHam I Λ y s) C c θ U Uinv`. -/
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
  obtain ⟨C, c, θ, hC, hc, hθ, hθ1, hlib⟩ := QuantumThermalization.thm_3_3_first_transport_unitary
    (toLibFam Fam) (toLibLR LR) (toLibFA FA) (toLibQI QI) (toLibSF SF) (toLibCDL CDL)
    ((hasExpScreening_iff Fam).mp hScreen)
  refine ⟨C, c, θ, hC, hc, hθ, hθ1, fun I Λ hmem y hy s hs => ?_⟩
  have hmem' : (toLibFam Fam).mem (toLibInteraction I) Λ := by
    change Fam.mem (fromLibInteraction (toLibInteraction I)) Λ
    rwa [fromLib_toLib_interaction]
  exact hlib (toLibInteraction I) Λ hmem' y hy s hs

end QuantumThermalizationRegistry
