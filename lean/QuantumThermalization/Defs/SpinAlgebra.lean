-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Trace
public import QuantumThermalization.Defs.Lattice

/-!
# Concrete finite-dimensional quantum spin lattice algebra

Defines on every finite region `Λ ⊂ ℤ^d` with `q ≥ 1` qubits per site:
- physical spin configurations `Config d q Λ := Λ → Fin (2 ^ q)` and operators
  `Op d q Λ := Matrix (Config d q Λ) (Config d q Λ) ℂ`;
- independent `m`-copy tensor powers `TensorConfig m d q Λ := Fin m → Config d q Λ`
  and `TensorOp m d q Λ` (supporting arbitrary entanglement across copies);
- exact tensor embedding `embedOp` (`A_X ⊗ I_{Λ \ X}`), partial trace `partialTrace`
  (`Tr_{Λ \ X}`), and normalized partial twirl `twirlOp` (`T_B(M) = d_B⁻¹ I_B ⊗ Tr_B M`);
- `L²` operator norm `opNorm`, Hilbert–Schmidt inner product `hsInner` and norm `hsNorm`,
  Schatten 1-norm `trNorm`, superoperator norms, and CDL `(5.8)` quasi-local norm `‖T‖_{p,x}`;
- matrix exponential `matExp`, Gibbs state `gibbsState D = e^{-D} / Tr(e^{-D})`,
  canonical purification `gibbsPurif D = √σ`, relative entropy `relEnt`, homogeneous
  entropy `homEnt`, and sandwiched Rényi-2 divergence `renyi2`.
-/

@[expose] public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### Configuration spaces and operator algebras -/

/-- Spin configurations on a finite lattice region `Λ ⊂ ℤ^d` with `q` qubits per site. -/
abbrev Config (d q : ℕ) (Λ : Finset (Site d)) := Λ → Fin (2 ^ q)

/-- Operators (matrices) on the physical Hilbert space `H_Λ = ⨂_{x ∈ Λ} ℂ^{2^q}`. -/
abbrev Op (d q : ℕ) (Λ : Finset (Site d)) := Matrix (Config d q Λ) (Config d q Λ) ℂ

/-- Superoperators (equivalently doubled-space operators via vectorization) on `B(H_Λ)`. -/
abbrev SuperOp (d q : ℕ) (Λ : Finset (Site d)) := Op d q Λ →ₗ[ℂ] Op d q Λ

/-- Spin configurations on `m` independent copies of `Λ`. -/
abbrev TensorConfig (m d q : ℕ) (Λ : Finset (Site d)) := Fin m → Config d q Λ

/-- Operators on the `m`-copy tensor-power Hilbert space `H_Λ^{⊗ m}` (allowing arbitrary
entanglement across copies). -/
abbrev TensorOp (m d q : ℕ) (Λ : Finset (Site d)) :=
  Matrix (TensorConfig m d q Λ) (TensorConfig m d q Λ) ℂ

/-- Superoperators on the `m`-copy tensor-power operator algebra. -/
abbrev TensorSuperOp (m d q : ℕ) (Λ : Finset (Site d)) :=
  TensorOp m d q Λ →ₗ[ℂ] TensorOp m d q Λ

/-! ### Tensor embedding, partial trace, and normalized twirl -/

/-- Embed an operator `A` on `X ⊆ Λ` into `Op d q Λ` as `A_X ⊗ I_{Λ \ X}`. -/
def embedOp {d q : ℕ} {X Λ : Finset (Site d)} (h : X ⊆ Λ) (A : Op d q X) : Op d q Λ :=
  Matrix.of fun a b =>
    if ∀ i : Λ, i.1 ∉ X → a i = b i then
      A (fun x => a ⟨x.1, h x.2⟩) (fun x => b ⟨x.1, h x.2⟩)
    else 0

/-- Combine a configuration on `X ⊆ Λ` with a configuration on `Λ \ X`. -/
def mergeConfig {d q : ℕ} {X Λ : Finset (Site d)}
    (a : Config d q X) (c : Config d q (Λ \ X)) : Config d q Λ :=
  fun i =>
    if hi : i.1 ∈ X then a ⟨i.1, hi⟩
    else c ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩

/-- For `X ⊆ Λ` this is the partial trace `Tr_{Λ \ X} : Op d q Λ → Op d q X`. The definition does not
require `X ⊆ Λ`. -/
def partialTrace {d q : ℕ} {X Λ : Finset (Site d)} (M : Op d q Λ) : Op d q X :=
  Matrix.of fun a b =>
    ∑ c : Config d q (Λ \ X), M (mergeConfig a c) (mergeConfig b c)

/-- Normalized partial twirl `T_B(M) = d_B⁻¹ I_B ⊗ Tr_B(M)` on `B ⊆ Λ`
(where `d_B = 2^{q |Λ ∩ B|}`). -/
noncomputable def twirlOp {d q : ℕ} {Λ : Finset (Site d)} (B : Finset (Site d))
    (M : Op d q Λ) : Op d q Λ :=
  ((2 : ℂ) ^ (q * (Λ ∩ B).card))⁻¹ •
    embedOp (Finset.sdiff_subset (s := Λ) (t := B))
      (partialTrace (X := Λ \ B) M)

/-- Normalized partial twirl as a linear superoperator `Op d q Λ →ₗ[ℂ] Op d q Λ`. -/
noncomputable def twirlOpLin {d q : ℕ} {Λ : Finset (Site d)} (B : Finset (Site d)) :
    SuperOp d q Λ where
  toFun := twirlOp B
  map_add' M₁ M₂ := by
    ext a b
    simp only [twirlOp, embedOp, partialTrace, Matrix.smul_apply, Matrix.of_apply,
      Matrix.add_apply, smul_eq_mul]
    split_ifs with h
    · rw [Finset.sum_add_distrib, mul_add]
    · simp
  map_smul' c M := by
    ext a b
    simp only [twirlOp, embedOp, partialTrace, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, RingHom.id_apply]
    split_ifs with h
    · rw [← Finset.mul_sum]; ring
    · simp

/-- Single-site product-frame Bell projection `P_x^0 = |Bell_x⟩⟨Bell_x| ⊗ I_{Λ \ {x}}`,
identically equal to the normalized single-site twirl `twirlOpLin {x}`. -/
noncomputable def bellProj {d q : ℕ} {Λ : Finset (Site d)} (x : Site d) : SuperOp d q Λ :=
  twirlOpLin ({x} : Finset (Site d))

/-- Transported local vacuum projection `P_x = U P_x^0 Uinv` in the frame of `(U, Uinv)`. It is a
projection when `Uinv` is the inverse of `U`, which the definition does not require. -/
noncomputable def transportedP {d q : ℕ} {Λ : Finset (Site d)}
    (U Uinv : SuperOp d q Λ) (x : Site d) : SuperOp d q Λ :=
  U.comp ((bellProj x).comp Uinv)

/-- Transported local excitation projection `Q_x = I - U P_x^0 Uinv` in the frame of `(U, Uinv)`. It is
a projection when `Uinv` is the inverse of `U`, which the definition does not require. -/
noncomputable def transportedQ {d q : ℕ} {Λ : Finset (Site d)}
    (U Uinv : SuperOp d q Λ) (x : Site d) : SuperOp d q Λ :=
  LinearMap.id - transportedP U Uinv x

/-- Embed an operator `A` on one copy of `Λ` into copy `c : Fin m` of the `m`-copy
tensor power `TensorOp m d q Λ` (acting as identity on all copies `c' ≠ c`). -/
def embedCopy {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m) (A : Op d q Λ) :
    TensorOp m d q Λ :=
  Matrix.of fun a b =>
    if ∀ c' : Fin m, c' ≠ c → a c' = b c' then A (a c) (b c) else 0

/-- Embed a single-copy superoperator `Φ : SuperOp d q Λ` into copy `c : Fin m` of the
`m`-copy tensor power `TensorSuperOp m d q Λ` (acting as identity on all copies `c' ≠ c`). -/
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

/-- Product of `m` identical operators `A^{⊗ m}` on the `m`-copy tensor power. -/
def tensorProdOp {m d q : ℕ} {Λ : Finset (Site d)} (A : Op d q Λ) : TensorOp m d q Λ :=
  Matrix.of fun a b => ∏ c : Fin m, A (a c) (b c)

/-- Tensor-sum Hamiltonian `D^{(m)} = ∑_{c : Fin m} embedCopy c D`. -/
def tensorHam {m d q : ℕ} {Λ : Finset (Site d)} (D : Op d q Λ) : TensorOp m d q Λ :=
  ∑ c : Fin m, embedCopy c D

/-- Tensor-sum Hamiltonian with copy `c` carrying `D_c` and all other copies carrying `D`. -/
def tensorHamOneDefect {m d q : ℕ} {Λ : Finset (Site d)} (c : Fin m)
    (D D_c : Op d q Λ) : TensorOp m d q Λ :=
  ∑ c' : Fin m, embedCopy c' (if c' = c then D_c else D)

/-! ### Support predicates -/

/-- `A : Op d q Λ` is supported on `X ⊆ Λ` if `A = A_X ⊗ I_{Λ \ X}`. -/
def OpSupportedIn {d q : ℕ} {Λ : Finset (Site d)} (X : Finset (Site d))
    (h : X ⊆ Λ) (A : Op d q Λ) : Prop :=
  ∃ A₀ : Op d q X, A = embedOp h A₀

/-- A superoperator `Φ` on `Op d q Λ` is supported on `X ⊆ Λ` if it acts as
`Φ_X ⊗ Id_{Λ \ X}` on all tensor products `A_X ⊗ B_{Λ \ X}`. -/
def SuperOpSupportedIn {d q : ℕ} {Λ : Finset (Site d)} (X : Finset (Site d))
    (h : X ⊆ Λ) (Φ : SuperOp d q Λ) : Prop :=
  ∃ Φ₀ : SuperOp d q X, ∀ (A : Op d q X) (B : Op d q (Λ \ X)),
    Φ (embedOp h A * embedOp Finset.sdiff_subset B) =
      embedOp h (Φ₀ A) * embedOp Finset.sdiff_subset B

/-! ### Norms, inner products, and matrix functional calculus -/

/-- Operator norm `‖A‖_∞` (from the C*-algebra `L²` operator norm on `Matrix n n ℂ`). -/
noncomputable def opNorm {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : ℝ :=
  ‖A‖

/-- Hilbert–Schmidt inner product `⟨X, Y⟩ = Tr(X* Y)`. -/
def hsInner {n : Type*} [Fintype n] (X Y : Matrix n n ℂ) : ℂ :=
  (Xᴴ * Y).trace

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
  toFun M := Matrix.of fun p q =>
    (Φ (Matrix.of fun i j => M (i, p.2) (j, q.2))) p.1 q.1
  map_add' M N := by
    ext ⟨i, a⟩ ⟨j, b⟩
    change (Φ ((Matrix.of fun i' j' => M (i', a) (j', b)) +
      (Matrix.of fun i' j' => N (i', a) (j', b)))) i j = _
    rw [map_add]
    rfl
  map_smul' c M := by
    ext ⟨i, a⟩ ⟨j, b⟩
    change (Φ (c • (Matrix.of fun i' j' => M (i', a) (j', b)))) i j = _
    rw [map_smul]
    rfl

/-- Completely bounded operator norm `‖Φ‖_cb = sup_{k ≥ 1} ‖Φ ⊗ Id_k‖_{∞ → ∞}`. -/
noncomputable def superOpCBNorm {n : Type*} [Fintype n] [DecidableEq n]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : ℝ :=
  sSup { r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ r = superOpOpNorm (superOpTensorId k Φ) }

/-- Chen–Ding–Lu `(5.8)` quasi-local norm `‖T‖_{p, x} = inf ∑_{r ≥ 0} (1 + r)^p ‖T_r‖_{2 → 2}`
over finite ball decompositions `T = ∑_{r ≤ R} T_r` with `supp T_r ⊆ B_x(r)`. -/
noncomputable def quasilocalNorm {d q : ℕ} {Λ : Finset (Site d)}
    (p : ℝ) (x : Site d) (T : SuperOp d q Λ) : ℝ :=
  sInf { val : ℝ | ∃ (R : ℕ) (Tr : ℕ → SuperOp d q Λ),
    (∀ r ≤ R, SuperOpSupportedIn (ball Λ x r) (Finset.filter_subset _ _) (Tr r)) ∧
    T = ∑ r ∈ Finset.range (R + 1), Tr r ∧
    val = ∑ r ∈ Finset.range (R + 1), (1 + (r : ℝ)) ^ p * superOpHSNorm (Tr r) }

/-! ### States, Gibbs state, canonical purification, and quantum divergences -/

/-- A quantum state is a positive semidefinite matrix of trace one. -/
def IsState {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Matrix exponential `exp(A)` on the C*-algebra `Matrix n n ℂ`. -/
noncomputable def matExp {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) : Matrix n n ℂ :=
  NormedSpace.exp A

/-- Matrix logarithm `log(A)` via Hermitian continuous functional calculus (with `0 log 0 = 0`). -/
noncomputable def matLog {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) : Matrix n n ℂ :=
  cfc Real.log A

/-- Gibbs state `σ(D) = e^{-D} / Tr(e^{-D})` at unit inverse temperature. -/
noncomputable def gibbsState {n : Type*} [Fintype n] [DecidableEq n]
    (D : Matrix n n ℂ) : Matrix n n ℂ :=
  (matExp (-D)).trace⁻¹ • matExp (-D)

/-- Canonical Gibbs purification `Ω(D) = √(σ(D))`. -/
noncomputable def gibbsPurif {n : Type*} [Fintype n] [DecidableEq n]
    (D : Matrix n n ℂ) : Matrix n n ℂ :=
  cfc Real.sqrt (gibbsState D)

/-- `Re Tr(ρ (log ρ - log σ))` with the natural logarithm and `log 0 = 0`. For a state `ρ` and a
positive definite state `σ` this is the quantum relative entropy `D_rel(ρ ‖ σ)`. If the support of `ρ`
is not inside the support of `σ`, the usual value `+∞` is not represented. -/
noncomputable def relEnt {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) : ℝ :=
  Complex.re (ρ * (matLog ρ - matLog σ)).trace

/-- Homogeneous `L²` entropy with `F_σ(0) = 0`. For Hermitian `X ≠ 0` it is
`F_σ(X) = Re Tr(X² (log(X² / Tr X²) - log σ))`. -/
noncomputable def homEnt {n : Type*} [Fintype n] [DecidableEq n]
    (σ X : Matrix n n ℂ) : ℝ :=
  if hsNorm X = 0 then 0
  else
    let normSq : ℂ := ((hsNorm X) ^ 2 : ℝ)
    Complex.re ((X * X) * (matLog (normSq⁻¹ • (X * X)) - matLog σ)).trace

/-- `log ‖σ^{-1/4} ρ σ^{-1/4}‖₂²`, with `0^{-1/4} = 0` and `log 0 = 0`. For a state `ρ` and a positive
definite state `σ` this is the sandwiched Rényi-2 divergence `D̃₂(ρ ‖ σ)`. If the support of `ρ` is not
inside the support of `σ`, the usual value `+∞` is not represented. -/
noncomputable def renyi2 {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) : ℝ :=
  let sNegQuarter := cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) σ
  Real.log ((hsNorm (sNegQuarter * ρ * sNegQuarter)) ^ 2)

/-- Unitary group membership on `Op d q Λ` (`Uᴴ * U = 1`). -/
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

/-- Hilbert–Schmidt adjoint `Φ*` of a superoperator `Φ`. -/
def IsHSAdjoint {n : Type*} [Fintype n] [DecidableEq n]
    (Φ Φ_adj : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  ∀ X Y : Matrix n n ℂ, hsInner (Φ X) Y = hsInner X (Φ_adj Y)

/-- Product-frame on-site Bell state vector `|Bell⟩ = I / √(dim H_Λ)` in Hilbert–Schmidt space. -/
noncomputable def bellState {d q : ℕ} (Λ : Finset (Site d)) : Op d q Λ :=
  ((Real.sqrt ((2 : ℝ) ^ (q * Λ.card)))⁻¹ : ℂ) • (1 : Op d q Λ)

/-- A first-transport doubled unitary frame `(U, Uinv)` for Hamiltonian `D` with
stretched-exponential locality constants `(C, c, θ)`: `U` and `Uinv` are doubled unitaries that
preserve Hermiticity and are inverse to each other, `U` maps `bellState Λ` to `gibbsPurif D`, and
the conjugations in both directions obey the bounds below. For `c > 0` and `θ > 0` this is
stretched-exponential locality. The definition does not require these signs. -/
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

end QuantumThermalization
