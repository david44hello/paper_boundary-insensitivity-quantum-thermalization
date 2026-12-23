-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Defs.GaussianCKG

/-!
# Pair terms of the second transport: entropy derivative, filters and weighted jumps

Definitions for the entropy derivative of one pair of matrices and for the matrices that occur in
Appendix C of Chen, Ding and Lu (arXiv:2610.31571v2, cited as CDL) at inverse temperature one.
-/

@[expose] public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

/-- `∫₀¹ e^{τ L} H e^{(1 - τ) L} dτ`, the derivative of the matrix exponential at `L` in the
direction `H`. -/
noncomputable def expDuhamel {n : Type*} [Fintype n] [DecidableEq n] (L H : Matrix n n ℂ) :
    Matrix n n ℂ :=
  ∫ τ in (0 : ℝ)..1, matExp ((τ : ℂ) • L) * H * matExp (((1 - τ : ℝ) : ℂ) • L)

/-- A commutator plus the integrated pair terms `V X C - C X V`. -/
noncomputable def pairStep {n : Type*} [Fintype n] [DecidableEq n] {d : ℕ}
    (Λ : Finset (Site d)) (K : ℕ) (W : Matrix n n ℂ)
    (V C : Site d → Fin K → ℝ → Matrix n n ℂ) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  commOp W X + ∑ y ∈ Λ, ∑ j : Fin K, ∫ ω : ℝ, (V y j ω * X * C y j ω - C y j ω * X * V y j ω)

/-- The entropy derivative `δ_{V,C}(Y)` of one pair, CDL (C.12), for the Gibbs state of a
Hermitian matrix `D` on any finite index type. The derivative of `log σ` is written with
`logFrechetDeriv` at `σ` in the direction `δΩ Ω + Ω δΩ`, where `δΩ = V Ω C - C Ω V`. -/
noncomputable def matPairEntDeriv {n : Type*} [Fintype n] [DecidableEq n]
    (D V C Y : Matrix n n ℂ) : ℝ :=
  let σ := gibbsState D
  let Ω := gibbsPurif D
  let δY := V * Y * C - C * Y * V
  let δΩ := V * Ω * C - C * Ω * V
  Complex.re (hsInner δY (cfc fEntDeriv Y)) -
  Complex.re ((δY * Y + Y * δY) * matLog σ).trace -
  Complex.re ((Y * Y) * logFrechetDeriv σ (δΩ * Ω + Ω * δΩ)).trace

/-- The filtered matrix of CDL (C.27) at inverse temperature one:
`τ_t (T + [K, [K, T]])` with `K = -D/2` and `τ_t(A) = e^{itK} A e^{-itK}`. -/
noncomputable def entFilter {n : Type*} [Fintype n] [DecidableEq n]
    (D : Matrix n n ℂ) (t : ℝ) (T : Matrix n n ℂ) : Matrix n n ℂ :=
  alphaConj D (Complex.I * ((-(t / 2) : ℝ) : ℂ)) (T + (1 / 4 : ℂ) • commOp D (commOp D T))

/-- The weighted jump `σ^{1/4} J(z)* σ^{-1/4}` for a coupling `u`. -/
noncomputable def ckgWeightedJump {n : Type*} [Fintype n] [DecidableEq n]
    (D u : Matrix n n ℂ) (z : ℝ) : Matrix n n ℂ :=
  let σ := gibbsState D
  cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) σ *
    (adFunc D (fun k => ckgFilter ckgFilterConst k z) u)ᴴ *
    cfc (fun t : ℝ => t ^ (-1 / 4 : ℝ)) σ

/-- The Hermitian matrices of CDL (C.4) at inverse temperature one, with
`A = σ^{1/4} J(z)* σ^{-1/4}`: `√(γ(z)/2) (A + A*)/2` for `r = 0` and
`√(γ(z)/2) (A - A*)/(2i)` for `r = 1`. -/
noncomputable def ckgPairJump {n : Type*} [Fintype n] [DecidableEq n]
    (D u : Matrix n n ℂ) (r : Fin 2) (z : ℝ) : Matrix n n ℂ :=
  let A := ckgWeightedJump D u z
  ((Real.sqrt (ckgGamma z / 2) : ℝ) : ℂ) •
    (if r = 0 then (1 / 2 : ℂ) • (A + Aᴴ) else (1 / (2 * Complex.I) : ℂ) • (A - Aᴴ))

end QuantumThermalization
