-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import QuantumThermalization.Core.GaussianCKGAlgebra
public import QuantumThermalization.Defs.Lattice

/-!
# Core mathematical definitions for the unconditional engines

Re-exports the Gaussian CKG scalar kernels from `QuantumThermalization.Core.GaussianCKGAlgebra`
and defines:
1. Scalar entropy `u ↦ u² log(u²)` and its divided difference for the rank-doubling lemma
   (with diagonal second derivative `f''(x) = 2 log(x²) + 6` for `x ≠ 0`).
2. Commuting orthogonal excitation-projection spaces on a finite lattice region `Λ`,
   supporting the excitation-comparison, local action–energy, and binary-tree orthogonal
   entropy-splitting theorems, whose hypotheses are written in their statements.
-/

@[expose] public section

namespace QuantumThermalization

/-! ### Rank-doubling scalar entropy and divided differences -/

/-- Scalar entropy function `f(u) = u² log(u²)` (with `0 log 0 = 0`). -/
noncomputable def fEntScalar (u : ℝ) : ℝ :=
  u ^ 2 * Real.log (u ^ 2)

/-- First derivative `f'(u) = 2 u (log(u²) + 1)` (extended continuously by `0` at `u = 0`). -/
noncomputable def fEntDeriv (u : ℝ) : ℝ :=
  2 * u * (Real.log (u ^ 2) + 1)

/-- Divided difference `(f')^{[1]}(x, y)` (with diagonal value `f''(x) = 2 log(x²) + 6`
for `x ≠ 0`, and `0` at `x = y = 0`). -/
noncomputable def fEntDivDiff (x y : ℝ) : ℝ :=
  if x = y then (if x = 0 then 0 else 2 * Real.log (x ^ 2) + 6)
  else (fEntDeriv x - fEntDeriv y) / (x - y)

/-! ### Commuting orthogonal excitation-projection spaces -/

/-- A real inner product space equipped with commuting self-adjoint idempotent
local vacuum projections `P_i` on a finite lattice region `Λ` whose joint range
is the one-dimensional line spanned by a unit vector `omega`. -/
structure CommutingExcitationSpace (d : ℕ) (Λ : Finset (Site d)) where
  V : Type
  instAdd : AddCommGroup V
  instMod : Module ℝ V
  inner : V → V → ℝ
  inner_symm : ∀ x y, inner x y = inner y x
  inner_add_left : ∀ x y z, inner (x + y) z = inner x z + inner y z
  inner_smul_left : ∀ (c : ℝ) x y, inner (c • x) y = c * inner x y
  inner_nonneg : ∀ x, 0 ≤ inner x x
  inner_eq_zero : ∀ x, inner x x = 0 → x = 0
  P : Site d → V →ₗ[ℝ] V
  P_idem : ∀ i x, P i (P i x) = P i x
  P_symm : ∀ i x y, inner (P i x) y = inner x (P i y)
  P_comm : ∀ i j x, P i (P j x) = P j (P i x)
  omega : V
  omega_norm : inner omega omega = 1
  P_omega : ∀ i ∈ Λ, P i omega = omega
  joint_vacuum : ∀ x, (∀ i ∈ Λ, P i x = x) → ∃ c : ℝ, x = c • omega

attribute [instance] CommutingExcitationSpace.instAdd
attribute [instance] CommutingExcitationSpace.instMod

namespace CommutingExcitationSpace

variable {d : ℕ} {Λ : Finset (Site d)} (E : CommutingExcitationSpace d Λ)

/-- Squared norm `‖x‖₂² = ⟨x, x⟩` of the inner product (Hilbert–Schmidt in the application). -/
def normSq (x : E.V) : ℝ := E.inner x x

/-- Norm `‖x‖₂ = √⟨x, x⟩` of the inner product (Hilbert–Schmidt in the application). -/
noncomputable def norm (x : E.V) : ℝ := Real.sqrt (E.inner x x)

/-- Complementary excitation projection `Q_i = I - P_i`. -/
def Q (i : Site d) : E.V →ₗ[ℝ] E.V := LinearMap.id - E.P i

/-- Excitation number form `⟨x, N x⟩ = ∑_{i ∈ Λ} ‖Q_i x‖₂²`. -/
def numEnergy (x : E.V) : ℝ := ∑ i ∈ Λ, E.normSq (E.Q i x)

/-- Product of local vacuum projections over a list of sites. -/
def prodPList : List (Site d) → E.V →ₗ[ℝ] E.V
  | [] => LinearMap.id
  | i :: is => (E.P i).comp (prodPList is)

/-- Product of local vacuum projections over a finite set `S` (order-independent by `P_comm`). -/
noncomputable def prodP (S : Finset (Site d)) : E.V →ₗ[ℝ] E.V :=
  E.prodPList S.toList

/-- Ball excitation projection `V_{x,s} = I - ∏_{i ∈ B_x(s)} P_i`. -/
noncomputable def ballExc (x : Site d) (s : ℕ) : E.V →ₗ[ℝ] E.V :=
  LinearMap.id - E.prodP (ball Λ x s)

end CommutingExcitationSpace

end QuantumThermalization
