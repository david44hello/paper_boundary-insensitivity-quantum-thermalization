-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Defs.SpinAlgebra
public import QuantumThermalization.Defs.GaussianCKG

/-! # Commutator defect of a superoperator and weighted commutator bounds -/

@[expose] public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

/-- `[Φ A, P] - Φ [A, P]`. -/
noncomputable def commDefect {d q : ℕ} {Λ : Finset (Site d)}
    (Φ : SuperOp d q Λ) (P A : Op d q Λ) : Op d q Λ :=
  (Φ A * P - P * Φ A) - Φ (A * P - P * A)

/-- All commutators of `A` with the Pauli matrices at `w` are at most `K * a w`. -/
def PauliCommLe {d q : ℕ} {Λ : Finset (Site d)}
    (A : Op d q Λ) (a : Site d → ℝ) (K : ℝ) : Prop :=
  ∀ w (hw : w ∈ Λ) (u : Fin (4 ^ q)),
    opNorm (A * onSitePauli hw u - onSitePauli hw u * A) ≤ K * a w

end QuantumThermalization
