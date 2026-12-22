-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Defs.GaussianCKG

/-!
# Concrete non-vacuous interaction witness (`zeroInteraction`)

Constructs the concrete zero interaction `zeroInteraction d q r₀ J` on `Op d q Λ`
for every `d, q ≥ 1, r₀, J ≥ 0`, verifying that `Interaction d q r₀ J` is non-empty
on concrete finite-dimensional spin spaces.
-/

namespace QuantumThermalization

open scoped Matrix.Norms.L2Operator

/-- Concrete zero interaction (`D_Z = 0` for all `Z`) on `ℤ^d` with `q ≥ 1` qubits per site. -/
public def zeroInteraction (d q r₀ : ℕ) (J : ℝ) (hq : 1 ≤ q) (hJ : 0 ≤ J) :
    Interaction d q r₀ J where
  hq := hq
  hJ := hJ
  term := fun _ => 0
  term_herm := fun _ => Matrix.isHermitian_zero
  term_empty := rfl
  term_range := fun _ _ => rfl
  strength_bound := fun Λ x => by
    have h0 : ∀ Z ∈ Λ.powerset.filter (fun Z => x ∈ Z), opNorm (0 : Op d q Z) = 0 := by
      intro Z _
      exact norm_zero
    rw [Finset.sum_eq_zero h0]
    exact hJ

public theorem proof_concrete_interaction_nonempty :
    ∀ (d q r₀ : ℕ) (J : ℝ), 1 ≤ q → 0 ≤ J → Nonempty (Interaction d q r₀ J) :=
  fun d q r₀ J hq hJ => ⟨zeroInteraction d q r₀ J hq hJ⟩

end QuantumThermalization
