-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Core.RankDoublingMatrix
public import QuantumThermalization.Defs.ExternalInputs

/-!
# Proof of Lemma 6.1 (Rank doubling)

Wires the unconditional pure-Mathlib engine `QuantumThermalization.Core.RankDoublingMatrix`
(Hermitian Eckart–Young, `cfc` continuity, finite singular parameter integration, and
`RankDoublingCore` scalar/Abel/KL/pair-grouping inequalities) directly to `RankDoublingInputs`,
proving `proof_lem_6_1_rank_doubling` with zero custom axioms.
-/

@[expose] public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix

/-- Proof of **Lemma 6.1** (Rank doubling) against the locked `RankDoublingInputs` bundle. -/
theorem proof_lem_6_1_rank_doubling (RD : RankDoublingInputs) :
    ∀ {m : ℕ} (σ X Z₁ : Matrix (Fin m) (Fin m) ℂ),
      σ.PosDef → σ.trace = 1 → X.IsHermitian → Z₁.IsHermitian →
      let dF := if hsNorm X = 0 then 0 else
        let Xhat := ((hsNorm X)⁻¹ : ℂ) • X
        let G := matLog (Xhat * Xhat) * Xhat +
          ((1 / 2 : ℂ)) • ((-matLog σ) * Xhat + Xhat * (-matLog σ))
        2 * hsNorm X * Complex.re (hsInner Z₁ G)
      homEnt σ (X + Z₁) ≤
        homEnt σ X + dF + homEnt σ Z₁ + (2 + Real.log 2) * (hsNorm Z₁) ^ 2 := by
  intro m σ X Z₁ hσ _hσ_tr hX hZ
  refine rank_doubling_of_daleckii_krein σ X Z₁ hσ hX hZ
    (fun Y Z hY hZ' => RD.daleckii_krein_first_deriv Y Z hY hZ')
    (fun Y Z hY hZ' hY_inv => ?_)
  have hU_unit : IsUnitaryMat (hY.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) :=
    ⟨Matrix.mem_unitaryGroup_iff'.mp hY.eigenvectorUnitary.property,
     Matrix.mem_unitaryGroup_iff.mp hY.eigenvectorUnitary.property⟩
  have hY_spec :
      Y = (hY.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) *
        Matrix.diagonal (fun i => (hY.eigenvalues i : ℂ)) *
        (hY.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hY.spectral_theorem
  exact RD.daleckii_krein_second_deriv Y Z (hY.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)
    hY.eigenvalues hY hZ' hU_unit hY_spec hY_inv

end QuantumThermalization
