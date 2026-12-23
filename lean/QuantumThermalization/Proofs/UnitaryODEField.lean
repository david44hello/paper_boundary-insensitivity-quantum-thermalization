-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Core.FactPackages
import QuantumThermalization.Proofs.SuperOpNorms
import QuantumThermalization.Proofs.SuperTwirl
import QuantumThermalization.Proofs.Theorem72

/-!
# Unitary propagators of skew-adjoint generators on `[0, 1]`

For a continuous, skew-adjoint, Hermiticity-preserving generator `G` on `[0, 1]` with
`Ω' = G(Ω)`, the propagator `U` from time `0` to time `1` is a doubled unitary with
`U (Ω 0) = Ω 1`. Its inverse is the Hilbert–Schmidt adjoint. Both inherit the ball
approximation error of the generator.
-/

public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

/-- If `U, V` and `Ur, Vr` are inverse pairs and `V, Vr` are doubled unitaries, then the
inverses are as close as the maps: `‖V - Vr‖ ≤ ‖U - Ur‖`. -/
private lemma superOpHSNorm_inv_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    {U V Ur Vr : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hV : IsDoubledUnitary V) (hVr : IsDoubledUnitary Vr)
    (hVU : V.comp U = LinearMap.id) (hUrVr : Ur.comp Vr = LinearMap.id) :
    superOpHSNorm (V - Vr) ≤ superOpHSNorm (U - Ur) := by
  have hid : V - Vr = -(V.comp ((U - Ur).comp Vr)) := by
    have h1 : V.comp ((U - Ur).comp Vr) = (V.comp U).comp Vr - V.comp (Ur.comp Vr) := by
      ext1 X
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub]
    rw [h1, hVU, hUrVr, LinearMap.id_comp, LinearMap.comp_id, neg_sub]
  rw [hid, superOpHSNorm_neg]
  have h0 : 0 ≤ superOpHSNorm (U - Ur) := superOpHSNorm_nonneg _
  calc superOpHSNorm (V.comp ((U - Ur).comp Vr))
      ≤ superOpHSNorm V * superOpHSNorm ((U - Ur).comp Vr) := superOpHSNorm_comp_le _ _
    _ ≤ 1 * superOpHSNorm ((U - Ur).comp Vr) :=
        mul_le_mul_of_nonneg_right (superOpHSNorm_isDoubledUnitary_le hV) (superOpHSNorm_nonneg _)
    _ = superOpHSNorm ((U - Ur).comp Vr) := one_mul _
    _ ≤ superOpHSNorm (U - Ur) * superOpHSNorm Vr := superOpHSNorm_comp_le _ _
    _ ≤ superOpHSNorm (U - Ur) * 1 :=
        mul_le_mul_of_nonneg_left (superOpHSNorm_isDoubledUnitary_le hVr) h0
    _ = superOpHSNorm (U - Ur) := mul_one _

/-- Finite-dimensional unitary ODE propagation with ball localization on `SuperOp d q Λ`. -/
theorem picard_lindelof_unitary_ode_proved {d q : ℕ} : ∀ (Λ : Finset (Site d)) (x : Site d)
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
      PreservesHermitian U ∧ PreservesHermitian Uinv ∧
      U (Ω 0) = Ω 1 ∧
      ∀ r : ℕ, ∃ Ur UrInv : SuperOp d q Λ,
        IsDoubledUnitary Ur ∧ IsDoubledUnitary UrInv ∧
        Ur.comp UrInv = LinearMap.id ∧ UrInv.comp Ur = LinearMap.id ∧
        SuperOpSupportedIn (ball Λ x r) (Finset.filter_subset _ _) Ur ∧
        SuperOpSupportedIn (ball Λ x r) (Finset.filter_subset _ _) UrInv ∧
        superOpHSNorm (U - Ur) ≤ C_g * Real.exp (-c_g * (r : ℝ) ^ θ) ∧
        superOpHSNorm (Uinv - UrInv) ≤ C_g * Real.exp (-c_g * (r : ℝ) ^ θ) := by
  intro Λ x Ω G C_g c_g θ hC hc hθ0 hθ1 hGc hΩ hGh hGs hloc
  obtain ⟨U, _, _, hUs, hUloc⟩ :=
    unitary_ode_path_Icc Λ x Ω G C_g c_g θ hC hc hθ0 hθ1 hGc hΩ hGh hGs hloc
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨hUu, hUH, hUΩ⟩ := hUs 1 h1
  obtain ⟨hL, hR, hVu⟩ := hsAdjoint_comp_of_isDoubledUnitary hUu
  refine ⟨U 1, hsAdjoint (U 1), hUu, hVu, hR, hL, hUH,
    hsAdjoint_preservesHermitian hUu hUH, hUΩ, fun r => ?_⟩
  obtain ⟨Ur, hu, hs, hb⟩ := hUloc 1 h1 r
  obtain ⟨Vr, hVu', hVs, h12, h21⟩ := exists_inv_of_isDoubledUnitary_supportedIn _ hu hs
  exact ⟨Ur, Vr, hu, hVu', h12, h21, hs, hVs, hb,
    (superOpHSNorm_inv_sub_le hVu hVu' hL h12).trans hb⟩

end QuantumThermalization
