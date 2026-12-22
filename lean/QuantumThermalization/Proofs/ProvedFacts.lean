-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Core.FactPackages
import QuantumThermalization.Proofs.MatrixFunctionDeriv
import QuantumThermalization.Proofs.HyperbolicFourier
import QuantumThermalization.Proofs.AbsValueLipschitz
import QuantumThermalization.Proofs.SubsystemEntropy
import QuantumThermalization.Proofs.EntropyInequalities
import QuantumThermalization.Proofs.StripIntegral
import QuantumThermalization.Proofs.HamiltonianLR
import QuantumThermalization.Proofs.SemigroupLR.Dynamic
import QuantumThermalization.Proofs.UnitaryODEField
import QuantumThermalization.Proofs.SpectralFlow.Flow
import QuantumThermalization.Proofs.LindbladPositivity
import QuantumThermalization.Proofs.RenyiDecay
import QuantumThermalization.Proofs.EntropyTransfer
import QuantumThermalization.Proofs.QuasiLocal.Estimates
import QuantumThermalization.Proofs.PairBound.Main
import QuantumThermalization.Proofs.EntropyPath.PathDerivative
import QuantumThermalization.Proofs.EntropyPath.SinglePair
import QuantumThermalization.Proofs.EntropyPath.Decomposition

/-!
# The six packages of facts, proved

Each package collects facts that the main proofs take as an argument. Here every field is filled
with a theorem of this library, so the results in `Paper/Statements.lean` have no such argument.
-/

public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

/-- First derivative of trace functions, and the second one at invertible points. -/
theorem traceDerivativeFacts : TraceDerivativeFacts := rankDoublingInputs_proved

/-- The Fourier integrals of the hyperbolic tangent and secant. -/
theorem hyperbolicFourierFacts : HyperbolicFourierFacts := classicalFourierInputs_proved

/-- Entropy, trace and absolute-value inequalities for matrices and the strip integral. -/
theorem matrixInequalityFacts (d q : ℕ) : MatrixInequalityFacts.{0, 0, 0, 0, 0, 0} d q where
  quantum_pinsker := quantum_pinsker_proved
  klein_trace_exp_mono := klein_trace_exp_mono_proved
  lowner_log_mono := lowner_log_mono_proved
  fannes_audenaert := fannes_audenaert_proved
  araki_lieb_subsystem := araki_lieb_subsystem_proved
  polar_factor_near_unitary := polar_factor_near_unitary_proved
  abs_hs_lipschitz := abs_hs_lipschitz_proved
  complex_strip_csc2_integral := complex_strip_csc2_integral_proved

/-- Propagation bounds for the Hamiltonian and the dissipative evolution, unitary propagators. -/
noncomputable def propagationFacts (d q r₀ : ℕ) (J : ℝ) : PropagationFacts d q r₀ J where
  C_lr := 8
  v_lr := 8 * max J 0 * ((2 * r₀ + 1) ^ d : ℝ) + 6 * max J 0 + 1
  c_lr := ((r₀ + 1 : ℕ) : ℝ)⁻¹
  hC_lr := by norm_num
  hv_lr := by positivity
  hc_lr := by positivity
  hamiltonian_lr_comm := fun I Λ X hX O y hy W t hW =>
    hamiltonian_lr_comm_proved I Λ X hX O y hy W t hW
  duhamel_semigroup_lr := duhamel_semigroup_lr_proved d q
  picard_lindelof_unitary_ode := picard_lindelof_unitary_ode_proved

/-- The factorization of a perturbed matrix exponential along the Hastings-Wen flow. -/
noncomputable def spectralFlowFacts : SpectralFlowFacts :=
  spectralFlowInputs_proved classicalFourierInputs_proved

/-- Positivity and contractivity of the sampler, the entropy estimates of its transport. -/
theorem samplerFacts (d q r₀ : ℕ) (J : ℝ) : SamplerFacts d q r₀ J where
  ckg_evolve_preserves_state := ckg_evolve_preserves_state_proved
  ckg_tensor_evolve_preserves_state := ckg_tensor_evolve_preserves_state_proved
  ckg_subset_heis_contractive := ckg_subset_heis_contractive_proved
  cdl_lem_2_1_single :=
    cdl_lem_2_1_single_proved classicalFourierInputs_proved ckg_evolve_preserves_state_proved
  cdl_lem_2_1_tensor :=
    cdl_lem_2_1_tensor_proved classicalFourierInputs_proved
      ckg_tensor_evolve_preserves_state_proved
  cdl_thm_3_3_tensor_renyi2_to_relent := cdl_thm_3_3_tensor_renyi2_to_relent_proved
  cdl_lem_c6_modular_potential := cdl_lem_c6_modular_potential_proved
  cdl_lem_c2_c5_decomp := cdl_lem_c2_c5_decomp_proved (cdlJumpBound_proved d q r₀ J)
  cdl_lem_c3_path_deriv := cdl_lem_c3_path_deriv_proved
  cdl_lem_c3_single_pair :=
    cdl_lem_c3_single_pair_proved cdlPairBound_proved (cdlFilterLocality_proved d q r₀ J)

end QuantumThermalization
