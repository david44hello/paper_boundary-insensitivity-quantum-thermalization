# Reading guide

This guide says which Lean statement stands for which result of the paper, where the definitions are, and where the Lean proof takes another route than the text.

Every theorem listed here is proved from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). No result from the literature is assumed, and no step of the paper is assumed. Every hypothesis of a theorem is visible in its statement.

## Where to start

1. `QuantumThermalization/Defs/Lattice.lean`: regions of `ℤ^d`, distances and balls.
2. `Defs/SpinAlgebra.lean`: matrices on a region, embeddings, partial traces, norms, Gibbs states, entropies, independent copies.
3. `Defs/GaussianCKG.lean`: finite-range interactions, the Gaussian sampler of Chen, Kastoryano and Gilyén with its generator and Dirichlet form, and the conditions of Theorem 1.1. The scalar functions of the sampler (the weight `ckgGamma`, the filter `ckgFilter` and their overlap `ckgOverlap`) are in `Core/GaussianCKGAlgebra.lean`, which `Defs/CoreTypes.lean` imports.
4. `RegistryChallenge.lean`: Theorems 1.1, 7.2 and 3.3 with all their definitions in one file, without proofs. `RegistrySolution.lean` proves them from the library.
5. `Paper/Statements.lean`: all 24 statements of the library.

## The results of the paper

| Printed result | Lean theorem | Hypotheses beyond the setting |
| --- | --- | --- |
| Theorem 1.1, equivalence and preparation | `thm_1_1_equivalence_and_preparation` | none |
| Lemma 1.2 (a), (b), (c) | `lem_1_2_local_estimates` | none |
| Lemma 2.1 | `lem_2_1_local_logarithm_test` | none |
| Lemma 2.2 | `lem_2_2_one_insertion` | screening |
| Lemma 3.1 | `lem_3_1_ordered_sparse_products` | none |
| Lemma 3.2 | `lem_3_2_local_infinitesimal_lift` | screening |
| Theorem 3.3 | `thm_3_3_first_transport_unitary` | screening |
| Lemma 4.1 | `lem_4_1_low_energy_probe` | screening |
| Proposition 4.2 | `prop_4_2_excitation_comparison`, `prop_4_2_every_large_exponent` | screening |
| Lemma 5.1 | `lem_5_1_local_entropy_gradient` | screening |
| Lemma 6.1 | `lem_6_1_rank_doubling` | none |
| Lemma 6.2 | `lem_6_2_terminal_sector_entropy` | screening |
| Proposition 6.3 | `prop_6_3_preliminary_polylog_lsi` | screening |
| Lemma 7.1 | `lem_7_1_regional_relaxation_and_poisson` | screening |
| Theorem 7.2 | `thm_7_2_uniform_tensor_l2_lsi_and_mlsi` | screening |

"The setting" is a family of pairs of an interaction and a finite region (`SystemFamily`). Every interaction lives on `ℤ^d` with `q` qubits per site and has range at most `r₀` and strength at most `J`. With a pair, the family contains the same interaction on every smaller nonempty region. One interaction on all finite nonempty regions is the special case `singleInteractionFamily`. The constants depend on these data, on the parameters that a statement fixes before them (such as the frame constants `C_u`, `c_u`, `θ_u`, an exponent, or `r_V` and `J_V`) and, where screening is assumed, on its constants. They do not depend on the region.

The last sentence of Lemma 2.2, on Hamiltonians with one site partly inserted, follows from `lem_2_2_one_insertion` with `r_V = r₀`, `J_V = J`, `V` the sum of the interaction terms at `y` on the ball (`incidentTerms`) and `-(1 - s)` in place of `s`.

`prop_4_2_excitation_comparison` gives the local action bound for one exponent `p₀`. `prop_4_2_every_large_exponent` gives it for every `p₀ > d + 1`.

Eight further theorems belong to the list. Seven of them (`core_…`) are general facts that the proofs use, such as lattice counting, the scalar algebra of the sampler, the matrix Powers–Størmer inequality and detailed balance for every single Hermitian coupling and a Hermitian Hamiltonian. `concrete_interaction_nonempty` shows that interactions exist for all `d`, `r₀`, `q ≥ 1` and `J ≥ 0`.

## Facts that the paper cites or uses without proof

They are proved in this library.

| Fact | Where |
| --- | --- |
| Fourier integrals of `tanh` and `sech` | `Proofs/HyperbolicFourier.lean` |
| First derivative of `Tr f(Y + tZ)` for `f(u) = u² log u²`, and the second derivative at invertible `Y` | `Proofs/MatrixFunctionDeriv.lean` |
| Pinsker's inequality, a bound `‖ρ₁ - ρ₂‖₁ q n log 2 + 2 log 2` for the entropy difference of two states on `n` sites | `Proofs/EntropyInequalities.lean` |
| Operator monotone logarithm, monotone `Tr exp`, polar factor, entropy change on a subsystem | `Proofs/SubsystemEntropy.lean` |
| Lipschitz bound for absolute values | `Proofs/AbsValueLipschitz.lean` |
| The strip integral in Lemma 2.1 | `Proofs/StripIntegral.lean` |
| Lieb–Robinson bound for the Hamiltonian | `Proofs/HamiltonianLR.lean` |
| Propagation bound for the dissipative evolution | `Proofs/SemigroupLR/` |
| Unitary propagators of local generators | `Proofs/UnitaryODEField.lean` |
| Spectral flow with the Hastings–Wen filter | `Proofs/SpectralFlow/` |
| In the Heisenberg picture the sampler generates completely positive, unital semigroups | `Proofs/LindbladPositivity.lean` |
| Chen, Ding and Lu, Lemma 2.1: Rényi-2 decay | `Proofs/RenyiDecay.lean` |
| Chen, Ding and Lu, Theorem 3.3: relative entropy from Rényi-2 on all powers | `Proofs/EntropyTransfer.lean` |
| Chen, Ding and Lu, Appendix C: splitting of the generator, entropy derivative and filters | `Proofs/EntropyPath/` |
| Chen, Ding and Lu, Lemma C.4 and (C.29) | `Proofs/PairBound/` |
| Chen, Ding and Lu, (C.31), Lemmas C.5 and C.6 | `Proofs/QuasiLocal/` |

The long proofs take these facts as six packages (`Core/FactPackages.lean`). `Proofs/ProvedFacts.lean` fills every field of every package with a theorem.

Chen, Ding and Lu is arXiv:2610.31571v2.

## The sampler as an integral

The definitions give the sampler in an eigenbasis of the Hamiltonian `D`. The paper prints integrals. The library proves that they agree: `alphaConj_adFunc_ckgFilter_eq_integral` and `ckgJumpHeisMap_eq_integral` (`Proofs/CKGIntegralRep.lean`) give the integrals for the filtered Pauli matrices and for the jump part of the Heisenberg generator, and `negQuarter_conj_ckgLStarCoupling` with `parentOp_quad_eq` (`Proofs/RenyiDecay.lean`) gives the energy form (1.2) for each Pauli matrix.

## Where the Lean proof takes another route

- **Tangent of the purification (Section 7.2).** The paper splits it with a Gaussian filter. The Lean proof uses exact hyperbolic multipliers: `gEffFn a = tanh(a/4)/(a/4)` with `gEffFn 0 = 1`, `wFn a = -(1/4)(1 - sech(a/4))/(a/4)` with `wFn 0 = 0`, and `sechFn a = sech(a/4)`, with the scalar identity `second_transport_scalar_identity` (`Proofs/Theorem72.lean`).
- **Relaxation (Lemma 7.1).** Mixing in a ball comes from the decay of the Rényi-2 divergence.
- **Absolute values.** The Lipschitz bound follows from the positivity of a block matrix in place of two eigenbases.
- **Entropy change on a subsystem.** It is proved with the normalized partial trace in place of subadditivity and the Araki–Lieb inequality.
- **Spectral flow.** The solution of the differential equation is a convergent Dyson series.
- **Propagation bound for semigroups.** Commutators with Pauli matrices are bounded with an exponential weight. The iteration closes without the assumption that single terms generate contractions.

## How to check

[README.md](README.md) gives the commands for the build and for `lake comparator`. `AUDIT.md` lists the axioms of every mapped theorem, as reported by Lean.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
