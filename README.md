# Boundary insensitivity, logarithmic Sobolev inequalities and logarithmic-time thermalization

How fast does a quantum spin system relax to its Gibbs state, and can we tell from the Gibbs state alone? This repository contains Lean 4 proofs of the answer in *Boundary Insensitivity Unlocks Logarithmic-Time Quantum Thermalization at One Temperature in Every Dimension*. It concerns the Gaussian Gibbs sampler of Chen, Kastoryano and Gilyén for bounded finite-range interactions of qubits on `ℤ^d`, at one fixed temperature.

Three theorems are compared with independent statements:

1. **Theorem 1.1** (`thm_1_1_equivalence_and_preparation`). Boundary insensitivity, the `L²` logarithmic Sobolev inequality (also on all independent copies), the modified logarithmic Sobolev inequality and mixing up to an error `0 < ε < 1` in time `O(log(2n/ε))` are equivalent, uniformly over a family of finite nonempty regions that is closed under restriction. Under these conditions, for every `0 < ε < 1`, circuits of ball unitaries of depth and radius at most `C (log(2n/ε))^k` prepare the canonical purification of the Gibbs state from on-site Bell pairs up to an error `ε` in the Hilbert–Schmidt norm. The circuits use arbitrary unitaries on balls and are not counted in elementary gates.
2. **Theorem 7.2** (`thm_7_2_uniform_tensor_l2_lsi_and_mlsi`). Boundary insensitivity gives the `L²` inequality with one constant for all numbers of copies, also for entangled inputs, and the modified inequality.
3. **Theorem 3.3** (`thm_3_3_first_transport_unitary`). Boundary insensitivity gives quasi-local doubled unitaries that carry the Bell state to the purified Gibbs state.

No theorem assumes a result from the literature. The library behind them proves all 15 numbered results of the paper from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

[Paper](https://doi.org/10.5281/zenodo.25444862) · [Statements](lean/RegistryChallenge.lean) · [Proofs](lean/RegistrySolution.lean) · [Metadata](lean/formalization.yaml) · [How to verify](lean/README.md)

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
