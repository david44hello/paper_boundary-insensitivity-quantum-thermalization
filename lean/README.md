# Lean 4 Formalization: Boundary Insensitivity Unlocks Logarithmic-Time Quantum Thermalization at One Temperature in Every Dimension

The paper's link is on the [front page of this repository](https://doi.org/10.5281/zenodo.25444862).

This folder provides both:

- **Standalone Palomar comparison (`RegistryChallenge.lean`, `RegistrySolution.lean`, `comparator.json`, `formalization.yaml`):** compares three headline theorems—Theorem 1.1 (`thm_1_1_equivalence_and_preparation`), Theorem 7.2 (`thm_7_2_uniform_tensor_l2_lsi_and_mlsi`), and Theorem 3.3 (`thm_3_3_first_transport_unitary`)—in a Mathlib-only statement module (`RegistryChallenge.lean`, containing three intentional comparison placeholders) against `RegistrySolution.lean` (zero open proofs, standard axioms `propext`, `Classical.choice`, `Quot.sound` only). Theorems 1.1 and 7.2 take all six cited external-literature input bundles (`RankDoublingInputs`, `ClassicalFourierInputs`, `QuantumInfoInputs`, `LiebRobinsonInputs`, `SpectralFlowInputs`, `CitedCKGAndCDL`), and Theorem 3.3 takes the five bundles other than `RankDoublingInputs`; no input bundle supplies any target equivalence, the quarter-error threshold time, the desired logarithmic mixing bound, or a transport frame, and no joint Lean construction of those cited bundles on a physical class is certified here.
- **Full companion library (`QuantumThermalization/`):** formalizes all 23 mapped declarations in `QuantumThermalization.Paper.Statements` (9 proved unconditionally from Mathlib, including Lemma 3.1 and the concrete `zeroInteraction` witness; 14 proved given the explicit external input structures in `QuantumThermalization/Defs/ExternalInputs.lean`) plus the separate full-exponent companion `proof_prop_4_2_all_large_exponents`, all using only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

For the detailed claim-by-claim map, external input sources, alternate proof routes, and verification record, see [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

Install [elan](https://github.com/leanprover/elan) (which selects the pinned Lean toolchain from `lean-toolchain`), then run from the `lean/` directory:

```bash
./scripts/check.sh
```

Expected final lines on success (after the source scan and Lake build complete):

```text
Audited 23 distinct declarations across 23 mapped rows (0 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

To run `lake comparator` on the standalone Palomar comparison from `lean/`:

```bash
lake comparator --config=comparator.json
lake comparator --config=comparator.json --paranoid
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
