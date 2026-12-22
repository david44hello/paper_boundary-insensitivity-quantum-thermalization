# Boundary Insensitivity Unlocks Logarithmic-Time Quantum Thermalization at One Temperature in Every Dimension

The paper's link is on the [front page of this repository](../README.md).

- **Comparison.** `RegistryChallenge.lean` states Theorems 1.1, 7.2 and 3.3 with all their definitions, using only Mathlib. Its three proofs are left open for the comparison. `RegistrySolution.lean` proves the same statements from the library, and `comparator.json` names them.
- **Library.** `QuantumThermalization/` proves all 15 numbered results of the paper. Every proof rests on Lean's three standard axioms alone (`propext`, `Classical.choice` and `Quot.sound`). No result from the literature is assumed.

For the list of claims, the definitions and the places where the Lean proof takes another route than the text, see [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

Install [elan](https://github.com/leanprover/elan) (which selects the pinned Lean toolchain from `lean-toolchain`), then run from the `lean/` directory:

```bash
./scripts/check.sh
```

Expected final lines on success:

```text
Audited 24 distinct declarations across 24 mapped rows (0 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

To compare the three theorems with their statements:

```bash
lake comparator --config=comparator.json
lake comparator --config=comparator.json --paranoid
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
