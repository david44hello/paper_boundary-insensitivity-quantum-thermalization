<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-21-000073](https://palomar-registry.org/entry?id=PALOMAR-2026-12-21-000073&version=3).**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again for the theorems in its entry | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_boundary-insensitivity-quantum-thermalization/
<!-- LIVE-LINKS-END -->

# Boundary Insensitivity Unlocks Logarithmic-Time Quantum Thermalization at One Temperature in Every Dimension

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_boundary-insensitivity-quantum-thermalization).

This folder proves all 15 numbered results of the paper in Lean 4: Theorems 1.1, 3.3 and 7.2, Propositions 4.2 and 6.3, and Lemmas 1.2, 2.1, 2.2, 3.1, 3.2, 4.1, 5.1, 6.1, 6.2 and 7.1. Every proof rests on Lean's three standard axioms alone (`propext`, `Classical.choice` and `Quot.sound`). No result from the literature is assumed. The only hypotheses are those of the paper: a finite-range interaction of bounded strength, and exponential screening where the paper assumes it.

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

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
