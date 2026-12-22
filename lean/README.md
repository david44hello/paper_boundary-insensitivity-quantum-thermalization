# Lean 4 Formalization: Boundary Insensitivity Unlocks Logarithmic-Time Quantum Thermalization at One Temperature in Every Dimension

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_boundary-insensitivity-quantum-thermalization).

This folder formalizes all 23 mapped declarations in `QuantumThermalization.Paper.Statements` using only Lean's three standard axioms (`propext`, `Classical.choice`, and `Quot.sound`). Nine declarations—seven pure-Mathlib mathematical engines, Lemma 3.1 (ordered sparse products), and the concrete interaction non-vacuity witness—are proved unconditionally from Mathlib. The remaining fourteen numbered paper results (Theorem 1.1, Lemma 1.2, Lemma 2.1, Lemma 2.2, Lemma 3.2, Theorem 3.3, Lemma 4.1, Proposition 4.2, Lemma 5.1, Lemma 6.1, Lemma 6.2, Proposition 6.3, Lemma 7.1, and Theorem 7.2) are proved given explicit input structures declared in `QuantumThermalization/Defs/ExternalInputs.lean` (Daleckii–Krein Fréchet trace derivatives, classical 1D hyperbolic Fourier transforms, finite-dimensional quantum information inequalities, Lieb–Robinson/ODE propagation, non-lattice spectral flow, and cited Chen–Kastoryano–Gilyén / Chen–Ding–Lu Lemma 2.1, Theorem 3.3, and Appendix C bounds), with exponential screening entering separately as a theorem hypothesis where applicable. Some of these inputs are steps that the paper argues itself. They are assumed here and not formalized; Section 2 of [WHAT_TO_READ.md](WHAT_TO_READ.md) lists them.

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

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
