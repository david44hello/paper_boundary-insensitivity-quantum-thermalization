# Audit Notes

These notes accompany the machine-generated `AUDIT.md` and `CLAIM_MAP.tsv`.

## Target Paper Edition

- **Title:** *Boundary Insensitivity Unlocks Logarithmic-Time Quantum Thermalization at One Temperature in Every Dimension*
- **Checked public paper edition (`v1`, Zenodo `doi:10.5281/zenodo.25444863`):**
  - LaTeX source: SHA-256 `3569733a445bb5477cbca00616c486813fadae1eb9a68eb198d9cd677b03ba0f` (MD5 `2962ee21`)
  - PDF (20 pp.): SHA-256 `5f69e93817223a3120a1a23fcaafb70a81e5f73a1e038314b923b8a64d9c76b8` (MD5 `dcd7a795`)

## Scope Classification

- **23 mapped declarations in `CLAIM_MAP.tsv`:**
  - **9 `PROVED`** unconditionally from Mathlib (7 core mathematical engines, Lemma 3.1, and the concrete interaction non-vacuity witness).
  - **14 `PROVED GIVEN`** explicit external-literature input structures in `Defs/ExternalInputs.lean`:
    1. `RankDoublingInputs` (Daleckii–Krein Fréchet trace derivatives; Hermitian Eckart–Young proved in pure Mathlib),
    2. `ClassicalFourierInputs` (1D Fourier identities for `tanh(a/4)` and `sech(a/4)`),
    3. `QuantumInfoInputs` (Pinsker, Klein trace monotonicity, Löwner log monotonicity, Fannes–Audenaert continuity, Araki–Lieb subsystem bound, polar-factor proximity, Hermitian-dilation absolute-value HS bound, Cauchy `csc²` strip integral),
    4. `LiebRobinsonInputs` (Lieb–Robinson propagation, Duhamel propagation, finite-dimensional Picard–Lindelöf unitary ODE, contraction-semigroup trace-mixing iteration),
    5. `SpectralFlowInputs` (Rouzé–Stilck França v2 Lemma 3.1 / Proposition 3.2, eqs. (3.2)–(3.10) at their `β = 2` with reversed-time sign convention, plus variation-of-constants comparison),
    6. `CitedCKGAndCDL` (general Lindblad state preservation and unital complete contractivity — distinct from sitewise CKG stationarity/KMS detailed balance proved unconditionally in `SitewiseWiring.lean` — together with `[CDL Lemma 3.1]` for the parent Dirichlet identity on the `[CKG Theorem I.1]` Gaussian sampler, `[CDL Lemma 2.1]`, proof-based `[CDL Theorem 3.3, pp. 25–26]` applied in `Theorem72.lean:1053–1062`, and `[CDL Appendix C]`).
  - The paper's exponential screening condition `HasExpScreening` enters strictly as an ordinary theorem premise where applicable and is separate from the six outside structures.
- **Axioms:** All 23 mapped declarations (and the separate wider-exponent theorem `proof_prop_4_2_all_large_exponents` at `Proofs/PaperResults.lean:277`, which discharges internal premises `Theorem 3.3` and `Lemma 4.1` and remains conditional on `HasExpScreening` and outside inputs `LR, FA, QI, SF, CDL`) depend exclusively on `[propext, Classical.choice, Quot.sound]`.

## Proof Route & Replay Notes

- **Theorem 7.2 tangent decomposition:** In `Proofs/Theorem72.lean:5805–5843`, the formalization uses the exact hyperbolic multipliers `gEffFn a := if a = 0 then 1 else Real.tanh (a / 4) / (a / 4)`, `wFn a := -(1 / 4) * (if a = 0 then 0 else (1 - (Real.cosh (a / 4))⁻¹) / (a / 4))`, and `sechFn a := (Real.cosh (a / 4))⁻¹`, satisfying `2 * Real.sinh (a / 4) * wFn a - (1 / 2) * gEffFn a = -(1 / 2) * ckgSinhc (a / 4)`. All operator-level tangent equations and Lieb–Robinson localization bounds are proved in `Proofs/Theorem72.lean`, `Proofs/Theorem72Assembly.lean`, and `Proofs/Theorem72Sec6End.lean`.
- **Kernel replay scope:** On Lean `v4.35.0`, both `leanchecker` and `leanexport` exclude `unsafe`/`partial` compiler helpers (3 helpers excluded from the `61,582`-record full export of `3,600` distinct safe project names plus dependencies, SHA-256 `10b7c2f9...`); safe declarations cannot depend on them, and all safe declarations pass kernel checking.
- **Public `v2` companion-library verification receipts (commit `b29027e7`, 23 mapped declarations in `QuantumThermalization.Paper.Statements`; separate from the standalone three-target Palomar comparison in `RegistryChallenge.lean` / `RegistrySolution.lean`):** cold build and `scripts/audit.py` check of the 23 mapped rows in `AUDIT.md` (SHA-256 `64d71fd2`) passed, and an independent joint probe of 86 declarations (the 23 mapped rows plus 63 additional names including `proof_prop_4_2_all_large_exponents`) matched using only the three standard axioms; native `leanchecker -v` and `leanchecker-paranoid -v` passed on all 52 declaring modules (159 module data files matched); all seven full `leanexport` checker runs passed (native Lean, paranoid Lean, `Lean4Lean` `61,579`, `con-leche` `61,582`, `con-ron` `61,582`, bundled NanoDa `63,780`, standalone NanoDa `0.4.32` [`9b5b5be4...`] `63,780`, both NanoDa runs with 0 type errors and display-only axiom-list warning); all three `lake comparator` modes passed all 23 targets on the `v2` companion — standard (`--config=comparator.json`), paranoid (`--config=comparator.json --paranoid`), and standalone `nanoda 0.4.32` (`--config=external.json`).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
