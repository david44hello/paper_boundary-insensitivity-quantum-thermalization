# Boundary Insensitivity Unlocks Logarithmic-Time Quantum Thermalization at One Temperature in Every Dimension

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

**Release:** `v3` (December 22, 2026, 07:30 UTC). Introduction, figures, summary table, and Discussion added, credits to earlier work extended, long proofs moved to appendices. Theorems and Lean 4 code unchanged from `v2`. First version December 20, 2026, 09:04 UTC.  
**Preprint (`v3`, 26 pages):** [boundary_insensitivity_quantum_thermalization_v3.pdf](paper/boundary_insensitivity_quantum_thermalization_v3.pdf) · [boundary_insensitivity_quantum_thermalization_v3.tex](paper/boundary_insensitivity_quantum_thermalization_v3.tex)  
**Zenodo DOI (latest):** https://doi.org/10.5281/zenodo.25444862 (`v3`: https://doi.org/10.5281/zenodo.25516167 ; `v2`: https://doi.org/10.5281/zenodo.25467573 ; `v1`: https://doi.org/10.5281/zenodo.25444863 )  
**MathPreprints:** https://mathpreprints.org/PKDFR.ISLOW · **Hexagon:** https://hexagonmath.org/2612.05196  
**Timestamp proofs:** [`timestamps/`](https://github.com/david44hello/paper_boundary-insensitivity-quantum-thermalization/tree/main/timestamps)

## Abstract

How fast does a quantum spin system relax to its Gibbs state, and can we tell from the Gibbs state alone? We answer this for the Gaussian Gibbs sampler of Chen, Kastoryano, and Gilyén on lattices of every dimension, for bounded interactions of finite range, commuting or not. At any fixed positive temperature we prove that the following are equivalent, uniformly over all finite regions: a distant change of the Hamiltonian, however strong, has an exponentially small effect on the local state; the sampler satisfies an L² logarithmic Sobolev inequality; it satisfies a modified logarithmic Sobolev inequality; and it comes within trace distance ε of the Gibbs state on n sites in time O(log(n/ε)). If these hold, we also prepare the canonical purification of the Gibbs state from Bell pairs in polylogarithmic depth, with unitaries on balls of polylogarithmic radius. We insert the sites one at a time, and we build on the entropy transport of Chen, Ding, and Lu.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_boundary-insensitivity-quantum-thermalization/tree/v3/lean (checked with lake comparator using nanoda 0.4.32; Palomar entry PALOMAR-2026-12-21-000073 v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-12-21-000073&version=1 registers 3 selected statements, Theorems 1.1, 3.3, and 7.2, on tag https://github.com/david44hello/paper_boundary-insensitivity-quantum-thermalization/tree/v2.01/lean ). 9 of 23 checked statements are proved unconditionally (Lemma 3.1, seven supporting statements on lattice geometry, sampler algebra, logarithms and entropy, sparse products, and excitation counting, and the existence of an interaction), and 14 (Theorem 1.1, Lemmas 1.2, 2.1, 2.2, 3.2, 4.1, 5.1, 6.1, 6.2, and 7.1, Theorems 3.3 and 7.2, Proposition 4.2 (one exponent p₀ > d + 1, and every p > d + 1 in a separate Lean theorem), and Proposition 6.3) are proved from explicit hypotheses, namely known results (first trace derivatives, two Fourier integrals, inequalities for entropies and matrices, general properties of the sampler of Chen–Kastoryano–Gilyén, and results of Chen–Ding–Lu, Lemmas 2.1 and 3.1, Theorem 3.3, and Appendix C) and steps argued in this paper (propagation bounds of Lemma 1.2(c), contour bound for Lemma 2.1, spectral flow formulas, locality of unitary propagators, splitting of the generator, entropy derivative for insertions and copies, iteration of trace mixing, and short bounds for second trace derivatives, absolute values of matrices, and entropy changes on a region), all passed as theorem inputs (not formalized in Lean, and not custom Lean axioms).

## Repository Contents

- `paper/boundary_insensitivity_quantum_thermalization_v3.pdf` — Preprint (`v3`, 26 pages; MD5 `865104a5e8fb61d059848ed1f6fa3c86`)
- `paper/boundary_insensitivity_quantum_thermalization_v3.tex` — Standalone LaTeX source (`v3`; MD5 `9490b1feb362654fa38a08190ee8fcad`)
- `lean/` — Lean 4 (`v4.35.0`) formalization (`23` compared statements: `9` unconditional, `14` from explicit theorem inputs); start with [`lean/README.md`](lean/README.md)
- `comparator/` — `lake comparator` challenge and configuration (`nanoda` 0.4.32); see [`comparator/README.md`](comparator/README.md)
- `timestamps/` — Cryptographic timestamp proofs (`RFC 3161` and `OpenTimestamps`)
- `CITATION.cff` — Citation metadata
- `SHA256SUMS` — SHA-256 checksums for the `v3` release files

## Rights

- **Manuscript (PDF and LaTeX source in `paper/`, all versions):** Copyright © Dave Goel 2026. All rights reserved.
- **Lean 4 formalization (`lean/`, `comparator/`) and repository metadata/documentation:** Copyright © Dave Goel 2026. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_boundary-insensitivity-quantum-thermalization/tree/main/timestamps/v1/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 09:04:47 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980908** (`2026-12-20 10:03:51 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_boundary-insensitivity-quantum-thermalization/tree/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_boundary-insensitivity-quantum-thermalization/tree/main/timestamps/v2/SHA256SUMS.txt) (73 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-21 01:12:46 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981000** (`2026-12-21 01:20:49 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_boundary-insensitivity-quantum-thermalization/tree/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_boundary-insensitivity-quantum-thermalization/tree/main/timestamps/v3/SHA256SUMS.txt) (73 files: PDF, TeX source, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-22 07:30:36 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981148** (`2026-12-22 08:45:20 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
