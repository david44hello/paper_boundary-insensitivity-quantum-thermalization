# Boundary Insensitivity Unlocks Logarithmic-Time Quantum Thermalization at One Temperature in Every Dimension

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

**Preprint (v2, 20 pages):** [boundary_insensitivity_quantum_thermalization_v2.pdf](paper/boundary_insensitivity_quantum_thermalization_v2.pdf) · [boundary_insensitivity_quantum_thermalization_v2.tex](paper/boundary_insensitivity_quantum_thermalization_v2.tex)  
**Zenodo DOI (latest):** https://doi.org/10.5281/zenodo.25444862 (`v2`: https://doi.org/10.5281/zenodo.25467573 ; `v1`: https://doi.org/10.5281/zenodo.25444863)  
**Lean 4 formalization (`v2`):** [`lean/`](https://github.com/david44hello/paper_boundary-insensitivity-quantum-thermalization/tree/v2/lean) · [`comparator/`](https://github.com/david44hello/paper_boundary-insensitivity-quantum-thermalization/tree/v2/comparator)  
**Timestamp proofs:** [`timestamps/`](https://github.com/david44hello/paper_boundary-insensitivity-quantum-thermalization/tree/main/timestamps)

## Summary

We characterize rapid mixing of the Gaussian Chen–Kastoryano–Gilyén sampler for bounded finite-range quantum spin interactions in every fixed lattice dimension. Uniformly over finite induced regions, exponential insensitivity of Gibbs marginals to arbitrary exterior Hamiltonians is equivalent to a uniform modified logarithmic Sobolev inequality, a uniform $`L^2`$ logarithmic Sobolev inequality (holding on all independent tensor powers), and trace-norm mixing in time $`O(\log(n/\varepsilon))`$. Under these conditions, we also prepare the canonical Gibbs purification from on-site Bell pairs on the doubled lattice using arbitrary ball unitaries of polylogarithmic depth and range. These results are verified in Lean.

## Lean 4 Verification

These results are verified in Lean 4 given the stated hypotheses described below, checked with `lake comparator` using `nanoda` 0.4.32 (tag `v2`: [`lean/`](https://github.com/david44hello/paper_boundary-insensitivity-quantum-thermalization/tree/v2/lean), [`comparator/`](https://github.com/david44hello/paper_boundary-insensitivity-quantum-thermalization/tree/v2/comparator)). The proofs use matrix trace derivative formulas, two Fourier identities, quantum information and complex analysis inequalities, propagation and evolution estimates, and finite-dimensional spectral flow formulas, together with properties of the Gaussian sampler from Chen, Kastoryano and Gilyén, Theorem I.1, and results of Chen, Ding and Lu, Lemmas 2.1 and 3.1, the argument for Theorem 3.3 and Appendix C. All 15 numbered results are covered; the full exponent range in Proposition 4.2 is checked separately from the 23 comparator targets.

## Repository Contents

- `paper/boundary_insensitivity_quantum_thermalization_v2.pdf` — Version `v2` preprint (20 pages, US Letter)
- `paper/boundary_insensitivity_quantum_thermalization_v2.tex` — Standalone LaTeX source for version `v2`
- `lean/` — Verified Lean 4 formalization (66 files)
- `comparator/` — `lake comparator` challenge configuration (`nanoda` 0.4.32, 4 files)
- `timestamps/` — Cryptographic timestamp proofs (`RFC 3161` and `OpenTimestamps`)
- `CITATION.cff` — Citation metadata
- `SHA256SUMS` — SHA-256 checksums for the `v2` release files

## Rights

- **Manuscript (`paper/boundary_insensitivity_quantum_thermalization_v2.pdf` and LaTeX source in `paper/`):** Copyright © Dave Goel 2026. All rights reserved.
- **Lean 4 formalization (`lean/`, `comparator/`) and repository metadata/documentation:** Copyright © Dave Goel 2026. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 09:04:47 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980908** (`2026-12-20 10:03:51 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (73 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-21 01:12:46 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981000** (`2026-12-21 01:20:49 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
