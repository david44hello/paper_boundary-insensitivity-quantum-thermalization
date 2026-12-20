# Boundary Insensitivity Unlocks Logarithmic-Time Quantum Thermalization at One Temperature in Every Dimension

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (First version: December 20, 2026 UTC; Lean formalization forthcoming; polished version of paper forthcoming)  
**Preprint:** [Zenodo (`v1`): 10.5281/zenodo.25444863](https://doi.org/10.5281/zenodo.25444863) · [Latest version (Zenodo): 10.5281/zenodo.25444862](https://doi.org/10.5281/zenodo.25444862)  
**GitHub release tag:** `v1` · **Cryptographic timestamp proofs:** [timestamps/](https://github.com/david44hello/paper_boundary-insensitivity-quantum-thermalization/tree/main/timestamps)

[Read the v1 paper](paper/boundary_insensitivity_quantum_thermalization_v1.pdf) · [v1 LaTeX source](paper/boundary_insensitivity_quantum_thermalization_v1.tex)

## Summary

We characterize rapid mixing of the Gaussian Chen–Kastoryano–Gilyén sampler for bounded finite-range quantum spin interactions in every fixed lattice dimension. Uniformly over finite induced regions, exponential insensitivity of Gibbs marginals to arbitrary exterior Hamiltonians is equivalent to a uniform modified logarithmic Sobolev inequality, a uniform $`L^2`$ logarithmic Sobolev inequality (holding on all independent tensor powers), and trace-norm mixing in time $`O(\log(n/\varepsilon))`$. The interactions may be noncommuting, and all conditions hold at the same fixed positive temperature without requiring an external bath or assuming a spectral gap alone. Under these conditions, we also prepare the canonical Gibbs purification from on-site Bell pairs on the doubled lattice using arbitrary ball unitaries of polylogarithmic depth and range. Our independent proof tests local equilibrium with a regularized logarithm, constructs localized unitary changes of the purification one site at a time, and controls entropy by splitting in the resulting excitation basis to obtain the local relaxation needed to remove a preliminary polylogarithmic loss via a second entropy transport.

## Files

- `paper/boundary_insensitivity_quantum_thermalization_v1.pdf` — Version v1 preprint (20 pages, US Letter)
- `paper/boundary_insensitivity_quantum_thermalization_v1.tex` — Standalone LaTeX source for version v1
- `timestamps/` — Cryptographic timestamp proofs (RFC 3161 and OpenTimestamps)

## Rights

All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 09:04:47 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980908** (`2026-12-20 10:03:51 UTC`)

The tag-time `SHA256SUMS` manifest certified by each proof is preserved verbatim at its release tag.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
