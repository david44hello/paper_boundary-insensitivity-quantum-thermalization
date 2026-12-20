# Cryptographic Timestamp Proof — paper_boundary-insensitivity-quantum-thermalization (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_boundary-insensitivity-quantum-thermalization (v1)`
- **Proof Package Generated:** `2026-12-20 09:04:53 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `f87cf2d3505af8af4f41c096cc9a9e75230b7d9fd154326986af66b4ee94ee1e`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 09:04:47 UTC** (signed by DigiCert, serial `0x728CDC775DE7D63C6E2F603D76038081`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-20 09:04 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `boundary_insensitivity_quantum_thermalization_v1.pdf` | 537,324 | `5f69e93817223a3120a1a23fcaafb70a81e5f73a1e038314b923b8a64d9c76b8` |
| `boundary_insensitivity_quantum_thermalization_v1_source.zip` | 30,364 | `bd6f0a82a1c457371a014033854f287f4fe30ca4db1e41ea4ea00eb50bcc32e9` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `f87cf2d3505af8af4f41c096cc9a9e75230b7d9fd154326986af66b4ee94ee1e`) at **`2026-12-20 09:04:47 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `boundary_insensitivity_quantum_thermalization_v1.pdf.tsr` certifies `boundary_insensitivity_quantum_thermalization_v1.pdf` (SHA-256 `5f69e93817223a3120a1a23fcaafb70a81e5f73a1e038314b923b8a64d9c76b8`) at **`2026-12-20 09:04:47 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `f87cf2d3505af8af4f41c096cc9a9e75230b7d9fd154326986af66b4ee94ee1e`) — **Pending Bitcoin confirmation — submitted 2026-12-20 09:04 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `boundary_insensitivity_quantum_thermalization_v1.pdf.ots` certifies `boundary_insensitivity_quantum_thermalization_v1.pdf` (SHA-256 `5f69e93817223a3120a1a23fcaafb70a81e5f73a1e038314b923b8a64d9c76b8`) — **Pending Bitcoin confirmation — submitted 2026-12-20 09:04 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25444863
- **GitHub:** https://github.com/david44hello/paper_boundary-insensitivity-quantum-thermalization/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25444863`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_boundary-insensitivity-quantum-thermalization/tree/v1`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_boundary-insensitivity-quantum-thermalization`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_boundary-insensitivity-quantum-thermalization (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `boundary_insensitivity_quantum_thermalization_v1.pdf` and `boundary_insensitivity_quantum_thermalization_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
