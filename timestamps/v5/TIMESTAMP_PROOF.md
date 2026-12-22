# Cryptographic Timestamp Proof — paper_boundary-insensitivity-quantum-thermalization (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_boundary-insensitivity-quantum-thermalization (v5)`
- **Proof Package Generated:** `2026-12-22 23:50:46 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `02b3f2538488cffb58e6430415ed1dcd5709c7384e63b7e601202e89d04537b1`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 23:50:40 UTC** (signed by DigiCert, serial `0xBC7D816722224F276A13B34BB155C665`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 23:50 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `boundary_insensitivity_quantum_thermalization_v5.pdf` | 655,794 | `999c86a455e71619d059964329e0b0185fc235be161b264459d1586fc914e770` |
| `boundary_insensitivity_quantum_thermalization_v5_source.zip` | 44,087 | `052417a871a9e1cf9a476c6239e04a17655ed86b3447b84a6741d4f8ecf06bd7` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `02b3f2538488cffb58e6430415ed1dcd5709c7384e63b7e601202e89d04537b1`) at **`2026-12-22 23:50:40 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `boundary_insensitivity_quantum_thermalization_v5.pdf.tsr` certifies `boundary_insensitivity_quantum_thermalization_v5.pdf` (SHA-256 `999c86a455e71619d059964329e0b0185fc235be161b264459d1586fc914e770`) at **`2026-12-22 23:50:40 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `02b3f2538488cffb58e6430415ed1dcd5709c7384e63b7e601202e89d04537b1`) — **Pending Bitcoin confirmation — submitted 2026-12-22 23:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `boundary_insensitivity_quantum_thermalization_v5.pdf.ots` certifies `boundary_insensitivity_quantum_thermalization_v5.pdf` (SHA-256 `999c86a455e71619d059964329e0b0185fc235be161b264459d1586fc914e770`) — **Pending Bitcoin confirmation — submitted 2026-12-22 23:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25546740
- **GitHub:** https://github.com/david44hello/paper_boundary-insensitivity-quantum-thermalization/tree/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25546740`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_boundary-insensitivity-quantum-thermalization/tree/v5`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_boundary-insensitivity-quantum-thermalization`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_boundary-insensitivity-quantum-thermalization (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `boundary_insensitivity_quantum_thermalization_v5.pdf` and `boundary_insensitivity_quantum_thermalization_v5.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
