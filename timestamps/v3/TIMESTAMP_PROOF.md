# Cryptographic Timestamp Proof — paper_pillai-gaps-lebesgue-nagell (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_pillai-gaps-lebesgue-nagell (v3)`
- **Proof Package Generated:** `2026-12-29 21:55:08 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `3817ca4bb4f6ced45adaef5532db4b1f860cec599f92a4a4e2d9d07f7e4142f3`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-29 21:55:07 UTC** (signed by DigiCert, serial `0xBA0953C523F9B2A718BE76E2D4C9E121`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-29 21:55 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `pillai_lebesgue_nagell_156_v3.pdf` | 793,265 | `7b1100fef692d953795adb2d8a3b4b34b79a953fd1af9e5cfa3135b611343816` |
| `pillai_lebesgue_nagell_156_v3.tex` | 92,534 | `0cd3b25ce3406fcd6cb312512f2bd9ca820cbdeee5409323ae7bb539b2e0cef9` |
| `pillai_lebesgue_nagell_156_v3_source.zip` | 146,335 | `cad0bd9ee89b3978a4ee20f0655fbb3bd4f51f1feb8b6055170cbfbb1339ec5b` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `3817ca4bb4f6ced45adaef5532db4b1f860cec599f92a4a4e2d9d07f7e4142f3`) at **`2026-12-29 21:55:07 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `pillai_lebesgue_nagell_156_v3.pdf.tsr` certifies `pillai_lebesgue_nagell_156_v3.pdf` (SHA-256 `7b1100fef692d953795adb2d8a3b4b34b79a953fd1af9e5cfa3135b611343816`) at **`2026-12-29 21:55:07 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `3817ca4bb4f6ced45adaef5532db4b1f860cec599f92a4a4e2d9d07f7e4142f3`) — **Pending Bitcoin confirmation — submitted 2026-12-29 21:55 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `pillai_lebesgue_nagell_156_v3.pdf.ots` certifies `pillai_lebesgue_nagell_156_v3.pdf` (SHA-256 `7b1100fef692d953795adb2d8a3b4b34b79a953fd1af9e5cfa3135b611343816`) — **Pending Bitcoin confirmation — submitted 2026-12-29 21:55 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25769888
- **GitHub:** https://github.com/david44hello/paper_pillai-gaps-lebesgue-nagell/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25769888`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_pillai-gaps-lebesgue-nagell/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_pillai-gaps-lebesgue-nagell`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_pillai-gaps-lebesgue-nagell (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `pillai_lebesgue_nagell_156_v3.pdf` and `pillai_lebesgue_nagell_156_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
