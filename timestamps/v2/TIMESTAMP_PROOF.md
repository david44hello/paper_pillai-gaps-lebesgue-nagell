# Cryptographic Timestamp Proof — paper_pillai-gaps-lebesgue-nagell (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_pillai-gaps-lebesgue-nagell (v2)`
- **Proof Package Generated:** `2026-12-23 11:51:19 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `1b6d3ec4200a8fb79e6f50a9aca882d5f485ca3fbb4bbde2e2e74971ee4346f3`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 11:51:17 UTC** (signed by DigiCert, serial `0xD3433EED5C31A9BBB1A856EA40EBD023`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 11:51 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `pillai_lebesgue_nagell_156_v2_frozen.pdf` | 797,081 | `8e09d75c32cc378afbe7cf87ed880a6be82a5934b1699753f034b412eda7bb84` |
| `pillai_lebesgue_nagell_156_v2.tex` | 91,407 | `7e82fd130e70b48295b1df677094689348eb8c1cd3564f87bccc6fbf5d8bcdbf` |
| `pillai_lebesgue_nagell_156_v2_source.zip` | 145,986 | `58b08e3ea9f61333f80b32ba9259a0e76d4b35d0ad534cfa6e9a5ac603d99c0f` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `1b6d3ec4200a8fb79e6f50a9aca882d5f485ca3fbb4bbde2e2e74971ee4346f3`) at **`2026-12-23 11:51:17 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `pillai_lebesgue_nagell_156_v2_frozen.pdf.tsr` certifies `pillai_lebesgue_nagell_156_v2_frozen.pdf` (SHA-256 `8e09d75c32cc378afbe7cf87ed880a6be82a5934b1699753f034b412eda7bb84`) at **`2026-12-23 11:51:17 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `1b6d3ec4200a8fb79e6f50a9aca882d5f485ca3fbb4bbde2e2e74971ee4346f3`) — **Pending Bitcoin confirmation — submitted 2026-12-23 11:51 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `pillai_lebesgue_nagell_156_v2_frozen.pdf.ots` certifies `pillai_lebesgue_nagell_156_v2_frozen.pdf` (SHA-256 `8e09d75c32cc378afbe7cf87ed880a6be82a5934b1699753f034b412eda7bb84`) — **Pending Bitcoin confirmation — submitted 2026-12-23 11:51 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25564610
- **GitHub:** https://github.com/david44hello/paper_pillai-gaps-lebesgue-nagell/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25564610`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_pillai-gaps-lebesgue-nagell/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_pillai-gaps-lebesgue-nagell`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `pillai_lebesgue_nagell_156_v2_frozen.pdf` and `pillai_lebesgue_nagell_156_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
