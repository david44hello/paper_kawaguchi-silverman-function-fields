# Cryptographic Timestamp Proof — paper_kawaguchi-silverman-function-fields (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_kawaguchi-silverman-function-fields (v2)`
- **Proof Package Generated:** `2026-12-23 16:01:45 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `7d81d0c110d42de984cfbe10672c4daf5bdffde5e61ee92d55b952548ddb6083`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 16:01:44 UTC** (signed by DigiCert, serial `0xEE9EF889C8D272B001C274F455A9CFAE`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 16:01 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `kawaguchi_silverman_function_fields_v2_frozen.pdf` | 719,886 | `1b2448653c92c79be5b185c89dca61e8c52bc50cc8c2639e15ef3ae5aaa9c7b9` |
| `kawaguchi_silverman_function_fields_v2_source.zip` | 44,529 | `ac5d7337144380f147cf2f53c71949f8f6120c1df8d6e39333849d83779d94f3` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `7d81d0c110d42de984cfbe10672c4daf5bdffde5e61ee92d55b952548ddb6083`) at **`2026-12-23 16:01:44 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `kawaguchi_silverman_function_fields_v2_frozen.pdf.tsr` certifies `kawaguchi_silverman_function_fields_v2_frozen.pdf` (SHA-256 `1b2448653c92c79be5b185c89dca61e8c52bc50cc8c2639e15ef3ae5aaa9c7b9`) at **`2026-12-23 16:01:44 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `7d81d0c110d42de984cfbe10672c4daf5bdffde5e61ee92d55b952548ddb6083`) — **Pending Bitcoin confirmation — submitted 2026-12-23 16:01 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `kawaguchi_silverman_function_fields_v2_frozen.pdf.ots` certifies `kawaguchi_silverman_function_fields_v2_frozen.pdf` (SHA-256 `1b2448653c92c79be5b185c89dca61e8c52bc50cc8c2639e15ef3ae5aaa9c7b9`) — **Pending Bitcoin confirmation — submitted 2026-12-23 16:01 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25571980
- **GitHub:** https://github.com/david44hello/paper_kawaguchi-silverman-function-fields/tree/v2
- **Wayback Machine** (`https://zenodo.org/records/25571980`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_kawaguchi-silverman-function-fields/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_kawaguchi-silverman-function-fields`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `kawaguchi_silverman_function_fields_v2_frozen.pdf` and `kawaguchi_silverman_function_fields_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
