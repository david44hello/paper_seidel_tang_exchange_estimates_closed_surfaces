# The Seidel–Tang exchange estimates on closed surfaces

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/WTJFS.MSMBZ  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25709158  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25709157

## Abstract

Alexander Seidel and Xiang Tang's spectator-oscillator method gives a proof by hand of a spectral gap for the fermionic Laughlin interaction on the plane. We transfer their exchange estimates to smooth closed oriented surfaces. A change of relative angular momentum requires a choice of local direction. We make this choice separately on overlapping charts and estimate the error relative to the interaction energy, uniformly in particle number. For sufficiently large dilations, the two-field argument gives $H^2\ge H/94+D/14$, where $D$ counts ordered products of interactions on disjoint pairs. Thus the estimate also bounds the mean energy left after removing an interacting pair from a positive-energy eigenstate.

## Lean 4 verification

Lean 4 source: https://github.com/david44hello/paper_seidel_tang_exchange_estimates_closed_surfaces/tree/main/lean

All five numbered results of version 1 of the paper (Theorems 1 and 3, Corollary 2, and Lemmas 4 and 5) have formalized versions across 16 checked Lean 4 (`v4.35.0`) statements — 7 proved unconditionally using only Lean's three standard axioms, and 9 proved given explicit typed hypotheses that are not proved in this repository (with no custom axioms): Demailly's `L^2` `dbar`-estimate, Seidel and Tang's planar two-field inputs, and two steps of this paper's own proof argued in Section 4 (the pre-`W_3` trimer coefficient identification and the four-body block-matrix reduction). Two scope gaps remain open in Lean: general compact-family uniformity in Theorem 1 across varying complex structures (`theorem_1_compact_family` fixes the complex manifold `X`), and Lemma 4 uses the truncated `E_3(M_k)` form. All 16 compared theorems pass `lake comparator` statement matching against `lean/RegistryChallenge.lean` and independent proof checking with `nanoda`. See `lean/README.md`, `lean/WHAT_TO_READ.md`, and `lean/CLAIM_MAP.tsv` for details and local verification commands.

## Contents

- `paper/seidel_tang_exchange_estimates_closed_surfaces_v1.pdf`: the paper (v1, 8 pages).
- `paper/seidel_tang_exchange_estimates_closed_surfaces_v1.tex`: its LaTeX source.
- `lean/`: Lean 4 verification files (`lean/README.md`, `lean/WHAT_TO_READ.md`, `lean/CLAIM_MAP.tsv`).
- `LICENSE`, `NOTICE`, and `third_party/Apache-2.0.txt`: license terms and attributions.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- New Lean 4 work and documentation (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. The 40 earlier files `lean/LaughlinDefs.lean`, `lean/LaughlinGap/*.lean`, and `lean/LaughlinSurface/*.lean` reused unchanged from commit `93de7778` retain their original Apache License 2.0 terms. See `LICENSE`, `NOTICE`, and `third_party/Apache-2.0.txt`.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_seidel_tang_exchange_estimates_closed_surfaces/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_seidel_tang_exchange_estimates_closed_surfaces/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 08:05:46 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981967** (`2026-12-28 08:29:13 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_seidel_tang_exchange_estimates_closed_surfaces/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_seidel_tang_exchange_estimates_closed_surfaces/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (65 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-29 21:27:51 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 21:27 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
