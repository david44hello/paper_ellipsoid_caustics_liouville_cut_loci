# Sinclair's (2003) Four-Cusp Ellipsoid Caustic Prediction and Both Sinclair–Tanaka (2006) Liouville Sphere Conjectures Hold

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/VDXWS.CTBBX  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25770156  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25770155

## Abstract

The nth conjugate locus of a nonumbilic point on an ellipsoid in Euclidean three-space has exactly four ordinary cusps for each n ≥ 1. They arise in the four principal directions and lie tangentially on the curvature lines through the starting point for even n and through its antipode for odd n, as predicted by Sinclair (2003); at an umbilic each conjugate locus reduces to a single point. The proof expresses the angular derivative of every conjugate time as a positive multiple of the angular derivative of the Joachimsthal integral, with multiplier proportional to the integral of a squared Jacobi field against Gaussian curvature. We also prove the two conjectures of Sinclair and Tanaka (2006) in their model of real analytic Liouville spheres with exactly six critical points of Gaussian curvature, without assuming nondegeneracy of those critical points. In positive curvature, away from the four branch points, every conjugate order has four ordinary cusps and the cut locus is a single topological arc, whereas from a branch point each conjugate locus and the cut locus reduce to a single point. Without any sign restriction on the Gaussian curvature, the cut locus of every point is a closed subarc of a coordinate line, possibly a single point. Throughout we count cusps as singular parameters on the parametrized locus.

## Lean 4 verification

Lean 4 source: https://github.com/david44hello/paper_ellipsoid_caustics_liouville_cut_loci/tree/main/lean (checked with `lake comparator` and `nanoda`). The four main results of version 1 of the paper (Theorem 3.1, Theorem 4.1, Theorem 4.2, and Proposition 4.4, together with Lemma 2.1) are proved using only Lean's three standard axioms, with no custom axioms and no computer checks, given explicit typed external inputs from the literature (standard Riemannian geometry, the local inverse function theorem, the Jordan curve theorem, and Itoh–Kiyohara 2011 §2) and geometric setup steps of this paper's own proof (smooth Killing tensor extension across branch points, normal-coordinate frame/Taylor and shortcut distance bounds, punctured-sphere covering injectivity, and Section 4.5 local ODE/chart/analytic-lift setup; constructing the global ODE solutions in Remark 4.3 is outside the formalization). See `lean/CLAIM_MAP.tsv` and `lean/WHAT_TO_READ.md` for the full list of hypotheses and verification instructions.

## Contents

- `paper/ellipsoid_caustics_liouville_cut_loci_v1.pdf`: the paper (v1, 12 pages).
- `paper/ellipsoid_caustics_liouville_cut_loci_v1.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `LICENSE`: license for the Lean 4 files and repository documentation.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_ellipsoid_caustics_liouville_cut_loci/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_ellipsoid_caustics_liouville_cut_loci/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 22:20:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982218** (`2026-12-29 22:41:59 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_ellipsoid_caustics_liouville_cut_loci/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_ellipsoid_caustics_liouville_cut_loci/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (29 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-30 01:47:07 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-30 01:47 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
