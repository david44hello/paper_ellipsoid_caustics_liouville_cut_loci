<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved with no declared custom axioms, given cited results from the literature (standard Riemannian geometry, the Jordan curve theorem, and Itoh–Kiyohara 2011 §2) and geometric setup steps of this paper's own proof (listed below).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the proofs pass Lean's kernel | passed |
| nanoda | an independent proof checker, run alongside Comparator | passed |
| Comparator | the four compared theorems match their stated Lean declarations in RegistryChallenge.lean | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_ellipsoid_caustics_liouville_cut_loci/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: Sinclair's (2003) Four-Cusp Ellipsoid Caustic Prediction and Both Sinclair–Tanaka (2006) Liouville Sphere Conjectures Hold

Theorem numbers as in version 1 of the paper.

`CLAIM_MAP.tsv` uses the pre-publication sequential numbering `1–6`, corresponding to `Lemma 2.1`, `Theorem 3.1`, `Theorem 4.1`, `Theorem 4.2`, `Remark 4.3`, and `Proposition 4.4`.

The paper's link is on the [front page of this repository](../README.md).

## Main results and assumptions

The four compared targets in `RegistryChallenge.lean` are `CausticsLiouville.thm_sinclair` (Theorem 3.1), `CausticsLiouville.thm_six` (Theorem 4.1), `CausticsLiouville.prop_turn` (Proposition 4.4), and `CausticsLiouville.thm_arc` (Theorem 4.2). Lemma 2.1 (`CausticsLiouville.lem_variation`) and concrete compiled witnesses (`CausticsLiouville/Witnesses.lean`) are also proved in the library. There are no declared axioms for cited work; external facts and geometric setup hypotheses are passed explicitly as typed parameters. The proofs of the cited external inputs (standard Riemannian variation and Jacobi geometry, the local inverse function theorem, the Jordan curve theorem, and Itoh–Kiyohara 2011 §2) are not formalized in this repository.

- **Theorem 3.1 (`thm_sinclair`, Sinclair's prediction).** Given any symmetric positive definite `3 × 3` matrix `D`, point `p ∈ E(D)`, and typed Riemannian geodesic system `EllipsoidGeodesicSystem D p` (encoding standard embedded-surface geodesics, parallel Darboux frame, classical Gauss curvature, Jacobi and angular-variation ODEs, and smooth conjugate times), proves for every `n ≥ 1` the exact angular variation identity with positive multiplier integral equal to `∫ (y')² dt > 0`; for nonumbilic `p`, proves that `{θ ∈ [0, 2π) | T_n'(θ) = 0}` has exact cardinality `4`, equals the four principal directions, satisfies the second-order cusp criterion `IsOrdinaryCuspParam` (`T_n' = 0, T_n'' ≠ 0, y'(T_n) ≠ 0`), and lies on and has geodesic velocity `V(T_n, θ)` tangent to the matching curvature-line connected component through `(-1)^n p` (`OnMatchingCurvatureLine`: principal plane section when `B'(0) = 0`, or confocal curve with `lam ≠ 0` and strict eigenvalue separation; identifying `V(T_n, θ)` with the cusp tangent `c_n''` relies on Section 2); for umbilic `p`, proves constant `T_n` and a single-point `n`-th conjugate locus.
- **Theorem 4.1 (`thm_six`, positive-curvature six-critical-points theorem).** Given an analytic Liouville sphere `D` with positive Gaussian curvature and exact six critical points, a point `p`, a typed `LiouvilleGeodesicSystem D p`, and `CutLocusInputs`, proves for non-branch points `p` that every `n ≥ 1` has exact four ordinary cusps (`IsOrdinaryCuspParam`) in the four coordinate directions and that the cut locus is a single topological arc (`[0, 1] ≃ₜ cutLocusOf cut`), and for branch points `p` that every `n`-th conjugate locus and the cut locus are singletons. Supplied typed inputs include standard Riemannian geodesic setup, Itoh–Kiyohara (2011) §2 cut-locus properties (`[IK11, §2]`), Jordan curve nonalternation, the smooth Killing tensor `Q` and `B` across branch points (Section 4.2), the Section 4.4 normal-coordinate frame/Taylor and broken-geodesic shortcut distance bounds packaged in `NormalCoordShorteningInput` (`hNV_approx`, `hy_taylor`, `hZ_inj_zero`, `hdist_lower`, `hN_unit_zero`, `hN_bound`), and punctured-sphere covering injectivity `hbranch_exp_inj` at branch points (Section 4.4).
- **Proposition 4.4 (`prop_turn`, first conjugate times without curvature sign restriction).** Given an analytic Liouville sphere `D` with exact six critical points (no curvature sign assumption), proves that after swapping coordinates if necessary, `r = -Y` satisfies `r' > 0` on `(0, b'/2)` and `r''(b'/2) < 0` with global maximum at `b'/2`, and that for every generic source `(u₀, v₀)` and typed `LiouvilleMixedGeodesicSystem D' u₀ v₀`, every finite critical point of `T₁` is nondegenerate and every finite local minimum satisfies `F(θ) = Y(v₀)`. Supplied typed inputs in `LiouvilleMixedGeodesicSystem` include geodesic/Jacobi ODEs, smooth Killing tensor `Q` and `B` across branch points (Section 4.2), open-domain IFT for `T₁`, and continuous lifted `u` when `F > 0`.
- **Theorem 4.2 (`thm_arc`, coordinate cut arc with either sign of curvature).** Given an analytic Liouville sphere `D` with exact six critical points (no curvature sign assumption) and a typed `LiouvilleGlobalCutSystem D`, proves that for every point `p` the cut locus is a closed subarc of a coordinate curve, possibly a single point. Supplied typed inputs in `LiouvilleGlobalCutSystem`, `CutLocusInputs`, `NormalCoordShorteningInput`, and `CoordArcLocalInputs` include local unit-tangent-bundle trivializations with jointly continuous cut time, Jordan curve separation on `S²`, the Section 4.2 smooth Killing tensor and `B` across branch points, the Section 4.4 normal-coordinate frame/Taylor and shortcut distance bounds (`hNV_approx`, `hy_taylor`, `hZ_inj_zero`, `hdist_lower`, `hN_unit_zero`, `hN_bound`), and the Section 4.5 local setup (half-period return `hv_half_return`, endpoint injectivity `hendpoint_inj`, transverse chart derivative identities and equal-time minimizer conditions `h_chart_at_equal`/`hmin_in_chart` at `t_half`, which absorb convergence `t_half(f) → T₁(θ₀)` and localization of a minimizer into `[θ₁(f), θ₂(f)]`, and the global real-analytic open-arc coordinate lift `ψ` with compact interior lifting).
- **Supporting results and limits.** `CausticsLiouville/Paper/Statements.lean` also proves Lemma 2.1 (`lem_variation`). `CausticsLiouville/Witnesses.lean` compiles concrete witnesses for the unit sphere (`unitSphereGeodesicSystem : EllipsoidGeodesicSystem 1 ![1, 0, 0]`), a non-umbilic point on the triaxial ellipsoid `diag(1, 2, 3)` (`triaxial_nonumbilic`), and the Remark 4.3 polynomial identity `((λ + 1)(1 + ε λ + ε² λ²))''' = 6 ε² > 0` (`remark5_poly_witness`); constructing the global ODE solutions `X, Y` in Remark 4.3 is outside the formalization.

Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). `CLAIM_MAP.tsv` maps every formalized claim to its Lean declaration and scope.

## How to verify

Install the pinned Lean 4 toolchain (`v4.37.1`) with `elan`. Run these commands in this folder, with the toolchain's `nanoda` executable on `PATH`:

```bash
export PATH="$(lean --print-prefix)/bin:$PATH"
./scripts/check.sh
lake --no-cache comparator --config comparator.json
```

`./scripts/check.sh` verifies `FROZEN_STATEMENTS_SHA256SUMS`, scans all Lean sources, builds `CausticsLiouville`, `RegistrySolution`, and `RegistryChallenge`, runs `PrintAxioms.lean`, and checks the recorded axiom report against Lean's axiom reports. `lake --no-cache comparator --config comparator.json` verifies that `RegistrySolution` proves the exact statements in `RegistryChallenge.lean` with only the permitted standard axioms and runs `nanoda`. The expected final lines are `PASS Build, source scan and mapped declaration audit.` and `Your solution is okay!`.

Copyright (C) Dave Goel 2026–now. All rights reserved. See `../LICENSE`.
