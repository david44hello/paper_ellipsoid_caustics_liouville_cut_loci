# Reading Guide: Sinclair's (2003) Four-Cusp Ellipsoid Caustic Prediction and Both Sinclair–Tanaka (2006) Liouville Sphere Conjectures Hold

Theorem numbers in this guide follow version 1 of the paper (`CLAIM_MAP.tsv` uses the pre-publication sequential numbering `1–6`, corresponding to `2.1, 3.1, 4.1, 4.2, 4.3, 4.4`):
- **Lemma 2.1** (`lem:variation`): `CausticsLiouville.lem_variation`
- **Theorem 3.1** (`thm:sinclair`, Sinclair's prediction): `CausticsLiouville.thm_sinclair`
- **Theorem 4.1** (`thm:six`, positive-curvature six-critical-points theorem): `CausticsLiouville.thm_six`
- **Theorem 4.2** (`thm:arc`, coordinate cut arc with either sign of curvature): `CausticsLiouville.thm_arc`
- **Remark 4.3** (polynomial family beyond Itoh–Kiyohara's test `(8.1)`): `CausticsLiouville.remark5_poly_witness`
- **Proposition 4.4** (`prop:turn`, first conjugate times without curvature sign assumption): `CausticsLiouville.prop_turn`

## Library comments

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

For the compared theorems, the top-level docstrings name every parameter structure, and those of `thm_six`, `prop_turn`, and `thm_arc` refer to `Defs.lean` for the complete list of structure fields.

## Where to start

1. Read `RegistryChallenge.lean` (or `CausticsLiouville/Defs.lean` and `CausticsLiouville/Paper/Statements.lean`) for every definition, typed hypothesis structure, and compared main theorem statement.
2. Read `CLAIM_MAP.tsv` for the row-by-row correspondence between the paper's numbered statements and Lean declarations.
3. Read `CausticsLiouville/Witnesses.lean` for concrete compiled non-vacuous witnesses: the unit sphere `E(I₃)` with a complete compiled `EllipsoidGeodesicSystem` (`unitSphereGeodesicSystem`), a concrete non-umbilic point on the triaxial ellipsoid `diag(1, 2, 3)` (`triaxial_nonumbilic`), and the Remark 4.3 polynomial derivative identity (`remark5_poly_witness`).

## Module organization

All definitions referenced by the compared statements live in `CausticsLiouville/Defs.lean` (copied verbatim into `RegistryChallenge.lean` with no tactics in definitions). The proof library is organized into 13 Lean modules under `CausticsLiouville/`:

- `Defs.lean`: Core definitions and typed hypothesis structures (`SimpleZeroAt`, `IsNthPositiveZero`, `IsOrdinaryCuspParam`, `SatisfiesWeightODE`, `EllipsoidGeodesicSystem`, `LiouvilleSphereData`, `LiouvilleSphere`, `KillingTensorAlong`, `LiouvilleGeodesicSystem`, `LiouvilleMixedGeodesicSystem`, `NormalCoordShorteningInput`, `CutLocusInputs`, `CoordArcLocalInputs`, `LiouvilleGlobalCutSystem`).
- `Witnesses.lean`: Compiled concrete witnesses (`unitSphere_posDef_mem`, `triaxial_posDef`, `triaxial_mem`, `triaxial_nonumbilic`, `unitSphereGeodesicSystem`, `remark5_poly_witness`).
- `Variation.lean`: Section 2 (`lem_variation_wronskian`, `lem_variation_angle`, `lem_variation_weight`, `lem_variation_proof`, `eq_B_of_stationary`, `sign_deriv_at_nth_zero`, `integral_K_y_sq_eq_deriv_sq`, `cusps_of_nonzero_multiplier`, `four_simple_zeros_of_quadForm`).
- `EllipsoidAlgebra.lean`: Section 3.1 ellipsoid tangent compression `L(x) = D - x xᵀ`, adjugate and determinant identities, conservation of the Joachimsthal integral `F`, `B' = x · N`, weight ODE `B K' + 4 B' K = F K_N`, exact angular variation formula, and four-cusp / umbilic count.
- `EllipsoidCurvatureLine.lean`: Section 3.2 eigenbasis sorting, `eq:turn`, principal plane sections, confocal curvature-line identification, Cauchy–Schwarz sign preservation of `N_j`, alternating `(-1)^n` connected-component tangency (`OnMatchingCurvatureLine` with `lam ≠ 0` and strict eigenvalue separation), and `thm_sinclair_proof`.
- `LiouvilleSigns.lean`: Section 4.1 quotient topology (`liouvilleSphere_compact_t2`), even/periodic derivatives, exhaustion of the six critical points by grid points, positive-curvature monotonicity of `X` and `Y`, branch-point germ compatibility (`Y(v) = X(iv)`), Euler–Poisson–Darboux equation `(x - z) k_xz = 2(k_x - k_z)`, and rectangle sign propagation.
- `LiouvilleWeights.lean`: Section 4.2 conservation of `F` for `t ≥ 0`, Wronskian identity, construction of the piecewise integral weight `w_f(x, z)` solving both weight PDEs on the physical rectangle `{(f, x, z) | -C ≤ z ≤ 0 ≤ x ≤ A, z ≤ f ≤ x}`, strict sign of `∫ w_F y² dt`, four ordinary cusps at all orders `n ≥ 1`, branch-point constancy, and `thm_six_conjugate_part`.
- `LiouvilleSwapAndMonotone.lean`: Section 4.3 coordinate swap (`liouvilleData_swap_exists`), strict monotonicity of one coordinate `r = -Y` with `r''(b/2) < 0` without curvature sign assumption (`prop_turn_monotone_r`), and coupled-PDE sign propagation `S = -K_u > 0, T = K_v > 0` (`prop_turn_sign_propagation`).
- `LiouvilleTurnWeights.lean`: Section 4.3 single-turn sign lemma (`single_zero_of_B_on_first_interval`), turning-point-anchored weights on `{X > f}` components, asymmetric boundary limits, and `prop_turn_proof`.
- `CutArcTopology.lean`: Section 4.4 Jordan-curve gap lemma, topological arc homeomorphism `Icc 0 1 ≃ₜ cutLocusOf cut` (`single_cut_arc_of_two_minima`), and branch-point singleton cut locus (`branch_cut_locus_singleton`).
- `CoordArcCore.lean`: Section 4.5 half-period symmetry `v_-(τ) = b - v_+(H - τ)` and equal arrival time (`equal_time_half_period`), shrinking the transverse chart for `∂_θ³ j > 0` and `∂_θ α < 0` (`shrink_chart_convex_anti`), two-moment strict convexity exclusion of interior minimizers (`two_moments_strict_convex`), Bolzano–Weierstrass + real-analytic identity continuation (`generic_cut_arc_on_coord_line`), density of generic sources (`dense_generic_sources`), and closed-subarc passage (`closed_subarc_of_coord_curve`).
- `CoordCutArc.lean`: Section 4.4 normal-coordinate shortening expansion (`shortening_little_o`), `ℓ = T₁` forces local minimum (`cut_eq_conj_forces_min_and_isol`), and final assembly of `thm_six_proof` and `thm_arc_proof`.
- `Paper/Statements.lean`: Public statements `lem_variation`, `thm_sinclair`, `thm_six`, `prop_turn`, and `thm_arc`.

## Typed hypotheses and scope

There are zero custom Lean `axiom` declarations anywhere in the repository; every external fact and geometric setup hypothesis is passed explicitly as a typed parameter or structure field.

### 1. Published and standard mathematical inputs

- **Embedded ellipsoid geodesic geometry (`EllipsoidGeodesicSystem` in `thm_sinclair`):** standard embedded surface geometry on `E(D) ⊂ ℝ³` (unit-speed geodesics, parallel Darboux frame `(V, N, U)`, classical Gaussian curvature `K = det(D⁻¹)/H⁴` and its directional derivative `K_N`, scalar Jacobi and angular-variation ODEs `y'' + K y = 0` and `z'' + K z = -K_N y²`, and existence/smoothness of conjugate times `T_n` via the implicit function theorem). None of Section 3's ellipsoid identities (`F' = 0`, `B' = x · N`, `∂_θ F = 2(By' - B'y)`, `B K' + 4 B' K = F K_N`, cusp count, or curvature-line parity) are assumed; all are proved in Lean.
- **Itoh–Kiyohara (2011) §2 cut-locus properties (`CutLocusInputs` in `thm_six` and `thm_arc`):** `hℓ_per`, `hℓ_cont`, `hℓ_pos`, `hℓ_le_T₁`, and `hunique_min_conj` (continuous `2π`-periodic positive cut time `ℓ ≤ T₁`, with unique minimizers reaching a conjugate point; citing J. Itoh and K. Kiyohara, *Cut loci and conjugate loci on Liouville surfaces*, Manuscripta Math. 136 (2011), 115–141, §2).
- **Standard differential-topological inputs (`CutLocusInputs`, `LiouvilleGlobalCutSystem`):** local inverse theorem at nonconjugate directions (`hnonconj_isolated`, `hconv_fiber_conj`), Jordan curve nonalternation (`hnonalternating`), Jordan curve separation on `S²` (`hcut_ne_embedded_v`, `hcut_ne_embedded_u`), and local unit-tangent-bundle trivializations with jointly continuous cut time (`localTriv`).

### 2. Geometric setup steps from the paper supplied as structure fields

In addition to the standard inputs above, the following geometric constructions from Sections 4.2, 4.4, and 4.5 of the paper are packaged as typed fields rather than constructed from scratch on a manifold library:

- **Smooth Killing tensor across branch points (`KillingTensorAlong`, `hB_diff_t`, `hB_deriv_cont_t`, `hF_branch` in `LiouvilleGeodesicSystem` and `LiouvilleMixedGeodesicSystem`, affecting `thm_six`, `prop_turn`, `thm_arc`):** supplies the smooth extension of `Q` and `B = Q(V, N)` across the four branch points (Section 4.2) and the angular differentiation identity `hF_theta_eq_dQ` (Lemma 2.1 setup), together with continuity of lifted `u` when `F > 0` (`hu_cont_posF`, `hu_cont_joint_posF`).
- **Normal-coordinate frame, Taylor, and broken-geodesic shortcut distance bounds (`NormalCoordShorteningInput` via `CutLocusInputs.normalChart`, affecting `thm_six` and `thm_arc`):** supplies the Section 4.4 normal-coordinate frame estimate `hNV_approx`, the second-order Taylor remainder `hy_taylor` (`O(|φ||Δ| + Δ²)`), unit norm at the origin `hN_unit_zero` with local Euclidean norm bound `hN_bound` (`‖N(φ)‖ ≤ C_N`), fiber coordinate vanishing `hZ_inj_zero`, and the broken-geodesic shortcut distance inequality `hdist_lower` (`Z(φ) · V(φ) ≤ C_dist ‖Z(φ)‖²`). From these inputs, Lean proves the shortening integral expansion `Z(φ) · V(φ) = -J² c φ^{m+2}/((m+1)(m+2)) + o(|φ|^{m+2})` and rules out `m = 1` and `(m = 2, c < 0)`.
- **Cusp nondegeneracy predicate (`IsOrdinaryCuspParam`, affecting `thm_sinclair` and `thm_six`):** checks the second-order algebraic criterion `T' = 0 ∧ DifferentiableAt (deriv T) θ ∧ T'' ≠ 0 ∧ y'(T) ≠ 0` (without requiring `C³` regularity of `T`).
- **Branch-point punctured-sphere covering injectivity (`CutLocusInputs.hbranch_exp_inj`, affecting the branch-point clause of `thm_six`):** supplies injectivity of `exp_p` on the open disk `B(0, T₀)` and avoidance of `q` when `T₁ ≡ T₀` and `γ(T₀, ·) ≡ q` (Section 4.4); from this and `hunique_min_conj`, Lean proves `ℓ ≡ T₀` and `cutLocusOf cut = {q}`.
- **Section 4.5 local ODE/chart/analytic-lift setup (`CoordArcLocalInputs`, affecting `thm_arc`):** supplies the half-period return `(v₀, √(f - Y v₀)) ↦ (b - v₀, -√(f - Y v₀))` of `v_pos` (`hv_half_return`), endpoint injectivity (`hendpoint_inj`), the transverse normal-coordinate chart derivative identities (`h_dj_eq`, `h_dt_eq`, `h_d3j_at`, `h_dα_at`) and equal-time chart/minimizer conditions (`h_chart_at_equal`, `hmin_in_chart`) at `t_half` (which absorb convergence `t_half(f) → T₁(θ₀)` and localization of a minimizer into `[θ₁(f), θ₂(f)]`), and the global real-analytic open-arc coordinate lift `ψ = (ψ_u, ψ_v) : (0, 1) → ℝ × ℝ` with compact interior lifting (`hψ_anal_v`, `hψ_range_dense`, `hψ_lift_pair`). From these inputs, Lean proves half-period symmetry, equal arrival time, shrinking the chart for strict convexity `∂_θ³ j > 0` and monotonicity `∂_θ α < 0`, two-moment exclusion of interior minimizers, Bolzano–Weierstrass + real-analytic identity continuation onto `v = b - v₀`, density of generic sources, and Hausdorff-limit passage to every point `p`.
- **Remark 4.3:** `remark5_poly_witness` verifies the explicit polynomial positivity and third derivative `((λ + 1) A(λ))''' = 6 ε² > 0`; constructing the global ODE solutions `X, Y` from `P(λ)` in Remark 4.3 is outside the formalization.

## Imported Mathlib foundations

The proofs build on standard Mathlib 4 (`v4.37.1`) modules for real analysis, real-analytic functions (`AnalyticOnNhd`, identity theorem on preconnected sets), interval integration and fundamental theorem of calculus, differentiability and derivatives, convexity, matrix positive definiteness and determinants, quotient and compact Hausdorff topology, and finite cardinalities (`Set.ncard`).

## Verification

- **Lean 4 (`v4.37.1`)** checks every proof in `CausticsLiouville` and verifies that `PrintAxioms.lean` and `AUDIT.md` depend only on Lean's three standard axioms.
- **Comparator (`lake comparator --config comparator.json`)** verifies that `RegistrySolution` proves the exact Lean declarations stated in `RegistryChallenge.lean` with no extra axioms.
- **nanoda** (run alongside Comparator with `"enable_nanoda": true`) independently re-checks the exported proof terms outside Lean's own kernel.
