# Kernel axiom audit

Lean reported dependencies for 43 distinct declarations in 18 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `CausticsLiouville.branch_cut_locus_singleton` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.branch_germ_opposite_signs` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.closed_subarc_of_coord_curve` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.cusps_of_nonzero_multiplier` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.cut_eq_conj_forces_min_and_isol` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.dense_generic_sources` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.ell_F_const_and_B_deriv` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.ell_curvature_line_parity` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.ell_cusp_count_and_umbilic` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.ell_det_and_adjugate` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.ell_turn_eq` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.ell_variation_formula` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.ell_weight_ode` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.equal_time_half_period` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.four_simple_zeros_of_quadForm` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.generic_cut_arc_on_coord_line` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.lem_variation` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.lem_variation_angle` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.lem_variation_weight` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.lem_variation_wronskian` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.liouvilleSphere_compact_t2` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.liouville_F_const_and_wronskian` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.pos_curv_XY_monotone` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.pos_curv_k_epd_and_sign_propagation` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.prop_turn` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.prop_turn_for_oriented` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.prop_turn_monotone_r` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.prop_turn_sign_propagation` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.remark5_poly_witness` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.shortening_little_o` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.shrink_chart_convex_anti` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.single_cut_arc_of_two_minima` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.single_zero_of_B_on_first_interval` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.six_grid_points_exhaust_critical` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.thm_arc` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.thm_sinclair` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.thm_six` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.thm_six_conjugate_part` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.triaxial_mem` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.triaxial_nonumbilic` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.triaxial_posDef` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.two_moments_strict_convex` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `CausticsLiouville.unitSphere_posDef_mem` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
