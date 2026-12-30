-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CausticsLiouville.Defs
public import CausticsLiouville.Variation
public import CausticsLiouville.EllipsoidCurvatureLine
public import CausticsLiouville.LiouvilleTurnWeights
public import CausticsLiouville.CoordCutArc

@[expose] public noncomputable section

open Set MeasureTheory Filter Topology

namespace CausticsLiouville

/-!
# Main Statements

Each theorem below corresponds verbatim to a numbered result of
*Higher caustics of ellipsoids and the cut locus conjectures for Liouville spheres*:
- `lem_variation`: Lemma 1 (`lem:variation`), weighted angular variation identity.
- `thm_sinclair`: Theorem 2 (`thm:sinclair`), Sinclair's prediction for higher caustics of ellipsoids.
- `thm_six`: Theorem 3 (`thm:six`), positive-curvature six-critical-points theorem for analytic Liouville spheres.
- `thm_arc`: Theorem 4 (`thm:arc`), coordinate cut arc with either sign of curvature.
- `prop_turn`: Proposition 6 (`prop:turn`), first conjugate times without curvature sign assumption.
-/

/-- **Lemma 1 (`lem:variation`, Weighted Angular Variation Identity).**
Given `T > 0`, a scalar Jacobi solution `y` with `y(0) = 0, y'(0) = 1, y(T) = 0`, an angular
variation `z` solving `z'' + K z = -K_N y^2` with `z(0) = z'(0) = 0` and
`z(T) = -y'(T) T_theta`, a symmetric conserved-tensor covariant derivative `dQ` satisfying the
Killing condition `dQ X X X = 0` with `B = Q(V, N)`, `B' = dQ(V, V, N)`, and
`F_theta = y dQ(N, V, V) + 2 y' Q(N, V)`, and a weight `w` continuous on `[0, T]` and locally
absolutely continuous off a finite set `E` satisfying `B w' + 4 B' w = K_N` a.e. there:
(1) `y'(T)^2 T_theta = -∫_0^T K_N y^3 dt`,
(2) `F_theta = 2 (B(t) y'(t) - B'(t) y(t))` on `[0, T]`, and
(3) `y'(T)^2 T_theta = (3/2) F_theta ∫_0^T w y^2 dt`. -/
theorem lem_variation
    {T T_theta F_theta : ℝ} (hT : 0 < T)
    {y z K K_N B w : ℝ → ℝ} {E : Finset ℝ}
    {Q : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ}
    {dQ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ}
    {V N : ℝ → (Fin 2 → ℝ)}
    (hy0 : y 0 = 0) (hy'0 : deriv y 0 = 1) (hyT : y T = 0)
    (hy_diff : ∀ t ∈ Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hy'_diff : ∀ t ∈ Icc (0 : ℝ) T, DifferentiableAt ℝ (deriv y) t)
    (hy_cont : ContinuousOn (deriv y) (Icc (0 : ℝ) T))
    (hy_ode : ∀ t ∈ Icc (0 : ℝ) T, deriv (deriv y) t + K t * y t = 0)
    (hz0 : z 0 = 0) (hz'0 : deriv z 0 = 0) (hzT : z T = -(deriv y T) * T_theta)
    (hz_diff : ∀ t ∈ Icc (0 : ℝ) T, DifferentiableAt ℝ z t)
    (hz'_diff : ∀ t ∈ Icc (0 : ℝ) T, DifferentiableAt ℝ (deriv z) t)
    (hz_ode : ∀ t ∈ Icc (0 : ℝ) T, deriv (deriv z) t + K t * z t = -(K_N t) * (y t) ^ 2)
    (hKN_int : IntervalIntegrable (fun t => K_N t * (y t) ^ 3) volume 0 T)
    (hB_diff : ∀ t ∈ Icc (0 : ℝ) T, DifferentiableAt ℝ B t)
    (hB'_cont : ContinuousOn (deriv B) (Icc (0 : ℝ) T))
    (hQ_symm : ∀ t ∈ Icc (0 : ℝ) T, ∀ X Y, Q t X Y = Q t Y X)
    (hdQ_lin1 : ∀ t ∈ Icc (0 : ℝ) T, ∀ (a b : ℝ) (X₁ X₂ Y Z : Fin 2 → ℝ),
      dQ t (a • X₁ + b • X₂) Y Z = a * dQ t X₁ Y Z + b * dQ t X₂ Y Z)
    (hdQ_lin2 : ∀ t ∈ Icc (0 : ℝ) T, ∀ (a b : ℝ) (X Y₁ Y₂ Z : Fin 2 → ℝ),
      dQ t X (a • Y₁ + b • Y₂) Z = a * dQ t X Y₁ Z + b * dQ t X Y₂ Z)
    (hdQ_lin3 : ∀ t ∈ Icc (0 : ℝ) T, ∀ (a b : ℝ) (X Y Z₁ Z₂ : Fin 2 → ℝ),
      dQ t X Y (a • Z₁ + b • Z₂) = a * dQ t X Y Z₁ + b * dQ t X Y Z₂)
    (hdQ_symm : ∀ t ∈ Icc (0 : ℝ) T, ∀ X Y Z, dQ t X Y Z = dQ t X Z Y)
    (hdQ_killing : ∀ t ∈ Icc (0 : ℝ) T, ∀ X, dQ t X X X = 0)
    (hB_eq : ∀ t ∈ Icc (0 : ℝ) T, B t = Q t (V t) (N t))
    (hB'_eq : ∀ t ∈ Icc (0 : ℝ) T, deriv B t = dQ t (V t) (V t) (N t))
    (hF_theta_eq : ∀ t ∈ Icc (0 : ℝ) T,
      F_theta = y t * dQ t (N t) (V t) (V t) + 2 * deriv y t * Q t (N t) (V t))
    (hw : SatisfiesWeightODE B K_N w T E) :
    (deriv y T) ^ 2 * T_theta = - ∫ t in (0 : ℝ)..T, K_N t * (y t) ^ 3 ∧
    (∀ t ∈ Icc (0 : ℝ) T, F_theta = 2 * (B t * deriv y t - deriv B t * y t)) ∧
    (deriv y T) ^ 2 * T_theta = (3 / 2 : ℝ) * F_theta * ∫ t in (0 : ℝ)..T, w t * (y t) ^ 2 := by
  exact lem_variation_proof hT hy0 hy'0 hyT hy_diff hy'_diff hy_cont hy_ode
    hz0 hz'0 hzT hz_diff hz'_diff hz_ode hKN_int hB_diff hB'_cont
    hQ_symm hdQ_lin1 hdQ_lin2 hdQ_lin3 hdQ_symm hdQ_killing hB_eq hB'_eq hF_theta_eq hw

/-- **Theorem 2 (`thm:sinclair`, Sinclair's prediction for all caustics on an ellipsoid).**
For any positive definite symmetric `3 × 3` matrix `D`, point `p ∈ E(D) = {x : x · D⁻¹ x = 1}`,
and typed Riemannian geodesic system `sys : EllipsoidGeodesicSystem D p` on `E(D)`, for every `n ≥ 1`:
(1) Exact angular variation identity:
    `T_n'(θ) = (3 F'(θ)) / (2 F(θ) y'(T_n, θ)^2) * ∫_0^{T_n(θ)} K(γ(t, θ)) y(t, θ)^2 dt`,
    and `∫_0^{T_n(θ)} K y^2 dt = ∫_0^{T_n(θ)} (y')^2 dt > 0`.
(2) If `p` is nonumbilic, the set of singular parameters `{θ ∈ [0, 2π) | T_n'(θ) = 0}` has
    exact cardinality `4`, equals the set of the four oriented principal directions at `p`,
    every singular parameter is an ordinary semicubical cusp (`IsOrdinaryCuspParam`), and at
    each cusp the point and tangent lie on and are tangent to the curvature line through
    `(-1)^n p` whose tangent at `(-1)^n p` is parallel to the initial velocity `V(0, θ)`.
(3) If `p` is an umbilic, `T_n` is constant and the `n`-th conjugate locus is a single point. -/
theorem thm_sinclair
    {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.PosDef)
    {p : Fin 3 → ℝ} (hp : p ∈ ellipsoidSet D)
    (sys : EllipsoidGeodesicSystem D p) :
    (∀ n : ℕ, 1 ≤ n → ∀ θ : ℝ,
      0 < ellF D sys θ ∧
      deriv (sys.T n) θ =
        (3 * deriv (ellF D sys) θ) /
          (2 * ellF D sys θ * (deriv (fun s => sys.y s θ) (sys.T n θ)) ^ 2) *
          (∫ t in (0 : ℝ)..(sys.T n θ), ellCurv D (sys.γ t θ) * (sys.y t θ) ^ 2) ∧
      (∫ t in (0 : ℝ)..(sys.T n θ), ellCurv D (sys.γ t θ) * (sys.y t θ) ^ 2) =
        (∫ t in (0 : ℝ)..(sys.T n θ), (deriv (fun s => sys.y s θ) t) ^ 2) ∧
      0 < ∫ t in (0 : ℝ)..(sys.T n θ), ellCurv D (sys.γ t θ) * (sys.y t θ) ^ 2) ∧
    (¬ IsUmbilic D p → ∀ n : ℕ, 1 ≤ n →
      {θ ∈ Ico (0 : ℝ) (2 * Real.pi) | deriv (sys.T n) θ = 0} =
        {θ ∈ Ico (0 : ℝ) (2 * Real.pi) | IsPrincipalDir D p (sys.V 0 θ)} ∧
      {θ ∈ Ico (0 : ℝ) (2 * Real.pi) | deriv (sys.T n) θ = 0}.Finite ∧
      {θ ∈ Ico (0 : ℝ) (2 * Real.pi) | deriv (sys.T n) θ = 0}.ncard = 4 ∧
      (∀ θ ∈ Ico (0 : ℝ) (2 * Real.pi), deriv (sys.T n) θ = 0 →
        IsOrdinaryCuspParam (sys.T n) sys.y θ ∧
        OnMatchingCurvatureLine D p (sys.V 0 θ)
          (sys.γ (sys.T n θ) θ) (sys.V (sys.T n θ) θ) n)) ∧
    (IsUmbilic D p → ∀ n : ℕ, 1 ≤ n →
      (∀ θ₁ θ₂ : ℝ, sys.T n θ₁ = sys.T n θ₂) ∧
      ∃ q : Fin 3 → ℝ, ∀ θ : ℝ, sys.γ (sys.T n θ) θ = q) := by
  exact thm_sinclair_proof hD hp sys

/-- **Theorem 3 (`thm:six`, Positive-curvature six-critical-points theorem for analytic Liouville spheres).**
Given a Sinclair–Tanaka analytic Liouville sphere `D` with positive Gaussian curvature and
exact six critical points of Gaussian curvature, a point `p ∈ LiouvilleSphere D`, a typed
geodesic system `sys : LiouvilleGeodesicSystem D p`, and typed cut-locus inputs
`cut : CutLocusInputs ...` (see `Defs.lean` for the exact supplied hypotheses):
(1) If `p` is not a branch point, then for every `n ≥ 1`, the set of singular parameters
    `{θ ∈ [0, 2π) | T_n'(θ) = 0}` has exact cardinality `4`, equals the four coordinate
    directions (`IsLiouvilleCoordDir`), all four are ordinary semicubical cusps
    (`IsOrdinaryCuspParam`), and the cut locus `cutLocusOf cut` is a single topological arc
    (`Nonempty (Icc 0 1 ≃ₜ cutLocusOf cut)`).
(2) If `p` is a branch point, then for every `n ≥ 1` the `n`-th conjugate locus is a single
    point, and the cut locus `cutLocusOf cut` is a single point. -/
theorem thm_six
    {D : LiouvilleSphereData}
    (hKpos : HasPositiveCurvature D)
    (hSix : HasExactSixCriticalPoints D)
    {p : LiouvilleSphere D}
    (sys : LiouvilleGeodesicSystem D p)
    (cut : CutLocusInputs (LiouvilleSphere D) sys.γ sys.y (fun _ => True) (sys.T 1)) :
    (¬ IsBranchPoint D p →
      (∀ n : ℕ, 1 ≤ n →
        {θ ∈ Ico (0 : ℝ) (2 * Real.pi) | deriv (sys.T n) θ = 0} =
          {θ ∈ Ico (0 : ℝ) (2 * Real.pi) | IsLiouvilleCoordDir θ} ∧
        {θ ∈ Ico (0 : ℝ) (2 * Real.pi) | deriv (sys.T n) θ = 0}.Finite ∧
        {θ ∈ Ico (0 : ℝ) (2 * Real.pi) | deriv (sys.T n) θ = 0}.ncard = 4 ∧
        (∀ θ ∈ Ico (0 : ℝ) (2 * Real.pi), deriv (sys.T n) θ = 0 →
          IsOrdinaryCuspParam (sys.T n) sys.y θ)) ∧
      Nonempty (Icc (0 : ℝ) 1 ≃ₜ cutLocusOf cut)) ∧
    (IsBranchPoint D p →
      (∀ n : ℕ, 1 ≤ n → ∃ q : LiouvilleSphere D, ∀ θ : ℝ, sys.γ (sys.T n θ) θ = q) ∧
      ∃ q : LiouvilleSphere D, cutLocusOf cut = {q}) := by
  exact thm_six_proof hKpos hSix sys cut

/-- **Proposition 6 (`prop:turn`, First conjugate times without a curvature sign assumption).**
Given a Sinclair–Tanaka analytic Liouville sphere `D` with exact six critical points of
Gaussian curvature (with NO sign restriction on curvature), after interchanging the two
coordinates if necessary (`D' = D` or `IsSwappedLiouville D D'`), putting `r(v) = -D'.Y(v)`
and `C = r(D'.b / 2)`:
(1) `r'(v) > 0` on `(0, D'.b / 2)` and `r''(D'.b / 2) < 0` (with `C = max r`).
(2) For any source `(u₀, v₀)` with `0 < r(v₀) < C`, `D'.X(u₀) > 0`, and `D'.X(u₀)` a regular
    value of `D'.X`, and any typed mixed-curvature geodesic system
    `sys : LiouvilleMixedGeodesicSystem D' u₀ v₀` (see `Defs.lean` for supplied hypotheses):
    every critical point `θ` of `T₁` where `T₁` is finite is nondegenerate (`T₁''(θ) ≠ 0`),
    and any local minimum `θ` of `T₁` where `T₁` is finite satisfies `F(θ) = D'.Y(v₀)`
    (so local minima occur only in the two directions with `F = z₀`). -/
theorem prop_turn
    {D : LiouvilleSphereData}
    (hSix : HasExactSixCriticalPoints D) :
    ∃ D' : LiouvilleSphereData,
      (D' = D ∨ IsSwappedLiouville D D') ∧
      (∀ v ∈ Ioo (0 : ℝ) (D'.b / 2), 0 < deriv (fun s => -D'.Y s) v) ∧
      deriv (deriv (fun s => -D'.Y s)) (D'.b / 2) < 0 ∧
      (∀ v : ℝ, -D'.Y v ≤ -D'.Y (D'.b / 2)) ∧
      (∀ (u₀ v₀ : ℝ),
        0 < -D'.Y v₀ → -D'.Y v₀ < -D'.Y (D'.b / 2) →
        0 < D'.X u₀ → (∀ u : ℝ, D'.X u = D'.X u₀ → deriv D'.X u ≠ 0) →
        ∀ (sys : LiouvilleMixedGeodesicSystem D' u₀ v₀),
          (∀ θ : ℝ, sys.T₁_fin θ → deriv sys.T₁ θ = 0 →
            DifferentiableAt ℝ (deriv sys.T₁) θ ∧ deriv (deriv sys.T₁) θ ≠ 0) ∧
          (∀ θ : ℝ, sys.T₁_fin θ → IsLocalMin sys.T₁ θ →
            liouvilleMixedF D' sys θ = D'.Y v₀)) := by
  exact prop_turn_proof hSix

/-- **Theorem 4 (`thm:arc`, Coordinate cut arc with either sign of curvature).**
Given a Sinclair–Tanaka analytic Liouville sphere `D` with exact six critical points of
Gaussian curvature (with NO sign restriction on curvature) and a typed global cut-locus system
`fam : LiouvilleGlobalCutSystem D` (carrying local trivializations of the unit tangent bundle,
generic-source `LiouvilleMixedGeodesicSystem` / `CutLocusInputs` / `CoordArcLocalInputs`, and
Jordan-curve separation on `S²`; see `Defs.lean`), the cut locus of EVERY point
`p : LiouvilleSphere D` is a closed subarc of a coordinate curve, possibly a single point. -/
theorem thm_arc
    {D : LiouvilleSphereData}
    (hSix : HasExactSixCriticalPoints D)
    (fam : LiouvilleGlobalCutSystem D)
    (p : LiouvilleSphere D) :
    IsClosedSubarcOfCoordCurve D (globalCutLocus D fam p) := by
  exact thm_arc_proof hSix fam p

end CausticsLiouville
