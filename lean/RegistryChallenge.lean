-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Homeomorph.Defs

@[expose] public noncomputable section

open Set MeasureTheory Filter Topology

namespace CausticsLiouville

/-!
# Definitions for Higher Caustics of Ellipsoids and Cut Loci of Liouville Spheres

All definitions used by the compared main statements live in this single file.
No tactics appear inside definitions or structure fields.
-/

/-! ## Section 2: Simple zeros, nth conjugate time, and angular variation -/

/-- `t` is a simple zero of a scalar function `y : ℝ → ℝ`. -/
def SimpleZeroAt (y : ℝ → ℝ) (t : ℝ) : Prop :=
  y t = 0 ∧ DifferentiableAt ℝ y t ∧ deriv y t ≠ 0

/-- `T > 0` is the `n`-th positive zero (`n ≥ 1`) of `y`, with all zeros in `(0, T]` simple. -/
def IsNthPositiveZero (y : ℝ → ℝ) (n : ℕ) (T : ℝ) : Prop :=
  1 ≤ n ∧
  0 < T ∧
  SimpleZeroAt y T ∧
  (∀ t ∈ Ioo (0 : ℝ) T, y t = 0 → DifferentiableAt ℝ y t ∧ deriv y t ≠ 0) ∧
  {t ∈ Ioo (0 : ℝ) T | y t = 0}.Finite ∧
  {t ∈ Ioo (0 : ℝ) T | y t = 0}.ncard = n - 1

/-- Algebraic nondegeneracy criterion for a semicubical cusp parameter: `T_n' = 0`,
`T_n'` is differentiable with `T_n'' ≠ 0`, and `y'(T_n) ≠ 0`. Encodes the second-order
nondegeneracy condition (without requiring `C³` regularity of `T_n`). -/
def IsOrdinaryCuspParam (T : ℝ → ℝ) (y : ℝ → ℝ → ℝ) (θ : ℝ) : Prop :=
  deriv T θ = 0 ∧
  DifferentiableAt ℝ (deriv T) θ ∧
  deriv (deriv T) θ ≠ 0 ∧
  deriv (fun t => y t θ) (T θ) ≠ 0

/-- `w` is locally absolutely continuous on `(0, T) \ E` and satisfies the weight ODE
`B w' + 4 B' w = K_N` almost everywhere on every closed subinterval avoiding `E`. -/
def SatisfiesWeightODE (B K_N w : ℝ → ℝ) (T : ℝ) (E : Finset ℝ) : Prop :=
  ContinuousOn w (Icc (0 : ℝ) T) ∧
  ∀ a b : ℝ, 0 < a → a ≤ b → b < T →
    (∀ e ∈ E, e ∉ Icc a b) →
    ∃ w' : ℝ → ℝ,
      IntervalIntegrable w' volume a b ∧
      (∀ x ∈ Icc a b, w x - w a = ∫ t in a..x, w' t) ∧
      (∀ᵐ t ∂(volume.restrict (Ioc a b)),
        B t * w' t + 4 * deriv B t * w t = K_N t)

/-! ## Section 3: Concrete triaxial ellipsoid in ℝ³ -/

/-- Explicit cross product on `Fin 3 → ℝ`. -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0

/-- The ellipsoid `E(D) = {x ∈ ℝ³ : x · D⁻¹ x = 1}` for a positive definite `3 × 3` matrix `D`. -/
def ellipsoidSet (D : Matrix (Fin 3) (Fin 3) ℝ) : Set (Fin 3 → ℝ) :=
  {x | dotProduct x (D⁻¹.mulVec x) = 1}

/-- The support factor `H(x) = ‖D⁻¹ x‖` on `E(D)`. -/
def ellH (D : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (dotProduct (D⁻¹.mulVec x) (D⁻¹.mulVec x))

/-- The outward unit normal `U(x) = (D⁻¹ x) / H(x)` on `E(D)`. -/
def ellU (D : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (ellH D x)⁻¹ • D⁻¹.mulVec x

/-- The tangent-plane operator `L(x) = D - x xᵀ` on `E(D)`. -/
def ellL (D : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  D - Matrix.of (fun i j => x i * x j)

/-- The Gaussian curvature `K(x) = det(D⁻¹) / H(x)⁴` of `E(D)`. -/
def ellCurv (D : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : ℝ :=
  D⁻¹.det / (ellH D x) ^ 4

/-- Directional derivative `dK(Z) = -4 det(D⁻¹) / H(x)⁵ · (D⁻¹ U(x) · Z)` of `ellCurv D`. -/
def ellCurvDirDeriv (D : Matrix (Fin 3) (Fin 3) ℝ) (x Z : Fin 3 → ℝ) : ℝ :=
  -(4 * D⁻¹.det / (ellH D x) ^ 5) * dotProduct (D⁻¹.mulVec (ellU D x)) Z

/-- Positive quarter turn `R_x Z = U(x) × Z` in the tangent plane `T_x E(D)`. -/
def ellQuarterTurn (D : Matrix (Fin 3) (Fin 3) ℝ) (x Z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  cross3 (ellU D x) Z

/-- The conserved quadratic form `Q(Z, W) = R_x Z · L(x) (R_x W)` on `T_x E(D)`. -/
def ellQ (D : Matrix (Fin 3) (Fin 3) ℝ) (x Z W : Fin 3 → ℝ) : ℝ :=
  dotProduct (ellQuarterTurn D x Z) ((ellL D x).mulVec (ellQuarterTurn D x W))

/-- The second fundamental form `II_x(Z, W) = (D⁻¹ Z · W) / H(x)` with positive convention. -/
def ellSecondFund (D : Matrix (Fin 3) (Fin 3) ℝ) (x Z W : Fin 3 → ℝ) : ℝ :=
  dotProduct (D⁻¹.mulVec Z) W / ellH D x

/-- Tangent vector predicate `Z ∈ T_x E(D)`. -/
def IsTangentToEllipsoid (D : Matrix (Fin 3) (Fin 3) ℝ) (x Z : Fin 3 → ℝ) : Prop :=
  dotProduct (ellU D x) Z = 0

/-- `V` is a unit principal direction at `x ∈ E(D)`. -/
def IsPrincipalDir (D : Matrix (Fin 3) (Fin 3) ℝ) (x V : Fin 3 → ℝ) : Prop :=
  IsTangentToEllipsoid D x V ∧
  dotProduct V V = 1 ∧
  ellSecondFund D x V (ellQuarterTurn D x V) = 0

/-- `p ∈ E(D)` is an umbilic point: `II_p` is a scalar multiple of the induced metric on `T_p E(D)`. -/
def IsUmbilic (D : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → ℝ) : Prop :=
  ∃ c : ℝ, ∀ Z W, IsTangentToEllipsoid D p Z → IsTangentToEllipsoid D p W →
    ellSecondFund D p Z W = c * dotProduct Z W

/-- The confocal curvature line `{x ∈ E(D) : x · (D - λ I)⁻¹ x = 1}`. -/
def confocalCurve (D : Matrix (Fin 3) (Fin 3) ℝ) (lam : ℝ) : Set (Fin 3 → ℝ) :=
  {x ∈ ellipsoidSet D |
    dotProduct x ((D - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹.mulVec x) = 1}

/-- The principal plane section `{x ∈ E(D) : x · N₀ = 0}`. -/
def planeSectionCurve (D : Matrix (Fin 3) (Fin 3) ℝ) (N₀ : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {x ∈ ellipsoidSet D | dotProduct x N₀ = 0}

/-- `q` with unit tangent `Vq` lies on the curvature line through `(-1)^n p` whose tangent at
`(-1)^n p` is parallel to `V₀`, and `Vq` is tangent to that curvature line.
Covers both the principal plane-section case (`B'(0) = 0`) and the confocal curvature-line
case (`B'(0) ≠ 0`, same connected component distinguished by the extreme eigenvector `e_j`). -/
def OnMatchingCurvatureLine (D : Matrix (Fin 3) (Fin 3) ℝ)
    (p V₀ q Vq : Fin 3 → ℝ) (n : ℕ) : Prop :=
  (∃ N₀ : Fin 3 → ℝ,
    dotProduct N₀ N₀ = 1 ∧
    (∃ μ : ℝ, D.mulVec N₀ = μ • N₀) ∧
    p ∈ planeSectionCurve D N₀ ∧
    ((-1 : ℝ) ^ n • p) ∈ planeSectionCurve D N₀ ∧
    q ∈ planeSectionCurve D N₀ ∧
    dotProduct V₀ N₀ = 0 ∧
    dotProduct Vq N₀ = 0) ∨
  (∃ (lam : ℝ) (e_j : Fin 3 → ℝ) (d_j : ℝ),
    lam ≠ 0 ∧
    (D - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det ≠ 0 ∧
    dotProduct e_j e_j = 1 ∧
    D.mulVec e_j = d_j • e_j ∧
    ((lam < d_j ∧ ∀ v : Fin 3 → ℝ, dotProduct v v = 1 → dotProduct v e_j = 0 →
        dotProduct v (D.mulVec v) < lam) ∨
     (d_j < lam ∧ ∀ v : Fin 3 → ℝ, dotProduct v v = 1 → dotProduct v e_j = 0 →
        lam < dotProduct v (D.mulVec v))) ∧
    ((-1 : ℝ) ^ n • p) ∈ confocalCurve D lam ∧
    q ∈ confocalCurve D lam ∧
    0 < dotProduct q e_j * dotProduct (((-1 : ℝ) ^ n) • p) e_j ∧
    dotProduct V₀ ((D - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹.mulVec (((-1 : ℝ) ^ n) • p)) = 0 ∧
    dotProduct Vq ((D - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹.mulVec q) = 0)

/-- Standard Riemannian geodesic family from `p ∈ E(D)` on the embedded ellipsoid `E(D) ⊂ ℝ³`.
Encodes only textbook surface geometry (unit-speed geodesics, parallel Darboux frame,
scalar Jacobi & angular variation ODEs, and smooth conjugate times via IFT).
None of the paper's ellipsoid identities (`F' = 0`, `B' = x·N`, `B K' + 4 B' K = F K_N`,
`∂_θ F = 2(By' - B'y)`, etc.) are assumed here; all are proved in Lean. -/
structure EllipsoidGeodesicSystem (D : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → ℝ) where
  e₁ : Fin 3 → ℝ
  e₂ : Fin 3 → ℝ
  he₁_tan : IsTangentToEllipsoid D p e₁
  he₂_tan : IsTangentToEllipsoid D p e₂
  he₁_unit : dotProduct e₁ e₁ = 1
  he₂_unit : dotProduct e₂ e₂ = 1
  he₁₂_orth : dotProduct e₁ e₂ = 0
  he₂_rot : e₂ = ellQuarterTurn D p e₁
  γ : ℝ → ℝ → (Fin 3 → ℝ)
  V : ℝ → ℝ → (Fin 3 → ℝ)
  N : ℝ → ℝ → (Fin 3 → ℝ)
  y : ℝ → ℝ → ℝ
  T : ℕ → ℝ → ℝ
  hγ_mem : ∀ t θ, γ t θ ∈ ellipsoidSet D
  hγ_zero : ∀ θ, γ 0 θ = p
  hV_zero : ∀ θ, V 0 θ = Real.cos θ • e₁ + Real.sin θ • e₂
  hN_zero : ∀ θ, N 0 θ = -(Real.sin θ) • e₁ + Real.cos θ • e₂
  hγ_per : ∀ t θ, γ t (θ + 2 * Real.pi) = γ t θ
  hV_per : ∀ t θ, V t (θ + 2 * Real.pi) = V t θ
  hN_per : ∀ t θ, N t (θ + 2 * Real.pi) = N t θ
  hy_per : ∀ t θ, y t (θ + 2 * Real.pi) = y t θ
  hT_per : ∀ n θ, T n (θ + 2 * Real.pi) = T n θ
  hV_tan : ∀ t θ, IsTangentToEllipsoid D (γ t θ) (V t θ)
  hN_tan : ∀ t θ, IsTangentToEllipsoid D (γ t θ) (N t θ)
  hV_unit : ∀ t θ, dotProduct (V t θ) (V t θ) = 1
  hN_unit : ∀ t θ, dotProduct (N t θ) (N t θ) = 1
  hVN_orth : ∀ t θ, dotProduct (V t θ) (N t θ) = 0
  hN_rot : ∀ t θ, N t θ = ellQuarterTurn D (γ t θ) (V t θ)
  -- Geodesic & parallel-frame ODEs in ambient ℝ³
  hγ_deriv_t : ∀ t θ, HasDerivAt (fun s => γ s θ) (V t θ) t
  hV_deriv_t : ∀ t θ, ∃ κ : ℝ, HasDerivAt (fun s => V s θ) (κ • ellU D (γ t θ)) t
  hN_deriv_t : ∀ t θ, ∃ τ : ℝ, HasDerivAt (fun s => N s θ) (τ • ellU D (γ t θ)) t
  hV_cont_t : ∀ θ, Continuous (fun t => V t θ)
  hN_cont_t : ∀ θ, Continuous (fun t => N t θ)
  -- Scalar Jacobi equation & angular variation equations
  hy_zero : ∀ θ, y 0 θ = 0
  hy_deriv_zero : ∀ θ, deriv (fun s => y s θ) 0 = 1
  hy_diff_t : ∀ t θ, DifferentiableAt ℝ (fun s => y s θ) t
  hy_deriv_diff_t : ∀ t θ, DifferentiableAt ℝ (fun s => deriv (fun u => y u θ) s) t
  hy_jacobi : ∀ t θ,
    deriv (fun s => deriv (fun u => y u θ) s) t + ellCurv D (γ t θ) * y t θ = 0
  hγ_deriv_θ : ∀ t θ, HasDerivAt (fun φ => γ t φ) (y t θ • N t θ) θ
  hN_deriv_θ : ∀ t θ, ∃ c : ℝ,
    HasDerivAt (fun φ => N t φ)
      (-(deriv (fun s => y s θ) t) • V t θ + c • ellU D (γ t θ)) θ
  -- Variation z(t, θ) = ∂_θ y(t, θ) solves z'' + K z = -K_N y^2
  hz_zero : ∀ θ, deriv (fun φ => y 0 φ) θ = 0
  hz_deriv_zero : ∀ θ, deriv (fun s => deriv (fun φ => y s φ) θ) 0 = 0
  hz_diff_t : ∀ t θ, DifferentiableAt ℝ (fun s => deriv (fun φ => y s φ) θ) t
  hz_deriv_diff_t : ∀ t θ,
    DifferentiableAt ℝ (fun s => deriv (fun u => deriv (fun φ => y u φ) θ) s) t
  hz_ode : ∀ t θ,
    deriv (fun s => deriv (fun u => deriv (fun φ => y u φ) θ) s) t +
      ellCurv D (γ t θ) * deriv (fun φ => y t φ) θ =
    -(ellCurvDirDeriv D (γ t θ) (N t θ)) * (y t θ) ^ 2
  hKN_cont_t : ∀ θ, Continuous (fun t => ellCurvDirDeriv D (γ t θ) (N t θ))
  -- Conjugate times T_n(θ) for n ≥ 1 (existence also follows from Sturm comparison)
  hT_nth : ∀ n, 1 ≤ n → ∀ θ, IsNthPositiveZero (fun s => y s θ) n (T n θ)
  hT_diff : ∀ n, 1 ≤ n → ∀ θ, DifferentiableAt ℝ (T n) θ
  hT_ift : ∀ n, 1 ≤ n → ∀ θ,
    deriv (fun φ => y (T n θ) φ) θ =
      -(deriv (fun s => y s θ) (T n θ)) * deriv (T n) θ
  hy_cont_joint : Continuous (fun q : ℝ × ℝ => y q.1 q.2)
  hy_deriv_cont_joint : Continuous (fun q : ℝ × ℝ => deriv (fun s => y s q.2) q.1)
  hγ_cont_joint : Continuous (fun q : ℝ × ℝ => γ q.1 q.2)
  hT_cont : ∀ n, 1 ≤ n → Continuous (T n)

/-- The Joachimsthal integral `F(θ) = N(0, θ) · L(p) N(0, θ)` along the geodesic family. -/
def ellF (D : Matrix (Fin 3) (Fin 3) ℝ) {p : Fin 3 → ℝ}
    (sys : EllipsoidGeodesicSystem D p) (θ : ℝ) : ℝ :=
  dotProduct (sys.N 0 θ) ((ellL D p).mulVec (sys.N 0 θ))

/-- The mixed coefficient `B(t, θ) = -V(t, θ) · L(γ(t, θ)) N(t, θ)` along the geodesic family. -/
def ellB (D : Matrix (Fin 3) (Fin 3) ℝ) {p : Fin 3 → ℝ}
    (sys : EllipsoidGeodesicSystem D p) (t θ : ℝ) : ℝ :=
  -(dotProduct (sys.V t θ) ((ellL D (sys.γ t θ)).mulVec (sys.N t θ)))

/-! ## Section 4: Concrete Sinclair–Tanaka analytic Liouville sphere -/

/-- The Sinclair–Tanaka model of a real-analytic Liouville sphere:
even real-analytic periodic functions `X, Y` of periods `a, b > 0`, with `X > 0` off `aℤ`,
`-Y > 0` off `bℤ`, quadratic vanishing at multiples of periods, and analytic germ compatibility
`Y(v) = X(iv)` at zero. -/
structure LiouvilleSphereData where
  a : ℝ
  b : ℝ
  ha : 0 < a
  hb : 0 < b
  X : ℝ → ℝ
  Y : ℝ → ℝ
  hX_anal : AnalyticOnNhd ℝ X univ
  hY_anal : AnalyticOnNhd ℝ Y univ
  hX_even : ∀ u, X (-u) = X u
  hY_even : ∀ v, Y (-v) = Y v
  hX_per : ∀ u, X (u + a) = X u
  hY_per : ∀ v, Y (v + b) = Y v
  hX_zero : X 0 = 0
  hY_zero : Y 0 = 0
  hX_pos : ∀ u, (∀ k : ℤ, u ≠ k * a) → 0 < X u
  hY_neg : ∀ v, (∀ k : ℤ, v ≠ k * b) → Y v < 0
  hX_quad : 0 < deriv (deriv X) 0
  hY_quad : deriv (deriv Y) 0 < 0
  germRadius : ℝ
  hR_pos : 0 < germRadius
  germCoeff : ℕ → ℝ
  hX_series : ∀ u, |u| < germRadius → HasSum (fun k => germCoeff k * u ^ (2 * k)) (X u)
  hY_series : ∀ v, |v| < germRadius →
    HasSum (fun k => (-1 : ℝ) ^ k * germCoeff k * v ^ (2 * k)) (Y v)

/-- `D'` is the coordinate-swapped version `(a', b', X', Y') = (b, a, -Y, -X)` of `D`. -/
def IsSwappedLiouville (D D' : LiouvilleSphereData) : Prop :=
  D'.a = D.b ∧ D'.b = D.a ∧ D'.X = (fun u => -D.Y u) ∧ D'.Y = (fun v => -D.X v)

/-- Torus-modulo-involution equivalence relation `(u, v) ~ (±u + 2 m a, ±v + 2 n b)`. -/
def liouvilleRel (a b : ℝ) (p₁ p₂ : ℝ × ℝ) : Prop :=
  ∃ (s : ℤ) (m n : ℤ), (s = 1 ∨ s = -1) ∧
    p₂.1 = (s : ℝ) * p₁.1 + 2 * (m : ℝ) * a ∧
    p₂.2 = (s : ℝ) * p₁.2 + 2 * (n : ℝ) * b

/-- The quotient sphere `S = (ℝ / 2aℤ × ℝ / 2bℤ) / ((u,v) ~ (-u,-v))`. -/
def LiouvilleSphere (D : LiouvilleSphereData) : Type :=
  Quot (liouvilleRel D.a D.b)

/-- Quotient topology on `LiouvilleSphere D`. -/
instance instTopologicalSpaceLiouvilleSphere (D : LiouvilleSphereData) :
    TopologicalSpace (LiouvilleSphere D) :=
  instTopologicalSpaceQuot

/-- Canonical projection `π : ℝ × ℝ → LiouvilleSphere D`. -/
def liouvilleProj (D : LiouvilleSphereData) (uv : ℝ × ℝ) : LiouvilleSphere D :=
  Quot.mk (liouvilleRel D.a D.b) uv

/-- The four branch points `(0,0), (a,0), (0,b), (a,b) mod (2a, 2b)`. -/
def IsBranchPoint (D : LiouvilleSphereData) (p : LiouvilleSphere D) : Prop :=
  ∃ u v : ℝ, liouvilleProj D (u, v) = p ∧ (∃ m : ℤ, u = m * D.a) ∧ (∃ n : ℤ, v = n * D.b)

/-- A coordinate curve on `LiouvilleSphere D`: image of a constant-`u` or constant-`v` line. -/
def IsCoordCurve (D : LiouvilleSphereData) (S : Set (LiouvilleSphere D)) : Prop :=
  (∃ u₀ : ℝ, S = {p | ∃ v : ℝ, liouvilleProj D (u₀, v) = p}) ∨
  (∃ v₀ : ℝ, S = {p | ∃ u : ℝ, liouvilleProj D (u, v₀) = p})

/-- Conformal Gaussian curvature off the branch points:
`K(u, v) = (X'^2 + Y'^2) / (2 d^3) - (X'' - Y'') / (2 d^2)`, `d = X(u) - Y(v)`. -/
def liouvilleCurvRaw (D : LiouvilleSphereData) (u v : ℝ) : ℝ :=
  ((deriv D.X u) ^ 2 + (deriv D.Y v) ^ 2) / (2 * (D.X u - D.Y v) ^ 3) -
  (deriv (deriv D.X) u - deriv (deriv D.Y) v) / (2 * (D.X u - D.Y v) ^ 2)

/-- Limit value of Gaussian curvature at a branch point `(0, 0)` (and all 4 branch points,
by periodicity of `X, Y`), computed as `lim_{u → 0} K(u, 0)`. -/
def liouvilleBranchCurv (D : LiouvilleSphereData) : ℝ :=
  limUnder (𝓝[≠] (0 : ℝ)) (fun u => liouvilleCurvRaw D u 0)

/-- The linear term coefficient `∂_ξ K(0, 0) = lim_{u → 0} (K(u, 0) - K(0, 0)) / u^2`
in the squared chart `ζ = (u + i v)^2 = (u^2 - v^2) + i(2uv)` at a branch point. -/
def liouvilleBranchLinearCoeff (D : LiouvilleSphereData) : ℝ :=
  limUnder (𝓝[≠] (0 : ℝ))
    (fun u => (liouvilleCurvRaw D u 0 - liouvilleBranchCurv D) / u ^ 2)

/-- Critical point of Gaussian curvature on `LiouvilleSphere D`:
off branch points, `K_u = K_v = 0`; at a branch point, the linear term in the squared chart
`(u + i v)^2` vanishes (`∂_ξ K = 0`, while `∂_η K = 0` automatically by evenness). -/
def IsCriticalPointK (D : LiouvilleSphereData) (p : LiouvilleSphere D) : Prop :=
  (IsBranchPoint D p ∧ liouvilleBranchLinearCoeff D = 0) ∨
  (¬ IsBranchPoint D p ∧
    ∃ u v : ℝ, liouvilleProj D (u, v) = p ∧
      deriv (fun u' => liouvilleCurvRaw D u' v) u = 0 ∧
      deriv (fun v' => liouvilleCurvRaw D u v') v = 0)

/-- Exact six-critical-points condition of Sinclair and Tanaka on `LiouvilleSphere D`. -/
def HasExactSixCriticalPoints (D : LiouvilleSphereData) : Prop :=
  {p : LiouvilleSphere D | IsCriticalPointK D p}.Finite ∧
  {p : LiouvilleSphere D | IsCriticalPointK D p}.ncard = 6

/-- Positive Gaussian curvature everywhere on `LiouvilleSphere D` (including branch points). -/
def HasPositiveCurvature (D : LiouvilleSphereData) : Prop :=
  0 < liouvilleBranchCurv D ∧
  ∀ u v : ℝ, ¬ IsBranchPoint D (liouvilleProj D (u, v)) → 0 < liouvilleCurvRaw D u v

/-- A closed subarc of a coordinate curve, allowing a single point. -/
def IsClosedSubarcOfCoordCurve (D : LiouvilleSphereData) (C : Set (LiouvilleSphere D)) : Prop :=
  ∃ S : Set (LiouvilleSphere D),
    IsCoordCurve D S ∧
    C ⊆ S ∧
    IsClosed C ∧
    ((∃ q, C = {q}) ∨ Nonempty (Icc (0 : ℝ) 1 ≃ₜ C))

/-- The four coordinate launch directions at a non-branch point: `θ ∈ {0, π/2, π, 3π/2} mod 2π`
(equivalently `sin (2 θ) = 0`, where `pu 0 θ = 0` or `pv 0 θ = 0`). -/
def IsLiouvilleCoordDir (θ : ℝ) : Prop :=
  Real.sin (2 * θ) = 0

/-- Typed Killing symmetric 2-tensor `Q` and its covariant derivative `dQ` in an orthonormal
frame `(V, N)` along a geodesic family (`dQ X X X = 0`), supplied as inputs (including
smoothness across branch points from Section 4.2 and the angular differentiation identity
`hF_theta_eq_dQ` from the setup of Lemma 1) to derive `F_theta = 2 (B y' - B' y)`. -/
structure KillingTensorAlong (B y : ℝ → ℝ → ℝ) (F : ℝ → ℝ) where
  Q_frame : ℝ → ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ
  dQ_frame : ℝ → ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ
  V_frame : ℝ → ℝ → (Fin 2 → ℝ)
  N_frame : ℝ → ℝ → (Fin 2 → ℝ)
  hQ_symm : ∀ t θ X Y, Q_frame t θ X Y = Q_frame t θ Y X
  hdQ_lin1 : ∀ t θ (a b : ℝ) (X₁ X₂ Y Z : Fin 2 → ℝ),
    dQ_frame t θ (a • X₁ + b • X₂) Y Z = a * dQ_frame t θ X₁ Y Z + b * dQ_frame t θ X₂ Y Z
  hdQ_lin2 : ∀ t θ (a b : ℝ) (X Y₁ Y₂ Z : Fin 2 → ℝ),
    dQ_frame t θ X (a • Y₁ + b • Y₂) Z = a * dQ_frame t θ X Y₁ Z + b * dQ_frame t θ X Y₂ Z
  hdQ_lin3 : ∀ t θ (a b : ℝ) (X Y Z₁ Z₂ : Fin 2 → ℝ),
    dQ_frame t θ X Y (a • Z₁ + b • Z₂) = a * dQ_frame t θ X Y Z₁ + b * dQ_frame t θ X Y Z₂
  hdQ_symm : ∀ t θ X Y Z, dQ_frame t θ X Y Z = dQ_frame t θ X Z Y
  hdQ_killing : ∀ t θ X, dQ_frame t θ X X X = 0
  hB_eq_Q : ∀ t θ, B t θ = Q_frame t θ (V_frame t θ) (N_frame t θ)
  hB'_eq_dQ : ∀ t θ, deriv (fun s => B s θ) t = dQ_frame t θ (V_frame t θ) (V_frame t θ) (N_frame t θ)
  hF_theta_eq_dQ : ∀ t θ,
    deriv F θ = y t θ * dQ_frame t θ (N_frame t θ) (V_frame t θ) (V_frame t θ) +
      2 * deriv (fun s => y s θ) t * Q_frame t θ (N_frame t θ) (V_frame t θ)

/-- Typed geodesic system from `p` on `LiouvilleSphere D` in positive curvature (for Theorem 3).
Supplied inputs: geodesic ODEs for `g = (X(u)-Y(v))(du^2+dv^2)` off branch points, smooth Killing
tensor `killing : KillingTensorAlong` and smooth `B` (`hB_diff_t`, `hB_deriv_cont_t`) across
branch points, `hF_branch` (`F = 0` at branch points), Jacobi & angular variation ODEs, smooth
conjugate times `T`, finite branch/corner hits, and constant-endpoint property when `y(T₀, ·) = 0`.
Does NOT assume a globally continuous lift `(u, v, pu, pv)` across the 2-to-1 branch cover
(only quotient-invariant coordinates `X(u), Y(v)` and `γ` are globally continuous).
From these inputs, Lean proves conservation of `F` (`t ≥ 0`), `eq:wronskian`, `eq:angle`,
curvature PDE & sign propagation, `w_f` construction & weight PDEs, `B w_F' + 4 B' w_F = K_N`,
exact 4 ordinary cusps at non-branch points, and branch-point constancy of `T_n`. -/
structure LiouvilleGeodesicSystem (D : LiouvilleSphereData) (p : LiouvilleSphere D) where
  γ : ℝ → ℝ → LiouvilleSphere D
  u : ℝ → ℝ → ℝ
  v : ℝ → ℝ → ℝ
  pu : ℝ → ℝ → ℝ
  pv : ℝ → ℝ → ℝ
  y : ℝ → ℝ → ℝ
  T : ℕ → ℝ → ℝ
  KN : ℝ → ℝ → ℝ
  B : ℝ → ℝ → ℝ
  killing : KillingTensorAlong B y (fun φ => D.X (u 0 φ) - (pu 0 φ) ^ 2)
  hγ_zero : ∀ θ, γ 0 θ = p
  hγ_lift : ∀ t θ, γ t θ = liouvilleProj D (u t θ, v t θ)
  hγ_per : ∀ t θ, γ t (θ + 2 * Real.pi) = γ t θ
  hy_per : ∀ t θ, y t (θ + 2 * Real.pi) = y t θ
  hT_per : ∀ n θ, T n (θ + 2 * Real.pi) = T n θ
  hinit_nonbranch : ¬ IsBranchPoint D p →
    ∀ θ, pu 0 θ = Real.sqrt (D.X (u 0 0) - D.Y (v 0 0)) * Real.cos θ ∧
         pv 0 θ = Real.sqrt (D.X (u 0 0) - D.Y (v 0 0)) * Real.sin θ ∧
         u 0 θ = u 0 0 ∧ v 0 θ = v 0 0
  hspeed : ∀ t θ, ¬ IsBranchPoint D (γ t θ) →
    (pu t θ) ^ 2 + (pv t θ) ^ 2 = D.X (u t θ) - D.Y (v t θ)
  hu_deriv : ∀ t θ, ¬ IsBranchPoint D (γ t θ) →
    HasDerivAt (fun s => u s θ) (pu t θ / (D.X (u t θ) - D.Y (v t θ))) t
  hv_deriv : ∀ t θ, ¬ IsBranchPoint D (γ t θ) →
    HasDerivAt (fun s => v s θ) (pv t θ / (D.X (u t θ) - D.Y (v t θ))) t
  hpu_deriv : ∀ t θ, ¬ IsBranchPoint D (γ t θ) →
    HasDerivAt (fun s => pu s θ) (deriv D.X (u t θ) / (2 * (D.X (u t θ) - D.Y (v t θ)))) t
  hpv_deriv : ∀ t θ, ¬ IsBranchPoint D (γ t θ) →
    HasDerivAt (fun s => pv s θ) (-(deriv D.Y (v t θ)) / (2 * (D.X (u t θ) - D.Y (v t θ)))) t
  hB_def : ∀ t θ, ¬ IsBranchPoint D (γ t θ) → B t θ = pu t θ * pv t θ
  hF_cont_t : ∀ θ, Continuous (fun t => D.X (u t θ) - (pu t θ) ^ 2)
  hF_branch : IsBranchPoint D p → ∀ θ, D.X (u 0 θ) - (pu 0 θ) ^ 2 = 0
  hB_diff_t : ∀ t θ, DifferentiableAt ℝ (fun s => B s θ) t
  hB_deriv_cont_t : ∀ θ, Continuous (fun t => deriv (fun s => B s θ) t)
  hKN_def : ∀ t θ, ¬ IsBranchPoint D (γ t θ) →
    KN t θ =
      deriv (fun u' => liouvilleCurvRaw D u' (v t θ)) (u t θ) *
        (-(pv t θ) / (D.X (u t θ) - D.Y (v t θ))) +
      deriv (fun v' => liouvilleCurvRaw D (u t θ) v') (v t θ) *
        (pu t θ / (D.X (u t θ) - D.Y (v t θ)))
  hKN_cont_t : ∀ θ, Continuous (fun t => KN t θ)
  hy_zero : ∀ θ, y 0 θ = 0
  hy_deriv_zero : ∀ θ, deriv (fun s => y s θ) 0 = 1
  hy_diff_t : ∀ t θ, DifferentiableAt ℝ (fun s => y s θ) t
  hy_deriv_diff_t : ∀ t θ, DifferentiableAt ℝ (fun s => deriv (fun s' => y s' θ) s) t
  hy_jacobi : ∀ t θ, ¬ IsBranchPoint D (γ t θ) →
    deriv (fun s => deriv (fun s' => y s' θ) s) t +
      liouvilleCurvRaw D (u t θ) (v t θ) * y t θ = 0
  hy_jacobi_branch : ∀ t θ, IsBranchPoint D (γ t θ) →
    deriv (fun s => deriv (fun s' => y s' θ) s) t +
      liouvilleBranchCurv D * y t θ = 0
  hz_zero : ∀ θ, deriv (fun φ => y 0 φ) θ = 0
  hz_deriv_zero : ∀ θ, deriv (fun s => deriv (fun φ => y s φ) θ) 0 = 0
  hz_diff_t : ∀ t θ, DifferentiableAt ℝ (fun s => deriv (fun φ => y s φ) θ) t
  hz_deriv_diff_t : ∀ t θ,
    DifferentiableAt ℝ (fun s => deriv (fun s' => deriv (fun φ => y s' φ) θ) s) t
  hz_ode : ∀ t θ, ¬ IsBranchPoint D (γ t θ) →
    deriv (fun s => deriv (fun s' => deriv (fun φ => y s' φ) θ) s) t +
      liouvilleCurvRaw D (u t θ) (v t θ) * deriv (fun φ => y t φ) θ =
    -(KN t θ) * (y t θ) ^ 2
  hz_ode_branch : ∀ t θ, IsBranchPoint D (γ t θ) →
    deriv (fun s => deriv (fun s' => deriv (fun φ => y s' φ) θ) s) t +
      liouvilleBranchCurv D * deriv (fun φ => y t φ) θ =
    -(KN t θ) * (y t θ) ^ 2
  hT_nth : ∀ n, 1 ≤ n → ∀ θ, IsNthPositiveZero (fun s => y s θ) n (T n θ)
  hT_diff : ∀ n, 1 ≤ n → ∀ θ, DifferentiableAt ℝ (T n) θ
  hT_ift : ∀ n, 1 ≤ n → ∀ θ,
    deriv (fun φ => y (T n θ) φ) θ =
      -(deriv (fun s => y s θ) (T n θ)) * deriv (T n) θ
  hT_cont : ∀ n, 1 ≤ n → Continuous (T n)
  hγ_cont : Continuous (fun q : ℝ × ℝ => γ q.1 q.2)
  hx_cont : Continuous (fun q : ℝ × ℝ => D.X (u q.1 q.2))
  hz_cont : Continuous (fun q : ℝ × ℝ => D.Y (v q.1 q.2))
  hy_cont : Continuous (fun q : ℝ × ℝ => y q.1 q.2)
  hy_deriv_cont : Continuous (fun q : ℝ × ℝ => deriv (fun s => y s q.2) q.1)
  hfin_hits : ∀ θ (Tmax : ℝ), 0 < Tmax →
    ∃ E : Finset ℝ, ∀ t ∈ Icc (0 : ℝ) Tmax,
      (IsBranchPoint D (γ t θ) ∨
        ((∃ m : ℤ, u t θ = m * (D.a / 2)) ∧ (∃ n : ℤ, v t θ = n * (D.b / 2)))) →
      t ∈ E
  hconst_of_y_zero : ∀ T₀ : ℝ, (∀ θ, y T₀ θ = 0) → ∀ θ₁ θ₂, γ T₀ θ₁ = γ T₀ θ₂

/-- The Liouville first integral `F(θ) = X(u(0, θ)) - p_u(0, θ)^2`. -/
def liouvilleF (D : LiouvilleSphereData) {p : LiouvilleSphere D}
    (sys : LiouvilleGeodesicSystem D p) (θ : ℝ) : ℝ :=
  D.X (sys.u 0 θ) - (sys.pu 0 θ) ^ 2

/-- Typed geodesic system for `prop:turn` and `thm:arc` WITHOUT curvature sign assumption (so the
first conjugate time `T₁(θ)` may be finite only on an open subset `T₁_fin` of directions).
Supplied inputs: geodesic ODEs off branch points, smooth Killing tensor `killing` and smooth `B`
(`hB_diff_t`, `hB_deriv_cont_t`) across branch points, Jacobi & angular variation ODEs, open domain
and smooth IFT relation for `T₁`, continuous lifted `u` when `F > 0` (`hu_cont_posF`,
`hu_cont_joint_posF`), and finite branch/corner hits. -/
structure LiouvilleMixedGeodesicSystem (D : LiouvilleSphereData) (u₀ v₀ : ℝ) where
  γ : ℝ → ℝ → LiouvilleSphere D
  u : ℝ → ℝ → ℝ
  v : ℝ → ℝ → ℝ
  pu : ℝ → ℝ → ℝ
  pv : ℝ → ℝ → ℝ
  y : ℝ → ℝ → ℝ
  KN : ℝ → ℝ → ℝ
  B : ℝ → ℝ → ℝ
  killing : KillingTensorAlong B y (fun φ => D.X (u 0 φ) - (pu 0 φ) ^ 2)
  T₁_fin : ℝ → Prop
  T₁ : ℝ → ℝ
  hγ_zero : ∀ θ, γ 0 θ = liouvilleProj D (u₀, v₀)
  hγ_lift : ∀ t θ, γ t θ = liouvilleProj D (u t θ, v t θ)
  hγ_per : ∀ t θ, γ t (θ + 2 * Real.pi) = γ t θ
  hy_per : ∀ t θ, y t (θ + 2 * Real.pi) = y t θ
  hT₁_fin_per : ∀ θ, T₁_fin (θ + 2 * Real.pi) ↔ T₁_fin θ
  hT₁_per : ∀ θ, T₁ (θ + 2 * Real.pi) = T₁ θ
  hinit : ∀ θ, u 0 θ = u₀ ∧ v 0 θ = v₀ ∧
    pu 0 θ = Real.sqrt (D.X u₀ - D.Y v₀) * Real.cos θ ∧
    pv 0 θ = Real.sqrt (D.X u₀ - D.Y v₀) * Real.sin θ
  hspeed : ∀ t θ, ¬ IsBranchPoint D (γ t θ) →
    (pu t θ) ^ 2 + (pv t θ) ^ 2 = D.X (u t θ) - D.Y (v t θ)
  hu_deriv : ∀ t θ, ¬ IsBranchPoint D (γ t θ) →
    HasDerivAt (fun s => u s θ) (pu t θ / (D.X (u t θ) - D.Y (v t θ))) t
  hv_deriv : ∀ t θ, ¬ IsBranchPoint D (γ t θ) →
    HasDerivAt (fun s => v s θ) (pv t θ / (D.X (u t θ) - D.Y (v t θ))) t
  hpu_deriv : ∀ t θ, ¬ IsBranchPoint D (γ t θ) →
    HasDerivAt (fun s => pu s θ) (deriv D.X (u t θ) / (2 * (D.X (u t θ) - D.Y (v t θ)))) t
  hpv_deriv : ∀ t θ, ¬ IsBranchPoint D (γ t θ) →
    HasDerivAt (fun s => pv s θ) (-(deriv D.Y (v t θ)) / (2 * (D.X (u t θ) - D.Y (v t θ)))) t
  hB_def : ∀ t θ, ¬ IsBranchPoint D (γ t θ) → B t θ = pu t θ * pv t θ
  hF_cont_t : ∀ θ, Continuous (fun t => D.X (u t θ) - (pu t θ) ^ 2)
  hB_diff_t : ∀ t θ, DifferentiableAt ℝ (fun s => B s θ) t
  hB_deriv_cont_t : ∀ θ, Continuous (fun t => deriv (fun s => B s θ) t)
  hKN_def : ∀ t θ, ¬ IsBranchPoint D (γ t θ) →
    KN t θ =
      deriv (fun u' => liouvilleCurvRaw D u' (v t θ)) (u t θ) *
        (-(pv t θ) / (D.X (u t θ) - D.Y (v t θ))) +
      deriv (fun v' => liouvilleCurvRaw D (u t θ) v') (v t θ) *
        (pu t θ / (D.X (u t θ) - D.Y (v t θ)))
  hKN_cont_t : ∀ θ, Continuous (fun t => KN t θ)
  hy_zero : ∀ θ, y 0 θ = 0
  hy_deriv_zero : ∀ θ, deriv (fun s => y s θ) 0 = 1
  hy_diff_t : ∀ t θ, DifferentiableAt ℝ (fun s => y s θ) t
  hy_deriv_diff_t : ∀ t θ, DifferentiableAt ℝ (fun s => deriv (fun s' => y s' θ) s) t
  hy_jacobi : ∀ t θ, ¬ IsBranchPoint D (γ t θ) →
    deriv (fun s => deriv (fun s' => y s' θ) s) t +
      liouvilleCurvRaw D (u t θ) (v t θ) * y t θ = 0
  hy_jacobi_branch : ∀ t θ, IsBranchPoint D (γ t θ) →
    deriv (fun s => deriv (fun s' => y s' θ) s) t +
      liouvilleBranchCurv D * y t θ = 0
  hz_zero : ∀ θ, deriv (fun φ => y 0 φ) θ = 0
  hz_deriv_zero : ∀ θ, deriv (fun s => deriv (fun φ => y s φ) θ) 0 = 0
  hz_diff_t : ∀ t θ, DifferentiableAt ℝ (fun s => deriv (fun φ => y s φ) θ) t
  hz_deriv_diff_t : ∀ t θ,
    DifferentiableAt ℝ (fun s => deriv (fun s' => deriv (fun φ => y s' φ) θ) s) t
  hz_ode : ∀ t θ, ¬ IsBranchPoint D (γ t θ) →
    deriv (fun s => deriv (fun s' => deriv (fun φ => y s' φ) θ) s) t +
      liouvilleCurvRaw D (u t θ) (v t θ) * deriv (fun φ => y t φ) θ =
    -(KN t θ) * (y t θ) ^ 2
  hz_ode_branch : ∀ t θ, IsBranchPoint D (γ t θ) →
    deriv (fun s => deriv (fun s' => deriv (fun φ => y s' φ) θ) s) t +
      liouvilleBranchCurv D * deriv (fun φ => y t φ) θ =
    -(KN t θ) * (y t θ) ^ 2
  hT₁_open : IsOpen {θ | T₁_fin θ}
  hT₁_nth : ∀ θ, T₁_fin θ → IsNthPositiveZero (fun s => y s θ) 1 (T₁ θ)
  hT₁_diff : ∀ θ, T₁_fin θ → DifferentiableAt ℝ T₁ θ
  hT₁_ift : ∀ θ, T₁_fin θ →
    deriv (fun φ => y (T₁ θ) φ) θ =
      -(deriv (fun s => y s θ) (T₁ θ)) * deriv T₁ θ
  hT₁_cont : ContinuousOn T₁ {θ | T₁_fin θ}
  hγ_cont : Continuous (fun q : ℝ × ℝ => γ q.1 q.2)
  hx_cont : Continuous (fun q : ℝ × ℝ => D.X (u q.1 q.2))
  hz_cont : Continuous (fun q : ℝ × ℝ => D.Y (v q.1 q.2))
  hy_cont : Continuous (fun q : ℝ × ℝ => y q.1 q.2)
  hy_deriv_cont : Continuous (fun q : ℝ × ℝ => deriv (fun s => y s q.2) q.1)
  hu_cont_posF : ∀ θ, 0 < D.X (u 0 θ) - (pu 0 θ) ^ 2 → Continuous (fun t => u t θ)
  hu_cont_joint_posF : ∀ θ₀, 0 < D.X (u 0 θ₀) - (pu 0 θ₀) ^ 2 →
    ∃ δ > 0, ContinuousOn (fun q : ℝ × ℝ => u q.1 q.2) (univ ×ˢ Ioo (θ₀ - δ) (θ₀ + δ))
  hfin_hits : ∀ θ (Tmax : ℝ), 0 < Tmax →
    ∃ E : Finset ℝ, ∀ t ∈ Icc (0 : ℝ) Tmax,
      (IsBranchPoint D (γ t θ) ∨
        ((∃ m : ℤ, u t θ = m * (D.a / 2)) ∧ (∃ n : ℤ, v t θ = n * (D.b / 2)))) →
      t ∈ E

/-- The Liouville first integral `F(θ) = X(u₀) - p_u(0, θ)^2` for a mixed-curvature system. -/
def liouvilleMixedF (D : LiouvilleSphereData) {u₀ v₀ : ℝ}
    (sys : LiouvilleMixedGeodesicSystem D u₀ v₀) (θ : ℝ) : ℝ :=
  D.X (sys.u 0 θ) - (sys.pu 0 θ) ^ 2

/-- Nonalternation of two pairs on the circle `[0, 2π)`: `θ₁ < θ₂` and `φ₁ < φ₂` do not
strictly interleave. -/
def NonAlternating (θ₁ θ₂ φ₁ φ₂ : ℝ) : Prop :=
  ¬ ((θ₁ < φ₁ ∧ φ₁ < θ₂ ∧ θ₂ < φ₂) ∨ (φ₁ < θ₁ ∧ θ₁ < φ₂ ∧ φ₂ < θ₂))

/-- Typed normal-coordinate chart around a conjugate point `q = γ(s, θ₀)` (with `s = T₁(θ₀)`).
Supplied inputs: normal-coordinate frame `(V, N)`, `Z(φ) = γ(s, θ₀ + φ)` with `Z(0) = 0`,
`Z'(φ) = y(s, θ₀ + φ) N(φ)`, frame inner-product bound `hNV_approx`, second-order Taylor remainder
`hy_taylor` (`O(|φ| |Δ| + Δ²)` where `Δ = T₁(θ₀ + φ) - T₁(θ₀)`), and the shortcut distance
Taylor bound `hdist_lower` when `ℓ(θ₀) = s`.
From these inputs, Lean proves the shortening expansion
`Z(φ) · V(φ) = -J² c φ^{m+2} / ((m+1)(m+2)) + O(|φ|^{m+3})` and rules out `m = 1` and
`(m = 2, c < 0)`. -/
structure NormalCoordShorteningInput
    (M : Type*) [TopologicalSpace M]
    (γ : ℝ → ℝ → M) (y : ℝ → ℝ → ℝ) (T₁_fin : ℝ → Prop) (T₁ ℓ : ℝ → ℝ)
    (θ₀ : ℝ) where
  δ : ℝ
  hδ : 0 < δ
  Z : ℝ → (Fin 2 → ℝ)
  V : ℝ → (Fin 2 → ℝ)
  N : ℝ → (Fin 2 → ℝ)
  hZ_zero : Z 0 = 0
  hZ_inj_zero : ∀ φ, |φ| < δ → γ (ℓ (θ₀ + φ)) (θ₀ + φ) = γ (ℓ θ₀) θ₀ → Z φ = 0
  hZ_deriv : ∀ φ, |φ| < δ →
    HasDerivAt Z (y (T₁ θ₀) (θ₀ + φ) • N φ) φ
  hN_unit_zero : dotProduct (N 0) (N 0) = 1
  C_N : ℝ
  hC_N : 0 < C_N
  hN_bound : ∀ φ, |φ| < δ → dotProduct (N φ) (N φ) ≤ C_N ^ 2
  hN_cont : ContinuousOn N (Ioo (-δ) δ)
  hV_cont : ContinuousOn V (Ioo (-δ) δ)
  C_NV : ℝ
  hC_NV : 0 ≤ C_NV
  hNV_approx : ∀ φ η, |φ| < δ → |η| ≤ |φ| →
    |dotProduct (N η) (V φ) - deriv (fun t => y t θ₀) (T₁ θ₀) * (φ - η)| ≤ C_NV * φ ^ 2
  C_y : ℝ
  hC_y : 0 ≤ C_y
  hy_taylor : ∀ φ, |φ| < δ → T₁_fin (θ₀ + φ) →
    |y (T₁ θ₀) (θ₀ + φ) + deriv (fun t => y t θ₀) (T₁ θ₀) * (T₁ (θ₀ + φ) - T₁ θ₀)| ≤
      C_y * (|φ| * |T₁ (θ₀ + φ) - T₁ θ₀| + (T₁ (θ₀ + φ) - T₁ θ₀) ^ 2)
  C_dist : ℝ
  hC_dist : 0 ≤ C_dist
  hdist_lower : ℓ θ₀ = T₁ θ₀ → ∀ φ, |φ| < δ →
    dotProduct (Z φ) (V φ) ≤ C_dist * dotProduct (Z φ) (Z φ)

/-- Typed cut-locus inputs at a point `p` (Section 4.4).
Supplied inputs:
- Itoh–Kiyohara (2011) §2 (`[IK11, §2]`): continuous `2π`-periodic positive cut time `ℓ ≤ T₁`
  and `hunique_min_conj` (unique minimizer implies `ℓ = T₁`);
- Local inverse theorem at nonconjugate directions (`hnonconj_isolated`, `hconv_fiber_conj`);
- `normalChart` (`NormalCoordShorteningInput`) at conjugate cut directions;
- Jordan curve nonalternation (`hnonalternating`) for distinct fibers on `[0, 2π)`;
- Punctured-sphere covering injectivity at branch points (`hbranch_exp_inj`, from Section 4.4).
From these inputs, Lean proves the shortening expansion, that `ℓ = T₁` forces a local minimum of
`T₁`, finite fibers at conjugate points, the gap lemma, that at most two local minima yields a
single topological arc `Icc 0 1 ≃ₜ cutLocusOf cut`, and branch-point `ℓ ≡ T₀`. -/
structure CutLocusInputs (M : Type*) [TopologicalSpace M]
    (γ : ℝ → ℝ → M) (y : ℝ → ℝ → ℝ) (T₁_fin : ℝ → Prop) (T₁ : ℝ → ℝ) where
  ℓ : ℝ → ℝ
  hℓ_per : ∀ θ, ℓ (θ + 2 * Real.pi) = ℓ θ
  hℓ_cont : Continuous ℓ
  hℓ_pos : ∀ θ, 0 < ℓ θ
  hℓ_le_T₁ : ∀ θ, T₁_fin θ → ℓ θ ≤ T₁ θ
  -- IK11 §2: unique minimizer to h(θ) implies cut time equals first conjugate time
  hunique_min_conj : ∀ θ,
    (∀ φ ∈ Ico (0 : ℝ) (2 * Real.pi), γ (ℓ φ) φ = γ (ℓ θ) θ →
      ∃ k : ℤ, φ - θ = 2 * k * Real.pi) →
    T₁_fin θ ∧ ℓ θ = T₁ θ
  -- Local inverse theorem at nonconjugate directions
  hnonconj_isolated : ∀ θ, (¬ T₁_fin θ ∨ ℓ θ < T₁ θ) →
    ∃ δ > 0, ∀ φ, |φ - θ| < δ → φ ≠ θ → γ (ℓ φ) φ ≠ γ (ℓ θ) θ
  hconv_fiber_conj : ∀ θ,
    (∀ δ > 0, ∃ φ₁ φ₂, |φ₁ - θ| < δ ∧ |φ₂ - θ| < δ ∧ φ₁ ≠ φ₂ ∧
      γ (ℓ φ₁) φ₁ = γ (ℓ φ₂) φ₂) →
    T₁_fin θ ∧ ℓ θ = T₁ θ
  -- Normal-coordinate chart at any conjugate cut direction θ₀ (shortening itself is PROVED!)
  normalChart : ∀ θ₀, T₁_fin θ₀ → ℓ θ₀ = T₁ θ₀ →
    NormalCoordShorteningInput M γ y T₁_fin T₁ ℓ θ₀
  -- Jordan curve nonalternation for two distinct fibers on [0, 2π)
  hnonalternating : ∀ θ₁ θ₂ φ₁ φ₂ : ℝ,
    θ₁ ∈ Ico (0 : ℝ) (2 * Real.pi) → θ₂ ∈ Ico (0 : ℝ) (2 * Real.pi) →
    φ₁ ∈ Ico (0 : ℝ) (2 * Real.pi) → φ₂ ∈ Ico (0 : ℝ) (2 * Real.pi) →
    θ₁ < θ₂ → φ₁ < φ₂ →
    γ (ℓ θ₁) θ₁ = γ (ℓ θ₂) θ₂ →
    γ (ℓ φ₁) φ₁ = γ (ℓ φ₂) φ₂ →
    γ (ℓ θ₁) θ₁ ≠ γ (ℓ φ₁) φ₁ →
    NonAlternating θ₁ θ₂ φ₁ φ₂
  -- Punctured-sphere covering injectivity (for constant T₁ at a branch point):
  -- when T₁ ≡ T₀ and γ T₀ ≡ q, exp_p on the open disk B(0, T₀) misses q and is injective
  -- (from this + hunique_min_conj, ∀ θ, ℓ θ = T₀ is PROVED in Lean!)
  hbranch_exp_inj : ∀ (q : M) (T₀ : ℝ), 0 < T₀ →
    (∀ θ, T₁_fin θ ∧ T₁ θ = T₀ ∧ γ T₀ θ = q) →
    (∀ t ∈ Ioo (0 : ℝ) T₀, ∀ θ, γ t θ ≠ q) ∧
    (∀ t₁ t₂, t₁ ∈ Ioo (0 : ℝ) T₀ → t₂ ∈ Ioo (0 : ℝ) T₀ →
      ∀ θ₁ θ₂, θ₁ ∈ Ico (0 : ℝ) (2 * Real.pi) → θ₂ ∈ Ico (0 : ℝ) (2 * Real.pi) →
      γ t₁ θ₁ = γ t₂ θ₂ → t₁ = t₂ ∧ θ₁ = θ₂)

/-- The cut locus `Set.range (fun θ => γ (ℓ θ) θ)`. -/
def cutLocusOf {M : Type*} [TopologicalSpace M]
    {γ : ℝ → ℝ → M} {y : ℝ → ℝ → ℝ} {T₁_fin : ℝ → Prop} {T₁ : ℝ → ℝ}
    (cut : CutLocusInputs M γ y T₁_fin T₁) : Set M :=
  range (fun θ => γ (cut.ℓ θ) θ)

/-- Typed local inputs for Section 4.5 / Theorem 4 at a minimizing conjugate direction `θ₀`.
Supplied inputs: separated ODE solutions `(u_±, v_±)` with `hode_unique`, `hv_half_return`, and
`hendpoint_inj`; transverse chart `(j_chart, t_chart, α_chart, μ_chart)` with `h_dj_eq`, `h_dt_eq`,
`h_d3j_at`, `h_dα_at`, `h_chart_at_equal`, `hmin_in_chart` at `t_half`; and analytic open-arc lift
`ψ` with `hψ_anal_v`, `hψ_range_dense`, `hψ_lift_pair`. -/
structure CoordArcLocalInputs (D : LiouvilleSphereData) (u₀ v₀ : ℝ)
    (sys : LiouvilleMixedGeodesicSystem D u₀ v₀)
    (cut : CutLocusInputs (LiouvilleSphere D) sys.γ sys.y sys.T₁_fin sys.T₁)
    (θ₀ : ℝ) where
  -- Separated τ-parameter ODE solutions for f ∈ (Y v₀, Y v₀ + ε_pair):
  -- Two launch angles θ₁(f) < θ₂(f) with same u-IVP (hence same u_sep by ODE uniqueness)
  -- and opposite initial v-momenta ±√(f - Y v₀), solving v'' = -D.Y'(v)/2.
  ε_pair : ℝ
  hε_pair : 0 < ε_pair
  θ₁_pair : ℝ → ℝ
  θ₂_pair : ℝ → ℝ
  H_half : ℝ → ℝ
  u_pos : ℝ → ℝ → ℝ
  u_neg : ℝ → ℝ → ℝ
  v_pos : ℝ → ℝ → ℝ
  v_neg : ℝ → ℝ → ℝ
  hH_pos : ∀ f ∈ Ioo (D.Y v₀) (D.Y v₀ + ε_pair), 0 < H_half f
  hpair_order : ∀ f ∈ Ioo (D.Y v₀) (D.Y v₀ + ε_pair), θ₁_pair f < θ₂_pair f
  hpair_tendsto :
    Tendsto θ₁_pair (𝓝[>] (D.Y v₀)) (𝓝 θ₀) ∧
    Tendsto θ₂_pair (𝓝[>] (D.Y v₀)) (𝓝 θ₀)
  -- Same separated u-IVP ⇒ u_pos = u_neg by 1D Cauchy-Lipschitz uniqueness
  hu_ivp_eq : ∀ f ∈ Ioo (D.Y v₀) (D.Y v₀ + ε_pair), ∀ τ ∈ Icc (0 : ℝ) (H_half f),
    u_pos f τ = u_neg f τ
  -- 1D oscillator ODE v'' = -D.Y'(v)/2 for v_pos and v_neg with opposite initial momenta:
  hv_pos_diff : ∀ f ∈ Ioo (D.Y v₀) (D.Y v₀ + ε_pair), ∀ τ ∈ Icc (0 : ℝ) (H_half f),
    DifferentiableAt ℝ (v_pos f) τ ∧ DifferentiableAt ℝ (deriv (v_pos f)) τ
  hv_neg_diff : ∀ f ∈ Ioo (D.Y v₀) (D.Y v₀ + ε_pair), ∀ τ ∈ Icc (0 : ℝ) (H_half f),
    DifferentiableAt ℝ (v_neg f) τ ∧ DifferentiableAt ℝ (deriv (v_neg f)) τ
  hv_pos_ode : ∀ f ∈ Ioo (D.Y v₀) (D.Y v₀ + ε_pair), ∀ τ ∈ Icc (0 : ℝ) (H_half f),
    deriv (deriv (v_pos f)) τ = -(deriv D.Y (v_pos f τ)) / 2
  hv_neg_ode : ∀ f ∈ Ioo (D.Y v₀) (D.Y v₀ + ε_pair), ∀ τ ∈ Icc (0 : ℝ) (H_half f),
    deriv (deriv (v_neg f)) τ = -(deriv D.Y (v_neg f τ)) / 2
  -- Initial data and half-period turning return for v_pos:
  hv_init : ∀ f ∈ Ioo (D.Y v₀) (D.Y v₀ + ε_pair),
    v_pos f 0 = v₀ ∧ v_neg f 0 = v₀ ∧
    deriv (v_pos f) 0 = Real.sqrt (f - D.Y v₀) ∧
    deriv (v_neg f) 0 = -(Real.sqrt (f - D.Y v₀))
  hv_half_return : ∀ f ∈ Ioo (D.Y v₀) (D.Y v₀ + ε_pair),
    v_pos f (H_half f) = D.b - v₀ ∧
    deriv (v_pos f) (H_half f) = -(Real.sqrt (f - D.Y v₀))
  -- Standard 1D Cauchy-Lipschitz uniqueness for v'' = -D.Y'(v)/2 on [0, H]
  hode_unique : ∀ (H : ℝ) (w₁ w₂ : ℝ → ℝ), 0 < H →
    (∀ τ ∈ Icc (0 : ℝ) H, DifferentiableAt ℝ w₁ τ ∧ DifferentiableAt ℝ (deriv w₁) τ ∧
      deriv (deriv w₁) τ = -(deriv D.Y (w₁ τ)) / 2) →
    (∀ τ ∈ Icc (0 : ℝ) H, DifferentiableAt ℝ w₂ τ ∧ DifferentiableAt ℝ (deriv w₂) τ ∧
      deriv (deriv w₂) τ = -(deriv D.Y (w₂ τ)) / 2) →
    w₁ 0 = w₂ 0 → deriv w₁ 0 = deriv w₂ 0 →
    ∀ τ ∈ Icc (0 : ℝ) H, w₁ τ = w₂ τ
  hu_cont : ∀ f ∈ Ioo (D.Y v₀) (D.Y v₀ + ε_pair),
    ContinuousOn (u_pos f) (Icc (0 : ℝ) (H_half f))
  -- Arclength relation dt/dτ = X(u) - Y(v) connects (u_±, v_±) to sys.γ
  hγ_sep_pos : ∀ f ∈ Ioo (D.Y v₀) (D.Y v₀ + ε_pair),
    sys.γ (∫ τ in (0 : ℝ)..(H_half f), (D.X (u_pos f τ) - D.Y (v_pos f τ))) (θ₁_pair f) =
      liouvilleProj D (u_pos f (H_half f), v_pos f (H_half f))
  hγ_sep_neg : ∀ f ∈ Ioo (D.Y v₀) (D.Y v₀ + ε_pair),
    sys.γ (∫ τ in (0 : ℝ)..(H_half f), (D.X (u_neg f τ) - D.Y (v_neg f τ))) (θ₂_pair f) =
      liouvilleProj D (u_neg f (H_half f), v_neg f (H_half f))
  -- Distinct f give distinct endpoints (by distinct launch angles / nonconstant pair)
  hendpoint_inj : ∃ ε_inj ∈ Ioo (0 : ℝ) ε_pair,
    InjOn (fun f => liouvilleProj D (u_pos f (H_half f), D.b - v₀))
      (Ioo (D.Y v₀) (D.Y v₀ + ε_inj))
  -- Smooth normal-coordinate transverse chart (h, j) at q = γ(T₁(θ₀), θ₀):
  -- ∂_θ j = μ y, ∂_θ t = α ∂_θ j, with ∂_θ³ j and ∂_θ α continuous in (f, θ) near (Y v₀, θ₀),
  -- ∂_θ α(Y v₀, θ₀) = y'(T₁ θ₀, θ₀) < 0, and ∂_θ³ j(Y v₀, θ₀) = -μ₀ * y'(T₁ θ₀, θ₀) * T₁''(θ₀)
  -- (from y(s, θ₀+φ) = -J c φ² + O(φ³) with c = T₁''(θ₀)/2).
  -- Strict convexity of j' and strict monotonicity of α on [θ₁(f), θ₂(f)] are PROVED from this!
  j_chart : ℝ → ℝ → ℝ
  t_chart : ℝ → ℝ → ℝ
  α_chart : ℝ → ℝ → ℝ
  μ_chart : ℝ → ℝ → ℝ
  hμ_pos_at : 0 < μ_chart (D.Y v₀) θ₀
  hμ_pos : ∀ f ∈ Ioo (D.Y v₀) (D.Y v₀ + ε_pair), ∀ θ ∈ Icc (θ₁_pair f) (θ₂_pair f),
    0 < μ_chart f θ
  h_dj_eq : ∀ f ∈ Ioo (D.Y v₀) (D.Y v₀ + ε_pair), ∀ θ ∈ Icc (θ₁_pair f) (θ₂_pair f),
    deriv (j_chart f) θ = μ_chart f θ * sys.y (t_chart f θ) θ
  h_dt_eq : ∀ f ∈ Ioo (D.Y v₀) (D.Y v₀ + ε_pair), ∀ θ ∈ Icc (θ₁_pair f) (θ₂_pair f),
    deriv (t_chart f) θ = α_chart f θ * deriv (j_chart f) θ
  h_j_smooth : ∀ f ∈ Ioo (D.Y v₀) (D.Y v₀ + ε_pair), ∀ θ ∈ Icc (θ₁_pair f) (θ₂_pair f),
    DifferentiableAt ℝ (j_chart f) θ ∧
    DifferentiableAt ℝ (deriv (j_chart f)) θ ∧
    DifferentiableAt ℝ (deriv (deriv (j_chart f))) θ ∧
    DifferentiableAt ℝ (t_chart f) θ ∧
    DifferentiableAt ℝ (α_chart f) θ
  h_deriv_cont : ∀ f ∈ Ioo (D.Y v₀) (D.Y v₀ + ε_pair),
    ContinuousOn (deriv (j_chart f)) (Icc (θ₁_pair f) (θ₂_pair f)) ∧
    ContinuousOn (deriv (t_chart f)) (Icc (θ₁_pair f) (θ₂_pair f)) ∧
    ContinuousOn (α_chart f) (Icc (θ₁_pair f) (θ₂_pair f))
  -- Exact third derivative at (Y v₀, θ₀) from Taylor expansion of y(s, θ) = -J (T₁''(θ₀)/2) φ² + O(φ³)
  h_d3j_at :
    deriv (deriv (deriv (j_chart (D.Y v₀)))) θ₀ =
      -(μ_chart (D.Y v₀) θ₀) * deriv (fun t => sys.y t θ₀) (sys.T₁ θ₀) * deriv (deriv sys.T₁) θ₀
  h_dα_at :
    deriv (α_chart (D.Y v₀)) θ₀ = deriv (fun t => sys.y t θ₀) (sys.T₁ θ₀)
  h_d3j_cont_at :
    ContinuousAt (fun p : ℝ × ℝ => deriv (deriv (deriv (j_chart p.1))) p.2) (D.Y v₀, θ₀)
  h_dα_cont_at :
    ContinuousAt (fun p : ℝ × ℝ => deriv (α_chart p.1) p.2) (D.Y v₀, θ₀)
  -- At the equal-time half-period meeting point γ(t_half, θ₁) = γ(t_half, θ₂), the chart
  -- coordinates match (specialized to the half-period arclength time t_half, NOT arbitrary t):
  h_chart_at_equal : ∀ f ∈ Ioo (D.Y v₀) (D.Y v₀ + ε_pair),
    let t_half := ∫ τ in (0 : ℝ)..(H_half f), (D.X (u_pos f τ) - D.Y (v_pos f τ))
    sys.γ t_half (θ₁_pair f) = sys.γ t_half (θ₂_pair f) →
    j_chart f (θ₁_pair f) = j_chart f (θ₂_pair f) ∧
    t_chart f (θ₁_pair f) = t_chart f (θ₂_pair f)
  -- Compactness + uniqueness at q = γ(T₁(θ₀), θ₀): for f close enough to Y v₀, at the
  -- half-period meeting point γ(t_half, θ₁) = γ(t_half, θ₂) (which approaches q as f ↓ Y v₀),
  -- at least one minimizer lies in [θ₁(f), θ₂(f)] with j = j(θ₁(f)) and y ≥ 0 (non-past-conjugate);
  -- if θ₁ or θ₂ minimizes with equal length, both minimize so the endpoint lies in cutLocusOf cut
  hmin_in_chart : ∃ ε₁ ∈ Ioo (0 : ℝ) ε_pair, ∀ f ∈ Ioo (D.Y v₀) (D.Y v₀ + ε₁),
    let t_half := ∫ τ in (0 : ℝ)..(H_half f), (D.X (u_pos f τ) - D.Y (v_pos f τ))
    sys.γ t_half (θ₁_pair f) = sys.γ t_half (θ₂_pair f) →
    ∃ θ_m ∈ Icc (θ₁_pair f) (θ₂_pair f),
      j_chart f θ_m = j_chart f (θ₁_pair f) ∧
      0 ≤ sys.y (t_chart f θ_m) θ_m ∧
      (θ_m = θ₁_pair f ∨ θ_m = θ₂_pair f → sys.γ t_half (θ₁_pair f) ∈ cutLocusOf cut)
  -- Global real-analytic parametrization ψ = (ψ_u, ψ_v) : (0, 1) → ℝ × ℝ of the open cut arc:
  -- any closed interior subinterval [f₁, f₂] ⊂ (Y v₀, Y v₀ + ε_pair) lifts into a compact
  -- subinterval [a_sub, b_sub] ⊂ (0, 1) (avoiding the conjugate endpoint q as f ↓ Y v₀);
  -- accumulation and full identity ψ_v ≡ b - v₀ are proved via Bolzano–Weierstrass + AnalyticOnNhd.
  ψ_u : ℝ → ℝ
  ψ_v : ℝ → ℝ
  hψ_anal_v : AnalyticOnNhd ℝ ψ_v (Ioo (0 : ℝ) 1)
  hψ_cont : ContinuousOn (fun s => liouvilleProj D (ψ_u s, ψ_v s)) (Ioo (0 : ℝ) 1)
  hψ_range_dense : cutLocusOf cut ⊆
    closure ((fun s => liouvilleProj D (ψ_u s, ψ_v s)) '' Ioo (0 : ℝ) 1)
  hψ_lift_pair : ∀ f₁ f₂ : ℝ, D.Y v₀ < f₁ → f₁ < f₂ → f₂ < D.Y v₀ + ε_pair →
    ∃ (a_sub b_sub : ℝ), 0 < a_sub ∧ a_sub < b_sub ∧ b_sub < 1 ∧
      ∀ f ∈ Icc f₁ f₂,
        liouvilleProj D (u_pos f (H_half f), D.b - v₀) ∈ cutLocusOf cut →
        ∃ s ∈ Icc a_sub b_sub,
          liouvilleProj D (ψ_u s, ψ_v s) = liouvilleProj D (u_pos f (H_half f), D.b - v₀) ∧
          ψ_v s = D.b - v₀

/-- Global cut-locus system on `LiouvilleSphere D` for Theorem 4 (`thm:arc`):
- `cutLocus p` is the cut locus of `p` on `LiouvilleSphere D`.
- Local trivializations of `UT(S²)` (avoiding any Hairy Ball obstruction on `S²`!): around every
  `p : LiouvilleSphere D` there is an open neighborhood `U ∈ 𝓝 p` and continuous local
  exponential & cut-time maps `γ_loc, ℓ_loc` on `U` representing `cutLocus q` for all `q ∈ U`.
- Generic sources in the SINGLE orientation `D'` selected by `prop:turn` (`r' > 0` on `(0, b'/2)`
  and `K_u(u, 0) < 0` on `(0, a'/2)`) carry the mixed geodesic, cut-locus, and local analytic
  arc systems.
- Jordan curve separation on `S²`: a cut locus cannot fill an embedded coordinate circle. -/
structure LiouvilleGlobalCutSystem (D : LiouvilleSphereData) where
  cutLocus : LiouvilleSphere D → Set (LiouvilleSphere D)
  -- Local trivialization of unit tangent bundle around every point p (no Hairy Ball obstruction!)
  localTriv : ∀ p : LiouvilleSphere D,
    ∃ (U : Set (LiouvilleSphere D))
      (γ_loc : LiouvilleSphere D → ℝ → ℝ → LiouvilleSphere D)
      (ℓ_loc : LiouvilleSphere D → ℝ → ℝ),
      IsOpen U ∧ p ∈ U ∧
      ContinuousOn (fun x : LiouvilleSphere D × ℝ × ℝ => γ_loc x.1 x.2.1 x.2.2) (U ×ˢ univ) ∧
      ContinuousOn (fun x : LiouvilleSphere D × ℝ => ℓ_loc x.1 x.2) (U ×ˢ univ) ∧
      (∀ q ∈ U, ∀ θ, ℓ_loc q (θ + 2 * Real.pi) = ℓ_loc q θ) ∧
      (∀ q ∈ U, ∀ t θ, γ_loc q t (θ + 2 * Real.pi) = γ_loc q t θ) ∧
      (∀ q ∈ U, cutLocus q = range (fun θ => γ_loc q (ℓ_loc q θ) θ))
  -- Generic sources ONLY in the orientation D' where r' > 0 and K_u(u, 0) < 0 (matches prop:turn!)
  genericSystem : ∀ (D' : LiouvilleSphereData), (D' = D ∨ IsSwappedLiouville D D') →
    (∀ v ∈ Ioo (0 : ℝ) (D'.b / 2), 0 < deriv (fun s => -D'.Y s) v) →
    (∀ u ∈ Ioo (0 : ℝ) (D'.a / 2), deriv (fun u' => liouvilleCurvRaw D' u' 0) u < 0) →
    ∀ u₀ v₀ : ℝ,
      0 < -D'.Y v₀ → -D'.Y v₀ < -D'.Y (D'.b / 2) →
      0 < D'.X u₀ → (∀ u, D'.X u = D'.X u₀ → deriv D'.X u ≠ 0) →
      0 < v₀ → v₀ < D'.b →
      Σ' (sys : LiouvilleMixedGeodesicSystem D' u₀ v₀)
         (cut : CutLocusInputs (LiouvilleSphere D') sys.γ sys.y sys.T₁_fin sys.T₁),
        (∀ θ₀ : ℝ, sys.T₁_fin θ₀ → cut.ℓ θ₀ = sys.T₁ θ₀ →
          liouvilleMixedF D' sys θ₀ = D'.Y v₀ →
          0 < deriv (deriv sys.T₁) θ₀ →
          Nonempty (CoordArcLocalInputs D' u₀ v₀ sys cut θ₀)) ∧
        (D' = D → ∀ q, q ∈ cutLocus (liouvilleProj D (u₀, v₀)) ↔
          ∃ u v, liouvilleProj D (u, v) = q ∧ liouvilleProj D' (u, v) ∈ cutLocusOf cut) ∧
        (IsSwappedLiouville D D' → ∀ q, q ∈ cutLocus (liouvilleProj D (v₀, u₀)) ↔
          ∃ u v, liouvilleProj D (v, u) = q ∧ liouvilleProj D' (u, v) ∈ cutLocusOf cut)
  -- Jordan curve separation on S²: a cut locus has connected complement (radial minimizing
  -- segments), so it cannot fill an embedded coordinate circle (avoiding branch points).
  hcut_ne_embedded_v : ∀ (p : LiouvilleSphere D) (v₀ : ℝ),
    (∀ n : ℤ, v₀ ≠ n * D.b) →
    cutLocus p ≠ {q | ∃ u : ℝ, liouvilleProj D (u, v₀) = q}
  hcut_ne_embedded_u : ∀ (p : LiouvilleSphere D) (u₀ : ℝ),
    (∀ m : ℤ, u₀ ≠ m * D.a) →
    cutLocus p ≠ {q | ∃ v : ℝ, liouvilleProj D (u₀, v) = q}

/-- The global cut locus of `p` in `LiouvilleGlobalCutSystem D`. -/
def globalCutLocus (D : LiouvilleSphereData) (fam : LiouvilleGlobalCutSystem D)
    (p : LiouvilleSphere D) : Set (LiouvilleSphere D) :=
  fam.cutLocus p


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
  sorry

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
  sorry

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
  sorry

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
  sorry

end CausticsLiouville
