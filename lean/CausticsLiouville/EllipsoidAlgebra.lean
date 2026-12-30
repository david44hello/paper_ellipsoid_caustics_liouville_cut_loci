-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CausticsLiouville.Defs
public import CausticsLiouville.Variation
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public noncomputable section

open Set MeasureTheory Filter Topology
open scoped Matrix

namespace CausticsLiouville

/-!
# Section 3.1: Ellipsoid Algebra, Adjugate Identity, Weight ODE, and Variation Formula
-/

/-- Positive definiteness of a `3 × 3` real matrix `D` in `dotProduct` form. -/
theorem posDef_dot_pos {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.PosDef)
    {x : Fin 3 → ℝ} (hx : x ≠ 0) : 0 < dotProduct x (D.mulVec x) := by
  have h1 := hD.dotProduct_mulVec_pos hx
  simpa [star_trivial] using h1

theorem posDef_symm {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.PosDef) : Dᵀ = D := by
  ext i j
  have h := congr_fun (congr_fun hD.1 i) j
  simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply, star_trivial] using h

theorem posDef_det_pos {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.PosDef) : 0 < D.det :=
  hD.det_pos

theorem posDef_inv_posDef {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.PosDef) : D⁻¹.PosDef :=
  hD.inv

theorem posDef_mul_inv {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.PosDef) : D * D⁻¹ = 1 :=
  Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.mpr hD.det_pos.ne')

theorem posDef_inv_mul {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.PosDef) : D⁻¹ * D = 1 :=
  Matrix.nonsing_inv_mul D (isUnit_iff_ne_zero.mpr hD.det_pos.ne')

theorem posDef_mulVec_inv {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.PosDef) (v : Fin 3 → ℝ) :
    D.mulVec (D⁻¹.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, posDef_mul_inv hD, Matrix.one_mulVec]

theorem posDef_inv_mulVec {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.PosDef) (v : Fin 3 → ℝ) :
    D⁻¹.mulVec (D.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, posDef_inv_mul hD, Matrix.one_mulVec]

theorem dot_mulVec_symm {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : Mᵀ = M) (u v : Fin 3 → ℝ) :
    dotProduct u (M.mulVec v) = dotProduct (M.mulVec u) v := by
  have hij : ∀ i j : Fin 3, M j i = M i j := fun i j => by
    have h := congr_fun (congr_fun hM i) j
    simpa [Matrix.transpose_apply] using h
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hij 0 1, hij 0 2, hij 1 2]
  ring

/-- `H(x) = ‖D⁻¹ x‖ > 0` for every `x ∈ E(D)`. -/
theorem ellH_pos {D : Matrix (Fin 3) (Fin 3) ℝ} (_hD : D.PosDef)
    {x : Fin 3 → ℝ} (hx : x ∈ ellipsoidSet D) : 0 < ellH D x := by
  have hAx_ne : D⁻¹.mulVec x ≠ 0 := by
    intro h0
    have h1 : dotProduct x (D⁻¹.mulVec x) = 1 := hx
    rw [h0, dotProduct_zero] at h1
    norm_num at h1
  have hdot : 0 < dotProduct (D⁻¹.mulVec x) (D⁻¹.mulVec x) := by
    have : ∃ i : Fin 3, D⁻¹.mulVec x i ≠ 0 := Function.ne_iff.mp hAx_ne
    obtain ⟨i, hi⟩ := this
    simp only [dotProduct]
    have hle : (D⁻¹.mulVec x i) * (D⁻¹.mulVec x i) ≤
        ∑ j : Fin 3, (D⁻¹.mulVec x j) * (D⁻¹.mulVec x j) :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    have hpos : 0 < (D⁻¹.mulVec x i) * (D⁻¹.mulVec x i) := mul_self_pos.mpr hi
    linarith
  exact Real.sqrt_pos.mpr hdot

theorem ellH_sq {D : Matrix (Fin 3) (Fin 3) ℝ} {x : Fin 3 → ℝ} :
    (ellH D x) ^ 2 = dotProduct (D⁻¹.mulVec x) (D⁻¹.mulVec x) := by
  apply Real.sq_sqrt
  simp only [dotProduct]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem ellU_unit {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.PosDef)
    {x : Fin 3 → ℝ} (hx : x ∈ ellipsoidSet D) : dotProduct (ellU D x) (ellU D x) = 1 := by
  have hH := (ellH_pos hD hx).ne'
  rw [ellU, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← ellH_sq]
  field_simp [hH]

theorem ellU_dot_x {D : Matrix (Fin 3) (Fin 3) ℝ} (_hD : D.PosDef)
    {x : Fin 3 → ℝ} (hx : x ∈ ellipsoidSet D) : dotProduct (ellU D x) x = (ellH D x)⁻¹ := by
  rw [ellU, smul_dotProduct, smul_eq_mul, dotProduct_comm, hx, mul_one]

/-- `L(x) = D - x xᵀ` is symmetric. -/
theorem ellL_symm {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.PosDef) (x : Fin 3 → ℝ) :
    (ellL D x)ᵀ = ellL D x := by
  ext i j
  simp only [ellL, Matrix.transpose_apply, Matrix.sub_apply, Matrix.of_apply]
  have hDs : D j i = D i j := by
    have := congr_fun (congr_fun (posDef_symm hD) i) j
    simpa [Matrix.transpose_apply] using this
  rw [hDs, mul_comm]

theorem ellL_mulVec_apply (D : Matrix (Fin 3) (Fin 3) ℝ) (x v : Fin 3 → ℝ) :
    (ellL D x).mulVec v = D.mulVec v - dotProduct x v • x := by
  ext i
  simp only [ellL, Matrix.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_three]
  ring

/-- `L(x) U(x) = 0`. -/
theorem ellL_mulVec_U {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.PosDef)
    {x : Fin 3 → ℝ} (hx : x ∈ ellipsoidSet D) :
    (ellL D x).mulVec (ellU D x) = 0 := by
  rw [ellL_mulVec_apply, ellU, Matrix.mulVec_smul, posDef_mulVec_inv hD,
    dotProduct_comm, ← ellU, ellU_dot_x hD hx, sub_self]

/-- `L(x) (D⁻¹ Z) = Z` for every tangent vector `Z ∈ T_x E(D)`. -/
theorem ellL_mulVec_A {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.PosDef)
    {x Z : Fin 3 → ℝ} (hx : x ∈ ellipsoidSet D) (hZ : IsTangentToEllipsoid D x Z) :
    (ellL D x).mulVec (D⁻¹.mulVec Z) = Z := by
  have hH := (ellH_pos hD hx).ne'
  have hAxZ : dotProduct (D⁻¹.mulVec x) Z = 0 := by
    have h1 : (ellH D x)⁻¹ * dotProduct (D⁻¹.mulVec x) Z = 0 := by
      simpa [IsTangentToEllipsoid, ellU, smul_dotProduct, smul_eq_mul] using hZ
    exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hH)
  have hxAZ : dotProduct x (D⁻¹.mulVec Z) = 0 := by
    rw [dot_mulVec_symm (posDef_symm (posDef_inv_posDef hD))]
    exact hAxZ
  rw [ellL_mulVec_apply, posDef_mulVec_inv hD, hxAZ, zero_smul, sub_zero]

/-- `L(x) (D⁻¹ U(x)) = U(x) - H(x) x`. -/
theorem ellL_mulVec_AU {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.PosDef)
    {x : Fin 3 → ℝ} (hx : x ∈ ellipsoidSet D) :
    (ellL D x).mulVec (D⁻¹.mulVec (ellU D x)) = ellU D x - ellH D x • x := by
  have hH := (ellH_pos hD hx).ne'
  have hxAU : dotProduct x (D⁻¹.mulVec (ellU D x)) = ellH D x := by
    rw [dot_mulVec_symm (posDef_symm (posDef_inv_posDef hD)), ellU, dotProduct_smul,
      smul_eq_mul, ← ellH_sq]
    field_simp [hH]
  rw [ellL_mulVec_apply, posDef_mulVec_inv hD, hxAU]

/-- `L(x)` is positive definite on `T_x E(D)`: for any nonzero tangent vector `Z`,
`Z · L(x) Z > 0`. -/
theorem ellL_pos_on_tangent {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.PosDef)
    {x Z : Fin 3 → ℝ} (hx : x ∈ ellipsoidSet D) (hZ : IsTangentToEllipsoid D x Z)
    (hZne : Z ≠ 0) : 0 < dotProduct Z ((ellL D x).mulVec Z) := by
  -- Write Z = L (A Z), or use D⁻¹ Z directly:
  -- Actually, decompose A Z = (A Z)_T + c U. Since L U = 0 and L (A Z) = Z,
  -- Z · L Z = ... wait: even simpler!
  -- Consider v = D⁻¹ Z. Wait: Z · L Z = Z · D Z - (x · Z)^2!
  -- By Cauchy-Schwarz for the inner product ⟨u, w⟩_D = u · D w on u = A x and w = Z?
  -- Wait: ⟨A x, A x⟩_D = (A x) · D (A x) = (A x) · x = 1!
  -- And ⟨A x, Z⟩_D = (A x) · D Z? No, ⟨A x, A Z⟩_D = (A x) · Z = 0!
  -- Even simpler: let w = Z - (x · Z) (D⁻¹ x)!
  -- Compute w · D w:
  -- w · D w = Z · D Z - 2 (x · Z) (Z · x) + (x · Z)^2 (D⁻¹ x · x) = Z · D Z - (x · Z)^2 = Z · L Z!!
  -- And w ≠ 0 because if Z = (x · Z) (D⁻¹ x), dotting with U gives 0 = (x · Z) H ⇒ x · Z = 0 ⇒ Z = 0!
  let w : Fin 3 → ℝ := Z - dotProduct x Z • (D⁻¹.mulVec x)
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hZeq : Z = dotProduct x Z • (D⁻¹.mulVec x) := sub_eq_zero.mp hw0
    have h0 : dotProduct (ellU D x) Z = 0 := hZ
    rw [hZeq, dotProduct_smul, smul_eq_mul, ellU, smul_dotProduct, smul_eq_mul, ← ellH_sq] at h0
    have hH := (ellH_pos hD hx).ne'
    have hxz : dotProduct x Z = 0 := by
      have h1 : (ellH D x)⁻¹ * (ellH D x) ^ 2 = ellH D x := by field_simp [hH]
      have h2 : dotProduct x Z * ellH D x = 0 := by
        calc dotProduct x Z * ellH D x = dotProduct x Z * ((ellH D x)⁻¹ * (ellH D x) ^ 2) := by rw [h1]
          _ = 0 := h0
      exact (mul_eq_zero.mp h2).resolve_right hH
    rw [hxz, zero_smul] at hZeq
    exact hZne hZeq
  have hpos := posDef_dot_pos hD hw_ne
  have heq : dotProduct w (D.mulVec w) = dotProduct Z ((ellL D x).mulVec Z) := by
    have hDw : D.mulVec w = D.mulVec Z - dotProduct x Z • x := by
      dsimp [w]
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, posDef_mulVec_inv hD]
    rw [hDw, ellL_mulVec_apply]
    dsimp [w]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have h1 : dotProduct (D⁻¹.mulVec x) (D.mulVec Z) = dotProduct x Z := by
      rw [dot_mulVec_symm (posDef_symm hD), posDef_mulVec_inv hD]
    have h2 : dotProduct (D⁻¹.mulVec x) x = 1 := by
      rw [dotProduct_comm]; exact hx
    rw [h1, h2, dotProduct_comm Z x]
    ring
  linarith

/-! ### Cross product identities and the 2D adjugate formula -/

theorem cross3_dot_self_left (u v : Fin 3 → ℝ) : dotProduct u (cross3 u v) = 0 := by
  simp only [dotProduct, Fin.sum_univ_three, cross3]; ring

theorem cross3_dot_self_right (u v : Fin 3 → ℝ) : dotProduct v (cross3 u v) = 0 := by
  simp only [dotProduct, Fin.sum_univ_three, cross3]; ring

theorem cross3_dot_cross3 (a b c d : Fin 3 → ℝ) :
    dotProduct (cross3 a b) (cross3 c d) =
      dotProduct a c * dotProduct b d - dotProduct a d * dotProduct b c := by
  simp only [dotProduct, Fin.sum_univ_three, cross3]; ring

theorem cross3_cross3_left (u v : Fin 3 → ℝ) :
    cross3 u (cross3 u v) = dotProduct u v • u - dotProduct u u • v := by
  ext i
  fin_cases i <;> simp [cross3, dotProduct, Fin.sum_univ_three] <;> ring

theorem cross3_det (a b c : Fin 3 → ℝ) :
    (Matrix.of ![a, b, c]).det = dotProduct (cross3 a b) c := by
  simp [Matrix.det_fin_three, cross3, dotProduct, Fin.sum_univ_three]
  ring

/-- Orthonormal tangent basis decomposition: if `(V, N, U)` is an orthonormal basis of `ℝ³`,
then `w = (w·V) V + (w·N) N + (w·U) U`. -/
theorem orthonorm3_expand {V N U : Fin 3 → ℝ}
    (hVV : dotProduct V V = 1) (hNN : dotProduct N N = 1) (hUU : dotProduct U U = 1)
    (hVN : dotProduct V N = 0) (hVU : dotProduct V U = 0) (hNU : dotProduct N U = 0)
    (w : Fin 3 → ℝ) :
    w = dotProduct w V • V + dotProduct w N • N + dotProduct w U • U := by
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![V, N, U]
  have hPPt : P * Pᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Matrix.mul_apply, Fin.sum_univ_three] <;>
      simp only [dotProduct, Fin.sum_univ_three] at hVV hNN hUU hVN hVU hNU <;>
      linarith
  have hPtP : Pᵀ * P = 1 := mul_eq_one_comm.mp hPPt
  have hw := congr_fun (congrArg (fun M => Matrix.mulVec M w) hPtP)
  ext i
  have hi := hw i
  simp only [Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at hi
  rw [← hi]
  simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- **Section 3.1 determinant & 2D adjugate identities**:
for any `x ∈ E(D)` and oriented orthonormal tangent frame `(V, N)` with `N = U(x) × V`:
1. `det D = H(x)⁻² * ((V·LV)(N·LN) - (V·LN)²)` (so `K(x) = det(D⁻¹)/H⁴ = 1/(H² det(L|_T))`),
2. `N·LN = (det D) H(x)² (D⁻¹ V · V)`,
3. `-V·LN = (det D) H(x)² (D⁻¹ V · N)`,
4. `V·LV = (det D) H(x)² (D⁻¹ N · N)`. -/
theorem ell_det_and_adjugate {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.PosDef)
    {x V N : Fin 3 → ℝ} (hx : x ∈ ellipsoidSet D)
    (hV_tan : IsTangentToEllipsoid D x V) (hN_tan : IsTangentToEllipsoid D x N)
    (hV_unit : dotProduct V V = 1) (hN_unit : dotProduct N N = 1)
    (hVN : dotProduct V N = 0) (_hN_rot : N = ellQuarterTurn D x V) :
    D.det = (ellH D x)⁻¹ ^ 2 *
      (dotProduct V ((ellL D x).mulVec V) * dotProduct N ((ellL D x).mulVec N) -
        (dotProduct V ((ellL D x).mulVec N)) ^ 2) ∧
    dotProduct N ((ellL D x).mulVec N) =
      D.det * (ellH D x) ^ 2 * dotProduct (D⁻¹.mulVec V) V ∧
    -(dotProduct V ((ellL D x).mulVec N)) =
      D.det * (ellH D x) ^ 2 * dotProduct (D⁻¹.mulVec V) N ∧
    dotProduct V ((ellL D x).mulVec V) =
      D.det * (ellH D x) ^ 2 * dotProduct (D⁻¹.mulVec N) N := by
  let U := ellU D x
  have hU_unit : dotProduct U U = 1 := ellU_unit hD hx
  have hVU : dotProduct V U = 0 := by rw [dotProduct_comm]; exact hV_tan
  have hNU : dotProduct N U = 0 := by rw [dotProduct_comm]; exact hN_tan
  have hLU : (ellL D x).mulVec U = 0 := ellL_mulVec_U hD hx
  have hUL : ∀ w, dotProduct U ((ellL D x).mulVec w) = 0 := fun w => by
    rw [dot_mulVec_symm (ellL_symm hD x), hLU, zero_dotProduct]
  have hLs : (ellL D x)ᵀ = ellL D x := ellL_symm hD x
  have hL12_symm : dotProduct N ((ellL D x).mulVec V) = dotProduct V ((ellL D x).mulVec N) := by
    rw [dot_mulVec_symm hLs, dotProduct_comm]
  -- Orthogonal matrix P with rows V, N, U
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![V, N, U]
  have hPPt : P * Pᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Matrix.mul_apply, Fin.sum_univ_three] <;>
      simp only [dotProduct, Fin.sum_univ_three] at hV_unit hN_unit hU_unit hVN hVU hNU <;>
      linarith
  have hdetP_sq : P.det * P.det = 1 := by
    have h1 := congrArg Matrix.det hPPt
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    exact h1
  -- Compute det(P * D * Pᵀ) explicitly via D = L + x xᵀ
  let L11 := dotProduct V ((ellL D x).mulVec V)
  let L12 := dotProduct V ((ellL D x).mulVec N)
  let L22 := dotProduct N ((ellL D x).mulVec N)
  let x1 := dotProduct V x
  let x2 := dotProduct N x
  let x3 := dotProduct U x
  have hx3 : x3 = (ellH D x)⁻¹ := ellU_dot_x hD hx
  have hPDPt : P * D * Pᵀ = Matrix.of
      ![![L11 + x1 * x1, L12 + x1 * x2, x1 * x3],
        ![L12 + x2 * x1, L22 + x2 * x2, x2 * x3],
        ![x3 * x1, x3 * x2, x3 * x3]] := by
    have hD_eq : ∀ u w : Fin 3 → ℝ,
        dotProduct u (D.mulVec w) = dotProduct u ((ellL D x).mulVec w) + dotProduct u x * dotProduct x w := by
      intro u w
      have h1 : D.mulVec w = (ellL D x).mulVec w + dotProduct x w • x := by
        rw [ellL_mulVec_apply]; abel
      rw [h1, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
    ext i j
    have hij : (P * D * Pᵀ) i j = dotProduct (P i) (D.mulVec (P j)) := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [hij, hD_eq]
    have hP0 : P 0 = V := rfl
    have hP1 : P 1 = N := rfl
    have hP2 : P 2 = U := rfl
    fin_cases i <;> fin_cases j <;>
      simp [hP0, hP1, hP2, L11, L12, L22, x1, x2, x3, hL12_symm, hLU, hUL,
        dotProduct_comm x V, dotProduct_comm x N, dotProduct_comm x U]
  have hdetD : D.det = x3 ^ 2 * (L11 * L22 - L12 ^ 2) := by
    have h1 : (P * D * Pᵀ).det = D.det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      calc P.det * D.det * P.det = (P.det * P.det) * D.det := by ring
        _ = 1 * D.det := by rw [hdetP_sq]
        _ = D.det := one_mul _
    rw [← h1, hPDPt, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hx3] at hdetD
  -- Now compute A = D⁻¹ restricted to T_x E via L (A V) = V, L (A N) = N!
  let a11 := dotProduct (D⁻¹.mulVec V) V
  let a12 := dotProduct (D⁻¹.mulVec V) N
  let a22 := dotProduct (D⁻¹.mulVec N) N
  have ha12_symm : dotProduct (D⁻¹.mulVec N) V = a12 := by
    dsimp [a12]
    rw [dotProduct_comm, dot_mulVec_symm (posDef_symm (posDef_inv_posDef hD))]
  have hAV_exp := orthonorm3_expand hV_unit hN_unit hU_unit hVN hVU hNU (D⁻¹.mulVec V)
  have hAN_exp := orthonorm3_expand hV_unit hN_unit hU_unit hVN hVU hNU (D⁻¹.mulVec N)
  have hLAV : (ellL D x).mulVec (D⁻¹.mulVec V) = V := ellL_mulVec_A hD hx hV_tan
  have hLAN : (ellL D x).mulVec (D⁻¹.mulVec N) = N := ellL_mulVec_A hD hx hN_tan
  -- Dot hLAV and hLAN with V and N to get the 2x2 matrix inverse relation L_T * A_T = I₂
  have hLAV_exp : V = a11 • (ellL D x).mulVec V + a12 • (ellL D x).mulVec N := by
    calc V = (ellL D x).mulVec (D⁻¹.mulVec V) := hLAV.symm
      _ = (ellL D x).mulVec (a11 • V + a12 • N + dotProduct (D⁻¹.mulVec V) U • U) := by
          rw [← hAV_exp]
      _ = a11 • (ellL D x).mulVec V + a12 • (ellL D x).mulVec N := by
          simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hLU, smul_zero, add_zero]
  have hLAN_exp : N = a12 • (ellL D x).mulVec V + a22 • (ellL D x).mulVec N := by
    calc N = (ellL D x).mulVec (D⁻¹.mulVec N) := hLAN.symm
      _ = (ellL D x).mulVec (a12 • V + a22 • N + dotProduct (D⁻¹.mulVec N) U • U) := by
          rw [← ha12_symm, ← hAN_exp]
      _ = a12 • (ellL D x).mulVec V + a22 • (ellL D x).mulVec N := by
          simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hLU, smul_zero, add_zero]
  have heq11 : a11 * L11 + a12 * L12 = 1 := by
    have h := congrArg (fun w => dotProduct V w) hLAV_exp
    simpa [hV_unit, dotProduct_add, dotProduct_smul, smul_eq_mul, L11, L12] using h.symm
  have heq12 : a11 * L12 + a12 * L22 = 0 := by
    have h := congrArg (fun w => dotProduct N w) hLAV_exp
    rw [dotProduct_comm N V, hVN] at h
    simpa [dotProduct_add, dotProduct_smul, smul_eq_mul, L12, L22, hL12_symm] using h.symm
  have heq21 : a12 * L11 + a22 * L12 = 0 := by
    have h := congrArg (fun w => dotProduct V w) hLAN_exp
    rw [hVN] at h
    simpa [dotProduct_add, dotProduct_smul, smul_eq_mul, L11, L12] using h.symm
  have heq22 : a12 * L12 + a22 * L22 = 1 := by
    have h := congrArg (fun w => dotProduct N w) hLAN_exp
    simpa [hN_unit, dotProduct_add, dotProduct_smul, smul_eq_mul, L12, L22, hL12_symm] using h.symm
  have hH_ne : ellH D x ≠ 0 := (ellH_pos hD hx).ne'
  have hdetL : L11 * L22 - L12 ^ 2 = D.det * (ellH D x) ^ 2 := by
    have : (ellH D x)⁻¹ ^ 2 * (ellH D x) ^ 2 = 1 := by field_simp [hH_ne]
    calc L11 * L22 - L12 ^ 2 = ((ellH D x)⁻¹ ^ 2 * (L11 * L22 - L12 ^ 2)) * (ellH D x) ^ 2 := by
          rw [mul_assoc, mul_comm (L11 * L22 - L12 ^ 2), ← mul_assoc, this, one_mul]
      _ = D.det * (ellH D x) ^ 2 := by rw [← hdetD]
  refine ⟨hdetD, ?_, ?_, ?_⟩
  · rw [← hdetL]
    linear_combination -L22 * heq11 + L12 * heq12
  · rw [← hdetL]
    linear_combination L12 * heq11 - L11 * heq12
  · rw [← hdetL]
    linear_combination -L11 * heq22 + L12 * heq21

/-! ### Geodesic ODEs on the ellipsoid: `F' = 0`, `B' = x·N`, `∂_θ F = 2(B y' - B' y)`, and weight `w = K/F` -/

/-- Coordinate projection of `HasDerivAt` for `Fin 3 → ℝ`. -/
theorem hasDerivAt_proj3 {u : ℝ → (Fin 3 → ℝ)} {u' : Fin 3 → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (i : Fin 3) :
    HasDerivAt (fun s => u s i) (u' i) t :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivAt t hu

/-- Componentwise constructor of `HasDerivAt` for `Fin 3 → ℝ`. -/
theorem hasDerivAt_pi3 {u : ℝ → (Fin 3 → ℝ)} {u' : Fin 3 → ℝ} {t : ℝ}
    (hu : ∀ i : Fin 3, HasDerivAt (fun s => u s i) (u' i) t) :
    HasDerivAt u u' t := by
  have h := hasFDerivAt_pi.mpr (fun i => (hu i).hasFDerivAt)
  rw [hasDerivAt_iff_hasFDerivAt]
  convert h using 1
  ext i
  simp

/-- Helper: differentiating `t ↦ u(t) · v(t)` on `Fin 3 → ℝ`. -/
theorem hasDerivAt_dotProduct3 {u v : ℝ → (Fin 3 → ℝ)} {u' v' : Fin 3 → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => dotProduct (u s) (v s))
      (dotProduct u' (v t) + dotProduct (u t) v') t := by
  have hcoord : ∀ i : Fin 3,
      HasDerivAt (fun s => u s i * v s i) (u' i * v t i + u t i * v' i) t :=
    fun i => (hasDerivAt_proj3 hu i).mul (hasDerivAt_proj3 hv i)
  have hsum := ((hcoord 0).add (hcoord 1)).add (hcoord 2)
  convert hsum using 1
  · ext s; simp [dotProduct, Fin.sum_univ_three]
  · simp [dotProduct, Fin.sum_univ_three]; ring

/-- Helper: differentiating `t ↦ M.mulVec (v t)` for a constant matrix `M`. -/
theorem hasDerivAt_mulVec3 (M : Matrix (Fin 3) (Fin 3) ℝ) {v : ℝ → (Fin 3 → ℝ)} {v' : Fin 3 → ℝ}
    {t : ℝ} (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => M.mulVec (v s)) (M.mulVec v') t := by
  apply hasDerivAt_pi3
  intro i
  have h1 : ∀ j : Fin 3, HasDerivAt (fun s => M i j * v s j) (M i j * v' j) t :=
    fun j => (hasDerivAt_proj3 hv j).const_mul (M i j)
  have hsum := ((h1 0).add (h1 1)).add (h1 2)
  convert hsum using 1
  · ext s; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Along any geodesic on `E(D)`, `F(t) = N(t) · L(γ(t)) N(t)` is constant (`F' = 0`),
strictly positive, and `B(t) = -V(t) · L(γ(t)) N(t)` has derivative `B'(t) = γ(t) · N(t)`. -/
theorem ell_F_const_and_B_deriv
    {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.PosDef)
    {p : Fin 3 → ℝ} (sys : EllipsoidGeodesicSystem D p) (θ : ℝ) :
    (∀ t, dotProduct (sys.N t θ) ((ellL D (sys.γ t θ)).mulVec (sys.N t θ)) = ellF D sys θ) ∧
    0 < ellF D sys θ ∧
    (∀ t, HasDerivAt (fun s => ellB D sys s θ) (dotProduct (sys.γ t θ) (sys.N t θ)) t) := by
  -- First prove F'(t) = 0 for all t
  have hF_deriv : ∀ t, HasDerivAt
      (fun s => dotProduct (sys.N s θ) ((ellL D (sys.γ s θ)).mulVec (sys.N s θ))) 0 t := by
    intro t
    obtain ⟨τ, hN'⟩ := sys.hN_deriv_t t θ
    have hγ' := sys.hγ_deriv_t t θ
    have hD_part := hasDerivAt_dotProduct3 hN' (hasDerivAt_mulVec3 D hN')
    have hxn := hasDerivAt_dotProduct3 hγ' hN'
    have hsq := hxn.pow 2
    have hsub := hD_part.sub hsq
    have hfun : (fun s => dotProduct (sys.N s θ) ((ellL D (sys.γ s θ)).mulVec (sys.N s θ))) =
        (fun s => dotProduct (sys.N s θ) (D.mulVec (sys.N s θ)) -
          (dotProduct (sys.γ s θ) (sys.N s θ)) ^ 2) := by
      ext s
      rw [ellL_mulVec_apply, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        dotProduct_comm (sys.N s θ) (sys.γ s θ)]
      ring
    rw [hfun]
    have hLU : (ellL D (sys.γ t θ)).mulVec (ellU D (sys.γ t θ)) = 0 :=
      ellL_mulVec_U hD (sys.hγ_mem t θ)
    have hNU : dotProduct (sys.N t θ) (ellU D (sys.γ t θ)) = 0 := by
      rw [dotProduct_comm]; exact sys.hN_tan t θ
    have hVN : dotProduct (sys.V t θ) (sys.N t θ) = 0 := sys.hVN_orth t θ
    have hULN : dotProduct (ellU D (sys.γ t θ)) ((ellL D (sys.γ t θ)).mulVec (sys.N t θ)) = 0 := by
      rw [dot_mulVec_symm (ellL_symm hD _), hLU, zero_dotProduct]
    have hU_DN : dotProduct (ellU D (sys.γ t θ)) (D.mulVec (sys.N t θ)) =
        dotProduct (ellU D (sys.γ t θ)) (sys.γ t θ) * dotProduct (sys.γ t θ) (sys.N t θ) := by
      have h1 : dotProduct (ellU D (sys.γ t θ)) ((ellL D (sys.γ t θ)).mulVec (sys.N t θ)) = 0 := hULN
      rw [ellL_mulVec_apply, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h1
      linarith
    have hval :
        dotProduct (τ • ellU D (sys.γ t θ)) (D.mulVec (sys.N t θ)) +
        dotProduct (sys.N t θ) (D.mulVec (τ • ellU D (sys.γ t θ))) -
        (↑(2 : ℕ) * dotProduct (sys.γ t θ) (sys.N t θ) ^ (2 - 1) *
          (dotProduct (sys.V t θ) (sys.N t θ) + dotProduct (sys.γ t θ) (τ • ellU D (sys.γ t θ)))) = 0 := by
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul,
        dot_mulVec_symm (posDef_symm hD) (sys.N t θ) (ellU D (sys.γ t θ)),
        dotProduct_comm (D.mulVec (sys.N t θ)), hU_DN, hVN,
        dotProduct_comm (sys.γ t θ) (ellU D (sys.γ t θ))]
      norm_num
      ring
    rwa [hval] at hsub
  have hF_const : ∀ t, dotProduct (sys.N t θ) ((ellL D (sys.γ t θ)).mulVec (sys.N t θ)) = ellF D sys θ := by
    intro t
    have hc := is_const_of_deriv_eq_zero (fun s => (hF_deriv s).differentiableAt)
      (fun s => (hF_deriv s).deriv) t 0
    simpa [ellF, sys.hγ_zero θ] using hc
  have hF_pos : 0 < ellF D sys θ := by
    have hN0_ne : sys.N 0 θ ≠ 0 := by
      intro h0; have := sys.hN_unit 0 θ; rw [h0, dotProduct_zero] at this; norm_num at this
    have h1 := ellL_pos_on_tangent hD (sys.hγ_mem 0 θ) (sys.hN_tan 0 θ) hN0_ne
    simpa [ellF, sys.hγ_zero θ] using h1
  -- Next prove B'(t) = γ(t) · N(t)
  have hB_deriv : ∀ t, HasDerivAt (fun s => ellB D sys s θ) (dotProduct (sys.γ t θ) (sys.N t θ)) t := by
    intro t
    obtain ⟨κ, hV'⟩ := sys.hV_deriv_t t θ
    obtain ⟨τ, hN'⟩ := sys.hN_deriv_t t θ
    have hγ' := sys.hγ_deriv_t t θ
    have hD_part := hasDerivAt_dotProduct3 hV' (hasDerivAt_mulVec3 D hN')
    have hxv := hasDerivAt_dotProduct3 hγ' hV'
    have hxn := hasDerivAt_dotProduct3 hγ' hN'
    have hprod := hxv.mul hxn
    have htot := hprod.sub hD_part
    have hfun : (fun s => ellB D sys s θ) =
        (fun s => dotProduct (sys.γ s θ) (sys.V s θ) * dotProduct (sys.γ s θ) (sys.N s θ) -
          dotProduct (sys.V s θ) (D.mulVec (sys.N s θ))) := by
      ext s
      dsimp [ellB]
      rw [ellL_mulVec_apply, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        dotProduct_comm (sys.V s θ) (sys.γ s θ)]
      ring
    rw [hfun]
    have hLU := ellL_mulVec_U hD (sys.hγ_mem t θ)
    have hU_DN : dotProduct (ellU D (sys.γ t θ)) (D.mulVec (sys.N t θ)) =
        dotProduct (ellU D (sys.γ t θ)) (sys.γ t θ) * dotProduct (sys.γ t θ) (sys.N t θ) := by
      have h1 : dotProduct (ellU D (sys.γ t θ)) ((ellL D (sys.γ t θ)).mulVec (sys.N t θ)) = 0 := by
        rw [dot_mulVec_symm (ellL_symm hD _), hLU, zero_dotProduct]
      rw [ellL_mulVec_apply, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h1
      linarith
    have hU_DV : dotProduct (ellU D (sys.γ t θ)) (D.mulVec (sys.V t θ)) =
        dotProduct (ellU D (sys.γ t θ)) (sys.γ t θ) * dotProduct (sys.γ t θ) (sys.V t θ) := by
      have h1 : dotProduct (ellU D (sys.γ t θ)) ((ellL D (sys.γ t θ)).mulVec (sys.V t θ)) = 0 := by
        rw [dot_mulVec_symm (ellL_symm hD _), hLU, zero_dotProduct]
      rw [ellL_mulVec_apply, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h1
      linarith
    have hval :
        (dotProduct (sys.V t θ) (sys.V t θ) + dotProduct (sys.γ t θ) (κ • ellU D (sys.γ t θ))) *
          dotProduct (sys.γ t θ) (sys.N t θ) +
        dotProduct (sys.γ t θ) (sys.V t θ) *
          (dotProduct (sys.V t θ) (sys.N t θ) + dotProduct (sys.γ t θ) (τ • ellU D (sys.γ t θ))) -
        (dotProduct (κ • ellU D (sys.γ t θ)) (D.mulVec (sys.N t θ)) +
          dotProduct (sys.V t θ) (D.mulVec (τ • ellU D (sys.γ t θ)))) =
        dotProduct (sys.γ t θ) (sys.N t θ) := by
      rw [sys.hV_unit t θ, sys.hVN_orth t θ, Matrix.mulVec_smul, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        dot_mulVec_symm (posDef_symm hD) (sys.V t θ) (ellU D (sys.γ t θ)),
        dotProduct_comm (D.mulVec (sys.V t θ)), hU_DN, hU_DV,
        dotProduct_comm (sys.γ t θ) (ellU D (sys.γ t θ))]
      ring
    rwa [hval] at htot
  exact ⟨hF_const, hF_pos, hB_deriv⟩

/-- Ambient Wronskian identity on the ellipsoid:
`∂_θ F(θ) = 2 (B(t, θ) y'(t, θ) - B'(t, θ) y(t, θ))` for all `t, θ`. -/
theorem ell_wronskian
    {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.PosDef)
    {p : Fin 3 → ℝ} (sys : EllipsoidGeodesicSystem D p) (t θ : ℝ) :
    HasDerivAt (ellF D sys)
      (2 * (ellB D sys t θ * deriv (fun s => sys.y s θ) t -
        deriv (fun s => ellB D sys s θ) t * sys.y t θ)) θ := by
  have hF_eq : ellF D sys =
      fun φ => dotProduct (sys.N t φ) (D.mulVec (sys.N t φ)) -
        (dotProduct (sys.γ t φ) (sys.N t φ)) ^ 2 := by
    ext φ
    rw [← (ell_F_const_and_B_deriv hD sys φ).1 t, ellL_mulVec_apply, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, dotProduct_comm (sys.N t φ) (sys.γ t φ)]
    ring
  rw [hF_eq]
  obtain ⟨c, hN'⟩ := sys.hN_deriv_θ t θ
  have hγ' := sys.hγ_deriv_θ t θ
  have hD_part := hasDerivAt_dotProduct3 hN' (hasDerivAt_mulVec3 D hN')
  have hxn := hasDerivAt_dotProduct3 hγ' hN'
  have htot := hD_part.sub (hxn.pow 2)
  have hB' : deriv (fun s => ellB D sys s θ) t = dotProduct (sys.γ t θ) (sys.N t θ) :=
    ((ell_F_const_and_B_deriv hD sys θ).2.2 t).deriv
  have hLU := ellL_mulVec_U hD (sys.hγ_mem t θ)
  have hU_DN : dotProduct (ellU D (sys.γ t θ)) (D.mulVec (sys.N t θ)) =
      dotProduct (ellU D (sys.γ t θ)) (sys.γ t θ) * dotProduct (sys.γ t θ) (sys.N t θ) := by
    have h1 : dotProduct (ellU D (sys.γ t θ)) ((ellL D (sys.γ t θ)).mulVec (sys.N t θ)) = 0 := by
      rw [dot_mulVec_symm (ellL_symm hD _), hLU, zero_dotProduct]
    rw [ellL_mulVec_apply, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h1
    linarith
  have hB_exp : ellB D sys t θ =
      dotProduct (sys.γ t θ) (sys.V t θ) * dotProduct (sys.γ t θ) (sys.N t θ) -
        dotProduct (sys.V t θ) (D.mulVec (sys.N t θ)) := by
    dsimp [ellB]
    rw [ellL_mulVec_apply, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (sys.V t θ) (sys.γ t θ)]
    ring
  have hval :
      dotProduct (-(deriv (fun s => sys.y s θ) t) • sys.V t θ + c • ellU D (sys.γ t θ))
        (D.mulVec (sys.N t θ)) +
      dotProduct (sys.N t θ)
        (D.mulVec (-(deriv (fun s => sys.y s θ) t) • sys.V t θ + c • ellU D (sys.γ t θ))) -
      ↑(2 : ℕ) * dotProduct (sys.γ t θ) (sys.N t θ) ^ (2 - 1) *
        (dotProduct (sys.y t θ • sys.N t θ) (sys.N t θ) +
          dotProduct (sys.γ t θ)
            (-(deriv (fun s => sys.y s θ) t) • sys.V t θ + c • ellU D (sys.γ t θ))) =
      2 * (ellB D sys t θ * deriv (fun s => sys.y s θ) t -
        deriv (fun s => ellB D sys s θ) t * sys.y t θ) := by
    rw [hB', hB_exp, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      sys.hN_unit t θ,
      dot_mulVec_symm (posDef_symm hD) (sys.N t θ) (sys.V t θ),
      dot_mulVec_symm (posDef_symm hD) (sys.N t θ) (ellU D (sys.γ t θ)),
      dotProduct_comm (D.mulVec (sys.N t θ)) (sys.V t θ),
      dotProduct_comm (D.mulVec (sys.N t θ)) (ellU D (sys.γ t θ)),
      hU_DN, dotProduct_comm (sys.γ t θ) (ellU D (sys.γ t θ))]
    norm_num
    ring
  rwa [hval] at htot

/-- Derivative of `H(γ(t, θ))` along the geodesic: `H'(t) = D⁻¹ U · V`. -/
theorem ellH_deriv_t
    {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.PosDef)
    {p : Fin 3 → ℝ} (sys : EllipsoidGeodesicSystem D p) (t θ : ℝ) :
    HasDerivAt (fun s => ellH D (sys.γ s θ))
      (dotProduct (D⁻¹.mulVec (ellU D (sys.γ t θ))) (sys.V t θ)) t := by
  have hγ' := sys.hγ_deriv_t t θ
  have hAγ' := hasDerivAt_mulVec3 D⁻¹ hγ'
  have hdot := hasDerivAt_dotProduct3 hAγ' hAγ'
  have hHpos := ellH_pos hD (sys.hγ_mem t θ)
  have hdot_ne : dotProduct (D⁻¹.mulVec (sys.γ t θ)) (D⁻¹.mulVec (sys.γ t θ)) ≠ 0 := by
    rw [← ellH_sq]; exact pow_ne_zero 2 hHpos.ne'
  have hsqrt := hdot.sqrt hdot_ne
  have hval :
      (dotProduct (D⁻¹.mulVec (sys.V t θ)) (D⁻¹.mulVec (sys.γ t θ)) +
        dotProduct (D⁻¹.mulVec (sys.γ t θ)) (D⁻¹.mulVec (sys.V t θ))) /
      (2 * Real.sqrt (dotProduct (D⁻¹.mulVec (sys.γ t θ)) (D⁻¹.mulVec (sys.γ t θ)))) =
      dotProduct (D⁻¹.mulVec (ellU D (sys.γ t θ))) (sys.V t θ) := by
    rw [← ellH, ellU, Matrix.mulVec_smul, smul_dotProduct, smul_eq_mul,
      dotProduct_comm (D⁻¹.mulVec (sys.V t θ)),
      dot_mulVec_symm (posDef_symm (posDef_inv_posDef hD)) (D⁻¹.mulVec (sys.γ t θ)) (sys.V t θ)]
    field_simp [hHpos.ne']
    ring
  rwa [hval] at hsqrt

/-- The fundamental ellipsoid weight identity `B K' + 4 B' K = F K_N`, so `w(t) = K(γ(t))/F`
satisfies `B w' + 4 B' w = K_N` everywhere along every geodesic! -/
theorem ell_weight_ode
    {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.PosDef)
    {p : Fin 3 → ℝ} (sys : EllipsoidGeodesicSystem D p) (t θ : ℝ) :
    let w : ℝ → ℝ := fun s => ellCurv D (sys.γ s θ) / ellF D sys θ
    HasDerivAt w
      (-(4 * D⁻¹.det / (ellH D (sys.γ t θ)) ^ 5) *
        dotProduct (D⁻¹.mulVec (ellU D (sys.γ t θ))) (sys.V t θ) / ellF D sys θ) t ∧
    ellB D sys t θ * deriv w t + 4 * deriv (fun s => ellB D sys s θ) t * w t =
      ellCurvDirDeriv D (sys.γ t θ) (sys.N t θ) := by
  intro w
  have hHpos := ellH_pos hD (sys.hγ_mem t θ)
  have hHne := hHpos.ne'
  have hF_all := ell_F_const_and_B_deriv hD sys θ
  have hFpos := hF_all.2.1
  have hFne := hFpos.ne'
  have hH' := ellH_deriv_t hD sys t θ
  have hK' : HasDerivAt (fun s => ellCurv D (sys.γ s θ))
      (-(4 * D⁻¹.det / (ellH D (sys.γ t θ)) ^ 5) *
        dotProduct (D⁻¹.mulVec (ellU D (sys.γ t θ))) (sys.V t θ)) t := by
    have hpow := (hH'.pow 4).inv (pow_ne_zero 4 hHne)
    have hmul := hpow.const_mul D⁻¹.det
    have hfun : (fun s => ellCurv D (sys.γ s θ)) = fun s => D⁻¹.det * ((ellH D (sys.γ s θ)) ^ 4)⁻¹ := by
      ext s; simp [ellCurv, div_eq_mul_inv]
    rw [hfun]
    have hval : D⁻¹.det * (-(↑(4 : ℕ) * (ellH D (sys.γ t θ)) ^ (4 - 1) *
        dotProduct (D⁻¹.mulVec (ellU D (sys.γ t θ))) (sys.V t θ)) /
        ((ellH D (sys.γ t θ)) ^ 4) ^ 2) =
        -(4 * D⁻¹.det / (ellH D (sys.γ t θ)) ^ 5) *
          dotProduct (D⁻¹.mulVec (ellU D (sys.γ t θ))) (sys.V t θ) := by
      norm_num
      field_simp [hHne]
    have hmul' : HasDerivAt (fun s => D⁻¹.det * ((ellH D (sys.γ s θ)) ^ 4)⁻¹)
        (D⁻¹.det * (-(↑(4 : ℕ) * (ellH D (sys.γ t θ)) ^ (4 - 1) *
          dotProduct (D⁻¹.mulVec (ellU D (sys.γ t θ))) (sys.V t θ)) /
          ((ellH D (sys.γ t θ)) ^ 4) ^ 2)) t := by
      simpa only [Pi.inv_apply, Pi.pow_apply] using hmul
    rwa [hval] at hmul'
  have hw' : HasDerivAt w
      (-(4 * D⁻¹.det / (ellH D (sys.γ t θ)) ^ 5) *
        dotProduct (D⁻¹.mulVec (ellU D (sys.γ t θ))) (sys.V t θ) / ellF D sys θ) t :=
    hK'.div_const (ellF D sys θ)
  refine ⟨hw', ?_⟩
  rw [hw'.deriv, (hF_all.2.2 t).deriv]
  -- Prove F * H_N - B * H' = -H * B' by expanding A U in the (V, N, U) frame
  let U := ellU D (sys.γ t θ)
  let V := sys.V t θ
  let N := sys.N t θ
  let H' := dotProduct (D⁻¹.mulVec U) V
  let HN := dotProduct (D⁻¹.mulVec U) N
  have hU_unit := ellU_unit hD (sys.hγ_mem t θ)
  have hVU : dotProduct V U = 0 := by rw [dotProduct_comm]; exact sys.hV_tan t θ
  have hNU : dotProduct N U = 0 := by rw [dotProduct_comm]; exact sys.hN_tan t θ
  have hAU_exp := orthonorm3_expand (sys.hV_unit t θ) (sys.hN_unit t θ) hU_unit
    (sys.hVN_orth t θ) hVU hNU (D⁻¹.mulVec U)
  have hLAU := ellL_mulVec_AU hD (sys.hγ_mem t θ)
  have hLU := ellL_mulVec_U hD (sys.hγ_mem t θ)
  have hN_LAU_1 : dotProduct N ((ellL D (sys.γ t θ)).mulVec (D⁻¹.mulVec U)) =
      -(ellH D (sys.γ t θ)) * dotProduct (sys.γ t θ) N := by
    rw [hLAU, dotProduct_sub, dotProduct_smul, smul_eq_mul, hNU, dotProduct_comm N]
    ring
  have hN_LAU_2 : dotProduct N ((ellL D (sys.γ t θ)).mulVec (D⁻¹.mulVec U)) =
      ellF D sys θ * HN - ellB D sys t θ * H' := by
    have hLU' : (ellL D (sys.γ t θ)).mulVec U = 0 := hLU
    have h1 : (ellL D (sys.γ t θ)).mulVec (D⁻¹.mulVec U) =
        H' • (ellL D (sys.γ t θ)).mulVec V + HN • (ellL D (sys.γ t θ)).mulVec N := by
      calc (ellL D (sys.γ t θ)).mulVec (D⁻¹.mulVec U)
          = (ellL D (sys.γ t θ)).mulVec (H' • V + HN • N + dotProduct (D⁻¹.mulVec U) U • U) := by
              rw [← hAU_exp]
        _ = H' • (ellL D (sys.γ t θ)).mulVec V + HN • (ellL D (sys.γ t θ)).mulVec N := by
              rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
                Matrix.mulVec_smul, hLU', smul_zero, add_zero]
    rw [h1, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      hF_all.1 t, dot_mulVec_symm (ellL_symm hD _), dotProduct_comm ((ellL D _).mulVec N)]
    dsimp [ellB]
    ring
  have hkey : ellF D sys θ * HN - ellB D sys t θ * H' =
      -(ellH D (sys.γ t θ)) * dotProduct (sys.γ t θ) N := by
    linarith
  dsimp [w, ellCurv, ellCurvDirDeriv]
  field_simp [hHne, hFne]
  dsimp only [U, V, N, H', HN] at hkey
  linear_combination D⁻¹.det * hkey

/-- **Exact ellipsoid variation formula `(eq:ellvariation)`** and positivity of `∫ K y^2 = ∫ (y')^2`. -/
theorem ell_variation_formula
    {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.PosDef)
    {p : Fin 3 → ℝ} (sys : EllipsoidGeodesicSystem D p)
    (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) :
    0 < ellF D sys θ ∧
    deriv (sys.T n) θ =
      (3 * deriv (ellF D sys) θ) /
        (2 * ellF D sys θ * (deriv (fun s => sys.y s θ) (sys.T n θ)) ^ 2) *
        (∫ t in (0 : ℝ)..(sys.T n θ), ellCurv D (sys.γ t θ) * (sys.y t θ) ^ 2) ∧
    (∫ t in (0 : ℝ)..(sys.T n θ), ellCurv D (sys.γ t θ) * (sys.y t θ) ^ 2) =
      (∫ t in (0 : ℝ)..(sys.T n θ), (deriv (fun s => sys.y s θ) t) ^ 2) ∧
    0 < ∫ t in (0 : ℝ)..(sys.T n θ), ellCurv D (sys.γ t θ) * (sys.y t θ) ^ 2 := by
  have hnth := sys.hT_nth n hn θ
  have hTpos : 0 < sys.T n θ := hnth.2.1
  have hF_all := ell_F_const_and_B_deriv hD sys θ
  have hFpos := hF_all.2.1
  have hFne := hFpos.ne'
  have hy'_ne : deriv (fun s => sys.y s θ) (sys.T n θ) ≠ 0 := hnth.2.2.1.2.2
  have hγ_cont : Continuous (fun t => sys.γ t θ) :=
    sys.hγ_cont_joint.comp (continuous_id.prodMk continuous_const)
  have hy_cont : Continuous (fun t => sys.y t θ) :=
    sys.hy_cont_joint.comp (continuous_id.prodMk continuous_const)
  have hy'_cont : Continuous (fun t => deriv (fun s => sys.y s θ) t) :=
    sys.hy_deriv_cont_joint.comp (continuous_id.prodMk continuous_const)
  have hH_cont : Continuous (fun t => ellH D (sys.γ t θ)) := by
    refine Continuous.sqrt ?_
    have hcoord : ∀ i : Fin 3, Continuous (fun t => D⁻¹.mulVec (sys.γ t θ) i) := fun i => by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      exact ((continuous_const.mul ((continuous_apply 0).comp hγ_cont)).add
        (continuous_const.mul ((continuous_apply 1).comp hγ_cont))).add
        (continuous_const.mul ((continuous_apply 2).comp hγ_cont))
    simp only [dotProduct, Fin.sum_univ_three]
    exact (((hcoord 0).mul (hcoord 0)).add ((hcoord 1).mul (hcoord 1))).add ((hcoord 2).mul (hcoord 2))
  have hK_cont : Continuous (fun t => ellCurv D (sys.γ t θ)) :=
    continuous_const.div (hH_cont.pow 4) (fun t => pow_ne_zero 4 (ellH_pos hD (sys.hγ_mem t θ)).ne')
  have hB'_cont : Continuous (fun t => deriv (fun s => ellB D sys s θ) t) := by
    have heq : (fun t => deriv (fun s => ellB D sys s θ) t) =
        fun t => dotProduct (sys.γ t θ) (sys.N t θ) :=
      funext fun t => (hF_all.2.2 t).deriv
    rw [heq]
    simp only [dotProduct, Fin.sum_univ_three]
    exact ((((continuous_apply 0).comp hγ_cont).mul ((continuous_apply 0).comp (sys.hN_cont_t θ))).add
      (((continuous_apply 1).comp hγ_cont).mul ((continuous_apply 1).comp (sys.hN_cont_t θ)))).add
      (((continuous_apply 2).comp hγ_cont).mul ((continuous_apply 2).comp (sys.hN_cont_t θ)))
  have hKN_int : IntervalIntegrable (fun t => ellCurvDirDeriv D (sys.γ t θ) (sys.N t θ) * (sys.y t θ) ^ 3)
      volume 0 (sys.T n θ) :=
    ((sys.hKN_cont_t θ).mul (hy_cont.pow 3)).intervalIntegrable 0 (sys.T n θ)
  have hangle := lem_variation_angle hTpos (sys.hy_zero θ) hnth.2.2.1.1
    (fun t _ => sys.hy_diff_t t θ) (fun t _ => sys.hy_deriv_diff_t t θ)
    (fun t _ => sys.hy_jacobi t θ)
    (sys.hz_zero θ) (sys.hz_deriv_zero θ) (sys.hT_ift n hn θ)
    (fun t _ => sys.hz_diff_t t θ) (fun t _ => sys.hz_deriv_diff_t t θ)
    (fun t _ => sys.hz_ode t θ) hKN_int
  have hwronsk : ∀ t ∈ Icc (0 : ℝ) (sys.T n θ),
      deriv (ellF D sys) θ = 2 * (ellB D sys t θ * deriv (fun s => sys.y s θ) t -
        deriv (fun s => ellB D sys s θ) t * sys.y t θ) :=
    fun t _ => (ell_wronskian hD sys t θ).deriv
  let w : ℝ → ℝ := fun t => ellCurv D (sys.γ t θ) / ellF D sys θ
  have hdw_cont : Continuous (deriv w) := by
    have hdw_eq : deriv w = fun t =>
        -(4 * D⁻¹.det / (ellH D (sys.γ t θ)) ^ 5) *
          dotProduct (D⁻¹.mulVec (ellU D (sys.γ t θ))) (sys.V t θ) / ellF D sys θ :=
      funext fun t => (ell_weight_ode hD sys t θ).1.deriv
    rw [hdw_eq]
    have hU_cont : Continuous (fun t => ellU D (sys.γ t θ)) := by
      refine (hH_cont.inv₀ fun t => (ellH_pos hD (sys.hγ_mem t θ)).ne').smul ?_
      rw [continuous_pi_iff]
      intro i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      exact ((continuous_const.mul ((continuous_apply 0).comp hγ_cont)).add
        (continuous_const.mul ((continuous_apply 1).comp hγ_cont))).add
        (continuous_const.mul ((continuous_apply 2).comp hγ_cont))
    have hAU_cont : ∀ i : Fin 3, Continuous (fun t => D⁻¹.mulVec (ellU D (sys.γ t θ)) i) := fun i => by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      exact ((continuous_const.mul ((continuous_apply 0).comp hU_cont)).add
        (continuous_const.mul ((continuous_apply 1).comp hU_cont))).add
        (continuous_const.mul ((continuous_apply 2).comp hU_cont))
    have hAU_V_cont : Continuous (fun t => dotProduct (D⁻¹.mulVec (ellU D (sys.γ t θ))) (sys.V t θ)) := by
      simp only [dotProduct, Fin.sum_univ_three]
      exact (((hAU_cont 0).mul ((continuous_apply 0).comp (sys.hV_cont_t θ))).add
        ((hAU_cont 1).mul ((continuous_apply 1).comp (sys.hV_cont_t θ)))).add
        ((hAU_cont 2).mul ((continuous_apply 2).comp (sys.hV_cont_t θ)))
    exact (((continuous_const.div (hH_cont.pow 5)
      (fun t => pow_ne_zero 5 (ellH_pos hD (sys.hγ_mem t θ)).ne')).neg.mul hAU_V_cont).div_const _)
  have hw_sat : SatisfiesWeightODE (fun s => ellB D sys s θ)
      (fun s => ellCurvDirDeriv D (sys.γ s θ) (sys.N s θ)) w (sys.T n θ) ∅ := by
    refine ⟨(hK_cont.div_const _).continuousOn, fun a b ha hab hb _ => ?_⟩
    refine ⟨deriv w, hdw_cont.intervalIntegrable a b, fun x _ => ?_,
      Eventually.of_forall fun t => (ell_weight_ode hD sys t θ).2⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := w) (f' := deriv w) (a := a) (b := x)
      (fun t _ => (ell_weight_ode hD sys t θ).1.deriv ▸ (ell_weight_ode hD sys t θ).1)
      (hdw_cont.intervalIntegrable a x)
    exact hftc.symm
  have hsign := lem_variation_weight hTpos (sys.hy_zero θ) hnth.2.2.1.1
    (fun t _ => sys.hy_diff_t t θ) hy'_cont.continuousOn
    (fun t _ => (hF_all.2.2 t).differentiableAt) hB'_cont.continuousOn
    hKN_int hangle hwronsk hw_sat
  have hint_w : (∫ t in (0 : ℝ)..(sys.T n θ), w t * (sys.y t θ) ^ 2) =
      (∫ t in (0 : ℝ)..(sys.T n θ), ellCurv D (sys.γ t θ) * (sys.y t θ) ^ 2) / ellF D sys θ := by
    have heq : (fun t => w t * (sys.y t θ) ^ 2) =
        fun t => (ellCurv D (sys.γ t θ) * (sys.y t θ) ^ 2) / ellF D sys θ := by
      ext t; dsimp [w]; ring
    rw [heq, intervalIntegral.integral_div]
  rw [hint_w] at hsign
  have hformula : deriv (sys.T n) θ =
      (3 * deriv (ellF D sys) θ) /
        (2 * ellF D sys θ * (deriv (fun s => sys.y s θ) (sys.T n θ)) ^ 2) *
        (∫ t in (0 : ℝ)..(sys.T n θ), ellCurv D (sys.γ t θ) * (sys.y t θ) ^ 2) := by
    have hsq_ne : (deriv (fun s => sys.y s θ) (sys.T n θ)) ^ 2 ≠ 0 := pow_ne_zero 2 hy'_ne
    field_simp [hsq_ne, hFne] at hsign ⊢
    linarith
  have hKy2 := integral_K_y_sq_eq_deriv_sq hTpos (sys.hy_zero θ) (sys.hy_deriv_zero θ)
    hnth.2.2.1.1 (fun t _ => sys.hy_diff_t t θ) (fun t _ => sys.hy_deriv_diff_t t θ)
    hy'_cont.continuousOn hK_cont.continuousOn (fun t _ => sys.hy_jacobi t θ)
  exact ⟨hFpos, hformula, hKy2.1, hKy2.2⟩

/-- **Ellipsoid cusp count, ordinariness, principal-direction identification, and umbilic constancy.** -/
theorem ell_cusp_count_and_umbilic
    {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.PosDef)
    {p : Fin 3 → ℝ} (hp : p ∈ ellipsoidSet D)
    (sys : EllipsoidGeodesicSystem D p) :
    (¬ IsUmbilic D p → ∀ n : ℕ, 1 ≤ n →
      {θ ∈ Ico (0 : ℝ) (2 * Real.pi) | deriv (sys.T n) θ = 0} =
        {θ ∈ Ico (0 : ℝ) (2 * Real.pi) | IsPrincipalDir D p (sys.V 0 θ)} ∧
      {θ ∈ Ico (0 : ℝ) (2 * Real.pi) | deriv (sys.T n) θ = 0}.Finite ∧
      {θ ∈ Ico (0 : ℝ) (2 * Real.pi) | deriv (sys.T n) θ = 0}.ncard = 4 ∧
      (∀ θ ∈ Ico (0 : ℝ) (2 * Real.pi), deriv (sys.T n) θ = 0 →
        IsOrdinaryCuspParam (sys.T n) sys.y θ)) ∧
    (IsUmbilic D p → ∀ n : ℕ, 1 ≤ n →
      (∀ θ₁ θ₂ : ℝ, sys.T n θ₁ = sys.T n θ₂) ∧
      ∃ q : Fin 3 → ℝ, ∀ θ : ℝ, sys.γ (sys.T n θ) θ = q) := by
  -- Express ellF D sys θ as a quadratic form in (cos θ, sin θ)
  let a := dotProduct sys.e₂ ((ellL D p).mulVec sys.e₂)
  let b := -(dotProduct sys.e₁ ((ellL D p).mulVec sys.e₂))
  let c := dotProduct sys.e₁ ((ellL D p).mulVec sys.e₁)
  have hLs := ellL_symm hD p
  have hL12 : dotProduct sys.e₂ ((ellL D p).mulVec sys.e₁) =
      dotProduct sys.e₁ ((ellL D p).mulVec sys.e₂) := by
    rw [dot_mulVec_symm hLs, dotProduct_comm]
  have hF_quad : ellF D sys = fun θ =>
      a * (Real.cos θ) ^ 2 + 2 * b * Real.cos θ * Real.sin θ + c * (Real.sin θ) ^ 2 := by
    ext θ
    dsimp [ellF, a, b, c]
    rw [sys.hN_zero θ, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hL12]
    ring
  have hquad := four_simple_zeros_of_quadForm a b c
  -- Relate F'(θ) = 0 to IsPrincipalDir D p (V 0 θ) via B(0, θ) = (det D) H^2 (A V₀ · N₀)!
  have hF'_eq_2B : ∀ θ, deriv (ellF D sys) θ = 2 * ellB D sys 0 θ := by
    intro θ
    have hw := (ell_wronskian hD sys 0 θ).deriv
    rw [sys.hy_zero θ, sys.hy_deriv_zero θ, mul_one, mul_zero, sub_zero] at hw
    exact hw
  have hB0_eq_II : ∀ θ, ellB D sys 0 θ =
      D.det * (ellH D p) ^ 3 * ellSecondFund D p (sys.V 0 θ) (sys.N 0 θ) := by
    intro θ
    have hadj := ell_det_and_adjugate hD hp
      (by simpa [sys.hγ_zero θ] using sys.hV_tan 0 θ)
      (by simpa [sys.hγ_zero θ] using sys.hN_tan 0 θ)
      (sys.hV_unit 0 θ) (sys.hN_unit 0 θ) (sys.hVN_orth 0 θ)
      (by simpa [sys.hγ_zero θ] using sys.hN_rot 0 θ)
    have hHne := (ellH_pos hD hp).ne'
    have h1 : ellB D sys 0 θ = D.det * (ellH D p) ^ 2 * dotProduct (D⁻¹.mulVec (sys.V 0 θ)) (sys.N 0 θ) := by
      simpa [ellB, sys.hγ_zero θ] using hadj.2.2.1
    rw [h1, ellSecondFund]
    field_simp [hHne]
  have hF'_zero_iff_princ : ∀ θ, deriv (ellF D sys) θ = 0 ↔ IsPrincipalDir D p (sys.V 0 θ) := by
    intro θ
    have hdet_ne : D.det ≠ 0 := (posDef_det_pos hD).ne'
    have hH_ne : ellH D p ≠ 0 := (ellH_pos hD hp).ne'
    rw [hF'_eq_2B θ, hB0_eq_II θ]
    have hrot : ellQuarterTurn D p (sys.V 0 θ) = sys.N 0 θ := by
      simpa [sys.hγ_zero θ] using (sys.hN_rot 0 θ).symm
    constructor
    · intro h0
      refine ⟨by simpa [sys.hγ_zero θ] using sys.hV_tan 0 θ, sys.hV_unit 0 θ, ?_⟩
      rw [hrot]
      have hmul : (2 * (D.det * (ellH D p) ^ 3)) * ellSecondFund D p (sys.V 0 θ) (sys.N 0 θ) = 0 := by
        linarith
      exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
    · intro hP
      rw [← hrot, hP.2.2]
      ring
  -- Equivalence: IsUmbilic D p ↔ a = c ∧ b = 0
  have humbilic_iff : IsUmbilic D p ↔ a = c ∧ b = 0 := by
    have hadj0 := ell_det_and_adjugate hD hp sys.he₁_tan sys.he₂_tan
      sys.he₁_unit sys.he₂_unit sys.he₁₂_orth sys.he₂_rot
    have hHpos := ellH_pos hD hp
    have hdet_pos := posDef_det_pos hD
    have hscale : 0 < D.det * (ellH D p) ^ 3 := by positivity
    have hU_unit := ellU_unit hD hp
    have h1U : dotProduct sys.e₁ (ellU D p) = 0 := by rw [dotProduct_comm]; exact sys.he₁_tan
    have h2U : dotProduct sys.e₂ (ellU D p) = 0 := by rw [dotProduct_comm]; exact sys.he₂_tan
    constructor
    · rintro ⟨k, hk⟩
      have h11 := hk sys.e₁ sys.e₁ sys.he₁_tan sys.he₁_tan
      have h22 := hk sys.e₂ sys.e₂ sys.he₂_tan sys.he₂_tan
      have h12 := hk sys.e₁ sys.e₂ sys.he₁_tan sys.he₂_tan
      rw [sys.he₁_unit, mul_one, ellSecondFund] at h11
      rw [sys.he₂_unit, mul_one, ellSecondFund] at h22
      rw [sys.he₁₂_orth, mul_zero, ellSecondFund] at h12
      have ha11 : dotProduct (D⁻¹.mulVec sys.e₁) sys.e₁ = k * ellH D p :=
        (div_eq_iff hHpos.ne').mp h11
      have ha22 : dotProduct (D⁻¹.mulVec sys.e₂) sys.e₂ = k * ellH D p :=
        (div_eq_iff hHpos.ne').mp h22
      have ha12 : dotProduct (D⁻¹.mulVec sys.e₁) sys.e₂ = 0 :=
        (div_eq_zero_iff.mp h12).resolve_right hHpos.ne'
      constructor
      · dsimp [a, c]; rw [hadj0.2.1, hadj0.2.2.2, ha11, ha22]
      · dsimp [b]; rw [hadj0.2.2.1, ha12, mul_zero]
    · rintro ⟨hac, hb⟩
      refine ⟨a / (D.det * (ellH D p) ^ 3), fun Z W hZ hW => ?_⟩
      have hZ_exp := orthonorm3_expand sys.he₁_unit sys.he₂_unit hU_unit sys.he₁₂_orth h1U h2U Z
      have hW_exp := orthonorm3_expand sys.he₁_unit sys.he₂_unit hU_unit sys.he₁₂_orth h1U h2U W
      have hZU : dotProduct Z (ellU D p) = 0 := by rw [dotProduct_comm]; exact hZ
      have hWU : dotProduct W (ellU D p) = 0 := by rw [dotProduct_comm]; exact hW
      rw [hZU, zero_smul, add_zero] at hZ_exp
      rw [hWU, zero_smul, add_zero] at hW_exp
      have ha11 : dotProduct (D⁻¹.mulVec sys.e₁) sys.e₁ = a / (D.det * (ellH D p) ^ 2) := by
        have := hadj0.2.1; dsimp [a] at *; field_simp [hdet_pos.ne', hHpos.ne']; linarith
      have ha22 : dotProduct (D⁻¹.mulVec sys.e₂) sys.e₂ = a / (D.det * (ellH D p) ^ 2) := by
        have := hadj0.2.2.2; dsimp [a, c] at *; field_simp [hdet_pos.ne', hHpos.ne']; linarith
      have ha12 : dotProduct (D⁻¹.mulVec sys.e₁) sys.e₂ = 0 := by
        have h1 : D.det * (ellH D p) ^ 2 * dotProduct (D⁻¹.mulVec sys.e₁) sys.e₂ = 0 := by
          rw [← hadj0.2.2.1]; exact hb
        exact (mul_eq_zero.mp h1).resolve_left (by positivity)
      have ha21 : dotProduct (D⁻¹.mulVec sys.e₂) sys.e₁ = 0 := by
        rw [dotProduct_comm, dot_mulVec_symm (posDef_symm (posDef_inv_posDef hD))]; exact ha12
      rw [ellSecondFund, hZ_exp, hW_exp, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        add_dotProduct, dotProduct_add, dotProduct_add,
        add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
        smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
        dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        ha11, ha22, ha12, ha21, sys.he₁_unit, sys.he₂_unit, sys.he₁₂_orth,
        dotProduct_comm sys.e₂ sys.e₁, sys.he₁₂_orth]
      field_simp [hdet_pos.ne', hHpos.ne']
      ring
  -- Continuity and positivity of the multiplier M_n(θ)
  have hM_props : ∀ n : ℕ, 1 ≤ n →
      let M : ℝ → ℝ := fun θ =>
        3 / (2 * ellF D sys θ * (deriv (fun s => sys.y s θ) (sys.T n θ)) ^ 2) *
          (∫ t in (0 : ℝ)..(sys.T n θ), ellCurv D (sys.γ t θ) * (sys.y t θ) ^ 2)
      Continuous M ∧ (∀ θ, 0 < M θ) ∧ (∀ θ, deriv (sys.T n) θ = M θ * deriv (ellF D sys) θ) := by
    intro n hn M
    have hF_cont : Continuous (ellF D sys) := by
      rw [hF_quad]
      exact ((continuous_const.mul (Real.continuous_cos.pow 2)).add
        ((continuous_const.mul Real.continuous_cos).mul Real.continuous_sin)).add
        (continuous_const.mul (Real.continuous_sin.pow 2))
    have hy'T_cont : Continuous (fun θ => deriv (fun s => sys.y s θ) (sys.T n θ)) :=
      sys.hy_deriv_cont_joint.comp ((sys.hT_cont n hn).prodMk continuous_id)
    have hH_joint : Continuous (fun q : ℝ × ℝ => ellH D (sys.γ q.1 q.2)) := by
      refine Continuous.sqrt ?_
      have hcoord : ∀ i : Fin 3, Continuous (fun q : ℝ × ℝ => D⁻¹.mulVec (sys.γ q.1 q.2) i) := fun i => by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        exact ((continuous_const.mul ((continuous_apply 0).comp sys.hγ_cont_joint)).add
          (continuous_const.mul ((continuous_apply 1).comp sys.hγ_cont_joint))).add
          (continuous_const.mul ((continuous_apply 2).comp sys.hγ_cont_joint))
      simp only [dotProduct, Fin.sum_univ_three]
      exact (((hcoord 0).mul (hcoord 0)).add ((hcoord 1).mul (hcoord 1))).add ((hcoord 2).mul (hcoord 2))
    have hK_joint : Continuous (fun q : ℝ × ℝ => ellCurv D (sys.γ q.1 q.2)) :=
      continuous_const.div (hH_joint.pow 4)
        (fun q => pow_ne_zero 4 (ellH_pos hD (sys.hγ_mem q.1 q.2)).ne')
    -- Continuity of θ ↦ ∫_0^{T_n(θ)} K(γ(t,θ)) y(t,θ)^2 dt by rescaling t = T_n(θ) * s on [0, 1]
    have hint_cont : Continuous (fun θ =>
        ∫ t in (0 : ℝ)..(sys.T n θ), ellCurv D (sys.γ t θ) * (sys.y t θ) ^ 2) := by
      have hrescale : (fun θ =>
          ∫ t in (0 : ℝ)..(sys.T n θ), ellCurv D (sys.γ t θ) * (sys.y t θ) ^ 2) =
          fun θ => sys.T n θ * ∫ s in (0 : ℝ)..1,
            ellCurv D (sys.γ (sys.T n θ * s) θ) * (sys.y (sys.T n θ * s) θ) ^ 2 := by
        ext θ
        have h1 := intervalIntegral.integral_comp_mul_left
          (f := fun t => ellCurv D (sys.γ t θ) * (sys.y t θ) ^ 2)
          (a := (0 : ℝ)) (b := 1) (c := sys.T n θ) (sys.hT_nth n hn θ).2.1.ne'
        simp only [mul_zero, mul_one, smul_eq_mul] at h1
        have hTne := (sys.hT_nth n hn θ).2.1.ne'
        calc ∫ t in (0 : ℝ)..(sys.T n θ), ellCurv D (sys.γ t θ) * (sys.y t θ) ^ 2
            = sys.T n θ * ((sys.T n θ)⁻¹ * ∫ t in (0 : ℝ)..(sys.T n θ),
                ellCurv D (sys.γ t θ) * (sys.y t θ) ^ 2) := by field_simp [hTne]
          _ = sys.T n θ * ∫ s in (0 : ℝ)..1,
                ellCurv D (sys.γ (sys.T n θ * s) θ) * (sys.y (sys.T n θ * s) θ) ^ 2 := by rw [← h1]
      rw [hrescale]
      refine (sys.hT_cont n hn).mul ?_
      -- Continuity of parameter integral on [0, 1] via continuous_parametric_intervalIntegral_of_continuous'
      have hcomp_cont : Continuous (fun p : ℝ × ℝ =>
          ellCurv D (sys.γ (sys.T n p.1 * p.2) p.1) * (sys.y (sys.T n p.1 * p.2) p.1) ^ 2) := by
        have hmap : Continuous (fun p : ℝ × ℝ => (sys.T n p.1 * p.2, p.1)) :=
          (((sys.hT_cont n hn).comp continuous_fst).mul continuous_snd).prodMk continuous_fst
        exact (hK_joint.comp hmap).mul ((sys.hy_cont_joint.comp hmap).pow 2)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcomp_cont 0 1
    have hM_cont : Continuous M := by
      dsimp [M]
      refine (continuous_const.div
        ((continuous_const.mul hF_cont).mul (hy'T_cont.pow 2)) fun θ => ?_).mul hint_cont
      have hFpos := (ell_variation_formula hD sys n hn θ).1
      have hy'ne := (sys.hT_nth n hn θ).2.2.1.2.2
      exact mul_ne_zero (mul_ne_zero (by norm_num) hFpos.ne') (pow_ne_zero 2 hy'ne)
    have hM_pos : ∀ θ, 0 < M θ := by
      intro θ
      have hv := ell_variation_formula hD sys n hn θ
      have hy'ne := (sys.hT_nth n hn θ).2.2.1.2.2
      dsimp [M]
      have hden : 0 < 2 * ellF D sys θ * (deriv (fun s => sys.y s θ) (sys.T n θ)) ^ 2 := by
        have h1 : 0 < (deriv (fun s => sys.y s θ) (sys.T n θ)) ^ 2 := sq_pos_of_ne_zero hy'ne
        nlinarith [hv.1]
      exact mul_pos (div_pos (by norm_num) hden) hv.2.2.2
    have hM_eq : ∀ θ, deriv (sys.T n) θ = M θ * deriv (ellF D sys) θ := by
      intro θ
      have hv := (ell_variation_formula hD sys n hn θ).2.1
      dsimp [M]
      rw [hv]; ring
    exact ⟨hM_cont, hM_pos, hM_eq⟩
  refine ⟨fun hnonumb n hn => ?_, fun humb n hn => ?_⟩
  · have hne : a ≠ c ∨ b ≠ 0 := by
      by_contra h
      push Not at h
      exact hnonumb (humbilic_iff.mpr h)
    obtain ⟨hM_cont, hM_pos, hM_eq⟩ := hM_props n hn
    have hct := cusps_of_nonzero_multiplier hM_cont (fun θ => (hM_pos θ).ne')
      (sys.hT_diff n hn) hM_eq
    have hq4 := hquad.2.2.1 hne
    rw [← hF_quad] at hq4
    have hset_F : {θ ∈ Ico (0 : ℝ) (2 * Real.pi) | deriv (sys.T n) θ = 0} =
        {θ ∈ Ico (0 : ℝ) (2 * Real.pi) | deriv (ellF D sys) θ = 0} := by
      ext θ; simp only [mem_ofPred_eq]; rw [hct.1 θ]
    have hset_princ : {θ ∈ Ico (0 : ℝ) (2 * Real.pi) | deriv (sys.T n) θ = 0} =
        {θ ∈ Ico (0 : ℝ) (2 * Real.pi) | IsPrincipalDir D p (sys.V 0 θ)} := by
      ext θ; simp only [mem_ofPred_eq]; rw [hct.1 θ, hF'_zero_iff_princ θ]
    refine ⟨hset_princ, by rw [hset_F]; exact hq4.1, by rw [hset_F]; exact hq4.2.1, ?_⟩
    intro θ _ hT'0
    have hF'0 : deriv (ellF D sys) θ = 0 := (hct.1 θ).mp hT'0
    have hF''_diff : DifferentiableAt ℝ (deriv (ellF D sys)) θ := by
      rw [hF_quad]; exact (hquad.2.1 θ).differentiableAt
    have hF''_ne : deriv (deriv (ellF D sys)) θ ≠ 0 := hq4.2.2 θ hF'0
    have hT'' := hct.2.1 θ hF'0 hF''_diff
    refine ⟨hT'0, hT''.differentiableAt, ?_, (sys.hT_nth n hn θ).2.2.1.2.2⟩
    rw [hT''.deriv]
    exact mul_ne_zero (hM_pos θ).ne' hF''_ne
  · have hsc : a = c ∧ b = 0 := humbilic_iff.mp humb
    obtain ⟨hM_cont, hM_pos, hM_eq⟩ := hM_props n hn
    have hct := cusps_of_nonzero_multiplier hM_cont (fun θ => (hM_pos θ).ne')
      (sys.hT_diff n hn) hM_eq
    have hF'0 : ∀ θ, deriv (ellF D sys) θ = 0 := by
      rw [hF_quad]; exact hquad.2.2.2 hsc
    have hT_const : ∀ θ₁ θ₂, sys.T n θ₁ = sys.T n θ₂ := hct.2.2 hF'0
    refine ⟨hT_const, sys.γ (sys.T n 0) 0, fun θ => ?_⟩
    have hT_eq : sys.T n θ = sys.T n 0 := hT_const θ 0
    rw [hT_eq]
    -- Since y(T_n 0, φ) = 0 for all φ (as T_n φ = T_n 0), ∂_φ γ(T_n 0, φ) = y(T_n 0, φ) N = 0!
    have hγ_deriv0 : ∀ φ, HasDerivAt (fun ψ => sys.γ (sys.T n 0) ψ) 0 φ := by
      intro φ
      have h1 := sys.hγ_deriv_θ (sys.T n 0) φ
      have hy0 : sys.y (sys.T n 0) φ = 0 := by
        rw [← hT_const φ 0]; exact (sys.hT_nth n hn φ).2.2.1.1
      rwa [hy0, zero_smul] at h1
    ext i
    have hcoord : ∀ φ, HasDerivAt (fun ψ => sys.γ (sys.T n 0) ψ i) 0 φ :=
      fun φ => by simpa using hasDerivAt_proj3 (hγ_deriv0 φ) i
    exact is_const_of_deriv_eq_zero (fun φ => (hcoord φ).differentiableAt)
      (fun φ => (hcoord φ).deriv) θ 0

end CausticsLiouville
