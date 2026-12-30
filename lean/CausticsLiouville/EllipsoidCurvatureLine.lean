-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CausticsLiouville.Defs
public import CausticsLiouville.Variation
public import CausticsLiouville.EllipsoidAlgebra
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public noncomputable section

open Set MeasureTheory Filter Topology
open scoped Matrix

namespace CausticsLiouville

/-!
# Section 3.2: Alternating Curvature-Line Tangency and Full Proof of Theorem 1 (`thm:sinclair`)
-/

/-- Sorted orthonormal eigenbasis of a `3 × 3` positive definite symmetric real matrix `D`:
there exist unit vectors `e₁, e₂, e₃` mutually orthogonal with positive eigenvalues
`0 < d₁ ≤ d₂ ≤ d₃` such that `D eᵢ = dᵢ eᵢ`. -/
theorem posDef3_sorted_eigenbasis {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.PosDef) :
    ∃ (d₁ d₂ d₃ : ℝ) (e₁ e₂ e₃ : Fin 3 → ℝ),
      0 < d₁ ∧ d₁ ≤ d₂ ∧ d₂ ≤ d₃ ∧
      dotProduct e₁ e₁ = 1 ∧ dotProduct e₂ e₂ = 1 ∧ dotProduct e₃ e₃ = 1 ∧
      dotProduct e₁ e₂ = 0 ∧ dotProduct e₁ e₃ = 0 ∧ dotProduct e₂ e₃ = 0 ∧
      D.mulVec e₁ = d₁ • e₁ ∧ D.mulVec e₂ = d₂ • e₂ ∧ D.mulVec e₃ = d₃ • e₃ := by
  have hH : D.IsHermitian := hD.1
  let b := hH.eigenvectorBasis
  let ev := hH.eigenvalues
  let v : Fin 3 → (Fin 3 → ℝ) := fun i => (b i : Fin 3 → ℝ)
  have hv_unit : ∀ i : Fin 3, dotProduct (v i) (v i) = 1 := by
    intro i
    have h1 := b.orthonormal.1 i
    have h2 : ‖b i‖ ^ 2 = 1 := by rw [h1]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h2
    simpa [dotProduct, v, Real.norm_eq_abs, sq_abs, sq] using h2
  have hv_orth : ∀ i j : Fin 3, i ≠ j → dotProduct (v i) (v j) = 0 := by
    intro i j hij
    have h1 := b.orthonormal.2 hij
    have h2 : @inner ℝ _ _ (b i) (b j) = 0 := h1
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h2
    simpa [v, star_trivial, dotProduct_comm] using h2
  have hv_eig : ∀ i : Fin 3, D.mulVec (v i) = ev i • v i := by
    intro i
    exact hH.mulVec_eigenvectorBasis i
  have hv_pos : ∀ i : Fin 3, 0 < ev i := by
    intro i
    have hv_ne : v i ≠ 0 := by
      intro h0; have := hv_unit i; rw [h0, dotProduct_zero] at this; norm_num at this
    have hpos := posDef_dot_pos hD hv_ne
    rw [hv_eig i, dotProduct_smul, smul_eq_mul, hv_unit i, mul_one] at hpos
    exact hpos
  -- Sort the 3 indices (0, 1, 2) by ev
  have hsort : ∀ (i j k : Fin 3), i ≠ j → i ≠ k → j ≠ k →
      ∃ (a b c : Fin 3), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ev a ≤ ev b ∧ ev b ≤ ev c := by
    intro i j k hij hik hjk
    by_cases h1 : ev i ≤ ev j
    · by_cases h2 : ev j ≤ ev k
      · exact ⟨i, j, k, hij, hik, hjk, h1, h2⟩
      · push Not at h2
        by_cases h3 : ev i ≤ ev k
        · exact ⟨i, k, j, hik, hij, hjk.symm, h3, h2.le⟩
        · push Not at h3
          exact ⟨k, i, j, hik.symm, hjk.symm, hij, h3.le, h1⟩
    · push Not at h1
      by_cases h2 : ev i ≤ ev k
      · exact ⟨j, i, k, hij.symm, hjk, hik, h1.le, h2⟩
      · push Not at h2
        by_cases h3 : ev j ≤ ev k
        · exact ⟨j, k, i, hjk, hij.symm, hik.symm, h3, h2.le⟩
        · push Not at h3
          exact ⟨k, j, i, hjk.symm, hik.symm, hij.symm, h3.le, h1.le⟩
  obtain ⟨a, b', c, hab, hac, hbc, hle1, hle2⟩ :=
    hsort 0 1 2 (by decide) (by decide) (by decide)
  exact ⟨ev a, ev b', ev c, v a, v b', v c, hv_pos a, hle1, hle2,
    hv_unit a, hv_unit b', hv_unit c,
    hv_orth a b' hab, hv_orth a c hac, hv_orth b' c hbc,
    hv_eig a, hv_eig b', hv_eig c⟩

/-- Equation `(eq:turn)`: at any time `t` along a geodesic on `E(D)` where `B(t, θ) = 0`,
putting `λ = ellF D sys θ`, we have `(D - λ • 1) N(t, θ) = (γ(t, θ) · N(t, θ)) • γ(t, θ)`. -/
theorem ell_turn_eq
    {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.PosDef)
    {p : Fin 3 → ℝ} (sys : EllipsoidGeodesicSystem D p)
    {t θ : ℝ} (hB0 : ellB D sys t θ = 0) :
    (D - ellF D sys θ • (1 : Matrix (Fin 3) (Fin 3) ℝ)).mulVec (sys.N t θ) =
      dotProduct (sys.γ t θ) (sys.N t θ) • sys.γ t θ := by
  let x := sys.γ t θ
  let V := sys.V t θ
  let N := sys.N t θ
  let U := ellU D x
  have hU_unit := ellU_unit hD (sys.hγ_mem t θ)
  have hVU : dotProduct V U = 0 := by rw [dotProduct_comm]; exact sys.hV_tan t θ
  have hNU : dotProduct N U = 0 := by rw [dotProduct_comm]; exact sys.hN_tan t θ
  have hLN_exp := orthonorm3_expand (sys.hV_unit t θ) (sys.hN_unit t θ) hU_unit
    (sys.hVN_orth t θ) hVU hNU ((ellL D x).mulVec N)
  have hV_LN : dotProduct ((ellL D x).mulVec N) V = 0 := by
    rw [dotProduct_comm]
    have : -(dotProduct V ((ellL D x).mulVec N)) = 0 := hB0
    linarith
  have hN_LN : dotProduct ((ellL D x).mulVec N) N = ellF D sys θ := by
    rw [dotProduct_comm]
    exact (ell_F_const_and_B_deriv hD sys θ).1 t
  have hU_LN : dotProduct ((ellL D x).mulVec N) U = 0 := by
    rw [dotProduct_comm, dot_mulVec_symm (ellL_symm hD x), ellL_mulVec_U hD (sys.hγ_mem t θ),
      zero_dotProduct]
  have hLN_eq : (ellL D x).mulVec N = ellF D sys θ • N := by
    rw [hLN_exp, hV_LN, hN_LN, hU_LN, zero_smul, zero_add, zero_smul, add_zero]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [ellL_mulVec_apply] at hLN_eq
  ext i
  have hi := congr_fun hLN_eq i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  linarith

/-- Helper: for an orthonormal eigenbasis `(e₁, e₂, e₃)` with `D eᵢ = dᵢ eᵢ` and `λ ≠ dᵢ`,
`(D - λ I).det ≠ 0` and `(D - λ I)⁻¹ eᵢ = (dᵢ - λ)⁻¹ • eᵢ`. -/
private theorem eigenbasis_shift_inv
    {D : Matrix (Fin 3) (Fin 3) ℝ} {d₁ d₂ d₃ lam : ℝ} {e₁ e₂ e₃ : Fin 3 → ℝ}
    (he₁ : dotProduct e₁ e₁ = 1) (he₂ : dotProduct e₂ e₂ = 1) (he₃ : dotProduct e₃ e₃ = 1)
    (he₁₂ : dotProduct e₁ e₂ = 0) (he₁₃ : dotProduct e₁ e₃ = 0) (he₂₃ : dotProduct e₂ e₃ = 0)
    (hD₁ : D.mulVec e₁ = d₁ • e₁) (hD₂ : D.mulVec e₂ = d₂ • e₂) (hD₃ : D.mulVec e₃ = d₃ • e₃)
    (h1 : d₁ ≠ lam) (h2 : d₂ ≠ lam) (h3 : d₃ ≠ lam) :
    let M : Matrix (Fin 3) (Fin 3) ℝ := D - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    M.det ≠ 0 ∧
    (∀ v : Fin 3 → ℝ,
      dotProduct v (M⁻¹.mulVec v) =
        (dotProduct v e₁) ^ 2 / (d₁ - lam) +
        (dotProduct v e₂) ^ 2 / (d₂ - lam) +
        (dotProduct v e₃) ^ 2 / (d₃ - lam)) ∧
    (∀ w v : Fin 3 → ℝ, M.mulVec w = v → M⁻¹.mulVec v = w) := by
  intro M
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![e₁, e₂, e₃]
  have hPPt : P * Pᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Matrix.mul_apply, Fin.sum_univ_three] <;>
      simp only [dotProduct, Fin.sum_univ_three] at he₁ he₂ he₃ he₁₂ he₁₃ he₂₃ <;>
      linarith
  have hdetP_sq : P.det * P.det = 1 := by
    have h := congrArg Matrix.det hPPt
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    exact h
  have hM_eig : M.mulVec e₁ = (d₁ - lam) • e₁ ∧ M.mulVec e₂ = (d₂ - lam) • e₂ ∧
      M.mulVec e₃ = (d₃ - lam) • e₃ := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · dsimp [M]; rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul]
      first | rw [hD₁] | rw [hD₂] | rw [hD₃]
  have hPMPt : P * M * Pᵀ = Matrix.diagonal ![d₁ - lam, d₂ - lam, d₃ - lam] := by
    have hP0 : P 0 = e₁ := rfl
    have hP1 : P 1 = e₂ := rfl
    have hP2 : P 2 = e₃ := rfl
    ext i j
    have hij : (P * M * Pᵀ) i j = dotProduct (P i) (M.mulVec (P j)) := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    rw [hij]
    fin_cases i <;> fin_cases j <;>
      simp [hP0, hP1, hP2, hM_eig.1, hM_eig.2.1, hM_eig.2.2,
        he₁, he₂, he₃, he₁₂, he₁₃, he₂₃,
        dotProduct_comm e₂ e₁, dotProduct_comm e₃ e₁, dotProduct_comm e₃ e₂]
  have hdetM : M.det = (d₁ - lam) * (d₂ - lam) * (d₃ - lam) := by
    have h1' : (P * M * Pᵀ).det = M.det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      calc P.det * M.det * P.det = (P.det * P.det) * M.det := by ring
        _ = 1 * M.det := by rw [hdetP_sq]
        _ = M.det := one_mul _
    rw [← h1', hPMPt, Matrix.det_diagonal, Fin.prod_univ_three]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_assoc]
  have hdet_ne : M.det ≠ 0 := by
    rw [hdetM]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2)) (sub_ne_zero.mpr h3)
  have hMinv_mul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet_ne)
  have hMinv_of : ∀ w v : Fin 3 → ℝ, M.mulVec w = v → M⁻¹.mulVec v = w := by
    intro w v hwv
    rw [← hwv, Matrix.mulVec_mulVec, hMinv_mul, Matrix.one_mulVec]
  have hMinv_e1 : M⁻¹.mulVec e₁ = (d₁ - lam)⁻¹ • e₁ := by
    apply hMinv_of
    rw [Matrix.mulVec_smul, hM_eig.1, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr h1), one_smul]
  have hMinv_e2 : M⁻¹.mulVec e₂ = (d₂ - lam)⁻¹ • e₂ := by
    apply hMinv_of
    rw [Matrix.mulVec_smul, hM_eig.2.1, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr h2), one_smul]
  have hMinv_e3 : M⁻¹.mulVec e₃ = (d₃ - lam)⁻¹ • e₃ := by
    apply hMinv_of
    rw [Matrix.mulVec_smul, hM_eig.2.2, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr h3), one_smul]
  refine ⟨hdet_ne, fun v => ?_, hMinv_of⟩
  have hv := orthonorm3_expand he₁ he₂ he₃ he₁₂ he₁₃ he₂₃ v
  conv_lhs => rw [hv]
  rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
    hMinv_e1, hMinv_e2, hMinv_e3, smul_smul, smul_smul, smul_smul]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    he₁, he₂, he₃, he₁₂, he₁₃, he₂₃,
    dotProduct_comm e₂ e₁, dotProduct_comm e₃ e₁, dotProduct_comm e₃ e₂]
  ring

/-- Cauchy–Schwarz component-tracking bound for the lower confocal interval `d₁ < λ < d₂`:
at any point `x ∈ E(D)` and unit tangent `N ∈ T_x E` with `N · L(x) N = λ < d₂`,
the minimal-eigenvalue component `N · e₁` cannot vanish. -/
private theorem lower_interval_N1_ne_zero
    {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.PosDef)
    {d₁ d₂ d₃ lam : ℝ} {e₁ e₂ e₃ x N : Fin 3 → ℝ}
    (hd₁ : 0 < d₁) (hd12 : d₁ ≤ d₂) (hd23 : d₂ ≤ d₃) (hlt_d2 : lam < d₂)
    (he₁ : dotProduct e₁ e₁ = 1) (he₂ : dotProduct e₂ e₂ = 1) (he₃ : dotProduct e₃ e₃ = 1)
    (he₁₂ : dotProduct e₁ e₂ = 0) (he₁₃ : dotProduct e₁ e₃ = 0) (he₂₃ : dotProduct e₂ e₃ = 0)
    (_hD₁ : D.mulVec e₁ = d₁ • e₁) (hD₂ : D.mulVec e₂ = d₂ • e₂) (hD₃ : D.mulVec e₃ = d₃ • e₃)
    (hx : x ∈ ellipsoidSet D) (hN_tan : IsTangentToEllipsoid D x N)
    (hN_unit : dotProduct N N = 1)
    (hF_t : lam = dotProduct N ((ellL D x).mulVec N))
    (hD_quad : ∀ v : Fin 3 → ℝ, dotProduct v (D.mulVec v) =
      d₁ * (dotProduct v e₁) ^ 2 + d₂ * (dotProduct v e₂) ^ 2 + d₃ * (dotProduct v e₃) ^ 2)
    (hDinv_quad : ∀ v : Fin 3 → ℝ, dotProduct v (D⁻¹.mulVec v) =
      (dotProduct v e₁) ^ 2 / d₁ + (dotProduct v e₂) ^ 2 / d₂ + (dotProduct v e₃) ^ 2 / d₃)
    (hnorm_sq : ∀ v : Fin 3 → ℝ, dotProduct v v =
      (dotProduct v e₁) ^ 2 + (dotProduct v e₂) ^ 2 + (dotProduct v e₃) ^ 2) :
    dotProduct N e₁ ≠ 0 := by
  intro hN1
  let x1 := dotProduct x e₁
  let x2 := dotProduct x e₂
  let x3 := dotProduct x e₃
  let N2 := dotProduct N e₂
  let N3 := dotProduct N e₃
  have hd2 : 0 < d₂ := lt_of_lt_of_le hd₁ hd12
  have hd3 : 0 < d₃ := lt_of_lt_of_le hd2 hd23
  have hN_sq : N2 ^ 2 + N3 ^ 2 = 1 := by
    have h := hnorm_sq N
    rw [hN_unit, hN1] at h
    dsimp [N2, N3]; linarith
  have hxN : dotProduct x N = x2 * N2 + x3 * N3 := by
    have hx_exp := orthonorm3_expand he₁ he₂ he₃ he₁₂ he₁₃ he₂₃ x
    have hN_exp := orthonorm3_expand he₁ he₂ he₃ he₁₂ he₁₃ he₂₃ N
    have h1 : dotProduct (dotProduct x e₁ • e₁ + dotProduct x e₂ • e₂ + dotProduct x e₃ • e₃)
        (dotProduct N e₁ • e₁ + dotProduct N e₂ • e₂ + dotProduct N e₃ • e₃) =
        dotProduct x e₁ * dotProduct N e₁ + dotProduct x e₂ * dotProduct N e₂ +
          dotProduct x e₃ * dotProduct N e₃ := by
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        he₁, he₂, he₃, he₁₂, he₁₃, he₂₃,
        dotProduct_comm e₂ e₁, dotProduct_comm e₃ e₁, dotProduct_comm e₃ e₂]
      ring
    calc dotProduct x N = _ := by rw [← hx_exp, ← hN_exp]
      _ = dotProduct x e₁ * dotProduct N e₁ + dotProduct x e₂ * dotProduct N e₂ +
          dotProduct x e₃ * dotProduct N e₃ := h1
      _ = x2 * N2 + x3 * N3 := by dsimp [x2, x3, N2, N3]; rw [hN1]; ring
  have hxAN : x2 * N2 / d₂ + x3 * N3 / d₃ = 0 := by
    have hH := (ellH_pos hD hx).ne'
    have h0 : dotProduct (D⁻¹.mulVec x) N = 0 := by
      have h1 : (ellH D x)⁻¹ * dotProduct (D⁻¹.mulVec x) N = 0 := by
        simpa [IsTangentToEllipsoid, ellU, smul_dotProduct, smul_eq_mul] using hN_tan
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hH)
    have hDinv_e2 : D⁻¹.mulVec e₂ = d₂⁻¹ • e₂ := by
      have h1 : D.mulVec (d₂⁻¹ • e₂) = e₂ := by
        rw [Matrix.mulVec_smul, hD₂, smul_smul, inv_mul_cancel₀ hd2.ne', one_smul]
      calc D⁻¹.mulVec e₂ = D⁻¹.mulVec (D.mulVec (d₂⁻¹ • e₂)) := by rw [h1]
        _ = d₂⁻¹ • e₂ := posDef_inv_mulVec hD _
    have hDinv_e3 : D⁻¹.mulVec e₃ = d₃⁻¹ • e₃ := by
      have h1 : D.mulVec (d₃⁻¹ • e₃) = e₃ := by
        rw [Matrix.mulVec_smul, hD₃, smul_smul, inv_mul_cancel₀ hd3.ne', one_smul]
      calc D⁻¹.mulVec e₃ = D⁻¹.mulVec (D.mulVec (d₃⁻¹ • e₃)) := by rw [h1]
        _ = d₃⁻¹ • e₃ := posDef_inv_mulVec hD _
    have hN_exp := orthonorm3_expand he₁ he₂ he₃ he₁₂ he₁₃ he₂₃ N
    have hN_exp' : N = N2 • e₂ + N3 • e₃ := by
      dsimp only [N2, N3]
      rw [hN1, zero_smul, zero_add] at hN_exp
      exact hN_exp
    rw [hN_exp', dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul,
      ← dot_mulVec_symm (posDef_symm (posDef_inv_posDef hD)) x e₂, hDinv_e2,
      ← dot_mulVec_symm (posDef_symm (posDef_inv_posDef hD)) x e₃, hDinv_e3,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h0
    dsimp [x2, x3]
    field_simp [hd2.ne', hd3.ne'] at h0 ⊢
    linarith
  have hxN_simp : dotProduct x N = x3 * N3 * (d₃ - d₂) / d₃ := by
    have h1 : x2 * N2 = -(d₂ / d₃) * (x3 * N3) := by
      field_simp [hd2.ne', hd3.ne'] at hxAN ⊢; linarith
    rw [hxN, h1]
    field_simp [hd3.ne']; ring
  have hx3_le : x3 ^ 2 / d₃ ≤ 1 := by
    have hx_ell : x1 ^ 2 / d₁ + x2 ^ 2 / d₂ + x3 ^ 2 / d₃ = 1 := by
      rw [← hDinv_quad x]; exact hx
    have h1 : 0 ≤ x1 ^ 2 / d₁ := div_nonneg (sq_nonneg _) hd₁.le
    have h2 : 0 ≤ x2 ^ 2 / d₂ := div_nonneg (sq_nonneg _) hd2.le
    linarith
  have hxN_sq_le : (dotProduct x N) ^ 2 ≤ (d₃ - d₂) * N3 ^ 2 := by
    rw [hxN_simp]
    have hfactor : (x3 * N3 * (d₃ - d₂) / d₃) ^ 2 =
        (x3 ^ 2 / d₃) * ((d₃ - d₂) / d₃) * ((d₃ - d₂) * N3 ^ 2) := by
      field_simp [hd3.ne']
    rw [hfactor]
    have hratio : (d₃ - d₂) / d₃ ≤ 1 := by
      rw [div_le_one hd3]; linarith
    have hratio_nn : 0 ≤ (d₃ - d₂) / d₃ := div_nonneg (by linarith) hd3.le
    have hprod_le : (x3 ^ 2 / d₃) * ((d₃ - d₂) / d₃) ≤ 1 := by
      calc (x3 ^ 2 / d₃) * ((d₃ - d₂) / d₃) ≤ 1 * 1 :=
            mul_le_mul hx3_le hratio hratio_nn zero_le_one
        _ = 1 := one_mul 1
    have hnn : 0 ≤ (d₃ - d₂) * N3 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    nlinarith
  have hF_t' : lam = dotProduct N (D.mulVec N) - (dotProduct x N) ^ 2 := by
    rw [ellL_mulVec_apply, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      dotProduct_comm N x] at hF_t
    linarith
  rw [hD_quad N, hN1] at hF_t'
  have hNDN : d₁ * 0 ^ 2 + d₂ * N2 ^ 2 + d₃ * N3 ^ 2 = d₂ + (d₃ - d₂) * N3 ^ 2 := by
    linear_combination d₂ * hN_sq
  dsimp [N2, N3] at hNDN hxN_sq_le
  linarith

/-- Helper: at a nonumbilic point `p` with `B'(0) = p · N(0) ≠ 0`, `λ = ellF D sys θ`
cannot equal any eigenvalue `d` of `D`. -/
private theorem ell_lam_ne_eig
    {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.PosDef)
    {p : Fin 3 → ℝ} (hp : p ∈ ellipsoidSet D)
    (sys : EllipsoidGeodesicSystem D p)
    (hnonumb : ¬ IsUmbilic D p) {θ : ℝ}
    (hB'0_zero : dotProduct p (sys.N 0 θ) ≠ 0)
    (hturn0 : (D - ellF D sys θ • (1 : Matrix (Fin 3) (Fin 3) ℝ)).mulVec (sys.N 0 θ) =
      dotProduct p (sys.N 0 θ) • p)
    (d : ℝ) (e : Fin 3 → ℝ) (hd_pos : 0 < d) (he_unit : dotProduct e e = 1)
    (hDe : D.mulVec e = d • e) : d ≠ ellF D sys θ := by
  intro hdeq
  rw [← hdeq] at hturn0
  have h0 : dotProduct e ((D - d • 1).mulVec (sys.N 0 θ)) =
      dotProduct p (sys.N 0 θ) * dotProduct e p := by
    have h := congrArg (fun w => dotProduct e w) hturn0
    simpa [dotProduct_smul, smul_eq_mul] using h
  have hDsymm : (D - d • (1 : Matrix (Fin 3) (Fin 3) ℝ))ᵀ = D - d • 1 := by
    rw [Matrix.transpose_sub, posDef_symm hD, Matrix.transpose_smul, Matrix.transpose_one]
  have hlhs0 : dotProduct e ((D - d • 1).mulVec (sys.N 0 θ)) = 0 := by
    rw [dot_mulVec_symm hDsymm, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      hDe, sub_self, zero_dotProduct]
  rw [hlhs0] at h0
  have hpe : dotProduct e p = 0 := (mul_eq_zero.mp h0.symm).resolve_left hB'0_zero
  have hpe' : dotProduct p e = 0 := by rw [dotProduct_comm]; exact hpe
  have hAe : D⁻¹.mulVec e = d⁻¹ • e := by
    have h1 : D.mulVec (d⁻¹ • e) = e := by
      rw [Matrix.mulVec_smul, hDe, smul_smul, inv_mul_cancel₀ hd_pos.ne', one_smul]
    calc D⁻¹.mulVec e = D⁻¹.mulVec (D.mulVec (d⁻¹ • e)) := by rw [h1]
      _ = d⁻¹ • e := posDef_inv_mulVec hD _
  have he_tan : IsTangentToEllipsoid D p e := by
    rw [IsTangentToEllipsoid, ellU, smul_dotProduct, smul_eq_mul,
      ← dot_mulVec_symm (posDef_symm (posDef_inv_posDef hD)), hAe, dotProduct_smul,
      smul_eq_mul, hpe', mul_zero, mul_zero]
  have hLe : (ellL D p).mulVec e = d • e := by
    rw [ellL_mulVec_apply, hDe, hpe', zero_smul, sub_zero]
  have hU_unit := ellU_unit hD hp
  have hV0_tan : IsTangentToEllipsoid D p (sys.V 0 θ) := by
    simpa [sys.hγ_zero θ] using sys.hV_tan 0 θ
  have hN0_tan : IsTangentToEllipsoid D p (sys.N 0 θ) := by
    simpa [sys.hγ_zero θ] using sys.hN_tan 0 θ
  have hVU : dotProduct (sys.V 0 θ) (ellU D p) = 0 := by rw [dotProduct_comm]; exact hV0_tan
  have hNU : dotProduct (sys.N 0 θ) (ellU D p) = 0 := by rw [dotProduct_comm]; exact hN0_tan
  have he_exp := orthonorm3_expand (sys.hV_unit 0 θ) (sys.hN_unit 0 θ) hU_unit
    (sys.hVN_orth 0 θ) hVU hNU e
  have heU : dotProduct e (ellU D p) = 0 := by rw [dotProduct_comm]; exact he_tan
  rw [heU, zero_smul, add_zero] at he_exp
  let c1 := dotProduct e (sys.V 0 θ)
  let c2 := dotProduct e (sys.N 0 θ)
  by_cases hc1 : c1 = 0
  · have he_exp2 : e = c2 • sys.N 0 θ := by
      dsimp only [c1] at hc1
      dsimp only [c2]
      rw [hc1, zero_smul, zero_add] at he_exp
      exact he_exp
    have hc2_sq : c2 ^ 2 = 1 := by
      have h := he_unit
      conv_lhs at h => rw [he_exp2]
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, sys.hN_unit 0 θ] at h
      linarith
    have h0' : c2 * dotProduct p (sys.N 0 θ) = 0 := by
      have h := hpe'
      rw [he_exp2, dotProduct_smul, smul_eq_mul] at h
      exact h
    have hc2_ne : c2 ≠ 0 := by intro h; rw [h] at hc2_sq; norm_num at hc2_sq
    exact hB'0_zero ((mul_eq_zero.mp h0').resolve_left hc2_ne)
  · have hLN0 : (ellL D p).mulVec (sys.N 0 θ) = d • sys.N 0 θ := by
      rw [ellL_mulVec_apply]
      ext i
      have hi := congr_fun hturn0 i
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linarith
    have hLV0 : (ellL D p).mulVec (sys.V 0 θ) = d • sys.V 0 θ := by
      have h1 : (ellL D p).mulVec e = c1 • (ellL D p).mulVec (sys.V 0 θ) + c2 • (d • sys.N 0 θ) := by
        conv_lhs => rw [he_exp]
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hLN0]
      rw [hLe] at h1
      have h2 : d • e = c1 • (d • sys.V 0 θ) + c2 • (d • sys.N 0 θ) := by
        conv_lhs => rw [he_exp]
        rw [smul_add, smul_smul, smul_smul, mul_comm d c1, mul_comm d c2, ← smul_smul, ← smul_smul]
      have h3 : c1 • (ellL D p).mulVec (sys.V 0 θ) = c1 • (d • sys.V 0 θ) := by
        ext i
        have hi1 := congr_fun h1 i
        have hi2 := congr_fun h2 i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi1 hi2 ⊢
        linarith
      exact smul_right_injective _ hc1 h3
    have hadj := ell_det_and_adjugate hD hp hV0_tan hN0_tan
      (sys.hV_unit 0 θ) (sys.hN_unit 0 θ) (sys.hVN_orth 0 θ)
      (by simpa [sys.hγ_zero θ] using sys.hN_rot 0 θ)
    have hdet_pos := posDef_det_pos hD
    have hHpos := ellH_pos hD hp
    have hscale_ne : D.det * (ellH D p) ^ 2 ≠ 0 := by positivity
    have ha11 : dotProduct (D⁻¹.mulVec (sys.V 0 θ)) (sys.V 0 θ) = d / (D.det * (ellH D p) ^ 2) := by
      have h := hadj.2.1; rw [hLN0, dotProduct_smul, smul_eq_mul, sys.hN_unit 0 θ, mul_one] at h
      field_simp [hscale_ne]; linarith
    have ha22 : dotProduct (D⁻¹.mulVec (sys.N 0 θ)) (sys.N 0 θ) = d / (D.det * (ellH D p) ^ 2) := by
      have h := hadj.2.2.2; rw [hLV0, dotProduct_smul, smul_eq_mul, sys.hV_unit 0 θ, mul_one] at h
      field_simp [hscale_ne]; linarith
    have ha12 : dotProduct (D⁻¹.mulVec (sys.V 0 θ)) (sys.N 0 θ) = 0 := by
      have h := hadj.2.2.1
      rw [hLN0, dotProduct_smul, smul_eq_mul, sys.hVN_orth 0 θ, mul_zero, neg_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hscale_ne
    have ha21 : dotProduct (D⁻¹.mulVec (sys.N 0 θ)) (sys.V 0 θ) = 0 := by
      rw [dotProduct_comm, dot_mulVec_symm (posDef_symm (posDef_inv_posDef hD))]; exact ha12
    apply hnonumb
    refine ⟨d / (D.det * (ellH D p) ^ 3), fun Z W hZ hW => ?_⟩
    have hZ_exp := orthonorm3_expand (sys.hV_unit 0 θ) (sys.hN_unit 0 θ) hU_unit
      (sys.hVN_orth 0 θ) hVU hNU Z
    have hW_exp := orthonorm3_expand (sys.hV_unit 0 θ) (sys.hN_unit 0 θ) hU_unit
      (sys.hVN_orth 0 θ) hVU hNU W
    have hZU : dotProduct Z (ellU D p) = 0 := by rw [dotProduct_comm]; exact hZ
    have hWU : dotProduct W (ellU D p) = 0 := by rw [dotProduct_comm]; exact hW
    rw [hZU, zero_smul, add_zero] at hZ_exp
    rw [hWU, zero_smul, add_zero] at hW_exp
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
      ha11, ha22, ha12, ha21, sys.hV_unit 0 θ, sys.hN_unit 0 θ, sys.hVN_orth 0 θ,
      dotProduct_comm (sys.N 0 θ) (sys.V 0 θ), sys.hVN_orth 0 θ]
    field_simp [hdet_pos.ne', hHpos.ne']
    ring

/-- **Section 3.2 Curvature-Line Tangency & Parity Theorem**:
at any cusp parameter `θ` (where `T_n'(θ) = 0`) of a nonumbilic point `p ∈ E(D)`, the cusp
point `γ(T_n θ, θ)` and tangent `V(T_n θ, θ)` satisfy `OnMatchingCurvatureLine`. -/
theorem ell_curvature_line_parity
    {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.PosDef)
    {p : Fin 3 → ℝ} (hp : p ∈ ellipsoidSet D)
    (sys : EllipsoidGeodesicSystem D p)
    (hnonumb : ¬ IsUmbilic D p)
    {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hT'0 : deriv (sys.T n) θ = 0) :
    OnMatchingCurvatureLine D p (sys.V 0 θ)
      (sys.γ (sys.T n θ) θ) (sys.V (sys.T n θ) θ) n := by
  have hnth := sys.hT_nth n hn θ
  have hTpos : 0 < sys.T n θ := hnth.2.1
  have hvar := ell_variation_formula hD sys n hn θ
  have hF'0 : deriv (ellF D sys) θ = 0 := by
    have h1 := hvar.2.1
    rw [hT'0] at h1
    have hden_ne : 2 * ellF D sys θ * (deriv (fun s => sys.y s θ) (sys.T n θ)) ^ 2 ≠ 0 := by
      have hy'ne := hnth.2.2.1.2.2
      have := hvar.1
      positivity
    have hint_ne : (∫ t in (0 : ℝ)..(sys.T n θ), ellCurv D (sys.γ t θ) * (sys.y t θ) ^ 2) ≠ 0 :=
      hvar.2.2.2.ne'
    have h2 : 3 * deriv (ellF D sys) θ /
        (2 * ellF D sys θ * (deriv (fun s => sys.y s θ) (sys.T n θ)) ^ 2) = 0 :=
      (mul_eq_zero.mp h1.symm).resolve_right hint_ne
    have h3 : 3 * deriv (ellF D sys) θ = 0 := (div_eq_zero_iff.mp h2).resolve_right hden_ne
    linarith
  have hF_all := ell_F_const_and_B_deriv hD sys θ
  have hB_wronsk : ∀ t ∈ Icc (0 : ℝ) (sys.T n θ),
      ellB D sys t θ * deriv (fun s => sys.y s θ) t -
        deriv (fun s => ellB D sys s θ) t * sys.y t θ = 0 := by
    intro t _
    have hw := (ell_wronskian hD sys t θ).deriv
    linarith
  -- Equation (eq:B): B(t) = B'(0) * y(t) on [0, T_n θ]
  have hB_eq : ∀ t ∈ Icc (0 : ℝ) (sys.T n θ),
      ellB D sys t θ = deriv (fun s => ellB D sys s θ) 0 * sys.y t θ :=
    eq_B_of_stationary hTpos (sys.hy_zero θ) (sys.hy_deriv_zero θ) hnth.2.2.1
      (fun t _ => sys.hy_diff_t t θ) (fun t _ => (hF_all.2.2 t).differentiableAt)
      hB_wronsk (fun t ht hyt => (hnth.2.2.2.1 t ht hyt).2) hnth.2.2.2.2.1
  have hB'0_val : deriv (fun s => ellB D sys s θ) 0 = dotProduct p (sys.N 0 θ) := by
    simpa [sys.hγ_zero θ] using (hF_all.2.2 0).deriv
  have hB0 : ellB D sys 0 θ = 0 := by
    rw [hB_eq 0 ⟨le_rfl, hTpos.le⟩, sys.hy_zero θ, mul_zero]
  have hBT : ellB D sys (sys.T n θ) θ = 0 := by
    have hyT0 : sys.y (sys.T n θ) θ = 0 := hnth.2.2.1.1
    rw [hB_eq (sys.T n θ) ⟨hTpos.le, le_rfl⟩, hyT0, mul_zero]
  by_cases hB'0_zero : dotProduct p (sys.N 0 θ) = 0
  · -- Case 1: B'(0) = 0 -> plane section case!
    left
    have hB_ident0 : ∀ t ∈ Icc (0 : ℝ) (sys.T n θ), ellB D sys t θ = 0 := by
      intro t ht
      rw [hB_eq t ht, hB'0_val, hB'0_zero, zero_mul]
    -- N is constant on [0, T_n θ]: prove N'(t) = 0 for all t ∈ (0, T_n θ)
    have hN_deriv0 : ∀ t ∈ Ioo (0 : ℝ) (sys.T n θ),
        HasDerivAt (fun s => sys.N s θ) 0 t := by
      intro t ht
      obtain ⟨τ, hN'⟩ := sys.hN_deriv_t t θ
      -- Differentiate N(s) · A γ(s) = 0 at t
      have hNAγ_zero : ∀ s, dotProduct (sys.N s θ) (D⁻¹.mulVec (sys.γ s θ)) = 0 := by
        intro s
        have htan := sys.hN_tan s θ
        have hH := (ellH_pos hD (sys.hγ_mem s θ)).ne'
        have h1 : (ellH D (sys.γ s θ))⁻¹ * dotProduct (D⁻¹.mulVec (sys.γ s θ)) (sys.N s θ) = 0 := by
          simpa [IsTangentToEllipsoid, ellU, smul_dotProduct, smul_eq_mul] using htan
        rw [dotProduct_comm]
        exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hH)
      have hprod := hasDerivAt_dotProduct3 hN' (hasDerivAt_mulVec3 D⁻¹ (sys.hγ_deriv_t t θ))
      have hconst0 : HasDerivAt (fun s => dotProduct (sys.N s θ) (D⁻¹.mulVec (sys.γ s θ))) 0 t := by
        simpa [hNAγ_zero] using hasDerivAt_const t (0 : ℝ)
      have hderiv_eq : dotProduct (τ • ellU D (sys.γ t θ)) (D⁻¹.mulVec (sys.γ t θ)) +
          dotProduct (sys.N t θ) (D⁻¹.mulVec (sys.V t θ)) = 0 :=
        hprod.unique hconst0
      -- By adjugate formula, B(t) = 0 ⇒ A V · N = 0!
      have hadj := ell_det_and_adjugate hD (sys.hγ_mem t θ) (sys.hV_tan t θ) (sys.hN_tan t θ)
        (sys.hV_unit t θ) (sys.hN_unit t θ) (sys.hVN_orth t θ) (sys.hN_rot t θ)
      have hAVN : dotProduct (sys.N t θ) (D⁻¹.mulVec (sys.V t θ)) = 0 := by
        rw [dotProduct_comm]
        have h1 : D.det * (ellH D (sys.γ t θ)) ^ 2 *
            dotProduct (D⁻¹.mulVec (sys.V t θ)) (sys.N t θ) = 0 := by
          rw [← hadj.2.2.1]; exact hB_ident0 t ⟨ht.1.le, ht.2.le⟩
        have hdet := posDef_det_pos hD
        have hH := ellH_pos hD (sys.hγ_mem t θ)
        exact (mul_eq_zero.mp h1).resolve_left (by positivity)
      rw [hAVN, add_zero, smul_dotProduct, smul_eq_mul] at hderiv_eq
      have hUAγ : dotProduct (ellU D (sys.γ t θ)) (D⁻¹.mulVec (sys.γ t θ)) = ellH D (sys.γ t θ) := by
        have hH := (ellH_pos hD (sys.hγ_mem t θ)).ne'
        rw [ellU, smul_dotProduct, smul_eq_mul, ← ellH_sq]; field_simp [hH]
      rw [hUAγ] at hderiv_eq
      have hτ0 : τ = 0 := (mul_eq_zero.mp hderiv_eq).resolve_right (ellH_pos hD (sys.hγ_mem t θ)).ne'
      rwa [hτ0, zero_smul] at hN'
    have hN_const : sys.N (sys.T n θ) θ = sys.N 0 θ := by
      ext i
      have hcont : Continuous (fun s => sys.N s θ i) :=
        (continuous_apply i).comp (sys.hN_cont_t θ)
      have hdiff : DifferentiableOn ℝ (fun s => sys.N s θ i) (Ioo (0 : ℝ) (sys.T n θ)) :=
        fun t ht => (hasDerivAt_proj3 (hN_deriv0 t ht) i).differentiableAt.differentiableWithinAt
      have hderiv0 : ∀ t ∈ Ioo (0 : ℝ) (sys.T n θ), deriv (fun s => sys.N s θ i) t = 0 :=
        fun t ht => by simpa using (hasDerivAt_proj3 (hN_deriv0 t ht) i).deriv
      let m := sys.T n θ / 2
      have hm : m ∈ Ioo (0 : ℝ) (sys.T n θ) := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
      have hconst_ioo : ∀ t ∈ Ioo (0 : ℝ) (sys.T n θ), sys.N t θ i = sys.N m θ i :=
        fun t ht => isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff hderiv0 ht hm
      have hlim0 : Tendsto (fun s => sys.N s θ i) (𝓝[>] 0) (𝓝 (sys.N 0 θ i)) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hlim0' : Tendsto (fun s => sys.N s θ i) (𝓝[>] 0) (𝓝 (sys.N m θ i)) :=
        tendsto_const_nhds.congr' (by filter_upwards [Ioo_mem_nhdsGT hTpos] with s hs; exact (hconst_ioo s hs).symm)
      have hlimT : Tendsto (fun s => sys.N s θ i) (𝓝[<] (sys.T n θ)) (𝓝 (sys.N (sys.T n θ) θ i)) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hlimT' : Tendsto (fun s => sys.N s θ i) (𝓝[<] (sys.T n θ)) (𝓝 (sys.N m θ i)) :=
        tendsto_const_nhds.congr' (by filter_upwards [Ioo_mem_nhdsLT hTpos] with s hs; exact (hconst_ioo s hs).symm)
      rw [tendsto_nhds_unique hlimT hlimT', tendsto_nhds_unique hlim0 hlim0']
    -- Also B'(T_n θ) = γ(T_n θ) · N(T_n θ) = 0 by taking left limit of B' = 0 on (0, T_n θ)
    have hq_dot : dotProduct (sys.γ (sys.T n θ) θ) (sys.N 0 θ) = 0 := by
      rw [← hN_const]
      have hslope : Tendsto (slope (fun s => ellB D sys s θ) (sys.T n θ))
          (𝓝[<] (sys.T n θ)) (𝓝 (dotProduct (sys.γ (sys.T n θ) θ) (sys.N (sys.T n θ) θ))) :=
        (hasDerivAt_iff_tendsto_slope.mp (hF_all.2.2 (sys.T n θ))).mono_left
          (nhdsWithin_mono _ fun x hx => ne_of_lt hx)
      have hzero : Tendsto (slope (fun s => ellB D sys s θ) (sys.T n θ))
          (𝓝[<] (sys.T n θ)) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hTpos] with s hs
        rw [slope_def_field, hB_ident0 s ⟨hs.1.le, hs.2.le⟩, hBT, sub_self, zero_div]
      exact tendsto_nhds_unique hslope hzero
    -- Eigenvector of D from (eq:turn) at t = 0
    have hturn0 := ell_turn_eq hD sys hB0
    rw [sys.hγ_zero θ, hB'0_zero, zero_smul, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero] at hturn0
    refine ⟨sys.N 0 θ, sys.hN_unit 0 θ, ⟨ellF D sys θ, hturn0⟩, ⟨hp, hB'0_zero⟩, ?_, ?_,
      sys.hVN_orth 0 θ, ?_⟩
    · refine ⟨?_, by rw [smul_dotProduct, smul_eq_mul, hB'0_zero, mul_zero]⟩
      simp only [ellipsoidSet, mem_ofPred_eq, Matrix.mulVec_smul, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
      have hsq : ((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * dotProduct p (D⁻¹.mulVec p))
          = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * dotProduct p (D⁻¹.mulVec p) := by ring
        _ = 1 * 1 := by rw [hsq, hp]
        _ = 1 := one_mul 1
    · exact ⟨sys.hγ_mem (sys.T n θ) θ, hq_dot⟩
    · rw [← hN_const]; exact sys.hVN_orth (sys.T n θ) θ
  · -- Case 2: B'(0) ≠ 0 -> confocal curvature line case!
    right
    obtain ⟨d₁, d₂, d₃, e₁, e₂, e₃, hd₁, hd12, hd23, he₁, he₂, he₃, he₁₂, he₁₃, he₂₃,
      hD₁, hD₂, hD₃⟩ := posDef3_sorted_eigenbasis hD
    let lam := ellF D sys θ
    have hturn0 : (D - lam • 1).mulVec (sys.N 0 θ) = dotProduct p (sys.N 0 θ) • p := by
      simpa [sys.hγ_zero θ, lam] using ell_turn_eq hD sys hB0
    have hturnT : (D - lam • 1).mulVec (sys.N (sys.T n θ) θ) =
        dotProduct (sys.γ (sys.T n θ) θ) (sys.N (sys.T n θ) θ) • sys.γ (sys.T n θ) θ := by
      simpa [lam] using ell_turn_eq hD sys hBT
    -- Helper: lam cannot equal any eigenvalue of D
    have hlam_ne1 : d₁ ≠ lam :=
      ell_lam_ne_eig hD hp sys hnonumb hB'0_zero hturn0 d₁ e₁ hd₁ he₁ hD₁
    have hlam_ne2 : d₂ ≠ lam :=
      ell_lam_ne_eig hD hp sys hnonumb hB'0_zero hturn0 d₂ e₂ (lt_of_lt_of_le hd₁ hd12) he₂ hD₂
    have hlam_ne3 : d₃ ≠ lam :=
      ell_lam_ne_eig hD hp sys hnonumb hB'0_zero hturn0 d₃ e₃
        (lt_of_lt_of_le hd₁ (hd12.trans hd23)) he₃ hD₃
    have hinv := eigenbasis_shift_inv he₁ he₂ he₃ he₁₂ he₁₃ he₂₃ hD₁ hD₂ hD₃
      hlam_ne1 hlam_ne2 hlam_ne3
    -- Also express x · D⁻¹ x = ∑ (x · eᵢ)^2 / dᵢ
    have hDinv_quad : ∀ v : Fin 3 → ℝ,
        dotProduct v (D⁻¹.mulVec v) =
          (dotProduct v e₁) ^ 2 / d₁ + (dotProduct v e₂) ^ 2 / d₂ + (dotProduct v e₃) ^ 2 / d₃ := by
      have h0 := eigenbasis_shift_inv (lam := 0) he₁ he₂ he₃ he₁₂ he₁₃ he₂₃ hD₁ hD₂ hD₃
        hd₁.ne' (lt_of_lt_of_le hd₁ hd12).ne' (lt_of_lt_of_le hd₁ (hd12.trans hd23)).ne'
      intro v
      simpa using h0.2.1 v
    -- Helper: at any t with B(t) = 0 and B'(t) ≠ 0, γ(t) ∈ confocalCurve D lam,
    -- V(t) ⊥ (D - lam I)⁻¹ γ(t), and ∑ (γ(t)·eᵢ)^2 / (dᵢ (dᵢ - lam)) = 0!
    have hconf_at : ∀ t : ℝ, ellB D sys t θ = 0 →
        dotProduct (sys.γ t θ) (sys.N t θ) ≠ 0 →
        sys.γ t θ ∈ confocalCurve D lam ∧
        dotProduct (sys.V t θ) ((D - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹.mulVec (sys.γ t θ)) = 0 ∧
        (dotProduct (sys.γ t θ) e₁) ^ 2 / (d₁ * (d₁ - lam)) +
        (dotProduct (sys.γ t θ) e₂) ^ 2 / (d₂ * (d₂ - lam)) +
        (dotProduct (sys.γ t θ) e₃) ^ 2 / (d₃ * (d₃ - lam)) = 0 := by
      intro t hBt hxNt
      have hturn := ell_turn_eq hD sys hBt
      have hMinv_x : (D - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹.mulVec (sys.γ t θ) =
          (dotProduct (sys.γ t θ) (sys.N t θ))⁻¹ • sys.N t θ := by
        apply hinv.2.2
        rw [Matrix.mulVec_smul, hturn, smul_smul, inv_mul_cancel₀ hxNt, one_smul]
      have hV_orth : dotProduct (sys.V t θ)
          ((D - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹.mulVec (sys.γ t θ)) = 0 := by
        rw [hMinv_x, dotProduct_smul, smul_eq_mul, sys.hVN_orth t θ, mul_zero]
      have hconf : dotProduct (sys.γ t θ)
          ((D - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹.mulVec (sys.γ t θ)) = 1 := by
        rw [hMinv_x, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hxNt]
      have hsub : dotProduct (sys.γ t θ)
          ((D - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹.mulVec (sys.γ t θ)) -
          dotProduct (sys.γ t θ) (D⁻¹.mulVec (sys.γ t θ)) = 0 := by
        rw [hconf, sys.hγ_mem t θ, sub_self]
      rw [hinv.2.1, hDinv_quad] at hsub
      have hlam_pos : 0 < lam := hF_all.2.1
      have hsum : lam * ((dotProduct (sys.γ t θ) e₁) ^ 2 / (d₁ * (d₁ - lam)) +
          (dotProduct (sys.γ t θ) e₂) ^ 2 / (d₂ * (d₂ - lam)) +
          (dotProduct (sys.γ t θ) e₃) ^ 2 / (d₃ * (d₃ - lam))) = 0 := by
        have hd2 : 0 < d₂ := lt_of_lt_of_le hd₁ hd12
        have hd3 : 0 < d₃ := lt_of_lt_of_le hd2 hd23
        have h1ne : d₁ - lam ≠ 0 := sub_ne_zero.mpr hlam_ne1
        have h2ne : d₂ - lam ≠ 0 := sub_ne_zero.mpr hlam_ne2
        have h3ne : d₃ - lam ≠ 0 := sub_ne_zero.mpr hlam_ne3
        have heq : (dotProduct (sys.γ t θ) e₁) ^ 2 / (d₁ - lam) +
            (dotProduct (sys.γ t θ) e₂) ^ 2 / (d₂ - lam) +
            (dotProduct (sys.γ t θ) e₃) ^ 2 / (d₃ - lam) -
            ((dotProduct (sys.γ t θ) e₁) ^ 2 / d₁ +
             (dotProduct (sys.γ t θ) e₂) ^ 2 / d₂ +
             (dotProduct (sys.γ t θ) e₃) ^ 2 / d₃) =
            lam * ((dotProduct (sys.γ t θ) e₁) ^ 2 / (d₁ * (d₁ - lam)) +
              (dotProduct (sys.γ t θ) e₂) ^ 2 / (d₂ * (d₂ - lam)) +
              (dotProduct (sys.γ t θ) e₃) ^ 2 / (d₃ * (d₃ - lam))) := by
          field_simp [hd₁.ne', hd2.ne', hd3.ne', h1ne, h2ne, h3ne]
          ring
        linarith
      exact ⟨⟨sys.hγ_mem t θ, hconf⟩, hV_orth, (mul_eq_zero.mp hsum).resolve_left hlam_pos.ne'⟩
    -- Compute B'(T_n θ) = B'(0) * y'(T_n θ) ≠ 0
    have hB'T_eq : dotProduct (sys.γ (sys.T n θ) θ) (sys.N (sys.T n θ) θ) =
        dotProduct p (sys.N 0 θ) * deriv (fun s => sys.y s θ) (sys.T n θ) := by
      have hslope1 : Tendsto (slope (fun s => ellB D sys s θ) (sys.T n θ))
          (𝓝[<] (sys.T n θ)) (𝓝 (dotProduct (sys.γ (sys.T n θ) θ) (sys.N (sys.T n θ) θ))) :=
        (hasDerivAt_iff_tendsto_slope.mp (hF_all.2.2 (sys.T n θ))).mono_left
          (nhdsWithin_mono _ fun x hx => ne_of_lt hx)
      have hslope2 : Tendsto (fun s => dotProduct p (sys.N 0 θ) * slope (fun u => sys.y u θ) (sys.T n θ) s)
          (𝓝[<] (sys.T n θ)) (𝓝 (dotProduct p (sys.N 0 θ) * deriv (fun s => sys.y s θ) (sys.T n θ))) :=
        tendsto_const_nhds.mul
          ((hasDerivAt_iff_tendsto_slope.mp hnth.2.2.1.2.1.hasDerivAt).mono_left
            (nhdsWithin_mono _ fun x hx => ne_of_lt hx))
      have hcongr : Tendsto (slope (fun s => ellB D sys s θ) (sys.T n θ))
          (𝓝[<] (sys.T n θ)) (𝓝 (dotProduct p (sys.N 0 θ) * deriv (fun s => sys.y s θ) (sys.T n θ))) := by
        refine hslope2.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hTpos] with s hs
        have hyT0 : sys.y (sys.T n θ) θ = 0 := hnth.2.2.1.1
        rw [slope_def_field, slope_def_field, hB_eq s ⟨hs.1.le, hs.2.le⟩, hB'0_val, hBT,
          hyT0, sub_zero, sub_zero]
        ring
      exact tendsto_nhds_unique hslope1 hcongr
    have hB'T_ne : dotProduct (sys.γ (sys.T n θ) θ) (sys.N (sys.T n θ) θ) ≠ 0 := by
      rw [hB'T_eq]; exact mul_ne_zero hB'0_zero hnth.2.2.1.2.2
    have hconf0 := hconf_at 0 hB0 (by simpa [sys.hγ_zero θ] using hB'0_zero)
    have hconfT := hconf_at (sys.T n θ) hBT hB'T_ne
    -- Deduce d₁ < lam < d₃ from hconf0.2.2 (since ∑ p_i^2 / d_i = 1 > 0)
    have hd1_lt : d₁ < lam := by
      by_contra hle
      push Not at hle
      have hlt : lam < d₁ := lt_of_le_of_ne hle hlam_ne1.symm
      have hd2 : 0 < d₂ := lt_of_lt_of_le hd₁ hd12
      have hd3 : 0 < d₃ := lt_of_lt_of_le hd2 hd23
      have h1 : 0 < d₁ * (d₁ - lam) := mul_pos hd₁ (by linarith)
      have h2 : 0 < d₂ * (d₂ - lam) := mul_pos hd2 (by linarith)
      have h3 : 0 < d₃ * (d₃ - lam) := mul_pos hd3 (by linarith)
      have hp1 : (dotProduct p e₁) ^ 2 / d₁ + (dotProduct p e₂) ^ 2 / d₂ + (dotProduct p e₃) ^ 2 / d₃ = 1 := by
        rw [← hDinv_quad p]; exact hp
      have hsum0 : (dotProduct p e₁) ^ 2 / (d₁ * (d₁ - lam)) +
          (dotProduct p e₂) ^ 2 / (d₂ * (d₂ - lam)) +
          (dotProduct p e₃) ^ 2 / (d₃ * (d₃ - lam)) = 0 := by
        simpa [sys.hγ_zero θ] using hconf0.2.2
      have ht1 : 0 ≤ (dotProduct p e₁) ^ 2 / (d₁ * (d₁ - lam)) := div_nonneg (sq_nonneg _) h1.le
      have ht2 : 0 ≤ (dotProduct p e₂) ^ 2 / (d₂ * (d₂ - lam)) := div_nonneg (sq_nonneg _) h2.le
      have ht3 : 0 ≤ (dotProduct p e₃) ^ 2 / (d₃ * (d₃ - lam)) := div_nonneg (sq_nonneg _) h3.le
      have hz1 : (dotProduct p e₁) ^ 2 = 0 := by
        have : (dotProduct p e₁) ^ 2 / (d₁ * (d₁ - lam)) = 0 := by linarith
        exact (div_eq_zero_iff.mp this).resolve_right h1.ne'
      have hz2 : (dotProduct p e₂) ^ 2 = 0 := by
        have : (dotProduct p e₂) ^ 2 / (d₂ * (d₂ - lam)) = 0 := by linarith
        exact (div_eq_zero_iff.mp this).resolve_right h2.ne'
      have hz3 : (dotProduct p e₃) ^ 2 = 0 := by
        have : (dotProduct p e₃) ^ 2 / (d₃ * (d₃ - lam)) = 0 := by linarith
        exact (div_eq_zero_iff.mp this).resolve_right h3.ne'
      rw [hz1, hz2, hz3] at hp1; norm_num at hp1
    have hlt_d3 : lam < d₃ := by
      by_contra hle
      push Not at hle
      have hgt : d₃ < lam := lt_of_le_of_ne hle hlam_ne3
      have hd2 : 0 < d₂ := lt_of_lt_of_le hd₁ hd12
      have hd3 : 0 < d₃ := lt_of_lt_of_le hd2 hd23
      have h1 : d₁ * (d₁ - lam) < 0 := mul_neg_of_pos_of_neg hd₁ (by linarith)
      have h2 : d₂ * (d₂ - lam) < 0 := mul_neg_of_pos_of_neg hd2 (by linarith)
      have h3 : d₃ * (d₃ - lam) < 0 := mul_neg_of_pos_of_neg hd3 (by linarith)
      have hp1 : (dotProduct p e₁) ^ 2 / d₁ + (dotProduct p e₂) ^ 2 / d₂ + (dotProduct p e₃) ^ 2 / d₃ = 1 := by
        rw [← hDinv_quad p]; exact hp
      have hsum0 : (dotProduct p e₁) ^ 2 / (d₁ * (d₁ - lam)) +
          (dotProduct p e₂) ^ 2 / (d₂ * (d₂ - lam)) +
          (dotProduct p e₃) ^ 2 / (d₃ * (d₃ - lam)) = 0 := by
        simpa [sys.hγ_zero θ] using hconf0.2.2
      have ht1 : (dotProduct p e₁) ^ 2 / (d₁ * (d₁ - lam)) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h1.le
      have ht2 : (dotProduct p e₂) ^ 2 / (d₂ * (d₂ - lam)) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h2.le
      have ht3 : (dotProduct p e₃) ^ 2 / (d₃ * (d₃ - lam)) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h3.le
      have hz1 : (dotProduct p e₁) ^ 2 = 0 := by
        have : (dotProduct p e₁) ^ 2 / (d₁ * (d₁ - lam)) = 0 := by linarith
        exact (div_eq_zero_iff.mp this).resolve_right h1.ne
      have hz2 : (dotProduct p e₂) ^ 2 = 0 := by
        have : (dotProduct p e₂) ^ 2 / (d₂ * (d₂ - lam)) = 0 := by linarith
        exact (div_eq_zero_iff.mp this).resolve_right h2.ne
      have hz3 : (dotProduct p e₃) ^ 2 = 0 := by
        have : (dotProduct p e₃) ^ 2 / (d₃ * (d₃ - lam)) = 0 := by linarith
        exact (div_eq_zero_iff.mp this).resolve_right h3.ne
      rw [hz1, hz2, hz3] at hp1; norm_num at hp1
    -- Helper: quadratic form of D in eigenbasis
    have hD_quad : ∀ v : Fin 3 → ℝ,
        dotProduct v (D.mulVec v) =
          d₁ * (dotProduct v e₁) ^ 2 + d₂ * (dotProduct v e₂) ^ 2 + d₃ * (dotProduct v e₃) ^ 2 := by
      intro v
      have hv := orthonorm3_expand he₁ he₂ he₃ he₁₂ he₁₃ he₂₃ v
      conv_lhs => rw [hv]
      rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
        hD₁, hD₂, hD₃, smul_smul, smul_smul, smul_smul]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        he₁, he₂, he₃, he₁₂, he₁₃, he₂₃,
        dotProduct_comm e₂ e₁, dotProduct_comm e₃ e₁, dotProduct_comm e₃ e₂]
      ring
    have hnorm_sq : ∀ v : Fin 3 → ℝ,
        dotProduct v v = (dotProduct v e₁) ^ 2 + (dotProduct v e₂) ^ 2 + (dotProduct v e₃) ^ 2 := by
      intro v
      have hv := orthonorm3_expand he₁ he₂ he₃ he₁₂ he₁₃ he₂₃ v
      conv_lhs => rw [hv]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        he₁, he₂, he₃, he₁₂, he₁₃, he₂₃,
        dotProduct_comm e₂ e₁, dotProduct_comm e₃ e₁, dotProduct_comm e₃ e₂]
      ring
    -- Helper: once we have distinguishing eigenvector e_j (with d_j ≠ lam) whose N_j(t) ≠ 0 on [0, T_n],
    -- conclude the sign alternation and OnMatchingCurvatureLine!
    have hfinish : ∀ (e_j : Fin 3 → ℝ) (d_j : ℝ),
        dotProduct e_j e_j = 1 → D.mulVec e_j = d_j • e_j → d_j ≠ lam →
        ((lam < d_j ∧ ∀ v : Fin 3 → ℝ, dotProduct v v = 1 → dotProduct v e_j = 0 →
            dotProduct v (D.mulVec v) < lam) ∨
         (d_j < lam ∧ ∀ v : Fin 3 → ℝ, dotProduct v v = 1 → dotProduct v e_j = 0 →
            lam < dotProduct v (D.mulVec v))) →
        (∀ t ∈ Icc (0 : ℝ) (sys.T n θ), dotProduct (sys.N t θ) e_j ≠ 0) →
        ∃ (lam' : ℝ) (e' : Fin 3 → ℝ) (d' : ℝ),
          lam' ≠ 0 ∧
          (D - lam' • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det ≠ 0 ∧
          dotProduct e' e' = 1 ∧ D.mulVec e' = d' • e' ∧
          ((lam' < d' ∧ ∀ v : Fin 3 → ℝ, dotProduct v v = 1 → dotProduct v e' = 0 →
              dotProduct v (D.mulVec v) < lam') ∨
           (d' < lam' ∧ ∀ v : Fin 3 → ℝ, dotProduct v v = 1 → dotProduct v e' = 0 →
              lam' < dotProduct v (D.mulVec v))) ∧
          ((-1 : ℝ) ^ n • p) ∈ confocalCurve D lam' ∧
          sys.γ (sys.T n θ) θ ∈ confocalCurve D lam' ∧
          0 < dotProduct (sys.γ (sys.T n θ) θ) e' * dotProduct (((-1 : ℝ) ^ n) • p) e' ∧
          dotProduct (sys.V 0 θ)
            ((D - lam' • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹.mulVec (((-1 : ℝ) ^ n) • p)) = 0 ∧
          dotProduct (sys.V (sys.T n θ) θ)
            ((D - lam' • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹.mulVec (sys.γ (sys.T n θ) θ)) = 0 := by
      intro e_j d_j hej_unit hDej hdj_ne hext hNj_ne
      -- By IVT, N_j(T_n θ) and N_j(0) have the same sign!
      have hNj_same : 0 < dotProduct (sys.N (sys.T n θ) θ) e_j * dotProduct (sys.N 0 θ) e_j := by
        have hcont : ContinuousOn (fun t => dotProduct (sys.N t θ) e_j) (Icc (0 : ℝ) (sys.T n θ)) := by
          simp only [dotProduct, Fin.sum_univ_three]
          exact (((((continuous_apply 0).comp (sys.hN_cont_t θ)).mul continuous_const).add
            (((continuous_apply 1).comp (sys.hN_cont_t θ)).mul continuous_const)).add
            (((continuous_apply 2).comp (sys.hN_cont_t θ)).mul continuous_const)).continuousOn
        have h0_ne := hNj_ne 0 ⟨le_rfl, hTpos.le⟩
        have hT_ne := hNj_ne (sys.T n θ) ⟨hTpos.le, le_rfl⟩
        by_contra hle
        push Not at hle
        have hneg : dotProduct (sys.N (sys.T n θ) θ) e_j * dotProduct (sys.N 0 θ) e_j < 0 :=
          lt_of_le_of_ne hle (mul_ne_zero hT_ne h0_ne)
        rcases lt_or_gt_of_ne h0_ne with h0lt | h0gt
        · have hTgt : 0 < dotProduct (sys.N (sys.T n θ) θ) e_j := by nlinarith
          obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc hTpos.le hcont ⟨h0lt.le, hTgt.le⟩
          exact hNj_ne c hc hcz
        · have hTlt : dotProduct (sys.N (sys.T n θ) θ) e_j < 0 := by nlinarith
          obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc' hTpos.le hcont ⟨hTlt.le, h0gt.le⟩
          exact hNj_ne c hc hcz
      -- From (eq:turn) dotted with e_j: (d_j - lam) (N(t) · e_j) = B'(t) (x(t) · e_j)
      have hDsymm : (D - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ))ᵀ = D - lam • 1 := by
        rw [Matrix.transpose_sub, posDef_symm hD, Matrix.transpose_smul, Matrix.transpose_one]
      have hturn_j0 : (d_j - lam) * dotProduct (sys.N 0 θ) e_j =
          dotProduct p (sys.N 0 θ) * dotProduct p e_j := by
        have h := congrArg (fun w => dotProduct e_j w) hturn0
        rw [dot_mulVec_symm hDsymm, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          hDej, ← sub_smul, smul_dotProduct, smul_eq_mul, dotProduct_smul, smul_eq_mul,
          dotProduct_comm e_j (sys.N 0 θ), dotProduct_comm e_j p] at h
        exact h
      have hturn_jT : (d_j - lam) * dotProduct (sys.N (sys.T n θ) θ) e_j =
          dotProduct (sys.γ (sys.T n θ) θ) (sys.N (sys.T n θ) θ) *
            dotProduct (sys.γ (sys.T n θ) θ) e_j := by
        have h := congrArg (fun w => dotProduct e_j w) hturnT
        rw [dot_mulVec_symm hDsymm, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          hDej, ← sub_smul, smul_dotProduct, smul_eq_mul, dotProduct_smul, smul_eq_mul,
          dotProduct_comm e_j (sys.N (sys.T n θ) θ), dotProduct_comm e_j (sys.γ (sys.T n θ) θ)] at h
        exact h
      -- Alternating sign of y'(T_n θ) from sign_deriv_at_nth_zero!
      have hy_cont : ContinuousOn (fun s => sys.y s θ) (Icc (0 : ℝ) (sys.T n θ)) :=
        (sys.hy_cont_joint.comp (continuous_id.prodMk continuous_const)).continuousOn
      have hsign_y' : 0 < (-1 : ℝ) ^ n * deriv (fun s => sys.y s θ) (sys.T n θ) :=
        sign_deriv_at_nth_zero (sys.hy_zero θ) (by rw [sys.hy_deriv_zero θ]; norm_num)
          hy_cont (sys.hy_diff_t 0 θ) hnth
      -- Combine to prove 0 < (q · e_j) * (((-1)^n • p) · e_j)
      have hsign_x : 0 < dotProduct (sys.γ (sys.T n θ) θ) e_j *
          dotProduct (((-1 : ℝ) ^ n) • p) e_j := by
        rw [smul_dotProduct, smul_eq_mul]
        have hprod : ((d_j - lam) ^ 2 * (dotProduct (sys.N (sys.T n θ) θ) e_j *
            dotProduct (sys.N 0 θ) e_j)) =
            ((dotProduct p (sys.N 0 θ)) ^ 2 *
              ((-1 : ℝ) ^ n * deriv (fun s => sys.y s θ) (sys.T n θ))) *
            (dotProduct (sys.γ (sys.T n θ) θ) e_j * ((-1 : ℝ) ^ n * dotProduct p e_j)) := by
          have hsq1 : ((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          have hmul : ((d_j - lam) * dotProduct (sys.N (sys.T n θ) θ) e_j) *
              ((d_j - lam) * dotProduct (sys.N 0 θ) e_j) =
              (dotProduct (sys.γ (sys.T n θ) θ) (sys.N (sys.T n θ) θ) *
                dotProduct (sys.γ (sys.T n θ) θ) e_j) *
              (dotProduct p (sys.N 0 θ) * dotProduct p e_j) := by
            rw [hturn_jT, hturn_j0]
          rw [hB'T_eq] at hmul
          calc (d_j - lam) ^ 2 * (dotProduct (sys.N (sys.T n θ) θ) e_j * dotProduct (sys.N 0 θ) e_j)
              = ((d_j - lam) * dotProduct (sys.N (sys.T n θ) θ) e_j) *
                  ((d_j - lam) * dotProduct (sys.N 0 θ) e_j) := by ring
            _ = (dotProduct p (sys.N 0 θ) * deriv (fun s => sys.y s θ) (sys.T n θ) *
                  dotProduct (sys.γ (sys.T n θ) θ) e_j) *
                  (dotProduct p (sys.N 0 θ) * dotProduct p e_j) := hmul
            _ = (dotProduct p (sys.N 0 θ)) ^ 2 * deriv (fun s => sys.y s θ) (sys.T n θ) *
                  dotProduct (sys.γ (sys.T n θ) θ) e_j * dotProduct p e_j *
                  (((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n)) := by rw [hsq1, mul_one]; ring
            _ = _ := by ring
        have hpos_L : 0 < (d_j - lam) ^ 2 * (dotProduct (sys.N (sys.T n θ) θ) e_j *
            dotProduct (sys.N 0 θ) e_j) :=
          mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hdj_ne)) hNj_same
        have hpos_C : 0 < (dotProduct p (sys.N 0 θ)) ^ 2 *
            ((-1 : ℝ) ^ n * deriv (fun s => sys.y s θ) (sys.T n θ)) :=
          mul_pos (sq_pos_of_ne_zero hB'0_zero) hsign_y'
        nlinarith
      -- Package (-1)^n p ∈ confocalCurve D lam and V(0) ⊥ (D - lam I)⁻¹ ((-1)^n p)
      have hsq1 : ((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hpmem_conf : ((-1 : ℝ) ^ n • p) ∈ confocalCurve D lam := by
        have hp_conf : p ∈ confocalCurve D lam := by simpa [sys.hγ_zero θ] using hconf0.1
        refine ⟨?_, ?_⟩
        · simp only [ellipsoidSet, mem_ofPred_eq, Matrix.mulVec_smul, smul_dotProduct,
            dotProduct_smul, smul_eq_mul]
          calc (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * dotProduct p (D⁻¹.mulVec p))
              = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * dotProduct p (D⁻¹.mulVec p) := by ring
            _ = 1 := by rw [hsq1, hp, mul_one]
        · simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
          calc (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n *
                dotProduct p ((D - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹.mulVec p))
              = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
                dotProduct p ((D - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹.mulVec p) := by ring
            _ = 1 := by rw [hsq1, hp_conf.2, mul_one]
      have hV0_conf : dotProduct (sys.V 0 θ)
          ((D - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹.mulVec (((-1 : ℝ) ^ n) • p)) = 0 := by
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
        have h := hconf0.2.1
        rw [sys.hγ_zero θ] at h
        rw [h, mul_zero]
      have hlam_ne0 : lam ≠ 0 := by linarith
      exact ⟨lam, e_j, d_j, hlam_ne0, hinv.1, hej_unit, hDej, hext, hpmem_conf, hconfT.1, hsign_x,
        hV0_conf, hconfT.2.1⟩
    -- Now split into upper interval d₂ < lam < d₃ vs lower interval d₁ < lam < d₂
    rcases lt_or_gt_of_ne hlam_ne2 with hd2_lt | hlt_d2
    · -- Upper interval: d₂ < lam < d₃ -> track e₃ (max eigenvalue d₃)!
      apply hfinish e₃ d₃ he₃ hD₃ hlam_ne3
      · left
        refine ⟨hlt_d3, fun v hv hv3 => ?_⟩
        rw [hD_quad v, hv3]
        have hnv : (dotProduct v e₁) ^ 2 + (dotProduct v e₂) ^ 2 = 1 := by
          have h := hnorm_sq v; rw [hv, hv3] at h; linarith
        have h1 : d₁ * (dotProduct v e₁) ^ 2 ≤ d₂ * (dotProduct v e₁) ^ 2 :=
          mul_le_mul_of_nonneg_right hd12 (sq_nonneg _)
        have h2 : d₂ * ((dotProduct v e₁) ^ 2 + (dotProduct v e₂) ^ 2) = d₂ := by
          rw [hnv, mul_one]
        linarith
      · intro t _ hN3
        have hF_t : lam = dotProduct (sys.N t θ) (D.mulVec (sys.N t θ)) -
            (dotProduct (sys.γ t θ) (sys.N t θ)) ^ 2 := by
          have h1 := (hF_all.1 t).symm
          rw [ellL_mulVec_apply, dotProduct_sub, dotProduct_smul, smul_eq_mul,
            dotProduct_comm (sys.N t θ) (sys.γ t θ)] at h1
          dsimp [lam]; linarith
        rw [hD_quad (sys.N t θ), hN3] at hF_t
        have hN_sq : (dotProduct (sys.N t θ) e₁) ^ 2 + (dotProduct (sys.N t θ) e₂) ^ 2 = 1 := by
          have h := hnorm_sq (sys.N t θ)
          rw [sys.hN_unit t θ, hN3] at h
          linarith
        have h1 : d₁ * (dotProduct (sys.N t θ) e₁) ^ 2 ≤ d₂ * (dotProduct (sys.N t θ) e₁) ^ 2 :=
          mul_le_mul_of_nonneg_right hd12 (sq_nonneg _)
        have h2 : d₂ * ((dotProduct (sys.N t θ) e₁) ^ 2 + (dotProduct (sys.N t θ) e₂) ^ 2) = d₂ := by
          rw [hN_sq, mul_one]
        have hsq_nn : 0 ≤ (dotProduct (sys.γ t θ) (sys.N t θ)) ^ 2 := sq_nonneg _
        linarith
    · -- Lower interval: d₁ < lam < d₂ -> track e₁ (min eigenvalue d₁) via Cauchy-Schwarz!
      apply hfinish e₁ d₁ he₁ hD₁ hlam_ne1
      · right
        refine ⟨hd1_lt, fun v hv hv1 => ?_⟩
        rw [hD_quad v, hv1]
        have hnv : (dotProduct v e₂) ^ 2 + (dotProduct v e₃) ^ 2 = 1 := by
          have h := hnorm_sq v; rw [hv, hv1] at h; linarith
        have h3 : d₂ * (dotProduct v e₃) ^ 2 ≤ d₃ * (dotProduct v e₃) ^ 2 :=
          mul_le_mul_of_nonneg_right hd23 (sq_nonneg _)
        have hsum : d₂ * ((dotProduct v e₂) ^ 2 + (dotProduct v e₃) ^ 2) = d₂ := by
          rw [hnv, mul_one]
        linarith
      · intro t _
        exact lower_interval_N1_ne_zero hD hd₁ hd12 hd23 hlt_d2 he₁ he₂ he₃ he₁₂ he₁₃ he₂₃
          hD₁ hD₂ hD₃ (sys.hγ_mem t θ) (sys.hN_tan t θ) (sys.hN_unit t θ)
          (hF_all.1 t).symm hD_quad hDinv_quad hnorm_sq

/-- Full proof of Theorem 1 (`thm:sinclair`). -/
theorem thm_sinclair_proof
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
  have hcu := ell_cusp_count_and_umbilic hD hp sys
  refine ⟨fun n hn θ => ell_variation_formula hD sys n hn θ, ?_, hcu.2⟩
  intro hnonumb n hn
  obtain ⟨hset, hfin, hcard, hcusp⟩ := hcu.1 hnonumb n hn
  refine ⟨hset, hfin, hcard, fun θ hθ hT'0 =>
    ⟨hcusp θ hθ hT'0, ell_curvature_line_parity hD hp sys hnonumb hn hT'0⟩⟩

end CausticsLiouville
