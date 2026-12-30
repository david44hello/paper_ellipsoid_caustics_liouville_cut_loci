-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CausticsLiouville.Defs
public import CausticsLiouville.EllipsoidAlgebra
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public noncomputable section

open Set MeasureTheory Filter Topology

namespace CausticsLiouville

/-!
# Concrete Compiled Non-Vacuous Witnesses

Verifies that our core definitions and input structures are non-vacuous on concrete
examples (both the unit sphere `D = I₃` and a triaxial non-umbilic ellipsoid
`D = diag(1, 2, 3)` with a concrete non-umbilic point `p ∈ E(D)`).
-/

/-- The unit sphere `D = I₃` is positive definite and `p = (1, 0, 0)` lies on `E(I₃)`. -/
theorem unitSphere_posDef_mem :
    (1 : Matrix (Fin 3) (Fin 3) ℝ).PosDef ∧
    (![1, 0, 0] : Fin 3 → ℝ) ∈ ellipsoidSet (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  refine ⟨Matrix.PosDef.one, ?_⟩
  simp [ellipsoidSet, dotProduct, Fin.sum_univ_three]

/-- Concrete triaxial ellipsoid `D = diag(1, 2, 3)` with a non-umbilic point
`p = (1/√3, √(2/3), 1)` lying on `E(D)` (so `¬ IsUmbilic D p`). -/
def triaxialD : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, 2, 3]

def triaxialP : Fin 3 → ℝ :=
  ![1 / Real.sqrt 3, Real.sqrt (2 / 3), 1]

theorem triaxial_posDef : triaxialD.PosDef := by
  rw [triaxialD, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

private theorem triaxialD_inv :
    triaxialD⁻¹ = Matrix.diagonal ![1, (2 : ℝ)⁻¹, (3 : ℝ)⁻¹] := by
  apply Matrix.inv_eq_right_inv
  rw [triaxialD, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal]

theorem triaxial_mem : triaxialP ∈ ellipsoidSet triaxialD := by
  simp only [ellipsoidSet, mem_ofPred_eq, triaxialD_inv, Matrix.mulVec_diagonal, dotProduct,
    Fin.sum_univ_three, triaxialP, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h23 : (Real.sqrt (2 / 3)) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have h1 : (1 / Real.sqrt 3) * (1 * (1 / Real.sqrt 3)) = 1 / 3 := by
    have : (1 / Real.sqrt 3) * (1 * (1 / Real.sqrt 3)) = 1 / (Real.sqrt 3) ^ 2 := by ring
    rw [this, h3]
  have h2 : Real.sqrt (2 / 3) * (2⁻¹ * Real.sqrt (2 / 3)) = 1 / 3 := by
    have : Real.sqrt (2 / 3) * (2⁻¹ * Real.sqrt (2 / 3)) = 2⁻¹ * (Real.sqrt (2 / 3)) ^ 2 := by ring
    rw [this, h23]; norm_num
  linarith

theorem triaxial_nonumbilic : ¬ IsUmbilic triaxialD triaxialP := by
  have hHpos : 0 < ellH triaxialD triaxialP := by
    rw [ellH, Real.sqrt_pos, triaxialD_inv]
    simp only [Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three, triaxialP,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have h1 : 0 ≤ (1 * (1 / Real.sqrt 3)) * (1 * (1 / Real.sqrt 3)) := mul_self_nonneg _
    have h2 : 0 ≤ (2⁻¹ * Real.sqrt (2 / 3)) * (2⁻¹ * Real.sqrt (2 / 3)) := mul_self_nonneg _
    have h3 : (0 : ℝ) < (3⁻¹ * 1) * (3⁻¹ * 1) := by norm_num
    linarith
  intro ⟨c, hc⟩
  let Z₁ : Fin 3 → ℝ := ![-(Real.sqrt (2 / 3)), 2 / Real.sqrt 3, 0]
  let Z₂ : Fin 3 → ℝ := ![-(1 / 3 : ℝ), 0, 1 / Real.sqrt 3]
  have hZ₁_tan : IsTangentToEllipsoid triaxialD triaxialP Z₁ := by
    rw [IsTangentToEllipsoid, ellU, smul_dotProduct, smul_eq_mul, triaxialD_inv]
    simp only [Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three, triaxialP, Z₁,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have h0 : 1 * (1 / Real.sqrt 3) * -(Real.sqrt (2 / 3)) +
        2⁻¹ * Real.sqrt (2 / 3) * (2 / Real.sqrt 3) + 3⁻¹ * 1 * 0 = 0 := by ring
    rw [h0, mul_zero]
  have hZ₂_tan : IsTangentToEllipsoid triaxialD triaxialP Z₂ := by
    rw [IsTangentToEllipsoid, ellU, smul_dotProduct, smul_eq_mul, triaxialD_inv]
    simp only [Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three, triaxialP, Z₂,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have h0 : 1 * (1 / Real.sqrt 3) * -(1 / 3 : ℝ) +
        2⁻¹ * Real.sqrt (2 / 3) * 0 + 3⁻¹ * 1 * (1 / Real.sqrt 3) = 0 := by ring
    rw [h0, mul_zero]
  have h12 := hc Z₁ Z₂ hZ₁_tan hZ₂_tan
  have h11 := hc Z₁ Z₁ hZ₁_tan hZ₁_tan
  have hZ₁₂_dot : dotProduct Z₁ Z₂ = Real.sqrt (2 / 3) / 3 := by
    simp only [dotProduct, Fin.sum_univ_three, Z₁, Z₂,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  have hAZ₁₂ : dotProduct (triaxialD⁻¹.mulVec Z₁) Z₂ = Real.sqrt (2 / 3) / 3 := by
    simp only [triaxialD_inv, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three, Z₁, Z₂,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  have hZ₁₁_dot : dotProduct Z₁ Z₁ = 2 := by
    simp only [dotProduct, Fin.sum_univ_three, Z₁,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have h23 : Real.sqrt (2 / 3) * Real.sqrt (2 / 3) = 2 / 3 := Real.mul_self_sqrt (by norm_num)
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hsq : (2 / Real.sqrt 3) * (2 / Real.sqrt 3) = 4 / 3 := by
      rw [div_mul_div_comm, h3]; norm_num
    nlinarith
  have hAZ₁₁ : dotProduct (triaxialD⁻¹.mulVec Z₁) Z₁ = 4 / 3 := by
    simp only [triaxialD_inv, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three, Z₁,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have h23 : Real.sqrt (2 / 3) * Real.sqrt (2 / 3) = 2 / 3 := Real.mul_self_sqrt (by norm_num)
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hsq : (2⁻¹ * (2 / Real.sqrt 3)) * (2 / Real.sqrt 3) = 2 / 3 := by
      have : (2⁻¹ * (2 / Real.sqrt 3)) * (2 / Real.sqrt 3) = 2 / (Real.sqrt 3 * Real.sqrt 3) := by ring
      rw [this, h3]
    nlinarith
  have hsq23 : 0 < Real.sqrt (2 / 3) := Real.sqrt_pos.mpr (by norm_num)
  rw [ellSecondFund, hAZ₁₂, hZ₁₂_dot] at h12
  rw [ellSecondFund, hAZ₁₁, hZ₁₁_dot] at h11
  have hcH1 : c * ellH triaxialD triaxialP = 1 := by
    have h12' : Real.sqrt (2 / 3) / 3 = c * (Real.sqrt (2 / 3) / 3) * ellH triaxialD triaxialP :=
      (div_eq_iff hHpos.ne').mp h12
    have hne : Real.sqrt (2 / 3) / 3 ≠ 0 := by positivity
    nlinarith
  have hcH2 : c * ellH triaxialD triaxialP = 2 / 3 := by
    have h11' : (4 / 3 : ℝ) = c * 2 * ellH triaxialD triaxialP :=
      (div_eq_iff hHpos.ne').mp h11
    linarith
  linarith

/-! ## Concrete compiled `EllipsoidGeodesicSystem` on the unit sphere `S² = E(I₃)` -/

theorem witness_sin_nth (n : ℕ) (hn : 1 ≤ n) :
    IsNthPositiveZero Real.sin n ((n : ℝ) * Real.pi) := by
  classical
  have hp := Real.pi_pos
  have hsin : ∀ j : ℕ, Real.sin ((j : ℝ) * Real.pi) = 0 := fun j =>
    Real.sin_eq_zero_iff.mpr ⟨(j : ℤ), by simp⟩
  have hd : ∀ t, Real.sin t = 0 →
      DifferentiableAt ℝ Real.sin t ∧ deriv Real.sin t ≠ 0 := by
    intro t ht
    refine ⟨(Real.hasDerivAt_sin t).differentiableAt, ?_⟩
    rw [(Real.hasDerivAt_sin t).deriv]
    intro hc
    have hh := Real.sin_sq_add_cos_sq t
    rw [ht, hc] at hh
    norm_num at hh
  let e : ℕ ↪ ℝ := ⟨fun i => ((i : ℝ) + 1) * Real.pi, by
    intro i j hij
    have he : (i : ℝ) + 1 = (j : ℝ) + 1 := mul_right_cancel₀ hp.ne' hij
    exact_mod_cast (add_right_cancel he)⟩
  have hzeros :
      {t ∈ Ioo (0 : ℝ) ((n : ℝ) * Real.pi) | Real.sin t = 0} =
        (↑((Finset.range (n - 1)).map e) : Set ℝ) := by
    ext t
    constructor
    · rintro ⟨ht, hz⟩
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hz
      have hm0 : (0 : ℝ) < (m : ℝ) :=
        lt_of_mul_lt_mul_right (by linarith [ht.1] : (0 : ℝ) * Real.pi < (m : ℝ) * Real.pi) hp.le
      have hmn : (m : ℝ) < (n : ℝ) :=
        lt_of_mul_lt_mul_right (by linarith [ht.2] : (m : ℝ) * Real.pi < (n : ℝ) * Real.pi) hp.le
      have hm0' : (0 : ℤ) < m := by exact_mod_cast hm0
      have hmn' : m < (n : ℤ) := by exact_mod_cast hmn
      let i := m.toNat - 1
      have hi : i < n - 1 := by unfold i; omega
      have hi' : (i : ℤ) + 1 = m := by unfold i; omega
      have hi'' : (i : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hi'
      change t ∈ (Finset.range (n - 1)).map e
      refine Finset.mem_map.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩
      change ((i : ℝ) + 1) * Real.pi = t
      rw [hi'']; linarith
    · intro ht
      change t ∈ (Finset.range (n - 1)).map e at ht
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ht
      have hi' := Finset.mem_range.mp hi
      have hil : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hiu : (i : ℝ) + 1 < (n : ℝ) := by exact_mod_cast (show i + 1 < n by omega)
      change ((i : ℝ) + 1) * Real.pi ∈ Ioo (0 : ℝ) ((n : ℝ) * Real.pi) ∧
        Real.sin (((i : ℝ) + 1) * Real.pi) = 0
      exact ⟨⟨mul_pos hil hp, mul_lt_mul_of_pos_right hiu hp⟩, by simpa using hsin (i + 1)⟩
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine ⟨hn, mul_pos hn' hp, ⟨hsin n, hd _ (hsin n)⟩, fun t _ => hd t, ?_, ?_⟩
  · rw [hzeros]; exact Finset.finite_toSet _
  · rw [hzeros, Set.ncard_coe_finset, Finset.card_map, Finset.card_range]

private theorem ellH_one_eq_one {x : Fin 3 → ℝ} (hx : dotProduct x x = 1) :
    ellH (1 : Matrix (Fin 3) (Fin 3) ℝ) x = 1 := by
  simp [ellH, hx]

private theorem ellU_one_eq {x : Fin 3 → ℝ} (hx : dotProduct x x = 1) :
    ellU (1 : Matrix (Fin 3) (Fin 3) ℝ) x = x := by
  simp [ellU, ellH_one_eq_one hx]

/-- Concrete compiled `EllipsoidGeodesicSystem` on the unit sphere `S² = E(I₃)` at `p = (1, 0, 0)`,
witnessing joint consistency and non-vacuity of all fields of `EllipsoidGeodesicSystem`. -/
def unitSphereGeodesicSystem :
    EllipsoidGeodesicSystem (1 : Matrix (Fin 3) (Fin 3) ℝ) (![1, 0, 0] : Fin 3 → ℝ) where
  e₁ := ![0, 1, 0]
  e₂ := ![0, 0, 1]
  he₁_tan := by
    have hp : dotProduct (![1, 0, 0] : Fin 3 → ℝ) ![1, 0, 0] = 1 := by
      simp [dotProduct, Fin.sum_univ_three]
    rw [IsTangentToEllipsoid, ellU_one_eq hp]
    simp [dotProduct, Fin.sum_univ_three]
  he₂_tan := by
    have hp : dotProduct (![1, 0, 0] : Fin 3 → ℝ) ![1, 0, 0] = 1 := by
      simp [dotProduct, Fin.sum_univ_three]
    rw [IsTangentToEllipsoid, ellU_one_eq hp]
    simp [dotProduct, Fin.sum_univ_three]
  he₁_unit := by simp [dotProduct, Fin.sum_univ_three]
  he₂_unit := by simp [dotProduct, Fin.sum_univ_three]
  he₁₂_orth := by simp [dotProduct, Fin.sum_univ_three]
  he₂_rot := by
    have hp : dotProduct (![1, 0, 0] : Fin 3 → ℝ) ![1, 0, 0] = 1 := by
      simp [dotProduct, Fin.sum_univ_three]
    rw [ellQuarterTurn, ellU_one_eq hp]
    ext i; fin_cases i <;> simp [cross3]
  γ := fun t θ => ![Real.cos t, Real.sin t * Real.cos θ, Real.sin t * Real.sin θ]
  V := fun t θ => ![-Real.sin t, Real.cos t * Real.cos θ, Real.cos t * Real.sin θ]
  N := fun _ θ => ![0, -Real.sin θ, Real.cos θ]
  y := fun t _ => Real.sin t
  T := fun n _ => (n : ℝ) * Real.pi
  hγ_mem := fun t θ => by
    simp only [ellipsoidSet, mem_ofPred_eq, inv_one, Matrix.one_mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have h1 := Real.sin_sq_add_cos_sq t
    have h2 := Real.sin_sq_add_cos_sq θ
    nlinarith
  hγ_zero := fun θ => by ext i; fin_cases i <;> simp
  hV_zero := fun θ => by ext i; fin_cases i <;> simp
  hN_zero := fun θ => by ext i; fin_cases i <;> simp
  hγ_per := fun t θ => by
    ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
  hV_per := fun t θ => by
    ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
  hN_per := fun _ θ => by
    ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
  hy_per := fun _ _ => rfl
  hT_per := fun _ _ => rfl
  hV_tan := fun t θ => by
    have hγ : dotProduct (![Real.cos t, Real.sin t * Real.cos θ, Real.sin t * Real.sin θ] : Fin 3 → ℝ)
        ![Real.cos t, Real.sin t * Real.cos θ, Real.sin t * Real.sin θ] = 1 := by
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have h1 := Real.sin_sq_add_cos_sq t
      have h2 := Real.sin_sq_add_cos_sq θ
      nlinarith
    rw [IsTangentToEllipsoid, ellU_one_eq hγ]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have h2 := Real.sin_sq_add_cos_sq θ
    linear_combination (Real.sin t * Real.cos t) * h2
  hN_tan := fun t θ => by
    have hγ : dotProduct (![Real.cos t, Real.sin t * Real.cos θ, Real.sin t * Real.sin θ] : Fin 3 → ℝ)
        ![Real.cos t, Real.sin t * Real.cos θ, Real.sin t * Real.sin θ] = 1 := by
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have h1 := Real.sin_sq_add_cos_sq t
      have h2 := Real.sin_sq_add_cos_sq θ
      nlinarith
    rw [IsTangentToEllipsoid, ellU_one_eq hγ]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  hV_unit := fun t θ => by
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have h1 := Real.sin_sq_add_cos_sq t
    have h2 := Real.sin_sq_add_cos_sq θ
    nlinarith
  hN_unit := fun _ θ => by
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have h2 := Real.sin_sq_add_cos_sq θ
    nlinarith
  hVN_orth := fun t θ => by
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  hN_rot := fun t θ => by
    have hγ : dotProduct (![Real.cos t, Real.sin t * Real.cos θ, Real.sin t * Real.sin θ] : Fin 3 → ℝ)
        ![Real.cos t, Real.sin t * Real.cos θ, Real.sin t * Real.sin θ] = 1 := by
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have h1 := Real.sin_sq_add_cos_sq t
      have h2 := Real.sin_sq_add_cos_sq θ
      nlinarith
    rw [ellQuarterTurn, ellU_one_eq hγ]
    have h1 := Real.sin_sq_add_cos_sq t
    ext i; fin_cases i
    · simp [cross3]; ring
    · simp [cross3]; linear_combination (Real.sin θ) * h1
    · simp [cross3]; linear_combination -(Real.cos θ) * h1
  hγ_deriv_t := fun t θ => by
    apply hasDerivAt_pi3
    intro i; fin_cases i
    · simpa using Real.hasDerivAt_cos t
    · simpa using (Real.hasDerivAt_sin t).mul_const (Real.cos θ)
    · simpa using (Real.hasDerivAt_sin t).mul_const (Real.sin θ)
  hV_deriv_t := fun t θ => by
    refine ⟨-1, ?_⟩
    have hγ : dotProduct (![Real.cos t, Real.sin t * Real.cos θ, Real.sin t * Real.sin θ] : Fin 3 → ℝ)
        ![Real.cos t, Real.sin t * Real.cos θ, Real.sin t * Real.sin θ] = 1 := by
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have h1 := Real.sin_sq_add_cos_sq t
      have h2 := Real.sin_sq_add_cos_sq θ
      nlinarith
    rw [ellU_one_eq hγ]
    apply hasDerivAt_pi3
    intro i; fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, neg_one_mul]
      exact (Real.hasDerivAt_sin t).neg
    · simpa [neg_mul] using (Real.hasDerivAt_cos t).mul_const (Real.cos θ)
    · simpa [neg_mul] using (Real.hasDerivAt_cos t).mul_const (Real.sin θ)
  hN_deriv_t := fun t θ => ⟨0, by simpa using hasDerivAt_const t (![0, -Real.sin θ, Real.cos θ] : Fin 3 → ℝ)⟩
  hV_cont_t := fun θ => by
    rw [continuous_pi_iff]
    intro i; fin_cases i
    · exact Real.continuous_sin.neg
    · exact Real.continuous_cos.mul continuous_const
    · exact Real.continuous_cos.mul continuous_const
  hN_cont_t := fun _ => continuous_const
  hy_zero := fun _ => Real.sin_zero
  hy_deriv_zero := fun _ => by simp [(Real.hasDerivAt_sin 0).deriv]
  hy_diff_t := fun t _ => (Real.hasDerivAt_sin t).differentiableAt
  hy_deriv_diff_t := fun t _ => by
    have h : (fun s => deriv Real.sin s) = Real.cos := funext fun s => (Real.hasDerivAt_sin s).deriv
    rw [h]; exact (Real.hasDerivAt_cos t).differentiableAt
  hy_jacobi := fun t θ => by
    have hγ : dotProduct (![Real.cos t, Real.sin t * Real.cos θ, Real.sin t * Real.sin θ] : Fin 3 → ℝ)
        ![Real.cos t, Real.sin t * Real.cos θ, Real.sin t * Real.sin θ] = 1 := by
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have h1 := Real.sin_sq_add_cos_sq t
      have h2 := Real.sin_sq_add_cos_sq θ
      nlinarith
    have hK : ellCurv (1 : Matrix (Fin 3) (Fin 3) ℝ)
        ![Real.cos t, Real.sin t * Real.cos θ, Real.sin t * Real.sin θ] = 1 := by
      simp [ellCurv, ellH_one_eq_one hγ]
    have h1 : (fun s => deriv Real.sin s) = Real.cos := funext fun s => (Real.hasDerivAt_sin s).deriv
    rw [h1, (Real.hasDerivAt_cos t).deriv, hK]; ring
  hγ_deriv_θ := fun t θ => by
    apply hasDerivAt_pi3
    intro i; fin_cases i
    · simpa using hasDerivAt_const θ (Real.cos t)
    · simpa [mul_neg] using (Real.hasDerivAt_cos θ).const_mul (Real.sin t)
    · simpa using (Real.hasDerivAt_sin θ).const_mul (Real.sin t)
  hN_deriv_θ := fun t θ => by
    refine ⟨-Real.sin t, ?_⟩
    have hγ : dotProduct (![Real.cos t, Real.sin t * Real.cos θ, Real.sin t * Real.sin θ] : Fin 3 → ℝ)
        ![Real.cos t, Real.sin t * Real.cos θ, Real.sin t * Real.sin θ] = 1 := by
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have h1 := Real.sin_sq_add_cos_sq t
      have h2 := Real.sin_sq_add_cos_sq θ
      nlinarith
    rw [ellU_one_eq hγ, (Real.hasDerivAt_sin t).deriv]
    have h1 := Real.sin_sq_add_cos_sq t
    apply hasDerivAt_pi3
    intro i; fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact (hasDerivAt_const θ (0 : ℝ)).congr_deriv (by ring)
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      exact (Real.hasDerivAt_sin θ).neg.congr_deriv (by linear_combination (Real.cos θ) * h1)
    · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact (Real.hasDerivAt_cos θ).congr_deriv (by linear_combination (Real.sin θ) * h1)
  hz_zero := fun θ => by simp [deriv_const]
  hz_deriv_zero := fun θ => by simp [deriv_const]
  hz_diff_t := fun t θ => by simp [deriv_const]
  hz_deriv_diff_t := fun t θ => by simp [deriv_const]
  hz_ode := fun t θ => by
    have hγ : dotProduct (![Real.cos t, Real.sin t * Real.cos θ, Real.sin t * Real.sin θ] : Fin 3 → ℝ)
        ![Real.cos t, Real.sin t * Real.cos θ, Real.sin t * Real.sin θ] = 1 := by
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have h1 := Real.sin_sq_add_cos_sq t
      have h2 := Real.sin_sq_add_cos_sq θ
      nlinarith
    have hKN : ellCurvDirDeriv (1 : Matrix (Fin 3) (Fin 3) ℝ)
        ![Real.cos t, Real.sin t * Real.cos θ, Real.sin t * Real.sin θ]
        ![0, -Real.sin θ, Real.cos θ] = 0 := by
      rw [ellCurvDirDeriv, ellU_one_eq hγ]
      have hdot : dotProduct ((1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹.mulVec
          ![Real.cos t, Real.sin t * Real.cos θ, Real.sin t * Real.sin θ])
          ![0, -Real.sin θ, Real.cos θ] = 0 := by
        simp only [inv_one, Matrix.one_mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]; ring
      rw [hdot, mul_zero]
    simp [deriv_const, hKN]
  hKN_cont_t := fun θ => by
    have h0 : (fun t => ellCurvDirDeriv (1 : Matrix (Fin 3) (Fin 3) ℝ)
        ![Real.cos t, Real.sin t * Real.cos θ, Real.sin t * Real.sin θ]
        ![0, -Real.sin θ, Real.cos θ]) = fun _ => 0 := by
      funext t
      have hγ : dotProduct (![Real.cos t, Real.sin t * Real.cos θ, Real.sin t * Real.sin θ] : Fin 3 → ℝ)
          ![Real.cos t, Real.sin t * Real.cos θ, Real.sin t * Real.sin θ] = 1 := by
        simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        have h1 := Real.sin_sq_add_cos_sq t
        have h2 := Real.sin_sq_add_cos_sq θ
        nlinarith
      rw [ellCurvDirDeriv, ellU_one_eq hγ]
      have hdot : dotProduct ((1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹.mulVec
          ![Real.cos t, Real.sin t * Real.cos θ, Real.sin t * Real.sin θ])
          ![0, -Real.sin θ, Real.cos θ] = 0 := by
        simp only [inv_one, Matrix.one_mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]; ring
      rw [hdot, mul_zero]
    rw [h0]; exact continuous_const
  hT_nth := fun n hn _ => witness_sin_nth n hn
  hT_diff := fun _ _ _ => differentiableAt_const _
  hT_ift := fun _ _ _ => by simp [deriv_const]
  hy_cont_joint := Real.continuous_sin.comp continuous_fst
  hy_deriv_cont_joint := by
    have h : (fun q : ℝ × ℝ => deriv Real.sin q.1) = fun q => Real.cos q.1 :=
      funext fun q => (Real.hasDerivAt_sin q.1).deriv
    rw [h]; exact Real.continuous_cos.comp continuous_fst
  hγ_cont_joint := by
    rw [continuous_pi_iff]
    intro i; fin_cases i
    · exact Real.continuous_cos.comp continuous_fst
    · exact (Real.continuous_sin.comp continuous_fst).mul (Real.continuous_cos.comp continuous_snd)
    · exact (Real.continuous_sin.comp continuous_fst).mul (Real.continuous_sin.comp continuous_snd)
  hT_cont := fun _ _ => continuous_const

/-! ## Remark 5 polynomial verification -/

/-- Remark 5: for `A(λ) = 1 + ε λ + ε² λ²` with `ε > 0`, `A(λ) > 0` for all `λ ∈ ℝ` and the
third derivative of `(λ + 1) A(λ)` equals `6 ε² > 0` (violating Itoh–Kiyohara's test `(8.1)`). -/
theorem remark5_poly_witness {ε : ℝ} (hε : 0 < ε) (lam : ℝ) :
    0 < 1 + ε * lam + ε ^ 2 * lam ^ 2 ∧
    deriv (deriv (deriv (fun x : ℝ => (x + 1) * (1 + ε * x + ε ^ 2 * x ^ 2)))) lam = 6 * ε ^ 2 ∧
    0 < 6 * ε ^ 2 := by
  refine ⟨by nlinarith [sq_nonneg (1 + ε * lam / 2), sq_nonneg (ε * lam)], ?_, by positivity⟩
  have h1 : ∀ x : ℝ, HasDerivAt (fun t => (t + 1) * (1 + ε * t + ε ^ 2 * t ^ 2))
      (1 + ε + 2 * (ε + ε ^ 2) * x + 3 * ε ^ 2 * x ^ 2) x := fun x => by
    have heq : (fun t => (t + 1) * (1 + ε * t + ε ^ 2 * t ^ 2)) =
        fun t => 1 + (1 + ε) * t + (ε + ε ^ 2) * t ^ 2 + ε ^ 2 * t ^ 3 := by
      funext t; ring
    rw [heq]
    have hd := ((((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).const_mul (1 + ε))).add
      ((hasDerivAt_pow 2 x).const_mul (ε + ε ^ 2))).add
      ((hasDerivAt_pow 3 x).const_mul (ε ^ 2)))
    exact hd.congr_deriv (by ring)
  have hd1 : deriv (fun t => (t + 1) * (1 + ε * t + ε ^ 2 * t ^ 2)) =
      fun x => 1 + ε + 2 * (ε + ε ^ 2) * x + 3 * ε ^ 2 * x ^ 2 :=
    funext fun x => (h1 x).deriv
  have h2 : ∀ x : ℝ, HasDerivAt (fun t => 1 + ε + 2 * (ε + ε ^ 2) * t + 3 * ε ^ 2 * t ^ 2)
      (2 * (ε + ε ^ 2) + 6 * ε ^ 2 * x) x := fun x => by
    have hd := ((hasDerivAt_const x (1 + ε)).add ((hasDerivAt_id x).const_mul (2 * (ε + ε ^ 2)))).add
      ((hasDerivAt_pow 2 x).const_mul (3 * ε ^ 2))
    exact hd.congr_deriv (by ring)
  have hd2 : deriv (fun t => 1 + ε + 2 * (ε + ε ^ 2) * t + 3 * ε ^ 2 * t ^ 2) =
      fun x => 2 * (ε + ε ^ 2) + 6 * ε ^ 2 * x :=
    funext fun x => (h2 x).deriv
  have h3 : HasDerivAt (fun t => 2 * (ε + ε ^ 2) + 6 * ε ^ 2 * t) (6 * ε ^ 2) lam := by
    have hd := (hasDerivAt_const lam (2 * (ε + ε ^ 2))).add ((hasDerivAt_id lam).const_mul (6 * ε ^ 2))
    exact hd.congr_deriv (by ring)
  rw [hd1, hd2, h3.deriv]

end CausticsLiouville
