-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CausticsLiouville.Defs
public import CausticsLiouville.Variation
public import CausticsLiouville.LiouvilleSigns
public import CausticsLiouville.LiouvilleWeights
public import CausticsLiouville.CutArcTopology
public import CausticsLiouville.LiouvilleSwapAndMonotone
public import CausticsLiouville.LiouvilleTurnWeights
public import CausticsLiouville.CoordArcCore
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public noncomputable section

open Set MeasureTheory Filter Topology

namespace CausticsLiouville

/-!
# Top-Level Proofs of Theorem 2 (`thm_six`) and Theorem 3 (`thm_arc`)

Connects `LiouvilleWeights`, `LiouvilleTurnWeights`, `CutArcTopology`, and `CoordArcCore`.
Also provides the little-o shortening theorem (`shortening_little_o`), which requires only
`HasDerivAt T₁ c θ₀` (`m = 1`) or `HasDerivAt (deriv T₁) (2*c) θ₀` (`m = 2`) with no `C³` bound.
-/

/-- Helper: little-o Taylor bound for `m = 1` from `HasDerivAt T₁ c θ₀`. -/
private theorem little_o_of_hasDerivAt {T₁ : ℝ → ℝ} {θ₀ c : ℝ}
    (h : HasDerivAt T₁ c θ₀) :
    ∀ ε > 0, ∃ δ > 0, ∀ φ : ℝ, |φ| < δ → |T₁ (θ₀ + φ) - T₁ θ₀ - c * φ| ≤ ε * |φ| := by
  intro ε hε
  have h1 := hasDerivAt_iff_isLittleO.mp h
  rw [Asymptotics.isLittleO_iff] at h1
  have hmem := h1 hε
  rw [Metric.eventually_nhds_iff] at hmem
  obtain ⟨δ, hδ, hball⟩ := hmem
  refine ⟨δ, hδ, fun φ hφ => ?_⟩
  have hdist : dist (θ₀ + φ) θ₀ < δ := by
    rw [Real.dist_eq, add_sub_cancel_left]; exact hφ
  have hb := hball hdist
  simpa [Real.norm_eq_abs, add_sub_cancel_left, mul_comm] using hb

/-- Helper: little-o Taylor bound for `m = 2` from `T₁'(θ₀) = 0` and `HasDerivAt (deriv T₁) (2*c) θ₀`,
given `T₁` differentiable on an open neighborhood of `θ₀`. -/
private theorem little_o_sq_of_hasDerivAt_deriv {T₁ : ℝ → ℝ} {θ₀ c : ℝ}
    {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hdiff : ∀ x, |x - θ₀| < δ₁ → DifferentiableAt ℝ T₁ x)
    (h0 : deriv T₁ θ₀ = 0)
    (h2 : HasDerivAt (deriv T₁) (2 * c) θ₀) :
    ∀ ε > 0, ∃ δ > 0, ∀ φ : ℝ, |φ| < δ →
      |T₁ (θ₀ + φ) - T₁ θ₀ - c * φ ^ 2| ≤ ε * |φ| ^ 2 := by
  intro ε hε
  have hlin := little_o_of_hasDerivAt h2 ε hε
  obtain ⟨δ₂, hδ₂, hbound⟩ := hlin
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun φ hφ => ?_⟩
  have hφ1 : |φ| < δ₁ := lt_of_lt_of_le hφ (min_le_left _ _)
  have hφ2 : |φ| < δ₂ := lt_of_lt_of_le hφ (min_le_right _ _)
  rcases eq_or_ne φ 0 with rfl | hφne
  · simp
  -- Apply MVT to g(t) = T₁(θ₀ + t) - T₁(θ₀) - c * t² on [0, φ] (or [φ, 0])
  let g : ℝ → ℝ := fun t => T₁ (θ₀ + t) - T₁ θ₀ - c * t ^ 2
  have hg0 : g 0 = 0 := by simp [g]
  have hg_deriv : ∀ t, |t| ≤ |φ| → HasDerivAt g (deriv T₁ (θ₀ + t) - 2 * c * t) t := by
    intro t ht
    have hadd : HasDerivAt (fun s => θ₀ + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add θ₀
    have hT := (hdiff (θ₀ + t) (by rw [add_sub_cancel_left]; exact lt_of_le_of_lt ht hφ1)).hasDerivAt.comp t hadd
    have hsq : HasDerivAt (fun s : ℝ => c * s ^ 2) (2 * c * t) t := by
      have h := (hasDerivAt_pow 2 t).const_mul c
      convert h using 1
      ring
    have hsub := (hT.sub_const (T₁ θ₀)).sub hsq
    convert hsub using 1
    · ext x; simp [g]
    · ring
  -- By MVT on the closed interval between 0 and φ, ∃ ξ between 0 and φ with g φ = g'(ξ) * φ
  have hmvt : ∃ ξ : ℝ, |ξ| ≤ |φ| ∧ g φ = (deriv T₁ (θ₀ + ξ) - 2 * c * ξ) * φ := by
    rcases lt_or_gt_of_ne hφne with hlt | hgt
    · have habs_le : ∀ t, φ ≤ t → t ≤ 0 → |t| ≤ |φ| := fun t h1 h2 => by
        rw [abs_of_nonpos h2, abs_of_neg hlt]; linarith
      have hcont : ContinuousOn g (Icc φ 0) := fun t ht =>
        (hg_deriv t (habs_le t ht.1 ht.2)).continuousAt.continuousWithinAt
      have hder : ∀ t ∈ Ioo φ 0, HasDerivAt g (deriv T₁ (θ₀ + t) - 2 * c * t) t := fun t ht =>
        hg_deriv t (habs_le t ht.1.le ht.2.le)
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t => deriv T₁ (θ₀ + t) - 2 * c * t) hlt hcont hder
      refine ⟨ξ, habs_le ξ hξ.1.le hξ.2.le, ?_⟩
      rw [hg0, zero_sub, zero_sub] at hslope
      have hne : -φ ≠ 0 := neg_ne_zero.mpr hφne
      have h1 := (eq_div_iff hne).mp hslope
      linarith
    · have habs_le : ∀ t, 0 ≤ t → t ≤ φ → |t| ≤ |φ| := fun t h1 h2 => by
        rw [abs_of_nonneg h1, abs_of_pos hgt]; exact h2
      have hcont : ContinuousOn g (Icc 0 φ) := fun t ht =>
        (hg_deriv t (habs_le t ht.1 ht.2)).continuousAt.continuousWithinAt
      have hder : ∀ t ∈ Ioo 0 φ, HasDerivAt g (deriv T₁ (θ₀ + t) - 2 * c * t) t := fun t ht =>
        hg_deriv t (habs_le t ht.1.le ht.2.le)
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t => deriv T₁ (θ₀ + t) - 2 * c * t) hgt hcont hder
      refine ⟨ξ, habs_le ξ hξ.1.le hξ.2.le, ?_⟩
      rw [hg0, sub_zero, sub_zero] at hslope
      have h1 := (eq_div_iff hφne).mp hslope
      linarith
  obtain ⟨ξ, hξ_le, hg_eq⟩ := hmvt
  have hξ_bound := hbound ξ (lt_of_le_of_lt hξ_le hφ2)
  rw [h0, sub_zero] at hξ_bound
  change |g φ| ≤ ε * |φ| ^ 2
  rw [hg_eq, abs_mul]
  calc |deriv T₁ (θ₀ + ξ) - 2 * c * ξ| * |φ|
      ≤ (ε * |ξ|) * |φ| := mul_le_mul_of_nonneg_right hξ_bound (abs_nonneg φ)
    _ ≤ (ε * |φ|) * |φ| := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_le hε.le) (abs_nonneg φ)
    _ = ε * |φ| ^ 2 := by ring

/-- **Little-o shortening theorem**: works under `T₁(θ₀ + φ) - T₁(θ₀) = c φ^m + o(|φ|^m)`
(`m ∈ {1, 2}, c ≠ 0`), requiring NO `C³` hypothesis on `T₁`!
Proves `m = 2`, `0 < c`, and isolation of `θ₀` in its fiber! -/
theorem shortening_little_o
    {M : Type*} [TopologicalSpace M]
    {γ : ℝ → ℝ → M} {y : ℝ → ℝ → ℝ} {T₁_fin : ℝ → Prop} {T₁ ℓ : ℝ → ℝ}
    {θ₀ : ℝ} (hfin : T₁_fin θ₀) (hcut : ℓ θ₀ = T₁ θ₀)
    (hJ : deriv (fun t => y t θ₀) (T₁ θ₀) ≠ 0)
    (nc : NormalCoordShorteningInput M γ y T₁_fin T₁ ℓ θ₀)
    (hT₁_open : IsOpen {θ | T₁_fin θ})
    (hy_cont : Continuous (fun φ => y (T₁ θ₀) (θ₀ + φ)))
    {m : ℕ} {c : ℝ} (hm : m = 1 ∨ m = 2) (hc : c ≠ 0)
    (hT_o : ∀ ε > 0, ∃ δ > 0, ∀ φ : ℝ, |φ| < δ →
      |T₁ (θ₀ + φ) - T₁ θ₀ - c * φ ^ m| ≤ ε * |φ| ^ m) :
    m = 2 ∧ 0 < c ∧
    ∃ δ > 0, ∀ φ, 0 < |φ| → |φ| < δ → γ (ℓ (θ₀ + φ)) (θ₀ + φ) ≠ γ (ℓ θ₀) θ₀ := by
  let J := deriv (fun t => y t θ₀) (T₁ θ₀)
  let s := T₁ θ₀
  have hJ2 : 0 < J ^ 2 := sq_pos_of_ne_zero hJ
  have hm_pos : 1 ≤ m := by rcases hm with rfl | rfl <;> omega
  -- Neighborhood where T₁_fin (θ₀ + φ) holds
  obtain ⟨δ_open, hδ_open, hopen⟩ := Metric.isOpen_iff.mp hT₁_open θ₀ hfin
  have hfin_near : ∀ φ, |φ| < δ_open → T₁_fin (θ₀ + φ) := fun φ hφ =>
    hopen (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]; exact hφ)
  -- Little-o expansion of y(s, θ₀ + φ) = -J * c * φ^m + o(|φ|^m)
  have hy_o : ∀ ε > 0, ∃ δ > 0, δ ≤ min nc.δ δ_open ∧ ∀ φ : ℝ, |φ| < δ →
      |y s (θ₀ + φ) + J * c * φ ^ m| ≤ ε * |φ| ^ m := by
    intro ε hε
    have hε1 : 0 < ε / (2 * |J|) := div_pos hε (by positivity)
    obtain ⟨δ₁, hδ₁, hb1⟩ := hT_o (min (|c|) (ε / (2 * |J|))) (lt_min (abs_pos.mpr hc) hε1)
    let C_sq : ℝ := nc.C_y * (2 * |c| + (2 * |c|) ^ 2)
    have hC_sq_nn : 0 ≤ C_sq := mul_nonneg nc.hC_y (by positivity)
    let δ₂ : ℝ := if C_sq = 0 then 1 else min 1 (ε / (2 * C_sq))
    have hδ₂ : 0 < δ₂ := by
      dsimp [δ₂]; split_ifs with h0
      · norm_num
      · exact lt_min zero_lt_one (div_pos hε (mul_pos (by norm_num)
          (lt_of_le_of_ne hC_sq_nn (Ne.symm h0))))
    refine ⟨min (min nc.δ δ_open) (min δ₁ δ₂),
      lt_min (lt_min nc.hδ hδ_open) (lt_min hδ₁ hδ₂), min_le_left _ _, fun φ hφ => ?_⟩
    have hφ_nc : |φ| < nc.δ := lt_of_lt_of_le hφ ((min_le_left _ _).trans (min_le_left _ _))
    have hφ_op : |φ| < δ_open := lt_of_lt_of_le hφ ((min_le_left _ _).trans (min_le_right _ _))
    have hφ_1 : |φ| < δ₁ := lt_of_lt_of_le hφ ((min_le_right _ _).trans (min_le_left _ _))
    have hφ_2 : |φ| < δ₂ := lt_of_lt_of_le hφ ((min_le_right _ _).trans (min_le_right _ _))
    have hT_err := hb1 φ hφ_1
    have hT_abs : |T₁ (θ₀ + φ) - s| ≤ 2 * |c| * |φ| ^ m := by
      have h1 : |T₁ (θ₀ + φ) - s - c * φ ^ m| ≤ |c| * |φ| ^ m :=
        hT_err.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg (abs_nonneg _) _))
      have h2 := abs_sub_abs_le_abs_sub (T₁ (θ₀ + φ) - s) (c * φ ^ m)
      rw [abs_mul, abs_pow] at h2
      linarith
    have hy_t := nc.hy_taylor φ hφ_nc (hfin_near φ hφ_op)
    have htri : |y s (θ₀ + φ) + J * c * φ ^ m| ≤
        |y s (θ₀ + φ) + J * (T₁ (θ₀ + φ) - s)| + |J| * |T₁ (θ₀ + φ) - s - c * φ ^ m| := by
      have heq : y s (θ₀ + φ) + J * c * φ ^ m =
          (y s (θ₀ + φ) + J * (T₁ (θ₀ + φ) - s)) - J * (T₁ (θ₀ + φ) - s - c * φ ^ m) := by ring
      rw [heq]
      calc |(y s (θ₀ + φ) + J * (T₁ (θ₀ + φ) - s)) - J * (T₁ (θ₀ + φ) - s - c * φ ^ m)|
          ≤ |y s (θ₀ + φ) + J * (T₁ (θ₀ + φ) - s)| + |J * (T₁ (θ₀ + φ) - s - c * φ ^ m)| :=
            abs_sub _ _
        _ = _ := by rw [abs_mul]
    have hterm1 : |y s (θ₀ + φ) + J * (T₁ (θ₀ + φ) - s)| ≤ (ε / 2) * |φ| ^ m := by
      have hsq : (T₁ (θ₀ + φ) - s) ^ 2 ≤ (2 * |c|) ^ 2 * |φ| ^ (2 * m) := by
        have h1 : |T₁ (θ₀ + φ) - s| ^ 2 ≤ (2 * |c| * |φ| ^ m) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hT_abs 2
        rw [sq_abs] at h1
        calc (T₁ (θ₀ + φ) - s) ^ 2 ≤ (2 * |c| * |φ| ^ m) ^ 2 := h1
          _ = (2 * |c|) ^ 2 * |φ| ^ (2 * m) := by rw [mul_pow, ← pow_mul]; ring
      have hpow_le : |φ| ^ (2 * m) ≤ |φ| * |φ| ^ m := by
        have hφ_le1 : |φ| ≤ 1 := by
          have : δ₂ ≤ 1 := by dsimp [δ₂]; split_ifs <;> [exact le_rfl; exact min_le_left _ _]
          linarith
        rcases hm with rfl | rfl
        · norm_num; ring_nf; exact le_rfl
        · have h1 : |φ| ^ 4 = |φ| * |φ| * |φ| ^ 2 := by ring
          rw [show 2 * 2 = 4 by norm_num, h1]
          have h2 : |φ| * |φ| ≤ |φ| * 1 := mul_le_mul_of_nonneg_left hφ_le1 (abs_nonneg _)
          nlinarith [pow_nonneg (abs_nonneg φ) 2]
      calc |y s (θ₀ + φ) + J * (T₁ (θ₀ + φ) - s)|
          ≤ nc.C_y * (|φ| * |T₁ (θ₀ + φ) - s| + (T₁ (θ₀ + φ) - s) ^ 2) := hy_t
        _ ≤ nc.C_y * (|φ| * (2 * |c| * |φ| ^ m) + (2 * |c|) ^ 2 * |φ| ^ (2 * m)) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left hT_abs (abs_nonneg _)) hsq) nc.hC_y
        _ ≤ nc.C_y * (|φ| * (2 * |c| * |φ| ^ m) + (2 * |c|) ^ 2 * (|φ| * |φ| ^ m)) :=
            mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _))) nc.hC_y
        _ = (C_sq * |φ|) * |φ| ^ m := by dsimp [C_sq]; ring
        _ ≤ (ε / 2) * |φ| ^ m := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (abs_nonneg _) _)
            by_cases hC0 : C_sq = 0
            · rw [hC0, zero_mul]; linarith
            · have hCpos : 0 < C_sq := lt_of_le_of_ne hC_sq_nn (Ne.symm hC0)
              have hδ2_le : δ₂ ≤ ε / (2 * C_sq) := by
                dsimp [δ₂]; rw [ite_eq_right_iff.mpr (fun h => (hC0 h).elim)]; exact min_le_right _ _
              have hle : |φ| ≤ ε / (2 * C_sq) := hφ_2.le.trans hδ2_le
              calc C_sq * |φ| ≤ C_sq * (ε / (2 * C_sq)) := mul_le_mul_of_nonneg_left hle hCpos.le
                _ = ε / 2 := by field_simp [hCpos.ne']
    have hterm2 : |J| * |T₁ (θ₀ + φ) - s - c * φ ^ m| ≤ (ε / 2) * |φ| ^ m := by
      have h1 : |T₁ (θ₀ + φ) - s - c * φ ^ m| ≤ (ε / (2 * |J|)) * |φ| ^ m :=
        hT_err.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg (abs_nonneg _) _))
      have hJabs : |J| ≠ 0 := (abs_pos.mpr hJ).ne'
      calc |J| * |T₁ (θ₀ + φ) - s - c * φ ^ m|
          ≤ |J| * ((ε / (2 * |J|)) * |φ| ^ m) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = (|J| / |J|) * ((ε / 2) * |φ| ^ m) := by ring
        _ = (ε / 2) * |φ| ^ m := by rw [div_self hJabs, one_mul]
    linarith
  -- Componentwise FTC for Z: for |φ| < nc.δ, Z φ · w = ∫ η in 0..φ, y(s, θ₀ + η) * (N η · w)
  have hZ_dot_int : ∀ (φ : ℝ) (w : Fin 2 → ℝ), |φ| < nc.δ →
      dotProduct (nc.Z φ) w = ∫ η in (0 : ℝ)..φ, y s (θ₀ + η) * dotProduct (nc.N η) w := by
    intro φ w hφ
    have hderiv : ∀ η ∈ uIcc (0 : ℝ) φ,
        HasDerivAt (fun x => dotProduct (nc.Z x) w) (y s (θ₀ + η) * dotProduct (nc.N η) w) η := by
      intro η hη
      have hη_abs : |η| < nc.δ := by
        rw [uIcc_eq_union] at hη
        rcases hη with ⟨h0, hle⟩ | ⟨hle, h0⟩
        · rw [abs_of_nonneg h0]; exact lt_of_le_of_lt hle (lt_of_le_of_lt (le_abs_self φ) hφ)
        · rw [abs_of_nonpos h0]; exact lt_of_le_of_lt (neg_le_neg hle) (lt_of_le_of_lt (neg_le_abs φ) hφ)
      have hZ' := nc.hZ_deriv η hη_abs
      have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt η hZ'
      have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt η hZ'
      have hsum := (h0.mul_const (w 0)).add (h1.mul_const (w 1))
      convert hsum using 1
      · ext x; simp [dotProduct, Fin.sum_univ_two]
      · simp [dotProduct, Fin.sum_univ_two, smul_eq_mul]; ring
    have hcont : ContinuousOn (fun η => y s (θ₀ + η) * dotProduct (nc.N η) w) (uIcc (0 : ℝ) φ) := by
      have hsub : uIcc (0 : ℝ) φ ⊆ Ioo (-nc.δ) nc.δ := fun η hη => by
        rw [mem_Ioo]
        rw [uIcc_eq_union] at hη
        rcases hη with ⟨h0, hle⟩ | ⟨hle, h0⟩
        · exact ⟨by linarith [nc.hδ], lt_of_le_of_lt hle (lt_of_le_of_lt (le_abs_self φ) hφ)⟩
        · exact ⟨by linarith [abs_lt.mp hφ], by linarith [nc.hδ]⟩
      have hN_dot_cont : ContinuousOn (fun η => dotProduct (nc.N η) w) (Ioo (-nc.δ) nc.δ) := by
        simp only [dotProduct, Fin.sum_univ_two]
        exact (((continuous_apply (0 : Fin 2)).comp_continuousOn nc.hN_cont).mul continuousOn_const).add
          (((continuous_apply (1 : Fin 2)).comp_continuousOn nc.hN_cont).mul continuousOn_const)
      exact (hy_cont.continuousOn.mono hsub).mul (hN_dot_cont.mono hsub)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    rw [nc.hZ_zero, zero_dotProduct, sub_zero] at hftc
    exact hftc.symm
  -- Estimate dotProduct (Z φ) (V φ) = -(J^2 c / ((m+1)(m+2))) φ^(m+2) + o(|φ|^(m+2))
  -- and dotProduct (Z φ) (Z φ) = O(|φ|^(2m+2))!
  let coeff : ℝ := J ^ 2 * c / (((m : ℝ) + 1) * ((m : ℝ) + 2))
  have hcoeff_ne : coeff ≠ 0 := by
    dsimp [coeff]
    have hden : ((m : ℝ) + 1) * ((m : ℝ) + 2) ≠ 0 := by positivity
    exact div_ne_zero (mul_ne_zero hJ2.ne' hc) hden
  -- Main inequality: for any ε > 0, eventually for small |φ|,
  -- |Z φ · V φ + coeff * φ^(m+2)| ≤ ε * |φ|^(m+2) AND C_dist * (Z φ · Z φ) ≤ ε * |φ|^(m+2)
  have hmain_bound : ∀ ε > 0, ∃ δ > 0, δ < nc.δ ∧ ∀ φ : ℝ, |φ| < δ →
      -(coeff * φ ^ (m + 2)) ≤ ε * |φ| ^ (m + 2) := by
    intro ε hε
    let ε_y : ℝ := ε / (3 * (|J| + 1))
    have hεy : 0 < ε_y := div_pos hε (by positivity)
    obtain ⟨δ_y, hδ_y, hδy_le, hy_b⟩ := hy_o (min (|J * c|) ε_y) (lt_min (abs_pos.mpr (mul_ne_zero hJ hc)) hεy)
    let M_y : ℝ := 2 * |J * c|
    let C_err : ℝ := M_y * nc.C_NV + 2 * nc.C_dist * (nc.C_N * M_y) ^ 2
    let δ_e : ℝ := if C_err = 0 then 1 else min 1 (ε / (3 * C_err))
    have hC_err_nn : 0 ≤ C_err := by
      dsimp [C_err, M_y]
      exact add_nonneg (mul_nonneg (by positivity) nc.hC_NV)
        (mul_nonneg (mul_nonneg (by norm_num) nc.hC_dist) (sq_nonneg _))
    have hδ_e : 0 < δ_e := by
      dsimp [δ_e]; split_ifs with h0
      · norm_num
      · exact lt_min zero_lt_one (div_pos hε (mul_pos (by norm_num) (lt_of_le_of_ne hC_err_nn (Ne.symm h0))))
    refine ⟨min (δ_y / 2) δ_e, lt_min (half_pos hδ_y) hδ_e,
      lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le (half_lt_self hδ_y) (hδy_le.trans (min_le_left _ _))),
      fun φ hφ => ?_⟩
    have hφ_y : |φ| < δ_y := lt_of_lt_of_le hφ ((min_le_left _ _).trans (half_lt_self hδ_y).le)
    have hφ_e : |φ| < δ_e := lt_of_lt_of_le hφ (min_le_right _ _)
    have hφ_nc : |φ| < nc.δ := lt_of_lt_of_le hφ_y (hδy_le.trans (min_le_left _ _))
    have hφ_le1 : |φ| ≤ 1 := by
      have : δ_e ≤ 1 := by dsimp [δ_e]; split_ifs <;> [exact le_rfl; exact min_le_left _ _]
      linarith
    -- Pointwise bound |y(s, θ₀ + η)| ≤ M_y * |η|^m for |η| ≤ |φ|
    have hy_abs : ∀ η, |η| ≤ |φ| → |y s (θ₀ + η)| ≤ M_y * |η| ^ m := by
      intro η hη
      have h1 := hy_b η (lt_of_le_of_lt hη hφ_y)
      have h2 : |y s (θ₀ + η) + J * c * η ^ m| ≤ |J * c| * |η| ^ m :=
        h1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg (abs_nonneg _) _))
      have h3 : |y s (θ₀ + η)| - |-(J * c * η ^ m)| ≤ |y s (θ₀ + η) - (-(J * c * η ^ m))| :=
        abs_sub_abs_le_abs_sub _ _
      rw [sub_neg_eq_add, abs_neg, abs_mul, abs_pow] at h3
      dsimp [M_y]; linarith
    -- Bound each coordinate of Z φ: |Z φ i| ≤ (nc.C_N * M_y) * |φ|^(m+1)
    have hZ_coord : ∀ i : Fin 2, |nc.Z φ i| ≤ (nc.C_N * M_y) * |φ| ^ (m + 1) := by
      intro i
      let ei : Fin 2 → ℝ := fun j => if j = i then 1 else 0
      have hZi : nc.Z φ i = dotProduct (nc.Z φ) ei := by
        fin_cases i <;> simp [dotProduct, ei]
      rw [hZi, hZ_dot_int φ ei hφ_nc]
      have hbound_int : ∀ η ∈ uIoc (0 : ℝ) φ,
          ‖y s (θ₀ + η) * dotProduct (nc.N η) ei‖ ≤ (nc.C_N * M_y) * |φ| ^ m := by
        intro η hη
        have hη_le : |η| ≤ |φ| := by
          rw [uIoc_eq_union] at hη
          rcases hη with ⟨h0, hle⟩ | ⟨hgt, h0⟩
          · rw [abs_of_pos h0]; exact hle.trans (le_abs_self φ)
          · rw [abs_of_nonpos h0]; exact (neg_le_neg hgt.le).trans (neg_le_abs φ)
        have hNi_le : |dotProduct (nc.N η) ei| ≤ nc.C_N := by
          have hsq : (nc.N η i) ^ 2 ≤ nc.C_N ^ 2 := by
            have hu := nc.hN_bound η (lt_of_le_of_lt hη_le hφ_nc)
            simp only [dotProduct, Fin.sum_univ_two] at hu
            fin_cases i
            · change (nc.N η 0) ^ 2 ≤ nc.C_N ^ 2; nlinarith [sq_nonneg (nc.N η 1)]
            · change (nc.N η 1) ^ 2 ≤ nc.C_N ^ 2; nlinarith [sq_nonneg (nc.N η 0)]
          have hdot : dotProduct (nc.N η) ei = nc.N η i := by
            fin_cases i <;> simp [dotProduct, ei]
          rw [hdot]
          have h1 : |nc.N η i| ^ 2 ≤ nc.C_N ^ 2 := by rw [sq_abs]; exact hsq
          exact (sq_le_sq₀ (abs_nonneg _) nc.hC_N.le).mp h1
        rw [Real.norm_eq_abs, abs_mul]
        calc |y s (θ₀ + η)| * |dotProduct (nc.N η) ei|
            ≤ (M_y * |η| ^ m) * nc.C_N :=
              mul_le_mul (hy_abs η hη_le) hNi_le (abs_nonneg _) (by dsimp [M_y]; positivity)
          _ = (nc.C_N * M_y) * |η| ^ m := by ring
          _ ≤ (nc.C_N * M_y) * |φ| ^ m :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hη_le m)
                (mul_nonneg nc.hC_N.le (by dsimp [M_y]; positivity))
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound_int
      rw [Real.norm_eq_abs, sub_zero] at hnorm
      calc |∫ η in (0 : ℝ)..φ, y s (θ₀ + η) * dotProduct (nc.N η) ei|
          ≤ (nc.C_N * M_y) * |φ| ^ m * |φ| := hnorm
        _ = (nc.C_N * M_y) * |φ| ^ (m + 1) := by rw [pow_succ]; ring
    have hZ_sq : dotProduct (nc.Z φ) (nc.Z φ) ≤ 2 * (nc.C_N * M_y) ^ 2 * |φ| ^ (2 * m + 2) := by
      simp only [dotProduct, Fin.sum_univ_two]
      have h0 : nc.Z φ 0 * nc.Z φ 0 ≤ ((nc.C_N * M_y) * |φ| ^ (m + 1)) ^ 2 := by
        rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hZ_coord 0) 2
      have h1 : nc.Z φ 1 * nc.Z φ 1 ≤ ((nc.C_N * M_y) * |φ| ^ (m + 1)) ^ 2 := by
        rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hZ_coord 1) 2
      have heq : ((nc.C_N * M_y) * |φ| ^ (m + 1)) ^ 2 = (nc.C_N * M_y) ^ 2 * |φ| ^ (2 * m + 2) := by
        rw [mul_pow, ← pow_mul]; congr 2; ring
      linarith
    -- Now compute the exact main integral ∫_0^φ (-J c η^m) * (J (φ - η)) dη = -coeff * φ^(m+2)
    have hmain_int : ∫ η in (0 : ℝ)..φ, (-(J * c * η ^ m)) * (J * (φ - η)) =
        -(coeff * φ ^ (m + 2)) := by
      have heq : (fun η : ℝ => (-(J * c * η ^ m)) * (J * (φ - η))) =
          fun η => (-(J ^ 2 * c * φ)) * η ^ m + (J ^ 2 * c) * η ^ (m + 1) := by
        ext η; rw [pow_succ]; ring
      rw [heq, intervalIntegral.integral_add
        ((continuous_pow m).intervalIntegrable _ _ |>.const_mul _)
        ((continuous_pow (m + 1)).intervalIntegrable _ _ |>.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_pow, integral_pow]
      simp only [zero_pow (Nat.succ_ne_zero _), sub_zero]
      dsimp [coeff]
      have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
      have hpow : φ ^ (m + 2) = φ * φ ^ (m + 1) := by rw [pow_succ]; ring
      push_cast
      rw [hpow]
      field_simp [h1, h2]
      ring
    -- Difference |Z φ · V φ - (-coeff * φ^(m+2))| ≤ ∫_0^φ |error|
    have hdiff_int : |dotProduct (nc.Z φ) (nc.V φ) - (-(coeff * φ ^ (m + 2)))| ≤
        (ε / 3 + M_y * nc.C_NV * |φ|) * |φ| ^ (m + 2) := by
      rw [hZ_dot_int φ (nc.V φ) hφ_nc, ← hmain_int, ← intervalIntegral.integral_sub]
      · have hpt : ∀ η ∈ uIoc (0 : ℝ) φ,
            ‖y s (θ₀ + η) * dotProduct (nc.N η) (nc.V φ) - (-(J * c * η ^ m)) * (J * (φ - η))‖ ≤
            (ε / 3 + M_y * nc.C_NV * |φ|) * |φ| ^ (m + 1) := by
          intro η hη
          have hη_le : |η| ≤ |φ| := by
            rw [uIoc_eq_union] at hη
            rcases hη with ⟨h0, hle⟩ | ⟨hgt, h0⟩
            · rw [abs_of_pos h0]; exact hle.trans (le_abs_self φ)
            · rw [abs_of_nonpos h0]; exact (neg_le_neg hgt.le).trans (neg_le_abs φ)
          have hφ_minus_η : |φ - η| ≤ |φ| := by
            rw [uIoc_eq_union] at hη
            rcases hη with ⟨h0, hle⟩ | ⟨hgt, h0⟩
            · rw [abs_of_nonneg (by linarith)]; exact (by linarith : φ - η ≤ φ).trans (le_abs_self φ)
            · rw [abs_of_nonpos (by linarith)]; exact (by linarith : -(φ - η) ≤ -φ).trans (neg_le_abs φ)
          have hnv := nc.hNV_approx φ η hφ_nc hη_le
          have hy_e := (hy_b η (lt_of_le_of_lt hη_le hφ_y)).trans
            (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg (abs_nonneg _) _))
          have hdecomp : y s (θ₀ + η) * dotProduct (nc.N η) (nc.V φ) - (-(J * c * η ^ m)) * (J * (φ - η)) =
              y s (θ₀ + η) * (dotProduct (nc.N η) (nc.V φ) - J * (φ - η)) +
              (y s (θ₀ + η) + J * c * η ^ m) * (J * (φ - η)) := by ring
          rw [Real.norm_eq_abs, hdecomp]
          calc |y s (θ₀ + η) * (dotProduct (nc.N η) (nc.V φ) - J * (φ - η)) +
                (y s (θ₀ + η) + J * c * η ^ m) * (J * (φ - η))|
              ≤ |y s (θ₀ + η)| * |dotProduct (nc.N η) (nc.V φ) - J * (φ - η)| +
                |y s (θ₀ + η) + J * c * η ^ m| * |J * (φ - η)| := by
                  calc _ ≤ |y s (θ₀ + η) * _| + |(y s (θ₀ + η) + J * c * η ^ m) * _| := abs_add_le _ _
                    _ = _ := by rw [abs_mul, abs_mul]
            _ ≤ (M_y * |φ| ^ m) * (nc.C_NV * φ ^ 2) +
                (ε_y * |φ| ^ m) * (|J| * |φ|) := by
                  have ha : |y s (θ₀ + η)| ≤ M_y * |φ| ^ m :=
                    (hy_abs η hη_le).trans (mul_le_mul_of_nonneg_left
                      (pow_le_pow_left₀ (abs_nonneg _) hη_le m) (by dsimp [M_y]; positivity))
                  have hb : |y s (θ₀ + η) + J * c * η ^ m| ≤ ε_y * |φ| ^ m :=
                    hy_e.trans (mul_le_mul_of_nonneg_left
                      (pow_le_pow_left₀ (abs_nonneg _) hη_le m) hεy.le)
                  have hc' : |J * (φ - η)| ≤ |J| * |φ| := by
                    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hφ_minus_η (abs_nonneg _)
                  exact add_le_add
                    (mul_le_mul ha hnv (abs_nonneg _) (by dsimp [M_y]; positivity))
                    (mul_le_mul hb hc' (abs_nonneg _) (by positivity))
            _ ≤ (ε / 3 + M_y * nc.C_NV * |φ|) * |φ| ^ (m + 1) := by
                  rw [← sq_abs φ, pow_succ |φ| m]
                  have hJ_le : ε_y * |J| ≤ ε / 3 := by
                    dsimp [ε_y]
                    have h1 : |J| ≤ |J| + 1 := by linarith
                    calc ε / (3 * (|J| + 1)) * |J| ≤ ε / (3 * (|J| + 1)) * (|J| + 1) :=
                          mul_le_mul_of_nonneg_left h1 (by positivity)
                      _ = ε / 3 := by field_simp [(by positivity : |J| + 1 ≠ 0)]
                  have hnn : 0 ≤ |φ| ^ m * |φ| := mul_nonneg (pow_nonneg (abs_nonneg _) _) (abs_nonneg _)
                  have hterm_a : M_y * |φ| ^ m * (nc.C_NV * |φ| ^ 2) =
                      (M_y * nc.C_NV * |φ|) * (|φ| ^ m * |φ|) := by ring
                  have hterm_b : ε_y * |φ| ^ m * (|J| * |φ|) = (ε_y * |J|) * (|φ| ^ m * |φ|) := by ring
                  rw [hterm_a, hterm_b]
                  nlinarith
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
        rw [Real.norm_eq_abs, sub_zero] at hnorm
        calc |∫ η in (0 : ℝ)..φ, _| ≤ (ε / 3 + M_y * nc.C_NV * |φ|) * |φ| ^ (m + 1) * |φ| := hnorm
          _ = (ε / 3 + M_y * nc.C_NV * |φ|) * |φ| ^ (m + 2) := by rw [pow_succ _ (m + 1)]; ring
      · have hsub : uIcc (0 : ℝ) φ ⊆ Ioo (-nc.δ) nc.δ := fun η hη => by
          rw [mem_Ioo]; rw [uIcc_eq_union] at hη
          rcases hη with ⟨h0, hle⟩ | ⟨hle, h0⟩
          · exact ⟨by linarith [nc.hδ], lt_of_le_of_lt hle (lt_of_le_of_lt (le_abs_self φ) hφ_nc)⟩
          · exact ⟨by linarith [abs_lt.mp hφ_nc], by linarith [nc.hδ]⟩
        have hN_dot_cont : ContinuousOn (fun η => dotProduct (nc.N η) (nc.V φ)) (Ioo (-nc.δ) nc.δ) := by
          simp only [dotProduct, Fin.sum_univ_two]
          exact (((continuous_apply (0 : Fin 2)).comp_continuousOn nc.hN_cont).mul continuousOn_const).add
            (((continuous_apply (1 : Fin 2)).comp_continuousOn nc.hN_cont).mul continuousOn_const)
        exact ((hy_cont.continuousOn.mono hsub).mul (hN_dot_cont.mono hsub)).intervalIntegrable
      · exact ((continuous_const.mul (continuous_pow m)).neg.mul
          (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _
    -- Combine with hdist_lower: Z φ · V φ ≤ C_dist * (Z φ · Z φ)
    have hdist := nc.hdist_lower hcut φ hφ_nc
    have hpow_comp : |φ| ^ (2 * m + 2) ≤ |φ| * |φ| ^ (m + 2) := by
      rcases hm with rfl | rfl
      · norm_num; rw [pow_succ']
      · have h1 : |φ| ^ 6 = |φ| * |φ| * |φ| ^ 4 := by ring
        rw [show 2 * 2 + 2 = 6 by norm_num, show 2 + 2 = 4 by norm_num, h1]
        have h2 : |φ| * |φ| ≤ |φ| * 1 := mul_le_mul_of_nonneg_left hφ_le1 (abs_nonneg _)
        nlinarith [pow_nonneg (abs_nonneg φ) 4]
    have hC_bound : C_err * |φ| ≤ ε / 3 := by
      by_cases hC0 : C_err = 0
      · rw [hC0, zero_mul]; linarith
      · have hCpos : 0 < C_err := lt_of_le_of_ne hC_err_nn (Ne.symm hC0)
        have hle : |φ| ≤ ε / (3 * C_err) := hφ_e.le.trans (by dsimp [δ_e]; rw [ite_eq_right_iff.mpr (fun h => (hC0 h).elim)]; exact min_le_right _ _)
        calc C_err * |φ| ≤ C_err * (ε / (3 * C_err)) := mul_le_mul_of_nonneg_left hle hCpos.le
          _ = ε / 3 := by field_simp [hCpos.ne']
    have hZ_dist_le : nc.C_dist * dotProduct (nc.Z φ) (nc.Z φ) ≤
        (2 * nc.C_dist * (nc.C_N * M_y) ^ 2 * |φ|) * |φ| ^ (m + 2) := by
      calc nc.C_dist * dotProduct (nc.Z φ) (nc.Z φ)
          ≤ nc.C_dist * (2 * (nc.C_N * M_y) ^ 2 * |φ| ^ (2 * m + 2)) :=
            mul_le_mul_of_nonneg_left hZ_sq nc.hC_dist
        _ ≤ nc.C_dist * (2 * (nc.C_N * M_y) ^ 2 * (|φ| * |φ| ^ (m + 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_comp (by positivity)) nc.hC_dist
        _ = (2 * nc.C_dist * (nc.C_N * M_y) ^ 2 * |φ|) * |φ| ^ (m + 2) := by ring
    have hlow : -(coeff * φ ^ (m + 2)) - (ε / 3 + M_y * nc.C_NV * |φ|) * |φ| ^ (m + 2) ≤
        dotProduct (nc.Z φ) (nc.V φ) := by
      linarith [(abs_le.mp hdiff_int).1]
    have hcomb : -(coeff * φ ^ (m + 2)) ≤ (ε / 3 + C_err * |φ|) * |φ| ^ (m + 2) := by
      dsimp [C_err]; linarith
    have hnn : 0 ≤ |φ| ^ (m + 2) := pow_nonneg (abs_nonneg _) _
    nlinarith
  -- Deduce m = 2 and 0 < c from hmain_bound
  have hm2 : m = 2 := by
    rcases hm with rfl | rfl
    · exfalso
      obtain ⟨δ, hδ, _, hb⟩ := hmain_bound (|coeff| / 2) (half_pos (abs_pos.mpr hcoeff_ne))
      rcases lt_or_gt_of_ne hcoeff_ne with hneg | hpos
      · let φ := δ / 2
        have hφ_pos : 0 < φ := half_pos hδ
        have h1 := hb φ (by rw [abs_of_pos hφ_pos]; dsimp [φ]; linarith)
        rw [abs_of_pos hφ_pos, abs_of_neg hneg] at h1
        have hpow : 0 < φ ^ (1 + 2) := pow_pos hφ_pos 3
        have hpos' : 0 < -(coeff * φ ^ (1 + 2)) := neg_pos.mpr (mul_neg_of_neg_of_pos hneg hpow)
        have h2 : -coeff / 2 * φ ^ (1 + 2) = -(coeff * φ ^ (1 + 2)) / 2 := by ring
        rw [h2] at h1
        generalize -(coeff * φ ^ (1 + 2)) = u at h1 hpos'
        linarith
      · let φ := -(δ / 2)
        have hφ_neg : φ < 0 := neg_neg_of_pos (half_pos hδ)
        have h1 := hb φ (by rw [abs_of_neg hφ_neg]; dsimp [φ]; linarith)
        rw [abs_of_neg hφ_neg, abs_of_pos hpos] at h1
        have hpow : φ ^ (1 + 2) = -((-φ) ^ 3) := by ring
        rw [hpow] at h1
        have hp3 : 0 < (-φ) ^ 3 := pow_pos (neg_pos.mpr hφ_neg) 3
        have hpos' : 0 < coeff * (-φ) ^ 3 := mul_pos hpos hp3
        have h2 : coeff / 2 * (-φ) ^ (1 + 2) = coeff * (-φ) ^ 3 / 2 := by ring
        have h3 : -(coeff * -(-φ) ^ 3) = coeff * (-φ) ^ 3 := by ring
        rw [h2, h3] at h1
        generalize coeff * (-φ) ^ 3 = u at h1 hpos'
        linarith
    · rfl
  have hc_pos : 0 < c := by
    by_contra hle
    push Not at hle
    have hcn : c < 0 := lt_of_le_of_ne hle hc
    have hcoeff_neg : coeff < 0 := by
      dsimp [coeff]; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hJ2 hcn) (by positivity)
    obtain ⟨δ, hδ, _, hb⟩ := hmain_bound ((-coeff) / 2) (half_pos (neg_pos.mpr hcoeff_neg))
    let φ := δ / 2
    have hφ_pos : 0 < φ := half_pos hδ
    have h1 := hb φ (by rw [abs_of_pos hφ_pos]; dsimp [φ]; linarith)
    rw [abs_of_pos hφ_pos] at h1
    have hpow : 0 < φ ^ (m + 2) := pow_pos hφ_pos _
    nlinarith
  -- Deduce fiber isolation from Z φ · N 0 ≠ 0 for small φ ≠ 0
  refine ⟨hm2, hc_pos, ?_⟩
  subst hm2
  obtain ⟨δ_y, hδ_y, hδy_le, hy_b⟩ := hy_o (|J * c| / 2) (half_pos (abs_pos.mpr (mul_ne_zero hJ hc)))
  have hN0_unit : dotProduct (nc.N 0) (nc.N 0) = 1 := nc.hN_unit_zero
  have hN_dot_cont : ContinuousAt (fun η => dotProduct (nc.N η) (nc.N 0)) 0 := by
    have h1 : ContinuousOn (fun η => dotProduct (nc.N η) (nc.N 0)) (Ioo (-nc.δ) nc.δ) := by
      simp only [dotProduct, Fin.sum_univ_two]
      exact (((continuous_apply (0 : Fin 2)).comp_continuousOn nc.hN_cont).mul continuousOn_const).add
        (((continuous_apply (1 : Fin 2)).comp_continuousOn nc.hN_cont).mul continuousOn_const)
    exact h1.continuousAt (Ioo_mem_nhds (neg_lt_zero.mpr nc.hδ) nc.hδ)
  have hN_ge : ∀ᶠ η in 𝓝 (0 : ℝ), (1 / 2 : ℝ) < dotProduct (nc.N η) (nc.N 0) :=
    hN_dot_cont.eventually (lt_mem_nhds (by change (1 / 2 : ℝ) < dotProduct (nc.N 0) (nc.N 0); rw [hN0_unit]; norm_num))
  rw [Metric.eventually_nhds_iff] at hN_ge
  obtain ⟨δ_N, hδ_N, hN_ball⟩ := hN_ge
  refine ⟨min δ_y δ_N, lt_min hδ_y hδ_N, fun φ hφ_pos hφ_lt heq => ?_⟩
  have hφ_nc : |φ| < nc.δ := lt_of_lt_of_le (lt_of_lt_of_le hφ_lt (min_le_left _ _))
    (hδy_le.trans (min_le_left _ _))
  have hZ0 : nc.Z φ = 0 := nc.hZ_inj_zero φ hφ_nc heq
  have hint0 : ∫ η in (0 : ℝ)..φ, y s (θ₀ + η) * dotProduct (nc.N η) (nc.N 0) = 0 := by
    rw [← hZ_dot_int φ (nc.N 0) hφ_nc, hZ0, zero_dotProduct]
  -- On (0, φ) or (φ, 0), integrand has strict constant sign -sgn(J * c) ≠ 0!
  have hsub : uIcc (0 : ℝ) φ ⊆ Ioo (-nc.δ) nc.δ := fun η hη => by
    rw [mem_Ioo]; rw [uIcc_eq_union] at hη
    rcases hη with ⟨h0, hle⟩ | ⟨hle, h0⟩
    · exact ⟨by linarith [nc.hδ], lt_of_le_of_lt hle (lt_of_le_of_lt (le_abs_self φ) hφ_nc)⟩
    · exact ⟨by linarith [abs_lt.mp hφ_nc], by linarith [nc.hδ]⟩
  have hcont_int : ContinuousOn (fun η => y s (θ₀ + η) * dotProduct (nc.N η) (nc.N 0)) (uIcc (0 : ℝ) φ) := by
    have hN_c : ContinuousOn (fun η => dotProduct (nc.N η) (nc.N 0)) (Ioo (-nc.δ) nc.δ) := by
      simp only [dotProduct, Fin.sum_univ_two]
      exact (((continuous_apply (0 : Fin 2)).comp_continuousOn nc.hN_cont).mul continuousOn_const).add
        (((continuous_apply (1 : Fin 2)).comp_continuousOn nc.hN_cont).mul continuousOn_const)
    exact (hy_cont.continuousOn.mono hsub).mul (hN_c.mono hsub)
  have hJc_ne : J * c ≠ 0 := mul_ne_zero hJ hc
  have hsign_pt : ∀ η, |η| < min δ_y δ_N → η ≠ 0 →
      0 < (-(if 0 < J * c then (1 : ℝ) else -1)) * (y s (θ₀ + η) * dotProduct (nc.N η) (nc.N 0)) := by
    intro η hη hη_ne
    have hNpos : 1 / 2 < dotProduct (nc.N η) (nc.N 0) :=
      hN_ball (by rw [Real.dist_eq, sub_zero]; exact lt_of_lt_of_le hη (min_le_right _ _))
    have hy_e := hy_b η (lt_of_lt_of_le hη (min_le_left _ _))
    have hsq : 0 < η ^ 2 := sq_pos_of_ne_zero hη_ne
    rw [sq_abs] at hy_e
    split_ifs with hpos
    · rw [abs_of_pos hpos] at hy_e
      have hyle : y s (θ₀ + η) ≤ -(J * c / 2) * η ^ 2 := by linarith [(abs_le.mp hy_e).2]
      have hyneg : y s (θ₀ + η) < 0 := by nlinarith
      nlinarith
    · push Not at hpos
      have hneg : J * c < 0 := lt_of_le_of_ne hpos hJc_ne
      rw [abs_of_neg hneg] at hy_e
      have hyge : (-(J * c) / 2) * η ^ 2 ≤ y s (θ₀ + η) := by linarith [(abs_le.mp hy_e).1]
      have hypos : 0 < y s (θ₀ + η) := by nlinarith
      nlinarith
  let sg : ℝ := -(if 0 < J * c then (1 : ℝ) else -1)
  have hφ_ne : φ ≠ 0 := abs_pos.mp hφ_pos
  rcases lt_or_gt_of_ne hφ_ne with hφ_neg | hφ_gt
  · have hpos_int : 0 < ∫ η in φ..(0 : ℝ), sg * (y s (θ₀ + η) * dotProduct (nc.N η) (nc.N 0)) := by
      refine intervalIntegral.integral_pos (neg_pos.mpr hφ_neg |> fun h => by linarith)
        (continuousOn_const.mul (by simpa [uIcc_of_ge hφ_neg.le] using hcont_int)) ?_ ?_
      · intro η hη
        by_cases h0 : η = 0
        · rw [h0, add_zero]; have h0b := hy_b 0 (by simpa using hδ_y); simp at h0b; rw [h0b]; simp
        · exact (hsign_pt η (lt_of_le_of_lt (by rw [abs_of_nonpos hη.2]; linarith [abs_of_neg hφ_neg, hη.1]) hφ_lt) h0).le
      · refine ⟨φ / 2, ⟨by linarith, by linarith⟩, hsign_pt (φ / 2) ?_ (by linarith)⟩
        rw [abs_of_neg (by linarith)]; linarith [abs_of_neg hφ_neg]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_symm, hint0, neg_zero, mul_zero] at hpos_int
    exact lt_irrefl 0 hpos_int
  · have hpos_int : 0 < ∫ η in (0 : ℝ)..φ, sg * (y s (θ₀ + η) * dotProduct (nc.N η) (nc.N 0)) := by
      refine intervalIntegral.integral_pos hφ_gt
        (continuousOn_const.mul (by simpa [uIcc_of_le hφ_gt.le] using hcont_int)) ?_ ?_
      · intro η hη
        by_cases h0 : η = 0
        · rw [h0, add_zero]; have h0b := hy_b 0 (by simpa using hδ_y); simp at h0b; rw [h0b]; simp
        · exact (hsign_pt η (lt_of_le_of_lt (by rw [abs_of_nonneg hη.1.le]; linarith [abs_of_pos hφ_gt, hη.2]) hφ_lt) h0).le
      · refine ⟨φ / 2, ⟨by linarith, by linarith⟩, hsign_pt (φ / 2) ?_ (by linarith)⟩
        rw [abs_of_pos (by linarith)]; linarith [abs_of_pos hφ_gt]
    rw [intervalIntegral.integral_const_mul, hint0, mul_zero] at hpos_int
    exact lt_irrefl 0 hpos_int

/-- Corollary: `cut.ℓ θ₀ = T₁ θ₀` forces a strict local minimum and fiber isolation,
using only `hT₁_diff` and `hT₁_nondeg` (via `shortening_little_o`). -/
theorem cut_eq_conj_forces_min_and_isol
    {M : Type*} [TopologicalSpace M]
    {γ : ℝ → ℝ → M} {y : ℝ → ℝ → ℝ} {T₁_fin : ℝ → Prop} {T₁ : ℝ → ℝ}
    (cut : CutLocusInputs M γ y T₁_fin T₁)
    (hT₁_open : IsOpen {θ | T₁_fin θ})
    (hT₁_nth : ∀ θ, T₁_fin θ → IsNthPositiveZero (fun s => y s θ) 1 (T₁ θ))
    (hT₁_diff : ∀ θ, T₁_fin θ → DifferentiableAt ℝ T₁ θ)
    (hT₁_nondeg : ∀ θ, T₁_fin θ → deriv T₁ θ = 0 →
      DifferentiableAt ℝ (deriv T₁) θ ∧ deriv (deriv T₁) θ ≠ 0)
    (hy_cont : Continuous (fun q : ℝ × ℝ => y q.1 q.2))
    {θ₀ : ℝ} (hfin : T₁_fin θ₀) (hcut : cut.ℓ θ₀ = T₁ θ₀) :
    deriv T₁ θ₀ = 0 ∧ 0 < deriv (deriv T₁) θ₀ ∧
    ∃ δ > 0, ∀ φ, 0 < |φ| → |φ| < δ →
      γ (cut.ℓ (θ₀ + φ)) (θ₀ + φ) ≠ γ (cut.ℓ θ₀) θ₀ := by
  have hJ : deriv (fun t => y t θ₀) (T₁ θ₀) ≠ 0 := (hT₁_nth θ₀ hfin).2.2.1.2.2
  have hy_c : Continuous (fun φ => y (T₁ θ₀) (θ₀ + φ)) :=
    hy_cont.comp (continuous_const.prodMk (continuous_const.add continuous_id))
  have nc := cut.normalChart θ₀ hfin hcut
  have hcrit : deriv T₁ θ₀ = 0 := by
    by_contra hne
    have ho := little_o_of_hasDerivAt (hT₁_diff θ₀ hfin).hasDerivAt
    have hres := shortening_little_o hfin hcut hJ nc hT₁_open hy_c (m := 1) (c := deriv T₁ θ₀)
      (Or.inl rfl) hne (by simpa [pow_one] using ho)
    omega
  obtain ⟨hd2, hne2⟩ := hT₁_nondeg θ₀ hfin hcrit
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp hT₁_open θ₀ hfin
  have hdiff_near : ∀ x, |x - θ₀| < δ₁ → DifferentiableAt ℝ T₁ x :=
    fun x hx => hT₁_diff x (hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hx))
  have h2_has : HasDerivAt (deriv T₁) (2 * (deriv (deriv T₁) θ₀ / 2)) θ₀ := by
    simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hd2.hasDerivAt
  have ho2 := little_o_sq_of_hasDerivAt_deriv hδ₁ hdiff_near hcrit h2_has
  have hres := shortening_little_o hfin hcut hJ nc hT₁_open hy_c
    (m := 2) (c := deriv (deriv T₁) θ₀ / 2) (Or.inr rfl) (div_ne_zero hne2 (by norm_num)) ho2
  exact ⟨hcrit, by linarith [hres.2.1], hres.2.2⟩

/-- **Full proof of Theorem 2 (`thm:six`)**. -/
theorem thm_six_proof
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
  have : T2Space (LiouvilleSphere D) := (liouvilleSphere_compact_t2 D).2
  have hconj := thm_six_conjugate_part hKpos hSix sys
  refine ⟨fun hnb => ?_, fun hb => ?_⟩
  · obtain ⟨hcusps, θ_a, θ_b, hθa, hθb, hab, hmin_two⟩ := hconj.1 hnb
    refine ⟨hcusps, ?_⟩
    -- Nondegeneracy at every critical point of T₁ (using 2π-periodicity to reduce into [0, 2π))
    have hnondeg : ∀ θ : ℝ, True → deriv (sys.T 1) θ = 0 →
        DifferentiableAt ℝ (deriv (sys.T 1)) θ ∧ deriv (deriv (sys.T 1)) θ ≠ 0 := by
      intro θ _ h0
      let k : ℤ := ⌊θ / (2 * Real.pi)⌋
      let θ' : ℝ := θ - k * (2 * Real.pi)
      have h2pi : 0 < 2 * Real.pi := by positivity
      have hθ'_mem : θ' ∈ Ico (0 : ℝ) (2 * Real.pi) := by
        have h1 : (k : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
        have h2 : θ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
        exact ⟨by dsimp [θ']; linarith [(le_div_iff₀ h2pi).mp h1],
               by dsimp [θ']; linarith [(div_lt_iff₀ h2pi).mp h2]⟩
      have hper_k : ∀ m : ℤ, ∀ x : ℝ, sys.T 1 (x + (m : ℝ) * (2 * Real.pi)) = sys.T 1 x := by
        intro m
        induction m using Int.induction_on with
        | zero => intro x; simp
        | succ n ih =>
          intro x
          have h1 : x + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
              (x + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
          rw [h1, sys.hT_per 1, ih]
        | pred n ih =>
          intro x
          have h1 : x + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
              x + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
          rw [← sys.hT_per 1 (x + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)), h1, ih]
      have hshift : (fun x => sys.T 1 (x + (k : ℝ) * (2 * Real.pi))) = sys.T 1 := funext (hper_k k)
      have hd_shift : ∀ x, deriv (sys.T 1) (x + (k : ℝ) * (2 * Real.pi)) = deriv (sys.T 1) x := by
        intro x
        have h1 : HasDerivAt (fun s => sys.T 1 (s + (k : ℝ) * (2 * Real.pi)))
            (deriv (sys.T 1) (x + (k : ℝ) * (2 * Real.pi))) x := by
          have ha : HasDerivAt (fun s => s + (k : ℝ) * (2 * Real.pi)) 1 x := by
            simpa using (hasDerivAt_id x).add_const ((k : ℝ) * (2 * Real.pi))
          have hcomp := (sys.hT_diff 1 le_rfl (x + (k : ℝ) * (2 * Real.pi))).hasDerivAt.comp x ha
          simpa [Function.comp_def, mul_one] using hcomp
        rw [hshift] at h1
        exact h1.unique (sys.hT_diff 1 le_rfl x).hasDerivAt
      have hθ'_0 : deriv (sys.T 1) θ' = 0 := by
        have := hd_shift θ'
        rw [show θ' + (k : ℝ) * (2 * Real.pi) = θ by dsimp [θ']; ring] at this
        linarith
      have hcusp' := (hcusps 1 le_rfl).2.2.2 θ' hθ'_mem hθ'_0
      have hd_fun : (fun x => deriv (sys.T 1) (x - (k : ℝ) * (2 * Real.pi))) = deriv (sys.T 1) := by
        ext x
        have := hd_shift (x - (k : ℝ) * (2 * Real.pi))
        simpa [sub_add_cancel] using this.symm
      have hd2 : HasDerivAt (deriv (sys.T 1)) (deriv (deriv (sys.T 1)) θ') θ := by
        have hs : HasDerivAt (fun s => s - (k : ℝ) * (2 * Real.pi)) 1 θ := by
          simpa using (hasDerivAt_id θ).sub_const ((k : ℝ) * (2 * Real.pi))
        have hcomp := hcusp'.2.1.hasDerivAt.comp θ hs
        have hcomp' : HasDerivAt (fun s => deriv (sys.T 1) (s - (k : ℝ) * (2 * Real.pi)))
            (deriv (deriv (sys.T 1)) θ') θ := by
          simpa [Function.comp_def, θ', mul_one] using hcomp
        rwa [hd_fun] at hcomp'
      exact ⟨hd2.differentiableAt, by rw [hd2.deriv]; exact hcusp'.2.2.1⟩
    have hisol : ∀ θ, ∃ δ > 0, ∀ φ, 0 < |φ| → |φ| < δ →
        sys.γ (cut.ℓ (θ + φ)) (θ + φ) ≠ sys.γ (cut.ℓ θ) θ := by
      intro θ
      by_cases hlt : cut.ℓ θ < sys.T 1 θ
      · obtain ⟨δ, hδ, h⟩ := cut.hnonconj_isolated θ (Or.inr hlt)
        exact ⟨δ, hδ, fun φ hpos hlt' => h (θ + φ) (by simpa using hlt') (by intro he; exact (abs_pos.mp hpos) (by linarith))⟩
      · have heq : cut.ℓ θ = sys.T 1 θ := le_antisymm (cut.hℓ_le_T₁ θ trivial) (not_lt.mp hlt)
        exact (cut_eq_conj_forces_min_and_isol cut isOpen_univ (fun φ _ => sys.hT_nth 1 le_rfl φ)
          (fun φ _ => sys.hT_diff 1 le_rfl φ) hnondeg sys.hy_cont trivial heq).2.2
    have honly : ∀ θ ∈ Ico (0 : ℝ) (2 * Real.pi), True → cut.ℓ θ = sys.T 1 θ → θ = θ_a ∨ θ = θ_b := by
      intro θ hθ _ heq
      have hmin := cut_eq_conj_forces_min_and_isol cut isOpen_univ (fun φ _ => sys.hT_nth 1 le_rfl φ)
        (fun φ _ => sys.hT_diff 1 le_rfl φ) hnondeg sys.hy_cont trivial heq
      exact hmin_two θ hθ hmin.1 hmin.2.1
    exact (single_cut_arc_of_two_minima cut sys.hγ_cont sys.hγ_per hisol hθa hθb hab honly).2.2.2.2
  · have hbr := hconj.2 hb
    refine ⟨fun n hn => (hbr n hn).2, ?_⟩
    obtain ⟨hconst_T, q, hq⟩ := hbr 1 le_rfl
    have hT0 : 0 < sys.T 1 0 := (sys.hT_nth 1 le_rfl 0).2.1
    have hall : ∀ θ, True ∧ sys.T 1 θ = sys.T 1 0 ∧ sys.γ (sys.T 1 0) θ = q := fun θ =>
      ⟨trivial, hconst_T θ 0, by rw [← hconst_T θ 0]; exact hq θ⟩
    exact ⟨q, (branch_cut_locus_singleton cut sys.hγ_per hT0 hall).2⟩

/-- **Full proof of Theorem 3 (`thm:arc`)**. -/
theorem thm_arc_proof
    {D : LiouvilleSphereData}
    (hSix : HasExactSixCriticalPoints D)
    (fam : LiouvilleGlobalCutSystem D)
    (p : LiouvilleSphere D) :
    IsClosedSubarcOfCoordCurve D (globalCutLocus D fam p) := by
  have : T2Space (LiouvilleSphere D) := (liouvilleSphere_compact_t2 D).2
  -- Step 1: Choose orientation D' (either D or D.swap) where K_u(u, 0) < 0 and K_v(0, v) > 0
  have hsix_ex := six_grid_points_exhaust_critical D hSix
  have hgerm := branch_germ_opposite_signs D
  have horient : ∃ D' : LiouvilleSphereData,
      (D' = D ∨ IsSwappedLiouville D D') ∧
      HasExactSixCriticalPoints D' ∧
      (∀ u ∈ Ioo (0 : ℝ) (D'.a / 2), deriv (fun u' => liouvilleCurvRaw D' u' 0) u < 0) ∧
      (∀ v ∈ Ioo (0 : ℝ) (D'.b / 2), 0 < deriv (fun v' => liouvilleCurvRaw D' 0 v') v) := by
    -- Sign of K_u(u, 0) on (0, a/2) matches sgn(liouvilleBranchLinearCoeff D),
    -- sign of K_v(0, v) on (0, b/2) is opposite!
    have hsign_of_L : ∀ (E : LiouvilleSphereData), HasExactSixCriticalPoints E →
        liouvilleBranchLinearCoeff E < 0 →
        (∀ u ∈ Ioo (0 : ℝ) (E.a / 2), deriv (fun u' => liouvilleCurvRaw E u' 0) u < 0) ∧
        (∀ v ∈ Ioo (0 : ℝ) (E.b / 2), 0 < deriv (fun v' => liouvilleCurvRaw E 0 v') v) := by
      intro E hSixE hLE
      have hEx := six_grid_points_exhaust_critical E hSixE
      have hEg := branch_germ_opposite_signs E
      constructor
      · -- Near u → 0⁺, (K(u,0) - K(0,0))/u² → L < 0, so K(u,0) < K(0,0) for small u > 0;
        -- if K_u(u, 0) > 0 everywhere on (0, a/2), K(u, 0) would be increasing, contradicting K(u, 0) < K(0, 0)!
        have hsmall : ∃ u₁ ∈ Ioo (0 : ℝ) (E.a / 2), deriv (fun u' => liouvilleCurvRaw E u' 0) u₁ < 0 := by
          have hev := ((hEg.2.2.2.2.2.1.mono_left (nhdsWithin_mono 0 fun _ hx => ne_of_gt hx)).eventually (gt_mem_nhds hLE)).and (Ioo_mem_nhdsGT (half_pos E.ha))
          obtain ⟨u₂, hu2_lt, hu2_ioo⟩ := hev.exists
          have hu2_sq : 0 < u₂ ^ 2 := sq_pos_of_ne_zero hu2_ioo.1.ne'
          have hK_lt : liouvilleCurvRaw E u₂ 0 < liouvilleBranchCurv E := by
            have := (div_lt_iff₀ hu2_sq).mp hu2_lt
            linarith
          have hev2 := ((hEg.2.2.2.1.mono_left (nhdsWithin_mono 0 fun _ hx => ne_of_gt hx)).eventually (lt_mem_nhds hK_lt)).and (Ioo_mem_nhdsGT hu2_ioo.1)
          obtain ⟨u₀, hu0_gt, hu0_ioo⟩ := hev2.exists
          -- By MVT on [u₀, u₂], ∃ u₁ ∈ (u₀, u₂) with K_u(u₁, 0) = (K(u₂,0) - K(u₀,0))/(u₂ - u₀) < 0!
          have hdiff : ∀ u ∈ Icc u₀ u₂, DifferentiableAt ℝ (fun u' => liouvilleCurvRaw E u' 0) u := by
            intro u hu
            have hXpos : 0 < E.X u := E.hX_pos u (fun k hk => by
              have h1 : 0 < u := lt_of_lt_of_le hu0_ioo.1 hu.1
              have h2 : u < E.a / 2 := lt_of_le_of_lt hu.2 hu2_ioo.2
              have hk0 : (0 : ℤ) < k := by
                by_contra hle; push Not at hle
                have : (k : ℝ) * E.a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hle) E.ha.le
                linarith
              have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
              nlinarith [E.ha])
            have hden : E.X u - E.Y 0 ≠ 0 := by rw [E.hY_zero, sub_zero]; exact hXpos.ne'
            unfold liouvilleCurvRaw
            have hX0 := (E.hX_anal u (mem_univ u)).differentiableAt
            have hX1 := (E.hX_anal.deriv u (mem_univ u)).differentiableAt
            have hX2 := (E.hX_anal.deriv.deriv u (mem_univ u)).differentiableAt
            exact (((hX1.pow 2).add (differentiableAt_const _)).div
              ((differentiableAt_const _).mul ((hX0.sub (differentiableAt_const _)).pow 3))
              (mul_ne_zero (by norm_num) (pow_ne_zero 3 hden))).sub
              ((hX2.sub (differentiableAt_const _)).div
                ((differentiableAt_const _).mul ((hX0.sub (differentiableAt_const _)).pow 2))
                (mul_ne_zero (by norm_num) (pow_ne_zero 2 hden)))
          obtain ⟨u₁, hu1, hslope⟩ := exists_deriv_eq_slope (fun u' => liouvilleCurvRaw E u' 0)
            hu0_ioo.2 (fun u hu => (hdiff u hu).continuousAt.continuousWithinAt)
            (fun u hu => (hdiff u ⟨hu.1.le, hu.2.le⟩).differentiableWithinAt)
          refine ⟨u₁, ⟨hu0_ioo.1.trans hu1.1, hu1.2.trans hu2_ioo.2⟩, ?_⟩
          rw [hslope]
          exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hu0_ioo.2)
        obtain ⟨u₁, hu1, hu1_neg⟩ := hsmall
        intro u hu
        by_contra hge
        push Not at hge
        have hpos : 0 < deriv (fun u' => liouvilleCurvRaw E u' 0) u :=
          lt_of_le_of_ne hge (Ne.symm (hEx.2.1 u hu))
        have hcont : ContinuousOn (fun u' => deriv (fun s => liouvilleCurvRaw E s 0) u') (Ioo (0 : ℝ) (E.a / 2)) := by
          intro x hx
          have hXpos : 0 < E.X x := E.hX_pos x (fun k hk => by
            have hk0 : (0 : ℤ) < k := by
              by_contra hle; push Not at hle
              have : (k : ℝ) * E.a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hle) E.ha.le
              linarith [hx.1]
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
            nlinarith [E.ha, hx.2])
          have hden : E.X x - E.Y 0 ≠ 0 := by rw [E.hY_zero, sub_zero]; exact hXpos.ne'
          have hanal : AnalyticAt ℝ (fun u' => liouvilleCurvRaw E u' 0) x := by
            unfold liouvilleCurvRaw
            have hX0 := E.hX_anal x (mem_univ x)
            have hX1 := E.hX_anal.deriv x (mem_univ x)
            have hX2 := E.hX_anal.deriv.deriv x (mem_univ x)
            exact (((hX1.pow 2).add analyticAt_const).div
              (analyticAt_const.mul ((hX0.sub analyticAt_const).pow 3))
              (mul_ne_zero (by norm_num) (pow_ne_zero 3 hden))).sub
              ((hX2.sub analyticAt_const).div
                (analyticAt_const.mul ((hX0.sub analyticAt_const).pow 2))
                (mul_ne_zero (by norm_num) (pow_ne_zero 2 hden)))
          exact hanal.deriv.continuousAt.continuousWithinAt
        rcases le_or_gt u₁ u with hle | hgt
        · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hle
            (hcont.mono fun x hx => ⟨lt_of_lt_of_le hu1.1 hx.1, lt_of_le_of_lt hx.2 hu.2⟩) ⟨hu1_neg.le, hpos.le⟩
          exact hEx.2.1 c ⟨lt_of_lt_of_le hu1.1 hc.1, lt_of_le_of_lt hc.2 hu.2⟩ hc0
        · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hgt.le
            (hcont.mono fun x hx => ⟨lt_of_lt_of_le hu.1 hx.1, lt_of_le_of_lt hx.2 hu1.2⟩) ⟨hu1_neg.le, hpos.le⟩
          exact hEx.2.1 c ⟨lt_of_lt_of_le hu.1 hc.1, lt_of_le_of_lt hc.2 hu1.2⟩ hc0
      · -- Symmetrically for v ∈ (0, b/2): (K(0,v) - K(0,0))/v² → -L > 0 ⇒ K_v(0, v) > 0!
        have hsmall : ∃ v₁ ∈ Ioo (0 : ℝ) (E.b / 2), 0 < deriv (fun v' => liouvilleCurvRaw E 0 v') v₁ := by
          have hev := ((hEg.2.2.2.2.2.2.mono_left (nhdsWithin_mono 0 fun _ hx => ne_of_gt hx)).eventually (lt_mem_nhds (neg_pos.mpr hLE))).and (Ioo_mem_nhdsGT (half_pos E.hb))
          obtain ⟨v₂, hv2_gt, hv2_ioo⟩ := hev.exists
          have hv2_sq : 0 < v₂ ^ 2 := sq_pos_of_ne_zero hv2_ioo.1.ne'
          have hK_gt : liouvilleBranchCurv E < liouvilleCurvRaw E 0 v₂ := by
            have := (div_pos_iff_of_pos_right hv2_sq).mp hv2_gt
            linarith
          have hev2 := ((hEg.2.2.2.2.1.mono_left (nhdsWithin_mono 0 fun _ hx => ne_of_gt hx)).eventually (gt_mem_nhds hK_gt)).and (Ioo_mem_nhdsGT hv2_ioo.1)
          obtain ⟨v₀, hv0_lt, hv0_ioo⟩ := hev2.exists
          have hdiff : ∀ v ∈ Icc v₀ v₂, DifferentiableAt ℝ (fun v' => liouvilleCurvRaw E 0 v') v := by
            intro v hv
            have hYneg : E.Y v < 0 := E.hY_neg v (fun k hk => by
              have h1 : 0 < v := lt_of_lt_of_le hv0_ioo.1 hv.1
              have h2 : v < E.b / 2 := lt_of_le_of_lt hv.2 hv2_ioo.2
              have hk0 : (0 : ℤ) < k := by
                by_contra hle; push Not at hle
                have : (k : ℝ) * E.b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hle) E.hb.le
                linarith
              have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
              nlinarith [E.hb])
            have hden : E.X 0 - E.Y v ≠ 0 := by rw [E.hX_zero, zero_sub]; exact (neg_pos.mpr hYneg).ne'
            unfold liouvilleCurvRaw
            have hY0 := (E.hY_anal v (mem_univ v)).differentiableAt
            have hY1 := (E.hY_anal.deriv v (mem_univ v)).differentiableAt
            have hY2 := (E.hY_anal.deriv.deriv v (mem_univ v)).differentiableAt
            exact (((differentiableAt_const _).add (hY1.pow 2)).div
              ((differentiableAt_const _).mul (((differentiableAt_const _).sub hY0).pow 3))
              (mul_ne_zero (by norm_num) (pow_ne_zero 3 hden))).sub
              (((differentiableAt_const _).sub hY2).div
                ((differentiableAt_const _).mul (((differentiableAt_const _).sub hY0).pow 2))
                (mul_ne_zero (by norm_num) (pow_ne_zero 2 hden)))
          obtain ⟨v₁, hv1, hslope⟩ := exists_deriv_eq_slope (fun v' => liouvilleCurvRaw E 0 v')
            hv0_ioo.2 (fun v hv => (hdiff v hv).continuousAt.continuousWithinAt)
            (fun v hv => (hdiff v ⟨hv.1.le, hv.2.le⟩).differentiableWithinAt)
          refine ⟨v₁, ⟨hv0_ioo.1.trans hv1.1, hv1.2.trans hv2_ioo.2⟩, ?_⟩
          rw [hslope]
          exact div_pos (by linarith) (sub_pos.mpr hv0_ioo.2)
        obtain ⟨v₁, hv1, hv1_pos⟩ := hsmall
        intro v hv
        by_contra hle
        push Not at hle
        have hneg : deriv (fun v' => liouvilleCurvRaw E 0 v') v < 0 :=
          lt_of_le_of_ne hle (hEx.2.2.1 v hv)
        have hcont : ContinuousOn (fun v' => deriv (fun s => liouvilleCurvRaw E 0 s) v') (Ioo (0 : ℝ) (E.b / 2)) := by
          intro x hx
          have hYneg : E.Y x < 0 := E.hY_neg x (fun k hk => by
            have hk0 : (0 : ℤ) < k := by
              by_contra hle'; push Not at hle'
              have : (k : ℝ) * E.b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hle') E.hb.le
              linarith [hx.1]
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
            nlinarith [E.hb, hx.2])
          have hden : E.X 0 - E.Y x ≠ 0 := by rw [E.hX_zero, zero_sub]; exact (neg_pos.mpr hYneg).ne'
          have hanal : AnalyticAt ℝ (fun v' => liouvilleCurvRaw E 0 v') x := by
            unfold liouvilleCurvRaw
            have hY0 := E.hY_anal x (mem_univ x)
            have hY1 := E.hY_anal.deriv x (mem_univ x)
            have hY2 := E.hY_anal.deriv.deriv x (mem_univ x)
            exact ((analyticAt_const.add (hY1.pow 2)).div
              (analyticAt_const.mul ((analyticAt_const.sub hY0).pow 3))
              (mul_ne_zero (by norm_num) (pow_ne_zero 3 hden))).sub
              ((analyticAt_const.sub hY2).div
                (analyticAt_const.mul ((analyticAt_const.sub hY0).pow 2))
                (mul_ne_zero (by norm_num) (pow_ne_zero 2 hden)))
          exact hanal.deriv.continuousAt.continuousWithinAt
        rcases le_or_gt v₁ v with hle' | hgt'
        · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hle'
            (hcont.mono fun x hx => ⟨lt_of_lt_of_le hv1.1 hx.1, lt_of_le_of_lt hx.2 hv.2⟩) ⟨hneg.le, hv1_pos.le⟩
          exact hEx.2.2.1 c ⟨lt_of_lt_of_le hv1.1 hc.1, lt_of_le_of_lt hc.2 hv.2⟩ hc0
        · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hgt'.le
            (hcont.mono fun x hx => ⟨lt_of_lt_of_le hv.1 hx.1, lt_of_le_of_lt hx.2 hv1.2⟩) ⟨hneg.le, hv1_pos.le⟩
          exact hEx.2.2.1 c ⟨lt_of_lt_of_le hv.1 hc.1, lt_of_le_of_lt hc.2 hv1.2⟩ hc0
    rcases lt_or_gt_of_ne hsix_ex.1 with hLneg | hLpos
    · obtain ⟨h1, h2⟩ := hsign_of_L D hSix hLneg
      exact ⟨D, Or.inl rfl, hSix, h1, h2⟩
    · obtain ⟨D', hswap, hSix', hL'⟩ := liouvilleData_swap_exists D
      have hSixD' := hSix' hSix
      obtain ⟨h1, h2⟩ := hsign_of_L D' hSixD' (by linarith)
      exact ⟨D', Or.inr hswap, hSixD', h1, h2⟩
  obtain ⟨D', hor_D', hSix', hKu0', hKv0'⟩ := horient
  obtain ⟨hr_mono, _, _⟩ := prop_turn_monotone_r D' hSix' hKu0' hKv0'
  -- Step 2: Helper showing any generic source (u, v) in D' (with v ∉ D'.b ℤ) has its cut locus
  -- in {q | ∃ u', liouvilleProj D' (u', D'.b - v) = q}!
  have hgen_contain : ∀ (u₁ v₁ : ℝ),
      0 < -D'.Y v₁ → -D'.Y v₁ < -D'.Y (D'.b / 2) →
      0 < D'.X u₁ → (∀ u : ℝ, D'.X u = D'.X u₁ → deriv D'.X u ≠ 0) →
      (∀ n : ℤ, v₁ ≠ n * D'.b) →
      (D' = D → fam.cutLocus (liouvilleProj D (u₁, v₁)) ⊆
        {q | ∃ u : ℝ, liouvilleProj D (u, D.b - v₁) = q}) ∧
      (IsSwappedLiouville D D' → fam.cutLocus (liouvilleProj D (v₁, u₁)) ⊆
        {q | ∃ v : ℝ, liouvilleProj D (D.a - v₁, v) = q}) := by
    intro u₁ v₁ hr1 hr2 hx1 hxreg hv_ne
    -- Shift/reflect (u₁, v₁) to equivalent (u₂, v₂) with 0 < v₂ < D'.b
    have hex_shift : ∃ (s : ℤ) (m : ℤ), (s = 1 ∨ s = -1) ∧
        0 < (s : ℝ) * v₁ + 2 * (m : ℝ) * D'.b ∧ (s : ℝ) * v₁ + 2 * (m : ℝ) * D'.b < D'.b := by
      let m0 : ℤ := ⌊v₁ / (2 * D'.b)⌋
      have h2b : 0 < 2 * D'.b := by linarith [D'.hb]
      let r0 : ℝ := v₁ - 2 * (m0 : ℝ) * D'.b
      have hr0_ge : 0 ≤ r0 := by
        have := Int.floor_le (v₁ / (2 * D'.b))
        dsimp [r0]; linarith [(le_div_iff₀ h2b).mp this]
      have hr0_lt : r0 < 2 * D'.b := by
        have := Int.lt_floor_add_one (v₁ / (2 * D'.b))
        dsimp [r0]; linarith [(div_lt_iff₀ h2b).mp this]
      have hr0_ne0 : r0 ≠ 0 := fun h => hv_ne (2 * m0) (by dsimp [r0] at h; push_cast; linarith)
      have hr0_neb : r0 ≠ D'.b := fun h => hv_ne (2 * m0 + 1) (by dsimp [r0] at h; push_cast; linarith)
      rcases lt_or_gt_of_ne hr0_neb with hlt | hgt
      · exact ⟨1, -m0, Or.inl rfl, by push_cast; dsimp [r0] at *; linarith [lt_of_le_of_ne hr0_ge (Ne.symm hr0_ne0)],
          by push_cast; dsimp [r0] at *; linarith⟩
      · exact ⟨-1, m0 + 1, Or.inr rfl, by push_cast; dsimp [r0] at *; linarith,
          by push_cast; dsimp [r0] at *; linarith⟩
    obtain ⟨s, m, hs, hv2_pos, hv2_lt⟩ := hex_shift
    let u₂ : ℝ := (s : ℝ) * u₁
    let v₂ : ℝ := (s : ℝ) * v₁ + 2 * (m : ℝ) * D'.b
    have hX2 : D'.X u₂ = D'.X u₁ := by
      rcases hs with rfl | rfl
      · simp [u₂]
      · simp [u₂, D'.hX_even]
    have hY2 : D'.Y v₂ = D'.Y v₁ :=
      ((liouville_even_periodic_derivs D').1 (u₁, v₁) (u₂, v₂) ⟨s, 0, m, hs, by simp [u₂], rfl⟩).2.symm
    obtain ⟨sys, cut, hloc, hmatch_eq, hmatch_sw⟩ := fam.genericSystem D' hor_D' hr_mono hKu0'
      u₂ v₂ (by rw [hY2]; exact hr1) (by rw [hY2]; exact hr2)
      (by rw [hX2]; exact hx1) (by rw [hX2]; exact hxreg) hv2_pos hv2_lt
    -- By prop_turn_for_oriented, every finite critical point of T₁ is nondegenerate, and local minima have F = Y v₂
    have hpt := prop_turn_for_oriented hSix' hKu0' hKv0'
      (by rw [hY2]; exact hr1) (by rw [hY2]; exact hr2)
      (by rw [hX2]; exact hx1) (by rw [hX2]; exact hxreg) sys
    have : T2Space (LiouvilleSphere D') := (liouvilleSphere_compact_t2 D').2
    -- Show F(θ) = Y v₂ in [0, 2π) iff θ = 0 ∨ θ = π
    have hF_eq_z0 : ∀ θ ∈ Ico (0 : ℝ) (2 * Real.pi),
        liouvilleMixedF D' sys θ = D'.Y v₂ → θ = 0 ∨ θ = Real.pi := by
      intro θ hθ hFeq
      have hinit := sys.hinit θ
      have hd_pos : 0 < D'.X u₂ - D'.Y v₂ := by linarith [hX2, hY2]
      have hF_val : liouvilleMixedF D' sys θ =
          D'.X u₂ - (D'.X u₂ - D'.Y v₂) * (Real.cos θ) ^ 2 := by
        dsimp [liouvilleMixedF]
        rw [hinit.1, hinit.2.2.1, mul_pow, Real.sq_sqrt hd_pos.le]
      rw [hF_val] at hFeq
      have hsin2 : (D'.X u₂ - D'.Y v₂) * (Real.sin θ) ^ 2 = 0 := by
        have hcs := Real.cos_sq_add_sin_sq θ
        nlinarith
      have hsin0 : Real.sin θ = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp hsin2).resolve_left hd_pos.ne')
      rw [Real.sin_eq_zero_iff] at hsin0
      obtain ⟨k, hk⟩ := hsin0
      have hk0 : (0 : ℤ) ≤ k := by
        by_contra hlt'; push Not at hlt'
        have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt'
        nlinarith [hθ.1, Real.pi_pos]
      have hk2 : k < 2 := by
        by_contra hge'; push Not at hge'
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge'
        nlinarith [hθ.2, Real.pi_pos]
      have hcases : k = 0 ∨ k = 1 := by omega
      rcases hcases with rfl | rfl
      · left; simpa using hk.symm
      · right; simpa using hk.symm
    -- Isolation & at most 2 minimizing conjugate directions (0 and π)
    have hisol : ∀ θ, ∃ δ > 0, ∀ φ, 0 < |φ| → |φ| < δ →
        sys.γ (cut.ℓ (θ + φ)) (θ + φ) ≠ sys.γ (cut.ℓ θ) θ := by
      intro θ
      by_cases hconj : sys.T₁_fin θ ∧ cut.ℓ θ = sys.T₁ θ
      · exact (cut_eq_conj_forces_min_and_isol cut sys.hT₁_open sys.hT₁_nth sys.hT₁_diff
          hpt.1 sys.hy_cont hconj.1 hconj.2).2.2
      · have hnc : ¬ sys.T₁_fin θ ∨ cut.ℓ θ < sys.T₁ θ := by
          by_cases hf : sys.T₁_fin θ
          · right; exact lt_of_le_of_ne (cut.hℓ_le_T₁ θ hf) (fun heq => hconj ⟨hf, heq⟩)
          · exact Or.inl hf
        obtain ⟨δ, hδ, h⟩ := cut.hnonconj_isolated θ hnc
        exact ⟨δ, hδ, fun φ hpos hlt' => h (θ + φ) (by simpa using hlt') (by intro he; exact (abs_pos.mp hpos) (by linarith))⟩
    have honly : ∀ θ ∈ Ico (0 : ℝ) (2 * Real.pi),
        sys.T₁_fin θ → cut.ℓ θ = sys.T₁ θ → θ = 0 ∨ θ = Real.pi := by
      intro θ hθ hfin hcut
      have hmin := cut_eq_conj_forces_min_and_isol cut sys.hT₁_open sys.hT₁_nth sys.hT₁_diff
        hpt.1 sys.hy_cont hfin hcut
      -- Strict local min from deriv = 0 and deriv² > 0
      obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp sys.hT₁_open θ hfin
      have hdiff_near : ∀ x, |x - θ| < δ₁ → DifferentiableAt ℝ sys.T₁ x :=
        fun x hx => sys.hT₁_diff x (hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hx))
      have hd2_has : HasDerivAt (deriv sys.T₁) (2 * (deriv (deriv sys.T₁) θ / 2)) θ := by
        simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using (hpt.1 θ hfin hmin.1).1.hasDerivAt
      obtain ⟨δ₂, hδ₂, ho2⟩ := little_o_sq_of_hasDerivAt_deriv hδ₁ hdiff_near hmin.1 hd2_has
        (deriv (deriv sys.T₁) θ / 4) (by linarith [hmin.2.1])
      have hloc_min : IsLocalMin sys.T₁ θ := by
        rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff]
        refine ⟨δ₂, hδ₂, fun x hx => ?_⟩
        have h1 := ho2 (x - θ) (by simpa [Real.dist_eq] using hx)
        rw [add_sub_cancel] at h1
        have h2 := (abs_le.mp h1).1
        rw [sq_abs] at h2
        nlinarith [sq_nonneg (x - θ), hmin.2.1]
      exact hF_eq_z0 θ hθ (hpt.2 θ hfin hloc_min)
    have harc := single_cut_arc_of_two_minima cut sys.hγ_cont sys.hγ_per hisol
      ⟨le_rfl, by positivity⟩ ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩ Real.pi_pos honly
    -- θ₀ = 0 is a minimizing conjugate direction with F(0) = Y v₂ and T₁''(0) > 0!
    have h0_min := cut_eq_conj_forces_min_and_isol cut sys.hT₁_open sys.hT₁_nth sys.hT₁_diff
      hpt.1 sys.hy_cont harc.1.1 harc.1.2
    have hF0 : liouvilleMixedF D' sys 0 = D'.Y v₂ := by
      have hinit := sys.hinit 0
      have hd_pos : 0 < D'.X u₂ - D'.Y v₂ := by linarith [hX2, hY2]
      dsimp [liouvilleMixedF]
      rw [hinit.1, hinit.2.2.1, Real.cos_zero, mul_one, Real.sq_sqrt hd_pos.le]
      ring
    obtain ⟨loc⟩ := hloc 0 harc.1.1 harc.1.2 hF0 h0_min.2.1
    have hsub_cut : cutLocusOf cut ⊆ {q | ∃ u : ℝ, liouvilleProj D' (u, D'.b - v₂) = q} :=
      generic_cut_arc_on_coord_line harc.1.1 h0_min.2.1 loc
    -- Show {q | ∃ u, liouvilleProj D' (u, D'.b - v₂) = q} = {q | ∃ u, liouvilleProj D' (u, D'.b - v₁) = q}
    have hcurve_eq : ∀ u : ℝ, ∃ u' : ℝ, liouvilleProj D' (u, D'.b - v₂) = liouvilleProj D' (u', D'.b - v₁) := by
      intro u
      rcases hs with rfl | rfl
      · refine ⟨u, Quot.sound ⟨1, 0, m, Or.inl rfl, by simp, ?_⟩⟩
        dsimp [v₂]; push_cast; ring
      · refine ⟨-u, Quot.sound ⟨-1, 0, 1 - m, Or.inr rfl, by simp, ?_⟩⟩
        dsimp [v₂]; push_cast; ring
    have hproj_same : liouvilleProj D' (u₂, v₂) = liouvilleProj D' (u₁, v₁) :=
      (Quot.sound ⟨s, 0, m, hs, by simp [u₂], rfl⟩).symm
    refine ⟨fun hEq => ?_, fun hSw => ?_⟩
    · subst hEq
      rw [← hproj_same]
      intro q hq
      obtain ⟨u, v, hquv, hmem⟩ := (hmatch_eq rfl q).mp hq
      obtain ⟨u', hu'⟩ := hsub_cut hmem
      obtain ⟨u'', hu''⟩ := hcurve_eq u'
      refine ⟨u'', ?_⟩
      rw [← hquv, ← hu', hu'']
    · have hproj_D : liouvilleProj D (v₂, u₂) = liouvilleProj D (v₁, u₁) :=
        (Quot.sound ⟨s, m, 0, hs, by dsimp [v₂]; rw [hSw.2.1], by simp [u₂]⟩).symm
      rw [← hproj_D]
      intro q hq
      obtain ⟨u, v, hquv, hmem⟩ := (hmatch_sw hSw q).mp hq
      obtain ⟨u', hu'⟩ := hsub_cut hmem
      obtain ⟨u'', hu''⟩ := hcurve_eq u'
      have hrel' : liouvilleRel D'.a D'.b (u, v) (u'', D'.b - v₁) :=
        ((liouvilleRel_equiv D'.a D'.b).quot_mk_eq_iff _ _).mp (hu'.symm.trans hu'')
      obtain ⟨s', m', n', hs', hu_eq, hv_eq⟩ := hrel'
      have hrelD : liouvilleRel D.a D.b (v, u) (D.a - v₁, u'') :=
        ⟨s', n', m', hs', by rw [← hSw.2.1]; exact hv_eq, by rw [← hSw.1]; exact hu_eq⟩
      refine ⟨u'', ?_⟩
      rw [← hquv]
      exact (Quot.sound hrelD).symm
  -- Step 3: Lift arbitrary p, approximate by dense generic sources, and pass to limit via localTriv!
  obtain ⟨⟨u₀, v₀⟩, hp_lift⟩ := Quot.exists_rep p
  obtain ⟨U, γ_loc, ℓ_loc, hU_open, hpU, hγ_loc_cont, hℓ_loc_cont, hℓ_per, hγ_per, hcut_eq⟩ :=
    fam.localTriv p
  have hcut_img : fam.cutLocus p = (fun θ => γ_loc p (ℓ_loc p θ) θ) '' Icc (0 : ℝ) (2 * Real.pi) := by
    rw [hcut_eq p hpU]
    ext q
    constructor
    · rintro ⟨θ, rfl⟩
      let k : ℤ := ⌊θ / (2 * Real.pi)⌋
      let θ' : ℝ := θ - (k : ℝ) * (2 * Real.pi)
      have h2pi : 0 < 2 * Real.pi := by positivity
      have hθ'_mem : θ' ∈ Icc (0 : ℝ) (2 * Real.pi) :=
        ⟨by dsimp [θ']; linarith [(le_div_iff₀ h2pi).mp (Int.floor_le (θ / (2 * Real.pi)))],
         by dsimp [θ']; linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))]⟩
      have hper : ∀ m : ℤ, ∀ x, γ_loc p (ℓ_loc p (x + (m : ℝ) * (2 * Real.pi))) (x + (m : ℝ) * (2 * Real.pi)) =
          γ_loc p (ℓ_loc p x) x := by
        intro m; induction m using Int.induction_on with
        | zero => intro x; simp
        | succ n ih =>
          intro x
          have h1 : x + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
              (x + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
          rw [h1, hℓ_per p hpU, hγ_per p hpU, ih]
        | pred n ih =>
          intro x
          have h1 : x + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
              x + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
          rw [← hγ_per p hpU _ (x + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)),
            ← hℓ_per p hpU (x + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)), h1, ih]
      refine ⟨θ', hθ'_mem, ?_⟩
      have h1 := hper k θ'
      rw [show θ' + (k : ℝ) * (2 * Real.pi) = θ by dsimp [θ']; ring] at h1
      exact h1.symm
    · rintro ⟨θ, _, rfl⟩; exact ⟨θ, rfl⟩
  have hθ_cont : Continuous (fun θ => γ_loc p (ℓ_loc p θ) θ) := by
    have hℓ_p : Continuous (fun θ => ℓ_loc p θ) :=
      hℓ_loc_cont.comp_continuous (continuous_const.prodMk continuous_id) (fun θ => ⟨hpU, mem_univ θ⟩)
    exact hγ_loc_cont.comp_continuous (continuous_const.prodMk (hℓ_p.prodMk continuous_id))
      (fun θ => ⟨hpU, mem_univ _⟩)
  have hcomp : IsCompact (fam.cutLocus p) := by
    rw [hcut_img]; exact isCompact_Icc.image hθ_cont
  have hconn : IsConnected (fam.cutLocus p) := by
    rw [hcut_img]; exact (isConnected_Icc (by positivity)).image _ hθ_cont.continuousOn
  have hsub_coord : ∃ S : Set (LiouvilleSphere D), IsCoordCurve D S ∧ fam.cutLocus p ⊆ S := by
    rcases hor_D' with hD'_eq | hSw
    · have hr_mono_D : ∀ v ∈ Ioo (0 : ℝ) (D.b / 2), 0 < deriv (fun s => -D.Y s) v := by
        rwa [hD'_eq] at hr_mono
      obtain ⟨u_seq, v_seq, hu_lim, hv_lim, hgen⟩ := dense_generic_sources D hr_mono_D u₀ v₀
      refine ⟨{q | ∃ u : ℝ, liouvilleProj D (u, D.b - v₀) = q}, Or.inr ⟨D.b - v₀, rfl⟩, fun q hq => ?_⟩
      rw [hcut_eq p hpU] at hq
      obtain ⟨θ, rfl⟩ := hq
      let p_seq : ℕ → LiouvilleSphere D := fun k => liouvilleProj D (u_seq k, v_seq k)
      have hp_lim : Tendsto p_seq atTop (𝓝 p) := by
        rw [← hp_lift]
        exact (continuous_quot_mk.tendsto (u₀, v₀)).comp (hu_lim.prodMk_nhds hv_lim)
      have hev_U : ∀ᶠ k in atTop, p_seq k ∈ U := hp_lim.eventually (hU_open.mem_nhds hpU)
      have hq_lim : Tendsto (fun k => γ_loc (p_seq k) (ℓ_loc (p_seq k) θ) θ) atTop
          (𝓝 (γ_loc p (ℓ_loc p θ) θ)) := by
        have hℓ_lim : Tendsto (fun k => ℓ_loc (p_seq k) θ) atTop (𝓝 (ℓ_loc p θ)) :=
          (hℓ_loc_cont.continuousAt ((hU_open.prod isOpen_univ).mem_nhds ⟨hpU, mem_univ θ⟩)).tendsto.comp
            (hp_lim.prodMk_nhds tendsto_const_nhds)
        exact (hγ_loc_cont.continuousAt ((hU_open.prod isOpen_univ).mem_nhds ⟨hpU, mem_univ _⟩)).tendsto.comp
          (hp_lim.prodMk_nhds (hℓ_lim.prodMk_nhds tendsto_const_nhds))
      have hα_ex : ∀ k, p_seq k ∈ U → ∃ α ∈ Icc (0 : ℝ) (2 * D.a),
          γ_loc (p_seq k) (ℓ_loc (p_seq k) θ) θ = liouvilleProj D (α, D.b - v_seq k) := by
        intro k hkU
        have hg := hgen k
        have hg' : 0 < -D'.Y (v_seq k) ∧ -D'.Y (v_seq k) < -D'.Y (D'.b / 2) ∧
            0 < D'.X (u_seq k) ∧ (∀ u : ℝ, D'.X u = D'.X (u_seq k) → deriv D'.X u ≠ 0) ∧
            (∀ n : ℤ, v_seq k ≠ n * D'.b) := by rwa [hD'_eq]
        have hsub_k := (hgen_contain (u_seq k) (v_seq k) hg'.1 hg'.2.1 hg'.2.2.1 hg'.2.2.2.1 hg'.2.2.2.2).1 hD'_eq
        have hmem_k : γ_loc (p_seq k) (ℓ_loc (p_seq k) θ) θ ∈ fam.cutLocus (p_seq k) := by
          rw [hcut_eq (p_seq k) hkU]; exact ⟨θ, rfl⟩
        obtain ⟨u, hu⟩ := hsub_k hmem_k
        let m : ℤ := ⌊u / (2 * D.a)⌋
        have h2a : 0 < 2 * D.a := by linarith [D.ha]
        refine ⟨u - 2 * (m : ℝ) * D.a,
          ⟨by linarith [(le_div_iff₀ h2a).mp (Int.floor_le (u / (2 * D.a)))],
           by linarith [(div_lt_iff₀ h2a).mp (Int.lt_floor_add_one (u / (2 * D.a)))]⟩, ?_⟩
        rw [← hu]
        exact Quot.sound ⟨1, -m, 0, Or.inl rfl, by push_cast; ring, by simp⟩
      obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hev_U
      choose α hα_mem hα_eq using fun k : ℕ => hα_ex (k + K₀) (hK₀ (k + K₀) (Nat.le_add_left _ _))
      obtain ⟨α_lim, _, φ, hφ_mono, hα_tend⟩ := isCompact_Icc.tendsto_subseq hα_mem
      have hlim1 : Tendsto (fun k => γ_loc (p_seq (φ k + K₀)) (ℓ_loc (p_seq (φ k + K₀)) θ) θ) atTop
          (𝓝 (γ_loc p (ℓ_loc p θ) θ)) :=
        hq_lim.comp ((tendsto_add_atTop_nat K₀).comp hφ_mono.tendsto_atTop)
      have hlim2 : Tendsto (fun k => liouvilleProj D (α (φ k), D.b - v_seq (φ k + K₀))) atTop
          (𝓝 (liouvilleProj D (α_lim, D.b - v₀))) :=
        (continuous_quot_mk.tendsto (α_lim, D.b - v₀)).comp
          (hα_tend.prodMk_nhds (tendsto_const_nhds.sub
            (hv_lim.comp ((tendsto_add_atTop_nat K₀).comp hφ_mono.tendsto_atTop))))
      have hlim1' : Tendsto (fun k => liouvilleProj D (α (φ k), D.b - v_seq (φ k + K₀))) atTop
          (𝓝 (γ_loc p (ℓ_loc p θ) θ)) := by
        simpa only [← hα_eq] using hlim1
      exact ⟨α_lim, (tendsto_nhds_unique hlim1' hlim2).symm⟩
    · obtain ⟨u_seq, v_seq, hu_lim, hv_lim, hgen⟩ := dense_generic_sources D' hr_mono v₀ u₀
      refine ⟨{q | ∃ v : ℝ, liouvilleProj D (D.a - u₀, v) = q}, Or.inl ⟨D.a - u₀, rfl⟩, fun q hq => ?_⟩
      rw [hcut_eq p hpU] at hq
      obtain ⟨θ, rfl⟩ := hq
      let p_seq : ℕ → LiouvilleSphere D := fun k => liouvilleProj D (v_seq k, u_seq k)
      have hp_lim : Tendsto p_seq atTop (𝓝 p) := by
        rw [← hp_lift]
        exact (continuous_quot_mk.tendsto (u₀, v₀)).comp (hv_lim.prodMk_nhds hu_lim)
      have hev_U : ∀ᶠ k in atTop, p_seq k ∈ U := hp_lim.eventually (hU_open.mem_nhds hpU)
      have hq_lim : Tendsto (fun k => γ_loc (p_seq k) (ℓ_loc (p_seq k) θ) θ) atTop
          (𝓝 (γ_loc p (ℓ_loc p θ) θ)) := by
        have hℓ_lim : Tendsto (fun k => ℓ_loc (p_seq k) θ) atTop (𝓝 (ℓ_loc p θ)) :=
          (hℓ_loc_cont.continuousAt ((hU_open.prod isOpen_univ).mem_nhds ⟨hpU, mem_univ θ⟩)).tendsto.comp
            (hp_lim.prodMk_nhds tendsto_const_nhds)
        exact (hγ_loc_cont.continuousAt ((hU_open.prod isOpen_univ).mem_nhds ⟨hpU, mem_univ _⟩)).tendsto.comp
          (hp_lim.prodMk_nhds (hℓ_lim.prodMk_nhds tendsto_const_nhds))
      have hα_ex : ∀ k, p_seq k ∈ U → ∃ α ∈ Icc (0 : ℝ) (2 * D.b),
          γ_loc (p_seq k) (ℓ_loc (p_seq k) θ) θ = liouvilleProj D (D.a - v_seq k, α) := by
        intro k hkU
        have hg := hgen k
        have hsub_k := (hgen_contain (u_seq k) (v_seq k) hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2).2 hSw
        have hmem_k : γ_loc (p_seq k) (ℓ_loc (p_seq k) θ) θ ∈ fam.cutLocus (p_seq k) := by
          rw [hcut_eq (p_seq k) hkU]; exact ⟨θ, rfl⟩
        obtain ⟨v, hv⟩ := hsub_k hmem_k
        let m : ℤ := ⌊v / (2 * D.b)⌋
        have h2b : 0 < 2 * D.b := by linarith [D.hb]
        refine ⟨v - 2 * (m : ℝ) * D.b,
          ⟨by linarith [(le_div_iff₀ h2b).mp (Int.floor_le (v / (2 * D.b)))],
           by linarith [(div_lt_iff₀ h2b).mp (Int.lt_floor_add_one (v / (2 * D.b)))]⟩, ?_⟩
        rw [← hv]
        exact Quot.sound ⟨1, 0, -m, Or.inl rfl, by simp, by push_cast; ring⟩
      obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hev_U
      choose α hα_mem hα_eq using fun k : ℕ => hα_ex (k + K₀) (hK₀ (k + K₀) (Nat.le_add_left _ _))
      obtain ⟨α_lim, _, φ, hφ_mono, hα_tend⟩ := isCompact_Icc.tendsto_subseq hα_mem
      have hlim1 : Tendsto (fun k => γ_loc (p_seq (φ k + K₀)) (ℓ_loc (p_seq (φ k + K₀)) θ) θ) atTop
          (𝓝 (γ_loc p (ℓ_loc p θ) θ)) :=
        hq_lim.comp ((tendsto_add_atTop_nat K₀).comp hφ_mono.tendsto_atTop)
      have hlim2 : Tendsto (fun k => liouvilleProj D (D.a - v_seq (φ k + K₀), α (φ k))) atTop
          (𝓝 (liouvilleProj D (D.a - u₀, α_lim))) :=
        (continuous_quot_mk.tendsto (D.a - u₀, α_lim)).comp
          ((tendsto_const_nhds.sub
            (hv_lim.comp ((tendsto_add_atTop_nat K₀).comp hφ_mono.tendsto_atTop))).prodMk_nhds hα_tend)
      have hlim1' : Tendsto (fun k => liouvilleProj D (D.a - v_seq (φ k + K₀), α (φ k))) atTop
          (𝓝 (γ_loc p (ℓ_loc p θ) θ)) := by
        simpa only [← hα_eq] using hlim1
      exact ⟨α_lim, (tendsto_nhds_unique hlim1' hlim2).symm⟩
  obtain ⟨S, hS, hsub⟩ := hsub_coord
  exact closed_subarc_of_coord_curve D hS hsub hcomp hconn
    (fun v' hv' hSv => by rw [hSv]; exact fam.hcut_ne_embedded_v p v' hv')
    (fun u' hu' hSu => by rw [hSu]; exact fam.hcut_ne_embedded_u p u' hu')

end CausticsLiouville
