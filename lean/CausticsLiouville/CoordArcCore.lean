-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CausticsLiouville.Defs
public import CausticsLiouville.LiouvilleSigns
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.Order.IntermediateValue

@[expose] public noncomputable section

open Set MeasureTheory Filter Topology

namespace CausticsLiouville

/-!
# Section 4.5 (Core): Equal-Time Half-Period Identity, Two-Moment Strict Convexity,
Real-Analytic Continuation, Density of Generic Sources, and Closed Subarc Classification
-/

private lemma periodic_add_int_mul {f : ℝ → ℝ} {T : ℝ}
    (hper : ∀ x, f (x + T) = f x) (k : ℤ) (x : ℝ) :
    f (x + (k : ℝ) * T) = f x := by
  refine Int.induction_on k ?_ ?_ ?_
  · simp
  · intro n ih
    push_cast at ih ⊢
    rw [show x + ((n : ℝ) + 1) * T = (x + (n : ℝ) * T) + T by ring, hper, ih]
  · intro n ih
    push_cast at ih ⊢
    have h1 := hper (x + (-(n : ℝ) - 1) * T)
    rw [show x + (-(n : ℝ) - 1) * T + T = x + -(n : ℝ) * T by ring] at h1
    exact h1.symm.trans ih

private lemma liouville_Y_symm (D : LiouvilleSphereData) (v : ℝ) :
    D.Y (D.b - v) = D.Y v := by
  have h1 : D.Y (D.b - v) = D.Y (v - D.b) := by
    rw [show D.b - v = -(v - D.b) by ring, D.hY_even]
  have h2 : D.Y ((v - D.b) + D.b) = D.Y (v - D.b) := D.hY_per (v - D.b)
  have h3 : (v - D.b) + D.b = v := by ring
  rw [h3] at h2
  exact h1.trans h2.symm

private lemma liouville_deriv_Y_symm (D : LiouvilleSphereData) (v : ℝ) :
    deriv D.Y (D.b - v) = -(deriv D.Y v) := by
  have hd1 : HasDerivAt D.Y (deriv D.Y (D.b - v)) (D.b - v) :=
    (D.hY_anal (D.b - v) (mem_univ _)).differentiableAt.hasDerivAt
  have hd2 : HasDerivAt (fun x : ℝ => D.b - x) (-1) v :=
    ((hasDerivAt_const v D.b).sub (hasDerivAt_id v)).congr_deriv (by ring)
  have hcomp : HasDerivAt (fun x => D.Y (D.b - x)) (deriv D.Y (D.b - v) * (-1)) v :=
    hd1.comp v hd2
  have hfun : (fun x => D.Y (D.b - x)) = D.Y := funext (liouville_Y_symm D)
  rw [hfun] at hcomp
  linarith [hcomp.deriv]

private lemma hasDerivAt_eq_zero_of_isLocalMax {f : ℝ → ℝ} {d c : ℝ}
    (hd : HasDerivAt f d c) (hmax : ∀ᶠ x in 𝓝 c, f x ≤ f c) :
    d = 0 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have htend := hasDerivAt_iff_tendsto.mp hd
    have h1 : ∀ᶠ x in 𝓝 c, dist (‖x - c‖⁻¹ * ‖f x - f c - (x - c) • d‖) 0 < (-d) / 2 :=
      Metric.tendsto_nhds.mp htend ((-d) / 2) (by linarith)
    rcases Metric.eventually_nhds_iff.mp (h1.and hmax) with ⟨δ, hδ, hball⟩
    let x := c - δ / 2
    have hδ2 : 0 < δ / 2 := by linarith
    have hx_dist : dist x c < δ := by
      rw [Real.dist_eq, show x - c = -(δ / 2) by simp only [x]; ring,
          abs_neg, abs_of_pos hδ2]
      linarith
    rcases hball hx_dist with ⟨happrox, hle⟩
    rw [Real.dist_eq, sub_zero, show x - c = -(δ / 2) by simp only [x]; ring,
        Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_neg, abs_of_pos hδ2,
        abs_of_nonneg (by positivity)] at happrox
    have h2 : |f x - f c - -(δ / 2) * d| < (δ / 2) * ((-d) / 2) := by
      have := (inv_mul_lt_iff₀ hδ2).mp happrox
      linarith
    rw [abs_lt] at h2
    nlinarith
  · have htend := hasDerivAt_iff_tendsto.mp hd
    have h1 : ∀ᶠ x in 𝓝 c, dist (‖x - c‖⁻¹ * ‖f x - f c - (x - c) • d‖) 0 < d / 2 :=
      Metric.tendsto_nhds.mp htend (d / 2) (by linarith)
    rcases Metric.eventually_nhds_iff.mp (h1.and hmax) with ⟨δ, hδ, hball⟩
    let x := c + δ / 2
    have hδ2 : 0 < δ / 2 := by linarith
    have hx_dist : dist x c < δ := by
      rw [Real.dist_eq, show x - c = δ / 2 by simp only [x]; ring,
          abs_of_pos hδ2]
      linarith
    rcases hball hx_dist with ⟨happrox, hle⟩
    rw [Real.dist_eq, sub_zero, show x - c = δ / 2 by simp only [x]; ring,
        Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_of_pos hδ2,
        abs_of_nonneg (by positivity)] at happrox
    have h2 : |f x - f c - (δ / 2) * d| < (δ / 2) * (d / 2) := by
      have := (inv_mul_lt_iff₀ hδ2).mp happrox
      linarith
    rw [abs_lt] at h2
    nlinarith

private lemma exists_deriv_eq_slope_Icc {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf_diff : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x) :
    ∃ c ∈ Ioo a b, deriv f c = (f b - f a) / (b - a) := by
  let m := (f b - f a) / (b - a)
  let g : ℝ → ℝ := fun x => f x - m * (x - a)
  have hg_deriv : ∀ x ∈ Icc a b, HasDerivAt g (deriv f x - m) x := by
    intro x hx
    have h1 : HasDerivAt f (deriv f x) x := (hf_diff x hx).hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => m * (t - a)) m x := by
      have hsub : HasDerivAt (fun t : ℝ => t - a) 1 x := (hasDerivAt_id x).sub_const a
      simpa only [mul_one] using hsub.const_mul m
    exact h1.sub h2
  have hg_cont : ContinuousOn g (Icc a b) := fun x hx =>
    (hg_deriv x hx).differentiableAt.continuousAt.continuousWithinAt
  have hga_eq_gb : g a = g b := by
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    simp only [g, m, sub_self, mul_zero, sub_zero]
    rw [div_mul_cancel₀ _ hba]
    ring
  have hne : (Icc a b).Nonempty := ⟨a, le_rfl, hab.le⟩
  have himg_comp : IsCompact (g '' Icc a b) := isCompact_Icc.image_of_continuousOn hg_cont
  have himg_ne : (g '' Icc a b).Nonempty := hne.image g
  have hmax_mem : sSup (g '' Icc a b) ∈ g '' Icc a b :=
    himg_comp.isClosed.csSup_mem himg_ne himg_comp.bddAbove
  have hmin_mem : sInf (g '' Icc a b) ∈ g '' Icc a b :=
    himg_comp.isClosed.csInf_mem himg_ne himg_comp.bddBelow
  rcases hmax_mem with ⟨c_max, hc_max_mem, hc_max_eq⟩
  rcases hmin_mem with ⟨c_min, hc_min_mem, hc_min_eq⟩
  have hmax_ge : ∀ x ∈ Icc a b, g x ≤ g c_max := fun x hx => by
    rw [hc_max_eq]
    exact le_csSup himg_comp.bddAbove ⟨x, hx, rfl⟩
  have hmin_le : ∀ x ∈ Icc a b, g c_min ≤ g x := fun x hx => by
    rw [hc_min_eq]
    exact csInf_le himg_comp.bddBelow ⟨x, hx, rfl⟩
  by_cases hhi : g a < g c_max
  · have hc_ne_a : c_max ≠ a := by rintro rfl; linarith
    have hc_ne_b : c_max ≠ b := by rintro rfl; linarith
    have hc_Ioo : c_max ∈ Ioo a b :=
      ⟨lt_of_le_of_ne hc_max_mem.1 (Ne.symm hc_ne_a), lt_of_le_of_ne hc_max_mem.2 hc_ne_b⟩
    have hloc : ∀ᶠ x in 𝓝 c_max, g x ≤ g c_max :=
      Filter.mem_of_superset (Ioo_mem_nhds hc_Ioo.1 hc_Ioo.2) fun x hx =>
        hmax_ge x ⟨hx.1.le, hx.2.le⟩
    have hd0 := hasDerivAt_eq_zero_of_isLocalMax (hg_deriv c_max hc_max_mem) hloc
    exact ⟨c_max, hc_Ioo, by dsimp only [m] at hd0; linarith⟩
  · by_cases hlo : g c_min < g a
    · have hc_ne_a : c_min ≠ a := by rintro rfl; linarith
      have hc_ne_b : c_min ≠ b := by rintro rfl; linarith
      have hc_Ioo : c_min ∈ Ioo a b :=
        ⟨lt_of_le_of_ne hc_min_mem.1 (Ne.symm hc_ne_a), lt_of_le_of_ne hc_min_mem.2 hc_ne_b⟩
      have hloc : ∀ᶠ x in 𝓝 c_min, (-g x) ≤ (-g c_min) :=
        Filter.mem_of_superset (Ioo_mem_nhds hc_Ioo.1 hc_Ioo.2) fun x hx =>
          neg_le_neg (hmin_le x ⟨hx.1.le, hx.2.le⟩)
      have hd0 := hasDerivAt_eq_zero_of_isLocalMax (hg_deriv c_min hc_min_mem).neg hloc
      exact ⟨c_min, hc_Ioo, by dsimp only [m] at hd0; linarith⟩
    · push_neg at hhi hlo
      let c := (a + b) / 2
      have hc_Ioo : c ∈ Ioo a b := ⟨by dsimp only [c]; linarith, by dsimp only [c]; linarith⟩
      have hc_Icc : c ∈ Icc a b := ⟨hc_Ioo.1.le, hc_Ioo.2.le⟩
      have hgc_eq : g c = g a :=
        le_antisymm ((hmax_ge c hc_Icc).trans hhi) (hlo.trans (hmin_le c hc_Icc))
      have hloc : ∀ᶠ x in 𝓝 c, g x ≤ g c :=
        Filter.mem_of_superset (Ioo_mem_nhds hc_Ioo.1 hc_Ioo.2) fun x hx => by
          rw [hgc_eq]
          exact (hmax_ge x ⟨hx.1.le, hx.2.le⟩).trans hhi
      have hd0 := hasDerivAt_eq_zero_of_isLocalMax (hg_deriv c hc_Icc) hloc
      exact ⟨c, hc_Ioo, by dsimp only [m] at hd0; linarith⟩

private lemma strictAntiOn_Icc_of_deriv_neg {a b : ℝ} {f : ℝ → ℝ}
    (hf_diff : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hf_neg : ∀ x ∈ Icc a b, deriv f x < 0) :
    StrictAntiOn f (Icc a b) := by
  intro x hx y hy hxy
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope_Icc hxy
    (fun z hz => hf_diff z ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩)
  have hneg : deriv f c < 0 := hf_neg c ⟨hx.1.trans hc.1.le, hc.2.le.trans hy.2⟩
  rw [hslope, div_lt_iff₀ (sub_pos.mpr hxy)] at hneg
  linarith

private lemma strictMonoOn_Icc_of_deriv_pos {a b : ℝ} {f : ℝ → ℝ}
    (hf_diff : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hf_pos : ∀ x ∈ Icc a b, 0 < deriv f x) :
    StrictMonoOn f (Icc a b) := by
  intro x hx y hy hxy
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope_Icc hxy
    (fun z hz => hf_diff z ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩)
  have hpos : 0 < deriv f c := hf_pos c ⟨hx.1.trans hc.1.le, hc.2.le.trans hy.2⟩
  rw [hslope, lt_div_iff₀ (sub_pos.mpr hxy)] at hpos
  linarith

private lemma strictConvexOn_Icc_of_deriv_strictMonoOn {a b : ℝ} {g : ℝ → ℝ}
    (hg_diff : ∀ x ∈ Icc a b, DifferentiableAt ℝ g x)
    (hg'_mono : StrictMonoOn (deriv g) (Icc a b)) :
    StrictConvexOn ℝ (Icc a b) g := by
  refine ⟨convex_Icc a b, ?_⟩
  intro x hx y hy hxy u v hu hv huv
  simp only [smul_eq_mul]
  have hmain : ∀ {x₁ x₂ u₁ u₂ : ℝ}, x₁ ∈ Icc a b → x₂ ∈ Icc a b → x₁ < x₂ →
      0 < u₁ → 0 < u₂ → u₁ + u₂ = 1 →
      g (u₁ * x₁ + u₂ * x₂) < u₁ * g x₁ + u₂ * g x₂ := by
    intro x₁ x₂ u₁ u₂ hx₁ hx₂ hlt hu₁ hu₂ hu₁₂
    set z := u₁ * x₁ + u₂ * x₂
    have hdx : 0 < x₂ - x₁ := sub_pos.mpr hlt
    have hzx : z - x₁ = u₂ * (x₂ - x₁) := by
      dsimp only [z]
      rw [show u₁ = 1 - u₂ by linarith]
      ring
    have hyz : x₂ - z = u₁ * (x₂ - x₁) := by
      dsimp only [z]
      rw [show u₂ = 1 - u₁ by linarith]
      ring
    have hxz : x₁ < z := by
      have hpos : 0 < u₂ * (x₂ - x₁) := mul_pos hu₂ hdx
      linarith
    have hzy : z < x₂ := by
      have hpos : 0 < u₁ * (x₂ - x₁) := mul_pos hu₁ hdx
      linarith
    obtain ⟨c₁, hc₁, hslope₁⟩ := exists_deriv_eq_slope_Icc hxz
      (fun w hw => hg_diff w ⟨hx₁.1.trans hw.1, hw.2.trans (hzy.le.trans hx₂.2)⟩)
    obtain ⟨c₂, hc₂, hslope₂⟩ := exists_deriv_eq_slope_Icc hzy
      (fun w hw => hg_diff w ⟨(hx₁.1.trans hxz.le).trans hw.1, hw.2.trans hx₂.2⟩)
    have hc₁_mem : c₁ ∈ Icc a b := ⟨hx₁.1.trans hc₁.1.le, hc₁.2.le.trans (hzy.le.trans hx₂.2)⟩
    have hc₂_mem : c₂ ∈ Icc a b := ⟨(hx₁.1.trans hxz.le).trans hc₂.1.le, hc₂.2.le.trans hx₂.2⟩
    have hderiv_lt : deriv g c₁ < deriv g c₂ := hg'_mono hc₁_mem hc₂_mem (hc₁.2.trans hc₂.1)
    rw [hslope₁, hslope₂, div_lt_div_iff₀ (sub_pos.mpr hxz) (sub_pos.mpr hzy)] at hderiv_lt
    rw [hzx, hyz] at hderiv_lt
    have hlt' : (g z - g x₁) * u₁ < (g x₂ - g z) * u₂ := by
      by_contra h
      push_neg at h
      have hnonneg : 0 ≤ ((g z - g x₁) * u₁ - (g x₂ - g z) * u₂) * (x₂ - x₁) :=
        mul_nonneg (sub_nonneg.mpr h) hdx.le
      have hexp : ((g z - g x₁) * u₁ - (g x₂ - g z) * u₂) * (x₂ - x₁) =
          (g z - g x₁) * (u₁ * (x₂ - x₁)) - (g x₂ - g z) * (u₂ * (x₂ - x₁)) := by ring
      linarith
    have hgz_sum : u₁ * g z + u₂ * g z = g z := by
      calc u₁ * g z + u₂ * g z = (u₁ + u₂) * g z := by ring
        _ = 1 * g z := by rw [hu₁₂]
        _ = g z := one_mul _
    have h1 : (g z - g x₁) * u₁ = u₁ * g z - u₁ * g x₁ := by ring
    have h2 : (g x₂ - g z) * u₂ = u₂ * g x₂ - u₂ * g z := by ring
    linarith
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact hmain hx hy hlt hu hv huv
  · rw [add_comm (u * x) (v * y), add_comm (u * g x) (v * g y)]
    exact hmain hy hx hgt hv hu (by linarith)

private lemma integral_pos_of_continuousOn_nonneg {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc a b))
    (hnonneg : ∀ x ∈ Icc a b, 0 ≤ f x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc a b) (hpos : 0 < f x₀) :
    0 < ∫ x in a..b, f x := by
  rcases Metric.continuousWithinAt_iff.mp (hcont x₀ hx₀) (f x₀ / 2) (by linarith) with
    ⟨δ, hδ, hball⟩
  let c := max a (x₀ - δ / 2)
  let d := min b (x₀ + δ / 2)
  have hac : a ≤ c := le_max_left _ _
  have hdb : d ≤ b := min_le_left _ _
  have hcd : c < d := by
    simp only [c, d]
    exact lt_min (max_lt hab (by linarith [hx₀.2])) (max_lt (by linarith [hx₀.1]) (by linarith))
  have hint_ac : IntervalIntegrable f volume a c :=
    (hcont.mono (Icc_subset_Icc le_rfl (hcd.le.trans hdb))).intervalIntegrable_of_Icc hac
  have hint_cd : IntervalIntegrable f volume c d :=
    (hcont.mono (Icc_subset_Icc hac hdb)).intervalIntegrable_of_Icc hcd.le
  have hint_db : IntervalIntegrable f volume d b :=
    (hcont.mono (Icc_subset_Icc (hac.trans hcd.le) le_rfl)).intervalIntegrable_of_Icc hdb
  have hint_ad : IntervalIntegrable f volume a d :=
    (hcont.mono (Icc_subset_Icc le_rfl hdb)).intervalIntegrable_of_Icc (hac.trans hcd.le)
  have hsplit : ∫ x in a..b, f x =
      (∫ x in a..c, f x) + (∫ x in c..d, f x) + (∫ x in d..b, f x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint_ac hint_cd,
        intervalIntegral.integral_add_adjacent_intervals hint_ad hint_db]
  have h1 : 0 ≤ ∫ x in a..c, f x :=
    intervalIntegral.integral_nonneg hac fun x hx =>
      hnonneg x ⟨hx.1, hx.2.trans (hcd.le.trans hdb)⟩
  have h3 : 0 ≤ ∫ x in d..b, f x :=
    intervalIntegral.integral_nonneg hdb fun x hx =>
      hnonneg x ⟨(hac.trans hcd.le).trans hx.1, hx.2⟩
  have h2_lower : ∀ x ∈ Icc c d, f x₀ / 2 ≤ f x := by
    intro x hx
    have hx_ab : x ∈ Icc a b := ⟨hac.trans hx.1, hx.2.trans hdb⟩
    have hdist : dist x x₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · have : x₀ - δ / 2 ≤ x := le_trans (le_max_right _ _) hx.1
        linarith
      · have : x ≤ x₀ + δ / 2 := le_trans hx.2 (min_le_right _ _)
        linarith
    have hfx := hball hx_ab hdist
    rw [Real.dist_eq, abs_lt] at hfx
    linarith
  have h2 : (d - c) * (f x₀ / 2) ≤ ∫ x in c..d, f x := by
    have hconst : ∫ _ in c..d, (f x₀ / 2) = (d - c) * (f x₀ / 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hcd.le intervalIntegrable_const hint_cd h2_lower
  have h2_pos : 0 < (d - c) * (f x₀ / 2) := by nlinarith
  linarith

private lemma tendsto_of_abs_sub_le_inv {x : ℕ → ℝ} {x₀ : ℝ}
    (hx : ∀ k : ℕ, |x k - x₀| ≤ 1 / ((k : ℝ) + 1)) :
    Tendsto x atTop (𝓝 x₀) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq]
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hNk : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlt : 1 / ((k : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ hk1]
    have h1 : 1 < ε * (N : ℝ) := by
      have := (div_lt_iff₀ hε).mp hN
      linarith
    nlinarith
  exact lt_of_le_of_lt (hx k) hlt

private lemma exists_frequently_mem_of_finite {α : Type*} {s : Set α} (hs : s.Finite)
    {f : ℕ → α} (hf : ∀ n, f n ∈ s) :
    ∃ c ∈ s, ∃ᶠ n in atTop, f n = c := by
  classical
  by_contra h
  push_neg at h
  have hfinset : ∀ (F : Finset α), (∀ c ∈ F, ∀ᶠ n in atTop, f n ≠ c) →
      ∀ᶠ n in atTop, ∀ c ∈ F, f n ≠ c := by
    intro F
    induction F using Finset.induction with
    | empty =>
      intro _
      exact Filter.Eventually.of_forall (by simp)
    | @insert a t ha ih =>
      intro h1
      have ha' : ∀ᶠ n in atTop, f n ≠ a := h1 a (Finset.mem_insert_self a t)
      have ht' : ∀ᶠ n in atTop, ∀ c ∈ t, f n ≠ c :=
        ih (fun c hc => h1 c (Finset.mem_insert_of_mem hc))
      filter_upwards [ha', ht'] with n hna hnt c hc
      rcases Finset.mem_insert.mp hc with rfl | hct
      · exact hna
      · exact hnt c hct
  have hall : ∀ᶠ n in atTop, ∀ c ∈ hs.toFinset, f n ≠ c :=
    hfinset hs.toFinset fun c hc => by
      simpa [Filter.not_frequently] using h c (hs.mem_toFinset.mp hc)
  rcases hall.exists with ⟨n, hn⟩
  exact hn (f n) (hs.mem_toFinset.mpr (hf n)) rfl

private lemma liouvilleProj_eq_iff (D : LiouvilleSphereData) {p₁ p₂ : ℝ × ℝ} :
    liouvilleProj D p₁ = liouvilleProj D p₂ ↔ liouvilleRel D.a D.b p₁ p₂ := by
  constructor
  · intro h
    have heqv := liouvilleRel_equiv D.a D.b
    let P : LiouvilleSphere D → Prop :=
      Quot.lift (fun p => liouvilleRel D.a D.b p₁ p)
        (fun _ _ hxy => propext ⟨fun h1 => heqv.trans h1 hxy, fun h1 => heqv.trans h1 (heqv.symm hxy)⟩)
    have hp1 : P (liouvilleProj D p₁) := heqv.refl p₁
    rw [h] at hp1
    exact hp1
  · exact Quot.sound

private lemma closed_subarc_of_compact_inj_image
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {C : Set X} (hconn : IsConnected C)
    {g : ℝ → X} (hg : Continuous g)
    {L R : ℝ} {K : Set ℝ} (hK_sub : K ⊆ Icc L R)
    (hK_comp : IsCompact K) (hK_img : g '' K = C) (hK_inj : InjOn g K) :
    (∃ q, C = {q}) ∨ Nonempty (Icc (0 : ℝ) 1 ≃ₜ C) := by
  let ψ : K → C := fun x => ⟨g x.1, hK_img ▸ ⟨x.1, x.2, rfl⟩⟩
  have hψ_cont : Continuous ψ := (hg.comp continuous_subtype_val).subtype_mk _
  have hψ_bij : Function.Bijective ψ := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      exact hK_inj x.2 y.2 (congrArg Subtype.val hxy)
    · intro y
      have hy : y.1 ∈ g '' K := hK_img.symm ▸ y.2
      rcases hy with ⟨x, hx, hgx⟩
      exact ⟨⟨x, hx⟩, Subtype.ext hgx⟩
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have e : K ≃ₜ C := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ hψ_bij) hψ_cont
  haveI : ConnectedSpace C := isConnected_iff_connectedSpace.mp hconn
  have hK_conn : IsConnected K := by
    have himg : (fun y : C => (e.symm y : ℝ)) '' univ = K := by
      ext x
      simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨y, rfl⟩
        exact (e.symm y).2
      · intro hx
        refine ⟨e ⟨x, hx⟩, ?_⟩
        simp
    rw [← himg]
    exact isConnected_univ.image (fun y : C => (e.symm y : ℝ))
      (continuous_subtype_val.comp e.symm.continuous).continuousOn
  have hK_ne : K.Nonempty := hK_conn.nonempty
  have hK_bddB : BddBelow K := ⟨L, fun x hx => (hK_sub hx).1⟩
  have hK_bddA : BddAbove K := ⟨R, fun x hx => (hK_sub hx).2⟩
  let α := sInf K
  let β := sSup K
  have hα_mem : α ∈ K := hK_comp.isClosed.csInf_mem hK_ne hK_bddB
  have hβ_mem : β ∈ K := hK_comp.isClosed.csSup_mem hK_ne hK_bddA
  have hK_eq : K = Icc α β := by
    apply Subset.antisymm
    · intro x hx
      exact ⟨csInf_le hK_bddB hx, le_csSup hK_bddA hx⟩
    · exact hK_conn.isPreconnected.Icc_subset hα_mem hβ_mem
  have hαβ_le : α ≤ β := csInf_le hK_bddB hβ_mem
  rcases eq_or_lt_of_le hαβ_le with h_eq | h_lt
  · left
    refine ⟨g α, ?_⟩
    rw [← hK_img, hK_eq, h_eq, Icc_self, image_singleton]
  · right
    have hne : β - α ≠ 0 := sub_ne_zero.mpr h_lt.ne'
    let aff : Icc (0 : ℝ) 1 ≃ₜ K :=
      { toFun := fun t =>
          ⟨α + t.1 * (β - α),
            hK_eq.symm ▸ ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩⟩
        invFun := fun x =>
          let hx : x.1 ∈ Icc α β := hK_eq ▸ x.2
          ⟨(x.1 - α) / (β - α),
            ⟨div_nonneg (by linarith [hx.1]) (by linarith),
             (div_le_one (by linarith)).mpr (by linarith [hx.2])⟩⟩
        left_inv := fun t => by
          ext
          dsimp
          rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hne]
        right_inv := fun x => by
          ext
          dsimp
          rw [div_mul_cancel₀ _ hne, add_sub_cancel]
        continuous_toFun :=
          Continuous.subtype_mk (continuous_const.add (continuous_subtype_val.mul continuous_const)) _
        continuous_invFun :=
          Continuous.subtype_mk ((continuous_subtype_val.sub continuous_const).div_const (β - α)) _ }
    exact ⟨aff.trans e⟩

/-- **Equal-time half-period identity (Section 4.5)**:
from `CoordArcLocalInputs`'s separated 1D oscillator ODEs `v'' = -D.Y'(v)/2` + Cauchy–Lipschitz
uniqueness `hode_unique` + symmetry `D.Y(b - v) = D.Y(v)`, proves:
1. `v_neg f τ = D.b - v_pos f (H_half f - τ)` for all `τ ∈ [0, H_half f]`,
2. `v_neg f (H_half f) = D.b - v₀`,
3. equal arclength arrival time `∫_0^{H_half f} (X(u_pos) - Y(v_pos)) = ∫_0^{H_half f} (X(u_neg) - Y(v_neg))`,
4. hence both geodesics meet at `liouvilleProj D (u_pos f (H_half f), D.b - v₀)` at equal time! -/
theorem equal_time_half_period
    {D : LiouvilleSphereData} {u₀ v₀ θ₀ : ℝ}
    {sys : LiouvilleMixedGeodesicSystem D u₀ v₀}
    {cut : CutLocusInputs (LiouvilleSphere D) sys.γ sys.y sys.T₁_fin sys.T₁}
    (loc : CoordArcLocalInputs D u₀ v₀ sys cut θ₀)
    {f : ℝ} (hf : f ∈ Ioo (D.Y v₀) (D.Y v₀ + loc.ε_pair)) :
    let t_eq := ∫ τ in (0 : ℝ)..(loc.H_half f), (D.X (loc.u_pos f τ) - D.Y (loc.v_pos f τ))
    (∀ τ ∈ Icc (0 : ℝ) (loc.H_half f),
      loc.v_neg f τ = D.b - loc.v_pos f (loc.H_half f - τ)) ∧
    sys.γ t_eq (loc.θ₁_pair f) = liouvilleProj D (loc.u_pos f (loc.H_half f), D.b - v₀) ∧
    sys.γ t_eq (loc.θ₂_pair f) = liouvilleProj D (loc.u_pos f (loc.H_half f), D.b - v₀) := by
  dsimp only
  set H := loc.H_half f
  set t_eq := ∫ τ in (0 : ℝ)..H, (D.X (loc.u_pos f τ) - D.Y (loc.v_pos f τ))
  have hH : 0 < H := loc.hH_pos f hf
  have hsqrt_pos : 0 < Real.sqrt (f - D.Y v₀) := Real.sqrt_pos.mpr (by linarith [hf.1])
  let w : ℝ → ℝ := fun τ => D.b - loc.v_pos f (H - τ)
  have hvp_diff_nhd : ∀ s ∈ Icc (0 : ℝ) H, ∀ᶠ x in 𝓝 s, DifferentiableAt ℝ (loc.v_pos f) x := by
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0
      have hne0 : deriv (loc.v_pos f) 0 ≠ 0 := by
        rw [(loc.hv_init f hf).2.2.1]
        exact hsqrt_pos.ne'
      have hev : ∀ᶠ x in 𝓝 (0 : ℝ), deriv (loc.v_pos f) x ≠ 0 :=
        (loc.hv_pos_diff f hf 0 ⟨le_rfl, hH.le⟩).2.continuousAt.eventually_ne hne0
      exact hev.mono fun x hx => by
        by_contra hnd
        exact hx (deriv_zero_of_not_differentiableAt hnd)
    · by_cases hsH : s = H
      · subst hsH
        have hneH : deriv (loc.v_pos f) H ≠ 0 := by
          rw [(loc.hv_half_return f hf).2]
          exact neg_ne_zero.mpr hsqrt_pos.ne'
        have hev : ∀ᶠ x in 𝓝 H, deriv (loc.v_pos f) x ≠ 0 :=
          (loc.hv_pos_diff f hf H ⟨hH.le, le_rfl⟩).2.continuousAt.eventually_ne hneH
        exact hev.mono fun x hx => by
          by_contra hnd
          exact hx (deriv_zero_of_not_differentiableAt hnd)
      · have hs_lt0 : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
        have hs_ltH : s < H := lt_of_le_of_ne hs.2 hsH
        exact Filter.mem_of_superset (Ioo_mem_nhds hs_lt0 hs_ltH) fun x hx =>
          (loc.hv_pos_diff f hf x ⟨hx.1.le, hx.2.le⟩).1
  have hw_deriv_at : ∀ t : ℝ, DifferentiableAt ℝ (loc.v_pos f) (H - t) →
      HasDerivAt w (deriv (loc.v_pos f) (H - t)) t := by
    intro t ht
    have hsub : HasDerivAt (fun s : ℝ => H - s) (-1) t :=
      ((hasDerivAt_const t H).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hcomp : HasDerivAt (fun s => loc.v_pos f (H - s)) (deriv (loc.v_pos f) (H - t) * (-1)) t :=
      ht.hasDerivAt.comp t hsub
    exact ((hasDerivAt_const t D.b).sub hcomp).congr_deriv (by ring)
  have hw_ode : ∀ τ ∈ Icc (0 : ℝ) H,
      DifferentiableAt ℝ w τ ∧ DifferentiableAt ℝ (deriv w) τ ∧
      deriv (deriv w) τ = -(deriv D.Y (w τ)) / 2 := by
    intro τ hτ
    have hHτ : H - τ ∈ Icc (0 : ℝ) H := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hw_d1 : HasDerivAt w (deriv (loc.v_pos f) (H - τ)) τ :=
      hw_deriv_at τ (loc.hv_pos_diff f hf (H - τ) hHτ).1
    have hcont_sub : ContinuousAt (fun t : ℝ => H - t) τ :=
      (continuous_const.sub continuous_id).continuousAt
    have hev_diff : ∀ᶠ t in 𝓝 τ, DifferentiableAt ℝ (loc.v_pos f) (H - t) :=
      hcont_sub.tendsto.eventually (hvp_diff_nhd (H - τ) hHτ)
    have hev_eq : deriv w =ᶠ[𝓝 τ] fun t => deriv (loc.v_pos f) (H - t) :=
      hev_diff.mono fun t ht => (hw_deriv_at t ht).deriv
    have hsub : HasDerivAt (fun t : ℝ => H - t) (-1) τ :=
      ((hasDerivAt_const τ H).sub (hasDerivAt_id τ)).congr_deriv (by ring)
    have hcomp2 : HasDerivAt (fun t => deriv (loc.v_pos f) (H - t))
        (deriv (deriv (loc.v_pos f)) (H - τ) * (-1)) τ :=
      (loc.hv_pos_diff f hf (H - τ) hHτ).2.hasDerivAt.comp τ hsub
    have hw_d2 : HasDerivAt (deriv w) (deriv (deriv (loc.v_pos f)) (H - τ) * (-1)) τ :=
      hcomp2.congr_of_eventuallyEq hev_eq
    refine ⟨hw_d1.differentiableAt, hw_d2.differentiableAt, ?_⟩
    rw [hw_d2.deriv, loc.hv_pos_ode f hf (H - τ) hHτ]
    have hsym := liouville_deriv_Y_symm D (loc.v_pos f (H - τ))
    change -(deriv D.Y (loc.v_pos f (H - τ))) / 2 * (-1) =
      -(deriv D.Y (D.b - loc.v_pos f (H - τ))) / 2
    linarith
  have hw0 : loc.v_neg f 0 = w 0 := by
    simp only [w, sub_zero]
    rw [(loc.hv_init f hf).2.1, (loc.hv_half_return f hf).1]
    ring
  have hdw0 : deriv (loc.v_neg f) 0 = deriv w 0 := by
    have h0mem : H - 0 ∈ Icc (0 : ℝ) H := ⟨by linarith, by linarith⟩
    rw [(hw_deriv_at 0 (loc.hv_pos_diff f hf (H - 0) h0mem).1).deriv, sub_zero,
        (loc.hv_init f hf).2.2.2, (loc.hv_half_return f hf).2]
  have hv_eq : ∀ τ ∈ Icc (0 : ℝ) H, loc.v_neg f τ = D.b - loc.v_pos f (H - τ) :=
    loc.hode_unique H (loc.v_neg f) w hH
      (fun τ hτ => ⟨(loc.hv_neg_diff f hf τ hτ).1, (loc.hv_neg_diff f hf τ hτ).2,
        loc.hv_neg_ode f hf τ hτ⟩)
      hw_ode hw0 hdw0
  have hγ1 : sys.γ t_eq (loc.θ₁_pair f) = liouvilleProj D (loc.u_pos f H, D.b - v₀) := by
    have h := loc.hγ_sep_pos f hf
    rw [(loc.hv_half_return f hf).1] at h
    exact h
  have hγ2 : sys.γ t_eq (loc.θ₂_pair f) = liouvilleProj D (loc.u_pos f H, D.b - v₀) := by
    have hX_cont : Continuous D.X :=
      continuous_iff_continuousAt.mpr fun x => (D.hX_anal x (mem_univ x)).differentiableAt.continuousAt
    have hY_cont : Continuous D.Y :=
      continuous_iff_continuousAt.mpr fun x => (D.hY_anal x (mem_univ x)).differentiableAt.continuousAt
    have hvp_cont : ContinuousOn (loc.v_pos f) (Icc (0 : ℝ) H) := fun τ hτ =>
      (loc.hv_pos_diff f hf τ hτ).1.continuousAt.continuousWithinAt
    have hvn_cont : ContinuousOn (loc.v_neg f) (Icc (0 : ℝ) H) := fun τ hτ =>
      (loc.hv_neg_diff f hf τ hτ).1.continuousAt.continuousWithinAt
    have hun_cont : ContinuousOn (loc.u_neg f) (Icc (0 : ℝ) H) :=
      (loc.hu_cont f hf).congr fun τ hτ => (loc.hu_ivp_eq f hf τ hτ).symm
    have hint_Xp : IntervalIntegrable (fun τ => D.X (loc.u_pos f τ)) volume 0 H :=
      (hX_cont.comp_continuousOn (loc.hu_cont f hf)).intervalIntegrable_of_Icc hH.le
    have hint_Yp : IntervalIntegrable (fun τ => D.Y (loc.v_pos f τ)) volume 0 H :=
      (hY_cont.comp_continuousOn hvp_cont).intervalIntegrable_of_Icc hH.le
    have hint_Xn : IntervalIntegrable (fun τ => D.X (loc.u_neg f τ)) volume 0 H :=
      (hX_cont.comp_continuousOn hun_cont).intervalIntegrable_of_Icc hH.le
    have hint_Yn : IntervalIntegrable (fun τ => D.Y (loc.v_neg f τ)) volume 0 H :=
      (hY_cont.comp_continuousOn hvn_cont).intervalIntegrable_of_Icc hH.le
    have hX_int_eq : ∫ τ in (0 : ℝ)..H, D.X (loc.u_neg f τ) =
        ∫ τ in (0 : ℝ)..H, D.X (loc.u_pos f τ) := by
      apply intervalIntegral.integral_congr
      intro τ hτ
      rw [uIcc_of_le hH.le] at hτ
      dsimp only
      rw [loc.hu_ivp_eq f hf τ hτ]
    have hY_int_eq : ∫ τ in (0 : ℝ)..H, D.Y (loc.v_neg f τ) =
        ∫ τ in (0 : ℝ)..H, D.Y (loc.v_pos f τ) := by
      calc ∫ τ in (0 : ℝ)..H, D.Y (loc.v_neg f τ)
          = ∫ τ in (0 : ℝ)..H, D.Y (loc.v_pos f (H - τ)) := by
              apply intervalIntegral.integral_congr
              intro τ hτ
              rw [uIcc_of_le hH.le] at hτ
              dsimp only
              rw [hv_eq τ hτ, liouville_Y_symm D]
        _ = ∫ s in (H - H)..(H - 0), D.Y (loc.v_pos f s) :=
              intervalIntegral.integral_comp_sub_left (fun s => D.Y (loc.v_pos f s)) H
        _ = ∫ s in (0 : ℝ)..H, D.Y (loc.v_pos f s) := by simp
    have ht_eq' : ∫ τ in (0 : ℝ)..H, (D.X (loc.u_neg f τ) - D.Y (loc.v_neg f τ)) = t_eq := by
      simp only [t_eq]
      rw [intervalIntegral.integral_sub hint_Xn hint_Yn,
          intervalIntegral.integral_sub hint_Xp hint_Yp, hX_int_eq, hY_int_eq]
    have hneg := loc.hγ_sep_neg f hf
    rw [ht_eq'] at hneg
    have huH : loc.u_neg f H = loc.u_pos f H := (loc.hu_ivp_eq f hf H ⟨hH.le, le_rfl⟩).symm
    have hvH : loc.v_neg f H = D.b - v₀ := by
      rw [hv_eq H ⟨hH.le, le_rfl⟩, sub_self, (loc.hv_init f hf).1]
    rw [huH, hvH] at hneg
    exact hneg
  exact ⟨hv_eq, hγ1, hγ2⟩

/-- **Shrinking chart gives strict convexity of `j'` and strict monotonicity of `α` (Section 4.5)**:
from `h_d3j_at`, `h_dα_at`, `h_d3j_cont_at`, `h_dα_cont_at`, `0 < T₁''(θ₀)`, and `y'(T₁ θ₀, θ₀) < 0`
(first positive zero of `y` with `y'(0) = 1`), proves that for `f` sufficiently close to `D.Y v₀`:
`StrictConvexOn ℝ (Icc (θ₁_pair f) (θ₂_pair f)) (deriv (j_chart f))` and
`StrictAntiOn (α_chart f) (Icc (θ₁_pair f) (θ₂_pair f))`. -/
theorem shrink_chart_convex_anti
    {D : LiouvilleSphereData} {u₀ v₀ θ₀ : ℝ}
    {sys : LiouvilleMixedGeodesicSystem D u₀ v₀}
    {cut : CutLocusInputs (LiouvilleSphere D) sys.γ sys.y sys.T₁_fin sys.T₁}
    (hfin : sys.T₁_fin θ₀)
    (hT''_pos : 0 < deriv (deriv sys.T₁) θ₀)
    (loc : CoordArcLocalInputs D u₀ v₀ sys cut θ₀) :
    ∃ ε₂ ∈ Ioo (0 : ℝ) loc.ε_pair, ∀ f ∈ Ioo (D.Y v₀) (D.Y v₀ + ε₂),
      StrictConvexOn ℝ (Icc (loc.θ₁_pair f) (loc.θ₂_pair f)) (deriv (loc.j_chart f)) ∧
      StrictAntiOn (loc.α_chart f) (Icc (loc.θ₁_pair f) (loc.θ₂_pair f)) := by
  have hnth := sys.hT₁_nth θ₀ hfin
  have hT_pos : 0 < sys.T₁ θ₀ := hnth.2.1
  have hyT : sys.y (sys.T₁ θ₀) θ₀ = 0 := hnth.2.2.1.1
  have hJ_ne : deriv (fun t => sys.y t θ₀) (sys.T₁ θ₀) ≠ 0 := hnth.2.2.1.2.2
  have hfin_z : {t ∈ Ioo (0 : ℝ) (sys.T₁ θ₀) | sys.y t θ₀ = 0}.Finite := hnth.2.2.2.2.1
  have hzero_empty : {t ∈ Ioo (0 : ℝ) (sys.T₁ θ₀) | sys.y t θ₀ = 0} = ∅ := by
    have hcard0 : {t ∈ Ioo (0 : ℝ) (sys.T₁ θ₀) | sys.y t θ₀ = 0}.ncard = 0 := by
      simpa using hnth.2.2.2.2.2
    have h1 : {t ∈ Ioo (0 : ℝ) (sys.T₁ θ₀) | sys.y t θ₀ = 0} = ∅ ∨
        {t ∈ Ioo (0 : ℝ) (sys.T₁ θ₀) | sys.y t θ₀ = 0}.Infinite := by
      simpa [Set.ncard_eq_zero] using hcard0
    exact h1.resolve_right fun hinf => hinf hfin_z
  have hno_zero : ∀ t ∈ Ioo (0 : ℝ) (sys.T₁ θ₀), sys.y t θ₀ ≠ 0 := by
    intro t ht hyt
    have : t ∈ (∅ : Set ℝ) := hzero_empty ▸ ⟨ht, hyt⟩
    exact this
  have hy_cont : Continuous (fun t => sys.y t θ₀) :=
    continuous_iff_continuousAt.mpr fun t => (sys.hy_diff_t t θ₀).continuousAt
  -- There exists t₀ ∈ (0, T₁ θ₀) with y(t₀, θ₀) > 0 since y(0) = 0 and y'(0) = 1.
  have ht0_exists : ∃ t₀ ∈ Ioo (0 : ℝ) (sys.T₁ θ₀), 0 < sys.y t₀ θ₀ := by
    have hd0 : HasDerivAt (fun s => sys.y s θ₀) 1 0 := by
      have h := (sys.hy_diff_t 0 θ₀).hasDerivAt
      rwa [sys.hy_deriv_zero θ₀] at h
    have htend := hasDerivAt_iff_tendsto.mp hd0
    rcases Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp htend (1 / 2) (by norm_num)) with
      ⟨δ, hδ, hball⟩
    let t₀ := min (δ / 2) (sys.T₁ θ₀ / 2)
    have ht₀_pos : 0 < t₀ := lt_min (by linarith) (by linarith)
    have ht₀_ltT : t₀ < sys.T₁ θ₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have ht₀_ltδ : dist t₀ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have h1 := hball ht₀_ltδ
    simp only [Real.dist_eq, sub_zero, Real.norm_eq_abs, smul_eq_mul, mul_one,
      sys.hy_zero θ₀] at h1
    have h1' : t₀⁻¹ * |sys.y t₀ θ₀ - t₀| < 1 / 2 := by
      rw [abs_of_pos ht₀_pos, abs_of_nonneg (by positivity)] at h1
      exact h1
    have h2 : |sys.y t₀ θ₀ - t₀| < t₀ / 2 := by
      have := (inv_mul_lt_iff₀ ht₀_pos).mp h1'
      linarith
    rw [abs_lt] at h2
    exact ⟨t₀, ⟨ht₀_pos, ht₀_ltT⟩, by linarith⟩
  rcases ht0_exists with ⟨t₀, ht₀, hyt₀⟩
  -- Hence y(t, θ₀) > 0 for all t ∈ (0, T₁ θ₀).
  have hy_pos : ∀ t ∈ Ioo (0 : ℝ) (sys.T₁ θ₀), 0 < sys.y t θ₀ := by
    intro t ht
    by_contra hle
    push_neg at hle
    have hlt : sys.y t θ₀ < 0 := lt_of_le_of_ne hle (hno_zero t ht)
    rcases le_total t₀ t with hle' | hle'
    · obtain ⟨c, hc, hcy⟩ := intermediate_value_Icc' hle' hy_cont.continuousOn ⟨hlt.le, hyt₀.le⟩
      exact hno_zero c ⟨lt_of_lt_of_le ht₀.1 hc.1, lt_of_le_of_lt hc.2 ht.2⟩ hcy
    · obtain ⟨c, hc, hcy⟩ := intermediate_value_Icc hle' hy_cont.continuousOn ⟨hlt.le, hyt₀.le⟩
      exact hno_zero c ⟨lt_of_lt_of_le ht.1 hc.1, lt_of_le_of_lt hc.2 ht₀.2⟩ hcy
  -- Consequently J = y'(T₁ θ₀, θ₀) < 0.
  set J := deriv (fun t => sys.y t θ₀) (sys.T₁ θ₀)
  have hJ_neg : J < 0 := by
    by_contra hge
    push_neg at hge
    have hJ_pos : 0 < J := lt_of_le_of_ne hge (Ne.symm hJ_ne)
    have hdT : HasDerivAt (fun s => sys.y s θ₀) J (sys.T₁ θ₀) :=
      (sys.hy_diff_t (sys.T₁ θ₀) θ₀).hasDerivAt
    have htend := hasDerivAt_iff_tendsto.mp hdT
    rcases Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp htend (J / 2) (by linarith)) with
      ⟨δ, hδ, hball⟩
    let r := min (δ / 2) (sys.T₁ θ₀ / 2)
    have hr_pos : 0 < r := lt_min (by linarith) (by linarith)
    have hr_ltT : r < sys.T₁ θ₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    let t := sys.T₁ θ₀ - r
    have ht_mem : t ∈ Ioo (0 : ℝ) (sys.T₁ θ₀) := ⟨by linarith, by linarith⟩
    have ht_dist : dist t (sys.T₁ θ₀) < δ := by
      rw [Real.dist_eq, show t - sys.T₁ θ₀ = -r by ring, abs_neg, abs_of_pos hr_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have h1 := hball ht_dist
    rw [Real.dist_eq, sub_zero, show t - sys.T₁ θ₀ = -r by ring, hyT, sub_zero,
        Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_neg, abs_of_pos hr_pos,
        abs_of_nonneg (by positivity)] at h1
    have h2 : |sys.y t θ₀ - (-r) * J| < r * (J / 2) := by
      have := (inv_mul_lt_iff₀ hr_pos).mp h1
      linarith
    rw [abs_lt] at h2
    have hyt_pos : 0 < sys.y t θ₀ := hy_pos t ht_mem
    nlinarith
  -- At (D.Y v₀, θ₀): d³j > 0 and dα < 0.
  have hd3j_pos : 0 < deriv (deriv (deriv (loc.j_chart (D.Y v₀)))) θ₀ := by
    rw [loc.h_d3j_at]
    have hμ : 0 < loc.μ_chart (D.Y v₀) θ₀ := loc.hμ_pos_at
    have h1 : 0 < -(loc.μ_chart (D.Y v₀) θ₀) * J := by nlinarith
    exact mul_pos h1 hT''_pos
  have hdα_neg : deriv (loc.α_chart (D.Y v₀)) θ₀ < 0 := by
    rw [loc.h_dα_at]
    exact hJ_neg
  -- Open box around (D.Y v₀, θ₀) where d³j > 0 and dα < 0.
  have hev_box : ∀ᶠ p : ℝ × ℝ in 𝓝 (D.Y v₀, θ₀),
      0 < deriv (deriv (deriv (loc.j_chart p.1))) p.2 ∧ deriv (loc.α_chart p.1) p.2 < 0 :=
    (loc.h_d3j_cont_at.eventually (Ioi_mem_nhds hd3j_pos)).and
      (loc.h_dα_cont_at.eventually (Iio_mem_nhds hdα_neg))
  rcases Metric.eventually_nhds_iff.mp hev_box with ⟨η, hη, hbox⟩
  -- Shrink f so θ₁_pair f, θ₂_pair f ∈ (θ₀ - η, θ₀ + η).
  have hpair1 : ∀ᶠ f in 𝓝[>] (D.Y v₀), loc.θ₁_pair f ∈ Ioo (θ₀ - η) (θ₀ + η) :=
    loc.hpair_tendsto.1.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have hpair2 : ∀ᶠ f in 𝓝[>] (D.Y v₀), loc.θ₂_pair f ∈ Ioo (θ₀ - η) (θ₀ + η) :=
    loc.hpair_tendsto.2.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have hpair_nhds : ∀ᶠ f in 𝓝 (D.Y v₀),
      f ∈ Ioi (D.Y v₀) →
        loc.θ₁_pair f ∈ Ioo (θ₀ - η) (θ₀ + η) ∧ loc.θ₂_pair f ∈ Ioo (θ₀ - η) (θ₀ + η) :=
    eventually_nhdsWithin_iff.mp (hpair1.and hpair2)
  rcases Metric.eventually_nhds_iff.mp hpair_nhds with ⟨δ, hδ, hpair_close⟩
  let ε₂ := min (loc.ε_pair / 2) (min η δ)
  have hε₂_pos : 0 < ε₂ := lt_min (by linarith [loc.hε_pair]) (lt_min hη hδ)
  have hε₂_lt : ε₂ < loc.ε_pair := lt_of_le_of_lt (min_le_left _ _) (by linarith [loc.hε_pair])
  refine ⟨ε₂, ⟨hε₂_pos, hε₂_lt⟩, fun f hf => ?_⟩
  have hf_pair : f ∈ Ioo (D.Y v₀) (D.Y v₀ + loc.ε_pair) := ⟨hf.1, by linarith [hf.2]⟩
  have hf_dist_δ : dist f (D.Y v₀) < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hf.1)]
    have : ε₂ ≤ δ := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith [hf.2]
  have hf_dist_η : dist f (D.Y v₀) < η := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hf.1)]
    have : ε₂ ≤ η := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith [hf.2]
  rcases hpair_close hf_dist_δ hf.1 with ⟨hθ₁_in, hθ₂_in⟩
  have hsigns : ∀ θ ∈ Icc (loc.θ₁_pair f) (loc.θ₂_pair f),
      0 < deriv (deriv (deriv (loc.j_chart f))) θ ∧ deriv (loc.α_chart f) θ < 0 := by
    intro θ hθ
    have hdist : dist (f, θ) (D.Y v₀, θ₀) < η := by
      rw [Prod.dist_eq]
      refine max_lt hf_dist_η ?_
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hθ.1, hθ.2, hθ₁_in.1, hθ₂_in.2]
    exact hbox hdist
  have hd2j_mono : StrictMonoOn (deriv (deriv (loc.j_chart f)))
      (Icc (loc.θ₁_pair f) (loc.θ₂_pair f)) :=
    strictMonoOn_Icc_of_deriv_pos
      (fun θ hθ => (loc.h_j_smooth f hf_pair θ hθ).2.2.1)
      (fun θ hθ => (hsigns θ hθ).1)
  have hconv : StrictConvexOn ℝ (Icc (loc.θ₁_pair f) (loc.θ₂_pair f)) (deriv (loc.j_chart f)) :=
    strictConvexOn_Icc_of_deriv_strictMonoOn
      (fun θ hθ => (loc.h_j_smooth f hf_pair θ hθ).2.1)
      hd2j_mono
  have hanti : StrictAntiOn (loc.α_chart f) (Icc (loc.θ₁_pair f) (loc.θ₂_pair f)) :=
    strictAntiOn_Icc_of_deriv_neg
      (fun θ hθ => (loc.h_j_smooth f hf_pair θ hθ).2.2.2.2)
      (fun θ hθ => (hsigns θ hθ).2)
  exact ⟨hconv, hanti⟩

/-- **Two-moment strict convexity lemma (Section 4.5)**:
if `j, t` are differentiable on `[a, b]` (`a < b`) with `j(a) = j(b)`, `t(a) = t(b)`,
`t' = α * j'` where `α` is strictly decreasing and continuous on `[a, b]`, and `j'` is
strictly convex and continuous on `[a, b]`, then any `θ_m ∈ [a, b]` with `j(θ_m) = j(a)`
and `0 ≤ j'(θ_m)` MUST be an endpoint (`θ_m = a ∨ θ_m = b`)! -/
theorem two_moments_strict_convex
    {a b : ℝ} (hab : a < b) {j t α : ℝ → ℝ}
    (hj_diff : ∀ θ ∈ Icc a b, DifferentiableAt ℝ j θ)
    (ht_diff : ∀ θ ∈ Icc a b, DifferentiableAt ℝ t θ)
    (hj'_cont : ContinuousOn (deriv j) (Icc a b))
    (ht'_cont : ContinuousOn (deriv t) (Icc a b))
    (hα_cont : ContinuousOn α (Icc a b))
    (hα_anti : StrictAntiOn α (Icc a b))
    (hj'_conv : StrictConvexOn ℝ (Icc a b) (deriv j))
    (hdt : ∀ θ ∈ Icc a b, deriv t θ = α θ * deriv j θ)
    (hj_eq : j a = j b) (ht_eq : t a = t b)
    {θ_m : ℝ} (hθm : θ_m ∈ Icc a b) (hjm : j θ_m = j a) (hpos : 0 ≤ deriv j θ_m) :
    θ_m = a ∨ θ_m = b := by
  set g := deriv j
  -- Moment 1: ∫_a^b g = 0
  have hg_int : IntervalIntegrable g volume a b := hj'_cont.intervalIntegrable_of_Icc hab.le
  have h_int_g : ∫ θ in a..b, g θ = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ hθ => (hj_diff θ (uIcc_of_le hab.le ▸ hθ)).hasDerivAt) hg_int
    linarith
  -- Moment 2: ∫_a^b α * g = 0
  have hαg_int : IntervalIntegrable (fun θ => α θ * g θ) volume a b :=
    (hα_cont.mul hj'_cont).intervalIntegrable_of_Icc hab.le
  have h_int_αg : ∫ θ in a..b, α θ * g θ = 0 := by
    have ht_int : IntervalIntegrable (deriv t) volume a b :=
      ht'_cont.intervalIntegrable_of_Icc hab.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ hθ => (ht_diff θ (uIcc_of_le hab.le ▸ hθ)).hasDerivAt) ht_int
    have hcongr : ∫ θ in a..b, α θ * g θ = ∫ θ in a..b, deriv t θ := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      rw [uIcc_of_le hab.le] at hθ
      exact (hdt θ hθ).symm
    linarith
  -- A strictly convex function on [a, b] cannot vanish off a single point.
  have hnot_zero_off_one : ∀ θ₀ : ℝ, ¬ (∀ θ ∈ Icc a b, θ ≠ θ₀ → g θ = 0) := by
    intro θ₀ hzero
    let u := a + (b - a) / 4
    let v := a + 3 * (b - a) / 4
    have hu_def : u = a + (b - a) / 4 := rfl
    have hv_def : v = a + 3 * (b - a) / 4 := rfl
    by_cases hu : u < θ₀
    · have hga : g a = 0 := hzero a ⟨le_rfl, hab.le⟩ (by linarith)
      have hgu : g u = 0 := hzero u ⟨by linarith, by linarith⟩ (by linarith)
      have hgm : g ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * u) = 0 :=
        hzero _ ⟨by linarith, by linarith⟩ (by linarith)
      have hsc := hj'_conv.2 ⟨le_rfl, hab.le⟩ ⟨by linarith, by linarith⟩
        (by linarith : a ≠ u) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hsc
      linarith
    · push_neg at hu
      have hgv : g v = 0 := hzero v ⟨by linarith, by linarith⟩ (by linarith)
      have hgb : g b = 0 := hzero b ⟨hab.le, le_rfl⟩ (by linarith)
      have hgm : g ((1 / 2 : ℝ) * v + (1 / 2 : ℝ) * b) = 0 :=
        hzero _ ⟨by linarith, by linarith⟩ (by linarith)
      have hsc := hj'_conv.2 ⟨by linarith, by linarith⟩ ⟨hab.le, le_rfl⟩
        (by linarith : v ≠ b) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hsc
      linarith
  -- g cannot be everywhere ≥ 0 on [a, b], nor everywhere ≤ 0 on [a, b].
  have hex_neg : ∃ c ∈ Icc a b, g c < 0 := by
    by_contra h
    push_neg at h
    apply hnot_zero_off_one a
    intro θ hθ _
    by_contra hne
    have hpos_θ : 0 < g θ := lt_of_le_of_ne (h θ hθ) (Ne.symm hne)
    have hint_pos := integral_pos_of_continuousOn_nonneg hab hj'_cont h hθ hpos_θ
    linarith
  have hex_pos : ∃ d ∈ Icc a b, 0 < g d := by
    by_contra h
    push_neg at h
    apply hnot_zero_off_one a
    intro θ hθ _
    by_contra hne
    have hneg_θ : 0 < -g θ := by
      have : g θ < 0 := lt_of_le_of_ne (h θ hθ) hne
      linarith
    have hint_pos := integral_pos_of_continuousOn_nonneg hab hj'_cont.neg
      (fun x hx => neg_nonneg.mpr (h x hx)) hθ hneg_θ
    change 0 < ∫ x in a..b, -g x at hint_pos
    rw [intervalIntegral.integral_neg] at hint_pos
    linarith
  -- No single sign change: there is no θ_* ∈ [a, b] separating g ≥ 0 and g ≤ 0.
  have hno_single_change : ∀ θs ∈ Icc a b,
      ¬ (((∀ θ ∈ Icc a θs, 0 ≤ g θ) ∧ (∀ θ ∈ Icc θs b, g θ ≤ 0)) ∨
         ((∀ θ ∈ Icc a θs, g θ ≤ 0) ∧ (∀ θ ∈ Icc θs b, 0 ≤ g θ))) := by
    intro θs hθs hcases
    let h : ℝ → ℝ := fun θ => (α θ - α θs) * g θ
    have hh_cont : ContinuousOn h (Icc a b) := (hα_cont.sub continuousOn_const).mul hj'_cont
    have hh_int : ∫ θ in a..b, h θ = 0 := by
      have hcongr : ∫ θ in a..b, h θ = ∫ θ in a..b, (α θ * g θ - α θs * g θ) :=
        intervalIntegral.integral_congr fun θ _ => by dsimp only [h]; ring
      rw [hcongr, intervalIntegral.integral_sub hαg_int (hg_int.const_mul _),
          intervalIntegral.integral_const_mul, h_int_αg, h_int_g]
      ring
    rcases hcases with ⟨hle, hge⟩ | ⟨hle, hge⟩
    · have hh_nonneg : ∀ θ ∈ Icc a b, 0 ≤ h θ := by
        intro θ hθ
        rcases le_total θ θs with hθle | hθge
        · have hα_ge : α θs ≤ α θ := hα_anti.antitoneOn hθ hθs hθle
          exact mul_nonneg (sub_nonneg.mpr hα_ge) (hle θ ⟨hθ.1, hθle⟩)
        · have hα_le : α θ ≤ α θs := hα_anti.antitoneOn hθs hθ hθge
          exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hα_le) (hge θ ⟨hθge, hθ.2⟩)
      apply hnot_zero_off_one θs
      intro θ hθ hne
      have hα_ne : α θ - α θs ≠ 0 := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact sub_ne_zero.mpr (hα_anti hθ hθs hlt).ne'
        · exact sub_ne_zero.mpr (hα_anti hθs hθ hgt).ne
      have hh0 : h θ = 0 := by
        by_contra hh_ne
        have hh_pos : 0 < h θ := lt_of_le_of_ne (hh_nonneg θ hθ) (Ne.symm hh_ne)
        linarith [integral_pos_of_continuousOn_nonneg hab hh_cont hh_nonneg hθ hh_pos]
      exact (mul_eq_zero.mp hh0).resolve_left hα_ne
    · have hh_nonpos : ∀ θ ∈ Icc a b, 0 ≤ -h θ := by
        intro θ hθ
        rw [neg_nonneg]
        rcases le_total θ θs with hθle | hθge
        · have hα_ge : α θs ≤ α θ := hα_anti.antitoneOn hθ hθs hθle
          exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hα_ge) (hle θ ⟨hθ.1, hθle⟩)
        · have hα_le : α θ ≤ α θs := hα_anti.antitoneOn hθs hθ hθge
          exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hα_le) (hge θ ⟨hθge, hθ.2⟩)
      apply hnot_zero_off_one θs
      intro θ hθ hne
      have hα_ne : α θ - α θs ≠ 0 := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact sub_ne_zero.mpr (hα_anti hθ hθs hlt).ne'
        · exact sub_ne_zero.mpr (hα_anti hθs hθ hgt).ne
      have hh0 : h θ = 0 := by
        by_contra hh_ne
        have hh_pos : 0 < -h θ := lt_of_le_of_ne (hh_nonpos θ hθ) (by intro h'; exact hh_ne (by linarith))
        have hint := integral_pos_of_continuousOn_nonneg hab hh_cont.neg hh_nonpos hθ hh_pos
        change 0 < ∫ x in a..b, -h x at hint
        rw [intervalIntegral.integral_neg] at hint
        linarith
      exact (mul_eq_zero.mp hh0).resolve_left hα_ne
  -- Strict convexity + no single sign change forces g(a) > 0 and g(b) > 0.
  have hga_pos : 0 < g a := by
    by_contra hga
    push_neg at hga
    have hgb_pos : 0 < g b := by
      by_contra hgb
      push_neg at hgb
      rcases hex_pos with ⟨d, hd, hgd⟩
      by_cases hda : d = a
      · subst hda; linarith
      · by_cases hdb : d = b
        · subst hdb; linarith
        · have had : a < d := lt_of_le_of_ne hd.1 (Ne.symm hda)
          have hdb' : d < b := lt_of_le_of_ne hd.2 hdb
          let u := (b - d) / (b - a)
          let v := (d - a) / (b - a)
          have hu : 0 < u := div_pos (sub_pos.mpr hdb') (sub_pos.mpr hab)
          have hv : 0 < v := div_pos (sub_pos.mpr had) (sub_pos.mpr hab)
          have huv : u + v = 1 := by simp only [u, v]; field_simp [sub_ne_zero.mpr hab.ne']; ring
          have hcomb : u * a + v * b = d := by
            simp only [u, v]; field_simp [sub_ne_zero.mpr hab.ne']; ring
          have hsc := hj'_conv.2 ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.ne hu hv huv
          simp only [smul_eq_mul, hcomb] at hsc
          nlinarith
    let S₀ := {θ ∈ Icc a b | g θ ≤ 0}
    have hS₀_ne : S₀.Nonempty := ⟨a, ⟨le_rfl, hab.le⟩, hga⟩
    have hS₀_bdd : BddAbove S₀ := ⟨b, fun x hx => hx.1.2⟩
    let a₂ := sSup S₀
    have ha₂_mem : a₂ ∈ Icc a b :=
      ⟨le_csSup hS₀_bdd ⟨⟨le_rfl, hab.le⟩, hga⟩, csSup_le hS₀_ne fun x hx => hx.1.2⟩
    have ha₂_lt_b : a₂ < b := by
      rcases Metric.continuousWithinAt_iff.mp (hj'_cont b ⟨hab.le, le_rfl⟩) (g b / 2) (by linarith) with
        ⟨δ, hδ, hball⟩
      let r := min (δ / 2) ((b - a) / 2)
      have hr : 0 < r := lt_min (by linarith) (by linarith)
      have hle_br : a₂ ≤ b - r := by
        apply csSup_le hS₀_ne
        intro x hx
        by_contra hgt
        push_neg at hgt
        have hdist : dist x b < δ := by
          rw [Real.dist_eq, abs_lt]
          have : r ≤ δ / 2 := min_le_left _ _
          constructor <;> linarith [hx.1.2]
        have hfx := hball hx.1 hdist
        rw [Real.dist_eq, abs_lt] at hfx
        linarith [hx.2]
      linarith
    have hright : ∀ θ ∈ Icc a₂ b, 0 ≤ g θ := by
      intro θ hθ
      by_cases hθ_eq : θ = a₂
      · subst hθ_eq
        by_contra hlt
        push_neg at hlt
        rcases Metric.continuousWithinAt_iff.mp (hj'_cont a₂ ha₂_mem) (-g a₂ / 2) (by linarith) with
          ⟨δ, hδ, hball⟩
        let x := a₂ + min (δ / 2) ((b - a₂) / 2)
        have hx_def : x = a₂ + min (δ / 2) ((b - a₂) / 2) := rfl
        have hx_gt : a₂ < x := by
          have : 0 < min (δ / 2) ((b - a₂) / 2) := lt_min (by linarith) (by linarith)
          linarith
        have hx_ab : x ∈ Icc a b := by
          have : min (δ / 2) ((b - a₂) / 2) ≤ (b - a₂) / 2 := min_le_right _ _
          exact ⟨by linarith [ha₂_mem.1], by linarith⟩
        have hx_dist : dist x a₂ < δ := by
          rw [Real.dist_eq, abs_lt]
          have : min (δ / 2) ((b - a₂) / 2) ≤ δ / 2 := min_le_left _ _
          constructor <;> linarith
        have hfx := hball hx_ab hx_dist
        rw [Real.dist_eq, abs_lt] at hfx
        have hx_S₀ : x ∈ S₀ := ⟨hx_ab, by linarith⟩
        have hle : x ≤ a₂ := le_csSup hS₀_bdd hx_S₀
        linarith
      · have ha₂_lt : a₂ < θ := lt_of_le_of_ne hθ.1 (Ne.symm hθ_eq)
        by_contra hlt
        push_neg at hlt
        have hθ_S₀ : θ ∈ S₀ := ⟨⟨ha₂_mem.1.trans hθ.1, hθ.2⟩, hlt.le⟩
        have hle : θ ≤ a₂ := le_csSup hS₀_bdd hθ_S₀
        linarith
    have hleft_open : ∀ θ ∈ Ioo a a₂, g θ ≤ 0 := by
      intro θ hθ
      obtain ⟨x, hx, hθx⟩ := exists_lt_of_lt_csSup hS₀_ne hθ.2
      have hax : a < x := lt_trans hθ.1 hθx
      let u := (x - θ) / (x - a)
      let v := (θ - a) / (x - a)
      have hu : 0 < u := div_pos (sub_pos.mpr hθx) (sub_pos.mpr hax)
      have hv : 0 < v := div_pos (sub_pos.mpr hθ.1) (sub_pos.mpr hax)
      have huv : u + v = 1 := by simp only [u, v]; field_simp [sub_ne_zero.mpr hax.ne']; ring
      have hcomb : u * a + v * x = θ := by
        simp only [u, v]; field_simp [sub_ne_zero.mpr hax.ne']; ring
      have hsc := hj'_conv.2 ⟨le_rfl, hab.le⟩ hx.1 hax.ne hu hv huv
      simp only [smul_eq_mul, hcomb] at hsc
      nlinarith [hx.2]
    have hleft : ∀ θ ∈ Icc a a₂, g θ ≤ 0 := by
      intro θ hθ
      by_cases hθa : θ = a
      · subst hθa; exact hga
      · by_cases hθa₂ : θ = a₂
        · subst hθa₂
          have ha_lt : a < a₂ := lt_of_le_of_ne ha₂_mem.1 (Ne.symm hθa)
          by_contra hgt
          push_neg at hgt
          rcases Metric.continuousWithinAt_iff.mp (hj'_cont a₂ ha₂_mem) (g a₂ / 2) (by linarith) with
            ⟨δ, hδ, hball⟩
          let x := a₂ - min (δ / 2) ((a₂ - a) / 2)
          have hx_def : x = a₂ - min (δ / 2) ((a₂ - a) / 2) := rfl
          have hx_mem : x ∈ Ioo a a₂ := by
            have h1 : 0 < min (δ / 2) ((a₂ - a) / 2) := lt_min (by linarith) (by linarith)
            have h2 : min (δ / 2) ((a₂ - a) / 2) ≤ (a₂ - a) / 2 := min_le_right _ _
            exact ⟨by linarith, by linarith⟩
          have hx_ab : x ∈ Icc a b := ⟨hx_mem.1.le, hx_mem.2.le.trans ha₂_mem.2⟩
          have hx_dist : dist x a₂ < δ := by
            rw [Real.dist_eq, abs_lt]
            have h1 : 0 < min (δ / 2) ((a₂ - a) / 2) := lt_min (by linarith) (by linarith)
            have h2 : min (δ / 2) ((a₂ - a) / 2) ≤ δ / 2 := min_le_left _ _
            constructor <;> linarith
          have hfx := hball hx_ab hx_dist
          rw [Real.dist_eq, abs_lt] at hfx
          linarith [hleft_open x hx_mem]
        · exact hleft_open θ ⟨lt_of_le_of_ne hθ.1 (Ne.symm hθa), lt_of_le_of_ne hθ.2 hθa₂⟩
    exact hno_single_change a₂ ha₂_mem (Or.inr ⟨hleft, hright⟩)
  have hgb_pos : 0 < g b := by
    by_contra hgb
    push_neg at hgb
    let S₀ := {θ ∈ Icc a b | g θ ≤ 0}
    have hS₀_ne : S₀.Nonempty := ⟨b, ⟨hab.le, le_rfl⟩, hgb⟩
    have hS₀_bdd : BddBelow S₀ := ⟨a, fun x hx => hx.1.1⟩
    let a₁ := sInf S₀
    have ha₁_mem : a₁ ∈ Icc a b :=
      ⟨le_csInf hS₀_ne fun x hx => hx.1.1, csInf_le hS₀_bdd ⟨⟨hab.le, le_rfl⟩, hgb⟩⟩
    have ha_lt_a₁ : a < a₁ := by
      rcases Metric.continuousWithinAt_iff.mp (hj'_cont a ⟨le_rfl, hab.le⟩) (g a / 2) (by linarith) with
        ⟨δ, hδ, hball⟩
      let r := min (δ / 2) ((b - a) / 2)
      have hr : 0 < r := lt_min (by linarith) (by linarith)
      have hge_ar : a + r ≤ a₁ := by
        apply le_csInf hS₀_ne
        intro x hx
        by_contra hlt
        push_neg at hlt
        have hdist : dist x a < δ := by
          rw [Real.dist_eq, abs_lt]
          have : r ≤ δ / 2 := min_le_left _ _
          constructor <;> linarith [hx.1.1]
        have hfx := hball hx.1 hdist
        rw [Real.dist_eq, abs_lt] at hfx
        linarith [hx.2]
      linarith
    have hleft : ∀ θ ∈ Icc a a₁, 0 ≤ g θ := by
      intro θ hθ
      by_cases hθ_eq : θ = a₁
      · subst hθ_eq
        by_contra hlt
        push_neg at hlt
        rcases Metric.continuousWithinAt_iff.mp (hj'_cont a₁ ha₁_mem) (-g a₁ / 2) (by linarith) with
          ⟨δ, hδ, hball⟩
        let x := a₁ - min (δ / 2) ((a₁ - a) / 2)
        have hx_def : x = a₁ - min (δ / 2) ((a₁ - a) / 2) := rfl
        have hx_lt : x < a₁ := by
          have : 0 < min (δ / 2) ((a₁ - a) / 2) := lt_min (by linarith) (by linarith)
          linarith
        have hx_ab : x ∈ Icc a b := by
          have : min (δ / 2) ((a₁ - a) / 2) ≤ (a₁ - a) / 2 := min_le_right _ _
          exact ⟨by linarith, by linarith [ha₁_mem.2]⟩
        have hx_dist : dist x a₁ < δ := by
          rw [Real.dist_eq, abs_lt]
          have : min (δ / 2) ((a₁ - a) / 2) ≤ δ / 2 := min_le_left _ _
          constructor <;> linarith
        have hfx := hball hx_ab hx_dist
        rw [Real.dist_eq, abs_lt] at hfx
        have hx_S₀ : x ∈ S₀ := ⟨hx_ab, by linarith⟩
        have hle : a₁ ≤ x := csInf_le hS₀_bdd hx_S₀
        linarith
      · have hθ_lt : θ < a₁ := lt_of_le_of_ne hθ.2 hθ_eq
        by_contra hlt
        push_neg at hlt
        have hθ_S₀ : θ ∈ S₀ := ⟨⟨hθ.1, hθ.2.trans ha₁_mem.2⟩, hlt.le⟩
        have hle : a₁ ≤ θ := csInf_le hS₀_bdd hθ_S₀
        linarith
    have hright_open : ∀ θ ∈ Ioo a₁ b, g θ ≤ 0 := by
      intro θ hθ
      obtain ⟨x, hx, hxθ⟩ := exists_lt_of_csInf_lt hS₀_ne hθ.1
      have hxb : x < b := lt_trans hxθ hθ.2
      let u := (b - θ) / (b - x)
      let v := (θ - x) / (b - x)
      have hu : 0 < u := div_pos (sub_pos.mpr hθ.2) (sub_pos.mpr hxb)
      have hv : 0 < v := div_pos (sub_pos.mpr hxθ) (sub_pos.mpr hxb)
      have huv : u + v = 1 := by simp only [u, v]; field_simp [sub_ne_zero.mpr hxb.ne']; ring
      have hcomb : u * x + v * b = θ := by
        simp only [u, v]; field_simp [sub_ne_zero.mpr hxb.ne']; ring
      have hsc := hj'_conv.2 hx.1 ⟨hab.le, le_rfl⟩ hxb.ne hu hv huv
      simp only [smul_eq_mul, hcomb] at hsc
      nlinarith [hx.2]
    have hright : ∀ θ ∈ Icc a₁ b, g θ ≤ 0 := by
      intro θ hθ
      by_cases hθb : θ = b
      · subst hθb; exact hgb
      · by_cases hθa₁ : θ = a₁
        · subst hθa₁
          have ha₁_lt : a₁ < b := lt_of_le_of_ne ha₁_mem.2 hθb
          by_contra hgt
          push_neg at hgt
          rcases Metric.continuousWithinAt_iff.mp (hj'_cont a₁ ha₁_mem) (g a₁ / 2) (by linarith) with
            ⟨δ, hδ, hball⟩
          let x := a₁ + min (δ / 2) ((b - a₁) / 2)
          have hx_def : x = a₁ + min (δ / 2) ((b - a₁) / 2) := rfl
          have hx_mem : x ∈ Ioo a₁ b := by
            have h1 : 0 < min (δ / 2) ((b - a₁) / 2) := lt_min (by linarith) (by linarith)
            have h2 : min (δ / 2) ((b - a₁) / 2) ≤ (b - a₁) / 2 := min_le_right _ _
            exact ⟨by linarith, by linarith⟩
          have hx_ab : x ∈ Icc a b := ⟨ha₁_mem.1.trans hx_mem.1.le, hx_mem.2.le⟩
          have hx_dist : dist x a₁ < δ := by
            rw [Real.dist_eq, abs_lt]
            have h1 : 0 < min (δ / 2) ((b - a₁) / 2) := lt_min (by linarith) (by linarith)
            have h2 : min (δ / 2) ((b - a₁) / 2) ≤ δ / 2 := min_le_left _ _
            constructor <;> linarith
          have hfx := hball hx_ab hx_dist
          rw [Real.dist_eq, abs_lt] at hfx
          linarith [hright_open x hx_mem]
        · exact hright_open θ ⟨lt_of_le_of_ne hθ.1 (Ne.symm hθa₁), lt_of_le_of_ne hθ.2 hθb⟩
    exact hno_single_change a₁ ha₁_mem (Or.inl ⟨hleft, hright⟩)
  -- Two roots a < a₁ < c < a₂ < b by IVT.
  rcases hex_neg with ⟨c, hc, hgc⟩
  have hac : a < c := lt_of_le_of_ne hc.1 (by rintro rfl; linarith)
  have hcb : c < b := lt_of_le_of_ne hc.2 (by rintro rfl; linarith)
  obtain ⟨a₁, ha₁_mem, hga₁⟩ := intermediate_value_Icc' hac.le
    (hj'_cont.mono (Icc_subset_Icc le_rfl hcb.le)) ⟨hgc.le, hga_pos.le⟩
  obtain ⟨a₂, ha₂_mem, hga₂⟩ := intermediate_value_Icc hcb.le
    (hj'_cont.mono (Icc_subset_Icc hac.le le_rfl)) ⟨hgc.le, hgb_pos.le⟩
  have ha_a₁ : a < a₁ := lt_of_le_of_ne ha₁_mem.1 (by rintro rfl; linarith)
  have ha₁_c : a₁ < c := lt_of_le_of_ne ha₁_mem.2 (by rintro rfl; linarith)
  have hc_a₂ : c < a₂ := lt_of_le_of_ne ha₂_mem.1 (by rintro rfl; linarith)
  have ha₂_b : a₂ < b := lt_of_le_of_ne ha₂_mem.2 (by rintro rfl; linarith)
  have ha₁_a₂ : a₁ < a₂ := lt_trans ha₁_c hc_a₂
  have ha₁_ab : a₁ ∈ Icc a b := ⟨ha_a₁.le, (ha₁_a₂.trans ha₂_b).le⟩
  have ha₂_ab : a₂ ∈ Icc a b := ⟨(ha_a₁.trans ha₁_a₂).le, ha₂_b.le⟩
  -- Sign profile of g on [a, a₁), (a₁, a₂), (a₂, b] from strict convexity.
  have hg_mid : ∀ θ ∈ Ioo a₁ a₂, g θ < 0 := by
    intro θ hθ
    let u := (a₂ - θ) / (a₂ - a₁)
    let v := (θ - a₁) / (a₂ - a₁)
    have hu : 0 < u := div_pos (sub_pos.mpr hθ.2) (sub_pos.mpr ha₁_a₂)
    have hv : 0 < v := div_pos (sub_pos.mpr hθ.1) (sub_pos.mpr ha₁_a₂)
    have huv : u + v = 1 := by simp only [u, v]; field_simp [sub_ne_zero.mpr ha₁_a₂.ne']; ring
    have hcomb : u * a₁ + v * a₂ = θ := by
      simp only [u, v]; field_simp [sub_ne_zero.mpr ha₁_a₂.ne']; ring
    have hsc := hj'_conv.2 ha₁_ab ha₂_ab ha₁_a₂.ne hu hv huv
    simp only [smul_eq_mul, hcomb, hga₁, hga₂] at hsc
    linarith
  have hg_left : ∀ θ ∈ Ico a a₁, 0 < g θ := by
    intro θ hθ
    have hθ_ab : θ ∈ Icc a b := ⟨hθ.1, hθ.2.le.trans ha₁_ab.2⟩
    have hθ_a₂ : θ < a₂ := lt_trans hθ.2 ha₁_a₂
    let u := (a₂ - a₁) / (a₂ - θ)
    let v := (a₁ - θ) / (a₂ - θ)
    have hu : 0 < u := div_pos (sub_pos.mpr ha₁_a₂) (sub_pos.mpr hθ_a₂)
    have hv : 0 < v := div_pos (sub_pos.mpr hθ.2) (sub_pos.mpr hθ_a₂)
    have huv : u + v = 1 := by simp only [u, v]; field_simp [sub_ne_zero.mpr hθ_a₂.ne']; ring
    have hcomb : u * θ + v * a₂ = a₁ := by
      simp only [u, v]; field_simp [sub_ne_zero.mpr hθ_a₂.ne']; ring
    have hsc := hj'_conv.2 hθ_ab ha₂_ab hθ_a₂.ne hu hv huv
    simp only [smul_eq_mul, hcomb, hga₁, hga₂] at hsc
    nlinarith
  have hg_right : ∀ θ ∈ Ioc a₂ b, 0 < g θ := by
    intro θ hθ
    have hθ_ab : θ ∈ Icc a b := ⟨ha₂_ab.1.trans hθ.1.le, hθ.2⟩
    have ha₁_θ : a₁ < θ := lt_trans ha₁_a₂ hθ.1
    let u := (θ - a₂) / (θ - a₁)
    let v := (a₂ - a₁) / (θ - a₁)
    have hu : 0 < u := div_pos (sub_pos.mpr hθ.1) (sub_pos.mpr ha₁_θ)
    have hv : 0 < v := div_pos (sub_pos.mpr ha₁_a₂) (sub_pos.mpr ha₁_θ)
    have huv : u + v = 1 := by simp only [u, v]; field_simp [sub_ne_zero.mpr ha₁_θ.ne']; ring
    have hcomb : u * a₁ + v * θ = a₂ := by
      simp only [u, v]; field_simp [sub_ne_zero.mpr ha₁_θ.ne']; ring
    have hsc := hj'_conv.2 ha₁_ab hθ_ab ha₁_θ.ne hu hv huv
    simp only [smul_eq_mul, hcomb, hga₁, hga₂] at hsc
    nlinarith
  -- Rule out all interior points θ_m ∈ (a, b).
  by_contra hnot
  push_neg at hnot
  have hθm_gt : a < θ_m := lt_of_le_of_ne hθm.1 (Ne.symm hnot.1)
  have hθm_lt : θ_m < b := lt_of_le_of_ne hθm.2 hnot.2
  by_cases h1 : θ_m ≤ a₁
  · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope_Icc hθm_gt
      (fun θ hθ => hj_diff θ ⟨hθ.1, hθ.2.trans hθm.2⟩)
    have hξ_pos : 0 < g ξ := hg_left ξ ⟨hξ.1.le, lt_of_lt_of_le hξ.2 h1⟩
    dsimp only [g] at hξ_pos
    rw [hjm, sub_self, zero_div] at hslope
    linarith
  · push_neg at h1
    by_cases h2 : θ_m < a₂
    · exact not_lt_of_ge hpos (hg_mid θ_m ⟨h1, h2⟩)
    · push_neg at h2
      obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope_Icc hθm_lt
        (fun θ hθ => hj_diff θ ⟨hθm.1.trans hθ.1, hθ.2⟩)
      have hξ_pos : 0 < g ξ := hg_right ξ ⟨lt_of_le_of_lt h2 hξ.1, hξ.2.le⟩
      dsimp only [g] at hξ_pos
      rw [← hj_eq, hjm, sub_self, zero_div] at hslope
      linarith

/-- **Generic cut arc lies on `v = b - v₀` (Section 4.5)**:
combines `equal_time_half_period`, `shrink_chart_convex_anti`, `two_moments_strict_convex`,
Bolzano–Weierstrass on `[a_sub, b_sub]`, and `AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`
to prove `cutLocusOf cut ⊆ {q | ∃ u : ℝ, liouvilleProj D (u, D.b - v₀) = q}`. -/
theorem generic_cut_arc_on_coord_line
    {D : LiouvilleSphereData} {u₀ v₀ θ₀ : ℝ}
    {sys : LiouvilleMixedGeodesicSystem D u₀ v₀}
    {cut : CutLocusInputs (LiouvilleSphere D) sys.γ sys.y sys.T₁_fin sys.T₁}
    (hfin : sys.T₁_fin θ₀)
    (hT''_pos : 0 < deriv (deriv sys.T₁) θ₀)
    (loc : CoordArcLocalInputs D u₀ v₀ sys cut θ₀) :
    cutLocusOf cut ⊆ {q | ∃ u : ℝ, liouvilleProj D (u, D.b - v₀) = q} := by
  rcases loc.hmin_in_chart with ⟨ε₁, hε₁, hmin⟩
  rcases shrink_chart_convex_anti hfin hT''_pos loc with ⟨ε₂, hε₂, hconv_anti⟩
  rcases loc.hendpoint_inj with ⟨ε_inj, hε_inj, hinj⟩
  let ε₃ := min ε₁ (min ε₂ ε_inj)
  have hε₃_pos : 0 < ε₃ := lt_min hε₁.1 (lt_min hε₂.1 hε_inj.1)
  have hε₃_le1 : ε₃ ≤ ε₁ := min_le_left _ _
  have hε₃_le2 : ε₃ ≤ ε₂ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε₃_le_inj : ε₃ ≤ ε_inj := le_trans (min_le_right _ _) (min_le_right _ _)
  have hε₃_lt_pair : ε₃ < loc.ε_pair := lt_of_le_of_lt hε₃_le1 hε₁.2
  -- Every f ∈ (D.Y v₀, D.Y v₀ + ε₃) yields an equal-time cut point on v = D.b - v₀.
  have hcut_pt : ∀ f ∈ Ioo (D.Y v₀) (D.Y v₀ + ε₃),
      liouvilleProj D (loc.u_pos f (loc.H_half f), D.b - v₀) ∈ cutLocusOf cut := by
    intro f hf
    have hf_pair : f ∈ Ioo (D.Y v₀) (D.Y v₀ + loc.ε_pair) := ⟨hf.1, by linarith [hf.2]⟩
    have hf1 : f ∈ Ioo (D.Y v₀) (D.Y v₀ + ε₁) := ⟨hf.1, by linarith [hf.2]⟩
    have hf2 : f ∈ Ioo (D.Y v₀) (D.Y v₀ + ε₂) := ⟨hf.1, by linarith [hf.2]⟩
    let t_eq := ∫ τ in (0 : ℝ)..(loc.H_half f), (D.X (loc.u_pos f τ) - D.Y (loc.v_pos f τ))
    have heq := equal_time_half_period loc hf_pair
    have hγ1 : sys.γ t_eq (loc.θ₁_pair f) =
        liouvilleProj D (loc.u_pos f (loc.H_half f), D.b - v₀) := heq.2.1
    have hγ2 : sys.γ t_eq (loc.θ₂_pair f) =
        liouvilleProj D (loc.u_pos f (loc.H_half f), D.b - v₀) := heq.2.2
    have hγ_eq : sys.γ t_eq (loc.θ₁_pair f) = sys.γ t_eq (loc.θ₂_pair f) := hγ1.trans hγ2.symm
    rcases loc.h_chart_at_equal f hf_pair hγ_eq with ⟨hj_eq, ht_eq⟩
    rcases hmin f hf1 hγ_eq with ⟨θ_m, hθm, hjm, hym, hend⟩
    have hdj_nonneg : 0 ≤ deriv (loc.j_chart f) θ_m := by
      rw [loc.h_dj_eq f hf_pair θ_m hθm]
      exact mul_nonneg (loc.hμ_pos f hf_pair θ_m hθm).le hym
    rcases hconv_anti f hf2 with ⟨hconv, hanti⟩
    have hcont := loc.h_deriv_cont f hf_pair
    have h_end := two_moments_strict_convex (loc.hpair_order f hf_pair)
      (fun θ hθ => (loc.h_j_smooth f hf_pair θ hθ).1)
      (fun θ hθ => (loc.h_j_smooth f hf_pair θ hθ).2.2.2.1)
      hcont.1 hcont.2.1 hcont.2.2 hanti hconv
      (loc.h_dt_eq f hf_pair) hj_eq ht_eq hθm hjm hdj_nonneg
    rw [← hγ1]
    exact hend h_end
  -- Pick a closed interior subinterval [f₁, f₂] ⊂ (D.Y v₀, D.Y v₀ + ε₃) bounded away from D.Y v₀,
  -- build a sequence of distinct f_k ∈ [f₁, f₂], and lift to s_k ∈ [a_sub, b_sub] ⊂ (0, 1).
  let f₁ : ℝ := D.Y v₀ + ε₃ / 3
  let f₂ : ℝ := D.Y v₀ + 2 * ε₃ / 3
  have hf₁_gt : D.Y v₀ < f₁ := by dsimp only [f₁]; linarith
  have hf₁₂ : f₁ < f₂ := by dsimp only [f₁, f₂]; linarith
  have hf₂_lt_pair : f₂ < D.Y v₀ + loc.ε_pair := by dsimp only [f₂]; linarith
  rcases loc.hψ_lift_pair f₁ f₂ hf₁_gt hf₁₂ hf₂_lt_pair with
    ⟨a_sub, b_sub, ha_sub, hab_sub, hb_sub, hlift⟩
  let f_seq : ℕ → ℝ := fun k => f₁ + (f₂ - f₁) / ((k : ℝ) + 2)
  have hf_sub : ∀ k : ℕ, f_seq k ∈ Icc f₁ f₂ := by
    intro k
    have hpos : 0 < (f₂ - f₁) / ((k : ℝ) + 2) := div_pos (by linarith) (by positivity)
    have hlt : (f₂ - f₁) / ((k : ℝ) + 2) < f₂ - f₁ := by
      rw [div_lt_iff₀ (by positivity)]
      have hk2 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith
    dsimp only [f_seq]
    exact ⟨by linarith, by linarith⟩
  have hf_mem : ∀ k : ℕ, f_seq k ∈ Ioo (D.Y v₀) (D.Y v₀ + ε₃) := by
    intro k
    have hsub := hf_sub k
    exact ⟨by linarith [hsub.1], by dsimp only [f₂] at hsub; linarith [hsub.2]⟩
  have hf_inj : Function.Injective f_seq := by
    intro i j hij
    have h1 : (f₂ - f₁) / ((i : ℝ) + 2) = (f₂ - f₁) / ((j : ℝ) + 2) := by
      simp only [f_seq] at hij
      linarith
    have hi : (0 : ℝ) < (i : ℝ) + 2 := by positivity
    have hj : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have h2 : (i : ℝ) + 2 = (j : ℝ) + 2 := by
      have := (div_eq_div_iff hi.ne' hj.ne').mp h1
      nlinarith
    exact Nat.cast_injective (by linarith : (i : ℝ) = (j : ℝ))
  have hex_s : ∀ k : ℕ, ∃ s ∈ Icc a_sub b_sub,
      liouvilleProj D (loc.ψ_u s, loc.ψ_v s) =
        liouvilleProj D (loc.u_pos (f_seq k) (loc.H_half (f_seq k)), D.b - v₀) ∧
      loc.ψ_v s = D.b - v₀ := by
    intro k
    exact hlift (f_seq k) (hf_sub k) (hcut_pt (f_seq k) (hf_mem k))
  let s_seq : ℕ → ℝ := fun k => Classical.choose (hex_s k)
  have hs_mem : ∀ k : ℕ, s_seq k ∈ Icc a_sub b_sub := fun k =>
    (Classical.choose_spec (hex_s k)).1
  have hs_proj : ∀ k : ℕ, liouvilleProj D (loc.ψ_u (s_seq k), loc.ψ_v (s_seq k)) =
      liouvilleProj D (loc.u_pos (f_seq k) (loc.H_half (f_seq k)), D.b - v₀) := fun k =>
    (Classical.choose_spec (hex_s k)).2.1
  have hs_v : ∀ k : ℕ, loc.ψ_v (s_seq k) = D.b - v₀ := fun k =>
    (Classical.choose_spec (hex_s k)).2.2
  have hs_inj : Function.Injective s_seq := by
    intro i j hij
    have hproj : liouvilleProj D (loc.u_pos (f_seq i) (loc.H_half (f_seq i)), D.b - v₀) =
        liouvilleProj D (loc.u_pos (f_seq j) (loc.H_half (f_seq j)), D.b - v₀) := by
      rw [← hs_proj i, ← hs_proj j, hij]
    have hfi : f_seq i ∈ Ioo (D.Y v₀) (D.Y v₀ + ε_inj) :=
      ⟨(hf_mem i).1, by linarith [(hf_mem i).2]⟩
    have hfj : f_seq j ∈ Ioo (D.Y v₀) (D.Y v₀ + ε_inj) :=
      ⟨(hf_mem j).1, by linarith [(hf_mem j).2]⟩
    exact hf_inj (hinj hfi hfj hproj)
  -- Bolzano–Weierstrass on [a_sub, b_sub] ⊂ (0, 1).
  obtain ⟨s₀, hs₀_sub, φ, hφ_mono, hφ_tend⟩ := isCompact_Icc.tendsto_subseq hs_mem
  have hs₀_Ioo : s₀ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs₀_sub.1], by linarith [hs₀_sub.2]⟩
  have hev_ne : ∀ᶠ k in atTop, s_seq (φ k) ≠ s₀ := by
    by_cases h : ∃ k₀, s_seq (φ k₀) = s₀
    · rcases h with ⟨k₀, hk₀⟩
      refine Filter.eventually_atTop.mpr ⟨k₀ + 1, fun k hk h_eq => ?_⟩
      have : k = k₀ := (hs_inj.comp hφ_mono.injective) (h_eq.trans hk₀.symm)
      omega
    · push_neg at h
      exact Filter.Eventually.of_forall h
  have htend_ne : Tendsto (s_seq ∘ φ) atTop (𝓝[≠] s₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_tend hev_ne
  have hfreq : ∃ᶠ s in 𝓝[≠] s₀, loc.ψ_v s = D.b - v₀ := by
    rw [Filter.frequently_iff]
    intro U hU
    rcases (htend_ne.eventually hU).exists with ⟨k, hk⟩
    exact ⟨s_seq (φ k), hk, hs_v (φ k)⟩
  -- Identity theorem: ψ_v ≡ D.b - v₀ on (0, 1).
  have hψv_eq : EqOn loc.ψ_v (fun _ => D.b - v₀) (Ioo (0 : ℝ) 1) :=
    loc.hψ_anal_v.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
      isPreconnected_Ioo hs₀_Ioo hfreq
  let S_v : Set (LiouvilleSphere D) := {q | ∃ u : ℝ, liouvilleProj D (u, D.b - v₀) = q}
  have himg_sub : (fun s => liouvilleProj D (loc.ψ_u s, loc.ψ_v s)) '' Ioo (0 : ℝ) 1 ⊆ S_v := by
    rintro q ⟨s, hs, rfl⟩
    exact ⟨loc.ψ_u s, by dsimp only; rw [hψv_eq hs]⟩
  -- S_v is the continuous image of compact [0, 2*D.a], hence closed in T2 LiouvilleSphere D.
  have hSv_eq : S_v = (fun u : ℝ => liouvilleProj D (u, D.b - v₀)) '' Icc (0 : ℝ) (2 * D.a) := by
    apply Subset.antisymm
    · rintro q ⟨u, rfl⟩
      let m : ℤ := ⌊u / (2 * D.a)⌋
      let u' := u - 2 * (m : ℝ) * D.a
      have hu'_def : u' = u - 2 * (m : ℝ) * D.a := rfl
      have h2a : 0 < 2 * D.a := by linarith [D.ha]
      have hu'_mem : u' ∈ Icc (0 : ℝ) (2 * D.a) := by
        have h1 : (m : ℝ) ≤ u / (2 * D.a) := Int.floor_le _
        have h2 : u / (2 * D.a) < (m : ℝ) + 1 := Int.lt_floor_add_one _
        have h1' : (m : ℝ) * (2 * D.a) ≤ u := (le_div_iff₀ h2a).mp h1
        have h2' : u < ((m : ℝ) + 1) * (2 * D.a) := (div_lt_iff₀ h2a).mp h2
        exact ⟨by linarith, by linarith⟩
      refine ⟨u', hu'_mem, ?_⟩
      apply Quot.sound
      refine ⟨1, m, 0, Or.inl rfl, ?_, ?_⟩
      · dsimp only; simp only [u', Int.cast_one, one_mul]; ring
      · simp
    · rintro q ⟨u, _, rfl⟩
      exact ⟨u, rfl⟩
  haveI : T2Space (LiouvilleSphere D) := (liouvilleSphere_compact_t2 D).2
  have hSv_closed : IsClosed S_v := by
    rw [hSv_eq]
    have hcont : Continuous (fun u : ℝ => liouvilleProj D (u, D.b - v₀)) :=
      continuous_quot_mk.comp (continuous_id.prodMk continuous_const)
    exact (isCompact_Icc.image hcont).isClosed
  calc cutLocusOf cut
      ⊆ closure ((fun s => liouvilleProj D (loc.ψ_u s, loc.ψ_v s)) '' Ioo (0 : ℝ) 1) :=
        loc.hψ_range_dense
    _ ⊆ closure S_v := closure_mono himg_sub
    _ = S_v := hSv_closed.closure_eq

/-- **Density of generic sources (Section 4.5)**:
for any `LiouvilleSphereData D` with `r(v) = -D.Y(v)` strictly increasing on `(0, D.b / 2)`,
for every `(u₀, v₀) : ℝ × ℝ`, there exist sequences `u_seq → u₀` and `v_seq → v₀` such that
every `(u_seq k, v_seq k)` satisfies the generic hypotheses (`0 < -D.Y (v_seq k) < -D.Y (D.b/2)`,
`0 < D.X (u_seq k)`, `D.X (u_seq k)` a regular value of `D.X`, and `v_seq k` has a `2b`-shift
in `(0, D.b)`). -/
theorem dense_generic_sources (D : LiouvilleSphereData)
    (hr_mono : ∀ v ∈ Ioo (0 : ℝ) (D.b / 2), 0 < deriv (fun s => -D.Y s) v)
    (u₀ v₀ : ℝ) :
    ∃ (u_seq v_seq : ℕ → ℝ),
      Tendsto u_seq atTop (𝓝 u₀) ∧
      Tendsto v_seq atTop (𝓝 v₀) ∧
      ∀ k : ℕ,
        0 < -D.Y (v_seq k) ∧ -D.Y (v_seq k) < -D.Y (D.b / 2) ∧
        0 < D.X (u_seq k) ∧ (∀ u : ℝ, D.X u = D.X (u_seq k) → deriv D.X u ≠ 0) ∧
        (∀ n : ℤ, v_seq k ≠ n * D.b) := by
  -- Part 1: Any v avoiding (D.b / 2) * ℤ satisfies all v-conditions.
  have hv_good : ∀ v : ℝ, (∀ m : ℤ, v ≠ (m : ℝ) * (D.b / 2)) →
      0 < -D.Y v ∧ -D.Y v < -D.Y (D.b / 2) ∧ (∀ n : ℤ, v ≠ (n : ℝ) * D.b) := by
    intro v hv
    have hnot_nb : ∀ n : ℤ, v ≠ (n : ℝ) * D.b := by
      intro n hn
      have := hv (2 * n)
      push_cast at this
      exact this (by linarith)
    have hY_pos : 0 < -D.Y v := neg_pos.mpr (D.hY_neg v hnot_nb)
    let n : ℤ := ⌊v / D.b⌋
    let w := v - (n : ℝ) * D.b
    have hw_def : w = v - (n : ℝ) * D.b := rfl
    have hYw : D.Y w = D.Y v := by
      have := periodic_add_int_mul D.hY_per n w
      rw [show w + (n : ℝ) * D.b = v by simp only [w]; ring] at this
      exact this.symm
    have hw_bounds : 0 ≤ w ∧ w < D.b := by
      have h1 : (n : ℝ) * D.b ≤ v := (le_div_iff₀ D.hb).mp (Int.floor_le _)
      have h2 : v < ((n : ℝ) + 1) * D.b := (div_lt_iff₀ D.hb).mp (Int.lt_floor_add_one _)
      exact ⟨by linarith, by linarith⟩
    have hw_ne0 : w ≠ 0 := by
      intro h0
      exact hnot_nb n (by linarith)
    have hw_nehalf : w ≠ D.b / 2 := by
      intro hhalf
      have := hv (2 * n + 1)
      push_cast at this
      exact this (by linarith)
    have hex_z : ∃ z ∈ Ioo (0 : ℝ) (D.b / 2), D.Y z = D.Y v := by
      rcases lt_or_gt_of_ne hw_nehalf with hlt | hgt
      · exact ⟨w, ⟨lt_of_le_of_ne hw_bounds.1 (Ne.symm hw_ne0), hlt⟩, hYw⟩
      · refine ⟨D.b - w, ⟨by linarith [hw_bounds.2], by linarith⟩, ?_⟩
        rw [liouville_Y_symm D, hYw]
    rcases hex_z with ⟨z, hz, hYz⟩
    have hr_diff : ∀ s : ℝ, DifferentiableAt ℝ (fun t => -D.Y t) s := fun s =>
      (D.hY_anal s (mem_univ s)).differentiableAt.neg
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope_Icc hz.2 (fun s _ => hr_diff s)
    have hξ_pos : 0 < deriv (fun t => -D.Y t) ξ := hr_mono ξ ⟨hz.1.trans hξ.1, hξ.2⟩
    rw [hslope, lt_div_iff₀ (sub_pos.mpr hz.2)] at hξ_pos
    exact ⟨hY_pos, by linarith [hYz], hnot_nb⟩
  -- Construct v_seq → v₀ avoiding (D.b / 2) * ℤ.
  have hex_v : ∀ k : ℕ, ∃ v : ℝ, |v - v₀| ≤ 1 / ((k : ℝ) + 1) ∧
      ∀ m : ℤ, v ≠ (m : ℝ) * (D.b / 2) := by
    intro k
    let δ := min (1 / ((k : ℝ) + 1)) (D.b / 4)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith [D.hb])
    have hδ_le1 : δ ≤ 1 / ((k : ℝ) + 1) := min_le_left _ _
    have hδ_leb : δ ≤ D.b / 4 := min_le_right _ _
    let x₁ := v₀ + δ / 2
    let x₂ := v₀ + δ
    have hx₁_def : x₁ = v₀ + δ / 2 := rfl
    have hx₂_def : x₂ = v₀ + δ := rfl
    by_cases h1 : ∀ m : ℤ, x₁ ≠ (m : ℝ) * (D.b / 2)
    · refine ⟨x₁, ?_, h1⟩
      rw [show x₁ - v₀ = δ / 2 by simp only [x₁]; ring, abs_of_pos (by linarith)]
      linarith
    · push_neg at h1
      rcases h1 with ⟨m₁, hm₁⟩
      refine ⟨x₂, ?_, fun m₂ hm₂ => ?_⟩
      · rw [show x₂ - v₀ = δ by simp only [x₂]; ring, abs_of_pos hδ_pos]
        exact hδ_le1
      · have hdiff : ((m₂ - m₁ : ℤ) : ℝ) * (D.b / 2) = δ / 2 := by
          push_cast
          rw [sub_mul]
          linarith
        have hpos : (0 : ℝ) < ((m₂ - m₁ : ℤ) : ℝ) := by nlinarith [D.hb]
        have hlt1 : ((m₂ - m₁ : ℤ) : ℝ) < (1 : ℝ) := by nlinarith [D.hb]
        have hpos' : (0 : ℤ) < m₂ - m₁ := by exact_mod_cast hpos
        have hlt1' : m₂ - m₁ < (1 : ℤ) := by exact_mod_cast hlt1
        omega
  let v_seq : ℕ → ℝ := fun k => Classical.choose (hex_v k)
  have hv_dist : ∀ k : ℕ, |v_seq k - v₀| ≤ 1 / ((k : ℝ) + 1) := fun k =>
    (Classical.choose_spec (hex_v k)).1
  have hv_avoid : ∀ k : ℕ, ∀ m : ℤ, v_seq k ≠ (m : ℝ) * (D.b / 2) := fun k =>
    (Classical.choose_spec (hex_v k)).2
  have hv_tend : Tendsto v_seq atTop (𝓝 v₀) := tendsto_of_abs_sub_le_inv hv_dist
  -- Part 2: Finiteness of critical values of D.X and construction of u_seq → u₀.
  have hX_half_pos : 0 < D.X (D.a / 2) := by
    apply D.hX_pos (D.a / 2)
    intro k hk
    have hpos : (0 : ℝ) < (k : ℝ) := by nlinarith [D.ha]
    have hlt1 : (k : ℝ) < (1 : ℝ) := by nlinarith [D.ha]
    have hpos' : (0 : ℤ) < k := by exact_mod_cast hpos
    have hlt1' : k < (1 : ℤ) := by exact_mod_cast hlt1
    omega
  have hdX_ne_zero : ∃ u : ℝ, deriv D.X u ≠ 0 := by
    by_contra h
    push_neg at h
    obtain ⟨ξ, _, hslope⟩ := exists_deriv_eq_slope_Icc (show (0 : ℝ) < D.a / 2 by linarith [D.ha])
      (fun u _ => (D.hX_anal u (mem_univ u)).differentiableAt)
    rw [h ξ, D.hX_zero, sub_zero, sub_zero] at hslope
    have : D.X (D.a / 2) = 0 := by
      have hne : D.a / 2 ≠ 0 := by linarith [D.ha]
      exact (div_eq_zero_iff.mp hslope.symm).resolve_right hne
    linarith
  let S_crit : Set ℝ := {u ∈ Icc (0 : ℝ) D.a | deriv D.X u = 0}
  have hS_crit_fin : S_crit.Finite := by
    by_contra hinf
    change S_crit.Infinite at hinf
    let e : ℕ ↪ S_crit := hinf.natEmbedding
    let seq : ℕ → ℝ := fun n => (e n : ℝ)
    have hseq_mem : ∀ n, seq n ∈ Icc (0 : ℝ) D.a := fun n => (e n).2.1
    have hseq_zero : ∀ n, deriv D.X (seq n) = 0 := fun n => (e n).2.2
    have hseq_inj : Function.Injective seq := Subtype.val_injective.comp e.injective
    obtain ⟨u_s, _, φ, hφ_mono, hφ_tend⟩ := isCompact_Icc.tendsto_subseq hseq_mem
    have hev_ne : ∀ᶠ k in atTop, seq (φ k) ≠ u_s := by
      by_cases h : ∃ k₀, seq (φ k₀) = u_s
      · rcases h with ⟨k₀, hk₀⟩
        refine Filter.eventually_atTop.mpr ⟨k₀ + 1, fun k hk h_eq => ?_⟩
        have : k = k₀ := (hseq_inj.comp hφ_mono.injective) (h_eq.trans hk₀.symm)
        omega
      · push_neg at h
        exact Filter.Eventually.of_forall h
    have htend_ne : Tendsto (seq ∘ φ) atTop (𝓝[≠] u_s) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_tend hev_ne
    have hfreq : ∃ᶠ u in 𝓝[≠] u_s, deriv D.X u = 0 := by
      rw [Filter.frequently_iff]
      intro U hU
      rcases (htend_ne.eventually hU).exists with ⟨k, hk⟩
      exact ⟨seq (φ k), hk, hseq_zero (φ k)⟩
    have hall0 : EqOn (deriv D.X) (fun _ => (0 : ℝ)) univ :=
      D.hX_anal.deriv.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
        isPreconnected_univ (mem_univ u_s) hfreq
    rcases hdX_ne_zero with ⟨u, hu⟩
    exact hu (hall0 (mem_univ u))
  let CritVals : Set ℝ := insert (0 : ℝ) (D.X '' S_crit)
  have hCritVals_fin : CritVals.Finite := (hS_crit_fin.image D.X).insert 0
  have hu_good : ∀ x : ℝ, D.X x ∉ CritVals →
      0 < D.X x ∧ (∀ u : ℝ, D.X u = D.X x → deriv D.X u ≠ 0) := by
    intro x hx
    constructor
    · apply D.hX_pos x
      intro k hk
      have hXk : D.X x = 0 := by
        have := periodic_add_int_mul D.hX_per k 0
        rw [zero_add, ← hk, D.hX_zero] at this
        exact this
      exact hx (hXk ▸ mem_insert 0 _)
    · intro u hu hd0
      let m : ℤ := ⌊u / D.a⌋
      let u' := u - (m : ℝ) * D.a
      have hu'_def : u' = u - (m : ℝ) * D.a := rfl
      have hu'_mem : u' ∈ Icc (0 : ℝ) D.a := by
        have h1 : (m : ℝ) * D.a ≤ u := (le_div_iff₀ D.ha).mp (Int.floor_le _)
        have h2 : u < ((m : ℝ) + 1) * D.a := (div_lt_iff₀ D.ha).mp (Int.lt_floor_add_one _)
        exact ⟨by linarith, by linarith⟩
      have hXu' : D.X u' = D.X u := by
        have := periodic_add_int_mul D.hX_per m u'
        rw [show u' + (m : ℝ) * D.a = u by simp only [u']; ring] at this
        exact this.symm
      have hdXu' : deriv D.X u' = deriv D.X u := by
        have hd1 : HasDerivAt D.X (deriv D.X (u' + (m : ℝ) * D.a)) (u' + (m : ℝ) * D.a) :=
          (D.hX_anal _ (mem_univ _)).differentiableAt.hasDerivAt
        have hd2 : HasDerivAt (fun t : ℝ => t + (m : ℝ) * D.a) 1 u' :=
          (hasDerivAt_id u').add_const ((m : ℝ) * D.a)
        have hcomp : HasDerivAt (fun t => D.X (t + (m : ℝ) * D.a))
            (deriv D.X (u' + (m : ℝ) * D.a) * 1) u' := hd1.comp u' hd2
        have hfun : (fun t => D.X (t + (m : ℝ) * D.a)) = D.X :=
          funext fun t => periodic_add_int_mul D.hX_per m t
        rw [hfun, mul_one, show u' + (m : ℝ) * D.a = u by simp only [u']; ring] at hcomp
        exact hcomp.deriv
      have hu'_crit : u' ∈ S_crit := ⟨hu'_mem, hdXu'.trans hd0⟩
      exact hx (mem_insert_of_mem 0 ⟨u', hu'_crit, hXu'.trans hu⟩)
  have hex_u : ∀ k : ℕ, ∃ x : ℝ, |x - u₀| ≤ 1 / ((k : ℝ) + 1) ∧ D.X x ∉ CritVals := by
    intro k
    let ε := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    by_contra h
    push_neg at h
    let x_seq : ℕ → ℝ := fun n => u₀ + ε / ((n : ℝ) + 2)
    have hx_in : ∀ n : ℕ, D.X (x_seq n) ∈ CritVals := by
      intro n
      apply h (x_seq n)
      rw [show x_seq n - u₀ = ε / ((n : ℝ) + 2) by simp only [x_seq]; ring,
          abs_of_pos (div_pos hε (by positivity))]
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact div_le_self hε.le h1
    rcases exists_frequently_mem_of_finite hCritVals_fin hx_in with ⟨c, _, hfreq_n⟩
    have hx_tend : Tendsto x_seq atTop (𝓝 u₀) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_gt (ε / δ)
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq, show x_seq n - u₀ = ε / ((n : ℝ) + 2) by simp only [x_seq]; ring,
          abs_of_pos (div_pos hε (by positivity))]
      have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      rw [div_lt_iff₀ hn2]
      have h1 : ε < δ * (N : ℝ) := by
        have := (div_lt_iff₀ hδ).mp hN
        linarith
      nlinarith
    have hx_ne : ∀ᶠ n in atTop, x_seq n ≠ u₀ :=
      Filter.Eventually.of_forall fun n => by
        simp only [x_seq]
        have : 0 < ε / ((n : ℝ) + 2) := div_pos hε (by positivity)
        linarith
    have hx_tend_ne : Tendsto x_seq atTop (𝓝[≠] u₀) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_tend hx_ne
    have hfreq_u : ∃ᶠ u in 𝓝[≠] u₀, D.X u = c := by
      rw [Filter.frequently_iff]
      intro U hU
      have hU' : ∀ᶠ n in atTop, x_seq n ∈ U := hx_tend_ne.eventually hU
      rcases (hfreq_n.and_eventually hU').exists with ⟨n, hXn, hnU⟩
      exact ⟨x_seq n, hnU, hXn⟩
    have hconst : EqOn D.X (fun _ => c) univ :=
      D.hX_anal.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
        isPreconnected_univ (mem_univ u₀) hfreq_u
    have h0 : D.X 0 = c := hconst (mem_univ 0)
    have hhalf : D.X (D.a / 2) = c := hconst (mem_univ (D.a / 2))
    linarith [D.hX_zero]
  let u_seq : ℕ → ℝ := fun k => Classical.choose (hex_u k)
  have hu_dist : ∀ k : ℕ, |u_seq k - u₀| ≤ 1 / ((k : ℝ) + 1) := fun k =>
    (Classical.choose_spec (hex_u k)).1
  have hu_not_crit : ∀ k : ℕ, D.X (u_seq k) ∉ CritVals := fun k =>
    (Classical.choose_spec (hex_u k)).2
  have hu_tend : Tendsto u_seq atTop (𝓝 u₀) := tendsto_of_abs_sub_le_inv hu_dist
  refine ⟨u_seq, v_seq, hu_tend, hv_tend, fun k => ?_⟩
  rcases hv_good (v_seq k) (hv_avoid k) with ⟨hv1, hv2, hv3⟩
  rcases hu_good (u_seq k) (hu_not_crit k) with ⟨hu1, hu2⟩
  exact ⟨hv1, hv2, hu1, hu2, hv3⟩

/-- **Compact connected proper subset of a coordinate curve is a closed subarc or point**:
for any `C ⊆ S` (`IsCoordCurve D S`) that is nonempty, compact, connected, and not equal to
an embedded coordinate circle (avoiding branch points), `IsClosedSubarcOfCoordCurve D C` holds! -/
theorem closed_subarc_of_coord_curve (D : LiouvilleSphereData)
    {C S : Set (LiouvilleSphere D)}
    (hS : IsCoordCurve D S) (hsub : C ⊆ S)
    (hcomp : IsCompact C) (hconn : IsConnected C)
    (hne_v : ∀ v₀ : ℝ, (∀ n : ℤ, v₀ ≠ n * D.b) →
      S = {q | ∃ u : ℝ, liouvilleProj D (u, v₀) = q} → C ≠ S)
    (hne_u : ∀ u₀ : ℝ, (∀ m : ℤ, u₀ ≠ m * D.a) →
      S = {q | ∃ v : ℝ, liouvilleProj D (u₀, v) = q} → C ≠ S) :
    IsClosedSubarcOfCoordCurve D C := by
  haveI : T2Space (LiouvilleSphere D) := (liouvilleSphere_compact_t2 D).2
  have hC_closed : IsClosed C := hcomp.isClosed
  refine ⟨S, hS, hsub, hC_closed, ?_⟩
  rcases hS with ⟨u₀, hS_eq⟩ | ⟨v₀, hS_eq⟩
  · -- Constant u₀ coordinate curve: g v = liouvilleProj D (u₀, v)
    let g : ℝ → LiouvilleSphere D := fun v => liouvilleProj D (u₀, v)
    have hg_cont : Continuous g :=
      continuous_quot_mk.comp (continuous_const.prodMk continuous_id)
    by_cases hm : ∃ m₀ : ℤ, u₀ = (m₀ : ℝ) * D.a
    · rcases hm with ⟨m₀, hu₀_eq⟩
      have hg_surj : g '' Icc (0 : ℝ) D.b = S := by
        rw [hS_eq]
        apply Subset.antisymm
        · rintro q ⟨v, _, rfl⟩
          exact ⟨v, rfl⟩
        · rintro q ⟨v, rfl⟩
          let n : ℤ := ⌊v / (2 * D.b)⌋
          let v₁ := v - 2 * (n : ℝ) * D.b
          have hv₁_def : v₁ = v - 2 * (n : ℝ) * D.b := rfl
          have h2b : 0 < 2 * D.b := by linarith [D.hb]
          have hv₁_lo : 0 ≤ v₁ := by
            have h1 : (n : ℝ) * (2 * D.b) ≤ v := (le_div_iff₀ h2b).mp (Int.floor_le (v / (2 * D.b)))
            linarith
          have hv₁_hi : v₁ < 2 * D.b := by
            have h2 : v < ((n : ℝ) + 1) * (2 * D.b) :=
              (div_lt_iff₀ h2b).mp (Int.lt_floor_add_one (v / (2 * D.b)))
            linarith
          by_cases hv₁_le : v₁ ≤ D.b
          · refine ⟨v₁, ⟨hv₁_lo, hv₁_le⟩, ?_⟩
            apply Quot.sound
            refine ⟨1, 0, n, Or.inl rfl, ?_, ?_⟩
            · simp
            · dsimp only; simp only [v₁, Int.cast_one, one_mul]; ring
          · push_neg at hv₁_le
            refine ⟨2 * D.b - v₁, ⟨by linarith, by linarith⟩, ?_⟩
            apply Quot.sound
            refine ⟨-1, m₀, n + 1, Or.inr rfl, ?_, ?_⟩
            · dsimp only; simp only [hu₀_eq, Int.cast_neg, Int.cast_one]; ring
            · dsimp only; push_cast; simp only [v₁]; ring
      have hg_inj : InjOn g (Icc (0 : ℝ) D.b) := by
        intro v₁ hv₁ v₂ hv₂ hEq
        rcases (liouvilleProj_eq_iff D).mp hEq with ⟨s, m, n, hs, _, hv_rel⟩
        dsimp only at hv_rel
        rcases hs with rfl | rfl
        · simp only [Int.cast_one, one_mul] at hv_rel
          have hlo : (-1 : ℝ) < (n : ℝ) := by nlinarith [D.hb, hv₁.1, hv₁.2, hv₂.1, hv₂.2]
          have hhi : (n : ℝ) < (1 : ℝ) := by nlinarith [D.hb, hv₁.1, hv₁.2, hv₂.1, hv₂.2]
          have hlo' : (-1 : ℤ) < n := by exact_mod_cast hlo
          have hhi' : n < (1 : ℤ) := by exact_mod_cast hhi
          have hn0 : n = 0 := by omega
          subst hn0; simp at hv_rel; linarith
        · simp only [Int.cast_neg, Int.cast_one] at hv_rel
          have hlo : (-1 : ℝ) < (n : ℝ) := by nlinarith [D.hb, hv₁.1, hv₁.2, hv₂.1, hv₂.2]
          have hhi : (n : ℝ) < (2 : ℝ) := by nlinarith [D.hb, hv₁.1, hv₁.2, hv₂.1, hv₂.2]
          have hlo' : (-1 : ℤ) < n := by exact_mod_cast hlo
          have hhi' : n < (2 : ℤ) := by exact_mod_cast hhi
          have hn01 : n = 0 ∨ n = 1 := by omega
          rcases hn01 with rfl | rfl
          · simp at hv_rel; linarith [hv₁.1, hv₂.1]
          · simp at hv_rel; linarith [hv₁.2, hv₂.2]
      let K := g ⁻¹' C ∩ Icc (0 : ℝ) D.b
      have hK_comp : IsCompact K := isCompact_Icc.inter_left (hC_closed.preimage hg_cont)
      have hK_img : g '' K = C := by
        apply Subset.antisymm
        · rintro q ⟨v, hv, rfl⟩
          exact hv.1
        · intro q hq
          have hqS : q ∈ g '' Icc (0 : ℝ) D.b := hg_surj.symm ▸ hsub hq
          rcases hqS with ⟨v, hv, rfl⟩
          exact ⟨v, ⟨hq, hv⟩, rfl⟩
      exact closed_subarc_of_compact_inj_image hconn hg_cont inter_subset_right
        hK_comp hK_img (hg_inj.mono inter_subset_right)
    · push_neg at hm
      have hC_ne : C ≠ S := hne_u u₀ hm hS_eq
      have hex : ∃ q ∈ S, q ∉ C := by
        by_contra h
        push_neg at h
        exact hC_ne (Subset.antisymm hsub h)
      rcases hex with ⟨q_s, hqsS, hqsC⟩
      rw [hS_eq] at hqsS
      rcases hqsS with ⟨v_s, rfl⟩
      have hgv_per : g (v_s + 2 * D.b) = g v_s := by
        symm
        apply Quot.sound
        refine ⟨1, 0, 1, Or.inl rfl, ?_, ?_⟩ <;> simp
      have hg_surj : g '' Ico v_s (v_s + 2 * D.b) = S := by
        rw [hS_eq]
        apply Subset.antisymm
        · rintro q ⟨v, _, rfl⟩
          exact ⟨v, rfl⟩
        · rintro q ⟨v, rfl⟩
          let n : ℤ := ⌊(v - v_s) / (2 * D.b)⌋
          let v' := v - 2 * (n : ℝ) * D.b
          have hv'_def : v' = v - 2 * (n : ℝ) * D.b := rfl
          have h2b : 0 < 2 * D.b := by linarith [D.hb]
          have hv'_lo : v_s ≤ v' := by
            have h1 : (n : ℝ) * (2 * D.b) ≤ v - v_s :=
              (le_div_iff₀ h2b).mp (Int.floor_le ((v - v_s) / (2 * D.b)))
            linarith
          have hv'_hi : v' < v_s + 2 * D.b := by
            have h2 : v - v_s < ((n : ℝ) + 1) * (2 * D.b) :=
              (div_lt_iff₀ h2b).mp (Int.lt_floor_add_one ((v - v_s) / (2 * D.b)))
            linarith
          refine ⟨v', ⟨hv'_lo, hv'_hi⟩, ?_⟩
          apply Quot.sound
          refine ⟨1, 0, n, Or.inl rfl, ?_, ?_⟩
          · simp
          · dsimp only; simp only [v', Int.cast_one, one_mul]; ring
      have hg_inj : InjOn g (Ico v_s (v_s + 2 * D.b)) := by
        intro v₁ hv₁ v₂ hv₂ hEq
        rcases (liouvilleProj_eq_iff D).mp hEq with ⟨s, m, n, hs, hu_rel, hv_rel⟩
        dsimp only at hu_rel hv_rel
        rcases hs with rfl | rfl
        · simp only [Int.cast_one, one_mul] at hv_rel
          have hlo : (-1 : ℝ) < (n : ℝ) := by nlinarith [D.hb, hv₁.1, hv₁.2, hv₂.1, hv₂.2]
          have hhi : (n : ℝ) < (1 : ℝ) := by nlinarith [D.hb, hv₁.1, hv₁.2, hv₂.1, hv₂.2]
          have hlo' : (-1 : ℤ) < n := by exact_mod_cast hlo
          have hhi' : n < (1 : ℤ) := by exact_mod_cast hhi
          have hn0 : n = 0 := by omega
          subst hn0; simp at hv_rel; linarith
        · simp only [Int.cast_neg, Int.cast_one] at hu_rel
          exact absurd (by linarith : u₀ = (m : ℝ) * D.a) (hm m)
      let K := g ⁻¹' C ∩ Icc v_s (v_s + 2 * D.b)
      have hK_sub_Ico : K ⊆ Ico v_s (v_s + 2 * D.b) := by
        intro v hv
        refine ⟨hv.2.1, lt_of_le_of_ne hv.2.2 ?_⟩
        intro h_end
        have : g v_s ∈ C := by
          have hvC : g v ∈ C := hv.1
          rwa [h_end, hgv_per] at hvC
        exact hqsC this
      have hK_comp : IsCompact K := isCompact_Icc.inter_left (hC_closed.preimage hg_cont)
      have hK_img : g '' K = C := by
        apply Subset.antisymm
        · rintro q ⟨v, hv, rfl⟩
          exact hv.1
        · intro q hq
          have hqS : q ∈ g '' Ico v_s (v_s + 2 * D.b) := hg_surj.symm ▸ hsub hq
          rcases hqS with ⟨v, hv, rfl⟩
          exact ⟨v, ⟨hq, hv.1, hv.2.le⟩, rfl⟩
      exact closed_subarc_of_compact_inj_image hconn hg_cont inter_subset_right
        hK_comp hK_img (hg_inj.mono hK_sub_Ico)
  · -- Constant v₀ coordinate curve: g u = liouvilleProj D (u, v₀)
    let g : ℝ → LiouvilleSphere D := fun u => liouvilleProj D (u, v₀)
    have hg_cont : Continuous g :=
      continuous_quot_mk.comp (continuous_id.prodMk continuous_const)
    by_cases hn : ∃ n₀ : ℤ, v₀ = (n₀ : ℝ) * D.b
    · rcases hn with ⟨n₀, hv₀_eq⟩
      have hg_surj : g '' Icc (0 : ℝ) D.a = S := by
        rw [hS_eq]
        apply Subset.antisymm
        · rintro q ⟨u, _, rfl⟩
          exact ⟨u, rfl⟩
        · rintro q ⟨u, rfl⟩
          let m : ℤ := ⌊u / (2 * D.a)⌋
          let u₁ := u - 2 * (m : ℝ) * D.a
          have hu₁_def : u₁ = u - 2 * (m : ℝ) * D.a := rfl
          have h2a : 0 < 2 * D.a := by linarith [D.ha]
          have hu₁_lo : 0 ≤ u₁ := by
            have h1 : (m : ℝ) * (2 * D.a) ≤ u := (le_div_iff₀ h2a).mp (Int.floor_le (u / (2 * D.a)))
            linarith
          have hu₁_hi : u₁ < 2 * D.a := by
            have h2 : u < ((m : ℝ) + 1) * (2 * D.a) :=
              (div_lt_iff₀ h2a).mp (Int.lt_floor_add_one (u / (2 * D.a)))
            linarith
          by_cases hu₁_le : u₁ ≤ D.a
          · refine ⟨u₁, ⟨hu₁_lo, hu₁_le⟩, ?_⟩
            apply Quot.sound
            refine ⟨1, m, 0, Or.inl rfl, ?_, ?_⟩
            · dsimp only; simp only [u₁, Int.cast_one, one_mul]; ring
            · simp
          · push_neg at hu₁_le
            refine ⟨2 * D.a - u₁, ⟨by linarith, by linarith⟩, ?_⟩
            apply Quot.sound
            refine ⟨-1, m + 1, n₀, Or.inr rfl, ?_, ?_⟩
            · dsimp only; push_cast; simp only [u₁]; ring
            · dsimp only; simp only [hv₀_eq, Int.cast_neg, Int.cast_one]; ring
      have hg_inj : InjOn g (Icc (0 : ℝ) D.a) := by
        intro u₁ hu₁ u₂ hu₂ hEq
        rcases (liouvilleProj_eq_iff D).mp hEq with ⟨s, m, n, hs, hu_rel, _⟩
        dsimp only at hu_rel
        rcases hs with rfl | rfl
        · simp only [Int.cast_one, one_mul] at hu_rel
          have hlo : (-1 : ℝ) < (m : ℝ) := by nlinarith [D.ha, hu₁.1, hu₁.2, hu₂.1, hu₂.2]
          have hhi : (m : ℝ) < (1 : ℝ) := by nlinarith [D.ha, hu₁.1, hu₁.2, hu₂.1, hu₂.2]
          have hlo' : (-1 : ℤ) < m := by exact_mod_cast hlo
          have hhi' : m < (1 : ℤ) := by exact_mod_cast hhi
          have hm0 : m = 0 := by omega
          subst hm0; simp at hu_rel; linarith
        · simp only [Int.cast_neg, Int.cast_one] at hu_rel
          have hlo : (-1 : ℝ) < (m : ℝ) := by nlinarith [D.ha, hu₁.1, hu₁.2, hu₂.1, hu₂.2]
          have hhi : (m : ℝ) < (2 : ℝ) := by nlinarith [D.ha, hu₁.1, hu₁.2, hu₂.1, hu₂.2]
          have hlo' : (-1 : ℤ) < m := by exact_mod_cast hlo
          have hhi' : m < (2 : ℤ) := by exact_mod_cast hhi
          have hm01 : m = 0 ∨ m = 1 := by omega
          rcases hm01 with rfl | rfl
          · simp at hu_rel; linarith [hu₁.1, hu₂.1]
          · simp at hu_rel; linarith [hu₁.2, hu₂.2]
      let K := g ⁻¹' C ∩ Icc (0 : ℝ) D.a
      have hK_comp : IsCompact K := isCompact_Icc.inter_left (hC_closed.preimage hg_cont)
      have hK_img : g '' K = C := by
        apply Subset.antisymm
        · rintro q ⟨u, hu, rfl⟩
          exact hu.1
        · intro q hq
          have hqS : q ∈ g '' Icc (0 : ℝ) D.a := hg_surj.symm ▸ hsub hq
          rcases hqS with ⟨u, hu, rfl⟩
          exact ⟨u, ⟨hq, hu⟩, rfl⟩
      exact closed_subarc_of_compact_inj_image hconn hg_cont inter_subset_right
        hK_comp hK_img (hg_inj.mono inter_subset_right)
    · push_neg at hn
      have hC_ne : C ≠ S := hne_v v₀ hn hS_eq
      have hex : ∃ q ∈ S, q ∉ C := by
        by_contra h
        push_neg at h
        exact hC_ne (Subset.antisymm hsub h)
      rcases hex with ⟨q_s, hqsS, hqsC⟩
      rw [hS_eq] at hqsS
      rcases hqsS with ⟨u_s, rfl⟩
      have hgu_per : g (u_s + 2 * D.a) = g u_s := by
        symm
        apply Quot.sound
        refine ⟨1, 1, 0, Or.inl rfl, ?_, ?_⟩ <;> simp
      have hg_surj : g '' Ico u_s (u_s + 2 * D.a) = S := by
        rw [hS_eq]
        apply Subset.antisymm
        · rintro q ⟨u, _, rfl⟩
          exact ⟨u, rfl⟩
        · rintro q ⟨u, rfl⟩
          let m : ℤ := ⌊(u - u_s) / (2 * D.a)⌋
          let u' := u - 2 * (m : ℝ) * D.a
          have hu'_def : u' = u - 2 * (m : ℝ) * D.a := rfl
          have h2a : 0 < 2 * D.a := by linarith [D.ha]
          have hu'_lo : u_s ≤ u' := by
            have h1 : (m : ℝ) * (2 * D.a) ≤ u - u_s :=
              (le_div_iff₀ h2a).mp (Int.floor_le ((u - u_s) / (2 * D.a)))
            linarith
          have hu'_hi : u' < u_s + 2 * D.a := by
            have h2 : u - u_s < ((m : ℝ) + 1) * (2 * D.a) :=
              (div_lt_iff₀ h2a).mp (Int.lt_floor_add_one ((u - u_s) / (2 * D.a)))
            linarith
          refine ⟨u', ⟨hu'_lo, hu'_hi⟩, ?_⟩
          apply Quot.sound
          refine ⟨1, m, 0, Or.inl rfl, ?_, ?_⟩
          · dsimp only; simp only [u', Int.cast_one, one_mul]; ring
          · simp
      have hg_inj : InjOn g (Ico u_s (u_s + 2 * D.a)) := by
        intro u₁ hu₁ u₂ hu₂ hEq
        rcases (liouvilleProj_eq_iff D).mp hEq with ⟨s, m, n, hs, hu_rel, hv_rel⟩
        dsimp only at hu_rel hv_rel
        rcases hs with rfl | rfl
        · simp only [Int.cast_one, one_mul] at hu_rel
          have hlo : (-1 : ℝ) < (m : ℝ) := by nlinarith [D.ha, hu₁.1, hu₁.2, hu₂.1, hu₂.2]
          have hhi : (m : ℝ) < (1 : ℝ) := by nlinarith [D.ha, hu₁.1, hu₁.2, hu₂.1, hu₂.2]
          have hlo' : (-1 : ℤ) < m := by exact_mod_cast hlo
          have hhi' : m < (1 : ℤ) := by exact_mod_cast hhi
          have hm0 : m = 0 := by omega
          subst hm0; simp at hu_rel; linarith
        · simp only [Int.cast_neg, Int.cast_one] at hv_rel
          exact absurd (by linarith : v₀ = (n : ℝ) * D.b) (hn n)
      let K := g ⁻¹' C ∩ Icc u_s (u_s + 2 * D.a)
      have hK_sub_Ico : K ⊆ Ico u_s (u_s + 2 * D.a) := by
        intro u hu
        refine ⟨hu.2.1, lt_of_le_of_ne hu.2.2 ?_⟩
        intro h_end
        have : g u_s ∈ C := by
          have huC : g u ∈ C := hu.1
          rwa [h_end, hgu_per] at huC
        exact hqsC this
      have hK_comp : IsCompact K := isCompact_Icc.inter_left (hC_closed.preimage hg_cont)
      have hK_img : g '' K = C := by
        apply Subset.antisymm
        · rintro q ⟨u, hu, rfl⟩
          exact hu.1
        · intro q hq
          have hqS : q ∈ g '' Ico u_s (u_s + 2 * D.a) := hg_surj.symm ▸ hsub hq
          rcases hqS with ⟨u, hu, rfl⟩
          exact ⟨u, ⟨hq, hu.1, hu.2.le⟩, rfl⟩
      exact closed_subarc_of_compact_inj_image hconn hg_cont inter_subset_right
        hK_comp hK_img (hg_inj.mono hK_sub_Ico)

end CausticsLiouville
