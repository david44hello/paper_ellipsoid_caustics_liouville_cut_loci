-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CausticsLiouville.Defs
public import CausticsLiouville.LiouvilleSigns
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public noncomputable section

open Set MeasureTheory Filter Topology

namespace CausticsLiouville

private lemma neg_deriv_fun (f : ℝ → ℝ) :
    deriv (fun t => -f t) = fun t => -deriv f t := by
  funext t
  exact deriv.neg

private lemma neg_deriv_fun₂ (f : ℝ → ℝ) :
    deriv (deriv (fun t => -f t)) = fun t => -deriv (deriv f) t := by
  rw [neg_deriv_fun, neg_deriv_fun]

private def swappedData (D : LiouvilleSphereData) : LiouvilleSphereData where
  a := D.b
  b := D.a
  ha := D.hb
  hb := D.ha
  X := fun u => -D.Y u
  Y := fun v => -D.X v
  hX_anal := fun u hu => (D.hY_anal u hu).neg
  hY_anal := fun v hv => (D.hX_anal v hv).neg
  hX_even := by
    intro u
    rw [D.hY_even]
  hY_even := by
    intro v
    rw [D.hX_even]
  hX_per := by
    intro u
    rw [D.hY_per]
  hY_per := by
    intro v
    rw [D.hX_per]
  hX_zero := by simp [D.hY_zero]
  hY_zero := by simp [D.hX_zero]
  hX_pos := by
    intro u hu
    exact neg_pos.mpr (D.hY_neg u hu)
  hY_neg := by
    intro v hv
    exact neg_neg_of_pos (D.hX_pos v hv)
  hX_quad := by
    rw [neg_deriv_fun₂]
    exact neg_pos.mpr D.hY_quad
  hY_quad := by
    rw [neg_deriv_fun₂]
    exact neg_neg_of_pos D.hX_quad
  germRadius := D.germRadius
  hR_pos := D.hR_pos
  germCoeff := fun k => (-1 : ℝ) ^ (k + 1) * D.germCoeff k
  hX_series := by
    intro u hu
    convert (D.hY_series u hu).neg using 1
    funext k
    simp only [Pi.neg_apply, pow_succ]
    ring
  hY_series := by
    intro v hv
    convert (D.hX_series v hv).neg using 1
    funext k
    simp only [Pi.neg_apply, pow_succ]
    have h : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← mul_pow]
      simp
    calc
      _ = -(((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
          (D.germCoeff k * v ^ (2 * k))) := by ring
      _ = _ := by rw [h, one_mul]

private lemma swapped_raw (D : LiouvilleSphereData) (u v : ℝ) :
    liouvilleCurvRaw (swappedData D) u v = liouvilleCurvRaw D v u := by
  change
    ((deriv (fun s => -D.Y s) u) ^ 2 + (deriv (fun s => -D.X s) v) ^ 2) /
        (2 * (-D.Y u - -D.X v) ^ 3) -
      (deriv (deriv (fun s => -D.Y s)) u -
        deriv (deriv (fun s => -D.X s)) v) /
        (2 * (-D.Y u - -D.X v) ^ 2) = _
  rw [neg_deriv_fun₂, neg_deriv_fun₂, neg_deriv_fun, neg_deriv_fun]
  unfold liouvilleCurvRaw
  rw [show -D.Y u - -D.X v = D.X v - D.Y u by ring]
  rw [show -deriv (deriv D.Y) u - -deriv (deriv D.X) v =
    deriv (deriv D.X) v - deriv (deriv D.Y) u by ring]
  rw [neg_sq, neg_sq, add_comm]

private lemma swapped_branch_curv (D : LiouvilleSphereData) :
    liouvilleBranchCurv (swappedData D) = liouvilleBranchCurv D := by
  have h := (branch_germ_opposite_signs D).2.2.2.2.1
  have he : (fun u => liouvilleCurvRaw (swappedData D) u 0) =
      fun u => liouvilleCurvRaw D 0 u := by
    funext u
    exact swapped_raw D u 0
  unfold liouvilleBranchCurv at *
  rw [he]
  exact h.limUnder_eq

private lemma swapped_branch_coeff (D : LiouvilleSphereData) :
    liouvilleBranchLinearCoeff (swappedData D) = -liouvilleBranchLinearCoeff D := by
  have h := (branch_germ_opposite_signs D).2.2.2.2.2.2
  have he :
      (fun u => (liouvilleCurvRaw (swappedData D) u 0 -
        liouvilleBranchCurv (swappedData D)) / u ^ 2) =
      fun u => (liouvilleCurvRaw D 0 u - liouvilleBranchCurv D) / u ^ 2 := by
    funext u
    rw [swapped_raw, swapped_branch_curv]
  unfold liouvilleBranchLinearCoeff
  rw [he]
  exact h.limUnder_eq

private def swapQuot (a b : ℝ) :
    Quot (liouvilleRel a b) → Quot (liouvilleRel b a) :=
  Quot.lift (fun p => Quot.mk (liouvilleRel b a) (p.2, p.1)) (by
    intro p q h
    rcases h with ⟨s, m, n, hs, hu, hv⟩
    exact Quot.sound ⟨s, n, m, hs, hv, hu⟩)

private def swapEquiv (D : LiouvilleSphereData) :
    LiouvilleSphere D ≃ LiouvilleSphere (swappedData D) where
  toFun := swapQuot D.a D.b
  invFun := swapQuot D.b D.a
  left_inv := by
    intro p
    refine Quot.inductionOn p ?_
    rintro ⟨u, v⟩
    rfl
  right_inv := by
    intro p
    refine Quot.inductionOn p ?_
    rintro ⟨u, v⟩
    rfl

private lemma swap_proj (D : LiouvilleSphereData) (u v : ℝ) :
    swapEquiv D (liouvilleProj D (u, v)) =
      liouvilleProj (swappedData D) (v, u) := rfl

private lemma swap_proj_symm (D : LiouvilleSphereData) (u v : ℝ) :
    (swapEquiv D).symm (liouvilleProj (swappedData D) (u, v)) =
      liouvilleProj D (v, u) := rfl

private lemma swap_branch_iff (D : LiouvilleSphereData) (p : LiouvilleSphere D) :
    IsBranchPoint (swappedData D) (swapEquiv D p) ↔ IsBranchPoint D p := by
  constructor
  · rintro ⟨u, v, hp, hu, hv⟩
    refine ⟨v, u, ?_, hv, hu⟩
    apply (swapEquiv D).injective
    rw [swap_proj]
    exact hp
  · rintro ⟨u, v, hp, hu, hv⟩
    refine ⟨v, u, ?_, hv, hu⟩
    rw [← swap_proj, hp]

private lemma swap_critical_iff (D : LiouvilleSphereData) (p : LiouvilleSphere D) :
    IsCriticalPointK (swappedData D) (swapEquiv D p) ↔ IsCriticalPointK D p := by
  unfold IsCriticalPointK
  rw [swap_branch_iff, swapped_branch_coeff, neg_eq_zero]
  refine or_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · rintro ⟨u, v, hp, hu, hv⟩
    refine ⟨v, u, ?_, ?_, ?_⟩
    · apply (swapEquiv D).injective
      rw [swap_proj]
      exact hp
    · simpa only [swapped_raw] using hv
    · simpa only [swapped_raw] using hu
  · rintro ⟨u, v, hp, hu, hv⟩
    refine ⟨v, u, ?_, ?_, ?_⟩
    · rw [← swap_proj, hp]
    · simpa only [swapped_raw] using hv
    · simpa only [swapped_raw] using hu

private lemma swap_six (D : LiouvilleSphereData) (h : HasExactSixCriticalPoints D) :
    HasExactSixCriticalPoints (swappedData D) := by
  have he :
      {p : LiouvilleSphere (swappedData D) | IsCriticalPointK (swappedData D) p} =
      swapEquiv D '' {p : LiouvilleSphere D | IsCriticalPointK D p} := by
    ext p
    constructor
    · intro hp
      refine ⟨(swapEquiv D).symm p, ?_, (swapEquiv D).apply_symm_apply p⟩
      apply (swap_critical_iff D _).mp
      simpa using hp
    · rintro ⟨q, hq, rfl⟩
      exact (swap_critical_iff D q).mpr hq
  unfold HasExactSixCriticalPoints
  rw [he]
  refine ⟨h.1.image _, ?_⟩
  rw [Set.ncard_image_of_injective _ (swapEquiv D).injective]
  exact h.2

/-- Constructs the swapped `LiouvilleSphereData` (`a' = b, b' = a, X' = -Y, Y' = -X`)
and proves it preserves `HasExactSixCriticalPoints`. -/
theorem liouvilleData_swap_exists (D : LiouvilleSphereData) :
    ∃ D' : LiouvilleSphereData,
      IsSwappedLiouville D D' ∧
      (HasExactSixCriticalPoints D → HasExactSixCriticalPoints D') ∧
      liouvilleBranchLinearCoeff D' = -(liouvilleBranchLinearCoeff D) := by
  exact ⟨swappedData D, ⟨rfl, rfl, rfl, rfl⟩, swap_six D, swapped_branch_coeff D⟩

private def turnR (D : LiouvilleSphereData) (v : ℝ) : ℝ := -D.Y v

private lemma turnR_anal (D : LiouvilleSphereData) :
    AnalyticOnNhd ℝ (turnR D) univ :=
  fun v hv => (D.hY_anal v hv).neg

private lemma turnR_zero (D : LiouvilleSphereData) : turnR D 0 = 0 := by
  simp [turnR, D.hY_zero]

private lemma turnR_even (D : LiouvilleSphereData) (v : ℝ) :
    turnR D (-v) = turnR D v := by
  simp only [turnR, D.hY_even]

private lemma turnR_per (D : LiouvilleSphereData) (v : ℝ) :
    turnR D (v + D.b) = turnR D v := by
  simp only [turnR, D.hY_per]

private lemma turnR_deriv (D : LiouvilleSphereData) :
    deriv (turnR D) = fun v => -deriv D.Y v :=
  neg_deriv_fun D.Y

private lemma turnR_deriv₂ (D : LiouvilleSphereData) :
    deriv (deriv (turnR D)) = fun v => -deriv (deriv D.Y) v :=
  neg_deriv_fun₂ D.Y

private lemma turnR_deriv_zero (D : LiouvilleSphereData) :
    deriv (turnR D) 0 = 0 := by
  rw [turnR_deriv]
  have h := (liouville_even_periodic_derivs D).2.2.1 0
  simpa using congrArg Neg.neg h

private lemma turnR_deriv_end (D : LiouvilleSphereData) :
    deriv (turnR D) (D.b / 2) = 0 := by
  rw [turnR_deriv]
  have h := (liouville_even_periodic_derivs D).2.2.1 1
  simpa using congrArg Neg.neg h

private lemma turnX_deriv_zero (D : LiouvilleSphereData) :
    deriv D.X 0 = 0 := by
  simpa using (liouville_even_periodic_derivs D).2.1 0

private lemma turnR_quad (D : LiouvilleSphereData) :
    deriv (deriv (turnR D)) 0 = deriv (deriv D.X) 0 := by
  simp only [turnR_deriv₂, (branch_germ_opposite_signs D).2.2.1, neg_neg]

private lemma not_period_multiple {a t : ℝ} (ha : 0 < a)
    (ht : t ∈ Ioc (0 : ℝ) (a / 2)) (k : ℤ) :
    t ≠ k * a := by
  intro he
  have hk : (0 : ℝ) < (k : ℝ) := by
    by_contra! hn
    have := mul_nonpos_of_nonpos_of_nonneg hn ha.le
    linarith [ht.1]
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have hk₁ : (1 : ℤ) ≤ k := by omega
  have hk₂ : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk₁
  have := mul_le_mul_of_nonneg_right hk₂ ha.le
  linarith [ht.2]

private lemma turnR_pos (D : LiouvilleSphereData) {v : ℝ}
    (hv : v ∈ Ioc (0 : ℝ) (D.b / 2)) : 0 < turnR D v :=
  neg_pos.mpr (D.hY_neg v (not_period_multiple D.hb hv))

private lemma turnX_pos (D : LiouvilleSphereData) {u : ℝ}
    (hu : u ∈ Ioc (0 : ℝ) (D.a / 2)) : 0 < D.X u :=
  D.hX_pos u (not_period_multiple D.ha hu)

private lemma turnR_nonneg (D : LiouvilleSphereData) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) (D.b / 2)) : 0 ≤ turnR D v := by
  rcases hv.1.eq_or_lt with h | h
  · rw [← h, turnR_zero]
  · exact (turnR_pos D ⟨h, hv.2⟩).le

private lemma turnX_nonneg (D : LiouvilleSphereData) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (D.a / 2)) : 0 ≤ D.X u := by
  rcases hu.1.eq_or_lt with h | h
  · rw [← h, D.hX_zero]
  · exact (turnX_pos D ⟨h, hu.2⟩).le

private lemma analytic_deriv_all {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ) :
    AnalyticOnNhd ℝ (deriv f) univ := by
  intro x hx
  exact (hf x hx).deriv

private lemma analytic_diff_all {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ) :
    Differentiable ℝ f :=
  fun x => (hf x (mem_univ x)).differentiableAt

private lemma turn_mvt {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x) :
    ∃ z ∈ Ioo a b, f b - f a = deriv f z * (b - a) := by
  obtain ⟨z, hz, he⟩ := exists_deriv_eq_slope f hab
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (Ioo_subset_Icc_self hx)).differentiableWithinAt)
  refine ⟨z, hz, ?_⟩
  exact ((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he).symm

private lemma turn_increase {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hp : ∀ x ∈ Ioo a b, 0 < deriv f x) :
    f a < f b := by
  obtain ⟨z, hz, he⟩ := turn_mvt hab hf
  exact sub_pos.mp (he ▸ mul_pos (hp z hz) (sub_pos.mpr hab) :
    0 < f b - f a)

private lemma turn_increase_weak {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hp : ∀ x ∈ Ioo a b, 0 ≤ deriv f x) :
    f a ≤ f b := by
  rcases hab.eq_or_lt with rfl | hab
  · exact le_rfl
  obtain ⟨z, hz, he⟩ := turn_mvt hab hf
  have h := mul_nonneg (hp z hz) (sub_nonneg.mpr hab.le)
  rw [← he] at h
  exact sub_nonneg.mp h

private lemma turn_decrease_weak {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hp : ∀ x ∈ Ioo a b, deriv f x ≤ 0) :
    f b ≤ f a := by
  rcases hab.eq_or_lt with rfl | hab
  · exact le_rfl
  obtain ⟨z, hz, he⟩ := turn_mvt hab hf
  have h := mul_nonpos_of_nonpos_of_nonneg (hp z hz) (sub_nonneg.mpr hab.le)
  rw [← he] at h
  exact sub_nonpos.mp h

private lemma turn_second_min {f : ℝ → ℝ} {a b t : ℝ}
    (hab : a < b) (ht : t ∈ Icc a b)
    (hf : AnalyticOnNhd ℝ f univ)
    (hm : ∀ z ∈ Icc a b, f t ≤ f z) (hz : deriv f t = 0) :
    0 ≤ deriv (deriv f) t := by
  by_contra! hn
  have hf' := analytic_deriv_all hf
  have hc := (analytic_diff_all (analytic_deriv_all hf')).continuous.continuousAt
    (x := t)
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp
    (hc.eventually (gt_mem_nhds hn))
  by_cases htb : t < b
  · obtain ⟨y, hty, hy⟩ := exists_between
      (lt_min htb (show t < t + δ by linarith))
    have hyb := (lt_min_iff.mp hy).1
    have hyd := (lt_min_iff.mp hy).2
    obtain ⟨z, hz', he⟩ := turn_mvt (f := f) hty
      (fun x _ => analytic_diff_all hf x)
    obtain ⟨w, hw, he'⟩ := turn_mvt (f := deriv f) hz'.1
      (fun x _ => analytic_diff_all hf' x)
    have hwneg : deriv (deriv f) w < 0 := hd (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hw.1, hw.2, hz'.2])
    have hdz : deriv f z < 0 := by
      have := mul_neg_of_neg_of_pos hwneg (sub_pos.mpr hz'.1)
      linarith
    have := mul_neg_of_neg_of_pos hdz (sub_pos.mpr hty)
    linarith [hm y ⟨ht.1.trans hty.le, hyb.le⟩]
  · have hat : a < t := by linarith
    obtain ⟨y, hy, hyt⟩ := exists_between
      (max_lt hat (show t - δ < t by linarith))
    have hay := (max_lt_iff.mp hy).1
    have hyd := (max_lt_iff.mp hy).2
    obtain ⟨z, hz', he⟩ := turn_mvt (f := f) hyt
      (fun x _ => analytic_diff_all hf x)
    obtain ⟨w, hw, he'⟩ := turn_mvt (f := deriv f) hz'.2
      (fun x _ => analytic_diff_all hf' x)
    have hwneg : deriv (deriv f) w < 0 := hd (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hw.1, hw.2, hz'.1])
    have hdz : 0 < deriv f z := by
      have := mul_neg_of_neg_of_pos hwneg (sub_pos.mpr hz'.2)
      linarith
    have := mul_pos hdz (sub_pos.mpr hyt)
    linarith [hm y ⟨hay.le, hyt.le.trans ht.2⟩]

private lemma turn_second_max {f : ℝ → ℝ} {a b t : ℝ}
    (hab : a < b) (ht : t ∈ Icc a b)
    (hf : AnalyticOnNhd ℝ f univ)
    (hm : ∀ z ∈ Icc a b, f z ≤ f t) (hz : deriv f t = 0) :
    deriv (deriv f) t ≤ 0 := by
  have h := turn_second_min (f := fun x => -f x) hab ht
    (fun x hx => (hf x hx).neg)
    (fun z hz' => neg_le_neg (hm z hz'))
    (by simp only [neg_deriv_fun, hz, neg_zero])
  rw [neg_deriv_fun₂] at h
  exact neg_nonneg.mp h

private def turnAxis (f : ℝ → ℝ) (c t : ℝ) : ℝ :=
  (deriv f t) ^ 2 / (2 * f t ^ 3) -
    (deriv (deriv f) t + c) / (2 * f t ^ 2)

private lemma turnAxis_diff {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    (c : ℝ) {t : ℝ} (ht : 0 < f t) :
    DifferentiableAt ℝ (turnAxis f c) t := by
  have h₀ := analytic_diff_all hf t
  have h₁ := analytic_diff_all (analytic_deriv_all hf) t
  have h₂ := analytic_diff_all (analytic_deriv_all (analytic_deriv_all hf)) t
  unfold turnAxis
  have hd₃ : 2 * f t ^ 3 ≠ 0 := by positivity
  have hd₂ : 2 * f t ^ 2 ≠ 0 := by positivity
  exact ((h₁.pow 2).div ((differentiableAt_const (2 : ℝ)).mul (h₀.pow 3))
    hd₃).sub
    ((h₂.add_const c).div ((differentiableAt_const (2 : ℝ)).mul (h₀.pow 2))
      hd₂)

private lemma turnAxis_R (D : LiouvilleSphereData) :
    turnAxis (turnR D) (deriv (deriv D.X) 0) =
      fun v => liouvilleCurvRaw D 0 v := by
  funext v
  unfold turnAxis liouvilleCurvRaw
  rw [turnR_deriv₂, turnR_deriv, D.hX_zero, turnX_deriv_zero]
  simp only [turnR, neg_sq, zero_pow (by decide : 2 ≠ 0), zero_add, zero_sub]
  rw [show -deriv (deriv D.Y) v + deriv (deriv D.X) 0 =
    deriv (deriv D.X) 0 - deriv (deriv D.Y) v by ring]

private lemma turnAxis_X (D : LiouvilleSphereData) :
    turnAxis D.X (deriv (deriv D.X) 0) =
      fun u => liouvilleCurvRaw D u 0 := by
  funext u
  have hy : deriv D.Y 0 = 0 := by
    simpa using (liouville_even_periodic_derivs D).2.2.1 0
  unfold turnAxis liouvilleCurvRaw
  rw [D.hY_zero, hy, (branch_germ_opposite_signs D).2.2.1]
  simp

private lemma turnAxis_strict {f : ℝ → ℝ} {c b : ℝ}
    (hf : AnalyticOnNhd ℝ f univ)
    (hp : ∀ t ∈ Ioc (0 : ℝ) b, 0 < f t)
    (hk : ∀ t ∈ Ioo (0 : ℝ) b, 0 < deriv (turnAxis f c) t)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ b) :
    turnAxis f c s < turnAxis f c t := by
  apply turn_increase hst
  · intro x hx
    exact turnAxis_diff hf c (hp x ⟨hs.trans_le hx.1, hx.2.trans ht⟩)
  · intro x hx
    exact hk x ⟨hs.trans hx.1, hx.2.trans_le ht⟩

private lemma turnAxis_stationary {f : ℝ → ℝ} {c t : ℝ}
    (ht : deriv f t = 0) :
    turnAxis f c t = -(deriv (deriv f) t + c) / (2 * f t ^ 2) := by
  unfold turnAxis
  rw [ht]
  simp only [zero_pow (by decide : 2 ≠ 0), zero_div, zero_sub, neg_div]

private lemma turnAxis_upper {f : ℝ → ℝ} {c t : ℝ}
    (hp : 0 < f t) (ht : deriv f t = 0)
    (h₂ : 0 ≤ deriv (deriv f) t) :
    turnAxis f c t ≤ -c / (2 * f t ^ 2) := by
  rw [turnAxis_stationary ht]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma turnAxis_lower {f : ℝ → ℝ} {c t : ℝ}
    (hp : 0 < f t) (ht : deriv f t = 0)
    (h₂ : deriv (deriv f) t ≤ 0) :
    -c / (2 * f t ^ 2) ≤ turnAxis f c t := by
  rw [turnAxis_stationary ht]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma turnAxis_force {f : ℝ → ℝ} {c t R : ℝ}
    (hc : 0 < c) (hp : 0 < f t) (hR : 0 < R) (hle : f t ≤ R)
    (hk : turnAxis f c t < -c / (2 * R ^ 2)) :
    -(2 * c / R) * (R - f t) < deriv (deriv f) t := by
  have hs : 0 ≤ (deriv f t) ^ 2 / (2 * f t ^ 3) := by positivity
  have h : -(deriv (deriv f) t + c) / (2 * f t ^ 2) <
      -c / (2 * R ^ 2) := by
    unfold turnAxis at hk
    rw [neg_div]
    linarith
  have h' := (div_lt_div_iff₀ (by positivity : 0 < 2 * f t ^ 2)
    (by positivity : 0 < 2 * R ^ 2)).mp h
  have h'' : c * (f t ^ 2 - R ^ 2) < deriv (deriv f) t * R ^ 2 := by
    linarith
  have hsq : 0 ≤ c * (R - f t) ^ 2 := by positivity
  have h₃ : -(2 * c) * (R - f t) * R <
      deriv (deriv f) t * R ^ 2 := by
    nlinarith
  apply (mul_lt_mul_iff_left₀ (show 0 < R ^ 2 by positivity)).mp
  calc
    _ = -(2 * c) * (R - f t) * R := by field_simp
    _ < _ := h₃

private lemma stationary_is_global_max_to_left {f : ℝ → ℝ} {c b t : ℝ}
    (hf : AnalyticOnNhd ℝ f univ) (hc : 0 < c)
    (hz : f 0 = 0)
    (hp : ∀ s ∈ Ioc (0 : ℝ) b, 0 < f s)
    (hk : ∀ s ∈ Ioo (0 : ℝ) b, 0 < deriv (turnAxis f c) s)
    (ht : t ∈ Ioc (0 : ℝ) b)
    (hdt : deriv f t = 0) (h₂t : 0 ≤ deriv (deriv f) t) :
    ∀ s ∈ Icc (0 : ℝ) t, f s ≤ f t := by
  intro s hs
  by_contra! hst
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr ht.1.le) (analytic_diff_all hf).continuous.continuousOn
  have hmgt : f t < f m := hst.trans_le (hmax hs)
  have hm₀ : 0 < m := by
    rcases hm.1.eq_or_lt with he | he
    · rw [← he, hz] at hmgt
      exact False.elim ((hp t ht).not_gt hmgt)
    · exact he
  have hmt : m < t := by
    rcases hm.2.eq_or_lt with he | he
    · rw [he] at hmgt
      exact False.elim (lt_irrefl _ hmgt)
    · exact he
  have hl : IsLocalMax f m :=
    hmax.isLocalMax (Icc_mem_nhds hm₀ hmt)
  have hdm := hl.deriv_eq_zero
  have h₂m := turn_second_max ht.1 hm hf (fun z h => hmax h) hdm
  have hpm := hp m ⟨hm₀, hm.2.trans ht.2⟩
  have hpt := hp t ht
  have hkm := turnAxis_lower (c := c) hpm hdm h₂m
  have hkt := turnAxis_upper (c := c) hpt hdt h₂t
  have hinc := turnAxis_strict hf hp hk hm₀ hmt ht.2
  have hden : -c / (2 * f t ^ 2) ≤ -c / (2 * f m ^ 2) := by
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * f t ^ 2)
      (by positivity : 0 < 2 * f m ^ 2)).mpr
    have hsq : f t ^ 2 ≤ f m ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsq hc.le]
  exact (not_lt_of_ge (hkt.trans (hden.trans hkm))) hinc

private lemma turn_no_flat_endpoint {f : ℝ → ℝ} {t M : ℝ}
    (hf : AnalyticOnNhd ℝ f univ) (ht : 0 < t) (hM : 0 < M)
    (hz : deriv f t = 0)
    (hmax : ∀ s ∈ Icc (0 : ℝ) t, f s ≤ f t)
    (hforce : ∀ s ∈ Ioo (0 : ℝ) t,
      -M * (f t - f s) < deriv (deriv f) s) :
    False := by
  have hf' := analytic_deriv_all hf
  have hd : ∃ δ : ℝ, 0 < δ ∧ δ < t ∧ M * δ ^ 2 < 1 := by
    have hc : ContinuousAt (fun x : ℝ => M * x ^ 2) 0 := by fun_prop
    have he : ∀ᶠ x in 𝓝[>] (0 : ℝ), M * x ^ 2 < 1 :=
      (hc.eventually (gt_mem_nhds (by norm_num :
        M * (0 : ℝ) ^ 2 < 1))).filter_mono nhdsWithin_le_nhds
    have he' : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < t :=
      (gt_mem_nhds ht).filter_mono nhdsWithin_le_nhds
    have he₀ : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
    exact (he₀.and (he'.and he)).exists
  obtain ⟨δ, hδ, hδt, hsmall⟩ := hd
  let a := t - δ
  have ha : 0 < a := sub_pos.mpr hδt
  have hat : a < t := sub_lt_self _ hδ
  obtain ⟨m, hm, hmax'⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hat.le) (analytic_diff_all hf').continuous.continuousOn
  have hq : 0 ≤ deriv f m := by
    have := hmax' (show t ∈ Icc a t from ⟨hat.le, le_rfl⟩)
    simpa [hz] using this
  have hbound : ∀ x ∈ Icc a t, f t - f x ≤ deriv f m * δ := by
    intro x hx
    rcases hx.2.eq_or_lt with he | he
    · rw [he, sub_self]
      exact mul_nonneg hq hδ.le
    obtain ⟨z, hz', he'⟩ := turn_mvt (f := f) he
      (fun y _ => analytic_diff_all hf y)
    rw [he']
    have hzm := hmax' (show z ∈ Icc a t from
      ⟨hx.1.trans hz'.1.le, hz'.2.le⟩)
    apply le_trans (mul_le_mul_of_nonneg_right hzm (sub_nonneg.mpr he.le))
    apply mul_le_mul_of_nonneg_left _ hq
    dsimp [a] at hx
    linarith [hx.1]
  have hpos : 0 < deriv f m := by
    by_contra! hn
    have heq : deriv f m = 0 := le_antisymm hn hq
    obtain ⟨z, hz', he⟩ := turn_mvt (f := deriv f) hat
      (fun x _ => analytic_diff_all hf' x)
    have hzt : z ∈ Icc a t := ⟨hz'.1.le, hz'.2.le⟩
    have h₁ := hbound z hzt
    rw [heq, zero_mul] at h₁
    have h₂ := hmax z ⟨ha.le.trans hz'.1.le, hz'.2.le⟩
    have h₃ := hforce z ⟨ha.trans hz'.1, hz'.2⟩
    rw [show f t - f z = 0 by linarith, mul_zero] at h₃
    have hz₀ : 0 < z := ha.trans hz'.1
    have hmz : ∀ x ∈ Icc (0 : ℝ) t, f x ≤ f z := by
      intro x hx
      exact (hmax x hx).trans (sub_nonpos.mp h₁)
    have hlocal : IsLocalMax f z := by
      filter_upwards [Icc_mem_nhds hz₀ hz'.2] with x hx
      exact hmz x hx
    exact h₃.not_ge (turn_second_max ht ⟨hz₀.le, hz'.2.le⟩ hf hmz
      hlocal.deriv_eq_zero)
  have hmt : m < t := by
    rcases hm.2.eq_or_lt with he | he
    · rw [he, hz] at hpos
      exact False.elim (lt_irrefl _ hpos)
    · exact he
  obtain ⟨z, hz', he⟩ := turn_mvt (f := deriv f) hmt
    (fun x _ => analytic_diff_all hf' x)
  have hzt : z ∈ Icc a t := ⟨hm.1.trans hz'.1.le, hz'.2.le⟩
  have hfz := hforce z ⟨ha.trans_le hzt.1, hz'.2⟩
  have hb := hbound z hzt
  have h₁ : -(M * (deriv f m * δ)) < deriv (deriv f) z := by
    have := mul_le_mul_of_nonneg_left hb hM.le
    linarith
  have h₂ := mul_lt_mul_of_pos_right h₁ (sub_pos.mpr hmt)
  rw [← he, hz, zero_sub] at h₂
  have h₃ : t - m ≤ δ := by
    dsimp [a] at hm
    linarith [hm.1]
  have h₄ := mul_le_mul_of_nonneg_left h₃
    (show 0 ≤ M * (deriv f m * δ) by positivity)
  have h₅ := mul_lt_mul_of_pos_right hsmall hpos
  nlinarith

private lemma turn_stationary_second_neg {f : ℝ → ℝ} {c b : ℝ}
    (hf : AnalyticOnNhd ℝ f univ) (hc : 0 < c)
    (hz : f 0 = 0)
    (hp : ∀ s ∈ Ioc (0 : ℝ) b, 0 < f s)
    (hk : ∀ s ∈ Ioo (0 : ℝ) b, 0 < deriv (turnAxis f c) s)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) b) (hdt : deriv f t = 0) :
    deriv (deriv f) t < 0 := by
  by_contra! h₂
  have hpt := hp t ht
  have hm := stationary_is_global_max_to_left hf hc hz hp hk ht hdt h₂
  apply turn_no_flat_endpoint hf ht.1 (show 0 < 2 * c / f t by positivity) hdt hm
  intro s hs
  have hps := hp s ⟨hs.1, hs.2.le.trans ht.2⟩
  exact turnAxis_force hc hps hpt (hm s (Ioo_subset_Icc_self hs))
    ((turnAxis_strict hf hp hk hs.1 hs.2 ht.2).trans_le
      (turnAxis_upper hpt hdt h₂))

private lemma turn_interior_positive {f : ℝ → ℝ} {c b : ℝ}
    (hf : AnalyticOnNhd ℝ f univ) (hc : 0 < c)
    (hz : f 0 = 0) (hend : deriv f b = 0)
    (hp : ∀ s ∈ Ioc (0 : ℝ) b, 0 < f s)
    (hk : ∀ s ∈ Ioo (0 : ℝ) b, 0 < deriv (turnAxis f c) s) :
    ∀ s ∈ Ioo (0 : ℝ) b, 0 < deriv f s := by
  intro s hs
  by_contra! hn
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hs.2.le) (analytic_diff_all hf).continuous.continuousOn
  have hdm : deriv f m = 0 := by
    rcases hm.2.eq_or_lt with he | he
    · rw [he]
      exact hend
    rcases hm.1.eq_or_lt with he' | he'
    · rw [← he']
      apply le_antisymm hn
      by_contra! hneg
      have hc' := (analytic_diff_all (analytic_deriv_all hf)).continuous.continuousAt
        (x := s)
      obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp
        (hc'.eventually (gt_mem_nhds hneg))
      obtain ⟨y, hsy, hy⟩ := exists_between
        (lt_min hs.2 (show s < s + δ by linarith))
      obtain ⟨z, hz', heq⟩ := turn_mvt (f := f) hsy
        (fun x _ => analytic_diff_all hf x)
      have hdz : deriv f z < 0 := hd (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hz'.1, hz'.2, (lt_min_iff.mp hy).2])
      have h₁ := mul_neg_of_neg_of_pos hdz (sub_pos.mpr hsy)
      have h₂ : f m ≤ f y := hmin (show y ∈ Icc s b from
        ⟨hsy.le, (lt_min_iff.mp hy).1.le⟩)
      rw [← he'] at h₂
      linarith
    · exact (hmin.isLocalMin (Icc_mem_nhds he' he)).deriv_eq_zero
  have h₂ := turn_second_min hs.2 hm hf (fun z h => hmin h) hdm
  have h₃ := turn_stationary_second_neg hf hc hz hp hk
    (t := m) ⟨hs.1.trans_le hm.1, hm.2⟩ hdm
  exact h₂.not_gt h₃

private lemma turn_fold {f : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (he : ∀ x, f (-x) = f x) (hper : ∀ x, f (x + p) = f x)
    (t : ℝ) :
    ∃ z ∈ Icc (0 : ℝ) (p / 2),
      (∀ h : ℝ, f (t + h) = f (z + h)) ∨
      (∀ h : ℝ, f (t + h) = f (z - h)) := by
  let k : ℤ := ⌊t / p⌋
  let w := t - (k : ℝ) * p
  have hk : (k : ℝ) ≤ t / p := Int.floor_le _
  have hk' : t / p < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hw : 0 ≤ w := sub_nonneg.mpr ((le_div_iff₀ hp).mp hk)
  have hw' : w < p := by
    have := (div_lt_iff₀ hp).mp hk'
    dsimp [w]
    linarith
  have hperiod : Function.Periodic f p := hper
  have hperiod' : Function.Periodic f ((k : ℝ) * p) := by
    simpa only [zsmul_eq_mul] using hperiod.zsmul k
  have hshift : ∀ h, f (t + h) = f (w + h) := by
    intro h
    rw [show t + h = w + h + (k : ℝ) * p by dsimp [w]; ring]
    exact hperiod' _
  by_cases h : w ≤ p / 2
  · exact ⟨w, ⟨hw, h⟩, Or.inl hshift⟩
  · refine ⟨p - w, ⟨by linarith, by linarith⟩, Or.inr ?_⟩
    intro x
    rw [hshift, show p - w - x = -(w + x) + p by ring, hper, he]

private lemma turn_fold_value {f : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (he : ∀ x, f (-x) = f x) (hper : ∀ x, f (x + p) = f x)
    (t : ℝ) :
    ∃ z ∈ Icc (0 : ℝ) (p / 2), f t = f z := by
  obtain ⟨z, hz, h | h⟩ := turn_fold hp he hper t
  · exact ⟨z, hz, by simpa using h 0⟩
  · exact ⟨z, hz, by simpa using h 0⟩

/-- **One monotone coordinate without curvature sign assumption (Section 4.3)**:
if `HasExactSixCriticalPoints D`, `K_u(u, 0) < 0` on `(0, a/2)`, and `K_v(0, v) > 0` on `(0, b/2)`,
then `r(v) = -D.Y(v)` satisfies `r'(v) > 0` on `(0, b/2)`, `r''(b/2) < 0`, and `r(v) ≤ r(b/2)`
for all `v`. -/
theorem prop_turn_monotone_r (D : LiouvilleSphereData)
    (hSix : HasExactSixCriticalPoints D)
    (hKu0 : ∀ u ∈ Ioo (0 : ℝ) (D.a / 2), deriv (fun u' => liouvilleCurvRaw D u' 0) u < 0)
    (hKv0 : ∀ v ∈ Ioo (0 : ℝ) (D.b / 2), 0 < deriv (fun v' => liouvilleCurvRaw D 0 v') v) :
    (∀ v ∈ Ioo (0 : ℝ) (D.b / 2), 0 < deriv (fun s => -D.Y s) v) ∧
    deriv (deriv (fun s => -D.Y s)) (D.b / 2) < 0 ∧
    (∀ v : ℝ, -D.Y v ≤ -D.Y (D.b / 2)) := by
  have hb := half_pos D.hb
  have hp : ∀ t ∈ Ioc (0 : ℝ) (D.b / 2), 0 < turnR D t :=
    fun _ ht => turnR_pos D ht
  have hk : ∀ t ∈ Ioo (0 : ℝ) (D.b / 2),
      0 < deriv (turnAxis (turnR D) (deriv (deriv D.X) 0)) t := by
    rw [turnAxis_R]
    exact hKv0
  have hpos := turn_interior_positive (turnR_anal D) D.hX_quad
    (turnR_zero D) (turnR_deriv_end D) hp hk
  have hneg := turn_stationary_second_neg (turnR_anal D) D.hX_quad
    (turnR_zero D) hp hk (t := D.b / 2) ⟨hb, le_rfl⟩ (turnR_deriv_end D)
  refine ⟨hpos, hneg, ?_⟩
  intro v
  change turnR D v ≤ turnR D (D.b / 2)
  obtain ⟨z, hz, he⟩ := turn_fold_value D.hb (turnR_even D) (turnR_per D) v
  rw [he]
  apply turn_increase_weak hz.2
  · exact fun x _ => analytic_diff_all (turnR_anal D) x
  · intro x hx
    exact (hpos x ⟨hz.1.trans_lt hx.1, hx.2⟩).le

private def turnK (f g : ℝ → ℝ) (u v : ℝ) : ℝ :=
  ((deriv f u) ^ 2 + (deriv g v) ^ 2) / (2 * (f u + g v) ^ 3) -
    (deriv (deriv f) u + deriv (deriv g) v) / (2 * (f u + g v) ^ 2)

private def turnN (f g : ℝ → ℝ) (u v : ℝ) : ℝ :=
  deriv (deriv (deriv f)) u * (f u + g v) ^ 2 -
    2 * deriv f u * (2 * deriv (deriv f) u + deriv (deriv g) v) *
      (f u + g v) +
    3 * deriv f u * ((deriv f u) ^ 2 + (deriv g v) ^ 2)

private def turnP (f g : ℝ → ℝ) (u v : ℝ) : ℝ :=
  turnN f g u v / (2 * (f u + g v) ^ 2)

private lemma turnK_raw (D : LiouvilleSphereData) (u v : ℝ) :
    turnK D.X (turnR D) u v = liouvilleCurvRaw D u v := by
  unfold turnK liouvilleCurvRaw
  rw [turnR_deriv₂, turnR_deriv]
  simp only [turnR, neg_sq, sub_eq_add_neg]

private lemma turnK_comm (f g : ℝ → ℝ) (u v : ℝ) :
    turnK f g u v = turnK g f v u := by
  unfold turnK
  rw [add_comm (f u), add_comm ((deriv f u) ^ 2),
    add_comm (deriv (deriv f) u)]

private lemma turnK_diff {f g : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f univ)
    {u v : ℝ} (hd : 0 < f u + g v) :
    DifferentiableAt ℝ (fun x => turnK f g x v) u := by
  have h₀ := analytic_diff_all hf u
  have h₁ := analytic_diff_all (analytic_deriv_all hf) u
  have h₂ := analytic_diff_all (analytic_deriv_all (analytic_deriv_all hf)) u
  unfold turnK
  have hd₃ : 2 * (f u + g v) ^ 3 ≠ 0 := by positivity
  have hd₂ : 2 * (f u + g v) ^ 2 ≠ 0 := by positivity
  exact (((h₁.pow 2).add_const ((deriv g v) ^ 2)).div
    ((differentiableAt_const (2 : ℝ)).mul ((h₀.add_const (g v)).pow 3))
    hd₃).sub
    ((h₂.add_const (deriv (deriv g) v)).div
      ((differentiableAt_const (2 : ℝ)).mul ((h₀.add_const (g v)).pow 2))
      hd₂)

set_option maxHeartbeats 800000 in
private lemma turnP_eq {f g : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f univ)
    {u v : ℝ} (hd : 0 < f u + g v) :
    turnP f g u v =
      -(f u + g v) ^ 2 * deriv (fun x => turnK f g x v) u := by
  have h₀ := (analytic_diff_all hf u).hasDerivAt
  have h₁ := (analytic_diff_all (analytic_deriv_all hf) u).hasDerivAt
  have h₂ := (analytic_diff_all (analytic_deriv_all (analytic_deriv_all hf)) u).hasDerivAt
  have h := ((((h₁.pow 2).add_const ((deriv g v) ^ 2)).div
    (((h₀.add_const (g v)).pow 3).const_mul 2)
    (by positivity : 2 * (f u + g v) ^ 3 ≠ 0)).sub
    ((h₂.add_const (deriv (deriv g) v)).div
      (((h₀.add_const (g v)).pow 2).const_mul 2)
      (by positivity : 2 * (f u + g v) ^ 2 ≠ 0)))
  have h' : HasDerivAt (fun x => turnK f g x v) _ u := h
  rw [h'.deriv]
  unfold turnP turnN
  norm_num
  field_simp
  ring

set_option maxHeartbeats 800000 in
private lemma turnP_cross {f g : ℝ → ℝ}
    (hg : AnalyticOnNhd ℝ g univ)
    {u v : ℝ} (hd : 0 < f u + g v) :
    HasDerivAt (turnP f g u)
      (-2 * deriv f u * turnP g f v u / (f u + g v)) v := by
  have h₀ := (analytic_diff_all hg v).hasDerivAt
  have h₁ := (analytic_diff_all (analytic_deriv_all hg) v).hasDerivAt
  have h₂ := (analytic_diff_all (analytic_deriv_all (analytic_deriv_all hg)) v).hasDerivAt
  have hd₀ := h₀.const_add (f u)
  have hn := (((hd₀.pow 2).const_mul (deriv (deriv (deriv f)) u)).sub
    (((h₂.const_add (2 * deriv (deriv f) u)).const_mul
      (2 * deriv f u)).mul hd₀)).add
    (((h₁.pow 2).const_add ((deriv f u) ^ 2)).const_mul (3 * deriv f u))
  have hp := hn.div ((hd₀.pow 2).const_mul 2)
    (by positivity : 2 * (f u + g v) ^ 2 ≠ 0)
  unfold turnP turnN
  convert hp using 1
  rw [add_comm (g v) (f u)]
  norm_num
  field_simp
  ring

private lemma turnN_cont {f g : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f univ) (hg : AnalyticOnNhd ℝ g univ) :
    Continuous (fun p : ℝ × ℝ => turnN f g p.1 p.2) := by
  have hf₀ := (analytic_diff_all hf).continuous
  have hf₁ := (analytic_diff_all (analytic_deriv_all hf)).continuous
  have hf₂ := (analytic_diff_all (analytic_deriv_all (analytic_deriv_all hf))).continuous
  have hf₃ := (analytic_diff_all
    (analytic_deriv_all (analytic_deriv_all (analytic_deriv_all hf)))).continuous
  have hg₀ := (analytic_diff_all hg).continuous
  have hg₁ := (analytic_diff_all (analytic_deriv_all hg)).continuous
  have hg₂ := (analytic_diff_all (analytic_deriv_all (analytic_deriv_all hg))).continuous
  unfold turnN
  fun_prop

private lemma turnP_pos_iff {f g : ℝ → ℝ} {u v : ℝ} (hd : 0 < f u + g v) :
    0 < turnP f g u v ↔ 0 < turnN f g u v := by
  unfold turnP
  exact div_pos_iff_of_pos_right (by positivity)

private lemma turnP_neg_iff {f g : ℝ → ℝ} {u v : ℝ} (hd : 0 < f u + g v) :
    turnP f g u v < 0 ↔ turnN f g u v < 0 := by
  unfold turnP
  rw [div_lt_iff₀ (by positivity), zero_mul]

private lemma turnP_R_bottom (D : LiouvilleSphereData)
    (hKv0 : ∀ v ∈ Ioo (0 : ℝ) (D.b / 2),
      0 < deriv (fun v' => liouvilleCurvRaw D 0 v') v)
    {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) (D.b / 2)) :
    turnP (turnR D) D.X v 0 < 0 := by
  have hd : 0 < turnR D v + D.X 0 := by
    rw [D.hX_zero, add_zero]
    exact turnR_pos D ⟨hv.1, hv.2.le⟩
  rw [turnP_eq (turnR_anal D) hd]
  have he : (fun x => turnK (turnR D) D.X x 0) =
      fun x => liouvilleCurvRaw D 0 x := by
    funext x
    rw [turnK_comm, turnK_raw]
  rw [he]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (hKv0 v hv)

private lemma turnP_X_bottom (D : LiouvilleSphereData)
    (hKu0 : ∀ u ∈ Ioo (0 : ℝ) (D.a / 2),
      deriv (fun u' => liouvilleCurvRaw D u' 0) u < 0)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) (D.a / 2)) :
    0 < turnP D.X (turnR D) u 0 := by
  have hd : 0 < D.X u + turnR D 0 := by
    rw [turnR_zero, add_zero]
    exact turnX_pos D ⟨hu.1, hu.2.le⟩
  rw [turnP_eq D.hX_anal hd]
  simp only [turnK_raw]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos (by positivity)) (hKu0 u hu)

private lemma turnP_X_top_ne (D : LiouvilleSphereData)
    (hSix : HasExactSixCriticalPoints D)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) (D.a / 2)) :
    turnN D.X (turnR D) u (D.b / 2) ≠ 0 := by
  have hx := turnX_pos D (u := u) ⟨hu.1, hu.2.le⟩
  have hy := turnR_pos D (v := D.b / 2) ⟨half_pos D.hb, le_rfl⟩
  have hd : 0 < D.X u + turnR D (D.b / 2) := add_pos hx hy
  have hh := (six_grid_points_exhaust_critical D hSix).2.2.2.1 u hu
  intro h
  have he := turnP_eq D.hX_anal hd
  simp only [turnK_raw, turnP, h, zero_div] at he
  exact (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hd.ne')) hh) he.symm

private def turnW (f : ℝ → ℝ) (c t : ℝ) : ℝ :=
  ((deriv f t) ^ 2 - 2 * c * f t) / f t ^ 2

private def turnH (f : ℝ → ℝ) (c t : ℝ) : ℝ :=
  turnW f c t + 4 * f t * turnAxis f c t

set_option maxHeartbeats 400000 in
private lemma turnW_deriv {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    {c t : ℝ} (ht : 0 < f t) :
    HasDerivAt (turnW f c) (-4 * deriv f t * turnAxis f c t) t := by
  have h₀ := (analytic_diff_all hf t).hasDerivAt
  have h₁ := (analytic_diff_all (analytic_deriv_all hf) t).hasDerivAt
  have h := ((h₁.pow 2).sub (h₀.const_mul (2 * c))).div
    (h₀.pow 2) (pow_ne_zero 2 ht.ne')
  unfold turnW turnAxis
  convert h using 1
  norm_num
  field_simp
  ring

private lemma turnH_deriv {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    {c t : ℝ} (ht : 0 < f t) :
    HasDerivAt (turnH f c) (4 * f t * deriv (turnAxis f c) t) t := by
  have h₀ := (analytic_diff_all hf t).hasDerivAt
  have hk := (turnAxis_diff hf c ht).hasDerivAt
  have h := (turnW_deriv (c := c) hf ht).add ((h₀.const_mul 4).mul hk)
  unfold turnH
  convert h using 1
  ring

private lemma turnH_formula {f : ℝ → ℝ} {c t : ℝ} (ht : 0 < f t) :
    turnH f c t =
      (deriv (deriv f) t - c) / f t + 6 * f t * turnAxis f c t := by
  unfold turnH turnW turnAxis
  field_simp
  ring

private lemma turn_integrate_limit {F G : ℝ → ℝ} (n : ℕ) {L : ℝ}
    (hd : ∀ t, HasDerivAt F (G t) t) (hz : F 0 = 0)
    (h : Tendsto (fun t => G t / t ^ n) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    Tendsto (fun t => F t / t ^ (n + 1)) (𝓝[>] (0 : ℝ))
      (𝓝 (L / ((n : ℝ) + 1))) := by
  have hp (a t : ℝ) : HasDerivAt (fun x : ℝ => a * x ^ (n + 1))
      (a * ((n : ℝ) + 1) * t ^ n) t := by
    have hh := ((hasDerivAt_id' t).pow (n + 1)).const_mul a
    simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
      mul_one, mul_assoc, Pi.pow_apply] using hh
  have hn : 0 < (n : ℝ) + 1 := by positivity
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    have ha' := (lt_div_iff₀ hn).mp ha
    obtain ⟨δ, hδ, hd'⟩ := Metric.mem_nhdsWithin_iff.mp
      (show {t : ℝ | a * ((n : ℝ) + 1) < G t / t ^ n} ∈
        𝓝[>] (0 : ℝ) from h.eventually (lt_mem_nhds ha'))
    filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds hδ).filter_mono
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)] with t ht htδ
    change 0 < t at ht
    change t < δ at htδ
    apply (lt_div_iff₀ (pow_pos ht (n + 1))).mpr
    have hi : F 0 - a * (0 : ℝ) ^ (n + 1) <
        F t - a * t ^ (n + 1) := by
      apply turn_increase (f := fun x => F x - a * x ^ (n + 1)) ht
      · intro x _
        exact ((hd x).sub (hp a x)).differentiableAt
      · intro x hx
        have hdiff : HasDerivAt (fun y => F y - a * y ^ (n + 1))
            (G x - a * ((n : ℝ) + 1) * x ^ n) x :=
          (hd x).sub (hp a x)
        rw [hdiff.deriv]
        apply sub_pos.mpr
        apply (lt_div_iff₀ (pow_pos hx.1 n)).mp
        apply hd'
        refine ⟨Metric.mem_ball.mpr ?_, hx.1⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
        exact hx.2.trans htδ
    simpa [hz, sub_pos] using hi
  · intro a ha
    have ha' := (div_lt_iff₀ hn).mp ha
    obtain ⟨δ, hδ, hd'⟩ := Metric.mem_nhdsWithin_iff.mp
      (show {t : ℝ | G t / t ^ n < a * ((n : ℝ) + 1)} ∈
        𝓝[>] (0 : ℝ) from h.eventually (gt_mem_nhds ha'))
    filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds hδ).filter_mono
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)] with t ht htδ
    change 0 < t at ht
    change t < δ at htδ
    apply (div_lt_iff₀ (pow_pos ht (n + 1))).mpr
    have hi : a * (0 : ℝ) ^ (n + 1) - F 0 <
        a * t ^ (n + 1) - F t := by
      apply turn_increase (f := fun x => a * x ^ (n + 1) - F x) ht
      · intro x _
        exact ((hp a x).sub (hd x)).differentiableAt
      · intro x hx
        have hdiff : HasDerivAt (fun y => a * y ^ (n + 1) - F y)
            (a * ((n : ℝ) + 1) * x ^ n - G x) x :=
          (hp a x).sub (hd x)
        rw [hdiff.deriv]
        apply sub_pos.mpr
        apply (div_lt_iff₀ (pow_pos hx.1 n)).mp
        apply hd'
        refine ⟨Metric.mem_ball.mpr ?_, hx.1⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
        exact hx.2.trans htδ
    simpa [hz, sub_pos] using hi

private lemma turn_quartic_expansion {f : ℝ → ℝ} {c K : ℝ}
    (hf : AnalyticOnNhd ℝ f univ) (hc : 0 < c)
    (hz : f 0 = 0) (hz₁ : deriv f 0 = 0)
    (hz₂ : deriv (deriv f) 0 = c)
    (hz₃ : deriv (deriv (deriv f)) 0 = 0)
    (hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f t)
    (hk : Tendsto (turnAxis f c) (𝓝[>] (0 : ℝ)) (𝓝 K)) :
    ∃ L : ℝ,
      Tendsto (fun t => (f t - c / 2 * t ^ 2) / t ^ 4)
        (𝓝[>] (0 : ℝ)) (𝓝 (L / 3 / 4)) ∧
      Tendsto (turnH f c) (𝓝[>] (0 : ℝ)) (𝓝 (L / (c / 2))) := by
  have hf₁ := analytic_deriv_all hf
  have hf₂ := analytic_deriv_all hf₁
  have hf₃ := analytic_deriv_all hf₂
  have hf₄ := analytic_deriv_all hf₃
  let d := deriv (deriv (deriv (deriv f))) 0
  have h₄ : Tendsto (fun t => deriv (deriv (deriv (deriv f))) t / t ^ 0)
      (𝓝[>] (0 : ℝ)) (𝓝 d) := by
    simp only [pow_zero, div_one]
    exact (analytic_diff_all hf₄ 0).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have h₃ := turn_integrate_limit
    (F := deriv (deriv (deriv f))) (G := deriv (deriv (deriv (deriv f))))
    0 (fun t => (analytic_diff_all hf₃ t).hasDerivAt) hz₃ h₄
  obtain ⟨L, hL⟩ : ∃ L : ℝ,
      Tendsto (fun t => (deriv (deriv f) t - c) / t ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    refine ⟨_, turn_integrate_limit
      (F := fun t => deriv (deriv f) t - c)
      (G := deriv (deriv (deriv f))) 1 ?_ ?_ h₃⟩
    · intro t
      exact (analytic_diff_all hf₂ t).hasDerivAt.sub_const c
    · simp only [hz₂, sub_self]
  have h₁ := turn_integrate_limit
    (F := fun t => deriv f t - c * t)
    (G := fun t => deriv (deriv f) t - c) 2
    (by
      intro t
      have hlin := (hasDerivAt_id' t).const_mul c
      rw [mul_one] at hlin
      exact (analytic_diff_all hf₁ t).hasDerivAt.sub hlin)
    (by simp [hz₁]) hL
  have h₀ := turn_integrate_limit
    (F := fun t => f t - c / 2 * t ^ 2)
    (G := fun t => deriv f t - c * t) 3
    (by
      intro t
      have hq := ((hasDerivAt_id' t).pow 2).const_mul (c / 2)
      convert (analytic_diff_all hf t).hasDerivAt.sub hq using 1
      norm_num
      <;> ring)
    (by simp [hz]) h₁
  have hexp : Tendsto (fun t => (f t - c / 2 * t ^ 2) / t ^ 4)
      (𝓝[>] (0 : ℝ)) (𝓝 (L / 3 / 4)) := by
    norm_num at h₀
    exact h₀
  refine ⟨L, hexp, ?_⟩
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hq : Tendsto (fun t => f t / t ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (c / 2)) := by
    have h := (hexp.mul (ht.pow 2)).add (tendsto_const_nhds (x := c / 2))
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht'
    change 0 < t at ht'
    field_simp
    <;> ring
  have hlimf : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [hz] using ((analytic_diff_all hf 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
  have h := (hL.div hq (by positivity)).add ((hlimf.const_mul 6).mul hk)
  simp only [mul_zero, zero_mul, add_zero] at h
  refine h.congr' ?_
  filter_upwards [hp, self_mem_nhdsWithin] with t hft ht'
  change 0 < t at ht'
  change (deriv (deriv f) t - c) / t ^ 2 / (f t / t ^ 2) +
    6 * f t * turnAxis f c t = turnH f c t
  rw [turnH_formula hft]
  congr 1
  field_simp

private lemma turn_series_remainder (D : LiouvilleSphereData) :
    Tendsto (fun t => (D.X t + turnR D t - 2 * D.germCoeff 1 * t ^ 2) / t ^ 4)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let s := D.germRadius / 2
  have hs : 0 < s := half_pos D.hR_pos
  have hsR : s < D.germRadius := half_lt_self D.hR_pos
  let B := fun k : ℕ => |D.germCoeff k * s ^ (2 * k)|
  have hB : HasSum B (∑' k, B k) := by
    exact (D.hX_series s (by rwa [abs_of_pos hs])).summable.abs.hasSum
  let M := 2 * (∑' k, B k) / s ^ 6
  have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |(D.X t + turnR D t - 2 * D.germCoeff 1 * t ^ 2) / t ^ 4| ≤
        M * t ^ 2 := by
    filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds hs).filter_mono
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)] with t ht hts
    change 0 < t at ht
    change t < s at hts
    have htR : |t| < D.germRadius := by
      rw [abs_of_pos ht]
      exact hts.trans hsR
    let q := fun k : ℕ =>
      if k = 1 then 2 * D.germCoeff 1 * t ^ 2 else 0
    have hq : HasSum q (2 * D.germCoeff 1 * t ^ 2) := by
      have hq' : HasSum q (q 1) :=
        hasSum_single 1 (by intro k hk; simp [q, hk])
      simpa only [q, if_true] using hq'
    let A := fun k : ℕ => D.germCoeff k * t ^ (2 * k) -
      (-1 : ℝ) ^ k * D.germCoeff k * t ^ (2 * k) - q k
    have hA : HasSum A (D.X t + turnR D t - 2 * D.germCoeff 1 * t ^ 2) := by
      simpa only [A, turnR, sub_eq_add_neg] using
        ((D.hX_series t htR).sub (D.hY_series t htR)).sub hq
    let C := 2 * (t / s) ^ 6
    have hC : 0 ≤ C := by
      dsimp [C]
      positivity
    have hratio : t / s ≤ 1 := (div_le_one hs).mpr hts.le
    have hterm : ∀ k : ℕ, |A k| ≤ C * B k := by
      intro k
      have hb : 0 ≤ B k := abs_nonneg _
      rcases lt_or_ge k 3 with hk | hk
      · have ha : A k = 0 := by
          interval_cases k <;>
            norm_num [A, q, (branch_germ_opposite_signs D).1] <;> ring
        rw [ha, abs_zero]
        exact mul_nonneg hC hb
      have hk₁ : k ≠ 1 := by omega
      have hpow : (t / s) ^ (2 * k) ≤ (t / s) ^ 6 :=
        pow_le_pow_of_le_one (by positivity) hratio (by omega)
      have hscale : |D.germCoeff k * t ^ (2 * k)| ≤
          (t / s) ^ 6 * B k := by
        calc
          _ = (t / s) ^ (2 * k) * B k := by
            dsimp [B]
            rw [abs_mul, abs_mul, abs_of_pos (pow_pos ht _),
              abs_of_pos (pow_pos hs _), div_pow]
            field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right hpow hb
      simp only [A, q, if_neg hk₁, sub_zero]
      apply (abs_sub _ _).trans
      rw [mul_assoc ((-1 : ℝ) ^ k), abs_mul ((-1 : ℝ) ^ k),
        abs_pow, abs_neg, abs_one, one_pow, one_mul]
      dsimp [C]
      linarith
    have hmajor := hB.mul_left C
    have hsum : |D.X t + turnR D t - 2 * D.germCoeff 1 * t ^ 2| ≤
        C * (∑' k, B k) := by
      apply abs_le.mpr
      constructor
      · exact hasSum_le (fun k => (abs_le.mp (hterm k)).1) hmajor.neg hA
      · exact hasSum_le (fun k => (abs_le.mp (hterm k)).2) hA hmajor
    rw [abs_div, abs_of_pos (pow_pos ht 4)]
    apply (div_le_iff₀ (pow_pos ht 4)).mpr
    calc
      _ ≤ C * (∑' k, B k) := hsum
      _ = M * t ^ 2 * t ^ 4 := by
        dsimp [C, M]
        field_simp
        <;> ring
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hM : Tendsto (fun t => M * t ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (ht.pow 2).const_mul M
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hbound, hM.eventually (gt_mem_nhds hε)] with t hb he
  rw [Real.dist_eq, sub_zero]
  exact hb.trans_lt he

private lemma turnH_branch_limits (D : LiouvilleSphereData) :
    ∃ L : ℝ,
      Tendsto (turnH D.X (deriv (deriv D.X) 0)) (𝓝[>] (0 : ℝ)) (𝓝 L) ∧
      Tendsto (turnH (turnR D) (deriv (deriv D.X) 0))
        (𝓝[>] (0 : ℝ)) (𝓝 (-L)) := by
  let c := deriv (deriv D.X) 0
  have hX₃ : deriv (deriv (deriv D.X)) 0 = 0 := by
    simpa using (liouville_even_periodic_derivs D).2.2.2.1 0
  have hR₃ : deriv (deriv (deriv (turnR D))) 0 = 0 := by
    have h : deriv (deriv (deriv D.Y)) 0 = 0 := by
      simpa using (liouville_even_periodic_derivs D).2.2.2.2 0
    rw [turnR_deriv₂, neg_deriv_fun]
    simp only [h, neg_zero]
  have hpX : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < D.X t := by
    filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds (half_pos D.ha)).filter_mono
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)] with t ht ht'
    exact turnX_pos D ⟨ht, le_of_lt ht'⟩
  have hpR : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < turnR D t := by
    filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds (half_pos D.hb)).filter_mono
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)] with t ht ht'
    exact turnR_pos D ⟨ht, le_of_lt ht'⟩
  have hkX : Tendsto (turnAxis D.X c) (𝓝[>] (0 : ℝ))
      (𝓝 (liouvilleBranchCurv D)) := by
    rw [show turnAxis D.X c = _ from turnAxis_X D]
    exact (branch_germ_opposite_signs D).2.2.2.1.mono_left
      (nhdsWithin_mono _ (fun _ h => ne_of_gt h))
  have hkR : Tendsto (turnAxis (turnR D) c) (𝓝[>] (0 : ℝ))
      (𝓝 (liouvilleBranchCurv D)) := by
    rw [show turnAxis (turnR D) c = _ from turnAxis_R D]
    exact (branch_germ_opposite_signs D).2.2.2.2.1.mono_left
      (nhdsWithin_mono _ (fun _ h => ne_of_gt h))
  obtain ⟨A, hA, hHA⟩ := turn_quartic_expansion D.hX_anal D.hX_quad
    D.hX_zero (turnX_deriv_zero D) rfl hX₃ hpX hkX
  obtain ⟨B, hB, hHB⟩ := turn_quartic_expansion (turnR_anal D) D.hX_quad
    (turnR_zero D) (turnR_deriv_zero D) (turnR_quad D) hR₃ hpR hkR
  have hsum : Tendsto
      (fun t => (D.X t + turnR D t - c * t ^ 2) / t ^ 4)
      (𝓝[>] (0 : ℝ)) (𝓝 (A / 3 / 4 + B / 3 / 4)) := by
    refine (hA.add hB).congr' (Eventually.of_forall fun t => ?_)
    dsimp [c]
    ring
  have hrem := turn_series_remainder D
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hc : 2 * D.germCoeff 1 = c := by
    have h := (hsum.sub hrem).mul (ht.pow 2)
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero] at h
    have hconst : Tendsto (fun _ : ℝ => 2 * D.germCoeff 1 - c)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht'
      change 0 < t at ht'
      field_simp
      <;> ring
    exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hconst)
  rw [hc] at hrem
  have hab := tendsto_nhds_unique hsum hrem
  have hB' : B = -A := by linarith
  refine ⟨A / (c / 2), hHA, ?_⟩
  rw [hB'] at hHB
  simpa only [neg_div] using hHB

private lemma turn_axis_gap (D : LiouvilleSphereData)
    (hKu0 : ∀ u ∈ Ioo (0 : ℝ) (D.a / 2),
      deriv (fun u' => liouvilleCurvRaw D u' 0) u < 0)
    (hKv0 : ∀ v ∈ Ioo (0 : ℝ) (D.b / 2),
      0 < deriv (fun v' => liouvilleCurvRaw D 0 v') v)
    {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) (D.a / 2))
    (hv : v ∈ Ioc (0 : ℝ) (D.b / 2)) :
    turnAxis D.X (deriv (deriv D.X) 0) u <
      turnAxis (turnR D) (deriv (deriv D.X) 0) v := by
  let c := deriv (deriv D.X) 0
  have hlimX : Tendsto (turnAxis D.X c) (𝓝[>] (0 : ℝ))
      (𝓝 (liouvilleBranchCurv D)) := by
    rw [show turnAxis D.X c = _ from turnAxis_X D]
    exact (branch_germ_opposite_signs D).2.2.2.1.mono_left
      (nhdsWithin_mono _ (by
        intro x hx
        exact ne_of_gt hx))
  have hlimR : Tendsto (turnAxis (turnR D) c) (𝓝[>] (0 : ℝ))
      (𝓝 (liouvilleBranchCurv D)) := by
    rw [show turnAxis (turnR D) c = _ from turnAxis_R D]
    exact (branch_germ_opposite_signs D).2.2.2.2.1.mono_left
      (nhdsWithin_mono _ (by
        intro x hx
        exact ne_of_gt hx))
  have hx : ∀ t ∈ Ioo (0 : ℝ) (D.a / 2), deriv (turnAxis D.X c) t < 0 := by
    rw [show turnAxis D.X c = _ from turnAxis_X D]
    exact hKu0
  have hr : ∀ t ∈ Ioo (0 : ℝ) (D.b / 2), 0 < deriv (turnAxis (turnR D) c) t := by
    rw [show turnAxis (turnR D) c = _ from turnAxis_R D]
    exact hKv0
  have hxle : turnAxis D.X c u ≤ liouvilleBranchCurv D := by
    apply ge_of_tendsto hlimX
    filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds hu.1).filter_mono
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)] with t ht htu
    apply turn_decrease_weak (le_of_lt htu)
    · intro x h
      exact turnAxis_diff D.hX_anal c
        (turnX_pos D ⟨lt_of_lt_of_le ht h.1, h.2.trans hu.2.le⟩)
    · intro x h
      exact (hx x ⟨lt_trans ht h.1, h.2.trans hu.2⟩).le
  have hv₂ : 0 < v / 2 := half_pos hv.1
  have hv₂' : v / 2 < v := half_lt_self hv.1
  have hrle : liouvilleBranchCurv D ≤ turnAxis (turnR D) c (v / 2) := by
    apply le_of_tendsto hlimR
    filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds hv₂).filter_mono
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)] with t ht htv
    exact (turnAxis_strict (turnR_anal D) (fun _ h => turnR_pos D h)
      hr ht htv (hv₂'.le.trans hv.2)).le
  exact hxle.trans_lt (hrle.trans_lt
    (turnAxis_strict (turnR_anal D) (fun _ h => turnR_pos D h)
      hr hv₂ hv₂' hv.2))

private lemma turnH_mixed_bounds (D : LiouvilleSphereData)
    (hKu0 : ∀ u ∈ Ioo (0 : ℝ) (D.a / 2),
      deriv (fun u' => liouvilleCurvRaw D u' 0) u < 0)
    (hKv0 : ∀ v ∈ Ioo (0 : ℝ) (D.b / 2),
      0 < deriv (fun v' => liouvilleCurvRaw D 0 v') v)
    (hr : ∀ v ∈ Ioo (0 : ℝ) (D.b / 2), 0 < deriv (turnR D) v)
    {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) (D.a / 2))
    (hv : v ∈ Ioc (0 : ℝ) (D.b / 2))
    (hx : ∀ s ∈ Ioc (0 : ℝ) u, 0 < deriv D.X s) :
    let c := deriv (deriv D.X) 0
    let E := turnH D.X c u + turnH (turnR D) c v
    let Δ := turnAxis (turnR D) c v - turnAxis D.X c u
    0 ≤ E + 4 * D.X u * Δ ∧ 0 ≤ -E + 4 * turnR D v * Δ := by
  obtain ⟨L, hLX, hLR⟩ := turnH_branch_limits D
  let c := deriv (deriv D.X) 0
  let Kx := turnAxis D.X c
  let Kr := turnAxis (turnR D) c
  let Hx := turnH D.X c
  let Hr := turnH (turnR D) c
  have hxk : ∀ t ∈ Ioo (0 : ℝ) (D.a / 2), deriv Kx t < 0 := by
    dsimp [Kx, c]
    rw [turnAxis_X]
    exact hKu0
  have hrk : ∀ t ∈ Ioo (0 : ℝ) (D.b / 2), 0 < deriv Kr t := by
    dsimp [Kr, c]
    rw [turnAxis_R]
    exact hKv0
  have hx₁ : Hx u ≤ L := by
    apply ge_of_tendsto hLX
    filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds hu.1).filter_mono
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)] with t ht htu
    apply turn_decrease_weak (f := Hx) (le_of_lt htu)
    · intro s hs
      exact (turnH_deriv D.hX_anal
        (turnX_pos D ⟨lt_of_lt_of_le ht hs.1, hs.2.trans hu.2.le⟩)).differentiableAt
    · intro s hs
      have hsp := turnX_pos D (u := s) ⟨lt_trans ht hs.1, hs.2.le.trans hu.2.le⟩
      change deriv (turnH D.X c) s ≤ 0
      rw [(turnH_deriv D.hX_anal hsp).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (hxk s ⟨lt_trans ht hs.1, hs.2.trans hu.2⟩).le
  have hr₁ : -L ≤ Hr v := by
    apply le_of_tendsto hLR
    filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds hv.1).filter_mono
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)] with t ht htv
    apply turn_increase_weak (f := Hr) (le_of_lt htv)
    · intro s hs
      exact (turnH_deriv (turnR_anal D)
        (turnR_pos D ⟨lt_of_lt_of_le ht hs.1, hs.2.trans hv.2⟩)).differentiableAt
    · intro s hs
      have hsp := turnR_pos D (v := s) ⟨lt_trans ht hs.1, hs.2.le.trans hv.2⟩
      change 0 ≤ deriv (turnH (turnR D) c) s
      rw [(turnH_deriv (turnR_anal D) hsp).deriv]
      exact mul_nonneg (by positivity)
        (hrk s ⟨lt_trans ht hs.1, hs.2.trans_le hv.2⟩).le
  let U := fun t => turnW D.X c t + 4 * D.X t * Kr v
  let V := fun t => turnW (turnR D) c t + 4 * turnR D t * Kx u
  have hlimKx : Tendsto Kx (𝓝[>] (0 : ℝ)) (𝓝 (liouvilleBranchCurv D)) := by
    dsimp [Kx, c]
    rw [turnAxis_X]
    exact (branch_germ_opposite_signs D).2.2.2.1.mono_left
      (nhdsWithin_mono _ (fun _ h => ne_of_gt h))
  have hlimKr : Tendsto Kr (𝓝[>] (0 : ℝ)) (𝓝 (liouvilleBranchCurv D)) := by
    dsimp [Kr, c]
    rw [turnAxis_R]
    exact (branch_germ_opposite_signs D).2.2.2.2.1.mono_left
      (nhdsWithin_mono _ (fun _ h => ne_of_gt h))
  have hlimX : Tendsto D.X (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [D.hX_zero] using
      ((analytic_diff_all D.hX_anal 0).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
  have hlimR : Tendsto (turnR D) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [turnR_zero] using
      ((analytic_diff_all (turnR_anal D) 0).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
  have hU : Tendsto U (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    have h := hLX.add ((hlimX.const_mul 4).mul
      ((tendsto_const_nhds (x := Kr v)).sub hlimKx))
    have he : U = fun t => turnH D.X c t + 4 * D.X t * (Kr v - Kx t) := by
      funext t
      simp only [U, Kx, turnH]
      ring
    rw [he]
    simpa only [mul_zero, zero_mul, add_zero] using h
  have hV : Tendsto V (𝓝[>] (0 : ℝ)) (𝓝 (-L)) := by
    have h := hLR.add ((hlimR.const_mul 4).mul
      ((tendsto_const_nhds (x := Kx u)).sub hlimKr))
    have he : V = fun t => turnH (turnR D) c t + 4 * turnR D t * (Kx u - Kr t) := by
      funext t
      simp only [V, Kr, turnH]
      ring
    rw [he]
    simpa only [mul_zero, zero_mul, add_zero] using h
  have hUd : ∀ s ∈ Ioc (0 : ℝ) u,
      HasDerivAt U (4 * deriv D.X s * (Kr v - Kx s)) s := by
    intro s hs
    have hsp := turnX_pos D (u := s) ⟨hs.1, hs.2.trans hu.2.le⟩
    have hd := (turnW_deriv (c := c) D.hX_anal hsp).add
      (((analytic_diff_all D.hX_anal s).hasDerivAt.const_mul 4).mul_const (Kr v))
    dsimp [U, Kx]
    convert hd using 1
    ring
  have hVd : ∀ s ∈ Ioc (0 : ℝ) v,
      HasDerivAt V (4 * deriv (turnR D) s * (Kx u - Kr s)) s := by
    intro s hs
    have hsp := turnR_pos D (v := s) ⟨hs.1, hs.2.trans hv.2⟩
    have hd := (turnW_deriv (c := c) (turnR_anal D) hsp).add
      (((analytic_diff_all (turnR_anal D) s).hasDerivAt.const_mul 4).mul_const (Kx u))
    dsimp [V, Kr]
    convert hd using 1
    ring
  have hx₂ : L ≤ U u := by
    apply le_of_tendsto hU
    filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds hu.1).filter_mono
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)] with t ht htu
    apply turn_increase_weak (le_of_lt htu)
    · intro s hs
      exact (hUd s ⟨lt_of_lt_of_le ht hs.1, hs.2⟩).differentiableAt
    · intro s hs
      have hs' : s ∈ Ioc (0 : ℝ) u := ⟨lt_trans ht hs.1, hs.2.le⟩
      rw [(hUd s hs').deriv]
      have hgap : Kx s < Kr v := turn_axis_gap D hKu0 hKv0
        ⟨hs'.1, hs.2.trans hu.2⟩ hv
      exact mul_nonneg (mul_pos (by norm_num) (hx s hs')).le
        (sub_nonneg.mpr hgap.le)
  have hr₂ : V v ≤ -L := by
    apply ge_of_tendsto hV
    filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds hv.1).filter_mono
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)] with t ht htv
    apply turn_decrease_weak (le_of_lt htv)
    · intro s hs
      exact (hVd s ⟨lt_of_lt_of_le ht hs.1, hs.2⟩).differentiableAt
    · intro s hs
      have hs' : s ∈ Ioc (0 : ℝ) v := ⟨lt_trans ht hs.1, hs.2.le⟩
      rw [(hVd s hs').deriv]
      have hgap : Kx u < Kr s := turn_axis_gap D hKu0 hKv0 hu
        ⟨hs'.1, hs.2.le.trans hv.2⟩
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_pos (by norm_num) (hr s ⟨hs'.1, hs.2.trans_le hv.2⟩)).le
        (sub_nonpos.mpr hgap.le)
  dsimp only
  change 0 ≤ Hx u + Hr v + 4 * D.X u * (Kr v - Kx u) ∧
    0 ≤ -(Hx u + Hr v) + 4 * turnR D v * (Kr v - Kx u)
  have heU : U u = Hx u + 4 * D.X u * (Kr v - Kx u) := by
    simp only [U, Hx, turnH, Kx]
    ring
  have heV : V v = Hr v + 4 * turnR D v * (Kx u - Kr v) := by
    simp only [V, Hr, turnH, Kr]
    ring
  rw [heU] at hx₂
  rw [heV] at hr₂
  constructor <;> linarith

set_option maxHeartbeats 1000000 in
private lemma turnN_mixed_identity {f g : ℝ → ℝ} {c u v : ℝ}
    (hf : AnalyticOnNhd ℝ f univ)
    (hx : 0 < f u) (hy : 0 < g v) :
    let x := f u
    let y := g v
    let E := turnH f c u + turnH g c v
    let Δ := turnAxis g c v - turnAxis f c u
    turnN f g u v =
      -2 * x ^ 2 * (x + y) ^ 2 * deriv (turnAxis f c) u +
      deriv f u * (y ^ 2 * (E + 4 * x * Δ) +
        2 * x * y * (-E + 4 * y * Δ)) := by
  have h₀ := (analytic_diff_all hf u).hasDerivAt
  have h₁ := (analytic_diff_all (analytic_deriv_all hf) u).hasDerivAt
  have h₂ := (analytic_diff_all (analytic_deriv_all (analytic_deriv_all hf)) u).hasDerivAt
  have hk := ((h₁.pow 2).div ((h₀.pow 3).const_mul 2)
    (by positivity : 2 * f u ^ 3 ≠ 0)).sub
    ((h₂.add_const c).div ((h₀.pow 2).const_mul 2)
      (by positivity : 2 * f u ^ 2 ≠ 0))
  have hk' : HasDerivAt (turnAxis f c) _ u := hk
  dsimp only
  rw [hk'.deriv]
  unfold turnN turnH turnW turnAxis
  norm_num
  field_simp
  ring

private lemma turn_initial_X (D : LiouvilleSphereData) :
    ∃ e ∈ Ioo (0 : ℝ) (D.a / 2),
      ∀ u ∈ Ioc (0 : ℝ) e, 0 < deriv D.X u := by
  have hc := (analytic_diff_all
    (analytic_deriv_all (analytic_deriv_all D.hX_anal)) 0).continuousAt
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp
    (hc.eventually (lt_mem_nhds D.hX_quad))
  obtain ⟨e, he, he'⟩ := exists_between (lt_min (half_pos D.ha) hδ)
  refine ⟨e, ⟨he, (lt_min_iff.mp he').1⟩, ?_⟩
  intro u hu
  have h : deriv D.X 0 < deriv D.X u := by
    apply turn_increase hu.1
    · exact fun x _ => analytic_diff_all (analytic_deriv_all D.hX_anal) x
    · intro x hx
      apply hd
      rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
      exact hx.2.trans_le (hu.2.trans (lt_min_iff.mp he').2.le)
  rwa [turnX_deriv_zero] at h

private lemma turn_initial_strip (D : LiouvilleSphereData)
    (hKu0 : ∀ u ∈ Ioo (0 : ℝ) (D.a / 2),
      deriv (fun u' => liouvilleCurvRaw D u' 0) u < 0)
    (hKv0 : ∀ v ∈ Ioo (0 : ℝ) (D.b / 2),
      0 < deriv (fun v' => liouvilleCurvRaw D 0 v') v)
    (hr : ∀ v ∈ Ioo (0 : ℝ) (D.b / 2), 0 < deriv (turnR D) v) :
    ∃ e ∈ Ioo (0 : ℝ) (D.a / 2),
      ∀ u ∈ Ioc (0 : ℝ) e, ∀ v ∈ Icc (0 : ℝ) (D.b / 2),
        0 < turnN D.X (turnR D) u v := by
  obtain ⟨e, he, hx⟩ := turn_initial_X D
  refine ⟨e, he, ?_⟩
  intro u hu v hv
  have hu' : u ∈ Ioo (0 : ℝ) (D.a / 2) :=
    ⟨hu.1, hu.2.trans_lt he.2⟩
  have hxu := turnX_pos D (u := u) ⟨hu.1, hu'.2.le⟩
  rcases hv.1.eq_or_lt with hv₀ | hv₀
  · rw [← hv₀]
    have hd : 0 < D.X u + turnR D 0 := by simpa [turnR_zero] using hxu
    exact (turnP_pos_iff hd).mp (turnP_X_bottom D hKu0 hu')
  have hv' : v ∈ Ioc (0 : ℝ) (D.b / 2) := ⟨hv₀, hv.2⟩
  have hyv := turnR_pos D hv'
  have hm := turnH_mixed_bounds D hKu0 hKv0 hr hu' hv'
    (fun s hs => hx s ⟨hs.1, hs.2.trans hu.2⟩)
  dsimp only at hm
  have hk : deriv (turnAxis D.X (deriv (deriv D.X) 0)) u < 0 := by
    rw [turnAxis_X]
    exact hKu0 u hu'
  rw [turnN_mixed_identity (c := deriv (deriv D.X) 0) D.hX_anal hxu hyv]
  apply add_pos_of_pos_of_nonneg
  · exact mul_pos_of_neg_of_neg
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num)
        (by positivity)) (by positivity)) hk
  · exact mul_nonneg (hx u hu).le
      (add_nonneg (mul_nonneg (sq_nonneg _) hm.1)
        (mul_nonneg (by positivity) hm.2))

private lemma turn_top_positive (D : LiouvilleSphereData)
    (hSix : HasExactSixCriticalPoints D)
    {e : ℝ} (he : e ∈ Ioo (0 : ℝ) (D.a / 2))
    (hinit : 0 < turnN D.X (turnR D) e (D.b / 2)) :
    ∀ u ∈ Ioo (0 : ℝ) (D.a / 2), 0 < turnN D.X (turnR D) u (D.b / 2) := by
  let F := fun u => turnN D.X (turnR D) u (D.b / 2)
  have hc : Continuous F :=
    (turnN_cont D.hX_anal (turnR_anal D)).comp
      (continuous_id.prodMk continuous_const)
  intro u hu
  by_contra! hn
  rcases le_total e u with heu | hue
  · obtain ⟨z, hz, hzero⟩ := intermediate_value_Icc' heu hc.continuousOn
      (show (0 : ℝ) ∈ Icc (F u) (F e) from ⟨hn, hinit.le⟩)
    exact turnP_X_top_ne D hSix
      ⟨he.1.trans_le hz.1, hz.2.trans_lt hu.2⟩ hzero
  · obtain ⟨z, hz, hzero⟩ := intermediate_value_Icc hue hc.continuousOn
      (show (0 : ℝ) ∈ Icc (F u) (F e) from ⟨hn, hinit.le⟩)
    exact turnP_X_top_ne D hSix
      ⟨hu.1.trans_le hz.1, hz.2.trans_lt he.2⟩ hzero

private lemma turn_R_negative_to (D : LiouvilleSphereData)
    (hKv0 : ∀ v ∈ Ioo (0 : ℝ) (D.b / 2),
      0 < deriv (fun v' => liouvilleCurvRaw D 0 v') v)
    (hr : ∀ v ∈ Ioo (0 : ℝ) (D.b / 2), 0 < deriv (turnR D) v)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (D.a / 2))
    (hprev : ∀ s ∈ Ioo (0 : ℝ) u, ∀ v ∈ Icc (0 : ℝ) (D.b / 2),
      0 < turnN D.X (turnR D) s v)
    {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) (D.b / 2)) :
    turnP (turnR D) D.X v u < 0 := by
  have hy := turnR_pos D (v := v) ⟨hv.1, hv.2.le⟩
  have hd : ∀ s ∈ Icc (0 : ℝ) u, 0 < turnR D v + D.X s := by
    intro s hs
    exact add_pos_of_pos_of_nonneg hy
      (turnX_nonneg D ⟨hs.1, hs.2.trans hu.2⟩)
  have hle : turnP (turnR D) D.X v u ≤ turnP (turnR D) D.X v 0 := by
    apply turn_decrease_weak hu.1
    · intro s hs
      exact (turnP_cross D.hX_anal (hd s hs)).differentiableAt
    · intro s hs
      have hd' := hd s (Ioo_subset_Icc_self hs)
      have hd'' : 0 < D.X s + turnR D v := by rwa [add_comm]
      have hp := (turnP_pos_iff hd'').mpr
        (hprev s hs v (Ioo_subset_Icc_self hv))
      rw [(turnP_cross D.hX_anal hd').deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (hr v hv).le) hp.le)
        hd'.le
  exact hle.trans_lt (turnP_R_bottom D hKv0 hv)

private lemma turn_X_positive_at (D : LiouvilleSphereData)
    (hKu0 : ∀ u ∈ Ioo (0 : ℝ) (D.a / 2),
      deriv (fun u' => liouvilleCurvRaw D u' 0) u < 0)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) (D.a / 2))
    (htop : 0 < turnN D.X (turnR D) u (D.b / 2))
    (hR : ∀ v ∈ Ioo (0 : ℝ) (D.b / 2), turnP (turnR D) D.X v u < 0) :
    ∀ v ∈ Icc (0 : ℝ) (D.b / 2), 0 < turnN D.X (turnR D) u v := by
  have hx := turnX_pos D (u := u) ⟨hu.1, hu.2.le⟩
  have hd : ∀ v ∈ Icc (0 : ℝ) (D.b / 2), 0 < D.X u + turnR D v :=
    fun _ hv => add_pos_of_pos_of_nonneg hx (turnR_nonneg D hv)
  intro v hv
  apply (turnP_pos_iff (hd v hv)).mp
  rcases le_total 0 (deriv D.X u) with hsign | hsign
  · apply lt_of_lt_of_le (turnP_X_bottom D hKu0 hu)
    apply turn_increase_weak hv.1
    · intro s hs
      exact (turnP_cross (turnR_anal D) (hd s ⟨hs.1, hs.2.trans hv.2⟩)).differentiableAt
    · intro s hs
      have hs' : s ∈ Ioo (0 : ℝ) (D.b / 2) := ⟨hs.1, hs.2.trans_le hv.2⟩
      have hd' := hd s (Ioo_subset_Icc_self hs')
      rw [(turnP_cross (turnR_anal D) hd').deriv]
      exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hsign)
        (hR s hs').le) hd'.le
  · have htop' := (turnP_pos_iff (hd (D.b / 2)
      ⟨(half_pos D.hb).le, le_rfl⟩)).mpr htop
    apply lt_of_lt_of_le htop'
    apply turn_decrease_weak hv.2
    · intro s hs
      exact (turnP_cross (turnR_anal D) (hd s ⟨hv.1.trans hs.1, hs.2⟩)).differentiableAt
    · intro s hs
      have hs' : s ∈ Ioo (0 : ℝ) (D.b / 2) := ⟨hv.1.trans_lt hs.1, hs.2⟩
      have hd' := hd s (Ioo_subset_Icc_self hs')
      rw [(turnP_cross (turnR_anal D) hd').deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg_of_nonpos_of_nonpos (by norm_num) hsign)
          (hR s hs').le) hd'.le

private lemma turn_rectangle (D : LiouvilleSphereData)
    (hSix : HasExactSixCriticalPoints D)
    (hKu0 : ∀ u ∈ Ioo (0 : ℝ) (D.a / 2),
      deriv (fun u' => liouvilleCurvRaw D u' 0) u < 0)
    (hKv0 : ∀ v ∈ Ioo (0 : ℝ) (D.b / 2),
      0 < deriv (fun v' => liouvilleCurvRaw D 0 v') v)
    (hr : ∀ v ∈ Ioo (0 : ℝ) (D.b / 2), 0 < deriv (turnR D) v) :
    ∀ u ∈ Ioo (0 : ℝ) (D.a / 2), ∀ v ∈ Icc (0 : ℝ) (D.b / 2),
      0 < turnN D.X (turnR D) u v := by
  obtain ⟨e, he, hinit⟩ := turn_initial_strip D hKu0 hKv0 hr
  have htop := turn_top_positive D hSix he
    (hinit e ⟨he.1, le_rfl⟩ (D.b / 2) ⟨(half_pos D.hb).le, le_rfl⟩)
  intro u hu v hv
  by_contra! hn
  have heu : e < u := by
    by_contra! h
    exact hn.not_gt (hinit u ⟨hu.1, h⟩ v hv)
  let Z : Set (ℝ × ℝ) :=
    (Icc e u ×ˢ Icc (0 : ℝ) (D.b / 2)) ∩
      {p | turnN D.X (turnR D) p.1 p.2 ≤ 0}
  have hz : (u, v) ∈ Z := ⟨⟨⟨heu.le, le_rfl⟩, hv⟩, hn⟩
  have hcompact : IsCompact Z :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (turnN_cont D.hX_anal (turnR_anal D)) continuous_const)
  obtain ⟨p, hp, hmin⟩ := hcompact.exists_isMinOn ⟨(u, v), hz⟩
    (continuous_fst.continuousOn)
  have hp₁ : p.1 ∈ Ioo (0 : ℝ) (D.a / 2) :=
    ⟨he.1.trans_le hp.1.1.1, hp.1.1.2.trans_lt hu.2⟩
  have hprev : ∀ s ∈ Ioo (0 : ℝ) p.1, ∀ w ∈ Icc (0 : ℝ) (D.b / 2),
      0 < turnN D.X (turnR D) s w := by
    intro s hs w hw
    rcases le_total s e with hse | hes
    · exact hinit s ⟨hs.1, hse⟩ w hw
    · by_contra! hbad
      have hsw : (s, w) ∈ Z :=
        ⟨⟨⟨hes, hs.2.le.trans hp.1.1.2⟩, hw⟩, hbad⟩
      have hle : p.1 ≤ s := hmin hsw
      exact hs.2.not_ge hle
  have hR : ∀ w ∈ Ioo (0 : ℝ) (D.b / 2), turnP (turnR D) D.X w p.1 < 0 :=
    fun _ hw => turn_R_negative_to D hKv0 hr (Ioo_subset_Icc_self hp₁) hprev hw
  have hgood := turn_X_positive_at D hKu0 hp₁ (htop p.1 hp₁) hR p.2 hp.1.2
  exact (show turnN D.X (turnR D) p.1 p.2 ≤ 0 from hp.2).not_gt hgood

private lemma turn_shift_jet {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    {t z : ℝ}
    (h : (∀ x : ℝ, f (t + x) = f (z + x)) ∨
      (∀ x : ℝ, f (t + x) = f (z - x))) :
    f t = f z ∧ (deriv f t) ^ 2 = (deriv f z) ^ 2 ∧
      deriv (deriv f) t = deriv (deriv f) z := by
  have hf' := analytic_deriv_all hf
  have hadd : ∀ (F : ℝ → ℝ), AnalyticOnNhd ℝ F univ → ∀ a x : ℝ,
      deriv (fun y => F (a + y)) x = deriv F (a + x) := by
    intro F hF a x
    have h₁ := (analytic_diff_all hF (a + x)).hasDerivAt
    have h₂ := (hasDerivAt_id' x).const_add a
    simpa [Function.comp_def] using (h₁.comp x h₂).deriv
  have hsub : ∀ (F : ℝ → ℝ), AnalyticOnNhd ℝ F univ → ∀ a x : ℝ,
      deriv (fun y => F (a - y)) x = -deriv F (a - x) := by
    intro F hF a x
    have h₁ := (analytic_diff_all hF (a - x)).hasDerivAt
    have h₂ := (hasDerivAt_id' x).const_sub a
    simpa [Function.comp_def] using (h₁.comp x h₂).deriv
  rcases h with h | h
  · have h₀ := h 0
    have he : (fun x => f (t + x)) = fun x => f (z + x) := funext h
    have h₁ : ∀ x, deriv f (t + x) = deriv f (z + x) := by
      intro x
      rw [← hadd f hf, ← hadd f hf, he]
    have he' : (fun x => deriv f (t + x)) = fun x => deriv f (z + x) := funext h₁
    have h₂ : deriv (deriv f) (t + 0) = deriv (deriv f) (z + 0) := by
      rw [← hadd _ hf', ← hadd _ hf', he']
    exact ⟨by simpa using h₀, by simpa using congrArg (fun a : ℝ => a ^ 2) (h₁ 0),
      by simpa using h₂⟩
  · have h₀ := h 0
    have he : (fun x => f (t + x)) = fun x => f (z - x) := funext h
    have h₁ : ∀ x, deriv f (t + x) = -deriv f (z - x) := by
      intro x
      rw [← hadd f hf, he, hsub f hf]
    have he' : (fun x => deriv f (t + x)) = fun x => -deriv f (z - x) := funext h₁
    have h₂ : deriv (deriv f) (t + 0) = deriv (deriv f) (z - 0) := by
      rw [← hadd _ hf', he', neg_deriv_fun]
      simp only [hsub _ hf', neg_neg]
    refine ⟨by simpa using h₀, ?_, by simpa using h₂⟩
    have hd : deriv f t = -deriv f z := by simpa using h₁ 0
    rw [hd, neg_sq]

private lemma turn_fold_K_right {f g : ℝ → ℝ} {p : ℝ}
    (hg : AnalyticOnNhd ℝ g univ) (hp : 0 < p)
    (he : ∀ x, g (-x) = g x) (hper : ∀ x, g (x + p) = g x)
    (t : ℝ) :
    ∃ z ∈ Icc (0 : ℝ) (p / 2),
      (fun x => turnK f g x t) = fun x => turnK f g x z := by
  obtain ⟨z, hz, h⟩ := turn_fold hp he hper t
  obtain ⟨h₀, h₁, h₂⟩ := turn_shift_jet hg h
  refine ⟨z, hz, ?_⟩
  funext x
  unfold turnK
  rw [h₀, h₁, h₂]

/-- **Global sign propagation of `S = -K_u > 0` and `T = K_v > 0` on the rectangle (Section 4.3)**:
using the coupled differential equations `(d^2 S)_v = 2 d X' T` and `(d^2 T)_u = 2 d r' S`
(where `d = X + r`), proves `S(u, v) > 0` for `0 < u < a/2` and all `v`, and `T(u, v) > 0`
for `0 < v < b/2` and all `u` (hence `k_z(u, z) < 0` on `(-C, 0)` and `k_u(u, z) < 0` on `(0, a/2)`). -/
theorem prop_turn_sign_propagation (D : LiouvilleSphereData)
    (hSix : HasExactSixCriticalPoints D)
    (hKu0 : ∀ u ∈ Ioo (0 : ℝ) (D.a / 2), deriv (fun u' => liouvilleCurvRaw D u' 0) u < 0)
    (hKv0 : ∀ v ∈ Ioo (0 : ℝ) (D.b / 2), 0 < deriv (fun v' => liouvilleCurvRaw D 0 v') v) :
    (∀ u ∈ Ioo (0 : ℝ) (D.a / 2), ∀ v : ℝ,
      deriv (fun u' => liouvilleCurvRaw D u' v) u < 0) ∧
    (∀ u : ℝ, ∀ v ∈ Ioo (0 : ℝ) (D.b / 2),
      0 < deriv (fun v' => liouvilleCurvRaw D u v') v) := by
  have hr : ∀ v ∈ Ioo (0 : ℝ) (D.b / 2), 0 < deriv (turnR D) v :=
    (prop_turn_monotone_r D hSix hKu0 hKv0).1
  have hrect := turn_rectangle D hSix hKu0 hKv0 hr
  constructor
  · intro u hu v
    obtain ⟨z, hz, he⟩ := turn_fold_K_right (f := D.X)
      (turnR_anal D) D.hb (turnR_even D) (turnR_per D) v
    have hd : 0 < D.X u + turnR D z :=
      add_pos_of_pos_of_nonneg (turnX_pos D ⟨hu.1, hu.2.le⟩) (turnR_nonneg D hz)
    have hp := (turnP_pos_iff hd).mpr (hrect u hu z hz)
    rw [turnP_eq D.hX_anal hd] at hp
    have hneg : deriv (fun x => turnK D.X (turnR D) x z) u < 0 := by
      by_contra! hn
      exact hp.not_ge (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) hn)
    rw [← he] at hneg
    simpa only [turnK_raw] using hneg
  · intro u v hv
    obtain ⟨z, hz, he⟩ := turn_fold_K_right (f := turnR D)
      D.hX_anal D.ha D.hX_even D.hX_per u
    have hprev : ∀ s ∈ Ioo (0 : ℝ) z, ∀ w ∈ Icc (0 : ℝ) (D.b / 2),
        0 < turnN D.X (turnR D) s w := by
      intro s hs
      exact hrect s ⟨hs.1, hs.2.trans_le hz.2⟩
    have hn := turn_R_negative_to D hKv0 hr hz hprev hv
    have hd : 0 < turnR D v + D.X z :=
      add_pos_of_pos_of_nonneg (turnR_pos D ⟨hv.1, hv.2.le⟩) (turnX_nonneg D hz)
    rw [turnP_eq (turnR_anal D) hd] at hn
    have hpos : 0 < deriv (fun x => turnK (turnR D) D.X x z) v := by
      by_contra! hle
      exact hn.not_ge (mul_nonneg_of_nonpos_of_nonpos
        (neg_nonpos.mpr (sq_nonneg _)) hle)
    rw [← he] at hpos
    have he' : (fun x => turnK (turnR D) D.X x u) =
        fun x => liouvilleCurvRaw D u x := by
      funext x
      rw [turnK_comm, turnK_raw]
    rwa [he'] at hpos

end CausticsLiouville
