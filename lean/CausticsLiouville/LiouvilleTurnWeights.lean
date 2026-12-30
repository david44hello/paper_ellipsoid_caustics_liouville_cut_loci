-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CausticsLiouville.Defs
public import CausticsLiouville.Variation
public import CausticsLiouville.LiouvilleSigns
public import CausticsLiouville.LiouvilleSwapAndMonotone
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

@[expose] public noncomputable section

open Set MeasureTheory Filter Topology

namespace CausticsLiouville

/-!
# Section 4.3 (Part 2): Raw & Anchor Weights, Single-Turn Lemma, and Full Proof of `prop:turn`
-/

private theorem first_interval_nonzero {T : ℝ} {y : ℝ → ℝ}
    (hnth : IsNthPositiveZero y 1 T) :
    ∀ t ∈ Ioo (0 : ℝ) T, y t ≠ 0 := by
  intro t ht he
  have hm : t ∈ {s ∈ Ioo (0 : ℝ) T | y s = 0} := ⟨ht, he⟩
  have hc := Set.ncard_le_ncard (singleton_subset_iff.mpr hm) hnth.2.2.2.2.1
  rw [Set.ncard_singleton, hnth.2.2.2.2.2] at hc
  omega

/-- **Single-turn lemma (Section 4.3)**:
if `∂_θ F ≠ 0` and `T₁` is finite (`IsNthPositiveZero (y · θ) 1 (T₁ θ)`), and
`∂_θ F = 2 (B y' - B' y)` on `[0, T₁]`, then `B` has **at most one** zero in `(0, T₁)`
(in fact, **exactly one** zero, since `B(0)` and `B(T₁)` have opposite nonzero signs and
`(B / y)' = -∂_θ F / (2 y²)` has constant strict sign on `(0, T₁)`!). -/
theorem single_zero_of_B_on_first_interval
    {T F_theta : ℝ} (hT : 0 < T) (hF_ne : F_theta ≠ 0)
    {y B : ℝ → ℝ}
    (hy0 : y 0 = 0) (hy'0 : deriv y 0 = 1) (hnth : IsNthPositiveZero y 1 T)
    (hy_diff : ∀ t ∈ Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hB_diff : ∀ t ∈ Icc (0 : ℝ) T, DifferentiableAt ℝ B t)
    (hwronsk : ∀ t ∈ Icc (0 : ℝ) T, F_theta = 2 * (B t * deriv y t - deriv B t * y t)) :
    ∃! t_star : ℝ, t_star ∈ Ioo (0 : ℝ) T ∧ B t_star = 0 := by
  have hyne := first_interval_nonzero hnth
  have hyc : ContinuousOn y (Icc (0 : ℝ) T) :=
    fun t ht => (hy_diff t ht).continuousAt.continuousWithinAt
  have hBc : ContinuousOn B (Icc (0 : ℝ) T) :=
    fun t ht => (hB_diff t ht).continuousAt.continuousWithinAt
  have hdT := sign_deriv_at_nth_zero hy0 (by rw [hy'0]; norm_num)
    hyc (hy_diff 0 ⟨le_rfl, hT.le⟩) hnth
  have hdTneg : deriv y T < 0 := by
    norm_num at hdT
    exact hdT
  have h0 := hwronsk 0 ⟨le_rfl, hT.le⟩
  have h1 := hwronsk T ⟨hT.le, le_rfl⟩
  simp only [hy0, hy'0, mul_one, mul_zero, sub_zero] at h0
  simp only [hnth.2.2.1.1, mul_zero, sub_zero] at h1
  have hB0 : B 0 ≠ 0 := by
    intro h
    apply hF_ne
    rw [h0, h, mul_zero]
  have hBT : B T ≠ 0 := by
    intro h
    apply hF_ne
    rw [h1, h, zero_mul, mul_zero]
  have hex : ∃ t ∈ Icc (0 : ℝ) T, B t = 0 := by
    rcases lt_or_gt_of_ne hF_ne with hf | hf
    · have hb0 : B 0 < 0 := by linarith
      have hbT : 0 < B T := by
        by_contra hh
        have hp := mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hh) hdTneg.le
        linarith
      exact intermediate_value_Icc hT.le hBc
        (show (0 : ℝ) ∈ Icc (B 0) (B T) from ⟨hb0.le, hbT.le⟩)
    · have hb0 : 0 < B 0 := by linarith
      have hbT : B T < 0 := by
        by_contra hh
        have hp := mul_nonpos_of_nonneg_of_nonpos (le_of_not_gt hh) hdTneg.le
        linarith
      exact intermediate_value_Icc' hT.le hBc
        (show (0 : ℝ) ∈ Icc (B T) (B 0) from ⟨hbT.le, hb0.le⟩)
  obtain ⟨t, ht, hBt⟩ := hex
  have ht' : t ∈ Ioo (0 : ℝ) T := by
    refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
    · intro h
      exact hB0 (h ▸ hBt)
    · intro h
      exact hBT (h ▸ hBt)
  let q : ℝ → ℝ := fun s => B s / y s
  have hqd : ∀ s ∈ Ioo (0 : ℝ) T,
      HasDerivAt q ((deriv B s * y s - B s * deriv y s) / (y s) ^ 2) s := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le⟩
    exact (hB_diff s hs').hasDerivAt.div (hy_diff s hs').hasDerivAt (hyne s hs)
  have hqne : ∀ s ∈ Ioo (0 : ℝ) T, deriv q s ≠ 0 := by
    intro s hs
    rw [(hqd s hs).deriv]
    apply div_ne_zero _ (pow_ne_zero 2 (hyne s hs))
    intro he
    apply hF_ne
    have hw := hwronsk s ⟨hs.1.le, hs.2.le⟩
    linarith
  have hsep : ∀ a b : ℝ, a ∈ Ioo (0 : ℝ) T → b ∈ Ioo (0 : ℝ) T →
      a < b → B a = 0 → B b = 0 → False := by
    intro a b ha hb hab hBa hBb
    have hsub : Icc a b ⊆ Ioo (0 : ℝ) T := by
      intro s hs
      exact ⟨ha.1.trans_le hs.1, hs.2.trans_lt hb.2⟩
    have hqc : ContinuousOn q (Icc a b) :=
      fun s hs => (hqd s (hsub hs)).continuousAt.continuousWithinAt
    have hqdiff : DifferentiableOn ℝ q (Ioo a b) := by
      intro s hs
      exact (hqd s (hsub ⟨hs.1.le, hs.2.le⟩)).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope q hab hqc hqdiff
    apply hqne c (hsub ⟨hc.1.le, hc.2.le⟩)
    rw [he]
    simp [q, hBa, hBb]
  refine ⟨t, ⟨ht', hBt⟩, ?_⟩
  rintro s ⟨hs, hBs⟩
  rcases lt_trichotomy s t with h | h | h
  · exact (hsep s t hs ht' h hBs hBt).elim
  · exact h
  · exact (hsep t s ht' hs h hBt hBs).elim

private theorem right_sample {a b : ℝ} (hab : a < b) {P : ℝ → Prop}
    (hp : ∀ᶠ x in 𝓝 a, a < x → P x) :
    ∃ x ∈ Ioo a b, P x := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp
    (show {x : ℝ | a < x → P x} ∈ 𝓝 a from hp)
  obtain ⟨x, hax, hx⟩ := exists_between (lt_min hab (show a < a + δ by linarith))
  have hx' := lt_min_iff.mp hx
  have hm : x ∈ Metric.ball a δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hax)]
    linarith [hx'.2]
  exact ⟨x, ⟨hax, hx'.1⟩, hsub hm hax⟩

private theorem right_drop_of_deriv_neg {f : ℝ → ℝ} {x : ℝ}
    (hd : DifferentiableAt ℝ f x) (hneg : deriv f x < 0) :
    ∀ᶠ z in 𝓝 x, x < z → f z < f x := by
  have hs := hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt
  have he : ∀ᶠ z in 𝓝[≠] x, slope f x z < 0 :=
    hs.eventually (gt_mem_nhds hneg)
  filter_upwards [eventually_nhdsWithin_iff.mp he] with z hz hxz
  have hq : (f z - f x) / (z - x) < 0 := by
    simpa only [slope_def_field] using hz (ne_of_gt hxz)
  rw [div_lt_iff₀ (sub_pos.mpr hxz), zero_mul] at hq
  exact sub_neg.mp hq

private theorem second_deriv_nonneg_at_local_min {f : ℝ → ℝ} {x : ℝ}
    (hmin : IsLocalMin f x)
    (hd : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z)
    (hdd : DifferentiableAt ℝ (deriv f) x) :
    0 ≤ deriv (deriv f) x := by
  by_contra h
  have hneg := right_drop_of_deriv_neg hdd (lt_of_not_ge h)
  have hmin' : ∀ᶠ z in 𝓝 x, f x ≤ f z := hmin
  have hall := hd.and (hmin'.and hneg)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp
    (show {z : ℝ | DifferentiableAt ℝ f z ∧ f x ≤ f z ∧
      (x < z → deriv f z < deriv f x)} ∈ 𝓝 x from hall)
  let b := x + δ / 2
  have hxb : x < b := by dsimp [b]; linarith
  have hmem : ∀ z ∈ Icc x b, z ∈ Metric.ball x δ := by
    intro z hz
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.1)]
    have hzb := hz.2
    dsimp [b] at hzb
    linarith
  have hfc : ContinuousOn f (Icc x b) :=
    fun z hz => (hsub (hmem z hz)).1.continuousAt.continuousWithinAt
  have hfd : DifferentiableOn ℝ f (Ioo x b) :=
    fun z hz => (hsub (hmem z ⟨hz.1.le, hz.2.le⟩)).1.differentiableWithinAt
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope f hxb hfc hfd
  have hdc := (hsub (hmem c ⟨hc.1.le, hc.2.le⟩)).2.2 hc.1
  have hfb := (hsub (hmem b ⟨hxb.le, le_rfl⟩)).2.1
  rw [hmin.deriv_eq_zero, he] at hdc
  exact (not_lt_of_ge (div_nonneg (sub_nonneg.mpr hfb)
    (sub_nonneg.mpr hxb.le))) hdc

private theorem constant_off_finset {f : ℝ → ℝ} (hf : Continuous f)
    (E : Finset ℝ) {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Ioo a b, x ∉ E → HasDerivAt f 0 x) :
    f a = f b := by
  classical
  induction E using Finset.induction_on generalizing a b with
  | empty =>
    rcases hab.eq_or_lt with h | h
    · rw [h]
    have hdiff : DifferentiableOn ℝ f (Ioo a b) := by
      intro x hx
      exact (hd x hx (by simp)).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope f h hf.continuousOn hdiff
    rw [(hd c hc (by simp)).deriv] at he
    have hz := (div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr h.ne')
    exact (sub_eq_zero.mp hz).symm
  | @insert c E hc ih =>
    by_cases h : c ∈ Ioo a b
    · have h₁ : f a = f c := by
        apply ih h.1.le
        intro x hx hxe
        apply hd x ⟨hx.1, hx.2.trans h.2⟩
        simp [hx.2.ne, hxe]
      have h₂ : f c = f b := by
        apply ih h.2.le
        intro x hx hxe
        apply hd x ⟨h.1.trans hx.1, hx.2⟩
        simp [hx.1.ne', hxe]
      exact h₁.trans h₂
    · apply ih hab
      intro x hx hxe
      have hxc : x ≠ c := by
        intro he
        exact h (he ▸ hx)
      exact hd x hx (by simp [hxc, hxe])

private theorem primitive_weight_ode
    {T s : ℝ} {B K w : ℝ → ℝ}
    (hB : ∀ t, DifferentiableAt ℝ B t)
    (hB' : Continuous (deriv B))
    (hK : Continuous K)
    (hw : ContinuousOn w (Icc (0 : ℝ) T))
    (hz : ∀ t ∈ Ioo (0 : ℝ) T, B t = 0 → t = s)
    (hp : ∀ t ∈ Ioo (0 : ℝ) T, B t ≠ 0 →
      HasDerivAt (fun x => (B x) ^ 4 * w x) ((B t) ^ 3 * K t) t) :
    SatisfiesWeightODE B K w T {s} := by
  classical
  refine ⟨hw, ?_⟩
  intro a b ha hab hb he
  have hsub : Icc a b ⊆ Ioo (0 : ℝ) T :=
    fun _ ht => ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  have hn : ∀ t ∈ Icc a b, B t ≠ 0 := by
    intro t ht h
    have hts := hz t (hsub ht) h
    exact he s (by simp) (hts ▸ ht)
  let w' : ℝ → ℝ := fun t => (K t - 4 * deriv B t * w t) / B t
  have hBc : Continuous B := continuous_iff_continuousAt.mpr
    (fun t => (hB t).continuousAt)
  have hwc : ContinuousOn w (Icc a b) := hw.mono (by
    intro t ht
    exact ⟨(hsub ht).1.le, (hsub ht).2.le⟩)
  have hc : ContinuousOn w' (Icc a b) := by
    exact (hK.continuousOn.sub
      ((continuous_const.mul hB').continuousOn.mul hwc)).div hBc.continuousOn hn
  have hd : ∀ t ∈ Icc a b, HasDerivAt w (w' t) t := by
    intro t ht
    have hne := hn t ht
    have hq := (hp t (hsub ht) hne).div ((hB t).hasDerivAt.pow 4)
      (pow_ne_zero 4 hne)
    have heq : w =ᶠ[𝓝 t] (fun x => B x ^ 4 * w x / B x ^ 4) := by
      filter_upwards [(hB t).continuousAt.eventually_ne hne] with x hx
      exact (mul_div_cancel_left₀ (w x) (pow_ne_zero 4 hx)).symm
    have hh := hq.congr_of_eventuallyEq heq
    convert hh using 1 <;> norm_num [w'] <;> field_simp <;> ring
  refine ⟨w', hc.intervalIntegrable_of_Icc hab, ?_, ?_⟩
  · intro x hx
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · rw [uIcc_of_le hx.1]
      intro t ht
      exact hd t ⟨ht.1, ht.2.trans hx.2⟩
    · exact (hc.mono (show Icc a x ⊆ Icc a b from
        fun _ ht => ⟨ht.1, ht.2.trans hx.2⟩)).intervalIntegrable_of_Icc hx.1
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hne := hn t ⟨ht.1.le, ht.2⟩
    dsimp [w']
    field_simp
    <;> ring

private theorem derivative_with_continuous_multiplier
    {T F M : ℝ → ℝ} {θ d : ℝ}
    (hT : deriv T θ = 0)
    (hF : deriv F θ = 0)
    (hd : HasDerivAt (deriv F) d θ)
    (hdne : d ≠ 0)
    (hM : ContinuousAt M θ)
    (he : ∀ᶠ φ in 𝓝 θ, deriv F φ ≠ 0 →
      deriv T φ = M φ * deriv F φ) :
    HasDerivAt (deriv T) (M θ * d) θ := by
  have hs := hasDerivAt_iff_tendsto_slope.mp hd
  have hn : ∀ᶠ φ in 𝓝[≠] θ, slope (deriv F) θ φ ≠ 0 :=
    hs.eventually (isClosed_singleton.isOpen_compl.mem_nhds
      (show d ∈ ({0} : Set ℝ)ᶜ from hdne))
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hm : Tendsto M (𝓝[≠] θ) (𝓝 (M θ)) :=
    hM.tendsto.mono_left nhdsWithin_le_nhds
  refine (hm.mul hs).congr' ?_
  filter_upwards [hn, he.filter_mono nhdsWithin_le_nhds] with φ hnφ heφ
  have hne : deriv F φ ≠ 0 := by
    intro h
    apply hnφ
    simp [slope_def_field, h, hF]
  rw [slope_def_field, slope_def_field, hT, hF, heφ hne]
  ring

section Mixed

variable {D : LiouvilleSphereData} {u₀ v₀ : ℝ}
variable (sys : LiouvilleMixedGeodesicSystem D u₀ v₀)

private def TurnEnergy : Prop :=
  ∀ θ t : ℝ, 0 ≤ t →
    D.X (sys.u t θ) - (sys.pu t θ) ^ 2 = liouvilleMixedF D sys θ ∧
    (¬ IsBranchPoint D (sys.γ t θ) →
      (sys.pv t θ) ^ 2 = liouvilleMixedF D sys θ - D.Y (sys.v t θ))

private theorem mixed_energy : TurnEnergy sys := by
  intro θ t ht
  have hcons : D.X (sys.u t θ) - (sys.pu t θ) ^ 2 =
      liouvilleMixedF D sys θ := by
    rcases ht.eq_or_lt with h | h
    · subst t
      rfl
    obtain ⟨E, hE⟩ := sys.hfin_hits θ t h
    symm
    apply constant_off_finset (sys.hF_cont_t θ) E ht
    intro x hx hxe
    have hnb : ¬ IsBranchPoint D (sys.γ x θ) := by
      intro hb
      exact hxe (hE x ⟨hx.1.le, hx.2.le⟩ (Or.inl hb))
    have hX := (D.hX_anal (sys.u x θ) (mem_univ _)).differentiableAt.hasDerivAt
    have hder := (hX.comp x (sys.hu_deriv x θ hnb)).sub
      ((sys.hpu_deriv x θ hnb).pow 2)
    convert hder using 1 <;> try rfl
    norm_num
    by_cases hd : D.X (sys.u x θ) - D.Y (sys.v x θ) = 0
    · simp [hd]
    · field_simp
      <;> ring
  refine ⟨hcons, ?_⟩
  intro hnb
  linarith [sys.hspeed t θ hnb]

private theorem mixed_wronskian (θ : ℝ) :
    ∀ t ∈ Icc (0 : ℝ) (sys.T₁ θ),
      deriv (liouvilleMixedF D sys) θ =
        2 * (sys.B t θ * deriv (fun s => sys.y s θ) t -
          deriv (fun s => sys.B s θ) t * sys.y t θ) := by
  exact lem_variation_wronskian
    (T := sys.T₁ θ) (F_theta := deriv (liouvilleMixedF D sys) θ)
    (y := fun t => sys.y t θ) (B := fun t => sys.B t θ)
    (Q := fun t => sys.killing.Q_frame t θ)
    (dQ := fun t => sys.killing.dQ_frame t θ)
    (V := fun t => sys.killing.V_frame t θ)
    (N := fun t => sys.killing.N_frame t θ)
    (fun t _ => sys.killing.hQ_symm t θ)
    (fun t _ => sys.killing.hdQ_lin1 t θ)
    (fun t _ => sys.killing.hdQ_lin2 t θ)
    (fun t _ => sys.killing.hdQ_lin3 t θ)
    (fun t _ => sys.killing.hdQ_symm t θ)
    (fun t _ => sys.killing.hdQ_killing t θ)
    (fun t _ => sys.killing.hB_eq_Q t θ)
    (fun t _ => sys.killing.hB'_eq_dQ t θ)
    (fun t _ => sys.killing.hF_theta_eq_dQ t θ)

private theorem mixed_integrable (θ : ℝ) :
    IntervalIntegrable (fun t => sys.KN t θ * (sys.y t θ) ^ 3)
      volume 0 (sys.T₁ θ) := by
  have hy : Continuous (fun t => sys.y t θ) :=
    continuous_iff_continuousAt.mpr (fun t => (sys.hy_diff_t t θ).continuousAt)
  exact ((sys.hKN_cont_t θ).mul (hy.pow 3)).intervalIntegrable _ _

private theorem mixed_angle (θ : ℝ) (hθ : sys.T₁_fin θ) :
    (deriv (fun t => sys.y t θ) (sys.T₁ θ)) ^ 2 * deriv sys.T₁ θ =
      - ∫ t in (0 : ℝ)..sys.T₁ θ, sys.KN t θ * (sys.y t θ) ^ 3 := by
  classical
  let K : ℝ → ℝ := fun t =>
    if IsBranchPoint D (sys.γ t θ) then liouvilleBranchCurv D
    else liouvilleCurvRaw D (sys.u t θ) (sys.v t θ)
  have hn := sys.hT₁_nth θ hθ
  refine lem_variation_angle (T := sys.T₁ θ) (T_theta := deriv sys.T₁ θ)
    (y := fun t => sys.y t θ)
    (z := fun t => deriv (fun φ => sys.y t φ) θ)
    (K := K) (K_N := fun t => sys.KN t θ)
    hn.2.1 (sys.hy_zero θ) hn.2.2.1.1
    (fun t _ => sys.hy_diff_t t θ)
    (fun t _ => sys.hy_deriv_diff_t t θ) ?_
    (sys.hz_zero θ) (sys.hz_deriv_zero θ) (sys.hT₁_ift θ hθ)
    (fun t _ => sys.hz_diff_t t θ)
    (fun t _ => sys.hz_deriv_diff_t t θ) ?_
    (mixed_integrable sys θ)
  · intro t _
    by_cases hb : IsBranchPoint D (sys.γ t θ)
    · simpa only [K, if_pos hb] using sys.hy_jacobi_branch t θ hb
    · simpa only [K, if_neg hb] using sys.hy_jacobi t θ hb
  · intro t _
    by_cases hb : IsBranchPoint D (sys.γ t θ)
    · simpa only [K, if_pos hb] using sys.hz_ode_branch t θ hb
    · simpa only [K, if_neg hb] using sys.hz_ode t θ hb

private theorem mixed_single_turn (θ : ℝ) (hθ : sys.T₁_fin θ)
    (hne : deriv (liouvilleMixedF D sys) θ ≠ 0) :
    ∃! s : ℝ, s ∈ Ioo (0 : ℝ) (sys.T₁ θ) ∧ sys.B s θ = 0 := by
  have hn := sys.hT₁_nth θ hθ
  exact single_zero_of_B_on_first_interval hn.2.1 hne
    (sys.hy_zero θ) (sys.hy_deriv_zero θ) hn
    (fun t _ => sys.hy_diff_t t θ) (fun t _ => sys.hB_diff_t t θ)
    (mixed_wronskian sys θ)

private theorem mixed_stationary_B (θ : ℝ) (hθ : sys.T₁_fin θ)
    (hF : deriv (liouvilleMixedF D sys) θ = 0) :
    ∀ t ∈ Icc (0 : ℝ) (sys.T₁ θ),
      sys.B t θ = deriv (fun s => sys.B s θ) 0 * sys.y t θ := by
  have hn := sys.hT₁_nth θ hθ
  refine eq_B_of_stationary hn.2.1 (sys.hy_zero θ) (sys.hy_deriv_zero θ)
    hn.2.2.1 (fun t _ => sys.hy_diff_t t θ)
    (fun t _ => sys.hB_diff_t t θ) ?_ ?_ hn.2.2.2.2.1
  · intro t ht
    have hw := mixed_wronskian sys θ t ht
    linarith
  · intro t ht hz
    exact (hn.2.2.2.1 t ht hz).2

private theorem mixed_stationary_flux (θ : ℝ) (hθ : sys.T₁_fin θ)
    (hcrit : deriv sys.T₁ θ = 0)
    (hF : deriv (liouvilleMixedF D sys) θ = 0) :
    (∫ t in (0 : ℝ)..sys.T₁ θ, sys.KN t θ * (sys.B t θ) ^ 3) = 0 := by
  have hn := sys.hT₁_nth θ hθ
  have ha := mixed_angle sys θ hθ
  rw [hcrit, mul_zero] at ha
  have hi : (∫ t in (0 : ℝ)..sys.T₁ θ,
      sys.KN t θ * (sys.y t θ) ^ 3) = 0 := by linarith
  let c := deriv (fun s => sys.B s θ) 0
  calc
    (∫ t in (0 : ℝ)..sys.T₁ θ, sys.KN t θ * (sys.B t θ) ^ 3) =
        ∫ t in (0 : ℝ)..sys.T₁ θ, c ^ 3 * (sys.KN t θ * (sys.y t θ) ^ 3) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hn.2.1.le] at ht
      change sys.KN t θ * (sys.B t θ) ^ 3 =
        c ^ 3 * (sys.KN t θ * (sys.y t θ) ^ 3)
      rw [mixed_stationary_B sys θ hθ hF t ht]
      dsimp [c]
      ring
    _ = 0 := by rw [intervalIntegral.integral_const_mul, hi, mul_zero]

private theorem mixed_F_critical (hr_pos : 0 < -D.Y v₀) (hx_pos : 0 < D.X u₀)
    (θ : ℝ) (hF : deriv (liouvilleMixedF D sys) θ = 0) :
    ∃ d : ℝ, HasDerivAt (deriv (liouvilleMixedF D sys)) d θ ∧
      d ≠ 0 ∧ (0 ≤ d → liouvilleMixedF D sys θ = D.Y v₀) := by
  have hxy : D.Y v₀ < D.X u₀ := by linarith
  let G : ℝ → ℝ := fun φ =>
    D.Y v₀ * (Real.cos φ) ^ 2 +
      2 * (0 : ℝ) * Real.cos φ * Real.sin φ + D.X u₀ * (Real.sin φ) ^ 2
  have he : liouvilleMixedF D sys = G := by
    funext φ
    unfold liouvilleMixedF
    rw [(sys.hinit φ).1, (sys.hinit φ).2.2.1, mul_pow,
      Real.sq_sqrt (sub_nonneg.mpr hxy.le)]
    dsimp [G]
    have htrig := Real.sin_sq_add_cos_sq φ
    rw [show (Real.sin φ) ^ 2 = 1 - (Real.cos φ) ^ 2 by linarith]
    ring
  have hq := four_simple_zeros_of_quadForm (D.Y v₀) 0 (D.X u₀)
  have hG : deriv G θ = 0 := by rw [← he]; exact hF
  have hne : deriv (deriv G) θ ≠ 0 :=
    (hq.2.2.1 (Or.inl hxy.ne)).2.2 θ hG
  have hd : HasDerivAt (deriv G)
      (-2 * (D.Y v₀ - D.X u₀) * Real.cos (2 * θ) -
        4 * 0 * Real.sin (2 * θ)) θ := hq.2.1 θ
  rw [he]
  refine ⟨_, hd, ?_, ?_⟩
  · rw [← hd.deriv]
    exact hne
  · intro hpos
    have hg' : deriv G θ =
        2 * 0 * Real.cos (2 * θ) -
          (D.Y v₀ - D.X u₀) * Real.sin (2 * θ) := (hq.1 θ).deriv
    have hprod : (D.Y v₀ - D.X u₀) * Real.sin (2 * θ) = 0 := by
      linarith
    have hsin : Real.sin (2 * θ) = 0 :=
      (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hxy.ne)
    rw [Real.sin_two_mul] at hsin
    rcases mul_eq_zero.mp hsin with hs | hc
    · have hs' : Real.sin θ = 0 :=
        (mul_eq_zero.mp hs).resolve_left (by norm_num)
      have hc' : Real.cos θ ^ 2 = 1 := by
        simpa [hs'] using Real.sin_sq_add_cos_sq θ
      simp [G, hs', hc']
    · rw [Real.cos_two_mul, hc] at hpos
      norm_num at hpos
      linarith

private def TurnWeight (θ : ℝ) (w : ℝ → ℝ) : Prop :=
  ContinuousOn w (Icc (0 : ℝ) (sys.T₁ θ)) ∧
  ∀ t ∈ Ioo (0 : ℝ) (sys.T₁ θ), sys.B t θ ≠ 0 →
    HasDerivAt (fun s => (sys.B s θ) ^ 4 * w s)
      ((sys.B t θ) ^ 3 * sys.KN t θ) t

private def turnMass (θ : ℝ) (w : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..sys.T₁ θ, w t * (sys.y t θ) ^ 2

private theorem mixed_weight_identity (θ : ℝ) (hθ : sys.T₁_fin θ)
    (hne : deriv (liouvilleMixedF D sys) θ ≠ 0)
    {w : ℝ → ℝ} (hw : TurnWeight sys θ w) :
    (deriv (fun t => sys.y t θ) (sys.T₁ θ)) ^ 2 * deriv sys.T₁ θ =
      (3 / 2 : ℝ) * deriv (liouvilleMixedF D sys) θ * turnMass sys θ w := by
  have hn := sys.hT₁_nth θ hθ
  obtain ⟨s, _, hs⟩ := mixed_single_turn sys θ hθ hne
  have hode : SatisfiesWeightODE (fun t => sys.B t θ) (fun t => sys.KN t θ)
      w (sys.T₁ θ) {s} :=
    primitive_weight_ode (fun t => sys.hB_diff_t t θ) (sys.hB_deriv_cont_t θ)
      (sys.hKN_cont_t θ) hw.1 (fun t ht hz => hs t ⟨ht, hz⟩) hw.2
  exact lem_variation_weight hn.2.1 (sys.hy_zero θ) hn.2.2.1.1
    (fun t _ => sys.hy_diff_t t θ)
    (fun t _ => (sys.hy_deriv_diff_t t θ).continuousAt.continuousWithinAt)
    (fun t _ => sys.hB_diff_t t θ) (sys.hB_deriv_cont_t θ).continuousOn
    (mixed_integrable sys θ) (mixed_angle sys θ hθ)
    (mixed_wronskian sys θ) hode

private def TurnGeometry (D : LiouvilleSphereData) : Prop :=
  (∀ v ∈ Ioo (0 : ℝ) (D.b / 2), 0 < deriv (fun s => -D.Y s) v) ∧
  deriv (deriv (fun s => -D.Y s)) (D.b / 2) < 0 ∧
  (∀ v : ℝ, -D.Y v ≤ -D.Y (D.b / 2)) ∧
  (∀ u ∈ Ioo (0 : ℝ) (D.a / 2), ∀ v : ℝ,
    deriv (fun u' => liouvilleCurvRaw D u' v) u < 0) ∧
  (∀ u : ℝ, ∀ v ∈ Ioo (0 : ℝ) (D.b / 2),
    0 < deriv (fun v' => liouvilleCurvRaw D u v') v)

private theorem turn_X_nonneg (D : LiouvilleSphereData) (u : ℝ) :
    0 ≤ D.X u := by
  by_cases h : ∀ k : ℤ, u ≠ k * D.a
  · exact (D.hX_pos u h).le
  push_neg at h
  obtain ⟨k, rfl⟩ := h
  have hp : Function.Periodic D.X D.a := D.hX_per
  have hz := hp.zsmul k 0
  simpa [zsmul_eq_mul, D.hX_zero] using hz.ge

private theorem turn_Y_nonpos (D : LiouvilleSphereData) (v : ℝ) :
    D.Y v ≤ 0 := by
  by_cases h : ∀ k : ℤ, v ≠ k * D.b
  · exact (D.hY_neg v h).le
  push_neg at h
  obtain ⟨k, rfl⟩ := h
  have hp : Function.Periodic D.Y D.b := D.hY_per
  have hz := hp.zsmul k 0
  simpa [zsmul_eq_mul, D.hY_zero] using hz.le

private theorem turn_nonbranch (D : LiouvilleSphereData) (u v : ℝ)
    (hd : D.X u - D.Y v ≠ 0) :
    ¬ IsBranchPoint D (liouvilleProj D (u, v)) := by
  rintro ⟨x, z, he, ⟨m, rfl⟩, ⟨n, rfl⟩⟩
  have hinv := (liouville_even_periodic_derivs D).1
  let X : LiouvilleSphere D → ℝ :=
    Quot.lift (fun p : ℝ × ℝ => D.X p.1)
      (fun p q h => (hinv p q h).1)
  let Y : LiouvilleSphere D → ℝ :=
    Quot.lift (fun p : ℝ × ℝ => D.Y p.2)
      (fun p q h => (hinv p q h).2)
  have hx : D.X (m * D.a) = D.X u := congrArg X he
  have hy : D.Y (n * D.b) = D.Y v := congrArg Y he
  have hpx : Function.Periodic D.X D.a := D.hX_per
  have hpy : Function.Periodic D.Y D.b := D.hY_per
  have hx0 : D.X (m * D.a) = 0 := by
    simpa [zsmul_eq_mul, D.hX_zero] using hpx.zsmul m 0
  have hy0 : D.Y (n * D.b) = 0 := by
    simpa [zsmul_eq_mul, D.hY_zero] using hpy.zsmul n 0
  apply hd
  rw [← hx, ← hy, hx0, hy0, sub_self]

private theorem mixed_invariants (henergy : TurnEnergy sys)
    (θ t : ℝ) (ht : 0 ≤ t) :
    0 ≤ liouvilleMixedF D sys θ - D.Y (sys.v t θ) ∧
    (sys.B t θ) ^ 2 =
      (D.X (sys.u t θ) - liouvilleMixedF D sys θ) *
        (liouvilleMixedF D sys θ - D.Y (sys.v t θ)) := by
  classical
  let f := liouvilleMixedF D sys θ
  let p : ℝ → ℝ := fun x => D.X (sys.u x θ) - f
  let q : ℝ → ℝ := fun x => f - D.Y (sys.v x θ)
  let S : Set ℝ := {x | 0 ≤ q x ∧ (sys.B x θ) ^ 2 = p x * q x}
  have hpair : Continuous (fun x : ℝ => (x, θ)) :=
    continuous_id.prodMk continuous_const
  have hp : Continuous p :=
    (sys.hx_cont.comp hpair).sub continuous_const
  have hq : Continuous q :=
    continuous_const.sub (sys.hz_cont.comp hpair)
  have hb : Continuous (fun x => sys.B x θ) :=
    continuous_iff_continuousAt.mpr (fun x => (sys.hB_diff_t x θ).continuousAt)
  have hS : IsClosed S :=
    (isClosed_le continuous_const hq).inter
      (isClosed_eq (hb.pow 2) (hp.mul hq))
  change t ∈ S
  by_contra hbad
  obtain ⟨E, hE⟩ := sys.hfin_hits θ (t + 1) (by linarith)
  have havoid : ∀ᶠ x in 𝓝 t, x ∉ E.erase t :=
    (E.erase t).finite_toSet.isClosed.isOpen_compl.mem_nhds
      (show t ∈ (↑(E.erase t) : Set ℝ)ᶜ by simp)
  have hout : ∀ᶠ x in 𝓝 t, x ∉ S :=
    hS.isOpen_compl.mem_nhds hbad
  have hall : ∀ᶠ x in 𝓝 t, t < x → x ∉ E ∧ x ∉ S := by
    filter_upwards [havoid, hout] with x hx ho htx
    exact ⟨fun h => hx (Finset.mem_erase.mpr ⟨htx.ne', h⟩), ho⟩
  obtain ⟨x, hx, hxe, hxs⟩ := right_sample
    (show t < t + 1 by linarith) hall
  have hx0 : 0 ≤ x := ht.trans hx.1.le
  have hnb : ¬ IsBranchPoint D (sys.γ x θ) := by
    intro h
    exact hxe (hE x ⟨hx0, hx.2.le⟩ (Or.inl h))
  obtain ⟨hu, hv⟩ := henergy θ x hx0
  have hpu : p x = (sys.pu x θ) ^ 2 := by
    dsimp [p, f]
    linarith
  have hpv : q x = (sys.pv x θ) ^ 2 := (hv hnb).symm
  apply hxs
  change 0 ≤ q x ∧ (sys.B x θ) ^ 2 = p x * q x
  rw [hpu, hpv, sys.hB_def x θ hnb, mul_pow]
  exact ⟨sq_nonneg _, rfl⟩

private theorem mixed_denominator (henergy : TurnEnergy sys)
    (θ t : ℝ) (ht : 0 ≤ t)
    (hgood : liouvilleMixedF D sys θ ≠ 0 ∨ sys.B t θ ≠ 0) :
    D.X (sys.u t θ) - D.Y (sys.v t θ) ≠ 0 := by
  obtain ⟨hq, hb⟩ := mixed_invariants sys henergy θ t ht
  have hp := (henergy θ t ht).1
  have hx := turn_X_nonneg D (sys.u t θ)
  have hy := turn_Y_nonpos D (sys.v t θ)
  intro he
  have hx0 : D.X (sys.u t θ) = 0 := by linarith
  have hy0 : D.Y (sys.v t θ) = 0 := by linarith
  have hf0 : liouvilleMixedF D sys θ = 0 := by
    linarith [sq_nonneg (sys.pu t θ)]
  rcases hgood with hf | hB
  · exact hf hf0
  · rw [hx0, hy0, hf0] at hb
    apply hB
    nlinarith

private def turnPotential (D : LiouvilleSphereData) (f u v : ℝ) : ℝ :=
  let p := D.X u - f
  let q := f - D.Y v
  let d := D.X u - D.Y v
  (-(q ^ 2 * (3 * p + q) * (deriv D.X u) ^ 2) +
    p ^ 2 * (p + 3 * q) * (deriv D.Y v) ^ 2 +
    2 * p * q * (q * deriv (deriv D.X) u +
      p * deriv (deriv D.Y) v) * d) / (4 * d ^ 3)

private theorem turnPotential_left (D : LiouvilleSphereData) (u v : ℝ)
    (hd : D.X u - D.Y v ≠ 0) :
    turnPotential D (D.X u) u v = -(deriv D.X u) ^ 2 / 4 := by
  unfold turnPotential
  simp only [sub_self, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_mul, mul_zero, zero_add, add_zero]
  field_simp
  <;> ring

private theorem turnPotential_right (D : LiouvilleSphereData) (u v : ℝ)
    (hd : D.X u - D.Y v ≠ 0) :
    turnPotential D (D.Y v) u v = (deriv D.Y v) ^ 2 / 4 := by
  unfold turnPotential
  simp only [sub_self, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_mul, mul_zero, neg_zero, zero_add, add_zero]
  field_simp
  <;> ring

private def turnU (D : LiouvilleSphereData) (u v : ℝ) : ℝ :=
  let d := D.X u - D.Y v
  let a := deriv D.X u
  let b := deriv D.Y v
  let c := deriv (deriv D.X) u
  let e := deriv (deriv D.Y) v
  (2 * a * c * d - 3 * (a ^ 2 + b ^ 2) * a -
    deriv (deriv (deriv D.X)) u * d ^ 2 +
    2 * (c - e) * a * d) / (2 * d ^ 4)

private def turnV (D : LiouvilleSphereData) (u v : ℝ) : ℝ :=
  let d := D.X u - D.Y v
  let a := deriv D.X u
  let b := deriv D.Y v
  let c := deriv (deriv D.X) u
  let e := deriv (deriv D.Y) v
  (2 * b * e * d + 3 * (a ^ 2 + b ^ 2) * b +
    deriv (deriv (deriv D.Y)) v * d ^ 2 -
    2 * (c - e) * b * d) / (2 * d ^ 4)

set_option maxHeartbeats 1600000 in
private theorem turn_chain (D : LiouvilleSphereData) (f : ℝ)
    {u v : ℝ → ℝ} {t U V : ℝ}
    (hu : HasDerivAt u U t) (hv : HasDerivAt v V t)
    (hne : D.X (u t) - D.Y (v t) ≠ 0) :
    HasDerivAt (fun s => liouvilleCurvRaw D (u s) (v s))
      (turnU D (u t) (v t) * U + turnV D (u t) (v t) * V) t ∧
    HasDerivAt (fun s => turnPotential D f (u s) (v s))
      (-(D.X (u t) - f) * (f - D.Y (v t)) ^ 2 *
          turnU D (u t) (v t) * U +
        (D.X (u t) - f) ^ 2 * (f - D.Y (v t)) *
          turnV D (u t) (v t) * V) t := by
  have hxa := D.hX_anal (u t) (mem_univ _)
  have hya := D.hY_anal (v t) (mem_univ _)
  have hx := hxa.differentiableAt.hasDerivAt.comp t hu
  have hz := hya.differentiableAt.hasDerivAt.comp t hv
  have ha := hxa.deriv.differentiableAt.hasDerivAt.comp t hu
  have hb := hya.deriv.differentiableAt.hasDerivAt.comp t hv
  have hc := hxa.deriv.deriv.differentiableAt.hasDerivAt.comp t hu
  have he := hya.deriv.deriv.differentiableAt.hasDerivAt.comp t hv
  have hd := hx.sub hz
  have hp := hx.sub_const f
  have hq := hz.const_sub f
  have h₂ : 2 * (D.X (u t) - D.Y (v t)) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 hne)
  have h₃ : 2 * (D.X (u t) - D.Y (v t)) ^ 3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 3 hne)
  have h₄ : 4 * (D.X (u t) - D.Y (v t)) ^ 3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 3 hne)
  constructor
  · have hk := (((ha.pow 2).add (hb.pow 2)).div
        ((hd.pow 3).const_mul 2) h₃).sub
        ((hc.sub he).div ((hd.pow 2).const_mul 2) h₂)
    convert hk using 1 <;> try rfl
    norm_num [turnU, turnV]
    field_simp
    <;> ring
  · have h₁ := (((hq.pow 2).mul ((hp.const_mul 3).add hq)).mul
      (ha.pow 2)).neg
    have h₂' := ((hp.pow 2).mul (hp.add (hq.const_mul 3))).mul
      (hb.pow 2)
    have h₃' := (((hp.const_mul 2).mul hq).mul
      ((hq.mul hc).add (hp.mul he))).mul hd
    have hH := ((h₁.add h₂').add h₃').div ((hd.pow 3).const_mul 4) h₄
    convert hH using 1 <;> try rfl
    norm_num [turnU, turnV]
    field_simp
    <;> ring

private theorem turn_partials (D : LiouvilleSphereData) (u v : ℝ)
    (hd : D.X u - D.Y v ≠ 0) :
    deriv (fun x => liouvilleCurvRaw D x v) u = turnU D u v ∧
    deriv (fun z => liouvilleCurvRaw D u z) v = turnV D u v := by
  constructor
  · have h := (turn_chain D 0 (hasDerivAt_id' u)
      (hasDerivAt_const u v) hd).1.deriv
    simpa using h
  · have h := (turn_chain D 0 (hasDerivAt_const v u)
      (hasDerivAt_id' v) hd).1.deriv
    simpa using h

private def turnAlong (θ t : ℝ) : ℝ :=
  turnPotential D (liouvilleMixedF D sys θ) (sys.u t θ) (sys.v t θ)

private theorem turnAlong_deriv (henergy : TurnEnergy sys)
    (θ t : ℝ) (ht : 0 ≤ t)
    (hgood : liouvilleMixedF D sys θ ≠ 0 ∨ sys.B t θ ≠ 0) :
    HasDerivAt (turnAlong sys θ)
      ((sys.B t θ) ^ 3 * sys.KN t θ) t := by
  have hd := mixed_denominator sys henergy θ t ht hgood
  have hnb : ¬ IsBranchPoint D (sys.γ t θ) := by
    rw [sys.hγ_lift t θ]
    exact turn_nonbranch D _ _ hd
  have h := (turn_chain D (liouvilleMixedF D sys θ)
    (sys.hu_deriv t θ hnb) (sys.hv_deriv t θ hnb) hd).2
  obtain ⟨hu, hv⟩ := turn_partials D _ _ hd
  obtain ⟨hpu, hpv⟩ := henergy θ t ht
  have hp : D.X (sys.u t θ) - liouvilleMixedF D sys θ =
      (sys.pu t θ) ^ 2 := by linarith
  have hq := hpv hnb
  convert h using 1 <;> try rfl
  rw [sys.hB_def t θ hnb, sys.hKN_def t θ hnb, hu, hv, hp, ← hq]
  ring

private theorem mixed_stationary_energy_ne
    (henergy : TurnEnergy sys)
    (hr_pos : 0 < -D.Y v₀) (hx_pos : 0 < D.X u₀)
    (θ : ℝ) (hB0 : sys.B 0 θ = 0) :
    liouvilleMixedF D sys θ ≠ 0 := by
  have hb := (mixed_invariants sys henergy θ 0 le_rfl).2
  rw [(sys.hinit θ).1, (sys.hinit θ).2.1, hB0] at hb
  intro hf
  rw [hf, sub_zero, zero_sub, zero_pow (by norm_num : 2 ≠ 0)] at hb
  exact (mul_pos hx_pos hr_pos).ne hb

private theorem mixed_stationary_balance
    (henergy : TurnEnergy sys)
    (θ : ℝ) (hθ : sys.T₁_fin θ)
    (hf : liouvilleMixedF D sys θ ≠ 0)
    (hflux : (∫ t in (0 : ℝ)..sys.T₁ θ, sys.KN t θ * (sys.B t θ) ^ 3) = 0) :
    turnAlong sys θ (sys.T₁ θ) = turnAlong sys θ 0 := by
  have hT := (sys.hT₁_nth θ hθ).2.1
  have hB : Continuous (fun t => sys.B t θ) :=
    continuous_iff_continuousAt.mpr (fun t => (sys.hB_diff_t t θ).continuousAt)
  have hi := ((sys.hKN_cont_t θ).mul (hB.pow 3)).intervalIntegrable
    (0 : ℝ) (sys.T₁ θ) (μ := volume)
  have hd : ∀ t ∈ uIcc (0 : ℝ) (sys.T₁ θ),
      HasDerivAt (turnAlong sys θ) (sys.KN t θ * (sys.B t θ) ^ 3) t := by
    rw [uIcc_of_le hT.le]
    intro t ht
    rw [mul_comm]
    exact turnAlong_deriv sys henergy θ t ht.1 (Or.inl hf)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [hflux] at he
  exact sub_eq_zero.mp he.symm

private theorem mixed_profile_weight
    (henergy : TurnEnergy sys) (θ : ℝ)
    {w : ℝ → ℝ} {c : ℝ}
    (hw : ContinuousOn w (Icc (0 : ℝ) (sys.T₁ θ)))
    (he : ∀ t ∈ Ioo (0 : ℝ) (sys.T₁ θ), sys.B t θ ≠ 0 →
      (sys.B t θ) ^ 4 * w t = turnAlong sys θ t - c) :
    TurnWeight sys θ w := by
  refine ⟨hw, ?_⟩
  intro t ht hne
  have hh := (turnAlong_deriv sys henergy θ t ht.1.le (Or.inr hne)).sub_const c
  apply hh.congr_of_eventuallyEq
  have hb := (sys.hB_diff_t t θ).continuousAt.eventually_ne hne
  filter_upwards [Ioo_mem_nhds ht.1 ht.2, hb] with x hx hbx
  exact he x hx hbx

private def turnFold (a x : ℝ) : ℝ :=
  |x - (⌊x / a + 1 / 2⌋ : ℤ) * a|

private theorem turnFold_mem {a : ℝ} (ha : 0 < a) (x : ℝ) :
    turnFold a x ∈ Icc (0 : ℝ) (a / 2) := by
  let k : ℤ := ⌊x / a + 1 / 2⌋
  have h₁ : (k : ℝ) ≤ x / a + 1 / 2 := Int.floor_le _
  have h₂ : x / a + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have h₃ := (le_div_iff₀ ha).mp
    (show (k : ℝ) - 1 / 2 ≤ x / a by linarith)
  have h₄ := (div_lt_iff₀ ha).mp
    (show x / a < (k : ℝ) + 1 / 2 by linarith)
  change |x - (k : ℝ) * a| ∈ Icc (0 : ℝ) (a / 2)
  exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private theorem turnFold_le {a : ℝ} (ha : 0 < a) (x : ℝ) (m : ℤ) :
    turnFold a x ≤ |x - (m : ℝ) * a| := by
  let k : ℤ := ⌊x / a + 1 / 2⌋
  have hk : |x - (k : ℝ) * a| ≤ a / 2 := (turnFold_mem ha x).2
  have hb := abs_le.mp hk
  change |x - (k : ℝ) * a| ≤ _
  rcases lt_trichotomy m k with h | h | h
  · have hi : (m : ℝ) + 1 ≤ (k : ℝ) := by
      exact_mod_cast (show m + 1 ≤ k by omega)
    have hm := mul_le_mul_of_nonneg_right hi ha.le
    exact hk.trans ((show a / 2 ≤ x - (m : ℝ) * a by
      linarith [hb.1]).trans (le_abs_self _))
  · rw [h]
  · have hi : (k : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast (show k + 1 ≤ m by omega)
    have hm := mul_le_mul_of_nonneg_right hi ha.le
    exact hk.trans ((show a / 2 ≤ -(x - (m : ℝ) * a) by
      linarith [hb.2]).trans (neg_le_abs _))

private theorem turnFold_cont {a : ℝ} (ha : 0 < a) :
    Continuous (turnFold a) := by
  have hle : ∀ x y : ℝ, turnFold a x - turnFold a y ≤ |x - y| := by
    intro x y
    let k : ℤ := ⌊y / a + 1 / 2⌋
    have h := turnFold_le ha x k
    have hh := abs_add_le (x - y) (y - (k : ℝ) * a)
    rw [show x - y + (y - (k : ℝ) * a) = x - (k : ℝ) * a by ring] at hh
    change turnFold a x - |y - (k : ℝ) * a| ≤ _
    linarith
  rw [continuous_iff_continuousAt]
  intro x
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  refine ⟨ε, hε, ?_⟩
  intro y hy
  rw [Real.dist_eq] at hy ⊢
  have h := hle x y
  rw [abs_sub_comm] at h
  exact abs_lt.mpr ⟨by linarith, (hle y x).trans_lt hy⟩

private theorem turnFold_data {a : ℝ} {g : ℝ → ℝ}
    (hg : AnalyticOnNhd ℝ g univ)
    (he : ∀ x, g (-x) = g x)
    (hp : Function.Periodic g a) (x : ℝ) :
    g (turnFold a x) = g x ∧
    (deriv g (turnFold a x)) ^ 2 = (deriv g x) ^ 2 ∧
    deriv (deriv g) (turnFold a x) = deriv (deriv g) x := by
  let k : ℤ := ⌊x / a + 1 / 2⌋
  obtain ⟨e, he₁, he₂⟩ :
      ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
        e * turnFold a x + (k : ℝ) * a = x := by
    change ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      e * |x - (k : ℝ) * a| + (k : ℝ) * a = x
    rcases le_total 0 (x - (k : ℝ) * a) with h | h
    · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h]; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h]; ring⟩
  let L : ℝ → ℝ := fun z => e * z + (k : ℝ) * a
  have hL : ∀ z, HasDerivAt L e z := by
    intro z
    simpa only [mul_one] using
      (((hasDerivAt_id' z).const_mul e).add_const ((k : ℝ) * a))
  have h₀ : (fun z => g (L z)) = g := by
    funext z
    have hper := hp.zsmul k (e * z)
    rw [zsmul_eq_mul] at hper
    change g (e * z + (k : ℝ) * a) = g z
    rw [hper]
    rcases he₁ with h | h
    · simp [h]
    · simp [h, he]
  have h₁ : (fun z => deriv g (L z) * e) = deriv g := by
    funext z
    have hd := (hg (L z) (mem_univ _)).differentiableAt.hasDerivAt.comp z (hL z)
    change HasDerivAt (fun w => g (L w)) (deriv g (L z) * e) z at hd
    rw [h₀] at hd
    exact hd.deriv.symm
  have h₂ : deriv (deriv g) (turnFold a x) =
      deriv (deriv g) (L (turnFold a x)) * e * e := by
    have hd := ((hg (L (turnFold a x)) (mem_univ _)).deriv.differentiableAt.hasDerivAt.comp
      (turnFold a x) (hL _)).mul_const e
    change HasDerivAt (fun z => deriv g (L z) * e)
      (deriv (deriv g) (L (turnFold a x)) * e * e) (turnFold a x) at hd
    rw [h₁] at hd
    exact hd.deriv
  have hLx : L (turnFold a x) = x := he₂
  have hv := congrFun h₀ (turnFold a x)
  have hd := congrFun h₁ (turnFold a x)
  change g (L (turnFold a x)) = g (turnFold a x) at hv
  change deriv g (L (turnFold a x)) * e = deriv g (turnFold a x) at hd
  rw [hLx] at hv hd h₂
  refine ⟨hv.symm, ?_, ?_⟩
  · rw [← hd]
    rcases he₁ with h | h <;> rw [h] <;> ring
  · rw [h₂]
    rcases he₁ with h | h <;> rw [h] <;> ring

private theorem turnFold_X (D : LiouvilleSphereData) (x : ℝ) :
    D.X (turnFold D.a x) = D.X x ∧
    (deriv D.X (turnFold D.a x)) ^ 2 = (deriv D.X x) ^ 2 ∧
    deriv (deriv D.X) (turnFold D.a x) = deriv (deriv D.X) x :=
  turnFold_data D.hX_anal D.hX_even D.hX_per x

private theorem turnFold_Y (D : LiouvilleSphereData) (x : ℝ) :
    D.Y (turnFold D.b x) = D.Y x ∧
    (deriv D.Y (turnFold D.b x)) ^ 2 = (deriv D.Y x) ^ 2 ∧
    deriv (deriv D.Y) (turnFold D.b x) = deriv (deriv D.Y) x :=
  turnFold_data D.hY_anal D.hY_even D.hY_per x

private theorem turnPotential_fold_u (D : LiouvilleSphereData) (f u v : ℝ) :
    turnPotential D f (turnFold D.a u) v = turnPotential D f u v := by
  obtain ⟨hx, ha, hc⟩ := turnFold_X D u
  unfold turnPotential
  simp only [hx, ha, hc]

private theorem turnPotential_fold_v (D : LiouvilleSphereData) (f u v : ℝ) :
    turnPotential D f u (turnFold D.b v) = turnPotential D f u v := by
  obtain ⟨hz, hb, he⟩ := turnFold_Y D v
  unfold turnPotential
  simp only [hz, hb, he]

private theorem turn_Y_strict (hg : TurnGeometry D) :
    StrictAntiOn D.Y (Icc (0 : ℝ) (D.b / 2)) := by
  intro x hx y hy hxy
  have hd : ∀ z : ℝ, DifferentiableAt ℝ D.Y z :=
    fun z => (D.hY_anal z (mem_univ _)).differentiableAt
  have hc : ContinuousOn D.Y (Icc x y) :=
    fun z _ => (hd z).continuousAt.continuousWithinAt
  obtain ⟨z, hz, he⟩ := exists_deriv_eq_slope D.Y hxy hc
    (fun z _ => (hd z).differentiableWithinAt)
  have hneg := hg.1 z ⟨hx.1.trans_lt hz.1, hz.2.trans_le hy.2⟩
  change 0 < deriv (-D.Y) z at hneg
  rw [(hd z).hasDerivAt.neg.deriv, he] at hneg
  have hq := neg_pos.mp hneg
  rw [div_lt_iff₀ (sub_pos.mpr hxy), zero_mul] at hq
  exact sub_neg.mp hq

private theorem turn_folded_Y_cont (hg : TurnGeometry D) :
    Continuous (fun q : ℝ × ℝ => turnFold D.b (sys.v q.1 q.2)) := by
  let r : ℝ × ℝ → ℝ := fun q => turnFold D.b (sys.v q.1 q.2)
  let I := Icc (0 : ℝ) (D.b / 2)
  have hr : ∀ q, r q ∈ I := fun q => turnFold_mem D.hb _
  have he : ∀ q, D.Y (r q) = D.Y (sys.v q.1 q.2) :=
    fun q => (turnFold_Y D _).1
  have hy : Continuous D.Y := continuous_iff_continuousAt.mpr
    (fun x => (D.hY_anal x (mem_univ _)).continuousAt)
  change Continuous r
  rw [continuous_iff_continuousAt]
  intro q
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  let S := I ∩ (Metric.ball (r q) ε)ᶜ
  have hS : IsCompact S :=
    isCompact_Icc.inter_right Metric.isOpen_ball.isClosed_compl
  have hclosed := (hS.image hy).isClosed
  have hout : D.Y (sys.v q.1 q.2) ∉ D.Y '' S := by
    rintro ⟨x, hx, hxy⟩
    have hxr : x = r q :=
      (turn_Y_strict hg).injOn hx.1 (hr q) (hxy.trans (he q).symm)
    exact hx.2 (hxr.symm ▸ Metric.mem_ball_self hε)
  have hm : ∀ᶠ p in 𝓝 q, D.Y (sys.v p.1 p.2) ∉ D.Y '' S :=
    sys.hz_cont.continuousAt.eventually (hclosed.isOpen_compl.mem_nhds hout)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hm
  refine ⟨δ, hδ, ?_⟩
  intro p hp
  by_contra h
  exact hsub (Metric.mem_ball.mpr hp)
    ⟨r p, ⟨hr p, fun hh => h (Metric.mem_ball.mp hh)⟩, he p⟩

private theorem turn_X_half_pos (D : LiouvilleSphereData)
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (D.a / 2)) :
    0 < D.X x := by
  apply D.hX_pos
  intro k he
  rcases le_or_gt k 0 with hk | hk
  · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    have hm := mul_nonpos_of_nonpos_of_nonneg hk' D.ha.le
    linarith [hx.1]
  · have hk' : (1 : ℝ) ≤ k := by
      exact_mod_cast (show 1 ≤ k by omega)
    have hm := mul_le_mul_of_nonneg_right hk' D.ha.le
    linarith [hx.2, D.ha]

private theorem turnPotential_u_lt (hg : TurnGeometry D)
    {f v l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ D.a / 2) (hlr : l < r)
    (hq : 0 < f - D.Y v)
    (hp : ∀ x ∈ Icc l r, f ≤ D.X x)
    (hp' : ∀ x ∈ Ioo l r, f < D.X x) :
    turnPotential D f l v < turnPotential D f r v := by
  let P : ℝ → ℝ := fun x => turnPotential D f x v
  have hd : ∀ x ∈ Icc l r,
      HasDerivAt P (-(D.X x - f) * (f - D.Y v) ^ 2 * turnU D x v) x := by
    intro x hx
    have hne : D.X x - D.Y v ≠ 0 := by linarith [hp x hx]
    have h := (turn_chain D f (hasDerivAt_id' x)
      (hasDerivAt_const x v) hne).2
    simpa only [mul_one, mul_zero, add_zero] using h
  have hc : ContinuousOn P (Icc l r) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope P
    (fun x => -(D.X x - f) * (f - D.Y v) ^ 2 * turnU D x v)
    hlr hc (fun x hx => hd x ⟨hx.1.le, hx.2.le⟩)
  have hpx := sub_pos.mpr (hp' x hx)
  have hne : D.X x - D.Y v ≠ 0 := by linarith
  have hu := hg.2.2.2.1 x ⟨hl.trans_lt hx.1, hx.2.trans_le hr⟩ v
  rw [(turn_partials D x v hne).1] at hu
  have hpos := mul_pos_of_neg_of_neg
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hpx) (sq_pos_of_pos hq)) hu
  rw [he, lt_div_iff₀ (sub_pos.mpr hlr), zero_mul] at hpos
  exact sub_pos.mp hpos

private theorem turnPotential_v_lt (hg : TurnGeometry D)
    {f u l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ D.b / 2) (hlr : l < r)
    (hp : 0 < D.X u - f) (hfl : D.Y l ≤ f) :
    turnPotential D f u l < turnPotential D f u r := by
  let P : ℝ → ℝ := fun x => turnPotential D f u x
  have hq : ∀ x ∈ Icc l r, D.Y x ≤ f := by
    intro x hx
    exact ((turn_Y_strict hg).antitoneOn
      ⟨hl, hlr.le.trans hr⟩ ⟨hl.trans hx.1, hx.2.trans hr⟩ hx.1).trans hfl
  have hd : ∀ x ∈ Icc l r,
      HasDerivAt P ((D.X u - f) ^ 2 * (f - D.Y x) * turnV D u x) x := by
    intro x hx
    have hne : D.X u - D.Y x ≠ 0 := by linarith [hq x hx]
    have h := (turn_chain D f (hasDerivAt_const x u)
      (hasDerivAt_id' x) hne).2
    simpa only [mul_one, mul_zero, zero_add] using h
  have hc : ContinuousOn P (Icc l r) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope P
    (fun x => (D.X u - f) ^ 2 * (f - D.Y x) * turnV D u x)
    hlr hc (fun x hx => hd x ⟨hx.1.le, hx.2.le⟩)
  have hqx := (turn_Y_strict hg
    (show l ∈ Icc (0 : ℝ) (D.b / 2) from ⟨hl, hlr.le.trans hr⟩)
    (show x ∈ Icc (0 : ℝ) (D.b / 2) from
      ⟨hl.trans hx.1.le, hx.2.le.trans hr⟩) hx.1).trans_le hfl
  have hne : D.X u - D.Y x ≠ 0 := by linarith
  have hv := hg.2.2.2.2 u x ⟨hl.trans_lt hx.1, hx.2.trans_le hr⟩
  rw [(turn_partials D u x hne).2] at hv
  have hpos := mul_pos (mul_pos (sq_pos_of_pos hp) (sub_pos.mpr hqx)) hv
  rw [he, lt_div_iff₀ (sub_pos.mpr hlr), zero_mul] at hpos
  exact sub_pos.mp hpos

private theorem turnPotential_zero_X {u v : ℝ} (hx : D.X u = 0) :
    turnPotential D 0 u v = 0 := by
  have hm : IsLocalMin D.X u := by
    change ∀ᶠ x in 𝓝 u, D.X u ≤ D.X x
    rw [hx]
    exact Eventually.of_forall (turn_X_nonneg D)
  simp [turnPotential, hx, hm.deriv_eq_zero]

private theorem turnPotential_zero_Y {u v : ℝ} (hz : D.Y v = 0) :
    turnPotential D 0 u v = 0 := by
  have hm : IsLocalMax D.Y v := by
    change ∀ᶠ x in 𝓝 v, D.Y x ≤ D.Y v
    rw [hz]
    exact Eventually.of_forall (turn_Y_nonpos D)
  simp [turnPotential, hz, hm.deriv_eq_zero]

private theorem turnPotential_zero_bounds (hg : TurnGeometry D) (u v : ℝ) :
    0 ≤ turnPotential D 0 u v ∧
    turnPotential D 0 u v ≤ turnPotential D 0 (D.a / 2) v := by
  rcases (turn_Y_nonpos D v).eq_or_lt with hv | hv
  · rw [turnPotential_zero_Y hv, turnPotential_zero_Y hv]
    exact ⟨le_rfl, le_rfl⟩
  have hmono : StrictMonoOn (fun x => turnPotential D 0 x v)
      (Icc (0 : ℝ) (D.a / 2)) := by
    intro x hx y hy hxy
    exact turnPotential_u_lt hg hx.1 hy.2 hxy (sub_pos.mpr hv)
      (fun z _ => turn_X_nonneg D z)
      (fun z hz => turn_X_half_pos D ⟨hx.1.trans_lt hz.1, hz.2.le.trans hy.2⟩)
  have ha : 0 ≤ D.a / 2 := by linarith [D.ha]
  have hfold := turnFold_mem D.ha u
  have hlo := hmono.monotoneOn ⟨le_rfl, ha⟩ hfold hfold.1
  have hhi := hmono.monotoneOn hfold ⟨ha, le_rfl⟩ hfold.2
  change turnPotential D 0 0 v ≤ turnPotential D 0 (turnFold D.a u) v at hlo
  change turnPotential D 0 (turnFold D.a u) v ≤ turnPotential D 0 (D.a / 2) v at hhi
  rw [turnPotential_zero_X D.hX_zero, turnPotential_fold_u] at hlo
  rw [turnPotential_fold_u] at hhi
  exact ⟨hlo, hhi⟩

private theorem turnAlong_cont (hg : TurnGeometry D) (henergy : TurnEnergy sys)
    (θ t : ℝ) (ht : 0 ≤ t) :
    ContinuousAt (turnAlong sys θ) t := by
  by_cases hgood : liouvilleMixedF D sys θ ≠ 0 ∨ sys.B t θ ≠ 0
  · exact (turnAlong_deriv sys henergy θ t ht hgood).continuousAt
  push_neg at hgood
  obtain ⟨hf, hb⟩ := hgood
  have hi := (mixed_invariants sys henergy θ t ht).2
  rw [hf, hb, sub_zero, zero_sub, zero_pow (by norm_num : 2 ≠ 0)] at hi
  have hzero : turnAlong sys θ t = 0 := by
    unfold turnAlong
    rw [hf]
    rcases mul_eq_zero.mp hi.symm with h | h
    · exact turnPotential_zero_X h
    · exact turnPotential_zero_Y (neg_eq_zero.mp h)
  by_cases hd : D.X (sys.u t θ) - D.Y (sys.v t θ) ≠ 0
  · have hnb : ¬ IsBranchPoint D (sys.γ t θ) := by
      rw [sys.hγ_lift]
      exact turn_nonbranch D _ _ hd
    exact (turn_chain D (liouvilleMixedF D sys θ)
      (sys.hu_deriv t θ hnb) (sys.hv_deriv t θ hnb) hd).2.continuousAt
  have hz : D.Y (sys.v t θ) = 0 := by
    have he := not_ne_iff.mp hd
    linarith [turn_X_nonneg D (sys.u t θ), turn_Y_nonpos D (sys.v t θ)]
  let r : ℝ → ℝ := fun x => turnFold D.b (sys.v x θ)
  have hr : Continuous r :=
    (turn_folded_Y_cont sys hg).comp (continuous_id.prodMk continuous_const)
  let P : ℝ → ℝ := fun z => turnPotential D 0 (D.a / 2) z
  have ha := turn_X_half_pos D
    (show D.a / 2 ∈ Ioc (0 : ℝ) (D.a / 2) from
      ⟨by linarith [D.ha], le_rfl⟩)
  have hp : ContinuousAt P (r t) := by
    have hn : D.X (D.a / 2) - D.Y (r t) ≠ 0 := by
      linarith [turn_Y_nonpos D (r t)]
    exact (turn_chain D 0 (hasDerivAt_const (r t) (D.a / 2))
      (hasDerivAt_id' (r t)) hn).2.continuousAt
  have he : P (r t) = 0 := by
    dsimp [P, r]
    rw [turnPotential_fold_v, turnPotential_zero_Y hz]
  have hlim : Tendsto (fun x => P (r x)) (𝓝 t) (𝓝 0) := by
    rw [← he]
    exact hp.tendsto.comp hr.continuousAt.tendsto
  change Tendsto (turnAlong sys θ) (𝓝 t) (𝓝 (turnAlong sys θ t))
  rw [hzero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
  · intro x
    unfold turnAlong
    rw [hf]
    exact (turnPotential_zero_bounds hg _ _).1
  · intro x
    dsimp [turnAlong, P, r]
    rw [hf, turnPotential_fold_v]
    exact (turnPotential_zero_bounds hg _ _).2

private theorem turn_B_deriv_at_root (henergy : TurnEnergy sys)
    (θ s : ℝ) (hs : 0 < s)
    (hf : 0 < liouvilleMixedF D sys θ)
    (hB : sys.B s θ = 0)
    (hB' : deriv (fun t => sys.B t θ) s ≠ 0) :
    D.X (sys.u s θ) = liouvilleMixedF D sys θ ∧
    deriv D.X (sys.u s θ) ≠ 0 := by
  have hnb : ∀ x : ℝ, 0 ≤ x → ¬ IsBranchPoint D (sys.γ x θ) := by
    intro x hx
    rw [sys.hγ_lift]
    exact turn_nonbranch D _ _
      (mixed_denominator sys henergy θ x hx (Or.inl hf.ne'))
  have hbs := hnb s hs.le
  have hq := (henergy θ s hs.le).2 hbs
  have hv : sys.pv s θ ≠ 0 := by
    intro h
    rw [h] at hq
    nlinarith [turn_Y_nonpos D (sys.v s θ)]
  rw [sys.hB_def s θ hbs] at hB
  have hu := (mul_eq_zero.mp hB).resolve_right hv
  have hx := (henergy θ s hs.le).1
  rw [hu, zero_pow (by norm_num : 2 ≠ 0), sub_zero] at hx
  refine ⟨hx, ?_⟩
  intro hzero
  have hd := (sys.hpu_deriv s θ hbs).mul (sys.hpv_deriv s θ hbs)
  have he : (fun t => sys.B t θ) =ᶠ[𝓝 s]
      (fun t => sys.pu t θ * sys.pv t θ) := by
    filter_upwards [lt_mem_nhds hs] with t ht
    exact sys.hB_def t θ (hnb t ht.le)
  apply hB'
  rw [(hd.congr_of_eventuallyEq he).deriv]
  simp [hu, hzero]

private theorem turn_path_between {r : ℝ → ℝ} (hr : Continuous r)
    {T s t x : ℝ} (hs : s ∈ Ioo (0 : ℝ) T) (ht : t ∈ Ioo (0 : ℝ) T)
    (hx : (r s ≤ x ∧ x ≤ r t) ∨ (r t ≤ x ∧ x ≤ r s)) :
    ∃ z ∈ Ioo (0 : ℝ) T, r z = x := by
  rcases le_total s t with h | h
  · have hex : ∃ z ∈ Icc s t, r z = x := by
      rcases hx with hx | hx
      · exact intermediate_value_Icc h hr.continuousOn hx
      · exact intermediate_value_Icc' h hr.continuousOn hx
    obtain ⟨z, hz, he⟩ := hex
    exact ⟨z, ⟨hs.1.trans_le hz.1, hz.2.trans_lt ht.2⟩, he⟩
  · have hex : ∃ z ∈ Icc t s, r z = x := by
      rcases hx with hx | hx
      · exact intermediate_value_Icc' h hr.continuousOn hx
      · exact intermediate_value_Icc h hr.continuousOn hx
    obtain ⟨z, hz, he⟩ := hex
    exact ⟨z, ⟨ht.1.trans_le hz.1, hz.2.trans_lt hs.2⟩, he⟩

private theorem turn_positive_sign (hg : TurnGeometry D)
    (henergy : TurnEnergy sys)
    (θ s : ℝ) (hs : s ∈ Ioo (0 : ℝ) (sys.T₁ θ))
    (hf : 0 < liouvilleMixedF D sys θ)
    (hsB : sys.B s θ = 0)
    (hsB' : deriv (fun t => sys.B t θ) s ≠ 0)
    (hu : ∀ t ∈ Ioo (0 : ℝ) (sys.T₁ θ), sys.B t θ = 0 → t = s) :
    ∃ σ : ℝ, ∀ t ∈ Ioo (0 : ℝ) (sys.T₁ θ), t ≠ s →
      0 < σ * (turnAlong sys θ t - turnAlong sys θ s) := by
  let f := liouvilleMixedF D sys θ
  let r : ℝ → ℝ := fun t => turnFold D.a (sys.u t θ)
  let I := Ioo (0 : ℝ) (sys.T₁ θ)
  have hr : Continuous r :=
    (turnFold_cont D.ha).comp (sys.hu_cont_posF θ hf)
  have hrmem : ∀ t, r t ∈ Icc (0 : ℝ) (D.a / 2) :=
    fun t => turnFold_mem D.ha _
  have hrX : ∀ t, D.X (r t) = D.X (sys.u t θ) :=
    fun t => (turnFold_X D _).1
  obtain ⟨hxs, hds⟩ := turn_B_deriv_at_root sys henergy θ s hs.1 hf hsB hsB'
  have hroot : D.X (r s) = f := (hrX s).trans hxs
  have hdroot : deriv D.X (r s) ≠ 0 := by
    intro h
    have hh : (deriv D.X (r s)) ^ 2 = (deriv D.X (sys.u s θ)) ^ 2 :=
      (turnFold_X D _).2.1
    rw [h, zero_pow (by norm_num : 2 ≠ 0)] at hh
    exact (pow_ne_zero 2 hds) hh.symm
  have hp : ∀ t ∈ I, f ≤ D.X (r t) := by
    intro t ht
    rw [hrX]
    dsimp [f]
    linarith [(henergy θ t ht.1.le).1, sq_nonneg (sys.pu t θ)]
  have hp' : ∀ t ∈ I, t ≠ s → f < D.X (r t) := by
    intro t ht hts
    apply lt_of_le_of_ne (hp t ht)
    intro he
    have hb := (mixed_invariants sys henergy θ t ht.1.le).2
    have hx : D.X (sys.u t θ) = liouvilleMixedF D sys θ :=
      (hrX t).symm.trans he.symm
    rw [hx, sub_self, zero_mul] at hb
    exact hts (hu t ht (by nlinarith))
  have hseg : ∀ t ∈ I, ∀ x,
      ((r s ≤ x ∧ x ≤ r t) ∨ (r t ≤ x ∧ x ≤ r s)) →
      f ≤ D.X x ∧ (x ≠ r s → f < D.X x) := by
    intro t ht x hx
    obtain ⟨z, hz, rfl⟩ := turn_path_between hr hs ht hx
    exact ⟨hp z hz, fun h => hp' z hz (fun he => h (congrArg r he))⟩
  have hside : (∀ t ∈ I, t ≠ s → r s < r t) ∨
      (∀ t ∈ I, t ≠ s → r t < r s) := by
    by_cases hleft : ∃ t ∈ I, r t < r s
    · obtain ⟨a, ha, has⟩ := hleft
      right
      intro t ht hts
      rcases lt_trichotomy (r t) (r s) with h | h | h
      · exact h
      · have hh := hp' t ht hts
        rw [h, hroot] at hh
        exact (lt_irrefl _ hh).elim
      · have hm : IsLocalMin D.X (r s) := by
          change ∀ᶠ x in 𝓝 (r s), D.X (r s) ≤ D.X x
          filter_upwards [Icc_mem_nhds has h] with x hx
          rw [hroot]
          rcases le_total x (r s) with hx' | hx'
          · exact (hseg a ha x (Or.inr ⟨hx.1, hx'⟩)).1
          · exact (hseg t ht x (Or.inl ⟨hx', hx.2⟩)).1
        exact (hdroot hm.deriv_eq_zero).elim
    · left
      intro t ht hts
      have hh : r s ≤ r t := le_of_not_gt (fun h => hleft ⟨t, ht, h⟩)
      apply lt_of_le_of_ne hh
      intro he
      have hlt := hp' t ht hts
      rw [← he, hroot] at hlt
      exact lt_irrefl _ hlt
  have he : ∀ t, turnAlong sys θ t = turnPotential D f (r t) (sys.v t θ) :=
    fun t => (turnPotential_fold_u D f _ _).symm
  have hanchor : ∀ t, turnAlong sys θ s =
      turnPotential D f (r s) (sys.v t θ) := by
    intro t
    rw [he]
    have h₁ : D.X (r s) - D.Y (sys.v s θ) ≠ 0 := by
      rw [hroot]
      dsimp [f]
      linarith [turn_Y_nonpos D (sys.v s θ)]
    have h₂ : D.X (r s) - D.Y (sys.v t θ) ≠ 0 := by
      rw [hroot]
      dsimp [f]
      linarith [turn_Y_nonpos D (sys.v t θ)]
    rw [← hroot, turnPotential_left D _ _ h₁, turnPotential_left D _ _ h₂]
  have hq : ∀ t, 0 < f - D.Y (sys.v t θ) := by
    intro t
    dsimp [f]
    linarith [turn_Y_nonpos D (sys.v t θ)]
  rcases hside with hright | hleft
  · refine ⟨1, ?_⟩
    intro t ht hts
    rw [one_mul, he t, hanchor t]
    apply sub_pos.mpr
    exact turnPotential_u_lt hg (hrmem s).1 (hrmem t).2
      (hright t ht hts) (hq t)
      (fun x hx => (hseg t ht x (Or.inl hx)).1)
      (fun x hx => (hseg t ht x (Or.inl ⟨hx.1.le, hx.2.le⟩)).2 hx.1.ne')
  · refine ⟨-1, ?_⟩
    intro t ht hts
    rw [neg_one_mul, neg_sub, he t, hanchor t]
    apply sub_pos.mpr
    exact turnPotential_u_lt hg (hrmem t).1 (hrmem s).2
      (hleft t ht hts) (hq t)
      (fun x hx => (hseg t ht x (Or.inr hx)).1)
      (fun x hx => (hseg t ht x (Or.inr ⟨hx.1.le, hx.2.le⟩)).2 hx.2.ne)

private theorem turn_nonpositive_sign (hg : TurnGeometry D)
    (henergy : TurnEnergy sys)
    (θ s : ℝ) (hs : 0 ≤ s)
    (hf : liouvilleMixedF D sys θ ≤ 0)
    (hsB : sys.B s θ = 0)
    (t : ℝ) (ht : 0 ≤ t) (htB : sys.B t θ ≠ 0) :
    turnAlong sys θ s < turnAlong sys θ t := by
  let f := liouvilleMixedF D sys θ
  have hpt : 0 < D.X (sys.u t θ) - f := by
    have hi := (mixed_invariants sys henergy θ t ht).2
    have hle := turn_X_nonneg D (sys.u t θ)
    change 0 < D.X (sys.u t θ) - liouvilleMixedF D sys θ
    apply lt_of_le_of_ne (by linarith)
    intro he
    rw [← he, zero_mul] at hi
    exact (pow_ne_zero 2 htB) hi
  have hqt : D.Y (sys.v t θ) < f := by
    obtain ⟨hq, hb⟩ := mixed_invariants sys henergy θ t ht
    apply lt_of_le_of_ne (sub_nonneg.mp hq)
    intro he
    change D.Y (sys.v t θ) = liouvilleMixedF D sys θ at he
    rw [he, sub_self, mul_zero] at hb
    exact (pow_ne_zero 2 htB) hb
  obtain ⟨l, hl, hyl, hanchor⟩ :
      ∃ l ∈ Icc (0 : ℝ) (D.b / 2), D.Y l = f ∧
        turnAlong sys θ s = turnPotential D f (sys.u t θ) l := by
    have hi := (mixed_invariants sys henergy θ s hs).2
    rw [hsB, zero_pow (by norm_num : 2 ≠ 0)] at hi
    rcases mul_eq_zero.mp hi.symm with hp | hq
    · have hx := turn_X_nonneg D (sys.u s θ)
      have hf0 : f = 0 := by dsimp [f]; linarith
      have hxs : D.X (sys.u s θ) = 0 := by linarith
      refine ⟨0, ⟨le_rfl, by linarith [D.hb]⟩, D.hY_zero.trans hf0.symm, ?_⟩
      change turnPotential D f (sys.u s θ) (sys.v s θ) = _
      rw [hf0, turnPotential_zero_X hxs, turnPotential_zero_Y D.hY_zero]
    · let l := turnFold D.b (sys.v s θ)
      have hyl : D.Y l = f :=
        (turnFold_Y D _).1.trans (sub_eq_zero.mp hq).symm
      refine ⟨l, turnFold_mem D.hb _, hyl, ?_⟩
      have hds : D.X (sys.u s θ) - D.Y l ≠ 0 ∨
          D.X (sys.u s θ) = 0 ∧ f = 0 := by
        by_cases hd : D.X (sys.u s θ) - D.Y l = 0
        · right
          have hx := turn_X_nonneg D (sys.u s θ)
          have hf' : f ≤ 0 := hf
          constructor <;> linarith
        · exact Or.inl hd
      change turnPotential D f (sys.u s θ) (sys.v s θ) = _
      rcases hds with hds | ⟨hxs, hf0⟩
      · have hdt : D.X (sys.u t θ) - D.Y l ≠ 0 := by
          rw [hyl]
          exact hpt.ne'
        rw [← turnPotential_fold_v D f (sys.u s θ) (sys.v s θ)]
        change turnPotential D f (sys.u s θ) l = _
        rw [← hyl, turnPotential_right D _ _ hds, turnPotential_right D _ _ hdt]
      · rw [hf0, turnPotential_zero_X hxs,
          turnPotential_zero_Y (hyl.trans hf0)]
  let r := turnFold D.b (sys.v t θ)
  have hr : r ∈ Icc (0 : ℝ) (D.b / 2) := turnFold_mem D.hb _
  have hyr : D.Y r < D.Y l := by
    rw [hyl]
    exact (turnFold_Y D _).1.trans_lt hqt
  have hlr : l < r := by
    by_contra h
    exact (not_lt_of_ge ((turn_Y_strict hg).antitoneOn hr hl
      (le_of_not_gt h))) hyr
  rw [hanchor]
  change _ < turnPotential D f (sys.u t θ) (sys.v t θ)
  rw [← turnPotential_fold_v D f (sys.u t θ) (sys.v t θ)]
  exact turnPotential_v_lt hg hl.1 hr.2 hlr hpt hyl.le

private theorem turn_ratio_between {P Q L : ℝ → ℝ} {a b : ℝ}
    (hab : a < b)
    (hp : ContinuousOn P (Icc a b))
    (hq : ContinuousOn Q (Icc a b))
    (hd : ∀ x ∈ Ioo a b,
      HasDerivAt P (deriv Q x * L x) x ∧ deriv Q x ≠ 0) :
    ∃ c ∈ Ioo a b, P b - P a = (Q b - Q a) * L c := by
  obtain ⟨c, hc, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope P
    (fun x => deriv Q x * L x) hab hp (fun x hx => (hd x hx).1)
    Q (deriv Q) hq
    (fun x hx => (differentiableAt_of_deriv_ne_zero (hd x hx).2).hasDerivAt)
  refine ⟨c, hc, ?_⟩
  apply mul_right_cancel₀ (hd c hc).2
  rw [← he]
  ring

private theorem turn_ratio_extension {T s : ℝ} {P B K : ℝ → ℝ}
    (hs : s ∈ Ioo (0 : ℝ) T)
    (hP : ContinuousOn P (Icc (0 : ℝ) T))
    (hB : ∀ t, DifferentiableAt ℝ B t)
    (hB' : Continuous (deriv B))
    (hK : Continuous K)
    (hz : B s = 0) (hdz : deriv B s ≠ 0)
    (hne : ∀ t ∈ Icc (0 : ℝ) T, t ≠ s → B t ≠ 0)
    (hd : ∀ t ∈ Ioo (0 : ℝ) T, B t ≠ 0 →
      HasDerivAt P (B t ^ 3 * K t) t) :
    ∃ w : ℝ → ℝ, ContinuousOn w (Icc (0 : ℝ) T) ∧
      ∀ t ∈ Icc (0 : ℝ) T, t ≠ s →
        w t = (P t - P s) / B t ^ 4 := by
  classical
  let L : ℝ → ℝ := fun t => K t / (4 * deriv B t)
  let Q : ℝ → ℝ := fun t => B t ^ 4
  let w : ℝ → ℝ := fun t => if t = s then L s else (P t - P s) / Q t
  have hBc : Continuous B := continuous_iff_continuousAt.mpr
    (fun t => (hB t).continuousAt)
  have hQc : Continuous Q := hBc.pow 4
  have hLc : ContinuousAt L s :=
    hK.continuousAt.div (continuousAt_const.mul hB'.continuousAt)
      (mul_ne_zero (by norm_num) hdz)
  have hQzero : Q s = 0 := by simp [Q, hz]
  have hloc : ∀ᶠ t in 𝓝 s, t ∈ Ioo (0 : ℝ) T ∧ deriv B t ≠ 0 := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2,
      hB'.continuousAt.eventually_ne hdz] with t ht hd
    exact ⟨ht, hd⟩
  have hder : ∀ x ∈ Ioo (0 : ℝ) T, x ≠ s → deriv B x ≠ 0 →
      HasDerivAt P (deriv Q x * L x) x ∧ deriv Q x ≠ 0 := by
    intro x hx hxs hdx
    have hbx := hne x ⟨hx.1.le, hx.2.le⟩ hxs
    have hq : deriv Q x = 4 * B x ^ 3 * deriv B x := by
      change deriv (B ^ 4) x = _
      simpa using ((hB x).hasDerivAt.pow 4).deriv
    rw [hq]
    constructor
    · convert hd x hx hbx using 1
      dsimp [L]
      field_simp
      <;> ring
    · exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hbx)) hdx
  have hwcs : ContinuousAt w s := by
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    have hsmall : ∀ᶠ t in 𝓝 s, dist (L t) (L s) < ε :=
      hLc.eventually (Metric.ball_mem_nhds _ hε)
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (hloc.and hsmall)
    refine ⟨δ, hδ, ?_⟩
    intro x hx
    have hx' := hsub (Metric.mem_ball.mpr hx)
    have hxI := hx'.1.1
    have hws : w s = L s := by simp [w]
    rw [hws]
    by_cases hxs : x = s
    · rw [hxs, hws, dist_self]
      exact hε
    have hwx : w x = (P x - P s) / Q x := by simp [w, hxs]
    have hqx : Q x ≠ 0 := pow_ne_zero 4
      (hne x ⟨hxI.1.le, hxI.2.le⟩ hxs)
    obtain ⟨c, hc, he⟩ : ∃ c : ℝ, c ∈ Metric.ball s δ ∧
        P x - P s = (Q x - Q s) * L c := by
      rcases lt_or_gt_of_ne hxs with h | h
      · have hseg : Icc x s ⊆ Icc (0 : ℝ) T :=
          fun _ ht => ⟨hxI.1.le.trans ht.1, ht.2.trans hs.2.le⟩
        have hball : ∀ z ∈ Ioo x s, z ∈ Metric.ball s δ := by
          intro z hz
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hz.2)]
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr h)] at hx
          linarith [hz.1]
        obtain ⟨c, hc, he⟩ := turn_ratio_between (L := L) h
          (hP.mono hseg) hQc.continuousOn
          (fun z hz => hder z (hsub (hball z hz)).1.1 hz.2.ne
            (hsub (hball z hz)).1.2)
        exact ⟨c, hball c hc, by linarith⟩
      · have hseg : Icc s x ⊆ Icc (0 : ℝ) T :=
          fun _ ht => ⟨hs.1.le.trans ht.1, ht.2.trans hxI.2.le⟩
        have hball : ∀ z ∈ Ioo s x, z ∈ Metric.ball s δ := by
          intro z hz
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1)]
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr h)] at hx
          linarith [hz.2]
        obtain ⟨c, hc, he⟩ := turn_ratio_between (L := L) h
          (hP.mono hseg) hQc.continuousOn
          (fun z hz => hder z (hsub (hball z hz)).1.1 hz.1.ne'
            (hsub (hball z hz)).1.2)
        exact ⟨c, hball c hc, he⟩
    rw [hwx, he, hQzero, sub_zero, mul_div_cancel_left₀ _ hqx]
    exact (hsub hc).2
  refine ⟨w, ?_, ?_⟩
  · intro t ht
    by_cases hts : t = s
    · subst t
      exact hwcs.continuousWithinAt
    have hq : Q t ≠ 0 := pow_ne_zero 4 (hne t ht hts)
    have hc : ContinuousWithinAt (fun x => (P x - P s) / Q x)
        (Icc (0 : ℝ) T) t :=
      ((hP t ht).sub continuousWithinAt_const).div
        hQc.continuousAt.continuousWithinAt hq
    apply hc.congr_of_eventuallyEq
    · have havoid : ∀ᶠ x in 𝓝 t, x ≠ s :=
        isClosed_singleton.isOpen_compl.mem_nhds
          (show t ∈ ({s} : Set ℝ)ᶜ from hts)
      filter_upwards [havoid.filter_mono nhdsWithin_le_nhds] with x hx
      simp [w, hx]
    · simp [w, hts]
  · intro t _ hts
    simp [w, hts, Q]

private theorem regular_profile
    (hg : TurnGeometry D)
    (hr_pos : 0 < -D.Y v₀) (hr_lt : -D.Y v₀ < -D.Y (D.b / 2))
    (hx_pos : 0 < D.X u₀) (hx_reg : ∀ u : ℝ, D.X u = D.X u₀ → deriv D.X u ≠ 0)
    (henergy : TurnEnergy sys)
    (θ : ℝ) (hθ : sys.T₁_fin θ)
    (hne : deriv (liouvilleMixedF D sys) θ ≠ 0)
    (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) (sys.T₁ θ))
    (hsB : sys.B s θ = 0)
    (huniq : ∀ t ∈ Ioo (0 : ℝ) (sys.T₁ θ), sys.B t θ = 0 → t = s) :
    ∃ (w : ℝ → ℝ) (σ : ℝ),
      ContinuousOn w (Icc (0 : ℝ) (sys.T₁ θ)) ∧
      (∀ t ∈ Ioo (0 : ℝ) (sys.T₁ θ), sys.B t θ ≠ 0 →
        (sys.B t θ) ^ 4 * w t = turnAlong sys θ t - turnAlong sys θ s) ∧
      (∀ t ∈ Ioo (0 : ℝ) (sys.T₁ θ), t ≠ s → 0 < σ * w t) := by
  have hn := sys.hT₁_nth θ hθ
  have hT := hn.2.1
  have hds : deriv (fun t => sys.B t θ) s ≠ 0 := by
    intro h
    have hw := mixed_wronskian sys θ s ⟨hs.1.le, hs.2.le⟩
    apply hne
    simpa [hsB, h] using hw
  have hBne : ∀ t ∈ Icc (0 : ℝ) (sys.T₁ θ), t ≠ s → sys.B t θ ≠ 0 := by
    intro t ht hts hb
    have hw := mixed_wronskian sys θ t ht
    have hy : sys.y t θ ≠ 0 := by
      intro hz
      apply hne
      simpa [hb, hz] using hw
    have ht' : t ∈ Ioo (0 : ℝ) (sys.T₁ θ) := by
      refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
      · intro h
        exact hy (h ▸ sys.hy_zero θ)
      · intro h
        exact hy (h.symm ▸ hn.2.2.1.1)
    exact hts (huniq t ht' hb)
  have hc : ContinuousOn (turnAlong sys θ) (Icc (0 : ℝ) (sys.T₁ θ)) :=
    fun t ht => (turnAlong_cont sys hg henergy θ t ht.1).continuousWithinAt
  obtain ⟨w, hw, he⟩ := turn_ratio_extension
    (P := turnAlong sys θ) (B := fun t => sys.B t θ)
    (K := fun t => sys.KN t θ)
    hs hc (fun t => sys.hB_diff_t t θ) (sys.hB_deriv_cont_t θ)
    (sys.hKN_cont_t θ) hsB hds hBne
    (fun t ht hb => turnAlong_deriv sys henergy θ t ht.1.le (Or.inr hb))
  obtain ⟨σ, hsign⟩ : ∃ σ : ℝ,
      ∀ t ∈ Ioo (0 : ℝ) (sys.T₁ θ), t ≠ s →
        0 < σ * (turnAlong sys θ t - turnAlong sys θ s) := by
    rcases le_or_gt (liouvilleMixedF D sys θ) 0 with hf | hf
    · refine ⟨1, ?_⟩
      intro t ht hts
      rw [one_mul]
      exact sub_pos.mpr (turn_nonpositive_sign sys hg henergy θ s hs.1.le hf
        hsB t ht.1.le (hBne t ⟨ht.1.le, ht.2.le⟩ hts))
    · exact turn_positive_sign sys hg henergy θ s hs hf hsB hds huniq
  refine ⟨w, σ, hw, ?_, ?_⟩
  · intro t ht hb
    have hts : t ≠ s := fun h => hb (h.symm ▸ hsB)
    rw [he t ⟨ht.1.le, ht.2.le⟩ hts]
    exact mul_div_cancel₀ _ (pow_ne_zero 4 hb)
  · intro t ht hts
    have hb := hBne t ⟨ht.1.le, ht.2.le⟩ hts
    rw [he t ⟨ht.1.le, ht.2.le⟩ hts, ← mul_div_assoc]
    exact div_pos (hsign t ht hts) (by
      have h := sq_pos_of_ne_zero hb
      nlinarith [sq_pos_of_pos h])

private theorem turnMass_ne_of_sign
    (θ : ℝ) (hθ : sys.T₁_fin θ)
    {w : ℝ → ℝ} {σ s : ℝ}
    (hw : ContinuousOn w (Icc (0 : ℝ) (sys.T₁ θ)))
    (hsign : ∀ t ∈ Ioo (0 : ℝ) (sys.T₁ θ), t ≠ s → 0 < σ * w t) :
    turnMass sys θ w ≠ 0 := by
  have hn := sys.hT₁_nth θ hθ
  have hT := hn.2.1
  let g : ℝ → ℝ := fun t => σ * (w t * (sys.y t θ) ^ 2)
  have hy : Continuous (fun t => sys.y t θ) :=
    continuous_iff_continuousAt.mpr (fun t => (sys.hy_diff_t t θ).continuousAt)
  have hc : ContinuousOn g (Icc (0 : ℝ) (sys.T₁ θ)) :=
    continuousOn_const.mul (hw.mul (hy.pow 2).continuousOn)
  have hi : IntervalIntegrable g volume 0 (sys.T₁ θ) :=
    hc.intervalIntegrable_of_Icc hT.le
  have avoid (x : ℝ) : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ x := by
    rw [ae_iff]
    simp
  have hp : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) (sys.T₁ θ)), 0 < g t := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [avoid s, avoid (sys.T₁ θ)] with t hts htT ht
    have hto : t ∈ Ioo (0 : ℝ) (sys.T₁ θ) :=
      ⟨ht.1, lt_of_le_of_ne ht.2 htT⟩
    have hpos := mul_pos (hsign t hto hts)
      (sq_pos_of_ne_zero (first_interval_nonzero hn t hto))
    dsimp [g]
    rwa [← mul_assoc]
  intro hm
  have hz : (∫ t in (0 : ℝ)..sys.T₁ θ, g t) = 0 := by
    dsimp [g]
    rw [intervalIntegral.integral_const_mul]
    change σ * turnMass sys θ w = 0
    rw [hm, mul_zero]
  rw [intervalIntegral.integral_of_le hT.le] at hz
  have hzero := (integral_eq_zero_iff_of_nonneg_ae
    (hp.mono (fun _ ht => ht.le)) hi.1).mp hz
  have hfalse : ∀ᵐ _t ∂volume.restrict (Ioc (0 : ℝ) (sys.T₁ θ)), False := by
    filter_upwards [hp, hzero] with t htp htz
    exact htp.ne' htz
  have hnull : volume (Ioc (0 : ℝ) (sys.T₁ θ)) = 0 := by
    rw [ae_iff] at hfalse
    simpa only [not_false_eq_true, Set.setOf_true,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] using hfalse
  rw [Real.volume_Ioc, sub_zero] at hnull
  exact (ENNReal.ofReal_pos.mpr hT).ne' hnull

private theorem regular_turn_weight
    (hg : TurnGeometry D)
    (hr_pos : 0 < -D.Y v₀) (hr_lt : -D.Y v₀ < -D.Y (D.b / 2))
    (hx_pos : 0 < D.X u₀) (hx_reg : ∀ u : ℝ, D.X u = D.X u₀ → deriv D.X u ≠ 0)
    (henergy : TurnEnergy sys)
    (θ : ℝ) (hθ : sys.T₁_fin θ)
    (hne : deriv (liouvilleMixedF D sys) θ ≠ 0)
    (hturn : ∃! s : ℝ, s ∈ Ioo (0 : ℝ) (sys.T₁ θ) ∧ sys.B s θ = 0) :
    ∃ w : ℝ → ℝ, TurnWeight sys θ w ∧ turnMass sys θ w ≠ 0 := by
  obtain ⟨s, ⟨hs, hsB⟩, hu⟩ := hturn
  obtain ⟨w, σ, hw, he, hsign⟩ :=
    regular_profile sys hg hr_pos hr_lt hx_pos hx_reg henergy θ hθ hne
      s hs hsB (fun t ht h => hu t ⟨ht, h⟩)
  exact ⟨w, mixed_profile_weight sys henergy θ hw he,
    turnMass_ne_of_sign sys θ hθ hw hsign⟩

private theorem turnFold_rel_le {a : ℝ} (ha : 0 < a)
    {x y : ℝ} {s m : ℤ} (hs : s = 1 ∨ s = -1)
    (he : y = (s : ℝ) * x + 2 * (m : ℝ) * a) :
    turnFold a y ≤ turnFold a x := by
  let k : ℤ := ⌊x / a + 1 / 2⌋
  change turnFold a y ≤ |x - (k : ℝ) * a|
  refine (turnFold_le ha y (s * k + 2 * m)).trans ?_
  rw [he]
  push_cast
  rcases hs with hs | hs
  · rw [hs]
    norm_num
    exact le_of_eq (congrArg abs (by ring))
  · rw [hs]
    norm_num
    rw [show -x + 2 * (m : ℝ) * a -
        (-(k : ℝ) + 2 * (m : ℝ)) * a = -(x - (k : ℝ) * a) by ring]
    exact (abs_neg _).le

private theorem turn_folded_X_cont :
    Continuous (fun q : ℝ × ℝ => turnFold D.a (sys.u q.1 q.2)) := by
  have hle : ∀ p q : ℝ × ℝ, liouvilleRel D.a D.b p q →
      turnFold D.a q.1 ≤ turnFold D.a p.1 := by
    rintro p q ⟨s, m, n, hs, he, _⟩
    exact turnFold_rel_le D.ha hs he
  have hinv : ∀ p q : ℝ × ℝ, liouvilleRel D.a D.b p q →
      turnFold D.a p.1 = turnFold D.a q.1 := by
    intro p q h
    exact le_antisymm (hle q p ((liouvilleRel_equiv D.a D.b).symm h))
      (hle p q h)
  let R : LiouvilleSphere D → ℝ :=
    Quot.lift (fun p : ℝ × ℝ => turnFold D.a p.1) hinv
  have hR : Continuous R := by
    unfold R
    apply continuous_quot_lift
    exact (turnFold_cont D.ha).comp continuous_fst
  have he : (fun q : ℝ × ℝ => turnFold D.a (sys.u q.1 q.2)) =
      fun q : ℝ × ℝ => R (sys.γ q.1 q.2) := by
    funext q
    rw [sys.hγ_lift]
    rfl
  rw [he]
  exact hR.comp sys.hγ_cont

private theorem turn_F_cont : Continuous (liouvilleMixedF D sys) := by
  have he : liouvilleMixedF D sys = fun φ =>
      D.X u₀ - (Real.sqrt (D.X u₀ - D.Y v₀) * Real.cos φ) ^ 2 := by
    funext φ
    unfold liouvilleMixedF
    rw [(sys.hinit φ).1, (sys.hinit φ).2.2.1]
  rw [he]
  fun_prop

private theorem turn_stationary_B_ne
    (hg : TurnGeometry D)
    (hr_pos : 0 < -D.Y v₀) (hr_lt : -D.Y v₀ < -D.Y (D.b / 2))
    (hx_pos : 0 < D.X u₀) (hx_reg : ∀ u : ℝ, D.X u = D.X u₀ → deriv D.X u ≠ 0)
    (θ : ℝ) (hB0 : sys.B 0 θ = 0) :
    deriv (fun t => sys.B t θ) 0 ≠ 0 := by
  have hd : D.X u₀ - D.Y v₀ ≠ 0 := by linarith
  have hd₀ : D.X (sys.u 0 θ) - D.Y (sys.v 0 θ) ≠ 0 := by
    rw [(sys.hinit θ).1, (sys.hinit θ).2.1]
    exact hd
  have hnb : ¬ IsBranchPoint D (sys.γ 0 θ) := by
    rw [sys.hγ_lift]
    exact turn_nonbranch D _ _ hd₀
  have hpair : Continuous (fun t : ℝ => (t, θ)) :=
    continuous_id.prodMk continuous_const
  have hc : Continuous (fun t =>
      D.X (sys.u t θ) - D.Y (sys.v t θ)) :=
    (sys.hx_cont.comp hpair).sub (sys.hz_cont.comp hpair)
  have he : (fun t => sys.B t θ) =ᶠ[𝓝 0]
      (fun t => sys.pu t θ * sys.pv t θ) := by
    filter_upwards [hc.continuousAt.eventually_ne hd₀] with t ht
    apply sys.hB_def
    rw [sys.hγ_lift]
    exact turn_nonbranch D _ _ ht
  have hder := ((sys.hpu_deriv 0 θ hnb).mul
    (sys.hpv_deriv 0 θ hnb)).congr_of_eventuallyEq he
  have hspeed := sys.hspeed 0 θ hnb
  rw [sys.hB_def 0 θ hnb] at hB0
  have hX : deriv D.X (sys.u 0 θ) ≠ 0 := by
    rw [(sys.hinit θ).1]
    exact hx_reg _ rfl
  have hY : deriv D.Y (sys.v 0 θ) ≠ 0 := by
    rw [(sys.hinit θ).2.1]
    let z := turnFold D.b v₀
    have hz : z ∈ Icc (0 : ℝ) (D.b / 2) := turnFold_mem D.hb _
    obtain ⟨hy, hy', _⟩ := turnFold_Y D v₀
    have hz' : z ∈ Ioo (0 : ℝ) (D.b / 2) := by
      refine ⟨lt_of_le_of_ne hz.1 ?_, lt_of_le_of_ne hz.2 ?_⟩
      · intro h
        have hh : D.Y z = D.Y v₀ := hy
        rw [← h, D.hY_zero] at hh
        linarith
      · intro h
        have hh : D.Y z = D.Y v₀ := hy
        rw [h] at hh
        linarith
    have hp := hg.1 z hz'
    change 0 < deriv (-D.Y) z at hp
    rw [(D.hY_anal z (mem_univ _)).differentiableAt.hasDerivAt.neg.deriv] at hp
    intro h
    have hh : (deriv D.Y z) ^ 2 = (deriv D.Y v₀) ^ 2 := hy'
    rw [h] at hh
    nlinarith
  rw [hder.deriv]
  have hden := mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hd₀
  rcases mul_eq_zero.mp hB0 with hu | hv
  · have hv : sys.pv 0 θ ≠ 0 := by
      intro h
      apply hd₀
      rw [← hspeed, hu, h]
      norm_num
    rw [hu, zero_mul, add_zero]
    exact mul_ne_zero (div_ne_zero hX hden) hv
  · have hu : sys.pu 0 θ ≠ 0 := by
      intro h
      apply hd₀
      rw [← hspeed, hv, h]
      norm_num
    rw [hv, mul_zero, zero_add]
    exact mul_ne_zero hu (div_ne_zero (neg_ne_zero.mpr hY) hden)

private theorem turn_stationary_interior
    (hg : TurnGeometry D)
    (hr_pos : 0 < -D.Y v₀) (hr_lt : -D.Y v₀ < -D.Y (D.b / 2))
    (hx_pos : 0 < D.X u₀) (hx_reg : ∀ u : ℝ, D.X u = D.X u₀ → deriv D.X u ≠ 0)
    (θ : ℝ) (hθ : sys.T₁_fin θ)
    (hB : ∀ t ∈ Icc (0 : ℝ) (sys.T₁ θ),
      sys.B t θ = deriv (fun s => sys.B s θ) 0 * sys.y t θ) :
    sys.B 0 θ = 0 ∧ sys.B (sys.T₁ θ) θ = 0 ∧
    ∀ t ∈ Ioo (0 : ℝ) (sys.T₁ θ), sys.B t θ ≠ 0 := by
  have hn := sys.hT₁_nth θ hθ
  have h₀ := hB 0 ⟨le_rfl, hn.2.1.le⟩
  have hT := hB (sys.T₁ θ) ⟨hn.2.1.le, le_rfl⟩
  rw [sys.hy_zero θ, mul_zero] at h₀
  have hyT : sys.y (sys.T₁ θ) θ = 0 := hn.2.2.1.1
  rw [hyT, mul_zero] at hT
  refine ⟨h₀, hT, ?_⟩
  intro t ht
  rw [hB t ⟨ht.1.le, ht.2.le⟩]
  exact mul_ne_zero
    (turn_stationary_B_ne sys hg hr_pos hr_lt hx_pos hx_reg θ h₀)
    (first_interval_nonzero hn t ht)

private theorem turn_closed_path_between {r : ℝ → ℝ} (hr : Continuous r)
    {T s t x : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T)
    (hx : r s ≤ x ∧ x ≤ r t) :
    ∃ z ∈ Icc (0 : ℝ) T, r z = x := by
  rcases le_total s t with h | h
  · obtain ⟨z, hz, he⟩ := intermediate_value_Icc h hr.continuousOn
      (show x ∈ Icc (r s) (r t) from hx)
    exact ⟨z, ⟨hs.1.trans hz.1, hz.2.trans ht.2⟩, he⟩
  · obtain ⟨z, hz, he⟩ := intermediate_value_Icc' h hr.continuousOn
      (show x ∈ Icc (r s) (r t) from hx)
    exact ⟨z, ⟨ht.1.trans hz.1, hz.2.trans hs.2⟩, he⟩

private theorem turn_positive_return
    (hg : TurnGeometry D) (henergy : TurnEnergy sys)
    (θ : ℝ) (hθ : sys.T₁_fin θ)
    (hf : 0 < liouvilleMixedF D sys θ)
    (h₀ : sys.B 0 θ = 0) (hT : sys.B (sys.T₁ θ) θ = 0)
    (hne : ∀ t ∈ Ioo (0 : ℝ) (sys.T₁ θ), sys.B t θ ≠ 0)
    (hbalance : turnAlong sys θ (sys.T₁ θ) = turnAlong sys θ 0) :
    turnFold D.a (sys.u (sys.T₁ θ) θ) = turnFold D.a (sys.u 0 θ) ∧
    ∀ t ∈ Ioo (0 : ℝ) (sys.T₁ θ), turnAlong sys θ 0 < turnAlong sys θ t := by
  let T := sys.T₁ θ
  let f := liouvilleMixedF D sys θ
  let r : ℝ → ℝ := fun t => turnFold D.a (sys.u t θ)
  let I := Icc (0 : ℝ) T
  have ht : 0 < T := (sys.hT₁_nth θ hθ).2.1
  have hi₀ : (0 : ℝ) ∈ I := ⟨le_rfl, ht.le⟩
  have hiT : T ∈ I := ⟨ht.le, le_rfl⟩
  have hr : Continuous r :=
    (turnFold_cont D.ha).comp (sys.hu_cont_posF θ hf)
  have hrmem : ∀ t, r t ∈ Icc (0 : ℝ) (D.a / 2) :=
    fun t => turnFold_mem D.ha _
  have hrX : ∀ t, D.X (r t) = D.X (sys.u t θ) :=
    fun t => (turnFold_X D _).1
  have hq : ∀ t, 0 < f - D.Y (sys.v t θ) := by
    intro t
    dsimp [f]
    linarith [turn_Y_nonpos D (sys.v t θ)]
  have hp : ∀ t ∈ I, f ≤ D.X (r t) := by
    intro t h
    rw [hrX]
    dsimp [f]
    linarith [(henergy θ t h.1).1, sq_nonneg (sys.pu t θ)]
  have hroot : ∀ t ∈ I, sys.B t θ = 0 ↔ D.X (r t) = f := by
    intro t h
    have hb := (mixed_invariants sys henergy θ t h.1).2
    rw [← hrX] at hb
    change sys.B t θ ^ 2 = (D.X (r t) - f) * (f - D.Y (sys.v t θ)) at hb
    constructor
    · intro he
      rw [he, zero_pow (by norm_num : 2 ≠ 0)] at hb
      exact sub_eq_zero.mp ((mul_eq_zero.mp hb.symm).resolve_right (hq t).ne')
    · intro he
      rw [he, sub_self, zero_mul] at hb
      nlinarith
  have hr₀ := (hroot 0 hi₀).mp h₀
  have hrT := (hroot T hiT).mp hT
  have hstrict : ∀ t ∈ Ioo (0 : ℝ) T, f < D.X (r t) := by
    intro t h
    have hi : t ∈ I := ⟨h.1.le, h.2.le⟩
    exact lt_of_le_of_ne (hp t hi)
      (fun he => hne t h ((hroot t hi).mpr he.symm))
  have he : ∀ t, turnAlong sys θ t =
      turnPotential D f (r t) (sys.v t θ) :=
    fun t => (turnPotential_fold_u D f _ _).symm
  have hcmp : ∀ a ∈ I, ∀ b ∈ I, D.X (r a) = f → r a < r b →
      (∀ x ∈ Ioo (r a) (r b), x ≠ r 0 ∧ x ≠ r T) →
      turnAlong sys θ a < turnAlong sys θ b := by
    intro a ha b hb hra hab hav
    have hanchor : turnAlong sys θ a =
        turnPotential D f (r a) (sys.v b θ) := by
      rw [he]
      have hda : D.X (r a) - D.Y (sys.v a θ) ≠ 0 := by
        rw [hra]
        exact (hq a).ne'
      have hdb : D.X (r a) - D.Y (sys.v b θ) ≠ 0 := by
        rw [hra]
        exact (hq b).ne'
      rw [← hra, turnPotential_left D _ _ hda, turnPotential_left D _ _ hdb]
    rw [hanchor, he b]
    apply turnPotential_u_lt hg (hrmem a).1 (hrmem b).2 hab (hq b)
    · intro x hx
      obtain ⟨z, hz, rfl⟩ := turn_closed_path_between hr ha hb hx
      exact hp z hz
    · intro x hx
      obtain ⟨z, hz, hez⟩ := turn_closed_path_between hr ha hb
        (x := x) ⟨hx.1.le, hx.2.le⟩
      have hz' : z ∈ Ioo (0 : ℝ) T := by
        refine ⟨lt_of_le_of_ne hz.1 ?_, lt_of_le_of_ne hz.2 ?_⟩
        · intro hh
          exact (hav x hx).1 (hez.symm.trans (congrArg r hh.symm))
        · intro hh
          exact (hav x hx).2 (hez.symm.trans (congrArg r hh))
      rw [← hez]
      exact hstrict z hz'
  have hreturn : r T = r 0 := by
    rcases lt_trichotomy (r T) (r 0) with h | h | h
    · have hh := hcmp T hiT 0 hi₀ hrT h
        (fun x hx => ⟨hx.2.ne, hx.1.ne'⟩)
      exact (hh.ne hbalance).elim
    · exact h
    · have hh := hcmp 0 hi₀ T hiT hr₀ h
        (fun x hx => ⟨hx.1.ne', hx.2.ne⟩)
      exact (hh.ne hbalance.symm).elim
  refine ⟨hreturn, ?_⟩
  have hmin : ∀ t ∈ I, r 0 ≤ r t := by
    intro t hi
    by_contra hh
    obtain ⟨m, hm, hmmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr ht.le) hr.continuousOn
    have hlt : r m < r 0 := (hmmin hi).trans_lt (lt_of_not_ge hh)
    have hmo : m ∈ Ioo (0 : ℝ) T := by
      refine ⟨lt_of_le_of_ne hm.1 ?_, lt_of_le_of_ne hm.2 ?_⟩
      · intro h
        exact hlt.ne (congrArg r h.symm)
      · intro h
        exact hlt.ne ((congrArg r h).trans hreturn)
    let k : ℤ := ⌊sys.u m θ / D.a + 1 / 2⌋
    let d : ℝ → ℝ := fun z => sys.u z θ - (k : ℝ) * D.a
    have hdm : |d m| = r m := rfl
    have hlocal : IsLocalMin (fun z => (d z) ^ 2) m := by
      change ∀ᶠ z in 𝓝 m, (d m) ^ 2 ≤ (d z) ^ 2
      filter_upwards [Icc_mem_nhds hmo.1 hmo.2] with z hz
      apply sq_le_sq.mpr
      rw [hdm]
      exact (hmmin hz).trans (turnFold_le D.ha _ k)
    have hdmne : d m ≠ 0 := by
      intro h
      have hrm : r m = 0 := by rw [← hdm, h, abs_zero]
      have hh' := hstrict m hmo
      rw [hrm, D.hX_zero] at hh'
      exact (not_lt_of_ge hf.le) hh'
    have hden := mixed_denominator sys henergy θ m hm.1 (Or.inl hf.ne')
    have hnb : ¬ IsBranchPoint D (sys.γ m θ) := by
      rw [sys.hγ_lift]
      exact turn_nonbranch D _ _ hden
    have hpu : sys.pu m θ ≠ 0 := by
      intro h
      apply hne m hmo
      rw [sys.hB_def m θ hnb, h, zero_mul]
    have hd : HasDerivAt d
        (sys.pu m θ / (D.X (sys.u m θ) - D.Y (sys.v m θ))) m :=
      (sys.hu_deriv m θ hnb).sub_const _
    have hzero := hlocal.deriv_eq_zero
    change deriv (d ^ 2) m = 0 at hzero
    rw [(hd.pow 2).deriv] at hzero
    norm_num at hzero
    exact hden ((hzero.resolve_left hdmne).resolve_left hpu)
  intro t hi
  have hi' : t ∈ I := ⟨hi.1.le, hi.2.le⟩
  have hlt : r 0 < r t := by
    refine lt_of_le_of_ne (hmin t hi') ?_
    intro h
    have hh := hstrict t hi
    rw [← h, hr₀] at hh
    exact lt_irrefl _ hh
  apply hcmp 0 hi₀ t hi' hr₀ hlt
  intro x hx
  rw [hreturn]
  exact ⟨hx.1.ne', hx.1.ne'⟩

private theorem turn_tube {a b θ : ℝ} {P : ℝ × ℝ → Prop}
    (h : ∀ t ∈ Icc a b, ∀ᶠ p in 𝓝 (θ, t), P p) :
    ∀ᶠ φ in 𝓝 θ, ∀ t ∈ Icc a b, P (φ, t) := by
  classical
  let I := Icc a b
  have hh : ∀ t : I, ∃ δ : ℝ, 0 < δ ∧
      ∀ p ∈ Metric.ball (θ, t.val) δ, P p := by
    intro t
    obtain ⟨δ, hd, hs⟩ := Metric.mem_nhds_iff.mp (h t.val t.property)
    exact ⟨δ, hd, fun _ hp => hs hp⟩
  choose δ hd hs using hh
  let U : I → Set ℝ := fun t => Metric.ball t.val (δ t)
  have hcover : I ⊆ ⋃ t : I, U t := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hd _)⟩
  obtain ⟨S, hS⟩ := isCompact_Icc.elim_finite_subcover U
    (fun _ => Metric.isOpen_ball) hcover
  have hall : ∀ᶠ φ in 𝓝 θ, ∀ t ∈ S, dist φ θ < δ t := by
    clear hS
    induction S using Finset.induction_on with
    | empty => simp
    | @insert t S ht ih =>
      filter_upwards [Metric.ball_mem_nhds θ (hd t), ih] with φ hφ hrest
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Metric.mem_ball.mp hφ
      · exact hrest z hz
  filter_upwards [hall] with φ hφ
  intro x hx
  obtain ⟨t, ht⟩ := mem_iUnion.mp (hS hx)
  obtain ⟨htS, hxt⟩ := mem_iUnion.mp ht
  apply hs t (φ, x)
  rw [Metric.mem_ball, Prod.dist_eq]
  exact max_lt (hφ t htS) (Metric.mem_ball.mp hxt)

private theorem turn_moving_tube {θ : ℝ} (hθ : sys.T₁_fin θ)
    {P : ℝ × ℝ → Prop}
    (h : ∀ t ∈ Icc (0 : ℝ) (sys.T₁ θ), ∀ᶠ p in 𝓝 (θ, t), P p) :
    ∀ᶠ φ in 𝓝 θ, ∀ t ∈ Icc (0 : ℝ) (sys.T₁ φ), P (φ, t) := by
  have hT := (sys.hT₁_nth θ hθ).2.1
  let R : ℝ × ℝ → ℝ × ℝ := fun p =>
    (p.1, min p.2 (sys.T₁ p.1))
  have hc : ∀ t : ℝ, ContinuousAt R (θ, t) := by
    intro t
    exact continuousAt_fst.prodMk
      (continuousAt_snd.min ((sys.hT₁_diff θ hθ).continuousAt.comp continuousAt_fst))
  have hh : ∀ t ∈ Icc (0 : ℝ) (sys.T₁ θ + 1),
      ∀ᶠ p in 𝓝 (θ, t), P (R p) := by
    intro t ht
    have hm : min t (sys.T₁ θ) ∈ Icc (0 : ℝ) (sys.T₁ θ) :=
      ⟨le_min ht.1 hT.le, min_le_right _ _⟩
    exact (hc t).eventually (h _ hm)
  have hbound : ∀ᶠ φ in 𝓝 θ, sys.T₁ φ < sys.T₁ θ + 1 :=
    (sys.hT₁_diff θ hθ).continuousAt.eventually
      (gt_mem_nhds (by linarith : sys.T₁ θ < sys.T₁ θ + 1))
  filter_upwards [turn_tube hh, hbound] with φ hφ hb
  intro t ht
  have hp := hφ t ⟨ht.1, ht.2.trans hb.le⟩
  simpa only [R, min_eq_left ht.2] using hp

private theorem turn_local_injective {g : ℝ → ℝ} {l δ : ℝ}
    (hg : ∀ x, DifferentiableAt ℝ g x)
    (hne : ∀ x ∈ Metric.ball l δ, deriv g x ≠ 0) :
    InjOn g (Metric.ball l δ) := by
  have hsep : ∀ a ∈ Metric.ball l δ, ∀ b ∈ Metric.ball l δ,
      a < b → g a ≠ g b := by
    intro a ha b hb hab he
    obtain ⟨c, hc, hd⟩ := exists_deriv_eq_slope g hab
      (fun x _ => (hg x).continuousAt.continuousWithinAt)
      (fun x _ => (hg x).differentiableWithinAt)
    have hm : c ∈ Metric.ball l δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ha hb ⊢
      constructor <;> linarith [ha.1, hb.2, hc.1, hc.2]
    apply hne c hm
    rw [hd, he, sub_self, zero_div]
  intro a ha b hb he
  rcases lt_trichotomy a b with h | h | h
  · exact (hsep a ha b hb h he).elim
  · exact h
  · exact (hsep b hb a ha h he.symm).elim

private def turnSpatial (g h : ℝ → ℝ) (P : ℝ → ℝ → ℝ → ℝ)
    (k : ℝ → ℝ → ℝ) (l x z : ℝ) : ℝ :=
  if x = l then k x z / (2 * deriv g x)
  else (P (g l) x z - P (g l) l z) /
    ((g l - h z) ^ 2 * (g x - g l) ^ 2)

private theorem turn_comp_at {α β : Type}
    [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} {g : β → ℝ} {x : α}
    (hf : ContinuousAt f x) (hg : ContinuousAt g (f x)) :
    ContinuousAt (fun y => g (f y)) x := by
  exact hg.comp hf

private theorem turn_spatial_cont
    {g h : ℝ → ℝ} {P : ℝ → ℝ → ℝ → ℝ} {k : ℝ → ℝ → ℝ}
    (hg : AnalyticOnNhd ℝ g univ) (hh : Continuous h)
    (hp : ∀ f x z, g x ≠ h z →
      ContinuousAt (fun p : ℝ × ℝ × ℝ => P p.1 p.2.1 p.2.2) (f, x, z))
    (hk : ∀ x z, g x ≠ h z →
      ContinuousAt (fun p : ℝ × ℝ => k p.1 p.2) (x, z))
    (hd : ∀ f x z, g x ≠ h z →
      HasDerivAt (fun y => P f y z)
        ((g x - f) * (f - h z) ^ 2 * k x z) x)
    {l x z : ℝ} (hdl : deriv g l ≠ 0)
    (hlz : g l ≠ h z) (hxz : g x ≠ h z)
    (hu : g x = g l → x = l) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ =>
      turnSpatial g h P k p.1 p.2.1 p.2.2) (l, x, z) := by
  classical
  have hgd : ∀ y, DifferentiableAt ℝ g y :=
    fun y => (hg y (mem_univ _)).differentiableAt
  have hgc : Continuous g :=
    continuous_iff_continuousAt.mpr (fun y => (hgd y).continuousAt)
  have hg' : Continuous (deriv g) :=
    continuous_iff_continuousAt.mpr
      (fun y => (hg y (mem_univ _)).deriv.continuousAt)
  by_cases hxl : x = l
  · subst x
    let L : ℝ × ℝ → ℝ := fun p => k p.1 p.2 / (2 * deriv g p.1)
    have hLc : ContinuousAt L (l, z) :=
      (hk l z hlz).div
        (continuousAt_const.mul (hg'.continuousAt.comp continuousAt_fst))
        (mul_ne_zero (by norm_num) hdl)
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    have hsmall : ∀ᶠ p in 𝓝 (l, z),
        dist (L p) (L (l, z)) < ε ∧ deriv g p.1 ≠ 0 ∧ g p.1 ≠ h p.2 := by
      have hgap : Continuous (fun p : ℝ × ℝ => g p.1 - h p.2) :=
        (hgc.comp continuous_fst).sub (hh.comp continuous_snd)
      filter_upwards [hLc.eventually (Metric.ball_mem_nhds _ hε),
        (hg'.comp continuous_fst).continuousAt.eventually_ne hdl,
        hgap.continuousAt.eventually_ne (sub_ne_zero.mpr hlz)] with p h₁ h₂ h₃
      exact ⟨Metric.mem_ball.mp h₁, h₂, sub_ne_zero.mp h₃⟩
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hsmall
    refine ⟨δ, hδ, ?_⟩
    rintro ⟨a, b, v⟩ hdist
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff] at hdist
    have ha : a ∈ Metric.ball l δ := Metric.mem_ball.mpr hdist.1
    have hb : b ∈ Metric.ball l δ := Metric.mem_ball.mpr hdist.2.1
    have hloc : ∀ y ∈ Metric.ball l δ,
        dist (L (y, v)) (L (l, z)) < ε ∧ deriv g y ≠ 0 ∧ g y ≠ h v := by
      intro y hy
      apply hsub
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (Metric.mem_ball.mp hy) hdist.2.2
    change dist (turnSpatial g h P k a b v)
      (turnSpatial g h P k l l z) < ε
    have he₀ : turnSpatial g h P k l l z = L (l, z) := by
      simp [turnSpatial, L]
    rw [he₀]
    by_cases he : b = a
    · subst b
      simpa [turnSpatial, L] using (hloc a ha).1
    have hinj := turn_local_injective hgd
      (fun y hy => (hloc y hy).2.1)
    let Q : ℝ → ℝ := fun y => (g a - h v) ^ 2 * (g y - g a) ^ 2
    let R : ℝ → ℝ := fun y => P (g a) y v
    have hqa : Q a = 0 := by simp [Q]
    have hqb : Q b ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr (hloc a ha).2.2))
        (pow_ne_zero 2 (sub_ne_zero.mpr (fun h => he (hinj hb ha h))))
    have hQc : Continuous Q := by
      exact continuous_const.mul ((hgc.sub continuous_const).pow 2)
    have hRc : ContinuousOn R (Metric.ball l δ) := by
      intro y hy
      exact (hd (g a) y v (hloc y hy).2.2).continuousAt.continuousWithinAt
    have hder : ∀ y ∈ Metric.ball l δ, y ≠ a →
        HasDerivAt R (deriv Q y * L (y, v)) y ∧ deriv Q y ≠ 0 := by
      intro y hy hya
      have hdy := (hloc y hy).2.1
      have hgy : g y - g a ≠ 0 :=
        sub_ne_zero.mpr (fun h => hya (hinj hy ha h))
      have hav : g a - h v ≠ 0 := sub_ne_zero.mpr (hloc a ha).2.2
      have hq : deriv Q y =
          (g a - h v) ^ 2 * (2 * (g y - g a) * deriv g y) := by
        have hq' := (((hgd y).hasDerivAt.sub_const (g a)).pow 2).const_mul
          ((g a - h v) ^ 2)
        have hq'' : HasDerivAt Q
            ((g a - h v) ^ 2 * (2 * (g y - g a) * deriv g y)) y := by
          convert hq' using 1 <;> norm_num
        exact hq''.deriv
      rw [hq]
      constructor
      · convert hd (g a) y v (hloc y hy).2.2 using 1 <;> try rfl
        dsimp [L]
        field_simp
        <;> ring
      · exact mul_ne_zero (pow_ne_zero 2 hav)
          (mul_ne_zero (mul_ne_zero (by norm_num) hgy) hdy)
    have hseg : ∀ c ∈ Icc (min a b) (max a b), c ∈ Metric.ball l δ := by
      intro c hc
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ha hb ⊢
      rcases le_total a b with h | h
      · rw [min_eq_left h, max_eq_right h] at hc
        constructor <;> linarith [ha.1, hb.2, hc.1, hc.2]
      · rw [min_eq_right h, max_eq_left h] at hc
        constructor <;> linarith [ha.2, hb.1, hc.1, hc.2]
    obtain ⟨c, hc, heq⟩ : ∃ c ∈ Metric.ball l δ,
        R b - R a = (Q b - Q a) * L (c, v) := by
      rcases lt_or_gt_of_ne he with h | h
      · rw [min_eq_right h.le, max_eq_left h.le] at hseg
        obtain ⟨c, hc, heq⟩ := turn_ratio_between
          (L := fun y => L (y, v)) h (hRc.mono hseg) hQc.continuousOn
          (fun y hy => hder y (hseg y ⟨hy.1.le, hy.2.le⟩) hy.2.ne)
        exact ⟨c, hseg c ⟨hc.1.le, hc.2.le⟩, by linarith⟩
      · rw [min_eq_left h.le, max_eq_right h.le] at hseg
        obtain ⟨c, hc, heq⟩ := turn_ratio_between
          (L := fun y => L (y, v)) h (hRc.mono hseg) hQc.continuousOn
          (fun y hy => hder y (hseg y ⟨hy.1.le, hy.2.le⟩) hy.1.ne')
        exact ⟨c, hseg c ⟨hc.1.le, hc.2.le⟩, heq⟩
    have hew : turnSpatial g h P k a b v = L (c, v) := by
      unfold turnSpatial
      rw [if_neg he]
      change (R b - R a) / Q b = _
      rw [heq, hqa, sub_zero, mul_div_cancel_left₀ _ hqb]
    rw [hew]
    exact (hloc c hc).1
  · have hne : g x - g l ≠ 0 :=
      sub_ne_zero.mpr (fun he => hxl (hu he))
    let A : ℝ × ℝ × ℝ → ℝ := fun p => g p.1
    let X : ℝ × ℝ × ℝ → ℝ := fun p => p.2.1
    let Z : ℝ × ℝ × ℝ → ℝ := fun p => p.2.2
    have hA : Continuous A := hgc.comp continuous_fst
    have hX : Continuous X := continuous_fst.comp continuous_snd
    have hZ : Continuous Z := continuous_snd.comp continuous_snd
    have hc₁ : ContinuousAt (fun p : ℝ × ℝ × ℝ =>
        P (A p) (X p) (Z p)) (l, x, z) :=
      turn_comp_at (x := (l, x, z))
        (hA.prodMk (hX.prodMk hZ)).continuousAt (hp (g l) x z hxz)
    have hc₂ : ContinuousAt (fun p : ℝ × ℝ × ℝ =>
        P (A p) p.1 (Z p)) (l, x, z) :=
      turn_comp_at (x := (l, x, z))
        (hA.prodMk (continuous_fst.prodMk hZ)).continuousAt (hp (g l) l z hlz)
    have hc₃ : Continuous (fun p : ℝ × ℝ × ℝ =>
        (A p - h (Z p)) ^ 2 * (g (X p) - A p) ^ 2) :=
      ((hA.sub (hh.comp hZ)).pow 2).mul (((hgc.comp hX).sub hA).pow 2)
    have hw := (hc₁.sub hc₂).div hc₃.continuousAt
      (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hlz)) (pow_ne_zero 2 hne))
    apply hw.congr_of_eventuallyEq
    have havoid : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (l, x, z), p.2.1 ≠ p.1 := by
      have hc : Continuous (fun p : ℝ × ℝ × ℝ => p.2.1 - p.1) :=
        hX.sub continuous_fst
      filter_upwards [hc.continuousAt.eventually_ne
        (sub_ne_zero.mpr hxl)] with p hp'
      exact sub_ne_zero.mp hp'
    filter_upwards [havoid] with p hp'
    simp only [turnSpatial, if_neg hp', A, X, Z, Pi.div_apply, Pi.sub_apply]

private theorem turnMass_positive
    (θ : ℝ) (hθ : sys.T₁_fin θ)
    {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc (0 : ℝ) (sys.T₁ θ)))
    (hp : ∀ t ∈ Ioo (0 : ℝ) (sys.T₁ θ), 0 < w t) :
    0 < turnMass sys θ w := by
  have hn := sys.hT₁_nth θ hθ
  have hne := turnMass_ne_of_sign sys θ hθ (σ := 1) (s := 0) hw
    (fun t ht _ => by simpa using hp t ht)
  apply lt_of_le_of_ne _ hne.symm
  unfold turnMass
  rw [intervalIntegral.integral_of_le hn.2.1.le]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rcases ht.2.eq_or_lt with he | he
  · have hyT : sys.y (sys.T₁ θ) θ = 0 := hn.2.2.1.1
    simp [he, hyT]
  · exact mul_nonneg (hp t ⟨ht.1, he⟩).le (sq_nonneg _)

private theorem turnMass_cont_at
    (θ : ℝ) (hθ : sys.T₁_fin θ)
    (w : ℝ → ℝ → ℝ)
    (hc : ∀ t ∈ Icc (0 : ℝ) (sys.T₁ θ),
      ContinuousAt (fun p : ℝ × ℝ => w p.1 p.2) (θ, t))
    (he : ∀ᶠ φ in 𝓝 θ, ContinuousOn (w φ) (Icc (0 : ℝ) (sys.T₁ φ))) :
    ContinuousAt (fun φ => turnMass sys φ (w φ)) θ := by
  let A := sys.T₁ θ + 1
  have hT := (sys.hT₁_nth θ hθ).2.1
  have hA : 0 < A := by dsimp [A]; linarith
  let R : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, min p.2 (sys.T₁ p.1))
  let G : ℝ → ℝ → ℝ := fun φ t =>
    w φ (min t (sys.T₁ φ)) * sys.y (min t (sys.T₁ φ)) φ ^ 2
  have hGc : ∀ t ∈ Icc (0 : ℝ) A,
      ContinuousAt (fun p : ℝ × ℝ => G p.1 p.2) (θ, t) := by
    intro t ht
    have hR : ContinuousAt R (θ, t) :=
      continuousAt_fst.prodMk
        (continuousAt_snd.min ((sys.hT₁_diff θ hθ).continuousAt.comp continuousAt_fst))
    have hm : min t (sys.T₁ θ) ∈ Icc (0 : ℝ) (sys.T₁ θ) :=
      ⟨le_min ht.1 hT.le, min_le_right _ _⟩
    have hy : Continuous (fun p : ℝ × ℝ => sys.y p.2 p.1) :=
      sys.hy_cont.comp (continuous_snd.prodMk continuous_fst)
    exact (turn_comp_at hR (hc _ hm)).mul
      ((turn_comp_at hR hy.continuousAt).pow 2)
  have hall : ∀ᶠ φ in 𝓝 θ,
      IntervalIntegrable (G φ) volume 0 A ∧
      turnMass sys φ (w φ) = ∫ t in (0 : ℝ)..A, G φ t := by
    have hfin : ∀ᶠ φ in 𝓝 θ, sys.T₁_fin φ := sys.hT₁_open.mem_nhds hθ
    have hb : ∀ᶠ φ in 𝓝 θ, sys.T₁ φ < A :=
      (sys.hT₁_diff θ hθ).continuousAt.eventually
        (gt_mem_nhds (show sys.T₁ θ < A by dsimp [A]; linarith))
    filter_upwards [hfin, hb, he] with φ hφ hbound hw
    have hn := sys.hT₁_nth φ hφ
    have hpos := hn.2.1
    have hmin : Continuous (fun t : ℝ => min t (sys.T₁ φ)) :=
      continuous_id.min continuous_const
    have hm : MapsTo (fun t : ℝ => min t (sys.T₁ φ))
        (Icc (0 : ℝ) A) (Icc (0 : ℝ) (sys.T₁ φ)) :=
      fun t ht => ⟨le_min ht.1 hpos.le, min_le_right _ _⟩
    have hy : Continuous (fun t => sys.y t φ) :=
      continuous_iff_continuousAt.mpr (fun t => (sys.hy_diff_t t φ).continuousAt)
    have hcont : ContinuousOn (G φ) (Icc (0 : ℝ) A) :=
      (hw.comp hmin.continuousOn hm).mul ((hy.comp hmin).pow 2).continuousOn
    have hi₁ := (hcont.mono (show Icc (0 : ℝ) (sys.T₁ φ) ⊆ Icc (0 : ℝ) A from
      fun _ ht => ⟨ht.1, ht.2.trans hbound.le⟩)).intervalIntegrable_of_Icc
        (μ := volume) hpos.le
    have hi₂ := (hcont.mono (show Icc (sys.T₁ φ) A ⊆ Icc (0 : ℝ) A from
      fun _ ht => ⟨hpos.le.trans ht.1, ht.2⟩)).intervalIntegrable_of_Icc
        (μ := volume) hbound.le
    refine ⟨hcont.intervalIntegrable_of_Icc hA.le, ?_⟩
    have hz : (∫ t in (sys.T₁ φ)..A, G φ t) = 0 := by
      calc
        _ = ∫ _t in (sys.T₁ φ)..A, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le hbound.le] at ht
          simp [G, min_eq_right ht.1, hn.2.2.1.1]
        _ = 0 := by simp
    rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, hz, add_zero]
    unfold turnMass
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hpos.le] at ht
    simp only [G, min_eq_left ht.2]
  have hbase := hall.self_of_nhds
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  let c := ε / (2 * A)
  have hcpos : 0 < c := div_pos hε (mul_pos (by norm_num) hA)
  have hsmall : ∀ᶠ φ in 𝓝 θ, ∀ t ∈ Icc (0 : ℝ) A,
      |G φ t - G θ t| < c := by
    apply turn_tube (P := fun p => |G p.1 p.2 - G θ p.2| < c)
    intro t ht
    have hfix : ContinuousAt (fun p : ℝ × ℝ => (θ, p.2)) (θ, t) :=
      continuousAt_const.prodMk continuousAt_snd
    have hdiff : ContinuousAt (fun p : ℝ × ℝ => |G p.1 p.2 - G θ p.2|) (θ, t) :=
      ((hGc t ht).sub (turn_comp_at hfix (hGc t ht))).abs
    exact hdiff.eventually (gt_mem_nhds (by simpa using hcpos))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (hall.and hsmall)
  refine ⟨δ, hδ, ?_⟩
  intro φ hφ
  obtain ⟨⟨hi, heq⟩, hclose⟩ := hsub (Metric.mem_ball.mpr hφ)
  rw [Real.dist_eq, heq, hbase.2, ← intervalIntegral.integral_sub hi hbase.1]
  have hi' := hi.sub hbase.1
  have hlo := intervalIntegral.integral_mono_on hA.le
    (intervalIntegrable_const (c := -c)) hi'
    (fun t ht => (abs_lt.mp (hclose t ht)).1.le)
  have hhi := intervalIntegral.integral_mono_on hA.le hi'
    (intervalIntegrable_const (c := c))
    (fun t ht => (abs_lt.mp (hclose t ht)).2.le)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hlo hhi
  have hAc : A * c = ε / 2 := by
    dsimp [c]
    field_simp
    <;> ring
  apply abs_lt.mpr
  constructor <;> linarith

private theorem turn_regular_closed_zero
    (φ : ℝ) (hφ : sys.T₁_fin φ)
    (hne : deriv (liouvilleMixedF D sys) φ ≠ 0) :
    ∃ s ∈ Icc (0 : ℝ) (sys.T₁ φ), sys.B s φ = 0 ∧
      ∀ t ∈ Icc (0 : ℝ) (sys.T₁ φ), sys.B t φ = 0 → t = s := by
  obtain ⟨s, ⟨hs, hb⟩, hu⟩ := mixed_single_turn sys φ hφ hne
  refine ⟨s, ⟨hs.1.le, hs.2.le⟩, hb, ?_⟩
  intro t ht hbt
  have hy : sys.y t φ ≠ 0 := by
    intro hz
    apply hne
    simpa [hbt, hz] using mixed_wronskian sys φ t ht
  have hi : t ∈ Ioo (0 : ℝ) (sys.T₁ φ) := by
    refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
    · intro he
      exact hy (he ▸ sys.hy_zero φ)
    · intro he
      exact hy (he.symm ▸ (sys.hT₁_nth φ hφ).2.2.1.1)
  exact hu t ⟨hi, hbt⟩

private theorem turn_moving_anchor
    (θ : ℝ) (hθ : sys.T₁_fin θ)
    {g : ℝ → ℝ} (hg : Continuous g)
    {x : ℝ × ℝ → ℝ} (hx : Continuous x)
    (hl : g (x (θ, 0)) = liouvilleMixedF D sys θ)
    (honly : ∀ t ∈ Icc (0 : ℝ) (sys.T₁ θ),
      g (x (θ, t)) = liouvilleMixedF D sys θ → x (θ, t) = x (θ, 0))
    (hroot : ∀ᶠ φ in 𝓝 θ, ∀ t ∈ Icc (0 : ℝ) (sys.T₁ φ),
      sys.B t φ = 0 ↔ g (x (φ, t)) = liouvilleMixedF D sys φ) :
    ∃ a : ℝ → ℝ, a θ = x (θ, 0) ∧ ContinuousAt a θ ∧
      ∀ᶠ φ in 𝓝 θ, deriv (liouvilleMixedF D sys) φ ≠ 0 →
        g (a φ) = liouvilleMixedF D sys φ ∧
        ∀ t ∈ Icc (0 : ℝ) (sys.T₁ φ),
          g (x (φ, t)) = g (a φ) → x (φ, t) = a φ := by
  classical
  let R : ℝ → ℝ → Prop := fun φ t =>
    t ∈ Icc (0 : ℝ) (sys.T₁ φ) ∧ g (x (φ, t)) = liouvilleMixedF D sys φ
  have hchoose : ∀ φ, ∃ t : ℝ, (∃ s, R φ s) → R φ t := by
    intro φ
    by_cases h : ∃ s, R φ s
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun he => (h he).elim⟩
  choose s hs using hchoose
  let a : ℝ → ℝ := fun φ =>
    if ∃ t, R φ t then x (φ, s φ) else x (θ, 0)
  have hθR : ∃ t, R θ t :=
    ⟨0, ⟨le_rfl, (sys.hT₁_nth θ hθ).2.1.le⟩, hl⟩
  have haθ : a θ = x (θ, 0) := by
    simp only [a, if_pos hθR]
    exact honly _ (hs θ hθR).1 (hs θ hθR).2
  refine ⟨a, haθ, ?_, ?_⟩
  · apply Metric.continuousAt_iff.mpr
    intro ε hε
    have hnear : ∀ᶠ φ in 𝓝 θ, ∀ t ∈ Icc (0 : ℝ) (sys.T₁ φ),
        g (x (φ, t)) = liouvilleMixedF D sys φ →
          dist (x (φ, t)) (x (θ, 0)) < ε := by
      apply turn_moving_tube sys hθ (P := fun p =>
        g (x p) = liouvilleMixedF D sys p.1 →
          dist (x p) (x (θ, 0)) < ε)
      intro t ht
      by_cases he : g (x (θ, t)) = liouvilleMixedF D sys θ
      · have hball : x (θ, t) ∈ Metric.ball (x (θ, 0)) ε := by
          rw [honly t ht he]
          exact Metric.mem_ball_self hε
        filter_upwards [hx.continuousAt.eventually
          (Metric.isOpen_ball.mem_nhds hball)] with p hp _
        exact Metric.mem_ball.mp hp
      · have hc : Continuous (fun p => g (x p) - liouvilleMixedF D sys p.1) :=
          (hg.comp hx).sub ((turn_F_cont sys).comp continuous_fst)
        filter_upwards [hc.continuousAt.eventually_ne
          (sub_ne_zero.mpr he)] with p hp he'
        exact (hp (sub_eq_zero.mpr he')).elim
    obtain ⟨δ, hd, hsub⟩ := Metric.mem_nhds_iff.mp hnear
    refine ⟨δ, hd, ?_⟩
    intro φ hφ
    rw [haθ]
    by_cases h : ∃ t, R φ t
    · simp only [a, if_pos h]
      exact hsub (Metric.mem_ball.mpr hφ) _ (hs φ h).1 (hs φ h).2
    · simp [a, h, hε]
  · have hfin : ∀ᶠ φ in 𝓝 θ, sys.T₁_fin φ := sys.hT₁_open.mem_nhds hθ
    filter_upwards [hfin, hroot] with φ hφ hr
    intro hne
    obtain ⟨t, ht, hb, hu⟩ := turn_regular_closed_zero sys φ hφ hne
    have h : ∃ t, R φ t := ⟨t, ht, (hr t ht).mp hb⟩
    have hsr := hs φ h
    have hst := hu _ hsr.1 ((hr _ hsr.1).mpr hsr.2)
    simp only [a, if_pos h]
    refine ⟨hsr.2, ?_⟩
    intro z hz he
    have hzt := hu z hz ((hr z hz).mpr (he.trans hsr.2))
    rw [hzt, hst]

private theorem turn_chart_profiles
    (θ : ℝ) (hθ : sys.T₁_fin θ)
    {g h C : ℝ → ℝ} {P : ℝ → ℝ → ℝ → ℝ} {k : ℝ → ℝ → ℝ}
    {x z : ℝ × ℝ → ℝ}
    (hg : AnalyticOnNhd ℝ g univ) (hh : Continuous h)
    (hx : Continuous x) (hz : Continuous z)
    (hp : ∀ f u v, g u ≠ h v →
      ContinuousAt (fun p : ℝ × ℝ × ℝ => P p.1 p.2.1 p.2.2) (f, u, v))
    (hk : ∀ u v, g u ≠ h v →
      ContinuousAt (fun p : ℝ × ℝ => k p.1 p.2) (u, v))
    (hd : ∀ f u v, g u ≠ h v →
      HasDerivAt (fun y => P f y v)
        ((g u - f) * (f - h v) ^ 2 * k u v) u)
    (hC : ∀ u v, g u ≠ h v → P (g u) u v = C u)
    (hisolated : ∀ᶠ φ in 𝓝 θ, φ = θ ∨ deriv (liouvilleMixedF D sys) φ ≠ 0)
    (hP : ∀ φ t, turnAlong sys φ t =
      P (liouvilleMixedF D sys φ) (x (φ, t)) (z (φ, t)))
    (hbs : ∀ φ t, 0 ≤ t → (sys.B t φ) ^ 2 =
      (g (x (φ, t)) - liouvilleMixedF D sys φ) *
        (liouvilleMixedF D sys φ - h (z (φ, t))))
    (hgap : ∀ᶠ φ in 𝓝 θ, ∀ t ∈ Icc (0 : ℝ) (sys.T₁ φ),
      g (x (φ, t)) ≠ h (z (φ, t)) ∧
      liouvilleMixedF D sys φ ≠ h (z (φ, t)))
    (hl : g (x (θ, 0)) = liouvilleMixedF D sys θ)
    (hdl : deriv g (x (θ, 0)) ≠ 0)
    (hend : x (θ, sys.T₁ θ) = x (θ, 0))
    (hne : ∀ t ∈ Ioo (0 : ℝ) (sys.T₁ θ), sys.B t θ ≠ 0)
    (hsign : ∀ t ∈ Ioo (0 : ℝ) (sys.T₁ θ),
      turnAlong sys θ 0 < turnAlong sys θ t) :
    ∃ w : ℝ → ℝ → ℝ,
      ContinuousAt (fun φ => turnMass sys φ (w φ)) θ ∧
      0 < turnMass sys θ (w θ) ∧
      ∀ᶠ φ in 𝓝 θ, deriv (liouvilleMixedF D sys) φ ≠ 0 →
        ContinuousOn (w φ) (Icc (0 : ℝ) (sys.T₁ φ)) ∧
        ∃ c : ℝ, ∀ t ∈ Ioo (0 : ℝ) (sys.T₁ φ), sys.B t φ ≠ 0 →
          (sys.B t φ) ^ 4 * w φ t = turnAlong sys φ t - c := by
  classical
  let F := liouvilleMixedF D sys
  let I := fun φ => Icc (0 : ℝ) (sys.T₁ φ)
  have hroot : ∀ᶠ φ in 𝓝 θ, ∀ t ∈ I φ,
      sys.B t φ = 0 ↔ g (x (φ, t)) = F φ := by
    filter_upwards [hgap] with φ hφ
    intro t ht
    have hb := hbs φ t ht.1
    constructor
    · intro he
      rw [he, zero_pow (by norm_num : 2 ≠ 0)] at hb
      exact sub_eq_zero.mp ((mul_eq_zero.mp hb.symm).resolve_right
        (sub_ne_zero.mpr (hφ t ht).2))
    · intro he
      change g (x (φ, t)) = liouvilleMixedF D sys φ at he
      rw [he, sub_self, zero_mul] at hb
      nlinarith
  have honly : ∀ t ∈ I θ, g (x (θ, t)) = F θ → x (θ, t) = x (θ, 0) := by
    intro t ht he
    rcases ht.1.eq_or_lt with h | h
    · rw [← h]
    rcases ht.2.eq_or_lt with h' | h'
    · rw [h']
      exact hend
    exact (hne t ⟨h, h'⟩ ((hroot.self_of_nhds t ht).mpr he)).elim
  have hgc : Continuous g := continuous_iff_continuousAt.mpr
    (fun y => (hg y (mem_univ _)).continuousAt)
  obtain ⟨a, haθ, hac, ha⟩ :=
    turn_moving_anchor sys θ hθ hgc hx hl honly hroot
  let w : ℝ → ℝ → ℝ := fun φ t =>
    turnSpatial g h P k (a φ) (x (φ, t)) (z (φ, t))
  have hag : g (a θ) = F θ := by rw [haθ]; exact hl
  have hda : deriv g (a θ) ≠ 0 := by rw [haθ]; exact hdl
  have hgood : ∀ᶠ φ in 𝓝 θ, deriv g (a φ) ≠ 0 := by
    have hc : Continuous (deriv g) := continuous_iff_continuousAt.mpr
      (fun y => (hg y (mem_univ _)).deriv.continuousAt)
    exact (hc.continuousAt.comp hac).eventually_ne hda
  have hbase : ∀ t ∈ I θ,
      ContinuousAt (fun p : ℝ × ℝ => w p.1 p.2) (θ, t) := by
    intro t ht
    have hg₀ := hgap.self_of_nhds t ht
    have hc := turn_spatial_cont hg hh hp hk hd hda
      (show g (a θ) ≠ h (z (θ, t)) by rw [hag]; exact hg₀.2)
      hg₀.1 (fun he => (honly t ht (he.trans hag)).trans haθ.symm)
    have hin : ContinuousAt (fun p : ℝ × ℝ =>
        (a p.1, x p, z p)) (θ, t) :=
      (hac.comp continuousAt_fst).prodMk
        (hx.continuousAt.prodMk hz.continuousAt)
    exact turn_comp_at hin hc
  have hθc : ContinuousOn (w θ) (I θ) := by
    intro t ht
    have hin : ContinuousAt (fun s : ℝ => (θ, s)) t :=
      continuousAt_const.prodMk continuousAt_id
    exact ((hbase t ht).comp hin).continuousWithinAt
  have hevery : ∀ᶠ φ in 𝓝 θ,
      deriv (liouvilleMixedF D sys) φ ≠ 0 →
      ContinuousOn (w φ) (I φ) ∧
      ∃ c : ℝ, ∀ t ∈ Ioo (0 : ℝ) (sys.T₁ φ), sys.B t φ ≠ 0 →
        (sys.B t φ) ^ 4 * w φ t = turnAlong sys φ t - c := by
    filter_upwards [ha, hgood, hgap] with φ haφ hdφ hgapφ
    intro hneφ
    obtain ⟨he, hu⟩ := haφ hneφ
    have hanchor : ∀ t ∈ I φ, g (a φ) ≠ h (z (φ, t)) := by
      intro t ht
      rw [he]
      exact (hgapφ t ht).2
    constructor
    · intro t ht
      have hc := turn_spatial_cont hg hh hp hk hd hdφ
        (hanchor t ht) (hgapφ t ht).1 (hu t ht)
      have hin : ContinuousAt (fun s : ℝ =>
          (a φ, x (φ, s), z (φ, s))) t :=
        continuousAt_const.prodMk
          ((hx.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).prodMk
            (hz.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)))
      exact (turn_comp_at hin hc).continuousWithinAt
    · refine ⟨C (a φ), ?_⟩
      intro t ht hb
      have hi : t ∈ I φ := ⟨ht.1.le, ht.2.le⟩
      have hneq : x (φ, t) ≠ a φ := by
        intro hh'
        have hsq := hbs φ t ht.1.le
        rw [hh', he, sub_self, zero_mul] at hsq
        exact (pow_ne_zero 2 hb) hsq
      have hpow : (sys.B t φ) ^ 4 =
          (g (a φ) - h (z (φ, t))) ^ 2 *
            (g (x (φ, t)) - g (a φ)) ^ 2 := by
        rw [show (sys.B t φ) ^ 4 = ((sys.B t φ) ^ 2) ^ 2 by ring,
          hbs φ t ht.1.le, he]
        ring
      have hden : (g (a φ) - h (z (φ, t))) ^ 2 *
          (g (x (φ, t)) - g (a φ)) ^ 2 ≠ 0 := by
        rw [← hpow]
        exact pow_ne_zero 4 hb
      dsimp only [w, turnSpatial]
      rw [if_neg hneq, hpow, mul_div_cancel₀ _ hden,
        hC _ _ (hanchor t hi), hP, he]
  have hpos : 0 < turnMass sys θ (w θ) := by
    apply turnMass_positive sys θ hθ hθc
    intro t ht
    have hi : t ∈ I θ := ⟨ht.1.le, ht.2.le⟩
    have h₀ : (0 : ℝ) ∈ I θ := ⟨le_rfl, (sys.hT₁_nth θ hθ).2.1.le⟩
    have hgap₀ := hgap.self_of_nhds 0 h₀
    have hgapt := hgap.self_of_nhds t hi
    have hgxt : g (x (θ, t)) ≠ g (a θ) := by
      intro hh'
      exact hne t ht ((hroot.self_of_nhds t hi).mpr (hh'.trans hag))
    have hxt : x (θ, t) ≠ a θ :=
      fun he => hgxt (congrArg g he)
    have hat : g (a θ) ≠ h (z (θ, t)) := by
      rw [hag]
      exact hgapt.2
    have hanch : turnAlong sys θ 0 = C (a θ) := by
      rw [hP, haθ, ← hl]
      exact hC _ _ hgap₀.1
    have hnum : 0 < P (g (a θ)) (x (θ, t)) (z (θ, t)) -
        P (g (a θ)) (a θ) (z (θ, t)) := by
      rw [hC _ _ hat, hag, ← hanch]
      change 0 < P (liouvilleMixedF D sys θ) (x (θ, t)) (z (θ, t)) -
        turnAlong sys θ 0
      rw [← hP]
      exact sub_pos.mpr (hsign t ht)
    dsimp only [w, turnSpatial]
    rw [if_neg hxt]
    exact div_pos hnum (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hat))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hgxt)))
  have htime : ∀ᶠ φ in 𝓝 θ, ContinuousOn (w φ) (I φ) := by
    filter_upwards [hisolated, hevery] with φ hφ hr
    rcases hφ with he | hn
    · rw [he]
      exact hθc
    · exact (hr hn).1
  exact ⟨w, turnMass_cont_at sys θ hθ w hbase htime, hpos, hevery⟩

private theorem turn_critical_isolated
    (hr_pos : 0 < -D.Y v₀) (hx_pos : 0 < D.X u₀)
    (θ : ℝ) (hF : deriv (liouvilleMixedF D sys) θ = 0) :
    ∀ᶠ φ in 𝓝 θ, φ = θ ∨ deriv (liouvilleMixedF D sys) φ ≠ 0 := by
  obtain ⟨d, hd, hne, _⟩ := mixed_F_critical sys hr_pos hx_pos θ hF
  have hs := hasDerivAt_iff_tendsto_slope.mp hd
  have hn : ∀ᶠ φ in 𝓝[≠] θ,
      slope (deriv (liouvilleMixedF D sys)) θ φ ≠ 0 :=
    hs.eventually (isClosed_singleton.isOpen_compl.mem_nhds
      (show d ∈ ({0} : Set ℝ)ᶜ from hne))
  filter_upwards [eventually_nhdsWithin_iff.mp hn] with φ hφ
  by_cases h : φ = θ
  · exact Or.inl h
  · right
    intro he
    apply hφ h
    simp [slope_def_field, he, hF]

private theorem turnPotential_cont_at (D : LiouvilleSphereData)
    (f u v : ℝ) (hne : D.X u ≠ D.Y v) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ =>
      turnPotential D p.1 p.2.1 p.2.2) (f, u, v) := by
  have hx : Continuous D.X := continuous_iff_continuousAt.mpr
    (fun x => (D.hX_anal x (mem_univ _)).continuousAt)
  have hy : Continuous D.Y := continuous_iff_continuousAt.mpr
    (fun x => (D.hY_anal x (mem_univ _)).continuousAt)
  have ha : Continuous (deriv D.X) := continuous_iff_continuousAt.mpr
    (fun x => (D.hX_anal x (mem_univ _)).deriv.continuousAt)
  have hb : Continuous (deriv D.Y) := continuous_iff_continuousAt.mpr
    (fun x => (D.hY_anal x (mem_univ _)).deriv.continuousAt)
  have hc : Continuous (deriv (deriv D.X)) := continuous_iff_continuousAt.mpr
    (fun x => (D.hX_anal x (mem_univ _)).deriv.deriv.continuousAt)
  have he : Continuous (deriv (deriv D.Y)) := continuous_iff_continuousAt.mpr
    (fun x => (D.hY_anal x (mem_univ _)).deriv.deriv.continuousAt)
  dsimp [turnPotential]
  apply ContinuousAt.div
  · fun_prop
  · fun_prop
  · exact mul_ne_zero (by norm_num) (pow_ne_zero 3 (sub_ne_zero.mpr hne))

private theorem turn_partials_cont_at (D : LiouvilleSphereData)
    (u v : ℝ) (hne : D.X u ≠ D.Y v) :
    ContinuousAt (fun p : ℝ × ℝ => turnU D p.1 p.2) (u, v) ∧
    ContinuousAt (fun p : ℝ × ℝ => turnV D p.1 p.2) (u, v) := by
  have hx : Continuous D.X := continuous_iff_continuousAt.mpr
    (fun x => (D.hX_anal x (mem_univ _)).continuousAt)
  have hy : Continuous D.Y := continuous_iff_continuousAt.mpr
    (fun x => (D.hY_anal x (mem_univ _)).continuousAt)
  have ha : Continuous (deriv D.X) := continuous_iff_continuousAt.mpr
    (fun x => (D.hX_anal x (mem_univ _)).deriv.continuousAt)
  have hb : Continuous (deriv D.Y) := continuous_iff_continuousAt.mpr
    (fun x => (D.hY_anal x (mem_univ _)).deriv.continuousAt)
  have hc : Continuous (deriv (deriv D.X)) := continuous_iff_continuousAt.mpr
    (fun x => (D.hX_anal x (mem_univ _)).deriv.deriv.continuousAt)
  have he : Continuous (deriv (deriv D.Y)) := continuous_iff_continuousAt.mpr
    (fun x => (D.hY_anal x (mem_univ _)).deriv.deriv.continuousAt)
  have hc' : Continuous (deriv (deriv (deriv D.X))) :=
    continuous_iff_continuousAt.mpr
      (fun x => (D.hX_anal x (mem_univ _)).deriv.deriv.deriv.continuousAt)
  have he' : Continuous (deriv (deriv (deriv D.Y))) :=
    continuous_iff_continuousAt.mpr
      (fun x => (D.hY_anal x (mem_univ _)).deriv.deriv.deriv.continuousAt)
  constructor
  · dsimp [turnU]
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · exact mul_ne_zero (by norm_num) (pow_ne_zero 4 (sub_ne_zero.mpr hne))
  · dsimp [turnV]
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · exact mul_ne_zero (by norm_num) (pow_ne_zero 4 (sub_ne_zero.mpr hne))

private theorem balanced_turn_profiles
    (hg : TurnGeometry D)
    (hr_pos : 0 < -D.Y v₀) (hr_lt : -D.Y v₀ < -D.Y (D.b / 2))
    (hx_pos : 0 < D.X u₀) (hx_reg : ∀ u : ℝ, D.X u = D.X u₀ → deriv D.X u ≠ 0)
    (henergy : TurnEnergy sys)
    (θ : ℝ) (hθ : sys.T₁_fin θ)
    (hF : deriv (liouvilleMixedF D sys) θ = 0)
    (hf : liouvilleMixedF D sys θ ≠ 0)
    (hB : ∀ t ∈ Icc (0 : ℝ) (sys.T₁ θ),
      sys.B t θ = deriv (fun s => sys.B s θ) 0 * sys.y t θ)
    (hbalance : turnAlong sys θ (sys.T₁ θ) = turnAlong sys θ 0) :
    ∃ w : ℝ → ℝ → ℝ,
      ContinuousAt (fun φ => turnMass sys φ (w φ)) θ ∧
      0 < turnMass sys θ (w θ) ∧
      ∀ᶠ φ in 𝓝 θ, deriv (liouvilleMixedF D sys) φ ≠ 0 →
        ContinuousOn (w φ) (Icc (0 : ℝ) (sys.T₁ φ)) ∧
        ∃ c : ℝ, ∀ t ∈ Ioo (0 : ℝ) (sys.T₁ φ), sys.B t φ ≠ 0 →
          (sys.B t φ) ^ 4 * w φ t = turnAlong sys φ t - c := by
  obtain ⟨h₀, hT, hne⟩ := turn_stationary_interior sys hg hr_pos hr_lt
    hx_pos hx_reg θ hθ hB
  have hiso := turn_critical_isolated sys hr_pos hx_pos θ hF
  let X : ℝ × ℝ → ℝ := fun p => turnFold D.a (sys.u p.2 p.1)
  let Y : ℝ × ℝ → ℝ := fun p => turnFold D.b (sys.v p.2 p.1)
  have hXc : Continuous X :=
    (turn_folded_X_cont sys).comp (continuous_snd.prodMk continuous_fst)
  have hYc : Continuous Y :=
    (turn_folded_Y_cont sys hg).comp (continuous_snd.prodMk continuous_fst)
  have hx : ∀ φ t, D.X (X (φ, t)) = D.X (sys.u t φ) :=
    fun φ t => (turnFold_X D _).1
  have hy : ∀ φ t, D.Y (Y (φ, t)) = D.Y (sys.v t φ) :=
    fun φ t => (turnFold_Y D _).1
  have hP : ∀ φ t, turnAlong sys φ t =
      turnPotential D (liouvilleMixedF D sys φ) (X (φ, t)) (Y (φ, t)) := by
    intro φ t
    dsimp [turnAlong, X, Y]
    rw [turnPotential_fold_u, turnPotential_fold_v]
  have hbs : ∀ φ t, 0 ≤ t → (sys.B t φ) ^ 2 =
      (D.X (X (φ, t)) - liouvilleMixedF D sys φ) *
        (liouvilleMixedF D sys φ - D.Y (Y (φ, t))) := by
    intro φ t ht
    rw [hx, hy]
    exact (mixed_invariants sys henergy φ t ht).2
  have hxy : ∀ᶠ φ in 𝓝 θ, ∀ t ∈ Icc (0 : ℝ) (sys.T₁ φ),
      D.X (X (φ, t)) ≠ D.Y (Y (φ, t)) := by
    filter_upwards [(turn_F_cont sys).continuousAt.eventually_ne hf] with φ hφ
    intro t ht
    rw [hx, hy]
    exact sub_ne_zero.mp (mixed_denominator sys henergy φ t ht.1 (Or.inl hφ))
  have hroot₀ := hbs θ 0 le_rfl
  have hrootT := hbs θ (sys.T₁ θ) (sys.hT₁_nth θ hθ).2.1.le
  rw [h₀, zero_pow (by norm_num : 2 ≠ 0)] at hroot₀
  rw [hT, zero_pow (by norm_num : 2 ≠ 0)] at hrootT
  rcases lt_or_gt_of_ne hf with hneg | hpos
  · have hfx : ∀ t, liouvilleMixedF D sys θ ≠ D.X (X (θ, t)) :=
      fun t => (hneg.trans_le (turn_X_nonneg D _)).ne
    have hl : D.Y (Y (θ, 0)) = liouvilleMixedF D sys θ :=
      (sub_eq_zero.mp ((mul_eq_zero.mp hroot₀.symm).resolve_left
        (sub_ne_zero.mpr (hfx 0).symm))).symm
    have hlt : D.Y (Y (θ, sys.T₁ θ)) = liouvilleMixedF D sys θ :=
      (sub_eq_zero.mp ((mul_eq_zero.mp hrootT.symm).resolve_left
        (sub_ne_zero.mpr (hfx _).symm))).symm
    have hym : ∀ t, Y (θ, t) ∈ Icc (0 : ℝ) (D.b / 2) :=
      fun t => turnFold_mem D.hb _
    have hend : Y (θ, sys.T₁ θ) = Y (θ, 0) :=
      (turn_Y_strict hg).injOn (hym _) (hym _) (hlt.trans hl.symm)
    have hy₀ : D.Y (Y (θ, 0)) = D.Y v₀ := by
      rw [hy, (sys.hinit θ).2.1]
    have hi : Y (θ, 0) ∈ Ioo (0 : ℝ) (D.b / 2) := by
      refine ⟨lt_of_le_of_ne (hym 0).1 ?_, lt_of_le_of_ne (hym 0).2 ?_⟩
      · intro he
        rw [← he, D.hY_zero] at hy₀
        linarith
      · intro he
        rw [he] at hy₀
        linarith
    have hdl : deriv D.Y (Y (θ, 0)) ≠ 0 := by
      have hd := hg.1 _ hi
      change 0 < deriv (-D.Y) (Y (θ, 0)) at hd
      rw [(D.hY_anal _ (mem_univ _)).differentiableAt.hasDerivAt.neg.deriv] at hd
      exact (neg_pos.mp hd).ne
    have hxc : Continuous D.X := continuous_iff_continuousAt.mpr
      (fun u => (D.hX_anal u (mem_univ _)).continuousAt)
    refine turn_chart_profiles sys θ hθ
      (g := D.Y) (h := D.X)
      (P := fun f v u => turnPotential D f u v)
      (k := fun v u => -turnV D u v)
      (C := fun v => (deriv D.Y v) ^ 2 / 4)
      (x := Y) (z := X)
      D.hY_anal hxc hYc hXc ?_ ?_ ?_ ?_ hiso hP ?_ ?_ hl hdl hend hne ?_
    · intro f v u hgap
      have hs : ContinuousAt (fun p : ℝ × ℝ × ℝ =>
          (p.1, p.2.2, p.2.1)) (f, v, u) := by fun_prop
      exact turn_comp_at hs (turnPotential_cont_at D f u v hgap.symm)
    · intro v u hgap
      have hs : ContinuousAt (fun p : ℝ × ℝ => (p.2, p.1)) (v, u) :=
        continuousAt_snd.prodMk continuousAt_fst
      exact (turn_comp_at hs (turn_partials_cont_at D u v hgap.symm).2).neg
    · intro f v u hgap
      have hd := (turn_chain D f (hasDerivAt_const v u)
        (hasDerivAt_id' v) (sub_ne_zero.mpr hgap.symm)).2
      convert hd using 1 <;> try rfl
      ring
    · intro v u hgap
      exact turnPotential_right D _ _ (sub_ne_zero.mpr hgap.symm)
    · intro φ t ht
      rw [hbs φ t ht]
      ring
    · filter_upwards [hxy, (turn_F_cont sys).continuousAt.eventually
        (gt_mem_nhds hneg)] with φ hφ hfφ
      intro t ht
      exact ⟨(hφ t ht).symm, (hfφ.trans_le (turn_X_nonneg D _)).ne⟩
    · intro t ht
      exact turn_nonpositive_sign sys hg henergy θ 0 le_rfl hneg.le h₀
        t ht.1.le (hne t ht)
  · have hfz : liouvilleMixedF D sys θ ≠ D.Y (Y (θ, 0)) :=
      (lt_of_le_of_lt (turn_Y_nonpos D _) hpos).ne'
    have hl : D.X (X (θ, 0)) = liouvilleMixedF D sys θ :=
      sub_eq_zero.mp ((mul_eq_zero.mp hroot₀.symm).resolve_right
        (sub_ne_zero.mpr hfz))
    have hdl : deriv D.X (X (θ, 0)) ≠ 0 := by
      apply hx_reg
      rw [hx, (sys.hinit θ).1]
    obtain ⟨hend, hsign⟩ := turn_positive_return sys hg henergy θ hθ
      hpos h₀ hT hne hbalance
    have hyc : Continuous D.Y := continuous_iff_continuousAt.mpr
      (fun v => (D.hY_anal v (mem_univ _)).continuousAt)
    refine turn_chart_profiles sys θ hθ
      (g := D.X) (h := D.Y) (P := turnPotential D)
      (k := fun u v => -turnU D u v)
      (C := fun u => -(deriv D.X u) ^ 2 / 4)
      (x := X) (z := Y)
      D.hX_anal hyc hXc hYc (turnPotential_cont_at D)
      ?_ ?_ ?_ hiso hP hbs ?_ hl hdl hend hne hsign
    · intro u v hgap
      exact (turn_partials_cont_at D u v hgap).1.neg
    · intro f u v hgap
      have hd := (turn_chain D f (hasDerivAt_id' u)
        (hasDerivAt_const u v) (sub_ne_zero.mpr hgap)).2
      convert hd using 1 <;> try rfl
      ring
    · intro u v hgap
      exact turnPotential_left D _ _ (sub_ne_zero.mpr hgap)
    · filter_upwards [hxy, (turn_F_cont sys).continuousAt.eventually
        (lt_mem_nhds hpos)] with φ hφ hfφ
      intro t ht
      exact ⟨hφ t ht, (lt_of_le_of_lt (turn_Y_nonpos D _) hfφ).ne'⟩

private theorem stationary_turn_weights
    (hg : TurnGeometry D)
    (hr_pos : 0 < -D.Y v₀) (hr_lt : -D.Y v₀ < -D.Y (D.b / 2))
    (hx_pos : 0 < D.X u₀) (hx_reg : ∀ u : ℝ, D.X u = D.X u₀ → deriv D.X u ≠ 0)
    (henergy : TurnEnergy sys)
    (θ : ℝ) (hθ : sys.T₁_fin θ)
    (hF : deriv (liouvilleMixedF D sys) θ = 0)
    (hB : ∀ t ∈ Icc (0 : ℝ) (sys.T₁ θ),
      sys.B t θ = deriv (fun s => sys.B s θ) 0 * sys.y t θ)
    (hflux : (∫ t in (0 : ℝ)..sys.T₁ θ, sys.KN t θ * (sys.B t θ) ^ 3) = 0) :
    ∃ w : ℝ → ℝ → ℝ,
      ContinuousAt (fun φ => turnMass sys φ (w φ)) θ ∧
      0 < turnMass sys θ (w θ) ∧
      ∀ᶠ φ in 𝓝 θ, deriv (liouvilleMixedF D sys) φ ≠ 0 →
        TurnWeight sys φ (w φ) := by
  have hT := (sys.hT₁_nth θ hθ).2.1
  have hB0 := hB 0 ⟨le_rfl, hT.le⟩
  rw [sys.hy_zero θ, mul_zero] at hB0
  have hf := mixed_stationary_energy_ne sys henergy hr_pos hx_pos θ hB0
  have hbalance := mixed_stationary_balance sys henergy θ hθ hf hflux
  obtain ⟨w, hc, hp, he⟩ :=
    balanced_turn_profiles sys hg hr_pos hr_lt hx_pos hx_reg henergy
      θ hθ hF hf hB hbalance
  refine ⟨w, hc, hp, ?_⟩
  filter_upwards [he] with φ hφ
  intro hne
  obtain ⟨hw, c, hwc⟩ := hφ hne
  exact mixed_profile_weight sys henergy φ hw hwc

private theorem mixed_critical_classification
    (hg : TurnGeometry D)
    (hr_pos : 0 < -D.Y v₀) (hr_lt : -D.Y v₀ < -D.Y (D.b / 2))
    (hx_pos : 0 < D.X u₀) (hx_reg : ∀ u : ℝ, D.X u = D.X u₀ → deriv D.X u ≠ 0)
    (θ : ℝ) (hθ : sys.T₁_fin θ) (hcrit : deriv sys.T₁ θ = 0) :
    DifferentiableAt ℝ (deriv sys.T₁) θ ∧
    deriv (deriv sys.T₁) θ ≠ 0 ∧
    (0 ≤ deriv (deriv sys.T₁) θ → liouvilleMixedF D sys θ = D.Y v₀) := by
  have henergy := mixed_energy sys
  have hF : deriv (liouvilleMixedF D sys) θ = 0 := by
    by_contra hne
    obtain ⟨w, hw, hm⟩ := regular_turn_weight sys hg hr_pos hr_lt hx_pos hx_reg
      henergy θ hθ hne (mixed_single_turn sys θ hθ hne)
    have hi := mixed_weight_identity sys θ hθ hne hw
    rw [hcrit, mul_zero] at hi
    exact (mul_ne_zero (mul_ne_zero (by norm_num : (3 / 2 : ℝ) ≠ 0) hne) hm)
      hi.symm
  obtain ⟨w, hwc, hwp, hw⟩ := stationary_turn_weights sys hg hr_pos hr_lt
    hx_pos hx_reg henergy θ hθ hF (mixed_stationary_B sys θ hθ hF)
    (mixed_stationary_flux sys θ hθ hcrit hF)
  obtain ⟨d, hd, hdne, hdmin⟩ := mixed_F_critical sys hr_pos hx_pos θ hF
  let J : ℝ → ℝ := fun φ => deriv (fun t => sys.y t φ) (sys.T₁ φ)
  let M : ℝ → ℝ := fun φ =>
    ((3 / 2 : ℝ) * turnMass sys φ (w φ)) / (J φ) ^ 2
  have hJ : J θ ≠ 0 := (sys.hT₁_nth θ hθ).2.2.1.2.2
  have hJc : ContinuousAt J θ := by
    have hp : ContinuousAt (fun φ => (sys.T₁ φ, φ)) θ :=
      (sys.hT₁_diff θ hθ).continuousAt.prodMk continuousAt_id
    exact sys.hy_deriv_cont.continuousAt.comp hp
  have hMc : ContinuousAt M θ :=
    (continuousAt_const.mul hwc).div (hJc.pow 2) (pow_ne_zero 2 hJ)
  have hMp : 0 < M θ :=
    div_pos (mul_pos (by norm_num) hwp) (sq_pos_of_ne_zero hJ)
  have hfin : ∀ᶠ φ in 𝓝 θ, sys.T₁_fin φ :=
    sys.hT₁_open.mem_nhds hθ
  have he : ∀ᶠ φ in 𝓝 θ, deriv (liouvilleMixedF D sys) φ ≠ 0 →
      deriv sys.T₁ φ = M φ * deriv (liouvilleMixedF D sys) φ := by
    filter_upwards [hfin, hw] with φ hφ hwφ
    intro hne
    have hi := mixed_weight_identity sys φ hφ hne (hwφ hne)
    have hj : J φ ≠ 0 := (sys.hT₁_nth φ hφ).2.2.1.2.2
    change (J φ) ^ 2 * deriv sys.T₁ φ =
      (3 / 2 : ℝ) * deriv (liouvilleMixedF D sys) φ * turnMass sys φ (w φ) at hi
    dsimp only [M]
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff (pow_ne_zero 2 hj)).mpr
    nlinarith [hi]
  have hder := derivative_with_continuous_multiplier hcrit hF hd hdne hMc he
  refine ⟨hder.differentiableAt, ?_, ?_⟩
  · rw [hder.deriv]
    exact mul_ne_zero hMp.ne' hdne
  · intro hnonneg
    apply hdmin
    rw [hder.deriv] at hnonneg
    by_contra hn
    exact (not_lt_of_ge hnonneg) (mul_neg_of_pos_of_neg hMp (lt_of_not_ge hn))

end Mixed

/-- **Mixed-curvature weights and proof of `prop:turn` (Section 4.3)**:
under `HasExactSixCriticalPoints D`, `K_u(u, 0) < 0` on `(0, a/2)`, `K_v(0, v) > 0` on `(0, b/2)`
(so `r' > 0` on `(0, b/2)`, `r''(b/2) < 0`, `S = -K_u > 0`, `T = K_v > 0` by
`LiouvilleSwapAndMonotone`), for any generic source `(u₀, v₀)` with `0 < -D.Y v₀ < -D.Y (D.b/2)`,
`0 < D.X u₀`, and `D.X u₀` a regular value of `D.X`, and any `sys : LiouvilleMixedGeodesicSystem D u₀ v₀`:
1. Every critical point `θ` of `T₁` where `T₁_fin θ` holds is nondegenerate (`T₁''(θ) ≠ 0`).
2. Any local minimum `θ` of `T₁` where `T₁_fin θ` holds satisfies `liouvilleMixedF D sys θ = D.Y v₀`. -/
theorem prop_turn_for_oriented
    {D : LiouvilleSphereData}
    (hSix : HasExactSixCriticalPoints D)
    (hKu0 : ∀ u ∈ Ioo (0 : ℝ) (D.a / 2), deriv (fun u' => liouvilleCurvRaw D u' 0) u < 0)
    (hKv0 : ∀ v ∈ Ioo (0 : ℝ) (D.b / 2), 0 < deriv (fun v' => liouvilleCurvRaw D 0 v') v)
    {u₀ v₀ : ℝ}
    (hr_pos : 0 < -D.Y v₀) (hr_lt : -D.Y v₀ < -D.Y (D.b / 2))
    (hx_pos : 0 < D.X u₀) (hx_reg : ∀ u : ℝ, D.X u = D.X u₀ → deriv D.X u ≠ 0)
    (sys : LiouvilleMixedGeodesicSystem D u₀ v₀) :
    (∀ θ : ℝ, sys.T₁_fin θ → deriv sys.T₁ θ = 0 →
      DifferentiableAt ℝ (deriv sys.T₁) θ ∧ deriv (deriv sys.T₁) θ ≠ 0) ∧
    (∀ θ : ℝ, sys.T₁_fin θ → IsLocalMin sys.T₁ θ →
      liouvilleMixedF D sys θ = D.Y v₀) := by
  obtain ⟨hr, hrr, hrmax⟩ := prop_turn_monotone_r D hSix hKu0 hKv0
  obtain ⟨hku, hkv⟩ := prop_turn_sign_propagation D hSix hKu0 hKv0
  have hg : TurnGeometry D := ⟨hr, hrr, hrmax, hku, hkv⟩
  have hclass := mixed_critical_classification sys hg hr_pos hr_lt hx_pos hx_reg
  constructor
  · intro θ hθ hcrit
    have hc := hclass θ hθ hcrit
    exact ⟨hc.1, hc.2.1⟩
  · intro θ hθ hmin
    have hc := hclass θ hθ hmin.deriv_eq_zero
    apply hc.2.2
    have hfin : ∀ᶠ φ in 𝓝 θ, sys.T₁_fin φ :=
      sys.hT₁_open.mem_nhds hθ
    exact second_deriv_nonneg_at_local_min hmin
      (hfin.mono (fun φ hφ => sys.hT₁_diff φ hφ)) hc.1

private theorem axis_deriv_pos {f : ℝ → ℝ} {a c L : ℝ}
    (hL : 0 < L)
    (hc : Tendsto f (𝓝[≠] (0 : ℝ)) (𝓝 c))
    (hlim : Tendsto (fun x => (f x - c) / x ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 L))
    (hne : ∀ x ∈ Ioo (0 : ℝ) a, deriv f x ≠ 0) :
    ∀ x ∈ Ioo (0 : ℝ) a, 0 < deriv f x := by
  intro x hx
  have hd : ∀ z ∈ Ioo (0 : ℝ) a, DifferentiableAt ℝ f z :=
    fun z hz => differentiableAt_of_deriv_ne_zero (hne z hz)
  have hpos : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < (f t - c) / t ^ 2 :=
    hlim.eventually (lt_mem_nhds hL)
  have hright : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → c < f t := by
    filter_upwards [eventually_nhdsWithin_iff.mp hpos] with t ht htp
    have hp := ht htp.ne'
    have hp' : 0 < (f t - c) / t ^ 2 := hp
    rw [lt_div_iff₀ (sq_pos_of_pos htp), zero_mul] at hp'
    exact sub_pos.mp hp'
  obtain ⟨t, ht, hct⟩ := right_sample hx.1 hright
  have hsmall : ∀ᶠ s in 𝓝[≠] (0 : ℝ), f s < f t :=
    hc.eventually (gt_mem_nhds hct)
  have hsmall' : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < s → f s < f t := by
    filter_upwards [eventually_nhdsWithin_iff.mp hsmall] with s hs hsp
    exact hs hsp.ne'
  obtain ⟨s, hs, hst⟩ := right_sample ht.1 hsmall'
  rcases lt_or_gt_of_ne (hne x hx) with hneg | hpos'
  · obtain ⟨y, hy, hyx⟩ := right_sample hx.2
      (right_drop_of_deriv_neg (hd x hx) hneg)
    have hsy : s < y := hs.2.trans (ht.2.trans hy.1)
    have hsub : Icc s y ⊆ Ioo (0 : ℝ) a :=
      fun _ hz => ⟨hs.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
    have hcont : ContinuousOn f (Icc s y) :=
      fun z hz => (hd z (hsub hz)).continuousAt.continuousWithinAt
    obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr hsy.le) hcont
    have htm : f t ≤ f m :=
      hmax (show t ∈ Icc s y from ⟨hs.2.le, (ht.2.trans hy.1).le⟩)
    have hxm : f x ≤ f m :=
      hmax (show x ∈ Icc s y from ⟨(hs.2.trans ht.2).le, hy.1.le⟩)
    have hsm : s < m := by
      apply lt_of_le_of_ne hm.1
      intro he
      rw [← he] at htm
      exact (not_lt_of_ge htm) hst
    have hmy : m < y := by
      apply lt_of_le_of_ne hm.2
      intro he
      rw [he] at hxm
      exact (not_lt_of_ge hxm) hyx
    have hlocal : IsLocalMax f m := by
      change ∀ᶠ z in 𝓝 m, f z ≤ f m
      filter_upwards [Icc_mem_nhds hsm hmy] with z hz
      exact hmax hz
    exact (hne m (hsub hm) hlocal.deriv_eq_zero).elim
  · exact hpos'

private theorem axis_deriv_neg {f : ℝ → ℝ} {a c L : ℝ}
    (hL : L < 0)
    (hc : Tendsto f (𝓝[≠] (0 : ℝ)) (𝓝 c))
    (hlim : Tendsto (fun x => (f x - c) / x ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 L))
    (hne : ∀ x ∈ Ioo (0 : ℝ) a, deriv f x ≠ 0) :
    ∀ x ∈ Ioo (0 : ℝ) a, deriv f x < 0 := by
  let g : ℝ → ℝ := fun x => -f x
  have hd : ∀ x ∈ Ioo (0 : ℝ) a, deriv g x = -deriv f x := by
    intro x hx
    exact (differentiableAt_of_deriv_ne_zero (hne x hx)).hasDerivAt.neg.deriv
  have hgn : ∀ x ∈ Ioo (0 : ℝ) a, deriv g x ≠ 0 := by
    intro x hx
    rw [hd x hx]
    exact neg_ne_zero.mpr (hne x hx)
  have hgl : Tendsto (fun x => (g x - -c) / x ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (-L)) := by
    convert hlim.neg using 1
    funext x
    dsimp [g]
    ring
  have hp := axis_deriv_pos (f := g) (a := a) (c := -c)
    (neg_pos.mpr hL) hc.neg hgl hgn
  intro x hx
  have h := hp x hx
  rw [hd x hx] at h
  exact neg_pos.mp h

private theorem oriented_axes (D : LiouvilleSphereData)
    (hSix : HasExactSixCriticalPoints D)
    (hL : liouvilleBranchLinearCoeff D < 0) :
    (∀ u ∈ Ioo (0 : ℝ) (D.a / 2),
      deriv (fun u' => liouvilleCurvRaw D u' 0) u < 0) ∧
    (∀ v ∈ Ioo (0 : ℝ) (D.b / 2),
      0 < deriv (fun v' => liouvilleCurvRaw D 0 v') v) := by
  obtain ⟨_, hnu, hnv, _, _⟩ := six_grid_points_exhaust_critical D hSix
  obtain ⟨_, _, _, hcu, hcv, hlu, hlv⟩ := branch_germ_opposite_signs D
  exact ⟨axis_deriv_neg hL hcu hlu hnu,
    axis_deriv_pos (neg_pos.mpr hL) hcv hlv hnv⟩

/-- Full proof of Proposition 4 (`prop:turn`), choosing `D` or `D.swap` so `K_u(u, 0) < 0`
and `K_v(0, v) > 0`. -/
theorem prop_turn_proof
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
  have horient : ∃ D' : LiouvilleSphereData,
      (D' = D ∨ IsSwappedLiouville D D') ∧
      HasExactSixCriticalPoints D' ∧ liouvilleBranchLinearCoeff D' < 0 := by
    have hne := (six_grid_points_exhaust_critical D hSix).1
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · exact ⟨D, Or.inl rfl, hSix, hneg⟩
    · obtain ⟨D', hswap, hsix', hcoeff⟩ := liouvilleData_swap_exists D
      refine ⟨D', Or.inr hswap, hsix' hSix, ?_⟩
      rw [hcoeff]
      exact neg_neg_of_pos hpos
  obtain ⟨D', hswap, hsix', hneg⟩ := horient
  obtain ⟨hKu, hKv⟩ := oriented_axes D' hsix' hneg
  obtain ⟨hr, hrr, hmax⟩ := prop_turn_monotone_r D' hsix' hKu hKv
  refine ⟨D', hswap, hr, hrr, hmax, ?_⟩
  intro u₀ v₀ hrpos hrlt hxpos hxreg sys
  exact prop_turn_for_oriented hsix' hKu hKv hrpos hrlt hxpos hxreg sys

end CausticsLiouville
