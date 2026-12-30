module

public import CausticsLiouville.Defs
public import CausticsLiouville.Variation
public import CausticsLiouville.LiouvilleSigns
public import CausticsLiouville.CutArcTopology
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Maps.Proper.Basic

@[expose] public noncomputable section

open Set MeasureTheory Filter Topology

namespace CausticsLiouville

private theorem lw_period_zero {g : ℝ → ℝ} {a : ℝ}
    (hp : ∀ t, g (t + a) = g t) (h0 : g 0 = 0) (m : ℤ) :
    g (m * a) = 0 := by
  have h : Function.Periodic g a := hp
  simpa [zsmul_eq_mul, h0] using h.zsmul m 0

private theorem lw_X_nonneg (D : LiouvilleSphereData) (u : ℝ) :
    0 ≤ D.X u := by
  by_cases h : ∃ m : ℤ, u = m * D.a
  · obtain ⟨m, rfl⟩ := h
    exact le_of_eq (lw_period_zero D.hX_per D.hX_zero m).symm
  · exact (D.hX_pos u (fun m hm => h ⟨m, hm⟩)).le

private theorem lw_Y_nonpos (D : LiouvilleSphereData) (v : ℝ) :
    D.Y v ≤ 0 := by
  by_cases h : ∃ m : ℤ, v = m * D.b
  · obtain ⟨m, rfl⟩ := h
    exact le_of_eq (lw_period_zero D.hY_per D.hY_zero m)
  · exact (D.hY_neg v (fun m hm => h ⟨m, hm⟩)).le

private theorem lw_branch_zero (D : LiouvilleSphereData) (u v : ℝ)
    (hb : IsBranchPoint D (liouvilleProj D (u, v))) :
    D.X u = 0 ∧ D.Y v = 0 := by
  obtain ⟨r, s, he, ⟨m, hm⟩, ⟨n, hn⟩⟩ := hb
  let X : LiouvilleSphere D → ℝ :=
    Quot.lift (fun q : ℝ × ℝ => D.X q.1)
      (fun a b h => ((liouville_even_periodic_derivs D).1 a b h).1)
  let Y : LiouvilleSphere D → ℝ :=
    Quot.lift (fun q : ℝ × ℝ => D.Y q.2)
      (fun a b h => ((liouville_even_periodic_derivs D).1 a b h).2)
  have hx : D.X r = D.X u := congrArg X he
  have hy : D.Y s = D.Y v := congrArg Y he
  constructor
  · rw [← hx, hm]
    exact lw_period_zero D.hX_per D.hX_zero m
  · rw [← hy, hn]
    exact lw_period_zero D.hY_per D.hY_zero n

private theorem lw_gap (D : LiouvilleSphereData) (u v : ℝ)
    (hb : ¬ IsBranchPoint D (liouvilleProj D (u, v))) :
    0 < D.X u - D.Y v := by
  have hx := lw_X_nonneg D u
  have hy := lw_Y_nonpos D v
  by_contra! h
  apply hb
  refine ⟨u, v, rfl, ?_, ?_⟩
  · by_contra hm
    have := D.hX_pos u (fun m he => hm ⟨m, he⟩)
    linarith
  · by_contra hn
    have := D.hY_neg v (fun n he => hn ⟨n, he⟩)
    linarith

private theorem lw_gap_sys {D : LiouvilleSphereData} {p : LiouvilleSphere D}
    (sys : LiouvilleGeodesicSystem D p) (t θ : ℝ)
    (hb : ¬ IsBranchPoint D (sys.γ t θ)) :
    0 < D.X (sys.u t θ) - D.Y (sys.v t θ) := by
  apply lw_gap
  rwa [sys.hγ_lift] at hb

private theorem lw_away {D : LiouvilleSphereData} {p : LiouvilleSphere D}
    (sys : LiouvilleGeodesicSystem D p) (t θ : ℝ)
    (hb : ¬ IsBranchPoint D (sys.γ t θ)) :
    ∀ᶠ s in 𝓝 t, ¬ IsBranchPoint D (sys.γ s θ) := by
  have hx : Continuous (fun s => D.X (sys.u s θ)) :=
    sys.hx_cont.comp (continuous_id.prodMk continuous_const)
  have hz : Continuous (fun s => D.Y (sys.v s θ)) :=
    sys.hz_cont.comp (continuous_id.prodMk continuous_const)
  have he : ∀ᶠ s in 𝓝 t, 0 < D.X (sys.u s θ) - D.Y (sys.v s θ) :=
    (isOpen_lt continuous_const (hx.sub hz)).mem_nhds (lw_gap_sys sys t θ hb)
  filter_upwards [he] with s hs
  intro h
  rw [sys.hγ_lift] at h
  obtain ⟨h₁, h₂⟩ := lw_branch_zero D _ _ h
  linarith

private theorem lw_F_deriv {D : LiouvilleSphereData} {p : LiouvilleSphere D}
    (sys : LiouvilleGeodesicSystem D p) (t θ : ℝ)
    (hb : ¬ IsBranchPoint D (sys.γ t θ)) :
    HasDerivAt (fun s => D.X (sys.u s θ) - (sys.pu s θ) ^ 2) 0 t := by
  have hx := (D.hX_anal _ (mem_univ (sys.u t θ))).differentiableAt.hasDerivAt
  have hd := (hx.comp t (sys.hu_deriv t θ hb)).sub ((sys.hpu_deriv t θ hb).pow 2)
  have hn := (lw_gap_sys sys t θ hb).ne'
  have he :
      deriv D.X (sys.u t θ) * (sys.pu t θ / (D.X (sys.u t θ) - D.Y (sys.v t θ))) -
        2 * sys.pu t θ *
          (deriv D.X (sys.u t θ) / (2 * (D.X (sys.u t θ) - D.Y (sys.v t θ)))) = 0 := by
    field_simp
    <;> ring
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, he] at hd
  exact hd

private theorem lw_const_interval {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hc : Continuous g)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt g 0 t) :
    g a = g b := by
  rcases hab.eq_or_lt with he | hlt
  · rw [he]
  have hdiff : DifferentiableOn ℝ g (Ioo a b) :=
    fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc', he⟩ := exists_deriv_eq_slope g hlt hc.continuousOn hdiff
  rw [(hd c hc').deriv] at he
  have hq : (g b - g a) / (b - a) = 0 := he.symm
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp hq).resolve_right
    (sub_ne_zero.mpr hlt.ne'))).symm

private theorem lw_const_finite {g : ℝ → ℝ} (hc : Continuous g)
    (E : Finset ℝ) {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Ioo a b, t ∉ E → HasDerivAt g 0 t) :
    g a = g b := by
  classical
  induction E using Finset.induction_on generalizing a b with
  | empty =>
      exact lw_const_interval hab hc (fun t ht => hd t ht (by simp))
  | @insert e E he ih =>
      by_cases h : e ∈ Ioo a b
      · have hl : g a = g e := by
          apply ih h.1.le
          intro t ht hn
          apply hd t ⟨ht.1, ht.2.trans h.2⟩
          simp [ht.2.ne, hn]
        have hr : g e = g b := by
          apply ih h.2.le
          intro t ht hn
          apply hd t ⟨h.1.trans ht.1, ht.2⟩
          simp [ht.1.ne', hn]
        exact hl.trans hr
      · apply ih hab
        intro t ht hn
        apply hd t ht
        have hne : t ≠ e := fun hte => h (hte ▸ ht)
        simp [hne, hn]

private theorem lw_F_nonnegative_time
    {D : LiouvilleSphereData} {p : LiouvilleSphere D}
    (sys : LiouvilleGeodesicSystem D p) (θ t : ℝ) (ht : 0 ≤ t) :
    D.X (sys.u t θ) - (sys.pu t θ) ^ 2 = liouvilleF D sys θ := by
  rcases ht.eq_or_lt with he | hp
  · subst t
    rfl
  obtain ⟨E, hE⟩ := sys.hfin_hits θ t hp
  symm
  apply lw_const_finite (sys.hF_cont_t θ) E ht
  intro s hs hn
  apply lw_F_deriv
  exact fun hb => hn (hE s ⟨hs.1.le, hs.2.le⟩ (Or.inl hb))

private theorem lw_wronskian {D : LiouvilleSphereData} {p : LiouvilleSphere D}
    (sys : LiouvilleGeodesicSystem D p) (t θ : ℝ) :
    deriv (liouvilleF D sys) θ =
      2 * (sys.B t θ * deriv (fun s => sys.y s θ) t -
        deriv (fun s => sys.B s θ) t * sys.y t θ) := by
  let K := sys.killing
  have hp := polarization_killing_2d
    (K.hdQ_lin1 t θ) (K.hdQ_lin2 t θ) (K.hdQ_lin3 t θ)
    (K.hdQ_symm t θ) (K.hdQ_killing t θ)
    (K.V_frame t θ) (K.N_frame t θ)
  unfold liouvilleF
  rw [K.hF_theta_eq_dQ t θ, hp, K.hB_eq_Q t θ, K.hB'_eq_dQ t θ,
    K.hQ_symm t θ (K.N_frame t θ) (K.V_frame t θ)]
  ring

private theorem lw_B_deriv {D : LiouvilleSphereData} {p : LiouvilleSphere D}
    (sys : LiouvilleGeodesicSystem D p) (t θ : ℝ)
    (hb : ¬ IsBranchPoint D (sys.γ t θ)) :
    deriv (fun s => sys.B s θ) t =
      (deriv D.X (sys.u t θ) * sys.pv t θ - deriv D.Y (sys.v t θ) * sys.pu t θ) /
        (2 * (D.X (sys.u t θ) - D.Y (sys.v t θ))) := by
  have he : (fun s => sys.B s θ) =ᶠ[𝓝 t]
      (fun s => sys.pu s θ * sys.pv s θ) := by
    filter_upwards [lw_away sys t θ hb] with s hs
    exact sys.hB_def s θ hs
  have hd := (sys.hpu_deriv t θ hb).mul (sys.hpv_deriv t θ hb)
  rw [he.deriv_eq]
  refine hd.deriv.trans ?_
  have hn := (lw_gap_sys sys t θ hb).ne'
  field_simp
  <;> ring

/-- **Conservation of `F = X(u) - p_u² = Y(v) + p_v²`** along every geodesic on `LiouvilleSphere D`
for `t ≥ 0`, plus the Wronskian identity `∂_θ F = 2 (B y' - B' y)` proved via `lem_variation_wronskian`,
and the derivative identity `B' = -(dx(N) + dz(N)) / 2` off branch points. -/
theorem liouville_F_const_and_wronskian
    {D : LiouvilleSphereData} {p : LiouvilleSphere D}
    (sys : LiouvilleGeodesicSystem D p) (θ : ℝ) :
    (∀ t : ℝ, 0 ≤ t → D.X (sys.u t θ) - (sys.pu t θ) ^ 2 = liouvilleF D sys θ) ∧
    (∀ t : ℝ, 0 ≤ t → ¬ IsBranchPoint D (sys.γ t θ) →
      D.Y (sys.v t θ) ≤ liouvilleF D sys θ ∧ liouvilleF D sys θ ≤ D.X (sys.u t θ)) ∧
    (∀ t : ℝ, deriv (liouvilleF D sys) θ =
      2 * (sys.B t θ * deriv (fun s => sys.y s θ) t -
        deriv (fun s => sys.B s θ) t * sys.y t θ)) ∧
    (∀ t : ℝ, ¬ IsBranchPoint D (sys.γ t θ) →
      deriv (fun s => sys.B s θ) t =
        (deriv D.X (sys.u t θ) * sys.pv t θ - deriv D.Y (sys.v t θ) * sys.pu t θ) /
          (2 * (D.X (sys.u t θ) - D.Y (sys.v t θ)))) := by
  refine ⟨fun t ht => lw_F_nonnegative_time sys θ t ht, ?_, fun t => lw_wronskian sys t θ,
    fun t hb => lw_B_deriv sys t θ hb⟩
  intro t ht hb
  rw [← lw_F_nonnegative_time sys θ t ht]
  have hs := sys.hspeed t θ hb
  constructor
  · nlinarith [sq_nonneg (sys.pv t θ)]
  · exact sub_le_self _ (sq_nonneg _)

private theorem lw_angle {D : LiouvilleSphereData} {p : LiouvilleSphere D}
    (sys : LiouvilleGeodesicSystem D p) (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) :
    (deriv (fun s => sys.y s θ) (sys.T n θ)) ^ 2 * deriv (sys.T n) θ =
      - ∫ t in (0 : ℝ)..sys.T n θ, sys.KN t θ * (sys.y t θ) ^ 3 := by
  classical
  let K : ℝ → ℝ := fun t =>
    if IsBranchPoint D (sys.γ t θ) then liouvilleBranchCurv D
    else liouvilleCurvRaw D (sys.u t θ) (sys.v t θ)
  let z : ℝ → ℝ := fun t => deriv (fun φ => sys.y t φ) θ
  have hT := sys.hT_nth n hn θ
  have hyc : Continuous (fun t => sys.y t θ) :=
    sys.hy_cont.comp (continuous_id.prodMk continuous_const)
  refine lem_variation_angle (K := K) (z := z) (y := fun t => sys.y t θ)
    (K_N := fun t => sys.KN t θ) hT.2.1 (sys.hy_zero θ) hT.2.2.1.1
    (fun t _ => sys.hy_diff_t t θ) (fun t _ => sys.hy_deriv_diff_t t θ)
    ?_ (sys.hz_zero θ) (sys.hz_deriv_zero θ) (sys.hT_ift n hn θ)
    (fun t _ => sys.hz_diff_t t θ) (fun t _ => sys.hz_deriv_diff_t t θ)
    ?_ (((sys.hKN_cont_t θ).mul (hyc.pow 3)).intervalIntegrable _ _)
  · intro t _
    by_cases hb : IsBranchPoint D (sys.γ t θ)
    · simpa [K, hb] using sys.hy_jacobi_branch t θ hb
    · simpa [K, hb] using sys.hy_jacobi t θ hb
  · intro t _
    by_cases hb : IsBranchPoint D (sys.γ t θ)
    · simpa [K, z, hb] using sys.hz_ode_branch t θ hb
    · simpa [K, z, hb] using sys.hz_ode t θ hb

private theorem lw_weight_identity
    {D : LiouvilleSphereData} {p : LiouvilleSphere D}
    (sys : LiouvilleGeodesicSystem D p) (n : ℕ) (hn : 1 ≤ n) (θ : ℝ)
    {w : ℝ → ℝ} {E : Finset ℝ}
    (hw : SatisfiesWeightODE (fun t => sys.B t θ) (fun t => sys.KN t θ)
      w (sys.T n θ) E) :
    (deriv (fun s => sys.y s θ) (sys.T n θ)) ^ 2 * deriv (sys.T n) θ =
      (3 / 2 : ℝ) * deriv (liouvilleF D sys) θ *
        ∫ t in (0 : ℝ)..sys.T n θ, w t * (sys.y t θ) ^ 2 := by
  have hT := sys.hT_nth n hn θ
  have hyc : Continuous (fun t => sys.y t θ) :=
    sys.hy_cont.comp (continuous_id.prodMk continuous_const)
  have hyd : Continuous (fun t => deriv (fun s => sys.y s θ) t) :=
    sys.hy_deriv_cont.comp (continuous_id.prodMk continuous_const)
  exact lem_variation_weight (y := fun t => sys.y t θ)
    (B := fun t => sys.B t θ) (K_N := fun t => sys.KN t θ)
    hT.2.1 (sys.hy_zero θ) hT.2.2.1.1
    (fun t _ => sys.hy_diff_t t θ) hyd.continuousOn
    (fun t _ => sys.hB_diff_t t θ) (sys.hB_deriv_cont_t θ).continuousOn
    (((sys.hKN_cont_t θ).mul (hyc.pow 3)).intervalIntegrable _ _)
    (lw_angle sys n hn θ) (fun t _ => lw_wronskian sys t θ) hw

private theorem lw_F_quad {D : LiouvilleSphereData} {p : LiouvilleSphere D}
    (sys : LiouvilleGeodesicSystem D p) (hp : ¬ IsBranchPoint D p) :
    liouvilleF D sys = fun θ =>
      D.Y (sys.v 0 0) * (Real.cos θ) ^ 2 +
        2 * 0 * Real.cos θ * Real.sin θ +
        D.X (sys.u 0 0) * (Real.sin θ) ^ 2 := by
  have hb : ¬ IsBranchPoint D (sys.γ 0 0) := by rwa [sys.hγ_zero]
  have hd := lw_gap_sys sys 0 0 hb
  funext θ
  obtain ⟨hu, _, hx, _⟩ := sys.hinit_nonbranch hp θ
  unfold liouvilleF
  rw [hx, hu, mul_pow, Real.sq_sqrt hd.le]
  nlinarith [congrArg (fun r => D.X (sys.u 0 0) * r)
    (Real.sin_sq_add_cos_sq θ)]

private theorem lw_F_cont {D : LiouvilleSphereData} {p : LiouvilleSphere D}
    (sys : LiouvilleGeodesicSystem D p) :
    Continuous (liouvilleF D sys) := by
  by_cases hp : IsBranchPoint D p
  · have he : liouvilleF D sys = fun _ => 0 :=
      funext (sys.hF_branch hp)
    rw [he]
    exact continuous_const
  · rw [lw_F_quad sys hp]
    exact ((continuous_const.mul (Real.continuous_cos.pow 2)).add
      ((continuous_const.mul Real.continuous_cos).mul Real.continuous_sin)).add
        (continuous_const.mul (Real.continuous_sin.pow 2))

private theorem lw_F_formulas
    {D : LiouvilleSphereData} {p : LiouvilleSphere D}
    (sys : LiouvilleGeodesicSystem D p) (hp : ¬ IsBranchPoint D p) :
    let d := D.X (sys.u 0 0) - D.Y (sys.v 0 0)
    0 < d ∧
    (∀ θ, deriv (liouvilleF D sys) θ = d * Real.sin (2 * θ)) ∧
    (∀ θ, HasDerivAt (deriv (liouvilleF D sys))
      (2 * d * Real.cos (2 * θ)) θ) ∧
    {θ ∈ Ico (0 : ℝ) (2 * Real.pi) | deriv (liouvilleF D sys) θ = 0}.Finite ∧
    {θ ∈ Ico (0 : ℝ) (2 * Real.pi) | deriv (liouvilleF D sys) θ = 0}.ncard = 4 ∧
    (∀ θ, deriv (liouvilleF D sys) θ = 0 →
      deriv (deriv (liouvilleF D sys)) θ ≠ 0) := by
  have hb : ¬ IsBranchPoint D (sys.γ 0 0) := by rwa [sys.hγ_zero]
  have hd := lw_gap_sys sys 0 0 hb
  have hne : D.Y (sys.v 0 0) ≠ D.X (sys.u 0 0) := by linarith
  have hq := four_simple_zeros_of_quadForm
    (D.Y (sys.v 0 0)) 0 (D.X (sys.u 0 0))
  rw [lw_F_quad sys hp]
  refine ⟨hd, ?_, ?_, hq.2.2.1 (Or.inl hne)⟩
  · intro θ
    rw [(hq.1 θ).deriv]
    ring
  · intro θ
    convert hq.2.1 θ using 1
    <;> ring

private theorem lw_half_not_period {a : ℝ} (ha : 0 < a) (m : ℤ) :
    a / 2 ≠ m * a := by
  intro he
  have h0 : (0 : ℝ) < (m : ℝ) := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h ha.le
    linarith
  have h1 : (m : ℝ) < 1 := by
    by_contra! h
    have := mul_le_mul_of_nonneg_right h ha.le
    linarith
  have hm0 : (0 : ℤ) < m := by exact_mod_cast h0
  have hm1 : m < (1 : ℤ) := by exact_mod_cast h1
  omega

private theorem lw_extreme_grid {g : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hp : ∀ t, g (t + a) = g t)
    (he : ∀ t, g (-t) = g t)
    (hd : ∀ t ∈ Ioo (0 : ℝ) (a / 2), deriv g t ≠ 0)
    (x : ℝ) (hx : (∀ t, g t ≤ g x) ∨ (∀ t, g x ≤ g t)) :
    ∃ m : ℤ, x = m * (a / 2) := by
  let m : ℤ := ⌊x / a⌋
  let r : ℝ := x - (m : ℝ) * a
  have h₁ : (m : ℝ) * a ≤ x := (le_div_iff₀ ha).mp (Int.floor_le _)
  have h₂ : x < ((m : ℝ) + 1) * a :=
    (div_lt_iff₀ ha).mp (Int.lt_floor_add_one _)
  have hr₀ : 0 ≤ r := sub_nonneg.mpr h₁
  have hra : r < a := by unfold r; linarith
  have hper : Function.Periodic g a := hp
  have hgr : g r = g x := by
    have hh := hper.zsmul m r
    rw [zsmul_eq_mul, show r + (m : ℝ) * a = x by unfold r; ring] at hh
    exact hh.symm
  have hno : ∀ t ∈ Ioo (0 : ℝ) (a / 2), g t ≠ g x := by
    intro t ht ht'
    apply hd t ht
    rcases hx with hx | hx
    · have hm : IsLocalMax g t := by
        filter_upwards with s
        rw [ht']
        exact hx s
      exact IsLocalMax.deriv_eq_zero hm
    · have hm : IsLocalMin g t := by
        filter_upwards with s
        rw [ht']
        exact hx s
      exact IsLocalMin.deriv_eq_zero hm
  rcases hr₀.eq_or_lt with hz | hz
  · refine ⟨2 * m, ?_⟩
    push_cast
    unfold r at hz
    linarith
  rcases lt_trichotomy r (a / 2) with hl | heq | hg
  · exact False.elim (hno r ⟨hz, hl⟩ hgr)
  · refine ⟨2 * m + 1, ?_⟩
    push_cast
    unfold r at heq
    linarith
  · have ht : a - r ∈ Ioo (0 : ℝ) (a / 2) := ⟨by linarith, by linarith⟩
    apply False.elim
    apply hno (a - r) ht
    rw [show a - r = -r + a by ring, hp, he, hgr]

private theorem lw_corner_grid (D : LiouvilleSphereData)
    (hKpos : HasPositiveCurvature D) (u v : ℝ)
    (hcorner : (D.X u, D.Y v) = (D.X (D.a / 2), 0) ∨
      (D.X u, D.Y v) = (0, D.Y (D.b / 2))) :
    (∃ m : ℤ, u = m * (D.a / 2)) ∧ (∃ n : ℤ, v = n * (D.b / 2)) := by
  obtain ⟨hx, _, hmax, hy, _, hmin⟩ := pos_curv_XY_monotone D hKpos
  have hx' : ∀ t ∈ Ioo (0 : ℝ) (D.a / 2), deriv D.X t ≠ 0 :=
    fun t ht => (hx t ht).ne'
  have hy' : ∀ t ∈ Ioo (0 : ℝ) (D.b / 2), deriv D.Y t ≠ 0 :=
    fun t ht => (hy t ht).ne
  constructor
  · apply lw_extreme_grid D.ha D.hX_per D.hX_even hx' u
    rcases hcorner with h | h
    · left
      have h' : D.X u = D.X (D.a / 2) := congrArg Prod.fst h
      rw [h']
      exact hmax
    · right
      have h' : D.X u = 0 := congrArg Prod.fst h
      rw [h']
      exact lw_X_nonneg D
  · apply lw_extreme_grid D.hb D.hY_per D.hY_even hy' v
    rcases hcorner with h | h
    · left
      have h' : D.Y v = 0 := congrArg Prod.snd h
      rw [h']
      exact lw_Y_nonpos D
    · right
      have h' : D.Y v = D.Y (D.b / 2) := congrArg Prod.snd h
      rw [h']
      exact hmin

private theorem lw_bounds_nonnegative_time
    {D : LiouvilleSphereData} {p : LiouvilleSphere D}
    (sys : LiouvilleGeodesicSystem D p) (θ t : ℝ) (ht : 0 ≤ t) :
    D.Y (sys.v t θ) ≤ liouvilleF D sys θ ∧
    liouvilleF D sys θ ≤ D.X (sys.u t θ) := by
  have hc : Continuous (fun s => D.Y (sys.v s θ)) :=
    sys.hz_cont.comp (continuous_id.prodMk continuous_const)
  have hclosed : IsClosed {s | D.Y (sys.v s θ) ≤ liouvilleF D sys θ} :=
    isClosed_le hc continuous_const
  constructor
  · obtain ⟨E, hE⟩ := sys.hfin_hits θ (t + 1) (by linarith)
    by_contra h
    have ho : IsOpen {s | liouvilleF D sys θ < D.Y (sys.v s θ)} :=
      isOpen_lt continuous_const hc
    have ht' : t ∈ {s | liouvilleF D sys θ < D.Y (sys.v s θ)} := lt_of_not_ge h
    obtain ⟨a, b, hab, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds ht')
    have hl : t < min b (t + 1) := lt_min hab.2 (by linarith)
    apply (Set.Ioo_infinite hl)
    apply (E.finite_toSet).subset
    intro s hst
    have hsb := lt_min_iff.mp hst.2
    have hs' : liouvilleF D sys θ < D.Y (sys.v s θ) :=
      hs ⟨hab.1.trans hst.1, hsb.1⟩
    have hs0 := ht.trans hst.1.le
    apply hE s ⟨hs0, hsb.2.le⟩
    left
    by_contra hb
    have hspeed := sys.hspeed s θ hb
    have hf := lw_F_nonnegative_time sys θ s hs0
    nlinarith [sq_nonneg (sys.pv s θ)]
  · rw [← lw_F_nonnegative_time sys θ t ht]
    exact sub_le_self _ (sq_nonneg _)

private theorem lw_raw_partials
    {D : LiouvilleSphereData} {k : ℝ → ℝ → ℝ}
    (hk : ∀ u v : ℝ, ¬ IsBranchPoint D (liouvilleProj D (u, v)) →
      k (D.X u) (D.Y v) = liouvilleCurvRaw D u v)
    (u v : ℝ) (hb : ¬ IsBranchPoint D (liouvilleProj D (u, v)))
    (hx : DifferentiableAt ℝ (fun x => k x (D.Y v)) (D.X u))
    (hz : DifferentiableAt ℝ (fun z => k (D.X u) z) (D.Y v)) :
    deriv (fun u' => liouvilleCurvRaw D u' v) u =
      deriv (fun x => k x (D.Y v)) (D.X u) * deriv D.X u ∧
    deriv (fun v' => liouvilleCurvRaw D u v') v =
      deriv (fun z => k (D.X u) z) (D.Y v) * deriv D.Y v := by
  have hgap := lw_gap D u v hb
  have hX := (D.hX_anal u (mem_univ _)).differentiableAt
  have hY := (D.hY_anal v (mem_univ _)).differentiableAt
  constructor
  · have hd := hx.hasDerivAt.comp u hX.hasDerivAt
    have hpos : ∀ᶠ r in 𝓝 u, 0 < D.X r - D.Y v :=
      (hX.continuousAt.sub continuousAt_const).eventually
        (lt_mem_nhds hgap)
    have he : (fun r => liouvilleCurvRaw D r v) =ᶠ[𝓝 u]
        (fun r => k (D.X r) (D.Y v)) := by
      filter_upwards [hpos] with r hr
      symm
      apply hk
      intro h
      obtain ⟨h₁, h₂⟩ := lw_branch_zero D r v h
      linarith
    rw [he.deriv_eq]
    exact hd.deriv
  · have hd := hz.hasDerivAt.comp v hY.hasDerivAt
    have hpos : ∀ᶠ r in 𝓝 v, 0 < D.X u - D.Y r :=
      (continuousAt_const.sub hY.continuousAt).eventually
        (lt_mem_nhds hgap)
    have he : (fun r => liouvilleCurvRaw D u r) =ᶠ[𝓝 v]
        (fun r => k (D.X u) (D.Y r)) := by
      filter_upwards [hpos] with r hr
      symm
      apply hk
      intro h
      obtain ⟨h₁, h₂⟩ := lw_branch_zero D u r h
      linarith
    rw [he.deriv_eq]
    exact hd.deriv

private theorem lw_weight_algebra
    {x z f pu pv xu zv w wx wz kx kz : ℝ}
    (hd : 0 < x - z)
    (hf : x - pu ^ 2 = f) (hs : pu ^ 2 + pv ^ 2 = x - z)
    (hp : (f - x) * wx - 2 * w = kx)
    (hq : (f - z) * wz - 2 * w = kz) :
    pu * pv * (wx * (xu * (pu / (x - z))) + wz * (zv * (pv / (x - z)))) +
        4 * ((xu * pv - zv * pu) / (2 * (x - z))) * w =
      kx * xu * (-pv / (x - z)) + kz * zv * (pu / (x - z)) := by
  have h₁ : f - x = -(pu ^ 2) := by linarith
  have h₂ : f - z = pv ^ 2 := by linarith
  rw [← hp, ← hq, h₁, h₂]
  have hn := hd.ne'
  field_simp
  <;> ring

private def lwBoxWeight (A C σ : ℝ) (k : ℝ → ℝ → ℝ)
    (w : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun q : ℝ × ℝ × ℝ => w q.1 q.2.1 q.2.2)
    {q | -C ≤ q.2.2 ∧ q.2.2 ≤ q.1 ∧ q.1 ≤ q.2.1 ∧ q.2.1 ≤ A ∧
      0 ≤ q.2.1 ∧ q.2.2 ≤ 0} ∧
  ∀ f x z, x ∈ Icc (0 : ℝ) A → z ∈ Icc (-C) (0 : ℝ) → z ≤ f → f ≤ x →
    (f < x → DifferentiableAt ℝ (fun r => w f r z) x) ∧
    (z < f → DifferentiableAt ℝ (fun r => w f x r) z) ∧
    (f - x) * deriv (fun r => w f r z) x - 2 * w f x z =
      deriv (fun r => k r z) x ∧
    (f - z) * deriv (fun r => w f x r) z - 2 * w f x z =
      deriv (fun r => k x r) z ∧
    0 ≤ (-σ) * w f x z ∧
    ((x, z) ≠ (A, 0) → (x, z) ≠ (0, -C) → 0 < (-σ) * w f x z)

private theorem lw_weight_equation
    {D : LiouvilleSphereData} {p : LiouvilleSphere D}
    (sys : LiouvilleGeodesicSystem D p)
    {A C σ : ℝ} {k : ℝ → ℝ → ℝ} {w : ℝ → ℝ → ℝ → ℝ}
    (hw : lwBoxWeight A C σ k w)
    (hk : ∀ u v : ℝ, ¬ IsBranchPoint D (liouvilleProj D (u, v)) →
      k (D.X u) (D.Y v) = liouvilleCurvRaw D u v)
    (t θ : ℝ) (ht : 0 ≤ t) (hb : ¬ IsBranchPoint D (sys.γ t θ))
    (hA : D.X (sys.u t θ) ≤ A) (hC : -C ≤ D.Y (sys.v t θ))
    (hkx : DifferentiableAt ℝ (fun x => k x (D.Y (sys.v t θ))) (D.X (sys.u t θ)))
    (hkz : DifferentiableAt ℝ (fun z => k (D.X (sys.u t θ)) z) (D.Y (sys.v t θ))) :
    let x := D.X (sys.u t θ)
    let z := D.Y (sys.v t θ)
    let f := liouvilleF D sys θ
    let wx := deriv (fun r => w f r z) x
    let wz := deriv (fun r => w f x r) z
    sys.B t θ *
        (wx * (deriv D.X (sys.u t θ) * (sys.pu t θ / (x - z))) +
         wz * (deriv D.Y (sys.v t θ) * (sys.pv t θ / (x - z)))) +
      4 * deriv (fun s => sys.B s θ) t * w f x z = sys.KN t θ := by
  dsimp only
  obtain ⟨hl, hu⟩ := lw_bounds_nonnegative_time sys θ t ht
  obtain ⟨_, _, h₁, h₂, _, _⟩ := hw.2 _ _ _
    ⟨lw_X_nonneg D _, hA⟩ ⟨hC, lw_Y_nonpos D _⟩ hl hu
  have hb' : ¬ IsBranchPoint D (liouvilleProj D (sys.u t θ, sys.v t θ)) := by
    rwa [sys.hγ_lift] at hb
  obtain ⟨hku, hkv⟩ := lw_raw_partials hk _ _ hb' hkx hkz
  rw [sys.hKN_def t θ hb, hku, hkv, sys.hB_def t θ hb, lw_B_deriv sys t θ hb]
  exact lw_weight_algebra (lw_gap_sys sys t θ hb)
    (lw_F_nonnegative_time sys θ t ht) (sys.hspeed t θ hb) h₁ h₂

private theorem lw_increment {g : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ r ∈ Icc (min a b) (max a b), DifferentiableAt ℝ g r) :
    ∃ r ∈ Icc (min a b) (max a b),
      g b - g a = deriv g r * (b - a) := by
  have aux : ∀ u v : ℝ, u < v →
      (∀ r ∈ Icc u v, DifferentiableAt ℝ g r) →
      ∃ r ∈ Icc u v, g v - g u = deriv g r * (v - u) := by
    intro u v huv h
    have hc : ContinuousOn g (Icc u v) :=
      fun r hr => (h r hr).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ g (Ioo u v) :=
      fun r hr => (h r ⟨hr.1.le, hr.2.le⟩).differentiableWithinAt
    obtain ⟨r, hr, he⟩ := exists_deriv_eq_slope g huv hc hdiff
    exact ⟨r, ⟨hr.1.le, hr.2.le⟩,
      ((eq_div_iff (sub_ne_zero.mpr huv.ne')).mp he).symm⟩
  rcases lt_trichotomy a b with h | h | h
  · rw [min_eq_left h.le, max_eq_right h.le] at hd ⊢
    exact aux a b h hd
  · subst b
    exact ⟨a, by simp, by simp⟩
  · rw [min_eq_right h.le, max_eq_left h.le] at hd ⊢
    obtain ⟨r, hr, he⟩ := aux b a h hd
    exact ⟨r, hr, by linarith⟩

private theorem lw_chain_partial
    {w : ℝ → ℝ → ℝ} {x z : ℝ → ℝ} {t dx dz : ℝ}
    {S : Set (ℝ × ℝ)}
    (hx : HasDerivAt x dx t) (hz : HasDerivAt z dz t)
    (ht : (x t, z t) ∈ S)
    (hs : ∀ᶠ s in 𝓝 t, ∀ r ∈ Icc (min (x t) (x s)) (max (x t) (x s)),
      (r, z s) ∈ S)
    (hd : ∀ q ∈ S, DifferentiableAt ℝ (fun r => w r q.2) q.1)
    (hc : ContinuousOn (fun q : ℝ × ℝ => deriv (fun r => w r q.2) q.1) S)
    (hdz : DifferentiableAt ℝ (fun r => w (x t) r) (z t)) :
    HasDerivAt (fun s => w (x s) (z s))
      (deriv (fun r => w r (z t)) (x t) * dx +
        deriv (fun r => w (x t) r) (z t) * dz) t := by
  classical
  have hchoose : ∀ s : ℝ, ∃ r ∈ Icc (min (x t) (x s)) (max (x t) (x s)),
      (∀ u ∈ Icc (min (x t) (x s)) (max (x t) (x s)), (u, z s) ∈ S) →
        w (x s) (z s) - w (x t) (z s) =
          deriv (fun u => w u (z s)) r * (x s - x t) := by
    intro s
    by_cases h : ∀ u ∈ Icc (min (x t) (x s)) (max (x t) (x s)), (u, z s) ∈ S
    · obtain ⟨r, hr, he⟩ := lw_increment (g := fun u => w u (z s))
        (a := x t) (b := x s) (fun u hu => hd (u, z s) (h u hu))
      exact ⟨r, hr, fun _ => he⟩
    · exact ⟨x t, ⟨min_le_left _ _, le_max_left _ _⟩, fun hh => (h hh).elim⟩
  choose r hr he using hchoose
  have hlow : Tendsto (fun s => min (x t) (x s)) (𝓝 t) (𝓝 (x t)) := by
    simpa only [min_self] using
      (tendsto_const_nhds (x := x t)).min hx.continuousAt
  have hhigh : Tendsto (fun s => max (x t) (x s)) (𝓝 t) (𝓝 (x t)) := by
    simpa only [max_self] using
      (tendsto_const_nhds (x := x t)).max hx.continuousAt
  have hrt : Tendsto r (𝓝 t) (𝓝 (x t)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh
      (fun s => (hr s).1) (fun s => (hr s).2)
  have hpair : Tendsto (fun s => (r s, z s)) (𝓝 t) (𝓝[S] (x t, z t)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hrt.prodMk_nhds hz.continuousAt, hs.mono (fun s h => h _ (hr s))⟩
  have hp : Tendsto (fun s => deriv (fun u => w u (z s)) (r s))
      (𝓝 t) (𝓝 (deriv (fun u => w u (z t)) (x t))) :=
    (hc _ ht).tendsto.comp hpair
  have hz' : HasDerivAt (fun s => w (x t) (z s))
      (deriv (fun u => w (x t) u) (z t) * dz) t :=
    hdz.hasDerivAt.comp t hz
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hp' := hp.mono_left (nhdsWithin_le_nhds :
    𝓝[≠] t ≤ 𝓝 t)
  refine ((hp'.mul (hasDerivAt_iff_tendsto_slope.mp hx)).add
    (hasDerivAt_iff_tendsto_slope.mp hz')).congr' ?_
  filter_upwards [hs.filter_mono (nhdsWithin_le_nhds :
    𝓝[≠] t ≤ 𝓝 t)] with s h
  simp only [slope_def_field]
  have hval := he s h
  rw [show w (x s) (z s) =
    deriv (fun u => w u (z s)) (r s) * (x s - x t) + w (x t) (z s) by
      linarith only [hval]]
  ring

private theorem lw_chain_weight
    {A C σ f : ℝ} {k : ℝ → ℝ → ℝ} {w : ℝ → ℝ → ℝ → ℝ}
    (hw : lwBoxWeight A C σ k w)
    (hkx : ContinuousOn (fun q : ℝ × ℝ => deriv (fun r => k r q.2) q.1)
      (Icc (0 : ℝ) A ×ˢ Icc (-C) (0 : ℝ)))
    {x z : ℝ → ℝ} {t dx dz : ℝ}
    (hx : HasDerivAt x dx t) (hz : HasDerivAt z dz t)
    (hbox : ∀ s, x s ∈ Icc (0 : ℝ) A ∧ z s ∈ Icc (-C) (0 : ℝ))
    (hxf : f < x t) (hzf : z t < f) :
    HasDerivAt (fun s => w f (x s) (z s))
      (deriv (fun r => w f r (z t)) (x t) * dx +
        deriv (fun r => w f (x t) r) (z t) * dz) t := by
  let R := Icc (0 : ℝ) A ×ˢ Icc (-C) (0 : ℝ)
  let S : Set (ℝ × ℝ) := {q | q ∈ R ∧ q.2 ≤ f ∧ f < q.1}
  have hsub : S ⊆ R := fun _ h => h.1
  have ht : (x t, z t) ∈ S := ⟨hbox t, hzf.le, hxf⟩
  have hd : ∀ q ∈ S,
      DifferentiableAt ℝ (fun r => w f r q.2) q.1 ∧
      (f - q.1) * deriv (fun r => w f r q.2) q.1 - 2 * w f q.1 q.2 =
        deriv (fun r => k r q.2) q.1 := by
    intro q hq
    have hh := hw.2 f q.1 q.2 hq.1.1 hq.1.2 hq.2.1 hq.2.2.le
    exact ⟨hh.1 hq.2.2, hh.2.2.1⟩
  have hwc : ContinuousOn (fun q : ℝ × ℝ => w f q.1 q.2) S := by
    exact hw.1.comp
      (show ContinuousOn (fun q : ℝ × ℝ => (f, q)) S from
        (continuous_const.prodMk continuous_id).continuousOn)
      (fun q hq => ⟨hq.1.2.1, hq.2.1, hq.2.2.le, hq.1.1.2,
        hq.1.1.1, hq.1.2.2⟩)
  have hc : ContinuousOn
      (fun q : ℝ × ℝ => deriv (fun r => w f r q.2) q.1) S := by
    have hquot : ContinuousOn (fun q : ℝ × ℝ =>
        (deriv (fun r => k r q.2) q.1 + 2 * w f q.1 q.2) / (f - q.1)) S :=
      ((hkx.mono hsub).add (continuousOn_const.mul hwc)).div
        (continuousOn_const.sub continuous_fst.continuousOn)
        (fun q hq => sub_ne_zero.mpr hq.2.2.ne)
    apply hquot.congr
    intro q hq
    apply (eq_div_iff (sub_ne_zero.mpr hq.2.2.ne)).mpr
    linarith only [(hd q hq).2]
  have hs : ∀ᶠ s in 𝓝 t, ∀ r ∈ Icc (min (x t) (x s)) (max (x t) (x s)),
      (r, z s) ∈ S := by
    have h₁ : ∀ᶠ s in 𝓝 t, f < x s :=
      hx.continuousAt.eventually (lt_mem_nhds hxf)
    have h₂ : ∀ᶠ s in 𝓝 t, z s < f :=
      hz.continuousAt.eventually (gt_mem_nhds hzf)
    filter_upwards [h₁, h₂] with s hs₁ hs₂
    intro r hr
    have hr₀ := (le_min (hbox t).1.1 (hbox s).1.1).trans hr.1
    have hrA := hr.2.trans (max_le (hbox t).1.2 (hbox s).1.2)
    exact ⟨⟨⟨hr₀, hrA⟩, (hbox s).2⟩, hs₂.le, (lt_min hxf hs₁).trans_le hr.1⟩
  exact lw_chain_partial (w := w f) hx hz ht hs (fun q hq => (hd q hq).1) hc
    ((hw.2 _ _ _ (hbox t).1 (hbox t).2 hzf.le hxf.le).2.1 hzf)

private theorem lw_product_deriv
    {B W : ℝ → ℝ} {t b a : ℝ}
    (hb : HasDerivAt B b t) (hc : ContinuousAt W t)
    (hd : B t ≠ 0 → HasDerivAt W a t) :
    HasDerivAt (fun s => B s * W s) (b * W t + B t * a) t := by
  by_cases h : B t = 0
  · rw [h, zero_mul, add_zero]
    apply hasDerivAt_iff_tendsto_slope.mpr
    have hw : Tendsto W (𝓝[≠] t) (𝓝 (W t)) :=
      hc.mono_left nhdsWithin_le_nhds
    refine ((hasDerivAt_iff_tendsto_slope.mp hb).mul hw).congr' ?_
    filter_upwards with s
    simp only [slope_def_field, h, zero_mul, sub_zero]
    ring
  · exact hb.mul (hd h)

private theorem lw_primitive {g : ℝ → ℝ} (hc : Continuous g) (t : ℝ) :
    HasDerivAt (fun s => ∫ r in (0 : ℝ)..s, g r) (g t) t := by
  apply intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
  · exact hc.stronglyMeasurableAtFilter volume (𝓝 t)
  · exact hc.continuousAt

private theorem lw_integrate_product
    {T c : ℝ} {B W y K : ℝ → ℝ} (E : Finset ℝ)
    (hT : 0 < T) (hy0 : y 0 = 0) (hyT : y T = 0)
    (hy : ∀ t, DifferentiableAt ℝ y t)
    (hB : Continuous B) (hW : Continuous W) (hK : Continuous K)
    (hwr : ∀ t, c = 2 * (B t * deriv y t - deriv B t * y t))
    (hd : ∀ t ∈ Ioo (0 : ℝ) T, t ∉ E →
      HasDerivAt (fun s => B s * W s) (K t - 3 * deriv B t * W t) t) :
    -(∫ t in (0 : ℝ)..T, K t * (y t) ^ 3) =
      3 / 2 * c * (∫ t in (0 : ℝ)..T, W t * (y t) ^ 2) := by
  let G : ℝ → ℝ := fun t => B t * W t * y t ^ 3
  let H : ℝ → ℝ := fun t =>
    (∫ r in (0 : ℝ)..t, K r * y r ^ 3) +
      3 / 2 * c * (∫ r in (0 : ℝ)..t, W r * y r ^ 2)
  have hyc : Continuous y := continuous_iff_continuousAt.mpr
    (fun t => (hy t).continuousAt)
  have hGc : Continuous G := (hB.mul hW).mul (hyc.pow 3)
  have hHd : ∀ t, HasDerivAt H
      (K t * y t ^ 3 + 3 / 2 * c * (W t * y t ^ 2)) t := by
    intro t
    exact (lw_primitive (hK.mul (hyc.pow 3)) t).add
      ((lw_primitive (hW.mul (hyc.pow 2)) t).const_mul (3 / 2 * c))
  have hHc : Continuous H := continuous_iff_continuousAt.mpr
    (fun t => (hHd t).continuousAt)
  have he : (G - H) 0 = (G - H) T := by
    apply lw_const_finite (hGc.sub hHc) E hT.le
    intro t ht hn
    have hp := (hd t ht hn).mul ((hy t).hasDerivAt.pow 3)
    simp only [Nat.cast_ofNat, Nat.reduceSub] at hp
    have hGd : HasDerivAt G
        (K t * y t ^ 3 + 3 / 2 * c * (W t * y t ^ 2)) t := by
      rw [show K t * y t ^ 3 + 3 / 2 * c * (W t * y t ^ 2) =
        (K t - 3 * deriv B t * W t) * y t ^ 3 +
          B t * W t * (3 * y t ^ 2 * deriv y t) by
            rw [hwr t]
            ring]
      exact hp
    have hh := hGd.sub (hHd t)
    rw [sub_self] at hh
    exact hh
  simp [G, H, hy0, hyT] at he
  linarith

private theorem lw_integral_positive
    {T s : ℝ} {g : ℝ → ℝ} (hc : Continuous g)
    (hnn : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ s * g t)
    (hp : ∃ t ∈ Ioo (0 : ℝ) T, 0 < s * g t) :
    0 < s * (∫ t in (0 : ℝ)..T, g t) := by
  let G : ℝ → ℝ := fun x => s * (∫ t in (0 : ℝ)..x, g t)
  have hd : ∀ x, HasDerivAt G (s * g x) x :=
    fun x => (lw_primitive hc x).const_mul s
  have hgc : Continuous G := continuous_iff_continuousAt.mpr
    (fun x => (hd x).continuousAt)
  have hm : MonotoneOn G (Icc (0 : ℝ) T) := by
    intro a ha b hb hab
    rcases hab.eq_or_lt with he | hlt
    · rw [he]
    have hdiff : DifferentiableOn ℝ G (Ioo a b) :=
      fun r _ => (hd r).differentiableAt.differentiableWithinAt
    obtain ⟨r, hr, he⟩ := exists_deriv_eq_slope G hlt hgc.continuousOn hdiff
    rw [(hd r).deriv] at he
    have hr' : r ∈ Icc (0 : ℝ) T :=
      ⟨ha.1.trans hr.1.le, hr.2.le.trans hb.2⟩
    have hh := mul_nonneg (hnn r hr') (sub_nonneg.mpr hlt.le)
    rw [(eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp he] at hh
    exact sub_nonneg.mp hh
  obtain ⟨t, ht, hpos⟩ := hp
  have hT := ht.1.trans ht.2
  have hzero : G 0 = 0 := by simp [G]
  change 0 < G T
  by_contra! h
  have he : G =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    have hr' : r ∈ Icc (0 : ℝ) T := ⟨hr.1.le, hr.2.le⟩
    have hl := hm ⟨le_rfl, hT.le⟩ hr' hr.1.le
    have hu := hm hr' ⟨hT.le, le_rfl⟩ hr.2.le
    exact le_antisymm (hu.trans h) (hzero ▸ hl)
  have he' := he.deriv_eq
  rw [(hd t).deriv, (hasDerivAt_const t (0 : ℝ)).deriv] at he'
  exact hpos.ne' he'

private theorem lw_multiplier_of_integral
    {D : LiouvilleSphereData} {p : LiouvilleSphere D}
    (sys : LiouvilleGeodesicSystem D p)
    (n : ℕ) (hn : 1 ≤ n)
    (W : ℝ → ℝ → ℝ)
    (hidentity : ∀ θ,
      (deriv (fun s => sys.y s θ) (sys.T n θ)) ^ 2 * deriv (sys.T n) θ =
        (3 / 2 : ℝ) * deriv (liouvilleF D sys) θ *
          ∫ t in (0 : ℝ)..sys.T n θ, W t θ * (sys.y t θ) ^ 2)
    (hc : Continuous (fun θ =>
      ∫ t in (0 : ℝ)..sys.T n θ, W t θ * (sys.y t θ) ^ 2))
    (hs : ∃ s : ℝ, ∀ θ,
      0 < s * (∫ t in (0 : ℝ)..sys.T n θ, W t θ * (sys.y t θ) ^ 2)) :
    ∃ M : ℝ → ℝ, Continuous M ∧ (∀ θ, M θ ≠ 0) ∧
      (∀ θ, deriv (sys.T n) θ = M θ * deriv (liouvilleF D sys) θ) ∧
      (∃ s : ℝ, ∀ θ, 0 < s * M θ) := by
  let J : ℝ → ℝ := fun θ => deriv (fun t => sys.y t θ) (sys.T n θ)
  let I : ℝ → ℝ := fun θ => ∫ t in (0 : ℝ)..sys.T n θ, W t θ * (sys.y t θ) ^ 2
  let M : ℝ → ℝ := fun θ => (3 / 2 : ℝ) * I θ / (J θ) ^ 2
  have hJ : Continuous J :=
    sys.hy_deriv_cont.comp ((sys.hT_cont n hn).prodMk continuous_id)
  have hJne : ∀ θ, J θ ≠ 0 :=
    fun θ => (sys.hT_nth n hn θ).2.2.1.2.2
  have hM : Continuous M :=
    (continuous_const.mul hc).div (hJ.pow 2) (fun θ => pow_ne_zero 2 (hJne θ))
  obtain ⟨s, hs⟩ := hs
  have hsgn : ∀ θ, 0 < s * M θ := by
    intro θ
    have hi : 0 < s * I θ := hs θ
    have hj : 0 < J θ ^ 2 := sq_pos_of_ne_zero (hJne θ)
    unfold M
    rw [← mul_div_assoc]
    apply div_pos _ hj
    nlinarith
  refine ⟨M, hM, ?_, ?_, s, hsgn⟩
  · intro θ h
    have := hsgn θ
    rw [h, mul_zero] at this
    exact lt_irrefl _ this
  · intro θ
    have he := hidentity θ
    change J θ ^ 2 * deriv (sys.T n) θ =
      3 / 2 * deriv (liouvilleF D sys) θ * I θ at he
    change deriv (sys.T n) θ =
      3 / 2 * I θ / (J θ) ^ 2 * deriv (liouvilleF D sys) θ
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff (pow_ne_zero 2 (hJne θ))).mpr
    linarith

private def lwPathWeight
    {D : LiouvilleSphereData} {p : LiouvilleSphere D}
    (sys : LiouvilleGeodesicSystem D p) (w : ℝ → ℝ → ℝ → ℝ)
    (t θ : ℝ) : ℝ :=
  w (liouvilleF D sys θ)
    (D.X (sys.u (max t 0) θ)) (D.Y (sys.v (max t 0) θ))

private theorem lw_path_continuous
    {D : LiouvilleSphereData} {p : LiouvilleSphere D}
    (sys : LiouvilleGeodesicSystem D p)
    (hKpos : HasPositiveCurvature D)
    {k : ℝ → ℝ → ℝ} {σ : ℝ} {w : ℝ → ℝ → ℝ → ℝ}
    (hw : lwBoxWeight (D.X (D.a / 2)) (-D.Y (D.b / 2)) σ k w) :
    Continuous (fun q : ℝ × ℝ => lwPathWeight sys w q.1 q.2) := by
  obtain ⟨_, _, hmax, _, _, hmin⟩ := pos_curv_XY_monotone D hKpos
  have ht : Continuous (fun q : ℝ × ℝ => (max q.1 0, q.2)) :=
    (continuous_fst.max continuous_const).prodMk continuous_snd
  have hc := ((lw_F_cont sys).comp continuous_snd).prodMk
    ((sys.hx_cont.comp ht).prodMk (sys.hz_cont.comp ht))
  apply continuousOn_univ.mp
  apply hw.1.comp hc.continuousOn
  intro q _
  obtain ⟨hl, hu⟩ := lw_bounds_nonnegative_time sys q.2 (max q.1 0) (le_max_right _ _)
  refine ⟨?_, hl, hu, hmax _, lw_X_nonneg D _, lw_Y_nonpos D _⟩
  change - -D.Y (D.b / 2) ≤ D.Y (sys.v (max q.1 0) q.2)
  rw [neg_neg]
  exact hmin _

private theorem lw_unit_mean {g : ℝ → ℝ} (hc : Continuous g) :
    ∃ t ∈ Ioo (0 : ℝ) 1, (∫ r in (0 : ℝ)..1, g r) = g t := by
  let G : ℝ → ℝ := fun x => ∫ r in (0 : ℝ)..x, g r
  have hd : ∀ x, HasDerivAt G (g x) x := lw_primitive hc
  have hG : Continuous G :=
    continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  have hD : DifferentiableOn ℝ G (Ioo (0 : ℝ) 1) :=
    fun x _ => (hd x).differentiableAt.differentiableWithinAt
  obtain ⟨t, ht, he⟩ :=
    exists_deriv_eq_slope G zero_lt_one hG.continuousOn hD
  rw [(hd t).deriv] at he
  exact ⟨t, ht, by simpa [G] using he.symm⟩

private theorem lw_unit_cont {α : Type*} [TopologicalSpace α]
    (g : α → ℝ → ℝ)
    (hg : Continuous (fun q : α × ℝ => g q.1 q.2)) :
    Continuous (fun a => ∫ t in (0 : ℝ)..1, g a t) := by
  let I := Icc (0 : ℝ) 1
  letI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have hslice : ∀ a, Continuous (g a) :=
    fun a => hg.comp (continuous_const.prodMk continuous_id)
  apply continuous_iff_continuousAt.mpr
  intro a
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let S : Set (α × I) := {q | ε ≤ |g q.1 q.2.val - g a q.2.val|}
  have h₁ : Continuous (fun q : α × I => g q.1 q.2.val) :=
    hg.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have h₂ : Continuous (fun q : α × I => g a q.2.val) :=
    (hslice a).comp (continuous_subtype_val.comp continuous_snd)
  have hS : IsClosed S := isClosed_le continuous_const (h₁.sub h₂).abs
  have hproj : IsClosedMap (Prod.fst : α × I → α) :=
    isClosedMap_fst_of_compactSpace
  have hclosed : IsClosed (Prod.fst '' S) := hproj _ hS
  have ha : a ∈ (Prod.fst '' S)ᶜ := by
    rintro ⟨⟨b, t⟩, hb, he⟩
    change b = a at he
    subst b
    change ε ≤ |g a t.val - g a t.val| at hb
    simp only [sub_self, abs_zero] at hb
    exact (not_lt_of_ge hb) hε
  filter_upwards [hclosed.isOpen_compl.mem_nhds ha] with b hb
  rw [Real.dist_eq, ← intervalIntegral.integral_sub
    ((hslice b).intervalIntegrable 0 1) ((hslice a).intervalIntegrable 0 1)]
  obtain ⟨t, ht, he⟩ := lw_unit_mean ((hslice b).sub (hslice a))
  change |(∫ r in (0 : ℝ)..1, (g b - g a) r)| < ε
  rw [he]
  apply lt_of_not_ge
  intro h
  exact hb ⟨(b, ⟨t, ht.1.le, ht.2.le⟩), h, rfl⟩

private theorem lw_unit_ftc {G r : ℝ → ℝ} (hr : Continuous r)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt G (r t) t) :
    (∫ t in (0 : ℝ)..1, r t) = G 1 - G 0 := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t ht
    apply hd
    simpa only [uIcc_of_le zero_le_one] using ht
  · exact hr.intervalIntegrable _ _

private theorem lw_line_ftc {G r : ℝ → ℝ} (hr : Continuous r)
    (hd : ∀ x, HasDerivAt G (r x) x) (a b : ℝ) :
    (b - a) * (∫ t in (0 : ℝ)..1, r (a + t * (b - a))) = G b - G a := by
  have hc : Continuous (fun t : ℝ => a + t * (b - a)) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have h : (∫ t in (0 : ℝ)..1, (b - a) * r (a + t * (b - a))) =
      G (a + 1 * (b - a)) - G (a + 0 * (b - a)) := by
    apply lw_unit_ftc (G := fun t => G (a + t * (b - a)))
      (continuous_const.mul (hr.comp hc))
    intro t _
    have ht := ((hasDerivAt_id' t).mul_const (b - a)).const_add a
    have hh := (hd (a + t * (b - a))).comp t ht
    change HasDerivAt (fun u => G (a + u * (b - a)))
      ((b - a) * r (a + t * (b - a))) t
    rw [mul_comm (b - a) (r (a + t * (b - a)))]
    simp only [one_mul, mul_one] at hh
    exact hh
  rw [intervalIntegral.integral_const_mul] at h
  simpa only [one_mul, zero_mul, add_zero, add_sub_cancel] using h

private theorem lw_variable_integral_cont {α : Type*} [TopologicalSpace α]
    (g : α → ℝ → ℝ)
    (hg : Continuous (fun q : α × ℝ => g q.1 q.2))
    {T : α → ℝ} (hT : Continuous T) :
    Continuous (fun a => ∫ t in (0 : ℝ)..T a, g a t) := by
  have hs : ∀ a, Continuous (g a) :=
    fun a => hg.comp (continuous_const.prodMk continuous_id)
  have hc : Continuous (fun a =>
      ∫ t in (0 : ℝ)..1, g a (t * T a)) := by
    apply lw_unit_cont (fun a t => g a (t * T a))
    exact hg.comp (continuous_fst.prodMk
      (continuous_snd.mul (hT.comp continuous_fst)))
  have he : (fun a => ∫ t in (0 : ℝ)..T a, g a t) =
      fun a => T a * (∫ t in (0 : ℝ)..1, g a (t * T a)) := by
    funext a
    have hh := lw_line_ftc (hs a) (lw_primitive (hs a)) 0 (T a)
    simpa using hh.symm
  rw [he]
  exact hT.mul hc

private theorem lw_path_integral_continuous
    {D : LiouvilleSphereData} {p : LiouvilleSphere D}
    (sys : LiouvilleGeodesicSystem D p)
    (n : ℕ) (hn : 1 ≤ n)
    {W : ℝ → ℝ → ℝ}
    (hW : Continuous (fun q : ℝ × ℝ => W q.1 q.2)) :
    Continuous (fun θ => ∫ t in (0 : ℝ)..sys.T n θ, W t θ * (sys.y t θ) ^ 2) := by
  let g : ℝ → ℝ → ℝ := fun θ t => W t θ * sys.y t θ ^ 2
  have hg : Continuous (Function.uncurry g) :=
    (hW.mul (sys.hy_cont.pow 2)).comp (continuous_snd.prodMk continuous_fst)
  exact lw_variable_integral_cont g hg (sys.hT_cont n hn)

private theorem lw_path_integral
    {D : LiouvilleSphereData} {p : LiouvilleSphere D}
    (sys : LiouvilleGeodesicSystem D p)
    (hKpos : HasPositiveCurvature D)
    {k : ℝ → ℝ → ℝ} {σ : ℝ} {w : ℝ → ℝ → ℝ → ℝ}
    (hk : ∀ u v : ℝ, ¬ IsBranchPoint D (liouvilleProj D (u, v)) →
      k (D.X u) (D.Y v) = liouvilleCurvRaw D u v)
    (hkdiff : ∀ x ∈ Icc (0 : ℝ) (D.X (D.a / 2)),
      ∀ z ∈ Icc (D.Y (D.b / 2)) (0 : ℝ),
        DifferentiableAt ℝ (fun r => k r z) x ∧
        DifferentiableAt ℝ (fun r => k x r) z)
    (hkx : ContinuousOn (fun q : ℝ × ℝ => deriv (fun r => k r q.2) q.1)
      (Icc (0 : ℝ) (D.X (D.a / 2)) ×ˢ Icc (D.Y (D.b / 2)) (0 : ℝ)))
    (hkz : ContinuousOn (fun q : ℝ × ℝ => deriv (fun r => k q.1 r) q.2)
      (Icc (0 : ℝ) (D.X (D.a / 2)) ×ˢ Icc (D.Y (D.b / 2)) (0 : ℝ)))
    (hw : lwBoxWeight (D.X (D.a / 2)) (-D.Y (D.b / 2)) σ k w)
    (n : ℕ) (hn : 1 ≤ n) :
    let W := lwPathWeight sys w
    (∀ θ, (deriv (fun s => sys.y s θ) (sys.T n θ)) ^ 2 * deriv (sys.T n) θ =
      (3 / 2 : ℝ) * deriv (liouvilleF D sys) θ *
        ∫ t in (0 : ℝ)..sys.T n θ, W t θ * (sys.y t θ) ^ 2) ∧
    Continuous (fun θ => ∫ t in (0 : ℝ)..sys.T n θ, W t θ * (sys.y t θ) ^ 2) ∧
    (∀ θ, 0 < (-σ) * (∫ t in (0 : ℝ)..sys.T n θ, W t θ * (sys.y t θ) ^ 2)) := by
  classical
  let W := lwPathWeight sys w
  let A := D.X (D.a / 2)
  let C := -D.Y (D.b / 2)
  obtain ⟨_, _, hmax, _, _, hmin⟩ := pos_curv_XY_monotone D hKpos
  have hmin' : ∀ v, -C ≤ D.Y v := by
    intro v
    simpa only [C, neg_neg] using hmin v
  have hkx' : ContinuousOn (fun q : ℝ × ℝ => deriv (fun r => k r q.2) q.1)
      (Icc (0 : ℝ) A ×ˢ Icc (-C) (0 : ℝ)) := by
    simpa only [A, C, neg_neg] using hkx
  have hW : Continuous (fun q : ℝ × ℝ => W q.1 q.2) :=
    lw_path_continuous sys hKpos hw
  have hWt : ∀ θ, Continuous (fun t => W t θ) :=
    fun θ => hW.comp (continuous_id.prodMk continuous_const)
  have hval : ∀ t θ, 0 ≤ t →
      W t θ = w (liouvilleF D sys θ) (D.X (sys.u t θ)) (D.Y (sys.v t θ)) := by
    intro t θ ht
    simp only [W, lwPathWeight, max_eq_left ht]
  refine ⟨?_, lw_path_integral_continuous sys n hn hW, ?_⟩
  · intro θ
    let x : ℝ → ℝ := fun t => D.X (sys.u t θ)
    let z : ℝ → ℝ := fun t => D.Y (sys.v t θ)
    let f := liouvilleF D sys θ
    let B : ℝ → ℝ := fun t => sys.B t θ
    have hbox : ∀ s, x s ∈ Icc (0 : ℝ) A ∧ z s ∈ Icc (-C) (0 : ℝ) :=
      fun s => ⟨⟨lw_X_nonneg D _, hmax _⟩, ⟨hmin' _, lw_Y_nonpos D _⟩⟩
    have hT := sys.hT_nth n hn θ
    obtain ⟨E, hE⟩ := sys.hfin_hits θ (sys.T n θ) hT.2.1
    have hBc : Continuous B := continuous_iff_continuousAt.mpr
      (fun t => (sys.hB_diff_t t θ).continuousAt)
    rw [lw_angle sys n hn θ]
    refine lw_integrate_product (B := B) (W := fun t => W t θ)
      (y := fun t => sys.y t θ) (K := fun t => sys.KN t θ)
      E hT.2.1 (sys.hy_zero θ) hT.2.2.1.1
      (fun t => sys.hy_diff_t t θ) hBc (hWt θ) (sys.hKN_cont_t θ)
      (fun t => lw_wronskian sys t θ) ?_
    intro t ht hnE
    have hb : ¬ IsBranchPoint D (sys.γ t θ) :=
      fun h => hnE (hE t ⟨ht.1.le, ht.2.le⟩ (Or.inl h))
    have hx : HasDerivAt x
        (deriv D.X (sys.u t θ) * (sys.pu t θ / (x t - z t))) t :=
      (D.hX_anal _ (mem_univ (sys.u t θ))).differentiableAt.hasDerivAt.comp t
        (sys.hu_deriv t θ hb)
    have hz : HasDerivAt z
        (deriv D.Y (sys.v t θ) * (sys.pv t θ / (x t - z t))) t :=
      (D.hY_anal _ (mem_univ (sys.v t θ))).differentiableAt.hasDerivAt.comp t
        (sys.hv_deriv t θ hb)
    let a :=
      deriv (fun r => w f r (z t)) (x t) *
        (deriv D.X (sys.u t θ) * (sys.pu t θ / (x t - z t))) +
      deriv (fun r => w f (x t) r) (z t) *
        (deriv D.Y (sys.v t θ) * (sys.pv t θ / (x t - z t)))
    have hd : B t ≠ 0 → HasDerivAt (fun s => W s θ) a t := by
      intro hne
      have hpu : sys.pu t θ ≠ 0 := by
        intro he
        apply hne
        change sys.B t θ = 0
        rw [sys.hB_def t θ hb, he, zero_mul]
      have hpv : sys.pv t θ ≠ 0 := by
        intro he
        apply hne
        change sys.B t θ = 0
        rw [sys.hB_def t θ hb, he, mul_zero]
      have hf : x t - sys.pu t θ ^ 2 = f :=
        lw_F_nonnegative_time sys θ t ht.1.le
      have hs : sys.pu t θ ^ 2 + sys.pv t θ ^ 2 = x t - z t :=
        sys.hspeed t θ hb
      have hxf : f < x t := by linarith [sq_pos_of_ne_zero hpu]
      have hzf : z t < f := by linarith [sq_pos_of_ne_zero hpv]
      have hraw : HasDerivAt (fun s => w f (x s) (z s)) a t :=
        lw_chain_weight hw hkx' hx hz hbox hxf hzf
      apply hraw.congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds ht.1] with s hs'
      exact hval s θ hs'.le
    have hprod : HasDerivAt (fun s => B s * W s θ)
        (deriv B t * W t θ + B t * a) t :=
      lw_product_deriv (sys.hB_diff_t t θ).hasDerivAt
        (hWt θ).continuousAt hd
    obtain ⟨hk₁, hk₂⟩ := hkdiff (x t) (hbox t).1 (z t)
      ⟨hmin _, lw_Y_nonpos D _⟩
    have he : B t * a + 4 * deriv B t * W t θ = sys.KN t θ := by
      rw [hval t θ ht.1.le]
      exact lw_weight_equation sys hw hk t θ ht.1.le hb
        (hmax _) (hmin' _) hk₁ hk₂
    rw [show sys.KN t θ - 3 * deriv B t * W t θ =
      deriv B t * W t θ + B t * a by linarith only [he]]
    exact hprod
  · intro θ
    have hT := sys.hT_nth n hn θ
    obtain ⟨E, hE⟩ := sys.hfin_hits θ (sys.T n θ) hT.2.1
    have hyc : Continuous (fun t => sys.y t θ) :=
      sys.hy_cont.comp (continuous_id.prodMk continuous_const)
    refine lw_integral_positive ((hWt θ).mul (hyc.pow 2)) ?_ ?_
    · intro t ht
      obtain ⟨hl, hu⟩ := lw_bounds_nonnegative_time sys θ t ht.1
      change 0 ≤ -σ * (W t θ * sys.y t θ ^ 2)
      rw [← mul_assoc, hval t θ ht.1]
      have hh := hw.2 _ _ _ ⟨lw_X_nonneg D _, hmax _⟩
        ⟨hmin' _, lw_Y_nonpos D _⟩ hl hu
      exact mul_nonneg hh.2.2.2.2.1 (sq_nonneg _)
    · let Z := {t ∈ Ioo (0 : ℝ) (sys.T n θ) | sys.y t θ = 0}
      have hZ : Z.Finite := hT.2.2.2.2.1
      have hex : ∃ t ∈ Ioo (0 : ℝ) (sys.T n θ), t ∉ (E : Set ℝ) ∪ Z := by
        by_contra! h
        exact (Set.Ioo_infinite hT.2.1)
          ((E.finite_toSet.union hZ).subset (fun t ht => h t ht))
      obtain ⟨t, ht, hne⟩ := hex
      have hnE : t ∉ E := fun h => hne (Or.inl h)
      have hny : sys.y t θ ≠ 0 := fun h => hne (Or.inr ⟨ht, h⟩)
      have hcorn :
          ¬ ((D.X (sys.u t θ), D.Y (sys.v t θ)) = (D.X (D.a / 2), 0) ∨
            (D.X (sys.u t θ), D.Y (sys.v t θ)) = (0, D.Y (D.b / 2))) := by
        intro h
        exact hnE (hE t ⟨ht.1.le, ht.2.le⟩
          (Or.inr (lw_corner_grid D hKpos _ _ h)))
      have hn₁ : (D.X (sys.u t θ), D.Y (sys.v t θ)) ≠ (D.X (D.a / 2), 0) :=
        fun h => hcorn (Or.inl h)
      have hn₂ : (D.X (sys.u t θ), D.Y (sys.v t θ)) ≠ (0, -C) := by
        intro h
        apply hcorn
        right
        simpa only [C, neg_neg] using h
      obtain ⟨hl, hu⟩ := lw_bounds_nonnegative_time sys θ t ht.1.le
      refine ⟨t, ht, ?_⟩
      change 0 < -σ * (W t θ * sys.y t θ ^ 2)
      rw [← mul_assoc, hval t θ ht.1.le]
      have hh := hw.2 _ _ _ ⟨lw_X_nonneg D _, hmax _⟩
        ⟨hmin' _, lw_Y_nonpos D _⟩ hl hu
      exact mul_pos (hh.2.2.2.2.2 hn₁ hn₂) (sq_pos_of_ne_zero hny)

private def lwW (P : ℝ → ℝ → ℝ) (f x z : ℝ) : ℝ :=
  -(∫ t in (0 : ℝ)..1, t * P (f + t * (x - f)) z)

private theorem lw_W_cont {P : ℝ → ℝ → ℝ}
    (hP : Continuous (fun q : ℝ × ℝ => P q.1 q.2)) :
    Continuous (fun q : ℝ × ℝ × ℝ => lwW P q.1 q.2.1 q.2.2) := by
  unfold lwW
  apply Continuous.neg
  apply lw_unit_cont (fun (q : ℝ × ℝ × ℝ) t =>
    t * P (q.1 + t * (q.2.1 - q.1)) q.2.2)
  apply Continuous.mul continuous_snd
  have hc : Continuous (fun q : (ℝ × ℝ × ℝ) × ℝ =>
      (q.1.1 + q.2 * (q.1.2.1 - q.1.1), q.1.2.2)) := by
    fun_prop
  exact hP.comp hc

private theorem lw_W_primary {P : ℝ → ℝ → ℝ}
    (hP : Continuous (fun q : ℝ × ℝ => P q.1 q.2))
    (f x z : ℝ) :
    (x ≠ f → DifferentiableAt ℝ (fun r => lwW P f r z) x) ∧
    (f - x) * deriv (fun r => lwW P f r z) x - 2 * lwW P f x z = P x z := by
  by_cases h : x = f
  · subst x
    refine ⟨fun hn => (hn rfl).elim, ?_⟩
    have he : (∫ t in (0 : ℝ)..1, t * P f z) =
        1 ^ 2 * P f z / 2 - 0 ^ 2 * P f z / 2 := by
      apply lw_unit_ftc (G := fun t => t ^ 2 * P f z / 2)
        (continuous_id.mul continuous_const)
      intro t _
      convert (((hasDerivAt_id' t).pow 2).mul_const (P f z)).div_const 2 using 1
      <;> norm_num <;> ring
    simp only [lwW, sub_self, mul_zero, add_zero, zero_mul, he]
    ring
  let g : ℝ → ℝ := fun r => (r - f) * P r z
  let G : ℝ → ℝ := fun b => ∫ r in (0 : ℝ)..b, g r
  have hg : Continuous g :=
    (continuous_id.sub continuous_const).mul
      (hP.comp (continuous_id.prodMk continuous_const))
  have hG : ∀ b, HasDerivAt G (g b) b := lw_primitive hg
  have he : ∀ b, (b - f) ^ 2 * lwW P f b z = G f - G b := by
    intro b
    have hl := lw_line_ftc hg hG f b
    rw [show G f - G b = -(G b - G f) by ring, ← hl]
    unfold lwW
    rw [mul_neg, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    apply congrArg Neg.neg
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [g]
    ring
  have hn : x - f ≠ 0 := sub_ne_zero.mpr h
  have heq : (fun r => lwW P f r z) =ᶠ[𝓝 x]
      (fun r => (G f - G r) / (r - f) ^ 2) := by
    filter_upwards [isOpen_ne.mem_nhds h] with r hr
    apply (eq_div_iff (pow_ne_zero 2 (sub_ne_zero.mpr hr))).mpr
    rw [mul_comm]
    exact he r
  have hd := (((hasDerivAt_const x (G f)).sub (hG x)).div
    (((hasDerivAt_id' x).sub_const f).pow 2) (pow_ne_zero 2 hn)).congr_of_eventuallyEq heq
  refine ⟨fun _ => hd.differentiableAt, ?_⟩
  rw [hd.deriv]
  simp only [Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub,
    pow_one, mul_one]
  rw [← he x]
  unfold g
  field_simp
  <;> ring

private theorem lw_param_deriv {P R : ℝ → ℝ → ℝ}
    (hP : Continuous (fun q : ℝ × ℝ => P q.1 q.2))
    (hR : Continuous (fun q : ℝ × ℝ => R q.1 q.2))
    (hd : ∀ t z, HasDerivAt (P t) (R t z) z) (z : ℝ) :
    HasDerivAt (fun b => ∫ t in (0 : ℝ)..1, P t b)
      (∫ t in (0 : ℝ)..1, R t z) z := by
  let S : ℝ → ℝ → ℝ := fun b t =>
    ∫ u in (0 : ℝ)..1, R t (z + u * (b - z))
  have hS : Continuous (fun q : ℝ × ℝ => S q.1 q.2) := by
    apply lw_unit_cont (fun (q : ℝ × ℝ) u => R q.2 (z + u * (q.1 - z)))
    have hc : Continuous (fun q : (ℝ × ℝ) × ℝ =>
        (q.1.2, z + q.2 * (q.1.1 - z))) := by
      fun_prop
    exact hR.comp hc
  have hI := lw_unit_cont S hS
  have hs : ∀ b t, (b - z) * S b t = P t b - P t z := by
    intro b t
    have hc : Continuous (R t) :=
      hR.comp (continuous_const.prodMk continuous_id)
    exact lw_line_ftc hc (hd t) z b
  have hslice : ∀ b, Continuous (fun t => P t b) :=
    fun b => hP.comp (continuous_id.prodMk continuous_const)
  have he : ∀ b, (b - z) * (∫ t in (0 : ℝ)..1, S b t) =
      (∫ t in (0 : ℝ)..1, P t b) - (∫ t in (0 : ℝ)..1, P t z) := by
    intro b
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub
        ((hslice b).intervalIntegrable _ _) ((hslice z).intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro t _
    exact hs b t
  have hzero : (∫ t in (0 : ℝ)..1, S z t) =
      (∫ t in (0 : ℝ)..1, R t z) := by
    simp [S, intervalIntegral.integral_const]
  apply hasDerivAt_iff_tendsto_slope.mpr
  rw [← hzero]
  have ht : Tendsto (fun b => ∫ t in (0 : ℝ)..1, S b t)
      (𝓝[≠] z) (𝓝 (∫ t in (0 : ℝ)..1, S z t)) :=
    hI.continuousAt.mono_left nhdsWithin_le_nhds
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  have hn : b - z ≠ 0 := sub_ne_zero.mpr hb
  simp only [slope_def_field]
  apply (eq_div_iff hn).mpr
  rw [mul_comm]
  exact he b

private theorem lw_W_cross {P Q R : ℝ → ℝ → ℝ}
    (hP : Continuous (fun q : ℝ × ℝ => P q.1 q.2))
    (hR : Continuous (fun q : ℝ × ℝ => R q.1 q.2))
    (hdP : ∀ x z, HasDerivAt (P x) (R x z) z)
    (hdQ : ∀ z x, HasDerivAt (Q z) (R x z) x)
    (f x z : ℝ)
    (hepd : ∀ t ∈ Icc (0 : ℝ) 1,
      (f + t * (x - f) - z) * R (f + t * (x - f)) z =
        2 * (P (f + t * (x - f)) z - Q z (f + t * (x - f)))) :
    DifferentiableAt ℝ (fun r => lwW P f x r) z ∧
    (f - z) * deriv (fun r => lwW P f x r) z - 2 * lwW P f x z = Q z x := by
  let ξ : ℝ → ℝ := fun t => f + t * (x - f)
  let U : ℝ → ℝ → ℝ := fun t b => t * P (ξ t) b
  let V : ℝ → ℝ → ℝ := fun t b => t * R (ξ t) b
  have hξ : Continuous ξ :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hU : Continuous (fun q : ℝ × ℝ => U q.1 q.2) :=
    continuous_fst.mul (hP.comp ((hξ.comp continuous_fst).prodMk continuous_snd))
  have hV : Continuous (fun q : ℝ × ℝ => V q.1 q.2) :=
    continuous_fst.mul (hR.comp ((hξ.comp continuous_fst).prodMk continuous_snd))
  have hd : HasDerivAt (fun b => lwW P f x b)
      (-(∫ t in (0 : ℝ)..1, V t z)) z :=
    (lw_param_deriv (P := U) (R := V) hU hV
      (fun t b => (hdP (ξ t) b).const_mul t) z).neg
  have hu : Continuous (fun t => U t z) :=
    hU.comp (continuous_id.prodMk continuous_const)
  have hv : Continuous (fun t => V t z) :=
    hV.comp (continuous_id.prodMk continuous_const)
  have hi : (∫ t in (0 : ℝ)..1, (2 * U t z - (f - z) * V t z)) =
      1 ^ 2 * Q z (ξ 1) - 0 ^ 2 * Q z (ξ 0) := by
    apply lw_unit_ftc (G := fun t => t ^ 2 * Q z (ξ t))
      ((continuous_const.mul hu).sub (continuous_const.mul hv))
    intro t ht
    have dξ : HasDerivAt ξ (x - f) t := by
      simpa only [one_mul] using
        (((hasDerivAt_id' t).mul_const (x - f)).const_add f)
    have hh := ((hasDerivAt_id' t).pow 2).mul ((hdQ z (ξ t)).comp t dξ)
    have he : 2 * U t z - (f - z) * V t z =
        2 * t * Q z (ξ t) + t ^ 2 * (R (ξ t) z * (x - f)) := by
      unfold U V ξ
      linarith only [congrArg (fun a : ℝ => t * a) (hepd t ht)]
    change HasDerivAt (fun r => r ^ 2 * Q z (ξ r))
      (2 * U t z - (f - z) * V t z) t
    rw [he]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at hh
    exact hh
  have hui : IntervalIntegrable (fun t => 2 * U t z) volume 0 1 :=
    (continuous_const.mul hu).intervalIntegrable _ _
  have hvi : IntervalIntegrable (fun t => (f - z) * V t z) volume 0 1 :=
    (continuous_const.mul hv).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hui hvi,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hi
  have hξ1 : ξ 1 = x := by unfold ξ; ring
  rw [hξ1] at hi
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.deriv]
  change (f - z) * (-(∫ t in (0 : ℝ)..1, V t z)) -
    2 * (-(∫ t in (0 : ℝ)..1, U t z)) = Q z x
  linarith only [hi]

private theorem lw_segment {a b f x t : ℝ}
    (hf : f ∈ Icc a b) (hx : x ∈ Icc a b) (ht : t ∈ Icc (0 : ℝ) 1) :
    f + t * (x - f) ∈ Icc a b := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hf.1),
      mul_nonneg ht.1 (sub_nonneg.mpr hx.1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hf.2),
      mul_nonneg ht.1 (sub_nonneg.mpr hx.2)]

private theorem lw_W_sign {P : ℝ → ℝ → ℝ}
    (hP : Continuous (fun q : ℝ × ℝ => P q.1 q.2))
    (σ f x z : ℝ)
    (hnn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ σ * P (f + t * (x - f)) z) :
    0 ≤ (-σ) * lwW P f x z ∧
    (0 < σ * P x z → 0 < (-σ) * lwW P f x z) := by
  let g : ℝ → ℝ := fun t => t * P (f + t * (x - f)) z
  have hg : Continuous g := by
    apply Continuous.mul continuous_id
    have hc : Continuous (fun t : ℝ => (f + t * (x - f), z)) := by
      fun_prop
    exact hP.comp hc
  have hnon : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ σ * g t := by
    intro t ht
    unfold g
    rw [mul_left_comm]
    exact mul_nonneg ht.1 (hnn t ht)
  have he : (-σ) * lwW P f x z = σ * (∫ t in (0 : ℝ)..1, g t) := by
    unfold lwW g
    ring
  rw [he]
  constructor
  · obtain ⟨t, ht, h⟩ := lw_unit_mean hg
    rw [h]
    exact hnon t ⟨ht.1.le, ht.2.le⟩
  · intro hp
    have h1 : 0 < σ * g 1 := by
      unfold g
      rw [one_mul, one_mul, show f + (x - f) = x by ring]
      exact hp
    have hn : ∀ᶠ t in 𝓝 (1 : ℝ), 0 < σ * g t :=
      (continuous_const.mul hg).continuousAt.eventually (lt_mem_nhds h1)
    obtain ⟨a, b, hab, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
    obtain ⟨t, ht, ht'⟩ := exists_between (max_lt zero_lt_one hab.1)
    exact lw_integral_positive hg hnon
      ⟨t, ⟨(le_max_left _ _).trans_lt ht, ht'⟩,
        hs ⟨(le_max_right _ _).trans_lt ht, ht'.trans hab.2⟩⟩

private theorem lw_W_agree {P Q R : ℝ → ℝ → ℝ} {A C : ℝ}
    (hP : Continuous (fun q : ℝ × ℝ => P q.1 q.2))
    (hQ : Continuous (fun q : ℝ × ℝ => Q q.1 q.2))
    (hR : Continuous (fun q : ℝ × ℝ => R q.1 q.2))
    (hdP : ∀ x z, HasDerivAt (P x) (R x z) z)
    (hdQ : ∀ z x, HasDerivAt (Q z) (R x z) x)
    (hepd : ∀ x ∈ Icc (0 : ℝ) A, ∀ z ∈ Icc (-C) (0 : ℝ),
      (x - z) * R x z = 2 * (P x z - Q z x))
    (x z : ℝ) (hx : x ∈ Icc (0 : ℝ) A) (hz : z ∈ Icc (-C) (0 : ℝ)) :
    lwW P 0 x z = lwW Q 0 z x := by
  let U : ℝ → ℝ := fun r => lwW P 0 r z
  let V : ℝ → ℝ := fun r => lwW Q 0 z r
  have hu : Continuous U :=
    (lw_W_cont hP).comp (continuous_const.prodMk
      (continuous_id.prodMk continuous_const))
  have hv : Continuous V :=
    (lw_W_cont hQ).comp (continuous_const.prodMk
      (continuous_const.prodMk continuous_id))
  have hR' : Continuous (fun q : ℝ × ℝ => R q.2 q.1) :=
    hR.comp (continuous_snd.prodMk continuous_fst)
  have hcross : ∀ r ∈ Icc (0 : ℝ) A,
      DifferentiableAt ℝ V r ∧
      (0 - r) * deriv V r - 2 * V r = P r z := by
    intro r hr
    refine lw_W_cross (R := fun a b => R b a)
      hQ hR' hdQ hdP 0 z r ?_
    intro t ht
    have hz' := lw_segment (f := 0) (x := z) ⟨hz.1.trans hz.2, le_rfl⟩ hz ht
    linarith only [hepd r hr _ hz']
  have hmain : ∀ r, (r ≠ 0 → DifferentiableAt ℝ U r) ∧
      (0 - r) * deriv U r - 2 * U r = P r z :=
    fun r => lw_W_primary hP 0 r z
  rcases hx.1.eq_or_lt with h | h
  · have hh := (hcross x hx).2
    have hh' := (hmain x).2
    rw [h, sub_self, zero_mul] at hh hh'
    change U x = V x
    linarith
  let G : ℝ → ℝ := fun r => r ^ 2 * (U r - V r)
  have hg : Continuous G := (continuous_id.pow 2).mul (hu.sub hv)
  have he : G 0 = G x := by
    apply lw_const_interval hx.1 hg
    intro r hr
    have hr' : r ∈ Icc (0 : ℝ) A := ⟨hr.1.le, hr.2.le.trans hx.2⟩
    obtain ⟨hdu, hpu⟩ := hmain r
    obtain ⟨hdv, hpv⟩ := hcross r hr'
    have hd := ((hasDerivAt_id' r).pow 2).mul
      (((hdu hr.1.ne').hasDerivAt).sub hdv.hasDerivAt)
    have hp : r * (deriv U r - deriv V r) + 2 * (U r - V r) = 0 := by
      linarith only [hpu, hpv]
    convert hd using 1
    norm_num
    linarith only [congrArg (fun a : ℝ => r * a) hp]
  have hh : x ^ 2 * (U x - V x) = 0 := by
    simpa [G] using he.symm
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (pow_ne_zero 2 h.ne'))

private theorem lw_extend_field {a b c d : ℝ}
    (hab : a ≤ b) (hzero : (0 : ℝ) ∈ Icc c d)
    {p R : ℝ → ℝ → ℝ}
    (hp : ContinuousOn (fun q : ℝ × ℝ => p q.1 q.2) (Icc a b ×ˢ Icc c d))
    (hR : Continuous (fun q : ℝ × ℝ => R q.1 q.2))
    (hd : ∀ x ∈ Icc a b, ∀ z ∈ Icc c d, HasDerivAt (p x) (R x z) z) :
    ∃ P : ℝ → ℝ → ℝ,
      Continuous (fun q : ℝ × ℝ => P q.1 q.2) ∧
      (∀ x z, HasDerivAt (P x) (R x z) z) ∧
      (∀ x ∈ Icc a b, ∀ z ∈ Icc c d, P x z = p x z) := by
  let l : ℝ → ℝ := fun x => max a (min b x)
  have hl : Continuous l := continuous_const.max (continuous_const.min continuous_id)
  have hlmem : ∀ x, l x ∈ Icc a b :=
    fun x => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hbase : Continuous (fun x => p (l x) 0) := by
    apply continuousOn_univ.mp
    exact hp.comp (hl.prodMk continuous_const).continuousOn
      (fun x _ => ⟨hlmem x, hzero⟩)
  let P : ℝ → ℝ → ℝ := fun x z => p (l x) 0 + ∫ r in (0 : ℝ)..z, R x r
  have hslice : ∀ x, Continuous (R x) :=
    fun x => hR.comp (continuous_const.prodMk continuous_id)
  refine ⟨P, ?_, ?_, ?_⟩
  · have hi : Continuous (fun q : ℝ × ℝ => ∫ r in (0 : ℝ)..q.2, R q.1 r) :=
      lw_variable_integral_cont (fun (q : ℝ × ℝ) r => R q.1 r)
        (hR.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
        continuous_snd
    exact (hbase.comp continuous_fst).add hi
  · intro x z
    exact (lw_primitive (hslice x) z).const_add (p (l x) 0)
  · intro x hx z hz
    have hi : (∫ r in (0 : ℝ)..z, R x r) = p x z - p x 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro r hr
        apply hd x hx
        change r ∈ Icc (min 0 z) (max 0 z) at hr
        exact ⟨(le_min hzero.1 hz.1).trans hr.1,
          hr.2.trans (max_le hzero.2 hz.2)⟩
      · exact (hslice x).intervalIntegrable _ _
    have hlx : l x = x := by
      unfold l
      rw [min_eq_right hx.2, max_eq_right hx.1]
    unfold P
    rw [hlx, hi]
    ring

private theorem lw_box_from_fields
    {A C σ : ℝ} {k P Q R : ℝ → ℝ → ℝ}
    (hP : Continuous (fun q : ℝ × ℝ => P q.1 q.2))
    (hQ : Continuous (fun q : ℝ × ℝ => Q q.1 q.2))
    (hR : Continuous (fun q : ℝ × ℝ => R q.1 q.2))
    (hdP : ∀ x z, HasDerivAt (P x) (R x z) z)
    (hdQ : ∀ z x, HasDerivAt (Q z) (R x z) x)
    (hp : ∀ x ∈ Icc (0 : ℝ) A, ∀ z ∈ Icc (-C) (0 : ℝ),
      P x z = deriv (fun r => k r z) x)
    (hq : ∀ x ∈ Icc (0 : ℝ) A, ∀ z ∈ Icc (-C) (0 : ℝ),
      Q z x = deriv (fun r => k x r) z)
    (hepd : ∀ x ∈ Icc (0 : ℝ) A, ∀ z ∈ Icc (-C) (0 : ℝ),
      (x - z) * R x z = 2 * (P x z - Q z x))
    (hnn : ∀ x ∈ Icc (0 : ℝ) A, ∀ z ∈ Icc (-C) (0 : ℝ),
      0 ≤ σ * P x z ∧ 0 ≤ σ * Q z x)
    (hpos : ∀ x ∈ Icc (0 : ℝ) A, ∀ z ∈ Icc (-C) (0 : ℝ),
      (x, z) ≠ (A, 0) → (x, z) ≠ (0, -C) →
      0 < σ * P x z ∧ 0 < σ * Q z x) :
    ∃ w, lwBoxWeight A C σ k w := by
  let w : ℝ → ℝ → ℝ → ℝ :=
    fun f x z => if 0 ≤ f then lwW P f x z else lwW Q f z x
  let S : Set (ℝ × ℝ × ℝ) :=
    {q | -C ≤ q.2.2 ∧ q.2.2 ≤ q.1 ∧ q.1 ≤ q.2.1 ∧ q.2.1 ≤ A ∧
      0 ≤ q.2.1 ∧ q.2.2 ≤ 0}
  have hR' : Continuous (fun q : ℝ × ℝ => R q.2 q.1) :=
    hR.comp (continuous_snd.prodMk continuous_fst)
  refine ⟨w, ?_, ?_⟩
  · change ContinuousOn (fun q : ℝ × ℝ × ℝ => w q.1 q.2.1 q.2.2) S
    apply continuousOn_iff_continuous_restrict.mpr
    have hu : Continuous (fun q : S => lwW P q.val.1 q.val.2.1 q.val.2.2) :=
      (lw_W_cont hP).comp continuous_subtype_val
    have hv : Continuous (fun q : S => lwW Q q.val.1 q.val.2.2 q.val.2.1) := by
      have hc : Continuous (fun q : S =>
          (q.val.1, q.val.2.2, q.val.2.1)) := by
        fun_prop
      exact (lw_W_cont hQ).comp hc
    have hf : Continuous (fun q : S => q.val.1) :=
      continuous_fst.comp continuous_subtype_val
    change Continuous (fun q : S =>
      if 0 ≤ q.val.1 then lwW P q.val.1 q.val.2.1 q.val.2.2
      else lwW Q q.val.1 q.val.2.2 q.val.2.1)
    refine Continuous.if_le hu hv
      (show Continuous (fun _ : S => (0 : ℝ)) from continuous_const) hf ?_
    intro q he
    have hq := q.property
    have hzero : q.val.1 = 0 := he.symm
    rw [hzero]
    exact lw_W_agree hP hQ hR hdP hdQ hepd _ _
      ⟨hq.2.2.2.2.1, hq.2.2.2.1⟩ ⟨hq.1, hq.2.2.2.2.2⟩
  · intro f x z hx hz hzf hfx
    by_cases hf : 0 ≤ f
    · have hf' : f ∈ Icc (0 : ℝ) A := ⟨hf, hfx.trans hx.2⟩
      have hs : ∀ t ∈ Icc (0 : ℝ) 1, f + t * (x - f) ∈ Icc (0 : ℝ) A :=
        fun t ht => lw_segment hf' hx ht
      obtain ⟨h₁, h₂⟩ := lw_W_primary hP f x z
      obtain ⟨h₃, h₄⟩ := lw_W_cross hP hR hdP hdQ f x z
        (fun t ht => hepd _ (hs t ht) z hz)
      obtain ⟨h₅, h₆⟩ := lw_W_sign hP σ f x z
        (fun t ht => (hnn _ (hs t ht) z hz).1)
      simp only [w, if_pos hf]
      exact ⟨fun h => h₁ h.ne', fun _ => h₃,
        h₂.trans (hp x hx z hz), h₄.trans (hq x hx z hz), h₅,
        fun a b => h₆ (hpos x hx z hz a b).1⟩
    · have hf' : f ∈ Icc (-C) (0 : ℝ) :=
        ⟨hz.1.trans hzf, le_of_not_ge hf⟩
      have hs : ∀ t ∈ Icc (0 : ℝ) 1, f + t * (z - f) ∈ Icc (-C) (0 : ℝ) :=
        fun t ht => lw_segment hf' hz ht
      obtain ⟨h₁, h₂⟩ := lw_W_primary hQ f z x
      obtain ⟨h₃, h₄⟩ := lw_W_cross (R := fun a b => R b a)
        hQ hR' hdQ hdP f z x (by
          intro t ht
          linarith only [hepd x hx _ (hs t ht)])
      obtain ⟨h₅, h₆⟩ := lw_W_sign hQ σ f z x
        (fun t ht => (hnn x hx _ (hs t ht)).2)
      simp only [w, if_neg hf]
      exact ⟨fun _ => h₃, fun h => h₁ h.ne,
        h₄.trans (hp x hx z hz), h₂.trans (hq x hx z hz), h₅,
        fun a b => h₆ (hpos x hx z hz a b).2⟩

private theorem lw_restricted_weight
    {A C σ : ℝ} (hA : 0 < A) (hC : 0 < C)
    {k : ℝ → ℝ → ℝ}
    (hd : ∀ x ∈ Icc (0 : ℝ) A, ∀ z ∈ Icc (-C) (0 : ℝ),
      DifferentiableAt ℝ (fun r => deriv (fun u => k u r) x) z ∧
      DifferentiableAt ℝ (fun r => deriv (fun u => k r u) z) x ∧
      (x - z) * deriv (fun r => deriv (fun u => k u r) x) z =
        2 * (deriv (fun u => k u z) x - deriv (fun u => k x u) z) ∧
      deriv (fun r => deriv (fun u => k u r) x) z =
        deriv (fun r => deriv (fun u => k r u) z) x)
    (hx : ContinuousOn (fun q : ℝ × ℝ => deriv (fun r => k r q.2) q.1)
      (Icc (0 : ℝ) A ×ˢ Icc (-C) (0 : ℝ)))
    (hz : ContinuousOn (fun q : ℝ × ℝ => deriv (fun r => k q.1 r) q.2)
      (Icc (0 : ℝ) A ×ˢ Icc (-C) (0 : ℝ)))
    (hm : ContinuousOn (fun q : ℝ × ℝ =>
      deriv (fun r => deriv (fun u => k u r) q.1) q.2)
      (Icc (0 : ℝ) A ×ˢ Icc (-C) (0 : ℝ)))
    (hnn : ∀ x ∈ Icc (0 : ℝ) A, ∀ z ∈ Icc (-C) (0 : ℝ),
      0 ≤ σ * deriv (fun r => k r z) x ∧ 0 ≤ σ * deriv (fun r => k x r) z)
    (hpos : ∀ x ∈ Icc (0 : ℝ) A, ∀ z ∈ Icc (-C) (0 : ℝ),
      (x, z) ≠ (A, 0) → (x, z) ≠ (0, -C) →
      0 < σ * deriv (fun r => k r z) x ∧ 0 < σ * deriv (fun r => k x r) z) :
    ∃ w, lwBoxWeight A C σ k w := by
  let p : ℝ → ℝ → ℝ := fun x z => deriv (fun r => k r z) x
  let q : ℝ → ℝ → ℝ := fun z x => deriv (fun r => k x r) z
  let l : ℝ → ℝ := fun x => max 0 (min A x)
  let m : ℝ → ℝ := fun z => max (-C) (min 0 z)
  let R : ℝ → ℝ → ℝ := fun x z => deriv (p (l x)) (m z)
  have hl : Continuous l := continuous_const.max (continuous_const.min continuous_id)
  have hm' : Continuous m := continuous_const.max (continuous_const.min continuous_id)
  have hC' : -C ≤ 0 := by linarith
  have hR : Continuous (fun r : ℝ × ℝ => R r.1 r.2) := by
    apply continuousOn_univ.mp
    apply hm.comp ((hl.comp continuous_fst).prodMk
      (hm'.comp continuous_snd)).continuousOn
    intro r _
    exact ⟨⟨le_max_left _ _, max_le hA.le (min_le_left _ _)⟩,
      ⟨le_max_left _ _, max_le hC' (min_le_left _ _)⟩⟩
  have he : ∀ x ∈ Icc (0 : ℝ) A, ∀ z ∈ Icc (-C) (0 : ℝ),
      R x z = deriv (p x) z := by
    intro x hx' z hz'
    unfold R l m
    rw [min_eq_right hx'.2, max_eq_right hx'.1,
      min_eq_right hz'.2, max_eq_right hz'.1]
  have hp : ∀ x ∈ Icc (0 : ℝ) A, ∀ z ∈ Icc (-C) (0 : ℝ),
      HasDerivAt (p x) (R x z) z := by
    intro x hx' z hz'
    rw [he x hx' z hz']
    exact (hd x hx' z hz').1.hasDerivAt
  have hq : ∀ z ∈ Icc (-C) (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) A,
      HasDerivAt (q z) (R x z) x := by
    intro z hz' x hx'
    have he' : R x z = deriv (q z) x :=
      (he x hx' z hz').trans (hd x hx' z hz').2.2.2
    rw [he']
    exact (hd x hx' z hz').2.1.hasDerivAt
  have hqcont : ContinuousOn (fun r : ℝ × ℝ => q r.1 r.2)
      (Icc (-C) (0 : ℝ) ×ˢ Icc (0 : ℝ) A) :=
    hz.comp (continuous_snd.prodMk continuous_fst).continuousOn
      (fun _ h => ⟨h.2, h.1⟩)
  have hR' : Continuous (fun r : ℝ × ℝ => R r.2 r.1) :=
    hR.comp (continuous_snd.prodMk continuous_fst)
  obtain ⟨P, hP, hdP, heP⟩ := lw_extend_field (p := p) hA.le
    ⟨hC', le_rfl⟩ hx hR hp
  obtain ⟨Q, hQ, hdQ, heQ⟩ := lw_extend_field (p := q) (R := fun z x => R x z)
    hC' ⟨le_rfl, hA.le⟩ hqcont hR' hq
  refine lw_box_from_fields (k := k) hP hQ hR hdP hdQ heP
    (fun x hx' z hz' => heQ z hz' x hx') ?_ ?_ ?_
  · intro x hx' z hz'
    rw [he x hx' z hz', heP x hx' z hz', heQ z hz' x hx']
    exact (hd x hx' z hz').2.2.1
  · intro x hx' z hz'
    rw [heP x hx' z hz', heQ z hz' x hx']
    exact hnn x hx' z hz'
  · intro x hx' z hz' h₁ h₂
    rw [heP x hx' z hz', heQ z hz' x hx']
    exact hpos x hx' z hz' h₁ h₂

private theorem lw_multiplier
    {D : LiouvilleSphereData} {p : LiouvilleSphere D}
    (sys : LiouvilleGeodesicSystem D p)
    (hKpos : HasPositiveCurvature D) (hSix : HasExactSixCriticalPoints D)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ M : ℝ → ℝ, Continuous M ∧ (∀ θ, M θ ≠ 0) ∧
      (∀ θ, deriv (sys.T n) θ = M θ * deriv (liouvilleF D sys) θ) ∧
      (∃ s : ℝ, ∀ θ, 0 < s * M θ) := by
  have hA : 0 < D.X (D.a / 2) :=
    D.hX_pos _ (lw_half_not_period D.ha)
  have hC : 0 < -D.Y (D.b / 2) :=
    neg_pos.mpr (D.hY_neg _ (lw_half_not_period D.hb))
  obtain ⟨k, σ, hσ, hk, _, hd, hx, hz, hxz, hnn, hpos⟩ :=
    pos_curv_k_epd_and_sign_propagation D hKpos hSix
  obtain ⟨w, hw⟩ := lw_restricted_weight (k := k) (σ := σ) hA hC
    (fun x hx' z hz' => (hd x hx' z hz').2.2) hx hz hxz hnn hpos
  have hd' : ∀ x ∈ Icc (0 : ℝ) (D.X (D.a / 2)),
      ∀ z ∈ Icc (D.Y (D.b / 2)) (0 : ℝ),
        DifferentiableAt ℝ (fun r => k r z) x ∧
        DifferentiableAt ℝ (fun r => k x r) z := by
    intro x h₁ z h₂
    have h₂' : z ∈ Icc (- -D.Y (D.b / 2)) (0 : ℝ) := by
      simpa only [neg_neg] using h₂
    exact ⟨(hd x h₁ z h₂').1, (hd x h₁ z h₂').2.1⟩
  have hx' : ContinuousOn (fun q : ℝ × ℝ => deriv (fun r => k r q.2) q.1)
      (Icc (0 : ℝ) (D.X (D.a / 2)) ×ˢ Icc (D.Y (D.b / 2)) (0 : ℝ)) := by
    simpa only [neg_neg] using hx
  have hz' : ContinuousOn (fun q : ℝ × ℝ => deriv (fun r => k q.1 r) q.2)
      (Icc (0 : ℝ) (D.X (D.a / 2)) ×ˢ Icc (D.Y (D.b / 2)) (0 : ℝ)) := by
    simpa only [neg_neg] using hz
  obtain ⟨hidentity, hc, hs⟩ :=
    lw_path_integral sys hKpos hk hd' hx' hz' (w := w) (σ := σ) hw n hn
  exact lw_multiplier_of_integral sys n hn (lwPathWeight sys w)
    hidentity hc ⟨-σ, hs⟩

private theorem lw_coordinate_angles {θ : ℝ}
    (hθ : θ ∈ Ico (0 : ℝ) (2 * Real.pi))
    (hs : Real.sin (2 * θ) = 0) :
    θ = 0 ∨ θ = Real.pi / 2 ∨ θ = Real.pi ∨ θ = 3 * Real.pi / 2 := by
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hs
  have hp := Real.pi_pos
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by
    apply le_of_mul_le_mul_right _ hp
    linarith [hθ.1]
  have hm4 : (m : ℝ) < 4 := by
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith [hθ.2]
  have hm0' : (0 : ℤ) ≤ m := by exact_mod_cast hm0
  have hm4' : m < (4 : ℤ) := by exact_mod_cast hm4
  have hm' : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm' with rfl | rfl | rfl | rfl
  · norm_num at hm
    left
    linarith
  · norm_num at hm
    right
    left
    linarith
  · norm_num at hm
    right
    right
    left
    linarith
  · norm_num at hm
    right
    right
    right
    linarith

private theorem lw_cos_coordinate {θ : ℝ}
    (hθ : θ ∈ Ico (0 : ℝ) (2 * Real.pi))
    (hs : Real.sin (2 * θ) = 0) :
    ((θ = 0 ∨ θ = Real.pi) ∧ Real.cos (2 * θ) = 1) ∨
    ((θ = Real.pi / 2 ∨ θ = 3 * Real.pi / 2) ∧ Real.cos (2 * θ) = -1) := by
  rcases lw_coordinate_angles hθ hs with rfl | rfl | rfl | rfl
  · left
    exact ⟨Or.inl rfl, by simp⟩
  · right
    refine ⟨Or.inl rfl, ?_⟩
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
  · left
    exact ⟨Or.inr rfl, Real.cos_two_pi⟩
  · right
    refine ⟨Or.inr rfl, ?_⟩
    rw [show 2 * (3 * Real.pi / 2) = 2 * Real.pi + Real.pi by ring,
      Real.cos_add_pi, Real.cos_two_pi]

private theorem lw_two_minima
    {T M F : ℝ → ℝ} {d : ℝ}
    (hd : 0 < d)
    (hF : ∀ θ, deriv F θ = d * Real.sin (2 * θ))
    (hF' : ∀ θ, HasDerivAt (deriv F) (2 * d * Real.cos (2 * θ)) θ)
    (hM : Continuous M) (hne : ∀ θ, M θ ≠ 0)
    (hs : ∃ s : ℝ, ∀ θ, 0 < s * M θ)
    (hT : ∀ θ, DifferentiableAt ℝ T θ)
    (he : ∀ θ, deriv T θ = M θ * deriv F θ) :
    ∃ θ_a θ_b : ℝ, θ_a ∈ Ico (0 : ℝ) (2 * Real.pi) ∧
      θ_b ∈ Ico (0 : ℝ) (2 * Real.pi) ∧ θ_a < θ_b ∧
      ∀ θ ∈ Ico (0 : ℝ) (2 * Real.pi),
        deriv T θ = 0 → 0 < deriv (deriv T) θ → θ = θ_a ∨ θ = θ_b := by
  obtain ⟨hz, htransfer, _⟩ :=
    cusps_of_nonzero_multiplier hM hne hT he
  obtain ⟨s, hs⟩ := hs
  have hcrit : ∀ θ ∈ Ico (0 : ℝ) (2 * Real.pi),
      deriv T θ = 0 → 0 < deriv (deriv T) θ →
      ((θ = 0 ∨ θ = Real.pi) ∧ 0 < M θ) ∨
      ((θ = Real.pi / 2 ∨ θ = 3 * Real.pi / 2) ∧ M θ < 0) := by
    intro θ hθ hzero hpos
    have hf := (hz θ).mp hzero
    have hsin : Real.sin (2 * θ) = 0 :=
      (mul_eq_zero.mp ((hF θ).symm.trans hf)).resolve_left hd.ne'
    have hder := (htransfer θ hf (hF' θ).differentiableAt).deriv
    rw [hder, (hF' θ).deriv] at hpos
    rcases lw_cos_coordinate hθ hsin with ⟨ha, hc⟩ | ⟨ha, hc⟩
    · left
      refine ⟨ha, ?_⟩
      rw [hc, mul_one] at hpos
      exact pos_of_mul_pos_left hpos (by positivity)
    · right
      refine ⟨ha, ?_⟩
      rw [hc, mul_neg_one, mul_neg] at hpos
      by_contra! h
      have := mul_nonneg h (show 0 ≤ 2 * d by positivity)
      linarith
  have hp := Real.pi_pos
  by_cases hs0 : 0 < s
  · refine ⟨0, Real.pi, ⟨le_rfl, by linarith⟩, ⟨hp.le, by linarith⟩, hp, ?_⟩
    intro θ hθ ht ht'
    rcases hcrit θ hθ ht ht' with h | h
    · exact h.1
    · have := mul_neg_of_pos_of_neg hs0 h.2
      exact False.elim ((not_lt_of_ge (hs θ).le) this)
  · have hs' := le_of_not_gt hs0
    refine ⟨Real.pi / 2, 3 * Real.pi / 2,
      ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, ?_⟩
    intro θ hθ ht ht'
    rcases hcrit θ hθ ht ht' with h | h
    · have := mul_nonpos_of_nonpos_of_nonneg hs' h.2.le
      exact False.elim ((not_lt_of_ge this) (hs θ))
    · exact h.1

private theorem lw_branch_conjugate
    {D : LiouvilleSphereData} {p : LiouvilleSphere D}
    (sys : LiouvilleGeodesicSystem D p) (hp : IsBranchPoint D p)
    (n : ℕ) (hn : 1 ≤ n)
    {M : ℝ → ℝ} (hM : Continuous M) (hne : ∀ θ, M θ ≠ 0)
    (he : ∀ θ, deriv (sys.T n) θ = M θ * deriv (liouvilleF D sys) θ) :
    (∀ θ₁ θ₂, sys.T n θ₁ = sys.T n θ₂) ∧
      ∃ q : LiouvilleSphere D, ∀ θ : ℝ, sys.γ (sys.T n θ) θ = q := by
  have hf : liouvilleF D sys = fun _ => 0 := funext (sys.hF_branch hp)
  have hdf : ∀ θ, deriv (liouvilleF D sys) θ = 0 := by
    intro θ
    rw [hf]
    exact (hasDerivAt_const θ (0 : ℝ)).deriv
  have hconst :=
    (cusps_of_nonzero_multiplier hM hne (sys.hT_diff n hn) he).2.2 hdf
  have hy : ∀ θ, sys.y (sys.T n 0) θ = 0 := by
    intro θ
    rw [hconst 0 θ]
    exact (sys.hT_nth n hn θ).2.2.1.1
  refine ⟨hconst, sys.γ (sys.T n 0) 0, ?_⟩
  intro θ
  rw [hconst θ 0]
  exact sys.hconst_of_y_zero _ hy θ 0

/-- **Conjugate-locus assertions of Theorem 2 (`thm:six`)**:
for positive-curvature analytic Liouville sphere with exact 6 critical points:
(1) At a non-branch point `p`, for every `n ≥ 1`, there is a continuous nowhere-zero multiplier
    `M_n(θ)` such that `T_n'(θ) = M_n(θ) * F'(θ)`, so `{θ ∈ [0, 2π) | T_n'(θ) = 0}` equals the
    4 coordinate directions (`IsLiouvilleCoordDir`), has exact cardinality 4, every zero is an
    ordinary cusp (`IsOrdinaryCuspParam`), and `T₁` has at most 2 local minima in `[0, 2π)`
    (a single antipodal pair `{0, π}` or `{π/2, 3π/2}`).
(2) At a branch point `p`, for every `n ≥ 1`, `T_n` is constant and `γ (T_n θ) θ` is a single point. -/
theorem thm_six_conjugate_part
    {D : LiouvilleSphereData}
    (hKpos : HasPositiveCurvature D)
    (hSix : HasExactSixCriticalPoints D)
    {p : LiouvilleSphere D}
    (sys : LiouvilleGeodesicSystem D p) :
    (¬ IsBranchPoint D p →
      (∀ n : ℕ, 1 ≤ n →
        {θ ∈ Ico (0 : ℝ) (2 * Real.pi) | deriv (sys.T n) θ = 0} =
          {θ ∈ Ico (0 : ℝ) (2 * Real.pi) | IsLiouvilleCoordDir θ} ∧
        {θ ∈ Ico (0 : ℝ) (2 * Real.pi) | deriv (sys.T n) θ = 0}.Finite ∧
        {θ ∈ Ico (0 : ℝ) (2 * Real.pi) | deriv (sys.T n) θ = 0}.ncard = 4 ∧
        (∀ θ ∈ Ico (0 : ℝ) (2 * Real.pi), deriv (sys.T n) θ = 0 →
          IsOrdinaryCuspParam (sys.T n) sys.y θ)) ∧
      (∃ θ_a θ_b : ℝ, θ_a ∈ Ico (0 : ℝ) (2 * Real.pi) ∧ θ_b ∈ Ico (0 : ℝ) (2 * Real.pi) ∧
        θ_a < θ_b ∧
        ∀ θ ∈ Ico (0 : ℝ) (2 * Real.pi),
          deriv (sys.T 1) θ = 0 → 0 < deriv (deriv (sys.T 1)) θ → θ = θ_a ∨ θ = θ_b)) ∧
    (IsBranchPoint D p →
      ∀ n : ℕ, 1 ≤ n →
        (∀ θ₁ θ₂, sys.T n θ₁ = sys.T n θ₂) ∧
        ∃ q : LiouvilleSphere D, ∀ θ : ℝ, sys.γ (sys.T n θ) θ = q) := by
  constructor
  · intro hp
    obtain ⟨hd, hF, hF', hfin, hcard, hsimple⟩ := lw_F_formulas sys hp
    constructor
    · intro n hn
      obtain ⟨M, hc, hnz, he, _⟩ := lw_multiplier sys hKpos hSix n hn
      obtain ⟨hz, htr, _⟩ :=
        cusps_of_nonzero_multiplier hc hnz (sys.hT_diff n hn) he
      have hset :
          {θ ∈ Ico (0 : ℝ) (2 * Real.pi) | deriv (sys.T n) θ = 0} =
          {θ ∈ Ico (0 : ℝ) (2 * Real.pi) | deriv (liouvilleF D sys) θ = 0} := by
        ext θ
        simp only [mem_setOf_eq, hz θ]
      refine ⟨?_, hset.symm ▸ hfin, ?_, ?_⟩
      · rw [hset]
        ext θ
        simp only [mem_setOf_eq, IsLiouvilleCoordDir, hF θ, mul_eq_zero,
          hd.ne', false_or]
      · rw [hset]
        exact hcard
      · intro θ _ hzero
        have hf := (hz θ).mp hzero
        have hh := htr θ hf (hF' θ).differentiableAt
        refine ⟨hzero, hh.differentiableAt, ?_, (sys.hT_nth n hn θ).2.2.1.2.2⟩
        rw [hh.deriv]
        exact mul_ne_zero (hnz θ) (hsimple θ hf)
    · obtain ⟨M, hc, hnz, he, hs⟩ := lw_multiplier sys hKpos hSix 1 le_rfl
      exact lw_two_minima hd hF hF' hc hnz hs (sys.hT_diff 1 le_rfl) he
  · intro hp n hn
    obtain ⟨M, hc, hnz, he, _⟩ := lw_multiplier sys hKpos hSix n hn
    exact lw_branch_conjugate sys hp n hn hc hnz he

end CausticsLiouville
