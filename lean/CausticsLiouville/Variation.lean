-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CausticsLiouville.Defs
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public noncomputable section

open Set MeasureTheory Filter Topology

namespace CausticsLiouville

/-!
# Section 2: Weighted Angular Variation Identity (`lem:variation`), Eq. `(eq:B)`, and Cusp Criterion
-/

/-- Algebraic polarization of a Killing symmetric covariant derivative:
if `dQ` is trilinear, symmetric in slots 2 & 3, and `dQ X X X = 0` for all `X`,
then `dQ N V V = -2 * dQ V V N`. -/
theorem polarization_killing_2d
    {dQ : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ}
    (hlin1 : ∀ (a b : ℝ) (X₁ X₂ Y Z : Fin 2 → ℝ),
      dQ (a • X₁ + b • X₂) Y Z = a * dQ X₁ Y Z + b * dQ X₂ Y Z)
    (hlin2 : ∀ (a b : ℝ) (X Y₁ Y₂ Z : Fin 2 → ℝ),
      dQ X (a • Y₁ + b • Y₂) Z = a * dQ X Y₁ Z + b * dQ X Y₂ Z)
    (hlin3 : ∀ (a b : ℝ) (X Y Z₁ Z₂ : Fin 2 → ℝ),
      dQ X Y (a • Z₁ + b • Z₂) = a * dQ X Y Z₁ + b * dQ X Y Z₂)
    (hsymm : ∀ X Y Z, dQ X Y Z = dQ X Z Y)
    (hkill : ∀ X, dQ X X X = 0)
    (V N : Fin 2 → ℝ) :
    dQ N V V = -(2 * dQ V V N) := by
  have hexpand : ∀ s : ℝ,
      dQ ((1 : ℝ) • V + s • N) ((1 : ℝ) • V + s • N) ((1 : ℝ) • V + s • N) =
        s * (dQ N V V + 2 * dQ V V N) + s ^ 2 * (dQ V N N + 2 * dQ N V N) := by
    intro s
    rw [hlin1 (1 : ℝ) s V N, hlin2 (1 : ℝ) s V V N, hlin2 (1 : ℝ) s N V N,
      hlin3 (1 : ℝ) s V V V N, hlin3 (1 : ℝ) s V N V N,
      hlin3 (1 : ℝ) s N V V N, hlin3 (1 : ℝ) s N N V N]
    rw [hkill V, hkill N, hsymm V N V, hsymm N N V]
    ring
  have h1 := hkill ((1 : ℝ) • V + (1 : ℝ) • N)
  have hm1 := hkill ((1 : ℝ) • V + (-1 : ℝ) • N)
  rw [hexpand 1] at h1
  rw [hexpand (-1)] at hm1
  linarith

/-- Equation `(eq:wronskian)` of Lemma 1: `F_theta = 2 * (B * y' - B' * y)`. -/
theorem lem_variation_wronskian
    {T F_theta : ℝ} {y B : ℝ → ℝ}
    {Q : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ}
    {dQ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ}
    {V N : ℝ → (Fin 2 → ℝ)}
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
      F_theta = y t * dQ t (N t) (V t) (V t) + 2 * deriv y t * Q t (N t) (V t)) :
    ∀ t ∈ Icc (0 : ℝ) T, F_theta = 2 * (B t * deriv y t - deriv B t * y t) := by
  intro t ht
  have hpol := polarization_killing_2d
    (hdQ_lin1 t ht) (hdQ_lin2 t ht) (hdQ_lin3 t ht)
    (hdQ_symm t ht) (hdQ_killing t ht) (V t) (N t)
  rw [hF_theta_eq t ht, hpol, hQ_symm t ht (N t) (V t), ← hB_eq t ht, ← hB'_eq t ht]
  ring

/-- Equation `(eq:angle)` of Lemma 1:
`(y'(T))^2 * T_theta = - ∫_0^T K_N(t) y(t)^3 dt`. -/
theorem lem_variation_angle
    {T T_theta : ℝ} (hT : 0 < T)
    {y z K K_N : ℝ → ℝ}
    (hy0 : y 0 = 0) (hyT : y T = 0)
    (hy_diff : ∀ t ∈ Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hy'_diff : ∀ t ∈ Icc (0 : ℝ) T, DifferentiableAt ℝ (deriv y) t)
    (hy_ode : ∀ t ∈ Icc (0 : ℝ) T, deriv (deriv y) t + K t * y t = 0)
    (hz0 : z 0 = 0) (hz'0 : deriv z 0 = 0) (hzT : z T = -(deriv y T) * T_theta)
    (hz_diff : ∀ t ∈ Icc (0 : ℝ) T, DifferentiableAt ℝ z t)
    (hz'_diff : ∀ t ∈ Icc (0 : ℝ) T, DifferentiableAt ℝ (deriv z) t)
    (hz_ode : ∀ t ∈ Icc (0 : ℝ) T, deriv (deriv z) t + K t * z t = -(K_N t) * (y t) ^ 2)
    (hKN_int : IntervalIntegrable (fun t => K_N t * (y t) ^ 3) volume 0 T) :
    (deriv y T) ^ 2 * T_theta = - ∫ t in (0 : ℝ)..T, K_N t * (y t) ^ 3 := by
  have hW_deriv : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun s => y s * deriv z s - deriv y s * z s) (-(K_N t * (y t) ^ 3)) t := by
    intro t ht
    rw [uIcc_of_le hT.le] at ht
    have h1 := ((hy_diff t ht).hasDerivAt.mul (hz'_diff t ht).hasDerivAt).sub
      ((hy'_diff t ht).hasDerivAt.mul (hz_diff t ht).hasDerivAt)
    have hval :
        deriv y t * deriv z t + y t * deriv (deriv z) t -
          (deriv (deriv y) t * z t + deriv y t * deriv z t) = -(K_N t * (y t) ^ 3) := by
      have hy2 : deriv (deriv y) t = -(K t * y t) := by linarith [hy_ode t ht]
      have hz2 : deriv (deriv z) t = -(K t * z t) - K_N t * (y t) ^ 2 := by
        linarith [hz_ode t ht]
      rw [hy2, hz2]
      ring
    rwa [hval] at h1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hW_deriv hKN_int.neg
  rw [intervalIntegral.integral_neg] at hftc
  rw [hyT, hy0, hz0, hz'0, hzT] at hftc
  linarith

/-- Integration by parts for a `C¹` function `g` and an absolutely continuous function `w`
(`w x - w a = ∫_a^x w'`) on `[a, b]`, proved directly by Fubini's theorem. -/
private theorem ibp_c1_ac {a b : ℝ} (hab : a ≤ b)
    {g g' w w' : ℝ → ℝ}
    (hg_deriv : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hg'_cont : ContinuousOn g' (Icc a b))
    (hw_ftc : ∀ x ∈ Icc a b, w x - w a = ∫ t in a..x, w' t)
    (hw'_int : IntervalIntegrable w' volume a b) :
    ∫ t in a..b, (g' t * w t + g t * w' t) = g b * w b - g a * w a := by
  have hg_cont : ContinuousOn g (Icc a b) :=
    fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
  have hg'_int : IntervalIntegrable g' volume a b := hg'_cont.intervalIntegrable_of_Icc hab
  have hg_ftc : ∀ s ∈ Icc a b, ∫ t in s..b, g' t = g b - g s := by
    intro s hs
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hg_deriv t (by rw [uIcc_of_le hs.2] at ht; exact ⟨hs.1.trans ht.1, ht.2⟩))
      (hg'_int.mono_set (by rw [uIcc_of_le hs.2, uIcc_of_le hab]; exact fun t ht => ⟨hs.1.trans ht.1, ht.2⟩))
  -- Compute ∫_a^b g'(t) (w(t) - w(a)) dt by Fubini on Ioc a b × Ioc a b
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  have hμ_fin : IsFiniteMeasure μ := by
    dsimp [μ]
    exact ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let F2 : ℝ → ℝ → ℝ := fun t s =>
    Set.indicator {q : ℝ × ℝ | q.2 ≤ q.1} (fun q => g' q.1 * w' q.2) (t, s)
  have hprod_int : Integrable (Function.uncurry F2) (μ.prod μ) := by
    have hg'_i : Integrable g' μ := hg'_int.1
    have hw'_i : Integrable w' μ := hw'_int.1
    have hmul : Integrable (fun q : ℝ × ℝ => g' q.1 * w' q.2) (μ.prod μ) :=
      hg'_i.mul_prod hw'_i
    exact hmul.indicator (isClosed_le continuous_snd continuous_fst).measurableSet
  have hswap := MeasureTheory.integral_integral_swap hprod_int
  -- Left side of hswap: ∫ t in Ioc a b, g'(t) * (w(t) - w(a))
  have hlhs : ∫ t, (∫ s, Set.indicator {q : ℝ × ℝ | q.2 ≤ q.1}
      (fun q => g' q.1 * w' q.2) (t, s) ∂μ) ∂μ =
      ∫ t in a..b, g' t * (w t - w a) := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have h1 : ∀ s ∈ Ioc a b,
        Set.indicator {q : ℝ × ℝ | q.2 ≤ q.1} (fun q => g' q.1 * w' q.2) (t, s) =
        g' t * Set.indicator (Ioc a t) w' s := by
      intro s hs
      by_cases hst : s ≤ t
      · simp [Set.indicator, hst, hs.1]
      · simp [Set.indicator, hst]
    have h2 : ∫ s, Set.indicator {q : ℝ × ℝ | q.2 ≤ q.1}
        (fun q => g' q.1 * w' q.2) (t, s) ∂μ =
        ∫ s in Ioc a b, g' t * Set.indicator (Ioc a t) w' s :=
      setIntegral_congr_fun measurableSet_Ioc h1
    rw [h2, integral_const_mul, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc_right ht.2),
      ← intervalIntegral.integral_of_le ht.1.le, ← hw_ftc t ⟨ht.1.le, ht.2⟩]
  -- Right side of hswap: ∫ s in Ioc a b, (g(b) - g(s)) * w'(s)
  have hrhs : ∫ s, (∫ t, Set.indicator {q : ℝ × ℝ | q.2 ≤ q.1}
      (fun q => g' q.1 * w' q.2) (t, s) ∂μ) ∂μ =
      ∫ s in a..b, (g b - g s) * w' s := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have h1 : ∀ t ∈ Ioc a b,
        Set.indicator {q : ℝ × ℝ | q.2 ≤ q.1} (fun q => g' q.1 * w' q.2) (t, s) =
        Set.indicator (Ici s) g' t * w' s := by
      intro t _
      by_cases hst : s ≤ t <;> simp [Set.indicator, hst]
    have h2 : ∫ t, Set.indicator {q : ℝ × ℝ | q.2 ≤ q.1}
        (fun q => g' q.1 * w' q.2) (t, s) ∂μ =
        ∫ t in Ioc a b, Set.indicator (Ici s) g' t * w' s :=
      setIntegral_congr_fun measurableSet_Ioc h1
    rw [h2, integral_mul_const, setIntegral_indicator measurableSet_Ici]
    have hinter : Ioc a b ∩ Ici s = Icc s b := by
      ext t; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      constructor
      · rintro ⟨⟨_, htb⟩, hst⟩; exact ⟨hst, htb⟩
      · rintro ⟨hst, htb⟩; exact ⟨⟨lt_of_lt_of_le hs.1 hst, htb⟩, hst⟩
    rw [hinter, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.2,
      hg_ftc s ⟨hs.1.le, hs.2⟩]
  have hmain : ∫ t in a..b, g' t * (w t - w a) = ∫ s in a..b, (g b - g s) * w' s := by
    rw [← hlhs, ← hrhs, hswap]
  have hw_cont : ContinuousOn w (Icc a b) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval
      (a := a) (b := b) (f := w') (μ := volume)
      (by rw [uIcc_of_le hab]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hw'_int)
    intro x hx
    have h1 : ContinuousWithinAt (fun t => w a + ∫ s in a..t, w' s) (Icc a b) x :=
      continuousWithinAt_const.add ((hprim x (by rwa [uIcc_of_le hab])).mono (by rw [uIcc_of_le hab]))
    exact h1.congr (fun t ht => by linarith [hw_ftc t ht]) (by linarith [hw_ftc x hx])
  have hg'w_int : IntervalIntegrable (fun t => g' t * w t) volume a b :=
    (hg'_cont.mul hw_cont).intervalIntegrable_of_Icc hab
  have hgw'_int : IntervalIntegrable (fun t => g t * w' t) volume a b :=
    hw'_int.continuousOn_mul (by rwa [uIcc_of_le hab])
  have hsub1 : ∫ t in a..b, g' t * (w t - w a) =
      (∫ t in a..b, g' t * w t) - w a * (g b - g a) := by
    have heq : (fun t => g' t * (w t - w a)) = fun t => g' t * w t - g' t * w a := by
      ext t; ring
    rw [heq, intervalIntegral.integral_sub hg'w_int (hg'_int.mul_const (w a)),
      intervalIntegral.integral_mul_const, hg_ftc a ⟨le_rfl, hab⟩]
    ring
  have hsub2 : ∫ s in a..b, (g b - g s) * w' s =
      g b * (w b - w a) - ∫ s in a..b, g s * w' s := by
    have heq : (fun s => (g b - g s) * w' s) = fun s => g b * w' s - g s * w' s := by
      ext s; ring
    rw [heq, intervalIntegral.integral_sub (hw'_int.const_mul (g b)) hgw'_int,
      intervalIntegral.integral_const_mul, ← hw_ftc b ⟨hab, le_rfl⟩]
  rw [intervalIntegral.integral_add hg'w_int hgw'_int]
  linarith

/-- Equation `(eq:sign)` of Lemma 1:
under `F_theta = 2 (B y' - B' y)` and `SatisfiesWeightODE B K_N w T E`,
`(y'(T))^2 * T_theta = (3 / 2) * F_theta * ∫_0^T w(t) y(t)^2 dt`. -/
theorem lem_variation_weight
    {T T_theta F_theta : ℝ} (hT : 0 < T)
    {y K_N B w : ℝ → ℝ} {E : Finset ℝ}
    (hy0 : y 0 = 0) (hyT : y T = 0)
    (hy_diff : ∀ t ∈ Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hy_cont : ContinuousOn (deriv y) (Icc (0 : ℝ) T))
    (hB_diff : ∀ t ∈ Icc (0 : ℝ) T, DifferentiableAt ℝ B t)
    (hB'_cont : ContinuousOn (deriv B) (Icc (0 : ℝ) T))
    (hKN_int : IntervalIntegrable (fun t => K_N t * (y t) ^ 3) volume 0 T)
    (hangle : (deriv y T) ^ 2 * T_theta = - ∫ t in (0 : ℝ)..T, K_N t * (y t) ^ 3)
    (hwronsk : ∀ t ∈ Icc (0 : ℝ) T, F_theta = 2 * (B t * deriv y t - deriv B t * y t))
    (hw : SatisfiesWeightODE B K_N w T E) :
    (deriv y T) ^ 2 * T_theta = (3 / 2 : ℝ) * F_theta * ∫ t in (0 : ℝ)..T, w t * (y t) ^ 2 := by
  have hy_cont0 : ContinuousOn y (Icc (0 : ℝ) T) :=
    fun t ht => (hy_diff t ht).continuousAt.continuousWithinAt
  have hB_cont0 : ContinuousOn B (Icc (0 : ℝ) T) :=
    fun t ht => (hB_diff t ht).continuousAt.continuousWithinAt
  have hwy2_cont : ContinuousOn (fun t => w t * (y t) ^ 2) (Icc (0 : ℝ) T) :=
    hw.1.mul (hy_cont0.pow 2)
  have hwy2_int : IntervalIntegrable (fun t => w t * (y t) ^ 2) volume 0 T :=
    hwy2_cont.intervalIntegrable_of_Icc hT.le
  let G : ℝ → ℝ := fun t => B t * w t * (y t) ^ 3
  let rhs : ℝ → ℝ := fun t => (3 / 2 : ℝ) * F_theta * (w t * (y t) ^ 2) + K_N t * (y t) ^ 3
  have hG_cont : ContinuousOn G (Icc (0 : ℝ) T) :=
    (hB_cont0.mul hw.1).mul (hy_cont0.pow 3)
  have hrhs_int : IntervalIntegrable rhs volume 0 T :=
    (hwy2_int.const_mul ((3 / 2 : ℝ) * F_theta)).add hKN_int
  have hsub_closed : ∀ a b : ℝ, 0 < a → a ≤ b → b < T → (∀ e ∈ E, e ∉ Icc a b) →
      ∫ t in a..b, rhs t = G b - G a := by
    intro a b ha hab hb hE
    obtain ⟨w', hw'_int, hw'_ftc, hw'_ode⟩ := hw.2 a b ha hab hb hE
    have hsub : Icc a b ⊆ Icc (0 : ℝ) T := fun t ht => ⟨ha.le.trans ht.1, ht.2.trans hb.le⟩
    let g : ℝ → ℝ := fun t => B t * (y t) ^ 3
    let g' : ℝ → ℝ := fun t => deriv B t * (y t) ^ 3 + B t * (3 * (y t) ^ 2 * deriv y t)
    have hg_deriv : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t := by
      intro t ht
      have h1 := (hB_diff t (hsub ht)).hasDerivAt
      have h2 := (hy_diff t (hsub ht)).hasDerivAt.pow 3
      convert h1.mul h2 using 1
    have hg'_cont : ContinuousOn g' (Icc a b) :=
      ((hB'_cont.mono hsub).mul ((hy_cont0.mono hsub).pow 3)).add
        ((hB_cont0.mono hsub).mul (((continuousOn_const.mul ((hy_cont0.mono hsub).pow 2)).mul
          (hy_cont.mono hsub))))
    have hibp := ibp_c1_ac hab hg_deriv hg'_cont hw'_ftc hw'_int
    have hae : ∀ᵐ t ∂(volume.restrict (Ioc a b)),
        rhs t = g' t * w t + g t * w' t := by
      filter_upwards [hw'_ode, ae_restrict_mem measurableSet_Ioc] with t ht_ode ht_mem
      have ht0 : t ∈ Icc (0 : ℝ) T := hsub ⟨ht_mem.1.le, ht_mem.2⟩
      have hwr := hwronsk t ht0
      dsimp [rhs, g, g']
      linear_combination (3 / 2 : ℝ) * w t * (y t) ^ 2 * hwr - (y t) ^ 3 * ht_ode
    have heq_int : ∫ t in a..b, rhs t = ∫ t in a..b, (g' t * w t + g t * w' t) := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      exact integral_congr_ae hae
    rw [heq_int, hibp]
    dsimp [G, g]; ring
  have hsub_open : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ T → (∀ e ∈ E, e ∉ Ioo u v) →
      ∫ t in u..v, rhs t = G v - G u := by
    intro u v hu huv hv hE
    rcases eq_or_lt_of_le huv with rfl | hlt
    · simp
    let δ : ℝ := (v - u) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    let aseq : ℕ → ℝ := fun k => u + δ / (k + 2 : ℝ)
    let bseq : ℕ → ℝ := fun k => v - δ / (k + 2 : ℝ)
    have ha_gt : ∀ k, u < aseq k := fun k => by
      dsimp [aseq]; have : 0 < δ / (k + 2 : ℝ) := div_pos hδ (by positivity); linarith
    have hb_lt : ∀ k, bseq k < v := fun k => by
      dsimp [bseq]; have : 0 < δ / (k + 2 : ℝ) := div_pos hδ (by positivity); linarith
    have hab_k : ∀ k, aseq k ≤ bseq k := fun k => by
      dsimp [aseq, bseq, δ]
      have hk : (2 : ℝ) ≤ (k + 2 : ℝ) := by exact_mod_cast Nat.le_add_left 2 k
      have hdiv : (v - u) / 2 / (k + 2 : ℝ) ≤ (v - u) / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    have hseq_eq : ∀ k, ∫ t in (aseq k)..(bseq k), rhs t = G (bseq k) - G (aseq k) := by
      intro k
      apply hsub_closed (aseq k) (bseq k)
        (lt_of_le_of_lt hu (ha_gt k))
        (hab_k k)
        (lt_of_lt_of_le (hb_lt k) hv)
      intro e he hmem
      exact hE e he ⟨lt_of_lt_of_le (ha_gt k) hmem.1, lt_of_le_of_lt hmem.2 (hb_lt k)⟩
    have hlim0 : Tendsto (fun k : ℕ => δ / (k + 2 : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := δ)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have ha_lim : Tendsto aseq atTop (𝓝 u) := by
      simpa [aseq] using tendsto_const_nhds.add hlim0
    have hb_lim : Tendsto bseq atTop (𝓝 v) := by
      simpa [bseq] using tendsto_const_nhds.sub hlim0
    have ha_nhds : Tendsto aseq atTop (𝓝[Icc (0 : ℝ) T] u) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_lim
        (Eventually.of_forall fun k =>
          ⟨(hu.trans (ha_gt k).le), ((hab_k k).trans (hb_lt k).le).trans hv⟩)
    have hb_nhds : Tendsto bseq atTop (𝓝[Icc (0 : ℝ) T] v) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hb_lim
        (Eventually.of_forall fun k =>
          ⟨hu.trans ((ha_gt k).le.trans (hab_k k)), (hb_lt k).le.trans hv⟩)
    have hG_lim : Tendsto (fun k => G (bseq k) - G (aseq k)) atTop (𝓝 (G v - G u)) :=
      ((hG_cont v ⟨hu.trans huv, hv⟩).tendsto.comp hb_nhds).sub
        ((hG_cont u ⟨hu, huv.trans hv⟩).tendsto.comp ha_nhds)
    have hF_cont : ContinuousOn (fun x => ∫ t in (0 : ℝ)..x, rhs t) (Icc (0 : ℝ) T) := by
      have h1 := intervalIntegral.continuousOn_primitive_interval
        (a := (0 : ℝ)) (b := T) (f := rhs) (μ := volume)
        (by rw [uIcc_of_le hT.le]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp hrhs_int)
      exact h1.mono (by rw [uIcc_of_le hT.le])
    have hint_split : ∀ k, ∫ t in (aseq k)..(bseq k), rhs t =
        (∫ t in (0 : ℝ)..(bseq k), rhs t) - (∫ t in (0 : ℝ)..(aseq k), rhs t) := by
      intro k
      have h1 := hrhs_int.mono_set (by
        rw [uIcc_of_le (hu.trans (ha_gt k).le), uIcc_of_le hT.le]
        exact fun t ht => ⟨ht.1, ht.2.trans (((hab_k k).trans (hb_lt k).le).trans hv)⟩)
      have h2 := hrhs_int.mono_set (by
        rw [uIcc_of_le (hab_k k), uIcc_of_le hT.le]
        exact fun t ht => ⟨(hu.trans (ha_gt k).le).trans ht.1, ht.2.trans ((hb_lt k).le.trans hv)⟩)
      have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
      linarith
    have hint_lim : Tendsto (fun k => ∫ t in (aseq k)..(bseq k), rhs t) atTop
        (𝓝 ((∫ t in (0 : ℝ)..v, rhs t) - (∫ t in (0 : ℝ)..u, rhs t))) := by
      simp_rw [hint_split]
      exact ((hF_cont v ⟨hu.trans huv, hv⟩).tendsto.comp hb_nhds).sub
        ((hF_cont u ⟨hu, huv.trans hv⟩).tendsto.comp ha_nhds)
    have hsplit_uv : ∫ t in u..v, rhs t =
        (∫ t in (0 : ℝ)..v, rhs t) - (∫ t in (0 : ℝ)..u, rhs t) := by
      have h1 := hrhs_int.mono_set (by
        rw [uIcc_of_le hu, uIcc_of_le hT.le]
        exact fun t ht => ⟨ht.1, ht.2.trans (huv.trans hv)⟩)
      have h2 := hrhs_int.mono_set (by
        rw [uIcc_of_le huv, uIcc_of_le hT.le]
        exact fun t ht => ⟨hu.trans ht.1, ht.2.trans hv⟩)
      have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
      linarith
    rw [hsplit_uv]
    exact tendsto_nhds_unique (by simpa [hseq_eq] using hint_lim) hG_lim
  have htele : ∀ (S : Finset ℝ) (u v : ℝ), 0 ≤ u → u ≤ v → v ≤ T →
      (∀ e ∈ E, e ∈ Ioo u v → e ∈ S) →
      ∫ t in u..v, rhs t = G v - G u := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro u v hu huv hv hcover
      by_cases hne : (S.filter (fun x => u < x ∧ x < v)).Nonempty
      · let c := (S.filter (fun x => u < x ∧ x < v)).min' hne
        have hc_mem : c ∈ S.filter (fun x => u < x ∧ x < v) := Finset.min'_mem _ hne
        have hc_S : c ∈ S := (Finset.mem_filter.mp hc_mem).1
        have hc_u : u < c := (Finset.mem_filter.mp hc_mem).2.1
        have hc_v : c < v := (Finset.mem_filter.mp hc_mem).2.2
        have hleft : ∫ t in u..c, rhs t = G c - G u := by
          apply hsub_open u c hu hc_u.le (hc_v.le.trans hv)
          intro e he he_ioo
          have he_S : e ∈ S := hcover e he ⟨he_ioo.1, he_ioo.2.trans hc_v⟩
          have hle : c ≤ e := Finset.min'_le _ e
            (Finset.mem_filter.mpr ⟨he_S, he_ioo.1, he_ioo.2.trans hc_v⟩)
          linarith [he_ioo.2]
        have hright : ∫ t in c..v, rhs t = G v - G c := by
          apply ih (S.erase c) (Finset.erase_ssubset hc_S) c v
            (hu.trans hc_u.le) hc_v.le hv
          intro e he he_ioo
          exact Finset.mem_erase.mpr ⟨ne_of_gt he_ioo.1, hcover e he ⟨hc_u.trans he_ioo.1, he_ioo.2⟩⟩
        have h1 := hrhs_int.mono_set (by
          rw [uIcc_of_le hc_u.le, uIcc_of_le hT.le]
          exact fun t ht => ⟨hu.trans ht.1, ht.2.trans (hc_v.le.trans hv)⟩)
        have h2 := hrhs_int.mono_set (by
          rw [uIcc_of_le hc_v.le, uIcc_of_le hT.le]
          exact fun t ht => ⟨(hu.trans hc_u.le).trans ht.1, ht.2.trans hv⟩)
        rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, hleft, hright]
        ring
      · apply hsub_open u v hu huv hv
        intro e he he_ioo
        exact hne ⟨e, Finset.mem_filter.mpr ⟨hcover e he he_ioo, he_ioo.1, he_ioo.2⟩⟩
  have htotal : ∫ t in (0 : ℝ)..T, rhs t = G T - G 0 :=
    htele E 0 T le_rfl hT.le le_rfl (fun _ he _ => he)
  have hGT : G T = 0 := by dsimp [G]; rw [hyT]; ring
  have hG0 : G 0 = 0 := by dsimp [G]; rw [hy0]; ring
  have hsplit : ∫ t in (0 : ℝ)..T, rhs t =
      (3 / 2 : ℝ) * F_theta * (∫ t in (0 : ℝ)..T, w t * (y t) ^ 2) +
        ∫ t in (0 : ℝ)..T, K_N t * (y t) ^ 3 := by
    dsimp [rhs]
    rw [intervalIntegral.integral_add (hwy2_int.const_mul _) hKN_int,
      intervalIntegral.integral_const_mul]
  linarith

/-- Full Lemma 1 (`lem:variation`), combining Eqs. `(eq:angle)`, `(eq:wronskian)`, and `(eq:sign)`. -/
theorem lem_variation_proof
    {T T_theta F_theta : ℝ} (hT : 0 < T)
    {y z K K_N B w : ℝ → ℝ} {E : Finset ℝ}
    {Q : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ}
    {dQ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ}
    {V N : ℝ → (Fin 2 → ℝ)}
    (hy0 : y 0 = 0) (_hy'0 : deriv y 0 = 1) (hyT : y T = 0)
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
  have h1 := lem_variation_angle hT hy0 hyT hy_diff hy'_diff hy_ode
    hz0 hz'0 hzT hz_diff hz'_diff hz_ode hKN_int
  have h2 := lem_variation_wronskian hQ_symm hdQ_lin1 hdQ_lin2 hdQ_lin3 hdQ_symm
    hdQ_killing hB_eq hB'_eq hF_theta_eq
  have h3 := lem_variation_weight hT hy0 hyT hy_diff hy_cont hB_diff hB'_cont
    hKN_int h1 h2 hw
  exact ⟨h1, h2, h3⟩

/-- Equation `(eq:B)` from Section 2:
if `B y' - B' y = 0` on `[0, T]`, `y(0) = 0, y'(0) = 1`, and `y` has finitely many zeros in
`(0, T)` all simple, with `y(T) = 0` simple, then `B(t) = B'(0) y(t)` for all `t ∈ [0, T]`. -/
theorem eq_B_of_stationary
    {T : ℝ} (hT : 0 < T) {y B : ℝ → ℝ}
    (hy0 : y 0 = 0) (hy'0 : deriv y 0 = 1) (hyT : SimpleZeroAt y T)
    (hy_diff : ∀ t ∈ Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hB_diff : ∀ t ∈ Icc (0 : ℝ) T, DifferentiableAt ℝ B t)
    (hwronsk : ∀ t ∈ Icc (0 : ℝ) T, B t * deriv y t - deriv B t * y t = 0)
    (hzeros_simple : ∀ t ∈ Ioo (0 : ℝ) T, y t = 0 → deriv y t ≠ 0)
    (hzeros_fin : {t ∈ Ioo (0 : ℝ) T | y t = 0}.Finite) :
    ∀ t ∈ Icc (0 : ℝ) T, B t = deriv B 0 * y t := by
  have hB_zero : ∀ t ∈ Icc (0 : ℝ) T, y t = 0 → deriv y t ≠ 0 → B t = 0 := by
    intro t ht hyt hy't
    have hw := hwronsk t ht
    rw [hyt, mul_zero, sub_zero] at hw
    exact (mul_eq_zero.mp hw).resolve_right hy't
  have hconst_gap : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ T →
      (∀ t ∈ Ioo a b, y t ≠ 0) →
      ∃ c : ℝ, ∀ t ∈ Ioo a b, B t = c * y t := by
    intro a b ha hab hb hne
    let m := (a + b) / 2
    have hm : m ∈ Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    refine ⟨B m / y m, fun t ht => ?_⟩
    have hderiv_zero : ∀ s ∈ Ioo a b, derivWithin (fun x => B x / y x) (Ioo a b) s = 0 := by
      intro s hs
      have hs0 : s ∈ Icc (0 : ℝ) T := ⟨ha.trans hs.1.le, hs.2.le.trans hb⟩
      have hd : HasDerivAt (fun x => B x / y x)
          ((deriv B s * y s - B s * deriv y s) / (y s) ^ 2) s :=
        (hB_diff s hs0).hasDerivAt.div (hy_diff s hs0).hasDerivAt (hne s hs)
      rw [hd.hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffWithinAt hs)]
      have hw := hwronsk s hs0
      have hnum : deriv B s * y s - B s * deriv y s = 0 := by linarith
      rw [hnum, zero_div]
    have hdiff_on : DifferentiableOn ℝ (fun x => B x / y x) (Ioo a b) := fun s hs =>
      ((hB_diff s ⟨ha.trans hs.1.le, hs.2.le.trans hb⟩).div
        (hy_diff s ⟨ha.trans hs.1.le, hs.2.le.trans hb⟩) (hne s hs)).differentiableWithinAt
    have hconst : B t / y t = B m / y m := by
      have hderiv0 : ∀ s ∈ Ioo a b, deriv (fun x => B x / y x) s = 0 := fun s hs => by
        have h := hderiv_zero s hs
        rwa [derivWithin_of_isOpen isOpen_Ioo hs] at h
      exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff_on hderiv0 ht hm
    have hyt : y t ≠ 0 := hne t ht
    calc B t = (B t / y t) * y t := (div_mul_cancel₀ _ hyt).symm
      _ = (B m / y m) * y t := by rw [hconst]
  have hlim_ratio : ∀ s ∈ Icc (0 : ℝ) T, y s = 0 → deriv y s ≠ 0 →
      Tendsto (fun t => B t / y t) (𝓝[≠] s) (𝓝 (deriv B s / deriv y s)) := by
    intro s hs hys hy's
    have hBs : B s = 0 := hB_zero s hs hys hy's
    have hB_slope : Tendsto (slope B s) (𝓝[≠] s) (𝓝 (deriv B s)) :=
      hasDerivAt_iff_tendsto_slope.mp (hB_diff s hs).hasDerivAt
    have hy_slope : Tendsto (slope y s) (𝓝[≠] s) (𝓝 (deriv y s)) :=
      hasDerivAt_iff_tendsto_slope.mp (hy_diff s hs).hasDerivAt
    have hdiv := hB_slope.div hy_slope hy's
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hne : t - s ≠ 0 := sub_ne_zero.mpr ht
    change slope B s t / slope y s t = B t / y t
    rw [slope_def_field, slope_def_field, hBs, hys, sub_zero, sub_zero]
    exact div_div_div_cancel_right₀ hne (B t) (y t)
  have hc_left : ∀ a b c : ℝ, 0 ≤ a → a < b → b ≤ T →
      y a = 0 → deriv y a ≠ 0 → (∀ t ∈ Ioo a b, B t = c * y t) →
      (∀ t ∈ Ioo a b, y t ≠ 0) → c = deriv B a / deriv y a := by
    intro a b c ha hab hb hya hy'a hEq hne
    have hlim1 : Tendsto (fun t => B t / y t) (𝓝[>] a) (𝓝 (deriv B a / deriv y a)) :=
      (hlim_ratio a ⟨ha, hab.le.trans hb⟩ hya hy'a).mono_left
        (nhdsWithin_mono a (fun x hx => ne_of_gt hx))
    have hlim2 : Tendsto (fun t => B t / y t) (𝓝[>] a) (𝓝 c) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hab] with t ht
      rw [hEq t ht, mul_div_cancel_right₀ _ (hne t ht)]
    exact tendsto_nhds_unique hlim2 hlim1
  have hc_right : ∀ a b c : ℝ, 0 ≤ a → a < b → b ≤ T →
      y b = 0 → deriv y b ≠ 0 → (∀ t ∈ Ioo a b, B t = c * y t) →
      (∀ t ∈ Ioo a b, y t ≠ 0) → c = deriv B b / deriv y b := by
    intro a b c ha hab hb hyb hy'b hEq hne
    have hlim1 : Tendsto (fun t => B t / y t) (𝓝[<] b) (𝓝 (deriv B b / deriv y b)) :=
      (hlim_ratio b ⟨ha.trans hab.le, hb⟩ hyb hy'b).mono_left
        (nhdsWithin_mono b (fun x hx => ne_of_lt hx))
    have hlim2 : Tendsto (fun t => B t / y t) (𝓝[<] b) (𝓝 c) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hab] with t ht
      rw [hEq t ht, mul_div_cancel_right₀ _ (hne t ht)]
    exact tendsto_nhds_unique hlim2 hlim1
  let Zfin : Finset ℝ := hzeros_fin.toFinset
  have hmain : ∀ (S : Finset ℝ) (a : ℝ), 0 ≤ a → a < T →
      y a = 0 → deriv y a ≠ 0 → deriv B a / deriv y a = deriv B 0 →
      (∀ t ∈ Ioo a T, y t = 0 → t ∈ S) →
      ∀ t ∈ Icc a T, B t = deriv B 0 * y t := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro a ha haT hya hy'a hratio hcover
      by_cases hne : (S.filter (fun x => a < x ∧ x < T ∧ y x = 0)).Nonempty
      · let c := (S.filter (fun x => a < x ∧ x < T ∧ y x = 0)).min' hne
        have hc_mem := Finset.min'_mem _ hne
        have hc_S : c ∈ S := (Finset.mem_filter.mp hc_mem).1
        have hc_a : a < c := (Finset.mem_filter.mp hc_mem).2.1
        have hc_T : c < T := (Finset.mem_filter.mp hc_mem).2.2.1
        have hyc : y c = 0 := (Finset.mem_filter.mp hc_mem).2.2.2
        have hy'c : deriv y c ≠ 0 := hzeros_simple c ⟨lt_of_le_of_lt ha hc_a, hc_T⟩ hyc
        have hgap : ∀ t ∈ Ioo a c, y t ≠ 0 := by
          intro t ht hyt
          have htS : t ∈ S := hcover t ⟨ht.1, ht.2.trans hc_T⟩ hyt
          have hle : c ≤ t := Finset.min'_le _ t
            (Finset.mem_filter.mpr ⟨htS, ht.1, ht.2.trans hc_T, hyt⟩)
          linarith [ht.2]
        obtain ⟨k, hk⟩ := hconst_gap a c ha hc_a hc_T.le hgap
        have hk_left : k = deriv B a / deriv y a :=
          hc_left a c k ha hc_a hc_T.le hya hy'a hk hgap
        have hk_right : k = deriv B c / deriv y c :=
          hc_right a c k ha hc_a hc_T.le hyc hy'c hk hgap
        have hratio_c : deriv B c / deriv y c = deriv B 0 := by linarith
        have hright := ih (S.erase c) (Finset.erase_ssubset hc_S) c
          (ha.trans hc_a.le) hc_T hyc hy'c hratio_c
          (fun t ht hyt => Finset.mem_erase.mpr ⟨ne_of_gt ht.1, hcover t ⟨hc_a.trans ht.1, ht.2⟩ hyt⟩)
        intro t ht
        rcases lt_trichotomy t c with htc | rfl | hct
        · rcases eq_or_lt_of_le ht.1 with rfl | hat
          · rw [hya, mul_zero, hB_zero a ⟨ha, haT.le⟩ hya hy'a]
          · rw [hk t ⟨hat, htc⟩, hk_left, hratio]
        · exact hright c ⟨le_rfl, hc_T.le⟩
        · exact hright t ⟨hct.le, ht.2⟩
      · have hgap : ∀ t ∈ Ioo a T, y t ≠ 0 := by
          intro t ht hyt
          exact hne ⟨t, Finset.mem_filter.mpr ⟨hcover t ht hyt, ht.1, ht.2, hyt⟩⟩
        obtain ⟨k, hk⟩ := hconst_gap a T ha haT le_rfl hgap
        have hk_left : k = deriv B a / deriv y a :=
          hc_left a T k ha haT le_rfl hya hy'a hk hgap
        intro t ht
        rcases eq_or_lt_of_le ht.1 with rfl | hat
        · rw [hya, mul_zero, hB_zero a ⟨ha, haT.le⟩ hya hy'a]
        · rcases eq_or_lt_of_le ht.2 with ht_eq | htT
          · rw [ht_eq, hyT.1, mul_zero, hB_zero T ⟨hT.le, le_rfl⟩ hyT.1 hyT.2.2]
          · rw [hk t ⟨hat, htT⟩, hk_left, hratio]
  exact hmain Zfin 0 le_rfl hT hy0 (by rw [hy'0]; norm_num) (by rw [hy'0, div_one])
    (fun t ht hyt => hzeros_fin.mem_toFinset.mpr ⟨ht, hyt⟩)

/-- Helper: if `y(a) = 0, y(b) = 0`, `y ≠ 0` on `(a, b)`, `s * y'(a) > 0`, and `y'(b) ≠ 0`,
then `(-s) * y'(b) > 0`. -/
private theorem sign_flip_across_gap {a b s : ℝ} {y : ℝ → ℝ}
    (hab : a < b) (hs : s = 1 ∨ s = -1)
    (hy_cont : ContinuousOn y (Icc a b))
    (hya : y a = 0) (hda : DifferentiableAt ℝ y a) (hspos : 0 < s * deriv y a)
    (hyb : y b = 0) (hdb : DifferentiableAt ℝ y b) (hy'b : deriv y b ≠ 0)
    (hne : ∀ t ∈ Ioo a b, y t ≠ 0) :
    0 < (-s) * deriv y b := by
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hnear_a : ∃ t₁ ∈ Ioo a b, 0 < s * y t₁ := by
    have hslope : Tendsto (fun t => s * slope y a t) (𝓝[>] a) (𝓝 (s * deriv y a)) :=
      tendsto_const_nhds.mul
        ((hasDerivAt_iff_tendsto_slope.mp hda.hasDerivAt).mono_left
          (nhdsWithin_mono a fun x hx => ne_of_gt hx))
    have hev := (hslope.eventually (lt_mem_nhds hspos)).and (Ioo_mem_nhdsGT hab)
    obtain ⟨t₁, ht1_pos, ht1_ioo⟩ := hev.exists
    rw [slope_def_field, hya, sub_zero] at ht1_pos
    have hta : 0 < t₁ - a := sub_pos.mpr ht1_ioo.1
    refine ⟨t₁, ht1_ioo, ?_⟩
    have : 0 < s * y t₁ / (t₁ - a) := by simpa [mul_div_assoc] using ht1_pos
    exact (div_pos_iff_of_pos_right hta).mp this
  obtain ⟨t₁, ht1_ioo, ht1_pos⟩ := hnear_a
  have hpos_all : ∀ t ∈ Ioo a b, 0 < s * y t := by
    intro t ht
    by_contra hle
    push Not at hle
    have hlt : s * y t < 0 := lt_of_le_of_ne hle (fun h0 =>
      hne t ht ((mul_eq_zero.mp h0).resolve_left hs_ne))
    rcases le_or_gt t t₁ with htt1 | ht1t
    · have hcont' : ContinuousOn (fun x => s * y x) (Icc t t₁) :=
        continuousOn_const.mul (hy_cont.mono fun x hx =>
          ⟨ht.1.le.trans hx.1, hx.2.trans ht1_ioo.2.le⟩)
      obtain ⟨c, hc_mem, hcsy⟩ := intermediate_value_Icc htt1 hcont' ⟨hlt.le, ht1_pos.le⟩
      exact hne c ⟨lt_of_lt_of_le ht.1 hc_mem.1, lt_of_le_of_lt hc_mem.2 ht1_ioo.2⟩
        ((mul_eq_zero.mp hcsy).resolve_left hs_ne)
    · have hcont' : ContinuousOn (fun x => s * y x) (Icc t₁ t) :=
        continuousOn_const.mul (hy_cont.mono fun x hx =>
          ⟨ht1_ioo.1.le.trans hx.1, hx.2.trans ht.2.le⟩)
      obtain ⟨c, hc_mem, hcsy⟩ := intermediate_value_Icc' ht1t.le hcont' ⟨hlt.le, ht1_pos.le⟩
      exact hne c ⟨lt_of_lt_of_le ht1_ioo.1 hc_mem.1, lt_of_le_of_lt hc_mem.2 ht.2⟩
        ((mul_eq_zero.mp hcsy).resolve_left hs_ne)
  have hslope_b : Tendsto (fun t => s * slope y b t) (𝓝[<] b) (𝓝 (s * deriv y b)) :=
    tendsto_const_nhds.mul
      ((hasDerivAt_iff_tendsto_slope.mp hdb.hasDerivAt).mono_left
        (nhdsWithin_mono b fun x hx => ne_of_lt hx))
  have hle_b : s * deriv y b ≤ 0 := by
    apply le_of_tendsto hslope_b
    filter_upwards [Ioo_mem_nhdsLT hab] with t ht
    rw [slope_def_field, hyb, sub_zero]
    have : s * (y t / (t - b)) = (s * y t) / (t - b) := by ring
    rw [this]
    exact (div_neg_of_pos_of_neg (hpos_all t ht) (sub_neg.mpr ht.2)).le
  linarith [lt_of_le_of_ne hle_b (mul_ne_zero hs_ne hy'b)]

/-- At the `n`-th simple positive zero `T` of `y` (with `y(0) = 0, y'(0) > 0`),
the derivative has alternating sign `(-1)^n * y'(T) > 0`. -/
theorem sign_deriv_at_nth_zero
    {y : ℝ → ℝ} {n : ℕ} {T : ℝ}
    (hy0 : y 0 = 0) (hy'0 : 0 < deriv y 0)
    (hy_cont : ContinuousOn y (Icc (0 : ℝ) T))
    (hy_diff0 : DifferentiableAt ℝ y 0)
    (hnth : IsNthPositiveZero y n T) :
    0 < (-1 : ℝ) ^ n * deriv y T := by
  have hgen : ∀ (k : ℕ) (a s : ℝ),
      0 ≤ a → a < T →
      y a = 0 → DifferentiableAt ℝ y a → (s = 1 ∨ s = -1) → 0 < s * deriv y a →
      (∀ t ∈ Ioo a T, y t = 0 → DifferentiableAt ℝ y t ∧ deriv y t ≠ 0) →
      {t ∈ Ioo a T | y t = 0}.Finite →
      {t ∈ Ioo a T | y t = 0}.ncard = k →
      0 < (-1 : ℝ) ^ (k + 1) * s * deriv y T := by
    intro k
    induction k with
    | zero =>
      intro a s ha haT hya hda hs hspos _ hfin hcard
      have hempty : {t ∈ Ioo a T | y t = 0} = ∅ := (Set.ncard_eq_zero hfin).mp hcard
      have hne : ∀ t ∈ Ioo a T, y t ≠ 0 := by
        intro t ht hyt
        have : t ∈ ({t ∈ Ioo a T | y t = 0} : Set ℝ) := ⟨ht, hyt⟩
        rw [hempty] at this; exact this
      have hflip := sign_flip_across_gap haT hs
        (hy_cont.mono fun x hx => ⟨ha.trans hx.1, hx.2⟩)
        hya hda hspos hnth.2.2.1.1 hnth.2.2.1.2.1 hnth.2.2.1.2.2 hne
      simpa [pow_one] using hflip
    | succ k ih =>
      intro a s ha haT hya hda hs hspos hsimp hfin hcard
      let Z := hfin.toFinset
      have hZ_card : Z.card = k + 1 := by
        rw [← Set.ncard_eq_toFinset_card _ hfin, hcard]
      have hZ_ne : Z.Nonempty := Finset.card_pos.mp (by omega)
      let c := Z.min' hZ_ne
      have hc_mem : c ∈ {t ∈ Ioo a T | y t = 0} := hfin.mem_toFinset.mp (Finset.min'_mem Z hZ_ne)
      have hc_ioo : c ∈ Ioo a T := hc_mem.1
      have hyc : y c = 0 := hc_mem.2
      have ⟨hdc, hy'c⟩ := hsimp c hc_ioo hyc
      have hno_ac : ∀ t ∈ Ioo a c, y t ≠ 0 := by
        intro t ht hyt
        have htZ : t ∈ Z := hfin.mem_toFinset.mpr ⟨⟨ht.1, ht.2.trans hc_ioo.2⟩, hyt⟩
        have hle := Finset.min'_le Z t htZ
        linarith [ht.2]
      have hpos_ac : 0 < (-s) * deriv y c :=
        sign_flip_across_gap hc_ioo.1 hs
          (hy_cont.mono fun x hx => ⟨ha.trans hx.1, hx.2.trans hc_ioo.2.le⟩)
          hya hda hspos hyc hdc hy'c hno_ac
      have hset_eq : {t ∈ Ioo c T | y t = 0} = {t ∈ Ioo a T | y t = 0} \ {c} := by
        ext t
        simp only [mem_ofPred_eq, mem_Ioo, Set.mem_sdiff, mem_singleton_iff]
        constructor
        · rintro ⟨⟨hct, htT⟩, hyt⟩
          exact ⟨⟨⟨hc_ioo.1.trans hct, htT⟩, hyt⟩, ne_of_gt hct⟩
        · rintro ⟨⟨⟨hat, htT⟩, hyt⟩, hne_c⟩
          have htZ : t ∈ Z := hfin.mem_toFinset.mpr ⟨⟨hat, htT⟩, hyt⟩
          have hle := Finset.min'_le Z t htZ
          exact ⟨⟨lt_of_le_of_ne hle (Ne.symm hne_c), htT⟩, hyt⟩
      have hfin_c : {t ∈ Ioo c T | y t = 0}.Finite := by
        rw [hset_eq]; exact hfin.sdiff
      have hcard_c : {t ∈ Ioo c T | y t = 0}.ncard = k := by
        rw [hset_eq, Set.ncard_sdiff_singleton_of_mem hc_mem, hcard]
        omega
      have hneg_s : -s = 1 ∨ -s = -1 := by
        rcases hs with rfl | rfl
        · right; rfl
        · left; norm_num
      have hstep := ih c (-s) (ha.trans hc_ioo.1.le) hc_ioo.2 hyc hdc
        hneg_s hpos_ac (fun t ht hyt => hsimp t ⟨hc_ioo.1.trans ht.1, ht.2⟩ hyt) hfin_c hcard_c
      have hpow : (-1 : ℝ) ^ (k + 1 + 1) * s * deriv y T =
          (-1 : ℝ) ^ (k + 1) * (-s) * deriv y T := by
        rw [pow_succ]; ring
      rwa [hpow]
  have h1 := hgen (n - 1) 0 1 le_rfl hnth.2.1 hy0 hy_diff0 (Or.inl rfl)
    (by simpa using hy'0) hnth.2.2.2.1 hnth.2.2.2.2.1 hnth.2.2.2.2.2
  have hn : n - 1 + 1 = n := Nat.sub_add_cancel hnth.1
  rw [hn, mul_one] at h1
  exact h1

/-- Integration by parts for `y'' + K y = 0` with `y(0) = y(T) = 0`:
`∫_0^T K y^2 dt = ∫_0^T (y')^2 dt > 0` (when `y'(0) = 1` and `T > 0`). -/
theorem integral_K_y_sq_eq_deriv_sq
    {T : ℝ} (hT : 0 < T) {y K : ℝ → ℝ}
    (hy0 : y 0 = 0) (hy'0 : deriv y 0 = 1) (hyT : y T = 0)
    (hy_diff : ∀ t ∈ Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hy'_diff : ∀ t ∈ Icc (0 : ℝ) T, DifferentiableAt ℝ (deriv y) t)
    (hy'_cont : ContinuousOn (deriv y) (Icc (0 : ℝ) T))
    (hK_cont : ContinuousOn K (Icc (0 : ℝ) T))
    (hy_ode : ∀ t ∈ Icc (0 : ℝ) T, deriv (deriv y) t + K t * y t = 0) :
    (∫ t in (0 : ℝ)..T, K t * (y t) ^ 2) = (∫ t in (0 : ℝ)..T, (deriv y t) ^ 2) ∧
    0 < ∫ t in (0 : ℝ)..T, K t * (y t) ^ 2 := by
  have hy_cont : ContinuousOn y (Icc (0 : ℝ) T) :=
    fun t ht => (hy_diff t ht).continuousAt.continuousWithinAt
  have hKy2_int : IntervalIntegrable (fun t => K t * (y t) ^ 2) volume 0 T :=
    (hK_cont.mul (hy_cont.pow 2)).intervalIntegrable_of_Icc hT.le
  have hy'2_int : IntervalIntegrable (fun t => (deriv y t) ^ 2) volume 0 T :=
    (hy'_cont.pow 2).intervalIntegrable_of_Icc hT.le
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun s => y s * deriv y s) ((deriv y t) ^ 2 - K t * (y t) ^ 2) t := by
    intro t ht
    rw [uIcc_of_le hT.le] at ht
    have h1 := (hy_diff t ht).hasDerivAt.mul (hy'_diff t ht).hasDerivAt
    have h2 : deriv (deriv y) t = -(K t * y t) := by linarith [hy_ode t ht]
    convert h1 using 1
    rw [h2]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hy'2_int.sub hKy2_int)
  rw [hyT, hy0, zero_mul, zero_mul, sub_self, intervalIntegral.integral_sub hy'2_int hKy2_int] at hftc
  have heq : (∫ t in (0 : ℝ)..T, K t * (y t) ^ 2) = ∫ t in (0 : ℝ)..T, (deriv y t) ^ 2 := by
    linarith
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpos_0 : 0 < (deriv y 0) ^ 2 := by rw [hy'0]; norm_num
  exact intervalIntegral.integral_pos hT (hy'_cont.pow 2)
    (fun t _ => sq_nonneg _) ⟨0, ⟨le_rfl, hT.le⟩, hpos_0⟩

/-- Section 2 cusp transfer lemma: if `T'(θ) = M(θ) * F'(θ)` with `M` continuous and nowhere
zero, then zeros and simple zeros transfer directly from `F'` to `T'`, and `F' ≡ 0` makes
`T` constant. -/
theorem cusps_of_nonzero_multiplier
    {T M F : ℝ → ℝ}
    (hM_cont : Continuous M)
    (hM_ne : ∀ θ, M θ ≠ 0)
    (hT_diff : ∀ θ, DifferentiableAt ℝ T θ)
    (hT_eq : ∀ θ, deriv T θ = M θ * deriv F θ) :
    (∀ θ, deriv T θ = 0 ↔ deriv F θ = 0) ∧
    (∀ θ, deriv F θ = 0 → DifferentiableAt ℝ (deriv F) θ →
      HasDerivAt (deriv T) (M θ * deriv (deriv F) θ) θ) ∧
    ((∀ θ, deriv F θ = 0) → ∀ θ₁ θ₂, T θ₁ = T θ₂) := by
  refine ⟨fun θ => ?_, fun θ hF0 hF' => ?_, fun hF0 θ₁ θ₂ => ?_⟩
  · rw [hT_eq θ, mul_eq_zero, or_iff_right (hM_ne θ)]
  · rw [hasDerivAt_iff_tendsto_slope]
    have h0 : deriv T θ = 0 := by rw [hT_eq θ, hF0, mul_zero]
    have h1 := hasDerivAt_iff_tendsto_slope.mp hF'.hasDerivAt
    have hmul : Tendsto (fun φ => M φ * slope (deriv F) θ φ) (𝓝[≠] θ)
        (𝓝 (M θ * deriv (deriv F) θ)) :=
      (hM_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul h1
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with φ _
    simp only [slope_def_field, hT_eq φ, h0, hF0, sub_zero]
    ring
  · have hT0 : ∀ θ, deriv T θ = 0 := fun θ => by rw [hT_eq θ, hF0 θ, mul_zero]
    exact is_const_of_deriv_eq_zero (fun θ => hT_diff θ) hT0 θ₁ θ₂

/-- Diagonalization & 4 simple zeros for a `2 × 2` symmetric quadratic form on `S¹`:
`F(θ) = a * cos²θ + 2 * b * cos θ * sin θ + c * sin²θ`. -/
theorem four_simple_zeros_of_quadForm (a b c : ℝ) :
    let F : ℝ → ℝ := fun θ =>
      a * (Real.cos θ) ^ 2 + 2 * b * Real.cos θ * Real.sin θ + c * (Real.sin θ) ^ 2
    (∀ θ, HasDerivAt F (2 * b * Real.cos (2 * θ) - (a - c) * Real.sin (2 * θ)) θ) ∧
    (∀ θ, HasDerivAt (deriv F) (-2 * (a - c) * Real.cos (2 * θ) - 4 * b * Real.sin (2 * θ)) θ) ∧
    ((a ≠ c ∨ b ≠ 0) →
      {θ ∈ Ico (0 : ℝ) (2 * Real.pi) | deriv F θ = 0}.Finite ∧
      {θ ∈ Ico (0 : ℝ) (2 * Real.pi) | deriv F θ = 0}.ncard = 4 ∧
      (∀ θ, deriv F θ = 0 → deriv (deriv F) θ ≠ 0)) ∧
    ((a = c ∧ b = 0) → ∀ θ, deriv F θ = 0) := by
  intro F
  have hF_deriv : ∀ θ, HasDerivAt F (2 * b * Real.cos (2 * θ) - (a - c) * Real.sin (2 * θ)) θ := by
    intro θ
    have h1 := ((Real.hasDerivAt_cos θ).pow 2).const_mul a
    have h2 := ((Real.hasDerivAt_cos θ).mul (Real.hasDerivAt_sin θ)).const_mul (2 * b)
    have h3 := ((Real.hasDerivAt_sin θ).pow 2).const_mul c
    have hsum := (h1.add h2).add h3
    convert hsum using 1
    · ext x; dsimp [F]; ring
    · rw [Real.cos_two_mul, Real.sin_two_mul]
      have hcs := Real.cos_sq_add_sin_sq θ
      norm_num
      linear_combination 2 * b * hcs
  have hF'_eq : deriv F = fun θ => 2 * b * Real.cos (2 * θ) - (a - c) * Real.sin (2 * θ) :=
    funext fun θ => (hF_deriv θ).deriv
  have hF''_deriv : ∀ θ,
      HasDerivAt (deriv F) (-2 * (a - c) * Real.cos (2 * θ) - 4 * b * Real.sin (2 * θ)) θ := by
    intro θ
    rw [hF'_eq]
    have h2θ : HasDerivAt (fun x => 2 * x) 2 θ := by
      have := (hasDerivAt_id θ).const_mul (2 : ℝ)
      simpa using this
    have h1 := ((Real.hasDerivAt_cos (2 * θ)).comp θ h2θ).const_mul (2 * b)
    have h2 := ((Real.hasDerivAt_sin (2 * θ)).comp θ h2θ).const_mul (a - c)
    convert h1.sub h2 using 1
    · ext x; simp [Function.comp]
    · ring
  refine ⟨hF_deriv, hF''_deriv, fun hne => ?_, fun ⟨hac, hb⟩ θ => ?_⟩
  · let R : ℝ := Real.sqrt ((2 * b) ^ 2 + (a - c) ^ 2)
    have hR2 : 0 < (2 * b) ^ 2 + (a - c) ^ 2 := by
      rcases hne with hac | hb
      · have : 0 < (a - c) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hac)
        nlinarith [sq_nonneg (2 * b)]
      · have : 0 < (2 * b) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero (by norm_num) hb)
        nlinarith [sq_nonneg (a - c)]
    have hR : 0 < R := Real.sqrt_pos.mpr hR2
    have hsimple : ∀ θ, deriv F θ = 0 → deriv (deriv F) θ ≠ 0 := by
      intro θ h0 h00
      have h1 : 2 * b * Real.cos (2 * θ) - (a - c) * Real.sin (2 * θ) = 0 := by
        rwa [hF'_eq] at h0
      have h2 : -2 * (a - c) * Real.cos (2 * θ) - 4 * b * Real.sin (2 * θ) = 0 := by
        rwa [(hF''_deriv θ).deriv] at h00
      have hsq : (2 * b * Real.cos (2 * θ) - (a - c) * Real.sin (2 * θ)) ^ 2 +
          ((a - c) * Real.cos (2 * θ) + 2 * b * Real.sin (2 * θ)) ^ 2 =
          ((2 * b) ^ 2 + (a - c) ^ 2) * ((Real.cos (2 * θ)) ^ 2 + (Real.sin (2 * θ)) ^ 2) := by
        ring
      rw [Real.cos_sq_add_sin_sq, mul_one, h1] at hsq
      have h3 : (a - c) * Real.cos (2 * θ) + 2 * b * Real.sin (2 * θ) = 0 := by linarith
      rw [h3] at hsq
      nlinarith
    let z : ℂ := ⟨a - c, 2 * b⟩
    have hz_ne : z ≠ 0 := by
      intro hz0
      have hre : a - c = 0 := by simpa [z] using congrArg Complex.re hz0
      have him : 2 * b = 0 := by simpa [z] using congrArg Complex.im hz0
      rcases hne with hac | hb
      · exact hac (sub_eq_zero.mp hre)
      · exact hb (by linarith)
    have hnorm : ‖z‖ = R := by
      rw [Complex.norm_def, Complex.normSq_apply]
      dsimp [z, R]
      congr 1; ring
    have hcos_arg : Real.cos z.arg = (a - c) / R := by
      rw [← hnorm, Complex.cos_arg hz_ne]
    have hsin_arg : Real.sin z.arg = (2 * b) / R := by
      rw [← hnorm, Complex.sin_arg]
    have hF'_sin : ∀ θ, deriv F θ = R * Real.sin (z.arg - 2 * θ) := by
      intro θ
      rw [hF'_eq, Real.sin_sub, hsin_arg, hcos_arg]
      field_simp [hR.ne']
    let m0 : ℤ := ⌊z.arg / Real.pi⌋
    let ψ : ℝ := (z.arg - m0 * Real.pi) / 2
    have hψ_mem : ψ ∈ Ico (0 : ℝ) (Real.pi / 2) := by
      have h1 : (m0 : ℝ) ≤ z.arg / Real.pi := Int.floor_le _
      have h2 : z.arg / Real.pi < (m0 : ℝ) + 1 := Int.lt_floor_add_one _
      have hpi : 0 < Real.pi := Real.pi_pos
      have h1' : (m0 : ℝ) * Real.pi ≤ z.arg := (le_div_iff₀ hpi).mp h1
      have h2' : z.arg < ((m0 : ℝ) + 1) * Real.pi := (div_lt_iff₀ hpi).mp h2
      constructor <;> dsimp [ψ] <;> linarith
    have hzero_iff : ∀ θ, deriv F θ = 0 ↔ ∃ k : ℤ, θ = ψ + k * (Real.pi / 2) := by
      intro θ
      rw [hF'_sin θ, mul_eq_zero, or_iff_right hR.ne', Real.sin_eq_zero_iff]
      constructor
      · rintro ⟨n, hn⟩
        refine ⟨m0 - n, ?_⟩
        dsimp [ψ]
        push_cast
        linarith
      · rintro ⟨k, rfl⟩
        refine ⟨m0 - k, ?_⟩
        dsimp [ψ]
        push_cast
        linarith
    let S4 : Finset ℝ := {ψ, ψ + Real.pi / 2, ψ + Real.pi, ψ + 3 * Real.pi / 2}
    have hset_eq : {θ ∈ Ico (0 : ℝ) (2 * Real.pi) | deriv F θ = 0} = (S4 : Set ℝ) := by
      ext θ
      simp only [mem_ofPred_eq, mem_Ico, Finset.mem_coe, S4, Finset.mem_insert,
        Finset.mem_singleton]
      rw [hzero_iff]
      constructor
      · rintro ⟨⟨h0, h2pi⟩, ⟨k, rfl⟩⟩
        have hpi : 0 < Real.pi := Real.pi_pos
        have hk0 : (0 : ℤ) ≤ k := by
          by_contra hk
          push Not at hk
          have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
          nlinarith [hψ_mem.2]
        have hk4 : k < 4 := by
          by_contra hk
          push Not at hk
          have hk' : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          nlinarith [hψ_mem.1]
        have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hcases with rfl | rfl | rfl | rfl
        · left; simp
        · right; left; push_cast; ring
        · right; right; left; push_cast; ring
        · right; right; right; push_cast; ring
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨⟨hψ_mem.1, by linarith [hψ_mem.2, Real.pi_pos]⟩, ⟨0, by simp⟩⟩
        · exact ⟨⟨by linarith [hψ_mem.1, Real.pi_pos], by linarith [hψ_mem.2, Real.pi_pos]⟩,
            ⟨1, by push_cast; ring⟩⟩
        · exact ⟨⟨by linarith [hψ_mem.1, Real.pi_pos], by linarith [hψ_mem.2, Real.pi_pos]⟩,
            ⟨2, by push_cast; ring⟩⟩
        · exact ⟨⟨by linarith [hψ_mem.1, Real.pi_pos], by linarith [hψ_mem.2, Real.pi_pos]⟩,
            ⟨3, by push_cast; ring⟩⟩
    have hcard4 : S4.card = 4 := by
      have hpi : 0 < Real.pi := Real.pi_pos
      have h1 : ψ ∉ ({ψ + Real.pi / 2, ψ + Real.pi, ψ + 3 * Real.pi / 2} : Finset ℝ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h) <;> linarith
      have h2 : ψ + Real.pi / 2 ∉ ({ψ + Real.pi, ψ + 3 * Real.pi / 2} : Finset ℝ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h) <;> linarith
      have h3 : ψ + Real.pi ∉ ({ψ + 3 * Real.pi / 2} : Finset ℝ) := by
        simp only [Finset.mem_singleton]
        intro h; linarith
      dsimp [S4]
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
        Finset.card_insert_of_notMem h3, Finset.card_singleton]
    refine ⟨by rw [hset_eq]; exact S4.finite_toSet, ?_, hsimple⟩
    rw [hset_eq, Set.ncard_coe_finset, hcard4]
  · rw [hF'_eq, hac, hb]; simp

end CausticsLiouville
