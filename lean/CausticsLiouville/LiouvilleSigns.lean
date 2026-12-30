-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CausticsLiouville.Defs
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib

@[expose] public noncomputable section

open Set MeasureTheory Filter Topology

namespace CausticsLiouville

/-!
# Section 4.1: Quotient Sphere, Six Grid Critical Points, Analytic Gluing `P`, EPD PDE, and Sign Propagation
-/

/-- `liouvilleRel a b` is an equivalence relation on `ℝ × ℝ`. -/
theorem liouvilleRel_equiv (a b : ℝ) : Equivalence (liouvilleRel a b) := by
  constructor
  · intro p
    refine ⟨1, 0, 0, Or.inl rfl, ?_, ?_⟩ <;> simp
  · rintro p q ⟨s, m, n, hs, hx, hy⟩
    refine ⟨s, -s * m, -s * n, hs, ?_, ?_⟩
    · rw [hx]
      rcases hs with rfl | rfl <;> push_cast <;> ring
    · rw [hy]
      rcases hs with rfl | rfl <;> push_cast <;> ring
  · rintro p q r ⟨s, m, n, hs, hx, hy⟩ ⟨t, i, j, ht, hu, hv⟩
    refine ⟨t * s, t * m + i, t * n + j, ?_, ?_, ?_⟩
    · rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num
    · rw [hu, hx]
      push_cast
      ring
    · rw [hv, hy]
      push_cast
      ring

private lemma proj_surjective (D : LiouvilleSphereData) :
    Function.Surjective (liouvilleProj D) := by
  intro p
  refine Quot.inductionOn p ?_
  intro q
  exact ⟨q, rfl⟩

private lemma proj_rel (D : LiouvilleSphereData) (p q : ℝ × ℝ)
    (h : liouvilleProj D p = liouvilleProj D q) :
    liouvilleRel D.a D.b p q := by
  let r := liouvilleRel D.a D.b
  have he := liouvilleRel_equiv D.a D.b
  let f : LiouvilleSphere D → Prop :=
    Quot.lift (fun x => r p x) (by
      intro x y hxy
      apply propext
      exact ⟨fun hx => he.trans hx hxy, fun hy => he.trans hy (he.symm hxy)⟩)
  have hp : f (liouvilleProj D p) := he.refl p
  rw [h] at hp
  exact hp

private lemma proj_continuous (D : LiouvilleSphereData) :
    Continuous (liouvilleProj D) := by
  constructor
  intro s hs
  exact hs

private lemma periodic_reduction (a : ℝ) (ha : 0 < a) (x : ℝ) :
    ∃ m : ℤ, x - (m : ℝ) * a ∈ Ico (0 : ℝ) a := by
  let m : ℤ := ⌊x / a⌋
  have h₁ : (m : ℝ) ≤ x / a := Int.floor_le _
  have h₂ : x / a < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have h₃ := (le_div_iff₀ ha).mp h₁
  have h₄ := (div_lt_iff₀ ha).mp h₂
  exact ⟨m, sub_nonneg.mpr h₃, by linarith⟩

private lemma sphere_compact (D : LiouvilleSphereData) :
    CompactSpace (LiouvilleSphere D) := by
  let S := Icc (0 : ℝ) (2 * D.a) ×ˢ Icc (0 : ℝ) (2 * D.b)
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hi : liouvilleProj D '' S = univ := by
    apply eq_univ_of_forall
    intro p
    obtain ⟨⟨u, v⟩, rfl⟩ := proj_surjective D p
    obtain ⟨m, hm⟩ := periodic_reduction (2 * D.a) (by linarith [D.ha]) u
    obtain ⟨n, hn⟩ := periodic_reduction (2 * D.b) (by linarith [D.hb]) v
    refine ⟨(u - (m : ℝ) * (2 * D.a), v - (n : ℝ) * (2 * D.b)),
      ⟨⟨hm.1, hm.2.le⟩, ⟨hn.1, hn.2.le⟩⟩, ?_⟩
    apply Quot.sound
    refine ⟨1, m, n, Or.inl rfl, ?_, ?_⟩ <;> simp only [Int.cast_one] <;> ring
  have hc := hS.image (proj_continuous D)
  rw [hi] at hc
  exact ⟨hc⟩

private def circleGap (a x : ℝ) : ℝ :=
  Real.sin (x / (2 * a) * Real.pi) ^ 2

private lemma circleGap_nonneg (a x : ℝ) : 0 ≤ circleGap a x :=
  sq_nonneg _

private lemma circleGap_neg (a x : ℝ) : circleGap a (-x) = circleGap a x := by
  unfold circleGap
  rw [neg_div, neg_mul, Real.sin_neg, neg_sq]

private lemma circleGap_period (a : ℝ) (ha : 0 < a) (x : ℝ) (n : ℤ) :
    circleGap a (x + 2 * (n : ℝ) * a) = circleGap a x := by
  have hs : Real.sin ((n : ℝ) * Real.pi) = 0 := by
    apply Real.sin_eq_zero_iff.mpr
    exact ⟨n, rfl⟩
  have hc := Real.sin_sq_add_cos_sq ((n : ℝ) * Real.pi)
  rw [hs, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] at hc
  have he :
      (x + 2 * (n : ℝ) * a) / (2 * a) * Real.pi =
        x / (2 * a) * Real.pi + (n : ℝ) * Real.pi := by
    field_simp
    <;> ring
  unfold circleGap
  rw [he, Real.sin_add, hs, mul_zero, add_zero, mul_pow, hc, mul_one]

private lemma circleGap_zero (a : ℝ) (ha : 0 < a) (x : ℝ)
    (h : circleGap a x = 0) :
    ∃ n : ℤ, x = 2 * (n : ℝ) * a := by
  have hs : Real.sin (x / (2 * a) * Real.pi) = 0 :=
    sq_eq_zero_iff.mp h
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hs
  have he : x / (2 * a) * Real.pi = (n : ℝ) * Real.pi := by
    first | exact hn | exact hn.symm
  have hd := mul_right_cancel₀ Real.pi_ne_zero he
  have hx := (div_eq_iff (by positivity : 2 * a ≠ 0)).mp hd
  exact ⟨n, by linarith⟩

private def orbitGap (D : LiouvilleSphereData) (p q : ℝ × ℝ) : ℝ :=
  (circleGap D.a (q.1 - p.1) + circleGap D.b (q.2 - p.2)) *
  (circleGap D.a (q.1 + p.1) + circleGap D.b (q.2 + p.2))

private lemma orbitGap_continuous (D : LiouvilleSphereData) (p : ℝ × ℝ) :
    Continuous (orbitGap D p) := by
  unfold orbitGap circleGap
  fun_prop

private lemma orbitGap_invariant (D : LiouvilleSphereData) (p q r : ℝ × ℝ)
    (h : liouvilleRel D.a D.b q r) :
    orbitGap D p q = orbitGap D p r := by
  obtain ⟨s, m, n, hs, hx, hy⟩ := h
  unfold orbitGap
  rw [hx, hy]
  rcases hs with rfl | rfl
  · simp only [Int.cast_one, one_mul]
    rw [show q.1 + 2 * (m : ℝ) * D.a - p.1 =
          q.1 - p.1 + 2 * (m : ℝ) * D.a by ring,
        show q.2 + 2 * (n : ℝ) * D.b - p.2 =
          q.2 - p.2 + 2 * (n : ℝ) * D.b by ring,
        show q.1 + 2 * (m : ℝ) * D.a + p.1 =
          q.1 + p.1 + 2 * (m : ℝ) * D.a by ring,
        show q.2 + 2 * (n : ℝ) * D.b + p.2 =
          q.2 + p.2 + 2 * (n : ℝ) * D.b by ring,
        circleGap_period D.a D.ha, circleGap_period D.b D.hb,
        circleGap_period D.a D.ha, circleGap_period D.b D.hb]
  · simp only [Int.cast_neg, Int.cast_one, neg_one_mul]
    rw [show -q.1 + 2 * (m : ℝ) * D.a - p.1 =
          -(q.1 + p.1) + 2 * (m : ℝ) * D.a by ring,
        show -q.2 + 2 * (n : ℝ) * D.b - p.2 =
          -(q.2 + p.2) + 2 * (n : ℝ) * D.b by ring,
        show -q.1 + 2 * (m : ℝ) * D.a + p.1 =
          -(q.1 - p.1) + 2 * (m : ℝ) * D.a by ring,
        show -q.2 + 2 * (n : ℝ) * D.b + p.2 =
          -(q.2 - p.2) + 2 * (n : ℝ) * D.b by ring,
        circleGap_period D.a D.ha, circleGap_period D.b D.hb,
        circleGap_period D.a D.ha, circleGap_period D.b D.hb]
    simp only [circleGap_neg]
    ring

private lemma orbitGap_zero_rel (D : LiouvilleSphereData) (p q : ℝ × ℝ)
    (h : orbitGap D p q = 0) : liouvilleRel D.a D.b p q := by
  unfold orbitGap at h
  rcases mul_eq_zero.mp h with h | h
  · have hx : circleGap D.a (q.1 - p.1) = 0 := by
      linarith [circleGap_nonneg D.a (q.1 - p.1), circleGap_nonneg D.b (q.2 - p.2)]
    have hy : circleGap D.b (q.2 - p.2) = 0 := by
      linarith [circleGap_nonneg D.a (q.1 - p.1), circleGap_nonneg D.b (q.2 - p.2)]
    obtain ⟨m, hm⟩ := circleGap_zero D.a D.ha _ hx
    obtain ⟨n, hn⟩ := circleGap_zero D.b D.hb _ hy
    refine ⟨1, m, n, Or.inl rfl, ?_, ?_⟩ <;> simp only [Int.cast_one] <;> linarith
  · have hx : circleGap D.a (q.1 + p.1) = 0 := by
      linarith [circleGap_nonneg D.a (q.1 + p.1), circleGap_nonneg D.b (q.2 + p.2)]
    have hy : circleGap D.b (q.2 + p.2) = 0 := by
      linarith [circleGap_nonneg D.a (q.1 + p.1), circleGap_nonneg D.b (q.2 + p.2)]
    obtain ⟨m, hm⟩ := circleGap_zero D.a D.ha _ hx
    obtain ⟨n, hn⟩ := circleGap_zero D.b D.hb _ hy
    refine ⟨-1, m, n, Or.inr rfl, ?_, ?_⟩ <;>
      simp only [Int.cast_neg, Int.cast_one] <;> linarith

private lemma sphere_t2 (D : LiouvilleSphereData) :
    T2Space (LiouvilleSphere D) := by
  constructor
  intro x y hxy
  obtain ⟨p, rfl⟩ := proj_surjective D x
  obtain ⟨q, rfl⟩ := proj_surjective D y
  let f : LiouvilleSphere D → ℝ :=
    Quot.lift (orbitGap D p) (orbitGap_invariant D p)
  have hf : Continuous f := by
    constructor
    intro s hs
    exact hs.preimage (orbitGap_continuous D p)
  have hne : f (liouvilleProj D p) ≠ f (liouvilleProj D q) := by
    intro he
    change orbitGap D p p = orbitGap D p q at he
    have hz : orbitGap D p p = 0 := by
      simp [orbitGap, circleGap]
    have hr := orbitGap_zero_rel D p q (he.symm.trans hz)
    exact hxy (Quot.sound hr)
  obtain ⟨U, V, hU, hV, hp, hq, hd⟩ := t2_separation hne
  refine ⟨f ⁻¹' U, f ⁻¹' V, hU.preimage hf, hV.preimage hf, hp, hq, ?_⟩
  exact Set.disjoint_left.mpr fun _ hu hv => Set.disjoint_left.mp hd hu hv

/-- `LiouvilleSphere D` is compact and Hausdorff (`T2Space`). -/
theorem liouvilleSphere_compact_t2 (D : LiouvilleSphereData) :
    CompactSpace (LiouvilleSphere D) ∧ T2Space (LiouvilleSphere D) := by
  exact ⟨sphere_compact D, sphere_t2 D⟩

private lemma periodic_int_shift {f : ℝ → ℝ} {a : ℝ}
    (hp : ∀ x, f (x + a) = f x) (x : ℝ) (k : ℤ) :
    f (x + (k : ℝ) * a) = f x := by
  have h : Function.Periodic f a := hp
  simpa only [zsmul_eq_mul] using (h.zsmul k) x

private lemma even_periodic_invariant {f : ℝ → ℝ} {a : ℝ}
    (he : ∀ x, f (-x) = f x) (hp : ∀ x, f (x + a) = f x)
    (x : ℝ) (s m : ℤ) (hs : s = 1 ∨ s = -1) :
    f ((s : ℝ) * x + 2 * (m : ℝ) * a) = f x := by
  rw [show (s : ℝ) * x + 2 * (m : ℝ) * a =
      (s : ℝ) * x + ((2 * m : ℤ) : ℝ) * a by push_cast; ring,
    periodic_int_shift hp]
  rcases hs with rfl | rfl <;> simp [he]

private lemma reflected_deriv {f : ℝ → ℝ} {c : ℝ}
    (hf : Differentiable ℝ f) (he : ∀ x, f (c - x) = f x) (x : ℝ) :
    deriv f (c - x) = -deriv f x := by
  have hc : HasDerivAt (fun t : ℝ => c - t) (-1) x := by
    simpa using (hasDerivAt_id' x).const_sub c
  have h := (hf (c - x)).hasDerivAt.comp x hc
  have hh : HasDerivAt (fun t => f (c - t)) (deriv f (c - x) * (-1)) x := h
  rw [show (fun t => f (c - t)) = f from funext he] at hh
  have hd := hh.deriv
  linarith

private lemma reflected_second_deriv {f : ℝ → ℝ} {c : ℝ}
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (he : ∀ x, f (c - x) = f x) (x : ℝ) :
    deriv (deriv f) (c - x) = deriv (deriv f) x := by
  have hc : HasDerivAt (fun t : ℝ => c - t) (-1) x := by
    simpa using (hasDerivAt_id' x).const_sub c
  have h : HasDerivAt (fun t => deriv f (c - t))
      (deriv (deriv f) (c - x) * (-1)) x :=
    (hf' (c - x)).hasDerivAt.comp x hc
  rw [show (fun t => deriv f (c - t)) = (fun t => -deriv f t) from
    funext (reflected_deriv hf he)] at h
  have hd := h.unique (hf' x).hasDerivAt.neg
  linarith

private lemma reflected_center_zero {f : ℝ → ℝ} {c x : ℝ}
    (he : ∀ t, f (c - t) = f t) (hx : c - x = x) :
    deriv f x = 0 := by
  by_cases hd : DifferentiableAt ℝ f x
  · have hc : HasDerivAt (fun t : ℝ => c - t) (-1) x := by
      simpa using (hasDerivAt_id' x).const_sub c
    have hd' : DifferentiableAt ℝ f (c - x) := by rw [hx]; exact hd
    have h : HasDerivAt (fun t => f (c - t)) (deriv f (c - x) * (-1)) x :=
      hd'.hasDerivAt.comp x hc
    rw [show (fun t => f (c - t)) = f from funext he, hx] at h
    have hh := h.deriv
    linarith
  · exact deriv_zero_of_not_differentiableAt hd

private lemma analytic_diff_all {f : ℝ → ℝ} (ha : AnalyticOnNhd ℝ f univ) :
    Differentiable ℝ f :=
  fun x => (ha x (mem_univ x)).differentiableAt

private lemma analytic_deriv_diff_all {f : ℝ → ℝ} (ha : AnalyticOnNhd ℝ f univ) :
    Differentiable ℝ (deriv f) :=
  fun x => (ha x (mem_univ x)).deriv.differentiableAt

private lemma periodic_reflection {f : ℝ → ℝ} {a : ℝ}
    (he : ∀ x, f (-x) = f x) (hp : ∀ x, f (x + a) = f x)
    (k : ℤ) (x : ℝ) : f ((k : ℝ) * a - x) = f x := by
  rw [show (k : ℝ) * a - x = -x + (k : ℝ) * a by ring,
    periodic_int_shift hp, he]

private lemma periodic_odd_derivs {f : ℝ → ℝ} {a : ℝ}
    (ha : AnalyticOnNhd ℝ f univ)
    (he : ∀ x, f (-x) = f x) (hp : ∀ x, f (x + a) = f x)
    (k : ℤ) :
    deriv f (k * (a / 2)) = 0 ∧ deriv (deriv (deriv f)) (k * (a / 2)) = 0 := by
  have hr := periodic_reflection he hp k
  have hc : (k : ℝ) * a - k * (a / 2) = k * (a / 2) := by ring
  exact ⟨reflected_center_zero hr hc,
    reflected_center_zero
      (reflected_second_deriv (analytic_diff_all ha) (analytic_deriv_diff_all ha) hr) hc⟩

/-- `X` and `Y` are invariant under `liouvilleRel D.a D.b`, and `X', X'''` vanish at multiples
of `a / 2` (similarly `Y', Y'''` at multiples of `b / 2`). -/
theorem liouville_even_periodic_derivs (D : LiouvilleSphereData) :
    (∀ p₁ p₂, liouvilleRel D.a D.b p₁ p₂ → D.X p₁.1 = D.X p₂.1 ∧ D.Y p₁.2 = D.Y p₂.2) ∧
    (∀ k : ℤ, deriv D.X (k * (D.a / 2)) = 0) ∧
    (∀ k : ℤ, deriv D.Y (k * (D.b / 2)) = 0) ∧
    (∀ k : ℤ, deriv (deriv (deriv D.X)) (k * (D.a / 2)) = 0) ∧
    (∀ k : ℤ, deriv (deriv (deriv D.Y)) (k * (D.b / 2)) = 0) := by
  have hX := periodic_odd_derivs D.hX_anal D.hX_even D.hX_per
  have hY := periodic_odd_derivs D.hY_anal D.hY_even D.hY_per
  refine ⟨?_, fun k => (hX k).1, fun k => (hY k).1,
    fun k => (hX k).2, fun k => (hY k).2⟩
  rintro p q ⟨s, m, n, hs, hx, hy⟩
  rw [hx, hy]
  exact ⟨(even_periodic_invariant D.hX_even D.hX_per p.1 s m hs).symm,
    (even_periodic_invariant D.hY_even D.hY_per p.2 s n hs).symm⟩

private lemma curv_u_grid (D : LiouvilleSphereData) (k : ℤ) (v : ℝ) :
    deriv (fun t => liouvilleCurvRaw D t v) (k * (D.a / 2)) = 0 := by
  have hr := periodic_reflection D.hX_even D.hX_per k
  have hd := reflected_deriv (analytic_diff_all D.hX_anal) hr
  have hdd := reflected_second_deriv (analytic_diff_all D.hX_anal)
    (analytic_deriv_diff_all D.hX_anal) hr
  apply reflected_center_zero (c := (k : ℝ) * D.a)
  · intro t
    unfold liouvilleCurvRaw
    rw [hr, hd, hdd, neg_sq]
  · ring

private lemma curv_v_grid (D : LiouvilleSphereData) (u : ℝ) (k : ℤ) :
    deriv (fun t => liouvilleCurvRaw D u t) (k * (D.b / 2)) = 0 := by
  have hr := periodic_reflection D.hY_even D.hY_per k
  have hd := reflected_deriv (analytic_diff_all D.hY_anal) hr
  have hdd := reflected_second_deriv (analytic_diff_all D.hY_anal)
    (analytic_deriv_diff_all D.hY_anal) hr
  apply reflected_center_zero (c := (k : ℝ) * D.b)
  · intro t
    unfold liouvilleCurvRaw
    rw [hr, hd, hdd, neg_sq]
  · ring

private lemma branch_coordinates (D : LiouvilleSphereData) (u v : ℝ)
    (h : IsBranchPoint D (liouvilleProj D (u, v))) :
    (∃ m : ℤ, u = m * D.a) ∧ (∃ n : ℤ, v = n * D.b) := by
  obtain ⟨x, y, he, ⟨i, hi⟩, ⟨j, hj⟩⟩ := h
  obtain ⟨s, m, n, _, hx, hy⟩ := proj_rel D (x, y) (u, v) he
  change u = (s : ℝ) * x + 2 * (m : ℝ) * D.a at hx
  change v = (s : ℝ) * y + 2 * (n : ℝ) * D.b at hy
  refine ⟨⟨s * i + 2 * m, ?_⟩, ⟨s * j + 2 * n, ?_⟩⟩
  · rw [hx, hi]
    push_cast
    ring
  · rw [hy, hj]
    push_cast
    ring

private lemma no_period_inside {a x : ℝ} (ha : 0 < a) (hx : x ∈ Ioo (0 : ℝ) a) :
    ∀ k : ℤ, x ≠ k * a := by
  intro k hk
  have h₁ : (0 : ℝ) < (k : ℝ) := by
    apply (mul_lt_mul_iff_left₀ ha).mp
    simpa [← hk] using hx.1
  have h₂ : (k : ℝ) < 1 := by
    apply (mul_lt_mul_iff_left₀ ha).mp
    simpa [← hk] using hx.2
  have h₃ : (0 : ℤ) < k := by exact_mod_cast h₁
  have h₄ : k < (1 : ℤ) := by exact_mod_cast h₂
  omega

private lemma nonbranch_u (D : LiouvilleSphereData) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) D.a) (v : ℝ) :
    ¬ IsBranchPoint D (liouvilleProj D (u, v)) := by
  intro h
  obtain ⟨k, hk⟩ := (branch_coordinates D u v h).1
  exact no_period_inside D.ha hu k hk

private lemma nonbranch_v (D : LiouvilleSphereData) (u : ℝ) {v : ℝ}
    (hv : v ∈ Ioo (0 : ℝ) D.b) :
    ¬ IsBranchPoint D (liouvilleProj D (u, v)) := by
  intro h
  obtain ⟨k, hk⟩ := (branch_coordinates D u v h).2
  exact no_period_inside D.hb hv k hk

private def gridIndex : Fin 6 → ℤ × ℤ :=
  ![(1, 0), (1, 2), (0, 1), (2, 1), (1, 1), (1, 3)]

private def gridPoint (D : LiouvilleSphereData) (i : Fin 6) : LiouvilleSphere D :=
  liouvilleProj D
    (((gridIndex i).1 : ℝ) * (D.a / 2), ((gridIndex i).2 : ℝ) * (D.b / 2))

private lemma gridIndex_odd :
    ∀ i : Fin 6, (gridIndex i).1 % 2 = 1 ∨ (gridIndex i).2 % 2 = 1 := by
  decide

private lemma gridIndex_separated :
    ∀ i j : Fin 6,
      (((gridIndex j).1 % 4 = (gridIndex i).1 % 4 ∧
        (gridIndex j).2 % 4 = (gridIndex i).2 % 4) ∨
       ((gridIndex j).1 % 4 = (-(gridIndex i).1) % 4 ∧
        (gridIndex j).2 % 4 = (-(gridIndex i).2) % 4)) → i = j := by
  decide

private lemma grid_integer_eq {a : ℝ} (ha : 0 < a) {i j s m : ℤ}
    (h : (j : ℝ) * (a / 2) =
      (s : ℝ) * ((i : ℝ) * (a / 2)) + 2 * (m : ℝ) * a) :
    j = s * i + 4 * m := by
  have he : (j : ℝ) = (s : ℝ) * (i : ℝ) + 4 * (m : ℝ) := by
    apply mul_right_cancel₀ ha.ne'
    linarith
  exact_mod_cast he

private lemma gridPoint_injective (D : LiouvilleSphereData) :
    Function.Injective (gridPoint D) := by
  intro i j hij
  unfold gridPoint at hij
  obtain ⟨s, m, n, hs, hx, hy⟩ := proj_rel D _ _ hij
  have hx' := grid_integer_eq D.ha (i := (gridIndex i).1) (j := (gridIndex j).1)
    (s := s) (m := m) hx
  have hy' := grid_integer_eq D.hb (i := (gridIndex i).2) (j := (gridIndex j).2)
    (s := s) (m := n) hy
  apply gridIndex_separated i j
  rcases hs with rfl | rfl
  · simp only [one_mul] at hx' hy'
    left
    constructor <;> omega
  · simp only [neg_one_mul] at hx' hy'
    right
    constructor <;> omega

private lemma half_grid_even {a : ℝ} (ha : 0 < a) {i m : ℤ}
    (h : (i : ℝ) * (a / 2) = (m : ℝ) * a) : i = 2 * m := by
  have he : (i : ℝ) = 2 * (m : ℝ) := by
    apply mul_right_cancel₀ ha.ne'
    linarith
  exact_mod_cast he

private lemma gridPoint_nonbranch (D : LiouvilleSphereData) (i : Fin 6) :
    ¬ IsBranchPoint D (gridPoint D i) := by
  intro h
  unfold gridPoint at h
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := branch_coordinates D _ _ h
  have hx := half_grid_even D.ha hm
  have hy := half_grid_even D.hb hn
  have ho := gridIndex_odd i
  omega

private lemma gridPoint_critical (D : LiouvilleSphereData) (i : Fin 6) :
    IsCriticalPointK D (gridPoint D i) := by
  right
  refine ⟨gridPoint_nonbranch D i,
    ((gridIndex i).1 : ℝ) * (D.a / 2), ((gridIndex i).2 : ℝ) * (D.b / 2),
    rfl, curv_u_grid D _ _, curv_v_grid D _ _⟩

private lemma critical_grid_range (D : LiouvilleSphereData)
    (hSix : HasExactSixCriticalPoints D) :
    range (gridPoint D) = {p : LiouvilleSphere D | IsCriticalPointK D p} := by
  have hs : range (gridPoint D) ⊆ {p : LiouvilleSphere D | IsCriticalPointK D p} := by
    rintro _ ⟨i, rfl⟩
    exact gridPoint_critical D i
  have hc : (range (gridPoint D)).ncard = 6 := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofInjective _ (gridPoint_injective D))]
    simp
  exact Set.eq_of_subset_of_ncard_le hs (by rw [hc, hSix.2]) hSix.1

private lemma critical_grid_coords (D : LiouvilleSphereData)
    (hSix : HasExactSixCriticalPoints D) (u v : ℝ)
    (h : IsCriticalPointK D (liouvilleProj D (u, v))) :
    (∃ i : ℤ, u = i * (D.a / 2)) ∧ (∃ j : ℤ, v = j * (D.b / 2)) := by
  have hm : liouvilleProj D (u, v) ∈ range (gridPoint D) := by
    rw [critical_grid_range D hSix]
    exact h
  obtain ⟨i, hi⟩ := hm
  unfold gridPoint at hi
  obtain ⟨s, m, n, _, hx, hy⟩ := proj_rel D _ _ hi
  change u = (s : ℝ) * (((gridIndex i).1 : ℝ) * (D.a / 2)) +
    2 * (m : ℝ) * D.a at hx
  change v = (s : ℝ) * (((gridIndex i).2 : ℝ) * (D.b / 2)) +
    2 * (n : ℝ) * D.b at hy
  refine ⟨⟨s * (gridIndex i).1 + 4 * m, ?_⟩,
    ⟨s * (gridIndex i).2 + 4 * n, ?_⟩⟩
  · rw [hx]
    push_cast
    ring
  · rw [hy]
    push_cast
    ring

private lemma curv_u_nonzero (D : LiouvilleSphereData)
    (hSix : HasExactSixCriticalPoints D)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) (D.a / 2)) (v : ℝ)
    (hv : deriv (fun t => liouvilleCurvRaw D u t) v = 0) :
    deriv (fun t => liouvilleCurvRaw D t v) u ≠ 0 := by
  intro hz
  have hn := nonbranch_u D (u := u) ⟨hu.1, by linarith [hu.2, D.ha]⟩ v
  have hc : IsCriticalPointK D (liouvilleProj D (u, v)) :=
    Or.inr ⟨hn, u, v, rfl, hz, hv⟩
  obtain ⟨k, hk⟩ := (critical_grid_coords D hSix u v hc).1
  exact no_period_inside (by linarith [D.ha] : 0 < D.a / 2) hu k hk

private lemma curv_v_nonzero (D : LiouvilleSphereData)
    (hSix : HasExactSixCriticalPoints D)
    (u : ℝ) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) (D.b / 2))
    (hu : deriv (fun t => liouvilleCurvRaw D t v) u = 0) :
    deriv (fun t => liouvilleCurvRaw D u t) v ≠ 0 := by
  intro hz
  have hn := nonbranch_v D u (v := v) ⟨hv.1, by linarith [hv.2, D.hb]⟩
  have hc : IsCriticalPointK D (liouvilleProj D (u, v)) :=
    Or.inr ⟨hn, u, v, rfl, hu, hz⟩
  obtain ⟨k, hk⟩ := (critical_grid_coords D hSix u v hc).2
  exact no_period_inside (by linarith [D.hb] : 0 < D.b / 2) hv k hk

/-- **Six distinct grid critical points**:
the 6 non-branch half-period grid classes `(a/2, 0), (a/2, b), (0, b/2), (a, b/2), (a/2, b/2), (a/2, 3b/2)`
are pairwise distinct in `LiouvilleSphere D` and all satisfy `IsCriticalPointK D`.
Consequently, under `HasExactSixCriticalPoints D`, NO other point is a critical point of `K`:
- `liouvilleBranchLinearCoeff D ≠ 0`,
- `∀ u ∈ Ioo 0 (D.a / 2), deriv (fun u' => liouvilleCurvRaw D u' 0) u ≠ 0`,
- `∀ v ∈ Ioo 0 (D.b / 2), deriv (fun v' => liouvilleCurvRaw D 0 v') v ≠ 0`,
- `∀ u ∈ Ioo 0 (D.a / 2), deriv (fun u' => liouvilleCurvRaw D u' (D.b / 2)) u ≠ 0`. -/
theorem six_grid_points_exhaust_critical (D : LiouvilleSphereData)
    (hSix : HasExactSixCriticalPoints D) :
    liouvilleBranchLinearCoeff D ≠ 0 ∧
    (∀ u ∈ Ioo (0 : ℝ) (D.a / 2), deriv (fun u' => liouvilleCurvRaw D u' 0) u ≠ 0) ∧
    (∀ v ∈ Ioo (0 : ℝ) (D.b / 2), deriv (fun v' => liouvilleCurvRaw D 0 v') v ≠ 0) ∧
    (∀ u ∈ Ioo (0 : ℝ) (D.a / 2), deriv (fun u' => liouvilleCurvRaw D u' (D.b / 2)) u ≠ 0) ∧
    (∀ v ∈ Ioo (0 : ℝ) (D.b / 2), deriv (fun v' => liouvilleCurvRaw D (D.a / 2) v') v ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hz
    have hb : IsBranchPoint D (liouvilleProj D (0, 0)) :=
      ⟨0, 0, rfl, ⟨0, by simp⟩, ⟨0, by simp⟩⟩
    have hm : liouvilleProj D (0, 0) ∈ range (gridPoint D) := by
      rw [critical_grid_range D hSix]
      exact Or.inl ⟨hb, hz⟩
    obtain ⟨i, hi⟩ := hm
    apply gridPoint_nonbranch D i
    rw [hi]
    exact hb
  · intro u hu
    apply curv_u_nonzero D hSix hu
    simpa using curv_v_grid D u 0
  · intro v hv
    apply curv_v_nonzero D hSix 0 hv
    simpa using curv_u_grid D 0 v
  · intro u hu
    apply curv_u_nonzero D hSix hu
    simpa using curv_v_grid D u 1
  · intro v hv
    apply curv_v_nonzero D hSix _ hv
    simpa using curv_u_grid D 1 v

private lemma neg_deriv_right {g : ℝ → ℝ} {x b : ℝ}
    (hx : g x = 0) (hd : HasDerivAt g (deriv g x) x)
    (hn : deriv g x < 0) (hxb : x < b) :
    ∃ y ∈ Ioo x b, g y < 0 := by
  have ht := hasDerivAt_iff_tendsto_slope.mp hd
  have hs : Tendsto (slope g x) (𝓝[>] x) (𝓝 (deriv g x)) :=
    ht.mono_left (nhdsWithin_mono _ (show Ioi x ⊆ {x}ᶜ from
      fun _ h => ne_of_gt h))
  have he : ∀ᶠ y in 𝓝[>] x, slope g x y < 0 :=
    hs.eventually (gt_mem_nhds hn)
  have hl : ∀ᶠ y in 𝓝[>] x, x < y := self_mem_nhdsWithin
  have hr : ∀ᶠ y in 𝓝[>] x, y < b :=
    (eventually_lt_nhds hxb).filter_mono nhdsWithin_le_nhds
  obtain ⟨y, hy, hy₁, hy₂⟩ := (he.and (hl.and hr)).exists
  refine ⟨y, ⟨hy₁, hy₂⟩, ?_⟩
  rw [slope_def_field, hx, sub_zero] at hy
  have hh := (div_lt_iff₀ (sub_pos.mpr hy₁)).mp hy
  simpa using hh

private lemma neg_deriv_left {g : ℝ → ℝ} {x a : ℝ}
    (hx : g x = 0) (hd : HasDerivAt g (deriv g x) x)
    (hn : deriv g x < 0) (hax : a < x) :
    ∃ y ∈ Ioo a x, 0 < g y := by
  have ht := hasDerivAt_iff_tendsto_slope.mp hd
  have hs : Tendsto (slope g x) (𝓝[<] x) (𝓝 (deriv g x)) :=
    ht.mono_left (nhdsWithin_mono _ (show Iio x ⊆ {x}ᶜ from
      fun _ h => ne_of_lt h))
  have he : ∀ᶠ y in 𝓝[<] x, slope g x y < 0 :=
    hs.eventually (gt_mem_nhds hn)
  have hl : ∀ᶠ y in 𝓝[<] x, a < y :=
    (eventually_gt_nhds hax).filter_mono nhdsWithin_le_nhds
  have hr : ∀ᶠ y in 𝓝[<] x, y < x := self_mem_nhdsWithin
  obtain ⟨y, hy, hy₁, hy₂⟩ := (he.and (hl.and hr)).exists
  refine ⟨y, ⟨hy₁, hy₂⟩, ?_⟩
  rw [slope_def_field, hx, sub_zero] at hy
  have hh := (div_lt_iff_of_neg (sub_neg.mpr hy₂)).mp hy
  simpa using hh

private lemma positive_before_zero {g : ℝ → ℝ} {b : ℝ}
    (hg : Differentiable ℝ g) (hb : g b = 0)
    (hneg : ∀ x ∈ Ioc (0 : ℝ) b, g x = 0 → deriv g x < 0) :
    ∀ x ∈ Ioo (0 : ℝ) b, 0 < g x := by
  intro x hx
  by_contra! h
  obtain ⟨a, ha, han⟩ : ∃ a ∈ Ioo (0 : ℝ) b, g a < 0 := by
    rcases lt_or_eq_of_le h with h | h
    · exact ⟨x, hx, h⟩
    · obtain ⟨y, hy, hyn⟩ := neg_deriv_right h (hg x).hasDerivAt
        (hneg x ⟨hx.1, hx.2.le⟩ h) hx.2
      exact ⟨y, ⟨hx.1.trans hy.1, hy.2⟩, hyn⟩
  let S := Icc a b ∩ {t : ℝ | g t = 0}
  have hS : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_eq hg.continuous continuous_const)
  have hne : S.Nonempty := ⟨b, ⟨⟨ha.2.le, le_rfl⟩, hb⟩⟩
  obtain ⟨c, hc, hmin⟩ := hS.exists_isMinOn hne continuous_id.continuousOn
  have hcz : g c = 0 := hc.2
  have hac : a < c := by
    apply lt_of_le_of_ne hc.1.1
    intro he
    rw [he, hcz] at han
    exact lt_irrefl _ han
  have hdc := hneg c ⟨ha.1.trans hac, hc.1.2⟩ hcz
  obtain ⟨y, hy, hyp⟩ := neg_deriv_left hcz (hg c).hasDerivAt hdc hac
  obtain ⟨z, hz, hgz⟩ :=
    intermediate_value_Icc hy.1.le hg.continuous.continuousOn
      (show (0 : ℝ) ∈ Icc (g a) (g y) from ⟨han.le, hyp.le⟩)
  have hzS : z ∈ S := ⟨⟨hz.1, hz.2.trans (hy.2.le.trans hc.1.2)⟩, hgz⟩
  have hle : c ≤ z := hmin hzS
  exact (not_lt_of_ge hle) (hz.2.trans_lt hy.2)

private lemma even_periodic_max {f : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hf : Continuous f)
    (he : ∀ x, f (-x) = f x) (hp : ∀ x, f (x + a) = f x)
    (hd : ∀ x ∈ Ioo (0 : ℝ) (a / 2), 0 < deriv f x) :
    ∀ x, f x ≤ f (a / 2) := by
  have hm : StrictMonoOn f (Icc (0 : ℝ) (a / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hf.continuousOn
    rw [interior_Icc]
    exact hd
  intro x
  obtain ⟨m, hu⟩ := periodic_reduction a ha x
  let u := x - (m : ℝ) * a
  have hu₀ : 0 ≤ u := hu.1
  have hua : u < a := hu.2
  have heq : f x = f u := by
    have h := periodic_int_shift hp u m
    rw [show u + (m : ℝ) * a = x by dsimp [u]; ring] at h
    exact h
  rw [heq]
  have hmid : a / 2 ∈ Icc (0 : ℝ) (a / 2) := ⟨by linarith, le_rfl⟩
  by_cases h : u ≤ a / 2
  · exact hm.monotoneOn ⟨hu₀, h⟩ hmid h
  · have hr : f (a - u) = f u := by
      rw [show a - u = -u + a by ring, hp, he]
    rw [← hr]
    exact hm.monotoneOn ⟨by linarith, by linarith⟩ hmid (by linarith)

private lemma X_second_negative (D : LiouvilleSphereData)
    (hKpos : HasPositiveCurvature D) (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) D.a)
    (hz : deriv D.X u = 0) :
    deriv (deriv D.X) u < 0 := by
  have hy : deriv D.Y 0 = 0 := by
    simpa using (liouville_even_periodic_derivs D).2.2.1 0
  have hp := D.hX_pos u (no_period_inside D.ha hu)
  have hk := hKpos.2 u 0 (nonbranch_u D hu 0)
  unfold liouvilleCurvRaw at hk
  rw [hz, hy, D.hY_zero] at hk
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add, zero_div, zero_sub, sub_zero] at hk
  have hneg : (deriv (deriv D.X) u - deriv (deriv D.Y) 0) /
      (2 * D.X u ^ 2) < 0 := by linarith
  have h := (div_lt_iff₀ (by positivity : 0 < 2 * D.X u ^ 2)).mp hneg
  linarith [D.hY_quad]

private lemma Y_second_positive (D : LiouvilleSphereData)
    (hKpos : HasPositiveCurvature D) (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) D.b)
    (hz : deriv D.Y v = 0) :
    0 < deriv (deriv D.Y) v := by
  have hx : deriv D.X 0 = 0 := by
    simpa using (liouville_even_periodic_derivs D).2.1 0
  have hp := D.hY_neg v (no_period_inside D.hb hv)
  have hk := hKpos.2 0 v (nonbranch_v D 0 hv)
  unfold liouvilleCurvRaw at hk
  rw [hz, hx, D.hX_zero] at hk
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add, zero_div, zero_sub] at hk
  have hneg : (deriv (deriv D.X) 0 - deriv (deriv D.Y) v) /
      (2 * (-D.Y v) ^ 2) < 0 := by linarith
  have hn : 0 < -D.Y v := by linarith
  have h := (div_lt_iff₀ (by positivity : 0 < 2 * (-D.Y v) ^ 2)).mp hneg
  linarith [D.hX_quad]

/-- **Positive-curvature monotonicity of `X` and `Y` (Section 4.1)**:
under `HasPositiveCurvature D`, `X' > 0` on `(0, a/2)`, `X''(a/2) < 0` with `A = X(a/2) = max X`,
and `Y' < 0` on `(0, b/2)`, `Y''(b/2) > 0` with `-C = Y(b/2) = min Y`. -/
theorem pos_curv_XY_monotone (D : LiouvilleSphereData) (hKpos : HasPositiveCurvature D) :
    (∀ u ∈ Ioo (0 : ℝ) (D.a / 2), 0 < deriv D.X u) ∧
    deriv (deriv D.X) (D.a / 2) < 0 ∧
    (∀ u : ℝ, D.X u ≤ D.X (D.a / 2)) ∧
    (∀ v ∈ Ioo (0 : ℝ) (D.b / 2), deriv D.Y v < 0) ∧
    0 < deriv (deriv D.Y) (D.b / 2) ∧
    (∀ v : ℝ, D.Y (D.b / 2) ≤ D.Y v) := by
  have hx := analytic_diff_all D.hX_anal
  have hy := analytic_diff_all D.hY_anal
  have hx' := analytic_deriv_diff_all D.hX_anal
  have hy' := analytic_deriv_diff_all D.hY_anal
  have hza : deriv D.X (D.a / 2) = 0 := by
    simpa using (liouville_even_periodic_derivs D).2.1 1
  have hzb : deriv D.Y (D.b / 2) = 0 := by
    simpa using (liouville_even_periodic_derivs D).2.2.1 1
  have ha : D.a / 2 ∈ Ioo (0 : ℝ) D.a := by
    constructor <;> linarith [D.ha]
  have hb : D.b / 2 ∈ Ioo (0 : ℝ) D.b := by
    constructor <;> linarith [D.hb]
  have hpos : ∀ u ∈ Ioo (0 : ℝ) (D.a / 2), 0 < deriv D.X u := by
    apply positive_before_zero hx' hza
    intro u hu hz
    exact X_second_negative D hKpos u ⟨hu.1, hu.2.trans_lt ha.2⟩ hz
  let g : ℝ → ℝ := fun t => -deriv D.Y t
  have hg : Differentiable ℝ g := hy'.neg
  have hg' : ∀ t, deriv g t = -deriv (deriv D.Y) t :=
    fun t => (hy' t).hasDerivAt.neg.deriv
  have hg₀ : g (D.b / 2) = 0 := by simp [g, hzb]
  have hposg : ∀ v ∈ Ioo (0 : ℝ) (D.b / 2), 0 < g v := by
    apply positive_before_zero hg hg₀
    intro v hv hz
    have hz' : deriv D.Y v = 0 := neg_eq_zero.mp hz
    rw [hg']
    exact neg_neg_of_pos (Y_second_positive D hKpos v ⟨hv.1, hv.2.trans_lt hb.2⟩ hz')
  have hneg : ∀ v ∈ Ioo (0 : ℝ) (D.b / 2), deriv D.Y v < 0 := by
    intro v hv
    exact neg_pos.mp (hposg v hv)
  refine ⟨hpos, X_second_negative D hKpos _ ha hza,
    even_periodic_max D.ha hx.continuous D.hX_even D.hX_per hpos,
    hneg, Y_second_positive D hKpos _ hb hzb, ?_⟩
  have hmax : ∀ v, -D.Y v ≤ -D.Y (D.b / 2) := by
    apply even_periodic_max (f := fun t => -D.Y t) D.hb hy.continuous.neg
    · intro v
      rw [D.hY_even]
    · intro v
      rw [D.hY_per]
    · intro v hv
      change 0 < deriv (-D.Y) v
      rw [(hy v).hasDerivAt.neg.deriv]
      exact hposg v hv
  intro v
  exact neg_le_neg_iff.mp (hmax v)

private lemma germ_constant (D : LiouvilleSphereData) : D.germCoeff 0 = 0 := by
  have hs := D.hX_series 0 (by simpa using D.hR_pos)
  have ht : HasSum (fun k : ℕ => D.germCoeff k * (0 : ℝ) ^ (2 * k))
      (D.germCoeff 0) := by
    convert hasSum_single (α := ℝ) (0 : ℕ)
      (f := fun k : ℕ => D.germCoeff k * (0 : ℝ) ^ (2 * k)) (by
        intro k hk
        have hne : 2 * k ≠ 0 := Nat.mul_ne_zero (by decide) hk
        simp [hne]) using 1
    simp
  exact (ht.unique hs).trans D.hX_zero

private lemma analytic_scalar_sum (c : ℕ → ℝ) (r : ℝ) (hr : 0 < r)
    (hs : Summable (fun n : ℕ => c n * r ^ n)) :
    AnalyticAt ℝ (fun w : ℝ => ∑' n : ℕ, c n * w ^ n) 0 := by
  let p := FormalMultilinearSeries.ofScalars ℝ c
  let R : NNReal := ⟨r, hr.le⟩
  have hn : Summable (fun n : ℕ => ‖p n‖ * (R : ℝ) ^ n) := by
    change Summable (fun n : ℕ => ‖p n‖ * r ^ n)
    refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ hs.norm
    intro n
    have hle : ‖ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ‖ ≤ 1 := by
      first
      | exact le_of_eq (by rw [ContinuousMultilinearMap.norm_mkPiAlgebraFin])
      | exact le_of_eq (by rw [norm_mkPiAlgebraFin])
    change ‖c n • ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ‖ * r ^ n ≤
      ‖c n * r ^ n‖
    rw [norm_smul, norm_mul, norm_pow, Real.norm_of_nonneg hr.le]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (norm_nonneg _) hle) (by positivity)
  have hle : (R : ENNReal) ≤ p.radius := p.le_radius_of_summable hn
  have hR : 0 < R := hr
  have hp : 0 < p.radius := lt_of_lt_of_le (by exact_mod_cast hR) hle
  have he : p.sum = (fun w : ℝ => ∑' n : ℕ, c n * w ^ n) := by
    funext w
    unfold FormalMultilinearSeries.sum
    apply tsum_congr
    intro n
    simp [p, FormalMultilinearSeries.ofScalars,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply]
  rw [← he]
  exact (p.hasFPowerSeriesOnBall hp).analyticAt

private lemma analytic_power_tail (c : ℕ → ℝ) (r : ℝ) (hr : 0 < r)
    (hs : Summable (fun n : ℕ => c n * r ^ n)) :
    AnalyticAt ℝ (fun w : ℝ => ∑' n : ℕ, c (n + 2) * w ^ n) 0 := by
  apply analytic_scalar_sum (fun n => c (n + 2)) r hr
  have h := (summable_nat_add_iff 2).mpr hs
  apply (h.mul_right ((r ^ 2)⁻¹)).congr
  intro n
  rw [pow_add]
  field_simp

private lemma power_tail_identity (c : ℕ → ℝ) (hc : c 0 = 0) (w y : ℝ)
    (hs : HasSum (fun n : ℕ => c n * w ^ n) y) :
    y = w * (c 1 + w * (∑' n : ℕ, c (n + 2) * w ^ n)) := by
  have h := hs.summable.sum_add_tsum_nat_add 2
  rw [hs.tsum_eq] at h
  have ht : (∑' n : ℕ, c (n + 2) * w ^ (n + 2)) =
      (∑' n : ℕ, c (n + 2) * w ^ n) * w ^ 2 := by
    rw [← tsum_mul_right]
    apply tsum_congr
    intro n
    rw [pow_add]
    ring
  rw [← h, ht]
  simp [Finset.sum_range_succ, hc]
  <;> ring

private lemma germ_common_tail (D : LiouvilleSphereData) :
    ∃ J : ℝ → ℝ, AnalyticAt ℝ J 0 ∧
      (∀ᶠ u in 𝓝 (0 : ℝ),
        D.X u = u ^ 2 * (D.germCoeff 1 + u ^ 2 * J (u ^ 2))) ∧
      (∀ᶠ v in 𝓝 (0 : ℝ),
        D.Y v = (-v ^ 2) * (D.germCoeff 1 + (-v ^ 2) * J (-v ^ 2))) := by
  let J : ℝ → ℝ := fun w => ∑' n : ℕ, D.germCoeff (n + 2) * w ^ n
  have hc := germ_constant D
  have hr : 0 < D.germRadius / 2 := by linarith [D.hR_pos]
  have hs := D.hX_series (D.germRadius / 2) (by
    rw [abs_of_pos hr]
    linarith [D.hR_pos])
  have hs' : Summable (fun n : ℕ =>
      D.germCoeff n * ((D.germRadius / 2) ^ 2) ^ n) := by
    simpa only [pow_mul] using hs.summable
  have hJ : AnalyticAt ℝ J 0 :=
    analytic_power_tail D.germCoeff _ (by positivity) hs'
  have he : ∀ᶠ x in 𝓝 (0 : ℝ), |x| < D.germRadius := by
    exact (continuous_abs.continuousAt.eventually
      (gt_mem_nhds (by simpa using D.hR_pos : |(0 : ℝ)| < D.germRadius)))
  refine ⟨J, hJ, ?_, ?_⟩
  · filter_upwards [he] with u hu
    apply power_tail_identity D.germCoeff hc (u ^ 2)
    simpa only [pow_mul] using D.hX_series u hu
  · filter_upwards [he] with v hv
    apply power_tail_identity D.germCoeff hc (-v ^ 2)
    have h := D.hY_series v hv
    convert h using 1
    funext n
    rw [show -v ^ 2 = (-1 : ℝ) * v ^ 2 by ring, mul_pow, pow_mul]
    ring

private lemma square_composition_derivs (f F : ℝ → ℝ) (e : ℝ)
    (hf : ∀ᶠ t in 𝓝 (0 : ℝ), f t = F (e * t ^ 2))
    (hF : AnalyticAt ℝ F 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      f t = F (e * t ^ 2) ∧
      deriv f t = deriv F (e * t ^ 2) * (2 * e * t) ∧
      deriv (deriv f) t =
        deriv (deriv F) (e * t ^ 2) * (2 * e * t) ^ 2 +
          deriv F (e * t ^ 2) * (2 * e) := by
  have ht : Tendsto (fun t : ℝ => e * t ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using
      (show ContinuousAt (fun t : ℝ => e * t ^ 2) 0 from by fun_prop).tendsto
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), AnalyticAt ℝ F (e * t ^ 2) :=
    ht.eventually hF.eventually_analyticAt
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => e * s ^ 2) (2 * e * t) t := by
    intro t
    convert ((hasDerivAt_id' t).pow 2).const_mul e using 1
    norm_num
    <;> ring
  have hf' : ∀ᶠ t in 𝓝 (0 : ℝ),
      deriv f t = deriv F (e * t ^ 2) * (2 * e * t) := by
    filter_upwards [eventually_eventually_nhds.mpr hf, he] with t hft hFt
    have hloc : f =ᶠ[𝓝 t] (fun s => F (e * s ^ 2)) := hft
    rw [hloc.deriv_eq]
    exact (hFt.differentiableAt.hasDerivAt.comp t (hd t)).deriv
  filter_upwards [hf, hf', eventually_eventually_nhds.mpr hf', he]
    with t hft hft' hloc hFt
  refine ⟨hft, hft', ?_⟩
  have hloc' : deriv f =ᶠ[𝓝 t] (fun s => deriv F (e * s ^ 2) * (2 * e * s)) :=
    hloc
  rw [hloc'.deriv_eq]
  have hout : HasDerivAt (deriv F) (deriv (deriv F) (e * t ^ 2)) (e * t ^ 2) :=
    hFt.deriv.differentiableAt.hasDerivAt
  have h₁ := hout.comp t (hd t)
  have h₂ : HasDerivAt (fun s : ℝ => 2 * e * s) (2 * e) t := by
    simpa using (hasDerivAt_id' t).const_mul (2 * e)
  refine (h₁.mul h₂).deriv.trans ?_
  simp only [Function.comp_apply]
  ring

private lemma germ_quadratic (D : LiouvilleSphereData) :
    deriv (deriv D.X) 0 = 2 * D.germCoeff 1 ∧
    deriv (deriv D.Y) 0 = -2 * D.germCoeff 1 := by
  obtain ⟨J, hJ, hX, hY⟩ := germ_common_tail D
  let F : ℝ → ℝ := fun w => w * (D.germCoeff 1 + w * J w)
  have hF : AnalyticAt ℝ F 0 :=
    analyticAt_id.mul (analyticAt_const.add (analyticAt_id.mul hJ))
  have hF' : deriv F 0 = D.germCoeff 1 := by
    have h := (hasDerivAt_id' (0 : ℝ)).mul
      (((hasDerivAt_id' (0 : ℝ)).mul hJ.differentiableAt.hasDerivAt).const_add
        (D.germCoeff 1))
    refine h.deriv.trans ?_
    simp
  have hx : ∀ᶠ t in 𝓝 (0 : ℝ), D.X t = F (1 * t ^ 2) := by
    simpa [F] using hX
  have hy : ∀ᶠ t in 𝓝 (0 : ℝ), D.Y t = F (-1 * t ^ 2) := by
    simpa [F] using hY
  have hx' := (square_composition_derivs D.X F 1 hx hF).self_of_nhds
  have hy' := (square_composition_derivs D.Y F (-1) hy hF).self_of_nhds
  constructor
  · simpa [hF', mul_comm] using hx'.2.2
  · simpa [hF', mul_comm] using hy'.2.2

private lemma germ_axis_cancel (w c g j j' g' g'' : ℝ)
    (hw : w ≠ 0) (hg : g ≠ 0) (he : g = c + w * j)
    (hd : g' = j + w * j') :
    4 * w * (g + w * g') ^ 2 / (2 * (w * g) ^ 3) -
      ((2 * g' + w * g'') * (4 * w) + (g + w * g') * 2 + 2 * c) /
        (2 * (w * g) ^ 2) =
      (-g * j' + 2 * (g' ^ 2 - g * g'')) / g ^ 3 := by
  have hc : c = g - w * g' + w ^ 2 * j' := by
    rw [he, hd]
    ring
  rw [hc]
  field_simp
  <;> ring

private lemma germ_axis_extension (D : LiouvilleSphereData)
    (J : ℝ → ℝ) (hJ : AnalyticAt ℝ J 0)
    (hX : ∀ᶠ u in 𝓝 (0 : ℝ),
      D.X u = u ^ 2 * (D.germCoeff 1 + u ^ 2 * J (u ^ 2)))
    (hY : ∀ᶠ v in 𝓝 (0 : ℝ),
      D.Y v = (-v ^ 2) * (D.germCoeff 1 + (-v ^ 2) * J (-v ^ 2)))
    (hc : 0 < D.germCoeff 1) :
    ∃ H : ℝ → ℝ, DifferentiableAt ℝ H 0 ∧
      (∀ᶠ u in 𝓝[≠] (0 : ℝ), liouvilleCurvRaw D u 0 = H (u ^ 2)) ∧
      (∀ᶠ v in 𝓝[≠] (0 : ℝ), liouvilleCurvRaw D 0 v = H (-v ^ 2)) := by
  let c := D.germCoeff 1
  let G : ℝ → ℝ := fun w => c + w * J w
  let F : ℝ → ℝ := fun w => w * G w
  let H : ℝ → ℝ := fun w =>
    (-G w * deriv J w +
      2 * (deriv G w ^ 2 - G w * deriv (deriv G) w)) / G w ^ 3
  let B : ℝ → ℝ := fun w =>
    4 * w * deriv F w ^ 2 / (2 * F w ^ 3) -
      (deriv (deriv F) w * (4 * w) + deriv F w * 2 + 2 * c) / (2 * F w ^ 2)
  have hG : AnalyticAt ℝ G 0 :=
    analyticAt_const.add (analyticAt_id.mul hJ)
  have hF : AnalyticAt ℝ F 0 := analyticAt_id.mul hG
  have hG₀ : G 0 ≠ 0 := by simpa [G, c] using hc.ne'
  have hH : DifferentiableAt ℝ H 0 := by
    have hg := hG.differentiableAt
    have hg' := hG.deriv.differentiableAt
    have hg'' := hG.deriv.deriv.differentiableAt
    have hj' := hJ.deriv.differentiableAt
    exact ((hg.neg.mul hj').add
      (((hg'.pow 2).sub (hg.mul hg'')).const_mul 2)).div
        (hg.pow 3) (pow_ne_zero 3 hG₀)
  have hG' : ∀ᶠ w in 𝓝 (0 : ℝ), deriv G w = J w + w * deriv J w := by
    filter_upwards [hJ.eventually_analyticAt] with w hw
    have h := ((hasDerivAt_id' w).mul hw.differentiableAt.hasDerivAt).const_add c
    refine h.deriv.trans ?_
    ring
  have hF' : ∀ᶠ w in 𝓝 (0 : ℝ), deriv F w = G w + w * deriv G w := by
    filter_upwards [hG.eventually_analyticAt] with w hw
    refine ((hasDerivAt_id' w).mul hw.differentiableAt.hasDerivAt).deriv.trans ?_
    ring
  have hF'' : ∀ᶠ w in 𝓝 (0 : ℝ),
      deriv (deriv F) w = 2 * deriv G w + w * deriv (deriv G) w := by
    filter_upwards [eventually_eventually_nhds.mpr hF', hG.eventually_analyticAt]
      with w hw ha
    have he : deriv F =ᶠ[𝓝 w] (fun t => G t + t * deriv G t) := hw
    rw [he.deriv_eq]
    have h := ha.differentiableAt.hasDerivAt.add
      ((hasDerivAt_id' w).mul ha.deriv.differentiableAt.hasDerivAt)
    refine h.deriv.trans ?_
    ring
  have hBH : ∀ᶠ w in 𝓝 (0 : ℝ), w ≠ 0 → B w = H w := by
    filter_upwards [hG', hF', hF'', hG.continuousAt.eventually_ne hG₀]
      with w hj hf hf' hg hw
    dsimp only [B, H]
    rw [hf, hf']
    exact germ_axis_cancel w c (G w) (J w) (deriv J w) (deriv G w)
      (deriv (deriv G) w) hw hg rfl hj
  have hx : ∀ᶠ t in 𝓝 (0 : ℝ), D.X t = F (1 * t ^ 2) := by
    simpa [F, G, c] using hX
  have hy : ∀ᶠ t in 𝓝 (0 : ℝ), D.Y t = F (-1 * t ^ 2) := by
    simpa [F, G, c] using hY
  have hx' := square_composition_derivs D.X F 1 hx hF
  have hy' := square_composition_derivs D.Y F (-1) hy hF
  have h₁ : deriv D.X 0 = 0 := by
    simpa using (liouville_even_periodic_derivs D).2.1 0
  have h₂ : deriv D.Y 0 = 0 := by
    simpa using (liouville_even_periodic_derivs D).2.2.1 0
  obtain ⟨hxx, hyy⟩ := germ_quadratic D
  change deriv (deriv D.X) 0 = 2 * c at hxx
  change deriv (deriv D.Y) 0 = -2 * c at hyy
  have hp : Tendsto (fun t : ℝ => t ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (show ContinuousAt (fun t : ℝ => t ^ 2) 0 from by fun_prop).tendsto
  have hm : Tendsto (fun t : ℝ => -t ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using hp.neg
  refine ⟨H, hH, ?_, ?_⟩
  · filter_upwards [hx'.filter_mono nhdsWithin_le_nhds,
      (hp.eventually hBH).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with u hu hb hn
    have hn' : u ≠ 0 := hn
    rw [← hb (pow_ne_zero 2 hn')]
    simp only [one_mul, mul_one] at hu
    unfold liouvilleCurvRaw
    rw [hu.1, hu.2.1, hu.2.2, h₂, hyy, D.hY_zero]
    simp only [sub_zero, B]
    ring
  · filter_upwards [hy'.filter_mono nhdsWithin_le_nhds,
      (hm.eventually hBH).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with v hv hb hn
    have hn' : v ≠ 0 := hn
    rw [← hb (neg_ne_zero.mpr (pow_ne_zero 2 hn'))]
    simp only [neg_one_mul, mul_neg_one] at hv
    unfold liouvilleCurvRaw
    rw [hv.1, hv.2.1, hv.2.2, h₁, hxx, D.hX_zero]
    simp only [zero_sub, neg_sq, B]
    rw [show (-F (-v ^ 2)) ^ 3 = -(F (-v ^ 2) ^ 3) by ring,
      mul_neg, div_neg]
    ring

private lemma tendsto_sq_punctured :
    Tendsto (fun t : ℝ => t ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Tendsto (fun t : ℝ => t ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using (show ContinuousAt (fun t : ℝ => t ^ 2) 0 from by fun_prop).tendsto
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hn : t ≠ 0 := ht
    exact pow_ne_zero 2 hn

private lemma tendsto_neg_sq_punctured :
    Tendsto (fun t : ℝ => -t ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Tendsto (fun t : ℝ => -t ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using (show ContinuousAt (fun t : ℝ => -t ^ 2) 0 from by fun_prop).tendsto
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hn : t ≠ 0 := ht
    exact neg_ne_zero.mpr (pow_ne_zero 2 hn)

/-- **Branch germ expansion at `(0, 0)`**:
from `hX_series` and `hY_series` (`Y(v) = X(iv)`), `germCoeff 0 = 0`, `germCoeff 1 = X''(0)/2 > 0`,
`Y''(0) = -X''(0)`, and `K(u, 0)` and `K(0, v)` have finite limits `liouvilleBranchCurv D` with
opposite leading linear terms `± liouvilleBranchLinearCoeff D` as `u, v → 0`! -/
theorem branch_germ_opposite_signs (D : LiouvilleSphereData) :
    D.germCoeff 0 = 0 ∧
    0 < D.germCoeff 1 ∧
    deriv (deriv D.Y) 0 = -(deriv (deriv D.X) 0) ∧
    Tendsto (fun u => liouvilleCurvRaw D u 0) (𝓝[≠] (0 : ℝ)) (𝓝 (liouvilleBranchCurv D)) ∧
    Tendsto (fun v => liouvilleCurvRaw D 0 v) (𝓝[≠] (0 : ℝ)) (𝓝 (liouvilleBranchCurv D)) ∧
    Tendsto (fun u => (liouvilleCurvRaw D u 0 - liouvilleBranchCurv D) / u ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (liouvilleBranchLinearCoeff D)) ∧
    Tendsto (fun v => (liouvilleCurvRaw D 0 v - liouvilleBranchCurv D) / v ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (-(liouvilleBranchLinearCoeff D))) := by
  obtain ⟨hx, hy⟩ := germ_quadratic D
  have hc : 0 < D.germCoeff 1 := by linarith [D.hX_quad]
  obtain ⟨J, hJ, hX, hY⟩ := germ_common_tail D
  obtain ⟨H, hH, hu, hv⟩ := germ_axis_extension D J hJ hX hY hc
  have hp := tendsto_sq_punctured
  have hm := tendsto_neg_sq_punctured
  have h₁ : Tendsto (fun u => liouvilleCurvRaw D u 0) (𝓝[≠] (0 : ℝ)) (𝓝 (H 0)) := by
    have ht := hH.continuousAt.tendsto.comp (hp.mono_right nhdsWithin_le_nhds)
    apply ht.congr'
    filter_upwards [hu] with u he
    exact he.symm
  have h₂ : Tendsto (fun v => liouvilleCurvRaw D 0 v) (𝓝[≠] (0 : ℝ)) (𝓝 (H 0)) := by
    have ht := hH.continuousAt.tendsto.comp (hm.mono_right nhdsWithin_le_nhds)
    apply ht.congr'
    filter_upwards [hv] with v he
    exact he.symm
  have hb : liouvilleBranchCurv D = H 0 := h₁.limUnder_eq
  have hs : Tendsto (slope H 0) (𝓝[≠] (0 : ℝ)) (𝓝 (deriv H 0)) :=
    hasDerivAt_iff_tendsto_slope.mp hH.hasDerivAt
  have h₃ : Tendsto (fun u => (liouvilleCurvRaw D u 0 - liouvilleBranchCurv D) / u ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (deriv H 0)) := by
    apply (hs.comp hp).congr'
    filter_upwards [hu] with u huu
    simp only [Function.comp_apply, slope_def_field, sub_zero, huu, hb]
  have h₄ : Tendsto (fun v => (liouvilleCurvRaw D 0 v - liouvilleBranchCurv D) / v ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (-deriv H 0)) := by
    apply (hs.comp hm).neg.congr'
    filter_upwards [hv] with v hvv
    simp only [Function.comp_apply, slope_def_field, sub_zero, hvv, hb, div_neg, neg_neg]
  have hl : liouvilleBranchLinearCoeff D = deriv H 0 := h₃.limUnder_eq
  refine ⟨germ_constant D, hc, by linarith, ?_, ?_, ?_, ?_⟩
  · rw [hb]
    exact h₁
  · rw [hb]
    exact h₂
  · rw [hl]
    exact h₃
  · rw [hl]
    exact h₄

private def kernelRegular (D : LiouvilleSphereData) (A C : ℝ) (k : ℝ → ℝ → ℝ) : Prop :=
  (∀ u v : ℝ, ¬ IsBranchPoint D (liouvilleProj D (u, v)) →
    k (D.X u) (D.Y v) = liouvilleCurvRaw D u v) ∧
  k 0 0 = liouvilleBranchCurv D ∧
  (∀ x ∈ Icc (0 : ℝ) A, ∀ z ∈ Icc (-C) (0 : ℝ),
    DifferentiableAt ℝ (fun x' => k x' z) x ∧
    DifferentiableAt ℝ (fun z' => k x z') z ∧
    DifferentiableAt ℝ (fun z' => deriv (fun x' => k x' z') x) z ∧
    DifferentiableAt ℝ (fun x' => deriv (fun z' => k x' z') z) x ∧
    (x - z) * deriv (fun z' => deriv (fun x' => k x' z') x) z =
      2 * (deriv (fun x' => k x' z) x - deriv (fun z' => k x z') z) ∧
    deriv (fun z' => deriv (fun x' => k x' z') x) z =
      deriv (fun x' => deriv (fun z' => k x' z') z) x) ∧
  ContinuousOn (fun q : ℝ × ℝ => deriv (fun x' => k x' q.2) q.1)
    (Icc (0 : ℝ) A ×ˢ Icc (-C) (0 : ℝ)) ∧
  ContinuousOn (fun q : ℝ × ℝ => deriv (fun z' => k q.1 z') q.2)
    (Icc (0 : ℝ) A ×ˢ Icc (-C) (0 : ℝ)) ∧
  ContinuousOn (fun q : ℝ × ℝ => deriv (fun z' => deriv (fun x' => k x' z') q.1) q.2)
    (Icc (0 : ℝ) A ×ˢ Icc (-C) (0 : ℝ))

private lemma even_analytic_square (g : ℝ → ℝ) (hg : AnalyticAt ℝ g 0)
    (he : ∀ t, g (-t) = g t) :
    ∃ F : ℝ → ℝ, AnalyticAt ℝ F 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), g t = F (t ^ 2) := by
  obtain ⟨p, hp⟩ := hg
  let c : ℕ → ℝ := fun n => p n (fun _ => 1)
  have hterm (t : ℝ) (n : ℕ) :
      p n (fun _ => t) = c n * t ^ n := by
    have hv : (fun _ : Fin n => t) = (fun _ : Fin n => t • (1 : ℝ)) := by
      funext i
      simp
    rw [hv]
    first
    | rw [ContinuousMultilinearMap.map_smul_univ]
      simp [c, smul_eq_mul, mul_comm]
    | change (p n).toMultilinearMap (fun _ => t • (1 : ℝ)) = _
      rw [MultilinearMap.map_smul_univ]
      simp [c, smul_eq_mul, mul_comm]
  have hs : ∀ᶠ t in 𝓝 (0 : ℝ), HasSum (fun n => c n * t ^ n) (g t) := by
    have h : ∀ᶠ t in 𝓝 (0 : ℝ),
        HasSum (fun n => p n (fun _ => t)) (g (0 + t)) := by
      first
      | exact hp.eventually_hasSum
      | obtain ⟨r, hr⟩ := hp
        first
        | filter_upwards [Metric.eball_mem_nhds (0 : ℝ) hr.r_pos] with t ht
          exact hr.hasSum ht
        | filter_upwards [EMetric.ball_mem_nhds (0 : ℝ) hr.r_pos] with t ht
          exact hr.hasSum ht
    filter_upwards [h] with t ht
    simpa only [hterm, zero_add] using ht
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (show ContinuousAt (fun t : ℝ => -t) 0 from by fun_prop).tendsto
  let d : ℕ → ℝ := fun n => c (2 * n)
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasSum (fun n => d n * (t ^ 2) ^ n) (g t) := by
    filter_upwards [hs, hn.eventually hs] with t ht ht'
    let b : ℕ → ℝ := fun n =>
      (c n * t ^ n + c n * (-t) ^ n) * (2 : ℝ)⁻¹
    have hb : HasSum b (g t) := by
      have h := (ht.add ht').mul_right ((2 : ℝ)⁻¹)
      rw [he, show (g t + g t) * (2 : ℝ)⁻¹ = g t by ring] at h
      exact h
    let i : ℕ → ℕ := fun k => 2 * k
    have hi : Function.Injective i := by
      intro j k hjk
      change 2 * j = 2 * k at hjk
      omega
    have hz : ∀ n ∉ range i, b n = 0 := by
      intro n hni
      have hne : n ≠ 2 * (n / 2) := fun h => hni ⟨n / 2, h.symm⟩
      have hodd : n = 2 * (n / 2) + 1 := by omega
      rw [hodd]
      dsimp only [b]
      rw [pow_succ t (2 * (n / 2)), pow_succ (-t) (2 * (n / 2)),
        pow_mul, pow_mul, neg_sq]
      ring
    have hbi : HasSum (b ∘ i) (g t) := (hi.hasSum_iff hz).mpr hb
    convert hbi using 1
    funext n
    simp only [Function.comp_apply, b, i, d, pow_mul, neg_sq]
    ring
  have hd' := hd.filter_mono
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, ht'⟩ := (hd'.and hpos).exists
  refine ⟨fun w => ∑' n : ℕ, d n * w ^ n,
    analytic_scalar_sum d (t ^ 2) (by positivity) ht.summable, ?_⟩
  filter_upwards [hd] with u hu
  exact hu.tsum_eq.symm

private lemma endpoint_energy (f : ℝ → ℝ) (b : ℝ)
    (ha : AnalyticOnNhd ℝ f univ)
    (he : ∀ t, f (b + -t) = f (b + t))
    (hd : deriv (deriv f) b ≠ 0) :
    ∃ Q : ℝ → ℝ, AnalyticAt ℝ Q (f b) ∧
      ∀ᶠ t in 𝓝 b, Q (f t) = deriv f t ^ 2 := by
  let g : ℝ → ℝ := fun t => f (b + t)
  have hg : AnalyticAt ℝ g 0 := by
    have hi : AnalyticAt ℝ (fun t : ℝ => b + t) 0 :=
      analyticAt_const.add analyticAt_id
    exact (ha (b + 0) (mem_univ _)).comp hi
  have hg' (t : ℝ) : deriv g t = deriv f (b + t) := by
    have h : HasDerivAt g (deriv f (b + t) * 1) t :=
      (analytic_diff_all ha (b + t)).hasDerivAt.comp t
        ((hasDerivAt_id' t).const_add b)
    simpa using h.deriv
  have hg'' : deriv (deriv g) 0 = deriv (deriv f) b := by
    rw [show deriv g = (fun t => deriv f (b + t)) from funext hg']
    have h : HasDerivAt (fun t => deriv f (b + t))
        (deriv (deriv f) (b + 0) * 1) 0 :=
      (analytic_deriv_diff_all ha (b + 0)).hasDerivAt.comp 0
        ((hasDerivAt_id' (0 : ℝ)).const_add b)
    simpa using h.deriv
  obtain ⟨F, hF, hfg⟩ := even_analytic_square g hg he
  have hF₀ : F 0 = f b := by
    simpa [g] using hfg.self_of_nhds.symm
  have hcomp : ∀ᶠ t in 𝓝 (0 : ℝ), g t = F (1 * t ^ 2) := by
    simpa only [one_mul] using hfg
  have hj := square_composition_derivs g F 1 hcomp hF
  have hF' : deriv F 0 ≠ 0 := by
    intro hz
    have h := hj.self_of_nhds.2.2
    apply hd
    rw [← hg'']
    simpa [hz] using h
  let inv := hF.hasStrictDerivAt.localInverse _ _ _ hF'
  have hi : AnalyticAt ℝ inv (F 0) := hF.analyticAt_localInverse hF'
  have hleft : ∀ᶠ w in 𝓝 (0 : ℝ), inv (F w) = w := by
    first
    | exact HasStrictDerivAt.eventually_left_inverse ..
    | exact HasStrictFDerivAt.eventually_left_inverse ..
  let L : ℝ → ℝ := fun w => 4 * w * deriv F w ^ 2
  have hL : AnalyticAt ℝ L 0 :=
    (analyticAt_const.mul analyticAt_id).mul (hF.deriv.pow 2)
  have hQ : AnalyticAt ℝ (L ∘ inv) (f b) := by
    rw [← hF₀]
    have hh : AnalyticAt ℝ L (inv (F 0)) := by
      rw [hleft.self_of_nhds]
      exact hL
    exact hh.comp hi
  have hs : Tendsto (fun t : ℝ => t ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (show ContinuousAt (fun t : ℝ => t ^ 2) 0 from by fun_prop).tendsto
  have hloc : ∀ᶠ t in 𝓝 (0 : ℝ),
      (L ∘ inv) (f (b + t)) = deriv f (b + t) ^ 2 := by
    filter_upwards [hj, hs.eventually hleft] with t ht ht'
    simp only [one_mul, mul_one] at ht
    change (L ∘ inv) (g t) = deriv f (b + t) ^ 2
    rw [← hg', ht.1, ht.2.1, Function.comp_apply, ht']
    dsimp only [L]
    ring
  have ht : Tendsto (fun t : ℝ => t - b) (𝓝 b) (𝓝 0) := by
    simpa using (show ContinuousAt (fun t : ℝ => t - b) b from by fun_prop).tendsto
  refine ⟨L ∘ inv, hQ, ?_⟩
  filter_upwards [ht.eventually hloc] with t h
  rw [show b + (t - b) = t by ring] at h
  exact h

private lemma half_period_cover {a : ℝ} (ha : 0 < a) (H : ℝ → Prop)
    (hr : ∀ (k : ℤ) (x : ℝ), H ((k : ℝ) * a - x) → H x)
    (hh : ∀ x ∈ Icc (0 : ℝ) (a / 2), H x) :
    ∀ x, H x := by
  intro x
  obtain ⟨m, hm⟩ := periodic_reduction a ha x
  by_cases h : x - (m : ℝ) * a ≤ a / 2
  · apply hr 0
    apply hr (-m)
    rw [show ((-m : ℤ) : ℝ) * a - (((0 : ℤ) : ℝ) * a - x) =
      x - (m : ℝ) * a by push_cast; ring]
    exact hh _ ⟨hm.1, h⟩
  · apply hr (m + 1)
    apply hh
    push_cast
    constructor <;> linarith [hm.2]

private lemma increasing_energy (f : ℝ → ℝ) (a : ℝ)
    (ha : 0 < a) (han : AnalyticOnNhd ℝ f univ)
    (he : ∀ t, f (-t) = f t) (hp : ∀ t, f (t + a) = f t)
    (h₀ : f 0 = 0)
    (hd : ∀ t ∈ Ioo (0 : ℝ) (a / 2), 0 < deriv f t)
    (hdd : deriv (deriv f) (a / 2) ≠ 0) :
    ∃ R : ℝ → ℝ, AnalyticOnNhd ℝ R (Ioc (0 : ℝ) (f (a / 2))) ∧
      ∀ t, 0 ≤ f t ∧ f t ≤ f (a / 2) ∧ R (f t) = deriv f t ^ 2 := by
  classical
  let b := a / 2
  have hb : 0 < b := by dsimp [b]; linarith
  have hf := (analytic_diff_all han).continuous
  have hm : StrictMonoOn f (Icc (0 : ℝ) b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hf.continuousOn
    rw [interior_Icc]
    exact hd
  have hsym : ∀ t, f (b + -t) = f (b + t) := by
    intro t
    have h := periodic_reflection he hp 1 (b + t)
    rw [show ((1 : ℤ) : ℝ) * a - (b + t) = b + -t by
      dsimp [b]; push_cast; ring] at h
    exact h
  obtain ⟨Q, hQ, hloc⟩ := endpoint_energy f b han hsym hdd
  let R : ℝ → ℝ := fun x =>
    if f b < x then Q x else
      if h : ∃ t ∈ Icc (0 : ℝ) b, f t = x then deriv f h.choose ^ 2 else 0
  have hb' : b ∈ Icc (0 : ℝ) b := ⟨hb.le, le_rfl⟩
  have hfit : ∀ t ∈ Icc (0 : ℝ) b, R (f t) = deriv f t ^ 2 := by
    intro t ht
    have hw : ∃ s ∈ Icc (0 : ℝ) b, f s = f t := ⟨t, ht, rfl⟩
    have hle := hm.monotoneOn ht hb' ht.2
    dsimp only [R]
    rw [if_neg (not_lt.mpr hle), dif_pos hw,
      hm.injOn hw.choose_spec.1 ht hw.choose_spec.2]
  have hend : AnalyticAt ℝ R (f b) := by
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hloc
    let c := max 0 (b - δ / 2)
    have hc₀ : 0 ≤ c := le_max_left _ _
    have hc : c < b := max_lt hb (by linarith)
    have hc' : b - δ / 2 ≤ c := le_max_right _ _
    have hlt := hm (show c ∈ Icc (0 : ℝ) b from ⟨hc₀, hc.le⟩) hb' hc
    apply hQ.congr
    filter_upwards [eventually_gt_nhds hlt] with x hx
    by_cases h : f b < x
    · simp [R, h]
    · obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc hc.le hf.continuousOn
        (show x ∈ Icc (f c) (f b) from ⟨hx.le, le_of_not_gt h⟩)
      have htδ : t ∈ Metric.ball b δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.1, ht.2]
      rw [← ht', hfit t ⟨hc₀.trans ht.1, ht.2⟩]
      exact hball htδ
  refine ⟨R, ?_, ?_⟩
  · intro x hx
    rcases eq_or_lt_of_le hx.2 with h | h
    · rw [h]
      exact hend
    · obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc hb.le hf.continuousOn
        (show x ∈ Icc (f 0) (f b) from ⟨by rw [h₀]; exact hx.1.le, h.le⟩)
      have ht₀ : 0 < t := by
        apply lt_of_le_of_ne ht.1
        intro heq
        rw [← heq, h₀] at ht'
        exact hx.1.ne ht'
      have htb : t < b := by
        apply lt_of_le_of_ne ht.2
        intro heq
        rw [heq] at ht'
        exact h.ne ht'.symm
      have htI : t ∈ Ioo (0 : ℝ) b := ⟨ht₀, htb⟩
      rw [← ht']
      apply (analyticAt_comp_iff_of_deriv_ne_zero
        (g := R) (han t (mem_univ _)) (hd t htI).ne').mp
      apply ((han t (mem_univ _)).deriv.pow 2).congr
      filter_upwards [isOpen_Ioo.mem_nhds htI] with s hs
      exact (hfit s ⟨hs.1.le, hs.2.le⟩).symm
  · apply half_period_cover ha
      (fun t => 0 ≤ f t ∧ f t ≤ f (a / 2) ∧ R (f t) = deriv f t ^ 2)
    · intro k x hx
      have hr := periodic_reflection he hp k
      have hr' := reflected_deriv (analytic_diff_all han) hr
      rw [hr, hr', neg_sq] at hx
      exact hx
    · intro t ht
      have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) b := ⟨le_rfl, hb.le⟩
      have hle := hm.monotoneOn hzero ht ht.1
      rw [h₀] at hle
      exact ⟨hle, hm.monotoneOn ht hb' ht.2, hfit t ht⟩

private lemma energy_at_origin (D : LiouvilleSphereData) (P : ℝ → ℝ)
    (hPX : ∀ u, P (D.X u) = deriv D.X u ^ 2)
    (hPY : ∀ v, P (D.Y v) = -(deriv D.Y v ^ 2)) :
    AnalyticAt ℝ P 0 := by
  obtain ⟨J, hJ, hX, hY⟩ := germ_common_tail D
  let F : ℝ → ℝ := fun w => w * (D.germCoeff 1 + w * J w)
  have hF : AnalyticAt ℝ F 0 :=
    analyticAt_id.mul (analyticAt_const.add (analyticAt_id.mul hJ))
  have hF₀ : F 0 = 0 := by simp [F]
  have hF' : deriv F 0 = D.germCoeff 1 := by
    have h := (hasDerivAt_id' (0 : ℝ)).mul
      (((hasDerivAt_id' (0 : ℝ)).mul hJ.differentiableAt.hasDerivAt).const_add
        (D.germCoeff 1))
    refine h.deriv.trans ?_
    simp
  have hne : deriv F 0 ≠ 0 := by
    rw [hF']
    exact (branch_germ_opposite_signs D).2.1.ne'
  have hx : ∀ᶠ t in 𝓝 (0 : ℝ), D.X t = F (1 * t ^ 2) := by
    simpa [F] using hX
  have hy : ∀ᶠ t in 𝓝 (0 : ℝ), D.Y t = F (-1 * t ^ 2) := by
    simpa [F] using hY
  have hx' := square_composition_derivs D.X F 1 hx hF
  have hy' := square_composition_derivs D.Y F (-1) hy hF
  have hs : Tendsto Real.sqrt (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa using Real.continuous_sqrt.tendsto (0 : ℝ)
  have hsn : Tendsto (fun w : ℝ => Real.sqrt (-w)) (𝓝 0) (𝓝 0) := by
    have hn : Tendsto (fun w : ℝ => -w) (𝓝 0) (𝓝 0) := by
      simpa using (show ContinuousAt (fun w : ℝ => -w) 0 from by fun_prop).tendsto
    exact hs.comp hn
  have hA : AnalyticAt ℝ (fun w => 4 * w * deriv F w ^ 2) 0 :=
    (analyticAt_const.mul analyticAt_id).mul (hF.deriv.pow 2)
  have hPF : AnalyticAt ℝ (P ∘ F) 0 := by
    apply hA.congr
    filter_upwards [hs.eventually hx', hsn.eventually hy'] with w hwx hwy
    change 4 * w * deriv F w ^ 2 = P (F w)
    rcases le_total 0 w with hw | hw
    · simp only [one_mul, mul_one, Real.sq_sqrt hw] at hwx
      rw [← hwx.1, hPX, hwx.2.1]
      simp only [mul_pow, Real.sq_sqrt hw]
      ring
    · have hw' := neg_nonneg.mpr hw
      simp only [neg_one_mul, mul_neg_one, Real.sq_sqrt hw', neg_neg] at hwy
      rw [← hwy.1, hPY, hwy.2.1]
      simp only [mul_pow, Real.sq_sqrt hw']
      ring
  have h := (analyticAt_comp_iff_of_deriv_ne_zero (g := P) hF hne).mp hPF
  rw [hF₀] at h
  exact h

private lemma energy_derivative (f P : ℝ → ℝ) (a e : ℝ)
    (ha : 0 < a) (han : AnalyticOnNhd ℝ f univ)
    (he : ∀ t, f (-t) = f t) (hp : ∀ t, f (t + a) = f t)
    (hd : ∀ t ∈ Ioo (0 : ℝ) (a / 2), deriv f t ≠ 0)
    (hP : ∀ t, AnalyticAt ℝ P (f t))
    (hfit : ∀ t, P (f t) = e * deriv f t ^ 2) :
    ∀ t, deriv P (f t) = 2 * e * deriv (deriv f) t := by
  have hf := analytic_diff_all han
  have hf' := analytic_deriv_diff_all han
  have hreg : ∀ t ∈ Ioo (0 : ℝ) (a / 2),
      deriv P (f t) = 2 * e * deriv (deriv f) t := by
    intro t ht
    have h₁ := (hP t).differentiableAt.hasDerivAt.comp t (hf t).hasDerivAt
    have h₂ := ((hf' t).hasDerivAt.pow 2).const_mul e
    rw [show P ∘ f = (fun s => e * deriv f s ^ 2) from funext hfit] at h₁
    have h := h₁.unique h₂
    apply mul_right_cancel₀ (hd t ht)
    norm_num at h
    linarith only [h]
  have hc₁ : Continuous (fun t => deriv P (f t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hP t).deriv.continuousAt.comp (hf t).continuousAt
  have hc₂ : Continuous (deriv (deriv f)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (han t (mem_univ _)).deriv.deriv.continuousAt
  have hclosed : IsClosed {t | deriv P (f t) = 2 * e * deriv (deriv f) t} :=
    isClosed_eq hc₁ (continuous_const.mul hc₂)
  have hsub : Ioo (0 : ℝ) (a / 2) ⊆
      {t | deriv P (f t) = 2 * e * deriv (deriv f) t} :=
    fun t ht => hreg t ht
  have hcl := closure_minimal hsub hclosed
  rw [closure_Ioo (by linarith : (0 : ℝ) ≠ a / 2)] at hcl
  apply half_period_cover ha
    (fun t => deriv P (f t) = 2 * e * deriv (deriv f) t)
  · intro k x hx
    have hr := periodic_reflection he hp k
    rw [hr, reflected_second_deriv hf hf' hr] at hx
    exact hx
  · exact fun t ht => hcl ht

private lemma energy_profile_exists (D : LiouvilleSphereData)
    (hX : ∀ u ∈ Ioo (0 : ℝ) (D.a / 2), 0 < deriv D.X u)
    (hXa : deriv (deriv D.X) (D.a / 2) < 0)
    (hY : ∀ v ∈ Ioo (0 : ℝ) (D.b / 2), deriv D.Y v < 0)
    (hYb : 0 < deriv (deriv D.Y) (D.b / 2)) :
    ∃ P : ℝ → ℝ,
      AnalyticOnNhd ℝ P (Icc (D.Y (D.b / 2)) (D.X (D.a / 2))) ∧
      (∀ u, P (D.X u) = deriv D.X u ^ 2 ∧
        deriv P (D.X u) = 2 * deriv (deriv D.X) u) ∧
      (∀ v, P (D.Y v) = -(deriv D.Y v ^ 2) ∧
        deriv P (D.Y v) = -2 * deriv (deriv D.Y) v) := by
  obtain ⟨R, hRa, hR⟩ := increasing_energy D.X D.a D.ha D.hX_anal
    D.hX_even D.hX_per D.hX_zero hX hXa.ne
  let g : ℝ → ℝ := fun t => -D.Y t
  have hga : AnalyticOnNhd ℝ g univ :=
    fun t ht => (D.hY_anal t ht).neg
  have hgd : ∀ t, deriv g t = -deriv D.Y t :=
    fun t => (analytic_diff_all D.hY_anal t).hasDerivAt.neg.deriv
  have hgdd : ∀ t, deriv (deriv g) t = -deriv (deriv D.Y) t := by
    intro t
    rw [show deriv g = -deriv D.Y from funext hgd]
    exact (analytic_deriv_diff_all D.hY_anal t).hasDerivAt.neg.deriv
  have hge : ∀ t, g (-t) = g t := by
    intro t
    simp only [g, D.hY_even]
  have hgp : ∀ t, g (t + D.b) = g t := by
    intro t
    simp only [g, D.hY_per]
  have hg₀ : g 0 = 0 := by simp [g, D.hY_zero]
  have hgpos : ∀ t ∈ Ioo (0 : ℝ) (D.b / 2), 0 < deriv g t := by
    intro t ht
    rw [hgd]
    exact neg_pos.mpr (hY t ht)
  have hg₂ : deriv (deriv g) (D.b / 2) ≠ 0 := by
    rw [hgdd]
    exact neg_ne_zero.mpr hYb.ne'
  obtain ⟨S, hSa, hS⟩ := increasing_energy g D.b D.hb hga hge hgp hg₀ hgpos hg₂
  have hx₀ : deriv D.X 0 = 0 := by
    simpa using (liouville_even_periodic_derivs D).2.1 0
  have hy₀ : deriv D.Y 0 = 0 := by
    simpa using (liouville_even_periodic_derivs D).2.2.1 0
  have hR₀ : R 0 = 0 := by
    simpa [D.hX_zero, hx₀] using (hR 0).2.2
  have hS₀ : S 0 = 0 := by
    simpa [hg₀, hgd, hy₀] using (hS 0).2.2
  let P : ℝ → ℝ := fun x => if x < 0 then -S (-x) else R x
  have hneg : ∀ x : ℝ, x ≤ 0 → P x = -S (-x) := by
    intro x hx
    rcases eq_or_lt_of_le hx with h | h
    · subst x
      simp [P, hR₀, hS₀]
    · simp [P, h]
  have hPX : ∀ u, P (D.X u) = deriv D.X u ^ 2 := by
    intro u
    dsimp only [P]
    rw [if_neg (not_lt.mpr (hR u).1)]
    exact (hR u).2.2
  have hPY : ∀ v, P (D.Y v) = -(deriv D.Y v ^ 2) := by
    intro v
    have hv : D.Y v ≤ 0 := neg_nonneg.mp (hS v).1
    rw [hneg _ hv]
    have h := (hS v).2.2
    rw [hgd, neg_sq] at h
    exact congrArg Neg.neg h
  have hP₀ := energy_at_origin D P hPX hPY
  have hPa : AnalyticOnNhd ℝ P (Icc (D.Y (D.b / 2)) (D.X (D.a / 2))) := by
    intro x hx
    rcases lt_trichotomy x 0 with hn | hz | hp
    · have hs : AnalyticAt ℝ S (-x) :=
        hSa (-x) ⟨neg_pos.mpr hn, neg_le_neg hx.1⟩
      have hi : AnalyticAt ℝ (fun t : ℝ => -t) x := analyticAt_id.neg
      have hh : AnalyticAt ℝ (fun t => -S (-t)) x := (hs.comp hi).neg
      apply hh.congr
      filter_upwards [eventually_lt_nhds hn] with t ht
      exact (hneg t ht.le).symm
    · rw [hz]
      exact hP₀
    · apply (hRa x ⟨hp, hx.2⟩).congr
      filter_upwards [eventually_gt_nhds hp] with t ht
      simp [P, not_lt.mpr ht.le]
  have hYle : ∀ t, D.Y t ≤ 0 := fun t => neg_nonneg.mp (hS t).1
  have hYmin : ∀ t, D.Y (D.b / 2) ≤ D.Y t :=
    fun t => neg_le_neg_iff.mp (hS t).2.1
  have hPaX : ∀ t, AnalyticAt ℝ P (D.X t) :=
    fun t => hPa _ ⟨(hYle _).trans (hR t).1, (hR t).2.1⟩
  have hPaY : ∀ t, AnalyticAt ℝ P (D.Y t) :=
    fun t => hPa _ ⟨hYmin t, (hYle t).trans (hR _).1⟩
  have hdx := energy_derivative D.X P D.a 1 D.ha D.hX_anal D.hX_even D.hX_per
    (fun t ht => (hX t ht).ne') hPaX (by simpa using hPX)
  have hdy := energy_derivative D.Y P D.b (-1) D.hb D.hY_anal D.hY_even D.hY_per
    (fun t ht => (hY t ht).ne) hPaY (by simpa using hPY)
  refine ⟨P, hPa, ?_, ?_⟩
  · intro u
    exact ⟨hPX u, by simpa using hdx u⟩
  · intro v
    exact ⟨hPY v, by simpa using hdy v⟩

private def jetN (P : ℝ → ℝ) (x z : ℝ) : ℝ :=
  2 * (P x - P z) - (x - z) * (deriv P x + deriv P z)

private def jetN₁ (P : ℝ → ℝ) (x z : ℝ) : ℝ :=
  deriv P x - deriv P z - (x - z) * deriv (deriv P) x

private def jetM (P : ℝ → ℝ) (x z : ℝ) : ℝ :=
  (x - z) * jetN₁ P x z - 3 * jetN P x z

private def jetR (P : ℝ → ℝ) (x z : ℝ) : ℝ :=
  -2 * (x - z) ^ 2 * (deriv (deriv P) x - deriv (deriv P) z) -
    12 * jetN P x z

private def jetQ (N : ℝ → ℝ → ℝ) (G : ℝ → ℝ) (n : ℕ) (x z : ℝ) : ℝ :=
  if x = z then G x else N x z / (4 * (x - z) ^ n)

private def jetK (P : ℝ → ℝ) : ℝ → ℝ → ℝ :=
  jetQ (jetN P) (fun x => -deriv (deriv (deriv P)) x / 24) 3

private def jetX (P : ℝ → ℝ) : ℝ → ℝ → ℝ :=
  jetQ (jetM P) (fun x => -deriv (deriv (deriv (deriv P))) x / 48) 4

private def jetXZ (P : ℝ → ℝ) : ℝ → ℝ → ℝ :=
  jetQ (jetR P) (fun x => -deriv (deriv (deriv (deriv (deriv P)))) x / 120) 5

private lemma jetK_symm (P : ℝ → ℝ) (x z : ℝ) :
    jetK P x z = jetK P z x := by
  by_cases h : x = z
  · rw [h]
  have hx := sub_ne_zero.mpr h
  have hz := sub_ne_zero.mpr (Ne.symm h)
  simp only [jetK, jetQ, if_neg h, if_neg (Ne.symm h), jetN]
  field_simp
  <;> ring

private lemma jetXZ_symm (P : ℝ → ℝ) (x z : ℝ) :
    jetXZ P x z = jetXZ P z x := by
  by_cases h : x = z
  · rw [h]
  have hx := sub_ne_zero.mpr h
  have hz := sub_ne_zero.mpr (Ne.symm h)
  simp only [jetXZ, jetQ, if_neg h, if_neg (Ne.symm h), jetR, jetN]
  field_simp
  <;> ring

private lemma jet_epd (P : ℝ → ℝ) (x z : ℝ) :
    (x - z) * jetXZ P x z = 2 * (jetX P x z - jetX P z x) := by
  by_cases h : x = z
  · simp [h]
  have hx := sub_ne_zero.mpr h
  have hz := sub_ne_zero.mpr (Ne.symm h)
  simp only [jetXZ, jetX, jetQ, if_neg h, if_neg (Ne.symm h), jetR, jetM, jetN₁, jetN]
  field_simp
  <;> ring

private lemma jetN_deriv (P : ℝ → ℝ) (x z : ℝ) (hx : AnalyticAt ℝ P x) :
    HasDerivAt (fun t => jetN P t z) (jetN₁ P x z) x := by
  have hp := hx.differentiableAt.hasDerivAt
  have hp' := hx.deriv.differentiableAt.hasDerivAt
  have h := ((hp.sub_const (P z)).const_mul 2).sub
    (((hasDerivAt_id' x).sub_const z).mul (hp'.add_const (deriv P z)))
  unfold jetN jetN₁
  convert h using 1 <;> first | rfl | ring

private lemma jetN₁_deriv (P : ℝ → ℝ) (x z : ℝ) (hx : AnalyticAt ℝ P x) :
    HasDerivAt (fun t => jetN₁ P t z)
      (-(x - z) * deriv (deriv (deriv P)) x) x := by
  have hp' := hx.deriv.differentiableAt.hasDerivAt
  have hp'' := hx.deriv.deriv.differentiableAt.hasDerivAt
  have h := (hp'.sub_const (deriv P z)).sub
    (((hasDerivAt_id' x).sub_const z).mul hp'')
  unfold jetN₁
  convert h using 1 <;> first | rfl | ring

private lemma jetK_deriv_off (P : ℝ → ℝ) (x z : ℝ) (hx : AnalyticAt ℝ P x)
    (hne : x ≠ z) :
    HasDerivAt (fun t => jetK P t z) (jetX P x z) x := by
  have hd := sub_ne_zero.mpr hne
  have hden := (((hasDerivAt_id' x).sub_const z).pow 3).const_mul 4
  have h := (jetN_deriv P x z hx).div hden
    (by dsimp; positivity)
  have h' : HasDerivAt (fun t => jetN P t z / (4 * (t - z) ^ 3))
      (jetX P x z) x := by
    convert h using 1
    all_goals
      first
      | rfl
      | simp only [jetX, jetQ, if_neg hne, jetM]
        norm_num
        field_simp
        <;> ring
  apply h'.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hne] with t ht
  simp [jetK, jetQ, ht]

private lemma jetX_deriv_off (P : ℝ → ℝ) (x z : ℝ) (hz : AnalyticAt ℝ P z)
    (hne : x ≠ z) :
    HasDerivAt (fun t => jetX P x t) (jetXZ P x z) z := by
  have hd := sub_ne_zero.mpr hne
  have hsub := (hasDerivAt_id' z).const_sub x
  have hN : HasDerivAt (fun t => jetN P x t) (-jetN₁ P z x) z := by
    have he : (fun t => jetN P x t) = -(fun t => jetN P t x) := by
      funext t
      simp only [Pi.neg_apply, jetN]
      ring
    rw [he]
    exact (jetN_deriv P z x hz).neg
  have hN₁ : HasDerivAt (fun t => jetN₁ P x t)
      (-deriv (deriv P) z + deriv (deriv P) x) z := by
    have h := (hz.deriv.differentiableAt.hasDerivAt.const_sub (deriv P x)).sub
      (hsub.mul_const (deriv (deriv P) x))
    unfold jetN₁
    convert h using 1 <;> first | rfl | ring
  have hM := (hsub.mul hN₁).sub (hN.const_mul 3)
  have hden := (hsub.pow 4).const_mul 4
  have h := hM.div hden (by dsimp; positivity)
  have h' : HasDerivAt (fun t => jetM P x t / (4 * (x - t) ^ 4))
      (jetXZ P x z) z := by
    convert h using 1
    all_goals
      first
      | rfl
      | simp only [jetXZ, jetQ, if_neg hne, jetR, jetM, jetN₁, jetN,
          Pi.mul_apply, Pi.sub_apply]
        norm_num
        field_simp
        <;> ring
  apply h'.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hne.symm] with t ht
  simp [jetX, jetQ, Ne.symm ht]

private lemma interval_slope_value {f g : ℝ → ℝ} {x z : ℝ} (hne : x ≠ z)
    (hc : ContinuousOn f (uIcc x z))
    (hd : ∀ t ∈ uIcc x z, t ≠ z → HasDerivAt f (g t) t) :
    ∃ t ∈ uIcc x z, t ≠ z ∧ (f x - f z) / (x - z) = g t := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [uIcc_of_le h.le] at hc hd ⊢
    have hf : DifferentiableOn ℝ f (Ioo x z) := by
      intro t ht
      exact (hd t ⟨ht.1.le, ht.2.le⟩ ht.2.ne).differentiableAt.differentiableWithinAt
    obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope f h hc hf
    have ht' : t ∈ Icc x z := ⟨ht.1.le, ht.2.le⟩
    rw [(hd t ht' ht.2.ne).deriv] at he
    refine ⟨t, ht', ht.2.ne, ?_⟩
    rw [he, ← neg_sub (f z) (f x), ← neg_sub z x, neg_div_neg_eq]
  · rw [uIcc_of_ge h.le] at hc hd ⊢
    have hf : DifferentiableOn ℝ f (Ioo z x) := by
      intro t ht
      exact (hd t ⟨ht.1.le, ht.2.le⟩ ht.1.ne').differentiableAt.differentiableWithinAt
    obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope f h hc hf
    have ht' : t ∈ Icc z x := ⟨ht.1.le, ht.2.le⟩
    rw [(hd t ht' ht.1.ne').deriv] at he
    exact ⟨t, ht', ht.1.ne', he.symm⟩

private lemma jet_fill {f g : ℝ → ℝ} {z : ℝ}
    (hf : ContinuousAt f z) (hg : ContinuousAt g z)
    (hd : ∀ᶠ t in 𝓝 z, t ≠ z → HasDerivAt f (g t) t) :
    HasDerivAt f (g z) z := by
  rw [hasDerivAt_iff_tendsto_slope]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : ∀ᶠ t in 𝓝 z, dist (g t) (g z) < ε :=
    hg.eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hd.and he)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hδ),
    self_mem_nhdsWithin] with x hx hn
  have hne : x ≠ z := hn
  have hx' : dist x z < δ := hx
  have hs : uIcc x z ⊆ Metric.ball z δ := by
    intro t ht
    change min x z ≤ t ∧ t ≤ max x z at ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    rw [Real.dist_eq, abs_lt] at hx'
    rcases le_total x z with h | h
    · rw [min_eq_left h, max_eq_right h] at ht
      constructor <;> linarith [ht.1, ht.2, hx'.1]
    · rw [min_eq_right h, max_eq_left h] at ht
      constructor <;> linarith [ht.1, ht.2, hx'.2]
  have hd' : ∀ t ∈ uIcc x z, t ≠ z → HasDerivAt f (g t) t :=
    fun t ht => (hball (hs ht)).1
  have hc : ContinuousOn f (uIcc x z) := by
    intro t ht
    by_cases h : t = z
    · subst t
      exact hf.continuousWithinAt
    · exact (hd' t ht h).continuousAt.continuousWithinAt
  obtain ⟨t, ht, _, h⟩ := interval_slope_value hne hc hd'
  rw [slope_def_field, h]
  exact (hball (hs ht)).2

private lemma jet_step {f g : ℝ → ℝ} {x z q : ℝ} (n : ℕ) (hne : x ≠ z)
    (hd : ∀ t ∈ uIcc x z, HasDerivAt f (g t) t)
    (hz : f z = 0) (hx : f x = q * (x - z) ^ (n + 1)) :
    ∃ t ∈ uIcc x z, t ≠ z ∧ g t = (q * ((n : ℝ) + 1)) * (t - z) ^ n := by
  let F := fun t : ℝ => f t - q * (t - z) ^ (n + 1)
  let G := fun t : ℝ => g t - (q * ((n : ℝ) + 1)) * (t - z) ^ n
  have h : ∀ t ∈ uIcc x z, HasDerivAt F (G t) t := by
    intro t ht
    have hh := (hd t ht).sub
      ((((hasDerivAt_id' t).sub_const z).pow (n + 1)).const_mul q)
    dsimp only [F, G]
    convert hh using 1
    all_goals
      first
      | rfl
      | simp
        <;> ring
  have hF : ContinuousOn F (uIcc x z) :=
    fun t ht => (h t ht).continuousAt.continuousWithinAt
  obtain ⟨t, ht, htz, he⟩ :=
    interval_slope_value (g := G) hne hF (fun t ht _ => h t ht)
  have hx' : F x = 0 := by simp [F, hx]
  have hz' : F z = 0 := by simp [F, hz]
  rw [hx', hz', sub_self, zero_div] at he
  exact ⟨t, ht, htz, sub_eq_zero.mp he.symm⟩

private lemma jet_subinterval {x z t : ℝ} (ht : t ∈ uIcc x z) :
    uIcc t z ⊆ uIcc x z := by
  intro s hs
  change min x z ≤ t ∧ t ≤ max x z at ht
  change min t z ≤ s ∧ s ≤ max t z at hs
  exact ⟨(le_min ht.1 (min_le_right _ _)).trans hs.1,
    hs.2.trans (max_le ht.2 (le_max_right _ _))⟩

private def jetMean (P : ℝ → ℝ) (N : ℝ → ℝ → ℝ) (G : ℝ → ℝ) (n : ℕ) : Prop :=
  ∀ x z : ℝ, x ≠ z → (∀ t ∈ uIcc x z, AnalyticAt ℝ P t) →
    ∃ t ∈ uIcc x z, jetQ N G n x z = G t

private lemma jet_start (N : ℝ → ℝ → ℝ) (G : ℝ → ℝ) (n : ℕ)
    (x z : ℝ) (hne : x ≠ z) :
    N x z = (4 * jetQ N G n x z) * (x - z) ^ n := by
  have hd := sub_ne_zero.mpr hne
  rw [jetQ, if_neg hne]
  field_simp

private lemma jet_mean_N (P : ℝ → ℝ) :
    jetMean P (jetN P) (fun x => -deriv (deriv (deriv P)) x / 24) 3 := by
  intro x z hne hp
  let G := fun x => -deriv (deriv (deriv P)) x / 24
  have h₀ := jet_start (jetN P) G 3 x z hne
  obtain ⟨t, ht, htz, he⟩ := jet_step 2 hne
    (f := fun s => jetN P s z) (g := fun s => jetN₁ P s z)
    (fun s hs => jetN_deriv P s z (hp s hs)) (by simp [jetN]) h₀
  obtain ⟨s, hs, hsz, he'⟩ := jet_step 1 htz
    (f := fun s => jetN₁ P s z)
    (g := fun s => -(s - z) * deriv (deriv (deriv P)) s)
    (fun s hs => jetN₁_deriv P s z (hp s (jet_subinterval ht hs)))
    (by simp [jetN₁]) he
  refine ⟨s, jet_subinterval ht hs, ?_⟩
  change jetQ (jetN P) G 3 x z = -deriv (deriv (deriv P)) s / 24
  apply mul_right_cancel₀ (sub_ne_zero.mpr hsz)
  norm_num at he'
  linarith only [he']

private def jetM₁ (P : ℝ → ℝ) (x z : ℝ) : ℝ :=
  -(x - z) ^ 2 * deriv (deriv (deriv P)) x - 2 * jetN₁ P x z

private lemma jetM_deriv (P : ℝ → ℝ) (x z : ℝ) (hx : AnalyticAt ℝ P x) :
    HasDerivAt (fun t => jetM P t z) (jetM₁ P x z) x := by
  have h := (((hasDerivAt_id' x).sub_const z).mul (jetN₁_deriv P x z hx)).sub
    ((jetN_deriv P x z hx).const_mul 3)
  unfold jetM jetM₁
  convert h using 1 <;> first | rfl | ring

private lemma jetM₁_deriv (P : ℝ → ℝ) (x z : ℝ) (hx : AnalyticAt ℝ P x) :
    HasDerivAt (fun t => jetM₁ P t z)
      (-(x - z) ^ 2 * deriv (deriv (deriv (deriv P))) x) x := by
  have h := ((((hasDerivAt_id' x).sub_const z).pow 2).neg.mul
    hx.deriv.deriv.deriv.differentiableAt.hasDerivAt).sub
      ((jetN₁_deriv P x z hx).const_mul 2)
  unfold jetM₁
  convert h using 1
  all_goals first | rfl | norm_num <;> ring

private lemma jet_mean_M (P : ℝ → ℝ) :
    jetMean P (jetM P) (fun x => -deriv (deriv (deriv (deriv P))) x / 48) 4 := by
  intro x z hne hp
  let G := fun x => -deriv (deriv (deriv (deriv P))) x / 48
  have h₀ := jet_start (jetM P) G 4 x z hne
  obtain ⟨t, ht, htz, he⟩ := jet_step 3 hne
    (f := fun s => jetM P s z) (g := fun s => jetM₁ P s z)
    (fun s hs => jetM_deriv P s z (hp s hs)) (by simp [jetM, jetN]) h₀
  obtain ⟨s, hs, hsz, he'⟩ := jet_step 2 htz
    (f := fun s => jetM₁ P s z)
    (g := fun s => -(s - z) ^ 2 * deriv (deriv (deriv (deriv P))) s)
    (fun s hs => jetM₁_deriv P s z (hp s (jet_subinterval ht hs)))
    (by simp [jetM₁, jetN₁]) he
  refine ⟨s, jet_subinterval ht hs, ?_⟩
  change jetQ (jetM P) G 4 x z = -deriv (deriv (deriv (deriv P))) s / 48
  apply mul_right_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hsz))
  norm_num at he'
  linarith only [he']

private def jetR₁ (P : ℝ → ℝ) (x z : ℝ) : ℝ :=
  -4 * (x - z) * (deriv (deriv P) x - deriv (deriv P) z) -
    2 * (x - z) ^ 2 * deriv (deriv (deriv P)) x - 12 * jetN₁ P x z

private def jetR₂ (P : ℝ → ℝ) (x z : ℝ) : ℝ :=
  -4 * (deriv (deriv P) x - deriv (deriv P) z) +
    4 * (x - z) * deriv (deriv (deriv P)) x -
    2 * (x - z) ^ 2 * deriv (deriv (deriv (deriv P))) x

private lemma jetR_deriv (P : ℝ → ℝ) (x z : ℝ) (hx : AnalyticAt ℝ P x) :
    HasDerivAt (fun t => jetR P t z) (jetR₁ P x z) x := by
  have hd := (hasDerivAt_id' x).sub_const z
  have hp := hx.deriv.deriv.differentiableAt.hasDerivAt
  have h := (((hd.pow 2).const_mul (-2)).mul
    (hp.sub_const (deriv (deriv P) z))).sub ((jetN_deriv P x z hx).const_mul 12)
  unfold jetR jetR₁
  convert h using 1
  all_goals first | rfl | norm_num <;> ring

private lemma jetR₁_deriv (P : ℝ → ℝ) (x z : ℝ) (hx : AnalyticAt ℝ P x) :
    HasDerivAt (fun t => jetR₁ P t z) (jetR₂ P x z) x := by
  have hd := (hasDerivAt_id' x).sub_const z
  have hp := hx.deriv.deriv.differentiableAt.hasDerivAt
  have hp' := hx.deriv.deriv.deriv.differentiableAt.hasDerivAt
  have h := (((hd.const_mul (-4)).mul (hp.sub_const (deriv (deriv P) z))).sub
    (((hd.pow 2).const_mul 2).mul hp')).sub
      ((jetN₁_deriv P x z hx).const_mul 12)
  unfold jetR₁ jetR₂
  convert h using 1
  all_goals first | rfl | norm_num <;> ring

private lemma jetR₂_deriv (P : ℝ → ℝ) (x z : ℝ) (hx : AnalyticAt ℝ P x) :
    HasDerivAt (fun t => jetR₂ P t z)
      (-2 * (x - z) ^ 2 * deriv (deriv (deriv (deriv (deriv P)))) x) x := by
  have hd := (hasDerivAt_id' x).sub_const z
  have hp := hx.deriv.deriv.differentiableAt.hasDerivAt
  have hp' := hx.deriv.deriv.deriv.differentiableAt.hasDerivAt
  have hp'' := hx.deriv.deriv.deriv.deriv.differentiableAt.hasDerivAt
  have h := (((hp.sub_const (deriv (deriv P) z)).const_mul (-4)).add
    ((hd.const_mul 4).mul hp')).sub (((hd.pow 2).const_mul 2).mul hp'')
  unfold jetR₂
  convert h using 1
  all_goals first | rfl | norm_num <;> ring

private lemma jet_mean_R (P : ℝ → ℝ) :
    jetMean P (jetR P)
      (fun x => -deriv (deriv (deriv (deriv (deriv P)))) x / 120) 5 := by
  intro x z hne hp
  let G := fun x => -deriv (deriv (deriv (deriv (deriv P)))) x / 120
  have h₀ := jet_start (jetR P) G 5 x z hne
  obtain ⟨t, ht, htz, he⟩ := jet_step 4 hne
    (f := fun s => jetR P s z) (g := fun s => jetR₁ P s z)
    (fun s hs => jetR_deriv P s z (hp s hs)) (by simp [jetR, jetN]) h₀
  obtain ⟨s, hs, hsz, he'⟩ := jet_step 3 htz
    (f := fun s => jetR₁ P s z) (g := fun s => jetR₂ P s z)
    (fun s hs => jetR₁_deriv P s z (hp s (jet_subinterval ht hs)))
    (by simp [jetR₁, jetN₁]) he
  obtain ⟨u, hu, huz, he''⟩ := jet_step 2 hsz
    (f := fun s => jetR₂ P s z)
    (g := fun s => -2 * (s - z) ^ 2 * deriv (deriv (deriv (deriv (deriv P)))) s)
    (fun u hu => jetR₂_deriv P u z
      (hp u (jet_subinterval ht (jet_subinterval hs hu))))
    (by simp [jetR₂]) he'
  refine ⟨u, jet_subinterval ht (jet_subinterval hs hu), ?_⟩
  change jetQ (jetR P) G 5 x z =
    -deriv (deriv (deriv (deriv (deriv P)))) u / 120
  apply mul_right_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr huz))
  norm_num at he''
  linarith only [he'']

private lemma jetQ_continuous {P : ℝ → ℝ} {N : ℝ → ℝ → ℝ} {G : ℝ → ℝ}
    {n : ℕ} (hm : jetMean P N G n) (x z : ℝ)
    (hx : AnalyticAt ℝ P x)
    (hN : ContinuousAt (fun p : ℝ × ℝ => N p.1 p.2) (x, z))
    (hG : ContinuousAt G x) :
    ContinuousAt (fun p : ℝ × ℝ => jetQ N G n p.1 p.2) (x, z) := by
  by_cases he : x = z
  · subst z
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    have hg : ∀ᶠ t in 𝓝 x, dist (G t) (G x) < ε :=
      hG.eventually (Metric.ball_mem_nhds _ hε)
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp (hx.eventually_analyticAt.and hg)
    refine ⟨δ, hδ, ?_⟩
    rintro ⟨a, b⟩ hab
    rw [Prod.dist_eq] at hab
    have ha : dist a x < δ := (max_lt_iff.mp hab).1
    have hb' : dist b x < δ := (max_lt_iff.mp hab).2
    have hs : uIcc a b ⊆ Metric.ball x δ := by
      intro t ht
      change min a b ≤ t ∧ t ≤ max a b at ht
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      rw [Real.dist_eq, abs_lt] at ha hb'
      rcases le_total a b with h | h
      · rw [min_eq_left h, max_eq_right h] at ht
        constructor <;> linarith [ht.1, ht.2, ha.1, hb'.2]
      · rw [min_eq_right h, max_eq_left h] at ht
        constructor <;> linarith [ht.1, ht.2, hb'.1, ha.2]
    change dist (jetQ N G n a b) (jetQ N G n x x) < ε
    rw [show jetQ N G n x x = G x by simp [jetQ]]
    by_cases h : a = b
    · rw [jetQ, if_pos h]
      exact (hb (show a ∈ Metric.ball x δ from ha)).2
    · obtain ⟨t, ht, ht'⟩ := hm a b h (fun t ht => (hb (hs ht)).1)
      rw [ht']
      exact (hb (hs ht)).2
  · have hd := sub_ne_zero.mpr he
    have hc : ContinuousAt (fun p : ℝ × ℝ => 4 * (p.1 - p.2) ^ n) (x, z) := by
      fun_prop
    have hdiv := hN.div hc (by dsimp; positivity)
    have hne : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, z), p.1 - p.2 ≠ 0 :=
      (show ContinuousAt (fun p : ℝ × ℝ => p.1 - p.2) (x, z) from
        by fun_prop).eventually_ne hd
    apply hdiv.congr
    filter_upwards [hne] with p hp
    simp only [Pi.div_apply, jetQ, if_neg (sub_ne_zero.mp hp)]

private lemma jetK_continuous (P : ℝ → ℝ) (x z : ℝ)
    (hx : AnalyticAt ℝ P x) (hz : AnalyticAt ℝ P z) :
    ContinuousAt (fun p : ℝ × ℝ => jetK P p.1 p.2) (x, z) := by
  apply jetQ_continuous (jet_mean_N P) x z hx
  · have h₁ := hx.continuousAt
    have h₂ := hz.continuousAt
    have h₃ := hx.deriv.continuousAt
    have h₄ := hz.deriv.continuousAt
    unfold jetN
    fun_prop
  · exact hx.deriv.deriv.deriv.continuousAt.neg.div_const 24

private lemma jetX_continuous (P : ℝ → ℝ) (x z : ℝ)
    (hx : AnalyticAt ℝ P x) (hz : AnalyticAt ℝ P z) :
    ContinuousAt (fun p : ℝ × ℝ => jetX P p.1 p.2) (x, z) := by
  apply jetQ_continuous (jet_mean_M P) x z hx
  · have h₁ := hx.continuousAt
    have h₂ := hz.continuousAt
    have h₃ := hx.deriv.continuousAt
    have h₄ := hz.deriv.continuousAt
    have h₅ := hx.deriv.deriv.continuousAt
    unfold jetM jetN₁ jetN
    fun_prop
  · exact hx.deriv.deriv.deriv.deriv.continuousAt.neg.div_const 48

private lemma jetXZ_continuous (P : ℝ → ℝ) (x z : ℝ)
    (hx : AnalyticAt ℝ P x) (hz : AnalyticAt ℝ P z) :
    ContinuousAt (fun p : ℝ × ℝ => jetXZ P p.1 p.2) (x, z) := by
  apply jetQ_continuous (jet_mean_R P) x z hx
  · have h₁ := hx.continuousAt
    have h₂ := hz.continuousAt
    have h₃ := hx.deriv.continuousAt
    have h₄ := hz.deriv.continuousAt
    have h₅ := hx.deriv.deriv.continuousAt
    have h₆ := hz.deriv.deriv.continuousAt
    unfold jetR jetN
    fun_prop
  · exact hx.deriv.deriv.deriv.deriv.deriv.continuousAt.neg.div_const 120

private lemma jetK_deriv (P : ℝ → ℝ) (x z : ℝ)
    (hx : AnalyticAt ℝ P x) (hz : AnalyticAt ℝ P z) :
    HasDerivAt (fun t => jetK P t z) (jetX P x z) x := by
  by_cases h : x = z
  · subst z
    have ht : Tendsto (fun t : ℝ => (t, x)) (𝓝 x) (𝓝 (x, x)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    apply jet_fill (g := fun t => jetX P t x)
    · exact (jetK_continuous P x x hx hx).tendsto.comp ht
    · exact (jetX_continuous P x x hx hx).tendsto.comp ht
    · filter_upwards [hx.eventually_analyticAt] with t hat hne
      exact jetK_deriv_off P t x hat hne
  · exact jetK_deriv_off P x z hx h

private lemma jetK_deriv_right (P : ℝ → ℝ) (x z : ℝ)
    (hx : AnalyticAt ℝ P x) (hz : AnalyticAt ℝ P z) :
    HasDerivAt (fun t => jetK P x t) (jetX P z x) z := by
  rw [show (fun t => jetK P x t) = (fun t => jetK P t x) from
    funext (jetK_symm P x)]
  exact jetK_deriv P z x hz hx

private lemma jetX_deriv (P : ℝ → ℝ) (x z : ℝ)
    (hx : AnalyticAt ℝ P x) (hz : AnalyticAt ℝ P z) :
    HasDerivAt (fun t => jetX P x t) (jetXZ P x z) z := by
  by_cases h : x = z
  · subst z
    have ht : Tendsto (fun t : ℝ => (x, t)) (𝓝 x) (𝓝 (x, x)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    apply jet_fill (g := fun t => jetXZ P x t)
    · exact (jetX_continuous P x x hx hx).tendsto.comp ht
    · exact (jetXZ_continuous P x x hx hx).tendsto.comp ht
    · filter_upwards [hx.eventually_analyticAt] with t hat hne
      exact jetX_deriv_off P x t hat hne.symm
  · exact jetX_deriv_off P x z hz h

private lemma jet_mixed_deriv (P : ℝ → ℝ) (x z : ℝ)
    (hx : AnalyticAt ℝ P x) (hz : AnalyticAt ℝ P z) :
    HasDerivAt (fun t => deriv (fun s => jetK P s t) x) (jetXZ P x z) z ∧
    HasDerivAt (fun t => deriv (fun s => jetK P t s) z) (jetXZ P x z) x := by
  constructor
  · apply (jetX_deriv P x z hx hz).congr_of_eventuallyEq
    filter_upwards [hz.eventually_analyticAt] with t ht
    exact (jetK_deriv P x t hx ht).deriv
  · rw [jetXZ_symm P x z]
    apply (jetX_deriv P z x hz hx).congr_of_eventuallyEq
    filter_upwards [hx.eventually_analyticAt] with t ht
    exact (jetK_deriv_right P t z ht hz).deriv

private lemma raw_coordinate_ne (D : LiouvilleSphereData) (u v : ℝ)
    (hn : ¬ IsBranchPoint D (liouvilleProj D (u, v))) :
    D.X u ≠ D.Y v := by
  intro he
  by_cases hu : ∃ m : ℤ, u = m * D.a
  · by_cases hv : ∃ n : ℤ, v = n * D.b
    · exact hn ⟨u, v, rfl, hu, hv⟩
    · obtain ⟨m, hm⟩ := hu
      have h := periodic_int_shift D.hX_per 0 m
      have hx : D.X u = 0 := by
        rw [hm]
        simpa [D.hX_zero] using h
      have hy := D.hY_neg v (fun n h => hv ⟨n, h⟩)
      linarith
  · have hx := D.hX_pos u (fun m h => hu ⟨m, h⟩)
    by_cases hv : ∃ n : ℤ, v = n * D.b
    · obtain ⟨n, hn⟩ := hv
      have h := periodic_int_shift D.hY_per 0 n
      have hy : D.Y v = 0 := by
        rw [hn]
        simpa [D.hY_zero] using h
      linarith
    · have hy := D.hY_neg v (fun n h => hv ⟨n, h⟩)
      linarith

private lemma profile_raw (D : LiouvilleSphereData) (P : ℝ → ℝ)
    (hPX : ∀ u, P (D.X u) = deriv D.X u ^ 2 ∧
      deriv P (D.X u) = 2 * deriv (deriv D.X) u)
    (hPY : ∀ v, P (D.Y v) = -(deriv D.Y v ^ 2) ∧
      deriv P (D.Y v) = -2 * deriv (deriv D.Y) v)
    (u v : ℝ) (hn : ¬ IsBranchPoint D (liouvilleProj D (u, v))) :
    jetK P (D.X u) (D.Y v) = liouvilleCurvRaw D u v := by
  have he := raw_coordinate_ne D u v hn
  have hd := sub_ne_zero.mpr he
  simp only [jetK, jetQ, if_neg he, jetN, (hPX u).1, (hPX u).2,
    (hPY v).1, (hPY v).2, liouvilleCurvRaw]
  field_simp
  <;> ring

private lemma profile_branch (D : LiouvilleSphereData) (P : ℝ → ℝ)
    (hp : AnalyticAt ℝ P 0)
    (hraw : ∀ u v : ℝ, ¬ IsBranchPoint D (liouvilleProj D (u, v)) →
      jetK P (D.X u) (D.Y v) = liouvilleCurvRaw D u v) :
    jetK P 0 0 = liouvilleBranchCurv D := by
  have hx : Tendsto D.X (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (analytic_diff_all D.hX_anal 0).continuousAt.tendsto
    rw [D.hX_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun t : ℝ => (D.X t, (0 : ℝ))) (𝓝[>] 0) (𝓝 (0, 0)) :=
    hx.prodMk_nhds tendsto_const_nhds
  have hk : Tendsto (fun u => liouvilleCurvRaw D u 0) (𝓝[>] (0 : ℝ))
      (𝓝 (jetK P 0 0)) := by
    apply ((jetK_continuous P 0 0 hp hp).tendsto.comp ht).congr'
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds D.ha).filter_mono nhdsWithin_le_nhds] with u hu hua
    have h := hraw u 0 (nonbranch_u D ⟨hu, hua⟩ 0)
    rw [D.hY_zero] at h
    exact h
  have hb := (branch_germ_opposite_signs D).2.2.2.1
  exact tendsto_nhds_unique hk (hb.mono_left (nhdsWithin_mono _
    (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ h => ne_of_gt h)))

private lemma analytic_kernel_exists (D : LiouvilleSphereData)
    (hKpos : HasPositiveCurvature D)
    (hX : ∀ u ∈ Ioo (0 : ℝ) (D.a / 2), 0 < deriv D.X u)
    (hXa : deriv (deriv D.X) (D.a / 2) < 0)
    (hXmax : ∀ u, D.X u ≤ D.X (D.a / 2))
    (hY : ∀ v ∈ Ioo (0 : ℝ) (D.b / 2), deriv D.Y v < 0)
    (hYb : 0 < deriv (deriv D.Y) (D.b / 2))
    (hYmin : ∀ v, D.Y (D.b / 2) ≤ D.Y v) :
    ∃ k : ℝ → ℝ → ℝ,
      kernelRegular D (D.X (D.a / 2)) (-D.Y (D.b / 2)) k := by
  obtain ⟨P, hp, hPX, hPY⟩ := energy_profile_exists D hX hXa hY hYb
  have ha : 0 < D.X (D.a / 2) :=
    D.hX_pos _ (no_period_inside D.ha
      ⟨by linarith [D.ha], by linarith [D.ha]⟩)
  have hb : D.Y (D.b / 2) < 0 :=
    D.hY_neg _ (no_period_inside D.hb
      ⟨by linarith [D.hb], by linarith [D.hb]⟩)
  have hpx : ∀ x ∈ Icc (0 : ℝ) (D.X (D.a / 2)), AnalyticAt ℝ P x :=
    fun x hx => hp x ⟨hb.le.trans hx.1, hx.2⟩
  have hpz : ∀ z ∈ Icc (- -D.Y (D.b / 2)) (0 : ℝ), AnalyticAt ℝ P z := by
    intro z hz
    exact hp z ⟨by simpa using hz.1, hz.2.trans ha.le⟩
  have hraw := profile_raw D P hPX hPY
  refine ⟨jetK P, hraw, profile_branch D P (hp 0 ⟨hb.le, ha.le⟩) hraw,
    ?_, ?_, ?_, ?_⟩
  · intro x hx z hz
    have h₁ := jetK_deriv P x z (hpx x hx) (hpz z hz)
    have h₂ := jetK_deriv_right P x z (hpx x hx) (hpz z hz)
    obtain ⟨h₃, h₄⟩ := jet_mixed_deriv P x z (hpx x hx) (hpz z hz)
    refine ⟨h₁.differentiableAt, h₂.differentiableAt,
      h₃.differentiableAt, h₄.differentiableAt, ?_, ?_⟩
    · rw [h₃.deriv, h₁.deriv, h₂.deriv]
      exact jet_epd P x z
    · exact h₃.deriv.trans h₄.deriv.symm
  · have hc : ContinuousOn (fun p : ℝ × ℝ => jetX P p.1 p.2)
        (Icc (0 : ℝ) (D.X (D.a / 2)) ×ˢ Icc (- -D.Y (D.b / 2)) (0 : ℝ)) :=
      fun p h => (jetX_continuous P p.1 p.2 (hpx _ h.1)
        (hpz _ h.2)).continuousWithinAt
    apply hc.congr
    intro p h
    exact (jetK_deriv P p.1 p.2 (hpx _ h.1) (hpz _ h.2)).deriv
  · have hc : ContinuousOn (fun p : ℝ × ℝ => jetX P p.2 p.1)
        (Icc (0 : ℝ) (D.X (D.a / 2)) ×ˢ Icc (- -D.Y (D.b / 2)) (0 : ℝ)) := by
      intro p h
      have ht : Tendsto (fun q : ℝ × ℝ => (q.2, q.1)) (𝓝 p) (𝓝 (p.2, p.1)) :=
        (show Continuous (fun q : ℝ × ℝ => (q.2, q.1)) from by fun_prop).continuousAt
      have hcont : ContinuousAt (fun q : ℝ × ℝ => jetX P q.2 q.1) p :=
        (jetX_continuous P p.2 p.1 (hpz _ h.2) (hpx _ h.1)).tendsto.comp ht
      exact hcont.continuousWithinAt
    apply hc.congr
    intro p h
    exact (jetK_deriv_right P p.1 p.2 (hpx _ h.1) (hpz _ h.2)).deriv
  · have hc : ContinuousOn (fun p : ℝ × ℝ => jetXZ P p.1 p.2)
        (Icc (0 : ℝ) (D.X (D.a / 2)) ×ˢ Icc (- -D.Y (D.b / 2)) (0 : ℝ)) :=
      fun p h => (jetXZ_continuous P p.1 p.2 (hpx _ h.1)
        (hpz _ h.2)).continuousWithinAt
    apply hc.congr
    intro p h
    exact (jet_mixed_deriv P p.1 p.2 (hpx _ h.1) (hpz _ h.2)).1.deriv

private lemma kernel_origin_coeff (D : LiouvilleSphereData) (A C : ℝ)
    (ha : 0 < A) (hc : 0 < C) (k : ℝ → ℝ → ℝ)
    (hk : kernelRegular D A C k) :
    liouvilleBranchLinearCoeff D = deriv (fun x => k x 0) 0 * D.germCoeff 1 := by
  obtain ⟨J, hJ, hX, _⟩ := germ_common_tail D
  have hpos := (branch_germ_opposite_signs D).2.1
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) A := ⟨le_rfl, ha.le⟩
  have h₁ : (0 : ℝ) ∈ Icc (-C) (0 : ℝ) := ⟨by linarith, le_rfl⟩
  have hd := (hk.2.2.1 0 h₀ 0 h₁).1
  have ht : Tendsto (fun t : ℝ => t ^ 2) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_sq_punctured.mono_right nhdsWithin_le_nhds
  have hG : Tendsto (fun t : ℝ => D.germCoeff 1 + t ^ 2 * J (t ^ 2))
      (𝓝[≠] 0) (𝓝 (D.germCoeff 1)) := by
    simpa using tendsto_const_nhds.add (ht.mul (hJ.continuousAt.tendsto.comp ht))
  have hX' : Tendsto (fun t => D.X t / t ^ 2) (𝓝[≠] (0 : ℝ))
      (𝓝 (D.germCoeff 1)) := by
    apply hG.congr'
    filter_upwards [hX.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t he hn
    have hn' : t ≠ 0 := hn
    rw [he]
    field_simp
  have hne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), D.X t ≠ 0 := by
    filter_upwards [hX'.eventually (lt_mem_nhds hpos)] with t ht'
    intro he
    rw [he, zero_div] at ht'
    exact lt_irrefl _ ht'
  have hXt : Tendsto D.X (𝓝[≠] (0 : ℝ)) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, hne⟩
    have h := (analytic_diff_all D.hX_anal 0).continuousAt.tendsto
    rw [D.hX_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hs := (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).comp hXt
  have hh : Tendsto (fun u => (liouvilleCurvRaw D u 0 - liouvilleBranchCurv D) / u ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (deriv (fun x => k x 0) 0 * D.germCoeff 1)) := by
    apply (hs.mul hX').congr'
    filter_upwards [hne] with u hu
    have hn : ¬ IsBranchPoint D (liouvilleProj D (u, 0)) := by
      intro hb
      obtain ⟨m, hm⟩ := (branch_coordinates D u 0 hb).1
      have hh := periodic_int_shift D.hX_per 0 m
      apply hu
      rw [hm]
      simpa [D.hX_zero] using hh
    have he := hk.1 u 0 hn
    rw [D.hY_zero] at he
    simp only [Function.comp_apply, slope_def_field, sub_zero, hk.2.1, he]
    field_simp
  exact hh.limUnder_eq

private lemma axis_sign_of_continuous {f : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) a)) (h₀ : 0 < f 0)
    (hne : ∀ x ∈ Ioo (0 : ℝ) a, f x ≠ 0) :
    ∀ x ∈ Icc (0 : ℝ) a, 0 ≤ f x ∧ (x < a → 0 < f x) := by
  intro x hx
  have hn : 0 ≤ f x := by
    by_contra! h
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc' hx.1
      (hf.mono (Icc_subset_Icc le_rfl hx.2))
      (show (0 : ℝ) ∈ Icc (f x) (f 0) from ⟨h.le, h₀.le⟩)
    have ht₀ : 0 < t := by
      apply lt_of_le_of_ne ht.1
      intro h'
      rw [← h'] at he
      linarith
    have htx : t < x := by
      apply lt_of_le_of_ne ht.2
      intro h'
      rw [h'] at he
      linarith
    exact hne t ⟨ht₀, htx.trans_le hx.2⟩ he
  refine ⟨hn, ?_⟩
  intro hxa
  rcases eq_or_lt_of_le hx.1 with he | hp
  · rw [← he]
    exact h₀
  · exact lt_of_le_of_ne hn (Ne.symm (hne x ⟨hp, hxa⟩))

private lemma intermediate_preimage {f : ℝ → ℝ} {a y : ℝ}
    (ha : 0 < a) (hf : Continuous f) (hf₀ : f 0 = 0)
    (hy : y ∈ Ioo (0 : ℝ) (f a)) :
    ∃ x ∈ Ioo (0 : ℝ) a, f x = y := by
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc ha.le hf.continuousOn
    (show y ∈ Icc (f 0) (f a) from ⟨by rw [hf₀]; exact hy.1.le, hy.2.le⟩)
  refine ⟨x, ⟨?_, ?_⟩, he⟩
  · apply lt_of_le_of_ne hx.1
    intro h
    rw [← h, hf₀] at he
    exact hy.1.ne he
  · apply lt_of_le_of_ne hx.2
    intro h
    rw [h] at he
    exact hy.2.ne he.symm

private lemma kernel_axis_x_ne (D : LiouvilleSphereData)
    (hSix : HasExactSixCriticalPoints D) (k : ℝ → ℝ → ℝ)
    (hk : kernelRegular D (D.X (D.a / 2)) (-D.Y (D.b / 2)) k)
    (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) (D.X (D.a / 2))) :
    deriv (fun t => k t 0) x ≠ 0 := by
  have hYb := D.hY_neg (D.b / 2)
    (no_period_inside D.hb ⟨by linarith [D.hb], by linarith [D.hb]⟩)
  obtain ⟨u, hu, he⟩ := intermediate_preimage (by linarith [D.ha] : 0 < D.a / 2)
    (analytic_diff_all D.hX_anal).continuous D.hX_zero hx
  have hz : (0 : ℝ) ∈ Icc (- -D.Y (D.b / 2)) (0 : ℝ) :=
    ⟨by linarith, le_rfl⟩
  have hd := (hk.2.2.1 x ⟨hx.1.le, hx.2.le⟩ 0 hz).1
  have hu' : u ∈ Ioo (0 : ℝ) D.a := ⟨hu.1, by linarith [hu.2, D.ha]⟩
  have hloc : (fun t => liouvilleCurvRaw D t 0) =ᶠ[𝓝 u]
      (fun t => k (D.X t) 0) := by
    filter_upwards [isOpen_Ioo.mem_nhds hu'] with t ht
    have h := hk.1 t 0 (nonbranch_u D ht 0)
    rw [D.hY_zero] at h
    exact h.symm
  intro hzero
  have hd' : DifferentiableAt ℝ (fun t => k t 0) (D.X u) := by
    rw [he]
    exact hd
  have hh := hd'.hasDerivAt.comp u (analytic_diff_all D.hX_anal u).hasDerivAt
  apply (six_grid_points_exhaust_critical D hSix).2.1 u hu
  rw [hloc.deriv_eq]
  change deriv ((fun t => k t 0) ∘ D.X) u = 0
  rw [hh.deriv, he, hzero, zero_mul]

private lemma kernel_axis_z_ne (D : LiouvilleSphereData)
    (hSix : HasExactSixCriticalPoints D) (k : ℝ → ℝ → ℝ)
    (hk : kernelRegular D (D.X (D.a / 2)) (-D.Y (D.b / 2)) k)
    (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) (-D.Y (D.b / 2))) :
    deriv (fun t => k 0 t) (-r) ≠ 0 := by
  have hXa := D.hX_pos (D.a / 2)
    (no_period_inside D.ha ⟨by linarith [D.ha], by linarith [D.ha]⟩)
  obtain ⟨v, hv, he⟩ := intermediate_preimage (f := fun t => -D.Y t)
    (by linarith [D.hb] : 0 < D.b / 2)
    (analytic_diff_all D.hY_anal).continuous.neg (by simp [D.hY_zero]) hr
  have he' : D.Y v = -r := by
    change -D.Y v = r at he
    linarith
  have hz : -r ∈ Icc (- -D.Y (D.b / 2)) (0 : ℝ) :=
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hd := (hk.2.2.1 0 ⟨le_rfl, hXa.le⟩ (-r) hz).2.1
  have hv' : v ∈ Ioo (0 : ℝ) D.b := ⟨hv.1, by linarith [hv.2, D.hb]⟩
  have hloc : (fun t => liouvilleCurvRaw D 0 t) =ᶠ[𝓝 v]
      (fun t => k 0 (D.Y t)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hv'] with t ht
    have h := hk.1 0 t (nonbranch_v D 0 ht)
    rw [D.hX_zero] at h
    exact h.symm
  intro hzero
  have hd' : DifferentiableAt ℝ (fun t => k 0 t) (D.Y v) := by
    rw [he']
    exact hd
  have hh := hd'.hasDerivAt.comp v (analytic_diff_all D.hY_anal v).hasDerivAt
  apply (six_grid_points_exhaust_critical D hSix).2.2.1 v hv
  rw [hloc.deriv_eq]
  change deriv ((fun t => k 0 t) ∘ D.Y) v = 0
  rw [hh.deriv, he', hzero, zero_mul]

private def weightedFlow (a b : ℝ) (U W : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2) (Icc (0 : ℝ) a ×ˢ Icc (0 : ℝ) b) ∧
  (∀ x ∈ Icc (0 : ℝ) a, 0 ≤ U x 0 ∧ (x < a → 0 < U x 0)) ∧
  ∀ x ∈ Icc (0 : ℝ) a, ∀ r ∈ Icc (0 : ℝ) b,
    HasDerivAt (fun s => (x + s) ^ 2 * U x s) (2 * (x + r) * W r x) r

private lemma weighted_flow_step {a b : ℝ} {U W : ℝ → ℝ → ℝ}
    (hf : weightedFlow a b U W) {m x r : ℝ}
    (hx : x ∈ Icc (0 : ℝ) a) (hr : r ∈ Ioc (0 : ℝ) b)
    (hu : m ≤ U x 0) (hw : ∀ s ∈ Ioo (0 : ℝ) r, m ≤ W s x)
    (hstrict : (0 < x ∧ m < U x 0) ∨ (∀ s ∈ Ioo (0 : ℝ) r, m < W s x)) :
    m < U x r := by
  let F : ℝ → ℝ := fun s => (x + s) ^ 2 * U x s - m * (x + s) ^ 2
  have hd : ∀ s ∈ Icc (0 : ℝ) r,
      HasDerivAt F (2 * (x + s) * (W s x - m)) s := by
    intro s hs
    have h₁ := hf.2.2 x hx s ⟨hs.1, hs.2.trans hr.2⟩
    have h₂ := (((hasDerivAt_id' s).const_add x).pow 2).const_mul m
    convert h₁.sub h₂ using 1
    norm_num
    <;> ring
  have hcont : ContinuousOn F (Icc (0 : ℝ) r) :=
    fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ F (Ioo (0 : ℝ) r) :=
    fun s hs => (hd s ⟨hs.1.le, hs.2.le⟩).differentiableAt.differentiableWithinAt
  obtain ⟨s, hs, hsec⟩ := exists_deriv_eq_slope F hr.1 hcont hdiff
  rw [(hd s ⟨hs.1.le, hs.2.le⟩).deriv, sub_zero] at hsec
  have he := (eq_div_iff hr.1.ne').mp hsec
  have hp : 0 < x + s := add_pos_of_nonneg_of_pos hx.1 hs.1
  have hF0 : 0 ≤ F 0 := by
    dsimp [F]
    ring_nf
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hu)]
  have hFr : 0 < F r := by
    rcases hstrict with ⟨hxp, hup⟩ | hwp
    · have hF0' : 0 < F 0 := by
        dsimp [F]
        simp only [add_zero]
        nlinarith [mul_pos (sq_pos_of_pos hxp) (sub_pos.mpr hup)]
      have hnn := mul_nonneg
        (mul_nonneg (show 0 ≤ 2 * (x + s) by positivity)
          (sub_nonneg.mpr (hw s hs))) hr.1.le
      linarith
    · have hpp := mul_pos
        (mul_pos (show 0 < 2 * (x + s) by positivity)
          (sub_pos.mpr (hwp s hs))) hr.1
      linarith
  have hxr : 0 < x + r := add_pos_of_nonneg_of_pos hx.1 hr.1
  have hpos : 0 < (x + r) ^ 2 * (U x r - m) := by
    dsimp [F] at hFr
    nlinarith
  exact sub_pos.mp (pos_of_mul_pos_right hpos (sq_nonneg _))

private lemma weighted_flow_strict {a b : ℝ} {U W : ℝ → ℝ → ℝ}
    (hU : weightedFlow a b U W) (hW : weightedFlow b a W U)
    {m : ℝ} (hm : m ≤ 0)
    (hu : ∀ x ∈ Icc (0 : ℝ) a, ∀ r ∈ Icc (0 : ℝ) b, m ≤ U x r)
    (hw : ∀ r ∈ Icc (0 : ℝ) b, ∀ x ∈ Icc (0 : ℝ) a, m ≤ W r x)
    {x r : ℝ} (hx : x ∈ Icc (0 : ℝ) a) (hr : r ∈ Icc (0 : ℝ) b)
    (hex : m < 0 ∨ (x, r) ≠ (a, 0)) :
    m < U x r := by
  have hu₀ := hU.2.1 x hx
  rcases eq_or_lt_of_le hr.1 with hr₀ | hrp
  · rw [← hr₀]
    rcases hex with h | h
    · exact h.trans_le hu₀.1
    · have hxa : x < a := by
        apply lt_of_le_of_ne hx.2
        intro he
        apply h
        exact Prod.ext he hr₀.symm
      exact hm.trans_lt (hu₀.2 hxa)
  · apply weighted_flow_step hU hx ⟨hrp, hr.2⟩ (hm.trans hu₀.1)
    · intro s hs
      exact hw s ⟨hs.1.le, hs.2.le.trans hr.2⟩ x hx
    · right
      intro s hs
      have hsb : s < b := hs.2.trans_le hr.2
      have hs' : s ∈ Icc (0 : ℝ) b := ⟨hs.1.le, hsb.le⟩
      have hw₀ := hW.2.1 s hs'
      have hw₀' := hm.trans_lt (hw₀.2 hsb)
      rcases eq_or_lt_of_le hx.1 with hx₀ | hxp
      · rw [← hx₀]
        exact hw₀'
      · apply weighted_flow_step hW hs' ⟨hxp, hx.2⟩ hw₀'.le
        · intro t ht
          exact hu t ⟨ht.1.le, ht.2.le.trans hx.2⟩ s hs'
        · exact Or.inl ⟨hs.1, hw₀'⟩

private lemma weighted_flow_nonneg {a b : ℝ} {U W : ℝ → ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hU : weightedFlow a b U W) (hW : weightedFlow b a W U) :
    (∀ x ∈ Icc (0 : ℝ) a, ∀ r ∈ Icc (0 : ℝ) b, 0 ≤ U x r) ∧
    (∀ r ∈ Icc (0 : ℝ) b, ∀ x ∈ Icc (0 : ℝ) a, 0 ≤ W r x) := by
  have hS : IsCompact (Icc (0 : ℝ) a ×ˢ Icc (0 : ℝ) b) :=
    isCompact_Icc.prod isCompact_Icc
  have hT : IsCompact (Icc (0 : ℝ) b ×ˢ Icc (0 : ℝ) a) :=
    isCompact_Icc.prod isCompact_Icc
  have hS' : (Icc (0 : ℝ) a ×ˢ Icc (0 : ℝ) b).Nonempty :=
    ⟨(0, 0), ⟨⟨le_rfl, ha.le⟩, ⟨le_rfl, hb.le⟩⟩⟩
  have hT' : (Icc (0 : ℝ) b ×ˢ Icc (0 : ℝ) a).Nonempty :=
    ⟨(0, 0), ⟨⟨le_rfl, hb.le⟩, ⟨le_rfl, ha.le⟩⟩⟩
  obtain ⟨⟨x, r⟩, hxr, hminU⟩ := hS.exists_isMinOn hS' hU.1
  obtain ⟨⟨s, y⟩, hsy, hminW⟩ := hT.exists_isMinOn hT' hW.1
  have hu : ∀ t ∈ Icc (0 : ℝ) a, ∀ q ∈ Icc (0 : ℝ) b, U x r ≤ U t q :=
    fun t ht q hq => hminU (show (t, q) ∈ Icc (0 : ℝ) a ×ˢ Icc (0 : ℝ) b from
      ⟨ht, hq⟩)
  have hw : ∀ q ∈ Icc (0 : ℝ) b, ∀ t ∈ Icc (0 : ℝ) a, W s y ≤ W q t :=
    fun q hq t ht => hminW (show (q, t) ∈ Icc (0 : ℝ) b ×ˢ Icc (0 : ℝ) a from
      ⟨hq, ht⟩)
  rcases le_total (U x r) (W s y) with h | h
  · have hw' : ∀ q ∈ Icc (0 : ℝ) b, ∀ t ∈ Icc (0 : ℝ) a, U x r ≤ W q t :=
      fun q hq t ht => h.trans (hw q hq t ht)
    have hn : 0 ≤ U x r := by
      by_contra! hneg
      exact lt_irrefl _ (weighted_flow_strict hU hW hneg.le hu hw'
        (x := x) (r := r) hxr.1 hxr.2 (Or.inl hneg))
    exact ⟨fun t ht q hq => hn.trans (hu t ht q hq),
      fun q hq t ht => hn.trans (hw' q hq t ht)⟩
  · have hu' : ∀ t ∈ Icc (0 : ℝ) a, ∀ q ∈ Icc (0 : ℝ) b, W s y ≤ U t q :=
      fun t ht q hq => h.trans (hu t ht q hq)
    have hn : 0 ≤ W s y := by
      by_contra! hneg
      exact lt_irrefl _ (weighted_flow_strict hW hU hneg.le hw hu'
        (x := s) (r := y) hsy.1 hsy.2 (Or.inl hneg))
    exact ⟨fun t ht q hq => hn.trans (hu' t ht q hq),
      fun q hq t ht => hn.trans (hw q hq t ht)⟩

private lemma weighted_deriv {f : ℝ → ℝ} {d x r w : ℝ}
    (hf : HasDerivAt f d r) (he : (x + r) * d = 2 * (w - f r)) :
    HasDerivAt (fun s => (x + s) ^ 2 * f s) (2 * (x + r) * w) r := by
  have h := (((hasDerivAt_id' r).const_add x).pow 2).mul hf
  convert h using 1
  norm_num
  <;> nlinarith [congrArg (fun t : ℝ => (x + r) * t) he]

private lemma kernel_flows (D : LiouvilleSphereData)
    (hSix : HasExactSixCriticalPoints D) (k : ℝ → ℝ → ℝ)
    (hk : kernelRegular D (D.X (D.a / 2)) (-D.Y (D.b / 2)) k)
    (σ : ℝ) (hs : σ = 1 ∨ σ = -1)
    (hσ : 0 < σ * deriv (fun x => k x 0) 0) :
    let A := D.X (D.a / 2)
    let C := -D.Y (D.b / 2)
    let U := fun x r => σ * deriv (fun t => k t (-r)) x
    let W := fun r x => σ * deriv (fun t => k x t) (-r)
    weightedFlow A C U W ∧ weightedFlow C A W U := by
  let A := D.X (D.a / 2)
  let C := -D.Y (D.b / 2)
  let U := fun x r => σ * deriv (fun t => k t (-r)) x
  let W := fun r x => σ * deriv (fun t => k x t) (-r)
  change weightedFlow A C U W ∧ weightedFlow C A W U
  have ha : 0 < A := D.hX_pos _ (no_period_inside D.ha
    ⟨by linarith [D.ha], by linarith [D.ha]⟩)
  have hc : 0 < C := neg_pos.mpr (D.hY_neg _ (no_period_inside D.hb
    ⟨by linarith [D.hb], by linarith [D.hb]⟩))
  have hsn : σ ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hx₀ : (0 : ℝ) ∈ Icc (0 : ℝ) A := ⟨le_rfl, ha.le⟩
  have hr₀ : (0 : ℝ) ∈ Icc (0 : ℝ) C := ⟨le_rfl, hc.le⟩
  have hz₀ : (0 : ℝ) ∈ Icc (-C) (0 : ℝ) := ⟨by linarith, le_rfl⟩
  have hneg : ∀ r ∈ Icc (0 : ℝ) C, -r ∈ Icc (-C) (0 : ℝ) :=
    fun r hr => ⟨neg_le_neg hr.2, neg_nonpos.mpr hr.1⟩
  have hU : ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2)
      (Icc (0 : ℝ) A ×ˢ Icc (0 : ℝ) C) := by
    have hm : MapsTo (fun p : ℝ × ℝ => (p.1, -p.2))
        (Icc (0 : ℝ) A ×ˢ Icc (0 : ℝ) C)
        (Icc (0 : ℝ) A ×ˢ Icc (-C) (0 : ℝ)) :=
      fun p hp => ⟨hp.1, hneg p.2 hp.2⟩
    have ht : Continuous (fun p : ℝ × ℝ => (p.1, -p.2)) := by fun_prop
    exact continuousOn_const.mul (hk.2.2.2.1.comp ht.continuousOn hm)
  have hW : ContinuousOn (fun p : ℝ × ℝ => W p.1 p.2)
      (Icc (0 : ℝ) C ×ˢ Icc (0 : ℝ) A) := by
    have hm : MapsTo (fun p : ℝ × ℝ => (p.2, -p.1))
        (Icc (0 : ℝ) C ×ˢ Icc (0 : ℝ) A)
        (Icc (0 : ℝ) A ×ˢ Icc (-C) (0 : ℝ)) :=
      fun p hp => ⟨hp.2, hneg p.1 hp.1⟩
    have ht : Continuous (fun p : ℝ × ℝ => (p.2, -p.1)) := by fun_prop
    exact continuousOn_const.mul (hk.2.2.2.2.1.comp ht.continuousOn hm)
  have he₀ := (hk.2.2.1 0 hx₀ 0 hz₀).2.2.2.2.1
  have heq₀ : deriv (fun t => k t 0) 0 = deriv (fun t => k 0 t) 0 := by
    linarith
  have hU₀ : ∀ x ∈ Icc (0 : ℝ) A, 0 ≤ U x 0 ∧ (x < A → 0 < U x 0) := by
    apply axis_sign_of_continuous (f := fun x => U x 0)
    · have ht : Continuous (fun x : ℝ => (x, (0 : ℝ))) := by fun_prop
      exact hU.comp ht.continuousOn (fun x hx => ⟨hx, hr₀⟩)
    · simpa [U] using hσ
    · intro x hx
      have hn := kernel_axis_x_ne D hSix k hk x hx
      simpa [U] using mul_ne_zero hsn hn
  have hW₀ : ∀ r ∈ Icc (0 : ℝ) C, 0 ≤ W r 0 ∧ (r < C → 0 < W r 0) := by
    apply axis_sign_of_continuous (f := fun r => W r 0)
    · have ht : Continuous (fun r : ℝ => (r, (0 : ℝ))) := by fun_prop
      exact hW.comp ht.continuousOn (fun r hr => ⟨hr, hx₀⟩)
    · simpa [W, heq₀] using hσ
    · intro r hr
      exact mul_ne_zero hsn (kernel_axis_z_ne D hSix k hk r hr)
  constructor
  · refine ⟨hU, hU₀, ?_⟩
    intro x hx r hr
    have h := hk.2.2.1 x hx (-r) (hneg r hr)
    have he := h.2.2.2.2.1
    have hd : HasDerivAt (fun s : ℝ => -s) (-1) r := by
      exact (hasDerivAt_id' r).neg
    have hh := (h.2.2.1.hasDerivAt.comp r hd).const_mul σ
    apply weighted_deriv (f := U x) hh
    dsimp [U, W]
    rw [sub_neg_eq_add] at he
    linear_combination -σ * he
  · refine ⟨hW, hW₀, ?_⟩
    intro r hr x hx
    have h := hk.2.2.1 x hx (-r) (hneg r hr)
    have he := h.2.2.2.2.1
    have hm := h.2.2.2.2.2
    have hh := h.2.2.2.1.hasDerivAt.const_mul σ
    apply weighted_deriv (f := W r) hh
    dsimp [U, W]
    rw [sub_neg_eq_add, hm] at he
    linear_combination σ * he

/-- **Glued analytic function `P`, divided-difference formula `(eq:kdiv)`, EPD PDE `(eq:epd)`,
and global strict sign propagation on `[0, A] × [-C, 0]` (Section 4.1)**:
under `HasPositiveCurvature D` and `HasExactSixCriticalPoints D`, putting `A = D.X (D.a / 2) > 0`
and `C = -D.Y (D.b / 2) > 0`, there exist `k : ℝ → ℝ → ℝ` (smooth on `[0, A] × [-C, 0]`) and
`σ ∈ {1, -1}` such that:
1. `k (D.X u) (D.Y v) = liouvilleCurvRaw D u v` off branch points and `k 0 0 = liouvilleBranchCurv D`,
2. Euler–Poisson–Darboux PDE `(x - z) ∂_z (∂_x k) = 2 (∂_x k - ∂_z k)` on `[0, A] × [-C, 0]`,
3. `σ * ∂_x k x z ≥ 0` and `σ * ∂_z k x z ≥ 0` on `[0, A] × [-C, 0]`,
4. `0 < σ * ∂_x k x z` on `[0, A] × [-C, 0] \ {(A, 0), (0, -C)}` and
   `0 < σ * ∂_z k x z` on `[0, A] × [-C, 0] \ {(A, 0), (0, -C)}`,
   with `k_x, k_z` continuous on `[0, A] × [-C, 0]` and `C¹` in both variables. -/
theorem pos_curv_k_epd_and_sign_propagation (D : LiouvilleSphereData)
    (hKpos : HasPositiveCurvature D) (hSix : HasExactSixCriticalPoints D) :
    let A := D.X (D.a / 2)
    let C := -D.Y (D.b / 2)
    ∃ (k : ℝ → ℝ → ℝ) (σ : ℝ),
      (σ = 1 ∨ σ = -1) ∧
      (∀ u v : ℝ, ¬ IsBranchPoint D (liouvilleProj D (u, v)) →
        k (D.X u) (D.Y v) = liouvilleCurvRaw D u v) ∧
      k 0 0 = liouvilleBranchCurv D ∧
      (∀ x ∈ Icc (0 : ℝ) A, ∀ z ∈ Icc (-C) (0 : ℝ),
        DifferentiableAt ℝ (fun x' => k x' z) x ∧
        DifferentiableAt ℝ (fun z' => k x z') z ∧
        DifferentiableAt ℝ (fun z' => deriv (fun x' => k x' z') x) z ∧
        DifferentiableAt ℝ (fun x' => deriv (fun z' => k x' z') z) x ∧
        (x - z) * deriv (fun z' => deriv (fun x' => k x' z') x) z =
          2 * (deriv (fun x' => k x' z) x - deriv (fun z' => k x z') z) ∧
        deriv (fun z' => deriv (fun x' => k x' z') x) z =
          deriv (fun x' => deriv (fun z' => k x' z') z) x) ∧
      ContinuousOn (fun q : ℝ × ℝ => deriv (fun x' => k x' q.2) q.1) (Icc (0 : ℝ) A ×ˢ Icc (-C) (0 : ℝ)) ∧
      ContinuousOn (fun q : ℝ × ℝ => deriv (fun z' => k q.1 z') q.2) (Icc (0 : ℝ) A ×ˢ Icc (-C) (0 : ℝ)) ∧
      ContinuousOn (fun q : ℝ × ℝ => deriv (fun z' => deriv (fun x' => k x' z') q.1) q.2)
        (Icc (0 : ℝ) A ×ˢ Icc (-C) (0 : ℝ)) ∧
      (∀ x ∈ Icc (0 : ℝ) A, ∀ z ∈ Icc (-C) (0 : ℝ),
        0 ≤ σ * deriv (fun x' => k x' z) x ∧
        0 ≤ σ * deriv (fun z' => k x z') z) ∧
      (∀ x ∈ Icc (0 : ℝ) A, ∀ z ∈ Icc (-C) (0 : ℝ),
        (x, z) ≠ (A, 0) → (x, z) ≠ (0, -C) →
        0 < σ * deriv (fun x' => k x' z) x ∧
        0 < σ * deriv (fun z' => k x z') z) := by
  let A := D.X (D.a / 2)
  let C := -D.Y (D.b / 2)
  have ha : 0 < A := D.hX_pos _ (no_period_inside D.ha
    ⟨by linarith [D.ha], by linarith [D.ha]⟩)
  have hc : 0 < C := neg_pos.mpr (D.hY_neg _ (no_period_inside D.hb
    ⟨by linarith [D.hb], by linarith [D.hb]⟩))
  obtain ⟨hX, hXa, hXmax, hY, hYb, hYmin⟩ := pos_curv_XY_monotone D hKpos
  obtain ⟨k, hk⟩ := analytic_kernel_exists D hKpos hX hXa hXmax hY hYb hYmin
  have hcoeff := kernel_origin_coeff D A C ha hc k hk
  have hn : deriv (fun x => k x 0) 0 ≠ 0 := by
    intro hz
    apply (six_grid_points_exhaust_critical D hSix).1
    rw [hcoeff, hz, zero_mul]
  obtain ⟨σ, hs, hσ⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      0 < σ * deriv (fun x => k x 0) 0 := by
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
  let U := fun x r => σ * deriv (fun t => k t (-r)) x
  let W := fun r x => σ * deriv (fun t => k x t) (-r)
  have hf : weightedFlow A C U W ∧ weightedFlow C A W U :=
    kernel_flows D hSix k hk σ hs hσ
  obtain ⟨hu, hw⟩ := weighted_flow_nonneg ha hc hf.1 hf.2
  refine ⟨k, σ, hs, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1,
    hk.2.2.2.2.1, hk.2.2.2.2.2, ?_, ?_⟩
  · intro x hx z hz
    have hr : -z ∈ Icc (0 : ℝ) C := ⟨by linarith [hz.2], by linarith [hz.1]⟩
    constructor
    · simpa [U] using hu x hx (-z) hr
    · simpa [W] using hw (-z) hr x hx
  · intro x hx z hz he₁ he₂
    have hr : -z ∈ Icc (0 : ℝ) C := ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have hne₁ : (x, -z) ≠ (A, 0) := by
      intro he
      have h₁ := congrArg Prod.fst he
      have h₂ := congrArg Prod.snd he
      change x = A at h₁
      change -z = 0 at h₂
      exact he₁ (Prod.ext h₁ (neg_eq_zero.mp h₂))
    have hne₂ : (-z, x) ≠ (C, 0) := by
      intro he
      have h₁ := congrArg Prod.fst he
      have h₂ := congrArg Prod.snd he
      change -z = C at h₁
      change x = 0 at h₂
      apply he₂
      exact Prod.ext h₂ (by linarith)
    constructor
    · have h := weighted_flow_strict hf.1 hf.2 (m := 0) le_rfl hu hw
        hx hr (Or.inr hne₁)
      simpa [U] using h
    · have h := weighted_flow_strict hf.2 hf.1 (m := 0) le_rfl hw hu
        hr hx (Or.inr hne₂)
      simpa [W] using h

end CausticsLiouville
