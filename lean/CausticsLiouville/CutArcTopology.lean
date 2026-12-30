-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CausticsLiouville.Defs
public import CausticsLiouville.Variation
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Connected.Basic

@[expose] public noncomputable section

open Set MeasureTheory Filter Topology

namespace CausticsLiouville

/-!
# Section 4.4: From Two Conjugate Minima to a Single Topological Cut Arc

Proves:
1. Circle nonalternation in arbitrary shifted intervals `(u, u + 2π)`.
2. Finite fibers of `h(θ) = γ(ℓ(θ), θ)` on `[0, 2π)` from fiber isolation and compactness.
3. Circle gap lemma (via bisection + nonalternation + `hconv_fiber_conj`): every open arc
   `(u, v)` (`0 < v - u < 2π`) with `h(u) = h(v)` contains a minimizing conjugate direction
   `θ* ∈ (u, v)` with `T₁_fin θ* ∧ ℓ(θ*) = T₁(θ*)`.
4. Single topological arc theorem (`single_cut_arc_of_two_minima`): if at most two directions
   `θ_a < θ_b` in `[0, 2π)` can satisfy `T₁_fin ∧ ℓ = T₁`, then both do, both have singleton
   fibers, `h` maps `[θ_a, θ_b]` homeomorphically onto `cutLocusOf cut`, so
   `Nonempty (Icc (0 : ℝ) 1 ≃ₜ cutLocusOf cut)`.
5. Branch-point singleton theorem (`branch_cut_locus_singleton`): from `hbranch_exp_inj` and
   `hunique_min_conj`, if `T₁ ≡ T₀ > 0` and `γ T₀ ≡ q`, then `ℓ ≡ T₀` and `cutLocusOf cut = {q}`.
-/

private lemma periodic_shift_int {α : Type*} {f : ℝ → α} {P : ℝ}
    (hf : ∀ x, f (x + P) = f x) (k : ℤ) (x : ℝ) :
    f (x + (k : ℝ) * P) = f x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : x + (((n : ℤ) + 1 : ℤ) : ℝ) * P = (x + ((n : ℤ) : ℝ) * P) + P := by push_cast; ring
    rw [h1, hf, ih]
  | pred n ih =>
    have h1 : (x + ((-(n : ℤ) - 1 : ℤ) : ℝ) * P) + P = x + ((-(n : ℤ) : ℤ) : ℝ) * P := by push_cast; ring
    rw [← hf (x + ((-(n : ℤ) - 1 : ℤ) : ℝ) * P), h1, ih]

private lemma mod_two_pi_mem (θ : ℝ) :
    θ - (⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ∈ Ico (0 : ℝ) (2 * Real.pi) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  refine ⟨by linarith [(le_div_iff₀ h2pi).mp (Int.floor_le (θ / (2 * Real.pi)))],
          by linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))]⟩

private lemma mod_interval_mem (u θ : ℝ) :
    ∃ k : ℤ, θ + (k : ℝ) * (2 * Real.pi) ∈ Ico u (u + 2 * Real.pi) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  let k : ℤ := -⌊(θ - u) / (2 * Real.pi)⌋
  refine ⟨k, ?_, ?_⟩
  · have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le ((θ - u) / (2 * Real.pi)))
    dsimp [k]; push_cast; linarith
  · have h2 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((θ - u) / (2 * Real.pi)))
    dsimp [k]; push_cast; linarith

/-- Shifted cyclic nonalternation: if `u < w < v < w' < u + 2π`, then `h u = h v` and
`h w = h w'` with `h u ≠ h w` contradicts `cut.hnonalternating`. -/
private lemma cyclic_nonalternating_false
    {M : Type*} [TopologicalSpace M]
    {γ : ℝ → ℝ → M} {y : ℝ → ℝ → ℝ} {T₁_fin : ℝ → Prop} {T₁ : ℝ → ℝ}
    (cut : CutLocusInputs M γ y T₁_fin T₁)
    (hγ_per : ∀ t θ, γ t (θ + 2 * Real.pi) = γ t θ)
    {u w v w' : ℝ}
    (huw : u < w) (hwv : w < v) (hvw' : v < w') (hw'u : w' < u + 2 * Real.pi)
    (huv : γ (cut.ℓ u) u = γ (cut.ℓ v) v)
    (hww' : γ (cut.ℓ w) w = γ (cut.ℓ w') w')
    (hne : γ (cut.ℓ u) u ≠ γ (cut.ℓ w) w) : False := by
  let h : ℝ → M := fun θ => γ (cut.ℓ θ) θ
  have hh_per : ∀ θ, h (θ + 2 * Real.pi) = h θ := fun θ => by
    dsimp [h]; rw [cut.hℓ_per, hγ_per]
  have hh_int : ∀ (k : ℤ) (θ : ℝ), h (θ + (k : ℝ) * (2 * Real.pi)) = h θ :=
    periodic_shift_int hh_per
  let k : ℤ := -⌊u / (2 * Real.pi)⌋
  let u₁ := u + (k : ℝ) * (2 * Real.pi)
  let w₁ := w + (k : ℝ) * (2 * Real.pi)
  let v₁ := v + (k : ℝ) * (2 * Real.pi)
  let w'₁ := w' + (k : ℝ) * (2 * Real.pi)
  have hu₁_mem : u₁ ∈ Ico (0 : ℝ) (2 * Real.pi) := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    have := mod_two_pi_mem u
    dsimp [u₁, k]; push_cast
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have huw₁ : u₁ < w₁ := by dsimp [u₁, w₁]; linarith
  have hwv₁ : w₁ < v₁ := by dsimp [w₁, v₁]; linarith
  have hvw'₁ : v₁ < w'₁ := by dsimp [v₁, w'₁]; linarith
  have hw'u₁ : w'₁ < u₁ + 2 * Real.pi := by dsimp [w'₁, u₁]; linarith
  have huv₁ : h u₁ = h v₁ := by rw [hh_int, hh_int]; exact huv
  have hww'₁ : h w₁ = h w'₁ := by rw [hh_int, hh_int]; exact hww'
  have hne₁ : h u₁ ≠ h w₁ := by rw [hh_int, hh_int]; exact hne
  have hsub : ∀ x, γ (cut.ℓ (x - 2 * Real.pi)) (x - 2 * Real.pi) = h x := fun x => by
    have := hh_per (x - 2 * Real.pi); simpa [h, sub_add_cancel] using this.symm
  by_cases h1 : w'₁ < 2 * Real.pi
  · have hna := cut.hnonalternating u₁ v₁ w₁ w'₁
      hu₁_mem ⟨by linarith [hu₁_mem.1], by linarith⟩
      ⟨by linarith [hu₁_mem.1], by linarith⟩ ⟨by linarith [hu₁_mem.1], h1⟩
      (by linarith) (by linarith) huv₁ hww'₁ hne₁
    exact hna (Or.inl ⟨huw₁, hwv₁, hvw'₁⟩)
  · push Not at h1
    by_cases h2 : v₁ < 2 * Real.pi
    · have hna := cut.hnonalternating u₁ v₁ (w'₁ - 2 * Real.pi) w₁
        hu₁_mem ⟨by linarith [hu₁_mem.1], h2⟩
        ⟨by linarith, by linarith [hu₁_mem.2]⟩ ⟨by linarith [hu₁_mem.1], by linarith⟩
        (by linarith) (by linarith) huv₁ (by rw [hsub]; exact hww'₁.symm)
        (by rw [hsub, ← hww'₁]; exact hne₁)
      exact hna (Or.inr ⟨by linarith, huw₁, hwv₁⟩)
    · push Not at h2
      by_cases h3 : w₁ < 2 * Real.pi
      · have hna := cut.hnonalternating (v₁ - 2 * Real.pi) u₁ (w'₁ - 2 * Real.pi) w₁
          ⟨by linarith, by linarith [hu₁_mem.2]⟩ hu₁_mem
          ⟨by linarith, by linarith [hu₁_mem.2]⟩ ⟨by linarith [hu₁_mem.1], h3⟩
          (by linarith) (by linarith) (by rw [hsub]; exact huv₁.symm)
          (by rw [hsub]; exact hww'₁.symm) (by rw [hsub, hsub, ← huv₁, ← hww'₁]; exact hne₁)
        exact hna (Or.inl ⟨by linarith, by linarith, huw₁⟩)
      · push Not at h3
        have hna := cut.hnonalternating (v₁ - 2 * Real.pi) u₁ (w₁ - 2 * Real.pi) (w'₁ - 2 * Real.pi)
          ⟨by linarith, by linarith [hu₁_mem.2]⟩ hu₁_mem
          ⟨by linarith, by linarith [hu₁_mem.2]⟩ ⟨by linarith, by linarith [hu₁_mem.2]⟩
          (by linarith) (by linarith) (by rw [hsub]; exact huv₁.symm)
          (by rw [hsub, hsub]; exact hww'₁) (by rw [hsub, hsub, ← huv₁]; exact hne₁)
        exact hna (Or.inr ⟨by linarith, by linarith, by linarith⟩)

/-- **Circle gap lemma (Section 4.4)**:
if `u < v < u + 2π` and `h(u) = h(v)`, then there exists `θ ∈ (u, v)` whose reduction
`θ_mod = θ - ⌊θ / (2π)⌋ * 2π ∈ [0, 2π)` is a minimizing conjugate direction
(`T₁_fin θ_mod ∧ cut.ℓ θ_mod = T₁ θ_mod`). -/
private lemma circle_gap_lemma
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {γ : ℝ → ℝ → M} {y : ℝ → ℝ → ℝ} {T₁_fin : ℝ → Prop} {T₁ : ℝ → ℝ}
    (cut : CutLocusInputs M γ y T₁_fin T₁)
    (hγ_cont : Continuous (fun q : ℝ × ℝ => γ q.1 q.2))
    (hγ_per : ∀ t θ, γ t (θ + 2 * Real.pi) = γ t θ)
    (hisol : ∀ θ, ∃ δ > 0, ∀ φ, 0 < |φ| → |φ| < δ →
      γ (cut.ℓ (θ + φ)) (θ + φ) ≠ γ (cut.ℓ θ) θ)
    {u v : ℝ} (huv_lt : u < v) (huv_2pi : v < u + 2 * Real.pi)
    (huv_eq : γ (cut.ℓ u) u = γ (cut.ℓ v) v) :
    ∃ θ ∈ Ioo u v,
      T₁_fin (θ - (⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)) ∧
      cut.ℓ (θ - (⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)) =
        T₁ (θ - (⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)) := by
  let h : ℝ → M := fun θ => γ (cut.ℓ θ) θ
  let mod2pi : ℝ → ℝ := fun θ => θ - (⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)
  have hh_cont : Continuous h := hγ_cont.comp (cut.hℓ_cont.prodMk continuous_id)
  have hh_per : ∀ θ, h (θ + 2 * Real.pi) = h θ := fun θ => by
    dsimp [h]; rw [cut.hℓ_per, hγ_per]
  have hh_int : ∀ (k : ℤ) (θ : ℝ), h (θ + (k : ℝ) * (2 * Real.pi)) = h θ :=
    periodic_shift_int hh_per
  have hh_mod : ∀ θ, h (mod2pi θ) = h θ := fun θ => by
    have h1 : mod2pi θ = θ + ((-⌊θ / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) := by
      dsimp [mod2pi]; push_cast; ring
    rw [h1, hh_int]
  -- Step 1: Every fiber inside a compact interval [u, v] is finite
  have hfiber_fin : {w ∈ Icc u v | h w = h u}.Finite := by
    by_contra hinf
    have hsub_inf : ({w ∈ Icc u v | h w = h u} : Set ℝ).Infinite := hinf
    let emb : ℕ ↪ {w ∈ Icc u v | h w = h u} := Set.Infinite.natEmbedding _ hsub_inf
    let f : ℕ → ℝ := fun n => (emb n).1
    have hf_inj : Function.Injective f := fun a b hab => emb.injective (Subtype.ext hab)
    have hf_mem : ∀ n, f n ∈ {w ∈ Icc u v | h w = h u} := fun n => (emb n).2
    obtain ⟨θ_lim, _, φ, hφ_mono, hφ_tend⟩ :=
      isCompact_Icc.tendsto_subseq (fun n => (hf_mem n).1)
    have hlim_eq : h θ_lim = h u := by
      have h1 : Tendsto (fun n => h (f (φ n))) atTop (𝓝 (h θ_lim)) :=
        (hh_cont.tendsto θ_lim).comp hφ_tend
      have h2 : Tendsto (fun n => h (f (φ n))) atTop (𝓝 (h u)) := by
        simpa only [fun n => (hf_mem (φ n)).2] using tendsto_const_nhds
      exact tendsto_nhds_unique h1 h2
    obtain ⟨δ, hδ, hδ_isol⟩ := hisol θ_lim
    have hev := hφ_tend.eventually (Metric.ball_mem_nhds θ_lim hδ)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    have hne_or : f (φ N) ≠ θ_lim ∨ f (φ (N + 1)) ≠ θ_lim := by
      by_contra hboth; push Not at hboth
      have h1 : φ N = φ (N + 1) := hf_inj (hboth.1.trans hboth.2.symm)
      have h2 : φ N < φ (N + 1) := hφ_mono (Nat.lt_succ_self N)
      omega
    rcases hne_or with hne | hne
    · have hdist : |f (φ N) - θ_lim| < δ := by
        simpa [Metric.mem_ball, Real.dist_eq] using hN N le_rfl
      have hcontra := hδ_isol (f (φ N) - θ_lim) (abs_pos.mpr (sub_ne_zero.mpr hne)) hdist
      rw [add_sub_cancel] at hcontra
      exact hcontra ((hf_mem (φ N)).2.trans hlim_eq.symm)
    · have hdist : |f (φ (N + 1)) - θ_lim| < δ := by
        simpa [Metric.mem_ball, Real.dist_eq] using hN (N + 1) (Nat.le_succ N)
      have hcontra := hδ_isol (f (φ (N + 1)) - θ_lim) (abs_pos.mpr (sub_ne_zero.mpr hne)) hdist
      rw [add_sub_cancel] at hcontra
      exact hcontra ((hf_mem (φ (N + 1))).2.trans hlim_eq.symm)
  -- Step 2: Find adjacent points u₁ < v₁ in {w ∈ [u, v] | h w = h u} (so no w ∈ (u₁, v₁) has h w = h u)
  have hex_adj : ∃ u₁ v₁, u ≤ u₁ ∧ u₁ < v₁ ∧ v₁ ≤ v ∧ h u₁ = h u ∧ h v₁ = h u ∧
      ∀ w ∈ Ioo u₁ v₁, h w ≠ h u := by
    let S : Set ℝ := {w ∈ Icc u v | h w = h u ∧ u < w}
    have hS_fin : S.Finite := hfiber_fin.subset (fun w hw => ⟨hw.1, hw.2.1⟩)
    have hS_ne : S.Nonempty := ⟨v, ⟨huv_lt.le, le_rfl⟩, huv_eq.symm, huv_lt⟩
    obtain ⟨v₁, hv₁_mem, hv₁_min⟩ := hS_fin.exists_minimal hS_ne
    refine ⟨u, v₁, le_rfl, hv₁_mem.2.2, hv₁_mem.1.2, rfl, hv₁_mem.2.1, fun w hw hwu => ?_⟩
    have hwS : w ∈ S := ⟨⟨hw.1.le, hw.2.le.trans hv₁_mem.1.2⟩, hwu, hw.1⟩
    exact absurd (hv₁_min hwS hw.2.le) (not_le.mpr hw.2)
  obtain ⟨u₁, v₁, hu₁_ge, hu₁v₁, hv₁_le, hu₁_eq, hv₁_eq, hno_mid⟩ := hex_adj
  have huv₁_eq : h u₁ = h v₁ := hu₁_eq.trans hv₁_eq.symm
  have huv₁_2pi : v₁ < u₁ + 2 * Real.pi := by linarith
  -- Bisection step: checks conj on mod2pi ((a+b)/2)
  have hbisect : ∀ a b : ℝ, a < b → b < a + 2 * Real.pi → h a = h b →
      (T₁_fin (mod2pi ((a + b) / 2)) ∧ cut.ℓ (mod2pi ((a + b) / 2)) = T₁ (mod2pi ((a + b) / 2))) ∨
      ∃ a' b' : ℝ, a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ b' - a' ≤ (b - a) / 2 ∧ h a' = h b' ∧
        (h ((a + b) / 2) ≠ h a → a < a' ∧ b' < b) := by
    intro a b hab hab2p hab_eq
    let m := (a + b) / 2
    by_cases hconj : T₁_fin (mod2pi m) ∧ cut.ℓ (mod2pi m) = T₁ (mod2pi m)
    · exact Or.inl hconj
    · right
      by_cases hm_eq : h m = h a
      · exact ⟨a, m, le_rfl, by dsimp [m]; linarith, by dsimp [m]; linarith,
          by dsimp [m]; linarith, hm_eq.symm, fun hne => (hne hm_eq).elim⟩
      · have hex_alt : ∃ φ ∈ Ico (0 : ℝ) (2 * Real.pi), h φ = h (mod2pi m) ∧
            ∀ k : ℤ, φ - mod2pi m ≠ 2 * (k : ℝ) * Real.pi := by
          by_contra hall; push Not at hall
          exact hconj (cut.hunique_min_conj (mod2pi m) hall)
        obtain ⟨φ, _, hφ_eq, hφ_ne⟩ := hex_alt
        obtain ⟨k, hk_mem⟩ := mod_interval_mem a φ
        let m' := φ + (k : ℝ) * (2 * Real.pi)
        have hm'_eq : h m' = h m := by rw [hh_int, hφ_eq, hh_mod]
        have hm'_ne_m : m' ≠ m := by
          intro heq
          let q : ℤ := ⌊m / (2 * Real.pi)⌋
          have := hφ_ne (q - k)
          apply this
          dsimp [mod2pi, q, m'] at heq ⊢; push_cast; linarith
        have hm'_ne_a : m' ≠ a := fun heq => hm_eq (hm'_eq.symm.trans (heq ▸ rfl))
        have hm'_ne_b : m' ≠ b := fun heq => hm_eq (hm'_eq.symm.trans (heq ▸ hab_eq.symm))
        have hm'_gt_a : a < m' := lt_of_le_of_ne hk_mem.1 (Ne.symm hm'_ne_a)
        have hm'_lt_b : m' < b := by
          by_contra hge; push Not at hge
          have hgt : b < m' := lt_of_le_of_ne hge (Ne.symm hm'_ne_b)
          exact cyclic_nonalternating_false cut hγ_per
            (by dsimp [m]; linarith) (by dsimp [m]; linarith) hgt hk_mem.2
            hab_eq hm'_eq.symm (Ne.symm hm_eq)
        rcases lt_or_gt_of_ne hm'_ne_m with hlt | hgt
        · exact ⟨m', m, hm'_gt_a.le, hlt, by dsimp [m]; linarith,
            by dsimp [m]; linarith, hm'_eq, fun _ => ⟨hm'_gt_a, by dsimp [m]; linarith⟩⟩
        · exact ⟨m, m', by dsimp [m]; linarith, hgt, hm'_lt_b.le,
            by dsimp [m]; linarith, hm'_eq.symm, fun _ => ⟨by dsimp [m]; linarith, hm'_lt_b⟩⟩
  -- Step 3: First bisection step on [u₁, v₁]
  rcases hbisect u₁ v₁ hu₁v₁ huv₁_2pi huv₁_eq with hmid_conj | ⟨a₀, b₀, _, ha₀b₀, _, _, ha₀b₀_eq, hstrict⟩
  · exact ⟨(u₁ + v₁) / 2, ⟨by linarith, by linarith⟩, hmid_conj⟩
  have hmid_ne : h ((u₁ + v₁) / 2) ≠ h u₁ := by
    rw [hu₁_eq]; exact hno_mid ((u₁ + v₁) / 2) ⟨by linarith, by linarith⟩
  obtain ⟨ha₀_gt, hb₀_lt⟩ := hstrict hmid_ne
  -- Step 4: Nested bisection inside [a₀, b₀] ⊂ (u, v)
  by_contra hno_conj
  push Not at hno_conj
  have hstep : ∀ (p : {q : ℝ × ℝ // a₀ ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ b₀ ∧ h q.1 = h q.2}),
      ∃ p' : {q : ℝ × ℝ // a₀ ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ b₀ ∧ h q.1 = h q.2},
        p.1.1 ≤ p'.1.1 ∧ p'.1.2 ≤ p.1.2 ∧ p'.1.2 - p'.1.1 ≤ (p.1.2 - p.1.1) / 2 := by
    rintro ⟨⟨a, b⟩, ha, hab, hb, heq⟩
    have h2p : b < a + 2 * Real.pi := by linarith
    rcases hbisect a b hab h2p heq with hmid | ⟨a', b', ha', ha'b', hb', hlen, heq', _⟩
    · exfalso
      have hm_ioo : (a + b) / 2 ∈ Ioo u v := ⟨by linarith, by linarith⟩
      exact hno_conj ((a + b) / 2) hm_ioo hmid.1 hmid.2
    · exact ⟨⟨(a', b'), ha.trans ha', ha'b', hb'.trans hb, heq'⟩, ha', hb', hlen⟩
  choose next hnext_l hnext_r hnext_len using hstep
  let seq : ℕ → {q : ℝ × ℝ // a₀ ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ b₀ ∧ h q.1 = h q.2} :=
    Nat.rec ⟨(a₀, b₀), le_rfl, ha₀b₀, le_rfl, ha₀b₀_eq⟩ (fun _ p => next p)
  have hlen_bound : ∀ n : ℕ, (seq n).1.2 - (seq n).1.1 ≤ (b₀ - a₀) / 2 ^ n := by
    intro n
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      have h1 := hnext_len (seq n)
      calc (seq (n + 1)).1.2 - (seq (n + 1)).1.1
          ≤ ((seq n).1.2 - (seq n).1.1) / 2 := h1
        _ ≤ ((b₀ - a₀) / 2 ^ n) / 2 := by linarith
        _ = (b₀ - a₀) / 2 ^ (n + 1) := by rw [pow_succ]; ring
  obtain ⟨θ_star, hθ_mem, φ, hφ_mono, hφ_tend⟩ :=
    isCompact_Icc.tendsto_subseq (fun n : ℕ => show (seq n).1.1 ∈ Icc a₀ b₀ from
      ⟨(seq n).2.1, (seq n).2.2.1.le.trans (seq n).2.2.2.1⟩)
  have hθ_ioo : θ_star ∈ Ioo u v := ⟨by linarith [hθ_mem.1], by linarith [hθ_mem.2]⟩
  have hconj_star : T₁_fin (mod2pi θ_star) ∧ cut.ℓ (mod2pi θ_star) = T₁ (mod2pi θ_star) := by
    apply cut.hconv_fiber_conj (mod2pi θ_star)
    intro δ hδ
    have hdiff_tend : Tendsto (fun n : ℕ => (b₀ - a₀) / (2 : ℝ) ^ (φ n)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h1 : Tendsto (fun n : ℕ => (b₀ - a₀) * (1 / 2 : ℝ) ^ (φ n)) atTop (𝓝 ((b₀ - a₀) * 0)) :=
        (hpow.comp hφ_mono.tendsto_atTop).const_mul (b₀ - a₀)
      rw [mul_zero] at h1
      convert h1 using 1
      ext n; rw [one_div, inv_pow, div_eq_mul_inv]
    have hev1 := hφ_tend.eventually (Metric.ball_mem_nhds θ_star (half_pos hδ))
    have hev2 := hdiff_tend.eventually (Iio_mem_nhds (half_pos hδ))
    obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
    have hdist_a : |(seq (φ n)).1.1 - θ_star| < δ / 2 := by
      simpa [Metric.mem_ball, Real.dist_eq] using hn1
    have hba : (seq (φ n)).1.2 - (seq (φ n)).1.1 < δ / 2 :=
      lt_of_le_of_lt (hlen_bound (φ n)) hn2
    have hba_pos : 0 < (seq (φ n)).1.2 - (seq (φ n)).1.1 := sub_pos.mpr (seq (φ n)).2.2.1
    let shift : ℤ := -⌊θ_star / (2 * Real.pi)⌋
    let p1 := (seq (φ n)).1.1 + (shift : ℝ) * (2 * Real.pi)
    let p2 := (seq (φ n)).1.2 + (shift : ℝ) * (2 * Real.pi)
    have hp1_sub : p1 - mod2pi θ_star = (seq (φ n)).1.1 - θ_star := by
      dsimp [p1, mod2pi, shift]; push_cast; ring
    have hp2_sub : p2 - mod2pi θ_star = (seq (φ n)).1.2 - θ_star := by
      dsimp [p2, mod2pi, shift]; push_cast; ring
    refine ⟨p1, p2, by rw [hp1_sub]; linarith, ?_, ?_, ?_⟩
    · rw [hp2_sub]
      have htri : |(seq (φ n)).1.2 - θ_star| ≤
          |(seq (φ n)).1.2 - (seq (φ n)).1.1| + |(seq (φ n)).1.1 - θ_star| := by
        have : (seq (φ n)).1.2 - θ_star = ((seq (φ n)).1.2 - (seq (φ n)).1.1) + ((seq (φ n)).1.1 - θ_star) := by ring
        rw [this]; exact abs_add_le _ _
      rw [abs_of_pos hba_pos] at htri
      linarith
    · intro heq; exact (seq (φ n)).2.2.1.ne (by dsimp [p1, p2] at heq; linarith)
    · change h p1 = h p2
      rw [hh_int, hh_int]; exact (seq (φ n)).2.2.2.2
  exact hno_conj θ_star hθ_ioo hconj_star.1 hconj_star.2

/-- **Single topological cut arc theorem (Section 4.4)**:
Suppose `M` is Hausdorff (`T2Space M`), `γ(ℓ(θ), θ)` is continuous and `2π`-periodic in `θ`,
every fiber point is isolated, and there are at most two directions `θ_a < θ_b` in `[0, 2π)`
where `T₁_fin θ ∧ cut.ℓ θ = T₁ θ` can hold. Then:
(1) both `θ_a` and `θ_b` satisfy `T₁_fin ∧ cut.ℓ = T₁` and have singleton fibers in `[0, 2π)`,
(2) `h` maps `[θ_a, θ_b]` homeomorphically onto `cutLocusOf cut`, so
    `Nonempty (Icc (0 : ℝ) 1 ≃ₜ cutLocusOf cut)`. -/
theorem single_cut_arc_of_two_minima
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {γ : ℝ → ℝ → M} {y : ℝ → ℝ → ℝ} {T₁_fin : ℝ → Prop} {T₁ : ℝ → ℝ}
    (cut : CutLocusInputs M γ y T₁_fin T₁)
    (hγ_cont : Continuous (fun q : ℝ × ℝ => γ q.1 q.2))
    (hγ_per : ∀ t θ, γ t (θ + 2 * Real.pi) = γ t θ)
    (hisol : ∀ θ, ∃ δ > 0, ∀ φ, 0 < |φ| → |φ| < δ →
      γ (cut.ℓ (θ + φ)) (θ + φ) ≠ γ (cut.ℓ θ) θ)
    {θ_a θ_b : ℝ} (hθa : θ_a ∈ Ico (0 : ℝ) (2 * Real.pi))
    (hθb : θ_b ∈ Ico (0 : ℝ) (2 * Real.pi)) (hab : θ_a < θ_b)
    (honly_two : ∀ θ ∈ Ico (0 : ℝ) (2 * Real.pi),
      T₁_fin θ → cut.ℓ θ = T₁ θ → θ = θ_a ∨ θ = θ_b) :
    (T₁_fin θ_a ∧ cut.ℓ θ_a = T₁ θ_a) ∧
    (T₁_fin θ_b ∧ cut.ℓ θ_b = T₁ θ_b) ∧
    (∀ θ ∈ Ico (0 : ℝ) (2 * Real.pi), γ (cut.ℓ θ) θ = γ (cut.ℓ θ_a) θ_a → θ = θ_a) ∧
    (∀ θ ∈ Ico (0 : ℝ) (2 * Real.pi), γ (cut.ℓ θ) θ = γ (cut.ℓ θ_b) θ_b → θ = θ_b) ∧
    Nonempty (Icc (0 : ℝ) 1 ≃ₜ cutLocusOf cut) := by
  let h : ℝ → M := fun θ => γ (cut.ℓ θ) θ
  let mod2pi : ℝ → ℝ := fun θ => θ - (⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)
  have hh_cont : Continuous h := hγ_cont.comp (cut.hℓ_cont.prodMk continuous_id)
  have hh_per : ∀ θ, h (θ + 2 * Real.pi) = h θ := fun θ => by
    dsimp [h]; rw [cut.hℓ_per, hγ_per]
  have hh_int : ∀ (k : ℤ) (θ : ℝ), h (θ + (k : ℝ) * (2 * Real.pi)) = h θ :=
    periodic_shift_int hh_per
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  -- Helper: mod2pi θ = θ if θ ∈ [0, 2π), and mod2pi θ = θ - 2π if θ ∈ [2π, 4π)
  have hmod_eq0 : ∀ θ, 0 ≤ θ → θ < 2 * Real.pi → mod2pi θ = θ := by
    intro θ h0 hlt
    have hfl : ⌊θ / (2 * Real.pi)⌋ = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨div_nonneg h0 h2pi_pos.le, (div_lt_one h2pi_pos).mpr hlt⟩
    dsimp [mod2pi]; rw [hfl]; simp
  have hmod_eq1 : ∀ θ, 2 * Real.pi ≤ θ → θ < 4 * Real.pi → mod2pi θ = θ - 2 * Real.pi := by
    intro θ hge hlt
    have hfl : ⌊θ / (2 * Real.pi)⌋ = 1 :=
      Int.floor_eq_iff.mpr ⟨by rw [Int.cast_one]; exact (one_le_div h2pi_pos).mpr hge,
        by rw [Int.cast_one]; exact (div_lt_iff₀ h2pi_pos).mpr (by linarith)⟩
    dsimp [mod2pi]; rw [hfl]; simp
  -- Fact 1: No two distinct points u < v in [θ_a, θ_b] or in [θ_b, θ_a + 2π] with v - u < 2π can have h u = h v
  have hno_pair_ab : ∀ u v, θ_a ≤ u → u < v → v ≤ θ_b → h u ≠ h v := by
    intro u v hu huv hv heq
    obtain ⟨θ, hθ, hconj⟩ := circle_gap_lemma cut hγ_cont hγ_per hisol huv (by linarith [hθa.1, hθb.2]) heq
    have hθ_m : θ - (⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) = θ :=
      hmod_eq0 θ (by linarith [hθa.1, hθ.1]) (by linarith [hθb.2, hθ.2])
    have hθ_mem : θ ∈ Ico (0 : ℝ) (2 * Real.pi) := ⟨by linarith [hθa.1, hθ.1], by linarith [hθb.2, hθ.2]⟩
    rw [hθ_m] at hconj
    rcases honly_two θ hθ_mem hconj.1 hconj.2 with rfl | rfl <;> linarith [hθ.1, hθ.2]
  have hno_pair_ba : ∀ u v, θ_b ≤ u → u < v → v ≤ θ_a + 2 * Real.pi → h u ≠ h v := by
    intro u v hu huv hv heq
    obtain ⟨θ, hθ, hconj⟩ := circle_gap_lemma cut hγ_cont hγ_per hisol huv (by linarith [hab]) heq
    by_cases hlt : θ < 2 * Real.pi
    · have hθ_m : θ - (⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) = θ :=
        hmod_eq0 θ (by linarith [hθb.1, hθ.1]) hlt
      have hθ_mem : θ ∈ Ico (0 : ℝ) (2 * Real.pi) := ⟨by linarith [hθb.1, hθ.1], hlt⟩
      rw [hθ_m] at hconj
      rcases honly_two θ hθ_mem hconj.1 hconj.2 with rfl | rfl <;> linarith [hθ.1, hab]
    · push Not at hlt
      have hθ_m : θ - (⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) = θ - 2 * Real.pi :=
        hmod_eq1 θ hlt (by linarith [hθ.2, hθa.2])
      have hθ_mem : θ - 2 * Real.pi ∈ Ico (0 : ℝ) (2 * Real.pi) := ⟨by linarith, by linarith [hθ.2, hθa.2]⟩
      rw [hθ_m] at hconj
      rcases honly_two (θ - 2 * Real.pi) hθ_mem hconj.1 hconj.2 with h1 | h1 <;> linarith [hθ.2, hab]
  -- Fact 2: Singleton fibers for θ_a and θ_b in [0, 2π)
  have hsing_a : ∀ θ ∈ Ico (0 : ℝ) (2 * Real.pi), h θ = h θ_a → θ = θ_a := by
    intro θ hθ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- θ ∈ [0, θ_a) ⇒ θ + 2π ∈ (θ_b, θ_a + 2π) and h(θ + 2π) = h(θ_a + 2π)
      exact hno_pair_ba (θ + 2 * Real.pi) (θ_a + 2 * Real.pi)
        (by linarith [hθ.1, hθb.2]) (by linarith) le_rfl (by rw [hh_per, hh_per]; exact heq)
    · rcases le_or_gt θ θ_b with hle | hgtb
      · exact hno_pair_ab θ_a θ le_rfl hgt hle heq.symm
      · exact hno_pair_ba θ (θ_a + 2 * Real.pi) hgtb.le (by linarith [hθ.2, hθa.1]) le_rfl
          (by rw [hh_per]; exact heq)
  have hsing_b : ∀ θ ∈ Ico (0 : ℝ) (2 * Real.pi), h θ = h θ_b → θ = θ_b := by
    intro θ hθ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases le_or_gt θ_a θ with hle | hlta
      · exact hno_pair_ab θ θ_b hle hlt le_rfl heq
      · exact hno_pair_ba θ_b (θ + 2 * Real.pi) le_rfl (by linarith [hθ.1, hθb.2]) (by linarith)
          (by rw [hh_per]; exact heq.symm)
    · exact hno_pair_ba θ_b θ le_rfl hgt (by linarith [hθ.2, hθa.1]) heq.symm
  -- Therefore both θ_a and θ_b are minimizing conjugate directions!
  have hconj_a : T₁_fin θ_a ∧ cut.ℓ θ_a = T₁ θ_a :=
    cut.hunique_min_conj θ_a (fun φ hφ hfeq => ⟨0, by rw [hsing_a φ hφ hfeq]; simp⟩)
  have hconj_b : T₁_fin θ_b ∧ cut.ℓ θ_b = T₁ θ_b :=
    cut.hunique_min_conj θ_b (fun φ hφ hfeq => ⟨0, by rw [hsing_b φ hφ hfeq]; simp⟩)
  -- Fact 3: h '' [θ_a, θ_b] = cutLocusOf cut
  have himg : h '' Icc θ_a θ_b = cutLocusOf cut := by
    apply Subset.antisymm
    · rintro _ ⟨θ, _, rfl⟩; exact ⟨θ, rfl⟩
    · rintro _ ⟨θ, rfl⟩
      let θ' := mod2pi θ
      have hθ'_mem : θ' ∈ Ico (0 : ℝ) (2 * Real.pi) := mod_two_pi_mem θ
      have hθ'_eq : h θ' = h θ := by
        have h1 : θ' = θ + ((-⌊θ / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) := by
          dsimp [θ', mod2pi]; push_cast; ring
        rw [h1, hh_int]
      change h θ ∈ h '' Icc θ_a θ_b
      rw [← hθ'_eq]
      by_cases hin : θ' ∈ Icc θ_a θ_b
      · exact ⟨θ', hin, rfl⟩
      · -- θ' ∉ [θ_a, θ_b], so θ' is not θ_a and not θ_b, hence not minimizing conjugate!
        have hne_a : θ' ≠ θ_a := fun heq => hin ⟨heq.ge, heq ▸ hab.le⟩
        have hne_b : θ' ≠ θ_b := fun heq => hin ⟨heq ▸ hab.le, heq.le⟩
        have hnot_conj : ¬ (T₁_fin θ' ∧ cut.ℓ θ' = T₁ θ') := fun hc =>
          (honly_two θ' hθ'_mem hc.1 hc.2).elim hne_a hne_b
        have hex_alt : ∃ φ ∈ Ico (0 : ℝ) (2 * Real.pi), h φ = h θ' ∧
            ∀ k : ℤ, φ - θ' ≠ 2 * (k : ℝ) * Real.pi := by
          by_contra hall; push Not at hall
          exact hnot_conj (cut.hunique_min_conj θ' hall)
        obtain ⟨φ, hφ_mem, hφ_eq, hφ_ne⟩ := hex_alt
        have hφ_ne_θ' : φ ≠ θ' := fun heq => hφ_ne 0 (by simp [heq])
        have hφ_in : φ ∈ Icc θ_a θ_b := by
          by_contra hout
          -- Both θ' and φ lie outside [θ_a, θ_b], hence shift into (θ_b, θ_a + 2π) as distinct points!
          let ψ₁ := if θ' < θ_a then θ' + 2 * Real.pi else θ'
          let ψ₂ := if φ < θ_a then φ + 2 * Real.pi else φ
          have hψ₁_mem : ψ₁ ∈ Ioo θ_b (θ_a + 2 * Real.pi) := by
            dsimp [ψ₁]; split_ifs with hlt
            · exact ⟨by linarith [hθ'_mem.1, hθb.2], by linarith⟩
            · push Not at hlt
              have hgtb : θ_b < θ' := lt_of_not_ge (fun hle => hin ⟨hlt, hle⟩)
              exact ⟨hgtb, by linarith [hθ'_mem.2, hθa.1]⟩
          have hψ₂_mem : ψ₂ ∈ Ioo θ_b (θ_a + 2 * Real.pi) := by
            dsimp [ψ₂]; split_ifs with hlt
            · exact ⟨by linarith [hφ_mem.1, hθb.2], by linarith⟩
            · push Not at hlt
              have hgtb : θ_b < φ := lt_of_not_ge (fun hle => hout ⟨hlt, hle⟩)
              exact ⟨hgtb, by linarith [hφ_mem.2, hθa.1]⟩
          have hψ_eq : h ψ₁ = h ψ₂ := by
            dsimp [ψ₁, ψ₂]; split_ifs <;> simp [hh_per, hφ_eq]
          have hψ_ne : ψ₁ ≠ ψ₂ := by
            intro heq
            dsimp [ψ₁, ψ₂] at heq
            split_ifs at heq with h1 h2 h2
            · exact hφ_ne_θ' (by linarith)
            · exact hφ_ne 1 (by push_cast; linarith)
            · exact hφ_ne (-1) (by push_cast; linarith)
            · exact hφ_ne_θ' heq.symm
          rcases lt_or_gt_of_ne hψ_ne with hlt | hgt
          · exact hno_pair_ba ψ₁ ψ₂ hψ₁_mem.1.le hlt hψ₂_mem.2.le hψ_eq
          · exact hno_pair_ba ψ₂ ψ₁ hψ₂_mem.1.le hgt hψ₁_mem.2.le hψ_eq.symm
        exact ⟨φ, hφ_in, hφ_eq⟩
  -- Fact 4: Homeomorphism Icc 0 1 ≃ₜ cutLocusOf cut via t ↦ h(θ_a + t * (θ_b - θ_a))
  refine ⟨hconj_a, hconj_b, hsing_a, hsing_b, ?_⟩
  let g : Icc (0 : ℝ) 1 → cutLocusOf cut :=
    fun t => ⟨h (θ_a + t.1 * (θ_b - θ_a)), ⟨θ_a + t.1 * (θ_b - θ_a), rfl⟩⟩
  have hg_cont : Continuous g :=
    (hh_cont.comp (continuous_const.add
      (continuous_subtypeVal.mul continuous_const))).subtype_mk _
  have hg_inj : Function.Injective g := by
    intro t₁ t₂ heq
    have hval : h (θ_a + t₁.1 * (θ_b - θ_a)) = h (θ_a + t₂.1 * (θ_b - θ_a)) :=
      congrArg Subtype.val heq
    apply Subtype.ext
    by_contra hne
    have hdiff_pos : 0 < θ_b - θ_a := sub_pos.mpr hab
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hno_pair_ab (θ_a + t₁.1 * (θ_b - θ_a)) (θ_a + t₂.1 * (θ_b - θ_a))
        (by nlinarith [t₁.2.1]) (by nlinarith) (by nlinarith [t₂.2.2]) hval
    · exact hno_pair_ab (θ_a + t₂.1 * (θ_b - θ_a)) (θ_a + t₁.1 * (θ_b - θ_a))
        (by nlinarith [t₂.2.1]) (by nlinarith) (by nlinarith [t₁.2.2]) hval.symm
  have hg_surj : Function.Surjective g := by
    rintro ⟨q, hq⟩
    rw [← himg] at hq
    obtain ⟨θ, hθ, rfl⟩ := hq
    have hdiff_pos : 0 < θ_b - θ_a := sub_pos.mpr hab
    let t : ℝ := (θ - θ_a) / (θ_b - θ_a)
    have ht_mem : t ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hθ.1) hdiff_pos.le,
       (div_le_one hdiff_pos).mpr (by linarith [hθ.2])⟩
    refine ⟨⟨t, ht_mem⟩, Subtype.ext ?_⟩
    show h (θ_a + t * (θ_b - θ_a)) = h θ
    congr 1; dsimp [t]; field_simp [hdiff_pos.ne']; ring
  let e : Icc (0 : ℝ) 1 ≃ cutLocusOf cut := Equiv.ofBijective g ⟨hg_inj, hg_surj⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) hg_cont⟩

/-- **Branch-point cut locus singleton theorem (end of Section 4.4)**:
from `hbranch_exp_inj` and `hunique_min_conj`, if `T₁ ≡ T₀ > 0` and `γ T₀ θ = q` for all `θ`,
then `cut.ℓ θ = T₀` for all `θ` and `cutLocusOf cut = {q}`. -/
theorem branch_cut_locus_singleton
    {M : Type*} [TopologicalSpace M]
    {γ : ℝ → ℝ → M} {y : ℝ → ℝ → ℝ} {T₁_fin : ℝ → Prop} {T₁ : ℝ → ℝ}
    (cut : CutLocusInputs M γ y T₁_fin T₁)
    (hγ_per : ∀ t θ, γ t (θ + 2 * Real.pi) = γ t θ)
    {q : M} {T₀ : ℝ} (hT₀ : 0 < T₀)
    (hconst : ∀ θ, T₁_fin θ ∧ T₁ θ = T₀ ∧ γ T₀ θ = q) :
    (∀ θ, cut.ℓ θ = T₀) ∧ cutLocusOf cut = {q} := by
  obtain ⟨hmiss, hinj⟩ := cut.hbranch_exp_inj q T₀ hT₀ hconst
  have hℓ_int : ∀ (k : ℤ) (θ : ℝ), cut.ℓ (θ + (k : ℝ) * (2 * Real.pi)) = cut.ℓ θ :=
    periodic_shift_int cut.hℓ_per
  have hγ_int : ∀ (t : ℝ) (k : ℤ) (θ : ℝ), γ t (θ + (k : ℝ) * (2 * Real.pi)) = γ t θ :=
    fun t => periodic_shift_int (hγ_per t)
  have hall_T₀ : ∀ θ, cut.ℓ θ = T₀ := by
    intro θ
    by_contra hne
    have hlt : cut.ℓ θ < T₀ := lt_of_le_of_ne (by rw [← (hconst θ).2.1]; exact cut.hℓ_le_T₁ θ (hconst θ).1) hne
    let k : ℤ := ⌊θ / (2 * Real.pi)⌋
    let θ' : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have hθ'_mem : θ' ∈ Ico (0 : ℝ) (2 * Real.pi) := mod_two_pi_mem θ
    have hθ'_eq : θ' = θ + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by dsimp [θ']; push_cast; ring
    have hℓ_θ' : cut.ℓ θ' = cut.ℓ θ := by rw [hθ'_eq, hℓ_int]
    have hγ_θ' : γ (cut.ℓ θ') θ' = γ (cut.ℓ θ) θ := by rw [hℓ_θ', hθ'_eq, hγ_int]
    have huniq := cut.hunique_min_conj θ (fun φ hφ hfeq => by
      have hφ_le : cut.ℓ φ ≤ T₀ := by rw [← (hconst φ).2.1]; exact cut.hℓ_le_T₁ φ (hconst φ).1
      rcases eq_or_lt_of_le hφ_le with hφ_T₀ | hφ_lt
      · exfalso
        have hq : γ (cut.ℓ θ') θ' = q := hγ_θ'.trans (hfeq.symm.trans (hφ_T₀ ▸ (hconst φ).2.2))
        exact hmiss (cut.ℓ θ') ⟨cut.hℓ_pos θ', hℓ_θ' ▸ hlt⟩ θ' hq
      · have heq := hinj (cut.ℓ φ) (cut.ℓ θ') ⟨cut.hℓ_pos φ, hφ_lt⟩ ⟨cut.hℓ_pos θ', hℓ_θ' ▸ hlt⟩
          φ θ' hφ hθ'_mem (hfeq.trans hγ_θ'.symm)
        refine ⟨-k, ?_⟩
        rw [heq.2]; dsimp [θ']; push_cast; ring)
    exact hne (huniq.2.trans (hconst θ).2.1)
  refine ⟨hall_T₀, ?_⟩
  ext x
  simp only [cutLocusOf, mem_range, mem_singleton_iff]
  constructor
  · rintro ⟨θ, rfl⟩; rw [hall_T₀ θ]; exact (hconst θ).2.2
  · rintro rfl; exact ⟨0, by rw [hall_T₀ 0]; exact (hconst 0).2.2⟩

end CausticsLiouville