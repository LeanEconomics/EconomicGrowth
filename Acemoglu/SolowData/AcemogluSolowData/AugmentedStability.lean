/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluSolowData.AugmentedSolow

/-! # Global stability of the augmented Solow model (Acemoglu, Proposition 3.2)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 3, MS pp. 102–103 (Proposition 3.2)
and Exercise 3.6 (prove Proposition 3.2).

The system is `k̇ = s_k f(k, h) − a k`, `ḣ = s_h f(k, h) − b h` with `a = δ_k + g + n`,
`b = δ_h + g + n` (different depreciation rates allowed). The proof uses a Lyapunov function
of max type, `V = max(|log(k/k*)|, |log(h/h*)|)`: when `k/k*` is the larger ratio and exceeds
`e^ε`, constant returns and monotonicity give
`d/dt log k = s_k f(k,h)/k − a ≤ s_k F(k*, h*, e^{−ε})/k* − a < 0`, and symmetrically for `h`
and for the smaller ratio. No concavity and no Inada condition is needed; the argument works
for every `F` that is increasing in each input and has constant returns.

* `augmented_max_barrier`: a barrier (comparison) principle for `max(p, q)` of two
  differentiable functions, from Mathlib's
  `image_le_of_liminf_slope_right_lt_deriv_boundary'`.
* `augmented_path_pos`: solutions starting in `(0, ∞)²` stay there.
* `augmented_upper_barrier`, `augmented_lower_barrier`: exponential envelopes
  `max(log(k/k*), log(h/h*)) ≤ ε + R e^{−λt}` and the mirror bound.
* Proposition 3.2: `augmented_global_stability` (for `AugmentedMonotoneCRS F`), the book's form
  `proposition_3_2` (Assumption 1′, any steady state with `k*, h* > 0`), and
  `exercise_3_6`. The constant path at the steady state is a solution
  (`proposition_3_2_steady_path`).
* As printed ("any `k(0) > 0` and `h(0)`") the claim fails at `h(0) = 0`:
  `proposition_3_2_printed_false` (Cobb–Douglas, `h ≡ 0`, `k(t) = e^{−t/10}`).
-/

namespace Acemoglu.SolowData

open Set Filter Topology Real

section AugmentedStability

/-- A barrier principle for the maximum of two functions: if `max(p, q) ≤ B` at `0` and,
whenever one of `p, q` touches `B` from below while the other is `≤ B`, its derivative is
below `B'`, then `max(p, q) ≤ B` on `[0, T]`. -/
theorem augmented_max_barrier {p q p' q' B B' : ℝ → ℝ} {T : ℝ}
    (hp : ∀ t ∈ Icc 0 T, HasDerivAt p (p' t) t) (hq : ∀ t ∈ Icc 0 T, HasDerivAt q (q' t) t)
    (hB : ∀ t ∈ Icc 0 T, HasDerivAt B (B' t) t) (h0 : max (p 0) (q 0) ≤ B 0)
    (hbp : ∀ t ∈ Ico 0 T, p t = B t → q t ≤ B t → p' t < B' t)
    (hbq : ∀ t ∈ Ico 0 T, q t = B t → p t ≤ B t → q' t < B' t) :
    ∀ t ∈ Icc 0 T, max (p t) (q t) ≤ B t := by
  have hslope : ∀ {φ : ℝ → ℝ} {d t : ℝ}, HasDerivAt φ d t → ∀ r, d < r →
      ∀ᶠ z in 𝓝[>] t, slope φ t z < r := by
    intro φ d t hφ r hr
    have := (hasDerivAt_iff_tendsto_slope.mp hφ).mono_left
      (nhdsWithin_mono t fun z (hz : t < z) => (ne_of_gt hz : z ≠ t))
    exact this.eventually (gt_mem_nhds hr)
  set f' : ℝ → ℝ := fun t =>
    max (if q t ≤ p t then p' t else q' t) (if p t ≤ q t then q' t else p' t) with hf'
  refine image_le_of_liminf_slope_right_lt_deriv_boundary' (f := fun t => max (p t) (q t))
    (f' := f') (B' := B') ?_ ?_ h0 ?_ ?_ ?_
  · intro t ht
    have hc : ContinuousAt (fun t => max (p t) (q t)) t :=
      (hp t ht).continuousAt.max (hq t ht).continuousAt
    exact hc.continuousWithinAt
  · intro t ht r hr
    have htI : t ∈ Icc 0 T := Ico_subset_Icc_self ht
    refine Eventually.frequently ?_
    rcases lt_trichotomy (q t) (p t) with hlt | heq | hgt
    · have hfe : f' t = p' t := by simp [hf', hlt.le, not_le.mpr hlt]
      have hev : ∀ᶠ z in 𝓝[>] t, q z < p z := nhdsWithin_le_nhds
        ((hq t htI).continuousAt.eventually_lt (hp t htI).continuousAt hlt)
      filter_upwards [hev, hslope (hp t htI) r (hfe ▸ hr)] with z hz hz2
      rw [slope_def_field] at hz2 ⊢
      rwa [max_eq_left hz.le, max_eq_left hlt.le]
    · have hfe : f' t = max (p' t) (q' t) := by simp [hf', heq]
      rw [hfe, max_lt_iff] at hr
      filter_upwards [hslope (hp t htI) r hr.1, hslope (hq t htI) r hr.2,
        self_mem_nhdsWithin] with z hz1 hz2 hz3
      have hz3' : 0 < z - t := sub_pos.mpr hz3
      rw [slope_def_field, div_lt_iff₀ hz3'] at hz1 hz2 ⊢
      rw [heq] at hz2
      rw [max_eq_left heq.le, ← max_sub_sub_right]
      exact max_lt hz1 hz2
    · have hfe : f' t = q' t := by simp [hf', hgt.le, not_le.mpr hgt]
      have hev : ∀ᶠ z in 𝓝[>] t, p z < q z := nhdsWithin_le_nhds
        ((hp t htI).continuousAt.eventually_lt (hq t htI).continuousAt hgt)
      filter_upwards [hev, hslope (hq t htI) r (hfe ▸ hr)] with z hz hz2
      rw [slope_def_field] at hz2 ⊢
      rwa [max_eq_right hz.le, max_eq_right hgt.le]
  · intro t ht
    exact (hB t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (hB t (Ico_subset_Icc_self ht)).hasDerivWithinAt
  · intro t ht hft
    rcases lt_trichotomy (q t) (p t) with hlt | heq | hgt
    · have hfe : f' t = p' t := by simp [hf', hlt.le, not_le.mpr hlt]
      rw [max_eq_left hlt.le] at hft
      rw [hfe]
      exact hbp t ht hft (hft ▸ hlt.le)
    · have hfe : f' t = max (p' t) (q' t) := by simp [hf', heq]
      rw [max_eq_left heq.le] at hft
      rw [hfe, max_lt_iff]
      exact ⟨hbp t ht hft (heq ▸ hft).le, hbq t ht (heq ▸ hft) hft.le⟩
    · have hfe : f' t = q' t := by simp [hf', hgt.le, not_le.mpr hgt]
      rw [max_eq_right hgt.le] at hft
      rw [hfe]
      exact hbq t ht hft (hft ▸ hgt.le)

/-- Solutions of the augmented Solow system starting in `(0, ∞)²` stay in `(0, ∞)²`: the
functions `k(t) e^{at}` and `h(t) e^{bt}` cannot fall below `min(k(0), h(0))/2`, because at a
first touching both are positive and then `d/dt (k e^{at}) = s_k f(k, h) e^{at} > 0`. -/
theorem augmented_path_pos {F : ℝ → ℝ → ℝ → ℝ} (hF : AugmentedMonotoneCRS F)
    {sk sh a b : ℝ} (hsk : 0 < sk) (hsh : 0 < sh) {k h : ℝ → ℝ} (hk0 : 0 < k 0) (hh0 : 0 < h 0)
    (hkd : ∀ t, 0 ≤ t → HasDerivAt k (sk * F (k t) (h t) 1 - a * k t) t)
    (hhd : ∀ t, 0 ≤ t → HasDerivAt h (sh * F (k t) (h t) 1 - b * h t) t) :
    ∀ t, 0 ≤ t → 0 < k t ∧ 0 < h t := by
  intro t ht
  set c := min (k 0) (h 0) with hc
  have hc0 : 0 < c := lt_min hk0 hh0
  have key := augmented_max_barrier (T := t) (p := fun s => -(k s * exp (a * s)))
    (q := fun s => -(h s * exp (b * s)))
    (p' := fun s => -(sk * F (k s) (h s) 1 * exp (a * s)))
    (q' := fun s => -(sh * F (k s) (h s) 1 * exp (b * s)))
    (B := fun _ => -(c / 2)) (B' := fun _ => 0)
    (fun s hsI => by
      have := ((hkd s hsI.1).mul (((hasDerivAt_id s).const_mul a).exp)).neg
      refine this.congr_deriv ?_
      simp only [id]
      ring)
    (fun s hsI => by
      have := ((hhd s hsI.1).mul (((hasDerivAt_id s).const_mul b).exp)).neg
      refine this.congr_deriv ?_
      simp only [id]
      ring)
    (fun s _ => hasDerivAt_const s _)
    (by
      simp only [mul_zero, exp_zero, mul_one, max_le_iff, neg_le_neg_iff]
      constructor <;> linarith [min_le_left (k 0) (h 0), min_le_right (k 0) (h 0)])
    (fun s _ hps hqs => by
      simp only [neg_inj, neg_le_neg_iff] at hps hqs
      have hks : 0 < k s := by
        have : 0 < k s * exp (a * s) := by rw [hps]; positivity
        exact pos_of_mul_pos_left this (exp_pos _).le
      have hhs : 0 < h s := by
        have : 0 < h s * exp (b * s) := by linarith
        exact pos_of_mul_pos_left this (exp_pos _).le
      have := hF.pos (k s) (h s) 1 hks hhs one_pos
      simp only [neg_lt_zero]
      positivity)
    (fun s _ hqs hps => by
      simp only [neg_inj, neg_le_neg_iff] at hps hqs
      have hhs : 0 < h s := by
        have : 0 < h s * exp (b * s) := by rw [hqs]; positivity
        exact pos_of_mul_pos_left this (exp_pos _).le
      have hks : 0 < k s := by
        have : 0 < k s * exp (a * s) := by linarith
        exact pos_of_mul_pos_left this (exp_pos _).le
      have := hF.pos (k s) (h s) 1 hks hhs one_pos
      simp only [neg_lt_zero]
      positivity)
    t ⟨ht, le_rfl⟩
  simp only [max_le_iff, neg_le_neg_iff] at key
  have h1 : 0 < k t * exp (a * t) := by linarith [key.1]
  have h2 : 0 < h t * exp (b * t) := by linarith [key.2]
  exact ⟨pos_of_mul_pos_left h1 (exp_pos _).le, pos_of_mul_pos_left h2 (exp_pos _).le⟩

/-- `k/k* = exp(log k − log k*)` for `k, k* > 0`. -/
theorem augmented_ratio_exp {k ks : ℝ} (hk : 0 < k) (hks : 0 < ks) :
    k / ks = exp (log k - log ks) := by
  rw [exp_sub, exp_log hk, exp_log hks]

/-- The upper exponential envelope: for every `ε > 0` there are `R` and `λ > 0` with
`max(log(k/k*), log(h/h*)) ≤ ε + R e^{−λt}` for all `t ≥ 0`. -/
theorem augmented_upper_barrier {F : ℝ → ℝ → ℝ → ℝ} (hF : AugmentedMonotoneCRS F)
    {sk sh a b ks hs : ℝ} (hsk : 0 < sk) (hsh : 0 < sh) (hks : 0 < ks) (hhs : 0 < hs)
    (e : sk * F ks hs 1 = a * ks) (f : sh * F ks hs 1 = b * hs) {k h : ℝ → ℝ}
    (hpos : ∀ t, 0 ≤ t → 0 < k t ∧ 0 < h t)
    (hkd : ∀ t, 0 ≤ t → HasDerivAt k (sk * F (k t) (h t) 1 - a * k t) t)
    (hhd : ∀ t, 0 ≤ t → HasDerivAt h (sh * F (k t) (h t) 1 - b * h t) t) {ε : ℝ}
    (hε : 0 < ε) : ∃ R l : ℝ, 0 < l ∧ ∀ t, 0 ≤ t →
      max (log (k t) - log ks) (log (h t) - log hs) ≤ ε + R * exp (-(l * t)) := by
  set x : ℝ → ℝ := fun t => log (k t) - log ks with hx
  set y : ℝ → ℝ := fun t => log (h t) - log hs with hy
  set R := max (max (x 0) (y 0) - ε) 0 + 1 with hR
  have hR0 : 0 < R := by positivity
  have hFe : F ks hs (exp (-ε)) < F ks hs 1 :=
    hF.monoX ks hs hks hhs (exp_pos _) (mem_Ioi.mpr one_pos) (exp_lt_one_iff.mpr (by linarith))
  set ηk := a - sk * F ks hs (exp (-ε)) / ks with hηk
  set ηh := b - sh * F ks hs (exp (-ε)) / hs with hηh
  have hηk0 : 0 < ηk := by
    have : sk * F ks hs (exp (-ε)) / ks < a := by
      rw [div_lt_iff₀ hks]; nlinarith
    linarith
  have hηh0 : 0 < ηh := by
    have : sh * F ks hs (exp (-ε)) / hs < b := by
      rw [div_lt_iff₀ hhs]; nlinarith
    linarith
  set η := min ηk ηh with hη
  have hη0 : 0 < η := lt_min hηk0 hηh0
  set l := η / (2 * R) with hl
  have hl0 : 0 < l := by positivity
  have hlR : l * R = η / 2 := by rw [hl]; field_simp
  refine ⟨R, l, hl0, fun t ht => ?_⟩
  have hB : ∀ s, HasDerivAt (fun s => ε + R * exp (-(l * s)))
      (R * (exp (-(l * s)) * -(l * 1))) s := fun s =>
    ((((hasDerivAt_id s).const_mul l).neg).exp.const_mul R).const_add ε
  have hBlow : ∀ s, 0 ≤ s → -η < R * (exp (-(l * s)) * -(l * 1)) := by
    intro s hs
    have h1 : exp (-(l * s)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
    have h2 : 0 < exp (-(l * s)) := exp_pos _
    nlinarith
  refine augmented_max_barrier (T := t) (p := x) (q := y)
    (p' := fun s => (sk * F (k s) (h s) 1 - a * k s) / k s)
    (q' := fun s => (sh * F (k s) (h s) 1 - b * h s) / h s)
    (B := fun s => ε + R * exp (-(l * s))) (B' := fun s => R * (exp (-(l * s)) * -(l * 1)))
    (fun s hsI => ((hkd s hsI.1).log (hpos s hsI.1).1.ne').sub_const _)
    (fun s hsI => ((hhd s hsI.1).log (hpos s hsI.1).2.ne').sub_const _)
    (fun s _ => hB s) ?_ ?_ ?_ t ⟨ht, le_rfl⟩
  · simp only [mul_zero, neg_zero, exp_zero, mul_one]
    have := le_max_left (max (x 0) (y 0) - ε) 0
    linarith
  · intro s hsI hxs hys
    obtain ⟨hk, hh⟩ := hpos s hsI.1
    have hyx : y s ≤ x s := hxs ▸ hys
    have hxe : ε < x s := by
      rw [hxs]
      have : 0 < R * exp (-(l * s)) := by positivity
      linarith
    have hratio : h s / hs ≤ k s / ks := by
      rw [augmented_ratio_exp hh hhs, augmented_ratio_exp hk hks]
      exact exp_le_exp.mpr hyx
    have hinv : ks / k s ≤ exp (-ε) := by
      rw [show ks / k s = exp (-(log (k s) - log ks)) by
        rw [exp_neg, ← augmented_ratio_exp hk hks, inv_div]]
      exact exp_le_exp.mpr (by simp only [hx] at hxe; linarith)
    have h1 := augmented_ratio_upper hF hk hh hks hhs hratio
    have h2 : F ks hs (ks / k s) ≤ F ks hs (exp (-ε)) :=
      (hF.monoX ks hs hks hhs).monotoneOn (show (0 : ℝ) < ks / k s by positivity) (exp_pos _)
        hinv
    have h3 : (sk * F (k s) (h s) 1 - a * k s) / k s = sk * (F (k s) (h s) 1 / k s) - a := by
      field_simp
    have h4 : sk * (F (k s) (h s) 1 / k s) ≤ sk * F ks hs (exp (-ε)) / ks := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (h1.trans (div_le_div_of_nonneg_right h2 hks.le)) hsk.le
    have := hBlow s hsI.1
    have := min_le_left ηk ηh
    rw [h3]
    linarith
  · intro s hsI hys hxs
    obtain ⟨hk, hh⟩ := hpos s hsI.1
    have hxy : x s ≤ y s := hys ▸ hxs
    have hye : ε < y s := by
      rw [hys]
      have : 0 < R * exp (-(l * s)) := by positivity
      linarith
    have hratio : k s / ks ≤ h s / hs := by
      rw [augmented_ratio_exp hh hhs, augmented_ratio_exp hk hks]
      exact exp_le_exp.mpr hxy
    have hinv : hs / h s ≤ exp (-ε) := by
      rw [show hs / h s = exp (-(log (h s) - log hs)) by
        rw [exp_neg, ← augmented_ratio_exp hh hhs, inv_div]]
      exact exp_le_exp.mpr (by simp only [hy] at hye; linarith)
    have h1 := augmented_ratio_upper hF.swap hh hk hhs hks hratio
    have h2 : F ks hs (hs / h s) ≤ F ks hs (exp (-ε)) :=
      (hF.monoX ks hs hks hhs).monotoneOn (show (0 : ℝ) < hs / h s by positivity) (exp_pos _)
        hinv
    have h3 : (sh * F (k s) (h s) 1 - b * h s) / h s = sh * (F (k s) (h s) 1 / h s) - b := by
      field_simp
    have h4 : sh * (F (k s) (h s) 1 / h s) ≤ sh * F ks hs (exp (-ε)) / hs := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (h1.trans (div_le_div_of_nonneg_right h2 hhs.le)) hsh.le
    have := hBlow s hsI.1
    have := min_le_right ηk ηh
    rw [h3]
    linarith

/-- The lower exponential envelope: for every `ε > 0` there are `R` and `λ > 0` with
`max(−log(k/k*), −log(h/h*)) ≤ ε + R e^{−λt}` for all `t ≥ 0`. -/
theorem augmented_lower_barrier {F : ℝ → ℝ → ℝ → ℝ} (hF : AugmentedMonotoneCRS F)
    {sk sh a b ks hs : ℝ} (hsk : 0 < sk) (hsh : 0 < sh) (hks : 0 < ks) (hhs : 0 < hs)
    (e : sk * F ks hs 1 = a * ks) (f : sh * F ks hs 1 = b * hs) {k h : ℝ → ℝ}
    (hpos : ∀ t, 0 ≤ t → 0 < k t ∧ 0 < h t)
    (hkd : ∀ t, 0 ≤ t → HasDerivAt k (sk * F (k t) (h t) 1 - a * k t) t)
    (hhd : ∀ t, 0 ≤ t → HasDerivAt h (sh * F (k t) (h t) 1 - b * h t) t) {ε : ℝ}
    (hε : 0 < ε) : ∃ R l : ℝ, 0 < l ∧ ∀ t, 0 ≤ t →
      max (-(log (k t) - log ks)) (-(log (h t) - log hs)) ≤ ε + R * exp (-(l * t)) := by
  set x : ℝ → ℝ := fun t => -(log (k t) - log ks) with hx
  set y : ℝ → ℝ := fun t => -(log (h t) - log hs) with hy
  set R := max (max (x 0) (y 0) - ε) 0 + 1 with hR
  have hR0 : 0 < R := by positivity
  have hFe : F ks hs 1 < F ks hs (exp ε) :=
    hF.monoX ks hs hks hhs (mem_Ioi.mpr one_pos) (exp_pos _) (one_lt_exp_iff.mpr hε)
  set ηk := sk * F ks hs (exp ε) / ks - a with hηk
  set ηh := sh * F ks hs (exp ε) / hs - b with hηh
  have hηk0 : 0 < ηk := by
    have : a < sk * F ks hs (exp ε) / ks := by
      rw [lt_div_iff₀ hks]; nlinarith
    linarith
  have hηh0 : 0 < ηh := by
    have : b < sh * F ks hs (exp ε) / hs := by
      rw [lt_div_iff₀ hhs]; nlinarith
    linarith
  set η := min ηk ηh with hη
  have hη0 : 0 < η := lt_min hηk0 hηh0
  set l := η / (2 * R) with hl
  have hl0 : 0 < l := by positivity
  have hlR : l * R = η / 2 := by rw [hl]; field_simp
  refine ⟨R, l, hl0, fun t ht => ?_⟩
  have hB : ∀ s, HasDerivAt (fun s => ε + R * exp (-(l * s)))
      (R * (exp (-(l * s)) * -(l * 1))) s := fun s =>
    ((((hasDerivAt_id s).const_mul l).neg).exp.const_mul R).const_add ε
  have hBlow : ∀ s, 0 ≤ s → -η < R * (exp (-(l * s)) * -(l * 1)) := by
    intro s hs
    have h1 : exp (-(l * s)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
    have h2 : 0 < exp (-(l * s)) := exp_pos _
    nlinarith
  refine augmented_max_barrier (T := t) (p := x) (q := y)
    (p' := fun s => -((sk * F (k s) (h s) 1 - a * k s) / k s))
    (q' := fun s => -((sh * F (k s) (h s) 1 - b * h s) / h s))
    (B := fun s => ε + R * exp (-(l * s))) (B' := fun s => R * (exp (-(l * s)) * -(l * 1)))
    (fun s hsI => (((hkd s hsI.1).log (hpos s hsI.1).1.ne').sub_const _).neg)
    (fun s hsI => (((hhd s hsI.1).log (hpos s hsI.1).2.ne').sub_const _).neg)
    (fun s _ => hB s) ?_ ?_ ?_ t ⟨ht, le_rfl⟩
  · simp only [mul_zero, neg_zero, exp_zero, mul_one]
    have := le_max_left (max (x 0) (y 0) - ε) 0
    linarith
  · intro s hsI hxs hys
    obtain ⟨hk, hh⟩ := hpos s hsI.1
    have hyx : y s ≤ x s := hxs ▸ hys
    have hxe : ε < x s := by
      rw [hxs]
      have : 0 < R * exp (-(l * s)) := by positivity
      linarith
    have hratio : k s / ks ≤ h s / hs := by
      rw [augmented_ratio_exp hh hhs, augmented_ratio_exp hk hks]
      exact exp_le_exp.mpr (by simp only [hx, hy] at hyx; linarith)
    have hinv : exp ε ≤ ks / k s := by
      rw [show ks / k s = exp (-(log (k s) - log ks)) by
        rw [exp_neg, ← augmented_ratio_exp hk hks, inv_div]]
      exact exp_le_exp.mpr hxe.le
    have h1 := augmented_ratio_lower hF hk hh hks hhs hratio
    have h2 : F ks hs (exp ε) ≤ F ks hs (ks / k s) :=
      (hF.monoX ks hs hks hhs).monotoneOn (exp_pos _) (show (0 : ℝ) < ks / k s by positivity)
        hinv
    have h3 : (sk * F (k s) (h s) 1 - a * k s) / k s = sk * (F (k s) (h s) 1 / k s) - a := by
      field_simp
    have h4 : sk * F ks hs (exp ε) / ks ≤ sk * (F (k s) (h s) 1 / k s) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right h2 hks.le).trans h1) hsk.le
    have := hBlow s hsI.1
    have := min_le_left ηk ηh
    rw [h3]
    linarith
  · intro s hsI hys hxs
    obtain ⟨hk, hh⟩ := hpos s hsI.1
    have hxy : x s ≤ y s := hys ▸ hxs
    have hye : ε < y s := by
      rw [hys]
      have : 0 < R * exp (-(l * s)) := by positivity
      linarith
    have hratio : h s / hs ≤ k s / ks := by
      rw [augmented_ratio_exp hh hhs, augmented_ratio_exp hk hks]
      exact exp_le_exp.mpr (by simp only [hx, hy] at hxy; linarith)
    have hinv : exp ε ≤ hs / h s := by
      rw [show hs / h s = exp (-(log (h s) - log hs)) by
        rw [exp_neg, ← augmented_ratio_exp hh hhs, inv_div]]
      exact exp_le_exp.mpr hye.le
    have h1 := augmented_ratio_lower hF.swap hh hk hhs hks hratio
    have h2 : F ks hs (exp ε) ≤ F ks hs (hs / h s) :=
      (hF.monoX ks hs hks hhs).monotoneOn (exp_pos _) (show (0 : ℝ) < hs / h s by positivity)
        hinv
    have h3 : (sh * F (k s) (h s) 1 - b * h s) / h s = sh * (F (k s) (h s) 1 / h s) - b := by
      field_simp
    have h4 : sh * F ks hs (exp ε) / hs ≤ sh * (F (k s) (h s) 1 / h s) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right h2 hhs.le).trans h1) hsh.le
    have := hBlow s hsI.1
    have := min_le_right ηk ηh
    rw [h3]
    linarith

/-- Global stability of the augmented Solow system (the core of Proposition 3.2): for every `F`
increasing in each input with constant returns, every solution starting in `(0, ∞)²`
converges to the steady state `(k*, h*)`. -/
theorem augmented_global_stability {F : ℝ → ℝ → ℝ → ℝ} (hF : AugmentedMonotoneCRS F)
    {sk sh a b ks hs : ℝ} (hsk : 0 < sk) (hsh : 0 < sh) (hks : 0 < ks) (hhs : 0 < hs)
    (e : sk * F ks hs 1 = a * ks) (f : sh * F ks hs 1 = b * hs) {k h : ℝ → ℝ}
    (hk0 : 0 < k 0) (hh0 : 0 < h 0)
    (hkd : ∀ t, 0 ≤ t → HasDerivAt k (sk * F (k t) (h t) 1 - a * k t) t)
    (hhd : ∀ t, 0 ≤ t → HasDerivAt h (sh * F (k t) (h t) 1 - b * h t) t) :
    Tendsto k atTop (𝓝 ks) ∧ Tendsto h atTop (𝓝 hs) := by
  have hpos := augmented_path_pos hF hsk hsh hk0 hh0 hkd hhd
  have hlim : ∀ R l : ℝ, 0 < l → Tendsto (fun t => R * exp (-(l * t))) atTop (𝓝 0) := by
    intro R l hl
    have := (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hl)).const_mul R
    simpa using this
  have hup := fun {ε : ℝ} (hε : 0 < ε) =>
    augmented_upper_barrier hF hsk hsh hks hhs e f hpos hkd hhd hε
  have hlow := fun {ε : ℝ} (hε : 0 < ε) =>
    augmented_lower_barrier hF hsk hsh hks hhs e f hpos hkd hhd hε
  have hx : Tendsto (fun t => log (k t) - log ks) atTop (𝓝 0) ∧
      Tendsto (fun t => log (h t) - log hs) atTop (𝓝 0) := by
    constructor
    · refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
      · obtain ⟨R, l, hl, hb⟩ := hlow (ε := -c / 2) (by linarith)
        filter_upwards [(hlim R l hl).eventually (gt_mem_nhds (show (0 : ℝ) < -c / 2 by linarith)),
          eventually_ge_atTop 0] with t ht1 ht0
        have := (le_max_left _ _).trans (hb t ht0)
        linarith
      · obtain ⟨R, l, hl, hb⟩ := hup (ε := c / 2) (by linarith)
        filter_upwards [(hlim R l hl).eventually (gt_mem_nhds (show (0 : ℝ) < c / 2 by linarith)),
          eventually_ge_atTop 0] with t ht1 ht0
        have := (le_max_left _ _).trans (hb t ht0)
        linarith
    · refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
      · obtain ⟨R, l, hl, hb⟩ := hlow (ε := -c / 2) (by linarith)
        filter_upwards [(hlim R l hl).eventually (gt_mem_nhds (show (0 : ℝ) < -c / 2 by linarith)),
          eventually_ge_atTop 0] with t ht1 ht0
        have := (le_max_right _ _).trans (hb t ht0)
        linarith
      · obtain ⟨R, l, hl, hb⟩ := hup (ε := c / 2) (by linarith)
        filter_upwards [(hlim R l hl).eventually (gt_mem_nhds (show (0 : ℝ) < c / 2 by linarith)),
          eventually_ge_atTop 0] with t ht1 ht0
        have := (le_max_right _ _).trans (hb t ht0)
        linarith
  have hconv : ∀ {z : ℝ → ℝ} {zs : ℝ}, 0 < zs → (∀ t, 0 ≤ t → 0 < z t) →
      Tendsto (fun t => log (z t) - log zs) atTop (𝓝 0) → Tendsto z atTop (𝓝 zs) := by
    intro z zs hzs hz hzl
    have := ((continuous_exp.tendsto 0).comp hzl).const_mul zs
    rw [exp_zero, mul_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp only [Function.comp, exp_sub, exp_log (hz t ht), exp_log hzs]
    field_simp
  exact ⟨hconv hks (fun t ht => (hpos t ht).1) hx.1, hconv hhs (fun t ht => (hpos t ht).2) hx.2⟩

/-- Acemoglu, Proposition 3.2, MS p. 102: under Assumption 1′, the steady state `(k*, h*)` of
the augmented Solow model (with `k*, h* > 0`; unique by `proposition_3_1_unique`) is globally
stable: every solution with `k(0) > 0` and `h(0) > 0` converges to it. (Assumption 2′ is not
needed; `h(0) > 0` is: `proposition_3_2_printed_false`.) -/
theorem proposition_3_2 {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1_prime F)
    {sk sh δk δh g n ks hs : ℝ} (hsk : 0 < sk) (hsh : 0 < sh) (hks : 0 < ks) (hhs : 0 < hs)
    (e : equation_3_14 F sk δk g n ks hs) (f : equation_3_15 F sh δh g n ks hs) {k h : ℝ → ℝ}
    (hk0 : 0 < k 0) (hh0 : 0 < h 0)
    (hkd : ∀ t, 0 ≤ t → HasDerivAt k (sk * F (k t) (h t) 1 - (δk + g + n) * k t) t)
    (hhd : ∀ t, 0 ≤ t → HasDerivAt h (sh * F (k t) (h t) 1 - (δh + g + n) * h t) t) :
    Tendsto (fun t => (k t, h t)) atTop (𝓝 (ks, hs)) := by
  unfold equation_3_14 at e
  unfold equation_3_15 at f
  obtain ⟨hk, hh⟩ := augmented_global_stability h1.monotoneCRS hsk hsh hks hhs (by linarith)
    (by linarith) hk0 hh0 hkd hhd
  exact hk.prodMk_nhds hh

/-- Acemoglu, Exercise 3.6, MS p. 127: prove Proposition 3.2 (see `proposition_3_2`). -/
theorem exercise_3_6 {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1_prime F)
    {sk sh δk δh g n ks hs : ℝ} (hsk : 0 < sk) (hsh : 0 < sh) (hks : 0 < ks) (hhs : 0 < hs)
    (e : equation_3_14 F sk δk g n ks hs) (f : equation_3_15 F sh δh g n ks hs) {k h : ℝ → ℝ}
    (hk0 : 0 < k 0) (hh0 : 0 < h 0)
    (hkd : ∀ t, 0 ≤ t → HasDerivAt k (sk * F (k t) (h t) 1 - (δk + g + n) * k t) t)
    (hhd : ∀ t, 0 ≤ t → HasDerivAt h (sh * F (k t) (h t) 1 - (δh + g + n) * h t) t) :
    Tendsto (fun t => (k t, h t)) atTop (𝓝 (ks, hs)) :=
  proposition_3_2 h1 hsk hsh hks hhs e f hk0 hh0 hkd hhd

/-- The constant path at a steady state solves the augmented Solow system (so the solution
hypotheses of `proposition_3_2` are satisfiable). -/
theorem proposition_3_2_steady_path {F : ℝ → ℝ → ℝ → ℝ} {sk sh δk δh g n ks hs : ℝ}
    (e : equation_3_14 F sk δk g n ks hs) (f : equation_3_15 F sh δh g n ks hs) (t : ℝ) :
    HasDerivAt (fun _ => ks) (sk * F ks hs 1 - (δk + g + n) * ks) t ∧
      HasDerivAt (fun _ => hs) (sh * F ks hs 1 - (δh + g + n) * hs) t := by
  unfold equation_3_14 at e
  unfold equation_3_15 at f
  rw [e, f]
  exact ⟨hasDerivAt_const t ks, hasDerivAt_const t hs⟩

/-- Acemoglu, Proposition 3.2, MS p. 102, as printed ("starting with any `k(0) > 0` and
`h(0)`"), fails at `h(0) = 0`: for Cobb–Douglas `k^{1/3} h^{1/3}` with `s_k = s_h = 1/2`,
`δ_k = δ_h = 1/10`, `g = n = 0`, the path `k(t) = e^{−t/10}`, `h ≡ 0` solves the system with
`k(0) > 0`, so no point with `h* > 0` attracts every solution with `k(0) > 0`, `h(0) ≥ 0`. -/
theorem proposition_3_2_printed_false :
    ¬ ∃ ks hs : ℝ, 0 < hs ∧ ∀ k h : ℝ → ℝ, 0 < k 0 → 0 ≤ h 0 →
      (∀ t, 0 ≤ t → HasDerivAt k
        (1 / 2 * augmentedCD (1 / 3) (1 / 3) (k t) (h t) 1 - (1 / 10 + 0 + 0) * k t) t) →
      (∀ t, 0 ≤ t → HasDerivAt h
        (1 / 2 * augmentedCD (1 / 3) (1 / 3) (k t) (h t) 1 - (1 / 10 + 0 + 0) * h t) t) →
      Tendsto (fun t => (k t, h t)) atTop (𝓝 (ks, hs)) := by
  rintro ⟨ks, hs, hhs, H⟩
  have hz : ∀ x : ℝ, augmentedCD (1 / 3) (1 / 3) x 0 1 = 0 := fun x => by
    simp [augmentedCD]
  have hT := H (fun t => exp (-(1 / 10) * t)) (fun _ => 0) (exp_pos _) le_rfl
    (fun t _ => by
      rw [hz]
      have := ((hasDerivAt_id t).const_mul (-(1 / 10) : ℝ)).exp
      refine this.congr_deriv ?_
      simp only [id]
      ring)
    (fun t _ => by
      rw [hz]
      exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by ring))
  have h2 := (continuous_snd.tendsto _).comp hT
  have : (0 : ℝ) = hs := tendsto_nhds_unique tendsto_const_nhds h2
  exact hhs.ne this

end AugmentedStability

end Acemoglu.SolowData
