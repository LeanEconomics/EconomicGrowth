/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib

/-!
# Schooling investments and the Mincer equation (Acemoglu §10.2, Exercises 10.3–10.4)

Acemoglu, *Introduction to Modern Economic Growth*, §10.2, MS pp. 386–387.

* (10.6)–(10.7) solved: `schooling_exp_ode` (`ẏ = g y` on `[a, ∞)` gives `y(t) = y(a)e^{g(t−a)}`).
* **(10.8) ⇒ (10.9)**, Exercise 10.3: `equation_10_9` (closed forms substituted) and
  `exercise_10_3` (from the differential equations (10.6)–(10.7)).
* The printed claim "η concave ⇒ the objective in (10.9) is strictly concave" is false:
  `equation_10_9_concave_printed_false` (with `η(S) = S`, the objective `S e^{−S}` is convex
  for `S > 2`).
* Corrected (10.10): with `η > 0` strictly increasing, differentiable, `η'` antitone (concavity)
  and nonnegative, a point satisfying the first-order condition `η'(S*)/η(S*) = r + ν − g_w`
  is the unique maximiser of (10.9) (`equation_10_10`); the objective rises strictly before `S*`
  and falls strictly after (the objective is log-concave, not concave). At most one point
  satisfies (10.10) (`equation_10_10_unique`).
* Existence needs a crossing hypothesis (`equation_10_10_exists`); without it the printed
  existence claim fails (`equation_10_10_printed_false`, `η(S) = 1 + S/2`).
* Comparative statics: `S*` is strictly decreasing in `r` and `ν` and strictly increasing in
  `g_w` (`schooling_comparative_statics`); Exercise 10.4 (higher `r` ⇒ less schooling) is
  `exercise_10_4`.
* (10.11): "integrating (10.10)" is valid only if (10.10) holds at every `S`
  (`equation_10_11`); the pointwise condition at `S*` does not integrate
  (`equation_10_11_printed_false`). (10.12), the Mincer equation: `equation_10_12`.
-/

namespace Acemoglu.HumanCapital

open MeasureTheory Set Filter Topology

section Schooling

/-- Solutions of `ẏ = g y` on `[a, ∞)`: `y(t) = y(a) e^{g(t−a)}` (used for (10.6) and (10.7)). -/
theorem schooling_exp_ode {g a : ℝ} {y : ℝ → ℝ} (hy : ∀ t, a ≤ t → HasDerivAt y (g * y t) t)
    {t : ℝ} (ht : a ≤ t) : y t = y a * Real.exp (g * (t - a)) := by
  set F : ℝ → ℝ := fun x => y x * Real.exp (-(g * (x - a))) with hF
  have hFd : ∀ x, a ≤ x → HasDerivAt F 0 x := by
    intro x hx
    have he : HasDerivAt (fun x => Real.exp (-(g * (x - a))))
        (Real.exp (-(g * (x - a))) * (-(g * 1))) x :=
      ((((hasDerivAt_id x).sub_const a).const_mul g).neg).exp
    convert (hy x hx).mul he using 1
    ring
  have hc := constant_of_has_deriv_right_zero (f := F) (a := a) (b := t)
    (fun x hx => (hFd x hx.1).continuousAt.continuousWithinAt)
    (fun x hx => (hFd x hx.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  simp only [hF, sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one] at hc
  have h2 : y t = y t * Real.exp (-(g * (t - a))) * Real.exp (g * (t - a)) := by
    rw [mul_assoc, ← Real.exp_add]
    simp
  rw [h2, hc]

/-- The objective in (10.9): `η(S) w(0) e^{−(r+ν−g_w)S} / (r + ν − g_h − g_w)`. -/
noncomputable def schooling_value (η : ℝ → ℝ) (w0 r ν gw gh S : ℝ) : ℝ :=
  η S * w0 * Real.exp (-(r + ν - gw) * S) / (r + ν - gh - gw)

/-- Acemoglu, (10.9), MS p. 386: with `w(t) = w(0)e^{g_w t}` and `h(t) = η(S)e^{g_h(t−S)}` for
`t ≥ S` and `g_w + g_h < r + ν`, the value (10.8) of schooling `S` is (10.9). -/
theorem equation_10_9 {η : ℝ → ℝ} {w0 r ν gw gh S : ℝ} (hg : gw + gh < r + ν) :
    ∫ t in Ioi S, Real.exp (-(r + ν) * t) * (w0 * Real.exp (gw * t)) *
        (η S * Real.exp (gh * (t - S))) = schooling_value η w0 r ν gw gh S := by
  have hfun : (fun t => Real.exp (-(r + ν) * t) * (w0 * Real.exp (gw * t)) *
      (η S * Real.exp (gh * (t - S)))) =
      fun t => (η S * w0 * Real.exp (-(gh * S))) * Real.exp ((gw + gh - (r + ν)) * t) := by
    funext t
    have : Real.exp (-(r + ν) * t) * Real.exp (gw * t) * Real.exp (gh * (t - S)) =
        Real.exp (-(gh * S)) * Real.exp ((gw + gh - (r + ν)) * t) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      ring_nf
    linear_combination (η S * w0) * this
  have hne : r + ν - gh - gw ≠ 0 := by linarith
  have hne' : gw + gh - (r + ν) ≠ 0 := by linarith
  have he : Real.exp (-(gh * S)) * Real.exp ((gw + gh - (r + ν)) * S) =
      Real.exp (-(r + ν - gw) * S) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hfun, integral_const_mul, integral_exp_mul_Ioi (by linarith), schooling_value, ← he]
  field_simp
  ring

/-- Acemoglu, Exercise 10.3, MS p. 414: (10.8) ⇒ (10.9) from the laws of motion (10.6)
`ḣ = g_h h` on `[S, ∞)` with `h(S) = η(S)`, and (10.7) `ẇ = g_w w` on `[0, ∞)`, for `S ≥ 0`. -/
theorem exercise_10_3 {η w h : ℝ → ℝ} {r ν gw gh S : ℝ} (hS : 0 ≤ S) (hg : gw + gh < r + ν)
    (hhS : h S = η S) (hh : ∀ t, S ≤ t → HasDerivAt h (gh * h t) t)
    (hw : ∀ t, 0 ≤ t → HasDerivAt w (gw * w t) t) :
    ∫ t in Ioi S, Real.exp (-(r + ν) * t) * w t * h t = schooling_value η (w 0) r ν gw gh S := by
  rw [← equation_10_9 hg]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht' : S ≤ t := le_of_lt ht
  rw [schooling_exp_ode hw (hS.trans ht'), schooling_exp_ode hh ht', hhS, sub_zero]

/-- The printed claim of MS p. 386: for every increasing, continuously differentiable, concave
`η`, the objective (10.9) is strictly concave. -/
def equation_10_9_concave_printed : Prop :=
  ∀ (η η' : ℝ → ℝ) (w0 r ν gw gh : ℝ), 0 < w0 → 0 < ν → 0 ≤ gh → gw + gh < r + ν →
    (∀ S, HasDerivAt η (η' S) S) → Continuous η' → MonotoneOn η (Ici 0) →
    ConcaveOn ℝ (Ici 0) η → StrictConcaveOn ℝ (Ici 0) (schooling_value η w0 r ν gw gh)

/-- The printed claim is false: `η(S) = S`, `w(0) = 1`, `r = ν = 1/2`, `g_w = g_h = 0` gives the
objective `S e^{−S}`, and `3e^{−3} < (2e^{−2} + 4e^{−4})/2`. -/
theorem equation_10_9_concave_printed_false : ¬ equation_10_9_concave_printed := by
  intro h
  have hc := h (fun S => S) (fun _ => 1) 1 (1 / 2) (1 / 2) 0 0 one_pos (by norm_num) le_rfl
    (by norm_num) (fun S => hasDerivAt_id S) continuous_const (fun _ _ _ _ hxy => hxy)
    (concaveOn_id (convex_Ici 0))
  have h3 := hc.2 (show (2 : ℝ) ∈ Ici 0 by norm_num) (show (4 : ℝ) ∈ Ici 0 by norm_num)
    (by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)
    (by norm_num)
  simp only [schooling_value, smul_eq_mul] at h3
  norm_num at h3
  -- `3 e^{-3} ≤ e^{-2} + 2 e^{-4}` would follow; multiply by `e^4`.
  have e1 : Real.exp (-2) = Real.exp 1 ^ 2 * Real.exp (-4) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have e2 : Real.exp (-3) = Real.exp 1 * Real.exp (-4) := by
    rw [← Real.exp_add]; norm_num
  rw [e1, e2] at h3
  have he4 := Real.exp_pos (-4)
  have hlt := Real.exp_one_gt_d9
  nlinarith [mul_pos he4 (show (0 : ℝ) < (Real.exp 1 - 1) * (Real.exp 1 - 2) by
    apply mul_pos <;> linarith)]

/-- Acemoglu, (10.10), MS p. 386, corrected. Let `η > 0` be strictly increasing on `[0, ∞)` with
derivative `η'` that is antitone (concavity) and nonnegative, `w(0) > 0`, `0 ≤ g_h` and
`g_w + g_h < r + ν`. If `S* ≥ 0` satisfies `η'(S*)/η(S*) = r + ν − g_w`, then (10.9) is strictly
increasing on `[0, S*]` and strictly decreasing on `[S*, ∞)`, so `S*` is its unique maximiser on
`[0, ∞)`. (The objective is log-concave, not concave.) -/
theorem equation_10_10 {η η' : ℝ → ℝ} {w0 r ν gw gh Sst : ℝ} (hw0 : 0 < w0) (hgh : 0 ≤ gh)
    (hg : gw + gh < r + ν) (hη : ∀ S, 0 ≤ S → HasDerivAt η (η' S) S)
    (hpos : ∀ S, 0 ≤ S → 0 < η S) (hmono : StrictMonoOn η (Ici 0))
    (hanti : AntitoneOn η' (Ici 0)) (hS : 0 ≤ Sst) (hfoc : η' Sst / η Sst = r + ν - gw) :
    StrictMonoOn (schooling_value η w0 r ν gw gh) (Icc 0 Sst) ∧
      StrictAntiOn (schooling_value η w0 r ν gw gh) (Ici Sst) ∧
      ∀ S, 0 ≤ S → S ≠ Sst →
        schooling_value η w0 r ν gw gh S < schooling_value η w0 r ν gw gh Sst := by
  set c := r + ν - gw with hc
  set K := w0 / (r + ν - gh - gw) with hK
  have hK0 : 0 < K := div_pos hw0 (by linarith)
  have hfoc' : η' Sst = c * η Sst := by
    have := hpos Sst hS
    field_simp at hfoc
    linarith
  have hV : ∀ S, schooling_value η w0 r ν gw gh S = K * (η S * Real.exp (-c * S)) := by
    intro S
    simp only [schooling_value, hK, hc]
    ring
  have hd : ∀ S, 0 ≤ S → HasDerivAt (schooling_value η w0 r ν gw gh)
      (K * (Real.exp (-c * S) * (η' S - c * η S))) S := by
    intro S hS0
    have he : HasDerivAt (fun S => Real.exp (-c * S)) (Real.exp (-c * S) * (-c)) S := by
      simpa using ((hasDerivAt_id S).const_mul (-c)).exp
    have := ((hη S hS0).mul he).const_mul K
    rw [show schooling_value η w0 r ν gw gh = fun S => K * (η S * Real.exp (-c * S)) from
      funext hV]
    convert this using 1
    ring
  have hcont : ∀ D ⊆ Ici (0 : ℝ), ContinuousOn (schooling_value η w0 r ν gw gh) D :=
    fun D hD x hx => (hd x (hD hx)).continuousAt.continuousWithinAt
  have hinc : StrictMonoOn (schooling_value η w0 r ν gw gh) (Icc 0 Sst) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 Sst)
      (hcont _ fun x hx => hx.1) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hd x hx.1.le).deriv]
    have h1 : η' Sst ≤ η' x := hanti (mem_Ici.mpr hx.1.le) (mem_Ici.mpr hS) hx.2.le
    have h2 : η x < η Sst := hmono (mem_Ici.mpr hx.1.le) (mem_Ici.mpr hS) hx.2
    have hc0 : 0 < c := by linarith
    have : 0 < η' x - c * η x := by nlinarith
    positivity
  have hdec : StrictAntiOn (schooling_value η w0 r ν gw gh) (Ici Sst) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici Sst)
      (hcont _ fun x hx => hS.trans hx) fun x hx => ?_
    rw [interior_Ici] at hx
    have hx0 : 0 ≤ x := hS.trans (le_of_lt hx)
    rw [(hd x hx0).deriv]
    have h1 : η' x ≤ η' Sst := hanti (mem_Ici.mpr hS) (mem_Ici.mpr hx0) (le_of_lt hx)
    have h2 : η Sst < η x := hmono (mem_Ici.mpr hS) (mem_Ici.mpr hx0) hx
    have hc0 : 0 < c := by linarith
    have : η' x - c * η x < 0 := by nlinarith
    have he := Real.exp_pos (-c * x)
    have := mul_neg_of_pos_of_neg he this
    exact mul_neg_of_pos_of_neg hK0 this
  refine ⟨hinc, hdec, fun S hS0 hne => ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hinc ⟨hS0, hlt.le⟩ ⟨hS, le_rfl⟩ hlt
  · exact hdec (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt.le) hgt

/-- The ratio `η'/η` is antitone on `[0, ∞)` when `η > 0` is monotone and `η' ≥ 0` is antitone. -/
theorem schooling_ratio_antitone {η η' : ℝ → ℝ} (hpos : ∀ S, 0 ≤ S → 0 < η S)
    (hmono : MonotoneOn η (Ici 0)) (hanti : AntitoneOn η' (Ici 0))
    (hnn : ∀ S, 0 ≤ S → 0 ≤ η' S) : AntitoneOn (fun S => η' S / η S) (Ici 0) := by
  intro a ha b hb hab
  simp only
  have h1 := hanti ha hb hab
  have h2 := hmono ha hb hab
  have ha0 := hpos a ha
  have hb0 := hpos b hb
  rw [div_le_div_iff₀ hb0 ha0]
  have := hnn b hb
  nlinarith [hnn a ha]

/-- At most one point satisfies the first-order condition (10.10). -/
theorem equation_10_10_unique {η η' : ℝ → ℝ} {c S1 S2 : ℝ} (hc : 0 < c)
    (hpos : ∀ S, 0 ≤ S → 0 < η S) (hmono : StrictMonoOn η (Ici 0))
    (hanti : AntitoneOn η' (Ici 0)) (h1 : 0 ≤ S1) (h2 : 0 ≤ S2) (hf1 : η' S1 / η S1 = c)
    (hf2 : η' S2 / η S2 = c) : S1 = S2 := by
  have e1 : η' S1 = c * η S1 := by
    have := hpos S1 h1; field_simp at hf1; linarith
  have e2 : η' S2 = c * η S2 := by
    have := hpos S2 h2; field_simp at hf2; linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hanti (mem_Ici.mpr h1) (mem_Ici.mpr h2) hlt.le
    have := hmono (mem_Ici.mpr h1) (mem_Ici.mpr h2) hlt
    nlinarith
  · have := hanti (mem_Ici.mpr h2) (mem_Ici.mpr h1) hgt.le
    have := hmono (mem_Ici.mpr h2) (mem_Ici.mpr h1) hgt
    nlinarith

/-- Existence of `S*` under a crossing hypothesis (missing in the book): if `η'` is continuous,
`η'(0)/η(0) ≥ r + ν − g_w` and `η'(S̄)/η(S̄) ≤ r + ν − g_w` for some `S̄ ≥ 0`, then (10.10) has a
solution in `[0, S̄]`. -/
theorem equation_10_10_exists {η η' : ℝ → ℝ} {c Sbar : ℝ} (hη : ∀ S, 0 ≤ S → HasDerivAt η (η' S) S)
    (hη' : ContinuousOn η' (Ici 0)) (hpos : ∀ S, 0 ≤ S → 0 < η S) (hSbar : 0 ≤ Sbar)
    (h0 : c ≤ η' 0 / η 0) (h1 : η' Sbar / η Sbar ≤ c) :
    ∃ S ∈ Icc 0 Sbar, η' S / η S = c := by
  have hcont : ContinuousOn (fun S => η' S / η S) (Icc 0 Sbar) := by
    refine (hη'.mono fun x hx => hx.1).div (fun x hx => ?_) fun x hx => (hpos x hx.1).ne'
    exact (hη x hx.1).continuousAt.continuousWithinAt
  obtain ⟨S, hS, hSeq⟩ := intermediate_value_Icc' hSbar hcont ⟨h1, h0⟩
  exact ⟨S, hS, hSeq⟩

/-- The printed existence claim of MS p. 386: under the stated assumptions some `S* ≥ 0`
satisfies (10.10). -/
def equation_10_10_printed : Prop :=
  ∀ (η η' : ℝ → ℝ) (r ν gw gh : ℝ), 0 < ν → 0 ≤ gh → gw + gh < r + ν →
    (∀ S, HasDerivAt η (η' S) S) → Continuous η' → StrictMonoOn η (Ici 0) →
    ConcaveOn ℝ (Ici 0) η → (∀ S, 0 ≤ S → 0 < η S) → ∃ S, 0 ≤ S ∧ η' S / η S = r + ν - gw

/-- The printed existence claim fails: `η(S) = 1 + S/2` with `r = ν = 1/2`, `g_w = g_h = 0` has
`η'/η ≤ 1/2 < 1 = r + ν − g_w` on `[0, ∞)` (the optimum is the corner `S = 0`). -/
theorem equation_10_10_printed_false : ¬ equation_10_10_printed := by
  intro h
  have hd : ∀ S : ℝ, HasDerivAt (fun S : ℝ => 1 + S / 2) (1 / 2) S := fun S => by
    simpa using ((hasDerivAt_id S).div_const 2).const_add 1
  obtain ⟨S, hS, hfoc⟩ := h (fun S => 1 + S / 2) (fun _ => 1 / 2) (1 / 2) (1 / 2) 0 0
    (by norm_num) le_rfl (by norm_num) hd continuous_const
    (fun a _ b _ hab => by simp only; linarith)
    ⟨convex_Ici 0, fun x _ y _ a b _ _ hab => by simp only [smul_eq_mul]; nlinarith⟩
    (fun S hS => by positivity)
  have : (0 : ℝ) < 1 + S / 2 := by positivity
  field_simp at hfoc
  linarith

/-- Comparative statics of (10.10): if `S₁` solves (10.10) at `c₁ = r₁ + ν₁ − g_{w1}` and `S₂` at
`c₂ > c₁`, then `S₂ < S₁`. -/
theorem schooling_Sstar_anti {η η' : ℝ → ℝ} {c1 c2 S1 S2 : ℝ}
    (hpos : ∀ S, 0 ≤ S → 0 < η S) (hmono : MonotoneOn η (Ici 0)) (hanti : AntitoneOn η' (Ici 0))
    (hnn : ∀ S, 0 ≤ S → 0 ≤ η' S) (h1 : 0 ≤ S1) (h2 : 0 ≤ S2) (hf1 : η' S1 / η S1 = c1)
    (hf2 : η' S2 / η S2 = c2) (hc : c1 < c2) : S2 < S1 := by
  by_contra hle
  push Not at hle
  have := schooling_ratio_antitone hpos hmono hanti hnn (mem_Ici.mpr h1) (mem_Ici.mpr h2) hle
  simp only [hf1, hf2] at this
  linarith

/-- Acemoglu, MS p. 386 (after (10.10)): higher `r` and higher `ν` reduce schooling, higher `g_w`
raises it. Each comparison is between solutions of (10.10). -/
theorem schooling_comparative_statics {η η' : ℝ → ℝ} (hpos : ∀ S, 0 ≤ S → 0 < η S)
    (hmono : MonotoneOn η (Ici 0)) (hanti : AntitoneOn η' (Ici 0))
    (hnn : ∀ S, 0 ≤ S → 0 ≤ η' S) {S1 S2 r1 r2 ν1 ν2 g1 g2 : ℝ} (h1 : 0 ≤ S1) (h2 : 0 ≤ S2)
    (hf1 : η' S1 / η S1 = r1 + ν1 - g1) (hf2 : η' S2 / η S2 = r2 + ν2 - g2) :
    (ν1 = ν2 → g1 = g2 → r1 < r2 → S2 < S1) ∧ (r1 = r2 → g1 = g2 → ν1 < ν2 → S2 < S1) ∧
      (r1 = r2 → ν1 = ν2 → g1 < g2 → S1 < S2) := by
  refine ⟨fun hν hg hr => ?_, fun hr hg hν => ?_, fun hr hν hg => ?_⟩
  · exact schooling_Sstar_anti hpos hmono hanti hnn h1 h2 hf1 hf2 (by rw [hν, hg]; linarith)
  · exact schooling_Sstar_anti hpos hmono hanti hnn h1 h2 hf1 hf2 (by rw [hr, hg]; linarith)
  · exact schooling_Sstar_anti hpos hmono hanti hnn h2 h1 hf2 hf1 (by rw [hr, hν]; linarith)

/-- Acemoglu, Exercise 10.4 (first part), MS p. 414: individuals facing a higher discount rate
`r` choose less schooling (solutions of (10.10)). The regression question is not formalised. -/
theorem exercise_10_4 {η η' : ℝ → ℝ} (hpos : ∀ S, 0 ≤ S → 0 < η S)
    (hmono : MonotoneOn η (Ici 0)) (hanti : AntitoneOn η' (Ici 0))
    (hnn : ∀ S, 0 ≤ S → 0 ≤ η' S) {S1 S2 r1 r2 ν gw : ℝ} (h1 : 0 ≤ S1) (h2 : 0 ≤ S2)
    (hf1 : η' S1 / η S1 = r1 + ν - gw) (hf2 : η' S2 / η S2 = r2 + ν - gw) (hr : r1 < r2) :
    S2 < S1 :=
  (schooling_comparative_statics hpos hmono hanti hnn h1 h2 hf1 hf2).1 rfl rfl hr

/-- Acemoglu, (10.11), MS p. 387, corrected: "integrating (10.10)" is valid when the condition
holds at every schooling level, `η'(S)/η(S) = c` on `[0, ∞)`; then `ln η(S) = ln η(0) + cS`. -/
theorem equation_10_11 {η η' : ℝ → ℝ} {c : ℝ} (hη : ∀ S, 0 ≤ S → HasDerivAt η (η' S) S)
    (hpos : ∀ S, 0 ≤ S → 0 < η S) (hfoc : ∀ S, 0 ≤ S → η' S / η S = c) {S : ℝ} (hS : 0 ≤ S) :
    Real.log (η S) = Real.log (η 0) + c * S := by
  have hd : ∀ x, 0 ≤ x → HasDerivAt (fun x => Real.log (η x) - c * x) 0 x := by
    intro x hx
    have := ((hη x hx).log (hpos x hx).ne').sub ((hasDerivAt_id x).const_mul c)
    convert this using 1
    all_goals first | (ext y; simp) | (rw [hfoc x hx]; ring)
  have := constant_of_has_deriv_right_zero (f := fun x => Real.log (η x) - c * x) (a := 0) (b := S)
    (fun x hx => (hd x hx.1).continuousAt.continuousWithinAt)
    (fun x hx => (hd x hx.1).hasDerivWithinAt) S ⟨hS, le_rfl⟩
  simp only [mul_zero, sub_zero] at this
  linarith

/-- The step "integrating both sides of (10.10) with respect to `S`" read as: whenever `S*`
satisfies (10.10), `ln η(S) = ln η(S*) + c(S − S*)` for all `S ≥ 0`. -/
def equation_10_11_printed : Prop :=
  ∀ (η η' : ℝ → ℝ) (c Sst : ℝ), 0 < c → (∀ S, HasDerivAt η (η' S) S) →
    StrictMonoOn η (Ici 0) → ConcaveOn ℝ (Ici 0) η → (∀ S, 0 ≤ S → 0 < η S) → 0 ≤ Sst →
    η' Sst / η Sst = c → ∀ S, 0 ≤ S → Real.log (η S) = Real.log (η Sst) + c * (S - Sst)

/-- The pointwise condition does not integrate: `η(S) = 1 + S`, `c = 1/2`, `S* = 1`, but
`ln η(0) = 0 ≠ ln 2 − 1/2`. -/
theorem equation_10_11_printed_false : ¬ equation_10_11_printed := by
  intro h
  have hd : ∀ S : ℝ, HasDerivAt (fun S : ℝ => 1 + S) 1 S := fun S => by
    simpa using (hasDerivAt_id S).const_add 1
  have := h (fun S => 1 + S) (fun _ => 1) (1 / 2) 1 (by norm_num) hd
    (fun a _ b _ hab => by simp only; linarith)
    ⟨convex_Ici 0, fun x _ y _ a b _ _ hab => by simp only [smul_eq_mul]; nlinarith⟩
    (fun S hS => show (0 : ℝ) < 1 + S by linarith) zero_le_one (by norm_num) 0 le_rfl
  norm_num at this
  have h2 : (1 / 2 : ℝ) < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    have h4 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  linarith

/-- Acemoglu, (10.12), MS p. 387: with earnings `W(S, t) = w(0) e^{g_w t} e^{g_h(t − S)} η(S)` and
(10.10) holding at every schooling level (`equation_10_11`), log earnings are linear in schooling
`S` (coefficient `r + ν − g_w`) and experience `t − S` (coefficient `g_h`), plus the time trend
`g_w t`. -/
theorem equation_10_12 {η η' : ℝ → ℝ} {w0 r ν gw gh : ℝ} (hw0 : 0 < w0)
    (hη : ∀ S, 0 ≤ S → HasDerivAt η (η' S) S) (hpos : ∀ S, 0 ≤ S → 0 < η S)
    (hfoc : ∀ S, 0 ≤ S → η' S / η S = r + ν - gw) {S t : ℝ} (hS : 0 ≤ S) :
    Real.log (w0 * Real.exp (gw * t) * Real.exp (gh * (t - S)) * η S) =
      (Real.log w0 + Real.log (η 0)) + (r + ν - gw) * S + gw * t + gh * (t - S) := by
  rw [Real.log_mul (by positivity) (hpos S hS).ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul hw0.ne' (by positivity), Real.log_exp, Real.log_exp,
    equation_10_11 hη hpos hfoc hS]
  ring

end Schooling

end Acemoglu.HumanCapital
