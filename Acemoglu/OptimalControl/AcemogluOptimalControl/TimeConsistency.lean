/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib

/-! # Time consistency and exponential discounting (Acemoglu, Exercise 7.21(2))

Acemoglu, *Introduction to Modern Economic Growth*, Exercise 7.21, MS p. 305. With payoff
`β(t)f(x, y)` and autonomous `g`, the self at date `s` evaluates the continuation with weights
`β(t − s)` on dates `t ≥ s`, the date-0 self with weights `β(t)`. Both rank every continuation
plan in the same way for every payoff stream exactly when the weights are proportional:
`TimeConsistentDiscount β` (for each `s ≥ 0` there is `k > 0` with `β(t − s) = kβ(t)` for
`t ≥ s`). (That proportionality is necessary for agreement on all streams is the economic step
of the exercise and is taken as the definition here.)

* `exercise_7_21_exp_consistent`: exponential discounting `β(t) = e^{−ρt}` is time consistent.
* `exercise_7_21_consistent_exp`: a positive, continuous, time-consistent `β` with `β(0) = 1` is
  exponential on `[0, ∞)` (via the multiplicative Cauchy equation `β(a + b) = β(a)β(b)`,
  `exercise_7_21_cauchy`, and continuity of additive maps); `ρ ≥ 0` iff `β(1) ≤ 1`
  (`exercise_7_21_rho_nonneg`).
-/

namespace Acemoglu.OptimalControl

open Set

section TimeConsistency

/-- Acemoglu, Exercise 7.21(2), MS p. 305: the date-`s` weights `β(t − s)` on dates `t ≥ s` are
proportional to the date-0 weights `β(t)`. -/
def TimeConsistentDiscount (β : ℝ → ℝ) : Prop :=
  ∀ s, 0 ≤ s → ∃ k > 0, ∀ t, s ≤ t → β (t - s) = k * β t

/-- Exercise 7.21(2), "if": exponential discounting is time consistent. -/
theorem exercise_7_21_exp_consistent (ρ : ℝ) :
    TimeConsistentDiscount fun t => Real.exp (-ρ * t) := fun s _ =>
  ⟨Real.exp (ρ * s), Real.exp_pos _, fun t _ => by rw [← Real.exp_add]; ring_nf⟩

/-- Exercise 7.21(2): time consistency with `β(0) = 1` and `β > 0` gives the multiplicative
Cauchy equation `β(a + b) = β(a)β(b)` for `a, b ≥ 0`. -/
theorem exercise_7_21_cauchy {β : ℝ → ℝ} (h0 : β 0 = 1) (hpos : ∀ t, 0 ≤ t → 0 < β t)
    (h : TimeConsistentDiscount β) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    β (a + b) = β a * β b := by
  obtain ⟨k, -, hk⟩ := h a ha
  have h1 := hk a le_rfl
  rw [sub_self, h0] at h1
  have h2 := hk (a + b) (by linarith)
  rw [add_sub_cancel_left] at h2
  have hka : k = (β a)⁻¹ := eq_inv_of_mul_eq_one_left h1.symm
  rw [hka] at h2
  field_simp [(hpos a ha).ne'] at h2
  linarith

/-- Exercise 7.21(2), "only if": a positive, continuous, time-consistent discount factor with
`β(0) = 1` is exponential on `[0, ∞)`. -/
theorem exercise_7_21_consistent_exp {β : ℝ → ℝ} (h0 : β 0 = 1)
    (hpos : ∀ t, 0 ≤ t → 0 < β t) (hc : ContinuousOn β (Ici 0)) (h : TimeConsistentDiscount β) :
    ∀ t, 0 ≤ t → β t = Real.exp (-(-Real.log (β 1)) * t) := by
  set g : ℝ → ℝ := fun t => Real.log (β t) with hg
  have hadd : ∀ a b, 0 ≤ a → 0 ≤ b → g (a + b) = g a + g b := fun a b ha hb => by
    simp only [hg, exercise_7_21_cauchy h0 hpos h ha hb]
    exact Real.log_mul (hpos a ha).ne' (hpos b hb).ne'
  have hg0 : g 0 = 0 := by simp [hg, h0]
  have hgc : Continuous fun t => g (max t 0) := by
    have : ContinuousOn g (Ici 0) := fun t ht =>
      (Real.continuousAt_log (hpos t ht).ne').comp_continuousWithinAt (hc t ht)
    exact this.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0
  set G : ℝ → ℝ := fun t => if 0 ≤ t then g (max t 0) else -g (max (-t) 0) with hG
  have hGpos : ∀ t, 0 ≤ t → G t = g t := fun t ht => by simp [hG, ht]
  have hGneg : ∀ t, t < 0 → G t = -g (-t) := fun t ht => by
    simp [hG, not_le.2 ht, max_eq_left (by linarith : (0 : ℝ) ≤ -t)]
  have hGadd : ∀ a b, G (a + b) = G a + G b := by
    intro a b
    rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
    · rw [hGpos _ (by linarith), hGpos a ha, hGpos b hb, hadd a b ha hb]
    · rw [hGpos a ha, hGneg b hb]
      rcases le_or_gt 0 (a + b) with hab | hab
      · rw [hGpos _ hab]
        have := hadd (a + b) (-b) hab (by linarith)
        rw [show a + b + -b = a by ring] at this
        linarith
      · rw [hGneg _ hab]
        have := hadd a (-(a + b)) ha (by linarith)
        rw [show a + -(a + b) = -b by ring] at this
        linarith
    · rw [hGneg a ha, hGpos b hb]
      rcases le_or_gt 0 (a + b) with hab | hab
      · rw [hGpos _ hab]
        have := hadd (a + b) (-a) hab (by linarith)
        rw [show a + b + -a = b by ring] at this
        linarith
      · rw [hGneg _ hab]
        have := hadd b (-(a + b)) hb (by linarith)
        rw [show b + -(a + b) = -a by ring] at this
        linarith
    · rw [hGneg _ (by linarith), hGneg a ha, hGneg b hb]
      have := hadd (-a) (-b) (by linarith) (by linarith)
      rw [show -a + -b = -(a + b) by ring] at this
      linarith
  have hGc : Continuous G := by
    refine Continuous.if_le hgc ?_ continuous_const continuous_id fun t ht => ?_
    · exact (hgc.comp continuous_neg).neg
    · rw [← ht]
      simp [hg0]
  set Φ : ℝ →+ ℝ := ⟨⟨G, by simp [hGpos 0 le_rfl, hg0]⟩, hGadd⟩ with hΦ
  have hlin : ∀ t, G t = t * G 1 := fun t => by
    have := map_real_smul Φ hGc t 1
    simpa [hΦ] using this
  intro t ht
  have hβ : β t = Real.exp (g t) := (Real.exp_log (hpos t ht)).symm
  rw [hβ, ← hGpos t ht, hlin t, hGpos 1 zero_le_one]
  congr 1
  simp only [hg]
  ring

/-- Exercise 7.21(2): the discount rate `ρ = −log β(1)` is nonnegative iff `β(1) ≤ 1`. -/
theorem exercise_7_21_rho_nonneg {β : ℝ → ℝ} (h1 : 0 < β 1) :
    0 ≤ -Real.log (β 1) ↔ β 1 ≤ 1 := by
  rw [neg_nonneg]
  exact Real.log_nonpos_iff h1.le |>.trans (by constructor <;> intro h <;> linarith)

end TimeConsistency

end Acemoglu.OptimalControl
