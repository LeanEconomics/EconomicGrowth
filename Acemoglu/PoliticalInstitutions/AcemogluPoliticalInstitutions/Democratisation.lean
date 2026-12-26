/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib

/-!
# The Acemoglu–Robinson model of democratisation: Exercise 23.15 (partial)

Acemoglu, *Introduction to Modern Economic Growth*, Exercise 23.15, MS pp. 1093–1094 (the
verbal model of Section 23.4.4, MS pp. 1064–1068). A share `λ < 1/2` of rich agents with income
`θ/λ`, poor agents with income `(1 − θ)/(1 − λ)` (`θ > λ`); a linear tax `τ` redistributed
lump sum; income can be hidden at a loss `φ`; after a revolution the poor get `μ/(1 − λ)` each
and the rich nothing.

* Net income `democratisation_netIncome` (nobody hides iff `τ ≤ φ`): the poor's preferred tax
  is `φ` (`exercise_23_15_2_poor_tax`), the rich's is `0` (`exercise_23_15_2_rich_tax`).
* Part (2), `μ^l < 1 − θ`: no revolution threat even without taxes, and the rich strictly lose
  from extending the franchise (`exercise_23_15_2`).
* Part (3), `μ^l ∈ (1 − θ, (1 − φ)(1 − θ) + φ(1 − λ))`: revolution beats the untaxed status
  quo but not permanent redistribution at `τ = φ` (`exercise_23_15_3`); above the upper bound
  no tax prevents revolution (`exercise_23_15_3_bound_needed`).
* Part (6): values of temporary (Markov) concessions in a two-state `μ` process
  (`democratisation_concession_bellman`); when the concession value is below the revolution
  value and democracy's is not, only franchise extension prevents revolution and the rich
  prefer it (`exercise_23_15_6`); a parameter instance (`exercise_23_15_6_instance`).
* Not formalised: the definition of MPE in part (1) as a game object, the non-Markovian
  (subgame perfect) constructions of parts (4) and (7), and the discussions (5), (8).
-/

namespace Acemoglu.PoliticalInstitutions

section Democratisation

/-- Net income of an agent with pre-tax income `y` under the tax `τ` when income can be hidden
at cost `φ`: if `τ ≤ φ` nobody hides and the lump-sum transfer is `τ` (average income is `1`);
otherwise everyone hides and there is no revenue. -/
noncomputable def democratisation_netIncome (φ τ y : ℝ) : ℝ :=
  if τ ≤ φ then (1 - τ) * y + τ else (1 - φ) * y

/-- Poor income `(1 − θ)/(1 − λ)`. -/
noncomputable def democratisation_poorIncome (θ lam : ℝ) : ℝ := (1 - θ) / (1 - lam)

/-- Rich income `θ/λ`. -/
noncomputable def democratisation_richIncome (θ lam : ℝ) : ℝ := θ / lam

theorem democratisation_poorIncome_lt_one {θ lam : ℝ} (hlam : lam < 1) (hθ : lam < θ) :
    democratisation_poorIncome θ lam < 1 := by
  unfold democratisation_poorIncome; rw [div_lt_one (by linarith)]; linarith

theorem democratisation_richIncome_gt_one {θ lam : ℝ} (hlam : 0 < lam) (hθ : lam < θ) :
    1 < democratisation_richIncome θ lam := by
  unfold democratisation_richIncome; rw [one_lt_div hlam]; exact hθ

theorem democratisation_netIncome_of_le {φ τ y : ℝ} (h : τ ≤ φ) :
    democratisation_netIncome φ τ y = (1 - τ) * y + τ := by
  simp [democratisation_netIncome, h]

theorem democratisation_netIncome_of_lt {φ τ y : ℝ} (h : φ < τ) :
    democratisation_netIncome φ τ y = (1 - φ) * y := by
  simp [democratisation_netIncome, not_le.2 h]

/-- Acemoglu, Exercise 23.15(2), MS p. 1093: an agent with income `y < 1` (a poor agent)
strictly prefers `τ = φ` to any other `τ ∈ [0, 1]` (`φ ∈ (0, 1)`). -/
theorem exercise_23_15_2_poor_tax {φ τ y : ℝ} (hφ0 : 0 < φ) (hy : y < 1) (hτφ : τ ≠ φ) :
    democratisation_netIncome φ τ y < democratisation_netIncome φ φ y := by
  rw [democratisation_netIncome_of_le le_rfl]
  rcases le_or_gt τ φ with h | h
  · rw [democratisation_netIncome_of_le h]
    have : τ < φ := lt_of_le_of_ne h hτφ
    nlinarith
  · rw [democratisation_netIncome_of_lt h]
    nlinarith

/-- Acemoglu, Exercise 23.15(2), MS p. 1093: an agent with income `y ≥ 1` (a rich agent)
prefers `τ = 0` to any `τ ∈ [0, 1]`. -/
theorem exercise_23_15_2_rich_tax {φ τ y : ℝ} (hφ0 : 0 ≤ φ) (hy : 1 ≤ y) (hτ0 : 0 ≤ τ) :
    democratisation_netIncome φ τ y ≤ democratisation_netIncome φ 0 y := by
  rw [democratisation_netIncome_of_le hφ0]
  rcases le_or_gt τ φ with h | h
  · rw [democratisation_netIncome_of_le h]; nlinarith
  · rw [democratisation_netIncome_of_lt h]; nlinarith

/-- Acemoglu, Exercise 23.15(2), MS p. 1093: if `μ^l < 1 − θ`, a revolution is worse for the
poor than the untaxed status quo forever, `μ^l/((1 − λ)(1 − β)) < y^p/(1 − β)`, so there is no
threat; and the rich strictly lose from extending the franchise (then `τ = φ` forever):
`(y^r(φ))/(1 − β) < y^r/(1 − β)`. Hence in the MPE there is no taxation and no extension. -/
theorem exercise_23_15_2 {θ lam φ β μl : ℝ} (hlam0 : 0 < lam) (hlam : lam < 1 / 2)
    (hθ : lam < θ) (hφ0 : 0 < φ) (hβ : β < 1) (hμ : μl < 1 - θ) :
    μl / (1 - lam) / (1 - β) < democratisation_netIncome φ 0 (democratisation_poorIncome θ lam) /
        (1 - β) ∧
      democratisation_netIncome φ φ (democratisation_richIncome θ lam) / (1 - β) <
        democratisation_netIncome φ 0 (democratisation_richIncome θ lam) / (1 - β) := by
  have h1β : 0 < 1 - β := by linarith
  have h1l : 0 < 1 - lam := by linarith
  have hr := democratisation_richIncome_gt_one hlam0 hθ
  constructor
  · apply div_lt_div_of_pos_right _ h1β
    rw [democratisation_netIncome_of_le hφ0.le]
    unfold democratisation_poorIncome
    simp only [sub_zero, one_mul, add_zero]
    exact div_lt_div_of_pos_right hμ h1l
  · apply div_lt_div_of_pos_right _ h1β
    rw [democratisation_netIncome_of_le le_rfl, democratisation_netIncome_of_le hφ0.le]
    nlinarith

/-- Acemoglu, Exercise 23.15(3), MS p. 1093: for `1 − θ < μ^l < (1 − φ)(1 − θ) + φ(1 − λ)` the
poor would revolt against the untaxed status quo, but permanent redistribution at `τ = φ`
(by the rich, or by the poor after extension of the franchise) gives them more than a
revolution. -/
theorem exercise_23_15_3 {θ lam φ μl : ℝ} (hlam : lam < 1) (hφ0 : 0 < φ)
    (hlo : 1 - θ < μl) (hhi : μl < (1 - φ) * (1 - θ) + φ * (1 - lam)) :
    democratisation_netIncome φ 0 (democratisation_poorIncome θ lam) < μl / (1 - lam) ∧
      μl / (1 - lam) < democratisation_netIncome φ φ (democratisation_poorIncome θ lam) := by
  have h1l : 0 < 1 - lam := by linarith
  rw [democratisation_netIncome_of_le hφ0.le, democratisation_netIncome_of_le le_rfl]
  unfold democratisation_poorIncome
  simp only [sub_zero, one_mul, add_zero]
  refine ⟨div_lt_div_of_pos_right hlo h1l, ?_⟩
  rw [div_lt_iff₀ h1l]
  have : ((1 - φ) * ((1 - θ) / (1 - lam)) + φ) * (1 - lam) =
      (1 - φ) * (1 - θ) + φ * (1 - lam) := by field_simp
  linarith

/-- Acemoglu, Exercise 23.15(3), MS p. 1093 (why the upper bound is needed): if
`μ^l ≥ (1 − φ)(1 − θ) + φ(1 − λ)`, no tax rate `τ ∈ [0, 1]` gives the poor more than a
revolution. -/
theorem exercise_23_15_3_bound_needed {θ lam φ τ μl : ℝ} (hlam : lam < 1) (hθ : lam < θ)
    (hφ0 : 0 < φ)
    (hhi : (1 - φ) * (1 - θ) + φ * (1 - lam) ≤ μl) :
    democratisation_netIncome φ τ (democratisation_poorIncome θ lam) ≤ μl / (1 - lam) := by
  have h1l : 0 < 1 - lam := by linarith
  have hle : democratisation_netIncome φ τ (democratisation_poorIncome θ lam) ≤
      democratisation_netIncome φ φ (democratisation_poorIncome θ lam) := by
    rcases eq_or_ne τ φ with h | h
    · rw [h]
    · exact (exercise_23_15_2_poor_tax hφ0 (democratisation_poorIncome_lt_one hlam hθ) h).le
  refine le_trans hle ?_
  rw [democratisation_netIncome_of_le le_rfl]
  unfold democratisation_poorIncome
  rw [le_div_iff₀ h1l]
  have : ((1 - φ) * ((1 - θ) / (1 - lam)) + φ) * (1 - lam) =
      (1 - φ) * (1 - θ) + φ * (1 - lam) := by field_simp
  linarith

/-- Acemoglu, Exercise 23.15(6), MS p. 1094: values of a Markov concession (tax `φ` only when
`μ = μ^h`, which arrives with probability `q`): with `W = (q y_φ + (1 − q) y_0)/(1 − β)`,
`V_h = y_φ + βW` and `V_l = y_0 + βW` solve the poor's Bellman equations. -/
theorem democratisation_concession_bellman {β q yφ y0 : ℝ} (hβ : β < 1) :
    let W := (q * yφ + (1 - q) * y0) / (1 - β)
    yφ + β * W = yφ + β * (q * (yφ + β * W) + (1 - q) * (y0 + β * W)) ∧
      y0 + β * W = y0 + β * (q * (yφ + β * W) + (1 - q) * (y0 + β * W)) := by
  intro W
  have hβ' : 1 - β ≠ 0 := by linarith
  have h1 : (1 - β) * W = q * yφ + (1 - q) * y0 := by
    simp only [W]; field_simp
  clear_value W
  constructor <;> linear_combination β * h1

/-- Acemoglu, Exercise 23.15(6), MS p. 1094: in the high state, if the value of a temporary
(Markov) concession `V_h` is below the poor's revolution value `R = μ^h/((1 − λ)(1 − β))` while
the value of democracy (`τ = φ` forever) is not, then only extending the franchise prevents a
revolution, and the rich prefer extension (positive income forever) to revolution (zero). -/
theorem exercise_23_15_6 {θ lam φ β q μh : ℝ} (hlam0 : 0 < lam) (hθ : lam < θ) (hφ0 : 0 < φ)
    (hφ1 : φ < 1) (hβ : β < 1)
    (hconc : democratisation_netIncome φ φ (democratisation_poorIncome θ lam) +
      β * ((q * democratisation_netIncome φ φ (democratisation_poorIncome θ lam) +
        (1 - q) * democratisation_netIncome φ 0 (democratisation_poorIncome θ lam)) / (1 - β)) <
      μh / ((1 - lam) * (1 - β)))
    (hdem : μh / ((1 - lam) * (1 - β)) ≤
      democratisation_netIncome φ φ (democratisation_poorIncome θ lam) / (1 - β)) :
    (democratisation_netIncome φ φ (democratisation_poorIncome θ lam) +
      β * ((q * democratisation_netIncome φ φ (democratisation_poorIncome θ lam) +
        (1 - q) * democratisation_netIncome φ 0 (democratisation_poorIncome θ lam)) / (1 - β)) <
      μh / ((1 - lam) * (1 - β))) ∧
    μh / ((1 - lam) * (1 - β)) ≤
      democratisation_netIncome φ φ (democratisation_poorIncome θ lam) / (1 - β) ∧
    0 < democratisation_netIncome φ φ (democratisation_richIncome θ lam) / (1 - β) := by
  refine ⟨hconc, hdem, ?_⟩
  have hr := democratisation_richIncome_gt_one hlam0 hθ
  rw [democratisation_netIncome_of_le le_rfl]
  apply div_pos _ (by linarith)
  nlinarith

/-- Acemoglu, Exercise 23.15(6) (non-vacuity): with `λ = 1/4`, `θ = 1/2`, `φ = 1/2`,
`β = 9/10`, `q = 1/10`, `μ^h = 3/5` (and `μ^l = 1/10`, so `μ^h > 1 − θ > μ^l`) the hypotheses
hold: `V_h = 419/60 < R = 8 ≤ D = 25/3`. -/
theorem exercise_23_15_6_instance :
    democratisation_netIncome (1 / 2) (1 / 2) (democratisation_poorIncome (1 / 2) (1 / 4)) +
      9 / 10 * ((1 / 10 * democratisation_netIncome (1 / 2) (1 / 2)
        (democratisation_poorIncome (1 / 2) (1 / 4)) + (1 - 1 / 10) *
        democratisation_netIncome (1 / 2) 0 (democratisation_poorIncome (1 / 2) (1 / 4))) /
        (1 - 9 / 10)) < 3 / 5 / ((1 - 1 / 4) * (1 - 9 / 10)) ∧
    3 / 5 / ((1 - 1 / 4) * (1 - 9 / 10)) ≤
      democratisation_netIncome (1 / 2) (1 / 2) (democratisation_poorIncome (1 / 2) (1 / 4)) /
        (1 - 9 / 10) ∧
    (3 : ℝ) / 5 > 1 - 1 / 2 ∧ (1 : ℝ) - 1 / 2 > 1 / 10 := by
  norm_num [democratisation_netIncome, democratisation_poorIncome]

end Democratisation

end Acemoglu.PoliticalInstitutions
