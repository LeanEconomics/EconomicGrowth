/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluPoliticalEconomy.TaxGrowthCobbDouglas

/-!
# Distributional conflict and competition: factor price manipulation (Acemoglu, §22.3–22.3.1)

Acemoglu, *Introduction to Modern Economic Growth*, §22.3 and §22.3.1, MS pp. 951–956, and
Exercises 22.4–22.6 (MS p. 1014). Cobb–Douglas technology, `δ = 1`, elite and middle-class
entrepreneurs with productivities `A^e`, `A^m`, at most `L̄` workers each, group-specific taxes.

* Net revenue per worker at the production date: `π(τ) = (1 − τ)f(k̂(τ)) − k̂(τ)/β =
  (1 − α)k̂(τ)/(αβ)` (`elite_netRev_eq`), the maximal per-worker profit (`elite_netRev_max`).
* (22.21): labour demand of an entrepreneur (`equation_22_21`).
* Proposition 22.3 (corrected): with Condition 22.1 the unique market-clearing wage is
  `min(π^e, π^m)` (`proposition_22_3`), which is `β⁻¹` times the printed (22.22); the printed
  wage clears no market (`equation_22_22_printed_false`). Without Condition 22.1 the wage is 0
  (`proposition_22_3_no_condition`).
* Proposition 22.4 / Exercise 22.4: with zero wages the elite's per-period payoff has the
  unique maximiser `τ^e = 0`, `τ^m = τ^RE = min(1 − α, τ̄)` (`proposition_22_4`); transfers go
  only to the elite (`elite_transfers`). The book's claim that the elite's program is concave
  is false for `α > 1/2` (`exercise_22_4_printed_false`); it is concave on `[0, 2(1 − α)]` only,
  but strictly increasing up to `1 − α`, which is what the result needs.
* Proposition 22.5 / Exercise 22.5: with `φ = 0` and Conditions 22.1–22.2 the unique maximiser
  is `τ^e = 0`, `τ^m = τ̄` (`proposition_22_5`); without Condition 22.2 every tax pair is optimal
  (`exercise_22_5_3`).
* Proposition 22.6 / Exercise 22.6: with `τ^e = 0`, Condition 22.1, `φ > 0`, (22.27) and
  `τ̄ ≥ τ^COM`, the unique maximiser is `τ^COM = κ/(1 + κ)` (`proposition_22_6`,
  `elite_tauCOM_eq`). As printed (the elite also choosing `τ^e`, or `τ̄ < τ^COM`) it is false
  (`proposition_22_6_printed_false`, `proposition_22_6_printed_false_cap`).
* MS pp. 955–956: `(1 − α)/α < κ < ∞`, `1 − α < τ^COM < 1`, `τ^COM` decreasing in `φ`,
  increasing in `θ^e`, decreasing in `α` (`elite_kappa_facts`, `elite_tauCOM_statics`); `R^N`
  does not affect the optimum (`elite_RN_irrelevant`).
-/

namespace Acemoglu.PoliticalEconomy

open Set Real

section NetRevenue

/-- Net revenue per worker at the production date, `π(τ) = (1 − τ)f(k̂(τ)) − k̂(τ)/β`. -/
noncomputable def elite_netRev (α β A τ : ℝ) : ℝ :=
  (1 - τ) * taxGrowth_cdF α A (taxGrowth_cdKhat α β A τ) - taxGrowth_cdKhat α β A τ / β

/-- `π(τ) = (1 − α) k̂(τ)/(αβ)`. -/
theorem elite_netRev_eq {α β A τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hA : 0 < A)
    (hτ : τ ≤ 1) :
    elite_netRev α β A τ = (1 - α) * taxGrowth_cdKhat α β A τ / (α * β) := by
  rcases hτ.lt_or_eq with h | h
  · exact ((taxGrowth_cd_profit_le hα0 hα1 hβ hA h
      (taxGrowth_cdKhat_nonneg (α := α) hβ hA h.le)).2.2 rfl)
  · subst h
    have hk : taxGrowth_cdKhat α β A 1 = 0 := by
      unfold taxGrowth_cdKhat
      rw [sub_self, mul_zero, Real.zero_rpow (by
        have : 0 < 1 - α := by linarith
        positivity)]
      simp
    unfold elite_netRev
    rw [hk]; simp

/-- Acemoglu, MS p. 952: `π(τ)` is the maximal per-worker profit, attained only at `k̂(τ)`. -/
theorem elite_netRev_max {α β A τ k : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hA : 0 < A)
    (hτ : τ < 1) (hk : 0 ≤ k) :
    (1 - τ) * taxGrowth_cdF α A k - k / β ≤ elite_netRev α β A τ ∧
    ((1 - τ) * taxGrowth_cdF α A k - k / β = elite_netRev α β A τ ↔
      k = taxGrowth_cdKhat α β A τ) := by
  rw [elite_netRev_eq hα0 hα1 hβ hA hτ.le]
  exact taxGrowth_cd_profit_le hα0 hα1 hβ hA hτ hk

/-- `π(τ) = (β^{α/(1−α)}/α) (1 − α)(1 − τ)^{1/(1−α)} A`. -/
theorem elite_netRev_eq' {α β A τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hA : 0 < A)
    (hτ : τ ≤ 1) :
    elite_netRev α β A τ =
      β ^ (α / (1 - α)) / α * ((1 - α) * (1 - τ) ^ (α / (1 - α) + 1) * A) := by
  rw [elite_netRev_eq hα0 hα1 hβ hA hτ]
  unfold taxGrowth_cdKhat
  rw [Real.mul_rpow hβ.le (by linarith), taxGrowth_exp hα1,
    Real.rpow_add' hβ.le (by have : 0 < α / (1 - α) := div_pos hα0 (by linarith); linarith),
    Real.rpow_one]
  field_simp

/-- Output per worker `f(k̂(τ)) = (β^{α/(1−α)}/α)(1 − τ)^{α/(1−α)} A`. -/
theorem elite_output_eq {α β A τ : ℝ} (hβ : 0 < β) (hA : 0 < A) (hτ : τ ≤ 1) :
    taxGrowth_cdF α A (taxGrowth_cdKhat α β A τ) =
      β ^ (α / (1 - α)) / α * ((1 - τ) ^ (α / (1 - α)) * A) := by
  rw [taxGrowth_cdF_khat hβ hA hτ, Real.mul_rpow hβ.le (by linarith)]
  ring

/-- `π` is strictly decreasing on `[0, 1]`. -/
theorem elite_netRev_strictAnti {α β A : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hA : 0 < A) : StrictAntiOn (elite_netRev α β A) (Icc 0 1) := by
  intro x hx y hy hxy
  rw [elite_netRev_eq hα0 hα1 hβ hA hx.2, elite_netRev_eq hα0 hα1 hβ hA hy.2]
  have hab : 0 < α * β := mul_pos hα0 hβ
  apply div_lt_div_of_pos_right _ hab
  apply mul_lt_mul_of_pos_left _ (by linarith)
  unfold taxGrowth_cdKhat
  apply mul_lt_mul_of_pos_right _ hA
  exact Real.rpow_lt_rpow (mul_nonneg hβ.le (by linarith [hy.2]))
    (mul_lt_mul_of_pos_left (by linarith) hβ) (div_pos one_pos (by linarith))

/-- `π(τ) > 0` for `τ < 1`. -/
theorem elite_netRev_pos {α β A τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hA : 0 < A)
    (hτ : τ < 1) : 0 < elite_netRev α β A τ := by
  rw [elite_netRev_eq hα0 hα1 hβ hA hτ.le]
  have : 0 < taxGrowth_cdKhat α β A τ :=
    mul_pos (Real.rpow_pos_of_pos (mul_pos hβ (by linarith)) _) hA
  have : 0 < 1 - α := by linarith
  positivity

end NetRevenue

section LabourMarket

/-- Acemoglu, (22.21), MS p. 952: `L` maximises `L(π − w)` over `[0, L̄]` iff `L = 0` when
`w > π` and `L = L̄` when `w < π` (any `L ∈ [0, L̄]` when `w = π`). -/
theorem equation_22_21 {p w Lbar L : ℝ} (hL : L ∈ Icc 0 Lbar) :
    (∀ L' ∈ Icc 0 Lbar, L' * (p - w) ≤ L * (p - w)) ↔ ((p < w → L = 0) ∧ (w < p → L = Lbar)) := by
  constructor
  · intro h
    refine ⟨fun hw => ?_, fun hw => ?_⟩
    · have := h 0 ⟨le_rfl, hL.1.trans hL.2⟩
      nlinarith [hL.1]
    · have := h Lbar ⟨hL.1.trans hL.2, le_rfl⟩
      nlinarith [hL.2]
  · rintro ⟨h1, h2⟩ L' hL'
    rcases lt_trichotomy p w with hw | hw | hw
    · rw [h1 hw]; nlinarith [hL'.1]
    · rw [hw]; simp
    · rw [h2 hw]; nlinarith [hL'.2]

/-- A labour-market equilibrium (MS p. 952): each group's employment per entrepreneur is a
best response to the wage `w ≥ 0`, labour demand does not exceed the unit supply, and a
positive wage requires full employment. -/
def elite_IsLabourEqm (θe θm Lbar pe pm w Le Lm : ℝ) : Prop :=
  0 ≤ w ∧ Le ∈ Icc 0 Lbar ∧ Lm ∈ Icc 0 Lbar ∧ (pe < w → Le = 0) ∧ (w < pe → Le = Lbar) ∧
    (pm < w → Lm = 0) ∧ (w < pm → Lm = Lbar) ∧ θe * Le + θm * Lm ≤ 1 ∧
    (0 < w → θe * Le + θm * Lm = 1)

/-- Acemoglu, Proposition 22.3, MS p. 952 (corrected wage). With `θ^eL̄ < 1`, `θ^mL̄ < 1` and
Condition 22.1 `(θ^e + θ^m)L̄ > 1`, the unique market-clearing wage at the production date is
`min(π^e, π^m)`, the smaller of the two net revenues per worker, and it is attained. -/
theorem proposition_22_3 {θe θm Lbar pe pm : ℝ} (hθe : 0 < θe) (hθm : 0 < θm) (hL : 0 < Lbar)
    (he : θe * Lbar < 1) (hm : θm * Lbar < 1) (hC : 1 < (θe + θm) * Lbar) (hpe : 0 < pe)
    (hpm : 0 < pm) :
    (∃ Le Lm, elite_IsLabourEqm θe θm Lbar pe pm (min pe pm) Le Lm) ∧
      ∀ w Le Lm, elite_IsLabourEqm θe θm Lbar pe pm w Le Lm → w = min pe pm := by
  constructor
  · rcases le_total pm pe with h | h
    · refine ⟨Lbar, (1 - θe * Lbar) / θm, ?_⟩
      rw [min_eq_right h]
      have h1 : (1 - θe * Lbar) / θm ≤ Lbar := by rw [div_le_iff₀ hθm]; nlinarith
      have h0 : 0 ≤ (1 - θe * Lbar) / θm := div_nonneg (by linarith) hθm.le
      refine ⟨hpm.le, ⟨hL.le, le_rfl⟩, ⟨h0, h1⟩, fun h' => absurd h' (not_lt.2 h),
        fun _ => rfl, fun h' => absurd h' (lt_irrefl _), fun h' => absurd h' (lt_irrefl _),
        ?_, fun _ => ?_⟩
      · rw [mul_div_cancel₀ _ hθm.ne']; linarith
      · rw [mul_div_cancel₀ _ hθm.ne']; ring
    · refine ⟨(1 - θm * Lbar) / θe, Lbar, ?_⟩
      rw [min_eq_left h]
      have h1 : (1 - θm * Lbar) / θe ≤ Lbar := by rw [div_le_iff₀ hθe]; nlinarith
      have h0 : 0 ≤ (1 - θm * Lbar) / θe := div_nonneg (by linarith) hθe.le
      refine ⟨hpe.le, ⟨h0, h1⟩, ⟨hL.le, le_rfl⟩, fun h' => absurd h' (lt_irrefl _),
        fun h' => absurd h' (lt_irrefl _), fun h' => absurd h' (not_lt.2 h), fun _ => rfl,
        ?_, fun _ => ?_⟩
      · rw [mul_div_cancel₀ _ hθe.ne']; linarith
      · rw [mul_div_cancel₀ _ hθe.ne']; ring
  · rintro w Le Lm ⟨hw, hLe, hLm, he0, heL, hm0, hmL, hsup, hfull⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := heL (lt_of_lt_of_le hlt (min_le_left _ _))
      have h2 := hmL (lt_of_lt_of_le hlt (min_le_right _ _))
      rw [h1, h2] at hsup
      nlinarith
    · have hwpos : 0 < w := lt_of_le_of_lt (le_min hpe.le hpm.le) hgt
      have hfe := hfull hwpos
      rcases min_lt_iff.1 hgt with h | h
      · rw [he0 h] at hfe
        nlinarith [hLm.2]
      · rw [hm0 h] at hfe
        nlinarith [hLe.2]

/-- Acemoglu, Proposition 22.3, MS p. 952, second case: if `(θ^e + θ^m)L̄ < 1` the unique
equilibrium wage is `0`. -/
theorem proposition_22_3_no_condition {θe θm Lbar pe pm : ℝ} (hθe : 0 < θe) (hθm : 0 < θm)
    (hL : 0 < Lbar) (hC : (θe + θm) * Lbar < 1) (hpe : 0 < pe) (hpm : 0 < pm) :
    elite_IsLabourEqm θe θm Lbar pe pm 0 Lbar Lbar ∧
      ∀ w Le Lm, elite_IsLabourEqm θe θm Lbar pe pm w Le Lm → w = 0 := by
  refine ⟨⟨le_rfl, ⟨hL.le, le_rfl⟩, ⟨hL.le, le_rfl⟩, fun h => absurd h (not_lt.2 hpe.le),
    fun _ => rfl, fun h => absurd h (not_lt.2 hpm.le), fun _ => rfl, by nlinarith,
    fun h => absurd h (lt_irrefl _)⟩, ?_⟩
  rintro w Le Lm ⟨hw, hLe, hLm, -, -, -, -, -, hfull⟩
  by_contra hne
  have := hfull (lt_of_le_of_ne hw (Ne.symm hne))
  nlinarith [hLe.2, hLm.2]

/-- Acemoglu, (22.22), MS p. 952, as printed: the wage `(1 − α)/α (β(1 − τ))^{1/(1−α)} A`
(the minimum over the two groups) is `β · min(π^e, π^m)`, the net revenue discounted back to
the investment date. Under Condition 22.1 it is not a market-clearing wage. -/
theorem equation_22_22_printed_false {α β Ae Am τe τm θe θm Lbar : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1) (hAe : 0 < Ae) (hAm : 0 < Am) (hτe : τe < 1)
    (hτm : τm < 1) (hθe : 0 < θe) (hθm : 0 < θm) (hL : 0 < Lbar) (he : θe * Lbar < 1)
    (hm : θm * Lbar < 1) (hC : 1 < (θe + θm) * Lbar) :
    min ((1 - α) / α * taxGrowth_cdKhat α β Ae τe) ((1 - α) / α * taxGrowth_cdKhat α β Am τm) =
      β * min (elite_netRev α β Ae τe) (elite_netRev α β Am τm) ∧
    ∀ Le Lm, ¬ elite_IsLabourEqm θe θm Lbar (elite_netRev α β Ae τe) (elite_netRev α β Am τm)
      (min ((1 - α) / α * taxGrowth_cdKhat α β Ae τe)
        ((1 - α) / α * taxGrowth_cdKhat α β Am τm)) Le Lm := by
  have hpe := elite_netRev_pos hα0 hα1 hβ hAe hτe
  have hpm := elite_netRev_pos hα0 hα1 hβ hAm hτm
  have key : ∀ A τ, τ < 1 → 0 < A →
      (1 - α) / α * taxGrowth_cdKhat α β A τ = β * elite_netRev α β A τ := by
    intro A τ hτ hA
    rw [elite_netRev_eq hα0 hα1 hβ hA hτ.le]
    field_simp
  have heq : min ((1 - α) / α * taxGrowth_cdKhat α β Ae τe)
      ((1 - α) / α * taxGrowth_cdKhat α β Am τm) =
      β * min (elite_netRev α β Ae τe) (elite_netRev α β Am τm) := by
    rw [key Ae τe hτe hAe, key Am τm hτm hAm, mul_min_of_nonneg _ _ hβ.le]
  refine ⟨heq, fun Le Lm h => ?_⟩
  have := (proposition_22_3 hθe hθm hL he hm hC hpe hpm).2 _ Le Lm h
  rw [heq] at this
  have hpos : 0 < min (elite_netRev α β Ae τe) (elite_netRev α β Am τm) := lt_min hpe hpm
  nlinarith

end LabourMarket

section RevenueExtraction

/-- Output per worker is nonnegative. -/
theorem elite_output_nonneg {α β A τ : ℝ} (hα0 : 0 < α) (hβ : 0 < β) (hA : 0 < A) (hτ : τ ≤ 1) :
    0 ≤ taxGrowth_cdF α A (taxGrowth_cdKhat α β A τ) := by
  rw [taxGrowth_cdF_khat hβ hA hτ]
  have := Real.rpow_nonneg (mul_nonneg hβ.le (by linarith : (0 : ℝ) ≤ 1 - τ)) (α / (1 - α))
  positivity

/-- The elite do not tax themselves (MS pp. 953–954): for `0 ≤ φ ≤ 1` and `τ ∈ (0, 1]`,
own net revenue plus the redistributed share of the self-tax, `π(τ) + φτf(k̂(τ))`, is strictly
below the untaxed net revenue `π(0)`. -/
theorem elite_selfTax_lt {α β A φ τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hA : 0 < A)
    (hφ1 : φ ≤ 1) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    elite_netRev α β A τ + φ * τ * taxGrowth_cdF α A (taxGrowth_cdKhat α β A τ) <
      elite_netRev α β A 0 := by
  set k := taxGrowth_cdKhat α β A τ
  have hf := elite_output_nonneg hα0 hβ hA hτ1 (α := α) (β := β) (A := A)
  have hk : 0 ≤ k := taxGrowth_cdKhat_nonneg hβ hA hτ1
  have hmax := elite_netRev_max hα0 hα1 hβ hA (τ := 0) one_pos hk
  have hne : k ≠ taxGrowth_cdKhat α β A 0 := by
    intro h
    have h1 := elite_netRev_strictAnti hα0 hα1 hβ hA ⟨le_rfl, zero_le_one⟩ ⟨hτ0.le, hτ1⟩ hτ0
    rw [elite_netRev_eq hα0 hα1 hβ hA hτ1, elite_netRev_eq hα0 hα1 hβ hA zero_le_one] at h1
    rw [← h] at h1
    exact lt_irrefl _ h1
  have hlt : (1 - 0) * taxGrowth_cdF α A k - k / β < elite_netRev α β A 0 :=
    lt_of_le_of_ne hmax.1 (fun h => hne (hmax.2.1 h))
  have : φ * τ * taxGrowth_cdF α A k ≤ τ * taxGrowth_cdF α A k := by
    have := mul_le_mul_of_nonneg_right hφ1 (mul_nonneg hτ0.le hf)
    nlinarith
  unfold elite_netRev at hlt ⊢
  linarith

/-- The per-period payoff of a group `g` in power when wages are zero (MS p. 953): own net
revenue `L̄π_g(τ^g)`, plus its share of the redistributed revenue
`φ(θ^gL̄τ^g f_g + θ^oL̄τ^o f_o)/θ^g`, plus resource rents `R^N/θ^g`. -/
noncomputable def elite_payoffRE (α β φ θg θo Lbar Ag Ao RN τg τo : ℝ) : ℝ :=
  Lbar * elite_netRev α β Ag τg + φ / θg * (θg * Lbar * τg *
    taxGrowth_cdF α Ag (taxGrowth_cdKhat α β Ag τg) +
    θo * Lbar * τo * taxGrowth_cdF α Ao (taxGrowth_cdKhat α β Ao τo)) + RN / θg

/-- Acemoglu, Proposition 22.4 and Exercise 22.4, MS p. 953 (static part). If Condition 22.1
fails (so `w = 0`, Proposition 22.3) and `0 < φ ≤ 1`, the elite's per-period payoff on
`[0, τ̄]²` (`τ̄ ≤ 1`) has the unique maximiser `τ^e = 0`, `τ^m = τ^RE = min(1 − α, τ̄)`. -/
theorem proposition_22_4 {α β φ θe θm Lbar Ae Am RN τbar τe τm : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hφ0 : 0 < φ) (hφ1 : φ ≤ 1) (hθe : 0 < θe) (hθm : 0 < θm)
    (hL : 0 < Lbar) (hAe : 0 < Ae) (hAm : 0 < Am) (hτ0 : 0 < τbar) (hτ1 : τbar ≤ 1)
    (he : τe ∈ Icc 0 τbar) (hm : τm ∈ Icc 0 τbar) (hne : (τe, τm) ≠ (0, min (1 - α) τbar)) :
    elite_payoffRE α β φ θe θm Lbar Ae Am RN τe τm <
      elite_payoffRE α β φ θe θm Lbar Ae Am RN 0 (min (1 - α) τbar) := by
  set τRE := min (1 - α) τbar
  have hRE1 : τRE ≤ 1 := (min_le_right _ _).trans hτ1
  have hK : 0 < β ^ (α / (1 - α)) * Am / α := by positivity
  -- the middle-class revenue part
  have hrev : ∀ τ, τ ≤ 1 → τ * taxGrowth_cdF α Am (taxGrowth_cdKhat α β Am τ) =
      β ^ (α / (1 - α)) * Am / α * (τ * (1 - τ) ^ (α / (1 - α))) := fun τ hτ =>
    taxGrowth_cdRevenue_eq hβ hAm hτ
  have hm1 : τm ≤ 1 := hm.2.trans hτ1
  have hlaf : τm * (1 - τm) ^ (α / (1 - α)) ≤ τRE * (1 - τRE) ^ (α / (1 - α)) := by
    by_cases h : τm = τRE
    · rw [h]
    · exact (taxGrowth_laffer_lt hα0 hα1 hτ0.le hτ1 hm h).le
  have hself : elite_netRev α β Ae τe + φ * τe * taxGrowth_cdF α Ae (taxGrowth_cdKhat α β Ae τe)
      ≤ elite_netRev α β Ae 0 := by
    rcases he.1.lt_or_eq with h | h
    · exact (elite_selfTax_lt hα0 hα1 hβ hAe hφ1 h (he.2.trans hτ1)).le
    · rw [← h]; simp
  have hc : 0 < φ / θe * (θm * Lbar) := by positivity
  have expand : ∀ x y, x ≤ 1 → y ≤ 1 → elite_payoffRE α β φ θe θm Lbar Ae Am RN x y =
      Lbar * (elite_netRev α β Ae x + φ * x * taxGrowth_cdF α Ae (taxGrowth_cdKhat α β Ae x)) +
      φ / θe * (θm * Lbar) * (β ^ (α / (1 - α)) * Am / α * (y * (1 - y) ^ (α / (1 - α)))) +
      RN / θe := by
    intro x y _ hy
    unfold elite_payoffRE
    rw [← hrev y hy]
    field_simp
    ring
  rw [expand _ _ (he.2.trans hτ1) hm1, expand _ _ zero_le_one hRE1]
  simp only [mul_zero, zero_mul, add_zero]
  by_cases h0 : τe = 0
  · have hmne : τm ≠ τRE := fun h => hne (by rw [h0, h])
    have := taxGrowth_laffer_lt hα0 hα1 hτ0.le hτ1 hm hmne
    subst h0
    simp only [mul_zero, zero_mul, add_zero]
    nlinarith [mul_lt_mul_of_pos_left this hK, mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_left this hK) hc]
  · have := elite_selfTax_lt hα0 hα1 hβ hAe hφ1 (lt_of_le_of_ne he.1 (Ne.symm h0))
      (he.2.trans hτ1)
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlaf hK.le) hc.le,
      mul_lt_mul_of_pos_left this hL]

/-- Acemoglu, MS p. 953 (Proposition 22.4): after the revenue is collected the elite give
nothing to workers and the middle class: with nonnegative transfers and the budget
`T^w + θ^mT^m + θ^eT^e ≤ B`, the elite transfer is at most `B/θ^e`, with equality iff
`T^w = T^m = 0` and the budget binds. -/
theorem elite_transfers {θe θm B Tw Tm Te : ℝ} (hθe : 0 < θe) (hθm : 0 < θm) (hw : 0 ≤ Tw)
    (hm : 0 ≤ Tm) (hb : Tw + θm * Tm + θe * Te ≤ B) :
    Te ≤ B / θe ∧ (Te = B / θe ↔ Tw = 0 ∧ Tm = 0 ∧ Tw + θm * Tm + θe * Te = B) := by
  rw [le_div_iff₀ hθe]
  refine ⟨by nlinarith, ⟨fun h => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩⟩
  · rw [h, mul_div_cancel₀ _ hθe.ne'] at hb
    have h2 : θm * Tm = 0 := by nlinarith
    have : Tm = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd h hθm.ne'
      · exact h
    refine ⟨by nlinarith, this, ?_⟩
    rw [h, mul_div_cancel₀ _ hθe.ne']; nlinarith
  · rw [h1, h2] at h3
    field_simp
    linarith

/-- Acemoglu, Exercise 22.4, MS p. 1014, as printed: "the maximization program of the elite is
concave". False for `α > 1/2`: with `α = 3/4` the revenue `τ(1 − τ)^{α/(1−α)} = τ(1 − τ)³` is
not concave on `[0, 1]`. (It is concave on `[0, 2(1 − α)]` and strictly increasing on
`[0, 1 − α]`, `taxGrowth_G_strictMonoOn`, which is what `τ̄ < 1 − α ⇒ τ^m = τ̄` needs.) -/
theorem exercise_22_4_printed_false :
    ¬ ∀ α : ℝ, 0 < α → α < 1 →
      ConcaveOn ℝ (Icc 0 1) (fun τ : ℝ => τ * (1 - τ) ^ (α / (1 - α))) := by
  intro h
  have h3 := (h (3 / 4) (by norm_num) (by norm_num)).2
    (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num) (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have e : (3 / 4 : ℝ) / (1 - 3 / 4) = ((3 : ℕ) : ℝ) := by norm_num
  simp only [smul_eq_mul, e, Real.rpow_natCast] at h3
  norm_num at h3

end RevenueExtraction

section FactorPriceManipulation

/-- Acemoglu, Condition 22.2, MS p. 953 (printed with a stray parenthesis):
`A^e > (1 − τ̄)^{1/(1−α)} A^m`. -/
def condition_22_2 (α Ae Am τbar : ℝ) : Prop := (1 - τbar) ^ (1 / (1 - α)) * Am < Ae

/-- Condition 22.2 says that at the maximal tax the middle class's net revenue per worker is
below the elite's untaxed net revenue. -/
theorem condition_22_2_iff {α β Ae Am τbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hAe : 0 < Ae) (hAm : 0 < Am) (hτ : τbar ≤ 1) :
    condition_22_2 α Ae Am τbar ↔ elite_netRev α β Am τbar < elite_netRev α β Ae 0 := by
  rw [elite_netRev_eq' hα0 hα1 hβ hAm hτ, elite_netRev_eq' hα0 hα1 hβ hAe zero_le_one,
    condition_22_2, taxGrowth_exp hα1]
  have hu : 0 < β ^ (α / (1 - α)) / α * (1 - α) := by
    have : 0 < 1 - α := by linarith
    positivity
  simp only [sub_zero, Real.one_rpow]
  constructor
  · intro h; nlinarith [mul_lt_mul_of_pos_left h hu]
  · intro h
    by_contra hn
    push Not at hn
    nlinarith [mul_le_mul_of_nonneg_left hn hu.le]

/-- The elite's per-period payoff with `φ = 0` under Condition 22.1 (MS p. 953): by
Proposition 22.3 the wage is `min(π^e, π^m)`, so each elite entrepreneur earns
`L̄ max(π^e − π^m, 0)`; plus the resource rents `R^N/θ^e`. -/
noncomputable def elite_payoffFPM (α β θe Lbar Ae Am RN τe τm : ℝ) : ℝ :=
  Lbar * max (elite_netRev α β Ae τe - elite_netRev α β Am τm) 0 + RN / θe

/-- The elite profit in any labour-market equilibrium under Condition 22.1 is
`L̄ max(π^e − π^m, 0)` (the derivation of `elite_payoffFPM`). -/
theorem elite_profit_eqm {θe θm Lbar pe pm w Le Lm : ℝ} (hθe : 0 < θe) (hθm : 0 < θm)
    (hL : 0 < Lbar) (he : θe * Lbar < 1) (hm : θm * Lbar < 1) (hC : 1 < (θe + θm) * Lbar)
    (hpe : 0 < pe) (hpm : 0 < pm) (h : elite_IsLabourEqm θe θm Lbar pe pm w Le Lm) :
    Le * (pe - w) = Lbar * max (pe - pm) 0 := by
  have hw := (proposition_22_3 hθe hθm hL he hm hC hpe hpm).2 w Le Lm h
  rcases lt_or_ge pm pe with hlt | hge
  · rw [hw, min_eq_right hlt.le, h.2.2.2.2.1 (by rw [hw, min_eq_right hlt.le]; exact hlt),
      max_eq_left (by linarith)]
  · rw [hw, min_eq_left hge, max_eq_right (by linarith)]; simp

/-- Acemoglu, Proposition 22.5 and Exercise 22.5(1), MS p. 953 (static part). With `φ = 0`,
Condition 22.1 (through `elite_payoffFPM`) and Condition 22.2, the elite's payoff on
`[0, τ̄]²` has the unique maximiser `τ^e = 0`, `τ^m = τ^FPM = τ̄`. -/
theorem proposition_22_5 {α β θe Lbar Ae Am RN τbar τe τm : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hL : 0 < Lbar) (hAe : 0 < Ae) (hAm : 0 < Am) (hτ0 : 0 < τbar) (hτ1 : τbar ≤ 1)
    (h22 : condition_22_2 α Ae Am τbar) (he : τe ∈ Icc 0 τbar) (hm : τm ∈ Icc 0 τbar)
    (hne : (τe, τm) ≠ (0, τbar)) :
    elite_payoffFPM α β θe Lbar Ae Am RN τe τm < elite_payoffFPM α β θe Lbar Ae Am RN 0 τbar := by
  have hc := (condition_22_2_iff hα0 hα1 hβ hAe hAm hτ1).1 h22
  have hA := elite_netRev_strictAnti hα0 hα1 hβ hAe
  have hM := elite_netRev_strictAnti hα0 hα1 hβ hAm
  have h1 : elite_netRev α β Ae τe ≤ elite_netRev α β Ae 0 := hA.antitoneOn
    ⟨le_rfl, zero_le_one⟩ ⟨he.1, he.2.trans hτ1⟩ he.1
  have h2 : elite_netRev α β Am τbar ≤ elite_netRev α β Am τm := hM.antitoneOn
    ⟨hm.1, hm.2.trans hτ1⟩ ⟨hτ0.le, hτ1⟩ hm.2
  have hstrict : elite_netRev α β Ae τe - elite_netRev α β Am τm <
      elite_netRev α β Ae 0 - elite_netRev α β Am τbar := by
    by_cases h0 : τe = 0
    · have hmne : τm < τbar := lt_of_le_of_ne hm.2 (fun h => hne (by rw [h0, h]))
      have := hM ⟨hm.1, hm.2.trans hτ1⟩ ⟨hτ0.le, hτ1⟩ hmne
      rw [h0]; linarith
    · have := hA ⟨le_rfl, zero_le_one⟩ ⟨he.1, he.2.trans hτ1⟩ (lt_of_le_of_ne he.1 (Ne.symm h0))
      linarith
  unfold elite_payoffFPM
  have hpos : 0 < elite_netRev α β Ae 0 - elite_netRev α β Am τbar := by linarith
  rw [max_eq_left hpos.le]
  have : max (elite_netRev α β Ae τe - elite_netRev α β Am τm) 0 <
      elite_netRev α β Ae 0 - elite_netRev α β Am τbar := max_lt hstrict hpos
  nlinarith

/-- Acemoglu, Exercise 22.5(2)–(3), MS p. 1014: without Condition 22.2 the elite earn zero
profits at every tax pair, so every `(τ^e, τ^m) ∈ [0, τ̄]²` is optimal and the equilibrium of
Proposition 22.5 is not unique; this is why Condition 22.2 is needed. -/
theorem exercise_22_5_3 {α β θe Lbar Ae Am RN τbar τe τm : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hAe : 0 < Ae) (hAm : 0 < Am) (hτ1 : τbar ≤ 1)
    (h22 : ¬ condition_22_2 α Ae Am τbar) (he : τe ∈ Icc 0 τbar) (hm : τm ∈ Icc 0 τbar) :
    elite_payoffFPM α β θe Lbar Ae Am RN τe τm = RN / θe := by
  have hc : elite_netRev α β Ae 0 ≤ elite_netRev α β Am τbar :=
    not_lt.1 (fun h => h22 ((condition_22_2_iff hα0 hα1 hβ hAe hAm hτ1).2 h))
  have h1 : elite_netRev α β Ae τe ≤ elite_netRev α β Ae 0 :=
    (elite_netRev_strictAnti hα0 hα1 hβ hAe).antitoneOn
    ⟨le_rfl, zero_le_one⟩ ⟨he.1, he.2.trans hτ1⟩ he.1
  have h2 : elite_netRev α β Am τbar ≤ elite_netRev α β Am τm :=
    (elite_netRev_strictAnti hα0 hα1 hβ hAm).antitoneOn
    ⟨hm.1, hm.2.trans hτ1⟩ ⟨hm.1.trans hm.2, hτ1⟩ hm.2
  unfold elite_payoffFPM
  rw [max_eq_right (by linarith)]
  ring

end FactorPriceManipulation

section Competition

/-- The elite's per-period payoff under Condition 22.1 with `φ > 0` (MS pp. 954–955, (22.24)–
(22.26) with the timing made consistent): if the middle class's net revenue is below the
elite's, the wage is `π^m`, each elite entrepreneur employs `L̄` and the middle class the
remaining `1 − θ^eL̄` workers; otherwise (the (22.26) case) the wage is `π^e`, the elite earn no
profit and employ the `1 − θ^mL̄` workers the middle class leave. To this add the elite's share
of the redistributed revenue and `R^N/θ^e`. -/
noncomputable def elite_payoffCOM (α β φ θe θm Lbar Ae Am RN τe τm : ℝ) : ℝ :=
  if elite_netRev α β Am τm < elite_netRev α β Ae τe then
    Lbar * (elite_netRev α β Ae τe - elite_netRev α β Am τm) +
      φ / θe * (θe * Lbar * τe * taxGrowth_cdF α Ae (taxGrowth_cdKhat α β Ae τe) +
        (1 - θe * Lbar) * τm * taxGrowth_cdF α Am (taxGrowth_cdKhat α β Am τm)) + RN / θe
  else
    φ / θe * ((1 - θm * Lbar) * τe * taxGrowth_cdF α Ae (taxGrowth_cdKhat α β Ae τe) +
      θm * Lbar * τm * taxGrowth_cdF α Am (taxGrowth_cdKhat α β Am τm)) + RN / θe

/-- Acemoglu, (22.29), MS p. 955: `κ(L̄, θ^e, α, φ) = (1 − α)/α · (1 + θ^eL̄/((1 − θ^eL̄)φ))`. -/
noncomputable def equation_22_29 (Lbar θe α φ : ℝ) : ℝ :=
  (1 - α) / α * (1 + θe * Lbar / ((1 - θe * Lbar) * φ))

/-- `τ^COM`: the peak of `taxGrowth_G` with `c = L̄(1 − α)`, `b = φ(1 − θ^eL̄)/θ^e`,
`γ = α/(1 − α)`. -/
noncomputable def elite_tauCOM (α φ θe Lbar : ℝ) : ℝ :=
  taxGrowth_peak (Lbar * (1 - α)) (φ * (1 - θe * Lbar) / θe) (α / (1 - α))

/-- Acemoglu, (22.28), MS p. 955: `τ^COM = κ/(1 + κ)`. -/
theorem elite_tauCOM_eq {α φ θe Lbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hφ : 0 < φ)
    (hθe : 0 < θe) (hL : 0 < Lbar) (he : θe * Lbar < 1) :
    elite_tauCOM α φ θe Lbar = equation_22_29 Lbar θe α φ / (1 + equation_22_29 Lbar θe α φ) := by
  unfold elite_tauCOM taxGrowth_peak equation_22_29
  have h3 : 0 < 1 - θe * Lbar := by linarith
  have h4 : 0 < 1 - α := by linarith
  have h3' : 1 - Lbar * θe ≠ 0 := by rw [mul_comm]; exact h3.ne'
  have hN : Lbar * (1 - α) * (α / (1 - α) + 1) = Lbar := by
    field_simp; ring
  rw [hN]
  have hb : 0 < φ * (1 - θe * Lbar) / θe := by positivity
  have hk : 0 < (1 - α) / α * (1 + θe * Lbar / ((1 - θe * Lbar) * φ)) := by positivity
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  ring

/-- Acemoglu, MS pp. 955–956: `(1 − α)/α < κ`, so `1 − α < τ^COM < 1`. -/
theorem elite_kappa_facts {α φ θe Lbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hφ : 0 < φ)
    (hθe : 0 < θe) (hL : 0 < Lbar) (he : θe * Lbar < 1) :
    (1 - α) / α < equation_22_29 Lbar θe α φ ∧ 1 - α < elite_tauCOM α φ θe Lbar ∧
      elite_tauCOM α φ θe Lbar < 1 := by
  have h3 : 0 < 1 - θe * Lbar := by linarith
  have h4 : 0 < 1 - α := by linarith
  have hq : 0 < θe * Lbar / ((1 - θe * Lbar) * φ) := by positivity
  have hk : (1 - α) / α < equation_22_29 Lbar θe α φ := by
    unfold equation_22_29
    have := mul_lt_mul_of_pos_left (by linarith : (1 : ℝ) < 1 + θe * Lbar / ((1 - θe * Lbar) * φ))
      (div_pos h4 hα0)
    linarith
  have hk0 : 0 < equation_22_29 Lbar θe α φ := lt_trans (div_pos h4 hα0) hk
  refine ⟨hk, ?_, ?_⟩
  · rw [elite_tauCOM_eq hα0 hα1 hφ hθe hL he, lt_div_iff₀ (by linarith)]
    have : 1 - α = α * ((1 - α) / α) := by field_simp
    nlinarith
  · rw [elite_tauCOM_eq hα0 hα1 hφ hθe hL he, div_lt_one (by linarith)]
    linarith

/-- `κ ↦ κ/(1 + κ)` is strictly increasing on `κ > 0`. -/
theorem elite_frac_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) : x / (1 + x) < y / (1 + y) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Acemoglu, MS p. 956: comparative statics of `τ^COM = κ/(1 + κ)`: strictly decreasing in
state capacity `φ`, strictly increasing in the size of the elite `θ^e`, strictly decreasing in
`α`. -/
theorem elite_tauCOM_statics {α α' φ φ' θe θe' Lbar : ℝ} (hα0 : 0 < α) (hαα : α < α')
    (hα1 : α' < 1) (hφ : 0 < φ) (hφφ : φ < φ') (hθe : 0 < θe) (hθθ : θe < θe') (hL : 0 < Lbar)
    (he : θe' * Lbar < 1) :
    equation_22_29 Lbar θe α φ' / (1 + equation_22_29 Lbar θe α φ') <
        equation_22_29 Lbar θe α φ / (1 + equation_22_29 Lbar θe α φ) ∧
      equation_22_29 Lbar θe α φ / (1 + equation_22_29 Lbar θe α φ) <
        equation_22_29 Lbar θe' α φ / (1 + equation_22_29 Lbar θe' α φ) ∧
      equation_22_29 Lbar θe α' φ / (1 + equation_22_29 Lbar θe α' φ) <
        equation_22_29 Lbar θe α φ / (1 + equation_22_29 Lbar θe α φ) := by
  have he0 : θe * Lbar < θe' * Lbar := mul_lt_mul_of_pos_right hθθ hL
  have h3 : 0 < 1 - θe * Lbar := by linarith
  have h3' : 0 < 1 - θe' * Lbar := by linarith
  have hφ' : 0 < φ' := by linarith
  have pos : ∀ a f t, 0 < a → a < 1 → 0 < f → 0 < t → t * Lbar < 1 →
      0 < equation_22_29 Lbar t a f := by
    intro a f t ha ha1 hf ht htl
    unfold equation_22_29
    have : 0 < 1 - t * Lbar := by linarith
    have : 0 < 1 - a := by linarith
    positivity
  refine ⟨elite_frac_lt (pos _ _ _ hα0 (by linarith) hφ' hθe (by linarith)) ?_,
    elite_frac_lt (pos _ _ _ hα0 (by linarith) hφ hθe (by linarith)) ?_,
    elite_frac_lt (pos _ _ _ (by linarith) hα1 hφ hθe (by linarith)) ?_⟩
  · unfold equation_22_29
    apply mul_lt_mul_of_pos_left _ (div_pos (by linarith) hα0)
    apply add_lt_add_right
    apply div_lt_div_of_pos_left (by positivity) (by positivity)
    exact mul_lt_mul_of_pos_left hφφ h3
  · unfold equation_22_29
    apply mul_lt_mul_of_pos_left _ (div_pos (by linarith) hα0)
    apply add_lt_add_right
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right he0 hφ]
  · unfold equation_22_29
    apply mul_lt_mul_of_pos_right _ (by positivity)
    rw [div_lt_div_iff₀ (by linarith) hα0]
    nlinarith

/-- Acemoglu, MS p. 956: natural-resource rents `R^N` shift the elite's payoff by the constant
`R^N/θ^e`, so they do not affect the optimal taxes. -/
theorem elite_RN_irrelevant (α β φ θe θm Lbar Ae Am RN τe τm : ℝ) :
    elite_payoffCOM α β φ θe θm Lbar Ae Am RN τe τm =
      elite_payoffCOM α β φ θe θm Lbar Ae Am 0 τe τm + RN / θe := by
  unfold elite_payoffCOM
  split_ifs <;> ring

/-- Acemoglu, Proposition 22.6 and Exercise 22.6, MS p. 955 (corrected). Suppose Condition
22.1, `θ^eL̄ < 1`, `θ^mL̄ < 1`, `0 < φ`, (22.27) `A^e ≥ φα^{α/(1−α)}A^mθ^m/θ^e`, and
`τ̄ ≥ τ^COM`. With `τ^e = 0`, the elite's per-period payoff on `[0, τ̄]` has the unique maximiser
`τ^m = τ^COM = κ/(1 + κ)` (`elite_tauCOM_eq`), and at `τ^COM` the middle class's net revenue
is below the elite's (the case the book assumes). -/
theorem proposition_22_6 {α β φ θe θm Lbar Ae Am RN τbar τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hφ : 0 < φ) (hθe : 0 < θe) (hθm : 0 < θm) (hL : 0 < Lbar)
    (he : θe * Lbar < 1) (hC : 1 < (θe + θm) * Lbar) (hAe : 0 < Ae) (hAm : 0 < Am)
    (h27 : φ * α ^ (α / (1 - α)) * Am * θm / θe ≤ Ae)
    (hτbar : elite_tauCOM α φ θe Lbar ≤ τbar) (hτbar1 : τbar ≤ 1) (hτ : τ ∈ Icc 0 τbar)
    (hne : τ ≠ elite_tauCOM α φ θe Lbar) :
    elite_tauCOM α φ θe Lbar ∈ Icc 0 τbar ∧
    elite_netRev α β Am (elite_tauCOM α φ θe Lbar) < elite_netRev α β Ae 0 ∧
    elite_payoffCOM α β φ θe θm Lbar Ae Am RN 0 τ <
      elite_payoffCOM α β φ θe θm Lbar Ae Am RN 0 (elite_tauCOM α φ θe Lbar) := by
  set γ := α / (1 - α) with hγdef
  set c := Lbar * (1 - α) with hcdef
  set b := φ * (1 - θe * Lbar) / θe with hbdef
  set tc := elite_tauCOM α φ θe Lbar
  have h4 : 0 < 1 - α := by linarith
  have h3 : 0 < 1 - θe * Lbar := by linarith
  have hγ : 0 < γ := div_pos hα0 h4
  have hc : 0 ≤ c := by positivity
  have hb : 0 < b := by positivity
  have hp := taxGrowth_peak_mem hc hb hγ
  have htc : tc = taxGrowth_peak c b γ := rfl
  rw [← htc] at hp
  set u := β ^ γ / α
  have hu : 0 < u := by positivity
  -- closed forms
  have hN : ∀ A τ, 0 < A → τ ≤ 1 → elite_netRev α β A τ = u * ((1 - α) * (1 - τ) ^ (γ + 1) * A) :=
    fun A τ hA hτ => elite_netRev_eq' hα0 hα1 hβ hA hτ
  have hY : ∀ A τ, 0 < A → τ ≤ 1 →
      taxGrowth_cdF α A (taxGrowth_cdKhat α β A τ) = u * ((1 - τ) ^ γ * A) :=
    fun A τ hA hτ => elite_output_eq hβ hA hτ
  set R2 : ℝ → ℝ := fun τ => u * (Lbar * (1 - α) * Ae + Am * taxGrowth_G c b γ τ) + RN / θe
  set R1 : ℝ → ℝ := fun τ => u * (φ * θm * Lbar / θe * Am * (τ * (1 - τ) ^ γ)) + RN / θe
  have hpay : ∀ τ, τ ≤ 1 → elite_payoffCOM α β φ θe θm Lbar Ae Am RN 0 τ =
      if (1 - τ) ^ (γ + 1) * Am < Ae then R2 τ else R1 τ := by
    intro τ hτ
    unfold elite_payoffCOM
    rw [hN Am τ hAm hτ, hN Ae 0 hAe zero_le_one, hY Am τ hAm hτ]
    simp only [sub_zero, Real.one_rpow, mul_one, mul_zero, zero_mul, zero_add]
    have hiff : u * ((1 - α) * (1 - τ) ^ (γ + 1) * Am) < u * ((1 - α) * Ae) ↔
        (1 - τ) ^ (γ + 1) * Am < Ae := by
      rw [mul_lt_mul_iff_right₀ hu, mul_assoc, mul_lt_mul_iff_right₀ h4]
    by_cases h : (1 - τ) ^ (γ + 1) * Am < Ae
    · simp only [hiff.2 h, h, ↓reduceIte]
      simp only [R2, taxGrowth_G]
      rw [hcdef, hbdef]
      field_simp
      ring
    · have h' : ¬ u * ((1 - α) * (1 - τ) ^ (γ + 1) * Am) < u * ((1 - α) * Ae) :=
        fun h' => h (hiff.1 h')
      simp only [h', h, ↓reduceIte]
      simp only [R1]
      field_simp
  -- bound on the (22.26) branch
  have hlafmax : ∀ τ ∈ Icc (0 : ℝ) 1, τ * (1 - τ) ^ γ ≤ (1 - α) * α ^ γ := by
    intro τ hτ
    have hm : min (1 - α) 1 = 1 - α := min_eq_left (by linarith)
    by_cases h : τ = 1 - α
    · rw [h, show 1 - (1 - α) = α by ring]
    · have := taxGrowth_laffer_lt hα0 hα1 zero_le_one le_rfl hτ (by rw [hm]; exact h)
      rw [hm, show 1 - (1 - α) = α by ring] at this
      exact this.le
  have hR1 : ∀ τ ∈ Icc (0 : ℝ) 1, R1 τ ≤ u * (Lbar * (1 - α) * Ae) + RN / θe := by
    intro τ hτ
    simp only [R1]
    have h1 := hlafmax τ hτ
    have hk : 0 ≤ φ * θm * Lbar / θe * Am := by positivity
    have h2 : φ * θm * Lbar / θe * Am * (τ * (1 - τ) ^ γ) ≤
        φ * θm * Lbar / θe * Am * ((1 - α) * α ^ γ) := mul_le_mul_of_nonneg_left h1 hk
    have h3' : φ * θm * Lbar / θe * Am * ((1 - α) * α ^ γ) ≤ Lbar * (1 - α) * Ae := by
      have : φ * θm * Lbar / θe * Am * ((1 - α) * α ^ γ) =
          Lbar * (1 - α) * (φ * α ^ γ * Am * θm / θe) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left h27 (by positivity)
    nlinarith
  -- R2 ≤ R1 off the main branch
  have hR21 : ∀ τ ∈ Icc (0 : ℝ) 1, ¬ (1 - τ) ^ (γ + 1) * Am < Ae → R2 τ ≤ R1 τ := by
    intro τ hτ h
    push Not at h
    simp only [R1, R2, taxGrowth_G]
    have hh : 0 ≤ τ * (1 - τ) ^ γ := mul_nonneg hτ.1 (Real.rpow_nonneg (by linarith [hτ.2]) _)
    have hk : (1 - θe * Lbar) - θm * Lbar < 0 := by nlinarith
    have : Lbar * (1 - α) * Ae + Am * (-c * (1 - τ) ^ (γ + 1) + b * τ * (1 - τ) ^ γ) -
        φ * θm * Lbar / θe * Am * (τ * (1 - τ) ^ γ) =
        Lbar * (1 - α) * (Ae - (1 - τ) ^ (γ + 1) * Am) +
          φ / θe * Am * (τ * (1 - τ) ^ γ) * ((1 - θe * Lbar) - θm * Lbar) := by
      simp only [c, b]; field_simp; ring
    have h5 : Lbar * (1 - α) * (Ae - (1 - τ) ^ (γ + 1) * Am) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have h6 : φ / θe * Am * (τ * (1 - τ) ^ γ) * ((1 - θe * Lbar) - θm * Lbar) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hk.le
    nlinarith
  -- G(τ^COM) > G(1) = 0
  have hG1 : taxGrowth_G c b γ 1 = 0 := by
    simp [taxGrowth_G, Real.zero_rpow hγ.ne', Real.zero_rpow (by linarith : γ + 1 ≠ 0)]
  have hGtc : 0 < taxGrowth_G c b γ tc := by
    have := taxGrowth_G_lt_min hc hb hγ zero_le_one le_rfl (τ := 1) ⟨zero_le_one, le_rfl⟩
      (by rw [← htc, min_eq_left hp.2.le]; exact hp.2.ne')
    rw [← htc, min_eq_left hp.2.le, hG1] at this
    exact this
  have hR2tc : u * (Lbar * (1 - α) * Ae) + RN / θe < R2 tc := by
    simp only [R2]
    nlinarith [mul_pos hu (mul_pos hAm hGtc)]
  have htc1 : tc ≤ 1 := hp.2.le
  have htcI : tc ∈ Icc (0 : ℝ) 1 := ⟨hp.1.le, htc1⟩
  -- τ^COM lies on the main branch
  have hbranch : (1 - tc) ^ (γ + 1) * Am < Ae := by
    by_contra h
    have := hR21 tc htcI h
    have := hR1 tc htcI
    linarith
  refine ⟨⟨hp.1.le, hτbar⟩, ?_, ?_⟩
  · rw [hN Am tc hAm htc1, hN Ae 0 hAe zero_le_one]
    simp only [sub_zero, Real.one_rpow, mul_one]
    rw [mul_lt_mul_iff_right₀ hu, mul_assoc, mul_lt_mul_iff_right₀ h4]
    exact hbranch
  · have hτ1 : τ ≤ 1 := hτ.2.trans hτbar1
    rw [hpay τ hτ1, hpay tc htc1]
    simp only [hbranch, ↓reduceIte]
    split_ifs with h
    · simp only [R2]
      have := taxGrowth_G_lt_min hc hb hγ zero_le_one le_rfl (τ := τ) ⟨hτ.1, hτ1⟩
        (by rw [← htc, min_eq_left hp.2.le]; exact hne)
      rw [← htc, min_eq_left hp.2.le] at this
      nlinarith [mul_lt_mul_of_pos_left this (mul_pos hu hAm)]
    · have := hR1 τ ⟨hτ.1, hτ1⟩
      linarith


/-- Closed form at `α = β = 1/2`: `π(τ) = (1 − τ)²A/2`. -/
theorem elite_half_netRev {A τ : ℝ} (hA : 0 < A) (hτ : τ ≤ 1) :
    elite_netRev (1 / 2) (1 / 2) A τ = (1 - τ) ^ 2 * A / 2 := by
  rw [elite_netRev_eq' (by norm_num) (by norm_num) (by norm_num) hA hτ]
  have e : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
  rw [e, Real.rpow_one, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]
  ring

/-- Closed form at `α = β = 1/2`: `f(k̂(τ)) = (1 − τ)A`. -/
theorem elite_half_output {A τ : ℝ} (hA : 0 < A) (hτ : τ ≤ 1) :
    taxGrowth_cdF (1 / 2) A (taxGrowth_cdKhat (1 / 2) (1 / 2) A τ) = (1 - τ) * A := by
  rw [elite_output_eq (by norm_num) hA hτ]
  have e : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
  rw [e, Real.rpow_one, Real.rpow_one]
  ring

/-- Acemoglu, Proposition 22.6, MS p. 955, as printed (`τ̄ = 1`): the elite's best policy is
`τ^e = 0`, `τ^m = τ^COM`. False when the elite may also tax themselves: with `α = β = 1/2`,
`φ = 1`, `θ^e = 4/5`, `θ^m = 3/10`, `L̄ = 1`, `A^e = 1/5`, `A^m = 1` (Condition 22.1 and (22.27)
hold, `τ^COM = 5/6`), the pair `τ^e = τ^m = 1/2` gives `11/80 > 29/240`. Taxing their own
output lowers the elite's net revenue below the middle class's, so the wage falls to `π^e` and
the elite collect revenue from both sectors. -/
theorem proposition_22_6_printed_false :
    ¬ ∀ α β φ θe θm Lbar Ae Am RN : ℝ, 0 < α → α < 1 → 0 < β → β < 1 → 0 < φ → φ ≤ 1 →
      0 < θe → 0 < θm → 0 < Lbar → θe * Lbar < 1 → θm * Lbar < 1 → 1 < (θe + θm) * Lbar →
      0 < Ae → 0 < Am → φ * α ^ (α / (1 - α)) * Am * θm / θe ≤ Ae →
      ∀ τe ∈ Icc (0 : ℝ) 1, ∀ τm ∈ Icc (0 : ℝ) 1,
        elite_payoffCOM α β φ θe θm Lbar Ae Am RN τe τm ≤
          elite_payoffCOM α β φ θe θm Lbar Ae Am RN 0 (elite_tauCOM α φ θe Lbar) := by
  intro h
  have e : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
  have h1 := h (1 / 2) (1 / 2) 1 (4 / 5) (3 / 10) 1 (1 / 5) 1 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [e, Real.rpow_one]; norm_num) (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 2)
    ⟨by norm_num, by norm_num⟩
  have htc : elite_tauCOM (1 / 2) 1 (4 / 5) 1 = 5 / 6 := by
    unfold elite_tauCOM taxGrowth_peak; rw [e]; norm_num
  rw [htc] at h1
  unfold elite_payoffCOM at h1
  simp (disch := norm_num) only [elite_half_netRev, elite_half_output] at h1
  norm_num at h1

/-- Acemoglu, Proposition 22.6, MS p. 955, as printed with a binding cap (`τ̄ < τ^COM`): even
with `τ^e = 0`, `τ^m = min(τ^COM, τ̄)` need not be optimal. With `α = β = 1/2`, `φ = 1/16`,
`θ^e = 1/2`, `θ^m = 3/4`, `L̄ = 1`, `A^e = 1/16`, `A^m = 1`, `τ̄ = 7/10` (`τ^COM = 17/18`), the
cap `7/10` keeps the middle class more productive than the elite, and `τ^m = 1/2` does
strictly better (`3/128 > 189/9600`). -/
theorem proposition_22_6_printed_false_cap :
    ¬ ∀ α β φ θe θm Lbar Ae Am RN τbar : ℝ, 0 < α → α < 1 → 0 < β → β < 1 → 0 < φ → φ ≤ 1 →
      0 < θe → 0 < θm → 0 < Lbar → θe * Lbar < 1 → θm * Lbar < 1 → 1 < (θe + θm) * Lbar →
      0 < Ae → 0 < Am → φ * α ^ (α / (1 - α)) * Am * θm / θe ≤ Ae → 0 < τbar → τbar ≤ 1 →
      ∀ τm ∈ Icc (0 : ℝ) τbar,
        elite_payoffCOM α β φ θe θm Lbar Ae Am RN 0 τm ≤
          elite_payoffCOM α β φ θe θm Lbar Ae Am RN 0 (min (elite_tauCOM α φ θe Lbar) τbar) := by
  intro h
  have e : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
  have h1 := h (1 / 2) (1 / 2) (1 / 16) (1 / 2) (3 / 4) 1 (1 / 16) 1 0 (7 / 10) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [e, Real.rpow_one]; norm_num) (by norm_num) (by norm_num) (1 / 2)
    ⟨by norm_num, by norm_num⟩
  have htc : elite_tauCOM (1 / 2) (1 / 16) (1 / 2) 1 = 17 / 18 := by
    unfold elite_tauCOM taxGrowth_peak; rw [e]; norm_num
  rw [htc, min_eq_right (by norm_num)] at h1
  unfold elite_payoffCOM at h1
  simp (disch := norm_num) only [elite_half_netRev, elite_half_output] at h1
  norm_num at h1

end Competition

end Acemoglu.PoliticalEconomy
