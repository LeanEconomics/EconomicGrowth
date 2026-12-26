/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib
import AcemogluNeoclassicalGrowth.Detrending

/-! # The big push (Acemoglu, §21.5, MS pp. 886–894; Exercise 21.8)

Murphy–Shleifer–Vishny two-period economy: CES final good, designated producers with a
competitive fringe, an investment `F` raising date-2 labour productivity to `α > 1`.

* (21.44) `R̂ = β⁻¹` from the Euler equation (21.45) with flat consumption: `equation_21_44`.
* (21.46) iso-elastic demand from the final-good first-order condition: `equation_21_46`.
* Unconstrained monopoly price `ε/(ε−1) · w/α`: `bigPush_markup_hasDerivAt`,
  `bigPush_markup_strictMonoOn`, `bigPush_markup_strictAntiOn`, `section_21_5_monopoly_price`.
* (21.47) ⇒ limit price `p* = w(2)`: `equation_21_47_limit_price`,
  `equation_21_47_limit_price_unique`; profit per unit and (21.48): `equation_21_48`.
* `w(2) = 1`: `section_21_5_wage_one` (income accounting holds at `w = 1`),
  `section_21_5_wage_one_of_demand` (demand plus market clearing force `w = 1`);
  the accounting identity alone has a second root: `section_21_5_income_accounting_second_root`.
* (21.49) `R̃ = β⁻¹(αL/(L−F))^θ`: `equation_21_49`; `R̃ > R̂` needs `θ > 0`:
  `equation_21_49_gt`, `equation_21_49_theta_zero`.
* Profits `π^N(2)`, `π^I(2)` and gains `Δπ^N`, `Δπ^I`: `section_21_5_profit_N`,
  `section_21_5_profit_I`, `section_21_5_delta_pi_N`, `section_21_5_delta_pi_I`.
* (21.50) ⇔ (21.51): `equation_21_51`; linear utility case: `section_21_5_theta_zero`;
  instances: `equation_21_51_instance_linear`, `equation_21_51_instance`.
* Exercise 21.8 (Pareto dominance of the investment equilibrium): `exercise_21_8`,
  via the CRRA tangent inequality `bigPush_utility_tangent` (reusing
  `Acemoglu.NeoclassicalGrowth.detrend_crra_tangent`); instance `exercise_21_8_instance`.
-/

namespace Acemoglu.DevelopmentTraps

open Set Filter Topology

section BigPush

/-- Acemoglu, (21.44)–(21.45), MS p. 889: with `C(1) = C(2) = L` the Euler equation
`C(1)^{−θ} = Rβ C(2)^{−θ}` holds iff `R = R̂ = β⁻¹`. -/
theorem equation_21_44 {θ β L R : ℝ} (hβ : 0 < β) (hL : 0 < L) :
    L ^ (-θ) = R * β * L ^ (-θ) ↔ R = β⁻¹ := by
  have hp : 0 < L ^ (-θ) := Real.rpow_pos_of_pos hL _
  constructor
  · intro h
    have h1 : R * β = 1 := by
      have := h.symm
      rw [mul_comm (R * β)] at this
      have h2 := mul_left_cancel₀ hp.ne' (this.trans (mul_one _).symm)
      exact h2
    field_simp
    linarith
  · rintro rfl
    field_simp

/-- Acemoglu, (21.46), MS p. 889: the final-good first-order condition
`y^{−1/ε} Y^{1/ε} = p` is equivalent to the iso-elastic demand `y = p^{−ε} Y`. -/
theorem equation_21_46 {ε y Y p : ℝ} (hε : 0 < ε) (hy : 0 < y) (hY : 0 < Y) (hp : 0 < p) :
    y ^ (-(1 / ε)) * Y ^ (1 / ε) = p ↔ y = p ^ (-ε) * Y := by
  have hε' : ε ≠ 0 := hε.ne'
  have key : y ^ (-(1 / ε)) * Y ^ (1 / ε) = (Y / y) ^ ε⁻¹ := by
    rw [Real.div_rpow hY.le hy.le, Real.rpow_neg hy.le, one_div]
    ring
  rw [key]
  constructor
  · intro h
    have h2 : Y / y = p ^ ε := by
      rw [← h, Real.rpow_inv_rpow (div_pos hY hy).le hε']
    rw [Real.rpow_neg hp.le, ← h2]
    field_simp
  · intro h
    have h2 : Y / y = p ^ ε := by
      rw [h, Real.rpow_neg hp.le]
      have : 0 < p ^ ε := Real.rpow_pos_of_pos hp ε
      field_simp
    rw [h2, Real.rpow_rpow_inv hp.le hε']

/-- Derivative of the markup profit `q ↦ (q − c) q^{−ε}` (demand `q^{−ε}` per unit of `Y`). -/
theorem bigPush_markup_hasDerivAt {c ε p : ℝ} (hp : 0 < p) :
    HasDerivAt (fun q : ℝ => (q - c) * q ^ (-ε))
      (p ^ (-ε) * (ε * c - (ε - 1) * p) / p) p := by
  have h1 : HasDerivAt (fun q : ℝ => (q - c) * q ^ (-ε))
      (1 * p ^ (-ε) + (p - c) * (-ε * p ^ (-ε - 1))) p :=
    ((hasDerivAt_id p).sub_const c).mul (Real.hasDerivAt_rpow_const (Or.inl hp.ne'))
  convert h1 using 1
  rw [Real.rpow_sub_one hp.ne']
  field_simp
  ring

/-- The markup profit is strictly increasing up to the monopoly price `εc/(ε − 1)`. -/
theorem bigPush_markup_strictMonoOn {c ε : ℝ} (hε : 1 < ε) :
    StrictMonoOn (fun q : ℝ => (q - c) * q ^ (-ε)) (Ioc 0 (ε * c / (ε - 1))) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
  · intro x hx
    exact (bigPush_markup_hasDerivAt (c := c) (ε := ε) hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(bigPush_markup_hasDerivAt hx.1).deriv]
    have h1 : 0 < ε - 1 := by linarith
    have hx2 : x * (ε - 1) < ε * c := (lt_div_iff₀ h1).mp hx.2
    have := Real.rpow_pos_of_pos hx.1 (-ε)
    apply div_pos _ hx.1
    apply mul_pos this
    nlinarith

/-- The markup profit is strictly decreasing above the monopoly price `εc/(ε − 1)`. -/
theorem bigPush_markup_strictAntiOn {c ε : ℝ} (hc : 0 < c) (hε : 1 < ε) :
    StrictAntiOn (fun q : ℝ => (q - c) * q ^ (-ε)) (Ici (ε * c / (ε - 1))) := by
  have h1 : 0 < ε - 1 := by linarith
  have hpm : 0 < ε * c / (ε - 1) := div_pos (mul_pos (by linarith) hc) h1
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · intro x hx
    exact (bigPush_markup_hasDerivAt (c := c) (ε := ε)
      (hpm.trans_le hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := hpm.trans hx
    rw [(bigPush_markup_hasDerivAt hx0).deriv]
    have hx2 : ε * c < x * (ε - 1) := (div_lt_iff₀ h1).mp hx
    have := Real.rpow_pos_of_pos hx0 (-ε)
    apply div_neg_of_neg_of_pos _ hx0
    apply mul_neg_of_pos_of_neg this
    nlinarith

/-- Acemoglu, §21.5, MS p. 890: with demand `p^{−ε}Y` and marginal cost `w/α`, profit
`(p − w/α) p^{−ε} Y` is maximised at the monopoly price `p = ε/(ε−1) · w/α`. -/
theorem section_21_5_monopoly_price {ε w α Y p : ℝ} (hε : 1 < ε) (hw : 0 < w) (hα : 0 < α)
    (hY : 0 < Y) (hp : 0 < p) :
    (p - w / α) * p ^ (-ε) * Y ≤
      (ε / (ε - 1) * (w / α) - w / α) * (ε / (ε - 1) * (w / α)) ^ (-ε) * Y := by
  have hc : 0 < w / α := div_pos hw hα
  have h1 : 0 < ε - 1 := by linarith
  have heq : ε / (ε - 1) * (w / α) = ε * (w / α) / (ε - 1) := by ring
  rw [heq]
  apply mul_le_mul_of_nonneg_right _ hY.le
  have hpm : 0 < ε * (w / α) / (ε - 1) := div_pos (mul_pos (by linarith) hc) h1
  rcases le_total p (ε * (w / α) / (ε - 1)) with h | h
  · exact (bigPush_markup_strictMonoOn (c := w / α) hε).monotoneOn ⟨hp, h⟩
      ⟨hpm, le_rfl⟩ h
  · exact (bigPush_markup_strictAntiOn hc hε).antitoneOn (mem_Ici.mpr le_rfl) h h

/-- Acemoglu, (21.47) and the limit price, MS p. 890: if `ε/((ε−1)α) > 1` the monopoly price
exceeds the fringe's cost `w`; with the fringe taking the market at any price above `w`
(profit `0` there), the designated producer's profit is maximised at the limit price `p* = w`,
where it is strictly positive. -/
theorem equation_21_47_limit_price {ε w α Y : ℝ} (hε : 1 < ε) (hw : 0 < w) (hα : 1 < α)
    (hY : 0 < Y) (h47 : 1 < ε / (ε - 1) * (1 / α)) (p : ℝ) :
    (if 0 < p ∧ p ≤ w then (p - w / α) * p ^ (-ε) * Y else 0) ≤
      (w - w / α) * w ^ (-ε) * Y ∧ 0 < (w - w / α) * w ^ (-ε) * Y := by
  have h1 : 0 < ε - 1 := by linarith
  have hα0 : 0 < α := by linarith
  have hpm : w ≤ ε * (w / α) / (ε - 1) := by
    have : ε * (w / α) / (ε - 1) = w * (ε / (ε - 1) * (1 / α)) := by field_simp
    rw [this]; nlinarith
  have hlt : w / α < w := by rw [div_lt_iff₀ hα0]; nlinarith
  have hpos : 0 < (w - w / α) * w ^ (-ε) * Y :=
    mul_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hw _)) hY
  refine ⟨?_, hpos⟩
  split_ifs with hp
  · apply mul_le_mul_of_nonneg_right _ hY.le
    exact (bigPush_markup_strictMonoOn (c := w / α) hε).monotoneOn
      ⟨hp.1, hp.2.trans hpm⟩ ⟨hw, hpm⟩ hp.2
  · exact hpos.le

/-- Acemoglu, limit price, MS pp. 890–891: under (21.47) any price strictly below `w` earns
strictly less than the limit price `w` (for `Y > 0`). -/
theorem equation_21_47_limit_price_unique {ε w α Y p : ℝ} (hε : 1 < ε) (hw : 0 < w)
    (hα : 0 < α) (hY : 0 < Y) (h47 : 1 < ε / (ε - 1) * (1 / α)) (hp : 0 < p) (hpw : p < w) :
    (p - w / α) * p ^ (-ε) * Y < (w - w / α) * w ^ (-ε) * Y := by
  have h1 : 0 < ε - 1 := by linarith
  have hpm : w ≤ ε * (w / α) / (ε - 1) := by
    have : ε * (w / α) / (ε - 1) = w * (ε / (ε - 1) * (1 / α)) := by field_simp
    rw [this]; nlinarith
  apply mul_lt_mul_of_pos_right _ hY
  exact (bigPush_markup_strictMonoOn (c := w / α) hε) ⟨hp, hpw.le.trans hpm⟩ ⟨hw, hpm⟩ hpw

/-- Acemoglu, per-unit profit and (21.48), MS p. 891: at the limit price `p = w` the margin is
`w − w/α = ((α−1)/α) w` and profit is `((α−1)/α) w^{1−ε} Y`. -/
theorem equation_21_48 {ε w α Y : ℝ} (hw : 0 < w) (hα : 0 < α) :
    w - w / α = (α - 1) / α * w ∧
      (w - w / α) * (w ^ (-ε) * Y) = (α - 1) / α * w ^ (1 - ε) * Y := by
  refine ⟨by field_simp, ?_⟩
  have : w ^ (1 - ε) = w * w ^ (-ε) := by
    rw [sub_eq_add_neg, Real.rpow_add hw, Real.rpow_one]
  rw [this]
  field_simp

/-- Acemoglu, §21.5, MS p. 891: the income-accounting identity
`((α−1)/α) w^{1−ε} αL + wL = αL` holds at `w(2) = 1`. -/
theorem section_21_5_wage_one {ε α L : ℝ} (hα : 0 < α) :
    (α - 1) / α * (1 : ℝ) ^ (1 - ε) * (α * L) + 1 * L = α * L := by
  rw [Real.one_rpow]
  field_simp
  ring

/-- Acemoglu, §21.5, MS p. 891: demand (21.46) at the common price `w` together with
`y = Y = αL` forces `w(2) = 1`. -/
theorem section_21_5_wage_one_of_demand {ε w α L : ℝ} (hε : 0 < ε) (hw : 0 < w) (hα : 0 < α)
    (hL : 0 < L) (hd : α * L = w ^ (-ε) * (α * L)) : w = 1 := by
  have hpos : 0 < α * L := mul_pos hα hL
  have h1 : w ^ (-ε) = 1 := by
    have := hd.symm
    nlinarith [this]
  rw [Real.rpow_neg hw.le, inv_eq_one] at h1
  have h2 : w ^ ε = (1 : ℝ) ^ ε := by rw [h1, Real.one_rpow]
  exact (Real.rpow_left_inj hw.le zero_le_one hε.ne').mp h2

/-- Acemoglu, §21.5, MS p. 891 (remark): the income-accounting identity alone does not pin down
the wage: with `α = 3/2`, `ε = 2`, `L = 1` it also holds at `w = 1/2`. The wage `w(2) = 1` comes
from demand and market clearing (`section_21_5_wage_one_of_demand`). -/
theorem section_21_5_income_accounting_second_root :
    ((3 / 2 : ℝ) - 1) / (3 / 2) * (1 / 2 : ℝ) ^ (1 - (2 : ℝ)) * (3 / 2 * 1) + 1 / 2 * 1 =
      3 / 2 * 1 ∧ 1 < (2 : ℝ) / (2 - 1) * (1 / (3 / 2)) := by
  refine ⟨?_, by norm_num⟩
  rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
  norm_num

/-- Acemoglu, (21.49), MS p. 891: with `C(1) = L − F`, `C(2) = αL`, the Euler equation holds iff
`R = R̃ = β⁻¹ (αL/(L − F))^θ`. -/
theorem equation_21_49 {θ β α L F R : ℝ} (hβ : 0 < β) (hα : 0 < α) (hL : 0 < L)
    (hF : F < L) :
    (L - F) ^ (-θ) = R * β * (α * L) ^ (-θ) ↔ R = β⁻¹ * (α * L / (L - F)) ^ θ := by
  have hLF : 0 < L - F := by linarith
  have hαL : 0 < α * L := mul_pos hα hL
  have e1 : (α * L / (L - F)) ^ θ = (α * L) ^ θ * (L - F) ^ (-θ) := by
    rw [Real.div_rpow hαL.le hLF.le, Real.rpow_neg hLF.le]; ring
  have e2 : (α * L) ^ (-θ) * (α * L) ^ θ = 1 := by
    rw [← Real.rpow_add hαL]; simp
  have hp : 0 < (α * L) ^ θ := Real.rpow_pos_of_pos hαL θ
  rw [e1]
  constructor
  · intro h
    rw [h]
    calc R = R * (β⁻¹ * β) * ((α * L) ^ (-θ) * (α * L) ^ θ) := by
          rw [e2, inv_mul_cancel₀ hβ.ne']; ring
      _ = _ := by ring
  · rintro rfl
    calc (L - F) ^ (-θ) = (L - F) ^ (-θ) * (β⁻¹ * β) * ((α * L) ^ (-θ) * (α * L) ^ θ) := by
          rw [e2, inv_mul_cancel₀ hβ.ne']; ring
      _ = _ := by ring

/-- Acemoglu, (21.49), MS p. 891: `R̃ > R̂` when `θ > 0` (as `αL > L − F`). -/
theorem equation_21_49_gt {θ β α L F : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (hα : 1 < α) (hL : 0 < L)
    (hF0 : 0 < F) (hF : F < L) : β⁻¹ < β⁻¹ * (α * L / (L - F)) ^ θ := by
  have hLF : 0 < L - F := by linarith
  have h1 : 1 < α * L / (L - F) := by rw [one_lt_div hLF]; nlinarith
  have := Real.one_lt_rpow h1 hθ
  have hb := inv_pos.mpr hβ
  nlinarith

/-- Acemoglu, (21.49), MS p. 891 (remark): `R̃ > R̂` needs `θ > 0`: with linear utility
(`θ = 0`, used by the text on p. 892) `R̃ = R̂`. -/
theorem equation_21_49_theta_zero {β α L F : ℝ} :
    β⁻¹ * (α * L / (L - F)) ^ (0 : ℝ) = β⁻¹ := by
  rw [Real.rpow_zero, mul_one]

/-- Acemoglu, `π^N(2)`, MS p. 892: by (21.48) with `w(2) = 1` and `Y(2) = L`,
`π^N(2) = ((α−1)/α) L`. -/
theorem section_21_5_profit_N {ε α L : ℝ} :
    (α - 1) / α * (1 : ℝ) ^ (1 - ε) * L = (α - 1) / α * L := by
  rw [Real.one_rpow, mul_one]

/-- Acemoglu, `π^I(2)`, MS p. 892: by (21.48) with `w(2) = 1` and `Y(2) = αL`,
`π^I(2) = (α − 1) L`. -/
theorem section_21_5_profit_I {ε α L : ℝ} (hα : 0 < α) :
    (α - 1) / α * (1 : ℝ) ^ (1 - ε) * (α * L) = (α - 1) * L := by
  rw [Real.one_rpow]; field_simp

/-- Acemoglu, `Δπ^N`, MS p. 892: discounting `π^N(2)` at `R̂ = β⁻¹`. -/
theorem section_21_5_delta_pi_N {β α L F : ℝ} :
    -F + 1 / β⁻¹ * ((α - 1) / α * L) = -F + β * ((α - 1) / α) * L := by
  rw [one_div, inv_inv]; ring

/-- Acemoglu, `Δπ^I`, MS p. 892: discounting `π^I(2)` at `R̃ = β⁻¹(αL/(L−F))^θ`. -/
theorem section_21_5_delta_pi_I {θ β α L F : ℝ} (hα : 0 < α) (hL : 0 < L)
    (hF : F < L) :
    -F + 1 / (β⁻¹ * (α * L / (L - F)) ^ θ) * ((α - 1) * L) =
      -F + β * (α * L / (L - F)) ^ (-θ) * (α - 1) * L := by
  have hLF : 0 < L - F := by linarith
  have hx : 0 < α * L / (L - F) := div_pos (mul_pos hα hL) hLF
  rw [Real.rpow_neg hx.le]
  have := Real.rpow_pos_of_pos hx θ
  field_simp

/-- Acemoglu, (21.50)–(21.51), MS p. 892: both symmetric equilibria exist
(`Δπ^N < 0 < Δπ^I`) iff `β(αL/(L−F))^{−θ}(α−1)L > F > β((α−1)/α)L`. -/
theorem equation_21_51 {θ β α L F : ℝ} :
    (-F + β * ((α - 1) / α) * L < 0 ∧ 0 < -F + β * (α * L / (L - F)) ^ (-θ) * (α - 1) * L) ↔
      (F < β * (α * L / (L - F)) ^ (-θ) * (α - 1) * L ∧ β * ((α - 1) / α) * L < F) := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- Acemoglu, §21.5, MS p. 892: with linear utility (`θ = 0`) `Δπ^I > Δπ^N` (for `α > 1`). -/
theorem section_21_5_theta_zero {β α L F : ℝ} (hβ : 0 < β) (hα : 1 < α) (hL : 0 < L) :
    -F + β * ((α - 1) / α) * L < -F + β * (α * L / (L - F)) ^ (-(0 : ℝ)) * (α - 1) * L := by
  rw [neg_zero, Real.rpow_zero, mul_one]
  have h1 : (α - 1) / α < α - 1 := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  have := mul_lt_mul_of_pos_left h1 hβ
  nlinarith

/-- Non-vacuity of (21.51) with linear utility: `θ = 0`, `β = 1`, `α = 2`, `L = 1`, `F = 3/4`. -/
theorem equation_21_51_instance_linear :
    (3 / 4 : ℝ) < 1 * (2 * 1 / (1 - 3 / 4)) ^ (-(0 : ℝ)) * (2 - 1) * 1 ∧
      1 * ((2 - 1) / 2) * 1 < (3 / 4 : ℝ) := by
  rw [neg_zero, Real.rpow_zero]; norm_num

/-- Non-vacuity of (21.51) with curvature: `θ = 1/2`, `β = 1/2`, `α = 4`, `L = 1`, `F = 2/5`. -/
theorem equation_21_51_instance :
    (2 / 5 : ℝ) < 1 / 2 * (4 * 1 / (1 - 2 / 5)) ^ (-(1 / 2 : ℝ)) * (4 - 1) * 1 ∧
      1 / 2 * ((4 - 1) / 4) * 1 < (2 / 5 : ℝ) := by
  refine ⟨?_, by norm_num⟩
  have hx : (4 * 1 / (1 - 2 / 5) : ℝ) = 20 / 3 := by norm_num
  rw [hx, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
  have hs : Real.sqrt (20 / 3) < 15 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs0 : 0 < Real.sqrt (20 / 3) := Real.sqrt_pos.mpr (by norm_num)
  have : (4 / 15 : ℝ) < (Real.sqrt (20 / 3))⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hs0]; linarith
  linarith

/-- CRRA (log for `θ = 1`) period utility `(c^{1−θ} − 1)/(1 − θ)` of §21.5, MS p. 887. -/
noncomputable def bigPush_utility (θ c : ℝ) : ℝ :=
  if θ = 1 then Real.log c else (c ^ (1 - θ) - 1) / (1 - θ)

/-- Two-period utility `u(C(1)) + β u(C(2))` of §21.5, MS p. 887. -/
noncomputable def bigPush_welfare (θ β C1 C2 : ℝ) : ℝ :=
  bigPush_utility θ C1 + β * bigPush_utility θ C2

/-- Tangent-line inequality `u(c) ≤ u(x) + x^{−θ}(c − x)` for the utility of §21.5 (concavity);
the `θ ≠ 1` case is `Acemoglu.NeoclassicalGrowth.detrend_crra_tangent`. -/
theorem bigPush_utility_tangent {θ c x : ℝ} (hθ : 0 < θ) (hc : 0 < c) (hx : 0 < x) :
    bigPush_utility θ c ≤ bigPush_utility θ x + x ^ (-θ) * (c - x) := by
  unfold bigPush_utility
  by_cases h1 : θ = 1
  · subst h1
    simp only [↓reduceIte, Real.rpow_neg_one]
    have := Real.log_le_sub_one_of_pos (div_pos hc hx)
    rw [Real.log_div hc.ne' hx.ne'] at this
    have e : c / x - 1 = x⁻¹ * (c - x) := by field_simp
    linarith
  · simp only [h1, ↓reduceIte]
    have := Acemoglu.NeoclassicalGrowth.detrend_crra_tangent hθ h1 hc hx
    rw [sub_div, sub_div]
    linarith

/-- Acemoglu, Exercise 21.8 (claim on MS p. 893): when (21.51) holds (its left inequality is all
that is used), the investment allocation `(L − F, αL)` gives the representative household
strictly higher utility than the no-investment allocation `(L, L)`. -/
theorem exercise_21_8 {θ β α L F : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (hα : 1 < α) (hF0 : 0 < F)
    (hF : F < L) (h51 : F < β * (α * L / (L - F)) ^ (-θ) * (α - 1) * L) :
    bigPush_welfare θ β L L < bigPush_welfare θ β (L - F) (α * L) := by
  have hL : 0 < L := by linarith
  have hLF : 0 < L - F := by linarith
  have hαL : 0 < α * L := by nlinarith
  have t1 := bigPush_utility_tangent hθ hL hLF
  have t2 := bigPush_utility_tangent hθ hL hαL
  have e1 : (α * L / (L - F)) ^ (-θ) = (α * L) ^ (-θ) * (L - F) ^ θ := by
    rw [Real.div_rpow hαL.le hLF.le, Real.rpow_neg hLF.le, div_inv_eq_mul]
  have e2 : (L - F) ^ θ * (L - F) ^ (-θ) = 1 := by
    rw [← Real.rpow_add hLF]; simp
  have hq : 0 < (L - F) ^ (-θ) := Real.rpow_pos_of_pos hLF _
  set a := (α * L) ^ (-θ)
  set b := (L - F) ^ (-θ)
  have key : F * b < β * a * (α - 1) * L := by
    rw [e1] at h51
    have := mul_lt_mul_of_pos_right h51 hq
    calc F * b < β * (a * (L - F) ^ θ) * (α - 1) * L * b := this
      _ = β * a * (α - 1) * L * ((L - F) ^ θ * b) := by ring
      _ = β * a * (α - 1) * L := by rw [e2, mul_one]
  have t2' : bigPush_utility θ L + a * ((α - 1) * L) ≤ bigPush_utility θ (α * L) := by
    have : a * (L - α * L) = -(a * ((α - 1) * L)) := by ring
    linarith
  have t2'' := mul_le_mul_of_nonneg_left t2' hβ.le
  unfold bigPush_welfare
  have : b * (L - (L - F)) = F * b := by ring
  nlinarith

/-- Non-vacuity of Exercise 21.8: its hypotheses hold at `θ = 1/2`, `β = 1/2`, `α = 4`,
`L = 1`, `F = 2/5`, so the investment equilibrium is strictly preferred there. -/
theorem exercise_21_8_instance :
    bigPush_welfare (1 / 2) (1 / 2) 1 1 < bigPush_welfare (1 / 2) (1 / 2) (1 - 2 / 5) (4 * 1) :=
  exercise_21_8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    equation_21_51_instance.1

end BigPush

end Acemoglu.DevelopmentTraps
