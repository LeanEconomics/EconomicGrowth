/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluExpandingVariety.VarietyPlanner

/-! # The lab-equipment model: policy

Acemoglu, *Introduction to Modern Economic Growth*, §13.1.6 (MS pp. 483–485) and Exercises
13.12–13.15 (MS pp. 500–501). Every policy equilibrium is an instance of the general
`LabEquipEquilibrium` (entry cost `c_R`, profit `π̄`, net output per variety `κ`), so its
existence, uniqueness and constant growth come from `labEquip_equilibrium_unique`.

* Competition policy: with a fringe of cost `γψ`, `γ < 1/(1−β)`, the limit price `γψ` is the
  monopolist's best price below the fringe's cost (13.23) (`equation_13_23`); with
  `γ ≥ 1/(1−β)` the fringe is no threat (`equation_13_23_no_threat`); profit per unit
  `(γ−1)(1−β) < β` (`varietyPolicy_unit_profit`); total profit
  `π̂ = (γ−1)γ^{−1/β}(1−β)^{−(1−β)/β}L < βL` (`varietyPolicy_profit_formula`,
  `varietyPolicy_profit_lt`); hence `ĝ < g*` (`varietyPolicy_ghat_lt`).
* Exercise 13.15 (1)–(2): the limit-price equilibrium exists, is unique and grows at `ĝ`
  (`exercise_13_15_1`); welfare along a balanced path (`varietyPolicy_bgp_welfare`,
  `exercise_13_15_2`).
* Exercise 13.12: a research subsidy `s` attains `g^S` iff `s = 1 − (1−β)^{1/β}`, but not the
  optimal consumption level (`exercise_13_12_1`); a machine subsidy `β` gives the planner's
  machine use and net output (`exercise_13_12_2_static`) and its equilibrium is the planner's
  optimum (`exercise_13_12_2`); so combining the two cannot do better (`exercise_13_12_3`).
* Exercise 13.13: a profit tax `τ` (rebated) gives `g(τ) = (η(1−τ)βL − ρ)/θ`, decreasing in `τ`
  (`exercise_13_13_1`); relative income of two economies is `e^{(g(τ)−g(τ'))t}`
  (`exercise_13_13_2`).
* Exercise 13.14 (1)–(2): with Poisson patent expiry `ι`, `V = βL/(r+ι)` (from AKMM
  `quality_value`), `r* = ηβL − ι`, growth `(ηβL − ι − ρ)/θ` falls with `ι` and is maximised at
  `ι = 0`; the expired machines sell at `1−β` in quantity `(1−β)^{−1/β}L`; on a balanced path the
  expired share is `ι/(g+ι)` (`exercise_13_14`, `exercise_13_14_share`).
-/

namespace Acemoglu.ExpandingVariety

open Filter Topology Set MeasureTheory

section VarietyPolicy

/-- Acemoglu, (13.23), MS p. 484: **the limit price**. If the fringe's cost is `γψ` with
`γ < 1/(1−β)`, then among prices `0 < p ≤ γψ` (above `γψ` the fringe takes the market) the
monopolist's profit `(p − ψ)p^{−1/β}L` is maximised at `p = γψ`. -/
theorem equation_13_23 {β L ψ γ p : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hL : 0 < L) (hψ : 0 < ψ)
    (hγ0 : 0 < γ) (hγ : γ < 1 / (1 - β)) (hp : 0 < p) (hpγ : p ≤ γ * ψ) :
    (p - ψ) * (p ^ (-(1 / β)) * L) ≤ (γ * ψ - ψ) * ((γ * ψ) ^ (-(1 / β)) * L) := by
  have h1β : 0 < 1 - β := by linarith
  have hpg : 0 < γ * ψ := by positivity
  set x := p ^ (-(1 / β)) * L
  set xh := (γ * ψ) ^ (-(1 / β)) * L
  have hx : 0 < x := by positivity
  have hxh : 0 < xh := by positivity
  have hxx : xh ≤ x := by
    have : (γ * ψ) ^ (-(1 / β)) ≤ p ^ (-(1 / β)) :=
      Real.rpow_le_rpow_of_nonpos hp hpγ (neg_nonpos.mpr (by positivity))
    exact mul_le_mul_of_nonneg_right this hL.le
  obtain ⟨d1, r1⟩ := labEquip_demand_revenue hβ0 hL hp
  obtain ⟨d2, r2⟩ := labEquip_demand_revenue hβ0 hL hpg
  have htan := AKMM.Growth.istc_rpow_tangent (α := 1 - β) h1β (by linarith) hxh hx.le
  rw [show 1 - β - 1 = -β by ring] at htan
  have hLb : 0 < L ^ β := by positivity
  have h1 := mul_le_mul_of_nonneg_left htan hLb.le
  have hslope : (1 - β) * γ < 1 := by rw [lt_div_iff₀ h1β] at hγ; linarith
  have e : L ^ β * (xh ^ (1 - β) + (1 - β) * xh ^ (-β) * (x - xh)) =
      L ^ β * xh ^ (1 - β) + (1 - β) * (γ * ψ) * (x - xh) := by
    rw [← d2]; ring
  rw [e] at h1
  have h2 : ((1 - β) * (γ * ψ) - ψ) * (x - xh) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith)
  nlinarith

/-- Acemoglu, MS p. 484: **with `γ ≥ 1/(1−β)` the fringe is no threat**: the unconstrained
monopoly price `ψ/(1−β)` is at most `γψ`, and it maximises profit over all prices
(`exercise_13_2`). -/
theorem equation_13_23_no_threat {β L ψ γ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hL : 0 < L)
    (hψ : 0 < ψ) (hγ : 1 / (1 - β) ≤ γ) :
    ψ / (1 - β) ≤ γ * ψ ∧ ∀ p, 0 < p →
      (p - ψ) * (p ^ (-(1 / β)) * L) ≤ (ψ / (1 - β) - ψ) * ((ψ / (1 - β)) ^ (-(1 / β)) * L) := by
  refine ⟨?_, fun p hp => exercise_13_2 hβ0 hβ1 hL hψ hp⟩
  rw [div_eq_mul_one_div, mul_comm]
  exact mul_le_mul_of_nonneg_right hγ hψ.le

/-- Acemoglu, MS p. 484: with `ψ = 1−β`, the profit per unit at the limit price,
`(γ − 1)(1−β)`, is below the monopoly per-unit profit `β` iff `γ < 1/(1−β)`. -/
theorem varietyPolicy_unit_profit {β γ : ℝ} (hβ1 : β < 1) :
    (γ - 1) * (1 - β) < β ↔ γ < 1 / (1 - β) := by
  have h1β : 0 < 1 - β := by linarith
  rw [lt_div_iff₀ h1β]
  constructor <;> intro h <;> nlinarith

/-- The limit-price quantity `x̂ = (γ(1−β))^{−1/β}L` and profit `π̂ = (γ−1)(1−β)x̂`. -/
noncomputable def varietyPolicy_profit (β γ L : ℝ) : ℝ :=
  (γ - 1) * (1 - β) * ((γ * (1 - β)) ^ (-(1 / β)) * L)

/-- Acemoglu, MS p. 484: `π̂ = (γ − 1)γ^{−1/β}(1−β)^{−(1−β)/β}L`, the form in the book's `ĝ`. -/
theorem varietyPolicy_profit_formula {β γ L : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hγ : 0 < γ) :
    varietyPolicy_profit β γ L = (γ - 1) * γ ^ (-(1 / β)) * (1 - β) ^ (-((1 - β) / β)) * L := by
  have h1β : 0 < 1 - β := by linarith
  unfold varietyPolicy_profit
  rw [Real.mul_rpow hγ.le h1β.le]
  have : (1 - β) * (1 - β) ^ (-(1 / β)) = (1 - β) ^ (-((1 - β) / β)) := by
    rw [show -((1 - β) / β) = 1 + -(1 / β) by field_simp; ring, Real.rpow_add h1β,
      Real.rpow_one]
  rw [← this]
  ring

/-- Acemoglu, MS p. 484: for `γ ≠ 1/(1−β)` (in particular `1 < γ < 1/(1−β)`), the
limit-price profit is strictly below the monopoly profit: `π̂ < βL`. -/
theorem varietyPolicy_profit_lt {β γ L : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hL : 0 < L)
    (hγ0 : 0 < γ) (hγ : γ * (1 - β) ≠ 1) : varietyPolicy_profit β γ L < β * L := by
  have h1β : 0 < 1 - β := by linarith
  have hp : 0 < γ * (1 - β) := by positivity
  set xh := (γ * (1 - β)) ^ (-(1 / β)) * L
  have hxh : 0 < xh := by positivity
  have hne : xh ≠ L := by
    intro h
    have h1 : (γ * (1 - β)) ^ (-(1 / β)) = 1 := by
      have : (γ * (1 - β)) ^ (-(1 / β)) * L = 1 * L := by rw [one_mul]; exact h
      exact mul_right_cancel₀ hL.ne' this
    have h2 := congrArg (fun y => y ^ (-β)) h1
    simp only [Real.one_rpow] at h2
    rw [← Real.rpow_mul hp.le, show -(1 / β) * -β = 1 by field_simp, Real.rpow_one] at h2
    exact hγ h2
  obtain ⟨d2, r2⟩ := labEquip_demand_revenue hβ0 hL hp
  have htan := varietyPlanner_rpow_tangent_strict (α := 1 - β) h1β (by linarith) hL hxh.le hne
  rw [show 1 - β - 1 = -β by ring] at htan
  have hLb : 0 < L ^ β := by positivity
  have h1 := mul_lt_mul_of_pos_left htan hLb
  have e1 : L ^ β * L ^ (1 - β) = L := by
    rw [← Real.rpow_add hL, show β + (1 - β) = 1 by ring, Real.rpow_one]
  have e2 : L ^ β * L ^ (-β) = 1 := by
    rw [← Real.rpow_add hL, show β + -β = 0 by ring, Real.rpow_zero]
  have e : L ^ β * (L ^ (1 - β) + (1 - β) * L ^ (-β) * (xh - L)) = L + (1 - β) * (xh - L) := by
    linear_combination (1 : ℝ) * e1 + ((1 - β) * (xh - L)) * e2
  rw [e] at h1
  unfold varietyPolicy_profit
  have : (γ - 1) * (1 - β) * xh = γ * (1 - β) * xh - (1 - β) * xh := by ring
  rw [this, r2]
  nlinarith

/-- Acemoglu, MS pp. 484–485: the growth rate with the limit price,
`ĝ = (ηπ̂ − ρ)/θ`, is below `g* = (ηβL − ρ)/θ`. -/
theorem varietyPolicy_ghat_lt {β η γ L ρ θ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η)
    (hL : 0 < L) (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ : γ * (1 - β) ≠ 1) :
    (η * varietyPolicy_profit β γ L - ρ) / θ < labEquip_gstar β η L ρ θ := by
  unfold labEquip_gstar
  apply div_lt_div_of_pos_right _ hθ
  have := varietyPolicy_profit_lt hβ0 hβ1 hL hγ0 hγ
  nlinarith

/-- Net output per variety with the limit price: `κ̂ = (1−β)⁻¹L^βx̂^{1−β} − (1−β)x̂`. -/
noncomputable def varietyPolicy_kappa (β γ L : ℝ) : ℝ :=
  1 / (1 - β) * L ^ β * ((γ * (1 - β)) ^ (-(1 / β)) * L) ^ (1 - β) -
    (1 - β) * ((γ * (1 - β)) ^ (-(1 / β)) * L)

/-- Profits do not exceed net output: `π̂ ≤ κ̂` (the difference is the wage bill per variety). -/
theorem varietyPolicy_profit_le_kappa {β γ L : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hL : 0 < L)
    (hγ0 : 0 < γ) : varietyPolicy_profit β γ L ≤ varietyPolicy_kappa β γ L := by
  have h1β : 0 < 1 - β := by linarith
  have hp : 0 < γ * (1 - β) := by positivity
  obtain ⟨_, r2⟩ := labEquip_demand_revenue hβ0 hL hp
  unfold varietyPolicy_profit varietyPolicy_kappa
  have hR : 0 ≤ L ^ β * ((γ * (1 - β)) ^ (-(1 / β)) * L) ^ (1 - β) := by positivity
  have : (γ - 1) * (1 - β) * ((γ * (1 - β)) ^ (-(1 / β)) * L) =
      L ^ β * ((γ * (1 - β)) ^ (-(1 / β)) * L) ^ (1 - β) -
        (1 - β) * ((γ * (1 - β)) ^ (-(1 / β)) * L) := by rw [← r2]; ring
  rw [this]
  have h2 : L ^ β * ((γ * (1 - β)) ^ (-(1 / β)) * L) ^ (1 - β) ≤
      1 / (1 - β) * L ^ β * ((γ * (1 - β)) ^ (-(1 / β)) * L) ^ (1 - β) := by
    rw [mul_assoc]
    have : 1 ≤ 1 / (1 - β) := by rw [le_div_iff₀ h1β]; linarith
    nlinarith
  linarith

/-- Acemoglu, Exercise 13.15 (1), MS p. 501: **the equilibrium with the limit price**. With
`0 < γ`, `γ(1−β) ≠ 1`, `ρ < ηπ̂` and `(1−θ)ηπ̂ < ρ`, the equilibrium (profit `π̂`, net output
`κ̂`) exists from any `N(0) > 0`, is unique, and grows at `ĝ = (ηπ̂ − ρ)/θ` from `t = 0`. -/
theorem exercise_13_15_1 {β η γ L ρ θ N0 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η)
    (hL : 0 < L) (hρ : 0 < ρ) (hθ : 0 < θ) (hγ0 : 0 < γ) (hN0 : 0 < N0)
    (hπ : 0 < varietyPolicy_profit β γ L)
    (h1 : ρ < η * varietyPolicy_profit β γ L)
    (h2 : (1 - θ) * (η * varietyPolicy_profit β γ L) < ρ) :
    (∃ N C Z r V : ℝ → ℝ, LabEquipEquilibrium η 1 (varietyPolicy_profit β γ L)
      (varietyPolicy_kappa β γ L) ρ θ N0 N C Z r V) ∧
    ∀ N C Z r V : ℝ → ℝ, LabEquipEquilibrium η 1 (varietyPolicy_profit β γ L)
      (varietyPolicy_kappa β γ L) ρ θ N0 N C Z r V →
      ∀ t, 0 ≤ t → r t = η * varietyPolicy_profit β γ L ∧
        N t = N0 * Real.exp ((η * varietyPolicy_profit β γ L - ρ) / θ * t) := by
  have hrs : labEquip_rstar η 1 (varietyPolicy_profit β γ L) = η * varietyPolicy_profit β γ L :=
    by unfold labEquip_rstar; ring
  have hg : labEquip_g η 1 (varietyPolicy_profit β γ L) ρ θ =
      (η * varietyPolicy_profit β γ L - ρ) / θ := by unfold labEquip_g; rw [hrs]
  have hκ := varietyPolicy_profit_le_kappa hβ0 hβ1 hL hγ0
  have h := labEquip_equilibrium_unique (κ := varietyPolicy_kappa β γ L) hη one_pos hπ hρ hθ hN0
    (by linarith) (by rw [hg, hrs, div_lt_iff₀ hθ]; linarith) (by rw [hrs]; nlinarith)
  refine ⟨h.1, fun N C Z r V hE t ht => ?_⟩
  obtain ⟨_, hp⟩ := h.2 N C Z r V hE
  have := hp t ht
  rw [hrs, hg] at this
  exact ⟨this.1, this.2.2.1⟩

/-- Acemoglu, Exercise 13.15 (2), MS p. 501: **welfare along a balanced path**. With CRRA
utility (`θ ≠ 1`), `C(t) = C(0)e^{gt}`, `C(0) > 0`, `ρ > 0` and `ρ > (1−θ)g`,
`∫_0^∞ e^{−ρt}u(C) = (C(0)^{1−θ}/(ρ − (1−θ)g) − 1/ρ)/(1−θ)`. -/
theorem varietyPolicy_bgp_welfare {θ ρ g c0 : ℝ} (hθ1 : θ ≠ 1) (hρ : 0 < ρ) (hc0 : 0 < c0)
    (hk : (1 - θ) * g < ρ) :
    Tendsto (fun T => ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) *
        AKMM.ContinuousTime.crraUtility θ (c0 * Real.exp (g * t))) atTop
      (𝓝 ((c0 ^ (1 - θ) / (ρ - (1 - θ) * g) - 1 / ρ) / (1 - θ))) := by
  have h1θ : 1 - θ ≠ 0 := sub_ne_zero.mpr (Ne.symm hθ1)
  set k := ρ - (1 - θ) * g with hkdef
  have hk0 : 0 < k := by simp only [hkdef]; linarith
  set F := fun t => (-(c0 ^ (1 - θ) * Real.exp (-k * t)) / k + Real.exp (-ρ * t) / ρ) / (1 - θ)
  have hF : ∀ t, HasDerivAt F (Real.exp (-ρ * t) *
      AKMM.ContinuousTime.crraUtility θ (c0 * Real.exp (g * t))) t := fun t => by
    have h1 := ((((hasDerivAt_id' t).const_mul (-k)).exp.const_mul (c0 ^ (1 - θ))).neg.div_const
      k).add (((hasDerivAt_id' t).const_mul (-ρ)).exp.div_const ρ)
    have h2 := h1.div_const (1 - θ)
    have e : Real.exp (-ρ * t) * Real.exp (g * t * (1 - θ)) = Real.exp (-k * t) := by
      rw [← Real.exp_add]; congr 1; simp only [hkdef]; ring
    have hie : Real.exp (-ρ * t) * AKMM.ContinuousTime.crraUtility θ (c0 * Real.exp (g * t)) =
        (c0 ^ (1 - θ) * Real.exp (-k * t) - Real.exp (-ρ * t)) / (1 - θ) := by
      unfold AKMM.ContinuousTime.crraUtility
      rw [Real.mul_rpow hc0.le (Real.exp_pos _).le, ← Real.exp_mul, ← e]
      ring
    convert h2 using 1
    rw [hie]
    field_simp
    ring
  have hint : ∀ T, ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) *
      AKMM.ContinuousTime.crraUtility θ (c0 * Real.exp (g * t)) = F T - F 0 := fun T =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
      (Continuous.intervalIntegrable (by
        unfold AKMM.ContinuousTime.crraUtility
        exact (Continuous.mul (by fun_prop) ((Continuous.rpow_const (by fun_prop) fun _ =>
          Or.inl (by positivity)).sub continuous_const |>.div_const _))) _ _)
  simp only [hint]
  have hFT : Tendsto F atTop (𝓝 ((-(c0 ^ (1 - θ) * 0) / k + 0 / ρ) / (1 - θ))) := by
    have e1 : Tendsto (fun t => Real.exp (-k * t)) atTop (𝓝 0) := by
      have := (AKMM.Growth.istc_exp_tendsto_zero_iff (C := 1) (b := -k) one_pos).mpr
        (by linarith)
      simpa using this
    have e2 : Tendsto (fun t => Real.exp (-ρ * t)) atTop (𝓝 0) := by
      have := (AKMM.Growth.istc_exp_tendsto_zero_iff (C := 1) (b := -ρ) one_pos).mpr
        (by linarith)
      simpa using this
    exact (((e1.const_mul (c0 ^ (1 - θ))).neg.div_const k).add (e2.div_const ρ)).div_const _
  convert hFT.sub_const (F 0) using 2
  simp only [F, mul_zero, Real.exp_zero, mul_one, neg_zero, zero_div, add_zero]
  field_simp
  ring

/-- Acemoglu, Exercise 13.15 (2), MS p. 501: **welfare with the limit price**. Under the
hypotheses of `exercise_13_15_1` (and `θ ≠ 1`), equilibrium welfare from `N(0)` is
`(Ĉ(0)^{1−θ}/(ρ − (1−θ)ĝ) − 1/ρ)/(1−θ)` with `Ĉ(0) = (κ̂ − ĝ/η)N(0)`. -/
theorem exercise_13_15_2 {β η γ L ρ θ N0 : ℝ} {N C Z r V : ℝ → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hη : 0 < η) (hL : 0 < L) (hρ : 0 < ρ) (hθ : 0 < θ) (hθ1 : θ ≠ 1) (hγ0 : 0 < γ)
    (hπ : 0 < varietyPolicy_profit β γ L)
    (h1 : ρ < η * varietyPolicy_profit β γ L)
    (h2 : (1 - θ) * (η * varietyPolicy_profit β γ L) < ρ)
    (hE : LabEquipEquilibrium η 1 (varietyPolicy_profit β γ L) (varietyPolicy_kappa β γ L) ρ θ
      N0 N C Z r V) :
    Tendsto (fun T => ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) *
        AKMM.ContinuousTime.crraUtility θ (C t)) atTop
      (𝓝 ((((varietyPolicy_kappa β γ L - labEquip_g η 1 (varietyPolicy_profit β γ L) ρ θ / η) *
        N0) ^ (1 - θ) / (ρ - (1 - θ) * labEquip_g η 1 (varietyPolicy_profit β γ L) ρ θ) -
          1 / ρ) / (1 - θ))) := by
  have hrs : labEquip_rstar η 1 (varietyPolicy_profit β γ L) = η * varietyPolicy_profit β γ L :=
    by unfold labEquip_rstar; ring
  have hg : labEquip_g η 1 (varietyPolicy_profit β γ L) ρ θ =
      (η * varietyPolicy_profit β γ L - ρ) / θ := by unfold labEquip_g; rw [hrs]
  have hκ := varietyPolicy_profit_le_kappa hβ0 hβ1 hL hγ0
  have hgr : labEquip_g η 1 (varietyPolicy_profit β γ L) ρ θ <
      labEquip_rstar η 1 (varietyPolicy_profit β γ L) := by
    rw [hg, hrs, div_lt_iff₀ hθ]; linarith
  have hent := exercise_13_4 hE hη hρ hθ hπ (by linarith)
  obtain ⟨hC0, hpath⟩ := labEquip_path_of_entry hE hη one_pos hent hgr (by rw [hrs]; nlinarith)
  have hk : (1 - θ) * labEquip_g η 1 (varietyPolicy_profit β γ L) ρ θ < ρ := by
    rw [hg]
    rw [show (1 - θ) * ((η * varietyPolicy_profit β γ L - ρ) / θ) =
      ((1 - θ) * (η * varietyPolicy_profit β γ L - ρ)) / θ by ring, div_lt_iff₀ hθ]
    nlinarith
  have hW := varietyPolicy_bgp_welfare hθ1 hρ (hE.c_pos 0 le_rfl) hk
  rw [← hC0]
  refine hW.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hT] at ht
  rw [(hpath t ht.1).1]

/-- Acemoglu, Exercise 13.12 (1), MS p. 500: **research subsidies**. With a subsidy `s < 1` to
R&D (entry cost `c_R = 1 − s`), the equilibrium growth rate `(ηβL/(1−s) − ρ)/θ` equals `g^S`
iff `s = 1 − (1−β)^{1/β}`; at that subsidy, on the balanced path the consumption level
`(κ − g^S/η)N(0)` is strictly below the planner's `(a − g^S)N(0)/η` (machines are still used at
`x = L`), so the optimum is not replicated. -/
theorem exercise_13_12_1 {β η L ρ θ s N0 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η)
    (hL : 0 < L) (hθ : 0 < θ) (hs : s < 1) (hN0 : 0 < N0) :
    (labEquip_g η (1 - s) (β * L) ρ θ = varietyPlanner_gS β η L ρ θ ↔
      s = 1 - (1 - β) ^ (1 / β)) ∧
    (labEquip_kappa β L - varietyPlanner_gS β η L ρ θ / η) * N0 <
      (varietyPlanner_a β η L - varietyPlanner_gS β η L ρ θ) * N0 / η := by
  have h1β : 0 < 1 - β := by linarith
  have h1s : 0 < 1 - s := by linarith
  have hq : 0 < (1 - β) ^ (1 / β) := by positivity
  have hinv : (1 - β) ^ (-(1 / β)) = 1 / (1 - β) ^ (1 / β) := by
    rw [Real.rpow_neg h1β.le, inv_eq_one_div]
  constructor
  · unfold labEquip_g labEquip_rstar varietyPlanner_gS varietyPlanner_a
    rw [hinv]
    constructor
    · intro h
      have h' := (div_left_inj' hθ.ne').mp h
      have hpos : 0 < η * β * L := by positivity
      have h'' : η * β * L * (1 - β) ^ (1 / β) = η * β * L * (1 - s) := by
        field_simp at h'
        linarith
      have := mul_left_cancel₀ hpos.ne' h''
      linarith
    · intro h
      rw [show 1 - s = (1 - β) ^ (1 / β) by linarith]
      field_simp
  · have hlt := varietyPlanner_kappa_lt hβ0 hβ1 hL
    have : labEquip_kappa β L - varietyPlanner_gS β η L ρ θ / η <
        (varietyPlanner_a β η L - varietyPlanner_gS β η L ρ θ) / η := by
      unfold varietyPlanner_a
      rw [sub_div, show η * (1 - β) ^ (-(1 / β)) * β * L / η = (1 - β) ^ (-(1 / β)) * β * L by
        field_simp]
      linarith
    calc (labEquip_kappa β L - varietyPlanner_gS β η L ρ θ / η) * N0
        < (varietyPlanner_a β η L - varietyPlanner_gS β η L ρ θ) / η * N0 :=
          mul_lt_mul_of_pos_right this hN0
      _ = (varietyPlanner_a β η L - varietyPlanner_gS β η L ρ θ) * N0 / η := by ring

/-- Acemoglu, Exercise 13.12 (2), MS p. 500: **a machine subsidy, static part**. If final-good
producers pay `(1−s)p` per machine, demand is `x = ((1−s)p)^{−1/β}L` and the monopolist's
profit is `(1−s)^{−1/β}` times the unsubsidised one, so the price is still `ψ/(1−β)`; with
`s = β` and `ψ = 1−β`, `x = (1−β)^{−1/β}L = x^S`, profit is `β(1−β)^{−1/β}L = a/η`, and net
output per variety (output less machine costs) is also `a/η`. -/
theorem exercise_13_12_2_static {β η L ψ s p : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η)
    (hL : 0 < L) (hψ : 0 < ψ) (hs : s < 1) (hp : 0 < p) :
    (p - ψ) * (((1 - s) * p) ^ (-(1 / β)) * L) ≤
        (ψ / (1 - β) - ψ) * (((1 - s) * (ψ / (1 - β))) ^ (-(1 / β)) * L) ∧
      ((1 - β) * 1) ^ (-(1 / β)) * L = (1 - β) ^ (-(1 / β)) * L ∧
      (1 - (1 - β)) * ((1 - β) ^ (-(1 / β)) * L) = varietyPlanner_a β η L / η ∧
      labEquip_output β 1 ((1 - β) ^ (-(1 / β)) * L) L - (1 - β) * (1 * ((1 - β) ^ (-(1 / β)) * L))
        = varietyPlanner_a β η L / η := by
  have h1β : 0 < 1 - β := by linarith
  have h1s : 0 < 1 - s := by linarith
  have hps : 0 < ψ / (1 - β) := by positivity
  have hmono := exercise_13_2 hβ0 hβ1 hL hψ hp
  have hsc : 0 < (1 - s) ^ (-(1 / β)) := by positivity
  have ha : varietyPlanner_a β η L / η = (1 - β) ^ (-(1 / β)) * β * L := by
    unfold varietyPlanner_a; field_simp
  refine ⟨?_, by rw [mul_one], by rw [ha]; ring, ?_⟩
  · rw [Real.mul_rpow h1s.le hp.le, Real.mul_rpow h1s.le hps.le]
    have := mul_le_mul_of_nonneg_left hmono hsc.le
    nlinarith
  · rw [ha]
    have := (varietyPlanner_output (N := 1) hβ0 hβ1 hL).2
    linarith

/-- Acemoglu, Exercise 13.12 (2), MS p. 500: **the machine-subsidy equilibrium is the optimum**.
With the subsidy `β` (financed lump-sum), profit and net output per variety are both `a/η`; if
`ρ < a` and `(1−θ)a < ρ`, the equilibrium exists from any `N(0) > 0`, is unique, and follows
the planner's path: `N = N(0)e^{g^S t}`, `C = (a − g^S)(N(0)/η)e^{g^S t}`. -/
theorem exercise_13_12_2 {β η L ρ θ N0 : ℝ} (hη : 0 < η) (hρ : 0 < ρ) (hθ : 0 < θ)
    (hN0 : 0 < N0) (h1 : ρ < varietyPlanner_a β η L)
    (h2 : (1 - θ) * varietyPlanner_a β η L < ρ) :
    (∃ N C Z r V : ℝ → ℝ, LabEquipEquilibrium η 1 (varietyPlanner_a β η L / η)
      (varietyPlanner_a β η L / η) ρ θ N0 N C Z r V) ∧
    ∀ N C Z r V : ℝ → ℝ, LabEquipEquilibrium η 1 (varietyPlanner_a β η L / η)
      (varietyPlanner_a β η L / η) ρ θ N0 N C Z r V →
      ∀ t, 0 ≤ t → N t = N0 * Real.exp (varietyPlanner_gS β η L ρ θ * t) ∧
        C t = (varietyPlanner_a β η L - varietyPlanner_gS β η L ρ θ) *
          (N0 / η * Real.exp (varietyPlanner_gS β η L ρ θ * t)) := by
  set a := varietyPlanner_a β η L
  have ha : 0 < a := by linarith
  have hrs : labEquip_rstar η 1 (a / η) = a := by unfold labEquip_rstar; field_simp
  have hg : labEquip_g η 1 (a / η) ρ θ = varietyPlanner_gS β η L ρ θ := by
    unfold labEquip_g varietyPlanner_gS; rw [hrs]
  have hgr : varietyPlanner_gS β η L ρ θ < a := by
    unfold varietyPlanner_gS; rw [div_lt_iff₀ hθ]; linarith
  have h := labEquip_equilibrium_unique (κ := a / η) (prof := a / η) hη one_pos (by positivity)
    hρ hθ hN0
    (by rw [mul_one, mul_div_cancel₀ _ hη.ne']; exact h1) (by rw [hg, hrs]; exact hgr)
    (by rw [hrs, mul_div_cancel₀ _ hη.ne'])
  refine ⟨h.1, fun N C Z r V hE t ht => ?_⟩
  obtain ⟨hC0, hp⟩ := h.2 N C Z r V hE
  rw [hg] at hC0 hp
  refine ⟨(hp t ht).2.2.1, ?_⟩
  rw [(hp t ht).2.2.2.1, hC0]
  field_simp

/-- Acemoglu, Exercise 13.12 (3), MS p. 500: **adding research subsidies cannot improve on the
machine subsidy**: the machine-subsidy equilibrium consumption path is catching-up optimal
against every feasible path of the planner's problem (Proposition 13.3, corrected). -/
theorem exercise_13_12_3 {β η L ρ θ N0 : ℝ} {u : ℝ → ℝ} {N C Z r V N' C' : ℝ → ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hη : 0 < η) (hL : 0 < L) (hρ : 0 < ρ) (hθ : 0 < θ) (hN0 : 0 < N0)
    (h1 : ρ < varietyPlanner_a β η L) (h2 : (1 - θ) * varietyPlanner_a β η L < ρ)
    (hE : LabEquipEquilibrium η 1 (varietyPlanner_a β η L / η) (varietyPlanner_a β η L / η) ρ θ
      N0 N C Z r V)
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y)
    (hN'0 : N' 0 = N0) (hN' : ∀ t, 0 ≤ t → 0 ≤ N' t) (hC' : ∀ t, 0 ≤ t → 0 < C' t)
    (hCc' : ContinuousOn C' (Ici 0))
    (hNd' : ∀ t, 0 ≤ t → HasDerivAt N' (varietyPlanner_a β η L * N' t - η * C' t) t) :
    ∀ ε > 0, ∀ᶠ T in atTop, ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * u (C' t) ≤
      (∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * u (C t)) + ε := by
  have hopt := (proposition_13_3 hβ0 hβ1 hη hL hθ hN0 h2 hconc hu hN'0 hN' hC' hCc' hNd').2
  have hpath := (exercise_13_12_2 hη hρ hθ hN0 h1 h2).2 N C Z r V hE
  intro ε hε
  filter_upwards [hopt ε hε, eventually_ge_atTop (0 : ℝ)] with T hT hT0
  refine hT.trans_eq ?_
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hT0] at ht
  rw [(hpath t ht.1).2]

/-- Acemoglu, Exercise 13.13 (1), MS p. 500: **a profit tax**. With corporate profits taxed at
`0 ≤ τ < 1` (revenue rebated lump-sum, so the resource constraint is unchanged), the equilibrium
from any `N(0) > 0` exists, is unique and grows at `g(τ) = (η(1−τ)βL − ρ)/θ` from `t = 0`,
provided `ρ < η(1−τ)βL` and `(1−θ)η(1−τ)βL < ρ`; and `g(τ)` is strictly decreasing in `τ`. -/
theorem exercise_13_13_1 {β η L ρ θ τ N0 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η)
    (hL : 0 < L) (hρ : 0 < ρ) (hθ : 0 < θ) (hτ0 : 0 ≤ τ) (hτ : τ < 1) (hN0 : 0 < N0)
    (h1 : ρ < η * ((1 - τ) * (β * L))) (h2 : (1 - θ) * (η * ((1 - τ) * (β * L))) < ρ) :
    ((∃ N C Z r V : ℝ → ℝ, LabEquipEquilibrium η 1 ((1 - τ) * (β * L)) (labEquip_kappa β L) ρ θ
      N0 N C Z r V) ∧
    ∀ N C Z r V : ℝ → ℝ, LabEquipEquilibrium η 1 ((1 - τ) * (β * L)) (labEquip_kappa β L) ρ θ
      N0 N C Z r V → ∀ t, 0 ≤ t →
        N t = N0 * Real.exp ((η * ((1 - τ) * (β * L)) - ρ) / θ * t)) ∧
    ∀ τ', τ < τ' → (η * ((1 - τ') * (β * L)) - ρ) / θ < (η * ((1 - τ) * (β * L)) - ρ) / θ := by
  have h1τ : 0 < 1 - τ := by linarith
  have hbL : 0 < β * L := by positivity
  have hrs : labEquip_rstar η 1 ((1 - τ) * (β * L)) = η * ((1 - τ) * (β * L)) := by
    unfold labEquip_rstar; ring
  have hg : labEquip_g η 1 ((1 - τ) * (β * L)) ρ θ = (η * ((1 - τ) * (β * L)) - ρ) / θ := by
    unfold labEquip_g; rw [hrs]
  have hκ := labEquip_profit_lt_kappa hβ0 hβ1 hL
  have hτκ : (1 - τ) * (β * L) ≤ labEquip_kappa β L := by nlinarith
  have h := labEquip_equilibrium_unique (κ := labEquip_kappa β L) (prof := (1 - τ) * (β * L)) hη
    one_pos (by positivity) hρ hθ hN0 (by linarith) (by rw [hg, hrs, div_lt_iff₀ hθ]; linarith)
    (by rw [hrs]; nlinarith)
  refine ⟨⟨h.1, fun N C Z r V hE t ht => ?_⟩, fun τ' hτ' => ?_⟩
  · obtain ⟨_, hp⟩ := h.2 N C Z r V hE
    rw [← hg]
    exact (hp t ht).2.2.1
  · apply div_lt_div_of_pos_right _ hθ
    nlinarith

/-- Acemoglu, Exercise 13.13 (2), MS p. 500: **relative income under different taxes**. Two
economies with the same technology and the same `N(0) > 0`, taxed at `τ` and `τ'` (both
satisfying the hypotheses of `exercise_13_13_1`), have output `Y = NL/(1−β)` in the ratio
`Y_τ(t)/Y_τ'(t) = e^{(g(τ) − g(τ'))t}` at every `t ≥ 0`. -/
theorem exercise_13_13_2 {β η L ρ θ τ τ' N0 : ℝ} {N C Z r V N' C' Z' r' V' : ℝ → ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η) (hL : 0 < L) (hρ : 0 < ρ) (hθ : 0 < θ)
    (hτ0 : 0 ≤ τ) (hτ : τ < 1) (hτ0' : 0 ≤ τ') (hτ' : τ' < 1) (hN0 : 0 < N0)
    (h1 : ρ < η * ((1 - τ) * (β * L))) (h2 : (1 - θ) * (η * ((1 - τ) * (β * L))) < ρ)
    (h1' : ρ < η * ((1 - τ') * (β * L))) (h2' : (1 - θ) * (η * ((1 - τ') * (β * L))) < ρ)
    (hE : LabEquipEquilibrium η 1 ((1 - τ) * (β * L)) (labEquip_kappa β L) ρ θ N0 N C Z r V)
    (hE' : LabEquipEquilibrium η 1 ((1 - τ') * (β * L)) (labEquip_kappa β L) ρ θ N0
      N' C' Z' r' V') {t : ℝ} (ht : 0 ≤ t) :
    (N t * L / (1 - β)) / (N' t * L / (1 - β)) =
      Real.exp (((η * ((1 - τ) * (β * L)) - ρ) / θ - (η * ((1 - τ') * (β * L)) - ρ) / θ) * t) := by
  have h1β : 0 < 1 - β := by linarith
  set x := (η * ((1 - τ) * (β * L)) - ρ) / θ
  set y := (η * ((1 - τ') * (β * L)) - ρ) / θ
  rw [(exercise_13_13_1 hβ0 hβ1 hη hL hρ hθ hτ0 hτ hN0 h1 h2).1.2 N C Z r V hE t ht,
    (exercise_13_13_1 hβ0 hβ1 hη hL hρ hθ hτ0' hτ' hN0 h1' h2').1.2 N' C' Z' r' V' hE' t ht,
    show (x - y) * t = x * t - y * t by ring, Real.exp_sub]
  have hNe : N0 * L / (1 - β) ≠ 0 := by positivity
  rw [show N0 * Real.exp (x * t) * L / (1 - β) = N0 * L / (1 - β) * Real.exp (x * t) by ring,
    show N0 * Real.exp (y * t) * L / (1 - β) = N0 * L / (1 - β) * Real.exp (y * t) by ring,
    mul_div_mul_left _ _ hNe]

/-- Acemoglu, Exercise 13.14 (1)–(2), MS pp. 500–501: **patents expiring at the Poisson rate
`ι`**. With a constant interest rate `r` (`r + ι > 0`), the value of a patent solves
`V̇ = (r + ι)V − βL` (the patent is lost at rate `ι`); without a bubble `V = βL/(r + ι)` (AKMM
`quality_value`). Free entry `ηV = 1` then gives `r* = ηβL − ι` and growth
`g(ι) = (ηβL − ι − ρ)/θ`, strictly decreasing in `ι`, so over `ι ≥ 0` growth is maximised at
`ι = 0`. A machine whose patent has expired is supplied at marginal cost `1−β`, in quantity
`(1−β)^{−1/β}L` by (13.6), which exceeds `L`. -/
theorem exercise_13_14 {β η L ρ θ ι r : ℝ} {V : ℝ → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hL : 0 < L)
    (hθ : 0 < θ) (hri : 0 < r + ι)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V ((r + ι) * V t - β * L) t)
    (hnb : Tendsto (fun T => Real.exp (-(r + ι) * T) * V T) atTop (𝓝 0))
    (hfe : η * V 0 = 1) :
    (∀ t, 0 ≤ t → V t = β * L / (r + ι)) ∧ r = η * β * L - ι ∧
      (r - ρ) / θ = (η * β * L - ι - ρ) / θ ∧
      (∀ ι', ι < ι' → (η * β * L - ι' - ρ) / θ < (η * β * L - ι - ρ) / θ) ∧
      L < (1 - β) ^ (-(1 / β)) * L := by
  have h1β : 0 < 1 - β := by linarith
  have hval := AKMM.Growth.quality_value (r := r) (z := ι) (πq := β * L) hri hV hnb
  have hr : r = η * β * L - ι := by
    have h0 := hval 0 le_rfl
    rw [h0, mul_div_assoc', div_eq_one_iff_eq hri.ne'] at hfe
    linarith
  refine ⟨hval, hr, by rw [hr], fun ι' hι' => div_lt_div_of_pos_right (by linarith) hθ, ?_⟩
  have hgt1 : 1 < (1 - β) ^ (-(1 / β)) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg h1β (by linarith) (by
      have : 0 < 1 / β := by positivity
      linarith)
  nlinarith

/-- Acemoglu, Exercise 13.14 (1), MS p. 500: **the share of expired patents on a balanced
path**. If `N = N_m + N_c` grows at `g`, the monopolised and competitive varieties are the
constant shares `1 − σ` and `σ`, and expiry moves varieties at rate `ι` (`Ṅ_c = ιN_m`), then
`σ = ι/(g + ι)` (for `g + ι ≠ 0`). -/
theorem exercise_13_14_share {g ι σ N0 : ℝ} (hN0 : 0 < N0) (hgι : g + ι ≠ 0)
    (hNc : HasDerivAt (fun t => σ * (N0 * Real.exp (g * t)))
      (ι * ((1 - σ) * (N0 * Real.exp (g * 0)))) 0) : σ = ι / (g + ι) := by
  have hd : HasDerivAt (fun t => σ * (N0 * Real.exp (g * t))) (σ * (N0 * g)) 0 := by
    have := ((((hasDerivAt_id' (0 : ℝ)).const_mul g).exp).const_mul N0).const_mul σ
    convert this using 1; simp
  have h := hNc.unique hd
  simp only [mul_zero, Real.exp_zero, mul_one] at h
  rw [eq_div_iff hgι]
  have : N0 * (σ * (g + ι) - ι) = 0 := by linarith
  rcases mul_eq_zero.mp this with h' | h'
  · exact absurd h' hN0.ne'
  · linarith

end VarietyPolicy

end Acemoglu.ExpandingVariety
