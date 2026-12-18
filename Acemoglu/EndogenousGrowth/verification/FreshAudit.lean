import AcemogluNeoclassicalGrowth.Welfare
import AKMMGrowth.AKGrowth
import RamseyCassKoopmans.Concavity
import AKMMGrowth.ISTCOptimality
import AcemogluNeoclassicalGrowth.Household
set_option autoImplicit false

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # CRRA utility and uniqueness of optimal consumption (tools for Acemoglu, §§11.1–11.2)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 11, §11.1 (MS pp. 418–423). The
book asserts that the AK equilibrium is *unique*; the household's Euler equation and
transversality condition are sufficient (Chapter 8), but uniqueness among *all* equilibria needs
more. This module proves it directly, without a Pontryagin necessity theorem:

* the CRRA utility (11.1) `u(c) = (c^{1−θ} − 1)/(1 − θ)` (`ak_crra`) has `u'(c) = c^{−θ}`
  (`ak_crra_hasDerivAt`) and is strictly concave for `θ > 0` (`ak_crra_strictConcaveOn`); the
  log case `θ = 1` (`ak_log_utility`);
* **uniqueness of a catching-up optimum**: if a set of consumption paths contains the midpoint of
  two catching-up optimal paths and `u` is strictly concave, the two paths coincide
  (`ak_catching_up_unique`);
* for the Chapter 8 household (`HouseholdOptimal`) two optimal plans have the same consumption
  and the same assets (`ak_household_unique`), using the uniqueness of solutions of the linear
  flow budget (`ak_linear_ode_unique`);
* the household's problem depends on `r`, `w` only on `[0, ∞)` (`ak_discount_congr`,
  `ak_householdFeasible_congr`, `ak_householdOptimal_congr`), and with a constant interest rate
  the market discount factor is `e^{−(r−n)t}` (`ak_discount_const`).
-/

namespace Acemoglu.EndogenousGrowth

open MeasureTheory Filter Topology Set Acemoglu.NeoclassicalGrowth

section AKUtility

/-- Acemoglu, (11.1), MS p. 418: the CRRA instantaneous utility `(c^{1−θ} − 1)/(1 − θ)`
(`θ ≠ 1`). -/
noncomputable def ak_crra (θ c : ℝ) : ℝ := (c ^ (1 - θ) - 1) / (1 - θ)

/-- Acemoglu, (11.1), MS p. 418: marginal utility of the CRRA utility is `c^{−θ}`. -/
theorem ak_crra_hasDerivAt {θ c : ℝ} (hθ : θ ≠ 1) (hc : 0 < c) :
    HasDerivAt (ak_crra θ) (c ^ (-θ)) c := by
  have h := ((Real.hasDerivAt_rpow_const (x := c) (p := 1 - θ) (Or.inl hc.ne')).sub_const
    1).div_const (1 - θ)
  have h1 : 1 - θ ≠ 0 := sub_ne_zero.mpr (Ne.symm hθ)
  refine h.congr_deriv ?_
  rw [show 1 - θ - 1 = -θ by ring]
  field_simp

/-- Acemoglu, (11.1), MS p. 418: for `θ > 0` the CRRA utility is strictly concave on `(0, ∞)`
(its derivative `c^{−θ}` is strictly decreasing). -/
theorem ak_crra_strictConcaveOn {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≠ 1) :
    StrictConcaveOn ℝ (Ioi 0) (ak_crra θ) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi 0)
    (fun y hy => (ak_crra_hasDerivAt hθ hy).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioi]
  intro x hx y hy hxy
  rw [(ak_crra_hasDerivAt hθ hx).deriv, (ak_crra_hasDerivAt hθ hy).deriv]
  exact Real.rpow_lt_rpow_of_neg hx hxy (by linarith)

/-- Acemoglu, (11.1), MS p. 418, the case `θ = 1`: log utility is strictly concave with
marginal utility `c^{−1}`. -/
theorem ak_log_utility :
    StrictConcaveOn ℝ (Ioi 0) Real.log ∧ ∀ y : ℝ, 0 < y → HasDerivAt Real.log (y ^ (-(1 : ℝ))) y :=
  ⟨strictConcaveOn_log_Ioi, fun y hy => by
    rw [Real.rpow_neg_one]; exact Real.hasDerivAt_log hy.ne'⟩

end AKUtility

section AKUnique

/-- **Uniqueness of a catching-up optimum.** Let `S` be a set of positive continuous consumption
paths that contains the midpoint of `c₁` and `c₂`. If `c₁` is catching-up optimal in `S`, `c₂`
does at least as well as `c₁` in the catching-up sense, and `u` is strictly concave, then
`c₁ = c₂` on `[0, ∞)`. (A difference at one date gives the midpoint a fixed utility gain.) -/
theorem ak_catching_up_unique {ρ n : ℝ} {u : ℝ → ℝ} {S : (ℝ → ℝ) → Prop} {c1 c2 : ℝ → ℝ}
    (hconc : StrictConcaveOn ℝ (Ioi 0) u) (hucont : ContinuousOn u (Ioi 0))
    (hS : ∀ c, S c → (∀ t, 0 ≤ t → 0 < c t) ∧ ContinuousOn c (Ici 0))
    (h1 : S c1) (h2 : S c2) (hmid : S fun t => (c1 t + c2 t) / 2)
    (hopt1 : ∀ c, S c → ∀ ε > 0, ∀ᶠ T in atTop,
      household_objective ρ n u c T ≤ household_objective ρ n u c1 T + ε)
    (hopt2 : ∀ ε > 0, ∀ᶠ T in atTop,
      household_objective ρ n u c1 T ≤ household_objective ρ n u c2 T + ε) :
    ∀ t, 0 ≤ t → c1 t = c2 t := by
  intro t0 ht0
  by_contra hne
  set m : ℝ → ℝ := fun t => (c1 t + c2 t) / 2 with hm
  obtain ⟨hc1, hcc1⟩ := hS c1 h1
  obtain ⟨hc2, hcc2⟩ := hS c2 h2
  set E : ℝ → ℝ := fun t => Real.exp (-(ρ - n) * t) with hE
  have hEc : Continuous E := by simp only [hE]; fun_prop
  have hU : ∀ c : ℝ → ℝ, (∀ t, 0 ≤ t → 0 < c t) → ContinuousOn c (Ici 0) →
      ContinuousOn (fun t => E t * u (c t)) (Ici 0) := fun c hc hcc =>
    hEc.continuousOn.mul (hucont.comp hcc fun t ht => hc t ht)
  have hmc : ContinuousOn m (Ici 0) := (hcc1.add hcc2).div_const 2
  have hmpos : ∀ t, 0 ≤ t → 0 < m t := fun t ht => by
    simp only [hm]; linarith [hc1 t ht, hc2 t ht]
  set gap : ℝ → ℝ := fun t => E t * u (m t) - (E t * u (c1 t) + E t * u (c2 t)) / 2 with hgap
  have hgapc : ContinuousOn gap (Ici 0) :=
    (hU m hmpos hmc).sub (((hU c1 hc1 hcc1).add (hU c2 hc2 hcc2)).div_const 2)
  have hmid_eq : ∀ t, m t = (1 / 2 : ℝ) • c1 t + (1 / 2 : ℝ) • c2 t := fun t => by
    simp only [hm, smul_eq_mul]; ring
  have hgap0 : ∀ t, 0 ≤ t → 0 ≤ gap t := fun t ht => by
    have h := hconc.concaveOn.2 (mem_Ioi.mpr (hc1 t ht)) (mem_Ioi.mpr (hc2 t ht))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [← hmid_eq, smul_eq_mul, smul_eq_mul] at h
    have hEp : 0 < E t := Real.exp_pos _
    simp only [hgap]
    nlinarith
  have hgappos : 0 < gap t0 := by
    have h := hconc.2 (mem_Ioi.mpr (hc1 t0 ht0)) (mem_Ioi.mpr (hc2 t0 ht0)) hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rw [← hmid_eq, smul_eq_mul, smul_eq_mul] at h
    have hEp : 0 < E t0 := Real.exp_pos _
    simp only [hgap]
    nlinarith
  have hII : ∀ {f : ℝ → ℝ}, ContinuousOn f (Ici 0) → ∀ a b, 0 ≤ a → 0 ≤ b →
      IntervalIntegrable f volume a b := fun hf a b ha hb =>
    (hf.mono fun x hx => by
      rcases le_total a b with h | h
      · rw [uIcc_of_le h] at hx; exact le_trans ha hx.1
      · rw [uIcc_of_ge h] at hx; exact le_trans hb hx.1).intervalIntegrable
  set γ := ∫ t in (0 : ℝ)..(t0 + 1), gap t with hγ
  have hγpos : 0 < γ :=
    intervalIntegral.integral_pos (by linarith) (hgapc.mono Icc_subset_Ici_self)
      (fun x hx => hgap0 x hx.1.le) ⟨t0, ⟨ht0, by linarith⟩, hgappos⟩
  have hsplit : ∀ T, t0 + 1 ≤ T → γ ≤ ∫ t in (0 : ℝ)..T, gap t := fun T hT => by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := t0 + 1)
      (hII hgapc 0 (t0 + 1) le_rfl (by linarith)) (hII hgapc (t0 + 1) T (by linarith)
        (by linarith))]
    have : 0 ≤ ∫ t in (t0 + 1)..T, gap t :=
      intervalIntegral.integral_nonneg hT fun x hx => hgap0 x (by linarith [hx.1])
    linarith
  have hJ : ∀ T, 0 ≤ T → ∫ t in (0 : ℝ)..T, gap t = household_objective ρ n u m T -
      (household_objective ρ n u c1 T + household_objective ρ n u c2 T) / 2 := fun T hT => by
    simp only [household_objective, hgap]
    rw [intervalIntegral.integral_sub (hII (hU m hmpos hmc) 0 T le_rfl hT)
      ((((hII (hU c1 hc1 hcc1) 0 T le_rfl hT).add
        (hII (hU c2 hc2 hcc2) 0 T le_rfl hT))).div_const 2),
      intervalIntegral.integral_div, intervalIntegral.integral_add
        (hII (hU c1 hc1 hcc1) 0 T le_rfl hT) (hII (hU c2 hc2 hcc2) 0 T le_rfl hT)]
  have hev := ((hopt1 m hmid (γ / 4) (by linarith)).and (hopt2 (γ / 2) (by linarith))).and
    (eventually_ge_atTop (t0 + 1))
  obtain ⟨T, ⟨hT1, hT2⟩, hT3⟩ := hev.exists
  have := hsplit T hT3
  rw [hJ T (by linarith)] at this
  linarith

/-- Two solutions of the linear equation `ẋ = d + bx` (e.g. the flow budget with `d = w − c`)
with the same initial value agree on `[0, ∞)`. -/
theorem ak_linear_ode_unique {x1 x2 b d : ℝ → ℝ} (h0 : x1 0 = x2 0)
    (hd : ∀ t, 0 ≤ t → HasDerivAt x1 (d t + b t * x1 t) t)
    (hd2 : ∀ t, 0 ≤ t → HasDerivAt x2 (d t + b t * x2 t) t) (hb : Continuous b) :
    ∀ t, 0 ≤ t → x1 t = x2 t := by
  set B : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, b s with hB
  have hBd : ∀ t, HasDerivAt B (b t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable _ _)
      hb.aestronglyMeasurable.stronglyMeasurableAtFilter hb.continuousAt
  set f : ℝ → ℝ := fun t => (x1 t - x2 t) * Real.exp (-B t) with hf
  have hfd : ∀ t, 0 ≤ t → HasDerivAt f 0 t := fun t ht => by
    have h := ((hd t ht).sub (hd2 t ht)).mul (hBd t).neg.exp
    convert h using 1
    simp only [Pi.sub_apply, Pi.neg_apply]
    ring
  intro t ht
  have hc := constant_of_has_deriv_right_zero (f := f) (a := 0) (b := t)
    (fun s hs => (hfd s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hfd s hs.1).hasDerivWithinAt) t (right_mem_Icc.mpr ht)
  simp only [hf, hB, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one, h0,
    sub_self] at hc
  have hE : 0 < Real.exp (-∫ s in (0 : ℝ)..t, b s) := Real.exp_pos _
  rcases mul_eq_zero.mp hc with h | h
  · linarith
  · exact absurd h hE.ne'

/-- With a constant interest rate `r`, the market discount factor is `e^{−(r−n)t}`. -/
theorem ak_discount_const (n r t : ℝ) :
    household_discount n (fun _ => r) t = Real.exp (-(r - n) * t) := by
  simp only [household_discount, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring_nf

/-- The market discount factor depends on `r` only on `[0, t]`. -/
theorem ak_discount_congr {n : ℝ} {r r' : ℝ → ℝ} (hr : ∀ t, 0 ≤ t → r t = r' t) {T : ℝ}
    (hT : 0 ≤ T) : household_discount n r T = household_discount n r' T := by
  simp only [household_discount]
  congr 2
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le hT] at hs
  simp only [hr s hs.1]

/-- The household's feasible set depends on `r`, `w` only on `[0, ∞)`. -/
theorem ak_householdFeasible_congr {n a0 : ℝ} {r w r' w' a c : ℝ → ℝ}
    (hr : ∀ t, 0 ≤ t → r t = r' t) (hw : ∀ t, 0 ≤ t → w t = w' t) :
    HouseholdFeasible n r w a0 a c ↔ HouseholdFeasible n r' w' a0 a c := by
  have key : ∀ {r w r' w' : ℝ → ℝ}, (∀ t, 0 ≤ t → r t = r' t) → (∀ t, 0 ≤ t → w t = w' t) →
      HouseholdFeasible n r w a0 a c → HouseholdFeasible n r' w' a0 a c := by
    intro r w r' w' hr hw h
    refine ⟨h.init, h.cpos, h.ccont, fun t ht => ?_, fun η hη => ?_⟩
    · rw [← hr t ht, ← hw t ht]; exact h.budget t ht
    · filter_upwards [h.npg η hη, eventually_ge_atTop (0 : ℝ)] with T h1 hT
      rwa [← ak_discount_congr hr hT]
  exact ⟨key hr hw, key (fun t ht => (hr t ht).symm) (fun t ht => (hw t ht).symm)⟩

/-- The household's problem depends on `r`, `w` only on `[0, ∞)`. -/
theorem ak_householdOptimal_congr {ρ n a0 : ℝ} {u r w r' w' a c : ℝ → ℝ}
    (hr : ∀ t, 0 ≤ t → r t = r' t) (hw : ∀ t, 0 ≤ t → w t = w' t) :
    HouseholdOptimal ρ n u r w a0 a c ↔ HouseholdOptimal ρ n u r' w' a0 a c := by
  simp only [HouseholdOptimal, ak_householdFeasible_congr hr hw]

/-- **Uniqueness of the household's optimal plan** (Acemoglu, Chapter 8 household, used in
Propositions 11.1 and 11.3). With `u` strictly concave and differentiable on `(0, ∞)` and a
continuous interest rate, two optimal plans from the same `a(0)` have the same consumption and
the same assets on `[0, ∞)`. -/
theorem ak_household_unique {ρ n a0 : ℝ} {u u' r w a1 c1 a2 c2 : ℝ → ℝ} (hr : Continuous r)
    (hconc : StrictConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (u' y) y)
    (h1 : HouseholdOptimal ρ n u r w a0 a1 c1) (h2 : HouseholdOptimal ρ n u r w a0 a2 c2) :
    ∀ t, 0 ≤ t → c1 t = c2 t ∧ a1 t = a2 t := by
  have hucont : ContinuousOn u (Ioi 0) := fun y hy => (hu y hy).continuousAt.continuousWithinAt
  have hmidf : HouseholdFeasible n r w a0 (fun t => (a1 t + a2 t) / 2)
      (fun t => (c1 t + c2 t) / 2) := by
    obtain ⟨f1, -⟩ := h1
    obtain ⟨f2, -⟩ := h2
    refine ⟨by simp [f1.init, f2.init], fun t ht => by linarith [f1.cpos t ht, f2.cpos t ht],
      (f1.ccont.add f2.ccont).div_const 2, fun t ht => ?_, fun η hη => ?_⟩
    · have h := ((f1.budget t ht).add (f2.budget t ht)).div_const 2
      convert h using 1
      ring
    · filter_upwards [f1.npg η hη, f2.npg η hη] with T hT1 hT2
      have : household_discount n r T * ((a1 T + a2 T) / 2) =
          (household_discount n r T * a1 T + household_discount n r T * a2 T) / 2 := by ring
      rw [this]
      linarith
  have hc : ∀ t, 0 ≤ t → c1 t = c2 t :=
    ak_catching_up_unique (ρ := ρ) (n := n) (S := fun c => ∃ a, HouseholdFeasible n r w a0 a c)
      hconc hucont (fun c ⟨_, hf⟩ => ⟨hf.cpos, hf.ccont⟩) ⟨a1, h1.1⟩ ⟨a2, h2.1⟩
      ⟨_, hmidf⟩ (fun c ⟨a, hf⟩ => h1.2 a c hf) (h2.2 a1 c1 h1.1)
  have ha := ak_linear_ode_unique (x1 := a1) (x2 := a2) (b := fun t => r t - n)
    (d := fun t => w t - c1 t) (by rw [h1.1.init, h2.1.init])
    (fun t ht => by convert h1.1.budget t ht using 1; ring)
    (fun t ht => by convert h2.1.budget t ht using 1; rw [hc t ht]; ring)
    (hr.sub continuous_const)
  exact fun t ht => ⟨hc t ht, ha t ht⟩

end AKUnique

end Acemoglu.EndogenousGrowth

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The AK model revisited (Acemoglu, §11.1)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 11, §11.1 (MS pp. 418–423). The
household of Chapter 8 (CRRA utility (11.1), budget (11.2), no-Ponzi-game condition (11.3)) and
the technology `Y = AK`, so `f(k) = Ak` (11.6). The growth rate is `g* = (A − δ − ρ)/θ`
(`AKMM.Growth.akG A δ ρ θ`).

* Firms: `R = A`, `r = A − δ`, `w = f(k) − kf'(k) = 0` (`equation_11_6_11_7`).
* Euler equation (11.4) from the Hamiltonian conditions (`equation_11_4`) and (11.9)
  (`equation_11_9`); the budget (11.8) and the TVC (11.10) with `r = A − δ`, `w = 0`
  (`equation_11_8_11_10`); (11.11) `c(t) = c(0)e^{g*t}` (`equation_11_11`).
* (11.12) `A > ρ + δ > (1 − θ)(A − δ) + θn + δ` iff `g* > 0` and
  `(A − δ)(θ − 1)/θ + ρ/θ − n = A − δ − n − g* > 0` (`equation_11_12`).
* (11.13)–(11.14): every solution of `k̇ = (A − δ − n)k − c(0)e^{g*t}` is
  `κe^{(A−δ−n)t} + c(0)e^{g*t}/(A − δ − n − g*)` (`equation_11_14`, from AKMM
  `ak_footnote_24_general`; `exercise_11_1`). The TVC forces `κ = 0`, giving (11.15) and (11.16)
  (`equation_11_15_11_16`).
* (11.17) the saving rate `(K̇ + δK)/Y = (A − ρ + θn + (θ − 1)δ)/(θA)` (`equation_11_17`).
* The household's closed-form plan at a constant interest rate (`ak_household_optimal`, from
  AKMM `ak_decentralized`).
* **Proposition 11.1**: existence, **uniqueness among all equilibria** (via
  `ak_household_unique`, no necessity theorem needed), common growth rate `g* > 0` and saving
  rate (11.17) (`proposition_11_1`).
* Growth falls with `ρ` and rises with `A` (`ak_growth_comparative_statics`).
* **Proposition 11.2**: the equilibrium is Pareto optimal (solves the optimal growth problem),
  and so is every equilibrium (`proposition_11_2`, from AKMM `ak_optimal`; `exercise_11_2`).
* Taxes (11.18)–(11.20): growth `((1 − τ)(A − δ) − ρ)/θ` (`equation_11_18_11_19`), the saving
  rate (11.20) and `∂s/∂τ = −(A − δ)/(θA)` (`equation_11_20`), `Y(τ′, t)/Y(τ, t) → 0` for
  `τ′ > τ` when `A > δ` (`equation_11_20_income_ratio`); without `A > δ` the ratio need not
  vanish (`equation_11_20_income_ratio_needs_A_gt_delta`); `exercise_11_5`.
* Exercise 11.7: `g = 0.02` vs `0.0133…` and income ratio `e^{2/3} ∈ (1.94, 1.95)` after a
  century (`exercise_11_7`).
* Exercise 11.11 (§11.1 part): the equilibrium growth rate does not depend on `n`
  (`exercise_11_11_ak`).
-/

namespace Acemoglu.EndogenousGrowth

open MeasureTheory Filter Topology Set Acemoglu.NeoclassicalGrowth AKMM.Growth

section AKFirms

/-- Acemoglu, (11.6)–(11.7), MS p. 419: with `f(k) = Ak` the marginal product of capital is
`A` at every `k` (so `R = A`, `lim_{k→∞} f′(k) = A > 0`), the net return is `r = A − δ`, and the
wage `f(k) − kf′(k)` is zero. -/
theorem equation_11_6_11_7 (A k : ℝ) :
    HasDerivAt (fun x => A * x) A k ∧ A * k - k * A = 0 := by
  refine ⟨?_, by ring⟩
  simpa using (hasDerivAt_id' k).const_mul A

end AKFirms

section AKHousehold

/-- Acemoglu, (11.4), MS p. 419: **the Euler equation**. If the current-value costate equals
marginal utility `μ(s) = c(s)^{−θ}` and obeys `μ̇ = −(r − ρ)μ` (the Hamiltonian conditions of
Chapter 8), then `ċ/c = (r − ρ)/θ`. -/
theorem equation_11_4 {θ r ρ t cd : ℝ} {c μ : ℝ → ℝ} (hθ : 0 < θ) (hc : 0 < c t)
    (hcd : HasDerivAt c cd t) (hμ : ∀ s, μ s = c s ^ (-θ))
    (hμd : HasDerivAt μ (-(r - ρ) * μ t) t) : cd / c t = (r - ρ) / θ := by
  have h1 : HasDerivAt μ (cd * (-θ) * c t ^ (-θ - 1)) t := by
    have := hcd.rpow_const (p := -θ) (Or.inl hc.ne')
    rw [show μ = fun s => c s ^ (-θ) from funext hμ]
    exact this
  have h2 := h1.unique hμd
  rw [hμ t, Real.rpow_sub_one hc.ne'] at h2
  have hp : 0 < c t ^ (-θ) := Real.rpow_pos_of_pos hc _
  field_simp at h2 ⊢
  nlinarith [h2]

/-- Acemoglu, (11.9), MS p. 420: with `r = A − δ`, the Euler equation gives the constant
consumption growth rate `ċ/c = (A − δ − ρ)/θ = g*`. -/
theorem equation_11_9 {A δ θ ρ t cd : ℝ} {c μ : ℝ → ℝ} (hθ : 0 < θ) (hc : 0 < c t)
    (hcd : HasDerivAt c cd t) (hμ : ∀ s, μ s = c s ^ (-θ))
    (hμd : HasDerivAt μ (-((A - δ) - ρ) * μ t) t) : cd / c t = akG A δ ρ θ := by
  rw [equation_11_4 hθ hc hcd hμ hμd, akG]

/-- Acemoglu, (11.8) and (11.10), MS p. 420: with `r = A − δ`, `w = 0` and `a = k`, the flow
budget (11.2) is `k̇ = (A − δ − n)k − c` and the market discount factor in (11.3)/(11.5) is
`e^{−(A−δ−n)t}`, so the TVC (11.5) is (11.10) `lim k(t)e^{−(A−δ−n)t} = 0`. -/
theorem equation_11_8_11_10 (A δ n k c t : ℝ) :
    ((A - δ) - n) * k + 0 - c = (A - δ - n) * k - c ∧
      household_discount n (fun _ => A - δ) t * k = k * Real.exp (-(A - δ - n) * t) := by
  refine ⟨by ring, ?_⟩
  rw [ak_discount_const]
  ring

/-- Acemoglu, (11.11), MS p. 420: integrating the Euler equation (11.9),
`c(t) = c(0)e^{g*t}` on `[0, ∞)`. -/
theorem equation_11_11 {A δ ρ θ : ℝ} {c : ℝ → ℝ}
    (hc : ∀ t, 0 ≤ t → HasDerivAt c (akG A δ ρ θ * c t) t) :
    ∀ t, 0 ≤ t → c t = c 0 * Real.exp (akG A δ ρ θ * t) := by
  refine ak_linear_ode_unique (b := fun _ => akG A δ ρ θ) (d := fun _ => 0) (by simp)
    (fun t ht => by simpa using hc t ht) (fun t _ => ?_) continuous_const
  have := ((hasDerivAt_id' t).const_mul (akG A δ ρ θ)).exp.const_mul (c 0)
  convert this using 1
  ring

/-- Acemoglu, (11.12), MS p. 420: for `θ > 0`, condition (11.12)
`A > ρ + δ > (1 − θ)(A − δ) + θn + δ` holds iff growth is positive, `g* > 0`, and
`A − δ − n − g* > 0`; the coefficient of (11.14)–(11.16) is
`(A − δ)(θ − 1)θ^{−1} + ρθ^{−1} − n = A − δ − n − g*`. -/
theorem equation_11_12 {A δ ρ θ n : ℝ} (hθ : 0 < θ) :
    ((A > ρ + δ ∧ ρ + δ > (1 - θ) * (A - δ) + θ * n + δ) ↔
      (0 < akG A δ ρ θ ∧ 0 < A - δ - n - akG A δ ρ θ)) ∧
      (A - δ) * (θ - 1) * θ⁻¹ + ρ * θ⁻¹ - n = A - δ - n - akG A δ ρ θ := by
  have hb := (ak_bounded_iff (A := A) (δ := δ) (ρ := ρ) (n := n) hθ).1
  refine ⟨?_, by unfold akG; field_simp; ring⟩
  rw [← hb]
  unfold akG
  rw [div_pos_iff_of_pos_right hθ]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by nlinarith⟩

/-- Acemoglu, (11.13)–(11.14), MS p. 421 (Exercise 11.1): with `m = A − δ − n − g* ≠ 0`, every
solution of (11.13) `k̇ = (A − δ − n)k − c(0)e^{g*t}` on `[0, ∞)` is
`k(t) = κe^{(A−δ−n)t} + c(0)e^{g*t}/m` with `κ = k(0) − c(0)/m`. Proved from AKMM
`ak_footnote_24_general` applied to aggregate capital `K = e^{nt}k`. -/
theorem equation_11_14 {A δ ρ θ n c0 : ℝ} {k : ℝ → ℝ} (hm : A - δ - n - akG A δ ρ θ ≠ 0)
    (hk : ∀ t, 0 ≤ t → HasDerivAt k ((A - δ - n) * k t - c0 * Real.exp (akG A δ ρ θ * t)) t) :
    ∀ t, 0 ≤ t → k t = (k 0 - c0 / (A - δ - n - akG A δ ρ θ)) * Real.exp ((A - δ - n) * t) +
      c0 / (A - δ - n - akG A δ ρ θ) * Real.exp (akG A δ ρ θ * t) := by
  set g := akG A δ ρ θ
  set m := A - δ - n - g
  have hK : ∀ t, 0 ≤ t → HasDerivAt (fun s => Real.exp (n * s) * k s)
      ((A - δ) * (Real.exp (n * t) * k t) - Real.exp ((n + g) * t) * c0) t := fun t ht => by
    have h := ((hasDerivAt_id' t).const_mul n).exp.mul (hk t ht)
    convert h using 1
    rw [show (n + g) * t = n * t + g * t by ring, Real.exp_add]
    ring
  have hgen := ak_footnote_24_general (A := A) (δ := δ) (ρ := ρ) (σ := θ) (n := n) (c0 := c0) hm hK
  intro t ht
  have h := hgen t ht
  simp only [mul_zero, Real.exp_zero, one_mul] at h
  have e1 : Real.exp ((A - δ) * t) = Real.exp (n * t) * Real.exp ((A - δ - n) * t) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp ((n + g) * t) = Real.exp (n * t) * Real.exp (g * t) := by
    rw [← Real.exp_add]; ring_nf
  rw [e1, e2] at h
  have hE : 0 < Real.exp (n * t) := Real.exp_pos _
  have : Real.exp (n * t) * k t = Real.exp (n * t) * ((k 0 - c0 / m) *
      Real.exp ((A - δ - n) * t) + c0 / m * Real.exp (g * t)) := by rw [h]; ring
  exact mul_left_cancel₀ hE.ne' this

/-- Acemoglu, Exercise 11.1, MS p. 436: derive (11.14) (`equation_11_14`). -/
theorem exercise_11_1 {A δ ρ θ n c0 : ℝ} {k : ℝ → ℝ} (hm : A - δ - n - akG A δ ρ θ ≠ 0)
    (hk : ∀ t, 0 ≤ t → HasDerivAt k ((A - δ - n) * k t - c0 * Real.exp (akG A δ ρ θ * t)) t) :
    ∀ t, 0 ≤ t → k t = (k 0 - c0 / (A - δ - n - akG A δ ρ θ)) * Real.exp ((A - δ - n) * t) +
      c0 / (A - δ - n - akG A δ ρ θ) * Real.exp (akG A δ ρ θ * t) :=
  equation_11_14 hm hk

/-- Acemoglu, (11.15)–(11.16), MS p. 421: under (11.12), the TVC (11.10)
`k(t)e^{−(A−δ−n)t} → 0` forces `κ = 0` in (11.14): `c(0) = (A − δ − n − g*)k(0)` (11.16) and
`k(t) = k(0)e^{g*t}` (11.15). -/
theorem equation_11_15_11_16 {A δ ρ θ n c0 : ℝ} {k : ℝ → ℝ} (hθ : 0 < θ)
    (h1112 : A > ρ + δ ∧ ρ + δ > (1 - θ) * (A - δ) + θ * n + δ)
    (hk : ∀ t, 0 ≤ t → HasDerivAt k ((A - δ - n) * k t - c0 * Real.exp (akG A δ ρ θ * t)) t)
    (htvc : Tendsto (fun t => k t * Real.exp (-(A - δ - n) * t)) atTop (𝓝 0)) :
    k 0 - c0 / (A - δ - n - akG A δ ρ θ) = 0 ∧ c0 = (A - δ - n - akG A δ ρ θ) * k 0 ∧
      ∀ t, 0 ≤ t → k t = k 0 * Real.exp (akG A δ ρ θ * t) := by
  have hm := ((equation_11_12 (n := n) hθ).1.mp h1112).2
  set g := akG A δ ρ θ
  set m := A - δ - n - g
  have hgen := equation_11_14 hm.ne' hk
  set κ := k 0 - c0 / m
  have hform : ∀ t, 0 ≤ t → k t * Real.exp (-(A - δ - n) * t) =
      κ + c0 / m * Real.exp (-m * t) := fun t ht => by
    rw [hgen t ht]
    have h1 : Real.exp ((A - δ - n) * t) * Real.exp (-(A - δ - n) * t) = 1 := by
      rw [← Real.exp_add, show (A - δ - n) * t + -(A - δ - n) * t = 0 by ring, Real.exp_zero]
    have h2 : Real.exp (g * t) * Real.exp (-(A - δ - n) * t) = Real.exp (-m * t) := by
      rw [← Real.exp_add]; simp only [m]; ring_nf
    linear_combination κ * h1 + c0 / m * h2
  have hlim : Tendsto (fun t => κ + c0 / m * Real.exp (-m * t)) atTop (𝓝 κ) := by
    have := ((AKMM.ContinuousTime.mangasarian_exp_neg_tendsto hm).const_mul (c0 / m)).const_add κ
    simpa using this
  have hκ : κ = 0 := tendsto_nhds_unique hlim (htvc.congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hform t ht))
  have hc0 : c0 = m * k 0 := by
    have : k 0 - c0 / m = 0 := hκ
    field_simp at this
    linarith
  refine ⟨hκ, hc0, fun t ht => ?_⟩
  rw [hgen t ht]
  change κ * _ + c0 / m * Real.exp (g * t) = k 0 * Real.exp (g * t)
  rw [hκ, hc0]
  field_simp
  ring

/-- Acemoglu, (11.17), MS p. 422: **the saving rate**. Along the equilibrium path aggregate
capital is `K(t) = K(0)e^{(n+g*)t}` and the saving rate `(K̇ + δK)/Y` with `Y = AK` is
`(k̇/k + n + δ)/A = (A − ρ + θn + (θ − 1)δ)/(θA)`. -/
theorem equation_11_17 {A δ ρ θ n K0 t : ℝ} (hθ : 0 < θ) (hA : 0 < A) (hK0 : 0 < K0) :
    let K := fun s => K0 * Real.exp ((n + akG A δ ρ θ) * s)
    HasDerivAt K ((akG A δ ρ θ + n) * K t) t ∧
      ((akG A δ ρ θ + n) * K t + δ * K t) / (A * K t) =
        (A - ρ + θ * n + (θ - 1) * δ) / (θ * A) := by
  intro K
  have hKp : 0 < K t := by simp only [K]; positivity
  refine ⟨?_, ?_⟩
  · have := ((hasDerivAt_id' t).const_mul (n + akG A δ ρ θ)).exp.const_mul K0
    convert this using 1
    simp only [K]
    ring
  · unfold akG
    field_simp
    ring

/-- Acemoglu, §11.1, MS pp. 419–421: **the household's plan at a constant interest rate**.
With `r = A − δ`, `w = 0`, `θ > 0`, `a(0) = k₀ > 0` and `θ(A − δ − n) > A − δ − ρ`, the plan
`a(t) = k₀e^{g*t}`, `c(t) = (A − δ − n − g*)a(t)` maximises (11.1) subject to (11.2)–(11.3) (in
the catching-up sense). From AKMM `ak_decentralized`. -/
theorem ak_household_optimal {A δ ρ θ n k0 : ℝ} {u : ℝ → ℝ} (hθ : 0 < θ) (hk0 : 0 < k0)
    (hbound : A - δ - ρ < θ * (A - δ - n)) (hconc : ConcaveOn ℝ (Ioi 0) u)
    (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y) :
    HouseholdOptimal ρ n u (fun _ => A - δ) (fun _ => 0) k0
      (fun t => k0 * Real.exp (akG A δ ρ θ * t))
      (fun t => (A - δ - n - akG A δ ρ θ) * (k0 * Real.exp (akG A δ ρ θ * t))) := by
  set g := akG A δ ρ θ
  have hm : 0 < A - δ - n - g := (ak_bounded_iff hθ).1.mp hbound
  refine ⟨⟨by simp, fun t _ => by positivity, by fun_prop, fun t _ => ?_, ?_⟩, ?_⟩
  · have := ((hasDerivAt_id' t).const_mul g).exp.const_mul k0
    convert this using 1
    ring
  · refine household_npg_of_strict ?_
    have e : ∀ T, household_discount n (fun _ => A - δ) T * (k0 * Real.exp (g * T)) =
        k0 * Real.exp (-(A - δ - n - g) * T) := fun T => by
      rw [ak_discount_const, mul_left_comm, ← Real.exp_add]; ring_nf
    simp only [e]
    simpa using (AKMM.ContinuousTime.mangasarian_exp_neg_tendsto hm).const_mul k0
  · intro a' c' hf ε hε
    refine ak_decentralized (A := A) (δ := δ) (ρ := ρ) (σ := θ) (n := n) (k0 := k0) hθ hk0 hbound
      hconc hu hf.cpos hf.ccont (fun t ht => ?_) hf.init (fun η hη => ?_) ε hε
    · convert hf.budget t ht using 1; ring
    · filter_upwards [hf.npg η hη] with T hT
      rwa [ak_discount_const] at hT

end AKHousehold

section AKEquilibrium

/-- Acemoglu, **Proposition 11.1**, MS p. 422. Let `θ > 0`, `A > 0`, `k(0) = k₀ > 0`, `u`
strictly concave with `u′(c) = c^{−θ}` (e.g. (11.1), `ak_crra_strictConcaveOn`), and assume
(11.12). Then, with `g* = (A − δ − ρ)/θ`:
1. `g* > 0`;
2. the path `k(t) = k₀e^{g*t}`, `c(t) = (A − δ − n − g*)k(t)`, `w = 0`, `R = A` is a competitive
   equilibrium (Definition 8.2 with `f(k) = Ak`);
3. it is the **unique** equilibrium: every competitive equilibrium coincides with it on
   `[0, ∞)` (uniqueness among *all* equilibria, from strict concavity, `ak_household_unique`);
4. consumption, capital and output per capita all grow at rate `g*` from `t = 0` (no
   transitional dynamics);
5. the saving rate is (11.17). -/
theorem proposition_11_1 {A δ ρ θ n k0 : ℝ} {u : ℝ → ℝ} (hθ : 0 < θ) (hA : 0 < A)
    (hk0 : 0 < k0) (h1112 : A > ρ + δ ∧ ρ + δ > (1 - θ) * (A - δ) + θ * n + δ)
    (hconc : StrictConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y) :
    let g := akG A δ ρ θ
    let k := fun t => k0 * Real.exp (g * t)
    let c := fun t => (A - δ - n - g) * k t
    0 < g ∧
      definition_8_2 ρ n δ u (fun x => A * x) (fun _ => A) k0 c k (fun _ => 0) (fun _ => A) ∧
      (∀ c' k' w' R' : ℝ → ℝ,
        definition_8_2 ρ n δ u (fun x => A * x) (fun _ => A) k0 c' k' w' R' →
        ∀ t, 0 ≤ t → c' t = c t ∧ k' t = k t ∧ w' t = 0 ∧ R' t = A) ∧
      (∀ t, HasDerivAt c (g * c t) t ∧ HasDerivAt k (g * k t) t ∧
        HasDerivAt (fun s => A * k s) (g * (A * k t)) t) ∧
      (g + n + δ) / A = (A - ρ + θ * n + (θ - 1) * δ) / (θ * A) := by
  intro g k c
  obtain ⟨hg, hm⟩ := (equation_11_12 (n := n) hθ).1.mp h1112
  have hbound : A - δ - ρ < θ * (A - δ - n) := (ak_bounded_iff hθ).1.mpr hm
  have hopt := ak_household_optimal (n := n) hθ hk0 hbound hconc.concaveOn hu
  have hkd : ∀ t, HasDerivAt k (g * k t) t := fun t => by
    have := ((hasDerivAt_id' t).const_mul g).exp.const_mul k0
    convert this using 1
    simp only [k]
    ring
  have heq : definition_8_2 ρ n δ u (fun x => A * x) (fun _ => A) k0 c k (fun _ => 0)
      (fun _ => A) := ⟨fun t _ => by simp only [k]; positivity, fun _ _ => rfl,
        fun _ _ => by ring, hopt⟩
  refine ⟨hg, heq, fun c' k' w' R' he t ht => ?_, fun t => ⟨?_, hkd t, ?_⟩, ?_⟩
  · have hR : ∀ t, 0 ≤ t → R' t = A := he.rental
    have hw : ∀ t, 0 ≤ t → w' t = 0 := fun t ht => by rw [he.wage t ht]; ring
    have hopt' : HouseholdOptimal ρ n u (fun _ => A - δ) (fun _ => 0) k0 k' c' :=
      (ak_householdOptimal_congr (fun t ht => by simp only [hR t ht]) hw).1 he.household
    have hu' := ak_household_unique (u' := fun y => y ^ (-θ)) continuous_const hconc hu hopt'
      hopt t ht
    exact ⟨hu'.1, hu'.2, hw t ht, hR t ht⟩
  · have := (hkd t).const_mul (A - δ - n - g)
    convert this using 1
    simp only [c]
    ring
  · have := (hkd t).const_mul A
    convert this using 1
    ring
  · unfold g akG
    field_simp
    ring

/-- Acemoglu, **Proposition 11.2**, MS p. 422 (Exercise 11.2): under the hypotheses of
Proposition 11.1, the equilibrium path solves the optimal growth problem (Pareto optimality,
in the catching-up sense), and so does every competitive equilibrium. From AKMM `ak_optimal`. -/
theorem proposition_11_2 {A δ ρ θ n k0 : ℝ} {u : ℝ → ℝ} (hθ : 0 < θ) (hA : 0 < A)
    (hk0 : 0 < k0) (h1112 : A > ρ + δ ∧ ρ + δ > (1 - θ) * (A - δ) + θ * n + δ)
    (hconc : StrictConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y) :
    PlannerOptimal ρ n δ u (fun x => A * x) k0 (fun t => k0 * Real.exp (akG A δ ρ θ * t))
        (fun t => (A - δ - n - akG A δ ρ θ) * (k0 * Real.exp (akG A δ ρ θ * t))) ∧
      ∀ c' k' w' R' : ℝ → ℝ,
        definition_8_2 ρ n δ u (fun x => A * x) (fun _ => A) k0 c' k' w' R' →
        PlannerOptimal ρ n δ u (fun x => A * x) k0 k' c' := by
  have hP := proposition_11_1 (n := n) hθ hA hk0 h1112 hconc hu
  obtain ⟨-, heq, huniq, -, -⟩ := hP
  obtain ⟨hg, hm⟩ := (equation_11_12 (n := n) hθ).1.mp h1112
  have hbound : A - δ - ρ < θ * (A - δ - n) := (ak_bounded_iff hθ).1.mpr hm
  have hbetter : ∀ k'' c'', PlannerFeasible n δ (fun x => A * x) k0 k'' c'' → ∀ ε > 0,
      ∀ᶠ T in atTop, household_objective ρ n u c'' T ≤ household_objective ρ n u
        (fun t => (A - δ - n - akG A δ ρ θ) * (k0 * Real.exp (akG A δ ρ θ * t))) T + ε :=
    fun k'' c'' hf ε hε => ak_optimal (n := n) hθ hk0 hbound hconc.concaveOn hu hf.knonneg
      hf.cpos hf.ccont (fun t ht => by convert hf.resource t ht using 1; ring) hf.init ε hε
  have hfeas : ∀ c' k' w' R' : ℝ → ℝ,
      definition_8_2 ρ n δ u (fun x => A * x) (fun _ => A) k0 c' k' w' R' →
      PlannerFeasible n δ (fun x => A * x) k0 k' c' := by
    intro c' k' w' R' he
    have hf := he.household.1
    refine ⟨hf.init, fun t ht => (he.kpos t ht).le, hf.cpos, hf.ccont, fun t ht => ?_⟩
    convert hf.budget t ht using 1
    rw [he.rental t ht, he.wage t ht]
    ring
  refine ⟨⟨hfeas _ _ _ _ heq, hbetter⟩, fun c' k' w' R' he => ⟨hfeas _ _ _ _ he, ?_⟩⟩
  intro k'' c'' hf ε hε
  filter_upwards [hbetter k'' c'' hf ε hε, eventually_ge_atTop (0 : ℝ)] with T hT hT0
  have : household_objective ρ n u c' T = household_objective ρ n u
      (fun t => (A - δ - n - akG A δ ρ θ) * (k0 * Real.exp (akG A δ ρ θ * t))) T := by
    simp only [household_objective]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hT0] at hs
    simp only [(huniq c' k' w' R' he s hs.1).1]
  rw [this]
  exact hT

/-- Acemoglu, MS pp. 421–422: **growth is endogenous**. The growth rate `g* = (A − δ − ρ)/θ`
falls strictly with the discount rate `ρ` and rises strictly with the productivity `A`. -/
theorem ak_growth_comparative_statics {A δ ρ θ : ℝ} (hθ : 0 < θ) :
    StrictAnti (fun ρ' => akG A δ ρ' θ) ∧ StrictMono (fun A' => akG A' δ ρ θ) := by
  refine ⟨fun x y h => ?_, fun x y h => ?_⟩ <;>
  · simp only [akG]
    apply div_lt_div_of_pos_right _ hθ
    linarith

/-- Acemoglu, Exercise 11.2, MS p. 436: prove Proposition 11.2 (`proposition_11_2`). -/
theorem exercise_11_2 {A δ ρ θ n k0 : ℝ} {u : ℝ → ℝ} (hθ : 0 < θ) (hA : 0 < A)
    (hk0 : 0 < k0) (h1112 : A > ρ + δ ∧ ρ + δ > (1 - θ) * (A - δ) + θ * n + δ)
    (hconc : StrictConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y) :
    ∀ c' k' w' R' : ℝ → ℝ,
      definition_8_2 ρ n δ u (fun x => A * x) (fun _ => A) k0 c' k' w' R' →
      PlannerOptimal ρ n δ u (fun x => A * x) k0 k' c' :=
  (proposition_11_2 hθ hA hk0 h1112 hconc hu).2

/-- Acemoglu, Proposition 11.1, MS p. 422, a concrete instance (non-vacuity): log utility
(`θ = 1`), `A = 1/5`, `δ = 1/20`, `ρ = 1/20`, `n = 0`, `k₀ = 1` satisfy (11.12), with
`g* = 1/10`. -/
theorem proposition_11_1_instance :
    (1 / 5 : ℝ) > 1 / 20 + 1 / 20 ∧
      (1 / 20 : ℝ) + 1 / 20 > (1 - 1) * (1 / 5 - 1 / 20) + 1 * 0 + 1 / 20 ∧
      akG (1 / 5) (1 / 20) (1 / 20) 1 = 1 / 10 ∧
      definition_8_2 (1 / 20) 0 (1 / 20) Real.log (fun x => 1 / 5 * x) (fun _ => 1 / 5) 1
        (fun t => (1 / 5 - 1 / 20 - 0 - akG (1 / 5) (1 / 20) (1 / 20) 1) *
          (1 * Real.exp (akG (1 / 5) (1 / 20) (1 / 20) 1 * t)))
        (fun t => 1 * Real.exp (akG (1 / 5) (1 / 20) (1 / 20) 1 * t)) (fun _ => 0)
        (fun _ => 1 / 5) := by
  refine ⟨by norm_num, by norm_num, by unfold akG; norm_num, ?_⟩
  exact (proposition_11_1 (n := 0) (k0 := 1) one_pos (by norm_num) one_pos
    ⟨by norm_num, by norm_num⟩ ak_log_utility.1 ak_log_utility.2).2.1

end AKEquilibrium

section AKTaxes

/-- Acemoglu, (11.18)–(11.19), MS p. 423 (Exercise 11.5): with capital income taxed at rate `τ`,
the household's budget is (11.18) `ȧ = ((1 − τ)r − n)a + w − c`. With `r = A − δ`, `w = 0` and
`θ((1 − τ)(A − δ) − n) > (1 − τ)(A − δ) − ρ`, the household's optimal plan from `k₀ > 0` grows
at (11.19) `g = ((1 − τ)(A − δ) − ρ)/θ`, and it is the unique optimal plan. (The tax revenue
is not returned to the household, as in (11.18).) -/
theorem equation_11_18_11_19 {A δ ρ θ n τ k0 : ℝ} {u : ℝ → ℝ} (hθ : 0 < θ) (hk0 : 0 < k0)
    (hbound : (1 - τ) * (A - δ) - ρ < θ * ((1 - τ) * (A - δ) - n))
    (hconc : StrictConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y) :
    let g := ((1 - τ) * (A - δ) - ρ) / θ
    HouseholdOptimal ρ n u (fun _ => (1 - τ) * (A - δ)) (fun _ => 0) k0
      (fun t => k0 * Real.exp (g * t))
      (fun t => ((1 - τ) * (A - δ) - n - g) * (k0 * Real.exp (g * t))) ∧
    ∀ a c, HouseholdOptimal ρ n u (fun _ => (1 - τ) * (A - δ)) (fun _ => 0) k0 a c →
      ∀ t, 0 ≤ t → c t = c 0 * Real.exp (g * t) ∧ a t = k0 * Real.exp (g * t) := by
  intro g
  have hG : akG ((1 - τ) * (A - δ)) 0 ρ θ = g := by unfold akG; simp [g]
  have h := ak_household_optimal (A := (1 - τ) * (A - δ)) (δ := 0) (n := n) hθ hk0
    (by simpa using hbound) hconc.concaveOn hu
  simp only [sub_zero, hG] at h
  refine ⟨h, fun a c hac t ht => ?_⟩
  have hU := ak_household_unique (u' := fun y => y ^ (-θ)) continuous_const hconc hu hac h
  refine ⟨?_, (hU t ht).2⟩
  rw [(hU t ht).1, (hU 0 le_rfl).1]
  simp only [mul_zero, Real.exp_zero, mul_one]
  ring

/-- Acemoglu, (11.20), MS p. 423 (Exercise 11.5): with growth (11.19) the saving rate
`(k̇/k + n + δ)/A` is `((1 − τ)A − ρ + θn − (1 − τ − θ)δ)/(θA)`; its derivative in `τ` is
`−(A − δ)/(θA)`, so it is strictly decreasing in `τ` when `A > δ`. -/
theorem equation_11_20 {A δ ρ θ n : ℝ} (hθ : 0 < θ) (hA : 0 < A) :
    (∀ τ, (((1 - τ) * (A - δ) - ρ) / θ + n + δ) / A =
      ((1 - τ) * A - ρ + θ * n - (1 - τ - θ) * δ) / (θ * A)) ∧
    (∀ τ, HasDerivAt (fun τ => ((1 - τ) * A - ρ + θ * n - (1 - τ - θ) * δ) / (θ * A))
      (-(A - δ) / (θ * A)) τ) ∧
    (δ < A → StrictAnti fun τ => ((1 - τ) * A - ρ + θ * n - (1 - τ - θ) * δ) / (θ * A)) := by
  refine ⟨fun τ => by field_simp; ring, fun τ => ?_, fun hAδ τ1 τ2 h => ?_⟩
  · have := (((hasDerivAt_id' τ).const_mul (-(A - δ))).add_const
      (A - ρ + θ * n - (1 - θ) * δ)).div_const (θ * A)
    convert this using 1
    · funext x; ring
    · ring
  · simp only
    apply div_lt_div_of_pos_right _ (by positivity)
    nlinarith

/-- Acemoglu, MS p. 423: **income ratios diverge**. Two economies with tax rates `τ < τ′`,
otherwise identical (same `k₀ > 0`, `A > δ`, `θ > 0`) and on their balanced paths
`Y(τ, t) = e^{nt}Ak₀e^{g(τ)t}`, `g(τ) = ((1 − τ)(A − δ) − ρ)/θ`: `Y(τ′, t)/Y(τ, t) → 0`. -/
theorem equation_11_20_income_ratio {A δ ρ θ n τ τ' k0 : ℝ} (hθ : 0 < θ) (hA : 0 < A)
    (hAδ : δ < A) (hk0 : 0 < k0) (hτ : τ < τ') :
    Tendsto (fun t => (Real.exp (n * t) * (A * (k0 * Real.exp
      (((1 - τ') * (A - δ) - ρ) / θ * t)))) / (Real.exp (n * t) * (A * (k0 * Real.exp
      (((1 - τ) * (A - δ) - ρ) / θ * t))))) atTop (𝓝 0) := by
  have hgap : 0 < ((1 - τ) * (A - δ) - ρ) / θ - ((1 - τ') * (A - δ) - ρ) / θ := by
    rw [← sub_div]; apply div_pos _ hθ; nlinarith
  have e : ∀ t, (Real.exp (n * t) * (A * (k0 * Real.exp
      (((1 - τ') * (A - δ) - ρ) / θ * t)))) / (Real.exp (n * t) * (A * (k0 * Real.exp
      (((1 - τ) * (A - δ) - ρ) / θ * t)))) = Real.exp (-(((1 - τ) * (A - δ) - ρ) / θ -
        ((1 - τ') * (A - δ) - ρ) / θ) * t) := fun t => by
    rw [div_eq_iff (by positivity)]
    rw [show (((1 - τ') * (A - δ) - ρ) / θ * t) = -(((1 - τ) * (A - δ) - ρ) / θ -
      ((1 - τ') * (A - δ) - ρ) / θ) * t + ((1 - τ) * (A - δ) - ρ) / θ * t by ring,
      Real.exp_add]
    ring
  simp only [e]
  exact AKMM.ContinuousTime.mangasarian_exp_neg_tendsto hgap

/-- Acemoglu, MS p. 423: the claim `Y(τ′, t)/Y(τ, t) → 0` uses `A > δ` (it follows from (11.12)
when `ρ ≥ 0`). With `A = 1`, `δ = 2`, `ρ = 1`, `θ = 1`, `n = 0`, `k₀ = 1`, `τ = 0`, `τ′ = 1/2`
the ratio is `e^{t/2}` and does not tend to zero. -/
theorem equation_11_20_income_ratio_needs_A_gt_delta :
    ¬ Tendsto (fun t : ℝ => (Real.exp (0 * t) * (1 * (1 * Real.exp
      (((1 - 1 / 2) * (1 - 2) - 1) / 1 * t)))) / (Real.exp (0 * t) * (1 * (1 * Real.exp
      (((1 - 0) * (1 - 2) - 1) / 1 * t))))) atTop (𝓝 0) := by
  intro h
  have e : ∀ t : ℝ, (Real.exp (0 * t) * (1 * (1 * Real.exp
      (((1 - 1 / 2) * (1 - 2) - 1) / 1 * t)))) / (Real.exp (0 * t) * (1 * (1 * Real.exp
      (((1 - 0) * (1 - 2) - 1) / 1 * t)))) = Real.exp (t / 2) := fun t => by
    rw [div_eq_iff (by positivity)]
    simp only [zero_mul, Real.exp_zero, one_mul]
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [e] at h
  have h1 := h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨t, ht, ht0⟩ := (h1.and (eventually_ge_atTop (0 : ℝ))).exists
  have : 1 ≤ Real.exp (t / 2) := Real.one_le_exp (by linarith)
  linarith

/-- Acemoglu, Exercise 11.5, MS p. 437: derive (11.19) and (11.20) (`equation_11_18_11_19`,
`equation_11_20`): the growth rate under the tax and the saving rate it implies. -/
theorem exercise_11_5 {A δ ρ θ n τ : ℝ} (hθ : 0 < θ) (hA : 0 < A) :
    (((1 - τ) * (A - δ) - ρ) / θ + n + δ) / A =
      ((1 - τ) * A - ρ + θ * n - (1 - τ - θ) * δ) / (θ * A) :=
  (equation_11_20 (ρ := ρ) (n := n) hθ hA).1 τ

/-- Acemoglu, Exercise 11.7, MS pp. 437–438: with `A = 0.15`, `δ = 0.05`, `ρ = 0.02`, `θ = 3`,
the growth rates (11.19) at `τ = 0.2` and `τ′ = 0.4` are `0.02` and `1/75 ≈ 0.0133`; starting
from equal income, after 100 years `Y(τ)/Y(τ′) = e^{100(g − g′)} = e^{2/3} ∈ (1.94, 1.95)`. -/
theorem exercise_11_7 :
    ((1 - 0.2) * (0.15 - 0.05) - 0.02) / 3 = (0.02 : ℝ) ∧
      ((1 - 0.4) * (0.15 - 0.05) - 0.02) / 3 = (1 / 75 : ℝ) ∧
      Real.exp (((1 - 0.2) * (0.15 - 0.05) - 0.02) / 3 * 100) /
        Real.exp (((1 - 0.4) * (0.15 - 0.05) - 0.02) / 3 * 100) = Real.exp (2 / 3) ∧
      1.94 < Real.exp (2 / 3) ∧ Real.exp (2 / 3) < 1.95 := by
  have hx3 : Real.exp (2 / 3) ^ 3 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have hl := Real.exp_one_gt_d9
  have hu := Real.exp_one_lt_d9
  have hx0 : 0 < Real.exp (2 / 3) := Real.exp_pos _
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [← Real.exp_sub]; norm_num
  · by_contra h
    replace h := not_lt.mp h
    have : Real.exp (2 / 3) ^ 3 ≤ 1.94 ^ 3 := pow_le_pow_left₀ hx0.le h 3
    nlinarith
  · by_contra h
    replace h := not_lt.mp h
    have : (1.95 : ℝ) ^ 3 ≤ Real.exp (2 / 3) ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
    nlinarith

/-- Acemoglu, Exercise 11.11, MS p. 438, for §11.1: population growth does not affect the
equilibrium growth rate. For every `n` satisfying (11.12), every competitive equilibrium of the
AK economy has `c(t) = c(0)e^{g*t}` and `k(t) = k₀e^{g*t}` with `g* = (A − δ − ρ)/θ`, which does
not involve `n` (only the level `c(0) = (A − δ − n − g*)k₀` does). -/
theorem exercise_11_11_ak {A δ ρ θ n k0 : ℝ} {u : ℝ → ℝ} (hθ : 0 < θ) (hA : 0 < A)
    (hk0 : 0 < k0) (h1112 : A > ρ + δ ∧ ρ + δ > (1 - θ) * (A - δ) + θ * n + δ)
    (hconc : StrictConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y)
    {c' k' w' R' : ℝ → ℝ}
    (he : definition_8_2 ρ n δ u (fun x => A * x) (fun _ => A) k0 c' k' w' R') :
    ∀ t, 0 ≤ t → c' t = c' 0 * Real.exp (akG A δ ρ θ * t) ∧
      k' t = k0 * Real.exp (akG A δ ρ θ * t) := by
  obtain ⟨-, -, huniq, -, -⟩ := proposition_11_1 (n := n) hθ hA hk0 h1112 hconc hu
  intro t ht
  have h1 := huniq c' k' w' R' he t ht
  have h0 := huniq c' k' w' R' he 0 le_rfl
  simp only [mul_zero, Real.exp_zero, mul_one] at h0
  refine ⟨?_, h1.2.1⟩
  rw [h1.1, h0.1]
  ring

end AKTaxes

end Acemoglu.EndogenousGrowth

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Exercises 11.3, 11.4 and 11.6 (Acemoglu, variants of the AK model of §11.1)

Acemoglu, *Introduction to Modern Economic Growth*, §11.7, MS pp. 436–437.

* **Exercise 11.3**, `Y = AK + BL` (no population growth, `r = A − δ`, `w = B`). With
  `b = B/(A − δ)`, total wealth `x = k + b` follows the AK budget, so the equilibrium is
  `x(t) = (k₀ + b)e^{g*t}`, `k = x − b`, `c = (A − δ − g*)x` (`ak_ex113_x`, `ak_ex113_k`,
  `ak_ex113_c`):
  (1) it is a competitive equilibrium, and the unique one (`exercise_11_3_1`, via the
  household's optimum `exercise_11_3_household`);
  (2) consumption grows at `g*` from `t = 0` but capital does not: `k̇/k = g*x/k > g*`, strictly
  decreasing in `t` and tending to `g*` (`exercise_11_3_2`);
  (3) the labor share `B/(Ak + B)` falls strictly and tends to zero (`exercise_11_3_3`);
  (4) an unanticipated rise in `B` raises `c(0) = (A − δ − g*)(k(0) + B/(A − δ))` and leaves
  `g*` unchanged (`exercise_11_3_4`);
  (5) the equilibrium solves the optimal growth problem (`exercise_11_3_5`, AKMM `ak_optimal`).
* **Exercise 11.4**, CES `f(k) = A(1 + k^p)^{1/p}` with `p = (σ − 1)/σ` (`ak_ces`) and
  `f′(k) = A(1 + k^{−p})^{(1−p)/p}` (`ak_ces'`, `ak_ces_hasDerivAt`, `ak_ces'_eq`):
  (4) for `σ < 1` (`p < 0`) output per capita is at most `A`, every feasible path has bounded
  capital, and `f′(k) → 0` (`exercise_11_4_4`);
  (5) for `σ > 1` (`0 < p`) `f′(k) > A` and `f′(k) → A`, so along any Euler path
  `c(t) ≥ c(0)e^{(A−δ−ρ)t/θ}`: sustained growth when `A − δ > ρ` (`exercise_11_4_5`);
  (7) the capital share is `k^p/(1 + k^p)`, tending to `1` for `σ > 1` and to `0` for `σ < 1`
  (`exercise_11_4_7`);
  (8) with returns taxed at `τ` the asymptotic Euler growth rate is
  `((1 − τ)(A − δ) − ρ)/θ` (`exercise_11_4_8`).
* **Exercise 11.6**, `y = Ak^α`, log utility: the steady state
  `k*(α) = (αA/(ρ + δ))^{1/(1−α)}` (`exercise_11_6_steady_state`); as `α → 1⁻` the marginal
  product, hence the Euler growth rate, converges to the AK one at every `k`, and `k*(α) → ∞`
  when `A > ρ + δ` (`exercise_11_6_limit`).
-/

namespace Acemoglu.EndogenousGrowth

open MeasureTheory Filter Topology Set Acemoglu.NeoclassicalGrowth AKMM.Growth

section Exercise113

/-- Exercise 11.3: total wealth `x(t) = (k₀ + B/(A − δ))e^{g*t}` (capital plus the value of
labor income). -/
noncomputable def ak_ex113_x (A B δ ρ θ k0 t : ℝ) : ℝ :=
  (k0 + B / (A - δ)) * Real.exp (akG A δ ρ θ * t)

/-- Exercise 11.3: equilibrium capital `k(t) = x(t) − B/(A − δ)`. -/
noncomputable def ak_ex113_k (A B δ ρ θ k0 t : ℝ) : ℝ := ak_ex113_x A B δ ρ θ k0 t - B / (A - δ)

/-- Exercise 11.3: equilibrium consumption `c(t) = (A − δ − g*)x(t)`. -/
noncomputable def ak_ex113_c (A B δ ρ θ k0 t : ℝ) : ℝ :=
  (A - δ - 0 - akG A δ ρ θ) * ak_ex113_x A B δ ρ θ k0 t

/-- Acemoglu, Exercise 11.3(2), MS pp. 436–437: the household with `r = A − δ > 0`, wage
`w = B > 0`, no population growth, `θ > 0` and `θ(A − δ) > A − δ − ρ` maximises utility with
the plan `(ak_ex113_k, ak_ex113_c)` from `k₀ > 0`. -/
theorem exercise_11_3_household {A B δ ρ θ k0 : ℝ} {u : ℝ → ℝ} (hθ : 0 < θ) (hr : 0 < A - δ)
    (hB : 0 < B) (hk0 : 0 < k0) (hbound : A - δ - ρ < θ * (A - δ - 0))
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y) :
    HouseholdOptimal ρ 0 u (fun _ => A - δ) (fun _ => B) k0 (ak_ex113_k A B δ ρ θ k0)
      (ak_ex113_c A B δ ρ θ k0) := by
  set b := B / (A - δ) with hb
  have hb0 : 0 < b := div_pos hB hr
  have hx0 : 0 < k0 + b := by linarith
  have hAK := ak_household_optimal (n := 0) hθ hx0 hbound hconc hu
  have hbr : (A - δ) * b = B := by simp only [hb]; field_simp
  set g := akG A δ ρ θ
  have hm : 0 < A - δ - 0 - g := (ak_bounded_iff hθ).1.mp hbound
  have hkfun : ak_ex113_k A B δ ρ θ k0 = fun s => (k0 + b) * Real.exp (g * s) - b := rfl
  have hcfun : ak_ex113_c A B δ ρ θ k0 = fun s => (A - δ - 0 - g) * ((k0 + b) * Real.exp (g * s)) :=
    rfl
  refine ⟨⟨by simp [hkfun], by rw [hcfun]; exact hAK.1.cpos, by rw [hcfun]; exact hAK.1.ccont,
    fun t ht => ?_, ?_⟩, ?_⟩
  · have := (hAK.1.budget t ht).sub_const b
    rw [hkfun, hcfun]
    convert this using 1
    rw [← hbr]
    ring
  · refine household_npg_of_strict ?_
    have e : ∀ T, household_discount 0 (fun _ => A - δ) T * ak_ex113_k A B δ ρ θ k0 T =
        (k0 + b) * Real.exp (-(A - δ - 0 - g) * T) - b * Real.exp (-(A - δ - 0) * T) :=
      fun T => by
        rw [ak_discount_const]
        simp only [ak_ex113_k, ak_ex113_x]
        have : Real.exp (-(A - δ - 0) * T) * Real.exp (g * T) =
            Real.exp (-(A - δ - 0 - g) * T) := by rw [← Real.exp_add]; ring_nf
        rw [← this]; ring
    simp only [e]
    have h1 := (AKMM.ContinuousTime.mangasarian_exp_neg_tendsto hm).const_mul (k0 + b)
    have h2 := (AKMM.ContinuousTime.mangasarian_exp_neg_tendsto (ρ := A - δ - 0)
      (by linarith)).const_mul b
    simpa using h1.sub h2
  · intro a' c' hf ε hε
    refine hAK.2 (fun t => a' t + b) c' ⟨by simp [hf.init], hf.cpos, hf.ccont, fun t ht => ?_,
      fun η hη => ?_⟩ ε hε
    · have := (hf.budget t ht).add_const b
      convert this using 1
      rw [← hbr]
      ring
    · filter_upwards [hf.npg η hη] with T hT
      have := mul_nonneg (household_discount_pos 0 (fun _ => A - δ) T).le hb0.le
      nlinarith

/-- Acemoglu, Exercise 11.3(1)–(2), MS pp. 436–437: with `f(k) = Ak + B` (so `R = A`, `w = B`), the
path `(ak_ex113_c, ak_ex113_k)` is a competitive equilibrium (Definition 8.2) and every
competitive equilibrium coincides with it on `[0, ∞)`. -/
theorem exercise_11_3_1 {A B δ ρ θ k0 : ℝ} {u : ℝ → ℝ} (hθ : 0 < θ) (hr : 0 < A - δ)
    (hB : 0 < B) (hk0 : 0 < k0) (hg : 0 < akG A δ ρ θ) (hbound : A - δ - ρ < θ * (A - δ - 0))
    (hconc : StrictConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y) :
    definition_8_2 ρ 0 δ u (fun x => A * x + B) (fun _ => A) k0 (ak_ex113_c A B δ ρ θ k0)
        (ak_ex113_k A B δ ρ θ k0) (fun _ => B) (fun _ => A) ∧
      ∀ c' k' w' R' : ℝ → ℝ,
        definition_8_2 ρ 0 δ u (fun x => A * x + B) (fun _ => A) k0 c' k' w' R' →
        ∀ t, 0 ≤ t → c' t = ak_ex113_c A B δ ρ θ k0 t ∧ k' t = ak_ex113_k A B δ ρ θ k0 t := by
  have hopt := exercise_11_3_household hθ hr hB hk0 hbound hconc.concaveOn hu
  refine ⟨⟨fun t ht => ?_, fun _ _ => rfl, fun _ _ => by ring, hopt⟩, fun c' k' w' R' he t ht => ?_⟩
  · simp only [ak_ex113_k, ak_ex113_x]
    have : 1 ≤ Real.exp (akG A δ ρ θ * t) := Real.one_le_exp (by positivity)
    have hb0 : 0 < B / (A - δ) := div_pos hB hr
    nlinarith
  · have hR : ∀ t, 0 ≤ t → R' t = A := he.rental
    have hw : ∀ t, 0 ≤ t → w' t = B := fun t ht => by rw [he.wage t ht]; ring
    have hopt' : HouseholdOptimal ρ 0 u (fun _ => A - δ) (fun _ => B) k0 k' c' :=
      (ak_householdOptimal_congr (fun t ht => by simp only [hR t ht]) hw).1 he.household
    exact ak_household_unique (u' := fun y => y ^ (-θ)) continuous_const hconc hu hopt' hopt t ht

/-- Acemoglu, Exercise 11.3(2), MS p. 437: **transitional dynamics**. Consumption grows at `g*`
from `t = 0`, but the growth rate of capital `k̇/k = g*x/k` exceeds `g*`, falls strictly over
time and converges to `g*`. -/
theorem exercise_11_3_2 {A B δ ρ θ k0 : ℝ} (hr : 0 < A - δ) (hB : 0 < B) (hk0 : 0 < k0)
    (hg : 0 < akG A δ ρ θ) :
    (∀ t, HasDerivAt (ak_ex113_c A B δ ρ θ k0) (akG A δ ρ θ * ak_ex113_c A B δ ρ θ k0 t) t) ∧
    (∀ t, HasDerivAt (ak_ex113_k A B δ ρ θ k0) (akG A δ ρ θ * ak_ex113_x A B δ ρ θ k0 t) t) ∧
    (∀ t, 0 ≤ t → akG A δ ρ θ <
      akG A δ ρ θ * ak_ex113_x A B δ ρ θ k0 t / ak_ex113_k A B δ ρ θ k0 t) ∧
    StrictAntiOn (fun t => akG A δ ρ θ * ak_ex113_x A B δ ρ θ k0 t / ak_ex113_k A B δ ρ θ k0 t)
      (Ici 0) ∧
    Tendsto (fun t => akG A δ ρ θ * ak_ex113_x A B δ ρ θ k0 t / ak_ex113_k A B δ ρ θ k0 t)
      atTop (𝓝 (akG A δ ρ θ)) := by
  set g := akG A δ ρ θ
  set b := B / (A - δ) with hb
  have hb0 : 0 < b := div_pos hB hr
  have hxd : ∀ t, HasDerivAt (ak_ex113_x A B δ ρ θ k0) (g * ak_ex113_x A B δ ρ θ k0 t) t :=
    fun t => by
      have := ((hasDerivAt_id' t).const_mul g).exp.const_mul (k0 + b)
      convert this using 1
      · rfl
      · simp only [ak_ex113_x, hb]; ring
  have hk : ∀ t, 0 ≤ t → k0 ≤ ak_ex113_k A B δ ρ θ k0 t := fun t ht => by
    simp only [ak_ex113_k, ak_ex113_x]
    have : 1 ≤ Real.exp (g * t) := Real.one_le_exp (by positivity)
    nlinarith
  have hform : ∀ t, 0 ≤ t → g * ak_ex113_x A B δ ρ θ k0 t / ak_ex113_k A B δ ρ θ k0 t =
      g + g * b / ak_ex113_k A B δ ρ θ k0 t := fun t ht => by
    have hkp : 0 < ak_ex113_k A B δ ρ θ k0 t := lt_of_lt_of_le hk0 (hk t ht)
    field_simp
    simp only [ak_ex113_k]
    ring
  have hkmono : StrictMonoOn (ak_ex113_k A B δ ρ θ k0) (Ici 0) := fun s _ t _ hst => by
    simp only [ak_ex113_k, ak_ex113_x]
    have : Real.exp (g * s) < Real.exp (g * t) := Real.exp_lt_exp.mpr (by nlinarith)
    have : 0 < k0 + b := by linarith
    nlinarith
  have hktop : Tendsto (ak_ex113_k A B δ ρ θ k0) atTop atTop := by
    have h1 : Tendsto (fun t => Real.exp (g * t)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hg)
    have h2 := (h1.const_mul_atTop (by linarith : (0 : ℝ) < k0 + b)).atTop_add
      (tendsto_const_nhds (x := -b))
    refine h2.congr fun t => ?_
    simp only [ak_ex113_k, ak_ex113_x, hb]
    ring
  refine ⟨fun t => ?_, fun t => (hxd t).sub_const b, fun t ht => ?_,
    fun s hs t ht hst => ?_, ?_⟩
  · have := (hxd t).const_mul (A - δ - 0 - g)
    exact this.congr_deriv (show _ = g * ((A - δ - 0 - g) * ak_ex113_x A B δ ρ θ k0 t) by ring)
  · have hkp : 0 < ak_ex113_k A B δ ρ θ k0 t := lt_of_lt_of_le hk0 (hk t ht)
    rw [hform t ht]
    have := div_pos (mul_pos hg hb0) hkp
    linarith
  · have hsp : 0 < ak_ex113_k A B δ ρ θ k0 s := lt_of_lt_of_le hk0 (hk s hs)
    simp only
    rw [hform s hs, hform t ht]
    have := div_lt_div_of_pos_left (mul_pos hg hb0) hsp (hkmono hs ht hst)
    linarith
  · have h := (tendsto_const_nhds (x := g * b)).div_atTop hktop
    have h2 := (tendsto_const_nhds (x := g)).add h
    rw [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using (hform t ht).symm

/-- Acemoglu, Exercise 11.3(3), MS p. 437: **the labor share** `wL/Y = B/(Ak + B)` falls
strictly over time and tends to zero. -/
theorem exercise_11_3_3 {A B δ ρ θ k0 : ℝ} (hA : 0 < A) (hr : 0 < A - δ) (hB : 0 < B)
    (hk0 : 0 < k0) (hg : 0 < akG A δ ρ θ) :
    StrictAntiOn (fun t => B / (A * ak_ex113_k A B δ ρ θ k0 t + B)) (Ici 0) ∧
      Tendsto (fun t => B / (A * ak_ex113_k A B δ ρ θ k0 t + B)) atTop (𝓝 0) := by
  set g := akG A δ ρ θ
  set b := B / (A - δ) with hb
  have hb0 : 0 < b := div_pos hB hr
  have hk : ∀ t, 0 ≤ t → k0 ≤ ak_ex113_k A B δ ρ θ k0 t := fun t ht => by
    simp only [ak_ex113_k, ak_ex113_x]
    have : 1 ≤ Real.exp (g * t) := Real.one_le_exp (by positivity)
    nlinarith
  refine ⟨fun s hs t ht hst => ?_, ?_⟩
  · have hsp : 0 < ak_ex113_k A B δ ρ θ k0 s := lt_of_lt_of_le hk0 (hk s hs)
    have hlt : ak_ex113_k A B δ ρ θ k0 s < ak_ex113_k A B δ ρ θ k0 t := by
      simp only [ak_ex113_k, ak_ex113_x]
      have : Real.exp (g * s) < Real.exp (g * t) := Real.exp_lt_exp.mpr (by nlinarith)
      have : 0 < k0 + b := by linarith
      nlinarith
    simp only
    apply div_lt_div_of_pos_left hB (by positivity)
    nlinarith
  · have h1 : Tendsto (fun t => Real.exp (g * t)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hg)
    have h2 : Tendsto (fun t => A * ak_ex113_k A B δ ρ θ k0 t + B) atTop atTop := by
      have := ((h1.const_mul_atTop (by positivity : (0 : ℝ) < A * (k0 + b))).atTop_add
        (tendsto_const_nhds (x := B - A * b)))
      refine this.congr fun t => ?_
      simp only [ak_ex113_k, ak_ex113_x, hb]
      ring
    exact (tendsto_const_nhds (x := B)).div_atTop h2

/-- Acemoglu, Exercise 11.3(4), MS p. 437: **an unanticipated increase in `B`** raises initial
consumption `c(0) = (A − δ − g*)(k₀ + B/(A − δ))` (consumption jumps) and leaves the growth
rate `g* = (A − δ − ρ)/θ`, which does not involve `B`, unchanged. -/
theorem exercise_11_3_4 {A B B' δ ρ θ k0 : ℝ} (hθ : 0 < θ) (hr : 0 < A - δ)
    (hbound : A - δ - ρ < θ * (A - δ - 0)) (hBB : B < B') :
    ak_ex113_c A B δ ρ θ k0 0 < ak_ex113_c A B' δ ρ θ k0 0 ∧
      ∀ t, ak_ex113_c A B' δ ρ θ k0 t =
        ak_ex113_c A B' δ ρ θ k0 0 * Real.exp (akG A δ ρ θ * t) := by
  have hm : 0 < A - δ - 0 - akG A δ ρ θ := (ak_bounded_iff hθ).1.mp hbound
  refine ⟨?_, fun t => ?_⟩
  · simp only [ak_ex113_c, ak_ex113_x, mul_zero, Real.exp_zero, mul_one]
    have : B / (A - δ) < B' / (A - δ) := div_lt_div_of_pos_right hBB hr
    nlinarith
  · simp only [ak_ex113_c, ak_ex113_x, mul_zero, Real.exp_zero, mul_one]
    ring

/-- Acemoglu, Exercise 11.3(5), MS p. 437: **the equilibrium is Pareto optimal**: it solves the
optimal growth problem with `f(k) = Ak + B`. Total wealth `k + B/(A − δ)` of any feasible path
follows the AK resource constraint, so AKMM `ak_optimal` applies. -/
theorem exercise_11_3_5 {A B δ ρ θ k0 : ℝ} {u : ℝ → ℝ} (hθ : 0 < θ) (hr : 0 < A - δ)
    (hB : 0 < B) (hk0 : 0 < k0) (hg : 0 < akG A δ ρ θ) (hbound : A - δ - ρ < θ * (A - δ - 0))
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y) :
    PlannerOptimal ρ 0 δ u (fun x => A * x + B) k0 (ak_ex113_k A B δ ρ θ k0)
      (ak_ex113_c A B δ ρ θ k0) := by
  set b := B / (A - δ) with hb
  have hb0 : 0 < b := div_pos hB hr
  have hbr : (A - δ) * b = B := by simp only [hb]; field_simp
  have hopt := exercise_11_3_household hθ hr hB hk0 hbound hconc hu
  refine ⟨⟨hopt.1.init, fun t ht => ?_, hopt.1.cpos, hopt.1.ccont, fun t ht => ?_⟩,
    fun k' c' hf ε hε => ?_⟩
  · simp only [ak_ex113_k, ak_ex113_x]
    have : 1 ≤ Real.exp (akG A δ ρ θ * t) := Real.one_le_exp (by positivity)
    nlinarith
  · convert hopt.1.budget t ht using 1
    ring
  · have := ak_optimal (n := 0) (k0 := k0 + b) (k' := fun t => k' t + b) hθ (by linarith) hbound
      hconc hu (fun t ht => by linarith [hf.knonneg t ht]) hf.cpos hf.ccont (fun t ht => by
        have := (hf.resource t ht).add_const b
        convert this using 1
        rw [← hbr]
        ring) (by simp [hf.init]) ε hε
    exact this

end Exercise113

section Exercise114

/-- Exercise 11.4: the CES technology per worker, `f(k) = A(1 + k^p)^{1/p}`,
`p = (σ − 1)/σ`. -/
noncomputable def ak_ces (A p k : ℝ) : ℝ := A * (1 + k ^ p) ^ (1 / p)

/-- Exercise 11.4: the CES marginal product `f′(k) = A(1 + k^{−p})^{(1−p)/p}`. -/
noncomputable def ak_ces' (A p k : ℝ) : ℝ := A * (1 + k ^ (-p)) ^ ((1 - p) / p)

/-- The CES marginal product equals `A(1 + k^p)^{1/p − 1}k^{p−1}`. -/
theorem ak_ces'_eq {A p k : ℝ} (hp : p ≠ 0) (hk : 0 < k) :
    ak_ces' A p k = A * (1 + k ^ p) ^ (1 / p - 1) * k ^ (p - 1) := by
  have hkp : 0 < k ^ p := Real.rpow_pos_of_pos hk p
  have h1 : 1 + k ^ (-p) = (1 + k ^ p) * k ^ (-p) := by
    rw [Real.rpow_neg hk.le]; field_simp; ring
  have h2 : (k ^ (-p)) ^ ((1 - p) / p) = k ^ (p - 1) := by
    rw [← Real.rpow_mul hk.le]; congr 1; field_simp; ring
  rw [ak_ces', h1, Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos hk _).le, h2,
    show (1 - p) / p = 1 / p - 1 by field_simp]
  ring

/-- Exercise 11.4: `f(k) = A(1 + k^p)^{1/p}` has derivative `ak_ces' A p k` at `k > 0`. -/
theorem ak_ces_hasDerivAt {A p k : ℝ} (hp : p ≠ 0) (hk : 0 < k) :
    HasDerivAt (ak_ces A p) (ak_ces' A p k) k := by
  have hkp : 0 < k ^ p := Real.rpow_pos_of_pos hk p
  have hin : HasDerivAt (fun x => 1 + x ^ p) (p * k ^ (p - 1)) k :=
    (Real.hasDerivAt_rpow_const (Or.inl hk.ne')).const_add 1
  have h := (hin.rpow_const (p := 1 / p) (Or.inl (by positivity))).const_mul A
  rw [ak_ces'_eq hp hk]
  refine h.congr_deriv ?_
  field_simp

/-- Acemoglu, Exercise 11.4(4), MS p. 437: **for `σ < 1` sustained growth is impossible**. With
`p < 0` and `A > 0`: output per capita is at most `A`; every feasible path of the optimal growth
problem with `n + δ > 0` has `k(t) ≤ max(k₀, A/(n + δ))`; and `f′(k) → 0` as `k → ∞`. -/
theorem exercise_11_4_4 {A p n δ k0 : ℝ} (hA : 0 < A) (hp : p < 0) (hnδ : 0 < n + δ) :
    (∀ k, 0 ≤ k → ak_ces A p k ≤ A) ∧
    (∀ k c : ℝ → ℝ, PlannerFeasible n δ (ak_ces A p) k0 k c →
      ∀ t, 0 ≤ t → k t ≤ max k0 (A / (n + δ))) ∧
    Tendsto (ak_ces' A p) atTop (𝓝 0) := by
  have hbound : ∀ k, 0 ≤ k → ak_ces A p k ≤ A := fun k hk => by
    have h0 : 0 ≤ k ^ p := Real.rpow_nonneg hk p
    have : (1 + k ^ p) ^ (1 / p) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by rw [one_div]; exact
        (inv_neg''.mpr hp).le)
    unfold ak_ces
    nlinarith
  refine ⟨hbound, fun k c hf t ht => ?_, ?_⟩
  · set d := n + δ
    set φ : ℝ → ℝ := fun s => Real.exp (d * s) * (k s - A / d) with hφ
    have hφd : ∀ s, 0 ≤ s → HasDerivAt φ (Real.exp (d * s) * (ak_ces A p (k s) - A - c s)) s :=
      fun s hs => by
        have := (((hasDerivAt_id' s).const_mul d).exp).mul ((hf.resource s hs).sub_const (A / d))
        convert this using 1
        field_simp
        ring
    have hanti : AntitoneOn φ (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun s hs => (hφd s hs).continuousAt.continuousWithinAt)
        (fun s hs => by
          rw [interior_Ici] at hs
          exact (hφd s (le_of_lt hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
      rw [interior_Ici] at hs
      rw [(hφd s hs.le).deriv]
      have := hbound (k s) (hf.knonneg s hs.le)
      have := hf.cpos s hs.le
      have hE : 0 < Real.exp (d * s) := Real.exp_pos _
      nlinarith
    have h := hanti self_mem_Ici ht ht
    simp only [hφ, mul_zero, Real.exp_zero, one_mul, hf.init] at h
    have hE : 1 ≤ Real.exp (d * t) := Real.one_le_exp (by positivity)
    rcases le_total k0 (A / d) with h' | h'
    · rw [max_eq_right h']
      by_contra hc
      push Not at hc
      nlinarith
    · rw [max_eq_left h']
      by_contra hc
      push Not at hc
      nlinarith
  · have h1 : Tendsto (fun k : ℝ => 1 + k ^ (-p)) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 (tendsto_rpow_atTop (by linarith))
    have hneg : 0 < -((1 - p) / p) := by
      rw [neg_pos]; exact div_neg_of_pos_of_neg (by linarith) hp
    have h2 := (tendsto_rpow_neg_atTop hneg).comp h1
    simp only [neg_neg] at h2
    have h3 := h2.const_mul A
    rw [mul_zero] at h3
    exact h3

/-- Acemoglu, Exercise 11.4(5), MS p. 437: **for `σ > 1` growth is sustained**. With `0 < p`
(`σ > 1`) and `A > 0`, `f′(k) > A` for every `k > 0` and `f′(k) → A` as `k → ∞`; hence along
any path satisfying the Euler equation `ċ = c(f′(k) − δ − ρ)/θ` (`θ > 0`),
`c(t) ≥ c(0)e^{(A−δ−ρ)t/θ}`, which grows without bound when `A − δ > ρ`. -/
theorem exercise_11_4_5 {A p δ ρ θ : ℝ} (hA : 0 < A) (hp : 0 < p) (hp1 : p < 1)
    (hθ : 0 < θ) :
    (∀ k, 0 < k → A < ak_ces' A p k) ∧ Tendsto (ak_ces' A p) atTop (𝓝 A) ∧
    ∀ k c : ℝ → ℝ, (∀ t, 0 ≤ t → 0 < k t) → (∀ t, 0 ≤ t → 0 < c t) →
      (∀ t, 0 ≤ t → HasDerivAt c (c t * ((ak_ces' A p (k t) - δ - ρ) / θ)) t) →
      ∀ t, 0 ≤ t → c 0 * Real.exp (akG A δ ρ θ * t) ≤ c t := by
  have hgt : ∀ k, 0 < k → A < ak_ces' A p k := fun k hk => by
    have : 1 < (1 + k ^ (-p)) ^ ((1 - p) / p) :=
      Real.one_lt_rpow (by linarith [Real.rpow_pos_of_pos hk (-p)]) (div_pos (by linarith) hp)
    unfold ak_ces'
    nlinarith
  refine ⟨hgt, ?_, fun k c hk hc hcd t ht => ?_⟩
  · have h1 : Tendsto (fun k : ℝ => 1 + k ^ (-p)) atTop (𝓝 (1 + 0)) :=
      (tendsto_rpow_neg_atTop hp).const_add 1
    rw [add_zero] at h1
    have h2 := ((Real.continuousAt_rpow_const 1 ((1 - p) / p) (Or.inl one_ne_zero)).tendsto.comp
      h1).const_mul A
    rw [Real.one_rpow, mul_one] at h2
    exact h2
  · set g := akG A δ ρ θ
    set φ : ℝ → ℝ := fun s => c s * Real.exp (-g * s) with hφ
    have hφd : ∀ s, 0 ≤ s → HasDerivAt φ (c s * Real.exp (-g * s) *
        ((ak_ces' A p (k s) - δ - ρ) / θ - g)) s := fun s hs => by
      have := (hcd s hs).mul ((hasDerivAt_id' s).const_mul (-g)).exp
      convert this using 1
      ring
    have hmono : MonotoneOn φ (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s hs => (hφd s hs).continuousAt.continuousWithinAt)
        (fun s hs => by
          rw [interior_Ici] at hs
          exact (hφd s (le_of_lt hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
      rw [interior_Ici] at hs
      rw [(hφd s hs.le).deriv]
      have h1 := hgt (k s) (hk s hs.le)
      have h2 : 0 ≤ (ak_ces' A p (k s) - δ - ρ) / θ - g := by
        simp only [g, akG]
        rw [← sub_div]
        exact div_nonneg (by linarith) hθ.le
      have := hc s hs.le
      positivity
    have h := hmono self_mem_Ici ht ht
    simp only [hφ, mul_zero, Real.exp_zero, mul_one] at h
    have hE : 0 < Real.exp (g * t) := Real.exp_pos _
    have : c t * Real.exp (-g * t) * Real.exp (g * t) = c t := by
      rw [mul_assoc, ← Real.exp_add]; simp
    nlinarith

/-- Acemoglu, Exercise 11.4(7), MS p. 437: **the capital share** `kf′(k)/f(k)` equals
`k^p/(1 + k^p)`; it tends to `1` for `σ > 1` (`p > 0`) and to `0` for `σ < 1` (`p < 0`). -/
theorem exercise_11_4_7 {A p : ℝ} (hA : 0 < A) (hp : p ≠ 0) :
    (∀ k, 0 < k → k * ak_ces' A p k / ak_ces A p k = k ^ p / (1 + k ^ p)) ∧
    (0 < p → Tendsto (fun k : ℝ => k ^ p / (1 + k ^ p)) atTop (𝓝 1)) ∧
    (p < 0 → Tendsto (fun k : ℝ => k ^ p / (1 + k ^ p)) atTop (𝓝 0)) := by
  refine ⟨fun k hk => ?_, fun hp' => ?_, fun hp' => ?_⟩
  · have hkp : 0 < k ^ p := Real.rpow_pos_of_pos hk p
    have h1 : 0 < 1 + k ^ p := by linarith
    rw [ak_ces'_eq hp hk, ak_ces, Real.rpow_sub_one h1.ne', Real.rpow_sub_one hk.ne']
    have : 0 < (1 + k ^ p) ^ (1 / p) := Real.rpow_pos_of_pos h1 _
    field_simp
  · have h1 : Tendsto (fun k : ℝ => k ^ p) atTop atTop := tendsto_rpow_atTop hp'
    have h2 : Tendsto (fun k : ℝ => 1 - (1 + k ^ p)⁻¹) atTop (𝓝 (1 - 0)) :=
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 h1)).const_sub 1
    rw [sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    have : 0 < 1 + k ^ p := by linarith [Real.rpow_pos_of_pos hk p]
    field_simp
    ring
  · have h1 : Tendsto (fun k : ℝ => k ^ p) atTop (𝓝 0) := by
      simpa using tendsto_rpow_neg_atTop (y := -p) (by linarith)
    have h2 : Tendsto (fun k : ℝ => k ^ p / (1 + k ^ p)) atTop (𝓝 (0 / (1 + 0))) :=
      h1.div (h1.const_add 1) (by norm_num)
    rw [add_zero, zero_div] at h2
    exact h2

/-- Acemoglu, Exercise 11.4(8), MS p. 437: with returns to capital taxed at rate `τ`, the
Euler growth rate `((1 − τ)(f′(k) − δ) − ρ)/θ` tends, as `k → ∞` and for `σ > 1`, to the AK
rate `((1 − τ)(A − δ) − ρ)/θ`. -/
theorem exercise_11_4_8 {A p δ ρ θ τ : ℝ} (hA : 0 < A) (hp : 0 < p) (hp1 : p < 1) (hθ : 0 < θ) :
    Tendsto (fun k => ((1 - τ) * (ak_ces' A p k - δ) - ρ) / θ) atTop
      (𝓝 (((1 - τ) * (A - δ) - ρ) / θ)) := by
  have h := (exercise_11_4_5 (δ := δ) (ρ := ρ) hA hp hp1 hθ).2.1
  exact (((h.sub_const δ).const_mul (1 - τ)).sub_const ρ).div_const θ

end Exercise114

section Exercise116

/-- Acemoglu, Exercise 11.6, MS p. 437: with `y = Ak^α` (`0 < α < 1`) and log utility, the
Euler equation `ċ/c = αAk^{α−1} − δ − ρ` vanishes at `k*(α) = (αA/(ρ + δ))^{1/(1−α)}`. -/
theorem exercise_11_6_steady_state {A δ ρ α : ℝ} (hA : 0 < A) (hρδ : 0 < ρ + δ) (hα0 : 0 < α)
    (hα1 : α < 1) :
    α * A * ((α * A / (ρ + δ)) ^ (1 / (1 - α))) ^ (α - 1) = ρ + δ := by
  have hb : 0 < α * A / (ρ + δ) := by positivity
  rw [← Real.rpow_mul hb.le, show 1 / (1 - α) * (α - 1) = -1 by
    field_simp [show (1 - α) ≠ 0 by linarith]; ring, Real.rpow_neg_one]
  field_simp

/-- Acemoglu, Exercise 11.6, MS p. 437 ("as `α → 1` the equilibrium path approaches that of the
AK economy"), the parts formalised: as `α → 1⁻`, at every `k > 0` the marginal product
`αAk^{α−1}` (hence the Euler growth rate) tends to the AK value `A`; and if `A > ρ + δ` the
steady state `k*(α)` tends to `+∞`, so in the limit there is no steady state and growth is
sustained, as in the AK model. -/
theorem exercise_11_6_limit {A δ ρ : ℝ} (hρδ : 0 < ρ + δ) (hAK : ρ + δ < A) :
    (∀ k, 0 < k → Tendsto (fun α => α * A * k ^ (α - 1)) (𝓝[<] 1) (𝓝 A)) ∧
    Tendsto (fun α => (α * A / (ρ + δ)) ^ (1 / (1 - α))) (𝓝[<] 1) atTop := by
  refine ⟨fun k hk => ?_, ?_⟩
  · have hc : ContinuousAt (fun α => α * A * k ^ (α - 1)) 1 :=
      (continuousAt_id.mul continuousAt_const).mul
        ((Real.continuousAt_const_rpow hk.ne').comp (continuousAt_id.sub continuousAt_const))
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
    simpa using this
  · set q := (1 + A / (ρ + δ)) / 2 with hq
    have hAρ : 1 < A / (ρ + δ) := by rw [one_lt_div hρδ]; exact hAK
    have hq1 : 1 < q := by simp only [hq]; linarith
    have hqA : q < A / (ρ + δ) := by simp only [hq]; linarith
    have hbase : ∀ᶠ α in 𝓝[<] (1 : ℝ), q ≤ α * A / (ρ + δ) := by
      have hc : ContinuousAt (fun α : ℝ => α * A / (ρ + δ)) 1 := by fun_prop
      have := hc.tendsto.eventually (eventually_ge_nhds (by simpa using hqA))
      exact this.filter_mono nhdsWithin_le_nhds
    have hexp : Tendsto (fun α : ℝ => 1 / (1 - α)) (𝓝[<] 1) atTop := by
      have h1 : Tendsto (fun α : ℝ => 1 - α) (𝓝[<] 1) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have : ContinuousAt (fun α : ℝ => 1 - α) 1 := by fun_prop
          simpa using this.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with α hα
          exact sub_pos.mpr (show α < 1 from hα)
      refine (tendsto_inv_nhdsGT_zero.comp h1).congr fun α => ?_
      simp only [Function.comp, one_div]
    have hlow := (tendsto_rpow_atTop_of_base_gt_one q hq1).comp hexp
    refine tendsto_atTop_mono' _ ?_ hlow
    filter_upwards [hbase, self_mem_nhdsWithin] with α hα hα1
    have hα1' : α < 1 := hα1
    exact Real.rpow_le_rpow (by linarith) hα
      (show (0 : ℝ) ≤ 1 / (1 - α) from div_nonneg zero_le_one (by linarith))

end Exercise116

end Acemoglu.EndogenousGrowth

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The AK model with physical and human capital (Acemoglu, §11.2)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 11, §11.2 (MS pp. 424–426).
Output `Y = F(K, H)` with `F` neoclassical (11.21); per capita assets `a` and human capital `h`,
with the flow budget (11.22) `ȧ = (r − n)a + wh − c − i_h` and accumulation (11.23)
`ḣ = i_h − δ_h h`. The book dilutes `a` by `n` but not `h`; we carry a general dilution rate
`n_h` of human capital (`n_h = 0` as printed, `n_h = n` when `h = H/L` with
`Ḣ = I_H − δ_h H`). Investment `i_h` is unrestricted in sign, and at `t = 0` the household may
split its total wealth `x₀ = a(0⁻) + h(0⁻)` freely between the two assets (the **instantaneous
jump convention**: only `a(0) + h(0) = x₀` is fixed, so "any initial condition" means any
`x₀ > 0`).

* (11.24): factor prices `R = f′(k)`, `w = f(k) − kf′(k)` with `k = K/H`
  (`equation_11_24`, from AKMM `market_firm_marginal_products`).
* `f′` strictly decreasing makes `f` strictly concave (`akh_strictConcaveOn`), the wage
  `f − kf′` strictly increasing (`akh_wage_strictMono`) and `f′ − (f − kf′)` strictly
  decreasing (`akh_psi_strictAnti`); hence (11.26) has a unique root `k*`, which exists under
  Inada-type limits (`equation_11_26`).
* The household: `AKHFeasible`, `AKHOptimal`; the current-value Hamiltonian
  (`akh_hamiltonian`, `akh_hamiltonian_derivs`) and its conditions (11.25):
  `μ_a = μ_h`, `w − δ_h − n_h = r − n`, `ċ/c = (r − ρ)/θ` (`equation_11_25`, `exercise_11_8`).
* **No arbitrage** (proved directly, by a smooth bump perturbation of the portfolio): at any
  household optimum with continuous prices and `h > 0`, the two returns are equal at every
  `t ≥ 0` (`akh_returns_equal`). With equal returns total wealth `a + h` follows the one-asset
  budget (`akh_total_wealth`).
* The balanced path from `x₀` is optimal at the constant prices (`akh_candidate_optimal`).
* `AKHEquilibrium`; **Proposition 11.3**: under (11.26) and
  `f′(k*) > ρ + δ_k > (1 − θ)(f′(k*) − δ_k) + nθ + δ_k` (the printed `δ` is `δ_k`), there is
  an equilibrium in which `c`, `a`, `h` and output grow at `g* = (f′(k*) − δ_k − ρ)/θ > 0` from
  any `x₀ > 0`, it is the **unique** equilibrium, `k(t) = k*` for all `t ≥ 0`, and the capital
  share is constant (`proposition_11_3`; `exercise_11_9`).
-/

namespace Acemoglu.EndogenousGrowth

open MeasureTheory Filter Topology Set Acemoglu.NeoclassicalGrowth AKMM.Growth

section AKHFirms

/-- Acemoglu, (11.24), MS p. 424: with `F` homogeneous of degree one and `f(k) = F(k, 1)`
differentiable at `k = K/H`, the rental rate is `R = F_K = f′(k)` and the wage per unit of human
capital is `w = F_H = f(k) − kf′(k)`. From AKMM `market_firm_marginal_products`. -/
theorem equation_11_24 {F : ℝ → ℝ → ℝ}
    (hcrs : ∀ l > 0, ∀ K N, F (l * K) (l * N) = l * F K N) {K H f'k : ℝ} (hH : 0 < H)
    (hf : HasDerivAt (fun k => F k 1) f'k (K / H)) :
    F K H = H * F (K / H) 1 ∧ HasDerivAt (fun x => F x H) f'k K ∧
      HasDerivAt (fun x => F K x) (F (K / H) 1 - K / H * f'k) H :=
  AKMM.ContinuousTime.market_firm_marginal_products hcrs hH hf

/-- A function with strictly decreasing derivative on `(0, ∞)` is strictly concave there. -/
theorem akh_strictConcaveOn {f f' : ℝ → ℝ} (hfd : ∀ k, 0 < k → HasDerivAt f (f' k) k)
    (hanti : StrictAntiOn f' (Ioi 0)) : StrictConcaveOn ℝ (Ioi 0) f := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi 0)
    (fun y hy => (hfd y hy).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioi]
  intro x hx y hy hxy
  rw [(hfd x hx).deriv, (hfd y hy).deriv]
  exact hanti hx hy hxy

/-- Acemoglu, MS p. 425 ("the right-hand side is increasing"): the wage `f(k) − kf′(k)` is
strictly increasing in `k` when `f′` is strictly decreasing. -/
theorem akh_wage_strictMono {f f' : ℝ → ℝ} (hfd : ∀ k, 0 < k → HasDerivAt f (f' k) k)
    (hanti : StrictAntiOn f' (Ioi 0)) : StrictMonoOn (fun k => f k - k * f' k) (Ioi 0) := by
  intro k1 hk1 k2 hk2 h12
  have hs := RamseyCassKoopmans.concave_support (akh_strictConcaveOn hfd hanti).concaveOn hk2 hk1
    (hfd k2 hk2)
  have h2 := hanti hk1 hk2 h12
  have h3 : 0 < k1 * (f' k1 - f' k2) := mul_pos hk1 (by linarith)
  simp only
  nlinarith

/-- Acemoglu, MS p. 425 ("the left-hand side is decreasing in `k`, while the right-hand side is
increasing"): `ψ(k) = f′(k) − (f(k) − kf′(k))` is strictly decreasing. -/
theorem akh_psi_strictAnti {f f' : ℝ → ℝ} (hfd : ∀ k, 0 < k → HasDerivAt f (f' k) k)
    (hanti : StrictAntiOn f' (Ioi 0)) :
    StrictAntiOn (fun k => f' k - (f k - k * f' k)) (Ioi 0) := by
  intro k1 hk1 k2 hk2 h12
  have := hanti hk1 hk2 h12
  have := akh_wage_strictMono hfd hanti hk1 hk2 h12
  simp only at *
  linarith

/-- Acemoglu, (11.26), MS p. 425: **the effective capital–labor ratio `k*`**. With `f′`
strictly decreasing and continuous, `ψ(k) = f′(k) − (f(k) − kf′(k)) → +∞` as `k → 0⁺` and
`→ −∞` as `k → ∞` (Inada-type conditions), the equation
`f′(k) − δ_k − n = f(k) − kf′(k) − δ_h − n_h` has exactly one positive root. -/
theorem equation_11_26 {f f' : ℝ → ℝ} {n nh δk δh : ℝ}
    (hfd : ∀ k, 0 < k → HasDerivAt f (f' k) k) (hanti : StrictAntiOn f' (Ioi 0))
    (hf'c : ContinuousOn f' (Ioi 0))
    (hlo : Tendsto (fun k => f' k - (f k - k * f' k)) (𝓝[>] 0) atTop)
    (hhi : Tendsto (fun k => f' k - (f k - k * f' k)) atTop atBot) :
    ∃! k, 0 < k ∧ f' k - δk - n = f k - k * f' k - δh - nh := by
  set C := δk + n - δh - nh
  set ψ := fun k => f' k - (f k - k * f' k) with hψ
  have hiff : ∀ k, (f' k - δk - n = f k - k * f' k - δh - nh) ↔ ψ k = C := fun k => by
    simp only [hψ, C]; constructor <;> intro h <;> linarith
  simp only [hiff]
  have hfc : ContinuousOn f (Ioi 0) := fun y hy => (hfd y hy).continuousAt.continuousWithinAt
  have hψc : ContinuousOn ψ (Ioi 0) :=
    hf'c.sub (hfc.sub (continuousOn_id.mul hf'c))
  obtain ⟨k1, hk1C, hk1⟩ := ((hlo.eventually (eventually_ge_atTop C)).and
    self_mem_nhdsWithin).exists
  obtain ⟨k2, hk2C, hk2⟩ := ((hhi.eventually (eventually_le_atBot C)).and
    (eventually_ge_atTop (k1 + 1))).exists
  have hk1' : (0 : ℝ) < k1 := hk1
  have hsub : Icc k1 k2 ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le hk1' hx.1
  obtain ⟨k, hk, hkC⟩ := intermediate_value_Icc' (by linarith) (hψc.mono hsub) ⟨hk2C, hk1C⟩
  refine ⟨k, ⟨hsub hk, hkC⟩, fun k' ⟨hk', hk'C⟩ => ?_⟩
  exact (akh_psi_strictAnti hfd hanti).injOn hk' (hsub hk) (show ψ k' = ψ k by rw [hk'C, hkC])

end AKHFirms

section AKHHousehold

/-- Acemoglu, (11.22)–(11.23), MS p. 424: a feasible plan of the household with physical
assets `a`, human capital `h ≥ 0`, consumption `c > 0` and human-capital investment `i_h`. The
budget is `ȧ = (r − n)a + wh − c − i_h`, human capital follows `ḣ = i_h − (δ_h + n_h)h`
(`n_h = 0` as printed), the no-Ponzi-game condition (11.3) applies to `a`, and only total
initial wealth `a(0) + h(0) = x₀` is given (the jump convention). -/
structure AKHFeasible (n nh δh : ℝ) (r w : ℝ → ℝ) (x0 : ℝ) (a h c ih : ℝ → ℝ) : Prop where
  init : a 0 + h 0 = x0
  hnonneg : ∀ t, 0 ≤ t → 0 ≤ h t
  cpos : ∀ t, 0 ≤ t → 0 < c t
  ccont : ContinuousOn c (Ici 0)
  budget : ∀ t, 0 ≤ t → HasDerivAt a ((r t - n) * a t + w t * h t - c t - ih t) t
  human : ∀ t, 0 ≤ t → HasDerivAt h (ih t - (δh + nh) * h t) t
  npg : ∀ η > 0, ∀ᶠ T in atTop, -η ≤ household_discount n r T * a T

/-- Acemoglu, §11.2, MS p. 424: the plan maximises (11.1) subject to (11.3), (11.22), (11.23)
(catching-up optimality against every feasible plan from the same total wealth `x₀`). -/
def AKHOptimal (ρ n nh δh : ℝ) (u r w : ℝ → ℝ) (x0 : ℝ) (a h c ih : ℝ → ℝ) : Prop :=
  AKHFeasible n nh δh r w x0 a h c ih ∧ ∀ a' h' c' ih', AKHFeasible n nh δh r w x0 a' h' c' ih' →
    ∀ ε > 0, ∀ᶠ T in atTop, household_objective ρ n u c' T ≤ household_objective ρ n u c T + ε

/-- The two-asset household's feasible set depends on `r`, `w` only on `[0, ∞)`. -/
theorem akh_feasible_congr {n nh δh x0 : ℝ} {r w r' w' a h c ih : ℝ → ℝ}
    (hr : ∀ t, 0 ≤ t → r t = r' t) (hw : ∀ t, 0 ≤ t → w t = w' t) :
    AKHFeasible n nh δh r w x0 a h c ih ↔ AKHFeasible n nh δh r' w' x0 a h c ih := by
  have key : ∀ {r w r' w' : ℝ → ℝ}, (∀ t, 0 ≤ t → r t = r' t) → (∀ t, 0 ≤ t → w t = w' t) →
      AKHFeasible n nh δh r w x0 a h c ih → AKHFeasible n nh δh r' w' x0 a h c ih := by
    intro r w r' w' hr hw hf
    refine ⟨hf.init, hf.hnonneg, hf.cpos, hf.ccont, fun t ht => ?_, hf.human, fun η hη => ?_⟩
    · rw [← hr t ht, ← hw t ht]; exact hf.budget t ht
    · filter_upwards [hf.npg η hη, eventually_ge_atTop (0 : ℝ)] with T h1 hT
      rwa [← ak_discount_congr hr hT]
  exact ⟨key hr hw, key (fun t ht => (hr t ht).symm) (fun t ht => (hw t ht).symm)⟩

/-- The two-asset household's problem depends on `r`, `w` only on `[0, ∞)`. -/
theorem akh_optimal_congr {ρ n nh δh x0 : ℝ} {u r w r' w' a h c ih : ℝ → ℝ}
    (hr : ∀ t, 0 ≤ t → r t = r' t) (hw : ∀ t, 0 ≤ t → w t = w' t) :
    AKHOptimal ρ n nh δh u r w x0 a h c ih ↔ AKHOptimal ρ n nh δh u r' w' x0 a h c ih := by
  simp only [AKHOptimal, akh_feasible_congr hr hw]

/-- Acemoglu, MS p. 425: the household's current-value Hamiltonian
`u(c) + μ_a[(r − n)a + wh − c − i_h] + μ_h[i_h − (δ_h + n_h)h]` (the printed argument list
`(…, μ_a, μ_k)` should read `μ_h`). -/
noncomputable def akh_hamiltonian (u : ℝ → ℝ) (n nh δh r w a h c ih μa μh : ℝ) : ℝ :=
  u c + μa * ((r - n) * a + w * h - c - ih) + μh * (ih - (δh + nh) * h)

/-- Acemoglu, MS p. 425: the partial derivatives of the Hamiltonian:
`H_c = u′(c) − μ_a`, `H_{i_h} = μ_h − μ_a`, `H_a = μ_a(r − n)`, `H_h = μ_a w − μ_h(δ_h + n_h)`. -/
theorem akh_hamiltonian_derivs {u : ℝ → ℝ} {u'c n nh δh r w a h c ih μa μh : ℝ}
    (hu : HasDerivAt u u'c c) :
    HasDerivAt (fun x => akh_hamiltonian u n nh δh r w a h x ih μa μh) (u'c - μa) c ∧
    HasDerivAt (fun x => akh_hamiltonian u n nh δh r w a h c x μa μh) (μh - μa) ih ∧
    HasDerivAt (fun x => akh_hamiltonian u n nh δh r w x h c ih μa μh) (μa * (r - n)) a ∧
    HasDerivAt (fun x => akh_hamiltonian u n nh δh r w a x c ih μa μh)
      (μa * w - μh * (δh + nh)) h := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := hu.add (((hasDerivAt_id' c).const_mul (-μa)).const_add
      (μa * ((r - n) * a + w * h - ih) + μh * (ih - (δh + nh) * h)))
    convert this using 1
    · funext x; simp only [akh_hamiltonian, Pi.add_apply]; ring
    · ring
  · have := ((hasDerivAt_id' ih).const_mul (μh - μa)).const_add
      (u c + μa * ((r - n) * a + w * h - c) - μh * ((δh + nh) * h))
    convert this using 1
    · funext x; simp only [akh_hamiltonian]; ring
    · ring
  · have := ((hasDerivAt_id' a).const_mul (μa * (r - n))).const_add
      (u c + μa * (w * h - c - ih) + μh * (ih - (δh + nh) * h))
    convert this using 1
    · funext x; simp only [akh_hamiltonian]; ring
    · ring
  · have := ((hasDerivAt_id' h).const_mul (μa * w - μh * (δh + nh))).const_add
      (u c + μa * ((r - n) * a - c - ih) + μh * ih)
    convert this using 1
    · funext x; simp only [akh_hamiltonian]; ring
    · ring

/-- Acemoglu, (11.25), MS p. 425 (Exercise 11.8): **the household's necessary conditions**.
With `H_c = 0` (`c^{−θ} = μ_a`), `H_{i_h} = 0` (`μ_a = μ_h`) and the costate equations
`μ̇_a = (ρ − n)μ_a − H_a`, `μ̇_h = (ρ − n)μ_h − H_h`: the costates are equal, the returns are
equal, `w − δ_h − n_h = r − n` (printed with `n_h = 0`: `w − δ_h = r − n`), and the Euler
equation `ċ/c = (r − ρ)/θ` holds. -/
theorem equation_11_25 {θ ρ n nh δh r w t cd : ℝ} {c μa μh : ℝ → ℝ} (hθ : 0 < θ)
    (hc : 0 < c t) (hcd : HasDerivAt c cd t) (hfocc : ∀ s, μa s = c s ^ (-θ))
    (hfoci : ∀ s, μa s = μh s) (hμa : HasDerivAt μa ((ρ - n) * μa t - μa t * (r - n)) t)
    (hμh : HasDerivAt μh ((ρ - n) * μh t - (μa t * w - μh t * (δh + nh))) t) :
    μa t = μh t ∧ w - δh - nh = r - n ∧ cd / c t = (r - ρ) / θ := by
  have hμeq : μa = μh := funext hfoci
  have hpos : 0 < μa t := by rw [hfocc t]; exact Real.rpow_pos_of_pos hc _
  have h3 : HasDerivAt μa ((ρ - n) * μa t - (μa t * w - μa t * (δh + nh))) t := by
    have := hμh
    rw [← hfoci t, ← hμeq] at this
    exact this
  have h2 := hμa.unique h3
  refine ⟨hfoci t, ?_, ?_⟩
  · have : μa t * ((w - δh - nh) - (r - n)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hpos.ne'
    · linarith
  · exact equation_11_4 hθ hc hcd hfocc (by convert hμa using 1; ring)

/-- Acemoglu, Exercise 11.8, MS p. 438: the necessary conditions of §11.2 give (11.25)
(`equation_11_25`). -/
theorem exercise_11_8 {θ ρ n nh δh r w t cd : ℝ} {c μa μh : ℝ → ℝ} (hθ : 0 < θ)
    (hc : 0 < c t) (hcd : HasDerivAt c cd t) (hfocc : ∀ s, μa s = c s ^ (-θ))
    (hfoci : ∀ s, μa s = μh s) (hμa : HasDerivAt μa ((ρ - n) * μa t - μa t * (r - n)) t)
    (hμh : HasDerivAt μh ((ρ - n) * μh t - (μa t * w - μh t * (δh + nh))) t) :
    μa t = μh t ∧ w - δh - nh = r - n ∧ cd / c t = (r - ρ) / θ :=
  equation_11_25 hθ hc hcd hfocc hfoci hμa hμh

end AKHHousehold

section AKHArbitrage

/-- Acemoglu, §11.2, MS p. 425: **no arbitrage between physical and human capital**, proved
directly. At a household optimum with prices continuous on `[0, ∞)`, `u` increasing and
`h > 0`, the returns on the two assets are equal at every `t ≥ 0`:
`r(t) − n = w(t) − δ_h − n_h`. If they differed at some `t₀ > 0`, shifting a small smooth bump
of wealth into the asset with the higher return around `t₀` (financed through `i_h`) would
raise consumption near `t₀` and leave it unchanged elsewhere. -/
theorem akh_returns_equal {ρ n nh δh x0 : ℝ} {u u' r w a h c ih : ℝ → ℝ}
    (hu : ∀ y, 0 < y → HasDerivAt u (u' y) y) (hu'pos : ∀ y, 0 < y → 0 < u' y)
    (hr : ContinuousOn r (Ici 0)) (hw : ContinuousOn w (Ici 0))
    (hopt : AKHOptimal ρ n nh δh u r w x0 a h c ih) (hh : ∀ t, 0 ≤ t → 0 < h t) :
    ∀ t, 0 ≤ t → r t - n = w t - δh - nh := by
  obtain ⟨hf, hbest⟩ := hopt
  set gap : ℝ → ℝ := fun t => (w t - δh - nh) - (r t - n) with hgap
  have hgapc : ContinuousOn gap (Ici 0) :=
    ((hw.sub continuousOn_const).sub continuousOn_const).sub (hr.sub continuousOn_const)
  have hucont : ContinuousOn u (Ioi 0) := fun y hy => (hu y hy).continuousAt.continuousWithinAt
  have humono : StrictMonoOn u (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hucont fun x hx => ?_
    rw [interior_Ioi] at hx
    rw [(hu x hx).deriv]
    exact hu'pos x hx
  have hpos : ∀ t0, 0 < t0 → gap t0 = 0 := by
    intro t0 ht0
    by_contra hne
    obtain ⟨s, hs1, hs2, hsg⟩ : ∃ s : ℝ, -1 ≤ s ∧ s ≤ 1 ∧ 0 < s * gap t0 := by
      rcases lt_or_gt_of_ne hne with h' | h'
      · exact ⟨-1, le_rfl, by norm_num, by linarith⟩
      · exact ⟨1, by norm_num, le_rfl, by linarith⟩
    have hgapat : ContinuousAt gap t0 := hgapc.continuousAt (Ici_mem_nhds ht0)
    have hhc : ContinuousAt h t0 := (hf.human t0 ht0.le).continuousAt
    have hh0 := hh t0 ht0.le
    have hev : ∀ᶠ t in 𝓝 t0, 0 < s * gap t ∧ h t0 / 2 < h t :=
      ((hgapat.const_mul s).eventually (lt_mem_nhds hsg)).and
        (hhc.eventually (lt_mem_nhds (by linarith : h t0 / 2 < h t0)))
    obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff.mp hev
    set R' := min R (t0 / 2) with hR'def
    have hR' : 0 < R' := lt_min hR (by linarith)
    set φ : ContDiffBump t0 := ⟨R' / 2, R', by positivity, by linarith⟩ with hφdef
    have hφd : ∀ t, HasDerivAt φ (deriv φ t) t := fun t =>
      ((φ.contDiff (n := 1)).differentiable (by norm_num) t).hasDerivAt
    have hφ0 : ∀ t, 0 ≤ φ t := fun t => φ.nonneg
    have hφ1 : ∀ t, φ t ≤ 1 := fun t => φ.le_one
    have hφout : ∀ t, R' ≤ dist t t0 → φ t = 0 := fun t ht => by
      refine Function.notMem_support.mp ?_
      rw [φ.support_eq, Metric.mem_ball]
      exact not_lt.mpr ht
    have hφin : ∀ t, dist t t0 < R' → 0 < s * gap t ∧ h t0 / 2 < h t := fun t ht =>
      hball (lt_of_lt_of_le ht (min_le_left _ _))
    have hφt0 : φ t0 = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    set ε := h t0 / 2 with hεdef
    have hε : 0 < ε := by linarith
    have hspg : ∀ t, 0 ≤ s * φ t * gap t := by
      intro t
      by_cases hd : dist t t0 < R'
      · have h1 := (hφin t hd).1
        have h2 := hφ0 t
        have : s * φ t * gap t = φ t * (s * gap t) := by ring
        rw [this]
        exact mul_nonneg h2 h1.le
      · rw [hφout t (not_lt.mp hd)]; simp
    set a' : ℝ → ℝ := fun t => a t - s * ε * φ t with ha'
    set h' : ℝ → ℝ := fun t => h t + s * ε * φ t with hh'
    set ih' : ℝ → ℝ := fun t => ih t + s * ε * (deriv φ t + (δh + nh) * φ t) with hih'
    set c' : ℝ → ℝ := fun t => c t + s * ε * φ t * gap t with hc'
    have hc'ge : ∀ t, c t ≤ c' t := fun t => by
      simp only [hc']
      have := mul_nonneg hε.le (hspg t)
      nlinarith
    have hfeas : AKHFeasible n nh δh r w x0 a' h' c' ih' := by
      refine ⟨?_, fun t ht => ?_, fun t ht => lt_of_lt_of_le (hf.cpos t ht) (hc'ge t), ?_,
        fun t ht => ?_, fun t ht => ?_, fun η hη => ?_⟩
      · simp only [ha', hh']; rw [← hf.init]; ring
      · simp only [hh']
        by_cases hd : dist t t0 < R'
        · have h1 := (hφin t hd).2
          have h2 := hφ0 t
          have h3 := hφ1 t
          have : -ε ≤ s * ε * φ t := by nlinarith [mul_nonneg hε.le h2]
          linarith
        · rw [hφout t (not_lt.mp hd)]; simpa using hf.hnonneg t ht
      · exact hf.ccont.add (((continuousOn_const.mul φ.continuous.continuousOn)).mul hgapc)
      · have := (hf.budget t ht).sub ((hφd t).const_mul (s * ε))
        convert this using 1
        simp only [ha', hh', hc', hih', hgap]
        ring
      · have := (hf.human t ht).add ((hφd t).const_mul (s * ε))
        convert this using 1
        simp only [hh', hih']
        ring
      · filter_upwards [hf.npg η hη, eventually_ge_atTop (t0 + R')] with T h1 hT
        have hd : R' ≤ dist T t0 := by
          rw [Real.dist_eq]; exact le_trans (by linarith) (le_abs_self _)
        simp only [ha', hφout T hd, mul_zero, sub_zero]
        exact h1
    set E : ℝ → ℝ := fun t => Real.exp (-(ρ - n) * t) with hE
    have hEc : Continuous E := by simp only [hE]; fun_prop
    have hc'pos : ∀ t, 0 ≤ t → 0 < c' t := hfeas.cpos
    set d : ℝ → ℝ := fun t => E t * u (c' t) - E t * u (c t) with hd
    have hdc : ContinuousOn d (Ici 0) :=
      (hEc.continuousOn.mul (hucont.comp hfeas.ccont fun t ht => hc'pos t ht)).sub
        (hEc.continuousOn.mul (hucont.comp hf.ccont fun t ht => hf.cpos t ht))
    have hd0 : ∀ t, 0 ≤ t → 0 ≤ d t := fun t ht => by
      have := humono.monotoneOn (mem_Ioi.mpr (hf.cpos t ht)) (mem_Ioi.mpr (hc'pos t ht))
        (hc'ge t)
      have hEp : 0 < E t := Real.exp_pos _
      simp only [hd]
      nlinarith
    have hdt0 : 0 < d t0 := by
      have hlt : c t0 < c' t0 := by
        simp only [hc', hφt0]
        nlinarith
      have := humono (mem_Ioi.mpr (hf.cpos t0 ht0.le)) (mem_Ioi.mpr (hc'pos t0 ht0.le)) hlt
      have hEp : 0 < E t0 := Real.exp_pos _
      simp only [hd]
      nlinarith
    have hII : ∀ {g : ℝ → ℝ}, ContinuousOn g (Ici 0) → ∀ p q, 0 ≤ p → 0 ≤ q →
        IntervalIntegrable g volume p q := fun hg p q hp hq =>
      (hg.mono fun x hx => by
        rcases le_total p q with h'' | h''
        · rw [uIcc_of_le h''] at hx; exact le_trans hp hx.1
        · rw [uIcc_of_ge h''] at hx; exact le_trans hq hx.1).intervalIntegrable
    set γ := ∫ t in (0 : ℝ)..(t0 + 1), d t with hγ
    have hγpos : 0 < γ :=
      intervalIntegral.integral_pos (by linarith) (hdc.mono Icc_subset_Ici_self)
        (fun x hx => hd0 x hx.1.le) ⟨t0, ⟨ht0.le, by linarith⟩, hdt0⟩
    have hsplit : ∀ T, t0 + 1 ≤ T → γ ≤ ∫ t in (0 : ℝ)..T, d t := fun T hT => by
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := t0 + 1)
        (hII hdc 0 (t0 + 1) le_rfl (by linarith)) (hII hdc (t0 + 1) T (by linarith)
          (by linarith))]
      have : 0 ≤ ∫ t in (t0 + 1)..T, d t :=
        intervalIntegral.integral_nonneg hT fun x hx => hd0 x (by linarith [hx.1])
      linarith
    have hU : ∀ g : ℝ → ℝ, (∀ t, 0 ≤ t → 0 < g t) → ContinuousOn g (Ici 0) →
        ContinuousOn (fun t => E t * u (g t)) (Ici 0) := fun g hg hgc =>
      hEc.continuousOn.mul (hucont.comp hgc fun t ht => hg t ht)
    have hJ : ∀ T, 0 ≤ T → ∫ t in (0 : ℝ)..T, d t =
        household_objective ρ n u c' T - household_objective ρ n u c T := fun T hT => by
      simp only [household_objective, hd]
      exact intervalIntegral.integral_sub (hII (hU c' hc'pos hfeas.ccont) 0 T le_rfl hT)
        (hII (hU c hf.cpos hf.ccont) 0 T le_rfl hT)
    obtain ⟨T, hT1, hT2⟩ :=
      ((hbest a' h' c' ih' hfeas (γ / 2) (by linarith)).and (eventually_ge_atTop (t0 + 1))).exists
    have := hsplit T hT2
    rw [hJ T (by linarith)] at this
    linarith
  intro t ht
  rcases ht.lt_or_eq with ht' | ht'
  · have := hpos t ht'; simp only [hgap] at this; linarith
  · subst ht'
    have hlim : Tendsto gap (𝓝[>] 0) (𝓝 (gap 0)) :=
      ((hgapc 0 self_mem_Ici).mono Ioi_subset_Ici_self).tendsto
    have hlim0 : Tendsto gap (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with s hs using (hpos s hs).symm)
    have := tendsto_nhds_unique hlim hlim0
    simp only [hgap] at this
    linarith

/-- Acemoglu, §11.2, MS p. 425: with equal returns `r − n = w − δ_h − n_h` on `[0, ∞)`, total
wealth `x = a + h` of any feasible plan follows the one-asset budget `ẋ = (r − n)x − c` and
satisfies the no-Ponzi-game condition (because `h ≥ 0`). -/
theorem akh_total_wealth {n nh δh x0 : ℝ} {r w a h c ih : ℝ → ℝ}
    (hret : ∀ t, 0 ≤ t → r t - n = w t - δh - nh) (hf : AKHFeasible n nh δh r w x0 a h c ih) :
    HouseholdFeasible n r (fun _ => 0) x0 (fun t => a t + h t) c := by
  refine ⟨hf.init, hf.cpos, hf.ccont, fun t ht => ?_, fun η hη => ?_⟩
  · have := (hf.budget t ht).add (hf.human t ht)
    convert this using 1
    rw [show w t = r t - n + δh + nh by linarith [hret t ht]]
    ring
  · filter_upwards [hf.npg η hη, eventually_ge_atTop (0 : ℝ)] with T h1 hT
    have := mul_nonneg (household_discount_pos n r T).le (hf.hnonneg T hT)
    nlinarith

/-- Acemoglu, §11.2, MS p. 425: **the balanced plan is optimal at constant prices**. Let
`R = A` (so `r = A − δ_k`) and `w = W` be constant with equal returns `A − δ_k − n = W − δ_h − n_h`,
`θ(A − δ_k − n) > A − δ_k − ρ`, `x₀ > 0`, `k* > 0`, `g = (A − δ_k − ρ)/θ`. The plan
`x(t) = x₀e^{gt}`, `a = k*x/(1 + k*)`, `h = x/(1 + k*)`, `c = (A − δ_k − n − g)x`,
`i_h = (g + δ_h + n_h)h` is optimal. From `ak_household_optimal` on total wealth. -/
theorem akh_candidate_optimal {ρ θ n nh δk δh x0 ks A W : ℝ} {u : ℝ → ℝ} (hθ : 0 < θ)
    (hx0 : 0 < x0) (hks : 0 < ks) (hret : A - δk - n = W - δh - nh)
    (hbound : A - δk - ρ < θ * (A - δk - n)) (hconc : ConcaveOn ℝ (Ioi 0) u)
    (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y) :
    AKHOptimal ρ n nh δh u (fun _ => A - δk) (fun _ => W) x0
      (fun t => ks / (1 + ks) * (x0 * Real.exp (akG A δk ρ θ * t)))
      (fun t => 1 / (1 + ks) * (x0 * Real.exp (akG A δk ρ θ * t)))
      (fun t => (A - δk - n - akG A δk ρ θ) * (x0 * Real.exp (akG A δk ρ θ * t)))
      (fun t => (akG A δk ρ θ + δh + nh) *
        (1 / (1 + ks) * (x0 * Real.exp (akG A δk ρ θ * t)))) := by
  set g := akG A δk ρ θ
  have hm : 0 < A - δk - n - g := (ak_bounded_iff hθ).1.mp hbound
  have hAK := ak_household_optimal (n := n) hθ hx0 hbound hconc hu
  have hxd : ∀ t, HasDerivAt (fun s => x0 * Real.exp (g * s)) (g * (x0 * Real.exp (g * t))) t :=
    fun t => by
      have := ((hasDerivAt_id' t).const_mul g).exp.const_mul x0
      convert this using 1
      ring
  have h1k : (1 + ks) ≠ 0 := by positivity
  refine ⟨⟨by simp only [mul_zero, Real.exp_zero, mul_one]; field_simp; ring,
    fun t _ => by positivity, fun t _ => by positivity,
    by fun_prop, fun t _ => ?_, fun t _ => ?_, ?_⟩, ?_⟩
  · have := (hxd t).const_mul (ks / (1 + ks))
    convert this using 1
    rw [show W = A - δk - n + δh + nh by linarith]
    field_simp
    ring
  · have := (hxd t).const_mul (1 / (1 + ks))
    convert this using 1
    ring
  · refine household_npg_of_strict ?_
    have e : ∀ T, household_discount n (fun _ => A - δk) T *
        (ks / (1 + ks) * (x0 * Real.exp (g * T))) =
        ks / (1 + ks) * x0 * Real.exp (-(A - δk - n - g) * T) := fun T => by
      rw [ak_discount_const]
      have : Real.exp (-(A - δk - n) * T) * Real.exp (g * T) =
          Real.exp (-(A - δk - n - g) * T) := by rw [← Real.exp_add]; ring_nf
      rw [← this]; ring
    simp only [e]
    simpa using (AKMM.ContinuousTime.mangasarian_exp_neg_tendsto hm).const_mul (ks / (1 + ks) * x0)
  · intro a' h' c' ih' hf' ε hε
    exact hAK.2 _ c' (akh_total_wealth (fun _ _ => hret) hf') ε hε

end AKHArbitrage

section AKHEquilibrium

/-- Acemoglu, §11.2, MS p. 424: a competitive equilibrium with physical and human capital.
Paths `a = k` (physical capital per capita), `h > 0`, `c`, `i_h` such that, with the effective
ratio `k = a/h` and factor prices (11.24) `R = f′(k)`, `r = R − δ_k`, `w = f(k) − kf′(k)`, the
household's plan is optimal from total initial wealth `x₀`. -/
structure AKHEquilibrium (ρ n nh δk δh : ℝ) (u f f' : ℝ → ℝ) (x0 : ℝ) (a h c i : ℝ → ℝ) : Prop where
  apos : ∀ t, 0 ≤ t → 0 < a t
  hpos : ∀ t, 0 ≤ t → 0 < h t
  household : AKHOptimal ρ n nh δh u (fun t => f' (a t / h t) - δk)
    (fun t => f (a t / h t) - a t / h t * f' (a t / h t)) x0 a h c i

/-- Acemoglu, **Proposition 11.3**, MS p. 425 (Exercise 11.9). Let `f′` be strictly
decreasing and continuous on `(0, ∞)` with `f′ = df/dk`, `k* > 0` solve (11.26)
`f′(k*) − δ_k − n = f(k*) − k*f′(k*) − δ_h − n_h`, and assume
`f′(k*) > ρ + δ_k > (1 − θ)(f′(k*) − δ_k) + nθ + δ_k` (printed with `δ` for `δ_k`), `θ > 0`,
`u` strictly concave with `u′(c) = c^{−θ}`. Then for every initial total wealth `x₀ > 0`
(jump convention), with `g* = (f′(k*) − δ_k − ρ)/θ`:
1. `g* > 0`;
2. the balanced plan of `akh_candidate_optimal` (with `A = f′(k*)`) is an equilibrium;
3. it is the **unique** equilibrium: every equilibrium has the same `a`, `h`, `c` on `[0, ∞)`,
   in particular `k(t) = a(t)/h(t) = k*` for all `t ≥ 0`;
4. `c`, `a`, `h` and output per capita `y = h f(a/h)` all grow at rate `g*`;
5. the capital share `f′(k)k/f(k)` is constant. -/
theorem proposition_11_3 {ρ θ n nh δk δh x0 ks : ℝ} {u f f' : ℝ → ℝ} (hθ : 0 < θ)
    (hx0 : 0 < x0) (hks : 0 < ks) (hfd : ∀ k, 0 < k → HasDerivAt f (f' k) k)
    (hanti : StrictAntiOn f' (Ioi 0)) (hf'c : ContinuousOn f' (Ioi 0))
    (h1126 : f' ks - δk - n = f ks - ks * f' ks - δh - nh)
    (hcond : f' ks > ρ + δk ∧ ρ + δk > (1 - θ) * (f' ks - δk) + n * θ + δk)
    (hconc : StrictConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y) :
    let g := akG (f' ks) δk ρ θ
    let a := fun t => ks / (1 + ks) * (x0 * Real.exp (g * t))
    let h := fun t => 1 / (1 + ks) * (x0 * Real.exp (g * t))
    let c := fun t => (f' ks - δk - n - g) * (x0 * Real.exp (g * t))
    let ih := fun t => (g + δh + nh) * (1 / (1 + ks) * (x0 * Real.exp (g * t)))
    0 < g ∧ AKHEquilibrium ρ n nh δk δh u f f' x0 a h c ih ∧
      (∀ a' h' c' ih', AKHEquilibrium ρ n nh δk δh u f f' x0 a' h' c' ih' →
        ∀ t, 0 ≤ t → a' t = a t ∧ h' t = h t ∧ c' t = c t ∧ a' t / h' t = ks) ∧
      (∀ t, HasDerivAt c (g * c t) t ∧ HasDerivAt a (g * a t) t ∧ HasDerivAt h (g * h t) t ∧
        HasDerivAt (fun s => h s * f (a s / h s)) (g * (h t * f (a t / h t))) t) ∧
      (∀ t, f' (a t / h t) * (a t / h t) / f (a t / h t) = f' ks * ks / f ks) := by
  intro g a h c ih
  obtain ⟨hg, hm⟩ := (equation_11_12 (A := f' ks) (δ := δk) (ρ := ρ) (n := n) hθ).1.mp
    ⟨hcond.1, by linarith [hcond.2]⟩
  have hbound : f' ks - δk - ρ < θ * (f' ks - δk - n) := (ak_bounded_iff hθ).1.mpr hm
  have h1k : 0 < 1 + ks := by linarith
  have hk : ∀ t, a t / h t = ks := fun t => by
    simp only [a, h]
    have : 0 < x0 * Real.exp (g * t) := by positivity
    field_simp
  have hcand := akh_candidate_optimal (nh := nh) (δh := δh) (W := f ks - ks * f' ks) hθ hx0 hks
    (by linarith) hbound hconc.concaveOn hu
  have hfc : ContinuousOn f (Ioi 0) := fun y hy => (hfd y hy).continuousAt.continuousWithinAt
  have hxd : ∀ t, HasDerivAt (fun s => x0 * Real.exp (g * s)) (g * (x0 * Real.exp (g * t))) t :=
    fun t => by
      have := ((hasDerivAt_id' t).const_mul g).exp.const_mul x0
      convert this using 1
      ring
  have heq : AKHEquilibrium ρ n nh δk δh u f f' x0 a h c ih := by
    refine ⟨fun t _ => by simp only [a]; positivity, fun t _ => by simp only [h]; positivity, ?_⟩
    simp only [hk]
    exact hcand
  refine ⟨hg, heq, fun a' h' c' ih' he t ht => ?_, fun t => ⟨?_, ?_, ?_, ?_⟩, fun t => by
    rw [hk]⟩
  · -- uniqueness
    have hf' := he.household.1
    have hac : ContinuousOn a' (Ici 0) := fun s hs =>
      (hf'.budget s hs).continuousAt.continuousWithinAt
    have hhc : ContinuousOn h' (Ici 0) := fun s hs =>
      (hf'.human s hs).continuousAt.continuousWithinAt
    have hkc : ContinuousOn (fun s => a' s / h' s) (Ici 0) :=
      hac.div hhc fun s hs => (he.hpos s hs).ne'
    have hkpos : ∀ s, 0 ≤ s → a' s / h' s ∈ Ioi (0 : ℝ) := fun s hs =>
      div_pos (he.apos s hs) (he.hpos s hs)
    have hrc : ContinuousOn (fun s => f' (a' s / h' s) - δk) (Ici 0) :=
      (hf'c.comp hkc hkpos).sub continuousOn_const
    have hwc : ContinuousOn (fun s => f (a' s / h' s) - a' s / h' s * f' (a' s / h' s))
        (Ici 0) := (hfc.comp hkc hkpos).sub (hkc.mul (hf'c.comp hkc hkpos))
    have hret := akh_returns_equal (u' := fun y => y ^ (-θ)) hu
      (fun y hy => Real.rpow_pos_of_pos hy _) hrc hwc he.household he.hpos
    have hks' : ∀ s, 0 ≤ s → a' s / h' s = ks := fun s hs => by
      refine (akh_psi_strictAnti hfd hanti).injOn (hkpos s hs) (mem_Ioi.mpr hks) ?_
      have := hret s hs
      linarith
    have hopt' : AKHOptimal ρ n nh δh u (fun _ => f' ks - δk) (fun _ => f ks - ks * f' ks) x0
        a' h' c' ih' :=
      (akh_optimal_congr (fun s hs => by simp only [hks' s hs])
        (fun s hs => by simp only [hks' s hs])).1 he.household
    -- consumption is unique
    have hmid : ∀ {a1 h1 c1 i1 a2 h2 c2 i2 : ℝ → ℝ},
        AKHFeasible n nh δh (fun _ => f' ks - δk) (fun _ => f ks - ks * f' ks) x0 a1 h1 c1 i1 →
        AKHFeasible n nh δh (fun _ => f' ks - δk) (fun _ => f ks - ks * f' ks) x0 a2 h2 c2 i2 →
        AKHFeasible n nh δh (fun _ => f' ks - δk) (fun _ => f ks - ks * f' ks) x0
          (fun t => (a1 t + a2 t) / 2) (fun t => (h1 t + h2 t) / 2) (fun t => (c1 t + c2 t) / 2)
          (fun t => (i1 t + i2 t) / 2) := by
      intro a1 h1 c1 i1 a2 h2 c2 i2 f1 f2
      refine ⟨?_, fun t ht => ?_, fun t ht => ?_, (f1.ccont.add f2.ccont).div_const 2,
        fun t ht => ?_, fun t ht => ?_, fun η hη => ?_⟩
      · linarith [f1.init, f2.init]
      · linarith [f1.hnonneg t ht, f2.hnonneg t ht]
      · linarith [f1.cpos t ht, f2.cpos t ht]
      · have := ((f1.budget t ht).add (f2.budget t ht)).div_const 2
        convert this using 1; ring
      · have := ((f1.human t ht).add (f2.human t ht)).div_const 2
        convert this using 1; ring
      · filter_upwards [f1.npg η hη, f2.npg η hη] with T hT1 hT2
        have : household_discount n (fun _ => f' ks - δk) T * ((a1 T + a2 T) / 2) =
            (household_discount n (fun _ => f' ks - δk) T * a1 T +
              household_discount n (fun _ => f' ks - δk) T * a2 T) / 2 := by ring
        rw [this]; linarith
    have hucont : ContinuousOn u (Ioi 0) := fun y hy =>
      (hu y hy).continuousAt.continuousWithinAt
    have hcu := ak_catching_up_unique (ρ := ρ) (n := n) (c1 := c) (c2 := c')
      (S := fun c => ∃ a h ih, AKHFeasible n nh δh (fun _ => f' ks - δk)
        (fun _ => f ks - ks * f' ks) x0 a h c ih)
      hconc hucont (fun c ⟨_, _, _, hf⟩ => ⟨hf.cpos, hf.ccont⟩) ⟨a, h, ih, hcand.1⟩
      ⟨a', h', ih', hopt'.1⟩ ⟨_, _, _, hmid hcand.1 hopt'.1⟩
      (fun c ⟨a, h, ih, hf⟩ => hcand.2 a h c ih hf) (hopt'.2 a h c ih hcand.1)
    -- total wealth is unique
    have hretc : ∀ s : ℝ, 0 ≤ s → f' ks - δk - n = f ks - ks * f' ks - δh - nh := fun _ _ => h1126
    have hx1 := akh_total_wealth hretc hopt'.1
    have hx2 := akh_total_wealth hretc hcand.1
    have hxu := ak_linear_ode_unique (x1 := fun s => a' s + h' s) (x2 := fun s => a s + h s)
      (b := fun _ => f' ks - δk - n) (d := fun s => -c s) (by rw [hx1.init, hx2.init])
      (fun s hs => by convert hx1.budget s hs using 1; rw [← hcu s hs]; ring)
      (fun s hs => by convert hx2.budget s hs using 1; ring) continuous_const t ht
    have hkt := hks' t ht
    have hht : 0 < h' t := he.hpos t ht
    have ha't : a' t = ks * h' t := by field_simp at hkt; linarith
    have hsum : a t + h t = x0 * Real.exp (g * t) := by
      simp only [a, h]; field_simp; ring
    rw [hsum, ha't] at hxu
    have hh't : h' t = 1 / (1 + ks) * (x0 * Real.exp (g * t)) := by
      field_simp; linarith
    refine ⟨?_, hh't, (hcu t ht).symm, hkt⟩
    rw [ha't, hh't]
    ring
  · have := (hxd t).const_mul (f' ks - δk - n - g)
    convert this using 1; ring
  · have := (hxd t).const_mul (ks / (1 + ks))
    convert this using 1; ring
  · have := (hxd t).const_mul (1 / (1 + ks))
    convert this using 1; ring
  · simp only [hk]
    have := ((hxd t).const_mul (1 / (1 + ks))).mul_const (f ks)
    convert this using 1
    simp only [h]; ring

/-- Acemoglu, Exercise 11.9, MS p. 438: prove Proposition 11.3 (`proposition_11_3`); here the
uniqueness and the constant effective ratio. -/
theorem exercise_11_9 {ρ θ n nh δk δh x0 ks : ℝ} {u f f' : ℝ → ℝ} (hθ : 0 < θ)
    (hx0 : 0 < x0) (hks : 0 < ks) (hfd : ∀ k, 0 < k → HasDerivAt f (f' k) k)
    (hanti : StrictAntiOn f' (Ioi 0)) (hf'c : ContinuousOn f' (Ioi 0))
    (h1126 : f' ks - δk - n = f ks - ks * f' ks - δh - nh)
    (hcond : f' ks > ρ + δk ∧ ρ + δk > (1 - θ) * (f' ks - δk) + n * θ + δk)
    (hconc : StrictConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y)
    {a' h' c' ih' : ℝ → ℝ} (he : AKHEquilibrium ρ n nh δk δh u f f' x0 a' h' c' ih') :
    ∀ t, 0 ≤ t → a' t / h' t = ks ∧
      c' t = (f' ks - δk - n - akG (f' ks) δk ρ θ) * (x0 * Real.exp (akG (f' ks) δk ρ θ * t)) :=
  fun t ht => by
    obtain ⟨-, -, huniq, -, -⟩ := proposition_11_3 hθ hx0 hks hfd hanti hf'c h1126 hcond hconc hu
    have := huniq a' h' c' ih' he t ht
    exact ⟨this.2.2.2, this.2.2.1⟩

end AKHEquilibrium

end Acemoglu.EndogenousGrowth

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Physical and human capital: optimality, population growth, instances (Acemoglu, §11.2)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 11, §11.2 (MS pp. 424–426) and
Exercises 11.10–11.11 (MS p. 438).

* The planner's problem with both capital stocks (`AKHPlannerFeasible`, `AKHPlannerOptimal`);
  the static bound `hf(k/h) − (δ_k + n)k − (δ_h + n_h)h ≤ (f′(k*) − δ_k − n)(k + h)`
  (`akh_resource_bound`) and the resource identity along equilibrium prices
  (`akh_resource_identity`). **Exercise 11.10**: the equilibrium of Proposition 11.3 solves the
  optimal growth problem, and so does every equilibrium (`exercise_11_10`).
* **Exercise 11.11** (§11.2 part): when human capital is diluted by population growth like
  physical capital (`n_h = n`), (11.26) reads `f′(k) − δ_k = f(k) − kf′(k) − δ_h`, so `k*` and
  `g*` do not depend on `n` (`exercise_11_11_human_capital`). With (11.23) as printed
  (`n_h = 0`) they do: with `f(k) = 2√k`, `δ_k = δ_h = 1/20`, `ρ = 1/2`, `θ = 1`, the economies
  with `n = 0` and `n = 9/20` both satisfy Proposition 11.3, with `k* = 1`, `g* = 9/20` and
  `k* = 16/25`, `g* = 7/10` (`exercise_11_11_human_capital_printed_false`).
* Non-vacuity: `f(k) = 2√k` satisfies the hypotheses of (11.26) (`akh_sqrt_technology`,
  `equation_11_26_instance`) and of Proposition 11.3 (`proposition_11_3_instance`).
-/

namespace Acemoglu.EndogenousGrowth

open MeasureTheory Filter Topology Set Acemoglu.NeoclassicalGrowth AKMM.Growth

section AKHPlanner

/-- Acemoglu, Exercise 11.10, MS p. 438: a feasible path of the optimal growth problem with
physical capital `k > 0` and human capital `h > 0` per capita (output `hf(k/h)`), both
investments unrestricted in sign, and `k(0) + h(0) = x₀` (the jump convention). -/
structure AKHPlannerFeasible (n nh δk δh : ℝ) (f : ℝ → ℝ) (x0 : ℝ) (k h c ih : ℝ → ℝ) : Prop where
  init : k 0 + h 0 = x0
  kpos : ∀ t, 0 ≤ t → 0 < k t
  hpos : ∀ t, 0 ≤ t → 0 < h t
  cpos : ∀ t, 0 ≤ t → 0 < c t
  ccont : ContinuousOn c (Ici 0)
  resource : ∀ t, 0 ≤ t → HasDerivAt k (h t * f (k t / h t) - (δk + n) * k t - c t - ih t) t
  human : ∀ t, 0 ≤ t → HasDerivAt h (ih t - (δh + nh) * h t) t

/-- Acemoglu, Exercise 11.10, MS p. 438: the path solves the optimal growth problem
(catching-up optimality against every feasible path from the same `x₀`). -/
def AKHPlannerOptimal (ρ n nh δk δh : ℝ) (u f : ℝ → ℝ) (x0 : ℝ) (k h c ih : ℝ → ℝ) : Prop :=
  AKHPlannerFeasible n nh δk δh f x0 k h c ih ∧ ∀ k' h' c' ih',
    AKHPlannerFeasible n nh δk δh f x0 k' h' c' ih' →
    ∀ ε > 0, ∀ᶠ T in atTop, household_objective ρ n u c' T ≤ household_objective ρ n u c T + ε

/-- Exercise 11.10, the static step: with `f` concave (`f′` strictly decreasing) and `k*` solving
(11.26), net output is bounded by the AK technology with return `f′(k*) − δ_k − n` on total
capital: `hf(k/h) − (δ_k + n)k − (δ_h + n_h)h ≤ (f′(k*) − δ_k − n)(k + h)`. -/
theorem akh_resource_bound {f f' : ℝ → ℝ} {n nh δk δh ks k h : ℝ}
    (hfd : ∀ x, 0 < x → HasDerivAt f (f' x) x) (hanti : StrictAntiOn f' (Ioi 0)) (hks : 0 < ks)
    (h1126 : f' ks - δk - n = f ks - ks * f' ks - δh - nh) (hk : 0 < k) (hh : 0 < h) :
    h * f (k / h) - (δk + n) * k - (δh + nh) * h ≤ (f' ks - δk - n) * (k + h) := by
  have hs := RamseyCassKoopmans.concave_support (akh_strictConcaveOn hfd hanti).concaveOn
    (mem_Ioi.mpr hks) (mem_Ioi.mpr (div_pos hk hh)) (hfd ks hks)
  have h1 : h * f (k / h) ≤ h * f ks + f' ks * (k - ks * h) := by
    have := mul_le_mul_of_nonneg_left (by linarith : f (k / h) ≤ f ks + f' ks * (k / h - ks))
      hh.le
    have e : h * (f ks + f' ks * (k / h - ks)) = h * f ks + f' ks * (k - ks * h) := by
      field_simp
    linarith
  nlinarith

/-- Acemoglu, §11.2, MS pp. 424–425: at the equilibrium prices `r = f′(k) − δ_k`,
`w = f(k) − kf′(k)` with `k = a/h`, the household's budget is the economy's resource
constraint: `(r − n)a + wh = hf(a/h) − (δ_k + n)a`. -/
theorem akh_resource_identity {f f' : ℝ → ℝ} {n δk a h : ℝ} (hh : 0 < h) :
    (f' (a / h) - δk - n) * a + (f (a / h) - a / h * f' (a / h)) * h =
      h * f (a / h) - (δk + n) * a := by
  field_simp
  ring

/-- Acemoglu, **Exercise 11.10**, MS p. 438: under the hypotheses of Proposition 11.3, the
equilibrium path solves the optimal growth problem with physical and human capital (Pareto
optimality), and so does every equilibrium. The planner's path is compared, via
`akh_resource_bound`, with the AK planner on total capital (AKMM `ak_optimal`). -/
theorem exercise_11_10 {ρ θ n nh δk δh x0 ks : ℝ} {u f f' : ℝ → ℝ} (hθ : 0 < θ)
    (hx0 : 0 < x0) (hks : 0 < ks) (hfd : ∀ k, 0 < k → HasDerivAt f (f' k) k)
    (hanti : StrictAntiOn f' (Ioi 0)) (hf'c : ContinuousOn f' (Ioi 0))
    (h1126 : f' ks - δk - n = f ks - ks * f' ks - δh - nh)
    (hcond : f' ks > ρ + δk ∧ ρ + δk > (1 - θ) * (f' ks - δk) + n * θ + δk)
    (hconc : StrictConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y) :
    let g := akG (f' ks) δk ρ θ
    let a := fun t => ks / (1 + ks) * (x0 * Real.exp (g * t))
    let h := fun t => 1 / (1 + ks) * (x0 * Real.exp (g * t))
    let c := fun t => (f' ks - δk - n - g) * (x0 * Real.exp (g * t))
    let ih := fun t => (g + δh + nh) * (1 / (1 + ks) * (x0 * Real.exp (g * t)))
    AKHPlannerOptimal ρ n nh δk δh u f x0 a h c ih ∧
      ∀ a' h' c' ih', AKHEquilibrium ρ n nh δk δh u f f' x0 a' h' c' ih' →
        AKHPlannerOptimal ρ n nh δk δh u f x0 a' h' c' ih' := by
  intro g a h c ih
  obtain ⟨-, heq, huniq, -, -⟩ :=
    proposition_11_3 hθ hx0 hks hfd hanti hf'c h1126 hcond hconc hu
  obtain ⟨-, hm⟩ := (equation_11_12 (A := f' ks) (δ := δk) (ρ := ρ) (n := n) hθ).1.mp
    ⟨hcond.1, by linarith [hcond.2]⟩
  have hbound : f' ks - δk - ρ < θ * (f' ks - δk - n) := (ak_bounded_iff hθ).1.mpr hm
  have hfc : ContinuousOn f (Ioi 0) := fun y hy => (hfd y hy).continuousAt.continuousWithinAt
  have hucont : ContinuousOn u (Ioi 0) := fun y hy => (hu y hy).continuousAt.continuousWithinAt
  have humono : MonotoneOn u (Ioi 0) := by
    refine (strictMonoOn_of_deriv_pos (convex_Ioi 0) hucont fun x hx => ?_).monotoneOn
    rw [interior_Ioi] at hx
    rw [(hu x hx).deriv]
    exact Real.rpow_pos_of_pos hx _
  -- every equilibrium is planner-feasible
  have hfeas : ∀ a' h' c' ih', AKHEquilibrium ρ n nh δk δh u f f' x0 a' h' c' ih' →
      AKHPlannerFeasible n nh δk δh f x0 a' h' c' ih' := by
    intro a' h' c' ih' he
    have hf := he.household.1
    refine ⟨hf.init, he.apos, he.hpos, hf.cpos, hf.ccont, fun t ht => ?_, hf.human⟩
    convert hf.budget t ht using 1
    have := akh_resource_identity (f := f) (f' := f') (n := n) (δk := δk) (a := a' t)
      (he.hpos t ht)
    linarith
  -- the candidate beats every planner-feasible path
  have hbest : ∀ k' h' c' ih', AKHPlannerFeasible n nh δk δh f x0 k' h' c' ih' → ∀ ε > 0,
      ∀ᶠ T in atTop, household_objective ρ n u c' T ≤ household_objective ρ n u c T + ε := by
    intro k' h' c' ih' hp ε hε
    have hkc : ContinuousOn k' (Ici 0) := fun s hs =>
      (hp.resource s hs).continuousAt.continuousWithinAt
    have hhc : ContinuousOn h' (Ici 0) := fun s hs =>
      (hp.human s hs).continuousAt.continuousWithinAt
    have hrc : ContinuousOn (fun s => k' s / h' s) (Ici 0) :=
      hkc.div hhc fun s hs => (hp.hpos s hs).ne'
    set σ : ℝ → ℝ := fun s => (f' ks - δk - n) * (k' s + h' s) -
      (h' s * f (k' s / h' s) - (δk + n) * k' s - (δh + nh) * h' s) with hσ
    have hσ0 : ∀ s, 0 ≤ s → 0 ≤ σ s := fun s hs => by
      have := akh_resource_bound (nh := nh) (δh := δh) hfd hanti hks h1126 (hp.kpos s hs)
        (hp.hpos s hs)
      simp only [hσ]
      linarith
    have hσc : ContinuousOn σ (Ici 0) :=
      (continuousOn_const.mul (hkc.add hhc)).sub
        (((hhc.mul (hfc.comp hrc fun s hs => div_pos (hp.kpos s hs) (hp.hpos s hs))).sub
          (continuousOn_const.mul hkc)).sub (continuousOn_const.mul hhc))
    set c'' : ℝ → ℝ := fun s => c' s + σ s with hc''
    have hc''pos : ∀ s, 0 ≤ s → 0 < c'' s := fun s hs => by
      simp only [hc'']; linarith [hp.cpos s hs, hσ0 s hs]
    have hAK := ak_optimal (A := f' ks) (δ := δk) (n := n) (k0 := x0) (u := u)
      (k' := fun s => k' s + h' s) (c' := c'') hθ hx0 hbound hconc.concaveOn hu
      (fun s hs => by linarith [hp.kpos s hs, hp.hpos s hs]) hc''pos (hp.ccont.add hσc)
      (fun s hs => by
        have := (hp.resource s hs).add (hp.human s hs)
        convert this using 1
        simp only [hc'', hσ]
        ring) hp.init ε hε
    filter_upwards [hAK, eventually_ge_atTop (0 : ℝ)] with T hT hT0
    have hII : ∀ {q : ℝ → ℝ}, (∀ s, 0 ≤ s → 0 < q s) → ContinuousOn q (Ici 0) →
        IntervalIntegrable (fun s => Real.exp (-(ρ - n) * s) * u (q s)) volume 0 T :=
      fun hq hqc => ((Real.continuous_exp.comp_continuousOn
        ((continuous_const.mul continuous_id).continuousOn)).mul
        (hucont.comp hqc fun s hs => hq s hs)).mono (by
          rw [uIcc_of_le hT0]; exact Icc_subset_Ici_self) |>.intervalIntegrable
    have hmono : household_objective ρ n u c' T ≤ household_objective ρ n u c'' T := by
      refine intervalIntegral.integral_mono_on hT0 (hII hp.cpos hp.ccont)
        (hII hc''pos (hp.ccont.add hσc)) fun s hs => ?_
      have := humono (mem_Ioi.mpr (hp.cpos s hs.1)) (mem_Ioi.mpr (hc''pos s hs.1))
        (by simp only [hc'']; linarith [hσ0 s hs.1])
      exact mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
    exact le_trans hmono hT
  refine ⟨⟨hfeas a h c ih heq, hbest⟩, fun a' h' c' ih' he => ⟨hfeas _ _ _ _ he, ?_⟩⟩
  intro k'' h'' c'' ih'' hp ε hε
  filter_upwards [hbest k'' h'' c'' ih'' hp ε hε, eventually_ge_atTop (0 : ℝ)] with T hT hT0
  have : household_objective ρ n u c' T = household_objective ρ n u c T := by
    simp only [household_objective]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hT0] at hs
    rw [(huniq a' h' c' ih' he s hs.1).2.2.1]
  rw [this]
  exact hT

end AKHPlanner

section AKHPopulation

/-- Acemoglu, **Exercise 11.11**, MS p. 438, for §11.2 with human capital diluted like
physical capital (`n_h = n`): (11.26) becomes `f′(k) − δ_k = f(k) − kf′(k) − δ_h`, free of `n`.
So for any two population growth rates the effective ratios `k*` coincide and so do the
growth rates `g* = (f′(k*) − δ_k − ρ)/θ` of Proposition 11.3. -/
theorem exercise_11_11_human_capital {f f' : ℝ → ℝ} {δk δh ρ θ n1 n2 k1 k2 : ℝ}
    (hfd : ∀ k, 0 < k → HasDerivAt f (f' k) k) (hanti : StrictAntiOn f' (Ioi 0))
    (hk1 : 0 < k1) (hk2 : 0 < k2) (h1 : f' k1 - δk - n1 = f k1 - k1 * f' k1 - δh - n1)
    (h2 : f' k2 - δk - n2 = f k2 - k2 * f' k2 - δh - n2) :
    k1 = k2 ∧ akG (f' k1) δk ρ θ = akG (f' k2) δk ρ θ := by
  have hk : k1 = k2 := (akh_psi_strictAnti hfd hanti).injOn hk1 hk2
    (show f' k1 - (f k1 - k1 * f' k1) = f' k2 - (f k2 - k2 * f' k2) by linarith)
  exact ⟨hk, by rw [hk]⟩

/-- `f(k) = 2√k` has `f′(k) = 1/√k`, strictly decreasing and continuous on `(0, ∞)`. -/
theorem akh_sqrt_technology :
    (∀ k : ℝ, 0 < k → HasDerivAt (fun x => 2 * √x) (1 / √k) k) ∧
      StrictAntiOn (fun x : ℝ => 1 / √x) (Ioi 0) ∧
      ContinuousOn (fun x : ℝ => 1 / √x) (Ioi 0) := by
  refine ⟨fun k hk => ?_, fun x hx y hy hxy => ?_, ?_⟩
  · refine ((Real.hasDerivAt_sqrt hk.ne').const_mul 2).congr_deriv ?_
    have : 0 < √k := Real.sqrt_pos.mpr hk
    field_simp
  · have hx' : 0 < √x := Real.sqrt_pos.mpr hx
    exact one_div_lt_one_div_of_lt hx' (Real.sqrt_lt_sqrt (le_of_lt hx) hxy)
  · exact continuousOn_const.div Real.continuous_sqrt.continuousOn
      fun x hx => (Real.sqrt_pos.mpr hx).ne'

/-- Acemoglu, (11.26), MS p. 425, a concrete instance of the hypotheses of `equation_11_26`:
for `f(k) = 2√k`, `ψ(k) = f′(k) − (f(k) − kf′(k)) = 1/√k − √k` tends to `+∞` as `k → 0⁺` and
to `−∞` as `k → ∞`. -/
theorem equation_11_26_instance :
    Tendsto (fun k : ℝ => 1 / √k - (2 * √k - k * (1 / √k))) (𝓝[>] 0) atTop ∧
      Tendsto (fun k : ℝ => 1 / √k - (2 * √k - k * (1 / √k))) atTop atBot := by
  have e : ∀ k : ℝ, 0 < k → 1 / √k - (2 * √k - k * (1 / √k)) = (√k)⁻¹ + -√k := fun k hk => by
    rw [show k * (1 / √k) = √k by rw [mul_one_div, Real.div_sqrt]]
    ring
  refine ⟨?_, ?_⟩
  · have hs : Tendsto (fun k : ℝ => √k) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with k hk using Real.sqrt_pos.mpr hk)
    have h2 : Tendsto (fun k : ℝ => -√k) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).neg
    refine ((tendsto_inv_nhdsGT_zero.comp hs).atTop_add h2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk using (e k hk).symm
  · have h1 : Tendsto (fun k : ℝ => -√k) atTop atBot :=
      tendsto_neg_atTop_atBot.comp Real.tendsto_sqrt_atTop
    have h2 : Tendsto (fun k : ℝ => (√k)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
    refine (h1.atBot_add h2).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    rw [e k hk]
    ring

/-- `√(16/25) = 4/5`. -/
theorem akh_sqrt_16_25 : √(16 / 25 : ℝ) = 4 / 5 := by
  rw [show (16 / 25 : ℝ) = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Acemoglu, Exercise 11.11, MS p. 438, **false for §11.2 as printed** (human capital not
diluted, `n_h = 0`). With `f(k) = 2√k`, `δ_k = δ_h = 1/20`, `ρ = 1/2`, `θ = 1`: at `n = 0` the
root of (11.26) is `k* = 1` and at `n = 9/20` it is `k* = 16/25`; both economies satisfy the
hypotheses of Proposition 11.3, and their growth rates are `9/20` and `7/10`. So the claim
"population growth has no effect on the equilibrium growth rate" fails for the printed model. -/
theorem exercise_11_11_human_capital_printed_false :
    ¬ ∀ n1 n2 k1 k2 : ℝ, 0 < k1 → 0 < k2 →
      1 / √k1 - 1 / 20 - n1 = 2 * √k1 - k1 * (1 / √k1) - 1 / 20 - 0 →
      (1 / √k1 > 1 / 2 + 1 / 20 ∧ 1 / 2 + 1 / 20 > (1 - 1) * (1 / √k1 - 1 / 20) + n1 * 1 + 1 / 20) →
      1 / √k2 - 1 / 20 - n2 = 2 * √k2 - k2 * (1 / √k2) - 1 / 20 - 0 →
      (1 / √k2 > 1 / 2 + 1 / 20 ∧ 1 / 2 + 1 / 20 > (1 - 1) * (1 / √k2 - 1 / 20) + n2 * 1 + 1 / 20) →
      akG (1 / √k1) (1 / 20) (1 / 2) 1 = akG (1 / √k2) (1 / 20) (1 / 2) 1 := by
  intro h
  have := h 0 (9 / 20) 1 (16 / 25) one_pos (by norm_num)
    (by simp only [Real.sqrt_one]; norm_num) (by simp only [Real.sqrt_one]; norm_num)
    (by rw [akh_sqrt_16_25]; norm_num) (by rw [akh_sqrt_16_25]; norm_num)
  rw [Real.sqrt_one, akh_sqrt_16_25] at this
  unfold akG at this
  norm_num at this

/-- Acemoglu, Proposition 11.3, MS p. 425, a concrete instance (non-vacuity): `f(k) = 2√k`,
`n = n_h = 0`, `δ_k = δ_h = 1/20`, `ρ = 1/2`, log utility, `x₀ = 1`: (11.26) holds at
`k* = 1`, the hypotheses hold, and the balanced plan is an equilibrium with `g* = 9/20`. -/
theorem proposition_11_3_instance :
    akG (1 / √1) (1 / 20) (1 / 2) 1 = 9 / 20 ∧
    AKHEquilibrium (1 / 2) 0 0 (1 / 20) (1 / 20) Real.log (fun x => 2 * √x) (fun x => 1 / √x) 1
      (fun t => 1 / (1 + 1) * (1 * Real.exp (akG (1 / √1) (1 / 20) (1 / 2) 1 * t)))
      (fun t => 1 / (1 + 1) * (1 * Real.exp (akG (1 / √1) (1 / 20) (1 / 2) 1 * t)))
      (fun t => (1 / √1 - 1 / 20 - 0 - akG (1 / √1) (1 / 20) (1 / 2) 1) *
        (1 * Real.exp (akG (1 / √1) (1 / 20) (1 / 2) 1 * t)))
      (fun t => (akG (1 / √1) (1 / 20) (1 / 2) 1 + 1 / 20 + 0) *
        (1 / (1 + 1) * (1 * Real.exp (akG (1 / √1) (1 / 20) (1 / 2) 1 * t)))) := by
  obtain ⟨hfd, hanti, hf'c⟩ := akh_sqrt_technology
  refine ⟨by simp only [Real.sqrt_one]; unfold akG; norm_num, ?_⟩
  exact (proposition_11_3 (ρ := 1 / 2) (θ := 1) (n := 0) (nh := 0) (δk := 1 / 20)
    (δh := 1 / 20) (x0 := 1) (ks := 1) one_pos one_pos one_pos hfd hanti hf'c
    (by simp only [Real.sqrt_one]; norm_num)
    ⟨by simp only [Real.sqrt_one]; norm_num, by simp only [Real.sqrt_one]; norm_num⟩
    ak_log_utility.1 ak_log_utility.2).2.1

end AKHPopulation

end Acemoglu.EndogenousGrowth

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The two-sector AK model (Acemoglu, §11.3)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 11, §11.3 (MS pp. 426–429), Rebelo's
two-sector model: consumption `C = B K_C^α L^{1−α}` (11.27), investment `I = A K_I` (11.28),
`K̇ = I − δK`, `K_C = (1 − κ)K`, `K_I = κK`, the consumption good the numeraire.

* A household certificate for exponential paths with a constant return and an arbitrary wage
  path (`investSpecific_household_exp`, from the Chapter 8 `household_sufficiency`).
* Firms: the marginal products in the consumption sector (`investSpecific_mpk`,
  `investSpecific_mpl`); the capital allocation `κ ∈ (0, 1)` maximises the value of output iff
  returns are equalised, (11.29) (`equation_11_29`).
* Growth of the relative price, consumption and the wage along any path of `K_C`
  (`investSpecific_price_growth`, `investSpecific_output_growth`, `investSpecific_wage_growth`);
  (11.30) on a path with constant `κ` (`equation_11_30`).
* (11.31): wealth `p_I k / p_C` in consumption units earns `r_I/p_I + ṗ_I/p_I − ṗ_C/p_C`
  (`equation_11_31`), and on the BGP `r_C = A − δ − (1 − α)g_K` (`equation_11_31_bgp`).
* (11.32)–(11.34) (`equation_11_32`, `equation_11_33_34`, `investSpecific_denom_pos`); the
  Euler equation forces `K̇_C/K_C = g_K` at every date, not only on a BGP
  (`investSpecific_euler_every_t`).
* Proposition 11.4, corrected: with `α(1 − θ)(A − δ) < ρ` (bounded utility, `κ < 1`) and
  `g_K > −δ` (`κ > 0`), the path with `κ = (g_K + δ)/A` from `t = 0` is an equilibrium: firms
  optimise, the household optimises (catching-up, against all plans with the no-Ponzi
  condition), consumption and the wage grow at `αg_K`, capital at `g_K` (`proposition_11_4`);
  every path satisfying the household's Euler equation and transversality condition is this
  one (`proposition_11_4_unique`, through AKMM `ak_footnote_24_unique`). Without the bound the
  claimed growth rate of capital is infeasible (`proposition_11_4_printed_false`).
* Capital deepening `K/C` grows at `(1 − α)g_K` (`investSpecific_capital_deepening`); growth
  falls with `ρ` (`investSpecific_growth_anti_rho`).
-/

namespace Acemoglu.EndogenousGrowth

open Real Filter Topology Set
open Acemoglu.NeoclassicalGrowth

section InvestSpecificHousehold

/-- `exp(bT) → 0` for `b < 0`, times any constant. -/
theorem investSpecific_const_mul_exp_tendsto {C b : ℝ} (hb : b < 0) :
    Tendsto (fun T => C * Real.exp (b * T)) atTop (𝓝 0) := by
  have h : Tendsto (fun T => Real.exp (b * T)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hb)
  simpa using h.const_mul C

/-- A household certificate for exponential paths (Acemoglu, §8.2 applied in §§11.3–11.4). With
a constant interest rate `r`, CRRA marginal utility `u'(c) = c^{−θ}`, the Euler equation
`θg = r − ρ` and `g < r`, the plan `a(t) = a₀e^{gt}`, `c(t) = c₀e^{gt}` is optimal (catching-up,
against every plan with the no-Ponzi-game condition) for any wage path that makes its flow
budget hold. -/
theorem investSpecific_household_exp {ρ θ r g c0 a0 : ℝ} {u w : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y)
    (hc0 : 0 < c0) (heuler : θ * g = r - ρ) (hgr : g < r)
    (hbudget : ∀ t, 0 ≤ t →
      g * (a0 * Real.exp (g * t)) = r * (a0 * Real.exp (g * t)) + w t - c0 * Real.exp (g * t)) :
    HouseholdOptimal ρ 0 u (fun _ => r) w a0 (fun s => a0 * Real.exp (g * s))
      (fun s => c0 * Real.exp (g * s)) := by
  have hexp : ∀ (b : ℝ) (C : ℝ) (t : ℝ), HasDerivAt (fun s => C * Real.exp (b * s))
      (b * (C * Real.exp (b * t))) t := fun b C t => by
    have := ((hasDerivAt_id' t).const_mul b).exp.const_mul C
    convert this using 1; ring
  have hμ : ∀ t, (c0 * Real.exp (g * t)) ^ (-θ) = c0 ^ (-θ) * Real.exp ((-θ * g) * t) := by
    intro t
    rw [Real.mul_rpow hc0.le (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2; ring
  refine (household_sufficiency (n := 0) (r := fun _ => r) (u' := fun y => y ^ (-θ))
    (μ := fun t => c0 ^ (-θ) * Real.exp ((-θ * g) * t)) continuous_const hconc hu
    (fun y hy => Real.rpow_pos_of_pos hy _) (by simp) (fun t _ => by positivity)
    (by fun_prop) (fun t ht => ?_) (fun t _ => (hμ t).symm) (fun t _ => ?_) ?_).2
  · convert hexp g a0 t using 1
    have := hbudget t ht
    linarith
  · convert hexp (-θ * g) (c0 ^ (-θ)) t using 1
    rw [← heuler]; ring
  · have e : ∀ T, Real.exp (-(ρ - 0) * T) * (c0 ^ (-θ) * Real.exp ((-θ * g) * T)) *
        (a0 * Real.exp (g * T)) = (c0 ^ (-θ) * a0) * Real.exp ((g - r) * T) := fun T => by
      have : Real.exp (-(ρ - 0) * T) * Real.exp ((-θ * g) * T) * Real.exp (g * T) =
          Real.exp ((g - r) * T) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        linear_combination (-T) * heuler
      rw [← this]; ring
    simp only [e]
    exact investSpecific_const_mul_exp_tendsto (by linarith)

end InvestSpecificHousehold

section InvestSpecificFirms

/-- Acemoglu, (11.33), MS p. 429: the BGP growth rate of capital,
`g_K* = (A − δ − ρ)/(1 − α(1 − θ))`. -/
noncomputable def investSpecificGK (A δ ρ α θ : ℝ) : ℝ := (A - δ - ρ) / (1 - α * (1 - θ))

/-- Acemoglu, Proposition 11.4, MS p. 429: the constant share of capital in the investment
sector, `κ = (g_K + δ)/A` (so that `K̇/K = Aκ − δ = g_K`). -/
noncomputable def investSpecificKappa (A δ ρ α θ : ℝ) : ℝ := (investSpecificGK A δ ρ α θ + δ) / A

/-- Acemoglu, (11.27), MS p. 426: consumption-sector output `B K_C^α L^{1−α}`. -/
noncomputable def investSpecificOutput (B α L KC : ℝ) : ℝ := B * KC ^ α * L ^ (1 - α)

/-- Acemoglu, (11.29), MS p. 427: the relative price of investment goods with `p_C = 1`,
`p_I = αB(L/K_C)^{1−α}/A`. -/
noncomputable def investSpecificPrice (A B α L KC : ℝ) : ℝ := α * B * (L / KC) ^ (1 - α) / A

/-- Acemoglu, MS p. 429: the wage with `p_C = 1`, `w = (1 − α)B(K_C/L)^α`. -/
noncomputable def investSpecificWage (B α L KC : ℝ) : ℝ := (1 - α) * B * (KC / L) ^ α

/-- The denominator of (11.33), `1 − α(1 − θ)`, is positive for `α ∈ (0, 1)`, `θ > 0`. -/
theorem investSpecific_denom_pos {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) :
    0 < 1 - α * (1 - θ) := by nlinarith

/-- `(L/X)^{1−α} = L^{1−α}X^{α−1}` for `L, X > 0`. -/
theorem investSpecific_rpow_ratio {α L X : ℝ} (hL : 0 < L) (hX : 0 < X) :
    (L / X) ^ (1 - α) = L ^ (1 - α) * X ^ (α - 1) := by
  rw [Real.div_rpow hL.le hX.le, show α - 1 = -(1 - α) by ring, Real.rpow_neg hX.le]
  ring

/-- Acemoglu, MS p. 429: the wage is the labour share of consumption output per worker,
`w = (1 − α)C/L`. -/
theorem investSpecific_wage_eq {B α L X : ℝ} (hL : 0 < L) (hX : 0 ≤ X) :
    investSpecificWage B α L X = (1 - α) * investSpecificOutput B α L X / L := by
  unfold investSpecificWage investSpecificOutput
  rw [Real.div_rpow hX hL.le, Real.rpow_sub hL, Real.rpow_one]
  have : 0 < L ^ α := Real.rpow_pos_of_pos hL α
  field_simp

/-- The value of the capital in the consumption sector at the price `p_I`:
`p_I K_C = αC/A`. -/
theorem investSpecific_price_mul {A B α L X : ℝ} (hL : 0 < L) (hX : 0 < X) :
    investSpecificPrice A B α L X * X = α * investSpecificOutput B α L X / A := by
  unfold investSpecificPrice investSpecificOutput
  rw [investSpecific_rpow_ratio hL hX, Real.rpow_sub_one hX.ne']
  field_simp

/-- Acemoglu, MS p. 427: the marginal product of capital in the consumption sector, valued at
`p_C`, is `p_C αB(L/K_C)^{1−α}`. -/
theorem investSpecific_mpk {B α L pC KC : ℝ} (hL : 0 < L) (hKC : 0 < KC) :
    HasDerivAt (fun x => pC * investSpecificOutput B α L x)
      (pC * α * B * (L / KC) ^ (1 - α)) KC := by
  have h := (((hasDerivAt_id KC).rpow_const (p := α) (Or.inl hKC.ne')).const_mul (pC * B)).mul_const
    (L ^ (1 - α))
  convert h using 1
  · funext x; simp only [investSpecificOutput, id]; ring
  · rw [investSpecific_rpow_ratio hL hKC]; simp only [id]; ring

/-- Acemoglu, MS p. 429: the marginal product of labour in the consumption sector, valued at
`p_C`, is `p_C w` with `w = (1 − α)B(K_C/L)^α`. -/
theorem investSpecific_mpl {B α L pC KC : ℝ} (hL : 0 < L) (hKC : 0 ≤ KC) :
    HasDerivAt (fun l => pC * investSpecificOutput B α l KC)
      (pC * investSpecificWage B α L KC) L := by
  have h := ((hasDerivAt_id L).rpow_const (p := 1 - α) (Or.inl hL.ne')).const_mul
    (pC * B * KC ^ α)
  convert h using 1
  · funext l; simp only [investSpecificOutput, id]; ring
  · simp only [investSpecificWage, id]
    rw [Real.div_rpow hKC hL.le, show 1 - α - 1 = -α by ring, Real.rpow_neg hL.le]
    ring

/-- Acemoglu, (11.29), MS p. 427: **return equalisation**. With prices `p_I`, `p_C > 0` and an
interior share `κ ∈ (0, 1)` of capital in the investment sector, `κ` maximises the value of
output `p_I A κK + p_C B((1 − κ)K)^α L^{1−α}` over `[0, 1]` iff
`p_I A = p_C αB(L/((1 − κ)K))^{1−α}`. -/
theorem equation_11_29 {A B α L K pI pC κ : ℝ} (hB : 0 < B) (hα0 : 0 < α) (hα1 : α < 1)
    (hL : 0 < L) (hK : 0 < K) (hpC : 0 < pC) (hκ : κ ∈ Ioo 0 1) :
    IsMaxOn (fun κ' => pI * A * (κ' * K) + pC * investSpecificOutput B α L ((1 - κ') * K))
        (Icc 0 1) κ ↔
      pI * A = pC * α * B * (L / ((1 - κ) * K)) ^ (1 - α) := by
  have hX : 0 < (1 - κ) * K := mul_pos (by linarith [hκ.2]) hK
  constructor
  · intro hmax
    have hloc := hmax.isLocalMax (Icc_mem_nhds hκ.1 hκ.2)
    have h1 : HasDerivAt (fun κ' => (1 - κ') * K) (-K) κ :=
      (((hasDerivAt_id' κ).const_sub 1).mul_const K).congr_deriv (by ring)
    have hd := ((hasDerivAt_id κ).mul_const K).const_mul (pI * A) |>.add
      ((investSpecific_mpk (B := B) (α := α) (pC := pC) hL hX).comp κ h1)
    have h0 := hloc.hasDerivAt_eq_zero hd
    simp only [one_mul] at h0
    have : K * (pI * A - pC * α * B * (L / ((1 - κ) * K)) ^ (1 - α)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hK.ne'
    · linarith
  · intro hfoc κ' hκ'
    rw [Set.mem_ofPred_eq]
    have hY : 0 ≤ (1 - κ') * K := mul_nonneg (by linarith [hκ'.2]) hK.le
    have htan := AKMM.Growth.istc_rpow_tangent hα0 hα1 hX hY
    have hc : 0 ≤ pC * B * L ^ (1 - α) := by positivity
    have hp : pC * α * B * (L / ((1 - κ) * K)) ^ (1 - α) =
        pC * B * L ^ (1 - α) * (α * ((1 - κ) * K) ^ (α - 1)) := by
      rw [investSpecific_rpow_ratio hL hX]; ring
    unfold investSpecificOutput
    have := mul_le_mul_of_nonneg_left htan hc
    rw [hfoc, hp]
    linarith

/-- Acemoglu, MS p. 428: along any path of `K_C`, the relative price `p_I = αB(L/K_C)^{1−α}/A`
grows at `−(1 − α)K̇_C/K_C`. -/
theorem investSpecific_price_growth {A B α L t x' : ℝ} {X : ℝ → ℝ} (hL : 0 < L) (hX : 0 < X t)
    (hd : HasDerivAt X x' t) :
    HasDerivAt (fun s => investSpecificPrice A B α L (X s))
      (-(1 - α) * (x' / X t) * investSpecificPrice A B α L (X t)) t := by
  have hq : L / X t ≠ 0 := (div_pos hL hX).ne'
  have h1 := ((((hasDerivAt_const t L).div hd hX.ne').rpow_const (p := 1 - α)
    (Or.inl hq)).const_mul (α * B)).div_const A
  refine h1.congr_deriv ?_
  have e : (L / X t) ^ (1 - α) = (L / X t) ^ (-α) * (L / X t) := by
    rw [show (1 : ℝ) - α = -α + 1 by ring, Real.rpow_add_one hq]
  simp only [investSpecificPrice, Pi.div_apply]
  rw [e, show (1 : ℝ) - α - 1 = -α by ring]
  have hXt := hX.ne'
  field_simp
  ring

/-- Acemoglu, MS p. 428: along any path of `K_C`, consumption `C = BK_C^αL^{1−α}` grows at
`αK̇_C/K_C`. -/
theorem investSpecific_output_growth {B α L t x' : ℝ} {X : ℝ → ℝ} (hX : 0 < X t)
    (hd : HasDerivAt X x' t) :
    HasDerivAt (fun s => investSpecificOutput B α L (X s))
      (α * (x' / X t) * investSpecificOutput B α L (X t)) t := by
  have h := ((hd.rpow_const (p := α) (Or.inl hX.ne')).const_mul B).mul_const (L ^ (1 - α))
  refine h.congr_deriv ?_
  simp only [investSpecificOutput]
  rw [Real.rpow_sub_one hX.ne']
  field_simp

/-- Acemoglu, MS p. 429: along any path of `K_C`, the wage `(1 − α)B(K_C/L)^α` grows at
`αK̇_C/K_C`. -/
theorem investSpecific_wage_growth {B α L t x' : ℝ} {X : ℝ → ℝ} (hL : 0 < L) (hX : 0 < X t)
    (hd : HasDerivAt X x' t) :
    HasDerivAt (fun s => investSpecificWage B α L (X s))
      (α * (x' / X t) * investSpecificWage B α L (X t)) t := by
  have hq : X t / L ≠ 0 := (div_pos hX hL).ne'
  have h := ((hd.div_const L).rpow_const (p := α) (Or.inl hq)).const_mul ((1 - α) * B)
  refine h.congr_deriv ?_
  simp only [investSpecificWage]
  rw [Real.rpow_sub_one hq]
  have hXt := hX.ne'
  have hL' := hL.ne'
  field_simp

/-- Acemoglu, (11.30), MS p. 428: with a constant share `κ < 1` and `K̇ = g_K K`, the relative
price of investment goods falls at `ṗ_I/p_I = −(1 − α)g_K`. -/
theorem equation_11_30 {A B α L κ gK t : ℝ} {K : ℝ → ℝ} (hL : 0 < L) (hκ : κ < 1)
    (hK : 0 < K t) (hd : HasDerivAt K (gK * K t) t) :
    HasDerivAt (fun s => investSpecificPrice A B α L ((1 - κ) * K s))
      (-(1 - α) * gK * investSpecificPrice A B α L ((1 - κ) * K t)) t := by
  have hX : 0 < (1 - κ) * K t := mul_pos (by linarith) hK
  have h := investSpecific_price_growth (A := A) (B := B) (α := α)
    (X := fun s => (1 - κ) * K s) hL hX (hd.const_mul (1 - κ))
  refine h.congr_deriv ?_
  have h1 : (1 : ℝ) - κ ≠ 0 := (by linarith : (0 : ℝ) < 1 - κ).ne'
  have h2 := hK.ne'
  field_simp

/-- Acemoglu, (11.31), MS p. 428: **the return in consumption units**. A household holding `k`
units of capital, earning `r_I` per unit (in currency) and saving `p_C(w − c)`, so that
`p_I k̇ = r_I k + p_C(w − c)`, has wealth `a = p_I k/p_C` in consumption units with
`ȧ = r_C a + w − c`, `r_C = r_I/p_I + ṗ_I/p_I − ṗ_C/p_C`. -/
theorem equation_11_31 {t rI w c pI' pC' : ℝ} {pI pC k : ℝ → ℝ} (hpI : 0 < pI t)
    (hpC : 0 < pC t) (hdpI : HasDerivAt pI pI' t) (hdpC : HasDerivAt pC pC' t)
    (hk : HasDerivAt k ((rI * k t + pC t * (w - c)) / pI t) t) :
    HasDerivAt (fun s => pI s * k s / pC s)
      ((rI / pI t + pI' / pI t - pC' / pC t) * (pI t * k t / pC t) + w - c) t := by
  have h := (hdpI.mul hk).div hdpC hpC.ne'
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply]
  have := hpI.ne'
  have := hpC.ne'
  field_simp
  ring

/-- Acemoglu, MS p. 428: on the BGP, with `p_C = 1`, `r_I/p_I = A − δ` and (11.30), the
consumption-denominated return is `r_C = A − δ − (1 − α)g_K`. -/
theorem equation_11_31_bgp {A δ α gK rI pI pI' : ℝ} (hrI : rI / pI = A - δ)
    (h30 : pI' / pI = -(1 - α) * gK) :
    rI / pI + pI' / pI - 0 = A - δ - (1 - α) * gK := by
  rw [hrI, h30]; ring

/-- Acemoglu, (11.32), MS p. 428: the Euler equation `θg_C = r_C − ρ` with
`r_C = A − δ − (1 − α)g_K` gives `g_C = (A − δ − (1 − α)g_K − ρ)/θ`. -/
theorem equation_11_32 {A δ ρ θ α gK gC rC : ℝ} (hθ : 0 < θ) (heuler : θ * gC = rC - ρ)
    (hrC : rC = A - δ - (1 - α) * gK) :
    gC = (A - δ - (1 - α) * gK - ρ) / θ := by
  rw [eq_div_iff hθ.ne', ← hrC, ← heuler]; ring

/-- Acemoglu, (11.33)–(11.34), MS p. 429: `g_C = αg_K` (from (11.27) with constant `κ`) and the
Euler equation (11.32) give `g_K* = (A − δ − ρ)/(1 − α(1 − θ))` and `g_C* = αg_K*`. -/
theorem equation_11_33_34 {A δ ρ θ α gK gC : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ)
    (hgC : gC = α * gK) (heuler : θ * gC = A - δ - (1 - α) * gK - ρ) :
    gK = investSpecificGK A δ ρ α θ ∧ gC = α * investSpecificGK A δ ρ α θ := by
  have hD := investSpecific_denom_pos hα0 hα1 hθ
  have hgK : gK = investSpecificGK A δ ρ α θ := by
    unfold investSpecificGK
    rw [eq_div_iff hD.ne']
    rw [hgC] at heuler
    linarith
  exact ⟨hgK, by rw [hgC, hgK]⟩

/-- Acemoglu, §11.3, MS p. 428 (sharpened): the Euler equation holds at every date, and with
(11.27), (11.29) and (11.31) it forces `K̇_C/K_C = g_K*` at every date, not only on a BGP. -/
theorem investSpecific_euler_every_t {A B α L δ ρ θ t x' p' : ℝ} {X : ℝ → ℝ} (hA : 0 < A)
    (hB : 0 < B) (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) (hL : 0 < L) (hX : 0 < X t)
    (hd : HasDerivAt X x' t) (hp : HasDerivAt (fun s => investSpecificPrice A B α L (X s)) p' t)
    (heuler : HasDerivAt (fun s => investSpecificOutput B α L (X s))
      (investSpecificOutput B α L (X t) *
        ((A - δ + p' / investSpecificPrice A B α L (X t)) - ρ) / θ) t) :
    x' = investSpecificGK A δ ρ α θ * X t := by
  have hp' := hp.unique (investSpecific_price_growth (A := A) (B := B) (α := α) hL hX hd)
  have hP : 0 < investSpecificPrice A B α L (X t) := by
    unfold investSpecificPrice; positivity
  have hY : 0 < investSpecificOutput B α L (X t) := by
    unfold investSpecificOutput; positivity
  have hy := heuler.unique (investSpecific_output_growth (B := B) (α := α) (L := L) hX hd)
  rw [hp', mul_div_assoc, mul_div_cancel_right₀ _ hP.ne'] at hy
  have hg : θ * (α * (x' / X t)) = A - δ - (1 - α) * (x' / X t) - ρ := by
    field_simp at hy
    have hXt := hX.ne'
    field_simp
    linarith
  have := (equation_11_33_34 (gK := x' / X t) hα0 hα1 hθ rfl hg).1
  rw [← this]
  field_simp

end InvestSpecificFirms

section InvestSpecificProposition

/-- Consumption output along an exponential path of `K_C`: `C(X₀e^{gt}) = C(X₀)e^{αgt}`. -/
theorem investSpecific_output_exp {B α L X0 g t : ℝ} (hX0 : 0 ≤ X0) :
    investSpecificOutput B α L (X0 * Real.exp (g * t)) =
      investSpecificOutput B α L X0 * Real.exp (α * g * t) := by
  unfold investSpecificOutput
  rw [Real.mul_rpow hX0 (Real.exp_pos _).le, ← Real.exp_mul,
    show g * t * α = α * g * t by ring]
  ring

/-- The relative price along an exponential path of `K_C`:
`p_I(X₀e^{gt}) = p_I(X₀)e^{−(1−α)gt}`. -/
theorem investSpecific_price_exp {A B α L X0 g t : ℝ} (hL : 0 < L) (hX0 : 0 < X0) :
    investSpecificPrice A B α L (X0 * Real.exp (g * t)) =
      investSpecificPrice A B α L X0 * Real.exp (-(1 - α) * g * t) := by
  unfold investSpecificPrice
  have e : L / (X0 * Real.exp (g * t)) = (L / X0) * Real.exp (-g * t) := by
    rw [neg_mul, Real.exp_neg]; field_simp
  rw [e, Real.mul_rpow (div_pos hL hX0).le (Real.exp_pos _).le, ← Real.exp_mul,
    show -g * t * (1 - α) = -(1 - α) * g * t by ring]
  ring

/-- Acemoglu, Proposition 11.4, MS p. 429: under `α(1 − θ)(A − δ) < ρ` and `g_K* > −δ`, the
share `κ = (g_K* + δ)/A` lies in `(0, 1)`, `Aκ = g_K* + δ` and `A(1 − κ) = A − δ − g_K* > 0`. -/
theorem investSpecific_kappa_facts {A δ ρ α θ : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : 0 < θ) (hbound : α * (1 - θ) * (A - δ) < ρ) (hpos : -δ < investSpecificGK A δ ρ α θ) :
    investSpecificKappa A δ ρ α θ ∈ Ioo 0 1 ∧
      A * investSpecificKappa A δ ρ α θ = investSpecificGK A δ ρ α θ + δ ∧
      A * (1 - investSpecificKappa A δ ρ α θ) = A - δ - investSpecificGK A δ ρ α θ ∧
      0 < A - δ - investSpecificGK A δ ρ α θ := by
  have hD := investSpecific_denom_pos hα0 hα1 hθ
  set g := investSpecificGK A δ ρ α θ with hg
  have hgD : g * (1 - α * (1 - θ)) = A - δ - ρ := by
    rw [hg]; unfold investSpecificGK; exact div_mul_cancel₀ _ hD.ne'
  have hm : 0 < A - δ - g := by
    have h : (A - δ - g) * (1 - α * (1 - θ)) = ρ - α * (1 - θ) * (A - δ) := by
      rw [sub_mul, hgD]; ring
    have : 0 < (A - δ - g) * (1 - α * (1 - θ)) := by rw [h]; linarith
    exact (pos_iff_pos_of_mul_pos this).mpr hD
  have hAκ : A * investSpecificKappa A δ ρ α θ = g + δ := by
    unfold investSpecificKappa; rw [← hg]; field_simp
  refine ⟨⟨?_, ?_⟩, hAκ, by linear_combination (-1 : ℝ) * hAκ, hm⟩
  · unfold investSpecificKappa; rw [← hg]; exact div_pos (by linarith) hA
  · unfold investSpecificKappa; rw [← hg, div_lt_one hA]; linarith

/-- Acemoglu, Proposition 11.4, MS p. 429, **corrected** (existence). Let `α ∈ (0, 1)`,
`A, B, θ, L, K(0) > 0`, `α(1 − θ)(A − δ) < ρ` (bounded utility; equivalently `κ < 1`) and
`g_K* > −δ` (`κ > 0`). The path `K(t) = K(0)e^{g_K* t}` with the constant share
`κ = (g_K* + δ)/A` from `t = 0`, `C = B((1 − κ)K)^αL^{1−α}`, `p_I` from (11.29) and
`w = (1 − α)B((1 − κ)K/L)^α` is an equilibrium with the consumption good the numeraire:
`K̇ = AκK − δK`; at every date `κ` maximises the value of output (return equalisation) and the
wage is the marginal product of labour; `ṗ_I/p_I = −(1 − α)g_K*` (11.30), so (11.31) gives
`r_C = A − δ − (1 − α)g_K*`; consumption and the wage grow at `αg_K*` (11.34); and the
household (per-capita wealth `p_I K/L`, consumption `C/L`) is optimal at the return `r_C` and
the wage path `w`, against every plan with the no-Ponzi-game condition. -/
theorem proposition_11_4 {A B α δ ρ θ L K0 : ℝ} {u : ℝ → ℝ} (hA : 0 < A) (hB : 0 < B)
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) (hL : 0 < L) (hK0 : 0 < K0)
    (hbound : α * (1 - θ) * (A - δ) < ρ) (hpos : -δ < investSpecificGK A δ ρ α θ)
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y) :
    let gK := investSpecificGK A δ ρ α θ
    let κ := investSpecificKappa A δ ρ α θ
    let K := fun t => K0 * Real.exp (gK * t)
    let C := fun t => investSpecificOutput B α L ((1 - κ) * K t)
    let pI := fun t => investSpecificPrice A B α L ((1 - κ) * K t)
    let w := fun t => investSpecificWage B α L ((1 - κ) * K t)
    κ ∈ Ioo 0 1 ∧ (∀ t, HasDerivAt K (A * (κ * K t) - δ * K t) t) ∧
      (∀ t, IsMaxOn (fun κ' => pI t * A * (κ' * K t) +
        1 * investSpecificOutput B α L ((1 - κ') * K t)) (Icc 0 1) κ) ∧
      (∀ t, HasDerivAt (fun l => 1 * investSpecificOutput B α l ((1 - κ) * K t)) (1 * w t) L) ∧
      (∀ t, HasDerivAt pI (-(1 - α) * gK * pI t) t) ∧
      (∀ t, HasDerivAt C (α * gK * C t) t) ∧ (∀ t, HasDerivAt w (α * gK * w t) t) ∧
      HouseholdOptimal ρ 0 u (fun _ => A - δ - (1 - α) * gK) w (pI 0 * K 0 / L)
        (fun t => pI t * K t / L) (fun t => C t / L) := by
  intro gK κ K C pI w
  obtain ⟨hκ, hAκ, hA1κ, hm⟩ : κ ∈ Ioo 0 1 ∧ A * κ = gK + δ ∧ A * (1 - κ) = A - δ - gK ∧
      0 < A - δ - gK := investSpecific_kappa_facts hA hα0 hα1 hθ hbound hpos
  have hD := investSpecific_denom_pos hα0 hα1 hθ
  have hgD : gK * (1 - α * (1 - θ)) = A - δ - ρ := by
    simp only [gK]; unfold investSpecificGK; exact div_mul_cancel₀ _ hD.ne'
  have h1κ : 0 < 1 - κ := by linarith [hκ.2]
  have hKd : ∀ t, HasDerivAt K (gK * K t) t := fun t =>
    (((hasDerivAt_id' t).const_mul gK).exp.const_mul K0).congr_deriv (by simp only [K]; ring)
  have hKpos : ∀ t, 0 < K t := fun t => mul_pos hK0 (Real.exp_pos _)
  have hX : ∀ t, 0 < (1 - κ) * K t := fun t => mul_pos h1κ (hKpos t)
  have hXd : ∀ t, HasDerivAt (fun s => (1 - κ) * K s) ((1 - κ) * (gK * K t)) t :=
    fun t => (hKd t).const_mul (1 - κ)
  have hratio : ∀ t, (1 - κ) * (gK * K t) / ((1 - κ) * K t) = gK := fun t => by
    have := (hKpos t).ne'; have := h1κ.ne'; field_simp
  refine ⟨hκ, fun t => (hKd t).congr_deriv (by linear_combination (-(K t)) * hAκ),
    fun t => (equation_11_29 hB hα0 hα1 hL (hKpos t) one_pos hκ).mpr ?_,
    fun t => investSpecific_mpl (pC := 1) hL (hX t).le,
    fun t => equation_11_30 hL hκ.2 (hKpos t) (hKd t),
    fun t => ?_, fun t => ?_, ?_⟩
  · change investSpecificPrice A B α L ((1 - κ) * K t) * A = _
    unfold investSpecificPrice
    rw [div_mul_cancel₀ _ hA.ne', one_mul]
  · have h := investSpecific_output_growth (B := B) (α := α) (L := L)
      (X := fun s => (1 - κ) * K s) (hX t) (hXd t)
    rw [hratio t] at h
    exact h
  · have h := investSpecific_wage_growth (B := B) (α := α)
      (X := fun s => (1 - κ) * K s) hL (hX t) (hXd t)
    rw [hratio t] at h
    exact h
  · set Y0 := investSpecificOutput B α L ((1 - κ) * K0)
    have hC : ∀ t, C t = Y0 * Real.exp ((α * gK) * t) := fun t => by
      simp only [C, K]
      rw [show (1 - κ) * (K0 * Real.exp (gK * t)) = ((1 - κ) * K0) * Real.exp (gK * t) by ring,
        investSpecific_output_exp (mul_pos h1κ hK0).le]
    have hC0 : C 0 = Y0 := by rw [hC 0]; simp
    have hpK : ∀ t, pI t * K t = α * C t / (A * (1 - κ)) := fun t => by
      have h : pI t * ((1 - κ) * K t) = α * C t / A := investSpecific_price_mul hL (hX t)
      have := h1κ.ne'; have := hA.ne'
      calc pI t * K t = pI t * ((1 - κ) * K t) / (1 - κ) := by field_simp
        _ = α * C t / (A * (1 - κ)) := by rw [h]; field_simp
    have hw : ∀ t, w t = (1 - α) * C t / L := fun t => investSpecific_wage_eq hL (hX t).le
    have ha : (fun t => pI t * K t / L) =
        fun s => (pI 0 * K 0 / L) * Real.exp ((α * gK) * s) := by
      funext s
      rw [hpK s, hpK 0, hC s, hC0]
      ring
    have hc : (fun t => C t / L) = fun s => (C 0 / L) * Real.exp ((α * gK) * s) := by
      funext s
      rw [hC s, hC0]
      ring
    have hY0 : 0 < Y0 := by
      simp only [Y0, investSpecificOutput]
      exact mul_pos (mul_pos hB (Real.rpow_pos_of_pos (mul_pos h1κ hK0) α))
        (Real.rpow_pos_of_pos hL _)
    have ha0 : (pI 0 * K 0 / L) * (A * (1 - κ)) = α * (C 0 / L) := by
      rw [hpK 0]
      have := hA.ne'; have := h1κ.ne'; have := hL.ne'
      field_simp
    rw [ha, hc]
    refine investSpecific_household_exp hconc hu (by rw [hC0]; exact div_pos hY0 hL)
      (by linear_combination hgD) (by linarith) (fun t _ => ?_)
    rw [hw t, hC t, hC0]
    set E := Real.exp ((α * gK) * t)
    linear_combination (pI 0 * K 0 / L * E) * hA1κ - E * ha0 - (α * E / L) * hC0

/-- Acemoglu, Proposition 11.4 and MS p. 429 ("no transitional dynamics"), **uniqueness** among
paths satisfying the household's first-order conditions. Let `K_C = X > 0` and
`K̇ = (A − δ)K − AX` (that is, `K̇ = AκK − δK` with `X = (1 − κ)K`), let `p_I` be given by
(11.29) and let the Euler equation `Ċ/C = (r_C − ρ)/θ` hold at every date with
`r_C = A − δ + ṗ_I/p_I` (11.31). If the transversality condition `e^{−ρT}u'(c)a → 0` holds for
`c = C/L` and `a = p_I K/L`, then `K(t) = K(0)e^{g_K* t}` and `κ(t) = κ` for all `t ≥ 0`. -/
theorem proposition_11_4_unique {A B α δ ρ θ L : ℝ} {K X X' p' : ℝ → ℝ} (hA : 0 < A)
    (hB : 0 < B) (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) (hL : 0 < L)
    (hbound : α * (1 - θ) * (A - δ) < ρ)
    (hX : ∀ t, 0 ≤ t → 0 < X t) (hXd : ∀ t, 0 ≤ t → HasDerivAt X (X' t) t)
    (hK : ∀ t, 0 ≤ t → HasDerivAt K ((A - δ) * K t - A * X t) t)
    (hp : ∀ t, 0 ≤ t → HasDerivAt (fun s => investSpecificPrice A B α L (X s)) (p' t) t)
    (heuler : ∀ t, 0 ≤ t → HasDerivAt (fun s => investSpecificOutput B α L (X s))
      (investSpecificOutput B α L (X t) *
        ((A - δ + p' t / investSpecificPrice A B α L (X t)) - ρ) / θ) t)
    (htvc : Tendsto (fun T => Real.exp (-ρ * T) * (investSpecificOutput B α L (X T) / L) ^ (-θ) *
      (investSpecificPrice A B α L (X T) * K T / L)) atTop (𝓝 0)) :
    ∀ t, 0 ≤ t → K t = K 0 * Real.exp (investSpecificGK A δ ρ α θ * t) ∧
      X t = (1 - investSpecificKappa A δ ρ α θ) * K t := by
  set g := investSpecificGK A δ ρ α θ with hg
  have hD := investSpecific_denom_pos hα0 hα1 hθ
  have hgD : g * (1 - α * (1 - θ)) = A - δ - ρ := by
    rw [hg]; unfold investSpecificGK; exact div_mul_cancel₀ _ hD.ne'
  have hX'eq : ∀ t, 0 ≤ t → X' t = g * X t := fun t ht =>
    investSpecific_euler_every_t hA hB hα0 hα1 hθ hL (hX t ht) (hXd t ht) (hp t ht) (heuler t ht)
  have hXexp : ∀ t, 0 ≤ t → X t = Real.exp (g * t) * X 0 := fun t ht =>
    SargentStachurski.ContinuousTime.eq_exp_of_hasDerivAt rfl
      (fun s hs => (hXd s hs).congr_deriv (hX'eq s hs)) ht
  have hX0 : 0 < X 0 := hX 0 le_rfl
  have hakG : AKMM.Growth.akG A δ ρ (1 - α * (1 - θ)) = g := rfl
  have hK' : ∀ t, 0 ≤ t → HasDerivAt K ((A - δ) * K t -
      Real.exp ((0 + AKMM.Growth.akG A δ ρ (1 - α * (1 - θ))) * t) * (A * X 0)) t :=
    fun t ht => (hK t ht).congr_deriv (by rw [hXexp t ht, hakG, zero_add]; ring)
  have hbound' : A - δ - ρ < (1 - α * (1 - θ)) * (A - δ - 0) := by nlinarith
  set Q := investSpecificOutput B α L (X 0) / L
  set P := investSpecificPrice A B α L (X 0)
  have hQ : 0 < Q := by
    simp only [Q, investSpecificOutput]
    exact div_pos (mul_pos (mul_pos hB (Real.rpow_pos_of_pos hX0 α))
      (Real.rpow_pos_of_pos hL _)) hL
  have hP : 0 < P := by simp only [P, investSpecificPrice]; positivity
  set M := Q ^ (-θ) * (P / L)
  have hM : 0 < M := by positivity
  have hform : ∀ T, 0 ≤ T → Real.exp (-ρ * T) * (investSpecificOutput B α L (X T) / L) ^ (-θ) *
      (investSpecificPrice A B α L (X T) * K T / L) =
      M * (Real.exp (-(A - δ) * T) * K T) := fun T hT => by
    rw [hXexp T hT, mul_comm (Real.exp (g * T)), investSpecific_output_exp hX0.le,
      investSpecific_price_exp hL hX0,
      show investSpecificOutput B α L (X 0) * Real.exp (α * g * T) / L =
        Q * Real.exp (α * g * T) by simp only [Q]; ring,
      Real.mul_rpow hQ.le (Real.exp_pos _).le, ← Real.exp_mul]
    have e : Real.exp (-ρ * T) * Real.exp (α * g * T * -θ) * Real.exp (-(1 - α) * g * T) =
        Real.exp (-(A - δ) * T) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      linear_combination (-T) * hgD
    rw [← e]
    simp only [M]
    ring
  have htvc' : Tendsto (fun T => (A * X 0) ^ (-(1 - α * (1 - θ))) *
      Real.exp (-(A - δ) * T) * K T) atTop (𝓝 0) := by
    have h := htvc.const_mul ((A * X 0) ^ (-(1 - α * (1 - θ))) / M)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    rw [hform T hT]
    field_simp
  obtain ⟨hc0K, hKt⟩ := AKMM.Growth.ak_footnote_24_unique (n := 0) hD (mul_pos hA hX0)
    hbound' hK' htvc'
  rw [hakG] at hc0K hKt
  intro t ht
  have hKt' : K t = K 0 * Real.exp (g * t) := by rw [hKt t ht, zero_add]
  refine ⟨hKt', ?_⟩
  rw [hXexp t ht, hKt']
  unfold investSpecificKappa
  rw [← hg]
  have := hA.ne'
  field_simp
  linear_combination hc0K

/-- Acemoglu, Proposition 11.4, MS p. 429, **as printed** (no bound on `ρ`): the claim that
capital grows at (11.33) from any `K(0)` fails. With `A = 1`, `δ = 0`, `ρ = 2/5`, `α = 1/2`,
`θ = 1/10` (so `A − δ − ρ > 0`, but `α(1 − θ)(A − δ) ≥ ρ`), `g_K* = 12/11`, while
`K̇/K = Aκ − δ` for a share `κ ∈ [0, 1]`: no feasible allocation grows at `g_K*`. -/
theorem proposition_11_4_printed_false :
    0 < (1 : ℝ) - 0 - 2 / 5 ∧
      ¬ ∃ κ ∈ Icc (0 : ℝ) 1, 1 * κ - 0 = investSpecificGK 1 0 (2 / 5) (1 / 2) (1 / 10) := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨κ, ⟨_, h1⟩, h⟩
  unfold investSpecificGK at h
  norm_num at h
  linarith

/-- Acemoglu, MS p. 429: **continuous capital deepening**. If `K` grows at `g_K` and `C` at
`αg_K`, then `K/C` grows at `(1 − α)g_K`. -/
theorem investSpecific_capital_deepening {α gK t : ℝ} {K C : ℝ → ℝ} (hC : C t ≠ 0)
    (hK : HasDerivAt K (gK * K t) t) (hCd : HasDerivAt C (α * gK * C t) t) :
    HasDerivAt (fun s => K s / C s) ((1 - α) * gK * (K t / C t)) t :=
  (hK.div hCd hC).congr_deriv (by field_simp)

/-- Acemoglu, MS p. 429: a lower discount rate raises the equilibrium growth rate: `g_K*` is
strictly decreasing in `ρ`. -/
theorem investSpecific_growth_anti_rho {A δ α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) :
    StrictAnti (fun ρ => investSpecificGK A δ ρ α θ) := by
  intro ρ₁ ρ₂ h
  unfold investSpecificGK
  exact div_lt_div_of_pos_right (by linarith) (investSpecific_denom_pos hα0 hα1 hθ)

end InvestSpecificProposition

end Acemoglu.EndogenousGrowth

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Exercises 11.12–11.14: the two-sector AK model (Acemoglu, §11.7)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 11, Exercises 11.12–11.14
(MS p. 438).

* Exercise 11.12: with a general CRS consumption technology `C = L h(K_C/L)`, the capital share
  of GDP `C + p_I I` is `ε/(1 − κ + εκ)`, `ε = xh'(x)/h(x)` (`exercise_11_12_share`); a constant
  share with constant `κ` forces a constant `ε` (`exercise_11_12_elasticity`), and a constant `ε`
  along a growing path forces `h(x) = h(x₀)(x/x₀)^ε` on `[x₀, ∞)`: Cobb–Douglas on the region the
  path visits (`exercise_11_12`).
* Exercise 11.13: `∂g_K*/∂α = (A − δ − ρ)(1 − θ)/(1 − α(1 − θ))²` (`exercise_11_13`), positive iff
  `θ < 1` (`exercise_11_13_sign`); the printed claim that a higher `α` raises capital
  accumulation fails for `θ > 1` (`exercise_11_13_printed_false`).
* Exercise 11.14: with `I = A K_I^β L_I^{1−β}`, `β < 1`, no path with constant allocations grows
  at a nonzero constant rate (`exercise_11_14_2`); the steady-state capital–labour ratios
  (`exercise_11_14_steady_state`, `exercise_11_14_ratio`).
-/

namespace Acemoglu.EndogenousGrowth

open Real Filter Topology Set

section InvestSpecificExercises

/-- Acemoglu, Exercise 11.12, MS p. 438: **the capital share of GDP**. Let consumption be
`C = L h(x)` with `x = K_C/L`, investment `I = AκK`, `K_C = (1 − κ)K`, and return equalisation
`p_I A = h'(x)`. Capital income `p_I A K` over GDP `C + p_I I` equals `ε/(1 − κ + εκ)` with
`ε = xh'(x)/h(x)`. -/
theorem exercise_11_12_share {L x h h' κ : ℝ} (hL : 0 < L) (hx : 0 < x) (hh : 0 < h)
    (hh' : 0 ≤ h') (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) :
    h' * (x * L / (1 - κ)) / (L * h + h' * κ * (x * L / (1 - κ))) =
      (x * h' / h) / (1 - κ + (x * h' / h) * κ) := by
  have h1 : 0 < 1 - κ := by linarith
  have h2 : 0 < 1 - κ + x * h' / h * κ := by
    have : 0 ≤ x * h' / h * κ := by positivity
    linarith
  have h3 : 0 < L * h + h' * κ * (x * L / (1 - κ)) := by
    have : 0 ≤ h' * κ * (x * L / (1 - κ)) := by positivity
    have : 0 < L * h := mul_pos hL hh
    linarith
  rw [div_eq_div_iff h3.ne' h2.ne']
  field_simp

/-- Acemoglu, Exercise 11.12, MS p. 438: if the share `s = ε/(1 − κ + εκ)` and `κ` are
constant, so is the elasticity: `ε(1 − sκ) = s(1 − κ)`. -/
theorem exercise_11_12_elasticity {s ε κ : ℝ} (h : s * (1 - κ + ε * κ) = ε) :
    ε * (1 - s * κ) = s * (1 - κ) := by linear_combination -h

/-- Acemoglu, Exercise 11.12, MS p. 438: **Cobb–Douglas is needed**. Let `h` be differentiable
on `(0, ∞)` with derivative `h'`, and let the consumption-sector capital–labour ratio
grow, `x(t) = x₀e^{gt}` with `g > 0`, `x₀ > 0`. If the elasticity `x h'(x)/h(x)` equals `ε` along
the path for all `t ≥ 0` (as a constant capital share forces), then `h(x) = h(x₀)(x/x₀)^ε` for
all `x ≥ x₀`. So without Cobb–Douglas (on the region visited) there is no BGP with a constant
capital share. -/
theorem exercise_11_12 {h h' : ℝ → ℝ} {x0 g ε : ℝ} (hx0 : 0 < x0) (hg : 0 < g)
    (hd : ∀ x, 0 < x → HasDerivAt h (h' x) x)
    (hel : ∀ t, 0 ≤ t → x0 * Real.exp (g * t) * h' (x0 * Real.exp (g * t)) =
      ε * h (x0 * Real.exp (g * t))) :
    ∀ x, x0 ≤ x → h x = h x0 * (x / x0) ^ ε := by
  have hel' : ∀ x, x0 ≤ x → x * h' x = ε * h x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hx0 hx
    set t := Real.log (x / x0) / g
    have ht : 0 ≤ t := div_nonneg (Real.log_nonneg ((one_le_div hx0).mpr hx)) hg.le
    have hxt : x0 * Real.exp (g * t) = x := by
      simp only [t]
      rw [mul_div_cancel₀ _ hg.ne', Real.exp_log (div_pos hxpos hx0)]
      field_simp
    have := hel t ht
    rwa [hxt] at this
  set f := fun y => h y * y ^ (-ε)
  have hf : ∀ y, x0 ≤ y → HasDerivAt f 0 y := fun y hy => by
    have hypos : 0 < y := lt_of_lt_of_le hx0 hy
    have h1 := (hd y hypos).mul ((hasDerivAt_id y).rpow_const (p := -ε) (Or.inl hypos.ne'))
    refine h1.congr_deriv ?_
    simp only [id, one_mul]
    have he := hel' y hy
    rw [Real.rpow_sub_one hypos.ne']
    field_simp
    linear_combination y ^ (-ε) * he
  intro x hx
  have hconst := constant_of_has_deriv_right_zero (f := f) (a := x0) (b := x)
    (fun s hs => (hf s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hf s hs.1).hasDerivWithinAt) x (Set.right_mem_Icc.mpr hx)
  simp only [f] at hconst
  have hxpos : 0 < x := lt_of_lt_of_le hx0 hx
  rw [Real.div_rpow hxpos.le hx0.le]
  have e1 : x ^ (-ε) * x ^ ε = 1 := by
    rw [← Real.rpow_add hxpos, neg_add_cancel, Real.rpow_zero]
  have e2 : x0 ^ (-ε) * x0 ^ ε = 1 := by
    rw [← Real.rpow_add hx0, neg_add_cancel, Real.rpow_zero]
  have hx0e : 0 < x0 ^ ε := by positivity
  field_simp
  linear_combination x ^ ε * x0 ^ ε * hconst - h x * x0 ^ ε * e1 + h x0 * x ^ ε * e2

/-- Acemoglu, Exercise 11.13, MS p. 438: `∂g_K*/∂α = (A − δ − ρ)(1 − θ)/(1 − α(1 − θ))²`. -/
theorem exercise_11_13 {A δ ρ α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) :
    HasDerivAt (fun a => investSpecificGK A δ ρ a θ)
      ((A - δ - ρ) * (1 - θ) / (1 - α * (1 - θ)) ^ 2) α := by
  have hD := investSpecific_denom_pos hα0 hα1 hθ
  have h := (hasDerivAt_const α (A - δ - ρ)).div
    (((hasDerivAt_id α).mul_const (1 - θ)).const_sub 1) hD.ne'
  refine h.congr_deriv ?_
  simp only [id]
  ring

/-- Acemoglu, Exercise 11.13, MS p. 438: with `A − δ − ρ > 0`, a higher `α` raises `g_K*`
(positive derivative) iff `θ < 1`. -/
theorem exercise_11_13_sign {A δ ρ α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ)
    (hg : 0 < A - δ - ρ) :
    0 < (A - δ - ρ) * (1 - θ) / (1 - α * (1 - θ)) ^ 2 ↔ θ < 1 := by
  have hD := investSpecific_denom_pos hα0 hα1 hθ
  rw [div_pos_iff_of_pos_right (by positivity)]
  constructor
  · intro h; by_contra h'; push Not at h'; nlinarith
  · intro h; exact mul_pos hg (by linarith)

/-- Acemoglu, Exercise 11.13, MS p. 438, **as printed** ("why does it increase the rate of
capital accumulation"): false for `θ > 1`. With `A = 1`, `δ = 0`, `ρ = 1/2`, `θ = 2`,
`g_K* = (1/2)/(1 + α)` falls in `α` on `(0, 1)`. -/
theorem exercise_11_13_printed_false :
    ¬ StrictMonoOn (fun a => investSpecificGK 1 0 (1 / 2) a 2) (Ioo 0 1) := by
  intro h
  have := h (show (1 / 4 : ℝ) ∈ Ioo 0 1 by norm_num) (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num)
    (by norm_num)
  unfold investSpecificGK at this
  norm_num at this

/-- Acemoglu, Exercise 11.14(2), MS p. 438: **no sustained growth** with
`I = A K_I^β L_I^{1−β}`, `β < 1`. If the capital stock grows at a constant rate,
`K(t) = K₀e^{gt}`, with a constant share `κ > 0` and constant `L_I > 0`, and
`K̇ = I − δK` holds at every date, then `g = 0`. -/
theorem exercise_11_14_2 {A β δ κ LI K0 g : ℝ} (hA : 0 < A) (hβ1 : β < 1) (hκ : 0 < κ)
    (hLI : 0 < LI) (hK0 : 0 < K0)
    (hacc : ∀ t, g * (K0 * Real.exp (g * t)) =
      A * (κ * (K0 * Real.exp (g * t))) ^ β * LI ^ (1 - β) - δ * (K0 * Real.exp (g * t))) :
    g = 0 := by
  set c := A * κ ^ β * LI ^ (1 - β)
  have hc : 0 < c := by positivity
  have key : ∀ t, g + δ = c * K0 ^ (β - 1) * Real.exp ((β - 1) * g * t) := fun t => by
    have h := hacc t
    have hK : 0 < K0 * Real.exp (g * t) := mul_pos hK0 (Real.exp_pos _)
    rw [Real.mul_rpow hκ.le hK.le] at h
    have e : (K0 * Real.exp (g * t)) ^ β =
        K0 ^ (β - 1) * Real.exp ((β - 1) * g * t) * (K0 * Real.exp (g * t)) := by
      rw [Real.mul_rpow hK0.le (Real.exp_pos _).le, ← Real.exp_mul,
        Real.rpow_sub_one hK0.ne']
      have : Real.exp (g * t * β) = Real.exp ((β - 1) * g * t) * Real.exp (g * t) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]
      field_simp
    rw [e] at h
    have : (g + δ) * (K0 * Real.exp (g * t)) =
        (c * K0 ^ (β - 1) * Real.exp ((β - 1) * g * t)) * (K0 * Real.exp (g * t)) := by
      simp only [c]; linear_combination h
    exact mul_right_cancel₀ hK.ne' this
  have h01 := (key 0).symm.trans (key 1)
  simp only [mul_zero, Real.exp_zero, mul_one] at h01
  have hcK : 0 < c * K0 ^ (β - 1) := by positivity
  have hexp : Real.exp ((β - 1) * g) = 1 := by
    exact mul_left_cancel₀ hcK.ne' (h01.symm.trans (mul_one _).symm)
  have := Real.exp_eq_one_iff _ |>.mp hexp
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (by linarith)
  · exact h

/-- Acemoglu, Exercise 11.14(2) and (4), MS p. 438: **the steady-state capital–labour ratio in
the investment sector**. With a constant relative price, the consumption return is
`r_C = βA k_I^{β−1} − δ`; if capital income is taxed at `τ < 1` and the after-tax return equals
`ρ` in steady state, then `k_I = (βA/(δ + ρ/(1 − τ)))^{1/(1−β)}` (`τ = 0`: no tax). -/
theorem exercise_11_14_steady_state {A β δ ρ τ kI : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hτ : τ < 1) (hkI : 0 < kI)
    (hss : (1 - τ) * (β * A * kI ^ (β - 1) - δ) = ρ) :
    kI = (β * A / (δ + ρ / (1 - τ))) ^ (1 / (1 - β)) := by
  have h1τ : 0 < 1 - τ := by linarith
  have hk : kI ^ (β - 1) = (δ + ρ / (1 - τ)) / (β * A) := by
    field_simp
    linarith
  have hk' : kI ^ (1 - β) = β * A / (δ + ρ / (1 - τ)) := by
    rw [show 1 - β = -(β - 1) by ring, Real.rpow_neg hkI.le, hk, inv_div]
  rw [← hk', ← Real.rpow_mul hkI.le, mul_one_div_cancel (by linarith), Real.rpow_one]

/-- Acemoglu, Exercise 11.14(2), MS p. 438: **factor-price equalisation across sectors**. If the
rental rates `p_I βA k_I^{β−1} = αB k_C^{α−1}` and the wages `p_I(1 − β)A k_I^β = (1 − α)B k_C^α`
are equal across the two sectors, then `k_C = (α(1 − β)/((1 − α)β)) k_I`. -/
theorem exercise_11_14_ratio {A B α β pI kI kC : ℝ} (hA : 0 < A) (hα1 : α < 1) (hβ0 : 0 < β)
    (hpI : 0 < pI) (hkI : 0 < kI) (hkC : 0 < kC)
    (hr : pI * β * A * kI ^ (β - 1) = α * B * kC ^ (α - 1))
    (hw : pI * (1 - β) * A * kI ^ β = (1 - α) * B * kC ^ α) :
    kC = α * (1 - β) / ((1 - α) * β) * kI := by
  rw [Real.rpow_sub_one hkI.ne', Real.rpow_sub_one hkC.ne'] at hr
  have h1a : 0 < 1 - α := by linarith
  have hr' : β * (pI * A * kI ^ β) * kC = α * (B * kC ^ α) * kI := by
    field_simp at hr
    linear_combination hr
  have hP : 0 < pI * A * kI ^ β := by positivity
  have key : (pI * A * kI ^ β) * (kC * ((1 - α) * β)) = (pI * A * kI ^ β) * (α * (1 - β) * kI) :=
    by linear_combination (1 - α) * hr' - α * kI * hw
  have := mul_left_cancel₀ hP.ne' key
  field_simp
  linarith

end InvestSpecificExercises

end Acemoglu.EndogenousGrowth

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Growth with externalities: Romer (1986) (Acemoglu, §11.4)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 11, §11.4 (MS pp. 430–434). Firms
produce `Y_i = F(K_i, A L_i)` with CRS `F`, and knowledge is `A = BK` (11.36), external to firms.

* Technology: `F(K, BKL) = K f̃(L)` with `f̃(L) = F(1, BL)` (`equation_11_36`,
  `romer_crs_intensive`), output per worker `k f̃(L)` (`romer_output_per_worker`).
* Factor prices (11.37)–(11.38): `w = K f̃'(L)` (`equation_11_37`) and
  `R = f̃(L) − L f̃'(L)` (`equation_11_38`).
* Scale effect: `d/dL[f̃ − Lf̃'] = −Lf̃'' > 0` (`romer_scale_effect`), so the return is strictly
  increasing in `L` (`romer_scale_effect_mono`).
* (11.39) (`equation_11_39`); Proposition 11.5: under (11.40)–(11.41), the path with capital,
  output and consumption growing at `g*` is an equilibrium, with the household optimal at
  `r = R − δ` and the wage path `w = K f̃'(L) ≠ 0` (`proposition_11_5`); every path satisfying
  the Euler equation and the transversality condition is this one (`proposition_11_5_unique`;
  the general solution of the capital equation `romer_capital_general`, from AKMM
  `ak_footnote_24_general`).
* The planner: Euler equation (`romer_planner_euler`, from AKMM `eq_13_19`) and optimality of
  growth at `g^S = (f̃(L) − δ − ρ)/θ` (`romer_planner_optimal`, from AKMM `ak_optimal`).
  This needs `(1 − θ)(f̃(L) − δ) < ρ`, which (11.41) does not give.
* Proposition 11.6, corrected: `g* < g^S` and, with strictly concave utility, the equilibrium
  is not optimal for the planner (`proposition_11_6`; log utility satisfies its utility
  hypotheses, `romer_log_utility`). As printed (only (11.40)–(11.41)) it is
  false: the planner's candidate has negative consumption and feasible paths have unbounded
  utility (`proposition_11_6_printed_false`).
-/

namespace Acemoglu.EndogenousGrowth

open Real Filter Topology Set MeasureTheory
open Acemoglu.NeoclassicalGrowth

section RomerTechnology

/-- Acemoglu, MS p. 431: the normalised production function `f̃(L) = F(1, BL)`. -/
noncomputable def romerFtilde (F : ℝ → ℝ → ℝ) (B L : ℝ) : ℝ := F 1 (B * L)

/-- Constant returns to scale give the intensive form `F(K, N) = K F(1, N/K)` for `K > 0`. -/
theorem romer_crs_intensive {F : ℝ → ℝ → ℝ} {K N : ℝ}
    (hF : ∀ c x y : ℝ, 0 < c → F (c * x) (c * y) = c * F x y) (hK : 0 < K) :
    F K N = K * F 1 (N / K) := by
  have h := hF K 1 (N / K) hK
  rwa [mul_one, mul_div_cancel₀ _ hK.ne'] at h

/-- Acemoglu, (11.36) and MS p. 431: with `A = BK` and CRS, aggregate output is
`F(K, BKL) = K f̃(L)`. -/
theorem equation_11_36 {F : ℝ → ℝ → ℝ} {B K L : ℝ}
    (hF : ∀ c x y : ℝ, 0 < c → F (c * x) (c * y) = c * F x y) (hK : 0 < K) :
    F K (B * K * L) = K * romerFtilde F B L := by
  rw [romer_crs_intensive hF hK, romerFtilde]
  congr 2
  field_simp

/-- Acemoglu, MS p. 432: output per worker is `y = k f̃(L)` with `k = K/L`. -/
theorem romer_output_per_worker {F : ℝ → ℝ → ℝ} {B K L : ℝ}
    (hF : ∀ c x y : ℝ, 0 < c → F (c * x) (c * y) = c * F x y) (hK : 0 < K) :
    F K (B * K * L) / L = K / L * romerFtilde F B L := by
  rw [equation_11_36 hF hK]; ring

/-- Acemoglu, (11.37), MS p. 432: **the wage**. With knowledge `A = BK` taken as given by firms,
the marginal product of labour `∂F(K, Aℓ)/∂ℓ` at `ℓ = L` is `K f̃'(L)`, where
`f̃'(L) = B ∂₂F(1, BL)`. -/
theorem equation_11_37 {F : ℝ → ℝ → ℝ} {B K L φ1 : ℝ}
    (hF : ∀ c x y : ℝ, 0 < c → F (c * x) (c * y) = c * F x y) (hK : 0 < K)
    (hφ : HasDerivAt (fun x => F 1 x) φ1 (B * L)) :
    HasDerivAt (fun ℓ => romerFtilde F B ℓ) (B * φ1) L ∧
      HasDerivAt (fun ℓ => F K (B * K * ℓ)) (K * (B * φ1)) L := by
  have hin : HasDerivAt (fun ℓ => B * ℓ) B L := by simpa using (hasDerivAt_id L).const_mul B
  have h1 : HasDerivAt (fun ℓ => romerFtilde F B ℓ) (φ1 * B) L := hφ.comp L hin
  refine ⟨h1.congr_deriv (by ring), ?_⟩
  have e : (fun ℓ => F K (B * K * ℓ)) = fun ℓ => K * romerFtilde F B ℓ := by
    funext ℓ
    rw [romer_crs_intensive hF hK, romerFtilde]
    congr 2
    field_simp
  rw [e]
  exact (h1.const_mul K).congr_deriv (by ring)

/-- Acemoglu, (11.38), MS p. 432: **the rental rate**. With `A = BK` taken as given, the
marginal product of capital `∂F(k, AL)/∂k` at `k = K` is `R = f̃(L) − L f̃'(L)`, constant. -/
theorem equation_11_38 {F : ℝ → ℝ → ℝ} {B K L φ1 : ℝ}
    (hF : ∀ c x y : ℝ, 0 < c → F (c * x) (c * y) = c * F x y) (hK : 0 < K)
    (hφ : HasDerivAt (fun x => F 1 x) φ1 (B * L)) :
    HasDerivAt (fun k => F k (B * K * L)) (romerFtilde F B L - L * (B * φ1)) K := by
  set c := B * K * L
  have hpt : c * K⁻¹ = B * L := by simp only [c]; field_simp
  have hφ' : HasDerivAt (fun x => F 1 x) φ1 (c * K⁻¹) := by rw [hpt]; exact hφ
  have hin : HasDerivAt (fun k => c * k⁻¹) (c * -(K ^ 2)⁻¹) K :=
    (hasDerivAt_inv hK.ne').const_mul c
  have hprod := (hasDerivAt_id K).mul (hφ'.comp K hin)
  have heq : (fun k => F k c) =ᶠ[𝓝 K] fun k => id k * F 1 (c * k⁻¹) := by
    filter_upwards [Ioi_mem_nhds hK] with k hk
    rw [romer_crs_intensive hF hk, div_eq_mul_inv]
    rfl
  refine (hprod.congr_of_eventuallyEq heq).congr_deriv ?_
  simp only [id, Function.comp_apply, romerFtilde]
  rw [hpt]
  simp only [c]
  field_simp
  ring

/-- Acemoglu, MS p. 433: **the scale effect**. If `f̃` has derivative `f̃'` and `f̃'` has
derivative `f̃'' < 0` at `L > 0`, then `d/dL[f̃(L) − Lf̃'(L)] = −Lf̃''(L) > 0`. -/
theorem romer_scale_effect {ft ftd : ℝ → ℝ} {L f2 : ℝ} (hL : 0 < L)
    (h1 : HasDerivAt ft (ftd L) L) (h2 : HasDerivAt ftd f2 L) (hf2 : f2 < 0) :
    HasDerivAt (fun ℓ => ft ℓ - ℓ * ftd ℓ) (-L * f2) L ∧ 0 < -L * f2 := by
  refine ⟨(h1.sub ((hasDerivAt_id L).mul h2)).congr_deriv (by simp only [id]; ring), ?_⟩
  nlinarith

/-- Acemoglu, MS p. 433: with `f̃'' < 0` on `(0, ∞)`, the return `f̃(L) − Lf̃'(L)` (hence the
growth rate (11.39)) is strictly increasing in `L`. -/
theorem romer_scale_effect_mono {ft ftd ftdd : ℝ → ℝ}
    (h1 : ∀ x, 0 < x → HasDerivAt ft (ftd x) x) (h2 : ∀ x, 0 < x → HasDerivAt ftd (ftdd x) x)
    (hneg : ∀ x, 0 < x → ftdd x < 0) :
    StrictMonoOn (fun ℓ => ft ℓ - ℓ * ftd ℓ) (Ioi 0) := by
  have hd : ∀ x, 0 < x → HasDerivAt (fun ℓ => ft ℓ - ℓ * ftd ℓ) (-x * ftdd x) x :=
    fun x hx => (romer_scale_effect hx (h1 x hx) (h2 x hx) (hneg x hx)).1
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) (fun x hx => ?_)
  rw [interior_Ioi] at hx
  rw [(hd x hx).deriv]
  exact (romer_scale_effect hx (h1 x hx) (h2 x hx) (hneg x hx)).2

end RomerTechnology

section RomerEquilibrium

/-- Acemoglu, (11.39), MS p. 432: the equilibrium growth rate
`g* = (f̃(L) − Lf̃'(L) − δ − ρ)/θ`, written with `ft = f̃(L)` and `ftd = f̃'(L)`. -/
noncomputable def romerGStar (ft L ftd δ ρ θ : ℝ) : ℝ := (ft - L * ftd - δ - ρ) / θ

/-- Acemoglu, MS p. 433: the planner's growth rate `g^S = (f̃(L) − δ − ρ)/θ`. -/
noncomputable def romerGPlanner (ft δ ρ θ : ℝ) : ℝ := (ft - δ - ρ) / θ

/-- Acemoglu, (11.39), MS p. 432: the Euler equation `θg = r − ρ` at the constant market return
`r = R − δ = f̃(L) − Lf̃'(L) − δ` gives `g = g*`. -/
theorem equation_11_39 {ft L ftd δ ρ θ g : ℝ} (hθ : 0 < θ)
    (heuler : θ * g = (ft - L * ftd - δ) - ρ) : g = romerGStar ft L ftd δ ρ θ := by
  unfold romerGStar; rw [eq_div_iff hθ.ne']; linarith

/-- Under (11.41), `g* < r = f̃ − Lf̃' − δ` and `f̃ − δ − g* > 0` (given `Lf̃' ≥ 0`). -/
theorem romer_gstar_facts {ft L ftd δ ρ θ : ℝ} (hθ : 0 < θ) (hLftd : 0 ≤ L * ftd)
    (h41 : (1 - θ) * (ft - L * ftd - δ) < ρ) :
    θ * romerGStar ft L ftd δ ρ θ = (ft - L * ftd - δ) - ρ ∧
      romerGStar ft L ftd δ ρ θ < ft - L * ftd - δ ∧ 0 < ft - δ - romerGStar ft L ftd δ ρ θ := by
  have he : θ * romerGStar ft L ftd δ ρ θ = (ft - L * ftd - δ) - ρ := by
    unfold romerGStar; field_simp
  have hlt : romerGStar ft L ftd δ ρ θ < ft - L * ftd - δ := by
    by_contra h
    push Not at h
    nlinarith
  exact ⟨he, hlt, by linarith⟩

/-- Acemoglu, Proposition 11.5, MS pp. 432–433 (existence). Let `θ, L, K(0) > 0`,
`f̃'(L) > 0`, and (11.40)–(11.41) hold. The path `K(t) = K(0)e^{g*t}`,
`C(t) = (f̃(L) − δ − g*)K(t)` has positive growth and positive consumption, satisfies the
resource constraint `K̇ = f̃(L)K − δK − C`, has `C` (and output `f̃(L)K`) growing at `g*`, and is
optimal for the household (per-capita assets `K/L`, consumption `C/L`) at the return
`r = f̃ − Lf̃' − δ` and the wage path `w(t) = K(t)f̃'(L)`. -/
theorem proposition_11_5 {ft L ftd δ ρ θ K0 : ℝ} {u : ℝ → ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hK0 : 0 < K0) (hftd : 0 < ftd) (h40 : 0 < ft - L * ftd - δ - ρ)
    (h41 : (1 - θ) * (ft - L * ftd - δ) < ρ)
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y) :
    let g := romerGStar ft L ftd δ ρ θ
    let K := fun t => K0 * Real.exp (g * t)
    let C := fun t => (ft - δ - g) * K t
    0 < g ∧ (∀ t, 0 < C t) ∧ (∀ t, HasDerivAt K (ft * K t - δ * K t - C t) t) ∧
      (∀ t, HasDerivAt C (g * C t) t) ∧ (∀ t, HasDerivAt (fun s => ft * K s) (g * (ft * K t)) t) ∧
      HouseholdOptimal ρ 0 u (fun _ => ft - L * ftd - δ) (fun t => K t * ftd) (K0 / L)
        (fun t => K t / L) (fun t => C t / L) := by
  intro g K C
  obtain ⟨he, hlt, hm⟩ : θ * g = (ft - L * ftd - δ) - ρ ∧ g < ft - L * ftd - δ ∧
      0 < ft - δ - g := romer_gstar_facts hθ (mul_pos hL hftd).le h41
  have hKd : ∀ t, HasDerivAt K (g * K t) t := fun t =>
    (((hasDerivAt_id' t).const_mul g).exp.const_mul K0).congr_deriv (by simp only [K]; ring)
  have hKpos : ∀ t, 0 < K t := fun t => mul_pos hK0 (Real.exp_pos _)
  refine ⟨div_pos h40 hθ, fun t => mul_pos hm (hKpos t),
    fun t => (hKd t).congr_deriv (by simp only [C]; ring),
    fun t => ((hKd t).const_mul (ft - δ - g)).congr_deriv (by simp only [C]; ring),
    fun t => ((hKd t).const_mul ft).congr_deriv (by ring), ?_⟩
  have ha : (fun t => K t / L) = fun s => (K0 / L) * Real.exp (g * s) := by
    funext s; simp only [K]; ring
  have hc : (fun t => C t / L) = fun s => ((ft - δ - g) * K0 / L) * Real.exp (g * s) := by
    funext s; simp only [C, K]; ring
  rw [ha, hc]
  refine investSpecific_household_exp hconc hu (div_pos (mul_pos hm hK0) hL) he hlt
    (fun t _ => ?_)
  simp only [K]
  have := hL.ne'
  field_simp
  ring

/-- The general solution of `K̇ = bK − c₀e^{qt}` (`b ≠ q`) on `[0, ∞)`:
`K(t) = (K(0) − c₀/(b − q))e^{bt} + c₀/(b − q)e^{qt}` (AKMM `ak_footnote_24_general` with
`A = ρ = b`, `δ = 0`, `σ = 1`, `n = q`). -/
theorem romer_capital_general {b q c0 : ℝ} {K : ℝ → ℝ} (hbq : b - q ≠ 0)
    (hK : ∀ t, 0 ≤ t → HasDerivAt K (b * K t - Real.exp (q * t) * c0) t) :
    ∀ t, 0 ≤ t → K t = (K 0 - c0 / (b - q)) * Real.exp (b * t) +
      c0 / (b - q) * Real.exp (q * t) := by
  have hg : AKMM.Growth.akG b 0 b 1 = 0 := by unfold AKMM.Growth.akG; ring
  have hm : b - 0 - q - AKMM.Growth.akG b 0 b 1 ≠ 0 := by rw [hg]; simpa using hbq
  have h := AKMM.Growth.ak_footnote_24_general (A := b) (δ := 0) (ρ := b) (σ := 1) (n := q)
    (c0 := c0) hm
    (fun t ht => (hK t ht).congr_deriv (by rw [hg]; ring_nf))
  intro t ht
  rw [h t ht, hg]
  ring_nf

/-- Acemoglu, Proposition 11.5 and Exercise 11.16, MS pp. 433, 439: **no transitional
dynamics**. Let `θ, L > 0`, `f̃'(L) > 0` and (11.41). If consumption satisfies the household's
Euler equation `Ċ = ((r − ρ)/θ)C` with `r = f̃ − Lf̃' − δ` and `C(0) > 0`, capital satisfies
`K̇ = (f̃(L) − δ)K − C`, and the transversality condition `e^{−ρT}u'(c)a → 0` holds for
`c = C/L`, `a = K/L`, then `C(0) = (f̃ − δ − g*)K(0)` and `K(t) = K(0)e^{g*t}`. -/
theorem proposition_11_5_unique {ft L ftd δ ρ θ : ℝ} {K C : ℝ → ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hftd : 0 < ftd) (h41 : (1 - θ) * (ft - L * ftd - δ) < ρ) (hC0 : 0 < C 0)
    (heuler : ∀ t, 0 ≤ t → HasDerivAt C ((ft - L * ftd - δ - ρ) / θ * C t) t)
    (hK : ∀ t, 0 ≤ t → HasDerivAt K ((ft - δ) * K t - C t) t)
    (htvc : Tendsto (fun T => Real.exp (-ρ * T) * (C T / L) ^ (-θ) * (K T / L)) atTop (𝓝 0)) :
    C 0 = (ft - δ - romerGStar ft L ftd δ ρ θ) * K 0 ∧
      ∀ t, 0 ≤ t → K t = K 0 * Real.exp (romerGStar ft L ftd δ ρ θ * t) := by
  set g := romerGStar ft L ftd δ ρ θ with hgdef
  obtain ⟨he, hlt, hm⟩ : θ * g = (ft - L * ftd - δ) - ρ ∧ g < ft - L * ftd - δ ∧
      0 < ft - δ - g := romer_gstar_facts hθ (mul_pos hL hftd).le h41
  have hCexp : ∀ t, 0 ≤ t → C t = Real.exp (g * t) * C 0 := fun t ht =>
    SargentStachurski.ContinuousTime.eq_exp_of_hasDerivAt rfl (fun s hs => heuler s hs) ht
  have hgen := romer_capital_general (b := ft - δ) (q := g) (c0 := C 0) hm.ne'
    (fun t ht => (hK t ht).congr_deriv (by rw [hCexp t ht]))
  set m := ft - δ - g
  set Ξ := K 0 - C 0 / m
  set r := ft - L * ftd - δ
  set M := (C 0 / L) ^ (-θ) / L
  have hM : 0 < M := by positivity
  have hform : ∀ T, 0 ≤ T → Real.exp (-ρ * T) * (C T / L) ^ (-θ) * (K T / L) =
      M * (Ξ * Real.exp ((L * ftd) * T)) + M * (C 0 / m) * Real.exp ((g - r) * T) :=
    fun T hT => by
      rw [hgen T hT, hCexp T hT,
        show Real.exp (g * T) * C 0 / L = (C 0 / L) * Real.exp (g * T) by ring,
        Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
      have e1 : Real.exp (-ρ * T) * Real.exp (g * T * -θ) * Real.exp ((ft - δ) * T) =
          Real.exp ((L * ftd) * T) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1
        simp only [r] at he; linear_combination (-T) * he
      have e2 : Real.exp (-ρ * T) * Real.exp (g * T * -θ) * Real.exp (g * T) =
          Real.exp ((g - r) * T) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1
        simp only [r] at he ⊢; linear_combination (-T) * he
      rw [← e1, ← e2]
      simp only [M]
      have := hL.ne'
      field_simp
  have hsec : Tendsto (fun T => M * (C 0 / m) * Real.exp ((g - r) * T)) atTop (𝓝 0) :=
    investSpecific_const_mul_exp_tendsto (by linarith)
  have hfirst : Tendsto (fun T => M * (Ξ * Real.exp ((L * ftd) * T))) atTop (𝓝 0) := by
    have h := htvc.sub hsec
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    rw [hform T hT]; ring
  have hΞ : Ξ = 0 := by
    have hdec : Tendsto (fun T => Real.exp (-(L * ftd) * T)) atTop (𝓝 0) := by
      simpa using investSpecific_const_mul_exp_tendsto (C := 1)
        (by nlinarith [mul_pos hL hftd] : -(L * ftd) < 0)
    have h := (hfirst.mul hdec).div_const M
    rw [zero_mul, zero_div] at h
    have hconst : (fun T => M * (Ξ * Real.exp ((L * ftd) * T)) * Real.exp (-(L * ftd) * T) / M) =
        fun _ => Ξ := by
      funext T
      have : Real.exp ((L * ftd) * T) * Real.exp (-(L * ftd) * T) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      rw [show M * (Ξ * Real.exp ((L * ftd) * T)) * Real.exp (-(L * ftd) * T) / M =
          Ξ * (Real.exp ((L * ftd) * T) * Real.exp (-(L * ftd) * T)) * (M / M) by ring,
        div_self hM.ne', this]
      ring
    rw [hconst] at h
    exact tendsto_nhds_unique tendsto_const_nhds h
  have hC0K : C 0 = m * K 0 := by
    have : K 0 - C 0 / m = 0 := hΞ
    field_simp at this
    linarith
  refine ⟨hC0K, fun t ht => ?_⟩
  rw [hgen t ht]
  rw [hΞ, hC0K]
  field_simp
  ring

end RomerEquilibrium

section RomerPlanner

/-- Acemoglu, MS p. 433: **the planner's Euler equation**. With the present-value costate
`μ = e^{−ρt}c^{−θ}` (the current-value condition `Ĥ_c = 0`) and `μ̇ = −μ(f̃(L) − δ)` (the
current-value condition `Ĥ_k = ρμ̂ − dμ̂/dt`), consumption grows at `g^S = (f̃(L) − δ − ρ)/θ`
(AKMM `eq_13_19` with `n = 0`, `A = f̃(L)`). -/
theorem romer_planner_euler {ft δ ρ θ t cdot : ℝ} {c μ : ℝ → ℝ} (hθ : 0 < θ) (hc : 0 < c t)
    (hcd : HasDerivAt c cdot t) (hfoc : ∀ s, Real.exp (-ρ * s) * c s ^ (-θ) = μ s)
    (hcost : HasDerivAt μ (-(μ t * (ft - δ))) t) :
    cdot / c t = romerGPlanner ft δ ρ θ :=
  AKMM.Growth.eq_13_19 (n := 0) hθ hc hcd (fun s => by rw [← hfoc s]; simp) hcost

/-- Acemoglu, MS p. 433: **the planner's optimum**, with the bounded-utility condition
`(1 − θ)(f̃(L) − δ) < ρ` (not implied by (11.41)). The path `k(t) = k₀e^{g^S t}`,
`c(t) = (f̃(L) − δ − g^S)k(t)` is catching-up optimal against every path from `k₀` with
`k̇ = (f̃(L) − δ)k − c`, `k ≥ 0` and positive continuous consumption (AKMM `ak_optimal` with
`A = f̃(L)`, `n = 0`). -/
theorem romer_planner_optimal {ft δ ρ θ k0 : ℝ} {u k' c' : ℝ → ℝ} (hθ : 0 < θ) (hk0 : 0 < k0)
    (hplanner : (1 - θ) * (ft - δ) < ρ)
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y)
    (hk' : ∀ t, 0 ≤ t → 0 ≤ k' t) (hc' : ∀ t, 0 ≤ t → 0 < c' t)
    (hcc' : ContinuousOn c' (Ici 0))
    (hkd' : ∀ t, 0 ≤ t → HasDerivAt k' ((ft - δ) * k' t - c' t) t) (h0 : k' 0 = k0) :
    ∀ ε > 0, ∀ᶠ T in atTop, ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * u (c' t) ≤
      (∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) *
        u ((ft - δ - romerGPlanner ft δ ρ θ) * (k0 * Real.exp (romerGPlanner ft δ ρ θ * t)))) +
        ε := by
  have h := AKMM.Growth.ak_optimal (A := ft) (δ := δ) (ρ := ρ) (σ := θ) (n := 0) hθ hk0
    (by nlinarith) hconc hu hk' hc'
    hcc' (fun t ht => (hkd' t ht).congr_deriv (by ring)) h0
  have e : AKMM.Growth.akG ft δ ρ θ = romerGPlanner ft δ ρ θ := rfl
  simp only [sub_zero, e] at h
  exact h

/-- Under the planner's condition `(1 − θ)(f̃(L) − δ) < ρ`, consumption on the planner's path is
positive: `f̃(L) − δ − g^S > 0`. -/
theorem romer_planner_ratio_pos {ft δ ρ θ : ℝ} (hθ : 0 < θ) (hplanner : (1 - θ) * (ft - δ) < ρ) :
    0 < ft - δ - romerGPlanner ft δ ρ θ := by
  have h := (AKMM.Growth.ak_bounded_iff (A := ft) (δ := δ) (ρ := ρ) (n := 0) hθ).1.mp
    (by nlinarith)
  rw [sub_zero] at h
  exact h

/-- Non-vacuity of the utility hypotheses of `proposition_11_6`: log utility (`θ = 1`) is
strictly concave on `(0, ∞)` with `u'(y) = y^{−1}`. -/
theorem romer_log_utility :
    StrictConcaveOn ℝ (Ioi 0) Real.log ∧ ∀ y : ℝ, 0 < y → HasDerivAt Real.log (y ^ (-(1 : ℝ))) y :=
  ⟨strictConcaveOn_log_Ioi, fun y hy => by
    rw [Real.rpow_neg_one]; exact Real.hasDerivAt_log hy.ne'⟩

/-- Acemoglu, Proposition 11.6, MS pp. 433–434, **corrected** (with the planner's condition
`(1 − θ)(f̃(L) − δ) < ρ`, and strictly concave utility). The equilibrium grows more slowly than
the planner's optimum, `g* < g^S`, and the equilibrium allocation (consumption
`(f̃ − δ − g*)k₀e^{g*t}`) is not optimal for the planner: it is not catching-up optimal against
all feasible paths. The proof compares it with the planner's path and with the midpoint of the
two, which strict concavity makes strictly better than the average on `[0, 1]`. -/
theorem proposition_11_6 {ft L ftd δ ρ θ k0 : ℝ} {u : ℝ → ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hk0 : 0 < k0) (hftd : 0 < ftd) (h41 : (1 - θ) * (ft - L * ftd - δ) < ρ)
    (hplanner : (1 - θ) * (ft - δ) < ρ) (hsc : StrictConcaveOn ℝ (Ioi 0) u)
    (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y) :
    romerGStar ft L ftd δ ρ θ < romerGPlanner ft δ ρ θ ∧
      ¬ ∀ k' c' : ℝ → ℝ, (∀ t, 0 ≤ t → 0 ≤ k' t) → (∀ t, 0 ≤ t → 0 < c' t) →
        ContinuousOn c' (Ici 0) → (∀ t, 0 ≤ t → HasDerivAt k' ((ft - δ) * k' t - c' t) t) →
        k' 0 = k0 → ∀ ε > 0, ∀ᶠ T in atTop, ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * u (c' t) ≤
          (∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * u ((ft - δ - romerGStar ft L ftd δ ρ θ) *
            (k0 * Real.exp (romerGStar ft L ftd δ ρ θ * t)))) + ε := by
  set gE := romerGStar ft L ftd δ ρ θ
  set gS := romerGPlanner ft δ ρ θ
  obtain ⟨-, -, hmE⟩ : θ * gE = (ft - L * ftd - δ) - ρ ∧ gE < ft - L * ftd - δ ∧
      0 < ft - δ - gE := romer_gstar_facts hθ (mul_pos hL hftd).le h41
  have hmS : 0 < ft - δ - gS := romer_planner_ratio_pos hθ hplanner
  have hglt : gE < gS := by
    simp only [gE, gS, romerGStar, romerGPlanner]
    exact div_lt_div_of_pos_right (by nlinarith [mul_pos hL hftd]) hθ
  refine ⟨hglt, fun hopt => ?_⟩
  -- the two exponential paths and their midpoint
  set kE := fun t => k0 * Real.exp (gE * t)
  set cE := fun t => (ft - δ - gE) * kE t
  set kS := fun t => k0 * Real.exp (gS * t)
  set cS := fun t => (ft - δ - gS) * kS t
  set cM := fun t => (cE t + cS t) / 2
  have hpath : ∀ g t, HasDerivAt (fun s => k0 * Real.exp (g * s))
      ((ft - δ) * (k0 * Real.exp (g * t)) - (ft - δ - g) * (k0 * Real.exp (g * t))) t :=
    fun g t => (((hasDerivAt_id' t).const_mul g).exp.const_mul k0).congr_deriv (by ring)
  have hcE : ∀ t, 0 < cE t := fun t => mul_pos hmE (mul_pos hk0 (Real.exp_pos _))
  have hcS : ∀ t, 0 < cS t := fun t => mul_pos hmS (mul_pos hk0 (Real.exp_pos _))
  have hcM : ∀ t, 0 < cM t := fun t => by simp only [cM]; linarith [hcE t, hcS t]
  have hcEc : Continuous cE := by simp only [cE, kE]; fun_prop
  have hcSc : Continuous cS := by simp only [cS, kS]; fun_prop
  have hcMc : Continuous cM := by simp only [cM]; fun_prop
  have hint : ∀ c : ℝ → ℝ, Continuous c → (∀ t, 0 < c t) →
      Continuous (fun t => Real.exp (-ρ * t) * u (c t)) := fun c hc hpos => by
    refine Continuous.mul (by fun_prop) (continuous_iff_continuousAt.2 fun t => ?_)
    exact (hu (c t) (hpos t)).continuousAt.comp hc.continuousAt
  have hEi := hint cE hcEc hcE
  have hSi := hint cS hcSc hcS
  have hMi := hint cM hcMc hcM
  -- the gap from strict concavity
  set D := fun t => Real.exp (-ρ * t) * u (cM t) -
    (Real.exp (-ρ * t) * u (cE t) + Real.exp (-ρ * t) * u (cS t)) / 2
  have hDc : Continuous D := by simp only [D]; exact hMi.sub ((hEi.add hSi).div_const 2)
  have hmid : ∀ t, cM t = (1 / 2 : ℝ) • cE t + (1 / 2 : ℝ) • cS t := fun t => by
    simp only [cM, smul_eq_mul]; ring
  have hD0 : ∀ t, 0 ≤ D t := fun t => by
    have h := hsc.concaveOn.2 (show cE t ∈ Ioi 0 from hcE t) (show cS t ∈ Ioi 0 from hcS t)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [← hmid t, smul_eq_mul, smul_eq_mul] at h
    have he := Real.exp_pos (-ρ * t)
    simp only [D]
    nlinarith
  have hne : cE 0 ≠ cS 0 := by
    simp only [cE, cS, kE, kS, mul_zero, Real.exp_zero, mul_one]
    intro h
    have := mul_right_cancel₀ hk0.ne' h
    linarith
  have hDpos : 0 < D 0 := by
    have h := hsc.2 (show cE 0 ∈ Ioi 0 from hcE 0) (show cS 0 ∈ Ioi 0 from hcS 0) hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rw [← hmid 0, smul_eq_mul, smul_eq_mul] at h
    simp only [D, mul_zero, Real.exp_zero, one_mul]
    linarith
  set gap := ∫ t in (0 : ℝ)..1, D t
  have hgap : 0 < gap := by
    have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f := fun _ => (0 : ℝ)) (g := D) zero_lt_one continuousOn_const hDc.continuousOn
      (fun t _ => hD0 t) ⟨0, by simp, hDpos⟩
    simpa using h
  have hbig : ∀ T, 1 ≤ T → (∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * u (cE t)) / 2 +
      (∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * u (cS t)) / 2 + gap ≤
      ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * u (cM t) := fun T hT => by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hDc.intervalIntegrable 0 1) (hDc.intervalIntegrable 1 T)
    have hnn : 0 ≤ ∫ t in (1 : ℝ)..T, D t := intervalIntegral.integral_nonneg hT fun t _ => hD0 t
    have hlin : ∫ t in (0 : ℝ)..T, D t = (∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * u (cM t)) -
        ((∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * u (cE t)) +
          (∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * u (cS t))) / 2 := by
      have hsum : Continuous (fun t => (Real.exp (-ρ * t) * u (cE t) +
          Real.exp (-ρ * t) * u (cS t)) / 2) := (hEi.add hSi).div_const 2
      simp only [D]
      rw [intervalIntegral.integral_sub (hMi.intervalIntegrable 0 T)
        (hsum.intervalIntegrable 0 T), intervalIntegral.integral_div,
        intervalIntegral.integral_add (hEi.intervalIntegrable 0 T) (hSi.intervalIntegrable 0 T)]
    linarith
  -- the three catching-up comparisons
  have h1 := romer_planner_optimal (k' := kE) (c' := cE) hθ hk0 hplanner hsc.concaveOn hu
    (fun t _ => (mul_pos hk0 (Real.exp_pos _)).le) (fun t _ => hcE t) hcEc.continuousOn
    (fun t _ => hpath gE t) (by simp [kE])
  have h2 := hopt kS cS (fun t _ => (mul_pos hk0 (Real.exp_pos _)).le) (fun t _ => hcS t)
    hcSc.continuousOn (fun t _ => hpath gS t) (by simp [kS])
  have h3 := hopt (fun t => (kE t + kS t) / 2) cM
    (fun t _ => by have := mul_pos hk0 (Real.exp_pos (gE * t))
                   have := mul_pos hk0 (Real.exp_pos (gS * t)); simp only [kE, kS]; linarith)
    (fun t _ => hcM t) hcMc.continuousOn
    (fun t _ => (((hpath gE t).add (hpath gS t)).div_const 2).congr_deriv (by
      simp only [cM, cE, cS, kE, kS]; ring)) (by simp [kE, kS])
  obtain ⟨T, hT1, hT2, hT3, hT⟩ := ((h1 (gap / 2) (by linarith)).and ((h2 (gap / 2)
    (by linarith)).and ((h3 (gap / 2) (by linarith)).and (eventually_ge_atTop 1)))).exists
  have := hbig T hT
  linarith

/-- Acemoglu, Proposition 11.6, MS pp. 433–434, **as printed** (only (11.40)–(11.41)): false.
Take `θ = 1/2`, `δ = 0`, `f̃(L) = 1/5`, `L = 1`, `f̃'(L) = 1/10`, `ρ = 3/50` and
`u(c) = (c^{1/2} − 1)/(1/2)`. Then (11.40) and (11.41) hold, but the planner's candidate has
negative consumption, `f̃ − δ − g^S < 0`, and the feasible path `k(t) = 50e^{(3/25)t}`,
`c(t) = 4e^{(3/25)t}` (with `k̇ = f̃k − c`) has utility `∫_0^T e^{−ρt}u(c) → ∞`: there is no
utility-maximising allocation growing at `g^S`. -/
theorem proposition_11_6_printed_false :
    0 < (1 / 5 : ℝ) - 1 * (1 / 10) - 0 - 3 / 50 ∧
      (1 - 1 / 2 : ℝ) * (1 / 5 - 1 * (1 / 10) - 0) < 3 / 50 ∧
      (1 / 5 : ℝ) - 0 - romerGPlanner (1 / 5) 0 (3 / 50) (1 / 2) < 0 ∧
      (∀ t, HasDerivAt (fun s => 50 * Real.exp (3 / 25 * s))
        ((1 / 5 - 0) * (50 * Real.exp (3 / 25 * t)) - 4 * Real.exp (3 / 25 * t)) t) ∧
      Tendsto (fun T => ∫ t in (0 : ℝ)..T, Real.exp (-(3 / 50) * t) *
        (((4 * Real.exp (3 / 25 * t)) ^ (1 / 2 : ℝ) - 1) / (1 / 2))) atTop atTop := by
  refine ⟨by norm_num, by norm_num, by unfold romerGPlanner; norm_num,
    fun t => (((hasDerivAt_id' t).const_mul (3 / 25)).exp.const_mul 50).congr_deriv (by ring),
    ?_⟩
  have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hint : (fun t : ℝ => Real.exp (-(3 / 50) * t) *
      (((4 * Real.exp (3 / 25 * t)) ^ (1 / 2 : ℝ) - 1) / (1 / 2))) =
      fun t => 4 - 2 * Real.exp (-(3 / 50) * t) := by
    funext t
    rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, h4, ← Real.exp_mul]
    have : Real.exp (-(3 / 50) * t) * Real.exp (3 / 25 * t * (1 / 2)) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    linear_combination 4 * this
  rw [hint]
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop (two_pos : (0 : ℝ) < 2))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  have hle := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => (2 : ℝ)) hT
    (continuous_const.intervalIntegrable 0 T)
    ((by fun_prop : Continuous fun t : ℝ => 4 - 2 * Real.exp (-(3 / 50) * t)).intervalIntegrable
      0 T)
    (fun t ht => by
      have : Real.exp (-(3 / 50) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
      linarith)
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
  simpa [mul_comm] using hle

end RomerPlanner

end Acemoglu.EndogenousGrowth

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Exercises 11.15–11.19: the Romer model (Acemoglu, §11.7)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 11, Exercises 11.15–11.19
(MS pp. 439–440).

* Exercise 11.15: with Euler consumption, a consumption level too high for the capital stock
  makes capital negative in finite time (`exercise_11_15_infeasible`); any other departure from
  the balanced path violates the transversality condition (`exercise_11_15_tvc`).
* Exercise 11.16: the transversality condition holds on the equilibrium path
  (`exercise_11_16`); no transitional dynamics is `proposition_11_5_unique`.
* Exercise 11.17: with population growing at `n > 0` the market return, hence the Euler growth
  rate, rises strictly over time, so there is no balanced growth path (`exercise_11_17`).
* Exercise 11.18: a capital-income subsidy at rate `Lf̃'/(f̃ − Lf̃')`
  (`exercise_11_18_capital_subsidy`) and an investment subsidy at rate `Lf̃'/f̃`
  (`exercise_11_18_investment_subsidy`), both financed lump-sum, make the planner's path a
  competitive equilibrium.
* Exercise 11.19 (discrete time, `A = K`, `δ = 1`): the unique BGP gross growth rate
  `γ = (βR)^{1/θ}` (`exercise_11_19_unique`), positive growth iff `βR > 1`, and under
  `βR > 1`, `γ < R` the BGP path is feasible, satisfies the Euler equation and the
  transversality condition (`exercise_11_19_3`); the TVC holds iff `γ < R`
  (`exercise_11_19_tvc_iff`).
-/

namespace Acemoglu.EndogenousGrowth

open Real Filter Topology Set
open Acemoglu.NeoclassicalGrowth

section RomerExercises

/-- Acemoglu, Exercise 11.15, MS p. 439, first part: **`g_C > g` is not feasible**. Let
consumption follow the Euler equation `C(t) = C(0)e^{g*t}`, capital
`K̇ = (f̃(L) − δ)K − C`, with `m = f̃ − δ − g* > 0`. If `C(0) > mK(0)` (so `C/K` rises without
bound), capital becomes negative in finite time. -/
theorem exercise_11_15_infeasible {ft δ g : ℝ} {K C : ℝ → ℝ} (hm : 0 < ft - δ - g)
    (hC : ∀ t, 0 ≤ t → C t = Real.exp (g * t) * C 0)
    (hK : ∀ t, 0 ≤ t → HasDerivAt K ((ft - δ) * K t - C t) t)
    (hhigh : (ft - δ - g) * K 0 < C 0) :
    ∃ T, 0 ≤ T ∧ K T < 0 := by
  have hgen := romer_capital_general (b := ft - δ) (q := g) (c0 := C 0) (by linarith)
    (fun t ht => (hK t ht).congr_deriv (by rw [hC t ht]))
  set m := ft - δ - g
  set Ξ := K 0 - C 0 / m
  have hΞ : Ξ < 0 := by
    simp only [Ξ]
    rw [sub_neg, lt_div_iff₀ hm]
    linarith
  have hgrow : Tendsto (fun T => -Ξ * Real.exp (m * T)) atTop atTop :=
    (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hm)).const_mul_atTop (by linarith)
  obtain ⟨T, hT1, hT0⟩ := ((hgrow.eventually_gt_atTop (C 0 / m)).and
    (eventually_ge_atTop (0 : ℝ))).exists
  refine ⟨T, hT0, ?_⟩
  rw [hgen T hT0]
  have e : Real.exp ((ft - δ) * T) = Real.exp (m * T) * Real.exp (g * T) := by
    rw [← Real.exp_add]; simp only [m]; ring_nf
  rw [e]
  have hE := Real.exp_pos (g * T)
  have : Ξ * Real.exp (m * T) + C 0 / m < 0 := by linarith
  nlinarith

/-- Acemoglu, Exercise 11.15, MS p. 439, second part: **`g_C < g` violates the transversality
condition**. Under the hypotheses of `proposition_11_5_unique`, any path with
`C(0) ≠ (f̃ − δ − g*)K(0)` (so capital asymptotically grows at `f̃ − δ`, faster than
consumption) violates the transversality condition. -/
theorem exercise_11_15_tvc {ft L ftd δ ρ θ : ℝ} {K C : ℝ → ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hftd : 0 < ftd) (h41 : (1 - θ) * (ft - L * ftd - δ) < ρ) (hC0 : 0 < C 0)
    (heuler : ∀ t, 0 ≤ t → HasDerivAt C ((ft - L * ftd - δ - ρ) / θ * C t) t)
    (hK : ∀ t, 0 ≤ t → HasDerivAt K ((ft - δ) * K t - C t) t)
    (hoff : C 0 ≠ (ft - δ - romerGStar ft L ftd δ ρ θ) * K 0) :
    ¬ Tendsto (fun T => Real.exp (-ρ * T) * (C T / L) ^ (-θ) * (K T / L)) atTop (𝓝 0) :=
  fun htvc => hoff (proposition_11_5_unique hθ hL hftd h41 hC0 heuler hK htvc).1

/-- Acemoglu, Exercise 11.16, MS p. 439: **the transversality condition** holds on the
equilibrium path of Proposition 11.5: with `K = K₀e^{g*t}`, `C = (f̃ − δ − g*)K`,
`e^{−ρT}u'(C/L)(K/L) → 0` under (11.41). (No transitional dynamics:
`proposition_11_5_unique`.) -/
theorem exercise_11_16 {ft L ftd δ ρ θ K0 : ℝ} (hθ : 0 < θ) (hL : 0 < L) (hK0 : 0 < K0)
    (hftd : 0 < ftd) (h41 : (1 - θ) * (ft - L * ftd - δ) < ρ) :
    Tendsto (fun T => Real.exp (-ρ * T) *
      ((ft - δ - romerGStar ft L ftd δ ρ θ) * (K0 * Real.exp (romerGStar ft L ftd δ ρ θ * T)) /
        L) ^ (-θ) * (K0 * Real.exp (romerGStar ft L ftd δ ρ θ * T) / L)) atTop (𝓝 0) := by
  set g := romerGStar ft L ftd δ ρ θ
  obtain ⟨he, hlt, hm⟩ : θ * g = (ft - L * ftd - δ) - ρ ∧ g < ft - L * ftd - δ ∧
      0 < ft - δ - g := romer_gstar_facts hθ (mul_pos hL hftd).le h41
  set c0 := (ft - δ - g) * K0 / L
  have hc0 : 0 < c0 := div_pos (mul_pos hm hK0) hL
  have e : ∀ T, Real.exp (-ρ * T) * ((ft - δ - g) * (K0 * Real.exp (g * T)) / L) ^ (-θ) *
      (K0 * Real.exp (g * T) / L) =
      (c0 ^ (-θ) * (K0 / L)) * Real.exp ((g - (ft - L * ftd - δ)) * T) := fun T => by
    rw [show (ft - δ - g) * (K0 * Real.exp (g * T)) / L = c0 * Real.exp (g * T) by
      simp only [c0]; ring, Real.mul_rpow hc0.le (Real.exp_pos _).le, ← Real.exp_mul]
    have : Real.exp (-ρ * T) * Real.exp (g * T * -θ) * Real.exp (g * T) =
        Real.exp ((g - (ft - L * ftd - δ)) * T) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; linear_combination (-T) * he
    rw [← this]; ring
  simp only [e]
  exact investSpecific_const_mul_exp_tendsto (by linarith)

/-- Acemoglu, Exercise 11.17, MS p. 439: **population growth**. With `L(t) = L₀e^{nt}`, `n > 0`,
and `f̃'' < 0`, the market return `f̃(L(t)) − L(t)f̃'(L(t)) − δ` and hence the Euler growth rate
`(r(t) − ρ)/θ` are strictly increasing in `t`, so no path has a constant growth rate. -/
theorem exercise_11_17 {ft ftd ftdd : ℝ → ℝ} {L0 n δ ρ θ : ℝ}
    (h1 : ∀ x, 0 < x → HasDerivAt ft (ftd x) x) (h2 : ∀ x, 0 < x → HasDerivAt ftd (ftdd x) x)
    (hneg : ∀ x, 0 < x → ftdd x < 0) (hL0 : 0 < L0) (hn : 0 < n) (hθ : 0 < θ) :
    StrictMono (fun t => (ft (L0 * Real.exp (n * t)) -
        L0 * Real.exp (n * t) * ftd (L0 * Real.exp (n * t)) - δ - ρ) / θ) ∧
      ∀ g : ℝ, ¬ ∀ t, (ft (L0 * Real.exp (n * t)) -
        L0 * Real.exp (n * t) * ftd (L0 * Real.exp (n * t)) - δ - ρ) / θ = g := by
  have hmono := romer_scale_effect_mono h1 h2 hneg
  have hsm : StrictMono (fun t => (ft (L0 * Real.exp (n * t)) -
      L0 * Real.exp (n * t) * ftd (L0 * Real.exp (n * t)) - δ - ρ) / θ) := by
    intro s t hst
    have hLs : L0 * Real.exp (n * s) < L0 * Real.exp (n * t) :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) hL0
    have := hmono (show L0 * Real.exp (n * s) ∈ Ioi 0 from mul_pos hL0 (Real.exp_pos _))
      (show L0 * Real.exp (n * t) ∈ Ioi 0 from mul_pos hL0 (Real.exp_pos _)) hLs
    exact div_lt_div_of_pos_right (by linarith) hθ
  refine ⟨hsm, fun g hg => ?_⟩
  have h0 := hg 0
  have h1 := hg 1
  have := hsm (zero_lt_one' ℝ)
  simp only at this
  linarith

/-- Acemoglu, Exercise 11.18, MS p. 439: **a capital-income subsidy**. With `R = f̃ − Lf̃' > 0`
and the subsidy `τ = Lf̃'/R` on the rental rate, financed by a lump-sum tax `τRK/L` per worker,
the household's return is `(1 + τ)R − δ = f̃ − δ`. Under the planner's condition
`(1 − θ)(f̃ − δ) < ρ`, the planner's path `K = K₀e^{g^S t}`, `C = (f̃ − δ − g^S)K` satisfies
the resource constraint and is optimal for the household: it is a competitive equilibrium. -/
theorem exercise_11_18_capital_subsidy {ft L ftd δ ρ θ K0 : ℝ} {u : ℝ → ℝ} (hθ : 0 < θ)
    (hL : 0 < L) (hK0 : 0 < K0) (hR : 0 < ft - L * ftd)
    (hplanner : (1 - θ) * (ft - δ) < ρ)
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y) :
    let τ := L * ftd / (ft - L * ftd)
    let g := romerGPlanner ft δ ρ θ
    let K := fun t => K0 * Real.exp (g * t)
    let C := fun t => (ft - δ - g) * K t
    (1 + τ) * (ft - L * ftd) - δ = ft - δ ∧
      (∀ t, HasDerivAt K (ft * K t - δ * K t - C t) t) ∧
      HouseholdOptimal ρ 0 u (fun _ => (1 + τ) * (ft - L * ftd) - δ)
        (fun t => K t * ftd - τ * (ft - L * ftd) * K t / L) (K0 / L)
        (fun t => K t / L) (fun t => C t / L) := by
  intro τ g K C
  have hτ : (1 + τ) * (ft - L * ftd) = ft := by simp only [τ]; field_simp; ring
  have hm : 0 < ft - δ - g := romer_planner_ratio_pos hθ hplanner
  have he : θ * g = (ft - δ) - ρ := by simp only [g, romerGPlanner]; field_simp
  have hKd : ∀ t, HasDerivAt K (g * K t) t := fun t =>
    (((hasDerivAt_id' t).const_mul g).exp.const_mul K0).congr_deriv (by simp only [K]; ring)
  refine ⟨by rw [hτ], fun t => (hKd t).congr_deriv (by simp only [C]; ring), ?_⟩
  have ha : (fun t => K t / L) = fun s => (K0 / L) * Real.exp (g * s) := by
    funext s; simp only [K]; ring
  have hc : (fun t => C t / L) = fun s => ((ft - δ - g) * K0 / L) * Real.exp (g * s) := by
    funext s; simp only [C, K]; ring
  rw [ha, hc, hτ]
  refine investSpecific_household_exp hconc hu (div_pos (mul_pos hm hK0) hL) he (by linarith)
    (fun t _ => ?_)
  simp only [K, τ]
  have := hL.ne'
  have := hR.ne'
  field_simp
  ring

/-- Acemoglu, Exercise 11.18, MS p. 439: **an investment subsidy**. With `R = f̃ − Lf̃' > 0`,
`f̃ > 0`, and a subsidy `s = Lf̃'/f̃` to the price of capital goods (so a unit of capital costs
`1 − s`), financed by the lump-sum tax `s(K̇ + δK)/L` per worker, wealth `a = (1 − s)K/L` earns
`R/(1 − s) − δ = f̃ − δ`, and under the planner's condition the planner's path is optimal for the
household: it is a competitive equilibrium. -/
theorem exercise_11_18_investment_subsidy {ft L ftd δ ρ θ K0 : ℝ} {u : ℝ → ℝ} (hθ : 0 < θ)
    (hL : 0 < L) (hK0 : 0 < K0) (hR : 0 < ft - L * ftd) (hft : 0 < ft)
    (hplanner : (1 - θ) * (ft - δ) < ρ)
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y) :
    let s := L * ftd / ft
    let g := romerGPlanner ft δ ρ θ
    let K := fun t => K0 * Real.exp (g * t)
    let C := fun t => (ft - δ - g) * K t
    (ft - L * ftd) / (1 - s) - δ = ft - δ ∧
      HouseholdOptimal ρ 0 u (fun _ => (ft - L * ftd) / (1 - s) - δ)
        (fun t => K t * ftd - s * (g * K t + δ * K t) / L) ((1 - s) * K0 / L)
        (fun t => (1 - s) * K t / L) (fun t => C t / L) := by
  intro s g K C
  have h1s : 1 - s = (ft - L * ftd) / ft := by simp only [s]; field_simp
  have hs : (ft - L * ftd) / (1 - s) = ft := by
    rw [h1s]; field_simp
  have hm : 0 < ft - δ - g := romer_planner_ratio_pos hθ hplanner
  have he : θ * g = (ft - δ) - ρ := by simp only [g, romerGPlanner]; field_simp
  refine ⟨by rw [hs], ?_⟩
  have ha : (fun t => (1 - s) * K t / L) = fun x => ((1 - s) * K0 / L) * Real.exp (g * x) := by
    funext x; simp only [K]; ring
  have hc : (fun t => C t / L) = fun x => ((ft - δ - g) * K0 / L) * Real.exp (g * x) := by
    funext x; simp only [C, K]; ring
  rw [ha, hc, hs]
  refine investSpecific_household_exp hconc hu (div_pos (mul_pos hm hK0) hL) he (by linarith)
    (fun t _ => ?_)
  simp only [K, s]
  have := hL.ne'
  have := hft.ne'
  field_simp
  ring

/-- Acemoglu, Exercise 11.19(3), MS p. 440: **uniqueness of the BGP growth rate**. On a BGP the
Euler equation `C_{t+1}/C_t = γ` with `γ^θ = βR` has the unique positive solution
`γ = (βR)^{1/θ}`. -/
theorem exercise_11_19_unique {β R θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) (heuler : γ ^ θ = β * R) :
    γ = (β * R) ^ (1 / θ) := by
  rw [← heuler, one_div, Real.rpow_rpow_inv hγ.le hθ.ne']

/-- Acemoglu, Exercise 11.19(3), MS p. 440: **the BGP of the discrete Romer model** (`A = K`,
`δ = 1`, output `Y = Kφ` with `φ = F(1, L)`, gross return `R = F₁(1, L) ≤ φ`). With
`β ∈ (0, 1)`, `θ > 0`, `βR > 1` and `γ = (βR)^{1/θ} < R`: growth is positive (`γ > 1`), the
path `K_t = K₀γ^t`, `C_t = (φ − γ)K_t` has positive consumption, satisfies the resource
constraint `K_{t+1} = φK_t − C_t` and the Euler equation `C_t^{−θ} = βR C_{t+1}^{−θ}`, and the
transversality condition `β^t C_t^{−θ} K_{t+1} → 0`. -/
theorem exercise_11_19_3 {β θ R φ K0 : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hR : 0 < R)
    (hRφ : R ≤ φ) (hK0 : 0 < K0) (h1 : 1 < β * R) (h2 : (β * R) ^ (1 / θ) < R) :
    let γ := (β * R) ^ (1 / θ)
    let K := fun t : ℕ => K0 * γ ^ t
    let C := fun t : ℕ => (φ - γ) * K t
    1 < γ ∧ (∀ t, 0 < C t) ∧ (∀ t, K (t + 1) = φ * K t - C t) ∧
      (∀ t, C t ^ (-θ) = β * R * C (t + 1) ^ (-θ)) ∧
      Tendsto (fun t : ℕ => β ^ t * C t ^ (-θ) * K (t + 1)) atTop (𝓝 0) := by
  intro γ K C
  have hβR : 0 < β * R := mul_pos hβ hR
  have hγ1 : 1 < γ := Real.one_lt_rpow h1 (by positivity)
  have hγ : 0 < γ := by linarith
  have hγθ : γ ^ θ = β * R := by
    simp only [γ]; rw [← Real.rpow_mul hβR.le, one_div, inv_mul_cancel₀ hθ.ne', Real.rpow_one]
  have hm : 0 < φ - γ := by linarith
  have hC : ∀ t : ℕ, C t ^ (-θ) = ((φ - γ) * K0) ^ (-θ) * ((γ ^ θ) ^ t)⁻¹ := fun t => by
    simp only [C, K]
    rw [show (φ - γ) * (K0 * γ ^ t) = ((φ - γ) * K0) * γ ^ t by ring,
      Real.mul_rpow (mul_pos hm hK0).le (pow_nonneg hγ.le t),
      Real.rpow_neg (pow_nonneg hγ.le t), ← Real.rpow_natCast_mul hγ.le, mul_comm (t : ℝ) θ,
      Real.rpow_mul_natCast hγ.le]
  refine ⟨hγ1, fun t => mul_pos hm (mul_pos hK0 (pow_pos hγ t)),
    fun t => by simp only [C, K]; ring, fun t => ?_, ?_⟩
  · rw [hC, hC, hγθ, pow_succ]
    have : 0 < (β * R) ^ t := pow_pos hβR t
    field_simp
  · have e : ∀ t : ℕ, β ^ t * C t ^ (-θ) * K (t + 1) =
        (((φ - γ) * K0) ^ (-θ) * K0 * γ) * (γ / R) ^ t := fun t => by
      rw [hC, hγθ]
      simp only [K]
      rw [mul_pow, div_pow, pow_succ]
      have : 0 < (β * R) ^ t := pow_pos hβR t
      have : 0 < R ^ t := pow_pos hR t
      field_simp
    simp only [e]
    have hlt : γ / R < 1 := (div_lt_one hR).mpr h2
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hγ hR).le hlt).const_mul
      (((φ - γ) * K0) ^ (-θ) * K0 * γ)

/-- Acemoglu, Exercise 11.19(3), MS p. 440: on the BGP, `β γ^{1−θ} = γ/R`, so the
transversality term `β^t C_t^{−θ}K_{t+1}`, proportional to `(γ/R)^t`, vanishes iff `γ < R`, i.e.
`β^{1/θ}R^{(1−θ)/θ} < 1`; and growth is positive iff `βR > 1`. -/
theorem exercise_11_19_tvc_iff {β θ R : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hR : 0 < R) :
    β * ((β * R) ^ (1 / θ)) ^ (1 - θ) = (β * R) ^ (1 / θ) / R ∧
      (Tendsto (fun t : ℕ => ((β * R) ^ (1 / θ) / R) ^ t) atTop (𝓝 0) ↔
        (β * R) ^ (1 / θ) < R) ∧
      (1 < (β * R) ^ (1 / θ) ↔ 1 < β * R) := by
  have hβR : 0 < β * R := mul_pos hβ hR
  set γ := (β * R) ^ (1 / θ)
  have hγ : 0 < γ := by positivity
  have hγθ : γ ^ θ = β * R := by
    simp only [γ]; rw [← Real.rpow_mul hβR.le, one_div, inv_mul_cancel₀ hθ.ne', Real.rpow_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.rpow_sub hγ, Real.rpow_one, hγθ]
    field_simp
  · constructor
    · intro h
      by_contra hge
      push Not at hge
      have h1 : 1 ≤ γ / R := (one_le_div hR).mpr hge
      have hle : ∀ t : ℕ, 1 ≤ (γ / R) ^ t := fun t => one_le_pow₀ h1
      have := ge_of_tendsto' h hle
      norm_num at this
    · intro h
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hγ hR).le ((div_lt_one hR).mpr h)
  · constructor
    · intro h
      by_contra hle
      push Not at hle
      have := Real.rpow_le_one hβR.le hle (by positivity : (0 : ℝ) ≤ 1 / θ)
      linarith
    · intro h
      exact Real.one_lt_rpow h (by positivity)

end RomerExercises

end Acemoglu.EndogenousGrowth

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Exercise 11.20: the Uzawa–Lucas model (Acemoglu, §11.7)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 11, Exercise 11.20 (MS pp. 440–441).
Output `Y = AK^α(φH)^{1−α}`, `K̇ = Y − C − δK`, `Ḣ = B(1 − φ)H − δH`, CRRA utility.

* (2) the growth rate of output `αg_K + (1 − α)(φ̇/φ + g_H)` (`exercise_11_20_2`).
* (3) the planner's costate for human capital satisfies `ρμ_H − μ̇_H = (B − δ)μ_H` once the
  `φ`-condition is used (`uzawaLucas_costate_H`); on a BGP the `φ`-condition and the two costate
  equations force `MPK = B`, i.e. `r* = B − δ` (`exercise_11_20_3_interest`); the Euler equation
  then gives `g* = (B − δ − ρ)/θ` (`exercise_11_20_3_growth`); on a BGP capital, human capital and
  consumption grow at the same rate, `K/(φH) = (αA/B)^{1/(1−α)}`, `φ = (B − δ − g*)/B`, so
  `k* = K/H` is unique (`exercise_11_20_3_bgp`).
* (4) the transversality condition holds on the BGP iff `(1 − θ)(B − δ) < ρ`, which is also
  exactly `φ* > 0` (`exercise_11_20_4`).
-/

namespace Acemoglu.EndogenousGrowth

open Real Filter Topology Set

section UzawaLucasModel

/-- Acemoglu, Exercise 11.20(3), MS p. 440: `g* = (B − δ − ρ)/θ`. -/
noncomputable def uzawaLucasG (B δ ρ θ : ℝ) : ℝ := (B - δ - ρ) / θ

/-- Acemoglu, Exercise 11.20(2), MS p. 440: **output growth**. With `Y = AK^α(φH)^{1−α}` and
positive `K`, `φ`, `H`, `Ẏ/Y = αK̇/K + (1 − α)(φ̇/φ + Ḣ/H)`. -/
theorem exercise_11_20_2 {A α t k' f' h' : ℝ} {K φ H : ℝ → ℝ} (hK : 0 < K t) (hφ : 0 < φ t)
    (hH : 0 < H t) (hKd : HasDerivAt K k' t) (hφd : HasDerivAt φ f' t)
    (hHd : HasDerivAt H h' t) :
    HasDerivAt (fun s => A * K s ^ α * (φ s * H s) ^ (1 - α))
      (A * K t ^ α * (φ t * H t) ^ (1 - α) *
        (α * (k' / K t) + (1 - α) * (f' / φ t + h' / H t))) t := by
  have hP : 0 < φ t * H t := mul_pos hφ hH
  have h1 := (hKd.rpow_const (p := α) (Or.inl hK.ne')).const_mul A
  have h2 := (hφd.mul hHd).rpow_const (p := 1 - α) (Or.inl hP.ne')
  refine (h1.mul h2).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [Real.rpow_sub_one hK.ne', Real.rpow_sub_one hP.ne']
  have := hK.ne'; have := hφ.ne'; have := hH.ne'
  field_simp

/-- Acemoglu, Exercise 11.20(3), MS p. 440: **the costate of human capital**. The planner's
condition for `H`, `ρμ_H − μ̇_H = μ_K(1 − α)Y/H + μ_H(B(1 − φ) − δ)`, and the condition for `φ`,
`μ_K(1 − α)Y/φ = μ_H BH`, give `ρμ_H − μ̇_H = μ_H(B − δ)`. -/
theorem uzawaLucas_costate_H {α B δ ρ μK μH μHdot Y H φ : ℝ} (hH : 0 < H) (hφ : 0 < φ)
    (hHfoc : ρ * μH - μHdot = μK * (1 - α) * Y / H + μH * (B * (1 - φ) - δ))
    (hφfoc : μK * (1 - α) * Y / φ = μH * B * H) :
    ρ * μH - μHdot = μH * (B - δ) := by
  have e : μK * (1 - α) * Y / H = μH * B * φ := by
    have := hH.ne'; have := hφ.ne'
    field_simp at hφfoc ⊢
    linarith
  rw [hHfoc, e]; ring

/-- Acemoglu, Exercise 11.20(3), MS p. 440: **`r* = B − δ`**. On a BGP the wage per unit of
human capital `w̄ = (1 − α)A(K/(φH))^α` is constant, so the `φ`-condition reads
`μ_K w̄ = μ_H B`. With the current-value costate equations `μ̇_K = μ_K(ρ − (MPK − δ))` and
`μ̇_H = μ_H(ρ − (B − δ))`, the marginal product of capital is `MPK = B`. -/
theorem exercise_11_20_3_interest {B δ ρ MPK w : ℝ} {μK μH : ℝ → ℝ} (hw : 0 < w)
    (hμK0 : 0 < μK 0) (hμK : HasDerivAt μK (μK 0 * (ρ - (MPK - δ))) 0)
    (hμH : HasDerivAt μH (μH 0 * (ρ - (B - δ))) 0) (hfoc : ∀ t, μK t * w = μH t * B) :
    MPK = B := by
  have h1 := hμK.mul_const w
  have h2 := hμH.mul_const B
  have hfun : (fun t => μK t * w) = fun t => μH t * B := funext hfoc
  rw [hfun] at h1
  have h := h1.unique h2
  have h0 := hfoc 0
  have : μK 0 * w * (B - MPK) = 0 := by linear_combination h - (ρ - (B - δ)) * h0
  rcases mul_eq_zero.mp this with h' | h'
  · exact absurd h' (mul_pos hμK0 hw).ne'
  · linarith

/-- Acemoglu, Exercise 11.20(3), MS p. 440: **`g* = (B − δ − ρ)/θ`**. If consumption grows at a
constant rate, `C = C₀e^{g_C t}`, and the costate `μ_K = C^{−θ}` obeys
`μ̇_K = μ_K(ρ − r*)` with `r* = B − δ`, then `g_C = g*`. -/
theorem exercise_11_20_3_growth {B δ ρ θ C0 gC : ℝ} (hθ : 0 < θ) (hC0 : 0 < C0)
    (hμ : HasDerivAt (fun t => (C0 * Real.exp (gC * t)) ^ (-θ))
      ((C0 * Real.exp (gC * 0)) ^ (-θ) * (ρ - (B - δ))) 0) :
    gC = uzawaLucasG B δ ρ θ := by
  have hc : ∀ t, (C0 * Real.exp (gC * t)) ^ (-θ) = C0 ^ (-θ) * Real.exp ((-θ * gC) * t) :=
    fun t => by
      rw [Real.mul_rpow hC0.le (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring
  have hfun : (fun t => (C0 * Real.exp (gC * t)) ^ (-θ)) =
      fun t => C0 ^ (-θ) * Real.exp ((-θ * gC) * t) := funext hc
  rw [hfun] at hμ
  have h2 := ((hasDerivAt_id' (0 : ℝ)).const_mul (-θ * gC)).exp.const_mul (C0 ^ (-θ))
  have h := hμ.unique h2
  simp only [mul_zero, Real.exp_zero, mul_one] at h
  have hpos : 0 < C0 ^ (-θ) := Real.rpow_pos_of_pos hC0 _
  have : C0 ^ (-θ) * (ρ - (B - δ) + θ * gC) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h' | h'
  · exact absurd h' hpos.ne'
  · unfold uzawaLucasG; rw [eq_div_iff hθ.ne']; linarith

/-- `K^α(φH)^{1−α} = (K/(φH))^{α−1}K` for positive `K`, `φH`. -/
theorem uzawaLucas_output_ratio {α K P : ℝ} (hK : 0 < K) (hP : 0 < P) :
    K ^ α * P ^ (1 - α) = (K / P) ^ (α - 1) * K := by
  rw [Real.div_rpow hK.le hP.le, Real.rpow_sub_one hK.ne', show α - 1 = -(1 - α) by ring,
    Real.rpow_neg hP.le]
  field_simp

/-- Acemoglu, Exercise 11.20(3), MS p. 440: **the balanced growth path**. Let
`K = K₀e^{g_K t}`, `H = H₀e^{g_H t}`, `C = C₀e^{g_C t}` (positive), `φ ∈ (0, 1)` constant, with
`K̇ = AK^α(φH)^{1−α} − δK − C` and `Ḣ = B(1 − φ)H − δH` at every date, and a constant interest
rate with `MPK = αA(K/(φH))^{α−1} = B` (as `exercise_11_20_3_interest` gives). Then
`g_K = g_H = g_C`, `K/(φH) = (αA/B)^{1/(1−α)}` and `φ = (B − δ − g_C)/B`; so
`k* = K/H = φ(αA/B)^{1/(1−α)}` is the unique value consistent with the BGP. -/
theorem exercise_11_20_3_bgp {A B α δ φ K0 H0 C0 gK gH gC : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hα0 : 0 < α) (hα1 : α < 1) (hφ : 0 < φ) (hK0 : 0 < K0) (hH0 : 0 < H0) (hC0 : 0 < C0)
    (hres : ∀ t, gK * (K0 * Real.exp (gK * t)) = A * (K0 * Real.exp (gK * t)) ^ α *
      (φ * (H0 * Real.exp (gH * t))) ^ (1 - α) - δ * (K0 * Real.exp (gK * t)) -
      C0 * Real.exp (gC * t))
    (hHacc : gH = B * (1 - φ) - δ)
    (hmpk : ∀ t,
      α * A * ((K0 * Real.exp (gK * t)) / (φ * (H0 * Real.exp (gH * t)))) ^ (α - 1) = B) :
    gK = gH ∧ gC = gK ∧ K0 / (φ * H0) = (α * A / B) ^ (1 / (1 - α)) ∧ φ = (B - δ - gC) / B := by
  have hx : ∀ t, ((K0 * Real.exp (gK * t)) / (φ * (H0 * Real.exp (gH * t)))) =
      (α * A / B) ^ (1 / (1 - α)) := fun t => by
    have hxpos : 0 < (K0 * Real.exp (gK * t)) / (φ * (H0 * Real.exp (gH * t))) := by positivity
    have h := hmpk t
    generalize (K0 * Real.exp (gK * t)) / (φ * (H0 * Real.exp (gH * t))) = x at h hxpos ⊢
    have hxa : x ^ (α - 1) = B / (α * A) := by
      rw [eq_div_iff (by positivity)]; linarith
    have hk : x ^ (1 - α) = α * A / B := by
      rw [show 1 - α = -(α - 1) by ring, Real.rpow_neg hxpos.le, hxa, inv_div]
    rw [← hk, ← Real.rpow_mul hxpos.le, mul_one_div_cancel (by linarith), Real.rpow_one]
  have hx0 := hx 0
  have hx1 := hx 1
  simp only [mul_zero, Real.exp_zero, mul_one] at hx0
  rw [← hx0] at hx1
  have hgKH : gK = gH := by
    simp only [mul_one] at hx1
    have := hφ.ne'; have := hH0.ne'; have := hK0.ne'
    field_simp at hx1
    exact Real.exp_injective (by linarith)
  -- consumption grows with capital
  have hY : ∀ t, A * (K0 * Real.exp (gK * t)) ^ α * (φ * (H0 * Real.exp (gH * t))) ^ (1 - α) =
      B / α * (K0 * Real.exp (gK * t)) := fun t => by
    have hK : 0 < K0 * Real.exp (gK * t) := by positivity
    have hP : 0 < φ * (H0 * Real.exp (gH * t)) := by positivity
    rw [mul_assoc, uzawaLucas_output_ratio hK hP]
    have h := hmpk t
    have := hα0.ne'
    calc A * (((K0 * Real.exp (gK * t)) / (φ * (H0 * Real.exp (gH * t)))) ^ (α - 1) *
          (K0 * Real.exp (gK * t))) =
        (α * A * ((K0 * Real.exp (gK * t)) / (φ * (H0 * Real.exp (gH * t)))) ^ (α - 1)) *
          (K0 * Real.exp (gK * t)) / α := by field_simp
      _ = B / α * (K0 * Real.exp (gK * t)) := by rw [h]; ring
  have hc : ∀ t, C0 * Real.exp (gC * t) = (B / α - δ - gK) * K0 * Real.exp (gK * t) := fun t => by
    have := hres t
    rw [hY t] at this
    linarith
  have hc0 := hc 0
  have hc1 := hc 1
  simp only [mul_zero, Real.exp_zero, mul_one] at hc0 hc1
  rw [← hc0] at hc1
  have hgC : gC = gK := by
    have : Real.exp gC = Real.exp gK := mul_left_cancel₀ hC0.ne' hc1
    exact Real.exp_injective this
  refine ⟨hgKH, hgC, hx0, ?_⟩
  rw [eq_div_iff hB.ne']
  linarith

/-- Acemoglu, Exercise 11.20(4), MS p. 440: **the transversality condition**. On the BGP with
`C = C₀e^{g*t}`, `K = K₀e^{g*t}` and `μ_K = C^{−θ}`, `e^{−ρt}μ_K K → 0` iff
`(1 − θ)(B − δ) < ρ`; and this is exactly `φ* = (B − δ − g*)/B > 0`. -/
theorem exercise_11_20_4 {B δ ρ θ C0 K0 : ℝ} (hθ : 0 < θ) (hB : 0 < B) (hC0 : 0 < C0)
    (hK0 : 0 < K0) :
    (Tendsto (fun T => Real.exp (-ρ * T) * (C0 * Real.exp (uzawaLucasG B δ ρ θ * T)) ^ (-θ) *
      (K0 * Real.exp (uzawaLucasG B δ ρ θ * T))) atTop (𝓝 0) ↔ (1 - θ) * (B - δ) < ρ) ∧
      (0 < (B - δ - uzawaLucasG B δ ρ θ) / B ↔ (1 - θ) * (B - δ) < ρ) := by
  set g := uzawaLucasG B δ ρ θ
  have hg : θ * g = B - δ - ρ := by simp only [g, uzawaLucasG]; field_simp
  have e : ∀ T, Real.exp (-ρ * T) * (C0 * Real.exp (g * T)) ^ (-θ) * (K0 * Real.exp (g * T)) =
      (C0 ^ (-θ) * K0) * Real.exp ((g - θ * g - ρ) * T) := fun T => by
    rw [Real.mul_rpow hC0.le (Real.exp_pos _).le, ← Real.exp_mul]
    have : Real.exp (-ρ * T) * Real.exp (g * T * -θ) * Real.exp (g * T) =
        Real.exp ((g - θ * g - ρ) * T) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [← this]; ring
  have hiff : g - θ * g - ρ < 0 ↔ (1 - θ) * (B - δ) < ρ := by
    constructor
    · intro h
      have : θ * (g - θ * g - ρ) < 0 := mul_neg_of_pos_of_neg hθ h
      nlinarith
    · intro h
      by_contra h'
      push Not at h'
      have : 0 ≤ θ * (g - θ * g - ρ) := mul_nonneg hθ.le h'
      nlinarith
  refine ⟨?_, ?_⟩
  · simp only [e]
    rw [AKMM.Growth.istc_exp_tendsto_zero_iff (by positivity), hiff]
  · rw [div_pos_iff_of_pos_right hB, ← hiff]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith

end UzawaLucasModel

end Acemoglu.EndogenousGrowth

set_option linter.style.longLine false
#print axioms Acemoglu.EndogenousGrowth.ak_crra
#print axioms Acemoglu.EndogenousGrowth.ak_crra_hasDerivAt
#print axioms Acemoglu.EndogenousGrowth.ak_crra_strictConcaveOn
#print axioms Acemoglu.EndogenousGrowth.ak_log_utility
#print axioms Acemoglu.EndogenousGrowth.ak_catching_up_unique
#print axioms Acemoglu.EndogenousGrowth.ak_linear_ode_unique
#print axioms Acemoglu.EndogenousGrowth.ak_discount_const
#print axioms Acemoglu.EndogenousGrowth.ak_discount_congr
#print axioms Acemoglu.EndogenousGrowth.ak_householdFeasible_congr
#print axioms Acemoglu.EndogenousGrowth.ak_householdOptimal_congr
#print axioms Acemoglu.EndogenousGrowth.ak_household_unique
#print axioms Acemoglu.EndogenousGrowth.equation_11_6_11_7
#print axioms Acemoglu.EndogenousGrowth.equation_11_4
#print axioms Acemoglu.EndogenousGrowth.equation_11_9
#print axioms Acemoglu.EndogenousGrowth.equation_11_8_11_10
#print axioms Acemoglu.EndogenousGrowth.equation_11_11
#print axioms Acemoglu.EndogenousGrowth.equation_11_12
#print axioms Acemoglu.EndogenousGrowth.equation_11_14
#print axioms Acemoglu.EndogenousGrowth.exercise_11_1
#print axioms Acemoglu.EndogenousGrowth.equation_11_15_11_16
#print axioms Acemoglu.EndogenousGrowth.equation_11_17
#print axioms Acemoglu.EndogenousGrowth.ak_household_optimal
#print axioms Acemoglu.EndogenousGrowth.proposition_11_1
#print axioms Acemoglu.EndogenousGrowth.proposition_11_2
#print axioms Acemoglu.EndogenousGrowth.ak_growth_comparative_statics
#print axioms Acemoglu.EndogenousGrowth.exercise_11_2
#print axioms Acemoglu.EndogenousGrowth.proposition_11_1_instance
#print axioms Acemoglu.EndogenousGrowth.equation_11_18_11_19
#print axioms Acemoglu.EndogenousGrowth.equation_11_20
#print axioms Acemoglu.EndogenousGrowth.equation_11_20_income_ratio
#print axioms Acemoglu.EndogenousGrowth.equation_11_20_income_ratio_needs_A_gt_delta
#print axioms Acemoglu.EndogenousGrowth.exercise_11_5
#print axioms Acemoglu.EndogenousGrowth.exercise_11_7
#print axioms Acemoglu.EndogenousGrowth.exercise_11_11_ak
#print axioms Acemoglu.EndogenousGrowth.ak_ex113_x
#print axioms Acemoglu.EndogenousGrowth.ak_ex113_k
#print axioms Acemoglu.EndogenousGrowth.ak_ex113_c
#print axioms Acemoglu.EndogenousGrowth.exercise_11_3_household
#print axioms Acemoglu.EndogenousGrowth.exercise_11_3_1
#print axioms Acemoglu.EndogenousGrowth.exercise_11_3_2
#print axioms Acemoglu.EndogenousGrowth.exercise_11_3_3
#print axioms Acemoglu.EndogenousGrowth.exercise_11_3_4
#print axioms Acemoglu.EndogenousGrowth.exercise_11_3_5
#print axioms Acemoglu.EndogenousGrowth.ak_ces
#print axioms Acemoglu.EndogenousGrowth.ak_ces'
#print axioms Acemoglu.EndogenousGrowth.ak_ces'_eq
#print axioms Acemoglu.EndogenousGrowth.ak_ces_hasDerivAt
#print axioms Acemoglu.EndogenousGrowth.exercise_11_4_4
#print axioms Acemoglu.EndogenousGrowth.exercise_11_4_5
#print axioms Acemoglu.EndogenousGrowth.exercise_11_4_7
#print axioms Acemoglu.EndogenousGrowth.exercise_11_4_8
#print axioms Acemoglu.EndogenousGrowth.exercise_11_6_steady_state
#print axioms Acemoglu.EndogenousGrowth.exercise_11_6_limit
#print axioms Acemoglu.EndogenousGrowth.equation_11_24
#print axioms Acemoglu.EndogenousGrowth.akh_strictConcaveOn
#print axioms Acemoglu.EndogenousGrowth.akh_wage_strictMono
#print axioms Acemoglu.EndogenousGrowth.akh_psi_strictAnti
#print axioms Acemoglu.EndogenousGrowth.equation_11_26
#print axioms Acemoglu.EndogenousGrowth.AKHFeasible
#print axioms Acemoglu.EndogenousGrowth.AKHFeasible.mk
#print axioms Acemoglu.EndogenousGrowth.AKHFeasible.init
#print axioms Acemoglu.EndogenousGrowth.AKHFeasible.hnonneg
#print axioms Acemoglu.EndogenousGrowth.AKHFeasible.cpos
#print axioms Acemoglu.EndogenousGrowth.AKHFeasible.ccont
#print axioms Acemoglu.EndogenousGrowth.AKHFeasible.budget
#print axioms Acemoglu.EndogenousGrowth.AKHFeasible.human
#print axioms Acemoglu.EndogenousGrowth.AKHFeasible.npg
#print axioms Acemoglu.EndogenousGrowth.AKHOptimal
#print axioms Acemoglu.EndogenousGrowth.akh_feasible_congr
#print axioms Acemoglu.EndogenousGrowth.akh_optimal_congr
#print axioms Acemoglu.EndogenousGrowth.akh_hamiltonian
#print axioms Acemoglu.EndogenousGrowth.akh_hamiltonian_derivs
#print axioms Acemoglu.EndogenousGrowth.equation_11_25
#print axioms Acemoglu.EndogenousGrowth.exercise_11_8
#print axioms Acemoglu.EndogenousGrowth.akh_returns_equal
#print axioms Acemoglu.EndogenousGrowth.akh_total_wealth
#print axioms Acemoglu.EndogenousGrowth.akh_candidate_optimal
#print axioms Acemoglu.EndogenousGrowth.AKHEquilibrium
#print axioms Acemoglu.EndogenousGrowth.AKHEquilibrium.mk
#print axioms Acemoglu.EndogenousGrowth.AKHEquilibrium.apos
#print axioms Acemoglu.EndogenousGrowth.AKHEquilibrium.hpos
#print axioms Acemoglu.EndogenousGrowth.AKHEquilibrium.household
#print axioms Acemoglu.EndogenousGrowth.proposition_11_3
#print axioms Acemoglu.EndogenousGrowth.exercise_11_9
#print axioms Acemoglu.EndogenousGrowth.AKHPlannerFeasible
#print axioms Acemoglu.EndogenousGrowth.AKHPlannerFeasible.mk
#print axioms Acemoglu.EndogenousGrowth.AKHPlannerFeasible.init
#print axioms Acemoglu.EndogenousGrowth.AKHPlannerFeasible.kpos
#print axioms Acemoglu.EndogenousGrowth.AKHPlannerFeasible.hpos
#print axioms Acemoglu.EndogenousGrowth.AKHPlannerFeasible.cpos
#print axioms Acemoglu.EndogenousGrowth.AKHPlannerFeasible.ccont
#print axioms Acemoglu.EndogenousGrowth.AKHPlannerFeasible.resource
#print axioms Acemoglu.EndogenousGrowth.AKHPlannerFeasible.human
#print axioms Acemoglu.EndogenousGrowth.AKHPlannerOptimal
#print axioms Acemoglu.EndogenousGrowth.akh_resource_bound
#print axioms Acemoglu.EndogenousGrowth.akh_resource_identity
#print axioms Acemoglu.EndogenousGrowth.exercise_11_10
#print axioms Acemoglu.EndogenousGrowth.exercise_11_11_human_capital
#print axioms Acemoglu.EndogenousGrowth.akh_sqrt_technology
#print axioms Acemoglu.EndogenousGrowth.equation_11_26_instance
#print axioms Acemoglu.EndogenousGrowth.akh_sqrt_16_25
#print axioms Acemoglu.EndogenousGrowth.exercise_11_11_human_capital_printed_false
#print axioms Acemoglu.EndogenousGrowth.proposition_11_3_instance
#print axioms Acemoglu.EndogenousGrowth.investSpecific_const_mul_exp_tendsto
#print axioms Acemoglu.EndogenousGrowth.investSpecific_household_exp
#print axioms Acemoglu.EndogenousGrowth.investSpecificGK
#print axioms Acemoglu.EndogenousGrowth.investSpecificKappa
#print axioms Acemoglu.EndogenousGrowth.investSpecificOutput
#print axioms Acemoglu.EndogenousGrowth.investSpecificPrice
#print axioms Acemoglu.EndogenousGrowth.investSpecificWage
#print axioms Acemoglu.EndogenousGrowth.investSpecific_denom_pos
#print axioms Acemoglu.EndogenousGrowth.investSpecific_rpow_ratio
#print axioms Acemoglu.EndogenousGrowth.investSpecific_wage_eq
#print axioms Acemoglu.EndogenousGrowth.investSpecific_price_mul
#print axioms Acemoglu.EndogenousGrowth.investSpecific_mpk
#print axioms Acemoglu.EndogenousGrowth.investSpecific_mpl
#print axioms Acemoglu.EndogenousGrowth.equation_11_29
#print axioms Acemoglu.EndogenousGrowth.investSpecific_price_growth
#print axioms Acemoglu.EndogenousGrowth.investSpecific_output_growth
#print axioms Acemoglu.EndogenousGrowth.investSpecific_wage_growth
#print axioms Acemoglu.EndogenousGrowth.equation_11_30
#print axioms Acemoglu.EndogenousGrowth.equation_11_31
#print axioms Acemoglu.EndogenousGrowth.equation_11_31_bgp
#print axioms Acemoglu.EndogenousGrowth.equation_11_32
#print axioms Acemoglu.EndogenousGrowth.equation_11_33_34
#print axioms Acemoglu.EndogenousGrowth.investSpecific_euler_every_t
#print axioms Acemoglu.EndogenousGrowth.investSpecific_output_exp
#print axioms Acemoglu.EndogenousGrowth.investSpecific_price_exp
#print axioms Acemoglu.EndogenousGrowth.investSpecific_kappa_facts
#print axioms Acemoglu.EndogenousGrowth.proposition_11_4
#print axioms Acemoglu.EndogenousGrowth.proposition_11_4_unique
#print axioms Acemoglu.EndogenousGrowth.proposition_11_4_printed_false
#print axioms Acemoglu.EndogenousGrowth.investSpecific_capital_deepening
#print axioms Acemoglu.EndogenousGrowth.investSpecific_growth_anti_rho
#print axioms Acemoglu.EndogenousGrowth.exercise_11_12_share
#print axioms Acemoglu.EndogenousGrowth.exercise_11_12_elasticity
#print axioms Acemoglu.EndogenousGrowth.exercise_11_12
#print axioms Acemoglu.EndogenousGrowth.exercise_11_13
#print axioms Acemoglu.EndogenousGrowth.exercise_11_13_sign
#print axioms Acemoglu.EndogenousGrowth.exercise_11_13_printed_false
#print axioms Acemoglu.EndogenousGrowth.exercise_11_14_2
#print axioms Acemoglu.EndogenousGrowth.exercise_11_14_steady_state
#print axioms Acemoglu.EndogenousGrowth.exercise_11_14_ratio
#print axioms Acemoglu.EndogenousGrowth.romerFtilde
#print axioms Acemoglu.EndogenousGrowth.romer_crs_intensive
#print axioms Acemoglu.EndogenousGrowth.equation_11_36
#print axioms Acemoglu.EndogenousGrowth.romer_output_per_worker
#print axioms Acemoglu.EndogenousGrowth.equation_11_37
#print axioms Acemoglu.EndogenousGrowth.equation_11_38
#print axioms Acemoglu.EndogenousGrowth.romer_scale_effect
#print axioms Acemoglu.EndogenousGrowth.romer_scale_effect_mono
#print axioms Acemoglu.EndogenousGrowth.romerGStar
#print axioms Acemoglu.EndogenousGrowth.romerGPlanner
#print axioms Acemoglu.EndogenousGrowth.equation_11_39
#print axioms Acemoglu.EndogenousGrowth.romer_gstar_facts
#print axioms Acemoglu.EndogenousGrowth.proposition_11_5
#print axioms Acemoglu.EndogenousGrowth.romer_capital_general
#print axioms Acemoglu.EndogenousGrowth.proposition_11_5_unique
#print axioms Acemoglu.EndogenousGrowth.romer_planner_euler
#print axioms Acemoglu.EndogenousGrowth.romer_planner_optimal
#print axioms Acemoglu.EndogenousGrowth.romer_planner_ratio_pos
#print axioms Acemoglu.EndogenousGrowth.romer_log_utility
#print axioms Acemoglu.EndogenousGrowth.proposition_11_6
#print axioms Acemoglu.EndogenousGrowth.proposition_11_6_printed_false
#print axioms Acemoglu.EndogenousGrowth.exercise_11_15_infeasible
#print axioms Acemoglu.EndogenousGrowth.exercise_11_15_tvc
#print axioms Acemoglu.EndogenousGrowth.exercise_11_16
#print axioms Acemoglu.EndogenousGrowth.exercise_11_17
#print axioms Acemoglu.EndogenousGrowth.exercise_11_18_capital_subsidy
#print axioms Acemoglu.EndogenousGrowth.exercise_11_18_investment_subsidy
#print axioms Acemoglu.EndogenousGrowth.exercise_11_19_unique
#print axioms Acemoglu.EndogenousGrowth.exercise_11_19_3
#print axioms Acemoglu.EndogenousGrowth.exercise_11_19_tvc_iff
#print axioms Acemoglu.EndogenousGrowth.uzawaLucasG
#print axioms Acemoglu.EndogenousGrowth.exercise_11_20_2
#print axioms Acemoglu.EndogenousGrowth.uzawaLucas_costate_H
#print axioms Acemoglu.EndogenousGrowth.exercise_11_20_3_interest
#print axioms Acemoglu.EndogenousGrowth.exercise_11_20_3_growth
#print axioms Acemoglu.EndogenousGrowth.uzawaLucas_output_ratio
#print axioms Acemoglu.EndogenousGrowth.exercise_11_20_3_bgp
#print axioms Acemoglu.EndogenousGrowth.exercise_11_20_4
