/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluNeoclassicalGrowth.Welfare
import AKMMGrowth.AKGrowth
import RamseyCassKoopmans.Concavity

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
