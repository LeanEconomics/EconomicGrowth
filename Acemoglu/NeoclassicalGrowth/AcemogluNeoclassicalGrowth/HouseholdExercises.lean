/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluNeoclassicalGrowth.Welfare

/-! # Exercises 8.1, 8.3, 8.19 and 8.20 (Acemoglu, Chapter 8)

Acemoglu, *Introduction to Modern Economic Growth*, §8.13, MS pp. 337–344.

* Exercise 8.1: within a period, the equal split `c_i = C/L` maximises the utilitarian sum
  `∫_0^L u(c_i) di` subject to `∫_0^L c_i ≤ C` (`exercise_8_1_1`), uniquely among continuous
  allocations when `u` is strictly concave (`exercise_8_1_1_unique`); the household's problem
  then becomes (8.3) subject to (8.7) (`exercise_8_1_2`).
* Exercise 8.3: without the no-Ponzi-game condition, every plan satisfying the flow budget is
  strictly beaten by consuming `η > 0` more for ever and borrowing the difference
  (`exercise_8_3`); the borrowing plan violates (8.10) (`exercise_8_3_violates_npg`); so the
  problem without (8.10) has no optimum (`exercise_8_3_no_optimum`).
* Exercise 8.19 (Ricardian equivalence): with the per-capita government budget
  `ḃ = (r − n)b + g − T` and the government's no-Ponzi-game condition, the present value of
  taxes is pinned down (`exercise_8_19_tax_pv`) and any two tax paths support the same
  consumption and capital paths (`exercise_8_19`, from the plan transfer
  `household_ricardian_feasible`). As printed, `ḃ = rb + g − T` with the discount rate `r − n`
  is inconsistent when `n ≠ 0`: two admissible tax paths then have different present values
  (`exercise_8_19_printed_pv_differs`).
* Exercise 8.20 (small open economy, `n = 0`, CRRA): capital jumps at once to `k*` with
  `f'(k*) = r* + δ` (`exercise_8_20_capital`); a steady state requires `r* = ρ`
  (`exercise_8_20_steady_state`, `exercise_8_20_printed_false`); with `r* = ρ` the household
  keeps its assets constant, consumes `w* + ρa(0)` and services the foreign debt `k* − a(0)` for
  ever without repaying it (`exercise_8_20`).
-/

namespace Acemoglu.NeoclassicalGrowth

open MeasureTheory Filter Topology Set

section HouseholdExercises

/-- Acemoglu, Exercise 8.1(1), MS pp. 337–338: with `u` concave and increasing on `(0, ∞)`, any
allocation `c_i > 0` of total consumption `∫_0^L c_i ≤ C` among the `L > 0` household members
gives a utilitarian sum `∫_0^L u(c_i) di` at most `L u(C/L)`, the value of the equal split. -/
theorem exercise_8_1_1 {u u' ci : ℝ → ℝ} {L C : ℝ} (hL : 0 < L) (hC : 0 < C)
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (u' y) y)
    (hu'pos : ∀ y, 0 < y → 0 < u' y) (hci : ∀ i ∈ Icc 0 L, 0 < ci i)
    (hint : IntervalIntegrable ci volume 0 L)
    (huint : IntervalIntegrable (fun i => u (ci i)) volume 0 L)
    (hbud : ∫ i in (0 : ℝ)..L, ci i ≤ C) :
    ∫ i in (0 : ℝ)..L, u (ci i) ≤ L * u (C / L) ∧
      ∫ _ in (0 : ℝ)..L, u (C / L) = L * u (C / L) ∧ ∫ _ in (0 : ℝ)..L, C / L = C := by
  set m := C / L with hm
  have hm0 : 0 < m := div_pos hC hL
  have hsup : ∀ i ∈ Icc 0 L, u (ci i) ≤ u m + u' m * (ci i - m) := by
    intro i hi
    have := RamseyCassKoopmans.concave_support hconc (mem_Ioi.mpr hm0)
      (mem_Ioi.mpr (hci i hi)) (hu m hm0)
    linarith
  have h1 : ∫ i in (0 : ℝ)..L, u (ci i) ≤ ∫ i in (0 : ℝ)..L, (u m + u' m * (ci i - m)) :=
    intervalIntegral.integral_mono_on hL.le huint
      (intervalIntegrable_const.add ((hint.sub intervalIntegrable_const).const_mul _)) hsup
  have h2 : ∫ i in (0 : ℝ)..L, (u m + u' m * (ci i - m)) =
      L * u m + u' m * ((∫ i in (0 : ℝ)..L, ci i) - L * m) := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((hint.sub intervalIntegrable_const).const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hint intervalIntegrable_const]
    simp
  have hLm : L * m = C := by rw [hm]; field_simp
  refine ⟨?_, by simp, by simp [hm]; field_simp⟩
  have := mul_nonpos_of_nonneg_of_nonpos (hu'pos m hm0).le
    (by linarith : (∫ i in (0 : ℝ)..L, ci i) - L * m ≤ 0)
  linarith

/-- Acemoglu, Exercise 8.1(1), MS p. 338 ("as long as `u` is strictly concave"): with `u`
strictly concave, a continuous allocation that does as well as the equal split is the equal
split: `c_i = C/L` for every member `i ∈ [0, L]`. -/
theorem exercise_8_1_1_unique {u u' ci : ℝ → ℝ} {L C : ℝ} (hL : 0 < L) (hC : 0 < C)
    (hconc : StrictConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (u' y) y)
    (hu'pos : ∀ y, 0 < y → 0 < u' y) (hci : ∀ i ∈ Icc 0 L, 0 < ci i)
    (hcc : ContinuousOn ci (Icc 0 L)) (hbud : ∫ i in (0 : ℝ)..L, ci i ≤ C)
    (hge : L * u (C / L) ≤ ∫ i in (0 : ℝ)..L, u (ci i)) :
    ∀ i ∈ Icc 0 L, ci i = C / L := by
  set m := C / L with hm
  have hm0 : 0 < m := div_pos hC hL
  have hucont : ContinuousOn u (Ioi 0) := fun y hy => (hu y hy).continuousAt.continuousWithinAt
  have hU : ContinuousOn (fun i => u (ci i)) (Icc 0 L) := hucont.comp hcc fun i hi => hci i hi
  set g : ℝ → ℝ := fun i => u m + u' m * (ci i - m) - u (ci i) with hg
  have hgc : ContinuousOn g (Icc 0 L) :=
    (continuousOn_const.add (continuousOn_const.mul (hcc.sub continuousOn_const))).sub hU
  have hg0 : ∀ i ∈ Icc 0 L, 0 ≤ g i := by
    intro i hi
    have := RamseyCassKoopmans.concave_support hconc.concaveOn (mem_Ioi.mpr hm0)
      (mem_Ioi.mpr (hci i hi)) (hu m hm0)
    simp only [hg]
    linarith
  have hUi : IntervalIntegrable (fun i => u (ci i)) volume 0 L := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [uIcc_of_le hL.le]
  have hcii : IntervalIntegrable ci volume 0 L := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [uIcc_of_le hL.le]
  have hgi : ∫ i in (0 : ℝ)..L, g i =
      L * u m + u' m * ((∫ i in (0 : ℝ)..L, ci i) - L * m) - ∫ i in (0 : ℝ)..L, u (ci i) := by
    simp only [hg]
    rw [intervalIntegral.integral_sub (intervalIntegrable_const.add
      ((hcii.sub intervalIntegrable_const).const_mul _)) hUi,
      intervalIntegral.integral_add intervalIntegrable_const
      ((hcii.sub intervalIntegrable_const).const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hcii intervalIntegrable_const]
    simp
  have hLm : L * m = C := by rw [hm]; field_simp
  have hgle : ∫ i in (0 : ℝ)..L, g i ≤ 0 := by
    rw [hgi]
    have := mul_nonpos_of_nonneg_of_nonpos (hu'pos m hm0).le
      (by linarith : (∫ i in (0 : ℝ)..L, ci i) - L * m ≤ 0)
    linarith
  intro i hi
  by_contra hne
  have hpos : 0 < g i := by
    have := RamseyCassKoopmans.strict_concave_support hconc (mem_Ioi.mpr hm0)
      (mem_Ioi.mpr (hci i hi)) (hu m hm0) hne
    simp only [hg]
    linarith
  have hint_pos : 0 < ∫ i in (0 : ℝ)..L, g i :=
    intervalIntegral.integral_pos hL hgc (fun x hx => hg0 x (Ioc_subset_Icc_self hx)) ⟨i, hi, hpos⟩
  linarith

/-- Acemoglu, Exercise 8.1(2), MS p. 338: with the equal split, the household's objective
`∫ e^{−ρt} L(t)u(C(t)/L(t))` is (8.3) `∫ e^{−(ρ−n)t}u(c)` (`L = e^{nt}`, `C = Lc`), and the
aggregate problem with budget `Ȧ = rA + W − C`, `W = wL`, is solved by `(La, Lc)` exactly when
`(a, c)` maximises (8.3) subject to (8.7) `ȧ = (r − n)a + w − c` and (8.10). -/
theorem exercise_8_1_2 {ρ n a0 : ℝ} {u r w a c : ℝ → ℝ} (hr : Continuous r) :
    (∀ T, household_aggregate_objective ρ n u (fun t => Real.exp (n * t) * c t) T =
      household_objective ρ n u c T) ∧
    (HouseholdAggregateOptimal ρ n u r w a0 (fun t => Real.exp (n * t) * a t)
        (fun t => Real.exp (n * t) * c t) ↔ HouseholdOptimal ρ n u r w a0 a c) :=
  ⟨household_aggregate_objective_eq ρ n u c, household_aggregate_optimal_iff hr⟩

/-- Acemoglu, Exercise 8.3, MS p. 338: a plan satisfying the flow budget (8.7) from `a(0) = a₀`,
with positive continuous consumption, without the no-Ponzi-game condition. -/
structure HouseholdFlowFeasible (n : ℝ) (r w : ℝ → ℝ) (a0 : ℝ) (a c : ℝ → ℝ) : Prop where
  init : a 0 = a0
  cpos : ∀ t, 0 ≤ t → 0 < c t
  ccont : ContinuousOn c (Ici 0)
  budget : ∀ t, 0 ≤ t → HasDerivAt a ((r t - n) * a t + w t - c t) t

/-- The debt of the Ponzi scheme of Exercise 8.3 per unit of extra consumption:
`exp(∫_0^t (r − n)) ∫_0^t exp(−∫_0^s (r − n)) ds`, the value at `t` of a unit flow of
borrowing since `0`. -/
noncomputable def household_ponzi (n : ℝ) (r : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (∫ s in (0 : ℝ)..t, (r s - n)) * ∫ s in (0 : ℝ)..t, household_discount n r s

/-- The Ponzi debt grows as `ḋ = (r − n)d + 1`, starts at `0`, and its discounted value is
`∫_0^t exp(−∫_0^s (r − n)) ds`. -/
theorem household_ponzi_props {n : ℝ} {r : ℝ → ℝ} (hr : Continuous r) :
    household_ponzi n r 0 = 0 ∧
      (∀ t, HasDerivAt (household_ponzi n r) ((r t - n) * household_ponzi n r t + 1) t) ∧
      ∀ t, household_discount n r t * household_ponzi n r t =
        ∫ s in (0 : ℝ)..t, household_discount n r s := by
  have hED : ∀ t, Real.exp (∫ s in (0 : ℝ)..t, (r s - n)) * household_discount n r t = 1 := by
    intro t
    rw [household_discount, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  refine ⟨by simp [household_ponzi], fun t => ?_, fun t => ?_⟩
  · have hE := (household_hasDerivAt_integral (b := fun s => r s - n)
      (hr.sub continuous_const) t).exp
    have hP := household_hasDerivAt_integral (household_discount_continuous (n := n) hr) t
    unfold household_ponzi
    convert hE.mul hP using 1
    rw [hED t]
    ring
  · rw [household_ponzi, ← mul_assoc, mul_comm (household_discount n r t), hED t, one_mul]

/-- Acemoglu, Exercise 8.3, MS p. 338: without the no-Ponzi-game condition every plan is
strictly dominated. If `(a, c)` satisfies the flow budget (8.7) (`r` continuous, `u` concave with
`u' > 0`), then for every `η > 0` the plan that consumes `c + η` and borrows the difference,
`ã(t) = a(t) − η exp(∫_0^t (r−n)) ∫_0^t exp(−∫_0^s (r−n)) ds`, also satisfies (8.7) from the
same `a(0)`, and its truncated objective exceeds that of `(a, c)` by at least a fixed `δ > 0`
from `T = 1` on. -/
theorem exercise_8_3 {ρ n a0 η : ℝ} {u u' r w a c : ℝ → ℝ} (hr : Continuous r) (hη : 0 < η)
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (u' y) y)
    (hu'pos : ∀ y, 0 < y → 0 < u' y) (hf : HouseholdFlowFeasible n r w a0 a c) :
    HouseholdFlowFeasible n r w a0 (fun t => a t - η * household_ponzi n r t)
        (fun t => c t + η) ∧
      ∃ δ > 0, ∀ T, 1 ≤ T →
        household_objective ρ n u c T + δ ≤ household_objective ρ n u (fun t => c t + η) T := by
  obtain ⟨hP0, hPd, -⟩ := household_ponzi_props (n := n) hr
  refine ⟨⟨by simp [hf.init, hP0], fun t ht => by linarith [hf.cpos t ht],
    hf.ccont.add continuousOn_const, fun t ht => ?_⟩, ?_⟩
  · convert (hf.budget t ht).sub ((hPd t).const_mul η) using 1
    ring
  have hucont : ContinuousOn u (Ioi 0) := fun y hy => (hu y hy).continuousAt.continuousWithinAt
  set g : ℝ → ℝ := fun t => Real.exp (-(ρ - n) * t) * (u (c t + η) - u (c t)) with hg
  have hcη : ContinuousOn (fun t => c t + η) (Ici 0) := hf.ccont.add continuousOn_const
  have hU1 : ContinuousOn (fun t => u (c t)) (Ici 0) :=
    hucont.comp hf.ccont fun t ht => hf.cpos t ht
  have hU2 : ContinuousOn (fun t => u (c t + η)) (Ici 0) :=
    hucont.comp hcη fun t ht => (by linarith [hf.cpos t ht] : (0 : ℝ) < c t + η)
  have hE : Continuous fun t : ℝ => Real.exp (-(ρ - n) * t) := by fun_prop
  have hgc : ContinuousOn g (Ici 0) := hE.continuousOn.mul (hU2.sub hU1)
  have hgpos : ∀ t, 0 ≤ t → 0 < g t := by
    intro t ht
    have hc := hf.cpos t ht
    have hs := RamseyCassKoopmans.concave_support hconc (mem_Ioi.mpr (by linarith : 0 < c t + η))
      (mem_Ioi.mpr hc) (hu _ (by linarith))
    have := hu'pos (c t + η) (by linarith)
    exact mul_pos (Real.exp_pos _) (by nlinarith)
  have hsub : ∀ T : ℝ, 0 ≤ T → uIcc 0 T ⊆ Ici 0 := fun T hT => by
    rw [uIcc_of_le hT]; exact Icc_subset_Ici_self
  have hgi : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable g volume 0 T := fun T hT =>
    (hgc.mono (hsub T hT)).intervalIntegrable
  refine ⟨∫ t in (0 : ℝ)..1, g t, intervalIntegral.integral_pos one_pos
    (hgc.mono Icc_subset_Ici_self) (fun t ht => (hgpos t ht.1.le).le)
    ⟨0, ⟨le_rfl, zero_le_one⟩, hgpos 0 le_rfl⟩, fun T hT => ?_⟩
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hdiff : household_objective ρ n u (fun t => c t + η) T - household_objective ρ n u c T =
      ∫ t in (0 : ℝ)..T, g t := by
    unfold household_objective
    have i2 : IntervalIntegrable (fun t => Real.exp (-(ρ - n) * t) * u (c t + η)) volume 0 T :=
      ((hE.continuousOn.mul hU2).mono (hsub T hT0)).intervalIntegrable
    have i1 : IntervalIntegrable (fun t => Real.exp (-(ρ - n) * t) * u (c t)) volume 0 T :=
      ((hE.continuousOn.mul hU1).mono (hsub T hT0)).intervalIntegrable
    rw [← intervalIntegral.integral_sub i2 i1]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hg]
    ring
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hgi 1 zero_le_one)
    ((hgi T hT0).symm.trans (hgi 1 zero_le_one) |>.symm)
  have hrest : 0 ≤ ∫ t in (1 : ℝ)..T, g t :=
    intervalIntegral.integral_nonneg hT fun t ht => (hgpos t (by linarith [ht.1])).le
  linarith

/-- Acemoglu, Exercise 8.3, MS p. 338: the borrowing plan violates the no-Ponzi-game condition
(8.10) whenever the original plan satisfies (8.11): its discounted assets end up below a fixed
negative bound. -/
theorem exercise_8_3_violates_npg {n η : ℝ} {r a : ℝ → ℝ} (hr : Continuous r) (hη : 0 < η)
    (h811 : Tendsto (fun t => household_discount n r t * a t) atTop (𝓝 0)) :
    ∃ η' > 0, ∀ᶠ T in atTop,
      household_discount n r T * (a T - η * household_ponzi n r T) ≤ -η' := by
  obtain ⟨-, -, hDP⟩ := household_ponzi_props (n := n) hr
  have hDc := household_discount_continuous (n := n) hr
  set P1 := ∫ s in (0 : ℝ)..1, household_discount n r s with hP1
  have hP1pos : 0 < P1 := intervalIntegral.integral_pos one_pos hDc.continuousOn
    (fun t _ => (household_discount_pos n r t).le) ⟨0, ⟨le_rfl, zero_le_one⟩,
      household_discount_pos n r 0⟩
  refine ⟨η * P1 / 2, by positivity, ?_⟩
  filter_upwards [h811.eventually (gt_mem_nhds (by positivity : 0 < η * P1 / 2)),
    eventually_ge_atTop 1] with T h1 hT
  have hmono : P1 ≤ ∫ s in (0 : ℝ)..T, household_discount n r s := by
    rw [hP1, ← intervalIntegral.integral_add_adjacent_intervals (hDc.intervalIntegrable 0 1)
      (hDc.intervalIntegrable 1 T)]
    have : 0 ≤ ∫ s in (1 : ℝ)..T, household_discount n r s :=
      intervalIntegral.integral_nonneg hT fun t _ => (household_discount_pos n r t).le
    linarith
  have e : household_discount n r T * (a T - η * household_ponzi n r T) =
      household_discount n r T * a T - η * ∫ s in (0 : ℝ)..T, household_discount n r s := by
    rw [← hDP T]
    ring
  rw [e]
  nlinarith

/-- Acemoglu, Exercise 8.3, MS p. 338: without the no-Ponzi-game condition the household's
problem has no solution: no plan satisfying only the flow budget is (catching-up) at least as
good as every other such plan. -/
theorem exercise_8_3_no_optimum {ρ n a0 : ℝ} {u u' r w : ℝ → ℝ} (hr : Continuous r)
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (u' y) y)
    (hu'pos : ∀ y, 0 < y → 0 < u' y) :
    ¬ ∃ a c, HouseholdFlowFeasible n r w a0 a c ∧ ∀ a' c', HouseholdFlowFeasible n r w a0 a' c' →
      ∀ ε > 0, ∀ᶠ T in atTop,
        household_objective ρ n u c' T ≤ household_objective ρ n u c T + ε := by
  rintro ⟨a, c, hf, hopt⟩
  obtain ⟨hf', δ, hδ, hgain⟩ := exercise_8_3 (ρ := ρ) hr one_pos hconc hu hu'pos hf
  obtain ⟨T, h1, h2⟩ := ((hopt _ _ hf' (δ / 2) (half_pos hδ)).and
    (eventually_ge_atTop 1)).exists
  linarith [hgain T h2]

/-- Acemoglu, Exercise 8.19, MS p. 342: the plan transfer behind Ricardian equivalence. Let
two debt paths satisfy the per-capita government budget `ḃ_i = (r − n)b_i + g − T_i` from the
same `b(0)` and the government's no-Ponzi-game condition `lim b_i exp(−∫(r − n)) = 0`. If
`(a, c)` is feasible for the household under taxes `T₁` (income `w − T₁`), then
`(a − b₁ + b₂, c)` is feasible under `T₂`. -/
theorem household_ricardian_feasible {n a0 : ℝ} {r w g T1 T2 b1 b2 a c : ℝ → ℝ}
    (hb1 : ∀ t, 0 ≤ t → HasDerivAt b1 ((r t - n) * b1 t + g t - T1 t) t)
    (hb2 : ∀ t, 0 ≤ t → HasDerivAt b2 ((r t - n) * b2 t + g t - T2 t) t) (h0 : b1 0 = b2 0)
    (hn1 : Tendsto (fun t => household_discount n r t * b1 t) atTop (𝓝 0))
    (hn2 : Tendsto (fun t => household_discount n r t * b2 t) atTop (𝓝 0))
    (hf : HouseholdFeasible n r (fun t => w t - T1 t) a0 a c) :
    HouseholdFeasible n r (fun t => w t - T2 t) a0 (fun t => a t - b1 t + b2 t) c := by
  refine ⟨by simp [hf.init, h0], hf.cpos, hf.ccont, fun t ht => ?_, fun η hη => ?_⟩
  · convert ((hf.budget t ht).sub (hb1 t ht)).add (hb2 t ht) using 1
    ring
  · have h3 : 0 < η / 3 := by positivity
    filter_upwards [hf.npg (η / 3) h3, hn1.eventually (gt_mem_nhds h3),
      hn2.eventually (lt_mem_nhds (neg_lt_zero.mpr h3))] with T h1 h2 h4
    have e : household_discount n r T * (a T - b1 T + b2 T) = household_discount n r T * a T -
        household_discount n r T * b1 T + household_discount n r T * b2 T := by ring
    rw [e]
    linarith

/-- Acemoglu, Exercise 8.19, MS p. 342 (Ricardian equivalence), with the per-capita government
budget `ḃ = (r − n)b + g − T`. If, under taxes `T₁` with debt `b₁`, consumption `c` and capital
`k` are an equilibrium allocation (the household holding `a = k + b₁` solves its problem at the
prices `r, w`), then under any other admissible taxes `T₂` with debt `b₂` from the same `b(0)`,
the same `c` and `k` are an equilibrium allocation (the household holds `k + b₂`). -/
theorem exercise_8_19 {ρ n k0 b0 : ℝ} {u r w g T1 T2 b1 b2 k c : ℝ → ℝ}
    (hb1 : ∀ t, 0 ≤ t → HasDerivAt b1 ((r t - n) * b1 t + g t - T1 t) t)
    (hb2 : ∀ t, 0 ≤ t → HasDerivAt b2 ((r t - n) * b2 t + g t - T2 t) t)
    (h01 : b1 0 = b0) (h02 : b2 0 = b0)
    (hn1 : Tendsto (fun t => household_discount n r t * b1 t) atTop (𝓝 0))
    (hn2 : Tendsto (fun t => household_discount n r t * b2 t) atTop (𝓝 0))
    (hopt : HouseholdOptimal ρ n u r (fun t => w t - T1 t) (k0 + b0) (fun t => k t + b1 t) c) :
    HouseholdOptimal ρ n u r (fun t => w t - T2 t) (k0 + b0) (fun t => k t + b2 t) c := by
  have e : (fun t => k t + b1 t - b1 t + b2 t) = fun t => k t + b2 t := by funext t; ring
  have hf := household_ricardian_feasible hb1 hb2 (h01.trans h02.symm) hn1 hn2 hopt.1
  simp only [add_sub_cancel_right] at hf
  refine ⟨hf, fun a' c' hf' => hopt.2 (fun t => a' t - b2 t + b1 t) c' ?_⟩
  exact household_ricardian_feasible hb2 hb1 (h02.trans h01.symm) hn2 hn1 hf'

/-- Acemoglu, Exercise 8.19, MS p. 342: with `ḃ = (r − n)b + g − T` (continuous `r, g, T`) and
the government's no-Ponzi-game condition, the present value of taxes equals the initial debt
plus the present value of spending: `∫_0^∞ e^{−∫(r−n)}T = b(0) + ∫_0^∞ e^{−∫(r−n)}g`. -/
theorem exercise_8_19_tax_pv {n PVg : ℝ} {r g T b : ℝ → ℝ} (hr : Continuous r)
    (hg : Continuous g) (hT : Continuous T)
    (hb : ∀ t, 0 ≤ t → HasDerivAt b ((r t - n) * b t + g t - T t) t)
    (hn : Tendsto (fun t => household_discount n r t * b t) atTop (𝓝 0))
    (hPVg : Tendsto (fun S => ∫ t in (0 : ℝ)..S, household_discount n r t * g t) atTop
      (𝓝 PVg)) :
    Tendsto (fun S => ∫ t in (0 : ℝ)..S, household_discount n r t * T t) atTop
      (𝓝 (b 0 + PVg)) := by
  have hD := household_discount_continuous (n := n) hr
  have h := ((hPVg.const_add (b 0)).sub hn)
  simp only [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with S hS
  rw [household_budget_discounted hr hg hT hb hS]
  have hs : ∫ t in (0 : ℝ)..S, household_discount n r t * (g t - T t) =
      (∫ t in (0 : ℝ)..S, household_discount n r t * g t) -
        ∫ t in (0 : ℝ)..S, household_discount n r t * T t := by
    simp_rw [mul_sub]
    exact intervalIntegral.integral_sub ((hD.mul hg).intervalIntegrable _ _)
      ((hD.mul hT).intervalIntegrable _ _)
  rw [hs]
  ring

/-- With `r ≡ 2` and `n = 1`, the discount factor is `e^{−t}`. -/
theorem household_discount_two_one (t : ℝ) :
    household_discount 1 (fun _ => 2) t = Real.exp (-t) := by
  simp only [household_discount, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  norm_num

/-- Acemoglu, Exercise 8.19, MS p. 342, as printed: the government budget `ḃ = rb + g − T`
together with the no-Ponzi-game condition at the rate `r − n` does not pin down the present
value of taxes when `n ≠ 0`. With `r = 2`, `n = 1`, `g = 0`: the debt `b₁ ≡ 0` with taxes
`T₁ ≡ 0`, and the debt `b₂(t) = t` with taxes `T₂(t) = 2t − 1`, both satisfy the printed budget
and `lim b e^{−∫(r−n)} = 0`, but the present values of taxes at the household's discount rate
are `0` and `1`. Taxes then change the household's lifetime budget and Ricardian equivalence
fails; with the per-capita budget `ḃ = (r − n)b + g − T` it holds (`exercise_8_19`). -/
theorem exercise_8_19_printed_pv_differs :
    (∀ t : ℝ, HasDerivAt (fun _ : ℝ => (0 : ℝ)) (2 * 0 + 0 - 0) t) ∧
      (∀ t : ℝ, HasDerivAt (fun s : ℝ => s) (2 * t + 0 - (2 * t - 1)) t) ∧
      Tendsto (fun t => household_discount 1 (fun _ => 2) t * 0) atTop (𝓝 0) ∧
      Tendsto (fun t => household_discount 1 (fun _ => 2) t * t) atTop (𝓝 0) ∧
      Tendsto (fun S => ∫ t in (0 : ℝ)..S, household_discount 1 (fun _ => 2) t * 0) atTop
        (𝓝 0) ∧
      Tendsto (fun S => ∫ t in (0 : ℝ)..S, household_discount 1 (fun _ => 2) t * (2 * t - 1))
        atTop (𝓝 1) := by
  have hte : Tendsto (fun t : ℝ => t * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have he : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  refine ⟨fun t => by simpa using hasDerivAt_const t (0 : ℝ), fun t => ?_, by simp, ?_,
    by simp, ?_⟩
  · convert hasDerivAt_id t using 1
    · rfl
    · ring
  · simp only [household_discount_two_one]
    simpa [mul_comm] using hte
  · have hval : ∀ S, ∫ t in (0 : ℝ)..S, household_discount 1 (fun _ => 2) t * (2 * t - 1) =
        1 - (2 * S + 1) * Real.exp (-S) := by
      intro S
      simp only [household_discount_two_one]
      have hd : ∀ x ∈ uIcc (0 : ℝ) S, HasDerivAt (fun t => -((2 * t + 1) * Real.exp (-t)))
          (Real.exp (-x) * (2 * x - 1)) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ => 2 * t + 1) 2 x := by
          simpa using ((hasDerivAt_id x).const_mul 2).add_const 1
        have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
          simpa using (hasDerivAt_neg x).exp
        convert (h1.mul h2).neg using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun t : ℝ => Real.exp (-t) * (2 * t - 1)).intervalIntegrable
          _ _)]
      simp
      ring
    simp only [hval]
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub ((hte.const_mul 2).add he)
    simp only [mul_zero, add_zero, sub_zero] at h
    refine h.congr fun S => ?_
    ring

/-- Acemoglu, Exercise 8.20, MS p. 342: in the small open economy the domestic rental rate is
pinned by the world rate, `f'(k) − δ = r*`; with `f'` strictly decreasing, capital equals `k*`
(`f'(k*) = r* + δ`) at every date, so it jumps to `k*` at once, financed by foreign
borrowing. -/
theorem exercise_8_20_capital {f' k : ℝ → ℝ} {rstar δ kstar : ℝ}
    (hanti : StrictAntiOn f' (Ioi 0)) (hks : 0 < kstar) (hfk : f' kstar = rstar + δ)
    (hk : ∀ t, 0 ≤ t → 0 < k t) (hR : ∀ t, 0 ≤ t → f' (k t) - δ = rstar) :
    ∀ t, 0 ≤ t → k t = kstar := fun t ht =>
  hanti.injOn (mem_Ioi.mpr (hk t ht)) (mem_Ioi.mpr hks) (by rw [hfk]; linarith [hR t ht])

/-- Acemoglu, Exercise 8.20, MS p. 342: with CRRA utility (`ε_u = θ > 0`) and the world rate
`r*`, consumption follows `ċ = c(r* − ρ)/θ`; it is constant (a steady state) if and only if
`r* = ρ`. -/
theorem exercise_8_20_steady_state {ρ θ rstar : ℝ} {c : ℝ → ℝ} (hθ : 0 < θ) (hc0 : 0 < c 0)
    (h814 : ∀ t, 0 ≤ t → HasDerivAt c (c t * ((rstar - ρ) / θ)) t) :
    (∀ t, 0 ≤ t → c t = c 0) ↔ rstar = ρ := by
  have hpath : ∀ t, 0 ≤ t → c t = c 0 * Real.exp ((rstar * t - ρ * t) / θ) := by
    intro t ht
    have := household_consumption_path_crra (r := fun _ => rstar) continuous_const h814 ht
    simpa [mul_comm] using this
  constructor
  · intro h
    have h1 := (hpath 1 zero_le_one).symm.trans (h 1 zero_le_one)
    have h2 : Real.exp ((rstar * 1 - ρ * 1) / θ) = 1 := by
      have := mul_left_cancel₀ hc0.ne' (h1.trans (mul_one (c 0)).symm)
      exact this
    rw [Real.exp_eq_one_iff] at h2
    have : rstar * 1 - ρ * 1 = 0 := by
      rcases div_eq_zero_iff.mp h2 with h | h
      · exact h
      · exact absurd h hθ.ne'
    linarith
  · intro h t ht
    rw [hpath t ht, h, sub_self, zero_div, Real.exp_zero, mul_one]

/-- Acemoglu, Exercise 8.20, MS p. 342, as printed ("characterize the steady state equilibrium"
with an arbitrary world rate): if `r* ≠ ρ` there is no steady state, because no positive
consumption path satisfying the Euler equation is constant. -/
theorem exercise_8_20_printed_false {ρ θ rstar : ℝ} (hθ : 0 < θ) (hne : rstar ≠ ρ) :
    ¬ ∃ c : ℝ → ℝ, 0 < c 0 ∧ (∀ t, 0 ≤ t → HasDerivAt c (c t * ((rstar - ρ) / θ)) t) ∧
      ∀ t, 0 ≤ t → c t = c 0 := by
  rintro ⟨c, hc0, h814, hconst⟩
  exact hne ((exercise_8_20_steady_state hθ hc0 h814).1 hconst)

/-- Acemoglu, Exercise 8.20, MS p. 342, with `r* = ρ > 0`, `n = 0`: at the world rate the
domestic wage is `w* = f(k*) − k*f'(k*)` with `f'(k*) = ρ + δ`. A household with initial
assets `a(0)` (its capital `k(0)`) keeps its assets constant and consumes
`c* = w* + ρa(0) > 0` for ever, which is optimal (against every plan satisfying (8.10)). Its
net foreign position `a(0) − k*` is constant: a country starting with `k(0) < k*` borrows
`k* − k(0)` at once and never repays it, servicing the debt by paying `ρ(k* − k(0))` each
period out of output: `c* = f(k*) − δk* − ρ(k* − a(0))`. -/
theorem exercise_8_20 {ρ δ kstar a0 : ℝ} {u u' f f' : ℝ → ℝ} (hρ : 0 < ρ)
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (u' y) y)
    (hu'pos : ∀ y, 0 < y → 0 < u' y) (hfk : f' kstar = ρ + δ)
    (hc : 0 < f kstar - kstar * f' kstar + ρ * a0) :
    HouseholdOptimal ρ 0 u (fun _ => ρ) (fun _ => f kstar - kstar * f' kstar) a0 (fun _ => a0)
        (fun _ => f kstar - kstar * f' kstar + ρ * a0) ∧
      f kstar - kstar * f' kstar + ρ * a0 = f kstar - δ * kstar - ρ * (kstar - a0) := by
  have hid : f kstar - kstar * f' kstar + ρ * a0 = f kstar - δ * kstar - ρ * (kstar - a0) := by
    rw [hfk]; ring
  set cs := f kstar - kstar * f' kstar + ρ * a0
  refine ⟨(household_sufficiency (ρ := ρ) (n := 0) (a := fun _ => a0) (r := fun _ => ρ)
    (w := fun _ => f kstar - kstar * f' kstar) (μ := fun _ => u' cs) continuous_const hconc hu
    hu'pos rfl (fun _ _ => hc) continuousOn_const (fun t _ => ?_) (fun _ _ => rfl)
    (fun t _ => ?_) ?_).2, hid⟩
  · convert hasDerivAt_const t a0 using 1
    simp only [cs]
    ring
  · convert hasDerivAt_const t (u' cs) using 1
    ring
  · have := ((AKMM.ContinuousTime.mangasarian_exp_neg_tendsto hρ).mul_const (u' cs)).mul_const a0
    simpa using this

end HouseholdExercises

end Acemoglu.NeoclassicalGrowth
