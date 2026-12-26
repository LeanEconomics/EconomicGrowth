import Mathlib
import OverlappingGenerations.OPExercises
import LeanEconomics.OLG.Diamond
import DiscreteTime.SolowSwanDynamics
import OverlappingGenerations.OPEfficiency
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import DiscreteTime.GeneralSolow
import Solow1956.Growth.GeneralSolowExamples
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Algebra.Ring.GeomSum
import AKMMContinuousTime.Mangasarian
import AKMMContinuousTime.ContinuousBudget
import RamseyCassKoopmans.NonescapingDynamics
import RamseyCassKoopmans.CooperativeShooting
import RamseyCassKoopmans.CompactExtension
set_option autoImplicit false

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Problems of infinity: Shell's economy (Acemoglu §9.1)

Acemoglu, *Introduction to Modern Economic Growth*, §9.1, MS pp. 346–348, and Exercise 9.1
(MS p. 377).

Countably many households `i ∈ ℕ` and goods `j ∈ ℕ`; household `i` has utility
`c_i^i + c_{i+1}^i` (`shellUtility`) and is endowed with one unit of good `i` (`shellEndow`).
Budget sets allow every good, with the value of a bundle bounded over every finite set of goods
(`shellInBudget`); an equilibrium (`IsShellEquilibrium`) has positive prices, `p₀ = 1`, optimal
choices and market clearing in the sense of `HasSum`.

* `proposition_9_1`: `p̄ = 1` with no trade is an equilibrium, and `Σ p̄_j = ∞`
  (`shell_prices_not_summable`).
* `proposition_9_2`: the no-trade equilibrium is not Pareto optimal; the allocation `x̃`
  (`shellTilde`) dominates it.
* `proposition_9_3`: after giving household `i ≥ 1`'s endowment to `i − 1` (`shellTilde_endow`),
  `(p̄, x̃)` is an equilibrium and `x̃` is Pareto optimal.
* `exercise_9_1`: in every equilibrium the allocation is no trade, and the equilibrium prices
  are exactly the positive non-decreasing sequences with `p₀ = 1` (`exercise_9_1_prices`).

Corrections. The equilibrium price vector is not unique (`exercise_9_1_price_not_unique`), so
Exercise 9.1 holds for the allocation only. Its hint has the inequalities reversed: equilibria
with `p_j > p_{j−1}` exist (`exercise_9_1_hint_printed_false`); what cannot occur is
`p_{j+1} < p_j`. The budget printed in the proof of Proposition 9.3 for household 0 reads
`c_0^0 + c_1^1 ≤ 2`; it is `c_0^0 + c_1^0 ≤ 2` (`proposition_9_3`).
-/

namespace Acemoglu.OverlappingGenerations

open Finset

/-! ### The economy -/

/-- Acemoglu, §9.1, MS p. 346: household `i` values only goods `i` and `i + 1`,
`u_i = c_i^i + c_{i+1}^i`. -/
def shellUtility (i : ℕ) (y : ℕ → ℝ) : ℝ := y i + y (i + 1)

/-- Acemoglu, §9.1, MS p. 346: household `i` owns one unit of good `i` (`ω i j`). -/
def shellEndow (i j : ℕ) : ℝ := if i = j then 1 else 0

/-- The budget set at prices `p` and income `m`: nonnegative bundles whose value over every
finite set of goods is at most `m`. -/
def shellInBudget (p : ℕ → ℝ) (m : ℝ) (y : ℕ → ℝ) : Prop :=
  (∀ j, 0 ≤ y j) ∧ ∀ S : Finset ℕ, ∑ j ∈ S, p j * y j ≤ m

/-- The value of household `i`'s endowment at prices `p`. -/
noncomputable def shellIncome (p : ℕ → ℝ) (ω : ℕ → ℕ → ℝ) (i : ℕ) : ℝ := ∑' j, p j * ω i j

/-- A competitive equilibrium of an exchange economy on goods `ℕ` and households `ℕ` with
utilities `U i` and endowments `ω`: positive prices with `p₀ = 1`, each household's choice is in
its budget set and maximises its utility there, and every market clears
(`Σ_i x_j^i = Σ_i ω_j^i`). -/
def IsShellEquilibriumU (U : ℕ → (ℕ → ℝ) → ℝ) (ω : ℕ → ℕ → ℝ) (p : ℕ → ℝ)
    (x : ℕ → ℕ → ℝ) : Prop :=
  (∀ j, 0 < p j) ∧ p 0 = 1 ∧
    (∀ i, shellInBudget p (shellIncome p ω i) (x i) ∧
      ∀ y, shellInBudget p (shellIncome p ω i) y → U i y ≤ U i (x i)) ∧
    ∀ j, ∃ e, HasSum (fun i => ω i j) e ∧ HasSum (fun i => x i j) e

/-- A competitive equilibrium of the Shell economy (utilities `c_i^i + c_{i+1}^i`). -/
def IsShellEquilibrium (ω : ℕ → ℕ → ℝ) (p : ℕ → ℝ) (x : ℕ → ℕ → ℝ) : Prop :=
  IsShellEquilibriumU shellUtility ω p x

/-- Feasibility: nonnegative consumption and, for every good, total consumption at most the one
unit the economy has. -/
def shellFeasible (x : ℕ → ℕ → ℝ) : Prop :=
  (∀ i j, 0 ≤ x i j) ∧ ∀ j (S : Finset ℕ), ∑ i ∈ S, x i j ≤ 1

/-- `y` Pareto dominates `x`: nobody is worse off and somebody is strictly better off. -/
def shellParetoDominates (y x : ℕ → ℕ → ℝ) : Prop :=
  (∀ i, shellUtility i (x i) ≤ shellUtility i (y i)) ∧
    ∃ i, shellUtility i (x i) < shellUtility i (y i)

/-- Pareto optimality: feasible and not dominated by any feasible allocation. -/
def shellParetoOptimal (x : ℕ → ℕ → ℝ) : Prop :=
  shellFeasible x ∧ ∀ y, shellFeasible y → ¬ shellParetoDominates y x

/-! ### Basic facts -/

/-- At prices `p` household `i`'s income from its own endowment is `p_i`. -/
theorem shell_income_endow (p : ℕ → ℝ) (i : ℕ) : shellIncome p shellEndow i = p i := by
  unfold shellIncome shellEndow
  simp only [mul_ite, mul_one, mul_zero]
  rw [tsum_eq_single i (fun j hj => ite_eq_right (Ne.symm hj)), ite_eq_left rfl]

/-- A bundle in the budget set satisfies `p_i y_i + p_{i+1} y_{i+1} ≤ m`. -/
theorem shell_budget_pair {p : ℕ → ℝ} {m : ℝ} {y : ℕ → ℝ} (hy : shellInBudget p m y) (i : ℕ) :
    p i * y i + p (i + 1) * y (i + 1) ≤ m := by
  have := hy.2 {i, i + 1}
  rwa [sum_pair (by omega)] at this

/-- Every market of the endowment economy has exactly one unit. -/
theorem shell_endow_hasSum (j : ℕ) : HasSum (fun i => shellEndow i j) 1 := by
  unfold shellEndow
  exact hasSum_ite_eq j 1

/-- Acemoglu, §9.1, MS p. 347: the equilibrium prices `p̄_j = 1` have `Σ_j p̄_j = ∞`, so the
First Welfare Theorem for infinitely many goods (Theorem 5.6) does not apply. -/
theorem shell_prices_not_summable : ¬ Summable (fun _ : ℕ => (1 : ℝ)) := by
  intro h
  have := h.tendsto_atTop_zero
  have h1 : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) := tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique h1 this)

/-- At prices with `p_i ≤ p_{i+1}`, consuming the own endowment is optimal for household `i`. -/
theorem shell_noTrade_optimal {p : ℕ → ℝ} (hp : ∀ j, 0 < p j) {i : ℕ} (hle : p i ≤ p (i + 1))
    {y : ℕ → ℝ} (hy : shellInBudget p (p i) y) :
    shellUtility i y ≤ shellUtility i (shellEndow i) := by
  have h := shell_budget_pair hy i
  have h0 := hy.1 (i + 1)
  have hpi := hp i
  unfold shellUtility shellEndow
  rw [ite_eq_left rfl, ite_eq_right (by omega)]
  have : p i * (y i + y (i + 1)) ≤ p i * 1 := by nlinarith
  nlinarith

/-- The endowment bundle is in the budget set at its own value. -/
theorem shell_endow_inBudget {p : ℕ → ℝ} (hp : ∀ j, 0 < p j) (i : ℕ) :
    shellInBudget p (p i) (shellEndow i) := by
  refine ⟨fun j => by unfold shellEndow; split_ifs <;> norm_num, fun S => ?_⟩
  unfold shellEndow
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq]
  split_ifs
  · exact le_rfl
  · exact (hp i).le

/-- Acemoglu, Proposition 9.1, MS p. 346: the prices `p̄_j = 1` and no trade form a competitive
equilibrium; and `Σ_j p̄_j = ∞`. -/
theorem proposition_9_1 :
    IsShellEquilibrium shellEndow (fun _ => 1) shellEndow ∧ ¬ Summable (fun _ : ℕ => (1 : ℝ)) := by
  have hp : ∀ j : ℕ, (0 : ℝ) < (fun _ => (1 : ℝ)) j := fun _ => one_pos
  refine ⟨⟨hp, rfl, fun i => ?_, fun j => ⟨1, shell_endow_hasSum j, shell_endow_hasSum j⟩⟩,
    shell_prices_not_summable⟩
  rw [shell_income_endow]
  exact ⟨shell_endow_inBudget hp i, fun y hy => shell_noTrade_optimal hp le_rfl hy⟩

/-! ### The allocation `x̃` -/

/-- Acemoglu, §9.1, MS p. 346: the allocation `x̃`: household 0 consumes goods 0 and 1, household
`i ≥ 1` consumes good `i + 1`. In closed form, household `i` gets good `j` iff `i = j − 1`
(natural-number subtraction). -/
def shellTilde (i j : ℕ) : ℝ := if i = j - 1 then 1 else 0

/-- `x̃` in words: household 0 has goods 0 and 1, household `i ≥ 1` has good `i + 1`; it is the
endowment `ω̃` obtained by giving household `i ≥ 1`'s unit to household `i − 1`. -/
theorem shellTilde_endow :
    (∀ j, shellTilde 0 j = shellEndow 0 j + shellEndow 1 j) ∧
      ∀ i, 1 ≤ i → ∀ j, shellTilde i j = shellEndow (i + 1) j := by
  refine ⟨fun j => ?_, fun i hi j => ?_⟩
  · unfold shellTilde shellEndow
    rcases Nat.lt_or_ge j 2 with h | h
    · interval_cases j <;> norm_num
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; norm_num
  · unfold shellTilde shellEndow
    by_cases h : i + 1 = j
    · rw [ite_eq_left (by omega), ite_eq_left h]
    · rw [ite_eq_right (by omega), ite_eq_right h]

/-- Utilities under `x̃`: 2 for household 0 and 1 for every other household. -/
theorem shellTilde_utility (i : ℕ) :
    shellUtility i (shellTilde i) = if i = 0 then 2 else 1 := by
  unfold shellUtility shellTilde
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h; norm_num
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]; norm_num

/-- Utility 1 for every household under no trade. -/
theorem shellEndow_utility (i : ℕ) : shellUtility i (shellEndow i) = 1 := by
  unfold shellUtility shellEndow
  rw [ite_eq_left rfl, ite_eq_right (by omega)]; norm_num

/-- Every market of `x̃` has exactly one unit. -/
theorem shellTilde_hasSum (j : ℕ) : HasSum (fun i => shellTilde i j) 1 := by
  unfold shellTilde
  exact hasSum_ite_eq (j - 1) 1

theorem shellEndow_feasible : shellFeasible shellEndow := by
  refine ⟨fun i j => by unfold shellEndow; split_ifs <;> norm_num, fun j S => ?_⟩
  unfold shellEndow
  rw [Finset.sum_ite_eq']
  split_ifs <;> norm_num

theorem shellTilde_feasible : shellFeasible shellTilde := by
  refine ⟨fun i j => by unfold shellTilde; split_ifs <;> norm_num, fun j S => ?_⟩
  unfold shellTilde
  rw [Finset.sum_ite_eq']
  split_ifs <;> norm_num

/-- Acemoglu, Proposition 9.2, MS p. 347: the no-trade equilibrium of Proposition 9.1 is not
Pareto optimal: `x̃` is feasible, leaves every household `i ≥ 1` as well off and makes household
0 strictly better off. -/
theorem proposition_9_2 :
    shellParetoDominates shellTilde shellEndow ∧ ¬ shellParetoOptimal shellEndow := by
  have hdom : shellParetoDominates shellTilde shellEndow := by
    refine ⟨fun i => ?_, 0, ?_⟩
    · rw [shellEndow_utility, shellTilde_utility]; split_ifs <;> norm_num
    · rw [shellEndow_utility, shellTilde_utility]; norm_num
  exact ⟨hdom, fun h => h.2 shellTilde shellTilde_feasible hdom⟩

/-- Feasibility bounds a single household's consumption of a good by 1. -/
theorem shell_feasible_le_one {y : ℕ → ℕ → ℝ} (hy : shellFeasible y) (i j : ℕ) : y i j ≤ 1 := by
  have := hy.2 j {i}
  rwa [sum_singleton] at this

/-- Feasibility bounds two households' consumption of a good by 1. -/
theorem shell_feasible_pair {y : ℕ → ℕ → ℝ} (hy : shellFeasible y) {a b : ℕ} (hab : a ≠ b)
    (j : ℕ) : y a j + y b j ≤ 1 := by
  have := hy.2 j {a, b}
  rwa [sum_pair hab] at this

/-- `x̃` is Pareto optimal. If a feasible `y` gives everyone at least their `x̃` utility, then
household 0 must get all of goods 0 and 1, and inductively household `i` all of good `i + 1`;
so nobody gains. -/
theorem shellTilde_paretoOptimal : shellParetoOptimal shellTilde := by
  refine ⟨shellTilde_feasible, fun y hy hdom => ?_⟩
  obtain ⟨hge, i0, hlt⟩ := hdom
  have hu : ∀ i, shellUtility i (shellTilde i) ≤ y i i + y i (i + 1) := fun i => hge i
  have h0 : y 0 0 = 1 ∧ y 0 1 = 1 := by
    have := hu 0
    rw [shellTilde_utility] at this
    have := shell_feasible_le_one hy 0 0
    have := shell_feasible_le_one hy 0 1
    simp only [ite_true] at *
    constructor <;> linarith
  have hclaim : ∀ i, y i (i + 1) = 1 := by
    intro i
    induction i with
    | zero => exact h0.2
    | succ k ih =>
      have hp := shell_feasible_pair hy (show k ≠ k + 1 by omega) (k + 1)
      have hz := hy.1 (k + 1) (k + 1)
      have hk := hu (k + 1)
      rw [shellTilde_utility, ite_eq_right (by omega)] at hk
      have := shell_feasible_le_one hy (k + 1) (k + 1 + 1)
      linarith
  have hdiag : ∀ k, y (k + 1) (k + 1) = 0 := by
    intro k
    have hp := shell_feasible_pair hy (show k ≠ k + 1 by omega) (k + 1)
    have hz := hy.1 (k + 1) (k + 1)
    rw [hclaim k] at hp
    linarith
  have heq : ∀ i, shellUtility i (y i) = shellUtility i (shellTilde i) := by
    intro i
    rw [shellTilde_utility]
    unfold shellUtility
    rcases i with _ | k
    · rw [h0.1, h0.2]; norm_num
    · rw [hdiag k, hclaim (k + 1)]; norm_num
  rw [heq i0] at hlt
  exact lt_irrefl _ hlt

/-- Household `i`'s income at `p̄` from the endowment `x̃`: 2 for household 0, 1 otherwise. -/
theorem shellTilde_income (i : ℕ) :
    shellIncome (fun _ => 1) shellTilde i = if i = 0 then 2 else 1 := by
  unfold shellIncome
  simp only [one_mul]
  rw [tsum_eq_sum (s := {i, i + 1}) (fun j hj => by
    unfold shellTilde
    rw [ite_eq_right]
    intro h
    simp only [mem_insert, mem_singleton, not_or] at hj
    omega), sum_pair (by omega)]
  unfold shellTilde
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h; norm_num
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]; norm_num

/-- Acemoglu, Proposition 9.3, MS pp. 347–348: with the endowment reallocated to `ω̃ = x̃`
(household `i ≥ 1`'s unit given to `i − 1`), the prices `p̄_j = 1` and the allocation `x̃` form a
competitive equilibrium, and `x̃` is Pareto optimal. The reallocation keeps one unit of every
good. (Household 0's budget is `c_0^0 + c_1^0 ≤ 2`; the printed `c_1^1` is a misprint.) -/
theorem proposition_9_3 :
    (∀ j, HasSum (fun i => shellTilde i j) 1) ∧
      IsShellEquilibrium shellTilde (fun _ => 1) shellTilde ∧ shellParetoOptimal shellTilde := by
  refine ⟨shellTilde_hasSum, ⟨fun _ => one_pos, rfl, fun i => ?_, fun j =>
    ⟨1, shellTilde_hasSum j, shellTilde_hasSum j⟩⟩, shellTilde_paretoOptimal⟩
  rw [shellTilde_income]
  refine ⟨⟨fun j => shellTilde_feasible.1 i j, fun S => ?_⟩, fun y hy => ?_⟩
  · simp only [one_mul]
    unfold shellTilde
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h
      rw [ite_eq_left rfl]
      rw [Finset.sum_boole]
      have hsub : S.filter (fun j => 0 = j - 1) ⊆ {0, 1} := by
        intro j hj
        simp only [mem_filter] at hj
        simp only [mem_insert, mem_singleton]
        omega
      have h2 := (Finset.card_le_card hsub).trans (Finset.card_le_two (a := 0) (b := 1))
      exact_mod_cast h2
    · rw [ite_eq_right (by omega)]
      rw [Finset.sum_boole]
      have hsub : S.filter (fun j => i = j - 1) ⊆ {i + 1} := by
        intro j hj
        simp only [mem_filter] at hj
        simp only [mem_singleton]
        omega
      have h2 := (Finset.card_le_card hsub).trans (Finset.card_singleton (i + 1)).le
      exact_mod_cast h2
  · have h := shell_budget_pair hy i
    simp only [one_mul] at h
    rw [shellTilde_utility]
    unfold shellUtility
    linarith

/-! ### Exercise 9.1 -/

/-- An optimal bundle spends nothing on goods the household does not value (its utility `U`
rises strictly with good `i` when good `i + 1` is held fixed): otherwise moving that spending to
the household's own good raises utility within the budget. -/
theorem shell_optimal_no_waste {U : (ℕ → ℝ) → ℝ} {p : ℕ → ℝ} (hp : ∀ j, 0 < p j) {m : ℝ}
    {i : ℕ} {x : ℕ → ℝ} (hU : ∀ y z : ℕ → ℝ, (∀ k, 0 ≤ y k) → (∀ k, 0 ≤ z k) → y i < z i →
      y (i + 1) = z (i + 1) → U y < U z)
    (hx : shellInBudget p m x) (hopt : ∀ y, shellInBudget p m y → U y ≤ U x)
    {j : ℕ} (hji : j ≠ i) (hj1 : j ≠ i + 1) : x j = 0 := by
  by_contra hne
  have hxj : 0 < x j := lt_of_le_of_ne (hx.1 j) (Ne.symm hne)
  set a := p j * x j / p i with ha
  have ha0 : 0 < a := div_pos (mul_pos (hp j) hxj) (hp i)
  set y : ℕ → ℝ := fun k => x k + (if k = i then a else 0) - (if k = j then x j else 0) with hy
  have hynn : ∀ k, 0 ≤ y k := by
    intro k
    simp only [hy]
    by_cases hk : k = j
    · subst hk; rw [ite_eq_right hji, ite_eq_left rfl]; norm_num
    · rw [ite_eq_right hk]
      have := hx.1 k
      split_ifs <;> linarith
  have hyb : shellInBudget p m y := by
    refine ⟨hynn, fun S => ?_⟩
    set T := S ∪ {i, j} with hT
    have hsub : S ⊆ T := Finset.subset_union_left
    have hiT : i ∈ T := by simp [hT]
    have hjT : j ∈ T := by simp [hT]
    have h1 : ∑ k ∈ S, p k * y k ≤ ∑ k ∈ T, p k * y k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun k _ _ => mul_nonneg (hp k).le (hynn k))
    have h2 : ∑ k ∈ T, p k * y k = ∑ k ∈ T, p k * x k := by
      simp only [hy, mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_ite,
        mul_zero, Finset.sum_ite_eq', ite_eq_left hiT, ite_eq_left hjT]
      have hc : p i * (p j * x j / p i) = p j * x j := by
        have := (hp i).ne'
        field_simp
      rw [ha] at *
      linarith
    have h3 := hx.2 T
    linarith
  have hu := hopt y hyb
  have h1 : x i < y i := by
    simp only [hy, ↓reduceIte, ite_eq_right (Ne.symm hji)]; linarith
  have h2 : x (i + 1) = y (i + 1) := by
    simp only [hy, ite_eq_right (show i + 1 ≠ i by omega), ite_eq_right (Ne.symm hj1)]; ring
  exact absurd hu (not_le.2 (hU x y hx.1 hynn h1 h2))

/-- In every equilibrium of an economy on the Shell endowments whose household `i` values goods
`i` and `i + 1` only, strictly increasingly in good `i`, the allocation is no trade: good 0 is
valued only by household 0, which must take all of it and so buys none of good 1, and so on. -/
theorem shell_equilibrium_noTrade {U : ℕ → (ℕ → ℝ) → ℝ} {p : ℕ → ℝ} {x : ℕ → ℕ → ℝ}
    (hU : ∀ i (y z : ℕ → ℝ), (∀ k, 0 ≤ y k) → (∀ k, 0 ≤ z k) → y i < z i →
      y (i + 1) = z (i + 1) → U i y < U i z)
    (h : IsShellEquilibriumU U shellEndow p x) : x = shellEndow := by
  obtain ⟨hp, _, hopt, hclear⟩ := h
  have hbud : ∀ i, shellInBudget p (p i) (x i) := fun i => by
    have := (hopt i).1; rwa [shell_income_endow] at this
  have hbest : ∀ i y, shellInBudget p (p i) y → U i y ≤ U i (x i) :=
    fun i y hy => (hopt i).2 y (by rwa [shell_income_endow])
  have hwaste : ∀ i j, j ≠ i → j ≠ i + 1 → x i j = 0 := fun i j h1 h2 =>
    shell_optimal_no_waste hp (hU i) (hbud i) (hbest i) h1 h2
  have hclear1 : ∀ j, HasSum (fun i => x i j) 1 := by
    intro j
    obtain ⟨e, he1, he2⟩ := hclear j
    rwa [he1.unique (shell_endow_hasSum j)] at he2
  have hnext : ∀ i, x i i = 1 → x i (i + 1) = 0 := by
    intro i hi
    have hb := shell_budget_pair (hbud i) i
    rw [hi] at hb
    have h0 := (hbud i).1 (i + 1)
    have hpi := hp (i + 1)
    have : p (i + 1) * x i (i + 1) ≤ 0 := by linarith
    have : x i (i + 1) ≤ 0 := by
      by_contra hc; push Not at hc; nlinarith
    linarith
  have hdiag : ∀ i, x i i = 1 := by
    intro i
    induction i with
    | zero =>
      have hs : HasSum (fun i => x i 0) (x 0 0) :=
        hasSum_single 0 (fun i hi => hwaste i 0 (Ne.symm hi) (by omega))
      exact hs.unique (hclear1 0)
    | succ k ih =>
      have hk := hnext k ih
      have hs : HasSum (fun i => x i (k + 1)) (x (k + 1) (k + 1)) :=
        hasSum_single (k + 1) (fun i hi => by
          by_cases hik : i = k
          · subst hik; exact hk
          · exact hwaste i (k + 1) (by omega) (by omega))
      exact hs.unique (hclear1 (k + 1))
  have hx : x = shellEndow := by
    funext i j
    unfold shellEndow
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl, hdiag i]
    · rw [ite_eq_right hij]
      by_cases hj : j = i + 1
      · subst hj; exact hnext i (hdiag i)
      · exact hwaste i j (Ne.symm hij) hj
  exact hx

/-- Acemoglu, Exercise 9.1, MS p. 377: in every competitive equilibrium of the Shell economy the
allocation is no trade, `x = x̄` (so the allocation of Proposition 9.1 is the unique equilibrium
allocation), and equilibrium prices are non-decreasing, `p_j ≤ p_{j+1}`. -/
theorem exercise_9_1 {p : ℕ → ℝ} {x : ℕ → ℕ → ℝ} (h : IsShellEquilibrium shellEndow p x) :
    x = shellEndow ∧ ∀ j, p j ≤ p (j + 1) := by
  have hx := shell_equilibrium_noTrade (U := shellUtility)
    (fun i y z _ _ h1 h2 => by unfold shellUtility; linarith) h
  obtain ⟨hp, _, hopt, _⟩ := h
  have hbest : ∀ i y, shellInBudget p (p i) y → shellUtility i y ≤ shellUtility i (x i) :=
    fun i y hy => (hopt i).2 y (by rwa [shell_income_endow])
  refine ⟨hx, fun j => ?_⟩
  by_contra hlt
  push Not at hlt
  set y : ℕ → ℝ := fun k => if k = j + 1 then p j / p (j + 1) else 0 with hy
  have hyb : shellInBudget p (p j) y := by
    refine ⟨fun k => by
      simp only [hy]; split_ifs
      · exact (div_pos (hp j) (hp (j + 1))).le
      · exact le_rfl, fun S => ?_⟩
    simp only [hy, mul_ite, mul_zero, Finset.sum_ite_eq']
    split_ifs
    · rw [mul_div_cancel₀ _ (hp (j + 1)).ne']
    · exact (hp j).le
  have hu := hbest j y hyb
  rw [hx, shellEndow_utility] at hu
  unfold shellUtility at hu
  simp only [hy, ite_eq_right (show j ≠ j + 1 by omega), ite_eq_left rfl, zero_add] at hu
  have : 1 < p j / p (j + 1) := by rw [one_lt_div (hp (j + 1))]; exact hlt
  linarith

/-- Acemoglu, Exercise 9.1, the converse: every positive non-decreasing price sequence with
`p₀ = 1` supports no trade as a competitive equilibrium. With `exercise_9_1` this characterises
the equilibria completely. -/
theorem exercise_9_1_prices {p : ℕ → ℝ} (hp : ∀ j, 0 < p j) (hp0 : p 0 = 1)
    (hmono : ∀ j, p j ≤ p (j + 1)) : IsShellEquilibrium shellEndow p shellEndow := by
  refine ⟨hp, hp0, fun i => ?_, fun j => ⟨1, shell_endow_hasSum j, shell_endow_hasSum j⟩⟩
  rw [shell_income_endow]
  exact ⟨shell_endow_inBudget hp i, fun y hy => shell_noTrade_optimal hp (hmono i) hy⟩

/-- Correction to Exercise 9.1, MS p. 377: the equilibrium price vector is not unique;
`p_j = j + 1` also supports no trade. Only the allocation is unique. -/
theorem exercise_9_1_price_not_unique :
    IsShellEquilibrium shellEndow (fun j => (j : ℝ) + 1) shellEndow ∧
      (fun j : ℕ => (j : ℝ) + 1) ≠ fun _ => 1 := by
  refine ⟨exercise_9_1_prices (fun j => by positivity) (by norm_num)
    (fun j => by push_cast; linarith), fun h => ?_⟩
  have := congrFun h 1
  norm_num at this

/-- Correction to the hint of Exercise 9.1, MS p. 377: "there cannot be any equilibrium with
`p_j > p_{j−1}`" is false (`p_j = j + 1` is an equilibrium price vector). The inequality is
reversed: `exercise_9_1` shows `p_{j+1} ≥ p_j` in every equilibrium. -/
theorem exercise_9_1_hint_printed_false :
    ¬ ∀ (p : ℕ → ℝ) (x : ℕ → ℕ → ℝ), IsShellEquilibrium shellEndow p x →
      ∀ j, ¬ p j < p (j + 1) := by
  intro h
  have := h _ _ exercise_9_1_price_not_unique.1 0
  norm_num at this

end Acemoglu.OverlappingGenerations

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# The baseline overlapping generations model (Acemoglu §9.2, (9.1)–(9.12))

Acemoglu, *Introduction to Modern Economic Growth*, §9.2.1–9.2.4, MS pp. 348–352. Two-period
lives, population `L(t) = (1 + n)^t L(0)`, full depreciation `δ = 1`, `R = f′(k)`,
`w = f(k) − kf′(k)`. The household side and the capital-market algebra are Miao's
(`Miao.OverlappingGenerations`, Chapter 16); this module states Acemoglu's versions and proves
them from Miao's and LeanEconomics' results.

* (9.2) `equation_9_2`; (9.3) `equation_9_3` (the rental rate is `f′(k)` and, with `δ = 1`, so is
  the gross return); (9.4) `equation_9_4`.
* §9.2.2: both constraints bind and `s ≥ 0` is automatic (`equation_9_5_binding`); the Euler
  equation (9.5) is necessary (`equation_9_5`) and sufficient (`equation_9_5_sufficient`);
  saving increases with the wage (`equation_9_6`).
* Definition 9.1 (`definition_9_1_equilibrium`); the fundamental law of motion (9.8)
  (`equation_9_8`, `IsDiamondPath`, the same as Miao's `OPIsDiamondEqmDep` at `δ = 1`:
  `diamond_path_iff_miao`); steady states (9.9) (`equation_9_9`).
* CRRA (9.10)–(9.12): `ψ = 1 + β^{−1/θ}R^{−(1−θ)/θ} > 1` (`diamondPsi`,
  `diamondPsi_gt_one`); the Euler
  ratio `c₂/c₁ = (βR)^{1/θ}` (`equation_9_10_euler`); (9.11) and its unique solution
  `s = w/ψ` (`equation_9_11`, `equation_9_11_unique`); (9.12) optimality of `s = w/ψ`
  (`equation_9_12`); `s_w = 1/ψ ∈ (0, 1)` (`equation_9_12_sw`); `s_r` and its sign
  (`equation_9_12_sr`, `equation_9_12_sr_sign`), with the monotonicity in `R`
  (`equation_9_12_mono`).
-/

namespace Acemoglu.OverlappingGenerations

open Set Filter Topology Miao.OverlappingGenerations

/-! ### Demographics and factor prices -/

/-- Acemoglu, (9.2), MS p. 348: population `L(t) = (1 + n)^t L(0)`. -/
noncomputable def diamondPop (n L0 : ℝ) (t : ℕ) : ℝ := (1 + n) ^ t * L0

/-- Acemoglu, (9.2), MS p. 348: the population grows at rate `n`, `L(t + 1) = (1 + n)L(t)`,
and is positive when `L(0) > 0` and `n > −1`. -/
theorem equation_9_2 (n L0 : ℝ) (t : ℕ) :
    diamondPop n L0 (t + 1) = (1 + n) * diamondPop n L0 t ∧
      (0 < 1 + n → 0 < L0 → 0 < diamondPop n L0 t) := by
  refine ⟨by unfold diamondPop; ring, fun hn hL => ?_⟩
  unfold diamondPop; positivity

/-- Acemoglu, (9.3), MS p. 348: if capital `K` maximises the firm's profit
`Lf(K′/L) − ρK′` at the rental rate `ρ`, then `ρ = f′(k)`; with full depreciation `δ = 1` the
gross return to saving `R = 1 − δ + ρ` is `f′(k)`. -/
theorem equation_9_3 {f fp : ℝ → ℝ} {K L ρ : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hf : HasDerivAt f (fp (K / L)) (K / L))
    (hmax : ∀ K' > 0, L * f (K' / L) - ρ * K' ≤ L * f (K / L) - ρ * K) :
    ρ = fp (K / L) ∧ 1 - 1 + ρ = fp (K / L) := by
  have h := ex_16_6_rate (δ := 1) hK hL hf hmax
  exact ⟨h.1, by linarith [h.1]⟩

/-- Acemoglu, (9.4), MS p. 349: if labour `L` maximises `L′f(K/L′) − wL′`, then
`w = f(k) − kf′(k)`. -/
theorem equation_9_4 {f fp : ℝ → ℝ} {K L w : ℝ} (hL : 0 < L)
    (hf : HasDerivAt f (fp (K / L)) (K / L))
    (hmax : ∀ L' > 0, L' * f (K / L') - w * L' ≤ L * f (K / L) - w * L) :
    w = f (K / L) - K / L * fp (K / L) :=
  eq_16_14 hL hf hmax

/-! ### The household (§9.2.2) -/

/-- Acemoglu, §9.2.2, MS p. 349: with `u` strictly increasing, both budget constraints
`c₁ + s ≤ w` and `c₂ ≤ Rs` bind at an optimum, and `s ≥ 0` need not be imposed: it follows from
`c₂ ≥ 0`. -/
theorem equation_9_5_binding {u : ℝ → ℝ} {β w R c1 c2 s : ℝ} (hu : StrictMonoOn u (Ici 0))
    (hβ : 0 < β) (hR : 0 < R) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hb1 : c1 + s ≤ w)
    (hb2 : c2 ≤ R * s)
    (hopt : ∀ c1' c2' s', 0 ≤ c1' → 0 ≤ c2' → c1' + s' ≤ w → c2' ≤ R * s' →
      u c1' + β * u c2' ≤ u c1 + β * u c2) :
    0 ≤ s ∧ c1 = w - s ∧ c2 = R * s := by
  have hs : 0 ≤ s := by
    by_contra h
    push Not at h
    nlinarith
  refine ⟨hs, ?_, ?_⟩
  · by_contra h
    have hlt : c1 < w - s := lt_of_le_of_ne (by linarith) h
    have := hopt (w - s) c2 s (by linarith) hc2 (by linarith) hb2
    have := hu (mem_Ici.2 hc1) (mem_Ici.2 (by linarith)) hlt
    linarith
  · by_contra h
    have hlt : c2 < R * s := lt_of_le_of_ne hb2 h
    have := hopt c1 (R * s) s hc1 (by nlinarith) hb1 le_rfl
    have := hu (mem_Ici.2 hc2) (mem_Ici.2 (by nlinarith)) hlt
    nlinarith

/-- Acemoglu, (9.5), MS p. 349: at an interior optimum `s ∈ (0, w)` of
`u(w − s) + βu(Rs)` the Euler equation `u′(c₁) = βRu′(c₂)` holds, `c₁ = w − s`, `c₂ = Rs`
(Miao's `op_euler_necessary`). -/
theorem equation_9_5 {u up : ℝ → ℝ} {β w R s : ℝ} (hs0 : 0 < s) (hsw : s < w)
    (hmax : ∀ s' ∈ Ioo 0 w, u (w - s') + β * u (R * s') ≤ u (w - s) + β * u (R * s))
    (hy : HasDerivAt u (up (w - s)) (w - s)) (ho : HasDerivAt u (up (R * s)) (R * s)) :
    up (w - s) = β * R * up (R * s) := by
  have := op_euler_necessary hs0 hsw hmax hy ho
  rw [this]; ring

/-- Acemoglu, §9.2.2, MS p. 349: the problem is concave, so the Euler equation (9.5) is
sufficient for an optimum (Miao's `op_euler_sufficient`). -/
theorem equation_9_5_sufficient {u up : ℝ → ℝ} {β w R s : ℝ} (hu : ConcaveOn ℝ (Ioi 0) u)
    (hβ : 0 ≤ β) (hR : 0 < R) (hs0 : 0 < s) (hsw : s < w)
    (hy : HasDerivAt u (up (w - s)) (w - s)) (ho : HasDerivAt u (up (R * s)) (R * s))
    (heul : up (w - s) = β * R * up (R * s)) :
    ∀ s' ∈ Ioo 0 w, u (w - s') + β * u (R * s') ≤ u (w - s) + β * u (R * s) :=
  op_euler_sufficient hu hβ hR hs0 hsw hy ho (by rw [heul]; ring)

/-- Acemoglu, (9.6), MS p. 349: the saving function is strictly increasing in the wage: if `s`
solves (9.5) at wage `w` and `s′` at `w′ > w` (same `R`), then `s < s′`, and first-period
consumption also rises (Miao's `op_saving_wage_mono`). -/
theorem equation_9_6 {up : ℝ → ℝ} {β w w' R s s' : ℝ} (hβ : 0 < β) (hR : 0 < R)
    (hanti : StrictAntiOn up (Ioi 0)) (hww : w < w') (hs0 : 0 < s) (hsw : s < w)
    (hs0' : 0 < s') (hsw' : s' < w') (he : up (w - s) = β * R * up (R * s))
    (he' : up (w' - s') = β * R * up (R * s')) : s < s' ∧ w - s < w' - s' :=
  op_saving_wage_mono hβ hR hanti hww hs0 hsw hs0' hsw' (by rw [he]; ring) (by rw [he']; ring)

/-! ### Equilibrium (§9.2.3) -/

/-- Acemoglu, Definition 9.1, MS p. 350: a competitive equilibrium of the baseline OLG economy
with saving function `s(w, R)`: positive capital, factor prices (9.3)–(9.4) at
`k(t) = K(t)/L(t)`, consumptions `c₁(t) = w(t) − s(t)`, `c₂(t + 1) = R(t + 1)s(t)` with
`s(t) = s(w(t), R(t + 1))` ((9.5)–(9.6)), and capital accumulation (9.7)
`K(t + 1) = L(t)s(t)`. -/
def definition_9_1_equilibrium (s : ℝ → ℝ → ℝ) (f fp : ℝ → ℝ) (n L0 : ℝ)
    (K c1 c2 R w : ℕ → ℝ) : Prop :=
  ∀ t, 0 < K t ∧ R t = fp (K t / diamondPop n L0 t) ∧
    w t = f (K t / diamondPop n L0 t) - K t / diamondPop n L0 t * fp (K t / diamondPop n L0 t) ∧
    c1 t = w t - s (w t) (R (t + 1)) ∧ c2 (t + 1) = R (t + 1) * s (w t) (R (t + 1)) ∧
    K (t + 1) = diamondPop n L0 t * s (w t) (R (t + 1))

/-- Acemoglu, (9.8), MS p. 350: the law of motion `k(t + 1) = s(f(k(t)) − k(t)f′(k(t)),
f′(k(t + 1)))/(1 + n)` with positive capital. -/
def IsDiamondPath (s : ℝ → ℝ → ℝ) (f fp : ℝ → ℝ) (n : ℝ) (k : ℕ → ℝ) : Prop :=
  ∀ t, 0 < k t ∧ k (t + 1) = s (f (k t) - k t * fp (k t)) (fp (k (t + 1))) / (1 + n)

/-- The law of motion (9.8) is Miao's Diamond equilibrium with depreciation `δ = 1` and gross
population growth `g_n = 1 + n` (Miao, Exercise 16.6). -/
theorem diamond_path_iff_miao {s : ℝ → ℝ → ℝ} {f fp : ℝ → ℝ} {n : ℝ} {k : ℕ → ℝ} :
    IsDiamondPath s f fp n k ↔ OPIsDiamondEqmDep s f fp (1 + n) 1 k := by
  rw [(ex_16_6_full (s := s) (f := f) (fp := fp) (gn := 1 + n) (k := k)).1]
  rfl

/-- Acemoglu, (9.7)–(9.8), MS p. 350: dividing `K(t + 1) = L(t)s(t)` by
`L(t + 1) = (1 + n)L(t)` and substituting the factor prices, every equilibrium of Definition 9.1
has capital per worker `k = K/L` following the fundamental law of motion (9.8). -/
theorem equation_9_8 {s : ℝ → ℝ → ℝ} {f fp : ℝ → ℝ} {n L0 : ℝ} {K c1 c2 R w : ℕ → ℝ}
    (hn : 0 < 1 + n) (hL0 : 0 < L0) (h : definition_9_1_equilibrium s f fp n L0 K c1 c2 R w) :
    IsDiamondPath s f fp n (fun t => K t / diamondPop n L0 t) := by
  intro t
  obtain ⟨hK, _, hw, _, _, hKs⟩ := h t
  have hR1 := (h (t + 1)).2.1
  have hLpos : ∀ t, 0 < diamondPop n L0 t := fun t => (equation_9_2 n L0 t).2 hn hL0
  refine ⟨div_pos hK (hLpos t), ?_⟩
  have hcm := op_capital_market (K := K) (k := fun t => K t / diamondPop n L0 t)
    (N := diamondPop n L0) (s := fun t => s (w t) (R (t + 1))) (gn := 1 + n) t hKs
    (fun t => by field_simp [(hLpos t).ne']) (equation_9_2 n L0 t).1 (hLpos t).ne'
  simp only at hcm ⊢
  rw [← hw, ← hR1, ← hcm]
  field_simp

/-- Acemoglu, (9.9), MS p. 350: a steady state `k*` of (9.8) is a positive solution of
`k* = s(f(k*) − k*f′(k*), f′(k*))/(1 + n)`; equivalently the constant path is a path. -/
theorem equation_9_9 {s : ℝ → ℝ → ℝ} {f fp : ℝ → ℝ} {n kstar : ℝ} :
    IsDiamondPath s f fp n (fun _ => kstar) ↔
      0 < kstar ∧ kstar = s (f kstar - kstar * fp kstar) (fp kstar) / (1 + n) :=
  ⟨fun h => h 0, fun h _ => h⟩

/-! ### CRRA preferences (§9.2.4) -/

/-- Acemoglu, (9.12), MS p. 351: `ψ = 1 + β^{−1/θ}R^{−(1−θ)/θ}`. -/
noncomputable def diamondPsi (β θ R : ℝ) : ℝ := 1 + β ^ (-1 / θ) * R ^ (-(1 - θ) / θ)

/-- Acemoglu, (9.12), MS p. 351: CRRA saving `s = w/ψ`. -/
noncomputable def diamondSaving (β θ w R : ℝ) : ℝ := w / diamondPsi β θ R

/-- Acemoglu, (9.12), MS p. 351: `ψ > 1`. -/
theorem diamondPsi_gt_one {β θ R : ℝ} (hβ : 0 < β) (hR : 0 < R) : 1 < diamondPsi β θ R := by
  have h1 := Real.rpow_pos_of_pos hβ (-1 / θ)
  have h2 := Real.rpow_pos_of_pos hR (-(1 - θ) / θ)
  unfold diamondPsi; nlinarith

theorem diamondPsi_pos {β θ R : ℝ} (hβ : 0 < β) (hR : 0 < R) : 0 < diamondPsi β θ R :=
  lt_trans one_pos (diamondPsi_gt_one hβ hR)

/-- The CRRA saving is Miao's `opCRRASaving` (exponent `1 − 1/θ = −(1 − θ)/θ`). -/
theorem diamondSaving_eq_miao {β θ w R : ℝ} (hθ : θ ≠ 0) :
    diamondSaving β θ w R = opCRRASaving β θ w R := by
  unfold diamondSaving diamondPsi opCRRASaving
  rw [show -(1 - θ) / θ = 1 - 1 / θ by field_simp; ring]

/-- The CRRA saving is LeanEconomics' saving share times the wage. -/
theorem diamondSaving_eq_saveShare (β θ w R : ℝ) :
    diamondSaving β θ w R = LeanEconomics.saveShare θ β R * w := by
  unfold diamondSaving diamondPsi LeanEconomics.saveShare
  rw [show -(1 - θ) / θ = (θ - 1) / θ by ring, div_eq_inv_mul]

/-- Acemoglu, (9.11)–(9.12), MS p. 351: `s = w/ψ` lies in `(0, w)` and solves
`s^{−θ}βR^{1−θ} = (w − s)^{−θ}`. -/
theorem equation_9_11 {β θ w R : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hw : 0 < w) (hR : 0 < R) :
    0 < diamondSaving β θ w R ∧ diamondSaving β θ w R < w ∧
      diamondSaving β θ w R ^ (-θ) * β * R ^ (1 - θ) = (w - diamondSaving β θ w R) ^ (-θ) := by
  rw [diamondSaving_eq_miao hθ.ne']
  obtain ⟨h0, h1, h2⟩ := ex_16_3_euler hβ hθ hw hR
  refine ⟨h0, h1, ?_⟩
  rw [h2, Real.mul_rpow hR.le h0.le, Real.rpow_sub hR, Real.rpow_one, Real.rpow_neg hR.le]
  field_simp

/-- Acemoglu, (9.11), MS p. 351: `s = w/ψ` is the only solution of (9.11) in `(0, w)` (Miao's
`op_saving_unique`, `u′(c) = c^{−θ}` strictly decreasing). -/
theorem equation_9_11_unique {β θ w R s : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hw : 0 < w)
    (hR : 0 < R) (hs0 : 0 < s) (hsw : s < w)
    (he : s ^ (-θ) * β * R ^ (1 - θ) = (w - s) ^ (-θ)) : s = diamondSaving β θ w R := by
  obtain ⟨h0, h1, h2⟩ := equation_9_11 hβ hθ hw hR
  have hanti : StrictAntiOn (fun c : ℝ => c ^ (-θ)) (Ioi 0) := fun a ha b _ hab =>
    Real.rpow_lt_rpow_of_neg ha hab (by linarith)
  have hconv : ∀ x, 0 < x → x ^ (-θ) * β * R ^ (1 - θ) = β * (R * x) ^ (-θ) * R := by
    intro x hx
    rw [Real.mul_rpow hR.le hx.le, Real.rpow_sub hR, Real.rpow_one, Real.rpow_neg hR.le]
    field_simp
  exact op_saving_unique (up := fun c => c ^ (-θ)) hβ hR hanti hs0 hsw h0 h1
    (by rw [← hconv s hs0, he]) (by rw [← hconv _ h0, h2])

/-- Acemoglu, (9.10)–(9.12), MS pp. 350–351: for `θ ≠ 1`, `s = w/ψ` maximises the CRRA
lifetime utility `(c₁^{1−θ} − 1)/(1 − θ) + β(c₂^{1−θ} − 1)/(1 − θ)` with `c₁ = w − s`,
`c₂ = Rs` over `s ∈ (0, w)` (Miao's `ex_16_3_optimal`; the constants `−1` do not matter). -/
theorem equation_9_12 {β θ w R : ℝ} (hβ : 0 < β) (hθ0 : 0 < θ) (hθ : θ ≠ 1) (hw : 0 < w)
    (hR : 0 < R) : ∀ s ∈ Ioo 0 w,
      ((w - s) ^ (1 - θ) - 1) / (1 - θ) + β * (((R * s) ^ (1 - θ) - 1) / (1 - θ)) ≤
        ((w - diamondSaving β θ w R) ^ (1 - θ) - 1) / (1 - θ) +
          β * (((R * diamondSaving β θ w R) ^ (1 - θ) - 1) / (1 - θ)) := by
  intro s hs
  have h := ex_16_3_optimal hβ hθ0 hθ hw hR s hs
  rw [← diamondSaving_eq_miao hθ0.ne'] at h
  simp only [sub_div]
  linarith

/-- Acemoglu, §9.2.4, MS p. 351: at the CRRA optimum the Euler equation reads
`c₂/c₁ = (βR)^{1/θ}` with `c₁ = w − s`, `c₂ = Rs`. -/
theorem equation_9_10_euler {β θ w R : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hw : 0 < w)
    (hR : 0 < R) :
    R * diamondSaving β θ w R / (w - diamondSaving β θ w R) = (β * R) ^ (1 / θ) := by
  have hψ := diamondPsi_gt_one (θ := θ) hβ hR
  have hB := Real.rpow_pos_of_pos hβ (-1 / θ)
  have hRe := Real.rpow_pos_of_pos hR (-(1 - θ) / θ)
  have hw1 : w - diamondSaving β θ w R = w * (diamondPsi β θ R - 1) / diamondPsi β θ R := by
    unfold diamondSaving; field_simp
  have hψ1 : diamondPsi β θ R - 1 = β ^ (-1 / θ) * R ^ (-(1 - θ) / θ) := by unfold diamondPsi; ring
  have key : R * diamondSaving β θ w R / (w * (diamondPsi β θ R - 1) / diamondPsi β θ R) =
      R / (diamondPsi β θ R - 1) := by
    unfold diamondSaving
    have : diamondPsi β θ R - 1 ≠ 0 := by linarith
    field_simp
  rw [hw1, key, hψ1, eq_comm, eq_div_iff (by positivity), Real.mul_rpow hβ.le hR.le]
  have e1 : β ^ (1 / θ) * β ^ (-1 / θ) = 1 := by
    rw [← Real.rpow_add hβ]; rw [show 1 / θ + -1 / θ = 0 by ring, Real.rpow_zero]
  have e2 : R ^ (1 / θ) * R ^ (-(1 - θ) / θ) = R := by
    rw [← Real.rpow_add hR, show 1 / θ + -(1 - θ) / θ = 1 by field_simp; ring, Real.rpow_one]
  calc β ^ (1 / θ) * R ^ (1 / θ) * (β ^ (-1 / θ) * R ^ (-(1 - θ) / θ))
      = (β ^ (1 / θ) * β ^ (-1 / θ)) * (R ^ (1 / θ) * R ^ (-(1 - θ) / θ)) := by ring
    _ = R := by rw [e1, e2, one_mul]

/-- Acemoglu, MS p. 352: `s_w = ∂s/∂w = 1/ψ ∈ (0, 1)`; `1/ψ` is LeanEconomics' saving share. -/
theorem equation_9_12_sw {β θ w R : ℝ} (hβ : 0 < β) (hR : 0 < R) :
    HasDerivAt (fun w => diamondSaving β θ w R) (1 / diamondPsi β θ R) w ∧
      1 / diamondPsi β θ R = LeanEconomics.saveShare θ β R ∧
      0 < 1 / diamondPsi β θ R ∧ 1 / diamondPsi β θ R < 1 := by
  have hs : 1 / diamondPsi β θ R = LeanEconomics.saveShare θ β R := by
    have := diamondSaving_eq_saveShare β θ 1 R
    unfold diamondSaving at this
    rw [this, mul_one]
  refine ⟨?_, hs, ?_, ?_⟩
  · unfold diamondSaving
    have := (hasDerivAt_id w).div_const (diamondPsi β θ R)
    simpa using this
  · rw [hs]; exact LeanEconomics.saveShare_pos hβ hR
  · rw [hs]; exact LeanEconomics.saveShare_lt_one hβ hR

/-- Acemoglu, MS p. 352: `s_r = ∂s/∂R = ((1 − θ)/θ)(βR)^{−1/θ}s/ψ`. -/
theorem equation_9_12_sr {β θ w R : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hR : 0 < R) :
    HasDerivAt (fun R => diamondSaving β θ w R)
      ((1 - θ) / θ * (β * R) ^ (-1 / θ) * (diamondSaving β θ w R / diamondPsi β θ R)) R := by
  have hψ := diamondPsi_pos (θ := θ) hβ hR
  have hd : HasDerivAt (fun R => diamondPsi β θ R)
      (β ^ (-1 / θ) * (-(1 - θ) / θ * R ^ (-(1 - θ) / θ - 1))) R := by
    unfold diamondPsi
    exact ((Real.hasDerivAt_rpow_const (Or.inl hR.ne')).const_mul _).const_add 1
  have h := (hasDerivAt_const R w).div hd hψ.ne'
  unfold diamondSaving
  convert h using 1
  rw [show -(1 - θ) / θ - 1 = -1 / θ by field_simp; ring, Real.mul_rpow hβ.le hR.le]
  field_simp
  ring

/-- Acemoglu, MS p. 352: `s_r > 0` if `θ < 1`, `s_r < 0` if `θ > 1`, `s_r = 0` if `θ = 1`
(income and substitution effects). -/
theorem equation_9_12_sr_sign {β θ w R : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hw : 0 < w)
    (hR : 0 < R) :
    (θ < 1 → 0 < (1 - θ) / θ * (β * R) ^ (-1 / θ) * (diamondSaving β θ w R / diamondPsi β θ R)) ∧
      (1 < θ → (1 - θ) / θ * (β * R) ^ (-1 / θ) * (diamondSaving β θ w R / diamondPsi β θ R) < 0) ∧
      (θ = 1 →
        (1 - θ) / θ * (β * R) ^ (-1 / θ) * (diamondSaving β θ w R / diamondPsi β θ R) = 0) := by
  have hψ := diamondPsi_pos (θ := θ) hβ hR
  have hb := Real.rpow_pos_of_pos (mul_pos hβ hR) (-1 / θ)
  have hs : 0 < diamondSaving β θ w R / diamondPsi β θ R := by unfold diamondSaving; positivity
  refine ⟨fun h => ?_, fun h => ?_, fun h => by subst h; ring⟩
  · have : 0 < (1 - θ) / θ := div_pos (by linarith) hθ
    positivity
  · have : (1 - θ) / θ < 0 := div_neg_of_neg_of_pos (by linarith) hθ
    have := mul_pos hb hs
    nlinarith

/-- Acemoglu, MS p. 352: saving rises with `R` for `θ < 1`, falls for `θ > 1` and does not
depend on `R` for `θ = 1` (Miao's `ex_16_3_mono_lt`, `ex_16_3_anti_gt`, `ex_16_3_gamma_one`). -/
theorem equation_9_12_mono {β θ w : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hw : 0 < w) :
    (θ < 1 → StrictMonoOn (fun R => diamondSaving β θ w R) (Ioi 0)) ∧
      (1 < θ → StrictAntiOn (fun R => diamondSaving β θ w R) (Ioi 0)) ∧
      (θ = 1 → ∀ R, diamondSaving β θ w R = β * w / (1 + β)) := by
  have he : (fun R => diamondSaving β θ w R) = opCRRASaving β θ w := by
    funext R; exact diamondSaving_eq_miao hθ.ne'
  refine ⟨fun h => he ▸ ex_16_3_mono_lt hβ hθ h hw, fun h => he ▸ ex_16_3_anti_gt hβ h hw,
    fun h R => ?_⟩
  subst h
  rw [diamondSaving_eq_miao one_ne_zero]
  exact (ex_16_3_gamma_one hβ).1

end Acemoglu.OverlappingGenerations

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# CRRA utility and Cobb–Douglas technology: Proposition 9.4 (Acemoglu §9.2.4)

Acemoglu, *Introduction to Modern Economic Growth*, §9.2.4, MS pp. 352–353, and Exercise 9.5
(MS p. 377). Utility `(c^{1−θ} − 1)/(1 − θ)`, technology `f(k) = k^α`, `δ = 1`.

* (9.13)–(9.14): the CRRA law of motion `k(t + 1) = w(t)/((1 + n)ψ(t + 1))` for a general
  technology (`equation_9_14`); (9.17) with `f(k) = k^α` (`equation_9_17`,
  `IsDiamondCRRAPath`).
* (9.15) and (9.16): the steady-state equation in `k*` and in `R* = αk*^{α−1}`
  (`equation_9_15`, `equation_9_16`); both have exactly one positive solution
  (`equation_9_15_unique`, `equation_9_16_unique`).
* (9.17) defines a map: `k′[1 + β^{−1/θ}(αk′^{α−1})^{(θ−1)/θ}] = k′ + Dk′^{(1−α+αθ)/θ}` is
  strictly increasing from 0 to ∞, so for every `k(t) > 0` there is exactly one `k(t + 1) > 0`
  (`equation_9_17_map`), and every `k(0) > 0` starts exactly one equilibrium path
  (`equation_9_17_path`).
* **Proposition 9.4** (`proposition_9_4`, = Exercise 9.5, `exercise_9_5`): a unique steady state
  `k*` solving (9.15), globally stable for `θ ≥ 1`; paths are monotone (`proposition_9_4_monotone`).

Remark (strengthening, not an error): the hypothesis `θ ≥ 1` is not needed. Writing (9.15) as
`k^{1−α} + Dk^{(1−α)/θ} = (1 − α)/(1 + n)` (both exponents positive for every `θ > 0`), the map
of (9.17) is increasing and lies above the diagonal exactly below `k*`, for every `θ > 0`
(`proposition_9_4_all_theta`).
-/

namespace Acemoglu.OverlappingGenerations

open Set Filter Topology Miao.OverlappingGenerations

/-! ### Power sums `k^p + Dk^q` -/

/-- `k^p + Dk^q`. -/
noncomputable def diamondPowSum (p q D k : ℝ) : ℝ := k ^ p + D * k ^ q

theorem diamond_powSum_strictMonoOn {p q D : ℝ} (hp : 0 < p) (hq : 0 < q) (hD : 0 < D) :
    StrictMonoOn (diamondPowSum p q D) (Ici 0) := by
  intro x hx y _ hxy
  have h1 := Real.rpow_lt_rpow hx hxy hp
  have h2 := Real.rpow_lt_rpow hx hxy hq
  unfold diamondPowSum; nlinarith

theorem diamond_powSum_continuous {p q D : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Continuous (diamondPowSum p q D) := by
  unfold diamondPowSum
  exact (Real.continuous_rpow_const hp.le).add
    (continuous_const.mul (Real.continuous_rpow_const hq.le))

theorem diamond_powSum_zero {p q D : ℝ} (hp : 0 < p) (hq : 0 < q) :
    diamondPowSum p q D 0 = 0 := by
  unfold diamondPowSum
  rw [Real.zero_rpow hp.ne', Real.zero_rpow hq.ne']; ring

theorem diamond_powSum_pos {p q D k : ℝ} (hD : 0 < D) (hk : 0 < k) :
    0 < diamondPowSum p q D k := by
  have := Real.rpow_pos_of_pos hk p
  have := Real.rpow_pos_of_pos hk q
  unfold diamondPowSum; positivity

/-- `k^p + Dk^q = y` has exactly one positive solution for every `y > 0`. -/
theorem diamond_powSum_existsUnique {p q D y : ℝ} (hp : 0 < p) (hq : 0 < q) (hD : 0 < D)
    (hy : 0 < y) : ∃! k, 0 < k ∧ diamondPowSum p q D k = y := by
  set K := (y + 1) ^ p⁻¹ with hK
  have hK0 : 0 < K := Real.rpow_pos_of_pos (by linarith) _
  have hKp : K ^ p = y + 1 := Real.rpow_inv_rpow (by linarith) hp.ne'
  have hgK : y ≤ diamondPowSum p q D K := by
    have := Real.rpow_pos_of_pos hK0 q
    unfold diamondPowSum; rw [hKp]; nlinarith
  have hmem : y ∈ Icc (diamondPowSum p q D 0) (diamondPowSum p q D K) :=
    ⟨by rw [diamond_powSum_zero hp hq]; exact hy.le, hgK⟩
  obtain ⟨k, hk, hkv⟩ := intermediate_value_Icc hK0.le
    (diamond_powSum_continuous (D := D) hp hq).continuousOn hmem
  have hk0 : 0 < k := by
    rcases hk.1.lt_or_eq with h | h
    · exact h
    · rw [← h, diamond_powSum_zero hp hq] at hkv; linarith
  refine ⟨k, ⟨hk0, hkv⟩, fun k' ⟨hk', hk'v⟩ => ?_⟩
  exact (diamond_powSum_strictMonoOn hp hq hD).injOn (mem_Ici.2 hk'.le) (mem_Ici.2 hk0.le)
    (hk'v.trans hkv.symm)

/-! ### The Cobb–Douglas form of `kψ` -/

/-- The constant `D = β^{−1/θ}α^{−(1−θ)/θ}`. -/
noncomputable def diamondD (β θ α : ℝ) : ℝ := β ^ (-1 / θ) * α ^ (-(1 - θ) / θ)

theorem diamondD_pos {β θ α : ℝ} (hβ : 0 < β) (hα : 0 < α) : 0 < diamondD β θ α :=
  mul_pos (Real.rpow_pos_of_pos hβ _) (Real.rpow_pos_of_pos hα _)

/-- `(αk^{α−1})^e = α^e k^{(α−1)e}`. -/
theorem diamond_rpow_mpk {α k e : ℝ} (hα : 0 < α) (hk : 0 < k) :
    (α * k ^ (α - 1)) ^ e = α ^ e * k ^ ((α - 1) * e) := by
  rw [Real.mul_rpow hα.le (Real.rpow_pos_of_pos hk _).le, ← Real.rpow_mul hk.le]

/-- `kψ(αk^{α−1}) = k + Dk^{(1−α+αθ)/θ}`. -/
theorem diamond_phi_eq {β θ α k : ℝ} (hθ : 0 < θ) (hα : 0 < α) (hk : 0 < k) :
    k * diamondPsi β θ (α * k ^ (α - 1)) =
      diamondPowSum 1 ((1 - α + α * θ) / θ) (diamondD β θ α) k := by
  unfold diamondPsi diamondPowSum diamondD
  rw [diamond_rpow_mpk hα hk, Real.rpow_one]
  have : k * k ^ ((α - 1) * (-(1 - θ) / θ)) = k ^ ((1 - α + α * θ) / θ) := by
    rw [show (1 - α + α * θ) / θ = 1 + (α - 1) * (-(1 - θ) / θ) by field_simp; ring,
      Real.rpow_add hk, Real.rpow_one]
  rw [← this]; ring

/-- `k^{1−α}ψ(αk^{α−1}) = k^{1−α} + Dk^{(1−α)/θ}`. -/
theorem diamond_h_eq {β θ α k : ℝ} (hθ : 0 < θ) (hα : 0 < α) (hk : 0 < k) :
    k ^ (1 - α) * diamondPsi β θ (α * k ^ (α - 1)) =
      diamondPowSum (1 - α) ((1 - α) / θ) (diamondD β θ α) k := by
  unfold diamondPsi diamondPowSum diamondD
  rw [diamond_rpow_mpk hα hk]
  have : k ^ (1 - α) * k ^ ((α - 1) * (-(1 - θ) / θ)) = k ^ ((1 - α) / θ) := by
    rw [← Real.rpow_add hk]; congr 1; field_simp; ring
  rw [← this]; ring

/-- `k + Dk^{(1−α+αθ)/θ} = k^α(k^{1−α} + Dk^{(1−α)/θ})`. -/
theorem diamond_phi_eq_mul {θ α D k : ℝ} (hθ : 0 < θ) (hk : 0 < k) :
    diamondPowSum 1 ((1 - α + α * θ) / θ) D k =
      k ^ α * diamondPowSum (1 - α) ((1 - α) / θ) D k := by
  unfold diamondPowSum
  have e1 : k ^ α * k ^ (1 - α) = k ^ (1 : ℝ) := by
    rw [← Real.rpow_add hk]; congr 1; ring
  have e2 : k ^ α * k ^ ((1 - α) / θ) = k ^ ((1 - α + α * θ) / θ) := by
    rw [← Real.rpow_add hk]; congr 1; field_simp; ring
  rw [mul_add, e1, ← e2]; ring

theorem diamond_q1_pos {θ α : ℝ} (hθ : 0 < θ) (hα0 : 0 < α) (hα1 : α < 1) :
    0 < (1 - α + α * θ) / θ := by
  have : 0 < α * θ := mul_pos hα0 hθ
  exact div_pos (by linarith) hθ

theorem diamond_q2_pos {θ α : ℝ} (hθ : 0 < θ) (hα1 : α < 1) : 0 < (1 - α) / θ :=
  div_pos (by linarith) hθ

/-! ### The laws of motion -/

/-- Acemoglu, (9.13)–(9.14), MS p. 352: with CRRA saving the law of motion (9.8) is
`k(t + 1) = (f(k(t)) − k(t)f′(k(t)))/((1 + n)[1 + β^{−1/θ}f′(k(t + 1))^{−(1−θ)/θ}])`. -/
theorem equation_9_14 {β θ n : ℝ} {f fp : ℝ → ℝ} {k : ℕ → ℝ} :
    IsDiamondPath (diamondSaving β θ) f fp n k ↔
      ∀ t, 0 < k t ∧ k (t + 1) = (f (k t) - k t * fp (k t)) /
        ((1 + n) * (1 + β ^ (-1 / θ) * fp (k (t + 1)) ^ (-(1 - θ) / θ))) := by
  refine forall_congr' fun t => and_congr_right fun _ => ?_
  unfold diamondSaving diamondPsi
  rw [div_div, mul_comm (1 + n)]

/-- Acemoglu, (9.17), MS p. 352: the equilibrium law of motion with CRRA utility and
`f(k) = k^α`, written with the bracket `ψ(αk(t + 1)^{α−1})`. -/
def IsDiamondCRRAPath (β θ α n : ℝ) (k : ℕ → ℝ) : Prop :=
  ∀ t, 0 < k t ∧
    k (t + 1) = (1 - α) * k t ^ α / ((1 + n) * diamondPsi β θ (α * k (t + 1) ^ (α - 1)))

/-- Acemoglu, (9.17), MS p. 352: with `f(k) = k^α` (Miao's `opCD 1 α`, `f′ = αk^{α−1}`) the
law (9.14) is (9.17). -/
theorem equation_9_17 {β θ α n : ℝ} {k : ℕ → ℝ} :
    IsDiamondPath (diamondSaving β θ) (opCD 1 α) (opCDfp 1 α) n k ↔
      IsDiamondCRRAPath β θ α n k := by
  refine forall_congr' fun t => ⟨fun ⟨h1, h2⟩ => ⟨h1, ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, ?_⟩⟩
  · have hw := op_cd_wage (A := 1) (α := α) h1
    unfold opWage at hw
    rw [hw] at h2
    refine h2.trans ?_
    unfold diamondSaving opCDfp
    simp only [one_mul, mul_one]
    rw [div_div, mul_comm (diamondPsi _ _ _)]
  · have hw := op_cd_wage (A := 1) (α := α) h1
    unfold opWage at hw
    rw [hw]
    refine h2.trans ?_
    unfold diamondSaving opCDfp
    simp only [one_mul, mul_one]
    rw [div_div, mul_comm (diamondPsi _ _ _)]

/-- The relation (9.17) between positive `k(t)` and `k(t + 1)` is
`k′ + Dk′^{(1−α+αθ)/θ} = ((1 − α)/(1 + n))k^α`. -/
theorem diamond_law_iff {β θ α n k k' : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hα : 0 < α)
    (hn : 0 < 1 + n) (hk' : 0 < k') :
    k' = (1 - α) * k ^ α / ((1 + n) * diamondPsi β θ (α * k' ^ (α - 1))) ↔
      diamondPowSum 1 ((1 - α + α * θ) / θ) (diamondD β θ α) k' = (1 - α) / (1 + n) * k ^ α := by
  have hψ := diamondPsi_pos (θ := θ) hβ (mul_pos hα (Real.rpow_pos_of_pos hk' (α - 1)))
  rw [← diamond_phi_eq hθ hα hk', eq_div_iff (by positivity)]
  constructor <;> intro h
  · field_simp; linarith
  · field_simp at h; linarith

/-! ### Steady state: (9.15)–(9.16) -/

/-- Acemoglu, (9.15), MS p. 352: a positive `k*` is a steady state of (9.17) iff
`(1 + n)[1 + β^{−1/θ}(αk*^{α−1})^{(θ−1)/θ}] = (1 − α)k*^{α−1}`, iff
`k*^{1−α} + Dk*^{(1−α)/θ} = (1 − α)/(1 + n)`. -/
theorem equation_9_15 {β θ α n k : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hα : 0 < α)
    (hn : 0 < 1 + n) (hk : 0 < k) :
    (k = (1 - α) * k ^ α / ((1 + n) * diamondPsi β θ (α * k ^ (α - 1))) ↔
      (1 + n) * diamondPsi β θ (α * k ^ (α - 1)) = (1 - α) * k ^ (α - 1)) ∧
    ((1 + n) * diamondPsi β θ (α * k ^ (α - 1)) = (1 - α) * k ^ (α - 1) ↔
      diamondPowSum (1 - α) ((1 - α) / θ) (diamondD β θ α) k = (1 - α) / (1 + n)) := by
  have hψ := diamondPsi_pos (θ := θ) hβ (mul_pos hα (Real.rpow_pos_of_pos hk (α - 1)))
  have hk1 : k ^ α = k * k ^ (α - 1) := op_rpow_eq_mul hk
  have hka := Real.rpow_pos_of_pos hk (α - 1)
  have hinv : k ^ (1 - α) * k ^ (α - 1) = 1 := by
    rw [← Real.rpow_add hk, show 1 - α + (α - 1) = 0 by ring, Real.rpow_zero]
  have hkb := Real.rpow_pos_of_pos hk (1 - α)
  refine ⟨?_, ?_⟩
  · rw [eq_div_iff (by positivity), hk1]
    constructor <;> intro h
    · have : k * ((1 + n) * diamondPsi β θ (α * k ^ (α - 1)) - (1 - α) * k ^ (α - 1)) = 0 := by
        linarith
      have := (mul_eq_zero.1 this).resolve_left hk.ne'
      linarith
    · rw [h]; ring
  · rw [← diamond_h_eq hθ hα hk, eq_div_iff hn.ne']
    constructor <;> intro h
    · calc k ^ (1 - α) * diamondPsi β θ (α * k ^ (α - 1)) * (1 + n)
          = k ^ (1 - α) * ((1 + n) * diamondPsi β θ (α * k ^ (α - 1))) := by ring
        _ = 1 - α := by rw [h, ← mul_assoc, mul_comm (k ^ (1 - α)), mul_assoc, hinv, mul_one]
    · have : k ^ (1 - α) * ((1 + n) * diamondPsi β θ (α * k ^ (α - 1)) -
          (1 - α) * k ^ (α - 1)) = 0 := by
        have e : k ^ (1 - α) * ((1 - α) * k ^ (α - 1)) = 1 - α := by
          rw [mul_comm (1 - α), ← mul_assoc, hinv, one_mul]
        nlinarith
      have := (mul_eq_zero.1 this).resolve_left hkb.ne'
      linarith

/-- Acemoglu, (9.15), MS p. 352: there is exactly one positive solution `k*`. -/
theorem equation_9_15_unique {β θ α n : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hα0 : 0 < α)
    (hα1 : α < 1) (hn : 0 < 1 + n) :
    ∃! k, 0 < k ∧ (1 + n) * diamondPsi β θ (α * k ^ (α - 1)) = (1 - α) * k ^ (α - 1) := by
  obtain ⟨k, ⟨hk, hkv⟩, huniq⟩ := diamond_powSum_existsUnique (D := diamondD β θ α)
    (by linarith : (0 : ℝ) < 1 - α) (diamond_q2_pos hθ hα1) (diamondD_pos hβ hα0)
    (div_pos (by linarith : (0 : ℝ) < 1 - α) hn)
  refine ⟨k, ⟨hk, ((equation_9_15 hβ hθ hα0 hn hk).2).2 hkv⟩, fun k' ⟨hk', hk'v⟩ =>
    huniq k' ⟨hk', ((equation_9_15 hβ hθ hα0 hn hk').2).1 hk'v⟩⟩

/-- Acemoglu, (9.16), MS p. 352: in terms of `R* = αk*^{α−1}`, (9.15) reads
`(1 + n)[1 + β^{−1/θ}R*^{(θ−1)/θ}] = ((1 − α)/α)R*`. -/
theorem equation_9_16 {β θ α n k : ℝ} (hα : 0 < α) :
    (1 + n) * diamondPsi β θ (α * k ^ (α - 1)) = (1 - α) * k ^ (α - 1) ↔
      (1 + n) * diamondPsi β θ (α * k ^ (α - 1)) = (1 - α) / α * (α * k ^ (α - 1)) := by
  rw [show (1 - α) / α * (α * k ^ (α - 1)) = (1 - α) * k ^ (α - 1) by field_simp]

/-- `(1 + n)ψ(R) = ((1 − α)/α)R` iff, with `x = 1/R`, `x + β^{−1/θ}x^{1/θ} = (1 − α)/(α(1 + n))`. -/
theorem diamond_R_iff {β θ α n R : ℝ} (hθ : 0 < θ) (hα : 0 < α) (hn : 0 < 1 + n)
    (hR : 0 < R) :
    (1 + n) * diamondPsi β θ R = (1 - α) / α * R ↔
      diamondPowSum 1 (1 / θ) (β ^ (-1 / θ)) R⁻¹ = (1 - α) / (α * (1 + n)) := by
  have e : R⁻¹ ^ (1 / θ) * R = R ^ (-(1 - θ) / θ) := by
    rw [Real.inv_rpow hR.le, ← Real.rpow_neg hR.le]
    nth_rewrite 2 [← Real.rpow_one R]
    rw [← Real.rpow_add hR]; congr 1; field_simp; ring
  have hR1 : R⁻¹ ^ (1 : ℝ) * R = 1 := by rw [Real.rpow_one, inv_mul_cancel₀ hR.ne']
  set P := R⁻¹ ^ (1 : ℝ) + β ^ (-1 / θ) * R⁻¹ ^ (1 / θ) with hP
  have h2 : P * R = diamondPsi β θ R := by
    rw [hP, add_mul, hR1, mul_assoc, e]; rfl
  unfold diamondPowSum
  rw [← hP, ← h2]
  constructor <;> intro h
  · have h1 : (1 + n) * P = (1 - α) / α :=
      mul_right_cancel₀ hR.ne' (by rw [mul_assoc]; exact h)
    rw [← div_div, eq_div_iff hn.ne', mul_comm]; exact h1
  · rw [h]; field_simp

/-- Acemoglu, (9.16), MS p. 352: "(9.16) always has a unique solution": exactly one `R* > 0`. -/
theorem equation_9_16_unique {β θ α n : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hα0 : 0 < α)
    (hα1 : α < 1) (hn : 0 < 1 + n) :
    ∃! R, 0 < R ∧ (1 + n) * diamondPsi β θ R = (1 - α) / α * R := by
  obtain ⟨x, ⟨hx, hxv⟩, huniq⟩ := diamond_powSum_existsUnique (p := 1) (q := 1 / θ)
    (D := β ^ (-1 / θ)) one_pos (div_pos one_pos hθ) (Real.rpow_pos_of_pos hβ _)
    (div_pos (by linarith : (0 : ℝ) < 1 - α) (mul_pos hα0 hn))
  refine ⟨x⁻¹, ⟨inv_pos.2 hx, (diamond_R_iff hθ hα0 hn (inv_pos.2 hx)).2 (by rwa [inv_inv])⟩,
    fun R ⟨hR, hRv⟩ => ?_⟩
  have := huniq R⁻¹ ⟨inv_pos.2 hR, (diamond_R_iff hθ hα0 hn hR).1 hRv⟩
  rw [← this, inv_inv]

/-! ### The map `k(t) ↦ k(t + 1)` -/

/-- Acemoglu, (9.17), MS p. 352: the left side `k′ψ(αk′^{α−1})` is strictly increasing in `k′`
(for every `θ > 0`), so (9.17) determines exactly one `k(t + 1) > 0` for each `k(t) > 0`. -/
theorem equation_9_17_map {β θ α n k : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hα0 : 0 < α)
    (hα1 : α < 1) (hn : 0 < 1 + n) (hk : 0 < k) :
    StrictMonoOn (fun k' => k' * diamondPsi β θ (α * k' ^ (α - 1))) (Ioi 0) ∧
      ∃! k', 0 < k' ∧ k' = (1 - α) * k ^ α / ((1 + n) * diamondPsi β θ (α * k' ^ (α - 1))) := by
  have hq1 := diamond_q1_pos hθ hα0 hα1
  have hD := diamondD_pos hβ hα0 (θ := θ)
  refine ⟨fun x hx y hy hxy => ?_, ?_⟩
  · simp only
    rw [diamond_phi_eq hθ hα0 hx, diamond_phi_eq hθ hα0 hy]
    exact diamond_powSum_strictMonoOn one_pos hq1 hD (mem_Ici.2 (le_of_lt hx))
      (mem_Ici.2 (le_of_lt hy)) hxy
  · have hy : 0 < (1 - α) / (1 + n) * k ^ α :=
      mul_pos (div_pos (by linarith) hn) (Real.rpow_pos_of_pos hk _)
    obtain ⟨k', ⟨hk', hv⟩, hu⟩ := diamond_powSum_existsUnique one_pos hq1 hD hy
    exact ⟨k', ⟨hk', (diamond_law_iff hβ hθ hα0 hn hk').2 hv⟩, fun z ⟨hz, hzv⟩ =>
      hu z ⟨hz, (diamond_law_iff hβ hθ hα0 hn hz).1 hzv⟩⟩

/-- Acemoglu, (9.17): every `k(0) > 0` starts exactly one equilibrium path. -/
theorem equation_9_17_path {β θ α n k0 : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hα0 : 0 < α)
    (hα1 : α < 1) (hn : 0 < 1 + n) (hk0 : 0 < k0) :
    ∃ k : ℕ → ℝ, k 0 = k0 ∧ IsDiamondCRRAPath β θ α n k ∧
      ∀ k' : ℕ → ℝ, k' 0 = k0 → IsDiamondCRRAPath β θ α n k' → k' = k := by
  have hex : ∀ x : ℝ, 0 < x → ∃ y, 0 < y ∧
      y = (1 - α) * x ^ α / ((1 + n) * diamondPsi β θ (α * y ^ (α - 1))) :=
    fun x hx => ((equation_9_17_map hβ hθ hα0 hα1 hn hx).2).exists
  classical
  set G : ℝ → ℝ := fun x => if hx : 0 < x then Classical.choose (hex x hx) else 1 with hG
  have hGspec : ∀ x, 0 < x → 0 < G x ∧
      G x = (1 - α) * x ^ α / ((1 + n) * diamondPsi β θ (α * G x ^ (α - 1))) := by
    intro x hx
    simp only [hG, dite_eq_left hx]
    exact Classical.choose_spec (hex x hx)
  set k : ℕ → ℝ := fun t => G^[t] k0 with hk
  have hks : ∀ t, k (t + 1) = G (k t) := fun t => by
    simp only [hk]; rw [Function.iterate_succ_apply']
  have hpos : ∀ t, 0 < k t := by
    intro t
    induction t with
    | zero => exact hk0
    | succ t ih => rw [hks]; exact (hGspec _ ih).1
  have hpath : IsDiamondCRRAPath β θ α n k := fun t =>
    ⟨hpos t, by rw [hks]; exact (hGspec _ (hpos t)).2⟩
  refine ⟨k, rfl, hpath, fun k' hk'0 hk' => ?_⟩
  funext t
  induction t with
  | zero => rw [hk'0]; rfl
  | succ t ih =>
    have hu := ((equation_9_17_map hβ hθ hα0 hα1 hn (hpos t)).2).unique
      (y₁ := k' (t + 1)) (y₂ := k (t + 1)) ⟨(hk' (t + 1)).1, by rw [← ih]; exact (hk' t).2⟩
      ⟨hpos (t + 1), (hpath t).2⟩
    exact hu

/-! ### Proposition 9.4 -/

/-- One step of (9.17) relative to the steady state: below `k*` capital rises but stays below,
above `k*` it falls but stays above, at `k*` it stays. -/
theorem diamond_step {β θ α n kstar k k' : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hα0 : 0 < α)
    (hα1 : α < 1) (hn : 0 < 1 + n) (hks : 0 < kstar)
    (hstar : (1 + n) * diamondPsi β θ (α * kstar ^ (α - 1)) = (1 - α) * kstar ^ (α - 1))
    (hk : 0 < k) (hk' : 0 < k')
    (hlaw : k' = (1 - α) * k ^ α / ((1 + n) * diamondPsi β θ (α * k' ^ (α - 1)))) :
    (k < kstar → k < k' ∧ k' < kstar) ∧ (kstar < k → k' < k ∧ kstar < k') ∧
      (k = kstar → k' = kstar) := by
  set c := (1 - α) / (1 + n) with hc
  set D := diamondD β θ α
  have hq1 := diamond_q1_pos hθ hα0 hα1
  have hq2 := diamond_q2_pos hθ hα1
  have hD : 0 < D := diamondD_pos hβ hα0
  have hP := diamond_powSum_strictMonoOn (D := D) one_pos hq1 hD
  have hH := diamond_powSum_strictMonoOn (D := D) (by linarith : (0 : ℝ) < 1 - α) hq2 hD
  have hlaw' := (diamond_law_iff hβ hθ hα0 hn hk').1 hlaw
  have hHs : diamondPowSum (1 - α) ((1 - α) / θ) D kstar = c :=
    ((equation_9_15 hβ hθ hα0 hn hks).2).1 hstar
  have hPs : diamondPowSum 1 ((1 - α + α * θ) / θ) D kstar = c * kstar ^ α := by
    rw [diamond_phi_eq_mul hθ hks, hHs, mul_comm]
  have hPk : diamondPowSum 1 ((1 - α + α * θ) / θ) D k =
      k ^ α * diamondPowSum (1 - α) ((1 - α) / θ) D k := diamond_phi_eq_mul hθ hk
  have hc0 : 0 < c := div_pos (by linarith) hn
  have hka := Real.rpow_pos_of_pos hk α
  have mem : ∀ {x : ℝ}, 0 < x → x ∈ Ici (0 : ℝ) := fun hx => mem_Ici.2 hx.le
  refine ⟨fun hlt => ⟨?_, ?_⟩, fun hgt => ⟨?_, ?_⟩, fun heq => ?_⟩
  · have h1 : diamondPowSum (1 - α) ((1 - α) / θ) D k < c := by
      rw [← hHs]; exact hH (mem hk) (mem hks) hlt
    have : diamondPowSum 1 ((1 - α + α * θ) / θ) D k <
        diamondPowSum 1 ((1 - α + α * θ) / θ) D k' := by
      rw [hPk, hlaw']; nlinarith
    exact (hP.lt_iff_lt (mem hk) (mem hk')).1 this
  · have : diamondPowSum 1 ((1 - α + α * θ) / θ) D k' <
        diamondPowSum 1 ((1 - α + α * θ) / θ) D kstar := by
      rw [hlaw', hPs]
      exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hk.le hlt hα0) hc0
    exact (hP.lt_iff_lt (mem hk') (mem hks)).1 this
  · have h1 : c < diamondPowSum (1 - α) ((1 - α) / θ) D k := by
      rw [← hHs]; exact hH (mem hks) (mem hk) hgt
    have : diamondPowSum 1 ((1 - α + α * θ) / θ) D k' <
        diamondPowSum 1 ((1 - α + α * θ) / θ) D k := by
      rw [hPk, hlaw']; nlinarith
    exact (hP.lt_iff_lt (mem hk') (mem hk)).1 this
  · have : diamondPowSum 1 ((1 - α + α * θ) / θ) D kstar <
        diamondPowSum 1 ((1 - α + α * θ) / θ) D k' := by
      rw [hlaw', hPs]
      exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hks.le hgt hα0) hc0
    exact (hP.lt_iff_lt (mem hks) (mem hk')).1 this
  · subst heq
    exact hP.injOn (mem hk') (mem hk) (hlaw'.trans hPs.symm)

/-- A positive limit of a path of (9.17) is a steady state. -/
theorem diamond_limit_steady {β θ α n L : ℝ} {k : ℕ → ℝ} (hβ : 0 < β) (hθ : 0 < θ)
    (hα0 : 0 < α) (hα1 : α < 1) (hn : 0 < 1 + n) (hpath : IsDiamondCRRAPath β θ α n k)
    (hL : 0 < L) (hlim : Tendsto k atTop (𝓝 L)) :
    (1 + n) * diamondPsi β θ (α * L ^ (α - 1)) = (1 - α) * L ^ (α - 1) := by
  set D := diamondD β θ α
  have hq1 := diamond_q1_pos hθ hα0 hα1
  have hcontP := diamond_powSum_continuous (D := D) one_pos hq1
  have h1 : Tendsto (fun t => diamondPowSum 1 ((1 - α + α * θ) / θ) D (k (t + 1))) atTop
      (𝓝 (diamondPowSum 1 ((1 - α + α * θ) / θ) D L)) :=
    (hcontP.tendsto L).comp (hlim.comp (tendsto_add_atTop_nat 1))
  have h2 : Tendsto (fun t => (1 - α) / (1 + n) * k t ^ α) atTop
      (𝓝 ((1 - α) / (1 + n) * L ^ α)) :=
    ((Real.continuousAt_rpow_const L α (Or.inl hL.ne')).tendsto.comp hlim).const_mul _
  have heq : (fun t => diamondPowSum 1 ((1 - α + α * θ) / θ) D (k (t + 1))) =
      fun t => (1 - α) / (1 + n) * k t ^ α := by
    funext t
    exact (diamond_law_iff hβ hθ hα0 hn (hpath (t + 1)).1).1 (hpath t).2
  rw [heq] at h1
  have hP := tendsto_nhds_unique h1 h2
  rw [diamond_phi_eq_mul hθ hL] at hP
  have hka := Real.rpow_pos_of_pos hL α
  have hH : diamondPowSum (1 - α) ((1 - α) / θ) D L = (1 - α) / (1 + n) := by
    have := mul_left_cancel₀ hka.ne' (hP.trans (mul_comm _ _))
    exact this
  exact ((equation_9_15 hβ hθ hα0 hn hL).2).2 hH

/-- Acemoglu, Proposition 9.4 (monotone form), MS p. 353 and Figure 9.2: for every `θ > 0`
paths of (9.17) are monotone: from `k(0) < k*` capital rises strictly and stays below `k*`,
from `k(0) > k*` it falls strictly and stays above, from `k*` it stays at `k*`. -/
theorem proposition_9_4_monotone {β θ α n kstar : ℝ} {k : ℕ → ℝ} (hβ : 0 < β) (hθ : 0 < θ)
    (hα0 : 0 < α) (hα1 : α < 1) (hn : 0 < 1 + n) (hks : 0 < kstar)
    (hstar : (1 + n) * diamondPsi β θ (α * kstar ^ (α - 1)) = (1 - α) * kstar ^ (α - 1))
    (hpath : IsDiamondCRRAPath β θ α n k) :
    (k 0 < kstar → StrictMono k ∧ ∀ t, k t < kstar) ∧
      (kstar < k 0 → StrictAnti k ∧ ∀ t, kstar < k t) ∧ (k 0 = kstar → ∀ t, k t = kstar) := by
  have step := fun t => diamond_step hβ hθ hα0 hα1 hn hks hstar (hpath t).1 (hpath (t + 1)).1
    (hpath t).2
  refine ⟨fun h0 => ?_, fun h0 => ?_, fun h0 => ?_⟩
  · have hb : ∀ t, k t < kstar := by
      intro t
      induction t with
      | zero => exact h0
      | succ t ih => exact ((step t).1 ih).2
    exact ⟨strictMono_nat_of_lt_succ fun t => ((step t).1 (hb t)).1, hb⟩
  · have hb : ∀ t, kstar < k t := by
      intro t
      induction t with
      | zero => exact h0
      | succ t ih => exact ((step t).2.1 ih).2
    exact ⟨strictAnti_nat_of_succ_lt fun t => ((step t).2.1 (hb t)).1, hb⟩
  · intro t
    induction t with
    | zero => exact h0
    | succ t ih => exact (step t).2.2 ih

/-- Acemoglu, Proposition 9.4, strengthened: for every `θ > 0` (not only `θ ≥ 1`) there is a
unique steady state `k* > 0` solving (9.15), and every equilibrium path (9.17) from
`k(0) > 0` converges to it. -/
theorem proposition_9_4_all_theta {β θ α n : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hα0 : 0 < α)
    (hα1 : α < 1) (hn : 0 < 1 + n) :
    ∃ kstar, 0 < kstar ∧
      (1 + n) * diamondPsi β θ (α * kstar ^ (α - 1)) = (1 - α) * kstar ^ (α - 1) ∧
      (∀ k, 0 < k → (1 + n) * diamondPsi β θ (α * k ^ (α - 1)) = (1 - α) * k ^ (α - 1) →
        k = kstar) ∧
      ∀ k : ℕ → ℝ, IsDiamondCRRAPath β θ α n k → Tendsto k atTop (𝓝 kstar) := by
  obtain ⟨kstar, ⟨hks, hstar⟩, huniq⟩ := equation_9_15_unique hβ hθ hα0 hα1 hn
  refine ⟨kstar, hks, hstar, fun k hk hkv => huniq k ⟨hk, hkv⟩, fun k hpath => ?_⟩
  obtain ⟨hlow, hhigh, heq⟩ := proposition_9_4_monotone hβ hθ hα0 hα1 hn hks hstar hpath
  have hlimit : ∀ L, 0 < L → Tendsto k atTop (𝓝 L) → L = kstar := fun L hL hlim =>
    huniq L ⟨hL, diamond_limit_steady hβ hθ hα0 hα1 hn hpath hL hlim⟩
  rcases lt_trichotomy (k 0) kstar with h | h | h
  · obtain ⟨hmono, hb⟩ := hlow h
    have hbdd : BddAbove (range k) := ⟨kstar, by rintro _ ⟨t, rfl⟩; exact (hb t).le⟩
    have hlim := tendsto_atTop_ciSup hmono.monotone hbdd
    have hL : 0 < ⨆ t, k t := lt_of_lt_of_le (hpath 0).1 (le_ciSup hbdd 0)
    rwa [hlimit _ hL hlim] at hlim
  · have : k = fun _ => kstar := funext (heq h)
    rw [this]; exact tendsto_const_nhds
  · obtain ⟨hanti, hb⟩ := hhigh h
    have hbdd : BddBelow (range k) := ⟨kstar, by rintro _ ⟨t, rfl⟩; exact (hb t).le⟩
    have hlim := tendsto_atTop_ciInf hanti.antitone hbdd
    have hL : 0 < ⨅ t, k t := lt_of_lt_of_le hks (le_ciInf fun t => (hb t).le)
    rwa [hlimit _ hL hlim] at hlim

/-- Acemoglu, Proposition 9.4, MS p. 353: with two-period lives, Cobb–Douglas technology and
CRRA preferences there is a unique steady state `k*` given by (9.15), and for `θ ≥ 1` it is
globally stable: every equilibrium path from `k(0) > 0` converges to `k*`. -/
theorem proposition_9_4 {β θ α n : ℝ} (hβ : 0 < β) (hθ : 1 ≤ θ) (hα0 : 0 < α) (hα1 : α < 1)
    (hn : 0 < 1 + n) :
    ∃ kstar, 0 < kstar ∧
      (1 + n) * diamondPsi β θ (α * kstar ^ (α - 1)) = (1 - α) * kstar ^ (α - 1) ∧
      (∀ k, 0 < k → (1 + n) * diamondPsi β θ (α * k ^ (α - 1)) = (1 - α) * k ^ (α - 1) →
        k = kstar) ∧
      ∀ k : ℕ → ℝ, IsDiamondCRRAPath β θ α n k → Tendsto k atTop (𝓝 kstar) :=
  proposition_9_4_all_theta hβ (by linarith) hα0 hα1 hn

/-- Acemoglu, Exercise 9.5, MS p. 377: prove Proposition 9.4 (`proposition_9_4`). -/
theorem exercise_9_5 {β θ α n : ℝ} (hβ : 0 < β) (hθ : 1 ≤ θ) (hα0 : 0 < α) (hα1 : α < 1)
    (hn : 0 < 1 + n) :
    ∃ kstar, 0 < kstar ∧
      (1 + n) * diamondPsi β θ (α * kstar ^ (α - 1)) = (1 - α) * kstar ^ (α - 1) ∧
      (∀ k, 0 < k → (1 + n) * diamondPsi β θ (α * k ^ (α - 1)) = (1 - α) * k ^ (α - 1) →
        k = kstar) ∧
      ∀ k : ℕ → ℝ, IsDiamondCRRAPath β θ α n k → Tendsto k atTop (𝓝 kstar) :=
  proposition_9_4 hβ hθ hα0 hα1 hn

end Acemoglu.OverlappingGenerations

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# The canonical overlapping generations model (Acemoglu §9.3)

Acemoglu, *Introduction to Modern Economic Growth*, §9.3, MS pp. 353–355, and Exercise 9.6
(MS pp. 377–378). Log utility `log c₁ + β log c₂`, `f(k) = k^α`, `δ = 1`.

* (9.18)–(9.19): saving `s = βw/(1 + β)`, optimal at every `R` (`equation_9_19`, from Miao's
  `op_log_saving`); it is the CRRA saving at `θ = 1` (`equation_9_19_crra`).
* The law `k(t + 1) = β(1 − α)k(t)^α/((1 + n)(1 + β))` (`diamond_canonical_law`), the steady state
  (9.20) (`equation_9_20`) and **Proposition 9.5** (`proposition_9_5`): unique steady state,
  `k(t) ↑ k*` from below and `k(t) ↓ k*` from above, by the discrete Solow–Swan dynamics of
  `DiscreteTime.SolowSwanDynamics` (the canonical model is the discrete Solow model with
  saving `β(1 − α)/(1 + β)`, `δ = 1`, `γ = 1 + n`: `diamond_canonical_isSolowPath`).
* Non-vacuity: canonical paths exist from every `k(0) > 0` (`diamond_canonical_path_exists`) and
  the canonical steady state is an equilibrium of Definition 9.1 (`definition_9_1_nonvacuous`).
* **Exercise 9.6** (Hicks-neutral `A(t)`, `A(t + 1) = (1 + g)A(t)`): with
  `k̂ = K/(A^{1/(1−α)}L)` the law is `k̂(t + 1) = ck̂(t)^α`,
  `c = β(1 − α)/((1 + β)(1 + n)(1 + g)^{1/(1−α)})` (`exercise_9_6_law`); the steady state is
  globally stable (`exercise_9_6_stable`); along it `K/L` grows by the factor
  `(1 + g)^{1/(1−α)}` (`exercise_9_6_bgp`); `k̂*` falls with `g` (`exercise_9_6_g`) and rises
  with `β` (`exercise_9_6_beta`); equilibria exist (`exercise_9_6_nonvacuous`).

Departure: in Exercise 9.6 the technology is Hicks-neutral, so `K/(AL)` is not stationary
(its law depends on `A(t)`); the stationary variable is `K/(A^{1/(1−α)}L)`.
-/

namespace Acemoglu.OverlappingGenerations

open Set Filter Topology Miao.OverlappingGenerations

/-- Acemoglu, (9.18)–(9.19), MS p. 353: with `U = log c₁ + β log c₂`, `c₁ = w − s`, `c₂ = Rs`,
the saving `s = βw/(1 + β)` (Miao's `opLogSaving` with no old-age income) gives
`c₁ = w/(1 + β)`, `c₂ = βRw/(1 + β)` (so `c₂/c₁ = βR`) and maximises lifetime utility over
every `s` with positive consumptions, for every `R > 0`. -/
theorem equation_9_19 {β w R : ℝ} (hβ : 0 < β) (hw : 0 < w) (hR : 0 < R) :
    opLogSaving β w 0 R = β * w / (1 + β) ∧ w - β * w / (1 + β) = w / (1 + β) ∧
      R * (β * w / (1 + β)) = β * R * (w / (1 + β)) ∧
      ∀ s, 0 < w - s → 0 < R * s →
        Real.log (w - s) + β * Real.log (R * s) ≤
          Real.log (w - β * w / (1 + β)) + β * Real.log (R * (β * w / (1 + β))) := by
  have he : opLogSaving β w 0 R = β * w / (1 + β) := by unfold opLogSaving; ring
  have h := op_log_saving (y1 := w) (y2 := 0) hβ hR (by simpa using hw)
  rw [he] at h
  refine ⟨he, by field_simp; ring, by ring, fun s h1 h2 => ?_⟩
  have := h.2.2 s h1 (by simpa using h2)
  simpa using this

/-- The canonical saving is the CRRA saving (9.12) at `θ = 1`. -/
theorem equation_9_19_crra (β w R : ℝ) (hβ : 0 < β) :
    diamondSaving β 1 w R = β * w / (1 + β) := by
  rw [diamondSaving_eq_miao one_ne_zero]; exact (ex_16_3_gamma_one hβ).1

/-- Acemoglu, MS p. 354: the canonical law of motion
`k(t + 1) = β(1 − α)k(t)^α/((1 + n)(1 + β))` (Miao's `ex_16_6_log`). -/
theorem diamond_canonical_law {β α n : ℝ} {k : ℕ → ℝ} :
    IsDiamondPath (fun w _ => β * w / (1 + β)) (opCD 1 α) (opCDfp 1 α) n k ↔
      ∀ t, 0 < k t ∧ k (t + 1) = β * (1 - α) / ((1 + n) * (1 + β)) * k t ^ α := by
  have he : (fun w (_ : ℝ) => β * w / (1 + β)) = fun w R => opLogSaving β w 0 R := by
    funext w R; unfold opLogSaving; ring
  rw [he, diamond_path_iff_miao, ex_16_6_log]
  refine forall_congr' fun t => and_congr_right fun _ => ?_
  rw [mul_comm (1 + n)]

/-- Acemoglu, (9.20), MS p. 354: the unique positive steady state of the canonical model is
`k* = [β(1 − α)/((1 + n)(1 + β))]^{1/(1−α)}` (Miao's `op_cd_steady_iff`). -/
theorem equation_9_20 {β α n k : ℝ} (hβ : 0 < β) (hα1 : α < 1) (hn : 0 < 1 + n) (hk : 0 < k) :
    k = β * (1 - α) / ((1 + n) * (1 + β)) * k ^ α ↔
      k = (β * (1 - α) / ((1 + n) * (1 + β))) ^ (1 - α)⁻¹ :=
  op_cd_steady_iff (by have : 0 < 1 - α := by linarith
                       positivity) hα1 hk

/-- The canonical model is the discrete Solow–Swan model with saving `b = β(1 − α)/(1 + β)`,
depreciation 1 and gross growth `1 + n`. -/
theorem diamond_canonical_isSolowPath {β α n : ℝ} {k : ℕ → ℝ} (hβ : 0 < β) (hn : 0 < 1 + n)
    (h : ∀ t, 0 < k t ∧ k (t + 1) = β * (1 - α) / ((1 + n) * (1 + β)) * k t ^ α) :
    Solow1956.DiscreteTime.IsPath (fun k => k ^ α) (β * (1 - α) / (1 + β)) 1 (1 + n) k := by
  refine ⟨(h 0).1, fun t => ?_⟩
  rw [(h t).2]
  unfold Solow1956.DiscreteTime.next
  have := hn.ne'
  have : 1 + β ≠ 0 := by linarith
  field_simp
  ring

/-- Acemoglu, Proposition 9.5, MS p. 355: in the canonical model there is a unique steady
state `k*` given by (9.20); from `k(0) ∈ (0, k*)` the equilibrium path increases strictly to
`k*` (`k(t) ↑ k*`), from `k(0) > k*` it decreases strictly to `k*` (`k(t) ↓ k*`). -/
theorem proposition_9_5 {β α n : ℝ} (hβ : 0 < β) (hα0 : 0 < α) (hα1 : α < 1)
    (hn : 0 < 1 + n) :
    (∃! k, 0 < k ∧ k = β * (1 - α) / ((1 + n) * (1 + β)) * k ^ α) ∧
      ∀ k : ℕ → ℝ, IsDiamondPath (fun w _ => β * w / (1 + β)) (opCD 1 α) (opCDfp 1 α) n k →
        Tendsto k atTop (𝓝 ((β * (1 - α) / ((1 + n) * (1 + β))) ^ (1 - α)⁻¹)) ∧
        (k 0 < (β * (1 - α) / ((1 + n) * (1 + β))) ^ (1 - α)⁻¹ → StrictMono k ∧
          ∀ t, k t < (β * (1 - α) / ((1 + n) * (1 + β))) ^ (1 - α)⁻¹) ∧
        ((β * (1 - α) / ((1 + n) * (1 + β))) ^ (1 - α)⁻¹ < k 0 → StrictAnti k ∧
          ∀ t, (β * (1 - α) / ((1 + n) * (1 + β))) ^ (1 - α)⁻¹ < k t) := by
  have h1α : 0 < 1 - α := by linarith
  set c := β * (1 - α) / ((1 + n) * (1 + β)) with hc
  have hc0 : 0 < c := by positivity
  have hb : 0 < β * (1 - α) / (1 + β) := by positivity
  have P : Solow1956.DiscreteTime.Params (β * (1 - α) / (1 + β)) 1 (1 + n) :=
    ⟨hb, le_rfl, hn, by linarith⟩
  have hss : Solow1956.SolowSwan.CobbDouglas.steadyState (β * (1 - α) / (1 + β))
      (1 + n - 1 + 1) α = c ^ (1 - α)⁻¹ := by
    unfold Solow1956.SolowSwan.CobbDouglas.steadyState
    congr 1
    rw [show (1 + n - 1 + 1 : ℝ) = 1 + n by ring, hc, div_div, mul_comm (1 + β)]
  refine ⟨⟨c ^ (1 - α)⁻¹, ⟨Real.rpow_pos_of_pos hc0 _, (equation_9_20 hβ hα1 hn
    (Real.rpow_pos_of_pos hc0 _)).2 rfl⟩, fun k ⟨hk, hkv⟩ =>
      (equation_9_20 hβ hα1 hn hk).1 hkv⟩, fun k hk => ?_⟩
  have hS := diamond_canonical_isSolowPath hβ hn (diamond_canonical_law.1 hk)
  have hlim := Solow1956.DiscreteTime.CobbDouglas.tendsto_of_isPath hα0 hα1 P hS
  rw [hss] at hlim
  refine ⟨hlim, fun h0 => ?_, fun h0 => ?_⟩
  · have hm := Solow1956.DiscreteTime.CobbDouglas.path_strictMono_of_lt hα0 hα1 P hS
      (by rw [hss]; exact h0)
    exact ⟨hm, fun t => lt_of_lt_of_le (hm (Nat.lt_succ_self t))
      (hm.monotone.ge_of_tendsto hlim (t + 1))⟩
  · have hm := Solow1956.DiscreteTime.CobbDouglas.path_strictAnti_of_gt hα0 hα1 P hS
      (by rw [hss]; exact h0)
    exact ⟨hm, fun t => lt_of_le_of_lt (hm.antitone.le_of_tendsto hlim (t + 1))
      (hm (Nat.lt_succ_self t))⟩

/-- Non-vacuity of the canonical law: every `k(0) > 0` starts an equilibrium path of (9.8)
with log saving and `f = k^α`. -/
theorem diamond_canonical_path_exists {β α n k0 : ℝ} (hβ : 0 < β) (hα1 : α < 1) (hn : 0 < 1 + n)
    (hk0 : 0 < k0) :
    ∃ k : ℕ → ℝ, k 0 = k0 ∧
      IsDiamondPath (fun w _ => β * w / (1 + β)) (opCD 1 α) (opCDfp 1 α) n k := by
  set c := β * (1 - α) / ((1 + n) * (1 + β)) with hc
  have hc0 : 0 < c := by have : 0 < 1 - α := by linarith
                         positivity
  set G : ℝ → ℝ := fun x => c * x ^ α
  set k : ℕ → ℝ := fun t => G^[t] k0 with hk
  have hks : ∀ t, k (t + 1) = c * k t ^ α := fun t => by
    simp only [hk]; rw [Function.iterate_succ_apply']
  have hpos : ∀ t, 0 < k t := by
    intro t
    induction t with
    | zero => exact hk0
    | succ t ih => rw [hks]; exact mul_pos hc0 (Real.rpow_pos_of_pos ih _)
  exact ⟨k, rfl, diamond_canonical_law.2 fun t => ⟨hpos t, hks t⟩⟩

/-- Non-vacuity of Definition 9.1: the canonical economy at its steady state `k*`, with
`K(t) = k*L(t)`, `R = f′(k*)`, `w = f(k*) − k*f′(k*)`, `c₁ = w − s`, `c₂ = Rs`, is a
competitive equilibrium in the sense of `definition_9_1_equilibrium`. -/
theorem definition_9_1_nonvacuous {β α n L0 : ℝ} (hβ : 0 < β) (hα1 : α < 1) (hn : 0 < 1 + n)
    (hL0 : 0 < L0) :
    ∃ K c1 c2 R w : ℕ → ℝ, definition_9_1_equilibrium (fun w _ => β * w / (1 + β))
      (opCD 1 α) (opCDfp 1 α) n L0 K c1 c2 R w := by
  set ks := (β * (1 - α) / ((1 + n) * (1 + β))) ^ (1 - α)⁻¹ with hks
  have hc0 : 0 < β * (1 - α) / ((1 + n) * (1 + β)) := by
    have : 0 < 1 - α := by linarith
    positivity
  have hks0 : 0 < ks := Real.rpow_pos_of_pos hc0 _
  have hss := (equation_9_20 hβ hα1 hn hks0).2 rfl
  set wv := opCD 1 α ks - ks * opCDfp 1 α ks
  set sv := β * wv / (1 + β)
  have hL : ∀ t, 0 < diamondPop n L0 t := fun t => (equation_9_2 n L0 t).2 hn hL0
  have hk : ∀ t, ks * diamondPop n L0 t / diamondPop n L0 t = ks := fun t => by
    field_simp [(hL t).ne']
  refine ⟨fun t => ks * diamondPop n L0 t, fun _ => wv - sv, fun _ => opCDfp 1 α ks * sv,
    fun _ => opCDfp 1 α ks, fun _ => wv, fun t => ⟨mul_pos hks0 (hL t), by simp only [hk],
    by simp only [hk]; rfl, rfl, rfl, ?_⟩⟩
  have hw : wv = (1 - α) * 1 * ks ^ α := op_cd_wage hks0
  have h1 := (equation_9_2 n L0 t).1
  simp only
  rw [h1]
  have : ks * (1 + n) = sv := by
    simp only [sv, hw]
    nth_rewrite 1 [hss]
    field_simp
  have e : β * wv / (1 + β) = sv := rfl
  rw [e, ← this]; ring

/-! ### Exercise 9.6: technological progress -/

/-- Acemoglu, Exercise 9.6 (1), MS p. 377: a competitive equilibrium with log utility,
`Y = AK^αL^{1−α}`, `A(t + 1) = (1 + g)A(t)`, `L(t + 1) = (1 + n)L(t)`: wages
`w = (1 − α)A(K/L)^α`, saving `βw/(1 + β)` and `K(t + 1) = L(t)s(t)`. -/
def exercise_9_6_equilibrium (β α n g : ℝ) (A L K w : ℕ → ℝ) : Prop :=
  ∀ t, 0 < K t ∧ 0 < A t ∧ 0 < L t ∧ A (t + 1) = (1 + g) * A t ∧ L (t + 1) = (1 + n) * L t ∧
    w t = (1 - α) * A t * (K t / L t) ^ α ∧ K (t + 1) = L t * (β * w t / (1 + β))

/-- The constant of the normalised law, `β(1 − α)/((1 + β)(1 + n)(1 + g)^{1/(1−α)})`. -/
noncomputable def diamondEx96Const (β α n g : ℝ) : ℝ :=
  β * (1 - α) / ((1 + β) * (1 + n) * (1 + g) ^ (1 - α)⁻¹)

/-- Acemoglu, Exercise 9.6 (1)–(2): capital per efficiency unit `k̂ = K/(A^{1/(1−α)}L)` follows
`k̂(t + 1) = ck̂(t)^α` with `c = diamondEx96Const`. -/
theorem exercise_9_6_law {β α n g : ℝ} {A L K w : ℕ → ℝ} (hα1 : α < 1) (hβ : 0 < β)
    (hn : 0 < 1 + n) (hg : 0 < 1 + g) (h : exercise_9_6_equilibrium β α n g A L K w) (t : ℕ) :
    K (t + 1) / (A (t + 1) ^ (1 - α)⁻¹ * L (t + 1)) =
      diamondEx96Const β α n g * (K t / (A t ^ (1 - α)⁻¹ * L t)) ^ α := by
  obtain ⟨hK, hA, hL, hA1, hL1, hw, hK1⟩ := h t
  have h1α : (1 - α) ≠ 0 := by linarith
  set a := A t ^ (1 - α)⁻¹ with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hA _
  have hAa : A t = a ^ (1 - α) := by rw [ha, Real.rpow_inv_rpow hA.le h1α]
  have hG := Real.rpow_pos_of_pos hg (1 - α)⁻¹
  have hA1' : A (t + 1) ^ (1 - α)⁻¹ = (1 + g) ^ (1 - α)⁻¹ * a := by
    rw [hA1, Real.mul_rpow hg.le hA.le]
  have hsub : a ^ (1 - α) = a / a ^ α := by rw [Real.rpow_sub ha0, Real.rpow_one]
  have haα := Real.rpow_pos_of_pos ha0 α
  have hKα := Real.rpow_pos_of_pos hK α
  have hLα := Real.rpow_pos_of_pos hL α
  rw [hA1', hL1, hK1, hw, hAa, hsub, Real.div_rpow hK.le hL.le,
    Real.div_rpow hK.le (mul_pos ha0 hL).le, Real.mul_rpow ha0.le hL.le]
  unfold diamondEx96Const
  field_simp

/-- The capital path of Exercise 9.6 from `K(0)`, with `A(t) = (1 + g)^t`, `L(t) = (1 + n)^t`. -/
noncomputable def diamondEx96K (β α n g K0 : ℝ) : ℕ → ℝ
  | 0 => K0
  | t + 1 => (1 + n) ^ t * (β * ((1 - α) * (1 + g) ^ t *
      (diamondEx96K β α n g K0 t / (1 + n) ^ t) ^ α) / (1 + β))

/-- Non-vacuity of `exercise_9_6_equilibrium`: from any `K(0) > 0` the recursion gives an
equilibrium. -/
theorem exercise_9_6_nonvacuous {β α n g K0 : ℝ} (hβ : 0 < β) (hα1 : α < 1) (hn : 0 < 1 + n)
    (hg : 0 < 1 + g) (hK0 : 0 < K0) :
    exercise_9_6_equilibrium β α n g (fun t => (1 + g) ^ t) (fun t => (1 + n) ^ t)
      (diamondEx96K β α n g K0)
      (fun t => (1 - α) * (1 + g) ^ t * (diamondEx96K β α n g K0 t / (1 + n) ^ t) ^ α) := by
  have h1α : 0 < 1 - α := by linarith
  have hpos : ∀ t, 0 < diamondEx96K β α n g K0 t := by
    intro t
    induction t with
    | zero => exact hK0
    | succ t ih =>
      simp only [diamondEx96K]
      have := Real.rpow_pos_of_pos (div_pos ih (pow_pos hn t)) α
      have := pow_pos hg t
      have := pow_pos hn t
      positivity
  intro t
  exact ⟨hpos t, pow_pos hg t, pow_pos hn t, pow_succ' _ _, pow_succ' _ _, rfl, rfl⟩

/-- Acemoglu, Exercise 9.6 (2): the steady state `k̂* = c^{1/(1−α)}` is globally stable. -/
theorem exercise_9_6_stable {β α n g : ℝ} {A L K w : ℕ → ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hn : 0 < 1 + n) (hg : 0 < 1 + g)
    (h : exercise_9_6_equilibrium β α n g A L K w) :
    Tendsto (fun t => K t / (A t ^ (1 - α)⁻¹ * L t)) atTop
      (𝓝 (opKstarCD (diamondEx96Const β α n g) α)) := by
  have hc : 0 < diamondEx96Const β α n g := by
    unfold diamondEx96Const
    have := Real.rpow_pos_of_pos hg (1 - α)⁻¹
    have : 0 < 1 - α := by linarith
    positivity
  obtain ⟨hK, hA, hL, -⟩ := h 0
  exact (op_cd_converge hc hα0 hα1 (by have := Real.rpow_pos_of_pos hA (1 - α)⁻¹; positivity)
    (exercise_9_6_law hα1 hβ hn hg h)).2

/-- Acemoglu, Exercise 9.6 (1)–(2): on the steady state (`k̂` constant) capital per worker
grows by the factor `(1 + g)^{1/(1−α)}` each period. -/
theorem exercise_9_6_bgp {β α n g kh : ℝ} {A L K w : ℕ → ℝ} (hg : 0 < 1 + g)
    (h : exercise_9_6_equilibrium β α n g A L K w)
    (hss : ∀ t, K t / (A t ^ (1 - α)⁻¹ * L t) = kh) (t : ℕ) :
    K (t + 1) / L (t + 1) = (1 + g) ^ (1 - α)⁻¹ * (K t / L t) := by
  obtain ⟨_, hA, hL, hA1, _⟩ := h t
  obtain ⟨_, _, hL', _⟩ := h (t + 1)
  have e1 := hss t
  have e2 := hss (t + 1)
  have ha := Real.rpow_pos_of_pos hA (1 - α)⁻¹
  rw [hA1, Real.mul_rpow hg.le hA.le] at e2
  have hG := Real.rpow_pos_of_pos hg (1 - α)⁻¹
  rw [div_eq_iff (by positivity)] at e1 e2
  rw [e2, e1]
  field_simp

/-- Acemoglu, Exercise 9.6 (3): a higher `g` lowers the steady-state capital per efficiency
unit `k̂*` (while raising the growth rate of `K/L`, `exercise_9_6_bgp`). -/
theorem exercise_9_6_g {β α n g g' : ℝ} (hβ : 0 < β) (hα1 : α < 1) (hn : 0 < 1 + n)
    (hg : 0 < 1 + g) (hgg : g < g') :
    opKstarCD (diamondEx96Const β α n g') α < opKstarCD (diamondEx96Const β α n g) α := by
  have h1α : 0 < 1 - α := by linarith
  have hp : 0 < (1 - α)⁻¹ := inv_pos.2 h1α
  have hG := Real.rpow_pos_of_pos hg (1 - α)⁻¹
  have hG' : (1 + g) ^ (1 - α)⁻¹ < (1 + g') ^ (1 - α)⁻¹ :=
    Real.rpow_lt_rpow hg.le (by linarith) hp
  have hc : diamondEx96Const β α n g' < diamondEx96Const β α n g := by
    unfold diamondEx96Const
    apply div_lt_div_of_pos_left (by positivity) (by positivity)
    exact mul_lt_mul_of_pos_left hG' (by positivity)
  have hc0 : 0 < diamondEx96Const β α n g' := by
    unfold diamondEx96Const
    have := Real.rpow_pos_of_pos (show (0 : ℝ) < 1 + g' by linarith) (1 - α)⁻¹
    positivity
  exact Real.rpow_lt_rpow hc0.le hc hp

/-- Acemoglu, Exercise 9.6 (4): a higher `β` (more patience, a higher saving rate
`β/(1 + β)`) raises `k̂*`. -/
theorem exercise_9_6_beta {β β' α n g : ℝ} (hβ : 0 < β) (hα1 : α < 1) (hn : 0 < 1 + n)
    (hg : 0 < 1 + g) (hββ : β < β') :
    opKstarCD (diamondEx96Const β α n g) α < opKstarCD (diamondEx96Const β' α n g) α := by
  have h1α : 0 < 1 - α := by linarith
  have hp : 0 < (1 - α)⁻¹ := inv_pos.2 h1α
  have hG := Real.rpow_pos_of_pos hg (1 - α)⁻¹
  have hc : diamondEx96Const β α n g < diamondEx96Const β' α n g := by
    unfold diamondEx96Const
    rw [div_lt_div_iff₀ (mul_pos (mul_pos (by linarith) hn) hG)
      (mul_pos (mul_pos (by linarith) hn) hG)]
    have : 0 < (1 - α) * (1 + n) * (1 + g) ^ (1 - α)⁻¹ := mul_pos (mul_pos h1α hn) hG
    nlinarith [mul_pos this (by linarith : 0 < β' - β)]
  have hc0 : 0 < diamondEx96Const β α n g := by
    unfold diamondEx96Const
    exact div_pos (by positivity) (mul_pos (mul_pos (by linarith) hn) hG)
  exact Real.rpow_lt_rpow hc0.le hc hp

end Acemoglu.OverlappingGenerations

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Exercises 9.2–9.4 and 9.7 (Acemoglu §§9.1–9.3)

Acemoglu, *Introduction to Modern Economic Growth*, Exercises 9.2–9.4 and 9.7, MS pp. 377–378.

* **Exercise 9.2** (Shell economy with `u(c_j) + βu(c_{j+1})`): (1) the equilibrium notion
  (`IsShellEquilibriumU` with `shellBetaUtility`); (2) every equilibrium allocation is no trade
  (`exercise_9_2_noTrade`) and no trade is an equilibrium iff no household gains by selling `c`
  of its good's worth on the budget line (`exercise_9_2_prices`). With `u(c) = c` this holds iff
  `p_{j+1} ≥ βp_j` (`exercise_9_2_linear`), e.g. `p_j = β^j`, whose sum is finite
  (`exercise_9_2_linear_example`); with `u = √` (infinite marginal utility at 0) there is no
  competitive equilibrium at all (`exercise_9_2_sqrt_no_equilibrium`).
* **Exercise 9.3** (`δ < 1`): `R = 1 − δ + f′(k)` (`exercise_9_3_rate`); the law of motion is
  (9.8) with that `R` (`exercise_9_3`, Miao's `OPIsDiamondEqmDep`); with log utility it is the
  same law for every `δ` (`exercise_9_3_log`); with CRRA utility and `f = k^α` the steady state is
  still unique for every `δ ≤ 1` (`exercise_9_3_crra_unique`, from LeanEconomics'
  `diamondRatio_strictAntiOn`).
* **Exercise 9.4**: saving increases with the wage (`exercise_9_4_wage`); it increases with `R`
  when `c ↦ cu′(c)` is strictly increasing (relative risk aversion below one)
  (`exercise_9_4_rate`), e.g. CRRA with `θ < 1` (`exercise_9_4_crra`).
* **Exercise 9.7**: with log utility and a general neoclassical technology, multiple steady
  states are possible: `f(k) = 24k/(1 + k) + √k/2` is strictly increasing and strictly concave
  with `f(0) = 0` and both Inada conditions (`exercise_9_7_technology`), and with `β = 1/2`,
  `n = 0` the canonical economy has three steady states (`exercise_9_7`).

Not formalised: Exercise 9.2 (3)–(4) (characterising all Pareto optima and their
decentralisation; open-ended).
-/

namespace Acemoglu.OverlappingGenerations

open Set Filter Topology Miao.OverlappingGenerations

/-! ### Exercise 9.2 -/

/-- Acemoglu, Exercise 9.2, MS p. 377: household `i` has utility `u(c_i) + βu(c_{i+1})`. -/
noncomputable def shellBetaUtility (u : ℝ → ℝ) (β : ℝ) (i : ℕ) (y : ℕ → ℝ) : ℝ :=
  u (y i) + β * u (y (i + 1))

/-- Acemoglu, Exercise 9.2 (2): with `u` strictly increasing on `[0, ∞)` and `β ≥ 0`, every
competitive equilibrium (`IsShellEquilibriumU (shellBetaUtility u β)`) has no trade. -/
theorem exercise_9_2_noTrade {u : ℝ → ℝ} {β : ℝ} {p : ℕ → ℝ} {x : ℕ → ℕ → ℝ}
    (hu : StrictMonoOn u (Ici 0))
    (h : IsShellEquilibriumU (shellBetaUtility u β) shellEndow p x) : x = shellEndow :=
  shell_equilibrium_noTrade (fun i y z hy hz h1 h2 => by
    unfold shellBetaUtility
    rw [h2]
    have := hu (mem_Ici.2 (hy i)) (mem_Ici.2 (hz i)) h1
    linarith) h

/-- A bundle of `a` units of good `i` and `b` of good `i + 1`. -/
noncomputable def shellPair (i : ℕ) (a b : ℝ) (k : ℕ) : ℝ :=
  if k = i then a else if k = i + 1 then b else 0

theorem shellPair_self (i : ℕ) (a b : ℝ) : shellPair i a b i = a := by
  unfold shellPair; rw [ite_eq_left rfl]

theorem shellPair_succ (i : ℕ) (a b : ℝ) : shellPair i a b (i + 1) = b := by
  unfold shellPair; rw [ite_eq_right (by omega), ite_eq_left rfl]

theorem shellPair_inBudget {p : ℕ → ℝ} (hp : ∀ j, 0 < p j) {m a b : ℝ} {i : ℕ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : p i * a + p (i + 1) * b ≤ m) : shellInBudget p m (shellPair i a b) := by
  have hnn : ∀ k, 0 ≤ shellPair i a b k := fun k => by
    unfold shellPair; split_ifs <;> linarith
  refine ⟨hnn, fun S => ?_⟩
  have h1 : ∑ k ∈ S, p k * shellPair i a b k ≤ ∑ k ∈ S ∪ {i, i + 1}, p k * shellPair i a b k :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun k _ _ => mul_nonneg (hp k).le (hnn k))
  have h2 : ∑ k ∈ S ∪ {i, i + 1}, p k * shellPair i a b k =
      ∑ k ∈ ({i, i + 1} : Finset ℕ), p k * shellPair i a b k := by
    symm
    apply Finset.sum_subset Finset.subset_union_right
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    unfold shellPair
    rw [ite_eq_right hk.1, ite_eq_right hk.2, mul_zero]
  rw [h2, Finset.sum_pair (by omega), shellPair_self, shellPair_succ] at h1
  linarith

/-- Acemoglu, Exercise 9.2 (2): for `u` non-decreasing on `[0, ∞)`, no trade at prices
`p` is a competitive equilibrium iff for every household `i` and every sale `c ≥ 0` on its
budget line (`p_{i+1}c ≤ p_i`), `u(1 − (p_{i+1}/p_i)c) + βu(c) ≤ u(1) + βu(0)`. -/
theorem exercise_9_2_prices {u : ℝ → ℝ} {β : ℝ} {p : ℕ → ℝ} (hu : MonotoneOn u (Ici 0))
    (hp : ∀ j, 0 < p j) (hp0 : p 0 = 1) :
    IsShellEquilibriumU (shellBetaUtility u β) shellEndow p shellEndow ↔
      ∀ i c, 0 ≤ c → p (i + 1) * c ≤ p i →
        u (1 - p (i + 1) / p i * c) + β * u c ≤ u 1 + β * u 0 := by
  have hval : ∀ i, shellBetaUtility u β i (shellEndow i) = u 1 + β * u 0 := by
    intro i; unfold shellBetaUtility shellEndow
    rw [ite_eq_left rfl, ite_eq_right (by omega)]
  constructor
  · intro h i c hc hpc
    have hpi := hp i
    have ha : 0 ≤ 1 - p (i + 1) / p i * c := by
      rw [sub_nonneg, div_mul_eq_mul_div, div_le_one hpi]; exact hpc
    have hsum : p i * (1 - p (i + 1) / p i * c) + p (i + 1) * c = p i := by
      field_simp; ring
    have hb := shellPair_inBudget (i := i) (m := p i) hp ha hc hsum.le
    have := (h.2.2.1 i).2 _ (by rw [shell_income_endow]; exact hb)
    rw [hval] at this
    unfold shellBetaUtility at this
    rwa [shellPair_self, shellPair_succ] at this
  · intro h
    refine ⟨hp, hp0, fun i => ?_, fun j => ⟨1, shell_endow_hasSum j, shell_endow_hasSum j⟩⟩
    rw [shell_income_endow]
    refine ⟨shell_endow_inBudget hp i, fun y hy => ?_⟩
    rw [hval]
    have hb := shell_budget_pair hy i
    have hy0 := hy.1 i
    have hy1 := hy.1 (i + 1)
    have hpi := hp i
    have hc : p (i + 1) * y (i + 1) ≤ p i := by nlinarith
    have hle : y i ≤ 1 - p (i + 1) / p i * y (i + 1) := by
      rw [div_mul_eq_mul_div]
      have : p (i + 1) * y (i + 1) / p i ≤ 1 - y i := by
        rw [div_le_iff₀ hpi]; nlinarith
      linarith
    have hmono := hu (mem_Ici.2 hy0) (mem_Ici.2 (le_trans hy0 hle)) hle
    have := h i (y (i + 1)) hy1 hc
    unfold shellBetaUtility
    linarith

/-- Acemoglu, Exercise 9.2 (2) with linear utility `u(c) = c`: no trade is an equilibrium iff
`βp_i ≤ p_{i+1}` for all `i`. -/
theorem exercise_9_2_linear {β : ℝ} {p : ℕ → ℝ} (hp : ∀ j, 0 < p j)
    (hp0 : p 0 = 1) :
    IsShellEquilibriumU (shellBetaUtility id β) shellEndow p shellEndow ↔
      ∀ i, β * p i ≤ p (i + 1) := by
  rw [exercise_9_2_prices (monotone_id.monotoneOn (Ici 0)) hp hp0]
  simp only [id]
  constructor
  · intro h i
    have hpi := hp i
    have hpi1 := hp (i + 1)
    have := h i (p i / p (i + 1)) (div_pos hpi hpi1).le (by rw [mul_div_cancel₀ _ hpi1.ne'])
    have e : p (i + 1) / p i * (p i / p (i + 1)) = 1 := by field_simp
    rw [e] at this
    have : β * (p i / p (i + 1)) ≤ 1 := by linarith
    rwa [mul_div_assoc', div_le_one hpi1] at this
  · intro h i c hc _
    have hpi := hp i
    have : β * c ≤ p (i + 1) / p i * c := by
      apply mul_le_mul_of_nonneg_right _ hc
      rw [le_div_iff₀ hpi]; exact h i
    linarith

/-- Acemoglu, Exercise 9.2: with `u(c) = c` and `0 ≤ β < 1`, `p_j = β^j` (here `β > 0`)
supports no trade, and `Σ p_j < ∞`, unlike Shell's economy. -/
theorem exercise_9_2_linear_example {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    IsShellEquilibriumU (shellBetaUtility id β) shellEndow (fun j => β ^ j) shellEndow ∧
      Summable (fun j : ℕ => β ^ j) := by
  refine ⟨(exercise_9_2_linear (fun j => pow_pos hβ0 j) (pow_zero β)).2
    (fun i => by rw [pow_succ]; ring_nf; exact le_rfl), summable_geometric_of_lt_one hβ0.le hβ1⟩

/-- Acemoglu, Exercise 9.2 (2) with `u = √` (infinite marginal utility at zero) and
`0 < β < 1`: no competitive equilibrium exists. Every equilibrium would have no trade
(`exercise_9_2_noTrade`), but household 0 gains by selling `c = t²` of good 0's worth,
`t = β/(q + β)`, `q = p₁/p₀`. -/
theorem exercise_9_2_sqrt_no_equilibrium {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ¬ ∃ p x, IsShellEquilibriumU (shellBetaUtility Real.sqrt β) shellEndow p x := by
  rintro ⟨p, x, h⟩
  have hx := exercise_9_2_noTrade (fun a ha b _ hab => Real.sqrt_lt_sqrt ha hab) h
  subst hx
  have hp := h.1
  have hp0 := h.2.1
  have hc := (exercise_9_2_prices (fun a _ b _ hab => Real.sqrt_le_sqrt hab) hp hp0).1 h
  set q := p 1 / p 0 with hq
  have hq0 : 0 < q := div_pos (hp 1) (hp 0)
  set t := β / (q + β) with ht
  have ht0 : 0 < t := div_pos hβ0 (by linarith)
  have hqt : q * t < β := by
    rw [ht, mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  have hqt2 : q * t ^ 2 ≤ 1 := by
    have : t < 1 := by rw [ht, div_lt_one (by linarith)]; linarith
    nlinarith
  have hsale : p 1 * t ^ 2 ≤ p 0 := by
    have : q * t ^ 2 * p 0 ≤ p 0 := by nlinarith [hp 0]
    rw [hq] at this
    have e : p 1 / p 0 * t ^ 2 * p 0 = p 1 * t ^ 2 := by field_simp
    linarith
  have := hc 0 (t ^ 2) (by positivity) hsale
  rw [← hq, Real.sqrt_one, Real.sqrt_zero, mul_zero, add_zero,
    Real.sqrt_sq ht0.le] at this
  have hx0 : 0 ≤ 1 - q * t ^ 2 := by linarith
  have hsq : 1 - q * t ^ 2 ≤ Real.sqrt (1 - q * t ^ 2) := by
    rw [Real.le_sqrt hx0 hx0]
    nlinarith [mul_nonneg hx0 (by positivity : (0 : ℝ) ≤ q * t ^ 2)]
  nlinarith

/-! ### Exercise 9.3 -/

/-- Acemoglu, Exercise 9.3, MS p. 377: with depreciation `δ` the rental rate is `f′(k)` and the
gross return to saving is `R = 1 − δ + f′(k)` (Miao's `ex_16_6_rate`). -/
theorem exercise_9_3_rate {f fp : ℝ → ℝ} {K L ρ δ : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hf : HasDerivAt f (fp (K / L)) (K / L))
    (hmax : ∀ K' > 0, L * f (K' / L) - ρ * K' ≤ L * f (K / L) - ρ * K) :
    ρ = fp (K / L) ∧ 1 - δ + ρ = 1 - δ + fp (K / L) := by
  have h := ex_16_6_rate (δ := δ) hK hL hf hmax
  exact ⟨h.1, by rw [h.1]⟩

/-- The law of motion (9.8) with depreciation `δ`:
`k(t + 1) = s(w(k(t)), 1 − δ + f′(k(t + 1)))/(1 + n)`. -/
def IsDiamondPathDep (s : ℝ → ℝ → ℝ) (f fp : ℝ → ℝ) (n δ : ℝ) (k : ℕ → ℝ) : Prop :=
  ∀ t, 0 < k t ∧ k (t + 1) = s (f (k t) - k t * fp (k t)) (1 - δ + fp (k (t + 1))) / (1 + n)

/-- Acemoglu, Exercise 9.3: with `δ < 1` the dynamics are those of the text with
`R = 1 − δ + f′`: the law is Miao's `OPIsDiamondEqmDep` and at `δ = 1` it is (9.8). -/
theorem exercise_9_3 {s : ℝ → ℝ → ℝ} {f fp : ℝ → ℝ} {n δ : ℝ} {k : ℕ → ℝ} :
    (IsDiamondPathDep s f fp n δ k ↔ OPIsDiamondEqmDep s f fp (1 + n) δ k) ∧
      (IsDiamondPathDep s f fp n 1 k ↔ IsDiamondPath s f fp n k) := by
  constructor
  · refine forall_congr' fun t => and_congr_right fun _ => ?_
    rw [show 1 - δ + fp (k (t + 1)) = 1 + fp (k (t + 1)) - δ by ring]
    rfl
  · refine forall_congr' fun t => and_congr_right fun _ => ?_
    rw [show 1 - 1 + fp (k (t + 1)) = fp (k (t + 1)) by ring]

/-- Acemoglu, Exercise 9.3: with log utility and `f = k^α` the law
`k(t + 1) = β(1 − α)k(t)^α/((1 + n)(1 + β))` holds for every depreciation rate (Miao's
`ex_16_6_log`): the dynamics are literally those of §9.3. -/
theorem exercise_9_3_log {β α n δ : ℝ} {k : ℕ → ℝ} :
    IsDiamondPathDep (fun w _ => β * w / (1 + β)) (opCD 1 α) (opCDfp 1 α) n δ k ↔
      ∀ t, 0 < k t ∧ k (t + 1) = β * (1 - α) / ((1 + n) * (1 + β)) * k t ^ α := by
  have he : (fun w (_ : ℝ) => β * w / (1 + β)) = fun w R => opLogSaving β w 0 R := by
    funext w R; unfold opLogSaving; ring
  rw [he, exercise_9_3.1, ex_16_6_log]
  refine forall_congr' fun t => and_congr_right fun _ => ?_
  rw [mul_comm (1 + n)]

/-- Acemoglu, Exercise 9.3: with CRRA utility, `f = k^α` and any `δ ≤ 1` there is at most one
positive steady state `k = s((1 − α)k^α, 1 − δ + αk^{α−1})/(1 + n)`: `k ↦ s(·)/k` is strictly
decreasing (LeanEconomics' `diamondRatio_strictAntiOn`). -/
theorem exercise_9_3_crra_unique {β θ α n δ k₁ k₂ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hα0 : 0 < α)
    (hα1 : α < 1) (hδ : δ ≤ 1) (hn : 0 < 1 + n) (h₁ : 0 < k₁) (h₂ : 0 < k₂)
    (e₁ : k₁ = diamondSaving β θ ((1 - α) * k₁ ^ α) (1 - δ + α * k₁ ^ (α - 1)) / (1 + n))
    (e₂ : k₂ = diamondSaving β θ ((1 - α) * k₂ ^ α) (1 - δ + α * k₂ ^ (α - 1)) / (1 + n)) :
    k₁ = k₂ := by
  have hanti := LeanEconomics.diamondRatio_strictAntiOn (γ := θ) (β := β) (A := 1) hθ hβ hα0 hα1
    one_pos hδ
  have hmap : ∀ k : ℝ, 0 < k → k = diamondSaving β θ ((1 - α) * k ^ α) (1 - δ + α * k ^ (α - 1)) /
      (1 + n) → LeanEconomics.diamondMap θ β α 1 δ k / k = 1 + n := by
    intro k hk e
    have : LeanEconomics.diamondMap θ β α 1 δ k =
        diamondSaving β θ ((1 - α) * k ^ α) (1 - δ + α * k ^ (α - 1)) := by
      rw [diamondSaving_eq_saveShare]
      unfold LeanEconomics.diamondMap LeanEconomics.grossReturn LeanEconomics.wage
      ring_nf
    rw [this, div_eq_iff hk.ne']
    rw [eq_div_iff hn.ne'] at e
    linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := hanti (mem_Ioi.2 h₁) (mem_Ioi.2 h₂) h
    simp only at this
    rw [hmap k₁ h₁ e₁, hmap k₂ h₂ e₂] at this
    exact lt_irrefl _ this
  · have := hanti (mem_Ioi.2 h₂) (mem_Ioi.2 h₁) h
    simp only at this
    rw [hmap k₁ h₁ e₁, hmap k₂ h₂ e₂] at this
    exact lt_irrefl _ this

/-! ### Exercise 9.4 -/

/-- Acemoglu, Exercise 9.4, MS p. 377: saving `s(w, R)` is strictly increasing in `w`
(`equation_9_6`). -/
theorem exercise_9_4_wage {up : ℝ → ℝ} {β w w' R s s' : ℝ} (hβ : 0 < β) (hR : 0 < R)
    (hanti : StrictAntiOn up (Ioi 0)) (hww : w < w') (hs0 : 0 < s) (hsw : s < w)
    (hs0' : 0 < s') (hsw' : s' < w') (he : up (w - s) = β * R * up (R * s))
    (he' : up (w' - s') = β * R * up (R * s')) : s < s' :=
  (equation_9_6 hβ hR hanti hww hs0 hsw hs0' hsw' he he').1

/-- Acemoglu, Exercise 9.4: if `u′ > 0` is strictly decreasing and `c ↦ cu′(c)` is strictly
increasing (relative risk aversion below one), saving `s(w, R)` is strictly increasing in `R`. -/
theorem exercise_9_4_rate {up : ℝ → ℝ} {β w R R' s s' : ℝ} (hβ : 0 < β) (hR : 0 < R)
    (hRR : R < R') (hanti : StrictAntiOn up (Ioi 0)) (hpos : ∀ c, 0 < c → 0 < up c)
    (hg : StrictMonoOn (fun c => c * up c) (Ioi 0)) (hs0 : 0 < s) (hsw : s < w)
    (hs0' : 0 < s') (hsw' : s' < w) (he : up (w - s) = β * R * up (R * s))
    (he' : up (w - s') = β * R' * up (R' * s')) : s < s' := by
  by_contra hle
  push Not at hle
  have hR' : 0 < R' := by linarith
  have h1 : up (w - s') ≤ up (w - s) :=
    hanti.antitoneOn (mem_Ioi.2 (by linarith)) (mem_Ioi.2 (by linarith)) (by linarith)
  have h2 : R' * up (R' * s') ≤ R * up (R * s) := by
    have : β * (R' * up (R' * s')) ≤ β * (R * up (R * s)) := by nlinarith
    exact le_of_mul_le_mul_left this hβ
  have hupRs := hpos (R * s) (mul_pos hR hs0)
  have h3 : R' * s' ≤ R * s := by
    by_contra h
    push Not at h
    have := hg (mem_Ioi.2 (mul_pos hR hs0)) (mem_Ioi.2 (mul_pos hR' hs0')) h
    simp only at this
    have h4 : R' * s' * up (R' * s') ≤ s' * (R * up (R * s)) := by nlinarith
    have h5 : s' * (R * up (R * s)) ≤ s * (R * up (R * s)) :=
      mul_le_mul_of_nonneg_right hle (by positivity)
    nlinarith
  have h6 : up (R * s) ≤ up (R' * s') :=
    hanti.antitoneOn (mem_Ioi.2 (mul_pos hR' hs0')) (mem_Ioi.2 (mul_pos hR hs0)) h3
  nlinarith

/-- Acemoglu, Exercise 9.4: the condition of `exercise_9_4_rate` holds for CRRA utility with
`θ < 1` (`cu′(c) = c^{1−θ}`), where saving indeed rises with `R` (`equation_9_12_mono`). -/
theorem exercise_9_4_crra {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    StrictAntiOn (fun c : ℝ => c ^ (-θ)) (Ioi 0) ∧ (∀ c : ℝ, 0 < c → 0 < c ^ (-θ)) ∧
      StrictMonoOn (fun c : ℝ => c * c ^ (-θ)) (Ioi 0) := by
  refine ⟨fun a ha b _ hab => Real.rpow_lt_rpow_of_neg ha hab (by linarith),
    fun c hc => Real.rpow_pos_of_pos hc _, fun a ha b hb hab => ?_⟩
  have e : ∀ c : ℝ, 0 < c → c * c ^ (-θ) = c ^ (1 - θ) := fun c hc => by
    rw [Real.rpow_sub hc, Real.rpow_one, Real.rpow_neg hc.le, div_eq_mul_inv]
  simp only
  rw [e a ha, e b hb]
  exact Real.rpow_lt_rpow (le_of_lt ha) hab (by linarith)

/-! ### Exercise 9.7 -/

/-- The technology of Exercise 9.7: `f(k) = 24k/(1 + k) + √k/2` (a CES part with elasticity
1/2 plus a Cobb–Douglas part that gives the Inada conditions). -/
noncomputable def diamondEx97f (k : ℝ) : ℝ := 24 * k / (1 + k) + Real.sqrt k / 2

/-- Its derivative `f′(k) = 24/(1 + k)² + 1/(4√k)`. -/
noncomputable def diamondEx97fp (k : ℝ) : ℝ := 24 / (1 + k) ^ 2 + 1 / (4 * Real.sqrt k)

theorem diamond_ex97f_hasDerivAt {k : ℝ} (hk : 0 < k) :
    HasDerivAt diamondEx97f (diamondEx97fp k) k := by
  have h1 : HasDerivAt (fun x => 24 * x / (1 + x)) (24 / (1 + k) ^ 2) k := by
    have hn : HasDerivAt (fun x : ℝ => 24 * x) 24 k := by
      simpa using (hasDerivAt_id k).const_mul (24 : ℝ)
    have hd : HasDerivAt (fun x : ℝ => 1 + x) 1 k := by
      simpa using (hasDerivAt_id k).const_add (1 : ℝ)
    have := hn.div hd (by linarith)
    convert this using 1
    have : (1 + k) ≠ 0 := by linarith
    field_simp; ring
  have h2 := (Real.hasDerivAt_sqrt hk.ne').div_const 2
  unfold diamondEx97f diamondEx97fp
  convert h1.add h2 using 1
  have := Real.sqrt_pos.2 hk
  field_simp; ring

/-- The wage `w(k) = f(k) − kf′(k) = 24k²/(1 + k)² + √k/4`. -/
theorem diamond_ex97_wage {k : ℝ} (hk : 0 < k) :
    diamondEx97f k - k * diamondEx97fp k = 24 * k ^ 2 / (1 + k) ^ 2 + Real.sqrt k / 4 := by
  have hs := Real.sqrt_pos.2 hk
  have hss := Real.mul_self_sqrt hk.le
  unfold diamondEx97f diamondEx97fp
  have : (1 + k) ≠ 0 := by linarith
  field_simp
  nlinarith [hss]

/-- Acemoglu, Exercise 9.7: `f(k) = 24k/(1 + k) + √k/2` is a neoclassical technology in
intensive form (Assumptions 1–2): `f(0) = 0`, differentiable with `f′ > 0`, strictly increasing
and strictly concave on `[0, ∞)`, positive wage, `f′(0+) = ∞` and `f′(∞) = 0`. -/
theorem exercise_9_7_technology :
    diamondEx97f 0 = 0 ∧
      (∀ k, 0 < k → HasDerivAt diamondEx97f (diamondEx97fp k) k ∧ 0 < diamondEx97fp k) ∧
      StrictMonoOn diamondEx97f (Ici 0) ∧ StrictConcaveOn ℝ (Ici 0) diamondEx97f ∧
      (∀ k, 0 < k → 0 < diamondEx97f k - k * diamondEx97fp k) ∧
      Tendsto diamondEx97fp (𝓝[>] 0) atTop ∧ Tendsto diamondEx97fp atTop (𝓝 0) := by
  have hfp_pos : ∀ k, 0 < k → 0 < diamondEx97fp k := fun k hk => by
    have := Real.sqrt_pos.2 hk
    unfold diamondEx97fp; positivity
  have hcont : ContinuousOn diamondEx97f (Ici 0) := by
    unfold diamondEx97f
    refine ContinuousOn.add ?_ (Real.continuous_sqrt.continuousOn.div_const 2)
    exact (continuousOn_const.mul continuousOn_id).div (continuousOn_const.add continuousOn_id)
      (fun x hx => by simp only [mem_Ici] at hx; linarith)
  have hfp_anti : StrictAntiOn diamondEx97fp (Ioi 0) := by
    intro a ha b hb hab
    simp only [mem_Ioi] at ha hb
    have hsa := Real.sqrt_pos.2 ha
    have hsab := Real.sqrt_lt_sqrt ha.le hab
    have h1 : 24 / (1 + b) ^ 2 < 24 / (1 + a) ^ 2 :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
    have h2 : 1 / (4 * Real.sqrt b) < 1 / (4 * Real.sqrt a) :=
      div_lt_div_of_pos_left one_pos (by positivity) (by linarith)
    unfold diamondEx97fp; linarith
  refine ⟨by unfold diamondEx97f; simp,
    fun k hk => ⟨diamond_ex97f_hasDerivAt hk, hfp_pos k hk⟩, ?_, ?_,
    fun k hk => ?_, ?_, ?_⟩
  · intro a ha b hb hab
    simp only [mem_Ici] at ha hb
    have h1 : 24 * a / (1 + a) < 24 * b / (1 + b) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have h2 := Real.sqrt_lt_sqrt ha hab
    unfold diamondEx97f; linarith
  · refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) hcont ?_
    rw [interior_Ici]
    intro a ha b hb hab
    rw [(diamond_ex97f_hasDerivAt ha).deriv, (diamond_ex97f_hasDerivAt hb).deriv]
    exact hfp_anti ha hb hab
  · rw [diamond_ex97_wage hk]
    have := Real.sqrt_pos.2 hk
    positivity
  · have hs : Tendsto (fun k => 4 * Real.sqrt k) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have : Tendsto (fun k => 4 * Real.sqrt k) (𝓝 0) (𝓝 (4 * Real.sqrt 0)) :=
          (Real.continuous_sqrt.tendsto 0).const_mul 4
        rw [Real.sqrt_zero, mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with k hk
        exact mul_pos (by norm_num) (Real.sqrt_pos.2 hk)
    have hinv : Tendsto (fun k => 1 / (4 * Real.sqrt k)) (𝓝[>] 0) atTop := by
      simp only [one_div]; exact tendsto_inv_nhdsGT_zero.comp hs
    refine tendsto_atTop_mono' _ ?_ hinv
    filter_upwards [self_mem_nhdsWithin] with k hk
    have : 0 ≤ 24 / (1 + k) ^ 2 := by
      simp only [mem_Ioi] at hk; positivity
    unfold diamondEx97fp; linarith
  · have h1 : Tendsto (fun k : ℝ => 24 / (1 + k) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_left _ 1 tendsto_id))
    have h2 : Tendsto (fun k : ℝ => 1 / (4 * Real.sqrt k)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.const_mul_atTop (by norm_num))
    have := h1.add h2
    rw [add_zero] at this
    exact this

/-- Acemoglu, Exercise 9.7, MS p. 378: with log utility (`β = 1/2`), `n = 0` and the
neoclassical technology `diamondEx97f` (Assumptions 1–2: `exercise_9_7_technology`), the canonical
economy has (at least) three distinct steady states `k₁ < k₂ < k₃` of (9.8), in
`(1/10000, 1/16)`, `(1/16, 1)` and `(1, 9)`: multiple steady states are possible. -/
theorem exercise_9_7 :
    ∃ k₁ k₂ k₃ : ℝ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      IsDiamondPath (fun w _ => (1 / 2) * w / (1 + 1 / 2)) diamondEx97f diamondEx97fp 0
        (fun _ => k₁) ∧
      IsDiamondPath (fun w _ => (1 / 2) * w / (1 + 1 / 2)) diamondEx97f diamondEx97fp 0
        (fun _ => k₂) ∧
      IsDiamondPath (fun w _ => (1 / 2) * w / (1 + 1 / 2)) diamondEx97f diamondEx97fp 0
        (fun _ => k₃) := by
  set φ : ℝ → ℝ := fun k => 8 * k ^ 2 / (1 + k) ^ 2 + Real.sqrt k / 12 - k with hφ
  have hcont : ∀ a b : ℝ, 0 < a → ContinuousOn φ (Icc a b) := by
    intro a b ha
    simp only [hφ]
    refine ((ContinuousOn.div (continuousOn_const.mul (continuousOn_id.pow 2))
      ((continuousOn_const.add continuousOn_id).pow 2) (fun x hx => ?_)).add
      (Real.continuous_sqrt.continuousOn.div_const 12)).sub continuousOn_id
    simp only [mem_Icc] at hx
    have : 0 < 1 + x := by linarith
    exact pow_ne_zero 2 (ne_of_gt this)
  have hsteady : ∀ k, 0 < k → φ k = 0 →
      IsDiamondPath (fun w _ => (1 / 2) * w / (1 + 1 / 2)) diamondEx97f diamondEx97fp 0
        (fun _ => k) := by
    intro k hk h0
    rw [equation_9_9]
    refine ⟨hk, ?_⟩
    rw [diamond_ex97_wage hk]
    simp only [hφ] at h0
    have : (1 + k) ≠ 0 := by linarith
    field_simp
    field_simp at h0
    linarith
  have s1 : Real.sqrt (1 / 10000) = 1 / 100 := by
    rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have s2 : Real.sqrt (1 / 16) = 1 / 4 := by
    rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have s3 : Real.sqrt 9 = 3 := by
    rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have v1 : 0 < φ (1 / 10000) := by simp only [hφ, s1]; norm_num
  have v2 : φ (1 / 16) < 0 := by simp only [hφ, s2]; norm_num
  have v3 : 0 < φ 1 := by simp only [hφ, Real.sqrt_one]; norm_num
  have v4 : φ 9 < 0 := by simp only [hφ, s3]; norm_num
  obtain ⟨k₁, hk₁, e₁⟩ := intermediate_value_Ioo' (by norm_num : (1 / 10000 : ℝ) ≤ 1 / 16)
    (hcont _ _ (by norm_num)) ⟨v2, v1⟩
  obtain ⟨k₂, hk₂, e₂⟩ := intermediate_value_Ioo (by norm_num : (1 / 16 : ℝ) ≤ 1)
    (hcont _ _ (by norm_num)) ⟨v2, v3⟩
  obtain ⟨k₃, hk₃, e₃⟩ := intermediate_value_Ioo' (by norm_num : (1 : ℝ) ≤ 9)
    (hcont _ _ (by norm_num)) ⟨v4, v3⟩
  refine ⟨k₁, k₂, k₃, by linarith [hk₁.1], by linarith [hk₁.2, hk₂.1],
    by linarith [hk₂.2, hk₃.1], hsteady _ (by linarith [hk₁.1]) e₁,
    hsteady _ (by linarith [hk₂.1]) e₂, hsteady _ (by linarith [hk₃.1]) e₃⟩

end Acemoglu.OverlappingGenerations

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Overaccumulation and Pareto optimality (Acemoglu §9.4)

Acemoglu, *Introduction to Modern Economic Growth*, §9.4, MS pp. 355–358. The baseline
two-period overlapping-generations economy with full depreciation (`δ = 1`), population growth
`n` and per-capita technology `f`, so that `R = f′(k)` and `w = f(k) − kf′(k)`.

* The per-capita resource constraint `f(k(t)) = (1+n)k(t+1) + c₁(t) + c₂(t)/(1+n)` from the
  aggregate one (`overaccum_resource_per_capita`).
* The social planner, maximising `Σ β_Sᵗ [u(c₁(t)) + βu(c₂(t+1))]`:
  - the perturbations used are feasible and change the planner's objective by one or two terms
    (`overaccum_intertemporal_feasible`, `overaccum_intertemporal_welfare`,
    `overaccum_intergenerational_feasible`, `overaccum_intergenerational_welfare`);
  - its intertemporal first-order condition `u′(c₁(t)) = βf′(k(t+1))u′(c₂(t+1))`, the
    individual Euler equation (9.5) (`overaccum_planner_euler`);
  - its intergenerational first-order condition `β_S u′(c₁(t)) = β(1+n)u′(c₂(t))`
    (`overaccum_planner_intergenerational`);
  - in a planner steady state `β_S f′(k^S) = 1 + n` (`overaccum_planner_steady_state`), a
    condition on `f`, `n`, `β_S` only; such a `k^S` exists and is unique
    (`overaccum_planner_steady_exists`, `overaccum_planner_steady_unique`).
* Steady-state consumption `c* = f(k*) − (1+n)k*`, its derivative `f′(k*) − (1+n)`
  (`overaccum_steady_consumption_hasDerivAt`); the golden rule `f′(k_gold) = 1+n`;
  `k* > k_gold ⇔ r* < n` (`overaccum_inefficient_iff`).
* Proposition 9.6 with Acemoglu's perturbation, using the **exact** consumption change
  `Δc(t) = (1+n)Δk − [f(k*) − f(k* − Δk)]` (`proposition_9_6`, positivity
  `overaccum_delta_c_pos`). The printed `Δc(t) = −(f′(k* − Δk) − (1+n))Δk` is only a lower
  bound (`overaccum_delta_c_ge_printed`) and is never exact under strict concavity
  (`proposition_9_6_delta_c_printed_false`).
* Proposition 9.6, second construction (move straight to `k_gold`), from Miao's
  `op_dynamic_inefficiency` (`proposition_9_6_golden_rule`).
* Exercise 9.8(2): with log utility and `f(k) = k^α`, the steady state has
  `R* = α(1+n)(1+β)/(β(1−α))`, and it is dynamically inefficient iff `α < β/(1+2β)`
  (`exercise_9_8_2`).

Not formalised: convergence of the planner's path to `k^S` (the book's "it can be shown"; no
existence theorem for the planner's problem is proved here, so the first-order conditions are
necessary conditions for an optimum assumed to exist).
-/

namespace Acemoglu.OverlappingGenerations

open Filter Topology

section Resource

/-- Acemoglu, §9.4, MS p. 355: dividing `F(K(t), L(t)) = K(t+1) + L(t)c₁(t) + L(t−1)c₂(t)` by
`L(t)`, with `L(t) = (1+n)L(t−1)`, `L(t+1) = (1+n)L(t)` and `F(K, L) = Lf(K/L)`, gives
`f(k(t)) = (1+n)k(t+1) + c₁(t) + c₂(t)/(1+n)`. -/
theorem overaccum_resource_per_capita {f : ℝ → ℝ} {n K K' L Lm L' c1 c2 : ℝ} (hn : 0 < 1 + n)
    (hLm : 0 < Lm) (hL : L = (1 + n) * Lm) (hL' : L' = (1 + n) * L)
    (h : L * f (K / L) = K' + L * c1 + Lm * c2) :
    f (K / L) = (1 + n) * (K' / L') + c1 + c2 / (1 + n) := by
  have hL0 : 0 < L := by rw [hL]; positivity
  subst hL'
  subst hL
  field_simp
  field_simp at h
  linarith

end Resource

section Planner

/-- A feasible allocation of the baseline economy (Acemoglu, MS p. 355): capital `k(t) ≥ 0`,
consumption of the young `c₁(t) > 0` and of the old `c₂(t) > 0`, and the per-capita resource
constraint `f(k(t)) = (1+n)k(t+1) + c₁(t) + c₂(t)/(1+n)`. -/
def OveraccumFeasible (f : ℝ → ℝ) (n : ℝ) (k c1 c2 : ℕ → ℝ) : Prop :=
  ∀ t, 0 ≤ k t ∧ 0 < c1 t ∧ 0 < c2 t ∧ f (k t) = (1 + n) * k (t + 1) + c1 t + c2 t / (1 + n)

/-- The planner's weighted utility of generation `t`, `β_Sᵗ (u(c₁(t)) + βu(c₂(t+1)))`
(Acemoglu, MS p. 355). -/
noncomputable def overaccumWelfare (u : ℝ → ℝ) (β βS : ℝ) (c1 c2 : ℕ → ℝ) (t : ℕ) : ℝ :=
  βS ^ t * (u (c1 t) + β * u (c2 (t + 1)))

/-- A planner optimum (Acemoglu, MS p. 355): a feasible allocation with summable weighted
utilities whose sum is at least that of any feasible allocation with the same initial capital and
the same consumption of the initial old (who are not in the objective). -/
def OveraccumPlannerOptimal (u f : ℝ → ℝ) (β βS n : ℝ) (k c1 c2 : ℕ → ℝ) : Prop :=
  OveraccumFeasible f n k c1 c2 ∧ Summable (overaccumWelfare u β βS c1 c2) ∧
    ∀ k' c1' c2' : ℕ → ℝ, OveraccumFeasible f n k' c1' c2' → k' 0 = k 0 → c2' 0 = c2 0 →
      Summable (overaccumWelfare u β βS c1' c2') →
        ∑' s, overaccumWelfare u β βS c1' c2' s ≤ ∑' s, overaccumWelfare u β βS c1 c2 s

/-- The intertemporal perturbation of generation `t`: `c₁(t) − ε`, capital `k(t+1) + ε/(1+n)`,
and the extra output `f(k(t+1) + ε/(1+n)) − f(k(t+1))` given to the old at `t+1`. -/
noncomputable def overaccumPertK (k : ℕ → ℝ) (n ε : ℝ) (t : ℕ) : ℕ → ℝ :=
  fun s => if s = t + 1 then k (t + 1) + ε / (1 + n) else k s

/-- The perturbed young consumption, `c₁(t) − ε` at date `t`. -/
def overaccumPertC1 (c1 : ℕ → ℝ) (ε : ℝ) (t : ℕ) : ℕ → ℝ :=
  fun s => if s = t then c1 t - ε else c1 s

/-- The perturbed old consumption at `t + 1`. -/
noncomputable def overaccumPertC2 (f : ℝ → ℝ) (k c2 : ℕ → ℝ) (n ε : ℝ) (t : ℕ) : ℕ → ℝ :=
  fun s => if s = t + 1 then c2 (t + 1) + (1 + n) * (f (k (t + 1) + ε / (1 + n)) - f (k (t + 1)))
    else c2 s

/-- Generation `t`'s utility along the intertemporal perturbation. -/
noncomputable def overaccumPhi (u f : ℝ → ℝ) (β n : ℝ) (k c1 c2 : ℕ → ℝ) (t : ℕ) (ε : ℝ) : ℝ :=
  u (c1 t - ε) + β * u (c2 (t + 1) + (1 + n) * (f (k (t + 1) + ε / (1 + n)) - f (k (t + 1))))

/-- The intertemporal perturbation satisfies every resource constraint. -/
theorem overaccum_intertemporal_feasible {f : ℝ → ℝ} {n ε : ℝ} {k c1 c2 : ℕ → ℝ} (t : ℕ)
    (hn : 0 < 1 + n) (hres : ∀ s, f (k s) = (1 + n) * k (s + 1) + c1 s + c2 s / (1 + n)) (s : ℕ) :
    f (overaccumPertK k n ε t s) = (1 + n) * overaccumPertK k n ε t (s + 1) +
      overaccumPertC1 c1 ε t s + overaccumPertC2 f k c2 n ε t s / (1 + n) := by
  unfold overaccumPertK overaccumPertC1 overaccumPertC2
  by_cases h1 : s = t
  · subst h1
    have h := hres s
    simp only [show s ≠ s + 1 by omega, ↓reduceIte]
    field_simp
    field_simp at h
    linarith
  · by_cases h2 : s = t + 1
    · subst h2
      have h := hres (t + 1)
      simp only [h1, ↓reduceIte, show t + 1 + 1 ≠ t + 1 by omega]
      field_simp
      field_simp at h
      linarith
    · simp only [h1, h2, ↓reduceIte, show s + 1 ≠ t + 1 by omega]
      exact hres s

/-- The intertemporal perturbation changes only generation `t`'s term of the planner's
objective, by `β_Sᵗ (φ(ε) − φ(0))`. -/
theorem overaccum_intertemporal_welfare {u f : ℝ → ℝ} {β βS n ε : ℝ} {k c1 c2 : ℕ → ℝ}
    (t : ℕ) :
    overaccumWelfare u β βS (overaccumPertC1 c1 ε t) (overaccumPertC2 f k c2 n ε t) =
      fun s => overaccumWelfare u β βS c1 c2 s + if s = t then
        βS ^ t * (overaccumPhi u f β n k c1 c2 t ε - overaccumPhi u f β n k c1 c2 t 0) else 0 := by
  funext s
  unfold overaccumWelfare overaccumPertC1 overaccumPertC2 overaccumPhi
  by_cases h : s = t
  · subst h
    simp only [↓reduceIte, zero_div, add_zero, sub_zero, sub_self, mul_zero]
    ring
  · simp only [h, ↓reduceIte, show s + 1 ≠ t + 1 by omega, add_zero]

/-- The intergenerational perturbation at date `m + 1`: `c₁(m+1) − ε`, `c₂(m+1) + (1+n)ε`. -/
def overaccumShiftC1 (c1 : ℕ → ℝ) (ε : ℝ) (m : ℕ) : ℕ → ℝ :=
  fun s => if s = m + 1 then c1 (m + 1) - ε else c1 s

/-- The perturbed old consumption, `c₂(m+1) + (1+n)ε` at date `m + 1`. -/
def overaccumShiftC2 (c2 : ℕ → ℝ) (n ε : ℝ) (m : ℕ) : ℕ → ℝ :=
  fun s => if s = m + 1 then c2 (m + 1) + (1 + n) * ε else c2 s

/-- The combined change of generations `m` and `m + 1` along the intergenerational
perturbation, divided by `β_Sᵐ`. -/
noncomputable def overaccumPsi (u : ℝ → ℝ) (β βS n : ℝ) (c1 c2 : ℕ → ℝ) (m : ℕ) (ε : ℝ) : ℝ :=
  β * (u (c2 (m + 1) + (1 + n) * ε) - u (c2 (m + 1))) + βS * (u (c1 (m + 1) - ε) - u (c1 (m + 1)))

/-- The intergenerational perturbation satisfies every resource constraint. -/
theorem overaccum_intergenerational_feasible {f : ℝ → ℝ} {n ε : ℝ} {k c1 c2 : ℕ → ℝ} (m : ℕ)
    (hn : 0 < 1 + n) (hres : ∀ s, f (k s) = (1 + n) * k (s + 1) + c1 s + c2 s / (1 + n)) (s : ℕ) :
    f (k s) = (1 + n) * k (s + 1) + overaccumShiftC1 c1 ε m s +
      overaccumShiftC2 c2 n ε m s / (1 + n) := by
  unfold overaccumShiftC1 overaccumShiftC2
  by_cases h : s = m + 1
  · subst h
    have h := hres (m + 1)
    simp only [↓reduceIte]
    field_simp
    field_simp at h
    linarith
  · simp only [h, ↓reduceIte]
    exact hres s

/-- The intergenerational perturbation changes the planner's objective by `β_Sᵐ ψ(ε)`, spread
over generations `m` and `m + 1`. -/
theorem overaccum_intergenerational_welfare {u : ℝ → ℝ} {β βS n ε : ℝ} {c1 c2 : ℕ → ℝ}
    (m : ℕ) :
    overaccumWelfare u β βS (overaccumShiftC1 c1 ε m) (overaccumShiftC2 c2 n ε m) =
      fun s => overaccumWelfare u β βS c1 c2 s +
        ((if s = m then βS ^ m * (β * (u (c2 (m + 1) + (1 + n) * ε) - u (c2 (m + 1)))) else 0) +
          if s = m + 1 then βS ^ (m + 1) * (u (c1 (m + 1) - ε) - u (c1 (m + 1))) else 0) := by
  funext s
  unfold overaccumWelfare overaccumShiftC1 overaccumShiftC2
  by_cases h : s = m
  · subst h
    simp only [↓reduceIte, show s ≠ s + 1 by omega, ↓reduceIte, add_zero]
    ring
  · by_cases h' : s = m + 1
    · subst h'
      simp only [↓reduceIte, h, ↓reduceIte, show m + 1 + 1 ≠ m + 1 by omega, zero_add]
      ring
    · simp only [h, h', ↓reduceIte, show s + 1 ≠ m + 1 by omega, add_zero]

/-- Acemoglu, §9.4, MS p. 355: the planner's first-order condition
`u′(c₁(t)) = βf′(k(t+1))u′(c₂(t+1))`, identical to the individual Euler equation (9.5) since
`R(t+1) = f′(k(t+1))`. Necessary at a planner optimum with `k(t+1) > 0`. -/
theorem overaccum_planner_euler {u up f : ℝ → ℝ} {β βS n fpk : ℝ} {k c1 c2 : ℕ → ℝ} (t : ℕ)
    (hn : 0 < 1 + n) (hβS : 0 < βS) (hopt : OveraccumPlannerOptimal u f β βS n k c1 c2)
    (hk : 0 < k (t + 1)) (hu1 : HasDerivAt u (up (c1 t)) (c1 t))
    (hu2 : HasDerivAt u (up (c2 (t + 1))) (c2 (t + 1))) (hf : HasDerivAt f fpk (k (t + 1))) :
    up (c1 t) = β * fpk * up (c2 (t + 1)) := by
  obtain ⟨hfeas, hsum, hmax⟩ := hopt
  set φ := overaccumPhi u f β n k c1 c2 t with hφ
  -- the derivative of `φ` at `0`
  have hin : HasDerivAt (fun ε : ℝ => k (t + 1) + ε / (1 + n)) (1 / (1 + n)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).div_const (1 + n)).const_add (k (t + 1))
  have hfin : HasDerivAt (fun ε : ℝ => f (k (t + 1) + ε / (1 + n))) (fpk * (1 / (1 + n))) 0 :=
    hf.comp_of_eq 0 hin (by simp)
  have hc2 : HasDerivAt (fun ε : ℝ => c2 (t + 1) + (1 + n) * (f (k (t + 1) + ε / (1 + n)) -
      f (k (t + 1)))) ((1 + n) * (fpk * (1 / (1 + n)))) 0 :=
    ((hfin.sub_const _).const_mul (1 + n)).const_add _
  have hu2' := hu2.comp_of_eq 0 hc2 (by simp)
  have hc1 : HasDerivAt (fun ε : ℝ => c1 t - ε) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub (c1 t)
  have hu1' := hu1.comp_of_eq 0 hc1 (by simp)
  have hφd : HasDerivAt φ (up (c1 t) * (-1) +
      β * (up (c2 (t + 1)) * ((1 + n) * (fpk * (1 / (1 + n)))))) 0 :=
    hu1'.add (hu2'.const_mul β)
  -- `0` is a local maximum of `φ`
  have hloc : IsLocalMax φ 0 := by
    have hcont : ContinuousAt (fun ε : ℝ => c2 (t + 1) + (1 + n) * (f (k (t + 1) + ε / (1 + n)) -
        f (k (t + 1)))) 0 := hc2.continuousAt
    have e1 : ∀ᶠ ε in 𝓝 (0 : ℝ), (0 : ℝ) < c2 (t + 1) + (1 + n) *
        (f (k (t + 1) + ε / (1 + n)) - f (k (t + 1))) :=
      hcont.eventually (lt_mem_nhds (by simpa using (hfeas (t + 1)).2.2.1))
    have e2 : ∀ᶠ ε in 𝓝 (0 : ℝ), (0 : ℝ) < k (t + 1) + ε / (1 + n) :=
      hin.continuousAt.eventually (lt_mem_nhds (by simpa using hk))
    have e3 : ∀ᶠ ε in 𝓝 (0 : ℝ), ε < c1 t := eventually_lt_nhds (hfeas t).2.1
    filter_upwards [e1, e2, e3] with ε h1 h2 h3
    have hfe : OveraccumFeasible f n (overaccumPertK k n ε t) (overaccumPertC1 c1 ε t)
        (overaccumPertC2 f k c2 n ε t) := by
      intro s
      refine ⟨?_, ?_, ?_, overaccum_intertemporal_feasible t hn (fun s => (hfeas s).2.2.2) s⟩
      · unfold overaccumPertK
        split_ifs
        · exact h2.le
        · exact (hfeas s).1
      · unfold overaccumPertC1
        split_ifs
        · linarith
        · exact (hfeas s).2.1
      · unfold overaccumPertC2
        split_ifs
        · exact h1
        · exact (hfeas s).2.2.1
    have hW := overaccum_intertemporal_welfare (u := u) (β := β) (βS := βS) (n := n) (ε := ε)
      (k := k) (c1 := c1) (c2 := c2) (f := f) t
    have hsum' : Summable (overaccumWelfare u β βS (overaccumPertC1 c1 ε t)
        (overaccumPertC2 f k c2 n ε t)) := by
      rw [hW]; exact hsum.add (hasSum_ite_eq t _).summable
    have hle := hmax _ _ _ hfe (by simp [overaccumPertK]) (by simp [overaccumPertC2]) hsum'
    rw [hW, hsum.tsum_add (hasSum_ite_eq t _).summable,
      tsum_ite_eq t (fun _ => βS ^ t * (φ ε - φ 0))] at hle
    have hpos : 0 < βS ^ t := pow_pos hβS t
    have : βS ^ t * (φ ε - φ 0) ≤ 0 := by linarith
    have : φ ε - φ 0 ≤ 0 := by
      by_contra hc
      push Not at hc
      have := mul_pos hpos hc
      linarith
    linarith
  have h0 := hloc.hasDerivAt_eq_zero hφd
  have hn' : (1 + n) ≠ 0 := hn.ne'
  field_simp at h0
  linarith

/-- Acemoglu, §9.4, MS p. 355–356: the planner's intergenerational first-order condition at a
date `m + 1 ≥ 1`, from moving `ε` of consumption from the young to the old at that date:
`β_S u′(c₁(m+1)) = β(1+n)u′(c₂(m+1))`. -/
theorem overaccum_planner_intergenerational {u up f : ℝ → ℝ} {β βS n : ℝ} {k c1 c2 : ℕ → ℝ}
    (m : ℕ) (hn : 0 < 1 + n) (hβS : 0 < βS) (hopt : OveraccumPlannerOptimal u f β βS n k c1 c2)
    (hu1 : HasDerivAt u (up (c1 (m + 1))) (c1 (m + 1)))
    (hu2 : HasDerivAt u (up (c2 (m + 1))) (c2 (m + 1))) :
    βS * up (c1 (m + 1)) = β * (1 + n) * up (c2 (m + 1)) := by
  obtain ⟨hfeas, hsum, hmax⟩ := hopt
  set ψ := overaccumPsi u β βS n c1 c2 m with hψ
  have hc2 : HasDerivAt (fun ε : ℝ => c2 (m + 1) + (1 + n) * ε) (1 + n) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (1 + n)).const_add (c2 (m + 1))
  have hc1 : HasDerivAt (fun ε : ℝ => c1 (m + 1) - ε) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub (c1 (m + 1))
  have hd2 := hu2.comp_of_eq 0 hc2 (by simp)
  have hd1 := hu1.comp_of_eq 0 hc1 (by simp)
  have hψd : HasDerivAt ψ (β * (up (c2 (m + 1)) * (1 + n)) + βS * (up (c1 (m + 1)) * (-1))) 0 :=
    ((hd2.sub_const (u (c2 (m + 1)))).const_mul β).add
      ((hd1.sub_const (u (c1 (m + 1)))).const_mul βS)
  have hloc : IsLocalMax ψ 0 := by
    have e1 : ∀ᶠ ε in 𝓝 (0 : ℝ), (0 : ℝ) < c2 (m + 1) + (1 + n) * ε :=
      hc2.continuousAt.eventually (lt_mem_nhds (by simpa using (hfeas (m + 1)).2.2.1))
    have e2 : ∀ᶠ ε in 𝓝 (0 : ℝ), ε < c1 (m + 1) := eventually_lt_nhds (hfeas (m + 1)).2.1
    filter_upwards [e1, e2] with ε h1 h2
    have hfe : OveraccumFeasible f n k (overaccumShiftC1 c1 ε m) (overaccumShiftC2 c2 n ε m) := by
      intro s
      refine ⟨(hfeas s).1, ?_, ?_,
        overaccum_intergenerational_feasible m hn (fun s => (hfeas s).2.2.2) s⟩
      · unfold overaccumShiftC1
        split_ifs
        · linarith
        · exact (hfeas s).2.1
      · unfold overaccumShiftC2
        split_ifs
        · exact h1
        · exact (hfeas s).2.2.1
    have hW := overaccum_intergenerational_welfare (u := u) (β := β) (βS := βS) (n := n)
      (ε := ε) (c1 := c1) (c2 := c2) m
    have hs1 := (hasSum_ite_eq m (βS ^ m * (β * (u (c2 (m + 1) + (1 + n) * ε) -
      u (c2 (m + 1)))))).summable
    have hs2 := (hasSum_ite_eq (m + 1) (βS ^ (m + 1) * (u (c1 (m + 1) - ε) -
      u (c1 (m + 1))))).summable
    have hsum' : Summable (overaccumWelfare u β βS (overaccumShiftC1 c1 ε m)
        (overaccumShiftC2 c2 n ε m)) := by
      rw [hW]; exact hsum.add (hs1.add hs2)
    have hle := hmax _ _ _ hfe rfl (by simp [overaccumShiftC2]) hsum'
    rw [hW, hsum.tsum_add (hs1.add hs2), hs1.tsum_add hs2, tsum_ite_eq, tsum_ite_eq] at hle
    have hpos : 0 < βS ^ m := pow_pos hβS m
    have e : βS ^ m * (β * (u (c2 (m + 1) + (1 + n) * ε) - u (c2 (m + 1)))) +
        βS ^ (m + 1) * (u (c1 (m + 1) - ε) - u (c1 (m + 1))) = βS ^ m * ψ ε := by
      rw [hψ, overaccumPsi, pow_succ]; ring
    have : βS ^ m * ψ ε ≤ 0 := by linarith
    have hψ0 : ψ 0 = 0 := by simp [hψ, overaccumPsi]
    rw [hψ0]
    by_contra hc
    push Not at hc
    have := mul_pos hpos hc
    linarith
  have h0 := hloc.hasDerivAt_eq_zero hψd
  linarith

/-- Acemoglu, §9.4, MS p. 356: in a planner steady state (`c₁`, `c₂`, `k` constant) where both
first-order conditions hold, `β_S f′(k^S) = 1 + n`. The condition involves neither `u` nor `β`. -/
theorem overaccum_planner_steady_state {β βS n fpS u1 u2 : ℝ} (hβ : 0 < β) (hu2 : 0 < u2)
    (heuler : u1 = β * fpS * u2) (hinter : βS * u1 = β * (1 + n) * u2) :
    βS * fpS = 1 + n := by
  have h : β * u2 * (βS * fpS) = β * u2 * (1 + n) := by
    rw [heuler] at hinter; linarith
  have hne : β * u2 ≠ 0 := (mul_pos hβ hu2).ne'
  exact mul_left_cancel₀ hne h

/-- A planner optimum that is a steady state from date `1` on satisfies `β_S f′(k^S) = 1 + n`
(Acemoglu, MS p. 356). -/
theorem overaccum_planner_optimum_steady {u up f : ℝ → ℝ} {β βS n fpS kS : ℝ} {k c1 c2 : ℕ → ℝ}
    (hn : 0 < 1 + n) (hβ : 0 < β) (hβS : 0 < βS)
    (hopt : OveraccumPlannerOptimal u f β βS n k c1 c2) (hkS : 0 < kS)
    (hk : ∀ t, k (t + 1) = kS) (hc1 : ∀ t, c1 (t + 1) = c1 1) (hc2 : ∀ t, c2 (t + 1) = c2 1)
    (hu1 : HasDerivAt u (up (c1 1)) (c1 1)) (hu2 : HasDerivAt u (up (c2 1)) (c2 1))
    (hup : 0 < up (c2 1)) (hf : HasDerivAt f fpS kS) :
    βS * fpS = 1 + n := by
  have he := overaccum_planner_euler 1 hn hβS hopt (by rw [hk]; exact hkS)
    (by rw [hc1 0]; exact hu1) (by rw [hc2 1]; exact hu2) (by rw [hk]; exact hf)
  have hi := overaccum_planner_intergenerational 0 hn hβS hopt hu1 hu2
  rw [hc1 0, hc2 1] at he
  exact overaccum_planner_steady_state hβ hup he hi

/-- The planner's steady state `β_S f′(k^S) = 1 + n` exists when `f′` is continuous,
`f′(0+) = ∞` and `f′(∞) = 0`; from Miao's `op_golden_rule_exists`. -/
theorem overaccum_planner_steady_exists {fp : ℝ → ℝ} {βS n : ℝ} (hβS : 0 < βS) (hn : 0 < 1 + n)
    (hfpc : ContinuousOn fp (Set.Ioi 0)) (hinada : Tendsto fp (𝓝[>] 0) atTop)
    (hinf : Tendsto fp atTop (𝓝 0)) : ∃ kS, 0 < kS ∧ βS * fp kS = 1 + n := by
  obtain ⟨kS, hkS, h⟩ := Miao.OverlappingGenerations.op_golden_rule_exists
    (gn := 1 + (1 + n) / βS) (by have := div_pos hn hβS; linarith) hfpc hinada hinf
  refine ⟨kS, hkS, ?_⟩
  rw [h]
  field_simp
  ring

/-- The planner's steady state is unique when `f′` is strictly decreasing. -/
theorem overaccum_planner_steady_unique {fp : ℝ → ℝ} {βS n k1 k2 : ℝ} (hβS : 0 < βS)
    (hanti : StrictAntiOn fp (Set.Ioi 0)) (hk1 : 0 < k1) (hk2 : 0 < k2)
    (h1 : βS * fp k1 = 1 + n) (h2 : βS * fp k2 = 1 + n) : k1 = k2 :=
  hanti.injOn hk1 hk2 (mul_left_cancel₀ hβS.ne' (h1.trans h2.symm))

end Planner

section GoldenRule

/-- Acemoglu, §9.4, MS p. 356: steady-state consumption `c*(k) = f(k) − (1+n)k` has derivative
`∂c*/∂k* = f′(k*) − (1+n)`. -/
theorem overaccum_steady_consumption_hasDerivAt {f : ℝ → ℝ} {n fpk k : ℝ}
    (hf : HasDerivAt f fpk k) :
    HasDerivAt (fun x => f x - (1 + n) * x) (fpk - (1 + n)) k := by
  have h := hf.sub ((hasDerivAt_id' k).const_mul (1 + n))
  rw [mul_one] at h
  exact h

/-- Acemoglu, §9.4, MS p. 356: in a steady state `f(k*) − (1+n)k* = c₁* + c₂*/(1+n)`. -/
theorem overaccum_steady_consumption {f : ℝ → ℝ} {n k c1 c2 : ℝ}
    (h : f k = (1 + n) * k + c1 + c2 / (1 + n)) : f k - (1 + n) * k = c1 + c2 / (1 + n) := by
  linarith

/-- Acemoglu, §9.4, MS p. 356: with `f′` strictly decreasing and `f′(k_gold) = 1 + n`,
`k* > k_gold` iff `∂c*/∂k* < 0` iff `r* = R* − 1 < n` (dynamic inefficiency). -/
theorem overaccum_inefficient_iff {fp : ℝ → ℝ} {n kstar kG : ℝ}
    (hanti : StrictAntiOn fp (Set.Ioi 0)) (hks : 0 < kstar) (hkG : 0 < kG) (hG : fp kG = 1 + n) :
    (kG < kstar ↔ fp kstar - (1 + n) < 0) ∧ (kG < kstar ↔ fp kstar - 1 < n) := by
  have h : kG < kstar ↔ fp kstar < fp kG := (hanti.lt_iff_gt hks hkG).symm
  rw [hG] at h
  constructor
  · rw [h]; constructor <;> intro h' <;> linarith
  · rw [h]; constructor <;> intro h' <;> linarith

end GoldenRule

section Proposition96

/-- The exact consumption change of Acemoglu's perturbation (MS p. 357): `(1+n)Δk` at `T`,
`(1+n)Δk − [f(k*) − f(k* − Δk)]` afterwards (indexing `T = 0`). -/
noncomputable def overaccumDeltaC (f : ℝ → ℝ) (n kstar Δk : ℝ) (t : ℕ) : ℝ :=
  if t = 0 then (1 + n) * Δk else (1 + n) * Δk - (f kstar - f (kstar - Δk))

/-- For `0 < Δk ≤ k* − k_gold` the exact consumption change after `T` is positive: by strict
concavity the chord slope of `f` on `[k* − Δk, k*]` is below `f′(k_gold) = 1 + n`. -/
theorem overaccum_delta_c_pos {f : ℝ → ℝ} {n kstar kG Δk : ℝ}
    (hconc : StrictConcaveOn ℝ (Set.Ici 0) f) (hkG : 0 ≤ kG) (hfG : HasDerivAt f (1 + n) kG)
    (hΔ : 0 < Δk) (hΔle : Δk ≤ kstar - kG) :
    f kstar - f (kstar - Δk) < (1 + n) * Δk := by
  have hks : kG < kstar := by linarith
  have htan := Miao.OverlappingGenerations.op_strictConcave_tangent hconc
    (Set.mem_Ici.2 hkG) (Set.mem_Ici.2 (by linarith : (0 : ℝ) ≤ kstar)) hks.ne' hfG
  rcases eq_or_lt_of_le hΔle with he | hlt
  · have : kstar - Δk = kG := by linarith
    rw [this, he]; linarith
  · have hsl := hconc.concaveOn.slope_anti_adjacent (Set.mem_Ici.2 hkG)
      (Set.mem_Ici.2 (by linarith : (0 : ℝ) ≤ kstar)) (by linarith : kG < kstar - Δk)
      (by linarith : kstar - Δk < kstar)
    have e1 : kstar - (kstar - Δk) = Δk := by ring
    rw [e1] at hsl
    have hpos1 : 0 < kstar - Δk - kG := by linarith
    rw [div_le_div_iff₀ hΔ hpos1] at hsl
    -- `f(k*−Δk) − f(k_gold) ≥` the chord through `k_gold` and `k*`
    have hcomb : (f kstar - f kG) * (kstar - Δk - kG) ≤ (f (kstar - Δk) - f kG) * (kstar - kG) := by
      nlinarith
    have hchord : f kstar - f kG < (1 + n) * (kstar - kG) := by linarith
    nlinarith

/-- Acemoglu, Proposition 9.6, MS p. 357: if the competitive steady state is dynamically
inefficient (`k* > k_gold`, i.e. `r* < n`), lowering next period's capital to `k* − Δk`
(`0 < Δk ≤ k* − k_gold`) and staying there is feasible and, with the exact consumption changes
`Δc(t)` (`overaccumDeltaC`) split between the young (`Δc/2`) and the old (`(1+n)Δc/2`), makes the
current old and every generation strictly better off. -/
theorem proposition_9_6 {u f : ℝ → ℝ} {β n kstar kG c1s c2s Δk : ℝ} (hn : 0 < 1 + n)
    (hβ : 0 ≤ β) (hconc : StrictConcaveOn ℝ (Set.Ici 0) f) (hkG : 0 ≤ kG)
    (hfG : HasDerivAt f (1 + n) kG) (hc1 : 0 < c1s) (hc2 : 0 < c2s)
    (hss : f kstar = (1 + n) * kstar + c1s + c2s / (1 + n)) (hu : StrictMonoOn u (Set.Ioi 0))
    (hΔ : 0 < Δk) (hΔle : Δk ≤ kstar - kG) :
    let k : ℕ → ℝ := fun t => if t = 0 then kstar else kstar - Δk
    let c1 : ℕ → ℝ := fun t => c1s + overaccumDeltaC f n kstar Δk t / 2
    let c2 : ℕ → ℝ := fun t => c2s + (1 + n) * overaccumDeltaC f n kstar Δk t / 2
    OveraccumFeasible f n k c1 c2 ∧ k 0 = kstar ∧ c2s < c2 0 ∧
      ∀ t, u c1s + β * u c2s < u (c1 t) + β * u (c2 (t + 1)) := by
  intro k c1 c2
  have hD : ∀ t, 0 < overaccumDeltaC f n kstar Δk t := by
    intro t
    unfold overaccumDeltaC
    split_ifs
    · positivity
    · linarith [overaccum_delta_c_pos hconc hkG hfG hΔ hΔle]
  have hc1t : ∀ t, c1s < c1 t := fun t => by
    have := hD t; simp only [c1]; linarith
  have hc2t : ∀ t, c2s < c2 t := fun t => by
    have := mul_pos hn (hD t); simp only [c2]; linarith
  refine ⟨?_, rfl, hc2t 0, fun t => ?_⟩
  · intro t
    refine ⟨?_, lt_trans hc1 (hc1t t), lt_trans hc2 (hc2t t), ?_⟩
    · simp only [k]; split_ifs <;> linarith
    · simp only [k, c1, c2, overaccumDeltaC, Nat.add_one_ne_zero, ↓reduceIte]
      rcases t with _ | t
      · simp only [↓reduceIte]
        field_simp
        field_simp at hss
        linarith
      · simp only [Nat.add_one_ne_zero, ↓reduceIte]
        field_simp
        field_simp at hss
        linarith
  · have h1 := hu (show c1s ∈ Set.Ioi 0 from hc1) (show c1 t ∈ Set.Ioi 0 from
      lt_trans hc1 (hc1t t)) (hc1t t)
    have h2 := hu (show c2s ∈ Set.Ioi 0 from hc2) (show c2 (t + 1) ∈ Set.Ioi 0 from
      lt_trans hc2 (hc2t (t + 1))) (hc2t (t + 1))
    nlinarith

/-- The printed `Δc(t) = −(f′(k* − Δk) − (1+n))Δk` (MS p. 357) is a lower bound for the exact
change `(1+n)Δk − [f(k*) − f(k* − Δk)]` when `f` is concave. -/
theorem overaccum_delta_c_ge_printed {f : ℝ → ℝ} {n kstar Δk fpd : ℝ}
    (hconc : ConcaveOn ℝ (Set.Ici 0) f) (hk : 0 ≤ kstar - Δk) (hΔ : 0 ≤ Δk)
    (hfd : HasDerivAt f fpd (kstar - Δk)) :
    -(fpd - (1 + n)) * Δk ≤ (1 + n) * Δk - (f kstar - f (kstar - Δk)) := by
  have := Miao.OverlappingGenerations.op_concave_tangent hconc (Set.mem_Ici.2 hk)
    (Set.mem_Ici.2 (by linarith : (0 : ℝ) ≤ kstar)) hfd
  have e : kstar - (kstar - Δk) = Δk := by ring
  rw [e] at this
  nlinarith

/-- **Correction** (Acemoglu, MS p. 357): under strict concavity the printed consumption change
`Δc(t) = −(f′(k* − Δk) − (1+n))Δk` for `t > T` is never the exact change
`(1+n)Δk − [f(k*) − f(k* − Δk)]` of the perturbation (it is a mean-value approximation and
strictly understates the gain). -/
theorem proposition_9_6_delta_c_printed_false {f : ℝ → ℝ} {n kstar Δk fpd : ℝ}
    (hconc : StrictConcaveOn ℝ (Set.Ici 0) f) (hk : 0 ≤ kstar - Δk) (hΔ : 0 < Δk)
    (hfd : HasDerivAt f fpd (kstar - Δk)) :
    ¬ ((1 + n) * Δk - (f kstar - f (kstar - Δk)) = -(fpd - (1 + n)) * Δk) := by
  have := Miao.OverlappingGenerations.op_strictConcave_tangent hconc (Set.mem_Ici.2 hk)
    (Set.mem_Ici.2 (by linarith : (0 : ℝ) ≤ kstar)) (by linarith : kstar ≠ kstar - Δk) hfd
  have e : kstar - (kstar - Δk) = Δk := by ring
  rw [e] at this
  intro h
  nlinarith

/-- Acemoglu, Proposition 9.6, MS p. 357, by Miao's construction (`op_dynamic_inefficiency`,
which has no depreciation; here `f_Miao(k) = f(k) − k` and `g_n = 1 + n`): if `k* > k_gold`,
the allocation that moves capital to `k_gold` at once is feasible, leaves the old at `c₂*` and
gives every young generation strictly more than `c₁*`. -/
theorem proposition_9_6_golden_rule {f : ℝ → ℝ} {n kstar kG c1s c2s : ℝ} (hn : 0 < 1 + n)
    (hconc : StrictConcaveOn ℝ (Set.Ici 0) f) (hkG : 0 ≤ kG) (hfG : HasDerivAt f (1 + n) kG)
    (hks : kG < kstar) (hc1 : 0 < c1s) (hc2 : 0 < c2s)
    (hss : f kstar = (1 + n) * kstar + c1s + c2s / (1 + n)) :
    ∃ k c1 c2 : ℕ → ℝ, OveraccumFeasible f n k c1 c2 ∧ k 0 = kstar ∧
      ∀ t, c1s < c1 t ∧ c2 t = c2s := by
  have hconcM : StrictConcaveOn ℝ (Set.Ici 0) (fun x => f x - x) := by
    have h := hconc.add_concaveOn (convexOn_id (convex_Ici (0 : ℝ))).neg
    convert h using 1
    funext x
    simp [sub_eq_add_neg]
  have hfGM : HasDerivAt (fun x => f x - x) (1 + n - 1) kG := hfG.sub (hasDerivAt_id kG)
  have hssM : kstar + (f kstar - kstar) = (1 + n) * kstar + c1s + c2s / (1 + n) := by linarith
  obtain ⟨k, y, o, ⟨hfeas, hk0, -⟩, hyo⟩ :=
    Miao.OverlappingGenerations.op_dynamic_inefficiency (u := id) (β := 0) hn hconcM hkG hfGM
      hks hc1 hc2 hssM strictMonoOn_id
  refine ⟨k, y, o, fun t => ?_, hk0, hyo⟩
  obtain ⟨h1, h2, h3, h4⟩ := hfeas t
  exact ⟨h1, h2, h3, by linarith⟩

end Proposition96

section Exercise98

/-- Acemoglu, Exercise 9.8(2), MS p. 378: in the canonical model (log utility, `f(k) = k^α`)
the steady state `(1+n)(1+β)k* = β(1−α)(k*)^α` has `R* = α(k*)^{α−1} = α(1+n)(1+β)/(β(1−α))`,
and it is dynamically inefficient (`R* < 1 + n`) iff `α < β/(1+2β)`. -/
theorem exercise_9_8_2 {α β n k : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hn : 0 < 1 + n)
    (hk : 0 < k) (hss : (1 + n) * (1 + β) * k = β * (1 - α) * k ^ α) :
    α * k ^ (α - 1) = α * (1 + n) * (1 + β) / (β * (1 - α)) ∧
      (α * k ^ (α - 1) < 1 + n ↔ α < β / (1 + 2 * β)) := by
  have hpow : k ^ (α - 1) = k ^ α / k := Real.rpow_sub_one hk.ne' α
  have h1α : 0 < 1 - α := by linarith
  have hR : α * k ^ (α - 1) = α * (1 + n) * (1 + β) / (β * (1 - α)) := by
    have hka : k ^ α = (1 + n) * (1 + β) * k / (β * (1 - α)) := by
      rw [hss]; field_simp
    rw [hpow, hka]
    field_simp
  refine ⟨hR, ?_⟩
  rw [hR, div_lt_iff₀ (by positivity), lt_div_iff₀ (by positivity)]
  constructor
  · intro h
    have : α * (1 + β) < β * (1 - α) := by
      have h' : (1 + n) * (α * (1 + β)) < (1 + n) * (β * (1 - α)) := by linarith
      exact lt_of_mul_lt_mul_left h' hn.le
    linarith
  · intro h
    have : α * (1 + β) < β * (1 - α) := by linarith
    nlinarith

end Exercise98

end Acemoglu.OverlappingGenerations

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Social security in the overlapping-generations model (Acemoglu §9.5)

Acemoglu, *Introduction to Modern Economic Growth*, §9.5, MS pp. 358–360, and Exercises 9.10,
9.11, 9.13, 9.14. Baseline economy with `δ = 1`: `w(k) = f(k) − kf′(k)`, `R(t) = f′(k(t))`, a
general per-period utility `u`.

**Fully funded social security** (household budget `c₁ + s + d ≤ w`, `c₂ ≤ R(s + d)`, capital
market `(1+n)k(t+1) = s(t) + d(t)`).
* The household's problem with contribution `d` and private saving `s` is the problem without
  social security with saving `s + d`, for every `u` (`socsec_funded_optimal_iff`).
* Proposition 9.7(2): without the constraint `s ≥ 0`, the competitive equilibria with any
  contributions `d` are exactly those without social security (`proposition_9_7_2`,
  `proposition_9_7_2_allocations`).
* With `s ≥ 0` imposed and `u` concave, a constrained optimum with `s > 0` is an unconstrained
  optimum (`socsec_optimal_of_nonneg_pos`); Proposition 9.7(1) (`proposition_9_7_1`).
  Exercise 9.10 (`exercise_9_10`).
* With `s ≥ 0`, total saving is `max(s(w,R), d)` (`socsec_nonneg_max_optimal`). Exercise 9.11,
  under the added hypothesis that saving does not fall with the interest rate (`s_R ≥ 0`, as for
  CRRA with `θ ≤ 1`, in particular log utility): no funded program Pareto-improves on the
  equilibrium without social security (`exercise_9_11`, from `socsec_funded_path_eq`).

**Unfunded (pay-as-you-go) social security** (budget `c₁ + s + d(t) ≤ w`,
`c₂ ≤ Rs + (1+n)d(t+1)`, capital market `(1+n)k(t+1) = s(t)`).
* Euler equation plus concavity is sufficient for the household
  (`socsec_unfunded_optimal_of_euler`);
  optimal plans exhaust both budgets (`socsec_unfunded_binding`).
* Proposition 9.8 (and Exercise 9.13): if the competitive steady state is dynamically
  inefficient (`f′(k*) < 1+n`), there is an unfunded scheme `d` and a competitive equilibrium from
  `k(0) = k*` in which the initial old and every generation are strictly better off
  (`proposition_9_8`, `exercise_9_13`). The transition is constructed explicitly: capital moves to
  the golden rule `k_gold` at once, each generation consumes the bundle `(ĉ₁, ĉ₂)` on the
  golden-rule resource line that satisfies the Euler equation at `R = 1 + n` (it exists by the
  intermediate value theorem, `socsec_euler_split`), and `d` is read off the young's budget.
  Introducing the scheme at any date `T` is the same problem from `k(T) = k*`.
* Exercise 9.8(4): in the canonical economy (log utility, `f(k) = k^α`) with `α < β/(1+2β)`
  the hypotheses of Proposition 9.8 hold at the steady state (9.20), so an unfunded scheme
  Pareto-improves, with every payment `d(t) > 0` (`exercise_9_8_4`); this is also a
  non-vacuity instance for Proposition 9.8.
* Exercise 9.14: if the steady state is dynamically efficient (`f′(k*) > 1+n`), any unfunded
  scheme with `d(0) > 0` helps the current old and hurts some generation (`exercise_9_14`), from
  Miao's `op_pareto_optimal_of_lt_golden`.
-/

namespace Acemoglu.OverlappingGenerations

open Filter Topology

section Funded

/-- The household's budget set under fully funded social security (Acemoglu, MS p. 358):
`c₁ + s + d ≤ w`, `c₂ ≤ R(s + d)`, positive consumption. -/
def SocsecFundedFeasible (w R d c1 c2 s : ℝ) : Prop :=
  c1 + s + d ≤ w ∧ c2 ≤ R * (s + d) ∧ 0 < c1 ∧ 0 < c2

/-- An optimal plan under fully funded social security (no sign constraint on `s`). -/
def SocsecFundedOptimal (u : ℝ → ℝ) (β w R d c1 c2 s : ℝ) : Prop :=
  SocsecFundedFeasible w R d c1 c2 s ∧ ∀ c1' c2' s', SocsecFundedFeasible w R d c1' c2' s' →
    u c1' + β * u c2' ≤ u c1 + β * u c2

/-- An optimal plan under fully funded social security with the constraint `s ≥ 0`. -/
def SocsecFundedOptimalNonneg (u : ℝ → ℝ) (β w R d c1 c2 s : ℝ) : Prop :=
  SocsecFundedFeasible w R d c1 c2 s ∧ 0 ≤ s ∧ ∀ c1' c2' s', SocsecFundedFeasible w R d c1' c2' s' →
    0 ≤ s' → u c1' + β * u c2' ≤ u c1 + β * u c2

/-- A competitive equilibrium with fully funded social security `d` (Acemoglu, Definition 9.1
with §9.5.1): factor prices `w = f(k) − kf′(k)`, `R = f′(k)`, optimal household plans, the
capital market `(1+n)k(t+1) = s(t) + d(t)`, and the initial old consume `R(0)(1+n)k(0)`.
With `d = 0` this is the equilibrium without social security. -/
def SocsecFundedEqm (u f fp : ℝ → ℝ) (β n : ℝ) (d k c1 c2 s : ℕ → ℝ) : Prop :=
  c2 0 = fp (k 0) * ((1 + n) * k 0) ∧ ∀ t,
    SocsecFundedOptimal u β (f (k t) - k t * fp (k t)) (fp (k (t + 1))) (d t) (c1 t) (c2 (t + 1))
      (s t) ∧ (1 + n) * k (t + 1) = s t + d t

/-- The same equilibrium with the constraint `s(t) ≥ 0`. -/
def SocsecFundedEqmNonneg (u f fp : ℝ → ℝ) (β n : ℝ) (d k c1 c2 s : ℕ → ℝ) : Prop :=
  c2 0 = fp (k 0) * ((1 + n) * k 0) ∧ ∀ t,
    SocsecFundedOptimalNonneg u β (f (k t) - k t * fp (k t)) (fp (k (t + 1))) (d t) (c1 t)
      (c2 (t + 1)) (s t) ∧ (1 + n) * k (t + 1) = s t + d t

/-- The funded budget set with contribution `d` and saving `s` is the budget set without
social security and saving `s + d`. -/
theorem socsec_funded_feasible_iff {w R d c1 c2 s : ℝ} :
    SocsecFundedFeasible w R d c1 c2 s ↔ SocsecFundedFeasible w R 0 c1 c2 (s + d) := by
  unfold SocsecFundedFeasible
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by linarith, by rw [add_zero]; exact h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by linarith, by rw [add_zero] at h2; exact h2, h3, h4⟩

/-- Acemoglu, §9.5.1, MS p. 359 (general `u`): `(c₁, c₂, s)` is optimal with contribution `d`
iff `(c₁, c₂, s + d)` is optimal without social security. -/
theorem socsec_funded_optimal_iff {u : ℝ → ℝ} {β w R d c1 c2 s : ℝ} :
    SocsecFundedOptimal u β w R d c1 c2 s ↔ SocsecFundedOptimal u β w R 0 c1 c2 (s + d) := by
  unfold SocsecFundedOptimal
  constructor
  · rintro ⟨hf, hmax⟩
    refine ⟨socsec_funded_feasible_iff.1 hf, fun c1' c2' s' hf' => hmax c1' c2' (s' - d) ?_⟩
    rw [socsec_funded_feasible_iff, sub_add_cancel]
    exact hf'
  · rintro ⟨hf, hmax⟩
    exact ⟨socsec_funded_feasible_iff.2 hf, fun c1' c2' s' hf' =>
      hmax c1' c2' (s' + d) (socsec_funded_feasible_iff.1 hf')⟩

/-- Acemoglu, Proposition 9.7(2), MS p. 359: without the constraint `s ≥ 0`, for any
contributions `d`, `(k, c₁, c₂, s)` is a competitive equilibrium with funded social security iff
`(k, c₁, c₂, s + d)` is a competitive equilibrium without social security. -/
theorem proposition_9_7_2 {u f fp : ℝ → ℝ} {β n : ℝ} {d k c1 c2 s : ℕ → ℝ} :
    SocsecFundedEqm u f fp β n d k c1 c2 s ↔
      SocsecFundedEqm u f fp β n (fun _ => 0) k c1 c2 (fun t => s t + d t) := by
  unfold SocsecFundedEqm
  refine and_congr Iff.rfl (forall_congr' fun t => ?_)
  rw [socsec_funded_optimal_iff, add_zero]

/-- Proposition 9.7(2) as an equality of the sets of equilibrium allocations `(k, c₁, c₂)`. -/
theorem proposition_9_7_2_allocations {u f fp : ℝ → ℝ} {β n : ℝ} {d k c1 c2 : ℕ → ℝ} :
    (∃ s, SocsecFundedEqm u f fp β n d k c1 c2 s) ↔
      ∃ σ, SocsecFundedEqm u f fp β n (fun _ => 0) k c1 c2 σ := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨_, proposition_9_7_2.1 hs⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨fun t => σ t - d t, proposition_9_7_2.2 ?_⟩
    simpa using hσ

/-- With `u` concave on `(0, ∞)`, a plan that is optimal under `s ≥ 0` and has `s > 0` is optimal
without the constraint (Acemoglu, MS p. 359): otherwise a move towards a better plan with `s′ < 0`
would stay in `s ≥ 0` and improve. -/
theorem socsec_optimal_of_nonneg_pos {u : ℝ → ℝ} {β w R d c1 c2 s : ℝ} (hβ : 0 ≤ β)
    (hu : ConcaveOn ℝ (Set.Ioi 0) u) (hopt : SocsecFundedOptimalNonneg u β w R d c1 c2 s)
    (hs : 0 < s) : SocsecFundedOptimal u β w R d c1 c2 s := by
  obtain ⟨hf, -, hmax⟩ := hopt
  refine ⟨hf, fun c1' c2' s' hf' => ?_⟩
  rcases le_or_gt 0 s' with hs' | hs'
  · exact hmax c1' c2' s' hf' hs'
  · obtain ⟨h1, h2, h3, h4⟩ := hf
    obtain ⟨h1', h2', h3', h4'⟩ := hf'
    set l := s / (s - s') with hl
    have hss : 0 < s - s' := by linarith
    have hl0 : 0 < l := div_pos hs hss
    have hl1 : l < 1 := by rw [hl, div_lt_one hss]; linarith
    have hm0 : 0 < 1 - l := by linarith
    have hfl : SocsecFundedFeasible w R d ((1 - l) * c1 + l * c1') ((1 - l) * c2 + l * c2')
        ((1 - l) * s + l * s') := by
      refine ⟨by nlinarith, by nlinarith, by positivity, by positivity⟩
    have hsl : (1 - l) * s + l * s' = 0 := by
      rw [hl]; field_simp; ring
    have hle := hmax _ _ _ hfl (by rw [hsl])
    have hc1 := hu.2 (Set.mem_Ioi.2 h3) (Set.mem_Ioi.2 h3') hm0.le hl0.le (by ring)
    have hc2 := hu.2 (Set.mem_Ioi.2 h4) (Set.mem_Ioi.2 h4') hm0.le hl0.le (by ring)
    simp only [smul_eq_mul] at hc1 hc2
    have hc2' := mul_le_mul_of_nonneg_left hc2 hβ
    have : l * (u c1' + β * u c2') ≤ l * (u c1 + β * u c2) := by nlinarith
    exact le_of_mul_le_mul_left this hl0

/-- An unconstrained optimum with `s ≥ 0` is a constrained optimum. -/
theorem socsec_nonneg_of_optimal {u : ℝ → ℝ} {β w R d c1 c2 s : ℝ}
    (hopt : SocsecFundedOptimal u β w R d c1 c2 s) (hs : 0 ≤ s) :
    SocsecFundedOptimalNonneg u β w R d c1 c2 s :=
  ⟨hopt.1, hs, fun c1' c2' s' hf' _ => hopt.2 c1' c2' s' hf'⟩

/-- Acemoglu, Proposition 9.7(1), MS p. 359: with `s(t) ≥ 0` imposed and `u` concave, if the
privately optimal savings under the funded system are positive at every date, the equilibrium is
an equilibrium without social security (with saving `s + d`); conversely an equilibrium without
social security whose saving exceeds `d(t)` at every date is an equilibrium of the funded system
with `s(t) ≥ 0` imposed. -/
theorem proposition_9_7_1 {u f fp : ℝ → ℝ} {β n : ℝ} {d k c1 c2 : ℕ → ℝ} (hβ : 0 ≤ β)
    (hu : ConcaveOn ℝ (Set.Ioi 0) u) :
    (∀ s, SocsecFundedEqmNonneg u f fp β n d k c1 c2 s → (∀ t, 0 < s t) →
      SocsecFundedEqm u f fp β n (fun _ => 0) k c1 c2 (fun t => s t + d t)) ∧
    (∀ σ, SocsecFundedEqm u f fp β n (fun _ => 0) k c1 c2 σ → (∀ t, d t ≤ σ t) →
      SocsecFundedEqmNonneg u f fp β n d k c1 c2 (fun t => σ t - d t)) := by
  refine ⟨fun s hs hpos => ?_, fun σ hσ hge => ?_⟩
  · refine proposition_9_7_2.1 ⟨hs.1, fun t => ⟨?_, (hs.2 t).2⟩⟩
    exact socsec_optimal_of_nonneg_pos hβ hu (hs.2 t).1 (hpos t)
  · have h := (proposition_9_7_2 (u := u) (f := f) (fp := fp) (β := β) (n := n) (d := d) (k := k)
      (c1 := c1) (c2 := c2) (s := fun t => σ t - d t)).2 (by simpa using hσ)
    exact ⟨h.1, fun t => ⟨socsec_nonneg_of_optimal (h.2 t).1 (by linarith [hge t]),
      (h.2 t).2⟩⟩

/-- Acemoglu, Exercise 9.10, MS p. 378: Proposition 9.7, both parts. -/
theorem exercise_9_10 {u f fp : ℝ → ℝ} {β n : ℝ} {d k c1 c2 : ℕ → ℝ} (hβ : 0 ≤ β)
    (hu : ConcaveOn ℝ (Set.Ioi 0) u) :
    ((∃ s, SocsecFundedEqm u f fp β n d k c1 c2 s) ↔
      ∃ σ, SocsecFundedEqm u f fp β n (fun _ => 0) k c1 c2 σ) ∧
    (∀ s, SocsecFundedEqmNonneg u f fp β n d k c1 c2 s → (∀ t, 0 < s t) →
      SocsecFundedEqm u f fp β n (fun _ => 0) k c1 c2 (fun t => s t + d t)) :=
  ⟨proposition_9_7_2_allocations, (proposition_9_7_1 hβ hu).1⟩

/-- With `s ≥ 0` imposed, total saving `σ = s + d` is optimal at `max(s(w,R), d)`, where
`s(w,R)` is the unconstrained optimum (9.6): concavity of `σ ↦ u(w − σ) + βu(Rσ)`. -/
theorem socsec_nonneg_max_optimal {u : ℝ → ℝ} {β w R d σu : ℝ} (hβ : 0 ≤ β)
    (hu : ConcaveOn ℝ (Set.Ioi 0) u)
    (hmax : ∀ σ, 0 < w - σ → 0 < R * σ → u (w - σ) + β * u (R * σ) ≤ u (w - σu) + β * u (R * σu))
    (hu1 : 0 < w - σu) (hu2 : 0 < R * σu) {σ : ℝ} (hd : d ≤ σ) (h1 : 0 < w - σ) (h2 : 0 < R * σ) :
    u (w - σ) + β * u (R * σ) ≤ u (w - max σu d) + β * u (R * max σu d) := by
  rcases le_total d σu with hdu | hdu
  · rw [max_eq_left hdu]; exact hmax σ h1 h2
  · rw [max_eq_right hdu]
    rcases eq_or_lt_of_le hd with he | hlt
    · rw [he]
    · have hgap : 0 < σ - σu := by linarith
      set l := (d - σu) / (σ - σu) with hl
      have hl0 : 0 ≤ l := div_nonneg (by linarith) hgap.le
      have hl1 : l ≤ 1 := by rw [hl, div_le_one hgap]; linarith
      have hdl : d = (1 - l) * σu + l * σ := by rw [hl]; field_simp; ring
      have hm0 : 0 ≤ 1 - l := by linarith
      have hc1 := hu.2 (Set.mem_Ioi.2 hu1) (Set.mem_Ioi.2 h1) hm0 hl0 (by ring)
      have hc2 := hu.2 (Set.mem_Ioi.2 hu2) (Set.mem_Ioi.2 h2) hm0 hl0 (by ring)
      simp only [smul_eq_mul] at hc1 hc2
      have e1 : (1 - l) * (w - σu) + l * (w - σ) = w - d := by rw [hdl]; ring
      have e2 : (1 - l) * (R * σu) + l * (R * σ) = R * d := by rw [hdl]; ring
      rw [e1] at hc1
      rw [e2] at hc2
      have hc2' := mul_le_mul_of_nonneg_left hc2 hβ
      have hm := hmax σ h1 h2
      nlinarith

/-- The key step of Exercise 9.11: two equilibrium capital paths from the same `k(0)`, one
without social security (`(1+n)k(t+1) = s(w(t), R(t+1))`) and one with funded social security
and `s ≥ 0` (`(1+n)k′(t+1) = max(s(w′(t), R′(t+1)), d(t))`). If saving is nondecreasing in `R`,
`f′` is strictly decreasing and no generation is worse off under `k′`, the paths coincide. -/
theorem socsec_funded_path_eq {u f fp : ℝ → ℝ} {sv : ℝ → ℝ → ℝ} {β n : ℝ} {d k k' : ℕ → ℝ}
    (hn : 0 < 1 + n) (hβ : 0 < β) (hu : StrictMonoOn u (Set.Ioi 0))
    (hfp : ∀ x, 0 < x → 0 < fp x) (hanti : StrictAntiOn fp (Set.Ioi 0))
    (hmax : ∀ w R σ, 0 < w - σ → 0 < R * σ →
      u (w - σ) + β * u (R * σ) ≤ u (w - sv w R) + β * u (R * sv w R))
    (hmono : ∀ w R R', R ≤ R' → sv w R ≤ sv w R')
    (hk : ∀ t, 0 < k t) (hk' : ∀ t, 0 < k' t)
    (hlaw : ∀ t, (1 + n) * k (t + 1) = sv (f (k t) - k t * fp (k t)) (fp (k (t + 1))))
    (hlaw' : ∀ t, (1 + n) * k' (t + 1) =
      max (sv (f (k' t) - k' t * fp (k' t)) (fp (k' (t + 1)))) (d t))
    (hc' : ∀ t, 0 < f (k' t) - k' t * fp (k' t) - (1 + n) * k' (t + 1)) (h0 : k' 0 = k 0)
    (hweak : ∀ t, u (f (k t) - k t * fp (k t) - (1 + n) * k (t + 1)) +
        β * u (fp (k (t + 1)) * ((1 + n) * k (t + 1))) ≤
      u (f (k' t) - k' t * fp (k' t) - (1 + n) * k' (t + 1)) +
        β * u (fp (k' (t + 1)) * ((1 + n) * k' (t + 1)))) :
    k' = k := by
  funext t
  induction t with
  | zero => exact h0
  | succ t ih =>
    set w := f (k t) - k t * fp (k t) with hw
    have hw' : f (k' t) - k' t * fp (k' t) = w := by rw [ih]
    rcases lt_trichotomy (k' (t + 1)) (k (t + 1)) with hlt | heq | hgt
    · -- less capital: the interest rate is higher, so saving cannot be lower
      have hR : fp (k (t + 1)) < fp (k' (t + 1)) := hanti (hk' _) (hk _) hlt
      have h1 := hlaw' t
      rw [hw'] at h1
      have h2 := hmono w _ _ hR.le
      have h3 := hlaw t
      rw [← hw] at h3
      have h4 := le_max_left (sv w (fp (k' (t + 1)))) (d t)
      nlinarith
    · exact heq
    · -- more capital: generation `t` saves more at a lower return and is strictly worse off
      exfalso
      have hR : fp (k' (t + 1)) < fp (k (t + 1)) := hanti (hk _) (hk' _) hgt
      have hσ : 0 < (1 + n) * k' (t + 1) := mul_pos hn (hk' _)
      have hc := hc' t
      rw [hw'] at hc
      have hRσ : 0 < fp (k (t + 1)) * ((1 + n) * k' (t + 1)) := mul_pos (hfp _ (hk _)) hσ
      have hR'σ : 0 < fp (k' (t + 1)) * ((1 + n) * k' (t + 1)) := mul_pos (hfp _ (hk' _)) hσ
      have hlt := hu hR'σ hRσ (mul_lt_mul_of_pos_right hR hσ)
      have hm := hmax w (fp (k (t + 1))) ((1 + n) * k' (t + 1)) hc hRσ
      have h3 := hlaw t
      rw [← hw] at h3
      rw [← h3] at hm
      have hwk := hweak t
      rw [hw'] at hwk
      nlinarith

/-- Acemoglu, Exercise 9.11, MS p. 378, under the added hypothesis `s_R ≥ 0` (saving
nondecreasing in the interest rate; for CRRA `θ ≤ 1`, e.g. log utility): no fully funded social
security program with `s ≥ 0` imposed Pareto-improves on the equilibrium without social
security. The initial old consume `R(0)(1+n)k(0)` in both; no generation can be weakly better
off in all and strictly better off in one. -/
theorem exercise_9_11 {u f fp : ℝ → ℝ} {sv : ℝ → ℝ → ℝ} {β n : ℝ} {d k k' : ℕ → ℝ}
    (hn : 0 < 1 + n) (hβ : 0 < β) (hu : StrictMonoOn u (Set.Ioi 0))
    (hfp : ∀ x, 0 < x → 0 < fp x) (hanti : StrictAntiOn fp (Set.Ioi 0))
    (hmax : ∀ w R σ, 0 < w - σ → 0 < R * σ →
      u (w - σ) + β * u (R * σ) ≤ u (w - sv w R) + β * u (R * sv w R))
    (hmono : ∀ w R R', R ≤ R' → sv w R ≤ sv w R')
    (hk : ∀ t, 0 < k t) (hk' : ∀ t, 0 < k' t)
    (hlaw : ∀ t, (1 + n) * k (t + 1) = sv (f (k t) - k t * fp (k t)) (fp (k (t + 1))))
    (hlaw' : ∀ t, (1 + n) * k' (t + 1) =
      max (sv (f (k' t) - k' t * fp (k' t)) (fp (k' (t + 1)))) (d t))
    (hc' : ∀ t, 0 < f (k' t) - k' t * fp (k' t) - (1 + n) * k' (t + 1)) (h0 : k' 0 = k 0) :
    ¬ ((∀ t, u (f (k t) - k t * fp (k t) - (1 + n) * k (t + 1)) +
          β * u (fp (k (t + 1)) * ((1 + n) * k (t + 1))) ≤
        u (f (k' t) - k' t * fp (k' t) - (1 + n) * k' (t + 1)) +
          β * u (fp (k' (t + 1)) * ((1 + n) * k' (t + 1)))) ∧
      ∃ t, u (f (k t) - k t * fp (k t) - (1 + n) * k (t + 1)) +
          β * u (fp (k (t + 1)) * ((1 + n) * k (t + 1))) <
        u (f (k' t) - k' t * fp (k' t) - (1 + n) * k' (t + 1)) +
          β * u (fp (k' (t + 1)) * ((1 + n) * k' (t + 1)))) := by
  rintro ⟨hweak, t, hstrict⟩
  have he := socsec_funded_path_eq hn hβ hu hfp hanti hmax hmono hk hk' hlaw hlaw' hc' h0 hweak
  rw [he] at hstrict
  exact lt_irrefl _ hstrict

end Funded

section Unfunded

/-- The household's budget set under unfunded social security (Acemoglu, MS p. 359):
`c₁ + s + d ≤ w`, `c₂ ≤ Rs + (1+n)d′`, positive consumption. -/
def SocsecUnfundedFeasible (n w R d d' c1 c2 s : ℝ) : Prop :=
  c1 + s + d ≤ w ∧ c2 ≤ R * s + (1 + n) * d' ∧ 0 < c1 ∧ 0 < c2

/-- An optimal plan under unfunded social security. -/
def SocsecUnfundedOptimal (u : ℝ → ℝ) (β n w R d d' c1 c2 s : ℝ) : Prop :=
  SocsecUnfundedFeasible n w R d d' c1 c2 s ∧ ∀ c1' c2' s',
    SocsecUnfundedFeasible n w R d d' c1' c2' s' → u c1' + β * u c2' ≤ u c1 + β * u c2

/-- A competitive equilibrium from date `0` with unfunded social security `d` (Acemoglu, §9.5.2):
`k ≥ 0`, the initial old receive `R(0)(1+n)k(0) + (1+n)d(0)`, every generation's plan is optimal
at `w(t) = f(k(t)) − k(t)f′(k(t))`, `R(t+1) = f′(k(t+1))`, and `(1+n)k(t+1) = s(t)`. -/
def SocsecUnfundedEqm (u f fp : ℝ → ℝ) (β n : ℝ) (d k c1 c2 s : ℕ → ℝ) : Prop :=
  (∀ t, 0 ≤ k t) ∧ c2 0 = fp (k 0) * ((1 + n) * k 0) + (1 + n) * d 0 ∧ ∀ t,
    SocsecUnfundedOptimal u β n (f (k t) - k t * fp (k t)) (fp (k (t + 1))) (d t) (d (t + 1))
      (c1 t) (c2 (t + 1)) (s t) ∧ (1 + n) * k (t + 1) = s t

/-- With `u` concave, the Euler equation `u′(c₁) = βRu′(c₂)` and exhausted budgets give an
optimal plan under unfunded social security. -/
theorem socsec_unfunded_optimal_of_euler {u up : ℝ → ℝ} {β n w R d d' c1 c2 s : ℝ}
    (hβ : 0 ≤ β) (hR : 0 < R) (hu : ConcaveOn ℝ (Set.Ioi 0) u)
    (hu1 : HasDerivAt u (up c1) c1) (hu2 : HasDerivAt u (up c2) c2) (hup : 0 ≤ up c1)
    (heul : up c1 = β * R * up c2) (hc1 : 0 < c1) (hc2 : 0 < c2) (hb1 : c1 + s + d = w)
    (hb2 : c2 = R * s + (1 + n) * d') : SocsecUnfundedOptimal u β n w R d d' c1 c2 s := by
  refine ⟨⟨hb1.le, hb2.le, hc1, hc2⟩, fun x1 x2 σ ⟨h1, h2, h3, h4⟩ => ?_⟩
  have t1 := Miao.OverlappingGenerations.op_concave_tangent hu (Set.mem_Ioi.2 hc1)
    (Set.mem_Ioi.2 h3) hu1
  have t2 := Miao.OverlappingGenerations.op_concave_tangent hu (Set.mem_Ioi.2 hc2)
    (Set.mem_Ioi.2 h4) hu2
  have t2' := mul_le_mul_of_nonneg_left t2 hβ
  have hbud : R * (x1 - c1) + (x2 - c2) ≤ 0 := by nlinarith
  have hA : R * (up c1 * (x1 - c1) + β * (up c2 * (x2 - c2))) =
      up c1 * (R * (x1 - c1) + (x2 - c2)) := by
    rw [heul]; ring
  have hA' : up c1 * (R * (x1 - c1) + (x2 - c2)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hup hbud
  have hle : up c1 * (x1 - c1) + β * (up c2 * (x2 - c2)) ≤ 0 := by
    by_contra hc
    push Not at hc
    have := mul_pos hR hc
    linarith
  linarith

/-- With `u` strictly increasing and `β > 0`, an optimal plan exhausts both budgets. -/
theorem socsec_unfunded_binding {u : ℝ → ℝ} {β n w R d d' c1 c2 s : ℝ} (hβ : 0 < β)
    (hu : StrictMonoOn u (Set.Ioi 0)) (hopt : SocsecUnfundedOptimal u β n w R d d' c1 c2 s) :
    c1 + s + d = w ∧ c2 = R * s + (1 + n) * d' := by
  obtain ⟨⟨h1, h2, h3, h4⟩, hmax⟩ := hopt
  refine ⟨?_, ?_⟩
  · by_contra hne
    have hlt : c1 + s + d < w := lt_of_le_of_ne h1 hne
    have hf : SocsecUnfundedFeasible n w R d d' (w - s - d) c2 s :=
      ⟨by linarith, h2, by linarith, h4⟩
    have := hmax _ _ _ hf
    have := hu (Set.mem_Ioi.2 h3) (Set.mem_Ioi.2 (by linarith : (0 : ℝ) < w - s - d))
      (by linarith : c1 < w - s - d)
    linarith
  · by_contra hne
    have hlt : c2 < R * s + (1 + n) * d' := lt_of_le_of_ne h2 hne
    have hf : SocsecUnfundedFeasible n w R d d' c1 (R * s + (1 + n) * d') s :=
      ⟨h1, le_rfl, h3, by linarith⟩
    have := hmax _ _ _ hf
    have := hu (Set.mem_Ioi.2 h4) (Set.mem_Ioi.2 (by linarith : (0 : ℝ) < R * s + (1 + n) * d'))
      hlt
    nlinarith

/-- The Euler bundle on a resource line: for `C > 0`, `a > 0`, `q > 0` and `u′` continuous,
strictly decreasing with `u′(0+) = ∞`, some `x ∈ (0, C)` has `u′(x) = q u′(a(C − x))`. (In
Proposition 9.8: `C` is golden-rule consumption, `a = 1 + n`, `q = β(1+n)`.) -/
theorem socsec_euler_split {up : ℝ → ℝ} {C a q : ℝ} (hC : 0 < C) (ha : 0 < a) (hq : 0 < q)
    (hupc : ContinuousOn up (Set.Ioi 0)) (hupa : StrictAntiOn up (Set.Ioi 0))
    (hinada : Tendsto up (𝓝[>] 0) atTop) :
    ∃ x, 0 < x ∧ x < C ∧ up x = q * up (a * (C - x)) := by
  obtain ⟨ε1, hε1, hl1⟩ := Miao.OverlappingGenerations.op_inada_small hinada
    (q * up (a * C / 2))
  obtain ⟨ε2, hε2, hl2⟩ := Miao.OverlappingGenerations.op_inada_small hinada (up (C / 2) / q)
  set x0 := min ε1 C / 2 with hx0
  have hm1 : 0 < min ε1 C := lt_min hε1 hC
  have hx0p : 0 < x0 := by positivity
  have hx0e : x0 < ε1 := by have := min_le_left ε1 C; linarith
  have hx0C : x0 ≤ C / 2 := by have := min_le_right ε1 C; linarith
  set y := min ε2 (a * C) / 2 with hy
  have hm2 : 0 < min ε2 (a * C) := lt_min hε2 (mul_pos ha hC)
  have hyp : 0 < y := by positivity
  have hye : y < ε2 := by have := min_le_left ε2 (a * C); linarith
  have hyC : y ≤ a * C / 2 := by have := min_le_right ε2 (a * C); linarith
  set x1 := C - y / a with hx1
  have hx1C : C / 2 ≤ x1 := by
    rw [hx1]
    have : y / a ≤ C / 2 := by rw [div_le_iff₀ ha]; linarith
    linarith
  have hx1lt : x1 < C := by rw [hx1]; have := div_pos hyp ha; linarith
  have hax1 : a * (C - x1) = y := by rw [hx1]; field_simp; ring
  set φ : ℝ → ℝ := fun x => up x - q * up (a * (C - x)) with hφ
  have hφ0 : 0 < φ x0 := by
    have h1 := hl1 x0 hx0p hx0e
    have hmono : up (a * (C - x0)) ≤ up (a * C / 2) := by
      apply hupa.antitoneOn (Set.mem_Ioi.2 (by positivity))
        (Set.mem_Ioi.2 (mul_pos ha (by linarith)))
      nlinarith
    have := mul_le_mul_of_nonneg_left hmono hq.le
    simp only [hφ]
    linarith
  have hφ1 : φ x1 < 0 := by
    have h2 := hl2 y hyp hye
    have hmono : up x1 ≤ up (C / 2) :=
      hupa.antitoneOn (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by linarith)) hx1C
    rw [div_lt_iff₀ hq] at h2
    simp only [hφ]
    rw [hax1]
    linarith
  have hcont : ContinuousOn φ (Set.Icc x0 x1) := by
    apply ContinuousOn.sub
    · exact hupc.mono fun x hx => Set.mem_Ioi.2 (lt_of_lt_of_le hx0p hx.1)
    · apply ContinuousOn.mul continuousOn_const
      refine hupc.comp (by fun_prop) fun x hx => Set.mem_Ioi.2 ?_
      have : y ≤ a * (C - x) := by rw [← hax1]; nlinarith [hx.2]
      linarith
  obtain ⟨x, hx, hφx⟩ := intermediate_value_Icc' (by linarith) hcont
    ⟨hφ1.le, hφ0.le⟩
  refine ⟨x, lt_of_lt_of_le hx0p hx.1, lt_of_le_of_lt hx.2 hx1lt, ?_⟩
  simp only [hφ] at hφx
  linarith

/-- Acemoglu, Proposition 9.8, MS p. 360: suppose the competitive steady state `k*` without
social security (`c₁* = w(k*) − (1+n)k*`, `c₂* = R*(1+n)k*`, Euler equation at `R* = f′(k*)`)
is dynamically inefficient, `f′(k*) < 1 + n`. Then there is an unfunded social security scheme
`d` (with `d(0) > 0`) and a competitive equilibrium from `k(0) = k*` in which the initial old
and every generation are strictly better off. The transition: `k(t) = k_gold` for `t ≥ 1`;
every generation consumes the same bundle `(c₁(0), c₂(1))`, on the golden-rule resource line and
satisfying the Euler equation at `R = 1 + n`; the later payments are
`d(t+1) = c₂(1)/(1+n) − (1+n)k_gold` (their sign is not determined for general `u`). -/
theorem proposition_9_8 {u up f fp : ℝ → ℝ} {β n kstar kG c1s c2s : ℝ} (hn : 0 < 1 + n)
    (hβ : 0 < β) (huc : ConcaveOn ℝ (Set.Ioi 0) u) (hum : StrictMonoOn u (Set.Ioi 0))
    (hud : ∀ c, 0 < c → HasDerivAt u (up c) c) (hupc : ContinuousOn up (Set.Ioi 0))
    (hupa : StrictAntiOn up (Set.Ioi 0)) (hupp : ∀ c, 0 < c → 0 < up c)
    (hinada : Tendsto up (𝓝[>] 0) atTop) (hfc : StrictConcaveOn ℝ (Set.Ici 0) f)
    (hfd : ∀ k, 0 < k → HasDerivAt f (fp k) k) (hfm : StrictMonoOn f (Set.Ici 0))
    (hks : 0 < kstar) (hkG : 0 < kG) (hG : fp kG = 1 + n) (hdi : fp kstar < 1 + n)
    (hc1 : c1s = f kstar - kstar * fp kstar - (1 + n) * kstar)
    (hc2 : c2s = fp kstar * ((1 + n) * kstar)) (hc1p : 0 < c1s) (hc2p : 0 < c2s)
    (heul : up c1s = β * fp kstar * up c2s) :
    ∃ d k c1 c2 s : ℕ → ℝ, SocsecUnfundedEqm u f fp β n d k c1 c2 s ∧ k 0 = kstar ∧
      0 < d 0 ∧ c2s < c2 0 ∧ u c2s < u (c2 0) ∧
        (∀ t, u c1s + β * u c2s < u (c1 t) + β * u (c2 (t + 1))) ∧
        (∀ t, k (t + 1) = kG ∧ c1 t = c1 0 ∧ c2 (t + 1) = c2 1 ∧
          d (t + 1) = c2 1 / (1 + n) - (1 + n) * kG) ∧
        up (c1 0) = β * (1 + n) * up (c2 1) ∧ c1 0 + c2 1 / (1 + n) = f kG - (1 + n) * kG := by
  -- the golden rule lies below `k*`
  have hkGks : kG < kstar := by
    rcases lt_trichotomy kG kstar with h | h | h
    · exact h
    · rw [h] at hG; linarith
    · have t1 := Miao.OverlappingGenerations.op_strictConcave_tangent hfc
        (Set.mem_Ici.2 hks.le) (Set.mem_Ici.2 hkG.le) h.ne' (hfd kstar hks)
      have t2 := Miao.OverlappingGenerations.op_strictConcave_tangent hfc
        (Set.mem_Ici.2 hkG.le) (Set.mem_Ici.2 hks.le) h.ne (hfd kG hkG)
      rw [hG] at t2
      nlinarith
  -- golden-rule consumption exceeds steady-state consumption
  set C := f kG - (1 + n) * kG with hC
  have hcstar : c1s + c2s / (1 + n) = f kstar - (1 + n) * kstar := by
    rw [hc1, hc2]; field_simp; ring
  have htan := Miao.OverlappingGenerations.op_strictConcave_tangent hfc
    (Set.mem_Ici.2 hkG.le) (Set.mem_Ici.2 hks.le) hkGks.ne' (hfd kG hkG)
  rw [hG] at htan
  have hgain : f kstar - (1 + n) * kstar < C := by rw [hC]; linarith
  have hcpos : 0 < c1s + c2s / (1 + n) := by positivity
  have hCpos : 0 < C := by linarith
  -- the Euler bundle on the golden-rule resource line
  obtain ⟨x, hx0, hxC, hxe⟩ := socsec_euler_split hCpos hn (mul_pos hβ hn) hupc hupa hinada
  set c2h := (1 + n) * (C - x) with hc2h
  have hc2hp : 0 < c2h := mul_pos hn (by linarith)
  -- (A) the old consume weakly more than `c₂*`
  have hA : c2s ≤ c2h := by
    by_contra hlt
    push Not at hlt
    have hx1 : c1s < x := by
      have : x + c2h / (1 + n) = C := by rw [hc2h]; field_simp; ring
      have : c2h / (1 + n) < c2s / (1 + n) := div_lt_div_of_pos_right hlt hn
      linarith
    have h1 := hupa (Set.mem_Ioi.2 hc1p) (Set.mem_Ioi.2 hx0) hx1
    have h2 := hupa (Set.mem_Ioi.2 hc2hp) (Set.mem_Ioi.2 hc2p) hlt
    have hp := hupp c2s hc2p
    have : β * fp kstar * up c2s < β * (1 + n) * up c2h := by
      have e1 : β * fp kstar * up c2s < β * (1 + n) * up c2s :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hdi hβ) hp
      have e2 : β * (1 + n) * up c2s < β * (1 + n) * up c2h :=
        mul_lt_mul_of_pos_left h2 (mul_pos hβ hn)
      linarith
    rw [← heul] at this
    rw [hxe] at h1
    linarith
  -- (B) the young's gain is below `(1+n)(k* − k_gold)`
  have hB : x - c1s < (1 + n) * (kstar - kG) := by
    have hfk : f kG < f kstar := hfm (Set.mem_Ici.2 hkG.le) (Set.mem_Ici.2 hks.le) hkGks
    have e : x = C - c2h / (1 + n) := by rw [hc2h]; field_simp; ring
    have : c2s / (1 + n) ≤ c2h / (1 + n) := div_le_div_of_nonneg_right hA hn.le
    rw [hC] at e
    linarith
  -- (C) every generation gains
  have hgen : u c1s + β * u c2s < u x + β * u c2h := by
    have t1 := Miao.OverlappingGenerations.op_concave_tangent huc (Set.mem_Ioi.2 hx0)
      (Set.mem_Ioi.2 hc1p) (hud x hx0)
    have t2 := Miao.OverlappingGenerations.op_concave_tangent huc (Set.mem_Ioi.2 hc2hp)
      (Set.mem_Ioi.2 hc2p) (hud c2h hc2hp)
    have t2' := mul_le_mul_of_nonneg_left t2 hβ.le
    have hlin : (c1s - x) + (c2s - c2h) / (1 + n) < 0 := by
      have : x + c2h / (1 + n) = C := by rw [hc2h]; field_simp; ring
      have e : (c1s - x) + (c2s - c2h) / (1 + n) = (c1s + c2s / (1 + n)) - (x + c2h / (1 + n)) := by
        ring
      rw [e]; linarith
    have hbeta : β * up c2h = up x / (1 + n) := by rw [hxe]; field_simp
    have hup := hupp x hx0
    have hsum : up x * (c1s - x) + β * (up c2h * (c2s - c2h)) =
        up x * ((c1s - x) + (c2s - c2h) / (1 + n)) := by
      have : β * (up c2h * (c2s - c2h)) = (β * up c2h) * (c2s - c2h) := by ring
      rw [this, hbeta]; ring
    have := mul_neg_of_pos_of_neg hup hlin
    linarith
  -- the initial old gain
  have hold : c2s < (1 + n) * (f kstar - (1 + n) * kG - x) := by
    rw [hc2]
    have : (1 + n) * (f kstar - (1 + n) * kG - x) - fp kstar * ((1 + n) * kstar) =
        (1 + n) * (c1s + (1 + n) * (kstar - kG) - x) := by rw [hc1]; ring
    nlinarith
  -- the equilibrium
  set wS := f kstar - kstar * fp kstar with hwS
  set wG := f kG - kG * fp kG with hwG
  refine ⟨fun t => if t = 0 then wS - (1 + n) * kG - x else wG - (1 + n) * kG - x,
    fun t => if t = 0 then kstar else kG, fun _ => x,
    fun t => if t = 0 then (1 + n) * (f kstar - (1 + n) * kG - x) else c2h,
    fun _ => (1 + n) * kG, ⟨?_, ?_, fun t => ⟨?_, ?_⟩⟩, rfl, ?_, hold,
    hum (Set.mem_Ioi.2 hc2p) (Set.mem_Ioi.2 (lt_trans hc2p hold)) hold, fun t => ?_,
    fun t => ⟨by simp, rfl, by simp, ?_⟩, by simpa using hxe, ?_⟩
  · intro t; dsimp only; split_ifs <;> linarith
  · simp only [↓reduceIte, hwS]; ring
  · simp only [Nat.add_one_ne_zero, ↓reduceIte]
    rw [hG]
    refine socsec_unfunded_optimal_of_euler hβ.le hn huc (hud x hx0) (hud c2h hc2hp)
      (hupp x hx0).le hxe hx0 hc2hp ?_ ?_
    · split_ifs <;> ring
    · rw [hc2h, hwG, hG, hC]; ring
  · simp only [Nat.add_one_ne_zero, ↓reduceIte]
  · simp only [↓reduceIte]; linarith
  · simp only [Nat.add_one_ne_zero, ↓reduceIte]
    exact hgen
  · simp only [Nat.add_one_ne_zero, ↓reduceIte]
    rw [hwG, hG, hc2h, hC]; field_simp; ring
  · simp only [Nat.add_one_ne_zero, ↓reduceIte]
    rw [hc2h, hC]; field_simp; ring

/-- Acemoglu, Exercise 9.13, MS p. 378: Proposition 9.8. -/
theorem exercise_9_13 {u up f fp : ℝ → ℝ} {β n kstar kG c1s c2s : ℝ} (hn : 0 < 1 + n)
    (hβ : 0 < β) (huc : ConcaveOn ℝ (Set.Ioi 0) u) (hum : StrictMonoOn u (Set.Ioi 0))
    (hud : ∀ c, 0 < c → HasDerivAt u (up c) c) (hupc : ContinuousOn up (Set.Ioi 0))
    (hupa : StrictAntiOn up (Set.Ioi 0)) (hupp : ∀ c, 0 < c → 0 < up c)
    (hinada : Tendsto up (𝓝[>] 0) atTop) (hfc : StrictConcaveOn ℝ (Set.Ici 0) f)
    (hfd : ∀ k, 0 < k → HasDerivAt f (fp k) k) (hfm : StrictMonoOn f (Set.Ici 0))
    (hks : 0 < kstar) (hkG : 0 < kG) (hG : fp kG = 1 + n) (hdi : fp kstar < 1 + n)
    (hc1 : c1s = f kstar - kstar * fp kstar - (1 + n) * kstar)
    (hc2 : c2s = fp kstar * ((1 + n) * kstar)) (hc1p : 0 < c1s) (hc2p : 0 < c2s)
    (heul : up c1s = β * fp kstar * up c2s) :
    ∃ d k c1 c2 s : ℕ → ℝ, SocsecUnfundedEqm u f fp β n d k c1 c2 s ∧ k 0 = kstar ∧
      0 < d 0 ∧ c2s < c2 0 ∧ u c2s < u (c2 0) ∧
        (∀ t, u c1s + β * u c2s < u (c1 t) + β * u (c2 (t + 1))) ∧
        (∀ t, k (t + 1) = kG ∧ c1 t = c1 0 ∧ c2 (t + 1) = c2 1 ∧
          d (t + 1) = c2 1 / (1 + n) - (1 + n) * kG) ∧
        up (c1 0) = β * (1 + n) * up (c2 1) ∧ c1 0 + c2 1 / (1 + n) = f kG - (1 + n) * kG :=
  proposition_9_8 hn hβ huc hum hud hupc hupa hupp hinada hfc hfd hfm hks hkG hG hdi hc1 hc2
    hc1p hc2p heul

/-- Acemoglu, Exercise 9.8(4), MS p. 378: in the canonical model (`u = log`, `f(k) = k^α`), at
the steady state `k* = [β(1−α)/((1+n)(1+β))]^{1/(1−α)}` (9.20), which is dynamically
inefficient when `α < β/(1+2β)` (Exercise 9.8(2)), an unfunded social security scheme gives a
competitive equilibrium in which the initial old and every generation are strictly better off;
here every payment `d(t)` is positive. -/
theorem exercise_9_8_4 {α β n : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hn : 0 < 1 + n)
    (hineff : α < β / (1 + 2 * β)) :
    let kstar := (β * (1 - α) / ((1 + n) * (1 + β))) ^ (1 / (1 - α))
    let c1s := kstar ^ α - kstar * (α * kstar ^ (α - 1)) - (1 + n) * kstar
    let c2s := α * kstar ^ (α - 1) * ((1 + n) * kstar)
    (1 + n) * (1 + β) * kstar = β * (1 - α) * kstar ^ α ∧
    ∃ d k c1 c2 s : ℕ → ℝ, SocsecUnfundedEqm Real.log (fun x => x ^ α)
      (fun x => α * x ^ (α - 1)) β n d k c1 c2 s ∧ k 0 = kstar ∧ 0 < d 0 ∧ c2s < c2 0 ∧
      Real.log c2s < Real.log (c2 0) ∧
      (∀ t, Real.log c1s + β * Real.log c2s < Real.log (c1 t) + β * Real.log (c2 (t + 1))) ∧
      ∀ t, 0 < d t := by
  intro kstar c1s c2s
  have h1α : 0 < 1 - α := by linarith
  set cc := β * (1 - α) / ((1 + n) * (1 + β)) with hcc
  have hccp : 0 < cc := by positivity
  have hK : 0 < kstar := Real.rpow_pos_of_pos hccp _
  have hexp : 1 / (1 - α) * (α - 1) = -1 := by field_simp; ring
  have hP : kstar ^ (α - 1) = cc⁻¹ := by
    change (cc ^ (1 / (1 - α))) ^ (α - 1) = cc⁻¹
    rw [← Real.rpow_mul hccp.le, hexp, Real.rpow_neg_one]
  have hKa : kstar ^ α = kstar * cc⁻¹ := by
    have h := Real.rpow_sub_one hK.ne' α
    rw [hP, eq_div_iff hK.ne'] at h
    linarith
  have hss : (1 + n) * (1 + β) * kstar = β * (1 - α) * kstar ^ α := by
    rw [hKa, hcc]; field_simp
  have hc1v : c1s = (1 + n) * kstar / β := by
    change kstar ^ α - kstar * (α * kstar ^ (α - 1)) - (1 + n) * kstar = _
    rw [hKa, hP, hcc]; field_simp; ring
  have hc1p : 0 < c1s := by rw [hc1v]; positivity
  have hc2p : 0 < c2s := by
    change 0 < α * kstar ^ (α - 1) * ((1 + n) * kstar)
    rw [hP]; positivity
  set kG := (α / (1 + n)) ^ (1 / (1 - α)) with hkG
  have hαn : 0 < α / (1 + n) := div_pos hα0 hn
  have hkGp : 0 < kG := Real.rpow_pos_of_pos hαn _
  have hG : α * kG ^ (α - 1) = 1 + n := by
    rw [hkG, ← Real.rpow_mul hαn.le, hexp, Real.rpow_neg_one]; field_simp
  have hdi : α * kstar ^ (α - 1) < 1 + n := by
    rw [hP, hcc, inv_div, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at hineff
    nlinarith
  have heul : c1s⁻¹ = β * (α * kstar ^ (α - 1)) * c2s⁻¹ := by
    change c1s⁻¹ = β * (α * kstar ^ (α - 1)) * (α * kstar ^ (α - 1) * ((1 + n) * kstar))⁻¹
    rw [hc1v, hP]; field_simp
  refine ⟨hss, ?_⟩
  obtain ⟨d, k, c1, c2, s, heqm, hk0, hd0, h1, h2, hgen, hstr, heu, hline⟩ :=
    proposition_9_8 (u := Real.log) (up := fun c => c⁻¹) (f := fun x => x ^ α)
    (fp := fun x => α * x ^ (α - 1)) hn hβ strictConcaveOn_log_Ioi.concaveOn
    Real.strictMonoOn_log (fun c hc => Real.hasDerivAt_log hc.ne')
    (continuousOn_inv₀.mono fun x hx => ne_of_gt hx)
    (fun a ha b hb hab => (inv_lt_inv₀ hb ha).2 hab) (fun c hc => inv_pos.2 hc)
    tendsto_inv_nhdsGT_zero (Real.strictConcaveOn_rpow hα0 hα1)
    (fun k hk => Real.hasDerivAt_rpow_const (Or.inl hk.ne'))
    (Real.strictMonoOn_rpow_Ici_of_exponent_pos hα0) hK hkGp hG hdi rfl rfl hc1p hc2p heul
  refine ⟨d, k, c1, c2, s, heqm, hk0, hd0, h1, h2, hgen, fun t => ?_⟩
  rcases t with _ | t
  · exact hd0
  rw [(hstr t).2.2.2]
  have hX : 0 < c1 0 := ((heqm.2.2 0).1.1.2.2.1)
  have hY : 0 < c2 1 := ((heqm.2.2 0).1.1.2.2.2)
  have hYX : c2 1 = β * (1 + n) * c1 0 := by
    field_simp at heu; linarith
  have hkGa : kG ^ α = kG * (1 + n) / α := by
    have h := Real.rpow_sub_one hkGp.ne' α
    rw [eq_div_iff hkGp.ne'] at h
    field_simp
    nlinarith
  rw [hkGa, hYX] at hline
  rw [hYX]
  have hdiv : β * (1 + n) * c1 0 / (1 + n) = β * c1 0 := by field_simp
  rw [hdiv]
  have hab : α * (1 + β) < β * (1 - α) := by
    rw [lt_div_iff₀ (by positivity)] at hineff; linarith
  have hlin : c1 0 * (1 + β) = kG * (1 + n) * (1 - α) / α := by
    field_simp at hline ⊢; linarith
  have hkn : 0 < kG * (1 + n) := mul_pos hkGp hn
  have key : (1 + β) * (β * c1 0 - (1 + n) * kG) =
      kG * (1 + n) * (β * (1 - α) - α * (1 + β)) / α := by
    have : (1 + β) * (β * c1 0) = β * (c1 0 * (1 + β)) := by ring
    rw [mul_sub, this, hlin]; field_simp
  have hpos : 0 < kG * (1 + n) * (β * (1 - α) - α * (1 + β)) / α := by
    apply div_pos _ hα0; exact mul_pos hkn (by linarith)
  rw [← key] at hpos
  exact pos_of_mul_pos_right hpos (by linarith)

/-- Acemoglu, Exercise 9.14, MS pp. 378–379: if the competitive steady state is dynamically
efficient (`f′(k*) > 1 + n`), then in any competitive equilibrium from `k(0) = k*` with an
unfunded scheme paying `d(0) > 0` the current old are strictly better off and some generation is
strictly worse off. From Miao's `op_pareto_optimal_of_lt_golden` (with `f_Miao(k) = f(k) − k`). -/
theorem exercise_9_14 {u up f fp : ℝ → ℝ} {β n kstar c1s c2s : ℝ} (hn : 0 < 1 + n) (hβ : 0 < β)
    (huc : ConcaveOn ℝ (Set.Ioi 0) u) (hum : StrictMonoOn u (Set.Ioi 0))
    (hu1 : HasDerivAt u (up c1s) c1s) (hu2 : HasDerivAt u (up c2s) c2s) (hup : 0 < up c2s)
    (hfc : ConcaveOn ℝ (Set.Ici 0) f) (hks : 0 < kstar) (hfd : HasDerivAt f (fp kstar) kstar)
    (heff : 1 + n < fp kstar) (hc1 : 0 < c1s) (hc2 : 0 < c2s)
    (hss : f kstar = (1 + n) * kstar + c1s + c2s / (1 + n))
    (hc2s : c2s = fp kstar * ((1 + n) * kstar)) (heul : up c1s = β * fp kstar * up c2s)
    {d k c1 c2 s : ℕ → ℝ} (heqm : SocsecUnfundedEqm u f fp β n d k c1 c2 s) (hk0 : k 0 = kstar)
    (hd0 : 0 < d 0) :
    u c2s < u (c2 0) ∧ ∃ t, u (c1 t) + β * u (c2 (t + 1)) < u c1s + β * u c2s := by
  obtain ⟨hk, hold, hgen⟩ := heqm
  have hc20 : c2s < c2 0 := by rw [hold, hk0, hc2s]; nlinarith
  have hold' : u c2s < u (c2 0) := hum (Set.mem_Ioi.2 hc2) (Set.mem_Ioi.2 (by linarith)) hc20
  refine ⟨hold', ?_⟩
  by_contra hall
  push Not at hall
  -- the equilibrium allocation is feasible in Miao's notation
  have hbind := fun t => socsec_unfunded_binding hβ hum (hgen t).1
  have hc2t : ∀ t, c2 t = fp (k t) * ((1 + n) * k t) + (1 + n) * d t := by
    intro t
    rcases t with _ | t
    · exact hold
    · rw [(hbind t).2, ← (hgen t).2]
  have hfeas : Miao.OverlappingGenerations.OPFeasible (fun x => f x - x) (1 + n) k c1 c2 := by
    intro t
    have hpos := (hgen t).1.1
    refine ⟨hk t, hpos.2.2.1, ?_, ?_⟩
    · rcases t with _ | t
      · linarith
      · exact (hgen t).1.1.2.2.2
    · have h1 := (hbind t).1
      have h2 := hc2t t
      have h3 := (hgen t).2
      have e : c2 t / (1 + n) = fp (k t) * k t + d t := by rw [h2]; field_simp
      rw [e]
      linarith
  have hfcM : ConcaveOn ℝ (Set.Ici 0) (fun x => f x - x) := by
    have h := hfc.add (convexOn_id (convex_Ici (0 : ℝ))).neg
    convert h using 1
    funext x
    simp [sub_eq_add_neg]
  have hno := Miao.OverlappingGenerations.op_pareto_optimal_of_lt_golden (u := u) (up := up)
    (f := fun x => f x - x) (β := β) (gn := 1 + n) (kstar := kstar) (cy := c1s) (co := c2s)
    (fps := fp kstar - 1) hn hβ huc hum hu1 hu2 hup (by rw [heul]; ring) hfcM hks
    (hfd.sub (hasDerivAt_id kstar)) (by linarith) hc1 hc2 (by linarith)
  exact hno ⟨k, c1, c2, hfeas, hk0, hold'.le, hall, Or.inl hold'⟩

end Unfunded

end Acemoglu.OverlappingGenerations

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Overlapping generations with impure altruism (Acemoglu §9.6)

Acemoglu, *Introduction to Modern Economic Growth*, §9.6, MS pp. 360–364, and Exercises 9.16,
9.18, 9.20. Dynasties `i` form a probability space `(I, μ)` (the book's `[0, 1]`); `B t i` is the
bequest received by the adult of dynasty `i` at date `t` (the book's `bᵢ(t−1)`), so that
`k(t) = ∫ B t dμ` (9.26). Technology satisfies the Solow library's `Technology` (Assumptions 1–2),
with `w(k) = f(k) − kf′(k)` (9.24) and `R(k) = f′(k)` (9.25).

* The individual's problem `max a log c + b log b′` s.t. `c + b′ ≤ y` has the unique solution
  `c = ay/(a+b)`, `b′ = by/(a+b)` (`altruism_optimal_iff`); with `(a, b) = (1, β)` this is (9.27),
  `bᵢ = βyᵢ/(1+β)` (`equation_9_27`).
* Definition 9.2 (`AltruismEqm`); every equilibrium follows the linear bequest rule
  (`altruism_rule_of_eqm`); aggregating gives (9.28) `k(t+1) = βf(k(t))/(1+β)`
  (`equation_9_28`).
* Proposition 9.9: there is a unique equilibrium from any nonnegative initial distribution with
  positive mean (`proposition_9_9_exists_unique`); (9.29) has a unique positive solution `k*` and
  `k(t)` converges monotonically to it (`equation_9_29`, `proposition_9_9_aggregate`, from the
  discrete Solow theorem `Solow1956.DiscreteTime.general_solow` with `δ = 1`, `γ = 1`);
  `R* < (1+β)/β` (`proposition_9_9_R_lt`); (9.30) `b* = βw*/(1 + β(1 − R*))` is the fixed point
  of the steady-state bequest map and equals `k*` (`equation_9_30`); and every dynasty's bequest
  converges to `b*`, so wealth converges to full equality (`proposition_9_9_bequest`,
  `proposition_9_9`). The convergence of the non-autonomous linear recursion
  `x(t+1) = a(t) + ρ(t)x(t)` is `altruism_linear_tendsto`.
* Exercise 9.16: with utility `c^η b^{1−η}` the bequest is `(1−η)y` (`exercise_9_16_optimal`), so
  the economy is the same with saving share `1 − η` (`exercise_9_16`).
* Exercise 9.18 (`f(k) = Ak^α`): the gap between two dynasties is multiplied by `sR(k(t))`, and
  from a low enough `k(0)` it widens (`exercise_9_18_gap`, `exercise_9_18`).
* Exercise 9.20: with `f(k) = k^α` and `α < β/(1+β)` the steady state exceeds the golden rule
  `f′(k_gold) = 1` (`exercise_9_20_general`, instance `exercise_9_20`).
-/

namespace Acemoglu.OverlappingGenerations

open Filter Topology MeasureTheory Solow1956.Neoclassical

section Individual

/-- The individual's problem (9.22)–(9.23) with weights `a` on `log c` and `b` on `log b′`:
`(c, x)` is feasible (`c, x > 0`, `c + x ≤ y`) and maximises `a log c + b log x`. -/
def AltruismOptimal (a b y c x : ℝ) : Prop :=
  0 < c ∧ 0 < x ∧ c + x ≤ y ∧ ∀ c' x', 0 < c' → 0 < x' → c' + x' ≤ y →
    a * Real.log c' + b * Real.log x' ≤ a * Real.log c + b * Real.log x

/-- `log z ≤ log z₀ + z/z₀ − 1`, with equality only at `z = z₀`. -/
theorem altruism_log_le {z z0 : ℝ} (hz : 0 < z) (hz0 : 0 < z0) :
    Real.log z ≤ Real.log z0 + z / z0 - 1 ∧ (z ≠ z0 → Real.log z < Real.log z0 + z / z0 - 1) := by
  have hq : 0 < z / z0 := div_pos hz hz0
  have e : Real.log (z / z0) = Real.log z - Real.log z0 := Real.log_div hz.ne' hz0.ne'
  refine ⟨by linarith [Real.log_le_sub_one_of_pos hq], fun hne => ?_⟩
  have hne' : z / z0 ≠ 1 := by
    intro h
    exact hne (by field_simp at h; linarith)
  linarith [Real.log_lt_sub_one_of_pos hq hne']

/-- Any feasible plan is weakly worse than `(ay/(a+b), by/(a+b))`, strictly unless equal. -/
theorem altruism_value_le {a b y c' x' : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : 0 < y)
    (hc' : 0 < c') (hx' : 0 < x') (hbud : c' + x' ≤ y) :
    a * Real.log c' + b * Real.log x' ≤
        a * Real.log (a * y / (a + b)) + b * Real.log (b * y / (a + b)) ∧
      ((c' ≠ a * y / (a + b) ∨ x' ≠ b * y / (a + b)) →
        a * Real.log c' + b * Real.log x' <
          a * Real.log (a * y / (a + b)) + b * Real.log (b * y / (a + b))) := by
  have hc0 : 0 < a * y / (a + b) := by positivity
  have hx0 : 0 < b * y / (a + b) := by positivity
  obtain ⟨h1, h1s⟩ := altruism_log_le hc' hc0
  obtain ⟨h2, h2s⟩ := altruism_log_le hx' hx0
  have hab : 0 < a + b := by linarith
  have key : a * (c' / (a * y / (a + b)) - 1) + b * (x' / (b * y / (a + b)) - 1) =
      (a + b) * ((c' + x') / y - 1) := by
    field_simp
    ring
  have hle : (a + b) * ((c' + x') / y - 1) ≤ 0 := by
    have : (c' + x') / y ≤ 1 := by rw [div_le_one hy]; exact hbud
    nlinarith
  refine ⟨by nlinarith, fun hne => ?_⟩
  rcases hne with hne | hne
  · have := h1s hne; nlinarith
  · have := h2s hne; nlinarith

/-- The individual's problem has the unique solution `c = ay/(a+b)`, `b′ = by/(a+b)`. -/
theorem altruism_optimal_iff {a b y c x : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) :
    AltruismOptimal a b y c x ↔ c = a * y / (a + b) ∧ x = b * y / (a + b) := by
  have hab : 0 < a + b := by linarith
  constructor
  · rintro ⟨hc, hx, hbud, hmax⟩
    by_contra hne
    rw [not_and_or] at hne
    have hs := (altruism_value_le ha hb hy hc hx hbud).2 hne
    have := hmax (a * y / (a + b)) (b * y / (a + b)) (by positivity) (by positivity)
      (by rw [← add_div, ← add_mul, mul_div_right_comm, div_self hab.ne', one_mul])
    linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨by positivity, by positivity, ?_, fun c' x' hc' hx' hbud =>
      (altruism_value_le ha hb hy hc' hx' hbud).1⟩
    rw [← add_div, ← add_mul, mul_div_right_comm, div_self hab.ne', one_mul]

/-- Acemoglu, (9.27), MS p. 362: with `log c + β log b`, the bequest is `b = βy/(1+β)` (and
consumption `y/(1+β)`), the unique solution of (9.22)–(9.23). -/
theorem equation_9_27 {β y c x : ℝ} (hβ : 0 < β) (hy : 0 < y) :
    AltruismOptimal 1 β y c x ↔ c = y / (1 + β) ∧ x = β / (1 + β) * y := by
  rw [altruism_optimal_iff one_pos hβ hy, one_mul, div_mul_eq_mul_div]

/-- The optimal choice under the Cobb–Douglas warm glow `c^η b^{1−η}` (Exercise 9.16). -/
def AltruismCDOptimal (η y c x : ℝ) : Prop :=
  0 < c ∧ 0 < x ∧ c + x ≤ y ∧ ∀ c' x', 0 < c' → 0 < x' → c' + x' ≤ y →
    c' ^ η * x' ^ (1 - η) ≤ c ^ η * x ^ (1 - η)

/-- Acemoglu, Exercise 9.16, MS p. 379: with utility `c^η b^{1−η}`, `η ∈ (0, 1)`, the unique
optimum is `c = ηy`, bequest `b = (1−η)y` (maximising `c^η b^{1−η}` is maximising
`η log c + (1−η) log b`). -/
theorem exercise_9_16_optimal {η y c x : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hy : 0 < y) :
    AltruismCDOptimal η y c x ↔ c = η * y ∧ x = (1 - η) * y := by
  have hb : 0 < 1 - η := by linarith
  have key : ∀ c x : ℝ, 0 < c → 0 < x →
      c ^ η * x ^ (1 - η) = Real.exp (η * Real.log c + (1 - η) * Real.log x) := by
    intro c x hc hx
    rw [Real.rpow_def_of_pos hc, Real.rpow_def_of_pos hx, ← Real.exp_add]
    ring_nf
  have hiff : AltruismCDOptimal η y c x ↔ AltruismOptimal η (1 - η) y c x := by
    unfold AltruismCDOptimal AltruismOptimal
    constructor
    · rintro ⟨hc, hx, hbud, hmax⟩
      refine ⟨hc, hx, hbud, fun c' x' hc' hx' hb' => ?_⟩
      have := hmax c' x' hc' hx' hb'
      rwa [key c' x' hc' hx', key c x hc hx, Real.exp_le_exp] at this
    · rintro ⟨hc, hx, hbud, hmax⟩
      refine ⟨hc, hx, hbud, fun c' x' hc' hx' hb' => ?_⟩
      rw [key c' x' hc' hx', key c x hc hx, Real.exp_le_exp]
      exact hmax c' x' hc' hx' hb'
  rw [hiff, altruism_optimal_iff hη0 hb hy]
  simp

end Individual

section Equilibrium

variable {I : Type*} [MeasurableSpace I]

/-- Acemoglu, Definition 9.2, MS p. 362: an equilibrium with warm-glow preferences
`a log c + b log b′` (the book: `a = 1`, `b = β`): bequest distributions `B t` (integrable),
`k(t) = ∫ B t dμ` (9.26), and every adult's `(c, B(t+1))` solves (9.22)–(9.23) at income
`w(k(t)) + R(k(t))B t i`, with `w(k) = f(k) − kf′(k)`, `R(k) = f′(k)`. -/
def AltruismEqm (μ : Measure I) (a b : ℝ) (f fp : ℝ → ℝ) (B c : ℕ → I → ℝ) (k : ℕ → ℝ) : Prop :=
  ∀ t, Integrable (B t) μ ∧ k t = ∫ i, B t i ∂μ ∧ ∀ i,
    AltruismOptimal a b (f (k t) - k t * fp (k t) + fp (k t) * B t i) (c t i) (B (t + 1) i)

/-- Bequest dynamics under a linear rule `B(t+1) = s(w(k(t)) + R(k(t))B(t))`, with `k = ∫ B`. -/
def AltruismRule (μ : Measure I) (s : ℝ) (f fp : ℝ → ℝ) (B : ℕ → I → ℝ) (k : ℕ → ℝ) : Prop :=
  ∀ t, Integrable (B t) μ ∧ k t = ∫ i, B t i ∂μ ∧ ∀ i,
    B (t + 1) i = s * (f (k t) - k t * fp (k t) + fp (k t) * B t i)

/-- In an equilibrium, bequests follow the linear rule with share `b/(a+b)` (`β/(1+β)` in the
book). -/
theorem altruism_rule_of_eqm {μ : Measure I} {a b : ℝ} {f fp : ℝ → ℝ} {B c : ℕ → I → ℝ}
    {k : ℕ → ℝ} (ha : 0 < a) (hb : 0 < b) (h : AltruismEqm μ a b f fp B c k) :
    AltruismRule μ (b / (a + b)) f fp B k := by
  intro t
  refine ⟨(h t).1, (h t).2.1, fun i => ?_⟩
  have hopt := (h t).2.2 i
  have hy : 0 < f (k t) - k t * fp (k t) + fp (k t) * B t i := by
    obtain ⟨hc, hx, hbud, -⟩ := hopt
    linarith
  rw [((altruism_optimal_iff ha hb hy).1 hopt).2]
  ring

/-- Acemoglu, (9.28), MS p. 363: aggregating the bequest rule over dynasties,
`k(t+1) = s f(k(t))` (with `s = β/(1+β)`), using `w(k) + R(k)k = f(k)`. The aggregate dynamics do
not depend on the distribution. -/
theorem equation_9_28 {μ : Measure I} [IsProbabilityMeasure μ] {s : ℝ} {f fp : ℝ → ℝ}
    {B : ℕ → I → ℝ} {k : ℕ → ℝ} (h : AltruismRule μ s f fp B k) (t : ℕ) :
    k (t + 1) = s * f (k t) := by
  obtain ⟨hint, hk, hB⟩ := h t
  rw [(h (t + 1)).2.1]
  have e : (fun i => B (t + 1) i) = fun i => s * (f (k t) - k t * fp (k t) + fp (k t) * B t i) :=
    funext hB
  rw [e, integral_const_mul, integral_add (integrable_const _) (hint.const_mul _),
    integral_const_mul, integral_const, ← hk]
  simp only [probReal_univ, one_smul]
  ring

/-- The bequest distributions generated by the linear rule from `B₀`. -/
noncomputable def altruismPath (μ : Measure I) (s : ℝ) (f fp : ℝ → ℝ) (B0 : I → ℝ) : ℕ → I → ℝ
  | 0 => B0
  | t + 1 => fun i => s * (f (∫ j, altruismPath μ s f fp B0 t j ∂μ) -
      (∫ j, altruismPath μ s f fp B0 t j ∂μ) * fp (∫ j, altruismPath μ s f fp B0 t j ∂μ) +
      fp (∫ j, altruismPath μ s f fp B0 t j ∂μ) * altruismPath μ s f fp B0 t i)

/-- The generated path follows the rule. -/
theorem altruism_path_rule {μ : Measure I} [IsFiniteMeasure μ] {s : ℝ} {f fp : ℝ → ℝ}
    {B0 : I → ℝ} (hB0 : Integrable B0 μ) :
    AltruismRule μ s f fp (altruismPath μ s f fp B0)
      (fun t => ∫ i, altruismPath μ s f fp B0 t i ∂μ) := by
  have hint : ∀ t, Integrable (altruismPath μ s f fp B0 t) μ := by
    intro t
    induction t with
    | zero => exact hB0
    | succ t ih => exact ((integrable_const _).add (ih.const_mul _)).const_mul s
  exact fun t => ⟨hint t, rfl, fun i => rfl⟩

/-- Under the rule, two bequest paths with the same start coincide. -/
theorem altruism_rule_unique {μ : Measure I} {s : ℝ} {f fp : ℝ → ℝ} {B B' : ℕ → I → ℝ}
    {k k' : ℕ → ℝ} (h : AltruismRule μ s f fp B k) (h' : AltruismRule μ s f fp B' k')
    (h0 : B 0 = B' 0) : B = B' ∧ k = k' := by
  have hB : ∀ t, B t = B' t := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih =>
      funext i
      rw [(h t).2.2 i, (h' t).2.2 i, (h t).2.1, (h' t).2.1, ih]
  refine ⟨funext hB, funext fun t => ?_⟩
  rw [(h t).2.1, (h' t).2.1, hB t]

/-- Along the rule from a nonnegative `B₀` with positive mean, with `w > 0`, `R > 0` on
`k > 0`, bequests stay nonnegative and capital positive. -/
theorem altruism_rule_pos {μ : Measure I} [IsProbabilityMeasure μ] {s : ℝ} {f fp : ℝ → ℝ}
    {B : ℕ → I → ℝ} {k : ℕ → ℝ} (hs : 0 < s) (hw : ∀ x, 0 < x → 0 < f x - x * fp x)
    (hR : ∀ x, 0 < x → 0 < fp x) (h : AltruismRule μ s f fp B k) (hB0 : ∀ i, 0 ≤ B 0 i)
    (hk0 : 0 < k 0) : ∀ t, 0 < k t ∧ ∀ i, 0 ≤ B t i := by
  intro t
  induction t with
  | zero => exact ⟨hk0, hB0⟩
  | succ t ih =>
    obtain ⟨hk, hBt⟩ := ih
    refine ⟨?_, fun i => ?_⟩
    · rw [equation_9_28 h t]
      have : 0 < f (k t) := by
        have := hw (k t) hk
        have := mul_pos hk (hR (k t) hk)
        linarith
      positivity
    · rw [(h t).2.2 i]
      have := hw (k t) hk
      have := mul_nonneg (hR (k t) hk).le (hBt i)
      positivity

/-- Acemoglu, Proposition 9.9 (existence and uniqueness), MS p. 364: from any integrable,
nonnegative initial distribution `B₀` with positive mean there is exactly one equilibrium
(Definition 9.2, `a = 1`, `b = β`). -/
theorem proposition_9_9_exists_unique {μ : Measure I} [IsProbabilityMeasure μ] {β : ℝ}
    {f : ℝ → ℝ} (hf : Technology f) (hβ : 0 < β) {B0 : I → ℝ} (hB0 : Integrable B0 μ)
    (hB0n : ∀ i, 0 ≤ B0 i) (hk0 : 0 < ∫ i, B0 i ∂μ) :
    ∃ B c : ℕ → I → ℝ, ∃ k : ℕ → ℝ, AltruismEqm μ 1 β f (deriv f) B c k ∧ B 0 = B0 ∧
      ∀ B' c' : ℕ → I → ℝ, ∀ k' : ℕ → ℝ, AltruismEqm μ 1 β f (deriv f) B' c' k' → B' 0 = B0 →
        B' = B ∧ c' = c ∧ k' = k := by
  have hw : ∀ x, 0 < x → 0 < f x - x * deriv f x := fun x hx => by
    have := hf.output_gap hx; linarith
  have hR : ∀ x, 0 < x → 0 < deriv f x := hf.marginal_positive
  set s := β / (1 + β) with hs
  have hspos : 0 < s := by positivity
  set B := altruismPath μ s f (deriv f) B0 with hBdef
  set k : ℕ → ℝ := fun t => ∫ i, B t i ∂μ with hkdef
  have hrule : AltruismRule μ s f (deriv f) B k := altruism_path_rule hB0
  have hpos := altruism_rule_pos hspos hw hR hrule hB0n hk0
  set c : ℕ → I → ℝ := fun t i => (f (k t) - k t * deriv f (k t) + deriv f (k t) * B t i) /
    (1 + β) with hcdef
  have hy : ∀ t i, 0 < f (k t) - k t * deriv f (k t) + deriv f (k t) * B t i := fun t i => by
    have := hw (k t) (hpos t).1
    have := mul_nonneg (hR (k t) (hpos t).1).le ((hpos t).2 i)
    linarith
  have heqm : AltruismEqm μ 1 β f (deriv f) B c k := by
    intro t
    refine ⟨(hrule t).1, rfl, fun i => ?_⟩
    rw [equation_9_27 hβ (hy t i), (hrule t).2.2 i]
    exact ⟨rfl, rfl⟩
  refine ⟨B, c, k, heqm, rfl, fun B' c' k' heqm' h0 => ?_⟩
  have hrule' := altruism_rule_of_eqm one_pos hβ heqm'
  have hsimp : β / (1 + β) = s := rfl
  rw [hsimp] at hrule'
  obtain ⟨hBB, hkk⟩ := altruism_rule_unique hrule' hrule (by rw [h0]; rfl)
  refine ⟨hBB, funext fun t => funext fun i => ?_, hkk⟩
  have hopt := (heqm' t).2.2 i
  rw [hBB, hkk] at hopt
  rw [((equation_9_27 hβ (hy t i)).1 hopt).1]

end Equilibrium

section Dynamics

/-- The discrete Solow map with `δ = 1` and `γ = 1` is `k ↦ s f(k)`. -/
theorem altruism_next_eq {f : ℝ → ℝ} {s k : ℝ} :
    Solow1956.DiscreteTime.next f s 1 1 k = s * f k := by
  simp [Solow1956.DiscreteTime.next]

/-- The parameters `(s, δ, γ) = (s, 1, 1)` are admissible for the discrete Solow theorem. -/
theorem altruism_params {s : ℝ} (hs : 0 < s) : Solow1956.DiscreteTime.Params s 1 1 :=
  ⟨hs, le_rfl, one_pos, by norm_num⟩

/-- Acemoglu, (9.29), MS p. 363: `k* = s f(k*)` has a unique positive solution. -/
theorem equation_9_29 {f : ℝ → ℝ} (hf : Technology f) {s : ℝ} (hs : 0 < s) :
    ∃ ks, 0 < ks ∧ ks = s * f ks ∧ ∀ k, 0 < k → k = s * f k → k = ks := by
  obtain ⟨ks, hks, hfix, huniq, -⟩ :=
    Solow1956.DiscreteTime.general_solow hf (altruism_params hs) one_pos
  refine ⟨ks, hks, by rw [altruism_next_eq] at hfix; exact hfix.symm, fun k hk he => ?_⟩
  exact huniq k hk (by rw [altruism_next_eq]; exact he.symm)

/-- Acemoglu, Proposition 9.9 (aggregate dynamics), MS p. 364: along `k(t+1) = s f(k(t))` from
`k(0) > 0`, `k(t)` is positive, monotone towards `k*` and converges to it. -/
theorem proposition_9_9_aggregate {f : ℝ → ℝ} (hf : Technology f) {s ks : ℝ} (hs : 0 < s)
    (hks : 0 < ks) (hfix : ks = s * f ks) {k : ℕ → ℝ} (hk0 : 0 < k 0)
    (hk : ∀ t, k (t + 1) = s * f (k t)) :
    (∀ t, 0 < k t) ∧ (k 0 < ks → StrictMono k ∧ ∀ t, k t < ks) ∧
      (ks < k 0 → StrictAnti k ∧ ∀ t, ks < k t) ∧ Tendsto k atTop (𝓝 ks) := by
  obtain ⟨ks', hks', hfix', huniq, l, hl0, hl, hlow, hhigh, -, -, hlim, hall⟩ :=
    Solow1956.DiscreteTime.general_solow hf (altruism_params hs) hk0
  have he : ks = ks' := huniq ks hks (by rw [altruism_next_eq]; exact hfix.symm)
  have hkl : k = l := hall k rfl (fun t => by rw [altruism_next_eq]; exact hk t)
  subst he
  subst hkl
  exact ⟨fun t => (hl t).1, hlow, hhigh, hlim⟩

/-- Acemoglu, MS p. 364: at the steady state `R* = f′(k*) < f(k*)/k* = 1/s`; with
`s = β/(1+β)`, `R* < (1+β)/β`. -/
theorem proposition_9_9_R_lt {f : ℝ → ℝ} (hf : Technology f) {β ks : ℝ} (hβ : 0 < β)
    (hks : 0 < ks) (hfix : ks = β / (1 + β) * f ks) : deriv f ks < (1 + β) / β := by
  have hgap := hf.output_gap hks
  have e : f ks = (1 + β) / β * ks := by
    conv_rhs => rw [hfix]
    field_simp
  rw [e] at hgap
  exact lt_of_mul_lt_mul_right hgap hks.le

/-- Acemoglu, (9.30), MS p. 363: when `R* < (1+β)/β`, `b* = βw*/(1 + β(1 − R*))` is the fixed
point of the steady-state bequest map `b ↦ β(w* + R*b)/(1+β)`; at the steady state
`w* + R*k* = f(k*)`, `b* = k*`. -/
theorem equation_9_30 {f : ℝ → ℝ} {β ks R : ℝ} (hβ : 0 < β) (hR : R < (1 + β) / β)
    (hfix : ks = β / (1 + β) * f ks) :
    0 < 1 + β * (1 - R) ∧
      β * (f ks - ks * R) / (1 + β * (1 - R)) =
        β / (1 + β) * (f ks - ks * R + R * (β * (f ks - ks * R) / (1 + β * (1 - R)))) ∧
      β * (f ks - ks * R) / (1 + β * (1 - R)) = ks := by
  have hd : 0 < 1 + β * (1 - R) := by
    rw [lt_div_iff₀ hβ] at hR; nlinarith
  refine ⟨hd, ?_, ?_⟩
  · field_simp
    ring
  · rw [div_eq_iff hd.ne']
    have e : f ks = (1 + β) / β * ks := by
      conv_rhs => rw [hfix]
      field_simp
    rw [e]
    field_simp
    ring

/-- Convergence of the non-autonomous linear recursion `x(t+1) = a(t) + ρ(t)x(t)` with
`a(t) → A`, `ρ(t) → P < 1`, `ρ(t) ≥ 0`: `x(t) → A/(1 − P)`. -/
theorem altruism_linear_tendsto {a ρ x : ℕ → ℝ} {A P : ℝ} (ha : Tendsto a atTop (𝓝 A))
    (hρ : Tendsto ρ atTop (𝓝 P)) (hρ0 : ∀ t, 0 ≤ ρ t) (hP : P < 1)
    (hx : ∀ t, x (t + 1) = a t + ρ t * x t) : Tendsto x atTop (𝓝 (A / (1 - P))) := by
  set xs := A / (1 - P) with hxs
  have h1P : (1 - P) ≠ 0 := (sub_pos.2 hP).ne'
  have hxsA : A = (1 - P) * xs := by rw [hxs]; field_simp
  set q := (1 + P) / 2 with hq
  have hPq : P < q := by rw [hq]; linarith
  have hq1 : q < 1 := by rw [hq]; linarith
  have hP0 : 0 ≤ P := ge_of_tendsto' hρ hρ0
  have hq0 : 0 ≤ q := by rw [hq]; linarith
  have hε : Tendsto (fun t => a t - A + (ρ t - P) * xs) atTop (𝓝 0) := by
    have := (ha.sub_const A).add ((hρ.sub_const P).mul_const xs)
    simpa using this
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hη : 0 < δ * (1 - q) / 2 := by
    have : 0 < 1 - q := by linarith
    positivity
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 ((hρ.eventually (eventually_le_nhds hPq)).and
    ((Metric.tendsto_nhds.1 hε) _ hη))
  set e0 := |x N1 - xs| with he0
  -- the error bound after `N1`
  have hbound : ∀ m, |x (N1 + m) - xs| ≤ q ^ m * e0 + δ / 2 := by
    intro m
    induction m with
    | zero => simp [he0]; linarith
    | succ m ih =>
      obtain ⟨hρq, hεη⟩ := hN1 (N1 + m) (by omega)
      rw [Real.dist_eq, sub_zero] at hεη
      have e : x (N1 + (m + 1)) - xs =
          (a (N1 + m) - A + (ρ (N1 + m) - P) * xs) + ρ (N1 + m) * (x (N1 + m) - xs) := by
        rw [show N1 + (m + 1) = N1 + m + 1 by ring, hx, hxsA]; ring
      rw [e]
      have h1 := abs_add_le (a (N1 + m) - A + (ρ (N1 + m) - P) * xs)
        (ρ (N1 + m) * (x (N1 + m) - xs))
      rw [abs_mul, abs_of_nonneg (hρ0 _)] at h1
      have h2 : ρ (N1 + m) * |x (N1 + m) - xs| ≤ q * (q ^ m * e0 + δ / 2) :=
        mul_le_mul hρq ih (abs_nonneg _) hq0
      rw [pow_succ]
      nlinarith
  have hpow : Tendsto (fun m => q ^ m * e0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const e0
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hpow.eventually (eventually_lt_nhds (half_pos hδ)))
  refine ⟨N1 + M, fun t ht => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, t = N1 + m := ⟨t - N1, by omega⟩
  rw [Real.dist_eq]
  have := hbound m
  have := hM m (by omega)
  linarith

/-- Acemoglu, Proposition 9.9 (convergence to equality), MS pp. 363–364: if `k(t) → k*` and
`sR* < 1`, every dynasty's bequest `B(t+1) = s(w(k(t)) + R(k(t))B(t))` converges to
`b* = sw*/(1 − sR*)`; with `s = β/(1+β)` this is `βw*/(1 + β(1 − R*))`. -/
theorem proposition_9_9_bequest {f : ℝ → ℝ} (hf : Technology f) {s ks : ℝ} (hs : 0 < s)
    (hks : 0 < ks) (hsR : s * deriv f ks < 1) {k : ℕ → ℝ} (hkpos : ∀ t, 0 < k t)
    (hk : Tendsto k atTop (𝓝 ks)) {b : ℕ → ℝ}
    (hb : ∀ t, b (t + 1) = s * (f (k t) - k t * deriv f (k t) + deriv f (k t) * b t)) :
    Tendsto b atTop (𝓝 (s * (f ks - ks * deriv f ks) / (1 - s * deriv f ks))) := by
  have hcR : ContinuousAt (deriv f) ks :=
    hf.derivative_continuous.continuousAt (Ioi_mem_nhds hks)
  have hcf : ContinuousAt f ks := (hf.differentiable ks hks).continuousAt
  have hR : Tendsto (fun t => deriv f (k t)) atTop (𝓝 (deriv f ks)) := hcR.tendsto.comp hk
  have hfk : Tendsto (fun t => f (k t)) atTop (𝓝 (f ks)) := hcf.tendsto.comp hk
  have hwk : Tendsto (fun t => s * (f (k t) - k t * deriv f (k t))) atTop
      (𝓝 (s * (f ks - ks * deriv f ks))) := (hfk.sub (hk.mul hR)).const_mul s
  have hρ : Tendsto (fun t => s * deriv f (k t)) atTop (𝓝 (s * deriv f ks)) := hR.const_mul s
  exact altruism_linear_tendsto hwk hρ
    (fun t => (mul_pos hs (hf.marginal_positive _ (hkpos t))).le) hsR
    (fun t => by rw [hb t]; ring)

/-- Acemoglu, Proposition 9.9, MS p. 364 (warm glow `log c + β log b`): from any integrable
nonnegative initial distribution with positive mean there is a unique equilibrium; in it
`k(t+1) = βf(k(t))/(1+β)` (9.28), `k(t)` converges monotonically to the unique `k*` of (9.29),
`R* < (1+β)/β`, and every dynasty's bequest converges to `b* = βw*/(1 + β(1 − R*))` (9.30). -/
theorem proposition_9_9 {I : Type*} [MeasurableSpace I] {μ : Measure I} [IsProbabilityMeasure μ]
    {β : ℝ} {f : ℝ → ℝ} (hf : Technology f) (hβ : 0 < β) {B0 : I → ℝ} (hB0 : Integrable B0 μ)
    (hB0n : ∀ i, 0 ≤ B0 i) (hk0 : 0 < ∫ i, B0 i ∂μ) :
    ∃ B c : ℕ → I → ℝ, ∃ k : ℕ → ℝ, ∃ ks : ℝ,
      AltruismEqm μ 1 β f (deriv f) B c k ∧ B 0 = B0 ∧
      (∀ B' c' : ℕ → I → ℝ, ∀ k' : ℕ → ℝ, AltruismEqm μ 1 β f (deriv f) B' c' k' → B' 0 = B0 →
        B' = B ∧ c' = c ∧ k' = k) ∧
      (∀ t, k (t + 1) = β / (1 + β) * f (k t)) ∧
      0 < ks ∧ ks = β / (1 + β) * f ks ∧ (∀ x, 0 < x → x = β / (1 + β) * f x → x = ks) ∧
      (k 0 < ks → StrictMono k) ∧ (ks < k 0 → StrictAnti k) ∧ Tendsto k atTop (𝓝 ks) ∧
      deriv f ks < (1 + β) / β ∧
      ∀ i, Tendsto (fun t => B t i) atTop
        (𝓝 (β * (f ks - ks * deriv f ks) / (1 + β * (1 - deriv f ks)))) := by
  obtain ⟨B, c, k, heqm, hB0', huniq⟩ := proposition_9_9_exists_unique hf hβ hB0 hB0n hk0
  have hs : 0 < β / (1 + β) := by positivity
  have hrule := altruism_rule_of_eqm one_pos hβ heqm
  have h928 := equation_9_28 hrule
  obtain ⟨ks, hks, hfix, hu⟩ := equation_9_29 hf hs
  have hk00 : 0 < k 0 := by rw [(heqm 0).2.1, hB0']; exact hk0
  obtain ⟨hkpos, hlow, hhigh, hlim⟩ := proposition_9_9_aggregate hf hs hks hfix hk00 h928
  have hRlt := proposition_9_9_R_lt hf hβ hks hfix
  have hsR : β / (1 + β) * deriv f ks < 1 := by
    rw [lt_div_iff₀ hβ] at hRlt
    rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
    linarith
  refine ⟨B, c, k, ks, heqm, hB0', huniq, h928, hks, hfix, hu, fun h => (hlow h).1,
    fun h => (hhigh h).1, hlim, hRlt, fun i => ?_⟩
  have hb := proposition_9_9_bequest hf hs hks hsR hkpos hlim (b := fun t => B t i)
    (fun t => (hrule t).2.2 i)
  have e : β / (1 + β) * (f ks - ks * deriv f ks) / (1 - β / (1 + β) * deriv f ks) =
      β * (f ks - ks * deriv f ks) / (1 + β * (1 - deriv f ks)) := by
    have hd : 0 < 1 + β * (1 - deriv f ks) := (equation_9_30 hβ hRlt hfix).1
    have h1 : 1 - β / (1 + β) * deriv f ks = (1 + β * (1 - deriv f ks)) / (1 + β) := by
      field_simp; ring
    rw [h1]
    field_simp
  rwa [e] at hb

/-- Acemoglu, Exercise 9.16, MS p. 379: with `c^η b^{1−η}` the equilibrium bequest rule has share
`1 − η`, so `k(t+1) = (1−η)f(k(t))` and the conclusions of Proposition 9.9 hold with
`β/(1+β)` replaced by `1 − η`: a unique positive steady state `k* = (1−η)f(k*)`, monotone
convergence, and convergence of every dynasty to `b* = (1−η)w*/(1 − (1−η)R*)`. -/
theorem exercise_9_16 {I : Type*} [MeasurableSpace I] {μ : Measure I} [IsProbabilityMeasure μ]
    {η : ℝ} {f : ℝ → ℝ} (hf : Technology f) (hη0 : 0 < η) (hη1 : η < 1) {B c : ℕ → I → ℝ}
    {k : ℕ → ℝ} (heqm : AltruismEqm μ η (1 - η) f (deriv f) B c k) (hk0 : 0 < k 0) :
    (∀ t, k (t + 1) = (1 - η) * f (k t)) ∧
      ∃ ks, 0 < ks ∧ ks = (1 - η) * f ks ∧ Tendsto k atTop (𝓝 ks) ∧
        ∀ i, Tendsto (fun t => B t i) atTop
          (𝓝 ((1 - η) * (f ks - ks * deriv f ks) / (1 - (1 - η) * deriv f ks))) := by
  have hs : 0 < 1 - η := by linarith
  have hrule := altruism_rule_of_eqm hη0 hs heqm
  have e : (1 - η) / (η + (1 - η)) = 1 - η := by rw [show η + (1 - η) = 1 by ring, div_one]
  rw [e] at hrule
  have h928 := equation_9_28 hrule
  obtain ⟨ks, hks, hfix, -⟩ := equation_9_29 hf hs
  obtain ⟨hkpos, -, -, hlim⟩ := proposition_9_9_aggregate hf hs hks hfix hk0 h928
  have hsR : (1 - η) * deriv f ks < 1 := by
    have h1 := mul_lt_mul_of_pos_left (hf.output_gap hks) hs
    rw [← hfix] at h1
    have h2 : ((1 - η) * deriv f ks) * ks < 1 * ks := by linarith
    exact lt_of_mul_lt_mul_right h2 hks.le
  exact ⟨h928, ks, hks, hfix, hlim, fun i =>
    proposition_9_9_bequest hf hs hks hsR hkpos hlim (fun t => (hrule t).2.2 i)⟩

end Dynamics

section Exercises

/-- Acemoglu, Exercise 9.18, MS p. 379: under the bequest rule the gap between two dynasties
evolves as `B(t+1)i − B(t+1)j = sR(k(t))(B(t)i − B(t)j)`; with `f(k) = Ak^α`,
`R(k) = αAk^{α−1}`. -/
theorem exercise_9_18_gap {I : Type*} [MeasurableSpace I] {μ : Measure I} {s : ℝ}
    {f fp : ℝ → ℝ} {B : ℕ → I → ℝ} {k : ℕ → ℝ} (h : AltruismRule μ s f fp B k) (t : ℕ)
    (i j : I) : B (t + 1) i - B (t + 1) j = s * fp (k t) * (B t i - B t j) := by
  rw [(h t).2.2 i, (h t).2.2 j]
  ring

/-- Acemoglu, Exercise 9.18, MS p. 379: with `f(k) = Ak^α` there is an initial capital stock from
which wealth inequality between any two unequal dynasties increases in the first period
(`sR(k(0)) > 1`); it can only be temporary, by Proposition 9.9. -/
theorem exercise_9_18 {I : Type*} [MeasurableSpace I] {μ : Measure I} {s A α : ℝ} (hs : 0 < s)
    (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ k0, 0 < k0 ∧ ∀ (B : ℕ → I → ℝ) (k : ℕ → ℝ),
      AltruismRule μ s (fun x => A * x ^ α) (fun x => α * A * x ^ (α - 1)) B k → k 0 = k0 →
        ∀ i j, B 0 i ≠ B 0 j → |B 0 i - B 0 j| < |B 1 i - B 1 j| := by
  set c := s * α * A / 2 with hc
  have hcpos : 0 < c := by positivity
  set k0 := c ^ (1 / (1 - α)) with hk0
  have hk0pos : 0 < k0 := Real.rpow_pos_of_pos hcpos _
  have hpow : k0 ^ (α - 1) = c⁻¹ := by
    rw [hk0, ← Real.rpow_mul hcpos.le]
    have : 1 / (1 - α) * (α - 1) = -1 := by
      have : (1 - α) ≠ 0 := by linarith
      field_simp; ring
    rw [this, Real.rpow_neg_one]
  have hfac : 1 < s * (α * A * k0 ^ (α - 1)) := by
    rw [hpow, hc]
    field_simp
    norm_num
  refine ⟨k0, hk0pos, fun B k h hk i j hne => ?_⟩
  have key : B 1 i - B 1 j = (s * (α * A * k0 ^ (α - 1))) * (B 0 i - B 0 j) := by
    rw [exercise_9_18_gap h 0 i j, hk, mul_assoc]
  rw [key, abs_mul]
  have hpos : 0 < |B 0 i - B 0 j| := abs_pos.2 (sub_ne_zero.2 hne)
  rw [abs_of_pos (by linarith : (0 : ℝ) < s * (α * A * k0 ^ (α - 1)))]
  nlinarith

/-- Acemoglu, Exercise 9.20, MS p. 379: in the warm-glow economy (`n = 0`, `δ = 1`, golden rule
`f′(k_gold) = 1`) with `f(k) = k^α` and saving share `s = β/(1+β) > α`, the steady state
`k* = s(k*)^α` has `f′(k*) = α/s < 1`, so `k* > k_gold = α^{1/(1−α)}`: overaccumulation. -/
theorem exercise_9_20_general {α s ks : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs : α < s)
    (hks : 0 < ks) (hfix : ks = s * ks ^ α) :
    α * ks ^ (α - 1) = α / s ∧ α / s < 1 ∧ α * (α ^ (1 / (1 - α))) ^ (α - 1) = 1 ∧
      α ^ (1 / (1 - α)) < ks := by
  have hs0 : 0 < s := lt_trans hα0 hs
  have hR : α * ks ^ (α - 1) = α / s := by
    rw [Real.rpow_sub_one hks.ne']
    have e : ks ^ α = ks / s := by rw [eq_div_iff hs0.ne']; linarith
    rw [e]
    field_simp
  have hlt : α / s < 1 := by rw [div_lt_one hs0]; exact hs
  have hG : α * (α ^ (1 / (1 - α))) ^ (α - 1) = 1 := by
    rw [← Real.rpow_mul hα0.le]
    have : 1 / (1 - α) * (α - 1) = -1 := by
      have : (1 - α) ≠ 0 := by linarith
      field_simp; ring
    rw [this, Real.rpow_neg_one]
    field_simp
  refine ⟨hR, hlt, hG, ?_⟩
  have hkG : 0 < α ^ (1 / (1 - α)) := Real.rpow_pos_of_pos hα0 _
  have h : ks ^ (α - 1) < (α ^ (1 / (1 - α))) ^ (α - 1) := by
    have h1 : α * ks ^ (α - 1) < α * (α ^ (1 / (1 - α))) ^ (α - 1) := by
      rw [hR, hG]; exact hlt
    exact lt_of_mul_lt_mul_left h1 hα0.le
  exact (Real.rpow_lt_rpow_iff_of_neg hks hkG (by linarith)).1 h

/-- Acemoglu, Exercise 9.20, MS p. 379, an instance: with `f(k) = k^{1/3}` and `β = 1`
(`s = 1/2`) the warm-glow steady state exceeds the golden rule. -/
theorem exercise_9_20 :
    ∃ ks : ℝ, 0 < ks ∧ ks = 1 / (1 + 1) * ks ^ (1 / 3 : ℝ) ∧
      (1 / 3 : ℝ) ^ (1 / (1 - 1 / 3 : ℝ)) < ks := by
  have hf := technology_rpow (α := 1 / 3) (by norm_num) (by norm_num)
  obtain ⟨ks, hks, hfix, -⟩ := equation_9_29 hf (s := 1 / (1 + 1)) (by norm_num)
  refine ⟨ks, hks, hfix, ?_⟩
  exact (exercise_9_20_general (by norm_num) (by norm_num) (by norm_num) hks hfix).2.2.2

end Exercises

end Acemoglu.OverlappingGenerations

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Discrete-time perpetual youth (Acemoglu §9.7)

Acemoglu, *Introduction to Modern Economic Growth*, §9.7, MS pp. 364–368, and Exercises 9.15,
9.21. Each period an individual dies with probability `ν ∈ (0, 1)`.

* (9.31): expected life `Σ_{s≥1} s(1−ν)^{s−1}ν = 1/ν` (`equation_9_31`, with the life-length
  probabilities summing to one, `youthDiscrete_life_probabilities`); Exercise 9.15
  (`exercise_9_15`).
* (9.33): zero profits of the annuity company, `−(1−ν)z(a) + νa = 0`, give `z(a) = νa/(1−ν)`
  (`equation_9_33`); substituting into (9.32) gives the flow budget (9.35)
  (`equation_9_35`).
* (9.36): the gross return `1 + r + ν/(1−ν)` times the effective discount factor `β(1−ν)` is
  `β[(1+r)(1−ν) + ν]` (`youthDiscrete_euler_factor`), which differs from `β(1+r)` by `βrν`
  (`youthDiscrete_factor_approx`). The Euler equation is proved as a
  necessary condition of optimality: a two-period variation is budget-feasible and changes the
  objective by two terms (`youthDiscrete_variation_budget`, `youthDiscrete_variation_objective`),
  hence `u′(c(t)) = β[(1 + r(t+2))(1−ν) + ν]u′(c(t+1))` (`equation_9_36`). **Correction:** with
  the budget (9.32)/(9.35) as printed (`a(t)` earns `1 + r(t+1)`), the return in (9.36) is the
  one earned on `a(t+1)`, `r(t+2)`, not `r(t+1)`; the printed form holds only if
  `r(t+1) = r(t+2)` (`equation_9_36_printed_iff`). For log utility, (9.37)
  `c(t+1)/c(t) = β[(1 + r(t+2))(1−ν) + ν]` (`equation_9_37`).
* (9.34): `L(t+1) = (1+n−ν)L(t)`, `L(0) = 1` gives `L(t) = (1+n−ν)ᵗ` (`equation_9_34`).
* Exercise 9.21: there are `n(1+n−ν)^{t−s}(1−ν)^{s−1}` individuals of age `s` at date `t`, for
  every `1 ≤ s ≤ t` (the book states `s ≤ t − 1`; `s = t` holds too) (`exercise_9_21`); these
  cohorts and the `(1−ν)ᵗ` survivors of the date-0 population add up to `L(t)`
  (`youthDiscrete_cohorts_sum`).
-/

namespace Acemoglu.OverlappingGenerations

open Filter Topology

section ExpectedLife

/-- The life-length probabilities `(1−ν)^{s}ν` (life of length `s + 1`) sum to one. -/
theorem youthDiscrete_life_probabilities {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    HasSum (fun s : ℕ => (1 - ν) ^ s * ν) 1 := by
  have h := (hasSum_geometric_of_lt_one (by linarith : (0 : ℝ) ≤ 1 - ν)
    (by linarith : 1 - ν < 1)).mul_right ν
  have e : (1 - (1 - ν))⁻¹ * ν = 1 := by
    rw [sub_sub_cancel]; field_simp
  rwa [e] at h

/-- Acemoglu, (9.31), MS p. 364: expected life `ν + 2(1−ν)ν + 3(1−ν)²ν + ⋯ = 1/ν` (finite),
indexing the life of length `s + 1` by `s`. -/
theorem equation_9_31 {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    HasSum (fun s : ℕ => ((s : ℝ) + 1) * ((1 - ν) ^ s * ν)) (1 / ν) := by
  have hr0 : (0 : ℝ) ≤ 1 - ν := by linarith
  have hr1 : 1 - ν < 1 := by linarith
  have hn : ‖(1 - ν : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hn
  have h2 := hasSum_geometric_of_lt_one hr0 hr1
  have h := (h1.add h2).mul_right ν
  have e : ((1 - ν) / (1 - (1 - ν)) ^ 2 + (1 - (1 - ν))⁻¹) * ν = 1 / ν := by
    rw [sub_sub_cancel]; field_simp; ring
  rw [e] at h
  convert h using 1
  funext s
  ring

/-- Acemoglu, Exercise 9.15, MS p. 379: derive (9.31); the series converges and its sum is
`1/ν`. -/
theorem exercise_9_15 {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    Summable (fun s : ℕ => ((s : ℝ) + 1) * ((1 - ν) ^ s * ν)) ∧
      ∑' s : ℕ, ((s : ℝ) + 1) * ((1 - ν) ^ s * ν) = 1 / ν :=
  ⟨(equation_9_31 hν0 hν1).summable, (equation_9_31 hν0 hν1).tsum_eq⟩

end ExpectedLife

section Annuities

/-- Acemoglu, (9.33), MS p. 366: the insurance company's profit `−(1−ν)z + νa` is zero iff
`z = νa/(1−ν)`. -/
theorem equation_9_33 {ν a z : ℝ} (hν1 : ν < 1) :
    -(1 - ν) * z + ν * a = 0 ↔ z = ν / (1 - ν) * a := by
  have h : (1 - ν) ≠ 0 := (sub_pos.2 hν1).ne'
  constructor
  · intro hz; field_simp; linarith
  · intro hz; rw [hz]; field_simp; ring

/-- Acemoglu, (9.35), MS p. 367: the flow budget (9.32)
`a(t+1) = (1 + r(t+1))a(t) − c(t) + w(t) + z(t)` with the annuity `z(t) = νa(t)/(1−ν)` is
`a(t+1) = (1 + r(t+1) + ν/(1−ν))a(t) − c(t) + w(t)`. -/
theorem equation_9_35 {ν r a a' c w : ℝ} :
    a' = (1 + r) * a - c + w + ν / (1 - ν) * a ↔ a' = (1 + r + ν / (1 - ν)) * a - c + w := by
  constructor <;> intro h <;> rw [h] <;> ring

/-- Acemoglu, MS p. 367: the gross return on saving `1 + r + ν/(1−ν)` times the effective
discount factor `β(1−ν)` is `β[(1+r)(1−ν) + ν]`. -/
theorem youthDiscrete_euler_factor {β ν r : ℝ} (hν1 : ν < 1) :
    β * (1 - ν) * (1 + r + ν / (1 - ν)) = β * ((1 + r) * (1 - ν) + ν) := by
  have h : (1 - ν) ≠ 0 := (sub_pos.2 hν1).ne'
  field_simp

/-- Acemoglu, MS p. 367: `(1+r)(1−ν) + ν = 1 + r − rν`, so it is close to `1 + r` when `r` and
`ν` are small (the error is the product `rν`). -/
theorem youthDiscrete_factor_approx (r ν : ℝ) : (1 + r) * (1 - ν) + ν - (1 + r) = -(r * ν) := by
  ring

end Annuities

section Euler

/-- The flow budget (9.35) for every date, with `G(t+1) = 1 + r(t+1) + ν/(1−ν)`. -/
def YouthDiscreteBudget (ν : ℝ) (r w a c : ℕ → ℝ) : Prop :=
  ∀ t, a (t + 1) = (1 + r (t + 1) + ν / (1 - ν)) * a t - c t + w t

/-- The individual's objective terms `(β(1−ν))ᵗ u(c(t))` (Acemoglu, MS p. 364). -/
noncomputable def youthDiscreteObjective (u : ℝ → ℝ) (β ν : ℝ) (c : ℕ → ℝ) (t : ℕ) : ℝ :=
  (β * (1 - ν)) ^ t * u (c t)

/-- An optimal consumption plan: it satisfies the budget, has positive consumption and a
summable objective, and no plan with the same initial assets, eventually the same assets (so any
terminal or no-Ponzi condition is unaffected), positive consumption and a summable objective
does better. -/
def YouthDiscreteOptimal (u : ℝ → ℝ) (β ν : ℝ) (r w a c : ℕ → ℝ) : Prop :=
  YouthDiscreteBudget ν r w a c ∧ (∀ t, 0 < c t) ∧ Summable (youthDiscreteObjective u β ν c) ∧
    ∀ a' c' : ℕ → ℝ, YouthDiscreteBudget ν r w a' c' → a' 0 = a 0 → (∀ t, 0 < c' t) →
      (∃ T, ∀ t, T ≤ t → a' t = a t) → Summable (youthDiscreteObjective u β ν c') →
        ∑' t, youthDiscreteObjective u β ν c' t ≤ ∑' t, youthDiscreteObjective u β ν c t

/-- The two-period variation's assets: `a(t+1) + ε`. -/
def youthDiscreteVarA (a : ℕ → ℝ) (ε : ℝ) (t : ℕ) : ℕ → ℝ :=
  fun s => if s = t + 1 then a (t + 1) + ε else a s

/-- The two-period variation's consumption: `c(t) − ε`, `c(t+1) + G(t+2)ε`. -/
noncomputable def youthDiscreteVarC (ν : ℝ) (r c : ℕ → ℝ) (ε : ℝ) (t : ℕ) : ℕ → ℝ :=
  fun s => if s = t then c t - ε else
    if s = t + 1 then c (t + 1) + (1 + r (t + 2) + ν / (1 - ν)) * ε else c s

/-- The variation satisfies the budget (9.35) at every date. -/
theorem youthDiscrete_variation_budget {ν ε : ℝ} {r w a c : ℕ → ℝ} (t : ℕ)
    (h : YouthDiscreteBudget ν r w a c) :
    YouthDiscreteBudget ν r w (youthDiscreteVarA a ε t) (youthDiscreteVarC ν r c ε t) := by
  intro s
  unfold youthDiscreteVarA youthDiscreteVarC
  by_cases h1 : s = t
  · subst h1
    simp only [show s ≠ s + 1 by omega, ↓reduceIte]
    rw [h s]; ring
  · by_cases h2 : s = t + 1
    · subst h2
      simp only [show t + 1 + 1 ≠ t + 1 by omega, h1, ↓reduceIte]
      rw [h (t + 1)]; ring
    · simp only [show s + 1 ≠ t + 1 by omega, h1, h2, ↓reduceIte]
      exact h s

/-- The variation changes the objective at dates `t` and `t + 1` only, by `(β(1−ν))ᵗ ψ(ε)`. -/
theorem youthDiscrete_variation_objective {u : ℝ → ℝ} {β ν ε : ℝ} {r c : ℕ → ℝ} (t : ℕ) :
    youthDiscreteObjective u β ν (youthDiscreteVarC ν r c ε t) =
      fun s => youthDiscreteObjective u β ν c s +
        ((if s = t then (β * (1 - ν)) ^ t * (u (c t - ε) - u (c t)) else 0) +
          if s = t + 1 then (β * (1 - ν)) ^ (t + 1) *
            (u (c (t + 1) + (1 + r (t + 2) + ν / (1 - ν)) * ε) - u (c (t + 1))) else 0) := by
  funext s
  unfold youthDiscreteObjective youthDiscreteVarC
  by_cases h1 : s = t
  · subst h1
    simp only [show s ≠ s + 1 by omega, ↓reduceIte, add_zero]
    ring
  · by_cases h2 : s = t + 1
    · subst h2
      simp only [h1, ↓reduceIte, zero_add]
      ring
    · simp only [h1, h2, ↓reduceIte, add_zero]

/-- Acemoglu, (9.36), MS p. 367, as a necessary condition of optimality with the budget (9.35):
`u′(c(t)) = β[(1 + r(t+2))(1−ν) + ν]u′(c(t+1))`; the return is the one earned on `a(t+1)`. -/
theorem equation_9_36 {u up : ℝ → ℝ} {β ν : ℝ} {r w a c : ℕ → ℝ} (t : ℕ) (hβ : 0 < β)
    (hν1 : ν < 1) (hopt : YouthDiscreteOptimal u β ν r w a c)
    (hu1 : HasDerivAt u (up (c t)) (c t)) (hu2 : HasDerivAt u (up (c (t + 1))) (c (t + 1))) :
    up (c t) = β * ((1 + r (t + 2)) * (1 - ν) + ν) * up (c (t + 1)) := by
  obtain ⟨hbud, hpos, hsum, hmax⟩ := hopt
  set G := 1 + r (t + 2) + ν / (1 - ν) with hG
  set D := β * (1 - ν) with hD
  have hDpos : 0 < D := mul_pos hβ (sub_pos.2 hν1)
  set ψ : ℝ → ℝ := fun ε => u (c t - ε) - u (c t) + D * (u (c (t + 1) + G * ε) - u (c (t + 1)))
    with hψ
  have hc1 : HasDerivAt (fun ε : ℝ => c t - ε) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub (c t)
  have hc2 : HasDerivAt (fun ε : ℝ => c (t + 1) + G * ε) G 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul G).const_add (c (t + 1))
  have hd1 := hu1.comp_of_eq 0 hc1 (by simp)
  have hd2 := hu2.comp_of_eq 0 hc2 (by simp)
  have hψd : HasDerivAt ψ (up (c t) * (-1) + D * (up (c (t + 1)) * G)) 0 :=
    (hd1.sub_const (u (c t))).add ((hd2.sub_const (u (c (t + 1)))).const_mul D)
  have hloc : IsLocalMax ψ 0 := by
    have e1 : ∀ᶠ ε in 𝓝 (0 : ℝ), (0 : ℝ) < c (t + 1) + G * ε :=
      hc2.continuousAt.eventually (lt_mem_nhds (by simpa using hpos (t + 1)))
    have e2 : ∀ᶠ ε in 𝓝 (0 : ℝ), ε < c t := eventually_lt_nhds (hpos t)
    filter_upwards [e1, e2] with ε h1 h2
    have hb' := youthDiscrete_variation_budget (ε := ε) t hbud
    have hp' : ∀ s, 0 < youthDiscreteVarC ν r c ε t s := by
      intro s
      unfold youthDiscreteVarC
      split_ifs
      · linarith
      · exact h1
      · exact hpos s
    have hev : ∃ T, ∀ s, T ≤ s → youthDiscreteVarA a ε t s = a s :=
      ⟨t + 2, fun s hs => by unfold youthDiscreteVarA; simp [show s ≠ t + 1 by omega]⟩
    have hW := youthDiscrete_variation_objective (u := u) (β := β) (ν := ν) (ε := ε) (r := r)
      (c := c) t
    have hs1 := (hasSum_ite_eq t ((β * (1 - ν)) ^ t * (u (c t - ε) - u (c t)))).summable
    have hs2 := (hasSum_ite_eq (t + 1) ((β * (1 - ν)) ^ (t + 1) *
      (u (c (t + 1) + (1 + r (t + 2) + ν / (1 - ν)) * ε) - u (c (t + 1))))).summable
    have hsum' : Summable (youthDiscreteObjective u β ν (youthDiscreteVarC ν r c ε t)) := by
      rw [hW]; exact hsum.add (hs1.add hs2)
    have hle := hmax _ _ hb' (by simp [youthDiscreteVarA]) hp' hev hsum'
    rw [hW, hsum.tsum_add (hs1.add hs2), hs1.tsum_add hs2, tsum_ite_eq, tsum_ite_eq] at hle
    have hpow : 0 < D ^ t := pow_pos hDpos t
    have e : (β * (1 - ν)) ^ t * (u (c t - ε) - u (c t)) + (β * (1 - ν)) ^ (t + 1) *
        (u (c (t + 1) + (1 + r (t + 2) + ν / (1 - ν)) * ε) - u (c (t + 1))) = D ^ t * ψ ε := by
      rw [hψ, pow_succ]; ring
    have : D ^ t * ψ ε ≤ 0 := by linarith
    have hψ0 : ψ 0 = 0 := by simp [hψ]
    rw [hψ0]
    by_contra hc
    push Not at hc
    have := mul_pos hpow hc
    linarith
  have h0 := hloc.hasDerivAt_eq_zero hψd
  have hfac := youthDiscrete_euler_factor (β := β) (r := r (t + 2)) hν1
  rw [← hfac]
  linarith

/-- **Correction** (Acemoglu, (9.36), MS p. 367): given the Euler equation of the budget (9.35)
(`equation_9_36`), the printed `u′(c(t)) = β[(1 + r(t+1))(1−ν) + ν]u′(c(t+1))` holds iff
`r(t+1) = r(t+2)`; it fails whenever the interest rate changes between `t+1` and `t+2`. -/
theorem equation_9_36_printed_iff {β ν rt1 rt2 u1 u2 : ℝ} (hβ : 0 < β) (hν1 : ν < 1)
    (hu2 : 0 < u2) (heul : u1 = β * ((1 + rt2) * (1 - ν) + ν) * u2) :
    u1 = β * ((1 + rt1) * (1 - ν) + ν) * u2 ↔ rt1 = rt2 := by
  rw [heul]
  constructor
  · intro h
    have h' : (β * u2) * ((1 + rt2) * (1 - ν) + ν) = (β * u2) * ((1 + rt1) * (1 - ν) + ν) := by
      linarith
    have := mul_left_cancel₀ (mul_pos hβ hu2).ne' h'
    have hν : (1 - ν) ≠ 0 := (sub_pos.2 hν1).ne'
    have : (rt2 - rt1) * (1 - ν) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · exact absurd h1 hν
  · intro h; rw [h]

/-- Acemoglu, (9.37), MS p. 368: with `u = log` (`u′(c) = 1/c`), consumption grows at
`c(t+1)/c(t) = β[(1 + r(t+2))(1−ν) + ν]` (index as in `equation_9_36`), the same for every
cohort. -/
theorem equation_9_37 {β ν : ℝ} {r w a c : ℕ → ℝ} (t : ℕ) (hβ : 0 < β) (hν1 : ν < 1)
    (hopt : YouthDiscreteOptimal Real.log β ν r w a c) :
    c (t + 1) / c t = β * ((1 + r (t + 2)) * (1 - ν) + ν) := by
  have hpos := hopt.2.1
  have h := equation_9_36 (up := fun x => x⁻¹) t hβ hν1 hopt
    (Real.hasDerivAt_log (hpos t).ne') (Real.hasDerivAt_log (hpos (t + 1)).ne')
  have h1 := hpos t
  have h2 := hpos (t + 1)
  field_simp at h
  rw [div_eq_iff h1.ne']
  linarith

end Euler

section Demographics

/-- Acemoglu, (9.34), MS p. 366: `L(t+1) = (1+n−ν)L(t)` with `L(0) = 1` gives
`L(t) = (1+n−ν)ᵗ`. -/
theorem equation_9_34 {n ν : ℝ} {L : ℕ → ℝ} (h0 : L 0 = 1)
    (h : ∀ t, L (t + 1) = (1 + n - ν) * L t) (t : ℕ) : L t = (1 + n - ν) ^ t := by
  induction t with
  | zero => rw [h0, pow_zero]
  | succ t ih => rw [h, ih, pow_succ]; ring

/-- Acemoglu, Exercise 9.21, MS p. 379: with `nL(t)` newborns entering at age 1 at `t + 1`
and survival probability `1 − ν`, at date `t` there are `n(1+n−ν)^{t−s}(1−ν)^{s−1}` individuals
of age `s`, for every `1 ≤ s ≤ t`. -/
theorem exercise_9_21 {n ν : ℝ} {L : ℕ → ℝ} {N : ℕ → ℕ → ℝ} (hL : ∀ t, L t = (1 + n - ν) ^ t)
    (hbirth : ∀ t, N (t + 1) 1 = n * L t)
    (hsurv : ∀ t s, 1 ≤ s → N (t + 1) (s + 1) = (1 - ν) * N t s) :
    ∀ s t, 1 ≤ s → s ≤ t → N t s = n * (1 + n - ν) ^ (t - s) * (1 - ν) ^ (s - 1) := by
  intro s
  induction s with
  | zero => intro t h; omega
  | succ s ih =>
    intro t h1 h2
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    rcases Nat.eq_zero_or_pos s with hs | hs
    · subst hs
      rw [hbirth, hL]
      simp
    · rw [hsurv t' s hs, ih t' hs (by omega)]
      have e1 : t' + 1 - (s + 1) = t' - s := by omega
      have e2 : s + 1 - 1 = (s - 1) + 1 := by omega
      rw [e1, e2, pow_succ]
      ring

/-- Acemoglu, MS p. 366: the cohorts of ages `1, …, t` at date `t` together with the
`(1−ν)ᵗ` survivors of the date-0 population add up to `L(t) = (1+n−ν)ᵗ`:
`n Σ_{i<t} (1+n−ν)^i (1−ν)^{t−1−i} + (1−ν)ᵗ = (1+n−ν)ᵗ`. -/
theorem youthDiscrete_cohorts_sum (n ν : ℝ) (t : ℕ) :
    n * ∑ i ∈ Finset.range t, (1 + n - ν) ^ i * (1 - ν) ^ (t - 1 - i) + (1 - ν) ^ t =
      (1 + n - ν) ^ t := by
  have h := geom_sum₂_mul (1 + n - ν) (1 - ν) t
  have e : (1 + n - ν) - (1 - ν) = n := by ring
  rw [e] at h
  linarith [h, mul_comm n (∑ i ∈ Finset.range t, (1 + n - ν) ^ i * (1 - ν) ^ (t - 1 - i))]

end Demographics

end Acemoglu.OverlappingGenerations

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Exercise 9.9: the canonical model with work in both periods

Acemoglu, *Introduction to Modern Economic Growth*, Exercise 9.9, MS p. 378. Log utility
`log c₁ + β log c₂`, `f(k) = k^α`, `δ = 1`, cohorts `N(t+1) = (1+n)N(t)`; every individual
supplies one unit of labour when young and when old, so `L(t) = N(t) + N(t−1)`. Prices
`w(k) = (1−α)k^α`, `R(k) = αk^{α−1}`.

* (1) The household budget `c₁ + s ≤ w(t)`, `c₂ ≤ R(t+1)s + w(t+1)`; its unique optimum has
  `s = (βw(t) − w(t+1)/R(t+1))/(1+β)` (`workBoth_optimal_iff`). Capital per worker is
  `k(t+1) = s(t)/(2+n)` (`workBoth_capital_per_worker`). Competitive equilibrium
  (`WorkBothEqm`) and steady state (`WorkBothSteady`). In equilibrium the per-worker resource
  constraint is `f(k(t)) = (1+n)k(t+1) + ((1+n)c₁(t) + c₂(t))/(2+n)`
  (`workBoth_resource`), so the golden rule is `f′(k_gold) = 1 + n`.
* (2) The equilibrium law of motion is `k(t+1) = Bk(t)^α` with
  `B = αβ(1−α)/(α(2+n)(1+β) + 1 − α)` (`workBoth_law`); from every `k(0) > 0` there is exactly
  one equilibrium (`workBoth_exists`, `workBoth_unique`); the steady state `k* = B^{1/(1−α)}` is
  the unique positive one, and convergence is global and monotone (`workBoth_dynamics`,
  `workBoth_steady_iff`).
* (3) `R* = α/B`, and `k* > k_gold` iff `α(2+n)(1+β) + 1 − α < (1+n)β(1−α)`
  (`exercise_9_9_overaccumulation_iff`). It occurs for `α = 1/10`, `β = 9/10`, `n = 1`
  (`exercise_9_9_overaccumulation_example`) and not for `α = 1/3`, `β = 1/2`, `n = 0`
  (`exercise_9_9_no_overaccumulation_example`); it never occurs when `β(1+n) ≤ 1`
  (`workBoth_no_overaccumulation`), e.g. `n = 0`.
-/

namespace Acemoglu.OverlappingGenerations

open Filter Topology Solow1956.Neoclassical

section WorkBoth

/-- The wage `w(k) = (1−α)k^α`. -/
noncomputable def workBothWage (α k : ℝ) : ℝ := (1 - α) * k ^ α

/-- The gross return `R(k) = αk^{α−1}` (`δ = 1`). -/
noncomputable def workBothRent (α k : ℝ) : ℝ := α * k ^ (α - 1)

/-- The coefficient `B = αβ(1−α)/(α(2+n)(1+β) + 1 − α)` of the law of motion. -/
noncomputable def workBothB (α β n : ℝ) : ℝ :=
  α * β * (1 - α) / (α * (2 + n) * (1 + β) + (1 - α))

/-- The household's budget set: `c₁ + s ≤ w`, `c₂ ≤ Rs + w′`, positive consumption. -/
def WorkBothFeasible (w w' R c1 c2 s : ℝ) : Prop :=
  c1 + s ≤ w ∧ c2 ≤ R * s + w' ∧ 0 < c1 ∧ 0 < c2

/-- An optimal plan for `log c₁ + β log c₂`. -/
def WorkBothOptimal (β w w' R c1 c2 s : ℝ) : Prop :=
  WorkBothFeasible w w' R c1 c2 s ∧ ∀ c1' c2' s', WorkBothFeasible w w' R c1' c2' s' →
    Real.log c1' + β * Real.log c2' ≤ Real.log c1 + β * Real.log c2

/-- Acemoglu, Exercise 9.9(1): with income in both periods, the unique optimum consumes
`c₁ = W/(1+β)`, `c₂ = βRW/(1+β)` with lifetime income `W = w + w′/R`, and saves
`s = (βw − w′/R)/(1+β)` (possibly negative). -/
theorem workBoth_optimal_iff {β w w' R c1 c2 s : ℝ} (hβ : 0 < β) (hw : 0 < w) (hw' : 0 < w')
    (hR : 0 < R) :
    WorkBothOptimal β w w' R c1 c2 s ↔ c1 = (w + w' / R) / (1 + β) ∧
      c2 = β * R * ((w + w' / R) / (1 + β)) ∧ s = (β * w - w' / R) / (1 + β) := by
  set W := w + w' / R with hW
  have hWp : 0 < W := by positivity
  have hb : 0 < 1 + β := by linarith
  -- the bound for any feasible plan, from the warm-glow lemma with `x = c₂/R`
  have bound : ∀ c1' c2' s', WorkBothFeasible w w' R c1' c2' s' →
      Real.log c1' + β * Real.log c2' ≤
        Real.log (W / (1 + β)) + β * Real.log (β * R * (W / (1 + β))) ∧
      ((c1' ≠ W / (1 + β) ∨ c2' ≠ β * R * (W / (1 + β))) →
        Real.log c1' + β * Real.log c2' <
          Real.log (W / (1 + β)) + β * Real.log (β * R * (W / (1 + β)))) := by
    intro c1' c2' s' ⟨h1, h2, h3, h4⟩
    have hx : 0 < c2' / R := div_pos h4 hR
    have hbud : c1' + c2' / R ≤ W := by
      rw [hW]
      have : c2' / R ≤ s' + w' / R := by
        rw [div_le_iff₀ hR]; rw [add_mul, div_mul_cancel₀ _ hR.ne']; linarith
      linarith
    obtain ⟨hle, hlt⟩ := altruism_value_le one_pos hβ hWp h3 hx hbud
    have e1 : Real.log c2' = Real.log R + Real.log (c2' / R) := by
      rw [← Real.log_mul hR.ne' hx.ne', mul_div_cancel₀ _ hR.ne']
    have e2 : Real.log (β * R * (W / (1 + β))) = Real.log R + Real.log (β * W / (1 + β)) := by
      rw [← Real.log_mul hR.ne' (by positivity)]; congr 1; ring
    have e3 : (1 : ℝ) * W / (1 + β) = W / (1 + β) := by ring
    rw [e3] at hle hlt
    rw [e1, e2]
    refine ⟨by nlinarith, fun hne => ?_⟩
    have hne' : c1' ≠ W / (1 + β) ∨ c2' / R ≠ β * W / (1 + β) := by
      rcases hne with h | h
      · exact Or.inl h
      · right; intro h'; apply h; rw [div_eq_iff hR.ne'] at h'; rw [h']; ring
    have := hlt hne'
    nlinarith
  have hsW : w - W / (1 + β) = (β * w - w' / R) / (1 + β) := by
    rw [hW]; field_simp; ring
  have hcand : WorkBothFeasible w w' R (W / (1 + β)) (β * R * (W / (1 + β)))
      ((β * w - w' / R) / (1 + β)) := by
    refine ⟨by rw [← hsW]; linarith, le_of_eq ?_, by positivity, by positivity⟩
    rw [hW]; field_simp; ring
  constructor
  · rintro ⟨hf, hmax⟩
    have hv := hmax _ _ _ hcand
    have hc : c1 = W / (1 + β) ∧ c2 = β * R * (W / (1 + β)) := by
      by_contra hne
      rw [not_and_or] at hne
      have := (bound c1 c2 s hf).2 hne
      linarith
    obtain ⟨hc1, hc2⟩ := hc
    obtain ⟨h1, h2, -, -⟩ := hf
    refine ⟨hc1, hc2, ?_⟩
    rw [← hsW]
    apply le_antisymm (by linarith)
    rw [hc2] at h2
    have : β * R * (W / (1 + β)) - w' = R * (w - W / (1 + β)) := by rw [hW]; field_simp; ring
    nlinarith
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨hcand, fun c1' c2' s' hf' => (bound c1' c2' s' hf').1⟩

/-- Capital per worker: `K(t+1) = N(t)s(t)` and `L(t+1) = N(t+1) + N(t)` with
`N(t+1) = (1+n)N(t)` give `k(t+1) = s(t)/(2+n)`. -/
theorem workBoth_capital_per_worker {n N N' K' s : ℝ} (hN : 0 < N) (hn : 0 < 2 + n)
    (hN' : N' = (1 + n) * N) (hK : K' = N * s) : K' / (N' + N) = s / (2 + n) := by
  rw [hN', hK, div_eq_div_iff (by nlinarith) hn.ne']; ring

/-- Acemoglu, Exercise 9.9(1): a competitive equilibrium. Positive capital per worker,
optimal plans at `w(k(t))`, `w(k(t+1))`, `R(k(t+1))`, the capital market
`(2+n)k(t+1) = s(t)`, and the initial old (who saved `(2+n)k(0)`) consume
`R(k(0))(2+n)k(0) + w(k(0))`. -/
def WorkBothEqm (α β n : ℝ) (k c1 c2 s : ℕ → ℝ) : Prop :=
  (∀ t, 0 < k t) ∧ c2 0 = workBothRent α (k 0) * ((2 + n) * k 0) + workBothWage α (k 0) ∧
    ∀ t, WorkBothOptimal β (workBothWage α (k t)) (workBothWage α (k (t + 1)))
      (workBothRent α (k (t + 1))) (c1 t) (c2 (t + 1)) (s t) ∧ (2 + n) * k (t + 1) = s t

/-- A steady-state equilibrium: an equilibrium with constant capital per worker. -/
def WorkBothSteady (α β n : ℝ) (k c1 c2 s : ℕ → ℝ) : Prop :=
  WorkBothEqm α β n k c1 c2 s ∧ ∀ t, k t = k 0

/-- `w(k′)/R(k′) = (1−α)k′/α`. -/
theorem workBoth_wage_div_rent {α k : ℝ} (hα0 : 0 < α) (hk : 0 < k) :
    workBothWage α k / workBothRent α k = (1 - α) * k / α := by
  unfold workBothWage workBothRent
  rw [Real.rpow_sub_one hk.ne']
  have : 0 < k ^ α := Real.rpow_pos_of_pos hk α
  field_simp

/-- The saving condition `(2+n)k′ = (βw(k) − w(k′)/R(k′))/(1+β)` is the law `k′ = Bk^α`. -/
theorem workBoth_law_iff {α β n k k' : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hn : 0 < 2 + n) (hk' : 0 < k') :
    (2 + n) * k' = (β * workBothWage α k - workBothWage α k' / workBothRent α k') / (1 + β) ↔
      k' = workBothB α β n * k ^ α := by
  rw [workBoth_wage_div_rent hα0 hk']
  unfold workBothWage workBothB
  have hd : 0 < α * (2 + n) * (1 + β) + (1 - α) := by
    have := mul_pos (mul_pos hα0 hn) (by linarith : (0 : ℝ) < 1 + β); linarith
  rw [eq_div_iff (by linarith), div_mul_eq_mul_div, eq_div_iff hd.ne']
  constructor <;> intro h
  · field_simp at h; nlinarith
  · field_simp; nlinarith

/-- Acemoglu, Exercise 9.9(2): in equilibrium `k(t+1) = Bk(t)^α`. -/
theorem workBoth_law {α β n : ℝ} {k c1 c2 s : ℕ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hn : 0 < 2 + n) (h : WorkBothEqm α β n k c1 c2 s) (t : ℕ) :
    k (t + 1) = workBothB α β n * k t ^ α := by
  obtain ⟨hk, -, heq⟩ := h
  obtain ⟨hopt, hmk⟩ := heq t
  have hw : 0 < workBothWage α (k t) := by
    unfold workBothWage; have := Real.rpow_pos_of_pos (hk t) α; nlinarith
  have hw' : 0 < workBothWage α (k (t + 1)) := by
    unfold workBothWage; have := Real.rpow_pos_of_pos (hk (t + 1)) α; nlinarith
  have hR : 0 < workBothRent α (k (t + 1)) := by
    unfold workBothRent; exact mul_pos hα0 (Real.rpow_pos_of_pos (hk _) _)
  have hs := ((workBoth_optimal_iff hβ hw hw' hR).1 hopt).2.2
  rw [hs] at hmk
  exact (workBoth_law_iff hα0 hα1 hβ hn (hk _)).1 hmk

/-- Acemoglu, Exercise 9.9(1): in equilibrium the per-worker resource constraint
`f(k(t)) = (1+n)k(t+1) + ((1+n)c₁(t) + c₂(t))/(2+n)` holds (`Y = K′ + N c₁ + N₋₁ c₂` divided
by `L = N + N₋₁`), so steady-state consumption per worker is `f(k) − (1+n)k` and the golden
rule is `f′(k_gold) = 1 + n`. -/
theorem workBoth_resource {α β n : ℝ} {k c1 c2 s : ℕ → ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hn : 0 < 2 + n) (h : WorkBothEqm α β n k c1 c2 s) (t : ℕ) :
    k t ^ α = (1 + n) * k (t + 1) + ((1 + n) * c1 t + c2 t) / (2 + n) := by
  obtain ⟨hk, hold, heq⟩ := h
  have hpos : ∀ x, 0 < x → 0 < workBothWage α x ∧ 0 < workBothRent α x := fun x hx =>
    ⟨by unfold workBothWage; have := Real.rpow_pos_of_pos hx α; nlinarith,
      by unfold workBothRent; exact mul_pos hα0 (Real.rpow_pos_of_pos hx _)⟩
  have hplan : ∀ t, c1 t = workBothWage α (k t) - s t ∧
      c2 (t + 1) = workBothRent α (k (t + 1)) * s t + workBothWage α (k (t + 1)) := by
    intro t
    have := (workBoth_optimal_iff hβ (hpos _ (hk t)).1 (hpos _ (hk (t + 1))).1
      (hpos _ (hk (t + 1))).2).1 (heq t).1
    obtain ⟨h1, h2, h3⟩ := this
    have hRne := (hpos _ (hk (t + 1))).2.ne'
    refine ⟨?_, ?_⟩
    · rw [h1, h3]; field_simp; ring
    · rw [h2, h3]; field_simp; ring
  have hc2 : c2 t = workBothRent α (k t) * ((2 + n) * k t) + workBothWage α (k t) := by
    rcases t with _ | t
    · exact hold
    · rw [(hplan t).2, ← (heq t).2]
  have hfw : workBothWage α (k t) + workBothRent α (k t) * k t = k t ^ α := by
    unfold workBothWage workBothRent
    rw [Real.rpow_sub_one (hk t).ne']
    have := (hk t).ne'
    field_simp
    ring
  rw [(hplan t).1, hc2, ← (heq t).2]
  field_simp
  linear_combination (-(2 + n)) * hfw

/-- Acemoglu, Exercise 9.9(2), existence: from every `k(0) > 0` the path `k(t+1) = Bk(t)^α`
with the optimal plans is a competitive equilibrium. -/
theorem workBoth_exists {α β n k0 : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hn : 0 < 2 + n) (hk0 : 0 < k0) :
    ∃ k c1 c2 s : ℕ → ℝ, WorkBothEqm α β n k c1 c2 s ∧ k 0 = k0 := by
  have hB : 0 < workBothB α β n := by
    unfold workBothB
    have : 0 < α * (2 + n) * (1 + β) + (1 - α) := by
      have := mul_pos (mul_pos hα0 hn) (by linarith : (0 : ℝ) < 1 + β); linarith
    have : 0 < 1 - α := by linarith
    positivity
  set k : ℕ → ℝ := fun t => Nat.rec k0 (fun _ x => workBothB α β n * x ^ α) t with hkdef
  have hk0' : k 0 = k0 := rfl
  have hks : ∀ t, k (t + 1) = workBothB α β n * k t ^ α := fun t => rfl
  have hkp : ∀ t, 0 < k t := by
    intro t
    induction t with
    | zero => exact hk0
    | succ t ih => rw [hks]; exact mul_pos hB (Real.rpow_pos_of_pos ih _)
  set W : ℕ → ℝ := fun t => workBothWage α (k t) +
    workBothWage α (k (t + 1)) / workBothRent α (k (t + 1)) with hW
  refine ⟨k, fun t => W t / (1 + β),
    fun t => if t = 0 then workBothRent α (k 0) * ((2 + n) * k 0) + workBothWage α (k 0)
      else β * workBothRent α (k t) * (W (t - 1) / (1 + β)),
    fun t => (β * workBothWage α (k t) - workBothWage α (k (t + 1)) /
      workBothRent α (k (t + 1))) / (1 + β), ⟨hkp, by simp, fun t => ⟨?_, ?_⟩⟩, hk0'⟩
  · have hw : 0 < workBothWage α (k t) := by
      unfold workBothWage; have := Real.rpow_pos_of_pos (hkp t) α
      have : 0 < 1 - α := by linarith
      positivity
    have hw' : 0 < workBothWage α (k (t + 1)) := by
      unfold workBothWage; have := Real.rpow_pos_of_pos (hkp (t + 1)) α
      have : 0 < 1 - α := by linarith
      positivity
    have hR : 0 < workBothRent α (k (t + 1)) := by
      unfold workBothRent; exact mul_pos hα0 (Real.rpow_pos_of_pos (hkp (t + 1)) _)
    rw [workBoth_optimal_iff hβ hw hw' hR]
    simp [hW]
  · exact (workBoth_law_iff (k := k t) (k' := k (t + 1)) hα0 hα1 hβ hn (hkp (t + 1))).2
      (hks t)

/-- Acemoglu, Exercise 9.9(2), uniqueness: two equilibria with the same `k(0)` coincide. -/
theorem workBoth_unique {α β n : ℝ} {k c1 c2 s k' c1' c2' s' : ℕ → ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hn : 0 < 2 + n) (h : WorkBothEqm α β n k c1 c2 s)
    (h' : WorkBothEqm α β n k' c1' c2' s') (h0 : k 0 = k' 0) :
    k = k' ∧ c1 = c1' ∧ c2 = c2' ∧ s = s' := by
  have hk : k = k' := by
    funext t
    induction t with
    | zero => exact h0
    | succ t ih => rw [workBoth_law hα0 hα1 hβ hn h, workBoth_law hα0 hα1 hβ hn h', ih]
  subst hk
  have hpos : ∀ x, 0 < x → 0 < workBothWage α x ∧ 0 < workBothRent α x := fun x hx =>
    ⟨by unfold workBothWage; have := Real.rpow_pos_of_pos hx α; nlinarith,
      by unfold workBothRent; exact mul_pos hα0 (Real.rpow_pos_of_pos hx _)⟩
  have e := fun t => (workBoth_optimal_iff (c1 := c1 t) (c2 := c2 (t + 1)) (s := s t) hβ
    (hpos _ (h.1 t)).1 (hpos _ (h.1 (t + 1))).1 (hpos _ (h.1 (t + 1))).2).1 (h.2.2 t).1
  have e' := fun t => (workBoth_optimal_iff (c1 := c1' t) (c2 := c2' (t + 1)) (s := s' t) hβ
    (hpos _ (h.1 t)).1 (hpos _ (h.1 (t + 1))).1 (hpos _ (h.1 (t + 1))).2).1 (h'.2.2 t).1
  refine ⟨rfl, funext fun t => by rw [(e t).1, (e' t).1], funext fun t => ?_,
    funext fun t => by rw [(e t).2.2, (e' t).2.2]⟩
  rcases t with _ | t
  · rw [h.2.1, h'.2.1]
  · rw [(e t).2.1, (e' t).2.1]

/-- Acemoglu, Exercise 9.9(2): the steady state `k* = Bk*^α` is the unique positive one; from
every `k(0) > 0` the equilibrium capital stock is monotone towards `k*` and converges to it
(the discrete Solow theorem with saving `B`, `δ = 1`, `γ = 1`). -/
theorem workBoth_dynamics {α β n : ℝ} {k c1 c2 s : ℕ → ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hn : 0 < 2 + n) (h : WorkBothEqm α β n k c1 c2 s) :
    ∃ ks, 0 < ks ∧ ks = workBothB α β n * ks ^ α ∧
      (∀ x, 0 < x → x = workBothB α β n * x ^ α → x = ks) ∧
      (k 0 < ks → StrictMono k) ∧ (ks < k 0 → StrictAnti k) ∧ Tendsto k atTop (𝓝 ks) := by
  have hB : 0 < workBothB α β n := by
    unfold workBothB
    have : 0 < α * (2 + n) * (1 + β) + (1 - α) := by
      have := mul_pos (mul_pos hα0 hn) (by linarith : (0 : ℝ) < 1 + β); linarith
    have : 0 < 1 - α := by linarith
    positivity
  have hf := technology_rpow hα0 hα1
  obtain ⟨ks, hks, hfix, hu⟩ := equation_9_29 hf hB
  obtain ⟨-, hlow, hhigh, hlim⟩ := proposition_9_9_aggregate hf hB hks hfix (h.1 0)
    (workBoth_law hα0 hα1 hβ hn h)
  exact ⟨ks, hks, hfix, hu, fun h => (hlow h).1, fun h => (hhigh h).1, hlim⟩

/-- The steady state is `k* = B^{1/(1−α)}`. -/
theorem workBoth_steady_iff {α B k : ℝ} (hα1 : α < 1) (hB : 0 < B) (hk : 0 < k) :
    k = B * k ^ α ↔ k = B ^ (1 / (1 - α)) := by
  have h1α : (1 - α) ≠ 0 := by linarith
  have hpow : k ^ α = k * k ^ (α - 1) := by
    rw [Real.rpow_sub_one hk.ne']; field_simp
  constructor
  · intro h
    have hP : k ^ (α - 1) = B⁻¹ := by
      rw [hpow] at h
      have : k * (B * k ^ (α - 1)) = k * 1 := by linarith
      have := mul_left_cancel₀ hk.ne' this
      field_simp; linarith
    have : k ^ (1 - α) = B := by
      rw [show 1 - α = -(α - 1) by ring, Real.rpow_neg hk.le, hP, inv_inv]
    rw [← this, ← Real.rpow_mul hk.le, mul_one_div_cancel h1α, Real.rpow_one]
  · intro h
    rw [hpow]
    have hP : k ^ (α - 1) = B⁻¹ := by
      rw [h, ← Real.rpow_mul hB.le]
      have : 1 / (1 - α) * (α - 1) = -1 := by field_simp; ring
      rw [this, Real.rpow_neg_one]
    rw [hP]; field_simp

/-- In a steady-state equilibrium capital per worker is `k* = B^{1/(1−α)}`, and the constant
path from `k*` is a steady-state equilibrium. -/
theorem workBoth_steady {α β n : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hn : 0 < 2 + n) :
    (∀ k c1 c2 s, WorkBothSteady α β n k c1 c2 s → k 0 = workBothB α β n ^ (1 / (1 - α))) ∧
      ∃ k c1 c2 s, WorkBothSteady α β n k c1 c2 s := by
  have hB : 0 < workBothB α β n := by
    unfold workBothB
    have : 0 < α * (2 + n) * (1 + β) + (1 - α) := by
      have := mul_pos (mul_pos hα0 hn) (by linarith : (0 : ℝ) < 1 + β); linarith
    have : 0 < 1 - α := by linarith
    positivity
  refine ⟨fun k c1 c2 s ⟨h, hc⟩ => ?_, ?_⟩
  · have hl := workBoth_law hα0 hα1 hβ hn h 0
    rw [hc 1] at hl
    exact (workBoth_steady_iff hα1 hB (h.1 0)).1 hl
  · set ks := workBothB α β n ^ (1 / (1 - α))
    have hks : 0 < ks := Real.rpow_pos_of_pos hB _
    obtain ⟨k, c1, c2, s, he, hk0⟩ := workBoth_exists hα0 hα1 hβ hn hks
    refine ⟨k, c1, c2, s, he, fun t => ?_⟩
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [workBoth_law hα0 hα1 hβ hn he, ih, hk0]
      exact ((workBoth_steady_iff hα1 hB hks).2 rfl).symm

/-- Acemoglu, Exercise 9.9(3): at the steady state `R* = α/B`, and with
`k_gold = (α/(1+n))^{1/(1−α)}` (`f′(k_gold) = 1 + n`) the economy overaccumulates,
`k* > k_gold`, iff `α(2+n)(1+β) + 1 − α < (1+n)β(1−α)`. -/
theorem exercise_9_9_overaccumulation_iff {α β n : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hn : 0 < 1 + n) :
    workBothRent α (workBothB α β n ^ (1 / (1 - α))) = α / workBothB α β n ∧
      workBothRent α ((α / (1 + n)) ^ (1 / (1 - α))) = 1 + n ∧
      ((α / (1 + n)) ^ (1 / (1 - α)) < workBothB α β n ^ (1 / (1 - α)) ↔
        α * (2 + n) * (1 + β) + (1 - α) < (1 + n) * β * (1 - α)) := by
  have h1α : 0 < 1 - α := by linarith
  have h2n : 0 < 2 + n := by linarith
  have hd : 0 < α * (2 + n) * (1 + β) + (1 - α) := by
    have := mul_pos (mul_pos hα0 h2n) (by linarith : (0 : ℝ) < 1 + β); linarith
  have hB : 0 < workBothB α β n := by unfold workBothB; positivity
  have hexp : 1 / (1 - α) * (α - 1) = -1 := by field_simp; ring
  have hR : ∀ x, 0 < x → workBothRent α (x ^ (1 / (1 - α))) = α / x := by
    intro x hx
    unfold workBothRent
    rw [← Real.rpow_mul hx.le, hexp, Real.rpow_neg_one, div_eq_mul_inv]
  have han : 0 < α / (1 + n) := div_pos hα0 hn
  refine ⟨hR _ hB, by rw [hR _ han]; field_simp, ?_⟩
  have hkG := Real.rpow_pos_of_pos han (1 / (1 - α))
  have hks := Real.rpow_pos_of_pos hB (1 / (1 - α))
  -- `k ↦ αk^{α−1}` is strictly decreasing
  have hanti : (α / (1 + n)) ^ (1 / (1 - α)) < workBothB α β n ^ (1 / (1 - α)) ↔
      workBothRent α (workBothB α β n ^ (1 / (1 - α))) <
        workBothRent α ((α / (1 + n)) ^ (1 / (1 - α))) := by
    unfold workBothRent
    rw [mul_lt_mul_iff_right₀ hα0, Real.rpow_lt_rpow_iff_of_neg hks hkG (by linarith)]
  have e : α / (α / (1 + n)) = 1 + n := by field_simp
  rw [hanti, hR _ hB, hR _ han, e, div_lt_iff₀ hB]
  unfold workBothB
  rw [mul_div_assoc', lt_div_iff₀ hd,
    show (1 + n) * (α * β * (1 - α)) = α * ((1 + n) * β * (1 - α)) by ring,
    mul_lt_mul_iff_right₀ hα0]

/-- Overaccumulation never occurs when `β(1+n) ≤ 1` (for instance `n = 0`, `β < 1`). -/
theorem workBoth_no_overaccumulation {α β n : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hn : 0 < 1 + n) (hβn : β * (1 + n) ≤ 1) :
    ¬ ((α / (1 + n)) ^ (1 / (1 - α)) < workBothB α β n ^ (1 / (1 - α))) := by
  rw [(exercise_9_9_overaccumulation_iff hα0 hα1 hβ hn).2.2]
  have h1α : 0 < 1 - α := by linarith
  have : 0 < α * (2 + n) * (1 + β) :=
    mul_pos (mul_pos hα0 (by linarith)) (by linarith)
  nlinarith

/-- Exercise 9.9(3), overaccumulation can occur: `α = 1/10`, `β = 9/10`, `n = 1`. -/
theorem exercise_9_9_overaccumulation_example :
    ((1 / 10 : ℝ) / (1 + 1)) ^ (1 / (1 - 1 / 10 : ℝ)) <
      workBothB (1 / 10) (9 / 10) 1 ^ (1 / (1 - 1 / 10 : ℝ)) := by
  rw [(exercise_9_9_overaccumulation_iff (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2.2]
  norm_num

/-- Exercise 9.9(3), overaccumulation need not occur: `α = 1/3`, `β = 1/2`, `n = 0`. -/
theorem exercise_9_9_no_overaccumulation_example :
    ¬ (((1 / 3 : ℝ) / (1 + 0)) ^ (1 / (1 - 1 / 3 : ℝ)) <
      workBothB (1 / 3) (1 / 2) 0 ^ (1 / (1 - 1 / 3 : ℝ))) :=
  workBoth_no_overaccumulation (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

end WorkBoth

end Acemoglu.OverlappingGenerations

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Exercise 9.31: capital-income taxation with infinitely lived agents and in OLG

Acemoglu, *Introduction to Modern Economic Growth*, Exercise 9.31, MS pp. 380–381. Technology
`Y = AK^{1−α}L^α` with `L = 1`, so `Y(k) = Ak^{1−α}`, `w(k) = αAk^{1−α}`,
`R(k) = (1−α)Ak^{1−α}/k` (the marginal product `(1−α)Ak^{−α}` for `k > 0`), full depreciation.
Capital income is taxed at `τ < 1` (a subsidy if `τ < 0`) and the revenue is used for
government consumption.

* **Infinitely lived agents**, `Σ βᵗ ln c(t)`. The competitive equilibrium is described by the
  budget `k(t+1) = (1−τ)R(k(t))k(t) + w(k(t)) − c(t)`, the Euler equation
  `c(t+1) = β(1−τ)R(k(t+1))c(t)` and the transversality condition `βᵗk(t+1)/c(t) → 0`
  (`CapTaxRamseyEqm`). From every `k(0) > 0` the path with saving rate
  `σ = β(1−τ)(1−α)` out of output, `k(t+1) = σY(k(t))`, `c(t) = (1 − τ(1−α) − σ)Y(k(t))`, is
  such an equilibrium (`capTax_ramsey_exists`). It converges monotonically to
  `k* = (σA)^{1/α}` (`capTax_ramsey_steady`), and a higher tax lowers steady-state output
  (`capTax_ramsey_output_anti`) and output at every date `t ≥ 1` from the same `k(0)`
  (`capTax_ramsey_path_anti`).
* **Overlapping generations**, `ln c_y + β ln c_o`, working when young and consuming the
  after-tax return on saving when old. The household saves `βw/(1+β)` whatever the tax
  (`capTax_olg_optimal_iff`). In equilibrium `k(t+1) = βαAk(t)^{1−α}/(1+β)` (`capTax_olg_law`),
  so the equilibrium capital and output paths do not depend on `τ`
  (`capTax_olg_independent`). Equilibria exist (`capTax_olg_exists`), and the steady state is
  `k* = (βαA/(1+β))^{1/α}` for every `τ` (`capTax_olg_steady`).
* Exercise 9.31(1), both halves together (`exercise_9_31`). Part (2) asks for an interpretation
  and is not formalised.
-/

namespace Acemoglu.OverlappingGenerations

open Filter Topology Solow1956.Neoclassical

section CapTax

/-- Output per worker `Y(k) = Ak^{1−α}`. -/
noncomputable def capTaxOutput (A α k : ℝ) : ℝ := A * k ^ (1 - α)

/-- The wage `w(k) = αAk^{1−α}`. -/
noncomputable def capTaxWage (A α k : ℝ) : ℝ := α * (A * k ^ (1 - α))

/-- The rental rate `R(k) = (1−α)Ak^{1−α}/k` (equal to `(1−α)Ak^{−α}` for `k > 0`). -/
noncomputable def capTaxRent (A α k : ℝ) : ℝ := (1 - α) * (A * k ^ (1 - α)) / k

/-- Exercise 9.31, infinitely lived agents: positive capital and consumption, the budget, the
Euler equation for `ln c` with after-tax return `(1−τ)R`, and the transversality condition. -/
def CapTaxRamseyEqm (A α β τ : ℝ) (k c : ℕ → ℝ) : Prop :=
  (∀ t, 0 < k t ∧ 0 < c t ∧
    k (t + 1) = (1 - τ) * capTaxRent A α (k t) * k t + capTaxWage A α (k t) - c t ∧
    c (t + 1) = β * (1 - τ) * capTaxRent A α (k (t + 1)) * c t) ∧
  Tendsto (fun t => β ^ t * k (t + 1) / c t) atTop (𝓝 0)

/-- The steady state of `k = Bk^{1−α}` is `B^{1/α}`. -/
theorem capTax_steady_iff {α B k : ℝ} (hα0 : 0 < α) (hB : 0 < B) (hk : 0 < k) :
    k = B * k ^ (1 - α) ↔ k = B ^ (1 / α) := by
  have h := workBoth_steady_iff (α := 1 - α) (by linarith) hB hk
  rwa [sub_sub_cancel] at h

/-- Exercise 9.31(1), infinitely lived agents: from every `k(0) > 0` the path
`k(t+1) = β(1−τ)(1−α)Y(k(t))`, `c(t) = (1 − τ(1−α) − β(1−τ)(1−α))Y(k(t))` is a competitive
equilibrium (budget, Euler equation and transversality condition hold). -/
theorem capTax_ramsey_exists {A α β τ k0 : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hτ1 : τ < 1) (hk0 : 0 < k0) :
    ∃ k c : ℕ → ℝ, CapTaxRamseyEqm A α β τ k c ∧ k 0 = k0 ∧
      ∀ t, k (t + 1) = β * (1 - τ) * (1 - α) * capTaxOutput A α (k t) ∧
        c t = (1 - τ * (1 - α) - β * (1 - τ) * (1 - α)) * capTaxOutput A α (k t) := by
  set σ := β * (1 - τ) * (1 - α) with hσ
  set θ := 1 - τ * (1 - α) - σ with hθ
  have h1α : 0 < 1 - α := by linarith
  have h1τ : 0 < 1 - τ := by linarith
  have hσp : 0 < σ := by positivity
  have hθp : 0 < θ := by
    have : τ + β * (1 - τ) < 1 := by nlinarith
    rw [hθ, hσ]; nlinarith
  set k : ℕ → ℝ := fun t => Nat.rec k0 (fun _ x => σ * capTaxOutput A α x) t with hkdef
  have hks : ∀ t, k (t + 1) = σ * capTaxOutput A α (k t) := fun t => rfl
  have hY : ∀ x, 0 < x → 0 < capTaxOutput A α x := fun x hx => by
    unfold capTaxOutput; exact mul_pos hA (Real.rpow_pos_of_pos hx _)
  have hkp : ∀ t, 0 < k t := by
    intro t
    induction t with
    | zero => exact hk0
    | succ t ih => rw [hks]; exact mul_pos hσp (hY _ ih)
  refine ⟨k, fun t => θ * capTaxOutput A α (k t), ⟨fun t => ⟨hkp t, mul_pos hθp (hY _ (hkp t)),
    ?_, ?_⟩, ?_⟩, rfl, fun t => ⟨hks t, rfl⟩⟩
  · rw [hks]
    unfold capTaxRent capTaxWage capTaxOutput
    have := (hkp t).ne'
    field_simp
    rw [hθ, hσ]
    ring
  · have hYt := (hY _ (hkp t)).ne'
    have hkt := (hkp (t + 1)).ne'
    have e : capTaxRent A α (k (t + 1)) = (1 - α) * capTaxOutput A α (k (t + 1)) / k (t + 1) := by
      rfl
    rw [e, hks t]
    rw [hks t] at hkt
    field_simp
    rw [hσ]
    ring
  · have e : (fun t => β ^ t * k (t + 1) / (θ * capTaxOutput A α (k t))) =
        fun t => β ^ t * (σ / θ) := by
      funext t
      rw [hks]
      have := (hY _ (hkp t)).ne'
      field_simp
    rw [e]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).mul_const (σ / θ)

/-- Exercise 9.31(1), infinitely lived agents: along `k(t+1) = σAk(t)^{1−α}` capital converges
monotonically to the unique steady state `k* = (σA)^{1/α}`. -/
theorem capTax_ramsey_steady {A α σ : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1) (hσ : 0 < σ)
    {k : ℕ → ℝ} (hk0 : 0 < k 0) (hk : ∀ t, k (t + 1) = σ * capTaxOutput A α (k t)) :
    (k 0 < (σ * A) ^ (1 / α) → StrictMono k) ∧ ((σ * A) ^ (1 / α) < k 0 → StrictAnti k) ∧
      Tendsto k atTop (𝓝 ((σ * A) ^ (1 / α))) := by
  have hB : 0 < σ * A := mul_pos hσ hA
  have hf := technology_rpow (α := 1 - α) (by linarith) (by linarith)
  obtain ⟨ks, hks, hfix, -⟩ := equation_9_29 hf hB
  have he : ks = (σ * A) ^ (1 / α) := (capTax_steady_iff hα0 hB hks).1 hfix
  have hk' : ∀ t, k (t + 1) = σ * A * k t ^ (1 - α) := fun t => by
    rw [hk, capTaxOutput]; ring
  obtain ⟨-, hlow, hhigh, hlim⟩ := proposition_9_9_aggregate hf hB hks hfix hk0 hk'
  rw [← he]
  exact ⟨fun h => (hlow h).1, fun h => (hhigh h).1, hlim⟩

/-- Exercise 9.31(1), infinitely lived agents: steady-state output
`Y* = A((β(1−τ)(1−α)A)^{1/α})^{1−α}` is strictly decreasing in the tax rate. -/
theorem capTax_ramsey_output_anti {A α β τ1 τ2 : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hτ : τ1 < τ2) (hτ2 : τ2 < 1) :
    capTaxOutput A α ((β * (1 - τ2) * (1 - α) * A) ^ (1 / α)) <
      capTaxOutput A α ((β * (1 - τ1) * (1 - α) * A) ^ (1 / α)) := by
  have h1α : 0 < 1 - α := by linarith
  have hlt : β * (1 - τ2) * (1 - α) * A < β * (1 - τ1) * (1 - α) * A := by
    have : 0 < β * (1 - α) * A := by positivity
    nlinarith
  have hpos : 0 ≤ β * (1 - τ2) * (1 - α) * A := by
    have : 0 < 1 - τ2 := by linarith
    positivity
  have hk := Real.rpow_lt_rpow hpos hlt (by positivity : (0 : ℝ) < 1 / α)
  unfold capTaxOutput
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (Real.rpow_nonneg hpos _) hk h1α) hA

/-- Exercise 9.31(1), infinitely lived agents: from the same `k(0)`, a higher tax gives
strictly less capital, hence strictly less output, at every date `t ≥ 1`. -/
theorem capTax_ramsey_path_anti {A α β τ1 τ2 : ℝ} (hA : 0 < A) (hα1 : α < 1) (hβ : 0 < β)
    (hτ : τ1 < τ2) (hτ2 : τ2 < 1) {k1 k2 : ℕ → ℝ} (hk0 : k1 0 = k2 0) (hpos : ∀ t, 0 < k2 t)
    (h1 : ∀ t, k1 (t + 1) = β * (1 - τ1) * (1 - α) * capTaxOutput A α (k1 t))
    (h2 : ∀ t, k2 (t + 1) = β * (1 - τ2) * (1 - α) * capTaxOutput A α (k2 t)) :
    ∀ t, k2 (t + 1) < k1 (t + 1) ∧
      capTaxOutput A α (k2 (t + 1)) < capTaxOutput A α (k1 (t + 1)) := by
  have h1α : 0 < 1 - α := by linarith
  have hle : ∀ t, k2 t ≤ k1 t := by
    intro t
    induction t with
    | zero => rw [hk0]
    | succ t ih =>
      rw [h1, h2]
      unfold capTaxOutput
      have hp := Real.rpow_le_rpow (hpos t).le ih h1α.le
      have hq := Real.rpow_nonneg (hpos t).le (1 - α)
      have : 0 < 1 - τ2 := by linarith
      have hc : β * (1 - τ2) * (1 - α) ≤ β * (1 - τ1) * (1 - α) := by
        nlinarith [mul_lt_mul_of_pos_left hτ (mul_pos hβ h1α)]
      have hc0 : 0 ≤ β * (1 - τ2) * (1 - α) := by positivity
      calc β * (1 - τ2) * (1 - α) * (A * k2 t ^ (1 - α))
          ≤ β * (1 - τ2) * (1 - α) * (A * k1 t ^ (1 - α)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hA.le) hc0
        _ ≤ β * (1 - τ1) * (1 - α) * (A * k1 t ^ (1 - α)) :=
            mul_le_mul_of_nonneg_right hc (mul_nonneg hA.le (le_trans hq hp))
  intro t
  have hk : k2 (t + 1) < k1 (t + 1) := by
    rw [h1, h2]
    unfold capTaxOutput
    have hp := Real.rpow_le_rpow (hpos t).le (hle t) h1α.le
    have hq := Real.rpow_pos_of_pos (hpos t) (1 - α)
    have : 0 < 1 - τ2 := by linarith
    have hc : β * (1 - τ2) * (1 - α) < β * (1 - τ1) * (1 - α) := by
      nlinarith [mul_lt_mul_of_pos_left hτ (mul_pos hβ h1α)]
    have hc0 : 0 ≤ β * (1 - τ2) * (1 - α) := by positivity
    calc β * (1 - τ2) * (1 - α) * (A * k2 t ^ (1 - α))
        ≤ β * (1 - τ2) * (1 - α) * (A * k1 t ^ (1 - α)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hA.le) hc0
      _ < β * (1 - τ1) * (1 - α) * (A * k1 t ^ (1 - α)) :=
          mul_lt_mul_of_pos_right hc (mul_pos hA (lt_of_lt_of_le hq hp))
  refine ⟨hk, ?_⟩
  unfold capTaxOutput
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (hpos _).le hk h1α) hA

/-- The OLG household's budget: `c_y + s ≤ w`, `c_o ≤ (1−τ)R′s`, positive consumption. -/
def CapTaxOLGFeasible (w Rn cy co s : ℝ) : Prop := cy + s ≤ w ∧ co ≤ Rn * s ∧ 0 < cy ∧ 0 < co

/-- An optimal OLG plan for `ln c_y + β ln c_o` (with `Rn = (1−τ)R(t+1)`). -/
def CapTaxOLGOptimal (β w Rn cy co s : ℝ) : Prop :=
  CapTaxOLGFeasible w Rn cy co s ∧ ∀ cy' co' s', CapTaxOLGFeasible w Rn cy' co' s' →
    Real.log cy' + β * Real.log co' ≤ Real.log cy + β * Real.log co

/-- Exercise 9.31(1), OLG: the unique optimum is `c_y = w/(1+β)`, `c_o = βRₙw/(1+β)`,
`s = βw/(1+β)`; saving does not depend on the after-tax return `Rₙ = (1−τ)R`. -/
theorem capTax_olg_optimal_iff {β w Rn cy co s : ℝ} (hβ : 0 < β) (hw : 0 < w) (hR : 0 < Rn) :
    CapTaxOLGOptimal β w Rn cy co s ↔
      cy = w / (1 + β) ∧ co = β * Rn * (w / (1 + β)) ∧ s = β * w / (1 + β) := by
  have hb : 0 < 1 + β := by linarith
  have bound : ∀ cy' co' s', CapTaxOLGFeasible w Rn cy' co' s' →
      Real.log cy' + β * Real.log co' ≤
        Real.log (w / (1 + β)) + β * Real.log (β * Rn * (w / (1 + β))) ∧
      ((cy' ≠ w / (1 + β) ∨ co' ≠ β * Rn * (w / (1 + β))) →
        Real.log cy' + β * Real.log co' <
          Real.log (w / (1 + β)) + β * Real.log (β * Rn * (w / (1 + β)))) := by
    intro cy' co' s' ⟨h1, h2, h3, h4⟩
    have hx : 0 < co' / Rn := div_pos h4 hR
    have hbud : cy' + co' / Rn ≤ w := by
      have : co' / Rn ≤ s' := by rw [div_le_iff₀ hR]; linarith
      linarith
    obtain ⟨hle, hlt⟩ := altruism_value_le one_pos hβ hw h3 hx hbud
    have e1 : Real.log co' = Real.log Rn + Real.log (co' / Rn) := by
      rw [← Real.log_mul hR.ne' hx.ne', mul_div_cancel₀ _ hR.ne']
    have e2 : Real.log (β * Rn * (w / (1 + β))) = Real.log Rn + Real.log (β * w / (1 + β)) := by
      rw [← Real.log_mul hR.ne' (by positivity)]; congr 1; ring
    have e3 : (1 : ℝ) * w / (1 + β) = w / (1 + β) := by ring
    rw [e3] at hle hlt
    rw [e1, e2]
    refine ⟨by nlinarith, fun hne => ?_⟩
    have hne' : cy' ≠ w / (1 + β) ∨ co' / Rn ≠ β * w / (1 + β) := by
      rcases hne with h | h
      · exact Or.inl h
      · right; intro h'; apply h; rw [div_eq_iff hR.ne'] at h'; rw [h']; ring
    have := hlt hne'
    nlinarith
  have hcand : CapTaxOLGFeasible w Rn (w / (1 + β)) (β * Rn * (w / (1 + β))) (β * w / (1 + β)) :=
    ⟨le_of_eq (by field_simp), le_of_eq (by ring), by positivity, by positivity⟩
  constructor
  · rintro ⟨hf, hmax⟩
    have hv := hmax _ _ _ hcand
    have hc : cy = w / (1 + β) ∧ co = β * Rn * (w / (1 + β)) := by
      by_contra hne
      rw [not_and_or] at hne
      have := (bound cy co s hf).2 hne
      linarith
    obtain ⟨hc1, hc2⟩ := hc
    obtain ⟨h1, h2, -, -⟩ := hf
    refine ⟨hc1, hc2, ?_⟩
    rw [hc2] at h2
    rw [hc1] at h1
    have hs1 : s ≤ β * w / (1 + β) := by
      have : w - w / (1 + β) = β * w / (1 + β) := by field_simp; ring
      linarith
    have hs2 : β * w / (1 + β) ≤ s := by
      have e : β * Rn * (w / (1 + β)) = Rn * (β * w / (1 + β)) := by ring
      rw [e] at h2
      exact le_of_mul_le_mul_left h2 hR
    linarith
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨hcand, fun cy' co' s' hf' => (bound cy' co' s' hf').1⟩

/-- Exercise 9.31, OLG: a competitive equilibrium with capital-income tax `τ`: positive capital,
optimal plans at `w(k(t))` and after-tax return `(1−τ)R(k(t+1))`, and `k(t+1) = s(t)`
(generations of size one; only the young work). -/
def CapTaxOLGEqm (A α β τ : ℝ) (k cy co s : ℕ → ℝ) : Prop :=
  ∀ t, 0 < k t ∧ CapTaxOLGOptimal β (capTaxWage A α (k t)) ((1 - τ) * capTaxRent A α (k (t + 1)))
    (cy t) (co (t + 1)) (s t) ∧ k (t + 1) = s t

/-- Exercise 9.31(1), OLG: in equilibrium `k(t+1) = βw(k(t))/(1+β) = βαAk(t)^{1−α}/(1+β)`,
for every tax rate `τ < 1`. -/
theorem capTax_olg_law {A α β τ : ℝ} {k cy co s : ℕ → ℝ} (hA : 0 < A) (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hτ1 : τ < 1) (h : CapTaxOLGEqm A α β τ k cy co s) (t : ℕ) :
    k (t + 1) = β * α / (1 + β) * capTaxOutput A α (k t) := by
  obtain ⟨hk, hopt, hmk⟩ := h t
  have hw : 0 < capTaxWage A α (k t) := by
    unfold capTaxWage; exact mul_pos hα0 (mul_pos hA (Real.rpow_pos_of_pos hk _))
  have hk1 := (h (t + 1)).1
  have hR : 0 < (1 - τ) * capTaxRent A α (k (t + 1)) := by
    unfold capTaxRent
    have : 0 < 1 - α := by linarith
    have : 0 < 1 - τ := by linarith
    have := Real.rpow_pos_of_pos hk1 (1 - α)
    positivity
  rw [hmk, ((capTax_olg_optimal_iff hβ hw hR).1 hopt).2.2, capTaxWage, capTaxOutput]
  ring

/-- Exercise 9.31(1), OLG: equilibria exist for every tax rate `τ < 1` and `k(0) > 0`. -/
theorem capTax_olg_exists {A α β τ k0 : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hτ1 : τ < 1) (hk0 : 0 < k0) :
    ∃ k cy co s : ℕ → ℝ, CapTaxOLGEqm A α β τ k cy co s ∧ k 0 = k0 := by
  set k : ℕ → ℝ := fun t => Nat.rec k0 (fun _ x => β * capTaxWage A α x / (1 + β)) t with hkdef
  have hks : ∀ t, k (t + 1) = β * capTaxWage A α (k t) / (1 + β) := fun t => rfl
  have hw : ∀ x, 0 < x → 0 < capTaxWage A α x := fun x hx => by
    unfold capTaxWage; exact mul_pos hα0 (mul_pos hA (Real.rpow_pos_of_pos hx _))
  have hkp : ∀ t, 0 < k t := by
    intro t
    induction t with
    | zero => exact hk0
    | succ t ih => rw [hks]; have := hw _ ih; positivity
  refine ⟨k, fun t => capTaxWage A α (k t) / (1 + β),
    fun t => if t = 0 then 1 else β * ((1 - τ) * capTaxRent A α (k t)) *
      (capTaxWage A α (k (t - 1)) / (1 + β)),
    fun t => β * capTaxWage A α (k t) / (1 + β), fun t => ⟨hkp t, ?_, hks t⟩, rfl⟩
  have hR : 0 < (1 - τ) * capTaxRent A α (k (t + 1)) := by
    unfold capTaxRent
    have : 0 < 1 - α := by linarith
    have : 0 < 1 - τ := by linarith
    have := Real.rpow_pos_of_pos (hkp (t + 1)) (1 - α)
    have := hkp (t + 1)
    positivity
  rw [capTax_olg_optimal_iff hβ (hw _ (hkp t)) hR]
  simp

/-- Exercise 9.31(1), OLG: from the same `k(0)`, equilibria under any two tax rates have the same
capital, hence the same output, at every date: the tax does not affect output. -/
theorem capTax_olg_independent {A α β τ1 τ2 : ℝ} {k cy co s k' cy' co' s' : ℕ → ℝ}
    (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hτ1 : τ1 < 1) (hτ2 : τ2 < 1)
    (h : CapTaxOLGEqm A α β τ1 k cy co s) (h' : CapTaxOLGEqm A α β τ2 k' cy' co' s')
    (h0 : k 0 = k' 0) : k = k' ∧ ∀ t, capTaxOutput A α (k t) = capTaxOutput A α (k' t) := by
  have hk : k = k' := by
    funext t
    induction t with
    | zero => exact h0
    | succ t ih =>
      rw [capTax_olg_law hA hα0 hα1 hβ hτ1 h, capTax_olg_law hA hα0 hα1 hβ hτ2 h', ih]
  exact ⟨hk, fun t => by rw [hk]⟩

/-- Exercise 9.31(1), OLG: for every tax rate the equilibrium converges monotonically to the
same steady state `k* = (βαA/(1+β))^{1/α}`. -/
theorem capTax_olg_steady {A α β τ : ℝ} {k cy co s : ℕ → ℝ} (hA : 0 < A) (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hτ1 : τ < 1) (h : CapTaxOLGEqm A α β τ k cy co s) :
    Tendsto k atTop (𝓝 ((β * α / (1 + β) * A) ^ (1 / α))) := by
  have hσ : 0 < β * α / (1 + β) := by positivity
  exact (capTax_ramsey_steady hA hα0 hα1 hσ (h 0).1 (capTax_olg_law hA hα0 hα1 hβ hτ1 h)).2.2

/-- Acemoglu, Exercise 9.31(1), MS p. 381: (a) with infinitely lived agents there is an
equilibrium with saving rate `β(1−τ)(1−α)`, and a higher capital-income tax strictly lowers
steady-state output; (b) in the OLG economy every equilibrium follows
`k(t+1) = βαAk(t)^{1−α}/(1+β)`, so equilibrium capital and output do not depend on `τ`. -/
theorem exercise_9_31 {A α β : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) :
    (∀ τ k0, τ < 1 → 0 < k0 → ∃ k c : ℕ → ℝ, CapTaxRamseyEqm A α β τ k c ∧ k 0 = k0 ∧
      ∀ t, k (t + 1) = β * (1 - τ) * (1 - α) * capTaxOutput A α (k t)) ∧
    (∀ τ1 τ2, τ1 < τ2 → τ2 < 1 →
      capTaxOutput A α ((β * (1 - τ2) * (1 - α) * A) ^ (1 / α)) <
        capTaxOutput A α ((β * (1 - τ1) * (1 - α) * A) ^ (1 / α))) ∧
    (∀ τ1 τ2 : ℝ, ∀ k cy co s k' cy' co' s' : ℕ → ℝ, τ1 < 1 → τ2 < 1 →
      CapTaxOLGEqm A α β τ1 k cy co s → CapTaxOLGEqm A α β τ2 k' cy' co' s' → k 0 = k' 0 →
        ∀ t, capTaxOutput A α (k t) = capTaxOutput A α (k' t)) := by
  refine ⟨fun τ k0 h1 hk0 => ?_, fun τ1 τ2 h h2 =>
    capTax_ramsey_output_anti hA hα0 hα1 hβ0 h h2,
    fun τ1 τ2 k cy co s k' cy' co' s' h1 h2 he he' h0 =>
      (capTax_olg_independent hA hα0 hα1 hβ0 h1 h2 he he' h0).2⟩
  obtain ⟨k, c, he, hk0', hl⟩ := capTax_ramsey_exists hA hα0 hα1 hβ0 hβ1 h1 hk0
  exact ⟨k, c, he, hk0', fun t => (hl t).1⟩

end CapTax

end Acemoglu.OverlappingGenerations

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Perpetual-youth demographics in continuous time (Acemoglu §9.8.1)

Acemoglu, *Introduction to Modern Economic Growth*, §9.8.1, MS pp. 368–369, and Exercise 9.23,
MS pp. 379–380. Each individual dies at the Poisson rate `ν > 0`; new individuals arrive at the
flow rate `n L(t)`, `n > ν`; `L(0) = 1`.

* `cohort_population`, `equation_9_39`: `L(t) = e^{(n−ν)t}` solves `L̇ = (n − ν)L`, `L(0) = 1`,
  and is the only solution (`equation_9_39_unique`).
* `exercise_9_23_2`: the survival probability `e^{−ν(t−τ)}` is the solution of `Ṡ = −νS`,
  `S(τ) = 1`; `cohort_expected_life`: expected (further) life `∫_0^∞ e^{−νs} ds = 1/ν`.
* `exercise_9_23_1`: the flow of births is `L̇ + νL = nL(τ) = n e^{(n−ν)τ}`; the printed size
  `e^{(n−ν)τ}` is wrong unless `n = 1` (`exercise_9_23_1_printed_false`).
* `cohort_size`, `exercise_9_23_3`: the corrected (9.40)
  `L(t | τ) = n e^{−ν(t−τ) + (n−ν)τ}` = births at `τ` times survival, and
  `equation_9_40`: `∫_{−∞}^t L(t | τ) dτ = L(t)`. The printed (9.40) (no factor `n`) integrates
  to `L(t)/n` (`equation_9_40_printed_integral`, `equation_9_40_printed_false`).
* `cohort_population_from_newborns`: with the book's initial condition (a unit mass of newborns at
  `t = 0`), `e^{−νt} + ∫_0^t n L(τ) e^{−ν(t−τ)} dτ = L(t)`.
* `exercise_9_23_4`: if the economy starts at `t = 0` with an age density `g`, a cohort born at
  `τ < 0` has mass `g(−τ) e^{−νt}` at `t`, which equals (9.40) iff `g(−τ) = n e^{nτ}`: (9.40)
  holds at a finite date only for the stationary age density `n e^{−n·age}`
  (`exercise_9_23_4_stationary`, which has total mass one); the book's own initial condition
  (all newborn) violates (9.40) for every `τ < 0` (`exercise_9_23_4_newborn`).
-/

namespace Acemoglu.OverlappingGenerations

open MeasureTheory Filter Topology Set

section Demographics

/-- Acemoglu, (9.39), MS p. 368: population `L(t) = e^{(n−ν)t}`. -/
noncomputable def cohort_population (n ν t : ℝ) : ℝ := Real.exp ((n - ν) * t)

/-- Acemoglu, (9.40) corrected, MS p. 368: the mass at `t` of the cohort born at `τ`,
`L(t | τ) = n e^{−ν(t−τ) + (n−ν)τ}`. -/
noncomputable def cohort_size (n ν t τ : ℝ) : ℝ := n * Real.exp (-ν * (t - τ) + (n - ν) * τ)

/-- Acemoglu, (9.40) as printed, MS p. 368: `e^{−ν(t−τ) + (n−ν)τ}` (no factor `n`). -/
noncomputable def cohort_size_printed (n ν t τ : ℝ) : ℝ := Real.exp (-ν * (t - τ) + (n - ν) * τ)

/-- Survival probability from `τ` to `t` under the Poisson death rate `ν`. -/
noncomputable def cohort_survival (ν t τ : ℝ) : ℝ := Real.exp (-ν * (t - τ))

/-- Acemoglu, (9.39), MS p. 368: `L(t) = e^{(n−ν)t}` satisfies `L̇ = (n − ν)L` and `L(0) = 1`. -/
theorem equation_9_39 (n ν t : ℝ) :
    HasDerivAt (cohort_population n ν) ((n - ν) * cohort_population n ν t) t ∧
      cohort_population n ν 0 = 1 := by
  refine ⟨?_, by simp [cohort_population]⟩
  have h : HasDerivAt (fun x => Real.exp ((n - ν) * x)) (Real.exp ((n - ν) * t) * (n - ν)) t := by
    simpa using ((hasDerivAt_id' t).const_mul (n - ν)).exp
  have e : cohort_population n ν = fun x => Real.exp ((n - ν) * x) := rfl
  rw [e]
  convert h using 1
  ring

/-- Acemoglu, (9.39), MS p. 368: the population path is the only solution of `L̇ = (n − ν)L`,
`L(0) = 1` (for `t ≥ 0`). -/
theorem equation_9_39_unique {n ν : ℝ} {L : ℝ → ℝ} (h0 : L 0 = 1)
    (hL : ∀ t, 0 ≤ t → HasDerivAt L ((n - ν) * L t) t) {t : ℝ} (ht : 0 ≤ t) :
    L t = cohort_population n ν t := by
  rw [SargentStachurski.ContinuousTime.eq_exp_of_hasDerivAt h0 hL ht, cohort_population, mul_one]

/-- Acemoglu, Exercise 9.23 (2), MS p. 380: the survival probability `S(t) = e^{−ν(t−τ)}` solves
`Ṡ = −νS` with `S(τ) = 1`, and any solution of this equation on `[τ, ∞)` equals it. -/
theorem exercise_9_23_2 (ν τ : ℝ) :
    (∀ t, HasDerivAt (fun s => cohort_survival ν s τ) (-ν * cohort_survival ν t τ) t) ∧
      cohort_survival ν τ τ = 1 ∧
      ∀ S : ℝ → ℝ, S τ = 1 → (∀ t, τ ≤ t → HasDerivAt S (-ν * S t) t) →
        ∀ t, τ ≤ t → S t = cohort_survival ν t τ := by
  refine ⟨fun t => ?_, by simp [cohort_survival], fun S h0 hS t ht => ?_⟩
  · have h : HasDerivAt (fun x => Real.exp (-ν * (x - τ))) (Real.exp (-ν * (t - τ)) * (-ν)) t := by
      simpa using (((hasDerivAt_id' t).sub_const τ).const_mul (-ν)).exp
    simp only [cohort_survival]
    convert h using 1
    ring
  · have hy : ∀ s, 0 ≤ s → HasDerivAt (fun x => S (x + τ)) (-ν * S (s + τ)) s := by
      intro s hs
      have := (hS (s + τ) (by linarith)).comp s ((hasDerivAt_id s).add_const τ)
      simpa [Function.comp_def] using this
    have h := SargentStachurski.ContinuousTime.eq_exp_of_hasDerivAt (y := fun x => S (x + τ))
      (by simpa using h0) hy (t := t - τ) (by linarith)
    simp only [sub_add_cancel, mul_one] at h
    rw [h, cohort_survival]

/-- Acemoglu, §9.8.1, MS p. 368: expected life `1/ν` (the integral of the survival function),
the same at birth and at every later age. -/
theorem cohort_expected_life {ν : ℝ} (hν : 0 < ν) (τ : ℝ) :
    ∫ t in Ioi τ, cohort_survival ν t τ = 1 / ν := by
  have h : ∀ t, cohort_survival ν t τ = Real.exp (ν * τ) * Real.exp (-ν * t) := by
    intro t
    rw [cohort_survival, ← Real.exp_add]
    ring_nf
  simp_rw [h]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)]
  have : Real.exp (ν * τ) * Real.exp (-(ν * τ)) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  field_simp
  linarith

/-- Acemoglu, Exercise 9.23 (1) corrected, MS p. 379: the flow of births at `τ` is
`L̇(τ) + νL(τ) = n L(τ) = n e^{(n−ν)τ}` (population growth plus replacement of the dead). -/
theorem exercise_9_23_1 (n ν τ : ℝ) :
    (n - ν) * cohort_population n ν τ + ν * cohort_population n ν τ =
      n * Real.exp ((n - ν) * τ) := by
  rw [cohort_population]
  ring

/-- Acemoglu, Exercise 9.23 (1) as printed, MS p. 379: the birth flow is not `e^{(n−ν)τ}`
(take `n = 2`, `ν = 1`, `τ = 0`: births `2`, printed `1`). -/
theorem exercise_9_23_1_printed_false :
    ¬ ∀ n ν τ : ℝ, 0 < ν → ν < n →
      (n - ν) * cohort_population n ν τ + ν * cohort_population n ν τ =
        Real.exp ((n - ν) * τ) := by
  intro h
  have := h 2 1 0 one_pos one_lt_two
  rw [exercise_9_23_1] at this
  norm_num at this

/-- Acemoglu, Exercise 9.23 (3), MS p. 380: the corrected (9.40) is births at `τ` times the
survival probability from `τ` to `t`. -/
theorem exercise_9_23_3 (n ν t τ : ℝ) :
    cohort_size n ν t τ = n * cohort_population n ν τ * cohort_survival ν t τ := by
  rw [cohort_size, cohort_population, cohort_survival, mul_assoc, ← Real.exp_add]
  ring_nf

/-- The cohort density as an exponential in `τ`: `L(t | τ) = n e^{−νt} e^{nτ}`. -/
theorem cohort_size_eq (n ν t τ : ℝ) :
    cohort_size n ν t τ = n * Real.exp (-ν * t) * Real.exp (n * τ) := by
  rw [cohort_size, mul_assoc, ← Real.exp_add]
  ring_nf

/-- The cohort density is integrable over the cohorts alive at `t` (`n > 0`). -/
theorem cohort_size_integrableOn {n : ℝ} (hn : 0 < n) (ν t : ℝ) :
    IntegrableOn (fun τ => cohort_size n ν t τ) (Iic t) := by
  simp_rw [cohort_size_eq]
  exact (integrableOn_exp_mul_Iic hn t).const_mul _

/-- Acemoglu, (9.40) corrected, MS pp. 368–369: the cohorts alive at `t` add up to the
population, `∫_{−∞}^t L(t | τ) dτ = L(t)`. -/
theorem equation_9_40 {n : ℝ} (hn : 0 < n) (ν t : ℝ) :
    ∫ τ in Iic t, cohort_size n ν t τ = cohort_population n ν t := by
  simp_rw [cohort_size_eq]
  rw [integral_const_mul, integral_exp_mul_Iic hn, cohort_population]
  have : n * Real.exp (-ν * t) * (Real.exp (n * t) / n) = Real.exp (-ν * t) * Real.exp (n * t) := by
    field_simp
  rw [this, ← Real.exp_add]
  ring_nf

/-- Acemoglu, (9.40) as printed, MS p. 368: the printed cohort sizes integrate to `L(t)/n`. -/
theorem equation_9_40_printed_integral {n : ℝ} (hn : 0 < n) (ν t : ℝ) :
    ∫ τ in Iic t, cohort_size_printed n ν t τ = cohort_population n ν t / n := by
  have h : ∀ τ, cohort_size_printed n ν t τ = cohort_size n ν t τ / n := by
    intro τ
    rw [cohort_size, cohort_size_printed]
    field_simp
  simp_rw [h]
  rw [integral_div, equation_9_40 hn]

/-- Acemoglu, (9.40) as printed, MS p. 368, is false: the printed cohort sizes do not add up to
the population (`n = 2`, `ν = 1`, `t = 0`: `1/2 ≠ 1`). -/
theorem equation_9_40_printed_false :
    ¬ ∀ n ν t : ℝ, 0 < ν → ν < n →
      ∫ τ in Iic t, cohort_size_printed n ν t τ = cohort_population n ν t := by
  intro h
  have := h 2 1 0 one_pos one_lt_two
  rw [equation_9_40_printed_integral two_pos] at this
  simp [cohort_population] at this

/-- `∫_0^t e^{nτ} dτ = (e^{nt} − 1)/n` for `n ≠ 0`. -/
theorem cohort_integral_exp_mul {n : ℝ} (hn : n ≠ 0) (t : ℝ) :
    ∫ τ in (0 : ℝ)..t, Real.exp (n * τ) = (Real.exp (n * t) - 1) / n := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) t, HasDerivAt (fun x => Real.exp (n * x) / n)
      (Real.exp (n * x)) x := by
    intro x _
    have := ((hasDerivAt_id' x).const_mul n).exp.div_const n
    convert this using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x : ℝ => Real.exp (n * x)).intervalIntegrable 0 t)]
  simp only [mul_zero, Real.exp_zero]
  ring

/-- Acemoglu, §9.8.1, MS p. 368, the book's initial condition: a unit mass of newborns at `t = 0`
plus the births `n L(τ)` on `(0, t]`, each surviving with probability `e^{−ν(t−τ)}`, add up to
`L(t)`: `e^{−νt} + ∫_0^t n L(τ) e^{−ν(t−τ)} dτ = L(t)`. -/
theorem cohort_population_from_newborns {n : ℝ} (hn : 0 < n) (ν t : ℝ) :
    Real.exp (-ν * t) + ∫ τ in (0 : ℝ)..t, cohort_size n ν t τ = cohort_population n ν t := by
  simp_rw [cohort_size_eq]
  rw [intervalIntegral.integral_const_mul, cohort_integral_exp_mul hn.ne', cohort_population]
  have e : (n - ν) * t = -ν * t + n * t := by ring
  rw [e, Real.exp_add]
  field_simp
  ring

/-- Acemoglu, Exercise 9.23 (4), MS p. 380: if the economy starts at `t = 0` with age density
`g`, the cohort born at `τ < 0` (age `−τ` at `0`) has mass `g(−τ)e^{−νt}` at `t ≥ 0`; this equals
the (corrected) (9.40) iff `g(−τ) = n e^{nτ}`, whatever the finite date `t`. -/
theorem exercise_9_23_4 (n ν : ℝ) (g : ℝ → ℝ) {τ : ℝ} (t : ℝ) :
    g (-τ) * Real.exp (-ν * t) = cohort_size n ν t τ ↔ g (-τ) = n * Real.exp (n * τ) := by
  rw [cohort_size_eq]
  constructor
  · intro h
    have hp := Real.exp_pos (-ν * t)
    have : g (-τ) * Real.exp (-ν * t) = n * Real.exp (n * τ) * Real.exp (-ν * t) := by
      rw [h]; ring
    exact mul_right_cancel₀ hp.ne' this
  · intro h
    rw [h]
    ring

/-- Acemoglu, Exercise 9.23 (4), MS p. 380: the stationary age density `n e^{−n·age}` has total
mass `L(0) = 1`, and with it (9.40) holds at every date for every cohort `τ < 0`. -/
theorem exercise_9_23_4_stationary {n : ℝ} (hn : 0 < n) (ν : ℝ) :
    (∫ s in Ioi (0 : ℝ), n * Real.exp (-n * s)) = 1 ∧
      ∀ t τ : ℝ, n * Real.exp (-n * (-τ)) * Real.exp (-ν * t) = cohort_size n ν t τ := by
  refine ⟨?_, fun t τ => ?_⟩
  · rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)]
    simp only [mul_zero, Real.exp_zero]
    field_simp
  · rw [cohort_size_eq]
    ring_nf

/-- Acemoglu, Exercise 9.23 (4) and §9.8.1, MS pp. 368, 380: with the book's own initial
condition (everybody newborn at `t = 0`) there is nobody born at `τ < 0`, whereas (9.40) gives
such cohorts positive mass at every `t`: (9.40) holds at no finite date. -/
theorem exercise_9_23_4_newborn {n : ℝ} (hn : 0 < n) (ν t τ : ℝ) :
    (0 : ℝ) * Real.exp (-ν * t) ≠ cohort_size n ν t τ := by
  rw [zero_mul, cohort_size]
  exact (mul_pos hn (Real.exp_pos _)).ne

end Demographics

end Acemoglu.OverlappingGenerations

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The perpetual-youth household with annuities (Acemoglu §9.8.1–9.8.2)

Acemoglu, §9.8, MS pp. 368–370, and Exercise 9.24, MS p. 380. An individual with log utility,
discount rate `ρ` and death rate `ν` holds annuities paying `r + ν`.

* `equation_9_38`: survival-weighted discounting `e^{−ρt}e^{−νt} = e^{−(ρ+ν)t}`.
* `equation_9_41`: zero profits of the annuity firms give `z = νa`, hence (9.41)
  `ȧ = (r + ν)a − c + w`.
* `equation_9_44`: the Hamiltonian conditions (via AKMM `eq_9_26`, return `r + ν`, discount
  `ρ + ν`) give the Euler equation `ċ/c = r − ρ`: `ν` cancels.
* `blanchard_household_optimal`: sufficiency (AKMM `mangasarian_catching_up`): budget (9.41),
  Euler (9.44) and the corrected TVC (9.45) make the plan catching-up optimal for (9.38) against
  every plan with positive continuous consumption satisfying the no-Ponzi condition.
* `exercise_9_24`, `equation_9_46`: budget + Euler + TVC give the consumption function
  `c(t₀) = (ρ + ν)[a(t₀) + ω(t₀)]`, `ω(t₀) = ∫_{t₀}^∞ e^{−∫_{t₀}^s (r+ν)} w(s) ds`
  (via AKMM `appendix_9A3_continuous_npg_iff_lbc`); `equation_9_46_all`: at every date `t ≥ τ`.
* `blanchard_humanWealth_hasDerivAt`: `ω̇ = (r + ν)ω − w` (MS p. 371).
* `equation_9_45_printed_false`, `blanchard_humanWealth_printed_not_integrable`: the printed
  (9.45) and the printed `ω(t)` drop the elapsed time in the exponent; the printed TVC rejects
  the optimal plan of a stationary economy and the printed `ω` diverges.
-/

namespace Acemoglu.OverlappingGenerations

open MeasureTheory Filter Topology Set

section Household

/-- Discount factor from `t` to `s` at the annuity rate: `e^{−∫_t^s (r(u) + ν) du}`. -/
noncomputable def blanchard_discount (r : ℝ → ℝ) (ν t s : ℝ) : ℝ :=
  Real.exp (-∫ u in t..s, (r u + ν))

/-- Acemoglu, MS p. 370 (corrected): human wealth
`ω(t) = ∫_t^∞ e^{−∫_t^s (r + ν)} w(s) ds`. -/
noncomputable def blanchard_humanWealth (r : ℝ → ℝ) (ν : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ioi t, blanchard_discount r ν t s * w s

/-- Acemoglu, (9.38), MS p. 368: discounting at `ρ` and surviving with probability `e^{−νt}`
is discounting at `ρ + ν`. -/
theorem equation_9_38 (ρ ν t : ℝ) :
    Real.exp (-ρ * t) * Real.exp (-ν * t) = Real.exp (-(ρ + ν) * t) := by
  rw [← Real.exp_add]
  ring_nf

/-- Acemoglu, (9.41), MS p. 369: zero profits `νa − z = 0` of the annuity firms are `z = νa`, and
then the flow budget `ȧ = ra − c + w + z` is `ȧ = (r + ν)a − c + w`. -/
theorem equation_9_41 (r ν a c w z : ℝ) :
    (ν * a - z = 0 ↔ z = ν * a) ∧
      (ν * a - z = 0 → r * a - c + w + z = (r + ν) * a - c + w) := by
  refine ⟨⟨fun h => by linarith, fun h => by rw [h]; ring⟩, fun h => ?_⟩
  have : z = ν * a := by linarith
  rw [this]
  ring

/-- Acemoglu, (9.44), MS p. 370: with log utility, the Hamiltonian conditions with discount rate
`ρ + ν` and return `r + ν` (costate `μ = e^{−(ρ+ν)t}/c`, `(r + ν)μ + μ̇ = 0`) give
`ċ/c = r − ρ`. From AKMM `eq_9_26`. -/
theorem equation_9_44 {ρ ν r t cdot μdot : ℝ} {c μ : ℝ → ℝ} (hc : HasDerivAt c cdot t)
    (hpos : 0 < c t) (hμ : μ =ᶠ[𝓝 t] fun s => Real.exp (-(ρ + ν) * s) * (c s)⁻¹)
    (hμd : HasDerivAt μ μdot t) (hcost : (r + ν) * μ t + μdot = 0) :
    cdot / c t = r - ρ := by
  have h := (AKMM.ContinuousTime.eq_9_26 (u' := fun y => y⁻¹) (r := r + ν) (ρ := ρ + ν) hc
    (hasDerivAt_inv hpos.ne') hμ hμd hcost (inv_ne_zero hpos.ne') hpos.ne').2.2.2
  have e : -(-(c t ^ 2)⁻¹ * c t / (c t)⁻¹) = 1 := by
    field_simp
  rw [e, one_mul] at h
  linarith

/-- The cumulative annuity rate `∫_0^t (r + ν)` has derivative `r(t) + ν`. -/
theorem blanchard_hasDerivAt_cumulative {r : ℝ → ℝ} (hr : Continuous r) (ν t : ℝ) :
    HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, (r s + ν)) (r t + ν) t :=
  AKMM.ContinuousTime.continuousBudget_hasDerivAt_cumulative (hr.add continuous_const) t

/-- Along the Euler equation (9.44), discounted consumption decays at the rate `ρ + ν`:
`e^{−∫_0^t (r+ν)} c(t) = e^{−(ρ+ν)t} c(0)`. -/
theorem blanchard_discounted_consumption {ρ ν : ℝ} {r c : ℝ → ℝ} (hr : Continuous r)
    (heuler : ∀ t, 0 ≤ t → HasDerivAt c ((r t - ρ) * c t) t) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-∫ s in (0 : ℝ)..t, (r s + ν)) * c t = Real.exp (-(ρ + ν) * t) * c 0 := by
  have hg : ∀ x, 0 ≤ x → HasDerivAt (fun y => Real.exp (-∫ s in (0 : ℝ)..y, (r s + ν)) * c y)
      (-(ρ + ν) * (Real.exp (-∫ s in (0 : ℝ)..x, (r s + ν)) * c x)) x := by
    intro x hx
    have hE := (blanchard_hasDerivAt_cumulative hr ν x).neg.exp
    convert hE.mul (heuler x hx) using 1
    simp only [Pi.neg_apply]
    ring
  have h := SargentStachurski.ContinuousTime.eq_exp_of_hasDerivAt
    (y := fun y => Real.exp (-∫ s in (0 : ℝ)..y, (r s + ν)) * c y) rfl hg ht
  simpa using h

/-- `∫_0^T e^{−βt} dt → 1/β` for `β > 0`. -/
theorem blanchard_tendsto_integral_exp {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun T => ∫ t in (0 : ℝ)..T, Real.exp (-β * t)) atTop (𝓝 (1 / β)) := by
  have h : ∀ T, ∫ t in (0 : ℝ)..T, Real.exp (-β * t) = (Real.exp (-β * T) - 1) / (-β) :=
    fun T => cohort_integral_exp_mul (by linarith) T
  simp_rw [h]
  have hl := ((AKMM.ContinuousTime.mangasarian_exp_neg_tendsto hβ).sub_const 1).div_const (-β)
  convert hl using 2
  field_simp
  ring

/-- Acemoglu, Exercise 9.24, MS p. 380 (on the individual's clock, `t₀ = 0`): the budget (9.41),
the Euler equation (9.44) and the corrected TVC (9.45) `e^{−∫_0^T (r+ν)} a(T) → 0` give
`c(0) = (ρ + ν)[a(0) + ω₀]`, `ω₀ = lim_T ∫_0^T e^{−∫_0^t (r+ν)} w(t) dt`. -/
theorem exercise_9_24 {ρ ν : ℝ} {r w a c : ℝ → ℝ} (hρν : 0 < ρ + ν) (hr : Continuous r)
    (hw : Continuous w) (hc : Continuous c)
    (ha : ∀ t, 0 ≤ t → HasDerivAt a (w t + (r t + ν) * a t - c t) t)
    (heuler : ∀ t, 0 ≤ t → HasDerivAt c ((r t - ρ) * c t) t)
    (htvc : Tendsto (fun T => Real.exp (-∫ s in (0 : ℝ)..T, (r s + ν)) * a T) atTop (𝓝 0))
    {ω₀ : ℝ}
    (hω : Tendsto (fun T => ∫ t in (0 : ℝ)..T, Real.exp (-∫ s in (0 : ℝ)..t, (r s + ν)) * w t)
      atTop (𝓝 ω₀)) :
    c 0 = (ρ + ν) * (a 0 + ω₀) := by
  have hIc : Tendsto (fun T => ∫ t in (0 : ℝ)..T,
      Real.exp (-∫ s in (0 : ℝ)..t, (r s + ν)) * c t) atTop (𝓝 (c 0 * (1 / (ρ + ν)))) := by
    have hl := (blanchard_tendsto_integral_exp hρν).const_mul (c 0)
    refine hl.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hT] at ht
    rw [blanchard_discounted_consumption hr heuler ht.1]
    ring
  have h := (AKMM.ContinuousTime.appendix_9A3_continuous_npg_iff_lbc (r := fun s => r s + ν)
    (hr.add continuous_const) hw hc ha hω hIc).1
  have heq := tendsto_nhds_unique h htvc
  field_simp at heq
  linarith

/-- Acemoglu, (9.46), MS p. 370, at any date `t₀`: if from `t₀` on the budget (9.41), the Euler
equation (9.44) and the corrected TVC (9.45) hold, and the discounted wage is integrable, then
`c(t₀) = (ρ + ν)[a(t₀) + ω(t₀)]`. Obtained from `exercise_9_24` by a shift of time. -/
theorem equation_9_46 {ρ ν t₀ : ℝ} {r w a c : ℝ → ℝ} (hρν : 0 < ρ + ν) (hr : Continuous r)
    (hw : Continuous w) (hc : Continuous c)
    (ha : ∀ t, t₀ ≤ t → HasDerivAt a (w t + (r t + ν) * a t - c t) t)
    (heuler : ∀ t, t₀ ≤ t → HasDerivAt c ((r t - ρ) * c t) t)
    (htvc : Tendsto (fun T => blanchard_discount r ν t₀ T * a T) atTop (𝓝 0))
    (hint : IntegrableOn (fun s => blanchard_discount r ν t₀ s * w s) (Ioi t₀)) :
    c t₀ = (ρ + ν) * (a t₀ + blanchard_humanWealth r ν w t₀) := by
  have hshift : ∀ x, ∫ s in (0 : ℝ)..x, (r (s + t₀) + ν) = ∫ s in t₀..x + t₀, (r s + ν) := by
    intro x
    rw [intervalIntegral.integral_comp_add_right (fun s => r s + ν) t₀, zero_add]
  have hd : ∀ {f : ℝ → ℝ} {f' : ℝ → ℝ}, (∀ t, t₀ ≤ t → HasDerivAt f (f' t) t) →
      ∀ t, 0 ≤ t → HasDerivAt (fun x => f (x + t₀)) (f' (t + t₀)) t := by
    intro f f' hf t ht
    have := (hf (t + t₀) (by linarith)).comp t ((hasDerivAt_id' t).add_const t₀)
    simpa [Function.comp_def] using this
  have hT : Tendsto (fun T : ℝ => T + t₀) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have h := exercise_9_24 (r := fun s => r (s + t₀)) (w := fun s => w (s + t₀))
    (a := fun s => a (s + t₀)) (c := fun s => c (s + t₀)) hρν
    (hr.comp (continuous_id.add continuous_const)) (hw.comp (continuous_id.add continuous_const))
    (hc.comp (continuous_id.add continuous_const)) (hd ha) (hd heuler)
    (ω₀ := blanchard_humanWealth r ν w t₀)
    (by
      refine (htvc.comp hT).congr fun T => ?_
      simp only [Function.comp, blanchard_discount, hshift])
    (by
      have hl := (intervalIntegral_tendsto_integral_Ioi t₀ hint tendsto_id).comp hT
      refine hl.congr fun T => ?_
      simp only [Function.comp, id, hshift, blanchard_discount]
      rw [intervalIntegral.integral_comp_add_right
        (fun s => Real.exp (-∫ u in t₀..s, (r u + ν)) * w s) t₀, zero_add])
  simpa using h

/-- Acemoglu, (9.46), MS p. 370, at every date: the corrected TVC (9.45) from the birth date `τ`
implies the TVC from each later date, so `c(t) = (ρ + ν)[a(t) + ω(t)]` for all `t ≥ τ`. -/
theorem equation_9_46_all {ρ ν τ : ℝ} {r w a c : ℝ → ℝ} (hρν : 0 < ρ + ν) (hr : Continuous r)
    (hw : Continuous w) (hc : Continuous c)
    (ha : ∀ t, τ ≤ t → HasDerivAt a (w t + (r t + ν) * a t - c t) t)
    (heuler : ∀ t, τ ≤ t → HasDerivAt c ((r t - ρ) * c t) t)
    (htvc : Tendsto (fun T => blanchard_discount r ν τ T * a T) atTop (𝓝 0))
    (hint : ∀ t, IntegrableOn (fun s => blanchard_discount r ν t s * w s) (Ioi t))
    {t : ℝ} (ht : τ ≤ t) :
    c t = (ρ + ν) * (a t + blanchard_humanWealth r ν w t) := by
  have hrc : Continuous fun u => r u + ν := hr.add continuous_const
  refine equation_9_46 hρν hr hw hc (fun s hs => ha s (ht.trans hs))
    (fun s hs => heuler s (ht.trans hs)) ?_ (hint t)
  have hl := htvc.const_mul (Real.exp (∫ u in τ..t, (r u + ν)))
  rw [mul_zero] at hl
  refine hl.congr fun T => ?_
  simp only [blanchard_discount]
  rw [← mul_assoc, ← Real.exp_add, ← intervalIntegral.integral_add_adjacent_intervals
    (hrc.intervalIntegrable τ t) (hrc.intervalIntegrable t T)]
  congr 2
  ring

/-- Acemoglu, MS p. 371: human wealth satisfies `ω̇ = (r + ν)ω − w` (an asset paying the wage,
required return `r + ν`), when the discounted wage is integrable on every `(b, ∞)`. -/
theorem blanchard_humanWealth_hasDerivAt {ν : ℝ} {r w : ℝ → ℝ} (hr : Continuous r)
    (hw : Continuous w)
    (hint : ∀ b, IntegrableOn (fun s => blanchard_discount r ν 0 s * w s) (Ioi b)) (t : ℝ) :
    HasDerivAt (blanchard_humanWealth r ν w)
      ((r t + ν) * blanchard_humanWealth r ν w t - w t) t := by
  set P : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, (r s + ν) with hPdef
  have hrc : Continuous fun u => r u + ν := hr.add continuous_const
  have hP : ∀ x, HasDerivAt P (r x + ν) x := blanchard_hasDerivAt_cumulative hr ν
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun x => (hP x).continuousAt
  set h : ℝ → ℝ := fun s => blanchard_discount r ν 0 s * w s with hhdef
  have hh : Continuous h := (hPc.neg.rexp).mul hw
  have hdisc : ∀ x s, blanchard_discount r ν x s = Real.exp (P x) * Real.exp (-P s) := by
    intro x s
    simp only [blanchard_discount, hPdef]
    rw [← Real.exp_add]
    congr 1
    have h1 := intervalIntegral.integral_interval_sub_left
      (hrc.intervalIntegrable (μ := volume) 0 x)
      (hrc.intervalIntegrable (μ := volume) 0 s)
    have h2 := intervalIntegral.integral_symm (μ := volume) (f := fun u => r u + ν) x s
    linarith
  have hP0 : P 0 = 0 := by simp [hPdef]
  have hω : blanchard_humanWealth r ν w = fun x => Real.exp (P x) * ∫ s in Ioi x, h s := by
    funext x
    simp only [blanchard_humanWealth]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    simp only [hhdef]
    rw [hdisc x s, hdisc 0 s, hP0, Real.exp_zero]
    ring
  have hF : (fun x => ∫ s in Ioi x, h s) =
      fun x => (∫ s in Ioi 0, h s) - ∫ s in (0 : ℝ)..x, h s := by
    funext x
    rw [← intervalIntegral.integral_interval_add_Ioi (hint 0) (hint x)]
    ring
  have hFd : HasDerivAt (fun x => ∫ s in Ioi x, h s) (-h t) t := by
    rw [hF]
    exact (hh.integral_hasStrictDerivAt 0 t).hasDerivAt.const_sub _
  rw [hω]
  convert (hP t).exp.mul hFd using 1
  have e : Real.exp (P t) * h t = w t := by
    simp only [hhdef]
    rw [hdisc 0 t, hP0, Real.exp_zero, one_mul, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_mul]
  rw [← e]
  ring

/-- Acemoglu, §9.8.2, MS pp. 369–370: **sufficiency for the household problem** (9.38)–(9.41).
If the plan `(a, c)` with `c > 0` continuous satisfies the budget (9.41), the Euler equation
(9.44) and the corrected TVC (9.45), then it is catching-up optimal for
`∫ e^{−(ρ+ν)t} log c` against every plan from the same `a(0)` with positive continuous
consumption, the same budget and the no-Ponzi condition `liminf e^{−∫_0^T (r+ν)} a'(T) ≥ 0`.
From AKMM `mangasarian_catching_up`. -/
theorem blanchard_household_optimal {ρ ν : ℝ} {r w a c a' c' : ℝ → ℝ} (hr : Continuous r)
    (hcpos : ∀ t, 0 ≤ t → 0 < c t)
    (ha : ∀ t, 0 ≤ t → HasDerivAt a ((r t + ν) * a t + w t - c t) t)
    (heuler : ∀ t, 0 ≤ t → HasDerivAt c ((r t - ρ) * c t) t)
    (htvc : Tendsto (fun T => Real.exp (-∫ s in (0 : ℝ)..T, (r s + ν)) * a T) atTop (𝓝 0))
    (hc' : ∀ t, 0 ≤ t → 0 < c' t) (hcc' : ContinuousOn c' (Ici 0))
    (ha' : ∀ t, 0 ≤ t → HasDerivAt a' ((r t + ν) * a' t + w t - c' t) t) (h0 : a' 0 = a 0)
    (hnpg : ∀ η > 0, ∀ᶠ T in atTop, -η ≤ Real.exp (-∫ s in (0 : ℝ)..T, (r s + ν)) * a' T) :
    ∀ δ > 0, ∀ᶠ T in atTop, ∫ t in (0 : ℝ)..T, Real.exp (-(ρ + ν) * t) * Real.log (c' t) ≤
      (∫ t in (0 : ℝ)..T, Real.exp (-(ρ + ν) * t) * Real.log (c t)) + δ := by
  set μ : ℝ → ℝ := fun t => Real.exp (-(ρ + ν) * t) * (c t)⁻¹ with hμdef
  have hcc : ContinuousOn c (Ici 0) := fun t ht => (heuler t ht).continuousAt.continuousWithinAt
  have hc0 : 0 < c 0 := hcpos 0 le_rfl
  have hμ : ∀ t, 0 ≤ t → HasDerivAt μ (-(μ t * (r t + ν))) t := by
    intro t ht
    have hE : HasDerivAt (fun s => Real.exp (-(ρ + ν) * s))
        (Real.exp (-(ρ + ν) * t) * (-(ρ + ν))) t := by
      simpa using ((hasDerivAt_id' t).const_mul (-(ρ + ν))).exp
    have hI := (heuler t ht).inv (hcpos t ht).ne'
    convert hE.mul hI using 1
    simp only [hμdef, Pi.inv_apply]
    field_simp
    ring
  have hμa : ∀ T, 0 ≤ T → μ T = Real.exp (-∫ s in (0 : ℝ)..T, (r s + ν)) / c 0 := by
    intro T hT
    have h := blanchard_discounted_consumption (ν := ν) hr heuler hT
    have hcT := (hcpos T hT).ne'
    rw [eq_div_iff hc0.ne']
    simp only [hμdef]
    rw [mul_assoc, mul_comm _ (c 0), ← mul_assoc, ← h]
    field_simp
  refine (AKMM.ContinuousTime.mangasarian_catching_up (ρ := ρ + ν) (u := Real.log)
    (u' := fun y => y⁻¹) (G := fun t y => (r t + ν) * y + w t) (Gx := fun t _ => r t + ν)
    (μ := μ) strictConcaveOn_log_Ioi.concaveOn
    (fun y hy => Real.hasDerivAt_log hy.ne') hcpos hcc ha hμ (fun t _ => rfl)
    (fun t ht => (mul_pos (Real.exp_pos _) (inv_pos.mpr (hcpos t ht))).le) hc' hcc' ha' h0
    (fun t _ => le_of_eq (by ring)) ?_).1
  intro δ hδ
  have hη : 0 < δ * c 0 / 2 := by positivity
  filter_upwards [hnpg _ hη, htvc.eventually (gt_mem_nhds hη), eventually_ge_atTop (0 : ℝ)]
    with T h1 h2 hT
  rw [hμa T hT]
  have e : Real.exp (-∫ s in (0 : ℝ)..T, (r s + ν)) / c 0 * (a T - a' T) =
      (Real.exp (-∫ s in (0 : ℝ)..T, (r s + ν)) * a T -
        Real.exp (-∫ s in (0 : ℝ)..T, (r s + ν)) * a' T) / c 0 := by ring
  rw [e, div_le_iff₀ hc0]
  linarith

/-- Acemoglu, (9.45) as printed, MS p. 370, is a misprint: `lim e^{−(r̄(t, τ) + ν)} a(t | τ) = 0`
lacks the elapsed time in the exponent. In a stationary economy (`r ≡ ρ`, `w ≡ 1`) the plan
`a ≡ 1`, `c ≡ ρ + ν + 1` satisfies the budget (9.41), the Euler equation (9.44), the corrected TVC
and is optimal (`blanchard_household_optimal`), but violates the printed TVC. -/
theorem equation_9_45_printed_false {ρ ν : ℝ} (hρν : 0 < ρ + ν) :
    (∀ t, HasDerivAt (fun _ : ℝ => (1 : ℝ)) ((ρ + ν) * 1 + 1 - (ρ + ν + 1)) t) ∧
      (∀ t, HasDerivAt (fun _ : ℝ => ρ + ν + 1) ((ρ - ρ) * (ρ + ν + 1)) t) ∧
      Tendsto (fun T => Real.exp (-∫ _ in (0 : ℝ)..T, (ρ + ν)) * 1) atTop (𝓝 0) ∧
      ¬ Tendsto (fun _ : ℝ => Real.exp (-(ρ + ν)) * 1) atTop (𝓝 0) := by
  refine ⟨fun t => ?_, fun t => ?_, ?_, ?_⟩
  · convert hasDerivAt_const t (1 : ℝ) using 1
    ring
  · convert hasDerivAt_const t (ρ + ν + 1) using 1
    ring
  · have h := AKMM.ContinuousTime.mangasarian_exp_neg_tendsto hρν
    refine h.congr fun T => ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
    ring_nf
  · intro h
    have := tendsto_nhds_unique h tendsto_const_nhds
    rw [mul_one] at this
    exact (Real.exp_pos (-(ρ + ν))).ne' this.symm

/-- Acemoglu, MS p. 370, the printed `ω(t) = ∫_t^∞ e^{−(r̄(s, t) + ν)} w(s) ds` (elapsed time
missing) diverges: with `r ≡ ρ` and `w ≡ 1` its integrand is the positive constant
`e^{−(ρ+ν)}`, not integrable on `(t, ∞)`. -/
theorem blanchard_humanWealth_printed_not_integrable (ρ ν t : ℝ) :
    ¬ IntegrableOn (fun _ : ℝ => Real.exp (-(ρ + ν)) * 1) (Ioi t) := by
  rw [integrableOn_const_iff]
  simp [Real.exp_ne_zero]

end Household

end Acemoglu.OverlappingGenerations

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Aggregation over cohorts and the aggregate system (9.49) (Acemoglu §9.8.2)

Acemoglu, §9.8.2, MS pp. 370–371. Cohort `τ` holds `a(t | τ)` and consumes `c(t | τ)`;
`L(t | τ)` is the corrected cohort density (`cohort_size`).

* `equation_9_47`: if every cohort alive at `t` follows (9.46), per-capita consumption is
  `c(t) = (ρ + ν)(a(t) + ω(t))` (uses the corrected (9.40), `equation_9_40`).
* `blanchard_aggregate_assets_hasDerivAt` (Leibniz rule for `∫_{−∞}^t`): if newborns hold no
  assets and every cohort follows (9.41), then
  `d/dt ∫_{−∞}^t a(t | τ)L(t | τ)dτ = ∫_{−∞}^t (r a − c + w)(t | τ) L(t | τ) dτ`. The proof writes
  each cohort's wealth as the integral of its saving since birth and exchanges the order of
  integration over `{τ < s ≤ t}` (Fubini); `blanchard_aggregate_assets_instance` shows the
  hypotheses hold for an explicit nontrivial family of cohorts.
* `blanchard_asset_law`: hence per-capita assets satisfy `ȧ = (r − (n − ν))a + w − c` (MS p. 371).
* `blanchard_asset_law_eq_9_43`: with `a = k` and competitive factor prices (9.42) this is (9.43).
* `equation_9_48`, `equation_9_49`: differentiating (9.47) and substituting `ȧ` and
  `ω̇ = (r + ν)ω − w` gives `ċ = (f'(k) − δ − ρ)c − (ρ + ν)nk`, i.e. (9.49).
-/

namespace Acemoglu.OverlappingGenerations

open MeasureTheory Filter Topology Set

section Aggregation

/-- Acemoglu, (9.47), MS p. 370: if every cohort alive at `t` consumes
`c(t | τ) = (ρ + ν)(a(t | τ) + ω(t))`, per-capita consumption
`c(t) = ∫ c(t|τ)L(t|τ)dτ / L(t)` equals `(ρ + ν)(a(t) + ω(t))`, `a(t) = ∫ a(t|τ)L(t|τ)dτ / L(t)`. -/
theorem equation_9_47 {n ν ρ t ω : ℝ} (hn : 0 < n) {a c : ℝ → ℝ}
    (hcons : ∀ τ ∈ Iic t, c τ = (ρ + ν) * (a τ + ω))
    (hai : IntegrableOn (fun τ => a τ * cohort_size n ν t τ) (Iic t)) :
    (∫ τ in Iic t, c τ * cohort_size n ν t τ) / cohort_population n ν t =
      (ρ + ν) * ((∫ τ in Iic t, a τ * cohort_size n ν t τ) / cohort_population n ν t + ω) := by
  have hL : cohort_population n ν t ≠ 0 := (Real.exp_pos _).ne'
  have hcongr : ∫ τ in Iic t, c τ * cohort_size n ν t τ =
      ∫ τ in Iic t, ((ρ + ν) * (a τ * cohort_size n ν t τ) +
        (ρ + ν) * ω * cohort_size n ν t τ) := by
    refine setIntegral_congr_fun measurableSet_Iic fun τ hτ => ?_
    rw [hcons τ hτ]
    ring
  rw [hcongr, integral_add (hai.const_mul _) ((cohort_size_integrableOn hn ν t).const_mul _),
    integral_const_mul, integral_const_mul, equation_9_40 hn]
  field_simp

/-- Acemoglu, MS p. 371, the aggregate budget by the **Leibniz rule for `∫_{−∞}^t`**. Write
`g(s, τ) = (r(s)a(s|τ) − c(s|τ) + w(s))L(s|τ)` and `G(s) = ∫_{−∞}^s g(s, τ)dτ`. If newborns hold
no assets (`a(τ|τ) = 0`), each cohort follows (9.41), `g(·, τ)` is continuous on `[τ, ∞)`, `g` is
integrable on `{τ < s ≤ t}` for every `t`, and `G` is continuous and integrable on each
`(−∞, t]`, then `A(t) = ∫_{−∞}^t a(t|τ)L(t|τ)dτ` has derivative `G(t)`. -/
theorem blanchard_aggregate_assets_hasDerivAt {n ν : ℝ} {r w : ℝ → ℝ} {a c : ℝ → ℝ → ℝ}
    (h0 : ∀ τ, a τ τ = 0)
    (hbud : ∀ τ s, τ ≤ s → HasDerivAt (fun x => a x τ) ((r s + ν) * a s τ - c s τ + w s) s)
    (hgc : ∀ τ, ContinuousOn (fun s => (r s * a s τ - c s τ + w s) * cohort_size n ν s τ)
      (Ici τ))
    (hF : ∀ t, Integrable (fun p : ℝ × ℝ => (Ioc p.1 t).indicator
      (fun s => (r s * a s p.1 - c s p.1 + w s) * cohort_size n ν s p.1) p.2) (volume.prod volume))
    (hG : Continuous fun s => ∫ τ in Iic s, (r s * a s τ - c s τ + w s) * cohort_size n ν s τ)
    (hGi : ∀ t, IntegrableOn
      (fun s => ∫ τ in Iic s, (r s * a s τ - c s τ + w s) * cohort_size n ν s τ) (Iic t))
    (t : ℝ) :
    HasDerivAt (fun t => ∫ τ in Iic t, a t τ * cohort_size n ν t τ)
      (∫ τ in Iic t, (r t * a t τ - c t τ + w t) * cohort_size n ν t τ) t := by
  set g : ℝ → ℝ → ℝ := fun s τ => (r s * a s τ - c s τ + w s) * cohort_size n ν s τ with hgdef
  set G : ℝ → ℝ := fun s => ∫ τ in Iic s, g s τ with hGdef
  -- each cohort's wealth is the integral of its saving since birth
  have hcoh : ∀ t τ, τ ≤ t → a t τ * cohort_size n ν t τ = ∫ s in Ioc τ t, g s τ := by
    intro t τ hτ
    have hd : ∀ x ∈ uIcc τ t, HasDerivAt (fun y => a y τ * cohort_size n ν y τ) (g x τ) x := by
      intro x hx
      rw [uIcc_of_le hτ] at hx
      have hℓ : HasDerivAt (fun y => cohort_size n ν y τ) (-ν * cohort_size n ν x τ) x := by
        have h := (((hasDerivAt_id' x).sub_const τ).const_mul (-ν)).add_const
          ((n - ν) * τ)
        have h2 := (h.exp).const_mul n
        simp only [cohort_size]
        convert h2 using 1
        ring
      convert (hbud τ x hx.1).mul hℓ using 1
      simp only [hgdef]
      ring
    have hint : IntervalIntegrable (fun s => g s τ) volume τ t :=
      ((hgc τ).mono (by rw [uIcc_of_le hτ]; exact Icc_subset_Ici_self)).intervalIntegrable
    rw [← intervalIntegral.integral_of_le hτ,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, h0 τ, zero_mul, sub_zero]
  -- Fubini on `{τ < s ≤ t}`
  have hA : ∀ t, ∫ τ in Iic t, a t τ * cohort_size n ν t τ = ∫ s in Iic t, G s := by
    intro t
    have h1 : ∫ τ in Iic t, a t τ * cohort_size n ν t τ = ∫ τ, ∫ s, (Ioc τ t).indicator
        (fun s => g s τ) s := by
      rw [setIntegral_congr_fun measurableSet_Iic (fun τ hτ => hcoh t τ hτ)]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · congr 1
        funext τ
        rw [integral_indicator measurableSet_Ioc]
      · intro τ hτ
        simp only [mem_Iic, not_le] at hτ
        rw [Ioc_eq_empty (not_lt.mpr hτ.le), Measure.restrict_empty, integral_zero_measure]
    have h2 : ∀ s, ∫ τ, (Ioc τ t).indicator (fun s => g s τ) s = (Iic t).indicator G s := by
      intro s
      by_cases hs : s ≤ t
      · rw [indicator_of_mem (mem_Iic.mpr hs)]
        simp only [hGdef]
        rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio]
        congr 1
        funext τ
        by_cases hτ : τ < s
        · rw [indicator_of_mem (mem_Ioc.mpr ⟨hτ, hs⟩), indicator_of_mem (mem_Iio.mpr hτ)]
        · rw [indicator_of_notMem (fun h => hτ (mem_Ioc.mp h).1),
            indicator_of_notMem (fun h => hτ (mem_Iio.mp h))]
      · rw [indicator_of_notMem (fun h => hs (mem_Iic.mp h))]
        have : (fun τ => (Ioc τ t).indicator (fun s => g s τ) s) = fun _ => 0 := by
          funext τ
          exact indicator_of_notMem (fun h => hs (mem_Ioc.mp h).2) _
        rw [this, integral_zero]
    rw [h1, integral_integral_swap (hF t)]
    simp_rw [h2]
    rw [integral_indicator measurableSet_Iic]
  have hfun : (fun t => ∫ τ in Iic t, a t τ * cohort_size n ν t τ) =
      fun t => (∫ s in Iic 0, G s) + ∫ s in (0 : ℝ)..t, G s := by
    funext t
    rw [hA t, ← intervalIntegral.integral_Iic_sub_Iic (hGi 0) (hGi t)]
    ring
  rw [hfun]
  exact (hG.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _

/-- Non-vacuity of `blanchard_aggregate_assets_hasDerivAt`: with `r ≡ w ≡ 0`, `φ(x) = e^{−x²}`,
`Ψ(s) = ∫_0^s φ`, the cohorts `a(s|τ) = φ(τ)(Ψ(s) − Ψ(τ))/L(s|τ)`,
`c(s|τ) = −φ(τ)φ(s)/L(s|τ)` satisfy all its hypotheses (here `g(s, τ) = φ(τ)φ(s)`), and the
aggregate wealth `A(t) = ∫_{−∞}^t a(t|τ)L(t|τ)dτ` is not identically zero. -/
theorem blanchard_aggregate_assets_instance {n : ℝ} (hn : 0 < n) (ν : ℝ) :
    let φ : ℝ → ℝ := fun x => Real.exp (-x ^ 2)
    let Ψ : ℝ → ℝ := fun s => ∫ x in (0 : ℝ)..s, φ x
    let a : ℝ → ℝ → ℝ := fun s τ => φ τ * (Ψ s - Ψ τ) * Real.exp (ν * s) / (n * Real.exp (n * τ))
    let c : ℝ → ℝ → ℝ := fun s τ => -(φ τ * φ s * Real.exp (ν * s) / (n * Real.exp (n * τ)))
    let r : ℝ → ℝ := fun _ => 0
    let w : ℝ → ℝ := fun _ => 0
    (∀ τ, a τ τ = 0) ∧
    (∀ τ s, τ ≤ s → HasDerivAt (fun x => a x τ) ((r s + ν) * a s τ - c s τ + w s) s) ∧
    (∀ τ, ContinuousOn (fun s => (r s * a s τ - c s τ + w s) * cohort_size n ν s τ) (Ici τ)) ∧
    (∀ t, Integrable (fun p : ℝ × ℝ => (Ioc p.1 t).indicator
      (fun s => (r s * a s p.1 - c s p.1 + w s) * cohort_size n ν s p.1) p.2)
        (volume.prod volume)) ∧
    (Continuous fun s => ∫ τ in Iic s, (r s * a s τ - c s τ + w s) * cohort_size n ν s τ) ∧
    (∀ t, IntegrableOn
      (fun s => ∫ τ in Iic s, (r s * a s τ - c s τ + w s) * cohort_size n ν s τ) (Iic t)) ∧
    a 1 0 * cohort_size n ν 1 0 ≠ 0 := by
  intro φ Ψ a c r w
  have hφc : Continuous φ := by fun_prop
  have hφi : Integrable φ := by simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  have hφpos : ∀ x, 0 < φ x := fun x => Real.exp_pos _
  have hΨ : ∀ x, HasDerivAt Ψ (φ x) x := fun x => (hφc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hD : ∀ τ, n * Real.exp (n * τ) ≠ 0 := fun τ => (mul_pos hn (Real.exp_pos _)).ne'
  have hg : ∀ s τ, (r s * a s τ - c s τ + w s) * cohort_size n ν s τ = φ τ * φ s := by
    intro s τ
    simp only [r, w, a, c, cohort_size_eq]
    have := hD τ
    have e : Real.exp (ν * s) * Real.exp (-(ν * s)) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    simp only [neg_mul]
    field_simp
    linear_combination (φ τ * φ s) * e
  have hIic : ∀ s, ∫ τ in Iic s, φ τ = (∫ τ in Iic 0, φ τ) + Ψ s := by
    intro s
    change _ = _ + ∫ x in (0 : ℝ)..s, φ x
    rw [← intervalIntegral.integral_Iic_sub_Iic hφi.integrableOn hφi.integrableOn]
    ring
  have hGf : (fun s => ∫ τ in Iic s, (r s * a s τ - c s τ + w s) * cohort_size n ν s τ) =
      fun s => φ s * ((∫ τ in Iic 0, φ τ) + Ψ s) := by
    funext s
    simp_rw [hg]
    rw [integral_mul_const, hIic, mul_comm]
  have hΨc : Continuous Ψ := continuous_iff_continuousAt.mpr fun x => (hΨ x).continuousAt
  refine ⟨fun τ => by simp [a], fun τ s _ => ?_, fun τ => ?_, fun t => ?_, ?_, fun t => ?_, ?_⟩
  · have hE : HasDerivAt (fun x => Real.exp (ν * x)) (Real.exp (ν * s) * ν) s := by
      simpa using ((hasDerivAt_id' s).const_mul ν).exp
    have h := (((hΨ s).sub_const (Ψ τ)).const_mul (φ τ)).mul hE
    have h2 := h.div_const (n * Real.exp (n * τ))
    convert h2 using 1
    simp only [r, w, a, c]
    field_simp
    ring
  · simp_rw [hg]
    exact (continuous_const.mul hφc).continuousOn
  · simp_rw [hg]
    have hS : MeasurableSet {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 ≤ t} :=
      (measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const)
    have e : (fun p : ℝ × ℝ => (Ioc p.1 t).indicator (fun s => φ p.1 * φ s) p.2) =
        {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 ≤ t}.indicator (fun p => φ p.1 * φ p.2) := by
      funext p
      by_cases h : p.1 < p.2 ∧ p.2 ≤ t
      · rw [indicator_of_mem (mem_Ioc.mpr h),
          indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 ≤ t} from h)]
      · rw [indicator_of_notMem (fun h' => h (mem_Ioc.mp h')),
          indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 ≤ t} from h)]
    rw [e]
    exact (hφi.mul_prod hφi).indicator hS
  · rw [hGf]
    exact hφc.mul (continuous_const.add hΨc)
  · rw [hGf]
    refine Integrable.mono' (hφi.integrableOn.const_mul (∫ τ, φ τ))
      ((hφc.mul (continuous_const.add hΨc)).aestronglyMeasurable) ?_
    refine Eventually.of_forall fun s => ?_
    have hle : ∫ τ in Iic s, φ τ ≤ ∫ τ, φ τ :=
      setIntegral_le_integral hφi (Eventually.of_forall fun x => (hφpos x).le)
    have hnn : 0 ≤ ∫ τ in Iic s, φ τ := setIntegral_nonneg measurableSet_Iic fun x _ => (hφpos x).le
    rw [← hIic s, Real.norm_eq_abs, abs_mul, abs_of_pos (hφpos s), abs_of_nonneg hnn, mul_comm]
    exact mul_le_mul_of_nonneg_right hle (hφpos s).le
  · have hΨ1 : 0 < Ψ 1 := intervalIntegral.intervalIntegral_pos_of_pos_on
      (hφc.intervalIntegrable 0 1) (fun x _ => hφpos x) one_pos
    have hΨ0 : Ψ 0 = 0 := by simp [Ψ]
    simp only [a, hΨ0, sub_zero]
    rw [cohort_size]
    have := hD 0
    have := hφpos 0
    positivity

/-- Acemoglu, MS p. 371: per-capita assets `a(t) = A(t)/L(t)` satisfy
`ȧ = (r − (n − ν))a + w − c`, under the hypotheses of `blanchard_aggregate_assets_hasDerivAt`
and integrability of the cohort assets and consumption at `t`. -/
theorem blanchard_asset_law {n ν : ℝ} (hn : 0 < n) {r w : ℝ → ℝ} {a c : ℝ → ℝ → ℝ}
    (h0 : ∀ τ, a τ τ = 0)
    (hbud : ∀ τ s, τ ≤ s → HasDerivAt (fun x => a x τ) ((r s + ν) * a s τ - c s τ + w s) s)
    (hgc : ∀ τ, ContinuousOn (fun s => (r s * a s τ - c s τ + w s) * cohort_size n ν s τ)
      (Ici τ))
    (hF : ∀ t, Integrable (fun p : ℝ × ℝ => (Ioc p.1 t).indicator
      (fun s => (r s * a s p.1 - c s p.1 + w s) * cohort_size n ν s p.1) p.2) (volume.prod volume))
    (hG : Continuous fun s => ∫ τ in Iic s, (r s * a s τ - c s τ + w s) * cohort_size n ν s τ)
    (hGi : ∀ t, IntegrableOn
      (fun s => ∫ τ in Iic s, (r s * a s τ - c s τ + w s) * cohort_size n ν s τ) (Iic t))
    (t : ℝ) (hai : IntegrableOn (fun τ => a t τ * cohort_size n ν t τ) (Iic t))
    (hci : IntegrableOn (fun τ => c t τ * cohort_size n ν t τ) (Iic t)) :
    HasDerivAt (fun t => (∫ τ in Iic t, a t τ * cohort_size n ν t τ) / cohort_population n ν t)
      ((r t - (n - ν)) * ((∫ τ in Iic t, a t τ * cohort_size n ν t τ) / cohort_population n ν t)
        + w t - (∫ τ in Iic t, c t τ * cohort_size n ν t τ) / cohort_population n ν t) t := by
  have hd := (blanchard_aggregate_assets_hasDerivAt h0 hbud hgc hF hG hGi t).div
    (equation_9_39 n ν t).1 (Real.exp_pos _).ne'
  have hℓ := cohort_size_integrableOn hn ν t
  have hsplit : ∫ τ in Iic t, (r t * a t τ - c t τ + w t) * cohort_size n ν t τ =
      r t * (∫ τ in Iic t, a t τ * cohort_size n ν t τ) -
        (∫ τ in Iic t, c t τ * cohort_size n ν t τ) + w t * cohort_population n ν t := by
    have e : (fun τ => (r t * a t τ - c t τ + w t) * cohort_size n ν t τ) =
        fun τ => r t * (a t τ * cohort_size n ν t τ) - c t τ * cohort_size n ν t τ +
          w t * cohort_size n ν t τ := by
      funext τ; ring
    have i1 : IntegrableOn (fun τ => r t * (a t τ * cohort_size n ν t τ) -
        c t τ * cohort_size n ν t τ) (Iic t) := (hai.const_mul _).sub hci
    have i2 : IntegrableOn (fun τ => r t * (a t τ * cohort_size n ν t τ)) (Iic t) :=
      hai.const_mul _
    have i3 : IntegrableOn (fun τ => w t * cohort_size n ν t τ) (Iic t) := hℓ.const_mul _
    rw [e, integral_add i1 i3, integral_sub i2 hci, integral_const_mul, integral_const_mul,
      equation_9_40 hn]
  convert hd using 1
  rw [hsplit]
  have hL := (Real.exp_pos ((n - ν) * t)).ne'
  simp only [cohort_population] at hL ⊢
  field_simp
  ring

/-- Acemoglu, MS p. 371: with `a = k`, `r = f'(k) − δ` and `w = f(k) − kf'(k)` (9.42), the asset
law `ȧ = (r − (n − ν))a + w − c` is the capital accumulation equation (9.43). -/
theorem blanchard_asset_law_eq_9_43 (n ν δ k c fk f'k : ℝ) :
    (f'k - δ - (n - ν)) * k + (fk - k * f'k) - c = fk - (n - ν + δ) * k - c := by
  ring

/-- Acemoglu, (9.48), MS p. 371: differentiating (9.47) `c = (ρ + ν)(a + ω)`. -/
theorem equation_9_48 {ρ ν t adot ωdot : ℝ} {a ω c : ℝ → ℝ}
    (h947 : ∀ s, c s = (ρ + ν) * (a s + ω s)) (ha : HasDerivAt a adot t)
    (hω : HasDerivAt ω ωdot t) : HasDerivAt c ((ρ + ν) * (adot + ωdot)) t := by
  have h := (ha.add hω).const_mul (ρ + ν)
  have e : c = fun s => (ρ + ν) * (a s + ω s) := funext h947
  rw [e]
  exact h

/-- Acemoglu, (9.49), MS p. 371: with (9.47) `c = (ρ + ν)(k + ω)` at all dates, the capital
accumulation (9.43) `k̇ = f(k) − (n − ν + δ)k − c`, human wealth `ω̇ = (r + ν)ω − w` and factor
prices (9.42), aggregate consumption satisfies `ċ = (f'(k) − δ − ρ)c − (ρ + ν)nk`, so for `c ≠ 0`
`ċ/c = f'(k) − δ − ρ − (ρ + ν)n k/c`. -/
theorem equation_9_49 {ρ ν n δ t : ℝ} {f f' k ω c : ℝ → ℝ}
    (h947 : ∀ s, c s = (ρ + ν) * (k s + ω s))
    (h943 : HasDerivAt k (f (k t) - (n - ν + δ) * k t - c t) t)
    (hω : HasDerivAt ω ((f' (k t) - δ + ν) * ω t - (f (k t) - k t * f' (k t))) t) :
    HasDerivAt c ((f' (k t) - δ - ρ) * c t - (ρ + ν) * n * k t) t ∧
      (c t ≠ 0 → (f' (k t) - δ - ρ) * c t - (ρ + ν) * n * k t =
        c t * (f' (k t) - δ - ρ - (ρ + ν) * n * (k t / c t))) := by
  refine ⟨?_, fun hc => by field_simp⟩
  convert equation_9_48 h947 h943 hω using 1
  rw [h947 t]
  ring

end Aggregation

end Acemoglu.OverlappingGenerations

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Steady state of the Blanchard–Yaari economy (Acemoglu §9.8.2)

Acemoglu, (9.50)–(9.51) and Proposition 9.10 (steady-state part), MS pp. 372–373, and
Exercises 9.26–9.27, MS p. 380. Write `m = n − ν + δ`, `A = (ρ + ν)n`. The stationary points of
(9.43) and (9.49) solve `f(k) − mk − c = 0` and `(f'(k) − δ − ρ)c = Ak`.

* `BlanchardTechnology`: a per-capita production function with derivative `f'` strictly
  decreasing, `f'(k) < f(k)/k`, the Inada limits and `f(k)/k → 0`; `blanchard_sqrtTechnology`:
  the instance `f(k) = √k`.
* `blanchard_exists_kmgr`: the modified golden rule `f'(k_mgr) = ρ + δ` has a solution.
* `equation_9_51`: (9.51) has exactly one root in `(0, k_mgr)`; `proposition_9_10_steady_state`:
  there is exactly one steady state `(k*, c*)` with `k*, c* > 0`; `equation_9_50`: `c*/k*`;
  `proposition_9_10_below_mgr`: `f'(k*) > ρ + δ`, i.e. `k* < k_mgr`.
* `equation_9_51_printed_false`: the book's claim that (9.51) alone has a unique positive root
  is false (a second root above `k_mgr`, with `c < 0`, for `f = √k`).
* `blanchard_kmgr_lt_kgold_printed_false`, `blanchard_no_overaccumulation_printed_false`: with
  `ρ < n − ν`, `k_mgr > k_gold` and the steady state has `k* > k_gold` (overaccumulation);
  `blanchard_below_kgold`: the corrected statement under `ρ ≥ n − ν`.
* `exercise_9_26`: at the steady state the Jacobian of (9.43), (9.49) has negative determinant,
  hence one negative and one positive eigenvalue (with eigenvectors).
* `exercise_9_27_n`: `k*` strictly decreases in `n`; `exercise_9_27_nu`: a rise in `ν` raises `k*`
  iff `f'(k*) − δ − ρ > n` (and lowers it iff `< n`) — the sign is ambiguous.
-/

namespace Acemoglu.OverlappingGenerations

open Filter Topology Set

section SteadyState

/-- Acemoglu, Assumptions 1–2 as used in §9.8: `f` with derivative `df` on `(0, ∞)`, `df`
continuous and strictly decreasing, `df(k) < f(k)/k` (strict concavity with `f(0) ≥ 0`), the
Inada limits `df(0⁺) = ∞`, `df(∞) = 0`, and `f(k)/k → 0`. -/
structure BlanchardTechnology where
  /-- per-capita production function -/
  f : ℝ → ℝ
  /-- its derivative -/
  df : ℝ → ℝ
  hasDerivAt : ∀ k, 0 < k → HasDerivAt f (df k) k
  df_anti : StrictAntiOn df (Ioi 0)
  df_lt_avg : ∀ k, 0 < k → df k < f k / k
  df_zero : Tendsto df (𝓝[>] 0) atTop
  df_top : Tendsto df atTop (𝓝 0)
  avg_top : Tendsto (fun k => f k / k) atTop (𝓝 0)
  df_cont : ContinuousOn df (Ioi 0)

/-- The left side of (9.51): `f(k)/k − (n − ν + δ) − (ρ + ν)n/(f'(k) − δ − ρ)`. -/
noncomputable def blanchard_steadyGap (T : BlanchardTechnology) (ρ ν n δ k : ℝ) : ℝ :=
  T.f k / k - (n - ν + δ) - (ρ + ν) * n / (T.df k - δ - ρ)

/-- `f(k)/k` is strictly decreasing on `(0, ∞)`. -/
theorem blanchard_avg_strictAnti (T : BlanchardTechnology) :
    StrictAntiOn (fun k => T.f k / k) (Ioi 0) := by
  have hd : ∀ k ∈ Ioi (0 : ℝ), HasDerivAt (fun k => T.f k / k)
      ((T.df k * k - T.f k * 1) / k ^ 2) k :=
    fun k hk => (T.hasDerivAt k hk).div (hasDerivAt_id' k) (ne_of_gt hk)
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · exact fun k hk => (hd k hk).continuousAt.continuousWithinAt
  · intro k hk
    rw [interior_Ioi] at hk
    rw [(hd k hk).deriv]
    have hk' : (0 : ℝ) < k := hk
    have h := T.df_lt_avg k hk'
    rw [lt_div_iff₀ hk'] at h
    apply div_neg_of_neg_of_pos _ (by positivity)
    linarith

/-- `f(k)/k → ∞` as `k → 0⁺` (it exceeds `f'(k)`). -/
theorem blanchard_avg_zero (T : BlanchardTechnology) :
    Tendsto (fun k => T.f k / k) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' _ ?_ T.df_zero
  filter_upwards [self_mem_nhdsWithin] with k hk
  exact (T.df_lt_avg k hk).le

/-- `f` is continuous on `(0, ∞)`. -/
theorem blanchard_f_continuousOn (T : BlanchardTechnology) : ContinuousOn T.f (Ioi 0) :=
  fun k hk => (T.hasDerivAt k hk).continuousAt.continuousWithinAt

/-- Acemoglu, MS p. 372: the modified golden rule `f'(k_mgr) = ρ + δ` has a solution
(`ρ + δ > 0`); it is unique by strict monotonicity. -/
theorem blanchard_exists_kmgr (T : BlanchardTechnology) {d : ℝ} (hd : 0 < d) :
    ∃ k, 0 < k ∧ T.df k = d := by
  obtain ⟨ka, hka, hka0⟩ := ((T.df_zero.eventually (eventually_gt_atTop d)).and
    self_mem_nhdsWithin).exists
  obtain ⟨kb, hkb, hkab⟩ := ((T.df_top.eventually (gt_mem_nhds hd)).and
    (eventually_gt_atTop ka)).exists
  have hka0' : (0 : ℝ) < ka := hka0
  obtain ⟨k, hk, hkd⟩ := intermediate_value_Icc' hkab.le
    (T.df_cont.mono fun x hx => lt_of_lt_of_le hka0' hx.1) ⟨hkb.le, hka.le⟩
  exact ⟨k, lt_of_lt_of_le hka0' hk.1, hkd⟩

/-- Acemoglu, (9.51), MS p. 372 (corrected reading): (9.51) has exactly one root in
`(0, k_mgr)`. -/
theorem equation_9_51 (T : BlanchardTechnology) {ρ ν n δ kmgr : ℝ} (hρ : 0 < ρ) (hν : 0 < ν)
    (hn : ν < n) (hδ : 0 ≤ δ) (hkmgr : 0 < kmgr) (hmgr : T.df kmgr = ρ + δ) :
    ∃! k, (0 < k ∧ k < kmgr) ∧ blanchard_steadyGap T ρ ν n δ k = 0 := by
  set d := δ + ρ with hddef
  set m := n - ν + δ with hmdef
  set A := (ρ + ν) * n with hAdef
  have hm : 0 < m := by simp only [hmdef]; linarith
  have hA : 0 < A := by simp only [hAdef]; exact mul_pos (by linarith) (by linarith)
  have hgap : ∀ k, blanchard_steadyGap T ρ ν n δ k = T.f k / k - m - A / (T.df k - d) := by
    intro k; simp only [blanchard_steadyGap, hddef, hmdef, hAdef, sub_sub]
  have hdf : ∀ k, 0 < k → k < kmgr → d < T.df k := by
    intro k hk hkk
    have := T.df_anti hk hkmgr hkk
    rw [hmgr] at this; simp only [hddef]; linarith
  -- strictly decreasing on `(0, k_mgr)`
  have hanti : StrictAntiOn (blanchard_steadyGap T ρ ν n δ) (Ioo 0 kmgr) := by
    intro x hx y hy hxy
    rw [hgap, hgap]
    have h1 := blanchard_avg_strictAnti T hx.1 hy.1 hxy
    have h2 := T.df_anti hx.1 hy.1 hxy
    have hy' := hdf y hy.1 hy.2
    have h3 : A / (T.df x - d) < A / (T.df y - d) :=
      div_lt_div_of_pos_left hA (by linarith) (by linarith)
    simp only at h1
    linarith
  -- a point with positive gap
  obtain ⟨k₁, ⟨hk1a, hk1b⟩, hk1⟩ : ∃ k₁, (0 < k₁ ∧ k₁ < kmgr) ∧
      0 < blanchard_steadyGap T ρ ν n δ k₁ := by
    have e1 := T.df_zero.eventually (eventually_gt_atTop (d + A))
    have e2 := (blanchard_avg_zero T).eventually (eventually_gt_atTop (m + 1))
    have e3 : ∀ᶠ k in 𝓝[>] (0 : ℝ), k < kmgr :=
      nhdsWithin_le_nhds (Iio_mem_nhds hkmgr)
    obtain ⟨k, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := (((e1.and e2).and e3).and self_mem_nhdsWithin).exists
    refine ⟨k, ⟨h4, h3⟩, ?_⟩
    rw [hgap]
    have hlt : A / (T.df k - d) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    linarith
  -- a later point with negative gap
  set M := T.f k₁ / k₁ with hMdef
  have hM : 0 < M := by
    have := T.df_lt_avg k₁ hk1a
    have := hdf k₁ hk1a hk1b
    simp only [hMdef]; linarith
  obtain ⟨k₂, ⟨hk2a, hk2b⟩, hk2⟩ : ∃ k₂, (k₁ < k₂ ∧ k₂ < kmgr) ∧
      blanchard_steadyGap T ρ ν n δ k₂ < 0 := by
    have hc : ContinuousAt T.df kmgr := T.df_cont.continuousAt (Ioi_mem_nhds hkmgr)
    have hlt : T.df kmgr < d + A / M := by
      rw [hmgr]; simp only [hddef]; linarith [div_pos hA hM]
    have e1 : ∀ᶠ k in 𝓝[<] kmgr, T.df k < d + A / M :=
      nhdsWithin_le_nhds (hc.eventually (gt_mem_nhds hlt))
    have e2 : ∀ᶠ k in 𝓝[<] kmgr, k₁ < k := nhdsWithin_le_nhds (Ioi_mem_nhds hk1b)
    obtain ⟨k, ⟨h1, h2⟩, h3⟩ := ((e1.and e2).and self_mem_nhdsWithin).exists
    have h3' : k < kmgr := h3
    refine ⟨k, ⟨h2, h3'⟩, ?_⟩
    rw [hgap]
    have hk0 : 0 < k := hk1a.trans h2
    have hdk := hdf k hk0 h3'
    have havg : T.f k / k < M := blanchard_avg_strictAnti T hk1a hk0 h2
    have hgt : M < A / (T.df k - d) := by
      rw [lt_div_iff₀ (by linarith)]
      have := mul_lt_mul_of_pos_left (show T.df k - d < A / M by linarith) hM
      rw [mul_div_cancel₀ _ hM.ne'] at this
      linarith
    linarith
  -- intermediate value theorem
  have hcont : ContinuousOn (blanchard_steadyGap T ρ ν n δ) (Icc k₁ k₂) := by
    have hsub : Icc k₁ k₂ ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le hk1a hx.1
    have hfc := (blanchard_f_continuousOn T).mono hsub
    have hdc := T.df_cont.mono hsub
    have hne : ∀ x ∈ Icc k₁ k₂, T.df x - δ - ρ ≠ 0 := by
      intro x hx
      have := hdf x (lt_of_lt_of_le hk1a hx.1) (lt_of_le_of_lt hx.2 hk2b)
      simp only [hddef] at this; linarith
    refine ((hfc.div continuousOn_id fun x hx => (hsub hx).ne').sub continuousOn_const).sub
      (continuousOn_const.div ((hdc.sub continuousOn_const).sub continuousOn_const) hne)
  obtain ⟨k, hk, hk0⟩ := intermediate_value_Icc' (hk2a.le) hcont ⟨hk2.le, hk1.le⟩
  have hkI : k ∈ Ioo 0 kmgr := ⟨lt_of_lt_of_le hk1a hk.1, lt_of_le_of_lt hk.2 hk2b⟩
  refine ⟨k, ⟨hkI, hk0⟩, fun k' ⟨hk', hk'0⟩ => ?_⟩
  exact hanti.injOn hk' hkI (hk'0.trans hk0.symm)

/-- Acemoglu, Proposition 9.10, MS p. 372 (steady state): with `ρ, ν > 0`, `n > ν`, `δ ≥ 0`,
there is exactly one steady state `(k*, c*)` of (9.43) and (9.49) with `k*, c* > 0`. -/
theorem proposition_9_10_steady_state (T : BlanchardTechnology) {ρ ν n δ : ℝ} (hρ : 0 < ρ)
    (hν : 0 < ν) (hn : ν < n) (hδ : 0 ≤ δ) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧ T.f p.1 - (n - ν + δ) * p.1 - p.2 = 0 ∧
      (T.df p.1 - δ - ρ) * p.2 - (ρ + ν) * n * p.1 = 0 := by
  obtain ⟨kmgr, hkmgr, hmgr⟩ := blanchard_exists_kmgr T (show 0 < ρ + δ by linarith)
  obtain ⟨k, ⟨⟨hk0, hkm⟩, hk⟩, huniq⟩ := equation_9_51 T hρ hν hn hδ hkmgr hmgr
  have hdk : ρ + δ < T.df k := by rw [← hmgr]; exact T.df_anti hk0 hkmgr hkm
  have hA : 0 < (ρ + ν) * n := mul_pos (by linarith) (by linarith)
  have hc : T.f k - (n - ν + δ) * k = k * ((ρ + ν) * n / (T.df k - δ - ρ)) := by
    simp only [blanchard_steadyGap] at hk
    have e : T.f k / k = (n - ν + δ) + (ρ + ν) * n / (T.df k - δ - ρ) := by linarith
    have := congrArg (· * k) e
    rw [div_mul_cancel₀ _ hk0.ne'] at this
    linarith
  refine ⟨(k, T.f k - (n - ν + δ) * k), ⟨hk0, ?_, by ring, ?_⟩, ?_⟩
  · rw [hc]; exact mul_pos hk0 (div_pos hA (by linarith))
  · simp only
    rw [hc]
    have hne : T.df k - δ - ρ ≠ 0 := by linarith
    field_simp
    ring
  · rintro ⟨k', c'⟩ ⟨hk', hc', h1, h2⟩
    simp only at hk' hc' h1 h2
    have hdk' : ρ + δ < T.df k' := by
      by_contra hcon
      push Not at hcon
      have : (T.df k' - δ - ρ) * c' ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hc'.le
      nlinarith
    have hk'm : k' < kmgr := by
      by_contra hcon
      push Not at hcon
      rcases hcon.eq_or_lt with h | h
      · rw [← h, hmgr] at hdk'; exact lt_irrefl _ hdk'
      · have := T.df_anti hkmgr hk' h
        linarith
    have hgap : blanchard_steadyGap T ρ ν n δ k' = 0 := by
      simp only [blanchard_steadyGap]
      have hc'' : c' = T.f k' - (n - ν + δ) * k' := by linarith
      have hne : T.df k' - δ - ρ ≠ 0 := by linarith
      rw [hc''] at h2
      field_simp
      linear_combination h2
    have := huniq k' ⟨⟨hk', hk'm⟩, hgap⟩
    subst this
    simp only [Prod.mk.injEq, true_and]
    linarith

/-- Acemoglu, (9.50) and MS p. 372: at a steady state with `k*, c* > 0`, `f'(k*) > ρ + δ` (so
`k* < k_mgr` for `f'(k_mgr) = ρ + δ`) and `c*/k* = (ρ + ν)n/(f'(k*) − δ − ρ)`. -/
theorem equation_9_50 (T : BlanchardTechnology) {ρ ν n δ k c kmgr : ℝ} (hρ : 0 < ρ)
    (hν : 0 < ν) (hn : ν < n) (hk : 0 < k) (hc : 0 < c) (hkmgr : 0 < kmgr)
    (hmgr : T.df kmgr = ρ + δ) (h949 : (T.df k - δ - ρ) * c - (ρ + ν) * n * k = 0) :
    ρ + δ < T.df k ∧ k < kmgr ∧ c / k = (ρ + ν) * n / (T.df k - δ - ρ) := by
  have hA : 0 < (ρ + ν) * n := mul_pos (by linarith) (by linarith)
  have hdk : ρ + δ < T.df k := by
    by_contra hcon
    push Not at hcon
    have : (T.df k - δ - ρ) * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hc.le
    nlinarith [mul_pos hA hk]
  refine ⟨hdk, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    rcases hcon.eq_or_lt with h | h
    · rw [← h, hmgr] at hdk; exact lt_irrefl _ hdk
    · have := T.df_anti hkmgr hk h
      linarith
  · have hne : T.df k - δ - ρ ≠ 0 := by linarith
    field_simp
    linear_combination h949

/-- Acemoglu, Proposition 9.10, MS p. 373: the steady state lies below the modified golden rule
(restating `equation_9_50`). -/
theorem proposition_9_10_below_mgr (T : BlanchardTechnology) {ρ ν n δ k c kmgr : ℝ}
    (hρ : 0 < ρ) (hν : 0 < ν) (hn : ν < n) (hk : 0 < k) (hc : 0 < c) (hkmgr : 0 < kmgr)
    (hmgr : T.df kmgr = ρ + δ) (h949 : (T.df k - δ - ρ) * c - (ρ + ν) * n * k = 0) :
    k < kmgr :=
  (equation_9_50 T hρ hν hn hk hc hkmgr hmgr h949).2.1

/-- Acemoglu, MS p. 372 (corrected): if `ρ ≥ n − ν`, then `k_mgr ≤ k_gold` and every steady state
with `k*, c* > 0` has `k* < k_gold` (`f'(k_gold) = n − ν + δ`): no overaccumulation. -/
theorem blanchard_below_kgold (T : BlanchardTechnology) {ρ ν n δ k c kmgr kgold : ℝ}
    (hρ : 0 < ρ) (hν : 0 < ν) (hn : ν < n) (hρn : n - ν ≤ ρ) (hk : 0 < k) (hc : 0 < c)
    (hkmgr : 0 < kmgr) (hkgold : 0 < kgold) (hmgr : T.df kmgr = ρ + δ)
    (hgold : T.df kgold = n - ν + δ) (h949 : (T.df k - δ - ρ) * c - (ρ + ν) * n * k = 0) :
    kmgr ≤ kgold ∧ k < kgold := by
  have hdk := (equation_9_50 T hρ hν hn hk hc hkmgr hmgr h949).1
  constructor
  · by_contra hcon
    push Not at hcon
    have := T.df_anti hkgold hkmgr hcon
    linarith
  · by_contra hcon
    push Not at hcon
    rcases hcon.eq_or_lt with h | h
    · rw [← h, hgold] at hdk; linarith
    · have := T.df_anti hkgold hk h
      linarith

/-- Acemoglu, Exercise 9.26, MS p. 380: at the steady state `(k*, c*)` (`k*, c* > 0`) the
Jacobian of (9.43), (9.49), `J = [[f'(k*) − m, −1], [f''(k*)c* − A, f'(k*) − δ − ρ]]`
(`m = n − ν + δ`, `A = (ρ + ν)n`), has negative determinant, so it has one negative and one
positive eigenvalue, each with an eigenvector. Here `f''(k*) ≤ 0` and `f'(k*) < f(k*)/k*`. -/
theorem exercise_9_26 {ρ ν n δ k c fk dfk d2fk : ℝ} (hρ : 0 < ρ) (hν : 0 < ν) (hn : ν < n)
    (hk : 0 < k) (hc : 0 < c) (hconc : dfk < fk / k) (hd2 : d2fk ≤ 0)
    (h943 : fk - (n - ν + δ) * k - c = 0) (h949 : (dfk - δ - ρ) * c - (ρ + ν) * n * k = 0) :
    let J : Matrix (Fin 2) (Fin 2) ℝ :=
      !![dfk - (n - ν + δ), -1; d2fk * c - (ρ + ν) * n, dfk - δ - ρ]
    J.det < 0 ∧ ∃ l₁ l₂ : ℝ, l₁ < 0 ∧ 0 < l₂ ∧
      (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ J.mulVec v = l₁ • v) ∧
      (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ J.mulVec v = l₂ • v) := by
  intro J
  have hA : 0 < (ρ + ν) * n := mul_pos (by linarith) (by linarith)
  have hdet : J.det = (dfk - (n - ν + δ)) * (dfk - δ - ρ) + (d2fk * c - (ρ + ν) * n) := by
    simp only [J, Matrix.det_fin_two_of]; ring
  -- the determinant is `A(kf' − f)/c + f''c < 0`
  have hdetneg : J.det < 0 := by
    rw [hdet]
    have hkf : dfk * k < fk := by rwa [lt_div_iff₀ hk] at hconc
    have key : ((dfk - (n - ν + δ)) * (dfk - δ - ρ) + (d2fk * c - (ρ + ν) * n)) * c =
        (ρ + ν) * n * (dfk * k - fk) + d2fk * c * c := by
      linear_combination (dfk - (n - ν + δ)) * h949 + (ρ + ν) * n * h943
    have hneg : ((dfk - (n - ν + δ)) * (dfk - δ - ρ) + (d2fk * c - (ρ + ν) * n)) * c < 0 := by
      rw [key]
      have h1 : (ρ + ν) * n * (dfk * k - fk) < 0 := mul_neg_of_pos_of_neg hA (by linarith)
      have h2 : d2fk * c * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hd2 hc.le) hc.le
      linarith
    exact (neg_of_mul_neg_left hneg hc.le)
  refine ⟨hdetneg, ?_⟩
  set a := dfk - (n - ν + δ)
  set b := dfk - δ - ρ
  set D := J.det
  set tr := a + b
  have hdisc : 0 < tr ^ 2 - 4 * D := by nlinarith [sq_nonneg tr]
  set s := Real.sqrt (tr ^ 2 - 4 * D)
  have hs : s ^ 2 = tr ^ 2 - 4 * D := Real.sq_sqrt hdisc.le
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hstr : |tr| < s := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hroot : ∀ l : ℝ, l ^ 2 - tr * l + D = 0 →
      ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ J.mulVec v = l • v := by
    intro l hl
    refine ⟨![1, a - l], fun h => by simpa using congrFun h 0, ?_⟩
    ext i
    fin_cases i
    · simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two, a]
    · simp only [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp only [Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
        Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one,
        Pi.smul_apply, smul_eq_mul, mul_one]
      have hD : D = a * b + (d2fk * c - (ρ + ν) * n) := hdet
      simp only [tr] at hl
      rw [hD] at hl
      simp only [a, b] at hl ⊢
      linear_combination hl
  refine ⟨(tr - s) / 2, (tr + s) / 2, ?_, ?_, hroot _ ?_, hroot _ ?_⟩
  · have := le_abs_self tr; linarith
  · have := neg_abs_le tr; linarith
  · linear_combination hs / 4
  · linear_combination hs / 4

/-- Acemoglu, Exercise 9.27, MS p. 380 (effect of `n`): if `k₁` and `k₂` are steady states
(roots of (9.51) below `k_mgr`) for birth rates `n₁ < n₂`, then `k₂ < k₁`. -/
theorem exercise_9_27_n (T : BlanchardTechnology) {ρ ν n₁ n₂ δ k₁ k₂ kmgr : ℝ} (hρ : 0 < ρ)
    (hν : 0 < ν) (hn₁ : ν < n₁) (hn : n₁ < n₂) (hkmgr : 0 < kmgr)
    (hmgr : T.df kmgr = ρ + δ) (hk₁ : 0 < k₁ ∧ k₁ < kmgr) (hk₂ : 0 < k₂ ∧ k₂ < kmgr)
    (h₁ : blanchard_steadyGap T ρ ν n₁ δ k₁ = 0) (h₂ : blanchard_steadyGap T ρ ν n₂ δ k₂ = 0) :
    k₂ < k₁ := by
  have hdf : ∀ k, 0 < k → k < kmgr → ρ + δ < T.df k := by
    intro k hk hkk
    have := T.df_anti hk hkmgr hkk
    rw [hmgr] at this; linarith
  by_contra hcon
  push Not at hcon
  have hd1 := hdf k₁ hk₁.1 hk₁.2
  have hd2 := hdf k₂ hk₂.1 hk₂.2
  have havg : T.f k₂ / k₂ ≤ T.f k₁ / k₁ :=
    (blanchard_avg_strictAnti T).antitoneOn hk₁.1 hk₂.1 hcon
  have hdf12 : T.df k₂ ≤ T.df k₁ := T.df_anti.antitoneOn hk₁.1 hk₂.1 hcon
  have h3 : (ρ + ν) * n₁ / (T.df k₁ - δ - ρ) < (ρ + ν) * n₂ / (T.df k₂ - δ - ρ) := by
    calc (ρ + ν) * n₁ / (T.df k₁ - δ - ρ) ≤ (ρ + ν) * n₁ / (T.df k₂ - δ - ρ) :=
          div_le_div_of_nonneg_left (by nlinarith) (by linarith) (by linarith)
      _ < (ρ + ν) * n₂ / (T.df k₂ - δ - ρ) :=
          div_lt_div_of_pos_right (by nlinarith) (by linarith)
  simp only [blanchard_steadyGap] at h₁ h₂
  linarith

/-- Acemoglu, Exercise 9.27, MS p. 380 (effect of `ν`): let `k₁` be the steady state for `ν₁` and
`k₂` the one for `ν₂ > ν₁` (both roots of (9.51) below the common `k_mgr`, with `n > ν₂`). Then
`k₂ > k₁` if `f'(k₁) − δ − ρ > n` and `k₂ < k₁` if `f'(k₁) − δ − ρ < n`: the effect of the
death rate on capital is ambiguous. -/
theorem exercise_9_27_nu (T : BlanchardTechnology) {ρ ν₁ ν₂ n δ k₁ k₂ kmgr : ℝ} (hρ : 0 < ρ)
    (hν₁ : 0 < ν₁) (hν : ν₁ < ν₂) (hn : ν₂ < n) (hkmgr : 0 < kmgr)
    (hmgr : T.df kmgr = ρ + δ) (hk₁ : 0 < k₁ ∧ k₁ < kmgr) (hk₂ : 0 < k₂ ∧ k₂ < kmgr)
    (h₁ : blanchard_steadyGap T ρ ν₁ n δ k₁ = 0) (h₂ : blanchard_steadyGap T ρ ν₂ n δ k₂ = 0) :
    (n < T.df k₁ - δ - ρ → k₁ < k₂) ∧ (T.df k₁ - δ - ρ < n → k₂ < k₁) := by
  have hdf : ∀ k, 0 < k → k < kmgr → ρ + δ < T.df k := by
    intro k hk hkk
    have := T.df_anti hk hkmgr hkk
    rw [hmgr] at this; linarith
  have hd1 := hdf k₁ hk₁.1 hk₁.2
  have hd2 := hdf k₂ hk₂.1 hk₂.2
  have hn0 : 0 < n := by linarith
  -- the gap for `ν₂` at `k₁`
  have hshift : blanchard_steadyGap T ρ ν₂ n δ k₁ =
      (ν₂ - ν₁) * (1 - n / (T.df k₁ - δ - ρ)) := by
    simp only [blanchard_steadyGap] at h₁ ⊢
    have hne : T.df k₁ - δ - ρ ≠ 0 := by linarith
    field_simp at h₁ ⊢
    linear_combination h₁
  -- the gap for `ν₂` is strictly decreasing on `(0, k_mgr)`
  have hanti : ∀ x y, 0 < x → x < y → y < kmgr →
      blanchard_steadyGap T ρ ν₂ n δ y < blanchard_steadyGap T ρ ν₂ n δ x := by
    intro x y hx hxy hy
    have h1 := blanchard_avg_strictAnti T hx (hx.trans hxy) hxy
    have h2 := T.df_anti hx (hx.trans hxy) hxy
    have hy' := hdf y (hx.trans hxy) hy
    have h3 : (ρ + ν₂) * n / (T.df x - δ - ρ) < (ρ + ν₂) * n / (T.df y - δ - ρ) :=
      div_lt_div_of_pos_left (by nlinarith) (by linarith) (by linarith)
    simp only at h1
    simp only [blanchard_steadyGap]
    linarith
  constructor
  · intro hbig
    have hpos : 0 < blanchard_steadyGap T ρ ν₂ n δ k₁ := by
      rw [hshift]
      apply mul_pos (by linarith)
      rw [sub_pos, div_lt_one (by linarith)]
      exact hbig
    by_contra hcon
    push Not at hcon
    rcases hcon.eq_or_lt with h | h
    · rw [h] at h₂; linarith
    · have := hanti k₂ k₁ hk₂.1 h hk₁.2; linarith
  · intro hsmall
    have hneg : blanchard_steadyGap T ρ ν₂ n δ k₁ < 0 := by
      rw [hshift]
      apply mul_neg_of_pos_of_neg (by linarith)
      rw [sub_neg, one_lt_div (by linarith)]
      exact hsmall
    by_contra hcon
    push Not at hcon
    rcases hcon.eq_or_lt with h | h
    · rw [← h] at h₂; linarith
    · have := hanti k₁ k₂ hk₁.1 h hk₂.2; linarith

end SteadyState

end Acemoglu.OverlappingGenerations

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The square-root economy and three printed claims of §9.8 (Acemoglu, MS pp. 372–373)

* `blanchard_sqrtTechnology`: `f(k) = √k`, `f'(k) = 1/(2√k)` satisfies `BlanchardTechnology`
  (non-vacuity of the steady-state results).
* With `ρ = ν = 1/100`, `n = 1/20`, `δ = 1/10` (so `ρ < n − ν`):
  `blanchard_sqrt_steady_state`: `(k*, c*) = (625/36, 125/72)` is the steady state;
  `k_mgr = 2500/121`, `k_gold = 625/49`.
* `equation_9_51_printed_false`: (9.51) also has the root `625/9 > k_mgr` (where `c < 0`), so the
  book's "(9.51) pins down a unique positive `k*`" is false; the true statement is uniqueness in
  `(0, k_mgr)` (`equation_9_51`).
* `blanchard_kmgr_lt_kgold_printed_false`: "naturally `k_mgr < k_gold`" (MS p. 372) fails here.
* `blanchard_no_overaccumulation_printed_false`: "there is no overaccumulation" (MS p. 373)
  fails here: `k* > k_gold`. Both need `ρ ≥ n − ν` (`blanchard_below_kgold`).
-/

namespace Acemoglu.OverlappingGenerations

open Filter Topology Set

section Examples

/-- `√k`, `1/(2√k)` is a `BlanchardTechnology`. -/
noncomputable def blanchard_sqrtTechnology : BlanchardTechnology where
  f := fun k => Real.sqrt k
  df := fun k => 1 / (2 * Real.sqrt k)
  hasDerivAt := fun _ hk => Real.hasDerivAt_sqrt hk.ne'
  df_anti := by
    intro x hx y hy hxy
    have hx' : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have h := Real.sqrt_lt_sqrt (le_of_lt hx) hxy
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  df_lt_avg := by
    intro k hk
    have hs : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
    have hkk : k = Real.sqrt k * Real.sqrt k := (Real.mul_self_sqrt hk.le).symm
    rw [div_lt_div_iff₀ (by positivity) hk, one_mul]
    nlinarith
  df_zero := by
    have h0 : Tendsto (fun k => 2 * Real.sqrt k) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have := ((Real.continuous_sqrt.tendsto 0).const_mul 2).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with k hk
        exact mul_pos two_pos (Real.sqrt_pos.mpr hk)
    simpa only [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp h0
  df_top := by
    have h := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.const_mul_atTop two_pos)
    simpa only [one_div, Function.comp_def] using h
  avg_top := by
    refine (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    have hs : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
    have hkk : k = Real.sqrt k * Real.sqrt k := (Real.mul_self_sqrt hk.le).symm
    simp only [Function.comp]
    rw [eq_div_iff hk.ne', inv_mul_eq_iff_eq_mul₀ hs.ne']
    exact hkk
  df_cont := by
    refine continuousOn_const.div (continuous_const.mul Real.continuous_sqrt).continuousOn ?_
    intro k hk
    exact (mul_pos two_pos (Real.sqrt_pos.mpr hk)).ne'

theorem blanchard_sqrt_625_36 : Real.sqrt (625 / 36) = 25 / 6 := by
  rw [show (625 / 36 : ℝ) = (25 / 6) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem blanchard_sqrt_625_9 : Real.sqrt (625 / 9) = 25 / 3 := by
  rw [show (625 / 9 : ℝ) = (25 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem blanchard_sqrt_2500_121 : Real.sqrt (2500 / 121) = 50 / 11 := by
  rw [show (2500 / 121 : ℝ) = (50 / 11) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem blanchard_sqrt_625_49 : Real.sqrt (625 / 49) = 25 / 7 := by
  rw [show (625 / 49 : ℝ) = (25 / 7) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The square-root economy with `ρ = ν = 1/100`, `n = 1/20`, `δ = 1/10`: `(625/36, 125/72)` solves
both steady-state equations; `f'(2500/121) = ρ + δ` (`k_mgr`) and `f'(625/49) = n − ν + δ`
(`k_gold`). -/
theorem blanchard_sqrt_steady_state :
    let T := blanchard_sqrtTechnology
    T.f (625 / 36) - (1 / 20 - 1 / 100 + 1 / 10) * (625 / 36) - 125 / 72 = 0 ∧
      (T.df (625 / 36) - 1 / 10 - 1 / 100) * (125 / 72) - (1 / 100 + 1 / 100) * (1 / 20) *
        (625 / 36) = 0 ∧
      T.df (2500 / 121) = 1 / 100 + 1 / 10 ∧ T.df (625 / 49) = 1 / 20 - 1 / 100 + 1 / 10 := by
  intro T
  simp only [T, blanchard_sqrtTechnology, blanchard_sqrt_625_36, blanchard_sqrt_2500_121,
    blanchard_sqrt_625_49]
  norm_num

/-- Acemoglu, MS p. 372, printed: "the second equation [(9.51)] pins down a unique positive level
of steady-state capital-labor ratio". False: in the square-root economy (9.51) has the two positive
roots `625/36 < k_mgr` and `625/9 > k_mgr` (at the latter `c = f(k) − mk < 0`). -/
theorem equation_9_51_printed_false :
    ¬ ∀ (T : BlanchardTechnology) (ρ ν n δ : ℝ), 0 < ρ → 0 < ν → ν < n → 0 ≤ δ →
      ∃! k, 0 < k ∧ blanchard_steadyGap T ρ ν n δ k = 0 := by
  intro h
  obtain ⟨k, _, hk⟩ := h blanchard_sqrtTechnology (1 / 100) (1 / 100) (1 / 20) (1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 : blanchard_steadyGap blanchard_sqrtTechnology (1 / 100) (1 / 100) (1 / 20) (1 / 10)
      (625 / 36) = 0 := by
    simp only [blanchard_steadyGap, blanchard_sqrtTechnology, blanchard_sqrt_625_36]
    norm_num
  have h2 : blanchard_steadyGap blanchard_sqrtTechnology (1 / 100) (1 / 100) (1 / 20) (1 / 10)
      (625 / 9) = 0 := by
    simp only [blanchard_steadyGap, blanchard_sqrtTechnology, blanchard_sqrt_625_9]
    norm_num
  have e1 := hk _ ⟨by norm_num, h1⟩
  have e2 := hk _ ⟨by norm_num, h2⟩
  rw [← e2] at e1
  norm_num at e1

/-- Acemoglu, MS p. 372, printed: "Naturally, `k_mgr` itself is less than `k_gold`". False when
`ρ < n − ν`: in the square-root economy `k_mgr = 2500/121 > 625/49 = k_gold`. -/
theorem blanchard_kmgr_lt_kgold_printed_false :
    ¬ ∀ (T : BlanchardTechnology) (ρ ν n δ kmgr kgold : ℝ), 0 < ρ → 0 < ν → ν < n → 0 ≤ δ →
      0 < kmgr → 0 < kgold → T.df kmgr = ρ + δ → T.df kgold = n - ν + δ → kmgr < kgold := by
  intro h
  obtain ⟨_, _, hm, hg⟩ := blanchard_sqrt_steady_state
  have := h blanchard_sqrtTechnology (1 / 100) (1 / 100) (1 / 20) (1 / 10) (2500 / 121)
    (625 / 49) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hm hg
  norm_num at this

/-- Acemoglu, MS pp. 372–373, printed: "in this economy there is always underaccumulation …
there is no overaccumulation". False when `ρ < n − ν`: the square-root economy's steady state
`k* = 625/36` (with `c* = 125/72 > 0`) exceeds `k_gold = 625/49`. -/
theorem blanchard_no_overaccumulation_printed_false :
    ¬ ∀ (T : BlanchardTechnology) (ρ ν n δ k c kgold : ℝ), 0 < ρ → 0 < ν → ν < n → 0 ≤ δ →
      0 < k → 0 < c → 0 < kgold → T.f k - (n - ν + δ) * k - c = 0 →
      (T.df k - δ - ρ) * c - (ρ + ν) * n * k = 0 → T.df kgold = n - ν + δ → k ≤ kgold := by
  intro h
  obtain ⟨h1, h2, _, hg⟩ := blanchard_sqrt_steady_state
  have := h blanchard_sqrtTechnology (1 / 100) (1 / 100) (1 / 20) (1 / 10) (625 / 36) (125 / 72)
    (625 / 49) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h1 h2 hg
  norm_num at this

end Examples

end Acemoglu.OverlappingGenerations

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Declining labour income: (9.52)–(9.53), Exercises 9.28 and 9.30 (Acemoglu §9.8)

Acemoglu, MS pp. 373–374 and Exercises 9.28, 9.30, MS p. 380. Labour efficiency declines at the
rate `ζ` with age: a member of cohort `τ` earns `e^{−ζ(t−τ)} w(t)`.

* `equation_9_52`: `ω(t | τ) = e^{−ζ(t−τ)} Ω(t)`, `Ω(t) = ∫_t^∞ e^{−∫_t^s (r+ν+ζ)} w(s) ds`, so
  `Ω̇ = (r + ν + ζ)Ω − w` (`blanchard_Omega_hasDerivAt`).
* `blanchard_effective_labour`: effective labour per head is `∫ e^{−ζ(t−τ)}L(t|τ)dτ / L(t) =
  n/(n + ζ)`. In units of effective labour, `k` follows (9.43).
* `equation_9_53` (corrected sign): `ċ = (f'(k) − δ − ρ + ζ)c − (ρ + ν)(n + ζ)k`;
  `equation_9_53_printed_false`: the printed `−ζ` contradicts the derived law, and
  `equation_9_53_printed_below_mgr`: with the printed sign every steady state has `k* < k_mgr`,
  contradicting the text's claim that `k*` can exceed `k_mgr`.
* `exercise_9_28_2`: if `f(k_gold)/k_gold − (n − ν + δ) > ρ + ν`, then for all large `ζ` a steady
  state with `k*, c* > 0` exists and every such steady state has `k* > k_gold`;
  `exercise_9_28_2_instance`: this holds in a square-root economy with `ρ ≥ n − ν`, where without
  the decline (`ζ = 0`) there is no overaccumulation (`blanchard_below_kgold`).
* `exercise_9_30_1`: with `n = 0` (no births) the model of §9.8 has no cohorts
  (`exercise_9_30_no_births`, conflicting with `n > ν`); all agents are alike, consumption per
  effective unit grows at `r − ρ + ζ`, the steady state has `f'(k*) = ρ + δ − ζ` while the golden
  rule (effective labour shrinking at `ν + ζ`) is `f'(k_gold) = δ − ν − ζ`; hence `k* < k_gold`.
* `exercise_9_30_2`: `n > 0`, `ν = 0`: overaccumulation for large `ζ` under
  `f(k_gold)/k_gold − (n + δ) > ρ`; `exercise_9_30_2_converse`: if instead this is `≤ ρ`, no `ζ`
  gives `k* ≥ k_gold`; `exercise_9_30_2_printed_false`: the unconditional claim is false.
-/

namespace Acemoglu.OverlappingGenerations

open MeasureTheory Filter Topology Set

section DecliningLabour

/-- Acemoglu, (9.52), MS p. 374 (corrected exponent): human wealth of cohort `τ` with labour
efficiency `e^{−ζ(s−τ)}`. -/
noncomputable def blanchard_humanWealthCohort (r : ℝ → ℝ) (ν ζ τ : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ioi t, blanchard_discount r ν t s * (Real.exp (-ζ * (s - τ)) * w s)

/-- Acemoglu, (9.52), MS p. 374: `ω(t | τ) = e^{−ζ(t−τ)} Ω(t)`, where
`Ω(t) = ∫_t^∞ e^{−∫_t^s (r + ν + ζ)} w(s) ds` is human wealth at the annuity rate `r + ζ + ν`. -/
theorem equation_9_52 {r w : ℝ → ℝ} (hr : Continuous r) (ν ζ τ t : ℝ) :
    blanchard_humanWealthCohort r ν ζ τ w t =
      Real.exp (-ζ * (t - τ)) * blanchard_humanWealth (fun u => r u + ζ) ν w t := by
  simp only [blanchard_humanWealthCohort, blanchard_humanWealth]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  have hrc : Continuous fun u => r u + ν := hr.add continuous_const
  have hi : ∫ u in t..s, (r u + ζ + ν) = (∫ u in t..s, (r u + ν)) + ζ * (s - t) := by
    have e : (fun u => r u + ζ + ν) = fun u => (r u + ν) + ζ := by funext u; ring
    rw [e, intervalIntegral.integral_add (hrc.intervalIntegrable t s) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  simp only [blanchard_discount]
  rw [hi]
  have e2 : Real.exp (-∫ u in t..s, (r u + ν)) * Real.exp (-ζ * (s - τ)) =
      Real.exp (-ζ * (t - τ)) * Real.exp (-((∫ u in t..s, (r u + ν)) + ζ * (s - t))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [← mul_assoc, e2]
  ring

/-- Acemoglu, MS p. 374: `Ω̇ = (r + ν + ζ)Ω − w` (from `blanchard_humanWealth_hasDerivAt` at the
rate `r + ζ`). -/
theorem blanchard_Omega_hasDerivAt {ν ζ : ℝ} {r w : ℝ → ℝ} (hr : Continuous r)
    (hw : Continuous w)
    (hint : ∀ b, IntegrableOn (fun s => blanchard_discount (fun u => r u + ζ) ν 0 s * w s)
      (Ioi b)) (t : ℝ) :
    HasDerivAt (blanchard_humanWealth (fun u => r u + ζ) ν w)
      ((r t + ν + ζ) * blanchard_humanWealth (fun u => r u + ζ) ν w t - w t) t := by
  have h := blanchard_humanWealth_hasDerivAt (r := fun u => r u + ζ)
    (hr.add continuous_const) hw hint t
  convert h using 2
  ring

/-- Acemoglu, MS pp. 373–374: effective labour per head,
`∫_{−∞}^t e^{−ζ(t−τ)} L(t | τ) dτ = n/(n + ζ) · L(t)` (`n + ζ > 0`). -/
theorem blanchard_effective_labour {n ν ζ : ℝ} (hnζ : 0 < n + ζ) (t : ℝ) :
    ∫ τ in Iic t, Real.exp (-ζ * (t - τ)) * cohort_size n ν t τ =
      n / (n + ζ) * cohort_population n ν t := by
  have h : ∀ τ, Real.exp (-ζ * (t - τ)) * cohort_size n ν t τ =
      n * Real.exp (-(ν + ζ) * t) * Real.exp ((n + ζ) * τ) := by
    intro τ
    rw [cohort_size_eq]
    have : Real.exp (-ζ * (t - τ)) * (n * Real.exp (-ν * t) * Real.exp (n * τ)) =
        n * (Real.exp (-ζ * (t - τ)) * Real.exp (-ν * t) * Real.exp (n * τ)) := by ring
    rw [this, ← Real.exp_add, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    ring_nf
  simp_rw [h]
  rw [integral_const_mul, integral_exp_mul_Iic hnζ, cohort_population]
  have e : (n - ν) * t = -(ν + ζ) * t + (n + ζ) * t := by ring
  rw [e, Real.exp_add]
  field_simp

/-- Acemoglu, (9.53) corrected, MS p. 374. In units of effective labour, with (9.47)
`c = (ρ + ν)(k + Ω)` at all dates, (9.43) and `Ω̇ = (r + ν + ζ)Ω − w`, factor prices (9.42):
`ċ = (f'(k) − δ − ρ + ζ)c − (ρ + ν)(n + ζ)k`. -/
theorem equation_9_53 {ρ ν n δ ζ t : ℝ} {f f' k Ω c : ℝ → ℝ}
    (h947 : ∀ s, c s = (ρ + ν) * (k s + Ω s))
    (h943 : HasDerivAt k (f (k t) - (n - ν + δ) * k t - c t) t)
    (hΩ : HasDerivAt Ω ((f' (k t) - δ + ν + ζ) * Ω t - (f (k t) - k t * f' (k t))) t) :
    HasDerivAt c ((f' (k t) - δ - ρ + ζ) * c t - (ρ + ν) * (n + ζ) * k t) t := by
  convert equation_9_48 h947 h943 hΩ using 1
  rw [h947 t]
  ring

/-- Acemoglu, (9.53) as printed, MS p. 374, is false: along any path satisfying the hypotheses of
`equation_9_53` with `ζ > 0` and `c(t) > 0`, consumption does not follow the printed
`ċ = (f'(k) − δ − ρ − ζ)c − (ρ + ν)(n + ζ)k`. -/
theorem equation_9_53_printed_false {ρ ν n δ ζ t : ℝ} {f f' k Ω c : ℝ → ℝ} (hζ : 0 < ζ)
    (h947 : ∀ s, c s = (ρ + ν) * (k s + Ω s))
    (h943 : HasDerivAt k (f (k t) - (n - ν + δ) * k t - c t) t)
    (hΩ : HasDerivAt Ω ((f' (k t) - δ + ν + ζ) * Ω t - (f (k t) - k t * f' (k t))) t)
    (hc : 0 < c t) :
    ¬ HasDerivAt c ((f' (k t) - δ - ρ - ζ) * c t - (ρ + ν) * (n + ζ) * k t) t := by
  intro h
  have := (equation_9_53 h947 h943 hΩ).unique h
  nlinarith

/-- Non-vacuity of `equation_9_53_printed_false`: linear paths through `k = Ω = 1` at `t = 0` in
the square-root economy (`ρ = ν = 1/100`, `n = 1/20`, `δ = 1/10`, `ζ = 1`) satisfy its
hypotheses, with `c(0) = 1/50 > 0`. -/
theorem equation_9_53_printed_false_instance :
    let T := blanchard_sqrtTechnology
    let ρ : ℝ := 1 / 100
    let ν : ℝ := 1 / 100
    let n : ℝ := 1 / 20
    let δ : ℝ := 1 / 10
    let ζ : ℝ := 1
    let vk : ℝ := T.f 1 - (n - ν + δ) * 1 - (ρ + ν) * (1 + 1)
    let vΩ : ℝ := (T.df 1 - δ + ν + ζ) * 1 - (T.f 1 - 1 * T.df 1)
    let k : ℝ → ℝ := fun s => 1 + vk * s
    let Ω : ℝ → ℝ := fun s => 1 + vΩ * s
    let c : ℝ → ℝ := fun s => (ρ + ν) * (k s + Ω s)
    (∀ s, c s = (ρ + ν) * (k s + Ω s)) ∧
      HasDerivAt k (T.f (k 0) - (n - ν + δ) * k 0 - c 0) 0 ∧
      HasDerivAt Ω ((T.df (k 0) - δ + ν + ζ) * Ω 0 - (T.f (k 0) - k 0 * T.df (k 0))) 0 ∧
      0 < c 0 := by
  intro T ρ ν n δ ζ vk vΩ k Ω c
  have hk : HasDerivAt k vk 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).const_mul vk).const_add 1 using 1; ring
  have hΩ : HasDerivAt Ω vΩ 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).const_mul vΩ).const_add 1 using 1; ring
  refine ⟨fun _ => rfl, ?_, ?_, ?_⟩
  · convert hk using 1
    simp [k, c, Ω, vk]
  · convert hΩ using 1
    simp [k, Ω, vΩ]
  · simp only [c, k, Ω, ρ, ν]
    norm_num

/-- Acemoglu, MS p. 374, consequence of the printed sign: a steady state of (9.43) and the
printed (9.53), `(f'(k) − δ − ρ − ζ)c = (ρ + ν)(n + ζ)k` with `k, c > 0`, `ζ ≥ 0`, has
`f'(k) > ρ + δ + ζ ≥ ρ + δ`, i.e. `k < k_mgr`: the printed equation cannot deliver the text's
`k* > k_mgr`. -/
theorem equation_9_53_printed_below_mgr (T : BlanchardTechnology) {ρ ν n δ ζ k c kmgr : ℝ}
    (hρ : 0 < ρ) (hν : 0 ≤ ν) (hn : 0 < n) (hζ : 0 ≤ ζ) (hk : 0 < k) (hc : 0 < c)
    (hkmgr : 0 < kmgr) (hmgr : T.df kmgr = ρ + δ)
    (hss : (T.df k - δ - ρ - ζ) * c - (ρ + ν) * (n + ζ) * k = 0) : k < kmgr := by
  have hA : 0 < (ρ + ν) * (n + ζ) * k := mul_pos (mul_pos (by linarith) (by linarith)) hk
  have hdk : ρ + δ < T.df k := by
    by_contra hcon
    push Not at hcon
    have : (T.df k - δ - ρ - ζ) * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hc.le
    linarith
  by_contra hcon
  push Not at hcon
  rcases hcon.eq_or_lt with h | h
  · rw [← h, hmgr] at hdk; exact lt_irrefl _ hdk
  · have := T.df_anti hkmgr hk h
    linarith

/-- The corrected steady state with declining labour income, divided by `k`. -/
theorem blanchard_zeta_steady_iff {ρ ν n δ ζ k c fk dfk : ℝ} (hk : 0 < k)
    (h943 : fk - (n - ν + δ) * k - c = 0) :
    (dfk - δ - ρ + ζ) * c - (ρ + ν) * (n + ζ) * k = 0 ↔
      (dfk - δ - ρ + ζ) * (fk / k - (n - ν + δ)) = (ρ + ν) * (n + ζ) := by
  have hc : c = k * (fk / k - (n - ν + δ)) := by
    field_simp; linarith
  rw [hc]
  constructor
  · intro h
    have : k * ((dfk - δ - ρ + ζ) * (fk / k - (n - ν + δ)) - (ρ + ν) * (n + ζ)) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hk.ne'
    · linarith
  · intro h
    linear_combination k * h

/-- Acemoglu, Exercise 9.28 (2), MS p. 380, in the form that holds: let `f'(k_gold) = n − ν + δ`
and suppose the golden-rule wage–capital ratio `f(k_gold)/k_gold − (n − ν + δ)` exceeds `ρ + ν`.
Then there is `ζ₀` such that for every `ζ ≥ ζ₀` the corrected system (9.43), (9.53) has a steady
state with `k*, c* > 0`, and every such steady state has `k* > k_gold` (overaccumulation). -/
theorem exercise_9_28_2 (T : BlanchardTechnology) {ρ ν n δ kgold : ℝ} (hρ : 0 < ρ)
    (hν : 0 ≤ ν) (hn : ν < n) (hδ : 0 ≤ δ) (hkgold : 0 < kgold)
    (hgold : T.df kgold = n - ν + δ) (hgap : ρ + ν < T.f kgold / kgold - (n - ν + δ)) :
    ∃ ζ₀, 0 < ζ₀ ∧ ∀ ζ, ζ₀ ≤ ζ →
      (∃ k c, 0 < k ∧ 0 < c ∧ T.f k - (n - ν + δ) * k - c = 0 ∧
        (T.df k - δ - ρ + ζ) * c - (ρ + ν) * (n + ζ) * k = 0) ∧
      ∀ k c, 0 < k → 0 < c → T.f k - (n - ν + δ) * k - c = 0 →
        (T.df k - δ - ρ + ζ) * c - (ρ + ν) * (n + ζ) * k = 0 → kgold < k := by
  set m := n - ν + δ with hmdef
  set d := δ + ρ with hddef
  set G := T.f kgold / kgold - m with hGdef
  set B := (ρ + ν) * n with hBdef
  have hG : 0 < G := by linarith
  have hB : 0 ≤ B := mul_nonneg (by linarith) (by linarith)
  set X := (B - (m - d) * G) / (G - (ρ + ν)) with hXdef
  set ζ₀ := max (max (d - m) X) 0 + 1 with hζ₀
  have hζ₀1 : d - m + 1 ≤ ζ₀ := by
    simp only [hζ₀]; linarith [le_max_left (d - m) X, le_max_left (max (d - m) X) 0]
  have hζ₀2 : X + 1 ≤ ζ₀ := by
    simp only [hζ₀]; linarith [le_max_right (d - m) X, le_max_left (max (d - m) X) 0]
  have hζ₀pos : 0 < ζ₀ := by
    simp only [hζ₀]; linarith [le_max_right (max (d - m) X) 0]
  -- the key inequality at `k_gold` for `ζ ≥ ζ₀`
  have hkey : ∀ ζ, ζ₀ ≤ ζ → (ρ + ν) * (n + ζ) < (m - d + ζ) * G := by
    intro ζ hζ
    have h1 : X < ζ := by linarith
    rw [div_lt_iff₀ (by linarith)] at h1
    simp only [hBdef] at h1
    nlinarith
  refine ⟨ζ₀, hζ₀pos, fun ζ hζ => ⟨?_, ?_⟩⟩
  · -- existence: intermediate value theorem on `[k_gold, k̄]`, `f(k̄)/k̄ = m`
    have hm : 0 < m := by simp only [hmdef]; linarith
    obtain ⟨kb, hkb, hkbg⟩ := ((T.avg_top.eventually (gt_mem_nhds hm)).and
      (eventually_gt_atTop kgold)).exists
    have hsub : Icc kgold kb ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le hkgold hx.1
    have havgc : ContinuousOn (fun k => T.f k / k) (Icc kgold kb) :=
      ((blanchard_f_continuousOn T).mono hsub).div continuousOn_id fun x hx => (hsub hx).ne'
    obtain ⟨kbar, hkbar, hkbarm⟩ := intermediate_value_Icc' hkbg.le havgc
      ⟨hkb.le, by simp only [hGdef] at hG; linarith⟩
    simp only at hkbarm
    have hkbar0 : 0 < kbar := hsub hkbar
    set Ψ : ℝ → ℝ := fun k => (T.df k - δ - ρ + ζ) * (T.f k / k - m) - (ρ + ν) * (n + ζ)
      with hΨdef
    have hΨg : 0 < Ψ kgold := by
      simp only [hΨdef, hgold]
      have := hkey ζ hζ
      simp only [hGdef, hddef] at this
      linarith
    have hΨb : Ψ kbar < 0 := by
      simp only [hΨdef, hkbarm, sub_self, mul_zero, zero_sub, neg_neg_iff_pos]
      exact mul_pos (by linarith) (by linarith)
    have hkgb : kgold < kbar := by
      rcases hkbar.1.eq_or_lt with h | h
      · rw [← h] at hΨb; linarith
      · exact h
    have hsub' : Icc kgold kbar ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le hkgold hx.1
    have hΨc : ContinuousOn Ψ (Icc kgold kbar) :=
      ((((T.df_cont.mono hsub').sub continuousOn_const).sub continuousOn_const).add
        continuousOn_const).mul
        ((((blanchard_f_continuousOn T).mono hsub').div continuousOn_id
          fun x hx => (hsub' hx).ne').sub continuousOn_const) |>.sub continuousOn_const
    obtain ⟨k, hk, hk0⟩ := intermediate_value_Icc' hkgb.le hΨc ⟨hΨb.le, hΨg.le⟩
    have hk0' : 0 < k := hsub' hk
    have hkb' : k < kbar := by
      rcases hk.2.eq_or_lt with h | h
      · rw [h] at hk0; linarith
      · exact h
    have havg : m < T.f k / k := by
      rw [← hkbarm]; exact blanchard_avg_strictAnti T hk0' hkbar0 hkb'
    have h943 : T.f k - m * k - (T.f k - m * k) = 0 := by ring
    refine ⟨k, T.f k - m * k, hk0', ?_, h943, ?_⟩
    · have : 0 < k * (T.f k / k - m) := mul_pos hk0' (by linarith)
      have h2 : k * (T.f k / k) = T.f k := by field_simp
      rw [mul_sub, h2] at this
      linarith
    · rw [blanchard_zeta_steady_iff hk0' h943]
      simp only [hΨdef] at hk0
      linarith
  · intro k c hk hc h943 h953
    rw [blanchard_zeta_steady_iff hk h943] at h953
    by_contra hcon
    push Not at hcon
    have havg : G ≤ T.f k / k - m := by
      have := (blanchard_avg_strictAnti T).antitoneOn hk hkgold hcon
      simp only [hGdef]
      linarith
    have hdf : m ≤ T.df k := by
      rw [← hgold]; exact T.df_anti.antitoneOn hk hkgold hcon
    have hpos1 : 0 ≤ m - d + ζ := by linarith
    have hprod : (m - d + ζ) * G ≤ (T.df k - δ - ρ + ζ) * (T.f k / k - m) := by
      apply mul_le_mul _ havg hG.le (by linarith)
      simp only [hddef]; linarith
    have := hkey ζ hζ
    linarith

/-- Acemoglu, Exercise 9.28 (2), MS p. 380, non-vacuity: in the square-root economy with
`ρ = 1/20`, `ν = 1/100`, `n = 1/20`, `δ = 1/10` (so `ρ ≥ n − ν`, no overaccumulation at
`ζ = 0`), `k_gold = 625/49` and `f(k_gold)/k_gold − (n − ν + δ) = 7/50 > ρ + ν`. -/
theorem exercise_9_28_2_instance :
    blanchard_sqrtTechnology.df (625 / 49) = 1 / 20 - 1 / 100 + 1 / 10 ∧
      (1 / 20 : ℝ) + 1 / 100 <
        blanchard_sqrtTechnology.f (625 / 49) / (625 / 49) - (1 / 20 - 1 / 100 + 1 / 10) ∧
      (1 / 20 : ℝ) - 1 / 100 ≤ 1 / 20 := by
  simp only [blanchard_sqrtTechnology, blanchard_sqrt_625_49]
  norm_num

/-- Acemoglu, Exercise 9.30, MS p. 380: with `n = 0` there are no births, so the cohorts of (9.40)
vanish and their total is `0 ≠ L(t)`: `n = 0` is outside the model of §9.8 (which assumes
`n > ν`). -/
theorem exercise_9_30_no_births (ν t : ℝ) :
    (∀ τ, cohort_size 0 ν t τ = 0) ∧
      ∫ τ in Iic t, cohort_size 0 ν t τ ≠ cohort_population 0 ν t := by
  have h : ∀ τ, cohort_size 0 ν t τ = 0 := fun τ => by simp [cohort_size]
  refine ⟨h, ?_⟩
  simp_rw [h]
  rw [integral_zero, cohort_population]
  exact (Real.exp_pos _).ne

/-- Acemoglu, Exercise 9.30 (1), MS p. 380, under the consistent reading of `n = 0`: without births
all agents are alike (born at `0`, efficiency `e^{−ζt}`), so consumption per effective unit
`c̃ = e^{ζt}c` grows at `r − ρ + ζ` (from the Euler equation (9.44)); a steady state has
`f'(k*) = ρ + δ − ζ`; effective labour shrinks at `ν + ζ`, so the golden rule is
`f'(k_gold) = δ − ν − ζ`. Hence `k* < k_gold` for every `ζ`. -/
theorem exercise_9_30_1 (T : BlanchardTechnology) {ρ ν δ ζ t kstar kgold : ℝ} {r c : ℝ → ℝ}
    (hρ : 0 < ρ) (hν : 0 < ν) (heuler : HasDerivAt c ((r t - ρ) * c t) t)
    (hk : 0 < kstar) (hkg : 0 < kgold) (hstar : T.df kstar = ρ + δ - ζ)
    (hgold : T.df kgold = δ - ν - ζ) :
    HasDerivAt (fun s => Real.exp (ζ * s) * c s)
      ((r t - ρ + ζ) * (Real.exp (ζ * t) * c t)) t ∧ kstar < kgold := by
  refine ⟨?_, ?_⟩
  · have hE : HasDerivAt (fun s => Real.exp (ζ * s)) (Real.exp (ζ * t) * ζ) t := by
      simpa using ((hasDerivAt_id' t).const_mul ζ).exp
    convert hE.mul heuler using 1
    ring
  · by_contra hcon
    push Not at hcon
    have := T.df_anti.antitoneOn hkg hk hcon
    linarith

/-- Acemoglu, Exercise 9.30 (2), MS p. 380, in the form that holds: with `ν = 0` and `n > 0`, if
`f(k_gold)/k_gold − (n + δ) > ρ`, then for all large `ζ` there is a steady state, and every steady
state has `k* > k_gold`. A special case of `exercise_9_28_2`. -/
theorem exercise_9_30_2 (T : BlanchardTechnology) {ρ n δ kgold : ℝ} (hρ : 0 < ρ) (hn : 0 < n)
    (hδ : 0 ≤ δ) (hkgold : 0 < kgold) (hgold : T.df kgold = n - 0 + δ)
    (hgap : ρ + 0 < T.f kgold / kgold - (n - 0 + δ)) :
    ∃ ζ₀, 0 < ζ₀ ∧ ∀ ζ, ζ₀ ≤ ζ →
      (∃ k c, 0 < k ∧ 0 < c ∧ T.f k - (n - 0 + δ) * k - c = 0 ∧
        (T.df k - δ - ρ + ζ) * c - (ρ + 0) * (n + ζ) * k = 0) ∧
      ∀ k c, 0 < k → 0 < c → T.f k - (n - 0 + δ) * k - c = 0 →
        (T.df k - δ - ρ + ζ) * c - (ρ + 0) * (n + ζ) * k = 0 → kgold < k :=
  exercise_9_28_2 T hρ le_rfl hn hδ hkgold hgold hgap

/-- Acemoglu, Exercise 9.30 (2), MS p. 380, the converse: with `ν = 0`, `n > 0`, if
`f(k_gold)/k_gold − (n + δ) ≤ ρ`, then for every `ζ ≥ 0` every steady state has `k* < k_gold`. -/
theorem exercise_9_30_2_converse (T : BlanchardTechnology) {ρ n δ ζ kgold k c : ℝ}
    (hρ : 0 < ρ) (hn : 0 < n) (hζ : 0 ≤ ζ) (hkgold : 0 < kgold)
    (hgold : T.df kgold = n + δ) (hgap : T.f kgold / kgold - (n + δ) ≤ ρ) (hk : 0 < k)
    (hc : 0 < c) (h943 : T.f k - (n - 0 + δ) * k - c = 0)
    (h953 : (T.df k - δ - ρ + ζ) * c - (ρ + 0) * (n + ζ) * k = 0) : k < kgold := by
  rw [blanchard_zeta_steady_iff hk h943] at h953
  have hc' : c = k * (T.f k / k - (n - 0 + δ)) := by field_simp; linarith
  have hpos2 : 0 < T.f k / k - (n - 0 + δ) := by
    rw [hc'] at hc; exact pos_of_mul_pos_right hc hk.le
  have hpos1 : 0 < T.df k - δ - ρ + ζ := by
    have : 0 < (ρ + 0) * (n + ζ) := mul_pos (by linarith) (by linarith)
    rw [← h953] at this
    exact pos_of_mul_pos_left this hpos2.le
  by_contra hcon
  push Not at hcon
  have havg : T.f k / k ≤ T.f kgold / kgold :=
    (blanchard_avg_strictAnti T).antitoneOn hkgold hk hcon
  have hdf : T.df k ≤ n + δ := by rw [← hgold]; exact T.df_anti.antitoneOn hkgold hk hcon
  have h1 : (T.df k - δ - ρ + ζ) * (T.f k / k - (n - 0 + δ)) ≤ (n - ρ + ζ) * ρ := by
    apply mul_le_mul (by linarith) (by linarith) hpos2.le (by linarith)
  nlinarith

/-- Acemoglu, Exercise 9.30 (2), MS p. 380, as printed ("there exists `ζ > 0` sufficiently high
such that if `n > 0` and `ν = 0`, `k* > k_gold`") is false for some economies: in the square-root
economy with `ρ = 1/5`, `n = δ = 1/20` (`k_gold = 25`, `f(k_gold)/k_gold − (n + δ) = 1/10 ≤ ρ`) no
`ζ > 0` gives a steady state with `k* > k_gold`. -/
theorem exercise_9_30_2_printed_false :
    ¬ ∀ (T : BlanchardTechnology) (ρ n δ kgold : ℝ), 0 < ρ → 0 < n → 0 ≤ δ → 0 < kgold →
      T.df kgold = n + δ → ∃ ζ, 0 < ζ ∧ ∃ k c, 0 < k ∧ 0 < c ∧
        T.f k - (n - 0 + δ) * k - c = 0 ∧
        (T.df k - δ - ρ + ζ) * c - (ρ + 0) * (n + ζ) * k = 0 ∧ kgold < k := by
  intro h
  have h25 : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hg : blanchard_sqrtTechnology.df 25 = 1 / 20 + 1 / 20 := by
    simp only [blanchard_sqrtTechnology, h25]; norm_num
  obtain ⟨ζ, hζ, k, c, hk, hc, h1, h2, hlt⟩ :=
    h blanchard_sqrtTechnology (1 / 5) (1 / 20) (1 / 20) 25 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hg
  have hgap : blanchard_sqrtTechnology.f 25 / 25 - (1 / 20 + 1 / 20) ≤ 1 / 5 := by
    simp only [blanchard_sqrtTechnology, h25]; norm_num
  have := exercise_9_30_2_converse blanchard_sqrtTechnology (by norm_num) (by norm_num) hζ.le
    (by norm_num) hg hgap hk hc h1 h2
  linarith

end DecliningLabour

end Acemoglu.OverlappingGenerations

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Exercises 9.25 and 9.29: technological progress and non-Ricardian taxes (Acemoglu §9.8)

Acemoglu, Exercises 9.25 and 9.29, MS p. 380.

* Exercise 9.25 (labour-augmenting progress at rate `g`, variables per effective worker):
  `exercise_9_25_detrend` (detrended individual consumption grows at `r − ρ − g`, detrended human
  wealth satisfies `Ω̇ = (r + ν − g)Ω − ŵ`), `exercise_9_25_euler` (the detrended (9.49)
  `ċ = (f'(k) − δ − ρ − g)c − (ρ + ν)nk` with `k̇ = f(k) − (n − ν + δ + g)k − c`),
  `exercise_9_25_steady_state` (the system is (9.43), (9.49) with `δ + g` for `δ`: unique steady
  state), `exercise_9_25_growth_effect` (faster progress lowers `k*` per effective worker).
* Exercise 9.29 (government spending `G`, lump-sum taxes `T`, debt `b`): `exercise_9_29`
  (`ċ = (f'(k) − δ − ρ)c − (ρ + ν)n(k + b)`: taxes enter only through debt),
  `exercise_9_29_nonricardian` (at the same `(k, c)`, economies with different debt — i.e.
  different tax timing — have different consumption dynamics iff `n ≠ 0`; with `n = 0` the debt
  drops out, the Ricardian case).
-/

namespace Acemoglu.OverlappingGenerations

open Filter Topology Set

section Exercises

/-- Acemoglu, Exercise 9.25, MS p. 380: detrending by `e^{gt}`. If individual consumption follows
(9.44) `ċ = (r − ρ)c`, then `ĉ = e^{−gt}c` grows at `r − ρ − g`; if human wealth satisfies
`ω̇ = (r + ν)ω − e^{gt}ŵ`, then `Ω̂ = e^{−gt}ω` satisfies `Ω̂' = (r + ν − g)Ω̂ − ŵ`. -/
theorem exercise_9_25_detrend {ρ ν g r t ŵ : ℝ} {c ω : ℝ → ℝ}
    (hc : HasDerivAt c ((r - ρ) * c t) t)
    (hω : HasDerivAt ω ((r + ν) * ω t - Real.exp (g * t) * ŵ) t) :
    HasDerivAt (fun s => Real.exp (-g * s) * c s) ((r - ρ - g) * (Real.exp (-g * t) * c t)) t ∧
      HasDerivAt (fun s => Real.exp (-g * s) * ω s)
        ((r + ν - g) * (Real.exp (-g * t) * ω t) - ŵ) t := by
  have hE : HasDerivAt (fun s => Real.exp (-g * s)) (Real.exp (-g * t) * (-g)) t := by
    simpa using ((hasDerivAt_id' t).const_mul (-g)).exp
  have he : Real.exp (-g * t) * Real.exp (g * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  refine ⟨?_, ?_⟩
  · convert hE.mul hc using 1
    ring
  · convert hE.mul hω using 1
    linear_combination ŵ * he

/-- Acemoglu, Exercise 9.25, MS p. 380: per effective worker, with
`c = (ρ + ν)(k + Ω)` at all dates, `k̇ = f(k) − (n − ν + δ + g)k − c` and
`Ω̇ = (f'(k) − δ + ν − g)Ω − (f(k) − kf'(k))`: `ċ = (f'(k) − δ − ρ − g)c − (ρ + ν)nk`. -/
theorem exercise_9_25_euler {ρ ν n δ g t : ℝ} {f f' k Ω c : ℝ → ℝ}
    (h947 : ∀ s, c s = (ρ + ν) * (k s + Ω s))
    (hk : HasDerivAt k (f (k t) - (n - ν + δ + g) * k t - c t) t)
    (hΩ : HasDerivAt Ω ((f' (k t) - δ + ν - g) * Ω t - (f (k t) - k t * f' (k t))) t) :
    HasDerivAt c ((f' (k t) - δ - ρ - g) * c t - (ρ + ν) * n * k t) t := by
  convert equation_9_48 h947 hk hΩ using 1
  rw [h947 t]
  ring

/-- Acemoglu, Exercise 9.25, MS p. 380: the detrended steady state is unique (Proposition 9.10's
steady-state part with `δ + g ≥ 0` in place of `δ`). -/
theorem exercise_9_25_steady_state (T : BlanchardTechnology) {ρ ν n δ g : ℝ} (hρ : 0 < ρ)
    (hν : 0 < ν) (hn : ν < n) (hδg : 0 ≤ δ + g) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧ T.f p.1 - (n - ν + (δ + g)) * p.1 - p.2 = 0 ∧
      (T.df p.1 - (δ + g) - ρ) * p.2 - (ρ + ν) * n * p.1 = 0 :=
  proposition_9_10_steady_state T hρ hν hn hδg

/-- Acemoglu, Exercise 9.25, MS p. 380 (impact of faster progress): if `k₁`, `k₂` are detrended
steady states for `g₁ < g₂` (roots of (9.51) with `δ + gᵢ`, with `f'(k₂) > ρ + δ + g₂`), then
`k₂ < k₁`. -/
theorem exercise_9_25_growth_effect (T : BlanchardTechnology) {ρ ν n δ g₁ g₂ k₁ k₂ : ℝ}
    (hρ : 0 < ρ) (hν : 0 < ν) (hn : ν < n) (hg : g₁ < g₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hd₂ : ρ + (δ + g₂) < T.df k₂)
    (h₁ : blanchard_steadyGap T ρ ν n (δ + g₁) k₁ = 0)
    (h₂ : blanchard_steadyGap T ρ ν n (δ + g₂) k₂ = 0) : k₂ < k₁ := by
  by_contra hcon
  push Not at hcon
  have havg : T.f k₂ / k₂ ≤ T.f k₁ / k₁ := (blanchard_avg_strictAnti T).antitoneOn hk₁ hk₂ hcon
  have hdf : T.df k₂ ≤ T.df k₁ := T.df_anti.antitoneOn hk₁ hk₂ hcon
  have hA : 0 < (ρ + ν) * n := mul_pos (by linarith) (by linarith)
  have h3 : (ρ + ν) * n / (T.df k₁ - (δ + g₁) - ρ) < (ρ + ν) * n / (T.df k₂ - (δ + g₂) - ρ) :=
    div_lt_div_of_pos_left hA (by linarith) (by linarith)
  simp only [blanchard_steadyGap] at h₁ h₂
  linarith

/-- Acemoglu, Exercise 9.29, MS p. 380: with per-capita government spending `G`, lump-sum taxes
`T` and debt `b`, (9.47) becomes `c = (ρ + ν)(k + b + ω)` with human wealth net of taxes
`ω̇ = (r + ν)ω − (w − T)`; with `k̇ = f(k) − (n − ν + δ)k − c − G` and the government budget
`ḃ = (r − (n − ν))b + G − T`, consumption follows `ċ = (f'(k) − δ − ρ)c − (ρ + ν)n(k + b)`. -/
theorem exercise_9_29 {ρ ν n δ t G : ℝ} {f f' k b ω c Tx : ℝ → ℝ}
    (h947 : ∀ s, c s = (ρ + ν) * ((k s + b s) + ω s))
    (hk : HasDerivAt k (f (k t) - (n - ν + δ) * k t - c t - G) t)
    (hb : HasDerivAt b ((f' (k t) - δ - (n - ν)) * b t + G - Tx t) t)
    (hω : HasDerivAt ω ((f' (k t) - δ + ν) * ω t - (f (k t) - k t * f' (k t) - Tx t)) t) :
    HasDerivAt c ((f' (k t) - δ - ρ) * c t - (ρ + ν) * n * (k t + b t)) t := by
  convert equation_9_48 (a := fun s => k s + b s) h947 (hk.add hb) hω using 1
  rw [h947 t]
  ring

/-- Acemoglu, Exercise 9.29, MS p. 380 (non-Ricardian): two economies at the same `(k, c)` whose
tax histories left different debt `b₁ ≠ b₂` have different consumption dynamics iff `n ≠ 0`
(`ρ + ν ≠ 0`): with births the timing of taxes matters; with `n = 0` the debt term vanishes
(Ricardian equivalence, as with infinitely lived households). -/
theorem exercise_9_29_nonricardian {ρ ν n δ k c dfk b₁ b₂ : ℝ} (hρν : ρ + ν ≠ 0) :
    (dfk - δ - ρ) * c - (ρ + ν) * n * (k + b₁) ≠ (dfk - δ - ρ) * c - (ρ + ν) * n * (k + b₂) ↔
      n ≠ 0 ∧ b₁ ≠ b₂ := by
  constructor
  · intro h
    refine ⟨fun hn => h (by rw [hn]; ring), fun hb => h (by rw [hb])⟩
  · rintro ⟨hn, hb⟩ h
    have : (ρ + ν) * n * (b₂ - b₁) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact hρν h2
      · exact hn h2
    · exact hb (by linarith)

end Exercises

end Acemoglu.OverlappingGenerations

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Proposition 9.10: global saddle-path convergence (Acemoglu §9.8.2)

Acemoglu, Proposition 9.10 and Figure 9.3, MS pp. 372–373. The aggregate system is
(9.43) `k̇ = f(k) − mk − c` and (9.49) `ċ = (f'(k) − d)c − Ak` with `m = n − ν + δ`,
`d = ρ + δ`, `A = (ρ + ν)n`. There is no planner problem behind it, so the proof is a direct
phase-plane argument.

Method. In the coordinates `(k, p)` with `p = M − c` (`M` a large constant) the system is
*cooperative*: `k̇` increases with `p` and `ṗ` increases with `k` (because `c > 0` and `f'` is
decreasing). Clipping `k` to `[k_l, k_h]` and `p` to `[0, M − c_l]` gives a globally Lipschitz,
bounded cooperative field (`blanchard_field`) that agrees with the true one on the box. The
shooting theorem of EconomicGrowth `RamseyCassKoopmans.ODE.exists_solution_avoiding_quadrants`
then gives an initial consumption whose trajectory never enters the two escape quadrants
(`k < k*, c > c*` and `k > k*, c < c*`). New phase-plane lemmas (`blanchard_saddle_lower_velocity`,
`blanchard_saddle_upper_velocity`) show such a trajectory is strictly monotone in both
coordinates; it stays in the box (so it solves the true system), converges, and its limit is the
unique steady state.

* `blanchard_saddle_below`, `blanchard_saddle_above`: below `k*` the `ċ = 0` locus lies under the
  `k̇ = 0` locus, above `k*` over it.
* `proposition_9_10`: for every `k(0) > 0` there is a solution of (9.43), (9.49) with `k, c > 0`
  converging to `(k*, c*)`, with `k` and `c` strictly increasing if `k(0) < k*` and strictly
  decreasing if `k(0) > k*` (constant if `k(0) = k*`).
* `exercise_9_25_saddle`: the same with labour-augmenting progress (`δ + g` for `δ`).
* `blanchard_sqrt_smooth`, `proposition_9_10_instance`: the hypotheses hold for `f(k) = √k`.

Not proved: uniqueness of the stable arm (that every other initial consumption violates
feasibility or the TVC), see the notes.
-/

namespace Acemoglu.OverlappingGenerations

open Filter Topology Set RamseyCassKoopmans RamseyCassKoopmans.ODE
open scoped NNReal

section SaddlePath

/-- `f'(k) > 0` for `k > 0` (strictly decreasing with limit `0`). -/
theorem blanchard_df_pos (T : BlanchardTechnology) {k : ℝ} (hk : 0 < k) : 0 < T.df k := by
  have h0 : 0 ≤ T.df (k + 1) := by
    refine le_of_tendsto T.df_top ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with y hy
    exact T.df_anti.antitoneOn (by simp only [mem_Ioi]; linarith)
      (by simp only [mem_Ioi]; linarith) hy
  exact h0.trans_lt (T.df_anti hk (by simp only [mem_Ioi]; linarith) (by linarith))

/-- `f` is strictly increasing on `(0, ∞)`. -/
theorem blanchard_f_strictMonoOn (T : BlanchardTechnology) : StrictMonoOn T.f (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0) (blanchard_f_continuousOn T)
  intro k hk
  rw [interior_Ioi] at hk
  rw [(T.hasDerivAt k hk).deriv]
  exact blanchard_df_pos T hk

/-- `F(k) = f(k) − mk` is concave on `(0, ∞)`. -/
theorem blanchard_F_concaveOn (T : BlanchardTechnology) (m : ℝ) :
    ConcaveOn ℝ (Ioi 0) (fun k => T.f k - m * k) := by
  have hd : ∀ k ∈ Ioi (0 : ℝ), HasDerivAt (fun k => T.f k - m * k) (T.df k - m) k := by
    intro k hk
    simpa using (T.hasDerivAt k hk).fun_sub ((hasDerivAt_id' k).const_mul m)
  apply AntitoneOn.concaveOn_of_deriv (convex_Ioi 0)
  · exact fun k hk => (hd k hk).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun k hk => (hd k hk).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro x hx y hy hxy
    rw [(hd x hx).deriv, (hd y hy).deriv]
    linarith [T.df_anti.antitoneOn hx hy hxy]

/-- Below the steady state the `ċ = 0` locus lies under the `k̇ = 0` locus:
`Ak < (f'(k) − d)(f(k) − mk)` for `0 < k < k*`. -/
theorem blanchard_saddle_below (T : BlanchardTechnology) {m d A ks cs : ℝ} (hA : 0 < A)
    (hks : 0 < ks) (hcs : 0 < cs) (hF : T.f ks - m * ks = cs)
    (hN : (T.df ks - d) * cs = A * ks) {k : ℝ} (hk : 0 < k) (hkk : k < ks) :
    A * k < (T.df k - d) * (T.f k - m * k) := by
  have hds : d < T.df ks := by
    by_contra h
    push Not at h
    have : (T.df ks - d) * cs ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hcs.le
    nlinarith
  have hdk : T.df ks < T.df k := T.df_anti hk hks hkk
  have havg : T.f ks / ks < T.f k / k := blanchard_avg_strictAnti T hk hks hkk
  have e1 : (T.f k - m * k) / k = T.f k / k - m := by field_simp
  have e2 : cs / ks = T.f ks / ks - m := by rw [← hF]; field_simp
  have e3 : cs / ks = A / (T.df ks - d) := by
    rw [div_eq_div_iff hks.ne' (by linarith)]; linarith
  have h1 : A / (T.df k - d) < A / (T.df ks - d) :=
    div_lt_div_of_pos_left hA (by linarith) (by linarith)
  have h2 : A / (T.df k - d) < (T.f k - m * k) / k := by rw [e1]; linarith
  rw [div_lt_div_iff₀ (by linarith) hk] at h2
  linarith

/-- Above the steady state, at any `0 < c ≤ f(k) − mk`, consumption falls:
`(f'(k) − d)c < Ak` for `k > k*`. -/
theorem blanchard_saddle_above (T : BlanchardTechnology) {m d A ks cs : ℝ} (hA : 0 < A)
    (hks : 0 < ks) (hF : T.f ks - m * ks = cs)
    (hN : (T.df ks - d) * cs = A * ks) {k c : ℝ} (hkk : ks < k) (hc : 0 < c)
    (hcF : c ≤ T.f k - m * k) : (T.df k - d) * c < A * k := by
  have hk : 0 < k := hks.trans hkk
  by_cases hdk : T.df k ≤ d
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg (show T.df k - d ≤ 0 by linarith) hc.le]
  push Not at hdk
  have hds : T.df k < T.df ks := T.df_anti hks hk hkk
  have havg : T.f k / k < T.f ks / ks := blanchard_avg_strictAnti T hks hk hkk
  have e1 : (T.f k - m * k) / k = T.f k / k - m := by field_simp
  have e2 : cs / ks = T.f ks / ks - m := by rw [← hF]; field_simp
  have e3 : cs / ks = A / (T.df ks - d) := by
    rw [div_eq_div_iff hks.ne' (by linarith)]; linarith
  have h1 : A / (T.df ks - d) < A / (T.df k - d) :=
    div_lt_div_of_pos_left hA (by linarith) (by linarith)
  have h2 : (T.f k - m * k) / k < A / (T.df k - d) := by rw [e1]; linarith
  rw [div_lt_div_iff₀ hk (by linarith)] at h2
  nlinarith

/-- The clipped Blanchard field in the coordinates `(k, p)`, `p = M − c`: capital clipped to
`[k_l, k_h]`, `p` to `[0, p_h]`. -/
noncomputable def blanchard_field (T : BlanchardTechnology) (m d A kl kh ph M : ℝ) :
    ℝ × ℝ → ℝ × ℝ := fun x =>
  (T.f (clip kl kh x.1) - m * clip kl kh x.1 - (M - clip 0 ph x.2),
    (T.df (clip kl kh x.1) - d) * (clip 0 ph x.2 - M) + A * clip kl kh x.1)

/-- The clipped field is cooperative. -/
theorem blanchard_field_cooperative (T : BlanchardTechnology) {m d A kl kh ph M : ℝ}
    (hA : 0 ≤ A) (hkl : 0 < kl) (hklh : kl ≤ kh) (hph0 : 0 ≤ ph) (hph : ph < M) :
    Cooperative (blanchard_field T m d A kl kh ph M) := by
  constructor
  · intro k q₁ q₂ hq
    simp only [blanchard_field]
    linarith [monotone_clip 0 ph hq]
  · intro q k₁ k₂ hk
    simp only [blanchard_field]
    have h1 := monotone_clip kl kh hk
    have hm1 := (clip_mem hklh k₁).1
    have hP : clip 0 ph q - M < 0 := by linarith [(clip_mem hph0 q).2]
    have hdf : T.df (clip kl kh k₂) ≤ T.df (clip kl kh k₁) :=
      T.df_anti.antitoneOn (show (0 : ℝ) < clip kl kh k₁ by linarith)
        (show (0 : ℝ) < clip kl kh k₂ by linarith) h1
    nlinarith [mul_le_mul_of_nonneg_left h1 hA]

/-- The clipped field is bounded and globally Lipschitz (`f'` continuously differentiable). -/
theorem blanchard_field_boundedLip (T : BlanchardTechnology) {m d A kl kh ph M : ℝ}
    (hkl : 0 < kl) (hklh : kl ≤ kh) (hph0 : 0 ≤ ph)
    (hdf : ∀ k, 0 < k → DifferentiableAt ℝ T.df k) (hdfc : ContinuousOn (deriv T.df) (Ioi 0)) :
    BoundedLip (blanchard_field T m d A kl kh ph M) := by
  have hsub : Icc kl kh ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le hkl hx.1
  have hfd : ∀ x ∈ Icc kl kh, DifferentiableAt ℝ T.f x :=
    fun x hx => (T.hasDerivAt x (hsub hx)).differentiableAt
  have hfc : ContinuousOn (deriv T.f) (Icc kl kh) :=
    (T.df_cont.mono hsub).congr fun x hx => (T.hasDerivAt x (hsub hx)).deriv
  have hκ : BoundedLip (fun x : ℝ × ℝ => clip kl kh x.1) :=
    (boundedLip_clip hklh).comp LipschitzWith.prod_fst
  have hπ : BoundedLip (fun x : ℝ × ℝ => clip 0 ph x.2) :=
    (boundedLip_clip hph0).comp LipschitzWith.prod_snd
  have hfκ : BoundedLip (fun x : ℝ × ℝ => T.f (clip kl kh x.1)) :=
    (boundedLip_comp_clip hklh hfd hfc).comp LipschitzWith.prod_fst
  have hdfκ : BoundedLip (fun x : ℝ × ℝ => T.df (clip kl kh x.1)) :=
    (boundedLip_comp_clip hklh (fun x hx => hdf x (hsub hx)) (hdfc.mono hsub)).comp
      LipschitzWith.prod_fst
  have h1 : BoundedLip (fun x : ℝ × ℝ =>
      T.f (clip kl kh x.1) - m * clip kl kh x.1 - (M - clip 0 ph x.2)) :=
    (hfκ.sub ((BoundedLip.const m).mul hκ)).sub ((BoundedLip.const M).sub hπ)
  have h2' : BoundedLip (fun x : ℝ × ℝ =>
      (T.df (clip kl kh x.1) - d) * (clip 0 ph x.2 - M) - (0 - A * clip kl kh x.1)) :=
    ((hdfκ.sub (BoundedLip.const d)).mul (hπ.sub (BoundedLip.const M))).sub
      ((BoundedLip.const 0).sub ((BoundedLip.const A).mul hκ))
  have h2 : BoundedLip (fun x : ℝ × ℝ =>
      (T.df (clip kl kh x.1) - d) * (clip 0 ph x.2 - M) + A * clip kl kh x.1) := by
    convert h2' using 2 with x
    ring
  exact h1.prodMk h2

/-- On the box `[k_l, k_h] × [0, p_h]` the clipped field is the true field in `(k, p)`. -/
theorem blanchard_field_eq (T : BlanchardTechnology) {m d A kl kh ph M : ℝ} {x : ℝ × ℝ}
    (hx1 : x.1 ∈ Icc kl kh) (hx2 : x.2 ∈ Icc 0 ph) :
    blanchard_field T m d A kl kh ph M x =
      (T.f x.1 - m * x.1 - (M - x.2), (T.df x.1 - d) * (x.2 - M) + A * x.1) := by
  simp only [blanchard_field, clip_eq hx1, clip_eq hx2]

/-- The steady state `(k*, M − c*)` is an equilibrium of the clipped field. -/
theorem blanchard_field_steady (T : BlanchardTechnology) {m d A ks cs kl kh ph M : ℝ}
    (hF : T.f ks - m * ks = cs) (hN : (T.df ks - d) * cs = A * ks) (hkls : kl ≤ ks)
    (hksh : ks ≤ kh) (hcsM : cs ≤ M) (hpstar : M - cs ≤ ph) :
    blanchard_field T m d A kl kh ph M (ks, M - cs) = 0 := by
  rw [blanchard_field_eq T (x := (ks, M - cs)) ⟨hkls, hksh⟩ ⟨by simp only; linarith, hpstar⟩]
  simp only [Prod.mk_eq_zero]
  constructor <;> linarith

/-- On the line `k = k*` capital moves left below `p*` and right above it. -/
theorem blanchard_field_axis (T : BlanchardTechnology) {m d A ks cs kl kh ph M : ℝ}
    (hF : T.f ks - m * ks = cs) (hkls : kl ≤ ks) (hksh : ks ≤ kh) (hcsM : cs < M)
    (hpstar : M - cs < ph) (x : ℝ × ℝ) (hx : x.1 = (ks, M - cs).1) :
    (x.2 < (ks, M - cs).2 → (blanchard_field T m d A kl kh ph M x).1 < 0) ∧
      ((ks, M - cs).2 < x.2 → 0 < (blanchard_field T m d A kl kh ph M x).1) := by
  simp only at hx ⊢
  simp only [blanchard_field, hx, clip_eq (show ks ∈ Icc kl kh from ⟨hkls, hksh⟩), hF]
  constructor
  · intro h
    have : clip 0 ph x.2 < M - cs := by
      simp only [clip]
      exact max_lt (by linarith) ((min_le_right _ _).trans_lt h)
    linarith
  · intro h
    have : M - cs < clip 0 ph x.2 := by
      simp only [clip]
      exact lt_max_of_lt_right (lt_min hpstar h)
    linarith

/-- An equilibrium of the clipped field in the box is the steady state. -/
theorem blanchard_field_equilibrium (T : BlanchardTechnology) {m d A ks cs kl kh ph M : ℝ}
    (huniq : ∀ k c, 0 < k → 0 < c → T.f k - m * k - c = 0 → (T.df k - d) * c - A * k = 0 →
      k = ks ∧ c = cs)
    (hkl : 0 < kl) (hph : ph < M) {b : ℝ × ℝ} (hb1 : b.1 ∈ Icc kl kh) (hb2 : b.2 ∈ Icc 0 ph)
    (hb : blanchard_field T m d A kl kh ph M b = 0) : b = (ks, M - cs) := by
  rw [blanchard_field_eq T hb1 hb2, Prod.mk_eq_zero] at hb
  obtain ⟨h1, h2⟩ := huniq b.1 (M - b.2) (lt_of_lt_of_le hkl hb1.1) (by linarith [hb2.2])
    (by linarith [hb.1]) (by linarith [hb.2])
  ext
  · exact h1
  · simp only; linarith

/-- The second component of the clipped field is bounded by `(f'(k_l) + d)M + Ak_h`. -/
theorem blanchard_field_bound_snd (T : BlanchardTechnology) {m d A kl kh ph M : ℝ}
    (hA : 0 ≤ A) (hd : 0 ≤ d) (hkl : 0 < kl) (hklh : kl ≤ kh) (hph0 : 0 ≤ ph) (hph : ph < M)
    (x : ℝ × ℝ) :
    (blanchard_field T m d A kl kh ph M x).2 ≤ (T.df kl + d) * M + A * kh := by
  simp only [blanchard_field]
  have hK := clip_mem hklh x.1
  have hP := clip_mem hph0 x.2
  have hK0 : 0 < clip kl kh x.1 := lt_of_lt_of_le hkl hK.1
  have hdfK := blanchard_df_pos T hK0
  have hdfle : T.df (clip kl kh x.1) ≤ T.df kl := T.df_anti.antitoneOn hkl hK0 hK.1
  have habs : |T.df (clip kl kh x.1) - d| ≤ T.df kl + d := by
    rw [abs_le]; constructor <;> linarith
  have habs2 : |clip 0 ph x.2 - M| ≤ M := by
    rw [abs_le]; constructor <;> linarith [hP.1, hP.2]
  have h1 : (T.df (clip kl kh x.1) - d) * (clip 0 ph x.2 - M) ≤ (T.df kl + d) * M := by
    calc (T.df (clip kl kh x.1) - d) * (clip 0 ph x.2 - M)
        ≤ |(T.df (clip kl kh x.1) - d) * (clip 0 ph x.2 - M)| := le_abs_self _
      _ = |T.df (clip kl kh x.1) - d| * |clip 0 ph x.2 - M| := abs_mul _ _
      _ ≤ (T.df kl + d) * M := mul_le_mul habs habs2 (abs_nonneg _) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hK.2 hA]

/-- The first component is at most `f(k_h) − M + max(0, p)`. -/
theorem blanchard_field_bound_fst (T : BlanchardTechnology) {m d A kl kh ph M : ℝ}
    (hm : 0 ≤ m) (hkl : 0 < kl) (hklh : kl ≤ kh) (x : ℝ × ℝ) :
    (blanchard_field T m d A kl kh ph M x).1 ≤ T.f kh - M + max 0 x.2 := by
  simp only [blanchard_field]
  have hK := clip_mem hklh x.1
  have hK0 : 0 < clip kl kh x.1 := lt_of_lt_of_le hkl hK.1
  have hf : T.f (clip kl kh x.1) ≤ T.f kh :=
    (blanchard_f_strictMonoOn T).monotoneOn hK0 (lt_of_lt_of_le hkl hklh) hK.2
  have hP : clip 0 ph x.2 ≤ max 0 x.2 := max_le_max_left _ (min_le_right _ _)
  nlinarith [mul_nonneg hm hK0.le]

/-- Shooting endpoint on the low-capital side: from `k ≤ k*` with `p ≥ p_h` (consumption at the
floor `c_l = M − p_h`) every solution of the clipped field enters the quadrant `k > k*, c < c*`. -/
theorem blanchard_saddle_enter_upper (T : BlanchardTechnology) {m d A ks cs kl kh ph M ε : ℝ}
    {K : ℝ≥0} (hA : 0 ≤ A) (hkl : 0 < kl) (hkls : kl ≤ ks) (hksh : ks ≤ kh) (hph0 : 0 ≤ ph)
    (hph : ph < M) (hpstar : M - cs < ph) (hε : 0 < ε)
    (hcl1 : ∀ k ∈ Icc kl ks, ε ≤ T.f k - m * k - (M - ph))
    (hcl2 : ∀ k ∈ Icc kl ks, (T.df k - d) * (M - ph) < A * k)
    (hl : LipschitzWith K (blanchard_field T m d A kl kh ph M)) {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ (blanchard_field T m d A kl kh ph M (γ t)) t)
    (h01 : (γ 0).1 ≤ ks) (h02 : ph ≤ (γ 0).2) :
    ∃ t, 0 ≤ t ∧ γ t ∈ upperQuadrant (ks, M - cs) := by
  have hklh : kl ≤ kh := hkls.trans hksh
  have hcoop := blanchard_field_cooperative T (m := m) (d := d) hA hkl hklh hph0 hph
  have key : ∀ x : ℝ × ℝ, x.1 ≤ ks → ph ≤ x.2 →
      ε ≤ (blanchard_field T m d A kl kh ph M x).1 ∧
        0 < (blanchard_field T m d A kl kh ph M x).2 := by
    intro x hx1 hx2
    have hK : clip kl kh x.1 ∈ Icc kl ks :=
      ⟨(clip_mem hklh x.1).1, max_le hkls ((min_le_right _ _).trans hx1)⟩
    have hP : clip 0 ph x.2 = ph := by
      simp only [clip, min_eq_left hx2, max_eq_right hph0]
    simp only [blanchard_field, hP]
    have h2 := hcl2 _ hK
    exact ⟨hcl1 _ hK, by nlinarith⟩
  have hb := key (γ 0) h01 h02
  have hge := solution_ge_subsolution hcoop hl ⟨hb.1.trans' hε.le, hb.2.le⟩ hγ ⟨le_rfl, le_rfl⟩
  by_contra hno
  push Not at hno
  have hk : ∀ t, 0 ≤ t → (γ t).1 ≤ ks := by
    intro t ht
    by_contra h
    push Not at h
    exact hno t ht ⟨h, by simp only; linarith [(hge t ht).2]⟩
  exact not_bounded_above_of_positive_drift (fun t => hasDerivAt_fst (hγ t)) hε
    (fun t ht => (key (γ t) (hk t ht) (h02.trans (hge t ht).2)).1) hk

/-- Shooting endpoint on the high-capital side (quantitative): if `p(0) ≤ 0` (consumption at the
ceiling `M`) and `M` is large, every solution of the clipped field reaches `k < k*, c > c*` by
the time `τ = G/(2B)`, `G = M − f(k_h)`, `B` the bound on `|ṗ|`. -/
theorem blanchard_saddle_enter_lower (T : BlanchardTechnology) {m d A ks cs kl kh ph M : ℝ}
    (hA : 0 ≤ A) (hd : 0 ≤ d) (hm : 0 ≤ m) (hkl : 0 < kl) (hklh : kl ≤ kh) (hph0 : 0 ≤ ph)
    (hph : ph < M) (hG : 0 < M - T.f kh) (hGc : (M - T.f kh) / 2 < M - cs)
    (hB : 0 < (T.df kl + d) * M + A * kh) {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ (blanchard_field T m d A kl kh ph M (γ t)) t)
    (hE : 4 * ((T.df kl + d) * M + A * kh) * ((γ 0).1 - ks) < (M - T.f kh) ^ 2)
    (h02 : (γ 0).2 ≤ 0) :
    ∃ t, 0 ≤ t ∧ γ t ∈ lowerQuadrant (ks, M - cs) := by
  set B := (T.df kl + d) * M + A * kh with hBdef
  set G := M - T.f kh with hGdef
  set τ := G / (2 * B) with hτdef
  have hτ : 0 < τ := div_pos hG (by linarith)
  have hBτ : B * τ = G / 2 := by simp only [hτdef]; field_simp
  have hp : ∀ t ∈ Icc 0 τ, (γ t).2 ≤ G / 2 := by
    intro t ht
    have h := linear_upper_bound_on (fun u => hasDerivAt_snd (hγ u)) ht.1
      (c := B) (fun u _ => blanchard_field_bound_snd T hA hd hkl hklh hph0 hph (γ u))
    have : B * (t - 0) ≤ B * τ := mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by linarith)
    linarith
  have hk := linear_upper_bound_on (fun u => hasDerivAt_fst (hγ u)) hτ.le (c := -(G / 2))
    (fun u hu => by
      have h1 := blanchard_field_bound_fst T (d := d) (A := A) (ph := ph) (M := M) hm hkl hklh
        (γ u)
      have h2 : max 0 (γ u).2 ≤ G / 2 := max_le (by linarith) (hp u hu)
      simp only [hGdef] at h2 ⊢
      linarith)
  refine ⟨τ, hτ.le, ?_, ?_⟩
  · simp only
    have h3 : G / 2 * τ = G ^ 2 / (4 * B) := by simp only [hτdef]; field_simp; ring
    have h4 : (γ 0).1 - ks < G ^ 2 / (4 * B) := by
      rw [lt_div_iff₀ (by linarith)]; linarith
    nlinarith
  · simp only
    linarith [hp τ ⟨hτ.le, le_rfl⟩]

/-- **Lower branch.** A trajectory of the clipped field that avoids both escape quadrants and stays
at `k < k*` has `k̇ > 0` and `ṗ < 0` (`ċ > 0`) at every `t ≥ 0`. A wrong sign of `ṗ` would trap
the future above that point (comparison) where capital grows at a uniform rate; a wrong sign of
`k̇` would trap it below, where `p` falls at a uniform rate. -/
theorem blanchard_saddle_lower_velocity (T : BlanchardTechnology) {m d A ks cs kl kh ph M : ℝ}
    {K : ℝ≥0} (hA : 0 < A) (hks : 0 < ks) (hcs : 0 < cs) (hF : T.f ks - m * ks = cs)
    (hN : (T.df ks - d) * cs = A * ks) (hkl : 0 < kl) (hkls : kl < ks) (hksh : ks ≤ kh)
    (hph0 : 0 ≤ ph) (hph : ph < M) (hpstar : M - cs < ph)
    (hl : LipschitzWith K (blanchard_field T m d A kl kh ph M)) {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ (blanchard_field T m d A kl kh ph M (γ t)) t)
    (hk : ∀ t, 0 ≤ t → (γ t).1 < ks) (havoid : Avoids γ (ks, M - cs)) :
    ∀ t, 0 ≤ t → 0 < (blanchard_field T m d A kl kh ph M (γ t)).1 ∧
      (blanchard_field T m d A kl kh ph M (γ t)).2 < 0 := by
  set v := blanchard_field T m d A kl kh ph M with hvdef
  have hklh : kl ≤ kh := hkls.le.trans hksh
  have hcoop := blanchard_field_cooperative T (m := m) (d := d) hA.le hkl hklh hph0 hph
  have hds : d < T.df ks := by
    by_contra h
    push Not at h
    have : (T.df ks - d) * cs ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hcs.le
    nlinarith
  have hq : ∀ t, 0 ≤ t → M - cs ≤ (γ t).2 := by
    intro t ht
    by_contra h
    exact havoid t ht (Or.inl ⟨hk t ht, lt_of_not_ge h⟩)
  -- the clipped coordinates of a point of the trajectory
  have hKb : ∀ x : ℝ × ℝ, x.1 < ks → 0 < clip kl kh x.1 ∧ clip kl kh x.1 < ks := fun x hx =>
    ⟨lt_of_lt_of_le hkl (clip_mem hklh x.1).1, max_lt hkls ((min_le_right _ _).trans_lt hx)⟩
  have hPb : ∀ x : ℝ × ℝ, M - cs ≤ x.2 → M - cs ≤ clip 0 ph x.2 ∧ clip 0 ph x.2 ≤ ph :=
    fun x hx => ⟨le_max_of_le_right (le_min hpstar.le hx), (clip_mem hph0 x.2).2⟩
  have hv1 : ∀ x : ℝ × ℝ, (v x).1 =
      T.f (clip kl kh x.1) - m * clip kl kh x.1 - (M - clip 0 ph x.2) := fun x => rfl
  have hv2 : ∀ x : ℝ × ℝ, (v x).2 =
      A * clip kl kh x.1 - (T.df (clip kl kh x.1) - d) * (M - clip 0 ph x.2) :=
    fun x => by simp only [hvdef, blanchard_field]; ring
  -- step 1: `ṗ < 0`
  have hstep1 : ∀ t, 0 ≤ t → (v (γ t)).2 < 0 := by
    intro t ht
    by_contra h
    push Not at h
    set b := γ t with hbdef
    obtain ⟨hK0, hKs⟩ := hKb b (hk t ht)
    obtain ⟨hP1, hP2⟩ := hPb b (hq t ht)
    set Kb := clip kl kh b.1
    set cb := M - clip 0 ph b.2
    have hcb0 : 0 < cb := by simp only [cb]; linarith
    have hdK : T.df ks < T.df Kb := T.df_anti hK0 hks hKs
    have h2 : (T.df Kb - d) * cb ≤ A * Kb := by rw [hv2] at h; linarith
    have hcbs : cb < cs := by
      by_contra hc
      push Not at hc
      have : (T.df Kb - d) * cs ≤ (T.df Kb - d) * cb := mul_le_mul_of_nonneg_left hc (by linarith)
      have : (T.df ks - d) * cs < (T.df Kb - d) * cs := mul_lt_mul_of_pos_right (by linarith) hcs
      nlinarith
    have hbelow := blanchard_saddle_below T hA hks hcs hF hN hK0 hKs
    have hcbF : cb < T.f Kb - m * Kb := by
      by_contra hc
      push Not at hc
      have := mul_le_mul_of_nonneg_left hc (show 0 ≤ T.df Kb - d by linarith)
      linarith
    have h1 : 0 ≤ (v b).1 := by rw [hv1]; simp only [cb] at hcbF; linarith
    have hs := trajectory_shift hγ t
    have hge := solution_ge_subsolution hcoop hl (a := b) ⟨h1, h⟩ hs
      (by simp only [zero_add]; exact ⟨le_rfl, le_rfl⟩)
    set ε := min (T.f Kb - m * Kb) cs - cb with hεdef
    have hε : 0 < ε := by simp only [hεdef]; exact sub_pos.mpr (lt_min hcbF hcbs)
    refine not_bounded_above_of_positive_drift (fun s => hasDerivAt_fst (hs s)) hε ?_
      (fun s hs0 => (hk (s + t) (by linarith)).le)
    intro s hs0
    set x := γ (s + t)
    have hxk := hk (s + t) (by linarith)
    have hK : clip kl kh x.1 ∈ Icc Kb ks :=
      ⟨monotone_clip kl kh (hge s hs0).1, (hKb x hxk).2.le⟩
    have hP : clip 0 ph b.2 ≤ clip 0 ph x.2 := monotone_clip 0 ph (hge s hs0).2
    have hmin := (blanchard_F_concaveOn T m).min_le_of_mem_Icc (show Kb ∈ Ioi 0 from hK0)
      (show ks ∈ Ioi 0 from hks) hK
    simp only [hF] at hmin
    change ε ≤ (v x).1
    rw [hv1]
    simp only [hεdef, cb] at hmin ⊢
    linarith
  -- step 2: `k̇ > 0`
  intro t ht
  refine ⟨?_, hstep1 t ht⟩
  by_contra h
  push Not at h
  set b := γ t with hbdef
  obtain ⟨hK0, hKs⟩ := hKb b (hk t ht)
  obtain ⟨hP1, hP2⟩ := hPb b (hq t ht)
  set Kb := clip kl kh b.1
  set cb := M - clip 0 ph b.2
  have hcb0 : 0 < cb := by simp only [cb]; linarith
  have hdK : T.df ks < T.df Kb := T.df_anti hK0 hks hKs
  have hs := trajectory_shift hγ t
  have hle := solution_le_supersolution hcoop hl (a := b) ⟨h, (hstep1 t ht).le⟩ hs
    (by simp only [zero_add]; exact ⟨le_rfl, le_rfl⟩)
  have hε : 0 < -(v b).2 := by linarith [hstep1 t ht]
  refine not_bounded_below_of_negative_drift (fun s => hasDerivAt_snd (hs s)) hε ?_
    (fun s hs0 => hq (s + t) (by linarith))
  intro s hs0
  set x := γ (s + t)
  have hK1 : clip kl kh x.1 ≤ Kb := monotone_clip kl kh (hle s hs0).1
  have hK0' : 0 < clip kl kh x.1 := lt_of_lt_of_le hkl (clip_mem hklh x.1).1
  have hP : clip 0 ph x.2 ≤ clip 0 ph b.2 := monotone_clip 0 ph (hle s hs0).2
  have hdf : T.df Kb ≤ T.df (clip kl kh x.1) := T.df_anti.antitoneOn hK0' hK0 hK1
  have hprod : (T.df Kb - d) * cb ≤ (T.df (clip kl kh x.1) - d) * (M - clip 0 ph x.2) :=
    mul_le_mul (by linarith) (by simp only [cb]; linarith) hcb0.le (by linarith)
  change (v x).2 ≤ -(-(v b).2)
  rw [neg_neg, hv2, hv2]
  nlinarith [mul_le_mul_of_nonneg_left hK1 hA.le]

/-- **Upper branch.** A trajectory of the clipped field that avoids both escape quadrants, starts
at `k(0) ≤ k_h` and stays at `k > k*` has `k̇ < 0` and `ṗ > 0` (`ċ < 0`) at every `t ≥ 0`. Here
`M` is large: `f(k_h) − M ≤ −1`. -/
theorem blanchard_saddle_upper_velocity (T : BlanchardTechnology) {m d A ks cs kl kh ph M : ℝ}
    {K : ℝ≥0} (hA : 0 < A) (hm : 0 ≤ m) (hks : 0 < ks) (hcs : 0 < cs)
    (hF : T.f ks - m * ks = cs) (hN : (T.df ks - d) * cs = A * ks) (hkl : 0 < kl)
    (hkls : kl ≤ ks) (hksh : ks < kh) (hph0 : 0 ≤ ph) (hph : ph < M) (hcsM : cs < M)
    (hpstar : M - cs < ph) (hM1 : T.f kh - M ≤ -1)
    (hl : LipschitzWith K (blanchard_field T m d A kl kh ph M)) {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ (blanchard_field T m d A kl kh ph M (γ t)) t)
    (hk : ∀ t, 0 ≤ t → ks < (γ t).1) (h0 : (γ 0).1 ≤ kh) (havoid : Avoids γ (ks, M - cs)) :
    ∀ t, 0 ≤ t → (blanchard_field T m d A kl kh ph M (γ t)).1 < 0 ∧
      0 < (blanchard_field T m d A kl kh ph M (γ t)).2 := by
  set v := blanchard_field T m d A kl kh ph M with hvdef
  have hklh : kl ≤ kh := hkls.trans hksh.le
  have hcoop := blanchard_field_cooperative T (m := m) (d := d) hA.le hkl hklh hph0 hph
  have hq : ∀ t, 0 ≤ t → (γ t).2 ≤ M - cs := by
    intro t ht
    by_contra h
    exact havoid t ht (Or.inr ⟨hk t ht, lt_of_not_ge h⟩)
  have hKb : ∀ x : ℝ × ℝ, ks < x.1 → ks < clip kl kh x.1 := fun x hx =>
    lt_max_of_lt_right (lt_min hksh hx)
  have hPb : ∀ x : ℝ × ℝ, x.2 ≤ M - cs → clip 0 ph x.2 ≤ M - cs := fun x hx =>
    max_le (by linarith) ((min_le_right _ _).trans hx)
  have hv1 : ∀ x : ℝ × ℝ, (v x).1 =
      T.f (clip kl kh x.1) - m * clip kl kh x.1 - (M - clip 0 ph x.2) := fun x => rfl
  have hv2 : ∀ x : ℝ × ℝ, (v x).2 =
      A * clip kl kh x.1 - (T.df (clip kl kh x.1) - d) * (M - clip 0 ph x.2) :=
    fun x => by simp only [hvdef, blanchard_field]; ring
  -- step 1: `k̇ < 0`
  have hstep1 : ∀ t, 0 ≤ t → (v (γ t)).1 < 0 := by
    intro t ht
    by_contra h
    push Not at h
    set b := γ t with hbdef
    have hKs := hKb b (hk t ht)
    have hP1 := hPb b (hq t ht)
    set Kb := clip kl kh b.1
    set cb := M - clip 0 ph b.2
    have hcb0 : 0 < cb := by simp only [cb]; linarith
    have hK0 : 0 < Kb := hks.trans hKs
    have hcF : cb ≤ T.f Kb - m * Kb := by rw [hv1] at h; simp only [cb]; linarith
    have habove := blanchard_saddle_above T hA hks hF hN hKs hcb0 hcF
    have h2 : 0 < (v b).2 := by rw [hv2]; simp only [cb] at habove; linarith
    have hs := trajectory_shift hγ t
    have hge := solution_ge_subsolution hcoop hl (a := b) ⟨h, h2.le⟩ hs
      (by simp only [zero_add]; exact ⟨le_rfl, le_rfl⟩)
    set ε := A * Kb - max 0 (T.df Kb - d) * cb with hεdef
    have hε : 0 < ε := by
      simp only [hεdef]
      rcases le_total (T.df Kb - d) 0 with hd0 | hd0
      · rw [max_eq_left hd0, zero_mul, sub_zero]; exact mul_pos hA hK0
      · rw [max_eq_right hd0]; linarith
    refine not_bounded_above_of_positive_drift (fun s => hasDerivAt_snd (hs s)) hε ?_
      (fun s hs0 => hq (s + t) (by linarith))
    intro s hs0
    set x := γ (s + t)
    have hK1 : Kb ≤ clip kl kh x.1 := monotone_clip kl kh (hge s hs0).1
    have hK0' : 0 < clip kl kh x.1 := lt_of_lt_of_le hK0 hK1
    have hP : clip 0 ph b.2 ≤ clip 0 ph x.2 := monotone_clip 0 ph (hge s hs0).2
    have hcx0 : 0 < M - clip 0 ph x.2 := by linarith [(clip_mem hph0 x.2).2]
    have hdf : T.df (clip kl kh x.1) ≤ T.df Kb := T.df_anti.antitoneOn hK0 hK0' hK1
    have hprod : (T.df (clip kl kh x.1) - d) * (M - clip 0 ph x.2) ≤ max 0 (T.df Kb - d) * cb := by
      calc (T.df (clip kl kh x.1) - d) * (M - clip 0 ph x.2)
          ≤ max 0 (T.df (clip kl kh x.1) - d) * (M - clip 0 ph x.2) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hcx0.le
        _ ≤ max 0 (T.df Kb - d) * (M - clip 0 ph x.2) :=
            mul_le_mul_of_nonneg_right (max_le_max_left _ (by linarith)) hcx0.le
        _ ≤ max 0 (T.df Kb - d) * cb :=
            mul_le_mul_of_nonneg_left (by simp only [cb]; linarith) (le_max_left _ _)
    change ε ≤ (v x).2
    rw [hv2]
    nlinarith [mul_le_mul_of_nonneg_left hK1 hA.le]
  -- capital is strictly decreasing, hence below `k_h`
  have hanti : StrictAntiOn (fun t => (γ t).1) (Ici 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici 0)
      (HasDerivAt.continuousOn (fun t _ => hasDerivAt_fst (hγ t)))
    intro t ht
    rw [(hasDerivAt_fst (hγ t)).deriv]
    exact hstep1 t (interior_subset ht)
  have hkh : ∀ t, 0 ≤ t → (γ t).1 ≤ kh := fun t ht =>
    (hanti.antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht).trans h0
  -- step 2: `ṗ > 0`
  intro t ht
  refine ⟨hstep1 t ht, ?_⟩
  by_contra h
  push Not at h
  set b := γ t with hbdef
  have hP1 := hPb b (hq t ht)
  have hbbox : b.1 ∈ Icc kl kh := ⟨hkls.trans (hk t ht).le, hkh t ht⟩
  set cb := M - clip 0 ph b.2
  have hcb0 : 0 < cb := by simp only [cb]; linarith
  have hb0 : 0 < b.1 := hks.trans (hk t ht)
  have h2 : A * b.1 ≤ (T.df b.1 - d) * cb := by
    rw [hv2, clip_eq hbbox] at h; simp only [cb]; linarith
  have hs := trajectory_shift hγ t
  have hle := solution_le_supersolution hcoop hl (a := b) ⟨(hstep1 t ht).le, h⟩ hs
    (by simp only [zero_add]; exact ⟨le_rfl, le_rfl⟩)
  set K₁ := (γ (1 + t)).1 with hK₁def
  have hK₁b : K₁ < b.1 := hanti (mem_Ici.mpr ht) (mem_Ici.mpr (by linarith)) (by linarith)
  have hK₁0 : 0 < K₁ := hks.trans (hk (1 + t) (by linarith))
  have hdf1 : T.df b.1 < T.df K₁ := T.df_anti hK₁0 hb0 hK₁b
  set η := (T.df K₁ - d) * cb - A * K₁ with hηdef
  have hη : 0 < η := by
    simp only [hηdef]
    nlinarith [mul_lt_mul_of_pos_right hdf1 hcb0]
  -- after time `1`, `p` falls at rate at least `η`
  have hdrift : ∀ s, 1 ≤ s → (v (γ (s + t))).2 ≤ -η := by
    intro s hs1
    set x := γ (s + t)
    have hx1 : x.1 ≤ K₁ :=
      hanti.antitoneOn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) (by linarith)
    have hxbox : x.1 ∈ Icc kl kh :=
      ⟨hkls.trans (hk (s + t) (by linarith)).le, hkh (s + t) (by linarith)⟩
    have hx0 : 0 < x.1 := hks.trans (hk (s + t) (by linarith))
    have hP : clip 0 ph x.2 ≤ clip 0 ph b.2 := monotone_clip 0 ph (hle s (by linarith)).2
    have hdf : T.df K₁ ≤ T.df x.1 := T.df_anti.antitoneOn hx0 hK₁0 hx1
    have hprod : (T.df K₁ - d) * cb ≤ (T.df x.1 - d) * (M - clip 0 ph x.2) :=
      mul_le_mul (by linarith) (by simp only [cb]; linarith) hcb0.le
        (by nlinarith [mul_lt_mul_of_pos_right hdf1 hcb0])
    rw [hv2, clip_eq hxbox]
    simp only [hηdef]
    nlinarith [mul_le_mul_of_nonneg_left hx1 hA.le]
  set s₀ := 1 + max 0 (γ (1 + t)).2 / η with hs₀def
  have hs₀ : 1 ≤ s₀ := by
    simp only [hs₀def]; linarith [div_nonneg (le_max_left 0 (γ (1 + t)).2) hη.le]
  have hp0 : ∀ s, s₀ ≤ s → (γ (s + t)).2 ≤ 0 := by
    intro s hss
    have hlin := linear_upper_bound (f := fun u => (γ (u + t)).2)
      (fun u => hasDerivAt_snd (hs u)) (show (1 : ℝ) ≤ s by linarith) (c := -η)
      (fun u hu => hdrift u hu)
    have hmul : max 0 (γ (1 + t)).2 ≤ η * (s - 1) := by
      have : max 0 (γ (1 + t)).2 / η ≤ s - 1 := by simp only [hs₀def] at hss; linarith
      rwa [div_le_iff₀ hη, mul_comm] at this
    linarith [le_max_right 0 (γ (1 + t)).2]
  have hs' := trajectory_shift hγ (s₀ + t)
  refine not_bounded_below_of_negative_drift (fun u => hasDerivAt_fst (hs' u)) one_pos ?_
    (fun u hu => (hk (u + (s₀ + t)) (by linarith)).le)
  intro u hu
  have hx2 : (γ (u + (s₀ + t))).2 ≤ 0 := by
    have := hp0 (u + s₀) (by linarith)
    rwa [add_assoc] at this
  have hb := blanchard_field_bound_fst T (d := d) (A := A) (ph := ph) (M := M) hm hkl hklh
    (γ (u + (s₀ + t)))
  rw [max_eq_left hx2] at hb
  linarith

/-- Acemoglu, **Proposition 9.10**, MS pp. 372–373 (dynamics). Let `(k*, c*)` be the steady state
(`proposition_9_10_steady_state`) and let `f'` be continuously differentiable. For every
`k(0) > 0` there are paths `k, c` with `k, c > 0` satisfying (9.43)
`k̇ = f(k) − (n − ν + δ)k − c` and (9.49) `ċ = (f'(k) − δ − ρ)c − (ρ + ν)nk` for `t ≥ 0`,
converging to `(k*, c*)`; if `k(0) < k*` both `k` and `c` are strictly increasing, if
`k(0) > k*` both are strictly decreasing. -/
theorem proposition_9_10 (T : BlanchardTechnology)
    (hdf : ∀ k, 0 < k → DifferentiableAt ℝ T.df k) (hdfc : ContinuousOn (deriv T.df) (Ioi 0))
    {ρ ν n δ : ℝ} (hρ : 0 < ρ) (hν : 0 < ν) (hn : ν < n) (hδ : 0 ≤ δ) {ks cs : ℝ}
    (hks : 0 < ks) (hcs : 0 < cs) (h943s : T.f ks - (n - ν + δ) * ks - cs = 0)
    (h949s : (T.df ks - δ - ρ) * cs - (ρ + ν) * n * ks = 0) {k₀ : ℝ} (hk₀ : 0 < k₀) :
    ∃ k c : ℝ → ℝ, k 0 = k₀ ∧ (∀ t, 0 ≤ t → 0 < k t ∧ 0 < c t) ∧
      (∀ t, 0 ≤ t → HasDerivAt k (T.f (k t) - (n - ν + δ) * k t - c t) t) ∧
      (∀ t, 0 ≤ t → HasDerivAt c ((T.df (k t) - δ - ρ) * c t - (ρ + ν) * n * k t) t) ∧
      Tendsto k atTop (𝓝 ks) ∧ Tendsto c atTop (𝓝 cs) ∧
      (k₀ < ks → StrictMonoOn k (Ici 0) ∧ StrictMonoOn c (Ici 0)) ∧
      (ks < k₀ → StrictAntiOn k (Ici 0) ∧ StrictAntiOn c (Ici 0)) := by
  set m := n - ν + δ with hmdef
  set d := δ + ρ with hddef
  set A := (ρ + ν) * n with hAdef
  have hm : 0 ≤ m := by simp only [hmdef]; linarith
  have hd : 0 ≤ d := by simp only [hddef]; linarith
  have hA : 0 < A := mul_pos (by linarith) (by linarith)
  have hF : T.f ks - m * ks = cs := by linarith
  have hN : (T.df ks - d) * cs = A * ks := by simp only [hddef, hAdef]; linarith
  have huniq : ∀ k c, 0 < k → 0 < c → T.f k - m * k - c = 0 →
      (T.df k - d) * c - A * k = 0 → k = ks ∧ c = cs := by
    intro k c hk hc h1 h2
    obtain ⟨p, _, hp⟩ := proposition_9_10_steady_state T hρ hν hn hδ
    have e1 := hp (k, c) ⟨hk, hc, h1, by simp only [hddef, hAdef] at h2; simp only; linarith⟩
    have e2 := hp (ks, cs) ⟨hks, hcs, h943s, h949s⟩
    rw [← e2] at e1
    exact ⟨congrArg Prod.fst e1, congrArg Prod.snd e1⟩
  have hds : d < T.df ks := by
    by_contra h
    push Not at h
    have : (T.df ks - d) * cs ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hcs.le
    nlinarith
  -- the true field in `(k, c)` from the clipped field on the box
  have htrue : ∀ {kl kh ph M : ℝ} {γ : ℝ → ℝ × ℝ},
      (∀ t, HasDerivAt γ (blanchard_field T m d A kl kh ph M (γ t)) t) →
      (∀ t, 0 ≤ t → (γ t).1 ∈ Icc kl kh ∧ (γ t).2 ∈ Icc 0 ph) →
      (∀ t, 0 ≤ t → HasDerivAt (fun s => (γ s).1)
        (T.f (γ t).1 - (n - ν + δ) * (γ t).1 - (M - (γ t).2)) t) ∧
      (∀ t, 0 ≤ t → HasDerivAt (fun s => M - (γ s).2)
        ((T.df (γ t).1 - δ - ρ) * (M - (γ t).2) - (ρ + ν) * n * (γ t).1) t) := by
    intro kl kh ph M γ hγ hbox
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · have h := hasDerivAt_fst (hγ t)
      rw [blanchard_field_eq T (hbox t ht).1 (hbox t ht).2] at h
      exact h
    · have h := (hasDerivAt_snd (hγ t)).const_sub M
      rw [blanchard_field_eq T (hbox t ht).1 (hbox t ht).2] at h
      convert h using 1
      simp only [hddef, hAdef]
      ring
  rcases lt_trichotomy k₀ ks with hlt | heq | hgt
  · ------------------------------------------------------------ lower branch, `k₀ < k*`
    have hFk₀ : 0 < T.f k₀ - m * k₀ := by
      have hb := blanchard_saddle_below T hA hks hcs hF hN hk₀ hlt
      have : d < T.df k₀ := (hds.trans (T.df_anti hk₀ hks hlt))
      by_contra h
      push Not at h
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ T.df k₀ - d by linarith) h]
    set Fmin := min (T.f k₀ - m * k₀) cs with hFmin
    have hFmin0 : 0 < Fmin := lt_min hFk₀ hcs
    set D := T.df k₀ + d with hDdef
    have hD : 0 < D := by simp only [hDdef]; linarith [blanchard_df_pos T hk₀]
    set cl := min Fmin (A * k₀ / (D + 1)) / 2 with hcldef
    have hAkl : 0 < A * k₀ / (D + 1) := div_pos (mul_pos hA hk₀) (by linarith)
    have hcl0 : 0 < cl := by simp only [hcldef]; exact half_pos (lt_min hFmin0 hAkl)
    have hclF : cl ≤ Fmin / 2 := by
      simp only [hcldef]; linarith [min_le_left Fmin (A * k₀ / (D + 1))]
    have hclA : cl ≤ A * k₀ / (D + 1) / 2 := by
      simp only [hcldef]; linarith [min_le_right Fmin (A * k₀ / (D + 1))]
    have hclcs : cl < cs := by linarith [min_le_right (T.f k₀ - m * k₀) cs]
    set M := cs + 1 with hMdef
    set ph := M - cl with hphdef
    have hph0 : 0 ≤ ph := by simp only [hphdef, hMdef]; linarith
    have hph : ph < M := by simp only [hphdef]; linarith
    have hpstar : M - cs < ph := by simp only [hphdef]; linarith
    have hcsM : cs < M := by simp only [hMdef]; linarith
    set v := blanchard_field T m d A k₀ ks ph M with hvdef
    obtain ⟨K, L, hl, hbound⟩ :=
      blanchard_field_boundedLip T (m := m) (d := d) (A := A) (M := M) hk₀ hlt.le hph0 hdf hdfc
    have hcoop := blanchard_field_cooperative T (m := m) (d := d) hA.le hk₀ hlt.le hph0 hph
    have hsteady := blanchard_field_steady T (A := A) (ph := ph) hF hN hlt.le le_rfl hcsM.le
      hpstar.le
    -- shooting
    have hleft : ∀ γ : ℝ → ℝ × ℝ, γ 0 = (fun q => (k₀, q)) (M - cs) →
        (∀ t, HasDerivAt γ (v (γ t)) t) → ∃ t, 0 ≤ t ∧ γ t ∈ lowerQuadrant (ks, M - cs) := by
      intro γ h0 hγ
      have hv : (v (γ 0)).2 < 0 := by
        rw [h0, hvdef, blanchard_field_eq T (x := (k₀, M - cs)) ⟨le_rfl, hlt.le⟩
          ⟨by simp only; linarith, hpstar.le⟩]
        have e : (T.df k₀ - d) * (M - cs - M) + A * k₀ = A * k₀ - (T.df k₀ - d) * cs := by ring
        change (T.df k₀ - d) * (M - cs - M) + A * k₀ < 0
        rw [e]
        have h1 := mul_lt_mul_of_pos_right (T.df_anti hk₀ hks hlt) hcs
        have h2 : A * k₀ < A * ks := mul_lt_mul_of_pos_left hlt hA
        linarith
      obtain ⟨t, ht, hmem⟩ := enters_lower_at_boundary (a := (ks, M - cs)) (hγ 0)
        (by rw [h0]; exact hlt) (by rw [h0]) hv
      exact ⟨t, ht.le, hmem⟩
    have hright : ∀ γ : ℝ → ℝ × ℝ, γ 0 = (fun q => (k₀, q)) ph →
        (∀ t, HasDerivAt γ (v (γ t)) t) → ∃ t, 0 ≤ t ∧ γ t ∈ upperQuadrant (ks, M - cs) := by
      intro γ h0 hγ
      refine blanchard_saddle_enter_upper T (ε := Fmin / 2) hA.le hk₀ hlt.le le_rfl hph0 hph
        hpstar (half_pos hFmin0) ?_ ?_ hl hγ (by rw [h0]; exact hlt.le) (by rw [h0])
      · intro k hk
        have hmin := (blanchard_F_concaveOn T m).min_le_of_mem_Icc (show k₀ ∈ Ioi 0 from hk₀)
          (show ks ∈ Ioi 0 from hks) hk
        simp only [hF] at hmin
        linarith
      · intro k hk
        have hk0 : 0 < k := lt_of_lt_of_le hk₀ hk.1
        have hdfk : T.df k ≤ T.df k₀ := T.df_anti.antitoneOn hk₀ hk0 hk.1
        have hdfk0 := blanchard_df_pos T hk0
        have hMp : M - ph = cl := by linarith
        rw [hMp]
        have h1 : (T.df k - d) * cl ≤ D * cl := mul_le_mul_of_nonneg_right (by linarith) hcl0.le
        have h2 : D * cl ≤ D * (A * k₀ / (D + 1) / 2) := mul_le_mul_of_nonneg_left hclA hD.le
        have h3 : D * (A * k₀ / (D + 1) / 2) < A * k₀ := by
          rw [show D * (A * k₀ / (D + 1) / 2) = A * k₀ * (D / (2 * (D + 1))) by field_simp]
          apply mul_lt_of_lt_one_right (mul_pos hA hk₀)
          rw [div_lt_one (by linarith)]; linarith
        nlinarith [mul_le_mul_of_nonneg_left hk.1 hA.le]
    obtain ⟨q, hq, γ, h0, hγ, havoid⟩ := exists_solution_avoiding_quadrants hcoop hl hbound
      hsteady (fun q => (k₀, q)) (continuous_const.prodMk continuous_id) hpstar.le hleft hright
    have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
    have hne : γ 0 ≠ (ks, M - cs) := by
      intro h; have := congrArg Prod.fst h; rw [h0] at this; simp only at this; linarith
    have hkne := avoids_first_ne hl hsteady
      (blanchard_field_axis T hF hlt.le le_rfl hcsM hpstar) hγ hne havoid
    have hk : ∀ t, 0 ≤ t → (γ t).1 < ks :=
      first_stays_below hγc (by rw [h0]; exact hlt) hkne
    have hqs : ∀ t, 0 ≤ t → M - cs ≤ (γ t).2 := by
      intro t ht
      by_contra h
      exact havoid t ht (Or.inl ⟨hk t ht, lt_of_not_ge h⟩)
    have hvel := blanchard_saddle_lower_velocity T hA hks hcs hF hN hk₀ hlt le_rfl hph0 hph
      hpstar hl hγ hk havoid
    obtain ⟨hmono, hanti⟩ := lower_branch_monotone hγ hvel
    have hbox : ∀ t, 0 ≤ t → (γ t).1 ∈ Icc k₀ ks ∧ (γ t).2 ∈ Icc 0 ph := by
      intro t ht
      have h1 := hmono.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
      have h2 := hanti.antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
      rw [h0] at h1 h2
      exact ⟨⟨h1, (hk t ht).le⟩, ⟨by linarith [hqs t ht], h2.trans hq.2⟩⟩
    obtain ⟨b, hlim, hvb, hb1, hb2⟩ := lower_branch_limit (a := (ks, M - cs)) hl.continuous hγ
      (fun t ht => (hk t ht).le) hqs hmono.monotoneOn hanti.antitoneOn
    have hbeq : b = (ks, M - cs) := by
      rw [h0] at hb1 hb2
      exact blanchard_field_equilibrium T huniq hk₀ hph ⟨hb1.1, hb1.2⟩
        ⟨by linarith [hb2.1], hb2.2.trans hq.2⟩ hvb
    rw [hbeq] at hlim
    obtain ⟨hdk, hdc⟩ := htrue hγ hbox
    refine ⟨fun s => (γ s).1, fun s => M - (γ s).2, by change (γ 0).1 = k₀; rw [h0],
      fun t ht => ⟨?_, ?_⟩, hdk,
      hdc, ?_, ?_, fun _ => ⟨hmono, ?_⟩, fun h => absurd h (not_lt.mpr hlt.le)⟩
    · exact lt_of_lt_of_le hk₀ (hbox t ht).1.1
    · simp only; linarith [(hbox t ht).2.2]
    · exact (continuous_fst.tendsto _).comp hlim
    · have := ((continuous_snd.tendsto _).comp hlim).const_sub M
      simpa using this
    · intro x hx y hy hxy
      simp only
      linarith [hanti hx hy hxy]
  · ------------------------------------------------------------ at the steady state
    refine ⟨fun _ => ks, fun _ => cs, heq.symm, fun _ _ => ⟨hks, hcs⟩, fun t _ => ?_,
      fun t _ => ?_, tendsto_const_nhds, tendsto_const_nhds, fun h => absurd heq h.ne,
      fun h => absurd heq.symm h.ne⟩
    · convert hasDerivAt_const t ks using 1
    · convert hasDerivAt_const t cs using 1
  · ------------------------------------------------------------ upper branch, `k₀ > k*`
    set D := T.df ks + d with hDdef
    have hD : 0 < D := by simp only [hDdef]; linarith [blanchard_df_pos T hks]
    have hfkh : 0 < T.f k₀ := by
      have := T.df_lt_avg k₀ hk₀
      have h2 := blanchard_df_pos T hk₀
      have : 0 < T.f k₀ / k₀ := h2.trans this
      exact (div_pos_iff_of_pos_right hk₀).mp this
    set E := k₀ - ks with hEdef
    have hE0 : 0 < E := by simp only [hEdef]; linarith
    set C₀ := D * T.f k₀ + A * k₀ with hC₀
    have hC₀0 : 0 < C₀ := by
      simp only [hC₀]; exact add_pos (mul_pos hD hfkh) (mul_pos hA hk₀)
    set G := 1 + 2 * cs + 4 * E * D + 4 * E * C₀ with hGdef
    have hED := mul_pos hE0 hD
    have hEC := mul_pos hE0 hC₀0
    have hG1 : 1 ≤ G := by simp only [hGdef]; linarith
    set M := T.f k₀ + G with hMdef
    set ph := M - cs / 2 with hphdef
    have hcsM : cs < M := by simp only [hMdef, hGdef]; linarith
    have hph0 : 0 ≤ ph := by simp only [hphdef]; linarith
    have hph : ph < M := by simp only [hphdef]; linarith
    have hpstar : M - cs < ph := by simp only [hphdef]; linarith
    set v := blanchard_field T m d A ks k₀ ph M with hvdef
    obtain ⟨K, L, hl, hbound⟩ :=
      blanchard_field_boundedLip T (m := m) (d := d) (A := A) (M := M) hks hgt.le hph0 hdf hdfc
    have hcoop := blanchard_field_cooperative T (m := m) (d := d) hA.le hks hgt.le hph0 hph
    have hsteady := blanchard_field_steady T (A := A) (ph := ph) hF hN le_rfl hgt.le hcsM.le
      hpstar.le
    have hleft : ∀ γ : ℝ → ℝ × ℝ, γ 0 = (fun q => (k₀, q)) 0 →
        (∀ t, HasDerivAt γ (v (γ t)) t) → ∃ t, 0 ≤ t ∧ γ t ∈ lowerQuadrant (ks, M - cs) := by
      intro γ h0 hγ
      have hGM : M - T.f k₀ = G := by simp only [hMdef]; ring
      refine blanchard_saddle_enter_lower T hA.le hd hm hks hgt.le hph0 hph (by linarith)
        (by rw [hGM]; simp only [hMdef]; linarith)
        (by have := mul_pos hD (show 0 < M by linarith); have := mul_pos hA hk₀; linarith) hγ ?_
        (by rw [h0])
      rw [hGM, h0]
      simp only
      have hB : (T.df ks + d) * M + A * k₀ = D * G + C₀ := by
        simp only [hDdef, hMdef, hC₀]; ring
      rw [hB]
      have h1 : 4 * E * D + 1 + 4 * E * C₀ ≤ G := by simp only [hGdef]; linarith
      have h2 : G * (4 * E * D + 1 + 4 * E * C₀) ≤ G * G :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      have h3 : 1 + 4 * E * C₀ ≤ G * (1 + 4 * E * C₀) := le_mul_of_one_le_left (by linarith) hG1
      have e1 : 4 * (D * G + C₀) * E = G * (4 * E * D) + 4 * E * C₀ := by ring
      have e2 : G * (4 * E * D + 1 + 4 * E * C₀) = G * (4 * E * D) + G * (1 + 4 * E * C₀) := by
        ring
      rw [sq, e1]
      linarith
    have hright : ∀ γ : ℝ → ℝ × ℝ, γ 0 = (fun q => (k₀, q)) (M - cs) →
        (∀ t, HasDerivAt γ (v (γ t)) t) → ∃ t, 0 ≤ t ∧ γ t ∈ upperQuadrant (ks, M - cs) := by
      intro γ h0 hγ
      have hv : 0 < (v (γ 0)).2 := by
        rw [h0, hvdef, blanchard_field_eq T (x := (k₀, M - cs)) ⟨hgt.le, le_rfl⟩
          ⟨by simp only; linarith, hpstar.le⟩]
        have e : (T.df k₀ - d) * (M - cs - M) + A * k₀ = A * k₀ - (T.df k₀ - d) * cs := by ring
        change 0 < (T.df k₀ - d) * (M - cs - M) + A * k₀
        rw [e]
        have h1 := mul_lt_mul_of_pos_right (T.df_anti hks hk₀ hgt) hcs
        have h2 : A * ks < A * k₀ := mul_lt_mul_of_pos_left hgt hA
        linarith
      obtain ⟨t, ht, hmem⟩ := enters_upper_at_boundary (a := (ks, M - cs)) (hγ 0)
        (by rw [h0]; exact hgt) (by rw [h0]) hv
      exact ⟨t, ht.le, hmem⟩
    obtain ⟨q, hq, γ, h0, hγ, havoid⟩ := exists_solution_avoiding_quadrants hcoop hl hbound
      hsteady (fun q => (k₀, q)) (continuous_const.prodMk continuous_id) (by linarith) hleft
      hright
    have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
    have hne : γ 0 ≠ (ks, M - cs) := by
      intro h; have := congrArg Prod.fst h; rw [h0] at this; simp only at this; linarith
    have hkne := avoids_first_ne hl hsteady
      (blanchard_field_axis T hF le_rfl hgt.le hcsM hpstar) hγ hne havoid
    have hk : ∀ t, 0 ≤ t → ks < (γ t).1 :=
      first_stays_above hγc (by rw [h0]; exact hgt) hkne
    have hqs : ∀ t, 0 ≤ t → (γ t).2 ≤ M - cs := by
      intro t ht
      by_contra h
      exact havoid t ht (Or.inr ⟨hk t ht, lt_of_not_ge h⟩)
    have hM1 : T.f k₀ - M ≤ -1 := by simp only [hMdef]; linarith
    have hvel := blanchard_saddle_upper_velocity T hA hm hks hcs hF hN hks le_rfl hgt hph0 hph
      hcsM hpstar hM1 hl hγ hk (by rw [h0]) havoid
    obtain ⟨hanti, hmono⟩ := upper_branch_monotone hγ hvel
    have hbox : ∀ t, 0 ≤ t → (γ t).1 ∈ Icc ks k₀ ∧ (γ t).2 ∈ Icc 0 ph := by
      intro t ht
      have h1 := hanti.antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
      have h2 := hmono.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
      rw [h0] at h1 h2
      exact ⟨⟨(hk t ht).le, h1⟩, ⟨hq.1.trans h2, (hqs t ht).trans hpstar.le⟩⟩
    obtain ⟨b, hlim, hvb, hb1, hb2⟩ := upper_branch_limit (a := (ks, M - cs)) hl.continuous hγ
      (fun t ht => (hk t ht).le) hqs hanti.antitoneOn hmono.monotoneOn
    have hbeq : b = (ks, M - cs) := by
      rw [h0] at hb1 hb2
      exact blanchard_field_equilibrium T huniq hks hph ⟨hb1.1, hb1.2⟩
        ⟨hq.1.trans hb2.1, hb2.2.trans hpstar.le⟩ hvb
    rw [hbeq] at hlim
    obtain ⟨hdk, hdc⟩ := htrue hγ hbox
    refine ⟨fun s => (γ s).1, fun s => M - (γ s).2, by change (γ 0).1 = k₀; rw [h0],
      fun t ht => ⟨?_, ?_⟩, hdk,
      hdc, ?_, ?_, fun h => absurd h (not_lt.mpr hgt.le), fun _ => ⟨hanti, ?_⟩⟩
    · exact hks.trans (hk t ht)
    · simp only; linarith [hqs t ht]
    · exact (continuous_fst.tendsto _).comp hlim
    · have := ((continuous_snd.tendsto _).comp hlim).const_sub M
      simpa using this
    · intro x hx y hy hxy
      simp only
      linarith [hmono hx hy hxy]

/-- Acemoglu, Exercise 9.25, MS p. 380 (global saddle-path stability with labour-augmenting
progress at rate `g`): per effective worker the system is (9.43), (9.49) with `δ + g` in place
of `δ` (`exercise_9_25_euler`), so `proposition_9_10` applies whenever `δ + g ≥ 0`. -/
theorem exercise_9_25_saddle (T : BlanchardTechnology)
    (hdf : ∀ k, 0 < k → DifferentiableAt ℝ T.df k) (hdfc : ContinuousOn (deriv T.df) (Ioi 0))
    {ρ ν n δ g : ℝ} (hρ : 0 < ρ) (hν : 0 < ν) (hn : ν < n) (hδg : 0 ≤ δ + g) {ks cs : ℝ}
    (hks : 0 < ks) (hcs : 0 < cs) (h943s : T.f ks - (n - ν + (δ + g)) * ks - cs = 0)
    (h949s : (T.df ks - (δ + g) - ρ) * cs - (ρ + ν) * n * ks = 0) {k₀ : ℝ} (hk₀ : 0 < k₀) :
    ∃ k c : ℝ → ℝ, k 0 = k₀ ∧ (∀ t, 0 ≤ t → 0 < k t ∧ 0 < c t) ∧
      (∀ t, 0 ≤ t → HasDerivAt k (T.f (k t) - (n - ν + (δ + g)) * k t - c t) t) ∧
      (∀ t, 0 ≤ t → HasDerivAt c ((T.df (k t) - (δ + g) - ρ) * c t - (ρ + ν) * n * k t) t) ∧
      Tendsto k atTop (𝓝 ks) ∧ Tendsto c atTop (𝓝 cs) ∧
      (k₀ < ks → StrictMonoOn k (Ici 0) ∧ StrictMonoOn c (Ici 0)) ∧
      (ks < k₀ → StrictAntiOn k (Ici 0) ∧ StrictAntiOn c (Ici 0)) :=
  proposition_9_10 T hdf hdfc hρ hν hn hδg hks hcs h943s h949s hk₀

/-- The square-root technology has a continuously differentiable `f'` (hypotheses of
`proposition_9_10`). -/
theorem blanchard_sqrt_smooth :
    (∀ k, 0 < k → DifferentiableAt ℝ blanchard_sqrtTechnology.df k) ∧
      ContinuousOn (deriv blanchard_sqrtTechnology.df) (Ioi 0) := by
  have hd : ∀ k, 0 < k → HasDerivAt blanchard_sqrtTechnology.df
      (-(2 * (1 / (2 * Real.sqrt k))) / (2 * Real.sqrt k) ^ 2) k := by
    intro k hk
    have hs : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
    have h := ((Real.hasDerivAt_sqrt hk.ne').const_mul 2).inv (by positivity)
    have e : blanchard_sqrtTechnology.df = fun y => (2 * Real.sqrt y)⁻¹ := by
      funext y; simp [blanchard_sqrtTechnology]
    rw [e]
    exact h
  refine ⟨fun k hk => (hd k hk).differentiableAt, ?_⟩
  have hc : ContinuousOn (fun k : ℝ => -(2 * (1 / (2 * Real.sqrt k))) / (2 * Real.sqrt k) ^ 2)
      (Ioi 0) := by
    have hs : ContinuousOn (fun k : ℝ => 2 * Real.sqrt k) (Ioi 0) :=
      (continuous_const.mul Real.continuous_sqrt).continuousOn
    have hne : ∀ k ∈ Ioi (0 : ℝ), 2 * Real.sqrt k ≠ 0 :=
      fun k hk => (mul_pos two_pos (Real.sqrt_pos.mpr hk)).ne'
    exact ((continuousOn_const.mul (continuousOn_const.div hs hne)).neg).div (hs.pow 2)
      fun k hk => pow_ne_zero 2 (hne k hk)
  exact hc.congr fun k hk => (hd k hk).deriv

/-- Non-vacuity of `proposition_9_10`: in the square-root economy (`ρ = ν = 1/100`, `n = 1/20`,
`δ = 1/10`, steady state `(625/36, 125/72)`) every `k(0) > 0` has a convergent monotone path. -/
theorem proposition_9_10_instance {k₀ : ℝ} (hk₀ : 0 < k₀) :
    ∃ k c : ℝ → ℝ, k 0 = k₀ ∧ (∀ t, 0 ≤ t → 0 < k t ∧ 0 < c t) ∧
      (∀ t, 0 ≤ t → HasDerivAt k (blanchard_sqrtTechnology.f (k t) -
        (1 / 20 - 1 / 100 + 1 / 10) * k t - c t) t) ∧
      (∀ t, 0 ≤ t → HasDerivAt c ((blanchard_sqrtTechnology.df (k t) - 1 / 10 - 1 / 100) * c t -
        (1 / 100 + 1 / 100) * (1 / 20) * k t) t) ∧
      Tendsto k atTop (𝓝 (625 / 36)) ∧ Tendsto c atTop (𝓝 (125 / 72)) ∧
      (k₀ < 625 / 36 → StrictMonoOn k (Ici 0) ∧ StrictMonoOn c (Ici 0)) ∧
      (625 / 36 < k₀ → StrictAntiOn k (Ici 0) ∧ StrictAntiOn c (Ici 0)) := by
  obtain ⟨h1, h2, _, _⟩ := blanchard_sqrt_steady_state
  exact proposition_9_10 blanchard_sqrtTechnology blanchard_sqrt_smooth.1 blanchard_sqrt_smooth.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 hk₀

end SaddlePath

end Acemoglu.OverlappingGenerations

set_option linter.style.longLine false
#print axioms Acemoglu.OverlappingGenerations.shellUtility
#print axioms Acemoglu.OverlappingGenerations.shellEndow
#print axioms Acemoglu.OverlappingGenerations.shellInBudget
#print axioms Acemoglu.OverlappingGenerations.shellIncome
#print axioms Acemoglu.OverlappingGenerations.IsShellEquilibriumU
#print axioms Acemoglu.OverlappingGenerations.IsShellEquilibrium
#print axioms Acemoglu.OverlappingGenerations.shellFeasible
#print axioms Acemoglu.OverlappingGenerations.shellParetoDominates
#print axioms Acemoglu.OverlappingGenerations.shellParetoOptimal
#print axioms Acemoglu.OverlappingGenerations.shell_income_endow
#print axioms Acemoglu.OverlappingGenerations.shell_budget_pair
#print axioms Acemoglu.OverlappingGenerations.shell_endow_hasSum
#print axioms Acemoglu.OverlappingGenerations.shell_prices_not_summable
#print axioms Acemoglu.OverlappingGenerations.shell_noTrade_optimal
#print axioms Acemoglu.OverlappingGenerations.shell_endow_inBudget
#print axioms Acemoglu.OverlappingGenerations.proposition_9_1
#print axioms Acemoglu.OverlappingGenerations.shellTilde
#print axioms Acemoglu.OverlappingGenerations.shellTilde_endow
#print axioms Acemoglu.OverlappingGenerations.shellTilde_utility
#print axioms Acemoglu.OverlappingGenerations.shellEndow_utility
#print axioms Acemoglu.OverlappingGenerations.shellTilde_hasSum
#print axioms Acemoglu.OverlappingGenerations.shellEndow_feasible
#print axioms Acemoglu.OverlappingGenerations.shellTilde_feasible
#print axioms Acemoglu.OverlappingGenerations.proposition_9_2
#print axioms Acemoglu.OverlappingGenerations.shell_feasible_le_one
#print axioms Acemoglu.OverlappingGenerations.shell_feasible_pair
#print axioms Acemoglu.OverlappingGenerations.shellTilde_paretoOptimal
#print axioms Acemoglu.OverlappingGenerations.shellTilde_income
#print axioms Acemoglu.OverlappingGenerations.proposition_9_3
#print axioms Acemoglu.OverlappingGenerations.shell_optimal_no_waste
#print axioms Acemoglu.OverlappingGenerations.shell_equilibrium_noTrade
#print axioms Acemoglu.OverlappingGenerations.exercise_9_1
#print axioms Acemoglu.OverlappingGenerations.exercise_9_1_prices
#print axioms Acemoglu.OverlappingGenerations.exercise_9_1_price_not_unique
#print axioms Acemoglu.OverlappingGenerations.exercise_9_1_hint_printed_false
#print axioms Acemoglu.OverlappingGenerations.diamondPop
#print axioms Acemoglu.OverlappingGenerations.equation_9_2
#print axioms Acemoglu.OverlappingGenerations.equation_9_3
#print axioms Acemoglu.OverlappingGenerations.equation_9_4
#print axioms Acemoglu.OverlappingGenerations.equation_9_5_binding
#print axioms Acemoglu.OverlappingGenerations.equation_9_5
#print axioms Acemoglu.OverlappingGenerations.equation_9_5_sufficient
#print axioms Acemoglu.OverlappingGenerations.equation_9_6
#print axioms Acemoglu.OverlappingGenerations.definition_9_1_equilibrium
#print axioms Acemoglu.OverlappingGenerations.IsDiamondPath
#print axioms Acemoglu.OverlappingGenerations.diamond_path_iff_miao
#print axioms Acemoglu.OverlappingGenerations.equation_9_8
#print axioms Acemoglu.OverlappingGenerations.equation_9_9
#print axioms Acemoglu.OverlappingGenerations.diamondPsi
#print axioms Acemoglu.OverlappingGenerations.diamondSaving
#print axioms Acemoglu.OverlappingGenerations.diamondPsi_gt_one
#print axioms Acemoglu.OverlappingGenerations.diamondPsi_pos
#print axioms Acemoglu.OverlappingGenerations.diamondSaving_eq_miao
#print axioms Acemoglu.OverlappingGenerations.diamondSaving_eq_saveShare
#print axioms Acemoglu.OverlappingGenerations.equation_9_11
#print axioms Acemoglu.OverlappingGenerations.equation_9_11_unique
#print axioms Acemoglu.OverlappingGenerations.equation_9_12
#print axioms Acemoglu.OverlappingGenerations.equation_9_10_euler
#print axioms Acemoglu.OverlappingGenerations.equation_9_12_sw
#print axioms Acemoglu.OverlappingGenerations.equation_9_12_sr
#print axioms Acemoglu.OverlappingGenerations.equation_9_12_sr_sign
#print axioms Acemoglu.OverlappingGenerations.equation_9_12_mono
#print axioms Acemoglu.OverlappingGenerations.diamondPowSum
#print axioms Acemoglu.OverlappingGenerations.diamond_powSum_strictMonoOn
#print axioms Acemoglu.OverlappingGenerations.diamond_powSum_continuous
#print axioms Acemoglu.OverlappingGenerations.diamond_powSum_zero
#print axioms Acemoglu.OverlappingGenerations.diamond_powSum_pos
#print axioms Acemoglu.OverlappingGenerations.diamond_powSum_existsUnique
#print axioms Acemoglu.OverlappingGenerations.diamondD
#print axioms Acemoglu.OverlappingGenerations.diamondD_pos
#print axioms Acemoglu.OverlappingGenerations.diamond_rpow_mpk
#print axioms Acemoglu.OverlappingGenerations.diamond_phi_eq
#print axioms Acemoglu.OverlappingGenerations.diamond_h_eq
#print axioms Acemoglu.OverlappingGenerations.diamond_phi_eq_mul
#print axioms Acemoglu.OverlappingGenerations.diamond_q1_pos
#print axioms Acemoglu.OverlappingGenerations.diamond_q2_pos
#print axioms Acemoglu.OverlappingGenerations.equation_9_14
#print axioms Acemoglu.OverlappingGenerations.IsDiamondCRRAPath
#print axioms Acemoglu.OverlappingGenerations.equation_9_17
#print axioms Acemoglu.OverlappingGenerations.diamond_law_iff
#print axioms Acemoglu.OverlappingGenerations.equation_9_15
#print axioms Acemoglu.OverlappingGenerations.equation_9_15_unique
#print axioms Acemoglu.OverlappingGenerations.equation_9_16
#print axioms Acemoglu.OverlappingGenerations.diamond_R_iff
#print axioms Acemoglu.OverlappingGenerations.equation_9_16_unique
#print axioms Acemoglu.OverlappingGenerations.equation_9_17_map
#print axioms Acemoglu.OverlappingGenerations.equation_9_17_path
#print axioms Acemoglu.OverlappingGenerations.diamond_step
#print axioms Acemoglu.OverlappingGenerations.diamond_limit_steady
#print axioms Acemoglu.OverlappingGenerations.proposition_9_4_monotone
#print axioms Acemoglu.OverlappingGenerations.proposition_9_4_all_theta
#print axioms Acemoglu.OverlappingGenerations.proposition_9_4
#print axioms Acemoglu.OverlappingGenerations.exercise_9_5
#print axioms Acemoglu.OverlappingGenerations.equation_9_19
#print axioms Acemoglu.OverlappingGenerations.equation_9_19_crra
#print axioms Acemoglu.OverlappingGenerations.diamond_canonical_law
#print axioms Acemoglu.OverlappingGenerations.equation_9_20
#print axioms Acemoglu.OverlappingGenerations.diamond_canonical_isSolowPath
#print axioms Acemoglu.OverlappingGenerations.proposition_9_5
#print axioms Acemoglu.OverlappingGenerations.diamond_canonical_path_exists
#print axioms Acemoglu.OverlappingGenerations.definition_9_1_nonvacuous
#print axioms Acemoglu.OverlappingGenerations.exercise_9_6_equilibrium
#print axioms Acemoglu.OverlappingGenerations.diamondEx96Const
#print axioms Acemoglu.OverlappingGenerations.exercise_9_6_law
#print axioms Acemoglu.OverlappingGenerations.diamondEx96K
#print axioms Acemoglu.OverlappingGenerations.exercise_9_6_nonvacuous
#print axioms Acemoglu.OverlappingGenerations.exercise_9_6_stable
#print axioms Acemoglu.OverlappingGenerations.exercise_9_6_bgp
#print axioms Acemoglu.OverlappingGenerations.exercise_9_6_g
#print axioms Acemoglu.OverlappingGenerations.exercise_9_6_beta
#print axioms Acemoglu.OverlappingGenerations.shellBetaUtility
#print axioms Acemoglu.OverlappingGenerations.exercise_9_2_noTrade
#print axioms Acemoglu.OverlappingGenerations.shellPair
#print axioms Acemoglu.OverlappingGenerations.shellPair_self
#print axioms Acemoglu.OverlappingGenerations.shellPair_succ
#print axioms Acemoglu.OverlappingGenerations.shellPair_inBudget
#print axioms Acemoglu.OverlappingGenerations.exercise_9_2_prices
#print axioms Acemoglu.OverlappingGenerations.exercise_9_2_linear
#print axioms Acemoglu.OverlappingGenerations.exercise_9_2_linear_example
#print axioms Acemoglu.OverlappingGenerations.exercise_9_2_sqrt_no_equilibrium
#print axioms Acemoglu.OverlappingGenerations.exercise_9_3_rate
#print axioms Acemoglu.OverlappingGenerations.IsDiamondPathDep
#print axioms Acemoglu.OverlappingGenerations.exercise_9_3
#print axioms Acemoglu.OverlappingGenerations.exercise_9_3_log
#print axioms Acemoglu.OverlappingGenerations.exercise_9_3_crra_unique
#print axioms Acemoglu.OverlappingGenerations.exercise_9_4_wage
#print axioms Acemoglu.OverlappingGenerations.exercise_9_4_rate
#print axioms Acemoglu.OverlappingGenerations.exercise_9_4_crra
#print axioms Acemoglu.OverlappingGenerations.diamondEx97f
#print axioms Acemoglu.OverlappingGenerations.diamondEx97fp
#print axioms Acemoglu.OverlappingGenerations.diamond_ex97f_hasDerivAt
#print axioms Acemoglu.OverlappingGenerations.diamond_ex97_wage
#print axioms Acemoglu.OverlappingGenerations.exercise_9_7_technology
#print axioms Acemoglu.OverlappingGenerations.exercise_9_7
#print axioms Acemoglu.OverlappingGenerations.overaccum_resource_per_capita
#print axioms Acemoglu.OverlappingGenerations.OveraccumFeasible
#print axioms Acemoglu.OverlappingGenerations.overaccumWelfare
#print axioms Acemoglu.OverlappingGenerations.OveraccumPlannerOptimal
#print axioms Acemoglu.OverlappingGenerations.overaccumPertK
#print axioms Acemoglu.OverlappingGenerations.overaccumPertC1
#print axioms Acemoglu.OverlappingGenerations.overaccumPertC2
#print axioms Acemoglu.OverlappingGenerations.overaccumPhi
#print axioms Acemoglu.OverlappingGenerations.overaccum_intertemporal_feasible
#print axioms Acemoglu.OverlappingGenerations.overaccum_intertemporal_welfare
#print axioms Acemoglu.OverlappingGenerations.overaccumShiftC1
#print axioms Acemoglu.OverlappingGenerations.overaccumShiftC2
#print axioms Acemoglu.OverlappingGenerations.overaccumPsi
#print axioms Acemoglu.OverlappingGenerations.overaccum_intergenerational_feasible
#print axioms Acemoglu.OverlappingGenerations.overaccum_intergenerational_welfare
#print axioms Acemoglu.OverlappingGenerations.overaccum_planner_euler
#print axioms Acemoglu.OverlappingGenerations.overaccum_planner_intergenerational
#print axioms Acemoglu.OverlappingGenerations.overaccum_planner_steady_state
#print axioms Acemoglu.OverlappingGenerations.overaccum_planner_optimum_steady
#print axioms Acemoglu.OverlappingGenerations.overaccum_planner_steady_exists
#print axioms Acemoglu.OverlappingGenerations.overaccum_planner_steady_unique
#print axioms Acemoglu.OverlappingGenerations.overaccum_steady_consumption_hasDerivAt
#print axioms Acemoglu.OverlappingGenerations.overaccum_steady_consumption
#print axioms Acemoglu.OverlappingGenerations.overaccum_inefficient_iff
#print axioms Acemoglu.OverlappingGenerations.overaccumDeltaC
#print axioms Acemoglu.OverlappingGenerations.overaccum_delta_c_pos
#print axioms Acemoglu.OverlappingGenerations.proposition_9_6
#print axioms Acemoglu.OverlappingGenerations.overaccum_delta_c_ge_printed
#print axioms Acemoglu.OverlappingGenerations.proposition_9_6_delta_c_printed_false
#print axioms Acemoglu.OverlappingGenerations.proposition_9_6_golden_rule
#print axioms Acemoglu.OverlappingGenerations.exercise_9_8_2
#print axioms Acemoglu.OverlappingGenerations.SocsecFundedFeasible
#print axioms Acemoglu.OverlappingGenerations.SocsecFundedOptimal
#print axioms Acemoglu.OverlappingGenerations.SocsecFundedOptimalNonneg
#print axioms Acemoglu.OverlappingGenerations.SocsecFundedEqm
#print axioms Acemoglu.OverlappingGenerations.SocsecFundedEqmNonneg
#print axioms Acemoglu.OverlappingGenerations.socsec_funded_feasible_iff
#print axioms Acemoglu.OverlappingGenerations.socsec_funded_optimal_iff
#print axioms Acemoglu.OverlappingGenerations.proposition_9_7_2
#print axioms Acemoglu.OverlappingGenerations.proposition_9_7_2_allocations
#print axioms Acemoglu.OverlappingGenerations.socsec_optimal_of_nonneg_pos
#print axioms Acemoglu.OverlappingGenerations.socsec_nonneg_of_optimal
#print axioms Acemoglu.OverlappingGenerations.proposition_9_7_1
#print axioms Acemoglu.OverlappingGenerations.exercise_9_10
#print axioms Acemoglu.OverlappingGenerations.socsec_nonneg_max_optimal
#print axioms Acemoglu.OverlappingGenerations.socsec_funded_path_eq
#print axioms Acemoglu.OverlappingGenerations.exercise_9_11
#print axioms Acemoglu.OverlappingGenerations.SocsecUnfundedFeasible
#print axioms Acemoglu.OverlappingGenerations.SocsecUnfundedOptimal
#print axioms Acemoglu.OverlappingGenerations.SocsecUnfundedEqm
#print axioms Acemoglu.OverlappingGenerations.socsec_unfunded_optimal_of_euler
#print axioms Acemoglu.OverlappingGenerations.socsec_unfunded_binding
#print axioms Acemoglu.OverlappingGenerations.socsec_euler_split
#print axioms Acemoglu.OverlappingGenerations.proposition_9_8
#print axioms Acemoglu.OverlappingGenerations.exercise_9_13
#print axioms Acemoglu.OverlappingGenerations.exercise_9_8_4
#print axioms Acemoglu.OverlappingGenerations.exercise_9_14
#print axioms Acemoglu.OverlappingGenerations.AltruismOptimal
#print axioms Acemoglu.OverlappingGenerations.altruism_log_le
#print axioms Acemoglu.OverlappingGenerations.altruism_value_le
#print axioms Acemoglu.OverlappingGenerations.altruism_optimal_iff
#print axioms Acemoglu.OverlappingGenerations.equation_9_27
#print axioms Acemoglu.OverlappingGenerations.AltruismCDOptimal
#print axioms Acemoglu.OverlappingGenerations.exercise_9_16_optimal
#print axioms Acemoglu.OverlappingGenerations.AltruismEqm
#print axioms Acemoglu.OverlappingGenerations.AltruismRule
#print axioms Acemoglu.OverlappingGenerations.altruism_rule_of_eqm
#print axioms Acemoglu.OverlappingGenerations.equation_9_28
#print axioms Acemoglu.OverlappingGenerations.altruismPath
#print axioms Acemoglu.OverlappingGenerations.altruism_path_rule
#print axioms Acemoglu.OverlappingGenerations.altruism_rule_unique
#print axioms Acemoglu.OverlappingGenerations.altruism_rule_pos
#print axioms Acemoglu.OverlappingGenerations.proposition_9_9_exists_unique
#print axioms Acemoglu.OverlappingGenerations.altruism_next_eq
#print axioms Acemoglu.OverlappingGenerations.altruism_params
#print axioms Acemoglu.OverlappingGenerations.equation_9_29
#print axioms Acemoglu.OverlappingGenerations.proposition_9_9_aggregate
#print axioms Acemoglu.OverlappingGenerations.proposition_9_9_R_lt
#print axioms Acemoglu.OverlappingGenerations.equation_9_30
#print axioms Acemoglu.OverlappingGenerations.altruism_linear_tendsto
#print axioms Acemoglu.OverlappingGenerations.proposition_9_9_bequest
#print axioms Acemoglu.OverlappingGenerations.proposition_9_9
#print axioms Acemoglu.OverlappingGenerations.exercise_9_16
#print axioms Acemoglu.OverlappingGenerations.exercise_9_18_gap
#print axioms Acemoglu.OverlappingGenerations.exercise_9_18
#print axioms Acemoglu.OverlappingGenerations.exercise_9_20_general
#print axioms Acemoglu.OverlappingGenerations.exercise_9_20
#print axioms Acemoglu.OverlappingGenerations.youthDiscrete_life_probabilities
#print axioms Acemoglu.OverlappingGenerations.equation_9_31
#print axioms Acemoglu.OverlappingGenerations.exercise_9_15
#print axioms Acemoglu.OverlappingGenerations.equation_9_33
#print axioms Acemoglu.OverlappingGenerations.equation_9_35
#print axioms Acemoglu.OverlappingGenerations.youthDiscrete_euler_factor
#print axioms Acemoglu.OverlappingGenerations.youthDiscrete_factor_approx
#print axioms Acemoglu.OverlappingGenerations.YouthDiscreteBudget
#print axioms Acemoglu.OverlappingGenerations.youthDiscreteObjective
#print axioms Acemoglu.OverlappingGenerations.YouthDiscreteOptimal
#print axioms Acemoglu.OverlappingGenerations.youthDiscreteVarA
#print axioms Acemoglu.OverlappingGenerations.youthDiscreteVarC
#print axioms Acemoglu.OverlappingGenerations.youthDiscrete_variation_budget
#print axioms Acemoglu.OverlappingGenerations.youthDiscrete_variation_objective
#print axioms Acemoglu.OverlappingGenerations.equation_9_36
#print axioms Acemoglu.OverlappingGenerations.equation_9_36_printed_iff
#print axioms Acemoglu.OverlappingGenerations.equation_9_37
#print axioms Acemoglu.OverlappingGenerations.equation_9_34
#print axioms Acemoglu.OverlappingGenerations.exercise_9_21
#print axioms Acemoglu.OverlappingGenerations.youthDiscrete_cohorts_sum
#print axioms Acemoglu.OverlappingGenerations.workBothWage
#print axioms Acemoglu.OverlappingGenerations.workBothRent
#print axioms Acemoglu.OverlappingGenerations.workBothB
#print axioms Acemoglu.OverlappingGenerations.WorkBothFeasible
#print axioms Acemoglu.OverlappingGenerations.WorkBothOptimal
#print axioms Acemoglu.OverlappingGenerations.workBoth_optimal_iff
#print axioms Acemoglu.OverlappingGenerations.workBoth_capital_per_worker
#print axioms Acemoglu.OverlappingGenerations.WorkBothEqm
#print axioms Acemoglu.OverlappingGenerations.WorkBothSteady
#print axioms Acemoglu.OverlappingGenerations.workBoth_wage_div_rent
#print axioms Acemoglu.OverlappingGenerations.workBoth_law_iff
#print axioms Acemoglu.OverlappingGenerations.workBoth_law
#print axioms Acemoglu.OverlappingGenerations.workBoth_resource
#print axioms Acemoglu.OverlappingGenerations.workBoth_exists
#print axioms Acemoglu.OverlappingGenerations.workBoth_unique
#print axioms Acemoglu.OverlappingGenerations.workBoth_dynamics
#print axioms Acemoglu.OverlappingGenerations.workBoth_steady_iff
#print axioms Acemoglu.OverlappingGenerations.workBoth_steady
#print axioms Acemoglu.OverlappingGenerations.exercise_9_9_overaccumulation_iff
#print axioms Acemoglu.OverlappingGenerations.workBoth_no_overaccumulation
#print axioms Acemoglu.OverlappingGenerations.exercise_9_9_overaccumulation_example
#print axioms Acemoglu.OverlappingGenerations.exercise_9_9_no_overaccumulation_example
#print axioms Acemoglu.OverlappingGenerations.capTaxOutput
#print axioms Acemoglu.OverlappingGenerations.capTaxWage
#print axioms Acemoglu.OverlappingGenerations.capTaxRent
#print axioms Acemoglu.OverlappingGenerations.CapTaxRamseyEqm
#print axioms Acemoglu.OverlappingGenerations.capTax_steady_iff
#print axioms Acemoglu.OverlappingGenerations.capTax_ramsey_exists
#print axioms Acemoglu.OverlappingGenerations.capTax_ramsey_steady
#print axioms Acemoglu.OverlappingGenerations.capTax_ramsey_output_anti
#print axioms Acemoglu.OverlappingGenerations.capTax_ramsey_path_anti
#print axioms Acemoglu.OverlappingGenerations.CapTaxOLGFeasible
#print axioms Acemoglu.OverlappingGenerations.CapTaxOLGOptimal
#print axioms Acemoglu.OverlappingGenerations.capTax_olg_optimal_iff
#print axioms Acemoglu.OverlappingGenerations.CapTaxOLGEqm
#print axioms Acemoglu.OverlappingGenerations.capTax_olg_law
#print axioms Acemoglu.OverlappingGenerations.capTax_olg_exists
#print axioms Acemoglu.OverlappingGenerations.capTax_olg_independent
#print axioms Acemoglu.OverlappingGenerations.capTax_olg_steady
#print axioms Acemoglu.OverlappingGenerations.exercise_9_31
#print axioms Acemoglu.OverlappingGenerations.cohort_population
#print axioms Acemoglu.OverlappingGenerations.cohort_size
#print axioms Acemoglu.OverlappingGenerations.cohort_size_printed
#print axioms Acemoglu.OverlappingGenerations.cohort_survival
#print axioms Acemoglu.OverlappingGenerations.equation_9_39
#print axioms Acemoglu.OverlappingGenerations.equation_9_39_unique
#print axioms Acemoglu.OverlappingGenerations.exercise_9_23_2
#print axioms Acemoglu.OverlappingGenerations.cohort_expected_life
#print axioms Acemoglu.OverlappingGenerations.exercise_9_23_1
#print axioms Acemoglu.OverlappingGenerations.exercise_9_23_1_printed_false
#print axioms Acemoglu.OverlappingGenerations.exercise_9_23_3
#print axioms Acemoglu.OverlappingGenerations.cohort_size_eq
#print axioms Acemoglu.OverlappingGenerations.cohort_size_integrableOn
#print axioms Acemoglu.OverlappingGenerations.equation_9_40
#print axioms Acemoglu.OverlappingGenerations.equation_9_40_printed_integral
#print axioms Acemoglu.OverlappingGenerations.equation_9_40_printed_false
#print axioms Acemoglu.OverlappingGenerations.cohort_integral_exp_mul
#print axioms Acemoglu.OverlappingGenerations.cohort_population_from_newborns
#print axioms Acemoglu.OverlappingGenerations.exercise_9_23_4
#print axioms Acemoglu.OverlappingGenerations.exercise_9_23_4_stationary
#print axioms Acemoglu.OverlappingGenerations.exercise_9_23_4_newborn
#print axioms Acemoglu.OverlappingGenerations.blanchard_discount
#print axioms Acemoglu.OverlappingGenerations.blanchard_humanWealth
#print axioms Acemoglu.OverlappingGenerations.equation_9_38
#print axioms Acemoglu.OverlappingGenerations.equation_9_41
#print axioms Acemoglu.OverlappingGenerations.equation_9_44
#print axioms Acemoglu.OverlappingGenerations.blanchard_hasDerivAt_cumulative
#print axioms Acemoglu.OverlappingGenerations.blanchard_discounted_consumption
#print axioms Acemoglu.OverlappingGenerations.blanchard_tendsto_integral_exp
#print axioms Acemoglu.OverlappingGenerations.exercise_9_24
#print axioms Acemoglu.OverlappingGenerations.equation_9_46
#print axioms Acemoglu.OverlappingGenerations.equation_9_46_all
#print axioms Acemoglu.OverlappingGenerations.blanchard_humanWealth_hasDerivAt
#print axioms Acemoglu.OverlappingGenerations.blanchard_household_optimal
#print axioms Acemoglu.OverlappingGenerations.equation_9_45_printed_false
#print axioms Acemoglu.OverlappingGenerations.blanchard_humanWealth_printed_not_integrable
#print axioms Acemoglu.OverlappingGenerations.equation_9_47
#print axioms Acemoglu.OverlappingGenerations.blanchard_aggregate_assets_hasDerivAt
#print axioms Acemoglu.OverlappingGenerations.blanchard_aggregate_assets_instance
#print axioms Acemoglu.OverlappingGenerations.blanchard_asset_law
#print axioms Acemoglu.OverlappingGenerations.blanchard_asset_law_eq_9_43
#print axioms Acemoglu.OverlappingGenerations.equation_9_48
#print axioms Acemoglu.OverlappingGenerations.equation_9_49
#print axioms Acemoglu.OverlappingGenerations.BlanchardTechnology
#print axioms Acemoglu.OverlappingGenerations.BlanchardTechnology.mk
#print axioms Acemoglu.OverlappingGenerations.BlanchardTechnology.f
#print axioms Acemoglu.OverlappingGenerations.BlanchardTechnology.df
#print axioms Acemoglu.OverlappingGenerations.BlanchardTechnology.hasDerivAt
#print axioms Acemoglu.OverlappingGenerations.BlanchardTechnology.df_anti
#print axioms Acemoglu.OverlappingGenerations.BlanchardTechnology.df_lt_avg
#print axioms Acemoglu.OverlappingGenerations.BlanchardTechnology.df_zero
#print axioms Acemoglu.OverlappingGenerations.BlanchardTechnology.df_top
#print axioms Acemoglu.OverlappingGenerations.BlanchardTechnology.avg_top
#print axioms Acemoglu.OverlappingGenerations.BlanchardTechnology.df_cont
#print axioms Acemoglu.OverlappingGenerations.blanchard_steadyGap
#print axioms Acemoglu.OverlappingGenerations.blanchard_avg_strictAnti
#print axioms Acemoglu.OverlappingGenerations.blanchard_avg_zero
#print axioms Acemoglu.OverlappingGenerations.blanchard_f_continuousOn
#print axioms Acemoglu.OverlappingGenerations.blanchard_exists_kmgr
#print axioms Acemoglu.OverlappingGenerations.equation_9_51
#print axioms Acemoglu.OverlappingGenerations.proposition_9_10_steady_state
#print axioms Acemoglu.OverlappingGenerations.equation_9_50
#print axioms Acemoglu.OverlappingGenerations.proposition_9_10_below_mgr
#print axioms Acemoglu.OverlappingGenerations.blanchard_below_kgold
#print axioms Acemoglu.OverlappingGenerations.exercise_9_26
#print axioms Acemoglu.OverlappingGenerations.exercise_9_27_n
#print axioms Acemoglu.OverlappingGenerations.exercise_9_27_nu
#print axioms Acemoglu.OverlappingGenerations.blanchard_sqrtTechnology
#print axioms Acemoglu.OverlappingGenerations.blanchard_sqrt_625_36
#print axioms Acemoglu.OverlappingGenerations.blanchard_sqrt_625_9
#print axioms Acemoglu.OverlappingGenerations.blanchard_sqrt_2500_121
#print axioms Acemoglu.OverlappingGenerations.blanchard_sqrt_625_49
#print axioms Acemoglu.OverlappingGenerations.blanchard_sqrt_steady_state
#print axioms Acemoglu.OverlappingGenerations.equation_9_51_printed_false
#print axioms Acemoglu.OverlappingGenerations.blanchard_kmgr_lt_kgold_printed_false
#print axioms Acemoglu.OverlappingGenerations.blanchard_no_overaccumulation_printed_false
#print axioms Acemoglu.OverlappingGenerations.blanchard_humanWealthCohort
#print axioms Acemoglu.OverlappingGenerations.equation_9_52
#print axioms Acemoglu.OverlappingGenerations.blanchard_Omega_hasDerivAt
#print axioms Acemoglu.OverlappingGenerations.blanchard_effective_labour
#print axioms Acemoglu.OverlappingGenerations.equation_9_53
#print axioms Acemoglu.OverlappingGenerations.equation_9_53_printed_false
#print axioms Acemoglu.OverlappingGenerations.equation_9_53_printed_false_instance
#print axioms Acemoglu.OverlappingGenerations.equation_9_53_printed_below_mgr
#print axioms Acemoglu.OverlappingGenerations.blanchard_zeta_steady_iff
#print axioms Acemoglu.OverlappingGenerations.exercise_9_28_2
#print axioms Acemoglu.OverlappingGenerations.exercise_9_28_2_instance
#print axioms Acemoglu.OverlappingGenerations.exercise_9_30_no_births
#print axioms Acemoglu.OverlappingGenerations.exercise_9_30_1
#print axioms Acemoglu.OverlappingGenerations.exercise_9_30_2
#print axioms Acemoglu.OverlappingGenerations.exercise_9_30_2_converse
#print axioms Acemoglu.OverlappingGenerations.exercise_9_30_2_printed_false
#print axioms Acemoglu.OverlappingGenerations.exercise_9_25_detrend
#print axioms Acemoglu.OverlappingGenerations.exercise_9_25_euler
#print axioms Acemoglu.OverlappingGenerations.exercise_9_25_steady_state
#print axioms Acemoglu.OverlappingGenerations.exercise_9_25_growth_effect
#print axioms Acemoglu.OverlappingGenerations.exercise_9_29
#print axioms Acemoglu.OverlappingGenerations.exercise_9_29_nonricardian
#print axioms Acemoglu.OverlappingGenerations.blanchard_df_pos
#print axioms Acemoglu.OverlappingGenerations.blanchard_f_strictMonoOn
#print axioms Acemoglu.OverlappingGenerations.blanchard_F_concaveOn
#print axioms Acemoglu.OverlappingGenerations.blanchard_saddle_below
#print axioms Acemoglu.OverlappingGenerations.blanchard_saddle_above
#print axioms Acemoglu.OverlappingGenerations.blanchard_field
#print axioms Acemoglu.OverlappingGenerations.blanchard_field_cooperative
#print axioms Acemoglu.OverlappingGenerations.blanchard_field_boundedLip
#print axioms Acemoglu.OverlappingGenerations.blanchard_field_eq
#print axioms Acemoglu.OverlappingGenerations.blanchard_field_steady
#print axioms Acemoglu.OverlappingGenerations.blanchard_field_axis
#print axioms Acemoglu.OverlappingGenerations.blanchard_field_equilibrium
#print axioms Acemoglu.OverlappingGenerations.blanchard_field_bound_snd
#print axioms Acemoglu.OverlappingGenerations.blanchard_field_bound_fst
#print axioms Acemoglu.OverlappingGenerations.blanchard_saddle_enter_upper
#print axioms Acemoglu.OverlappingGenerations.blanchard_saddle_enter_lower
#print axioms Acemoglu.OverlappingGenerations.blanchard_saddle_lower_velocity
#print axioms Acemoglu.OverlappingGenerations.blanchard_saddle_upper_velocity
#print axioms Acemoglu.OverlappingGenerations.proposition_9_10
#print axioms Acemoglu.OverlappingGenerations.exercise_9_25_saddle
#print axioms Acemoglu.OverlappingGenerations.blanchard_sqrt_smooth
#print axioms Acemoglu.OverlappingGenerations.proposition_9_10_instance
