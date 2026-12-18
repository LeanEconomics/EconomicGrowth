/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib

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
