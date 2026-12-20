/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStochasticDynamicProgramming.LucasTree
import AdditionalApplications.ContinuationValues

/-!
# A general stopping problem (Acemoglu, Exercise 16.15)

The individual maximises `E∑βᵗu(yₜ)` with `yₜ = 0` before stopping and `yₜ = z(s)` from the
stopping date `s` on, so stopping at `z` is worth `u(z)/(1 − β)` and continuing gives `u(0)` now.

Part (1), `z` a Markov chain on a finite set `ι` (values `z i`, transition `Q`):
* `stopping_T`: the Bellman operator `TV(i) = max{u(zᵢ)/(1 − β), u(0) + β∑ⱼQᵢⱼVⱼ}`, a contraction
  (`stopping_contracting`), so the Bellman equation has exactly one solution
  (`exercise_16_15_1_bellman`).
* `exercise_16_15_1`: when the draws are i.i.d. (`Qᵢⱼ = πⱼ`) and `u` is nondecreasing, there is a
  threshold `R*` with "stopping is optimal at `i` iff `zᵢ ≥ R*`".
* `exercise_16_15_1_printed_false`: for a genuinely Markov chain the threshold need not exist (a
  three-state chain where stopping is optimal at `z = 1` and `z = 10` but not at `z = 2`).
* `exercise_16_15_1_monotone_needed`: the threshold also needs `u` nondecreasing (`u(y) = −y`).

Part (2), `z ∼ H(· | ζ)` with `ζ` a Markov chain on `ι`:
* The continuation values `C(ζ) = u(0) + β∑_{ζ′}Q(ζ, ζ′)∫max{u(z′)/(1 − β), C(ζ′)} dH(z′|ζ′)` are
  the unique fixed point of a contraction (`stopping_Cmap`, `stopping_Cmap_contracting`);
  `exercise_16_15_2`: `W(z, ζ) = max{u(z)/(1 − β), C(ζ)}` solves the Bellman equation, is its only
  solution, and for `u` continuous, strictly increasing and onto (limits `±∞`) there is
  `R* : ι → ℝ` with "stop at `(z, ζ)` iff `z ≥ R*(ζ)`".
* `exercise_16_15_2_not_constant`: with two absorbing states and offers `1` and `2` the
  thresholds differ (`1/2` and `1` for `β = 1/2`), so the rule is not constant. The economic
  interpretation (recessions) is not formalised.
-/

namespace Acemoglu.StochasticDynamicProgramming

open MeasureTheory Filter Topology
open SargentStachurski.AdditionalApplications (integrable_max_wage)

section OptimalStopping

variable {ι : Type*} [Fintype ι]

/-- Exercise 16.15(1), MS p. 644: the Bellman operator of the stopping problem on a finite
chain, `TV(i) = max{u(zᵢ)/(1 − β), u(0) + β∑ⱼQᵢⱼVⱼ}`. -/
noncomputable def stopping_T (Q : ι → ι → ℝ) (β : ℝ) (u : ℝ → ℝ) (z : ι → ℝ) (V : ι → ℝ) :
    ι → ℝ :=
  fun i => max (u (z i) / (1 - β)) (u 0 + β * ∑ j, Q i j * V j)

theorem stopping_contracting {Q : ι → ι → ℝ} (hQ0 : ∀ i j, 0 ≤ Q i j)
    (hQ1 : ∀ i, ∑ j, Q i j = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (u : ℝ → ℝ) (z : ι → ℝ) :
    ContractingWith (Real.toNNReal β) (stopping_T Q β u z) := by
  refine ⟨Real.toNNReal_lt_one.2 hβ1, LipschitzWith.of_dist_le' fun V W => ?_⟩
  refine (dist_pi_le_iff (mul_nonneg hβ0 dist_nonneg)).2 fun i => ?_
  rw [Real.dist_eq, stopping_T, stopping_T, max_comm (u (z i) / (1 - β)),
    max_comm (u (z i) / (1 - β))]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hβ0]
  exact mul_le_mul_of_nonneg_left (lucasTree_markov_dist hQ0 hQ1 V W i) hβ0

/-- Acemoglu, Exercise 16.15(1), MS p. 644: the Bellman equation of the stopping problem has
exactly one solution. -/
theorem exercise_16_15_1_bellman {Q : ι → ι → ℝ} (hQ0 : ∀ i j, 0 ≤ Q i j)
    (hQ1 : ∀ i, ∑ j, Q i j = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (u : ℝ → ℝ) (z : ι → ℝ) :
    ∃! V : ι → ℝ, ∀ i, V i = max (u (z i) / (1 - β)) (u 0 + β * ∑ j, Q i j * V j) := by
  have hC := stopping_contracting hQ0 hQ1 hβ0 hβ1 u z
  refine ⟨ContractingWith.fixedPoint _ hC, fun i => ?_, fun V hV => ?_⟩
  · exact (congrFun (ContractingWith.fixedPoint_isFixedPt hC) i).symm
  · exact ContractingWith.fixedPoint_unique hC (funext fun i => (hV i).symm)

/-- Acemoglu, Exercise 16.15(1), MS p. 644, i.i.d. case: if `Qᵢⱼ = πⱼ` and `u` is nondecreasing,
then for any continuation value function `V` there is a threshold `R*`: stopping is optimal at `i`
(`u(0) + β∑πⱼVⱼ ≤ u(zᵢ)/(1 − β)`) iff `zᵢ ≥ R*`. -/
theorem exercise_16_15_1 (π : ι → ℝ) {β : ℝ} (hβ1 : β < 1) {u : ℝ → ℝ} (hu : Monotone u)
    (z V : ι → ℝ) :
    ∃ R : ℝ, ∀ i, u 0 + β * ∑ j, π j * V j ≤ u (z i) / (1 - β) ↔ R ≤ z i := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  classical
  set C := u 0 + β * ∑ j, π j * V j
  set S := Finset.univ.filter fun i => C ≤ u (z i) / (1 - β)
  by_cases hS : S.Nonempty
  · obtain ⟨k, hkS, hk⟩ := Finset.exists_min_image S z hS
    refine ⟨z k, fun i => ⟨fun hi => hk i (by simp [S, hi]), fun hi => ?_⟩⟩
    have hkC : C ≤ u (z k) / (1 - β) := (Finset.mem_filter.1 hkS).2
    exact hkC.trans (div_le_div_of_nonneg_right (hu hi) hp.le)
  · refine ⟨1 + ∑ j, |z j|, fun i => ⟨fun hi => absurd ⟨i, by simp [S, hi]⟩ hS, fun hi => ?_⟩⟩
    have : z i ≤ ∑ j, |z j| := (le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (z j)) (Finset.mem_univ i))
    linarith

/-- The three-state chain of `exercise_16_15_1_printed_false`: `0 ↦ 0`, `1 ↦ 2`, `2 ↦ 2`. -/
def stopping_exQ (i j : Fin 3) : ℝ := if j = (if i = 0 then 0 else 2) then 1 else 0

/-- Acemoglu, Exercise 16.15(1) **as printed** (with a Markov chain) is false: for `z = (1, 2, 10)`,
`u = id`, `β = 1/2` and the chain `0 ↦ 0`, `1 ↦ 2`, `2 ↦ 2`, the Bellman solution is
`V = (2, 10, 20)`; stopping is optimal at `z = 1` and `z = 10` but not at `z = 2`, so no threshold
`R*` exists. -/
theorem exercise_16_15_1_printed_false :
    ¬ ∀ (Q : Fin 3 → Fin 3 → ℝ), (∀ i j, 0 ≤ Q i j) → (∀ i, ∑ j, Q i j = 1) →
      ∀ (z V : Fin 3 → ℝ),
        (∀ i, V i = max (z i / (1 - 1 / 2)) (0 + 1 / 2 * ∑ j, Q i j * V j)) →
        ∃ R : ℝ, ∀ i, 0 + 1 / 2 * ∑ j, Q i j * V j ≤ z i / (1 - 1 / 2) ↔ R ≤ z i := by
  intro h
  have hQ0 : ∀ i j, 0 ≤ stopping_exQ i j := fun i j => by
    unfold stopping_exQ
    split_ifs <;> norm_num
  have hQ1 : ∀ i, ∑ j, stopping_exQ i j = 1 := fun i => by
    fin_cases i <;> simp [stopping_exQ]
  obtain ⟨R, hR⟩ := h stopping_exQ hQ0 hQ1 ![1, 2, 10] ![2, 10, 20] (fun i => by
    fin_cases i <;> norm_num [stopping_exQ, Fin.sum_univ_three])
  have h0 := (hR 0).1 (by norm_num [stopping_exQ, Fin.sum_univ_three])
  have h1 := (hR 1).2 (by simp at h0 ⊢; linarith)
  norm_num [stopping_exQ, Fin.sum_univ_three] at h1

/-- Exercise 16.15(1) also needs `u` nondecreasing: with `u(y) = −y`, i.i.d. draws `0`, `1`
(probability `1/2` each) and `β = 1/2`, `V = (0, 0)` solves the Bellman equation and stopping is
optimal at `z = 0` but not at `z = 1`. -/
theorem exercise_16_15_1_monotone_needed :
    (∀ i : Fin 2, (![0, 0] : Fin 2 → ℝ) i = max (-(![0, 1] : Fin 2 → ℝ) i / (1 - 1 / 2))
      (-(0 : ℝ) + 1 / 2 * ∑ j, 1 / 2 * (![0, 0] : Fin 2 → ℝ) j)) ∧
    ¬ ∃ R : ℝ, ∀ i : Fin 2, -(0 : ℝ) + 1 / 2 * ∑ j, 1 / 2 * (![0, 0] : Fin 2 → ℝ) j ≤
      -(![0, 1] : Fin 2 → ℝ) i / (1 - 1 / 2) ↔ R ≤ (![0, 1] : Fin 2 → ℝ) i := by
  refine ⟨fun i => by fin_cases i <;> norm_num, fun ⟨R, hR⟩ => ?_⟩
  have h0 := (hR 0).1 (by norm_num)
  have h1 := (hR 1).2 (by simp at h0 ⊢; linarith)
  norm_num at h1

/-- Exercise 16.15(2), MS p. 644: the map of continuation values,
`C(ζ) ↦ u(0) + β∑_{ζ′}Q(ζ, ζ′)∫max{u(z′)/(1 − β), C(ζ′)} dH(z′|ζ′)`. -/
noncomputable def stopping_Cmap (Q : ι → ι → ℝ) (H : ι → Measure ℝ) (β : ℝ) (u : ℝ → ℝ)
    (C : ι → ℝ) : ι → ℝ :=
  fun i => u 0 + β * ∑ j, Q i j * ∫ x, max (u x / (1 - β)) (C j) ∂H j

theorem stopping_integral_max_lipschitz {μ : Measure ℝ} [IsProbabilityMeasure μ] {u : ℝ → ℝ}
    (hu : Integrable u μ) (β c c' : ℝ) :
    |∫ x, max (u x / (1 - β)) c ∂μ - ∫ x, max (u x / (1 - β)) c' ∂μ| ≤ |c - c'| := by
  have key : ∀ a b, ∫ x, max (u x / (1 - β)) a ∂μ ≤ ∫ x, max (u x / (1 - β)) b ∂μ + |a - b| :=
    fun a b => by
      have hg : Integrable (fun x => max (u x / (1 - β)) b + |a - b|) μ :=
        (integrable_max_wage hu β b).add (integrable_const |a - b|)
      have h := integral_mono (integrable_max_wage hu β a) hg fun x => by
          have := abs_max_sub_max_le_abs a b (u x / (1 - β))
          rw [max_comm a, max_comm b] at this
          change max (u x / (1 - β)) a ≤ max (u x / (1 - β)) b + |a - b|
          linarith [le_abs_self (max (u x / (1 - β)) a - max (u x / (1 - β)) b)]
      rwa [integral_add (integrable_max_wage hu β b) (integrable_const _), integral_const,
        probReal_univ, one_smul] at h
  rw [abs_sub_le_iff]
  constructor
  · linarith [key c c']
  · linarith [key c' c, abs_sub_comm c c']

theorem stopping_Cmap_contracting {Q : ι → ι → ℝ} (hQ0 : ∀ i j, 0 ≤ Q i j)
    (hQ1 : ∀ i, ∑ j, Q i j = 1) {H : ι → Measure ℝ} (hH : ∀ i, IsProbabilityMeasure (H i))
    {u : ℝ → ℝ} (hu : ∀ i, Integrable u (H i)) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ContractingWith (Real.toNNReal β) (stopping_Cmap Q H β u) := by
  refine ⟨Real.toNNReal_lt_one.2 hβ1, LipschitzWith.of_dist_le' fun C C' => ?_⟩
  refine (dist_pi_le_iff (mul_nonneg hβ0 dist_nonneg)).2 fun i => ?_
  set I : (ι → ℝ) → ι → ℝ := fun C j => ∫ x, max (u x / (1 - β)) (C j) ∂H j
  have hI : dist (I C) (I C') ≤ dist C C' := (dist_pi_le_iff dist_nonneg).2 fun j => by
    have := hH j
    rw [Real.dist_eq]
    exact (stopping_integral_max_lipschitz (hu j) β (C j) (C' j)).trans
      (by rw [← Real.dist_eq]; exact dist_le_pi_dist C C' j)
  rw [Real.dist_eq, stopping_Cmap, stopping_Cmap, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
    abs_of_nonneg hβ0]
  exact mul_le_mul_of_nonneg_left ((lucasTree_markov_dist hQ0 hQ1 (I C) (I C') i).trans hI) hβ0

/-- Acemoglu, Exercise 16.15(2), MS p. 644: with `z ∼ H(·|ζ)` and `ζ` Markov, let `C` be the
unique fixed point of `stopping_Cmap`. Then `W(z, ζ) = max{u(z)/(1 − β), C(ζ)}` solves the Bellman
equation `W(z, ζ) = max{u(z)/(1 − β), u(0) + β∑Q(ζ, ζ′)∫W(·, ζ′) dH(·|ζ′)}`; any solution is of
this form; and if `u` is continuous, strictly increasing with limits `±∞`, there is
`R* : ι → ℝ` with: stopping at `(z, ζ)` is optimal iff `z ≥ R*(ζ)`. -/
theorem exercise_16_15_2 {Q : ι → ι → ℝ} (hQ0 : ∀ i j, 0 ≤ Q i j) (hQ1 : ∀ i, ∑ j, Q i j = 1)
    {H : ι → Measure ℝ} (hH : ∀ i, IsProbabilityMeasure (H i)) {u : ℝ → ℝ}
    (hu : ∀ i, Integrable u (H i)) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ C : ι → ℝ, stopping_Cmap Q H β u C = C ∧
      (∀ i z, max (u z / (1 - β)) (C i) = max (u z / (1 - β))
        (u 0 + β * ∑ j, Q i j * ∫ x, max (u x / (1 - β)) (C j) ∂H j)) ∧
      (∀ W : ℝ → ι → ℝ, (∀ j, Integrable (fun x => W x j) (H j)) →
        (∀ i z, W z i = max (u z / (1 - β)) (u 0 + β * ∑ j, Q i j * ∫ x, W x j ∂H j)) →
        ∀ i z, W z i = max (u z / (1 - β)) (C i)) ∧
      (Continuous u → StrictMono u → Tendsto u atTop atTop → Tendsto u atBot atBot →
        ∃ R : ι → ℝ, ∀ i z, C i ≤ u z / (1 - β) ↔ R i ≤ z) := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hC := stopping_Cmap_contracting hQ0 hQ1 hH hu hβ0 hβ1
  set C := ContractingWith.fixedPoint _ hC
  have hfix : stopping_Cmap Q H β u C = C := ContractingWith.fixedPoint_isFixedPt hC
  refine ⟨C, hfix, fun i z => ?_, fun W hWi hW i z => ?_, fun hc hmono htop hbot => ?_⟩
  · rw [← congrFun hfix i]
    rfl
  · set D : ι → ℝ := fun i => u 0 + β * ∑ j, Q i j * ∫ x, W x j ∂H j
    have hWD : ∀ i z, W z i = max (u z / (1 - β)) (D i) := hW
    have hD : stopping_Cmap Q H β u D = D := funext fun i => by
      simp only [stopping_Cmap, D]
      congr 2
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun x => (hWD j x).symm)
    have := ContractingWith.fixedPoint_unique hC hD
    rw [hWD, this]
  · have hsurj : Function.Surjective u := hc.surjective htop hbot
    choose R hR using fun i => hsurj ((1 - β) * C i)
    refine ⟨R, fun i z => ?_⟩
    rw [le_div_iff₀ hp, ← hmono.le_iff_le (a := R i), hR i, mul_comm (C i)]

/-- Acemoglu, Exercise 16.15(2): the threshold depends on `ζ`. With two absorbing states (`Q` the
identity), offers `H(·|0) = δ₁`, `H(·|1) = δ₂`, `u = id`, `β = 1/2`, the continuation values are
`C = (1, 2)`, and the stopping thresholds are `1/2` and `1`: any threshold function must take
different values in the two states. -/
theorem exercise_16_15_2_not_constant :
    stopping_Cmap (fun i j : Fin 2 => if i = j then 1 else 0)
        (fun i => Measure.dirac ((i : ℝ) + 1)) (1 / 2) id ![1, 2] = ![1, 2] ∧
    ∀ R : Fin 2 → ℝ, (∀ i z, (![1, 2] : Fin 2 → ℝ) i ≤ id z / (1 - 1 / 2) ↔ R i ≤ z) →
      R 0 = 1 / 2 ∧ R 1 = 1 := by
  refine ⟨funext fun i => ?_, fun R hR => ?_⟩
  · fin_cases i <;> norm_num [stopping_Cmap, Fin.sum_univ_two]
  · have key : ∀ i : Fin 2, R i = (![1, 2] : Fin 2 → ℝ) i / 2 := fun i => by
      have h1 := (hR i ((![1, 2] : Fin 2 → ℝ) i / 2)).1 (le_of_eq (by simp only [id]; ring))
      have h2 : ∀ z, R i ≤ z → (![1, 2] : Fin 2 → ℝ) i / 2 ≤ z := fun z hz => by
        have := (hR i z).2 hz
        norm_num at this
        linarith
      exact le_antisymm h1 (h2 _ le_rfl)
    refine ⟨?_, ?_⟩
    · rw [key 0]
      norm_num
    · rw [key 1]
      norm_num

end OptimalStopping

end Acemoglu.StochasticDynamicProgramming
