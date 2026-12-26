/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluDynamicProgramming.OptimalGrowth

/-!
# The finite-horizon turnpike (Acemoglu §6.6, MS p. 249, and Exercise 6.17)

The economy ends after `T` periods: consumption at dates `0, …, T − 1`, objective
`Σ_{t<T} βᵗ u(c(t))`, capital `k(T)` left at the end. Finite-horizon plans are feasible capital
paths of the infinite-horizon model (only `k(0), …, k(T)` matter).

* `turnpike_exists`: a finite-horizon optimum exists (compactness).
* `turnpike_terminal_zero`: it leaves no capital, `k^T(T) = 0` (Exercise 6.17, second claim).
* `turnpike_tail_bound`: on paths from `k(0)`, the finite-horizon objective is uniformly within
  `βᵀ M/(1 − β)` of infinite-horizon welfare.
* `turnpike_welfare_tendsto`: the infinite-horizon welfare of the finite-horizon optima tends to
  the value `V(k(0))`.
* `turnpike_tendsto`: as `T → ∞`, `k^T(t) → k(t)` for every date `t`, where `k` is the
  infinite-horizon optimum (by compactness of the feasible set and uniqueness of the optimum).
* `exercise_6_17`: for every `ε > 0` there are `T` and `t₀ < T` with `|k^T(t₀) − k*| < ε` (indeed
  for a fixed `t₀` and all large `T`), and `k^T(T) = 0`.
-/


namespace Acemoglu.DynamicProgramming

open Set Filter Topology
open RamseyCassKoopmans.DiscreteTime

section Turnpike

variable {f u : ℝ → ℝ} {β δ : ℝ}

/-- The finite-horizon objective `Σ_{t<T} βᵗ u(c(t))`. -/
noncomputable def turnpikeObjective (f u : ℝ → ℝ) (β δ : ℝ) (T : ℕ) (k : ℕ → ℝ) : ℝ :=
  ∑ t ∈ Finset.range T, β ^ t * u (consumption f δ k t)

/-- An optimal plan of the economy with horizon `T`. -/
def IsTurnpikeOptimal (f u : ℝ → ℝ) (β δ k₀ : ℝ) (T : ℕ) (k : ℕ → ℝ) : Prop :=
  Feasible f δ k₀ k ∧ ∀ k', Feasible f δ k₀ k' →
    turnpikeObjective f u β δ T k' ≤ turnpikeObjective f u β δ T k

theorem turnpike_continuousOn (P : Primitives f u β δ) {k₀ : ℝ} (hk₀ : 0 ≤ k₀) (T : ℕ) :
    ContinuousOn (turnpikeObjective f u β δ T) (feasibleSet f δ k₀) := by
  refine continuousOn_finsetSum _ fun t _ => continuousOn_const.mul ?_
  apply P.u_cont.comp
  · apply ContinuousOn.sub _ (continuous_apply (t + 1)).continuousOn
    exact P.resources_cont.comp (continuous_apply t).continuousOn
      (fun k hk => Feasible.nonneg hk hk₀ t)
  · exact fun k hk => (Feasible.consumption_mem P hk hk₀ t).1

/-- A finite-horizon optimum exists from every `k(0) ≥ 0`. -/
theorem turnpike_exists (P : Primitives f u β δ) {k₀ : ℝ} (hk₀ : 0 ≤ k₀) (T : ℕ) :
    ∃ k, IsTurnpikeOptimal f u β δ k₀ T k := by
  obtain ⟨k, hk, hmax⟩ := (isCompact_feasibleSet P hk₀).exists_isMaxOn
    ⟨fun t => if t = 0 then k₀ else 0, (feasible_consume_all P hk₀ : _)⟩
    (turnpike_continuousOn P hk₀ T)
  exact ⟨k, hk, fun k' hk' => hmax hk'⟩

/-- **Acemoglu, Exercise 6.17 (second claim) and (6.32), Example 6.6:** a finite-horizon optimum
with `T ≥ 1` leaves no capital, `k^T(T) = 0`. -/
theorem turnpike_terminal_zero (P : Primitives f u β δ) {k₀ : ℝ} (hk₀ : 0 ≤ k₀) {T : ℕ}
    (hT : 1 ≤ T) {k : ℕ → ℝ} (hk : IsTurnpikeOptimal f u β δ k₀ T k) : k T = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
  by_contra hne
  have hpos : 0 < k (n + 1) := lt_of_le_of_ne ((hk.1.2 n).1) (Ne.symm hne)
  set k' : ℕ → ℝ := fun t => if t ≤ n then k t else 0 with hk'def
  have hk' : Feasible f δ k₀ k' := by
    refine ⟨by simp [hk'def, hk.1.1], fun t => ?_⟩
    by_cases ht : t + 1 ≤ n
    · simp only [hk'def, ht, show t ≤ n by omega, ↓reduceIte]
      exact hk.1.2 t
    · simp only [hk'def, ht, ↓reduceIte]
      refine ⟨le_rfl, ?_⟩
      by_cases ht' : t ≤ n
      · simp only [ht', ↓reduceIte]
        exact P.resources_nonneg (hk.1.nonneg hk₀ t)
      · simp only [ht', ↓reduceIte, resources_zero P, le_refl]
  have h := hk.2 k' hk'
  simp only [turnpikeObjective, Finset.sum_range_succ] at h
  have hsame : ∑ t ∈ Finset.range n, β ^ t * u (consumption f δ k' t) =
      ∑ t ∈ Finset.range n, β ^ t * u (consumption f δ k t) :=
    Finset.sum_congr rfl fun t ht => by
      have := Finset.mem_range.1 ht
      simp only [consumption, hk'def, show t ≤ n by omega, show t + 1 ≤ n by omega, ↓reduceIte]
  have hlast : consumption f δ k' n = resources f δ (k n) := by
    simp only [consumption, hk'def, le_refl, ↓reduceIte, show ¬ n + 1 ≤ n by omega, sub_zero]
  rw [hsame, hlast] at h
  have hFn := (hk.1.2 n).2
  have hlt : u (consumption f δ k n) < u (resources f δ (k n)) :=
    P.u_strictMono (mem_Ici.2 (by simp only [consumption]; linarith))
      (mem_Ici.2 (by linarith)) (by simp only [consumption]; linarith)
  have := mul_lt_mul_of_pos_left hlt (pow_pos P.β_pos n)
  linarith

/-- **The finite-horizon objective approximates welfare uniformly**: if `|u| ≤ M` on the
consumption range of paths from `k(0)`, then `|W(k) − W_T(k)| ≤ βᵀ M/(1 − β)`. -/
theorem turnpike_tail_bound (P : Primitives f u β δ) {k₀ : ℝ} (hk₀ : 0 ≤ k₀) {M : ℝ}
    (hM : ∀ c ∈ Icc 0 (bound P k₀), |u c| ≤ M) {k : ℕ → ℝ} (hk : Feasible f δ k₀ k) (T : ℕ) :
    |welfare f u β δ k - turnpikeObjective f u β δ T k| ≤ β ^ T * (M * (1 - β)⁻¹) := by
  have hs := hk.summable P hk₀
  have hsplit := hs.sum_add_tsum_nat_add T
  set g : ℕ → ℝ := fun i => β ^ (i + T) * u (consumption f δ k (i + T))
  have hgs : Summable g := (summable_nat_add_iff T).2 hs
  have hdiff : welfare f u β δ k - turnpikeObjective f u β δ T k = ∑' i, g i := by
    simp only [welfare, turnpikeObjective, g]
    rw [← hsplit]
    ring
  have hβ0 := P.β_pos.le
  have hgeo := summable_geometric_of_lt_one hβ0 P.β_lt_one
  set h : ℕ → ℝ := fun i => β ^ T * (β ^ i * M)
  have hhs : Summable h := (hgeo.mul_right M).mul_left (β ^ T)
  have hb : ∀ i, |g i| ≤ h i := fun i => by
    simp only [g, h, abs_mul, abs_of_nonneg (pow_nonneg hβ0 _), pow_add]
    have := hM _ (hk.consumption_mem P hk₀ (i + T))
    have hp : 0 ≤ β ^ i * β ^ T := by positivity
    nlinarith
  have hsum : ∑' i, h i = β ^ T * (M * (1 - β)⁻¹) := by
    simp only [h]
    rw [tsum_mul_left, tsum_mul_right, tsum_geometric_of_lt_one hβ0 P.β_lt_one, mul_comm M]
  rw [hdiff, abs_le]
  constructor
  · have := Summable.tsum_le_tsum (fun i => neg_le_of_abs_le (hb i)) hhs.neg hgs
    rw [tsum_neg, hsum] at this
    exact this
  · have := Summable.tsum_le_tsum (fun i => le_of_abs_le (hb i)) hgs hhs
    rw [hsum] at this
    exact this

/-- The infinite-horizon welfare of the horizon-`T` optima tends to `V(k(0))`. -/
theorem turnpike_welfare_tendsto (P : Primitives f u β δ) {k₀ : ℝ} (hk₀ : 0 ≤ k₀)
    {x : ℕ → ℕ → ℝ} (hx : ∀ T, IsTurnpikeOptimal f u β δ k₀ T (x T)) :
    Tendsto (fun T => welfare f u β δ (x T)) atTop (𝓝 (value P k₀)) := by
  obtain ⟨M, hM⟩ := exists_utility_bound P k₀
  set e : ℕ → ℝ := fun T => β ^ T * (M * (1 - β)⁻¹)
  have he : Tendsto e atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one P.β_pos.le P.β_lt_one).mul_const
      (M * (1 - β)⁻¹)
    rw [zero_mul] at this
    exact this
  set kopt := optimalPath P hk₀
  have hopt := optimalPath_spec P hk₀
  have hlow : ∀ T, value P k₀ - 2 * e T ≤ welfare f u β δ (x T) := fun T => by
    have h1 := abs_le.1 (turnpike_tail_bound P hk₀ hM hopt.1 T)
    have h2 := abs_le.1 (turnpike_tail_bound P hk₀ hM (hx T).1 T)
    have h3 := (hx T).2 kopt hopt.1
    rw [value_eq P hk₀]
    simp only [e] at h1 h2 ⊢
    linarith [h1.2, h2.1]
  have hup : ∀ T, welfare f u β δ (x T) ≤ value P k₀ := fun T =>
    welfare_le_value P hk₀ (hx T).1
  have hlim : Tendsto (fun T => value P k₀ - 2 * e T) atTop (𝓝 (value P k₀)) := by
    have := (he.const_mul 2).const_sub (value P k₀)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds hlow hup

/-- **The turnpike property (Acemoglu, MS p. 249).** As the horizon `T → ∞`, the optimal plan of
the horizon-`T` economy converges, date by date, to the infinite-horizon optimum. -/
theorem turnpike_tendsto (P : Primitives f u β δ) {k₀ : ℝ} (hk₀ : 0 ≤ k₀)
    {x : ℕ → ℕ → ℝ} (hx : ∀ T, IsTurnpikeOptimal f u β δ k₀ T (x T)) (t : ℕ) :
    Tendsto (fun T => x T t) atTop (𝓝 (optimalPath P hk₀ t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hcon
  push Not at hcon
  have hfreq : ∃ᶠ T in atTop, ε ≤ dist (x T t) (optimalPath P hk₀ t) :=
    frequently_atTop.2 hcon
  obtain ⟨ψ, hψ, hψε⟩ := extraction_of_frequently_atTop hfreq
  have hS := isCompact_feasibleSet P hk₀
  obtain ⟨a, ha, φ, hφ, hlim⟩ := hS.tendsto_subseq (x := fun n => x (ψ n)) fun n => (hx (ψ n)).1
  -- the limit is optimal
  have hw1 : Tendsto (fun n => welfare f u β δ (x (ψ (φ n)))) atTop (𝓝 (welfare f u β δ a)) :=
    ((continuousOn_welfare P hk₀) a ha).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => (hx (ψ (φ n))).1⟩)
  have hw2 : Tendsto (fun n => welfare f u β δ (x (ψ (φ n)))) atTop (𝓝 (value P k₀)) :=
    (turnpike_welfare_tendsto P hk₀ hx).comp ((hψ.comp hφ).tendsto_atTop)
  have hwa : welfare f u β δ a = value P k₀ := tendsto_nhds_unique hw1 hw2
  have haopt : a = optimalPath P hk₀ := optimal_unique P hk₀ ha fun k' hk' => by
    rw [hwa]; exact welfare_le_value P hk₀ hk'
  -- but the subsequence stays `ε` away at date `t`
  have hcoord : Tendsto (fun n => x (ψ (φ n)) t) atTop (𝓝 (a t)) :=
    ((continuous_apply t).tendsto a).comp hlim
  rw [haopt] at hcoord
  have hev := (Metric.tendsto_atTop.1 hcoord) ε hε
  obtain ⟨N, hN⟩ := hev
  exact absurd (hψε (φ N)) (not_le.2 (hN N le_rfl))

/-- **Acemoglu, Exercise 6.17, MS p. 258.** Let `k^T` be optimal for the horizon-`T` economy,
`k(0) > 0`. For every `ε > 0` there are a date `t₀` and a horizon `T₀` such that
`|k^T(t₀) − k*| < ε` for all `T ≥ T₀` (in particular there are `T` and `t₀ < T` with
`|k^T(t₀) − k*| < ε`), and `k^T(T) = 0` for every `T ≥ 1`. (The shape of Figure 6.1 for small
`k(0)` is pictorial and not formalised.) -/
theorem exercise_6_17 (P : Primitives f u β δ) {k₀ : ℝ} (hk₀ : 0 < k₀)
    {x : ℕ → ℕ → ℝ} (hx : ∀ T, IsTurnpikeOptimal f u β δ k₀ T (x T)) :
    (∀ ε > 0, ∃ t₀ T₀, ∀ T ≥ T₀, t₀ < T ∧ |x T t₀ - steady P| < ε) ∧
    (∀ T, 1 ≤ T → x T T = 0) := by
  refine ⟨fun ε hε => ?_, fun T hT => turnpike_terminal_zero P hk₀.le hT (hx T)⟩
  have hopt := isOptimal_optimalPath P hk₀.le
  obtain ⟨t₀, ht₀⟩ := (Metric.tendsto_atTop.1 (hopt.tendsto P hk₀)) (ε / 2) (half_pos hε)
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.1 (turnpike_tendsto P hk₀.le hx t₀)) (ε / 2)
    (half_pos hε)
  refine ⟨t₀, max T₀ (t₀ + 1), fun T hT => ⟨by omega, ?_⟩⟩
  have h1 := ht₀ t₀ le_rfl
  have h2 := hT₀ T (le_of_max_le_left hT)
  rw [Real.dist_eq] at h1 h2
  calc |x T t₀ - steady P| ≤ |x T t₀ - optimalPath P hk₀.le t₀| +
      |optimalPath P hk₀.le t₀ - steady P| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h2 h1
    _ = ε := add_halves ε

end Turnpike

end Acemoglu.DynamicProgramming
