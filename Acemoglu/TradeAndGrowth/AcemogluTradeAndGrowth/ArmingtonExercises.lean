/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluTradeAndGrowth.ArmingtonSteadyState

/-! # Exercises 19.19–19.22 on the Acemoglu–Ventura model (Acemoglu, §19.4)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 19, Exercises 19.19–19.22,
MS pp. 803–804.

* Exercise 19.19: openness `τ` raises the world growth rate `g*` when every
  `ζ_j(ρ_j + g*) > 1` (`exercise_19_19_4`) and lowers it when every `ζ_j(ρ_j + g*) < 1`
  (`exercise_19_19_4_lower`); both cases occur (`exercise_19_19_1`, two symmetric worlds with
  explicit roots `2^τ − 1` and `4·2^{−τ} − 1`). Part (2), "even when `τ` does not increase
  growth it increases world welfare", fails under the text's normalisation: in the second world
  steady-state consumption is `C_j = ρ_j ζ_j K_j` (`armington_consumption_from_capital`) and a
  rise of `τ` from `1/4` to `1/2` lowers growth and every country's welfare at every horizon
  (`armington_symmetric_world_path`, `exercise_19_19_2_printed_false`).
* Exercise 19.20: with constant saving rates `s_j` the law of motion is (19.34) with `ζ_j/s_j`
  and `ρ_j = 0` (`exercise_19_20_law`); there is a unique steady-state growth rate and a
  steady state with constant positive prices (`exercise_19_20`), so the steady state is not
  degenerate (`exercise_19_20_printed_false`).
* Exercise 19.21: with `ε < 1` the left side of (19.37) is increasing (`armingtonF_strictMonoOn`),
  the steady-state growth rate is unique, and more patient countries are relatively poorer
  (`exercise_19_21`).
* Exercise 19.23(2)–(3): per-variety profit `τYp^{1−ε}/ε` at the monopoly price
  (`exercise_19_23_2_profit`), labour clearing with R&D labour (`exercise_19_23_2_labour`),
  and the trade balance with varieties and markups (`exercise_19_23_3`).
* Exercise 19.22(1): with terms-of-trade effects, the marginal export revenue of capital is
  `(1 − 1/ε)p < p`, so a country planner would move capital out of exports
  (`exercise_19_22_1`).
-/

namespace Acemoglu.TradeAndGrowth

open Filter Topology Set Real
open Acemoglu.NeoclassicalGrowth

section ArmingtonExercises

/-- `(1−ε)/τ < (1−ε)/τ'` for `0 < τ < τ'` and `ε > 1`. -/
theorem armington_exponent_lt {ε τ τ' : ℝ} (hτ : 0 < τ) (hττ' : τ < τ') (hε : 1 < ε) :
    (1 - ε) / τ < (1 - ε) / τ' := by
  rw [div_lt_div_iff₀ hτ (hτ.trans hττ')]
  nlinarith

/-- Acemoglu, Exercise 19.19(4), MS p. 803: a sufficient condition for more openness to raise
world growth. If `g` solves (19.37) at `τ`, `g'` solves it at `τ' > τ`, and every
`ζ_j(ρ_j + g) > 1` (every steady-state rental rate exceeds one), then `g < g'`. -/
theorem exercise_19_19_4 {J : ℕ} {μ ζ ρ : Fin J → ℝ} {τ τ' ε g g' : ℝ} (hJ : 0 < J)
    (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ) (hττ' : τ < τ') (hε : 1 < ε)
    (hF : armingtonF μ ζ ρ τ ε g = 1) (hg' : ∀ j, 0 < ρ j + g')
    (hF' : armingtonF μ ζ ρ τ' ε g' = 1) (hx : ∀ j, 1 < ζ j * (ρ j + g)) : g < g' := by
  have hg : ∀ j, 0 < ρ j + g := fun j => pos_of_mul_pos_right (one_pos.trans (hx j)) (hζ j).le
  have hlt : 1 < armingtonF μ ζ ρ τ' ε g := by
    rw [← hF]
    refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ fun j _ => ?_
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt (hx j)
      (armington_exponent_lt hτ hττ' hε)) (hμ j)
  by_contra h
  have := (armingtonF_strictAntiOn hJ hμ hζ (hτ.trans hττ') hε).antitoneOn hg' hg (not_lt.mp h)
  linarith

/-- Acemoglu, Exercise 19.19(1), MS p. 803 (the opposite case): if every `ζ_j(ρ_j + g) < 1`,
more openness lowers world growth, `g' < g`. -/
theorem exercise_19_19_4_lower {J : ℕ} {μ ζ ρ : Fin J → ℝ} {τ τ' ε g g' : ℝ} (hJ : 0 < J)
    (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ) (hττ' : τ < τ') (hε : 1 < ε)
    (hg : ∀ j, 0 < ρ j + g) (hF : armingtonF μ ζ ρ τ ε g = 1) (hg' : ∀ j, 0 < ρ j + g')
    (hF' : armingtonF μ ζ ρ τ' ε g' = 1) (hx : ∀ j, ζ j * (ρ j + g) < 1) : g' < g := by
  have hlt : armingtonF μ ζ ρ τ' ε g < 1 := by
    rw [← hF]
    refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ fun j _ => ?_
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_gt
      (mul_pos (hζ j) (hg j)) (hx j) (armington_exponent_lt hτ hττ' hε)) (hμ j)
  by_contra h
  have := (armingtonF_strictAntiOn hJ hμ hζ (hτ.trans hττ') hε).antitoneOn hg hg' (not_lt.mp h)
  linarith

/-- `(2^a)^{−1/a} = 1/2` for `a ≠ 0`. -/
theorem armington_two_rpow_inv {a : ℝ} (ha : a ≠ 0) : ((2 : ℝ) ^ a) ^ ((1 - 2) / a) = 1 / 2 := by
  rw [← Real.rpow_mul (by norm_num)]
  have : a * ((1 - 2) / a) = -1 := by field_simp; ring
  rw [this, Real.rpow_neg_one, one_div]

/-- Acemoglu, Exercise 19.19(1), MS p. 803: more openness need not raise growth. In the
symmetric two-country world with `μ_j = ζ_j = ρ_j = 1`, `ε = 2`, the root of (19.37) is
`g*(τ) = 2^τ − 1`, increasing in `τ`; with `μ_j = ζ_j = 1/4`, `ρ_j = 1`, `ε = 2` it is
`g*(τ) = 4·2^{−τ} − 1`, decreasing in `τ`. (By `equation_19_37` these are the unique roots.) -/
theorem exercise_19_19_1 :
    (∀ τ : ℝ, 0 < τ → (∀ j : Fin 2, 0 < (fun _ => (1 : ℝ)) j + (2 ^ τ - 1)) ∧
      armingtonF (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1) (fun _ => 1) τ 2 (2 ^ τ - 1) = 1) ∧
    (∀ τ τ' : ℝ, τ < τ' → (2 : ℝ) ^ τ - 1 < 2 ^ τ' - 1) ∧
    (∀ τ : ℝ, 0 < τ → (∀ j : Fin 2, 0 < (fun _ => (1 : ℝ)) j + (4 * 2 ^ (-τ) - 1)) ∧
      armingtonF (fun _ : Fin 2 => (1 / 4 : ℝ)) (fun _ => 1 / 4) (fun _ => 1) τ 2
        (4 * 2 ^ (-τ) - 1) = 1) ∧
    (∀ τ τ' : ℝ, τ < τ' → 4 * (2 : ℝ) ^ (-τ') - 1 < 4 * 2 ^ (-τ) - 1) := by
  refine ⟨fun τ hτ => ⟨fun _ => by simp only; linarith [Real.rpow_pos_of_pos two_pos τ], ?_⟩,
    fun τ τ' h => by linarith [Real.rpow_lt_rpow_of_exponent_lt one_lt_two h],
    fun τ hτ => ⟨fun _ => by simp only; linarith [Real.rpow_pos_of_pos two_pos (-τ)], ?_⟩,
    fun τ τ' h => by linarith [Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_neg h)]⟩
  · unfold armingtonF
    simp only [Fin.sum_univ_two, one_mul, add_sub_cancel]
    rw [armington_two_rpow_inv hτ.ne']
    norm_num
  · unfold armingtonF
    simp only [Fin.sum_univ_two]
    have e : (1 / 4 : ℝ) * (1 + (4 * 2 ^ (-τ) - 1)) = 2 ^ (-τ) := by ring
    have e2 : -τ * ((1 - 2) / τ) = 1 := by field_simp; ring
    rw [e, ← Real.rpow_mul (by norm_num), e2, Real.rpow_one]
    norm_num

/-- Acemoglu, (19.30) with (19.32), MS p. 776: with `p^C = r^{1−τ}` and `p^I = ζ r^{1−τ}`, the
consumption rule `p^C C = ρ p^I K` reads `C = ρ ζ K`. -/
theorem armington_consumption_from_capital {r τ ζ ρ K C : ℝ} (hr : 0 < r)
    (h1930 : r ^ (1 - τ) * C = ρ * (ζ * r ^ (1 - τ)) * K) : C = ρ * ζ * K := by
  have := (Real.rpow_pos_of_pos hr (1 - τ)).ne'
  have h : r ^ (1 - τ) * C = r ^ (1 - τ) * (ρ * ζ * K) := by rw [h1930]; ring
  exact mul_left_cancel₀ this h

/-- The symmetric steady state of the second world of `exercise_19_19_1`
(`μ_j = ζ_j = 1/4`, `ρ_j = 1`, `ε = 2`): for every `τ > 0`, `r_j = 1/2` and
`K_j(t) = e^{g t}`, `g = 4·2^{−τ} − 1`, is a world equilibrium from `K_j(0) = 1`. -/
theorem armington_symmetric_world_path {τ : ℝ} :
    ArmingtonWorld 2 (fun _ => 1 / 4) 2 (armingtonAKGrowth (fun _ => 1 / 4) (fun _ => 1) τ)
      (fun _ x => x) (fun _ _ => 1 / 2) (fun _ t => Real.exp ((4 * 2 ^ (-τ) - 1) * t)) := by
  refine ⟨fun _ _ _ => Real.exp_pos _, fun _ _ _ => by norm_num, fun j t _ => ?_,
    fun j t _ => ?_⟩
  · have hE : HasDerivAt (fun s => Real.exp ((4 * 2 ^ (-τ) - 1) * s))
        (Real.exp ((4 * 2 ^ (-τ) - 1) * t) * (4 * 2 ^ (-τ) - 1)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (4 * (2 : ℝ) ^ (-τ) - 1)).exp
    refine hE.congr_deriv ?_
    unfold armingtonAKGrowth
    rw [Real.div_rpow zero_le_one zero_le_two, Real.one_rpow, Real.rpow_neg zero_le_two]
    field_simp
  · simp only [Fin.sum_univ_two]
    have : (1 / 2 : ℝ) ^ ((1 : ℝ) - 2) = 2 := by
      rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]; norm_num
    rw [this]
    ring

/-- Acemoglu, Exercise 19.19(2), MS p. 803, refuted under the text's normalisation (`χ` chosen
so that (19.32) holds for every `τ`): in the second world of `exercise_19_19_1`, raising `τ`
from `1/4` to `1/2` does not raise growth (`g*` falls), and from the same capital stocks
`K_j(0) = 1` (the symmetric steady state for both values of `τ`, with `C_j = ρζK_j`) every
country's discounted log utility `∫_0^T e^{−t} log C_j` is strictly lower at every horizon
`T > 0`. So openness that does not raise growth need not raise world welfare. -/
theorem exercise_19_19_2_printed_false :
    let g := 4 * (2 : ℝ) ^ (-(1 / 4 : ℝ)) - 1
    let g' := 4 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) - 1
    g' < g ∧
      ∀ T : ℝ, 0 < T →
        household_objective 1 0 Real.log (fun t => 1 * (1 / 4) * Real.exp (g' * t)) T <
          household_objective 1 0 Real.log (fun t => 1 * (1 / 4) * Real.exp (g * t)) T := by
  intro g g'
  have hlt : g' < g := (exercise_19_19_1).2.2.2 (1 / 4) (1 / 2) (by norm_num)
  refine ⟨hlt, fun T hT => ?_⟩
  unfold household_objective
  have hlog : ∀ (a t : ℝ), Real.log (1 * (1 / 4) * Real.exp (a * t)) = Real.log (1 / 4) + a * t :=
    fun a t => by
      rw [one_mul, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  simp only [hlog]
  have hc : ∀ a : ℝ, ContinuousOn (fun t => Real.exp (-(1 - 0) * t) *
      (Real.log (1 / 4) + a * t)) (Icc 0 T) := fun a => by fun_prop
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hT
    (hc g') (hc g) (fun t ht => ?_) ⟨T, ⟨hT.le, le_rfl⟩, ?_⟩
  · have : g' * t ≤ g * t := mul_le_mul_of_nonneg_right hlt.le ht.1.le
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  · have : g' * T < g * T := mul_lt_mul_of_pos_right hlt hT
    exact mul_lt_mul_of_pos_left (by linarith) (Real.exp_pos _)

/-- Acemoglu, Exercise 19.20, MS pp. 803–804 (the law of motion): if country `j` saves the
constant fraction `s` of its income, `p^I K̇ = s r K` with `p^I = ζ r^{1−τ}`, capital grows at
`s r^τ/ζ = r^τ/(ζ/s) − 0`: the AK law (19.34) with `ζ/s` in place of `ζ` and `ρ = 0`. -/
theorem exercise_19_20_law {s r K ζ τ : ℝ} (hr : 0 < r) :
    s * (r * K) / (ζ * r ^ (1 - τ)) = K * (r ^ τ / (ζ / s) - 0) := by
  have h := armington_return_investment_units (ζ := ζ) (τ := τ) hr
  rw [sub_zero, div_div_eq_mul_div]
  calc s * (r * K) / (ζ * r ^ (1 - τ)) = s * K * (r / (ζ * r ^ (1 - τ))) := by ring
    _ = _ := by rw [h]; ring

/-- Acemoglu, Exercise 19.20, MS pp. 803–804 (corrected): with constant saving rates
`s_j > 0` and `ε > 1`, there is a unique `g > 0` with
`Σ_j μ_j (ζ_j g/s_j)^{(1−ε)/τ} = 1`; by `armington_ak_steady_state_path` there is then, at every
scale, a steady-state world equilibrium in which every rental rate (terms of trade) is the
constant `(ζ_j g/s_j)^{1/τ} > 0`. -/
theorem exercise_19_20 {J : ℕ} {μ ζ s : Fin J → ℝ} {τ ε : ℝ} (hJ : 0 < J)
    (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hs : ∀ j, 0 < s j) (hτ : 0 < τ) (hε : 1 < ε) :
    ∃! g, (∀ _j : Fin J, (0 : ℝ) < 0 + g) ∧
      armingtonF μ (fun j => ζ j / s j) (fun _ => 0) τ ε g = 1 := by
  exact equation_19_37 hJ hμ (fun j => div_pos (hζ j) (hs j)) hτ hε

/-- Acemoglu, Exercise 19.20, MS pp. 803–804, as printed, for a country `j` (e.g. the highest
saver): in every equilibrium of the constant-saving model, the price of `j`'s goods `r_j(t)`
tends to zero. -/
def exercise_19_20_printed {J : ℕ} (μ ζ s : Fin J → ℝ) (τ ε : ℝ) (j : Fin J) : Prop :=
  ∀ r K : Fin J → ℝ → ℝ,
    ArmingtonWorld J μ ε (armingtonAKGrowth (fun i => ζ i / s i) (fun _ : Fin J => (0 : ℝ)) τ)
      (fun _ x => x) r K → Tendsto (r j) atTop (𝓝 0)

/-- Acemoglu, Exercise 19.20, refuted: for every admissible world and every country `j` the
steady state of `exercise_19_20` has a constant positive price of `j`'s goods. -/
theorem exercise_19_20_printed_false {J : ℕ} {μ ζ s : Fin J → ℝ} {τ ε : ℝ} (hJ : 0 < J)
    (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hs : ∀ j, 0 < s j) (hτ : 0 < τ) (hε : 1 < ε)
    (j : Fin J) : ¬ exercise_19_20_printed μ ζ s τ ε j := by
  intro h
  have hζ' : ∀ i, 0 < ζ i / s i := fun i => div_pos (hζ i) (hs i)
  obtain ⟨g, hg, hF⟩ := armingtonF_root_exists (ρ := fun _ => 0) hJ hμ hζ' hτ hε
  have hw := armington_ak_steady_state_path hμ hζ' hτ hg hF one_pos
  have hlim := h _ _ hw
  have hpos : 0 < armingtonSteadyRate (fun i => ζ i / s i) (fun _ => 0) τ g j :=
    Real.rpow_pos_of_pos (mul_pos (hζ' j) (hg j)) _
  have := tendsto_nhds_unique tendsto_const_nhds hlim
  linarith

/-- With `ε < 1`, the left side of (19.37) is strictly increasing in `g`. -/
theorem armingtonF_strictMonoOn {J : ℕ} {μ ζ ρ : Fin J → ℝ} {τ ε : ℝ} (hJ : 0 < J)
    (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ) (hε : ε < 1) :
    StrictMonoOn (armingtonF μ ζ ρ τ ε) {g | ∀ j, 0 < ρ j + g} := by
  intro g₁ h₁ g₂ _ hlt
  have he : 0 < (1 - ε) / τ := div_pos (by linarith) hτ
  refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ fun j _ => ?_
  refine mul_lt_mul_of_pos_left ?_ (hμ j)
  exact Real.rpow_lt_rpow (mul_pos (hζ j) (h₁ j)).le
    (mul_lt_mul_of_pos_left (by linarith) (hζ j)) he

/-- Acemoglu, Exercise 19.21, MS p. 804: with `ε < 1`, (i) the steady-state growth rate is the
unique root of (19.37) (the left side is now increasing in `g`); every equilibrium with constant
rates is characterised as in Proposition 19.10 (`armington_ak_steady_state_characterisation`,
which does not use `ε > 1`); and (ii) of two countries that differ only in patience, the more
patient one (lower `ρ_j`) has the lower steady-state income share (19.39). -/
theorem exercise_19_21 {J : ℕ} {μ ζ ρ : Fin J → ℝ} {τ ε : ℝ} (hJ : 0 < J)
    (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ) (hε : ε < 1) :
    (∀ g g', (∀ j, 0 < ρ j + g) → armingtonF μ ζ ρ τ ε g = 1 →
      (∀ j, 0 < ρ j + g') → armingtonF μ ζ ρ τ ε g' = 1 → g = g') ∧
    ∀ g j k, (∀ i, 0 < ρ i + g) → μ j = μ k → ζ j = ζ k → ρ j < ρ k →
      μ j * (ζ j * (ρ j + g)) ^ ((1 - ε) / τ) < μ k * (ζ k * (ρ k + g)) ^ ((1 - ε) / τ) := by
  refine ⟨fun g g' hg hF hg' hF' =>
    (armingtonF_strictMonoOn hJ hμ hζ hτ hε).injOn hg hg' (hF.trans hF'.symm),
    fun g j k hg hμjk hζjk hρ => ?_⟩
  rw [← hμjk, ← hζjk]
  refine mul_lt_mul_of_pos_left ?_ (hμ j)
  exact Real.rpow_lt_rpow (mul_pos (hζ j) (hg j)).le
    (mul_lt_mul_of_pos_left (by linarith) (hζ j)) (div_pos (by linarith) hτ)

/-- Acemoglu, Exercise 19.22(1), MS p. 804: a country whose export revenue from supplying `x`
units of its varieties is `R(x) = A x^{1−1/ε}` (world CES demand, `A = (μ_j τY)^{1/ε}`, the
world taken as given) faces the export price `p(x) = A x^{−1/ε}`, but its marginal revenue is
`(1 − 1/ε)p(x) < p(x)`. The competitive allocation values capital in every use at the
competitive price `p_c = p(x_c)`; a country planner who internalises the terms of trade gains
by halving exports: `R(x_c/2) + p_c(K − x_c/2) > R(x_c) + p_c(K − x_c)`. So the equilibrium in
the text is not the country planners' equilibrium. -/
theorem exercise_19_22_1 {A ε x K : ℝ} (hA : 0 < A) (hε : 1 < ε) (hx : 0 < x) :
    HasDerivAt (fun y => A * y ^ (1 - 1 / ε)) ((1 - 1 / ε) * (A * x ^ (-(1 / ε)))) x ∧
      (1 - 1 / ε) * (A * x ^ (-(1 / ε))) < A * x ^ (-(1 / ε)) ∧
      A * x ^ (1 - 1 / ε) + A * x ^ (-(1 / ε)) * (K - x) <
        A * (x / 2) ^ (1 - 1 / ε) + A * x ^ (-(1 / ε)) * (K - x / 2) := by
  have hε0 : 0 < 1 / ε := by positivity
  have hq1 : 1 - 1 / ε < 1 := by linarith
  have hp : 0 < A * x ^ (-(1 / ε)) := mul_pos hA (Real.rpow_pos_of_pos hx _)
  refine ⟨?_, by nlinarith, ?_⟩
  · have := (Real.hasDerivAt_rpow_const (p := 1 - 1 / ε) (Or.inl hx.ne')).const_mul A
    refine this.congr_deriv ?_
    rw [show 1 - 1 / ε - 1 = -(1 / ε) by ring]
    ring
  · have hxq : x ^ (-(1 / ε)) * x = x ^ (1 - 1 / ε) := by
      rw [show (1 : ℝ) - 1 / ε = -(1 / ε) + 1 by ring, Real.rpow_add hx, Real.rpow_one]
    have hhalf : (x / 2) ^ (1 - 1 / ε) = x ^ (1 - 1 / ε) * (1 / 2) ^ (1 - 1 / ε) := by
      rw [div_eq_mul_one_div x 2, Real.mul_rpow hx.le (by norm_num)]
    have hgt : (1 / 2 : ℝ) ^ (1 : ℝ) < (1 / 2) ^ (1 - 1 / ε) :=
      Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hq1
    rw [Real.rpow_one] at hgt
    have hxpos : 0 < A * x ^ (1 - 1 / ε) := mul_pos hA (Real.rpow_pos_of_pos hx _)
    have key : A * x ^ (1 - 1 / ε) * (1 / 2) < A * x ^ (1 - 1 / ε) * (1 / 2) ^ (1 - 1 / ε) :=
      mul_lt_mul_of_pos_left hgt hxpos
    rw [hhalf]
    have e : A * x ^ (-(1 / ε)) * x = A * x ^ (1 - 1 / ε) := by rw [mul_assoc, hxq]
    nlinarith

/-- Acemoglu, Exercise 19.23(2), MS p. 804 (profits): a variety sold to the world at the
monopoly price `p = εr/(ε−1)` (part (1)) faces CES demand `x = τ Y p^{−ε}` (`P = 1`); its
flow profit is `(p − r)x = τ Y p^{1−ε}/ε`, the per-variety return that free entry equates with
the labour cost `w/η` of creating a variety. -/
theorem exercise_19_23_2_profit {ε r τ Y : ℝ} (hε : 1 < ε) (hr : 0 < r) :
    (ε * r / (ε - 1) - r) * (τ * Y * (ε * r / (ε - 1)) ^ (-ε)) =
      τ * Y * (ε * r / (ε - 1)) ^ (1 - ε) / ε := by
  have hp : 0 < ε * r / (ε - 1) := div_pos (by positivity) (by linarith)
  have e : (ε * r / (ε - 1)) ^ (1 - ε) = ε * r / (ε - 1) * (ε * r / (ε - 1)) ^ (-ε) := by
    rw [show (1 : ℝ) - ε = 1 + -ε by ring, Real.rpow_add hp, Real.rpow_one]
  rw [e]
  have : ε - 1 ≠ 0 := by linarith
  have : ε ≠ 0 := by linarith
  field_simp
  ring

/-- Acemoglu, Exercise 19.23(2), MS p. 804 (labour-market clearing): when creating `Ṅ` new
varieties uses `Ṅ/η` units of labour, labour clearing becomes
`(1−γ)(1−τ) p^C C/w + Ṅ/η = 1` instead of (19.43), i.e. `w = (1−γ)(1−τ) p^C C/(1 − Ṅ/η)`
(labour in final production is `1 − Ṅ/η < 1`). -/
theorem exercise_19_23_2_labour {γ τ E w Nd η : ℝ} (hw : 0 < w) (hη : 0 < η)
    (hN : Nd < η) (hclear : (1 - γ) * (1 - τ) * E / w + Nd / η = 1) :
    w = (1 - γ) * (1 - τ) * E / (1 - Nd / η) := by
  have h1 : 0 < 1 - Nd / η := by rw [sub_pos, div_lt_one hη]; exact hN
  rw [eq_div_iff h1.ne']
  have : (1 - γ) * (1 - τ) * E / w = 1 - Nd / η := by linarith
  rw [← this]
  field_simp

/-- Acemoglu, Exercise 19.23(3), MS p. 804 (the trade balance with endogenous varieties):
country `j` sells `N_j` varieties at `p_j = εr_j/(ε−1)` and the world spends `τY` on
intermediates (CES demand `τY p_j^{−ε}` per variety); if its imports `τY_j` equal its export
revenue `N_j p_j τ Y p_j^{−ε}`, then `Y_j = N_j (ε/(ε−1))^{1−ε} r_j^{1−ε} Y`: the trade balance
(19.33) with `μ_j` replaced by `N_j (ε/(ε−1))^{1−ε}`. So with constant variety counts the
income distribution is (19.39) with these weights (`equation_19_39` applied to
`ArmingtonWorld` with `μ_j = N_j(ε/(ε−1))^{1−ε}`). -/
theorem exercise_19_23_3 {ε r τ Y Yj N : ℝ} (hε : 1 < ε) (hr : 0 < r) (hτ : 0 < τ)
    (hbal : τ * Yj = N * (ε * r / (ε - 1)) * (τ * Y * (ε * r / (ε - 1)) ^ (-ε))) :
    Yj = N * (ε / (ε - 1)) ^ (1 - ε) * r ^ (1 - ε) * Y := by
  have hp : 0 < ε * r / (ε - 1) := div_pos (by positivity) (by linarith)
  have e : (ε * r / (ε - 1)) ^ (1 - ε) = ε * r / (ε - 1) * (ε * r / (ε - 1)) ^ (-ε) := by
    rw [show (1 : ℝ) - ε = 1 + -ε by ring, Real.rpow_add hp, Real.rpow_one]
  have e2 : (ε * r / (ε - 1)) ^ (1 - ε) = (ε / (ε - 1)) ^ (1 - ε) * r ^ (1 - ε) := by
    rw [show ε * r / (ε - 1) = ε / (ε - 1) * r by ring,
      Real.mul_rpow (div_pos (by linarith) (by linarith)).le hr.le]
  have : τ * Yj = τ * (N * (ε / (ε - 1)) ^ (1 - ε) * r ^ (1 - ε) * Y) := by
    rw [hbal, show N * (ε * r / (ε - 1)) * (τ * Y * (ε * r / (ε - 1)) ^ (-ε)) =
      τ * N * Y * (ε * r / (ε - 1) * (ε * r / (ε - 1)) ^ (-ε)) by ring, ← e, e2]
    ring
  exact mul_left_cancel₀ hτ.ne' this

end ArmingtonExercises

end Acemoglu.TradeAndGrowth
