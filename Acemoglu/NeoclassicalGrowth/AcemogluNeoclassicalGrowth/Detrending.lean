/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluNeoclassicalGrowth.SteadyState

/-!
# Technological change, CRRA utility and detrending (Acemoglu §8.6–8.7)

Acemoglu, *Introduction to Modern Economic Growth*, §8.6–8.7, MS pp. 323–330, and
Exercises 8.6, 8.9, 8.13 (1), 8.14.

* `proposition_8_5`: along a path with `r(t) → r*` and consumption growth `ċ/c → g_c ≠ 0`, the
  Euler equation forces `ε_u(c(t)) → (r* − ρ)/g_c`.
* Example 8.1: CRRA has constant relative risk aversion `θ` (`example_8_1_crra`), the `ln`
  limit (`example_8_1_log_limit`), and constant relative risk aversion forces
  `u'(c) = u'(1)c^{−θ}` (`example_8_1_constant_rra`). (8.28)–(8.29), corrected: demands, budget
  exhaustion, optimality and the indirect utility `y^{1−θ}(Σ p_j^{1−σ})^θ/(1 − θ)`
  (`equation_8_28`); the printed formula is refuted (`equation_8_28_printed_false`).
* **Detrending lemma** (`detrend_*`): with CRRA utility and `A(t) = A(0)e^{gt}`, the objective
  (8.30) in normalised consumption `c = c̃/A` is `∫ e^{−dt}u(c)` plus constants, with
  `d = ρ − n − (1 − θ)g`; normalised capital obeys `k̇ = f(k) − c − (n + g + δ)k`; the normalised
  Euler equation is `ċ/c = (r − ρ − θg)/θ`. So the canonical model is Cass's with
  `(d, m) = (ρ − n − (1 − θ)g, n + g + δ)`, `d + m = ρ + δ + θg`; Assumption 4 is `d > 0`, and
  is equivalent to `r* > g + n` (`assumption_4_iff`); (8.32) at the BGP holds iff Assumption 4
  (`equation_8_32`).
* `proposition_8_6`, `proposition_8_7` (= Exercise 8.9): the BGP and the global saddle path of
  normalised capital and consumption (disinvestment allowed, every `k(0) > 0`).
* `example_8_2_x`, `example_8_2_z`: (8.35) and (8.36).
* `section_8_7_patience`: after a fall in `ρ`, normalised consumption falls on impact, then rises
  with capital to a higher steady state.
* Exercises 8.6, 8.13 (1), 8.14 and its missing hypotheses.

Correction (Props 8.6–8.7): with `θ > 1`, Assumption 4 allows `ρ ≤ n`; then the constant
`−1/(1 − θ)` in (8.30) makes the objective diverge (`detrend_objective_constant`), so
Assumption 4′ (`ρ > n`) is also needed, or the constant must be dropped
(`detrend_objective_diverges`, `assumption_4_without_4'`).
-/

namespace Acemoglu.NeoclassicalGrowth

open Set Filter Topology RamseyCassKoopmans AKMM.ContinuousTime

/-- Acemoglu, Proposition 8.5, MS p. 324 (the preference half): if the Euler equation
`ċ/c = (r − ρ)/ε(t)` holds along a path with `r(t) → r*` and `ċ/c → g_c ≠ 0`, then the
elasticity of marginal utility tends to the constant `(r* − ρ)/g_c`. -/
theorem proposition_8_5 {r gc ε : ℝ → ℝ} {rstar g ρ : ℝ} (hg : g ≠ 0)
    (heuler : ∀ t, gc t * ε t = r t - ρ) (hr : Tendsto r atTop (𝓝 rstar))
    (hgc : Tendsto gc atTop (𝓝 g)) : Tendsto ε atTop (𝓝 ((rstar - ρ) / g)) := by
  have h := (hr.sub_const ρ).div hgc hg
  refine h.congr' ?_
  filter_upwards [hgc.eventually_ne hg] with t ht
  simp only [Pi.div_apply]
  rw [← heuler t]
  field_simp

/-- Acemoglu, Example 8.1, MS pp. 324–325: CRRA utility `(c^{1−θ} − 1)/(1 − θ)` has
`u'(c) = c^{−θ}`, constant relative risk aversion `−u''(c)c/u'(c) = θ`, and its elasticity of
marginal utility (the inverse IES) is `θ`. -/
theorem example_8_1_crra {θ c : ℝ} (hθ : θ ≠ 1) (hc : 0 < c) :
    deriv (crraUtility θ) c = c ^ (-θ) ∧
      saddle_elasticity (crraUtility θ) c = θ := by
  have h1 := (continuousHamiltonian_crra_derivs hθ hc).1
  have hev : deriv (crraUtility θ) =ᶠ[𝓝 c] fun x => x ^ (-θ) := by
    filter_upwards [Ioi_mem_nhds hc] with x hx
    exact (continuousHamiltonian_crra_derivs hθ hx).1.deriv
  have h2 : deriv (deriv (crraUtility θ)) c = -θ * c ^ (-θ - 1) := by
    rw [hev.deriv_eq]
    exact (continuousHamiltonian_crra_derivs hθ hc).2.deriv
  refine ⟨h1.deriv, ?_⟩
  unfold saddle_elasticity
  rw [h1.deriv, h2, neg_mul, neg_div]
  exact continuousHamiltonian_crra_relative_risk_aversion hc

/-- Acemoglu, Example 8.1, MS p. 325: `ln c` is the limit of `(c^{1−θ} − 1)/(1 − θ)` as
`θ → 1`. -/
theorem example_8_1_log_limit {c : ℝ} (hc : 0 < c) :
    Tendsto (fun θ => crraUtility θ c) (𝓝[≠] 1) (𝓝 (Real.log c)) := by
  have hd : HasDerivAt (fun s : ℝ => c ^ s) (c ^ (0 : ℝ) * Real.log c) 0 :=
    (Real.hasStrictDerivAt_const_rpow hc 0).hasDerivAt
  rw [Real.rpow_zero, one_mul] at hd
  have hslope := hd.tendsto_slope_zero
  have hmap : Tendsto (fun θ : ℝ => 1 - θ) (𝓝[≠] 1) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun θ : ℝ => 1 - θ) (𝓝 1) (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      exact sub_ne_zero.mpr (Ne.symm hθ)
  refine (hslope.comp hmap).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have h1 : 1 - θ ≠ 0 := sub_ne_zero.mpr (Ne.symm hθ)
  simp only [Function.comp, crraUtility, zero_add, Real.rpow_zero, smul_eq_mul]
  field_simp

/-- Acemoglu, Example 8.1, MS p. 325: integrating constant relative risk aversion. If
`−u''(c)c/u'(c) = θ` on `(0, ∞)` with `u' > 0`, then `u'(c) = u'(1)c^{−θ}`. -/
theorem example_8_1_constant_rra {u : ℝ → ℝ} {θ : ℝ}
    (hu2 : ∀ c, 0 < c → HasDerivAt (deriv u) (deriv (deriv u) c) c)
    (hpos : ∀ c, 0 < c → 0 < deriv u c)
    (hR : ∀ c, 0 < c → -(deriv (deriv u) c) * c / deriv u c = θ) :
    ∀ c, 0 < c → deriv u c = deriv u 1 * c ^ (-θ) := by
  -- `φ(c) = u'(c) c^θ` has zero derivative on `(0, ∞)`
  have hφ : ∀ c, 0 < c → HasDerivAt (fun x => deriv u x * x ^ θ) 0 c := by
    intro c hc
    have h := (hu2 c hc).mul (Real.hasDerivAt_rpow_const (p := θ) (Or.inl hc.ne'))
    convert h using 1
    have hR' := hR c hc
    have hu := hpos c hc
    rw [div_eq_iff hu.ne'] at hR'
    have hsplit : c ^ (θ - 1) * c = c ^ θ := by
      rw [Real.rpow_sub_one hc.ne']; field_simp
    have : deriv (deriv u) c * c ^ θ + deriv u c * (θ * c ^ (θ - 1)) =
        c ^ (θ - 1) * (deriv (deriv u) c * c + θ * deriv u c) := by
      rw [← hsplit]; ring
    rw [this]
    have h0 : deriv (deriv u) c * c + θ * deriv u c = 0 := by linarith
    rw [h0, mul_zero]
  have hconst : ∀ c, 0 < c → deriv u c * c ^ θ = deriv u 1 * 1 ^ θ := by
    intro c hc
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx => (hφ x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hφ x hx).deriv) hc (mem_Ioi.mpr one_pos)
  intro c hc
  have h := hconst c hc
  rw [Real.one_rpow, mul_one] at h
  rw [← h, mul_assoc, ← Real.rpow_add hc]
  simp

/-- **Detrending the objective (8.30).** With per-capita consumption `c̃ = e^{gt}c` (normalised
`c`, `A(0) = 1`), the integrand of (8.30) is `e^{−dt}u(c)` plus a term independent of the plan,
where `u` is CRRA and `d = ρ − n − (1 − θ)g`. -/
theorem detrend_integrand {θ ρ n g c t : ℝ} (hθ : θ ≠ 1) (hc : 0 < c) :
    Real.exp (-(ρ - n) * t) * crraUtility θ (Real.exp (g * t) * c) =
      Real.exp (-(ρ - n - (1 - θ) * g) * t) * crraUtility θ c +
        (Real.exp (-(ρ - n - (1 - θ) * g) * t) - Real.exp (-(ρ - n) * t)) / (1 - θ) := by
  have h1 : 1 - θ ≠ 0 := sub_ne_zero.mpr (Ne.symm hθ)
  have hp : (Real.exp (g * t) * c) ^ (1 - θ) = Real.exp ((1 - θ) * g * t) * c ^ (1 - θ) := by
    rw [Real.mul_rpow (Real.exp_pos _).le hc.le, ← Real.exp_mul]
    ring_nf
  have he : Real.exp (-(ρ - n - (1 - θ) * g) * t) =
      Real.exp (-(ρ - n) * t) * Real.exp ((1 - θ) * g * t) := by
    rw [← Real.exp_add]; ring_nf
  simp only [crraUtility]
  rw [hp, he]
  field_simp
  ring

/-- **Detrending capital.** If aggregate capital obeys `K̇ = AL f(K/(AL)) − C − δK` with
`A(t)L(t) = A₀e^{(g+n)t}` (constant returns), then `k = K/(AL)` and `c = C/(AL)` satisfy
`k̇ = f(k) − c − (n + g + δ)k`. -/
theorem detrend_capital {f K C : ℝ → ℝ} {A₀ g n δ t : ℝ} (hA : 0 < A₀)
    (hK : HasDerivAt K (A₀ * Real.exp ((g + n) * t) * f (K t / (A₀ * Real.exp ((g + n) * t))) -
      C t - δ * K t) t) :
    HasDerivAt (fun s => K s / (A₀ * Real.exp ((g + n) * s)))
      (f (K t / (A₀ * Real.exp ((g + n) * t))) - C t / (A₀ * Real.exp ((g + n) * t)) -
        (n + g + δ) * (K t / (A₀ * Real.exp ((g + n) * t)))) t := by
  have hE : HasDerivAt (fun s => A₀ * Real.exp ((g + n) * s))
      (A₀ * (Real.exp ((g + n) * t) * (g + n))) t := by
    have := ((hasDerivAt_id t).const_mul (g + n)).exp.const_mul A₀
    simpa [mul_comm] using this
  have hpos : A₀ * Real.exp ((g + n) * t) ≠ 0 := (mul_pos hA (Real.exp_pos _)).ne'
  convert hK.div hE hpos using 1
  field_simp
  ring

/-- **Detrending the Euler equation (8.31).** If per-capita consumption `c̃ = A₀e^{gt}c`
satisfies `dc̃/dt = c̃ (r − ρ)/θ`, then normalised consumption satisfies
`ċ = c (r − ρ − θg)/θ`. -/
theorem detrend_euler {c : ℝ → ℝ} {A₀ g θ ρ r t : ℝ} (hA : 0 < A₀) (hθ : θ ≠ 0)
    (h : HasDerivAt (fun s => A₀ * Real.exp (g * s) * c s)
      (A₀ * Real.exp (g * t) * c t * ((r - ρ) / θ)) t) :
    HasDerivAt c (c t * ((r - ρ - θ * g) / θ)) t := by
  have hE : HasDerivAt (fun s => A₀ * Real.exp (g * s))
      (A₀ * (Real.exp (g * t) * g)) t := by
    have := ((hasDerivAt_id t).const_mul g).exp.const_mul A₀
    simpa [mul_comm] using this
  have hpos : A₀ * Real.exp (g * t) ≠ 0 := (mul_pos hA (Real.exp_pos _)).ne'
  have hd := h.div hE hpos
  have hfun : ((fun s => A₀ * Real.exp (g * s) * c s) / fun s => A₀ * Real.exp (g * s)) = c := by
    funext s
    have : A₀ * Real.exp (g * s) ≠ 0 := (mul_pos hA (Real.exp_pos _)).ne'
    simp only [Pi.div_apply]
    field_simp
  rw [hfun] at hd
  convert hd using 1
  field_simp

/-- Acemoglu, Assumption 4, MS p. 327: `ρ − n > (1 − θ)g` is equivalent to `r* > g + n` with
`r* = ρ + θg` the BGP interest rate; it is `d > 0` for the detrended discount rate. -/
theorem assumption_4_iff {ρ n θ g : ℝ} :
    ρ - n > (1 - θ) * g ↔ ρ + θ * g > g + n := by
  constructor <;> intro h <;> linarith

/-- Acemoglu, MS p. 328: Assumption 4 strengthens Assumption 4′ when `θ < 1` (and `g ≥ 0`). -/
theorem assumption_4_strengthens {ρ n θ g : ℝ} (hθ : θ < 1) (hg : 0 ≤ g)
    (h4 : ρ - n > (1 - θ) * g) : ρ > n := by
  nlinarith

/-- Correction to Propositions 8.6–8.7: when `θ > 1` and `ρ ≤ n`, (8.30) diverges to `+∞`
for every per-capita consumption path with `c̃^{1−θ} ≤ 1/2` (e.g. every path with
`c̃ ≥ 2^{1/(θ−1)}`, which a growing path eventually is), because of the constant
`−1/(1 − θ)`: the integrand is at least `1/(2(θ − 1))`. -/
theorem detrend_objective_diverges {θ ρ n : ℝ} (hθ : 1 < θ) (hρn : ρ ≤ n) {c : ℝ → ℝ}
    (hc : ∀ t, 0 ≤ t → 0 < c t) (hcc : ContinuousOn c (Ici 0))
    (hhalf : ∀ t, 0 ≤ t → c t ^ (1 - θ) ≤ 1 / 2) :
    Tendsto (fun T => ∫ t in (0 : ℝ)..T, Real.exp (-(ρ - n) * t) * crraUtility θ (c t)) atTop
      atTop := by
  have hθ1 : 0 < θ - 1 := by linarith
  have hlow : ∀ t, 0 ≤ t →
      1 / (2 * (θ - 1)) ≤ Real.exp (-(ρ - n) * t) * crraUtility θ (c t) := by
    intro t ht
    have he : 1 ≤ Real.exp (-(ρ - n) * t) := Real.one_le_exp (by nlinarith)
    have e : crraUtility θ (c t) = (1 - c t ^ (1 - θ)) / (θ - 1) := by
      have h1 : 1 - θ ≠ 0 := by linarith
      simp only [crraUtility]
      field_simp
      ring
    have hu : 1 / (2 * (θ - 1)) ≤ crraUtility θ (c t) := by
      rw [e, div_le_div_iff₀ (by positivity) hθ1]
      nlinarith [hhalf t ht]
    have hu0 : 0 ≤ 1 / (2 * (θ - 1)) := by positivity
    nlinarith
  have hcont : ContinuousOn (fun t => Real.exp (-(ρ - n) * t) * crraUtility θ (c t)) (Ici 0) := by
    have hp : ContinuousOn (fun t => c t ^ (1 - θ)) (Ici 0) :=
      hcc.rpow_const fun t ht => Or.inl (hc t ht).ne'
    have : ContinuousOn (fun t => crraUtility θ (c t)) (Ici 0) := by
      simp only [crraUtility]
      exact (hp.sub continuousOn_const).div_const _
    exact (Continuous.continuousOn (by fun_prop)).mul this
  have hbound : ∀ T, 0 ≤ T → T * (1 / (2 * (θ - 1))) ≤
      ∫ t in (0 : ℝ)..T, Real.exp (-(ρ - n) * t) * crraUtility θ (c t) := by
    intro T hT
    have h := intervalIntegral.integral_mono_on hT
      (intervalIntegrable_const (μ := MeasureTheory.volume) (c := 1 / (2 * (θ - 1))))
      ((hcont.mono fun t ht => (mem_Icc.mp (by simpa [hT] using ht)).1).intervalIntegrable)
      fun t ht => hlow t ht.1
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
    exact h
  refine tendsto_atTop_mono' _ ?_ (tendsto_id.atTop_mul_const (by positivity : (0 : ℝ) <
    1 / (2 * (θ - 1))))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  exact hbound T hT

/-- The parameters of the correction: `θ = 2`, `g = 1`, `ρ = n = 0` satisfy Assumption 4
(`ρ − n > (1 − θ)g`) but not Assumption 4′ (`ρ > n`). -/
theorem assumption_4_without_4' :
    (0 : ℝ) - 0 > (1 - 2) * 1 ∧ ¬ ((0 : ℝ) > 0) := by norm_num

/-- CRRA: `−u'(c)/u''(c) = c/θ`. -/
theorem detrend_crra_ratio {θ c : ℝ} (hθ : 0 < θ) (hθ1 : θ ≠ 1) (hc : 0 < c) :
    -(deriv (crraUtility θ) c) / deriv (deriv (crraUtility θ)) c = c / θ := by
  have hev : deriv (crraUtility θ) =ᶠ[𝓝 c] fun x => x ^ (-θ) := by
    filter_upwards [Ioi_mem_nhds hc] with x hx
    exact (continuousHamiltonian_crra_derivs hθ1 hx).1.deriv
  have h2 : deriv (deriv (crraUtility θ)) c = -θ * c ^ (-θ - 1) := by
    rw [hev.deriv_eq]
    exact (continuousHamiltonian_crra_derivs hθ1 hc).2.deriv
  rw [(continuousHamiltonian_crra_derivs hθ1 hc).1.deriv, h2]
  have hsplit : c ^ (-θ - 1) * c = c ^ (-θ) := by
    rw [Real.rpow_sub_one hc.ne']; field_simp
  have hp := Real.rpow_pos_of_pos hc (-θ - 1)
  rw [← hsplit]
  field_simp

/-- Acemoglu, Proposition 8.6, MS p. 328. The canonical model (labour-augmenting progress at
rate `g`, CRRA (8.30)), detrended to Cass's model with `(d, m) = (ρ − n − (1 − θ)g, n + g + δ)`;
`P` contains Assumption 4 (`d > 0`) and Assumptions 1–3. Then (8.33) `f'(k*) = ρ + δ + θg` has
a unique positive solution; (8.34) `c* = f(k*) − (n + g + δ)k* > 0`; the BGP (constant
normalised capital and consumption) solves the normalised system with the transversality
condition (8.32) and is the only constant solution; along it per-capita consumption
`A₀e^{gt}c*` and output per capita `A₀e^{gt}f(k*)` grow at the rate `g`. -/
theorem proposition_8_6 {f : ℝ → ℝ} {θ ρ n g δ A₀ : ℝ}
    (P : CassPrimitives f (crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ)) :
    (∃! k : ℝ, 0 < k ∧ deriv f k = ρ + δ + θ * g) ∧
    deriv f (cassSteady P) = ρ + δ + θ * g ∧
    cassSteadyConsumption P = f (cassSteady P) - (n + g + δ) * cassSteady P ∧
    0 < cassSteadyConsumption P ∧
    AKMM.ContinuousTime.ramseyPhaseSolution f (crraUtility θ) (ρ - n - (1 - θ) * g)
      (n + g + δ) (fun _ => cassSteady P) (fun _ => cassSteadyConsumption P)
      (fun t => Real.exp (-(ρ - n - (1 - θ) * g) * t) *
        deriv (crraUtility θ) (cassSteadyConsumption P)) ∧
    Tendsto (fun T => Real.exp (-(ρ - n - (1 - θ) * g) * T) *
      deriv (crraUtility θ) (cassSteadyConsumption P) * cassSteady P) atTop (𝓝 0) ∧
    (∀ kbar cbar : ℝ, ∀ μ : ℝ → ℝ, 0 < kbar → 0 < cbar →
      AKMM.ContinuousTime.ramseyPhaseSolution f (crraUtility θ) (ρ - n - (1 - θ) * g)
        (n + g + δ) (fun _ => kbar) (fun _ => cbar) μ →
        kbar = cassSteady P ∧ cbar = cassSteadyConsumption P) ∧
    (∀ t, HasDerivAt (fun s => A₀ * Real.exp (g * s) * cassSteadyConsumption P)
      (g * (A₀ * Real.exp (g * t) * cassSteadyConsumption P)) t) ∧
    (∀ t, HasDerivAt (fun s => A₀ * Real.exp (g * s) * f (cassSteady P))
      (g * (A₀ * Real.exp (g * t) * f (cassSteady P))) t) := by
  have hks := cassSteady_spec P
  have hrd : ρ - n - (1 - θ) * g + (n + g + δ) = ρ + δ + θ * g := by ring
  obtain ⟨hsol, htvc⟩ := steady_solution_const P
  have hgrow : ∀ (x t : ℝ), HasDerivAt (fun s => A₀ * Real.exp (g * s) * x)
      (g * (A₀ * Real.exp (g * t) * x)) t := fun x t => by
    have := (((hasDerivAt_id t).const_mul g).exp.const_mul A₀).mul_const x
    simp only [id] at this
    convert this using 1
    ring
  refine ⟨?_, by rw [hks.2, hrd], rfl, cassSteadyConsumption_pos P, hsol, htvc,
    fun kbar cbar μ hk hc hs => steady_constant_solution P hk hc hs, hgrow _, hgrow _⟩
  have h := P.existsUnique_steady
  rwa [hrd] at h

/-- Acemoglu, Proposition 8.7, MS p. 328 (Exercise 8.9), with disinvestment allowed and from
every `k(0) > 0`: there is a unique path of normalised capital and consumption solving
`k̇ = f(k) − c − (n + g + δ)k`, `ċ/c = (f'(k) − δ − ρ − θg)/θ` with the transversality
condition (8.32) (equivalently, converging to the BGP); it is catching-up optimal for the
detrended problem, and `k ↑ k*`, `c ↑ c*` if `k(0) < k*`, `k ↓ k*`, `c ↓ c*` if `k(0) > k*`
(the book prints "`c(t) ↓ k*`"). -/
theorem proposition_8_7 {f : ℝ → ℝ} {θ ρ n g δ k0 : ℝ} (hθ : 0 < θ) (hθ1 : θ ≠ 1)
    (P : CassPrimitives f (crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ)) (hk0 : 0 < k0) :
    ∃ k c μ : ℝ → ℝ, k 0 = k0 ∧
      AKMM.ContinuousTime.ramseyPhaseSolution f (crraUtility θ) (ρ - n - (1 - θ) * g)
        (n + g + δ) k c μ ∧
      (∀ t, 0 ≤ t → 0 < k t) ∧
      (∀ t, 0 < t → HasDerivAt c (c t * ((deriv f (k t) - δ - ρ - θ * g) / θ)) t) ∧
      Tendsto (fun T => Real.exp (-(ρ - n - (1 - θ) * g) * T) * deriv (crraUtility θ) (c T) *
        k T) atTop (𝓝 0) ∧
      Tendsto k atTop (𝓝 (cassSteady P)) ∧ Tendsto c atTop (𝓝 (cassSteadyConsumption P)) ∧
      (k0 < cassSteady P → StrictMonoOn k (Ici 0) ∧ StrictMonoOn c (Ici 0)) ∧
      (cassSteady P < k0 → StrictAntiOn k (Ici 0) ∧ StrictAntiOn c (Ici 0)) ∧
      saddle_CatchingUp f (crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ) k0 c ∧
      ∀ k' c' μ' : ℝ → ℝ, AKMM.ContinuousTime.ramseyPhaseSolution f (crraUtility θ)
        (ρ - n - (1 - θ) * g) (n + g + δ) k' c' μ' → (∀ t, 0 ≤ t → 0 < k' t) → k' 0 = k0 →
        (Tendsto (fun T => Real.exp (-(ρ - n - (1 - θ) * g) * T) *
            deriv (crraUtility θ) (c' T) * k' T) atTop (𝓝 0) ∨
          (Tendsto k' atTop (𝓝 (cassSteady P)) ∧
            Tendsto c' atTop (𝓝 (cassSteadyConsumption P)))) →
        ∀ t, 0 ≤ t → k' t = k t ∧ c' t = c t := by
  obtain ⟨k, c, μ, h0, hsol, hk, htvc, hlim, hclim, hmono, hanti, -, heul, -⟩ :=
    saddle_exists P (saddle_crra_uprime_tendsto hθ hθ1) hk0
  have hopt := saddle_catchingUp_of_solution P hsol hk htvc
  rw [h0] at hopt
  refine ⟨k, c, μ, h0, hsol, hk, fun t ht => ?_, htvc, hlim, hclim, hmono, hanti, hopt,
    fun k' c' μ' hsol' hk' h0' htv => saddle_unique P hsol hk htvc hsol' hk' (h0'.trans h0.symm)
      htv⟩
  have h := heul t ht
  rw [detrend_crra_ratio hθ hθ1 (hsol.1 t ht.le)] at h
  convert h using 1
  field_simp
  ring

/-- Acemoglu, Exercise 8.9, MS p. 339: Proposition 8.7 (`proposition_8_7`): from every
`k(0) > 0` the normalised capital stock converges monotonically to `k*`. -/
theorem exercise_8_9 {f : ℝ → ℝ} {θ ρ n g δ k0 : ℝ} (hθ : 0 < θ) (hθ1 : θ ≠ 1)
    (P : CassPrimitives f (crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ)) (hk0 : 0 < k0) :
    ∃ k c μ : ℝ → ℝ, k 0 = k0 ∧
      AKMM.ContinuousTime.ramseyPhaseSolution f (crraUtility θ) (ρ - n - (1 - θ) * g)
        (n + g + δ) k c μ ∧
      Tendsto k atTop (𝓝 (cassSteady P)) ∧
      (k0 < cassSteady P → StrictMonoOn k (Ici 0)) ∧
      (cassSteady P < k0 → StrictAntiOn k (Ici 0)) := by
  obtain ⟨k, c, μ, h0, hsol, -, -, -, hlim, -, hmono, hanti, -⟩ := proposition_8_7 hθ hθ1 P hk0
  exact ⟨k, c, μ, h0, hsol, hlim, fun h => (hmono h).1, fun h => (hanti h).1⟩

/-- Acemoglu, Example 8.2, (8.35), MS p. 329: with `f(k) = k^α` and
`k̇ = k^α − (δ + g + n)k − c`, the variable `x = k^{α−1}` satisfies
`ẋ/x = −(1 − α)(x − δ − g − n − z)` with `z = c/k`. -/
theorem example_8_2_x {k c : ℝ → ℝ} {α δ g n t : ℝ} (hk : 0 < k t)
    (hkd : HasDerivAt k (k t ^ α - (δ + g + n) * k t - c t) t) :
    HasDerivAt (fun s => k s ^ (α - 1))
      (k t ^ (α - 1) * (-(1 - α) * (k t ^ (α - 1) - δ - g - n - c t / k t))) t := by
  have h := hkd.rpow_const (p := α - 1) (Or.inl hk.ne')
  convert h using 1
  have e1 : k t ^ α = k t ^ (α - 1) * k t := by
    rw [Real.rpow_sub_one hk.ne']; field_simp
  have e2 : k t ^ (α - 1 - 1) * k t = k t ^ (α - 1) := by
    rw [Real.rpow_sub_one hk.ne' (α - 1)]; field_simp
  rw [e1, ← e2]
  field_simp
  ring

/-- Acemoglu, Example 8.2, (8.36), MS p. 329: with the Euler equation
`ċ/c = (αk^{α−1} − δ − ρ − θg)/θ`, `z = c/k` satisfies
`ż/z = ((α − θ)x − (1 − θ)δ + θn)/θ − ρ/θ + z` (as printed: the survey's check confirms it). -/
theorem example_8_2_z {k c : ℝ → ℝ} {α δ g n ρ θ t : ℝ} (hk : 0 < k t) (hθ : θ ≠ 0)
    (hkd : HasDerivAt k (k t ^ α - (δ + g + n) * k t - c t) t)
    (hcd : HasDerivAt c (c t * ((α * k t ^ (α - 1) - δ - ρ - θ * g) / θ)) t) :
    HasDerivAt (fun s => c s / k s)
      (c t / k t * (((α - θ) * k t ^ (α - 1) - (1 - θ) * δ + θ * n) / θ - ρ / θ +
        c t / k t)) t := by
  have h := hcd.div hkd hk.ne'
  convert h using 1
  have e1 : k t ^ α = k t ^ (α - 1) * k t := by
    rw [Real.rpow_sub_one hk.ne']; field_simp
  rw [e1]
  field_simp
  ring

/-- Acemoglu, §8.7, MS pp. 329–330, Figure 8.2: an unanticipated permanent fall in the discount
rate from `ρ` to `ρ' < ρ`, starting at the old BGP `k*`. In the detrended model a fall in `ρ` is a
fall in `d` at fixed `m` (EconomicGrowth's `patience_rise`). The new equilibrium path (a solution
with the transversality condition, unique by `saddle_unique`) has: `k** > k*`; normalised
consumption jumps down below `c*` on impact, then rises strictly with capital to `c** > c*`. -/
theorem section_8_7_patience {f u : ℝ → ℝ} {θ ρ ρ' n g δ : ℝ}
    (P₁ : CassPrimitives f u (ρ - n - (1 - θ) * g) (n + g + δ))
    (P₂ : CassPrimitives f u (ρ' - n - (1 - θ) * g) (n + g + δ)) (hρ : ρ' < ρ) :
    cassSteady P₁ < cassSteady P₂ ∧ cassSteadyConsumption P₁ < cassSteadyConsumption P₂ ∧
    ∃ k c μ : ℝ → ℝ, k 0 = cassSteady P₁ ∧
      AKMM.ContinuousTime.ramseyPhaseSolution f u (ρ' - n - (1 - θ) * g) (n + g + δ) k c μ ∧
      (∀ t, 0 ≤ t → 0 < k t) ∧
      Tendsto (fun T => Real.exp (-(ρ' - n - (1 - θ) * g) * T) * deriv u (c T) * k T) atTop
        (𝓝 0) ∧
      c 0 < cassSteadyConsumption P₁ ∧
      StrictMonoOn k (Ici 0) ∧ StrictMonoOn c (Ici 0) ∧
      Tendsto k atTop (𝓝 (cassSteady P₂)) ∧ Tendsto c atTop (𝓝 (cassSteadyConsumption P₂)) := by
  have hks1 := (cassSteady_spec P₁).1
  obtain ⟨hlt0, -⟩ := steady_strictAnti_discount P₂ P₁ (by linarith)
  obtain ⟨a, q, h0, hc, hint, -⟩ := ramseySaddle_path P₂ hks1 hlt0.le
  obtain ⟨-, -, -, h9A1, h9A2, htvc, -⟩ := ramseySaddle_of_interior P₂ hc hint
  obtain ⟨hlt, hmono, hcmono, himpact, hclt, hk, hcon⟩ :=
    patience_rise P₁ P₂ (by linarith) hc h0
  exact ⟨hlt, hclt, a.capital, a.consumption, fun s => discount (ρ' - n - (1 - θ) * g) s * q s,
    h0, ⟨a.consumption_pos, a.consumption_continuous, fun t ht => a.hasDerivAt_capital' ht,
      h9A1, h9A2⟩, hc.capital_pos, htvc, himpact, hmono, hcmono, hk, hcon⟩

/-- Acemoglu, Exercise 8.6, MS p. 338: without technological progress `k*` does not depend on
the curvature of utility (`f'(k*) = ρ + δ` for any `θ`), but with `g > 0` it does:
`f'(k*) = ρ + δ + θg`, so a higher `θ` (lower IES) gives strictly lower `k*`. -/
theorem exercise_8_6 {f : ℝ → ℝ} {θ₁ θ₂ ρ n g δ : ℝ}
    (P₁ : CassPrimitives f (crraUtility θ₁) (ρ - n - (1 - θ₁) * g) (n + g + δ))
    (P₂ : CassPrimitives f (crraUtility θ₂) (ρ - n - (1 - θ₂) * g) (n + g + δ)) :
    (g = 0 → cassSteady P₁ = cassSteady P₂) ∧
    (0 < g → θ₁ < θ₂ → cassSteady P₂ < cassSteady P₁) := by
  constructor
  · intro hg
    subst hg
    refine (cassSteady_eq P₂ (cassSteady_spec P₁).1 ?_).symm
    rw [(cassSteady_spec P₁).2]
    ring
  · intro hg hθ
    rw [cassSteady_eq_marginalInverse P₁ P₂, cassSteady_eq_marginalInverse P₁ P₁]
    exact marginalInverse_strictAnti P₁ (add_pos P₁.d_pos P₁.m_pos)
      (add_pos P₂.d_pos P₂.m_pos) (by nlinarith)

/-- Acemoglu, Exercise 8.13 (1), MS p. 340, the parts that are determinate: after a rise in the
growth rate `g < g'` (with `θ > 0`), the normalised steady-state capital falls,
`f'(k*) = ρ + δ + θg` rising; from the old BGP the new equilibrium path has normalised capital
and consumption falling strictly to the new BGP. (Whether consumption rises or falls on impact
is not determined by the book's assumptions; not formalised.) -/
theorem exercise_8_13 {f u : ℝ → ℝ} {θ ρ n g g' δ : ℝ} (hθ : 0 < θ) (hg : g < g')
    (P₁ : CassPrimitives f u (ρ - n - (1 - θ) * g) (n + g + δ))
    (P₂ : CassPrimitives f u (ρ - n - (1 - θ) * g') (n + g' + δ))
    (hu : Tendsto (deriv u) atTop (𝓝 0)) :
    cassSteady P₂ < cassSteady P₁ ∧
    ∃ k c μ : ℝ → ℝ, k 0 = cassSteady P₁ ∧
      AKMM.ContinuousTime.ramseyPhaseSolution f u (ρ - n - (1 - θ) * g') (n + g' + δ) k c μ ∧
      Tendsto (fun T => Real.exp (-(ρ - n - (1 - θ) * g') * T) * deriv u (c T) * k T) atTop
        (𝓝 0) ∧
      StrictAntiOn k (Ici 0) ∧ StrictAntiOn c (Ici 0) ∧
      Tendsto k atTop (𝓝 (cassSteady P₂)) ∧ Tendsto c atTop (𝓝 (cassSteadyConsumption P₂)) := by
  have hlt : cassSteady P₂ < cassSteady P₁ := by
    rw [cassSteady_eq_marginalInverse P₁ P₂, cassSteady_eq_marginalInverse P₁ P₁]
    exact marginalInverse_strictAnti P₁ (add_pos P₁.d_pos P₁.m_pos)
      (add_pos P₂.d_pos P₂.m_pos) (by nlinarith)
  obtain ⟨k, c, μ, h0, hsol, -, htvc, hlim, hclim, -, hanti, -⟩ :=
    saddle_exists P₂ hu (cassSteady_spec P₁).1
  obtain ⟨hka, hca⟩ := hanti hlt
  exact ⟨hlt, k, c, μ, h0, hsol, htvc, hka, hca, hlim, hclim⟩

/-- Acemoglu, Exercise 8.14, MS p. 340, corrected: `θ > 1` gives Assumption 4
(`ρ − n > (1 − θ)g`, hence the transversality condition at the BGP) when `g ≥ 0` and
`ρ > n`. -/
theorem exercise_8_14 {θ ρ n g : ℝ} (hθ : 1 < θ) (hg : 0 ≤ g) (hρn : n < ρ) :
    ρ - n > (1 - θ) * g := by
  nlinarith

/-- Acemoglu, Exercise 8.14 as printed ("`θ > 1` ensures that the transversality condition is
always satisfied") is false without `ρ > n`: `θ = 2`, `g = 0`, `ρ = n` violates Assumption 4. -/
theorem exercise_8_14_printed_false :
    ¬ ∀ θ ρ n g : ℝ, 1 < θ → ρ - n > (1 - θ) * g := by
  intro h
  have := h 2 0 0 0 (by norm_num)
  norm_num at this

/-- Exercise 8.14: nor without `g ≥ 0`: `θ = 2`, `g = −1`, `ρ − n = 1/2` violates
Assumption 4. -/
theorem exercise_8_14_needs_growth :
    ¬ ∀ θ ρ n g : ℝ, 1 < θ → n < ρ → ρ - n > (1 - θ) * g := by
  intro h
  have := h 2 (1 / 2) 0 (-1) (by norm_num) (by norm_num)
  norm_num at this

/-- The tangent-line inequality for `c^{1−θ}/(1 − θ)`: `φ(c) ≤ φ(x) + x^{−θ}(c − x)`. -/
theorem detrend_crra_tangent {θ c x : ℝ} (hθ : 0 < θ) (hθ1 : θ ≠ 1) (hc : 0 < c) (hx : 0 < x) :
    c ^ (1 - θ) / (1 - θ) ≤ x ^ (1 - θ) / (1 - θ) + x ^ (-θ) * (c - x) := by
  have h1 : 1 - θ ≠ 0 := sub_ne_zero.mpr (Ne.symm hθ1)
  have hu : crraUtility θ = fun y : ℝ => 1 / (1 - θ) * y ^ (1 - θ) + -(1 / (1 - θ)) := by
    funext y; simp only [crraUtility]; ring
  obtain ⟨-, -, -, -, -, -, -, -, hconc⟩ :=
    ramseySaddle_power_props (1 / (1 - θ)) (-(1 / (1 - θ))) (1 - θ)
      (by rw [one_div, inv_mul_cancel₀ h1]; exact one_pos) (by linarith)
  rw [← hu] at hconc
  have hs := RamseyCassKoopmans.concave_support hconc.concaveOn (mem_Ioi.mpr hx)
    (mem_Ioi.mpr hc) (continuousHamiltonian_crra_derivs hθ1 hx).1
  simp only [crraUtility] at hs
  have e : (c ^ (1 - θ) - 1) / (1 - θ) - (x ^ (1 - θ) - 1) / (1 - θ) =
      c ^ (1 - θ) / (1 - θ) - x ^ (1 - θ) / (1 - θ) := by ring
  linarith

/-- Acemoglu, (8.28)–(8.29), MS p. 325, corrected. With `θ > 0`, `θ ≠ 1`, `σ = 1/θ`, prices
`p > 0` and income `y > 0`, the demands `x_j = y p_j^{−σ}/Σᵢ pᵢ^{1−σ}` exhaust the budget, maximise
`Σ c_j^{1−θ}/(1 − θ)` over all positive bundles with `Σ p_j c_j ≤ y`, and the maximum (the
indirect utility) is `v(p, y) = y^{1−θ} (Σ p_j^{1−σ})^{θ}/(1 − θ)`. -/
theorem equation_8_28 {N : ℕ} {θ y : ℝ} (hθ : 0 < θ) (hθ1 : θ ≠ 1) (hy : 0 < y)
    (p : Fin N → ℝ) (hp : ∀ j, 0 < p j) (hN : 0 < N) :
    let S := ∑ j, p j ^ (1 - 1 / θ)
    let x : Fin N → ℝ := fun j => y * p j ^ (-(1 / θ)) / S
    (∑ j, p j * x j = y) ∧
    (∑ j, x j ^ (1 - θ) / (1 - θ) = y ^ (1 - θ) * S ^ θ / (1 - θ)) ∧
    ∀ c : Fin N → ℝ, (∀ j, 0 < c j) → ∑ j, p j * c j ≤ y →
      ∑ j, c j ^ (1 - θ) / (1 - θ) ≤ ∑ j, x j ^ (1 - θ) / (1 - θ) := by
  intro S x
  have h1 : 1 - θ ≠ 0 := sub_ne_zero.mpr (Ne.symm hθ1)
  have hS : 0 < S := Finset.sum_pos (fun j _ => Real.rpow_pos_of_pos (hp j) _)
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
  have hx : ∀ j, 0 < x j := fun j =>
    div_pos (mul_pos hy (Real.rpow_pos_of_pos (hp j) _)) hS
  have hpx : ∀ j, p j * x j = y / S * p j ^ (1 - 1 / θ) := by
    intro j
    simp only [x]
    rw [Real.rpow_sub (hp j), Real.rpow_one, Real.rpow_neg (hp j).le]
    field_simp
  -- `x_j^{−θ} = (y/S)^{−θ} p_j`
  have hxθ : ∀ j, x j ^ (-θ) = (y / S) ^ (-θ) * p j := by
    intro j
    have e : x j = y / S * p j ^ (-(1 / θ)) := by simp only [x]; ring
    rw [e, Real.mul_rpow (div_pos hy hS).le (Real.rpow_pos_of_pos (hp j) _).le,
      ← Real.rpow_mul (hp j).le]
    congr 1
    rw [show -(1 / θ) * -θ = 1 by field_simp, Real.rpow_one]
  -- `x_j^{1−θ} = (y/S)^{1−θ} p_j^{1−σ}`
  have hx1θ : ∀ j, x j ^ (1 - θ) = (y / S) ^ (1 - θ) * p j ^ (1 - 1 / θ) := by
    intro j
    have e : x j = y / S * p j ^ (-(1 / θ)) := by simp only [x]; ring
    rw [e, Real.mul_rpow (div_pos hy hS).le (Real.rpow_pos_of_pos (hp j) _).le,
      ← Real.rpow_mul (hp j).le]
    congr 2
    field_simp
    ring
  have hSdef : S = ∑ j, p j ^ (1 - 1 / θ) := rfl
  clear_value x S
  refine ⟨?_, ?_, fun c hc hbud => ?_⟩
  · rw [Finset.sum_congr rfl fun j _ => hpx j, ← Finset.mul_sum, ← hSdef]
    field_simp
  · rw [Finset.sum_congr rfl fun j _ => by rw [hx1θ j], ← Finset.sum_div, ← Finset.mul_sum,
      ← hSdef]
    congr 1
    rw [Real.div_rpow hy.le hS.le, Real.rpow_sub hS, Real.rpow_one]
    field_simp
  · have htan : ∀ j, c j ^ (1 - θ) / (1 - θ) ≤
        x j ^ (1 - θ) / (1 - θ) + (y / S) ^ (-θ) * (p j * c j - p j * x j) := by
      intro j
      have := detrend_crra_tangent hθ hθ1 (hc j) (hx j)
      rw [hxθ j] at this
      linarith
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => htan j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun j _ => hpx j, ← Finset.mul_sum, ← hSdef] at hsum
    have hlam : 0 ≤ (y / S) ^ (-θ) := (Real.rpow_pos_of_pos (div_pos hy hS) _).le
    have hb : ∑ j, p j * c j - y / S * S ≤ 0 := by
      have : y / S * S = y := by field_simp
      linarith
    have := mul_nonpos_of_nonneg_of_nonpos hlam hb
    linarith

/-- Acemoglu, MS p. 325, the indirect utility **as printed**,
`v = y^{(σ−1)/σ}/[Σ p_j^{1−σ}]^{1/σ}`, is false: it is always positive, while for `θ > 1`
every bundle has negative utility `Σ c_j^{1−θ}/(1 − θ) < 0`, so the maximum (`equation_8_28`)
is negative. (The price term belongs in the numerator and the factor `1/(1 − θ)` is missing.) -/
theorem equation_8_28_printed_false {N : ℕ} {θ y : ℝ} (hθ : 1 < θ) (hy : 0 < y)
    (p : Fin N → ℝ) (hp : ∀ j, 0 < p j) (hN : 0 < N) :
    let σ := 1 / θ
    let S := ∑ j, p j ^ (1 - σ)
    y ^ (1 - θ) * S ^ θ / (1 - θ) < 0 ∧ 0 < y ^ ((σ - 1) / σ) / S ^ (1 / σ) := by
  intro σ S
  have hS : 0 < S := Finset.sum_pos (fun j _ => Real.rpow_pos_of_pos (hp j) _)
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
  exact ⟨div_neg_of_pos_of_neg (mul_pos (Real.rpow_pos_of_pos hy _)
    (Real.rpow_pos_of_pos hS _)) (by linarith),
    div_pos (Real.rpow_pos_of_pos hy _) (Real.rpow_pos_of_pos hS _)⟩

/-- Acemoglu, (8.32) at the BGP, MS p. 327: with `f'(k*) = ρ + δ + θg` the transversality
condition reads `k* exp(−(ρ − (1 − θ)g − n)t) → 0`, which holds iff `ρ − n > (1 − θ)g`
(Assumption 4). -/
theorem equation_8_32 {ρ n θ g ks : ℝ} (hks : 0 < ks) :
    Tendsto (fun t => ks * Real.exp (-(ρ - (1 - θ) * g - n) * t)) atTop (𝓝 0) ↔
      ρ - n > (1 - θ) * g := by
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have hge : ∀ t : ℝ, 0 ≤ t → ks ≤ ks * Real.exp (-(ρ - (1 - θ) * g - n) * t) := by
      intro t ht
      have : 1 ≤ Real.exp (-(ρ - (1 - θ) * g - n) * t) := Real.one_le_exp (by nlinarith)
      nlinarith
    have hlim : ks ≤ 0 := ge_of_tendsto h (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hge t ht)
    linarith
  · intro h
    have := (saddle_exp_tendsto_zero (a := -(ρ - (1 - θ) * g - n)) (by linarith)).const_mul ks
    simpa using this

end Acemoglu.NeoclassicalGrowth
