# Source map: Acemoglu Chapter 8

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 8, "The Neoclassical Growth Model", MS pp. 309–344. Pages are
the manuscript's printed pages ("MS p."). Lean names are relative to `Acemoglu.NeoclassicalGrowth`;
names from other projects are qualified. The dictionary to this repository's Cass library is
`(d, m) = (ρ − n, n + δ)`. Departures from the book are in [corrections](corrections.md).

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| Assumption 3, p. 309 | `u` strictly increasing, concave, C², Inada | used as hypotheses (`ConcaveOn (Ioi 0)`, `u' > 0`); "concave" too weak for (8.14): `assumption_3_printed`, `assumption_3_printed_false` (helpers `household_flatU`, `household_flatU'`, `household_flatU''`, `household_flatU_derivs`, `household_flatU'_pos`) |
| (8.1)–(8.2), p. 309 | `u(c(t))`, `L(t) = e^{nt}` | `L = Real.exp (n * t)` throughout (`equation_8_7`, `definition_8_1`) |
| (8.3), p. 310 | objective `∫e^{−(ρ−n)t}u(c)`; equals `∫e^{−ρt}L u(C/L)` | `household_objective`, `household_aggregate_objective`, `household_aggregate_objective_eq` |
| Assumption 4′, p. 310 | `ρ > n` makes (8.3) finite | `assumption_4'` (constant consumption: converges iff `ρ > n`, limit `u(c̄)/(ρ − n)`) |
| p. 310 | `y = f(k)` per capita | not formalised separately (used via `F(k, 1)` in `definition_8_1_iff_definition_8_2`) |
| (8.5)–(8.6), p. 311 | `R = F_K = f'(k)`, `w = F_L = f(k) − kf'(k)` | `equation_8_5_8_6` (with zero/maximal profit) |
| p. 311 | `Ȧ = rA + wL − cL` | `HouseholdAggregateFeasible.budget` |
| (8.7), p. 311 | `ȧ = (r − n)a + w − c` | `equation_8_7` (iff with the aggregate budget) |
| p. 312 | `a = k` (bonds in zero net supply) | built into `definition_8_1`/`definition_8_2` (household assets = capital) |
| (8.8), p. 312 | `r = R − δ` | built into `definition_8_1`/`definition_8_2` |
| (8.9), p. 312 | lifetime budget at `T` | `equation_8_9` ((8.7) ⇒ (8.9)); `household_exp_integral_split` |
| p. 312 ("differentiating (8.9) gives (8.7)") | | `exercise_8_2` |
| (8.10), p. 312 | NPG `lim a e^{−∫(r−n)} ≥ 0` | `HouseholdFeasible.npg` (liminf form), `household_discount` |
| (8.11), p. 312 | strict NPG `= 0` | `household_npg_of_strict` ((8.11) ⇒ (8.10)); derived from TVC in `household_tvc_iff_strict_npg`, `household_sufficiency` |
| p. 313 (display before LBC) | discounted per-capita budget | `household_budget_discounted` |
| p. 313 | NPG ⇒ lifetime budget constraint | `equation_8_10_iff_lbc` ((8.10) ⇔ LBC `≤`, (8.11) ⇔ LBC `=`) |
| Definition 8.1, p. 313 | equilibrium in aggregates | `definition_8_1`, `HouseholdAggregateFeasible`, `HouseholdAggregateOptimal`; instance `definition_8_1_instance` |
| Definition 8.2, p. 314 | equilibrium per capita, household max (8.3) s.t. (8.7), (8.10) | `definition_8_2`, `HouseholdFeasible`, `HouseholdOptimal`; equivalence `definition_8_1_iff_definition_8_2` (via `household_aggregate_feasible_iff`, `household_aggregate_optimal_iff`, `household_aggregate_discount`, `household_aggregate_eta`); instance `proposition_8_1_instance` |
| p. 314 | current-value Hamiltonian `Ĥ(a, c, μ)` | `household_hamiltonian`, `household_hamiltonian_hasDerivAt_c`, `household_hamiltonian_hasDerivAt_a` |
| p. 314 | Theorem 7.14 applies: necessary conditions | not formalised: Pontryagin necessity is deferred (Ch 7's Theorem 7.14 is false as printed; programme decision 6) |
| p. 314 | `Ĥ` concave for `μ > 0`; Theorem 7.15 ⇒ sufficient | `household_hamiltonian_concave`; sufficiency `household_sufficiency` (via AKMM `mangasarian_catching_up`, see above) |
| (8.12), p. 314 | `μ̇/μ = −(r − ρ)` | `equation_8_12` |
| (8.13), p. 314 | `u'(c) = μ`, `μ > 0` | `equation_8_13` |
| p. 315 (display) | `u''cċ/(u'c) = μ̇/μ` | inside `equation_8_14` (AKMM `eq_9_26`) |
| (8.14)–(8.15), p. 315 | Euler `ċ/c = (r − ρ)/ε_u`, `ε_u = −u''c/u'` | `equation_8_14` (needs `u''(c) < 0`), `household_elasticity` |
| (8.16), p. 315 | IES `σ_u(t, s) → 1/ε_u` | `equation_8_16` (limit of `−Δlog c/Δlog u'` as `x → c`) |
| p. 315–316 | `μ(t) = μ(0)exp(−∫(r − ρ))` | `household_costate_formula` (also the present-value form); `household_linear_ode` |
| p. 316 | TVC ⇒ (8.11); market-value form with `a = k` | `household_tvc_iff_strict_npg` (iff, given `μ(0) > 0`) |
| (8.17)–(8.18), p. 316 | `r̄(t)`, TVC as `lim e^{−(r̄−n)t}a = 0` | `equation_8_17`, `equation_8_18` |
| p. 316 | `ẏ = by ⇒ y = y(0)e^{∫b}`; `c(t) = c(0)exp∫(r−ρ)/ε_u` | `household_linear_ode`, `household_consumption_path` |
| p. 317 | CRRA: `c(t) = c(0)exp((r̄ − ρ)t/θ)` | `household_consumption_path_crra` |
| p. 317 | LBC with `r̄` | `equation_8_10_iff_lbc` with `equation_8_17` |
| (8.19), p. 317 | `c(0)` for CRRA | corrected `equation_8_19`, `equation_8_19_constant_rate`; printed false `equation_8_19_printed_false`; helpers `household_integral_exp`, `household_integral_exp_neg_tendsto` |
| §8.2.3, (8.20), p. 317 | `ċ/c = (f'(k) − δ − ρ)/ε_u` | `equation_8_20` |
| p. 317 | "(8.19) similarly generalizes" | not formalised separately (it is `equation_8_19` with `r = f'(k) − δ`) |
| §8.3, p. 317 | planner's problem | `PlannerFeasible`, `PlannerOptimal` |
| p. 318 | planner Hamiltonian and its derivatives; concavity | `section_8_3_planner_hamiltonian` (= Ch 7 `optimalGrowthHamiltonian` with depreciation `n + δ`), `section_8_3_planner_concave` |
| p. 318 | Theorem 7.14 gives necessary conditions | not formalised (necessity, as above) |
| p. 318 | planner Euler identical to (8.20) | `section_8_3_planner_euler` |
| p. 318 | planner TVC identical to (8.11) | `section_8_3_planner_tvc` |
| Proposition 8.1, p. 318 | equilibrium is Pareto optimal and coincides with the optimum | `proposition_8_1` (both halves), `proposition_8_1_decentralization` (planner conditions ⇒ equilibrium), `proposition_8_1_pareto` (equilibrium ⇒ optimal; helper `welfare_objective_mono`), instance `proposition_8_1_instance`. No irreversibility, household assets on `ℝ`. "Coincides" read as these two inclusions; uniqueness of the optimum not formalised (needs strict concavity; the book does not argue it) |
| fn. 1, p. 317 | planner weights generations as dynasty | not formalised: interpretation |
| §8.4 (8.21), p. 318 | steady state has `f'(k*) = ρ + δ` | `proposition_8_2`, `steady_constant_solution` |
| §8.4 (8.22), p. 319 | `c* = f(k*) − (n + δ)k*` | `proposition_8_2` |
| §8.4, p. 319 | steady state satisfies the TVC under 4′ | `proposition_8_2`, `steady_solution_const` |
| Prop 8.2, p. 319 | unique `k*`, independent of `u`; `c*` by (8.22) | `proposition_8_2` |
| fn. 2, p. 319 | `k = 0` is a further steady state if `f(0) = 0` | not formalised: trivial, economically excluded |
| Prop 8.3, pp. 319–320 | eight signs for `f = a f̃` (incl. `∂/∂n`, `∂/∂δ`) | `proposition_8_3` (defs `steady_k`, `steady_c`; link `steady_k_eq_cassSteady`) |
| (8.23), p. 320 | saving rate `s* = δk*/f(k*)` | `equation_8_23` (corrected `(n+δ)k*/f(k*)`), `equation_8_23_printed_false` |
| §8.4, p. 320 | `k*` independent of `n` and of `u` | `proposition_8_3` (`∂k*/∂n = 0`), `proposition_8_2` |
| (8.24)–(8.25), p. 320 | the equilibrium ODE system + TVC | `AKMM.ContinuousTime.ramseyPhaseSolution` with `(ρ − n, n + δ)`; TVC in costate form |
| §8.5 / Fig. 8.1, p. 321 | `ċ = 0` locus left of `k_gold` | `exercise_8_8` |
| Prop 8.4, p. 322 | unique path, monotone convergence, all `k(0) > 0` | `proposition_8_4` (main), `saddle_exists`, `saddle_unique`, `saddle_catchingUp_of_solution`, `saddle_tilt_interior` |
| Fig. 8.1 narrative, p. 321 | paths above the arm hit `k = 0`, below violate TVC | not restated: AKMM `ramseyPhase_above_saddle_reaches_zero`, `ramseyPhase_below_saddle` cover it where the Cass optimum is interior |
| §8.5 linearisation, pp. 322–323 | `det = ξ² − (ρ − n)ξ + c*f''/ε_u`; one negative, one positive real eigenvalue | `saddle_linearization_det`, `saddle_linearization_eigenvalues`, `saddle_linearization_D_neg`, `saddle_stable_root_eq_speed` |
| Prop 8.5, p. 324 | BGP ⇒ `ε_u(c(t))` asymptotically constant | `proposition_8_5` (preference half); labour-augmenting half not formalised here (Ch. 2 Thm 2.7 / EG `UzawaModern`) |
| Example 8.1, pp. 324–325 | CRRA: RRA = IES⁻¹ = `θ`; `ln` limit; integrating constant RRA | `example_8_1_crra`, `example_8_1_log_limit`, `example_8_1_constant_rra` |
| (8.28)–(8.29), p. 325 | CRRA demand and Gorman-form indirect utility | `equation_8_28` (corrected), `equation_8_28_printed_false` |
| (8.30), p. 326 | canonical objective; detrending | `detrend_integrand`, `detrend_objective_diverges` |
| (8.31), p. 326 / p. 327 | CRRA Euler; normalised Euler `ċ/c = (r − ρ − θg)/θ` | `detrend_euler` |
| p. 327 | `k̇ = f(k) − c − (n + g + δ)k` | `detrend_capital` |
| (8.32), p. 327 | TVC at BGP iff `ρ − n > (1 − θ)g` | `equation_8_32` |
| (8.33)–(8.34), p. 327 | `f'(k*) = ρ + δ + θg`, `c* = f(k*) − (n + g + δ)k*` | `proposition_8_6` |
| Assumption 4, pp. 327–328 | `ρ − n > (1 − θ)g` ⇔ `r > g + n`; strengthens 4′ if `θ < 1` | `assumption_4_iff`, `assumption_4_strengthens`, `assumption_4_without_4'` |
| Prop 8.6, p. 328 | unique BGP, per-capita growth at rate `g` | `proposition_8_6` |
| Prop 8.7, p. 328 | unique normalised path, monotone convergence | `proposition_8_7` (disinvestment allowed, every `k(0) > 0`) |
| Example 8.2, p. 329 | (8.35), (8.36) | `example_8_2_x`, `example_8_2_z` (both confirmed as printed) |
| §8.7 / Fig. 8.2, pp. 329–330 | fall in `ρ`: `c` drops on impact, then rises to `c** > c*` | `section_8_7_patience` (EG `patience_rise` + AKMM saddle) |
| (8.37), pp. 331–332 | `f'(k*) = δ + (ρ + θg)/(1 − τ)`, `k*` decreasing in `τ` | `equation_8_37`, `equation_8_37_strictAnti` |
| §8.9, p. 333 | `K_j` formula; `K/Y = (K/AH)^α` | `section_8_9_capital` |
| (8.41), p. 334 | `Y(τ)/Y(τ') = ((1+τ')/(1+τ))^{(1−α)/α}` | `equation_8_41` |
| §8.9, pp. 334–335 | `8^{1/2} ≈ 3`, `8² = 64` | `section_8_9_numbers` (`8^{1/2} ∈ (2.8, 2.9)`) |
| §8.9, p. 334 | PWT: relative prices vary eightfold | not formalised: empirical |

## Exercises

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| Exercise 8.1(1), pp. 337–338 | household problem with members; equal split | `exercise_8_1_1` (equal split optimal, `u` concave increasing), `exercise_8_1_1_unique` (strictly concave: unique among continuous allocations) |
| Exercise 8.1(2), p. 338 | becomes (8.3) s.t. (8.7) | `exercise_8_1_2` (objective identity + optimality iff); "provide an intuition" not formalised |
| Exercise 8.2, p. 338 | derive (8.7) from (8.9) | `exercise_8_2`; converse `equation_8_9` |
| Exercise 8.3, p. 338 | without NPG a strictly better plan exists | `exercise_8_3` (borrow-and-consume-`η`-more plan, gain ≥ `δ > 0` from `T = 1`), `exercise_8_3_violates_npg`, `exercise_8_3_no_optimum`; `HouseholdFlowFeasible`, `household_ponzi`, `household_ponzi_props` |
| Ex 8.4, p. 338 | discount `ρ`: `f'(k*) = ρ + n + δ`, `k*` decreasing in `n`, modified TVC, dynamics | `exercise_8_4` |
| Ex 8.5, p. 338 | prove Prop 8.3 | `proposition_8_3`, `exercise_8_5` |
| Ex 8.6, p. 338 | why `k*` depends on `θ` only with growth | `exercise_8_6` (independent if `g = 0`, strictly decreasing in `θ` if `g > 0`); explanation itself not formalisable |
| Ex 8.7, pp. 338–339 | `s*` decreasing in `ρ`; lower saving never raises `c*` | `exercise_8_7` (with corrected (8.23)), `steady_output_capital_strictAnti` |
| Ex 8.8, p. 339 | `k* < k_gold`; `k_gold` maximises steady `c` | `exercise_8_8` |
| Ex 8.9, p. 339 | prove Prop 8.7 | `exercise_8_9`, `proposition_8_7` |
| Ex 8.10 (1), p. 339 | define equilibrium | not formalised: definitional |
| Ex 8.10 (2), p. 339 | constant `A`: `k*` independent of `θ` | `exercise_8_10_steady` |
| Ex 8.10 (3), p. 339 | BGP only if Cobb–Douglas | `exercise_8_10_cobbDouglas` (Cobb–Douglas on the range the BGP visits) |
| Ex 8.10 (4), p. 339 | CD BGP growth rate `γg/(1 − γ)`; `r*` depends on `θ` | `exercise_8_10_growth` |
| Ex 8.11 (1)–(4), p. 339 | linearised solution, `ξ₂ > 0`, `η₂ = 0`, `η₁` from `k(0)` | `exercise_8_11` (in levels; the log-linearisation is similar, same eigenvalues) |
| Ex 8.11 (5), p. 340 | speed of adjustment `|ξ₁|` | `exercise_8_11_speed` (nonlinear global path, EG `capital_rate`) |
| Ex 8.12, p. 340 | closed form for log utility | not formalised: doubtful (no known closed form for `θ = 1`; closed form is `θ = α`) |
| Ex 8.13 (1), p. 340 | rise in `g` | `exercise_8_13` (`k*` falls; path falls monotonically); impact sign of `c` not determined by the assumptions |
| Ex 8.13 (2), p. 340 | anticipated fall in `ρ` | not formalised: non-autonomous system |
| Ex 8.14, p. 340 | `θ > 1` ensures TVC | `exercise_8_14` (corrected), `exercise_8_14_printed_false`, `exercise_8_14_needs_growth` |
| Ex 8.15, p. 340 | Stone–Geary: no exact BGP; asymptotics | `exercise_8_15`, `exercise_8_15_derivs`; (1),(2),(5) not formalised (interpretation/definition/dynamics) |
| Ex 8.16, p. 340 | income ratio from discount differences | `exercise_8_16` (`< 1.05` for 0.02 vs 0.022, share 1/3) |
| Ex 8.17, pp. 340–341 | KPR preferences needed for BGP | `exercise_8_17` (sufficiency); necessity and (1)–(4) not formalised (functional equation; definitions) |
| Ex 8.18, pp. 341–342 | investment taxes financing `G` | `exercise_8_18` (Euler steady state, `I*`, `G*`, `c*`, `k*` decreasing in `τ`); (4) optimal `τ` not formalised (no closed form) |
| Exercise 8.19, p. 342 | Ricardian equivalence | corrected (per-capita budget `ḃ = (r − n)b + g − T`): `exercise_8_19`, `household_ricardian_feasible`, `exercise_8_19_tax_pv`; printed inconsistency `exercise_8_19_printed_pv_differs` (helper `household_discount_two_one`); "interpret" not formalised |
| Exercise 8.20, p. 342 | small open economy: steady state, jump, repayment | `exercise_8_20_capital` (k jumps to `k*`), `exercise_8_20_steady_state` (constant `c` iff `r* = ρ`), `exercise_8_20_printed_false`, `exercise_8_20` (with `r* = ρ`: constant assets, `c* = w* + ρa(0)` optimal, debt `k* − a(0)` serviced for ever, `c* = f(k*) − δk* − ρ(k* − a(0))`) |
| Ex 8.21, p. 342 | adjustment costs | `exercise_8_21` (steady state); 2-D dynamics not formalised |
| Ex 8.22, pp. 342–343 | multiple capital goods | not formalised: multi-dimensional control/arbitrage reduction, out of time |
| Ex 8.23, p. 343 | capital tax neutral in Solow, depresses `k*` in Ramsey | `exercise_8_23` |
| Ex 8.24, p. 343 | discrete log/CD/`δ = 1`: steady state, difference equation | `exercise_8_24` (Euler, `k* = (αβ)^{1/(1−α)}`, closed-form log deviation, monotone convergence, optimality by telescoping), `exercise_8_24_telescope` |
| Ex 8.25 (1), p. 344 | BGP requires CRRA | not formalised: functional equation |
| Ex 8.25 (2)–(3), p. 344 | unique steady state, global monotone stability | `exercise_8_25` (detrended = EG discrete Cass; `θ < 1`), `exercise_8_25_primitives`, `exercise_8_25_instance` |
