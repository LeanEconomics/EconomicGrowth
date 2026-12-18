# Source map: Acemoglu Chapter 9

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 9, "Growth with Overlapping Generations", MS pp. 345–381. Pages
are the manuscript's printed pages ("MS p."). Lean names are relative to
`Acemoglu.OverlappingGenerations`; names from other projects are qualified (Miao's
`OverlappingGenerations` in DynamicProgramming, LeanEconomics' `OLG.Diamond`, this repository's
`DiscreteTime`). Departures from the book are in [corrections](corrections.md).

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| §9.1 Shell economy, p. 346 | the economy: utilities `c_i^i + c_{i+1}^i`, endowments, budget sets, equilibrium, Pareto | `shellUtility`, `shellEndow`, `shellInBudget`, `shellIncome`, `IsShellEquilibriumU`, `IsShellEquilibrium`, `shellFeasible`, `shellParetoDominates`, `shellParetoOptimal` |
| Prop 9.1, p. 346 | `p̄ = 1` with no trade is a competitive equilibrium | `proposition_9_1` (with `shell_income_endow`, `shell_endow_inBudget`, `shell_noTrade_optimal`, `shell_budget_pair`, `shell_endow_hasSum`) |
| §9.1 `x̃`, p. 346 | household 0 gets goods 0, 1; household `i ≥ 1` gets good `i + 1`; utilities 2 and 1 | `shellTilde`, `shellTilde_utility`, `shellEndow_utility`, `shellTilde_feasible`, `shellEndow_feasible`, `shellTilde_hasSum` |
| Prop 9.2, p. 347 | no-trade equilibrium not Pareto optimal | `proposition_9_2` |
| §9.1 `Σ p̄_j = ∞`, p. 347 | the prices of Prop 9.1 are not summable | `shell_prices_not_summable` (also in `proposition_9_1`) |
| Prop 9.3, pp. 347–348 | reallocate `ω → ω̃`; `(p̄, x̃)` equilibrium and Pareto optimal | `proposition_9_3`, `shellTilde_endow`, `shellTilde_income`, `shellTilde_paretoOptimal`, `shell_feasible_le_one`, `shell_feasible_pair` |
| (9.1), p. 348 | separable two-period utility | used as the objective in `equation_9_5`, `equation_9_5_binding` (no separate claim) |
| (9.2), p. 348 | `L(t) = (1+n)^t L(0)` grows at rate `n` | `diamondPop`, `equation_9_2` |
| (9.3), p. 348 | rental rate `f′(k)`, and `R = f′(k)` with `δ = 1` | `equation_9_3` (Miao `ex_16_6_rate`) |
| (9.4), p. 349 | `w = f(k) − kf′(k)` | `equation_9_4` (Miao `eq_16_14`) |
| §9.2.2, p. 349 | both constraints bind; `s ≥ 0` automatic | `equation_9_5_binding` |
| (9.5), p. 349 | Euler equation necessary; sufficient by concavity | `equation_9_5`, `equation_9_5_sufficient` (Miao `op_euler_necessary/sufficient`) |
| (9.6), p. 349 | `s(w, R)` strictly increasing in `w` | `equation_9_6` (Miao `op_saving_wage_mono`) |
| (9.7) and Definition 9.1, p. 350 | competitive equilibrium | `definition_9_1_equilibrium`; instance `definition_9_1_nonvacuous` |
| (9.8), p. 350 | fundamental law of motion | `equation_9_8`, `IsDiamondPath`, `diamond_path_iff_miao` (Miao `OPIsDiamondEqmDep`, `ex_16_6_full`, `op_capital_market`) |
| (9.9), p. 350 | steady state | `equation_9_9` |
| Figure 9.1, p. 351 | multiple steady states possible | `exercise_9_7` |
| (9.10) + CRRA Euler, p. 351 | `c₂/c₁ = (βR)^{1/θ}`; `s = w/ψ` maximises CRRA utility | `equation_9_10_euler`, `equation_9_12` (Miao `ex_16_3_optimal`) |
| (9.11), p. 351 | Euler in savings; unique solution | `equation_9_11`, `equation_9_11_unique` (Miao `ex_16_3_euler`, `op_saving_unique`) |
| (9.12), p. 351 | `s = w/ψ`, `ψ > 1` | `diamondPsi`, `diamondSaving`, `diamondPsi_gt_one`, `diamondPsi_pos`, `diamondSaving_eq_miao`, `diamondSaving_eq_saveShare` |
| `s_w`, p. 352 | `s_w = 1/ψ ∈ (0,1)` | `equation_9_12_sw` (LeanEconomics `saveShare_pos`, `saveShare_lt_one`) |
| `s_r`, p. 352 | formula; `> 0` iff `θ < 1`, `< 0` iff `θ > 1`, `= 0` at `θ = 1` | `equation_9_12_sr`, `equation_9_12_sr_sign`, `equation_9_12_mono` (Miao `ex_16_3_mono_lt/anti_gt/gamma_one`) |
| (9.13)–(9.14), p. 352 | CRRA law of motion, general `f` | `equation_9_14` |
| (9.15), p. 352 | steady-state equation in `k*`; unique solution | `equation_9_15`, `equation_9_15_unique` |
| (9.16), p. 352 | the same in `R*`; "always has a unique solution" | `equation_9_16`, `diamond_R_iff`, `equation_9_16_unique` |
| (9.17), p. 352 | Cobb–Douglas law; the map is well defined | `IsDiamondCRRAPath`, `equation_9_17`, `equation_9_17_map`, `equation_9_17_path`, `diamond_law_iff`, `diamond_phi_eq`, `diamond_h_eq`, `diamond_phi_eq_mul`, `diamondD`, `diamondPowSum` (+ `diamond_powSum_*`) |
| Prop 9.4, p. 353 | unique steady state; globally stable for `θ ≥ 1` | `proposition_9_4`; strengthened `proposition_9_4_all_theta`; monotone paths `proposition_9_4_monotone`; `diamond_step`, `diamond_limit_steady` |
| Figure 9.2 / text, p. 353 | monotone convergence | `proposition_9_4_monotone`, `proposition_9_5` |
| (9.18)–(9.19), p. 353 | log saving `βw/(1+β)`, optimal at every `R` | `equation_9_19` (Miao `op_log_saving`), `equation_9_19_crra` |
| §9.3 law, p. 354 | `k(t+1) = β(1−α)k^α/((1+n)(1+β))` | `diamond_canonical_law` (Miao `ex_16_6_log`), `diamond_canonical_isSolowPath`, `diamond_canonical_path_exists` |
| (9.20), p. 354 | `k*` formula, unique | `equation_9_20` (Miao `op_cd_steady_iff`) |
| Prop 9.5, p. 355 | unique `k*`; `k ↑ k*` from below, `k ↓ k*` from above | `proposition_9_5` (EG `DiscreteTime.CobbDouglas.path_strictMono_of_lt`, `path_strictAnti_of_gt`, `tendsto_of_isPath`) |
| §9.3 "β ≥ 1 could be allowed", p. 353 | canonical results need only `β > 0` | `proposition_9_5`, `equation_9_19` assume only `0 < β` |
| §9.4, planner resource constraint, p. 355 | `f(k(t)) = (1+n)k(t+1) + c₁(t) + c₂(t)/(1+n)` from the aggregate one | `overaccum_resource_per_capita`; `OveraccumFeasible` |
| §9.4, planner objective, p. 355 | `Σ β_Sᵗ [u(c₁(t)) + βu(c₂(t+1))]` | `overaccumWelfare`, `OveraccumPlannerOptimal` |
| §9.4, planner FOC, p. 355 | `u′(c₁(t)) = βf′(k(t+1))u′(c₂(t+1))`, the same as (9.5) | `overaccum_planner_euler` (the perturbation: `overaccum_intertemporal_feasible`, `overaccum_intertemporal_welfare`) |
| §9.4, planner steady state, p. 356 | `β_S f′(k^S) = 1 + n`, independent of `u`, `β` | `overaccum_planner_intergenerational` (intergenerational FOC `β_S u′(c₁) = β(1+n)u′(c₂)`; `overaccum_intergenerational_feasible`, `_welfare`), `overaccum_planner_steady_state`, `overaccum_planner_optimum_steady`, `overaccum_planner_steady_exists`, `overaccum_planner_steady_unique` |
| §9.4, "the planned economy will converge to `k^S`", p. 356 | planner path converges | not formalised: needs existence of the planner's optimum and a turnpike argument for a two-sector discrete Ramsey problem (consumption of two generations). The survey calls this hard; not attempted beyond the steady-state FOCs. |
| §9.4, `c* = f(k*) − (1+n)k*`, `∂c*/∂k*`, p. 356 | steady-state consumption and its derivative `f′(k*) − (1+n)` | `overaccum_steady_consumption`, `overaccum_steady_consumption_hasDerivAt` |
| §9.4, golden rule and `r* < n`, p. 356 | `k* > k_gold ⇔ ∂c*/∂k* < 0 ⇔ r* < n` | `overaccum_inefficient_iff` |
| §9.4, Ramsey TVC remark `r > g + n`, p. 356 | narrative | not formalised: a remark about Chapter 8 |
| §9.4, perturbation `Δc`, p. 357 | exact `Δc(t) = (1+n)Δk − [f(k*) − f(k* − Δk)] > 0` for `0 < Δk ≤ k* − k_gold` | `overaccumDeltaC`, `overaccum_delta_c_pos`; printed form a lower bound: `overaccum_delta_c_ge_printed`; printed form never exact: `proposition_9_6_delta_c_printed_false` (Correction 1) |
| Proposition 9.6, p. 357 | at a dynamically inefficient steady state, lowering capital makes all generations better off | `proposition_9_6` (Acemoglu's construction, exact `Δc`, split `Δc/2` and `(1+n)Δc/2`); `proposition_9_6_golden_rule` (move to `k_gold`, from Miao `op_dynamic_inefficiency`) |
| §9.4, pecuniary-externality intuition, pp. 357–358 | narrative | not formalised |
| §9.5.1, funded household problem, p. 358 | budget `c₁ + s + d ≤ w`, `c₂ ≤ R(s+d)`; `s + d = (1+n)k(t+1)` | `SocsecFundedFeasible`, `SocsecFundedOptimal`, `SocsecFundedOptimalNonneg`, `SocsecFundedEqm`, `SocsecFundedEqmNonneg`; `socsec_funded_feasible_iff`, `socsec_funded_optimal_iff` (general `u`) |
| Proposition 9.7(1), p. 359 | with `s ≥ 0`, if optimal `s(t) > 0` for all `t`, the equilibria coincide | `proposition_9_7_1`, `socsec_optimal_of_nonneg_pos` (needs `u` concave), `socsec_nonneg_of_optimal` |
| Proposition 9.7(2), p. 359 | without `s ≥ 0`, the equilibria with any `d` are those without SS | `proposition_9_7_2`, `proposition_9_7_2_allocations` (general `u`, no assumptions) |
| §9.5.2, unfunded household problem, p. 359 | budget `c₁ + s + d(t) ≤ w`, `c₂ ≤ Rs + (1+n)d(t+1)`; return on SS is `n` | `SocsecUnfundedFeasible`, `SocsecUnfundedOptimal`, `SocsecUnfundedEqm`; `socsec_unfunded_optimal_of_euler`, `socsec_unfunded_binding` |
| Proposition 9.8, p. 360 | under dynamic inefficiency some unfunded scheme Pareto-dominates "starting from any date" | `proposition_9_8` (transition constructed: `k = k_gold` from `t = 1`, Euler bundle on the golden-rule line from `socsec_euler_split` (IVT), `d` read off the young's budget; `d(0) > 0`). "Any date `T`": an unannounced introduction at `T` is the same economy started at `k(T) = k*` (stationarity), so the theorem is stated from date 0. |
| §9.6, (9.21)–(9.23), p. 361 | warm-glow problem `log c + β log b`, `c + b ≤ w + Rb(t−1)` | `AltruismOptimal` (weights `a`, `b`), `altruism_log_le`, `altruism_value_le`, `altruism_optimal_iff` |
| (9.24)–(9.26), pp. 361–362 | `w`, `R`, `k(t+1) = ∫ bᵢ(t)` | inside `AltruismEqm` / `AltruismRule` (dynasties form a probability space) |
| Definition 9.2, p. 362 | equilibrium with warm glow | `AltruismEqm` |
| (9.27), p. 362 | `bᵢ(t) = β(w + Rbᵢ(t−1))/(1+β)` | `equation_9_27`, `altruism_rule_of_eqm` |
| (9.28), p. 363 | `k(t+1) = βf(k(t))/(1+β)` | `equation_9_28` |
| (9.29), p. 363 | unique `k* > 0`; monotone convergence | `equation_9_29`, `proposition_9_9_aggregate` (from `Solow1956.DiscreteTime.general_solow`, `δ = γ = 1`) |
| steady-state bequest map and (9.30), p. 363 | `b* = βw*/(1 + β(1−R*))` is the fixed point when `R* < (1+β)/β` | `equation_9_30` (also `b* = k*`) |
| `R* < (1+β)/β`, p. 364 | strict concavity | `proposition_9_9_R_lt` |
| Proposition 9.9, p. 364 | unique equilibrium; (9.28); monotone convergence to `k*`; every `bᵢ(t) → b*` | `proposition_9_9`, `proposition_9_9_exists_unique`, `proposition_9_9_bequest`, `altruism_linear_tendsto`, `altruismPath`, `altruism_path_rule`, `altruism_rule_unique`, `altruism_rule_pos` |
| p. 361, "(see Exercise ??)" | broken cross-reference | no Lean content (Correction 5) |
| §9.7, expected utility `Σ(β(1−ν))ᵗu(c(t))`, p. 364 | from (5.9) | `youthDiscreteObjective` (definition; the derivation (5.9) belongs to Ch. 5) |
| (9.31), p. 364 | expected life `= 1/ν` | `equation_9_31`, `youthDiscrete_life_probabilities` |
| (9.32) and `π(a, t)`, p. 365 | flow budget with annuity; insurer's profit | `equation_9_35` (with (9.33) substituted), `equation_9_33` |
| (9.33), p. 366 | `z(a) = νa/(1−ν)` | `equation_9_33` |
| (9.34), p. 366 | `L(t+1) = (1+n−ν)L(t)` | `equation_9_34` |
| cohort sizes, p. 366 | `n(1+n−ν)^{t−1}` one-year-olds, … | `exercise_9_21`, `youthDiscrete_cohorts_sum` (the cohorts plus the `(1−ν)ᵗ` initial survivors add up to `L(t)`) |
| `r(t+1) = f′(k(t)) − δ`, p. 366 | factor prices | no Lean statement (Correction 2 discusses the timing) |
| (9.35), p. 367 | `a(t+1) = (1 + r(t+1) + ν/(1−ν))a(t) − c(t) + w(t)` | `equation_9_35`, `YouthDiscreteBudget` |
| Definition 9.3, p. 367 | competitive equilibrium of the perpetual-youth economy | partly formalised: household optimality is `YouthDiscreteOptimal`. Market clearing needs aggregation over cohorts, which is Exercise 9.22 (not formalised). |
| (9.36), p. 367 | Euler `u′(c(t)) = β[(1+r)(1−ν)+ν]u′(c(t+1))` | `equation_9_36` (corrected index `r(t+2)`), `youthDiscrete_euler_factor`, `youthDiscrete_variation_budget`, `youthDiscrete_variation_objective`; printed index: `equation_9_36_printed_iff` (Correction 2) |
| approximation `(1+r)(1−ν)+ν ≈ 1+r`, p. 367 | the error is `rν` | `youthDiscrete_factor_approx` |
| (9.37), p. 368 | log: `c(t+1)/c(t) = β[(1+r)(1−ν)+ν]` | `equation_9_37` (corrected index) |
| (9.38), p. 368 | survival-weighted discounting `e^{−ρt}e^{−νt} = e^{−(ρ+ν)t}` | `equation_9_38` (the expectation over the death date, Ex 5.7, is Ch 5's) |
| expected life `1/ν`, p. 368 | `∫_τ^∞ e^{−ν(t−τ)}dt = 1/ν`, at birth and later | `cohort_expected_life` |
| (9.39), p. 368 | `L̇ = (n−ν)L`, `L(0)=1`, solution `e^{(n−ν)t}` (unique) | `cohort_population`, `equation_9_39`, `equation_9_39_unique` |
| (9.40), p. 368 | cohort mass `L(t|τ)` — **misprinted** (factor `n` missing) | corrected `cohort_size`, `equation_9_40` (`∫_{−∞}^t L(t|τ)dτ = L(t)`), `cohort_size_eq`, `cohort_size_integrableOn`; printed `cohort_size_printed`, `equation_9_40_printed_integral`, `equation_9_40_printed_false` |
| initial condition, p. 368 | unit mass of newborns at 0 + births `nL(τ)` give `L(t)` | `cohort_population_from_newborns`, `cohort_integral_exp_mul` |
| c(t) display, p. 369 | per-capita consumption `∫c L(t|τ)/∫L(t|τ) = ∫cL(t|τ)/L(t)` | second line = `equation_9_40` (true only with the corrected density) |
| annuity, (9.41), p. 369 | zero profits `z = νa`; `ȧ = (r+ν)a − c + w` | `equation_9_41` |
| (9.42), p. 369 | competitive factor prices | used as hypotheses/substitutions in `blanchard_asset_law_eq_9_43`, `equation_9_49` |
| (9.43), p. 369 | `k̇ = f(k) − (n−ν+δ)k − c` | equilibrium condition (hypothesis); shown equal to the aggregated asset law: `blanchard_asset_law` + `blanchard_asset_law_eq_9_43` |
| Def 9.4, p. 369 | competitive equilibrium | not formalised as a definition: its parts are the hypotheses of the theorems below |
| (9.44), p. 370 | Euler `ċ/c = r − ρ` (ν cancels) | `equation_9_44` (from Hamiltonian conditions, via AKMM `eq_9_26`); sufficiency `blanchard_household_optimal` (necessity: no Pontryagin in the programme) |
| (9.45), p. 370 | TVC — **misprinted** (elapsed time missing) | corrected TVC used in `exercise_9_24`, `equation_9_46`; `equation_9_45_printed_false` |
| r̄(t,τ), p. 370 | average interest rate | used in the form `∫_τ^t r` (no separate definition) |
| (9.46), p. 370 | `c(t|τ) = (ρ+ν)[a(t|τ) + ω(t)]` | `exercise_9_24` (t₀ = 0, via AKMM `appendix_9A3_continuous_npg_iff_lbc`), `equation_9_46` (any t₀), `equation_9_46_all` (all t ≥ τ from the TVC at birth); aux. `blanchard_discounted_consumption`, `blanchard_tendsto_integral_exp`, `blanchard_hasDerivAt_cumulative` |
| ω(t), p. 370 | human wealth — **misprinted** exponent | corrected `blanchard_humanWealth`, `blanchard_discount`; `blanchard_humanWealth_printed_not_integrable` |
| (9.47), p. 370 | `c = (ρ+ν)(a + ω)` by integrating over cohorts | `equation_9_47` |
| (9.48), p. 371 | differentiate (9.47) | `equation_9_48` |
| ȧ law, p. 371 | `ȧ = (r − (n−ν))a + w − c` | `blanchard_aggregate_assets_hasDerivAt` (Leibniz for `∫_{−∞}^t` via Fubini on `{τ < s ≤ t}`), `blanchard_aggregate_assets_instance` (non-vacuity, nontrivial cohorts), `blanchard_asset_law` |
| ω̇ law, p. 371 | `(r+ν)ω = ω̇ + w` | `blanchard_humanWealth_hasDerivAt` |
| (9.49), p. 371 | `ċ/c = f'(k) − δ − ρ − (ρ+ν)n k/c` | `equation_9_49` |
| (9.50), p. 372 | `c*/k* = (ρ+ν)n/(f'(k*) − δ − ρ)` | `equation_9_50` |
| (9.51), p. 372 | steady-state equation; "pins down a unique positive k*" — **false as stated** | `blanchard_steadyGap`, `equation_9_51` (unique root in `(0, k_mgr)`), `proposition_9_10_steady_state` (unique steady state with `k*, c* > 0`); `equation_9_51_printed_false` |
| `f'(k*) > ρ+δ`, p. 372 | `k* < k_mgr`; k_mgr exists | `equation_9_50`, `proposition_9_10_below_mgr`, `blanchard_exists_kmgr` |
| "k_mgr < k_gold", "always underaccumulation", p. 372; "no overaccumulation", p. 373 | **false without ρ ≥ n − ν** | corrected `blanchard_below_kgold`; `blanchard_kmgr_lt_kgold_printed_false`, `blanchard_no_overaccumulation_printed_false` (square-root economy `blanchard_sqrtTechnology`, `blanchard_sqrt_steady_state`) |
| Fig. 9.3 / phase diagram, p. 372 | loci ordering; unique stable arm | below k*: `ċ=0` locus under `k̇=0` locus (`blanchard_saddle_below`), above: (`blanchard_saddle_above`); "(9.43) concave, (9.49) convex": not formalised (only the ordering is needed) |
| **Prop 9.10**, pp. 372–373 | unique steady state, below k_mgr; from any k(0)>0 monotone convergence | `proposition_9_10_steady_state`, `proposition_9_10_below_mgr`, **`proposition_9_10`** (existence of a convergent path, both coordinates strictly monotone, for every k(0) > 0), `proposition_9_10_instance`, `blanchard_sqrt_smooth`; machinery `blanchard_field*`, `blanchard_saddle_enter_upper/lower`, `blanchard_saddle_lower/upper_velocity`, `blanchard_df_pos`, `blanchard_f_strictMonoOn`, `blanchard_F_concaveOn`. Uniqueness of the stable arm: **not formalised** (see below) |
| Blanchard decline ζ, p. 373 | `c(t|τ) = (ρ+ν)[a + ω(t|τ)]` | `equation_9_46` applied with the wage `e^{−ζ(s−τ)}w(s)` (no separate theorem) |
| (9.52), p. 374 | `ω(t|τ)` — **misprinted** exponent | `blanchard_humanWealthCohort`, `equation_9_52` (`= e^{−ζ(t−τ)}Ω(t)`), `blanchard_Omega_hasDerivAt`, `blanchard_effective_labour` (`n/(n+ζ)` effective labour per head) |
| (9.53), p. 374 | sign of ζ — **false as printed** | `equation_9_53` (`+ζ`, k per effective worker); `equation_9_53_printed_false` (+ `_instance`), `equation_9_53_printed_below_mgr` |
| "k* can exceed k_mgr and k_gold", p. 374 | for ζ large | `exercise_9_28_2` (under `f(k_gold)/k_gold − (n−ν+δ) > ρ+ν`), `exercise_9_28_2_instance` |
| n = 0 / ν = 0 discussion, p. 374 | see Ex 9.30 | `exercise_9_30_*` |

## Exercises

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| Ex 9.1, p. 377 | unique competitive equilibrium (allocation) | `exercise_9_1`, `exercise_9_1_prices`, `shell_equilibrium_noTrade`, `shell_optimal_no_waste`; corrections `exercise_9_1_price_not_unique`, `exercise_9_1_hint_printed_false` |
| Ex 9.2 (1), p. 377 | define equilibrium for `u(c_j) + βu(c_{j+1})` | `shellBetaUtility`, `IsShellEquilibriumU` |
| Ex 9.2 (2) | characterise the equilibria | `exercise_9_2_noTrade`, `exercise_9_2_prices`, `shellPair`, `shellPair_self`, `shellPair_succ`, `shellPair_inBudget`; examples `exercise_9_2_linear`, `exercise_9_2_linear_example`, `exercise_9_2_sqrt_no_equilibrium` |
| Ex 9.2 (3)–(4) | Pareto optima; decentralisation | not formalised: open-ended characterisation of all Pareto optima |
| Ex 9.3, p. 377 | dynamics with `δ < 1` | `exercise_9_3_rate`, `IsDiamondPathDep`, `exercise_9_3`, `exercise_9_3_log`, `exercise_9_3_crra_unique` (LeanEconomics `diamondRatio_strictAntiOn`) |
| Ex 9.4, p. 377 | `s` increasing in `w`; conditions for increasing in `R` | `exercise_9_4_wage`, `exercise_9_4_rate`, `exercise_9_4_crra` |
| Ex 9.5, p. 377 | prove Prop 9.4 | `exercise_9_5` |
| Ex 9.6 (1)–(2), p. 377 | equilibrium, steady state, global stability with `A(t)` | `exercise_9_6_equilibrium`, `exercise_9_6_nonvacuous`, `diamondEx96K`, `diamondEx96Const`, `exercise_9_6_law`, `exercise_9_6_stable`, `exercise_9_6_bgp` |
| Ex 9.6 (3) | effect of `g` | `exercise_9_6_g` |
| Ex 9.6 (4), p. 378 | effect of `β` (and intuition) | `exercise_9_6_beta`; the intuition is not formalised (prose) |
| Ex 9.7, p. 378 | log utility + general `F`: multiple steady states possible | `exercise_9_7_technology`, `exercise_9_7`, `diamondEx97f`, `diamondEx97fp`, `diamond_ex97f_hasDerivAt`, `diamond_ex97_wage` |
| Exercise 9.8(1), p. 378 | define the competitive equilibrium | Definition 9.1 is `definition_9_1` (§9.2); for this exercise see `SocsecFundedEqm` with `d = 0` |
| Exercise 9.8(2), p. 378 | log + `k^α`: `R* = α(1+n)(1+β)/(β(1−α))`; inefficient iff `α < β/(1+2β)` | `exercise_9_8_2` |
| Exercise 9.8(3), p. 378 | "plausible numbers" | not formalised: an empirical judgement |
| Exercise 9.8(4), p. 378 | unfunded SS Pareto-improves in the log/CD economy | `exercise_9_8_4` (all `d(t) > 0`; also the non-vacuity instance of Prop 9.8) |
| Exercise 9.9(1), p. 378 | work in both periods: define competitive equilibrium and steady state | `WorkBothFeasible`, `WorkBothOptimal`, `workBoth_optimal_iff` (`s = (βw − w′/R)/(1+β)`), `workBoth_capital_per_worker` (`k′ = s/(2+n)`, `L = N + N₋₁`), `WorkBothEqm`, `WorkBothSteady`, `workBoth_resource` (per-worker resource constraint ⇒ golden rule `f′ = 1+n`) |
| Exercise 9.9(2), p. 378 | steady state and transitional dynamics | `workBoth_law_iff`, `workBoth_law` (`k(t+1) = Bk(t)^α`, `B = αβ(1−α)/(α(2+n)(1+β)+1−α)`), `workBoth_exists`, `workBoth_unique`, `workBoth_dynamics` (unique `k*`, monotone global convergence), `workBoth_steady_iff`, `workBoth_steady` (`k* = B^{1/(1−α)}`) |
| Exercise 9.9(3), p. 378 | can this economy overaccumulate? | `exercise_9_9_overaccumulation_iff` (`R* = α/B`; `k* > k_gold ⇔ α(2+n)(1+β) + 1 − α < (1+n)β(1−α)`), `exercise_9_9_overaccumulation_example` (yes: α = 1/10, β = 9/10, n = 1), `exercise_9_9_no_overaccumulation_example` (no: α = 1/3, β = 1/2, n = 0), `workBoth_no_overaccumulation` (never when `β(1+n) ≤ 1`) |
| Exercise 9.10, p. 378 | prove Prop 9.7 | `exercise_9_10` |
| Exercise 9.11, p. 378 | funded SS with `s ≥ 0` cannot Pareto-improve | `exercise_9_11` with the added hypothesis `s_R ≥ 0` (Correction 3); `socsec_funded_path_eq`, `socsec_nonneg_max_optimal` (constrained total saving is `max(s(w,R), d)`) |
| Exercise 9.12, p. 378 | national debt rollover improves the allocation under dynamic inefficiency; contrast with Ricardian equivalence | not formalised: decentralising by debt needs `(1+n)b(t+1) = R(t+1)b(t)`. The one-jump construction of Prop 9.8 violates this at `t = 0` (`w(k*) ≠ w(k_gold)`), so a gradual transition would have to be built. The Ricardian contrast refers to Exercise 8.19. |
| Exercise 9.13, p. 378 | prove Prop 9.8 | `exercise_9_13` |
| Exercise 9.14, pp. 378–379 | dynamic efficiency: any unfunded SS helps the current old and hurts some generation | `exercise_9_14` (from Miao `op_pareto_optimal_of_lt_golden`; the PAYG equilibrium allocation is feasible) |
| Exercise 9.15, p. 379 | derive (9.31) | `exercise_9_15` |
| Exercise 9.16, p. 379 | `c^η b^{1−η}`: characterise the equilibrium | `exercise_9_16_optimal` (`b = (1−η)y`), `exercise_9_16` (`k(t+1) = (1−η)f(k(t))`, convergence, `bᵢ → b*`) |
| Exercise 9.17, p. 379 | `u₁(c) + u₂(b)`: "characterise a dynamic equilibrium" | not formalised: open-ended. With a nonlinear bequest rule the aggregate law depends on the distribution, and the exercise names no target statement. |
| Exercise 9.18, p. 379 | `f = Ak^α`: inequality can rise during the transition | `exercise_9_18_gap` (the gap is multiplied by `sR(k(t))`), `exercise_9_18` (some `k(0)` widens every gap in period 1). Inequality is measured by the absolute gap between two dynasties. |
| Exercise 9.19, p. 379 | `u(c) + v(b)`: conditions for stability and equality | not formalised: open-ended ("determine conditions"). `altruism_linear_tendsto` is the tool for the linear case. |
| Exercise 9.20, p. 379 | warm glow can give `k* > k_gold` | `exercise_9_20_general` (`f = k^α`, `α < β/(1+β)`), `exercise_9_20` (instance `α = 1/3`, `β = 1`) |
| Exercise 9.21, p. 379 | `n(1+n−ν)^{t−s}(1−ν)^{s−1}` individuals of age `s` | `exercise_9_21` (for all `1 ≤ s ≤ t`; the book's `s ≤ t−1` is not needed) |
| Exercise 9.22*, p. 379 | discrete perpetual youth, log: steady state and dynamics | not formalised: needs aggregation over cohorts born with zero assets and a nonlinear 2-D system. Hard and starred; left for later. |
| Ex 9.23 (1), p. 379 | births at τ — **missing factor n** | `exercise_9_23_1` (`L̇+νL = nL`), `exercise_9_23_1_printed_false` |
| Ex 9.23 (2), p. 380 | survival `e^{−ν(t−τ)}` | `exercise_9_23_2` (solves `Ṡ=−νS`, unique) |
| Ex 9.23 (3), p. 380 | derive (9.40) | `exercise_9_23_3` (births × survival), `equation_9_40` |
| Ex 9.23 (4), p. 380 | (9.40) fails at finite t for an arbitrary initial age distribution | `exercise_9_23_4` (holds iff `g(−τ) = n e^{nτ}`), `exercise_9_23_4_stationary`, `exercise_9_23_4_newborn` |
| Ex 9.24, p. 380 | derive (9.46) | `exercise_9_24`, `equation_9_46` |
| Ex 9.25, p. 380 | growth g: unique, globally saddle stable; effect of g | `exercise_9_25_detrend`, `exercise_9_25_euler`, `exercise_9_25_steady_state`, `exercise_9_25_saddle`, `exercise_9_25_growth_effect` (k* per effective worker falls with g) |
| Ex 9.26, p. 380 | linearisation: one negative, one positive eigenvalue | `exercise_9_26` (det J < 0, both eigenvalues with eigenvectors) |
| Ex 9.27, p. 380 | effects of n, ν on (k*, c*) | `exercise_9_27_n` (k* falls in n), `exercise_9_27_nu` (k* rises in ν iff f'(k*)−δ−ρ > n, falls iff < n); effects on c*: not formalised (sign ambiguous, no clean statement) |
| Ex 9.28 (1), p. 380 | derive (9.52)–(9.53) | `equation_9_52`, `blanchard_Omega_hasDerivAt`, `blanchard_effective_labour`, `equation_9_53` |
| Ex 9.28 (2), p. 380 | ζ large ⇒ k* > k_gold possible; intuition | `exercise_9_28_2`, `exercise_9_28_2_instance` (an economy with ρ ≥ n−ν, so no overaccumulation at ζ = 0); "intuition": not formalised (discussion) |
| Ex 9.29, p. 380 | tax timing matters (non-Ricardian) | `exercise_9_29` (`ċ = (f'−δ−ρ)c − (ρ+ν)n(k+b)`), `exercise_9_29_nonricardian` (debt matters iff n ≠ 0); "interpret/explain": not formalised |
| Ex 9.30 (1), p. 380 | n = 0 ⇒ k* ≤ k_gold — **n = 0 violates n > ν** | `exercise_9_30_no_births`, `exercise_9_30_1` (consistent reading: k* < k_gold) |
| Ex 9.30 (2), p. 380 | n > 0, ν = 0, ζ large ⇒ k* > k_gold — **needs a condition** | `exercise_9_30_2` (conditional), `exercise_9_30_2_converse`, `exercise_9_30_2_printed_false` |
| Exercise 9.31(1), p. 381, infinitely lived agents | equilibrium with capital tax `τ`; taxation reduces output | `CapTaxRamseyEqm` (budget, Euler, TVC). `capTax_ramsey_exists`: the path with saving rate `β(1−τ)(1−α)` out of output is an equilibrium. `capTax_ramsey_steady`: `k* = (σA)^{1/α}`, with monotone convergence. `capTax_ramsey_output_anti`: steady-state output is strictly decreasing in `τ`. `capTax_ramsey_path_anti`: from the same `k(0)`, a higher `τ` gives strictly lower `k` and `Y` at every `t ≥ 1`. `capTax_steady_iff`. |
| Exercise 9.31(1), p. 381, OLG | equilibrium; taxation does not affect output | `CapTaxOLGFeasible`, `CapTaxOLGOptimal`. `capTax_olg_optimal_iff`: saving is `βw/(1+β)` whatever the tax. `CapTaxOLGEqm`. `capTax_olg_law`: `k′ = βαAk^{1−α}/(1+β)`. `capTax_olg_exists`. `capTax_olg_independent`: the `k` and `Y` paths are the same for any two tax rates. `capTax_olg_steady`. The two halves together: `exercise_9_31`. |
| Exercise 9.31(2), p. 381 | interpret; discuss cross-country tax explanations | not formalised: discussion |
