# Source map: Acemoglu Chapter 11

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 11, "First-Generation Models of Endogenous Growth", MS pp.
417–441. Pages are the manuscript's printed pages ("MS p."). Lean names are relative to
`Acemoglu.EndogenousGrowth`; names from other projects are qualified. Departures from the book are
in [corrections](corrections.md).

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| (11.1), p. 418 | CRRA utility, `u′ = c^{−θ}`, strictly concave | `ak_crra`, `ak_crra_hasDerivAt`, `ak_crra_strictConcaveOn`, `ak_log_utility` |
| (11.2)–(11.3), p. 418 | flow budget, no-Ponzi-game condition | reused: `HouseholdFeasible`, `household_discount` (Ch 8); `ak_discount_const`, `ak_discount_congr`, `ak_householdFeasible_congr`, `ak_householdOptimal_congr` |
| (11.4), p. 419 | Euler equation `ċ/c = (r − ρ)/θ` | `equation_11_4` |
| (11.5), p. 419 | TVC; the Euler equation and TVC are sufficient | reused: `household_sufficiency` (Ch 8); `ak_household_optimal` |
| (11.6)–(11.7), p. 419 | `f = Ak`, `R = A`, `r = A − δ`, `w = 0`, `lim f′ = A` | `equation_11_6_11_7` |
| §11.1.2 def., p. 420 | competitive equilibrium | `definition_8_2` with `f(k) = Ak` (reused) |
| (11.8), (11.10), p. 420 | budget `k̇ = (A − δ − n)k − c`; TVC form | `equation_11_8_11_10` |
| (11.9), p. 420 | `ċ/c = (A − δ − ρ)/θ` | `equation_11_9` |
| (11.11), p. 420 | `c(t) = c(0)e^{g*t}` | `equation_11_11` |
| (11.12), p. 420 | `A > ρ+δ > (1−θ)(A−δ)+θn+δ` ⇔ `g* > 0` and `A−δ−n−g* > 0`; coefficient identity | `equation_11_12` |
| (11.13)–(11.14), p. 421 | general solution `κe^{(A−δ−n)t} + c(0)e^{g*t}/m` | `equation_11_14` (from AKMM `ak_footnote_24_general`) |
| p. 421, (11.15)–(11.16) | TVC ⇒ `κ = 0`, `k = k(0)e^{g*t}`, `c(0) = (A−δ−n−g*)k(0)` | `equation_11_15_11_16` |
| pp. 421–422 | growth falls with `ρ`, rises with `A` | `ak_growth_comparative_statics` |
| (11.17), p. 422 | saving rate `(A − ρ + θn + (θ−1)δ)/(θA)` | `equation_11_17`; `proposition_11_1` (part 5) |
| Prop 11.1, p. 422 | unique equilibrium; `c`, `k`, `y` grow at `g* > 0` from any `k(0) > 0`; saving rate (11.17) | `proposition_11_1`, `proposition_11_1_instance`; tools `ak_household_optimal`, `ak_household_unique`, `ak_catching_up_unique`, `ak_linear_ode_unique` |
| Prop 11.2, p. 422 | the equilibrium is Pareto optimal | `proposition_11_2` (from AKMM `ak_optimal`) |
| (11.18)–(11.19), p. 423 | tax on capital income: growth `((1−τ)(A−δ) − ρ)/θ`; unique optimum | `equation_11_18_11_19` |
| (11.20), p. 423 | saving rate under the tax; `∂s/∂τ = −(A−δ)/(θA)`; decreasing if `A > δ` | `equation_11_20` |
| p. 423 | `Y(τ′,t)/Y(τ,t) → 0` for `τ′ > τ` | `equation_11_20_income_ratio`; needs `A > δ`: `equation_11_20_income_ratio_needs_A_gt_delta` |
| p. 423 | AK model and the stability of the world income distribution | not formalised: narrative / empirical |
| (11.21), p. 424 | `Y = F(K, H)` neoclassical | hypotheses `f′ = df/dk`, `f′` strictly decreasing and continuous on `(0,∞)`; `akh_strictConcaveOn` |
| (11.22)–(11.23), p. 424 | two-asset budget and human-capital accumulation (dilution `n_h`) | `AKHFeasible`, `AKHOptimal`, `akh_feasible_congr`, `akh_optimal_congr` |
| (11.24), p. 424 | `R = f′(k)`, `w = f(k) − kf′(k)`, `k = K/H` | `equation_11_24` (from AKMM `market_firm_marginal_products`) |
| §11.2 def., p. 424 | competitive equilibrium | `AKHEquilibrium` |
| Hamiltonian, p. 425 | current-value Hamiltonian, partial derivatives | `akh_hamiltonian`, `akh_hamiltonian_derivs` |
| (11.25), p. 425 | `μ_a = μ_h`, `w − δ_h = r − n`, Euler | `equation_11_25` |
| p. 425 | LHS decreasing, RHS increasing ⇒ `k(t) = k*` | `akh_wage_strictMono`, `akh_psi_strictAnti`, `akh_returns_equal`, `akh_total_wealth` |
| (11.26), p. 425 | `k*` exists and is unique | `equation_11_26`, `equation_11_26_instance` |
| Prop 11.3, p. 425 | unique equilibrium from any initial condition; `c`, `k`, `h`, `y` grow at `g* > 0`; capital share constant | `proposition_11_3`, `akh_candidate_optimal`, `proposition_11_3_instance` |
| pp. 425–426 | stable factor shares; policy gives growth differences; empirical fit | not formalised: narrative (the factor-share claim is `proposition_11_3` part 5; the policy claim is the §11.1 tax analysis applied to `r* = f′(k*) − δ_k`, not restated) |
| §11.3, pp. 426–427, (11.27)–(11.28) | consumption `BK_C^αL^{1−α}`, investment `AK_I`, `K̇ = I − δK`, `K_C = (1−κ)K` | `investSpecificOutput`, hypotheses of `proposition_11_4` |
| p. 427 | marginal products in the consumption sector | `investSpecific_mpk`, `investSpecific_mpl` (helper `investSpecific_rpow_ratio`) |
| (11.29), p. 427 | return equalisation `p_I A = p_C αB(L/((1−κ)K))^{1−α}` | `equation_11_29` (iff with "κ maximises the value of output"), `investSpecificPrice` |
| (11.30), p. 428 | `ṗ_I/p_I = −(1−α)g_K` with constant `κ` | `equation_11_30`; along any path `investSpecific_price_growth` |
| (11.31), p. 428 | return in consumption units `r_I/p_I + ṗ_I/p_I − ṗ_C/p_C` | `equation_11_31` (wealth `p_I k/p_C` budget); BGP form `equation_11_31_bgp` |
| (11.32), p. 428 | `g_C = (A − δ − (1−α)g_K − ρ)/θ` | `equation_11_32` |
| p. 428 | `Ċ/C = αK̇_C/K_C`, so `g_C = αg_K` | `investSpecific_output_growth` |
| (11.33)–(11.34), p. 429 | `g_K* = (A−δ−ρ)/(1−α(1−θ))`, `g_C* = αg_K*` | `investSpecificGK`, `equation_11_33_34`, `investSpecific_denom_pos`; Euler holds every `t`: `investSpecific_euler_every_t` |
| p. 429 | wage `(1−α)B(K_C/L)^α` grows at `αg_K` | `investSpecificWage`, `investSpecific_wage_growth`, `investSpecific_wage_eq` |
| Prop 11.4, p. 429 | from any `K(0)`, constant `κ`, `C`, `w` at (11.34), `K` at (11.33); no transitional dynamics | corrected: `proposition_11_4` (existence, household optimality via `investSpecific_household_exp`), `proposition_11_4_unique` (uniqueness among paths with Euler + TVC), `investSpecificKappa`, `investSpecific_kappa_facts`, `investSpecific_output_exp`, `investSpecific_price_exp`, `investSpecific_price_mul`; printed: `proposition_11_4_printed_false` |
| p. 429 | taxes on investment income depress growth | not formalised: the tax is not specified in §11.3 |
| p. 429 | lower `ρ` raises growth | `investSpecific_growth_anti_rho` |
| p. 429 | continuous capital deepening | `investSpecific_capital_deepening` |
| p. 429 | capital–output ratio evidence, quality of capital goods | not formalised: empirical |
| §11.4, p. 430 | knowledge non-rival, excludability | not formalised: narrative |
| (11.35)–(11.36), pp. 430–431 | `Y = F(K, BKL) = K f̃(L)`, `f̃(L) = F(1, BL)` | `equation_11_36`, `romerFtilde`, `romer_crs_intensive` |
| p. 432 | `y = k f̃(L)` | `romer_output_per_worker` |
| (11.37), p. 432 | `w = K f̃'(L)` | `equation_11_37` |
| (11.38), p. 432 | `R = f̃(L) − L f̃'(L)` constant | `equation_11_38` |
| (11.39), p. 432 | `g* = (f̃ − Lf̃' − δ − ρ)/θ` | `romerGStar`, `equation_11_39`, `romer_gstar_facts` |
| (11.40)–(11.41), p. 432 | positive growth; TVC for the equilibrium | hypotheses `h40`, `h41` of `proposition_11_5` |
| Prop 11.5, pp. 432–433 | unique equilibrium, all growing at `g*` from any `K(0)` | `proposition_11_5` (existence, household optimal with `w ≠ 0`), `proposition_11_5_unique` (Euler + TVC ⇒ this path), `romer_capital_general` |
| p. 433 | scale effect: `f̃ − Lf̃'` increasing in `L` | `romer_scale_effect` (`−Lf̃'' > 0`), `romer_scale_effect_mono` |
| p. 433 | population must be constant | see Ex 11.17 |
| p. 433 | planner Hamiltonian FOCs, `g^S = (f̃ − δ − ρ)/θ` | `romerGPlanner`, `romer_planner_euler`, `romer_planner_optimal` (needs `(1−θ)(f̃−δ) < ρ`), `romer_planner_ratio_pos` |
| p. 433 | `g^S > g*` | first conjunct of `proposition_11_6` |
| Prop 11.6, p. 434 | equilibrium Pareto suboptimal, grows slower than the optimum | corrected: `proposition_11_6` (+ instance `romer_log_utility`); printed: `proposition_11_6_printed_false` |
| §11.5, pp. 434–436 | taking stock | not formalised: narrative |
| §11.6, pp. 436–437 | references | not formalised: literature |

## Exercises

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| Ex 11.1, p. 436 | derive (11.14) | `exercise_11_1` |
| Ex 11.2, p. 436 | prove Prop 11.2 | `exercise_11_2` |
| Ex 11.3(1), pp. 436–437 | `Y = AK + BL`: define the equilibrium; it exists and is unique | `exercise_11_3_1` (Definition 8.2 with `f = Ak + B`); `ak_ex113_x`, `ak_ex113_k`, `ak_ex113_c` |
| Ex 11.3(2) | Hamiltonian conditions and equilibrium path; non-trivial transitional dynamics | `exercise_11_3_household`, `exercise_11_3_2` (`k̇/k > g*`, strictly falling, `→ g*`; `c` grows at `g*`) |
| Ex 11.3(3) | evolution of the labor share | `exercise_11_3_3` (strictly falling, `→ 0`) |
| Ex 11.3(4) | unanticipated rise in `B` | `exercise_11_3_4` (`c(0)` jumps up, `g*` unchanged) |
| Ex 11.3(5) | Pareto optimality | `exercise_11_3_5` |
| Ex 11.4(1)–(2), p. 437 | CES economy: define the equilibrium, necessary conditions | not separately formalised: Definition 8.2 / Euler `equation_11_4` apply with `f = ak_ces`; `ak_ces`, `ak_ces'`, `ak_ces'_eq`, `ak_ces_hasDerivAt` |
| Ex 11.4(3) | Pareto optimality | not formalised: needs concavity of CES and the general Ch 8 planner problem (`proposition_8_1` would apply given concavity); omitted for time |
| Ex 11.4(4) | `σ ≤ 1`: no sustained growth | `exercise_11_4_4` (`σ < 1`: `f ≤ A`, `k` bounded, `f′ → 0`; `σ = 1` is the Cobb–Douglas limit, outside the CES formula) |
| Ex 11.4(5) | `σ > 1`, `A` large: asymptotic sustained growth | `exercise_11_4_5` (`f′ > A`, `f′ → A`, `c(t) ≥ c(0)e^{(A−δ−ρ)t/θ}` along any Euler path) |
| Ex 11.4(6) | transitional dynamics | not formalised: global nonlinear 2-D dynamics |
| Ex 11.4(7) | capital share; plausibility; modification | `exercise_11_4_7` (share `k^p/(1+k^p)` → 1 or 0); the rest is narrative |
| Ex 11.4(8) | taxed returns: asymptotic growth | `exercise_11_4_8` |
| Ex 11.5, p. 437 | derive (11.19) and (11.20) | `exercise_11_5`, `equation_11_18_11_19`, `equation_11_20` |
| Ex 11.6, p. 437 | CD + log: as `α → 1` the path approaches the AK path | partial: `exercise_11_6_steady_state`, `exercise_11_6_limit` (`f′_α → A` at every `k`; `k*(α) → ∞` if `A > ρ+δ`); convergence of whole paths in `α` not formalised (needs continuous dependence of the saddle path on α) |
| Ex 11.7, pp. 437–438 | `g = 0.02` vs `0.0133`, income ratio after 100 years | `exercise_11_7` (`e^{2/3} ∈ (1.94, 1.95)`); discussion narrative |
| Ex 11.8, p. 438 | FOCs give (11.25) | `exercise_11_8` |
| Ex 11.9, p. 438 | prove Prop 11.3 | `exercise_11_9`, `proposition_11_3` |
| Ex 11.10, p. 438 | §11.2 equilibrium = optimal growth solution | `exercise_11_10` (`AKHPlannerFeasible`, `AKHPlannerOptimal`, `akh_resource_bound`, `akh_resource_identity`) |
| Ex 11.11, p. 438 | `n` does not affect growth in §§11.1–11.2 | §11.1: `exercise_11_11_ak`; §11.2: true with `n_h = n` (`exercise_11_11_human_capital`), false as printed (`exercise_11_11_human_capital_printed_false`); "plausible?" narrative |
| Ex 11.12, p. 438 | non-Cobb–Douglas consumption sector: no BGP with constant capital share | `exercise_11_12_share` (share `= ε/(1−κ+εκ)`), `exercise_11_12_elasticity`, `exercise_11_12` (constant `ε` along growing path ⇒ `h(x) = h(x₀)(x/x₀)^ε` on `[x₀,∞)`) |
| Ex 11.13, p. 438 | effect of `α` on `g_K*`; "why does it increase" | `exercise_11_13` (derivative), `exercise_11_13_sign` (positive iff `θ < 1`); printed: `exercise_11_13_printed_false`; "why" is interpretation |
| Ex 11.14(1), p. 438 | define equilibrium | not formalised: definitional |
| Ex 11.14(2) | steady state, no sustained growth | `exercise_11_14_2`, `exercise_11_14_steady_state`, `exercise_11_14_ratio` |
| Ex 11.14(3) | explain | not formalised: interpretation |
| Ex 11.14(4) | income differences across taxes `τ, τ'`; roles of `α, β` | partial: `exercise_11_14_steady_state` gives `k_I(τ)`; GDP ratio not formalised: tax base and GDP deflator not specified |
| Ex 11.15, p. 439 | `g_C > g` infeasible, `g_C < g` violates TVC | `exercise_11_15_infeasible`, `exercise_11_15_tvc` |
| Ex 11.16, p. 439 | TVC holds; no transitional dynamics | `exercise_11_16`; `proposition_11_5_unique` |
| Ex 11.17, p. 439 | `n > 0`: labour market; every interior solution violates TVC | partial: `exercise_11_17` (Euler growth strictly rising, no BGP); labour-market clearing trivial; TVC violation not formalised: needs the household problem with an unbounded time-varying return, and depends on `f̃` being unbounded |
| Ex 11.18, p. 439 | two tax/subsidy policies implementing the optimum | `exercise_11_18_capital_subsidy` (`τ = Lf̃'/(f̃−Lf̃')`), `exercise_11_18_investment_subsidy` (`s = Lf̃'/f̃`) |
| Ex 11.19(1)–(2), p. 439 | explain externality; define equilibrium | not formalised: interpretation/definition |
| Ex 11.19(3), pp. 439–440 | unique BGP; condition for positive growth with TVC | `exercise_11_19_unique`, `exercise_11_19_3` (conditions `βR > 1`, `(βR)^{1/θ} < R`, `R = F₁(1,L) ≤ F(1,L)`), `exercise_11_19_tvc_iff` |
| Ex 11.19(4)–(5), p. 440 | argue no transitional dynamics; assess the model | not formalised: "without the math" / narrative |
| Ex 11.20(1), p. 440 | interpret constraint | not formalised: interpretation |
| Ex 11.20(2) | output growth in terms of `φ` and factor growth | `exercise_11_20_2` |
| Ex 11.20(3) | BGP: `r* = B − δ`, `g* = (B−δ−ρ)/θ`, unique `k*` | `uzawaLucas_costate_H`, `exercise_11_20_3_interest`, `exercise_11_20_3_growth`, `exercise_11_20_3_bgp`, `uzawaLucasG`, `uzawaLucas_output_ratio` |
| Ex 11.20(4) | TVC parameter restriction | `exercise_11_20_4` (`(1−θ)(B−δ) < ρ`, equivalently `φ* > 0`) |
| Ex 11.20(5), p. 441 | transitional dynamics in `(k, χ, φ)` | not formalised: global 3-D nonlinear dynamics |
