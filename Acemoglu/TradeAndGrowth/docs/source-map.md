# Source map: Acemoglu Chapter 19

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 19, "Trade and Growth", MS pp. 751–811. Pages are the manuscript's printed
pages ("MS p."). Lean names are relative to `Acemoglu.TradeAndGrowth`; names from other projects are qualified.
Departures from the book are in [corrections](corrections.md).

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| §19.1 intro, p. 751–752 | Lucas puzzle framing | not formalised: narrative |
| §19.1.1, p. 752 | `Y_j = F(K_j, A_jL)`, `A_j(t) = A_je^{gt}`, (19.1) CRRA, `L = e^{nt}`, Assumption 4 | built into `capitalFlows_Equilibrium` (normalised form) and `CassPrimitives f (crraUtility θ) (ρ − n − (1 − θ)g) (n + g + δ)` (`d > 0` is Assumption 4) |
| (19.2), p. 753 | `k̇_j = f(k_j) − c_j + b_j − (n + g + δ)k_j` | `equation_19_2` (iff with the level equation); field `capitalFlows_Equilibrium.capital` |
| (19.3), p. 754 | `Ȧ_j = rA_j − B_j` | hypothesis side of `equation_19_4` |
| NPG, p. 754; (19.5) | `lim a_j exp(−∫(r − g − n)) = 0` | field `capitalFlows_Equilibrium.npg` (with `household_discount (g + n) r`) |
| (19.4), p. 754 | `ȧ_j = (r − g − n)a_j − b_j` | `equation_19_4`; field `assets` |
| (19.6), p. 754 | `Σ B_j = 0 ⇔ Σ A_jb_j = 0` | `equation_19_6`; field `clear` |
| world equilibrium, p. 755 | each country maximises, (19.6) holds | `capitalFlows_Equilibrium`, `capitalFlows_household` (optimality), `capitalFlows_nfa_zero` (world NFA = 0), `capitalFlows_initial_capital` |
| steady state, p. 755 | `k_j, c_j` constant | `capitalFlows_Stationary` |
| Prop 19.1, p. 755 | `k_j(t) = (f')⁻¹(r(t) + δ)` for all `j` | `proposition_19_1` (helpers `capitalFlows_firm_iff`, `capitalFlows_tangent`) |
| Prop 19.2, p. 755 | unique SS, `k* = (f')⁻¹(ρ + δ + θg)`, growth `g`, `lim Ȧ_j = 0` | corrected `proposition_19_2` (`r = ρ + θg`, `k_j = k*`, `a_j = w₀_j − k*` constant so `lim ȧ_j = 0`, `b_j`, `c_j`, `Σ A_ja_j = 0`, growth `g`); existence `proposition_19_2_exists`; printed false `proposition_19_2_printed_false`, `proposition_19_2_printed_false_instance`; missing hypothesis `proposition_19_2_needs_solvency` (helpers `capitalFlows_const_of_deriv_zero`, `capitalFlows_eq_of_const_tendsto`, `capitalFlows_discount_const`, `capitalFlows_concave`, `capitalFlows_stationary_rate`) |
| p. 756 | integrated world = one neoclassical economy | `capitalFlows_world` (world averages solve the Ramsey system + TVC), helpers `capitalFlows_average`, `capitalFlows_average_hasDerivAt`, `capitalFlows_common`, `capitalFlows_marginal_hasDerivAt` |
| Prop 19.3, p. 756 | unique convergent path; `k_j/k_j' = 1`; `c_j/c_j'` constant | `proposition_19_3` (characterisation: `b_j = c_j − c̄`, `r → ρ + θg`, `k_j → k*`, `c_j → λ_jc*`, `a_j → (λ_j − 1)c*/(ρ + θg − g − n)`, uniqueness of `r, k, c, a`); existence `proposition_19_3_exists` (from any `w₀` with `k(0) > 0` and `w₀_j + H > 0`, `H = capitalFlows_humanWealth`), necessity of solvency `proposition_19_3_needs_solvency`, `proposition_19_3_exists_iff`, `proposition_19_3_existsUnique`, `proposition_19_3_exists_of_pos` (all `w₀_j > 0`), closed instance `proposition_19_3_exists_cobbDouglas`; helpers `capitalFlows_discount_decay`, `capitalFlows_integrableOn_Ioi`, `capitalFlows_integral_Ioi_pos`, `capitalFlows_wage_pos`, `capitalFlows_humanWealth_nonneg`, `capitalFlows_euler_ratio`, `capitalFlows_forced_limit`, `capitalFlows_forced_upper`; instances `proposition_19_3_instance`, `proposition_19_3_instance_cobbDouglas` |
| Cor 19.1, p. 756 | capital flows in at once after destruction, `k_j/k_j' = 1` | `corollary_19_1` ("`ȧ_j → −∞`" read as the downward jump `a_i(0) = a⁻_i − λk⁻(1 − A_i/ΣA)`) |
| p. 757 | no country-level transitional dynamics; Feldstein–Horioka; regional convergence | not formalised: narrative (the formal content is `corollary_19_1`, `proposition_19_3`) |
| §19.2 intro, p. 757 | why capital does not flow to poor countries | not formalised: narrative |
| Prop 19.4, p. 758 | differing `A_j`: unique SS, unequal `K/L`, equal `k_j`, no flows | `proposition_19_4` (existence, uniqueness with `w₀ = k*`, `a_j = b_j = 0`, `K_j/L ∝ A_j`); missing hypothesis `proposition_19_4_needs_zero_assets` |
| pp. 758–759 | Lucas (1990) human-capital interpretation | not formalised: narrative |
| §19.2.2, pp. 758–760 | Trefler, Caselli–Feyrer, Banerjee–Duflo, Feldstein–Horioka regression, Taylor | not formalised: empirical |
| (19.7), p. 760 | `Y_j = F(X^K_j, X^L_j)`, CRS, Assumptions 1–2 | hypotheses: `f` with `CassPrimitives f _ (ρ − n) (n + δ)`; CRS used in `equation_19_15` |
| (19.8)–(19.9), p. 761 | `Y^L_j = A_jL_j`, `Y^K_j = K_j` | built into the trade-balance and clearing fields of `heckscherOhlin_Equilibrium` |
| p. 762 | `w_j = A_jp^L`, `R_j = p^K` (conditional FPE) | `heckscherOhlin_conditional_fpe` |
| fn. 1, p. 762 | numeraire normalisation | not formalised: remark |
| (19.10), p. 763 | `r_j = p^K − δ` | built into the Euler field; `heckscherOhlin_household` (interest rate `p^K − δ`) |
| (19.11), p. 763 | balanced trade | field `trade` |
| (19.12)–(19.13), p. 764 | resource constraint, world market clearing | fields `capital`, `clearL`, `clearK` |
| (19.14), p. 764 | CRRA preferences, `ρ > n` | `heckscherOhlin_household`; `ρ > n` is `P.d_pos` |
| (19.15), p. 764 | `Y = X^Lf(x)` | `equation_19_15` |
| world equilibrium, p. 765 | definition | `heckscherOhlin_Equilibrium`, `heckscherOhlin_Stationary`, `heckscherOhlin_household` |
| Prop 19.5, p. 765 | `x_j = Σk_j/ΣA_j` | `proposition_19_5`; proof's monotone relative demand `proposition_19_5_ratio` (helper `heckscherOhlin_wage_pos`) |
| Prop 19.6, p. 766 | world averages obey the neoclassical ODEs; "`r = p^K`" | `proposition_19_6` (with `r = p^K − δ`); misprint `proposition_19_6_printed_false`; proof's country equation `heckscherOhlin_budget` |
| Prop 19.7, p. 767 | unique SS: (19.16) `f'(x*) = ρ + δ`, (19.17), (19.18) `p^K* = ρ + δ` | `proposition_19_7` (also `p^L*`, `c_j`; uniqueness of prices and aggregates), `proposition_19_7_exists` (any distribution with the right total; helper `heckscherOhlin_stationary_price`) |
| Prop 19.8, p. 767 | global saddle-path stability | `heckscherOhlin_world` (world per effective worker is the Ramsey system with TVC), `proposition_19_8` (world, prices, intensities, and each country's `c_j`, `k_j` converge); helpers `heckscherOhlin_perA`, `heckscherOhlin_rpow_scale` |
| p. 768 | each country faces an `AK` technology | `heckscherOhlin_budget` |
| Prop 19.9, p. 769 | patient country grows at `(ρ − ρ')/θ` on `[0, T)` | small-country version `proposition_19_9` (explicit optimal plan, uniqueness, growth `g₁`), `proposition_19_9_medium_run`; finite-`J` claim refuted `proposition_19_9_printed_false` |
| pp. 769–770 | East Asian miracles; medium run; HO knife-edge | not formalised: narrative (knife-edge: `exercise_19_8`, `exercise_19_9`) |
| unnumbered exercise in Ex 19.2, (1), p. 801 | Prop 19.1 with `ρ_j` | `exercise_19_2_heterogeneous_1` |
| ditto (2) | no SS with `Ȧ_j = 0` | `exercise_19_2_heterogeneous_2` (no SS at all) |
| ditto (3) | asymptotics; patient country's capital share → 1; GDP vs GNP | `exercise_19_2_heterogeneous_3` (capital *used* share constant `A_j'/ΣA`; consumption share → 1); printed claim refuted `exercise_19_2_heterogeneous_3_printed_false`; GDP/GNP comparison not formalised (interpretation) |
| ditto (4) | realism, modifications | not formalised: discussion |
| (19.19), p. 771 | log utility, heterogeneous `ρ_j` | `u = Real.log` in `exercise_19_12`, `equation_19_30_optimal` |
| (19.20), p. 772 | budget `p^I K̇ + p^C C = rK + w` | hypothesis `h1920` (solved for `K̇`); consumption-units form `exercise_19_12_budget` (from Ch 11 `equation_11_31`) |
| (19.21)–(19.22), pp. 772–773 | `Σμ_j = N`; `p_j = r_j` | built into `ArmingtonWorld` (rental rate = terms of trade) |
| (19.23)–(19.24), pp. 773–774 | production of C and I goods; `χ` | `armingtonChi`, `exercise_19_11`, `exercise_19_11_investment` |
| (19.25), p. 774 | capital market clearing | hypothesis `h1925` of `exercise_19_13_1` |
| (19.26)–(19.27), pp. 774–775 | unit cost functions | `exercise_19_11` (`r^{1−τ}P^τ`), `exercise_19_11_investment` (`ζr^{1−τ}P^τ`); CES layer `exercise_19_11_ces` (two countries, N = 1, from O–R `cesPrice_isLeast_cost`), `armington_ces_two_country` |
| (19.28), p. 775 | Euler equation with varying `p^I/p^C` | `exercise_19_12_costate`, `exercise_19_12_euler_of_costate` |
| (19.29), p. 775 | TVC | `exercise_19_12_tvc` |
| (19.30), p. 776 | `p^C C = ρ p^I K` | `equation_19_30` (Euler + TVC ⇒ rule), `equation_19_30_optimal` (rule is optimal), `armington_ratio_ode`, `armington_wealth_ratio_hasDerivAt` |
| (19.31), p. 776 | ideal price index = 1 ⇔ `Σμ_j p_j^{1−ε}=1` | `equation_19_31`; along paths `armington_world_normalisation` |
| (19.32), p. 776 | `p^C = r^{1−τ}`, `p^I = ζr^{1−τ}` | `equation_19_32` |
| (19.33), pp. 776–777 | trade balance `Y_j = μ_j r_j^{1−ε} Y` | field `ArmingtonWorld.trade`; derived in `exercise_19_13_1` |
| (19.34), p. 777 | `K̇/K = r^τ/ζ − ρ` | `armingtonAKGrowth`, `armington_return_investment_units`, field `ArmingtonWorld.law` |
| (19.35), p. 777 | `r_j K_j = μ_j r_j^{1−ε} Σ r_i K_i` | `ArmingtonWorld` with `h = id`; `armington_trade_rpow` |
| Prop 19.10, pp. 777–778 | unique SS; all grow at `g*`; (19.38); globally stable | `proposition_19_10` (SS: existence/uniqueness of `g*`, SS eqm at every scale, characterisation of constant-price eqm); stability for every `J ≥ 1`: `proposition_19_10_stability`, `armington_global_stability` (proves `armingtonGlobalStability J`; consensus argument `armington_consensus_convergence`, `armington_consensus_max_rate`, `armington_max_barrier`, `armington_growth_bracket`, `armington_share_lower`, `armington_rate_tendsto_of_growth`); `J = 0` excluded: `armington_global_stability_zero_false`; earlier `J = 2` proof `proposition_19_10_stability_two`; Lyapunov function `exercise_19_14_lyapunov`, `armington_lyapunov_lower_bound` |
| proof sketch, p. 778 | constant prices ⇒ common growth; ratio of (19.35) | `armington_steady_state_characterisation`, `armington_steady_state_path`, `armington_exp_solution`, `armington_ak_steady_state_characterisation`, `armington_ak_steady_state_path` |
| (19.36), p. 777 | `K̇/K = Ẏ/Y = g*` | `equation_19_36` (+ part (iii) of `proposition_19_10`) |
| (19.37), p. 778 | `Σμ_j[ζ_j(ρ_j+g*)]^{(1−ε)/τ} = 1`, LHS decreasing, unique root | `armingtonF`, `equation_19_37`, `armingtonF_strictAntiOn`, `armingtonF_root_exists`, `armingtonF_continuousOn` |
| (19.38), p. 778 | `r_j* = [ζ_j(ρ_j+g*)]^{1/τ}` | `armingtonSteadyRate`, `equation_19_38`, `armington_steady_rate_growth`, `armington_steady_rate_share` |
| stability sketch, p. 778 | `r_j` decreasing in `K_j`, terms of trade slow accumulation | `armington_log_derivative_identities`, `armington_world_growth_weighted`, `exercise_19_14_lyapunov` |
| pp. 778–779 | intuition (terms of trade) | not formalised: narrative |
| (19.39), p. 779 | `y_j* = μ_j[ζ_j(ρ_j+g*)]^{(1−ε)/τ}` | `equation_19_39` |
| (19.40), p. 780 | Solow `y_j* = A_j(s_j/g*)^{α/(1−α)}` | `equation_19_40` (Cobb–Douglas, n = δ = 0 as the book implicitly uses) |
| §19.4.3, p. 780 | consumption technology with labour | corrected exponents; `armington_consumption_technology_printed`, `armington_consumption_technology_printed_false`; duality `armington_cobbDouglas3_cost` |
| unit cost, p. 781; (19.41) | `p^C = w^{(1−τ)(1−γ)} r^{(1−τ)γ}` | `equation_19_41` (also labour cost share `(1−γ)(1−τ)`) |
| (19.42), p. 781 | `p^C C = ρ(p^I K + PV wages)` | `equation_19_42` (human wealth via ODE + terminal condition), `armington_total_wealth_ratio_hasDerivAt` |
| p. 781 | (19.33) still holds | `proposition_19_11` part 2 (derived from capital clearing with labour) |
| (19.43), p. 781 | labour clearing `1 = (1−γ)(1−τ)p^C C/w` | hypothesis `h1943`; share in `equation_19_41` |
| (19.44), p. 782 | `p^C C = ρ p^I K/(1−(1−γ)(1−τ))` | `armington_human_wealth`, `equation_19_44` |
| Prop 19.11, p. 782 | eqm characterised by (19.34), (19.45), (19.46) | `proposition_19_11` (with (19.46) corrected), `armington_general_capital_growth`, `armington_general_wage`, `armingtonGeneralIncome` |
| (19.45), p. 782 | `rK + w = μ r^{1−ε} Σ(rK+w)` | `proposition_19_11` part 2; field `ArmingtonWorld.trade` with `h = armingtonGeneralIncome` |
| (19.46), p. 782 | labour share formula | corrected `equation_19_46`; printed `equation_19_46_printed`, `equation_19_46_printed_false` |
| Prop 19.12, p. 782 | unique SS, growth (19.37), globally stable | `proposition_19_12` (SS + (19.39)); stability for every `J ≥ 1`: `proposition_19_12_stability`, `armington_general_global_stability` (proves `armingtonGeneralGlobalStability J`; same consensus core with `e_j ∈ [ε − 1, ε]`; identities `armington_general_log_derivative_identities`, `armington_general_income_hasDerivAt`); `J = 2` also `armington_general_global_stability_two` |
| p. 782 | (19.39) still gives the income distribution | `proposition_19_12` part (iii) last conjunct |
| p. 783 | `p^I/p^C = ζ(r/w)^{(1−γ)(1−τ)}` | `armington_relative_investment_price` |
| pp. 783–784 | evidence on relative prices; HO vs Ricardian | not formalised: empirical / narrative |
| §19.5 intro, p. 784 | Vernon/Krugman narrative | not formalised: narrative |
| (19.47), p. 784 | CES consumption index over `N(t)` goods | `productCycle_ces` (symmetric new/old allocation) |
| §19.5.1, pp. 784–785 | technology (one worker, one unit), North all goods, South old goods, inelastic labour | built into `ProductCycleEqm` |
| p. 785 | two equilibrium types: equalisation, specialisation | `ProductCycleEqm`, `productCycle_static` |
| (19.48), p. 786 | `p^n = w^n`, `p^o = w^s`; `w^n ≥ w^s` | fields of `ProductCycleEqm` |
| (19.49), p. 786 | `c^n/c^o = (p^n/p^o)^{−ε}` from CES optimisation | `equation_19_49` |
| (19.50), p. 786 | `c^n = L^n/N^n`, `c^o = L^s/N^o` under specialisation | `ProductCycleEqm.demand` at `φ = 1` |
| (19.51), p. 786 | `w^n/w^s = ω = (N^nL^s/(N^oL^n))^{1/ε}` | `productCycle_omega`, `equation_19_51` |
| p. 786 | specialisation iff `ω ≥ 1`; if `ω < 1` unique equalisation eqm, `φ ∈ (0,1)` | `productCycle_static`, `productCycle_exists`, `productCycle_phi`, `productCycle_phi_spec`, `productCycle_phi_lt_one_iff`, `productCycle_omega_lt_one_iff` |
| Figure 19.1, p. 787 | `ω` decreasing in `L^n/L^s`, flat at 1 once `L^n/L^s ≥ N^n/N^o` | `productCycle_figure_19_1` |
| p. 787 | incomes can be equal despite a technology gap | `productCycle_static` (`w^n/w^s = 1` when `ω ≤ 1`); India/China remarks not formalised: narrative |
| p. 788 | `Ṅ = ηN`; imitation printed `Ṅ^n = ιN^n` | corrected: `productCycle_share_path`, `equation_19_52`; printed: `productCycle_imitation_ode_printed_false` |
| (19.52), p. 788 | `N^n/N^o → η/ι`, globally stable | `equation_19_52` (corrected ODE) |
| (19.53), p. 788 | `w^n/w^s → max{(ηL^s/(ιL^n))^{1/ε}, 1}` | `equation_19_53` |
| pp. 788–789 | more innovation: South relatively poorer; more imitation: South relatively richer | `productCycle_gap_mono_eta`, `exercise_19_24_gap` |
| p. 789 | product cycle and IPR narrative | not formalised: narrative (formal content in Ex 19.24) |
| §19.6 intro, pp. 789–790 | trade-growth evidence | not formalised: empirical/narrative |
| p. 790, footnote 2 | why lab equipment, not spillovers | not formalised: narrative (cf. Ex 19.29) |
| p. 790 | two identical lab-equipment economies, `L = 1` | Chapter 13 `labEquipmentEquilibrium` at `L = 1` |
| (19.54), p. 790 | `ηβ > ρ`, `2(1−θ)ηβ < ρ` | `tradeInnovation_condition`, `tradeInnovation_condition_iff`, `proposition_19_14_tvc` |
| Proposition 19.13, (19.55), pp. 790–791 | autarky: unique eqm, growth `(ηβ−ρ)/θ` | `proposition_19_13` (from `proposition_13_2`) |
| p. 791 | static gains depend on overlap of inputs | not formalised: narrative |
| p. 791 | trade gives each input producer the world market | `tradeInnovation_world_demand`, `tradeInnovation_world_output` |
| Proposition 19.14, p. 791 | trade: growth `(2ηβ−ρ)/θ > g^A` | `proposition_19_14`, `proposition_19_14_tvc` |
| pp. 791–792 | robustness caveats | Ex 19.29, 19.30 rows; rest narrative |
| §19.7 setup, pp. 792–793 | `Y¹ = AL¹`, `Y² = L²`, `L¹+L² ≤ 1`, CES final good, `γ = 1/2` | `equation_19_59` (closed), `LBDTradeEqm` (trade), `productCycle_ces` with weights `1/2` |
| (19.56), p. 793 | `Ȧ/A = ηL¹` | hypothesis/field in `proposition_19_15`, `proposition_19_16`; solution `learningByDoing_closedPath` |
| (19.57), p. 793 | `A_n(0) = 1`, `A_s(0) = 1−δ` | hypotheses of `proposition_19_16`, `exercise_19_32_4` |
| (19.58), p. 793; display p. 794 | `p¹A = p²`; `p¹/p² = (AL¹/(1−L¹))^{−1/ε}` | `learningByDoing_relative_price`, `equation_19_59` |
| (19.59), p. 794 | `L¹ = A^{ε−1}/(1+A^{ε−1})` | `learningByDoing_L1`, `equation_19_59`, `learningByDoing_L1_mem` |
| Proposition 19.15, p. 794 (`ε > 1`) | (19.59) for all t; `L¹(0) = 1/2`; `L¹ ↑ 1`; growth → η | `proposition_19_15`, `learningByDoing_closedPath_spec`, `learningByDoing_closed_unique`, `learningByDoing_closed_output`, `learningByDoing_L1_one`; corrected South: `learningByDoing_L1_lt_half`, `proposition_19_15_initial_printed_false` |
| Proposition 19.15, p. 794 (`ε = 1`) | `L¹ ≡ 1/2`, growth `η/2` | corrected `proposition_19_15_cobb_douglas` (A at `η/2`, income at `η/4`), `learningByDoing_cd_allocation`; `proposition_19_15_cobb_douglas_printed_false` |
| p. 794 | world relative price (printed `X²_s + X²_s`) | `learningByDoing_price`, `LBDTradeEqm`; `learningByDoing_world_price_printed_false` |
| p. 794 | comparative advantage gives full specialisation, reinforced over time | `learningByDoing_trade_static`, `learningByDoing_north_specialises` |
| Proposition 19.16, p. 795 | `L¹ = (1,0)` ∀t, `Ȧ_n/A_n = η`, `Ȧ_s = 0`, `Y_n/Y_s = A_n^{(ε−1)/ε}`, → ∞ iff ε > 1, world growth → η | `proposition_19_16`, `proposition_19_16_exists`, `proposition_19_16_income`, `proposition_19_16_divergence`, `proposition_19_16_cobb_douglas`, `proposition_19_16_world_output`, `proposition_19_16_world_growth`; ε = 1 corrected `proposition_19_16_world_cd`, `proposition_19_16_world_growth_printed_false` |
| pp. 795–796 | Young/infant-industry critique; terms-of-trade effect at ε = 1 | `proposition_19_16_cobb_douglas` (formal content); rest narrative |
| p. 795 | "infant-industry protection for T will not change the outcome" | `exercise_19_32_4` (fails at the opening date for some T; see Correction 25) |
| pp. 795–796 | trade/growth is an empirical question | not formalised: narrative |

## Exercises

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| Ex 19.1, p. 801 | prove Prop 19.1 | `exercise_19_1` (= `proposition_19_1`) |
| Ex 19.2 (first part), p. 801 | prove Prop 19.2 | `exercise_19_2`, `proposition_19_2`, `proposition_19_2_exists` |
| Ex 19.3 (1), p. 801 | `c_j/c_j'` constant | `exercise_19_3_1`, `proposition_19_3` |
| Ex 19.3 (2) | single aggregate production function | `exercise_19_3_2` (CRS `F`), `capitalFlows_world` |
| Ex 19.3 (3) | relate to Thm 5.4 | not formalised: discursive |
| Ex 19.3 (4) | global stability, uniqueness | `exercise_19_3_4`, `proposition_19_3` |
| Ex 19.4 (1), p. 802 | `b_j ≤ φk_j` leaves SS unchanged | `exercise_19_4_1` (iff `(ρ + θg − g − n)a_j ≤ φk*`; always for debtors) |
| Ex 19.4 (2) | transitional dynamics; Cor 19.1 fails | `exercise_19_4_2` (capital is continuous, `k_i/k_j ≠ 1` on `[0, T)`); full constrained dynamics not formalised (needs constrained optimal control) |
| Ex 19.5, p. 802 | US regional convergence regressions | not formalised: interpretation |
| Ex 19.6, p. 802 | AK with `ρ_j`: correlated saving and investment; FH | `exercise_19_6` (indeterminate location, no-flow allocation = Prop 11.1 economies, saving rates (11.17) strictly decreasing in `ρ_j`); FH-in-differences extension not formalised (open-ended) |
| Ex 19.7, p. 802 | prove Prop 19.4 | `exercise_19_7`, `proposition_19_4` |
| Ex 19.8, p. 802 | HO with `ρ_j`: no SS | `exercise_19_8` |
| Ex 19.9, p. 802 | `Y^K_j = B_jK_j`: characterise | `exercise_19_9` (`R_j = B_jp^K`, `x_j = ΣB_jk_j/ΣA_j`, no SS with all `c_j` constant if `B_j ≠ B_j'`, relative growth `(B_j − B_j')p^K/θ`); full dynamics not formalised |
| Ex 19.10 (1), p. 802 | general `u` | `exercise_19_10_1` (SS still `p^K = ρ + δ`; Prop 19.5 is `u`-free) |
| Ex 19.10 (2), p. 803 | labour-augmenting growth | `exercise_19_10_2` (Prop 19.5 with `A_je^{gt}`; BGP `p^K = ρ + δ + θg`) |
| Ex 19.10 (3), p. 803 | `F` without Assumption 2 | not formalised: open-ended |
| Ex 19.11, p. 803 | unit costs (19.26)–(19.27); value of χ | `exercise_19_11`, `exercise_19_11_investment`, `armingtonChi`, `exercise_19_11_ces` (CES layer for two countries/N = 1 only; continuum CES duality not formalised) |
| Ex 19.12 | derive (19.28)–(19.29) | `exercise_19_12_budget`, `exercise_19_12_costate`, `exercise_19_12_euler_of_costate`, `exercise_19_12_tvc`, `exercise_19_12` (sufficiency via Ch 8 `household_sufficiency`); Pontryagin necessity not re-proved |
| Ex 19.13(1) | (19.33) from (19.25) | `exercise_19_13_1` |
| Ex 19.13(2) | imports/GDP = τ | `exercise_19_13_2` (exact: τ(1−μ_j r_j^{1−ε}); see correction 15) |
| Ex 19.14 | rigorous global stability, Prop 19.10 | `exercise_19_14` (every `J ≥ 1`, `armington_global_stability`); Lyapunov function `exercise_19_14_lyapunov`, `armington_lyapunov_lower_bound`; `J = 2` gap proof `exercise_19_14_two` (`armington_gap_decay`, `armington_gap_tendsto`, `armington_two_bracket`, `armington_two_gap_algebra`, `armington_growth_hasDerivAt`, `armington_rpow_tau_lower`) |
| Ex 19.15(1) | derive (19.39), (19.40) | `exercise_19_15_1`, `equation_19_40` |
| Ex 19.15(2) | explain the different parameters | not formalised: discursive |
| Ex 19.15(3) | numerical illustration | `exercise_19_15_3` (ε = 3, τ = 1/4: factor 2 in ζ ⇒ income ratio 256; Solow α = 1/3: doubling s ⇒ factor √2 < 2) |
| Ex 19.16 | derive (19.42) | `exercise_19_16` |
| Ex 19.17 | prove Prop 19.11 | `exercise_19_17` |
| Ex 19.18 | prove Prop 19.12 | `exercise_19_18` (SS), `exercise_19_18_stability` (stability, every `J ≥ 1`), `exercise_19_18_stability_two` (J = 2) |
| Ex 19.19(1) | ∂g*/∂τ ambiguous | `exercise_19_19_1` (worlds with g* = 2^τ − 1 and 4·2^{−τ} − 1), `exercise_19_19_4_lower` |
| Ex 19.19(2) | τ raises (SS) welfare even when not growth | false under text's normalisation: `exercise_19_19_2_printed_false` (with `armington_symmetric_world_path`, `armington_consumption_from_capital`) — correction 16 |
| Ex 19.19(3) | interpretation | not formalised: discursive |
| Ex 19.19(4) | sufficient condition for τ to raise g* | `exercise_19_19_4` (all `ζ_j(ρ_j+g*) > 1`), `armington_exponent_lt` |
| Ex 19.20, pp. 803–804 | constant saving ⇒ degenerate SS | false: `exercise_19_20_law`, `exercise_19_20`, `exercise_19_20_printed`, `exercise_19_20_printed_false` — correction 17 |
| Ex 19.21, p. 804 | ε < 1: patient countries poorer | `exercise_19_21`, `armingtonF_strictMonoOn`; characterisation `armington_ak_steady_state_characterisation` (no ε > 1 needed) ; "why ε < 1 implausible": not formalised (discursive) |
| Ex 19.22(1) | text eqm not a country-planner eqm | `exercise_19_22_1` (marginal export revenue (1−1/ε)p < p; halving exports raises national income) |
| Ex 19.22(2)–(3) | planner eqm characterisation; lower world welfare | not formalised: the book gives no model of the planner problem (needs a re-derivation of the household problem with rents); also it cites Props 19.11–19.12 but concerns 19.10 (correction 18) |
| Ex 19.22(4) | plausibility | not formalised: opinion |
| Exercise 19.23 (1), p. 804 | monopoly price `εr_j/(ε−1)` | `exercise_19_23_1` (via `productCycle_monopoly_price`, from Ch 13 `exercise_13_2`) |
| Ex 19.23(2) | labour clearing with R&D labour; free entry | `exercise_19_23_2_labour`, `exercise_19_23_2_profit` (per-variety profit τYp^{1−ε}/ε, the return free entry equates with w/η); the dynamic free-entry value equation not formalised |
| Ex 19.23(3) | income distribution with varieties; stable | `exercise_19_23_3` (trade balance with weights N_j(ε/(ε−1))^{1−ε}; with constant variety counts the Prop 19.10–19.12 results apply with these μ_j); stability with endogenous N_j and the law of motion with monopoly profits: not formalised (model left unspecified by the exercise) |
| Ex 19.23(4) | labour + capital in innovation | not formalised: open-ended |
| Exercise 19.24, p. 804 | `ι` weakly closes the gap; when higher `ι` hurts the North | `exercise_19_24_gap`, `productCycle_priceIndex`, `productCycle_priceIndex_eq`, `productCycle_real_wages`, `exercise_19_24_north_income`, `exercise_19_24_north_deriv` (iff condition), `exercise_19_24_north_worse_off` (sufficient `(ε−1)ι ≥ η`) |
| Exercise 19.25 (1), p. 805 | price `εw^n/(ε−1)` of an uncopied good | `exercise_19_25_1` |
| Exercise 19.25 (2), (4), (5), p. 805 | equilibrium for given `N^n, N^o`; free entry and growth; effect of `ι` | not formalised: dynamic general equilibrium with monopoly pricing, numeraire and imitation not built (time) |
| Exercise 19.25 (3), p. 805 | value with imitation hazard | `exercise_19_25_3` (AKMM `quality_value`) |
| Exercise 19.26 (1), p. 805 | autarky `w^n = N^{1/(ε−1)}`, `w^s = (N^o)^{1/(ε−1)}` | `exercise_19_26_1` |
| Exercise 19.26 (2), p. 805 | when trade widens the gap | `exercise_19_26_2` |
| Exercise 19.26 (3), p. 805 | Southern welfare under trade | `exercise_19_26_3` (both regions' real wages ≥ autarky) |
| Exercise 19.27, p. 805 | prove Prop 19.13 | `proposition_19_13` |
| Exercise 19.28, p. 805 | prove Prop 19.14 | `proposition_19_14`, `proposition_19_14_tvc` |
| Exercise 19.29 (1), pp. 805–806 | world spillovers: trade no growth effect | `exercise_19_29_1`, `exercise_19_29_1_growth`, `tradeInnovation_spillover_bgp`, `tradeInnovation_entry_iff` (BGP level) |
| Exercise 19.29 (2), p. 806 | national spillovers before trade: trade raises growth | `exercise_19_29_2` (BGP level; uses Ch 13 `spillover_scale_effect`) |
| Exercise 19.29 (3), p. 806 | plausibility | not formalised: discussion |
| Exercise 19.30, p. 806 | semi-endogenous: impact effect, no long-run growth effect | `exercise_19_30_growth` (g = n/φ in both regimes), `exercise_19_30_level` (BGP `N^φ` doubles); the transition path itself not formalised |
| Exercise 19.31, p. 806 | prove Prop 19.15 | `proposition_19_15`, `proposition_19_15_cobb_douglas` |
| Exercise 19.32 (1), p. 806 | prove Prop 19.16 | `proposition_19_16` and companions |
| Exercise 19.32 (2), p. 806 | why ε = 1 does not hurt the South | `proposition_19_16_cobb_douglas` (constant ratio); explanation not formalised |
| Exercise 19.32 (3), p. 806 | ε < 1 | `exercise_19_32_3`, `exercise_19_32_3_incomes` |
| Exercise 19.32 (4), p. 806 | closed until T, then open | `exercise_19_32_4` (+ closed paths `learningByDoing_closedPath`) |
| Exercise 19.33 (1), p. 806 | bigger South: some Southern workers in sector 1 | corrected `exercise_19_33_1`; `exercise_19_33_1_printed_false` |
| Exercise 19.33 (2), p. 806 | long run; hint `L¹_s → 0` | `exercise_19_33_share` (interior Southern share); the limit not formalised (see Correction 26: the hint looks false) |
