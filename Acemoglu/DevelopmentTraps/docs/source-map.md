# Source map: Acemoglu Chapter 21

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 21, "Structural Transformations and Market Failures in Development", MS pp. 849–923. Pages are the manuscript's printed
pages ("MS p."). Lean names are relative to `Acemoglu.DevelopmentTraps`; names from other projects are qualified.
Departures from the book are in [corrections](corrections.md).

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| (21.1)–(21.2), p. 852–854 | log OLG, wage `w = (1−α)K^α` | `finDev_wage`, `finDev_wage_pos`, `finDev_wage_strictMono` |
| §21.1 `V^N`, `V^F`, p. 854 | values of not joining / joining | `finDev_valueN`, `finDev_valueF`, `finDev_value_diff` |
| (21.3), p. 854 | join iff `W ≥ W* = ξ/(1−(q/Q)^{β/(1+β)})`, `W* > ξ > 0` | `equation_21_3`, `finDev_threshold_pos`, `finDev_threshold_gt` |
| §21.1, p. 854–855 | `W*` independent of `R(t+1)` (log utility) | `section_21_1_threshold_indep_R` |
| (21.4), p. 855 | participation `= 1 − G(W*/w(K))`, nondecreasing in `K` | `equation_21_4`, `section_21_1_participation_mono` |
| (21.5), p. 855 | law of motion (split form) | `finDev_next`, `equation_21_5` |
| p. 855 | "`K(t+1)` increasing in `K(t)`" (strictly, slope ≥ `βq/(1+β)·Δw`) | `section_21_1_next_strictMono` (+ `finDev_return_sub_ge`, `finDev_threshold_join`) |
| p. 855 | threshold "`W*/q(1−α)K^α`" (stray `q`) | `section_21_1_cutoff_printed_false` |
| p. 855 | growth for small `K` | `exercise_21_2_1` |
| point (1), p. 855 | development raises participation | `section_21_1_participation_mono` |
| point (2), p. 856 | lower `ξ`, more participation | `section_21_1_participation_anti_xi` |
| points (3)–(4), p. 856 | richer join first; unequalising effect | not formalised: informal (follows from the threshold rule `equation_21_3`) |
| point (5), p. 856 | `l̲ ≥ W*/w(K)` ⇒ everyone joins, `K' = sQ(w − ξ)` | `section_21_1_full_participation` |
| Kuznets discussion, p. 856–857 | Kuznets curve | not formalised: narrative |
| (21.6), p. 859 | bracket; FOC `n = y/η₀`, max value `y²/(2η₀) − y` | `malthus_bracket`, `section_21_2_1_fertility`, `malthus_bracket_max`, `malthus_bracket_gap` |
| p. 860–861 | "`c(t) = w(t)`" | `section_21_2_1_consumption` (needs `y > 2η₀`), `section_21_2_1_consumption_printed_false` |
| (21.7)–(21.9), p. 859–860 | output, accounting, wage `(1−α)L^{−α}` | `malthus_wage`, `malthus_wage_strictAnti` |
| (21.10), p. 861 | `L' = (1−α)^{1/(1+α)}η₀^{−1/(1+α)}L^{1/(1+α)}` | `equation_21_10`, `equation_21_10_book_form`, `malthus_next`, `malthus_next_eq_solow` |
| p. 861 | increasing, concave | `section_21_2_1_next_strictMonoOn`, `section_21_2_1_next_strictConcaveOn` |
| (21.11), p. 861 | unique steady state `L* = ((1−α)/η₀)^{1/α}` | `equation_21_11`, `malthus_steady_unique`, `malthus_next_steady`, `malthus_steady_eq_solow` |
| p. 861, Fig. 21.2 | globally stable, monotone; explicit path | `section_21_2_1_global_stability`, `section_21_2_1_path_closed_form` |
| p. 861 | wages fall while population rises (and conversely) | `section_21_2_1_wages` |
| p. 861 | `c* = (1−α)(L*)^{−α} = η₀` | `section_21_2_1_consumption_steady`, `section_21_2_1_consumption_tendsto` |
| (21.12)–(21.16), p. 862–863 | technologies, wages `w_U`, `w_S = X` | modelled by `malthus_wage`, `malthus_bracket (η₁X) X` (definitional) |
| (21.17), p. 863 | `n^U = w_U/η₀ = (1−α)U^{−α}/η₀` | `equation_21_17` |
| (21.18), p. 863 | `n^S = η₁⁻¹` | `equation_21_18` |
| p. 863 | quality–quantity: `n^S < n^U` unless `w_U` low | `section_21_2_2_quality_quantity` |
| `V^U`, `V^S`, p. 863 | values (corrected) | `demogTransition_VU`, `demogTransition_VS`, `section_21_2_2_VU`, `section_21_2_2_VS`, `section_21_2_2_VU_printed_false`, `section_21_2_2_VS_printed_false` |
| p. 863 | never all skilled (`V^U → ∞` as `U → 0`) | `section_21_2_2_VU_tendsto`, `section_21_2_2_never_all_skilled` |
| (21.19), p. 863 | equilibrium needs `V^U ≥ V^S`; `V^U ≥ −η₀/2` | `section_21_2_2_VU_ge` |
| strict condition, p. 864 | `X(0)/η₁ < (1−α)²L(1)^{−2α}/η₀` (printed) | corrected = `demogTransition_VS η₁ X₀ < demogTransition_VU α η₀ L₁` (definitional with `section_21_2_2_VU/VS`); printed refuted in `equation_21_20_printed_false` (3rd conjunct) |
| (21.20), p. 864 | pure-Malthus condition | `equation_21_20` (corrected), `equation_21_20_sharp`, `equation_21_20_printed_false` |
| (21.21), p. 864 | `U(t+1)` | `equation_21_21`, `equation_21_21_book_form`, `equation_21_21_printed_false`, `section_21_2_2_first_lines_printed_false` |
| (21.22), p. 864 | `S(t+1) = (1−u)η₁⁻¹L(t)` | `equation_21_22`, `equation_21_22_printed_false`, `section_21_2_2_first_lines_printed_false` |
| (21.23), p. 864 | indifference in terms of `u, L` | `equation_21_23` (fully corrected), `equation_21_23_book_indifference`, `equation_21_23_printed_false`, `demogTransition_wage_at_U` |
| p. 864–865 | transition dynamics, growth → `η₁⁻¹` | not formalised: book calls the dynamics "somewhat involved" and only sketches them |
| §21.3.1 setup, p. 866 | `Y^A(t) = B^A L^R(0)` (misprint for `L^R(t)`) | not formalised: misprint only (Correction 12); rural output enters only through the wage `B^A` |
| urban wage, p. 868 | `w^U = f(k) − k f'(k)`; positive, below `f`, strictly increasing | `surplusLabourWage`, `surplusLabour_wage_pos`, `surplusLabour_wage_strictMono`, `surplusLabour_wage_continuousOn` |
| (21.24), p. 867 | `K̇ = sF(K, L^U) − δK` | hypothesis `hK` of `equation_21_27` (intensive form `F(K,L) = L f(K/L)`) |
| (21.25), p. 868 | `∂F(K(0),1)/∂L > B^A` | hypothesis `h25` of `equation_21_28` (`w(K(0)) > B^A`) |
| (21.26), p. 868 | migration rule (differential inclusion) | `surplusLabourMigration` (corrected interval), rates `equation_21_26_rate`; printed interval empty `equation_21_26_printed_empty` (Correction 13) |
| (21.27), p. 868 | `k̇ = s f(k) − (δ + μν)k` | `equation_21_27` (any migration rate `m(t)`; `m = μ` in the migration regime) |
| no migration, p. 868 | `w^U ≤ B^A` ⇒ `k̇ = s f(k) − δk` | `equation_21_26_rate` (`m = 0` when `w^U < w^R`) + `equation_21_27` with `m = 0` |
| (21.28), p. 868 | unique `k̄` with `w(k̄) = B^A` | `equation_21_28` (also `k̄ < K(0)`) |
| (21.29), p. 869 | steady state `s f(k̂)/k̂ = δ` | `equation_21_29` (reuses `Solow1956.Neoclassical.existsUnique_steadyState`, `steadyCapital_spec`, `steadyCapital_eq`) |
| `ν(t)` declines with migration, p. 869 | `L^R = L^R(0)e^{−μt}`, `ν ↓ 0`; `ν̇ = −mν(1+ν)` | `section_21_3_1_rural_decay` (reuses `equation_B_6_unique`), `section_21_3_1_nu_decay`, `section_21_3_1_nu_hasDerivAt` |
| case 1, p. 869 | migration at rate `μ` forever: `k` falls then rises, converges to `k̂` | `section_21_3_1_case_one`; explicit instance `section_21_3_1_case_one_instance` (`f = k^{1/2}`, `s = δ = μ = 1`, `L^R = (3/4)e^{−t}`, `k(0) = 1/4`; Bernoulli `x = K^{1/2}`, integrating factor) and `section_21_3_1_case_one_instance_applies`; general convergence `section_21_3_1_tendsto_khat` (halves `surplusLabour_eventually_gt`, `surplusLabour_eventually_lt`); instance `section_21_3_1_tendsto_khat_instance` |
| case 2, p. 869 | plateau at `k̄` with interior migration rate; plateau ends | `section_21_3_1_plateau_rate_pos`, `section_21_3_1_case_two`, instance `section_21_3_1_case_two_instance` |
| dual-economy discussion, p. 870 | output gains, "market failure" caveats | not formalised: informal discussion |
| §21.3.2 setup, pp. 871–872 | `Y^M = X F(L^U, Z)`, `Ẋ = ηL^U X^ζ` | hypotheses of `section_21_3_2_no_trap` |
| wage equalisation, p. 872 | `w^M − ξ = w^A`, `X φ̃(L^U) = B^A + ξ` | `communityEnfEqm` (with the corner `L^U = 1`), `section_21_3_2_eqm_existsUnique` |
| `L^U = φ(X/(B^A+ξ))`, p. 873 | `φ` increasing | `section_21_3_2_eqm_mono`, `section_21_3_2_eqm_mono_X`; needs `min{·,1}`: `section_21_3_2_printed_false`, `section_21_3_2_sqrt_eqm`, `section_21_3_2_sqrt_assumptions` (Correction 14) |
| S-shape, p. 873 | Figure 21.3 | partly: `X` increasing and unbounded, full urbanisation in finite time `section_21_3_2_no_trap`; the S-shape itself not formalised (informal) |
| "may even lead to a development trap", p. 872 | trap possible | false in the stated model: `section_21_3_2_trap_printed_false`, `section_21_3_2_no_trap` (Correction 15) |
| greater `ξ` slows change/migration, p. 874 | growth and paths decreasing in `ξ` | `section_21_3_2_eqm_anti_xi`, `section_21_3_2_growth_anti_xi`, `section_21_3_2_slower_with_xi` (via `communityEnf_path_comparison`); instance `section_21_3_2_path_instance` |
| static vs dynamic trade-off in `ξ`, p. 874 | conjecture | not formalised: informal (consumption not defined in the text) |
| §21.3.3 (21.30), p. 875 | LP over allocations | `dualEconomyFeasible`, `dualEconomyOptimal` (over finite measures) |
| (21.31), p. 875 | FOC `A_h ≤ λ_L + hλ_H` | `dualEconomyKKT`; sufficiency `equation_21_31_weak_duality`, `equation_21_31_sufficient`; complementary slackness `equation_21_31_support`, `equation_21_31_support_of_optimal` |
| two-point solution, p. 875 | all skilled at `h̄`, rest at `0` | `dualEconomyTwoPoint`, `section_21_3_3_twoPoint_feasible`, `section_21_3_3_twoPoint_value`; optimal iff chord `section_21_3_3_twoPoint_optimal_iff`; printed sufficient condition refuted `section_21_3_3_printed_false` (Correction 16); densities `section_21_3_3_density_lt`, `section_21_3_3_density_not_attained` (Correction 17) |
| §21.4 (21.32)–(21.33), pp. 876–877 | limit price `χ`, valid for `χ ≤ 1/α` | `section_21_4_limit_price` (reuses `bigPush_markup_strictMonoOn`) |
| (21.34), p. 877 | `π = δA` | `frontierDelta`, `equation_21_34` |
| `δ` increasing for `χ ≤ 1/α`, p. 877 | monotonicity | `section_21_4_delta_strictMonoOn` (on `(0, 1/α]`) |
| (21.35)–(21.37), pp. 877–878 | frontier growth, `g = η + γ̄ − 1`, firm productivity | hypotheses of `equation_21_38` |
| (21.38), p. 878 | `a(t) = (η + γa(t−1))/(1+g)` | `equation_21_38`, `frontierLine`, `frontierIter`, `frontierLine_sub_fixed`, `equation_21_38_closed`, `equation_21_38_tendsto`, `equation_21_38_diverges`, `equation_21_38_limit_one` |
| "γ > 1+g ⇒ a → 1", p. 879 | convergence claim | false: `equation_21_38_printed_false` (Correction 18) |
| (21.39)–(21.40), p. 879 | two regimes; `γ̄ > γ`, `γ < 1+g`, `η̄ > η` | `frontierThresholdStep`, `frontierThresholdIter` (+ `_of_lt`, `_of_le`, `_succ`); instance `section_21_4_instance`; misprint `γ̄ > γ` for `η̄ > η` p. 879 (Correction 19), not formalised (wording) |
| (21.41), p. 880 | `â = (η̄−η)/(γ̄−γ) ∈ (0,1)` | `frontierAhat`, `equation_21_41`, `equation_21_41_gt`, `equation_21_41_mem`; `∈ (0,1)` needs `η̄−η < γ̄−γ`: `equation_21_41_printed_false` (Correction 20) |
| configuration (1), p. 881 | growth-maximising: upper envelope, growth > `g`, `a → 1` | `section_21_4_growth_maximizing` (with `frontier_line0_bounds`, `frontier_threshold_lt_one`, `section_21_4_threshold_tendsto_one`) |
| configuration (2), pp. 882–883 | underinvestment `a_r(δ) < â`: converges, slower on `(a_r, â)` | `section_21_4_underinvestment` (`a_r` a parameter; its derivation from AAZ 2006 not formalised: cited, not derived in the text) |
| configuration (3), pp. 883–884 | sclerotic `â < a_r(δ)`: converges, slower on `(â, a_r)` | `section_21_4_sclerotic` (needs `a_r < a_trap`, Correction 21) |
| configuration (4), pp. 884–885 | trap `a_trap = η̄/(1+g−γ)` | `frontierAtrap`, `section_21_4_atrap_fixed`, `section_21_4_atrap_lt_one`, `section_21_4_ahat_lt_atrap`, `frontier_line1_lt_atrap`, `section_21_4_threshold_trap`, `section_21_4_nonconvergence_trap` |
| policy discussion, pp. 885–886 | government intervention | not formalised: informal |
| §21.5 preferences/budget, p. 887 | CRRA utility | `bigPush_utility`, `bigPush_welfare` |
| (21.42)–(21.43), p. 888 | technologies, labour clearing; `Y(1) = L`, `Y(2) ∈ {L, αL}` | used as inputs of `section_21_5_profit_N`, `section_21_5_profit_I`, `section_21_5_wage_one_of_demand` |
| `w(1) = 1`, no-adoption `w(2) = 1`, p. 889 | competitive pricing | not formalised separately: marginal-cost pricing with unit labour input (definitional) |
| (21.44)–(21.45), p. 889 | `R̂ = β⁻¹` | `equation_21_44` |
| (21.46), p. 889 | `y = p^{−ε}Y` | `equation_21_46` |
| monopoly price, p. 890 | `p = ε/(ε−1) · w/α` | `bigPush_markup_hasDerivAt`, `bigPush_markup_strictMonoOn`, `bigPush_markup_strictAntiOn`, `section_21_5_monopoly_price` |
| (21.47) and `p* = w(2)`, p. 890 | limit price | `equation_21_47_limit_price`, `equation_21_47_limit_price_unique` |
| per-unit profit, (21.48), p. 891 | `((α−1)/α)w^{1−ε}Y` | `equation_21_48` |
| `w(2) = 1`, p. 891 | income accounting | `section_21_5_wage_one`, `section_21_5_wage_one_of_demand`; second root of the accounting identity `section_21_5_income_accounting_second_root` (Remark A) |
| (21.49), p. 891 | `R̃ = β⁻¹(αL/(L−F))^θ > R̂` | `equation_21_49`, `equation_21_49_gt`, `equation_21_49_theta_zero` (Remark B) |
| `π^N(2)`, `Δπ^N`, p. 892 | no-one-else-invests profits | `section_21_5_profit_N`, `section_21_5_delta_pi_N` |
| `π^I(2)`, `Δπ^I`, p. 892 | all-invest profits | `section_21_5_profit_I`, `section_21_5_delta_pi_I` |
| (21.50)–(21.51), p. 892 | multiplicity iff (21.51) | `equation_21_51`; `θ = 0` case `section_21_5_theta_zero`; instances `equation_21_51_instance_linear`, `equation_21_51_instance` |
| Pareto dominance, p. 893 | investment equilibrium better | `exercise_21_8` |
| closing critique, pp. 893–894 | multiple equilibria vs steady states | not formalised: informal |
| §21.6.1 preferences/budget, p. 895 | log warm-glow problem, optimal `e = δw` | `noBorrowing_log_saving_optimal`, `equation_21_53` |
| (21.52), p. 895 | nonconvex accumulation `h' = e^γ` if `e ≥ 1`, else `h̄` | `noBorrowing_next` (def) |
| (21.53), p. 895 | `e = δ A h` | `equation_21_53`, `noBorrowing_next` |
| (21.54), p. 895 | `δA > 1 > δAh̄` | hypotheses `hdA`, `hbar1` of the theorems below |
| §21.6.1, p. 896 | `h(0) < (δA)⁻¹` ⇒ `h(t) = h̄` for `t ≥ 1` | `section_21_6_1_low_basin` |
| §21.6.1, p. 896 | `h(0) > (δA)⁻¹` ⇒ monotone convergence to `h* = (δA)^{γ/(1-γ)} > 1` | `section_21_6_1_high_basin` (also at `=`), `noBorrowing_high_invariant`, `noBorrowing_hstar_fixed`, `noBorrowing_one_lt_hstar`, `noBorrowing_concave_branch`, `noBorrowing_params`, `noBorrowing_hstar_pos`, `noBorrowing_concave_fixed_unique` |
| Figure 21.8, p. 896 | two steady states `h̄`, `h*`, basins split at `(δA)⁻¹` | `section_21_6_1_steady_states`, `section_21_6_1_longRun_tendsto` (`noBorrowing_longRun`) |
| p. 897 | any fraction can end at `h̄` (many steady states of the distribution) | `section_21_6_1_longRun_tendsto` (dynasty-by-dynasty limit) |
| p. 897 | multiple equilibria vs multiple steady states discussion | not formalised: narrative |
| p. 898 | no general inequality–growth result (two-class example) | `section_21_6_1_inequality_ambiguous` |
| §21.6.2 preferences, `U_s, b_s, U_u, b_u`, p. 899 | value `log y + log((1-δ)^{1-δ}δ^δ)`, bequest `δy` | `section_21_6_2_indirect_utility`, `galorZeira_incomeS`, `galorZeira_incomeU` |
| (21.55), p. 899 | investing profitable at the lending rate | `equation_21_55_unconstrained` |
| threshold `f`, p. 900 | constrained agent invests iff `x ≥ f` | `section_21_6_2_threshold`, `section_21_6_2_threshold_utility`, `galorZeira_f` |
| Figure 21.9, p. 900 | `f < h` | `section_21_6_2_f_lt_h` |
| (21.56), p. 900 | piecewise-linear wealth map | `galorZeira_next`, `galorZeira_bu/bs/bn`, `galorZeira_next_eq_max_min`, `galorZeira_next_continuous`, `galorZeira_next_strictMono` |
| `x*`, p. 900; `x̄_U`, `x̄_S` (Figure 21.9) | steady states and ordering `x̄_U < f < x* < h < x̄_S` | corrected `section_21_6_2_steady_states` (`GalorZeiraParams`, instance `galorZeira_params_instance`), `galorZeira_xS_gt_h_iff`, `galorZeira_next_sign`, `galorZeira_xU/xS/xstar`, `GalorZeiraParams.r_lt_i`; printed "exists when `i` large enough": `section_21_6_2_large_i_printed_false` |
| p. 901 | `x(0) < x*` ⇒ `x(t) → x̄_U`; `x(0) > x*` ⇒ `x(t) → x̄_S` | `section_21_6_2_low_basin`, `section_21_6_2_high_basin` |
| p. 901 | smaller `i` lets more agents escape | `section_21_6_2_xstar_strictMono` |
| p. 901–902 | partial-equilibrium shortcomings; Banerjee–Newman discussion | not formalised: narrative |
| (21.57), p. 902 | aggregator `H = (∫ h^{(σ-1)/σ} dμ)^{σ/(σ-1)}` | `benabou_H`, `benabou_rho` |
| p. 902 | `σ → ∞`: `H` = mean | `section_21_6_3_sigma_top`, `benabou_rho_tendsto_atTop` |
| p. 902–903 | spread lowers `H` for `σ > 0`, raises it for `σ < 0` | `section_21_6_3_mean_preserving_spread` (log-normal family) |
| p. 903 | "`σ → -∞` gives `H = max hᵢ`" | refuted: `section_21_6_3_sigma_bot_printed_false`, `section_21_6_3_two_point_printed_false`; limit `section_21_6_3_two_point_sigma_bot`, `benabou_rho_tendsto_atBot`; corrected (`σ → 0⁻`): `section_21_6_3_sigma_zero_left` |
| (21.58), p. 903 | `h' = ξ B h^α N^β H^γ`; neighbourhood aggregator `N` | used in `exercise_21_15_*` (log form) |
| (21.59), p. 904 | `ln h(0) ~ N(m₀, Δ₀²)`, `ln ξ ~ N(-ω²/2, ω²)` | `benabou_shockLaw` |
| (21.60), p. 904 / Ex 21.15 | log-normality preserved | `benabou_gaussian_closure`, `exercise_21_15_segregation`, `exercise_21_15_integration` |
| (21.61)–(21.62), p. 904 | segregation / integration accumulation | `exercise_21_15_segregation`, `exercise_21_15_integration` |
| (21.63)–(21.64), p. 905 / Ex 21.16 | mean and variance recursions | `exercise_21_16_segregation`, `exercise_21_16_integration`, `benabou_segMean/segVar/intMean/intVar`, `benabou_sqNN` |
| p. 905 | `ε < 1` ⇒ `m̂_{t+1} < m_{t+1}`, `Δ̂²_{t+1} < Δ²_{t+1}` | `section_21_6_3_one_step` (needs `0 < ε`, `β > 0`, `Δ_t² > 0`) |
| p. 905 | `Δ∞² = ω²/(1-(α+β)²) > Δ̂∞² = ω²/(1-α²)` | `section_21_6_3_variance_limits`, `benabou_varInf_lt`, `benabou_affine_forced_tendsto` |
| p. 906 | `m∞`, `m̂∞` (printed with `s²`) | `section_21_6_3_mean_limits`, `benabou_segMeanInf`, corrected `benabou_intMeanInf` |
| p. 906 | `ln Y(t) = m_t + ((σ-1)/σ)Δ_t²/2`, `ln Y(∞)`, `ln Ŷ(∞)` | `section_21_6_3_log_output`, `benabou_logH`, `section_21_6_3_logY_limits`, `benabou_logYseg`, `benabou_logYint` |
| p. 906 | closing remarks (Acemoglu 1997b, political economy) | not formalised: narrative |
| §21.7 opening, pp. 907–908 | motivation | not formalised: narrative |
| (21.65)–(21.67), p. 908 | `y = f(k,x)`, `ẋ = g`, `k̇ = sf - δk` | the vector fields in `exercise_21_19_1/2/3`, `section_21_7_*` |
| p. 909, Figure 21.10 | `f_x ≡ 0`: vertical `k̇ = 0` locus, upward `ẋ = 0` locus, global stability | `section_21_7_xdot_locus_slope`, `section_21_7_global_stability_fx_zero` (with uniform mean reversion, Lipschitz `g`), `unifiedTrap_forced_decay` |
| p. 909 | `f/k > f_k` by strict concavity | corrected `section_21_7_average_product` (needs `f(0,x) ≥ 0`); `section_21_7_average_product_printed_false`, `unifiedTrap_sqrt_sub_one_concave` |
| p. 909 | `f_x > 0`: `k̇ = 0` locus upward sloping | `exercise_21_19_1`, `unifiedTrap_implicit_slope`, `unifiedTrap_clm_apply` |
| p. 909–910, Figure 21.11 | multiple steady states, typically locally stable | `exercise_21_19_4` (example), `unifiedTrap_local_stability`, `exercise_21_19_2` |
| p. 911 | multiplicity needs large `f_x` | contrapositive of `exercise_21_19_3_unique` |
| p. 911, Figure 21.12 | small `f_x`: unique, globally stable steady state | `exercise_21_19_3_unique`; global: `exercise_21_19_3_global_unconditional` (from `unifiedTrap_CooperativeConvergence_holds`; conditional form `exercise_21_19_3_global`) |
| p. 912 | cumulative-process discussion | not formalised: narrative |
| §21.8 Taking Stock, pp. 912–913 | summary | not formalised: narrative |
| §21.9 References, pp. 913–916 | literature | not formalised: narrative |

## Exercises

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| Ex 21.1, p. 916 | portfolio split; qualitative results unchanged? | PARTIAL, two-point risky return: `exercise_21_1_optimal_share`, `exercise_21_1_certainty_equivalent`, `exercise_21_1`, `finDev_optimalShare_bounds`, `finDev_threshold_strictMono`; the effect on the aggregate map (21.5) not formalised (see below) |
| Ex 21.2(1), p. 916 | `K'` increasing; growth "when `K(t) > K̄`" | `section_21_1_next_strictMono`; corrected `exercise_21_2_1` (growth for `K < K̄`); `exercise_21_2_1_printed_false` |
| Ex 21.2(2), p. 916 | multiple steady states? | `exercise_21_2_2` (two steady states `1/16`, `4`); intuition in docstring |
| Ex 21.2(3), p. 916 | sufficient condition for unique `K*`; direction | `exercise_21_2_3` (autarky at `K_Q`); `exercise_21_2_3_printed_false` |
| Ex 21.3, p. 916–917 | stochastic Malthus | `exercise_21_3_law`, `exercise_21_3_log_ar1`, `exercise_21_3_band_invariant`, `exercise_21_3_log_bound`, `exercise_21_3_wage_cycle`, `malthus_stochPath`; misprint `exercise_21_3_printed_false`; "plot" not formalised |
| Ex 21.4, p. 917 | full dynamics of (21.26)–(21.27) | partial: `exercise_21_4` (convergence for every regime sequence with rates in `[0,μ]` and `ν → 0`), `exercise_21_4_migration_starts`, plus the case theorems above; existence of solutions of the differential inclusion (Filippov) and the full phase portrait not formalised |
| Ex 21.5, p. 917 | welfare-maximising `ξ` | not formalised: open-ended; the text does not specify consumption along the equilibrium path |
| Ex 21.6(1), p. 917 | price system supporting the allocation | `exercise_21_6_1` |
| Ex 21.6(2), p. 917 | derive (21.31) | `exercise_21_6_2` (multipliers of the two-point solution), sufficiency `equation_21_31_sufficient`; general necessity of (21.31) over all measures (concave-envelope duality) not formalised |
| Ex 21.6(3), p. 917 | sufficient conditions for `h̄` to absorb all skilled | `exercise_21_6_3` (chord), `exercise_21_6_3_convex` |
| Ex 21.6(4), p. 917 | no worker at `h̄` although `A_{h̄}` largest | `exercise_21_6_4` |
| Ex 21.6(5), p. 917 | more than two technologies | `exercise_21_6_5` (ties, linear `A`); only with ties: `equation_21_31_support` |
| Ex 21.7(1), p. 917 | threshold `ā` for vertical integration | `exercise_21_7_1`, `exercise_21_7_1_always_integrate` |
| Ex 21.7(2), p. 918 | contrast with growth maximisation | `exercise_21_7_2` |
| Ex 21.8, p. 918 | Pareto dominance | `exercise_21_8` (uses `bigPush_utility_tangent`, reusing `Acemoglu.NeoclassicalGrowth.detrend_crra_tangent`), instance `exercise_21_8_instance` |
| Ex 21.9, p. 918 | convex accumulation ⇒ unique globally attracting `h*`; role of nonconvexity | `exercise_21_9`, `exercise_21_9_nonconvexity` |
| Ex 21.10(1), p. 918 | uniform spread raises long-run mean when poor, lowers when rich | `exercise_21_10_poor`, `exercise_21_10_rich`, `exercise_21_10_small_dispersion`, `noBorrowing_uniformShare`, `noBorrowing_uniformShare_eq`, `noBorrowing_longRunMean` |
| Ex 21.10(2), p. 918 | other distributions | not formalised: open-ended question |
| Ex 21.10(3), p. 918 | same in Galor–Zeira | `exercise_21_10_3_poor`, `exercise_21_10_3_rich` |
| Ex 21.10(4), p. 918 | discussion | not formalised: discussion |
| Ex 21.11(1), p. 918 | small bounded noise: both traps survive | `exercise_21_11_1`, `galorZeira_noisyNext`, `galorZeira_noisyNext_close` |
| Ex 21.11(2), p. 919 | unbounded-above noise: unique ergodic distribution, everyone eventually skilled | partial: `exercise_21_11_2_reach` (one-step reachability), `exercise_21_11_2_absorbing` (skilled region absorbing when `δw_s > h`); the probability-one / ergodicity statement is not formalised (needs an i.i.d. shock process and Borel–Cantelli/Markov-chain theory) |
| Ex 21.11(3), p. 919 | why (21.68) | `exercise_21_11_3` (indirect utility = income: risk neutrality) |
| Ex 21.12(1), p. 919 | monitoring per unit: `i = r + m` | `exercise_21_12_1` |
| Ex 21.12(2), p. 919 | fixed cost: `i = r + M/(h-x)`; characterise | `exercise_21_12_2` (rate; investment decision independent of `x`) |
| Ex 21.12(3), p. 919 | confiscation with probability `p` | `exercise_21_12_3` (incentive constraint ⟺ credit limit `x ≥ h - pλw_s/(1+r)`) |
| Ex 21.12(4), p. 919 | which scenario is most sensitive to `w_s` | not formalised: comparative discussion |
| Ex 21.13(1), p. 920 | indirect utility; no work below wage 1 | `exercise_21_13_1`, `exercise_21_13_1_reservation` |
| Ex 21.13(2), p. 920 | interpret assumption | `exercise_21_13_2` (gains at wage 1; implies `1 < v̄ < ṽ`) |
| Ex 21.13(3), p. 920 | why borrowing constraints | not formalised: explanation |
| Ex 21.13(4), p. 920 | self-employment preferred iff `v > v̄` | `exercise_21_13_4`, `banerjeeNewman_vbar` |
| Ex 21.13(5)–(6), p. 920 | demand and supply correspondences | `banerjeeNewman_demand`, `banerjeeNewman_supply` (defs, as printed) |
| Ex 21.13(7), p. 920 | excess supply ⇒ `v = 1` | `exercise_21_13_7` (needs demand `> 0`) |
| Ex 21.13(8), p. 921 | excess demand ⇒ `v = v̄` | `exercise_21_13_8` (needs `G_t(w*) > 0`) |
| Ex 21.13(9), p. 921 | bequest rules | `exercise_21_13_1` (bequest `δy` attains the optimum) |
| Ex 21.13(10), p. 921 | steady-state wealths `w_w, w_se, w_e`; trap at `v = 1` | `exercise_21_13_10`, `exercise_21_13_10_trap`, `banerjeeNewman_ww/wse/we` |
| Ex 21.13(11), p. 921 | path dependence and output comparison | not formalised: needs the full distribution dynamics `G_t` |
| Ex 21.13(12), p. 921 | discussion | not formalised: discussion |
| Ex 21.14, p. 921 | why (21.57) cannot be a production function | not formalisable ("explain"); analytic core `exercise_21_14_not_quasiconcave` |
| Ex 21.15, p. 921 | derive (21.60) | `exercise_21_15_segregation`, `exercise_21_15_integration` |
| Ex 21.16, p. 921 | derive (21.63)–(21.64) | `exercise_21_16_segregation`, `exercise_21_16_integration` |
| Ex 21.17, p. 921 | when is `ln Ŷ(∞) > ln Y(∞)` | `exercise_21_17`, `exercise_21_17_integration_wins`, `exercise_21_17_segregation_wins` |
| Ex 21.18(1), p. 922 | interpret/derive wage by Nash bargaining | not formalised |
| Ex 21.18(2), p. 922 | common `k*`; spread lowers output | partial: `exercise_21_18_2_profit`, `exercise_21_18_2_optimal_k`, `acemogluMatching_power_argmax`, `exercise_21_18_2_output_mono`, `exercise_21_18_2_spread` (the threshold `η*` below which no firm fires is assumed, not derived) |
| Ex 21.18(3)–(5), pp. 922–923 | two groups, `φ(t)` dynamics, threshold `φ̄` | not formalised (long; left for a later pass) |
| Ex 21.18(6), p. 923 | compare with §21.6.3 | not formalised: discussion |
| Ex 21.19(1), p. 923 | `k̇ = 0` locus upward when `f_x > 0` | `exercise_21_19_1` |
| Ex 21.19(2), p. 923 | local stability for small `f_x` | `exercise_21_19_2`, `unifiedTrap_local_stability`, `unifiedTrap_lyapunov_decay`, `unifiedTrap_V`, `unifiedTrap_dV`, `unifiedTrap_V_bounds`, `unifiedTrap_sos_lower`, `unifiedTrap_cauchy`, `unifiedTrap_dV_split`, `unifiedTrap_dV_bound`, `unifiedTrap_amgm` |
| Ex 21.19(3), p. 923 | bound on `f_x` ⇒ unique steady state, globally stable | uniqueness `exercise_21_19_3_unique`, `unifiedTrap_locus_deriv`; global: `exercise_21_19_3_global_unconditional`; planar cooperative convergence (Hirsch) proved as `unifiedTrap_CooperativeConvergence_holds` (definitions `unifiedTrap_CooperativeConvergence`, `unifiedTrap_CooperativeConvergenceFor`; helpers `unifiedTrap_cooperative_quadrant_invariant`, `unifiedTrap_cooperative_eventual_sign`) |
| Ex 21.19(4), p. 923 | parameterised multiplicity example | `exercise_21_19_4`, `unifiedTrap_example_F_deriv`, `unifiedTrap_example_G_deriv` |
