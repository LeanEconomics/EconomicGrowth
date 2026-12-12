# Source map: Acemoglu Chapters 3 and 4

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 3, "The Solow Model and the Data", MS pp. 87–128, and Chapter
4, "Fundamental Determinants of Differences in Economic Performance", MS pp. 129–175. Pages are the
manuscript's printed pages ("MS p."). Lean names are relative to `Acemoglu.SolowData`; names from
other projects are qualified. Departures from the book are in [corrections](corrections.md).

## Chapter 3

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| (3.1), p. 88 | `Ẏ/Y = (F_A A/Y)(Ȧ/A) + (F_K K/Y)(K̇/K) + (F_L L/Y)(L̇/L)` | `equation_3_1` (partials = Fréchet derivative on coordinate vectors); helper `growthAcct_clm_apply3` |
| (3.2), p. 88 | `x = g − α_K g_K − α_L g_L` with `w = F_L`, `R = F_K` | `equation_3_2` |
| (3.3), p. 88 | estimate `x̂(t)` | not formalised: definitional (same identity as (3.2) with estimated inputs) |
| Harrod case, p. 88 | `Y = F̃(K, AL)` ⇒ `Ȧ/A = (g − α_K g_K − α_L g_L)/α_L` | `equation_3_2_harrod` (also `x = α_L Ȧ/A`); helper `growthAcct_clm_apply2` |
| (3.4), p. 89 | discrete-time residual with averaged shares | not formalised: definition / "fairly good approximation" (no precise claim); the discrete residual with one date's shares is `growthAcctResidual` (Ex 3.1) |
| (3.5)–(3.6), p. 90 | `y = A f(k)`, `k̇/k = s f(k)/k − (δ+g+n)` | restatements of Ch 2 (2.45)–(2.46): `Acemoglu.Solow.equation_2_45`, `equation_2_46`; used as hypotheses below |
| (3.7), p. 91 | `ẏ/y = g + ε_f(k) k̇/k` | `equation_3_7`; `solowConvElasticity` (= `ε_f`) |
| `ε_f ∈ (0,1)` from Asn 1, p. 91 | | `equation_3_7_elasticity` (IntensiveTechnology, `f(0) ≥ 0`, via Ch 2 `equation_2_28`) |
| first Taylor display, p. 91 | `∂(k̇/k)/∂log k` at `k*` `= (ε_f(k*) − 1)(δ+g+n)` | `equation_3_8_capital` (helper `solowConv_comp_exp_hasDerivAt`) |
| second display, p. 91 | `ẏ/y ≃ g − ε(1−ε)(δ+g+n)(log k − log k*)` | `equation_3_8_growth` (needs `f'` continuous at `k*`) |
| `log y − log y* ≃ ε_f(k*)(log k − log k*)`, p. 91 | | `equation_3_8_output` |
| (3.8), p. 92 | `ẏ/y ≃ g − (1 − ε_f(k*))(δ+g+n)(log y − log y*)` | `equation_3_8` (first-order form in `log k`), `equation_3_8_coefficient` (`Φ'(0) = −(1−ε)(δ+g+n)` for any differentiable `Φ` with `ẏ/y − g = Φ(log y − log y*)` near `k*`), `equation_3_8_speed` (= EG `convergenceSpeed` at the steady state, positive) |
| "εf(k*) = 1: AK, no convergence", p. 92 | | not formalised: immediate from the coefficient formula |
| Example 3.1, p. 92 | CD: `ε_f = α`; coefficient `(1−α)(δ+g+n)` | `example_3_1` (EG `cobbDouglas_speed`), `example_3_1_exact` (exact `Φ` for CD), `example_3_1_coefficient` (instance of `equation_3_8_coefficient`) |
| Example 3.1, pp. 92–93 | `≈ 0.054 (≈ 0.67 × 0.08)` | `example_3_1_numeric` (`4/75 ∈ (0.053, 0.054)`, `0.67·0.08 = 0.0536`) |
| Example 3.1, p. 93 | gap halved "in little more than 10 years" | `example_3_1_halving` (`10 < log(log 2/log 1.5)/(4/75) < 10.1`); see Correction 4 |
| (3.9), p. 93 | `g = b₀ + b₁ log y_{t−1} + ε` | regression model in `GrowthRegressions` (`growthRegSlope` = population OLS slope) |
| (3.10), p. 93 | country intercepts `b_{0i}` | `equation_3_10_omitted_bias` |
| p. 94 | `Cov(b_{0i}, log y) < 0` ⇒ negative bias of (3.9) | `equation_3_10_omitted_bias` (slope `= b₁ + Cov(b₀,x)/Var x`; `< b₁ ⟺ Cov < 0`); instance `equation_3_10_omitted_bias_instance`; helpers `growthReg_cov_*`, `growthReg_gaussian_var` |
| (3.11), p. 94 | `g = X'β + b₁ log y + ε` | model of `growth_regression_endogenous_control` |
| point (1), p. 95 | endogenous `X` ⇒ `b₁` inconsistent unless `X` independent of `log y` | `growth_regression_endogenous_control` (`b̂ = b₁ − Cov(X,x)Cov(ε,X)/det`; `b̂ = b₁ ⟺ Cov(X,x) = 0 ∨ Cov(ε,X) = 0`), instance `growth_regression_endogenous_control_instance` |
| point (2), p. 95 | measurement error ⇒ negative bias, negative `b̂₁` even without convergence | `growth_regression_measurement_error` (corrected: bias `−(1+b₁)Var u/(Var x+Var u)`, negative iff `b₁ > −1`), instance `growth_regression_measurement_error_instance` (helpers `growthReg_prod_memLp`, `growthReg_prod_cov`), refutation `growth_regression_measurement_bias_printed_false`; classical attenuation `growth_regression_attenuation` |
| points (3)–(5), pp. 96–97 | interpretation; levels rewriting `log y_t ≈ X'β + (1+b₁) log y_{t−1}`; world equilibrium | not formalised: discussion (the rewriting is the identity `g ≈ log y_t − log y_{t−1}`) |
| (3.12), p. 97 | panel with fixed effects | not formalised: regression specification, no claim |
| (3.13), p. 99 | `Y = F(K, H, AL)` | definitional: the third argument of `assumption_1_prime` is `X = AL` |
| Assumption 1′, p. 99 | `F` is C², has positive and diminishing marginal products, CRS in `(K, H, AL)` | `assumption_1_prime` (C² on the open orthant, continuous on the closed one); derived bundle `AugmentedMonotoneCRS`, `assumption_1_prime.monotoneCRS`, `AugmentedMonotoneCRS.swap`; instances `example_3_2_assumption_1_prime`, `augmentedTwoCD_assumption_1_prime` |
| Assumption 2′, p. 99 | Inada conditions in each of the three arguments | `assumption_2_prime`; instances `example_3_2_assumption_2_prime`, `augmentedTwoCD_assumption_2_prime` |
| Laws of motion, p. 100 | `k̇ = s_k f(k,h) − (δ_k+g+n)k`, `ḣ = s_h f(k,h) − (δ_h+g+n)h` | `augmented_law_of_motion`, `augmented_law_of_motion_h` (derived from `K̇, Ḣ, Ȧ, L̇`) |
| (3.14), (3.15), p. 100 | the steady-state equations | `equation_3_14`, `equation_3_15`; any steady state lies on `h = (s_h a)/(s_k b) k`: `augmented_steady_ratio`, `augmented_ray_value` |
| Proposition 3.1, p. 100 | unique steady state `(k*, h*)` | uniqueness under Assumption 1′ (only monotonicity and CRS are used): `proposition_3_1_unique`; existence iff `s_k F(1,ρ,X) = a` has a root: `proposition_3_1_exists_iff`; corrected existence and uniqueness (`F(K,H,0) = 0` and `F(1,ρ,X) → ∞`): `proposition_3_1`, instance `proposition_3_1_cobbDouglas`; counterexample to the printed existence claim `proposition_3_1_printed_false` (with `augmented_counterexample_assumptions`) |
| (3.16), (3.17), proof of Prop. 3.1, pp. 100–102 | slopes of the two loci are positive; the `ḣ = 0` slope is below the `k̇ = 0` slope; `f > f_k k + f_h h` | `equation_3_16_3_17` (signs and comparison of the IFT expressions; the IFT step itself is not formalised), from three-input Euler `augmented_euler` |
| Proposition 3.2, p. 102 | global stability of `(k*, h*)` from any `k(0) > 0`, `h(0)` | `proposition_3_2` (Assumption 1′, `h(0) > 0`); core `augmented_global_stability` (any `F` monotone + CRS, `δ_k ≠ δ_h` allowed); steps `augmented_max_barrier`, `augmented_path_pos`, `augmented_ratio_upper`, `augmented_ratio_lower`, `augmented_upper_barrier`, `augmented_lower_barrier`; constant path is a solution `proposition_3_2_steady_path`; `h(0) = 0` counterexample `proposition_3_2_printed_false` |
| Fig. 3.1, 3.2, pp. 101, 103 | phase diagrams | not formalised: figures (content = Props 3.1, 3.2) |
| (3.18), Example 3.2, p. 103 | Cobb–Douglas `K^α H^β (AL)^{1−α−β}`, `ŷ = k^α h^β` | `augmentedCD`, `example_3_2_assumption_1_prime`, `example_3_2_assumption_2_prime` |
| (3.19), p. 104 | closed forms of `k*`, `h*` | `cdSteadyK`, `cdSteadyH`, `equation_3_19` (they solve (3.14)–(3.15) and are the only positive solution) |
| Example 3.2 text, p. 104 | higher `s_k` raises both `k*` and `h*` | `example_3_2_comparative_statics` |
| (3.20), p. 104 | `ŷ*` in closed form | corrected `equation_3_20` (`σ_k^{α/D} σ_h^{β/D}`); `equation_3_20_printed_false` |
| p. 104 text after (3.20) | "the larger is β, the more important is s_k" | covered by correction 1 (the elasticity of `ŷ*` in `s_k` is `α/(1−α−β)`, see `equation_3_22`) |
| p. 105 | the model nests basic Solow when `α = 0` | corrected `section_3_4_nesting` (`β = 0`); `section_3_4_nesting_printed_false` |
| (3.21), p. 105 | `y*(t) = A(t) σ_k^{α/D} σ_h^{β/D}` | `equation_3_21` |
| Common technology assumption, p. 106 | `A_j(t) = Ā_j e^{gt}` | used as hypothesis form in `equation_3_22` |
| (3.22), p. 106 | log-linear BGP income | `equation_3_22` |
| Orthogonal technology assumption, p. 106 | `Ā_j = ε_j A`, `ε_j` orthogonal | not formalised: econometric assumption (no estimator modelled) |
| p. 107 | basic-Solow regression (`β = 0`), coefficients `±α/(1−α)` | `section_3_4_basic_regression`; "imposing α = 0" misprint: `section_3_4_nesting_printed_false` |
| p. 107, Table 3.1 | implied `α` from `c = α/(1−α)`; `1.42 ↦ .59`; text "around 2/3" | `section_3_4_implied_alpha`, `section_3_4_implied_alpha_value` (0.587; "around 2/3" is off) |
| (3.23), p. 108 | separated regression with coefficients `±α/D`, `±β/D` | `equation_3_23`; implied `α, β` from the two coefficients: `section_3_4_implied_alpha_beta` |
| Tables 3.1, 3.2, pp. 108–109 | estimates, adjusted R², implied α, β | not formalised: data |
| §3.4.3, pp. 109–110 | correlation of `Ā_j` with investment biases OLS estimates of α, β and R² upward | not formalised: no econometric model is specified in the text |
| p. 110 | predicted log gap `α/(1−α−β)(ln 12 − ln 0.4) = 0.66 × … ≈ 2.24`; `e^{2.24} − 1 ≈ 8.5` | `section_3_4_schooling_coefficient` (the coefficient is `β/(1−α−β)`), `section_3_4_schooling_coefficient_printed_false`; `section_3_4_log_gap` (∈ (2.244, 2.26)), `section_3_4_income_ratio` (∈ (8.39, 8.4)) |
| (3.24), p. 110 | Mincer `ln w = X'γ + φS`; one more year raises earnings by the factor `e^φ` | `equation_3_24` |
| (3.25), p. 111 | `R_j = α (K_f/(A_j H_f))^{−(1−α)}` | `equation_3_25`; equal `K/(AH)` across firms `section_3_5_capital_ratio` |
| p. 112 | `w_j = (1−α) α^{α/(1−α)} A_j R_j^{−α/(1−α)}` | `section_3_5_wage` |
| p. 112 | `Y_j = (1−α) α^{α/(1−α)} R_j^{−α/(1−α)} A_j H_j` | corrected `section_3_5_income` (no factor `1 − α`); `section_3_5_income_printed_false` |
| p. 112 | `exp(0.10×12) ≃ 3.3`, `exp(0.06×12) ≃ 2.05` | `section_3_4_mincer_ratio` |
| (3.26), p. 113 | `Y_j = K_j^α (A_j H_j)^{1−α}` | `hallJonesOutput` (definition), `hallJonesOutput_log` |
| p. 113 | `H_j = exp(φ S_j) L_j` | `section_3_5_human_capital` (special case of the sum below) |
| p. 114 | `H_j = Σ_S e^{φ(S) S} L_j(S)` | `humanCapitalStock` (definition), `section_3_5_human_capital` |
| p. 114 | perpetual inventory `K_j(t+1) = (1−δ)K_j(t) + I_j(t)`, δ = 0.06 | not formalised: data construction |
| pp. 114–115 | `Ŷ_j = K_j^{1/3}(A_US H_j)^{2/3}`, `A_US` fits the US exactly | `section_3_5_predicted_base` |
| p. 115 | `A_j/A_US = (Y_j/Y_US)^{3/2}(K_US/K_j)^{1/2}(H_US/H_j)` | `section_3_5_productivity_ratio` |
| Figs. 3.3–3.6, pp. 115–116 | predicted vs actual income, implied TFP | not formalised: data/figures |
| (3.27), p. 117 | levels accounting across countries with average shares | not formalised: a definition (the cross-country analogue of (3.4)); its exact Cobb–Douglas case is `exercise_3_11_1` |
| (3.28), p. 118 | `log Y_j = α log K_j + (1−α) log H_j + α log A_j` | corrected `equation_3_28` (last term `(1−α) log A_j`); `equation_3_28_printed_false` |
| p. 118 | OLS on (3.28) is biased if `log A_j` is correlated with `log K_j`, `log H_j` | not formalised: econometric remark |
| (3.29), p. 120 | net factor exports `X_j = A_j K_j − c_j Σ_i A_i K_i` (and for `H`) | `treflerMap`, `treflerMap_apply`, `equation_3_29_sum_zero`, `equation_3_29_idempotent`, `equation_3_29_ker`, `equation_3_29_rank` (rank `N − 1`), `equation_3_29_solutions`, `equation_3_29_solvable_iff` (solvable iff `Σ X = 0`), `equation_3_29_productivity` (`A' = A + λ c/K`), `equation_3_29_normalised` (unique after normalising one country) |
| p. 120 | "the `2 × N` equations can be solved for the same number of unknowns" | `equation_3_29_printed_false` |
| (3.30), (3.31), p. 120 | conditional factor price equalisation `R_j/A^k_j = R_j'/A^k_j'`, `w_j/A^h_j = w_j'/A^h_j'` | not formalised: equilibrium conditions stated as assumptions, nothing derived |
| Figs. 3.7–3.8, pp. 121–122 | Trefler's productivity estimates | not formalised: data/figures |

### Chapter 3 exercises

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| Exercise 3.1, p. 126 | `x̂/x` arbitrarily large/small with beginning or end shares; role of factor proportions | `growthAcctResidual`, `growthAcct_residual_error`, `exercise_3_1_bias_begin`, `exercise_3_1_bias_end`, `exercise_3_1_same_proportions`, `exercise_3_1_cobbDouglas`, `exercise_3_1_ratio`, `exercise_3_1_technology` (`k^{1/2}+k^{1/4}` is an `IntensiveTechnology`), `growthAcct_ex31_hasDerivAt`, `growthAcct_ex31_values`, `exercise_3_1`, `exercise_3_1_arbitrary` |
| Exercise 3.2, p. 127 | wage `βY` ⇒ growth accounting biased | `exercise_3_2` (error `(α_L − β)(g_L − g_K)`), `exercise_3_2_cobbDouglas` (instance, bias `−1/300`) |
| Exercise 3.3, p. 127 | exact CD analogue of (3.8); rate as a function of `log y` | `solowConvExactPhi`, `exercise_3_3`, `exercise_3_3_deriv`, `solowConvSecant` (+ `_of_ne`, `_zero`, `_strictMono`), `solowConvExactSpeed`, `solowConvExactSpeed_eq`, `exercise_3_3_speed_strictAnti` |
| Exercise 3.4, p. 127 | time for the gap to fall from 100% to 10% | `exercise_3_4_gap` (via App. B `equation_B_8_unique`), `exercise_3_4` (`T = log(log 2/log 1.1)/β ∈ (37.1, 37.3)` for `β = 4/75`); numerics `solowConv_log_bounds`, `solowConv_exp_le` |
| Exercise 3.5, p. 127 | heterogeneous `δ, s, n` ⇒ (3.10) form | `exercise_3_5`, `exercise_3_5_cobbDouglas` |
| Exercise 3.6, p. 127 | prove Proposition 3.2 | `exercise_3_6` (= `proposition_3_2`) |
| Exercise 3.7, p. 127 | effect of `s_k`, `s_h`, `n` on `k*`, `h*` | `exercise_3_7_sk`, `exercise_3_7_sh` (both rise), `exercise_3_7_n` (both fall); general `exercise_3_7_monotone`, `exercise_3_7_strict` (monotone comparative statics, no IFT), steps `augmented_compstat_core`, `augmented_compstat_strict_core` |
| Exercise 3.8, p. 127 | growth accounting with `F(K, H, AL)`; how to use data | `exercise_3_8`; data-use part not formalised (discussion) |
| Exercise 3.9 (1), p. 127 | steady state of Solow with `F(K, H)`, `H` fixed | `exercise_3_9_1` (`K* = k* H`, unique; uses Ch. 2 `proposition_2_7`) |
| Exercise 3.9 (2), p. 127 | 10% `h` ↔ `a`% earnings ⇒ 10% `H` gives `a`% steady-state output; compare impact effect | `exercise_3_9_2` (earnings linear in `h`, so `a = 10`; steady-state output rises 10%; impact strictly between 0 and 10%) |
| Exercise 3.10, pp. 127–128 | equal `K/Y` ⇒ equal `R` under CRS | `exercise_3_10` (via Ch. 2 `equation_2_14`, `WeakIntensiveTechnology.average_strictAnti`) |
| Exercise 3.11 (1), p. 128 | estimate `A` differences from `L, K, Y`, `σ_K` | `exercise_3_11_1` (Cobb–Douglas: share `= σ`; exact levels-accounting identity) |
| Exercise 3.11 (2), (3), p. 128 | interpretation; what extra data with `H` | not formalised: interpretation / data |
| Exercise 3.11 (4), p. 128 | quality-of-schooling differences show up as `A` differences | `exercise_3_11_4` (`Â_i = A q_i`, `Â_i/Â_j = q_i/q_j`) |

## Chapter 4

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| §4.1, pp. 129–133 | proximate vs fundamental causes | not formalised: narrative |
| §4.2 technology, p. 134 | `Y = A L^α Z^{1−α}`, `Z = 1` | `simonKremerModel` with `θ = 1` (printed) or `θ = 1 − α` (corrected) |
| (4.1), (4.2), p. 134 | `Ȧ = λL`, `L = φY` | `simonKremerModel` (`μ = 0`, `β = 1`) |
| (4.3), p. 134 | `Ȧ = λφ^{1/(1−α)} A` | corrected `equation_4_3`; refutation `equation_4_3_printed_false`; reductions `simonKremer_reduction`, `simonKremer_fixedPoint`, `simonKremer_printed_reduction` |
| (4.4), p. 134 | `A(t) = exp(λφ^{1/(1−α)}t) A(0)` | corrected `equation_4_4` (uniqueness on `[0,∞)`, `simonKremer_exp_unique`), `equation_4_4_exists`; refutation `equation_4_4_printed_false` (printed model has no path on `[0,∞)`), actual printed dynamics `simonKremer_printed_blowup` |
| (4.5), p. 135 | `Y = φ^{α/(1−α)} A`, growth at `λφ^{1/(1−α)}` | corrected `equation_4_5`; refutation `equation_4_5_printed_false` |
| (4.6), p. 135 | `Ȧ/A = λL` | `simonKremerModel` with `μ = 1` |
| (4.7), p. 135 | `A(t) = 1/(A(0)^{−1} − λφ^{1/(1−α)} t)`, take-off | corrected `equation_4_7` (uniqueness + `T ≤ t*`), `equation_4_7_exists` (existence on `[0,t*)`, `A → ∞`), `equation_4_7_unique` (`Ȧ = cA²` without positivity); refutation `equation_4_7_printed_false` |
| general scalar ODE `Ȧ = cA^p` | | `simonKremer_power_invariant`, `simonKremer_power_unique`, `simonKremer_power_lifespan`, `simonKremerPowerPath`, `simonKremerPowerPath_zero`, `simonKremer_powerPath_hasDerivAt`, `simonKremer_powerPath_tendsto`, `simonKremer_power_exists_blowup`, `simonKremer_power_sublinear`, `simonKremer_model_of_path` |
| §4.2 discussion, pp. 135–136 | Europe vs Asia populations; scale models not fundamental causes | not formalised: empirical/narrative |
| §4.3, pp. 136–143 | luck, geography, institutions, culture | not formalised: narrative |
| §4.4, pp. 143–162 | Korea; Reversal of Fortune; settler-mortality IV; colonial identity (Figs 4.1–4.13) | not formalised: empirical |
| §4.5–4.9, pp. 162–173 | which institutions; disease (Figs 4.14–4.15); political economy; references | not formalised: empirical/narrative |
| Exercise 4.1, p. 174 | derive (4.3)–(4.4) | `exercise_4_1` (corrected technology) |
| Exercise 4.2, p. 174 | derive (4.7); compare with (4.4); plausibility | `exercise_4_2` (+ `equation_4_7_exists`, `equation_4_4_exists` for the contrast); comparison/plausibility not formalised (discussion) |
| Exercise 4.3(1), p. 174 | constant income per capita | `exercise_4_3_1` (`Y/L = 1/φ`, any technology, (4.1) or (4.6)) |
| Exercise 4.3(2), p. 175 | `L = φY^β`, `β ∈ (0,1)`: laws of motion of `A`, `Y/L` | `exercise_4_3_2_population`, `exercise_4_3_2_income`, `exercise_4_3_2_linear` (+ `_exists`), `exercise_4_3_2_scale`; "justify"/"more reasonable?" not formalised |
| Exercise 4.4, p. 175 | Sachs, tropical underdevelopment | not formalised: discussion |
