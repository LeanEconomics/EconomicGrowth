# Source map: Acemoglu Chapter 10

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 10, "Human Capital and Economic Growth", MS pp. 383–416. Pages
are the manuscript's printed pages ("MS p."). Lean names are relative to `Acemoglu.HumanCapital`;
names from other projects are qualified. Departures from the book are in
[corrections](corrections.md).

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| (10.1), p. 384 | objective `∫ e^{−(ρ+ν)t} u(c)` | `separation_utility` |
| (10.2)–(10.3), p. 384 | `ḣ = G(t, h, s)`, `s ∈ S(t) ⊂ [0, 1]` | `separation_Feasible` |
| p. 384 | earnings `w(1 − s)(h + ω)` | inside `separation_earnings` |
| (10.4), p. 384 | lifetime budget | `separation_cost` (left side), budget in `separation_JointOptimal` |
| Theorem 10.1, pp. 384–385 | separation theorem, both directions, `u` strictly increasing | `theorem_10_1` (horizon `D` of positive measure), `theorem_10_1_finite` (`(0, T]`), `theorem_10_1_infinite` (`(0, ∞)`, `r > 0`); abstract core `separation_abstract`; definitions `separation_JointOptimal`, `separation_EarningsOptimal`, `separation_ConsumptionOptimal`, `separation_Admissible` (instance `separation_admissible_const`) |
| (10.5), p. 385 | PV earnings | `separation_earnings` |
| proof of Thm 10.1, p. 385 | cost of the shift `(1 − e^{−rT})ε/r` | `separation_shift_cost_finite` |
| p. 385 | fails with imperfect markets / leisure | see Exercise 10.2 |
| p. 386 | `h(S) = η(S)`, (10.6) `ḣ = g_h h`, (10.7) `ẇ = g_w w` solved | `schooling_exp_ode` |
| (10.8)–(10.9), p. 386 | PV of schooling `S` = `η(S)w(0)e^{−(r+ν−g_w)S}/(r+ν−g_h−g_w)` | `equation_10_9`, `exercise_10_3`; `schooling_value` |
| p. 386 | "η concave ⇒ objective strictly concave" | false: `equation_10_9_concave_printed_false` (statement `equation_10_9_concave_printed`) |
| (10.10), p. 386 | unique `S*` characterised by `η'/η = r + ν − g_w` | corrected `equation_10_10` (FOC point is the unique maximiser; objective rises then falls), `equation_10_10_unique`, existence under crossing `equation_10_10_exists`, printed existence false `equation_10_10_printed_false`; helper `schooling_ratio_antitone` |
| p. 386 | `S*` falls with `r`, `ν`, rises with `g_w` | `schooling_comparative_statics` (helper `schooling_Sstar_anti`) |
| (10.11), p. 387 | "integrating (10.10)": `ln η(S*) = const + (r+ν−g_w)S*` | corrected `equation_10_11` (FOC at every `S`); printed step false `equation_10_11_printed_false` |
| p. 387 | `W(S, t) = e^{g_w t} e^{g_h(t−S)} η(S)` | inside `equation_10_12` (with `w(0)`) |
| (10.12), p. 387 | Mincer equation | `equation_10_12` (under the hypothesis of `equation_10_11`) |
| p. 387 | calibration `γ ≈ 0.10` | not formalised: numerical illustration |
| (10.13), p. 388 | `ḣ = φ(sh) − δ_h h` | `benPorath_Feasible` |
| p. 388 | Inada conditions `φ'(0) = ∞`, `φ'(x) → 0` as `x → h(0)` | inconsistent with `φ` strictly increasing, strictly concave, C¹: `equation_10_13_inada_printed_false` (statement `equation_10_13_inada_printed`); usable form `x* < h(0)` (hypothesis of `benPorath_optimal`) |
| p. 388 | objective `∫ e^{−(r+ν)t}(1 − s)h` | `benPorath_objective` (printed `exp(−(r+ν))` lacks `t`) |
| p. 388 | Hamiltonian and necessary conditions | `equation_10_14`, `benPorath_costate_display`, `equation_10_15`; FOCs + TVC along the optimum in `benPorath_optimal`; Pontryagin necessity not formalised (programme decision: sufficiency only) |
| (10.14), p. 389 | `1 = μφ'(x)` | `equation_10_14` |
| p. 389 | `μ̇/μ = r + ν + δ_h − sφ'(x) − (1 − s)/μ` | `benPorath_costate_display` |
| (10.15), p. 389 | `μ̇/μ = r + ν + δ_h − φ'(x)` | `equation_10_15` |
| (10.16), p. 389 | `x* = φ'^{-1}(r + ν + δ_h)` exists, unique | `equation_10_16` |
| p. 389 | `x*` higher when `r`, `δ_h` low, life expectancy high | `equation_10_17` (first conclusion) |
| (10.17), p. 389 | `h* = φ(x*)/δ_h`, unique, decreasing in `r, ν, δ_h` | `equation_10_17`, `benPorath_hstar` |
| p. 389 (implicit) | `x* < h*` | `benPorath_xstar_lt_hstar` |
| (10.18), p. 390 | `ẋ/x = (r+ν+δ_h − φ'(x))/ε_{φ'}(x)`, `ε_{φ'} > 0` | `equation_10_18` |
| Fig. 10.1, p. 390 | saddle path `x ≡ x*`; `s(0)h(0) = x*`; `h` rises, `s` falls | `benPorath_optimal` (feasibility, `sh = x*`, `s ∈ (0, 1)`, FOCs with `μ = 1/φ'(x*)`, TVC, `h → h*`, monotonicity, catching-up optimality), `benPorath_mangasarian` (sufficiency after `x = sh`), `benPorath_path_unique`, `benPorath_path`, `benPorath_s`, helpers `benPorath_path_zero`, `benPorath_path_continuous`, `benPorath_path_hasDerivAt`, `benPorath_xs_lt_path`; instance `benPorath_sqrt_instance` (`φ = 2√x`). Instability of the other phase paths not formalised (optimality and uniqueness of the candidate are proved instead) |
| Fig. 10.2, p. 391 | `h` increasing | `benPorath_optimal` (`h(0) < h*` case) |
| p. 391 | original Ben-Porath: schooling phase, hump shape | see Exercise 10.6 |
| (10.19)–(10.22), pp. 392–393 | two-capital planner | competitor hypotheses in `proposition_10_1` |
| (10.23), p. 394 | current-value Hamiltonian | `exercise_10_9` |
| p. 394 | necessary conditions; concavity ⇒ sufficiency | `exercise_10_9`; sufficiency proved directly in `proposition_10_1` (catching-up) |
| p. 394 | `μ_k = μ_h` | `equation_10_24` |
| (10.24), p. 394 | `f_k − f_h = δ_k − δ_h` | `equation_10_24` |
| p. 394 | `h = ξ(k)`, unique, increasing, differentiable | `exercise_10_10`, `exercise_10_10_continuous`, instance `exercise_10_10_instance` |
| Proposition 10.1, p. 395 | reduction to one-sector Cass model; two ODEs; TVC; `h = ξ(k)` | `proposition_10_1` (corrected TVC), `PhysHumanPrimitives`, `physHuman_reduced`, envelope `physHuman_reduced_deriv`, `physHuman_reduced_le`, `physHuman_dominate`, `physHuman_kappa`, `physHuman_kappa_hasDerivAt`, `physHuman_tangent`, `physHuman_clm_apply`; instance `proposition_10_1_instance`. Uses Ch 8 `saddle_exists`, `saddle_catchingUp_of_solution`, `household_linear_ode` (global saddle path with disinvestment) |
| p. 395 | balance at once: jump in `i_h`, `i_k` if `k(0)/h(0)` off (10.24) | `proposition_10_1` conclusion `h₀ = ξ(k₀) ↔ (k(0), h(0))` is the starting point (otherwise the stocks jump at `t = 0`) |
| p. 395 | with `i_k, i_h ≥ 0` imbalances persist | `exercise_10_14_persistence`, `exercise_10_14_lower_bound` (see Exercise 10.14) |
| p. 395–396 | distortions: `c + (1+τ)(i_k + i_h) ≤ f` | `physHuman_distorted_steady` |
| (10.25), p. 396 | `Y(τ)/Y(τ') = ((1+τ')/(1+τ))^{(α_k+α_h)/(1−α_k−α_h)}` | `equation_10_25` |
| p. 396 | `8² ≈ 64` | `equation_10_25_example` (exact) |
| p. 396 | caveats on human-capital responses | not formalised: discussion |
| §10.5 preferences, (10.26)–(10.28), p. 397–398 | warm-glow utility, `h = a e`, budget `c + b ≤ m` | `warmGlowUtility` (definition); (10.26)–(10.28) enter as hypotheses of `equation_10_32`, `equation_10_34` |
| (10.29), p. 398 | CRS ⇒ `F_KH = −(K/H) F_KK ≥ 0` | `equation_10_29` (identity and strict `> 0` under Assumption 1); helpers `warmGlow_intensive_differentiable`, `warmGlow_FK_eq` |
| `δ = 1` remark, p. 398 | full depreciation (see Ex. 10.8) | see `exercise_10_8` |
| `y = f(κ)`, (10.30), p. 398–399 | output per unit of human capital; `κ = K/H` | hypotheses of `equation_10_36` (`κ t = K t / h t`) |
| (10.31), p. 399 | `R = f'(κ)`, `w = f − κ f'` | `equation_10_31_income` (`w H + R K = f(κ) H`) |
| (10.32), p. 399 | `c = η m`, `b = (1 − η) m` | `equation_10_32` (upper bound `m` on the budget set), `equation_10_33` (attained) |
| (10.33), p. 399 | indirect utility `m − γ(h/a)` | `equation_10_33`, `exercise_10_16` |
| (10.34), p. 399 | FOC `a w = γ'(h/a)` | `equation_10_34` (sufficient, strict: unique maximiser), `equation_10_34_necessary`; helper `warmGlow_strict_tangent` |
| (10.35), p. 399 | common `h(κ) = a γ'^{-1}(a w(κ))`, no income effects | `equation_10_35` (maximiser independent of bequest), `equation_10_35_strictMono` (`h` increasing in `κ`) |
| `K(t+1) = (1−η) f(κ) h`, (10.36), p. 400 | law of motion | `equation_10_36` |
| (10.37), p. 400 | unique `κ* = (1 − η) f(κ*)` | `equation_10_37` (Ch 2 `discreteSolow_existsUnique_steady`, `s = 1 − η`, `δ = 1`); helper `warmGlow_f_strictMono` |
| Proposition 10.2, p. 400 | unique positive steady state | `proposition_10_2` |
| stability remark, p. 400 | "typically stable" | `proposition_10_2_convergence` (global monotone convergence), core `warmGlow_orbit` (EG `Solow1956.DiscreteTime.Map.attracting_orbit`), `warmGlow_diagonal`; instance `warmGlow_cobbDouglas_instance` (with `warmGlow_cobbDouglas_foc`) |
| no-imbalance remark, p. 400 | `κ*` pinned down | content of `proposition_10_2` |
| §10.6 matching and sharing rule, p. 401 | `W = λ F(k, h)` | `externalityF`, `externalityWorkerFOC` |
| (10.38), p. 402 | firm's expected profit; common `k̂`; FOC | `externality_firm_foc` (FOC at an interior optimum), `externality_firm_unique` (FOC has one root: all firms choose the same `k̂`) |
| worker objective and FOC, p. 402 (= (10.40)) | `λ a F_h = γ'(h/a)` | `equation_10_40` (necessity); `externality_foc_unique` (unique `ĥ_i(k)`) |
| `ĥ_i(k)` increasing, p. 402 | by (10.29) | `externality_foc_mono_k`; `externality_foc_ratio_mono` (`k/ĥ(k)` increasing) |
| `ĥ_i` strictly concave, p. 402–403 | "since γ is strictly convex" | FALSE: `proposition_10_3_concavity_printed_false` (Correction 2) |
| market clearing / open economy, p. 403 | `R(t) = R*` | hypothesis of `proposition_10_3` |
| (10.39), p. 403 | LHS decreasing in `k̂` | `externalityRate`, `equation_10_39` (corrected argument) |
| Proposition 10.3, p. 403 | unique `k̂`; unique `ĥ_i(k̂)`; `ĥ_i` increasing; lower `R*` raises `k̂`, `ĥ_i` | `proposition_10_3` (uniqueness and comparative statics; existence not general, see "could not do"); hypotheses instantiated by `externality_cobbDouglas_foc`; existence instance in `proposition_10_5` |
| Prop 10.3, no-activity equilibrium, p. 403 | `k̂ = 0`, `ĥ_i = 0` mutual best responses | `proposition_10_3_no_activity` |
| (10.40), p. 403 | worker FOC | `externalityWorkerFOC`, `equation_10_40` |
| planner FOCs, `h̄_i(k) > ĥ_i(k)`, p. 404 | planner = FOC with `λ = 1` | `externality_foc_mono_lam`, `proposition_10_4` |
| Proposition 10.4, p. 404 | underinvestment in physical and human capital | `proposition_10_4` (`h̄ > ĥ` pointwise, `k̄ > k̂`, `h̄_j(k̄) > ĥ_j(k̂)`) |
| Proposition 10.5, p. 404 | output 0 at `λ ∈ {0,1}`; interior `λ*` maximises output | `proposition_10_5` (one type, Cobb–Douglas, `γ = e²/2`: existence and uniqueness of output of the positive equilibrium for `λ ∈ (0,1)`, `Y(0) = Y(1) = 0`, maximiser in `(0,1)`), `proposition_10_5_endpoints` (any `f`: no positive activity at `λ = 0, 1`); `externalityRatio`, `externalityOutput` |
| imbalance discussion, pp. 404–405 | `λ → 1`: `k̂ → 0` | not formalised: informal limit discussion (content in `proposition_10_5`) |
| pecuniary externalities discussion, p. 405 | | not formalised: narrative |
| (10.41), p. 406 | two-type firm FOC | `equation_10_41` |
| (10.42), p. 406 | two-type worker FOC; `ĥ_1 > ĥ_2` | `externality_foc_mono_a`; part (i) of `proposition_10_6` |
| Proposition 10.6, p. 406 | rise in `χ` raises `k̂`, type-2 investment and earnings | `proposition_10_6` (with `externality_F_strictMono_k`, `externality_F_strictMono_h`) |
| §10.7, pp. 406–408 | human capital externalities: Rauch (1993) cross-city regressions, Acemoglu–Angrist (2000) compulsory-schooling IV, Moretti, Ciccone–Peri; global externalities | not formalised: empirical |
| (10.43), p. 409 | `Y = A L` | not formalised: definitional |
| frontier `Ȧ_F/A_F = g_F`, p. 409 | `A_F(t) = A_F(0) e^{g_F t}` | `nelsonPhelps_frontier` (App. B `equation_B_6_unique`) |
| `Ȧ = gA + φ(h) A_F`, `φ(0) = 0`, `φ(h) = g_F − g` for `h ≥ h̄`, p. 409 | | `nelsonPhelps_phi_zero`, `nelsonPhelps_phi_full` |
| solution for `A(t)`, p. 410 | closed form | corrected `nelsonPhelpsPath`, `nelsonPhelps_solution_hasDerivAt`, `nelsonPhelps_solution` (every solution); `nelsonPhelps_solution_printed_false` (Correction 1) |
| "growth faster when `φ(h)` higher", p. 410 | | `nelsonPhelps_growth_rate_strictMono` (growth rate), `nelsonPhelps_level_strictMono` (level) |
| `A(t) → φ(h) A_F(t)/(g_F − g)`, p. 410 | ratio limit | `nelsonPhelps_ratio_tendsto` |
| §10.8 empirical discussion (Foster–Rosenzweig, Benhabib–Spiegel), pp. 410–411 | | not formalised: empirical |
| §10.9–10.10, pp. 411–414 | taking stock, references | not formalised: narrative |

## Exercises

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| Exercise 10.1, p. 414 | discrete-time separation theorem | `exercise_10_1` (finite horizon), `exercise_10_1_infinite`; `separation_FeasibleDisc`, `separation_earningsDisc`, `separation_FeasibleDiscInf`, `separation_AdmissibleDiscInf` |
| Exercise 10.2 (1), p. 414 | example: `a ≥ 0` breaks separation; borrowing at `r' > r` | `exercise_10_2_borrowing`, `exercise_10_2_wedge` (two-period discrete-time examples), helper `separation_exp_sum_bound` |
| Exercise 10.2 (2), p. 414 | example: leisure in utility breaks separation | `exercise_10_2_leisure` (two-period discrete-time example) |
| Exercise 10.3, p. 414 | (10.8) ⇒ (10.9) | `exercise_10_3`, `equation_10_9` |
| Exercise 10.4, p. 414 | higher `r` ⇒ less schooling; regression bias | first part `exercise_10_4`; regression question not formalised (econometric discussion) |
| Exercise 10.5, pp. 414–415 | `ḣ = sφ(h) − δ_h h`: `s = 1` on `[0, T]`, then `s*` | not formalised: the Hamiltonian is linear in `s` and not jointly concave in `(h, s)` (no convexifying change of variables like `x = sh`); needs a bang–singular sufficiency argument the libraries do not have |
| Exercise 10.6, p. 415 | finite-horizon Ben-Porath: `s = 1`, interior, `s = 0` phases | not formalised: constrained controls (`s ∈ [0, 1]` binding at both ends) on a finite horizon with a free endpoint; a three-phase construction plus a constrained Mangasarian argument; too large for this pass |
| Exercise 10.7, p. 415 | Assumptions 1–2 ⇒ (10.29) | `exercise_10_7` (strict, Assumption 1 suffices) |
| Exercise 10.8, p. 415 | dynamics unchanged with `δ < 1` | `exercise_10_8_income` (wage, hence (10.35), unchanged; income `(f + (1−δ)κ)H`), `exercise_10_8` (unique steady state `κ* = (1−η)(f(κ*) + (1−δ)κ*)`, global convergence) |
| Exercise 10.9, p. 415 | (10.23) jointly concave | `exercise_10_9` |
| Exercise 10.10, p. 415 | `ξ` exists, unique, increasing, C¹ | `exercise_10_10` (with the range hypothesis), `exercise_10_10_continuous` |
| Exercise 10.11, p. 415 | prove Prop 10.1; Euler in `f_h − δ_h` | `proposition_10_1` (fourth and fifth conclusions) |
| Exercise 10.12 (1)–(3), p. 415 | consumer problem, competitive equilibrium, equilibrium = optimum | `exercise_10_12` (decentralisation: the planner path with `R_k = f_k`, `R_h = f_h`, `w = f − k f_k − h f_h`, `r = f_k − δ_k` is household-optimal via Ch 8 `household_sufficiency`, firms maximise profit, no arbitrage); `physHumanEx_firm`, `physHumanEx_noArbitrage` (any equilibrium holding both assets satisfies (10.24)), `physHumanEx_budget_eq_resource`. The converse (every equilibrium is the optimum) follows from these plus uniqueness of the optimum; uniqueness of the two-sector optimum is not formalised |
| Exercise 10.13 (1)–(4), pp. 415–416 | labour-augmenting progress: detrending, steady state, BGP, why faster `H` accumulation | `physHumanEx_detrend`, `physHumanEx_detrend_euler`, `exercise_10_13_steady` (`f_k = ρ + δ_k + θg`, `f_h = ρ + δ_h + θg`), `exercise_10_13_bgp` (all stocks, `H` included, grow at rate `g`). Not formalised: the definition of the decentralised equilibrium with growth (as in 10.12) and the transitional dynamics (would combine `proposition_10_1` with Ch 8's detrended `proposition_8_7`) |
| Exercise 10.14, p. 416 | optimal path with `i_k, i_h ≥ 0` | analytic parts only: `exercise_10_14_lower_bound` (`k(t) ≥ k(0)e^{−δ_k t}`), `exercise_10_14_persistence` (an initial imbalance persists on some `[0, ε)`), `exercise_10_14_corner` (Hamiltonian maximisation over `i_k, i_h ≥ 0` puts all investment in the stock with the higher shadow price). Not formalised: existence and optimality of the corner-then-balanced path (state-dependent control constraints; needs a maximum principle or a constrained Mangasarian argument plus an existence construction) |
| Exercise 10.15, p. 415 | derive (10.25) | `equation_10_25`, `physHuman_distorted_steady` |
| Exercise 10.16, p. 416 | derive (10.32)–(10.33) | `exercise_10_16` |
| Exercise 10.17, p. 416 | conditions for local stability of `κ*` | `exercise_10_17` (γ' strictly increasing + continuous equilibrium map ⇒ global, hence local, stability); instance `warmGlow_cobbDouglas_instance` |
| Exercise 10.18, p. 416 | closed economy: rise in `a_1` ⇒ dynamic externality | `exercise_10_18` (this-period output rises, next-period capital `(1−η)Y` rises, type-2 next-period investment rises); the rest ("analyze the economy") not formalised: open-ended |
| Exercise 10.19, p. 416 | prove Prop 10.5 | `exercise_10_19` (via `proposition_10_5`, one-type Cobb–Douglas case) |
