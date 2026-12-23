# Source map: Acemoglu Chapter 2

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 2, "The Solow Growth Model", MS pp. 31–85. Pages are the
manuscript's printed pages ("MS p."); proposition numbers match the published book (see the
numbering note in [corrections](corrections.md)). Lean names are relative to `Acemoglu.Solow`;
names from other projects are qualified (EconomicGrowth's `Solow1956`, `DiscreteTime` and
`UzawaModern`, AKMM's `AKMMSolow`, Miao's `DifferenceEquations`, our `AcemogluDifferentialEquations`).
Departures from the book are in [corrections](corrections.md).

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| Assumption 1, p. 35 | `F(K,L,A)`: C² in `(K,L)`, `F_K,F_L > 0`, `F_KK,F_LL < 0`, CRS | `assumption_1` (A > 0; C² on the open orthant, continuous on the closed one); instance `example_2_1_assumption_1` |
| Definition 2.1, p. 35 | homogeneity of degree `m` in `(x,y)`, extra args `z` | `definition_2_1` (`λ > 0`, `z : Z` any type); instance `theorem_2_1_instance` |
| Theorem 2.1, p. 36 | Euler `m g = g_x x + g_y y`; `g_x, g_y` homogeneous of degree `m − 1` | `theorem_2_1`; pointwise `production_euler_at`; `production_dx_homogeneous(_at)`, `production_dy_homogeneous(_at)` (no differentiability needed) |
| (2.3), p. 36 | labour market clearing | not formalised: definitional (`L = L̄`) |
| (2.4)–(2.6), p. 39 | firm's problem; FOCs `w = F_L`, `R = F_K` | `equation_2_5_2_6` (interior maximiser ⇒ FOCs) |
| `r = R − δ`, p. 38 | interest rate | not formalised: definition |
| Proposition 2.1, p. 39 | zero profits, `Y = wL + RK` | `proposition_2_1` (via `production_euler_at`, `m = 1`), `proposition_2_1_prices`; AKMM `solow_euler` is the degree-one analogue |
| Assumption 2, p. 40 | Inada conditions on `F_K`, `F_L` | `assumption_2`; instance `example_2_1_assumption_2` |
| Asn 1–2 ⇒ intensive form (bridge) | `f(k) = F(k,1,A)` is a neoclassical technology | `production_intensiveTechnology` (`IntensiveTechnology`, `f(0) ≥ 0`), `production_technology` (EG `Technology`, if `F(0,1,A) = 0`, via EG `technology_of_second_derivative`), `IntensiveTechnology.of_technology` |
| (2.7)–(2.10), (2.11), p. 41 | accounting ⇒ `C = (1−s)Y`, `K(t+1) = sF + (1−δ)K` | `equation_2_11`; nonnegativity `equation_2_11_nonneg` |
| Definition 2.2, p. 42 | equilibrium path `(K,Y,C,w,R)` | `definition_2_2`; existence and uniqueness of `K`: `definition_2_2_exists` |
| (2.12)–(2.13), p. 42 | `y = F(K/L,1,A) = f(k)` | `production_intensive_form` |
| (2.14), p. 43 | `R = f'(k) > 0`, `w = f(k) − k f'(k) > 0` | `equation_2_14` |
| Example 2.1, pp. 43–44 | Cobb–Douglas satisfies Asn 1–2; `y = A k^α`; `R = αA k^{−(1−α)}`, `w = (1−α)A K^α L^{−α} = f − k f'` | `productionCobbDouglas`, `example_2_1_assumption_1`, `example_2_1_assumption_2`, `example_2_1_intensive`, `example_2_1_prices`; `example_2_1_A_zero` (why `A > 0`) |
| (2.16), p. 44 | `k(t+1) = s f(k(t)) + (1−δ) k(t)` | `discreteSolowMap` (= EG `next f s δ 1`, `discreteSolowMap_eq_next`), `equation_2_16` |
| Definition 2.3, p. 44 | steady-state equilibrium: `k(t) = k*` ∀t | `definition_2_3`; `definition_2_3_iff` (⇔ stationary point of (2.16)) |
| (2.17), p. 44 | `f(k*)/k* = δ/s` | in `proposition_2_2` |
| `k = 0` stationary iff `f(0) = 0`, pp. 44–45 | | `proposition_2_2_zero` |
| Figure 2.3, pp. 45–46 | `f(0) = ε > 0`: unique steady state | `proposition_2_2_f0_pos` (unique among all `k ≥ 0`), `proposition_2_5_f0_pos` |
| Proposition 2.2, p. 46 | unique `k* > 0`, (2.17), (2.18) `y* = f(k*)`, (2.19) `c* = (1−s) f(k*)` | `proposition_2_2` (`f(0) ≥ 0`, any `δ > 0`), core `discreteSolow_existsUnique_steady` (weakly concave); EG form `proposition_2_2_technology` (EG `steady_state_equilibrium`, `steady_eq`) |
| Prop 2.2 proof, p. 46 | `f(k)/k → ∞` at 0, `→ 0` at ∞ | `proposition_2_2_limits` |
| (2.20), p. 47 | `(f/k)' = −w/k² < 0` | `equation_2_20`; strict decrease `WeakIntensiveTechnology.average_strictAnti` |
| Figure 2.5, p. 48 | non-existence / non-uniqueness without Asn 1–2 | not formalised (figure); EG has `DiscreteTime.no_positive_fixed_without_dilution`, `linear_technology_multiple_fixed` |
| Proposition 2.3, p. 48 | `k*, y*` rise with `a, s`, fall with `δ` (`f = a f̃`) | `proposition_2_3` (EG `acemoglu_capital_partials`, `acemoglu_output_partials` with `n = 0`); `proposition_2_3_steady` (identifies `k*(a,s,δ) = steadyCapital h (s a) δ`) |
| Prop 2.3 proof, p. 48 | `∂k*/∂s = δ k*²/(a s² w*)` | corrected `proposition_2_3_saving` (`δ k*²/(s² w*)`); `proposition_2_3_printed_ne`, `proposition_2_3_printed_false` |
| (2.21), p. 49 | `c* = f(k*) − δk*`, `∂c*/∂s = (f'(k*) − δ) ∂k*/∂s` | `equation_2_21` |
| Proposition 2.4, (2.22), p. 49 | unique golden-rule `s_gold`, `f'(k*_gold) = δ`, global max | `proposition_2_4` (EG `acemoglu_golden_rule`) |
| Prop 2.4 proof, p. 49 | `∂²c*/∂s² < 0` at `s_gold` | not formalised: superseded by the global maximum in `proposition_2_4` |
| (2.23), p. 51 | `x(t+1) = G(x(t))`, steady state | hypotheses of the stability theorems |
| Definition 2.4, p. 51 | local / global asymptotic stability | `definition_2_4_local`, `definition_2_4_global`, `definition_2_4_global_local` |
| Theorem 2.2, p. 52 | `x(t+1) = Ax + b`, eigenvalues inside unit circle ⇒ unique steady state, globally stable | `theorem_2_2` (via Miao `tendsto_of_isStableMatrix`); converse `theorem_2_2_converse` (Miao `isStableMatrix_of_tendsto`) |
| Theorem 2.3, p. 52 | `G` C¹ at `x*`, eigenvalues of `DG(x*)` inside unit circle ⇒ locally asymptotically stable | `theorem_2_3` (only differentiability at `x*`), `theorem_2_3_contDiff` (book's C¹), `theorem_2_3_rate` (explicit bound); lemmas `stability_exists_pow_contract`, `stability_local_of_pow_contract` (any normed space), `stability_pow_apply_eq_mulVec` |
| Corollary 2.1, pp. 52–53 | linear scalar `|a| < 1` global; `|g'(x*)| < 1` local; `|g'| < 1` everywhere global | `corollary_2_1_linear` (App. B `text_B_8_scalar_*`), `corollary_2_1_local` (AKMM `solow_local_stability`), `corollary_2_1_global` (+ `stability_global_of_dist_lt`); proof gap `corollary_2_1_printed_proof_gap` |
| (2.26)–(2.27), p. 53 | `k(t+1) = g(k(t))`, `k* = g(k*)` | `discreteSolowMap`, `discreteSolowMap_eq_self_iff` |
| (2.28), p. 53 | `f(k) > f(0) + k f'(k) ≥ k f'(k)` | `equation_2_28` |
| Proposition 2.5, p. 53 | global monotone convergence to `k*` from `k(0) > 0`; `g'(k*) ∈ (0,1)` | `proposition_2_5` (`f(0) ≥ 0`, `δ ≤ 1`), `proposition_2_5_local`, `proposition_2_5_f0_pos`; EG form `proposition_2_5_technology` (`IsPath.orbit`); `discreteSolow_below`, `discreteSolow_above`; counterexamples `proposition_2_5_proof_printed_false`, `proposition_2_5_printed_false` |
| Proposition 2.6, p. 54 | from below `w` ↑ and `R` ↓; from above the opposite | `proposition_2_6` (`f(0) ≥ 0`), `IntensiveTechnology.wage_strictMono`; EG form `proposition_2_6_technology` (`factor_prices`) |
| §2.4.1, (2.29)–(2.30), p. 55–56 | difference → differential equation as Δt → 0 | not formalised: heuristic approximation, no error bound claimed |
| (2.31), p. 56 | `L(t) = e^{nt} L(0)`, `L̇ = nL` | `equation_2_31` |
| §2.4.2, p. 57 | `k̇/k = K̇/K - n` | `section_2_4_growth_rate` |
| (2.32), p. 57 | `k̇/k = s f(k)/k - (n+δ)` from `K̇ = sF - δK`, CRS | `equation_2_32` (reuses EG `SolowSwan.hasDerivAt_capitalPerEffectiveWorker`, `g = 0`) |
| Definition 2.5, p. 57 | equilibrium path `[K, L, Y, C, w, R]` | `definition_2_5`; instance `definition_2_5_instance` |
| (2.33), p. 57 | steady state `f(k*)/k* = (n+δ)/s` | `equation_2_33` |
| Proposition 2.7, p. 58 | unique `k* ∈ (0,∞)`, `y* = f(k*)`, `c* = (1-s) f(k*)` | `proposition_2_7` (EG `existsUnique_steadyState`); `f(0) > 0` variant `proposition_2_7_f0_pos` (hypotheses instantiated by `ctSolow_f0_pos_instance`) |
| Proposition 2.8, p. 59 | signs of `∂k*/∂(a,s,δ,n)`, `∂y*/∂(a,s,δ,n)` | `proposition_2_8` (EG `acemoglu_capital_partials`, `acemoglu_output_partials`), `proposition_2_8_steady` |
| Theorem 2.4, p. 59 | `ẋ = Ax + b`, all eigenvalues `Re < 0` ⇒ `x(t) → x*` from any `x(0)` | `theorem_2_4`, `theorem_2_4_steady_state`; key lemmas `hurwitz_exp_apply_tendsto`, `hurwitz_exp_norm_tendsto`, `hurwitz_complex_tendsto`, `hurwitz_genEigen_tendsto`, `hurwitz_solution_eq_exp`; hypothesis `IsHurwitzMatrix` with instances `hurwitz_neg_one`, `hurwitz_jordan_block` |
| Theorem 2.5, pp. 59–60 | `G(x*) = 0`, `DG(x*)` Hurwitz ⇒ open `B(x*)` from which `x(t) → x*` | `theorem_2_5`, `theorem_2_5_bound`, `theorem_2_5_jacobian`; exponential rate `theorem_2_5_exponential`, `theorem_2_5_jacobian_exponential` (`‖x(t)−x*‖ ≤ C‖x(0)−x*‖e^{−λt}`); Banach-space forms `hurwitz_local_stability`, `hurwitz_local_stability_exponential` (steps `hurwitz_step_growth`, `hurwitz_step_contract`, `hurwitzExp_half_pow_floor_le`, `hurwitzExp_tendsto_of_bound`); `hurwitz_jordan_block_not_dissipative` shows it goes beyond Appendix B's `section_B_4_local_stability` |
| §B.4, MS p. 1170, general case (used by Thm 2.5) | `DG(x*)` Hurwitz ⇒ locally exponentially stable in Appendix B's squared form | `section_B_4_local_stability_hurwitz`, `section_B_4_local_stability_hurwitz_matrix` (Euclidean decay `hurwitzExp_euclidean_tendsto`), instance `section_B_4_local_stability_hurwitz_jordan` (`hurwitzJordanCLM`); B's unit constant fails: `section_B_4_unit_constant_dissipative`, `section_B_4_unit_constant_fails_jordan` |
| Corollary 2.2, p. 60 | `ẋ = ax`, `a < 0` ⇒ `x → 0`; `g'(x*) < 0` ⇒ locally stable | `corollary_2_2_linear`, `corollary_2_2_nonlinear` (via Appendix B `section_B_4_local_stability`) |
| Theorem 2.6, p. 60 | continuous `g`, unique zero, sign conditions ⇒ every solution → `x*` | `theorem_2_6` (book form, on ℝ), `theorem_2_6_on` (any interval `S`); helpers `scalarStab_*` |
| remark after Thm 2.6, p. 60 | Theorem 2.6 fails in discrete time (Ex. 2.14) | `theorem_2_6_discrete_false` |
| Proposition 2.9, p. 60 | from any `k(0) > 0`, `k(t) → k*` | `proposition_2_9` (EG `every_path_converges`), `proposition_2_9_via_theorem_2_6`, `theorem_2_6_needs_restriction`; `f(0) > 0` variant `proposition_2_9_f0_pos` (also from `k(0) = 0`) |
| Fig. 2.8, 2.9, p. 58, 61 | diagrams | not formalised: figures (content = Props 2.7, 2.9) |
| Example 2.2, p. 60–62 | CD `F = AK^αL^{1-α}`: `σ = 1` | `equation_2_36_cobbDouglas` (with `cobbDouglas_hasDerivAt_K/L`) |
| Example 2.2, p. 61–62 | constant factor shares `α`, `1-α` | `example_2_2_shares` (AKMM `solow_cobbDouglas_shares`) |
| Example 2.2, p. 62 | `k* = (sA/(n+δ))^{1/(1-α)}`, ↑ in `s, A`, ↓ in `n, δ` | `example_2_2_steady_state`, `example_2_2_steady_state_eq`, `example_2_2_comparative` |
| Example 2.2, p. 62 | "`k*` increasing in `α`" | corrected `example_2_2_alpha` (iff-direction: ↑ if `sA > n+δ`, ↓ if `sA < n+δ`); `example_2_2_alpha_printed_false` |
| Example 2.2, p. 62 | `x = k^{1-α}` linear, explicit `x(t)`, `k(t)` | `example_2_2` (closed form, every positive solution), `example_2_2_solution` (existence, convergence); misprint `example_2_2_printed_false` |
| Example 2.2, p. 62 | gap closes at rate `(1-α)(n+δ)` | `example_2_2_gap` (EG `path_power_gap`) |
| (2.36), p. 61 | `σ = -[∂ln(F_K/F_L)/∂ln(K/L)]⁻¹` | `equation_2_36` (definition), `equation_2_36_power` |
| Example 2.3, (2.37), p. 63 | CES; `F_K/F_L = c (K/L)^{-1/σ}`, so `σ` is the elasticity | `cesProduction`, `ces_hasDerivAt_K`, `ces_hasDerivAt_L`, `example_2_3_sigma` |
| Example 2.3, p. 63 | `σ → 1`: Cobb–Douglas | `example_2_3_limit_one` (via `cesMean_tendsto_zero`) |
| Example 2.3, p. 63 | `σ → ∞`: linear | `example_2_3_limit_top` |
| Example 2.3, p. 63 | `σ → 0`: Leontief `A_H min{γA_K K; (1-γ)A_L L}` | corrected `example_2_3_limit_zero` (limit `A_H min(A_K K, A_L L)`, via `cesMean_tendsto_atBot`); `example_2_3_leontief_printed_false` |
| Example 2.3, p. 63–64 | idle factors under Leontief | not formalised: informal remark (see Ex. 2.16(4)) |
| (2.38), §2.5.1, p. 64 | AK: `k̇/k = sA - δ - n` | `proposition_2_10` (part `deriv k / k = sA - δ - n`) |
| (2.39), p. 64 | `F = AK + BL` | `exercise_2_15` |
| Proposition 2.10, p. 64 | AK: `k(t) = e^{(sA-δ-n)t}k(0)`, `y(t) = e^{(sA-δ-n)t}Ak(0)`, sustained growth | `proposition_2_10` (every solution; `k → ∞`), `proposition_2_10_solution` (existence) |
| Fig. 2.10, p. 65 | AK diagram | not formalised: figure (label misprint, Correction 10) |
| §2.6.1 Kaldor facts, Fig. 2.11 (pp. 66–67) | stylised balanced-growth facts | not formalised: empirical |
| §2.6.2 Fig. 2.12 (p. 67) | isoquant shifts | not formalised: diagram |
| §2.6.2 Hicks-neutral form (p. 68) | `F = A(t) F̃(K, L)` | `IsHicksNeutral` |
| §2.6.2 Solow-neutral form (p. 68) | `F = F̃(A(t) K, L)` | `IsSolowNeutral` |
| §2.6.2 Harrod-neutral form (p. 68) | `F = F̃(K, A(t) L)` | `IsHarrodNeutral` |
| (2.40) (p. 69) | `F = A_H F̃(A_K K, A_L L)` nests the three forms | `IsGeneralNeutral`, `equation_2_40_nests_hicks`, `equation_2_40_nests_solow`, `equation_2_40_nests_harrod` (the CES remark is not formalised: CES belongs to §2.5) |
| Theorem 2.7 (Uzawa) (pp. 69–70) | (1) `g_Y = g_K = g_C`; (2) `Y = F̃(K, A L)` after `τ`, `Ȧ/A = g_Y − n` | `UzawaPath` (hypotheses incl. positivity), `theorem_2_7`; helpers `uzawaTechnology`, `uzawa_technology_pos`, `uzawa_technology_hasDerivAt`, `uzawa_exp_of_growth`, `uzawa_investment_eq`; refutations `theorem_2_7_printed_part1`, `theorem_2_7_printed_false`, `theorem_2_7_consumption_rate_printed_false` |
| Corollary 2.3 (p. 71) | asymptotically, progress representable as Harrod-neutral | `corollary_2_3` |
| Cobb–Douglas exception (p. 72) | `[A_K K]^α[A_L L]^{1−α} = K^α[A L]^{1−α}`, `A = A_K^{α/(1−α)} A_L` | `neutral_cobbDouglas_harrod_representation`, `neutral_cobbDouglas_technology_growth` |
| Corollary 2.4 (p. 72) | competitive factor shares asymptotically constant | corrected: `corollary_2_4`, `corollary_2_4_tendsto` (with `uzawaCapitalShare`, `uzawaLabourShare`, `uzawa_deriv_fst_homogeneous`, `uzawa_deriv_snd_homogeneous`); refutation `corollary_2_4_printed_false` (with `uzawaShareExampleF`, `uzawaShareExampleTech`, `uzawa_shareExample_capitalShare`, `uzawaPath_shareExample`) |
| Intuition after Cor 2.4 (p. 73) | with `F(A_K K, A_L L)`, constant shares force `A_K` asymptotically constant | not formalised as stated (informal; holds only off Cobb–Douglas). Its precise content is `exercise_2_12_2` |
| (2.41) (p. 73) | `Ȧ/A = g` | hypothesis form `HasDerivAt A (g * A t) t` in the §2.6.4 theorems |
| (2.42) (p. 73) | `K̇ = s F(K, A L) − δ K` | hypothesis form in `equation_2_46`, `proposition_2_13` |
| (2.43)–(2.44) (pp. 73–74) | `k = K/(AL)`, `k̇/k = K̇/K − g − n` | `equation_2_44`, `harrodSolow_effectiveLabour_hasDerivAt` |
| (2.45) (p. 74) | `y = Y/L = A f(k)` | `equation_2_45` |
| (2.46) (p. 74) | `k̇/k = s f(k)/k − (δ+g+n)` | `equation_2_46` |
| Proposition 2.11, (2.47) (p. 75) | unique BGP `k* ∈ (0,∞)` with `f(k*)/k* = (δ+g+n)/s`; per capita output and consumption grow at `g` | `proposition_2_11`, `proposition_2_11_balanced_growth` (growth-rate clause, new), `proposition_2_11_unique_bgp` |
| Proposition 2.12 (p. 75) | `∂k*/∂A(0) = 0`, `∂k*/∂s > 0`, `∂k*/∂n, ∂k*/∂δ < 0`; `∂y*/∂A(0), ∂y*/∂s > 0`, `∂y*/∂n, ∂y*/∂δ < 0` | `bgpCapital`, `bgpOutput`, `proposition_2_12_capital`, `proposition_2_12_output`; helpers `harrodSolow_capital_hasDerivAt_delta`, `harrodSolow_capital_hasDerivAt_n` |
| Proposition 2.13 (p. 76) | `k(t) → k*` from any `k(0) > 0` | `proposition_2_13` (from `effective_labour_convergence`) |
| §2.7, Fig. 2.13 (pp. 76–77): permanent rise in `s` | from old `k*`, `k` rises strictly to `k**`; consumption drops on impact | `comparativeDynamics_saving_increase` (from `saving_increase_transition`); helpers `compDyn_rise_from_below`, `compDyn_fall_from_above` |
| §2.7 (p. 77): permanent fall in `δ` or `n` | "identical" dynamics | `comparativeDynamics_dilution_decrease`, `comparativeDynamics_depreciation_decrease`, `comparativeDynamics_population_decrease` |
| §2.7 (p. 77): temporary rise in `s` on `[t′, t″)` | rises until `t″`, then returns monotonically to `k*` | `comparativeDynamics_temporary_saving_increase` (concatenated flows; existence and shape; uniqueness of the concatenated path not proved, see below) |

## Exercises

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| Ex. 2.1 claim, p. 35 | CRS ⇒ `F` concave, not strictly | see Exercise 2.1 |
| Exercise 2.1, p. 80 | Asn 1 ⇒ `F` concave in `(K,L)`, not strictly | `exercise_2_1` (on `K ≥ 0, L > 0`), `production_perspective_concave` |
| Exercise 2.2(1), p. 80 | which assumptions `f = k⁴-6k³+11k²-6k` violates | `exercise_2_2_1` |
| Exercise 2.2(2), p. 80 | "there exist three steady states" | false in general: `exercise_2_2_2_printed_false`; corrected instance `exercise_2_2_2` |
| Exercise 2.2(3), p. 80 | "two stable, one unstable"; global stability? | corrected `exercise_2_2_2` (for `s = 1`, `n+δ = 1/10`: `0` and the middle positive steady state locally stable, outer two repel: `scalarStab_repelling`); global stability question: not formalised (answered informally: none, two attractors) |
| Exercise 2.3, p. 80 | prove Prop 2.7 | `exercise_2_3` |
| Exercise 2.4, p. 80 | prove Prop 2.8 | `exercise_2_4` |
| Exercise 2.5(1) (p. 81) | discussion | not formalised: discussion; its `C = sY` shows the notation clash (`exercise_2_5_notation_clash`) |
| Exercise 2.5(2) (p. 81) | effect of `σ` on `k*` when `φ = 0` | `govInvestmentRate`, `exercise_2_5_2` (`λ < 1`: `k*` falls), `exercise_2_5_2_full_crowding_out` (`λ = 1`: no effect) |
| Exercise 2.5(3) (p. 81) | `φ` high enough ⇒ `k*` rises with `σ` | `exercise_2_5_3` (`φ > 1 − λ`), `exercise_2_5_3_converse` (`φ < 1 − λ`: falls); `exercise_2_5_resource_printed_false`; "is this reasonable / alternatives" not formalised |
| Exercise 2.6, p. 81 | weak concavity + Inada: Props 2.2, 2.5 hold; modify 2.6 | `WeakIntensiveTechnology`, `exercise_2_6_concave` (bridge from `F`), `exercise_2_6_prop_2_2`, `exercise_2_6_prop_2_5` (+ `discreteSolow_weak_orbit`), `exercise_2_6_prop_2_6` (weak monotonicity), `WeakIntensiveTechnology.wage_monotoneOn` |
| Exercise 2.7, p. 81 | prove Proposition 2.6 | `exercise_2_7` |
| Exercise 2.8, p. 81 | prove Cor 2.2 | `exercise_2_8` |
| Exercise 2.9, p. 81 | `ε_{y,w} = σ` under CRS | `exercise_2_9` |
| Exercise 2.10(1) (p. 82) | `n = 0`: unique, globally stable SS; closed form | `exercise_2_10_1`, `landEx_output_per_worker` |
| Exercise 2.10(2) (p. 82) | `n > 0`: `k, y → 0`; wage → 0, land rent → ∞ | `exercise_2_10_2`, `exercise_2_10_factor_prices`; helpers `landEx_exp_tendsto_zero`, `landEx_exp_tendsto_atTop` |
| Exercise 2.10(3) (p. 82) | would `n` or `s` change? | not formalised: discussion |
| Exercise 2.11(1), p. 82 | Kaldor saving: SS `f'(k*) = (n+δ)/s_K`, unique, globally stable | `exercise_2_11` (stability for positive paths) |
| Exercise 2.11(2), p. 82 | `k*` vs golden rule | `exercise_2_11` (`k* < k_gold ↔ s_K < 1`, `k* = k_gold ↔ s_K = 1`) |
| Exercise 2.12(1) (p. 82) | Cobb–Douglas: BGP growth rate and adjustment | `exercise_2_12_1` (convergence of `K/(e^{gt}L)`, `g = αg_K/(1−α) + g_L`), `exercise_2_12_1_growth` (BGP grows at `g`); helper `techEx_cobbDouglas_intensive` |
| Exercise 2.12(2) (p. 82) | non-Cobb–Douglas ⇒ no steady state | `exercise_2_12_2` (precise Uzawa-type form, see Corrections 6); helpers `techEx_power_of_orbit`, `techEx_saving_eq` |
| Exercise 2.12(3) (p. 82) | asymptotics of `k`, `y` for non-CD `F` | not formalised: depends on `σ ≷ 1` and on the CES limits (no precise target in the text) |
| Exercise 2.13(1) (pp. 82–83) | binding minimum wage dynamics | `exercise_2_13_wage_strictMono`, `exercise_2_13_1` (`k̄ > k*`, exponential decay of `K` and employment, binding persists), `exercise_2_13_1_reach` (initial full-employment phase reaches `k̄` in finite time) |
| Exercise 2.13(2) (p. 83) | workers get share `β`: equilibrium path | `exercise_2_13_2` (same as basic Solow: `K/L → k*`) |
| Exercise 2.14(1), p. 83 | `f = Ak + b` non-neoclassical | `exercise_2_14_1` |
| Exercise 2.14(2), p. 83 | `A-n-δ = 1` ⇒ cycle `k(0) ↔ b - k(0)` | false: `exercise_2_14_2_printed_false`; corrected `exercise_2_14_2` (needs `A-n-δ = -1`; with `+1`, `k(t) = k(0) + tb`) |
| Exercise 2.14(3), p. 83 | two-cycle and a stable steady state can coexist | `exercise_2_14_3` (explicit continuous `exercise214Phi`) |
| Exercise 2.14(4), p. 83 | no cycles in continuous time, any continuous `f` | `exercise_2_14_4`, `exercise_2_14_4_solow` |
| Exercise 2.14(5)–(6), p. 83 | interpretation | not formalised: discussion |
| Exercise 2.15, p. 83 | `F = A_K K + A_L L`: growth at `sA_K - δ` or convergence; labour share → 0 | `exercise_2_15` |
| Exercise 2.16(1), p. 84 | when CES satisfies Asn 1–2 | `exercise_2_16_1` (Asn 2 fails for `σ > 1` at `∞` and for `σ < 1` at `0`; `σ = 1` is Cobb–Douglas) |
| Exercise 2.16(2), p. 84 | steady state when Asn 1–2 hold | only `σ = 1` (Cobb–Douglas): `example_2_2_steady_state`; not separately formalised |
| Exercise 2.16(3), p. 84 | high `σ`: sustained growth | `exercise_2_16_3` (`f(k) ≥ A_H γ^{σ/(σ-1)} A_K k`; exponential growth if `s A_H γ^{σ/(σ-1)} A_K > n+δ`) |
| Exercise 2.16(4), p. 84 | Leontief: no full-employment SS generically | `exercise_2_16_4` (exists iff `s γ A_K = n + δ`); factor prices and interpretation: not formalised (discussion; Leontief not differentiable) |
| Exercise 2.17(1), p. 84 | ACMS ODE solution | false as printed: `exercise_2_17_printed_false`; corrected `exercise_2_17` (`y = α⁻¹ (y - k y')^{σ}`) with `acmsSolution`, `acmsDeriv` |
| Exercise 2.17(2), p. 84 | relate to (2.37) | not formalised: discussion |
| Exercise 2.18 (p. 84) | prove Prop 2.12 | `exercise_2_18` |
| Exercise 2.19 (p. 84) | prove Prop 2.13 | `exercise_2_19` |
| Exercise 2.20(1) (pp. 84–85) | `q̇/q = γ_K > 0`, general `F`: no steady state | `exercise_2_20_1` (continuous time; precise power-function form as in Ex 2.12(2)) |
| Exercise 2.20(2) (p. 85) | Cobb–Douglas: unique steady state | `investSpecificLabour`, `techEx_investSpecific_labour_rpow`, `techEx_investSpecific_output`, `exercise_2_20_2` |
| Exercise 2.20(3) (p. 85) | `K/Y` not constant on the BGP | `exercise_2_20_3` (`K/Y = κ^{1−α} e^{γ_q t}`); measurement discussion not formalised |
