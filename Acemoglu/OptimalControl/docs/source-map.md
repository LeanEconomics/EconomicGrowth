# Source map: Acemoglu Chapter 7

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 7, "Review of the Theory of Optimal Control", MS pp. 259–306.
Pages are the manuscript's printed pages ("MS p."). Lean names are relative to
`Acemoglu.OptimalControl`; names from other projects are qualified. Results the programme defers
(general Pontryagin necessity, necessity of transversality conditions, existence, the stable manifold
for flows) appear as precise Prop-valued statements with proved instances; see
[corrections](corrections.md).

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| (7.1), p. 260 | objective `W = ∫ f` | `finiteHorizon_W` |
| (7.2)–(7.3), p. 260 | state equation, `y ∈ Y(t)`, `x(0) = x₀`, free `x₁` | `finiteHorizon_Admissible` |
| p. 260 | `f, g` continuously differentiable | `variational_C1` (instances `variational_C1_poly`, `finiteHorizon_C1_sq`, `finiteHorizon_C1_zero`, `examples_C1_quad`, `examples_C1_y`, `shortestPath_C1`, `example_7_1_C1`, `example_7_1_C1_budget`) |
| p. 262 | the variation `ŷ + εη` is feasible for small `ε` "since `ŷ(t) ∈ Int Y(t)`" | false for pointwise interiority: `theorem_7_1_printed_false`; uniform margin used in `theorem_7_1` |
| (7.4)–(7.5), p. 262 | perturbed state `x(t, ε)` exists, `W(ε)` | `variational_first_variation` (existence for small `ε` via a clamped field and Appendix B's `existUniq_exists_global`; first-order expansion by two Grönwall estimates) |
| (7.6), p. 262 | `∫ λ (g − ẋ) = 0` | `equation_7_6` |
| (7.7) + integration by parts, p. 263 | `W = ∫ [f + λg + λ̇x] − λ(t₁)x(t₁) + λ(0)x₀` | `equation_7_7` |
| W′(0) formula, (7.8), p. 263 | `W′(0) = 0` for all `η` | `variational_first_variation`, `variational_derivative_zero`; uniform linearisation `variational_linearise`, `variational_uniform_near`, `variational_bound_near` |
| (7.9)–(7.10), p. 264 | choose `λ` with `f_y + λg_y = 0`, `λ̇ = −(f_x + λg_x)`, `λ(t₁) = 0` | inside `theorem_7_1` (costate from (B.11): `variational_linear_solution`; fundamental lemma `variational_eq_zero_of_integral_sq`, `variational_integral_pos`) |
| Theorem 7.1, p. 264 | necessary conditions, free endpoint | `theorem_7_1` (full proof; corrected: uniform interiority); printed version `theorem_7_1_printed`, refuted `theorem_7_1_printed_false` (machinery `variational_oddDyadic_unique`, `variational_dyadicBound`, `variational_dyadicBound_pos`, `variational_dyadicBound_odd`, `variational_oddDyadic_near`, `variational_thomaeY`, `variational_thomaeY_nonpos`); non-vacuity `theorem_7_1_instance` |
| (7.11), p. 264 | fixed-endpoint problem | `finiteHorizon_AdmissibleFixed` |
| Theorem 7.2, p. 265 | necessary conditions, fixed endpoint | printed `theorem_7_2_printed`, false `theorem_7_2_printed_false` (+ `theorem_7_2_only_zero`); corrected conclusion with `λ₀` `theorem_7_2_conclusion`, general statement `theorem_7_2_statement`, PROVED `theorem_7_2_statement_holds` (via `fritzJohn_fixedEndpoint`, `fritzJohn_C1_of_variational`); instances: abnormal `theorem_7_2_abnormal`, normal `g = y` `theorem_7_2_euler_lagrange`; with the maximum condition (scalar, `Y = ℝ`, λ₀ ≥ 0, `(λ₀, λ(t₁)) ≠ 0`): `fixedEndpoint_maxPrinciple`, `fixedEndpoint_maxPrinciple_full` (cone of needle variations: `MultiNeedle`, `coneCrossing_of_no_separation`, `coneCrossing_perturb`, `fixedEndpoint_needle_contradiction`) |
| §7.1–§7.2, (7.4), p. 262 (tool) | the perturbed state exists and depends strictly differentiably on finitely many continuous control variations | `sensitivity_hasStrictFDerivAt`, `sensitivity_exists`, `sensitivity_linear_exists`, `sensitivity_linear_backward`, `sensitivity_tube`, `sensitivity_uniform_near`, `sensitivity_retract`, `sensitivity_retract_coef`, `sensitivity_globalize` |
| §7.1, p. 262 (tool, `C¹` data) | `C¹` in `(x, y)` with jointly continuous derivative | `fritzJohn_C1`, instances `fritzJohn_C1_of_variational`, `fritzJohn_C1_of_contDiff` |
| fn. 2, p. 265 | interior solutions may not exist for fixed endpoint | `exercise_7_5`, `theorem_7_2_only_zero` |
| Example 7.1, pp. 265–266 | consumer: `e^{−ρt}u′(ĉ) = rλ`, `λ = λ(0)e^{−rt}`, `ĉ = u′⁻¹[rλ(0)e^{(ρ−r)t}]` | `example_7_1_costate`, `example_7_1_euler` (corrected), `example_7_1_C1`, `example_7_1_C1_budget` |
| Example 7.1, pp. 266–267 | ρ = r flat, ρ > r falling, ρ < r rising consumption | `example_7_1_profile` |
| Example 7.1, p. 266 | `a(1) = 0`; optimality of the path | `example_7_1_optimal` (sufficiency via `theorem_7_4_fixed`; the argument "the consumer would not leave assets" not formalised: economic reasoning) |
| Example 7.1 (continued), p. 267 | free endpoint: conditions of Thm 7.1 cannot hold | `example_7_1_continued` |
| (7.12), p. 268 | Hamiltonian | `finiteHorizon_H`, derivatives `finiteHorizon_H_hasFDerivAt`, `finiteHorizon_H_hasFDerivAt_x` |
| Theorem 7.3, p. 268, (7.13)–(7.15) | Maximum Principle | `theorem_7_3` ((7.13)–(7.15), `λ(t₁) = 0`; max condition when `H` concave in `y`); printed `theorem_7_3_printed`, false `theorem_7_3_printed_false` (+ `finiteHorizon_jumpY`, `finiteHorizon_jumpY_bound`); corrected general statement `theorem_7_3_statement` (constant convex `Y`), PROVED `theorem_7_3_statement_holds` (continuous needles: `needleRamp`, `needle_state`, `needle_payoff`, `needle_integral_ge`, `needle_integral_abs_le`); fixed-endpoint version (abnormal multiplier, `Y = ℝ`): `fixedEndpoint_maxPrinciple_full` |
| fn. 3, p. 268 | `λ₀ f + λ g`, `λ₀ ∈ {0,1}` | used in `theorem_7_2_conclusion`, `theorem_7_6_conclusion` |
| pp. 268–269, remarks (1)–(3) | interpretation of `λ` | not formalised: interpretation |
| Theorem 7.4, p. 269 | Mangasarian, global max; strict ⇒ unique | `theorem_7_4`, `theorem_7_4_unique` (uniqueness among continuous-control competitors); general `finiteHorizon_mangasarian`, `finiteHorizon_mangasarian_unique`; non-vacuity `theorem_7_4_instance`, `examples_quad_concave` |
| (7.16), p. 269 | maximized Hamiltonian `M = max_y H` | hypothesis `IsLUB (H '' Y(t)) (M t x)` in `theorem_7_5`, `exercise_7_8`, `theorem_7_8`, `exercise_7_2` |
| p. 269 | interior max of (7.16) ⇒ (7.13) | `finiteHorizon_max_implies_7_13` |
| p. 269 | (7.13)–(7.15) ⇒ `M(t, x̂, λ) = H(t, x̂, ŷ, λ)` | false: `theorem_7_5_printed_false`; assumed as the maximum condition |
| Theorem 7.5, p. 270 | Arrow; strict ⇒ unique pair, `x̂` unique | corrected `theorem_7_5` (max condition assumed), `theorem_7_5_unique` (state path only); printed `theorem_7_5_printed`, `theorem_7_5_printed_unique`; false `theorem_7_5_printed_false`, `theorem_7_5_printed_unique_false` |
| (7.17)–(7.20), proof of Thm 7.5, pp. 270–271 | concavity + integration by parts | `finiteHorizon_sufficiency_core`, `finiteHorizon_envelope`, `finiteHorizon_envelope_strict`, `finiteHorizon_concave_le`, `finiteHorizon_strictConcave_lt`, `finiteHorizon_arrow`, `finiteHorizon_arrow_unique` |
| p. 271 | `f_x > 0` suffices for `λ > 0` (Ex 7.9) | see Exercise 7.9 |
| (7.21)–(7.24), p. 272 | vector problem and Hamiltonian | `finiteHorizon_Admissible`/`finiteHorizon_AdmissibleFixed`/`finiteHorizon_W` over `E`, `F`; `H = f + inner λ g` |
| Theorem 7.6, (7.25)–(7.27), p. 272 | vector maximum principle (fixed endpoint) | printed `theorem_7_6_printed`, false `theorem_7_6_printed_false`; corrected `theorem_7_6_conclusion`, `theorem_7_6_statement`, PROVED `theorem_7_6_statement_holds` (general `fritzJohn_fixedEndpoint`, costate operator `fritzJohn_costate_operator`, `fritzJohn_C1_of_contDiff`; sensitivity `sensitivity_hasStrictFDerivAt`); abnormal instance `theorem_7_6_abnormal` |
| Theorem 7.7, pp. 272–273 | vector Mangasarian | `theorem_7_7`, `theorem_7_7_unique` |
| Theorem 7.8, p. 273 | vector Arrow | corrected `theorem_7_8` (max condition), `theorem_7_8_unique` (state path only); printed uniqueness of the pair refuted by `theorem_7_5_printed_unique_false` (also a fixed-endpoint instance, `x(1) = 0` for both pairs) |
| §7.2.3, p. 273 | limitations | not formalised: narrative |
| (7.28)–(7.30), p. 273–274 | infinite-horizon problem, admissible pairs | `InfHorizonAdmissible`, `infHorizon_LimGe`, `infHorizonPayoff`, `InfHorizonAdmissible.tendsto_payoff`, `infHorizonPayoff_eq_of_tendsto`, `InfHorizonAdmissible.of_continuous` |
| (7.31)–(7.32), p. 274 | value function; V ≥ any payoff | `infHorizonValue`, `InfHorizonOptimal`, `infHorizonValue_eq_of_optimal`, `infHorizonValue_ge` |
| Lemma 7.1, (7.33), p. 275 | principle of optimality | `lemma_7_1`, `lemma_7_1_tail_optimal` (via `InfHorizonAdmissible.tail`, `InfHorizonAdmissible.glue`, `infHorizon_glue_intervalIntegrable`); `infHorizonValue_along_tendsto_zero` |
| Thm 7.9, (7.34)–(7.36), p. 276 | infinite-horizon maximum principle | FALSE as printed: `printedTheorem_7_9`, `theorem_7_9_printed_false`; corrected statement `InfHorizonMaxPrincipleMult` (λ₀) with `theorem_7_9_abnormal_instance`, `theorem_7_9_abnormal_lam0_zero`, `theorem_7_9_normal_instance`; PROVED in full (λ₀ ≥ 0, `(λ₀, λ(t₀)) ≠ 0`, the maximum condition over `v ∈ ℝ`, (7.34), (7.35) on `[t₀, ∞)`): `theorem_7_9` (from `t₀ = 0`; Halkin's limit over `[0, n + 1]` with `halkin_restrict`, `halkin_linear_unique`, `fixedEndpoint_maxPrinciple`, `fixedEndpoint_stationary`) and `theorem_7_9_general` (any `t₀`, time shift `infHorizon_shift_admissible`); earlier partial results `theorem_7_9_multiplier` (no maximum condition), `theorem_7_9_concave` |
| Thm 7.10, (7.37), p. 277 | HJB along the optimal path | `theorem_7_10` |
| (7.38)–(7.39), p. 278 | lim λ = 0 not valid; lim H = 0 "always applies" | (7.38) fails: `example_7_2`, `exercise_7_20`; (7.39) false in general: `theorem_7_13_printed_false` |
| Thm 7.11, p. 278 (Ex 7.11) | Mangasarian, infinite horizon | `theorem_7_11`, `theorem_7_11_optimal`, `theorem_7_11_unique` (strict concavity); core `infHorizon_payoff_identity`, `infHorizon_payoff_le_of_remainder`, `infHorizonRemainder`, `infHorizonRemainder_intervalIntegrable`, `infHorizon_concave_gradient`, `infHorizon_strictConcave_gradient`, `infHorizon_integral_nonpos`, `infHorizon_integral_neg_of_pos_measure`, `infHorizon_clm_apply_pair`, `infHorizon_eq_of_null`; "unique" FALSE: `printedTheorem_7_11`, `theorem_7_11_printed_false` |
| Thm 7.12, p. 278 | Arrow, infinite horizon | `infHorizonArrowM`, `theorem_7_12`, `theorem_7_12_optimal`, `theorem_7_12_unique_state`, `infHorizon_arrow_supergradient`, `infHorizon_arrow_remainder`; "unique" FALSE: `printedTheorem_7_12`, `theorem_7_12_printed_false`, `theorem_7_12_strict_control_not_unique` |
| (7.40), p. 279 | maximising ∫H in y | not formalised (intuition; its content is the maximum condition, `section_7_3_3_maximum_principle`) |
| (7.41), p. 280 (and Ex 7.16) | stationary HJB ρV = f + V̇ | `equation_7_41`, `exercise_7_16`, `discounted_value_shift` (V(t,x) = e^{−ρt}V(0,x)) |
| §7.3.2 no-arbitrage reading, pp. 280–281 | interpretation | not formalised: narrative |
| §7.3.3, (7.42)–(7.44), pp. 281–283 | sketch of Thm 7.9 under C² V | `section_7_3_3_needle` (limit step), `section_7_3_3_maximum_principle` ((7.43)–(7.44)), `section_7_3_3_hy_zero` ((7.34)), `section_7_3_3_costate` ((7.35), corrected argument), `section_7_3_3_instance` |
| Example 7.2, pp. 283–284 | undiscounted Ramsey: lim λ = 1/c* > 0, lim H = 0 | `example_7_2_golden_rule` (reuses `RamseyCassKoopmans.golden_rule_strictly_maximizes_consumption`), `example_7_2`; "any optimal path has c → c*" not formalised (taken as hypothesis) |
| Thm 7.13, (7.45)–(7.46), p. 284 | lim H = 0 | FALSE: `printedTheorem_7_13`, `theorem_7_13_printed_false` (`infHorizonSpike`, `infHorizonSpike_antideriv`, `infHorizonSpike_integral`, `infHorizonSpike_tail_tendsto`, `infHorizonSpike_not_tendsto`, `theorem_7_13_counterexample_optimal`); what holds: `theorem_7_13_hamiltonian_eq` ((7.46)), `theorem_7_13_iff`; discounted case `theorem_7_14_tvc_7_55`; corrected TVC in `λ(x̂ − x₁)` form, `λ` a supergradient of `V(t, ·)`, concave scaling: `theorem_7_13_corrected`, `theorem_7_13_corrected_limsup`, `tvcNecessity_bound`, `infHorizon_scaled_admissible`, `InfHorizonValueSupergradient` |
| (7.47)–(7.49), p. 285 | discounted problem | `discountedF`, `autonomousG` |
| (7.50)–(7.51), p. 285 | current-value Hamiltonian | `equation_7_51` |
| Thm 7.14 (7.52)–(7.54), p. 286 (Ex 7.13) | necessity of current-value conditions | FALSE as printed (abnormal): `printedExercise_7_13`, `exercise_7_13_printed_false`; normal case: `exercise_7_13`, `equation_7_52_iff`, `equation_7_53_iff` |
| Thm 7.14 (7.55), p. 286 | lim e^{−ρt}Ĥ = 0 | `theorem_7_14_tvc_7_55` (under differentiability of V along the path with μ = V'(x̂), the book's own assumption) |
| Thm 7.14 (7.56), (7.57)–(7.58), pp. 286–287 | strong TVC under weak monotonicity | FALSE: `printedTheorem_7_14_strongTVC`, `DiscountedWeaklyMonotone`, `exhaust_data`, `theorem_7_14_printed_false`; corrected (Kamihigashi 2001 scaling, μ a supergradient of V(0, ·)): `theorem_7_14_corrected`, `theorem_7_14_corrected_limsup`, `theorem_7_14_corrected_concave`, `theorem_7_14_corrected_growth`, `DiscountedValueSupergradient`, `discountedValueSupergradient_shift`; instance `theorem_7_14_corrected_tvc_instance`, re-derived from the general theorem in `theorem_7_14_corrected_tvc_instance_general` (`exhaust_value_supergradient`, `exhaust_payoff_le`, `exhaust_shift_state`) |
| Thm 7.15, p. 288 (Ex 7.12) | Mangasarian, discounted | corrected `theorem_7_15`; FALSE as printed: `printedTheorem_7_15`, `theorem_7_15_printed_false` (sign), `theorem_7_15_printed_false_unique`; uses `exhaust_admissible`, `exhaust_optimal`, `exhaust_value`, `exhaust_concave`, `discounted_integral_lin`, `discounted_integral_lin_tendsto` |
| Thm 7.16, p. 288 | Arrow, discounted | corrected `theorem_7_16`; FALSE as printed: `printedTheorem_7_16`, `theorem_7_16_printed_false` |
| Example 7.3, pp. 288–290 | Hotelling | `example_7_3`, `example_7_3_decreasing`, `example_7_3_resource`, `example_7_3_log` |
| (7.59), p. 290 | feasible set | `ExistenceFeasible` (printed: integrable on ℝ₊), `ExistenceFeasibleLocal` (measurable), `existenceObjective` |
| Thm 7.17, p. 290 | existence | FALSE: `printedTheorem_7_17`, `theorem_7_17_printed_false` (`existence_counterexample_family`, `existence_counterexample_lt_one`); `printedTheorem_7_17_local`, `theorem_7_17_printed_false_nonconvex` (chattering: `chatterSq*`, `chatterX*`, `chatter_feasible`, `chatter_objective_ge`, `chatter_objective_neg`); corrected `ExistenceFilippovCesari` + `existence_filippovCesari_instance`, `existence_filippovCesari_instance_hyp`; general proof deferred (decision 6) |
| Ex 7.11, p. 302 | prove Thm 7.11 | `theorem_7_11` (corrected) |
| Ex 7.12, p. 302 | prove Thm 7.15 | `theorem_7_15` (corrected) |
| Ex 7.13, p. 302 | (7.52)–(7.54) necessary | `exercise_7_13_printed_false`, `exercise_7_13` |
| Ex 7.14, pp. 302–303 | free terminal time | (1) `exercise_7_14_1`; (2)–(4) not formalised (variational derivative with moving endpoint; finite-horizon necessity, decision 6); (5) asks to derive (7.45), false in general (`theorem_7_13_printed_false`); (6) discussion |
| Ex 7.15, p. 303 | tails/shifts of optimal discounted paths | `exercise_7_15`, `discounted_shift`, `discounted_value_shift`, `lemma_7_1_tail_optimal` |
| Ex 7.16, pp. 303–304 | derivation of (7.41) | `exercise_7_16`, `equation_7_41` |
| Ex 7.17, p. 304 | ẋ = y², x(1) = 1: "unique solution violates Thm 7.2" | FALSE: `printedExercise_7_17`, `exercise_7_17_printed_false`, `exercise_7_17_not_unique`; intended x(1) = 0: `exercise_7_17_corrected_feasible`, `exercise_7_17_corrected`; `SquareControlFeasible`, `squareControl_linear` |
| Ex 7.18, p. 304 | no C¹ solution | `exercise_7_18` (no solution at all) |
| Ex 7.19, pp. 304–305 | y = 1, x = e^{−ρt}, μ = e^{ρt} optimal; violates lim e^{−ρt}μ = 0 but satisfies (7.56) | `ex719F`, `ex719G`, `exercise_7_19_claimed_violates_7_52`, `ex719_integral_exp`, `exercise_7_19_constant`, `exercise_7_19_no_optimum`, `exercise_7_19_part4`; (1) false (√y not differentiable at 0), not formalised |
| Ex 7.20, p. 305 | undiscounted growth, λk ↛ 0 | `exercise_7_20` ((1), (3)); (2) characterisation not formalised |
| Ex 7.21, p. 305 | quasi-stationary discounting, time consistency | (1) `exercise_7_21_costate_iff`; (2) `TimeConsistentDiscount`, `exercise_7_21_exp_consistent`, `exercise_7_21_cauchy`, `exercise_7_21_consistent_exp`, `exercise_7_21_rho_nonneg`; (3) interpretive, not formalised |
| Ex 7.22, p. 305 | Hotelling satisfies (7.56) | `exercise_7_22`, `example_7_3_log` |
| §7.7, (7.60), p. 291 | Current-value Hamiltonian `Ĥ = u(c) + μ(f(k) - δk - c)` | `optimalGrowthHamiltonian`, `equation_7_60_eq_currentHamiltonian` (= RCK `currentHamiltonian`) |
| §7.7, necessary conditions, p. 291 | `Ĥ_c = u'(c) - μ`, `Ĥ_k = μ(f'(k) - δ)` | `equation_7_60_hasDerivAt_c`, `equation_7_60_hasDerivAt_k` |
| §7.7, p. 291 | Restrict to `k ≤ k̄` without loss of generality | `section_7_7_restriction_printed_false` (Correction 1) |
| §7.7, p. 292 | `μ > 0` since `u' > 0` | `section_7_7_costate_pos` |
| §7.7, p. 292 | `Ĥ` concave (printed: strictly) when `μ > 0` | `section_7_7_concave` (joint concavity in `(k, c)`) |
| §7.7, p. 292 | Necessary conditions + TVC give a global maximum (Thm 7.15) | `section_7_7_sufficiency` (via RCK `cassSupportingPrices`, `finite_horizon_comparison`), instance `section_7_7_sufficiency_instance` |
| §7.7, p. 292 | Characterising the solution establishes existence | `section_7_7_existence` (RCK `cass_general_dynamic`, needs `δ > 0`, C² primitives) |
| §7.8, firm problem and (7.61), p. 292 | `max ∫e^{-rt}[f(k) - i - φ(i)]`, `k̇ = i - δk`; "both functions weakly monotone, so Thm 7.14 applies" | Problem not formalised as an optimisation (necessity Thm 7.14 belongs to §7.5); `φ` hypotheses inconsistent: `qTheory_phi_strictMono_printed_false` (Correction 2) |
| §7.8, Hamiltonian, p. 293 | `Ĥ_i = -1 - φ'(i) + q`, `Ĥ_k = f'(k) - δq` | `qTheoryHamiltonian`, `qTheory_hamiltonian_hasDerivAt_i`, `qTheory_hamiltonian_hasDerivAt_k` |
| (7.62), p. 293 | `q = 1 + φ'(i)` | `equation_7_62` |
| (7.63), p. 293 | `q̇ = φ''(i) i̇` | `equation_7_63` |
| (7.64), p. 293 | `i̇ = [(r+δ)(1+φ'(i)) - f'(k)]/φ''(i)` | `equation_7_64` |
| §7.8, p. 293 | As `φ'' → 0`, `i̇` diverges; capital jumps to `k*` (see Ex 7.24(1)) | `exercise_7_24_1`, `exercise_7_24_1_no_path` |
| §7.8, pp. 293–294 | Unique steady state `k* > 0`, `f'(k*) = (r+δ)(1+φ'(δk*))`, `i* = δk*` | `QTheoryModel`, `qTheoryExample`, `qTheory_steady_state`, `qTheory_rest_point` |
| §7.8, p. 294 | Saddle-path stability: number of stable eigenvalues = number of states | `exercise_7_24_3`, `exercise_7_24_3_saddle` |
| Theorem 7.18, p. 294 | `m` stable eigenvalues ⇒ `m`-dim set of initial values with unique convergent solution | `theorem_7_18` (invariant subspace `E`, `x(0) ∈ x* + E`), `theorem_7_18_affine`, `theorem_7_18_hyperbolic` (iff, when hyperbolic), `stableEigenCount`, `saddleStableSpace`; `theorem_7_18_printed_false` (Correction 3) |
| Theorem 7.19, p. 295 | Local stable manifold for hyperbolic `C¹` flows | `StableManifoldConclusion`, `StableManifoldStatement`; proved in general: `theorem_7_19` (= `stableManifoldStatement_holds`), `theorem_7_19_conclusion`, planar saddle case `theorem_7_19_saddle2` (instance `theorem_7_19_saddle2_instance`); by Lyapunov–Perron: `exponential_dichotomy`, `dichotomy_stable_decay`, `dichotomy_isCompl`, `lyapunovPerron_stable`, `lp_key_estimate`, `lp_core_diff`, `stableManifold_unique_of_C1`. Special cases kept: `theorem_7_19_linear`, `theorem_7_19_affine_instance`, `theorem_7_19_example`, `theorem_7_19_example_instance`. "`F(x*) = 0`" misprint for `G(x*) = 0` noted in the docstring (Correction 4). **Converse, proved**: `theorem_7_19_converse` (`IsLocalStableManifold`: same `B, E, F, h` as the original conclusion, plus confinement to `C ⊇ B`, tangency to `E`, and every solution on `[0,∞)` staying in `C` is on the graph for all `t ≥ 0` and converges), `theorem_7_19_converse_unbundled` (one neighbourhood `B`), planar `theorem_7_19_converse_saddle2` (instance `theorem_7_19_converse_saddle2_instance`); characterisations `IsLocalStableManifold.conclusion`, `.stays_iff`, `.stays_iff_converges`, `.stays_iff_forall`, `.mem_iff_exists`, `.eventually_mem`; explicit example `theorem_7_19_converse_example`; analytic core `lpConverse_step`, `lpConverse_diff`, `lyapunovPerron_converse`; confined form for fields only strictly differentiable at `x*`: `stableManifold_confined` |
| §7.8 / Theorem 7.19, pp. 294–295 (saddle path: the jump variable) | for predetermined values near `x*` exactly one solution on `[0,∞)` stays near `x*`, among all initial jump values; it converges | `stableManifold_jump` (jump subspace complementary to `E`), `stableManifold_jump_coord` (one jump coordinate in `ℝⁿ`), `stableManifold_jump_planar` (`det A < 0`, `A₀₁ ≠ 0`; instance `stableManifold_jump_planar_instance`); with forcing `q₀e^{-βt}`: `stableManifold_jump_planar_forced` (instance `stableManifold_jump_planar_forced_instance`); tools `stableManifold_graph`, `stableManifold_planar_not_mem`, `saddle_left_eigenvector_zero`, `forcedSaddle_eigen`, `forcedSaddle_hyperbolic`, `forcedSaddle_stableEigenCount`, `forcedSaddle_jump_not_mem` |
| Figure 7.1 / text, pp. 295–296 | `k̇ = 0` locus upward, `i̇ = 0` locus downward near the steady state, signs of `k̇`, `i̇` | `exercise_7_24_2`, `exercise_7_24_2_slope`; sign regions are used inside `exercise_7_24_4` (Correction 5: the `i̇ = 0` locus is globally decreasing) |
| §7.8, p. 296 | `k(0) < k*` ⇒ `i(0) > i*`, `i` decreases monotonically to `i*` | `exercise_7_24_4` |
| §7.8, p. 296 | `k(0) > 0` arbitrary ⇒ `i(0) > 0` | not formalised: only `k(0) < k*` is proved (`i(0) > i* > 0`); for `k(0) > k*` the arm lies between the loci and may reach `i < 0` when `φ` is defined for `i < 0` (unverified lead) |
| §7.8, p. 296 | Above the arm `e^{-rt} q k → ∞`, TVC violated | `qTheory_tvc_violation`, `qTheory_tvc_violation_instance` (Correction 6: printed chain imprecise) |
| §7.8, p. 297 | Below the arm `i` hits 0, then `q = 1` contradicts the costate equation | `qTheory_below_arm` |
| (7.67), p. 297 | `V'(k(t)) = q(t)` | not formalised: needs differentiability of the firm's value function (an envelope theorem for the infinite-horizon control problem); outside this chapter's proved infrastructure |
| §7.8, p. 297 | `q* = f'(k*)/(r+δ)` (≈ 1 when `φ'(δk*)` small) | `qTheory_tobin_q` (also `q* > 1`); "≈ 1" not formalised (informal) |
| §7.8, p. 297 | Tobin's average vs marginal q, stock-market proxies | not formalised: discussion |
| §7.9, pp. 297–298 | Taking stock | not formalised: narrative |
| §7.10, p. 298 | References and literature | not formalised: narrative |

## Exercises

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| Exercise 7.1, p. 301 | costate eq fails on an interval ⇒ not optimal | printed `exercise_7_1_printed`, false `exercise_7_1_printed_false`; corrected `exercise_7_1` |
| Exercise 7.2, p. 301 | `M` differentiable at `x̂`, `λ̇ = −M_x` | corrected `exercise_7_2` (Arrow hypotheses), general `finiteHorizon_envelope_hasFDerivAt`; false without concavity `exercise_7_2_printed_false` |
| Exercise 7.3, p. 301 | Euler–Lagrange from Thm 7.2 | `exercise_7_3` (via `eulerLagrange_first_variation`, `eulerLagrange_integrated` (du Bois-Reymond)) |
| Exercise 7.4, pp. 301–302 | shortest path is a straight line | `exercise_7_4` (necessity: E–L ⇒ constant slope ⇒ line), `exercise_7_4_line_optimal` (sufficiency), `shortestPath_tangent`, `shortestPath_injective` |
| Exercise 7.5, p. 302 | prove Thm 7.2; no feasible variations | `theorem_7_2_statement_holds` (corrected form); the "no feasible variations" case: `exercise_7_5`, `theorem_7_2_abnormal` |
| Exercise 7.6 (1), p. 302 | `c(0)` in closed form | `exercise_7_6` (log utility; general wage), `exercise_7_6_budget`, `exercise_7_6_log_rule`, `exercise_7_6_integral_exp`, `exercise_7_6_const_wage` |
| Exercise 7.6 (2) | effect of `a(0)` | `exercise_7_6_assets` |
| Exercise 7.6 (3) | time-varying wage | `exercise_7_6_wage_profile` (only the present value matters); "explain the reasoning" not formalised |
| Exercise 7.7, p. 302 | prove Thm 7.4 | `exercise_7_7` (= `theorem_7_4`) |
| Exercise 7.8, p. 302 | Arrow with fixed endpoint | `exercise_7_8` (maximum condition assumed); Mangasarian analogue `theorem_7_4_fixed` |
| Exercise 7.9, p. 302 | `f_x > 0` ⇒ `λ > 0` on `[0, t₁]` | false: `exercise_7_9_printed_false_free`, `exercise_7_9_printed_false_fixed`; corrected `exercise_7_9` (`[0, t₁)`, free endpoint), `exercise_7_9_free` |
| Exercise 7.10, p. 302 | prove Thm 7.6 | `theorem_7_6_statement_holds` (corrected form); the printed theorem is false (`theorem_7_6_printed_false`) |
| Exercise 7.23(1), p. 306 | Current-value Hamiltonian and Euler equation | `exercise_7_23_1` (`ċ = -(u'/u'')(g'(x) - ρ)`); Hamiltonian = `optimalGrowthHamiltonian` with `δ = 0` |
| Exercise 7.23(2), p. 306 | Euler + standard TVC necessary and sufficient | sufficiency: `exercise_7_23_2`; TVC necessity in the §7.3 setting with μ a supergradient of V: `theorem_7_14_corrected_growth`; Euler-equation necessity and the `FeasiblePath` setting not formalised |
| Exercise 7.23(3), p. 306 | Characterise optimal path and limit | `exercise_7_23_3_steady_state` (unique `g'(x*) = ρ`), `exercise_7_23_3_stationary` (stationary path optimal from `x(0) = x*`); transition from `x(0) ≠ x*` not formalised (RCK's `cass_general_dynamic` needs positive depreciation and `f(0) = 0`; with `δ = 0` the hypotheses `f' → 0` and `m > 0` cannot both be met by rewriting `g`) |
| Exercise 7.24(1), p. 306 | `φ'' = 0` ⇒ capital jumps to `k*` immediately | `exercise_7_24_1` (necessary conditions force `k(t) = k̂` for all `t ≥ 0`), `exercise_7_24_1_no_path` (ill-posed: no path from `k(0) ≠ k̂`; Correction 7) |
| Exercise 7.24(2), p. 306 | `i̇ = 0` curve downward sloping near steady state | `exercise_7_24_2` (globally), `exercise_7_24_2_slope` (slope `f''/((r+δ)φ'') < 0`) |
| Exercise 7.24(3), p. 306 | Linearisation has one positive and one negative eigenvalue; why convergence | `exercise_7_24_3_jacobian`, `exercise_7_24_3`, `exercise_7_24_3_saddle`; general `2 × 2`: `saddle2_eigen`, `saddle2_stableEigenCount`, `saddle2_hyperbolic` |
| Exercise 7.24(4), p. 306 | `k(0) < k*` ⇒ `i(0) > i*`, `i(t) ↓ i*` | `exercise_7_24_4` (nonlinear system; `QTheoryPath`, instance `exercise_7_24_4_instance`) |
| Exercise 7.24(5), p. 306 | Equations with `φ(i/k)`; steady-state MPK | `qTheoryHamiltonianRatio`, `exercise_7_24_5_hamiltonian`, `exercise_7_24_5` (`f'(k*) = r + δ + rφ'(δ)/k*`) |
| Exercise 7.24(6), p. 306 | Optimal path under irreversibility (printed `i̇ ≥ 0`) | read as `i ≥ 0`: `exercise_7_24_6` (Hamiltonian maximiser: `i = 0` iff `q ≤ 1`, else `φ'(i) = q - 1`); the dynamic path with a corner is not formalised (Correction 8) |
