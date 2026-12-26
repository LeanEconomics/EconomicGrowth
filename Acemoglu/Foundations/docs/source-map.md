# Source map: Acemoglu Chapter 5

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 5, "Foundations of Neoclassical Growth", MS pp. 179–214. Pages
are the manuscript's printed pages ("MS p."). Lean names are relative to `Acemoglu.Foundations`;
names from other projects are qualified (MWG = LeanMicroeconomics `MicroeconomicTheory`, SLP =
DynamicProgramming `RecursiveMethods/ParetoOptimaEquilibria`). Departures from the book are in
[corrections](corrections.md).

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| §5.1 (5.1), p. 180 | exponentially discounted objective `∑ βᵢᵗ uᵢ(cᵢ(t))` | `equation_5_1` |
| §5.1 def., p. 180 | definition of time consistency | `timeCons_value`, `timeCons_IsOptimalFrom`, `timeCons_TimeConsistent` |
| §5.1, p. 180 | exponential discounting and time separability give time consistency | `exercise_5_1_1_general`, `exercise_5_1_1_infinite` |
| §5.1, p. 181 | expected-utility form `E₀ ∑ βᵗ u(c(t))` | not formalised: notation only (the stochastic model is Ch 17) |
| §5.2 (5.2), p. 182 | identical households: representative objective `∑ βᵗ u(c(t))` | `equation_5_1` (same objective) |
| Thm 5.1 (DMS), p. 183 | continuous, degree-0 homogeneous `x` with Walras' law on `P_ε` is an aggregate excess demand | `theorem_5_1` (codomain `ℝᴺ`, from MWG `proposition_17_E_3`); `theorem_5_1_printed_codomain_trivial` |
| §5.2, p. 184 | indirect utility homogeneous of degree 0 | for CES: `ces_indirect_homogeneous` (general claim not formalised: it is MWG Ch 3 material) |
| Thm 5.2 (Gorman), p. 184 | Gorman indirect utilities aggregate to `v = ∫ aⁱ + b y` | `theorem_5_2` (finite `H`, MWG `roy_gorman`, `proposition_4_B_1_sufficiency`), `theorem_5_2_continuum` (measure space of households), `theorem_5_2_continuum_gradient_instance`, `repHH_royDemand` |
| §5.2, p. 184 | a monotone transformation of a Gorman indirect utility suffices | illustrated by `exercise_5_6_3` (part (d)) |
| §5.2 converse, p. 186 | Gorman form also necessary (for arbitrary income distributions) | `theorem_5_2_converse` (MWG `proposition_4_B_1_necessity` + `parallel_of_invariant`) |
| Thm 5.3(1), p. 186 | maximisers of the representative `v` are Pareto optimal | `theorem_5_3_1`, `theorem_5_3_book` |
| Thm 5.3(2), p. 186 | with `aⁱ` constant, Pareto optima maximise `v` | `theorem_5_3_2` (restated, `b > 0`), `theorem_5_3_book`, `theorem_5_3_2_nonconstant_a_fails` |
| Thm 5.3 proof (5.7)–(5.8), pp. 186–188 | constraint set via Roy's identity; contradiction argument | `repHH_bookConstraint`, `repHH_totalConstraintSet`; the proof is replaced by a direct redistribution argument (see correction 3) |
| §5.3 (5.9), p. 189 | random death: effective discount factor `β̂(1-ν)` | `equation_5_9` (derived from death-time probabilities), `infHor_survival_sum`, `infHor_lifetimeUtility`; `equation_5_9_printed_false` |
| §5.3, p. 189 | expected lifespan `1/ν` | not formalised: side remark |
| §5.3, p. 189 | bequest utility `u(c) + U_b(b)`, `c + b ≤ y` | not formalised separately (set-up for the next item) |
| §5.3, p. 190 | dynastic Bellman equation ⇔ maximising `∑ βˢ u(c_{t+s})` | `section_5_3_dynastic_bellman`, `section_5_3_dynastic_bellman_unique`, `section_5_3_dynastic_bellman_instance`, `infHor_feasiblePlan`, `infHor_income`, `infHor_policyIncome` |
| Thm 5.4, p. 191 | representative firm | `theorem_5_4` (finite `F`, MWG `proposition_5_E_1_ii`), `theorem_5_4_countable`, `theorem_5_4_countable_finiteDim`; `theorem_5_4_printed_false` |
| Thm 5.4 proof (5.10), p. 192 | `p·ŷ ≤ p·∑ ŷᶠ` | inside `theorem_5_4_countable` |
| §5.5 (5.11), p. 192 | discrete objective, summable | `equation_5_11`, `equation_5_11_summable` |
| §5.5 (5.12), p. 193 | continuous objective, integrable | `equation_5_12`, `equation_5_12_integrable`, `compound_exp_rate_eq_pow` |
| §5.5, p. 193 | `(1 + Δ r)^{T/Δ} → e^{rT}`, L'Hospital step, discounting `e^{-rT}` | `section_5_5_compounding_limit`, `section_5_5_compounding_zero`, `section_5_5_log_limit`, `section_5_5_compounding_limit_nat`, `section_5_5_discount_limit` |
| §5.6, economy `E = (H,F,u,ω,Y,X,θ)`, p. 194–195 | consumption sets in `ℝ^∞₊`, cones `Y_f`, shares `θ ≥ 0`, `Σᵢθᵢ_f = 1` | `WelfareEconomy`, `WelfareEconomy.WellFormed` |
| §5.6, allocation / feasibility, p. 195 | `Σᵢ xᵢⱼ ≤ Σᵢ ωᵢⱼ + Σ_f y_fⱼ` | `welfareFeasible` (household sums are series, required to converge) |
| §5.6, price system and `p · x`, p. 195 (+ fn 2) | `p ≥ 0`, `p · x = Σ_j p_j x_j` | `welfareValue`; `welfareValue_smul`, `welfareValue_add`, `welfareValue_add_single` |
| Definition 5.1, p. 195–196 | competitive equilibrium | `definition_5_1` |
| Definition 5.2, p. 196 | Pareto optimality | `definition_5_2` |
| Definition 5.3, p. 196 | local nonsatiation at a bundle | `definition_5_3` (strictly increasing in some good for all small `ε > 0`); `u < ∞` automatic |
| cone ⇒ zero profit (implicit in proof of Thm 5.5) | profits are zero in equilibrium | `welfare_profit_zero` |
| Theorem 5.5, p. 197 | FWT I (finite `H`) | **false as printed**: `theorem_5_5_printed_false`; corrected `theorem_5_5` (LNS at every weakly preferred bundle, finite value of aggregate endowment and of production plans); general form `welfare_first_welfare` (any `H`); swap of sums `welfare_tsum_swap`; non-vacuity `theorem_5_5_instance` |
| (5.13)–(5.16), p. 197–198 | steps of the proof | inside `welfare_first_welfare` (`hcost_ge` = (5.13), `hcost_gt` = (5.14), `hlt_sum` = (5.15), profit step = (5.16)) |
| Theorem 5.6, p. 198 | FWT II (countable `H`, `Σ p_j < ∞`) | **false as printed**: `theorem_5_6_printed_false`; corrected `theorem_5_6` (LNS at weakly preferred bundles, bounded aggregate endowment, bounded production plans) |
| truncations `x[T]`, `y[T]`, p. 199 | `x[T] → x` in the product topology | SLP `seqTrunc` (reused; not restated) |
| Theorem 5.7, p. 199–200 | SWT in `ℓ∞` | `theorem_5_7` (corrected hypotheses, see Corrections 3–5), assembled by `swt_assemble`; setting `SWTSpace`, `swtFeasible`, `swtParetoOptimal`, `swtLNS`, `swtCompetitiveEq` |
| Thm 5.7 "Moreover" (cheaper point), p. 200, 203 | `p·w**ᵢ > 0` ⇒ competitive equilibrium | last conjunct of `theorem_5_7` (via SLP `seq_budget_max_of_cheaper`, cheaper point `0 ∈ Xᵢ`) |
| p. 200–201 remarks (existence corollary, "SWT more important") | narrative | not formalised: narrative |
| §5.7 Part 1, (5.17), p. 201–202 | separation of `P` from `Y′` | `section_5_7_part1` (corrected: separation from `Σ_f Y_f + {ω} − ℓ∞₊`); `swt_separation`, `swt_le_of_weaklyPreferred` (extension to `P̄`), `swtDisposalSet`/`swt_disposal_convex`, `swt_interior_nonempty`; interior claim **false**: `section_5_7_interior_printed_false` |
| §5.7 Part 1, `P ∩ Y′ = ∅` | from Pareto optimality | inside `swt_separation` (`hdisj`) |
| §5.7 Part 2, p. 202 | `Σ_{t≤T}|φ(x̄_t)| ≤ ‖φ‖‖x‖` | `section_5_7_part2_bound` (SLP `sum_abs_coordFunctional_le`) |
| §5.7 Part 2, p. 202–203 | `φ̄ = lim φ(x[T])` continuous, `= Σ p_t·x_t` | `section_5_7_part2_prices` (SLP `lemma_15_5`, `seqRegularPart_euclid`) |
| §5.7 Part 2, p. 203 | `φ̄` replaces `φ` in (5.17) | `section_5_7_part2` (corrected argument) |
| §5.7, end, p. 203 | redistribution (1), conditions (2)–(3), CE | `swt_assemble` |
| §5.8, AD budget, p. 205 | `Σ_t Σ_i p_{i,t} x_{i,t} ≤ Σ_t Σ_i p_{i,t} ω_{i,t}` | `adBudgetSet`, `seqDateValue` |
| §5.8, AD equilibrium + clearing, p. 205 | | `adEquilibrium` (clearing with equality, see Correction 7) |
| §5.8, bonds, zero net supply, p. 205–206 | | `seqEquilibrium` (bond clearing `Σ_h b_t^h = 0`) |
| (5.18), p. 206 | sequential budget | **wrong as printed**: `printedSeqBudgetSet`, `seqTrade_printed_no_max`, `theorem_5_8_printed_false`; corrected `seqBudgetSet` |
| budget equivalence (proof of Thm 5.8) | AD-affordable ⇔ sequentially affordable | `seqTrade_ad_to_seq` (bonds `seqBonds`), `seqTrade_seq_to_ad`, `seqTrade_bonds_clear` |
| Theorem 5.8, p. 206 | AD ⇔ sequential equilibrium | `theorem_5_8_ad_to_seq`, `theorem_5_8_seq_to_ad` |
| (5.19)–(5.20), p. 207 | discrete optimal growth problem | `equation_5_19`, `equation_5_20`, `equation_5_19_optimal` (definitions only) |
| (5.21), p. 208 | household flow budget | `equation_5_21` (gross return `1 + r`), `equation_5_21_printed_ne` |
| (5.22)–(5.23), p. 208 | continuous-time problem | `equation_5_22`, `equation_5_23`, `equation_5_22_optimal` (definitions only) |
| §5.11–5.12 | narrative | not formalised: narrative |

## Exercises

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| Ex. 5.1 (5.4), p. 185 | CES Stone-Geary utility | `ces_utility` |
| Ex. 5.1 (5.5), p. 185 | indirect utility (5.5), Gorman form, homogeneous of degree 0 | `ces_indirect`, `exercise_5_6_1`, `example_5_1_gorman`, `ces_indirect_homogeneous` |
| Ex. 5.1 (5.6), p. 185 | representative utility (5.6) generates `v(p, y)` | `exercise_5_6_2` |
| Exercise 5.1(1), p. 211 | finite-horizon exponential discounting is time consistent | `exercise_5_1_1` (book's constraints), `exercise_5_1_1_general`, `exercise_5_1_1_infinite` |
| Exercise 5.1(2), p. 211 | interpret quasi-hyperbolic objective | not formalised: interpretation (objectives defined: `timeCons_qhValue0`, `timeCons_qhValue1`) |
| Exercise 5.1(3), p. 212 | re-optimised plan need not equal the original | `exercise_5_1_3` (explicit example) |
| Exercise 5.1(4), p. 212 | which axioms are violated | not formalised: discussion |
| Exercise 5.2(1), p. 212 | optimal `c₁, c₂` with deterministic wealth | `exercise_5_2_monotone_transform` (reduction to a time-separable problem), `exercise_5_2_1` (Euler equation), `timeCons_felicity_hasDerivAt`; `exercise_5_2_felicity_neg` (printed formula ill-defined for `c < 1`) |
| Exercise 5.2(2), p. 212 | intertemporal elasticity of substitution | not formalised: with the printed `-1` in the felicity the IES is not constant and has no closed form; a precise statement needs second derivatives of the transformed felicity, left out for time |
| Exercise 5.2(3), p. 212 | stochastic `W`: RRA vs IES | not formalised: the placement of `E` in the printed `V` does not determine when `c₂` is chosen, and the comparison is interpretive |
| Exercise 5.3, p. 212 | prove Thm 5.2 | `exercise_5_3` (= `theorem_5_2`) |
| Exercise 5.4, p. 212 | Thm 5.3 with production | `exercise_5_4` |
| Exercise 5.5, p. 212 | Thm 5.3 with a continuum of commodities | `exercise_5_5` (partial: the Pareto/representative argument for prices `p : [0,1] → ℝ` and any market-clearing predicate that depends on incomes through their total; deriving that predicate from Roy's identity in a function space is not formalised) |
| Exercise 5.6(1), p. 212 | CES demands and (5.5) | `exercise_5_6_1`, `ces_demand`, `ces_holder`, `ces_holder_gt`, `ces_holder_lt`, `ces_priceSum_pos`, `ces_indirect_eq` |
| Exercise 5.6(2), p. 213 | (5.6) gives the representative indirect utility | `exercise_5_6_2`, `example_5_1_gorman` |
| Exercise 5.6(3), p. 213 | no outer power: degree-0 homogeneous, not Gorman, monotone transform is | `exercise_5_6_3`, `ces_utilityNoPower` (`σ > 1`) |
| Exercise 5.7, p. 213 | Poisson death: effective discount rate `ρ + ν` | `exercise_5_7` |
| Exercise 5.8(1), p. 213 | generation-specific `u_t` still give an infinite-horizon problem | `exercise_5_8_1` (and time consistency with date-dependent `u_t`: `exercise_5_1_1_general`, `exercise_5_1_1_infinite`) |
| Exercise 5.8(2), p. 213 | altruism towards grandchildren with `δ` | `exercise_5_8_2_weights` (weights not geometric iff `δ ≠ 0`), `exercise_5_8_2` (time inconsistency example), `timeCons_dynastyU0`, `timeCons_dynastyU1`; the "how would the results differ" discussion is not formalised |
| Exercise 5.9, p. 213 | prove Thm 5.8 | `theorem_5_8_ad_to_seq`, `theorem_5_8_seq_to_ad` |
| Exercise 5.10 (1), p. 213 | budget with bonds `q_{t,t′}` | `exercise_5_10_1` (finite horizon `T`) |
| Exercise 5.10 (2), p. 213 | Thm 5.8 with the extended bonds | `exercise_5_10_2` (with no-arbitrage `q_{t,t′} = q_{t′}/q_t`: extended-bond affordable ⇔ AD affordable; `seqTrade_bond_telescope`); the equilibrium statement then follows exactly as `theorem_5_8_*` (not restated) |
| Exercise 5.11, p. 213 | different discount factors: no representative household | `exercise_5_11`, `exercise_5_11_equal_discount`, `repHH_IsOptSaving`, `repHH_isOptSaving_iff` (log utility as the instance of "general `u`") |
| Exercise 5.12 (1), p. 214 | AD commodities; storage feasibility | `exercise_5_12_1` (`cakeStorageFeasible` ⇔ `Σ_tΣᵢ cᵢ(t) ≤ Y`) |
| Exercise 5.12 (2) | Pareto set | partial: `exercise_5_12_2` (PO ⇒ cake exhausted, `u` strictly increasing and bounded); `cakeUtility`, `cakeParetoOptimal`; the full characterisation (equalised marginal-utility ratios) not formalised |
| Exercise 5.12 (3) | does Thm 5.7 apply? | not formalised: discussion (yes for bounded continuous concave `u` with `u(0)` finite, via `exercise_5_13_1`; no for log/CRRA θ ≥ 1, `exercise_5_14_1`) |
| Exercise 5.12 (4) | unique CE prices and consumption | partial: `exercise_5_12_4` (log utility, `p_t = 1`: `cᵢ(t) = (1−β)βᵗyᵢ` optimal on the budget set and spends `yᵢ`), `exercise_5_12_4_clearing`; uniqueness of the price path and general `u` not formalised |
| Exercise 5.12 (5) | all CE Pareto optimal | not formalised separately (an instance of the corrected Thm 5.5; the storage firm's plans would have to be cast as a `WelfareEconomy` with finite-value plans) |
| Exercise 5.12 (6) | decentralisation by redistribution | partial: `exercise_5_12_4` + `exercise_5_12_4_clearing` (any division `Σ yᵢ = Y` gives the CE allocation `(1−β)βᵗyᵢ`, log case) |
| Exercise 5.13 (1), p. 214 | discounted utility satisfies the truncation hypothesis | `exercise_5_13_1` (book's two-sided form, SLP 15.7 form, truncation closure; needs `0 ∈ X`) |
| Exercise 5.13 (2) | separable production with free disposal: `y[T] ∈ Y` | `exercise_5_13_2` (`separablePlans`), `exercise_5_13_2_neoclassical` |
| Exercise 5.14 (1), p. 214 | CRRA θ ≥ 1 not covered | `exercise_5_14_1`, `crra_tendsto_atBot`, `crraUtility` |
| Exercise 5.14 (2) | SWT with `(ε,…,ε) ∈ Xᵢ` | `exercise_5_14_2` (padded truncations, `ω ≥ |H| e`; by translation, `swt_translate_pareto`) |
| Exercise 5.14 (3) | the modified theorem covers case (1) | `exercise_5_14_3` for `θ > 1` (`crra_concaveOn`, `crra_rpow_convexOn`, `crra_strictMonoOn`, `crra_abs_le`, `crra_seq_lns`, `crra_translate_set`, `crra_translate_utility`, `crraSet`, `swt_add_unit_apply`); `θ = 1` (log) not covered |
