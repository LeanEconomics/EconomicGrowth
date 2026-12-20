# Source map: Acemoglu Chapter 15

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 15, "Directed Technological Change", MS pp. 563–611. Pages are
the manuscript's printed pages ("MS p."). Lean names are relative to
`Acemoglu.DirectedTechnicalChange`; names from other projects are qualified (AKMM =
DynamicProgramming `AKMM/*`, EG = this repository's other projects). Departures from the book are
in [corrections](corrections.md).

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| §15.1, pp. 563–567 | skill premium facts, 19th-century history, Fig 15.1 | not formalised: empirical/narrative |
| §15.2, p. 568 | L-augmenting `∂F/∂A = (L/A)∂F/∂L` ⇔ `F(AL, H)` | `IsLAugmenting`, `bias_HasPartials`, `definition_15_lAugmenting_iff` (with `bias_hasDerivAt_L`, `bias_hasDerivAt_A`); instance `bias_HasPartials_instance` |
| §15.2, p. 568 | H-augmenting ⇔ `F(L, AH)` | `definition_15_hAugmenting_iff` |
| §15.2, p. 568 | L-biased / H-biased: sign of `∂(MP_L/MP_H)/∂A` | `relativeMPH`, `IsLBiased`, `IsHBiased` |
| §15.2, p. 568 | Harrod-neutral = L-augmenting when H is capital | not separately formalised: same statement as `definition_15_lAugmenting_iff` (Uzawa's long-run result is EG `UzawaModern`, used by §15.6) |
| §15.2, p. 569 | the two-factor CES; it is Ch 2's (2.37) | `directedCES`, `directedCES_eq_cesProduction` |
| (15.1), p. 569; Ex 15.1, p. 604 | `MP_H/MP_L = γ(A_H/A_L)^{(σ-1)/σ}(H/L)^{-1/σ}` | `cesRelativeMPH`, `equation_15_1` (from Ch 2 `example_2_3_sigma`), `exercise_15_1` |
| §15.2, p. 569 | H-augmenting is H-biased iff σ > 1, L-biased iff σ < 1, neutral at σ = 1 | `equation_15_1_hasDerivAt`, `equation_15_1_bias_deriv`, `bias_relativeMPH_eventually`, `proposition_15_bias_iff`, `proposition_15_lbias_iff` |
| §15.2, p. 569 | `σ = -(d log(MP_H/MP_L)/d log(H/L))⁻¹` | `equation_15_sigma_logslope` (via Ch 2 `equation_2_36_power`) |
| §15.2, p. 569 | σ → 0 Leontief limit | `directedCES_tendsto_leontief` (via Ch 2 `example_2_3_limit_zero`) |
| §15.2, p. 570 | from the kink, a small rise in A_H sends the price of H to 0 as σ → 0 | corrected `equation_15_leontief_price_zero` (with `bias_relMP_rewrite`, `bias_rpow_neg_inv_tendsto`); `equation_15_leontief_printed_false` (Correction 1) |
| §15.2, p. 570 | weak equilibrium bias; from (15.1) it is the sign of `d(A_H/A_L)^{(σ-1)/σ}/d(H/L)` | `HasWeakEquilibriumBias`, `equation_15_weak_bias_ces` |
| §15.2, p. 570 | strong equilibrium bias | `HasStrongEquilibriumBias` |
| (15.2), (15.4), p. 571 | CRRA preferences; resource constraint | used inside `proposition_15_5` (u concave with u' = c^{-θ}) and `directedBaseline_consumption_pos` |
| (15.3), p. 571 | final-good CES with elasticity ε | `directedCES γL γH ε 1 1`; marginal-product ratio `equation_15_18_marginal` |
| (15.5)–(15.6), p. 571 | sector production functions | `sectorOutput` (symmetric machines) |
| (15.7), p. 572 | `Ṅ_f = η_f Z_f` | in `IsDirectedBGP` (via `Z_f = g n_f/η_f`), `IsDirectedPath`, `proposition_15_5` |
| (15.8), p. 572 | value = PDV of profits | `equation_15_24_integral` (constant r) |
| (15.9), p. 572 | HJB `rV − V̇ = π` | in `IsDirectedPath`; `directedTransition_rate_of_binding` |
| (15.10), p. 572 | numeraire / ideal price index = 1 | `equation_15_10_iff` (bracket form used throughout) |
| (15.11)–(15.12), p. 573 | producers' problems | not separately formalised: their solutions are (15.13)–(15.17) below |
| (15.13)–(15.14), p. 573 | machine demand `x = (p_L/p^x)^{1/β}L` | `equation_15_13` (from AKMM Romer `eq_13_33`) |
| p. 573 | monopoly price `p^x = 1` | `equation_15_monopoly_price` (from `eq_13_33`) |
| (15.15), p. 574 | `π_L = βp_L^{1/β}L` | `equation_15_15` |
| (15.16)–(15.17), p. 574 | `Y_L = p_L^{(1-β)/β}N_L L/(1-β)` | `equation_15_16` |
| (15.18), p. 574 | `p = γ^{εβ/σ}(N_H H/(N_L L))^{-β/σ}`, `σ = 1+(ε-1)β` | `equation_15_18_marginal`, `directedBaseline_output_ratio`, `equation_15_18`, `equation_15_sigma_def`, `directedBaseline_sigma_pos` |
| (15.19), p. 575 | `ω = p^{1/β}N_H/N_L = γ^{ε/σ}(N_H/N_L)^{(σ-1)/σ}(H/L)^{-1/σ}` | `equation_15_wage` (w_L as marginal value product), `equation_15_19` |
| p. 575 | `σ = -(d log ω/d log(H/L))⁻¹` | `equation_15_19_sigma` |
| (15.20)–(15.21), p. 575 | free entry with complementary slackness | in `IsDirectedBGP`, `IsDirectedPath` |
| (15.22), p. 575 | Euler equation | in `IsDirectedBGP` |
| (15.23), p. 575 | transversality condition | `directedBaseline_tvc`; in `proposition_15_2_printed_case_impossible` |
| (15.24), p. 575 | `V_L = βp_L^{1/β}L/r*` | `equation_15_24`, `equation_15_24_integral` |
| p. 576 | `V_H/V_L = (p_H/p_L)^{1/β}H/L` (price and market-size effects) | `equation_15_VH_VL` |
| (15.25), p. 576 | `V_H/V_L = γ^{ε/σ}(N_H/N_L)^{-1/σ}(H/L)^{(σ-1)/σ}`; increasing in H/L iff σ > 1 | `equation_15_25`, `equation_15_25_mono` |
| p. 576 | `σ ≷ 1 ⇔ ε ≷ 1` | `equation_15_sigma_gt_one_iff`, `equation_15_sigma_lt_one_iff`, `equation_15_sigma_eq_one_iff` |
| (15.26)–(15.27), pp. 576–577 | `η_L V_L = η_H V_H` ⇔ `N_H/N_L = η^σγ^ε(H/L)^{σ-1}` | `bgpTechRatio`, `bgpTechRatio_pos`, `equation_15_27`, `directedBaseline_relProfit_eq`, `directedBaseline_relProfit_lt_one_iff`, `directedBaseline_relProfit_gt_one_iff` |
| (15.28)–(15.29), Prop 15.1, p. 577 | under (15.28) there is a unique BGP, ratio (15.27), growth (15.29) | `IsDirectedBGP`, `sectorReturn`, `bgpBracket`, `bgpInterest`, `bgpGrowth`, `bgpPrice`, `proposition_15_1`, `directedBaseline_bgp_unique`, `directedBaseline_bgp_exists`, `directedBaseline_growth_bounds`, `directedBaseline_ratio_of_equal_returns`, `directedBaseline_interest_unique`, `directedBaseline_max_return_ge`, `directedBaseline_bgpPrice_numeraire`, `directedBaseline_bgpPrice_return`, `directedBaseline_price_pow`, `directedBaseline_sectorReturn_strictMono`; consumption `directedBaseline_consumption_pos`; TVC `directedBaseline_tvc` |
| Prop 15.2, p. 577 | unique path, bang-bang convergence of N_H/N_L | partly: relative profitability off (15.27) `directedTransition_return_ratio`, `directedTransition_return_order`, `directedTransition_return_order'`; monotone ratio `directedTransition_ratio_mono`; core estimate `directedTransition_core`; printed second case impossible `proposition_15_2_printed_case_impossible` (Correction 2), non-vacuity `directedTransition_path_instance`. **Not formalised: existence and uniqueness of the equilibrium path** (needs a saddle-path existence argument for the 2-D (N, C) system with free-entry complementarity; out of reach here) |
| Prop 15.3, p. 578 | weak equilibrium bias always | `proposition_15_3` (with `directedBaseline_techRatio_hasDerivAt`); σ = 1 remark `proposition_15_3_sigma_one` |
| (15.30), p. 579; Ex 15.4, p. 604 | `ω* = η^{σ-1}γ^ε(H/L)^{σ-2}` | `equation_15_30`, `exercise_15_4` |
| Prop 15.4, p. 579 | σ > 2 ⇒ strong bias | `proposition_15_4`; converse `proposition_15_4_iff` |
| p. 580 | ET demand flatter than CT: σ − 2 ≥ −1/σ | `equation_15_30_flatter` |
| §15.3.3, pp. 580–584 | skill premium, Bairoch/Habakkuk, Figs 15.3–15.5, elasticity estimates | not formalised: empirical/narrative |
| p. 584 | planner: no markup, `x^S = (1-β)^{-1/β}p^{1/β}f` | `directedWelfare_sector_bound` (the one-sector problem with marginal cost 1 − β and its maximiser) |
| (15.31), p. 584; Ex 15.6, p. 605 | planner net output | `sectorOutput`, `plannerNetOutput`, `plannerYS`, `plannerPrice`, `equation_15_31` (max over machines, attained), `exercise_15_6`, with `directedWelfare_ces_term`, `directedWelfare_ces_duality`, `directedWelfare_ces_duality_eq`, `directedWelfare_price_share`, `directedWelfare_price_value`; `equation_15_31_printed_false` (Correction 3) |
| p. 584–585 | Hamiltonian and `C^S` constraint | AK reduction `directedWelfare_AK_bound`, `directedWelfare_AK_bound_eq`; printed `C^S` drops the β (Correction 4) |
| Prop 15.5, p. 585 | stationary planner ratio is (15.27); `g^S > g*` | `plannerGrowth`, `proposition_15_5` (feasibility, catching-up optimality via AKMM `ak_optimal`, `g^S > g*`), `directedWelfare_growth_gt`; `proposition_15_5_printed_false` (Correction 5) |
| (15.32), p. 586 | IPF with state dependence; growth rates in terms of `N_H/N_L` | `equation_15_32` |
| §15.4 text, p. 586 | relative research productivity `ηN^δ`: `η` at `δ=0`, `ηN_H/N_L` at `δ=1` | `spilloverDTC_research_ratio` |
| (15.33), p. 586 | scientists' market clearing `S_L + S_H ≤ S` | hypothesis `SL + SH = S` in `proposition_15_6` (equality: scientists' wage positive) |
| (15.34)–(15.35), p. 586 | free entry in the two research lines | `exercise_15_8`, `equation_15_34_35` |
| (15.36), p. 586 | BGP technology market clearing `η_L N_L^δ π_L = η_H N_H^δ π_H` | `equation_15_36` |
| §15.4 text, p. 586 | with `δ = 0`, (15.36) is (15.26) and (15.37) is (15.27) | `equation_15_37_delta_zero` |
| (15.37), p. 587 | `N* = η^{σ/(1−δσ)}γ^{ε/(1−δσ)}h^{(σ−1)/(1−δσ)}` unique solution of (15.36) (`δσ ≠ 1`) | `equation_15_37`, `spilloverDTC_clearing_eq`, `equation_15_37_knife_edge` (δσ = 1) |
| (15.38), p. 587 | long-run relative wage `ω*` | `equation_15_38` |
| (15.39), p. 587 | BGP scientist allocation (corrected) | `equation_15_39`, `equation_15_39_printed_false` |
| (15.40), p. 587 | BGP growth rate `g*` | `equation_15_40`, `proposition_15_6` |
| Prop 15.6, p. 587 | unique BGP with (15.37), growth (15.40), under `(1−θ)g* < ρ` | `proposition_15_6` (uniqueness), `proposition_15_6_exists`, `spilloverDTC_tvc_iff`, `proposition_15_6_tvc` |
| Prop 15.7, p. 588 | `σ < 1/δ`: bang-bang convergence to `N*`; `σ > 1/δ`: divergence to `0`/`∞` | `proposition_15_7_stable_below`, `proposition_15_7_stable_above`, `proposition_15_7_unstable_above`, `proposition_15_7_unstable_below`, `spilloverDTC_direction_stable`, `spilloverDTC_direction_unstable`, ODE lemmas `spilloverDTC_ode_reach`, `spilloverDTC_ode_tendsto`; `proposition_15_7_printed_false` (second case). Uniqueness of the full equilibrium path: not formalised (see below) |
| Prop 15.8, p. 588 | weak equilibrium bias (needs `σ < 1/δ`) | `proposition_15_8`, `spilloverDTC_WeakBias`, `proposition_15_8_printed_false` |
| Prop 15.9, p. 589 | strong bias if `σ > 2 − δ` (needs `σ < 1/δ`) | `proposition_15_9`, `proposition_15_9_converse`, `spilloverDTC_StrongBias`, `proposition_15_9_printed_false`, `proposition_15_9_delta_one_empty`, `proposition_15_9_delta_one` |
| p. 589 text | strong bias "easier" with state dependence (threshold `2 − δ < 2`) | `proposition_15_9` (threshold explicit) |
| (15.41), p. 589 | IPF `Ṅ_f = η_f N_f^λ S_f`, λ ∈ (0, 1] | hypotheses of `equation_15_42`, `equation_15_43` |
| (15.42), p. 590 | BGP growth `n/(1−λ)` | `equation_15_42`, `semiEndogDTC_bgp_exists`, `semiEndogDTC_output_growth` (aggregate vs per worker) |
| p. 590 text | `λ = 1`: no BGP, "infinity in finite time" | `exercise_15_16`, `exercise_15_16_superexponential`, `exercise_15_16_printed_false` |
| (15.43), p. 590 | technology market clearing with `λ` | `equation_15_43`, `equation_15_44` |
| (15.44), p. 590 | relative technology with `λ` | `equation_15_44`, `exercise_15_17` |
| (15.45), p. 590 | long-run relative wage with `λ` | `equation_15_45` |
| Prop 15.10, p. 590 | weak bias without scale effects (needs `λσ < 1`) | `proposition_15_10`, `proposition_15_10_printed_false` |
| Prop 15.11, p. 590 | strong bias if `σ > 2 − λ` (needs `λσ < 1`) | `proposition_15_11`, `proposition_15_11_printed_false` |
| §15.6 opening, p. 591 | σ < 1 empirically plausible | not formalised: empirical |
| §15.6 statics, pp. 591–593 | sector outputs, factor prices = marginal products, `Nπ = (1−β)wX`, `r/w_L` = (15.19) | `laborAugmenting_sectorOutput_eq`, `laborAugmenting_marginal_product`, `laborAugmenting_factorPrice_eq`, `laborAugmenting_profit_share`, `laborAugmenting_ratio` |
| Prop 15.12, p. 592 | σ < 1, rising K/L ⇒ rising N_L/N_K | `proposition_15_12` |
| (15.46), p. 592 | `K̇/K = s_K` | hypotheses (`HasDerivAt K (sK * K t)`) |
| Prop 15.13, p. 592 | δ < 1 ⇒ no BGP | `proposition_15_13` |
| p. 592 text | asymptotic: interest rate cannot be constant (Ex 15.22(2)) | not formalised (see below) |
| (15.47), p. 593 | `rK/(w_L L) = η⁻¹` with δ = 1 | `equation_15_47`, `equation_15_47_exact`, `laborAugmenting_value_growing` |
| p. 593 display | capital share `= γ^{ε/σ}(N_K K/(N_L L))^{(σ−1)/σ}` | `laborAugmenting_capShare_eq` |
| (15.48), p. 593 | `Ṅ_L/N_L − Ṅ_K/N_K = s_K` | `equation_15_48`, `laborAugmenting_m_const` |
| (15.49), p. 593 | interest rate (corrected) | `equation_15_49`, `laborAugmenting_interest`, `equation_15_49_printed_false` |
| p. 593 text | constant `r` and constant `z` ⇒ `N_K` constant ⇒ purely labour-augmenting | `proposition_15_14_necessary` |
| Prop 15.14, p. 593 | δ = 1: CGP with only labour-augmenting change, constant `r`; unique | `laborAugmenting_IsCGP`, `proposition_15_14_necessary`, `proposition_15_14` (existence iff `s_K = η_L S`), `laborAugmenting_interest_solve` (`r* = ρ + θs_K` attainable), `proposition_15_14_printed_false`, `exercise_15_25`, `proposition_15_14_uzawa` (+ `laborAugmenting_cgpData`, `proposition_15_14_uzawa_instance`) |
| p. 594 text | CGP globally stable iff σ < 1 (Ex 15.26) | not formalised (see below) |
| §15.7, pp. 594–595 | Acemoglu (2007) absolute bias, other applications | not formalised: narrative, cited without proof |
| (15.50), p. 597 | Leontief idea `min{b_i K, a_i L}` | `jonesPareto_leontief` |
| p. 597 Pareto laws | `Pr[a ≤ x] = 1 − (x/γ_a)^{−α}` | Mathlib `paretoMeasure`; `jonesPareto_measure_Ioi`, `jonesPareto_measureReal_Ioi` |
| p. 597 text | Pareto variance infinite | `exercise_15_31`, `exercise_15_31_printed_false` |
| p. 597 text | `E[y \| y ≥ y₀] ∝ y₀` | `exercise_15_32` |
| (15.51), p. 598 | joint survival = product | `equation_15_51`, `jonesPareto_joint_survival`, instance `jonesPareto_pair_instance` |
| (15.52), p. 598 | `H(y) = 1 − γK^βL^α y^{−(α+β)}` (for `y ≥ max`, printed `min`) | `equation_15_52`, `equation_15_52_printed_false` |
| (15.53), p. 598 | global production function `max_i min{…}` | `jonesPareto_global`, `jonesPareto_global_le_iff` |
| (15.54), p. 598 | CDF of the max of N iid draws is `H^N`; → 0 | `equation_15_54`, `equation_15_54_tendsto_zero`, instance `jonesPareto_iid_instance` |
| (15.55), p. 599 | normalisation `n(N) = (γNK^βL^α)^{1/(α+β)}` | `equation_15_55` |
| (15.56), p. 599 | limit `exp(−y^{−(α+β)})` | `equation_15_56` (from `Real.tendsto_one_add_div_pow_exp`) |
| (15.57), p. 599 | normalised max ~ Fréchet(α+β) | `equation_15_56`; Fréchet CDF limits `jonesPareto_frechet` |
| (15.58), p. 599 | `Ỹ ≈ ε(t)(γNK^βL^α)^{1/(α+β)}` (approximation) | not formalised: informal approximation; content is (15.56) |
| footnote 3, p. 599 | max of iid draws always converges to Weibull/Gumbel/Fréchet | `footnote_15_3_printed_false` |
| pp. 599–600 | long-run Cobb–Douglas ⇒ labour-augmenting; critique | not formalised: narrative |

## Exercises

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| Ex 15.2, p. 604 | complete Prop 15.1 (both free-entry bind, (15.27), (15.29), TVC) | `exercise_15_2` |
| Ex 15.3, p. 604 | prove Prop 15.2; hint: off (15.27) the two free-entry conditions cannot both bind | `exercise_15_3_hint` (with `directedTransition_rate_of_binding`); rest as Prop 15.2 |
| Ex 15.5, p. 605 | effect of γ on g* ambiguous; when positive | `exercise_15_5` (∂g*/∂γ_H > 0 iff γ(ηH/L)^β > 1, for both signs of σ − 1), with `directedBaseline_sign_lemma`; "intuition" not formalised |
| Ex 15.7, p. 605 | prove Prop 15.5 | `exercise_15_7`, `proposition_15_5` |
| Ex 15.8, p. 605 | derive (15.34)–(15.35) | `exercise_15_8`, `equation_15_34_35` ("intuition": not formalised) |
| Ex 15.9, p. 605 | derive (15.37) | `exercise_15_9`, `equation_15_37` |
| Ex 15.10, p. 605 | prove Prop 15.6 incl. uniqueness and TVC | `exercise_15_10` |
| Ex 15.11, p. 605 | `∂S_H*/∂η_H > 0` if `1 < σ < 1/δ`, `< 0` if `σ < 1` | `exercise_15_11_mono`, `exercise_15_11_anti` ("interpret": not formalised) |
| Ex 15.12(1), p. 605 | prove Prop 15.7; free entry cannot hold in both lines off (15.37); research directed at scarce line iff σ < 1/δ | `exercise_15_12_1`, `spilloverDTC_direction_stable`, `spilloverDTC_direction_unstable`, `proposition_15_7_*` |
| Ex 15.12(2), p. 605 | sign of `∂(N_H^δV_H/N_L^δV_L)/∂(N_H/N_L)` | `exercise_15_12_2` (interpretation: not formalised) |
| Ex 15.13, p. 605 | prove Prop 15.8 | `exercise_15_13` (corrected, with `δσ < 1`) |
| Ex 15.14, p. 605 | planner with state dependence; ratio differs from (15.37) | not formalised (see below) |
| Ex 15.15, p. 605 | derive (15.42) | `exercise_15_15`, `semiEndogDTC_bgp_exists` |
| Ex 15.16, p. 605 | λ = 1 ⇒ no BGP | `exercise_15_16`, `exercise_15_16_solution`, `exercise_15_16_unique`, `exercise_15_16_superexponential`, `exercise_15_16_printed_false` |
| Ex 15.17, p. 605 | derive (15.43)–(15.44) | `exercise_15_17`, `equation_15_43`, `equation_15_44` |
| Ex 15.18, pp. 605–606 | R&D by workers: equilibrium, BGP, Props 15.3–15.4 analogues, dynamics, planner | not formalised (see below) |
| Ex 15.19, p. 606 | quality-ladder version: equilibrium, free entry, BGP, (15.27), Props 15.2–15.4 analogues, planner; (8) pros/cons | not formalised: a separate model (quality ladders with ψq costs and λ steps) needing its own equilibrium setup; (4)–(5) reduce to the baseline algebra with `Q_f` for `N_f`; (8) is discussion. Left for lack of time |
| Ex 15.20, pp. 606–607 | Habakkuk: (1) F(A, L) CRS; (2) N_H fixed, σ ≷ 1 | not formalised: (1) is ill-posed as stated (A a choice in F(A, L)?); (2) with N_H fixed, `∂(η_L π_L)/∂L > 0` for σ > 1, but for σ < 1 the sign is ambiguous (negative only once N_L/N_H is large), so the claim needs a hypothesis. |
| Ex 15.21(1), p. 607 | BGP `p ∝ (H/L)^β` | corrected `exercise_15_21_1` (`p = (ηH/L)^{-β}`); `exercise_15_21_1_printed_false` (Correction 6) |
| Ex 15.21(2), p. 607 | trade at `p' < p` | `exercise_15_21_2` (`η V_H/V_L < 1`: H-research stops); "explain" not formalised |
| Ex 15.22(1), p. 607 | prove Prop 15.13 | `exercise_15_22_1` |
| Ex 15.22(2), p. 607 | no equilibrium with constant consumption growth (δ < 1) | not formalised (see below) |
| Ex 15.23, p. 607 | derive (15.47) | `exercise_15_23`, `equation_15_47_exact` |
| Ex 15.24, p. 607 | derive (15.49) | `exercise_15_24` (corrected formula) |
| Ex 15.25, p. 607 | uniqueness of the CGP | `exercise_15_25`, `proposition_15_14_necessary` |
| Ex 15.26, p. 607 | global stability iff σ < 1 | not formalised (see below) |
| Ex 15.27, pp. 607–608 | wage floor ⇒ unemployment, capital-biased change; Europe | not formalised (see below) |
| Ex 15.28, p. 608 | endogenous skill supply: single crossing, cutoff, H/L = Γ/(1−Γ), multiplicity | not formalised: needs the perpetual-youth schooling model of §9.8; left for lack of time |
| Ex 15.29, pp. 608–610 | a separate model of directed technical change with risk-neutral consumers | not formalised: a new model, not tied to a section |
| Ex 15.30(1), p. 610 | competitive allocation uses several ideas (3-idea example) | `exercise_15_30` |
| Ex 15.30(2), p. 610 | exact aggregation fails | `exercise_15_30` (the multi-idea allocation beats (15.53)) |
| Ex 15.31, p. 610 | Pareto variance infinite | `exercise_15_31` (iff α > 2), `exercise_15_31_printed_false` |
| Ex 15.32, p. 610 | `E[y \| y ≥ y₀] = αy₀/(α−1)`; α < 1 | `exercise_15_32`, `exercise_15_32_integrable_iff` |
