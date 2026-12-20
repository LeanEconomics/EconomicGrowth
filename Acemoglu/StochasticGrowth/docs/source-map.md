# Source map: Acemoglu Chapter 17

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 17, "Stochastic Growth Models", MS pp. 645–695. Pages are the
manuscript's printed pages ("MS p."). Lean names are relative to `Acemoglu.StochasticGrowth`; names
from other projects are qualified (SLP = DynamicProgramming `RecursiveMethods/*`, Miao =
`EconomicDynamics/*`, AKMM = `AKMM/*`). Departures from the book are in
[corrections](corrections.md).

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| (17.1), p. 647 | `Y = F(K, L, z)`, `y = f(k, z)`, `z` a monotone finite chain, `f` increasing in `z` | `brockMirman_res`, `brockMirman_Hyp` (`f_strictMono_z`), chain hypothesis `assumption_16_6_iii` (Ch16) |
| (17.2)–(17.3), pp. 647–648 | sequence problem `max E₀∑βᵗu(c(t))`, `k(t+1) = f + (1 − δ)k − c` | Ch16 `stochBellman_Vstar` for `brockMirman_G`, `brockMirman_U`; `V = V*` in `proposition_17_1` |
| (17.4), p. 648 | Bellman equation `V(k, z) = max_{k′∈[0, f+(1−δ)k]} {u(·) + βE[V(k′, z′)|z]}` | `brockMirman_SX`, `brockMirman_G`, `brockMirman_U`, Ch16 `stochBellman_ProblemB2`; log form `brockMirman_logRHS`, `brockMirman_logBellman` |
| Prop 17.1, p. 648 | `V` unique, strictly increasing in `(k, z)`, strictly concave, differentiable; unique policy | `proposition_17_1` (bounded `u`, see correction 3), `proposition_17_1_deriv` (at positive consumption), `brockMirman_assumption_16_2`, `brockMirman_assumption_16_3`, `brockMirman_assumption_16_4`, `brockMirman_assumption_16_6`, `brockMirman_Hyp_instance`; log case not covered: `example_17_1_unbounded` |
| Proof of Prop 17.1, p. 648 | `k̄ = f(k̄, z_N) + (1 − δ)k̄`, state stays in the compact `[0, k̄]` (printed `(0, k̄)`) | `brockMirman_SX` (= `[0, k̄]`), `brockMirman_Hyp.kbar_max`, `brockMirman_res_le` (correction 5) |
| Prop 17.2, p. 648 | `π(k, z)` strictly increasing in `k` and `z` | corrected: `proposition_17_2_mono_k` (any chain, weak), `proposition_17_2_strict_k` (interior, differentiable continuation), `proposition_17_2_iid`, `proposition_17_2_iid_strict` (i.i.d. `z`); core `brockMirman_policy_le`, `brockMirman_policy_lt`, `brockMirman_argmax_le`, `brockMirman_foc_strict`; proof gap for `z` illustrated by `proposition_17_2_crossing_example` (not a refutation; correction 1); the printed `z`-claim for a persistent chain is neither proved nor refuted |
| Proof of Prop 17.2, p. 648 | FOC `u′(c) − βE[V′(k′, z′)|z] = 0` | `brockMirman_bellman_foc`, `brockMirman_foc` |
| `π^c`, (17.5), p. 649 | stochastic Euler equation `u′(π^c) = βE[(f′(π, z′) + 1 − δ)u′(π^c(π, z′))|z]` | `equation_17_5` (from `brockMirman_bellman_foc` and the envelope `proposition_17_1_deriv` / `brockMirman_envelope`) |
| (17.6), p. 649 | `u′(c(t)) = βE_t[p(t+1)u′(c(t+1))]` | `equation_17_6` |
| (17.7), p. 649 | `k(t+1) = π(k(t), z(t))`, a Markov process | general: the plan `stochBellman_genPlan … pol` of `proposition_17_1`; log example: `brockMirman_path` |
| p. 649 | `k(t)` does not converge to a point when `z` is non-degenerate | `exercise_17_4_2` |
| pp. 649–650 | convergence to a unique invariant distribution, ergodicity, quasi-steady states | general model: not formalised (the text gives no hypotheses; needs SLP Ch. 12–13 Markov theory); log example: `exercise_17_7_1_forget` (independence of `k(0)`), `exercise_17_7_1_invariant`, `exercise_17_7_1_grow`, `exercise_17_7_1_decline`, `exercise_17_7_1_contract`; existence/uniqueness of the invariant measure and time averages not formalised |
| Example 17.1, (17.8), p. 650 | Euler equation for `u = ln`, `zk^α`, `δ = 1`; solved by `αβzk^α` | `brockMirman_euler178`, `brockMirman_logPolicy`, `brockMirman_euler_term`, `equation_17_8` |
| p. 650 | guess `π = B₀ + B₁zk^α`, (17.9) | `brockMirman_guess`, `equation_17_9` |
| p. 650 | (17.9) cannot hold for `B₀ ≠ 0` | `exercise_17_5_1` (feasibility form, correction 12) |
| pp. 650–651 | `B₁ = αβ` for any chain, `π = αβzk^α` | `example_17_1_B1`; Bellman-level verification `example_17_1` (value `A(z) + α/(1 − αβ) ln k`, unique maximiser), engine `brockMirman_logBellman_of`, `brockMirman_logSaving`, `brockMirman_logSaving_lt`, `brockMirman_logSaving_mem`, `brockMirman_logSaving_cons`, `brockMirman_linear_system`, `brockMirman_E_affine`, `brockMirman_E_const_add_mul`, `brockMirman_logSystem` |
| p. 651 | identical to Example 6.4 (certainty) | deterministic case: Ch 6 `Acemoglu.DynamicProgramming.example_6_4` / SLP `log_vstar` (used in `proposition_17_2_crossing_example`) |
| p. 651 | holds for a general Markov process (Ex 17.6) | `exercise_17_6` |
| p. 651 | dynamics as in Figure 17.1; no closed form for `δ < 1` (Ex 17.8) | `exercise_17_7_1_*`; `exercise_17_8` |
| §17.2 setting, p. 651–652 | Arrow–Debreu commodities indexed by histories `zᵗ`; `q[zᵗ|z⁰]` | Miao `BPTree` (histories as lists, `T.pr`); Markov chains via AKMM `tree_markov` |
| p. 651 | Second Welfare Theorem 5.7 decentralises the optimum (Ex 17.10) | not formalised: no SWT on ℓ∞-type commodity spaces; replaced by the direct verification `proposition_17_3_decentralise` |
| (17.10), p. 652 | lifetime budget `ΣΣp₀c ≤ ΣΣw₀ + k(0)` | `equation_17_10` (partial sums of net expenditure; wealth `R₀[z⁰]k(0)`), `stochEqm_netSpend`; printed false: `equation_17_10_printed_false`, `stochEqm_printed_budget_fails` (correction 13) |
| p. 653 | zero profits, no profit term | `proposition_17_3_firm` (profit 0 at the employed capital) |
| (17.11), p. 653 | `Σβᵗ Σ q[zᵗ|z⁰]u(c[zᵗ])` | `stochEqm_util` (= AKMM `pt_util` for state-independent `u`) |
| (17.12), p. 654 | `βᵗq u′(c) = λp₀` | `equation_17_12`; the supporting prices `stochEqm_p0` |
| p. 654 (two displays) | relative prices of claims across histories and the contingent interest rate | immediate from `equation_17_12`; the successor form is `equation_17_20` |
| firm value, p. 654 | `Σβᵗ Σ{p₀(F + (1−δ)Kᵉ) − R₀Kᵉ − w₀L}` | spurious `βᵗ`: `stochEqm_firm_value_printed` (same maximisers; correction 14); firm optimality `proposition_17_3_firm`, `proposition_17_3_firm_crs` |
| (17.13), p. 655 | `p₀(f′ + 1 − δ) = R₀`, `p₀(f − kf′) = w₀` | `equation_17_13`, `stochEqm_R0`, `stochEqm_w0` |
| (17.14), p. 655 | `L[zᵗ] = 1` | built into the per-capita formulation (labour enters only in `proposition_17_3_firm_crs`) |
| (17.15), p. 655 | `kᵉ[zᵗ⁺¹] = s[zᵗ]` | `equation_17_15` (AKMM `pt_prevK`) |
| (17.16), p. 655 | `c + s ≤ f(kᵉ) + (1 − δ)kᵉ` | `equation_17_16` (with equality; departure 6) |
| (17.17), p. 656 | `p₀[zᵗ] = Σ R₀[zᵗ⁺¹]` (riskless arbitrage) | `equation_17_17`; the arbitrage argument in sequential form `exercise_17_16`, `equation_17_21` |
| CE definition, p. 656 | FOCs + market clearing | `stochEqm_IsCE` (adds budget exhaustion; correction 17) |
| (17.18) and next display, p. 656 | substitution gives `u′(c) = βE[u′(c′)(f′ + 1 − δ)|zᵗ]`, identical to (17.6) | `equation_17_18` |
| p. 656 | budget ↔ telescoping / transversality | `stochEqm_nodeSum_pow`, `stochEqm_telescope`, `stochEqm_exhaust_iff`, `stochEqm_exhaust_iff_tvc` |
| **Prop 17.3**, p. 656 | optimal and competitive growth paths coincide | `proposition_17_3` (interior plans with convergent utility: optimal ∧ TVC ↔ CE allocation); pieces `proposition_17_3_decentralise`, `proposition_17_3_household`, `proposition_17_3_household_tsum`, `proposition_17_3_firm`, `proposition_17_3_firm_crs`, `proposition_17_3_optimal`, `proposition_17_3_of_optimal`; non-vacuity `proposition_17_3_instance`. Not done: necessity of the TVC at an optimum (so "optimal ⇒ CE" assumes the TVC), a general SWT |
| sequential budget, p. 657 | `c + Σp̄ a′ ≤ w + a` | `stochEqm_seqBudget` (index corrected; correction 15), satisfied with equality: `exercise_17_14` |
| p. 657 | `p̄[z′|z]` Arrow prices | `stochEqm_pbar` |
| (17.19), p. 658 | recursive household problem | not formalised as a value function (see Ex 17.15); its first-order condition is (17.20) |
| (17.20), p. 658 | `p̄u′(c) = βq V_a(a′, z′)` with the envelope `V_a = u′` | `equation_17_20` |
| p. 658 | market clearing `a′[z′|z] = a′[z]` | `exercise_17_14` (third conjunct: `a[(zᵗ, z′)] = R[(zᵗ, z′)]s[zᵗ]`) |
| (17.21), p. 658 | `Σ p̄R = 1` | `equation_17_21` (⇔ (17.17)), `stochEqm_Rseq`; derivation `exercise_17_16` |
| p. 658–659 | `u′(c) = βE[R u′(c′)]`, `a = k`, identical to (17.6) | `stochEqm_seq_euler`; `a = Rk` in `exercise_17_14` |
| §17.3, p. 660 | `u(C, L)` jointly concave, `C¹`, increasing in `C`, decreasing in `L`, `L ∈ [0, L̄]` | `rbc_Hyp` (corrected: strictly concave, correction 2), `rbc_Hyp_instance` |
| (17.22), p. 660 | RBC Bellman equation (sup over `L`, `K′`) | `rbc_C`, `rbc_Lset`, `rbc_phi`, `rbc_Ured`, `rbc_U`, `rbc_G`; two-control form in `proposition_17_4`; log form `rbc_logRHS`, `rbc_logBellman` |
| Prop 17.4, p. 660 | `V` continuous, strictly concave and increasing in `K`, increasing in `z`, differentiable; unique `π^k`, `π^l` | `proposition_17_4`, `proposition_17_4_deriv`; `rbc_assumption_16_2`, `rbc_assumption_16_3`, `rbc_assumption_16_4`, `rbc_assumption_16_6`, `rbc_bm_Hyp`, `rbc_G_iff`, `rbc_Ured_spec`, `rbc_Lset_lsc`, `rbc_Ured_tendsto`, `rbc_Ured_concave`, `rbc_Ured_strictMono_K`, `rbc_Ured_strictMono_z`, `rbc_labour_unique'`, `rbc_F_tendsto`, `rbc_u_tendsto`, `rbc_C_concave_L` |
| (17.23), p. 661 | Euler `u_c = βE[R u_c′]` and intratemporal `w u_c = −u_l` | `equation_17_23_euler`, `equation_17_23_labour` |
| pp. 661–662 | business-cycle interpretation, procyclical TFP and wages (fn. 3) | not formalised: narrative / empirics |
| Example 17.2, pp. 662–663 | `u = ln C − γL`: `π^k = αβzK^αL^{1−α}` (`B = αβ`), `π^l = (1 − α)/(γ(1 − αβ))` | `example_17_2` (full Bellman verification, unique maximisers), `example_17_2_B`, `example_17_2_euler`, `example_17_2_labour`; engine `rbc_logBellman_of`, `rbc_log_identity`, `rbc_labour`, `rbc_logSystem` |
| p. 663 | income and substitution effects cancel: hours constant | `example_17_2` (labour policy independent of `(K, z)`); the interpretation is narrative |
| §17.4 setting, p. 663–664 | iid endowments on `[z_min, z_max]`, `L(t) = 1` (law of large numbers) | setting of `bewley_IsStationaryEqm` (`M.law` = image of `G` under `z ↦ wz`); the LLN is not formalised (assumed, as in the text) |
| borrowing limit, p. 664 | `a ≥ −z_min/(R − 1)` | corrected `bewley_b` = `wz_min/(R − 1)`: `bewley_natural_limit_sustainable`, `bewley_natural_limit_necessary`; printed false `bewley_borrowing_limit_printed_false`; `R ≤ 1`: `bewley_no_natural_limit`, `bewley_borrowing_limit_R_lt_one` (correction 19) |
| (17.24), p. 665 | Bellman equation of the household | `proposition_17_5` part (1) (`bewley_V`, `bewley_pi`, `bewley_coh_ge`) |
| **Prop 17.5**, p. 665 | `Vʰ` unique, continuous, strictly concave and increasing, differentiable; `π` unique, continuous | `proposition_17_5` (given a Miao solution in cash on hand; uniqueness/existence not formalised; correction 22) |
| **Prop 17.6**, p. 665 | `π` strictly increasing in `a`, `z` | corrected `proposition_17_6` (weakly, strictly where slack); printed strict claim fails: `proposition_17_6_strict_fails`, `proposition_17_6_strict_fails_z`, `proposition_17_6_printed_fails_in_eqm` (correction 20) |
| p. 665 | `k(t+1) = ∫aʰ(t)dh = ∫π dh`, `k* = ∫∫π dΓ dG`, unique invariant distribution assumed | `bewley_IsStationaryEqm` (mean next-period assets; correction 23); existence/uniqueness of `Γ` not formalised (assumed by the text) |
| p. 666 | `R = f′(k*) + 1 − δ`, `w = f(k*) − k*f′(k*)` | conjuncts of `bewley_IsStationaryEqm` |
| (17.25), p. 666 | `f′(k**) = β⁻¹ − (1 − δ)` | hypothesis `h25` of `equation_17_27` |
| **Prop 17.7**, (17.26)–(17.27), p. 666 | `f′(k*) < β⁻¹ − (1 − δ)`, `k* > k**` | `proposition_17_7`, `equation_17_26`, `equation_17_27`, `bewley_law_nondegenerate`; printed false (degenerate `G`): `proposition_17_7_printed_false` with `bewley_exModel`, `bewley_exSolution`, `bewley_ex_xmin`, `bewley_ex_next`, `bewley_ex_integral`, `bewley_sqrt_add_le` (correction 21) |
| Proof of Prop 17.7, p. 666 | via Ex 16.10, divergence of average consumption | replaced by Miao's stationary-martingale proof (`proposition_17_2_3_lt`); correction 21 |
| p. 666–667 | precautionary saving, overaccumulation discussion | not formalised: narrative |
| (17.28)–(17.29), p. 667 | log utility, population growth | setting of `stochOLG_U`, `stochOLG_capital_per_worker` |
| (17.30), p. 668 | `R = αzk^{α−1}`, `w = (1 − α)zk^α` | `equation_17_30`, `stochOLG_R`, `stochOLG_w` |
| Euler, p. 668 | `c₂/c₁ = βR(t+1) = βR(k, z)` | `stochOLG_euler` (ex post); printed false `stochOLG_euler_printed_false` (correction 24) |
| (17.31), p. 668 | `s = βw/(1 + β)` | `equation_17_31` (any finite return distribution), `stochOLG_saving_unique`, `stochOLG_U_eq` |
| p. 668 | `k(t+1) = s/(1 + n)` | `stochOLG_capital_per_worker` |
| (17.32), p. 668 | `π(k, z) = β(1 − α)zk^α/((1 + n)(1 + β))` | `equation_17_32`, `stochOLG_pi`, `stochOLG_A`, `stochOLG_pi_eq` |
| (17.33), p. 668 | unique steady state for `z = z̄` | `equation_17_33` (with `stochOLG_rpow_split`, `stochOLG_gt_iff`, `stochOLG_lt_iff`) |
| Figure 17.1, p. 668–669 | stochastic correspondence: curves for `z_min`, `z_max` start above 45° | `stochOLG_pi_strictMono`, `stochOLG_corr_between`, `stochOLG_above_diagonal`, `stochOLG_below_diagonal`, `stochOLG_invariant_interval`; the invariant distribution is not formalised |
| p. 669 | saving "myopic" (independent of the shock distribution) | `equation_17_31` (the maximiser does not depend on `q`, `Rn`) |
| (17.34)–(17.35), p. 671 | Cobb–Douglas final good, full depreciation, `q < Q` | hypotheses `q < Q`, `0 < α < 1` throughout; `azDynamics_good` uses `w = (1−α)K^α` |
| (17.36), p. 672 | minimum size `M(j) = max{0, D(j−γ)/(1−γ)}` | `azModel_M`, `azModel_M_mono`, `azModel_M_strict`, `azModel_M_of_ge`, `azModel_M_of_le`, `azModel_M_one` |
| features (1)–(3), p. 673 | equal investment `Ī` on a set of measure `p` pays `QĪ` w.p. `p` | used in (17.46); `exercise_17_22_i` (expected capital) |
| p. 673 | if `D = 0` all sectors open and all risk is diversified | not formalised separately (special case `s ≥ D` of `proposition_17_8`, `azModel_isStaticEqm_iff`, which assume `D > 0`) |
| (17.37), p. 673 | log preferences | objective in `azModel_household_optimum`, `exercise_17_23` |
| (17.38)–(17.39), p. 674 | factor prices `w = (1−α)K^α`, `R = αK^{α−1}` | `azModel_eqm_oldUtility_eq` (old consume `R K' = αK'^α`); `proposition_17_8_saving` |
| p. 675 | `P(j,t) = 1` for supplied securities (no losses, free-entry undercutting) | `exercise_17_30_1` (the same Bertrand argument) |
| (17.40)–(17.44), pp. 675–676 | household problem over `s, X, I(j)` | `exercise_17_23` (portfolio over functions), `azModel_household_optimum` (reduced form, with savings) |
| static/dynamic equilibrium, p. 676 | definition (free entry) | `azModel_IsFreeEntryOpenSet`, `azModel_IsStaticEqm` (reduced form, open set `[0,n]`, balanced `I*(n)`); dynamic eqm = `azDynamics_path` |
| (17.45), p. 677 | `s* = β w/(1+β)` | `equation_17_45`, `equation_17_45_unique`, `azModel_portfolioMax_scale` |
| observation (1), p. 677 | balanced portfolio | `exercise_17_23_balanced` (a.e., footnote 4) |
| observation (2), p. 677 | open set is `[0, n]` | `exercise_17_24`, `azModel_freeEntry_openSet_eq` |
| (17.46)–(17.47), p. 677 | reduced portfolio problem | `azModel_portfolioValue`, `azModel_portfolioMax` |
| (17.48), p. 678 | `X* = (1−n)Q s/(Q−qn)` unique optimum | `equation_17_48`, `equation_17_48_unique`, `equation_17_48_full` (`n = 1`), `azModel_portfolio_budget` |
| (17.49), p. 678 | `I*(n) = (Q−q)s/(Q−qn)`, strictly increasing in `n` | `equation_17_49`, `azModel_portfolio_goodCapital` (`qX* + QI* = Qs`) |
| p. 678 | `Q ≥ (2−γ)q` sufficient for a unique intersection | `exercise_17_25`; also necessary: `azModel_unique_iff`, `azModel_multiple_eqm_at_D` |
| p. 679 | with multiple equilibria the one with more sectors is Pareto-better | `azModel_portfolioMax_one_strictMono`, `azModel_eqm_oldUtility_strictMono` |
| Prop 17.8, p. 679 | unique static equilibrium `[0, n*[K]]` | `proposition_17_8`, `azModel_isStaticEqm_iff`, `azModel_nStarFormula_root`, `azModel_nStar_ge`, `azModel_nStar_eq_one_iff`; saving rule `proposition_17_8_saving` (corrected), `proposition_17_8_saving_printed_false` |
| (17.50), p. 679 | `n*[K]` quadratic root for `K ≤ D^{1/α}Γ^{−1/α}`, else 1 | `azModel_nStarFormula`, `azModel_nStar`, `equation_17_50`, `azModel_threshold_iff`, `azModel_nStarFormula_at_D` |
| p. 679 | `n*[K]` increasing in `K` | `azModel_nStar_mono`, `azModel_nStar_strictMono`, `azDynamics_nK_mono`, `azDynamics_nK_strictMono` |
| (17.51), p. 680 | two-point Markov law of motion | `azDynamics_next`, `azDynamics_good`, `azDynamics_bad`, `equation_17_51` |
| p. 680 | first line of (17.51) below the second | `azDynamics_bad_lt_good` |
| (17.52), p. 681 | expected TFP `σ^e(n)` | `azDynamics_sigmaE`, `equation_17_52_closed`, `equation_17_52_hasDerivAt` (`σ^e' = Q(Q−q)²/(Q−qn)²`) |
| Prop 17.9, p. 681 | `σ^e` increasing in `n`, hence in `K` | `proposition_17_9` (strict on `[0,1]`), `proposition_17_9_K` |
| (17.53), p. 681 | `K^QSSB`, `K^QSSG = (QΓ)^{1/(1−α)}` | `equation_17_53_bad` (existence in `(0, K̄)`, fixed-point formula), `azDynamics_KQSSG`, `equation_17_53_good` |
| (17.54), p. 682 | `D < Γ^{1/(1−α)}Q^{α/(1−α)}` ensures `n*[K^QSSG] = 1` | `equation_17_54` (iff with `≤`), `equation_17_54_sufficient`, `azDynamics_savings_KQSSG` |
| regions I–IV, Fig 17.4, p. 682 | I: growth whatever; II: crisis after bad draws; III: `K ≥ K̄` riskless; IV unreachable | I/II: `equation_17_53_bad`, `azDynamics_doubling`; `K̄`: `azDynamics_Kbar`, `azDynamics_nK_Kbar`, `azDynamics_Kbar_lt_KQSSG`; III: `azDynamics_path_absorbed`, `azDynamics_good_absorbed`; IV: `azDynamics_good_lt`, `azDynamics_regionIV_unreachable`; "long time in region II" narrative not formalised |
| p. 682 | in region III the economy converges to `K^SS` | `azDynamics_good_iterate` (closed form `K_SS^{1−α^m}K^{α^m}`), `azDynamics_good_iterate_tendsto`, `azDynamics_path_tendsto_of_absorbed` |
| Prop 17.10, p. 683 | under (17.54) `K(t) → K^SS` a.s. | `proposition_17_10` (independent states, `P(j ≤ γ) = γ`, `γ > 0`); non-vacuity `azDynamics_uniform_instance`, `azDynamics_params_instance`, `proposition_17_10_uniform_instance` |
| (17.55), p. 683 | `Δ log K = log Γ − (1−α) log K + log σ` | `equation_17_55`, `azDynamics_sigmaBad` |
| Prop 17.11, p. 684 | `V_n = n(1−n)[Q(Q−q)/(Q−qn)]²`; hump at `n = Q/(2Q−q)` | `azDynamics_V`, `proposition_17_11_variance`, `proposition_17_11_hasDerivAt`, `proposition_17_11_mono`, `proposition_17_11_i`, `proposition_17_11_ii` (with explicit `K̃ = azDynamics_Ktilde`); `∂V/∂K` stated as monotonicity |
| (17.56), p. 685 | planner's problem | `azPlanner_objective`, `azPlanner_Feasible`, `azPlanner_le_portfolioMax` (relaxation), `azPlanner_eqm_feasible` |
| Prop 17.12, p. 685 | planner: `n^S > n*`, `X^S < X*`, portfolio (17.57); `s ≥ D`: `n^S = n* = 1`, `I^S = s` | `proposition_17_12_inefficient`, `proposition_17_12_more_sectors` (`n^S > n*` for any optimum), `proposition_17_12_waterfilling`, `azPlanner_waterfill_shape` ((17.57) for given `n, X`), `proposition_17_12_full`; `X^S < X*`, existence and uniqueness of the optimum, and existence of `j*` at the optimum: not formalised (see below) |
| Fig 17.5 / pp. 686–687 | cross-subsidisation; pecuniary externality; First Welfare Theorem fails | the perturbation in `proposition_17_12_inefficient` is the cross-subsidy; welfare-theorem discussion narrative, not formalised |
| §17.6.5, p. 687 | a coalition's complex security paying `qX^S + QI^S(j)` makes savers better off | `proposition_17_13_complex_security` |
| Prop 17.13, p. 688 | equilibria of the intermediation game coincide with Prop 17.8 | not formalised: the game (strategies, coalition deviations, equilibrium notion) is not defined in the book; no proof given (Acemoglu–Zilibotti 1997) |

## Exercises

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| Ex 17.1, p. 691 | sufficient conditions for `c(t)` increasing in `k`, `z` | `exercise_17_1` (in `k` always; in `z` for i.i.d. shocks), `brockMirman_cons_le`, `brockMirman_W_strictConcave`, `brockMirman_slice_strictConcave`, `brockMirman_cmb_pt` |
| Ex 17.2, p. 691 | `z(t)` realised after `c(t)`, `k(t+1)` are chosen | not formalised: the timing is ill-posed (the resource constraint `c + k′ = f(k, z) + (1 − δ)k` cannot hold state by state if both are fixed before `z`); "modified production function" is not pinned down |
| Ex 17.3, p. 692 | constant saving rate: stochastic Solow laws of motion; comparison | `brockMirman_solow`, `exercise_17_3_loglinear`, `exercise_17_3_optimal` (`= αβzk^α` iff `s = αβ`), `exercise_17_3_mono` (monotone in `z` for any chain); the verbal comparison is narrative |
| Ex 17.4(1), p. 692 | conditions for `π` strictly increasing | `proposition_17_2_strict_k` (interior + differentiable continuation), `proposition_17_2_iid_strict` (plus i.i.d. `z`); persistence can break the proof's argument: `proposition_17_2_crossing_example` |
| Ex 17.4(2), p. 692 | then `k(t)` cannot converge unless `z` degenerate | `exercise_17_4_2` (pathwise: two separated shock values recurring infinitely often) |
| Ex 17.5(1), p. 692 | (17.9) fails for `B₀ ≠ 0` | `exercise_17_5_1` |
| Ex 17.5(2), p. 692 | `V = B₂ + B₃ ln k + B₄ ln z`, compute the `B`s | corrected: `exercise_17_5_2` (when `E[ln z′|z] = μ + ρ ln z`); general form `example_17_1`; refuted: `exercise_17_5_2_printed_false` (helpers `brockMirman_logBellman_value`, `brockMirman_logBellman_pos`, `brockMirman_detChain`, `brockMirman_detChain_isTransition`, `brockMirman_detChain_E`, `brockMirman_detChain_monotone`, `brockMirman_next3`, `brockMirman_next3_mono`, `brockMirman_z3`) (correction 4) |
| Ex 17.6, p. 692 | `π = αβzk^α` for a general Markov process | `exercise_17_6` |
| Ex 17.7(1), p. 692 | invariant distribution; Figure 17.1; `k` grows when small, falls when large | `exercise_17_7_1_log`, `exercise_17_7_1_forget`, `exercise_17_7_1_grow`, `exercise_17_7_1_decline`, `exercise_17_7_1_invariant`, `exercise_17_7_1_contract`, `brockMirman_kSS`, `brockMirman_log_kSS`, `brockMirman_kSS_pos`, `brockMirman_path`, `brockMirman_path_pos`; the invariant measure itself not formalised |
| Ex 17.7(2), p. 692 | two-state chain, persistence `q → 1`: certainty behaviour | `exercise_17_7_2`, `brockMirman_stayChain`, `brockMirman_stayChain_isTransition`, `brockMirman_lastState_const` (correction 10) |
| Ex 17.8, p. 692 | no closed form for `δ < 1` | restricted class: `exercise_17_8` (`α = β = δ = 1/2`, policies `B₀ + B₁k^α`), `brockMirman_eulerDelta`; the unrestricted non-existence claim is not formalisable (correction 6) |
| Ex 17.9 (1), p. 692 | preference shocks: modified Euler | `exercise_17_9_1` (equilibrium allocation); planner-side necessity only for state-independent `u` (AKMM `eq_7_13`) |
| Ex 17.9 (2), p. 693 | Thm 5.7 applies; decentralisation | `exercise_17_9_2` (direct decentralisation and household optimality; Thm 5.7 not used) |
| Ex 17.10, p. 693 | planner as a sequence problem; conditions of Thm 5.7 | not formalised: Thm 5.7 on an infinite-dimensional commodity space is not available; the decentralisation itself is `proposition_17_3_decentralise` |
| Ex 17.11, p. 693 | explain one multiplier vs `λ̃[yᵗ]` | not formalised ("explain") |
| Ex 17.12, p. 693 | rental market gives the same equilibrium | `exercise_17_12`, `exercise_17_12_firm` |
| Ex 17.13, p. 693 | prove Prop 17.3 | `exercise_17_13` (= `proposition_17_3`) |
| Ex 17.14, p. 693 | sequential trading, sequence formulation | `exercise_17_14` (equilibrium allocation satisfies every sequential budget, assets `a = Rk`), with `stochEqm_seqBudget`; the equivalence of the household's budget sets is the telescoping `stochEqm_telescope` |
| Ex 17.15, p. 693 | Thms 16.1–16.7 apply to (17.19) | not formalised: `a` ranges over an unbounded set and `u` may be unbounded, while Ch 16's Theorems 16.1–16.7 need compact `X` and bounded continuous `U` (as in Ch 16's correction for Ex 16.13(3)) |
| Ex 17.16, p. 693 | derive (17.21) | `exercise_17_16`, `equation_17_21` |
| Ex 17.17, p. 693 | prove Proposition 17.4 | `exercise_17_17` (= `proposition_17_4`) |
| Ex 17.18, pp. 693–694 | labour-augmenting growth: detrending; restriction on `U` for balanced growth | `exercise_17_18_resources`, `exercise_17_18_utility` (discount `β(1 + g)^{1−σ}`), `exercise_17_18_kpr`, `exercise_17_18_log`; necessity of the King–Plosser–Rebelo form: not formalised (a characterisation over all `U`) |
| Ex 17.19, p. 694 | `u = ln C + h(L)`: labour constant | `exercise_17_19`, `rbc_labour_exists`, `rbc_labour_unique` |
| Ex 17.20, p. 694 | prove Prop 17.5 | `exercise_17_20` (= parts of `proposition_17_5`) |
| Ex 17.21, p. 694 | prove Prop 17.6 | `exercise_17_21` (corrected, weak monotonicity; strict part in `proposition_17_6`) |
| Ex 17.22, p. 694 | general `u`: full diversification maximises growth; extreme-risk-aversion counterexample | `exercise_17_22_i` (for given savings, expected capital ≤ `Qs`, strict with safe holdings); `exercise_17_22_leontief_limit` (in the min-utility limit limited diversification *lowers* capital); counterexample not constructed (see below) |
| Ex 17.23, p. 694 | balanced portfolio | `exercise_17_23`, `exercise_17_23_balanced` |
| Ex 17.24, p. 694 | open set is an initial interval | `exercise_17_24` |
| Ex 17.25, p. 694 | `Q ≥ (2−γ)q` ⇒ unique intersection | `exercise_17_25`, `azModel_h_strict` |
| Ex 17.26, p. 694 | prove Prop 17.8: (i) profitable entry if `n < n*`; (ii) infeasible if `n > n*` | `exercise_17_26_i`, `exercise_17_26_ii`, `proposition_17_8` |
| Ex 17.27(1), p. 694 | prove Prop 17.10 | `exercise_17_27_1` (= `proposition_17_10`) |
| Ex 17.27(2), p. 694 | without (17.54): convergence? to a point? | `exercise_17_27_2`: if (17.54) fails strictly, a.s. no convergence to any point (`azDynamics_path_not_tendsto`); convergence in distribution not formalised |
| Ex 17.28, p. 694 | prove Prop 17.11 | `proposition_17_11_variance`, `proposition_17_11_hasDerivAt`, `proposition_17_11_mono`, `proposition_17_11_i`, `proposition_17_11_ii` |
| Ex 17.29, p. 694 | prove Prop 17.12 (planner not balanced) | `exercise_17_29` |
| Ex 17.30(1), p. 695 | Bertrand ⇒ `p(j) = 1` | `exercise_17_30_1` |
| Ex 17.30(2), p. 695 | independent projects ⇒ `K(j) = K(j')` | `exercise_17_30_2` (N projects, i.i.d. Bernoulli payoffs, strictly concave `v`), `azEx_expectedUtility`, `azEx_expectedUtility_swap` |
| Ex 17.30(3)–(5), p. 695 | decentralised eqm; constrained inefficiency; efficient allocation | not formalised: with a continuum of independent projects the exercise needs an exact law of large numbers for a continuum (not in Mathlib); with finitely many projects and general `u, v` there is no closed form to characterise |
| Ex 17.30(6)–(7), p. 695 | open-ended / informal | not formalised (open-ended questions) |
