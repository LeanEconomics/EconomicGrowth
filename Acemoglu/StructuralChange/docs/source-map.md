# Source map: Acemoglu Chapter 20

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 20, "Structural Change and Economic Growth", MS pp. 813–848. Pages are the manuscript's printed
pages ("MS p."). Lean names are relative to `Acemoglu.StructuralChange`; names from other projects are qualified.
Departures from the book are in [corrections](corrections.md).

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| Fig 20.1, p. 814 | US employment shares 1800–2000 | not formalised: empirical |
| pp. 813–815 narrative | Kuznets facts, Engel's law, British history | not formalised: empirical/narrative |
| (20.1), p. 815 | `L(t) = e^{nt}L(0)` | `krx_L`, `krx_L_pos`, `krx_L_hasDerivAt` |
| (20.2), p. 815 | CRRA objective over aggregate `c` | `krx_objective`, `krx_HouseholdOptimal` |
| (20.3), p. 815 | Stone–Geary aggregator; domain | `stoneGeary_aggregator`, `stoneGeary_aggregator_eq_exp`, `stoneGeary_aggregator_pos` |
| (20.4), p. 816 | `Y^j = B^j F(K^j, XL^j)`, identical `F` | `krx_Economy` (`f`), `krx_Equilibrium` (fields `manufacturing`, `agriculture`, `services`), `krx_marginal_products` |
| (20.5), p. 816 | `Ẋ/X = g` | `krx_X`, `krx_X_pos`, `krx_X_hasDerivAt` |
| p. 816 | Assumption 4 ensures the TVC | corrected: `proposition_20_2_tvc`; refuted: `proposition_20_2_tvc_printed_false` (Correction 2) |
| (20.6)–(20.7), pp. 816–817 | factor-market clearing | `krx_Equilibrium.capital`, `krx_Equilibrium.labour` |
| (20.8), p. 817 | `K̇ + c^M L = Y^M` (investment from manufactures) | `krx_Equilibrium.manufacturing`; household budget `krx_HouseholdFeasible.budget` |
| (20.9), p. 817 | `c^A L = Y^A`, `c^S L = Y^S` | `krx_Equilibrium.agriculture`, `krx_Equilibrium.services` |
| (20.10)–(20.11), p. 817 | intratemporal Stone–Geary conditions | `equation_20_10`, `equation_20_11`; demands `stoneGeary_demandA/M/S`, budget `stoneGeary_demand_supernumerary`, `stoneGeary_demand_expenditure`, `stoneGeary_demand_pos`; optimality `stoneGeary_aggregator_le`, strict `stoneGeary_aggregator_lt` (via `stoneGeary_log_sum_le`); uniqueness `stoneGeary_foc_unique`; indirect aggregator `stoneGeary_aggregator_demand`, `stoneGeary_kappa`, `stoneGeary_kappa_pos`, `stoneGeary_aggregator_demand_exp` |
| (20.12)–(20.13), p. 817 | `w`, `r` = marginal products | `krx_marginal_products`; `krx_Equilibrium.rA/rM/rS/wA/wM/wS` |
| Equilibrium definition, p. 818 | competitive equilibrium | `krx_Equilibrium`, `krx_Path`, `krx_Admissible`; prices listed as `p^A, p^M` (Correction 7) |
| (20.14), p. 818 | `B^A F(K^A(0), X(0)L^A(0)) > γ^A L(0)` | `equation_20_14` (holds in every equilibrium) |
| Prop 20.1 (20.15)–(20.17), p. 818 | equal sectoral `k`; `p^A = B^M/B^A`, `p^S = B^M/B^S` | `proposition_20_1` (helper `krx_wage_strictMono`); value of output `krx_output_value`; in equilibrium form `krx_equilibrium_facts` |
| Prop 20.2 (20.18), p. 819 | Euler `ċ^M/c^M = (r − ρ)/θ` | corrected `(r − ρ)/(1 − (1 − θ)Ση)`: `equation_20_18`, `proposition_20_2`; in every equilibrium (necessity proved): `proposition_20_2_unconditional`; `= (r − ρ)/θ` iff `r = ρ ∨ θ = 1 ∨ Ση = 1`: `equation_20_18_iff_printed`; refuted: `equation_20_18_printed_false` (Correction 1) |
| Prop 20.2, TVC, p. 819 | TVC under Assumption 4 | `krx_household_sufficiency` (TVC part of sufficiency), `proposition_20_2_tvc` (iff `ρ − n > (1 − θ)Ση·g` along CGP paths), `proposition_20_2_tvc_printed_false` |
| Prop 20.2 (20.19)–(20.20), p. 819 | intratemporal conditions in equilibrium | `proposition_20_2_intratemporal` (every optimum), `proposition_20_2` |
| Prop 20.2 sufficiency (household problem) | Euler + TVC ⇒ optimal | `krx_household_sufficiency` (from Ch 8 `household_sufficiency`); reduced utility `stoneGeary_reducedUtility`, `stoneGeary_reducedUtility_eq` (= `A·u_ε + B`), `stoneGeary_reducedUtility_hasDerivAt`, `stoneGeary_reducedUtility_concave`, `stoneGeary_elasticity`, `stoneGeary_scale`, `stoneGeary_scale_pos`; helpers `krx_crra_strictConcave`, `krx_crra_strictMono`, `krx_integrand_continuousOn`, `stoneGeary_demand_continuousOn` |
| Prop 20.2 necessity (household problem; MS pp. 818–819, Ch 8 §8.2 conditions (8.12)–(8.13)) | optimal ⇒ Euler + TVC | one-good household: `krx_household_necessity` (Euler `krx_nec_euler`, lim-inf TVC `krx_nec_tvc_liminf`, full TVC when discounted wealth converges; helpers `krx_nec_foc`, `krx_nec_ratio_not_lt`, `krx_nec_perturb`, `krx_nec_objective_split`, `krx_nec_integrand_continuousOn`, `krx_nec_tent*`, `krx_nec_rext*`, `krx_nec_discount_congr`, `krx_nec_feasible_congr`, `krx_nec_optimal_congr`); KRX reduction `krx_householdOptimal_reduce`; in equilibrium `krx_equilibrium_necessity`, `krx_maxPrinciple_of_equilibrium`, `krx_maxPrinciple_iff_converges`; every CGP: `krx_maxPrinciple_of_cgp`; **every equilibrium**, full TVC: `krx_maxPrinciple_holds` (steady state `k*`, and `g ≥ 0` or (20.21)), `krx_maxPrinciple_holds_of_discount_ne` ((20.21), `ρ + εg ≠ n + g`), `krx_discounted_capital_tendsto`; `krx_no_equilibrium` (none if `ρ + εg ≤ n + g`); false in general: `krx_example5_equilibrium`, `krx_maxPrinciple_general_false`; `krx_deriv_continuousOn`, `krx_r_continuousOn` |
| Phase 2 unconditional CGP/BGP results (Props 20.3–20.4, (20.22), Exs 20.4(1), 20.5) | the CGP results without the maximum-principle hypothesis | `krx_cgp_necessary_unconditional`, `proposition_20_4_unconditional`, `exercise_20_5_unconditional`, `equation_20_22_unconditional`, `krx_cgp_employment_unconditional`, `krx_cgp_capital_share_unconditional`, `proposition_20_3_unconditional` (no BGP when `g ≠ 0` and `γ^A > 0` or `γ^S > 0`), `exercise_20_4_1_unconditional`, `proposition_20_2_unconditional` |
| BGP definition, p. 819 | all sectors grow at one rate | `krx_BGP` |
| Prop 20.3, p. 819 | no BGP if `γ^A > 0` or `γ^S > 0` | `proposition_20_3` (needs `g ≠ 0`, and the maximum principle for the zero-rate case); refuted without `g ≠ 0`: `proposition_20_3_printed_false` (Correction 4) |
| CGP definition, p. 819 (fn 1) | constant consumption growth ⇔ constant `r` | `krx_CGP`, `krx_c`; constant `r` in every CGP: `krx_cgp_capital_share` (converse direction not stated separately) |
| Prop 20.4, (20.21), p. 819 | CGP exists iff `γ^A/B^A = γ^S/B^S` | `proposition_20_4` (both directions, corrected); "only if" `krx_cgp_necessary` (helpers `krx_three_exp`, `krx_two_exp`, `krx_equilibrium_facts`); "if" `krx_cgp_exists` (helpers `krx_zstar`, `krx_exp_neg_tendsto`); `krx_Δ`, `krx_Δ_eq_zero_iff`; refutations `proposition_20_4_only_if_printed_false` (Correction 5), `proposition_20_4_if_printed_false` (Correction 6) |
| Prop 20.4, `k(t) = k*`, p. 820 | constant effective capital–labour ratio | `krx_cgp_necessary`, `exercise_20_5` (`B^M f'(k*) = ρ + εg`, unique) |
| Prop 20.4, (20.22), p. 820 | `ċ^A = g(c^A − γ^A)`, `ċ^M = gc^M`, `ċ^S = g(c^S + γ^S)` | `equation_20_22` (every CGP with the maximum principle, `t > 0`) |
| Prop 20.4, employment, p. 820 | `L̇^j/L^j` formulas | corrected (factor `L(t)`): `krx_cgp_employment`; refuted: `krx_employment_printed_false` (Correction 3) |
| Prop 20.4, capital share, p. 820 | constant capital share | `krx_cgp_capital_share` (`r` constant, share `k*f'(k*)/f(k*)`) |
| p. 820 narrative | agriculture share falls, services rises | follows from the signs in `krx_cgp_employment` (`L̇^A < nL^A`, `L̇^S > nL^S`); not stated separately |
| pp. 820–821 narrative | shortcomings; pointers to Exs 20.6–20.10 | not formalised: narrative |
| Detrended system ⇒ equilibrium (used for Prop 20.4, Exs 20.4–20.6) | bridge to Ch 8 | `krx_equilibrium_of_detrended`, `krx_detrendedPath`, `krx_MaxPrinciple`, `krx_Z`, `krx_scale`, `krx_ε`, `krx_pA`, `krx_pS`, `krx_pA_pos`, `krx_pS_pos`, `krx_hasDerivAt_of_eqOn` |
| Equilibrium ⇒ detrended system (Phase 2) | converse bridge | `krx_detrended_resource`, `krx_trajectory_of_equilibrium`, `krx_discounted_stock`, `krx_forcing_form`, `krx_steady_exists`, `krx_standing_of_cass`, `krx_samePath_of_detrended`, `krx_detrended_tvc`, `krx_equilibrium_unique_of_maxPrinciple`; dynamics `krx_Trajectory`, `krx_traj_*`, `krx_nss_*` |
| Counterexample to TVC necessity (Phase 2) | `ρ + εg = n + g`, no steady state | `krx_example5`, `krx_example5_admissible`, `krx_example5_equilibrium`, `krx_maxPrinciple_general_false`; `krx_equilibrium_of_detrended_household`, `krx_householdOptimal_of_reduced`, `krx_bl_*` |
| Non-vacuity instances | concrete economies with `f = √·` / `k^{1/2}` | `krx_sqrt_facts`, `krx_sqrt_deriv_one`, `krx_example1`, `krx_example1_admissible`, `krx_example1_cgp`, `krx_example1'`, `krx_example2`, `krx_example2_admissible`, `krx_example3`, `krx_example3_admissible`, `krx_example3_X`, `krx_example3_equilibrium`, `krx_example3_constant`, `krx_example4`, `exercise_20_6_instance` |
| §20.2.1 (20.23)–(20.25), MS pp. 822–823 | sectoral technologies, market clearing | encoded in the hypotheses of `proposition_20_5` (intensive form `Y_s = A_s L_s g_s(k_s)`) |
| (20.26), p. 823 | relative price = ratio of marginal products of CRS `F` | `supplySide_partial_homogeneous`, `supplySide_partial_homogeneous₂`, `supplySide_relative_price` |
| (20.27), p. 823 | factor prices equal sectoral marginal products | hypotheses `h31`, `h32` of `proposition_20_5`; `hr`, `hw` of `proposition_20_6` |
| (20.28), p. 823 | sectoral capital shares | `σ_s = g_s′k_s/g_s`, hypothesis `hσ` |
| Prop 20.5, p. 823 | factor-proportion differences + balanced progress + capital deepening ⇒ `Ẏ₁/Y₁ ≠ Ẏ₂/Y₂` | `proposition_20_5` (complete proof); core `supplySide_pair`, `supplySide_kdot_zero`, `supplySide_sector` |
| (20.29), p. 824 | per-capita production functions | `supplySide_sector` (derivatives of `k`, `Y`, `A g′(k)`, `g/g′ − k`) |
| (20.30), p. 824 | equal growth ⇒ relative price stationary | step `hQ0` of `proposition_20_5` |
| (20.31)–(20.32), p. 824 | `r = p A g′(k)`, `w = p A (g − g′k)` | hypotheses `h31`, `h32` |
| (20.33), p. 824 | `ε_{g₁′} k̇₁/k₁ = ε_{g₂′} k̇₂/k₂` | step `e33` of `supplySide_pair` |
| Rybczynski analogy, p. 825 | open economy: endowment change absorbed by output mix at unchanged factor prices | `supplySide_rybczynski` (from MWG `proposition_15_D_2`, `factor_price_equalization`) |
| Prop 20.6, p. 825 | `N` sectors, balanced between `i, j`, ⇒ `Ẏ_i/Y_i ≠ Ẏ_j/Y_j` | false as printed: `proposition_20_6_printed`, `proposition_20_6_printed_false` (aggregator check `supplySide_harmonic_partial`, `supplySide_example_prices`); corrected `proposition_20_6` |
| §20.2.2 (20.34), p. 826 | CES aggregator | `AcemogluGuerrieri.cesOutput`, `acemogluGuerrieri_cesOutput_rpow` |
| (20.35), p. 826 | resource constraint | hypothesis `e35` of `proposition_20_11` |
| (20.36), p. 826 | Cobb–Douglas sectors | `AcemogluGuerrieri.Y₁`, `AcemogluGuerrieri.Y₂`; `acemogluGuerrieri_cd_growth` |
| (20.37), p. 826 | `α₁ < α₂` | `AcemogluGuerrieri.Valid.α₁_lt_α₂`; instance `acemogluGuerrieri_example_valid` |
| (20.38)–(20.40), p. 826 | exogenous technology, market clearing | hypotheses `dA₁`, `dA₂`, `e39`, `e40` |
| numeraire, p. 827 | `[γ^ε p₁^{1−ε} + (1−γ)^ε p₂^{1−ε}]^{1/(1−ε)} = 1` | `equation_20_41_numeraire` |
| (20.41), p. 827 | `p_s = γ_s (Y_s/Y)^{−1/ε}` are the marginal products | `equation_20_41` |
| (20.42)–(20.45), p. 827 / Ex 20.12, p. 846 | allocation conditions and factor prices | `exercise_20_12`, `acemogluGuerrieri_mpl`, `acemogluGuerrieri_mpk` |
| (20.46)–(20.47), p. 828 | closed forms for `κ`, `λ` | `equation_20_46_47`; `AcemogluGuerrieri.StaticEqm`, `AcemogluGuerrieri.lam` |
| text p. 828 | static equilibrium exists, unique; `λ` increasing in `κ`, `λ > κ` | `acemogluGuerrieri_static_exists_unique` (via `AcemogluGuerrieri.psiIso`, `AcemogluGuerrieri.kappa`), `acemogluGuerrieri_lam_gt`, `acemogluGuerrieri_D_pos` |
| Prop 20.7 (20.48)–(20.49), p. 828 / Ex 20.13 | elasticities of `κ` w.r.t. `K, L, A₁, A₂` and signs | `equation_20_48`, `equation_20_49`, `proposition_20_7`, `exercise_20_13` |
| (20.50), p. 829 | `w/r = ((1−α₁)/α₁)(κK)/(λL)` | `equation_20_50`; `AcemogluGuerrieri.wageRental` |
| (20.51), p. 829 | capital share `σ_K` (and closed form `α₁α₂/(α₁(1−κ)+α₂κ)`) | `equation_20_51`; `AcemogluGuerrieri.sigmaK`, `acemogluGuerrieri_sigmaK_bounds` |
| Prop 20.8 (20.52), p. 829 | `d log(w/r)/d log K = 1/D > 0` | `equation_20_52` |
| (20.53), p. 829 | `d log(w/r)/d log A₂ = −(1−ε)(κ−λ)/D`, sign | corrected `equation_20_53`; `equation_20_53_printed_false` |
| (20.54), p. 829 | `d log σ_K/d log K < 0` iff `ε < 1` | `equation_20_54` |
| (20.55), p. 829 | `d log σ_K/d log A₂ < 0` iff `(α₂−α₁)(1−ε) > 0` | `equation_20_55` |
| (20.56), p. 829 | `Ω` form of `d log σ_K/d log K` | `equation_20_56`, `acemogluGuerrieri_Ω_identity`, `acemogluGuerrieri_Ω_pos` |
| (20.57), p. 829 | `Ω` form of `d log σ_K/d log A₂` | corrected `equation_20_57`; `equation_20_57_printed_false` |
| Prop 20.8 (bundle), p. 829 | (20.52)–(20.55) | `proposition_20_8` |
| text p. 830 | `K`–`L` elasticity < 1 iff `ε < 1` (Section 15.6 evidence) | (20.54) is `equation_20_54`; evidence not formalised (empirical) |
| (20.58), p. 830 | Euler equation | hypothesis `e58`; `acemogluGuerrieri_r_tendsto` |
| (20.59), p. 830 | TVC | hypothesis `e59`; `equation_20_69`, `acemogluGuerrieri_tvc_rate_le` |
| (20.60), p. 831 | log-differentiated (20.42) | `equation_20_60` |
| (20.61), p. 831 | log-differentiated (20.43) | `equation_20_61` |
| Prop 20.9, p. 831 | `n₁−n₂ = z₁−z₂ = (ε−1)(g₁−g₂)/ε` and orderings | `proposition_20_9` |
| Prop 20.10, p. 831 | `g* = min` (ε<1), `max` (ε>1) | `proposition_20_10`; `acemogluGuerrieri_weight_tendsto`, `acemogluGuerrieri_weighted_tendsto_eq` |
| (20.62), p. 832 | `g` = weighted average of `g₁, g₂` | `equation_20_62`; `AcemogluGuerrieri.weight` |
| limits of ratios of exponentials (Props 20.9–20.10) | derivative → c ≠ 0 ⇒ ±∞; bounded ⇒ c = 0 | `acemogluGuerrieri_tendsto_atTop_of_deriv`, `acemogluGuerrieri_tendsto_atBot_of_deriv`, `acemogluGuerrieri_deriv_limit_eq_zero(_of_tendsto)`, `acemogluGuerrieri_growth_eq_of_ratio_bounded`, `acemogluGuerrieri_rate_eq_of_ratio_tendsto` |
| CGP definition, p. 832 | `ċ/c` converges | hypothesis `lgc` of `proposition_20_11` |
| (20.63), p. 832 | `ρ − n ≥ (1−θ) max{a_s/(1−α_s)}` ensures TVC | `equation_20_63` (def), `equation_20_63_strict`, `equation_20_63_insufficient`, `equation_20_69_equality_fails` |
| (20.64), p. 832 | dominance condition | `equation_20_64`, `acemogluGuerrieri_64_pos`, `acemogluGuerrieri_64_ne_one` |
| Equilibrium definition, pp. 827, 831 | optimisation behind the equilibrium conditions | `acemogluGuerrieri_firms_optimal`, `acemogluGuerrieri_output_le_cost`, `acemogluGuerrieri_household_optimal`, `acemogluGuerrieri_costate_tvc` |
| Prop 20.11, p. 833 | unique CGP with (20.65)–(20.68) | existence and uniqueness, near the CGP: `proposition_20_11_existence` (from every initial state with `(χ₀, κ₀)` near `(χ*, 1)` an equilibrium on `[0, ∞)`, household optimal, all limits, → rest point, equal to every other equilibrium from that state), `proposition_20_11_existence_20_63` (under strict (20.63)), `acemogluGuerrieri_initial_states`, `acemogluGuerrieri_initial_states_near`, instance `proposition_20_11_instance`; asymptotics of every equilibrium on `[0, ∞)` with convergent `ċ/c`: `proposition_20_11_halfline` (conclusions `AcemogluGuerrieriCGPLimits`), `acemogluGuerrieri_cgp_tendsto_restPoint`, `acemogluGuerrieri_interest_limit_pos`, `acemogluGuerrieri_kappa_tendsto_one`; uniqueness, global: `acemogluGuerrieri_equilibrium_unique`; exact rest point never an equilibrium: `acemogluGuerrieri_never_at_restPoint`; paths on `ℝ`: `proposition_20_11`; algebra: `acemogluGuerrieri_dominant_rates`, `acemogluGuerrieri_sector1_cgp`; detrended: `proposition_20_11_local_existence` |
| (20.65), p. 833 | `g* = g₁* = z₁* = n + a₁/(1−α₁)` | `equation_20_65` |
| (20.66), p. 833 | `z₂*` and `z₂* < g*` | `equation_20_66` |
| (20.67), p. 833 | `g₂*` and "`g₂* > g*`" | corrected `equation_20_67`; `equation_20_67_printed_false` (instance `acemogluGuerrieri_case_ii_instance`) |
| (20.68), p. 833 | `n₁* = n`, `n₂* < n₁*` | `equation_20_68` |
| proof, p. 833 | `κ* = λ* = 1` from (20.46) | `acemogluGuerrieri_kappa_tendsto`, `acemogluGuerrieri_kappa_tendsto'`, `acemogluGuerrieri_lam_tendsto_one`, `acemogluGuerrieri_lam_tendsto_zero` |
| (20.69), p. 833 | `lim K̇/K < r*` ⇒ TVC | `equation_20_69`; equality case fails `equation_20_69_equality_fails` |
| proof, p. 833 | `r* = θg* + ρ` | wrong: `acemogluGuerrieri_r_star_printed_false`; correct `r* = ρ + θ(g*−n)` in `proposition_20_11`, `exercise_20_15` |
| (20.70), p. 834 | configuration (1) rates | corrected `equation_20_70`; `equation_20_70_printed_false`; contradiction `acemogluGuerrieri_sector2_dominance_impossible`; balanced case `acemogluGuerrieri_balanced_impossible` |
| text p. 835 | `σ_K* = α₁` (α₂ under the converse) | `acemogluGuerrieri_sigmaK_tendsto`, `acemogluGuerrieri_sigmaK_tendsto_zero`, conclusion of `proposition_20_11` |
| text p. 835 | both sectors always grow faster than `n` | asymptotically false in case (ii): `acemogluGuerrieri_sector2_growth_below_n` |
| text p. 835 | interest rate constant in the CGP (Kaldor facts) | `proposition_20_11` (last conjunct), `exercise_20_15` |
| §20.3 opening, pp. 835–836 | economic history (Nurkse, Rostow, Mokyr, Overton) | not formalised: narrative/empirical |
| (20.71), p. 837 | preferences `∫e^{−ρt}(c^A−γ^A)^η c^M` | per-period choice `MatsuyamaHouseholdChoice`; printed form's indirect utility `matsuyama_printed_indirect_utility`, `matsuyama_printed_indirect_convex` (see note N1) |
| (20.72)–(20.73), p. 837 | `Y^M = XF(L^M)`, `Y^A = B^AG(L^A)`; `F, G` C¹, strictly concave, `F(0)=G(0)=0`, `F',G'>0` | `MatsuyamaTechnology` (instance `matsuyama_example_technology`); derived facts `matsuyama_F_deriv_anti`, `matsuyama_G_deriv_anti`, `matsuyama_F_strictMono`, `matsuyama_G_strictMono`, `matsuyama_F_pos`, `matsuyama_G_pos` |
| p. 838 | labour clearing, full employment `L^M = n`, `L^A = 1−n` | built into `MatsuyamaEquilibrium` (field `interior`) |
| (20.74), p. 838 | learning by doing `Ẋ = δY^M` | field `MatsuyamaEquilibrium.learning`; solution in `matsuyama_equilibrium_path` |
| p. 838 labour demand; (20.75), p. 839 | `w = B^AG'(1−n) = pXF'(n)` | fields `wageA`, `wageM`; `equation_20_75` |
| p. 839 | Engel's law: food income elasticity < 1, manufactures > 1 | `matsuyama_income_elasticities` |
| (20.76), p. 839 | `B^AG(1) > γ^A > 0` | hypothesis `h2076` throughout; `matsuyama_ratio_bounds` |
| p. 839 budget, equilibrium definition | | `MatsuyamaEquilibrium` (household maximises given income `w+π`) |
| (20.77), p. 839 | `c^A = γ^A + ηpc^M` | `equation_20_77` (iff: unique maximiser), `matsuyama_log_le`, `matsuyama_utility_exp`, `matsuyama_eqm_foc` |
| (20.78), p. 839 | `φ(n) = γ^A/B^A` | `matsuyamaPhi`, `equation_20_78` |
| p. 840 | `φ` strictly decreasing, `φ(0)=G(1)`, `φ(1)<0`; unique `n* ∈ (0,1)` | `matsuyama_phi_strictAnti`, `matsuyama_phi_zero`, `matsuyama_phi_one_neg`, `matsuyama_phi_continuousOn`, `matsuyama_phi_eq_unique`, `matsuyama_F_div_deriv_strictMono` |
| p. 840 | employment shares constant at `n*` | `matsuyama_equilibrium_path` |
| (20.79), p. 840 | `n* = φ⁻¹(γ^A/B^A)`, increasing in `B^A` | `matsuyamaNstar`, `matsuyama_nstar_spec`, `matsuyama_nstar_unique`, `equation_20_79`, `matsuyama_nstar_strictMono` |
| p. 840 | output in manufacturing grows at `δF(n*)`, increasing in `B^A`; agricultural output constant | `matsuyama_equilibrium_path`, `matsuyamaGrowth`, `proposition_20_12` |
| p. 841 | relative prices change, so agricultural expenditure increases | true in manufacturing units: `exercise_20_18_3`; false in the text's numeraire: `matsuyama_agri_expenditure_printed_false` (correction C1) |
| Proposition 20.12, p. 841 | unique eqm, `n ≡ n*`, `Y^M, c^M` grow at `δF(n*)`, increasing in `B^A` | `proposition_20_12` (existence `matsuyama_equilibrium_exists`, uniqueness `matsuyama_equilibrium_path`, price path, defs `matsuyamaGrowth`, `matsuyamaPrice0`); instance `proposition_20_12_instance` |
| p. 841 (after Prop 20.12) | open economy: higher `B^A` may delay industrialisation / deindustrialise | formal content in `exercise_20_20_2`, `exercise_20_20_3`; Section 19.7 interpretation not formalised |
| §20.4 Taking stock, pp. 841–843 | narrative | not formalised: narrative |
| §20.5 References and literature, pp. 843–844 | Baumol, Ngai–Pissarides, Zuleta–Young, Caselli–Coleman, Gollin–Parente–Rogerson, etc. | not formalised: literature survey |

## Exercises

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| Ex 20.1 (1), p. 844 | Engel's law from (20.3) | `exercise_20_1` (food share strictly decreasing in expenditure, `γ^A > 0`); `exercise_20_1_services` (services share increasing); `exercise_20_1_manufacturing` (manufacturing share constant iff `p^Aγ^A = p^Sγ^S`, i.e. (20.21)); `stoneGeary_shares`, `stoneGeary_shareA/S/M` |
| Ex 20.1 (2), p. 844 | suggest other aggregators | not formalised: open-ended |
| Ex 20.2, p. 844 | prove Prop 20.1 | `exercise_20_2`, `proposition_20_1` |
| Ex 20.3 (1), p. 844 | set up the household problem | `krx_HouseholdFeasible`, `krx_objective`, `krx_HouseholdOptimal` (definitions) |
| Ex 20.3 (2)–(3), p. 844 | Euler + TVC; (20.19)–(20.20) | `exercise_20_3`, `krx_household_sufficiency`, `equation_20_18`, `proposition_20_2_intratemporal` |
| Ex 20.4 (1), p. 844 | prove Prop 20.3 | `exercise_20_4_1`, `proposition_20_3` |
| Ex 20.4 (2), p. 845 | an equilibrium path always exists | under (20.21): `exercise_20_4_2`, `krx_cgp_exists`. (20.21) false, `g > 0`: `krx_forced_path` (detrended path; an equilibrium if services demand and manufacturing employment stay positive), `krx_subsistence_equilibrium` (`γ^S = 0`, `k(0) ≤ k*`), `krx_endowment_equilibrium` (`Δ ≤ 0`, `k(0) = k*`). "Always" is false: `krx_subsistence_no_equilibrium` |
| Ex 20.5 (1), p. 845 | prove Prop 20.4 | `proposition_20_4`, `krx_cgp_necessary`, `krx_cgp_exists` |
| Ex 20.5 (2), p. 845 | characterise `k*` | `exercise_20_5` (`B^M f'(k*) = ρ + (1 − (1 − θ)Ση)g`, `= ρ + θg` if `Ση = 1`; unique; every CGP has `k ≡ k*`) |
| Ex 20.6, p. 845 | global, monotone convergence to `k*` under (20.21) | `exercise_20_6` (Ch 8 `proposition_8_7` with `f̂ = B^M f`, elasticity `ε`, `d = ρ − n − (1 − ε)g`, `m = n + g`; equilibrium whenever services demand and manufacturing employment stay positive), `exercise_20_4_2` (both automatic from `t = 0` data when `k(0) < k*`), `exercise_20_6_instance`. Unconditional: `exercise_20_6_unconditional` (every equilibrium is the saddle path, converges and satisfies the maximum principle); uniqueness `krx_equilibrium_unique`, `krx_equilibrium_unique_of_discount_ne` (`krx_SamePath`: all 14 components for `t ≥ 0`); convergence `krx_equilibrium_tendsto`; instances `krx_example3_unique`, `krx_example4_unique` |
| Ex 20.7 (1), p. 845 | Cobb–Douglas sectors: analogue of Props 20.1–20.2 | `krx_cobbDouglas_marginal`, `exercise_20_7_1` (`K^j/L^j = α_j w/((1 − α_j)r)`, unit-cost price); the Prop 20.2 analogue is the same household theory (`krx_household_sufficiency`, `proposition_20_2_intratemporal`, which allow price paths) |
| Ex 20.7 (2), p. 845 | no balanced growth | `exercise_20_7_2` (algebraic core: (20.19) fails with common consumption growth `≠ 0` and any constant price growth) |
| Ex 20.7 (3), p. 845 | generalised CGP conditions | not formalised: needs the §20.1 equilibrium rebuilt with sector-specific technologies; derivation in notes below |
| Ex 20.8 (1), p. 845 | land model: characterise equilibrium | `krxLand_Equilibrium`, `krxLand_phi`, `krxLand_kappa`, `exercise_20_8_1` (equilibrium ⇒ `φ(L^A/L) = κX^{−ζ}`, rent formula), `exercise_20_8_1_exists` (converse), `exercise_20_8_1_unique` (unique share in `(0,1)` under the subsistence condition), `krxLand_phi_strictMono` |
| Ex 20.8 (2), p. 845 | manufacturing share grows | `exercise_20_8_2` (strictly increasing in `X`) |
| Ex 20.8 (3), p. 845 | land rents | `exercise_20_8_3` (strictly increasing in `X`) |
| Ex 20.9, p. 845 | asymptotic path without (20.21), Cobb–Douglas | `exercise_20_9` (`g > 0`, `ρ + εg > 0`: every equilibrium converges to `k* = (αB^M/(ρ + εg))^{1/(1−α)}`, `r → ρ + εg`, limits of `c^j/X` and `L^j/L`; at most one equilibrium); general `f`: `krx_equilibrium_tendsto`, `krx_asymptotic_sectors`. Existence: `krx_subsistence_equilibrium`, `krx_endowment_equilibrium` with `krx_forcedTechnology_cobbDouglas`; instances with `Δ > 0` and `Δ < 0`: `exercise_20_9_instance` |
| Ex 20.4 (2), 20.9 (tool) | global saddle path of `k̇ = F(k) − mk − z − De^{−gt}`, `ż = z(F'(k) − R)/ε` | `krx_forced_existence`; `krx_forced_shooting`, `krx_forced_converges`, `krx_forced_upper_invariant`, `krx_forced_lower_invariant` |
| Ex 20.10 (1), p. 846 | final-good aggregator, investment from `Y^M`: results unchanged | `exercise_20_10_1` (final-good producer's input mix is the Stone–Geary system; with investment from `Y^M` the rest of §20.1 is unchanged) |
| Ex 20.10 (2), p. 846 | investment from the final good: no CGP | doubtful as printed (Correction 8): `exercise_20_10_aggregate` (maximal final output `κ(B^M XLf(k) − Δ)^{Ση}`), `exercise_20_10_2_crs` (under (20.21), `Ση = 1`: `κB^M F(K, XL)`, constant returns, i.e. Ch 8's canonical model, which has a BGP); the decentralised equilibrium of this variant is not formalised |
| Ex 20.11, p. 846 | prove Prop 20.6 | `exercise_20_11` (printed false), corrected `proposition_20_6` |
| Ex 20.12, p. 846 | derive (20.42)–(20.45) | `exercise_20_12` |
| Ex 20.13, p. 846 | prove Prop 20.7 | `exercise_20_13`, `proposition_20_7` |
| Ex 20.14(1), p. 846 | case `ε > 1`, `g₁* ≥ g₂*` | `exercise_20_14_1` |
| Ex 20.14(2), p. 846 | converse of (20.64): sector 2 dominant | `exercise_20_14_2` (asymptotic algebra + impossibility of sector-1 dominance; `σ_K* = α₂` via `acemogluGuerrieri_sigmaK_tendsto_zero`); path-level version not formalised (would need `proposition_20_11` re-done with the roles of the sectors swapped) |
| Ex 20.15, p. 846 | asymptotic interest rate constant, closed form `ρ + θa₁/(1−α₁)` | `exercise_20_15`, `proposition_20_11` |
| Ex 20.16(1), p. 846 | system (20.80)–(20.81) | `exercise_20_16_1` (every equilibrium solves all three equations), `equation_20_81`, `exercise_20_16_1_kappa`; static allocation `AcemogluGuerrieriStaticAllocation`, `acemogluGuerrieri_static_allocation`, `acemogluGuerrieri_static_allocation_unique`; equilibrium `AcemogluGuerrieriEquilibrium`; defs `AcemogluGuerrieri.eta`, `phiDot`, `chiGrowth`, `chiDot`, `kappaDot` |
| Ex 20.16(2), p. 847 | the TVC | not formalised separately: it is (20.59) rewritten in `χ` (see `equation_20_69`); field `tvc` of `AcemogluGuerrieriEquilibrium`, equivalent form `acemogluGuerrieri_costate_tvc` |
| Ex 20.16(3), p. 847 | solutions of (20.80)+TVC are equilibria | `exercise_20_16_3` (with `κ(0)` the static share; `κ`-equation uniqueness `acemogluGuerrieri_kappa_of_ode`) |
| Ex 20.16(4), p. 847 | CGP ⇔ rest point with `κ = 1` | `exercise_20_16_4` (rest point, positivity of `ϕ*`, `χ*`); `ϕ` constant along the CGP follows from `proposition_20_11` (`ċ/c → a₁/(1−α₁)`) |
| Ex 20.16(5), p. 847 | linearisation: two negative, one positive eigenvalue; local stability | `exercise_20_16_5_partials`, `exercise_20_16_5_eigen`, `exercise_20_16_5`; linear saddle path `exercise_20_16_5_linear`; nonlinear local saddle-path stability `exercise_20_16_5_nonlinear` (2-dim local stable manifold of (20.80) itself, Lipschitz graph; solutions converge, stay in a ball where `ϕ, χ, κ > 0`, unique there; for every `(χ₀, κ₀)` near `(χ*, 1)` exactly one jump `ϕ₀` on the manifold), hypotheses instance `exercise_20_16_5_nonlinear_hypotheses`; ingredients: field `AcemogluGuerrieri.field`, rest point `AcemogluGuerrieri.restPoint`, `acemogluGuerrieri_field_restPoint`, `acemogluGuerrieri_field_contDiffAt`, Jacobian `acemogluGuerrieri_jacobian`, `acemogluGuerrieri_saddle3_hyperbolic`, `acemogluGuerrieri_saddle3_stableEigenCount`, `acemogluGuerrieri_saddle3_jump_not_mem`, `C¹` extension `acemogluGuerrieri_cutoff`, `acemogluGuerrieri_extend`, graph over `(χ, κ)` `acemogluGuerrieri_graph`; uniqueness of the jump among all paths staying near the rest point, whatever `ϕ(0)`: `exercise_20_16_5_jump_unique` |
| Thm 7.19, MS p. 295 (as used in Ch 20) | local stable manifold with confinement and a prescribed Lipschitz constant of the graph map | `stableManifoldLocal` (from `stableManifoldLocal_lp`, the Ch 7 Lyapunov–Perron theorem with its Lipschitz constant stated); `stableManifoldLocal_finrank`, `stableManifoldLocal_disjoint` |
| Ex 20.16(4)–(5), p. 847 (rates) | `r* = ρ + θa₁/(1−α₁)` and `Y/K − ϕ/χ = n + a₁/(1−α₁)` at the rest point | `acemogluGuerrieri_interestRate_star`, `acemogluGuerrieri_outputCapital_star` (defs `AcemogluGuerrieri.interestRate`, `AcemogluGuerrieri.outputCapital`; `acemogluGuerrieri_phiDot_eq`, `acemogluGuerrieri_chiGrowth_eq`) |
| Exercise 20.17, p. 847 | factor-market equilibrium, `k_j = (α_j/(1−α_j))(w/r)` | `ServicesManufFOC`, `servicesManuf_k_eq`, `servicesManuf_pA_eq`, `servicesManuf_rpow_split`; consistency `servicesManuf_sector_exists`, `servicesManuf_foc_exists` |
| Ex 20.17 | relative price of services depends only on `w/r`, `= Cω^{α^M−α^S}`, increasing | `servicesManufRelPrice`, `servicesManufRelPriceConst`, `servicesManuf_relative_price`, `servicesManuf_relPrice_eq`, `servicesManuf_relPriceConst_pos`, `servicesManuf_relPrice_strictMono` |
| Ex 20.17 | relative price of services rises over time | `exercise_20_17_relative_price` (when `p^MA/r` rises, e.g. constant `r`, growing `A`); instance `exercise_20_17_instance` |
| Ex 20.17 | Stone–Geary demand `c^S+γ^S = (η^S/η^M)(p^M/p^S)c^M` | `ServicesManufChoice`, `servicesManuf_demand` (via `equation_20_77`), `servicesManuf_util_pow` |
| Ex 20.17 | employment share of services rises | `servicesManuf_labour_share`, `exercise_20_17_employment_ratio`, `exercise_20_17_employment` (conditional), `servicesManuf_employment_gammaS_zero` |
| Ex 20.17 | can `c^M` grow faster than `c^S`? (yes) | `exercise_20_17_consumption` |
| Ex 20.17 | full dynamic equilibrium characterisation (capital accumulation, Euler) | not formalised: see "Not done" |
| Exercise 20.18 (1), p. 847 | food constant at `B^AG(1−n*) = γ^A + B^AηG'(1−n*)F(n*)/F'(n*)` | `exercise_20_18_1` |
| Ex 20.18 (2) | increasing in `B^A` | `exercise_20_18_2` |
| Ex 20.18 (3) | `p` falls at `δF(n*)`; food expenditure grows at the rate of aggregate output | `exercise_20_18_3` (both constant in food units; both grow at `δF(n*)` in manufacturing units) |
| Exercise 20.19, pp. 847–848 | expanding-variety manufacturing, lab equipment: same qualitative features | `matsuyamaVarPsi`, `matsuyama_variety_psi_strictAnti`, `matsuyama_variety_threshold`, `matsuyamaVarNhat`, `matsuyama_variety_nhat_spec`, `matsuyama_variety_g_eq`, `matsuyama_variety_identity`, `MatsuyamaVarietyEquilibrium`, `matsuyama_variety_marginal_product` (Ch 13 `equation_13_13`), `matsuyama_variety_psi_eq`, `exercise_20_19`, `matsuyama_variety_nhat_strictMono`, `matsuyama_variety_growth_strictMono`; instance `exercise_20_19_instance` |
| Exercise 20.20 (1), p. 848 | comparative advantage determined by `X(0)/B^A` vs `X^F(0)/A^F` | `matsuyamaR`, `matsuyamaMRT`, `matsuyama_R_pos`, `matsuyama_R_strictMono`, `exercise_20_20_1` (at equal allocations; see C2) |
| Ex 20.20 (2) | printed equilibrium equation | `MatsuyamaWorldStatic`, `matsuyama_world_price`, `exercise_20_20_2_equation`, `matsuyama_world_clearing`, `matsuyama_world_n_lt_nF` |
| Ex 20.20 (2) | `n*(0) < n*` | corrected `exercise_20_20_2` (autarky-price hypothesis), `exercise_20_20_2_of_le` (`B^F ≤ B^A`); refuted as printed `exercise_20_20_2_printed_false` (instance `matsuyama_example_world_static`, `matsuyamaExampleF`) |
| Ex 20.20 (3) | manufacturing employment over time (deindustrialisation) | `MatsuyamaWorldPath`, `matsuyama_barrier`, `matsuyama_world_opposite`, `exercise_20_20_3`, `exercise_20_20_3_below_closed`; instance (δ = 0) `exercise_20_20_3_instance` |
| Ex 20.20 (4) | explain delayed industrialisation / deindustrialisation | not formalised: interpretive (formal content is (2)–(3)) |
| Ex 20.20 (5) | welfare at `t = 0` open vs closed; relate to §19.7 | not formalised: open-ended welfare discussion |
