# Source map: Acemoglu Chapter 23

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 23, "Political Institutions and Economic Growth", MS pp. 1023–1094. Pages are the manuscript's printed
pages ("MS p."). Lean names are relative to `Acemoglu.PoliticalInstitutions`; names from other projects are qualified.
Departures from the book are in [corrections](corrections.md).

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| §23.1, pp. 1024–1029 | democracy–growth empirics, 19th-century examples | not formalised: empirical/narrative |
| §23.2 intro / 23.2.1 narrative, pp. 1029–1032 | Corn Laws; regimes not Pareto-rankable; "ideal institutions" infeasible | not formalised: discussion (Pareto optimality of the dictatorship allocations not stated in Lean) |
| (23.1), p. 1030 | `A^m ≥ φα^{α/(1−α)}A^eθ^e/θ^m` | hypothesis `h231` of `proposition_23_1`, `proposition_23_1_spe`, `proposition_23_2` |
| Prop 23.1 / Ex 23.2, p. 1030 | middle class in power: `τ^m = 0`, `τ^e = min(κ(θ^m)/(1+κ), τ̄)` unique MPE | corrected: `proposition_23_1` (τ^m = 0 imposed, `τ̄ ≥ τ^COM`), `proposition_23_1_spe` (unique SPE = Markov); printed: `proposition_23_1_printed_false`, `proposition_23_1_printed_false_cap` |
| (23.2), p. 1030 | `τ^COM = κ(L̄,θ^m,α,φ)/(1 + κ)` | `equation_23_2` |
| Prop 23.2 / Ex 23.3(1), p. 1031 | `θ^e = θ^m`: middle-class rule gives higher output iff `A^m > A^e` | `proposition_23_2` (over all labour-market equilibria at both regimes' policies), `polInst_output`, `polInst_output_eqm` |
| Prop 23.3(1) / Ex 23.4, p. 1033 | workers, Cond 22.1 fails: `τ^e = τ^m = min(1−α, τ̄)` | corrected (`φ > 0`): `proposition_23_3_1`, `polInst_workerPayoffRE`, `polInst_workerPayoffRE_eqm`; printed: `proposition_23_3_1_printed_false` |
| Prop 23.3(2a) / Ex 23.4, p. 1033 | `θ^e = θ^m`, Cond 22.1, `A^m > A^e`: `τ^e = 0`, `τ^m = τ^{Dm}` (net-productivity equalisation) or `1 − α` | corrected (cap, `φ > 0`, `τ̄ < 1`): `proposition_23_3_2a`, `polInst_tauEq`, `polInst_tauEq_spec` (`(1−τ^{eq})^{1/(1−α)}A^m = A^e`; `τ^{eq} ≥ 1−α ⟺ α^{1/(1−α)}A^m ≥ A^e`), `polInst_tauD`; payoff `polInst_workerPayoff` justified by `polInst_workerPayoff_isSup`; printed: `proposition_23_3_2_printed_false` |
| Prop 23.3(2b), p. 1033 | mirror case `A^e > A^m` | `proposition_23_3_2b` (via `polInst_workerPayoff_swap`) |
| p. 1033 text | with Cond 22.1 democracy taxes less than both dictatorships | `polInst_democracy_taxes_less` |
| §23.3 intro, p. 1034 | dynamic trade-offs (narrative) | not formalised: narrative |
| §23.3.1 setup, pp. 1035–1036 | agents, deaths ε, occupations, `τ ≤ τ̂`, barrier `B`, `b = β⁻¹B/L̄` | setting of the definitions below |
| (23.3)–(23.4), pp. 1036–1037 | production, profits `π(k | a, w, τ)` | `sclerosis_profit`, `sclerosis_profit_eq` |
| (23.5), (23.9), pp. 1037, 1039 | `Π^z = max_k π`; `k = (β(1−τ))^{1/(1−α)}aL̄` | `equation_23_9`, `sclerosis_kStar` |
| (23.6), p. 1037 | labour market clearing | built into `sclerosis_IsLabourEqm` |
| (23.7), p. 1037 | two-state talent chain | `sclerosis_step` |
| (23.8) / Ex 23.7, pp. 1038, 1091 | stationary share `M = σ^L/(1−σ^H+σ^L) ∈ (0,1)` | `equation_23_8`, `exercise_23_7` (stationary + unique), `sclerosis_step_sub`, `sclerosis_iterate_sub`, `exercise_23_7_converges` |
| p. 1038 | `ML̄ > 1`, `L̄ > 2` | hypotheses `hML`, `hML'` (`(1−M)L̄ ≥ 1`) of `sclerosis_masses_spec` etc. |
| timing / MPE definition, pp. 1038–1039 | economic equilibrium given policies | value system `sclerosis_IsValue` + `sclerosis_IsLabourEqm`; MPE of the policy game not formalised as a game object (policy choices proved as optimal choices: `proposition_23_4_tax`, `proposition_23_4_barrier`) |
| (23.10), p. 1040 | `Π^z = (1−α)α⁻¹(β(1−τ))^{1/(1−α)}A^zL̄ − wL̄` | corrected: `equation_23_10` (`β^{α/(1−α)}(1−τ)^{1/(1−α)}`); printed: `equation_23_10_printed_false`, `sclerosis_printedGain`, `sclerosis_printedGain_lt` |
| (23.11), p. 1040 | tax revenue `T = α⁻¹τ(β(1−τ))^{α/(1−α)}L̄∫a` | `equation_23_11`, `equation_23_11_integral` |
| (23.12)–(23.15), pp. 1040–1041 | value recursions `W^z`, `CW^z`, `V^z`, `CV^z` | `sclerosis_IsValue` |
| p. 1041 / Ex 23.5, p. 1091 | `V^z` strictly monotone in `w, T, Π^z`; `V^H > V^L` | `exercise_23_5` (needs `σ^H ≥ σ^L`, bounded values), `exercise_23_5_current`; instance `sclerosis_isValue_instance`, `sclerosis_exercise_23_5_nonvacuous` |
| p. 1041 | `NV(H,1) ≥ NV(a,e) ≥ NV(L,0)` | `sclerosis_NV_order` (strict across skills); tools `sclerosis_nonneg_of_rec`, `sclerosis_clamp_diff`, `sclerosis_max_sub` |
| p. 1041–1042 | entry vs sclerotic equilibrium (definitions) | `sclerosis_entry_unique` / `sclerosis_sclerotic_wages` hypotheses `w^L ≤ w^H` vs `w^H < w^L` |
| (23.16)–(23.17), p. 1042 | thresholds `w^H`, `w^L` | `equation_23_16_17` (with the corrected gain; the continuation term `D^z = β(CV^z − CW^z)`) |
| (23.18), p. 1042 | entry equilibrium iff `w^H ≥ w^L`; wages below both give excess demand | `sclerosis_wage_ge`, `sclerosis_entry_unique` |
| (23.19), p. 1043; Fig 23.1 | `w^E = w^H` | `sclerosis_entry_unique`, `equation_23_19` (model masses `sclerosis_masses`, `sclerosis_masses_spec`) |
| p. 1044; Fig 23.2 | sclerotic, ε = 0: every `w ∈ [w^H, w^L]` an equilibrium wage | `sclerosis_sclerotic_wages` |
| p. 1044 | ε > 0: unique wage `w^H` | `sclerosis_deaths_unique` |
| footnote 4, p. 1044 | `w^H` is the lower-hemicontinuous selection at ε = 0 | `footnote_23_4`, `sclerosis_lhc_selection`, `sclerosis_IsLhcPoint`, `sclerosis_wageSet` |
| (23.20), p. 1045 | `μ(t) = σ^Hμ(t−1) + σ^L(1−μ(t−1))` (sclerotic), `= 1` (entry) | sclerotic: `sclerosis_deaths_share`, `sclerosis_deaths_mu` (share `(1−ε)p + ε → p`), `equation_23_20_monotone` (μ ↓ M from μ(0) > M); entry: `equation_23_19` (`e₂ = e₃ = 0`) |
| p. 1045 | `μ(0) = 1` with `e(−1) = 0` | not formalised: initial-condition remark |
| §23.3.2, p. 1045 | workers set `τ = τ̂` at the tax stage | `proposition_23_4_tax` |
| (23.21), p. 1045 | `T^E = α⁻¹τ̂(β(1−τ̂))^{α/(1−α)}L̄Σa` | `equation_23_21`, `sclerosis_transfer` |
| p. 1046 | `b = 0` maximises `w^E + T^E` | `proposition_23_4_barrier` |
| p. 1046 | with `b ≡ 0`, NV(H,0) = 0 and thresholds are net revenues | `proposition_23_4_thresholds` |
| (23.22), p. 1046 | `V^H = W^H = W^L = (w^D + T^D)/(1−β)` | `equation_23_22` |
| Prop 23.4, (23.23), p. 1046 | unique democratic eqm `τ̂`, `b = 0`, `μ = 1`, `w^D = (1−α)α⁻¹(β(1−τ̂))^{α/(1−α)}A^H` | corrected: `proposition_23_4`, `equation_23_23` (`w^D = (1−α)(1−τ̂)Y^D`), `sclerosis_netRev_lt`; printed: `equation_23_23_printed_false`, `sclerosis_printedWage_noEqm` |
| (23.24), p. 1046 | `Y^D = α⁻¹(β(1−τ̂))^{α/(1−α)}A^H` | `equation_23_24` |
| p. 1047 | net output `(α⁻¹ − β(1−τ̂))(β(1−τ̂))^{α/(1−α)}A^H` | `sclerosis_netOutput_democracy` |
| p. 1047 | perfect equality / no rents in democracy | `equation_23_22` (`V^H = W^H = W^L`) |
| §23.3.3 tax vote, p. 1047 | elites vote over `τ` after investment; per-capita transfer `τ·y(μA^H+(1−μ)A^L)` | `oligDemoc_taxPayoff`, `oligDemoc_tax_zero_iff` |
| Condition 23.1, p. 1047 | `L̄ ≥ A^H/(2A^L) + 1/2` ⇒ elites prefer `τ = 0` | `oligDemoc_cond231`, `condition_23_1` (high skill always; low skill when `μ ≤ 1/2`; so the majority always), `condition_23_1_iff` (exact condition at `μ = 1/2`); "both prefer zero taxes": `condition_23_1_printed_false` (correction 16) |
| p. 1047 "both groups maximise by minimum wages" | `V^z` strictly decreasing in a stationary wage | `oligDemoc_value_wage`, `oligDemoc_value_wage_strictAnti` |
| (23.25), p. 1047 | `w^H = 0` iff `b ≥ b^E(t)` | corrected: `equation_23_25` (`π^H + β(CV^H − CW^H)/L̄ = Ṽ^H/L̄`, `w^H = 0 ↔ b ≥ b^E`), `oligDemoc_wH`, `oligDemoc_bE`; printed: `equation_23_25_printed_false`, `oligDemoc_bE2325_printed` (correction 11) |
| (23.26)–(23.27), p. 1048 | `Ṽ^L`, `Ṽ^H` | `equation_23_26_27` (unique solution of the Bellman system with the `max`), `oligDemoc_VL`, `oligDemoc_VH`, `oligDemoc_bellman_iff`, `oligDemoc_VL_pos`, `oligDemoc_VH_pos`, `oligDemoc_VL_lt_VH` |
| p. 1048 "W = 0 for all workers" | workers' values zero | `oligDemoc_workers_zero`, `oligDemoc_workers_unique` |
| (23.28), p. 1048 | `b^E` sufficient for zero wages | corrected: `equation_23_28` (`Ṽ^H − bL̄ ≤ 0 ↔ b ≥ Ṽ^H/L̄`); printed: `equation_23_28_printed_false`, `oligDemoc_bE2328_printed` (correction 12) |
| pp. 1043–1044, 1048 sclerotic eqm | `w^H = 0 < w^L`; `ε → 0` wage `w^H` | `oligDemoc_sclerotic` |
| (23.29), p. 1048 | `Y^E(t) = α⁻¹β^{α/(1−α)}[μA^H + (1−μ)A^L]` | `equation_23_29`, `oligDemoc_YE`, `oligDemoc_YE_strictMono` |
| (23.20) dynamics, p. 1048 | `μ(t) → M`, decreasing for `μ(0) > M` | `oligDemoc_mu_eq` (closed form), `oligDemoc_mu_mem`, `oligDemoc_mu_tendsto`, `oligDemoc_mu_antitone`, `oligDemoc_mu_strictAnti`, `oligDemoc_M_mem`, `oligDemoc_M_fixed` |
| (23.30), p. 1048 | `Y^E(t) → Y^E_∞` | `equation_23_30`, `oligDemoc_YE_mu_antitone`, `oligDemoc_YE_mu_strictAnti` |
| p. 1049 `μ(0) < M` case | `μ, Y^E` increasing | covered by `oligDemoc_mu_eq` (sign of `μ(0) − M`); not stated separately |
| Prop 23.5, p. 1049; Ex 23.8, p. 1091 | oligarchic eqm: `τ = 0`, `b = b^E`, `w = 0`, `μ` law, `Y^E → Y^E_∞`, decreasing for `μ(0) > M` | `proposition_23_5` (with `σ^H > σ^L` for "decreasing"); non-uniqueness of `b`: `proposition_23_5_barrier_not_unique`; "decreasing" without `σ^H ≥ σ^L`: `proposition_23_5_printed_false` (correction 13) |
| p. 1049 `Y^D < Y^E(0)` | oligarchy starts richer when `μ(0) = 1` | `proposition_23_6_1` (first conjunct) |
| Condition 23.2, p. 1049 | `⟺ Y^D > Y^E_∞` | `oligDemoc_cond232`, `condition_23_2` |
| (23.31), p. 1050 | `Y^E(0) > Y^D ⟺ μ(0) > μ̄(0)`; `μ̄(0) > M ⟺` Cond 23.2 | `equation_23_31`, `oligDemoc_mubar`, `oligDemoc_mubar_eq`, `oligDemoc_YE_lt_YD_iff`, `oligDemoc_YD_lt_YE_iff`, `oligDemoc_mubar_gt_M_iff` |
| Prop 23.6(1), p. 1050; Ex 23.9 | `μ(0) = 1`: `Y^E(0) > Y^D`; always ahead without Cond 23.2; leapfrogging after `t'` with it; more likely for low `τ̂, A^L/A^H, M` | `proposition_23_6_1` (needs `σ^H > σ^L`, `τ̂ > 0`), `oligDemoc_cond232_mono`, `oligDemoc_cutoff` |
| Prop 23.6(2), first claim | `μ(0) > max{M, μ̄(0)}` ⇒ part (1) results | `proposition_23_6_2_above` |
| Prop 23.6(2), second claim | Cond 23.2 and `μ(0) < μ̄(0)` ⇒ `Y^E(t) < Y^D` ∀t | `proposition_23_6_2_below` (needs `σ^H ≥ σ^L`) |
| Prop 23.6(2), third claim | no Cond 23.2 and `μ(0) < M` ⇒ `Y^E(t) > Y^D` ∀t | false: `proposition_23_6_2_printed_false`; corrected: `proposition_23_6_2_corrected` (`μ̄(0) < μ(0) ≤ M`), `proposition_23_6_2_eventually` (correction 14) |
| pp. 1050–1053 interpretation, Fig 23.3 | US vs Caribbean; figure | not formalised: narrative/figure (the comparative statics are `oligDemoc_cond232_mono`) |
| p. 1053 inequality | oligarchy more unequal; democracy perfect equality | partial: workers' oligarchy value 0 (`oligDemoc_workers_zero`) vs `W^L > 0` (`oligDemoc_WD_pos`); equality in democracy is (23.22), sibling's §23.3.2 |
| p. 1054 | non-elites better off in democracy; high-skill elites better off in oligarchy | `oligDemoc_WD_pos`; `oligDemoc_WD_lt_VH` (uses `M L̄ > 1`), `oligDemoc_democ_factor_le` |
| p. 1053 `W^L` display | democratic value of all agents | `oligDemoc_WD`, `oligDemoc_WD_eq` (`(w^D + T^D)/(1 − β)`), `oligDemoc_wD_zero_rent` (corrected (23.23) wage) |
| p. 1054 "if τ̂, A^L/A^H, σ^L, L̄ low" | low-skill elites prefer democracy | not formalised separately: monotonicity in `A^L/A^H`, `σ^L`, `L̄` is visible in `oligDemoc_X`; in `τ̂` it needs the derivative of `((1−τ)+τ/(1−α))(1−τ)^{α/(1−α)}` (not done) |
| Prop 23.7, (23.32), p. 1054; Ex 23.11(1) | (23.32) ⇒ low-skill elites better off in democracy | `proposition_23_7` (printed hypothesis, true), `proposition_23_7_iff` (sharp corrected condition), `oligDemoc_eq2332`, `oligDemoc_eq2332_printed`, `oligDemoc_X`; printed (23.32) is not the condition: `equation_23_32_printed_false` (correction 15) |
| p. 1054 "low-skill elites prefer to remain entrepreneurs" | `Ṽ^L > 0` = worker value in oligarchy | `proposition_23_5` (conjunct `0 < Ṽ^L`), `oligDemoc_VL_pos` |
| §23.3.5 regime law, p. 1055 | `D(t) = 0` iff `d(t−n) = 0` ∀n ≥ 0; permanent democracy | `regimeDynamics_D`, `regimeDynamics_D_eq_zero_iff`, `regimeDynamics_D_eq_one_iff`, `regimeDynamics_D_succ`, `regimeDynamics_D_absorbing` |
| p. 1055 elite vote over `d(t)` | majority of current elites | `regimeDynamics_democratise` |
| Prop 23.8 first part, p. 1056; Ex 23.11(3), 23.14 | without (23.32) oligarchy forever | `proposition_23_8_1` (with the corrected (23.32); since printed ⇒ corrected, "printed fails" is weaker) |
| Prop 23.8 second part | with (23.32), `β ≤ β̄`: oligarchy until `t̃ = min{t : μ(t) ≤ 1/2}`, then democracy | vote timing: `proposition_23_8_2`, `regimeDynamics_ttilde`, `regimeDynamics_ttilde_spec`; `β̄`: `regimeDynamics_betaBar`, `regimeDynamics_betaBar_mem`, `regimeDynamics_no_deviation`, `regimeDynamics_VH_le`; after `t̃` (`τ = τ̂`, `b = 0`, `μ = 1`) is Prop 23.4 (sibling) |
| pp. 1056–1057 discussion | transition when Cond 23.2 holds; joint satisfiability | `exercise_23_11_2` (example also satisfies Cond 23.2 and `M < 1/2`) |
| §23.4.1 General insights (pp. 1057–1060) | verbal: de jure vs de facto power, persistence | not formalised: narrative |
| §23.4.2 Property-rights example (pp. 1060–1061) | verbal historical example | not formalised: narrative |
| §23.4.3 Modelling framework (pp. 1061–1063) | state `(P(t), W(t))`, maps `ϕ, φ, ι, ρ`, diagram p. 1063 | `deJure_economicInstitutions`, `deJure_performance`, `deJure_step`, `deJure_path`, `deJure_path_succ` |
| §23.4.3 (p. 1062) | `P`, `W` are the Markov state variables | `deJure_path_markov` |
| §23.4.3 (derived) | self-perpetuating institutions are constant; without de facto power, politics is independent of resources | `deJure_persistence`, `deJure_politics_autonomous` |
| §23.4.4 Emergence of democracy; British Reform Acts 1832–1918 (pp. 1064–1068) | verbal model and history | not formalised: narrative (the model's simplified version is Ex 23.15) |
| (23.33), p. 1069 | risk-neutral discounted utility | embedded in the linear Bellman objectives of `IsSymmetricMPEWith` (not a separate item) |
| (23.34)–(23.37), p. 1070 | factor prices `w^c = A`, `R^c = 0`, `w^e = λ(1−δ)A`, `R^e = (1−λ)(1−δ)AL/M` | `deFacto_wc`, `deFacto_Rc`, `deFacto_we`, `deFacto_Re` |
| (23.38), p. 1071 | `ΔR > 0` | `equation_23_38` |
| (23.39), p. 1071 | `Δw > 0` | `equation_23_39` |
| (23.40)–(23.42), pp. 1071–1073 | de facto power of each group; elite rule iff `P^E ≥ P^C` | `deFacto_eliteIndexN`, `deFacto_eliteIndexD` (index form `ω ≤ x`), `PersistenceEconomy` |
| (23.43), p. 1074 | elite power probability `p = F[...]` | `deFacto_eliteIndexN/D` with `F`; `deFacto_eliteIndexN_self`, `deFacto_eliteIndexD_self` |
| (23.44), p. 1074 | elite Bellman equation in `N` | `deFacto_stagePayoff`, `IsSymmetricMPEWith` (value + global optimality) |
| (23.45), p. 1074 | elite FOC in `N` with complementary slackness | `equation_23_45`, `deFacto_deriv_nonpos_of_max`, `deFacto_deriv_eq_zero_of_max` |
| footnote 6 / `Γ^E`, `Γ^C`, p. 1075 | best responses = FOC + strict local SOC | replaced by global optimality in `IsSymmetricMPEWith`; sufficiency `deFacto_elite_global_max`, `deFacto_citizen_global_max`; SOC content `deFacto_on_decreasing_branch` (Correction 18) |
| (23.46), (23.47), p. 1075 | citizen Bellman in `N`; citizen-deviation probability | `IsSymmetricMPEWith`, `deFacto_citizenIndexN`, `deFacto_citizenIndexD`, `deFacto_citizenIndexN_self`, `deFacto_citizenIndexD_self` |
| (23.48), p. 1075 | citizen FOC in `N` | `equation_23_48` |
| (23.49), (23.50), p. 1075 | elite Bellman and FOC in `D` | `IsSymmetricMPEWith`; FOC via `deFacto_hasDerivAt_payoff` (used in `institutionsPersist_mpe_foc`, `exercise_23_16_1`) |
| (23.51), (23.52), p. 1076 | citizen Bellman and FOC in `D` | `IsSymmetricMPEWith`; FOC via `deFacto_hasDerivAt_payoff` (in `exercise_23_16_1`) |
| Definition of symmetric MPE, p. 1076 | | `IsSymmetricMPEWith`, `IsSymmetricMPE` |
| Prop 23.9, p. 1076 | `L >> M` ⇒ `θ^C_D = θ^C_N = 0` in any symmetric MPE | `proposition_23_9` (with `L > L̄`, `ΔV^E ≥ 0`; Correction 19) |
| (23.53), p. 1076 | `p_N = F[φ^E_N Mθ^E_N]`, `p_D = F[φ^E_D Mθ^E_D − η]` | `deFacto_eliteIndexN_self`, `deFacto_eliteIndexD_self` |
| (23.54)–(23.55), p. 1077 | interior FOCs | `institutionsPersist_mpe_foc` |
| Condition 23.3, p. 1077 | `min{φ^E_N f(0)ΔR, φ^E_D f(−η)ΔR} > 1` | hypotheses `hcondN`, `hcondD`; instances `institutionsPersist_exampleEconomy_condition`, `proposition_23_11_instance` |
| (derived) value differences | `ΔV^E = θ_D − θ_N + (p_N − p_D)(ΔR + βΔV^E)` | `deFacto_value_diff`, `institutionsPersist_deltaV` |
| Prop 23.10, p. 1077 | `φ_N = φ_D`: unique symmetric MPE, `p_D = p_N ∈ (0,1)` | corrected: `proposition_23_10` (characterisation), `proposition_23_10_unique` (among MPE with `ΔV^E ≥ 0`), `proposition_23_10_exists`, `proposition_23_10_instance`; sufficiency `institutionsPersist_mpe_of_foc`; printed false for `M > 1`: `proposition_23_10_printed_false` (`p_D ≠ p_N`), `proposition_23_10_printed_not_unique`, `proposition_23_10_corner_instance`, `institutionsPersist_corner_mpe` (Correction 20) |
| (23.56)–(23.57), pp. 1077–1078 | `f[φMθ_N] = f[φMθ_D − η]`; `θ_D = θ_N + η/(φM)` | `proposition_23_10` (1st conjunct; equality of `p`s) |
| p. 1078 (weak Pareto dominance) | citizens indifferent, elite better off starting in `N` | `institutionsPersist_pareto` |
| Prop 23.11, p. 1079 | `φ_N > φ_D`: regime switching, `p_D < p_N`, both in `(0,1)` | corrected: `proposition_23_11` (with `ΔV^E ≥ 0`), `proposition_23_11_instance`; printed false for `M > 1`: `proposition_23_11_printed_false` (`p_D = 5/9 > p_N = 2/7`), `proposition_23_11_corner_instance` (Correction 20) |
| Prop 23.12, (23.58)–(23.59), p. 1080 | absorbing democracy `p_D = 0` | `proposition_23_12` (extra global hypotheses; Correction 21), `proposition_23_12_instance` |
| p. 1080 remark | with (23.59) the `p_D = p_N` equilibrium may coexist | not formalised separately (follows from `proposition_23_10_exists` when its hypotheses also hold) |
| (23.60), p. 1080 | `ΔV^E = η/(φM)` | `proposition_23_10` (last conjunct), `proposition_23_10_exists` |
| (23.61), (23.62), p. 1081 | equilibrium equations for `θ*_N`, `θ*_D` | `equation_23_61`, `equation_23_62`, `institutionsPersist_IsEqmIndex` |
| Prop 23.13, p. 1081 | `θ*_N, θ*_D, p*` ↑ in `ΔR, β, η`, ↓ in `M`; `p*` ↑ in `φ` | `proposition_23_13_deltaR`, `proposition_23_13_beta`, `proposition_23_13_eta`, `proposition_23_13_M`, `proposition_23_13_phi`; key lemmas `institutionsPersist_branch_lt`, `institutionsPersist_index_lt` |
| p. 1081 | `∂p*/∂λ < 0`, `∂p*/∂δ < 0`; indirect `M` effect via `ΔR` | `institutionsPersist_p_anti_lambda`, `institutionsPersist_p_anti_delta`, `institutionsPersist_p_anti_M_total` |
| p. 1082 | with `φ_N > φ_D` the `η` comparative statics are ambiguous | not formalised: claim of ambiguity |
| (23.63), (23.66), p. 1083–1084 | probability of changing/keeping the regime `F[x ∓ ξ]` | inside `capturedDemocracy_payoff` (`σ = −ξ`, `σ = ξ`) |
| (23.64), (23.67), p. 1084 | elite value functions with durable institutions | `capturedDemocracy_payoff`, `capturedDemocracy_hasDerivAt` |
| (23.65), (23.68), p. 1084 | FOCs | `equation_23_65`, `equation_23_68` |
| Prop 23.14, (23.69), p. 1085 | `1 > p̂_N > p̂_D > 0`, `0 < p_N < p_D < 1` | `proposition_23_14` (with `ΔV^E > 0`; Correction 22), `capturedDemocracy_hat_vs_plain`, `proposition_23_14_needs_deltaV_pos` |
| §23.5 discussion, pp. 1086ff; §23.6 Taking stock; §23.7 References | narrative | not formalised: narrative |

## Exercises

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| Ex 23.1(1), p. 1090 | no expropriation: MPE taxes, output below first best, constant | partial: `exercise_23_1_1_tax`, `exercise_23_1_1_underinvest`, `exercise_23_1_1_strict`, `exercise_23_1_1_constant`, `entryBarrier_assets` |
| Ex 23.1(2), p. 1090 | expropriation: output can be higher, fluctuates | partial: `exercise_23_1_2_conserved` (total assets conserved); the MPE characterisation not formalised (long; f unspecified) |
| Ex 23.1(3)–(4), p. 1091 | endogenous power switches, `c*`, `c** > c*` | not formalised: fixed-point recursion with unspecified `f`, `G`; beyond the time available |
| Ex 23.1(5), p. 1091 | discussion | not formalised: discussion |
| Ex 23.2, p. 1091 | prove Prop 23.1 | `proposition_23_1`, `proposition_23_1_spe` |
| Ex 23.3(2), p. 1091 | inequality for `θ^e ≠ θ^m` | `exercise_23_3_2` |
| Ex 23.4, p. 1091 | prove Prop 23.3 | `proposition_23_3_1`, `proposition_23_3_2a`, `proposition_23_3_2b` |
| Ex 23.5, p. 1091 | `V^z` monotone, `V^H > V^L` | `exercise_23_5`, `exercise_23_5_current` |
| Ex 23.6(1), p. 1091 | `l_i` unbounded | `exercise_23_6_1` (max profit `l(π − w)`, unbounded if `w < π`) |
| Ex 23.6(2), p. 1091 | `l_i` arbitrarily small | not formalised: open-ended ("what problems") |
| Ex 23.6(3), p. 1091 | `l ∈ [L̲, L̄]` | partial: `exercise_23_6_3` (operating firms hire `L̄`, exit when `w > π`); full regeneralisation of §23.3 not done |
| Ex 23.7, p. 1091 | derive (23.8) | `exercise_23_7`, `exercise_23_7_converges` |
| Ex 23.8, p. 1091 | prove Prop 23.5 | `proposition_23_5` and the rows above |
| Ex 23.9, p. 1091 | prove Prop 23.6 | `proposition_23_6_1`, `proposition_23_6_2_above`, `proposition_23_6_2_below`, `proposition_23_6_2_corrected`, `proposition_23_6_2_printed_false` |
| Ex 23.10, p. 1092 | generalise Props 23.5–23.6 without Cond 23.1 | partial: `exercise_23_10_tax` (tax rule of the elite majority), `exercise_23_10_output` (taxing oligarchy produces less than democracy); full dynamic generalisation open-ended, not formalised |
| Ex 23.11(1) | prove Prop 23.7 | `proposition_23_7`, `proposition_23_7_iff` |
| Ex 23.11(2) | Cond 23.1 and (23.32) jointly satisfiable | `exercise_23_11_2` |
| Ex 23.11(3) | prove Prop 23.8 | `proposition_23_8_1`, `proposition_23_8_2`, `regimeDynamics_no_deviation` (partial, see Not done) |
| Ex 23.12(1), p. 1092 | `ψ > ψ̄`: all incumbents switch and raise barriers | `exercise_23_12_1`, `oligDemoc_psibar`, `oligDemoc_Enew`, `oligDemoc_Enew_pos`, `oligDemoc_VH_scale`, `oligDemoc_VL_scale` |
| Ex 23.12(2) | `ψ < ψ̄`: only old-low-skill incumbents switch; barriers rise | `exercise_23_12_2`, `exercise_23_12_2_instance` (`σ̂ = σ`, `m̂ = M`: `Ṽ^L/Ê < 1 < ψ̄`) |
| Ex 23.12(3) | democracy's response | `exercise_23_12_3` |
| Ex 23.12(4) | compare outputs; democracy "flexible" | formal part: `exercise_23_12_4` (democracy ahead iff `m̂ < μ̄(0)` iff Cond 23.2 with `m̂`; oligarchy's relative output falls); the "flexibility" narrative not formalised |
| Ex 23.13(1), p. 1092 | one period: unique equilibrium | corrected (G strictly increasing): `exercise_23_13_1`, `entryBarrier_IsEqm1`; printed: `exercise_23_13_1_printed_false`, `entryBarrier_flatG` |
| Ex 23.13(2), p. 1092 | two periods: multiple second-period wages, hence first-period ones | `exercise_23_13_2` (interval `[(cā−b)/2, cā/2]`), `exercise_23_13_2_initial`, `entryBarrier_E2`, `entryBarrier_IsEqm2`, `entryBarrier_E2_cases` |
| Ex 23.13(3), p. 1093 | deaths ε > 0: unique | `exercise_23_13_3` |
| Ex 23.13(4), p. 1093 | ε → 0 limit | `exercise_23_13_4` |
| Ex 23.14, p. 1093 | prove Prop 23.8 | as Ex 23.11(3) |
| Ex 23.15(1), p. 1093 | define MPE of the democratisation game | not formalised: definitional only; payoff primitives `democratisation_netIncome`, `democratisation_poorIncome`, `democratisation_richIncome` |
| Ex 23.15(2) | `μ^l < 1−θ`: no tax when rich rule, `τ = φ` when poor rule; no extension, no tax | `exercise_23_15_2_poor_tax`, `exercise_23_15_2_rich_tax`, `exercise_23_15_2` |
| Ex 23.15(3) | intermediate `μ^l`: concessions at `τ = φ`; why the upper bound | `exercise_23_15_3`, `exercise_23_15_3_bound_needed` |
| Ex 23.15(4), (7) | non-Markovian SPE constructions (β → 1) | not formalised: needs a repeated-game SPE construction with trigger strategies; out of scope of this pass |
| Ex 23.15(5), (8) | discussion | not formalised: discussion |
| Ex 23.15(6) | stochastic `μ`: MPE with franchise extension | `democratisation_concession_bellman`, `exercise_23_15_6`, `exercise_23_15_6_instance` (partial: the comparison of the three continuation values, not the full MPE) |
| Ex 23.16(1), (23.70), p. 1094 | `L ≥ L̄` ⇒ `θ^C = 0` | `institutionsPersist_Lbar`, `equation_23_70`, `exercise_23_16_1` (with `L > L̄`, `ΔV^E ≥ 0`), `institutionsPersist_citizen_value_diff_le` |
| Ex 23.16(2) | Prop 23.9 | `exercise_23_16_2` |
| Ex 23.17(1), (2) | non-symmetric MPE; SPE on the elite's Pareto frontier for high β | not formalised: hard (non-symmetric Markov strategies with heterogeneous continuation benefits; SPE characterisation for β → 1) |
| Ex 23.18 | Prop 23.12 | `exercise_23_18` |
| Ex 23.19 | Prop 23.13 | `exercise_23_19` (`p*` as a strictly increasing function of `φΔR + βη/M`) and `proposition_23_13_*` |
| Ex 23.20 | comparative statics in `ΔR, β, M` with `φ_N > φ_D` | `exercise_23_20_partial` (monotone in the continuation benefit `B`); the monotonicity of the fixed point `B` in `ΔR, β, M` is not formalised (numerically confirmed in an example, `scratch/ex2320.py`) |
