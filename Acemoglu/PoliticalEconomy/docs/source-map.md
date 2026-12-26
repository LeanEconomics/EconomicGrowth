# Source map: Acemoglu Chapter 22

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 22, "Institutions, Political Economy and Growth", MS pp. 931–1021. Pages are the manuscript's printed
pages ("MS p."). Lean names are relative to `Acemoglu.PoliticalEconomy`; names from other projects are qualified.
Departures from the book are in [corrections](corrections.md).

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| §22.1, pp. 932–938 | institutions and growth: narrative, evidence | not formalised: narrative/empirical |
| §22.2.1, p. 939, (22.1)–(22.3) | risk-neutral agents, CRS technology, max scale `L̄`, labour clearing | setting of `taxGrowth_Neoclassical`, `taxGrowth_invest`; per-worker units |
| (22.4), p. 940 | `k* = (f')⁻¹(β⁻¹ + δ − 1)` | `equation_22_4` (`k* = taxGrowth_khat … 0`) |
| (22.5)–(22.7), pp. 940–941 | full employment under (22.6); `w* = f(k*) − k*f'(k*)` | `taxGrowth_wage`, `taxGrowth_wage_pos`; (22.5)/(22.6) not separately stated (full employment assumed; labour market with a scale limit is `elite_IsLabourEqm`, `proposition_22_3_no_condition`) |
| (22.8), p. 942 | budget; transfers nonnegative | `elite_transfers`, `taxGrowth_not_pareto` |
| (22.9), p. 943 | lifetime payoff with linear utility regroups by date | `equation_22_9` |
| (22.10), p. 944 | Euler equation ⇔ `k = k̂(τ)`; it is the investment optimum | `equation_22_10`, `taxGrowth_khat_max` |
| (22.11), p. 945 | `k̂(τ) = (f')⁻¹((β⁻¹ + δ − 1)/(1 − τ))`, depends on current tax only | `taxGrowth_khat`, `equation_22_11`, `taxGrowth_fp_surj`, `taxGrowth_inv_facts` |
| (22.12), p. 945 | `k̂' = f'/((1 − τ)f'') < 0` | `equation_22_12`; `taxGrowth_khat_strictAnti`, `taxGrowth_khat_continuousAt`, `taxGrowth_inv_continuousAt` |
| (22.13), p. 945 | `ŵ(τ) = (1 − τ)(f(k̂) − k̂f'(k̂))` | `taxGrowth_wage` (used in `proposition_22_2`); Cobb–Douglas `taxGrowth_cd_wage` |
| Prop 22.1, p. 945 | unique economic equilibrium `k̂(τ(s))`, `ŵ(τ(s))` (needs `τ(s) < 1`) | `proposition_22_1` (`taxGrowth_IsEcoEqm`) |
| p. 944 "never 100% taxation" | `k̂(τ) → 0` as `τ → 1` | `taxGrowth_khat_tendsto` |
| (22.14)–(22.15), p. 947 | elite transfer `T^e = τf(k̂(τ))/θ^e`; per-period Laffer problem | `taxGrowth_revenue`, `elite_transfers`, `proposition_22_2_spe` |
| (22.16), p. 947 | FOC `f + τ/(1 − τ)·f'²/f'' = 0` at the maximiser | `equation_22_16` |
| Prop 22.2, p. 948 | unique MPE `τ̂ ∈ (0,1)` every date; `k̂(τ̂) < k*`, `ŵ(τ̂) < w*` | `proposition_22_2` (static), `proposition_22_2_spe` (SPE ⇔ maximiser after every history; unique SPE = constant `τ̂` under a unique maximiser), `exercise_22_1` (existence); Cobb–Douglas `proposition_22_2_cd` |
| pp. 948–949 | equilibrium not Pareto inefficient given linear taxes | `taxGrowth_not_pareto`, `taxGrowth_not_pareto_seq` |
| footnote 2, p. 949 | voluntary-donation SPE with finitely many entrepreneurs | not formalised: sketched remark, different game |
| (22.17), p. 950 | Cobb–Douglas `Y = K^α(AL)^{1−α}/α`, `f(k) = A^{1−α}k^α/α` | `equation_22_17`, `taxGrowth_cdF` |
| (22.18), p. 950 | `k(t+1) = (β(1 − τ))^{1/(1−α)}A` | `equation_22_18`, `equation_22_18_foc`, `taxGrowth_cdKhat`, `taxGrowth_cdF_khat`, `taxGrowth_cd_profit_le` |
| p. 950 | `τ̂ = 1 − α` | `equation_22_2_tauHat`, `taxGrowth_peak_laffer`, `taxGrowth_laffer_lt` |
| p. 950 | intuition (elasticity of capital demand) | not formalised: narrative |
| §22.3 setting, (22.19), p. 951 | group taxes, `φ`, `R^N` in the budget | `elite_payoffRE`, `elite_payoffFPM`, `elite_payoffCOM` |
| Condition 22.1, p. 952 | `(θ^e + θ^m)L̄ > 1` | hypothesis `hC` of `proposition_22_3`, `proposition_22_6` |
| (22.20), p. 952 | `k̂_i(τ) = (β(1 − τ))^{1/(1−α)}A_i` | `taxGrowth_cdKhat`, `elite_netRev_max` |
| net revenue, p. 952 | per-worker net revenue | corrected: `elite_netRev`, `elite_netRev_eq` (`(1 − α)k̂/(αβ)` at the production date), `elite_netRev_eq'`, `elite_netRev_strictAnti`, `elite_netRev_pos` |
| (22.21), p. 952 | labour demand correspondence | `equation_22_21` |
| Prop 22.3 / (22.22), p. 952 | wage `min` of net productivities; `0` without Cond 22.1 | corrected: `proposition_22_3`, `proposition_22_3_no_condition`, `elite_IsLabourEqm`; printed: `equation_22_22_printed_false` |
| Prop 22.4, p. 953 | `τ^m = min(1 − α, τ̄)`, `τ^e = T^m = T^w = 0`, unique MPE | `proposition_22_4` (static), `elite_selfTax_lt`, `elite_transfers`, `proposition_22_7_RE` (unique SPE = MPE) |
| p. 953 "strictly concave" | elite's program strictly concave | false for `α > 1/2`: `exercise_22_4_printed_false`; what is used: `taxGrowth_G_strictMonoOn` |
| Condition 22.2, p. 953 | `A^e > (1 − τ̄)^{1/(1−α)}A^m` (stray parenthesis) | `condition_22_2`, `condition_22_2_iff` |
| Prop 22.5, p. 953 | `φ = 0`: `τ^m = τ̄`, `τ^e = 0`, unique MPE | `proposition_22_5`, `elite_payoffFPM`, `elite_profit_eqm`, `proposition_22_7_FPM` |
| p. 954 discussion | why Cond 22.2 is needed | `exercise_22_5_3` |
| (22.24)–(22.26), pp. 954–955 | elite's problem with both motives | `elite_payoffCOM` (consistent timing; both labour-market regimes) |
| Prop 22.6, (22.27)–(22.29), p. 955 | `τ^COM = κ/(1 + κ)` unique MPE | corrected: `proposition_22_6` (`τ^e = 0` imposed, `τ̄ ≥ τ^COM`), `elite_tauCOM`, `elite_tauCOM_eq`, `equation_22_29`, `proposition_22_7_COM`; printed: `proposition_22_6_printed_false` (self-taxation), `proposition_22_6_printed_false_cap` (`τ̄ < τ^COM`) |
| pp. 955–956 | `(1 − α)/α < κ < ∞`, `1 − α < τ^COM < 1` | `elite_kappa_facts` |
| p. 956 | `τ^COM` ↓ in `φ`, ↑ in `θ^e`, ↓ in `α`; `R^N` irrelevant | `elite_tauCOM_statics`, `elite_frac_lt`, `elite_RN_irrelevant` |
| (22.30), p. 957 | `η = η(θ^mC^m)` increasing in middle-class income | `elite_eta_antitone` (so `η` decreasing in the tax) |
| p. 957 value / FOC | elite's objective and first-order condition | `elite_replacementJ`, `elite_replacement_foc`, `elite_laffer_deriv_zero` |
| p. 958 | `τ^PC > τ^RE` when `η' > 0`, `V^e(E) > V^e(M)` | `elite_replacement_ge`, `elite_replacement_gt` |
| p. 958 | gap `V^e(E) − V^e(M)` ↑ in `R^N` and `φ` | `exercise_22_7_statics` (with constant `η`) |
| p. 958 | intermediate security most distortionary (`η'` small near 0 or 1) | not formalised: heuristic remark, no statement |
| pp. 958–959 | Arrow replacement-effect analogy | not formalised: narrative |
| Prop 22.7, p. 959 | MPEs of Props 22.4–22.6 are the unique SPEs | `oligarchy_spe_iff`, `oligarchy_unique_spe`, `proposition_22_7_RE`, `proposition_22_7_FPM`, `proposition_22_7_COM` |
| p. 959 | Ex 22.10 claim (replacement model unique SPE); continuous switches break it | see Ex 22.10 row |
| Prop 22.8, p. 960 | holdup: unique MPE `τ^HP = τ̄` | `proposition_22_8`, `oligarchy_holdupR`, `oligarchy_holdupC`, `oligarchy_holdupR_abs`, `oligarchy_const_spe_iff` |
| p. 960–961 | holdup MPE Pareto inefficient | `proposition_22_9_improves` |
| (22.31)–(22.32), p. 961 | trigger profile payoff vs deviation, `⇔ β ≥ α` | `equation_22_31_22_32` |
| Prop 22.9, p. 961 | trigger SPE with `τ = 1 − α` for `β ≥ α` | corrected hypothesis: `proposition_22_9` (iff), `oligarchy_trigger`, `oligarchy_trigger_spe_iff`, `oligarchy_trigger_path`, `oligarchy_trigger_U_on`, `oligarchy_trigger_off` |
| p. 962 | MPE vs SPE "appropriateness" | not formalised: narrative |
| Prop 22.10, p. 962 | `φ = 0`: MPE = SPE = `τ̄`; elite would commit to `τ̄` too | MPE/SPE: `proposition_22_7_FPM`; commitment: `proposition_22_10` |
| (22.33), p. 963 | middle-class technology FOC | `elite_tech_value`, `equation_22_33` |
| p. 963 `dA^m/dτ^m` | response of technology to taxes | corrected: `elite_tech_dA`; printed: `elite_tech_dA_printed_false` |
| p. 963 | commitment optimum `τ^TA < τ^RE` | `proposition_22_11` |
| Prop 22.11, p. 964 | MPE = SPE = `1 − α`; commitment `τ^TA < τ^RE` | MPE/SPE: `proposition_22_7_RE` (with `τ̄ = 1`); commitment: `proposition_22_11` |
| p. 964 | implicit agreements need frequent investment | not formalised: narrative |
| §22.4 setup (pp. 964–965) | The elite's per-period payoff in the competition regime is `C − p(1−τ)^{1/(1−α)} + qτ(1−τ)^{α/(1−α)}`, with peak `κ/(1+κ)`, `κ` = (22.29) | `commitment_eliteCOM`, `commitment_eliteCOM_eq_Pi`, `commitment_kappa_eq_book`, `commitment_tauCOM`, `commitment_Pi_strictMonoOn`, `commitment_Pi_strictAntiOn`, `commitment_Pi_lt_peak`, `commitment_kappa_peak_zero`, `commitment_kappa_peak_gt`, `commitment_capped_max` |
| Prop 22.12 (p. 965) | With no holdup and no technology adoption the elite (weakly) prefer the cap `τ̄ = τ̄^H` | `proposition_22_12` (general), `proposition_22_12_competition` (Cobb–Douglas) |
| Prop 22.13 (p. 965) | With holdup the unique MPE tax is the cap; if `τ^COM < τ̄^H` the elite prefer the cap `τ^COM` | `proposition_22_13`, `commitment_holdup_unique_br` |
| Prop 22.14 (p. 966) | Technology adoption: MPE tax under a cap `c` is `min(c, τ^COM)`; if `τ^TA < τ^COM` the elite prefer the cap `τ^TA` | `proposition_22_14`, `commitment_tauCOM_indep_Am`, `commitment_technology_choice`; instance `proposition_22_14_instance` (`τ^TA = (1−α)/2 < 1−α`) |
| Prop 22.15 (p. 967) | Condition 22.1 fails, `φ > 0`: `w = 0` and the elite choose `g = 1` | `proposition_22_15`, `commitment_wage_zero` |
| Prop 22.16 (p. 968) | Factor price manipulation (`φ = 0`, Cond. 22.1, 22.2 at `A^m(0)`, `τ̄ < 1`): the elite choose `g = 0` | `proposition_22_16`, `commitment_eliteFPM` |
| Prop 22.17 (p. 968) | Political replacement, Cond. 22.1 fails, `φ = 0`: the elite prefer `g = 0` | `proposition_22_17` (needs `V^e(M) < V^e(E)`, correction 15), `commitment_VE`, `commitment_VE_rec`, `commitment_VE_gt_iff`, `commitment_VE_strictAnti` |
| (22.34) (p. 969) | Preferences `Σ β^t U(C_i(t))`, `U` strictly increasing, strictly concave | not formalised: specification (enters as the hypotheses of `proposition_22_18_policy`) |
| (22.35) (p. 970) | Euler equation `U'(C_t) = β(1−τ_{t+1}) f'(k_{t+1}) U'(C_{t+1})` | `equation_22_35` |
| (22.36)–(22.37) (p. 972) | Entrepreneur's recursive problem given `κ`, `P`; consumption `(1−τ)f(k) − k' − w` | `persistence_entrepreneurDP`, `persistence_cons`, `persistence_next` (definitions) |
| Prop 22.18 (p. 973) | `V` uniquely defined, continuous, differentiable in the interior; `k'` unique and continuous | `proposition_22_18` (existence, uniqueness, continuity, optimal `k'`), `proposition_22_18_policy` (concavity in own `k_i`, unique and continuous `k'(k_i,k,τ,τ')`), `proposition_22_18_instance`; differentiability not formalised (correction 17) |
| (22.38) (p. 974) | Elite's recursive problem `W(k,τ|κ)` | `persistence_eliteDP` (definition) |
| Prop 22.19 (p. 974) | `W` uniquely defined and continuous in `(k, τ)` | `proposition_22_19` |
| Elite FOC (p. 974) | `W₂ + W₁ κ₃ = 0` | `equation_22_38_foc` |
| Envelope conditions (p. 974) | `W₁ = τf'U' + βW₁κ₁`, `W₂ = fU' + βW₁κ₂` (printed with `W₂κ₁`) | `equation_22_38_envelope_k`, `equation_22_38_envelope_tau`; `equation_22_38_envelope_printed_false` (correction 11) |
| Combined condition (pp. 974–975) | `[f(k₁) + τ'f'(k₁)κ₃]U'(τ'f(k₁)) + βW₁(k₂,τ'')[κ₂ + κ₁κ₃] = 0` | `equation_22_38_euler` (corrected, correction 12) |
| (22.50) (p. 997) | Recursive value of entrepreneur `i` | `medianVoter_obj` (the part depending on `k_i(t+1)`); full recursion not formalised: definition, only its investment part matters |
| (22.51) (p. 997) | `β(1−τ) f'(k̂) = 1` | `exercise_22_32` |
| Prop 22.21 (p. 997) | Effective capital `k̂(τ)` independent of `A_i` | `proposition_22_21` |
| (22.52) (p. 997) | `k̂(τ) = (f')^{-1}(1/(β(1−τ)))` | `equation_22_52` (FOC sufficient under concavity), `medianVoter_Optimal` |
| (22.53) (p. 997) | `T = τ Ā f(k̂(τ))` | `equation_22_53` |
| (22.54) (p. 998) | `Ṽ_i(τ') = −A_i k̂ + β[(1−τ')A_i f(k̂) + τ'Ā f(k̂)] + Ṽ_i(p^{t+2})` | `medianVoter_Vt`, `medianVoter_g`, `equation_22_54` |
| Prop 22.22 (p. 998) | `Ṽ_i` satisfies single crossing (Def 22.3) | `proposition_22_22` (voters ordered by `−A_i`), `medianVoter_g_strictAnti`, `medianVoter_singleCrossing`, `medianVoter_cd_singleCrossing` |
| (22.55) (p. 998) | FOC with complementary slackness for the median's ideal tax | `medianVoter_foc` (interior case), `medianVoter_envelope` (`g' = −β f(k̂)`); corner case is part (2) of `proposition_22_23` |
| Prop 22.23 (p. 999) | `τ^m ∈ [0,1)`; `τ^m = 0` iff `A^m ≥ Ā`; `τ^m > 0` if `A^m < Ā`; `τ^m` strictly decreasing in `A^m`; `τ^m` (median voter's ideal) is the unique MPE outcome | `proposition_22_23` (all four parts, under `medianVoter_Regular`), `medianVoter_kh_one`, `medianVoter_kh_ne`, `medianVoter_Vt_continuousOn`; non-vacuity `medianVoter_cd_regular`; median voter decides (Thms 22.5–22.6 via Prop 22.22: unique Condorcet winner and unique Downsian platform, finite odd electorate, unique ideal taxes): `proposition_22_23_medianVoter`; Cobb–Douglas, unconditional: `proposition_22_23_medianVoter_cd`, `medianVoterLink_cd_unique`, `medianVoterLink_cd_tax` (closed-form `τ_i`) |
| (22.56)–(22.57) (p. 1002) | Technology `(1/α)K^α(AL)^{1−α}`, revenue `τY` | `stateCapacity_output_eq`, `stateCapacity_revenue` |
| (22.58) (p. 1002) | `A = [αφG/(1−α)]^{1/φ}` | `equation_22_58`, `stateCapacity_G` |
| (22.59) (p. 1003) | First-best `A^fb`, `k^fb`, `Y^fb` | `equation_22_59`, `equation_22_59_k`, `equation_22_59_Y`, `stateCapacity_netReturn` |
| (22.60) (p. 1003) | MPE tax `τ = τ̄` | `equation_22_60` |
| (22.61) (p. 1003) | `k_i = (β(1−τ̄))^{1/(1−α)} A` | `equation_22_61` |
| (22.62) (p. 1004) | `T(A) = (β(1−τ̄))^{α/(1−α)} τ̄ A/α` | `equation_22_62` |
| (22.63) (p. 1004) | Elite's Bellman equation | `equation_22_63`, `stateCapacity_bellman_unique` (unique solution) |
| (22.64)–(22.65) (p. 1004) | FOC and envelope | `equation_22_64_65` |
| (22.66) (p. 1004) | `A[τ̄]` | `equation_22_66`, `stateCapacity_Abar` |
| (22.67) (p. 1004) | Closed-form `V^e` | `equation_22_67`, `stateCapacity_Ve` |
| Prop 22.24 (p. 1005) | Unique MPE: `τ = τ̄`, `A = A[τ̄]`, `k` by (22.61) | `proposition_22_24` |
| (22.68) (p. 1005) | `Y[τ̄] = (1/α)(β(1−τ̄))^{α/(1−α)} A[τ̄]` | `equation_22_68`, `stateCapacity_Y`, `stateCapacity_Y_eq` |
| (22.69) (p. 1005) | `τ̄* = (1−α)/(1−α+αφ)` maximises output | `equation_22_69` |
| Prop 22.25 (p. 1006) | `0 < τ̄^c < τ̄* < τ̄^e < 1`, `τ̄^c < τ̄^wm < τ̄^e` | `proposition_22_25` (with `τ̄^e = 1−α`, `τ̄^c = (1−α)/φ`, existence of `τ̄^wm`), `stateCapacity_elite_eq`, `stateCapacity_citizen_eq` |
| §22.8.2 text (pp. 1005–1007) | Theory of the firm analogy, taxation vs expropriation, consensually strong state | not formalised: narrative / cited |
| §22.9 (pp. 1007–1013) | Taking stock | not formalised: narrative |
| §22.10 (pp. 1013–1014) | References and literature | not formalised: narrative |
| §22.6.1, p. 977 | utility `U(p; αᵢ)` gives a complete, transitive, reflexive ordering | `socialChoice_rational_of_represents` |
| §22.6.1, p. 977 (and Ex 22.19) | orderings ⇔ utility representation | `exercise_22_19`, `exercise_22_19_finite`, `exercise_22_19_printed_false` |
| §22.6.2, p. 978 | social ordering `φ : 𝓡^H → 𝓘`; weakly Paretian; decisive / dictatorial sets; dictator; IIA | `arrow_IsSocialOrdering`, `arrow_Transitive`, `arrow_WeaklyParetian`, `arrow_DecisiveBetween`, `arrow_DictatorialBetween`, `arrow_IsDictatorialSet`, `arrow_Dictatorial`, `arrow_IIA`; bridges `arrow_isSWF_iff`, `arrow_weaklyParetian_iff`, `arrow_IIA_iff`, `arrow_isDictatorialSet_singleton_iff`, `arrow_dictatorial_iff` |
| §22.6.2, p. 978 | the dictatorial ordering is an example | `theorem_22_1_nonvacuous` |
| Theorem 22.1, p. 979 | Arrow: transitive, weakly Paretian, IIA ⇒ dictatorial (needs H finite, ≥ 3 policies) | `theorem_22_1`; `theorem_22_1_printed_false` (2 policies); `theorem_22_1_infinite_society` (H infinite) |
| Thm 22.1 proof, Step 1, p. 979 | strongly decisive between one pair ⇒ strongly decisive between all pairs and completely decisive | `arrow_StronglyDecisiveBetween`, `arrow_stronglyDecisive_iff`, `theorem_22_1_step_1`; `theorem_22_1_step_1_printed_false` |
| Thm 22.1 proof, Step 2, pp. 979–980 | the minimal strongly decisive set is a singleton | `theorem_22_1_step_2` |
| §22.6.2, p. 980 discussion | consequences of Arrow (narrative) | not formalised: discussion |
| Example 22.1, p. 981 | Condorcet paradox: b beats a, c beats b, a beats c; no Condorcet winner | `socialChoice_condorcetU`, `example_22_1` |
| A1–A3, pp. 981–982 | direct democracy, sincere voting, open agenda | `socialChoice_support`, `socialChoice_Beats` (pairwise sincere majority) |
| Definition 22.1, p. 982 | Condorcet winner | `definition_22_1` |
| Definition 22.2, p. 982 | single-peaked preferences | `socialChoice_SinglePeaked` (+ `.bliss`, `.isPeak` bridge to MWG `IsPeak`, `.middle`) |
| §22.6.4, p. 982 | single-peakedness ⇔ strict quasi-concavity; strict concavity sufficient, not necessary | `definition_22_2_iff_quasiconcave`, `definition_22_2_of_strictConcave`, `definition_22_2_not_concave` |
| §22.6.4, p. 983 | the Condorcet profile is not single peaked (any ordering) | `exercise_22_21` |
| Theorem 22.2, p. 983 | MVT (H odd): median bliss point is the (unique) Condorcet winner and the unique stable point of open agenda voting | `theorem_22_2`, `theorem_22_2_nonvacuous`; proof coalition: `theorem_22_2_proof_printed_false` |
| A2′, p. 984 | strategic voting, majoritarian rule `V^M` | `socialChoice_majorityRule` (+ `_cases`, `_mono`) |
| Theorem 22.3, p. 984 | sincere voting weakly dominant; median wins | `theorem_22_3_dominant` (any H), `theorem_22_3` |
| Example 22.2, p. 985 | single peaked; b Condorcet winner; sincere two-stage voting gives b; voter 3's deviation gives c | `socialChoice_example222U`, `socialChoice_twoStageOutcome`, `example_22_2` |
| Example 22.3, p. 985 | strategic first-round vote of agent 2; agenda setting by agents 1 and 3 | `socialChoice_agendaOutcome`, `socialChoice_sincereAgendaOutcome`, `example_22_3` |
| (22.39), p. 986 | parties maximise `P Q`, `(1 − P) Q` | `downs_IsNash` |
| (22.40), A4, p. 986 | median wins against everything; ties ½ | `downs_MedianWins`, `downs_winProb`, `equation_22_40` |
| Theorem 22.4, pp. 986–987 | Downsian convergence (H odd) | `downs_nash_iff`, `theorem_22_4`; `theorem_22_4_printed_false` |
| p. 987 | three or more parties: see Ex 22.26 | (Ex 22.26 rows) |
| p. 987 | with cycling there is no pure-strategy equilibrium | `downs_no_nash_of_cycle`, `downs_condorcet_no_nash` |
| Definition 22.3, p. 988 | single crossing | `definition_22_3` |
| Example 22.4, p. 988 | single crossing but not single peaked | `downs_ex224U`, `example_22_4`; `downs_ex224Uprinted`, `example_22_4_printed_false` |
| Theorem 22.5, p. 988 | extended MVT under single crossing (needs H odd) | `theorem_22_5` (helpers `downs_beats_of_coalition`, `socialChoice_beats_congr`); `theorem_22_5_printed_false` |
| Theorem 22.6, p. 989 | extended Downsian convergence | `theorem_22_6` |
| §22.6.6, p. 989 | MVT fails with multidimensional policies (Ex 22.29) | (Ex 22.29 rows) |
| (22.41)–(22.42), p. 990 | individual preferences `U^g(p) + σ̃` | not formalised as separate objects (model set-up; used through (22.43)) |
| (22.43), p. 990 | expected vote for A is `H^g(U^g(pA) − U^g(pB))` | `probVoting_vote`, `equation_22_43` |
| (22.44), p. 991 | A's expected vote share | `probVoting_voteShareA` |
| FOC of party A, p. 991 | derivative of A's vote share | `probVoting_hasFDerivAt_voteShareA` |
| p. 991 | strictly concave problems ⇒ symmetric equilibrium exists (Ex 22.30) | `exercise_22_30_2` |
| (22.45), p. 991 | symmetric FOC `∑ λ h(0) DU = 0` | `equation_22_45` |
| (22.46), p. 991 | weighted welfare; (22.45) is its FOC | `probVoting_welfare`, `equation_22_46_foc` |
| Theorem 22.7, p. 991 | probabilistic voting theorem (corrected: needs concavity) | `probVoting_IsSymmetricEqm`, `theorem_22_7`, `probVoting_concave_max`; `theorem_22_7_printed_false` (with the CDF `probVoting_H0`: `_hasDerivAt`, `_strictMono`, `_atTop`, `_atBot`) |
| (22.47), p. 992 | politician's objective | `probVoting_lobbyV`, `probVoting_lobbyV_update` |
| Proposition 22.20, pp. 993–994 | lobbying equilibrium conditions (1)–(4) | `probVoting_IsLobbyingSPNE`, `proposition_22_20` (sufficiency), `proposition_22_20_necessary` ((2), (3)), `proposition_22_20_nonvacuous` |
| (22.48), p. 993 | condition (3) | hypothesis `h3` of `proposition_22_20`, conclusion of `proposition_22_20_necessary` |
| (22.49) and FOCs, pp. 994–995 | `∂γ̂/∂p = ∂U/∂p` | `equation_22_49` |
| p. 995 | equilibrium maximises weighted welfare, weights `1 + a`, `a` | `equation_22_49_critical` (critical point), `equation_22_49_truthful` (argmax for truthful schedules), `equation_22_49_weights` |
| Footnote 4, p. 994 | non-differentiable schedules fragile | not formalised: discussion |

## Exercises

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| Ex 22.1, p. 1014 | `τ̂ ∈ (0, 1)` | `exercise_22_1` (existence of a global maximiser on `[0,1)`, every maximiser interior; `R(0)=0`, `R>0` on `(0,1)`, `R→0` at 1) |
| Ex 22.2, p. 1014 | Romer externality: MPE; taxes reduce growth | partial: `exercise_22_2_return` (reuse `equation_11_38`), `exercise_22_2_linear` (with linear utility the problem is degenerate), `exercise_22_2_growth` (CRRA Euler growth factor strictly decreasing in `τ`); MPE tax with a growing state not formalised |
| Ex 22.3, p. 1014 | middle class may tax themselves; also with rebates to all | `exercise_22_3`, `exercise_22_3_everybody`, `taxGrowth_mcValue`, `taxGrowth_mcValue_eq` (Cobb–Douglas: optimal self-tax `1 − α` for any rebate share); "intuition" not formalised |
| Ex 22.4, p. 1014 | prove Prop 22.4; program concave | `proposition_22_4`; concavity claim false: `exercise_22_4_printed_false` |
| Ex 22.5(1), p. 1014 | prove Prop 22.5 | `proposition_22_5` |
| Ex 22.5(2)–(3) | why Cond 22.2 is needed; what happens without it | `exercise_22_5_3` (every tax pair optimal, elite earn zero) |
| Ex 22.6, p. 1014 | prove Prop 22.6 | corrected `proposition_22_6`; printed false: `proposition_22_6_printed_false`, `proposition_22_6_printed_false_cap` |
| Ex 22.7, p. 1014 | middle-class MPE; `V^e(M) < V^e(E)` | `exercise_22_7_mpe`, `elite_VE`, `exercise_22_7_gap`, `exercise_22_7_statics` (constant replacement probability) |
| Ex 22.8, p. 1014 | `η' < 0`: tax `< 1 − α`; no blocking | `exercise_22_8_le`, `exercise_22_8_lt`, `exercise_22_8_noBlock`; "institutional structures" question not formalised (narrative) |
| Ex 22.9, p. 1014 | prove Prop 22.7 | `oligarchy_spe_iff`, `oligarchy_unique_spe`, `proposition_22_7_RE/FPM/COM` |
| Ex 22.10, p. 1014 | replacement model: unique MPE is unique SPE | not formalised: needs a game with a state-dependent (policy-dependent) discount factor `β(1 − η(τ))`, outside Miao's constant-discount `CGRepeated`; argument is the same as `oligarchy_spe_iff` |
| Ex 22.11(1), p. 1014 | prove Prop 22.9 | `proposition_22_9` (iff `β ≥ α`) |
| Ex 22.11(2), p. 1015 | `τ̄ < 1`; best stationary SPE | `exercise_22_11_worst` (MPE value is the worst SPE value), `exercise_22_11_stationary` (constant path `τ₀` supported iff `(1−β)τ̄(1−τ₀)^γ + βτ̄(1−τ̄)^γ ≤ τ₀(1−τ₀)^γ`), `exercise_22_11_best` (no SPE beats revenue at `1 − α`) |
| Ex 22.12 (p. 1015) | Prove Prop 22.13 | `exercise_22_12` |
| Ex 22.13 (p. 1015) | Prove Prop 22.14 | `exercise_22_13` |
| Ex 22.14 (p. 1015) | Prove Prop 22.16 | `exercise_22_14` |
| Ex 22.15(1) (p. 1015) | Prove Prop 22.17 | `exercise_22_15_1` |
| Ex 22.15(2) (p. 1015) | With `φ ≠ 0`, an example where the elite still prefer `g = 0` | `exercise_22_15_2` |
| Ex 22.15(3) (p. 1015) | With lump-sum taxes, an example where the elite still prefer `g = 0` | `exercise_22_15_3` (lump-sum taxes capped at half of middle-class income) |
| Ex 22.15(4) (p. 1015) | Explain inefficient instruments | not formalised: discussion |
| Ex 22.16 (p. 1015) | Prove Prop 22.18 | `exercise_22_16`, `proposition_22_18_policy` |
| Ex 22.17 (p. 1015) | Prove Prop 22.19 | `exercise_22_17` |
| Ex 22.18 (p. 1015) | Log utility, `Y = AK^α`: characterise the MPE | `exercise_22_18_producers` (saving rate `αβ` for any taxes), `exercise_22_18` (elite value `a + (α/(1−αβ)) ln K`, unique tax `1 − αβ`), `persistence_K`, `persistence_Vlog` |
| Ex 22.19, p. 1015 | utility representation | `exercise_22_19` (countable), `exercise_22_19_finite`, `exercise_22_19_printed_false`; continuity version not formalised (see below) |
| Ex 22.20(1), pp. 1015–1016 | illustrate Arrow with 2 individuals, 3 choices, agent 1 fixed | `arrow_Ranking3`, `arrow_IsLinear3`, `arrow_Paretian3`, `arrow_IIA3`, `exercise_22_20_1` (four rules), `exercise_22_20_1_printed_false`, `exercise_22_20_1_nonvacuous` |
| Ex 22.20(2), p. 1016 | weighted scoring rule violates IIA (only) | `arrow_scoreTotal`, `exercise_22_20_2` |
| Ex 22.20(3), p. 1016 | each agent can gain by misreporting | `exercise_22_20_3` |
| Ex 22.20(4), p. 1016 | cyclic majority; relation to Thm 22.1 | `socialChoice_ex2220U`, `exercise_22_20_4`, `exercise_22_20_4_arrow` |
| Ex 22.20(5), p. 1016 | with `b ≻₂ a ≻₂ c`: transitive, single peaked | `socialChoice_ex2220U5`, `exercise_22_20_5` |
| Ex 22.20(6), p. 1016 | why single-peakedness ensures transitivity | `exercise_22_20_6` (MWG Prop 21.D.2); intuition not formalised |
| Ex 22.21, p. 1016 | no ordering makes the Condorcet profile single peaked | `socialChoice_not_all_singlePeaked`, `exercise_22_21` |
| Ex 22.22(1), p. 1016 | SPNE of the two-stage agenda of Ex 22.2 | `socialChoice_IsTwoStageSPNE`, `socialChoice_IsSophisticated222`, `socialChoice_spne222`, `exercise_22_22_1`, `exercise_22_22_1_all_outcomes` |
| Ex 22.22(2), pp. 1016–1017 | M-stage amendment agenda implements the median | `socialChoice_agendaOutcome_condorcet`, `exercise_22_22_2`; `exercise_22_22_2_printed_false` |
| Ex 22.23, p. 1017 | MVT with H even | `exercise_22_23`, `exercise_22_23_no_strict_winner` |
| Ex 22.24, p. 1017 | = Ex 22.22(1) | `exercise_22_24` |
| Ex 22.25, p. 1017 | Downs without A4 | `exercise_22_25`, `exercise_22_25_unique`, `exercise_22_25_not_unique` |
| Ex 22.26(1), p. 1017 | two parties on [0,1]: unique equilibrium ½ (prob. and vote share) | `downs_share2` (+ `_eq_volume`, `_add`, `_copy`, `_improve`, `_half`), `downs_win2`, `exercise_22_26_1_share`, `exercise_22_26_1_prob` |
| Ex 22.26(2), p. 1017 | three parties, probability of winning: pure equilibria | partial: `downs_share3`, `downs_win3`, `downs_winAt3`, `downs_IsNash3`, `exercise_22_26_2_no_convergence`, `exercise_22_26_2_example`; full characterisation not formalised |
| Ex 22.26(3), p. 1017 | three parties, vote shares: no pure equilibrium | `exercise_22_26_3` (helpers `downs_share3_moveRight/Left`) |
| Ex 22.26(4), p. 1017 | mixed equilibrium | not formalised: hard (continuum mixed strategies) |
| Ex 22.27, p. 1017 | prove Theorem 22.6 | `exercise_22_27` |
| Ex 22.28, pp. 1017–1018 | intermediate preferences ⇒ median bliss point is Condorcet winner (needs H odd) | `exercise_22_28`; `exercise_22_28_printed_false` |
| Ex 22.29(1), p. 1018 | divide the dollar: neither single crossing nor intermediate | `downs_Simplex`, `downs_share`, `downs_dollarBliss`, `exercise_22_29_1_singleCrossing`, `exercise_22_29_1_intermediate` |
| Ex 22.29(2), p. 1018 | no Condorcet winner | `exercise_22_29_2` |
| Ex 22.30(1), p. 1018 | second-order necessary condition (Hessian) | `probVoting_second_deriv_nonpos`, `probVoting_localMax_line`, `exercise_22_30_1` |
| Ex 22.30(2), p. 1018 | sufficient condition | `exercise_22_30_2` |
| Ex 22.30(3), p. 1018 | only uniform `H^g` | `exercise_22_30_3`, `exercise_22_30_3_no_cdf`, `exercise_22_30_3_uniform` |
| Ex 22.31(1) (p. 1018) | Ideal tax, single-peakedness, equilibrium tax | `exercise_22_31_concave`, `exercise_22_31_zero`, `exercise_22_31_pos`, `exercise_22_31_mono`; the comparative statics in `k` and `λ` not formalised (they need the CD factor-price block and the median of `h`) |
| Ex 22.31(2)–(3) (p. 1019) | Two tax instruments, existence of voting equilibria, sequential voting | not formalised: discursive (multidimensional voting) |
| Ex 22.32 (p. 1019) | Derive (22.51) | `exercise_22_32` |
| Ex 22.33(1) (p. 1019) | `Ṽ_i` not necessarily quasi-concave | `exercise_22_33_1` (`f(k) = k^{1/12} + (3/2)k^{11/12}`), `medianVoter_fEx_unique`, `medianVoter_fEx_value` |
| Ex 22.33(2) (p. 1019) | `Ṽ_i` satisfies single crossing | `exercise_22_33_2` |
| Ex 22.34(1) (p. 1019) | Mean-preserving change widening the mean–median gap that is not an MPS | `exercise_22_34_1`, `redistribution_IsMPS` |
| Ex 22.34(2) (p. 1019) | MPS that narrows the gap | `exercise_22_34_2` |
| Ex 22.35(1) (p. 1020) | Alesina–Rodrik: constant positive growth for large `A`, independent of distribution | `exercise_22_35_1`, `redistribution_factorPrices` |
| Ex 22.35(2) (p. 1020) | `K_i(t) = θ_i K̄(t)` | `exercise_22_35_2` |
| Ex 22.35(3) (p. 1020) | Most preferred constant tax as a function of `θ_i` | `exercise_22_35_3` (lifetime utility; the preferred tax maximises `redistribution_J`) |
| Ex 22.35(4) (p. 1020) | Single-peaked; median decides; lower median share → higher tax, lower growth | `exercise_22_35_4` (strict concavity, monotone comparative statics, tax ≥ growth-maximising tax, growth non-increasing beyond it); median decides (Thms 22.2/22.4: single-peaked, unique positive ideal taxes, the median-`θ` voter's ideal is the unique Condorcet winner and unique Downsian platform): `exercise_22_35_4_medianVoter`, `medianVoterLink_singlePeaked_of_strictConcave`, `medianVoterLink_J_exists_max` |
| Ex 22.35(5) (p. 1020) | Not an MPE; describe the MPE set-up | not formalised: discussion |
| Ex 22.36(1) (p. 1021) | Prove Prop 22.24 | `exercise_22_36_1`, `proposition_22_24` |
| Ex 22.36(2) (p. 1021) | Derive (22.69) | `exercise_22_36_2` |
| Ex 22.36(3) (p. 1021) | Prop 22.25 | `exercise_22_36_3`, `proposition_22_25` |
