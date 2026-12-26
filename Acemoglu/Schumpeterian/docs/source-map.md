# Source map: Acemoglu Chapter 14

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 14, "Models of Schumpeterian Growth", MS pp. 505–563. Pages are
the manuscript's printed pages ("MS p."). Lean names are relative to `Acemoglu.Schumpeterian`;
names from other projects are qualified (AKMM = DynamicProgramming `AKMM/*`, MWG =
LeanMicroeconomics `MWGMarketPower`). Departures from the book are in
[corrections](corrections.md).

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| (14.1), (14.8), (14.10), pp. 506–510 | resource constraint `C+X+Z=Y` ⇔ `C+Z=κQ` | `qualityLadder_resource_iff`, `qualityLadder_kappa`, `qualityLadder_profit_lt_kappa` |
| (14.2), p. 506 | quality ladder `q = λ^n q(0)` | `equation_14_2` |
| (14.3), p. 507 | Dixit–Stiglitz form of output | `equation_14_3` |
| (14.4), p. 508 | machine demand `x = (q/p)^{1/β}L` | `equation_14_4`, `qualityLadder_final_good_deriv` |
| (14.5), p. 509 | drastic-innovation condition | `exercise_14_7` (derivation) |
| (14.6)–(14.7), π = βqL, p. 509 | monopoly price `q`, quantity `L`, profit `βqL` | `equation_14_6_7`, `qualityLadder_xmon`, `qualityLadder_pibar` |
| (14.8)–(14.9), p. 509 | `Y = QL/(1−β)` | `equation_14_8` |
| (14.10), p. 510 | `X = (1−β)QL` | `equation_14_10` |
| (14.11), p. 510 | `w = βQ/(1−β)` | `equation_14_11` |
| (14.12), p. 510 | HJB with replacement, time-varying `r`, `z` (integrating factor); converse with no bubble; survival/hazard discount | `qualityLadder_pv`, `equation_14_12`, `equation_14_12_book`, `qualityLadder_pv_of_hjb`, `qualityLadder_value_nonneg`, `qualityLadder_survival`, `qualityLadder_hazard_discount`, `qualityLadder_pv_eq`, `qualityLadder_value_formula` |
| (14.13), p. 510 | free entry; research FOC | `qualityLadder_free_entry_foc`, `QualityLadderEquilibrium.free_entry/.slack` |
| "Q nonstochastic", p. 511 | exact LLN over continuum: Prop with proved instance; countable-lines strong law; continuum version deferred | `qualityLadder_ExactLLN`, `qualityLadder_exactLLN_deterministic`, `qualityLadder_lines_strong_law` |
| (14.14)–(14.15), p. 511 | Euler, TVC; equilibrium definition | `QualityLadderEquilibrium` |
| §14.1.3, pp. 511–512 | free entry binds at every date when `ρ < ληβL`; slack ⇒ no research and `r = ρ` | `qualityLadder_free_entry_binds`, `qualityLadder_rate_no_entry` |
| (14.16), p. 512 | `V = q/(λη)` | `equation_14_16` |
| p. 512 | common replacement rate across lines | `qualityLadder_common_rate`, `qualityLadder_rate_of_entry` |
| (14.17), p. 512 | `V = βqL/(r*+z*)` | `equation_14_17` (AKMM `quality_value`) |
| (14.18), p. 512 | `r* + z* = ληβL` | `equation_14_18` |
| (14.19), p. 512 | `r* = θg* + ρ` | `equation_14_19` |
| (14.20), p. 512 | `Q̇ = (λ−1)zQ`, `g* = (λ−1)z*` (expected quality under Poisson arrivals) | `equation_14_20`, `qualityLadder_expected_quality` |
| (14.21), p. 513 | `g* = (ληβL−ρ)/(θ+(λ−1)⁻¹)` | `equation_14_21`, `qualityLadder_g`, `qualityLadder_bgp_identities` |
| (14.22), p. 513 | sufficient, not necessary (see Correction 3) | `equation_14_22_sufficient`, `equation_14_22_not_necessary`, `qualityLadder_tvc_iff` |
| Prop 14.1, p. 513 | unique BGP, growth `g*`, innovation rate `g*/(λ−1)` | `proposition_14_1`, `qualityLadder_bgp_equilibrium`, `qualityLadder_g_pos`, `qualityLadder_c_pos` |
| Prop 14.2, p. 513 | no transitional dynamics | `proposition_14_2`, `qualityLadder_path_of_entry`, `qualityLadder_Q_formula` |
| §14.1.4 static, p. 514 | `x^S = (1−β)^{−1/β}L` | `equation_14_23_static`, `qualityLadder_a`, `qualityLadder_a_eq`, `qualityLadder_a_gt_one` |
| (14.23), p. 514 | `Ỹ^S = (1−β)^{−1/β}βQL` | `equation_14_23`, `qualityLadder_a_mul` |
| (14.24), p. 515 | `g^S` and optimality of the planner path | `equation_14_24` (AKMM `eq_13_A_28`), `exercise_14_6`, `qualityLadder_gS` |
| p. 515, `λ → ∞` | `g^S/g* → (1−β)^{−1/β}` | `qualityLadder_ratio_tendsto` |
| p. 515, numerical example | wrong as printed (Correction 1) | `proposition_14_3_example_printed_false` |
| Prop 14.3, p. 515 | corrected: `g* < g^S` under (14.5); printed "may be higher" false (Correction 2) | `proposition_14_3`, `proposition_14_3_suboptimal`, `proposition_14_3_printed_false`, `qualityLadder_drastic_gap`, `qualityLadder_lambda_min_gt` |
| p. 515, scale effect | narrative | not formalised: remark (see Ex 14.10 for the scale-free variant) |
| §14.1.5, p. 516 | free entry with R&D tax, `V(q) = (1+τ)q/(λη)` ↑ τ | `qualityLadder_tax_free_entry`, `qualityLadder_tax_value_mono` |
| §14.1.5, p. 516 | `r*(τ)+z*(τ)` falls | `qualityLadder_tax_discount` |
| §14.1.5, p. 516 | `g*(τ)` formula, strictly decreasing | `qualityLadder_tax_growth`, `qualityLadder_tax_growth_anti`, `qualityLadder_g_tax`, `qualityLadder_g_tax_zero` |
| §14.1.5, pp. 516–517 | political economy (incumbents favour τ) | formal part = `qualityLadder_tax_value_mono`; rest narrative, not formalised |
| §14.2.1, p. 517 | `r* = ρ` (risk neutrality) | used as `r = ρ` throughout (`aghionHowitt_value`, `proposition_14_4`) |
| (14.25), p. 517 | `Y = (1−β)⁻¹x^{1−β}(qL_E)^β` | `aghionHowitt_demand` (marginal product in `x`), `aghionHowitt_output_wage` |
| p. 517 | `L_E + L_R ≤ L` | built into `proposition_14_4` (`L_R ∈ (0, L)`, production labour `L − L_R`) |
| p. 518 | demand `x = p^{−1/β}qL_E` | `aghionHowitt_demand` |
| p. 518 | monopoly price `1`, `x = qL_E`, `π = βqL_E` | `aghionHowitt_monopoly` (AKMM `eq_13_33`) |
| p. 518 | `Y = qL_E/(1−β)`, `w(q) = βq/(1−β)` | `aghionHowitt_output_wage` |
| p. 518, footnote 3 | monopolist ignores its effect on wages | not formalised: modelling remark |
| p. 518 | `V(q) = βq(L − L_R*)/(ρ + z*)` | `aghionHowitt_value` (AKMM `quality_value`) |
| p. 519 | free entry `w(q) = ηV(λq)`, `z* = ηL_R*`, combined equation | `equation_14_26` (first conjunct) |
| (14.26), p. 519 | `L_R* = (λ(1−β)ηL − ρ)/(η + λ(1−β)η)`, positive iff `λ(1−β)ηL > ρ` | `aghionHowitt_LRstar`, `equation_14_26`, `aghionHowitt_LRstar_pos_iff`, `aghionHowitt_LRstar_lt` |
| p. 519 | constant output for spells of mean length `1/(ηL_R*)` | `exercise_14_15` |
| Prop 14.4 incl. (14.27), p. 519 | unique steady state iff (14.27); average growth `ηL_R* ln λ`; uneven growth | corrected: `proposition_14_4` (with `aghionHowitt_tvc_iff`); `aghionHowitt_expected_log_output`, `exercise_14_16`; necessity `equation_14_27_of_tvc`; counterexample `proposition_14_4_printed_false` (Correction 7) |
| §14.2.2, p. 520 | innovation rate `η(L_R)L_R`, `η` decreasing; free entry `η(L_R(q))V(λq) = w(q)` | hypotheses of `equation_14_30`, `exercise_14_19` |
| (14.28), p. 521 | values of odd/even machines | corrected `equation_14_28`; `equation_14_28_printed_false` (Correction 8) |
| (14.29), p. 521 | two free-entry conditions | `equation_14_30` (left side), `exercise_14_19` |
| (14.30), p. 521 | two equilibrium conditions | corrected `equation_14_30`, `exercise_14_19`; `equation_14_30_printed_false` (Correction 8) |
| p. 521 | solutions `L¹_R ≠ L²_R` exist (two-cycle) | `exercise_14_20_1` |
| §14.2.3, p. 521 | labour-market implications, firm-specific skills | not formalised: narrative |
| §14.3 intro, p. 522 | evidence on incumbents vs entrants | not formalised: empirical narrative |
| (14.31), p. 522 | resource constraint `C + X + Z ≤ Y` | not formalised separately: a definition (accounting identity enters `incumbentEntrant_household_bgp` as the budget hypothesis) |
| (14.32), p. 522 | `Y = (1−β)⁻¹(∫qᵝx^{1−β})Lᵝ` | `incumbentEntrant_monopoly` (inverse demand), `incumbentEntrant_line_output`, `equation_14_41_42` |
| p. 523 | quality ladder `q = λⁿq(s)`; incumbent rate `φz`; entrant rate `η(ẑ)/q` per unit | model setting of `equation_14_47`–`equation_14_49`, `exercise_14_22`; Poisson form in `incumbentEntrant_expected_quality` |
| (14.33), p. 524 | Inada conditions on `η`, `zη(z)` increasing | `incumbentEntrant_Inada`; instance `incumbentEntrant_Inada_rpow` (`η = Bz^{−α}`) |
| (14.34)–(14.35), p. 524 | `X = ∫ψx`, `Z = ∫(z + ẑ)q` | not formalised separately: definitions (X in `equation_14_41_42`) |
| (14.36), p. 525 | demand `x = p^{−1/β}qL` | `incumbentEntrant_monopoly` (FOC form via AKMM `eq_13_33`) |
| (14.37), p. 525 | `κ > (1−β)^{−(1−β)/β}` | hypothesis; benchmark value in `section_14_3_3_numbers` (`√3`) |
| (14.38)–(14.40), p. 525 | `p = 1`, `x = qL`, `π = βqL` | `incumbentEntrant_monopoly` |
| (14.41)–(14.42), p. 525 | `Y = QL/(1−β)`, `X = (1−β)QL` | `equation_14_41_42`, `incumbentEntrant_line_output` |
| (14.43), p. 526 | HJB of the incumbent | `equation_14_48` (stationary, linear `V`), `proposition_14_6_case1`, `proposition_14_6_case2_value_growth` |
| (14.44), p. 526 | free entry (complementary slackness) | equality form in `equation_14_49`; equality forced by (14.33): `equation_14_59` |
| (14.45), p. 526 | incumbent's complementary slackness | equality form (14.46) used in `equation_14_47`, `equation_14_48` |
| p. 527 | BGP: `r` constant, `V = vq`, `ẑ(q) = ẑ` | assumed as in the text (`V(q) = vq`); see Correction 11 |
| (14.46)–(14.47), p. 527 | `V(q) = q/(φ(λ−1))` | `equation_14_47` |
| (14.48), p. 527 | `V(q) = βLq/(r* + ẑη(ẑ))` | `equation_14_48` |
| p. 527 | free entry `V(q) = q/(κη(ẑ))`, `φ(λ−1)/(κη(ẑ)) = 1` | `equation_14_49` |
| (14.49), p. 527 | `ẑ* = η⁻¹(φ(λ−1)/κ)` (exists, unique) | `equation_14_49`, `equation_14_49_exists_unique` |
| (14.50), p. 527 | `r* = φ(λ−1)βL − ẑ*η(ẑ*)` | `equation_14_50` (def), `equation_14_50_51` |
| (14.51), p. 528 | `g* = (φ(λ−1)βL − ẑ*η(ẑ*) − ρ)/θ` | `equation_14_51` (def), `equation_14_50_51` |
| Prop 14.5, p. 528 | negative relation between `ẑ*` and `g*` | `proposition_14_5` (`g*` strictly decreasing in `ẑ`; via `κ`: `ẑ*` up, `g*` down) |
| (14.52), p. 528 | `Δt` expansion of `Q` | `equation_14_52`; Poisson form `incumbentEntrant_expected_quality`, `incumbentEntrant_compound` |
| (14.53), p. 528 | average incumbent effort | `exercise_14_25_1` (only the average matters) |
| (14.54), p. 528 | `Q̇/Q = (λ−1)z + (κ−1)ẑη(ẑ)` | corrected `equation_14_54` (under `incumbentEntrant_continuumLLN`, instance `incumbentEntrant_continuumLLN_instance`; cross-section `incumbentEntrant_crossSection_mean`, `incumbentEntrant_crossSection_instance`); `equation_14_54_printed_false` (Correction 9) |
| (14.55), p. 528 | `g* = (λ−1)φz* + (κ−1)ẑ*η(ẑ*)` | `equation_14_55_57`, `equation_14_55_lln`, `proposition_14_6` |
| p. 528 | no transitional dynamics | `proposition_14_6_case1` (Case 1 only; see Prop 14.6 row) |
| (14.56), p. 529 | existence conditions | `equation_14_56` (iff `z* > 0 ∧ r* > g*`; implies `g* > 0`) |
| (14.57), p. 529 | `(λ−1)φz* = g* − (κ−1)ẑ*η(ẑ*)` | `equation_14_55_57` |
| p. 529 | sales `x = qL` | `incumbentEntrant_monopoly` |
| (14.58), p. 529 | firm-size process; surviving firms expand on average; `P(t | s, ν) → 1` | `equation_14_58` |
| Prop 14.6, p. 530 | unique equilibrium, balanced growth at `g*`, growth from both sources, firms grow then die | BGP part `proposition_14_6`; household optimality on the BGP `incumbentEntrant_household_bgp` (Ch 8 `household_sufficiency`); no transitional dynamics in Case 1 `proposition_14_6_case1`; firm dynamics `equation_14_58`. Case 2 not formalised (heuristic, see Correction 12); linearity gap `proposition_14_6_linearity_printed_false` (Correction 11) |
| Prop 14.6 proof (1)–(4), p. 530 | `ẑ* > 0`, `g* > 0`, `z* > 0`, TVC `r* > g*` | `proposition_14_6`, `equation_14_56`, `equation_14_49_exists_unique` |
| (14.59), p. 530 | free entry as equality | `equation_14_59` |
| (14.60), p. 530 | `ẑ̇/ẑ = ε_η⁻¹V̇/V` | `equation_14_60` |
| (14.61), p. 531 | value as discounted integral | not formalised separately: constant-rate case is `equation_14_48` / AKMM `quality_value`; time-varying bounds of observation [B] belong to the heuristic Case 2 |
| Prop 14.6 proof Case 1, p. 531 | `v`, `ẑ`, `r` constant | `proposition_14_6_case1` |
| Prop 14.6 proof Case 2, pp. 531–532 | instability argument | value equation `proposition_14_6_case2_value_growth`; corrected stationarity `proposition_14_6_case2_corrected`; `proposition_14_6_case2_printed_false` (Correction 12); instability argument not formalised (heuristic: "straightforward to see") |
| §14.3.3, pp. 532–533 | benchmark numbers | `section_14_3_3_numbers`, `section_14_3_3_eta`; `section_14_3_3_printed_false` (Correction 10) |
| (14.62), p. 534 | free entry with `τ_e` | `equation_14_62` |
| (14.63), p. 534 | incumbent FOC with `τ_i` | `equation_14_63` |
| (14.64), p. 534 | `ẑ* = η⁻¹(φ(λ−1)(1+τ_e)/(κ(1+τ_i)))` | `equation_14_64` |
| (14.65), p. 534 | `r* = φ(λ−1)βL/(1+τ_i) − ẑ*η(ẑ*)` (also `= κηβL/(1+τ_e) − ẑη`) | `equation_14_65` |
| (14.66), p. 534 | `g*` with taxes | `equation_14_66` (def) |
| Prop 14.7, p. 534 | `dg*/dτ_i < 0 < dg*/dτ_e` | `proposition_14_7` (strict monotonicity in each tax) |
| pp. 534–535 | too much entry, caveats (linearity of incumbents' R&D) | interpretation; planner side in Ex 14.23 rows |
| (14.67), p. 535 | law of motion of normalised size (jumps λ, κ; drift 1/(1+gΔt)) | `firmSize_nextSize`, `firmSize_lawOfMotion_probs` (law encoded through the balance equation `firmSize_IsStationary`) |
| (14.68), p. 536 | stationary functional equation for the ccdf G | `firmSize_IsStationary` (continuous-time flux form: g·y·f(y) = a[G(y/λ)−G(y)] + b[G(y/κ)−G(y)]) |
| (14.69)–(14.70), p. 537 | Δt-derivative of the bracket gives the χ-equation | `equation_14_70`, `firmSize_chiFn` |
| (14.70) roots, p. 537 | roots exactly χ ∈ {0, 1}; F′(0) < 0; convex | `firmSize_chiFn_zero`, `firmSize_chiFn_one`, `firmSize_chiFn_roots`, `firmSize_chiFn_strict`, `firmSize_chiFn_hasDerivAt_zero`, `firmSize_chiFn_deriv_zero_neg` |
| Prop 14.8, p. 536 | if a stationary distribution exists it is Pareto-1 | `proposition_14_8` (true, vacuously, via Cor 14.1); content: `proposition_14_8_power`; refutation of the uniqueness step: `proposition_14_8_uniqueness_printed_false`, `firmSize_affine_pareto_balance` |
| Cor 14.1, p. 538 | no stationary firm-size distribution | `corollary_14_1` (all C¹ ccdfs on (0,∞); helpers `firmSize_jump_integral_le`, `firmSize_uIcc_subset`) |
| (14.71), p. 538 | R&D z̄⁺ below relative size ε | `firmSize_IsBarrierStationary` (limit z̄⁺ → ∞: reflecting barrier at ε with re-injection at λε) |
| Prop 14.9, p. 539 | unique stationary distribution, exact Pareto-1 | `proposition_14_9_printed_false` (exact Pareto is NOT stationary); corrected: `proposition_14_9` (power-law tail ⇒ exponent 1), `firmSize_pareto_tail_balance` (Pareto balances for y ≥ κε), `firmSize_pareto_gap_imbalance` (fails on [λε, κε)); existence: `firmSize_BarrierStationaryExists` (hypothesis, deferred) with `firmSize_barrierStationary_instance` |
| (14.72)–(14.73), pp. 540–541 | log utility, g = r − ρ | not formalised: standard Euler equation with θ = 1 (Ch 8) |
| (14.74)–(14.75), p. 541 | Cobb–Douglas aggregator, demand y = Y/p | `stepByStep_demand` (definition only) |
| (14.76)–(14.77), p. 541 | y = q l; MC = w/q | `equation_14_77` |
| (14.78), p. 542 (Ex 14.27) | Bertrand limit price w/q₋ᵢ | `exercise_14_27`, `stepByStep_leader_best` |
| (14.79), p. 542 | y = q₋ᵢY/w | `equation_14_79` |
| (14.80)–(14.81), p. 542 | R&D technology z = Φ(h), G = Φ⁻¹, assumptions | `equation_14_80_printed_false`, `equation_14_80_concavity_printed_false`, `equation_14_81` |
| (14.82)–(14.84), pp. 542–543 | qualities λ^{nᵢ}; gap law of motion | not formalised as a CTMC; its stationary balance is (14.100)–(14.102) below |
| (14.85), p. 543 | Π = (1 − λ^{−n})Y | `equation_14_85`, `stepByStep_profit` (+ `_nonneg`, `_le_one`, `_zero`, `_succ`, `_second`, `_lt`) |
| (14.86), p. 545 | lₙ = λ^{−n}Y/w | `equation_14_86` |
| (14.87)–(14.89), p. 545 | R&D labour, labour market, ω = w/Y | `stepByStep_rdLabour`, `stepByStep_LabourClears` (definitions) |
| (14.90)–(14.91), pp. 545–546 (Ex 14.28) | ln Q = ∫ ln q; w = Qλ^{−Σnμₙ} | `exercise_14_28` (finitely many industry types) |
| (14.92)–(14.94), p. 546 | HJB, normalisation vₙ = Vₙ/Y, steady-state Bellman | `equation_14_94`, `stepByStep_leaderObj` |
| (14.95)–(14.96), pp. 546–547 | neck-and-neck and follower Bellman equations | `stepByStep_neckObj`, `stepByStep_followerObj`, `stepByStep_IsValueSystem` |
| (14.97)–(14.99), p. 547 | z = max{G′⁻¹(Δv/ω), 0} | `equation_14_97` (interior FOC), `stepByStep_policy_mono`, `stepByStep_policy_unique`, `stepByStep_IsMax`; "G strictly concave": `equation_14_97_concave_printed_false` |
| (14.100)–(14.101), p. 547 | stationary balance of the gap distribution | `stepByStep_IsStationaryDist`, `stepByStep_stationaryDist_existsUnique`, `stepByStep_unnormDist`, `stepByStep_unnormDist_nonneg` |
| (14.102), p. 547 | exit from 0 = entry into 0 | `equation_14_102` (corrected), `equation_14_102_printed_false` |
| (14.103), p. 548 | steady-state labour market clearing | `stepByStep_LabourClears` |
| Prop 14.10, (14.104), p. 548 | g* = ln λ(2μ₀z₀ + Σμₙzₙ) | `stepByStep_growthRate`, `proposition_14_10`, `stepByStep_growthRate_nonneg` |
| Def 14.1, p. 549 | steady-state equilibrium ⟨μ*, v, z*, ω*, g*⟩ | `definition_14_1` |
| Prop 14.11, (14.105)–(14.106), pp. 549–550 | v₋₁ ≤ v₀, (vₙ) bounded, strictly increasing → v∞ > 0 | `proposition_14_11`, `stepByStep_values_nonneg`, `proposition_14_11_bound` (vₙ ≤ 1/ρ, v∞ ∈ (0, 1/ρ]), `stepByStep_increments_tendsto` |
| Prop 14.12, p. 550 (Ex 14.29) | ∃ n*: zₙ = 0 for n ≥ n* | `proposition_14_12`, `exercise_14_29` |
| Prop 14.13, (14.107)–(14.111), pp. 550–551 | zₙ₊₁ ≤ zₙ (strict if zₙ > 0), z₀ ≥ z₋₁, z₀ > z₁ | `proposition_14_13`, `proposition_14_13_neck_strict`, `stepByStep_second_diff`, `stepByStep_increments_decreasing`; z₀ > z₁: see Ex 14.30 |
| Existence remark, p. 552 | a steady-state equilibrium exists (Acemoglu–Akcigit); κ = 0: fails in general, holds under a tail condition on G | `stepByStep_steadyStateExists_holds` (lam > 1, ρ > 0, κ > 0; G convex, continuous on [0,∞), G(0)=0, G ≥ γz, superlinear; Kakutani), `stepByStep_steadyStateExists_quadratic`, `stepByStep_steadyStateExists_instG`; construction `stepByStepEx_F`, `stepByStepEx_K`, `stepByStepEx_fix_eqm`, `stepByStepEx_values_bounds`, `stepByStepEx_isMax_extend`, `stepByStepEx_stationary`; earlier solved instances `stepByStep_existence_instance`, `stepByStep_instance_positive` (g = log 2/15 > 0, `stepByStep_instance_positive_growth`), `stepByStep_instance_zero`; κ = 0: `stepByStep_steadyStateExists_noExpiry`, `stepByStep_steadyStateExists_nonneg`, `stepByStep_positive_growth_exists_noExpiry`, `stepByStep_noExpiry_quadratic`; counterexample `stepByStepK0_cex`, `stepByStepK0_not_exists`, `stepByStep_steadyStateExists_printed_false`, `stepByStepK0_cex_discontinuity`; zero and positive growth `stepByStepK0_zero_growth_iff`, `stepByStepK0_positive_growth`, `stepByStepK0_growth_pos_iff`; instances `stepByStepK0_instance_positive`, `stepByStepK0_multiplicity` |

## Exercises

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| Ex 14.1 (1), p. 555 | entrants do all R&D | `exercise_14_1_1` (AKMM `quality_arrow_replacement`) |
| Ex 14.1 (2), p. 555 | false as printed (Correction 4) | `exercise_14_1_2`, `exercise_14_1_2_printed_false`, `exercise_14_1_2_incumbentEntrant`, `exercise_14_1_2_incumbentEntrant_printed_false` |
| Ex 14.2, p. 555 | copying cost ε ⇒ no copying | `exercise_14_2` (MWG `proposition_12_C_1`) |
| Ex 14.3, p. 555 | uniqueness, positivity, TVC, household optimality | `exercise_14_3`, `proposition_14_2`, `qualityLadder_tvc_iff` |
| Ex 14.4, p. 556 | Prop 14.2 | `exercise_14_4`, `proposition_14_2` |
| Ex 14.5, p. 556 | exponents ζ₁, ζ₂, ζ₃: static block, BGP iff `ζ₃ = ζ₂ + (ζ₁−ζ₂)/β` | `exercise_14_5_static`, `exercise_14_5_ratio`, `exercise_14_5`, `exercise_14_5_baseline`; full equilibrium characterisation not formalised |
| Ex 14.6, p. 556 | derive (14.24) | `exercise_14_6` |
| Ex 14.7, p. 556 | derive (14.5) | `exercise_14_7` (AKMM `eq_13_A_26`, `eq_13_64`, `eq_13_A_27`) |
| Ex 14.8 (1), p. 556 | limit price | `exercise_14_8_1` |
| Ex 14.8 (2), p. 556 | profit at limit price, BGP growth | `exercise_14_8_2`, `qualityLadder_limitProfit`, `qualityLadder_limitProfit_closed` |
| Ex 14.8 (3), p. 556 | comparison unchanged: `g < g^S` for every `λ > 1` | `exercise_14_8_3` |
| Ex 14.8 (4), p. 556 | monopoly markup ⇒ strictly higher growth | `exercise_14_8_4` |
| Ex 14.8 (5), p. 556 | large R&D advantage ⇒ incumbent R&D | `exercise_14_8_5` ("why it differs": explanation, not formalised) |
| Ex 14.9 (1), pp. 556–557 | no BGP with `(qx)^{1−β}` | `exercise_14_9_1` |
| Ex 14.9 (2), p. 557 | open-ended ("what would you change") | not formalised: open-ended (Ex 14.5's restriction is the formal criterion) |
| Ex 14.10, p. 557 | `η/q^φ`, `φ>1`: `r+z = λ^φηβLq^{1−φ}`, constant iff `g = n/(φ−1)` | `exercise_14_10_rate`, `exercise_14_10` (BGP condition only; full equilibrium not formalised) |
| Ex 14.11, p. 557 | non-depreciating machines | not formalised: durable-goods monopoly with machine stocks is a new model (Coase-type pricing over time), beyond the §14.1 machinery; (3) is an explanation |
| Ex 14.12 (1)–(2), p. 557 | static block, `q̃ = MC^{−(1−β)/β}`, step `λ^{(1−β)/β}`, IPF `ηZ/q̃` | `exercise_14_12_static`, `exercise_14_12_step`, `exercise_14_12_drastic` (equilibrium definition itself not formalised) |
| Ex 14.12 (3), p. 557 | BGP growth rate | `exercise_14_12_bgp`; no transitional dynamics: same proof as Prop 14.2, not restated |
| Ex 14.12 (4), p. 557 | no excessive innovation (drastic case) | `exercise_14_12_4`, `qualityLadder_growth_comparison` |
| Ex 14.12 (5), p. 557 | discussion | not formalised: discussion |
| Ex 14.13(1), p. 558 | R&D only on the highest-quality line | `exercise_14_13_profit` (profit `βq^{1/β}L_E`), `exercise_14_13_1` (selection, given values `c(λq)^{1/β}`) |
| Ex 14.13(2), p. 558 | how to get balanced R&D | not formalised: open-ended |
| Ex 14.14 (1)–(2), p. 558 | random step: BGP with `E[λ]` | `exercise_14_14_mean`, `exercise_14_14_bgp` |
| Ex 14.14 (3), p. 558 | explanation; printed support inconsistency (Correction 6) | not formalised: explanation |
| Ex 14.14 (4), p. 558 | no transitional dynamics | `exercise_14_14_4` |
| Ex 14.14 (5), p. 558 | no excessive innovation | `exercise_14_14_5` |
| Ex 14.15, p. 558 | flat spells of mean `1/(ηL_R*)` | `exercise_14_15` |
| Ex 14.16(1), p. 558 | Prop 14.4: uniqueness, `g* = ηL_R* ln λ`, (14.27) iff | `proposition_14_4` (corrected iff), `exercise_14_16`, `proposition_14_4_printed_false` |
| Ex 14.16(2), p. 558 | why `ln λ`, not `λ − 1` | `exercise_14_16` (`E[Y]` grows at `(λ−1)z`, `E[ln Y]` at `z ln λ`, `ln λ < λ − 1`) |
| Ex 14.17(1)–(2), p. 558 | discrete time, `λ(L_R)`: equilibrium, BGP, TVC | `exercise_14_17_foc`, `exercise_14_17_tvc` (under the reading stated in the module docstring) |
| Ex 14.17(3), p. 559 | innovations too small vs planner | `exercise_14_17_3` |
| Ex 14.18, p. 559 | retooling unemployment, bursts, `ρ` effects | not formalised: needs a full specification of the unemployment/retooling dynamics on top of Ex 14.17 (open modelling) |
| Ex 14.19, p. 559 | derive (14.28)–(14.30) | `exercise_14_19` (with corrected (14.28), (14.30)) |
| Ex 14.20(1), p. 559 | functional form with `L¹_R ≠ L²_R` | `exercise_14_20_1` (`aghionHowitt_etaCycle`); "explain why perfect foresight cycle" not formalised |
| Ex 14.20(2), p. 559 | steady state also exists | `exercise_14_20_2`, `exercise_14_20_2_instance` |
| Ex 14.20(3), p. 559 | oscillatory convergence when no cycle | not formalised: global dynamics of the implicit two-period map |
| Ex 14.21, p. 559 | single firm internalising `η(L_R)` | `exercise_14_21_foc`, `exercise_14_21_sqrt_optimal`, `exercise_14_21` (cycle with `ζ = √L`) |
| Ex 14.22, p. 559 | incumbents never use radical technology | `exercise_14_22` |
| Ex 14.23(1), p. 560 | planner's concave Hamiltonian, constant growth | partial: static problem `exercise_14_23_static`, AK reduction `exercise_14_23_reduction`; concavity/optimality not formalised (needs an AK optimal-control instance with the `ẑ` choice) |
| Ex 14.23(2), p. 560 | planner raises growth (no markup) | `exercise_14_23_2` |
| Ex 14.23(3), p. 560 | planner chooses less entry | `exercise_14_23_3` |
| Ex 14.23(4), p. 560 | examples with `g^S` above and below `g*` | `exercise_14_23_4_interior` (interior: always above); "below" example not constructed (Observation 9) |
| Ex 14.24(1), p. 560 | FOC `(λ−1)v = φ'(z*)`; unique BGP | corrected FOC `exercise_14_24_1`; `exercise_14_24_1_printed_false` (Correction 13); existence/uniqueness of the BGP not formalised |
| Ex 14.24(2)–(5), p. 560 | heterogeneity, limit `φ` const, positive R&D, ambiguous taxes | not formalised: needs the full fixed point of the concave-`φ` BGP (two equations in `(v, ẑ)` with `z(v)` implicit) |
| Ex 14.25(1), p. 560 | average incumbent effort equals `z*` | `exercise_14_25_1` |
| Ex 14.25(2), p. 561, with (14.71), p. 538 | BGP of Prop 14.6 also holds with efforts `z̄*` (`q̃ > ε`), `z̄⁺` (`q̃ ≤ ε`) | `exercise_14_25_2_indifference` (any effort optimal when `φ(λ−1)v = 1`), `exercise_14_25_2` (average effort `z̄* + (z̄⁺−z̄*)S = z*` for `z̄* = (z*−z̄⁺S)/(1−S)`, `S` = quality share of small lines; growth `g*`; `z̄* > 0` iff `z̄⁺S < z*`; `z̄⁺ > z̄*` iff `z̄⁺ > z*`). Constancy of `S` (a stationary relative-quality distribution) is taken as given, not proved (§14.3.5 machinery) |
| Ex 14.26, p. 561 | linear-in-`q` variant: same growth, no size dynamics | `exercise_14_26` (quantity `x = L` independent of `q`, price `q`, profit `βqL`); "explain"/profit dynamics not formalised beyond profit `βqL` |
| Ex 14.27, p. 561 | derive (14.78) | `exercise_14_27` |
| Ex 14.28, p. 561 | derive (14.91) | `exercise_14_28` |
| Ex 14.29, p. 561 | prove Prop 14.12 | `exercise_14_29` |
| Ex 14.30, p. 561 | prove z₀* > z₁* | `exercise_14_30` (corrected), `exercise_14_30_printed_false` |
| Ex 14.31, p. 561 | (1) κ = 0: a steady state without follower R&D has zero growth, and exists iff (1 − lam⁻¹)/ρ ≤ G′(0) (the exercise has the reverse inequality); (2) κ > 0, z₀ > 0 ⇒ positive growth | `exercise_14_31_printed_false`, `exercise_14_31_1`, `exercise_14_31_1_instance`, `exercise_14_31_1_corrected`, `exercise_14_31_1_intended_false`, `exercise_14_31_2` |
| Ex 14.32, p. 561 | licensing fee ζ with leapfrogging | not formalised: the model is under-specified (who pays when, does the follower jump to n = 1 or to the leader's level, can the leader refuse); (3) is discussion |
| Ex 14.33(1), p. 562 | competition and growth in standard models | not formalised: discussion |
| Ex 14.33(2)(a), p. 562 | uniform-cost Bertrand duopoly: pricing, expected profits | `exercise_14_33_2a_limit` (limit pricing at the rival's cost), `exercise_14_33_2a_expected` (symmetric c̄₁ = c̄₂: Ac̄/6 − c̄²/8); asymmetric c̄₁ ≠ c̄₂ not formalised |
| Ex 14.33(2)(b)–(c), p. 562 | R&D thresholds, effect of c̄ | not formalised (needs the asymmetric expected-profit formula; (c) is discussion) |
