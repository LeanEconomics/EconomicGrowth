# Source map: Acemoglu Appendix C

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Appendix C, "Brief Review of Dynamic Games", MS pp. 1179–1190. Pages are the manuscript's printed
pages ("MS p."). Lean names are relative to `Acemoglu.DynamicGames`; names from other projects are qualified.
Departures from the book are in [corrections](corrections.md).

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| §C.1 game, p. 1179–1180 | players, actions, states, payoffs, Markov transition, β | `DynGame` |
| (C.1), p. 1180 | discounted payoff from (h, k) | `dynGame_U`, `equation_C_1`, `dynGame_ex`, `dynGame_U_rec`, `dynGame_abs_U_le` |
| (C.2), p. 1180 | transition is a probability distribution | `equation_C_2` (`DynGame.q_sum`) |
| histories H^t, p. 1180–1181 | public histories; each history starts a subgame | `dynGame_Hist`, `dynGame_U_reroot_nil`, `dynGame_reroot` |
| strategies, p. 1181 | pure/mixed strategies H^{t-1}×K → Δ(A_i), profiles | `dynGame_Strat`, `dynGame_Prof`, `dynGame_Valid`, `dynGame_ValidProf`, `dynGame_pure` |
| BR, p. 1181 | best-response correspondence | `dynGame_BR`, `dynGame_BR_update` |
| Definition C.1, p. 1181 | SPE | `definition_C_1`, `dynGame_spe_le` |
| payoff-relevant partition, p. 1182 | payoff-relevant state is k(t) | `dynGame_U_reroot_nil`, `markovGame_U_hist` (partition itself not formalised as a set-partition: only its consequence) |
| Markov strategies, extension σ̂', p. 1182 | Markovian strategies and their extension to histories | `markovGame_Valid`, `markovGame_ext`, `markovGame_valid_ext` |
| Definition C.2, p. 1183 | MPE (deviations history-dependent) | `definition_C_2` |
| p. 1183 | an MPE is an SPE | `dynGame_mpe_isSPE` |
| Theorem C.1, p. 1183 | one-stage deviation principle, SPE and MPE versions | `theorem_C_1`, `theorem_C_1_mpe`, `dynGame_oneStage_player`, `dynGame_osd`, `dynGame_U_osd`; Bellman form `markovGame_mpe_iff_bellman`, `markovGame_br_iff_bellman` |
| Lemma C.1, p. 1184 | Markovian BR to Markovian opponents | `lemma_C_1` (pure Markov BR at every history; no BR≠∅ hypothesis needed), `dynGame_BR_nonempty`; via `markovGame_MDP`, `markovGame_V_updPure` + Sargent–Stachurski `MDP.isOptimal_greedy_vstar` |
| Theorem C.2, p. 1184 | MPE exists for finite K, A_i | `theorem_C_2` (Kakutani: `LeanEconomics.FixedPoint.kakutani`; continuity `markovGame_continuousOn_V`, `markovGame_abs_V_sub_le`; correspondence `markovGame_F`) |
| p. 1185 (countable/uncountable remark) | existence for infinite K, A_i "with technical requirements" | not formalised: vague, no statement |
| Theorem C.3, p. 1185 | SPE exists | `theorem_C_3` |
| p. 1185 "much easier" remark | compactness/convexity/quasi-concavity ⇒ pure SPE | not formalised: vague; flagged (correction 7) |
| Σ̂, Σ*, Σ̂', p. 1185 | sets of MPE/SPE/extended MPE | `dynGame_SigmaHat`, `dynGame_SigmaStar`, `dynGame_SigmaHatExt` |
| Theorem C.4, p. 1185 | Σ̂' ⊂ Σ* | `theorem_C_4` |
| U_i^M, p. 1186 | minmax payoff | `dynGame_UM`, `dynGame_UM_le_spe`, `dynGame_UM_le_iSup` |
| (C.3), p. 1186 | minimum SPE payoff U_i^N(k); it is a minimum (attained) | `dynGame_UN`, `equation_C_3`, `dynGame_UN_le`; attained: `dynGame_UN_attained` (nonempty actions), `dynGame_UN_attained_of_spe` (given any SPE); Σ* compact: `dynGame_isCompact_SigmaStar`, `dynGame_isClosed_SigmaStar`, `dynGame_continuousOn_U`, `dynGame_isCompact_profiles`; subgames: `dynGame_spe_reroot`, `dynGame_UN_set_eq_image` |
| Theorem C.5, p. 1186 | punishment with worst SPE | `theorem_C_5_unconditional`; `theorem_C_5` (hypothesis: U^N attained, discharged by `dynGame_UN_attained_of_spe`); construction `dynGame_punish`, `dynGame_punish_spe`, `dynGame_dev`; instance `dynGame_cexGame_UN_attained`, `dynGame_cexGame_theorem_C_5` |
| Theorem C.6, p. 1187 | punishment with minmax for β ≥ β̄ | false as printed: `theorem_C_6_printed_false` (`dynGame_cexGame_not_minmaxPunishment`); corrected `theorem_C_6` (hypothesis: U^M attained as an SPE continuation payoff), `dynGame_MinmaxPunishment`; instance `dynGame_zeroGame_UM_attained`, `dynGame_zeroGame_theorem_C_6` |
| §C.3 (C.4), p. 1187 | repeated game payoff, no state | MWG `osValue`, `stageU` (reused) |
| §C.3 minmax `mᵢ`, p. 1187 | pure minmax of the stage game | MWG `minimaxValue` (reused) |
| §C.3 `V`, p. 1188 | feasible payoffs | convex hull in `folk_printedClaim` |
| Theorem C.7, p. 1188 | folk theorem: `vᵢ > mᵢ` ⇒ SPE for `β` near 1 | corrected: `theorem_C_7` (two players, minmax attained), `theorem_C_7_mutual_minmax` (any N with a mutual minmax profile), `theorem_C_7_nash_reversion` (any N, Nash threats); automaton machinery `folk_state`, `folk_profile`, `folk_automaton_spe`, `folk_fmProfile`, `folk_fmValue_*`, `folk_pow_gap`, `folk_fm_normal_ineq`, `folk_fm_punish_ineq`; refutation `theorem_C_7_printed_false` (`folk_printedClaim`, `folk_fmGame`, `folk_fmGame_minmax`, `folk_fmGame_someone_matches`, `folk_fmGame_spe_value`, `folk_fmGame_half_mem`) |
| Thm C.7 proof, p. 1188 | `vᵢ/(1−β) ≥ dᵢ + βmᵢ/(1−β)` for `β ≥ β̄ᵢ` | `theorem_C_7_proof_threshold` |
| Thm C.7 proof, p. 1188 | minmax punishment "can be supported as a SPE" | false in general: `theorem_C_7_proof_minmax_unsupportable` |
| p. 1188 (K singleton) | Markov strategies = history-independent | `repeatedGame_markovProfile`, `repeatedGame_IsMPE`, `repeatedGame_markov_iff_const`, `repeatedGame_markov_value` |
| Theorem C.8, p. 1188 | unique stage NE ⇒ unique MPE, NE every date | `theorem_C_8`, `theorem_C_8_iff` (Markov profile is MPE ⇔ stage NE) |
| Example C.1, p. 1188 | PD has unique stage NE (D,D) | `example_C_1_stage_nash` (`prisonersDilemma_stage`, `_pay`, `_bound`, `_update`, `_dominant`) |
| Example C.1, p. 1188 | unique MPE: (D,D) every date | `example_C_1_mpe` |
| Example C.1, p. 1188 | minmax punishment is (0,0) | `example_C_1_minmax` |
| Example C.1, pp. 1188–1189 | grim strategy = C iff history only (C,C) | `prisonersDilemma_grim`, `example_C_1_grim_apply`, `prisonersDilemma_pathHist_const` |
| Example C.1, p. 1188 | β ≥ 1/2 sufficient for grim to be SPE | `example_C_1` (iff; also necessary for grim) |
| Example C.1 (derived) | β ≥ 1/2 necessary for any SPE starting (C,C) with payoff 2/(1−β) | `example_C_1_necessary` |
| Example C.1, p. 1189 | grim profile is not Markov | `example_C_1_grim_not_markov` |
| Example C.1 + C.7 | non-vacuous instances of the corrected folk theorems | `example_C_1_folk`, `example_C_1_nash_reversion` |
| p. 1189 discussion | why grim is not Markov (narrative) | not formalised: narrative (formal content in `example_C_1_grim_not_markov`) |

## Exercises

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| Ex C.1 setup, p. 1189 | announcement game, equal split if over-claimed | `commonPool_alloc`, `commonPool_next`, `commonPool_next_eq` |
| Ex C.1 "explain/intuition" parts | intuition | not formalised: narrative |
| Ex C.1(1), p. 1189 | planner: V(K) = n/(1−β) log K + b, π(K) = βAK unique maximiser | `exercise_C_1_1` (Bellman inequality, equality at βAK, strict otherwise), `exercise_C_1_1_equal_split`, `commonPool_plannerV`, `commonPool_plannerB`, `commonPool_planner_rhs_eq`, `commonPool_log_max` |
| Ex C.1(1) | V continuous, concave, differentiable on K>0 | `exercise_C_1_1_properties` (V' = n/((1−β)K)) |
| Ex C.1(1) | explicit value | `exercise_C_1_1_plan_value` (the plan attains V; `commonPool_tsum_affine`, `commonPool_tsum_log_geom`) |
| Ex C.1(1) "uniquely defined" | V is the unique value function | not formalised: log returns are unbounded, no contraction; we verify the guess solves the Bellman equation and is attained by the plan, not optimality over all plans |
| Ex C.1(2), p. 1189 | announcing ≈ AK is an (uninteresting) MPE | `exercise_C_1_2` (stock exhausted whatever i does; K=0 absorbing). Payoffs −∞ = log 0 not modelled (Lean's `log 0 = 0`); stated as the facts that make every deviation payoff −∞ |
| Ex C.1(3), p. 1190 | (C.5): choosing c ⇔ choosing S | `exercise_C_1_3` |
| Ex C.1(4), p. 1190 | symmetric MPE, π(K) = βAK/(1+N−βN) | `exercise_C_1_4` (`commonPool_mpeGamma`, `commonPool_mpeSave`, `commonPool_mpeV`, `commonPool_mpe_den_pos`) |
| Ex C.1(4) | compare with Part 1 (printed "Part 2"); effect of N | `exercise_C_1_4_compare` |
| Ex C.1(5), p. 1190 | βA > 1 > s ⇒ planner grows, MPE shrinks | `exercise_C_1_5`, `exercise_C_1_5_instance` |
| Ex C.1(6), p. 1190 | SPE implementing planner for any β | `exercise_C_1_6` (path follows planner; any deviation exhausts the stock next period, N ≥ 1). The −∞ payoff comparison is by the log 0 = −∞ convention, not in Lean |
| Ex C.1(7), p. 1190 | printed strategy implements planner when βA = 1 | false as printed: `exercise_C_1_7_printed_false`; corrected `commonPool_trigger7`, `exercise_C_1_7_path`, `exercise_C_1_7_best_response`, `exercise_C_1_7_grab` (needs A ≤ N) |
| Ex C.1(7) | fails when βA ≠ 1 | `exercise_C_1_7_low` (βA<1: path enters grab region), `exercise_C_1_7_high` (βA>1: profitable deviation; `commonPool_log_increase`) |
