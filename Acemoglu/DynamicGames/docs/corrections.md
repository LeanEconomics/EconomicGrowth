# Corrections and departures: Acemoglu Appendix C

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Appendix C, "Brief Review of Dynamic Games", MS pp. 1179–1190. Pages
are the manuscript's printed pages ("MS p."). Lean names are relative to `Acemoglu.DynamicGames`;
names from other projects are qualified. Every book item is located in the [source
map](source-map.md).

## Corrections

1. **Theorem C.6, MS p. 1187 — false as printed.** Printed: for a pure SPE σ* there is β̄ < 1 such
   that for β ≥ β̄ some SPE σ** with the same path gives a first deviator i the continuation payoff
   U_i^M(k). True: fails without further hypotheses, even with two players and one state.
   Counterexample `dynGame_cexGame`: both players' payoff is 1 iff player 1 (second player) plays
   `true`. Player 1 can always secure 1/(1−β), the maximum, so every SPE gives both players 1/(1−β)
   after every history (`dynGame_cexGame_spe_ge`), while player 0's minmax is 0
   (`dynGame_cexGame_UM_nonpos`). "Always true" is a pure SPE for every β (`dynGame_cexGame_spe`)
   but no SPE punishes player 0 with the minmax (`dynGame_cexGame_not_minmaxPunishment`), for any β.
   The payoff set is the diagonal (not full-dimensional), consistent with Fudenberg–Maskin. Lean:
   `theorem_C_6_printed_false`; corrected statement `theorem_C_6` (assumes the minmax payoff is an
   SPE continuation payoff; full-dimensionality-type conditions are one route to such hypotheses but
   give payoffs near, not equal to, the minmax).
2. **Theorem C.5, MS p. 1186 — missing hypothesis.** (C.3) writes `min` over Σ (undefined; should be
   Σ*); the proof uses that U_i^N(k) is attained. True with attainment: `theorem_C_5`. For finite
   games attainment holds by compactness of the SPE payoff set (Abreu 1988 / APS), not formalised
   (deferred, decision-6 type); instance where it is proved: `dynGame_cexGame_UN_attained`. No
   counterexample (finite case attainment is true).
3. **Theorem C.2 proof sketch, MS p. 1184 — gap.** The sketch applies "the standard proof of
   existence of Nash equilibrium" to the extended game with players (i,k). That proof uses linearity
   of payoffs in own mixed strategy; here (i,k)'s payoff is not linear in its own mixed action (the
   action at k is used at every return to k). Theorem true: `theorem_C_2`, proved by Fink/Takahashi
   (Kakutani on the one-shot best-response correspondence with continuation values V^x of the
   profile itself, then the one-stage principle). The gap is repairable: by Sherman–Morrison,
   (i,k)'s payoff is a ratio of affine functions of its own mixed action (positive denominator),
   hence quasi-concave, so the sketch can also be repaired by a quasi-concave Nash theorem
   (Debreu–Glicksberg–Fan) plus policy improvement (an extended-game NE has no profitable one-stage
   deviation). This repair is not formalised.
4. **Theorem C.1, MS p. 1183 — one-sided bound.** Printed `sup_{k,a} u_i(a,k) < B_i`; the proof
   needs `sup |u_i| < B_i`. Harmless (standing assumption p. 1180 says bounded); with finite K, A_i
   the bound is automatic (`dynGame_bound`, `dynGame_abs_u_le`). `theorem_C_1` has no bound
   hypothesis. No counterexample formalised (would need infinite games).
5. **Lemma C.1 proof, MS p. 1184 — gap.** "Repeating this argument for all instances" ranges over
   infinitely many histories; the step does not yield a Markovian strategy in the limit. True:
   `lemma_C_1`, via the optimal stationary policy of player i's MDP (Sargent–Stachurski
   `isOptimal_greedy_vstar`) and the one-stage principle. The hypothesis BR ≠ ∅ is unnecessary in
   the finite case (`dynGame_BR_nonempty`).
6. **(C.4), MS p. 1187 — misprint.** "only different from (8.3)" should be (C.1). (Equation (C.4) is
   in §C.3.)
7. **MS p. 1185 — "much easier to guarantee".** Almost surely "harder"; the sufficient condition
   offered (compactness, convexity, quasi-concavity of U_i^t in σ_i^t ⇒ pure SPE in general dynamic
   games) is not a known theorem (Harris–Reny–Robson give non-existence examples for continuous
   games with stochastic states). Flagged, not formalised (statement too vague).
8. **Theorem C.5 proof, MS p. 1187 — misprint.** The combined inequality has `β U_i^N(k(t))`; it
   should be `β E U_i^N(k(t+1))` (expectation over the next state). Our proof (`dynGame_punish_spe`)
   uses the corrected inequality.
9. **Theorem C.4 proof, MS p. 1185 — misprint.** "best response to σ̂*_{i−1}" should be σ̂'*_{−i}.
10. **Theorem C.7 (p. 1188), false as printed for N ≥ 3.** Printed: for compact Aᵢ, every
   `v ∈ V` with `vᵢ > mᵢ` is an SPE payoff for β near 1. True: for two players (with the minmax
   attained) every pure profile `a` with `uᵢ(a) > mᵢ` is an SPE outcome for β near 1 (`theorem_C_7`;
   general-N version given a mutual minmax profile `theorem_C_7_mutual_minmax`; Nash-threat version
   `theorem_C_7_nash_reversion`). Counterexample (Fudenberg–Maskin 1986, three players, payoff 1 iff
   all actions agree): pure minmax 0, `(1/2,1/2,1/2)` in the convex hull, but every pure SPE gives
   everyone 1 after every history: `theorem_C_7_printed_false` (with `folk_fmGame_spe_value`). Scope
   of the refutation: pure strategies and pure minmax (the book's definitions on p. 1187 are over
   actions); with mixed strategies FM's bound is 1/4 and the counterexample would need `v < 1/4` —
   not formalised. The full-dimensionality N-player theorem (FM 1986 Thm 2) is not formalised;
   convex-hull payoffs (public randomisation) are not covered by the corrected theorems (pure `a`
   only).
11. **Proof of Theorem C.7 (p. 1188): the minmax punishment need not be an SPE.** In
   `folk_fmGame` no pure SPE ever holds a player to mᵢ = 0:
   `theorem_C_7_proof_minmax_unsupportable`. The corrected proof uses finite mutual-minmax
   punishment phases restarted after deviations (`folk_fmProfile`), with the incentive conditions
   `folk_fm_normal_ineq`, `folk_fm_punish_ineq`.
12. **Theorem C.8 proof (p. 1188), misprint "K = ∅"**: the payoff-relevant state space is a
   singleton; Markov strategies are the history-independent ones: `repeatedGame_markov_iff_const`
   (and the theorem: `theorem_C_8`, `theorem_C_8_iff`).
13. **p. 1187, "(C.4) … only different from (8.3)"** should be (C.1)
14. **Example C.1 (p. 1188): "β ≥ 1/2 is sufficient"** — also necessary, for grim (`example_C_1`)
   and for any SPE with cooperative payoff (`example_C_1_necessary`). Not an error; sharpening.
15. **Exercise C.1(4) (p. 1190): "Compare … to that in Part 2"** should be Part 1:
    `exercise_C_1_4_compare` compares with the planner's βAK.
16. **Exercise C.1(5) (p. 1190): "than"** → "then" (typo, no Lean content).
17. **Exercise C.1(7) (p. 1190): the printed strategy `βAK/(1+N)` does not implement the planner**:
    aggregate saving AK − βAK equals the planner's βAK only if A = 2;
   counterexample A = 3, β = 1/3, N = 1, K = 1: `exercise_C_1_7_printed_false`. Corrected strategy
   `(1−β)AK/(N+1)` for K ≥ K(0): `exercise_C_1_7_path`, `exercise_C_1_7_best_response`. The
   punishment "c = K below K(0)" only exhausts the stock if the others' claims exceed AK, i.e. A ≤ N
   (`exercise_C_1_7_grab`); for A > N + 1 the grab does not destroy the stock and the argument needs
   another punishment — flagged, not resolved.
18. **Exercise C.1(1) (p. 1189): "differentiable whenever S ∈ (0, AK)"** — V is a function of K;
   presumably "whenever K > 0" (interior saving). Formalised for K > 0
   (`exercise_C_1_1_properties`).
19. **Exercise C.1(6)/(2)**: rely on log 0 = −∞ and need N ≥ 1 (at least two players); stated with
    `1 ≤ N` (`exercise_C_1_2`, `exercise_C_1_6`).

## Not formalised and limitations

- State-dependent action sets A_i(k) are replaced by constant A_i (the dependent-type version was
  not attempted).
- Theorem C.2 is fully proved (no deferral under decision 6).
- Attainment of U_i^N (compactness of the SPE payoff set in finite games) is a hypothesis of
  `theorem_C_5`, with a proved instance; the general finite-game fact is not formalised.
- The corrected `theorem_C_6` assumes the minmax payoff is an SPE continuation payoff; no
  full-dimensionality folk-theorem-style sufficient condition is proved (that is the C.7 area).
- The quasi-concavity repair of the book's C.2 sketch (correction 3) is not formalised.
- `dynGame_UN` and `dynGame_UM` take the infimum also over histories with current state k (the
  subgames at state k); equivalence with the [] -rooted version is argued (re-rooting,
  `dynGame_U_reroot_nil`) but not proved for the strategy sets.
- Reuse: Miao `DynamicGames` (`dg_abs_avg_le`, `dg_avg_le_iSup`, `dg_nonpos_of_le_mul_iSup`),
  Sargent–Stachurski `MarkovDecisionProcesses` (MDP, `vσ`, `vstar`, greedy policies), LeanEconomics
  `kakutani`. Miao's `dg_IsMPE` was not reused directly: its strategies are pure, Markov-only and
  its deviations Markov, whereas the book's Definition C.2 needs mixed strategies and
  history-dependent deviations. MWG/Tirole finite-tree / supergame results were not needed.
- N-player folk theorem under full dimensionality (Fudenberg–Maskin 1986 Thm 2) and the convex-hull
  (public randomisation / time-averaging) version.
- Mixed-strategy reading of Theorem C.7's refutation (FM bound 1/4).
- Ex C.1: optimality of the planner's plan over all feasible plans (log unbounded below), and the −∞
  payoff convention in Parts 2, 6, 7 (Lean's `Real.log 0 = 0`); the parts are stated as the
  stock-exhaustion facts that give −∞ under the book's convention.
- Ex C.1(7) grab punishment when A > N.


