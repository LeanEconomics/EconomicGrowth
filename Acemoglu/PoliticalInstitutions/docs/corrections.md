# Corrections and departures: Acemoglu Chapter 23

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 23, "Political Institutions and Economic Growth", MS pp.
1023–1094. Pages are the manuscript's printed pages ("MS p."). Lean names are relative to
`Acemoglu.PoliticalInstitutions`; names from other projects are qualified. Every book item is
located in the [source map](source-map.md).

## Corrections

1. **(23.10), MS p. 1040 (and (23.16)–(23.17), p. 1042).** Printed gain
   `(1−α)α⁻¹(β(1−τ))^{1/(1−α)}AL̄ − wL̄`; true maximal profit `(1−α)α⁻¹β^{α/(1−α)}(1−τ)^{1/(1−α)}AL̄
   − wL̄ = L̄(π(τ) − w)`. The printed value is β times the gross gain (the same slip as (22.22));
   thresholds (23.16)–(23.17) inherit it. Lean: `equation_23_10`, `equation_23_16_17`; refutation
   `equation_23_10_printed_false` (`sclerosis_printedGain_lt`: printed = β·L̄π − wL̄ < L̄π − wL̄ for
   β < 1).
2. **(23.23), Proposition 23.4, MS p. 1046.** Printed `w^D = (1−α)α⁻¹(β(1−τ̂))^{α/(1−α)}A^H =
   (1−α)Y^D`; true zero-rent wage `π^H(τ̂) = (1−α)(1−τ̂)Y^D`. At the printed wage entrepreneurs make
   losses and the labour market does not clear. Lean: `equation_23_23`, `proposition_23_4`;
   refutations `equation_23_23_printed_false` (α = β = τ̂ = 1/2, A^H = 1: 1/8 vs 1/4),
   `sclerosis_printedWage_noEqm`.
3. **Proposition 23.1 / (23.2), MS p. 1030.** As Prop 22.6 (Ch 22 corrections 2–3): with the middle
   class choosing both taxes it may tax itself; with `τ̄ < τ^COM` the min-formula is wrong. Lean:
   `proposition_23_1` (τ^m = 0 imposed, `τ̄ ≥ τ^COM`); refutations `proposition_23_1_printed_false`,
   `proposition_23_1_printed_false_cap` (derived from the Ch 22 counterexamples by the role swap).
   Proposition 23.2 inherits the hypotheses (`proposition_23_2` assumes `τ̄ ≥ τ^COM`).
4. **Proposition 23.3(1), MS p. 1033: missing `φ > 0`.** With `φ = 0` workers receive no revenue and
   every tax pair is optimal. Lean: `proposition_23_3_1` (with `φ > 0`); refutation
   `proposition_23_3_1_printed_false` (φ = 0). The same hypothesis is needed in part (2) (with φ = 0
   workers only care about the wage, `min(π^e, π^m)`, which has many maximisers); not separately
   refuted.
5. **Proposition 23.3(2), MS p. 1033: the cap τ̄ is ignored.** The workers' tax is `min(1 − α, τ̄,
   τ^{eq})`, not `min(1 − α, τ^{eq})`. Lean: `proposition_23_3_2a`, `proposition_23_3_2b`;
   refutation `proposition_23_3_2_printed_false` (printed tax 1/2 > τ̄ = 1/4, infeasible).
6. **Proposition 23.3(2), tie selection.** At `τ^m = τ^{eq}` the two groups' net productivities tie,
   and the labour-market allocation (hence the workers' transfer) is indeterminate. The book's
   answer is the maximiser only if the tie is resolved in the workers' favour (the payoff at a tie
   is the best over equilibrium allocations); with an unfavourable selection the supremum is not
   attained when `τ^{eq} < min(1−α, τ̄)`. Lean: `polInst_workerPayoff` (definition), justified by
   `polInst_workerPayoff_isSup`. No counterexample proved for the other selection.
7. **Exercise 23.5 / MS p. 1041: needs `σ^H ≥ σ^L`.** The argument (and our proof) needs `β(σ^H −
   σ^L) ∈ [0, 1)`; the text only calls `σ^H ≥ σ^L` "natural". Bounded values are also assumed
   (standard). Lean: `exercise_23_5`, `sclerosis_NV_order`. No counterexample proved for `σ^H <
   σ^L`.
8. **Exercise 23.13(1), MS p. 1092: uniqueness needs `G` strictly increasing at the median.** A
   continuous CDF flat at level 1/2 gives an interval of equilibrium wages. Lean: `exercise_23_13_1`
   (strictly increasing); refutation `exercise_23_13_1_printed_false` (`entryBarrier_flatG`, `c =
   1`, `b = 0`: `w = 1/2` and `w = 1`). Parts (2)–(4) are stated for strictly increasing `G`.
9. **(23.20) second line / entry equilibrium (MS pp. 1042, 1045), ties.** With `w^L = w^H` low-skill
   incumbents are indifferent and `μ(t) = 1` is not forced; the statement needs `w^L < w^H`
   (`equation_23_19`). Also misprint: "if the wage were less than w(t)" should be `w^H(t)`.
10. **Footnote 4 (MS p. 1044), scope.** The lower-hemicontinuity selection is proved with the
    thresholds `w^H`, `w^L` held fixed as ε varies (they depend on continuation values, hence on ε);
    `footnote_23_4`.
11. **(23.25), p. 1047.** Printed first term `(1 − α)α⁻¹β^{1/(1−α)}A^H` (from the misprinted
    (23.10)); the
   true per-worker profit is `(1 − α)α⁻¹β^{α/(1−α)}A^H`, i.e. the printed term is `β` times too
   small. At the printed threshold a high-skill outsider strictly gains from entry, so zero wages
   are not supported. Correct threshold `b^E = π^H + β(CV^H − CW^H)/L̄ = Ṽ^H/L̄`. Lean:
   `equation_23_25`; counterexample `equation_23_25_printed_false` (for all admissible parameters).
12. **(23.28), p. 1048.** The text writes `NV = Ṽ^H − b` (dropping the `L̄` of
   `NV = V − W − bL̄`), so the printed `b^E` equals `Ṽ^H` (identical to (23.27)); the zero-wage
   threshold consistent with (23.25) is `Ṽ^H/L̄`. The printed value is `L̄` times the threshold:
   still sufficient, not the minimal barrier, and inconsistent with (23.25). Lean: `equation_23_28`;
   `equation_23_28_printed_false` (printed ≠ threshold, printed > threshold for `L̄ > 1`).
13. **Prop 23.5, p. 1049.** "Unique" with `b = b^E`: every `b ≥ b^E` gives the same
   outcome (`proposition_23_5_barrier_not_unique`: the supporting set is `[b^E, ∞)`, not a
   singleton). "Output decreasing for `μ(0) > M`" needs `σ^H ≥ σ^L` (strictly decreasing needs `σ^H
   > σ^L`); counterexample `σ^H = 1/5`, `σ^L = 3/5`, `μ(0) = 1`: `proposition_23_5_printed_false`.
   Corrected: `proposition_23_5`, `oligDemoc_YE_mu_antitone`, `oligDemoc_YE_mu_strictAnti`.
14. **Prop 23.6(2), third claim, p. 1050.** "Cond 23.2 fails and `μ(0) < M` ⇒
   `Y^E(t) > Y^D` ∀t" is false: `α = β = 1/2`, `σ^H = 3/5`, `σ^L = 2/5` (`M = 1/2`), `A^H = 2`, `A^L
   = 1`, `L̄ = 3`, `τ̂ = 1/3` (Cond 23.2 fails strictly, Cond 23.1 holds), `μ(0) = 0`: `Y^E(0) = 1 <
   Y^D = 4/3`. Lean: `proposition_23_6_2_printed_false`. True: with `μ̄(0) < μ(0) ≤ M`
   (`proposition_23_6_2_corrected`), or "eventually" when Cond 23.2 fails strictly
   (`proposition_23_6_2_eventually`). Also, the other parts of Prop 23.6 need `σ^H > σ^L` (part 1,
   strict ranking) / `σ^H ≥ σ^L` (part 2, second claim) and `τ̂ > 0` (for `Y^E(0) > Y^D`); the book
   only calls `σ^H ≥ σ^L` "natural".
15. **(23.32), p. 1054.** The printed right-hand side has
   `(β(1 − τ̂))^{α/(1−α)}`; comparing (23.26) with `W^L` gives `(1 − τ̂)^{α/(1−α)}` (the
   `β^{α/(1−α)}` cancels). Since `β^{α/(1−α)} < 1`, the printed condition implies the true one, so
   Prop 23.7 as printed is **true** (`proposition_23_7`) but (23.32) is not the condition ("More
   specifically, we have"): `equation_23_32_printed_false` (`β = 1/2` example where low-skill elites
   prefer democracy but printed (23.32) fails). Sharp: `proposition_23_7_iff`.
16. **Condition 23.1 discussion, p. 1047 (minor).** "Both high-skill and low-skill entrepreneurs
   prefer zero taxes" holds for low-skill elites only when `μ ≤ 1/2` (Cond 23.1 is exactly the `μ =
   1/2` condition); what the argument needs, and what is true, is that the elite *majority* prefers
   `τ = 0` for every `μ`. Counterexample `L̄ = 5/2`, `A^H = 4`, `A^L = 1`, `μ = 1`:
   `condition_23_1_printed_false`; corrected `condition_23_1`, `condition_23_1_iff`.
17. **Prop 23.8, p. 1056.** `t̃` is defined with `μ(t') ≤ 1/2` but the text says
   "`μ(t) < 1/2` for the first time"; formalised with `≤` (ties to the low-skill elite):
   `regimeDynamics_ttilde`, `proposition_23_8_2`. The book only argues that some `β̄` exists; here
   `β̄ = (L̄ − 1)A^L/(2[(L̄ − 1)A^L + L̄A^H])` works for the deviation bound
   (`regimeDynamics_no_deviation`).
18. **Footnote 6 / sets `Γ^E`, `Γ^C` (p. 1075).** Printed: best responses are FOC solutions
   satisfying a strict local SOC. True: the objectives are not concave (`F` is not), so a local
   optimum need not be a best response. Lean uses global optimality over `θ_i ≥ 0` in the MPE
   definition `IsSymmetricMPEWith`; a FOC point is a global best response if the marginal benefit is
   `≥ 1` on the whole path from the deviation point (`θ_i = 0`) to it and `≤ 1` after it
   (`deFacto_elite_global_max`); for the citizens a global condition `φ^C · fbar · (Δw + βΔV^C) ≤ 1`
   (`deFacto_citizen_global_max`). The local SOC is replaced by "the index lies on the decreasing
   branch of `f`", which is necessary at an interior best response (`deFacto_on_decreasing_branch`).
   No Lean counterexample.
19. **Prop 23.9 / Ex 23.16(1) (pp. 1076, 1094).** Printed: `L ≥ L̄` ⇒ `θ^C = 0` in any MPE.
   The threshold argument needs `ΔV^E = V^E(N) − V^E(D) ≥ 0` (so that the elite's marginal benefit
   is at least `ΔR`), which the book uses without proof, and gives a contradiction only with strict
   `L > L̄`. Corrected: `exercise_23_16_1`, `proposition_23_9`, `exercise_23_16_2` (`L > L̄` and
   `ΔV^E ≥ 0`). No counterexample (equality case and `ΔV^E < 0` case open).
20. **Props 23.10 and 23.11 (pp. 1077, 1079): uniqueness / `p_D = p_N` / `p_D < p_N` for "any"
   symmetric MPE — false as printed for `M > 1`.** The proof's step "Condition
   23.3 implies `θ^E_D = θ^E_N = 0` cannot be part of an equilibrium" assumes `ΔR + βΔV^E ≥ ΔR`.
   With `ΔV^E < 0` there can be a *corner* symmetric MPE: `θ^E_N = 0`, `θ^E_D > 0`. A first
   numerical example (value iteration and a grid search over deviations): `F` normal with mean `0.5`, s.d. `1`
   (truncate far below to meet the bounded-support assumption; nothing changes), `φ^E_N = φ^E_D =
   0.5`, `M = 5`, `η = 0.1`, `β = 0.99`, `ΔR = 6.25`, `θ^C = 0` (citizens' condition holds for small
   `Δw`). Condition 23.3 holds (`1.100`, `1.041`); the elite's deviations gain nothing in either
   state; `ΔV^E = −1.117`, `p_N = 0.309`, `p_D = 0.590`. So the MPE is not unique and `p_D ≠ p_N` in
   it (Prop 23.10); with `φ^E_N = 0.501 > φ^E_D` the same profile remains an MPE with `p_D > p_N`
   (Prop 23.11's "`p_D < p_N`" fails). Lean: the corrected statements restrict to MPE with `ΔV^E ≥
   0` (`proposition_23_10`, `proposition_23_10_unique`, `proposition_23_11`); existence is proved
   (`proposition_23_10_exists`, with instances `proposition_23_10_instance`,
   `proposition_23_11_instance`). Lean counterexample (Phase 2): logistic `F` shifted by `log(5/2)`,
   `φ^E = 1`, `M = 50`, `η = log(51/50)`, `β = 9/10`, `ΔR = 77/15 − (9/500) log(17/5)`, all
   inequalities proved exactly. It is a corner symmetric MPE with `θ^E_N = θ^C = 0`,
   `θ^E_D = log(17/5)/50`, `ΔV^E < 0`, `p_N = 2/7`, `p_D = 4/7`, satisfying the shape assumptions,
   Condition 23.3 and the citizens' global condition (`proposition_23_10_corner_instance`,
   `proposition_23_10_printed_false`). The interior MPE of `proposition_23_10_exists` also exists
   in the same economy, so the MPE is not unique (`proposition_23_10_printed_not_unique`). With
   `φ^E_N = 245/243 > φ^E_D = 1` a corner MPE has `p_D = 5/9 > p_N = 2/7`
   (`proposition_23_11_corner_instance`, `proposition_23_11_printed_false`). Sufficient conditions
   for a corner MPE: `institutionsPersist_corner_mpe`. The refuted statements quantify only over MPE
   with `θ^C = 0` and include the citizens' condition, so the refutation is of a weaker claim.
21. **Prop 23.12 (p. 1080).** Printed hypotheses (23.58)–(23.59) only. Missing: (a) the elite's
   marginal benefit at its deviation point `φ^E_N(M − 1)θ̄` is `≥ 1` (otherwise (23.58) may pick a
   local minimum or a non-global maximum); (b) no single elite gains from a large investment in
   democracy, `F(φ^E_D t − η) B ≤ t` for all `t ≥ 0` (the FOC at `θ_i = 0` is vacuous since `f(−η) =
   0`); (c) the citizens' global no-investment condition in `N`. Corrected: `proposition_23_12` (=
   `exercise_23_18`), non-vacuous by `proposition_23_12_instance` (shifted exponential `F`). No Lean
   counterexample to the printed version.
22. **Prop 23.14 (p. 1085).** The proof uses `ΔV^E > 0` when combining (23.65), (23.68), which is
   not established in the modified model; existence of an interior solution is assumed. Corrected:
   `proposition_23_14` (interior FOCs + `ΔV^E > 0`). Without `ΔV^E > 0` the FOC system can give `p_D
   < p_N` (`proposition_23_14_needs_deltaV_pos`: `f = e^{−x}`, `ΔV^E = −1`). Also: "`f' < 0`
   everywhere" with `lim f = 0` is impossible for a density on all of ℝ (it would have infinite
   mass); it must be read on the support `(ω̲, ∞)`, as in the Lean statement.
23. **p. 1074, misprint.** `ΔV^C ≡ V^C(D) − V^C(E)` should be `V^C(D) − V^C(N)` (confirmed; used in
   `equation_23_48`).
24. **p. 1084, misprint.** After (23.67), "utility benefit from being able to provide the public
   good which the elite value": no such term appears in (23.67); the extra benefit of democracy is
   assumed for the citizens. Confirmed; not formalised (off-model).
25. **p. 1063, misprint.** "derive the mappings `ϕ, φ, ι` and `ε`": the economic-equilibrium
   mapping was introduced as `ρ` (p. 1063).
26. **Ex 23.16(1) (p. 1094).** States "if `L ≥ L̄`" before defining `L̄`; and see Correction 19.
27. **"`L >> M`" (Props 23.9–23.14).** Informal; Lean uses `L > L̄` (23.70) for Prop 23.9 and, for
   the existence results, the global citizens' condition `φ^C_s · fbar · B^C ≤ 1`, which does not
   follow from the local comparison behind `L̄`.

## Not formalised and limitations

- The policy game itself (democratic MPE as a game object with voting) is not formalised; Prop
  23.4's policy choices are proved as optimal choices (`τ̂` at the tax stage, `b = 0` maximising
  wage plus transfers given the continuation), and the economic equilibrium given `b ≡ 0` is proved
  unique. "Unique democratic equilibrium" in the full MPE sense is not stated.
- Exercise 23.1(2)–(4) (expropriation MPE, endogenous switching, `c** > c*`), Ex 23.6(2) and the
  full `[L̲, L̄]` generalisation: not formalised (open-ended / long).
- Ex 23.5 monotonicity in whole future sequences (comparison principle) not stated; only the
  current-period form and `V^H > V^L`.
- Pareto optimality of the dictatorship allocations (p. 1031) not formalised.
- Module names / helper prefixes: `polInst_` (PoliticalRegimes), `sclerosis_` (SclerosisModel),
  `entryBarrier_` (EntryBarrierWages). `sclerosis_IsLhcPoint` and `sclerosis_lhc_selection` are
  generic and reused by Ex 23.13(4).
- **Full MPE.** The oligarchic equilibrium is formalised through its stationary ingredients (tax
  vote, two-state Bellman values with the stay/leave `max`, the entry threshold, the `ε → 0` wage
  selection as `w^E = w^H`), not as a Markov perfect equilibrium of the continuum game with
  arbitrary policy deviations. In particular the claim "both elite groups' values are maximised by
  minimal wages" is shown for stationary wages with entrepreneurs staying in business
  (`oligDemoc_value_wage`).
- **Prop 23.8.** The vote timing is proved given that the high-skill elite keeps `b^E`; the
  no-deviation step is a bound comparing the current wage cost of admitting entrants, at least `(L̄
  − 1)π^L`, with any discounted gain at most `βṼ^H` (hypotheses `w ≥ π^L`, `G ≤ βṼ^H` of
  `regimeDynamics_no_deviation`). That these are the right bounds for every barrier deviation in the
  continuum game is the book's verbal argument, not proved. Also, the low-skill elite's comparison
  at `t̃` uses `Ṽ^L` (oligarchy for ever) as in the book, although with regime change anticipated
  their oligarchic continuation differs; and the vote is indexed by `μ(t)` as in the book, though
  the text says voters are those with `a_i(t + 1)` revealed.
- **Ex 23.10** only partially (tax rule and taxing-period output); **Ex 23.12** under the
  interpretation that a switching incumbent's new-technology skill is uncorrelated with the old one
  and high with probability `m̂` (so it switches on the expected value `ψÊ`), with the instance `σ̂
  = σ`, `m̂ = M`; part (4)'s "flexibility" discussion and the `ψ < ψ̄` output comparison are not
  formalised.
- Monotonicity of the (23.32) right-hand side in `τ̂` (p. 1054 remark) not done.
* Ex 23.17 (non-symmetric MPE; SPE on the elite's Pareto frontier for high β): hard; not attempted.
* Ex 23.15 (1), (4), (5), (7), (8): MPE as a game object and non-Markovian SPE constructions not
  formalised; (6) only the value comparisons that decide the extension.
* Ex 23.20: the fixed point `B = ΔR + βΔV^E(B)` with `φ_N > φ_D` is not shown to move monotonically
  in `ΔR, β, M` (only monotonicity in `B`). Numerically it does in the logistic example.
* Existence for Prop 23.11 in general (`φ_N > φ_D`) is not proved (needs a fixed point in `ΔV^E`); a
  concrete MPE is exhibited (`proposition_23_11_instance`).
* Lean counterexamples for Corrections 18–4 (they need concrete non-concave CDF computations).
* Reuse: `AcemogluDynamicGames` / Miao `DynamicGames` were not imported: the game has a continuum of
  actions and an i.i.d. continuous shock, so the finite-game MPE existence and one-stage deviation
  theorems do not apply; the MPE is defined directly in its one-stage deviation (Bellman) form, as
  the book does in (23.44). Only Mathlib is used.



