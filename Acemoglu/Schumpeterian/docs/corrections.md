# Corrections and departures: Acemoglu Chapter 14

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 14, "Models of Schumpeterian Growth", MS pp. 505–563. Pages are
the manuscript's printed pages ("MS p."). Lean names are relative to `Acemoglu.Schumpeterian`; names
from other projects are qualified (AKMM = DynamicProgramming `AKMM/*`, MWG = LeanMicroeconomics
`MWGMarketPower`). Every book item is located in the [source map](source-map.md).

## Corrections

1. **Example after Prop 14.3, MS p. 515 (wrong numbers).** Printed: θ = 1, β = 0.9, λ = 1.3, η = L =
   1, ρ = 0.38 give `g^S ≈ 0 < g* ≈ 0.18`. True: (14.5) holds (`10^{1/9} ≤ 1.3`), `g* < 0.19` but
   `g^S = 0.27·10^{10/9} − 0.38 ≈ 3.107 > 2`, so `g^S > g*`. Lean, counterexample:
   `proposition_14_3_example_printed_false`.
2. **Proposition 14.3, MS p. 515 (false as printed).** Printed: the equilibrium "may have a higher
   or lower rate of innovation and growth" than the optimum. True: under the maintained drastic
   condition (14.5) and `ρ < ληβL`, `g* < g^S` always, since `(λ−1)(1−β)^{−1/β} > λ` (reduces to
   `s^{−s/(1−s)} > 1 + s` on (0,1), `s = 1−β`, proved from `log(1+s) ≤ s` and `log s < s − 1`).
   Lean, corrected: `proposition_14_3`, `proposition_14_3_suboptimal`, `qualityLadder_drastic_gap`,
   `qualityLadder_lambda_min_gt`; counterexample (no parameters with `g* > g^S`):
   `proposition_14_3_printed_false`. Limit pricing (the non-drastic regime of Ex 14.8) does not
   reverse this. With limit pricing, `λπ̃ = (1−β)aL(1−λ^{−β/(1−β)}) < (λ−1)aβL` for every `λ > 1`
   (from `1 − λ^{−k} < k(λ−1)`), so the equilibrium still grows strictly more slowly than the
   optimum whenever it grows (`exercise_14_8_3`). In the model of §14.1 (identical R&D technologies,
   either pricing regime) the business-stealing effect never dominates; excess growth only appears
   in the hypothetical economy of Ex 14.8(4) (monopoly markup with small λ) or in AKMM's variant.
3. **(14.22), MS p. 513 (sufficient, not necessary; imprecise).** Printed: Prop 14.1 assumes `ρ >
   (1−θ)ληβL`. True: the TVC on the BGP is `g* < r*` ⇔ `ρ > (1−θ)(λ−1)ηβL`
   (`qualityLadder_tvc_iff`), which the printed condition implies (`equation_14_22_sufficient`), and
   all of Props 14.1–14.2 hold under the weaker condition (`proposition_14_2`). Lean instance where
   the printed condition fails but the equilibrium exists (β = θ = 1/2, λ = 2, η = L = 1, ρ = 3/10,
   (14.5) holds): `equation_14_22_not_necessary`.
4. **Exercise 14.1 (2), MS p. 555 (false as printed).** Printed: with incumbent success rate `φη/q`,
   the incumbent chooses zero R&D for any `φ`. True: given entrants' free entry, zero R&D is optimal
   iff `φ ≤ λ/(λ−1)`; for `φ > λ/(λ−1)` every positive R&D level is strictly profitable. Lean,
   corrected: `exercise_14_1_2`; counterexample (λ = 2, φ = 3): `exercise_14_1_2_printed_false`. The
   incumbent's net return per unit of R&D is `φ(λ−1)/λ − 1`. The same holds with incumbents and
   entrants (§14.3): `exercise_14_1_2_incumbentEntrant`,
   `exercise_14_1_2_incumbentEntrant_printed_false`.
5. **Exercise 14.8 (3), MS p. 556 (the question presumes a difference).** "How does the comparison
   differ from the drastic case?" — it does not: `g < g^S` in both regimes (`exercise_14_8_3`).
   (Note, not an error.)
6. **Exercise 14.14 (3), MS p. 558 (inconsistent).** The support is stated as `[(1−β)^{−(1−β)/β},
   λ̄]` but part (3) asks why the lower support is `(1−β)^{−1}`. Not formalised (explanation); our
   `exercise_14_14_5` uses the drastic threshold `(1−β)^{−(1−β)/β}`.
7. **Proposition 14.4 / (14.27), p. 519; Ex 14.16(1), p. 558.** Printed: under `0 < λ(1−β)ηL − ρ <
   (1 + λ(1−β)ρ)/ln λ` a unique steady-state equilibrium exists, and (Ex 14.16) this is necessary
   and sufficient. True: with linear utility, wealth is the monopolist's value, `E[V(q_t)] =
   V(q₀)e^{(λ−1)zt}` (and `E[C(t)]` grows at the same rate), so the TVC (and finite expected
   utility) needs `(λ−1)ηL_R* < ρ`, i.e. `λ(1−β)ηL − ρ < (1 + λ(1−β))ρ/(λ−1)`; the `ln λ` condition
   (growth of `E[ln Y]`) is necessary but not sufficient. Also the printed right-hand side misplaces
   a bracket: `(1 + λ(1−β)ρ)/ln λ` for the derived `(1 + λ(1−β))ρ/ln λ`. Lean: corrected
   `proposition_14_4` (+ `aghionHowitt_tvc_iff`), necessity `equation_14_27_of_tvc`, counterexample
   `proposition_14_4_printed_false` (`λ = 2`, `β = 1/2`, `η = 1`, `L = 17/5`, `ρ = 1`: (14.27)
   holds, `(λ−1)ηL_R* = 6/5 > ρ`).
8. **(14.28) and (14.30), p. 521.** Printed: `V²(λq) = βq(L − L²_R)/(ρ + η(L²_R)L²_R)` and
   `η(L¹_R)λ(1−β)q(L − L²_R)/(ρ + η(L²_R)L²_R) = 1` (and symmetrically). True: a machine of quality
   `λq` earns `βλq(L − L²_R)`, so `V²(λq) = βλq(L − L²_R)/(ρ + η(L²_R)L²_R)`, and with `w(q) =
   βq/(1−β)` the condition is `η(L¹_R)λ(1−β)(L − L²_R)/(ρ + η(L²_R)L²_R) = 1` (no `q`). As printed,
   (14.28) with (14.29) would give a condition without `λ`, and (14.30) is not homogeneous in `q`.
   Lean: `equation_14_28`, `equation_14_30`, `exercise_14_19`; `equation_14_28_printed_false`,
   `equation_14_30_printed_false`.
9. **(14.54), p. 528**. Printed `Q̇/Q = (λ−1)z + (κ−1)ẑη(ẑ)`; true `(λ−1)φz + (κ−1)ẑη(ẑ)` (as in
   (14.55)). Lean: `equation_14_54`, `equation_14_52`; `equation_14_54_printed_false`.
10. **§14.3.3, p. 533**. With the benchmark numbers
   `ẑ*η(ẑ*) = 1/300` exactly: mean time between entries `300` years (printed ≈ 7.5) and
   `r*/(ẑ*η(ẑ*)) = 15` (printed ≈ 7.46); `φz* = 1/15`: one incremental innovation per 15 years
   (printed 1.2 per year) and `r*/(φz*) = 3/4` (printed ≈ 1.2); the incumbents' share is exactly
   `2/3`, not "over two thirds"; `θ = 2` is the inverse of the intertemporal elasticity of
   substitution, not the elasticity (no Lean statement needed: `θ` enters as `θg = r − ρ`). Lean:
   `section_14_3_3_numbers`, `section_14_3_3_eta`; `section_14_3_3_printed_false`.
11. **Proof of Proposition 14.6, p. 530: "in an interior BGP where (14.46) holds, `V` must be
   linear in `q`".** (14.46) alone does not imply it: `V(q) = q + 1` satisfies `φ(V(λq) − V(q)) = q`
   for `φ = 1`, `λ = 2`. Linearity has to come from the HJB equation and free entry jointly (not
   proved in the text, nor here); the BGP results take `V(q) = vq` as a conjecture, as the text
   does. Lean: `proposition_14_6_linearity_printed_false`. (Proof gap.)
12. **Proof of Proposition 14.6, Case 2, p. 532.** The "Similarly" growth equation and the final
   stationarity condition `r + ẑ(κq)η(ẑ(κq)) − βLη(ẑ(q)) = 0` lack a factor `κ`: from `η(ẑ(q))V(κq)
   = q` one gets `κq/V(κq) = κη(ẑ(q))`, so the condition is `r + ẑη(ẑ) = κβLη(ẑ)`, which yields `r*`
   of (14.50); as printed it contradicts (14.50) when `κ > 1`. The instability argument itself
   remains heuristic. Observation [A] cites (14.13) where (14.44) is meant. Lean:
   `proposition_14_6_case2_value_growth`, `proposition_14_6_case2_corrected`;
   `proposition_14_6_case2_printed_false`.
13. **Ex 14.24(1), p. 560.** Printed: incumbents choose `z*` with `(λ−1)v = φ'(z*)`. True: the
   objective per unit of quality is `−z + φ(z)(λ−1)v`, so `φ'(z*)(λ−1)v = 1`. Lean:
   `exercise_14_24_1`; `exercise_14_24_1_printed_false` (`φ = 2√z`, `λ = 2`, `v = 2`: the printed
   condition picks `z = 1/4`, objective `7/4`, the optimum is `z = 4`, objective `4`). New finding.
14. **Observation (not a confirmed error), Ex 14.23(4), p. 560.** Eliminating incumbent effort
   turns the planner's problem into an AK economy with return `R(ẑ) = (λ−1)φ(β(1−β)^{−1/β}L − ẑ) +
   (κ−1)ẑη(ẑ)`; at the equilibrium `ẑ*`, `R(ẑ*) = r* + (λ−1)φβL((1−β)^{−1/β} − 1) > r*`, so whenever
   the planner's incumbent effort is interior, `g^S > g*` for all parameters. An example with `g^S <
   g*` would have to use a corner (`z^S = 0`); none is constructed or ruled out here. Lean:
   `exercise_14_23_reduction`, `exercise_14_23_2`, `exercise_14_23_4_interior`.
15. **Prop 14.8, proof, p. 537 — uniqueness claim false.** Printed: no function other than Γy^{−χ}
   satisfies the functional equation. True: the balance equation is linear; e.g. G(y) = 1 + 1/y
   (density 1/y²) solves it at every y > 0 and is not a power law. Corrected content: among power
   laws, exactly χ ∈ {0,1} balance, and a power-law ccdf has χ = 1. Lean:
   `proposition_14_8_uniqueness_printed_false`; corrected `proposition_14_8_power`.
16. **Prop 14.8 / Cor 14.1, pp. 536–538 — Prop 14.8 is vacuous; Cor 14.1's proof is loose.**
   Cor 14.1 is proved here analytically for every C¹ ccdf on (0,∞): integrate the balance divided by
   y over [δ, M]; the jump terms give ≤ a log λ + b log κ, the drift term g(G(δ) − G(M)) → g, and a
   log λ + b log κ < g. So Prop 14.8 holds only vacuously. Lean: `corollary_14_1`,
   `proposition_14_8` (proved from `corollary_14_1`).
17. **Prop 14.9, p. 539 — false as stated.** Printed: with the
   barrier (z̄⁺ → ∞) the unique stationary distribution is exact Pareto 1 − ε/y. True: the exact
   Pareto ccdf is not a stationary solution of the barrier balance for any density and any
   re-injection flux J: on (ε, λε) J would have to equal (g+a+b)ε/y − (a+b), not constant in y; on
   [λε, κε) the jump flux falls short of the drift flux by b(κε/y − 1) > 0 (b > 0). It does balance
   on the tail y ≥ κε. Corrected statement proved: any stationary solution whose tail is a power law
   has exponent exactly 1. On [λε, κε) the drift exceeds the jumps; on (ε, λε) the jumps exceed the
   drift (with J = g). Lean: `proposition_14_9_printed_false`, `firmSize_pareto_gap_imbalance`;
   corrected `proposition_14_9`, `firmSize_pareto_tail_balance`. Also the proof writes "z̄⁺ = z*"
   for z̄* = z* (typo, not formalised).
18. **(14.80), p. 542 — assumptions on Φ inconsistent.** Printed: Φ′ > 0, Φ″ < 0 and Φ′(h) = 0 for
   h ≥ h̄. True: Φ′ > 0 contradicts Φ′(h̄) = 0, and Φ″ < 0 contradicts Φ′ ≡ 0 on [h̄, ∞). Intended:
   Φ′ > 0, Φ″ < 0 on (0, h̄). Lean: `equation_14_80_printed_false`,
   `equation_14_80_concavity_printed_false`.
19. **p. 547 (after (14.99)) — "G strictly concave".** True: G = Φ⁻¹ is strictly convex (as stated
    on
   p. 542). Lean: `equation_14_81` (inverse of a strictly increasing strictly concave Φ is strictly
   convex), counterexample `equation_14_97_concave_printed_false` (Φ = √·, G = z²).
20. **(14.102), p. 547 — missing factor.** Printed 2z₀μ₀ = z₋₁ + κ; true
   2z₀μ₀ = (1 − μ₀)(z₋₁ + κ) (entry into 0 comes only from states n ≥ 1). It follows from
   (14.100)–(14.101) and finite support; the printed version together with (14.100)–(14.101) has no
   solution when z₋₁ + κ > 0. Lean: `equation_14_102`; `equation_14_102_printed_false`.
21. **Prop 14.13, (14.107), p. 550 — index slip.**
   z_{n+1} ≤ zₙ needs D_{n+1} < Dₙ with Dₙ = v_{n+1} − vₙ (the increment the policy zₙ responds to),
   i.e. δ_{n+2} < δ_{n+1} in the book's δₙ = vₙ − v_{n−1}; (14.107) writes δ_{n+1} < δₙ. With the
   correct index the book's difference argument (states m, m+1, m+2, m ≥ 1, all leader states)
   covers every n ≥ 1, including z₂ ≤ z₁; no use of (14.95) is needed. The case n = 1 is covered,
   despite appearances from the misindexed (14.107). Lean: `stepByStep_second_diff`,
   `stepByStep_increments_decreasing`, `proposition_14_13`.
22. **Prop 14.13 / Ex 14.30, p. 550; Ex 14.30, p. 561 — "z₀* > z₁*" false as stated.** In the no-R&D
    steady state
   (λ = 2, ρ = κ = 1, G(z) = z + z², ω = 1) z₀* = z₁* = 0. True: z₁* ≤ z₀* always, strictly iff z₀*
   > 0 (proof compares (14.95) with the leader equations at n = 1, 2). Lean:
   `exercise_14_30_printed_false` (via `stepByStep_instance_zero`); corrected `exercise_14_30`.
23. **Ex 14.31, p. 561 — impossible hypothesis.** Printed G′(0) < (1 − λ)/ρ < 0, impossible since
   G′(0) > 0. **Choice:** read 1 − λ⁻¹ (the profit of a one-step lead) for 1 − λ. The two conditions
   are meant to keep followers from doing R&D at κ = 0; part (1) is stated with z₋₁* = 0 as the
   hypothesis: then every stationary distribution has zero growth. (2): with κ > 0, μ₀ > 0 and g > 0
   whenever z₀ > 0. Lean: `exercise_14_31_printed_false`, `exercise_14_31_1` (+
   `exercise_14_31_1_instance`), `exercise_14_31_2`.
   With 1 − λ⁻¹ in place of 1 − λ, part (1) is still false: if κ = 0 and G′(0) < (1 − λ⁻¹)/ρ, every
   steady state has g > 0 and z₋₁ > 0 (`exercise_14_31_1_intended_false`). If followers never do R&D,
   gaps only widen and there is no steady state (`stepByStepK0_not_exists`, under a version of the
   exercise's second condition that is uniform in ω). A steady state with z₋₁ = 0 exists if and only
   if (1 − λ⁻¹)/ρ ≤ G′(0) (`exercise_14_31_1_corrected`).

## Departures (modelling choices)

### §14.1

* The equilibrium is formalised per unit of quality, with the static allocation substituted and a
  common replacement rate `z` (derived for lines on which free entry binds:
  `qualityLadder_common_rate`); `r`, `z` are continuous; R&D spending is `Z = zQ/η`; the value is
  the present value (14.12) at discount `r + z` (as a limit of truncated integrals).
* Aggregate quality is the expected quality of one line (programme decision 6); the continuum exact
  LLN is the Prop `qualityLadder_ExactLLN` with a deterministic instance, plus a proved strong law
  for countably many i.i.d. lines. **The general continuum LLN is deferred.**
* Household optimality is catching-up optimality (Ch 8 `HouseholdOptimal`), `θ ≠ 1` for the CRRA
  form; the drastic condition (14.5) is not a hypothesis of Props 14.1–14.2 (it only justifies the
  monopoly price (14.6)).
* Ex 14.2 uses MWG's Bertrand demand class (with a choke price); the book's iso-elastic demand is
  not in that class. Only the zero post-copying profit is used.

### §§14.2–14.3.4: hypotheses with proved instances

- `incumbentEntrant_Inada` (14.33): instance `incumbentEntrant_Inada_rpow` (`Bz^{−α}`, `0<α<1`).
- `incumbentEntrant_continuumLLN` (exact continuum LLN, programme decision 6): instance
  `incumbentEntrant_continuumLLN_instance`; general LLN over a continuum of independent lines
  deferred (no Fubini-extension LLN in Mathlib).
- `incumbentEntrant_crossSection`: instance `incumbentEntrant_crossSection_instance`.
- `exercise_14_20_2` hypotheses: instance `exercise_14_20_2_instance`.

### §§14.3.5–14.4

- §14.3.5 is formalised through the stationary **balance equations** (programme decision 6 (i)): G
  is a C¹ ccdf with density f, a = φz*, b = ẑ*η(ẑ*), g = a(λ−1) + b(κ−1). The probabilistic
  statement "G is the stationary law of the jump process (14.67)" is not formalised; the barrier
  model's existence is the hypothesis `firmSize_BarrierStationaryExists`, whose only proved instance
  is the degenerate a = b = 0 one (no explicit stationary solution of the delay equation is known
  for a + b > 0). Existence for a + b > 0 (positive recurrence) and the asymptotic Pareto-1 tail
  (Kesten–Goldie type) are deferred.
- §14.4: R&D rates range over [0, ∞) (the book's upper bound z̄ is "not essential"); labour market
  with ω > 0 and equality; the gap distribution has a finite support bound N in Definition 14.1
  (justified by Prop 14.12 and `stepByStep_stationaryDist_existsUnique`). Bellman equations are "ρv
  = F(z*) and z* maximises F over z ≥ 0". Bounded values (finite NPVs, p. 546) are part of
  Definition 14.1.
- Prop 14.12 and the 1/ρ bound of Prop 14.11 use ω > 0 and G(z) ≥ γz (γ > 0; from G(0) = 0, G′(0) >
  0 and convexity). Prop 14.13 strictness uses differentiability of G on (0, ∞) and z₀ ≥ z₋₁ uses
  strict convexity.
- Prop 14.10: the "exact LLN over industries" is not formalised; `proposition_14_10` proves that,
  given (14.91) with constant ω and μ, Y grows at the rate of Q, so at (14.104) when ln Q grows at
  the mean-field innovation rate.
- (14.78) uses MWG's tie rule in favour of the low-cost firm (with equal splitting no pure
  equilibrium exists in continuous prices, MWG Ex 12.C.4(a)).

(i) firm-size: balance equations, χ-roots, Cor 14.1 (nonexistence, full analytic proof),
exact-Pareto refutation, Pareto-tail exponent theorem — done; probabilistic link and barrier
existence deferred (hypothesis + degenerate instance). (ii) gap distribution: fully proved
(existence, uniqueness, explicit formula, corrected (14.102)). (iii) MPE existence: proved in Phase 2,
`stepByStep_steadyStateExists_holds` (Kakutani on a finite-dimensional system; gaps beyond a fixed
`N` do no R&D), under κ > 0, G convex and continuous on [0, ∞), G(0) = 0,
G(z) ≥ γz with γ > 0 and G superlinear; solved instances kept (n* = 1, g = log 2/15; zero R&D).
The theorem does not claim positive growth. A zero-growth steady state exists if and only if
1 − λ⁻¹ ≤ (ρ + κ)G′(0) (`stepByStepK0_zero_growth_iff`); otherwise every steady state grows
(`stepByStepK0_positive_growth`).

κ = 0, which the book allows (`StepByStepNoExpiry`, `StepByStepNoExpiryExistence`): the conditions
above no longer suffice (`stepByStep_steadyStateExists_printed_false`; the same economy has a steady
state for every κ > 0, `stepByStepK0_cex_discontinuity`). Existence holds if also
`(G′(0) + δ)x ≤ xG′(x) − G(x)` for large `x` and some `δ > 0`
(`stepByStep_steadyStateExists_noExpiry`), which quadratic costs satisfy. Between these two cases
existence is open. The book bounds the innovation rate (`z < z̄`); that version is not formalised and
is not refuted by the counterexample, which has G finite on [0, ∞).

## Not formalised and limitations

* Continuum exact LLN for "Q nonstochastic" (deferred, decision 6).
* Ex 14.11 (durable machines) — new model.
* Full equilibrium (existence/uniqueness) for the variants of Exs 14.5, 14.8, 14.10, 14.12, 14.14
  beyond the BGP algebra (14.14(4) is covered via `proposition_14_2` with `E[λ]`).
* Compound-Poisson expected quality for random steps (Ex 14.14) — only the aggregate law is used.
* `AKMMContinuousTime.Poisson` is not used; Mathlib's `poissonMeasure` and AKMM's
  `quality_single_ladder` are used instead.
- Prop 14.6, Case 2 (dynamics when (14.46) fails somewhere): the text's instability argument is
  heuristic; formalised only its algebraic steps and the corrected stationarity condition.
- Linearity of `V` in `q` on the BGP from HJB + free entry (proof gap, Correction 11): open.
- Ex 14.18, Ex 14.20(3), Ex 14.23(1) optimality, Ex 14.24(1) uniqueness and (2)–(5), Ex 14.13(2),
  "explain" parts: see the rows above.
- Ex 14.17 uses a stated reading of an under-specified exercise (one research firm per period, one-
  period monopoly, wage `βq/(1−β)`); stated in the module docstring.
