# Corrections and departures: Acemoglu Chapter 9

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 9, "Growth with Overlapping Generations", MS pp. 345–381 ("MS
p." = the manuscript's printed page). Lean names are relative to `Acemoglu.OverlappingGenerations`.
Every book item is located in the [source map](source-map.md).

## Corrections

1. **Exercise 9.1, MS p. 377 (false as stated if read as including prices).** Printed: the
   equilibrium of Proposition 9.1 is the unique competitive equilibrium. True: the *allocation*
   (no trade) is the unique equilibrium allocation, but the price vector is not unique: the
   equilibrium price vectors are exactly the positive non-decreasing sequences with `p₀ = 1`.
   Corrected: `exercise_9_1`, `exercise_9_1_prices`. Counterexample: `p_j = j + 1`,
   `exercise_9_1_price_not_unique`.
2. **Hint to Exercise 9.1, MS p. 377 (false).** Printed: "there cannot be any equilibrium with
   `p_j > p_{j−1}`", then "even if `p₀ > p₁` ...". The inequalities are reversed: equilibria
   with `p_{j+1} > p_j` exist, and `p_{j+1} < p_j` is impossible (household `j` would buy good
   `j + 1`). Corrected: `exercise_9_1` (`p_j ≤ p_{j+1}`). Counterexample:
   `exercise_9_1_hint_printed_false`.
3. **Proof of Proposition 9.3, MS p. 348 (misprint).** Household 0's budget is printed
   `c_0^0 + c_1^1 ≤ 2`; it is `c_0^0 + c_1^0 ≤ 2`. Lean: `proposition_9_3` (noted in its
   docstring; no false statement to refute).
4. **Proposition 9.4, MS p. 353 (hypothesis not needed; a strengthening, not an error).** The
   restriction `θ ≥ 1` is unnecessary: (9.15) is `k^{1−α} + Dk^{(1−α)/θ} = (1−α)/(1+n)` and the
   left side of (9.17) is `k′ + Dk′^{(1−α+αθ)/θ}`, with positive exponents for every `θ > 0`.
   So the map is increasing, above the diagonal exactly below `k*`, and every path converges
   monotonically for every `θ > 0`. Lean: `proposition_9_4_all_theta`,
   `proposition_9_4_monotone`; the printed version is `proposition_9_4`.
5. **Exercise 9.6, MS p. 377 (departure, not an error).** With Hicks-neutral `Y = AK^αL^{1−α}`,
   capital per effective worker `K/(AL)` is not stationary (its law involves `A(t)^α`). The
   stationary variable is `k̂ = K/(A^{1/(1−α)}L)`, with
   `k̂(t+1) = β(1−α)k̂^α/((1+β)(1+n)(1+g)^{1/(1−α)})`. Lean: `exercise_9_6_law`.

Findings (not printed errors):
* Exercise 9.2 (2): every equilibrium has no trade (`exercise_9_2_noTrade`). No trade is an
  equilibrium iff `u(1 − (p_{i+1}/p_i)c) + βu(c) ≤ u(1) + βu(0)` along each budget line
  (`exercise_9_2_prices`). With an Inada-type `u` (`√`) **no competitive equilibrium exists**
  (`exercise_9_2_sqrt_no_equilibrium`). With `u(c) = c` they exist iff `p_{j+1} ≥ βp_j`,
  including `p_j = β^j` with `Σ p_j < ∞` (`exercise_9_2_linear`, `exercise_9_2_linear_example`).
* Reuse note: LeanEconomics `exists_unique_steadyState` does not apply to (9.16). Its map
  has no population growth `n`, and rescaling `A` cannot absorb `n`. Uniqueness of `k*` and `R*`
  is proved directly here (`equation_9_15_unique`, `equation_9_16_unique`). LeanEconomics'
  `diamondRatio_strictAntiOn` is reused in Exercise 9.3, where dividing by `1 + n` does not
  change the strict monotonicity of the ratio.
* Exercise 9.7: CES with `σ < 1` (Miao `ex_16_5_b_two`) has two steady states, but it violates
  the Inada conditions (Assumption 2). The example used here is
  `f(k) = 24k/(1+k) + √k/2`, which satisfies them (`exercise_9_7_technology`), and has three steady
  states for `β = 1/2`, `n = 0`. Assumptions 1–2 are stated in intensive form (`f(0) = 0`,
  strictly increasing, strictly concave, `f′ > 0`, positive wage, `f′(0+) = ∞`, `f′(∞) = 0`).
6. **§9.4, MS p. 357, `Δc(t)` for `t > T`.** Printed: `Δc(t) = −(f′(k* − Δk) − (1+n))Δk`.
   True: the change of the perturbation is exactly `(1+n)Δk − [f(k*) − f(k* − Δk)]`. By concavity
   this is `≥` the printed value, and under strict concavity it is strictly larger, so the printed
   value is never exact. Positivity for every `0 < Δk ≤ k* − k_gold` uses only the chord slope.
   Proposition 9.6 still holds. Lean: `proposition_9_6` (exact), `overaccum_delta_c_pos`,
   `overaccum_delta_c_ge_printed`; refutation `proposition_9_6_delta_c_printed_false`.
7. **(9.36) and (9.37), MS pp. 367–368, interest-rate index.** Printed:
   `u′(c(t|τ)) = β[(1 + r(t+1))(1−ν) + ν]u′(c(t+1|τ))`. With the printed budget (9.32)/(9.35),
   `a(t+1) = (1 + r(t+1) + ν/(1−ν))a(t) − c(t) + w(t)`, consumption at `t` lowers `a(t+1)`, which
   earns `1 + r(t+2)`. The true Euler equation is therefore
   `u′(c(t)) = β[(1 + r(t+2))(1−ν) + ν]u′(c(t+1))`, and the same index applies in (9.37). The
   printed form holds iff `r(t+1) = r(t+2)`. Lean: `equation_9_36` (corrected, proved as a
   necessary condition via a two-period variation), `equation_9_37`; refutation in conditional
   form `equation_9_36_printed_iff`. There is no unconditional counterexample: it would need an
   optimal plan with a time-varying `r` for an infinite-horizon problem.
   **Which line is wrong.** One might instead blame `r(t+1) = f′(k(t)) − δ` on p. 366, but that formula is the book's own convention, (6.39) in Ch. 6: the return
   on capital rented at `t`, paid in date-`t+1` goods. It also matches the budget (9.32). Under
   that convention the line at fault is (9.36), whose return should be `r(t+2) = f′(k(t+1)) − δ`;
   this matches the `f′(k(t+1))` of (6.42). Under the other reading, the budget's `w(t)`,
   `c(t)` would have to be dated `t+1`. Either way (9.32) and (9.36) cannot both hold as printed.
   Ch. 6 has the same mismatch between (6.40) and (6.41); see Chapter 6's corrections.
8. **Exercise 9.11, MS p. 378, missing hypothesis.** Printed: no funded program with `s ≥ 0`
   imposed can Pareto-improve. Proved under the added hypothesis that saving `s(w, R)` is
   nondecreasing in `R` (`s_R ≥ 0`; CRRA with `θ ≤ 1`, in particular log). This hypothesis also
   makes the temporary equilibrium unique. Without it, the no-SS economy can have several
   equilibria from the same `k(0)`, and a funded program (even `d = 0`) can select a different
   one, so the claim, read as a comparison with a given equilibrium, needs uniqueness at least.
   No Lean counterexample: building a multiple-equilibrium economy with a Pareto ranking is not
   cheap. Lean: `exercise_9_11`, `socsec_funded_path_eq`.
9. **Proposition 9.8, MS p. 360, scope.** Not an error, but an imprecision. "From any date `t`" is
   read as an unannounced introduction at `t`. If `d(T)` were announced in advance, generation
   `T−1` would change its saving and `k(T)` would differ. Our construction has `d(0) > 0`, but for
   general `u` the later payments `d(t) = c₂/(1+n) − (1+n)k_gold` may have either sign (so the
   scheme may involve transfers to the young). In the canonical log/Cobb–Douglas case every
   `d(t) > 0` (`exercise_9_8_4`). Lean: `proposition_9_8`.
10. **MS p. 361: "(see Exercise ??)".** A broken cross-reference, probably to Exercise 9.17 or
   9.19 (general utility). No Lean content.
11. **Exercise 9.9 (no error; a modelling choice to record).** "Work in both periods" is read
   as one unit of labour in each period of life at the market wage, so `L(t) = N(t) + N(t−1)`
   and capital per worker is `s/(2+n)`. Saving may be negative for some prices; in equilibrium
   it equals `(2+n)k(t+1) > 0`. Overaccumulation is harder than in Exercise 9.8, where the
   condition is `α < β/(1+2β)`. It needs `α(2+n)(1+β) + 1 − α < (1+n)β(1−α)`, impossible when
   `β(1+n) ≤ 1` (e.g. `n = 0`).
12. **Exercise 9.31 (no error; formalisation notes).** For infinitely lived agents the
   equilibrium is described by the budget, the Euler equation and the transversality condition;
   that these conditions are sufficient is the Ch. 6 theorem, which is not re-proved here. The
   explicit path is shown to satisfy them. Uniqueness among such paths is not formalised; it
   would follow from the saving-ratio map `x′ = a + σ − aσ/x`, whose other fixed point violates
   the transversality condition. With full depreciation and `Y = AK^{1−α}` (labour fixed at 1)
   this is not an AK model, so there is no growth effect; `τ` acts through the level of `k*`.
   The theorems hold for any `τ < 1` (a subsidy if `τ < 0`).
13. **(9.40), p. 368, and Ex 9.23 (1), p. 379.** Printed
   `L(t|τ) = e^{−ν(t−τ)+(n−ν)τ}` and initial cohort size `e^{(n−ν)τ}`. Births are `nL(τ)`, so
   `L(t|τ) = n e^{−ν(t−τ)+(n−ν)τ}`; the printed density integrates to `L(t)/n`.
   Corrected: `equation_9_40`, `exercise_9_23_1`, `exercise_9_23_3`; counterexamples:
   `equation_9_40_printed_false`, `exercise_9_23_1_printed_false`
   (`equation_9_40_printed_integral` gives `L(t)/n`).
14. **(9.45) and ω(t), p. 370; (9.52), p. 374.** The exponents
   `−(r̄+ν)` lack the elapsed time. With the printed TVC the optimal plan of a stationary economy
   (`r ≡ ρ`, `w ≡ 1`, `a ≡ 1`) is rejected, and the printed ω diverges. Corrected forms:
   `blanchard_discount`, `blanchard_humanWealth`, `exercise_9_24`, `equation_9_46`,
   `blanchard_humanWealthCohort`, `equation_9_52`. Counterexamples: `equation_9_45_printed_false`,
   `blanchard_humanWealth_printed_not_integrable`.
15. **(9.53), p. 374.** Printed `… − δ − ρ − ζ − …`; the aggregation
   gives `+ζ`: `ċ/c = f'(k) − δ − ρ + ζ − (ρ+ν)(n+ζ)k/c`, with `k` per effective worker (effective
   labour per head is `n/(n+ζ)`, `blanchard_effective_labour`). Corrected: `equation_9_53`.
   Counterexample: `equation_9_53_printed_false` (+ `equation_9_53_printed_false_instance`);
   with the printed sign every steady state is below `k_mgr` (`equation_9_53_printed_below_mgr`),
   which contradicts the text's next sentence.
16. **NEW — (9.51), p. 372.** Printed: "the second equation pins down a unique positive level of
   steady-state capital-labor ratio". False: for `f = √k`, `ρ = ν = 1/100`, `n = 1/20`,
   `δ = 1/10`, (9.51) has the roots `625/36 < k_mgr` and `625/9 > k_mgr` (at the latter
   `c = f(k) − mk < 0`; the monotonicity argument fails because `f'(k) − δ − ρ` changes sign).
   True: exactly one root in `(0, k_mgr)`, i.e. exactly one steady state with `c* > 0`
   (`equation_9_51`, `proposition_9_10_steady_state`). Counterexample: `equation_9_51_printed_false`.
17. **NEW — "Naturally, k_mgr itself is less than k_gold" (p. 372), "there is always
   underaccumulation" (p. 372) / "there is no overaccumulation" (p. 373).** `k_mgr < k_gold` iff
   `ρ > n − ν`, which §9.8 never assumes. With `ρ < n − ν` the steady state can exceed `k_gold`:
   in the same square-root economy `k* = 625/36 > k_gold = 625/49` (and `k_mgr = 2500/121 >
   k_gold`). Corrected (under `ρ ≥ n − ν`): `blanchard_below_kgold`. Counterexamples:
   `blanchard_kmgr_lt_kgold_printed_false`, `blanchard_no_overaccumulation_printed_false`.
   (`k* < k_mgr`, the statement of Prop 9.10, is true: `proposition_9_10_below_mgr`.)
18. **Ex 9.30 (1), p. 380.** `n = 0` contradicts `n > ν`;
   worse, with `n = 0` there are no births, so the cohort structure (9.40) is empty
   (`exercise_9_30_no_births`) and (9.53) does not apply (the aggregation factor `n/(n+ζ)` is 0).
   Under the consistent reading (no births, all agents alike) consumption per effective unit grows
   at `r − ρ + ζ`, the steady state has `f'(k*) = ρ + δ − ζ` and the golden rule (effective labour
   shrinking at `ν + ζ`) is `f'(k_gold) = δ − ν − ζ`;
   hence `k* < k_gold`: `exercise_9_30_1`.
19. **NEW — Ex 9.30 (2), p. 380 (and the text's "for ζ sufficiently large, k* can exceed …",
   p. 374).** Overaccumulation for large ζ needs `f(k_gold)/k_gold − (n − ν + δ) > ρ + ν` (here
   `ν = 0`: `> ρ`). True version: `exercise_9_28_2`, `exercise_9_30_2`. If the inequality fails
   (`≤ ρ`, ν = 0) no ζ ≥ 0 gives `k* ≥ k_gold`: `exercise_9_30_2_converse`. The exercise as
   stated (for every economy) is false: `exercise_9_30_2_printed_false` (square-root economy,
   `ρ = 1/5`, `n = δ = 1/20`). Ex 9.28 (2) says "can exceed", which is true for some economies:
   `exercise_9_28_2_instance` (one with `ρ ≥ n − ν`, so the overaccumulation is due to ζ).
20. Minor: (9.43) with declining labour (p. 374) holds with `k` per *effective* worker (or per
   head with a renormalised technology); per head and unnormalised it does not.

## Proposition 9.10: what is proved and what is missing

Proved (`proposition_9_10`): for a `BlanchardTechnology` with `f'` continuously differentiable,
`ρ, ν > 0`, `n > ν`, `δ ≥ 0`, the steady state `(k*, c*)`, and every `k(0) > 0`, there exist
paths `k, c` on `[0, ∞)` with `k, c > 0`, satisfying (9.43) and (9.49) (in the form
`ċ = (f'(k) − δ − ρ)c − (ρ+ν)nk`), converging to `(k*, c*)`, with both strictly increasing if
`k(0) < k*` and both strictly decreasing if `k(0) > k*`. This is a full global existence and
monotone-convergence theorem, not a local one; Ex 9.26 gives the local saddle structure separately.

Method: coordinates `(k, p = M − c)` make the system cooperative; clip to a box to get a bounded
Lipschitz cooperative field; EG's connected-shooting theorem gives an initial `p` whose trajectory
avoids both escape quadrants; the shooting endpoints are chosen inside the box (lower branch:
`p = p*` enters the lower quadrant at once, `p = p_h` enters the upper quadrant by a drift
argument; upper branch: `p = 0` enters the lower quadrant by an explicit quantitative estimate
with `M` large, `p = p*` enters the upper quadrant at once). New velocity lemmas (the `ċ = 0` locus
is not vertical, so EG's Cass lemmas do not apply) show the avoiding trajectory is strictly
monotone, hence stays in the box, solves the true system, converges, and its limit is the unique
steady state.

Missing: **uniqueness of the stable arm** — that every other `c(0)` gives a path that does not
converge (the book: violates feasibility or the TVC). An argument that would work: two convergent
paths from the same `k(0) < k*` are both avoiding, hence strictly monotone; written as graphs
`c = φᵢ(k)` on `[k(0), k*)`, `φᵢ' = H(k, φᵢ)` with `∂H/∂c = ((f'−d)F(k) − Ak)/(F − c)² > 0`
below `k*`, so `φ₂ − φ₁` is positive and increasing, contradicting `φᵢ → c*`. Formalising it needs
the inverse-function reparametrisation by `k` and ODE uniqueness; not done. The TVC (9.45) for
the aggregate path and the "feasibility violated above the arm" claims are not formalised.

## Not formalised and limitations

* Exercise 9.2 (3)–(4): characterising all Pareto optima of the β-weighted Shell economy, and
  their decentralisation, is open-ended. Not formalised.
* "Provide an intuition" (Exercise 9.6 (4)) and the figures, beyond their mathematical content.
- Planner-path convergence to `k^S` (§9.4): needs existence of a planner optimum and a turnpike
  argument. The FOC theorems are necessary conditions for an optimum assumed to exist; no
  existence theorem for that optimum is proved.
- Exercise 9.12 (national debt): needs a gradual transition (see the source map).
- Exercises 9.17 and 9.19: open-ended "characterise / determine conditions" with no target
  statement.
- Exercise 9.22*: cohort aggregation in discrete perpetual youth. Definition 9.3 is formalised
  only on the household side.
- Exercise 9.8(3): empirical.
* Uniqueness of the saddle path (above); TVC/feasibility of off-arm paths.
* Necessity of the Euler equation (9.44) (no Pontryagin maximum principle in the programme);
  only sufficiency (`blanchard_household_optimal`) and the derivation from the Hamiltonian
  conditions (`equation_9_44`).
* The Leibniz/Fubini aggregate-asset theorem takes integrability of the cohort saving on
  `{τ < s ≤ t}` and continuity of the aggregate as hypotheses (non-vacuity:
  `blanchard_aggregate_assets_instance`); it is not instantiated with the equilibrium cohorts
  generated by `equation_9_46_all`.
* Ex 9.27: effects on `c*`; Ex 9.28 (2), 9.29: "intuition"/"interpret" parts; Fig. 9.3 curvature
  of the loci.
* `exercise_9_26` is stated with scalars `f(k*), f'(k*), f''(k*)` (with `f'' ≤ 0`,
  `f'(k*) < f(k*)/k*`), not tied to `BlanchardTechnology` (which has no second derivative).
