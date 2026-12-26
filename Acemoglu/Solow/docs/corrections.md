# Corrections and departures: Acemoglu Chapter 2

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 2, "The Solow Growth Model", MS pp. 31–85 ("MS p." = the
manuscript's printed page). Lean names are relative to `Acemoglu.Solow`. Every book item is located
in the [source map](source-map.md).

**Numbering.** Proposition numbers agree with the printed 2009 book, which EconomicGrowth's
`SolowSwan` source maps cite; pages and equation numbers differ (printed = MS − 7 to 9 pages;
printed equation (2.n+1) = MS (2.n)). In this manuscript Uzawa's theorem is **Theorem 2.7** and
Theorem 2.6 is the scalar global-stability result; EconomicGrowth's `Uzawa` project calls Uzawa's
theorem 2.6.

## Corrections

1. **Proposition 2.3, proof (MS p. 48).** Printed: `∂k*/∂s = δ(k*)²/(a s² w*)`, `w* = f(k*) − k* f'(k*)`.
   True: `δ(k*)²/(s² w*)` (equivalently `δ(k*)²/(a s² w̃*)` with `w̃` from `f̃`). The printed value is the
   true one divided by `a`, so it is wrong for every `a ≠ 1`.
   Lean: `proposition_2_3_saving` (corrected); `proposition_2_3_printed_ne` (wrong for all `a ≠ 1`),
   `proposition_2_3_printed_false` (`f̃ = √k`, `a = 2`, `s = δ = 1/2`).
2. **Proposition 2.5 (MS p. 53), missing hypothesis `δ ≤ 1`.** The proof's first step, "`g'(k) > 0` for all
   `k`", needs `δ ≤ 1`. Without it the proposition is false.
   Lean: `proposition_2_5` (with `δ ≤ 1`); `proposition_2_5_proof_printed_false` (`f = √k`, `s = 1/2`, `δ = 3`:
   `g'(1) = −7/4`); `proposition_2_5_printed_false` (same data, `k(0) = 4`: path `4, −7, 14`, neither monotone).
3. **Corollary 2.1, global part, proof (MS p. 53).** The proof stops at `|x(t+1) − x*| < |x(t) − x*|`.
   That does not give `x(t) → x*` without more work (compactness plus continuity of `g`). The statement is
   true.
   Lean: `corollary_2_1_global` via `stability_global_of_dist_lt`. `corollary_2_1_printed_proof_gap` shows the
   inequality alone is not enough: a discontinuous map with `|g(x)| < |x|` for all `x ≠ 0` has an orbit
   tending to `1`.
4. **Assumption 1 / Definition 2.1 (MS p. 35), `A ∈ ℝ₊` (minor).** With `A = 0` Cobb–Douglas has `F_K = 0`, so
   Example 2.1's claim that it satisfies Assumption 1 needs `A > 0`. We read `ℝ₊` as `(0, ∞)` for `A` and `λ`.
   Lean: `example_2_1_A_zero`; `assumption_1` quantifies over `A > 0`.
5. **Proposition 2.5, proof (MS p. 53), attribution (minor).** "`f(0) ≥ 0` from Assumption 2". In fact it comes
   from `F : ℝ³₊ → ℝ₊` (Assumption 1). This is not an error of substance; no Lean item.
6. **Proposition 2.5's "globally asymptotically stable" (MS p. 53) vs Definition 2.4 (MS p. 51) (imprecise).**
   Definition 2.4 asks for convergence from every `x(0) ∈ ℝⁿ`, while Prop 2.5 concerns `k(0) > 0`. With
   `f(0) = 0`, `k = 0` is a second steady state. We state Prop 2.5 for `k(0) > 0`
   (`proposition_2_5`), and for `k(0) ≥ 0` when `f(0) > 0` (`proposition_2_5_f0_pos`).
7. **Corollary 2.2 (MS p. 60), misprint.** Printed: "linear difference equation `ẋ(t) = a x(t)`".
   True: it is a differential equation; `x(t) → 0` for `a < 0` (any solution on `[0, ∞)`).
   Lean: `corollary_2_2_linear`. (No counterexample needed.)
8. **Theorem 2.6 / Proposition 2.9 (MS p. 60), missing hypothesis.**
   Printed: Prop 2.9 follows from Theorem 2.6, which needs a function on ℝ with a unique zero; but
   `s f(k) - (n+δ)k` vanishes at `0` and `k*`. True: Theorem 2.6 holds on any interval
   (`theorem_2_6_on`) and gives Prop 2.9 on `(0, ∞)`. Lean: `theorem_2_6_on`,
   `proposition_2_9_via_theorem_2_6`; the two zeros: `theorem_2_6_needs_restriction`.
9. **Example 2.2 closed form (MS p. 62), misprint.** Printed
   `[k(0)^{1-α} - sA/δ]`; true `[k(0)^{1-α} - sA/(n+δ)]`. Lean: `example_2_2`;
   counterexample `example_2_2_printed_false` (`s = A = 1`, `α = 1/2`, `n = δ = 1`, `k(0) = 1`:
   printed value at `t = 0` is `1/4`).
10. **Example 2.2 "`k*` increasing in `α`" (MS p. 62), missing hypothesis.** True iff `sA > n + δ` (decreasing if `sA < n + δ`). Lean: `example_2_2_alpha`;
   counterexample `example_2_2_alpha_printed_false` (`s = A = 1`, `n + δ = 2`).
11. **Example 2.3 Leontief limit (MS p. 63), false.** Printed: as
   `σ → 0` the CES function tends to `A_H min{γ A_K K; (1-γ) A_L L}`. True: the limit is
   `A_H min{A_K K, A_L L}` (the weights `γ^{1/ρ} → 1`). Lean: `example_2_3_limit_zero`;
   counterexample `example_2_3_leontief_printed_false` (all inputs 1, `γ = 1/2`: CES ≡ 1, printed
   limit 1/2). Exercise 2.16(4) uses the weighted Leontief function as its own definition, which is
   harmless there (`exercise_2_16_4` uses it as stated).
12. **Exercise 2.2(2)–(3) (MS p. 80), false.** "Three steady states" is
   false for e.g. `s = 1/2`, `n + δ = 1` (only `0` and one stock above `3`):
   `exercise_2_2_2_printed_false`. For `s = 1`, `n+δ = 1/10` there are three positive steady states
   and `g'` has signs `(+, −, +)` there and `−` at `0`: exactly one positive steady state is
   locally stable (plus `k = 0`), the other two repel. Lean: `exercise_2_2_2`,
   `scalarStab_repelling`. The universal negation of the printed part (3) over all parameters is not
   formalised (it needs the count "at most three positive roots" plus instability for every
   parameter value); the instance shows the printed classification is wrong.
13. **Exercise 2.14(2) (MS p. 83), false.** Printed `A - n - δ = 1`;
   true `A - n - δ = -1` (map `k ↦ b - k`); with `+1` the stock rises by `b` each period. Lean:
   `exercise_2_14_2`; counterexample `exercise_2_14_2_printed_false`. Also part (6) refers to
   "part 6" for part 5 (not formalised).
14. **Exercise 2.17(1) (MS p. 84), false.** The printed solution
   satisfies `y = α⁻¹ (y - k y')^{σ}`, not `y = α (y - k y')^{-σ}`. Lean: `exercise_2_17`;
   counterexample `exercise_2_17_printed_false` (`α = c₀ = k = 1`, `σ = 2`: `4 ≠ 1/4`).
15. **Proposition 2.8 (MS p. 59), minor.** The parameter list says "`a`, `s` and `δ`", omitting `n`.
   `proposition_2_8` includes all four. Not a separate theorem.
16. **Fig. 2.10 (MS p. 65), minor.** Label `(A−δ−n)k` should be `(sA−δ−n)k` (and the axes are
    labelled `k(t+1)` in a continuous-time section). Figure: not formalised.
17. **Theorem 2.7 (MS pp. 69–70), missing hypotheses.** Printed: only `g_K + δ > 0`; the proof
   divides by `K(τ)` and `C(τ)` and argues that `Y(τ) = C(τ)` contradicts `g_K + δ > 0` (true only
   if `K(τ) > 0`). True: with `K(τ) > 0` and `C(τ) > 0` both parts hold (`theorem_2_7`, from
   EconomicGrowth's on-path theorem). With growth rates written `Ẋ = g X` (the form the proof uses
   via `X(t) = e^{g(t−τ)} X(τ)`), the printed statement is false: `K ≡ 0`, `Y = C = e^{2t}`,
   `F(K,L,a) = aL`, `Ã = e^{2t}`, `g_K = 1`, `δ = 0` gives `g_Y = 2 ≠ g_K`
   (`theorem_2_7_printed_false`); `C ≡ 0` makes `g_C` arbitrary
   (`theorem_2_7_consumption_rate_printed_false`). Remark: if one reads `Ẋ/X = g` literally
   (forcing `Y, K, C ≠ 0`), part (1) is in fact true (three nonzero exponentials summing to zero
   must share rates), and `K > 0` is implicit in `F`'s domain; so the defect is the proof's
   silent use of positivity rather than a false conclusion under that reading. Also, the theorem
   speaks of an "asymptotic path", but the proof (and our formalisation) uses exact constant
   rates after some finite `τ`; a genuinely asymptotic version (rates converging) is not proved.
18. **Corollary 2.4 (MS p. 72), missing hypothesis, false as printed.** Printed: under Theorem
   2.7's conditions, with competitive factor markets, shares converge. The proof differentiates
   `F̃(K, A L)` in `K`, but Theorem 2.7 gives the representation only along the path. True: if
   `F(·, ·, Ã(t)) = G(·, A(t)·)` on a neighbourhood of the path inputs (in `K` and in `L`), with
   `G` of constant returns, both competitive shares are constant after `τ` (`corollary_2_4`,
   `corollary_2_4_tendsto`). Counterexample to the printed version: `F(K,L,a) = (aK + L)/(1+a)`,
   `Ã(t) = 1 + fract(t)`, `K = L = Y = 1`, `C = δ = 1/2`: every hypothesis of Theorem 2.7 holds
   (`uzawaPath_shareExample`), but the capital share `Ã/(1+Ã)` is `1/2` at integers and `3/5` at
   half-integers, so it has no limit (`corollary_2_4_printed_false`).
19. **Exercise 2.5(1)–(3) (MS p. 81), notation clash** (checked on the rendered page). Printed:
   `C = sY`, `C = (s − λσ)Y`, `I = (1 − s − (1−λ)σ + φσ)Y`, so `s` is the consumption share, while
   `s` is the saving rate everywhere else; both readings together force `s = 1/2`
   (`exercise_2_5_notation_clash`). The formalisation keeps the printed formulas with `s` renamed
   `sc` (`govInvestmentRate`).
20. **Exercise 2.5(3) (MS p. 81), resource constraint violated.** Printed: `Y = C + I + G`
   with `G = σY`, `C = (s−λσ)Y`, `I = (1 − s − (1−λ)σ + φσ)Y`. These sum to `(1 + φσ)Y`
   (`exercise_2_5_resource_printed_false`): the invested part `φG` is counted in both `I` and `G`.
   True: the identity holds with `G` read as government consumption `(1−φ)σY`. The answer to (3)
   (`k*` rises with `σ` iff `φ > 1 − λ`) uses only the investment rate and is unaffected
   (`exercise_2_5_3`, `exercise_2_5_3_converse`).
21. **Exercise 2.20 (MS pp. 84–85), misprint.** Printed: "continuous time" but
   `K(t+1) = (1−δ)K(t) + q(t)I(t)`. True (as formalised): `K̇ = q(t) s Y − δK`. Parts (1)–(3) are
   proved in continuous time (`exercise_2_20_1`–`exercise_2_20_3`); the discrete version is not
   formalised.
22. **Exercise 2.12(2) (MS p. 82), imprecise statement.** Printed: "if `F` is not Cobb–Douglas,
   there is no steady state". Precise version proved (`exercise_2_12_2`): if capital grows
   exponentially, `F(1, ·)` coincides with a power function `c x^β` on the half-line
   `{x₀ e^{μt} : t ≥ 0}` (`μ ≠ 0`) of input ratios the path visits, i.e. `F` is Cobb–Douglas on that
   cone. So "not Cobb–Douglas" must mean "not a power function on any such half-line"; a function
   that is Cobb–Douglas only on a cone still admits a steady state. Same structure for Ex 2.20(1)
   (`exercise_2_20_1`).

## Strengthenings (not errors)

- Theorem 2.3 (`theorem_2_3`) and Theorem 2.5 (`theorem_2_5`) need only differentiability at the
  steady state, not continuous differentiability. Theorems 2.4–2.5 are proved for every real matrix
  whose eigenvalues all have negative real part (`IsHurwitzMatrix`); the Jordan block
  `[[−1, 4], [0, −1]]` is Hurwitz but not dissipative, so they strictly extend Appendix B's
  `section_B_4_local_stability`. Theorem 2.5 also holds with an exponential rate,
  `‖x(t) − x*‖ ≤ C‖x(0) − x*‖e^{−λt}` (`theorem_2_5_exponential`,
  `theorem_2_5_jacobian_exponential`; Banach form `hurwitz_local_stability_exponential`), and in
  Appendix B's inner-product form (`section_B_4_local_stability_hurwitz_matrix`), where the constant
  `C ≥ 1` is unavoidable (`section_B_4_unit_constant_fails_jordan`).
- Corollary 2.1's local part needs no continuity of `g`.
- Exercise 2.6: under weak concavity Proposition 2.2 keeps uniqueness (the Inada condition forces a
  positive wage, so `f(k)/k` is still strictly decreasing), Proposition 2.5 holds with monotone
  convergence and Proposition 2.6 with weak monotonicity (`exercise_2_6_prop_2_5`,
  `exercise_2_6_prop_2_6`).
- The `f(0) ≥ 0` cases that EconomicGrowth's `Technology` excludes are proved for Propositions 2.2,
  2.5, 2.7 and 2.9.

## Not formalised and limitations

- Exercise 2.6, strictness: I did not build a counterexample showing that Prop 2.6's *strict* monotonicity
  can fail under weak concavity. It would need a differentiable, weakly concave Inada function with a linear
  piece, and the piecewise differentiability proofs are tedious. Only the weak version is proved.
- Exercise 2.1 is proved on `K ≥ 0, L > 0`. On the boundary `L = 0`, `F` is not determined by `f` (it would
  need continuity of `F` plus a limit argument).
- Prop 2.4's second-order condition (see table).
- §2.4.1 Δt → 0 heuristic, figures, and discussion parts of exercises (2.2(3) global-stability
  discussion, 2.14(5)–(6), 2.16(4) factor prices/interpretation, 2.17(2)): not formalised.
- Exercise 2.16(2): reduces to Cobb–Douglas (`σ = 1`), covered by Example 2.2; no separate theorem.
- Exercise 2.11: positivity of the capital path is assumed (as part of "admissible path").
- Exercise 2.2: the corrected classification is proved for one parameter instance; a statement for
  all parameters (1 or 3 positive steady states, signs `(+, −, +)`) is not formalised.
- Instability ("repelling") is formalised as: no solution starting in a punctured neighbourhood
  converges to the steady state. This does not assert existence of solutions.
- Exact uniqueness of the concatenated temporary-shock path in §2.7 is not proved (existence and
  its shape are); `path_unique` needs the ODE on all of `[0, ∞)`, which the kinked path violates
  at `t″`.
- Theorem 2.7 is proved for exact constant growth after a finite `τ`, not for growth rates that
  only converge.
- `exercise_2_10_2` assumes the solution `K` stays positive (true for these dynamics, not
  derived here). `exercise_2_12_1` assumes `K > 0` along the path.
- Exercise 2.12(3) and the discussion parts of 2.5, 2.10, 2.20 are not formalised.
- Kaldor facts and Figures 2.11–2.13 not formalised (by instruction).
