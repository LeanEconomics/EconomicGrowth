# Corrections and departures: Acemoglu Chapter 11

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 11, "First-Generation Models of Endogenous Growth", MS pp.
417–441 ("MS p." = the manuscript's printed page). Lean names are relative to
`Acemoglu.EndogenousGrowth`. Every book item is located in the [source map](source-map.md).

## Corrections

1. **§11.2, (11.23) and Exercise 11.11, pp. 424–425, 438.**
   - **Printed:** per capita assets are diluted by `n` in (11.22), but human capital is not:
     `ḣ = i_h − δ_h h`. Then (11.25)–(11.26) read `f′(k*) − δ_k − n = f(k*) − k*f′(k*) − δ_h`.
     These equations are consistent with one another; the FOCs are re-derived for a general
     dilution `n_h` in `equation_11_25`. Exercise 11.11 claims `n` has no effect on growth in
     §11.2.
   - **What is true:** under the printed model, `k*` and therefore `g*` depend on `n`. Take
     `f = 2√k`, `δ_k = δ_h = 1/20`, `ρ = 1/2`, `θ = 1`. At `n = 0`: `k* = 1`, `g* = 9/20`. At
     `n = 9/20`: `k* = 16/25`, `g* = 7/10`. Both economies satisfy Prop 11.3's hypotheses. With
     `h = H/L` diluted like `a` (`n_h = n`), `n` cancels and the claim holds.
   - **Lean:** corrected `exercise_11_11_human_capital`; counterexample
     `exercise_11_11_human_capital_printed_false`. All §11.2 results carry `n_h`.
   - **Note:** the printed (11.25) *is* what the printed (11.22)–(11.23) give; the inconsistency is with
     aggregation and Ex 11.11.
2. **Prop 11.3, p. 425, misprint.**
   - **Printed:** `(1 − θ)(f′(k*) − δ)`, with `δ` undefined in §11.2.
   - **What is true:** it should be `δ_k`.
   - **Lean:** `proposition_11_3` (stated with `δ_k`). No counterexample (misprint).
3. **Hamiltonian, p. 425, misprint.**
   - **Printed:** the argument list ends `μ_a, μ_k`.
   - **What is true:** it should be `μ_a, μ_h`.
   - **Lean:** `akh_hamiltonian`.
4. **Prop 11.3, "starting from any initial conditions", p. 425 (imprecision).**
   - **What is true:** this needs `k` to jump to `k*` at `t = 0`, which requires `i_h`
     unrestricted (impulses allowed) and no irreversibility.
   - **Lean:** we fix only total wealth `a(0) + h(0) = x₀`; all paths are continuous after `0`
     (`AKHFeasible.init`). With continuous `a`, `h` from given `a(0)`, `h(0)`, `akh_returns_equal`
     shows `k(0) = k*` is forced, so the claim fails without the jump convention.
5. **p. 423, `lim Y(τ′,t)/Y(τ,t) = 0` (tacit hypothesis).**
   - **What is true:** the limit needs `A > δ`. That follows from (11.12) when `ρ ≥ 0`.
   - **Lean:** `equation_11_20_income_ratio` (with `A > δ`). Counterexample with `A = 1`,
     `δ = 2`, ratio `e^{t/2}`: `equation_11_20_income_ratio_needs_A_gt_delta`.
   - **Not a gap:** `c(0) = (A − δ − n − g*)k(0) > 0` follows from the second inequality of (11.12)
     (`equation_11_12`).
6. **Uniqueness in Props 11.1 and 11.3 (method, not an error).**
   - The book infers uniqueness from the necessary conditions (Euler + TVC) without proving them
     necessary.
   - **Lean:** we prove uniqueness among all equilibria directly: `ak_household_unique` (strict
     concavity) and `akh_returns_equal` (no arbitrage).
7. **(11.14)–(11.15) TVC display, p. 421 (typo).** The display has an unbalanced parenthesis in
   the exponent. The intended expression is `κ + c(0)e^{−mt}/m`, used in `equation_11_15_11_16`.
8. **(11.18), p. 423 (modelling note).** The book does not say what happens to tax revenue. We
   follow (11.18) as printed: `w = 0`, no rebate. With a lump-sum rebate (AKMM footnote 25) the
   growth rate is the same.
9. **Prop 11.4, MS p. 429 (missing hypotheses).** Printed: from any `K(0) > 0`, `C` and `w` grow
   at (11.34) and `K` at (11.33), with no condition. True: this needs `α(1−θ)(A−δ) < ρ`
   (bounded utility; equivalently `κ = (g_K*+δ)/A < 1`, equivalently `g_K* < A − δ`) and
   `g_K* > −δ` (`κ > 0`). Without the first, `g_K* > A − δ ≥ Aκ − δ` for every feasible
   `κ ∈ [0,1]`. Lean: corrected `proposition_11_4`, `proposition_11_4_unique`; counterexample
   `proposition_11_4_printed_false` (`A = 1`, `δ = 0`, `ρ = 2/5`, `α = 1/2`, `θ = 1/10`,
   `g_K* = 12/11`).
10. **Prop 11.6, MS p. 434 (missing hypothesis),** With
   only (11.40)–(11.41), the planner's problem can have unbounded utility, and the candidate
   growing at `g^S` has negative consumption. Needed: `(1−θ)(f̃(L) − δ) < ρ` (and strict
   concavity of `u` for "not optimal"). Lean: corrected `proposition_11_6` (with
   `romer_planner_optimal`); counterexample `proposition_11_6_printed_false`. **5`, `ρ = 0.06`, `f̃ = 0.2`, `Lf̃' = 0.1`, `δ = 0.05`) violates
   (11.40) (`f̃ − Lf̃' − δ − ρ = −0.01`), so it does not refute the printed proposition. Use
   `δ = 0` instead: (11.40) `0.04 > 0`, (11.41) `0.05 < 0.06`, but `(1−θ)f̃ = 0.1 ≥ 0.06`. The
   Lean refutation uses this and shows a feasible path with `∫e^{−ρt}u(c) → ∞`.
11. **Ex 11.13, MS p. 438 (missing hypothesis),** "Why does [a higher α]
   increase the rate of capital accumulation?" `∂g_K*/∂α = (A−δ−ρ)(1−θ)/(1−α(1−θ))²` is
   positive only when `θ < 1`. Lean: `exercise_11_13`, `exercise_11_13_sign`; counterexample
   `exercise_11_13_printed_false` (`θ = 2`: `g_K*` falls in `α`).
12. **3 inherit Prop 11.3's undefined `δ`?).** No: §11.3 has a single
   depreciation rate `δ` used consistently in (11.28)–(11.34). Nothing to correct.

Not errors, but sharper than the text: the Euler equation with (11.29) and (11.31) gives
`K̇_C/K_C = g_K*` at every date, not only on a BGP (`investSpecific_euler_every_t`), which is what
makes "no transitional dynamics" provable. Prop 11.5 also uses `f̃'(L) > 0` (Assumption 1).

## Not formalised and limitations

- **Ex 11.4(3):** CES Pareto optimality (CES concavity proof omitted).
- **Ex 11.4(6):** transitional dynamics (global nonlinear).
- **Ex 11.4(1)–(2):** not restated beyond the generic Chapter 8 definitions.
- **Ex 11.6:** only the parameter limits are proved, not convergence of whole paths as `α → 1`.
- **Ex 11.3, 11.4:** there are no concrete-number instance theorems, but every hypothesis there
  is a plain inequality, so instances are immediate.
- **`AKHPlannerFeasible`:** no standalone concrete instance. It is inhabited by the equilibrium
  of `proposition_11_3_instance` through `exercise_11_10`.
* Uniqueness (Prop 11.4, Prop 11.5) is among paths that satisfy the household Euler equation and
  TVC. Necessity of these conditions is not available (decision 6).
* "Not Pareto optimal" (Prop 11.6) is stated as "not catching-up optimal for the planner". It
  assumes strictly concave utility (instance: log, `romer_log_utility`).
* Ex 11.14(4) income ratios, Ex 11.17 TVC claim, Ex 11.20(5) transitional dynamics: not
  formalised (reasons in the table).
* The `§11.3` household is per worker with `n = 0`; wealth `p_I K/L` in consumption units.
