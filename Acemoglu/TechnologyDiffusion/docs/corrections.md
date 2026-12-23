# Corrections and departures: Acemoglu Chapter 18

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 18, "Diffusion of Technology", MS pp. 701–749. Pages are the
manuscript's printed pages ("MS p."). Lean names are relative to `Acemoglu.TechnologyDiffusion`;
names from other projects are qualified. Every book item is located in the [source
map](source-map.md).

## Corrections

1. **Proposition 18.3, MS p. 709 (missing hypothesis, inherited from Props 8.6–8.7).** Printed: `ρ −
   nⱼ > (1 − θ)g` suffices. True: when `θ > 1` this allows `ρ ≤ nⱼ`; then the constant term `−1/(1 −
   θ)` of (18.6) makes the objective `+∞` along every per-capita consumption path with `c̃^{1−θ} ≤
   1/2` (e.g. every path with `c̃ ≥ 2^{1/(θ−1)}`), so the household problem is not well posed and `ρ
   > nⱼ` is also needed (or the constant must be dropped). Lean: `proposition_18_3_needs_rho_gt_n`
   (= Ch 8 `detrend_objective_diverges`), parameters `proposition_18_3_needs_rho_gt_n_params` (θ =
   2, g = 1, ρ = n = 0). Same for Exercise 18.9.
2. **p. 718, cross-reference.** Printed: "Exercise 18.16 considers the case in which countries
   differ according to their discount rates." True: that is Exercise 18.17 (18.16 is local
   dynamics). Lean: `exercise_18_17`, `exercise_18_17_world`. No counterexample (citation misprint).
3. **p. 718, cross-reference.** Printed: "local stability … is analyzed in Exercise 18.15." True:
   Exercise 18.16 (18.15 is "Prove Proposition 18.5"). Lean: `exercise_18_16` (partial).
4. **p. 717, Proposition 18.5 / (18.13), presentation (not an error).** The text argues uniqueness
   via strict monotonicity; with a common `ρ` the root is explicit, `g* = ((J⁻¹Σa_j^{1/φ})^φ − ρ)/θ`
   (`equation_18_13_root`), which also makes Exercise 18.18(1) explicit for any HD1 aggregator
   (`exercise_18_18_1`).
5. **Prop 18.4, hidden condition (benign).** Positive consumption on the BGP needs `gπ̄ < r*κ`; in
   the book's parametrisation it follows from `ρ > (1−θ)g` because `κ/π̄ = (2−β)/(1−β) > 1 > g/r*`
   (`techTransfer_book_kappa`). The condition `ρ > (1−θ)g` is necessary for any steady state
   (`proposition_18_4_condition_necessary`).
6. **Prop 18.4 (2), scope.** The global claim "from any strictly positive initial conditions"
   includes countries starting so far ahead (`ν(0)^φ` large) that research is not profitable at
   first (free entry slack). The deferred hypothesis `techTransfer_GlobalStability` covers
   equilibria in which free entry binds at every date (the book's "positive activity"); the
   slack-then-binding phase is not formalised. Not a printed error, a recorded gap.
7. **(18.22), MS p. 725 — false as printed (constant).** Printed `Y = exp(−β)[(N_L L)^{1/2} + (N_H
   ωH)^{1/2}]²`. True (with (18.16)–(18.18) and the numeraire `∫₀¹ ln p = 0`): `Y =
   e^{−1}/(1−β)·[…]²`. Lean: `equation_18_22` (corrected, via `appropriateTech_numeraire`,
   `appropriateTech_expenditure`); counterexample `equation_18_22_printed_false` (β = 1/2, ω = 4,
   other quantities 1: `18e^{−1} ≠ 9e^{−1/2}` since `e ≠ 4`). The ratios (18.19)–(18.21), (18.23)
   are correct (`equation_18_19`–`equation_18_21`, `equation_18_23`).
8. **Machine demand `x_H`, MS p. 723 — misprint.** Printed denominator `p^x_{L,j}(ν,t)`; should be
   `p^x_{H,j}(ν,t)`. Lean: correct demand `appropriateTech_xH`; `appropriateTech_xH_printed_false`
   (with `p^x_H = 2 ≠ p^x_L = 1` the printed quantity earns 0 < 1/2). Harmless in equilibrium (both
   prices are 1).
9. **Restrictions on Γ, MS p. 730 (missing hypothesis in Props 18.9 and 18.11).** If `β(κ+1) > 1`
   and `w₀ > 0`, restrictions (i)–(ii) cannot hold: `aah_GammaRestrictions_impossible` If `β(κ+1) <
   1`, (ii) is automatic (`aah_restriction_ii_of_le`). Hence Props 18.9/18.11 are vacuous for
   `β(κ+1) > 1`, and the p. 736 remark that `x̄ₙ` increases with `N` when `β(κ+1) > 1` (true as a
   property of the function, `aah_xbar_strictMono_N`) concerns no equilibrium. At `β(κ+1) = 1`, (ii)
   holds but Prop 18.9's existence claim is **false**: `proposition_18_9_printed_false` (β = 1/2, κ
   = 1, A = ψ = w₀ = 1, Γ = N²/2: (18.36) has no root and the profit has no maximiser). Corrected
   statements `proposition_18_9` and `proposition_18_11` assume `β(κ+1) < 1`.
10. **Prop 18.11, MS p. 737 — boundary case.** The proposition allows `μ ∈ [0, 1]`, but at `μ = 1`
    the
   brackets of (18.49) equal 1 and `∂Ñ/∂α = 0`, not `> 0`. Lean: `proposition_18_11_printed_false`;
   corrected `proposition_18_11_alpha` (μ < 1). (At `μ = 0` the contractible investment is
   irrelevant; `proposition_18_11` takes `0 < μ < 1`, the comparative-statics theorems allow `μ = 0`
   for the root.) New
11. **§18.5.4, MS pp. 740–741 — misprints.** "dividing by o(ξ)" should be "dividing by ξ"; "even
    when
   n < N" should be "n < T". The derivation is otherwise correct: `proposition_18_10` (the limit is
   (18.43)), with the counting step `shapley_position_formula`. No counterexample (prose misprints).
12. **Proof sketch of Prop 18.7, MS p. 726.** It argues the threshold structure (Prop 18.6), not the
    steady
   state; the steady state follows from equal profits `P_H^{1/β}ωHⁿ = P_L^{1/β}Lⁿ` (the hint of Ex
   18.23). Lean: `proposition_18_7` (and `appropriateTech_relProd_strictMono` for the sketch's
   argument).
13. **Cross-references, MS pp. 729, 749.** p. 729 "see Exercise 18.31 on endogenizing this outside
   option" should be Exercise 18.30 (which sets `w₀ = w`); Ex 18.30(5) "endogenize Q": Q is
   undefined (probably M, the number of products). No Lean content.

## Hypotheses carried, and what is deferred

- `diffusionSaddleStatement` (Prop 18.3, Ex 18.8 (2), Ex 18.9 (3)): existence, from every `k(0) >
  0`, of a solution of the non-autonomous normalised Ramsey system converging to `(k*, c*)`, for the
  country's own `gⱼ(t) = σ(1/a(t) − 1) + λ`. **Local part proved** (Phase 2, B3):
  `diffusionSaddleStatement_local` gives, for every solution `a` of the gap equation, `T₀` and
  `η > 0` such that from every date `T ≥ T₀` and every `|k(T) − k*| ≤ η` there is a convergent
  solution on `[T, ∞)`; it needs `f''(k*) < 0` (Acemoglu's Assumption 1; `CassPrimitives` has only
  strict concavity). Proved via the autonomous system in `(e^{−βt/2}, k, c)` and OptimalControl's
  `lyapunovPerron_stable`. Still deferred: the global statement from every `k(0) > 0` at date 0
  (shooting with global continuation and continuous dependence for the non-autonomous system).
  Proved instances of the global statement unchanged: `diffusionSaddleStatement_const`,
  `diffusionSaddleStatement_at_gap_star`. Not attempted: uniqueness of the convergent path and
  household optimality for the non-autonomous problem.
  The local result's `f''(k*) < 0` is a hypothesis note, not a printed error; non-vacuity
  `dsl_cobbDouglas_second_neg` (`k^α`, `0 < α < 1`).
- `proposition_18_1` assumes a solution `k` of the non-autonomous (18.1) (no existence theorem for
  non-autonomous ODEs is used); existence is shown in `proposition_18_1_instance` for `a(0) = a*`
  and `f = k^α`. The convergence itself is proved for every positive solution with no extra
  hypotheses (positivity of `k` is proved, not assumed).
- Prop 18.2 is stated as strict monotonicity on the natural domains (`σ > 0`, `λ < g`, `s > 0`, `n,
  δ ≥ 0`), not as partial derivatives.

## Not formalised and limitations

- **Prop 18.4 global saddle-path stability for general θ, κ (book's model)**: deferred as the
  Prop-valued hypothesis `techTransfer_GlobalStability` (decision-6 style), with a proved instance
  (θ = 1 and no labour income, κ = π̄, where the TVC forces `C = ρN_jV_j` and `m` is linear) and a
  proved local result for all parameters (`proposition_18_4_local`). Off-steady-state existence of
  equilibrium paths is not formalised (only the BGP is constructed). Equilibria with an initial
  phase of no research are outside the hypothesis.
- **Ex 18.16**: only the country block (given world growth); the coupled world system (where `g` is
  the growth of the average, state dimension `J−1`, `J` jump variables) is not linearised.
- **Ex 18.19(3)**: the interest rate `r = ρ + θg` with population growth is taken from Ch 13
  (corrected `semiEndog_r_star`), not re-derived; `exercise_18_19_3` takes `r > n` as given.
- **Ex 18.20(2)** (transitional dynamics) and the discussion parts 18.12(1)(3), 18.20(4).
- `AcemogluOptimalControl.LinearSaddle` not importable (missing olean for
  `DifferenceEquations.LinearSystems`); `techTransfer_saddle_eigen` duplicates `saddle2_eigen`'s
  content in the elementary form (factorised characteristic polynomial).
- Prop 18.7: uniqueness of the dynamic BGP and global saddle-path stability (Ex 18.23's stability
  part).
- Prop 18.6 is formalised sector by sector (cost minimisation, zero profit, expenditure
  equalisation, labour clearing) plus an explicit equilibrium satisfying all of them; there is no
  single "equilibrium structure" predicate with an existence-and-uniqueness theorem over all
  allocations on the continuum.
- `appropriateTech_cobbDouglas_optimal` takes interval-integrability of `ln p`, `ln y`, `p y` as
  hypotheses (regularity, satisfied by the equilibrium).
- The AAH firm's problem is stated with symmetric investments (as the book reduces it); the
  reduction from asymmetric `x(i,j)` (concavity, p. 731) is not formalised.
- Ex 18.25(3), 18.26(3)–(4), 18.30(1),(3)–(5), 18.31 not formalised (reasons in the table).
- Net output uses `X = ψ × machine quantity = (1−β)²Y`; if one reads X as spending at price 1,
  `(1−β)Y`, `NY` is still proportional to Y and Prop 18.8(1) is unchanged.

