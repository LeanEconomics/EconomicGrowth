# Corrections and departures: Acemoglu Chapter 10

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 10, "Human Capital and Economic Growth", MS pp. 383–416 ("MS
p." = the manuscript's printed page). Lean names are relative to `Acemoglu.HumanCapital`. Every book
item is located in the [source map](source-map.md).

## Corrections

1. **p. 386, "Since η(S) is concave, the objective function in (10.9) is strictly concave."**
   False. With `η(S) = S`, `r = ν = 1/2`, `g_w = g_h = 0` the objective is `Se^{−S}`, and
   `3e^{−3} < (2e^{−2} + 4e^{−4})/2`. True: the objective is log-concave; it is strictly increasing
   up to a solution of (10.10) and strictly decreasing after it (needs `η` strictly increasing),
   so such a solution is the unique maximiser. Lean: `equation_10_10` (corrected),
   `equation_10_9_concave_printed_false`.
2. **(10.10), p. 386, missing hypothesis.** The text asserts the maximiser is characterised by
   (10.10); a solution need not exist. True with a crossing hypothesis
   (`η'(0)/η(0) ≥ r + ν − g_w ≥ η'(S̄)/η(S̄)`). Lean: `equation_10_10_exists`; counterexample
   `equation_10_10_printed_false` (`η(S) = 1 + S/2`, optimum at the corner `S = 0`).
3. **(10.11), p. 387, invalid step.** (10.10) holds only at `S*`, so it cannot be integrated in
   `S`. True: if `η'/η = r + ν − g_w` at every `S ≥ 0`, then `ln η(S) = ln η(0) + (r + ν − g_w)S`,
   and (10.12) follows. Lean: `equation_10_11`, `equation_10_12`; counterexample to the pointwise
   reading `equation_10_11_printed_false` (`η(S) = 1 + S`, `S* = 1`).
4. **p. 388, Ben-Porath objective, misprint.** `exp(−(r + ν))` lacks `t`. Lean: the objective
   `benPorath_objective` uses `e^{−(r+ν)t}`. No counterexample needed.
5. **p. 388, Inada conditions after (10.13), inconsistent.** "φ strictly
   increasing, continuously differentiable and strictly concave" on `ℝ₊` together with
   `lim_{x→h(0)} φ'(x) = 0` (`h(0) > 0`) is impossible: continuity gives `φ'(h(0)) = 0`, and strict
   concavity then gives `φ(h(0) + 1) < φ(h(0))`. What the argument needs (to keep `s ≤ 1`) is
   `φ'(h(0)) < r + ν + δ_h`, i.e. `x* < h(0)`. Lean: `equation_10_13_inada_printed_false`
   (statement `equation_10_13_inada_printed`); corrected use: hypothesis `xs < h0` in
   `benPorath_optimal`, instance `benPorath_sqrt_instance`.
6. **Proposition 10.1, p. 395, TVC misprint.** Printed `lim k(t) exp(−∫₀ᵗ f_k) = 0`; the costate
   equation `μ̇/μ = ρ + δ_k − f_k` gives `lim k(t) exp(−∫₀ᵗ (f_k − δ_k)) = 0`. Lean: the corrected
   TVC (for `k` and for `h`) is a conclusion of `proposition_10_1`. The printed condition is
   weaker (it is implied by the correct one); no formalised non-optimal path satisfying
   the printed one (that needs a non-saddle phase path).
7. **§10.4 / Exercise 10.10, missing hypothesis.** `f_kh > 0` and concavity give uniqueness and
   monotonicity of `ξ` but not that (10.24) has a solution `h > 0` for every `k > 0`. Lean:
   `exercise_10_10` takes the range hypothesis `hex`; no counterexample formalised (a
   counterexample satisfying all of Assumptions 1′–2′ is not cheap).
8. **Proposition 10.1, p. 395, "h(t) = ξ(k(t))" for all t.** With continuous stocks this holds
   only if `h(0) = ξ(k(0))`; otherwise the optimum of the reduced problem starts at
   `(κ(W₀), ξ(κ(W₀)))` with `W₀ = k(0) + h(0)`, i.e. the stocks jump at `t = 0` (the book's own
   remark on p. 395 describes this as infinite investment rates). The reduced path is still an
   upper bound (catching-up) for every continuous two-sector path from `(k(0), h(0))`. Lean:
   `proposition_10_1` (conclusion `h0 = ξ k0 ↔ …` and the catching-up clause).
9. **§10.8, MS p. 410 (Nelson–Phelps solution).** Printed: `A(t) = [(A(0)/g − φ(h)A_F(0)/(g_F−g)) e^{gt} +
   φ(h)A_F(0)/(g_F−g) e^{g_F t}]`. True: the coefficient of `e^{gt}` is `A(0) − φ(h)A_F(0)/(g_F − g)`
   (otherwise `A(0)` is not the initial value; with `g = 0.01` the printed formula starts at `100 A(0)`).
   Corrected: `nelsonPhelpsPath`, `nelsonPhelps_solution_hasDerivAt`, `nelsonPhelps_solution`. Counterexample:
   `nelsonPhelps_solution_printed_false` (`g = 1/100`, `g_F = 2/100`, `A(0) = 1/2`: printed value at `t = 0` is 50).
10. **§10.6, MS pp. 402–403 (text before (10.39), and the proof of Proposition 10.3).** Printed: since `γ` is
   strictly convex, `ĥ_i(k̂)` is strictly concave in `k̂`; uniqueness of `k̂` is derived from this. False:
   with `F = √(kh)` (Cobb–Douglas, Assumptions 1–2), `λ = 1/2`, `a = 1`, `γ(e) = √(1+e²)` (strictly convex),
   (10.40) reads `k(1+h²) = 16h³`, so `ĥ(128/5) = 2`, `ĥ(216/5) = 3`, `ĥ(1024/17) = 4`, which violates
   concavity. Lean: `proposition_10_3_concavity_printed_false` (with `externality_sqrt_foc_iff`,
   `externality_sqrtCost_strictConvex`). The proposition's uniqueness and comparative statics are still true
   **without any extra hypothesis**: from (10.40), `k/ĥ(k)` is strictly increasing (`externality_foc_ratio_mono`),
   so `F_k(k, ĥ(k)) = f'(k/ĥ(k))` is strictly decreasing (`equation_10_39`); corrected `proposition_10_3`.
11. **MS p. 400 and Exercise 10.17 (stability of `κ*`).** The text says additional conditions on `f` and `γ` are
   needed for stability. In fact, with `γ'` strictly increasing (which strict convexity gives), `h(κ)` is
   increasing, the equilibrium map `κ(t) ↦ κ(t+1)` is increasing, lies above the diagonal below `κ*` and below
   it above, so `κ*` is globally (hence locally) stable whenever the equilibrium map is well defined and
   continuous. Lean: `warmGlow_orbit`, `proposition_10_2_convergence`, `exercise_10_17`. (Not a false statement,
   so no `_printed_false`.)
12. **Proposition 10.5, MS p. 404 (wording).** "Consider the positive activity equilibrium ... Output is equal to 0
   if λ = 0 or λ = 1": at `λ ∈ {0, 1}` no positive-activity equilibrium exists (`proposition_10_5_endpoints`);
   output is 0 because only the no-activity equilibrium remains (and `Y(λ) → 0`, `externalityOutput` at 0, 1).
   Lean: `proposition_10_5`, `proposition_10_5_endpoints`.
13. **MS p. 405 (cross-reference).** "the equilibrium continues to be inefficient as shown in Proposition 10.5":
   the inefficiency result is Proposition 10.4 (`proposition_10_4`). Not formalised (a cross-reference).
14. **(10.29), MS p. 398.** Printed `≥ 0`; under Assumption 1 (`F_KK < 0`) the cross partial is strictly positive
   (`equation_10_29`). Not an error, a sharpening.

## Modelling choices

* Theorem 10.1: admissible consumption paths are those whose discounted utility stays integrable
  after any upward shift (`separation_Admissible`); feasible human-capital plans include
  integrable earnings. The horizon is any measurable `D` of positive measure on which `e^{−rt}` is
  integrable, so `T < ∞` and `T = ∞` are both covered.
* Ben-Porath optimality is proved directly (Mangasarian after `x = sh`, constant costate
  `1/φ'(x*)`), against competitors with continuous `s ∈ [0, 1]` and `h ≥ 0`; neither AKMM's
  `mangasarian` (form `ẋ = G − c`) nor Ch 7's `theorem_7_15` (concavity on all of `ℝ²`, no
  control constraint) fits without changes.
* Proposition 10.1: the Cass assumptions on the reduced technology `f̃ = F̂ + m·id` are a
  hypothesis (`P : CassPrimitives …`), with the instance `proposition_10_1_instance`
  (`f = (√k + √h)/√2`, `δ_k = δ_h`, `ξ = id`, `κ = W/2`, `f̃ = √W`, CRRA). Deriving the Cass
  assumptions on `f̃` from assumptions on `f` (Inada, C² of `κ`) was not attempted. `ξ`, `κ` are
  hypotheses in `PhysHumanPrimitives` (Exercise 10.10 provides `ξ`). Investment may be negative
  (Ch 8 global saddle path `saddle_exists`, no irreversibility), as the book requires.
* (10.25) takes the steady-state conditions `f_k = (1 + τ)(ρ + δ_k)`, `f_h = (1 + τ)(ρ + δ_h)`
  as hypotheses (derived from the distorted FOCs in `physHuman_distorted_steady`).

## Not formalised and limitations

* Exercises 10.5 and 10.6 (bang–singular and three-phase constrained controls; reasons above).
* Exercise 10.12: the converse direction (uniqueness of the two-sector optimum). Exercise 10.13:
  equilibrium definition with growth and transitional dynamics. Exercise 10.14: the optimal
  path itself (only the analytic parts are done).
* Exercise 10.4 regression discussion; §10.2 calibration; the `8² ≈ 64` interpretation.
* A Lean counterexample to the printed TVC of Prop 10.1 and to Exercise 10.10 without the range
  hypothesis.
* Pontryagin necessity for §10.3/§10.4 (programme-wide decision: sufficiency only).
* **Existence of `k̂` (Prop 10.3) in general.** Needs continuity of `ĥ_i` and range conditions on `f`, `γ'`
  (e.g. `γ'(0) = 0`, `γ'` unbounded, `w` continuous with full range) that the book does not state. Proved only in
  the one-type Cobb–Douglas, quadratic-cost case (`proposition_10_5`), and `ĥ` exists explicitly in the
  multi-type Cobb–Douglas case (`externality_cobbDouglas_foc`).
* **Proposition 10.5 for a general economy.** The interior maximiser needs continuity of equilibrium output in `λ`;
  formalised for one type, `f(u) = u^α`, `γ(e) = e²/2`, where `Y(λ) = a²(1−α) λ ((1−λ)α/R)^{2α/(1−α)}`.
  (By hand `λ* = (1−α)/(1+α)` there; not formalised, existence by compactness only.)
* **Proposition 10.6 / Ex 10.18 with general distributions:** done for two types as in the book.
* **Implicit-function-theorem derivatives** of `ĥ_i` (signs of `∂ĥ/∂k` etc.): replaced by order-theoretic
  monotonicity (stronger: no differentiability of `γ'`); the derivative formulas themselves are not stated.
* **Ex 10.17 "provide conditions":** answered by `exercise_10_17` (global stability); a derivative-based local
  test `g'(κ*) ∈ (0,1)` is not separately stated.
* The worker's and firm's second-order sufficiency in §10.6 is not proved (only necessity of the FOCs and uniqueness
  of their roots); in §10.5 sufficiency is proved (`equation_10_34`).
