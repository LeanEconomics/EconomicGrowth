# Corrections and departures: Acemoglu Chapter 6

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 6, "Dynamic Programming and Optimal Growth", MS pp. 215–258
("MS p." = the manuscript's printed page). Lean names are relative to `Acemoglu.DynamicProgramming`.
Every book item is located in the [source map](source-map.md).

## Corrections

1. **Theorem 6.2, second half (MS p. 222). False as stated.** The book says that under
   Assumption 6.1 any feasible plan satisfying (6.3) is optimal. Counterexample (SLP's): `X = ℝ₊`,
   `β = 1/2`, `U(x, y) = x − βy`, `G(x) = [0, x/β]`. Assumption 6.1 holds (the partial sums are
   `x(0) − βⁿ⁺¹x(n+1)`, nondecreasing and bounded). `V*(x) = x`, so every plan satisfies (6.3).
   But `x(t) = 1/βᵗ` has value 0 < 1 = V*(1). The book's proof (p. 232) uses "V* is bounded",
   which Assumption 6.1 does not give. True: the plan is optimal if also
   `limsup βᵗV*(x*(t)) ≤ 0` (SLP Theorem 4.5), in particular if `V*` is real and bounded, e.g.
   under Assumption 6.2. Lean: `theorem_6_2_printed_false`; corrected `theorem_6_2_ii`,
   `theorem_6_2_ii_of_bounded`, `theorem_6_2_ii_of_assumption_6_2`.
2. **Theorem 6.7 (MS p. 225). Missing hypothesis: `S` nonempty.** On the empty complete metric space
   every map is a contraction and there is no fixed point. Lean: `theorem_6_7_printed_false`;
   `theorem_6_7` assumes `[Nonempty S]`.
3. **Theorem 6.8 (MS p. 227). Missing hypothesis: `S′` nonempty.** The book's proof starts "Take
   z₀ ∈ S′". With `S′ = ∅` (closed, invariant) the conclusion `ẑ ∈ S′` fails. Lean:
   `theorem_6_8_printed_false`; `theorem_6_8` assumes `S′.Nonempty`.
4. **Exercise 6.3 (MS p. 254). False as printed.** `d(Tⁿz, z′) ≤ βⁿd(z, z′)` for all `z, z′` fails
   for `Tz = z/2` on `ℝ`, `z = z′ = 1`, `n = 1`. True: (a) `z′` is the fixed point; (b)
   `d(Tⁿz, Tⁿz′) ≤ βⁿd(z, z′)`. Lean: `exercise_6_3_printed_false`; `exercise_6_3`, which adds the
   numerical bounds `βⁿ/(1−β) d(Tz, z)` and `d(Tⁿz, Tⁿ⁺¹z)/(1−β)`.
5. **Exercise 6.5 (MS p. 255). The space is wrong.** `C¹([a, b])` with the sup norm is not complete,
   so Theorem 6.7 does not apply there. The contraction (modulus `1 − m/M`) works on `C[a, b]` and
   gives a unique continuous `y` with `φ(y(x), x) = 0`. Lean: `exercise_6_5_printed_false` (SLP
   `ex_3_7b`); corrected `exercise_6_5`. Differentiability of `y` is not obtained from the
   contraction and is not formalised.
6. **Exercise 6.9 (MS p. 256). Missing hypothesis.** `G` must be ascending: `x ≤ x′`, `y ∈ G(x)`,
   `y′ ∈ G(x′)` and `y′ ≤ y` must imply `y ∈ G(x′)` and `y′ ∈ G(x)`. Monotonicity of `G` is not
   among Assumptions 6.1–6.3 and 6.5. Lean: `exercise_6_9` with that hypothesis and with
   increasing differences; `exercise_6_9_increasing_differences` derives increasing differences
   from `∂²U/∂x∂y ≥ 0`. Assumption 6.5 is not needed. There is no Lean counterexample without the
   hypothesis (see "Not done").
7. **Exercise 6.1 (MS p. 254). Missing hypotheses.** Example 6.1's state space `ℝ₊` is not
   compact, so Assumption 6.2 fails for every `u, f, δ` (Lean: `exercise_6_1_printed_false`). The
   exercise needs:
   - the box `X = [0, k̄]` with `f(k̄) ≤ δk̄`, so that `G(k) ⊆ X` (`growthDP_G_eq`);
   - utility assumptions (continuous on `[0, ∞)`, strictly increasing, concave, `C¹` on `(0, ∞)`).
     "Assumptions 1 and 2 from Chapter 2" concern only `f`.

   Corrected: `exercise_6_1`, with the instance `exercise_6_1_instance` (`f = u = √·`, `δ = 1`,
   `k̄ = 1`).
8. **Theorem 6.1 (MS p. 222).** Not an error: Assumption 6.2 is not needed (`theorem_6_1` uses
   Assumption 6.1 only). Misprints in its proof:
   - p. 230: "From Assumption 6.1, X is compact" should cite Assumption 6.2.
   - p. 231: the sums `∑ U(x(t), x(t+1))` lack the factor `βᵗ`.
   - p. 231: "V(0) satisfies (6.10)" should say that V(x(0)) satisfies (6.10).
9. **Assumption 6.4 (MS p. 222). Interpretation.** "Strictly increasing in each of its first K
   arguments" is formalised as `U(x, y) < U(x′, y)` for `x < x′` in the coordinatewise order (and
   `y ∈ G(x)`, the domain of `U`). The coordinate-by-coordinate reading implies this only when the
   intermediate points stay in `X_G`. The vector form is what the proof of Theorem 6.5 uses.
10. **(6.12) (MS p. 230). Misprint.** "βV(y)" should be "βV(y′)".
11. **Exercise 6.4(4) (MS p. 255). Misprint.** "Bⁿ/n! → 0 as n → 0" should read n → ∞.
12. **Example 6.3 (MS p. 227). Implicit hypothesis.** The modulus `sM` must lie in `(0, 1)`, so
    `M > 0`. Any Lipschitz constant can be increased, so this is harmless. Lean: `example_6_3`
    assumes `0 < M`.
13. **Proof of Theorem 6.6 (MS p. 235). Gap.** "π(x(0)) ∈ Int G(x) for x near x(0)" uses
    convexity of the values of `G` (Assumption 6.3) as well as continuity. Lower hemi-continuity
    alone does not give it. The Lean proof makes it uniform: a fixed ball around `π(x₀)` lies in
    `G(x)` near `x₀` (`boundedDP_ball_eventually`). This gives continuity of `DV` near `x₀`, which
    the book's "continuously differentiable" needs and its proof does not address.
14. **Example 6.4, p. 239.** Printed: the log/Cobb–Douglas problem satisfies Assumptions 6.1–6.5.
   True: `ln(x^α − y)` is unbounded on the graph, so Assumption 6.2 fails; the closed form holds
   by SLP's unbounded-returns argument. Lean: `example_6_4` (corrected), counterexample
   `example_6_4_assumption_6_2_printed_false`.
15. **Example 6.4, p. 240.** Printed: `c(t) = (1 − βa)k(t)^α` (with `a = αβ`), and "with the policy
   function (6.28)". True: `c(t) = (1 − αβ)k(t)^α`; the reference should be (6.27). Lean:
   `example_6_4_consumption`, `example_6_4_consumption_printed_false`.
16. **Assumption 3′, p. 246.** Printed: `u : [c̲, ∞) → ℝ`, `G(k) = [0, f(k) + (1 − δ)k − c̲]`, and the
   model satisfies Assumptions 6.1–6.5. True: with `c̲ > 0`, `G(k) = ∅` for all `k ∈ [0, η)`
   (in particular at `k = 0`), so Assumption 6.1 fails. Corrected: `c̲ = 0`, `u` continuous on
   `[0, ∞)`, and `u'(0⁺) = ∞` added (EG `Primitives`) for interiority in Proposition 6.2 (the text
   derives interiority from Inada on `f` only; no counterexample to that step is formalised).
   Lean: `proposition_6_1`–`proposition_6_4` (corrected), `assumption_3_prime_printed_false`.
17. **Example 6.5, p. 242.** Printed: Theorems 6.1–6.6 apply. True: `U(a, a′) = u(a + w − a′/(1+r))`
   is constant along `(1, 1 + r)`, so it is never strictly concave (Assumption 6.3 fails) and
   Theorem 6.4 / Corollary 6.1 cannot be cited. Lean: `example_6_5_not_strictConcave`; the Euler
   characterisation is proved directly (`equation_6_29`–`equation_6_31`, `exercise_6_12_1`).
18. **Exercise 6.13(1), p. 257 (and p. 243).** Printed: "when `r ≤ β − 1`, `a(t) ∈ (0, ā)` for all
   `t`" (`β − 1` is a misprint for `β⁻¹ − 1`, also on p. 243 and in 6.13(2)). True: for
   `r < β⁻¹ − 1` (with `w > 0`) no plan satisfying the Euler equation (6.30) at every date stays in
   `(0, ā)`, and hence no optimal plan with positive consumption does (the borrowing constraint
   binds in finite time); the claim holds for `r = β⁻¹ − 1` (constant consumption, `a(t) = a(0)`).
   Lean: `exercise_6_13_1` (corrected), `exercise_6_13_1_printed_false`,
   `exercise_6_13_1_optimal_printed_false`. Not formalised: existence of an optimum and positivity
   of its consumption, which would make the refutation unconditional.
19. **Exercise 6.8, p. 255.** Printed: `a < k̄⁻¹` makes utility increasing. True: consumption ranges
   up to `Ak̄`, so `a < (Ak̄)⁻¹` is needed. Lean: `exercise_6_8_increasing`,
   `exercise_6_8_printed_false` (`A = 2`, `k̄ = 1`, `a = 3/4`, `c = 2`).
20. **Exercise 6.7(2), p. 255.** Printed: "`a = βa`". True: `a = αβ` (and `b = c = 0` already follow
   from feasibility `0 < π(x) < x^α`). Lean: `exercise_6_7_2`.
21. **Exercise 6.14, p. 257.** Printed: with `u` strictly increasing, strictly concave and bounded,
   there is no optimal solution. True: without `u(0) = 0` (e.g. `u(c) = 2 − e^{−c}`), every plan
   has value `+∞` and so every plan is optimal in the extended sense. With `u(0) = 0`, every plan of
   finite value is strictly improved upon. (With `u(0) = 0` but `u'(0⁺) = ∞`, plans of value `+∞`
   can still exist, so the corrected theorem is stated for plans of finite value.) Lean:
   `exercise_6_14`, `exercise_6_14_printed_false`.
22. **§6.7, (6.39)–(6.42), pp. 251–252.** Printed: `1 + r(t+1) = f′(k(t)) + 1 − δ` (6.39),
   substituted into (6.41) `u′(c(t)) = (1 + r(t+1))βu′(c(t+1))`, gives (6.42) with `f′(k(t+1))`;
   also "identical to (6.38) and (6.39)" should be (6.37) and (6.38). True: (6.39) is the return on
   capital held at `t` (consistent with the budget (6.40)), so the return relevant in the Euler
   equation at `t` is `f′(k(t+1)) + 1 − δ` (`1 + r(t+2)` in the book's indexing); the printed
   substitution gives `u′(c(t)) = β[f′(k(t)) + 1 − δ]u′(c(t+1))`, false along every non-stationary
   equilibrium. Lean: `equation_6_42` (corrected), `equation_6_39_printed_false`.
23. **Theorem 6.10 proof, pp. 238–239 (misprints only).** The second concavity term should be
    `D_yU(…)·(x*(t+1) − x(t+1))`; limits should be liminf/limsup. The Lean proof goes through SLP's
    `theorem_4_15`, which avoids both. Also interiority `x*(t+1) ∈ Int G` is not needed for
    sufficiency (documented in `theorem_6_10`).
24. **Exercise 6.15(2), p. 257 (missing hypotheses).** As stated (only `u` strictly concave and
    increasing, `f` concave and increasing) existence needs continuity and a bounded set of
    maintainable stocks. Formalised under SLP §5.1's hypotheses with `f` strictly concave (needed
    by SLP's route to Assumption 4.7). Whether strict concavity of `f` is *needed*
    is not settled here — an argument via strict concavity of `u` and strict monotonicity of `f`
    alone seems possible, so it is recorded as an added sufficient hypothesis, not a correction.

## Not formalised and limitations

- **Exercise 6.9 counterexample.** No Lean counterexample without the ascending hypothesis. It
  would need a full dynamic program satisfying Assumptions 6.1–6.3 and 6.5 with a decreasing
  policy, e.g. `G(x) = [0, 1 − x]`, which requires computing enough of `V`. Not cheap.
- **Exercise 6.5, differentiability of `y`.** `y ∈ C¹` is not formalised; the contraction gives
  only a continuous `y`.
- **Proof of Theorem 6.1 / version 1 of Theorem 6.3.** The Tychonoff and Weierstrass route is
  not formalised. The statements are proved by the contraction and SLP route.
- **Prose remarks.** The parametric continuity remark after Corollary 6.1 and the remark on p. 228
  that the strictly concave functions do not form a closed set are not formalised.
* Figure 6.1 and "the path looks as in Figure 6.1" (Ex. 6.17, last part): pictorial.
* Exercise 6.8(1)–(2): see table; 6.8(3) for `βA ≠ 1` only verifies that the linear policy solves
  the Euler equation (its feasibility and transversality depend on `k(0)`, `k̄`).
* Exercise 6.12(4): economic intuition; 6.12(2) "expression implicitly determining `c(0)`" is
  formalised as the budget identity / IBC plus uniqueness and monotonicity of `c(0)`.
* Exercise 6.13(1) refutation is conditional on an optimum with positive consumption existing
  (see Correction 5).
* Household optimality in Definition 6.3 is taken in the catching-up sense, with `a(t) ≥ 0`
  replacing the no-Ponzi condition the text postpones to Chapter 8; competitive equilibrium is
  restricted to `k(t) > 0` (prices are derivatives) and `k(0) > 0`.
* Proposition 6.1 is stated under EG's primitives (which include `u'(0⁺) = ∞`); the version
  without differentiability (Ex. 6.19) uses SLP's hypotheses on a maintainable interval `[0, x̄]`.
