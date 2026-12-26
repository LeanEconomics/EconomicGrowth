# Corrections and departures: Acemoglu Chapter 7

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 7, "Review of the Theory of Optimal Control", MS pp. 259–306
("MS p." = the manuscript's printed page). Lean names are relative to `Acemoglu.OptimalControl`.
Every book item is located in the [source map](source-map.md).

**Scope (programme decision 6).** Sufficiency theorems (Mangasarian, Arrow; finite and infinite
horizon) are proved in full, and so is the free-endpoint necessary condition (Theorem 7.1) and the
linear saddle-path theorem (Theorem 7.18). Phase 2 proved the maximum principle with the abnormal
multiplier (Theorems 7.2, 7.3, 7.6, and the corrected Theorem 7.9 in full, from any initial time), necessity
of transversality conditions (Theorems 7.13–7.14) and the stable manifold theorem for flows
(Theorem 7.19). Existence (Theorem 7.17) is stated in corrected form with proved instances; its
general proof is deferred.

## Corrections

1. **Theorem 7.1 (p. 264) and the variation step (p. 262): interiority must be uniform.** Printed:
   `ŷ(t) ∈ Int Y(t)` for each `t`, "we can always find `ε_η`". True: with `ball(ŷ(t), r) ⊆ Y(t)`
   for one `r > 0` the theorem holds (`theorem_7_1`); with pointwise interiority it is false: `Y(t) =
   (−∞, b(t))`, `b((2k+1)/2ⁿ) = 2⁻ⁿ`, `b = 1` elsewhere, `f = y`, `g = 0`: every continuous admissible
   control is `≤ 0`, so `ŷ = 0` is optimal, but `f_y + λg_y = 1` (`theorem_7_1_printed_false`).
   New.
2. **Theorem 7.2 (p. 265) and Theorem 7.6 (p. 272): missing abnormal multiplier**. `f = y`, `ẋ = y²`, `x(0) = x(1) = 0`: `theorem_7_2_printed_false`,
   `theorem_7_6_printed_false`; corrected `theorem_7_2_conclusion`/`theorem_7_6_conclusion` hold
   there with `λ₀ = 0` (`theorem_7_2_abnormal`, `theorem_7_6_abnormal`) and in the normal case `g = y`
   with `λ₀ = 1` (`theorem_7_2_euler_lagrange`). Proved in general (Phase 2):
   `theorem_7_2_statement_holds`, `theorem_7_6_statement_holds` (Fritz John argument with the
   inverse function theorem).
3. **Theorem 7.3 (p. 268): the maximum condition "for all `t`, all `y ∈ Y(t)`" is false**. With `Y(t) = (−1/2, 1/2)` except `Y(1/2) = ℝ`, `f = y⁴ − y²`,
   `g = 0`, `ŷ = 0` is optimal but `H(2) = 12 > H(0)` at `t = 1/2` (`theorem_7_3_printed_false`).
   Proved when `H` is concave in `y` (`theorem_7_3`); the general statement for a constant convex `Y`
   is proved (`theorem_7_3_statement_holds`, Phase 2, continuous needle variations). Also: the theorem is derived from Theorem 7.1 (it includes
   `λ(t₁) = 0`), not 7.2 as the text says.
4. **Theorem 7.5 (p. 270), Theorem 7.8 (p. 273), Exercise 7.8: the maximum condition is missing.**
   Printed (p. 269): an interior pair satisfying (7.13)–(7.15) has `M(t, x̂, λ) = H(t, x̂, ŷ, λ)`.
   False: `H_y = 0` only makes `ŷ` critical. `f = y²`, `g = 0`, `Y = [−1, 1]`, `ŷ = 0`, `λ = 0`: `M = 1`
   is concave but `y = 1` does better (`theorem_7_5_printed_false`). Corrected: assume
   `M(t, x̂, λ) = H(t, x̂, ŷ, λ)` (`theorem_7_5`, `theorem_7_8`, `exercise_7_8`). New.
5. **Theorems 7.5, 7.8: uniqueness of the pair is false**: `f = −x²`, `g = 0`,
   `Y = ℝ`, every control optimal (`theorem_7_5_printed_unique_false`); only the state path is unique
   (`theorem_7_5_unique`, `theorem_7_8_unique`). Theorem 7.4/7.7 uniqueness (strict joint concavity)
   is correct among continuous-control competitors (`theorem_7_4_unique`, `theorem_7_7_unique`);
   among arbitrary measurable controls it holds only up to null sets.
6. **Exercise 7.1 (p. 301): ill-posed**: `λ` arbitrary; `f = g = 0`, `λ = t`
   (`exercise_7_1_printed_false`). Corrected: `λ` satisfying (7.9) with `g_y ≠ 0` (`exercise_7_1`).
7. **Exercise 7.2 (p. 301): false without concavity**. `f = xy − (y² − 1)²`, `ẋ = 0`, `x(0) = 0`: `(0, 1)` optimal, `M(x) ≥ |x|`,
   `M(0) = 0`, so `M` is not differentiable at `x̂ = 0` (`exercise_7_2_printed_false`). Corrected
   under Arrow's hypotheses (`exercise_7_2`, `finiteHorizon_envelope_hasFDerivAt`).
8. **Exercise 7.9 (p. 302): false**. Free endpoint: `λ(t₁) = 0`
   (`exercise_7_9_printed_false_free`); fixed endpoint: `f = x − y²/2`, `ẋ = y`, `x(0) = 0`,
   `x(1) = −2`, `λ = −3/2 − t < 0` (`exercise_7_9_printed_false_fixed`; optimality proved by
   `theorem_7_4_fixed`). Corrected: free endpoint, `λ > 0` on `[0, t₁)` (`exercise_7_9`,
   `exercise_7_9_free`).
9. **Example 7.1 (p. 266) misprints**: `λ̇ = −r` should be `λ̇ = −rλ`;
   `u′(ĉ) = βrλ` with `β = exp(−ρt)` should be `β = exp(+ρt)`; `R` and `r` mixed; also
   "`u : [0, 1] → ℝ`" should be a utility on consumption levels (we use `u : ℝ → ℝ`, `C¹`, concave).
   Lean: `example_7_1_costate`, `example_7_1_euler`.
10. **Proof of Theorem 7.5 (p. 270) misprints**: for the
    competitor `∫ M(t, x, λ) = W + ∫ λg` should be `≥` (the formal proof uses `H ≤ M`), and the
    second line of (7.18) cites (7.15) for `−λ̇`; it is (7.14). Not separately formalised.
11. **Exercise 7.3 (p. 301) misprints**: `∂²F/∂ẋ∂t` should be the total
    derivative `d/dt (∂F/∂ẋ)`; "subject to `x(t) = 0`" should be the endpoint conditions; `dx` should
    be `dt`. Lean: `exercise_7_3` (true statement).
12. **Exercise 7.4 (pp. 301–302) misprints**: the E–L equation is
    `d/dt [x′(1 + x′²)^{−1/2}] = 0`, printed `d/dt [x′(1 + x′²)] = 0`; limits `z₁, z₂` vs `z₀, z₁`. Both
    equations force `x′` constant for `C¹` paths, so the conclusion is unaffected (`exercise_7_4`).
13. **Exercise 7.6 (p. 302)**: `β` (a discrete-time discount factor) for `ρ`. Lean:
    `exercise_7_6` (in terms of `ρ`).
14. **Theorem 7.6, (7.27) (p. 272)**: `x(1) = x₁` should be `x(t₁) = x₁`. Theorems 7.6–7.8 are
    stated for (7.23), i.e. the fixed terminal state; (7.25)–(7.27) carry no transversality
    condition, consistent with that. Not a mathematical error. No
15. **Thm 7.9, p. 276**. Printed: every optimal pair admits λ with the maximum
   principle and (7.34)–(7.35). True: only with a multiplier λ₀ ≥ 0, (λ₀, λ) ≠ 0 (Halkin). Lean:
   `theorem_7_9_printed_false` (f = y, g = −y², x₀ = x₁ = 0), corrected `InfHorizonMaxPrincipleMult`
   with instances; proved in full, with the maximum condition, from `t₀ = 0` (`theorem_7_9`) and from any
   `t₀` (`theorem_7_9_general`), via the fixed-endpoint maximum principle with λ₀
   (`fixedEndpoint_maxPrinciple`). Earlier partial results: `theorem_7_9_multiplier` (no maximum
   condition) and `theorem_7_9_concave`.
16. **§7.3.3, p. 283**. Printed: (7.35) follows from differentiating (7.42) with respect to x. But
   (7.42) holds only along x̂; the correct step uses the HJB inequality at all nearby states (it
   comes from the needle/DP inequality from every state) and that x̂(t) maximises it. Lean:
   `section_7_3_3_costate`. Also Thm 7.10 "for all t ∈ ℝ": only t > t₀ where V is differentiable,
   ŷ continuous and x̂ differentiable (`theorem_7_10`).
17. **Thms 7.11, 7.12, p. 278**. Printed: "unique global maximum" under
   concavity. True: optimality; with strict joint concavity of H the state is unique and the
   control a.e. unique (`theorem_7_11_unique`); with strict concavity of M only the state is unique
   (`theorem_7_12_unique_state`). Counterexamples: `theorem_7_11_printed_false`,
   `theorem_7_12_printed_false` (f = g = 0), `theorem_7_12_strict_control_not_unique`
   (f = −x², g = 0). The transversality condition can be weakened to liminf λ(x̂ − x̃) ≤ 0.
18. **(7.39) and Thm 7.13, pp. 278, 284**. Printed:
   existence of lim V(t, x̂(t)) gives lim H = 0. False: f = a(t) − y², g = y,
   a(t) = sin(eᵗ)e^{−t} − cos(eᵗ) (C¹, ∫a converges, a(log 2πn) = −1); λ ≡ 0 is forced, H = a.
   Lean: `theorem_7_13_printed_false`. The proof's trichotomy is a non sequitur; what is true:
   H(t) = −V_t(t, x̂(t)) (`theorem_7_13_hamiltonian_eq`), so lim H = 0 iff lim V_t = 0
   (`theorem_7_13_iff`); lim V(t, x̂(t)) = 0 always holds (`infHorizonValue_along_tendsto_zero`).
   For discounted problems (7.55) holds under the book's differentiability assumption
   (`theorem_7_14_tvc_7_55`).
19. **Thm 7.14, (7.52)–(7.54), p. 286, and Ex 7.13**. Printed: necessary
   for every C¹ discounted problem. False (abnormal case F = y, G = −y²):
   `exercise_7_13_printed_false`; normal case `exercise_7_13`.
20. **Thm 7.14, (7.56), p. 286**.
   Printed: with weakly monotone f, g, lim e^{−ρt}μx̂ = 0. False whenever the terminal constraint
   binds at x₁ ≠ 0: max ∫e^{−t}y, ẋ = −e^y, x(0) = 1, lim x ≥ 1/2 (F, G weakly monotone and C¹, Ĥ
   concave): the unique multiplier is μ = 2eᵗ and e^{−t}μx̂ → 1. Lean: `theorem_7_14_printed_false`.
   The proof's step "κ lim x̂ = 0" fails. Corrected form: lim e^{−ρt}μ(x̂ − x₁) = 0, proved in general (Phase 2)
   under concave scaling about `x₁` (Kamihigashi 2001), with μ(t) a supergradient of `V(0, ·)` at
   `x̂(t)`: `theorem_7_14_corrected` (and `_limsup`, `_concave`, `_growth`); general problems
   `theorem_7_13_corrected`. The instance `theorem_7_14_corrected_tvc_instance` follows from it
   (`theorem_7_14_corrected_tvc_instance_general`).
   For the costate of (7.52)–(7.53) itself: `theorem_7_14_envelope_tvc`.
21. **Thms 7.15, 7.16, p. 288**. Printed:
   (7.52)–(7.54), (7.56), concavity, weak monotonicity and existence of lim V give the unique
   global maximum. False: same problem with x₁ = −1/2 and candidate exhausting to 0
   (x̂ = e^{−t}, μ = eᵗ) satisfies everything but payoff −1 < log(3/2) − 1 (exhausting to −1/2).
   Lean: `theorem_7_15_printed_false`, `theorem_7_16_printed_false`; "unique":
   `theorem_7_15_printed_false_unique`. Corrected with μ ≥ 0 and competitors x̃ ≥ 0 eventually:
   `theorem_7_15`, `theorem_7_16`.
22. **Thm 7.17, p. 290**.
   Printed (7.59) takes controls Lebesgue integrable on ℝ₊; then Y = {−1, 1} admits no feasible
   control, so a chattering example with `Y = {−1, 1}` does not apply literally. Under the printed reading
   Thm 7.17 is still false: f = y, g = 0, Y = {0, 1}: sup 1 not attained
   (`theorem_7_17_printed_false`). Under the measurable (local) reading it fails for lack of
   convexity (chattering, `theorem_7_17_printed_false_nonconvex`). Corrected: measurable controls,
   Y convex, g affine and f concave in y (Filippov–Cesari): `ExistenceFilippovCesari`, instance
   `existence_filippovCesari_instance`; proof deferred.
23. **Ex 7.15, p. 303** (misprint). "(x̂, ŷ)_{t≥s} optimal from x(s) = x₀" should be the time-shifted
   pair t ↦ (x̂(t − s), ŷ(t − s)) (or the tail from x̂(s)). Lean: `exercise_7_15`,
   `lemma_7_1_tail_optimal`.
24. **Ex 7.14(5), p. 303**. Asks to derive (7.45), which is false in general (item 4).
25. **Ex 7.17, p. 304**. Lean: `exercise_7_17_printed_false`,
    `exercise_7_17_not_unique`; intended x(1) = 0: `exercise_7_17_corrected`.
26. **Ex 7.18, p. 304**. "No continuously differentiable solution": true, and stronger — no
    solution with continuous control at all (`exercise_7_18`).
27. **Ex 7.19, pp. 304–305**. The problem is unbounded
    (`exercise_7_19_no_optimum`, constant controls give ≥ 2√c/ρ); the claimed point violates
    (7.52) unless ρ = 1 (`exercise_7_19_claimed_violates_7_52`); (4) misses "= 0"; the true
    claims of (4): `exercise_7_19_part4`. Also (1): F = 2√y + x²/2 is not C¹ at y = 0 (not
    formalised).
28. **Example 7.3, p. 289**. "lim x̂ = 0 along any optimal path" is asserted, not shown; Lean takes
    x̂ → 0 as hypothesis and proves optimality against competitors with positive consumption
    (the book's u is defined on nonnegative consumption) (`example_7_3`).
29. **Thm 7.12/7.16**: M is defined as a max over Y(t) although (7.30)/(7.49) have y ∈ ℝ (minor);
    7.16's "and which leads to (7.56)" is garbled.
30. §7.7, p. 291. Printed: one may restrict to `k(t) ∈ [0, k̄]` (`f'(k̄) = δ`) without loss of
   generality. True: impossible when `k(0) > k̄` (fails at `t = 0`); harmless only once
   `k ≤ k̄`. Counterexample: `section_7_7_restriction_printed_false`.
   Also p. 292: "`Ĥ` strictly concave" — proved: concave (`section_7_7_concave`), which is all
   Thm 7.15 needs.
31. §7.8, p. 292. Printed: `φ` strictly increasing, strictly convex, `φ(0) = φ'(0) = 0`.
   Inconsistent: strict convexity and `φ'(0) = 0` force `φ` to decrease on `i < 0`.
   `qTheory_phi_strictMono_printed_false`. Consequently `f(k) - i - φ(i)` is not monotone in `i`
   and the appeal to Thm 7.14's "weak monotonicity" is unjustified.
   The formal results use `φ'` strictly increasing, `φ'(0) = 0`, `φ'' > 0` only.
32. Theorem 7.18, p. 294. Printed: an `m`-dimensional *subspace* `M` of initial values with
   convergent solutions. True: the affine subspace `x* + E`, `E` the real stable subspace
   (`theorem_7_18`, `theorem_7_18_affine`). Counterexample to the linear-subspace reading:
   `ẋ = x - 1` (`n = 1`, `m = 0`, `M = {0}`; solution `1 - e^t` diverges),
   `theorem_7_18_printed_false`. Also: `m` must count eigenvalues with algebraic multiplicity
   (`stableEigenCount`).
33. Theorem 7.19, p. 295. Printed `F(x*) = 0`; should be `G(x*) = 0`.
34. §7.8, p. 296. Printed: the `i̇ = 0` locus "can be nonmonotonic"; only near the steady state is
   it downward sloping. True (for adjustment cost `φ(i)`): it is strictly decreasing everywhere,
   since `f'` is strictly decreasing and `φ'` strictly increasing (`exercise_7_24_2`). New.
35. §7.8, p. 296. Printed: `lim e^{-rt} q k ≥ lim e^{-rt} e^{(r+δ)t} = lim e^{δt}`. The growth rate
   of `qk` only tends to `r + δ` (from below, `f'(k)/(1+φ') → 0`), so the displayed bound does not
   follow as written. True: `e^{-rt} q k → ∞` (growth rate eventually `≥ r + δ/2`),
   `qTheory_tvc_violation`. New (minor; conclusion unaffected).
36. Exercise 7.24(1), p. 306. Ill-posed: `φ'' = 0` contradicts strict convexity, and a jump in `k`
   is not an admissible path (`k̇ = i - δk` with `i` a function). Proved: with `φ' = 0` the
   necessary conditions hold only if `k(t) = k̂` for all `t ≥ 0`, so no admissible path exists from
   `k(0) ≠ k̂` (`exercise_7_24_1`, `exercise_7_24_1_no_path`).
37. Exercise 7.24(6), p. 306. Printed "`i̇ ≥ 0`"; irreversibility means `i ≥ 0`: `exercise_7_24_6`.

## Deferred and not formalised

* Phase 2: the general maximum condition and the fixed-endpoint necessary conditions with `λ₀`,
  scalar and vector, are proved (`theorem_7_2_statement_holds`, `theorem_7_3_statement_holds`,
  `theorem_7_6_statement_holds`; Exercises 7.5, 7.10). Necessity holds against continuous-control
  competitors (a weaker optimality hypothesis). With piecewise-continuous controls, vector states,
  any `Y(t)` and any linear terminal condition: `piecewise_maxPrinciple`.
* Piecewise-continuous controls are covered for Theorems 7.2, 7.3, 7.6, 7.9 (necessity) and 7.4,
  7.5, 7.7, 7.8 (sufficiency, with kinked states); see the `_piecewise` theorems. For a fixed
  terminal state, optimality among continuous controls does not imply optimality among
  piecewise-continuous ones (`fixedEndpoint_continuous_not_piecewise`), so both sets of theorems are
  kept; neither contains the other. Not proved: the maximum condition for a vector state with a
  fixed endpoint when the control is optimal among continuous competitors only.
* The state constraint `a(t) ≥ 0` of Example 7.1 is not modelled (optimality is proved in the larger
  set without it, which implies optimality with it).
* No concrete closed-form instance of Example 7.1 with a `C¹` utility on `ℝ` (e.g. CARA) was written;
  Exercise 7.6's closed form is done for log utility as an algebraic consequence of the Euler rule.
- Theorem 7.9 (corrected) is proved for continuous controls (`theorem_7_9`) and, with vector states,
  for piecewise-continuous ones (`theorem_7_9_piecewise`). Filippov–Cesari existence (corrected 7.17) stays stated as
  a Prop with proved instances.
- TVC necessity (corrected 7.13/7.14) holds for the costate of the maximum principle itself: for
  concave problems with `g_y ≠ 0`, an interior control and a finite value, `λ(t) = V_x(t, x̂(t))`
  (`costateEnvelope_hasDerivAt`, `theorem_7_9_envelope`, `theorem_7_14_envelope_tvc`,
  `costateEnvelope_growth_tvc`). Concavity, `g_y ≠ 0` and interiority cannot be dropped
  (`costateEnvelope_*_counterexample`). Concavity is required of the payoff as a function of state
  and velocity, which covers affine `g` and the growth model, not a general nonlinear `g`. The
  version with a supergradient as hypothesis is in `TVCNecessity`.
- Ex 7.14(2)–(4) (free-terminal-time variational derivation), Ex 7.20(2), Example 7.2's claim that
  optimal paths converge to the golden rule, Ex 7.19(1) non-differentiability of √y at 0.
- Ex 7.21(2): "proportional weights" is taken as the definition of time consistency
  (`TimeConsistentDiscount`); that agreement of rankings for all payoff streams forces
  proportionality is not formalised.
- Sufficiency is for competitors with piecewise-continuous-type controls (derivative off a
  countable set) and convergent payoff integrals, per the book's assumptions.
* Theorem 7.19 in general: proved in Phase 2 (`theorem_7_19`; modules ExponentialDichotomy,
  LyapunovPerron, StableManifoldFlows) by the Lyapunov–Perron integral equation, not by the time-1
  map. `E` is the stable subspace of `DG(x*)`, `F` the unstable one (in fact `E ⊕ F = ℝⁿ`,
  `dichotomy_isCompl`), `B` a small open ball.
  Tangency of the graph to `E` at `x*` and the converse (every solution staying near `x*` lies on
  it) are proved in `theorem_7_19_converse` (modules LyapunovPerronConverse,
  StableManifoldConverse). Convergence alone puts a solution on the local graph only from some date
  on (`eventually_mem`), since it may leave the neighbourhood and return. Not shown: smoothness of
  `h` away from `0` (it is Lipschitz, and differentiable at `0`).
* Exercise 7.23(2) necessity and 7.23(3) transition from `x(0) ≠ x*`: see the source map.
* Exercise 7.24(6) dynamic path with the irreversibility corner: only the static Hamiltonian
  maximisation is proved.
* The §7.8 firm problem is set up with `k > 0`, and convergent solutions of (7.61), (7.64) with
  `q ≥ 0` eventually are proved optimal, with `V'(k) = q`, (7.67) (`equation_7_67_convergent`). Not
  proved: that every optimal path satisfies (7.62)–(7.64).
* Exercise 7.24(4) is proved for the nonlinear system along any convergent solution; the
  existence of the convergent solution (the stable arm) is Theorem 7.19's content and is not
  proved for general `f, φ` (non-vacuity is shown by the explicit linear instance
  `exercise_7_24_4_instance`). For any `C¹` planar field with `det DG(x*) < 0` the stable arm now
  exists (`theorem_7_19_saddle2`); it is not wired to `QTheoryPath`, which would need the q-system
  as a global `C¹` field on `ℝ²` (`f, φ` of class `C²`).
