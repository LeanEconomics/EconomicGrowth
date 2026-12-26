# Corrections and departures: Acemoglu Appendix B

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Appendix Chapter B, "Review of Ordinary Differential Equations", MS pp.
1160–1178 ("MS p." = the manuscript's printed page). Lean names are relative to
`Acemoglu.DifferentialEquations`. Every book item is located in the [source map](source-map.md).

## Corrections

1. **Theorem B.4 (Leibniz's rule), MS p. 1164 — false as printed.** Printed: `f` continuous in
   `x` and differentiable in `y` at `y₀` (with `a, b` differentiable at `y₀`) gives the formula.
   True: with `f` and `∂f/∂y` jointly continuous (and `a, b` differentiable at `y₀`) the formula
   holds, `theorem_B_4`; constant limits also `theorem_B_4_const` and the dominated form
   `theorem_B_4_dominated`. Counterexample `theorem_B_4_printed_false`: the moving bump
   `f(x,y) = 6 max(0, x(|y|-x))/|y|³` on `[0,1]`, `y₀ = 0`: each `f(·,y)` is continuous, each
   `f(x,·)` vanishes near `y = 0` (so is differentiable at `0` with derivative `0`), but
   `∫_0^1 f(x,y)dx = 1` for `0 < y ≤ 1` and `0` at `y = 0`; the printed hypotheses are even
   strengthened (continuity in `x` on all of ℝ, differentiability for every `x`).
2. **Text before (B.6), MS p. 1165 — misprint.** Printed: divide both sides of `ẋ = ax` by `ẋ(t)`.
   True: divide by `x(t)`, giving `(ln x)' = a` along a positive solution:
   `equation_B_6_log_deriv`. (Prose slip, no counterexample.)
3. **Exercise B.3, MS p. 1177 — wrong substitution, and needs `a ≠ 0`.** Printed: define
   `y(t) = x(t) - b/a`. With that `y`, `ẏ = ay + 2b`, not homogeneous. True: `y = x + b/a` turns
   (B.9) into `ẏ = ay` (`exercise_B_3`), giving (B.10) (`equation_B_10`). Counterexample to the
   printed substitution: `exercise_B_3_printed_false` (`a = b = 1`, steady state `x ≡ -1`). (Checked on the rendered page.) The need for `a ≠ 0` (also in (B.10)): `equation_B_10_needs_a_ne_zero`. Dividing
   by `y` also needs `y ≠ 0`; the Lean proof avoids division.
4. **(B.14), MS p. 1168 — misprint.** Printed: `A(t)` and `B(t)` are `n × n` matrices. True: `B(t)`
   is an `n`-vector (otherwise `A(t)x(t) + B(t)` is not defined). Lean: `theorem_B_6` takes
   `B : ℝ → E`.
5. **Example B.1, MS p. 1171 — misprint.** Printed: `x² - 1 = t⁴ + t³ + t² + 1 + c` with `c = 0`.
   True: `x² - 1 = t⁴ + t³ + t² + t + c`, `c = 0` (the final answer printed is right). Lean:
   `example_B_1`, `example_B_1_unique` (via `y² - (t⁴+t³+t²+t+1)` constant); the printed relation
   holds for no constant `c`: `example_B_1_printed_false`.
6. **Theorem B.7 (Grobman–Hartman), MS p. 1170 — imprecise.** Printed: an "open set of
   trajectories" `U` and a one-to-one continuous `h : U → V` "preserving the direction of
   trajectories". Precise form: neighbourhoods `U ∋ x*`, `V ∋ 0`, a homeomorphism `h : U → V`,
   `h(x*) = 0`, carrying trajectories of `ẋ = G(x)` in `U` to trajectories of `ẏ = DG(x*)y` in `V`
   and back, with time preserved: `GrobmanHartmanConclusion`, `GrobmanHartmanStatement` (the
   linearised system is `ẏ = DG(x*) y` in the coordinates `y = h(x)`, `h(x*) = 0`). Stated with
   instance (`theorem_B_7_linear`, `theorem_B_7_tanh`); general proof deferred (decision 6).
7. **Theorem B.8 / B.10 (MS pp. 1173–1174).** Printed: g continuous and Lipschitz on `X × D` ⇒ local
   unique solution through `x₀`. Needs `x₀` interior to `X`. Counterexample
   `X = [0, ∞)`, `g ≡ −1`, `x₀ = 0`: the only solution `x(t) = −t` leaves `X` for every `t > 0`.
   Corrected: `theorem_B_8`, `theorem_B_10` (hypothesis `X ∈ 𝓝 x₀`); counterexample
   `theorem_B_8_printed_false`.
8. **Theorems B.9 / B.11 (MS pp. 1173–1174)**. Lipschitz on `X × D`, D compact,
   does not give a solution on all of D for a proper subset X. Counterexample `g ≡ 1`, `X = [-1, 1]`,
   `D = [-2, 2]`, `x₀ = 0` (and the same with X the unit ball in ℝ¹ for B.11). Corrected (X = ℝ / ℝⁿ):
   `theorem_B_9`, `theorem_B_11`; counterexamples `theorem_B_9_printed_false`, `theorem_B_11_printed_false`.
   For `X` open, a solution on all of `D` in `X` exists (and is then unique) if and only if some
   compact `K ⊆ X` contains `x₀` and every solution in `X` on a subinterval of `D`:
   `theorem_B_9_open`, `theorem_B_11_open`. For `X = [l, u]`, `D = [0, b]`,
   `g(l, t) ≥ 0 ≥ g(u, t)` suffices: `theorem_B_9_invariant_interval`.
9. **Theorem B.12 (Peano, MS p. 1174).** Printed for arbitrary `X`; false unless `X` is open (or x₀
   interior): `g ≡ −1` on `[0, ∞)` again. Counterexample `theorem_B_12_printed_false`. Corrected (X
   open): `theorem_B_12`; systems `theorem_B_12_system` (Phase 2).
10. **Theorem B.13 (MS p. 1174)**. False without uniqueness: `ẋ = 2√|x|`,
   `x(0) = 0` on `D = [-1, 1]` has solutions `0` and `t|t|`; with `g̃ = g`, `x̃₀ = x₀` the conclusion fails
   for `ε = 1`. Corrected (Lipschitz g on ℝ × D): `theorem_B_13`, `theorem_B_13_system`; counterexample
   `theorem_B_13_printed_false`. (Note the book's B.13 also says "solution to (B.25)" for a scalar g.)
   Phase 2: corrected with uniqueness of the unperturbed solution (Kamke), `theorem_B_13_kamke`,
   `theorem_B_13_kamke_system`. Uniqueness is required on every subinterval `[c, d] ∋ 0` of `D`
   (`KamkeUniqueness`), not only on `D`: the compactness argument produces a limit solution on a
   subinterval ending at an exit time, and such a solution need not extend to all of `D` (blow-up).
   Lipschitz `g` satisfies it (`kamkeUniqueness_of_definition_B_1`); a non-Lipschitz instance is
   `theorem_B_13_kamke_sqrt`.
   On an open state set `X`, with `g` continuous on `X × D` only: `theorem_B_13_kamke_open`,
   `theorem_B_13_kamke_open_system`. Uniqueness is among solutions in `X` on subintervals
   (`KamkeUniquenessOn`); `g̃` need be close to `g` only on a compact tube about the unperturbed
   solution, and the perturbed solution on all of `[a, b]` is proved to exist.
11. **(B.18) for difference equations / Theorem B.15 (MS p. 1176)**.
   `Φ(t, s) = X(t)X(s)⁻¹` and `Φ(t, t) = I` need every `A(t)` invertible: with `n = 1`, `A ≡ 0`,
   `B ≡ 1`, `X(0) = I` the fundamental matrix `X(1) = 0` is singular and the formula with
   `X(t)X(s+1)⁻¹` gives `x(1) = 0` instead of `1`. Product form `Φ(t, s) = A(t−1)⋯A(s)` needs nothing:
   `theorem_B_15`; inverse form under invertibility: `theorem_B_15_fundamental_inverse`; counterexample
   `theorem_B_15_printed_false` (Lean's total `⁻¹`, `0⁻¹ = 0`) and `theorem_B_15_printed_false_singular`.
12. **Exercise B.10 (MS p. 1178)**. `H : ℝⁿ → ℝ` is applied to `n + 1` arguments
   (including `t`): ill-typed rather than false. Stated with `H : ℝⁿ → ℕ → ℝ`: `exercise_B_10`; the
   autonomous reading is `exercise_B_10_autonomous`.
13. **Misprints.** Theorem B.15 is titled "… Linear Differential Equations"; it concerns difference
   equations. Definition B.2 refers to "(B.24)"; it means the system (B.25). Theorem B.13 refers to
   "(B.25)" while g is scalar (B.24). "knwo" (§B.7).

## Minor readings (no correction)

Minor readings (not corrections): in (B.11) `exp(∫_0^s a)^{-1}` is read as `(exp ∫_0^s a)⁻¹`
(rendered page checked); Theorem B.1 assumes Riemann integrability, the Lean version uses interval
(Lebesgue) integrability, which is weaker; (B.7)/(B.8) need `a` continuous for the derivative
computation (the book says "bounded"; for merely bounded `a` the derivative of `∫_0^t a` need not
exist at every `t`), Lean assumes `a` continuous.

## Formalisation choices

* All scalar ODE statements are on the whole real line (the book uses `t ≥ 0` or an interval `D`).
* Systems are stated for continuous linear operators on a real Banach space `E`; `n × n` matrices
  act on `ℝⁿ = Fin n → ℝ` through `matrixCLM` (used in `theorem_B_5`).
* The state-transition matrix is a `Prop`-valued hypothesis `IsStateTransition A Φ` (the book
  defines it by (B.15) without proving existence for general `A(t)`); proved instances for
  constant `A` and for `A(t) = a(t) I` with continuous scalar `a`. All its properties
  ((B.17), (B.18), semigroup, invertibility) and Theorem B.6 are proved from (B.15) plus
  continuity of `A` (uniqueness of linear solutions, `linearODE_unique`, via Mathlib's
  `ODE_solution_unique_of_mem_Ioo` with a local Lipschitz bound).
* Theorem B.6 is proved without Leibniz's rule: `Φ(t,s) = Φ(t,0)Φ(0,s)`, so
  `∫_0^t Φ(t,s)B(s)ds = Φ(t,0)∫_0^t Φ(0,s)B(s)ds` and the product rule applies.
* Exercise B.7: "fundamental set of solutions" (linearly independent columns) is taken as
  `X(s)` invertible at one time `s`; `equation_B_18_isUnit` shows it is then invertible at every
  time (Liouville).

## Closed in Phase 2

- The general case of §B.4 local stability, every eigenvalue of `DG(x*)` with negative real part,
  is proved in the Chapter 2 project (it needs Ch 2's `IsHurwitzMatrix`, and Ch 2 depends on this
  project): `Acemoglu.Solow.section_B_4_local_stability_hurwitz(_matrix)`, with
  `‖x(t) − x*‖² ≤ C‖x(0) − x*‖²e^{−μt}`. The constant `C` cannot be `1` in general, so the
  unit-constant form of `section_B_4_local_stability` is the dissipative special case:
  `Acemoglu.Solow.section_B_4_unit_constant_dissipative` and
  `Acemoglu.Solow.section_B_4_unit_constant_fails_jordan` (the Hurwitz Jordan block
  `[[−1, 4], [0, −1]]`, every `μ > 0`). Only differentiability at `x*` is used, not the book's C¹.

- Theorem B.12 (Peano) is proved for open `X`, scalar and systems (`theorem_B_12`,
  `theorem_B_12_system`; general finite-dimensional `peano_existence`), by `C¹` approximation,
  Picard–Lindelöf on a common window and Arzelà–Ascoli (`ODECompactness`).
- Theorem B.13 is proved under Kamke's uniqueness hypothesis (`theorem_B_13_kamke`,
  `theorem_B_13_kamke_system`; general `kamke_continuous_dependence`), also with `g` continuous only
  on `X × D`, `X` open (`theorem_B_13_kamke_open`, `theorem_B_13_kamke_open_system`).
- Theorems B.9 and B.11 on a proper subset `X`: `theorem_B_9_open`, `theorem_B_11_open`,
  `theorem_B_9_invariant_interval`.

## Deferred (programme decision 6) and not formalised

- Theorem B.7 (Grobman–Hartman): stated precisely (`GrobmanHartmanConclusion`,
  `GrobmanHartmanStatement`) with two proved instances (`theorem_B_7_linear`, `theorem_B_7_tanh`);
  the general proof is deferred. Differentiable dependence of the flow on initial conditions, an
  ingredient of it, is proved (Phase 2) in `FlowDifferentiability` (`flow_hasStrictFDerivAt`,
  `flow_contDiffAt_one`).
- Theorem B.5's "m-dimensional subspace" is proved in coordinates (`theorem_B_5_tendsto_zero_iff`),
  not as a dimension statement.
- Theorem B.9 on an interval `X = [l, u]` that solutions cannot leave
  (`theorem_B_9_invariant_interval`) is scalar; there is no such version for a box in `ℝⁿ`.
