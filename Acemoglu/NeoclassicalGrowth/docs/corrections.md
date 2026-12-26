# Corrections and departures: Acemoglu Chapter 8

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 8, "The Neoclassical Growth Model", MS pp. 309–344 ("MS p." =
the manuscript's printed page). Lean names are relative to `Acemoglu.NeoclassicalGrowth`. Every book
item is located in the [source map](source-map.md).

## Corrections

1. **(8.19), p. 317.** Printed: `c(0) = ∫_0^∞ exp(−((1−θ)r̄/θ − ρ/θ + n)t)dt · [a(0) + PV w]`.
   True: `c(0) = [∫_0^∞ exp(((1−θ)/θ)∫_0^t r − (ρ/θ − n)t)dt]⁻¹ [a(0) + PV w]` (inverse, and
   the exponent has the opposite sign). Constant `r`: `c(0) = λ(a(0) + PV w)`,
   `λ = (ρ − (1−θ)r)/θ − n`; log: `(ρ − n)`. Lean: `equation_8_19`,
   `equation_8_19_constant_rate`; counterexample `equation_8_19_printed_false` (for constant
   `r`, whenever the correct integral converges, `λ > 0`, the printed one diverges; so the two
   are never both finite).
2. **Assumption 3, p. 309.** Printed: "concave". The Euler equation
   (8.14) divides by `ε_u(c) = −u''(c)c/u'(c)`, which vanishes where `u'' = 0`; Assumption 3
   (strictly increasing, concave, C², both Inada limits) allows this. True: (8.14) needs
   `u''(c) < 0` (`equation_8_14`, `equation_8_16` assume it). Counterexample:
   `assumption_3_printed_false` with `u(c) = log c + 1/c − 1/(6c²)`,
   `u'(c) = (3c² − 3c + 1)/(3c³) > 0`, `u''(c) = −(c − 1)²/c⁴ ≤ 0`, `u''(1) = 0`.
3. **Exercise 8.19, p. 342.** Printed: the government budget
   `ḃ = r b + g − T` with the no-Ponzi-game condition at the rate `r − n`. With `n ≠ 0` this
   mixes aggregate and per-capita units: the present value of taxes at the household's rate
   `r − n` is then not pinned down, and Ricardian equivalence fails. True: per capita,
   `ḃ = (r − n)b + g − T` (or `n = 0`); then `PV(T) = b(0) + PV(g)` and any two admissible tax
   paths give the same `c` and `k`. Lean: `exercise_8_19`, `exercise_8_19_tax_pv`;
   counterexample `exercise_8_19_printed_pv_differs` (`r = 2`, `n = 1`, `g = 0`: `b ≡ 0`,
   `T ≡ 0` and `b = t`, `T = 2t − 1` both satisfy the printed constraints; PVs `0` and `1`).
4. **Exercise 8.20, p. 342.** Printed: "characterize the steady state
   equilibrium" for an arbitrary world rate `r*`. True: a steady state exists iff `r* = ρ`
   (otherwise `c` grows or shrinks at `(r* − ρ)/θ` for ever). Lean:
   `exercise_8_20_steady_state`, `exercise_8_20`; counterexample
   `exercise_8_20_printed_false`.
5. **Minor, p. 314 (wording, no Lean counterexample).** Definition 8.2 has the household
   maximise subject to (8.10), while §8.2.2 says "subject to (8.7) and (8.11)". The formal
   definition uses (8.10) and derives (8.11) from the TVC (`household_sufficiency`,
   `household_tvc_iff_strict_npg`), as the text itself then does.

## Proposition 8.4 with disinvestment: method

`proposition_8_4` (SaddlePath.lean). Full result, no residual gap: for every `k₀ > 0` there is a
solution of (8.24)–(8.25) (costate and Euler forms) with positive capital and the TVC, converging to
`(k*, c*)`, strictly monotone in both coordinates on each side, catching-up optimal against every
feasible path (positive continuous consumption, `k ≥ 0`, any sign of investment), and unique among
solutions with positive capital that satisfy the TVC or converge to the steady state.

Route (not the suggested time-reversal; simpler): *tilt the technology*. `f̃ = f + B·h_K`,
`m̃ = m + B`, where `h_K(k) = ∫₀ᵏ (1 − smoothTransition(s − K)) ds` equals `k` on `[0, K]`, is concave
and C^∞ with slope → 0. On `[0, K]` the tilted resource constraint equals the true one, and EG's
irreversibility constraint becomes `c ≤ f(k) + Bk` (disinvestment up to `Bk` allowed). The tilted
economy satisfies `CassPrimitives` with the same steady state, so EG's certified optimum exists.
`saddle_tilt_interior`: for `B` large the constraint never binds — a corner date forces
`c ≥ BL`, the costate grows at most at rate `d + m` (Gronwall), so with `u'(∞) = 0` consumption stays
above `f(K) + 1` for a time `K`, exhausting capital: contradiction. This is exactly where
Assumption 3's `u'(∞) = 0` enters (EG's Koopmans obstruction has `u'(∞) > 0`). Sufficiency: AKMM
`mangasarian_planner`. Uniqueness: midpoint argument (`saddle_eq_of_catchingUp`, strict concavity of
`f` and `u`, generalising AKMM `ramseyPhase_unique` to all dates and to capital). Speeds: the
global path also inherits EG's exact local rate (`saddle_exists` last clause, `exercise_8_11_speed`).

## Not formalised and limitations

* Necessity of the household's and planner's Hamiltonian conditions ("Theorem 7.14 applies"):
  Pontryagin necessity is deferred in the programme (Ch 7's Theorem 7.14 is false as printed).
  Everything here uses sufficiency.
* Uniqueness of the optimal growth path (part of "coincides" in Proposition 8.1): not stated
  by the book's argument; would need strict concavity and a uniqueness version of the
  sufficiency theorem (AKMM has none; Ch 7's `theorem_7_11_unique` needs concavity on `ℝ²`).
* Optimality is in the catching-up sense; `HouseholdOptimal.le_of_tendsto` converts it to the
  ordering of convergent objectives.
* Exercise 8.1(2) "intuition", 8.19 "interpret": not formalised (discussion).
* TVC is stated in costate form `e^{−(ρ−n)t}u'(c)k → 0`, not the book's
  `k exp(−∫(f'(k) − δ − n)) → 0` (equal up to the constant `u'(c(0)) > 0`; the conversion needs an
  integral of `f'(k(s))` near `t = 0`, not done).
* Fig. 8.1 off-saddle behaviour not restated for the global path (AKMM covers interior cases).
* Ex 8.10 (1), 8.12, 8.13 (2), 8.15 (1)(2)(5), 8.17 necessity, 8.18 (4), 8.21 dynamics, 8.22,
  8.25 (1): not formalised (reasons in the table).
* Ex 8.25 (3) is for the detrended problem with `θ < 1` (EG's discrete library needs `u` continuous
  at 0); the equivalence with the growing economy is given as the per-period resource and utility
  identities, not as a bijection of feasible sets.
* Prop 8.3 assumes `f̃''(k*) < 0` (pointwise) in addition to strict concavity, for the derivative
  formulas (inverse function theorem); signs of the strict orderings need only strict concavity
  (EG `steady_strictAnti_*`).
