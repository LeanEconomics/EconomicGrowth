# Acemoglu Chapter 2: the Solow growth model, in Lean

This is the `Acemoglu/Solow` proof project in
[LeanEconomics/EconomicGrowth](https://github.com/LeanEconomics/EconomicGrowth). It covers Chapter
2, "The Solow Growth Model", of Daron Acemoglu, *Introduction to Modern Economic Growth* (2008
manuscript of the Princeton University Press 2009 book), MS pp. 31–85, cited by result number and
manuscript page. Run the commands below from this directory.
[Return to the growth library index](../../README.md).

The core of the chapter — existence, uniqueness, stability and comparative statics of the Solow
steady state in discrete and continuous time, the golden rule, Cobb–Douglas dynamics and Uzawa's
theorem — was already formalised in this repository's [SolowSwan](../../SolowSwan/README.md) and
[Uzawa](../../Uzawa/README.md) projects. This project states each of the book's results in the
book's form and proves it from them, and adds what they do not cover:

* Euler's theorem in the book's generality and the passage from Assumptions 1–2 on `F(K, L, A)` to
  the intensive form `f`, including the case `f(0) > 0` that the existing projects exclude
  (Propositions 2.2, 2.5, 2.7, 2.9);
* the stability theorems the chapter states for general systems: Theorem 2.3 (a fixed point of a
  map is locally stable when the spectral radius of its derivative is below one), Theorem 2.4 (the
  linear system `ẋ = Ax + b` is globally stable when every eigenvalue of `A` has negative real
  part) and Theorem 2.5 (the linearised version), all in `ℝⁿ`, and Theorem 2.6 for a continuous
  scalar equation;
* the elasticity of substitution, the CES production function and its three limits, and the AK
  model;
* Uzawa's theorem in the book's form (Theorem 2.7 in this manuscript), corrected Corollary 2.4,
  balanced growth with labour-augmenting progress (Propositions 2.11–2.13), and comparative dynamics
  of permanent and temporary shocks;
* the analytic exercises.

Dependencies: `Solow1956` and `DiscreteTime` (SolowSwan), `UzawaModern` (Uzawa) and our
`AcemogluDifferentialEquations` (Appendix B) by path; AKMM's `AKMMSolow` and Miao's
`DifferenceEquations` from [LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming)
by a pinned git require. **22 corrections** to the printed text, most with a Lean counterexample,
are in [corrections](docs/corrections.md), with a note on numbering; every numbered item and all 20
exercises are located in the [source map](docs/source-map.md). The library contains
**266 theorems**.

* **Production** (§2.1, Exercise 2.1): Assumptions 1–2, homogeneity and Euler's theorem
  (Theorem 2.1), the firm's first-order conditions, Proposition 2.1, the intensive form, Example 2.1.
* **DiscreteSolow** (§2.2): the discrete-time model (2.7)–(2.21), Propositions 2.2–2.4 with
  `f(0) ≥ 0`, the corrected saving derivative of Proposition 2.3.
* **Stability** (§2.3): Definition 2.4, Theorem 2.2, Theorem 2.3 in `ℝⁿ`, Corollary 2.1 with its
  global part completed.
* **SolowDynamics** (§2.3, Exercises 2.6–2.7): Propositions 2.5 (with `δ ≤ 1`) and 2.6.
* **ScalarStability** (§2.5, Exercise 2.8): Theorem 2.6 on any interval, Corollary 2.2.
* **LinearStability** (§2.5): Theorems 2.4 and 2.5 for Hurwitz matrices.
* **ContinuousSolow** (§2.4–2.5, Exercises 2.3, 2.4, 2.11, 2.14(4), 2.15): the continuous-time model,
  Propositions 2.7–2.10.
* **CobbDouglasCES** (§2.5, Exercises 2.9, 2.16, 2.17): Example 2.2 (corrected), the elasticity of
  substitution, Example 2.3 and its limits (Leontief limit corrected).
* **SolowExercises** (Exercises 2.2, 2.14): the quartic technology (corrected), the affine technology.
* **NeutralProgressUzawa** (§2.6): Hicks-, Solow- and Harrod-neutral progress, Uzawa's theorem and
  its corollaries, the Cobb–Douglas exception.
* **HarrodNeutralSolow** (§2.6, Exercises 2.18–2.19): Propositions 2.11–2.13.
* **ComparativeDynamics** (§2.7): permanent changes in `s`, `δ`, `n` and a temporary rise in `s`.
* **TechnologyExercises** (Exercises 2.5, 2.12, 2.13, 2.20) and **LandExercise** (Exercise 2.10).

Not formalised: the Kaldor facts and other data, the figures, the heuristic passage from difference
to differential equations, and the discussion parts of exercises (see the source map).

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

`verify.py` builds the library, elaborates all of its source afresh in one file, and checks that
every declaration uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. The
dependencies are pinned in `lakefile.toml` and `lake-manifest.json`.

## Licence

Released into the public domain under the [Unlicense](UNLICENSE).
