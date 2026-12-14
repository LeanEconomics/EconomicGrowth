# Acemoglu Chapter 8: the neoclassical growth model, in Lean

This is the `Acemoglu/NeoclassicalGrowth` proof project in
[LeanEconomics/EconomicGrowth](https://github.com/LeanEconomics/EconomicGrowth). It covers Chapter
8, "The Neoclassical Growth Model", of Daron Acemoglu, *Introduction to Modern Economic Growth*
(2008 manuscript of the Princeton University Press 2009 book), MS pp. 309–344, cited by result number
and manuscript page. Run the commands below from this directory.
[Return to the growth library index](../../README.md).

This repository's [RamseyCassKoopmans](../../RamseyCassKoopmans/README.md) project already proves the
core of the Cass model, but with an irreversible-investment constraint (consumption at most output) and
households that hold only capital. This project formalises the chapter as Acemoglu states it:

* the household holds bonds (assets in `ℝ`) at a time-varying interest rate, with population growth;
  the no-Ponzi condition is equivalent to the lifetime budget constraint, the transversality condition
  implies the strict no-Ponzi condition, and the Euler equation plus transversality is sufficient;
* competitive equilibrium (Definitions 8.1–8.2) and Proposition 8.1, equilibrium = optimum, without
  irreversible investment;
* **Proposition 8.4 globally:** for every positive initial capital stock there is a unique equilibrium
  path, it converges monotonically to the steady state, and disinvestment (consumption above output)
  is allowed. The proof tilts the technology so the Cass library's constraint never binds, which is
  where Acemoglu's assumption `u′(∞) = 0` is needed;
* the steady state and all eight comparative-statics signs (Propositions 8.2–8.3), the saddle-path
  linearisation and the exact speed of convergence;
* balanced growth: CRRA preferences, the detrending lemma that maps labour-augmenting growth to the
  Cass model, Propositions 8.5–8.7, Example 8.2, a fall in the discount rate, capital-income and
  investment taxes, and the analytic exercises.

Dependencies: `RamseyCassKoopmans`, `Solow1956`, `UzawaModern`, our `AcemogluOptimalControl`
(Chapter 7), `AcemogluSolow` and `AcemogluDifferentialEquations` by path; DynamicProgramming's AKMM
`ContinuousTime`, `EulerTransversality` and SLP `DeterministicDynamics` by a pinned git require.
**12 corrections** are in [corrections](docs/corrections.md), among them the misprinted initial
consumption (8.19), the saving rate (8.23), the indirect utility (8.28), and the extra hypothesis
Propositions 8.6–8.7 need when `θ > 1`. Every numbered item and exercise is located in the
[source map](docs/source-map.md). The library contains **167 theorems**.

* **Household** (§8.1–8.2, Exercise 8.2): preferences, budget constraints, the no-Ponzi condition,
  Euler, transversality, consumption paths, household sufficiency.
* **Welfare** (§8.2–8.3): Definitions 8.1–8.2, the planner, Proposition 8.1.
* **HouseholdExercises** (Exercises 8.1, 8.3, 8.19, 8.20).
* **SaddlePath** (§8.5, Exercise 8.11): Proposition 8.4 with disinvestment, the linearisation.
* **SteadyState** (§8.4): Propositions 8.2–8.3, (8.23).
* **Detrending** (§8.6–8.7): Proposition 8.5, Example 8.1, the detrending lemma, Propositions 8.6–8.7,
  Example 8.2, the fall in `ρ`.
* **Taxes** (§8.8–8.9): (8.37), (8.41).
* **Exercises** (Exercises 8.4–8.18, 8.21–8.25).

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
