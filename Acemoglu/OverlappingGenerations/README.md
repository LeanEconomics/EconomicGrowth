# Acemoglu Chapter 9: growth with overlapping generations, in Lean

This is the `Acemoglu/OverlappingGenerations` proof project in
[LeanEconomics/EconomicGrowth](https://github.com/LeanEconomics/EconomicGrowth). It covers Chapter
9, "Growth with Overlapping Generations", of Daron Acemoglu, *Introduction to Modern Economic
Growth* (2008 manuscript of the Princeton University Press 2009 book), MS pp. 345–381, cited by
result number and manuscript page. Run the commands below from this directory.
[Return to the growth library index](../../README.md).

The chapter's models, all formalised here:

* **Shell's example** (Propositions 9.1–9.3): an equilibrium that is not Pareto optimal.
* **The Diamond model** (Propositions 9.4–9.5): the unique steady state with CRRA preferences, and
  global monotone convergence. This is proved for every `θ > 0`, not only the book's `θ ≥ 1`.
* **Overaccumulation and dynamic inefficiency** (Proposition 9.6, with the exact consumption gain).
* **Social security:** funded social security is neutral for general utility (Proposition 9.7), and
  unfunded social security Pareto-improves under dynamic inefficiency (Proposition 9.8), with an
  explicit transition.
* **Impure altruism**, with wealth equalisation across dynasties (Proposition 9.9).
* **Discrete-time perpetual youth.**
* **The Blanchard–Yaari continuous-time model:**
  - the cohort structure, annuities and the consumption function;
  - aggregation over cohorts, by a Leibniz rule for integrals from `−∞`;
  - the unique steady state;
  - Proposition 9.10: for every initial capital stock there is a path that converges monotonically
    to the steady state. Uniqueness of the stable arm is not proved; see the corrections.

The Diamond results reuse Miao's `OverlappingGenerations` library in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming) and
LeanEconomics' `OLG.Diamond`. Convergence uses this repository's discrete-time Solow library, and the
household problems use AKMM's continuous-time budget and Euler results. **20 corrections and
remarks** are in [corrections](docs/corrections.md), most with a Lean counterexample. Among them:

- The cohort density (9.40) misses a factor `n`.
- The sign of `ζ` in (9.53) is reversed.
- (9.51) has a second positive root.
- "No overaccumulation" in the Blanchard model needs `ρ ≥ n − ν`.
- The Euler equation (9.36) carries the wrong date for the interest rate.
- Exercise 9.1's equilibrium prices are not unique.

Every numbered item and exercise is located in the [source map](docs/source-map.md). The library
contains **311 theorems**.

* **Shell**, **Diamond**, **DiamondCRRA**, **Canonical**, **DiamondExercises** (§9.1–9.3,
  Exercises 9.1–9.7).
* **Overaccumulation**, **SocialSecurity**, **ImpureAltruism**, **PerpetualYouthDiscrete**,
  **WorkBothPeriods**, **CapitalTaxComparison** (§9.4–9.7, Exercises 9.8–9.22, 9.31).
* **BlanchardDemographics**, **BlanchardHousehold**, **BlanchardAggregation**,
  **BlanchardSteadyState**, **BlanchardExamples**, **BlanchardDecliningLabour**,
  **BlanchardExercises**, **BlanchardSaddlePath** (§9.8, Exercises 9.23–9.30).

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

`verify.py` builds the library, elaborates all of its source afresh in one file, and checks that
every declaration uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. Linter
warnings reported by `lake build` for dependency packages are not counted; warnings in this
project's own modules fail the audit. The dependencies are pinned in `lakefile.toml` and
`lake-manifest.json`.

## Licence

Released into the public domain under the [Unlicense](UNLICENSE).
