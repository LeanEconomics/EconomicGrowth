# Acemoglu Chapter 14: models of Schumpeterian growth, in Lean

This is the `Acemoglu/Schumpeterian` proof project in
[LeanEconomics/EconomicGrowth](https://github.com/LeanEconomics/EconomicGrowth). It covers Chapter
14, "Models of Schumpeterian Growth", of Daron Acemoglu, *Introduction to Modern Economic Growth*
(2008 manuscript of the Princeton University Press 2009 book), MS pp. 505–563, cited by result
number and manuscript page. Run the commands below from this directory.
[Return to the growth library index](../../README.md).

The chapter's models, all formalised here:

* **The baseline quality-ladder model** (§14.1):
  - the value of a monopolist with replacement hazard and a time-varying interest rate;
  - free entry binding at every date, the balanced growth path and the absence of transitional
    dynamics (Propositions 14.1–14.2);
  - the planner (Proposition 14.3, corrected) and policy.
* **The one-sector Aghion–Howitt model** (§14.2): the steady state (Proposition 14.4, corrected)
  and endogenous two-cycles.
* **Innovation by incumbents and entrants** (§14.3.1–14.3.4): Propositions 14.5–14.7, the numbers
  of §14.3.3, and policy.
* **The firm-size distribution** (§14.3.5): the stationary balance equations, Proposition 14.8,
  Corollary 14.1 and Proposition 14.9 (corrected).
* **Step-by-step innovation** (§14.4): the Markov-perfect steady state (Definition 14.1), the
  stationary technology-gap distribution, and Propositions 14.10–14.13.

Aggregate quality is the expected quality of one product line, computed from Mathlib's Poisson
distribution. Existence of the step-by-step steady-state equilibrium is proved in general (Phase 2, by
Kakutani's theorem from LeanEconomics, which this project reaches through its pinned
LeanMicroeconomics dependency). With full patent protection (κ = 0) it needs a further condition on
the R&D cost, and fails without it. Two results are stated precisely, with proved instances, and their
general proofs are deferred: the exact law of large numbers over a continuum of lines, and the
existence of a stationary firm-size distribution with an entry barrier.

The results reuse AKMM's `Growth` project (quality ladders) in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming), Chapter 8's
household (`AcemogluNeoclassicalGrowth`), and MWG's Bertrand competition with cost differences.
**23 corrections** are in [corrections](docs/corrections.md), most with a Lean counterexample.
Among them:

- Proposition 14.3 says the equilibrium may grow faster or slower than the optimum. Under the
  book's drastic-innovation condition it always grows more slowly, also with limit pricing, and the
  numerical example on p. 515 is wrong.
- Proposition 14.4 needs a stronger transversality condition, `(λ−1)ηL_R* < ρ`.
- Proposition 14.9 is false: an exact Pareto distribution is not stationary; only its tail
  balances, and a power-law tail must have exponent 1.
- In §14.4, (14.102) is missing a factor `1 − μ₀`, the cost function `G` is convex, not concave,
  and the hypothesis of Exercise 14.31 is impossible as printed.
- Exercise 14.1(2) is false: the incumbent does R&D exactly when `φ > λ/(λ−1)`.

Every numbered item and exercise is located in the [source map](docs/source-map.md). The library
contains **344 theorems**.

* **QualityLadderStatic**, **QualityLadderValue**, **QualityLadderEquilibrium**,
  **QualityLadderPlanner**, **QualityLadderPolicy**, **QualityLadderExercises** (§14.1, Exercises
  14.1–14.12 and 14.14).
* **AghionHowitt**, **AghionHowittCycles**, **AghionHowittDiscrete** (§14.2, Exercises
  14.13–14.21).
* **IncumbentsEntrants**, **IncumbentsEntrantsAggregate**, **IncumbentsEntrantsPolicy**
  (§14.3.1–14.3.4, Exercises 14.22–14.26).
* **FirmSize** (§14.3.5), **StepByStep** (§14.4, Exercises 14.27–14.33), **StepByStepExistence**,
  **StepByStepNoExpiry**, **StepByStepNoExpiryExistence** (existence and growth of the steady state,
  for κ > 0 and κ = 0).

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
