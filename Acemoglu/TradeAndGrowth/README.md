# Acemoglu Chapter 19: trade and growth, in Lean

This is the `Acemoglu/TradeAndGrowth` proof project in
[LeanEconomics/EconomicGrowth](https://github.com/LeanEconomics/EconomicGrowth). It covers Chapter
19, "Trade and Growth", of Daron Acemoglu, *Introduction to Modern Economic Growth* (2008
manuscript of the Princeton University Press 2009 book), MS pp. 751–811, cited by result number and
manuscript page. Run the commands below from this directory.
[Return to the growth library index](../../README.md).

The chapter's models, all formalised here:

* **Growth and financial capital flows** (§19.1–19.2): the integrated world as one Ramsey economy,
  Propositions 19.1–19.4 and Corollary 19.1, with each country's plan proved optimal for its
  household.
* **The Heckscher–Ohlin world** (§19.3): Ventura's model, Propositions 19.5–19.9, with the
  small-country case as price-taking at exogenous prices.
* **Trade, specialisation and the world income distribution** (§19.4): the Acemoglu–Ventura AK
  Armington model, its steady state (Propositions 19.10–19.12), and a Lyapunov function for any
  number of countries.
* **The product cycle** (§19.5), **trade and endogenous technical change** (§19.6, Propositions
  19.13–19.14 on Chapter 13's lab-equipment model), and **learning by doing** (§19.7, Propositions
  19.15–19.16).

Two results are stated precisely, with proved instances, and their general proofs are deferred:
existence of the transition path in Proposition 19.3 (instances: a world starting at its steady
state, and a two-country Cobb–Douglas case), and global stability of the Acemoglu–Ventura model
for three or more countries (proved for two countries).

The results reuse Chapter 8 (the neoclassical growth model), Chapter 11 (the AK model), Chapter 13
(the lab-equipment model), the repository's RamseyCassKoopmans project, and Obstfeld and Rogoff's
CES price index in [LeanEconomics/InternationalEconomics](https://github.com/LeanEconomics/InternationalEconomics).
**27 corrections and notes** are in [corrections](docs/corrections.md), most with a Lean
counterexample. Among them:

- Proposition 19.2 states its limit for the level of foreign assets rather than normalised assets,
  and needs every country to be solvent; Proposition 19.3's existence claim needs a solvency
  condition too.
- Proposition 19.9 is false for finitely many countries with endogenous prices.
- (19.46) and the consumption technology on p. 780 are misprinted.
- In the product cycle the imitation equation updates the wrong variable.
- Propositions 19.15–19.16 give the wrong growth rates when `ε = 1` (`η/4` and `η/2`), and
  delaying trade does matter at the opening date.

Every numbered item and exercise is located in the [source map](docs/source-map.md). The library
contains **254 theorems**.

* **CapitalFlows** (§19.1–19.2, Exercises 19.1–19.7), **HeckscherOhlin** (§19.3, Exercises
  19.8–19.10).
* **ArmingtonHousehold**, **ArmingtonPrices**, **ArmingtonSteadyState**, **ArmingtonStability**,
  **ArmingtonExercises** (§19.4, Exercises 19.11–19.23).
* **ProductCycle** (§19.5, Exercises 19.23–19.26), **TradeInnovation** (§19.6, Exercises
  19.27–19.30), **LearningByDoing** (§19.7, Exercises 19.31–19.33).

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
