# Acemoglu Chapter 11: first-generation models of endogenous growth, in Lean

This is the `Acemoglu/EndogenousGrowth` proof project in
[LeanEconomics/EconomicGrowth](https://github.com/LeanEconomics/EconomicGrowth). It covers Chapter
11, "First-Generation Models of Endogenous Growth", of Daron Acemoglu, *Introduction to Modern
Economic Growth* (2008 manuscript of the Princeton University Press 2009 book), MS pp. 417–441, cited
by result number and manuscript page. Run the commands below from this directory.
[Return to the growth library index](../../README.md).

The chapter's results:

* **The AK model** (Propositions 11.1–11.2): balanced growth with no transitional dynamics, the
  saving rate, and the effect of taxes on growth and income levels. Uniqueness of the equilibrium is
  proved among *all* equilibria, by a strict-concavity midpoint argument, so it does not rest on a
  necessity theorem.
* **AK with physical and human capital** (Proposition 11.3): unique among all equilibria, by a
  return-equalisation argument.
* **Investment-specific technical change** (Proposition 11.4).
* **Romer externalities with a scale effect** (Propositions 11.5–11.6): the equilibrium grows more
  slowly than the planner's path and is not Pareto optimal. Policies that restore efficiency are in
  Exercise 11.18.
* **The Uzawa–Lucas model's balanced growth path** (Exercise 11.20).

Propositions 11.4–11.5 are proved unique among paths that satisfy the Euler equation and the
transversality condition.

The AK and Romer results reuse AKMM's `Growth` and `ContinuousTime` projects in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). The
households are Chapter 8's (`AcemogluNeoclassicalGrowth`), with bonds and the no-Ponzi condition.
**12 corrections** are in [corrections](docs/corrections.md), most with a Lean counterexample.
Among them:

- Exercise 11.11 fails for §11.2 because human capital is not diluted by population growth.
- Proposition 11.4 needs a transversality hypothesis without which its growth rate is infeasible.
- Proposition 11.6's planner needs `(1−θ)(f̃ − δ) < ρ`.
- Exercise 11.13 is false for `θ ≥ 1`.

Every numbered item and exercise is located in the [source map](docs/source-map.md). The library
contains **140 theorems**.

* **AKUniqueness**, **AKModel**, **AKExercises** (§11.1, Exercises 11.1–11.7, 11.11).
* **AKHumanCapital**, **AKHumanCapitalWelfare** (§11.2, Exercises 11.8–11.11).
* **InvestmentSpecific**, **InvestmentSpecificExercises** (§11.3, Exercises 11.12–11.14).
* **RomerExternality**, **RomerExercises** (§11.4, Exercises 11.15–11.19).
* **UzawaLucas** (Exercise 11.20).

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
