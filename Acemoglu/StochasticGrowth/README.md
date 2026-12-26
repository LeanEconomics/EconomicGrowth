# Acemoglu Chapter 17: stochastic growth models, in Lean

This is the `Acemoglu/StochasticGrowth` proof project in
[LeanEconomics/EconomicGrowth](https://github.com/LeanEconomics/EconomicGrowth). It covers Chapter
17, "Stochastic Growth Models", of Daron Acemoglu, *Introduction to Modern Economic Growth* (2008
manuscript of the Princeton University Press 2009 book), MS pp. 645–695, cited by result number and
manuscript page. Run the commands below from this directory.
[Return to the growth library index](../../README.md).

The chapter's models, all formalised here:

* **The Brock–Mirman model** (§17.1): the value function and policy (Propositions 17.1–17.2), the
  stochastic Euler equation, and the log closed form `π = αβzk^α` for any Markov chain.
* **Equilibrium growth under uncertainty** (§17.2): Arrow–Debreu prices on the event tree, the
  planner's path as a competitive equilibrium (Proposition 17.3), and sequential trading in
  Arrow securities.
* **The real-business-cycle model** (§17.3): Proposition 17.4 and the log closed form with constant
  hours (Example 17.2).
* **The Bewley model** (§17.4): the natural borrowing limit and Propositions 17.5–17.7
  (overaccumulation of capital when `βR < 1`).
* **Overlapping generations with uncertainty** (§17.5): saving, the stochastic law of motion and its
  invariant interval.
* **The Acemoglu–Zilibotti model of risk and diversification** (§17.6): the static equilibrium and
  its uniqueness (Proposition 17.8), expected productivity and the variance of growth
  (Propositions 17.9 and 17.11), almost-sure convergence of capital (Proposition 17.10, with
  Mathlib probability), and the planner who opens more sectors (Proposition 17.12).

The results reuse Chapter 16 (`AcemogluStochasticDynamicProgramming`) and, in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming), Stokey,
Lucas and Prescott's stochastic growth model, AKMM's event-tree Euler and transversality results,
and Miao's savings problem and stationary-equilibrium argument. **32 corrections and notes** are in
[corrections](docs/corrections.md), most with a Lean counterexample. Among them:

- The proof of Proposition 17.2's monotonicity in the shock does not work for persistent chains;
  it is proved for i.i.d. shocks.
- Initial capital in the budget constraint (17.10) must be valued at its return; as printed, the
  optimal plan is not affordable at its own prices.
- The Bewley borrowing limit is missing the wage and makes sense only for `R > 1`.
- Strict monotonicity in Proposition 17.6 fails where the borrowing constraint binds, and
  Proposition 17.7 is false without income risk.
- Exercise 17.5(2) is false for a general Markov chain, and Proposition 17.8's saving rule is
  missing the exponent `α`.

Every numbered item and exercise is located in the [source map](docs/source-map.md). The library
contains **328 theorems**.

* **BrockMirman**, **BrockMirmanLog**, **BrockMirmanDynamics** (§17.1, Exercises 17.1–17.8).
* **StochasticEquilibrium** (§17.2, Exercises 17.9–17.16).
* **RealBusinessCycles**, **RBCValue** (§17.3, Exercises 17.17–17.19).
* **Bewley** (§17.4, Exercises 17.20–17.21), **StochasticOLG** (§17.5).
* **AZStatic**, **AZDynamics**, **AZConvergence**, **AZNoConvergence**, **AZEfficiency**,
  **AZExercises** (§17.6, Exercises 17.22–17.30).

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
