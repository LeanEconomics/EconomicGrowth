# Acemoglu Chapter 16: stochastic dynamic programming, in Lean

This is the `Acemoglu/StochasticDynamicProgramming` proof project in
[LeanEconomics/EconomicGrowth](https://github.com/LeanEconomics/EconomicGrowth). It covers Chapter
16, "Stochastic Dynamic Programming", of Daron Acemoglu, *Introduction to Modern Economic Growth*
(2008 manuscript of the Princeton University Press 2009 book), MS pp. 613–644, cited by result
number and manuscript page. Run the commands below from this directory.
[Return to the growth library index](../../README.md).

The chapter's results, all formalised here:

* **Dynamic programming on a finite Markov chain** (§16.1–16.2): history-indexed plans, the
  sequence and recursive problems, Lemma 16.1 and Theorems 16.1–16.7 (equivalence of values, the
  principle of optimality, existence and uniqueness of the value function, concavity,
  monotonicity, the envelope condition), with expectations as finite sums. A bridge connects these
  statements to the general measure-theoretic results of Stokey, Lucas and Prescott.
* **Stochastic Euler equations** (§16.3): Theorem 16.8, sufficiency of the Euler equations and the
  transversality condition.
* **General Markov processes** (§16.4): Theorems 16.9–16.13.
* **The permanent-income hypothesis** (§16.5.1): the natural borrowing limit, the Euler equation
  and Hall's martingale result.
* **Search for ideas** (§16.5.2): the contraction on continuous functions, the cutoff rule and its
  comparative statics, for a general distribution of ideas.
* **Exercises:** McCall search, the Lucas tree, investment with adjustment costs, optimal stopping
  with a Markov state, and the long-run behaviour of consumption under income uncertainty.

The results reuse Chapter 6 (`AcemogluDynamicProgramming`) and, in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming), Stokey,
Lucas and Prescott's stochastic dynamic programming, Ljungqvist and Sargent's McCall model and
self-insurance results, and Miao's savings problem. **25 corrections** are in
[corrections](docs/corrections.md), most with a Lean counterexample. Among them:

- Theorem 16.2 (the principle of optimality) is false at histories of probability zero; it holds
  almost surely.
- The value function of Theorems 16.3 and 16.9 is unique only among bounded functions.
- Theorem 16.8 needs nonnegative states, and Theorem 16.10 needs the Feller property.
- Exercise 16.10(3)–(4) has the inequality reversed: assets are unbounded and marginal utility is
  a supermartingale when `β(1+r) ≥ 1`, not `≤`.
- The threshold rule of Exercise 16.15(1) fails for a Markov chain.

Almost-sure divergence of consumption when `β(1+r) > 1` (Exercise 16.10(4)) is stated precisely,
with a proved instance, and its general proof is deferred.

Every numbered item and exercise is located in the [source map](docs/source-map.md). The library
contains **239 theorems**.

* **FiniteChain**, **SequenceProblem**, **BoundedReturns**, **ValueFunction** (§16.1–16.2,
  Exercises 16.1–16.6).
* **StochasticEuler** (§16.3), **GeneralMarkov** (§16.4), **PermanentIncome** (§16.5.1, Exercises
  16.7–16.10).
* **SearchForIdeas** (§16.5.2), **SearchIdeasRecall**, **McCallSearch**, **LucasTree**,
  **StochasticInvestment**, **OptimalStopping** (Exercises 16.11–16.15).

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
