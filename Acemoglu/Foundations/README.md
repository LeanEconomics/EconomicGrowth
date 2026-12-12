# Acemoglu Chapter 5: foundations of neoclassical growth, in Lean

This is the `Acemoglu/Foundations` proof project in
[LeanEconomics/EconomicGrowth](https://github.com/LeanEconomics/EconomicGrowth). It covers Chapter
5, "Foundations of Neoclassical Growth", of Daron Acemoglu, *Introduction to Modern Economic Growth*
(2008 manuscript of the Princeton University Press 2009 book), MS pp. 179–214, cited by result number
and manuscript page. Run the commands below from this directory.
[Return to the growth library index](../../README.md).

The chapter gives the microfoundations used in the rest of the book: when a population of households
behaves like a representative household (Debreu–Mantel–Sonnenschein, Gorman aggregation, the
normative representative household), infinite planning horizons (time consistency, random death,
dynastic altruism), the representative firm, continuous compounding, and the welfare theorems and
sequential trading in economies with infinitely many commodities. The finite-dimensional results
reuse MWG's *Microeconomic Theory* formalisation in
[LeanEconomics/LeanMicroeconomics](https://github.com/LeanEconomics/LeanMicroeconomics) (Chapters 4,
5 and 17); the Second Welfare Theorem in `ℓ∞` reuses Stokey–Lucas–Prescott Chapter 15
(`ParetoOptimaEquilibria`) in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). Both by pinned
git requires.

**17 corrections** are in [corrections](docs/corrections.md). Among them:

- The First Welfare Theorems 5.5 and 5.6 are false as printed, because they assume local
  non-satiation only at the equilibrium allocation. The corrected versions are proved, with
  counterexamples to the printed ones.
- The representative-firm Theorem 5.4 fails with infinitely many firms.
- The interior-point claim in the proof of Theorem 5.7 is false; the proof is repaired without any
  extra hypothesis.
- The sequential budget constraint (5.18) admits no equilibrium. Theorem 5.8 is proved with a
  corrected budget constraint.

Every numbered item and exercise is located in the [source map](docs/source-map.md). The library
contains **136 theorems**.

* **TimeConsistency** (§5.1, Exercises 5.1, 5.2(1), 5.8(2)): time consistency of exponential
  discounting and its failure under quasi-hyperbolic discounting.
* **RepresentativeHousehold** (§5.2, Exercises 5.3–5.5, 5.11): Theorems 5.1–5.3 and the Gorman
  converse.
* **CESGorman** (Example 5.1, Exercise 5.6): CES Stone–Geary demands and Gorman form.
* **InfiniteHorizon** (§5.3, Exercises 5.7, 5.8(1)): random death (5.9) corrected, Poisson death,
  dynastic altruism and its Bellman equation.
* **RepresentativeFirm** (§5.4): Theorem 5.4 for finitely many firms and a corrected countable
  version.
* **ContinuousCompounding** (§5.5): (5.11)–(5.12) and the compounding limit.
* **FirstWelfare** (§5.6): Definitions 5.1–5.3, Theorems 5.5–5.6 corrected.
* **SecondWelfare** (§5.6–5.7): Theorem 5.7 in `ℓ∞` with its proof repaired.
* **SecondWelfareExercises** (Exercises 5.13–5.14).
* **SequentialTrading** (§5.8, Exercises 5.9–5.10): Theorem 5.8 with corrected budgets.
* **OptimalGrowthProblems** (§5.9–5.10, Exercise 5.12): the growth problems (5.19)–(5.23) and the
  cake-eating economy.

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
