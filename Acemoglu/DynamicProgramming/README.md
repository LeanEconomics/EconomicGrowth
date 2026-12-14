# Acemoglu Chapter 6: dynamic programming and optimal growth, in Lean

This is the `Acemoglu/DynamicProgramming` proof project in
[LeanEconomics/EconomicGrowth](https://github.com/LeanEconomics/EconomicGrowth). It covers Chapter
6, "Dynamic Programming and Optimal Growth", of Daron Acemoglu, *Introduction to Modern Economic
Growth* (2008 manuscript of the Princeton University Press 2009 book), MS pp. 215–258, cited by
result number and manuscript page. Run the commands below from this directory.
[Return to the growth library index](../../README.md).

The chapter's dynamic programming theorems (Theorems 6.1–6.6, the contraction mapping and
Blackwell's conditions) are Stokey, Lucas and Prescott's Chapters 3–4, which are formalised in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming): this project
states each in the book's form and derives it, and proves Theorem 6.6 in the book's stronger form
(the value function is continuously differentiable). The optimal growth model of §6.6
(Propositions 6.1–6.4) is built on this repository's discrete-time Ramsey–Cass library
(`RCKDiscreteTime`). New proofs include the finite-horizon turnpike theorem (Exercise 6.17: for each
date, finite-horizon optima converge to the infinite-horizon optimum as the horizon grows), the
competitive equilibrium of §6.7 and its equality with the optimum, Euler plus transversality
sufficiency for the growth model, and the consumption–saving problem.

Dependencies: `RamseyCassKoopmans`/`RCKDiscreteTime` by path; DynamicProgramming's AKMM
`DynamicOptimization` (with SLP `DeterministicDP`, `DeterministicDynamics` and
`EulerTransversality`) and SLP `MathematicalPreliminaries` by a pinned git require. **24
corrections**, most with a Lean counterexample, are in [corrections](docs/corrections.md); among
them Theorem 6.2(ii) is false under Assumption 6.1 alone, the log example violates the boundedness
it is said to satisfy, Assumption 3′'s consumption floor empties the constraint set near zero, and
Exercise 6.13(1) is false for `r < β⁻¹ − 1`. Every numbered item and exercise is located in the
[source map](docs/source-map.md). The library contains **171 theorems**.

* **SequenceProblem** (§6.1–6.2, §6.4): Problems A1/A2, Example 6.1, Assumption 6.1, Lemma 6.1,
  Theorems 6.1–6.2 (6.2(ii) corrected).
* **ContractionMapping** (§6.3, Exercises 6.2–6.5): Definitions 6.1–6.2, Theorems 6.7–6.9,
  Example 6.3 (Picard).
* **BoundedDP** (§6.2, Exercises 6.6, 6.9): Assumptions 6.2–6.5, Theorems 6.3–6.6, Corollary 6.1.
* **GrowthAssumptions** (Exercise 6.1): the growth model satisfies Assumptions 6.1–6.5 on a
  compact box.
* **EulerEquations** (§6.5, Exercises 6.10–6.11): Euler and envelope equations, Theorem 6.10, the
  finite-horizon boundary condition.
* **LogGrowth** (Example 6.4, Exercise 6.7): the closed-form log/Cobb–Douglas solution.
* **ConsumptionSaving** (Example 6.5, Exercises 6.12–6.13).
* **OptimalGrowth** (§6.6, Exercises 6.15–6.16, 6.18): Propositions 6.1–6.4, (6.37)–(6.38).
* **GrowthNoDifferentiability** (Exercises 6.15(2), 6.19).
* **Turnpike** (Exercise 6.17).
* **CompetitiveEquilibrium** (§6.7, Exercise 6.20): Definition 6.3, the welfare theorems.
* **GrowthExercises** (Exercises 6.8, 6.14).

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
