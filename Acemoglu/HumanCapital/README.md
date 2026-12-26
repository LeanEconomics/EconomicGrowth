# Acemoglu Chapter 10: human capital and economic growth, in Lean

This is the `Acemoglu/HumanCapital` proof project in
[LeanEconomics/EconomicGrowth](https://github.com/LeanEconomics/EconomicGrowth). It covers Chapter
10, "Human Capital and Economic Growth", of Daron Acemoglu, *Introduction to Modern Economic Growth*
(2008 manuscript of the Princeton University Press 2009 book), MS pp. 383–416, cited by result number
and manuscript page. Run the commands below from this directory.
[Return to the growth library index](../../README.md).

The chapter's results:

* **The separation theorem** (Theorem 10.1), on any finite or infinite horizon.
* **Schooling:** the unique optimal schooling level, from log-concavity of the earnings objective.
  The book's strict-concavity claim is false.
* **Ben-Porath:** the optimal path of human capital investment, by a direct Mangasarian argument.
* **Physical and human capital together** (Proposition 10.1): reduced to a one-sector model in total
  wealth, using Chapter 8's global saddle path without irreversible investment, with catching-up
  optimality against all two-sector paths. Its competitive decentralisation is Exercise 10.12.
* **Capital–skill complementarity** with warm-glow human capital (Proposition 10.2), with global
  stability.
* **Human capital externalities** (Propositions 10.3–10.6).
* **The Nelson–Phelps model** of technology diffusion.
* **The analytic exercises.**

Dependencies: our `AcemogluNeoclassicalGrowth` (Chapter 8), `AcemogluOptimalControl` (Chapter 7),
`AcemogluSolow` (Chapter 2) and `AcemogluDifferentialEquations` (Appendix B), with this repository's
`RamseyCassKoopmans`, `Solow1956` and `UzawaModern`, by path; DynamicProgramming's AKMM
`ContinuousTime`, `EulerTransversality` and SLP `DeterministicDynamics` by a pinned git require.
**14 corrections** are in [corrections](docs/corrections.md), most with a Lean counterexample.
Among them:

- (10.10) needs a crossing hypothesis for existence.
- (10.11) integrates a condition that holds at one point only.
- The Inada conditions stated for Ben-Porath are inconsistent.
- Proposition 10.1's transversality condition omits `δ_k`.
- Proposition 10.3's proof claims a concavity that fails, although the proposition itself needs no
  extra hypothesis.
- The Nelson–Phelps solution is misprinted.

Every numbered item and exercise is located in the [source map](docs/source-map.md). The library
contains **136 theorems**.

* **Separation** (§10.1, Exercises 10.1–10.2), **Schooling** (§10.2, Exercises 10.3–10.4).
* **BenPorath** (§10.3).
* **PhysicalHuman**, **PhysicalHumanExercises** (§10.4, Exercises 10.9–10.15).
* **WarmGlow** (§10.5, Exercises 10.7–10.8, 10.16–10.17).
* **Externality** (§10.6, Exercises 10.18–10.19).
* **NelsonPhelps** (§10.8).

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
