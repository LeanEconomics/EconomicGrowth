# Acemoglu Chapter 15: directed technological change, in Lean

This is the `Acemoglu/DirectedTechnicalChange` proof project in
[LeanEconomics/EconomicGrowth](https://github.com/LeanEconomics/EconomicGrowth). It covers Chapter
15, "Directed Technological Change", of Daron Acemoglu, *Introduction to Modern Economic Growth*
(2008 manuscript of the Princeton University Press 2009 book), MS pp. 563–611, cited by result
number and manuscript page. Run the commands below from this directory.
[Return to the growth library index](../../README.md).

The chapter's models, all formalised here:

* **Definitions** (§15.2): factor-augmenting and factor-biased technical change, the relative
  marginal product (15.1) for the CES technology, and weak and strong equilibrium bias.
* **The baseline model** (§15.3): the lab-equipment model with two factors, the balanced growth
  path (Proposition 15.1), the transition (Proposition 15.2, partly), weak and strong bias
  (Propositions 15.3–15.4), and the planner (Proposition 15.5).
* **Knowledge spillovers** (§15.4): Propositions 15.6–15.9, including the bang-bang transition to
  the balanced growth path and its stability exactly when `σ < 1/δ`.
* **Directed technical change without scale effects** (§15.5): Propositions 15.10–15.11.
* **Purely labour-augmenting technical change** (§15.6): Propositions 15.12–15.14, linked to
  Uzawa's theorem in this repository's `Uzawa` project.
* **Jones's Pareto argument** (§15.8): Leontief production with Pareto ideas, the maximum of
  independent draws, and the Fréchet limit, on Mathlib's Pareto distribution.

The results reuse Chapter 2's CES technology (`AcemogluSolow`), AKMM's `Growth` project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming) (machine
pricing and the AK planner) and Uzawa's representation theorem. **21 corrections** are in
[corrections](docs/corrections.md), most with a Lean counterexample. Among them:

- Propositions 15.8–15.9 need `δσ < 1` and Propositions 15.10–15.11 need `λσ < 1`; at `δ = 0.9`,
  `σ = 1.5` both bias claims fail.
- The planner's output (15.31) and growth rate in Proposition 15.5 have the wrong weights, and the
  Leontief limit in §15.2 starts from the wrong point.
- In Proposition 15.14 a constant growth path with an exogenous capital growth rate `s_K` exists
  only if `s_K = η_L S`.
- With `λ = 1` output does not reach infinity in finite time; it grows faster than any
  exponential but stays finite.
- The variance of a Pareto variable is finite exactly when `α > 2`, and footnote 3 on extreme-value
  limits is false as stated.

Every numbered item and exercise is located in the [source map](docs/source-map.md). The library
contains **228 theorems**.

* **DirectedBias** (§15.2, Exercise 15.1).
* **DirectedBaseline**, **DirectedBGP**, **DirectedTransition**, **DirectedWelfare** (§15.3,
  Exercises 15.2–15.7 and 15.21).
* **SpilloverDTC**, **SpilloverDTCDynamics** (§15.4, Exercises 15.8–15.13).
* **SemiEndogDTC** (§15.5, Exercises 15.15–15.17).
* **LaborAugmenting** (§15.6, Exercises 15.22–15.25).
* **JonesPareto** (§15.8, Exercises 15.30–15.32).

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
