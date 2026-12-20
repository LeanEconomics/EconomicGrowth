# Acemoglu Chapter 13: expanding variety models, in Lean

This is the `Acemoglu/ExpandingVariety` proof project in
[LeanEconomics/EconomicGrowth](https://github.com/LeanEconomics/EconomicGrowth). It covers Chapter
13, "Expanding Variety Models", of Daron Acemoglu, *Introduction to Modern Economic Growth* (2008
manuscript of the Princeton University Press 2009 book), MS pp. 473–503, cited by result number and
manuscript page. Run the commands below from this directory.
[Return to the growth library index](../../README.md).

The chapter's models, all formalised here:

* **The lab-equipment model:**
  - the value of a firm and its Hamilton–Jacobi–Bellman equation with a time-varying interest rate;
  - free entry, and the balanced growth path (Proposition 13.1);
  - uniqueness of the equilibrium path among all equilibria (Proposition 13.2), by a barrier
    argument on firm values;
  - the planner and the suboptimality of the equilibrium (Proposition 13.3, corrected);
  - policy: research and machine subsidies, profit taxes, limit pricing.
* **Knowledge spillovers** (Proposition 13.4).
* **Semi-endogenous growth without scale effects** (Proposition 13.5).
* **Expanding product varieties** (Proposition 13.6, corrected).

The results reuse AKMM's `Growth` and `ContinuousTime` projects (Romer, Jones, the AK planner) in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming), Chapter 8's
household (`AcemogluNeoclassicalGrowth`), and Tirole's Dixit–Stiglitz model. **13 corrections** are in
[corrections](docs/corrections.md), most with a Lean counterexample. Among them:

- The equilibrium of the product-variety model (§13.4) is wrong whenever `ε ≠ 2`, because firm value
  is not constant under the book's numeraire. The correct growth rate is `(ηL/(ε−1) − ρ)/ε`, and the
  planner grows `ε` times faster, not twice as fast.
- The derivation of the HJB equation in Exercise 13.1 has sign and discounting errors.
- Proposition 13.3 needs a planner transversality condition.
- In §13.3 the interest rate is off by `n` and the free-entry step drops `−n`, and Proposition 13.5
  needs an extra hypothesis and pins down a unique initial level.

Every numbered item and exercise is located in the [source map](docs/source-map.md). The library
contains **170 theorems**.

* **LabEquipment**, **LabEquipmentEquilibrium**, **LabEquipmentBGP**, **LabEquipmentExercises**
  (§13.1.1–13.1.4, Exercises 13.1–13.8).
* **VarietyPlanner** (§13.1.5, Exercises 13.9–13.11), **VarietyPolicy** (§13.1.6, Exercises
  13.12–13.15).
* **KnowledgeSpillovers** (§13.2, Exercises 13.16–13.17).
* **SemiEndogenousGrowth** (§13.3, Exercises 13.18–13.20).
* **ProductVarieties** (§13.4, Exercises 13.24–13.26), **VarietyModelExercises** (Exercises
  13.21–13.23).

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
