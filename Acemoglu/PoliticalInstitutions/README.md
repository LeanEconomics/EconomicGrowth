# Acemoglu Chapter 23: political institutions and economic growth, in Lean

This is the `Acemoglu/PoliticalInstitutions` proof project in
[LeanEconomics/EconomicGrowth](https://github.com/LeanEconomics/EconomicGrowth). It covers Chapter
23, "Political Institutions and Economic Growth", of Daron Acemoglu, *Introduction to Modern
Economic Growth* (2008 manuscript of the Princeton University Press 2009 book), MS pp. 1023–1094,
cited by result number and manuscript page. Run the commands below from this directory.
[Return to the growth library index](../../README.md).

The chapter's models, all formalised here:

* **Political regimes and economic policy** (§23.2): Propositions 23.1–23.3, built on Chapter 22's
  elite-competition model with the roles of the groups swapped.
* **Oligarchy, entry barriers and sclerosis** (§23.3.1–23.3.2): the stationary distribution of
  skills, the net-value ordering, entry and sclerotic equilibria, the selection of the wage as the
  death rate goes to zero, and democracy (Proposition 23.4).
* **Oligarchy versus democracy and regime dynamics** (§23.3.3–23.3.5): Propositions 23.5–23.8.
* **De jure and de facto power** (§23.4–23.5): the mappings between institutions, resources and
  power; the persistence of institutions with symmetric Markov perfect equilibria defined by global
  best responses (Propositions 23.9–23.13); captured democracy (Proposition 23.14); and
  democratisation (Exercise 23.15).

The results reuse Chapter 22 (`AcemogluPoliticalEconomy`). **27 corrections and notes** are in
[corrections](docs/corrections.md), most with a Lean counterexample. Among them:

- The profit (23.10) and the wage (23.23) are misprinted, and as printed the labour market does
  not clear; the barrier (23.28) drops a factor `L̄`.
- Proposition 23.1 fails in the same two ways as Proposition 22.6, and Proposition 23.3 needs
  `φ > 0` and the tax cap.
- Proposition 23.5's barrier is not unique and its output claim needs `σ^H ≥ σ^L`; Proposition
  23.6(2) is false as printed.
- The book's best responses in §23.5 are characterised by first- and local second-order
  conditions, which do not give best responses; Propositions 23.9, 23.12 and 23.14 need extra
  conditions, and a corner equilibrium (logistic distribution, proved exactly in Lean) shows
  Propositions 23.10–23.11 fail for `M > 1`.

Every numbered item and exercise is located in the [source map](docs/source-map.md). The library
contains **265 theorems**.

* **PoliticalRegimes** (§23.2, Exercises 23.2–23.4), **SclerosisModel**, **EntryBarrierWages**
  (§23.3.1–23.3.2, Exercises 23.1 and 23.5–23.7, 23.13).
* **OligarchicEquilibrium**, **OligarchyVsDemocracy**, **RegimeChange** (§23.3.3–23.3.5,
  Exercises 23.8–23.12, 23.14).
* **PowerFramework** (§23.4), **PersistenceModel**, **PersistenceEquilibrium**,
  **PersistenceComparativeStatics**, **CapturedDemocracy**, **Democratisation** (§23.5, Exercises
  23.15–23.20).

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
