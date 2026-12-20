# Acemoglu Chapter 12: modeling technological change, in Lean

This is the `Acemoglu/TechnologicalChange` proof project in
[LeanEconomics/EconomicGrowth](https://github.com/LeanEconomics/EconomicGrowth). It covers Chapter
12, "Modeling Technological Change", of Daron Acemoglu, *Introduction to Modern Economic Growth*
(2008 manuscript of the Princeton University Press 2009 book), MS pp. 443–472, cited by result number
and manuscript page. Run the commands below from this directory.
[Return to the growth library index](../../README.md).

The chapter's microeconomics of innovation, all formalised here:

* **Quality improvements as price reductions** (Example 12.1).
* **Incentives to innovate:**
  - the value of a process innovation under competition and monopoly, and drastic innovations;
  - Bertrand pricing with a cost advantage (Propositions 12.1–12.2);
  - the Arrow replacement effect (Proposition 12.3, Corollary 12.1), and business stealing
    (Proposition 12.4).
* **The Dixit–Stiglitz model of monopolistic competition** with finitely many and a continuum of
  varieties, love of variety, free entry, and limit pricing against a competitive fringe.
* **R&D under uncertainty,** with diversification via the strong law of large numbers.
* **The Salop circular city** (Exercise 12.14).

The results reuse Tirole's *Theory of Industrial Organization* (Chapters 7 and 10) and MWG's market
power chapter, both formalised in
[LeanEconomics/LeanMicroeconomics](https://github.com/LeanEconomics/LeanMicroeconomics), by pinned
git requires. **15 corrections** are in [corrections](docs/corrections.md), most with a Lean
counterexample. Among them:

- Proposition 12.2 needs the drastic case.
- The replacement-effect inequality of Proposition 12.3 is false for drastic innovations.
- Proposition 12.4 fails in the text's own Bertrand model. It holds with Cournot competition
  after entry, which is proved.
- The continuum profit and free-entry formulas carry a stray `ψ`.
- The fringe entry condition is wrong.
- `ε_D > 1` alone does not give a monopoly price.

Every numbered item and exercise is located in the [source map](docs/source-map.md). The library
contains **109 theorems**.

* **QualityPrice** (Example 12.1).
* **InnovationIncentives** (§12.3.1–12.3.3, Exercises 12.1–12.4).
* **ReplacementEffect** (§12.3.4, Exercises 12.5–12.9).
* **DixitStiglitz** (§12.4.1, Exercises 12.10–12.12).
* **LimitPricing** (§12.4.2, §12.4.4, Exercise 12.13).
* **RDUncertainty** (§12.5, Example 12.2).
* **Salop** (Exercise 12.14).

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
