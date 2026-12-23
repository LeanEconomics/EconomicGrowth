# Acemoglu Chapter 22: institutions, political economy and growth, in Lean

This is the `Acemoglu/PoliticalEconomy` proof project in
[LeanEconomics/EconomicGrowth](https://github.com/LeanEconomics/EconomicGrowth). It covers Chapter
22, "Institutions, Political Economy and Growth", of Daron Acemoglu, *Introduction to Modern
Economic Growth* (2008 manuscript of the Princeton University Press 2009 book), MS pp. 931–1021,
cited by result number and manuscript page. Run the commands below from this directory.
[Return to the growth library index](../../README.md).

The chapter's models, all formalised here:

* **Distributional conflict and growth** (§22.2): taxation and investment, the revenue-maximising
  tax (Propositions 22.1–22.2), and that the equilibrium is not Pareto inefficient given linear
  taxes.
* **Oligarchy versus democracy** (§22.3): the elite's competition, revenue and replacement
  motives (Propositions 22.3–22.11), with the subgame perfect and Markov perfect equilibria of the
  repeated tax game.
* **Inefficient institutions and state capacity** (§22.4–22.5): Propositions 22.12–22.19, the
  last two as dynamic programmes solved with Blackwell's contraction and Berge's theorem.
* **Modelling collective decisions** (§22.6): Arrow's impossibility theorem (Theorem 22.1),
  single-peakedness and single crossing, the median voter theorem, Downsian competition, agenda
  setting, probabilistic voting (Theorem 22.7) and lobbying (Proposition 22.20).
* **Inequality, redistribution and growth** (§22.7, Propositions 22.21–22.23) and **weak and strong
  states** (§22.8, Propositions 22.24–22.25).

The results reuse Appendix C, Chapter 11, MWG's social choice project in LeanMicroeconomics, Miao's
repeated government–private-sector game in DynamicProgramming, and the dynamic-programming results
of LeanEconomics. **38 corrections and notes** are in [corrections](docs/corrections.md), most
with a Lean counterexample. Among them:

- The wage in (22.22) is off by a factor `β`, and Proposition 22.6 fails if the elite can tax
  themselves or the tax cap binds.
- The envelope and combined conditions on pp. 974–975 have the wrong derivatives, and Propositions
  22.18–22.19 need extra hypotheses.
- Arrow's theorem needs at least three policies and a finite society, and Step 1 of its proof
  ("`J` is dictatorial") is false when `J` has two or more members.
- Theorems 22.4–22.5 need an odd number of voters, Theorem 22.7 needs concavity, and
  Exercise 22.22(2) fails under unanimous voting.

Every numbered item and exercise is located in the [source map](docs/source-map.md). The library
contains **393 theorems**.

* **TaxGrowthCobbDouglas**, **TaxGrowthRomer**, **TaxGrowthBaseline** (§22.2, Exercises
  22.1–22.3).
* **EliteCompetition**, **OligarchyGames**, **EliteReplacement**, **EliteTechnology** (§22.3,
  Exercises 22.4–22.11).
* **PowerProducts**, **InefficientInstitutions** (§22.4, Exercises 22.12–22.15),
  **ConcavePreferences** (§22.5, Exercises 22.16–22.18).
* **SocialChoice**, **Voting**, **Downs**, **DownsUniform**, **ProbabilisticVoting**, **Lobbying**
  (§22.6, Exercises 22.19–22.30).
* **MedianVoterGrowth**, **RedistributionExercises** (§22.7, Exercises 22.31–22.35),
  **WeakStrongStates** (§22.8, Exercise 22.36).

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
