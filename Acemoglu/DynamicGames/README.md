# Acemoglu Appendix C: a brief review of dynamic games, in Lean

This is the `Acemoglu/DynamicGames` proof project in
[LeanEconomics/EconomicGrowth](https://github.com/LeanEconomics/EconomicGrowth). It covers Appendix
C, "Brief Review of Dynamic Games", of Daron Acemoglu, *Introduction to Modern Economic Growth*
(2008 manuscript of the Princeton University Press 2009 book), MS pp. 1179–1190, cited by result
number and manuscript page. Run the commands below from this directory.
[Return to the growth library index](../../README.md).

The appendix's results, all formalised here:

* **Dynamic games with a payoff-relevant state** (§C.1): histories, mixed strategies, best
  responses, subgame perfect equilibrium (Definition C.1), Markov strategies and Markov perfect
  equilibrium (Definition C.2), and that an MPE is an SPE.
* **Basic results** (§C.2): the one-stage deviation principle (Theorem C.1, also in Bellman form),
  Lemma C.1 via optimal stationary Markov decision rules, **existence of a Markov perfect
  equilibrium** (Theorem C.2, proved in full by the Fink–Takahashi argument with Kakutani's
  theorem), Theorems C.3–C.4, and punishment strategies (Theorems C.5–C.6, corrected).
* **Repeated games** (§C.3): the folk theorem (Theorem C.7) in corrected two-player, Nash-reversion
  and mutual-minmax forms, Theorem C.8, and the repeated prisoners' dilemma (Example C.1: grim
  trigger is an SPE exactly when `β ≥ 1/2`).
* **Exercise C.1**, the common-pool resource game, all seven parts.

The results reuse Miao's dynamic games and Sargent and Stachurski's Markov decision processes in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming), Kakutani's
theorem from [LeanEconomics/LeanEconomics](https://github.com/LeanEconomics/LeanEconomics), and
Tirole's repeated-game definitions in LeanMicroeconomics. **19 corrections and notes** are in
[corrections](docs/corrections.md), most with a Lean counterexample. Among them:

- The folk theorem C.7 is false as printed for three or more players: in a three-player
  coordination game the minmax payoff is 0 but every SPE pays 1.
- Theorem C.6 is false as printed even with two players when the payoff set is not
  full-dimensional, and Theorem C.5 needs its punishment value to be attained.
- The proof sketch of Theorem C.2 has a gap (the extended-game payoffs are not linear in a player's
  own mixed action); the theorem is proved another way.
- In Exercise C.1(7) the printed strategy implements the planner only when `A = 2`.

Every numbered item and exercise is located in the [source map](docs/source-map.md). The library
contains **159 theorems**.

* **C1Definitions**, **C2OneStage**, **C2Existence**, **C2Punishment**, **C2PunishmentExamples**
  (§C.1–C.2).
* **RepeatedFolk**, **RepeatedMPE** (§C.3), **CommonPool** (Exercise C.1).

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
