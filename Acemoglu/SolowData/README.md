# Acemoglu Chapters 3–4: the Solow model and the data, in Lean

This is the `Acemoglu/SolowData` proof project in
[LeanEconomics/EconomicGrowth](https://github.com/LeanEconomics/EconomicGrowth). It covers Chapter
3, "The Solow Model and the Data" (MS pp. 87–128), and the one model of Chapter 4, "Fundamental
Determinants of Differences in Economic Performance" (MS pp. 129–175), of Daron Acemoglu,
*Introduction to Modern Economic Growth* (2008 manuscript of the Princeton University Press 2009
book), cited by result number and manuscript page. Run the commands below from this directory.
[Return to the growth library index](../../README.md).

Chapter 3 confronts the Solow model with data; Chapter 4 is almost entirely empirical. What these
chapters derive is formalised here: growth accounting, the linearised convergence equation and its
speed, the population algebra behind the bias claims for growth regressions, the Solow model
augmented with human capital (existence, uniqueness and global stability of its steady state, the
Mankiw–Romer–Weil log-linear forms), development accounting, Trefler's factor-content system, and
the Simon–Kremer model of population and technology. The data, tables, figures and narrative are
not formalised. The global stability of the augmented model (Proposition 3.2) is proved for every
solution with positive initial stocks, using only monotonicity and constant returns, by a Lyapunov
function and a new comparison principle for the maximum of two functions.

Dependencies by path: our `AcemogluSolow` (Chapter 2) and `AcemogluDifferentialEquations`
(Appendix B), and EconomicGrowth's `Solow1956`/`DiscreteTime` and `UzawaModern`. **16 corrections
and remarks** are in [corrections](docs/corrections.md): among them, the existence half of
Proposition 3.1 is false under the book's assumptions, (3.20) has its exponents swapped, Trefler's
system is singular, and the Simon–Kremer formulas (4.3)–(4.7) do not follow from the printed
production function. Every derived claim and every exercise is located in the
[source map](docs/source-map.md). The library contains **192 theorems**.

* **GrowthAccounting** (§3.1, Exercises 3.1, 3.2, 3.8): (3.1)–(3.2), the Harrod-neutral case,
  biases from beginning- or end-of-period shares.
* **Convergence** (§3.2, Exercises 3.3–3.5): (3.7), the linearisation (3.8), Example 3.1, the exact
  Cobb–Douglas law.
* **GrowthRegressions** (§3.2): population least squares for (3.9)–(3.11): omitted-intercept bias and
  measurement error (corrected).
* **AugmentedSolow** (§3.3, Exercise 3.7): Assumptions 1′–2′, the laws of motion, Proposition 3.1
  (uniqueness; existence under a corrected hypothesis), three-input Euler theorem.
* **AugmentedStability** (§3.3, Exercise 3.6): Proposition 3.2.
* **AugmentedCobbDouglas** (§3.3–3.4): Example 3.2, (3.19)–(3.23) with (3.20) corrected, the implied
  shares.
* **DevelopmentAccounting** (§3.5, Exercises 3.9–3.11): Hall–Jones accounting, (3.28) corrected.
* **TreflerHOV** (§3.6): the factor-content system (3.29).
* **SimonKremer** (Chapter 4, Exercises 4.1–4.3): the corrected (4.3)–(4.7), exponential growth and
  finite-time take-off, the printed technology's blow-up.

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
