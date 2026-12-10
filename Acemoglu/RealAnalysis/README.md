# Acemoglu Appendix A: real analysis and optimization, in Lean

This is the `Acemoglu/RealAnalysis` proof project in
[LeanEconomics/EconomicGrowth](https://github.com/LeanEconomics/EconomicGrowth). It covers Appendix
Chapter A, "Odds and Ends in Real Analysis and Applications to Optimization", of Daron Acemoglu,
*Introduction to Modern Economic Growth* (2008 manuscript of the Princeton University Press 2009
book), MS pp. 1116–1159, cited by result number and manuscript page. Run the commands below from
this directory. [Return to the growth library index](../../README.md).

The appendix reviews the mathematics the book uses: metric and topological spaces, compactness,
product topologies, correspondences and Berge's maximum theorem, convexity and fixed points,
one- and several-variable calculus, normed spaces and their duals, separating hyperplanes, the
Slater saddle-point theorem and the Kuhn–Tucker theorem. Most of it is in Mathlib or in other
LeanEconomics libraries: each numbered result is stated here in the book's form and proved from
those (Berge, Kakutani and Brouwer from
[LeanEconomics](https://github.com/LeanEconomics/LeanEconomics); the sequential hemicontinuity of
Stokey–Lucas–Prescott from DynamicProgramming's `MathematicalPreliminaries`; Nash existence from
MWG's `MWGSimultaneousMoveGames` in LeanMicroeconomics). New proofs include the Kuhn–Tucker theorem
with inequality constraints, including the sign of the multipliers, the Slater saddle-point theorem,
L'Hôpital's rule in the ∞/∞ form, second-order Taylor expansion in several variables, and continuity
of discounted sums in the product topology. **28 printed statements are corrected**, most with a Lean
counterexample to the printed version, in [corrections](docs/corrections.md); every numbered item and
all 35 exercises are located in the [source map](docs/source-map.md). The library contains
**250 theorems**.

* **MetricSpaces** (§A.1–A.2, Exercises A.1–A.12): metrics, equivalent metrics (Definition A.4
  corrected), sequences, monotone convergence in the extended reals (Fact A.4 corrected), Cauchy
  sequences, continuity, the intermediate value theorem.
* **Compactness** (§A.3, Exercises A.13–A.14): topologies, metrizability (Definition A.17 and Fact A.8
  corrected), continuity via nets (Theorem A.5), Heine–Borel, Bolzano–Weierstrass, Weierstrass
  (Theorem A.9 and Corollary A.1 corrected).
* **ProductTopology** (§A.4, Exercises A.15, A.16, A.21): the product topology, continuity of
  `∑ βⁿ fₙ(xₙ)` (Theorem A.11(1), general form), the refutation of Theorem A.11(2) and Exercise
  A.21, Tychonoff.
* **Correspondences** (§A.5, Exercises A.17–A.19): upper and lower hemicontinuity in the open-set and
  sequential forms and their equivalence, closed graphs, Berge's maximum theorem (Theorem A.13).
* **ConvexityFixedPoints** (§A.6, Exercises A.20, A.22–A.23): quasi-concavity and maximisers
  (Theorems A.14–A.15), Fact A.16 corrected, Kakutani and Brouwer (Theorems A.16–A.17), pure Nash
  existence and the counterexamples of Exercise A.23.
* **OneVariableCalculus** (§A.7, Exercises A.24–A.27): Darboux and the mean value theorem, L'Hôpital
  (0/0 and corrected ∞/∞), Taylor (Theorem A.20, Corollary A.2 corrected), concavity and tangents.
* **SeveralVariables** (§A.8, Exercise A.28): the Jacobian, continuous partials give C¹ (Fact A.18),
  second-order Taylor (Theorem A.21 corrected), inverse and implicit function theorems
  (Theorems A.22–A.23).
* **NormedSeparation** (§A.9, Exercises A.29–A.32): norms, linear functionals and their continuity
  (Theorem A.24), duals, partial results on the duals of sequence spaces, geometric Hahn–Banach and
  separating hyperplanes (Theorems A.25–A.26 corrected).
* **SaddlePoint** (§A.10, Exercises A.33–A.34): the Slater saddle-point theorem (Theorem A.27,
  corrected to concave objectives), the first-order conditions (A.10) and their sufficiency
  (corrected).
* **KuhnTucker** (§A.10, Exercise A.35): the Kuhn–Tucker theorem (Theorem A.28) with nonnegative
  multipliers on inequality constraints, under linear independence of the active constraint
  gradients.

Not formalised: the surjectivity and isometry halves of the dual representations of ℓᵖ and c₀
(Example A.16(2), Fact A.20), proper separation of convex sets with disjoint relative interiors,
and a few illustrative examples (see the source map).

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
