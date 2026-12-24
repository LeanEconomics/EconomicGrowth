# Acemoglu Appendix B: ordinary differential equations, in Lean

This is the `Acemoglu/DifferentialEquations` proof project in
[LeanEconomics/EconomicGrowth](https://github.com/LeanEconomics/EconomicGrowth). It covers Appendix
Chapter B, "Review of Ordinary Differential Equations", of Daron Acemoglu, *Introduction to Modern
Economic Growth* (2008 manuscript of the Princeton University Press 2009 book), MS pp. 1160–1178,
cited by result number and manuscript page. Run the commands below from this directory.
[Return to the growth library index](../../README.md).

The appendix reviews the differential and difference equations the book relies on: eigenvalues and
diagonalisation, the fundamental theorems of calculus and Leibniz's rule, linear differential
equations and the state-transition matrix, linearisation and Grobman–Hartman, separable and exact
equations, existence and uniqueness (Picard–Lindelöf, Peano), continuous dependence on initial
conditions and parameters, and linear difference equations. The integral theorems, Picard–Lindelöf
and Gronwall come from Mathlib; the scalar difference-equation results reuse Miao's
`DifferenceEquations` library in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). New proofs
include global existence and uniqueness on a compact interval for globally Lipschitz fields (any
normed space), continuous dependence, the corrected Leibniz rule with variable limits, the
variation-of-constants formula, and local exponential stability of a steady state with a uniformly
dissipative linearisation. Peano's theorem (open domains, scalar and systems) and Kamke's continuous
dependence under uniqueness are proved in general (Phase 2); Grobman–Hartman is stated precisely
and proved in concrete instances, its general proof deferred. **13 corrections** to the printed text, most
with a Lean counterexample, are in [corrections](docs/corrections.md); every numbered item and all
ten exercises are located in the [source map](docs/source-map.md). The library contains
**221 theorems**.

* **IntegralsEigen** (§B.1–B.2, Exercise B.1): invertibility and determinants, diagonalisation with
  distinct real eigenvalues, Theorems B.1–B.3, Leibniz's rule (Theorem B.4, corrected, with a
  counterexample to the printed version).
* **LinearODE** (§B.3, Exercises B.2–B.7): scalar linear equations (B.4)–(B.11) with uniqueness,
  Exercise B.3 corrected, systems with distinct real eigenvalues (Theorem B.5) and their stability,
  the state-transition matrix and its properties (B.15)–(B.18), variation of constants (Theorem B.6).
* **NonlinearSeparable** (§B.4–B.5, Exercise B.8): linearisation and local stability, Grobman–Hartman
  (Theorem B.7, stated with instances), separable and exact equations, Examples B.1–B.2 (corrected),
  utility with constant relative risk aversion.
* **ExistenceUniqueness** (§B.6–B.7): the Lipschitz conditions (Definitions B.1–B.2), Picard's
  theorems (B.8, B.10, corrected to interior initial points), existence and uniqueness on compact
  intervals (B.9, B.11, corrected to `X = ℝⁿ`), Peano (B.12, corrected to open X), continuous
  dependence (B.13, corrected to Lipschitz fields).
* **ODECompactness, PeanoExistence, KamkeContinuity** (Phase 2): Arzelà–Ascoli for uniformly
  Lipschitz curves, Peano's theorem in finite dimensions (Theorem B.12 and its systems form), and
  Kamke's continuous dependence when the unperturbed solution is unique (Theorem B.13).
* **PeanoGlobal, KamkeOpenDomain** (Phase 2): existence on a whole compact interval when solutions
  stay in a compact subset of the domain (Theorems B.9 and B.11 on a proper subset `X`), and Kamke's
  theorem with the field continuous only on an open domain.
* **FlowDifferentiability** (Phase 2): the flow of a `C¹` field is `C¹` and strictly
  differentiable in the initial condition, with derivative the solution of the variational
  equation.
* **DifferenceEquationsB** (§B.8, Exercises B.9–B.10): the scalar linear difference equation,
  systems with distinct eigenvalues (Theorem B.14), the general linear solution with the
  state-transition product (Theorem B.15, corrected), existence and uniqueness (Theorem B.16), the
  n-th order equation.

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
