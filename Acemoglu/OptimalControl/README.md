# Acemoglu Chapter 7: the theory of optimal control, in Lean

This is the `Acemoglu/OptimalControl` proof project in
[LeanEconomics/EconomicGrowth](https://github.com/LeanEconomics/EconomicGrowth). It covers Chapter
7, "Review of the Theory of Optimal Control", of Daron Acemoglu, *Introduction to Modern Economic
Growth* (2008 manuscript of the Princeton University Press 2009 book), MS pp. 259–306, cited by
result number and manuscript page. Run the commands below from this directory.
[Return to the growth library index](../../README.md).

Mathlib has no calculus of variations and no maximum principle, so most of this chapter is new
work. What is proved:

* the free-endpoint necessary conditions (Theorem 7.1), by a first variation of the control with
  the perturbed state built from Appendix B's global existence theorem and Grönwall estimates;
* the Euler–Lagrange equation and the shortest-path problem;
* Mangasarian and Arrow sufficiency for finite and infinite horizons, scalar and in inner-product
  spaces, with the correct uniqueness statements (Theorems 7.4, 7.5, 7.7, 7.8, 7.11, 7.12, 7.15,
  7.16);
* the continuous-time principle of optimality and the Hamilton–Jacobi–Bellman identity along optimal
  paths (Lemma 7.1, Theorem 7.10), the current-value form, Hotelling's rule;
* the linear saddle-path theorem in `ℝⁿ` (Theorem 7.18: the convergent initial conditions form an
  affine subspace whose dimension is the number of stable eigenvalues), optimal growth via this
  repository's Cass certificate, and the q-theory of investment, including monotone convergence
  along the stable arm for the full nonlinear system.

Necessity of the transversality condition (corrected Theorems 7.13–7.14) is proved in general
(Phase 2) for concave problems, and the costate of the maximum principle is proved to be the
derivative of the value function, `λ(t) = V_x(t, x̂(t))`, including `V'(k) = q` (7.67). The
stable manifold theorem for hyperbolic `C¹` flows (Theorem 7.19) is proved in general (Phase 2,
Lyapunov–Perron). The maximum principle with the abnormal multiplier is proved in general for
Theorems 7.2, 7.3 and 7.6 (Phase 2: Fritz John with the inverse function theorem, and continuous
needle variations), and the corrected Theorem 7.9 (Halkin) in full, from any initial time, through a
fixed-endpoint maximum principle with the abnormal multiplier. The same necessary conditions, and
Mangasarian and Arrow sufficiency, are proved for the book's piecewise-continuous controls and for
vector states (`piecewise_maxPrinciple`, `theorem_7_9_piecewise`), with a problem whose optimal
control must jump. Existence (Theorem 7.17) is stated in corrected form with proved instances; its
general proof is deferred.

Dependencies: `RamseyCassKoopmans`, `Solow1956`, `UzawaModern`, our `AcemogluSolow` (Chapter 2) and
`AcemogluDifferentialEquations` (Appendix B) by path; DynamicProgramming's AKMM `ContinuousTime`,
`EulerTransversality` and SLP `DeterministicDynamics` by a pinned git require. **37 corrections and
remarks** are in [corrections](docs/corrections.md), most with a Lean counterexample. Among them:

- Theorem 7.1 needs a uniform interiority margin.
- The maximised Hamiltonian need not equal the Hamiltonian at the candidate, as the Arrow theorems
  claim.
- `lim H = 0` (Theorem 7.13) and the strong transversality condition (7.56) fail for problems
  meeting the printed hypotheses.
- Theorems 7.15–7.16 need sign conditions.
- Theorem 7.17 is false without convexity.

Every numbered item and exercise is located in the [source map](docs/source-map.md). The library
contains **619 theorems**.

* **FirstVariation**, **NecessaryConditions** (§7.1): Theorem 7.1.
* **Sufficiency**, **MaximumPrinciple** (§7.2): Mangasarian and Arrow, Theorems 7.3–7.5.
* **FixedEndpoint**, **Vector** (§7.1–7.2, Exercises 7.3–7.5, 7.8, 7.10): Theorem 7.2, Theorems 7.6–7.8,
  Euler–Lagrange.
* **Examples** (Example 7.1, Exercises 7.1, 7.2, 7.6, 7.9).
* **InfiniteHorizon**, **InfHorizonSufficiency**, **InfHorizonNecessity** (§7.3–7.4): Lemma 7.1,
  Theorems 7.9–7.13, Example 7.2.
* **Discounted**, **DiscountedExamples**, **Hotelling** (§7.5, Exercises 7.13, 7.15, 7.16, 7.19, 7.22):
  Theorems 7.14–7.16, Example 7.3.
* **TimeConsistency** (Exercise 7.21), **FiniteHorizonExercises** (Exercises 7.14, 7.17, 7.18).
* **Existence**, **ExistenceChattering** (§7.6): Theorem 7.17.
* **VectorMaxPrinciple**, **PiecewiseNecessity**, **PiecewiseInfiniteHorizon**,
  **PiecewiseSufficiency**, **PiecewiseExamples**, **ContinuousCompetitors** (§7.1–7.3):
  piecewise-continuous controls and vector states.
* **CostateEnvelope**, **CostateEnvelopeTheorem** and six further modules (§7.3–7.5, 7.8): the
  costate as the derivative of the value function.
* **OptimalGrowth** (§7.7, Exercise 7.23), **LinearSaddle** (Theorems 7.18–7.19), **QTheory** (§7.8,
  Exercise 7.24).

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
