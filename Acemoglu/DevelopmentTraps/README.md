# Acemoglu Chapter 21: structural transformations and market failures in development, in Lean

This is the `Acemoglu/DevelopmentTraps` proof project in
[LeanEconomics/EconomicGrowth](https://github.com/LeanEconomics/EconomicGrowth). It covers Chapter
21, "Structural Transformations and Market Failures in Development", of Daron Acemoglu,
*Introduction to Modern Economic Growth* (2008 manuscript of the Princeton University Press 2009
book), MS pp. 849–923, cited by equation, section and manuscript page (the chapter has no numbered
propositions). Run the commands below from this directory.
[Return to the growth library index](../../README.md).

The chapter's models, all formalised here:

* **Financial development** (§21.1): the participation threshold and the capital map.
* **Malthus and the demographic transition** (§21.2): the Malthusian map as a discrete Solow map
  with a unique globally stable population, and the quality–quantity trade-off with its trap
  condition (corrected).
* **Surplus labour, community enforcement and the dual economy** (§21.3), including the
  inappropriate-technology linear programme over measures.
* **Distance to the frontier** (§21.4): limit pricing, the appropriability effect, and the four
  equilibrium configurations including the trap.
* **The big push** (§21.5): multiplicity of equilibria and Pareto dominance.
* **Inequality and human capital** (§21.6): no borrowing, Galor–Zeira, and Bénabou's log-normal
  model on Mathlib's Gaussian distribution.
* **The unified reduced form** (§21.7): nullclines, local stability by a Lyapunov argument, and
  global stability when `f_x ≡ 0`; the general case (planar cooperative convergence) is stated
  precisely with that instance and deferred.

The results reuse the SolowSwan discrete-time library and Solow1956, Chapter 8 and Appendix B.
**32 corrections and notes** are in [corrections](docs/corrections.md), most with a Lean
counterexample. Among them:

- The value functions `V^U`, `V^S` of the demographic transition drop a term, so the trap condition
  (21.20) and (21.21)–(21.23) are wrong as printed.
- The claim "`γ > 1+g` implies `a(t) → 1`" (§21.4) is false, and (21.41) needs `η̄ − η < γ̄ − γ`.
- The two-point solution of the dual economy needs a chord condition, and the printed migration
  interval (21.26) is empty.
- No development trap exists in the community-enforcement model as stated.
- In Bénabou's model the maximum is the limit `σ → 0⁻`, not `σ → −∞`.

Every numbered equation and exercise is located in the [source map](docs/source-map.md). The
library contains **320 theorems**.

* **FinancialDevelopment**, **Malthus**, **DemographicTransition** (§21.1–21.2, Exercises
  21.1–21.3).
* **SurplusLabour**, **CommunityEnforcement**, **InappropriateTechnology**, **BigPush**,
  **DistanceToFrontier** (§21.3–21.5, Exercises 21.4–21.8).
* **NoBorrowing**, **GalorZeira**, **Benabou**, **BanerjeeNewman**, **HumanCapitalMatching**,
  **UnifiedTrap** (§21.6–21.7, Exercises 21.9–21.19).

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
