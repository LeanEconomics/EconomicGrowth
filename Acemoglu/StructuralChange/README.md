# Acemoglu Chapter 20: structural change and economic growth, in Lean

This is the `Acemoglu/StructuralChange` proof project in
[LeanEconomics/EconomicGrowth](https://github.com/LeanEconomics/EconomicGrowth). It covers Chapter
20, "Structural Change and Economic Growth", of Daron Acemoglu, *Introduction to Modern Economic
Growth* (2008 manuscript of the Princeton University Press 2009 book), MS pp. 813–848, cited by
result number and manuscript page. Run the commands below from this directory.
[Return to the growth library index](../../README.md).

The chapter's models, all formalised here:

* **Non-balanced growth from the demand side** (§20.1): the Kongsamut–Rebelo–Xie model with
  Stone–Geary preferences, the household problem, constant growth paths and their dynamics
  (Propositions 20.1–20.4).
* **Non-balanced growth from the supply side** (§20.2): capital deepening and sectoral growth
  rates (Propositions 20.5–20.6, with the Rybczynski analogy), and the Acemoglu–Guerrieri
  two-sector CES model — the static equilibrium, its comparative statics (Propositions
  20.7–20.8), asymptotic sectoral dominance (Propositions 20.9–20.10) and the non-balanced constant
  growth path (Proposition 20.11).
* **Agricultural productivity and industrialisation** (§20.3): Matsuyama's closed economy
  (Proposition 20.12), its expanding-variety and open-economy versions, and services with
  manufacturing (Exercises 20.17–20.20).

The results reuse Chapter 8 (the neoclassical growth model), Chapter 13 (the lab-equipment model)
and MWG's two-by-two general-equilibrium model in LeanMicroeconomics. Phase 2 proved,
from Chapter 7's stable manifold theorem, nonlinear local saddle-path stability of the
Acemoglu–Guerrieri system (Exercise 20.16(5)) and local existence of paths converging to its
constant growth path. Phase 2 also proved
necessity of the Euler equation for Kongsamut–Rebelo–Xie equilibria, and of the full maximum
principle along every constant growth path; for a general equilibrium the transversality condition
and uniqueness of the path hold when a steady state exists and `g ≥ 0` or (20.21) holds
(`krx_maxPrinciple_holds`, `krx_equilibrium_unique`), and can fail without one
(`krx_maxPrinciple_general_false`). Proposition 20.11's equilibrium exists from every initial state
near the constant growth path, with an optimal household and all of the proposition's limits, and
is unique (`proposition_20_11_existence`); when (20.21) fails, Kongsamut–Rebelo–Xie equilibria
exist under stated conditions, but not always, contrary to Exercise 20.4(2). Deferred: existence
in Proposition 20.11 far from the constant growth path, and a world path with learning (`δ > 0`)
for Exercise 20.20(3).

**22 corrections and notes** are in [corrections](docs/corrections.md), most with a Lean
counterexample. Among them:

- The Euler equation (20.18) needs the preference weights to sum to one, and the transversality
  condition needs `ρ − n > (1−θ)Ση g`; Proposition 20.4's employment growth rates miss a factor
  `L(t)`, and Propositions 20.3–20.4 need `g ≠ 0`.
- Proposition 20.6 is false with three or more sectors.
- (20.53) and (20.57) have reversed signs, and "`g₂* > g*`" in Proposition 20.11 fails in one of
  its two cases.
- Exercise 20.20(2) is false as printed: comparing `X/B` across countries does not rank autarky
  prices.

Every numbered item and exercise is located in the [source map](docs/source-map.md). The library
contains **572 theorems**.

* **KRXStatic**, **KRXHousehold**, **KRXEquilibrium**, **KRXGrowth**, **KRXCounterexamples**,
  **KRXDynamics**, **KRXExercises**, **KRXNecessity**, **KRXTransversality**, **KRXNoSteadyState**,
  **KRXBorderline**, **KRXAsymptotics**, **KRXForcedSaddle**, **KRXForcedExistence** (§20.1, Exercises 20.1–20.10).
* **SupplySide**, **AcemogluGuerrieriStatic**, **AcemogluGuerrieriGrowth**,
  **AcemogluGuerrieriCGP**, **AcemogluGuerrieriStability**, **AcemogluGuerrieriEquilibrium**,
  **AcemogluGuerrieriOptimality**, **AcemogluGuerrieriCGPAsymptotics**,
  **AcemogluGuerrieriCGPEquilibrium** (§20.2, Exercises 20.11–20.16).
* **MatsuyamaClosed**, **MatsuyamaOpen**, **MatsuyamaVariety**, **ServicesManufacturing** (§20.3,
  Exercises 20.17–20.20).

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
