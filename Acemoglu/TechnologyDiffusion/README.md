# Acemoglu Chapter 18: diffusion of technology, in Lean

This is the `Acemoglu/TechnologyDiffusion` proof project in
[LeanEconomics/EconomicGrowth](https://github.com/LeanEconomics/EconomicGrowth). It covers Chapter
18, "Diffusion of Technology", of Daron Acemoglu, *Introduction to Modern Economic Growth* (2008
manuscript of the Princeton University Press 2009 book), MS pp. 701–749, cited by result number and
manuscript page. Run the commands below from this directory.
[Return to the growth library index](../../README.md).

The chapter's models, all formalised here:

* **Diffusion with exogenous growth** (§18.2): the technology gap and the asymptotically autonomous
  Solow equation, with global convergence proved analytically (Propositions 18.1–18.2), the Ramsey
  version (Proposition 18.3) and the Nelson–Phelps corollary.
* **Technology transfer and world growth** (§18.3): the lab-equipment model of Chapter 13 with
  catch-up, its steady state and local saddle-path stability (Proposition 18.4), and the world
  growth rate (Proposition 18.5), which has a closed form.
* **Inappropriate technologies** (§18.4.1–18.4.2), including the Basu–Weil example.
* **Appropriate technology** (§18.4.3): the Acemoglu–Zilibotti model on a continuum of sectors
  (Propositions 18.6–18.8).
* **Contracting and technology adoption** (§18.5): the Acemoglu–Antràs–Helpman model with complete
  and incomplete contracts (Propositions 18.9, 18.11–18.12) and the asymptotic Shapley value
  (Proposition 18.10), from the Shapley value of LeanMicroeconomics' MWG project.

The saddle path of Proposition 18.3 when the country's growth rate varies over time is proved
locally (Phase 2: near the steady state from any late enough date, by the stable manifold theorem
in the variables `(e^{−βt/2}, k, c)`). Two results are stated precisely, with proved instances,
and their general proofs are deferred: that saddle path from every `k(0) > 0`, and the global
stability of Proposition 18.4.

The results reuse Chapter 2 (Solow), Chapter 8 (the neoclassical growth model), Chapter 13 (the
lab-equipment model), Chapter 15 (directed technical change), Appendix B, and the repository's
SolowSwan and RamseyCassKoopmans projects. **13 corrections and notes** are in
[corrections](docs/corrections.md). Among them:

- The aggregate output formula (18.22) has the wrong constant: it is `e^{−1}/(1−β)`, not
  `exp(−β)`.
- In the Acemoglu–Antràs–Helpman model the restrictions on `Γ` cannot hold when `β(κ+1) > 1`, so
  Propositions 18.9 and 18.11 need `β(κ+1) < 1`; at `β(κ+1) = 1` the existence claim of
  Proposition 18.9 is false.
- Proposition 18.11's comparative static in `α` fails at `μ = 1`.
- Proposition 18.3 also needs `ρ > nⱼ` (as Chapter 8 does).

Every numbered item and exercise is located in the [source map](docs/source-map.md). The library
contains **288 theorems**.

* **BenchmarkDiffusion**, **BenchmarkDiffusionRamsey** (§18.2, Exercises 18.1–18.10).
* **TechTransfer**, **TechTransferDynamics**, **WorldGrowth** (§18.3, Exercises 18.11–18.19).
* **InappropriateTechnology** (§18.4.1–18.4.2, Exercise 18.20).
* **AppropriateTechnology** (§18.4.3, Exercises 18.21–18.26).
* **AAHContracting**, **AsymptoticShapley** (§18.5, Exercises 18.27–18.30).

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
