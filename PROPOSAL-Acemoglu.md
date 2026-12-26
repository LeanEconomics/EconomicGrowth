# Proposal: Acemoglu, *Introduction to Modern Economic Growth*, in Lean

**Source.** Daron Acemoglu, *Introduction to Modern Economic Growth*, the 2008 manuscript of the
Princeton University Press 2009 book: 1,248 PDF pages, 24 chapters in nine parts plus
mathematical appendices A (real analysis and optimisation), B (ordinary differential equations),
C (dynamic games) and D (list of theorems). The PDF is
`~/Dropbox/Papers_and_Textbooks/Various Textbooks/ToFormalize/Acemoglu - Introduction to Modern Economic Growth.pdf`
(text layer OK; printed page = PDF page − 13 in the first half, − 21 later; exact map in
`~/.cache/lean-builds/acemoglu-work/pagemap.txt`). The chapter structure and proposition
numbering match the published book; **page numbers do not** (Proposition 2.7 is p. 58 here, p. 50
in print) and Chapter 2's equation numbers are one lower here. Nothing from the book is
reproduced in the repository.

**Character.** A theorem-and-exercise textbook, unlike AKMM: 119 numbered theorems (list in
`notes-Acemoglu/theorem_list.md`; Appendix D lists 117, omitting Theorems 2.6–2.7), several hundred
numbered propositions, lemmas and corollaries, and **543 exercises, of which about 442 are
analytic** (a formalisable claim). Chapters 1 and 24 are narrative; Chapters 3–4 are mostly
empirical.

**Surveys.** Seven survey agents read every chapter and appendix (2026-12-08). Their notes —
section tables, formalisable inventories with reuse tags, exercise verdicts, obstacles and printed
errors with the checks behind them — are in `notes-Acemoglu/survey_chNN.md` (kept beside the repository, not in it), with
`notes-Acemoglu/summary.tsv` and the check scripts in `notes-Acemoglu/scratch/`. Estimated
**≈2,000 new theorems** across 24 projects (the AKMM and Miao counts came out well above their
survey estimates, so this is a floor), and **≈245 printed errors**, roughly 150 substantive,
including about 30 results that are **false as stated** (each with a counterexample or check).

**Target.** `LeanEconomics/EconomicGrowth`, a new top-level folder `Acemoglu/` beside the existing
`SolowSwan/`, `Uzawa/` and `RamseyCassKoopmans/` projects, which already formalise much of
Chapters 2 and 8 (and Propositions 6.1–6.4 in their discrete-time library).

Status: decisions settled 2026-12-08 (§4, all as recommended); Phase 0 scaffold done 2026-12-08; Appendix A done 2026-12-11 (250 theorems, 28 corrections); Appendix B done
2026-12-11 (125 theorems, 13 corrections); Chapter 2 done 2026-12-13 (266 theorems, 22
corrections); Chapters 3–4 done 2026-12-13 (192 theorems, 16 corrections); Chapter 5 done 2026-12-13 (136
theorems, 17 corrections); RamseyCassKoopmans' `DiscreteTime` library renamed `RCKDiscreteTime`
2026-12-14; Chapter 6 done 2026-12-14 (171 theorems, 24 corrections); Chapter 7 done 2026-12-14 (310
theorems, 37 corrections; general necessity, existence and stable manifold deferred); Chapter 8
done 2026-12-14 (167 theorems, 12 corrections); Chapter 9 done 2026-12-19 (311 theorems, 20
corrections); Chapter 10 done 2026-12-19 (136 theorems, 14 corrections); Chapter 11 done 2026-12-19 (140
theorems, 12 corrections); Chapter 12 done 2026-12-21 (109 theorems, 15 corrections); Chapter 13 done 2026-12-21 (170
theorems, 13 corrections); Chapter 14 done 2026-12-21 (265 theorems, 23 corrections; exact
continuum LLN, barrier firm-size existence and step-by-step MPE existence deferred) ; Chapter 15 done
2026-12-21 (228 theorems, 21 corrections) ; Chapter 16 done 2026-12-21 (239
theorems, 25 corrections; a.s. divergence of consumption deferred) ; Chapter 17 done 2026-12-21 (328 theorems, 32
corrections and notes; Bewley stationary equilibrium with income risk not exhibited); Chapter 18
done 2026-12-23 (247 theorems, 13 corrections and notes; non-autonomous saddle path and global
stability of Prop 18.4 deferred); Chapter 19 done 2026-12-23 (254 theorems, 27 corrections and notes; Prop 19.3 transition existence and
J ≥ 3 stability deferred); Chapter 20 done 2026-12-23 (334 theorems, 21 corrections and notes; KRX path necessity, AG CGP existence and
nonlinear stability deferred); Chapter 21 done 2026-12-23 (320 theorems, 32 corrections and notes; planar cooperative global
stability deferred); Appendix C done 2026-12-23 (159 theorems, 19 corrections and notes); Chapter 22 done 2026-12-23 (393 theorems, 38 corrections and notes); Chapter 23 done 2026-12-24 (250 theorems,
27 corrections and notes) on branch `acemoglu-ch23-political-institutions`. All formalisable
chapters and appendices are done.

---

## 1. Layout and conventions

Same conventions as the AKMM, Miao and Heer–Maußner programmes:

- **One independent Lean 4 / Mathlib v4.34.0 project per chapter** (merges in §2), built one
  chapter at a time, each with a README library map, `docs/source-map.md`, `docs/corrections.md`,
  `proof-manifest.json` and the `scripts/verify.py` audit (build, fresh concatenated elaboration,
  axiom audit allowing only `propext`, `Classical.choice`, `Quot.sound`); a CI matrix entry in
  `.github/workflows/check.yml`; a row in the root README.
- **Folder and namespace** `Acemoglu/<Project>`, lean_lib `Acemoglu<Project>`, namespace
  `Acemoglu.<Project>`. Licence: the repository's Unlicense.
- **Docstrings** cite the book: `/-- Acemoglu, Proposition 8.4, p. 330: ... -/`; every numbered
  result, every exercise and every precise claim the text derives appears in the source map,
  formalised or listed with a reason.
- **What is formalised.** Every numbered Theorem/Proposition/Lemma/Corollary, the derivations
  the text carries out, and the analytic exercises (decision 4). Data, regressions, figures,
  calibrated numbers and narrative are listed as not formalised.
- **Corrections.** Where the book is false or imprecise as printed, the corrected statement is
  proved, with a Lean counterexample to the printed one when it is false. Recorded in each
  project's `docs/corrections.md`.
- **Non-vacuity.** No Prop-valued hypothesis structure without a proved concrete instance; a
  result the book cites but does not prove (or that decision 6 defers) may enter as a hypothesis
  only with a proved instance where it holds (the Miao rule).
- **Dependencies, not copies** (the AKMM rule): `path` requires for projects in this repository
  (SolowSwan, Uzawa, RamseyCassKoopmans, earlier `Acemoglu/*` chapters) and `git` requires pinned
  to a commit for the other LeanEconomics repositories (DynamicProgramming for SLP/Miao/AKMM/LS,
  LeanEconomics for Berge/Kakutani/Brouwer/OLG, LeanMicroeconomics for MWG/Tirole/Osborne–Rubinstein).
  The existing three projects are **not edited**; gaps in them (e.g. `f(0) > 0`, log utility in
  discrete-time Cass, investment without irreversibility) are proved in the Acemoglu projects.
- **Branches** `acemoglu-chN-<name>`, stacked in build order, committed only after `verify.py`
  passes, never pushed by the assistant.
- **Worktree and build cache.** A worktree of EconomicGrowth under
  `~/.cache/lean-builds/worktrees/EconomicGrowth-acemoglu`, cut from `origin/main` (6e58012);
  builds in `~/.cache/lean-builds/EconomicGrowth-Acemoglu-<P>`, `packages/` = per-package
  symlinks to the ONE shared Mathlib plus real clones of git deps.

**Dependency setup (tested in Phase 0).** DynamicProgramming's AKMM projects already `require`
EconomicGrowth's `Solow1956` and `RamseyCassKoopmans` by `git` at rev 9ec4dd0b. A stub project
requiring `../../SolowSwan` (path) together with DynamicProgramming `AKMM/ContinuousTime` (git, rev
0d9ef27) resolved `Solow1956` to the root's path declaration, kept Mathlib at the shared pin
(5ed2965), co-imported both, and passed `verify.py` and its unit tests. A package that only the git
dependency requires (here `RamseyCassKoopmans`) comes from the git pin unless the Acemoglu project
also requires it by path, which it should whenever it imports it.
- **Verifier.** Acemoglu projects use the AKMM `scripts/verify.py` (no TheoryDebugger evidence step;
  hashes `UNLICENSE`) and its `test_verify.py`. Imports from dependencies are library imports.
  The repository's rules apply: no `private`, `instance`, `inductive`, `opaque` or `extends`;
  `structure ... where` on one line.
- **Manifests.** A new project's `lake-manifest.json` is SolowSwan's with `lake update <new deps>`
  only (Mathlib untouched); existing projects' pins are never changed.
- **CI.** `check.yml` fetches the full Mathlib cache for projects with more than one `[[require]]`;
  each chapter adds its `Acemoglu/<Project>` matrix entry.

---

## 2. Chapter projects

Abbreviations: **EG** = this repository (SolowSwan, Uzawa, RCK); **DP** = DynamicProgramming
(SLP `RecursiveMethods/*`, Miao `EconomicDynamics/*`, AKMM `AKMM/*`, LS `LjungqvistSargent/*`);
**LE** = LeanEconomics; **MWG / TIO / O&R** = LeanMicroeconomics `MicroeconomicTheory`,
`IndustrialOrganization`, `GameTheory`. Estimates are new theorems (text + analytic exercises).

| Ch | Project | Est. | Diff. | Analytic ex. | Main reuse | Main obstacle |
|---|---|---|---|---|---|---|
| 1 | (none; 3 identities folded into Ch 2) | 3 | low | 0/0 | — | — |
| 2 | `Solow` | 90 | med | 13/20 | EG SolowSwan (Props 2.2–2.9, 2.13, both times), EG Uzawa (Thm 2.7), Miao `theorem_1_4_1`, AKMM Solow | n-dim linearised stability (Hurwitz, spectral radius, Lyapunov) not in Mathlib; `f(0)>0` cases; CES limits |
| 3 | `SolowData` | 35 | med | 9/11 | EG convergence speed, AKMM growth accounting | global stability of a planar cooperative ODE (Prop 3.2) |
| 4 | folded into `SolowData` (Simon–Kremer) | 8 | low | 2/4 | — | finite-time blow-up (trivial) |
| 5 | `Foundations` | 55 | med-high | 11/14 | MWG 4.B/4.D/5.E/16.C/17.E/19.D/20.H, SLP Ch 15 `ParetoOptimaEquilibria`, AKMM Welfare | infinite-dimensional welfare theorems; continuum of households |
| 6 | `DynamicProgramming` | 45 | low-med | 17/20 | SLP `DeterministicDP` (Thms 4.2–4.15, `LogGrowth`), Blackwell, EG RCK DiscreteTime | fitting Ass. 3′/log utility to SLP/EG primitives; turnpike (Ex 6.17) |
| 7 | `OptimalControl` | 70+ | **high** | 18/24 | AKMM `ContinuousTime` (Mangasarian, current-value H), EG `CassCertificate`, SLP `StableManifold` | **Pontryagin necessity, TVC necessity, existence, stable manifold for flows — none in Mathlib** (decision 6) |
| 8 | `NeoclassicalGrowth` | 80 | med | 19/25 | EG RCK (every numbered proposition maps), AKMM ContinuousTime | saddle path without irreversibility (all k₀>k*); NPG/TVC sufficiency with negative assets; detrending lemma |
| 9 | `OverlappingGenerations` | 90 | med (Blanchard high) | 28/31 | Miao OLG, LE `OLG/Diamond`, AKMM Balasko–Shell | continuum of cohorts (improper integrals, Leibniz); Blanchard saddle path with no planner |
| 10 | `HumanCapital` | 85 | med | 15/19 | AKMM `mangasarian*`, EG RCK via h=ξ(k) | sufficiency with nonconvex φ; bang-singular controls |
| 11 | `EndogenousGrowth` | 75 | low-med | 18/20 | AKMM `AKGrowth`, LS Ch 15 (discrete Romer, Uzawa–Lucas) | "no transitional dynamics" uniqueness needs Euler+TVC necessity |
| 12 | `TechnologicalChange` | 45 | low-med | 10/14 | TIO `ValueOfInnovation` (Arrow replacement), MWG `BertrandCosts`, TIO Dixit–Stiglitz | mostly reuse |
| 13 | `ExpandingVariety` | 70 | med | 22/26 | AKMM `Romer`/`RomerPlanner`/`Jones` | free-entry complementarity; HJB with time-varying r |
| 14 | `Schumpeterian` | 110 | **high** | 25/33 | AKMM `QualityLadders`/`Poisson`, TIO `PatentRaces` | **Poisson processes** (no library): exact LLN over a continuum of lines, firm-size stationary distribution |
| 15 | `DirectedTechnicalChange` | 85 | med | 26/32 | AKMM Romer/Jones, EG Uzawa, Mathlib Pareto | CES sign bookkeeping; two-sector free-entry stability |
| 16 | `StochasticDP` | 105 | med | 15/15 | SLP `StochasticDP` (Thms 9.2–9.11 cover 16.1–16.7, 16.9–16.13), LS SelfInsurance | finite-chain history plans ↔ measure-theoretic plans; a.s. divergence (Ex 16.10) |
| 17 | `StochasticGrowth` | 160 | med-high | 28/30 | SLP Ex 10.1, Miao `ay_*`, `ex7_lgK`, LE Aiyagari, LS CompleteMarkets | equilibrium on an infinite event tree; Acemoglu–Zilibotti continuum of sectors |
| 18 | `TechnologyDiffusion` | 150 | med-high | 21/31 | EG SolowSwan, EG RCK, MWG Shapley (defn) | non-autonomous saddle-path stability; asymptotic Shapley limit |
| 19 | `TradeAndGrowth` | 155 | med-high | 24/33 | EG RCK (integrated world), Obstfeld–Rogoff `AKModel` | global stability of the J-country Acemoglu–Ventura system |
| 20 | `StructuralChange` | 115 | med | 18/20 | EG RCK, EG SolowSwan/Uzawa CRS lemmas | non-balanced constant growth path existence/stability |
| 21 | `DevelopmentTraps` | 95 | med | 12/19 | EG SolowSwan DiscreteTime | migration ODE with a differential inclusion; planar cooperative system |
| 22 | `PoliticalEconomy` | 105 | med-high | 31/36 | MWG SocialChoice (Arrow, median voter), O&R, DP DynamicGames | MPE/SPE of infinite-horizon political games with a continuum of producers |
| 23 | `PoliticalInstitutions` | 75 | med-high | 15/20 | Ch 22, Appendix C, DP `dg_IsMPE` | global optimality behind FOC-built symmetric equilibria |
| 24 | (none; narrative) | 0 | — | 0/0 | — | — |
| A | `RealAnalysis` | 45 | med | 34/35 | Mathlib (Heine–Borel, IFT, Hahn–Banach, Lagrange), LE Berge/Kakutani/Brouwer, SLP preliminaries, MWG `farkas` | KKT with inequalities + Slater saddle point; sequence-space duals |
| B | `DifferentialEquations` | 30 | med | 10/10 | Mathlib (Picard–Lindelöf, Gronwall, matrix exp), Miao/SLP linear systems | Grobman–Hartman, Peano, non-Lipschitz dependence (decision 6) |
| C | `DynamicGames` | 40 | med | 1/1 | Miao `DynamicGames` (one-shot deviation, MPE), TIO `FolkTheorems`, LE `kakutani` | MPE existence; correct N-player folk theorem |

Total ≈2,020. Largest: Ch 17, 19, 18, 20, 14.

---

## 3. What the surveys found in the text

About **245 printed errors**, roughly 150 substantive, with the check behind each in the chapter
surveys. The ones that change a theorem:

- **False as stated (selection).** Thm 5.5 (First Welfare Theorem) assumes local non-satiation
  only at x* — 2-good, 2-household counterexample; (5.18) sequential budget admits no equilibrium.
  Thm 6.2(ii) false under Ass. 6.1 alone. Thms 7.2, 7.6, 7.9 false without the abnormal
  multiplier λ₀; Thm 7.13 (lim H = 0) false; Thm 7.17 (existence) false without convexity;
  the "unique" claims of 7.5/7.8/7.11–7.12/7.15–7.16 hold only for the state path or not at all.
  Thms A.11(2), A.26 (once interior is dropped), A.27 (quasi-concave f), Leibniz (B.4), B.13
  (without uniqueness). Ex 2.2 stability count; Prop 12.3 for drastic innovations; Prop 14.9
  (exact Pareto); Prop 14.3's "may exceed the optimum" (never, under (14.5)); Props 15.8–15.9
  need σ < 1/δ; Props 19.2, 19.15, 19.16; Prop 20.4, (20.53), (20.67); Prop 23.6(2); Ch 21's
  "γ > 1+g ⇒ a(t) → 1"; Theorem 16.3 uniqueness only among bounded V; folk theorems C.6–C.7
  need full dimensionality for N ≥ 3.
- **Missing hypotheses (selection).** Prop 2.5 δ ≤ 1; Prop 8.x strict concavity of u; Prop 11.6
  needs (1−θ)(f̃(L)−δ) < ρ; Props 13.3/13.5 planner TVC; Thm 16.2 positive-probability
  histories; Thm 16.10 Feller; Prop 17.2 (policy increasing in z) unproven for persistent
  chains; Arrow's theorem without |P| ≥ 3; AAH existence needs β(κ+1) < 1; Ch 21 Galor–Zeira
  steady states.
- **Wrong formulas (selection).** Ch 4 (4.3)–(4.7) hold only for Y = (AZ)^{1−α}L^α; (9.53)
  sign of ζ; the 1/β wage slip in (22.21)–(22.24), repeated in (23.10)–(23.17); Prop 17.8's
  s* missing K^α; (14.102) missing (1−μ₀); Taylor II (A.21).
- **Numbering.** Uzawa is Theorem 2.7 in this manuscript; EG's docs call it 2.6 (published-book
  numbering — not verifiable locally).

---

## 4. Decisions (settled by the user, 2026-12-08: all as recommended below, in **bold**)

1. **Repository and folder:** **`EconomicGrowth/Acemoglu/<Project>`, namespace `Acemoglu.<Project>`**;
   existing SolowSwan/Uzawa/RCK untouched and used as path dependencies. (Alternative: extend
   SolowSwan and RCK in place for Ch 2 and Ch 8.)
2. **Citations:** the manuscript in hand differs from the printed book in pages (and Ch 2
   equation numbers), while EG's existing source maps cite the printed 2009 pages.
   **Cite result/equation numbers plus manuscript pages marked "MS p."**, with a note in the
   root README; or supply the printed book and cite that.
3. **Order:** **Appendices A and B first** (everything downstream cites them), then book order
   2 → 23, with Appendix C immediately before Ch 22. Ch 1 and 24 get no project; Ch 4 folds
   into Ch 3.
4. **Exercises:** **analytic exercises in** (≈442 of 543), partial ones formalised in the part
   that is a claim; open-ended/numerical ones listed.
5. **Gaps in the existing EG projects** (f(0) > 0, log utility in discrete Cass, Cass without
   irreversibility, Thm 2.1 for general degree): **proved inside the Acemoglu projects**, not by
   editing SolowSwan/RCK.
6. **Hard theorems the book states but does not prove** — general Pontryagin necessity (finite
   and infinite horizon, with λ₀), necessity of transversality conditions (Michel/Kamihigashi
   hypotheses), existence (Thm 7.17 with convexity), stable manifold for flows (Thm 7.19),
   Grobman–Hartman, Peano, Poisson-process LLN over a continuum (Ch 14), MPE existence (App C):
   **first pass: sufficiency directions and every result proved from them; necessity results
   stated in corrected form with the hypothesis they need and a proved instance; then ask
   (as AKMM decision 5) whether to attempt finite-horizon Pontryagin necessity (needle
   variations), the stable manifold for flows and Grobman–Hartman in a Phase 2.** Unlike AKMM,
   Ch 7 *states* these theorems, so a full Ch 7 needs them; this is the single biggest scope
   choice.
7. **Continuous time:** follow the book (most of the book is continuous time).
8. **The errors:** recorded in `docs/corrections.md`; nothing sent to the author by the assistant.
9. **Cadence:** **chapter by chapter, asking after each of A, B, then in blocks** (2–5, 6–8,
   9–11, 12–15, 16–17, 18–21, C+22–23), as the user did for AKMM.

---

## 5. Plan

Phase 0 (done 2026-12-08): EconomicGrowth worktree from `origin/main` 6e58012, branch
`acemoglu-scaffold`; this proposal, the root README section, the CI cache rule, and the dependency
test of §1 on a stub project (not committed). Then one chapter at a time: base project with declared dependencies, a common brief, two or
three section agents per chapter in separate scratch projects, a merge with clash checks and
pruning, docs, `verify.py` in the real project, a commit on a stacked branch, README row and
proposal status updated.

---

## 6. Phase 2: the deferred general results (settled 2026-12-24)

The book is done: 5,500 theorems. Phase 2 replaces the Prop-valued hypotheses of decision 6 (and a
few later gaps without instances) with proofs. Each item is proved **in the project that states
it**; downstream projects that carry the Prop as a hypothesis gain an unconditional corollary. Each
item is committed on the stack once green (same recipe as the chapters). What Mathlib at the pin
has: Picard–Lindelöf, Gronwall, Arzelà–Ascoli, the strong law, martingale convergence. LeanEconomics
adds Brouwer, Kakutani and Schauder. Mathlib does **not** have: Peano, differentiable dependence on
initial data, stable manifolds, Grobman–Hartman, Lyapunov/LaSalle, a maximum principle, or a
Fubini-extension LLN.

### Workstreams

| # | Item | Project | Needs | Difficulty |
|---|---|---|---|---|
| A1 | Peano (Thm B.12), via Schauder on the Picard operator | DifferentialEquations | LeanEconomics Schauder | medium |
| A2 | Kamke (Thm B.13, uniqueness in place of Lipschitz) | DifferentialEquations | A1 (compactness) | medium |
| A3 | Local asymptotic stability when every eigenvalue of `DG(x*)` has negative real part (§B.4 general case) | DifferentialEquations | Ch 2 Lyapunov equation `IsHurwitzMatrix` | medium |
| A4 | Ch 19: LaSalle-type argument, global stability for J ≥ 3 in the AK model (`armingtonGlobalStability`) | TradeAndGrowth | Lyapunov function already proved | medium |
| A5 | Ch 19: existence of the Prop 19.3 transition path (discounted-wage integrability, gluing) | TradeAndGrowth | Ch 8 saddle path | medium |
| A6 | Ch 21: planar cooperative systems converge (Hirsch, `unifiedTrap_CooperativeConvergence`) | DevelopmentTraps | Kamke comparison (A2 helps) | medium–hard |
| A7 | TVC necessity under concavity (Kamihigashi 2001; corrected 7.13/7.14) | OptimalControl | value-function argument, no PMP | medium–hard |
| A8 | Games: SPE payoff set attained for finite games (Thm C.5), MPE existence for Ch 14 step-by-step (Brouwer/Kakutani), Lean refutation of Props 23.10–23.11 for `M > 1` with a closed-form `F` (logistic), link Prop 22.23 to §22.6 | DynamicGames, Schumpeterian, PoliticalInstitutions, PoliticalEconomy | LeanEconomics fixed points | easy–hard |
| B1 | Differentiable dependence on initial conditions: the flow is `C¹`, `Dφ` solves the variational equation | DifferentialEquations | Gronwall | hard |
| B2 | Stable manifold for hyperbolic `C¹` flows (Thm 7.19), by the Lyapunov–Perron integral equation | OptimalControl | B1, contraction | hard |
| B3 | Applications of B2: Ch 20 CGP existence and nonlinear stability (Prop 20.11, Ex 20.16(5)); Ch 18 saddle path for the asymptotically autonomous system (`diffusionSaddleStatement`) | StructuralChange, TechnologyDiffusion | B2 (+ asymptotic autonomy for Ch 18) | hard |
| B4 | Finite-horizon maximum principle with `λ₀` (Thms 7.2, 7.3, 7.6; Exs 7.5, 7.10), needle variations; admissible controls widened to piecewise continuous | OptimalControl | B1-type sensitivity estimates | hard |
| B5 | Halkin's infinite-horizon maximum principle (corrected Thm 7.9) from B4; then Ch 20 KRX necessity (`krx_MaxPrinciple`) | OptimalControl, StructuralChange | B4 | hard |
| C1 | Grobman–Hartman (Thm B.7) | DifferentialEquations | B1 | very hard |
| C2 | Filippov–Cesari existence (corrected Thm 7.17) | OptimalControl | weak compactness in `L²`, Mazur | very hard |
| C3 | Ch 18 Prop 18.4 global stability for general `θ, κ` | TechnologyDiffusion | model-specific phase analysis | hard |
| C4 | Stochastic: Ch 16 an `SIModel.Solution` with `β(1+r) < 1` (contraction) and `c → ∞` a.s. for `β(1+r) > 1`; Ch 17 a Bewley stationary equilibrium instance; Ch 14 barrier stationary law for `a + b > 0` | StochasticDynamicProgramming, StochasticGrowth, Schumpeterian | DP/LS libraries | hard–very hard |
| C5 | Exact LLN over a continuum (Ch 14) | Schumpeterian | a Fubini extension (Loeb/Sun construction) | research-scale |

### Decisions (settled by the user, 2026-12-24: all as recommended)

1. **Scope: tiers A and B** (A first, then B in the order B1 → B2 → B3, B4 → B5). Tier C stays
   deferred, except that C3/C4 items may be picked up if an approach falls out of A/B. C5 is not
   attempted: no Fubini extension exists in Lean, and building one is a research project.
2. **Placement: in place** (new modules in the stating project; the Prop def stays, now with
   `theorem <name>_holds`, and dependents get `_unconditional` corollaries). No new projects.
3. **Admissible controls (B4):** widen to piecewise-continuous controls in a new module; existing
   continuous-control theorems kept.
4. **Cadence:** item by item without asking inside a tier; **ask after tier A**, and before starting
   B4 (the longest item).


### Status

Tier A done 2026-12-24 (179 theorems; library total 5,679), one commit per item on stacked
branches: A3 (Hurwitz stability, Solow), A6 (Hirsch, DevelopmentTraps), A1–A2 (Peano, Kamke,
DifferentialEquations), A4–A5 (Armington stability for every J, Prop 19.3 existence iff solvency,
TradeAndGrowth), A7 (TVC necessity with the costate a value supergradient, OptimalControl), A8
(Props 23.10–23.11 refuted in Lean, Prop 22.23 linked to §22.6, Thm C.5 attainment, step-by-step
existence by Kakutani). Left open from tier A: the Euler costate as a value supergradient (an
envelope theorem), Kamke on an open `X × D`, κ = 0 in Ch 14 (these three closed below), and
Prop 23.8 (no game object).

Tier B done 2026-12-24 (230 theorems; library total 5,909): B1 differentiable dependence on initial
conditions (DifferentialEquations); B2 the stable manifold theorem for hyperbolic `C¹` flows,
Theorem 7.19, by Lyapunov–Perron (OptimalControl); B3 the Chapter 18 local saddle path of the
non-autonomous diffusion system and the Chapter 20 nonlinear saddle-path stability and local
existence of constant-growth paths; B4 the maximum principle with the abnormal multiplier,
Theorems 7.2, 7.3 and 7.6, by a Fritz John argument and continuous needles; B5 a fixed-endpoint
maximum principle and Halkin's corrected Theorem 7.9 in full, and household necessity for the
Kongsamut–Rebelo–Xie model (the maximum principle along every constant growth path). Its open
items, other than tier C, were closed afterwards, as follows.

Open items closed 2026-12-24 (498 theorems; library total 6,407):

- **Ch 7:** the converse half of the stable manifold theorem; the maximum principle for piecewise
  continuous controls and for vector states with fixed endpoints; the costate as the derivative of
  the value function, with transversality for the actual costate and (7.67).
- **App B:** Kamke's theorem on an open `X × D`; Theorems B.9 and B.11 on a proper subset `X`.
- **Ch 14:** κ = 0. Existence of the step-by-step steady state fails in general and holds under a
  further condition on the R&D cost.
- **Ch 18:** the saddle path from every initial state with `a(0) > 0`.
- **Ch 20:** transversality and uniqueness for Kongsamut–Rebelo–Xie equilibria, and existence in two
  cases when (20.21) fails; Proposition 20.11 with a full equilibrium (existence near the constant
  growth path, global uniqueness).

Still open: tier C; Prop 23.8; Proposition 20.11 from initial states far from the constant growth
path; Kongsamut–Rebelo–Xie existence outside the two cases; κ = 0 for R&D costs between the two
conditions, and the book's bounded innovation rate; the vector maximum condition for a control that
is optimal among continuous competitors only; household optimality along the Chapter 18 path.
