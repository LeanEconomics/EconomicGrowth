# Economic Growth in Lean

Checked growth theory: Solow–Swan dynamics, two modern proofs of Uzawa
representation results, and positive-discount Cass optimal growth with a
Koopmans boundary investigation. Each folder is an independent Lean/Mathlib
project with a precise statement, sources, examples, and reproducible proof checks.

| Project | Checked results | Start here |
| --- | --- | --- |
| [SolowSwan](SolowSwan/README.md) | 285 theorems: general neoclassical existence, uniqueness, stability, convergence, comparative statics, Golden Rule saving, Cobb–Douglas closed forms, and absolute convergence of identical economies with its exact rate, in both continuous and discrete time | [Acemoglu statement and proof](SolowSwan/docs/acemoglu-general-solow.md) |
| [Uzawa](Uzawa/README.md) | 63 main theorems plus 3 obstruction lemmas: the published Jones–Scrimgeour/Schlicht route and a repaired elasticity route | [Comparison of the source versions](Uzawa/docs/uzawa-versions-comparison.md) |
| [RamseyCassKoopmans](RamseyCassKoopmans/README.md) | 581 theorems: general Cass existence, uniqueness, monotone convergence, all-competitor asymptotic welfare comparison, explicit corner dynamics, a regular Koopmans Euler-path obstruction, the policy function and exact convergence rate, comparative statics and dynamics, the value function and envelope theorem, both welfare theorems, and a discrete-time library | [General Cass proof](RamseyCassKoopmans/docs/cass-general.md) and [Koopmans boundary analysis](RamseyCassKoopmans/docs/koopmans-boundary-obstruction.md) |

## Scope

Solow–Swan covers $k'=s f(k)-mk$ under explicit neoclassical assumptions, with
$s,m,k_0>0$, following Acemoglu's Chapter 2. It constructs the solution and proves
uniqueness among nonnegative classical future paths, strict monotone convergence,
and stability. It also proves all eight source comparative statics, Golden Rule
saving, a stationary connection to Cass, and adjustment to a saving increase.
The original Cobb–Douglas closed forms remain available. Uniqueness at zero
initial capital is not claimed. See the [source map](SolowSwan/docs/acemoglu-source-map.md)
for the exact correspondence with Acemoglu's results. A parallel discrete-time library,
`SolowSwan/DiscreteTime/`, redoes these results for $k(t+1)=(s f(k)+(1-\delta)k)/\gamma$
and formalizes Acemoglu's discrete-time Propositions 2.2–2.6; see its
[source map](SolowSwan/docs/discrete-time.md).

The published Uzawa route proves a labour-augmenting representation along an
exponential balanced-growth path with positive investment. The repaired elasticity
route has explicit global range and domain-wide share assumptions. Its stronger
conclusion must not be confused with the on-path theorem. The literal November
2004 statement and the complete original Uzawa (1961) paper are not claimed as
formalized; [the original-paper extension is documented](Uzawa/docs/uzawa-1961-source.md).

The Cass theorem constructs the optimum from every positive initial stock under
explicit Inada and twice-differentiable curvature assumptions, keeping the
nonnegative-investment corner. Its path class uses continuous controls. A
separate Lean theorem shows that the scalar assumptions extracted from Koopmans's
published appendix admit an economy with no regular convergent Euler path from
its capacity stock. The source's right-derivative convention and the exact
scope of this obstruction are documented. A repaired general Koopmans existence
theorem and Ramsey's undiscounted bliss criterion are not claimed as completed.

## Acemoglu, *Introduction to Modern Economic Growth*

A chapter-by-chapter formalization of Acemoglu's textbook, covering every chapter and appendix
with formal content (6,407 theorems), is in [`Acemoglu/`](PROPOSAL-Acemoglu.md): one independent Lake project per chapter
(`Acemoglu/<Project>`, library `Acemoglu<Project>`, namespace `Acemoglu.<Project>`),
built on the three projects above and on the other LeanEconomics repositories as
Lake dependencies. Each project's `docs/source-map.md` maps every numbered result
and exercise to its Lean statement, and `docs/corrections.md` records where the
printed text is corrected. The plan, the scope decisions and the survey of the
book are in [PROPOSAL-Acemoglu.md](PROPOSAL-Acemoglu.md).

| Chapter | Project | Checked results |
| --- | --- | --- |
| 1 | (none: no formal content) | — |
| A | [RealAnalysis](Acemoglu/RealAnalysis/README.md) | 250 theorems: metric and topological spaces, compactness, product topologies, hemicontinuity and Berge's theorem, Kakutani and Brouwer, one- and several-variable calculus, separating hyperplanes, the Slater saddle point and Kuhn–Tucker with nonnegative multipliers; 28 printed statements corrected |
| B | [DifferentialEquations](Acemoglu/DifferentialEquations/README.md) | 221 theorems: the integral theorems and a corrected Leibniz rule, linear differential equations and the state-transition matrix, local stability, Picard–Lindelöf on compact intervals, Peano's theorem, continuous dependence (Lipschitz and Kamke) and differentiable dependence of the flow, linear difference equations; Grobman–Hartman stated with proved instances; 13 printed statements corrected |
| C | [DynamicGames](Acemoglu/DynamicGames/README.md) | 171 theorems: dynamic games with a payoff-relevant state, SPE and MPE, the one-stage deviation principle, existence of Markov perfect equilibrium (Fink–Takahashi with Kakutani), punishment strategies with the worst SPE payoff attained (compactness), the folk theorem (refuted for three players; two-player and Nash-reversion versions proved), the repeated prisoners' dilemma and the common-pool game; 19 corrections and notes |
| 2 | [Solow](Acemoglu/Solow/README.md) | 277 theorems: the book's statements of the Solow results built on SolowSwan and Uzawa, Euler's theorem, the case `f(0) > 0`, stability for maps with spectral radius below one and for Hurwitz linear and linearised systems in `ℝⁿ`, CES and its limits, Uzawa's theorem with corrected Corollary 2.4, comparative dynamics, exponential local stability for Hurwitz linearisations (Phase 2); 22 printed statements corrected |
| 3–4 | [SolowData](Acemoglu/SolowData/README.md) | 192 theorems: growth accounting, the convergence equation, the algebra of growth-regression biases, the augmented Solow model with global stability for every positive solution, Mankiw–Romer–Weil forms, development accounting, Trefler's system, the Simon–Kremer model; 16 corrections and remarks |
| 5 | [Foundations](Acemoglu/Foundations/README.md) | 136 theorems: Debreu–Mantel–Sonnenschein, Gorman aggregation and the normative representative household, time consistency, random death and dynastic altruism, the representative firm, the First and Second Welfare Theorems with infinitely many commodities (Second in `ℓ∞`), sequential trading; 17 corrections, including false First Welfare Theorems 5.5–5.6 |
| 6 | [DynamicProgramming](Acemoglu/DynamicProgramming/README.md) | 171 theorems: the dynamic programming theorems in the book's form from Stokey–Lucas–Prescott (Theorem 6.6 with a continuously differentiable value function), optimal growth on the discrete Ramsey–Cass library, the finite-horizon turnpike, competitive equilibrium; 24 corrections |
| 7 | [OptimalControl](Acemoglu/OptimalControl/README.md) | 619 theorems: free-endpoint necessary conditions, Euler–Lagrange, Mangasarian and Arrow sufficiency for finite and infinite horizons, the continuous-time principle of optimality and HJB identity, the linear saddle-path theorem in `ℝⁿ`, q-theory, transversality necessity, with the costate proved to be the derivative of the value function; the stable manifold theorem for flows with its converse, the maximum principle with the abnormal multiplier (including Halkin's infinite-horizon theorem) for vector states and piecewise-continuous controls; existence stated with instances (deferred); 37 corrections |
| 8 | [NeoclassicalGrowth](Acemoglu/NeoclassicalGrowth/README.md) | 167 theorems: the household with bonds and the no-Ponzi condition, competitive equilibrium = optimum without irreversible investment, the global saddle path with disinvestment for every initial capital stock, steady-state comparative statics, detrending and balanced growth, taxes; 12 corrections |
| 9 | [OverlappingGenerations](Acemoglu/OverlappingGenerations/README.md) | 311 theorems: Shell's example, the Diamond model with global convergence for every `θ > 0`, dynamic inefficiency, funded and unfunded social security with an explicit Pareto-improving transition, impure altruism, discrete and continuous-time (Blanchard–Yaari) perpetual youth with cohort aggregation and a convergent saddle path; 20 corrections |
| 10 | [HumanCapital](Acemoglu/HumanCapital/README.md) | 136 theorems: the separation theorem, optimal schooling, Ben-Porath, physical and human capital reduced to one sector with Chapter 8's global saddle path, capital–skill complementarity, human capital externalities, Nelson–Phelps; 14 corrections |
| 11 | [EndogenousGrowth](Acemoglu/EndogenousGrowth/README.md) | 140 theorems: the AK model with uniqueness among all equilibria, AK with human capital, investment-specific technical change, Romer externalities and the scale effect with the planner comparison and efficiency-restoring subsidies, the Uzawa–Lucas balanced growth path; 12 corrections |
| 12 | [TechnologicalChange](Acemoglu/TechnologicalChange/README.md) | 109 theorems: incentives to innovate under competition and monopoly, drastic innovations, the replacement effect and business stealing, Dixit–Stiglitz with finitely many and a continuum of varieties, limit pricing, R&D uncertainty, the Salop circular city; 15 corrections |
| 13 | [ExpandingVariety](Acemoglu/ExpandingVariety/README.md) | 170 theorems: the lab-equipment model with uniqueness among all equilibria, the planner and policies, knowledge spillovers, semi-endogenous growth, expanding product varieties (corrected for general `ε`); 13 corrections |
| 14 | [Schumpeterian](Acemoglu/Schumpeterian/README.md) | 344 theorems: the quality-ladder model with no transitional dynamics, the planner (equilibrium growth always too low under drastic innovation), Aghion–Howitt and endogenous cycles, incumbents and entrants, the firm-size distribution (exact Pareto refuted), step-by-step innovation with the stationary technology-gap distribution and existence of its steady-state equilibrium (Kakutani; with κ = 0 under a further cost condition, and a counterexample without it); 23 corrections |
| 15 | [DirectedTechnicalChange](Acemoglu/DirectedTechnicalChange/README.md) | 228 theorems: factor-augmenting and biased technical change, the baseline directed-technology model with weak and strong bias and the planner, knowledge spillovers with stability iff `σ < 1/δ`, no scale effects, purely labour-augmenting change linked to Uzawa, Jones's Pareto argument with the Fréchet limit; 21 corrections |
| 16 | [StochasticDynamicProgramming](Acemoglu/StochasticDynamicProgramming/README.md) | 239 theorems: dynamic programming on a finite Markov chain bridged to the measure-theoretic theory (Theorems 16.1–16.7, principle of optimality almost surely), stochastic Euler equations, general Markov processes with the Feller property, the permanent-income hypothesis, search for ideas, McCall search, the Lucas tree, optimal stopping; 25 corrections |
| 17 | [StochasticGrowth](Acemoglu/StochasticGrowth/README.md) | 328 theorems: the Brock–Mirman model with the log closed form for any Markov chain, competitive equilibrium on the event tree, the real-business-cycle model, the Bewley model (overaccumulation when `βR < 1`), OLG with uncertainty, and the Acemoglu–Zilibotti model of diversification with almost-sure convergence of capital; 32 corrections and notes |
| 18 | [TechnologyDiffusion](Acemoglu/TechnologyDiffusion/README.md) | 346 theorems: diffusion with exogenous growth (an asymptotically autonomous Solow equation, global convergence; the global saddle path of the non-autonomous Ramsey system), technology transfer and world growth with local saddle-path stability, inappropriate and appropriate technologies (Acemoglu–Zilibotti on a continuum of sectors), the Acemoglu–Antràs–Helpman contracting model and the asymptotic Shapley value; 13 corrections and notes |
| 19 | [TradeAndGrowth](Acemoglu/TradeAndGrowth/README.md) | 278 theorems: the integrated world as one Ramsey economy and international capital flows (transition path exists iff every country is solvent), the Heckscher–Ohlin world, the Acemoglu–Ventura AK Armington model, globally stable for any number of countries, the product cycle, trade with endogenous technical change, and learning by doing; 27 corrections and notes |
| 20 | [StructuralChange](Acemoglu/StructuralChange/README.md) | 572 theorems: the Kongsamut–Rebelo–Xie demand-side model (transversality and uniqueness of equilibrium), capital deepening and the Acemoglu–Guerrieri supply-side model with existence and uniqueness of its non-balanced growth path, and Matsuyama’s agricultural-productivity model in closed, open and expanding-variety versions; 22 corrections and notes |
| 21 | [DevelopmentTraps](Acemoglu/DevelopmentTraps/README.md) | 330 theorems: financial development, Malthus and the demographic transition (trap condition corrected), surplus labour, community enforcement, the dual-economy LP, distance to the frontier, the big push, Galor–Zeira, Bénabou, and the unified reduced form with local stability; 32 corrections and notes |
| 22 | [PoliticalEconomy](Acemoglu/PoliticalEconomy/README.md) | 407 theorems: distributional conflict and taxation, oligarchy versus democracy with SPE and MPE of the tax game, inefficient institutions and state capacity, Arrow’s theorem, the median voter, Downsian competition, probabilistic voting and lobbying, redistribution and growth with the median voter deciding, weak and strong states; 38 corrections and notes |
| 23 | [PoliticalInstitutions](Acemoglu/PoliticalInstitutions/README.md) | 265 theorems: political regimes and policy, oligarchy with entry barriers and sclerosis, oligarchy versus democracy and regime dynamics, de jure and de facto power with the persistence of institutions (a corner equilibrium refuting Props 23.10–23.11), captured democracy, democratisation; 27 corrections and notes |

## Build and verify

Install [elan](https://github.com/leanprover/elan) and Python 3.12+. All three
projects pin Lean and Mathlib `v4.34.0`, matching
[DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming).
Each Lake manifest pins the same transitive dependency revisions.
From the repository root:

```sh
cd SolowSwan
lake exe cache get
python scripts/verify.py
```

For Ramsey–Cass–Koopmans, run the same commands in `RamseyCassKoopmans/`.
Its checked-in TheoryDebugger diagnostics include 24 cases and 48 Lean
certificates. The normal proof audit needs neither CVC5 nor TheoryDebugger;
replaying the solver search is documented separately in that project's README.

For Uzawa, start from the repository root and run:

```sh
cd Uzawa
lake exe cache get
python scripts/verify.py
```

The verifier builds the complete project, freshly recompiles every contributed
proof without importing its compiled project module, and audits each named
theorem's transitive axioms. Only `propext`, `Classical.choice`, and `Quot.sound`
are allowed. Warnings, failed proofs, or placeholder axioms fail the check.
GitHub Actions runs all three projects independently on pushes and pull requests.
The generated `verification/verification.json` records source hashes and axiom
lists. Proof checking happens in Lean's kernel; the JSON is a record of a run.

## Development and provenance

These contributions were developed primarily with **OpenAI Codex**, under the
direction of [@mvazcar](https://github.com/mvazcar), who chooses the research
questions and reviews the economic interpretation. Development and review used
**Astra 6** with **Ultra** and **Extra High** reasoning settings. This follows
[LeanEconomics' transparent attribution practice](https://github.com/LeanEconomics/LeanEconomics#provenance).
LeanEconomics credits Claude for its own development; these new contributions
carry their separate Codex attribution. Lean checks the formal statements;
economic faithfulness still requires researcher review.

[TheoryDebugger](https://github.com/mvazcar/TheoryDebugger) helped diagnose
assumptions, algebraic steps, and boundary cases. Neither TheoryDebugger nor
its external solver is a runtime dependency or trusted proof oracle here.
The proof projects require Lean and Mathlib. Original import revisions and
file hashes are recorded in [IMPORT-PROVENANCE.json](IMPORT-PROVENANCE.json).

## Licensing

The pre-existing repository [LICENSE](LICENSE) is Apache 2.0 and is retained.
The contributed `SolowSwan/`, `Uzawa/`, and `RamseyCassKoopmans/` projects are additionally available
under **The Unlicense**, as stated in each project's license files. The original
README, import manifest, ignore rules, and verification workflow added with
these contributions are also dedicated under [The Unlicense](UNLICENSE).
This dedication does not relicense pre-existing or third-party material.

Lean, Mathlib, transitive dependencies, and cited research papers retain their
own terms. See [SolowSwan notices](SolowSwan/THIRD_PARTY_NOTICES.md) and
[Uzawa notices](Uzawa/THIRD_PARTY_NOTICES.md), and
[RamseyCassKoopmans notices](RamseyCassKoopmans/THIRD_PARTY_NOTICES.md). Papers and dependency binaries
are not bundled. No payment or permission request is needed to reuse our
original contributions under The Unlicense.
