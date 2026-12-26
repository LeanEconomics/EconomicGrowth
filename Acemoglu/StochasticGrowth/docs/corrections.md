# Corrections and departures: Acemoglu Chapter 17

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 17, "Stochastic Growth Models", MS pp. 645–695. Pages are the
manuscript's printed pages ("MS p."). Lean names are relative to `Acemoglu.StochasticGrowth`; names
from other projects are qualified (SLP = DynamicProgramming `RecursiveMethods/*`, Miao =
`EconomicDynamics/*`, AKMM = `AKMM/*`). Every book item is located in the [source
map](source-map.md).

## Corrections

1. **Proposition 17.2, MS p. 648: proof gap for monotonicity in `z` (not shown false).** The proof's
   "the argument for `z` is similar" is invalid for a persistent chain: a higher `z` also moves the
   conditional distribution of `z′`, and concavity of `V` does not compare `E[V′(k′, z′) | z]`
   across different `z`. (SLP's Ex 10.1f has the same gap.) Proved: with i.i.d. `z`,
   `proposition_17_2_iid` (weak) and `proposition_17_2_iid_strict`; in `k`, weakly for any chain
   (`proposition_17_2_mono_k`), and strictly under the proof's own hypotheses, an interior policy
   and a differentiable continuation value (`proposition_17_2_strict_k`). Illustration, **not** a
   refutation: `proposition_17_2_crossing_example`, with two absorbing states, log utility, `δ = 1`,
   `f(k, z₁) = k^{1/2}`, `f(k, z₂) = k^{1/4}`. There the policy falls in `z` at `k = 1/4`, although
   `f(·, z₂) > f(·, z₁)` on the invariant state space `(0, 1)`. These technologies cross at `k = 1`,
   so the printed hypothesis ("for all `k ∈ ℝ₊`") fails. With log utility and `δ = 1`, the only
   closed forms are power technologies, and globally ordered powers share an exponent. With a shared
   exponent the policy `sA(z)k^α` is increasing in `z`. So no log closed-form counterexample with
   globally ordered technologies exists, and a non-log one (e.g. CRRA with persistent shocks) would
   need a numerical solution, which was not attempted. The printed `z`-claim for persistent chains
   is left open. ("False as printed" is not established.)
2. **Proposition 17.4, MS p. 660 — missing strict concavity.** Printed: `u` jointly concave. True
   (proved) with `u` strictly jointly concave (and `F` strictly concave in `K`, strictly increasing
   in `L`, used for continuity of the reduced return): `proposition_17_4`, `rbc_Hyp`. No Lean
   counterexample (would need to solve a linear-utility RBC model; not cheap).
3. **Propositions 17.1, 17.4 — bounded returns.** Theorems 16.1–16.7 need a bounded continuous
   return on a compact graph; Assumption 3 allows `u(0) = −∞` (log). Lean: proved with `u`
   continuous (finite) on `[0, ∞)` (`brockMirman_Hyp.u_cont`, `rbc_Hyp.u_cont`); the log examples
   are verified directly (`example_17_1`, `example_17_2`, `exercise_17_19`), and
   `example_17_1_unbounded` shows the log return is unbounded on the graph. (Prop 17.5: see
   Correction 22.)
4. **Exercise 17.5(2), MS p. 692 — false for a general chain.** Printed: `V = B₂ + B₃ ln k + B₄ ln
   z`. True when `E[ln z′ | z] = μ + ρ ln z` (`βρ ≠ 1`): `exercise_17_5_2`, with `B₃ = α/(1 − αβ)`,
   `B₄ = 1/((1 − αβ)(1 − βρ))`, `B₂ = (C + βB₄μ)/(1 − β)`; in general `V = A(z) + B₃ ln k` with `A`
   the solution of a linear system (`example_17_1`). Counterexample `exercise_17_5_2_printed_false`:
   three states `z_j = e^j`, monotone chain `z₁→z₁, z₂→z₃, z₃→z₃`; no `B₂, B₃, B₄` solve (17.4) (for
   any `α`, `β > 0`). For two-state chains every function of `z` is affine in `ln z`, so the printed
   claim holds there; a counterexample needs `N ≥ 3`. Also misprint "B₂, B₃ and B₃".
5. **Proof of Proposition 17.1, MS p. 648.** "(0, k̄)" as the compact set should be `[0, k̄]`. Lean:
   `brockMirman_SX` is `[0, k̄]`.
6. **Exercise 17.8, MS p. 692.** "No closed-form expression exists" has no precise class. Lean
   proves the restricted claim for the class of Example 17.1, `π = B₀ + B₁k^α`, at `α = β = δ =
   1/2`: `exercise_17_8`.
7. **Proposition 17.1, "differentiable in `k > 0`", MS p. 648.** Needs an interior solution
   (positive consumption); the book gets it from the Inada conditions. Lean:
   `proposition_17_1_deriv` assumes `c > 0` at `k₀` (only `c > 0` is needed, not `k′ > 0`);
   interiority from the Inada conditions is not formalised. Same for `proposition_17_4_deriv`.
8. **(remark) Proposition 17.1's hypothesis "f(k, z_j) > f(k, z_{j′}) for all `k ∈ ℝ₊`"** excludes
   essential capital (`f(0, z) = 0`, e.g. the book's Cobb–Douglas examples); with `f(0, z) = 0` for
   all `z`, `V(0, z) = u(0)/(1 − β)` for every `z`, so "strictly increasing in `z`" can only hold at
   `k > 0`. Lean keeps the printed hypothesis (`f_strictMono_z` at every `k ≥ 0`); no Lean statement
   of the remark.
9. **Proof of Proposition 17.2, MS p. 648.** "`k ∈ (0, k̄)`, thus we are in the interior of the
   domain" does not give an interior `k′`; the FOC needs `0 < π < f + (1 − δ)k` (hypotheses of
   `proposition_17_2_strict_k`). The `z` part of the proof is invalid (correction 1).
10. **Exercise 17.7(2), MS p. 692.** "Converges to the certainty behaviour" is read as: the
    probability that the shock never switches before `T` (on which event capital follows the
    certainty path) is `qᵀ → 1` (`exercise_17_7_2`).
11. **Exercise 17.2, MS p. 691.** Timing ill-posed (see source map); not formalised.
12. **Example 17.1 / Exercise 17.5(1), MS p. 650.** "(17.9) cannot be satisfied for `B₀ ≠ 0`" is
    proved in the form: a guess with `B₀ ≠ 0` is not feasible (`0 < π < zk^α` fails for small `k`),
    so it is not a policy along which (17.9) is an Euler equation (`exercise_17_5_1`).
13. **(17.10), MS p. 652 — value of initial capital.** Printed: wealth
   `k(0)` ("capital ... has a price of 1"). True: the firm buys capital after `z(0)` at `R₀[z⁰] =
   p₀[z⁰](f′(k(0), z(0)) + 1 − δ)` by (17.13), so the household's wealth is `R₀[z⁰]k(0)` (otherwise
   the firm earns `(f′ − δ)k(0) ≠ 0` at date 0). With the printed wealth the optimal plan is not
   affordable at its (unique, given `p₀[z⁰] = 1`) supporting prices whenever `f′(k(0), z(0)) > δ`.
   Lean: corrected `equation_17_10` used with `R₀[] * k₀` in `stochEqm_IsCE`; counterexample
   `equation_17_10_printed_false` (deterministic tree, log, `k^{1/2}`, `δ = 1`, `k(0) = 1/16`, `R₀ =
   2`), general `stochEqm_printed_budget_fails`.
14. **Firm value, MS p. 654 — confirmed, harmless.** The `βᵗ` is spurious (date-0 prices
   already discount); since it multiplies each history's whole profit the FOCs (17.13) are
   unchanged. Lean: `stochEqm_firm_value_printed`.
15. **Sequential budget, MS p. 657 — confirmed misprint.** `a[(zᵗ⁻¹, z(t))]` inside the sum
   should be `a[(zᵗ, z(t+1))]`. Lean: `stochEqm_seqBudget` (no counterexample: misprint).
16. **(17.18) derivation, MS p. 656 — confirmed, harmless.** `q[zᵗ⁺¹|z⁰] =
   q[zᵗ⁺¹|zᵗ]q[zᵗ|z⁰]` is the definition of conditional probability on the tree (AKMM's `pr(j ::
   h)/pr h`), not the law of iterated expectations. Lean: `equation_17_18`.
17. **CE definition, MS p. 656.** "households maximize utility (i.e., satisfy (17.12))": the
   FOCs do not characterise maximisation on the infinite horizon; the budget must be exhausted,
   which (by `stochEqm_exhaust_iff_tvc`) is the transversality condition. Our `stochEqm_IsCE`
   includes exhaustion; household maximisation is proved from it (`proposition_17_3_household`). No
   Lean counterexample to the FOC-only definition (an Euler path violating the TVC exists for
   log/Cobb–Douglas, saving-rate recursion `σ' = 1 − αβ(1 − σ)/σ` from `σ₀ ∈ [α, 1)`, but it was not
   formalised).
18. **(17.16), MS p. 655 — departure.** Written with `≤`; imposed with equality (nonsatiation and
   positive prices).
19. **Bewley borrowing limit, MS p. 664 — confirmed.** Printed `a ≥ −z_min/(R − 1)`.
   True: `a ≥ −wz_min/(R − 1)`, and only for `R > 1`; for `R ≤ 1` there is no endogenous limit (any
   debt is sustainable with `c = wz`), while Proposition 17.7 permits `R ≤ 1` (`βR < 1`), so an ad
   hoc limit is needed. Lean: `bewley_b`, `bewley_natural_limit_sustainable`,
   `bewley_natural_limit_necessary`; counterexample `bewley_borrowing_limit_printed_false` (`R = 2`,
   `w = 1/2`, `z_min = 1`, `a(0) = −3/4`); `bewley_no_natural_limit`,
   `bewley_borrowing_limit_R_lt_one`.
20. **Proposition 17.6, MS p. 665 — strictness false at a binding constraint.** Printed: `π`
   strictly increasing in `a` and `z`. True: nondecreasing, strictly increasing where `π > −b`
   (`proposition_17_6`). Whenever `βR < 1` (so in every stationary equilibrium, by Prop 17.7) and
   the limit has `x_min = y_min − (R − 1)b > 0` (an ad hoc limit tighter than the natural one, which
   is forced when `R ≤ 1`), Miao's Lemma 8.3.2 gives a nondegenerate interval of cash on hand where
   the constraint binds, so `π(−b, z_min) = π(a₂, z_min) = −b` for some `a₂ > −b` (and similarly in
   `z`). Lean: `proposition_17_6_strict_fails`, `proposition_17_6_strict_fails_z`,
   `proposition_17_6_printed_fails_in_eqm`. This is a conditional refutation (for any household
   solution with `βR < 1`), not an explicit instance: no explicit solution with `βR < 1` is
   available. At the natural limit itself (`x_min = 0`, excluded by Miao's `SIModel`) the claim is
   not settled here.
21. **Proposition 17.7, MS p. 666 (missing hypothesis).** Printed: in any
   stationary equilibrium `f′(k*) < β⁻¹ − (1 − δ)`, `k* > k**`, for any `G` on `[z_min, z_max]`.
   False for degenerate `G`: `proposition_17_7_printed_false` (`G = δ₁`, `w = 1/2`, `f = 2√k`, `δ =
   1`, `β = 1/2`, natural limit `b = 1/4`, `k* = k** = 1/4`, `βR = 1`, explicit household solution
   `bewley_exSolution`). True with `G` nondegenerate and `w ≠ 0`: `proposition_17_7`. The printed
   proof (sketch) uses Exercise 16.10 in the corrected direction `βR ≥ 1` (Ch 16 correction 26) and
   needs `u″` increasing for "expected consumption increasing" plus a divergence argument; it is
   replaced by Miao's stationary-martingale argument (`proposition_17_2_3_lt`), which needs neither.
22. **Proposition 17.5, MS p. 665.** "Uniquely defined" and existence are not provable with Ch 16's
    tools (unbounded state, possibly unbounded `u`); the domain "differentiable in `a ∈ (−b, Ra +
    wz)`" mixes the state and the choice set — we prove differentiability in `a` on `[−b, ∞)`
    (two-sided at `a = −b` under Miao's standing assumption). Lean: `proposition_17_5` (conditional
    on a solution).
23. **Stationary equilibrium, MS p. 665 — confirmed.** `k(t+1) = ∫aʰ(t)dh` should read `aʰ(t+1)`;
    `bewley_IsStationaryEqm` uses the mean of next period's assets `â(x) − b` under the stationary
    distribution.
24. **OLG Euler equation, MS p. 668 — confirmed.** Printed `c₂/c₁ = βR(k, z)`; true `c₂(t+1)/c₁(t) =
    βR(k(t+1), z(t+1))` ex post. Lean: `stochOLG_euler`; counterexample
    `stochOLG_euler_printed_false` (`α = 1/2`, `β = 1`, `n = 0`, `k = z = 1`: ratio `1` vs `1/2`).
25. **Prop 17.8, MS p. 679 (saving rule).** Printed: `s*(t) = β(1−α)K(t)/(1+β)`. True:
   `s*(t) = β w(t)/(1+β) = β(1−α)K(t)^α/(1+β) = Γ K(t)^α` (from (17.45) and (17.38)). Lean:
   `proposition_17_8_saving`; counterexample `proposition_17_8_saving_printed_false` (`α = 1/2`, `β
   = 1`, `K = 4`).
26. **MS p. 678 (misprint, dating).** Printed `R_G(t) = α(qX(t)+QI(t))^{α−1}`; it is the return paid
   at `t+1`, `R_G(t+1)`, as in (17.46). Lean: notational only; the returns enter the portfolio
   problem as given constants (`azModel_portfolioValue`).
27. **MS p. 676 (misprint).** Printed "`I(j,t) ≥ M(t)` is necessary for a sector to be open"; it is
   `M(j)`. Lean: `azModel_IsFreeEntryOpenSet`, `azPlanner_Feasible` use `M(j)`.
28. **MS p. 678 / Ex 17.25 (strengthening, not an error).** `Q ≥ (2−γ)q` is stated as sufficient
   for uniqueness; it is also necessary for uniqueness at every savings level: if `Q < (2−γ)q`, at
   `s = D` both `n = 1` and `n = Q/q − 1 + γ < 1` are static equilibria. Lean: `azModel_unique_iff`,
   `azModel_multiple_eqm_at_D`.
29. **(17.54), MS p. 682 (sharpening).** `n*[K^QSSG] = 1` iff `D ≤ Γ^{1/(1−α)}Q^{α/(1−α)}`
   (`equation_17_54`); the strict (17.54) is what Prop 17.10's argument uses (`K̄ < K^SS`,
   `azDynamics_Kbar_lt_KQSSG`).
30. **Prop 17.10, MS p. 683 (hypotheses made explicit).** The proof uses `γ > 0` (every period
   the states `j ≤ γ`, of probability `γ`, are good whatever `K`) and `Q ≥ (2−γ)q` (so that `n*[K]`
   is the (17.50) map). The case `γ = 0` is not covered. The probability model (states i.i.d.
   uniform on `[0,1]`) is implicit in the text.
31. **Prop 17.11, MS p. 684 (form).** Stated with `∂V_n/∂K`; `K ↦ V_{n*[K]}` has a kink at `K̄`
   (where `n*` reaches 1), so the Lean statements are monotonicity on `(0, K̃]` / `[K̃, ∞)` and `(0,
   ∞)`, with `K̃` explicit, plus the derivative in `n`.
32. **Ex 17.22, MS p. 694 (hint not borne out in the natural limit).** In the extreme-risk-aversion
   (min-utility) limit, equilibrium requires `c₁ = c₂ = αK'^α`, households hold only the safe asset
   when `n < 1`, and then `w = K'/q + αK'^α` versus `w = K'/Q + αK'^α` under full diversification:
   limited diversification gives strictly *less* capital (`exercise_17_22_leontief_limit`). The
   counterexample asked for therefore cannot come from this limit; we did not construct one (see
   below). Not a false statement (the exercise only asks "could"), but the hint's route fails in its
   most natural reading.

## Not formalised and limitations

- General ergodicity claims of pp. 649–650 (invariant distribution, ergodic averages) for the
  general model; in the log example only the coupling, the ergodic interval and attraction are
  proved, not existence/uniqueness of the invariant measure or its moments.
- Exercise 17.2 (ill-posed timing).
- Counterexample to Proposition 17.4 without strict concavity (expensive).
- Interiority of the policy from the Inada conditions (used as a hypothesis in the strict and
  differentiability statements of Props 17.1, 17.2, 17.4).
- Necessity of the KPR form in Exercise 17.18; unrestricted Exercise 17.8.
- Exercise 17.4(2) is pathwise (two separated shock values recurring infinitely often), not an
  almost-sure statement about the chain.
- Necessity of the transversality condition at a stochastic optimum (so Prop 17.3's "optimal ⇒
  competitive" direction assumes the TVC; necessity of the Euler equation is AKMM `eq_7_13`). A
  general Second Welfare Theorem on ℓ∞ (Ex 17.10) is not attempted; Prop 17.3 is proved by verifying
  the equilibrium conditions at the supporting prices and by Euler + TVC sufficiency.
- Ex 17.9(1) planner-side necessity with state-dependent utility (AKMM's `eq_7_13` is for a single
  `u`); the modified Euler equation is proved for equilibrium allocations.
- Ex 17.11 (explain), Ex 17.15 (Thms 16.1–16.7 need compact `X`, bounded `U`), the household value
  function of (17.19).
- Prop 17.5: existence and uniqueness of the value function (taken as a Miao `Solution`).
- **Non-vacuity of Prop 17.7 with income risk**: `bewley_IsStationaryEqm` has an explicit instance
  only with degenerate `G` (`proposition_17_7_printed_false`); no instance with nondegenerate `G`
  (existence of a stationary equilibrium of the Bewley economy, assumed by the text, is beyond the
  chapter; no closed-form household solution exists). The hypotheses of
  `proposition_17_5`/`proposition_17_6` have the instance `bewley_exSolution`. The hypotheses of
  `proposition_17_6_strict_fails*` (`βR < 1`) have no explicit instance for the same reason.
- Invariant distributions in §17.4 and §17.5 (existence, uniqueness, convergence).
* **Prop 17.12**: existence and uniqueness of the planner's optimum over functions `I(j)`, the claim
  `X^S < X*`, and the existence of the threshold sector `j*` at the optimum are not formalised. What
  is proved: the equilibrium is feasible and strictly improvable when `s < D` (explicit
  cross-subsidising perturbation), so every optimum has `n^S > n*`; for given `(n, X)` the
  water-filling portfolio `max{M(j), λ}` (17.57) is optimal among portfolios meeting the minimum
  sizes; for `s ≥ D` the allocation `n = 1`, `I ≡ s` is optimal and coincides with equilibrium.
* **Prop 17.13**: the intermediation/coalition game is not defined in the book; only the defined
  part (a coalition security dominating equilibrium) is formalised.
* **Ex 17.22(ii)**: no counterexample constructed. Numerical searches (CRRA `θ ∈ {0.5, 2, 5, 10, 20,
  30}` in partial and general equilibrium, Stone–Geary log) found no case where limited
  diversification raises expected growth; the min-utility limit provably lowers it.
* **Ex 17.27(2)**: only "does not converge to a point (a.s.)" under strict failure of (17.54);
  convergence in distribution (invariant measure) and the boundary case `D = Γ^{1/(1−α)}Q^{α/(1−α)}`
  are not formalised.
* **Ex 17.30(3)–(7)**: see the source map.
* Narrative claims not formalised: "the economy spends a long time in region II", takeoff
  discussion, financial/economic development jointly determined, why the First Welfare Theorem fails
  (p. 687).

### The Bewley equilibrium with income risk and LeanEconomics' Aiyagari results

LeanEconomics (Aiyagari existence, uniqueness and log-utility witnesses) was checked as a source of
an instance. Its model does not bridge to `bewley_IsStationaryEqm`, for structural reasons:

1. **Compact asset space.** `IncomeFluctuation Z assetFloor assetCap` imposes an asset cap; states
   are `Icc assetFloor assetCap × Z`, and the value function is the bounded-DP fixed point on that
   compact set. Miao's `SIModel.Solution` (used by `proposition_17_7`, via `proposition_17_2_3_lt`)
   needs `V` on all of `[x_min, ∞)` with `bellman_le` over every saving `s ∈ [0, x]` — no cap. A
   capped value function is not a solution of the uncapped Bellman equation (it differs where the
   cap binds), and no LeanEconomics theorem says the capped and uncapped problems agree.
2. **Differentiability/envelope.** `SIModel.Solution` requires `HasDerivAt V (dV x)` on `[x_min,
   ∞)`, `dV` continuous and the envelope `dV x = u′(x − sav x)`; LeanEconomics' `valueFunction`
   comes with no such derivative data for its models (and `IncomeFluctuationEnvelope` is not a
   global `C¹` statement).
3. **Utility class.** The witnesses use log utility (`crraUtility 1`, `dom = Ioi 0`); `SIModel`
   requires `u` real-valued and continuous on `[0, ∞)` (Miao's departure (1) excludes log).
4. **The existence theorem is itself conditional.** `aiyagari1994_log_exists_equilibrium_of_floor`
   and `exists_aiyagari_equilibrium` assume a supply floor / a stationary distribution at every rate
   (`hfloor`, `hS`); and the equilibrium rate is confined by hypothesis to `[rlo, rhi]` with `rhi <
   1/24` (the time-preference rate), so `βR < 1` there is an assumption, not the content of Prop
   17.7. Transferring that rate to a Miao model would still require a Miao solution (point 1–2).
5. **Timing/limit.** LeanEconomics' `resources`/`assetFloor` uses `a′ ≤ (1+r)a + y − c` on a
   grid-free compact interval with a declared `minConsumption`; Miao's cash-on-hand `x = Ra + y + b`
   with `x_min > 0` matches it algebraically, so timing is not the obstruction — points 1–3 are.

Conclusion: the gap stays. `proposition_17_7` (nondegenerate `G`) and
`proposition_17_6_strict_fails`, `_z`, `_printed_fails_in_eqm` (`βR < 1`) have no instance. Closing
it would need either an explicit Miao `Solution` with income risk and `βR < 1` (no closed form), or
a LeanEconomics theorem identifying the capped problem's solution with an uncapped `C¹` solution
when the cap is slack, plus a non-log CRRA witness.
