# Corrections and departures: Acemoglu Chapter 13

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 13, "Expanding Variety Models", MS pp. 473–503 ("MS p." = the
manuscript's printed page). Lean names are relative to `Acemoglu.ExpandingVariety`. Every book item
is located in the [source map](source-map.md).

## Corrections

1. **Exercise 13.1 (1)–(4), MS p. 498 (false as printed).**
   * Printed: step (1) discounts the second integral by `exp(−∫_{t+Δt}^s r)` with no factor
     `exp(−∫_t^{t+Δt} r)`. Steps (2)–(4) use `exp(r(t)Δt)V(t+Δt)`.
   * True: `V(t) = ∫_t^{t+Δ}e^{−∫_t^s r}π + e^{−∫_t^{t+Δ}r}V(t+Δ)`, and the limit uses
     `e^{−r(t)Δ}`. With `+` the limit gives `π + rV + V̇ = 0`.
   * Lean, corrected: `exercise_13_1_step1`, `exercise_13_1_step4`, `equation_13_8`.
   * Lean, counterexamples (`r ≡ π ≡ V ≡ 1`, which satisfy (13.7) by
     `labEquip_const_instance`): `exercise_13_1_step1_printed_false`,
     `exercise_13_1_step3_printed_false`.
   *
2. **Proposition 13.3, MS p. 483 (missing hypothesis).**
   * Printed: under (13.21), from any `N(0)` the optimum grows at `g^S`.
   * True: the planner also needs `ρ > (1−θ)a`, `a = η(1−β)^{−1/β}βL`. Under it the balanced path
     is catching-up optimal, is the unique Euler+TVC path, and `g^S > g*`. If `(1−θ)a > ρ`, every
     planner Euler path turns negative.
   * Lean, corrected: `proposition_13_3`, `exercise_13_11`, `exercise_13_10_general`.
   * Lean, counterexample: `proposition_13_3_printed_false` and `exercise_13_10`, at
     `β = θ = 1/2`, `η = L = 1`, `ρ = 2/5`. Here (13.21) holds and the equilibrium exists, but
     `a = 2` and `(1−θ)a = 1 > 2/5`.
   *
   * Also added: "always Pareto suboptimal" is made precise as `proposition_13_3_suboptimal`.
     Along any equilibrium the planner can keep the same `N` path and give strictly more
     consumption at every date, since `κ < a/η` (`varietyPlanner_kappa_lt`).
3. **Exercise 13.4, converse, MS p. 498 (imprecise).**
   * Printed: if `ηV(t₀) < 1` for some `t₀`, then there is no entry at any `t`.
   * Under (13.21) the hypothesis never holds in an equilibrium (`exercise_13_4`), so the converse
     is vacuous there.
   * When `ηβL < ρ`:
     * no equilibrium has entry at every date (`exercise_13_4_converse`);
     * the no-entry path is an equilibrium (`labEquip_no_entry_eqm`);
     * "no entry at any date in every equilibrium" is **not proved**, because mixed entry/no-entry
       paths are not excluded by our argument.
   * Method note: the book's "ηV(t₀) = 1 ⇒ ηV ≡ 1" uses the household side. Our proof uses
     `r = ρ` where entry stops, and `V ≥ 0`.
4. **Exercise 13.5 (2), MS p. 498 (imprecise).**
   * Printed: `g_C < g` violates the TVC.
   * On an exact balanced path (`N`, `C` exponential), the resource constraint
     `Ṅ = η(κN − C)` alone forces `g_C = g` (`exercise_13_5`).
   * A path with consumption growing more slowly than `N` has `N` growing at `ηκ ≥ r*`. That is
     what the TVC rules out, and it is the free constant killed in `labEquip_path_of_entry`.
5. **Exercise 13.12 (1) (note, not an error).**
   * The research subsidy that matches `g^S`, `s = 1 − (1−β)^{1/β}`, makes
     `r* = η(1−β)^{−1/β}βL > ηκ`. Then the TVC no longer selects a unique path: our uniqueness
     theorem needs `r* ≤ ηκ`.
   * We prove the growth-rate equivalence and that the balanced consumption level falls short of
     the planner's (`exercise_13_12_1`). We do not prove uniqueness of that equilibrium.
6. **Correct as printed.** The `ĝ` formula and the unit-profit claim (`varietyPolicy_profit_formula`, `varietyPolicy_unit_profit`, `varietyPolicy_ghat_lt`).

**Departures (modelling choices, not errors):**
* The resource constraint (13.3) is taken with equality.
* The allocation is symmetric across varieties, with the static solution substituted in.
* `r` is continuous, and `V` is (13.7) as the limit of `∫_t^T`.
* Household optimality is catching-up optimality (Ch 8 `HouseholdOptimal`), with `θ ≠ 1` for the
  CRRA form.
* The book's equilibrium is stated for `t ≥ 0`, with derivatives two-sided at `t ≥ 0` for `N`, `C`
  (as in AKMM).
* Ex 13.6 needs `δ ≤ 1 < δ(1+ηπ̄)`, `G < 1 + ηπ̄` and `π̄ ≤ κ` (the book states no conditions).
  In its structure, `V_t ≥ 0` is a field standing in for the present-value definition.
* Ex 13.14 is formalised at the balanced-path level only.
7. **§13.4, MS p. 494 — V is not constant; r*, L_R*, (13.50) and Proposition 13.6 are wrong
   for ε ≠ 2.** Printed: on the BGP profits and V are constant,
   `V = π/r*`, `r* = η(L−L_R*)/(ε−1)`, `L_R* = L/2 − (ε−1)ρ/(2η)`, `g* = (ηL/(ε−1) − ρ)/2`.
   True: under the numeraire (13.44) the symmetric price is `p = N^{1/(ε−1)}`, so
   `w = (ε−1)N^{1/(ε−1)}/ε` and `V = w/(ηN) ∝ N^{1/(ε−1)−1}`, growing at `(2−ε)g_N/(ε−1)`; the
   HJB equation gives `r = ηL/(ε−1) − ηL_R`, and with the Euler equation
   `L_R* = L/ε − (ε−1)ρ/(εη)`, `g* = (ηL/(ε−1) − ρ)/ε`, `r* = g* + ρ`. The printed values are
   correct exactly at ε = 2. Lean: `productVariety_V_constant_printed_false`,
   `productVariety_hjb_r`, `productVariety_r_star_printed_false`, `proposition_13_6_bgp_iff`,
   `proposition_13_6`, `proposition_13_6_printed_false`, `equation_13_50_printed_false`,
   `proposition_13_6_printed_eps_two`. Consequence for Ex 13.26(3): `g^S = ηL/(ε−1) − ρ` but `g^S = εg*`, not `2g*` (`exercise_13_26_3_gt`); `g^S = 2g*` holds only
   against the printed (13.50).
8. **Proposition 13.6 — missing hypothesis** `(ε−1)ρ < ηL`. Lean: `productVariety_LR_pos`,
   `proposition_13_6`.
9. **§13.3, MS p. 490 — free entry after (13.35) drops −n**. Printed
   `ηN^{φ−1}(1−β)L_E/r* = 1`; true `…/(r* − n) = 1`. Lean: `equation_13_35`,
   `equation_13_35_printed_false`. (The differentiation step and (13.36) are unaffected.)
10. **§13.3, MS p. 490 — r* off by n**. Printed
   `r* = θg_N* + ρ − n = (φ−(1−θ))n/(1−φ) + ρ > 0`; true `r* = θn/(1−φ) + ρ` (per-capita Euler
   (8.31) with discount ρ−n on per-capita utility). The printed `> 0` also fails (φ = 0,
   θ = 1/2, n = 1/10, ρ = 1/100). Lean: `semiEndog_r_star`, `semiEndog_r_star_printed_false`.
   Reading: C in (13.32) is per-capita consumption; with total consumption in (13.32) the
   preferences would not be the Ch 8 ones.
11. **Proposition 13.5 — missing hypothesis** `(1−θ)n/(1−φ) + n < ρ`. Lean: `proposition_13_5` (with it),
   `proposition_13_5_tvc_iff`, `proposition_13_5_hypothesis_needed` (TVC fails without it).
12. **Proposition 13.5 — "starting from any N(0)" (NEW).** On a BGP, free entry, the growth rate
   and labour clearing pin `N(t)^{1−φ} = ηL(t)/(g_N + (r*−n)/(1−β))`, so a BGP from date 0
   exists for exactly one `N(0)` given `L(0)`; from other `N(0)` the economy can at best
   converge (Ex 13.19(1)). Lean: `proposition_13_5_level_unique`,
   `proposition_13_5_initial_N_printed_false`. (Contrast §13.2, where any N(0) works.)
13. **Exercise 13.22 — "all results identical" needs a normalisation (NEW, minor).** With user
   cost `(r+δ)ψ` the monopoly quantity is `((1−β)/((r+δ)ψ))^{1/β}L`; it equals §13.1's `x = L`
   (rental price 1, profit βL) iff `(r*+δ)ψ = 1−β`. Lean: `exercise_13_22`.
14. **Cross-reference, MS p. 488**: "no transitional dynamics (see Exercise 13.17)" should be
   Exercise 13.16. Lean: docstring of `exercise_13_16`.

(13.31) as printed is correct: `(1−θ)r* < ρ` is equivalent to the TVC `(1−θ)g* < ρ`
(`equation_13_31`).

## Design of the §13.1 formalisation

* **One general equilibrium structure** `LabEquipEquilibrium η c_R π̄ κ ρ θ N0 N C Z r V`
  (LabEquipmentEquilibrium.lean). Parameters: R&D productivity `η`, entry cost `c_R` per unit of
  R&D, per-firm profit flow `π̄`, net output per variety `κ` (so the resource constraint is
  `C + Z = κN`).
  * The interest rate `r` is any continuous path.
  * `V` is the present value (13.7), an improper-integral limit.
  * Free entry is in complementary-slackness form (13.14).
  * The TVC is (13.17) in market-value form.
  * The book's model is `labEquipmentEquilibrium` (`c_R = 1`, `π̄ = βL`, `κ = β(2−β)L/(1−β)`).
  * The policy variants are the same structure with other `c_R, π̄, κ`: research subsidy, machine
    subsidy, profit tax, limit price, and the R&D cost `ζ` of Ex 13.8.
* **Uniqueness among all equilibria** (Prop 13.2) is proved directly, not inferred from
  necessary conditions:
  1. Where `ηV < c_R` there is no entry, so `C = κN` is locally constant and `r = ρ`
     (`labEquip_rate_no_entry`, using uniqueness of one-sided derivatives).
  2. Under `ρc_R < ηπ̄` a barrier argument (`image_le_of_deriv_right_lt_deriv_boundary`) and a
     linear lower bound make `V` negative, which contradicts `V ≥ 0` from (13.7)
     (`exercise_13_4`).
  3. So `ηV ≡ c_R` and `r ≡ ηπ̄/c_R`. Euler gives `C = C(0)e^{gt}`. The resource ODE has the
     general solution from AKMM `ak_footnote_24_general`. The TVC kills the `e^{ηκt}` term
     because `ηκ ≥ r*` (`labEquip_path_of_entry`).
* The planner reduces to AKMM's AK planner with `k = N/η`. Optimality comes from `ak_optimal`
  (Mangasarian–Arrow, catching-up) and uniqueness of the Euler+TVC path from
  `ak_footnote_24_unique`.
* Reused (imported, not copied):
  * AKMM `eq_13_23`, `eq_13_33`, `romerXMon`/`romerX`, `eq_13_A_16`, `eq_13_19`, `ak_optimal`,
    `ak_footnote_24_general`, `ak_footnote_24_unique`, `quality_value`, `romer_tvc_iff`,
    `istc_rpow_tangent`, `istc_exp_tendsto_zero_iff`, `istc_crra_concave`,
    `AKMM.ContinuousTime.crraUtility`;
  * Acemoglu Ch 8 `household_sufficiency`, `household_linear_ode`, `HouseholdOptimal`,
    `household_discount`.
  * Not used: Tirole DixitStiglitz. The continuum CES identity needed here is a one-line rpow
    identity, `equation_13_2_dixit_stiglitz`.

## Not formalised and limitations

* Ex 13.14 (3): the welfare comparison for expiring patents. It needs the full non-stationary
  two-machine-type equilibrium.
* Ex 13.15 (3)–(5): optimal `γ`. There is no closed form, and the parts are interpretive.
* Ex 13.12 (1): the desirability question.
* Ex 13.4 converse in full generality (correction 3).
* Interpretive parts of Ex 13.1 (5), 13.8 (4) and 13.10.
- Ex 13.19(1) (transitional dynamics of the semi-endogenous model, 2-D ODE) not formalised.
- Ex 13.19(2): only the planner's BGP growth rate (= n/(1−φ)); planner level/allocation not
  compared.
- Ex 13.17 and Ex 13.26(3) prove that the constant-allocation path is optimal from every N(0);
  uniqueness of the optimum (strict concavity) is not proved.
- Ex 13.23(1) "no transitional dynamics" only for θ = 1 (via Ex 13.26(2) with ε = 1/(1−β)).
- Ex 13.24: the consumer's optimum over a continuum is not proved to exist/maximise (Hölder);
  formalised are the FOC-ratio and budget steps and the verification of (13.43).
- Definitions requested in Ex 13.21(1), 13.22(1) and all "interpret/explain" parts not formalised.
- Household optimality is per capita with all L workers earning w; assets `VN/L`.
- `equation_13_25` and `equation_13_26` are stated for research employment `L_E`.
