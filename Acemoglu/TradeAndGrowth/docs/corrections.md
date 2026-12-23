# Corrections and departures: Acemoglu Chapter 19

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 19, "Trade and Growth", MS pp. 751–811. Pages are the
manuscript's printed pages ("MS p."). Lean names are relative to `Acemoglu.TradeAndGrowth`; names
from other projects are qualified. Every book item is located in the [source map](source-map.md).

## Corrections

1. **Prop 19.2, p. 755.** Printed `lim Ȧ_j(t) = 0` for the level of net foreign assets. In a steady
   state `a_j` is constant, so `Ȧ_j = (g + n)a_jA_je^{(g+n)t}` diverges whenever `a_j ≠ 0`, `g + n >
   0`. True: `lim ȧ_j = 0` (indeed `a_j` constant). Corrected `proposition_19_2`; counterexample
   `proposition_19_2_printed_false` (any primitives, two countries `±ε`) and the closed instance
   `proposition_19_2_printed_false_instance` (`k^{1/2}`, `θ = 2`, `ρ = g = 1`, `n = δ = 0`).
2. **Prop 19.2, p. 755 (missing hypothesis).** "There exists a unique steady state": given the
   initial wealth distribution the SS is unique, but it exists only if every country is solvent, `c*
   + (ρ + θg − g − n)(w₀_j − k*) > 0`. `proposition_19_2_exists` (with it),
   `proposition_19_2_needs_solvency` (without it no SS).
3. **Prop 19.4, p. 758 (missing hypothesis).** "No capital flows" holds only with zero initial
   net foreign assets; otherwise `b_j = (ρ + θg − g − n)a_j ≠ 0` (interest flows, `B_j` growing at
   `g + n`). `proposition_19_4` (with `w₀ = k*`), `proposition_19_4_needs_zero_assets`.
4. **Exercise 19.2, p. 801.** An unnumbered exercise on heterogeneous `ρ_j` is run into Exercise
   19.2; its "(1) Prove that 19.1 still holds" means Proposition 19.1. Lean names
   `exercise_19_2_heterogeneous_*`. Its part (2) is strengthened (no SS at all:
   `exercise_19_2_heterogeneous_2`).
5. **Unnumbered exercise in Ex 19.2, part (3), p. 801 (false as printed).** "The share of the
   world capital that is used in country `j'` will tend to 1": by Proposition 19.1 the capital used
   in `j` is `A_jk(t)L`, so the share is the constant `A_j'/ΣA_j < 1`. True: `j'`'s share of world
   consumption (and wealth) tends to 1 (its GNP exceeds its GDP). `exercise_19_2_heterogeneous_3`;
   counterexample `exercise_19_2_heterogeneous_3_printed_false`.
6. **Prop 19.6, p. 766.** "where `r(t) = p^K(t)`" contradicts (19.10) `r = p^K − δ`, which the
   displayed Euler equation uses. `proposition_19_6` (with `p^K − δ`);
   `proposition_19_6_printed_false` (with `δ ≠ 0` the Euler equation at `r = p^K` fails in every
   equilibrium).
7. **Prop 19.7, p. 767 (reading).** "Unique steady state": prices, intensities and world
   averages are unique, the cross-country distribution of capital is not (any `k₀ ≥ 0` with `Σk₀_j =
   x*ΣA_j` is a steady state); it is pinned by initial conditions. `proposition_19_7`,
   `proposition_19_7_exists`. (Same reading for the asset distribution in Prop 19.2.)
8. **Prop 19.8, p. 768 (proof gap).** "This immediately implies that ... each country also
   converges": the country budget `k̇_j = (p^K − δ − n)k_j + p^LA_j − c_j` is unstable (`p^K − δ − n
   → ρ − n > 0`); convergence of `k_j` needs the country's transversality condition. Proved:
   `proposition_19_8` via `capitalFlows_forced_limit`; limit `k_j → λ_jx* + (λ_j − A_j)p^L*/(ρ −
   n)`.
9. **Prop 19.9, p. 769.** For finite `J` with endogenous prices the claim is false:
   `proposition_19_9_printed_false` (growth at `(ρ − ρ')/θ` on `[0, T)` forces `p^K = ρ + δ`,
   constant world capital and rising world consumption, contradicting world accumulation). True in
   the small-country idealisation with exogenous prices: `proposition_19_9`.
10. **Exercise 19.4 (1), p. 802 (note).** In the book's sign convention `b_j` includes interest
    receipts, so in a steady state `b_j = (ρ + θg − g − n)a_j`, and the limit `b_j ≤ φk_j` can bind
    for a large *creditor*; the SS is unaffected iff `(ρ + θg − g − n)a_j ≤ φk*` for all `j` (always
    for debtors). `exercise_19_4_1`.
11. **Prop 19.3, p. 756 (missing hypothesis).** "There exists a unique equilibrium path" from
    any initial wealth distribution: existence needs every country solvent, `w₀_j + H > 0` with `H`
    the world's discounted wage integral (human wealth), since `c_j = λ_jc̄` with `λ_j = (w₀_j +
    H)/(k(0) + H) > 0`. The book omits it. Formalised only in its steady-state form
    (`proposition_19_2_needs_solvency`); the general existence theorem is deferred (below).
12. **Exercise 19.10 (2), p. 803 (note).** "derive the equivalent of Proposition 19.4" — in §19.3
    the relevant result is Proposition 19.7 (`exercise_19_10_2`: `p^K = ρ + δ + θg`).
13. **p. 780, consumption technology.** Printed `C = χ K^C^{(1−τ)(1−γ)} L^{(1−τ)γ}
    (∫x^{(ε−1)/ε})^{ετ/(ε−1)}`; the unit cost on p. 781, (19.41) and the labour share (1−γ)(1−τ) in
    (19.43) require `K^C^{(1−τ)γ} L^{(1−τ)(1−γ)}`. Corrected: `equation_19_41`; counterexample:
    `armington_consumption_technology_printed_false` (γ = 1/4, τ = 1/2: no normalising χ makes the
    printed cost formula the least cost).
14. **(19.46), p. 782.** Printed denominator `[γ+(1−γ)τ] ζ_j^{−1} r_j + (1−γ)(1−τ)ρ_j`; true:
    `[γ+(1−γ)τ] r_j^τ/ζ_j + (1−γ)(1−τ)ρ_j`. Corrected `equation_19_46`; counterexample
    `equation_19_46_printed_false` (γ = τ = 1/2, r = 4, ζ = ρ = K = 1: share 1/7 vs printed 1/13).
15. **Ex 19.13(2), p. 803 (precision).** "Imports/GDP = τ" holds only in the small-country limit;
    exactly it is τ(1 − μ_j r_j^{1−ε}) (gross intermediate purchases are exactly τ Y_j).
    `exercise_19_13_2`. No refutation theorem (idealisation stated in text).
16. **Ex 19.19(2), p. 803.** "Even when τ does not increase growth, it increases world welfare" is
    false under the text's normalisation (χ chosen so (19.32) holds for every τ, whence C_j =
    ρ_jζ_jK_j): in the symmetric two-country world μ_j = ζ_j = 1/4, ρ_j = 1, ε = 2, raising τ from
    1/4 to 1/2 lowers g* (4·2^{−τ} − 1) and, from the same SS capital stocks, every country's
    discounted log utility at every horizon. `exercise_19_19_2_printed_false`. The refutation uses
    the text's normalisation of `χ`; the claim may hold under another normalisation, which the text
    does not give.
17. **Ex 19.20, pp. 803–804.** "The steady state will be degenerate, with the relative price of the
    highest saver's goods → 0" is false: with constant saving rates the law of motion is (19.34)
    with ζ_j/s_j and ρ_j = 0, there is a unique g* > 0 and a steady state with constant positive
    terms of trade for every country. `exercise_19_20`, `exercise_19_20_printed_false` (for any
    admissible parameters and any j).
18. **Ex 19.22, p. 804.** Asks for generalisations of Props 19.11–19.12 but concerns the baseline AK
    model (Prop 19.10).
19. **Prop 19.10, p. 777 (wording).** "Unique steady state" is unique up to the world scale K̄ (any
    K̄ > 0 gives one, `proposition_19_10` (ii)); "globally saddle-path stable": once (19.30) is
    imposed there is no jump variable, so the content is global stability of the capital
    distribution — formalised as convergence of all rental rates to (19.38) and growth rates to g*
    (`armingtonGlobalStability`).
20. **Imitation equation, MS p. 788 (false as printed).** Printed `Ṅ^n(t) = ιN^n(t)`. True:
   imitation moves goods from new to old, `Ṅ^o = ιN^n`; then `N^n/N^o → η/ι` (19.52). With the
   printed equation the ratio need not converge to `η/ι` (with `ι > η`, `N^n` overtakes `N`). Lean,
   corrected: `equation_19_52`, `productCycle_share_path`, `equation_19_53`. Counterexample:
   `productCycle_imitation_ode_printed_false` (`η = ι = 1`, `N = e^t`, `N^n = e^t/4`: ratio ≡ 1/3).
21. **Proposition 19.15, MS p. 794, `L¹_j(t = 0) = 1/2` (false as printed for the South).** By
   (19.59) and `A_s(0) = 1−δ`, `L¹_s(0) < 1/2` when `ε > 1`; only `L¹_n(0) = 1/2`. Lean:
   `learningByDoing_L1_one`, `learningByDoing_L1_lt_half`; counterexample
   `proposition_19_15_initial_printed_false` (`ε = 2`, `δ = 1/2`).
22. **Proposition 19.15, ε = 1, MS p. 794 (false as printed for income).** Printed: long-run growth
   `η/2`. True: `L¹ ≡ 1/2`, productivity grows at `η/2`, income `Y = (AL¹)^{1/2}(L²)^{1/2}` grows at
   `η/4`. Lean: `proposition_19_15_cobb_douglas`; counterexample
   `proposition_19_15_cobb_douglas_printed_false` (`η = A₀ = 1`). (For `ε > 1` income growth `η(L¹)²
   → η` matches the book: `proposition_19_15`.)
23. **World price display, MS p. 794 (misprint).** Printed denominator `X²_s(t) + X²_s(t)`; must be
   `X²_n(t) + X²_s(t)` (= `2 − L¹_n − L¹_s`, the display's second line). Lean:
   `learningByDoing_price` / `LBDTradeEqm` use the correct form;
   `learningByDoing_world_price_printed_false` shows the printed form differs.
24. **Proposition 19.16, MS p. 795, "the world economy converges to a growth rate of η" (false for
   ε = 1).** The proposition covers ε = 1; world output per pair is `A_n^{1/2} = e^{ηt/2}`, growth
   `η/2`. Lean: corrected `proposition_19_16_world_cd`; for ε > 1 `proposition_19_16_world_growth`
   (→ η holds); counterexample `proposition_19_16_world_growth_printed_false` (`η = 1`).
25. **Infant-industry claim, MS p. 795 (unsupported / false at the opening date).** Printed: no
    trade
   for a period `T > 0` leaves the outcome of Proposition 19.16 unchanged. True: after closed growth
   until `T`, the post-opening allocation is `(L¹_n, L¹_s) = (1, 0)` iff `A_s(T)^ε ≤ A_n(T)`; for `ε
   > 1` there are `T > 0` with `A_s(T)^ε > A_n(T)`, and then every free-trade equilibrium at `T` has
   `L¹_s > 0`. Lean: `exercise_19_32_4` (existence of such `T` is the counterexample; built on the
   closed-economy paths `learningByDoing_closedPath`, `learningByDoing_closed_unique`), static
   characterisation `learningByDoing_trade_static`, `learningByDoing_south_learns`. Not proved: what
   happens afterwards (a quick simulation suggests the South then keeps learning).
26. **Exercise 19.33 (1)–(2), MS p. 806 (missing hypothesis; hint suspect).** (1) "South bigger ⇒
   not all Southern workers in sector 2" needs `λ(1−δ)^ε > 1` (`λ` = relative size). With `1 < λ ≤
   (1−δ)^{−ε}` full specialisation is the unique equilibrium at `t = 0`. Lean: corrected
   `exercise_19_33_1`; counterexample `exercise_19_33_1_printed_false` (`ε = 2`, `λ = 2`, `δ =
   1/2`). (2) The hint "`L¹_s → 0`" appears false for large `λ`: a simulation (North in sector 1,
   Southern share from `exercise_19_33_share`, (19.56)) gives `L¹_s → 1` for `(ε, λ, δ) = (2, 10,
   0.05)` and `(3, 10, 0.05)`, and `L¹_s → 0` for `(3, 1.5, 0.05)` and `(1.5, 10, 0.05)`. Numerical
   evidence only; not formalised.
27. **Proposition 19.14 / (19.54), MS p. 790–791 (remark, not an error).** (19.54) is exactly
   "autarky growth positive" plus "world TVC"; the autarky TVC follows from it (also for θ > 1).
   Lean: `tradeInnovation_condition`, `tradeInnovation_condition_iff`, `proposition_19_14_tvc`.

## Departures and modelling choices

* Product cycle: the static equilibrium is for given `N^n, N^o` with the CES demand written for
  symmetric allocations (the equilibrium is symmetric within each group); (19.49) is derived from
  the two-group CES index (`equation_19_49`).
* §19.6: the trade equilibrium is Chapter 13's equilibrium with `L = 2`, justified by
  `tradeInnovation_world_demand`/`tradeInnovation_world_output` (each country's consumption obeys
  the Euler equation at the world interest rate and grows at `g^T`: last clause of
  `proposition_19_14`). The household side is Chapter 13's (`exercise_13_3`).
* Ex 19.29–19.30 are formalised at the balanced-growth-path level (as the exercises' answers are).
* §19.7: the static free-trade equilibrium requires both world supplies positive (CES with finite ε
  has infinite marginal product at zero). Growth of "each country" in Prop 19.15 is read as income
  growth `Ẏ/Y`.
* Prop 19.16 dynamics assume positive productivity paths (`A_j(t) > 0`), as in the model.

## Not formalised and limitations

* **Existence of the Prop 19.3 transition path (deferred; non-vacuity covered by
  `proposition_19_3_instance`).** The world saddle path exists (Ch 8 `proposition_8_7`), but the
  country allocations need the lifetime budget: `c_j = λ_jc̄` with `λ_j = (w₀_j + H)/(k(0) + H)`, `H
  = ∫_0^∞ e^{−∫(r−g−n)}w`, which requires integrability of the discounted wage (exponential decay of
  the discount factor) and gluing the paths at `t = 0` for the two-sided derivatives used in the
  equilibrium fields. It also needs a solvency hypothesis `w₀_j + H > 0` that the book omits (its
  steady-state shadow is correction 2).
* Ex 19.4 (2) full constrained dynamics; Ex 19.6 Feldstein–Horioka extension; Ex 19.9 dynamics
  beyond the characterisation; Ex 19.10 (3); Ex 19.3 (3); Ex 19.5; §19.2.2 — discursive, empirical
  or open-ended.
* Prop 19.2's "output ... per capita grow at the rate `g`": only output per capita is stated
  (consumption per capita `A_je^{gt}c_j` is the same computation).
- Global stability for J ≥ 3 (both AK and general model): stated as `armingtonGlobalStability` /
  `armingtonGeneralGlobalStability`, proved for J = 2; deferred under decision 6. The Lyapunov
  function `Σ s_j* log r_j` (strictly decreasing off the SS, bounded below) is proved for every J in
  the AK model; turning it into convergence needs a LaSalle/compactness argument (or a quantitative
  bound V̇ ≤ −c(V−V*)). For the general model the same Lyapunov function does not obviously work
  (weights e_j differ); a max/min-consensus argument would.
- Stability theorems assume the rental rates are differentiable in t (the book differentiates along
  the path); they are smooth functions of the capital stocks but this was not proved.
- (19.42): human wealth is characterised by `Ḣ = iH − w` plus `e^{−ρt}H/(p^C C) → 0`, not by the
  explicit improper integral.
- Ex 19.11 CES layer: only the two-country, N = 1 case (via O–R); the continuum-of-varieties duality
  is not formalised.
- Ex 19.12: necessity of (19.28)–(19.29) (Pontryagin) not re-proved; sufficiency and the Euler ⇔
  costate equivalence are.
- Ex 19.22(2)–(4), 19.23(3) stability / law of motion with monopoly profits, 19.23(4), discursive
  parts: not formalised (see table).
* Ex 19.23 (2)–(4): §19.4 labour model is outside this copy.
* Ex 19.25 (2), (4), (5): endogenous-innovation product cycle in general equilibrium.
* Ex 19.30: transitional dynamics after opening (only BGP growth and BGP level).
* Ex 19.33 (2): long-run limit (Correction 26 is numerical only).
* Ex 19.32 (4): dynamics after the opening date.


