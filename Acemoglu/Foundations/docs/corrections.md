# Corrections and departures: Acemoglu Chapter 5

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 5, "Foundations of Neoclassical Growth", MS pp. 179–214 ("MS
p." = the manuscript's printed page). Lean names are relative to `Acemoglu.Foundations`. Every book
item is located in the [source map](source-map.md).

## Corrections

1. **Thm 5.1 (DMS), p. 183.** Printed: `x : P_ε → ℝᴺ₊`, "aggregate demand". True: the codomain
   must be `ℝᴺ` and `x` is aggregate *excess* demand; with values in `ℝᴺ₊` and Walras' law on
   `P_ε` (where `p ≫ 0`), `x = 0`, so the printed statement only covers the zero function.
   The economy can be taken with `N` households. Lean: `theorem_5_1` (corrected),
   `theorem_5_1_printed_codomain_trivial` (the printed version is vacuous).
2. **Thm 5.2, p. 184.** "Represented by a representative household" is made precise as:
   aggregate demand equals the Roy's-identity demand of `v = ∫ aⁱ + b y` at aggregate income.
   Needs MWG's hypotheses (differentiable `aⁱ`, `b`, `b ≠ 0`); for a continuum of households also
   integrability of incomes and of `∇aⁱ(p)`, and differentiation under the integral sign
   (instance `theorem_5_2_continuum_gradient_instance`). Lean: `theorem_5_2`,
   `theorem_5_2_continuum`. (Missing hypotheses, not a false statement.)
3. **Thm 5.3, pp. 186–188.** Printed: Pareto optima described by maximising `∑ αⁱvⁱ` "over
   prices and incomes"; (5.7) reads `yⁱ = 0` for `i ∉ H` (should be `i ∉ H_M`); the claim that a
   Pareto solution has `yⁱ = 0` off `H_M` is unproved; the final contradiction is attributed to
   (5.8) itself; `b(p) > 0` is never assumed. True (restated): outcomes are (price, income
   distribution) pairs in a feasible set; (1) maximisers of `v = ∑ vⁱ` are Pareto optimal (any
   feasible set); (2) if `aⁱ` is constant, `b > 0` and the feasible set depends on incomes
   `yⁱ ≥ 0` only through `∑ yⁱ` (as the book's Roy's-identity constraints do), every Pareto optimum
   maximises `v`; proof by redistributing the larger total. The constancy of `aⁱ` is needed
   (counterexample). No counterexample without `b > 0` was found; the proof uses it. Lean:
   `theorem_5_3_1`, `theorem_5_3_2`, `theorem_5_3_book`, `theorem_5_3_2_nonconstant_a_fails`.
4. **(5.9), p. 189.** Printed first line pairs `β̂(1-ν)` with `u(c(0))` and `β̂²(1-ν)²` with
   `u(c(1))` (one period late); also the `u(0)` terms are incomplete (a dead individual has `u(0)`
   in every later period), harmless since `u(0) = 0`. True: expected utility
   `∑_s ν(1-ν)^s ∑_{t≤s} β̂ᵗ u(c(t)) = ∑_t (β̂(1-ν))ᵗ u(c(t))`. Lean: `equation_5_9`,
   `equation_5_9_printed_false` (with `β̂ = ν = 1/2`, `u = id`, `c = (1,0,0,…)`: `5/4 ≠ 1`).
5. **Thm 5.4, p. 191.** For countably many firms (and `N = ∞`) the proof swaps
   `p · ∑_f yᶠ = ∑_f p · yᶠ` without summability or continuity of `p`. True: with `Y` defined by
   summable families and `p` a continuous linear functional, the theorem holds for any index set
   (`theorem_5_4_countable`); for `N < ∞` and countable `F`, `theorem_5_4_countable_finiteDim`.
   False as printed for `N = ∞` with coordinatewise sums and `p · y = ∑ⱼ pⱼyⱼ`: convex
   `Yᶠ = [0, e_f − e_{f+1}]`, `p = (1,1,…)`: `0 = ∑ 0` is a sum of firm maximisers but
   `e₀ = ∑ (e_f − e_{f+1}) ∈ Y` has profit 1. Lean: `theorem_5_4_printed_false`. Convexity of `Yᶠ`
   is not used (`theorem_5_4`).
6. **Exercise 5.7, p. 213.** "Effective discount factor of `ρ + ν`" should be "discount rate".
   Lean: `exercise_5_7`.
7. **Exercise 5.2, p. 212.** The felicity `(c^{1-θ} − 1)/(1-θ)` is negative for `0 < c < 1`
   (any `θ ≠ 1`), so its power `(α−1)/α` is not a real number there; `V` is defined only for
   `c > 1` (or without the `−1`). Lean: `exercise_5_2_felicity_neg`.
8. **Example 5.1 / (5.4)–(5.5), p. 185.** `σ ∈ (0, ∞)` must exclude `σ = 1`, where the exponents
   `(σ−1)/σ`, `σ/(σ−1)`, `1/(1−σ)` are undefined. Lean: all CES results assume `σ ≠ 1`. Exercise 5.6(3) only makes sense for `σ > 1` (for `σ < 1` the
   function `∑ x̂ʲ^{(σ−1)/σ}` is decreasing in consumption); `exercise_5_6_3` assumes `σ > 1`.
9. **Theorem 5.5, MS p. 197.** Printed: local nonsatiation (Def 5.3) only
   at `x*`. The proof perturbs the dominating bundle `x̂ⁱ`, so LNS is needed there. True: LNS at
   every bundle weakly preferred to `xᵢ*` (in particular everywhere). The proof also needs the
   series values to be finite: the aggregate endowment and every production plan must have finite
   value at `p*` (fn 2's "the inner product exists at equilibrium prices" does not cover the
   deviation `(x̂, ŷ)`). Lean: `theorem_5_5`, `welfare_first_welfare`; counterexample
   `theorem_5_5_printed_false` (a two-good economy, embedded in `ℕ` goods with prices
   `(1, 1, 0, …)`).
10. **Theorem 5.6, MS p. 198.** (a) Same LNS-at-`x*` error:
   `theorem_5_6_printed_false` (the counterexample padded with countably many empty-handed
   households; `Σ_j p_j = 2`). (b) `Σ_j p_j < ∞` makes (5.15) finite only if the aggregate
   endowment `Σᵢ ωᵢⱼ` (and production plans) are bounded in `j`; "endowments are finite" per
   household does not suffice. Corrected: `theorem_5_6` (bounded aggregate endowment, bounded
   plans). A counterexample to (b) alone is not formalised.
11. **Theorem 5.7, MS p. 199 (hypotheses).** (a) The truncation hypothesis has a garbled
   quantifier ("`uⁱ(x) > uⁱ(x′)` for all `i ∈ H`") and compares two truncations
   `uⁱ(x[T]) > uⁱ(x′[T])`; the proof needs SLP's form `uⁱ(x[T]) > uⁱ(x′)` for large `T`
   (Assumption 15.7) and `x[T] ∈ Xⁱ` (15.6; the book assumes only `0 ∈ Xⁱ`). `theorem_5_7` uses
   SLP's forms; Exercise 5.13 (1) shows both forms for discounted utility. (b) `ω ≥ 0` is used
   (to get `φ̄(ω) ≤ φ(ω)`). (c) With quasi-concavity alone (as printed) SLP's Theorem 15.4/15.6
   proofs (which need semistrict quasi-concavity, Assumption 15.2) do not apply; the proof here
   uses LNS at every bundle instead (`swt_lns_mem_closure`), so the book's hypothesis list
   (quasi-concave + LNS) suffices. Conclusion (3) holds even for weakly preferred bundles.
   Finitely many households are used (SLP's setting); the book says finiteness of `H` is "not as
   important" but does not prove the infinite case.
12. **§5.7 Part 1, MS p. 201.** Printed: "since each
   production set is a cone, `Y′ = Σ_f Y_f + {ω}` has an interior point". False:
   `section_5_7_interior_printed_false` (`Y = {0}`, `ω = 0`). Printed: "by feasibility and LNS,
   `x** = Σ_f y_f** + ω`" — does not follow (slack in goods nobody values). No explicit interior-point hypothesis is needed: separating from the set with free
   disposal `Σ_f Y_f + {ω} − ℓ∞₊` (which is what the feasibility inequality of Defs 5.1–5.2
   describes) always works, since that set contains the ball of radius 1/2 around
   `ω − (1, 1, …)` (`swt_interior_nonempty`), and the unused resources `d = ω + Σy** − Σx**` get
   value 0 and are handed to one household's endowment (`swt_assemble`). Lean:
   `section_5_7_part1`.
13. **§5.7 Part 2, MS p. 203.** Printed: from `uⁱ(xⁱ[T]) > uⁱ(xⁱ**[T])`, "`φ(x**[T]) ≤ φ(x[T])`" and
   "not taking limits, `φ̄(x**) ≤ φ̄(x)`". The first step does not follow from (5.17), which
   compares with `x**` itself, not its truncation. Correct argument (SLP Thm 15.6): `φ(xᵢ**) ≤
   φ(x[T])` → `φ̄(x)`, then `φ̄ = φ` on the allocation because the inequalities
   `φ(xᵢ**) ≤ φ̄(xᵢ**)`, `φ̄(y_f**) ≤ φ(y_f**)`, `φ̄(ω) ≤ φ(ω)` add up to an identity. Lean:
   `section_5_7_part2`.
14. **(5.18), MS p. 206.** Printed `Σ_i p_{i,t}x_{i,t} ≤ Σ_i p_{i,t}ω_{i,t}
   + q_t b_t` for all `t`: bonds cost nothing at `t = 0`, so with any `q_t > 0` a household can
   buy more bonds and consume more, and no budget optimum exists. Correct: `t₀`:
   `p₀·x₀ + Σ_t q_t b_t ≤ p₀·ω₀`; `t ≠ t₀`: `p_t·x_t ≤ p_t·ω_t + b_t`. Lean: corrected
   `seqBudgetSet`, `theorem_5_8_ad_to_seq`, `theorem_5_8_seq_to_ad`; counterexample
   `theorem_5_8_printed_false` (one household, one good, two dates: an AD equilibrium exists but
   no sequential equilibrium with the printed budgets and the prices Theorem 5.8 names), via
   `seqTrade_printed_no_max`.
15. **§5.8 / Theorem 5.8, MS pp. 205–206 (minor).** (a) The AD market clearing is printed with `≤`
   (and a stray sum over goods), while bonds clear with `=`; with slack in a priced good the
   bond market would not clear. Equality is used for goods. (b) "numeraire is good 0" vs
   `p**_{1,t} = 1`. (c) The forward direction divides by `p*_{1,t}`, so `p*_{1,t} > 0` is needed
   (hypothesis of `theorem_5_8_ad_to_seq`). (d) For `T = ∞` the values must be finite (book fn 3):
   explicit summability hypotheses.
16. **(5.21), MS p. 208.** `a(t+1) = r(t)[…]` must use the gross return
   `1 + r(t)` if `r` is the net rate of Ch 2: `equation_5_21`, `equation_5_21_printed_ne`.
17. **Exercise 5.12, equilibrium prices.** One might expect CE prices
   `p_t ∝ βᵗ`. With costless storage (no depreciation, no interest) the storage technology makes
   profits unless `p_{t+1} ≤ p_t`, and it is used at every date, so `p_t` is constant; with
   `p_t = 1` the log-utility demand is `(1 − β)βᵗ yᵢ` (`exercise_5_12_4`).

## Not formalised and limitations

* Exercise 5.2(2) (IES) and 5.2(3) (stochastic wealth, RRA vs IES): see the source map.
* Exercise 5.5 only partially (Roy's identity in a function space not formalised).
* Exercise 5.1(2), (4), 5.8(2) second half: interpretation.
* CES results are on bundles with `x ≫ ξ` (for `σ > 1` the bound also holds on `x ≥ ξ`, since
  `ces_holder_gt` needs only `x̂ ≥ 0`, but the main theorem is stated for `x ≫ ξ`).
* Dynastic altruism: the direction "Bellman solution ⇒ infinite-horizon maximum" and uniqueness
  are proved; existence of a Bellman solution in general (contraction mapping) is not, only the
  instance `section_5_3_dynastic_bellman_instance`.
* `AcemogluRealAnalysis` was not needed and is not imported.
* Exercise 5.12: full Pareto-set characterisation (2), uniqueness of the CE price path and
  general `u` (4), (5) as a formal instance of Theorem 5.5, (3) as a formal statement.
* Exercise 5.14 (3) for `θ = 1` (log utility is unbounded above on `[ε, ∞)`, so SLP's bounded-`U`
  lemmas do not apply).
* A counterexample to Theorem 5.6 with LNS everywhere but an unbounded aggregate endowment
  (Correction 2(b)).
* Theorem 5.7 with infinitely many households.
