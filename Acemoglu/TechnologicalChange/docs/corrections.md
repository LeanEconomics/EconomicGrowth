# Corrections and departures: Acemoglu Chapter 12

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 12, "Modeling Technological Change", MS pp. 443–472 ("MS p." =
the manuscript's printed page). Lean names are relative to `Acemoglu.TechnologicalChange`. Every book
item is located in the [source map](source-map.md).

## Corrections

1. **p. 452, demand assumptions.** Printed: `ε_D(p) ∈ (1, ∞)` ensures a well-defined
   profit-maximising price. True: it does not; `D(p) = (p + 1)/p²` has elasticity
   `(p + 2)/(p + 1) ∈ (1, ∞)` and no monopoly price at unit cost `1` (`ψ = λ = 2`). A sufficient
   condition (single crossing of marginal profit): `equation_12_2_sufficient`.
   Counterexample: `claim_12_3_monopoly_price_printed_false`.
2. **p. 455, (12.2) and `λ*`.** Printed: `λ* ≡ 1/(1 − ε_D(p)⁻¹)` with an unspecified `p`. True:
   the elasticity is evaluated at `pᴹ`, so `λ*` depends on `pᴹ` (constant only for
   constant-elasticity demand): `equation_12_2_drastic_iff`, `equation_12_2`. No counterexample
   (imprecision).
3. **p. 457, Proposition 12.2.** Printed: `π₁ᴵ < π̂₁ᴵ < Sᴵ` and `S₁ᴵ < Ŝ₁ᴵ < Sᴵ`. True: both
   chains hold when `pᴹ < ψ` (`proposition_12_2`); with `pᴹ = ψ` (drastic in the book's sense)
   `π₁ᴵ = π̂₁ᴵ` and `S₁ᴵ = Ŝ₁ᴵ`; in the nondrastic case `π̂₁ᴵ < Sᴵ` fails and `Ŝ₁ᴵ < S₁ᴵ`
   (`proposition_12_2_nondrastic`: `π₁ᴵ < π̂₁ᴵ`, `S₁ᴵ < Sᴵ`, `Ŝ₁ᴵ < Sᴵ`, `Ŝ₁ᴵ < S₁ᴵ`).
   Counterexample: `proposition_12_2_printed_false` (`D = p⁻²`, `ψ = 1`, `λ = 10/9` and `λ = 2`).
4. **p. 457 / Exercise 12.4.** `π̂₁ᴵ > 0 ⇒ Ŝ₁ᴵ > 0` holds in the drastic case (`exercise_12_4`);
   with Ŝ of (12.5) evaluated at a nondrastic `pᴹ` it fails (`exercise_12_4_needs_drastic`). The
   book means the drastic case; recorded as a missing hypothesis.
5. **p. 458, Proposition 12.3.** Printed: `Δπ̂₁ᴵ < π₁ᴵ < π̂₁ᴵ`. True for limit pricing
   (`proposition_12_3`); for drastic innovations the competitive value is `π̂₁ᴵ` and
   `Δπ̂₁ᴵ < π̂₁ᴵ` (`proposition_12_3_drastic`), while `Δπ̂₁ᴵ < π₁ᴵ` can fail. Counterexample:
   `proposition_12_3_printed_false` (`D = p⁻²`, `ψ = 1`, `λ = 5`: `Δπ̂ + μ = 1 > 4/5 = π + μ`). The replacement effect
   in both regimes: `corollary_12_1`.
6. **p. 459, Proposition 12.4 (and Exercise 12.8(1)).** Printed: it is possible that
   `Ŝ₁ᴵ < π̂₁ᴵ` (Ŝ as in (12.5)). False in the text's model: with (12.5) `Ŝ₁ᴵ = π̂₁ᴵ + ∫_{pᴹ}^ψ D ≥
   π̂₁ᴵ` in the drastic case (`proposition_12_4_printed_false`), and even with the correct
   accounting from the incumbent monopoly (consumer gain `∫_p^{p̂ᴹ} D` minus the incumbent's
   lost profit) the entrant's value never exceeds the social value under Bertrand competition,
   because the incumbent's profit rectangle lies under the demand curve
   (`proposition_12_4_bertrand_no_excess`). True: excessive innovation is possible when the
   entrant and incumbent compete in quantities (`proposition_12_4`: `P = 10 − Q`, costs `2` and
   `1`, social gain `155/18` < entrant profit `100/9`; at `μ = 10` the entrant innovates although
   the social value is negative). **4 as an
   instance to be constructed within the model.
7. **p. 464, continuum profit.** Printed `π = ψ(m − g)/(εN)`; true `π = (m − g)/(εN)`
   (`claim_12_4_2_profit`). Counterexample `claim_12_4_2_profit_printed_false`.
8. **p. 464, (12.16).** Printed `ψ(m − g(N^{−1/(ε−1)}εψ/(ε−1), m))/(εN) = μ`; true without the
   factor `ψ` (`equation_12_16`). Counterexample `equation_12_16_printed_false`.
9. **p. 466, entry condition under limit pricing.** Printed
   `N^{−ε/(ε−1)}γψ(m − g(N^{−1/(ε−1)}εψ/(ε−1))) = μ`; true
   `(γ − 1)(m − g(N^{−1/(ε−1)}γψ, m))/(γN) = μ` (`claim_12_4_4_entry`). Counterexample
   `claim_12_4_4_entry_printed_false` (`g ≡ 0`, `m = 1`, `ε = 2`, `γ = 3/2`, `ψ = 1`). Confirms
10. **Exercise 12.2(1).** Uniqueness of the equilibrium outcome needs the profit
    `(p − λ⁻¹ψ)D(p)` to be strictly increasing up to `pᴹ` (otherwise a local maximum below a
    high rival price is also an equilibrium); proved with that hypothesis (`exercise_12_2_1`).
11. **Exercise 12.5 (misprints).** The cost is called `η` (`μ` in the text); "reduces the
    marginal cost by `λ′`" means to `ψ/λ′`. Formalised with `μ` and `ψ/λ′` (`exercise_12_5`).
12. **Exercise 12.12 (misprint).** `v(·)` is undefined; read as `g(·, m)` of (12.12)
    (`exercise_12_12`).
13. **Exercise 12.13 (misprint).** `U(C, y) = Cv + (y)` read as `C + v(y)`
    (`exercise_12_13_household`, `exercise_12_13_1`, `exercise_12_13_3`).
14. **Exercise 12.14(4).** Printed: with `p₁ = p₃` firm 2 "would like to locate half way". True
    only weakly: at fixed prices its profit from part (3) does not depend on `z₂` (and at
    `p₁ = p₂ = p₃` the formula is valid for every `z₂ ∈ (z₃, z₁)`), so the midpoint is optimal
    but not strictly preferred (`exercise_12_14_4`). Counterexample to the strict reading:
    `exercise_12_14_4_printed_false`.
15. **Example 12.1 (imprecision).** "An `s%` increase in quality and an `s%` decline in price
    have exactly the same effect" holds exactly for the factors `1 + s` and `1/(1 + s)`
    (`example_12_1`) and to first order for `1 − s` (`example_12_1_first_order`). No
    counterexample (wording).

## Not formalised and limitations

- Bertrand competition between firm 1 and the other firms (Prop 12.1, Ex 12.2) is MWG's duopoly
  against one rival at cost `ψ`; MWG's demand class `IsBertrandDemand` has a choke price, so the
  game-theoretic statements use e.g. linear demand, while the profit comparisons
  (Props 12.2–12.3) are proved for general demand and instantiated with `D = p⁻²`.
- `π̂₁ᴵ`, `π₁ᴵ`, `Ŝ₁ᴵ`, `S₁ᴵ` are defined for every `λ` and compared at the same `λ`.
- Pure competition with `N ≥ 2` firms uses MWG's `ι`-firm Bertrand game; existence of an
  equilibrium is not asserted for general `ι` (MWG proves it for the duopoly).
- Ex 12.9(1) licenses the technology to all other firms (then every active firm has the low cost
  and MWG's symmetric game applies); licensing to a strict subset would need an asymmetric
  `N`-firm Bertrand game, not available.
- Ex 12.11 takes the spending elasticity `ζ_N` bounded for the limit.
- Ex 12.13(2) and the `N` comparison in 12.13(3) not formalised (see the source map).
- Tirole's licensing results `claim_10_8_a`, `exercise_10_9` (an outside inventor licensing a
  monopolist) were checked but not used: Ex 12.9 licenses to Bertrand competitors, a different
  setting. MWG `exercise_12_B_3/4`, `monopoly_price_gt_mc` (quantity-setting monopoly) were not
  needed; the price FOC is proved directly (`monoProfit_foc`, as in Tirole's `vi_foc`, which
  requires a global monopoly-price function and does not apply to `D = p⁻²` at costs `≤ 0`).
