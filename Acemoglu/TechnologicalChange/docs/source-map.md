# Source map: Acemoglu Chapter 12

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 12, "Modeling Technological Change", MS pp. 443–472. Pages are
the manuscript's printed pages ("MS p."). Lean names are relative to `Acemoglu.TechnologicalChange`;
names from other projects are qualified (Tirole = LeanMicroeconomics `IndustrialOrganization`, MWG =
`MicroeconomicTheory`). Departures from the book are in [corrections](corrections.md).

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| §12.1.1 types of innovation (pp. 445–446) | process vs product, macro vs micro | not formalised: narrative |
| Example 12.1 (p. 446) | budget in effective units `x = qc`; quality ↑ ≡ price ↓ | `qualityBudget`, `effectiveBudget`, `example_12_1`, `example_12_1_welfare`, `example_12_1_first_order` |
| §12.1.2–12.1.3 meta production function, non-rivalry (pp. 447–449) | discussion | not formalised: narrative |
| §12.2 science and profits (pp. 449–452) | evidence | not formalised: empirical |
| §12.3 demand assumptions (p. 452) | `D` decreasing, `D(ψ) > 0`, `ε_D ∈ (1, ∞)` ensures a monopoly price | false as printed: `claim_12_3_monopoly_price_printed_false`; sufficient condition `equation_12_2_sufficient` |
| §12.3.1 pure competition (p. 453) | `π₁ᴺ = 0`, non-excludable innovation gives `π₁ᴵ = −μ < 0` | `bertrand_common_cost_zero_profit`, `claim_12_3_1` (MWG `exercise_12_C_1`) |
| (12.1) (p. 453) | `Sᴵ = ∫_{ψ/λ}^ψ D − μ = ∫[D − D(ψ)] + D(ψ)λ⁻¹(λ−1)ψ − μ`; marginal-cost pricing | `socialValue`, `equation_12_1`, `equation_12_1_planner` (Tirole `claim_10_1_a`) |
| §12.3.2 caveats (p. 454) | firm-specific innovation acts like a patent | `exercise_12_5`, `exercise_12_5_instance`; rest narrative |
| (12.2) (p. 455) | FOC `D′(p − λ⁻¹ψ) + D = 0`, `pᴹ = λ⁻¹ψ/(1 − ε⁻¹)` | `monoProfit`, `IsMonopolyPriceAt`, `monoProfit_foc`, `equation_12_2`, `exercise_12_1` |
| drastic iff `λ ≥ λ*` (p. 455) | `pᴹ ≤ ψ ⇔ λ ≥ 1/(1 − ε(pᴹ)⁻¹)` | `equation_12_2_drastic_iff`, `isDrastic_iff` (Tirole `IsDrastic`) |
| Proposition 12.1, (12.3), (12.4) (pp. 455–456) | drastic: monopoly price, `π̂₁ᴵ`; nondrastic: limit price `ψ`, `π₁ᴵ < π̂₁ᴵ` | `proposition_12_1`, `proposition_12_1_limit`, `drasticProfit`, `limitProfit`, `limitProfit_eq` (MWG `exercise_12_C_4a`, `_none`, `_tieRule`) |
| p. 456 | both `π̂₁ᴵ`, `π₁ᴵ` can be positive | `claim_12_3_3_signs` |
| (12.5) (p. 456) | `Ŝ₁ᴵ`, `S₁ᴵ` | `eqmSurplus`, `monopolySurplus`, `limitSurplus`, `equation_12_5` |
| Proposition 12.2 (p. 457) | `π₁ᴵ < π̂₁ᴵ < Sᴵ`, `S₁ᴵ < Ŝ₁ᴵ < Sᴵ` | corrected `proposition_12_2` (strictly drastic), `proposition_12_2_nondrastic`; refuted `proposition_12_2_printed_false` (Tirole `vi_rect_lt_integral`) |
| p. 457 | `Ŝ₁ᴵ` can be negative; `π̂ > 0 ⇒ Ŝ > 0` | `claim_12_3_3_signs`, `exercise_12_4` |
| (12.6) (p. 457) | `p̂ᴹ = ψ/(1 − ε⁻¹)`, `π̂₁ᴺ`, `Δπ̂₁ᴵ` | `incumbentGain`, `equation_12_6` |
| Proposition 12.3 (p. 458) | `Δπ̂₁ᴵ < π₁ᴵ < π̂₁ᴵ` | corrected `proposition_12_3` (limit pricing), `proposition_12_3_drastic`; refuted `proposition_12_3_printed_false` |
| Corollary 12.1 (p. 458) | entrant's incentive exceeds incumbent's | `corollary_12_1`, `competitiveProfit`, `competitiveProfit_eq` |
| pp. 458–459 creative destruction, political economy | discussion | not formalised: narrative |
| Proposition 12.4 (p. 459) | possibly `Ŝ₁ᴵ < π̂₁ᴵ` (excessive innovation) | refuted in the text's Bertrand model: `proposition_12_4_printed_false`, `proposition_12_4_bertrand_no_excess` (`replacementSurplus`); corrected with Cournot after entry: `proposition_12_4`, `cournot_monopoly_br` (Tirole `eq_10_1_cournot`) |
| (12.7)–(12.8) (p. 460) | CES index | `dsIndex` (Tirole `cesIndex`) |
| love of variety (p. 460) | `C = N^{1/(ε−1)}C̄`, utility increasing in `N` | `claim_12_4_1_love_of_variety` (Tirole `ds_symmetric_point`) |
| (12.9) and FOC between varieties (p. 461) | `(cᵢ/cᵢ′)^{−1/ε} = pᵢ/pᵢ′` | `equation_12_9_foc` (Tirole `eq_7_18`) |
| (12.10) (p. 461) | `(cᵢ/C)^{−1/ε} = pᵢ/P`; `PC + y ≤ m` | `dsDemand`, `equation_12_10` |
| (12.11) (p. 461) | ideal price index | `priceIndex`, `priceIndex_spec`, `equation_12_11`, `exercise_12_10` |
| FOC between `C` and `y` (p. 461) | `u_y/u_C = 1/P` | `equation_12_12_foc` |
| (12.12) (p. 462) | `y = g(P, m)`, `C = (m − g)/P` | used as the definition of spending `E = m − g` in `claim_12_4_1_profit`, `exercise_12_12`, `equation_12_16`; `g` computed in `exercise_12_13_household` |
| (12.13)–(12.14) (p. 462) | markup `εψ/(ε − 1)` | `dsMarkupPrice`, `equation_12_14` (Tirole `eq_7_19`, `claim_7_5_i`) |
| (12.15) (p. 462) | `P = N^{−1/(ε−1)}εψ/(ε − 1)` | `equation_12_15`, `ds_symmetric_demand` |
| profits (pp. 462–463) | `π = N^{−ε/(ε−1)}Cψ/(ε−1) = (m − g)/(εN)`, `C = N^{1/(ε−1)}(ε−1)(m−g)/(εψ)` | `claim_12_4_1_profit` |
| p. 463 | profits can increase with `N` | `exercise_12_12`, `exercise_12_12_rising`, `exercise_12_12_falling` |
| §12.4.2 continuum (pp. 463–464) | `P` over `[0, N]`; one variety's price has no effect | `contPriceIndex`, `contIndex`, `claim_12_4_2_index`, `claim_12_4_2_love_of_variety`, `claim_12_4_2_negligible` |
| continuum profit (p. 464) | printed `ψ(m − g)/(εN)` | corrected `claim_12_4_2_profit`; refuted `claim_12_4_2_profit_printed_false` |
| (12.16) (p. 464) | free-entry condition | corrected `equation_12_16`; refuted `equation_12_16_printed_false` |
| p. 464 too little/too much entry | depends on parameters | see Exercise 12.13 rows; general claim not formalised (no statement) |
| §12.4.3 objectives of firms (pp. 464–465) | profit maximisation | not formalised: informal argument |
| §12.4.4 limit prices (pp. 465–466) | unconstrained iff `γ ≥ ε/(ε − 1)`, else `p = γψ` | `fringeProfit`, `claim_12_4_4_unconstrained`, `claim_12_4_4_limit`, `ds_profit_strictMonoOn`, `ds_demand_eq` |
| entry condition with limit price (p. 466) | printed condition | corrected `claim_12_4_4_entry`; refuted `claim_12_4_4_entry_printed_false` |
| §12.4.5 limitations (p. 466) | markup independent of `N` vs Salop | `exercise_12_14_6_salop` (markup `t/N` falls); rest narrative |
| §12.5 conditions (1)–(3) (p. 466) | discussion | formalised through Example 12.2 |
| Example 12.2 (p. 467) | FOC; `x < y` under Inada; SLLN diversification; `x = y` | `rdObjective`, `example_12_2_foc`, `example_12_2_not_all`, `example_12_2_lt`, `example_12_2_diversified`, `example_12_2_risk_neutral`, `example_12_2_instance` (`rdCoin`, `rdReturn`, `rdCoin_univ`) |
| §12.6–12.7 (pp. 468–469) | taking stock, references | not formalised: narrative |

## Exercises

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| Exercise 12.1 (p. 470) | derive (12.2) | `exercise_12_1`, `equation_12_2` |
| Exercise 12.2(1) (p. 470) | even if `pᴹ = ψ`, unique eqm has `q₁ = D(pᴹ)`, `qⱼ = 0` | `exercise_12_2_1` (needs strict monotonicity of profit on `[λ⁻¹ψ, pᴹ]`); "why" not formalised |
| Exercise 12.2(2) (p. 470) | `p₁ ≠ ψ` not optimal; no eqm with `p₁ = ψ`, `qⱼ > 0` | `exercise_12_2_2`, `proposition_12_1_limit` |
| Exercise 12.2(3) (p. 470) | `π̂₁ᴵ > π₁ᴵ` | `exercise_12_2_3` |
| Exercise 12.3 (p. 470) | derive (12.5), prove Prop 12.2 | `exercise_12_3`, `equation_12_5`, `proposition_12_2` |
| Exercise 12.4 (p. 470) | `π̂₁ᴵ > 0 ⇒ Ŝ₁ᴵ > 0` | `exercise_12_4` (drastic), `exercise_12_4_needs_drastic` |
| Exercise 12.5 (p. 470) | copyable `λ` never adopted, specific `λ′` may be; social values | `exercise_12_5`, `exercise_12_5_instance`, `exercise_12_5_social` |
| Exercise 12.6 (p. 470) | Prop 12.3 with limit pricing | `exercise_12_6`, `proposition_12_3` |
| Exercise 12.7(1) (p. 470) | explain why `χ > 1` | not formalised: verbal |
| Exercise 12.7(2) (p. 470) | threshold `χ̄ > 1` | `exercise_12_7_2` |
| Exercise 12.7(3) (p. 470) | effect of elasticity | partial: `exercise_12_7_3` (`χ̄ − 1 = π̂₁ᴺ/μ` in the drastic case); the comparative static in `ε` not formalised (not a precise claim) |
| Exercise 12.8(1) (p. 470) | example with excessive innovation | `exercise_12_8_1`, `proposition_12_4` (Cournot; impossible under Bertrand) |
| Exercise 12.8(2) (p. 470) | what factors make excess likely | not formalised: verbal |
| Exercise 12.9(1) (p. 471) | licensing never pays under Bertrand | `exercise_12_9_1` (licensing to all other firms); "intuition" verbal |
| Exercise 12.9(2) (p. 471) | licensing pays with U-shaped AC | `exercise_12_9_2` (explicit cost `s² + q²`); "explain" verbal |
| Exercise 12.10 (p. 471) | derive (12.11) | `exercise_12_10` |
| Exercise 12.11 (p. 471) | FOC with `∂P/∂pᵢ`, limit `N → ∞` | `ownIndex`, `ownShare`, `exercise_12_11_index`, `exercise_12_11_foc`, `exercise_12_11_symmetric_share`, `exercise_12_11_limit` |
| Exercise 12.12 (p. 471) | condition for `∂π/∂N > 0` | `exercise_12_12`, `exercise_12_12_rising`, `exercise_12_12_falling` |
| Exercise 12.13(1) (p. 471) | planner with price control | `exercise_12_13_1` (first-order characterisation), `ex13v`, `ex13v_tangent` |
| Exercise 12.13(2) (p. 471) | planner with prices (12.14) | not formalised: the resource accounting (who pays `μ`, whether profits are income) is not specified, so the problem is not determined |
| Exercise 12.13(3) (p. 471) | equilibrium `N`, comparison | `exercise_12_13_3`, `exercise_12_13_household`; the comparison of the two `N` (several roots possible) not formalised, only the characterising equations (`κ = ψ` vs `εψ/(ε − 1)`) and equal firm scales |
| Exercise 12.14(1) (p. 472) | indifference `p₁ − p₂ = (2x − z₁ − z₂)t` | `exercise_12_14_1` |
| Exercise 12.14(2) (p. 472) | strict preferences on each side | `exercise_12_14_2` |
| Exercise 12.14(3) (p. 472) | firm 2's profit; optimal price | `salopIndiff`, `exercise_12_14_3`, `exercise_12_14_3_price` |
| Exercise 12.14(4) (p. 472) | locate halfway | only weakly: `exercise_12_14_4`; strict version refuted `exercise_12_14_4_printed_false` |
| Exercise 12.14(5) (p. 472) | spacing `1/N` | `exercise_12_14_5` |
| Exercise 12.14(6) (p. 472) | `p = ψ + t/N` | `exercise_12_14_6`, `exercise_12_14_6_salop` (Tirole `claim_7_1_k`, `claim_7_1_k_unique`) |
| Exercise 12.14(7) (p. 472) | explain | not formalised: verbal |
