# Source map: Acemoglu Chapter 13

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 13, "Expanding Variety Models", MS pp. 473–503. Pages are the
manuscript's printed pages ("MS p."). Lean names are relative to `Acemoglu.ExpandingVariety`; names
from other projects are qualified (AKMM = DynamicProgramming `AKMM/*`). Departures from the book are
in [corrections](corrections.md).

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| Ch 13 intro, §13.1 intro (pp. 473–474) | narrative | not formalised: narrative |
| (13.1), p. 474 | CRRA preferences | `AKMM.ContinuousTime.crraUtility` (used in `exercise_13_3`, `varietyPolicy_bgp_welfare`); definition only |
| (13.2), p. 474 | `Y = (1−β)⁻¹(∫x^{1−β})L^β`, symmetric allocation | `labEquip_output`, `equation_13_2` |
| p. 474–475 | Dixit–Stiglitz form, `ε_β = 1/β` | `equation_13_2_dixit_stiglitz` |
| (13.3), p. 475 | resource constraint `C + X + Z ≤ Y` | `labEquip_resource_iff` (taken with equality, see departures); field `LabEquipEquilibrium.resource` |
| (13.4), p. 475 | `Ṅ = ηZ` | field `LabEquipEquilibrium.ndot` |
| (13.5)–(13.6), pp. 475–476 | demand `x = p^{−1/β}L` maximises final-good profit | `equation_13_6`, `labEquip_demand_revenue` |
| (13.7), p. 476 | value of a patent, time-varying `r` | `labEquip_pv`, `labEquip_pv_eq`, `labEquip_value_formula`, `labEquip_value_nonneg`, `equation_13_7_of_hjb` (converse with no bubble) |
| (13.8), p. 476 | HJB `rV − V̇ = π` | `equation_13_8` (time-varying continuous `r`, `π`) |
| Equilibrium definition, pp. 476–478 | allocation and equilibrium | `LabEquipEquilibrium`, `labEquipmentEquilibrium` |
| (13.9), p. 477 | monopoly price `ψ/(1−β)`; `=1` at `ψ = 1−β` | `exercise_13_2`, `equation_13_9` |
| (13.10)–(13.11), p. 477 | `x = L`, `π = βL` | `equation_13_10_11` |
| (13.12), p. 477 | `Y = NL/(1−β)` | `equation_13_12` |
| (13.13), p. 477 | `w = βN/(1−β)` (marginal product) | `equation_13_13` |
| (13.14), p. 477 | free entry, complementary slackness | fields `free_entry`, `slack`; `exercise_13_4` (binds) |
| (13.15), p. 478 | `X = (1−β)NL`; net output | `equation_13_15`, `labEquip_kappa`, `labEquip_net_output`, `labEquip_profit_lt_kappa` |
| (13.16)–(13.17), p. 478 | Euler equation, TVC (market value) | fields `euler`, `tvc`; `exercise_13_3` |
| BGP definition, p. 478 | constant growth rates | `labEquip_IsBGP` |
| (13.18), p. 479 | `V* = βL/r*`; `ηV* = 1 ⇒ r* = ηβL` | `equation_13_18` (from AKMM `quality_value`), `equation_13_18_rstar` |
| (13.19), p. 479 | `C = C(0)e^{(r*−ρ)t/θ}` | `equation_13_19` |
| p. 479 | Hamiltonian concave so conditions sufficient | `exercise_13_3` (via `household_sufficiency`) |
| p. 479 | `g* = g_C*` (Ex 13.5) | `exercise_13_5` |
| (13.20), p. 479 | `g* = (ηβL − ρ)/θ` | `labEquip_gstar`, `equation_13_20`, `labEquip_book_rates` |
| (13.21), p. 479 | `g* > 0`, TVC | `equation_13_21`, `exercise_13_7` |
| Proposition 13.1, p. 479 | unique BGP growing at `g*` | `proposition_13_1` (+ `exercise_13_7` for the TVC) |
| p. 480 | scale effect | `proposition_13_1`/`labEquip_gstar` (`g*` increasing in `L` is immediate; not stated separately); remaining narrative not formalised |
| §13.1.4, p. 480 | positive growth once ⇒ `ηV ≡ 1`; `V̇ = 0 ⇒ r ≡ ηβL` | `labEquip_rate_no_entry`, `exercise_13_4`, `labEquip_rate_of_entry`, `labEquip_path_of_entry` |
| Proposition 13.2, p. 480 | unique equilibrium, constant growth from any `N(0)` | `proposition_13_2`, `labEquip_equilibrium_unique`, `labEquip_bgp_equilibrium` |
| pp. 480–481 | AK analogy, narrative | not formalised: narrative |
| §13.1.5, p. 481 | planner static `x^S = (1−β)^{−1/β}L` | `varietyPlanner_static` (from AKMM `eq_13_A_16`) |
| p. 481 | `Y^S = (1−β)^{−1/β}NL` | `varietyPlanner_output` |
| p. 482 | net output `(1−β)^{−1/β}βNL` | `varietyPlanner_output`, `varietyPlanner_a`; equilibrium waste `varietyPlanner_kappa_lt` |
| p. 482 | Hamiltonian, necessary conditions, (13.22) | `equation_13_22` (from AKMM `eq_13_19`), `varietyPlanner_gS` |
| p. 482 | Hamiltonian concave ⇒ sufficient | `proposition_13_3` (via AKMM `ak_optimal`) |
| pp. 482–483 | `(1−β)^{−1/β}β > β` ⇒ `g^S > g*` | `varietyPlanner_gS_gt` |
| Proposition 13.3, p. 483 | equilibrium suboptimal; optimum grows at `g^S` from any `N(0)` | corrected `proposition_13_3`, `proposition_13_3_suboptimal`, `exercise_13_11`; refuted as printed: `proposition_13_3_printed_false` |
| p. 483 | intuition | not formalised: narrative |
| §13.1.6 (1)–(2), p. 483 | research or machine subsidies raise growth | `exercise_13_12_1`, `exercise_13_12_2` |
| p. 484 | taxes have growth effects | `exercise_13_13_1` |
| p. 484 | political economy remarks | not formalised: narrative |
| (13.23), p. 484 | limit price `γψ` iff `γ < 1/(1−β)` | `equation_13_23`, `equation_13_23_no_threat` |
| p. 484 | profit per unit `(γ−1)(1−β) < β` | `varietyPolicy_unit_profit` |
| pp. 484–485 | `ĝ` formula, `ĝ < g*` | `varietyPolicy_profit`, `varietyPolicy_profit_formula`, `varietyPolicy_profit_lt`, `varietyPolicy_ghat_lt`, `exercise_13_15_1` |
| p. 485 | welfare vs growth trade-off | `exercise_13_15_2` (welfare formula); the trade-off itself is not formalised (see Ex 13.15 (3)–(5)) |
| p. 485 | patent length: growth maximised by longest patents | `exercise_13_14` |
| p. 485 | Schumpeterian remark | not formalised: narrative |
| household on any BGP (Ch 8, used in §§13.2–13.4) | constant-r, constant-growth plan with budget, Euler, `g+n<r` is optimal | `spillover_household_bgp` (from Ch 8 `household_sufficiency`), `spillover_exp_tendsto_zero_iff` |
| (13.24), p. 486 | `Ṅ = ηNL_R`; growth rate `η(L−L_E)`; exponential solution | `equation_13_24` (AKMM `eq_13_42`) |
| p. 486 labour clearing `L_R + L_E ≤ L` | built in (`L_R = L − L_E`) | used in `equation_13_24`, `proposition_13_4` |
| (13.25), p. 487 | `Y = NL_E/(1−β)`, `w = βN/(1−β)` | `equation_13_25` (AKMM `eq_13_23`), `spillover_XMon` |
| (13.26), p. 487 | monopolist: `x = L_E`, price 1, `π = βL_E` | `equation_13_26` (AKMM `eq_13_33`) |
| p. 487 goods market | `C = β(2−β)NL_E/(1−β)` | `spillover_consumption` |
| (13.27), p. 487 | free entry `ηNV = w` ⇔ `V = β/((1−β)η)` | `equation_13_27` |
| (13.28), p. 487 | HJB with `V̇ = 0` ⇒ `r* = (1−β)ηL_E*` | `equation_13_28` (AKMM `eq_13_41`) |
| (13.29), p. 487 | Euler ⇒ `g* = ((1−β)ηL_E* − ρ)/θ` | `equation_13_29`, `spillover_g_star` (AKMM `eq_13_46`) |
| (13.30), p. 488 | `L_E* = (θηL+ρ)/((1−β)η+θη)` unique | `equation_13_30` (AKMM `eq_13_44`), `spillover_LE_star_eq`, `spillover_LR_star` (AKMM `romer_Lr_star`), `spillover_r_star` (AKMM `eq_13_45`); defs `spilloverG`, `spilloverR` |
| p. 488 scale effect | `g*` increasing in `L` (decreasing in ρ, θ) | `spillover_scale_effect` (AKMM `romer_comparative_statics`) |
| (13.31), p. 488 | ⇔ `g* > 0` and TVC `(1−θ)g* < ρ` | `equation_13_31` |
| Proposition 13.4, p. 488 | BGP from any N(0), growth `g* > 0`, household optimal | `proposition_13_4`, instance `proposition_13_4_instance`; uniqueness/no transitional dynamics `exercise_13_16` |
| p. 488 "Pareto suboptimal, higher planner growth" | | `exercise_13_17_gt` |
| §13.3 opening arguments, p. 488–489 | empirical | not formalised: empirical/narrative |
| (13.32), p. 489 | `∫e^{−(ρ−n)t}u(c)` (c read as per-capita) | Ch 8 `HouseholdOptimal ρ n` in `proposition_13_5` |
| (13.33), p. 489 | `Ṅ = ηN^φL_R`, growth `ηN^{φ−1}L_R` | `equation_13_33`; satisfied on the BGP in `proposition_13_5` |
| (13.34), p. 489 | `L_E + L_R = L(t)` | built in (`proposition_13_5`, `proposition_13_5_level_unique`) |
| (13.35), p. 490 | `V = βL_E/(r*−n)`; free entry | `exercise_13_18`, `equation_13_35`; printed display `equation_13_35_printed_false` |
| (13.36), p. 490 | `g_N* = n/(1−φ)` | `equation_13_36` (AKMM `eq_13_56`); def `semiEndogG` |
| (13.37), p. 490 | output grows at `g_N+n`, c per capita at `g_N` | `equation_13_37` |
| r* display, p. 490 | `r* = θg_N + ρ − n` (printed) | corrected `semiEndog_r_star` (def `semiEndogR`); `semiEndog_r_star_printed_false` |
| Proposition 13.5, p. 490 | unique BGP, growth `n/(1−φ)` | corrected `proposition_13_5` (def `semiEndogK`), `proposition_13_5_tvc_iff`, `proposition_13_5_hypothesis_needed`, `proposition_13_5_level_unique` (AKMM `jones_N_unique`, `eq_13_59`), `proposition_13_5_initial_N_printed_false`, instance `proposition_13_5_instance` |
| p. 491 level scale effect | larger population ⇒ higher per-capita output | `exercise_13_20` |
| p. 491 "semi-endogenous: growth does not respond to policy" | | `exercise_13_19_3` |
| (13.38), p. 491 | log utility | `Real.log` in `proposition_13_6` (Ch 8 `HouseholdOptimal`) |
| (13.39), p. 491 | CES index, symmetric value `N^{ε/(ε−1)}c` | `productVariety_index_symm` |
| (13.40), p. 492 | `y = l` | built in (`equation_13_46`) |
| (13.41), p. 492 | `Ṅ = ηNL_R` | `equation_13_24` (same law); holds on the BGP in `proposition_13_6` |
| (13.42), p. 492 | labour clearing | `equation_13_46` |
| (13.43), p. 492 | CES demand with ideal price index | `equation_13_43` (exhausts `PC`, index `C`); def `productVariety_priceIndex`; derivation `exercise_13_24` |
| (13.44), p. 492 | numeraire; symmetric `p = N^{1/(ε−1)}` | `equation_13_44` |
| (13.45), p. 493 | Euler `Ċ/C = r − ρ` | `exercise_13_25` |
| p. 493 monopoly price `εw/(ε−1)` | | `productVariety_monopoly_price` (Tirole `eq_7_19`) |
| (13.46), p. 493 | `c = l = (L−L_R)/N` | `equation_13_46` |
| (13.47), p. 493 | `π = (L−L_R)w/((ε−1)N)` | `equation_13_47` |
| (13.48), p. 493 | `C = (L−L_R)N^{1/(ε−1)}` | `equation_13_48` |
| (13.49), p. 493 | free entry; `π = (L−L_R)ηV/(ε−1)` | `equation_13_49`, `productVariety_wage` |
| p. 494 "V constant", `V = π/r*`, `r* = η(L−L_R*)/(ε−1)` | false for ε ≠ 2 | `productVariety_V_constant_printed_false`; corrected HJB rate `productVariety_hjb_r`; `productVariety_r_star_printed_false` |
| p. 494 `L_R* = L/2 − (ε−1)ρ/(2η)` | false for ε ≠ 2 | corrected `proposition_13_6_bgp_iff` (def `productVarietyLR`); `proposition_13_6_printed_false`; `proposition_13_6_printed_eps_two` |
| (13.50), p. 494 | `g* = (ηL/(ε−1) − ρ)/2` (printed) | corrected def `productVarietyG` = `(ηL/(ε−1) − ρ)/ε`; `equation_13_50_printed_false` |
| Proposition 13.6, p. 494 | unique BGP with growth (13.50) | corrected `proposition_13_6` (+ hypothesis `(ε−1)ρ < ηL`), `productVariety_LR_pos`, uniqueness `proposition_13_6_bgp_iff` and `exercise_13_26_2`; instance `proposition_13_6_instance` |
| pp. 494–495 remarks | real income grows at g*; TVC holds with log; suboptimal; scale effect | `proposition_13_6` (growth of C), `exercise_13_26_1`, `exercise_13_26_3_gt`; scale effect: `g*` increasing in L is immediate from `productVarietyG` — not stated separately |
| §13.5–13.6 | narrative | not formalised |

## Exercises

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| Ex 13.1 (1), pp. 497–498 | Principle of Optimality identity | corrected `exercise_13_1_step1`; refuted `exercise_13_1_step1_printed_false` |
| Ex 13.1 (2)–(4) | limit gives (13.8) | corrected `exercise_13_1_step4`, `equation_13_8`; refuted `exercise_13_1_step3_printed_false` |
| Ex 13.1 (5) | intuition | not formalised: interpretation |
| Ex 13.2, p. 498 | derive (13.9)–(13.10) | `exercise_13_2`, `equation_13_9`, `equation_13_10_11` |
| Ex 13.3, p. 498 | household Hamiltonian ⇒ (13.16)–(13.17) | `exercise_13_3` (optimality and the market-value TVC on the equilibrium path, from Ch 8 `household_sufficiency`). The FOC ⇒ Euler calculus is Ch 8 `equation_8_12`–`equation_8_14`, not re-stated |
| Ex 13.4, p. 498 | `ηV(t₀)=1` with entry ⇒ `ηV ≡ 1`; converse | `exercise_13_4` (in every equilibrium under `ρ < ηβL`); converse: `exercise_13_4_converse`, `labEquip_no_entry_eqm` (see correction 3) |
| Ex 13.5 (1), p. 498 | `g_C > g` infeasible | `exercise_13_5_1` |
| Ex 13.5 (2) | `g_C < g` violates TVC | `exercise_13_5` (on a BGP `g_C = g` is forced; see correction 4) |
| Ex 13.6 (1), p. 499 | discrete-time equilibrium | `LabEquipDiscreteEqm` |
| Ex 13.6 (2) | BGP and comparison | `exercise_13_6_rate`, `exercise_13_6_bgp` |
| Ex 13.6 (3) | no transitional dynamics | `exercise_13_6_free_entry`, `labEquip_discrete_solution`, `exercise_13_6_unique` |
| Ex 13.7, p. 499 | (13.21) ⇒ TVC | `exercise_13_7` (iff) |
| Ex 13.8 (1)–(2), p. 499 | world equilibrium, constant growth rates | `exercise_13_8_2` |
| Ex 13.8 (3) | distinct growth except knife-edge | `exercise_13_8_3` |
| Ex 13.8 (4) | small `ρ` differences ⇒ unbounded income ratios; discussion | `exercise_13_8_4` (math claim); discussion not formalised: interpretation |
| Ex 13.9, p. 500 | derive (13.22) | `equation_13_22` |
| Ex 13.10, p. 500 | equilibrium TVC holds, planner's violated | `exercise_13_10`, `exercise_13_10_general`, `varietyPlanner_ex_13_10_a`; interpretation not formalised |
| Ex 13.11, p. 500 | optimum: constant growth, no transitional dynamics | `exercise_13_11`, `proposition_13_3` |
| Ex 13.12 (1), p. 500 | research subsidy: `g^S` yes, optimum path no; desirability | `exercise_13_12_1`; desirability not formalised (welfare comparison with a non-optimal level path) |
| Ex 13.12 (2) | machine subsidy replicates the optimum | `exercise_13_12_2_static`, `exercise_13_12_2` |
| Ex 13.12 (3) | combination no better | `exercise_13_12_3` |
| Ex 13.13 (1), p. 500 | profit tax equilibrium | `exercise_13_13_1` |
| Ex 13.13 (2) | relative income | `exercise_13_13_2` |
| Ex 13.14 (1)–(2), pp. 500–501 | expiring patents: growth falls in `ι`, max at `ι = 0` | `exercise_13_14`, `exercise_13_14_share` (BGP level: value, `r*`, growth, expired-machine quantity, expired share) |
| Ex 13.14 (3) | `ι = 0` not necessarily welfare-maximising | not formalised: needs the full non-stationary equilibrium with two machine types (initial composition off the balanced share) and a welfare comparison |
| Ex 13.15 (1), p. 501 | equilibrium with limit price | `exercise_13_15_1` |
| Ex 13.15 (2) | welfare | `exercise_13_15_2`, `varietyPolicy_bgp_welfare` |
| Ex 13.15 (3)–(5) | maximise welfare over `γ`; interpret; relation to `ρ` | not formalised: the first-order condition in `γ` has no closed form, and (4)–(5) are interpretive |
| Exercise 13.16, p. 501 | TVC under (13.31), no transitional dynamics | `exercise_13_16_ode` (AKMM `eq_13_43`), `exercise_13_16` (AKMM `romer_footnote_33`), `exercise_13_16_tvc` (AKMM `romer_tvc_iff`) |
| Exercise 13.17, p. 501 | planner: constant growth `(ηL−ρ)/θ > g*`, no transitional dynamics | `exercise_13_17_static` (AKMM `eq_13_A_16/17`), `exercise_13_17_growth` (AKMM `romer_planner_Ly`, `eq_13_50`), `exercise_13_17_optimal` (AKMM `romer_planner_optimal`), `exercise_13_17_gt` (AKMM `romer_planner_growth_gt`) |
| Exercise 13.18, p. 501 | derive (13.35); denominator `r*−n` | `exercise_13_18` (AKMM `eq_13_54`, `jones_value_unique`), `equation_13_35` |
| Exercise 13.19(1), p. 501 | transitional dynamics from arbitrary N(0) | not formalised: 2-D nonlinear ODE (stability of the detrended system); only the impossibility of a BGP from the wrong N(0) (`proposition_13_5_initial_N_printed_false`) |
| Exercise 13.19(2) | planner vs equilibrium | `exercise_13_19_2` (AKMM `jones_planner_bgp`): planner BGP growth also `n/(1−φ)`; planner level/allocation comparison not formalised |
| Exercise 13.19(3) | research subsidy, patent expiry ι | `exercise_13_19_3`, `exercise_13_19_3_shares`; "explain" not formalised |
| Exercise 13.20, p. 501 | larger L(0) ⇒ higher income per capita | `exercise_13_20` (AKMM `jones_level_effect`), along the BGPs |
| Exercise 13.21, p. 502 | `Ṅ = ηN^{−φ}Z` | (1) definition: not formalised; (2) `exercise_13_21_2`; (3) `exercise_13_21_3`; (4) `exercise_13_21_4`; core `exercise_13_21_hjb`, `productVariety_exp_const` |
| Exercise 13.22, p. 502 | depreciating machines, rentals | `exercise_13_22` (AKMM `eq_13_33`, `equation_13_26`); (1) definition not formalised; "identical" holds under the normalisation `(r*+δ)ψ = 1−β` (see Corrections 7) |
| Exercise 13.23, p. 502–503 | labour-produced intermediates | `exercise_13_23_epsilon`, (1) `exercise_13_23_1` (BGP; "no transitional dynamics" for general θ not formalised — the θ=1 case is `exercise_13_26_2` with ε = 1/(1−β)), (2) `exercise_13_23_2`, (3) `exercise_13_23_3`; interpretive questions not formalised |
| Exercise 13.24, p. 503 | derive (13.43) | `exercise_13_24` (FOC ratio + budget), `equation_13_43` (verification). Existence/optimality of the consumer's maximiser over a continuum (Hölder) not formalised |
| Exercise 13.25, p. 503 | Hamiltonian ⇒ (13.45) | `exercise_13_25`; sufficiency via Ch 8 in `proposition_13_6` |
| Exercise 13.26, p. 503 | TVC; no transitional dynamics; planner | (1) `exercise_13_26_1`; (2) `exercise_13_26_ode`, `exercise_13_26_2` (AKMM `romer_footnote_33`); (3) `exercise_13_26_3` (AKMM `romer_planner_optimal` on `Ñ = N^{1/(ε−1)}`), `exercise_13_26_3_gt` |
