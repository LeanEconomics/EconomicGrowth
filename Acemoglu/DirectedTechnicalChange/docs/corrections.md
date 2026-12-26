# Corrections and departures: Acemoglu Chapter 15

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 15, "Directed Technological Change", MS pp. 563–611. Pages are
the manuscript's printed pages ("MS p."). Lean names are relative to
`Acemoglu.DirectedTechnicalChange`; names from other projects are qualified (AKMM =
DynamicProgramming `AKMM/*`, EG = this repository's other projects). Every book item is located in
the [source map](source-map.md).

## Corrections

1. **§15.2, MS p. 570 (Leontief limit).** Printed: starting from `γ_L A_L L = γ_H A_H H`, a small
   rise in `A_H` creates excess H-services and the price of H falls to 0 as σ → 0. True: the limit
   of the CES is `min(A_L L, A_H H)`, with no weights (Ch 2 correction `example_2_3_limit_zero`), so
   the kink is `A_L L = A_H H`. From there any rise in `A_H` sends `MP_H/MP_L → 0`. From the printed
   point with `γ_H > γ_L`, H-services stay scarce after a small rise and `MP_H/MP_L → ∞`. Lean:
   `equation_15_leontief_price_zero` (corrected), `equation_15_leontief_printed_false` (γ_H = 2/3,
   A_L = L = H = 1, A_H = 1/2).
2. **Prop 15.2, MS p. 577.** Printed: the second case repeats the first case's hypothesis
   `N_H(0)/N_L(0) < (N_H/N_L)*` but concludes `Z_H = 0`, `Z_L > 0`. True: the second case needs
   `N_H(0)/N_L(0) > (N_H/N_L)*`. Under the printed hypothesis the printed conclusion cannot hold on
   any path that satisfies (15.7), (15.9), (15.15), (15.18), (15.20)–(15.21) and the TVC (15.23):
   the ratio would only fall, `r = η_L π_L`, and `η_H V_H > 1`. Lean:
   `proposition_15_2_printed_case_impossible`. Its hypotheses can be met:
   `directedTransition_path_instance`. The correct first case's direction (research goes to the more
   profitable sector) is `directedTransition_return_order`/`_order'`. Existence and uniqueness of
   the path are not formalised.
3. **(15.31), MS p. 584.** Printed: `Y^S = (1-β)^{-1/β} β [γ_L^ε (N_L L)^{(σ-1)/σ} + γ_H^ε (N_H
   H)^{(σ-1)/σ}]^{σ/(σ-1)}`. True: the weights are `γ_f^{ε/σ}`. With the printed weights, the
   planner's stationary ratio would be `η^σ γ^{εσ}(H/L)^{σ-1}`, not (15.27), which contradicts Prop
   15.5. Checked numerically by direct maximisation (three ε values: the maximum matches the
   corrected formula, and the printed one gives only 22–71% of it). Lean: `equation_15_31`
   (corrected: an upper bound that is attained), `equation_15_31_printed_false` (β = 1/2, ε = 2, γ_L
   = γ_H = 1/2, all N, L, H = 1: the attained value beats the printed one).
4. **C^S constraint, MS p. 585.** Printed: `C^S = (1-β)^{-1/β}[…]^{σ/(σ-1)} - Z_L - Z_H`, with no
   factor β. That contradicts (15.31) as printed on the page before. True: `C^S = Y^S − Z_L − Z_H`
   with `Y^S` from the corrected (15.31), β included. Prop 15.5's `g^S` has the β. Lean:
   `proposition_15_5` uses `plannerYS`. No separate counterexample.
5. **Prop 15.5, MS p. 585.** Printed: `g^S = θ⁻¹((1-β)^{-1/β} β[(1-γ)^ε (η_H H)^{σ-1} + γ^ε (η_L
   L)^{σ-1}]^{1/(σ-1)} − ρ)`. With the chapter's `γ = γ_H/γ_L` this is false (it reads as if γ were
   γ_L). True: the bracket is `γ_H^ε(η_H H)^{σ-1} + γ_L^ε(η_L L)^{σ-1}` (the (15.29) bracket), so
   `g^S = ((1-β)^{-1/β} r* − ρ)/θ`. Lean: `plannerGrowth`, `proposition_15_5`,
   `proposition_15_5_printed_false` (γ_L = γ_H = 1/2: printed 2, true 1/2).
6. **Ex 15.21(1), MS p. 607.** Printed: in steady state `p ∝ (H/L)^β`. True: `p = (η H/L)^{-β}`,
   i.e. `p ∝ (H/L)^{-β}`. Lean: `exercise_15_21_1`, `exercise_15_21_1_printed_false`.
7. **Minor, not given Lean counterexamples.** (15.10), (15.28)–(15.29) need ε ≠ 1. At ε = 1 the
   exponents 1/(1−ε) and 1/(σ−1) are undefined, so every BGP theorem assumes `ε ≠ 1`. "ε ∈ [0, ∞)"
   (p. 571) should exclude 0 for the CES. (15.14) prints `x` where `p^x_H(ν,t)` is meant.
8. **Props 15.8 and 15.9 (pp. 588–589), and Ex 15.13** — printed: weak bias "always", strong bias
   whenever σ > 2 − δ. True: both need δσ < 1 (σ < 1/δ); then weak bias holds (strictly for σ ≠ 1)
   and strong bias iff σ > 2 − δ. At δ = 0.9, σ = 1.5 (ε = 2, β = 1/2) both fail: raising H/L lowers
   the relative marginal product of H and ω*. For δ = 1 the strong-bias region is empty and ω* ∝ h⁻¹
   always falls. Lean: `proposition_15_8`, `proposition_15_9`, `proposition_15_9_converse`,
   `proposition_15_9_delta_one`, `proposition_15_9_delta_one_empty`; counterexamples
   `proposition_15_8_printed_false`, `proposition_15_9_printed_false`.
9. **Props 15.10 and 15.11 (p. 590)** — same missing hypothesis λσ < 1 (λ ∈ (0, 1]); same
   counterexample at λ = 0.9, σ = 1.5. Lean: `proposition_15_10`, `proposition_15_11`;
   `proposition_15_10_printed_false`, `proposition_15_11_printed_false`. Also the proof of Prop
   15.10 cites Exercise 15.8; the relevant exercise is 15.17.
10. **Prop 15.7 (p. 588), second case** — printed: "N_H(0)/N_L(0) < (N_H/N_L)*, then Z_H = 0,
   Z_L > 0" (also lacks "If", and writes Z_f where research is by scientists S_f). True: if
   N_H(0)/N_L(0) > N*, only L-research, reaching N* in finite time. Below N* L-research is strictly
   less profitable, so the printed allocation violates free entry. Lean:
   `proposition_15_7_stable_above`; `proposition_15_7_printed_false`.
11. **(15.39), p. 587** — printed γ-factor `((1−γ)/γ)^{−ε(1−δ)/(1−δσ)}`. True:
   `γ^{−ε(1−δ)/(1−δσ)}` with γ = γ_H/γ_L, i.e. `(γ_H/γ_L)^{−ε(1−δ)/(1−δσ)}`. The printed form is
   meaningful only in Prop 15.5's notation (γ_H = γ, γ_L = 1 − γ) and even then is the reciprocal
   (checked numerically). Lean: `equation_15_39`; `equation_15_39_printed_false` (δ = 0, γ_H = 2/3:
   true 1/4, printed 4).
12. **§15.5, p. 590, λ = 1** — printed: "output would reach infinity in finite time". True: N(t) =
   N₀exp(ηS₀(e^{nt}−1)/n) is the unique solution, finite at every date, faster than any exponential,
   with no BGP. Lean: `exercise_15_16_unique`, `exercise_15_16_superexponential`, `exercise_15_16`;
   `exercise_15_16_printed_false`.
13. **(15.42), p. 590** — "aggregate output grows at n/(1−λ)" vs "income per capita grows at
   n/(1−λ)": with workers growing at m, output grows at n/(1−λ) + m and output per worker at
   n/(1−λ); the two statements agree only if m = 0. Lean: `semiEndogDTC_output_growth`,
   `equation_15_42`. (No counterexample theorem: this is an inconsistency between two sentences.)
14. **(15.47), p. 593** — derived from (15.36) with BGP values V = π/r. In the capital model
   capital-sector profits grow with K at s_K, so V_K = π_K/(r − s_K) and technology market clearing
   gives rK/(w_L L) = η⁻¹(r − s_K)/r (still constant, so the argument for constant factor shares
   survives). Lean: `equation_15_47` (book's version, from η_L N_L π_L = η_K N_K π_K),
   `equation_15_47_exact`, `laborAugmenting_value_growing`.
15. **(15.49), p. 593** — printed `r = βγ_K N_K[γ_L z^{(σ−1)/σ} + γ_L]^{1/(σ−1)}` (γ_L twice,
   unbalanced parenthesis). True (from the price normalisation (15.10), (15.18) and the marginal
   product of capital): `r = β/(1−β) γ_K^{ε/σ} N_K [γ_L^{ε/σ} z^{(σ−1)/σ} + γ_K^{ε/σ}]^{1/(σ−1)}`, z
   = N_L L/(N_K K). Besides γ_L → γ_K, the printed form lacks the factor 1/(1−β) and the exponents
   ε/σ (checked numerically). The conclusion drawn from it (constant r and z ⇒ N_K constant) is
   unaffected. Lean: `equation_15_49`, `exercise_15_24`; `equation_15_49_printed_false` (γ's = 1, σ
   = 2: r = 2, printed 1).
16. **Prop 15.14, p. 593** — printed: with exogenous K̇/K = s_K (15.46) a constant growth path
   exists. True: on any CGP N_K is constant, so S_K = 0, all scientists do labour-augmenting
   research and Ṅ_L/N_L = η_L S; (15.48) then forces s_K = η_L S. The CGP exists iff s_K = η_L S
   (scientists fully employed, as their wage is positive under free entry). Lean:
   `proposition_15_14_necessary`, `proposition_15_14`; `proposition_15_14_printed_false` (s_K = 2 ≠
   1 = η_L S). Remark (not formalised as a correction): with exogenous saving the Euler equation r =
   ρ + θs_K additionally pins the level of N_K (`laborAugmenting_interest_solve` shows it is
   attainable); from arbitrary initial stocks the CGP is reached only asymptotically.
17. **(15.52), p. 598** — printed support "y ≥ min{γ_b K, γ_a L}". True: y ≥ max{γ_b K, γ_a L}.
    Lean: `equation_15_52`; `equation_15_52_printed_false` (y = 3/2 between 1 and 2: true 1/3,
    formula 1/9).
18. **p. 597 and Ex 15.31** — "the variance of a Pareto variable is infinite". True: finite iff α >
    2. Lean: `exercise_15_31`; `exercise_15_31_printed_false` (α = 3).
19. **Ex 15.32** — the display `α/(α−1) · y₀/C^{−α}` has a stray `C^{−α}`; true: E[y | y > y₀] =
    αy₀/(α−1) for α > 1, infinite for α ≤ 1 (the book asks about α < 1; α = 1 is also infinite).
    Lean: `exercise_15_32`, `exercise_15_32_integrable_iff`. No counterexample theorem (the printed
    display is garbled rather than a clean false statement).
20. **Footnote 3, p. 599** — "regardless of F, the distribution of the highest of N draws converges
    to Weibull, Gumbel or Fréchet". False as stated: without normalisation, for the Pareto law
    itself F(y)^N → 0 for every y, so there is no limit distribution; with affine normalisation a
    non-degenerate limit exists only for some F (Fisher–Tippett–Gnedenko; e.g. Poisson has none);
    "Fréchet is the most common" is unsupported. Lean: `footnote_15_3_printed_false` (unnormalised
    case only; the normalised Poisson counterexample is not formalised).
21. **Minor, p. 605, Ex 15.18** — labour-market clearing printed "≤ 0", should be "≤ L(t)" (exercise
    not formalised).


## Not formalised and limitations

* Prop 15.2 / Ex 15.3: existence and uniqueness of the equilibrium path, and the positive bang-bang
  statement for the first case. Only the hint, the ordering, the monotonicity and the impossibility
  of the printed second case are formalised.
* Ex 15.19, 15.20, 15.28: not formalised (reasons in the table). Ex 15.29 (a separate model, tied
  to no section) is not formalised.
* The σ = 1 (Cobb–Douglas) case of (15.1) is not formalised separately. Neutrality appears only as
  the derivative-zero case of `equation_15_1_bias_deriv` for the closed form.
- **Prop 15.7 uniqueness of the equilibrium path**: formalised is the bang-bang path consistent at
  every date with the free-entry comparison at proportional values (`V_H/V_L = π_H/π_L`), plus its
  convergence/divergence. Proving that no other equilibrium path exists needs the value-function
  (15.9) argument with time-varying interest rates and values along transitions.
- **Ex 15.14** (planner with state dependence): needs the two-state planner problem (costate
  equations with cross-spillovers) —  Pontryagin necessity is deferred (decision 6); the claim is
  only that the stationary ratio differs from (15.37).
- **Ex 15.18** (workers in R&D, six parts incl. dynamics and planner):  a full model variant, not
  formalised.
- **Ex 15.22(2)** (no constant-growth equilibrium for δ < 1, asymptotic): needs global equilibrium
  dynamics with capital accumulation.
- **Ex 15.26** (global stability iff σ < 1): 2-D nonlinear dynamics, marked hard (*).
- **Ex 15.27**: discussion exercise (wage floor, Europe); the analytic core would need an
  unemployment extension of the §15.6 model.
- (15.58), §15.7, the §15.8 critique, §15.6 empirical plausibility: narrative/approximate.
- Footnote 3 with normalisation (Poisson has no extreme-value limit): needs extreme-value theory not
  in Mathlib.
