# Corrections and departures: Acemoglu Chapters 3 and 4

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapters 3 (MS pp. 87–128) and 4 (MS pp. 129–175) ("MS p." = the
manuscript's printed page). Lean names are relative to `Acemoglu.SolowData`. Every book item is
located in the [source map](source-map.md).

## Corrections

1. **p. 95, point (2), missing hypothesis.** Printed: the shared measurement error in
   `log ỹ_{t−1}` "leads to a negative bias in the estimation of b₁". True (population OLS):
   slope `= (b₁ Var x − Var u)/(Var x + Var u)`, bias `−(1+b₁) Var u/(Var x+Var u)`, negative iff
   `b₁ > −1` (true for the relevant convergence coefficients, which are small in absolute value;
   positive bias if `b₁ < −1`). The text's other claim (negative estimate when `b₁ = 0`) is right.
   Lean: `growth_regression_measurement_error`; counterexample
   `growth_regression_measurement_bias_printed_false` (`b₁ = −2`: slope `−3/2`).
2. **p. 93, Example 3.1, interpretation note (not an error).** "the gap of income .. should be
   halved in little more than 10 years": true if the gap means `y₁/y₂ − 1` going from 100% to 50%
   and `β = (2/3)(0.08) = 4/75` (10.06 years); with the text's rounded 0.054 it is 9.93 years,
   and the half-life of the *log* gap is `ln 2/β ≈ 13` years.
   Lean: `example_3_1_halving`.
3. **Exercise 3.4, p. 127, remark (not formalised).** The intended answer uses the linearised (3.8):
   `T = ln(ln 2/ln 1.1)/β`, 37.2 years with `β = 4/75` (36.7 with 0.054). With the
   exact Cobb–Douglas dynamics (Ex 3.3) the answer is not determined by the data given (it
   depends on `y₁(0)/y*(0)`), so the exercise must mean (3.8). Lean: `exercise_3_4`.
4. **Exercise 3.3, typo:** `K(t)^a` for `K(t)^α`.
5. **(3.7), p. 91, remark.** `ε_f ∈ (0,1)` uses only `f(0) ≥ 0` and strict concavity (Ch 2
   (2.28)); the linearisation (second display and (3.8)) additionally needs `f'` continuous at
   `k*`, which the book's twice-differentiability gives. Lean: `equation_3_7_elasticity`,
   `equation_3_8_growth` (hypothesis `ContinuousAt (deriv f) k`).
6. **(3.20), MS p. 104, false as printed**. Printed:
   `ŷ* = σ_k^{β/(1−α−β)} σ_h^{α/(1−α−β)}`. True: `ŷ* = σ_k^{α/(1−α−β)} σ_h^{β/(1−α−β)}`, where
   `σ_k = s_k/(n+g+δ_k)`, `σ_h = s_h/(n+g+δ_h)`. The gloss after it ("larger β ⇒ s_k more important")
   inherits the swap. Lean: `equation_3_20`; counterexample `equation_3_20_printed_false`
   (α = 1/2, β = 1/4, σ_k = 2, σ_h = 1: 4 vs 2).
7. **(3.28), MS p. 118, misprint**. Printed last term `α log A_j`; true
   `(1−α) log A_j`. Lean: `equation_3_28`; `equation_3_28_printed_false`.
8. **MS pp. 105 and 107, misprint**. "nests the basic Solow model .. when α = 0"
   and "imposing α = 0" should be `β = 0`. Lean: `section_3_4_nesting`;
   `section_3_4_nesting_printed_false`.
9. **(3.29), MS p. 120, false as stated**. Printed: the `2N` equations can be solved
   for the `2N` unknowns. True: for each factor `X = (I − c 1ᵀ) z` with `1ᵀ c = 1` is a projection of rank
   `N − 1` with kernel `span{c}`. It is solvable iff `Σ_j X_j = 0`, and solutions are determined only up to
   `+ λ c` (for productivities, `A'_i = A_i + λ c_i/K_i`). A normalisation gives uniqueness. Lean:
   `equation_3_29_rank`, `equation_3_29_ker`, `equation_3_29_solvable_iff`, `equation_3_29_solutions`,
   `equation_3_29_productivity`, `equation_3_29_normalised`; counterexample `equation_3_29_printed_false`.
10. **Proposition 3.1, MS p. 100, existence false as printed.**
   Assumptions 1′–2′ do not imply that a steady state exists. Counterexample:
   `F = K^{1/3}H^{1/3}X^{1/3} + K^{1/2}H^{1/2}` satisfies both assumptions. With `s_k = s_h = 1/2`,
   `δ_k = δ_h = 1/10`, `g = n = 0`, any steady state would need `h = k` and `(k^{2/3} + k)/2 = k/10`, which
   is impossible. The `(KH)^{1/2}` term makes `(K, H)` jointly an AK technology. The book's existence
   step fails because the loci need not cross. Its derivative Inada limits hold with the other input
   fixed, but say nothing along rays. What is true:
   - uniqueness holds under Assumption 1′ alone (`proposition_3_1_unique`), via the ray
     `h = (s_h a)/(s_k b) k` that every steady state lies on;
   - existence holds iff `s_k F(1, ρ, X) = δ_k + g + n` has a root `X > 0`, with
     `ρ = s_h(δ_k+g+n)/(s_k(δ_h+g+n))` (`proposition_3_1_exists_iff`);
   - existence also follows if effective labour is essential (`F(K,H,0) = 0`) and `F(1, ρ, X) → ∞`
     (`proposition_3_1`). Both conditions hold for Cobb–Douglas (`proposition_3_1_cobbDouglas`).

   Counterexample: `proposition_3_1_printed_false`. Separately, the proof's
   `f > f_k k + f_h h` follows from Euler's theorem with `F_X > 0`, not from joint concavity
   (`augmented_euler`, `equation_3_16_3_17`).
11. **Proposition 3.2, MS p. 102, missing hypothesis**. "Any `k(0) > 0` and `h(0)`"
   needs `h(0) > 0`. Counterexample (Cobb–Douglas, `h ≡ 0`, `k(t) = e^{−t/10}`):
   `proposition_3_2_printed_false`. Corrected theorem `proposition_3_2` (and it needs neither
   Assumption 2′ nor concavity, nor `δ_k = δ_h`).
12. **Total income formula, MS p. 112, false as printed.** Printed:
   `Y_j = (1−α) α^{α/(1−α)} R_j^{−α/(1−α)} A_j H_j`. That is labour income `w_j H_j`. True:
   `Y_j = α^{α/(1−α)} R_j^{−α/(1−α)} A_j H_j = w_j H_j/(1−α)`. The conclusion drawn (Y proportional to
   H at given R and A) is unaffected. Lean: `section_3_5_income`; `section_3_5_income_printed_false`.
13. **Schooling coefficient, MS p. 110, misprint.** Printed:
   `α/(1−α−β) (ln 12 − ln 0.4) = 0.66 × (…)`. But 0.66 is the `ln s_h` coefficient, `β/(1−α−β)`. At the
   implied α = .30, β = .28, `α/(1−α−β) ≈ 0.71` while `β/(1−α−β) ≈ 0.67`. Lean:
   `section_3_4_schooling_coefficient`; `section_3_4_schooling_coefficient_printed_false`.
14. **Minor numerics.** MS p. 107: "α must be around 2/3" for the coefficient 1.42; actually
   1.42/2.42 ≈ 0.587. Table 3.1's .59 is right. Lean: `section_3_4_implied_alpha_value`.
   MS p. 110: `exp(2.24) − 1 ≈ 8.5`; it is in (8.39, 8.40). Lean: `section_3_4_income_ratio`.
   `0.66 (ln 12 − ln 0.4)` ∈ (2.244, 2.26), consistent with ≈ 2.24 (`section_3_4_log_gap`). Not a
   formal correction: Table 3.2's MRW implied α .30 is .69/2.35 = .294 from the reported coefficients
   (data, not formalised).
15. **(4.3)–(4.5), (4.7), MS pp. 134–135.** Printed: with
   `Y = A L^α` (Z = 1), (4.1), (4.2): `Ȧ = λφ^{1/(1−α)} A`, `A(t) = e^{λφ^{1/(1−α)}t}A(0)`,
   `Y = φ^{α/(1−α)} A`, and with (4.6) `A(t) = 1/(A(0)^{−1} − λφ^{1/(1−α)}t)`. True: the printed
   technology gives `L = (φA)^{1/(1−α)}`, so `Ȧ = λφ^{1/(1−α)} A^{1/(1−α)}`, which explodes at a
   finite date (no path on `[0,∞)` exists at all); with (4.6) `Ȧ = λφ^{1/(1−α)} A^{(2−α)/(1−α)}`.
   The printed formulas hold for `Y = (AZ)^{1−α}L^α`. Lean: corrected `equation_4_3`,
   `equation_4_4`, `equation_4_4_exists`, `equation_4_5`, `equation_4_7`, `equation_4_7_exists`;
   counterexamples `equation_4_3_printed_false`, `equation_4_5_printed_false` (α = 1/2, φ = 1,
   A = 2: L = 4), `equation_4_4_printed_false` (no global path), `equation_4_7_printed_false`
   (α = 1/2, φ = λ = 1, A(0) = 2: at t = 1/16 the path is √8, (4.7) gives 16/7); printed
   dynamics `simonKremer_printed_reduction`, `simonKremer_printed_blowup`.
16. **p. 135, misprint.** "grows at the constant level" should be
   "rate". Lean: `equation_4_5` (growth rate `λφ^{1/(1−α)}`).

## Proposition 3.2: method

The proof uses a Lyapunov function of max type, `max(|log(k/k*)|, |log(h/h*)|)`, and needs no
monotone-systems library. If `k/k*` is the larger ratio and `k/k* ≥ e^ε`, then raising `h` to
`(k/k*) h*` and scaling by constant returns gives
`d/dt log k = s_k f(k,h)/k − a ≤ s_k F(k*, h*, e^{−ε})/k* − a < 0` (strict monotonicity in `X = AL`).
The same holds for `h` and for the smaller ratio. A barrier principle for `max(p, q)`, built on
Mathlib's `image_le_of_liminf_slope_right_lt_deriv_boundary'`, turns this into explicit envelopes
`ε + R e^{−λt}`. Only strict monotonicity in each input and constant returns are used. Concavity,
Inada and `δ_k = δ_h` are not needed. The Cobb–Douglas fallback was not required.

## Not formalised and limitations

* (3.3)–(3.4), (3.12), points (3)–(5), all Ch 4 empirical sections: not formalised (definitions,
  approximations without a precise claim, or empirical/narrative).
* The "Taylor expansion" claims are formalised as derivatives (first-order expansions);
  `equation_3_8_coefficient` assumes the growth term is a differentiable function `Φ` of the
  log-income gap (shown to exist and match for Cobb–Douglas, `example_3_1_exact`,
  `example_3_1_coefficient`); for a general `f` the existence of `Φ` (inverse function theorem
  for `u ↦ log f(e^u)`) is not proved.
* Exercise 3.1 is formalised for Hicks-neutral `F = A L f(K/L)` with true TFP growth
  `log(A₁/A₀)` and log growth rates; competitive shares are taken as `ε_f(k)` and `1 − ε_f(k)`
  (Ch 2 (2.14)). The concrete technology is shown to satisfy `IntensiveTechnology`, not the
  three-input `assumption_1`/`assumption_2` structures.
* Ex 4.3(2) uses the corrected technology (the printed one is also covered by the general
  `simonKremerModel` with `θ = 1`, but not stated separately).
* `exercise_3_4` and `example_3_1_halving` use `β = (1−1/3)(0.08) = 4/75` exactly, not 0.054.
- (3.16)–(3.17): the implicit-function-theorem derivation of the slopes is not formalised. Their signs and
  their comparison are proved for the expressions the book writes.
- Exercise 3.11 (2), (3) and all econometric bias statements of §3.4.3 and §3.6.1: not formalised (no
  estimator or probability model is specified in the text).
- (3.27), (3.30), (3.31): definitions or assumed equilibrium conditions with nothing to derive.
- Not formalised (data, tables, figures): Tables 3.1–3.2, Figs. 3.1–3.8, the PIM capital series,
  Mincer estimates, Trefler's estimates.
- Scratch files `scripts/verify.py`, `UNLICENSE`, `proof-manifest.json` and `verification/` were added to
  this scratch copy only, to run the verifier. The manifest's module order is the import order:
  AugmentedSolow, AugmentedStability, AugmentedCobbDouglas, DevelopmentAccounting, TreflerHOV.
