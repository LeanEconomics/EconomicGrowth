# Corrections and departures: Acemoglu Chapter 22

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 22, "Institutions, Political Economy and Growth", MS pp.
931–1021. Pages are the manuscript's printed pages ("MS p."). Lean names are relative to
`Acemoglu.PoliticalEconomy`; names from other projects are qualified. Every book item is located in
the [source map](source-map.md).

## Corrections

1. **Wage timing, (22.21)–(22.22), Prop 22.3, MS p. 952.** Printed: wage
   `(1−α)/α·(β(1−τ))^{1/(1−α)}A` (min over groups). True: at the production date the market-clearing
   wage is the net revenue per worker `π = (1−α)/(αβ)·(β(1−τ))^{1/(1−α)}A`; the printed value is
   `β·π` and clears no market under Condition 22.1. Lean: `proposition_22_3`, `elite_netRev_eq`;
   refutation `equation_22_22_printed_false`. With consistent timing the `β`'s cancel in (22.24) and
   (22.29) is right (`elite_tauCOM_eq`).
2. **Prop 22.6 / Ex 22.6, MS p. 955: the elite do tax themselves.** Printed: the unique MPE has `τ^m
   = τ^COM` (and, by the text, `τ^e = 0`). False when the elite choose `τ^e` too: taxing their own
   output can push their net revenue below the middle class's; the wage then falls to `π^e` and the
   elite collect revenue from both sectors. Instance `α = β = 1/2, φ = 1, θ^e = 4/5, θ^m = 3/10, L̄
   = 1, A^e = 1/5, A^m = 1` (Condition 22.1 and (22.27) hold, `τ^COM = 5/6`): `(τ^e, τ^m) = (1/2,
   1/2)` gives `11/80 > 29/240`. Lean: refutation `proposition_22_6_printed_false`; corrected
   `proposition_22_6` with `τ^e = 0` imposed (where (22.27) does suffice, including that `τ^COM`
   lies in the regime the book assumes).
3. **Prop 22.6 with a binding cap, MS p. 955.** Printed: `τ^m = min(τ^COM, τ̄)`. False for `τ̄ <
   τ^COM` even with `τ^e = 0`: the cap may keep the middle class more productive, and then the
   elite's problem is the pure revenue problem with optimum `min(1 − α, τ̄)`. Instance `α = β = 1/2,
   φ = 1/16, θ^e = 1/2, θ^m = 3/4, L̄ = 1, A^e = 1/16, A^m = 1, τ̄ = 7/10` (`τ^COM = 17/18`): `τ^m =
   1/2` gives `3/128 > 189/9600`. Lean: `proposition_22_6_printed_false_cap`; corrected
   `proposition_22_6` assumes `τ^COM ≤ τ̄`.
4. **"Strictly concave" program, Prop 22.4 discussion and Ex 22.4, MS pp. 953, 1014.** The revenue
   `τ(1 − τ)^{α/(1−α)}` is concave only on `[0, 2(1 − α)]`; for `α > 1/2` it is not concave on `[0,
   1]` (`α = 3/4`: `τ(1−τ)³`). The result needs only strict monotonicity on `[0, 1 − α]`. Lean:
   `exercise_22_4_printed_false`; `taxGrowth_G_strictMonoOn`, `taxGrowth_laffer_lt`.
5. **Prop 22.9, MS p. 961: hypothesis.** Printed "Condition 22.1 holds"; the derivation (zero wages,
   (22.31)–(22.32)) is the case where it fails. Lean: `proposition_22_9` is stated for the zero-wage
   holdup game (and is an iff). No refutation of the printed version (it would need the factor-price
   model with holdup).
6. **`dA^m/dτ^m`, MS p. 963.** Printed `−β^{1/(1−α)}(1−τ)^{α/(1−α)}/((1−β)αΓ'')`; true
   `−(1−αβ)L̄β^{1/(1−α)}(1−τ)^{α/(1−α)}/((1−β)αβ(1−α)Γ'')` (missing factor `(1−αβ)L̄/(β(1−α))`).
   Lean: `elite_tech_dA`; refutation `elite_tech_dA_printed_false` (`Γ = A²/2`, `α = β = 1/2`, `L̄ =
   1`: `−3` vs `−1`). Also `Γ` convex is not enough: the Lean version assumes the FOC solution
   `A(τ)` is differentiable and `Γ'' > 0` at it.
7. **Prop 22.11, MS p. 964: garbled hypothesis.** "and that 1." read as `τ̄ = 1`
   (`proposition_22_11` works on `[0, 1]`).
8. **Prop 22.1, MS p. 945: needs `τ(s) < 1`** (at `τ = 1` (22.10) has no solution). Lean:
   `proposition_22_1` assumes it.
9. **Prop 22.2, MS p. 948: "unique" equilibrium.** requires a unique global maximiser of the
   revenue; the text itself notes (22.16) can have several roots and picks "the global maximum",
   which need not be unique. Lean: `proposition_22_2_spe` proves "SPE ⇔ a maximiser after every
   history" in general and uniqueness under a unique maximiser (holds in the Cobb–Douglas case,
   `proposition_22_2_cd`). No counterexample technology constructed.
10. **Ex 22.2 is degenerate with linear utility.** With the Romer externality the private return is
    constant, so the entrepreneurs' investment problem is linear (unbounded, zero, or
    indeterminate): `exercise_22_2_linear`. The growth claim is proved for CRRA utility
    (`exercise_22_2_growth`).
11. **MS p. 974, envelope condition for `W₁`.** Printed: `W₁(k,τ) = τf'(k)U'(τf(k)) +
    βW₂(κ(k,τ,τ'),τ')κ₁(k,τ,τ')`
   (and `W₂ = f(k)U'(τf(k)) + βW₁(κ,τ')κ₂`). True: the continuation `W(κ(k,τ,τ'), τ')` depends on
   `k` and on `τ` only through its first argument, so both continuation terms carry `W₁`: `W₁ =
   τf'U' + βW₁(κ,τ')κ₁` (the `W₂` formula is right). Corrected: `equation_22_38_envelope_k`,
   `equation_22_38_envelope_tau`. Counterexample: `equation_22_38_envelope_printed_false` (`U(c) = c
   − c²/4`, `f(k) = k`, `κ = k`, `β = 1/2`, `W(k,τ) = U(τk) + U(k)` solves (22.38) on `[0,1]²`,
   `persistence_Wex_bellman`; at `k = τ = 1/2` the derivative is `19/16`, the printed formula gives
   `5/8`).
12. **MS pp. 974–975, combined condition.** Printed: `[f(κ) + τ'f'(κ)κ₃]U'(τf(k)) + βW₃(·)[κ₂ +
    κ₁κ₃] = 0`.
   True: `[f(k₁) + τ'f'(k₁)κ₃]U'(τ'f(k₁)) + βW₁(k₂,τ'')[κ₂(k₁,τ',τ'') + κ₁(k₁,τ',τ'')κ₃(k,τ,τ')] =
   0` with `k₁ = κ(k,τ,τ')`, `k₂ = κ(k₁,τ',τ'')`: `W₃` → `W₁` and also the marginal utility is at
   next period's consumption `τ'f(k₁)`, not `τf(k)` Lean: `equation_22_38_euler`. `W₃` is not a
   statement, so no counterexample.
13. **Props 22.18–22.19, missing hypotheses.** (a) `κ` and `P` must be continuous
   (the book says "for any"); (b) uniqueness of `k'` needs `U` increasing and strictly concave and
   `f` concave, and then `k'` depends on all of `(k_i, k, τ, τ')`; (c) "differentiable in the
   interior of its domain" in all arguments is not available: `V` depends on `(k, τ, τ')` through
   `κ` and `P`, which are only continuous. Proved: `proposition_22_18`, `proposition_22_18_policy`,
   `proposition_22_19` with (a)–(b); differentiability not proved; no counterexample built. (d) For
   Prop 22.19 `U` must be finite at `0` (`τ = 0` gives `U(0)`), which rules out `ln`. Departure: `U`
   is taken continuous on all of `ℝ` and `k' ∈ [0, k̄]` is not restricted to keep consumption
   nonnegative.
14. **Prop 22.14 (p. 966), definition of `τ^TA`.** The statement refers to `τ^TA` "defined in
    Proposition 22.11",
   which is defined there for the pure revenue-extraction case (Condition 22.1 failing), whereas
   Prop 22.14 assumes Condition 22.1 holds. Read `τ^TA` as the maximiser of the elite's committed
   payoff with technology responding to the anticipated tax. `proposition_22_14` takes it as such a
   maximiser; `proposition_22_14_instance` gives a concrete case (pure revenue extraction, quadratic
   adoption cost: `τ^TA = (1−α)/2`).
15. **Prop 22.17 (p. 968), strict preference.** "The elite prefer `g = 0`" needs `V^e(M) < V^e(E)`.
    The text
   gets that from Exercise 22.7. With `φ = 0` and zero wages, though, a middle class in power gains
   nothing by taxing the elite, so `V^e(M) = V^e(E)` is possible, and then the elite are
   indifferent. True as stated with the hypothesis `V^e(M)(1−β) < π` (equivalent to `V^e(M) <
   V^e(E)`, `commitment_VE_gt_iff`); without it the preference is weak. Lean: `proposition_22_17`.
16. **Prop 22.13 and Prop 22.6 timing.** With production-date timing the
   elite's objective is `commitment_eliteCOM` and its peak is exactly `κ/(1+κ)` with `κ` as in
   (22.29) (`commitment_kappa_eq_book`); the literal printed (22.24) would not give (22.29).
17. **Prop 22.22 (p. 998), ordering of voters.** Definition 22.3 needs an order on voters; single
    crossing holds
   when voters are ordered by decreasing productivity (`α_i = −A_i`; less productive voters prefer
   higher taxes). With `α_i = A_i` it is the reverse implication. Lean: `proposition_22_22`. Not a
   falsehood, only a missing specification.
18. **Prop 22.23 proof (p. 999), comparative statics.** The proof applies the implicit function
    theorem "since
   the derivative of (22.55) is negative at a global maximum"; at a global maximum the second
   derivative is only `≤ 0`, so the IFT step can fail. The claim is still true: monotone comparative
   statics (single crossing) gives `τ^m(A₂) ≤ τ^m(A₁)` and the first-order condition rules out
   equality. Lean: `proposition_22_23` part (4).
19. **§22.8, p. 1004, use of Theorems 6.3–6.6.** The elite's payoff is
   unbounded below in `A(t+1)`, but the maximisation in (22.63) does not depend on the state, so `V
   − T` is constant and the Bellman equation has a unique solution without boundedness:
   `stateCapacity_bellman_unique`.
20. **Exercise 22.34 misprints**: the middle-class income should satisfy `y_m > y_p` and the rich
    `y_r > y_m`. The examples in `exercise_22_34_1`, `exercise_22_34_2` use `y_p < y_m < y_r`.
21. **Exercise 22.33(1)**: `Ṽ` is not necessarily quasi-concave, but with Cobb–Douglas `f` it is
    quasi-concave in every case checked numerically; the counterexample needs an output elasticity
    that varies, here `f(k) = k^{1/12} + (3/2)k^{11/12}`.
22. **Ex 22.19 (p. 1015).** Printed: every reflexive, complete, transitive preference has a real
    utility
   representation. False for uncountable `P`: the lexicographic order on `[0,1]²`. True for
   countable (and finite) `P`. Lean: `exercise_22_19`, `exercise_22_19_finite`; counterexample
   `exercise_22_19_printed_false`.
23. **Theorem 22.1 (p. 979), missing hypothesis.** Printed without a lower bound on `|P|`. With two
   policies and three voters majority rule is transitive, weakly Paretian, IIA and not dictatorial.
   Corrected `theorem_22_1` assumes three distinct policies; counterexample
   `theorem_22_1_printed_false`. Finiteness of `H` (assumed in §22.6.1) is also needed:
   `theorem_22_1_infinite_society` (free ultrafilter rule on `ℕ`).
24. **Thm 22.1 proof, Step 1 (p. 979).** Printed conclusion: a strongly decisive `J` is "dictatorial
    (and
   hence decisive for all p, p′ and all ρ)" in the weak sense of p. 978. False for `|J| ≥ 2`
   (dictatorship of individual 0, `J = H`: individual 0 indifferent, individual 1 strict, society
   indifferent). True conclusion: strongly decisive between every pair and completely decisive
   (unanimous strict preference of `J` is a strict social preference). Lean: `theorem_22_1_step_1`;
   counterexample `theorem_22_1_step_1_printed_false`. Also its last line "`p₄ ≻ᵢ p₃` for all `i ∈
   J`" should read `p₄ ≻_S p₃`
25. **Thm 22.1 proof, Step 2 (p. 980).** The profile has `p₃ ≿ⱼ p₁ ≻ⱼ p₂` for `j ∈ D \ {i}`; to
   conclude that `{i}` is strongly decisive between `p₁` and `p₃` the members of `D \ {i}` must
   strictly prefer `p₃` to `p₁` (use `p₃ ≻ⱼ p₁ ≻ⱼ p₂`). Proof gap only; Lean: `theorem_22_1_step_2`
   (MWG's proof).
26. **Thm 22.2 proof (p. 983).** Printed coalition "individuals with `pₘ < p(αᵢ)`" is a minority
    when bliss
   points are distinct; it must be `p(αᵢ) ≥ pₘ`. Lean: `theorem_22_2`; counterexample
   `theorem_22_2_proof_printed_false`.
27. **Ex 22.22(2) (p. 1017).** Printed: "the unique subgame perfect Nash equilibrium implements the
   median bliss point". False: unanimous votes make nobody pivotal, so every policy is an SPNE
   outcome (e.g. outcome `c` in Example 22.2's game). True with stagewise weakly undominated
   (sophisticated) votes. Lean: `exercise_22_22_2` (any `M`, any odd `H`), `exercise_22_22_1` (the
   undominated profile is unique); counterexample `exercise_22_22_2_printed_false`,
   `exercise_22_22_1_all_outcomes`.
28. **Theorem 22.4 (p. 986).** Printed without `H` odd ("the median-ranked bliss point"). With two
    voters
   with bliss points `0`, `1` every pair of platforms ties and `(0, 1)` is an equilibrium. Lean:
   `theorem_22_4` (H odd); counterexample `theorem_22_4_printed_false`.
29. **p. 987, misprint.** "no pure strategy equilibrium [with cycling] … Exercise 22.27": Ex 22.27
    is the proof of
   Theorem 22.6. The claim itself: `downs_no_nash_of_cycle`, `downs_condorcet_no_nash`.
30. **Example 22.4 (p. 988).** With the printed order `a > b > c` and voters `1 < 2 < 3` the profile
    is not
   single crossing; it is for `a < b < c`. Lean: `example_22_4`; counterexample
   `example_22_4_printed_false`.
31. **Theorem 22.5 (p. 988).** Missing `H` odd (two voters, bliss `0`, `1`: single crossing, both
    median, no Condorcet winner) and implicitly that voters with equal `α` have equal preferences
    (the book's `U(p; αᵢ)`); proof transfers `pₘ ≻ p′` (`p′ > pₘ`) to `αᵢ > αₘ` but Definition 22.3
    gives `αᵢ < αₘ`. Lean: `theorem_22_5` (H odd, `hsame`); counterexample
    `theorem_22_5_printed_false`. Theorem 22.6 inherits the hypotheses: `theorem_22_6`.
32. **Ex 22.28 (pp. 1017–1018).** Needs `H` odd as well. Lean: `exercise_22_28`; counterexample
    `exercise_22_28_printed_false`.
33. **Theorem 22.7 (p. 991).** Printed: the symmetric equilibrium policy maximises (22.46). The
    derivation only gives the FOC (22.45) at an interior point (`equation_22_45`,
    `equation_22_46_foc`); maximisation needs concavity of `∑ χ λ U` (`theorem_22_7`). As printed
    false: `P = {0, 1}`, two groups (shares 1/3, 2/3), `U₁ = (12/5)p`, `U₂ = −(3/4)p`, smooth CDF
    `H₀(x) = (1 + x/√(1+x²))/2`: `0` is a symmetric equilibrium but (22.46) is larger at `1`
    (`theorem_22_7_printed_false`).
34. **Ex 22.30(1) (p. 1018).** "Jacobian matrix of `U^g`" means the Hessian `D²U^g`. Lean:
    `exercise_22_30_1` (stated as the quadratic form along every direction).
35. **Ex 22.30(3) (p. 1018).** "the sufficient condition … can only be satisfied if all `H^g` are
    uniform": requiring both parties' objectives to be concave for all concave `U` forces `H`
    concave and convex (`exercise_22_30_3`), which no CDF on `(−∞, ∞)` is
    (`exercise_22_30_3_no_cdf`; the book's `H^g` are defined on `(−∞, ∞)`), so the claim is vacuous
    as stated; on a bounded range of utility differences an affine (uniform) `H` works
    (`exercise_22_30_3_uniform`). With only party A's objective, any concave nondecreasing `H` on
    the range would do, so "only uniform" needs both parties.
36. **Proposition 22.20 (p. 993).** Stated as "if"; the proof sketch argues necessity. Both:
    sufficiency of (2)–(4) for any subgame-optimal politician strategy picking `p*`
    (`proposition_22_20`; condition (2) is then implied, and the upper bound `γ̂ ≤ U` of (1) is not
    needed); necessity of (2) and (3) (`proposition_22_20_necessary`, the book's deviation with `c₁`
    = indicator of `p̂`, valid when the strategy space is all non-negative schedules — with the
    bound `γ ≤ U` of (1) the book's `γ̃` may be infeasible); necessity of (4) not formalised.
    Non-vacuity: `proposition_22_20_nonvacuous`.
37. **p. 995, "p* = argmax ∑ λ U + a ∑ λ U".** With differentiable schedules the FOCs give only a
    critical point (`equation_22_49_critical`); argmax holds for truthful schedules
    (`equation_22_49_truthful`). No Lean counterexample to the argmax claim was constructed
    (non-truthful equilibria can be inefficient in menu auctions, but no explicit instance was
    built).
38. **Ex 22.20(1) (pp. 1015–1016).** With individual 1's ranking fixed at `abc`, the claim that
    every Paretian IIA ordering is "either dictatorial or violates one of the axioms" is false: "`c`
    last, individual 2 ranks `a` vs `b`" and "`a` first, individual 2 ranks `b` vs `c`" are
    Paretian, IIA, transitive and not dictatorial (the domain is not unrestricted, so Arrow does not
    apply). Lean: `exercise_22_20_1` (exactly four rules), counterexample
    `exercise_22_20_1_printed_false`.

## Not formalised and limitations

- Ex 22.10 (replacement model, unique SPE): needs a game with policy-dependent discounting.
- Ex 22.2 MPE tax with a growing state (only the growth-reduction claim, under CRRA).
- No counterexample technology for non-unique revenue maximisers (correction 9).
- §22.3.2 treats `V^e(E)`, `V^e(M)` as given numbers in the FOC (as the book does); the fixed point
  with endogenous `η` is not formalised (Ex 22.7 uses a constant `η`).

- Prop 22.18 differentiability (correction 13(c)): not true in the generality stated; a
  Benveniste–Scheinkman argument in own capital would need differentiable `U`, `f` and an interior
  policy, and was not attempted.
- Prop 22.23 and Ex 22.35(4) are connected to §22.6 for a finite odd electorate (Phase 2:
  `proposition_22_23_medianVoter`, `proposition_22_23_medianVoter_cd`,
  `exercise_22_35_4_medianVoter`). The MPE is identified with the period-by-period Condorcet winner
  (the continuation value does not depend on the current vote), not built as a game object. For
  general `f`, unique ideal taxes are a hypothesis (Ex 22.33(1): `Ṽ` need not be quasi-concave);
  for Cobb–Douglas they are proved.
- Ex 22.31(1) comparative statics in `k` and `λ`, Ex 22.31(2)–(3), Ex 22.35(5), Ex 22.15(4):
  discursive or multidimensional voting; not formalised.
- (22.50) as a full recursive value function is not built; only its investment part (which is all
  that Props 22.21–22.23 use) is.
- Ex 22.18: guess-and-verify only (the Bellman equation is verified by the closed form, and the
  producers' rule satisfies the budget and Euler equation); uniqueness of the MPE among all policy
  rules is not proved (the log value function is unbounded, so the contraction argument does not
  apply).
- Ex 22.19 under continuity (Debreu): Kreps `OrthantRepresentation.proposition_1_15` exists in the
  source, but `ChoicePreferenceUtility.OrthantRepresentation` / `ContinuousPreference` are not built
  in the shared dependency tree, and building them would write under `.lake/packages/`; left out.
- Ex 22.26(2): only "no convergence" and one explicit non-convergent equilibrium `(1/8, 1/8, 3/4)`;
  the full set of pure equilibria (a large two-dimensional family numerically) is not characterised.
- Ex 22.26(4): mixed equilibrium not formalised.
- Prop 22.20: necessity of condition (4).
- (22.41)–(22.42) are model set-up, used only through (22.43)–(22.44).
- Ex 22.20(6), discussion after Theorem 22.1, footnote 4: narrative.



