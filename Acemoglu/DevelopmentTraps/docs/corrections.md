# Corrections and departures: Acemoglu Chapter 21

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 21, "Structural Transformations and Market Failures in
Development", MS pp. 849–923. Pages are the manuscript's printed pages ("MS p."). Lean names are
relative to `Acemoglu.DevelopmentTraps`; names from other projects are qualified. Every book item is
located in the [source map](source-map.md).

## Corrections

1. **p. 863, `V^U`.** Printed `V^U = ½(1−α)²U^{−2α}η₀⁻¹`. True: `V^U = w_U²/(2η₀) − w_U` (the `−y`
   from `y(n−1)` is dropped). Lean: `section_21_2_2_VU`; counterexample
   `section_21_2_2_VU_printed_false` (at `U = 1`).
2. **p. 863, `V^S`.** Printed `X/(2η₁)`; true `X(1/(2η₁) − 1)`. Lean: `section_21_2_2_VS`,
   `section_21_2_2_VS_printed_false`.
3. **p. 864, strict condition and (21.20).** Printed `X(0)η₁⁻¹ < (1−α)²(L*)^{−2α}η₀⁻¹` (i.e.
   `X(0)/η₁ < η₀`). With the true values, `V^U ≥ −η₀/2` for all `U` with equality only at `L*`, so
   the correct pure-Malthus condition is `X(0)(1/(2η₁) − 1) < −η₀/2`; it implies `V^S < V^U` at
   every population, not only along the path (`equation_21_20`), and it is sharp
   (`equation_21_20_sharp`). Counterexample to the printed version (α=½, η₀=1, η₁=2, X(0)=3/5;
   `X(0)η₁ > η₀` holds): `equation_21_20_printed_false` (also refutes the printed strict condition
   with `L(1) = 100/441`).
4. **p. 864, (21.21) second line.** Printed `u^{1/(1+α)}(1−α)^{2/(1+α)}η₀^{−1/(1+α)}L^{1/(1+α)}`;
   true exponent on `(1−α)` is `1/(1+α)`. Lean: `equation_21_21`, `equation_21_21_book_form`;
   counterexample `equation_21_21_printed_false`.
5. **p. 864, (21.21)–(21.22) first lines.** Printed `u(n^U − 1)L`, `(1 − u)(n^S − 1)L`; with (21.8)
   they must be `u n^U L`, `(1 − u)n^S L` (the printed lines lose `L(t)` in total and contradict the
   second lines). Lean: `section_21_2_2_first_lines_printed_false`, `equation_21_22`,
   `equation_21_22_printed_false`, `equation_21_21`.
6. **p. 864, (21.23).** Printed factor `(1−α)^{2(1−α)/(1+α)}`; with the book's indifference and the
   corrected (21.21) it is `(1−α)^{2/(1+α)}` (`equation_21_23_book_indifference`, counterexample
   `equation_21_23_printed_false`). With the corrected values the condition is `X(1/(2η₁) − 1) =
   ŷ²/(2η₀) − ŷ`, `ŷ = (1−α)^{1/(1+α)}(η₀/(uL))^{α/(1+α)}` (`equation_21_23`).
7. **p. 861, "this maximization problem immediately gives `c(t) = w(t)`".** The bracket's maximum
   over `n` is `y²/(2η₀) − y`, negative whenever `y < 2η₀`; then `c^β·bracket` is maximised at `c =
   0`, not `c = w`. At the steady state `y = c* = η₀`, so the claimed choice is not optimal there.
   True: `c = w` is optimal when `y > 2η₀` (`section_21_2_1_consumption`). Counterexample:
   `section_21_2_1_consumption_printed_false`. The law of motion (21.10) uses only the `n`-FOC,
   which is valid for any `c > 0`, so (21.10)–(21.11) are unaffected; the same caveat applies to
   (21.13) in §21.2.2 (both `V`'s are negative near `L*`). One may instead read the model as if
   consumption were fixed at `w`; then only the fertility FOC matters.
8. **p. 855, stray `q`.** Printed: those with `l < W*/q(1−α)K^α` choose the safe project; true
   cutoff `W*/((1−α)K^α)`. Lean: `section_21_1_cutoff_printed_false` (for `q < 1`, `l = W*/w` is
   below the printed cutoff but joins).
9. **Ex 21.2(1).** Printed: capital grows "when `K(t) > K̄`". True: grows for all `0 < K(t) < K̄`
   (`exercise_21_2_1`); printed false for `μ = δ₁`, α=½, β=1, q=1, Q=4, ξ=1 (capital shrinks for
   every `K > 1`): `exercise_21_2_1_printed_false`.
10. **Ex 21.2(3).** Printed: with a unique steady state, `K(t+1) > K(t)` whenever `K(t) > K*`. True:
    grows iff `K(t) < K*`, falls iff `K(t) > K*` (`exercise_21_2_3`, under the sufficient condition
    `w(K_Q) l̄ < W*`); printed refuted by `exercise_21_2_3_printed_false`.
11. **Ex 21.3.** Printed `L(t+1) = ε(t)(n(t+1) − 1)L(t)`, inconsistent with (21.8); formalised with
    `ε(t) n(t+1) L(t)`. Lean: `exercise_21_3_printed_false` (with `ε ≡ 1` the printed law is not
    (21.8)), `exercise_21_3_law`.
12. **p. 866**, rural output: printed `Y^A(t) = B^A L^R(0)`; true `Y^A(t) = B^A L^R(t)`. Misprint,
    no Lean
   statement
13. **p. 868, (21.26)**: printed `L̇^R(t) ∈ [0, −μL^R(t)]` at wage equality; for `μ, L^R > 0` this
   interval is empty, so the inclusion as printed has no solution there. True: `[−μL^R, 0]`.
   Corrected: `surplusLabourMigration`, `equation_21_26_rate`; counterexample
   `equation_21_26_printed_empty`.
14. **p. 873**, `L^U = φ(X/(B^A+ξ))`: the interior condition fails once `Xφ̃(1) > B^A + ξ`; true
   `L^U = min{φ(X/(B^A+ξ)), 1}` (equilibrium with a corner). Corrected: `communityEnfEqm`,
   `section_21_3_2_eqm_existsUnique`, `section_21_3_2_sqrt_eqm`; counterexample
   `section_21_3_2_printed_false`
15. **p. 872**, "may even lead to a development trap": in the stated model (Inada, `φ̃ > 0`) `Ẋ >
    0`,
   `X → ∞` and the economy is fully urban in finite time. Corrected: `section_21_3_2_no_trap`;
   refutation `section_21_3_2_trap_printed_false`
16. **p. 875**, two-point solution "if `A_{h̄}` is sufficiently high and `A_0 > 0`": false; the
    two-point
   allocation is optimal iff the chord condition `A_h ≤ A_0 + (h/h̄)(A_{h̄} − A_0)` holds (for `0 <
   H < h̄L`). Corrected: `section_21_3_3_twoPoint_optimal_iff`, `exercise_21_6_3`; counterexample
   `section_21_3_3_printed_false` (`A_h = 1 + c√h`, every `c > 0`)
17. **p. 875**, (21.30) over densities `L(h)`: the optimum needs point masses; under the strict
    chord
   condition every density allocation is strictly below the two-point value. Lean: problem posed
   over finite measures; `section_21_3_3_density_lt`, `section_21_3_3_density_not_attained`. That
   the supremum over densities equals the two-point value (approximation) is not formalised.
18. **p. 879**, "as long as `γ > 1 + g`, (21.38) implies `a(t)` converges to 1": false (expanding
    map,
   divergence). True: for `0 ≤ γ < 1+g`, `a(t) → η/(1+g−γ)`, which is `1` iff `γ = γ̄` under
   (21.36). Corrected: `equation_21_38_tendsto`, `equation_21_38_limit_one`; divergence
   `equation_21_38_diverges`; counterexample `equation_21_38_printed_false`
19. **p. 879**, "the second part, … that `γ̄ > γ`, builds in … experienced entrepreneurs are better
    at
   imitation": should read `η̄ > η`. Wording misprint, no Lean statement
20. **p. 880, (21.41)**: `â ∈ (0,1)` needs `η̄ − η < γ̄ − γ`, not implied by (21.36), (21.40).
   Corrected: `equation_21_41_mem`; counterexample `equation_21_41_printed_false` (`â = 8`). The
   same condition is equivalent to `a_trap < 1` (`section_21_4_atrap_lt_one`); without it the
   imitation regime would push `a` above the frontier
21. **pp. 883–885**, sclerotic vs trap configurations: convergence to the frontier in configuration
    (3) needs `a_r(δ) < a_trap`; the boundary case `a_r = a_trap` is already a trap (the path
    converges to `a_trap` without reaching `a_r`). Lean: `section_21_4_sclerotic` (hypothesis `a_r <
    a_trap`), `section_21_4_threshold_trap` (hypothesis `a_trap ≤ a_r`).
22. **p. 903, Bénabou limit.** Printed: as `σ → -∞`, `H = maxᵢ hᵢ`. True:
   the exponent `(σ-1)/σ → 1`, so `H` tends to the mean (two-point `{1,2}`: `3/2`); the maximum is
   the limit `σ → 0⁻` (`ρ → +∞`). Lean: corrected `section_21_6_3_sigma_zero_left`,
   `section_21_6_3_two_point_sigma_bot`; counterexamples `section_21_6_3_sigma_bot_printed_false`,
   `section_21_6_3_two_point_printed_false`.
23. **p. 900, Galor–Zeira steady states.** Printed: `x*`
   "will exist when `i` is large enough" (and with it the two stable steady states). True: one needs
   `δ(1+r) < 1 < δ(1+i)`, `x̄_U < f` and `x̄_S > h`; the last is equivalent to `δw_s > h` and does
   not depend on `i`, and given these `f < x* < h` follows. Lean: `section_21_6_2_steady_states`
   (`GalorZeiraParams`, instance `galorZeira_params_instance`), `galorZeira_xS_gt_h_iff`;
   counterexample `section_21_6_2_large_i_printed_false` (`δ = 1/2, r = 0, w_u = 1, w_s = 15, h =
   10` satisfy (21.55), yet no `x ≥ h` is a steady state for any `i > 0`).
24. **p. 909, `f/k > f_k`** Printed: strict concavity in `k` gives
   `f(k,x)/k > f_k(k,x)` for all `k, x`. True with `f(0,x) ≥ 0`. Lean:
   `section_21_7_average_product`; counterexample `section_21_7_average_product_printed_false` (`f =
   √k - 1` at `k = 1`).
25. **p. 906, `m̂∞`** Printed `s²` (twice) for
   `ω²`. Lean: corrected `benabou_intMeanInf`, limit `section_21_6_3_mean_limits`. (No refutation:
   `s` is undefined.)
26. **Ex 21.12(2), p. 919.** Printed: borrowing `x - h` and `i(x - h) = r + M/(x - h)`. The loan is
   `h - x > 0`; true `i = r + M/(h - x)`. Lean: `exercise_21_12_2`.
27. **Ex 21.19(1), p. 923.** Cites (21.66) for the `k̇/k = 0` locus;
   it is (21.67). Lean: `exercise_21_19_1` (stated for (21.67)).
28. **p. 905, one-step comparison (missing hypotheses).** `m̂_{t+1} < m_{t+1}` and
   `Δ̂²_{t+1} < Δ²_{t+1}` need `0 < ε < 1` (for `ε < 0` the sign flips), `β > 0`, `Δ_t² > 0`. Lean:
   `section_21_6_3_one_step`.
29. **§21.6.1, p. 896 (boundary).** The text assigns `h(0) < (δA)⁻¹` and `h(0) > (δA)⁻¹`; at
   equality `e = 1` and the dynasty goes to `h*`. Lean: `section_21_6_1_high_basin` uses `≥`.
30. **Ex 21.13(7)–(8) (missing hypotheses).** Uniqueness of the market-clearing wage needs positive
   labour demand in (7) and `G_t(w*) > 0` in (8) (otherwise every `v < 1`, resp. `v ∈ (v̄, ṽ)`, also
   clears). Lean: `exercise_21_13_7`, `exercise_21_13_8`.
31. **p. 909, Figure 21.10 (hypotheses added, not an error).** Global stability with `f_x ≡ 0` is
    proved under uniform mean reversion `(g(k,x)-g(k,y))(x-y) ≤ -c(x-y)²` and `g` Lipschitz in `k`
    (the text has only `g_x < 0 < g_k`). Lean: `section_21_7_global_stability_fx_zero`.
32. **p. 910 remark.** "both the low and the high steady states are typically locally stable":
    consecutive crossings of two upward-sloping loci alternate the sign of the Jacobian determinant,
    so this needs an unstable middle steady state (three crossings, as drawn in Figure 21.11). With
    two crossings one is a saddle: `exercise_21_19_4`.

## Not formalised and limitations

* Ex 21.1 is done for a two-point risky return only (zero w.p. `p`, `Q/(1−p)` otherwise). Not done:
  general distributions, and the effect on the aggregate map (21.5) — with portfolio splitting the
  nonparticipants' aggregate return is the mean `q + θ*(Q−q)`, above their certainty equivalent, so
  the upward jump at `W*` used in `section_21_1_next_strictMono` is no longer guaranteed.
* Ex 21.2(3): one sufficient condition (no participation even at the all-`Q` Solow steady state).
  The alternative "full participation already at `K_q`" condition needs a concavity argument for
  `sQ(w(K) − ξ) − K` and was not done.
* Ex 21.3: no invariant-distribution result (the exercise asks to "plot" and "analyse"); the
  formalised content is the AR(1) form, the invariant band and the geometric bound.
* §21.2.2 transition dynamics after skills start (convergence of growth to `η₁⁻¹`): not formalised
  (informal in the book).
* Kuznets points (3)–(4): informal.
- Existence of solutions of the non-autonomous equation (21.27) and of the differential inclusion
  (21.26) (Filippov solutions) is not proved; the transitional-case theorems take a solution as a
  hypothesis in general. Non-vacuity is shown for the convergence theorem (Solow path, `ε = 0`), for
  the plateau theorem (explicit `ν`) and for case 1 with the book's `ε = μν(t)`, `ν` from `L^R =
  (3/4)e^{−t}` (`section_21_3_1_case_one_instance`: explicit Cobb–Douglas solution `x(t) =
  e^{−t/2}(1/4 + ½∫₀ᵗ e^{τ/2}√(1 − (3/4)e^{−τ}) dτ)`, `k = x²/L^U`; all case-1 hypotheses met).
- The S-shape of Figure 21.3 and Exercise 21.5 (welfare-optimal `ξ`) are not formalised.
- Necessity of (21.31) for general optimal measures (concave-envelope strong duality) is not
  formalised; necessity is proved for the two-point solution.
- `a_r(δ)` in configurations (2)–(4) is a free threshold (the text cites AAZ 2006 for it).
- §21.3.2 pathwise comparison in `ξ` assumes the low-`ξ` employment map is continuous (shown for the
  `φ̃(L) = L^{−1/2}` example), not derived from continuity of `φ̃` in general.
- **Global stability for planar cooperative systems** (§21.7, Figure 21.12; Ex 21.19(3) second
  part): closed in Phase 2. `unifiedTrap_CooperativeConvergence` (Hirsch's theorem for planar
  cooperative systems: every orbit staying in a compact subset of the domain converges to an
  equilibrium) is proved exactly as stated, `unifiedTrap_CooperativeConvergence_holds`, and
  `exercise_21_19_3_global_unconditional` is the unconditional global-stability result. The `C¹`
  hypotheses suffice: by the chain rule the velocity `(k̇, ẋ)` solves the linear cooperative
  variational system, whose closed positive and negative quadrants are forward invariant
  (Gronwall), so each coordinate is eventually monotone.
- Ex 21.11(2): ergodicity/probability-one claim (only the deterministic core is proved).
- Ex 21.13(11): output comparison of the two steady states (needs the distribution dynamics).
- Ex 21.18(1), (3)–(5): Nash-bargaining derivation and the two-group `φ(t)` dynamics; in (2) the
  no-firing threshold `η*` is assumed.
- Ex 21.10(2),(4), 21.12(4), 21.13(3),(12), 21.14 (explanation), 21.18(6): discussion only.


