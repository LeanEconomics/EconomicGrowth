# Corrections and departures: Acemoglu Appendix A

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Appendix Chapter A, "Odds and Ends in Real Analysis and Applications to
Optimization", MS pp. 1116–1159 ("MS p." = the manuscript's printed page). Lean names are relative to
`Acemoglu.RealAnalysis`. Every book item is located in the [source map](source-map.md).

## Corrections

Each entry gives the location, what is printed, what is true, and the Lean names of the corrected
theorem and of the counterexample to the printed statement.

1. **Thm A.9 (Weierstrass), p. 1131.** Printed: any `f : X → ℝ` attains max and min on a compact
   `X'`. True: needs `f` continuous (the proof uses Thm A.8) and `X'` nonempty. Corrected:
   `theorem_A_9_weierstrass`. Counterexamples: `theorem_A_9_printed_false` (`f(x) = x` for `x < 1`,
   `f(1) = 0` on `[0,1]`), `theorem_A_9_empty_false` (`X' = ∅`).
2. **Cor A.1, p. 1131.** Printed: continuous `f` on a topological space is bounded. False
   (`f(x) = x` on `ℝ`): `corollary_A_1_printed_false`. Corrected (compact `X`): `corollary_A_1`.
3. **Thm A.11(2), p. 1133 (and Ex A.21(1)).** Printed: `∫₀^∞ e^{-ρt} f_t(x_t) dt` continuous on
   `∏_{t} X_t` in the product topology. False: `X_t = [0,1]`, `f_t = id`, `ρ = 1`; the net `x_F`
   (finite `F`, `x_F = 0` on `F`, `1` elsewhere) converges to `0` but every `x_F` has integral `1`:
   `theorem_A_11_part2_printed_false`. (Index set `[0,∞)` as `NNReal`; the book's `[0,∞]` adds one
   coordinate, immaterial.) The discrete part (1) holds, proved in general form
   `theorem_A_11_continuous_tsum`.
4. **Ex A.21(2), p. 1158.** Printed: the feasible control set `F` is compact in the product topology
   if feasible controls have `limsup y(t) < ∞`. False. Formalised with continuous controls and the
   state equation in integral form: for `ẋ = -max(|y|-1, 0)`, `x(0) = 0`, `lim x ≥ 0`, every feasible
   control satisfies `|y| ≤ 1` (`productTopology_feasible_bounded`), the tents `y_n` are feasible and
   converge pointwise to the indicator of `{1}`, which is not continuous, so `F` is not closed, hence
   not compact: `exercise_A_21_part2_printed_false`. Remark: with merely measurable controls (state equation
   a.e.) the hypothesis can never hold for nonempty `F` (change `y` at the dates `n` to `n`), and with
   piecewise-continuous controls one needs limits with infinitely many jumps; continuous controls give
   the cleanest refutation.
5. **Def A.4, p. 1121.** Printed neighbourhood form: for each `x`, `ε` there are `δ, δ'` with
   `N'_ε(x) ⊆ N_δ(x)` and `N_ε(x) ⊆ N'_{δ'}(x)` (quantifiers reversed). As printed it holds for any
   two bounded metrics and does not give the same open sets: `definition_A_4_printed_not_equiv`
   (`min(|x-y|,1)` vs the discrete metric on `ℝ`). Corrected form (`∀ε ∃δ`, balls nested the other
   way): `NbhdEquiv`, equivalent to "same open sets" (`exercise_A_4_isOpenWrt_iff`,
   `definition_A_4_nbhdEquiv_of_sameOpen`).
6. **Def A.17 / Fact A.8, p. 1127–28.** Printed: `(X, τ)` metrizable if every `τ`-open set is open
   for some metric `d` (one inclusion only). Then every space is metrizable via the discrete metric
   (`definition_A_17_printed_trivial`), and Fact A.8 fails: the indiscrete two-point space is not Hausdorff
   (`fact_A_8_printed_false`). Correct definition: same open sets (Mathlib `MetrizableSpace`); Fact A.8
   for it: `fact_A_8`.
7. **Fact A.4, p. 1123.** Printed: monotone sequences in `R̄` converge, for `R̄` "equipped with its
   usual metric" `d̄ = d/(1+d)` with `d` allowed to be infinite. With the natural convention
   `∞/(1+∞) = 1`, the points `±∞` are isolated and `x_n = n` converges to nothing:
   `fact_A_4_barMetric_not_tendsto`. True in the usual (order) topology of `EReal`:
   `fact_A_4_monotone`, `fact_A_4_antitone`.
8. **Example A.1(3) / A.9(4), p. 1119, 1127.** Printed: `(C(X), d_∞)` is a metric space for
   `X ⊆ ℝ^K`. For noncompact `X` the sup distance can be infinite (`x` vs `0` on `ℝ`):
   `example_A_1_supDist_infinite`. Ex A.3 (triangle inequality) holds in `[0,∞]`:
   `exercise_A_3_supDist_triangle`.
9. **Example A.3, p. 1120.** Printed: in `X = [0,1]`, `Int([0,1] \ (x-ε,x+ε)) = (0,x-ε) ∪ (x+ε,1)`.
   In the space `[0,1]` the endpoints are interior: the interior is `[0,x-ε) ∪ (x+ε,1]`
   (`example_A_3_interior_eq`, instance `x = 1/2`, `ε = 1/4`); `example_A_3_printed_interior_false`.
10. **Thm A.6 (Heine–Borel), p. 1129.** "Let `X ⊂ ℝ^K` … `X' ⊂ X` compact iff closed and bounded"
    fails when `X` is not closed and "closed" means closed in `X`: `(0,1/2]` in `X = (0,1)`
    (`theorem_A_6_subspace_false`). Proved for `ℝ^K`: `theorem_A_6_heineBorel`.
11. **Ex A.15(2), p. 1157.** Printed: if the product is not finite-dimensional, box and product
    topologies differ. With one-point factors they coincide for `ℕ` factors:
    `exercise_A_15_infinite_printed_false`. True for infinitely many real factors: `exercise_A_15_infinite`.
12. **Fact A.16 (p. 1141), misprint.** Printed: `g : Y → ℝ` continuous concave, `G(x) = {y ∈ Y : y ≤ g(x)}`.
   `g` must be defined on `X` (it is evaluated at `x`), `Y = ℝ` (for `y ≤ g(x)` to make sense), and
   concavity plays no role. True: for continuous `g : X → ℝ`, `x ↦ (-∞, g x]` is uhc and lhc.
   Lean: `fact_A_16`.
13. **Theorem A.14 (p. 1139), missing hypothesis.** `Π(x)` nonempty needs `G(x)` nonempty, which is not
   assumed. Corrected statement assumes it (`theorem_A_14_1`); with `G ≡ ∅` all printed hypotheses hold and
   `Π = ∅`: `theorem_A_14_needs_nonempty`. (Also, the proof of part 2 writes the strict-concavity
   inequality `> λf(y) + (1-λ)f(y')` though only strict quasi-concavity is assumed; harmless, since
   `f(y) = f(y')`.)
14. **Theorem A.19 (pp. 1143–44), `∞/∞` case vacuous.** The theorem assumes `f, g` differentiable on
   `[a, b] ∋ c`, so `f` is continuous at `c` and `lim_{x→c} f(x) = ∞` is impossible: the `∞/∞` case never
   applies. Lean: `theorem_A_19_printed_infty_vacuous`. Corrected: `f, g` differentiable on `(a, b) \ {c}`,
   `g' ≠ 0`, `g → ∞` (no condition on `f`), `f'/g' → L` ⇒ `f/g → L`: `theorem_A_19_infty` (one-sided
   `theorem_A_19_infty_right/left`).
15. **Corollary A.2 (1) (p. 1144), misprint.** Printed sum `∑_{k=0}^n` after `f(x)` counts `f(x)` twice.
   True: sum from `k = 1`, `R_n = o(|y−x|^n)`: `corollary_A_2_1`. Printed false for `f ≡ 1`, `n = 1`
   (remainder `≡ −1`): `corollary_A_2_1_printed_false`.
16. **Corollary A.2 (2) (p. 1145), false.** Printed: for `C^∞` ("real analytical") `f`,
   `f(y) = f(x) + lim_n ∑_{k=0}^n f^(k)(x)(y−x)^k/k!`. Two errors: (a) the same double count — false for
   `f ≡ 1`, `y = x` (`corollary_A_2_2_printed_false`); (b) `C^∞` is not real analytic — even with the sum
   from `k = 1` the claim fails for `expNegInvGlue` (`e^{−1/x}` for `x > 0`, else `0`) at `x = 0, y = 1`:
   all derivatives vanish at 0 but `f(1) > 0` (`corollary_A_2_2_smooth_not_analytic`). A true version:
   if all derivatives are bounded by one `M` between `x` and `y`, the Taylor sums converge to `f(y)`
   (`corollary_A_2_2`).
   The same text (p. 1142) calls `C^∞` functions "real analytical"; that identification is what (b) refutes.
17. **Theorem A.21, Taylor II (p. 1147), false as printed.** Printed:
   `φ(y) = φ(x) + Dφ(x)ᵀ(y−x) + (y−x)ᵀD²φ(x)(y−x) + R₃` with `R₃/‖y−x‖³ → 0` (for `C²` φ with a
   third derivative). True: the quadratic term has the factor `1/2` and `R = o(‖y−x‖²)` (needs only
   `φ` differentiable near `x` with `Dφ` differentiable at `x`): `theorem_A_21_of_hasFDerivAt`,
   `theorem_A_21` (`C²` at `x`, `ℝ^K`). Printed false: `φ = x³` at 0 gives `R = y³`, not `o(|y|³)`
   (`theorem_A_21_printed_false`); and without the `1/2` the expansion fails even with an `o(‖y−x‖²)`
   remainder: `φ = x²` at 0 gives `R = −y²` (`theorem_A_21_missing_half_false`). Both refutations are in
   dimension one, a case of the printed statement.
18. **Exercise A.23 (1) (p. 1158), missing hypothesis for the stated route.** The exercise assumes `u_i`
   continuous in `a_j` (`j ≠ i`) and continuous, quasi-concave in `a_i` (separate continuity), but the
   prescribed route (Berge's theorem A.13 → uhc best responses → Kakutani) needs `u_i` jointly
   continuous. Proved with joint continuity: `exercise_A_23_1` (MWG Prop. 8.D.3). I did not construct a
   counterexample showing that separate continuity is insufficient for existence (only that the route
   needs more); see "not done".
19. **Def A.31 (semi-norm), p. 1149.** Printed: a semi-norm satisfies properness and the triangle
   inequality but not necessarily linearity. True: a seminorm is homogeneous and subadditive but may
   vanish off θ (properness is what is dropped). `(x,y) ↦ |x|` is a Mathlib `Seminorm` violating
   properness; `x ↦ min(|x|,1)` satisfies the printed conditions but is not homogeneous (and could not
   dominate a linear functional in the Hahn–Banach discussion). Lean: `definition_A_31_seminorm_misdefined`.
20. **Ex A.15(2), p. 1149.** Printed: for any X ⊂ ℝ^K, C(X) with the sup norm is a normed space. True
   only for compact X (or for bounded continuous functions): `id` on ℝ has infinite sup. Lean:
   `example_A_15_continuous_sup` (compact), `example_A_15_continuous_sup_unbounded`.
21. **Ex A.15(4) vs Fact A.20, pp. 1149/1151 (misprint).** Ex A.15(4) defines c
   as eventually-zero sequences; Fact A.20 defines c as null sequences (c₀). They differ:
   `example_A_15_finiteSequences_ne_c0`. (Remark: the eventually-zero sequences are dense in c₀, so
   both readings have dual ℓ¹; Fact A.20(2) itself is not formalised.)
22. **Thm A.25, p. 1151.** Printed hypotheses allow X² = ∅; then with X¹ = X no nonzero functional is
   bounded above on X¹. True with X² ≠ ∅ (Mathlib's theorem assumes it). Lean: `theorem_A_25`,
   `theorem_A_25_printed_false`.
23. **Thm A.26, p. 1152 .** Printed: in ℝ^K, X²∩IntX¹ = ∅ suffices (IntX¹ ≠ ∅
   "not necessary"). False: X¹ = {0}, X² = ℝ^K (`theorem_A_26_printed_false`, K = 1). Also X² ≠ ∅ is
   needed (`theorem_A_26_empty_false`). True versions: (a) IntX¹ ≠ ∅, X² ≠ ∅ (`theorem_A_26`);
   (b) X¹, X² nonempty and disjoint, no interior hypothesis (`theorem_A_26_disjoint`).
   Not formalised: the proper-separation theorem for convex sets with disjoint relative interiors
   (Rockafellar Thm 11.3); version (b) covers the disjoint case with weak separation.
24. **Slater condition, p. 1153.** Printed: Slater ⇔ G = {g ≤ 0} has an interior point. Only ⇒ holds
   (for continuous g): `slater_interior_of_continuous`; ⇐ fails for g ≡ 0
   (`slater_iff_interior_printed_false`).
25. **Thm A.27(1), p. 1153 .** Printed with f quasi-concave. False: max x³ s.t.
   x − 1 ≤ 0 on ℝ (Slater holds, x* = 1) has no λ ≥ 0 with L(x,λ) ≤ L(1,λ) for all x
   (`theorem_A_27_printed_false`, with X = ℝ convex). True with f concave on convex X, g_j convex,
   Slater (`theorem_A_27_part1`); the proof's claim that Y² is convex uses concavity. Part (2) needs no
   convexity (`theorem_A_27_part2`).
26. **Sufficiency of (A.10), p. 1155 .** Printed: (A.10) with
   g(x*) ≤ 0 is sufficient. False for quasi-concave f (x³, x = 0, λ = 0:
   `equation_A_10_sufficiency_printed_false_quasiconcave`), and false even for concave f when
   complementary slackness is not imposed (−(x−2)², g = x − 1, x = 0, λ = 4:
   `equation_A_10_sufficiency_printed_false_concave`). True: f concave, g_j convex, λ ≥ 0, (A.10)
   and λ·g(x*) = 0 (`equation_A_10_sufficient`; x* need not be interior).
27. **Thm A.28, p. 1155: differentiability.** Printed: f, g, h differentiable. With merely Fréchet
   differentiable equality constraints the theorem is false: `kktKinkConstraint` is differentiable at 0
   with derivative (0,1) (full rank) but vanishes only at 0, so x* = 0 maximises x₁ on its zero set and
   (1,0) = μ(0,1) has no solution (`theorem_A_28_differentiable_false`). True with strict
   differentiability at x* (implied by C¹): `theorem_A_28`.
28. **Thm A.28 proof sketch, p. 1156 .** The sketch only produces some
    multipliers for the active constraints treated as equalities; λ* ≥ 0 is never shown. Lean proves
    it (`kuhnTucker_of_eventually`): if the multiplier of an active inequality j were negative, the
    implicit function theorem gives a C¹ curve with g_j decreasing linearly and all other active
    constraints at 0 along which f strictly increases to first order — contradicting optimality.
    Multipliers themselves come from Mathlib's `IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt`.

## Imprecisions (no false statement)

-  (Def A.7 / Thm A.5, p. 1122, 1129): nets are defined as *real-valued* functions on a
  *totally ordered* index set. Theorem A.5 needs nets into `X` indexed by *directed* sets: the
  book's own proof indexes by the neighbourhoods of `x` ordered by inclusion, which is directed but
  not total. Formalised with directed index sets (`theorem_A_5_nets`). Whether the printed version
  (totally ordered nets) characterises continuity in every topological space was not settled here
  (linearly ordered nets amount to transfinite sequences, which are believed not to suffice in
  general, e.g. in non-pseudoradial spaces; not checked, not formalised).
-  (p. 1130): "Lemma A.2. … Then" is followed by "Fact A.11 (1) … (2) …": one statement
  carries both labels; Ex A.14 ("Prove Lemma A.2") refers to it. Both map to `lemma_A_2_factA11`.
- Def A.25(2) asks `F(x)` nonempty, Def A.25(1) does not; with the book's convention that
  correspondences are nonempty-valued this is harmless. `exercise_A_17_lhc` takes nonemptiness as a
  hypothesis.
- Fact A.14 in sequential form does not need closed values; Fact A.13 and Ex A.17 hold in all metric
  spaces (the book restricts to Euclidean spaces); Fact A.15 is proved for any proper `Y`.
- Thm A.11(1): `β < 1` should be `0 ≤ β < 1` (or `|β| < 1`); the book's `β` is a discount factor.
  Compactness/metrizability of the `X_n` is not needed.
- Ex A.18(2)'s hint (`G₁(x) = (-∞, x]`, `G₂ = {a, b}`): the intersection is empty for `x < a`, so it
  is not a correspondence in the book's nonempty-valued sense there; the failure of lower
  hemicontinuity at `x = b` (`exercise_A_18_2`) does not depend on this.
- Ex A.21(2)'s "bounded in the sense … `lim sup y(t) < ∞`" is formalised as "every feasible `y` is
  eventually bounded above" (`ExA21Part2Printed`).

- Thm A.16 (Kakutani) with
Definition A.24 uhc needs closed values (implicit in Definition A.25's "compact-valued"); `theorem_A_16`
assumes closed values. Thm A.18 assumes `C¹` although Darboux and the MVT need only differentiability;
Thm A.18(2) does not say `x* ∈ (a, b)`. Cor A.3 needs only concavity and differentiability at `x`, not
`C²`. Thm A.23's "unique C¹ mapping γ" is uniqueness of the germ near `x*` (`theorem_A_23_unique`), and
"all entries of the Jacobian are finite" is automatic. Thm A.17's proof cites "Part 3 of Theorem A.14"
for the fact that a continuous map is a uhc correspondence (it is Mathlib's
`ContinuousOn.upperHemicontinuousOn`, used in `theorem_A_17_of_kakutani`).

## Not formalised

- Example A.16(2) / Exercise A.30 and Fact A.20: only the embeddings ℓ^q → (ℓᵖ)* (1 < p < ∞) and
  ℓ¹ → (ℓ∞)* are proved (injective, norm at most the source norm), with (ℓ∞)* strictly larger than
  ℓ¹. Surjectivity and isometry (the Riesz representation for ℓᵖ and c₀) are not in Mathlib and are
  not formalised.
- Theorem A.26: proper separation of convex sets with disjoint relative interiors is not formalised;
  `theorem_A_26_disjoint` separates disjoint nonempty convex sets weakly.
- Exercise A.23(1) under separate continuity: whether a pure equilibrium must exist was not settled;
  the jointly continuous version is proved.
- Theorem A.5 for totally ordered nets: formalised for directed nets (`theorem_A_5_nets`), which the
  book's own proof uses.
