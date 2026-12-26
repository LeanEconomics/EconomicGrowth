# Source map: Acemoglu Appendix A

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Appendix Chapter A, "Odds and Ends in Real Analysis and Applications to
Optimization", MS pp. 1116–1159. Pages are the manuscript's printed pages ("MS p."); numbering of
results matches the published book. Lean names are relative to `Acemoglu.RealAnalysis`. Departures
from the book are in [corrections](corrections.md).

## §A.1–A.5 Metric spaces, topology, compactness, products, correspondences (`MetricSpaces`, `Compactness`, `ProductTopology`, `Correspondences`)

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| Def A.1, p. 1118 | metric: proper, symmetric, triangle | `metricSpaces_defA1_properties` |
| Example A.1(1), p. 1118–19 | `d_p`, `d_∞` metrics on `ℝ^K` | `exercise_A_2_dp_triangle`, `example_A_1_dinf_le_iff`, `exercise_A_2_dinf_triangle`, `exercise_A_5_isOpen_iff` |
| Example A.1(2), p. 1119 | discrete metric | `compactness_discreteMetric`, `compactness_discreteMetric_isOpen` |
| Example A.1(3), p. 1119 | sup metric on `C(X)` | `metricSpaces_supDist`, `exercise_A_3_supDist_triangle`; correction `example_A_1_supDist_infinite` |
| Example A.1(4), p. 1119 | `ℓ^p` sequence metrics | triangle inequality via `exercise_A_1_minkowski_tsum`; the space itself not formalised (Mathlib `lp`) |
| Def A.2, Example A.2, p. 1119 | `ε`-neighbourhood; in `ℝ` it is `(x-ε,x+ε)` | `definition_A_2_nbhd_eq_ball`, `example_A_2` |
| Def A.3, p. 1119 | open, closed, closure, interior | `definition_A_3_isOpen_iff`, `definition_A_3_isClosed_iff`, `definition_A_3_mem_closure_iff`, `definition_A_3_closure_interior` |
| Example A.3, p. 1119–20 | open/closed/interior/closure in `[0,1]` | `example_A_3_interior_eq` (corrected); `example_A_3_printed_interior_false` |
| Fact A.1, p. 1120 | `X`, `∅` open and closed | `fact_A_1` |
| Thm A.1, p. 1120 | unions/finite intersections of open sets; closed duals | `theorem_A_1_iUnion`, `theorem_A_1_iInter_finite`, `theorem_A_1_iInter_closed`, `theorem_A_1_iUnion_closed_finite` |
| Example A.4, p. 1121 | `⋂ (0,1+1/n) = (0,1]` not open | `example_A_4_iInter_eq`, `example_A_4_not_isOpen` |
| Def A.4, p. 1121 | equivalent metrics (same open sets ⇔ nested balls) | `IsOpenWrt`, `NbhdEquiv`, `exercise_A_4_isOpenWrt_iff`, `definition_A_4_nbhdEquiv_of_sameOpen`; correction `PrintedNbhdEquiv`, `definition_A_4_printed_not_equiv` |
| Def A.5, Example A.5, p. 1121 | bounded sets; `(0,1)`, `[0,1]` bounded, `[0,∞)` not | `definition_A_5_isBounded_iff`, `example_A_5` |
| Def A.6–A.8, p. 1122 | sequences, nets, subsequences | Mathlib notions (`ℕ → X`, `A → X`, `StrictMono φ`); no separate claim |
| Example A.6, p. 1122 | `1/n` sequence, `1/α` net | not formalised: illustrative definition example |
| Def A.9, p. 1122 | convergence of sequences | `definition_A_9_tendsto_iff` |
| Def A.10, p. 1122 | convergence of nets | `definition_A_10_net_tendsto_iff` |
| Fact A.2, p. 1123 | limits unique (sequences, nets) | `fact_A_2_unique` |
| Fact A.3, p. 1123 | convergent ⇔ every subsequence convergent | `fact_A_3_iff` |
| Example A.7, p. 1123 | `(-1)^n` diverges, even subsequence → 1 | `example_A_7_not_tendsto` |
| Fact A.4, p. 1123 | monotone sequences in `R̄` converge | `fact_A_4_monotone`, `fact_A_4_antitone` (order topology); correction `metricSpaces_barMetric`, `fact_A_4_barMetric_not_tendsto` |
| Def A.11, p. 1123 | sup/inf in `R̄` | `definition_A_11_isLUB` |
| limsup/liminf construction, p. 1123 | `sup_{k≥n} x_k` antitone → limsup (dually liminf) | `metricSpaces_limsup_tail`, `metricSpaces_liminf_tail` |
| Fact A.5, p. 1123–24 | inf ≤ liminf ≤ limsup ≤ sup; convergent ⇔ liminf = limsup; monotonicity | `fact_A_5_chain`, `fact_A_5_tendsto_iff`, `fact_A_5_mono` |
| Def A.12, p. 1124 | Cauchy sequence | `definition_A_12_cauchySeq_iff` |
| Lemma A.1, p. 1124 | convergent ⇒ Cauchy | `lemma_A_1` |
| Example A.8, p. 1124 | `1/n` in `(0,1]` Cauchy, not convergent | `example_A_8_cauchy_not_tendsto` |
| Def A.13, p. 1124 | complete metric space | `definition_A_13_complete_iff` |
| Def A.14, p. 1124 | `ε`-`δ` continuity | `definition_A_14_continuousAt_iff` |
| Fact A.6, p. 1125 | continuity ⇔ sequential continuity | `fact_A_6` |
| Fact A.7, p. 1125 | composition of continuous maps | `fact_A_7` |
| text, p. 1125 | sums and ratios continuous | `metricSpaces_continuousAt_add_div` |
| Thm A.2, p. 1125 | continuity ⇔ open preimages (metric) | `theorem_A_2` |
| Thm A.3 (IVT), p. 1125 | intermediate value theorem | `theorem_A_3_IVT` |
| Def A.15, p. 1126 | topology axioms | `definition_A_15_topology_properties` |
| Def A.16, p. 1127 | base | `definition_A_16_open_eq_sUnion` |
| Example A.9, p. 1127 | `τ_p` equal; discrete; indiscrete; `C(X)`, `ℓ^p` | (1) `exercise_A_5_isOpen_iff`; (2) `example_A_9_discrete`, `compactness_discreteMetric_isOpen`; (3) `example_A_9_indiscrete`; (4)–(5) not formalised (restate Example A.1(3)–(4)) |
| Def A.17, p. 1127 | metrizable | correction `PrintedMetrizable`, `definition_A_17_printed_trivial`; corrected = Mathlib `MetrizableSpace` / equality of open sets in `fact_A_8` |
| Fact A.8, p. 1128 | metrizable spaces have metric properties | `fact_A_8` (corrected def); correction `fact_A_8_printed_false` |
| Hausdorff remark, p. 1128 | metric spaces are Hausdorff | `exercise_A_13_t2` |
| Def A.18, p. 1128 | convergence in a topological space | `definition_A_18_tendsto_iff` (sequences); nets: `theorem_A_5_nets` uses Mathlib `Tendsto … atTop` |
| Def A.19, p. 1128 | continuity at a point (topological) | `definition_A_19_continuousAt_iff` |
| Thm A.4, p. 1128 | continuity ⇔ open preimages (topological) | `theorem_A_4` |
| Thm A.5, p. 1129 | continuity at `x` ⇔ preserves net convergence | `theorem_A_5_nets` (nets over directed sets; see Note 1) |
| Fact A.9, p. 1129 | functions on discrete spaces continuous | `fact_A_9` |
| Def A.20–A.21, p. 1129 | open cover; compactness | `definition_A_21_isCompact_iff` |
| Fact A.10, p. 1129 | every set has an open cover | `fact_A_10` |
| Thm A.6 (Heine–Borel), p. 1129 | compact ⇔ closed and bounded in `ℝ^K` | `theorem_A_6_heineBorel`; correction `theorem_A_6_subspace_false` |
| Example A.10, p. 1130 | discrete metric: closed bounded not compact | `example_A_10_not_compact` (any infinite set) |
| Lemma A.2 / Fact A.11, p. 1130 | closed subset of compact is compact; closed ∩ compact compact | `lemma_A_2_factA11` (Note 2: one statement carries both labels) |
| Thm A.7 (Bolzano–Weierstrass), p. 1130 | compact metric ⇒ convergent subsequence | `theorem_A_7_bolzanoWeierstrass` |
| Thm A.8, p. 1130 | continuous image of compact is compact | `theorem_A_8` |
| Thm A.9 (Weierstrass), p. 1131 | max and min attained on compact set | `theorem_A_9_weierstrass` (corrected); `theorem_A_9_printed_false`, `theorem_A_9_empty_false` |
| Cor A.1, p. 1131 | continuous ⇒ bounded | `corollary_A_1` (compact `X`); `corollary_A_1_printed_false` |
| Def A.22, p. 1132 | product topology and its base | `definition_A_22_isTopologicalBasis` |
| Fact A.12, p. 1132 | product convergence ⇔ coordinatewise (sequences, nets) | `fact_A_12` (any filter) |
| Def A.23, p. 1132 | weaker topology | `IsWeakerThan`, `definition_A_23_iff` |
| Thm A.10, p. 1132 | product = weakest topology with continuous projections | `theorem_A_10` |
| remark, p. 1133 | maps into products continuous iff components are | `productTopology_continuous_of_components` |
| Thm A.11(1), p. 1133 | `∑ βⁿ fₙ(xₙ)` continuous in product topology | `theorem_A_11_continuous_tsum` (general: any topological `X n`, `\|β\| < 1`) |
| Thm A.11(2), p. 1133 | `∫ e^{-ρt} f_t(x_t) dt` continuous in product topology | FALSE: `TheoremA11Part2Printed`, `theorem_A_11_part2_printed_false` (with `productTopology_netPoint`, `productTopology_net_tendsto`, `productTopology_net_integral`) |
| Example A.11, p. 1134 | undiscounted sum not continuous | not formalised: imprecise ("tends to infinity for any net …"); undiscounted sum is not even defined (not summable) |
| Thm A.12 (Tychonoff), p. 1134 | product of compact spaces compact | `theorem_A_12_tychonoff`, `theorem_A_12_tychonoff_pi` |
| Def A.24, p. 1135 | uhc/lhc (open-set form), continuity | `BookUHCAt`, `BookLHCAt`, `definition_A_24_uhc_iff`, `definition_A_24_lhc_iff` (= Mathlib `Upper/LowerHemicontinuousAt`; continuity = both) |
| Def A.25, p. 1135–36 | uhc/lhc (sequential form) | `SeqUHCAt`, `SeqLHCAt`, `definition_A_25_uhc_iff_slp`, `definition_A_25_lhc_iff_slp` (= SLP `IsUHC`/`IsLHC`) |
| Fact A.13, p. 1136 | Def A.25 ⇒ Def A.24 | `fact_A_13_uhc`, `fact_A_13_lhc` (any metric spaces) |
| Def A.26, p. 1136 | closed graph at `x` | `ClosedGraphAt` |
| Fact A.14, p. 1136 | uhc + closed-valued ⇒ closed graph | `fact_A_14` (Def A.24 + closed value), `fact_A_14_seq` (Def A.25; no closedness needed) |
| Fact A.15, p. 1137 | closed graph + locally bounded ⇒ uhc | `fact_A_15` (proper `Y`; both senses) |
| Example A.12, p. 1137 | `{log x, 0}`: closed graph, not uhc, unbounded near 0 | `correspondences_exampleA12`, `example_A_12` |
| Thm A.13 (Berge), p. 1137 | value attained and continuous; argmax nonempty, compact, uhc, closed graph | `theorem_A_13_berge` (from LeanEconomics), `theorem_A_13_berge_seq` (sequential hypotheses), non-vacuity `theorem_A_13_instance`; helpers `correspondences_value`, `correspondences_argmax` |
| Ex A.1, p. 1156–57 | Minkowski, finite and `K = ∞` | `exercise_A_1_minkowski`, `exercise_A_1_minkowski_tsum` |
| Ex A.2, p. 1157 | triangle inequality for Example A.1(1) metrics | `exercise_A_2_dp_triangle`, `exercise_A_2_dinf_triangle` |
| Ex A.3, p. 1157 | sup metric triangle inequality | `exercise_A_3_supDist_triangle` |
| Ex A.4, p. 1157 | equivalent metrics have the same open sets | `exercise_A_4_isOpenWrt_iff` (corrected Def A.4), `definition_A_4_nbhdEquiv_of_sameOpen` |
| Ex A.5, p. 1157 | all `d_p` on `ℝ^K` equivalent | `exercise_A_5_isOpen_iff` |
| Ex A.6, p. 1157 | closed ⇔ sequentially closed | `exercise_A_6_isClosed_iff` |
| Ex A.7, p. 1157 | Fact A.2 | `fact_A_2_unique` |
| Ex A.8, p. 1157 | Fact A.3 | `fact_A_3_iff` |
| Ex A.9, p. 1157 | Fact A.4 | `fact_A_4_monotone`, `fact_A_4_antitone` |
| Ex A.10, p. 1157 | continuous image of connected is connected | `exercise_A_10_isConnected_image` |
| Ex A.11, p. 1157 | Fact A.5 | `fact_A_5_chain`, `fact_A_5_tendsto_iff`, `fact_A_5_mono` |
| Ex A.12, p. 1157 | Fact A.7 | `fact_A_7` |
| Ex A.13, p. 1157 | metric spaces Hausdorff | `exercise_A_13_t2` |
| Ex A.14, p. 1157 | Lemma A.2 | `lemma_A_2_factA11` |
| Ex A.15, p. 1157 | box vs product topologies; projections continuous in box | `boxTopology`, `exercise_A_15_finite`, `exercise_A_15_infinite`, `exercise_A_15_proj_continuous`; correction `exercise_A_15_infinite_printed_false` |
| Ex A.16, p. 1157 | product of metric spaces Hausdorff | `exercise_A_16_t2` |
| Ex A.17, p. 1157 | Def A.24 ⇒ Def A.25 (compact-valued) | `exercise_A_17_uhc`, `exercise_A_17_lhc` (any metric spaces) |
| Ex A.18, p. 1157–58 | `{y : xy ≤ 0}` not continuous; intersection of continuous correspondences | `exercise_A_18_1`, `exercise_A_18_2` |
| Ex A.19, p. 1158 | Fact A.14 | `fact_A_14`, `fact_A_14_seq` |
| Ex A.20, p. 1158 | Fact A.16 | `fact_A_16` |
| Ex A.21(1), p. 1158 | prove Thm A.11(2) | FALSE: `theorem_A_11_part2_printed_false` |
| Ex A.21(2), p. 1158 | feasible control set compact in product topology if bounded | FALSE: `ExA21Part2Printed`, `exercise_A_21_part2_printed_false` (with `productTopology_feasibleControls`, `productTopology_gEx`, `productTopology_feasible_bounded`, `productTopology_tent`, `productTopology_spike`, `productTopology_tent_mem`, `productTopology_tent_tendsto`, `productTopology_spike_not_continuous`) |

## §A.6–A.8 Convexity, fixed points, calculus (`ConvexityFixedPoints`, `OneVariableCalculus`, `SeveralVariables`)

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| Def A.27, p. 1139 | convex set; convex-valued correspondence | Mathlib `Convex` (used throughout) |
| Def A.28 (1)–(4), p. 1139 | (strictly) concave / convex | Mathlib `ConcaveOn`, `StrictConcaveOn`, `ConvexOn`, `StrictConvexOn` (weights `a, b ≥ 0`, `a + b = 1`; equivalent to the book's `λ ∈ (0,1)`) |
| Def A.28 (5), (7), p. 1139 | quasi-concave / quasi-convex | `quasiconcaveOn_iff_A28` (book form ↔ Mathlib `QuasiconcaveOn`); Mathlib `QuasiconvexOn` |
| Def A.28 (6), (8), p. 1139 | strictly quasi-concave / quasi-convex | `StrictQuasiconcaveA28`, `StrictQuasiconvexA28` |
| Thm A.14 (1), pp. 1139–40 | argmax nonempty, compact, uhc, closed graph, convex | `theorem_A_14_1`, `theorem_A_14_1_convex`; missing hypothesis `theorem_A_14_needs_nonempty` |
| Thm A.14 (2), p. 1140 | strictly quasi-concave ⇒ unique maximiser | `theorem_A_14_2` |
| Thm A.14 (3), p. 1140 | ⇒ maximiser is a continuous function | `theorem_A_14_3` |
| Thm A.15 (1)–(3), pp. 1140–41 | the same for minimisers / quasi-convex | `argminA15`, `argminA15_eq_argmax_neg`, `theorem_A_15_1`, `theorem_A_15_2`, `theorem_A_15_3` |
| Fact A.16, p. 1141 | `x ↦ {y ≤ g x}` is continuous (corrected) | `fact_A_16` |
| Thm A.16 (Kakutani), p. 1141 | fixed point of a uhc convex-valued map on compact convex `X ⊆ ℝ^K` | `theorem_A_16` (+ `convexFP_isClosed_graphOn`) |
| Thm A.17 (Brouwer), p. 1141 | fixed point of continuous self-map | `theorem_A_17`; book's proof via Kakutani `theorem_A_17_of_kakutani` |
| (A.1), (A.2), Def A.29, p. 1142 | derivative of `f : ℝ → ℝ`, `C¹` | Mathlib `HasDerivAt` (`hasDerivAt_iff_tendsto_slope`), `ContDiff ℝ 1` — not restated |
| Fact A.17, p. 1142 | differentiable ⇒ continuous | `fact_A_17`, `fact_A_17_at` |
| Example A.13, p. 1143 | `x² sin(1/x)` differentiable, `f'` not continuous at 0 | `exampleA13Fn`, `example_A_13` |
| Thm A.18 (1), p. 1143 | Darboux | `theorem_A_18_1` |
| Thm A.18 (2), p. 1143 | mean value theorem | `theorem_A_18_2` |
| Thm A.19, pp. 1143–44 | L'Hôpital, `0/0` | `theorem_A_19_zero` |
| Thm A.19, pp. 1143–44 | L'Hôpital, `∞/∞` (corrected) | `theorem_A_19_infty_right`, `theorem_A_19_infty_left`, `theorem_A_19_infty` (+ `oneVar_cauchy_step`); printed case vacuous: `theorem_A_19_printed_infty_vacuous` |
| Thm A.20 (Taylor I), p. 1144 | Lagrange remainder | `theorem_A_20` (+ `oneVar_taylor_sum_split`, `oneVar_taylorWithinEval_uIcc`); minimal-hypothesis form is Mathlib `taylor_mean_remainder_lagrange` |
| Thm A.20 proof, p. 1144 | (auxiliary `g`, repeated Rolle) | not formalised separately: Mathlib proves A.20 by Cauchy's MVT |
| Cor A.2 (1), p. 1144 | Peano remainder (corrected) | `corollary_A_2_1` (+ `oneVar_taylorWithinEval_univ`); printed false `corollary_A_2_1_printed_false` |
| Cor A.2 (2), p. 1145 | `C^∞` ⇒ Taylor series converges (false) | `corollary_A_2_2_printed_false`, `corollary_A_2_2_smooth_not_analytic` (+ `oneVar_iteratedDeriv_expNegInvGlue_zero`); correct version `corollary_A_2_2` |
| Cor A.3, p. 1145 | concave ⇒ below tangent | `corollary_A_3` |
| (A.3), p. 1146 | derivative/Jacobian via the norm limit; uniqueness | `equation_A_3`, `equation_A_3_unique` |
| Jacobian = matrix of partials, pp. 1146–47 | `(j,k)` entry is `∂φ^j/∂x_k` | `jacobian_entry_partial` |
| Example A.14, p. 1146 | `|x|` one-sided derivatives, not differentiable | `example_A_14` |
| Def A.30, p. 1147 | class `C^n` | Mathlib `ContDiffOn ℝ n` — not restated |
| Fact A.18, p. 1147 | continuous partials on open `X` ⇒ `C¹` | `fact_A_18`, `fact_A_18_hasFDerivAt` (+ `jacobianOfPartials`) |
| Thm A.21 (Taylor II), p. 1147 | second-order Taylor (corrected) | `theorem_A_21`, `theorem_A_21_of_hasFDerivAt`; printed false `theorem_A_21_printed_false`, `theorem_A_21_missing_half_false` (+ `severalVar_not_isLittleO_pow`) |
| Thm A.22 (inverse function), p. 1148 | local `C¹` inverse | `theorem_A_22` |
| Thm A.23 (implicit function), p. 1148 | `C¹` implicit function, (A.4) | `theorem_A_23` (incl. derivative `-(D_yφ)⁻¹D_xφ` and local uniqueness), `theorem_A_23_unique` |
| Ex A.22, p. 1158 | uhc, non-convex-valued, no fixed point | `exerciseA22Corr`, `exerciseA22Corr_subset`, `exercise_A_22` |
| Ex A.23 (1), p. 1158 | pure Nash existence (with joint continuity) | `exercise_A_23_1` (from MWG `nash_exists_of_quasiconcave`) |
| Ex A.23 (2), p. 1158 | four assumptions cannot be dropped | `exercise_A_23_2_compact`, `exercise_A_23_2_convex`, `exercise_A_23_2_continuous`, `exercise_A_23_2_quasiconcave` |
| Ex A.24, p. 1158 | prove Fact A.17 | `fact_A_17`, `fact_A_17_at` |
| Ex A.25, p. 1158 | prove Thm A.18 | `theorem_A_18_1`, `theorem_A_18_2` |
| Ex A.26, p. 1158 | prove Thm A.19 | `theorem_A_19_zero`, `theorem_A_19_infty*` |
| Ex A.27, p. 1158 | prove Cor A.2 | `corollary_A_2_1`, `corollary_A_2_2` (+ refutations) |
| Ex A.28, p. 1158 | prove Fact A.18 | `fact_A_18` |

Settings: Euclidean spaces are `EuclideanSpace ℝ (Fin K)` (Kakutani, Brouwer, Taylor II, inverse and
implicit function theorems) or `Fin K → ℝ` (Jacobian entries, Fact A.18: partial derivatives are
coordinate-wise, and differentiability does not depend on the norm). Theorems A.14/A.15 are stated for
a topological parameter space and a real normed choice space (book: metric spaces / vector space).
Upper hemicontinuity is Mathlib's `UpperHemicontinuous(At/On)` (= Definition A.24).

## §A.9–A.10 Normed spaces, separation, constrained optimisation (`NormedSeparation`, `SaddlePoint`, `KuhnTucker`)

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| Def A.31 (norm), p. 1149 | norm: nonneg, zero only at θ, homogeneous, triangle | `definition_A_31` |
| Def A.31 (semi-norm), p. 1149 | "semi-norm = properness + triangle, not linearity" — misdefined | `definition_A_31_seminorm_misdefined` (correction 19) |
| Ex A.15(1), p. 1149 | Euclidean norm `(∑|xᵢ|²)^{1/2}` | `example_A_15_euclidean` |
| Ex A.15(2), p. 1149 | `C(X)` with sup norm is normed (X ⊂ ℝ^K) | `example_A_15_continuous_sup` (compact X); `example_A_15_continuous_sup_unbounded` (correction 20) |
| Ex A.15(3), p. 1149 | `ℓᵖ` normed with `‖·‖ₚ`, `ℓ∞` with sup | `example_A_15_lp_norm`, `example_A_15_linfty_norm`, `example_A_15_lp_normed` (Mathlib `lp`) |
| Ex A.15(4), p. 1149 | eventually-zero sequences with sup norm are normed | `finiteSequences`, `example_A_15_finiteSequences_norm`, `example_A_15_finiteSequences_ne_c0` (correction 21) |
| Ex A.15(5), p. 1150 | discrete metric is not a norm | `example_A_15_discrete_not_norm` |
| Def A.32, p. 1150 | linear functional; on ℝ^K equals `η·x` | `definition_A_32`, `definition_A_32_euclidean` |
| Thm A.24(1), p. 1150 | linear functional continuous ⇔ continuous at θ | `theorem_A_24_part1` |
| Thm A.24(2), p. 1150 | continuous ⇔ bounded `|φx| ≤ M‖x‖` | `theorem_A_24_part2` |
| p. 1151 (after A.24) | smallest `M` is `‖φ‖` | `theorem_A_24_opNorm` |
| Def A.33, p. 1151 | normed dual = continuous linear functionals | `definition_A_33` (Mathlib `StrongDual`) |
| Fact A.19, p. 1151 | dual is Banach | `fact_A_19` |
| Ex A.16(1), p. 1151 | dual of ℝ^K is ℝ^K | `example_A_16_part1` (Riesz isometry, EuclideanSpace), `example_A_16_part1_coordinates` (∃! η) |
| Ex A.16(2), p. 1151 | dual of `ℓᵖ` is `ℓ^q` (1 ≤ p < ∞) | PARTIAL: `dualPairingHolder`, `example_A_16_part2_norm_le`, `example_A_16_part2_injective`, `example_A_16_part2_instance` (ℓ^q embeds in (ℓᵖ)* for Hölder-conjugate real exponents, i.e. 1 < p < ∞). Not formalised: surjectivity (Riesz representation for ℓᵖ) and the case p = 1 (dual ℓ∞) — not in Mathlib, a separate project |
| Fact A.20(1), p. 1151 | dual of ℓ∞ is not ℓ¹, it contains ℓ¹ | `dualPairingL1`, `dualPairingL1_single`, `fact_A_20_part1_injective`, `fact_A_20_part1_norm_le`, `fact_A_20_part1_not_surjective` (helpers `dual_l1_summable`, `dual_l1_tsum_le`). Isometry of the embedding not proved (only `‖·‖ ≤ ‖y‖₁` and injectivity) |
| Fact A.20(2), p. 1151 | dual of `c` (= c₀) is ℓ¹ | not formalised: Riesz representation for c₀ not in Mathlib (would need c₀ as a Banach space and the surjectivity argument). See correction 3 on c vs c₀ |
| Thm A.25 (geom. Hahn–Banach), p. 1151 | convex X¹, X², Int X¹ ≠ ∅, X²∩IntX¹ = ∅ ⇒ separated by nonzero φ | `theorem_A_25` (adds X² ≠ ∅), `theorem_A_25_printed_false` (correction 22) |
| p. 1152 | ℓᵖ₊ (p<∞) has no interior points; ℓ∞₊ does | `exercise_A_31_interior_empty`, `exercise_A_32` |
| Thm A.26 (separating hyperplane), p. 1152 | in ℝ^K no interior hypothesis needed | `theorem_A_26` (Int X¹ ≠ ∅, X² ≠ ∅), `theorem_A_26_disjoint` (disjoint nonempty convex sets, no interior hypothesis; helper `separation_zero_finiteDimensional`), `theorem_A_26_printed_false`, `theorem_A_26_empty_false` (correction 23) |
| (A.5), p. 1153 | problem sup f s.t. g ≤ 0 | stated inline in each theorem (hypotheses `hsol`) |
| p. 1153 Slater ⇔ G has interior point | claimed equivalence | `slater_interior_of_continuous` (⇒ for continuous g), `slater_iff_interior_printed_false` (⇐ false; correction 6) |
| p. 1153 g convex ⇒ G convex | | `constrained_feasible_convex`; converse false: `exercise_A_33` |
| p. 1153 Lagrangian | `L(x,λ) = f(x) − λ·g(x)` | `constrainedLagrangian` |
| Thm A.27(1) + (A.6), (A.7), p. 1153 | quasi-concave f, convex g, Slater ⇒ saddle point λ* ≥ 0, CS | `theorem_A_27_part1` (f concave; proof (A.8)–(A.9) via `geometric_hahn_banach_open`; helpers `saddle_dual_decomp`, `saddle_false_of_forall_pos`, `saddle_le_of_forall_pos`), `theorem_A_27_printed_false` (correction 25) |
| Thm A.27(2), p. 1153 | feasible saddle point ⇒ solution | `theorem_A_27_part2` (also derives CS; no convexity needed) |
| (A.8), (A.9), p. 1154 | separation inequalities in the proof | inside `theorem_A_27_part1` (`hkey` is (A.9)) |
| (A.10), p. 1155 | x* ∈ Int X, differentiable ⇒ Df = λ*·Dg | `equation_A_10_of_saddle` |
| p. 1155 "(A.10) with g(x*) ≤ 0 is sufficient" | sufficiency claim | `equation_A_10_sufficient` (concave f, convex g, λ ≥ 0, CS added; helpers `saddle_concaveOn_le_add_fderiv`, `saddle_convexOn_add_fderiv_le`), `equation_A_10_sufficiency_printed_false_quasiconcave`, `equation_A_10_sufficiency_printed_false_concave` (correction 26) |
| Thm A.28 (Kuhn–Tucker) + (A.11), p. 1155 | LICQ at interior max ⇒ λ* ≥ 0, μ* with (A.11) and CS | `kuhnTucker_of_eventually` (local max), `theorem_A_28` (book form), `theorem_A_28_instance` (non-vacuity), `theorem_A_28_differentiable_false` + `kktKinkConstraint`, `kktKinkConstraint_eq_zero`, `kktKinkConstraint_hasFDerivAt` (correction 27); helpers `kkt_pi_range_eq_top`, `kkt_deriv_nonpos_of_right_max`. Proof gap λ ≥ 0 (correction 46) |
| Ex A.29, p. 1158 | first four spaces of Ex A.15 normed, fifth not | the Ex A.15 rows above |
| Ex A.30, p. 1158 | prove Ex A.16 | PARTIAL, see Ex A.16 rows |
| Ex A.31, p. 1158 | every ε-ball around x ∈ ℓᵖ₊ leaves ℓᵖ₊ | `exercise_A_31`, `exercise_A_31_interior_empty` |
| Ex A.32, p. 1159 | (1,1,…) interior to ℓ∞₊ | `linftyOne`, `exercise_A_32` |
| Ex A.33, p. 1159 | non-convex g with convex G | `exercise_A_33` (g = x³) |
| Ex A.34, p. 1159 | max x s.t. x² ≤ 0: unique solution, no multiplier, Slater fails | `exercise_A_34_unique_solution`, `exercise_A_34_no_saddle_multiplier`, `exercise_A_34_no_A10_multiplier`, `exercise_A_34_not_slater` |
| Ex A.35, p. 1159 | max −x₁ s.t. x₁² ≤ x₂, x₂ = 0: unique solution (0,0), no (λ, μ), LICQ fails | `exercise_A_35_unique_solution`, `exercise_A_35_hasStrictFDerivAt_g`, `exercise_A_35_no_multiplier`, `exercise_A_35_not_licq` |

Setting: Theorems A.27 and the sufficiency claim are stated for any real vector space `E` (or normed
space where derivatives appear) with `X ⊆ E`; ℝ^K is the special case. Theorem A.28 is stated for
any real Banach space `E` with `N` inequality and `M` equality constraints indexed by `Fin N`,
`Fin M`; derivatives are `StrongDual` elements (rows of the Jacobian). The rank condition
"rank Dh̄(x*) = N₁ + M" is stated as linear independence of the `N₁ + M` gradients of the active
inequality and equality constraints (`LinearIndependent ℝ (Sum.elim (fun j : {j // g j xs = 0} =>
g' j) h')`), which is exactly full row rank. Theorem A.26 uses `Fin K → ℝ` and `η · x = ∑ ηᵢ xᵢ`.
