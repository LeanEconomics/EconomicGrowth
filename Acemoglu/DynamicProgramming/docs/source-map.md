# Source map: Acemoglu Chapter 6

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 6, "Dynamic Programming and Optimal Growth", MS pp. 215–258.
Pages are the manuscript's printed pages ("MS p."). Lean names are relative to
`Acemoglu.DynamicProgramming`; names from other projects are qualified (SLP = Stokey–Lucas–Prescott
in DynamicProgramming's `RecursiveMethods/*`; RCK = this repository's `RamseyCassKoopmans` and
`RCKDiscreteTime`). Departures from the book are in [corrections](corrections.md).

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| §6.1 Problem A1, p. 216 | `V*(x(0)) = sup ∑ βᵗU(x(t), x(t+1))` s.t. `x(t+1) ∈ G(x(t))`; optimal plan | `seqProblem_Vstar`, `seqProblem_Phi`, `seqProblem_IsOptimalPlan` |
| Example 6.1, p. 217 | growth model is Problem A1 with `U(k,k′) = u(f(k) − k′ + (1−δ)k)`, `G(k) = [0, f(k)+(1−δ)k]` | `example_6_1`, `example_6_1_G`, `example_6_1_U` |
| Problem A2 (6.1), p. 218 | Bellman equation `V(x) = sup_{y∈G(x)} {U(x,y) + βV(y)}` | `seqProblem_ProblemA2` |
| p. 218–219 | heuristic `V*(x(0)) = U(x(0), x*(1)) + βV*(x*(1))`; `V(x) = U(x, π(x)) + βV(π(x))` | `theorem_6_2_i`; `boundedDP_pi`, `corollary_6_1` (first conjunct) |
| §6.2 (6.2), p. 220 | recursive equation along an optimal plan | `theorem_6_2_i` (it is (6.3)) |
| p. 220 | `Φ(x(t))`, feasible plans | `seqProblem_Phi` |
| Assumption 6.1, p. 220 | `G` nonempty; partial sums converge to a finite limit | `assumption_6_1`, `seqProblem_assumption41`, `seqProblem_assumption42` |
| Assumption 6.2, p. 220 | `X` compact, `G` nonempty compact-valued continuous, `U` continuous on `X_G` | `assumption_6_2`, `boundedDP_assumption43`, `boundedDP_assumption44` |
| p. 221 | `X_G` compact so `U` bounded | `boundedDP_bound`; consequence `assumption_6_1_of_assumption_6_2` |
| Assumption 6.3, p. 221 | `U` concave (strictly in `x`), `G` convex graph | `assumption_6_3` |
| Assumption 6.4, p. 222 | `U(·, y)` strictly increasing, `G` monotone | `assumption_6_4` (see correction 9) |
| Assumption 6.5, p. 222 | `U` continuously differentiable on `int X_G` | `assumption_6_5`, `boundedDP_liftU`, `boundedDP_XG`, `boundedDP_DxU` |
| Thm 6.1, p. 222 | `V*` solves A2; a solution with `βᵗV(x(t)) → 0` equals `V*` | `theorem_6_1` (Assumption 6.1 only; Assumption 6.2 not needed) |
| Thm 6.2, p. 222 | optimal plans satisfy (6.3); plans satisfying (6.3) are optimal | `theorem_6_2_i`; corrected second half: `theorem_6_2_ii`, `theorem_6_2_ii_of_bounded`, `theorem_6_2_ii_of_assumption_6_2`; `theorem_6_2_printed_false` |
| p. 223 | with `V = V*`, (6.3) holds with `V` | `boundedDP_V_eq_vstar`, `boundedDP_optimal_mem_argmax` |
| Thm 6.3, p. 223 | unique bounded continuous solution of (6.1); optimal plan exists | `theorem_6_3` (uniqueness among all bounded functions), `boundedDP_V`, `boundedDP_V_fixed` |
| p. 223 | `V*` is continuous and bounded | `theorem_6_3` (third conjunct), `boundedDP_V_eq_vstar` |
| Thm 6.4, p. 223 | `V` strictly concave | `theorem_6_4` |
| Cor 6.1, p. 223 | unique optimal plan, `x*(t+1) = π(x*(t))`, `π` continuous | `corollary_6_1` |
| p. 224 | `π` continuous in parameters `z` too | not formalised: a remark ("the same argument"), no parametric problem is set up |
| Thm 6.5, p. 224 | `V` strictly increasing | `theorem_6_5` |
| Thm 6.6 (6.4), p. 224 | `V` continuously differentiable at interior `x₀` with `π(x₀) ∈ int G(x₀)`, `DV = D_xU` | `theorem_6_6` (`HasFDerivAt` with derivative `D_xU(x₀, π(x₀))` and `ContDiffAt ℝ 1`), `boundedDP_ball_eventually` |
| §6.3 Def 6.1, p. 225 | contraction with modulus `β` | `definition_6_1`, `definition_6_1_iff` |
| Example 6.2, p. 225 | contractions of `[a, b]`: ratio bound | `example_6_2` |
| Def 6.2, p. 225 | fixed point | `definition_6_2`, `definition_6_2_iff` |
| Thm 6.7, p. 225 | contraction mapping theorem | `theorem_6_7`, `theorem_6_7_rate`; `theorem_6_7_printed_false` |
| (6.5), p. 226 | `d(zₙ₊₁, zₙ) ≤ βⁿd(z₁, z₀)` | `equation_6_5` |
| (6.6), p. 226 | `d(zₘ, zₙ) ≤ βⁿ/(1−β) d(z₁, z₀)` | `equation_6_6` |
| Example 6.3 (6.7)–(6.8), p. 227 | Picard operator is a contraction on `C[0,s]` for `sM < 1`; unique solution | `example_6_3` (from SLP `picard`, `ex_3_10b`, `ex_3_10c`) |
| p. 227 | closed subset of a complete space is complete | not formalised: standard fact (Mathlib `IsClosed.completeSpace_coe`) |
| Thm 6.8, p. 227 | fixed point in closed invariant `S′`, and in `S″` | `theorem_6_8`; `theorem_6_8_printed_false` |
| p. 228 | strictly concave / strictly increasing functions are not closed sets | not formalised: motivation only |
| Thm 6.9, p. 228 | Blackwell's sufficient conditions | `theorem_6_9` (bounded functions on `X ⊆ ℝᴷ`, sup distance), `theorem_6_9_continuous` (`C(X)`, Definition 6.1 form) |
| §6.4 p. 229 | `Ū(x)`, value of a feasible plan | `seqProblem_Ubar`, `seqProblem_tendsto_Ubar`, `seqProblem_total_eq` |
| Lemma 6.1, p. 229 | `Ū(x) = U(x(0), x(1)) + βŪ(x′)` | `lemma_6_1`, `lemma_6_1_ereal` |
| (6.9)–(6.10), p. 230 | ε-characterisation of `V*` | `equation_6_9_6_10` |
| (6.11)–(6.12), p. 230 | ε-characterisation of a solution of A2 | `equation_6_11_6_12` (iff) |
| Proof of Thm 6.1, pp. 230–231 | Φ(x(0)) compact (Tychonoff), Weierstrass, Berge ⇒ `V*` continuous; telescoping | not formalised as printed: the theorem is proved by SLP's Theorems 4.2–4.3; continuity of `V*` is in `theorem_6_3` |
| Proof of Thm 6.2 (6.13)–(6.14), p. 232 | tails of optimal plans are optimal | `equation_6_13` |
| Proof of Thm 6.3 v1, p. 233 | existence by Weierstrass on `Φ(x(0))` | not formalised: an alternative proof of the same statement (version 2 is used) |
| Proof of Thm 6.3 v2 (6.15), p. 233 | `T` maps `C(X)` to `C(X)`, max attained, Blackwell ⇒ contraction | `boundedDP_T`, `equation_6_15`, `exercise_6_6` |
| p. 234 | `Π` u.h.c. and compact-valued | `section_6_4_policy_correspondence` |
| Proof of Thm 6.4 (6.16), p. 234 | `C′(X)` closed, `T[C′(X)] ⊆ C″(X)` | `section_6_4_concavity_step`; then `theorem_6_4` |
| Proof of Cor 6.1, p. 235 | strictly concave objective ⇒ unique maximizer; u.h.c. ⇒ continuous | `corollary_6_1` |
| Proof of Thm 6.5, p. 235 | `T` maps nondecreasing to strictly increasing | `theorem_6_5` (SLP `theorem_4_7`'s argument) |
| Proof of Thm 6.6 (6.17), pp. 235–236 | `W ≤ V` near `x₀`, equality at `x₀`; subgradients | `theorem_6_6` (via SLP `theorem_4_10`, Benveniste–Scheinkman, without subgradients) |
| --- | --- | --- |
| (6.18)–(6.21), pp. 236–237 | FOC (6.19) + envelope (6.20) give the functional Euler equation (6.21) | `equation_6_21` |
| (6.22), p. 237 | scalar FOC at an interior maximizer | `equation_6_22` |
| (6.23)–(6.24), p. 237 | scalar envelope condition; Euler equation along the policy | `equation_6_24` |
| (6.25)–(6.26), p. 238 | transversality condition | hypothesis `htvc` of `theorem_6_10`, `exercise_6_11`; growth form `optimalGrowth_tvc` |
| Theorem 6.10, p. 238 | Euler + TVC sufficient on `X ⊂ ℝᴷ₊` | `theorem_6_10` (via SLP `theorem_4_15`; helper `euler_assumption42_of_bdd`); growth-model form `optimalGrowth_euler_tvc_optimal`, `optimalGrowth_isOptimal_of_catchingUp`, `optimalGrowthModel`, `optimalGrowth_partial_tendsto` |
| Example 6.4, pp. 239–240 | `π(x) = αβx^α` solves the functional Euler equation | `example_6_4_euler` |
| Example 6.4, pp. 239–240 | `V(x) = C/(1−β) + (α/(1−αβ)) ln x`; (6.28) plan optimal | `example_6_4` (via SLP `log_vstar`, `log_policy_optimal`) |
| Example 6.4, p. 240 | optimal consumption `(1 − αβ)k^α` | `example_6_4_consumption`; printed form refuted `example_6_4_consumption_printed_false` |
| Example 6.4, p. 239 | "Assumptions 6.1–6.5 hold" | refuted: `example_6_4_assumption_6_2_printed_false` |
| Example 6.5 (6.29), p. 242 | `u'(c) = β(1+r)V'(a′)` | `equation_6_29` |
| Example 6.5 (6.30), p. 242 | `u'(c) = β(1+r)u'(c′)` | `equation_6_30` |
| Example 6.5 (6.31), p. 243 | sign rule for consumption growth | `equation_6_31` |
| Example 6.5, p. 242 | "Theorems 6.1–6.6 apply" | refuted (no strict concavity): `example_6_5_not_strictConcave` |
| Example 6.5, p. 243 | time-varying wages: (6.31) still holds via Ex. 6.11 | `exercise_6_12_1` (+ `consumption_household_bound`, `csCons`, `csCons_eq`) |
| §6.5.2, p. 244 | finite-horizon interior FOCs are the Euler equations | `equation_6_32_euler` (`eulerFinObj`, `IsEulerFinMax`, `eulerFinObj_update`) |
| (6.32), p. 244 | boundary condition `x*(T+1) ≥ 0`, `βᵀU_y·x*(T+1) = 0` | `equation_6_32` (also `U_y ≤ 0`) |
| Example 6.6, p. 244 | growth: `k*(T+1) = 0` | `example_6_6`; also `turnpike_terminal_zero` |
| pp. 244–245 | heuristic TVC; the two TVC forms are equivalent | `equation_6_26_alt` |
| (6.33)–(6.35), pp. 245–246 | the growth model and its Bellman equation | EG `Feasible`, `welfare`, `value`; `proposition_6_1` (Bellman part) |
| Assumption 3′, p. 246 | `u : [c̲, ∞) → ℝ`, `G(k) = [0, f(k)+(1−δ)k−c̲]` | refuted (G empty near 0): `assumption_3_prime_printed_false` |
| p. 246 (box argument) | `k̄` with `δk̄ = f(k̄)`; `k(t) ≤ max{k(0), k̄}`; consumption bound | `optimalGrowth_exists_kbar`, `optimalGrowth_box` |
| Proposition 6.1, pp. 246–247 | solution exists; `V` strictly increasing, concave; `s(k)` nondecreasing | `proposition_6_1` (`s` even strictly increasing: `optimalGrowth_policy_strictMonoOn`, `optimalGrowth_policy_zero`) |
| proof of Prop 6.1, (6.36), p. 247 | monotone savings from strict concavity of `u` | `optimalGrowth_argmax_monotone` |
| Proposition 6.2, p. 247 | `V` differentiable | `proposition_6_2` (with envelope formula) |
| p. 248 | envelope `V'(k) = [f'(k)+1−δ]u'(c)` | `proposition_6_2` |
| (6.37), p. 248 | Euler equation of the growth model | `equation_6_37` |
| (6.38), p. 248 | unique `k*` with `β[f'(k*)+1−δ] = 1` | `equation_6_38` |
| p. 248 | `k*` independent of preferences | `equation_6_38_preference_free` |
| Proposition 6.3, p. 248 | unique steady state; monotone convergence | `proposition_6_3` |
| Proposition 6.4, p. 249 | `c(k)` nondecreasing; `c(t) ↑/↓ c* = f(k*) − δk*` | `proposition_6_4`, `optimalGrowth_steady_consumption` |
| Turnpike remark + Fig. 6.1, pp. 249–250 | finite-horizon paths approach the infinite-horizon path / `k*` | `turnpike_tendsto`, `turnpike_welfare_tendsto`, `turnpike_tail_bound`, `turnpike_exists`, `turnpike_continuousOn` (`turnpikeObjective`, `IsTurnpikeOptimal`); Figure 6.1 not formalised (picture) |
| Definition 6.3, p. 251 | competitive equilibrium | `definition_6_3` (`ceReturn`, `ceWage`, `ceConsumption`, `ceFeasible`, `IsHouseholdOptimal`) |
| (6.39)–(6.40), p. 251 | prices; household budget = resource constraint | `equation_6_40_clearing`, `ce_resources_le` |
| (6.41), p. 251 | steady state `(1 + r)β = 1` | `equation_6_41_steady` |
| (6.42), p. 252 | equilibrium Euler equation = (6.37) | `equation_6_42`; printed (6.39)+(6.41) refuted `equation_6_39_printed_false` |
| p. 252 | CE path = optimal path (welfare theorems) | `competitiveEquilibrium_isOptimal`, `optimal_isCompetitiveEquilibrium`, `ce_household_bound`, `exercise_6_20` |
| Instance (non-vacuity) | `√` model | `optimalGrowth_sqrt_primitives` (+ `optimalGrowth_sqrt_hasDerivAt`, `optimalGrowth_deriv_sqrt`, `optimalGrowth_deriv_sqrt_pos`, `optimalGrowth_deriv_sqrt_cont`, `optimalGrowth_deriv_sqrt_inada0`, `optimalGrowth_deriv_sqrt_inadaTop`), `growthNoDiff_sqrt_hyp` |

## Exercises

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| Exercise 6.1, p. 254 | growth model satisfies Assumptions 6.1–6.5 | `exercise_6_1` (on `[0, k̄]`), `growthDP_assumption_6_2`–`growthDP_assumption_6_5`, `growthDP_G_eq`, `exercise_6_1_instance`; `exercise_6_1_printed_false` |
| Exercise 6.2, p. 254 | `Tⁿ` contraction ⇒ unique fixed point | `exercise_6_2` |
| Exercise 6.3, p. 254 | `d(Tⁿz, z′) ≤ βⁿd(z, z′)`; use in numerics | `exercise_6_3` (corrected, with a priori and a posteriori error bounds); `exercise_6_3_printed_false` |
| Exercise 6.4(1), p. 254 | claims of Example 6.3; unique continuous solution | `exercise_6_4_1`, `example_6_3` |
| Exercise 6.4(2), p. 254 | `‖T²g − T²g̃‖ ≤ M²s²/2 ‖g − g̃‖` | `exercise_6_4_2` |
| Exercise 6.4(3), p. 254 | `‖Tⁿg − Tⁿg̃‖ ≤ Mⁿsⁿ/n! ‖g − g̃‖` | `exercise_6_4_3`, `contraction_picard_iterate_pointwise` |
| Exercise 6.4(4), p. 255 | unique solution on `[0, s]` for every `s` | `exercise_6_4_4` |
| Exercise 6.5(1)–(2), p. 255 | IFT by contraction `Ty = y − φ(y, ·)/M` | `exercise_6_5_T`, `exercise_6_5` (on `C[a,b]`, modulus `1 − m/M`); `exercise_6_5_printed_false` |
| Exercise 6.6, p. 255 | `T` in (6.15) is a contraction | `exercise_6_6` |
| Exercise 6.7(1), p. 255 | `k(t+1) = αβk(t)^α` → `k*` monotonically; consumption | `exercise_6_7_1` (`logSteady`, `logSteady_pos`, `log_logSteady`, `logGrowth_log_gap`) |
| Exercise 6.7(2), p. 255 | guess `ax^α+bx+c` ⇒ `b = c = 0`, `a = αβ` | `exercise_6_7_2` |
| Exercise 6.7(3), p. 255 | guess `V = A ln x` ⇒ explicit solution | `exercise_6_7_3` (with `example_6_4` for `V`) |
| Exercise 6.8, p. 255 | "`a < k̄⁻¹` ⇒ utility increasing" | refuted `exercise_6_8_printed_false`; corrected `exercise_6_8_increasing` |
| Exercise 6.8(1)–(2), p. 255 | DP formulation; unique `V`, `π` | not formalised: the constraint set `[0, min{Ak, k̄}]` does not fit SLP's `GrowthHyp` (needs `f` strictly increasing with `f(k̄) ≤ k̄`), and Theorems 6.3–6.4 belong to §6.2 (other module); (1) is the formulation used in `exercise_6_8_3` |
| Exercise 6.8(3), p. 255 | explicit `V`, `π` | `exercise_6_8_3_euler` (linear policy solves the Euler equation for any `A ≠ 1`); `exercise_6_8_3` (`βA = 1`: `c = (A−1)k`, `V = u((A−1)k)/(1−β)`, optimal) |
| Exercise 6.9, p. 256 | `∂²U/∂x∂y ≥ 0` ⇒ `π` nondecreasing | `exercise_6_9` (with `G` ascending), `exercise_6_9_increasing_differences` |
| Exercise 6.10, p. 256 | Euler without TVC can be suboptimal | `exercise_6_10` |
| Exercise 6.11, p. 256 | Euler + TVC sufficient with time-varying `G(x,t)` | `exercise_6_11` |
| Exercise 6.12(1), p. 256 | time-varying wages: same Euler, (6.31) | `exercise_6_12_1` |
| Exercise 6.12(2), p. 256 | expression for `c(0)`; effect of `a(0)` | `exercise_6_12_2` (budget identity, IBC), `exercise_6_12_2_initial` (`c(0)` rises with `a(0)`), `cs_pdv_determines`, `cs_euler_order` |
| Exercise 6.12(3), p. 257 | log utility: closed form `c(0)` | `exercise_6_12_3` |
| Exercise 6.12(4), p. 257 | same PDV of earnings ⇒ same consumption | `exercise_6_12_4`; economic intuition not formalised |
| Exercise 6.13(1), p. 257 | `r ≤ β⁻¹−1` ⇒ `a(t) ∈ (0, ā)` | refuted for `r < β⁻¹−1`: `exercise_6_13_1_printed_false` (Euler paths), `exercise_6_13_1_optimal_printed_false` (optimal plans with positive consumption; uses `cs_euler_necessary`, `cs_summable`, `CsFeasible`, `csWelfare`, `cs_euler_power`); corrected (`r = β⁻¹−1`): `exercise_6_13_1` |
| Exercise 6.13(2), p. 257 | `r > β⁻¹−1` ⇒ no bounded `ā` | `exercise_6_13_2` |
| Exercise 6.14, p. 257 | undiscounted cake eating has no optimum | `exercise_6_14` (with `u(0) = 0`; `CakeFeasible`); printed version refuted `exercise_6_14_printed_false` |
| Exercise 6.15(1)–(2), p. 257 | DP formulation; unique `V`, strictly concave; `π` continuous, increasing | `exercise_6_15_2` (SLP §5.1 hypotheses, `f` strictly concave) |
| Exercise 6.15(3), p. 258 | when is `V` differentiable | `exercise_6_15_3` (Inada + differentiability) |
| Exercise 6.15(4), p. 258 | Euler equation | `exercise_6_15_4`, `optimalGrowth_resources_one` |
| Exercise 6.15(5), p. 258 | TVC needed | `exercise_6_15_5` (TVC holds on the optimum; Euler + TVC sufficient), with `exercise_6_10` |
| Exercise 6.16, p. 258 | proof of Prop 6.4 | `exercise_6_16` |
| Exercise 6.17, p. 258 | turnpike: `|k^T(t₀) − k*| < ε`; `k^T(T) = 0` | `exercise_6_17`, `turnpike_terminal_zero`; "looks as in Figure 6.1" not formalised (pictorial) |
| Exercise 6.18, p. 258 | Inada ⇒ `s(ε) > ε` for small `ε` | `exercise_6_18` |
| Exercise 6.19, p. 258 | Prop 6.1 without differentiability of `u` | `exercise_6_19` (`growthNoDiff_max`, `optimalGrowthExt`, `optimalGrowthExt_of_mem`, `optimalGrowthExt_strictConcaveOn`) |
| Exercise 6.20, p. 258 | CE path = optimal path | `exercise_6_20` |
