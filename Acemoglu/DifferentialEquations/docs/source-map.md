# Source map: Acemoglu Appendix B

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Appendix Chapter B, "Review of Ordinary Differential Equations", MS pp.
1160–1178. Pages are the manuscript's printed pages ("MS p."); numbering of results matches the
published book. Lean names are relative to `Acemoglu.DifferentialEquations`. Departures from the
book are in [corrections](corrections.md).

## §B.1–B.5 Eigenvalues, integrals, linear and nonlinear differential equations (`IntegralsEigen`, `LinearODE`, `NonlinearSeparable`)

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| §B.1, p. 1161 | invertible ⇔ `det A ≠ 0` ⇔ `Av = 0` only for `v = 0`; `A⁻¹A = I` | `section_B_1_isUnit_iff_det_ne_zero`, `section_B_1_det_ne_zero_iff_ker`, `section_B_1_inv_mul` |
| §B.1, p. 1162 | eigenvalue: `det(A - ξI) = 0`; invertible ⇒ no zero eigenvalue | `section_B_1_eigenvalue_ne_zero` (complex `ξ`) |
| §B.1, p. 1162 | eigenvectors closed under scaling | `section_B_1_eigenvector_smul` |
| §B.1, p. 1162 | `n` distinct real eigenvalues ⇒ `P⁻¹AP = D`, `P` = eigenvectors | `section_B_1_diagonalize`, `section_B_1_diagonalize_of_det` |
| §B.1, p. 1162 (complex/repeated eigenvalues remark) | narrative | not formalised: informal remark |
| (B.1), p. 1163 | Riemann sums / Riemann integral | not formalised: definition; Mathlib's interval (Lebesgue) integral used throughout |
| Thm B.1, p. 1163 | `F(x) = ∫_a^x f` continuous; `F'(x₀) = f(x₀)` where `f` continuous | `theorem_B_1` (endpoints one-sided), `theorem_B_1_interior` |
| Thm B.2, p. 1163 | continuous `f` has primitive `F`, `∫_a^b f = F(b) - F(a)` | `theorem_B_2`, `theorem_B_2_antiderivative` |
| Thm B.3, p. 1164 | integration by parts | `theorem_B_3` |
| Thm B.4, p. 1164 | Leibniz's rule | corrected `theorem_B_4` (variable limits), `theorem_B_4_const`, `theorem_B_4_dominated`; counterexample `theorem_B_4_printed_false` (`leibnizBump`, `leibnizBump_integral`, `leibnizBump_eventually_zero`); helper `leibniz_boundary_hasDerivAt_zero` |
| Indefinite/improper integrals, p. 1164 | narrative | not formalised: definitions only |
| (B.2), p. 1164 | `ẋ = g(x,t)` as limit of difference quotients | not formalised: heuristic motivation |
| (B.3), p. 1165 | n-th order equations reduce to first-order systems | `higherOrderSystem`, `exercise_B_2`, `exercise_B_2_of_system` |
| initial value problem / general vs particular solution, p. 1165 | definitions | not formalised: definitions (used implicitly: all solution statements are IVPs on ℝ) |
| (B.4), p. 1165 | `ẋ = a(t)x + b(t)` | `equation_B_11`, `exercise_B_4` |
| (B.5)–(B.6), pp. 1165–1166 | `ẋ = ax` solved by `c e^{at}`, `c = x₀`, unique | `equation_B_6`, `equation_B_6_unique` |
| text before (B.6), p. 1165 | "divide by `ẋ`" (misprint) | corrected `equation_B_6_log_deriv` (divide by `x`) |
| (B.7)–(B.8), p. 1166 | `ẋ = a(t)x` solved by `c exp ∫_0^t a`, `c = x₀` | `equation_B_8`, `equation_B_8_unique` (continuous `a`) |
| (B.9)–(B.10), p. 1166 | `ẋ = ax + b`, `x = -b/a + (x₀ + b/a)e^{at}` | `equation_B_10` (iff, `a ≠ 0`), `equation_B_10_needs_a_ne_zero` |
| steady state, pp. 1166–1167 | `x* = -b/a` unique steady state | `equation_B_10_steady_state` |
| stability, p. 1167 | converges if `a < 0`, diverges if `a > 0` | `equation_B_10_stable`, `equation_B_10_unstable` |
| (B.11), p. 1167 | general solution of (B.4), `c = x₀` | `equation_B_11`, `exercise_B_4` |
| no steady state for (B.4), p. 1167 | narrative | not formalised: informal remark |
| existence + uniqueness of linear solutions, p. 1167 | linear equations have unique solutions | scalar: `equation_B_11` + `exercise_B_4`; systems: `linearODE_unique`, `equation_B_12`, `theorem_B_6` |
| (B.12), p. 1167 | `ẋ = Ax` always has a unique solution | `equation_B_12` (`x(t) = exp(tA)x₀`, any Banach space, so `n × n` matrices via `matrixCLM`) |
| Thm B.5, pp. 1167–1168 | distinct real eigenvalues ⇒ unique solution `Σ c_j e^{ξ_j t} v_j` | `theorem_B_5` (with `c = P⁻¹x₀`), helper `linearODE_eigen_expansion_hasDerivAt` |
| (B.13), p. 1168 | `ż = Dz` | used inside the proof route via `section_B_1_diagonalize`; uniqueness proved directly by `linearODE_unique` |
| after Thm B.5, p. 1168 | stable iff eigenvalues negative; `m` negative ⇒ `m`-dim stable subspace | `theorem_B_5_stable`, `theorem_B_5_tendsto_zero_iff` (converges iff `c_j = 0` for `ξ_j ≥ 0`, i.e. `x₀` in the span of the negative-eigenvalue eigenvectors; the dimension count is not stated as `finrank`) |
| (B.14), p. 1168 | `ẋ = A(t)x + B(t)` | `theorem_B_6` (with `B(t)` a vector, see Correction 4) |
| (B.15), p. 1169 | state-transition matrix | `IsStateTransition`; instances `equation_B_15_const` (`exp((t-s)A)`), `equation_B_15_scalar` (`exp(∫_s^t a)·I`, time-varying); properties `equation_B_15_mul`, `equation_B_15_mul_swap` |
| (B.16)–(B.17), p. 1169 / Ex B.6 | `x̂(t) = Φ(t,s)x̂(s)` | `exercise_B_6` |
| fundamental set, (B.18), p. 1169 / Ex B.7 | `Φ(t,s) = X(t)X(s)⁻¹` | `exercise_B_7` (assuming `X(s)` invertible), `equation_B_18_isUnit` (then `X(t)` invertible for all `t`) |
| Thm B.6, (B.19), pp. 1169–1170 | variation of constants | `theorem_B_6` (solution, initial value, uniqueness); helper `linearODE_stateTransition_continuous_snd` |
| (B.20) + linearisation, p. 1170 | `ẋ = G(x)`; `G(x) = DG(x*)(x-x*) + o(‖x-x*‖)` | `section_B_4_linearisation` |
| hyperbolic steady state, p. 1170 | no eigenvalue with zero real part | `IsHyperbolic` |
| local stability via linearisation, p. 1170 (basis of Thms 2.5, 7.19) | negative real parts ⇒ locally asymptotically stable | dissipative case here: `section_B_4_local_stability` (`⟪Lv,v⟫ ≤ -μ‖v‖²`), instance `section_B_4_local_stability_tanh`; general Hurwitz case in AcemogluSolow (`HurwitzLocalStability`): `Acemoglu.Solow.section_B_4_local_stability_hurwitz` (`‖exp(tL)‖ → 0`, `‖x(t)−x*‖² ≤ C‖x(0)−x*‖²e^{−μt}`), `Acemoglu.Solow.section_B_4_local_stability_hurwitz_matrix` (Euclidean ℝⁿ, `DG(x*)` a Hurwitz matrix), instance `Acemoglu.Solow.section_B_4_local_stability_hurwitz_jordan`; unit constant impossible in general: `Acemoglu.Solow.section_B_4_unit_constant_dissipative`, `Acemoglu.Solow.section_B_4_unit_constant_fails_jordan` |
| Thm B.7 (Grobman–Hartman), p. 1170 | topological conjugacy near hyperbolic steady state | stated: `GrobmanHartmanConclusion`, `GrobmanHartmanStatement`; general proof deferred (decision 6); instances `theorem_B_7_linear`, `theorem_B_7_tanh` (+ `theorem_B_7_tanh_deriv`) |
| (B.20), p. 1170 (supporting result for Thms B.7, 7.19, 7.2; not stated in the book) | `ẋ = G(x)`, `G` C¹: solutions from near `ξ₀` exist on `[0,T]`, and `ξ ↦ φ(t,ξ)` is C¹ and strictly differentiable, with derivative the solution of `Ẏ = DG(φ)Y`, `Y(0) = I` | flow `odeFlow` (`odeFlow_spec`, `odeFlow_eqOn`, `flowDiff_unique`); (i) `flow_exists_nhds`, `flow_domain_isOpen`; variational equation `variationalField`, `variationalFlow`, `variational_equation`, `variationalFlow_eqOn`; (ii) `flow_hasFDerivAt`, `flow_fderiv_eq`, `flow_hasFDerivAt_uniform`; (iii) `flow_strict_estimate`, `flow_hasStrictFDerivAt`, `variationalFlow_uniform_continuous`, `flow_fderiv_continuousOn`, `flow_contDiffAt_one`, `flow_contDiffOn_one`; ℝⁿ book form `equation_B_20_flow_differentiable`; instance `flow_linear_solution`, `flow_linear_fderiv` (`D_ξφ(t) = e^{ct}I` for `G = c·id`) |
| (B.21), p. 1171 | separable equations: `∫dx/f(x) = ∫h(t)dt` | `section_B_5_separable` |
| Example B.1, p. 1171 | `x = √(t⁴+t³+t²+t+1)` | `example_B_1`, `example_B_1_unique`, `example_B_1_poly_pos`; misprint `example_B_1_printed_false` |
| (B.22)–(B.23), p. 1172 | exact equations: `F(x̂(t),t)` constant | `section_B_5_exact` |
| Example B.2, p. 1172 | `x̂ = exp(t⁻²)` | `example_B_2_exact_form`, `example_B_2`, `example_B_2_unique` |
| Ex B.1, p. 1177 | `∫_a^b ln x = [x ln x - x]_a^b` | `exercise_B_1` (by Thm B.3, `0 < a ≤ b`), `exercise_B_1_mathlib` |
| Ex B.2, p. 1177 | n-th order as first-order system | `higherOrderSystem`, `exercise_B_2`, `exercise_B_2_of_system` |
| Ex B.3, p. 1177 | derive (B.10) via substitution | `exercise_B_3` (corrected `y = x + b/a`), `equation_B_10`; `exercise_B_3_printed_false` |
| Ex B.4, p. 1177 | (B.11) is the general solution of (B.4) | `exercise_B_4` (+ `equation_B_11`) |
| Ex B.5, p. 1177 | (B.12) satisfies the hypotheses of Thm B.10 | `exercise_B_5` (continuity + Lipschitz) |
| Ex B.6, p. 1177 | verify (B.17) | `exercise_B_6` |
| Ex B.7, p. 1177 | prove (B.18) | `exercise_B_7`, `equation_B_18_isUnit` |
| Ex B.8, p. 1177 | CRRA utilities | `exercise_B_8` (`r ≠ 1`), `exercise_B_8_log` (`r = 1`), converses `exercise_B_8_converse`, `exercise_B_8_log_converse` |

## §B.6–B.8 Existence and uniqueness, continuity, difference equations (`ExistenceUniqueness`, `DifferenceEquationsB`)

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| (B.24), (B.25), MS p. 1173 | IVP `ẋ = g(x,t)`, `x(0)=x₀` (scalar / ℝⁿ) | `IsIVPSolutionOn` (derivatives within the time set, values in `X`) |
| Definition B.1, MS p. 1173 | Lipschitz condition on strip `X × D` (scalar) | `definition_B_1`; instance `definition_B_1_affine` |
| Definition B.2, MS p. 1174 | Lipschitz condition on strip, systems | `definition_B_2`; instance `definition_B_2_affine` |
| Theorem B.8 (Picard I), MS p. 1173 | local unique solution on `[-δ, δ]` | `theorem_B_8` (x₀ interior to X); `theorem_B_8_printed_false` |
| Theorem B.9, MS p. 1173 | unique solution on all of compact D | `theorem_B_9` (X = ℝ); X open: `theorem_B_9_open` (iff the solutions stay in a compact K ⊆ X), instance `theorem_B_9_open_logistic`; X = [l, u] with g(l,·) ≥ 0 ≥ g(u,·), D = [0, b]: `theorem_B_9_invariant_interval`, instance `theorem_B_9_invariant_interval_logistic`; as printed false: `theorem_B_9_printed_false` |
| Text after B.9, MS p. 1173 | proofs via contraction (Ex 6.4) | not formalised: pointer; proof here via Mathlib `IsPicardLindelof` + Grönwall |
| Theorem B.10 (Picard II), MS p. 1174 | local, systems | `theorem_B_10` (x₀ interior to X) |
| Theorem B.11, MS p. 1174 | compact D, systems | `theorem_B_11` (X = ℝⁿ); X open: `theorem_B_11_open` (iff, as B.9), instance `theorem_B_11_open_logistic`; as printed false: `theorem_B_11_printed_false` |
| Theorem B.12 (Peano), MS p. 1174 | continuity of g ⇒ a solution through each point | `theorem_B_12 : theorem_B_12_conclusion g X a b` (X open, g continuous on X × [a, b]); general: `peano_existence` (X ∈ 𝓝 x₀, any finite-dimensional E), `peano_existence_of_isOpen`, `peano_exists_closedBall`; earlier instances `theorem_B_12_of_locally_lipschitz`, `theorem_B_12_sqrt`; for non-open X false: `theorem_B_12_printed_false` |
| "extended to systems" (B.12), MS p. 1174 | Peano for systems | `theorem_B_12_system : theorem_B_12_system_conclusion G X a b` (ℝⁿ = `Fin n → ℝ`, X open); `theorem_B_12_system_univ` (X = ℝⁿ) |
| Theorem B.13, MS p. 1174–1175 | continuous dependence on g and x₀ | under uniqueness (Kamke): `theorem_B_13_kamke` (g continuous, `KamkeUniqueness`), general `kamke_continuous_dependence` (finite-dimensional E, any t₀ ∈ [a, b]); Lipschitz case: `theorem_B_13`, and Lipschitz ⇒ Kamke's hypothesis `kamkeUniqueness_of_definition_B_1`, `kamkeUniqueness_of_lipschitz`; non-Lipschitz instance `theorem_B_13_kamke_sqrt` (ẋ = 2√\|x\|, x(0) = 1 on [0, 1]); as printed false: `theorem_B_13_printed_false`; X open, g continuous on X × D only, with existence of the perturbed solution: `theorem_B_13_kamke_open` (`KamkeUniquenessOn`), general `kamkeOpen_continuous_dependence`, `kamkeOpen_norm_sub_lt`; instance `theorem_B_13_kamke_open_singular` |
| "extended to systems" (B.13), MS p. 1175 | continuous dependence for systems | `theorem_B_13_kamke_system` (Kamke), `theorem_B_13_system` (Lipschitz); X ⊆ ℝⁿ open: `theorem_B_13_kamke_open_system` |
| §B.8 scalar `x(t+1)=ax(t)+b`, MS p. 1175 | closed form (a = 1 and a ≠ 1) | `text_B_8_scalar_solution` (a ≠ 1 via Miao `eq_1_3`) |
| §B.8, MS p. 1175 | x* = b/(1−a) steady state; |a|<1 ⇒ x(t) → x*; |a|>1 ⇒ diverges | `text_B_8_scalar_steady_state`, `text_B_8_scalar_tendsto` (Miao `eq_1_3_tendsto`), `text_B_8_scalar_diverges` (Miao `eq_1_3_diverges`; `|x(t)| → ∞` when x₀ ≠ x*) |
| Theorem B.14, MS p. 1175–1176 | distinct real eigenvalues ⇒ x(t) = Σ cⱼ ξⱼᵗ vⱼ, unique | `theorem_B_14` (∃! c), `theorem_B_14_solves` |
| Text before B.15, MS p. 1176 | Φ(t,s) = X(t)X(s)⁻¹, Φ(t,t) = I | `diffEqB_stateTransition` (product form), `diffEqB_stateTransition_self`, `diffEqB_stateTransition_succ`, `diffEqB_stateTransition_fundamental` (X(t) = Φ(t,s)X(s)), `theorem_B_15_fundamental_inverse` (needs A(t) invertible); `theorem_B_15_printed_false`, `theorem_B_15_printed_false_singular` |
| Theorem B.15, MS p. 1176 | x(t) = Φ(t,0)x₀ + Σ_{s<t} Φ(t,s+1)B(s) | `theorem_B_15` |
| Theorem B.16, MS p. 1177 | x(t+1) = G(x(t)) has a unique solution | `theorem_B_16` |
| Exercise B.9, MS p. 1178 | prove Theorem B.15 | `exercise_B_9` |
| Exercise B.10, MS p. 1178 | nth-order difference equation, unique solution | `exercise_B_10` (H takes t), `exercise_B_10_autonomous`; solution `exerciseB10Solution` |

Generic machinery (any real normed space `E`, used for the scalar and ℝⁿ statements):
`existUniq_eqOn` (uniqueness, Grönwall), `existUniq_hasDerivWithinAt_neg` (time reversal),
`existUniq_norm_sub_le_right`, `existUniq_norm_sub_le` (two-sided Grönwall a-priori bound),
`existUniq_exists_local` (Picard–Lindelöf on `[a,b] ∩ [t₀−δ, t₀+δ]`, solution in a ball; E proper),
`existUniq_exists_global` (global existence on compact `[a,b]` for globally Lipschitz g, by truncating
g with a 1-Lipschitz ball retraction and showing via Grönwall that the solution never reaches the
truncation radius), `existUniq_retract_real`, `existUniq_retract_pi` (clamp retractions for ℝ and
ℝⁿ with sup norm), `existUniq_local_book`, `existUniq_global_book`, `existUniq_continuous_dependence`,
`existUniq_lipschitzOnWith_of_bound`, `existUniq_continuousOn_slice`, `existUniq_isIVPSolutionOn_mono`,
`existUniq_hasDerivAt_mul_abs` (d/du u|u| = 2|u|), `existUniq_sqrt_not_lipschitz`.

Setting choices: ℝⁿ is `Fin n → ℝ` (sup norm; Definition B.2 is norm-independent up to the constant).
Initial time is 0 as in the book; for B.9/B.11/B.13 only `0 ∈ D = [a, b]` is assumed (the book assumes 0
interior). The generic lemmas allow any `t₀ ∈ [a, b]`. Theorem B.13 does not need continuity of `g̃`.
