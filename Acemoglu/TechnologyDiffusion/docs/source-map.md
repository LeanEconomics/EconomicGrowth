# Source map: Acemoglu Chapter 18

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 18, "Diffusion of Technology", MS pp. 701–749. Pages are the manuscript's printed
pages ("MS p."). Lean names are relative to `Acemoglu.TechnologyDiffusion`; names from other projects are qualified.
Departures from the book are in [corrections](corrections.md).

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| §18.1.1, pp. 701–703 | within-industry productivity dispersion, persistence, entry/exit | not formalised: empirical |
| §18.1.2, pp. 703–704 | Griliches hybrid corn, S-shaped diffusion | not formalised: empirical |
| §18.2.1 set-up, p. 704–705 | `yⱼ = Aⱼ f(kⱼ)`, `kⱼ = Kⱼ/(AⱼLⱼ)` | used in `equation_18_1` (`f(k) = F(k,1)`) |
| (18.1), p. 705 | `k̇ⱼ = sⱼ f(kⱼ) − (nⱼ + gⱼ(t) + δ)kⱼ` | `equation_18_1` (from `K̇ = sF(K, AⱼL) − δK`, CRS; EG `hasDerivAt_capitalPerEffectiveWorker`) |
| (18.2), p. 705 | `gⱼ = Ȧⱼ/Aⱼ` | `diffusionTechGrowth`, `equation_18_2_rate` (`gⱼ = σ(1/a − 1) + λ = ȧ/a + g`) |
| (18.3), p. 705 | `Ȧⱼ = σⱼ(A − Aⱼ) + λⱼAⱼ`, `σⱼ > 0`, `λⱼ ∈ [0, g)` | hypothesis of `equation_18_4`, `equation_18_2_rate`; steady-state solution in `proposition_18_1_growth` |
| p. 705–706 | `Aⱼ ≤ A`; `Aⱼ(t) < A(t)` persists | `diffusion_gap_le_one` (`a* < 1`, `a(0) ≤ 1 ⇒ a(t) ≤ 1`, all `t ≥ 0`); strict version from `diffusion_gap_bounds` (`a(t) ≤ max(a(0), a*)`) |
| p. 706 | backward countries grow faster | `diffusion_growth_strictAnti` |
| (18.4), p. 706 | `ȧⱼ = σⱼ − (σⱼ + g − λⱼ)aⱼ` | `equation_18_4` |
| p. 707 | block recursiveness; `gⱼ = ȧⱼ/aⱼ + g` | `equation_18_2_rate`; the structure of `proposition_18_1` |
| p. 707 | world (steady-state) equilibrium definitions | not formalised separately: the steady-state clause of `proposition_18_1` |
| Prop 18.1, (18.5), pp. 707–708 | unique SS, `a* = σ/(σ+g−λ)`, `s f(k*)/k* = n+g+δ`; global stability; growth at `g` | `proposition_18_1` (unique SS of the pair; positivity; `a → a*`, `gⱼ → g`, `k → k*`); `proposition_18_1_growth`; `proposition_18_1_instance` (non-vacuity); pieces `diffusionGapStar`, `diffusionGapStar_spec`, `diffusionGapStar_pos`, `diffusionTechGrowth_star`, `diffusion_gap_closed_form`, `diffusionGapPath_solves`, `diffusion_gap_bounds`, `diffusion_gap_tendsto`, `diffusion_growth_tendsto` |
| Prop 18.1 proof, p. 708 ("global stability of k follows") | non-autonomous Solow equation converges | `diffusion_nonautonomous_convergence` (with `diffusion_capital_pos`, `diffusion_eventually_le`, `diffusion_eventually_ge`) |
| Prop 18.2, p. 708 | `yⱼ*` ↑ in `σⱼ, λⱼ, sⱼ`, ↓ in `nⱼ, δ`; independent of other countries | `diffusionIncomeStar`, `proposition_18_2` (strict monotonicity), `proposition_18_2_independent`; helpers `diffusionGapStar_strictMono_sigma`, `diffusionGapStar_strictMono_lambda` |
| p. 709 (no interaction across countries) | narrative | content of `proposition_18_2_independent` |
| (18.6), p. 709 | CRRA objective with discount `ρ − nⱼ` | via Ch 8 `CassPrimitives … (crraUtility θ) (ρ − n − (1 − θ)g) (n + g + δ)`; correction `proposition_18_3_needs_rho_gt_n` |
| p. 709 | resource constraint `k̇ⱼ = f(kⱼ) − cⱼ − (nⱼ + gⱼ(t) + δ)kⱼ` | `section_18_2_2_resource`; `diffusionRamseyPath` |
| Prop 18.3 proof, p. 710 | Euler equation with `gⱼ(t)` | `section_18_2_2_euler` (`ċ/c = (r − ρ)/θ − gⱼ`) |
| Prop 18.3, pp. 709–710 | unique SS, `f'(k*) = ρ+δ+θg`, consumption grows at `g`; global saddle-path stability | **`proposition_18_3_unconditional`** (assembled, no saddle hypothesis; needs `a(0) > 0`); `proposition_18_3_steady_state` (Ch 8 `proposition_8_6`), `proposition_18_3_limit` (only possible limit); global saddle path `diffusionSaddleStatement_global` (every continuous `gⱼ → g`), `diffusionSaddleStatement_gap` (the country's own `gⱼ`), `diffusionSaddle_from_date`; uniqueness `diffusionSaddle_unique`, `diffusionSaddle_existsUnique_c0`; `diffusionSaddleStatement_false_of_gap_nonpos` (`a(0) ≤ 0`); instances `proposition_18_3_unconditional_instance` (non-constant `gⱼ`), `proposition_18_3_unconditional_numbers`. Earlier: `proposition_18_3` (saddle path as hypothesis), `diffusionSaddleStatement_const`, `diffusionSaddleStatement_at_gap_star`, `proposition_18_3_instance`, `diffusionSaddleStatement_local`, `proposition_18_3_local`, `proposition_18_3_local_instance` (local, via the stable manifold theorem); `diffusionSaddleStatement_local_unique`, `dslSmallLip_hasStrictFDerivAt` (unique among all paths staying nearby, whatever `c(T)`); `diffusionSaddleLocalStatement_general` (local statement without `f''(k*) < 0`) |
| p. 710 (TVC remark) | growth must not violate TVC | `exercise_18_8_1` |
| §18.2.3, pp. 710–712 | `σⱼ = σ(hⱼ)` increasing ⇒ `yⱼ*` increasing in `hⱼ` | `section_18_2_3_nelson_phelps` |
| §18.2.3, pp. 710–712 | Becker–Mincer vs Nelson–Phelps–Schultz, externalities | not formalised: interpretive |
| §18.2.4, pp. 712–713 | Parente–Prescott barriers (low `σⱼ`) | not formalised: narrative (formal content is `proposition_18_2`, `σ` part) |
| §18.3 intro, p. 713 | narrative | not formalised: narrative |
| (18.7), p. 713 | `Y_j = (1−β)⁻¹(∫x^{1−β})L_j^β`; with `x = L_j`, `Y_j = N_jL_j/(1−β)`, `π_j = βL_j` | `equation_18_7` (from Ch 13 `equation_13_2`, `equation_13_12`, `equation_13_10_11`) |
| p. 713 | monopoly price 1 at `ψ = 1−β` | Ch 13 `exercise_13_2`, `equation_13_9` (used via `equation_18_7`) |
| (18.8), p. 714 | `C_j + X_j + ζ_jZ_j ≤ Y_j` ⇔ `C_j + ζ_jZ_j = κ_jN_j` (with equality) | `equation_18_8`; field `TechTransferEquilibrium.resource` |
| (18.9), p. 714 | `Ṅ_j = η_j(N/N_j)^φZ_j` | field `TechTransferEquilibrium.ndot` |
| (18.10), p. 714 | `Ṅ = gN` | `techTransfer_world`, `equation_18_10`, `techTransfer_world_pos` |
| p. 714 | `π_j = βL_j`; `V_j* = βL_j/r_j*` | `equation_18_7`; `techTransfer_steady_core` (V constant, `r = η(1/ν)^φπ̄/ζ`) |
| equilibrium (per country, given world path), pp. 713–715 | | `TechTransferEquilibrium`, `techTransferEquilibrium` (book `π̄ = βL`, `κ = β(2−β)L/(1−β)`); link to Ch 13: `techTransfer_toLabEquip`, `techTransfer_ofLabEquip` |
| (18.11), p. 715 | free entry ⇔ `ν* = (η_jβL_j/(ζ_jr*))^{1/φ}`, `r* = ρ+θg` | `equation_18_11`, `techTransfer_nu`, `techTransfer_nu_rpow`, `techTransfer_inv_nu_rpow`, `techTransfer_rstar` |
| p. 715 | higher `η`, `L`, lower `ζ` ⇒ more advanced (scale effect) | `equation_18_11_comparative` |
| Prop 18.4 (1), p. 715 | unique steady state with relative levels (18.11), common growth `g` | `proposition_18_4` (existence ∧ uniqueness), `proposition_18_4_unique`, core `techTransfer_steady_core`; `techTransfer_book_kappa` (C>0 automatic in book); necessity of `ρ > (1−θ)g`: `proposition_18_4_condition_necessary` |
| Prop 18.4 (2), p. 715 | global saddle-path stability, `N_j → ν_j*N` from any initial conditions | reduced dynamics `techTransfer_reduced_dynamics` (`techTransfer_F1`, `techTransfer_F2`, `techTransfer_m_hasDerivAt`), steady state `techTransfer_steady_FG`; **local** saddle: `techTransfer_jacobian`, `proposition_18_4_local`, `techTransfer_saddle_eigen`; **global: deferred hypothesis** `techTransfer_GlobalStability` (binding-entry equilibria), applied in `proposition_18_4_stability`; proved instance `techTransfer_globalStability_instance` (θ = 1, κ = π̄), non-vacuity `techTransfer_globalStability_instance_nonvacuous` |
| pp. 715 (after proof) | narrative | not formalised: narrative |
| §18.3.2 opening, p. 716 | narrative (growth-rate differences) | not formalised: narrative |
| (18.12), p. 716 | `N = J⁻¹ΣN_j` ⇒ on a steady state `J⁻¹Σν_j = 1` | `equation_18_12`; world SS `worldGrowth_steadyState` |
| p. 717 | value `βL_j/r*`, ν_j from (18.11) given g | `worldGrowth_Psi_eq_nu` |
| (18.13), p. 717 | `J⁻¹Σ(η_jβL_j/(ζ_j(ρ+θg)))^{1/φ} = 1`; LHS strictly decreasing ⇒ ≤ 1 root | `worldGrowth_Psi`, `worldGrowth_a`, `equation_18_13` (StrictAntiOn), `worldGrowth_Psi_const`, `equation_18_13_root` (explicit `g* = (S^φ−ρ)/θ`, `worldGrowth_gstar`, `worldGrowth_S`) |
| (18.14), p. 717 | ⇔ positive world growth | `equation_18_14` (⇔ `g* > 0`), `exercise_18_14` |
| p. 717 | if (18.14) fails, g = 0 | `exercise_18_14_corner`, `worldGrowth_free_entry_iff` |
| Prop 18.5, p. 717 | unique SS world eqm growing at `g*`; ∂g*/∂η_j, ∂g*/∂L_j > 0, ∂g*/∂ζ_j < 0 | `proposition_18_5`, `worldGrowth_steadyState`, `proposition_18_5_comparative`, `worldGrowth_gstar_strictMono` |
| p. 718 | narrative; heterogeneous ρ and local stability remarks (cross-refs misprinted, Corr. 1–2) | see `exercise_18_16`, `exercise_18_17`; narrative not formalised |
| §18.4 intro, pp. 718–719 | narrative | not formalised: narrative |
| §18.4.1, pp. 719–720 | disease example: a free cure for heart attacks raises A only in heart-attack countries | `inappropriate_productivity`, `inappropriate_disease_example` |
| p. 720 | 90% of R&D in OECD; discussion | not formalised: empirical/narrative |
| §18.4.2, p. 720–721 | `A(k|k') = A min{1,(k/k')^γ}`, `y = A(k|k')k^{1−α}` | `basuWeil_A`, `basuWeil_y`, `basuWeil_y_frontier` |
| (18.15), p. 721 | `y = Ak^{1−α+γ}k'^{−γ}` for `k < k'` | `equation_18_15` (for `0 < k ≤ k'`) |
| p. 721 | gap larger when capital gap larger; `λ` × capital ⇒ `λ^{1−α+γ}` × income | `basuWeil_income_ratio` |
| p. 721 | α = 2/3: 8× capital ⇒ 2× income; with γ = 2/3 ⇒ 8× | `section_18_4_2_example` |
| §18.4.3 opening, pp. 721–722 | skill-biased-change evidence, North/South set-up `Hⁿ/Lⁿ > Hˢ/Lˢ` | not formalised: narrative (the skill ordering is the hypothesis `hskill` of `proposition_18_8_2`) |
| (18.16), p. 722 | Cobb–Douglas aggregate `Y = exp ∫₀¹ ln y(i) di`; final-good producer equalises expenditures | `appropriateTech_cobbDouglas_optimal` (budget `∫py ≤ E`, numeraire `∫ln p = 0` ⇒ `exp∫ln y ≤ E`); used in `equation_18_22` |
| (18.17), p. 723 | intermediate technologies with `(1−i)l` and `iωh` and machine varieties | used in `appropriateTech_xL`, `appropriateTech_xH`, `equation_18_18` |
| p. 723 | machine demands `x_L = [p((1−i)l)^β/p^x_L]^{1/β}`, `x_H = [p(iωh)^β/p^x_H]^{1/β}` | `appropriateTech_xL`, `appropriateTech_xH` (from Ch 15 `equation_15_13`); misprint `appropriateTech_xH_printed_false` (Correction 8) |
| p. 724 | monopoly price `ψ/(1−β) = 1` with `ψ = 1−β` | `appropriateTech_monopolyPrice` (Ch 13 `exercise_13_2`) |
| (18.18), p. 724 | `y = p^{(1−β)/β}[N_L(1−i)l + N_H iωh]/(1−β)` | `equation_18_18`; value added per worker `appropriateTech_valueAdded` |
| Prop 18.6, p. 724; Ex 18.21, p. 748 | threshold `I`; `h = 0` below, `l = 0` above; `p = P_L(1−i)^{−β}` / `P_H i^{−β}`; `l = L/I`, `h = H/(1−I)` | `appropriateTech_relProd`, `appropriateTech_relProd_strictMono`, `appropriateTech_threshold`, `proposition_18_6_threshold`, `proposition_18_6_unskilled`, `proposition_18_6_skilled`, `proposition_18_6_prices_L`, `proposition_18_6_prices_H`, `proposition_18_6_labour_L`, `proposition_18_6_labour_H`; equilibrium instance `appropriateTech_price`, `appropriateTech_labL`, `appropriateTech_labH`, `appropriateTech_clearing`, `appropriateTech_wages_sectors`, `appropriateTech_wages_threshold`, `appropriateTech_expenditure` |
| (18.19), p. 724 | `P_H/P_L = ([N_HωH/(1−I)]/[N_L L/I])^{−β}` | `equation_18_19` |
| p. 724 | threshold indifference `P_L(1−I)^{−β} = P_H I^{−β}` | `appropriateTech_threshold_indifferent` |
| (18.20), p. 724 | `P_H/P_L = (N_HωH/(N_L L))^{−β/2}` | `equation_18_20` (with `appropriateTech_price_ratio`) |
| (18.21), p. 725 | `I/(1−I) = (N_HωH/(N_L L))^{−1/2}` | `equation_18_21` (definition `appropriateTech_I`) |
| p. 723 | numeraire `∫₀¹ ln p = 0` | `appropriateTech_numeraire` (with `appropriateTech_log_integrals`, `appropriateTech_logPrice_integrable`) |
| (18.22), p. 725 | `Y = exp(−β)[(N_L L)^{1/2} + (N_HωH)^{1/2}]²` | corrected `equation_18_22` (constant `e^{−1}/(1−β)`, `appropriateTech_output`); `equation_18_22_printed_false` (Correction 7) |
| (18.23), p. 725 | `w_H/w_L = ω(N_H/N_L)^{1/2}(ωH/L)^{−1/2}` | `equation_18_23` (wages `appropriateTech_wL`, `appropriateTech_wH`) |
| p. 725 | the aggregate is a CES with σ = 2 | `equation_18_22` (its form); see also `exercise_18_26_2` |
| p. 725 | `H^s = 0`: a rise in `N_H` does not help the South | not formalised: discussion (immediate from `appropriateTech_output` with `H = 0`, outside the positivity bundle) |
| (18.24), p. 725 | lab-equipment IPF `Ṅ_L = ηZ_L`, `Ṅ_H = ηZ_H` | used only through `π_L = π_H` in `proposition_18_7` (dynamics are Ch 15's) |
| Prop 18.7, p. 726; Ex 18.23, p. 748 | steady state `N_H/N_L = ωHⁿ/Lⁿ` (18.25), `P_H/P_L = (ωHⁿ/Lⁿ)^{−β}`, `(1−Iⁿ)/Iⁿ = ωHⁿ/Lⁿ`, `w_H/w_L = ω` | `proposition_18_7` (profits `appropriateTech_piL`, `appropriateTech_piH`, aggregated over sectors `appropriateTech_piL_integral`, `appropriateTech_piH_integral`). **Not formalised: uniqueness of the full dynamic BGP and global saddle-path stability** (needs Ch 15's transition analysis with the AZ aggregate) |
| p. 726 (proof sketch of 18.7) | relative profitability of skilled workers increasing in `i` | `appropriateTech_relProd_strictMono` (Correction 12: the sketch proves Prop 18.6) |
| p. 726 | net output `NY = Y − X`, `y`, `y^{eff}` | `appropriateTech_netOutput` (`X = (1−β)²Y`), `appropriateTech_machine_quantity` (machine quantity `(1−β)Y`) |
| Prop 18.8 (1), p. 727; Ex 18.24 | `N*_H/N*_L` uniquely maximises `NYⁿ` for given `N_H + N_L` | `proposition_18_8_1` (via `appropriateTech_cs`) |
| Prop 18.8 (2), p. 727; Ex 18.24 | `yₙ > y_s`, `yₙ^{eff} > y_s^{eff}` | `proposition_18_8_2` (needs `ω > 1` for `y`, as the book assumes) |
| p. 727 | AZ quantitative claims | not formalised: quantitative/empirical |
| §18.5 opening, pp. 727–728 | motivation | not formalised: narrative |
| (18.26), p. 728 | preferences, demand `q = A p^{−1/(1−β)}` | used in `equation_18_27` |
| (18.27), p. 729 | `R = A^{1−β}q^β` | `equation_18_27` |
| (18.28)–(18.29), p. 729 | CES over inputs with `N^{κ+1−1/α}`; Cobb–Douglas over activities | `equation_18_38` (symmetric output `N^{κ+1}x`), `equation_18_35` (with `exp∫ln x`) |
| p. 729–730 | restrictions (i)–(ii) on Γ | `aah_GammaRestrictions`, instance `aah_GammaRestrictions_quadratic`, `aah_restriction_ii_of_le`; impossible for `β(κ+1) > 1`: `aah_GammaRestrictions_impossible` (Correction 9) |
| (18.30)–(18.31), p. 730 | payoffs of suppliers and firm | definitions only; used in `equation_18_34`, `equation_18_41` |
| (18.32), p. 730 | revenue with investments `x(i,j)` | `equation_18_35` (symmetric case) |
| (18.33)–(18.34), pp. 730–731 | complete-contract programme, binding participation | `equation_18_34` |
| p. 731 | symmetric investments are optimal (joint concavity) | not formalised separately: the programme is stated for symmetric investments (`aah_completeProfit`) |
| (18.35), p. 731 | `max A^{1−β}N^{β(κ+1)}x^β − ψNx − Γ(N) − w₀N` | `aah_completeProfit`; `equation_18_34`, `equation_18_35` |
| (18.36)–(18.37), p. 731 | FOCs; recursive unique solution | `aah_completeLHS`, `aah_completeConst`, `aah_xhat`, `aah_xhat_foc`, `aah_xhat_eq`, `aah_complete_value`, in `proposition_18_9` |
| (18.38), p. 731 | `P* = (N*)^κ` | `equation_18_38` |
| Prop 18.9, p. 731; Ex 18.27, p. 749 | unique `(N*, x*)`, `∂N*/∂A > 0`, `∂x*/∂A ≥ 0`, `∂/∂α = 0` | corrected `proposition_18_9` (needs `β(κ+1) < 1`), `proposition_18_9_A`, `proposition_18_9_alpha`; `proposition_18_9_printed_false` (β(κ+1) = 1, Correction 9); tools `aah_power_strict_max`, `aah_power_max`, `aah_power_foc_point`, `aah_root_existsUnique`, `aah_root_unique`, `aah_root_lt_of_const_lt`, `aah_reduced_strict_max`, `aah_strictMonoOn_of_deriv` |
| §18.5.3 timing, pp. 732–733 | game, SSPE | not formalised as a game: the SSPE is characterised through (18.39)–(18.41) below |
| (18.39), p. 733 | incentive compatibility fixed point | `equation_18_47` |
| (18.40), (18.42), pp. 733–734 | participation, up-front payment `τ̃` | `equation_18_42` |
| (18.41), p. 734 | firm's problem after substituting `τ` | `equation_18_41`, `aah_incompleteProfit` |
| Prop 18.10, (18.43), p. 734 | supplier's Shapley value | `aah_supplierShapley`; proof `proposition_18_10` (§18.5.4) |
| (18.44), p. 734–735 | `γ = α/(α+β)`, increasing in α, decreasing in β | `aah_gamma`, `equation_18_44_mono_alpha`, `equation_18_44_anti_beta` |
| (18.45)–(18.46), p. 735 | `s_x = (1−γ)R/N`, `s_q = γR` | `equation_18_45`, `equation_18_46` |
| p. 735 | lower α makes `s̄_x` more concave in `x_n(j)` | not formalised separately (the exponent `(1−μ)α` in `equation_18_47`'s proof) |
| (18.47), p. 736 | `x̄ₙ(N, x_c)`; increasing in α and `x_c`; sign of effect of `N` by `β(κ+1) ≷ 1` | `aah_xbar`, `aah_foc_iff_xbar`, `equation_18_47`, `aah_ic_iff_revenue`, `aah_xbar_strictMono_alpha`, `aah_xbar_strictMono_xc`, `aah_xbar_strictAnti_N`, `aah_xbar_strictMono_N`; `aah_a`, `aah_a_strictMono`, `aah_a_lt_beta` |
| (18.48), p. 736 | reduced objective | `aah_incompleteProfit` with the constraint (`equation_18_41`) |
| (18.49)–(18.51), pp. 736–737 | FOCs; unique `(Ñ, x̃_c)`; `x̃ₙ` | `aah_incompleteLHS`, `aah_bracket`, `aah_bcoef`, `aah_Rhat1`, `aah_revenue_hat`, `aah_revenue_scaling`, `aah_inner_incomplete`, `aah_const_identity`, in `proposition_18_11` |
| p. 737 | as `μ → 1` both brackets → 1, `(Ñ, x̃_c) → (N*, x*)` | `aah_bracket_zero`, `aah_incompleteLHS_mu_one` |
| Prop 18.11, p. 737; Ex 18.28, p. 749 | unique SSPE, positivity, `x̃ₙ < x̃_c`, comparative statics in A, μ, α | `proposition_18_11` (for `0 < μ < 1`, `β(κ+1) < 1`), `proposition_18_11_A`, `proposition_18_11_mu`, `proposition_18_11_alpha` (`μ < 1`); `proposition_18_11_printed_false` (∂Ñ/∂α > 0 fails at μ = 1, Correction 10); tools `aah_bracket_strictAnti`, `aah_bracketLog_strictAnti`, `aah_bracket_strictMono_a`, `aah_bracketLog_strictMono_a`, `aah_bracket_eq_exp`, `aah_bracket_pos`, `aah_roots_compare` |
| (18.52), p. 738 | `x̃ₙ/x̃_c = α(1−γ)[1−β(1−μ)]/(β[1−α(1−γ)(1−μ)]) < 1` | `aah_ratio`, `aah_ratio_lt_one`, `aah_ratio_pos`, `aah_ratio_strictAnti_m`, `aah_ratio_strictMono_a` |
| Prop 18.12, p. 738; Ex 18.29, p. 749 | `Ñ < N*`, `x̃ₙ < x̃_c < x*` | `proposition_18_12` (with `aah_bracket_lt_one`) |
| p. 739 | modest μ differences ⇒ large income gaps | not formalised: quantitative claim from the paper |
| (18.53), pp. 739–740 | Shapley value (permutation average) | MWG `shapley` (Definition 22.F.6); `shapley_aahGame`, `equation_18_53` |
| p. 740 | position counting: `s_j = (1/((T+1)T))∑ i[F_IN(i) − F_OUT(i−1)]` | `shapley_position_formula` (with `shapley_card_preds`, `shapley_card_pair_swap`, `shapley_card_fiber_swap`, `shapley_card_pair`) |
| pp. 739–740 | `F_IN`, `F_OUT` | `shapley_FIN`, `shapley_FOUT`, `shapley_supplierValue` |
| pp. 740–741 | Taylor expansion, Riemann sum → `∫₀^N z^{β/α}dz`, limit = (18.43) | `proposition_18_10`, `shapley_powerSum_tendsto`, `shapley_increment_tendsto`, `shapley_weightedSum_tendsto`, `shapley_limit_constant` (misprints: Correction 11) |

## Exercises

| Source (item, MS p.) | Claim (one line) | Lean names |
|---|---|---|
| Exercise 18.1, p. 745 | derive (18.1) | `equation_18_1` |
| Exercise 18.2, p. 745 | relaxing `λⱼ < g` can violate `Aⱼ ≤ A` | `exercise_18_2` (`g < λ < σ + g`: `a* > 1`, eventually `a(t) > 1` from every start) |
| Exercise 18.3, p. 745 | derive (18.4) | `equation_18_4` |
| Exercise 18.4, p. 745 | complete proof of Prop 18.1 | `proposition_18_1` |
| Exercise 18.5, p. 745 | effects of `λⱼ` vs `σⱼ` on the laws of motion | `exercise_18_5` (derivatives of `ȧ`, `k̇` RHS and of `a*`); "explain why" not formalised |
| Exercise 18.6, p. 745 | `g = 0` ⇒ all countries reach the same technology | `exercise_18_6` (with `λⱼ = 0`); `exercise_18_6_needs_lambda_zero`; "explain carefully" not formalised (its formal content: `a* < 1` and `a*` strictly increasing in `σ` when `g > 0`, `diffusion_gap_le_one`, `diffusionGapStar_strictMono_sigma`) |
| Exercise 18.7 (1)–(2), p. 745 | set up equilibrium with / without the Second Welfare Theorem | not formalised: set-up and explanation (the normalised system is `diffusionRamseyPath`) |
| Exercise 18.7 (3), p. 745 | prove Prop 18.2 | `proposition_18_2` |
| Exercise 18.8 (1), p. 745 | why `ρ − nⱼ > (1 − θ)g` | `exercise_18_8_1` (TVC at the SS ⇔ condition; Ch 8 `equation_8_32`) |
| Exercise 18.8 (2), p. 745 | complete proof of Prop 18.3 | `proposition_18_3_unconditional` |
| Exercise 18.9 (1), p. 746 | heterogeneous `ρⱼ`: unique SS, common growth `g` | `exercise_18_9` (also: `ρᵢ < ρⱼ ⇒ kᵢ* > kⱼ*`) |
| Exercise 18.9 (2), p. 746 | intuition | not formalised: interpretive |
| Exercise 18.9 (3), p. 746 | saddle-path stability | `exercise_18_9_3_unconditional` (global, country by country); `exercise_18_9_3_local` |
| Exercise 18.10 (1), p. 746 | derive the wage with `σ(hⱼ)` | not formalised as a derivation (the exercise leaves the firm problem open); its hint's formula is the object of `exercise_18_10` |
| Exercise 18.10 (2), p. 746 | higher `g` raises wages / returns to human capital | `exercise_18_10` (adoption premium `v σ'(h)(A(0)e^{gt} − Aⱼ)` strictly increasing in `g` at `t > 0`; steady-state absorbed gap `1 − a*` strictly increasing in `g`); contrast with Ch 15 not formalised |
| Ex 18.11, p. 746 | complete proof of Prop 18.4 | `exercise_18_11` (+ `proposition_18_4`, `proposition_18_4_local`); global part for general θ, κ deferred (see "not done") |
| Ex 18.12 (1), p. 746 | effect of ζ differences for various φ | `exercise_18_12_1` (income ratio `(ζ_k/ζ_i)^{1/φ}`); the Ch 8 numerical range not formalised: quantitative |
| Ex 18.12 (2), p. 746 | φ for 4× ζ ⇒ 30× income | `exercise_18_12_2` (`φ = ln4/ln30`), `exercise_18_12_2_bounds` (2/5 < φ < 1/2) |
| Ex 18.12 (3), pp. 746–747 | interpretation | not formalised: discussion |
| Ex 18.13, p. 747 | Prop 18.4 with ρ_j | `exercise_18_13` (steady state existence/uniqueness per country); stability as in Prop 18.4 (deferred hypothesis, `ρ` is per-country in `techTransfer_GlobalStability`) |
| Ex 18.14, p. 747 | (18.14) nec. & suff.; corner conditions | `exercise_18_14`, `exercise_18_14_corner`, `worldGrowth_free_entry_iff` |
| Ex 18.15, p. 747 | prove Prop 18.5 | `exercise_18_15`, `proposition_18_5` |
| Ex 18.16, p. 747 | local dynamics of the Prop 18.5 SS | partial: `exercise_18_16` (each country block, given world growth g*, is a local saddle); coupled 2J-dim world linearisation not formalised |
| Ex 18.17, p. 747 | Prop 18.5 with ρ_j: unique SS exists | `exercise_18_17` (∃! g > 0, IVT + strict antitone), `exercise_18_17_world` |
| Ex 18.18 (1), p. 747 | HD1 aggregator G: implicit equation | `worldGrowth_HD1`, `exercise_18_18_steady`, `exercise_18_18_1` (explicit `g* = (G(a^{1/φ})^φ−ρ)/θ`) |
| Ex 18.18 (2), p. 747 | `N = max N_j`: explicit g | `exercise_18_18_2` (`g* = (max a_j − ρ)/θ`; max is HD1) |
| Ex 18.19 (1), p. 747 | no SS with `n_j > 0` | `exercise_18_19_1` |
| Ex 18.19 (2), p. 747 | semi-endogenous variant | `exercise_18_19_2` (value `βL(t)/(r−n)` via `equation_13_7_of_hjb`), `exercise_18_19_3` |
| Ex 18.19 (3), p. 747 | characterise SS | `exercise_18_19_3` (`g = n/(φ̃−φ)`, `ν^{φ̃}` formula), `exercise_18_19_3_level` (unique N(0)); `r = ρ+θg` taken from Ch 13 (not re-derived) |
| Ex 18.20 (1), p. 748 | two-country Basu–Weil SS | `basuWeil_k1`, `basuWeil_k2`, `exercise_18_20_1` (unique SS each, `k₂* < k₁*`) |
| Ex 18.20 (2), p. 748 | output dynamics, effect of γ | not formalised: transitional dynamics of the non-autonomous two-country Solow system (qualitative) |
| Ex 18.20 (3), p. 748 | SS income gap increasing in γ | `exercise_18_20_3` (`y₁*/y₂* = (s₁/s₂)^{(1−α+γ)/(α−γ)}`), `exercise_18_20_3_mono` |
| Ex 18.20 (4), p. 748 | plausibility discussion | not formalised: discussion |
| Ex 18.21, p. 748 | complete Prop 18.6; threshold and skill premium | as Prop 18.6 row; `equation_18_21`, `equation_18_23` |
| Ex 18.22, p. 748 | derive (18.20)–(18.23) | `equation_18_20`, `equation_18_21`, `equation_18_22`, `equation_18_23` |
| Ex 18.22, p. 748 | (18.20)–(18.23) | see row above |
| Ex 18.23, p. 748 | Prop 18.7 (hint `π_L = π_H`) | `proposition_18_7`; stability not formalised (see Prop 18.7 row) |
| Ex 18.24, p. 748 | Prop 18.8 | `proposition_18_8_1`, `proposition_18_8_2` |
| Ex 18.25 (1), p. 748 | world market for technologies: steady state | `exercise_18_25_gap` (per-country profit gap `βe^{−1}f(s)/s`, `appropriateTech_worldGap`), `exercise_18_25_1` (two countries: unique root, `ωHˢ/Lˢ < N_H/N_L < ωHⁿ/Lⁿ`) |
| Ex 18.25 (2), p. 748 | effect of IPR enforcement on technologies and income gaps | `exercise_18_25_2` (with `appropriateTech_output_ratio`, `appropriateTech_phi_identity`, `appropriateTech_loss_strictMono`): technology less skill-biased, Southern output up, Northern down for given total technology |
| Ex 18.25 (3), p. 748 | could the South prefer no IPR (one vs many Southern countries)? | not formalised: welfare comparison needs the dynamic growth rate under each regime and is partly interpretive |
| Ex 18.26 (1), p. 748 | CES version, North-only market: BGP ratio | `exercise_18_26_1` (Ch 15 `equation_15_27` with Northern supplies, `η_L = η_H`) |
| Ex 18.26 (2), pp. 748–749 | σ = 2 reproduces §18.4.3 | `exercise_18_26_2` (linear ratio `γ^ε Hⁿ/Lⁿ`, exponents `1/2`, `−1/2`); the full output identity not formalised (Ch 15's sector structure differs from AZ's; only the reduced forms coincide) |
| Ex 18.26 (3)–(4), p. 749 | Prop 18.8 analogue; role of σ | not formalised: (3) would need a two-variable Hölder/power-mean argument for general σ, left for lack of time; (4) is discussion |
| Ex 18.27, p. 749 | Prop 18.9 | `proposition_18_9` (+ `_A`, `_alpha`, `_printed_false`) |
| Ex 18.28, p. 749 | Prop 18.11 | `proposition_18_11` (+ `_A`, `_mu`, `_alpha`, `_printed_false`) |
| Ex 18.29, p. 749 | Prop 18.12 | `proposition_18_12` |
| Ex 18.30 (1), p. 749 | GE with endogenous A; `MΓ₀(N*) = L` | not formalised: the closure is underspecified (whether suppliers' own labour enters the clearing condition: with workers choosing to be suppliers one would expect `M(N + Γ₀(N)) = L`); the printed condition is taken as given in (2) |
| Ex 18.30 (2), p. 749 | effect of μ on N* | `exercise_18_30_2` (under `MΓ₀(N*) = L` with Γ₀ increasing, N* depends only on L/M: no effect of μ) |
| Ex 18.30 (3)–(4), p. 749 | heterogeneous α: `M∫Γ₀(N*(α))dG = L`; effect of μ | not formalised: (3) is a restatement of the clearing condition, (4) the reallocation across α has no clean sign result |
| Ex 18.30 (5), p. 749 | "endogenize Q" | not formalised: Q is undefined (probably M); open-ended (Correction 13) |
| Ex 18.31, p. 749 | organisational forms under weak institutions | not formalised: discussion |
