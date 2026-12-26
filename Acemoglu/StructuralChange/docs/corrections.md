# Corrections and departures: Acemoglu Chapter 20

Daron Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript of the Princeton
University Press 2009 book), Chapter 20, "Structural Change and Economic Growth", MS pp. 813–848.
Pages are the manuscript's printed pages ("MS p."). Lean names are relative to
`Acemoglu.StructuralChange`; names from other projects are qualified. Every book item is located in
the [source map](source-map.md).

## Corrections

1. **(20.18), Prop 20.2, p. 819 (missing hypothesis `Ση = 1`).** Printed: `ċ^M/c^M = (r − ρ)/θ`.
   True: reduced utility of supernumerary expenditure is `u(κZ^{Ση})`, a positive affine transform
   of CRRA with elasticity `ε = 1 − (1 − θ)Ση`, so `ċ^M/c^M = Ż/Z = (r − ρ)/ε`; equal to the printed
   rate iff `r = ρ`, `θ = 1` or `Ση = 1`. Concavity (and the Euler equation) also need `ε > 0`, i.e.
   `(1 − θ)Ση < 1`. Lean: `equation_20_18`, `proposition_20_2`, `equation_20_18_iff_printed`;
   counterexample `equation_20_18_printed_false` (`Ση = 3`, `θ = 2`: an equilibrium with `ċ^M/c^M =
   1/16` but `(r − ρ)/θ = 1/8`).
2. **Assumption 4 / TVC, pp. 816, 819.** Printed: Assumption 4 (`ρ − n > (1 − θ)g`) gives the TVC.
   True: along the CGP the TVC holds iff `ρ − n > (1 − θ)Ση·g` (`= (1 − ε)g`). Lean:
   `proposition_20_2_tvc`; counterexample `proposition_20_2_tvc_printed_false` (`θ = 1/2`, `Ση =
   3/2`, `g = 1`, `n = 0`, `ρ = 5/8`).
3. **Prop 20.4 employment growth, p. 820 (false when `L(t) ≠ 1`).** Printed: `L̇^A/L^A = n −
   g(γ^A/L^A)/(B^A X f(k*))` (and similarly for `S`). True: `L̇^A/L^A = n − g γ^A L(t)/(B^A X(t)
   f(k*) L^A(t))`, `L̇^S/L^S = n + g γ^S L/(B^S X f(k*) L^S)`, `L̇^M/L^M = n`. Lean:
   `krx_cgp_employment`; counterexample `krx_employment_printed_false` (economy 1, `L(0) = 2`, `t =
   1`).
4. **Prop 20.3, p. 819 (missing hypothesis `g ≠ 0`; new).** With `g = 0` a stationary equilibrium
   (constant consumption of all goods) is a BGP with rate 0 even with `γ^A > 0`. True with `g ≠ 0`
   (the zero-rate case is excluded through the CGP argument and the TVC). Lean: `proposition_20_3`;
   counterexample `proposition_20_3_printed_false` (economy 3).
5. **Prop 20.4 "only if", p. 819 (missing hypothesis `g ≠ 0`; new).** With `g = 0` the stationary
   equilibrium of economy 3 is a CGP although `γ^A/B^A ≠ γ^S/B^S`. True with `g ≠ 0`. Lean:
   `krx_cgp_necessary`, `proposition_20_4` (1); counterexample
   `proposition_20_4_only_if_printed_false`.
6. **Prop 20.4 "if", p. 819 (false for a given `K(0)`; new).** Every CGP has `k ≡ k*`, so a CGP
   exists only if `K(0) = k*X(0)L(0)`; existence also needs the corrected TVC condition (Correction
   2) and services demand positive at `t = 0` (so the services sector is active — Prop 20.1's price
   (20.17) and (20.11) need it). Lean: `krx_cgp_exists`, `proposition_20_4` (2); counterexample
   `proposition_20_4_if_printed_false` (economy 1 with `K(0) = 1 ≠ 2`).
7. **Equilibrium definition, p. 818 (misprint).** Printed: price sequences `p^A(t), p^M(t)`; should
   be `p^A(t), p^S(t)` (manufactures are the numeraire). `krx_Equilibrium` uses `p^A, p^S`. No
   theorem.
8. **Exercise 20.10 (2), p. 846 (doubtful/false as printed; new).** Printed: with capital produced
   from the final good no CGP exists. Under (20.21) and `Ση = 1` the maximal final output is `κ B^M
   F(K, XL)` (`exercise_20_10_aggregate`, `exercise_20_10_2_crs`): constant returns, the Chapter 8
   canonical model, which has a BGP (Prop 8.6) and hence a CGP; the final-good firm's profit `−Δ·p`
   vanishes exactly under (20.21). So the claim holds only when (20.21) fails (as for §20.1 itself)
   or `Ση ≠ 1`. Formal counterexample not built (the decentralised equilibrium of this variant is
   not formalised).
9. **Exercise 20.6, p. 845 (remark).** For `k(0) > k*` the unconstrained Ramsey path disinvests;
   since investment is made of manufactures, `Y^M = K̇ + c^M L ≥ 0` (and `L^S > 0`) may bind, in
   which case the KRX equilibrium is not the Ramsey saddle path. `exercise_20_6` states the result
   with these conditions explicit; for `k(0) < k*` they follow from `t = 0` data
   (`exercise_20_4_2`).
10. **Prop 20.5 proof gap, MS p. 824.** Printed: (20.33) and the
   differentiated wage condition "are inconsistent", ending the proof. True: they only give `k̇₁ =
   k̇₂ = 0` (`supplySide_kdot_zero`); the contradiction needs the further step that with `k_s`
   constant and equal output growth `L̇₁/L₁ = L̇₂/L₂`, hence `K̇_s/K_s = L̇_s/L_s` and `K̇/K =
   L̇/L`. Full proof: `proposition_20_5`. (Claim true; no counterexample.)
11. **Prop 20.6, MS p. 825.** Printed: with `N` sectors, `σ_i ≠ σ_j`, balanced progress between
   `i` and `j` and capital deepening, `Ẏ_i/Y_i ≠ Ẏ_j/Y_j`. False for `N = 3`: a third,
   capital-intensive sector with slower technical progress absorbs the capital deepening by
   reallocation (all `k_m` constant) while sectors 1 and 2 grow at the same rate. Counterexample
   `proposition_20_6_printed_false` (CES aggregator `F = (Σ 1/Y_m)⁻¹`, ε = 1/2; `g_m(k) =
   k/(c_m+k)`). Corrected (`proposition_20_6`): balanced progress in **all** sectors ⇒ the sectoral
   growth rates are not all equal. Caveat: the counterexample's `F` and `g_m` do not satisfy the
   Inada conditions of Assumption 2 (which the proofs never use; the formal statement does not
   assume them).
12. **(20.53), MS p. 829.** Printed: `−(1−ε)(κ−λ)/D < 0` iff
   `(α₂−α₁)(1−ε) > 0`. True: `> 0` iff. `equation_20_53`; `equation_20_53_printed_false`.
13. **(20.57), MS p. 829.** Printed `+Ω…`; true `−Ω (1−σ_K)/σ_K (α₁/α₂)
   (1−ε)((1−κ)/κ)/D`. `equation_20_57`; `equation_20_57_printed_false`. ((20.56) as printed is
   right: `equation_20_56`.)
14. **(20.67), MS p. 833.** Printed `g₂* > g*` under (20.37), (20.63),
   (20.64). True: `g₂* − g* = ε(1−α₂)(a₂/(1−α₂) − a₁/(1−α₁))`, positive in case (i), negative in
   case (ii). `equation_20_67`; `equation_20_67_printed_false`. The proof's "(20.37) and (20.63)
   imply `g₂* > g₁*`" should cite (20.64) case (i).
15. **Proof of Prop 20.11, MS pp. 833–834**:
   (a) "`g₂* ≥ g₁* > 0` and `ε > 1`" must be `ε < 1`: with `ε > 1` and `Y₁/Y₂ → 0`, (20.46) gives `κ
   → 0` (`acemogluGuerrieri_kappa_tendsto`, second part). (b) (20.70): the final terms `a₁/(1−α₁)`
   should be `a₂/(1−α₂)` (`equation_20_70`; `equation_20_70_printed_false`). (c) "`m₁*, m₂*`" should
   be `n₁*, n₂*` (notation only). (d) "`r* = θg* + ρ`" should be `r* = θ(g* − n) + ρ`
   (`acemogluGuerrieri_r_star_printed_false`; correct value in `proposition_20_11`,
   `exercise_20_15`); the resulting condition is `(1−θ)(g*−n) < ρ − n`, not `g*(1−θ) < ρ`. (e)
   (20.63) must be strict: at equality `K̇/K → r*` and the TVC can fail
   (`equation_20_69_equality_fails`).
16. **(20.63) with `θ > 1`** (minor). Even strict, (20.63) (with the max over both sectors)
   implies the needed `(1−θ)a₁/(1−α₁) < ρ − n` only if `θ ≤ 1` or `ρ ≥ n` (`equation_20_63_strict`);
   otherwise it does not (`equation_20_63_insufficient`: `θ = 2`, `a₁/(1−α₁) = 1`, `a₂/(1−α₂) = 3`,
   `ρ − n = −2`). The natural condition is on the dominant sector only.
17. **`g_C* = g*` argument, MS p. 833** (proof imprecision). Printed: if `C/Y → 0` then
   `K̇ ≈ Y` and "the capital stock grows more than exponentially". This is wrong (`∫ Y` grows at the
   same exponential rate as `Y`). Correct argument (in `proposition_20_11`): `Y/K → r*/α₁` (since
   `rK/Y = σ_K → α₁`), so `cL/K = Y/K − K̇/K → r*/α₁ − g* ≥ r*(1/α₁ − 1) > 0` by the TVC
   (`acemogluGuerrieri_tvc_rate_le`), hence `cL` grows at `g*`.
18. **MS p. 835, "at all times both sectors grow at rates greater than population growth"** (minor).
    Asymptotically false in case (ii) of (20.64): `acemogluGuerrieri_sector2_growth_below_n`
   (`g₂* = −59/100 < n = 1/100`). True in case (i).
19. **p. 841, remark before Proposition 20.12.** ("expenditure on agricultural goods increases").
   Printed: agricultural expenditure increases. True: with the text's numeraire (food), food
   expenditure `c^A = B^AG(1−n*)` is constant along every equilibrium path; it grows (at `δF(n*)`,
   the same rate as aggregate output) only when measured in units of the manufactured good. Lean:
   `exercise_20_18_3` (corrected statement, both numeraires),
   `matsuyama_agri_expenditure_printed_false` (`¬ StrictMonoOn c^A [0,∞)`). Exercise 20.18 (3)
   itself is fine (same rate holds in either unit; zero in food units).
20. **Exercise 20.20 (1)–(2), p. 848.** Printed: comparative advantage is determined by
   `X(0)/B^A` vs `X^F(0)/B^F`, and when `X(0)/B^A < X^F(0)/B^F` the free-trade share satisfies
   `n*(0) < n*` (closed-economy value). True: `X(0)/B^A < X^F(0)/B^F` compares opportunity costs at
   *equal* allocations (`exercise_20_20_1`), but autarky relative prices are `(B/X)·G'(1−n*)/F'(n*)`
   and `n*` itself rises with `B`; when `B^F > B^A` the foreign autarky price can equal (or exceed)
   the home one. Correct statement: if home's autarky price of manufactures exceeds the foreign one,
   then `n*(0) < n*` and `n^F(0) > n^{F*}` (`exercise_20_20_2`); a sufficient book-style condition
   is `X/B^A < X^F/B^F` together with `B^F ≤ B^A` (`exercise_20_20_2_of_le`). Counterexample to the
   printed claim (`exercise_20_20_2_printed_false`): `F = G = x − x²/4`, `η = 1`, `γ^A = 99/224`,
   `B^A = X = 1`, `B^F = 4455/3136`, `X^F = 891/560` (`X/B^A = 1 < 28/25 = X^F/B^F`); autarky shares
   `1/4`, `1/3`, both autarky prices `5/7`, so the autarky allocation is a free-trade equilibrium
   with `n*(0) = n* = 1/4`. Part (3) (deindustrialisation) holds under the printed hypothesis alone.
21. **Exercise 20.20 notation:** foreign agricultural productivity is
   `A^F` in the statement and part (1), `B^F` in part (2). Lean uses `BF` throughout. Notation only.
22. **Exercise 20.4 (2), p. 845 (missing condition; new).** Printed: "an equilibrium path always
   exists". True only if the economy can feed itself: if `γ^A ≥ B^A X(0) f(k(0))`, all labour in
   agriculture produces no more than subsistence at date 0 and there is no equilibrium
   (`krx_subsistence_no_equilibrium`). The text places no such restriction on `γ^A`.

## Ex 20.7 (3), derivation (not formalised)

With Cobb–Douglas sectors and a constant interest rate, `p^j ∝ w^{1−α_j}/B^j(t)^{1−α_j}` grows at
`(1 − α_j)(g_w − g^j)`. The subsistence cost `Δ(t) = p^Aγ^A − p^Sγ^S` must vanish identically for a
CGP, which needs (i) `(1 − α_A)(g_w − g^A) = (1 − α_S)(g_w − g^S)` (equal price growth) and (ii)
`γ^A p^A(0) = γ^S p^S(0)` (levels) — the two conditions of the hint.

## Not formalised and limitations

* Necessity (Phase 2): household optimality implies the Euler part of `krx_MaxPrinciple` in every
  equilibrium (`krx_equilibrium_necessity`), and the full `krx_MaxPrinciple` along every CGP
  (`krx_maxPrinciple_of_cgp`); the CGP/BGP results hold without it (`*_unconditional`), and
  Proposition 20.3 is unconditional (no BGP when `g ≠ 0` and `γ^A > 0` or `γ^S > 0`). For a general
  equilibrium the full TVC is proved when a steady state `B^M f'(k*) = ρ + εg` exists and `g ≥ 0` or
  (20.21) holds (`krx_maxPrinciple_holds`), and without a steady state under (20.21) if
  `ρ + εg ≠ n + g` (`krx_maxPrinciple_holds_of_discount_ne`). Uniqueness of the equilibrium path
  (Ex 20.6) is proved in the same cases (`krx_equilibrium_unique`,
  `krx_equilibrium_unique_of_discount_ne`). Open: (20.21) failing with `g < 0` or with no steady
  state, and uniqueness in the borderline case below.
* Optimality does not imply the TVC in general (`krx_maxPrinciple_general_false`, economy
  `krx_example5`): with `ρ + εg = n + g` and `B^M f' > ρ + εg` everywhere, an equilibrium has a TVC
  expression that returns to a positive constant for ever, with lim inf 0. This does not contradict
  the book: that economy violates its Assumption 4 (`ρ = n`) and the Inada conditions. It uses this
  project's definition of optimality (catching-up, with a lim-inf no-Ponzi condition).
* Ex 20.4 (2) and Ex 20.9 when (20.21) fails, `g > 0`: existence and uniqueness of an equilibrium
  are proved from primitives in two cases, `γ^S = 0` with `k(0) ≤ k*` (`krx_subsistence_equilibrium`)
  and `Δ ≤ 0` with `k(0) = k*` (`krx_endowment_equilibrium`); both have Cobb–Douglas instances
  (`exercise_20_9_instance`). More generally the detrended path exists when
  `max(Δ/X(0), 0) < g min(k(0), k*)` (`krx_forced_existence`), and it is an equilibrium if services
  demand and manufacturing employment stay positive along it (`krx_forced_path`). Open: larger
  `Δ/X(0)` with subsistence still affordable (the condition is sufficient, not sharp), and
  positivity from primitives outside the two cases.
* Ex 20.7 (3) (derivation above), Ex 20.1 (2) (open-ended), Ex 20.10 (2) decentralised equilibrium.
* Footnote 1's converse (constant `r` ⇒ constant consumption growth) not stated separately (it is
  immediate from `equation_20_18`).
* **Existence of the CGP and nonlinear local stability (Prop 20.11, Ex 20.16(5))**, Phase 2.
  Nonlinear local saddle-path stability of (20.80) is proved (`exercise_20_16_5_nonlinear`; a
  concrete economy meets its hypotheses, `exercise_20_16_5_nonlinear_hypotheses`), from Ch 7's
  Theorem 7.19 (`theorem_7_19`) restated with confinement and a Lipschitz graph map
  (`stableManifoldLocal`). Existence, local and detrended: for `(χ₀, κ₀)` near `(χ*, 1)` there is a
  path of (20.80) on `[0, ∞)` converging to the CGP, along which the undetrended `c, K` satisfy the
  Euler equation, `K̇ = Y − Lc` (with (20.80)'s output), the TVC and the CGP limits of Prop 20.11
  (`proposition_20_11_local_existence`). This path is an equilibrium in the full sense, with the
  static allocation, profit-maximising firms and an optimal household, and every equilibrium from
  the same initial state coincides with it (`proposition_20_11_existence`,
  `acemogluGuerrieri_equilibrium_unique`). `proposition_20_11_halfline` gives the proposition's
  limits for equilibria on `[0, ∞)`; convergence of the sectoral rates and `r* > 0` are conclusions
  there, given that `ċ/c` converges and `n + a₁/(1−α₁) > 0`. Open: existence from initial states far
  from the CGP. The CGP is only asymptotic: `κ(t) < 1` at every date, so the exact rest point is
  never an equilibrium path (`acemogluGuerrieri_never_at_restPoint`). The jump `ϕ₀` is unique among all
  paths that stay near the rest point (`exercise_20_16_5_jump_unique`).
* Remark on Ch 7's `StableManifoldConclusion` (not a printed error): it does not say the solution
  from a point of the manifold stays near `x*`, and states the graph map `h` only continuous. For a
  system defined or `C¹` only near the rest point, as (20.80), these facts are needed;
  `stableManifoldLocal` restates the theorem with them (both are in the Ch 7 proof).
* Ex 20.14(2) path-level version: only the asymptotic algebra.
* `proposition_20_5`/`proposition_20_6` hypotheses: no concrete two-sector equilibrium instance with
  capital deepening was built (the `N = 3` counterexample shows the hypothesis set of the printed
  N-sector statement is satisfiable).
* The proofs of Props 20.7–20.8 use the global equilibrium map `AcemogluGuerrieri.kappa` (inverse of
  the strictly increasing `ψ`), so the comparative statics are unconditional (no differentiability
  hypothesis).
- Ex 20.17: the full dynamic equilibrium (capital accumulation from manufacturing output, Euler
  equation, existence of the path) is not formalised; the results are stated along any path
  satisfying the static equilibrium conditions, with explicit monotonicity hypotheses (`p^MA/r`
  rising; for employment: consumption share non-decreasing and `(p^S/p^M)/Y^M` falling). With `γ^S =
  0` the employment ratio moves only with the consumption share
  (`servicesManuf_employment_gammaS_zero`), so a rising services share needs the Stone–Geary term.
- Ex 20.19: uniqueness is proved among equilibria with **constant** manufacturing employment and
  positive growth; ruling out equilibria with time-varying `n(t)` (a 1-D unstable ODE in `c^M/N`) is
  not done. The household's intertemporal problem is represented by the Euler equation and TVC
  fields of Ch 13's `LabEquipEquilibrium` (log utility), not by a separate optimality proof.
- Ex 20.20 (3): the theorem holds for every interior world equilibrium path, but **no path with `δ >
  0` is exhibited**. `exercise_20_20_3_instance` uses `δ = 0` and so does not meet the theorem's `0
  < δ`. Why a `δ > 0` instance is out of reach: (a) `MatsuyamaTechnology` (the book's assumptions)
  needs `F, G` strictly concave on all of `[0,1]`, so they cannot be linear on the range the path
  uses; (b) on an interior path, `S = (X/B^A)/(X^F/B^F) = R(n)/R(n^F)` with `Ṡ/S = δ(F(n) −
  F(n^F))`, while world clearing `B^Aφ(n) + B^Fφ(n^F) = 2γ^A` makes `n` and `n^F` move in opposite
  directions. So `F(n) − F(n^F)` changes strictly, `S` is not exponential, and `n(t)` solves a
  nonlinear autonomous ODE `ṅ = δ(F(n) − F(h(n)))/Λ'(n)`. Here `h` is the implicit clearing map and
  `Λ = log R − log R∘h`. Prescribing a closed-form `n(t)` (even with symmetric countries, where an
  odd-symmetric `φ` would give `h(n) = 2m − n`) turns into first-order functional/ODE equations for
  `F` or `G` with no elementary solution. (c) Getting a non-closed-form path from an existence
  theorem would need global (on `[0, ∞)`) Picard–Lindelöf for an ODE whose right-hand side is built
  from an implicit function, or an inverse-function construction of `n(t)` from `t(n) = ∫ dn/ṅ`.
  Neither is available cheaply here. Corner (fully specialised) equilibria are not modelled.
- Ex 20.20 (4)–(5): interpretive / welfare discussion, not formalised.
- Labour-demand conditions are stated as first-order conditions (sufficient by concavity of `F`,
  `G`); firm profit maximisation is not proved separately.


