/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AKMMUncertainty.GrowthEquilibrium

/-!
# Equilibrium growth under uncertainty (Acemoglu §17.2)

Acemoglu, *Introduction to Modern Economic Growth*, §17.2, MS pp. 651–659. The event tree is
Miao's `BPTree` (as in AKMM's `PlannerTree`): a history `h = zᵗ` is a list of length `t` (most
recent event first, the root `[]` the date-0 history with `z(0)` given), `q[zᵗ | z⁰] = T.pr h`.
Production after `h` is `F h k = f(k, z(t))` (any dependence on the history is allowed, so the
Markov chain of the text is the special case `F h = f(·, h.headD z₀)`), with derivative
`dF h k = f′(k, z(t))`. A plan assigns consumption `c h = c[zᵗ]` and saving `s h = s[zᵗ]`
(next period's capital); capital employed after `h` is `pt_prevK k₀ s h` (AKMM), which is the
market-clearing condition (17.15). Marginal utility may depend on the history
(`du h c`), which covers the preference shocks `u(c, b)` of Exercise 17.9; the text's case is
`du h = u′`.

* (17.10) corrected, (17.11)–(17.17): `equation_17_10`, `stochEqm_util`, `equation_17_12`,
  `equation_17_13`, `equation_17_15`, `equation_17_16`, `equation_17_17`; the equilibrium
  (MS p. 656): `stochEqm_IsCE`.
* (17.18) and "identical to (17.6)" (`equation_17_18`): the equilibrium conditions give the
  planner's stochastic Euler equation.
* Telescoping of the date-0 budget (`stochEqm_telescope`, `stochEqm_exhaust_iff_tvc`): the
  household spends its wealth exactly iff the transversality condition holds.
* **Proposition 17.3** (`proposition_17_3`): for an interior plan with a convergent utility
  series, the plan is optimal and satisfies the transversality condition iff it is the
  allocation of a competitive equilibrium. Pieces: decentralisation with supporting prices
  `p₀[zᵗ] = βᵗq[zᵗ|z⁰]u′(c[zᵗ])/u′(c[z⁰])` (`proposition_17_3_decentralise`), household
  optimality by concavity (`proposition_17_3_household`, `proposition_17_3_household_tsum`), firm
  optimality (`proposition_17_3_firm`, with labour `proposition_17_3_firm_crs`), optimality of
  every equilibrium allocation (`proposition_17_3_optimal`, from AKMM `pt_euler_tvc_optimal`),
  and the converse from AKMM's necessary Euler equation `eq_7_13`
  (`proposition_17_3_of_optimal`). Instance: the log/Cobb–Douglas closed form on any tree
  (`proposition_17_3_instance`). Exercise 17.13 is `exercise_17_13`.
* Corrections: the initial capital in (17.10) is worth `R₀[z⁰]k(0)`, not `k(0)`
  (`equation_17_10_printed_false`, `stochEqm_printed_budget_fails`); the `βᵗ` in the firm's value
  (MS p. 654) is spurious but does not change the first-order conditions
  (`stochEqm_firm_value_printed`).
* Sequential trading (17.19)–(17.21): Arrow prices `p̄[z′|z]` and capital prices `R[z′|z]`
  (`stochEqm_pbar`, `stochEqm_Rseq`), the no-arbitrage condition `Σ p̄R = 1` (`equation_17_21`,
  its derivation `exercise_17_16`), the first-order condition (17.20) (`equation_17_20`) and
  the Euler equation it gives (`stochEqm_seq_euler`), the corrected sequential budget
  (`stochEqm_seqBudget`) satisfied by the equilibrium (`exercise_17_14`).
* Exercise 17.12 (`exercise_17_12`, `exercise_17_12_firm`): a rental market for capital gives
  the same equilibrium conditions. Exercise 17.9 (`exercise_17_9_1`, `exercise_17_9_2`):
  preference shocks.
-/

namespace Acemoglu.StochasticGrowth

open Miao.CompleteMarkets AKMM.Uncertainty Filter Topology

section StochEqm

variable {S : Type*} [Fintype S]

/-- Summing `βᵗ g` over the date-`t` nodes pulls out `βᵗ`. -/
theorem stochEqm_nodeSum_pow (t : ℕ) (β : ℝ) (g : List S → ℝ) :
    bp_nodeSum t (fun h => β ^ h.length * g h) = β ^ t * bp_nodeSum t g := by
  rw [← bp_nodeSum_smul]
  exact bp_nodeSum_congr t _ _ fun h hh => by rw [hh]

/-- The supporting date-0 prices of a plan, Acemoglu (17.12), MS p. 654, normalised by
`p₀[z⁰] = 1`: `p₀[zᵗ] = βᵗq[zᵗ | z⁰]u′(c[zᵗ])/u′(c[z⁰])`. -/
noncomputable def stochEqm_p0 (T : BPTree S) (β : ℝ) (du : List S → ℝ → ℝ) (c : List S → ℝ)
    (h : List S) : ℝ :=
  β ^ h.length * T.pr h * du h (c h) / du [] (c [])

/-- The price of capital after `zᵗ` given by the first equation of (17.13), MS p. 655:
`R₀[zᵗ] = p₀[zᵗ](f′(kᵉ[zᵗ], z(t)) + 1 − δ)`. -/
def stochEqm_R0 (dF : List S → ℝ → ℝ) (δ : ℝ) (p0 ke : List S → ℝ) (h : List S) : ℝ :=
  p0 h * (dF h (ke h) + (1 - δ))

/-- The wage after `zᵗ` given by the second equation of (17.13), MS p. 655:
`w₀[zᵗ] = p₀[zᵗ](f(kᵉ) − kᵉf′(kᵉ))`. -/
def stochEqm_w0 (F dF : List S → ℝ → ℝ) (p0 ke : List S → ℝ) (h : List S) : ℝ :=
  p0 h * (F h (ke h) - ke h * dF h (ke h))

/-- **Acemoglu, (17.12), MS p. 654**: `βᵗq[zᵗ | z⁰]u′(c[zᵗ]) = λp₀[zᵗ]` at every history. -/
def equation_17_12 (T : BPTree S) (β : ℝ) (du : List S → ℝ → ℝ) (lam : ℝ) (c p0 : List S → ℝ) :
    Prop :=
  ∀ h, β ^ h.length * T.pr h * du h (c h) = lam * p0 h

/-- **Acemoglu, (17.13), MS p. 655**: the firm's first-order conditions in per-capita form. -/
def equation_17_13 (F dF : List S → ℝ → ℝ) (δ : ℝ) (p0 R0 w0 ke : List S → ℝ) : Prop :=
  ∀ h, R0 h = p0 h * (dF h (ke h) + (1 - δ)) ∧ w0 h = p0 h * (F h (ke h) - ke h * dF h (ke h))

/-- **Acemoglu, (17.15), MS p. 655**: capital employed after `zᵗ⁺¹ = (zᵗ, z(t+1))` is the saving
`s[zᵗ]` (and `k(0)` at the root). -/
def equation_17_15 (k0 : ℝ) (s ke : List S → ℝ) : Prop :=
  ∀ h, ke h = pt_prevK k0 s h

/-- **Acemoglu, (17.16), MS p. 655**: goods-market clearing
`c[zᵗ] + s[zᵗ] = f(kᵉ[zᵗ], z(t)) + (1 − δ)kᵉ[zᵗ]` (the book writes `≤`; with positive prices
and increasing utility it holds with equality, and we impose equality). -/
def equation_17_16 (F : List S → ℝ → ℝ) (δ : ℝ) (c s ke : List S → ℝ) : Prop :=
  ∀ h, c h + s h = F h (ke h) + (1 - δ) * ke h

/-- **Acemoglu, (17.17), MS p. 656**: no arbitrage, `p₀[zᵗ] = Σ_{z(t+1)} R₀[(zᵗ, z(t+1))]`. -/
def equation_17_17 (p0 R0 : List S → ℝ) : Prop :=
  ∀ h, p0 h = ∑ j, R0 (j :: h)

/-- The date-`t` net expenditure `Σ_{zᵗ}(p₀[zᵗ]c[zᵗ] − w₀[zᵗ])` of the household. -/
def stochEqm_netSpend (p0 w0 c : List S → ℝ) (t : ℕ) : ℝ :=
  bp_nodeSum t (fun h => p0 h * c h - w0 h)

/-- **Acemoglu, (17.10), MS p. 652** (the lifetime budget), read as the limit of the partial
sums of net expenditure: `Σₜ Σ_{zᵗ}(p₀c − w₀) ≤ W`, with `W` the value of initial wealth
(`R₀[z⁰]k(0)`, see `equation_17_10_printed_false`). -/
def equation_17_10 (p0 w0 : List S → ℝ) (W : ℝ) (c : List S → ℝ) : Prop :=
  ∃ L, Tendsto (fun n => ∑ t ∈ Finset.range n, stochEqm_netSpend p0 w0 c t) atTop (𝓝 L) ∧ L ≤ W

/-- **Acemoglu, (17.11), MS p. 653**: the date-`t` term `βᵗ Σ_{zᵗ} q[zᵗ | z⁰]u(c[zᵗ])` of
expected utility (AKMM's `pt_util` when `u` does not depend on the history). -/
def stochEqm_util (T : BPTree S) (β : ℝ) (u : List S → ℝ → ℝ) (c : List S → ℝ) (t : ℕ) : ℝ :=
  β ^ t * bp_nodeSum t (fun h => T.pr h * u h (c h))

/-- **Acemoglu, competitive equilibrium, MS p. 656**: the household's first-order condition
(17.12) with a multiplier `λ > 0`, the firm's conditions (17.13), (17.15)–(17.17), and the
household exhausts its budget (17.10) (implied by utility maximisation, which the book's
parenthetical "(i.e., satisfy (17.12))" leaves out). Labour clearing (17.14) is built into the
per-capita form. -/
def stochEqm_IsCE (T : BPTree S) (β : ℝ) (du : List S → ℝ → ℝ) (F dF : List S → ℝ → ℝ)
    (δ k0 : ℝ) (c s ke p0 R0 w0 : List S → ℝ) : Prop :=
  (∃ lam, 0 < lam ∧ equation_17_12 T β du lam c p0) ∧ equation_17_13 F dF δ p0 R0 w0 ke ∧
    equation_17_15 k0 s ke ∧ equation_17_16 F δ c s ke ∧ equation_17_17 p0 R0 ∧
    Tendsto (fun n => ∑ t ∈ Finset.range n, stochEqm_netSpend p0 w0 c t) atTop (𝓝 (R0 [] * k0))

/-- **Acemoglu, (17.18) and the display after it, MS p. 656**: substituting (17.13) and (17.17)
into (17.12) gives the planner's stochastic Euler equation (17.6),
`u′(c[zᵗ]) = βE[u′(c[zᵗ⁺¹])(f′(s[zᵗ], z(t+1)) + 1 − δ) | zᵗ]`. -/
theorem equation_17_18 (T : BPTree S) {β : ℝ} (hβ : 0 < β) {du : List S → ℝ → ℝ}
    {F dF : List S → ℝ → ℝ} {δ k0 lam : ℝ} {c s ke p0 R0 w0 : List S → ℝ}
    (h12 : equation_17_12 T β du lam c p0) (h13 : equation_17_13 F dF δ p0 R0 w0 ke)
    (h15 : equation_17_15 k0 s ke) (h17 : equation_17_17 p0 R0) (h : List S) :
    du h (c h) = β * ∑ j, T.pr (j :: h) / T.pr h * du (j :: h) (c (j :: h)) *
      (dF (j :: h) (s h) + (1 - δ)) := by
  have e1 : β ^ h.length * T.pr h * du h (c h) = ∑ j, β ^ (h.length + 1) * T.pr (j :: h) *
      du (j :: h) (c (j :: h)) * (dF (j :: h) (s h) + (1 - δ)) := by
    rw [h12 h, h17 h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e2 := h12 (j :: h)
    rw [List.length_cons] at e2
    rw [(h13 (j :: h)).1, h15 (j :: h), pt_prevK, ← mul_assoc, ← e2]
  have hb : β ^ h.length * T.pr h ≠ 0 := (mul_pos (pow_pos hβ _) (T.pr_pos h)).ne'
  refine mul_left_cancel₀ hb ?_
  rw [e1, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := (T.pr_pos h).ne'
  field_simp
  ring

/-- **The date-0 budget telescopes** (MS pp. 652–656): with (17.13), (17.15)–(17.17), net
expenditure up to date `n` equals initial wealth `R₀[z⁰]k(0)` minus the date-0 value
`Σ_{zⁿ}p₀[zⁿ]s[zⁿ]` of the capital carried out of date `n`. -/
theorem stochEqm_telescope {F dF : List S → ℝ → ℝ} {δ k0 : ℝ} {c s ke p0 R0 w0 : List S → ℝ}
    (h13 : equation_17_13 F dF δ p0 R0 w0 ke) (h15 : equation_17_15 k0 s ke)
    (h16 : equation_17_16 F δ c s ke) (h17 : equation_17_17 p0 R0) (n : ℕ) :
    ∑ t ∈ Finset.range (n + 1), stochEqm_netSpend p0 w0 c t =
      R0 [] * k0 - bp_nodeSum n (fun h => p0 h * s h) := by
  have hnode : ∀ t, stochEqm_netSpend p0 w0 c t =
      bp_nodeSum t (fun h => R0 h * ke h) - bp_nodeSum t (fun h => p0 h * s h) := fun t => by
    rw [stochEqm_netSpend, ← bp_nodeSum_sub]
    refine bp_nodeSum_congr t _ _ fun h _ => ?_
    have hc : c h = F h (ke h) + (1 - δ) * ke h - s h := by linarith [h16 h]
    rw [hc, (h13 h).1, (h13 h).2]
    ring
  have hA : ∀ t, bp_nodeSum (t + 1) (fun h => R0 h * ke h) =
      bp_nodeSum t (fun h => p0 h * s h) := fun t => by
    rw [bp_nodeSum_succ]
    refine bp_nodeSum_congr t _ _ fun h _ => ?_
    show ∑ j, R0 (j :: h) * ke (j :: h) = p0 h * s h
    simp only [h15 (_ :: h), pt_prevK]
    rw [← Finset.sum_mul, ← h17 h]
  induction n with
  | zero =>
    rw [Finset.sum_range_one, hnode, bp_nodeSum_zero, h15, pt_prevK]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, hnode, hA]
    ring

/-- The household's budget is exhausted iff the date-0 value of the capital carried forward
vanishes in the limit. -/
theorem stochEqm_exhaust_iff {F dF : List S → ℝ → ℝ} {δ k0 : ℝ} {c s ke p0 R0 w0 : List S → ℝ}
    (h13 : equation_17_13 F dF δ p0 R0 w0 ke) (h15 : equation_17_15 k0 s ke)
    (h16 : equation_17_16 F δ c s ke) (h17 : equation_17_17 p0 R0) :
    Tendsto (fun n => ∑ t ∈ Finset.range n, stochEqm_netSpend p0 w0 c t) atTop (𝓝 (R0 [] * k0))
      ↔ Tendsto (fun n => bp_nodeSum n (fun h => p0 h * s h)) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [stochEqm_telescope h13 h15 h16 h17]
  constructor
  · intro h
    have := (tendsto_const_nhds (x := R0 [] * k0)).sub h
    simpa using this
  · intro h
    have := (tendsto_const_nhds (x := R0 [] * k0)).sub h
    simpa using this

/-- With (17.12), the date-0 value of capital carried forward is `βᵗ E[u′(c)s]/λ`, so budget
exhaustion is the **transversality condition** `βᵗ Σ_{zᵗ} q[zᵗ|z⁰]u′(c[zᵗ])s[zᵗ] → 0`. -/
theorem stochEqm_exhaust_iff_tvc (T : BPTree S) {β : ℝ} {du : List S → ℝ → ℝ}
    {F dF : List S → ℝ → ℝ} {δ k0 lam : ℝ} {c s ke p0 R0 w0 : List S → ℝ} (hlam : 0 < lam)
    (h12 : equation_17_12 T β du lam c p0) (h13 : equation_17_13 F dF δ p0 R0 w0 ke)
    (h15 : equation_17_15 k0 s ke) (h16 : equation_17_16 F δ c s ke)
    (h17 : equation_17_17 p0 R0) :
    Tendsto (fun n => ∑ t ∈ Finset.range n, stochEqm_netSpend p0 w0 c t) atTop (𝓝 (R0 [] * k0))
      ↔ Tendsto (fun t => β ^ t * bp_nodeSum t (fun h => T.pr h * du h (c h) * s h)) atTop
        (𝓝 0) := by
  rw [stochEqm_exhaust_iff h13 h15 h16 h17]
  have e : ∀ t, bp_nodeSum t (fun h => p0 h * s h) =
      lam⁻¹ * (β ^ t * bp_nodeSum t (fun h => T.pr h * du h (c h) * s h)) := fun t => by
    rw [← stochEqm_nodeSum_pow, ← bp_nodeSum_smul]
    refine bp_nodeSum_congr t _ _ fun h _ => ?_
    have hp : p0 h = lam⁻¹ * (β ^ h.length * T.pr h * du h (c h)) := by
      rw [h12 h]; field_simp
    rw [hp]; ring
  simp only [e]
  constructor
  · intro h
    have := h.const_mul lam
    simp only [mul_zero, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul] at this
    exact this
  · intro h
    simpa using h.const_mul lam⁻¹

/-- **Proposition 17.3, decentralisation** (MS p. 656; Exercise 17.13). Let `(c, s)` satisfy
goods-market clearing, the stochastic Euler equation (17.6) and the transversality condition,
with `u′(c) > 0`. With the supporting prices `p₀ = stochEqm_p0`, `R₀`, `w₀` from (17.13) and
`λ = u′(c[z⁰])`, all equilibrium conditions hold. (Marginal utility may depend on the history:
Exercise 17.9.) -/
theorem proposition_17_3_decentralise (T : BPTree S) {β : ℝ} (hβ : 0 < β)
    {du : List S → ℝ → ℝ} {F dF : List S → ℝ → ℝ} {δ k0 : ℝ} {c s : List S → ℝ}
    (hdu : ∀ h, 0 < du h (c h))
    (hres : ∀ h, c h + s h = F h (pt_prevK k0 s h) + (1 - δ) * pt_prevK k0 s h)
    (heuler : ∀ h, du h (c h) = β * ∑ j, T.pr (j :: h) / T.pr h * du (j :: h) (c (j :: h)) *
      (dF (j :: h) (s h) + (1 - δ)))
    (htvc : Tendsto (fun t => β ^ t * bp_nodeSum t (fun h => T.pr h * du h (c h) * s h)) atTop
      (𝓝 0)) :
    stochEqm_IsCE T β du F dF δ k0 c s (pt_prevK k0 s) (stochEqm_p0 T β du c)
      (stochEqm_R0 dF δ (stochEqm_p0 T β du c) (pt_prevK k0 s))
      (stochEqm_w0 F dF (stochEqm_p0 T β du c) (pt_prevK k0 s)) := by
  set lam := du [] (c []) with hlam
  have hl : 0 < lam := hdu []
  have h12 : equation_17_12 T β du lam c (stochEqm_p0 T β du c) := fun h => by
    simp only [stochEqm_p0, ← hlam]
    field_simp
  have h13 : equation_17_13 F dF δ (stochEqm_p0 T β du c)
      (stochEqm_R0 dF δ (stochEqm_p0 T β du c) (pt_prevK k0 s))
      (stochEqm_w0 F dF (stochEqm_p0 T β du c) (pt_prevK k0 s)) (pt_prevK k0 s) :=
    fun _ => ⟨rfl, rfl⟩
  have h15 : equation_17_15 k0 s (pt_prevK k0 s) := fun _ => rfl
  have h16 : equation_17_16 F δ c s (pt_prevK k0 s) := hres
  have h17 : equation_17_17 (stochEqm_p0 T β du c)
      (stochEqm_R0 dF δ (stochEqm_p0 T β du c) (pt_prevK k0 s)) := fun h => by
    simp only [stochEqm_R0, stochEqm_p0, pt_prevK, List.length_cons, ← hlam]
    have he := heuler h
    have hpr := (T.pr_pos h).ne'
    have e : ∀ j, β ^ (h.length + 1) * T.pr (j :: h) * du (j :: h) (c (j :: h)) / lam *
        (dF (j :: h) (s h) + (1 - δ)) = β ^ h.length * T.pr h / lam *
        (β * (T.pr (j :: h) / T.pr h * du (j :: h) (c (j :: h)) *
          (dF (j :: h) (s h) + (1 - δ)))) := fun j => by
      field_simp
      ring
    rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.mul_sum, ← Finset.mul_sum, ← he]
    field_simp
  refine ⟨⟨lam, hl, h12⟩, h13, h15, h16, h17, ?_⟩
  exact (stochEqm_exhaust_iff_tvc T hl h12 h13 h15 h16 h17).2 htvc

/-- **Proposition 17.3, the household maximises** (MS pp. 653–656). Let the plan `c` satisfy
(17.12) with `λ > 0` and exhaust the budget, and let `u(h, ·)` lie below its tangent lines on
`(0, ∞)`. Every positive plan `c′` satisfying the budget (17.10) with the same wealth `W` is
caught up: for every `ε > 0`, eventually `Σ_{t<n}βᵗE u(c′) ≤ Σ_{t<n}βᵗE u(c) + ε`. -/
theorem proposition_17_3_household (T : BPTree S) {β : ℝ} (hβ : 0 ≤ β) {u du : List S → ℝ → ℝ}
    (hu : ∀ h x y, 0 < x → 0 < y → u h y ≤ u h x + du h x * (y - x)) {lam W : ℝ}
    (hlam : 0 < lam) {c c' p0 w0 : List S → ℝ} (hc : ∀ h, 0 < c h) (hc' : ∀ h, 0 < c' h)
    (h12 : equation_17_12 T β du lam c p0)
    (hex : Tendsto (fun n => ∑ t ∈ Finset.range n, stochEqm_netSpend p0 w0 c t) atTop (𝓝 W))
    (hbud : equation_17_10 p0 w0 W c') (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∑ t ∈ Finset.range n, stochEqm_util T β u c' t ≤
      ∑ t ∈ Finset.range n, stochEqm_util T β u c t + ε := by
  obtain ⟨L, hL, hLW⟩ := hbud
  have hstep : ∀ t, stochEqm_util T β u c' t - stochEqm_util T β u c t ≤
      lam * (stochEqm_netSpend p0 w0 c' t - stochEqm_netSpend p0 w0 c t) := fun t => by
    rw [stochEqm_util, stochEqm_util, ← mul_sub, ← bp_nodeSum_sub, ← stochEqm_nodeSum_pow,
      stochEqm_netSpend, stochEqm_netSpend, ← bp_nodeSum_sub, ← bp_nodeSum_smul]
    refine bp_nodeSum_mono t _ _ fun h => ?_
    have h1 := hu h (c h) (c' h) (hc h) (hc' h)
    have h2 : lam * (p0 h * c' h - w0 h - (p0 h * c h - w0 h)) =
        β ^ h.length * T.pr h * du h (c h) * (c' h - c h) := by rw [h12 h]; ring
    rw [h2]
    have hpos : 0 ≤ β ^ h.length * T.pr h := mul_nonneg (pow_nonneg hβ _) (T.pr_pos h).le
    nlinarith [mul_nonneg hpos (by linarith [h1] : (0 : ℝ) ≤ u h (c h) + du h (c h) *
      (c' h - c h) - u h (c' h))]
  have hlim : Tendsto (fun n => lam * (∑ t ∈ Finset.range n, stochEqm_netSpend p0 w0 c' t -
      ∑ t ∈ Finset.range n, stochEqm_netSpend p0 w0 c t)) atTop (𝓝 (lam * (L - W))) :=
    (hL.sub hex).const_mul lam
  have hneg : lam * (L - W) < ε := by nlinarith
  filter_upwards [hlim.eventually (gt_mem_nhds hneg)] with n hn
  have hsum : ∑ t ∈ Finset.range n, stochEqm_util T β u c' t -
      ∑ t ∈ Finset.range n, stochEqm_util T β u c t ≤
      lam * (∑ t ∈ Finset.range n, stochEqm_netSpend p0 w0 c' t -
        ∑ t ∈ Finset.range n, stochEqm_netSpend p0 w0 c t) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => hstep t
  linarith

/-- **Proposition 17.3, the household maximises**, series form: if both utility series converge,
`Σₜ βᵗE u(c′) ≤ Σₜ βᵗE u(c)`. -/
theorem proposition_17_3_household_tsum (T : BPTree S) {β : ℝ} (hβ : 0 ≤ β)
    {u du : List S → ℝ → ℝ} (hu : ∀ h x y, 0 < x → 0 < y → u h y ≤ u h x + du h x * (y - x))
    {lam W : ℝ} (hlam : 0 < lam) {c c' p0 w0 : List S → ℝ} (hc : ∀ h, 0 < c h)
    (hc' : ∀ h, 0 < c' h) (h12 : equation_17_12 T β du lam c p0)
    (hex : Tendsto (fun n => ∑ t ∈ Finset.range n, stochEqm_netSpend p0 w0 c t) atTop (𝓝 W))
    (hbud : equation_17_10 p0 w0 W c') (hs : Summable (stochEqm_util T β u c))
    (hs' : Summable (stochEqm_util T β u c')) :
    ∑' t, stochEqm_util T β u c' t ≤ ∑' t, stochEqm_util T β u c t := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  exact le_of_tendsto_of_tendsto hs'.hasSum.tendsto_sum_nat
    (hs.hasSum.tendsto_sum_nat.add_const ε)
    (proposition_17_3_household T hβ hu hlam hc hc' h12 hex hbud ε hε)

omit [Fintype S] in
/-- **Proposition 17.3, the firm maximises** (MS p. 654–655). If `f(·, z(t))` lies below its
tangent at `kᵉ[zᵗ]` and `p₀[zᵗ] ≥ 0`, the prices (17.13) make the per-worker profit
`p₀(f(x) + (1 − δ)x) − R₀x − w₀` nonpositive for every `x ≥ 0`, and zero at `x = kᵉ[zᵗ]`. -/
theorem proposition_17_3_firm {F dF : List S → ℝ → ℝ} {δ : ℝ} {p0 R0 w0 ke : List S → ℝ}
    (h13 : equation_17_13 F dF δ p0 R0 w0 ke) (h : List S) (hp : 0 ≤ p0 h)
    (hconc : ∀ x, 0 ≤ x → F h x ≤ F h (ke h) + dF h (ke h) * (x - ke h)) :
    (∀ x, 0 ≤ x → p0 h * (F h x + (1 - δ) * x) - R0 h * x - w0 h ≤ 0) ∧
      p0 h * (F h (ke h) + (1 - δ) * ke h) - R0 h * ke h - w0 h = 0 := by
  rw [(h13 h).1, (h13 h).2]
  refine ⟨fun x hx => ?_, by ring⟩
  have := mul_le_mul_of_nonneg_left (hconc x hx) hp
  nlinarith

omit [Fintype S] in
/-- **Proposition 17.3, the firm maximises**, with labour (MS p. 654): with constant returns,
`F(K, L) = Lf(K/L)`, the profit `p₀(F(K, L) + (1 − δ)K) − R₀K − w₀L` is nonpositive for all
`K ≥ 0`, `L > 0`. -/
theorem proposition_17_3_firm_crs {F dF : List S → ℝ → ℝ} {δ : ℝ} {p0 R0 w0 ke : List S → ℝ}
    (h13 : equation_17_13 F dF δ p0 R0 w0 ke) (h : List S) (hp : 0 ≤ p0 h)
    (hconc : ∀ x, 0 ≤ x → F h x ≤ F h (ke h) + dF h (ke h) * (x - ke h)) {K L : ℝ}
    (hK : 0 ≤ K) (hL : 0 < L) :
    p0 h * (L * F h (K / L) + (1 - δ) * K) - R0 h * K - w0 h * L ≤ 0 := by
  have h1 := (proposition_17_3_firm h13 h hp hconc).1 (K / L) (div_nonneg hK hL.le)
  set x := K / L with hx
  have hKx : K = L * x := by rw [hx]; field_simp
  rw [hKx]
  nlinarith [mul_le_mul_of_nonneg_left h1 hL.le]

/-- **Acemoglu, MS p. 654, the firm's value**: the printed value carries a spurious factor `βᵗ`
(the prices `p₀[zᵗ]` are already in date-0 units). It multiplies the whole profit at each
history, so the firm's choices are unchanged: maximising `βᵗπ` and `π` are equivalent. -/
theorem stochEqm_firm_value_printed {β : ℝ} (hβ : 0 < β) (t : ℕ) (π : ℝ → ℝ) (x : ℝ) :
    (∀ y, β ^ t * π y ≤ β ^ t * π x) ↔ ∀ y, π y ≤ π x :=
  ⟨fun H y => le_of_mul_le_mul_left (H y) (pow_pos hβ t),
    fun H y => mul_le_mul_of_nonneg_left (H y) (pow_pos hβ t).le⟩

/-- **Proposition 17.3, every equilibrium allocation is optimal** (MS p. 656). Let `u` lie below
its tangents, `f(·, z) + (1 − δ)·` below its tangent at the plan's capital, `k(0) ≥ 0`, and the
utility series converge. The allocation of a competitive equilibrium solves the planner's
problem (17.2)–(17.3): the equilibrium conditions give the Euler equation (`equation_17_18`) and,
through budget exhaustion, the transversality condition (`stochEqm_exhaust_iff_tvc`), which are
sufficient (AKMM `pt_euler_tvc_optimal`). -/
theorem proposition_17_3_optimal (T : BPTree S) {β : ℝ} (hβ : 0 < β) {u du : ℝ → ℝ}
    (hu : ∀ c c', 0 < c → 0 < c' → u c' ≤ u c + du c * (c' - c))
    {F dF : List S → ℝ → ℝ} {δ k0 : ℝ} (hk0 : 0 ≤ k0) {c s ke p0 R0 w0 : List S → ℝ}
    (hc : ∀ h, 0 < c h) (hs : ∀ h, 0 ≤ s h) (hdu : ∀ h, 0 < du (c h))
    (hsum : Summable (pt_util T β u c))
    (hf : ∀ h k', 0 ≤ k' → F h k' + (1 - δ) * k' ≤
      F h (pt_prevK k0 s h) + (1 - δ) * pt_prevK k0 s h +
        (dF h (pt_prevK k0 s h) + (1 - δ)) * (k' - pt_prevK k0 s h))
    (hce : stochEqm_IsCE T β (fun _ => du) F dF δ k0 c s ke p0 R0 w0) :
    pt_Optimal T β u (fun h k => F h k + (1 - δ) * k) id k0 c s := by
  obtain ⟨⟨lam, hlam, h12⟩, h13, h15, h16, h17, hex⟩ := hce
  have htvc := (stochEqm_exhaust_iff_tvc T hlam h12 h13 h15 h16 h17).1 hex
  have hres : pt_Resource (fun h k => F h k + (1 - δ) * k) id k0 c s := fun h => by
    have := h16 h
    rw [h15 h] at this
    simp only [id]
    linarith
  exact pt_euler_tvc_optimal T hβ hu (f2 := fun h k => dF h k + (1 - δ)) hk0 hf hdu
    ⟨hc, hs, hres, hsum⟩ (fun h => equation_17_18 T hβ h12 h13 h15 h17 h) htvc

/-- **Proposition 17.3, an optimal plan is an equilibrium allocation** (MS p. 656), given the
transversality condition. At an optimum with positive saving the Euler equation holds (AKMM
`eq_7_13`), and `proposition_17_3_decentralise` supplies the prices. (Necessity of the
transversality condition at the optimum is not formalised.) -/
theorem proposition_17_3_of_optimal (T : BPTree S) {β : ℝ} (hβ : 0 < β) {u du : ℝ → ℝ}
    (hud : ∀ x, 0 < x → HasDerivAt u (du x) x) {F dF : List S → ℝ → ℝ} {δ k0 : ℝ}
    (hFd : ∀ h k, 0 < k → HasDerivAt (F h) (dF h k) k) {c s : List S → ℝ}
    (hopt : pt_Optimal T β u (fun h k => F h k + (1 - δ) * k) id k0 c s)
    (hs : ∀ h, 0 < s h) (hdu : ∀ h, 0 < du (c h))
    (htvc : Tendsto (fun t => β ^ t * bp_nodeSum t (fun h => T.pr h * du (c h) * s h)) atTop
      (𝓝 0)) :
    stochEqm_IsCE T β (fun _ => du) F dF δ k0 c s (pt_prevK k0 s)
      (stochEqm_p0 T β (fun _ => du) c)
      (stochEqm_R0 dF δ (stochEqm_p0 T β (fun _ => du) c) (pt_prevK k0 s))
      (stochEqm_w0 F dF (stochEqm_p0 T β (fun _ => du) c) (pt_prevK k0 s)) := by
  have hf : ∀ (h : List S) (k : ℝ), 0 < k →
      HasDerivAt ((fun h k => F h k + (1 - δ) * k) h) (dF h k + (1 - δ)) k := fun h k hk =>
    ((hFd h k hk).add ((hasDerivAt_id' k).const_mul (1 - δ))).congr_deriv (by ring)
  have heuler := fun h => eq_7_13 T hβ hud (f2 := fun h k => dF h k + (1 - δ)) hf hopt h (hs h)
  have hres : ∀ h, c h + s h = F h (pt_prevK k0 s h) + (1 - δ) * pt_prevK k0 s h := fun h => by
    have := hopt.1.2.2.1 h
    simp only [id] at this
    linarith
  exact proposition_17_3_decentralise T hβ (du := fun _ => du) hdu hres heuler htvc

/-- **Acemoglu, Proposition 17.3 (MS p. 656): optimal and competitive growth paths coincide.**
For an interior plan (`c > 0`, `s > 0`) with a convergent utility series, with `u`
differentiable and below its tangents, `f(·, z)` differentiable with `f + (1 − δ)·` below its
tangent along the plan, and `k(0) ≥ 0`: the plan is optimal and satisfies the transversality
condition iff it is the allocation of a competitive equilibrium (Arrow–Debreu prices at
date 0). -/
theorem proposition_17_3 (T : BPTree S) {β : ℝ} (hβ : 0 < β) {u du : ℝ → ℝ}
    (hud : ∀ x, 0 < x → HasDerivAt u (du x) x)
    (hu : ∀ c c', 0 < c → 0 < c' → u c' ≤ u c + du c * (c' - c))
    {F dF : List S → ℝ → ℝ} {δ k0 : ℝ} (hk0 : 0 ≤ k0)
    (hFd : ∀ h k, 0 < k → HasDerivAt (F h) (dF h k) k) {c s : List S → ℝ}
    (hf : ∀ h k', 0 ≤ k' → F h k' + (1 - δ) * k' ≤
      F h (pt_prevK k0 s h) + (1 - δ) * pt_prevK k0 s h +
        (dF h (pt_prevK k0 s h) + (1 - δ)) * (k' - pt_prevK k0 s h))
    (hc : ∀ h, 0 < c h) (hs : ∀ h, 0 < s h) (hdu : ∀ h, 0 < du (c h))
    (hsum : Summable (pt_util T β u c)) :
    (pt_Optimal T β u (fun h k => F h k + (1 - δ) * k) id k0 c s ∧
      Tendsto (fun t => β ^ t * bp_nodeSum t (fun h => T.pr h * du (c h) * s h)) atTop (𝓝 0))
      ↔ ∃ p0 R0 w0, stochEqm_IsCE T β (fun _ => du) F dF δ k0 c s (pt_prevK k0 s) p0 R0 w0 := by
  constructor
  · rintro ⟨hopt, htvc⟩
    exact ⟨_, _, _, proposition_17_3_of_optimal T hβ hud hFd hopt hs hdu htvc⟩
  · rintro ⟨p0, R0, w0, hce⟩
    refine ⟨proposition_17_3_optimal T hβ hu hk0 hc (fun h => (hs h).le) hdu hsum hf hce, ?_⟩
    obtain ⟨⟨lam, hlam, h12⟩, h13, h15, h16, h17, hex⟩ := hce
    exact (stochEqm_exhaust_iff_tvc T hlam h12 h13 h15 h16 h17).1 hex

/-- **Acemoglu, Exercise 17.13** (MS p. 693): prove Proposition 17.3 (`proposition_17_3`). -/
theorem exercise_17_13 (T : BPTree S) {β : ℝ} (hβ : 0 < β) {u du : ℝ → ℝ}
    (hud : ∀ x, 0 < x → HasDerivAt u (du x) x)
    (hu : ∀ c c', 0 < c → 0 < c' → u c' ≤ u c + du c * (c' - c))
    {F dF : List S → ℝ → ℝ} {δ k0 : ℝ} (hk0 : 0 ≤ k0)
    (hFd : ∀ h k, 0 < k → HasDerivAt (F h) (dF h k) k) {c s : List S → ℝ}
    (hf : ∀ h k', 0 ≤ k' → F h k' + (1 - δ) * k' ≤
      F h (pt_prevK k0 s h) + (1 - δ) * pt_prevK k0 s h +
        (dF h (pt_prevK k0 s h) + (1 - δ)) * (k' - pt_prevK k0 s h))
    (hc : ∀ h, 0 < c h) (hs : ∀ h, 0 < s h) (hdu : ∀ h, 0 < du (c h))
    (hsum : Summable (pt_util T β u c)) :
    (pt_Optimal T β u (fun h k => F h k + (1 - δ) * k) id k0 c s ∧
      Tendsto (fun t => β ^ t * bp_nodeSum t (fun h => T.pr h * du (c h) * s h)) atTop (𝓝 0))
      ↔ ∃ p0 R0 w0, stochEqm_IsCE T β (fun _ => du) F dF δ k0 c s (pt_prevK k0 s) p0 R0 w0 :=
  proposition_17_3 T hβ hud hu hk0 hFd hf hc hs hdu hsum

/-- **Non-vacuity of Proposition 17.3**: the closed form of Example 17.1 (`u = log`,
`f(k, z) = zk^α`, `δ = 1`, `s = αβzk^α`; AKMM `pt_logC`, `pt_logK`) on any event tree with
productivity in `[a, ā] ⊂ (0, ∞)` is optimal (AKMM `pt_log_optimal`) and, with its supporting
prices, a competitive equilibrium. -/
theorem proposition_17_3_instance (T : BPTree S) {α β : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hβ1 : β < 1) {A : List S → ℝ} {a abar : ℝ} (ha : 0 < a)
    (hA : ∀ h, a ≤ A h ∧ A h ≤ abar) {k0 : ℝ} (hk0 : 0 < k0) :
    pt_Optimal T β Real.log (fun a k => a * k ^ α) A k0 (pt_logC α β A k0) (pt_logK α β A k0) ∧
    stochEqm_IsCE T β (fun _ x => x⁻¹) (fun h k => A h * k ^ α)
      (fun h k => α * A h * k ^ (α - 1)) 1 k0 (pt_logC α β A k0) (pt_logK α β A k0)
      (pt_prevK k0 (pt_logK α β A k0)) (stochEqm_p0 T β (fun _ x => x⁻¹) (pt_logC α β A k0))
      (stochEqm_R0 (fun h k => α * A h * k ^ (α - 1)) 1
        (stochEqm_p0 T β (fun _ x => x⁻¹) (pt_logC α β A k0)) (pt_prevK k0 (pt_logK α β A k0)))
      (stochEqm_w0 (fun h k => A h * k ^ α) (fun h k => α * A h * k ^ (α - 1))
        (stochEqm_p0 T β (fun _ x => x⁻¹) (pt_logC α β A k0))
        (pt_prevK k0 (pt_logK α β A k0))) := by
  have hApos : ∀ h, 0 < A h := fun h => lt_of_lt_of_le ha (hA h).1
  have hαβ : α * β < 1 := by nlinarith
  obtain ⟨hR, hC, -⟩ := pt_log_resource hα hβ hαβ hApos hk0
  refine ⟨pt_log_optimal T hα hα1 hβ hβ1 ha hA hk0, ?_⟩
  refine proposition_17_3_decentralise T hβ (fun h => inv_pos.2 (hC h)) (fun h => ?_)
    (fun h => ?_) (pt_log_tvc T hα hβ hβ1 hαβ hApos hk0)
  · have := hR h
    simp only [sub_self, zero_mul, add_zero]
    linarith
  · simp only [sub_self, add_zero]
    exact pt_log_euler T hα hβ hαβ hApos hk0 h

/-- **The printed budget (17.10) fails** at the supporting prices of any plan with
`f′(k(0), z(0)) + 1 − δ > 1`: the household's net expenditure converges to `R₀[z⁰]k(0)`, which
exceeds the printed initial wealth `k(0)`. -/
theorem stochEqm_printed_budget_fails (T : BPTree S) {β : ℝ} (hβ : 0 < β)
    {du : List S → ℝ → ℝ} {F dF : List S → ℝ → ℝ} {δ k0 : ℝ} {c s : List S → ℝ}
    (hdu : ∀ h, 0 < du h (c h))
    (hres : ∀ h, c h + s h = F h (pt_prevK k0 s h) + (1 - δ) * pt_prevK k0 s h)
    (heuler : ∀ h, du h (c h) = β * ∑ j, T.pr (j :: h) / T.pr h * du (j :: h) (c (j :: h)) *
      (dF (j :: h) (s h) + (1 - δ)))
    (htvc : Tendsto (fun t => β ^ t * bp_nodeSum t (fun h => T.pr h * du h (c h) * s h)) atTop
      (𝓝 0)) (hk0 : 0 < k0) (hR : 1 < dF [] k0 + (1 - δ)) :
    ¬ equation_17_10 (stochEqm_p0 T β du c)
      (stochEqm_w0 F dF (stochEqm_p0 T β du c) (pt_prevK k0 s)) k0 c := by
  rintro ⟨L, hL, hLk⟩
  have hex := (proposition_17_3_decentralise T hβ hdu hres heuler htvc).2.2.2.2.2
  have hLeq := tendsto_nhds_unique hL hex
  have hp : stochEqm_p0 T β du c [] = 1 := by
    simp only [stochEqm_p0, List.length_nil, pow_zero, one_mul, T.pr_nil]
    exact div_self (hdu []).ne'
  have hR0 : stochEqm_R0 dF δ (stochEqm_p0 T β du c) (pt_prevK k0 s) [] =
      dF [] k0 + (1 - δ) := by
    simp only [stochEqm_R0, hp, one_mul, pt_prevK]
  rw [hR0] at hLeq
  nlinarith

/-- **Acemoglu, (17.10), MS p. 652, printed form false.** The printed budget values the
household's initial capital at `1`; but the firm pays `R₀[z⁰] = f′(k(0), z(0)) + 1 − δ` for
capital after `z(0)` is revealed (17.13), so the household's wealth is `R₀[z⁰]k(0)`. With the
printed wealth `k(0)` the optimal plan is not affordable at its (unique) supporting prices:
deterministic tree, `u = log`, `f(k) = k^{1/2}`, `δ = 1`, `β = 1/2`, `k(0) = 1/16`, so
`R₀[z⁰] = f′(1/16) = 2`. The plan is an equilibrium with the corrected wealth
(`proposition_17_3_instance`). -/
theorem equation_17_10_printed_false :
    ¬ equation_17_10
      (stochEqm_p0 bp_detTree (1 / 2) (fun _ x => x⁻¹) (pt_logC (1 / 2) (1 / 2) (fun _ => 1)
        (1 / 16)))
      (stochEqm_w0 (fun _ k => 1 * k ^ ((1 : ℝ) / 2)) (fun _ k => 1 / 2 * 1 * k ^ ((1 : ℝ) / 2 - 1))
        (stochEqm_p0 bp_detTree (1 / 2) (fun _ x => x⁻¹) (pt_logC (1 / 2) (1 / 2) (fun _ => 1)
          (1 / 16))) (pt_prevK (1 / 16) (pt_logK (1 / 2) (1 / 2) (fun _ => 1) (1 / 16))))
      (1 / 16) (pt_logC (1 / 2) (1 / 2) (fun _ => 1) (1 / 16)) := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hαβ : (1 : ℝ) / 2 * (1 / 2) < 1 := by norm_num
  have hA : ∀ h : List Unit, (0 : ℝ) < (fun _ => (1 : ℝ)) h := fun _ => one_pos
  have hk0 : (0 : ℝ) < 1 / 16 := by norm_num
  obtain ⟨hR, hC, -⟩ := pt_log_resource hα hα hαβ hA hk0
  have h4 : ((1 : ℝ) / 16) ^ ((1 : ℝ) / 2 - 1) = 4 := by
    rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num, Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow, show (1 : ℝ) / 16 = (1 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  refine stochEqm_printed_budget_fails (δ := 1) bp_detTree hα (fun h => inv_pos.2 (hC h))
    (fun h => ?_) (fun h => ?_) (pt_log_tvc bp_detTree hα hα (by norm_num) hαβ hA hk0) hk0 ?_
  · have := hR h
    simp only [sub_self, zero_mul, add_zero]
    linarith
  · simp only [sub_self, add_zero]
    exact pt_log_euler bp_detTree hα hα hαβ hA hk0 h
  · simp only [h4]
    norm_num

/-! ### Sequential trading (17.19)–(17.21) -/

/-- **Acemoglu, MS p. 657**: the price at `zᵗ` of the Arrow security paying one unit of the good
in state `z(t+1)`, `p̄[z(t+1) | zᵗ] = p₀[zᵗ⁺¹]/p₀[zᵗ]`. -/
noncomputable def stochEqm_pbar (p0 : List S → ℝ) (h : List S) (j : S) : ℝ := p0 (j :: h) / p0 h

/-- **Acemoglu, MS p. 658**: the price of capital after `zᵗ` in units of the date-`t` good,
`R[z′ | z] = R₀[zᵗ]/p₀[zᵗ]`. -/
noncomputable def stochEqm_Rseq (p0 R0 : List S → ℝ) (h : List S) : ℝ := R0 h / p0 h

/-- **Acemoglu, (17.21), MS p. 658**: with positive prices, the no-arbitrage condition (17.17)
is `Σ_{z′} p̄[z′ | z]R[z′ | z] = 1`. -/
theorem equation_17_21 {p0 R0 : List S → ℝ} (hp : ∀ h, 0 < p0 h) (h : List S) :
    p0 h = ∑ j, R0 (j :: h) ↔ ∑ j, stochEqm_pbar p0 h j * stochEqm_Rseq p0 R0 (j :: h) = 1 := by
  have e : ∑ j, stochEqm_pbar p0 h j * stochEqm_Rseq p0 R0 (j :: h) =
      (∑ j, R0 (j :: h)) / p0 h := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := (hp (j :: h)).ne'
    simp only [stochEqm_pbar, stochEqm_Rseq]
    field_simp
  rw [e, div_eq_one_iff_eq (hp h).ne', eq_comm]

/-- **Acemoglu, Exercise 17.16 (MS p. 693): derive (17.21).** Buying `x` units of the good to
carry as capital and selling `xR[z′ | z]` Arrow securities in each state `z′` has no payoff
next period and costs `x − Σ p̄xR` today; there is no arbitrage (no such strategy with negative
cost) iff `Σ p̄R = 1`. -/
theorem exercise_17_16 (pb R : S → ℝ) :
    (∀ x : ℝ, 0 ≤ x - ∑ j, pb j * (x * R j)) ↔ ∑ j, pb j * R j = 1 := by
  have e : ∀ x : ℝ, x - ∑ j, pb j * (x * R j) = x * (1 - ∑ j, pb j * R j) := fun x => by
    rw [mul_sub, mul_one, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [e]
  constructor
  · intro H
    have h1 := H 1
    have h2 := H (-1)
    linarith
  · intro H x
    rw [H, sub_self, mul_zero]

/-- **Acemoglu, (17.20), MS p. 658**: from (17.12), the first-order condition for Arrow securities
`p̄[z′ | z]u′(c[zᵗ]) = βq[z′ | z]u′(c[zᵗ⁺¹])` (with the envelope condition `V_a = u′(c)`). -/
theorem equation_17_20 (T : BPTree S) {β : ℝ} {du : List S → ℝ → ℝ} {lam : ℝ} (hlam : lam ≠ 0)
    {c p0 : List S → ℝ} (hp : ∀ h, 0 < p0 h) (h12 : equation_17_12 T β du lam c p0)
    (h : List S) (j : S) :
    stochEqm_pbar p0 h j * du h (c h) =
      β * (T.pr (j :: h) / T.pr h) * du (j :: h) (c (j :: h)) := by
  have a := h12 h
  have b := h12 (j :: h)
  rw [List.length_cons, pow_succ] at b
  have hp0 := (hp h).ne'
  have hpr := (T.pr_pos h).ne'
  have ep : p0 h = β ^ h.length * T.pr h * du h (c h) / lam := by
    rw [a]; field_simp
  have ep' : p0 (j :: h) = β ^ h.length * β * T.pr (j :: h) * du (j :: h) (c (j :: h)) / lam := by
    rw [b]; field_simp
  have hdu : du h (c h) ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_div] at ep
    exact hp0 ep
  have hb : β ^ h.length ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_mul, zero_div] at ep
    exact hp0 ep
  rw [stochEqm_pbar, ep', ep]
  field_simp

/-- **Acemoglu, MS p. 658**: multiplying (17.20) by `R[z′ | z]`, summing over `z′` and using
(17.21) gives the Euler equation `u′(c) = βE[R[z′ | z]u′(c′) | z]`, identical to (17.6). -/
theorem stochEqm_seq_euler {β x : ℝ} {pb R q y : S → ℝ} (h20 : ∀ j, pb j * x = β * q j * y j)
    (h21 : ∑ j, pb j * R j = 1) : x = β * ∑ j, q j * R j * y j := by
  calc x = x * ∑ j, pb j * R j := by rw [h21, mul_one]
    _ = ∑ j, (pb j * x) * R j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ = β * ∑ j, q j * R j * y j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [h20 j]; ring

/-- **Acemoglu, sequential budget, MS p. 657, corrected**: `c[zᵗ] + Σ_{z(t+1)} p̄[z(t+1) | zᵗ]
a[(zᵗ, z(t+1))] ≤ w[zᵗ] + a[zᵗ]` (the book's left side has `a[(zᵗ⁻¹, z(t))]`). -/
def stochEqm_seqBudget (pb : List S → S → ℝ) (w a c : List S → ℝ) : Prop :=
  ∀ h, c h + ∑ j, pb h j * a (j :: h) ≤ w h + a h

/-- **Acemoglu, Exercise 17.14 (MS p. 693): sequential trading.** In a competitive equilibrium
with positive prices, the allocation satisfies every sequential budget with equality, when the
household holds the Arrow securities `a[zᵗ] = R[zᵗ]kᵉ[zᵗ]` (its capital, valued in date-`t` goods)
and earns `w[zᵗ] = w₀[zᵗ]/p₀[zᵗ]`; in particular `a[(zᵗ, z′)] = R[(zᵗ, z′)]s[zᵗ]`: the same
capital in every successor state (MS p. 658). -/
theorem exercise_17_14 (T : BPTree S) {β : ℝ} {du : List S → ℝ → ℝ} {F dF : List S → ℝ → ℝ}
    {δ k0 : ℝ} {c s ke p0 R0 w0 : List S → ℝ} (hp : ∀ h, 0 < p0 h)
    (hce : stochEqm_IsCE T β du F dF δ k0 c s ke p0 R0 w0) :
    (∀ h, c h + ∑ j, stochEqm_pbar p0 h j * (stochEqm_Rseq p0 R0 (j :: h) * ke (j :: h)) =
      w0 h / p0 h + stochEqm_Rseq p0 R0 h * ke h) ∧
    stochEqm_seqBudget (stochEqm_pbar p0) (fun h => w0 h / p0 h)
      (fun h => stochEqm_Rseq p0 R0 h * ke h) c ∧
    (∀ h j, stochEqm_Rseq p0 R0 (j :: h) * ke (j :: h) = stochEqm_Rseq p0 R0 (j :: h) * s h) := by
  obtain ⟨-, h13, h15, h16, h17, -⟩ := hce
  have hnext : ∀ h j, ke (j :: h) = s h := fun h j => by rw [h15, pt_prevK]
  have hbud : ∀ h, c h + ∑ j, stochEqm_pbar p0 h j * (stochEqm_Rseq p0 R0 (j :: h) *
      ke (j :: h)) = w0 h / p0 h + stochEqm_Rseq p0 R0 h * ke h := fun h => by
    have e1 : ∑ j, stochEqm_pbar p0 h j * (stochEqm_Rseq p0 R0 (j :: h) * ke (j :: h)) = s h := by
      have h21 := (equation_17_21 hp h).1 (h17 h)
      calc _ = (∑ j, stochEqm_pbar p0 h j * stochEqm_Rseq p0 R0 (j :: h)) * s h := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ => by rw [hnext]; ring
        _ = s h := by rw [h21, one_mul]
    have hp0 := (hp h).ne'
    rw [e1, stochEqm_Rseq, (h13 h).1, (h13 h).2]
    field_simp
    linarith [h16 h]
  exact ⟨hbud, fun h => (hbud h).le, fun h j => by rw [hnext]⟩

/-! ### Exercises 17.9 and 17.12 -/

/-- **Acemoglu, Exercise 17.12 (MS p. 693): a rental market for capital.** If capital is rented
at `r₀[zᵗ] = p₀[zᵗ]f′(kᵉ[zᵗ], z(t))` (the rental firm's first-order condition), the price of a
unit of capital is `R₀ = r₀ + (1 − δ)p₀` (rent plus the undepreciated unit), which is (17.13);
so the no-arbitrage condition `p₀[zᵗ] = Σ(r₀ + (1 − δ)p₀)[zᵗ⁺¹]` is (17.17) and the two
formulations have the same equilibria. -/
theorem exercise_17_12 {dF : List S → ℝ → ℝ} {δ : ℝ} {p0 r0 ke : List S → ℝ}
    (hr : ∀ h, r0 h = p0 h * dF h (ke h)) :
    (∀ h, r0 h + (1 - δ) * p0 h = stochEqm_R0 dF δ p0 ke h) ∧
      (equation_17_17 p0 (fun h => r0 h + (1 - δ) * p0 h) ↔
        equation_17_17 p0 (stochEqm_R0 dF δ p0 ke)) := by
  have e : ∀ h, r0 h + (1 - δ) * p0 h = stochEqm_R0 dF δ p0 ke h := fun h => by
    rw [hr, stochEqm_R0]; ring
  refine ⟨e, ?_⟩
  have : (fun h => r0 h + (1 - δ) * p0 h) = stochEqm_R0 dF δ p0 ke := funext e
  rw [this]

omit [Fintype S] in
/-- **Acemoglu, Exercise 17.12**, the rental firm maximises: profit `p₀f(x) − r₀x − w₀` is
nonpositive for `x ≥ 0` and zero at `kᵉ`, at the prices `r₀ = p₀f′`, `w₀ = p₀(f − kᵉf′)`. -/
theorem exercise_17_12_firm {F dF : List S → ℝ → ℝ} {p0 r0 w0 ke : List S → ℝ} (h : List S)
    (hr : r0 h = p0 h * dF h (ke h)) (hw : w0 h = p0 h * (F h (ke h) - ke h * dF h (ke h)))
    (hp : 0 ≤ p0 h) (hconc : ∀ x, 0 ≤ x → F h x ≤ F h (ke h) + dF h (ke h) * (x - ke h)) :
    (∀ x, 0 ≤ x → p0 h * F h x - r0 h * x - w0 h ≤ 0) ∧
      p0 h * F h (ke h) - r0 h * ke h - w0 h = 0 := by
  rw [hr, hw]
  refine ⟨fun x hx => ?_, by ring⟩
  have := mul_le_mul_of_nonneg_left (hconc x hx) hp
  nlinarith

/-- **Acemoglu, Exercise 17.9 (1) (MS p. 692): preference shocks.** With utility `U(c, b)` and a
preference shock `b[zᵗ]` (any process on the tree, e.g. a Markov chain jointly with `z`), the
equilibrium consumption satisfies the modified stochastic Euler equation
`U_c(c, b) = βE[U_c(c′, b′)(f′(s, z′) + 1 − δ) | zᵗ]`. -/
theorem exercise_17_9_1 (T : BPTree S) {β : ℝ} (hβ : 0 < β) {Uc : ℝ → ℝ → ℝ} {b : List S → ℝ}
    {F dF : List S → ℝ → ℝ} {δ k0 : ℝ} {c s ke p0 R0 w0 : List S → ℝ}
    (hce : stochEqm_IsCE T β (fun h x => Uc x (b h)) F dF δ k0 c s ke p0 R0 w0) (h : List S) :
    Uc (c h) (b h) = β * ∑ j, T.pr (j :: h) / T.pr h * Uc (c (j :: h)) (b (j :: h)) *
      (dF (j :: h) (s h) + (1 - δ)) := by
  obtain ⟨⟨lam, -, h12⟩, h13, h15, -, h17, -⟩ := hce
  exact equation_17_18 T hβ h12 h13 h15 h17 h

/-- **Acemoglu, Exercise 17.9 (2) (MS p. 693): the optimum with preference shocks can be
decentralised.** A plan satisfying goods-market clearing, the modified Euler equation and the
transversality condition is, at the supporting prices, a competitive equilibrium in which the
household maximises (for `U(·, b)` below its tangents). (The text's route through Theorem 5.7
is replaced by this direct verification.) -/
theorem exercise_17_9_2 (T : BPTree S) {β : ℝ} (hβ : 0 < β) {U Uc : ℝ → ℝ → ℝ}
    (hU : ∀ b x y, 0 < x → 0 < y → U y b ≤ U x b + Uc x b * (y - x)) {b : List S → ℝ}
    {F dF : List S → ℝ → ℝ} {δ k0 : ℝ} {c s : List S → ℝ} (hc : ∀ h, 0 < c h)
    (hdu : ∀ h, 0 < Uc (c h) (b h))
    (hres : ∀ h, c h + s h = F h (pt_prevK k0 s h) + (1 - δ) * pt_prevK k0 s h)
    (heuler : ∀ h, Uc (c h) (b h) = β * ∑ j, T.pr (j :: h) / T.pr h *
      Uc (c (j :: h)) (b (j :: h)) * (dF (j :: h) (s h) + (1 - δ)))
    (htvc : Tendsto (fun t => β ^ t * bp_nodeSum t (fun h => T.pr h * Uc (c h) (b h) * s h))
      atTop (𝓝 0)) :
    stochEqm_IsCE T β (fun h x => Uc x (b h)) F dF δ k0 c s (pt_prevK k0 s)
      (stochEqm_p0 T β (fun h x => Uc x (b h)) c)
      (stochEqm_R0 dF δ (stochEqm_p0 T β (fun h x => Uc x (b h)) c) (pt_prevK k0 s))
      (stochEqm_w0 F dF (stochEqm_p0 T β (fun h x => Uc x (b h)) c) (pt_prevK k0 s)) ∧
    ∀ c' : List S → ℝ, (∀ h, 0 < c' h) →
      equation_17_10 (stochEqm_p0 T β (fun h x => Uc x (b h)) c)
        (stochEqm_w0 F dF (stochEqm_p0 T β (fun h x => Uc x (b h)) c) (pt_prevK k0 s))
        (stochEqm_R0 dF δ (stochEqm_p0 T β (fun h x => Uc x (b h)) c) (pt_prevK k0 s) [] * k0)
        c' →
      ∀ ε > 0, ∀ᶠ n in atTop, ∑ t ∈ Finset.range n, stochEqm_util T β (fun h x => U x (b h)) c' t ≤
        ∑ t ∈ Finset.range n, stochEqm_util T β (fun h x => U x (b h)) c t + ε := by
  have hce := proposition_17_3_decentralise T hβ (du := fun h x => Uc x (b h)) hdu hres heuler
    htvc
  refine ⟨hce, fun c' hc' hbud ε hε => ?_⟩
  obtain ⟨⟨lam, hlam, h12⟩, -, -, -, -, hex⟩ := hce
  exact proposition_17_3_household T hβ.le (u := fun h x => U x (b h)) (fun h x y hx hy =>
    hU (b h) x y hx hy) hlam hc hc' h12 hex hbud ε hε

end StochEqm

end Acemoglu.StochasticGrowth
