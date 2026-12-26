/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib.Probability.Martingale.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import LSOverview.SavingsProblem
import LSSelfInsurance.IIDDivergence
import IncompleteMarkets.SIBounded
import StochasticDP

/-!
# The permanent-income hypothesis (Acemoglu §16.5.1, Exercises 16.7–16.10)

A consumer with assets `a`, i.i.d. labour income `w ∈ {w₁, …, w_N}` (probabilities `q_j`) and
interest rate `r > 0` has the flow budget `a′ = (1 + r)(a + w − c)` and maximizes
`E₀ ∑ βᵗ u(c(t))`.

* `pih_b1_eq_tsum`, `pih_endogenous_borrowing_limit`, `pih_borrowing_limit_sustainable`,
  `pih_min_income_prob_pos` (MS p. 632): the **endogenous borrowing limit**
  `a ≥ −b₁ = −∑ₛ w₁/(1 + r)ˢ = −(1 + r)w₁/r`: below it, a run of minimum incomes (which has
  positive probability for every finite length) drives the discounted debt away from zero even
  with zero consumption; at `−b₁` zero consumption is sustainable.
* `equation_16_23` (first-order condition), `equation_16_24` (the stochastic Euler equation
  `u′(c(t)) = β(1 + r)E_t u′(c(t+1))`), `equation_16_25` (Hall: with `u(c) = φc − c²/2`,
  `c(t) = (1 − κ)φ + κE_t c(t+1)`, `κ = β(1 + r)`), `pih_martingale`, `pih_martingale_process`
  (`β(1 + r) = 1`: consumption is a martingale, via LS `eq_1_3_4_martingale`), `pih_drift`
  (sub/supermartingale by the sign of `κ − 1`).
* `exercise_16_7`: with CRRA (log) utility the Euler equation holds for every two-point
  consumption-growth distribution `{s, s/(2s − 1)}`, but expected growth `(s − 1)²/(2s − 1)`
  depends on the risk `s`: excess-sensitivity tests can reject although (16.24) holds.
* `exercise_16_8_1`, `exercise_16_8_2`: Euler equations with a deterministic `r(t)` and with an
  i.i.d. random `r`; `pih_forecast_error_orthogonal`: Euler residuals are orthogonal to current
  information, which is what excess-sensitivity tests use.
* `exercise_16_9`: with Markov income (16.24) still holds, and with quadratic utility a
  regression of consumption growth on any information of the (less informed) econometrician
  has zero coefficient.
* `exercise_16_10_1`: consumption cannot converge (uniformly over income histories) to a
  constant.
* `exercise_16_10_2`: CRRA, `β(1 + r) < 1`, the restriction `a ≥ 0` of p. 633: assets stay
  bounded (from Miao's Lemma 8.3.3, Schechtman–Escudero).
* `pih_handToMouth_optimal`, `exercise_16_10_3_printed_false`: an explicit model with
  `β(1 + r) < 1` and non-degenerate income whose optimal plan (hand-to-mouth) keeps assets
  bounded and consumption bounded: printed (3)–(4) are false for `β(1 + r) < 1`.
* `exercise_16_10_3`, `exercise_16_10_4` (corrected to `β(1 + r) ≥ 1`): `u′(c(t))` is a
  supermartingale and converges a.s.; if consumption diverges, assets are unbounded;
  `exercise_16_10_4_eq`: at `β(1 + r) = 1`, `c(t) → ∞` a.s. (LS `iid_divergence`).
  `exercise_16_10_4_printed_false`: for `β(1 + r) < 1`, (16.24) gives
  `u′(c(t)) < E_t u′(c(t+1))`, not the printed `≥`. The a.s. divergence for `β(1 + r) > 1` is
  deferred: `pih_ConsumptionDiverges` with instance `pih_consumptionDiverges_instance`.
-/

namespace Acemoglu.StochasticDynamicProgramming

open MeasureTheory ProbabilityTheory Filter Topology Set

section PermanentIncome

/-- The endogenous borrowing limit `b₁ = (1 + r)w₁/r` (MS p. 632). -/
noncomputable def pih_b1 (r w₁ : ℝ) : ℝ := (1 + r) * w₁ / r

/-- **Acemoglu, MS p. 632.** `b₁ = ∑_{s ≥ 0} w₁/(1 + r)ˢ = (1 + r)w₁/r`. -/
theorem pih_b1_eq_tsum {r : ℝ} (hr : 0 < r) (w₁ : ℝ) :
    ∑' s : ℕ, w₁ / (1 + r) ^ s = pih_b1 r w₁ := by
  have h1 : 1 / (1 + r) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hg := tsum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / (1 + r)) h1
  have e : ∀ s : ℕ, w₁ / (1 + r) ^ s = w₁ * (1 / (1 + r)) ^ s := fun s => by
    rw [one_div_pow, mul_one_div]
  have hr0 : r ≠ 0 := hr.ne'
  have hr1 : 1 + r ≠ 0 := by linarith
  simp only [e, tsum_mul_left, hg, pih_b1]
  rw [show (1 : ℝ) - 1 / (1 + r) = r / (1 + r) by field_simp; ring, inv_div]
  field_simp

/-- **Acemoglu, MS p. 632: the endogenous borrowing limit.** Let `r > 0`, `w₁ ≥ 0` be the lowest
income and suppose income stays at `w₁` from date `t` on, with `c ≥ 0` and the flow budget. If
`a(t) < −b₁`, then the discounted assets `a(t + k)/(1 + r)ᵏ` stay below `a(t) + b₁ < 0` for every
`k`; so the lifetime budget constraint (16.21) (equivalently the no-Ponzi condition
`liminf a(t + k)/(1 + r)ᵏ ≥ 0`) fails along this income path. -/
theorem pih_endogenous_borrowing_limit {r w₁ : ℝ} (hr : 0 < r) (hw : 0 ≤ w₁) {a c : ℕ → ℝ}
    {t : ℕ} (hc : ∀ s, 0 ≤ c s) (hbud : ∀ s, t ≤ s → a (s + 1) = (1 + r) * (a s + w₁ - c s))
    (ha : a t < -pih_b1 r w₁) :
    (∀ k : ℕ, a (t + k) / (1 + r) ^ k ≤ a t + pih_b1 r w₁) ∧
      ¬ ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, -ε ≤ a (t + k) / (1 + r) ^ k := by
  have hb0 : 0 ≤ pih_b1 r w₁ := by unfold pih_b1; positivity
  have hr1 : (0 : ℝ) < 1 + r := by linarith
  have hd : ∀ k : ℕ, a (t + k) + pih_b1 r w₁ ≤ (1 + r) ^ k * (a t + pih_b1 r w₁) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := hbud (t + k) (Nat.le_add_right t k)
      have hid : a (t + k + 1) + pih_b1 r w₁ = (1 + r) * (a (t + k) + pih_b1 r w₁ - c (t + k)) := by
        rw [hk]; unfold pih_b1; field_simp; ring
      rw [← add_assoc, hid, pow_succ]
      have := hc (t + k)
      nlinarith
  have hbound : ∀ k : ℕ, a (t + k) / (1 + r) ^ k ≤ a t + pih_b1 r w₁ := fun k => by
    have hp : (0 : ℝ) < (1 + r) ^ k := pow_pos hr1 k
    rw [div_le_iff₀ hp]
    have := hd k
    have h1 : 1 ≤ (1 + r) ^ k := one_le_pow₀ (by linarith)
    nlinarith
  refine ⟨hbound, fun h => ?_⟩
  obtain ⟨K, hK⟩ := h (-(a t + pih_b1 r w₁) / 2) (by linarith)
  have := hK K le_rfl
  have := hbound K
  linarith

/-- **Acemoglu, MS p. 632.** At the limit `a = −b₁`, zero consumption with the minimum income
keeps assets at `−b₁` forever: the limit can be sustained. -/
theorem pih_borrowing_limit_sustainable {r : ℝ} (hr : 0 < r) (w₁ : ℝ) :
    (1 + r) * (-pih_b1 r w₁ + w₁ - 0) = -pih_b1 r w₁ := by
  unfold pih_b1; field_simp; ring

/-- **Acemoglu, MS p. 632.** With `q₁ > 0`, a run of `T` minimum incomes has probability
`q₁ᵀ > 0` for every finite `T`. -/
theorem pih_min_income_prob_pos {q₁ : ℝ} (hq : 0 < q₁) (T : ℕ) : 0 < q₁ ^ T := pow_pos hq T

variable {ι : Type*} [Fintype ι]

/-- **Acemoglu, (16.23), MS p. 633.** If `a*` is an interior maximizer of
`a′ ↦ u(a + w − a′/(1 + r)) + βE V(a′, w′)` (i.i.d. income `w_j` with probabilities `q_j`), `u`
has derivative `u′(c)` at `c = a + w − a*/(1 + r)` and each `V(·, w_j)` derivative `V_a(a*, w_j)`,
then `u′(c)/(1 + r) = βE[V_a(a*, w′)]`. -/
theorem equation_16_23 {r β a w astar : ℝ} (hr : 0 < r) {u : ℝ → ℝ} {V : ℝ → ι → ℝ}
    {q : ι → ℝ} {S : Set ℝ} (hint : S ∈ 𝓝 astar)
    (hmax : ∀ a' ∈ S, u (a + w - a' / (1 + r)) + β * ∑ j, q j * V a' j ≤
      u (a + w - astar / (1 + r)) + β * ∑ j, q j * V astar j)
    {du : ℝ} (hu : HasDerivAt u du (a + w - astar / (1 + r))) {dV : ι → ℝ}
    (hV : ∀ j, HasDerivAt (fun a' => V a' j) (dV j) astar) :
    du / (1 + r) = β * ∑ j, q j * dV j := by
  have hc : HasDerivAt (fun a' => a + w - a' / (1 + r)) (-(1 / (1 + r))) astar := by
    simpa using ((hasDerivAt_id astar).div_const (1 + r)).const_sub (a + w)
  have hD : HasDerivAt (fun a' => u (a + w - a' / (1 + r)) + β * ∑ j, q j * V a' j)
      (du * -(1 / (1 + r)) + β * ∑ j, q j * dV j) astar :=
    (hu.comp astar hc).add ((HasDerivAt.fun_sum fun j _ => (hV j).const_mul (q j)).const_mul β)
  have hloc : IsLocalMax (fun a' => u (a + w - a' / (1 + r)) + β * ∑ j, q j * V a' j) astar :=
    Filter.mem_of_superset hint fun a' ha' => hmax a' ha'
  have := hloc.hasDerivAt_eq_zero hD
  have hr1 : (1 + r) ≠ 0 := by linarith
  field_simp at this ⊢
  linarith

/-- **Acemoglu, (16.24), MS p. 633: the stochastic Euler equation of the permanent-income
hypothesis.** If the consumption policy `c(a, w)` (with `a′ = (1 + r)(a + w − c(a, w))`)
satisfies the first-order condition (16.23) and the envelope condition `V_a(a, w) = u′(c(a, w))`
(Theorem 16.6), then `u′(c(a, w)) = β(1 + r)E u′(c(a′, w′))`. -/
theorem equation_16_24 {r β : ℝ} (hr : 0 < r) {du : ℝ → ℝ} {dV : ℝ → ι → ℝ} {q : ι → ℝ}
    {w : ι → ℝ} {cpol : ℝ → ι → ℝ}
    (hfoc : ∀ a i, du (cpol a i) / (1 + r) =
      β * ∑ j, q j * dV ((1 + r) * (a + w i - cpol a i)) j)
    (henv : ∀ a j, dV a j = du (cpol a j)) (a : ℝ) (i : ι) :
    du (cpol a i) =
      β * (1 + r) * ∑ j, q j * du (cpol ((1 + r) * (a + w i - cpol a i)) j) := by
  have h := hfoc a i
  simp only [henv] at h
  have hr1 : (1 + r) ≠ 0 := by linarith
  field_simp at h
  linarith

/-- **Acemoglu, (16.25), MS p. 634: Hall's equation.** With `u(c) = φc − c²/2` (`u′ = φ − c`),
the Euler equation `u′(c) = κE u′(c′)` (`κ = β(1 + r)`, probabilities summing to one) is
`c = (1 − κ)φ + κE c′`. -/
theorem equation_16_25 {φ κ c : ℝ} {q c' : ι → ℝ} (hq : ∑ j, q j = 1)
    (heul : φ - c = κ * ∑ j, q j * (φ - c' j)) :
    c = (1 - κ) * φ + κ * ∑ j, q j * c' j := by
  have : ∑ j, q j * (φ - c' j) = φ - ∑ j, q j * c' j := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq, one_mul]
  rw [this] at heul
  linarith

/-- **Acemoglu, MS p. 634: the martingale property.** With `β = (1 + r)⁻¹` (`κ = 1`), Hall's
equation is `c = E c′`. -/
theorem pih_martingale {φ c : ℝ} {q c' : ι → ℝ} (hq : ∑ j, q j = 1)
    (heul : φ - c = 1 * ∑ j, q j * (φ - c' j)) : c = ∑ j, q j * c' j := by
  have := equation_16_25 hq heul
  linarith

/-- **Acemoglu, MS p. 634: sub- and supermartingales.** Below the bliss point (`c < φ`), Hall's
equation gives `E c′ > c` when `κ > 1` and `E c′ < c` when `0 < κ < 1`: whether consumption is a
sub- or supermartingale depends on `β(1 + r)`. -/
theorem pih_drift {φ κ c : ℝ} {q c' : ι → ℝ} (hq : ∑ j, q j = 1)
    (heul : φ - c = κ * ∑ j, q j * (φ - c' j)) (hc : c < φ) (hκ : 0 < κ) :
    (1 < κ → c < ∑ j, q j * c' j) ∧ (κ < 1 → ∑ j, q j * c' j < c) := by
  have h := equation_16_25 hq heul
  have hE : ∑ j, q j * c' j = (c - (1 - κ) * φ) / κ := by
    field_simp; linarith
  rw [hE]
  constructor
  · intro h1; rw [lt_div_iff₀ hκ]; nlinarith
  · intro h1; rw [div_lt_iff₀ hκ]; nlinarith

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Acemoglu, MS p. 634, on a filtered probability space.** With `u′(c) = φ − c`,
`β(1 + r) = 1` and the Euler equation `φ − c(t) = E[β(1 + r)(φ − c(t+1)) | ℱ_t]`, adapted and
integrable consumption is a martingale (LS `eq_1_3_4_martingale`). -/
theorem pih_martingale_process [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {β r φ : ℝ}
    (hκ : β * (1 + r) = 1) (c : ℕ → Ω → ℝ) (hadp : StronglyAdapted ℱ c)
    (hint : ∀ t, Integrable (c t) μ)
    (heul : ∀ t, μ[fun ω => β * (1 + r) * (φ - c (t + 1) ω) | ℱ t] =ᵐ[μ]
      fun ω => φ - c t ω) :
    Martingale c ℱ μ := by
  refine LS.Overview.eq_1_3_4_martingale β (1 + r) φ hκ c hadp hint fun t => ?_
  have hfun : (fun ω => β * (1 + r) * (-2 * (c (t + 1) ω - φ))) =
      (2 : ℝ) • fun ω => β * (1 + r) * (φ - c (t + 1) ω) := by
    funext ω; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hfun]
  filter_upwards [condExp_smul (μ := μ) (2 : ℝ) (fun ω => β * (1 + r) * (φ - c (t + 1) ω)) (ℱ t),
    heul t] with ω h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  ring

/-- **Acemoglu, Exercise 16.7, MS p. 641.** With CRRA utility (here `θ = 1`, `u′(c) = 1/c`) and
`β(1 + r) = 1`, the Euler equation (16.24) `u′(c) = E u′(c′)` holds for each two-point
consumption-growth distribution `g ∈ {s, s/(2s − 1)}` (`s > 1/2`, equal probabilities), but the
expected growth `E g − 1 = (s − 1)²/(2s − 1)` depends on the risk `s`, and is `0` only when
`s = 1` (no risk). So if income (or anything correlated with it) predicts consumption risk,
consumption growth is predictable from income although (16.24) holds: excess-sensitivity tests
would reject. (The explanation is not formalised.) -/
theorem exercise_16_7 {s : ℝ} (hs : 1 / 2 < s) :
    1 = 1 / 2 * (1 / s) + 1 / 2 * (1 / (s / (2 * s - 1))) ∧
      1 / 2 * s + 1 / 2 * (s / (2 * s - 1)) - 1 = (s - 1) ^ 2 / (2 * s - 1) ∧
      (s ≠ 1 → 0 < 1 / 2 * s + 1 / 2 * (s / (2 * s - 1)) - 1) := by
  have h1 : 0 < 2 * s - 1 := by linarith
  have h0 : 0 < s := by linarith
  have e : 1 / 2 * s + 1 / 2 * (s / (2 * s - 1)) - 1 = (s - 1) ^ 2 / (2 * s - 1) := by
    field_simp; ring
  refine ⟨by field_simp; ring, e, fun hne => ?_⟩
  rw [e]
  exact div_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hne)))) h1

/-- The forecast error of `Y` given `m` is orthogonal to every bounded `m`-measurable `X`:
`E[(Y − E[Y | m]) X] = 0`. This is the moment condition behind excess-sensitivity tests (a
regression of the Euler residual on current information has zero coefficient). -/
theorem pih_forecast_error_orthogonal [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m0)
    {Y X : Ω → ℝ} (hY : Integrable Y μ) (hX : StronglyMeasurable[m] X) {C : ℝ}
    (hXC : ∀ ω, ‖X ω‖ ≤ C) :
    ∫ ω, (Y ω - μ[Y | m] ω) * X ω ∂μ = 0 := by
  have hXm : AEStronglyMeasurable[m0] X μ := (hX.mono hm).aestronglyMeasurable
  have hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ C := Eventually.of_forall hXC
  have hi1 : Integrable (fun ω => X ω * Y ω) μ := hY.bdd_mul hXm hXb
  have hi2 : Integrable (fun ω => X ω * μ[Y | m] ω) μ := integrable_condExp.bdd_mul hXm hXb
  have hpull : μ[X * Y | m] =ᵐ[μ] X * μ[Y | m] :=
    condExp_mul_of_stronglyMeasurable_left hX hi1 hY
  have h1 : ∫ ω, X ω * Y ω ∂μ = ∫ ω, X ω * μ[Y | m] ω ∂μ := by
    rw [← integral_condExp hm (f := fun ω => X ω * Y ω)]
    exact integral_congr_ae hpull
  have e : (fun ω => (Y ω - μ[Y | m] ω) * X ω) = fun ω => X ω * Y ω - X ω * μ[Y | m] ω := by
    funext ω; ring
  rw [e, integral_sub hi1 hi2, h1, sub_self]

/-- **Acemoglu, Exercise 16.8 (1), MS p. 641.** With a deterministic, time-varying interest rate
`r(t)` (`a(t+1) = (1 + r(t))(a(t) + w(t) − c(t))`), the first-order and envelope conditions give
`u′(c(t)) = β(1 + r(t))E_t u′(c(t+1))`; with quadratic utility
`c(t) = (1 − κ_t)φ + κ_t E_t c(t+1)`, `κ_t = β(1 + r(t))` known at `t`, so
`c(t+1) − (c(t) − (1 − κ_t)φ)/κ_t` is a forecast error, orthogonal to date-`t` information
(`pih_forecast_error_orthogonal`): excess-sensitivity tests apply. -/
theorem exercise_16_8_1 {β rt φ : ℝ} (hr : 0 < rt) (hβ : 0 < β) {du : ℝ → ℝ} {q c' : ι → ℝ}
    {c : ℝ} {dV : ι → ℝ} (hq : ∑ j, q j = 1)
    (hfoc : du c / (1 + rt) = β * ∑ j, q j * dV j) (henv : ∀ j, dV j = du (c' j))
    (hquad : du c = φ - c) (hquad' : ∀ j, du (c' j) = φ - c' j) :
    du c = β * (1 + rt) * ∑ j, q j * du (c' j) ∧
      ∑ j, q j * c' j = (c - (1 - β * (1 + rt)) * φ) / (β * (1 + rt)) := by
  have hr1 : (1 + rt) ≠ 0 := by linarith
  have h1 : du c = β * (1 + rt) * ∑ j, q j * du (c' j) := by
    simp only [henv] at hfoc
    field_simp at hfoc
    linarith
  refine ⟨h1, ?_⟩
  have h2 := equation_16_25 hq (by rw [← hquad]; simpa [hquad'] using h1)
  have hκ : β * (1 + rt) ≠ 0 := mul_ne_zero hβ.ne' hr1
  field_simp
  linarith

/-- **Acemoglu, Exercise 16.8 (2), MS p. 641.** With an i.i.d. interest rate `r_k` (probability
`p_k`) realized next period, savings `s` give `a′ = (1 + r′)s`. At an interior optimal `s*`
of `s ↦ u(a + w − s) + βE V((1 + r′)s, w′)` (with `V_a(a, w) = u′(c(a, w))`), the Euler
equation is `u′(c(t)) = βE_t[(1 + r(t+1))u′(c(t+1))]`. Its residual is orthogonal to date-`t`
information (`pih_forecast_error_orthogonal`), so excess-sensitivity tests apply. -/
theorem exercise_16_8_2 {κι : Type*} [Fintype κι] {β a w sstar : ℝ} {u : ℝ → ℝ}
    {V : ℝ → ι → ℝ} {p : κι → ℝ} {rk : κι → ℝ} {q : ι → ℝ} {S : Set ℝ} (hint : S ∈ 𝓝 sstar)
    (hmax : ∀ s ∈ S, u (a + w - s) + β * ∑ k, p k * ∑ j, q j * V ((1 + rk k) * s) j ≤
      u (a + w - sstar) + β * ∑ k, p k * ∑ j, q j * V ((1 + rk k) * sstar) j)
    {du : ℝ} (hu : HasDerivAt u du (a + w - sstar)) {dV : κι → ι → ℝ}
    (hV : ∀ k j, HasDerivAt (fun x => V x j) (dV k j) ((1 + rk k) * sstar))
    {du' : κι → ι → ℝ} (henv : ∀ k j, dV k j = du' k j) :
    du = β * ∑ k, p k * ((1 + rk k) * ∑ j, q j * du' k j) := by
  have hc : HasDerivAt (fun s => a + w - s) (-1) sstar := by
    simpa using (hasDerivAt_id sstar).const_sub (a + w)
  have hD : HasDerivAt
      (fun s => u (a + w - s) + β * ∑ k, p k * ∑ j, q j * V ((1 + rk k) * s) j)
      (du * -1 + β * ∑ k, p k * ∑ j, q j * (dV k j * (1 + rk k))) sstar := by
    refine (hu.comp sstar hc).add (HasDerivAt.const_mul β (HasDerivAt.fun_sum fun k _ => ?_))
    refine HasDerivAt.const_mul (p k) (HasDerivAt.fun_sum fun j _ => ?_)
    refine HasDerivAt.const_mul (q j) ?_
    exact (hV k j).comp sstar ((hasDerivAt_id sstar).const_mul (1 + rk k) |>.congr_deriv
      (by ring))
  have hloc : IsLocalMax
      (fun s => u (a + w - s) + β * ∑ k, p k * ∑ j, q j * V ((1 + rk k) * s) j) sstar :=
    Filter.mem_of_superset hint fun s hs => hmax s hs
  have h0 := hloc.hasDerivAt_eq_zero hD
  have e : ∑ k, p k * ∑ j, q j * (dV k j * (1 + rk k)) =
      ∑ k, p k * ((1 + rk k) * ∑ j, q j * du' k j) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [henv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e] at h0
  linarith

/-- **Acemoglu, Exercise 16.9, MS p. 641.** (1) With Markov income (transition `q(w, w′)`), the
first-order and envelope conditions still give (16.24),
`u′(c(a, w)) = β(1 + r)E[u′(c(a′, w′)) | w]`. (2) With quadratic utility and `β(1 + r) = 1`,
consumption is a martingale for the consumer's information `ℱ_t`; for an econometrician whose
information `m′` is coarser (`m′ ≤ ℱ_t`, e.g. past incomes), a regression of consumption growth
`c(t+1) − c(t)` on any bounded `m′`-measurable regressor has zero coefficient. -/
theorem exercise_16_9 [IsFiniteMeasure μ] {r β : ℝ} (hr : 0 < r) {du : ℝ → ℝ}
    {dV : ℝ → ι → ℝ} {qM : ι → ι → ℝ} {w : ι → ℝ} {cpol : ℝ → ι → ℝ}
    (hfoc : ∀ a i, du (cpol a i) / (1 + r) =
      β * ∑ j, qM i j * dV ((1 + r) * (a + w i - cpol a i)) j)
    (henv : ∀ a j, dV a j = du (cpol a j))
    {ℱ : Filtration ℕ m0} (c : ℕ → Ω → ℝ) (t : ℕ) (hint : Integrable (c (t + 1)) μ)
    (hmart : μ[c (t + 1) | ℱ t] =ᵐ[μ] c t) {m' : MeasurableSpace Ω} (hm' : m' ≤ ℱ t)
    {X : Ω → ℝ} (hX : StronglyMeasurable[m'] X) {C : ℝ} (hXC : ∀ ω, ‖X ω‖ ≤ C) :
    (∀ a i, du (cpol a i) =
      β * (1 + r) * ∑ j, qM i j * du (cpol ((1 + r) * (a + w i - cpol a i)) j)) ∧
    ∫ ω, (c (t + 1) ω - c t ω) * X ω ∂μ = 0 := by
  refine ⟨fun a i => ?_, ?_⟩
  · have h := hfoc a i
    simp only [henv] at h
    have hr1 : (1 + r) ≠ 0 := by linarith
    field_simp at h
    linarith
  · have h := pih_forecast_error_orthogonal (μ := μ) (ℱ.le t) hint (hX.mono hm') hXC
    rw [← h]
    refine integral_congr_ae ?_
    filter_upwards [hmart] with ω hω
    rw [hω]

/-- **Acemoglu, Exercise 16.10 (1), MS p. 641.** Consumption cannot converge to a constant level.
Let income paths `ω` take two values `w_lo < w_hi` (each history has positive probability),
assets `a(t)` depend only on income before `t`, satisfy the flow budget
`a(t+1) = (1 + r)(a(t) + w(t) − c(t))` along every income path and be bounded (as in the
compact state space of the recursive problem). Then `c(t)` does not converge to any `c̄`
uniformly over income paths: comparing two paths that agree before `t` and then have `w_lo`
respectively `w_hi` forever, the asset gap would grow without bound. -/
theorem exercise_16_10_1 {r : ℝ} (hr : 0 < r) {wlo whi : ℝ} (hw : wlo < whi)
    (a c : ℕ → (ℕ → ℝ) → ℝ)
    (hadapt : ∀ t (ω ω' : ℕ → ℝ), (∀ i < t, ω i = ω' i) → a t ω = a t ω')
    (hbud : ∀ t ω, a (t + 1) ω = (1 + r) * (a t ω + ω t - c t ω))
    {A : ℝ} (hbdd : ∀ t ω, |a t ω| ≤ A) (cbar : ℝ) :
    ¬ ∀ ε > 0, ∃ T, ∀ t ≥ T, ∀ ω : ℕ → ℝ, (∀ i, ω i = wlo ∨ ω i = whi) →
      |c t ω - cbar| < ε := by
  intro hconv
  set δ := (whi - wlo) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨T, hT⟩ := hconv ((whi - wlo) / 4) (by linarith)
  set ω₁ : ℕ → ℝ := fun _ => wlo
  set ω₂ : ℕ → ℝ := fun i => if i < T then wlo else whi
  have h₁ : ∀ i, ω₁ i = wlo ∨ ω₁ i = whi := fun _ => Or.inl rfl
  have h₂ : ∀ i, ω₂ i = wlo ∨ ω₂ i = whi := fun i => by
    simp only [ω₂]; split_ifs <;> simp
  set D : ℕ → ℝ := fun k => a (T + k) ω₂ - a (T + k) ω₁
  have hD0 : D 0 = 0 := by
    simp only [D, add_zero, sub_eq_zero]
    exact hadapt T ω₂ ω₁ fun i hi => by simp [ω₂, ω₁, hi]
  have hDk : ∀ k : ℕ, (k : ℝ) * δ ≤ D k := by
    intro k
    induction k with
    | zero => simp [hD0]
    | succ k ih =>
      have hc1 := hT (T + k) (Nat.le_add_right T k) ω₁ h₁
      have hc2 := hT (T + k) (Nat.le_add_right T k) ω₂ h₂
      have hw2 : ω₂ (T + k) = whi := by simp [ω₂]
      have e : D (k + 1) = (1 + r) * (D k + (whi - wlo) - (c (T + k) ω₂ - c (T + k) ω₁)) := by
        simp only [D, ← add_assoc, hbud, hw2]
        ring
      rw [abs_lt] at hc1 hc2
      have hk : 0 ≤ (k : ℝ) * δ := by positivity
      have hstep : D k + δ ≤ D k + (whi - wlo) - (c (T + k) ω₂ - c (T + k) ω₁) := by
        rw [hδ]; linarith
      push_cast
      nlinarith
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * A / δ)
  have h1 := hDk k
  have h2 : D k ≤ 2 * A := by
    have := hbdd (T + k) ω₂; have := hbdd (T + k) ω₁
    simp only [D]; rw [abs_le] at *; linarith
  rw [div_lt_iff₀ hδ0] at hk
  linarith

open Miao.IncompleteMarkets in
/-- **Acemoglu, Exercise 16.10 (2), MS p. 642.** With CRRA marginal utility `u′(c) = c^{−θ}`,
`β(1 + r) < 1` and the restriction `a ≥ 0` the book imposes on p. 633 (Miao's model with
borrowing limit `b = 0`, cash on hand `x = a + w`, `x′ = (1 + r)(x − c) + w′`), there is `x̄`
such that, along every path with incomes in `[w_min, w_max]`, cash on hand and hence assets
stay bounded: `x(t) ≤ max(x(0), x̄)` (from Miao's Lemma 8.3.3, Schechtman–Escudero). -/
theorem exercise_16_10_2 {M : SIModel} (S : M.Solution) (hb : M.b = 0) (hβR : M.β * M.R < 1)
    {θ : ℝ} (hθ : 0 < θ) (hcrra : ∀ c, 0 < c → M.du c = c ^ (-θ)) :
    ∃ xbar, ∀ x y : ℕ → ℝ, M.xmin ≤ x 0 → (∀ t, y t ∈ Icc M.ymin M.ymax) →
      (∀ t, x (t + 1) = M.next (S.sav (x t)) (y (t + 1))) →
      ∀ t, M.xmin ≤ x t ∧ x t ≤ max (x 0) xbar ∧ M.R * S.sav (x t) ≤ M.R * max (x 0) xbar := by
  have hddu : ∀ c, 0 < c → HasDerivAt M.du (-θ * c ^ (-θ - 1)) c := fun c hc => by
    have h := Real.hasDerivAt_rpow_const (x := c) (p := -θ) (Or.inl hc.ne')
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hc] with x hx using hcrra x hx
  have hγ : ∀ᶠ c in atTop, -c * (-θ * c ^ (-θ - 1)) / M.du c < θ + 1 := by
    filter_upwards [eventually_gt_atTop 0] with c hc
    rw [hcrra c hc, Real.rpow_sub_one hc.ne']
    have : 0 < c ^ (-θ) := Real.rpow_pos_of_pos hc _
    field_simp
    linarith
  obtain ⟨xs, -, hxs⟩ := S.lemma_8_3_3_all hβR hddu (by linarith) hγ
  refine ⟨M.R * xs + M.ymax, fun x y hx0 hy hx t => ?_⟩
  have hR := M.R_pos
  have hmain : ∀ t, M.xmin ≤ x t ∧ x t ≤ max (x 0) (M.R * xs + M.ymax) := by
    intro t
    induction t with
    | zero => exact ⟨hx0, le_max_left _ _⟩
    | succ t ih =>
      have hsav := S.sav_mem (x t) ih.1
      refine ⟨hx t ▸ M.next_ge hsav.1 (hy (t + 1)).1, ?_⟩
      rw [hx t]
      by_cases hgt : xs < x t
      · exact (hxs (x t) hgt (y (t + 1)) (hy (t + 1)).2).le.trans ih.2
      · refine le_max_of_le_right ?_
        simp only [SIModel.next, hb, mul_zero, sub_zero]
        have := (hy (t + 1)).2
        nlinarith [hsav.2]
  refine ⟨(hmain t).1, (hmain t).2, ?_⟩
  exact mul_le_mul_of_nonneg_left ((S.sav_mem (x t) (hmain t).1).2.trans (hmain t).2) hR.le

/-- **Acemoglu, Exercise 16.10 (4), MS p. 642, corrected to `β(1 + r) ≥ 1`.** If marginal utility
`m(t) = u′(c(t)) ≥ 0` is adapted, integrable and satisfies the Euler equation (16.24)
`m(t) = κE[m(t+1) | ℱ_t]` with `κ = β(1 + r) ≥ 1`, then it is a (nonnegative)
**supermartingale** (printed "subermartingale") and converges almost surely (Doob; LS
`overview_marginal_utility_converges`). -/
theorem exercise_16_10_4 [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {κ : ℝ} (hκ : 1 ≤ κ)
    (m : ℕ → Ω → ℝ) (hadp : StronglyAdapted ℱ m) (hint : ∀ t, Integrable (m t) μ)
    (hnn : ∀ t ω, 0 ≤ m t ω) (heul : ∀ t, m t =ᵐ[μ] fun ω => κ * μ[m (t + 1) | ℱ t] ω) :
    Supermartingale m ℱ μ ∧ ∀ᵐ ω ∂μ, ∃ L, Tendsto (fun t => m t ω) atTop (𝓝 L) := by
  have hsup : Supermartingale m ℱ μ := by
    refine supermartingale_nat hadp hint fun t => ?_
    filter_upwards [heul t, condExp_nonneg (m := ℱ t) (Eventually.of_forall (hnn (t + 1)))]
      with ω h1 h2
    simp only [Pi.zero_apply] at h2
    rw [h1]
    nlinarith [mul_le_mul_of_nonneg_right hκ h2]
  exact ⟨hsup, LS.Overview.overview_marginal_utility_converges m hsup hnn⟩

/-- **Acemoglu, Exercise 16.10 (4), MS p. 642, as printed: false for `β(1 + r) < 1`.** The hint
claims that for `β ≤ (1 + r)⁻¹` the Euler equation (16.24) implies
`u′(c(t)) ≥ E u′(c(t+1))`. If `0 < κ = β(1 + r) < 1` and `m(t) = u′(c(t)) > 0`, the Euler
equation `m(t) = κE[m(t+1) | ℱ_t]` instead gives `E[m(t+1) | ℱ_t] > m(t)` almost surely, so the
printed inequality fails (and `u′(c)` is not a supermartingale). -/
theorem exercise_16_10_4_printed_false [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {κ : ℝ}
    (hκ0 : 0 < κ) (hκ : κ < 1) (m : ℕ → Ω → ℝ) (hpos : ∀ t ω, 0 < m t ω) (t : ℕ)
    (heul : m t =ᵐ[μ] fun ω => κ * μ[m (t + 1) | ℱ t] ω) :
    (∀ᵐ ω ∂μ, m t ω < μ[m (t + 1) | ℱ t] ω) ∧ ¬ μ[m (t + 1) | ℱ t] ≤ᵐ[μ] m t := by
  have hlt : ∀ᵐ ω ∂μ, m t ω < μ[m (t + 1) | ℱ t] ω := by
    filter_upwards [heul] with ω h1
    have := hpos t ω
    rw [h1] at this ⊢
    have hE : 0 < μ[m (t + 1) | ℱ t] ω := by
      by_contra hne; push Not at hne; nlinarith
    nlinarith
  refine ⟨hlt, fun hle => ?_⟩
  have : ∀ᵐ ω ∂μ, False := by
    filter_upwards [hlt, hle] with ω h1 h2
    linarith
  rw [ae_iff] at this
  simp at this

/-- The almost-sure divergence of consumption, `c(t) → ∞` a.s. (Acemoglu, Exercise 16.10 (4),
corrected, for `β(1 + r) > 1`): **deferred** (Chamberlain–Wilson; beyond the chapter). -/
def pih_ConsumptionDiverges {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (c : ℕ → Ω → ℝ) :
    Prop :=
  ∀ᵐ ω ∂μ, Tendsto (fun t => c t ω) atTop atTop

/-- `pih_ConsumptionDiverges` is satisfiable: consumption `c(t) = t` on a one-point space. -/
theorem pih_consumptionDiverges_instance :
    pih_ConsumptionDiverges (Measure.dirac ()) (fun t (_ : Unit) => (t : ℝ)) :=
  Eventually.of_forall fun _ => tendsto_natCast_atTop_atTop

/-- **Acemoglu, Exercise 16.10 (3), MS p. 642, corrected to `β(1 + r) ≥ 1`.** Along any path
with flow budget `c(t) = a(t) + w(t) − a(t+1)/(1 + r)`, the borrowing limit `a(t+1) ≥ −b₁` and
income `w(t) ≤ w_N`, divergent consumption forces assets to diverge; so where consumption
diverges almost surely (`pih_ConsumptionDiverges`; proved at `β(1 + r) = 1` in
`exercise_16_10_4_eq`), no bound `ā` on assets exists. -/
theorem exercise_16_10_3 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {r b₁ wN : ℝ}
    (hr : 0 < r) {a c w : ℕ → Ω → ℝ}
    (hbud : ∀ t ω, c t ω = a t ω + w t ω - a (t + 1) ω / (1 + r))
    (hlim : ∀ t ω, -b₁ ≤ a (t + 1) ω) (hw : ∀ t ω, w t ω ≤ wN)
    (hdiv : pih_ConsumptionDiverges μ c) :
    ∀ᵐ ω ∂μ, Tendsto (fun t => a t ω) atTop atTop ∧ ¬ ∃ abar, ∀ t, a t ω < abar := by
  filter_upwards [hdiv] with ω hω
  have hr1 : (0 : ℝ) < 1 + r := by linarith
  have hlow : ∀ t, c t ω - wN - b₁ / (1 + r) ≤ a t ω := fun t => by
    have h1 := hbud t ω
    have h2 := hlim t ω
    have h3 := hw t ω
    have h4 : -b₁ / (1 + r) ≤ a (t + 1) ω / (1 + r) := div_le_div_of_nonneg_right h2 hr1.le
    rw [neg_div] at h4
    linarith
  have ha : Tendsto (fun t => a t ω) atTop atTop :=
    tendsto_atTop_mono hlow ((tendsto_atTop_add_const_right _ (-wN - b₁ / (1 + r)) hω).congr
      fun t => by ring)
  refine ⟨ha, fun ⟨abar, habar⟩ => ?_⟩
  obtain ⟨t, ht⟩ := (ha.eventually_ge_atTop abar).exists
  exact absurd (habar t) (not_lt.2 ht)

open Miao.IncompleteMarkets LS.SelfInsurance in
/-- **Acemoglu, Exercise 16.10 (3)–(4), MS p. 642, at `β(1 + r) = 1`.** In the model with the
restriction `a ≥ 0` (Miao's model; LS §17.5), i.i.d. income with the model's law that is
non-degenerate (mass near both ends of `[w_min, w_max]`), and `β(1 + r) = 1`: almost surely cash
on hand (so assets) and consumption diverge and `u′(c(t)) → 0` (LS `iid_divergence`). -/
theorem exercise_16_10_4_eq {M : SIModel} (S : M.Solution) [IsProbabilityMeasure μ]
    (hβR : M.β * M.R = 1) (Y : ℕ → Ω → ℝ) (hY : ∀ t, Measurable (Y t)) (hind : iIndepFun Y μ)
    (hlaw : ∀ t, μ.map (Y t) = M.law) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : 2 * δ < M.ymax - M.ymin)
    (hlow : 0 < M.law (Iic (M.ymin + δ))) (hhigh : 0 < M.law (Ici (M.ymax - δ))) :
    pih_ConsumptionDiverges μ (fun t ω => S.cons (iidPath S Y t ω)) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun t => iidPath S Y t ω) atTop atTop ∧
        Tendsto (fun t => S.dV (iidPath S Y t ω)) atTop (𝓝 0) := by
  have h := iid_divergence S hβR Y hY hind hlaw hδ0 hδ hlow hhigh
  exact ⟨h.mono fun _ h => h.2.1, h.mono fun _ h => ⟨h.1, h.2.2⟩⟩

end PermanentIncome

section PermanentIncomeHandToMouth

open StokeyLucasPrescott.StochasticDP
open scoped ENNReal

/-- Income in the hand-to-mouth example: `w = 4` in state `true`, `w = 1` in state `false`. -/
noncomputable def pih_htm_w (z : Bool) : ℝ := if z then 4 else 1

/-- The i.i.d. income law: each state with probability `1/2`. -/
noncomputable def pih_htm_nu : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

theorem pih_htm_nu_prob : IsProbabilityMeasure pih_htm_nu :=
  ⟨by simp [pih_htm_nu, ENNReal.inv_two_add_inv_two]⟩

/-- The permanent-income problem in cash on hand `x = a + w` with `a ≥ 0` (p. 633), `R = 1 + r = 2`,
`β = 1/8` (so `β(1 + r) = 1/4 < 1`), `u(c) = √c`, i.i.d. income `pih_htm_w`: choose savings
`s ∈ [0, x]`, consume `x − s`, next cash on hand `x′ = 2s + w′` (SLP's second formulation). -/
noncomputable def pih_htm_model : Model ℝ ℝ Bool where
  Q := Kernel.const Bool pih_htm_nu
  Γ := fun s => Icc 0 s.1
  φ := fun p => 2 * p.2.1 + pih_htm_w p.2.2
  F := fun p => √(p.1 - p.2.1)
  β := 1 / 8

/-- The hand-to-mouth plan: never save. -/
def pih_htm_plan : Plan ℝ Bool := fun _ _ => 0

theorem pih_htm_markov : IsMarkovKernel pih_htm_model.Q := by
  have := pih_htm_nu_prob
  exact (inferInstance : IsMarkovKernel (Kernel.const Bool pih_htm_nu))

theorem pih_htm_w_bounds (z : Bool) : 1 ≤ pih_htm_w z ∧ pih_htm_w z ≤ 4 := by
  unfold pih_htm_w; split_ifs <;> norm_num

/-- Cash on hand along any plan: `x(0) = w(z₀)`, `x(t+1) = 2s(t) + w(z(t+1))`. -/
theorem pih_htm_xState (z₀ : Bool) (π : Plan ℝ Bool) (t : ℕ) (h : Fin t → Bool) :
    xState pih_htm_model (pih_htm_w z₀, z₀) π t h =
      (match t, h with
        | 0, _ => 0
        | t + 1, h => 2 * π t (Fin.init h)) + pih_htm_w (lastState z₀ h) := by
  cases t with
  | zero => simp [xState, lastState]
  | succ t => simp [xState, pih_htm_model, lastState]

/-- `√c ≤ √w + (c − w)/(2√w)` (tangent line of the concave `√`). -/
theorem pih_htm_sqrt_tangent {c w : ℝ} (hc : 0 ≤ c) (hw : 0 < w) :
    √c ≤ √w + (c - w) * (1 / (2 * √w)) := by
  have hs : 0 < √w := Real.sqrt_pos.2 hw
  have h1 := Real.sq_sqrt hc
  have h2 := Real.sq_sqrt hw.le
  rw [show √w + (c - w) * (1 / (2 * √w)) = (c + w) / (2 * √w) by field_simp; nlinarith]
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (√c - √w), Real.sqrt_nonneg c]

/-- **Hand-to-mouth is optimal** in `pih_htm_model` from zero initial assets: for every feasible
plan, expected utility up to every date `n` is at most that of never saving; hence the
hand-to-mouth plan attains `V*`. (Proof: tangent lines of `u` at `c = w` and the Euler
inequality `u′(w) ≥ 1/4 ≥ β(1 + r) max u′ = 1/8`.) -/
theorem pih_handToMouth_optimal (z₀ : Bool) :
    IsFeasible pih_htm_model (pih_htm_w z₀, z₀) pih_htm_plan ∧
    (∀ π, IsFeasible pih_htm_model (pih_htm_w z₀, z₀) π → ∀ n,
      uN pih_htm_model (pih_htm_w z₀, z₀) π n ≤
        uN pih_htm_model (pih_htm_w z₀, z₀) pih_htm_plan n) ∧
    (∀ π, IsFeasible pih_htm_model (pih_htm_w z₀, z₀) π →
      planValue pih_htm_model (pih_htm_w z₀, z₀) π ≤
        planValue pih_htm_model (pih_htm_w z₀, z₀) pih_htm_plan) ∧
    vStar pih_htm_model (pih_htm_w z₀, z₀) =
      planValue pih_htm_model (pih_htm_w z₀, z₀) pih_htm_plan := by
  set M := pih_htm_model
  set s₀ : ℝ × Bool := (pih_htm_w z₀, z₀)
  have := pih_htm_markov
  have hfeas : IsFeasible M s₀ pih_htm_plan := ⟨fun _ => measurable_const, fun t h => by
    refine ⟨le_rfl, ?_⟩
    change (0 : ℝ) ≤ xState M s₀ pih_htm_plan t h
    rw [pih_htm_xState]
    have := (pih_htm_w_bounds (lastState z₀ h)).1
    cases t <;> simp [pih_htm_plan] <;> linarith⟩
  -- the derivative weight `u′(w(z_t)) ∈ [1/4, 1/2]`
  set dd : (t : ℕ) → (Fin t → Bool) → ℝ := fun _ h => 1 / (2 * √(pih_htm_w (lastState z₀ h)))
  have hdd : ∀ t h, 1 / 4 ≤ dd t h ∧ dd t h ≤ 1 / 2 := fun t h => by
    have hb := pih_htm_w_bounds (lastState z₀ h)
    have h1 : 1 ≤ √(pih_htm_w (lastState z₀ h)) := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hb.1
    have h2 : √(pih_htm_w (lastState z₀ h)) ≤ 2 := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hb.2
    simp only [dd]
    constructor
    · rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set prev : Plan ℝ Bool → (t : ℕ) → (Fin t → Bool) → ℝ := fun π t h =>
    match t, h with
    | 0, _ => 0
    | t + 1, h => π t (Fin.init h)
  have hret : ∀ π t h, ret M s₀ π t h = √(xState M s₀ π t h - π t h) := fun _ _ _ => rfl
  have hret0 : ∀ t h, ret M s₀ pih_htm_plan t h = √(pih_htm_w (lastState z₀ h)) := fun t h => by
    rw [hret, pih_htm_xState]
    cases t <;> simp [pih_htm_plan]
  have hsup : ∀ π, IsFeasible M s₀ π → ∀ t h,
      ret M s₀ π t h ≤ ret M s₀ pih_htm_plan t h + dd t h * (2 * prev π t h - π t h) :=
    fun π hπ t h => by
    rw [hret0]
    have hmem : π t h ∈ Icc 0 (xState M s₀ π t h) := hπ.2 t h
    have hx := pih_htm_xState z₀ π t h
    have hb := pih_htm_w_bounds (lastState z₀ h)
    have key := pih_htm_sqrt_tangent (sub_nonneg.2 hmem.2) (by linarith : 0 < pih_htm_w
      (lastState z₀ h))
    rw [hret]
    refine key.trans (le_of_eq ?_)
    simp only [dd]
    rw [hx]
    cases t <;> simp [prev] <;> ring
  have hint : ∀ (t : ℕ) (f : (Fin t → Bool) → ℝ), Integrable f (hist M.Q t z₀) := fun t f => by
    have := ex_8_8a M.Q t
    exact Integrable.of_finite
  have hpos : ∀ π, IsFeasible M s₀ π → ∀ t h, 0 ≤ π t h := fun π hπ t h => (hπ.2 t h).1
  -- the weighted savings terms are nonpositive
  have hneg : ∀ π, IsFeasible M s₀ π → ∀ n,
      ∑ t ∈ Finset.range (n + 1), (1 / 8 : ℝ) ^ t *
        ∫ h, dd t h * (2 * prev π t h - π t h) ∂hist M.Q t z₀ ≤
        -((1 / 8 : ℝ) ^ n / 4 * ∫ h, π n h ∂hist M.Q n z₀) := fun π hπ n => by
    have := ex_8_8a M.Q
    induction n with
    | zero =>
      simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul]
      have : ∫ h, dd 0 h * (2 * prev π 0 h - π 0 h) ∂hist M.Q 0 z₀ ≤
          ∫ h, -(1 / 4 * π 0 h) ∂hist M.Q 0 z₀ :=
        integral_mono (hint _ _) (hint _ _) fun h => by
          have := hdd 0 h; have := hpos π hπ 0 h; simp only [prev]; nlinarith
      rw [integral_neg, integral_const_mul] at this
      linarith
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hS : ∫ h, dd (n + 1) h * (2 * prev π (n + 1) h - π (n + 1) h) ∂hist M.Q (n + 1) z₀ ≤
          ∫ h, (π n (Fin.init h) - 1 / 4 * π (n + 1) h) ∂hist M.Q (n + 1) z₀ :=
        integral_mono (hint _ _) (hint _ _) fun h => by
          have := hdd (n + 1) h; have := hpos π hπ (n + 1) h; have := hpos π hπ n (Fin.init h)
          simp only [prev]; nlinarith
      rw [integral_sub (hint _ _) (hint _ _), integral_const_mul,
        integral_init M.Q n z₀ (hint _ _).aestronglyMeasurable] at hS
      have h0 : 0 ≤ ∫ h, π n h ∂hist M.Q n z₀ := integral_nonneg (hpos π hπ n)
      have hp : 0 ≤ (1 / 8 : ℝ) ^ n := by positivity
      have h1 := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ (1 / 8) ^ (n + 1))
      rw [pow_succ] at h1 ⊢
      nlinarith
  have hβ : M.β = 1 / 8 := rfl
  have hle : ∀ π, IsFeasible M s₀ π → ∀ n, uN M s₀ π n ≤ uN M s₀ pih_htm_plan n :=
    fun π hπ n => by
    have := ex_8_8a M.Q
    have h1 : uN M s₀ π n ≤ uN M s₀ pih_htm_plan n + ∑ t ∈ Finset.range (n + 1),
        (1 / 8 : ℝ) ^ t * ∫ h, dd t h * (2 * prev π t h - π t h) ∂hist M.Q t z₀ := by
      simp only [uN, hβ]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t _ => ?_
      rw [← mul_add, ← integral_add (hint _ _) (hint _ _)]
      exact mul_le_mul_of_nonneg_left (integral_mono (hint _ _) (hint _ _) (hsup π hπ t))
        (by positivity)
    have h2 := hneg π hπ n
    have h3 : 0 ≤ (1 / 8 : ℝ) ^ n / 4 * ∫ h, π n h ∂hist M.Q n z₀ :=
      mul_nonneg (by positivity) (integral_nonneg (hpos π hπ n))
    linarith
  -- values: `uN` is nondecreasing (returns are nonnegative)
  have hmono : ∀ π, Monotone fun n => (uN M s₀ π n : EReal) := fun π =>
    monotone_nat_of_le_succ fun n => by
      have := ex_8_8a M.Q (n + 1)
      refine EReal.coe_le_coe_iff.2 ?_
      simp only [uN, Finset.sum_range_succ (n := n + 1)]
      have : 0 ≤ ∫ h, ret M s₀ π (n + 1) h ∂hist M.Q (n + 1) z₀ :=
        integral_nonneg fun h => Real.sqrt_nonneg _
      have := mul_nonneg (by rw [hβ]; positivity : (0 : ℝ) ≤ M.β ^ (n + 1)) this
      linarith
  have hval : ∀ π, planValue M s₀ π = ⨆ n, (uN M s₀ π n : EReal) := fun π =>
    planValue_eq M (tendsto_atTop_iSup (hmono π))
  have hpv : ∀ π, IsFeasible M s₀ π → planValue M s₀ π ≤ planValue M s₀ pih_htm_plan :=
    fun π hπ => by
    rw [hval, hval]
    exact iSup_mono fun n => EReal.coe_le_coe_iff.2 (hle π hπ n)
  refine ⟨hfeas, hle, hpv, le_antisymm (iSup₂_le hpv) ?_⟩
  exact le_iSup₂ (f := fun π (_ : IsFeasible M s₀ π) => planValue M s₀ π) _ hfeas

/-- **Acemoglu, Exercise 16.10 (3)–(4), MS p. 642, as printed: false for `β(1 + r) < 1`.**
The printed parts claim that for `β ≤ (1 + r)⁻¹` (with non-degenerate income) assets admit no
bound `ā < ∞` and consumption converges to infinity. In `pih_htm_model` — `u = √`, `r = 1`,
`β = 1/8` (`β(1 + r) = 1/4 < 1`), the restriction `a ≥ 0` of p. 633, i.i.d. income `1` or `4`
with probability `1/2` each — the hand-to-mouth plan is optimal from zero initial assets
(`pih_handToMouth_optimal`), its assets `a(t+1) = (1 + r)s(t) = 0` stay in `[0, 1)` (the
printed `(0, ā)` read as "bounded", correction 5) and its consumption `c(t) = w(t) ≤ 4` does not
diverge. -/
theorem exercise_16_10_3_printed_false (z₀ : Bool) :
    pih_htm_model.β * 2 < 1 ∧ pih_htm_w true ≠ pih_htm_w false ∧
    pih_htm_nu {true} = 1 / 2 ∧ pih_htm_nu {false} = 1 / 2 ∧
    vStar pih_htm_model (pih_htm_w z₀, z₀) =
      planValue pih_htm_model (pih_htm_w z₀, z₀) pih_htm_plan ∧
    IsFeasible pih_htm_model (pih_htm_w z₀, z₀) pih_htm_plan ∧
    (∀ t h, 2 * pih_htm_plan t h ∈ Ico (0 : ℝ) 1) ∧
    (∀ t h, xState pih_htm_model (pih_htm_w z₀, z₀) pih_htm_plan t h - pih_htm_plan t h ≤ 4) ∧
    ¬ ∀ h : ℕ → Bool, Tendsto (fun t => xState pih_htm_model (pih_htm_w z₀, z₀) pih_htm_plan t
      (fun i => h i) - pih_htm_plan t (fun i => h i)) atTop atTop := by
  obtain ⟨hfeas, -, -, hv⟩ := pih_handToMouth_optimal z₀
  have hc : ∀ t h, xState pih_htm_model (pih_htm_w z₀, z₀) pih_htm_plan t h -
      pih_htm_plan t h ≤ 4 := fun t h => by
    rw [pih_htm_xState]
    have := (pih_htm_w_bounds (lastState z₀ h)).2
    cases t <;> simp [pih_htm_plan] <;> linarith
  refine ⟨by norm_num [pih_htm_model], by norm_num [pih_htm_w], by simp [pih_htm_nu],
    by simp [pih_htm_nu], hv, hfeas, fun t h => by simp [pih_htm_plan], hc, fun hdiv => ?_⟩
  obtain ⟨t, ht⟩ := ((hdiv fun _ => true).eventually_gt_atTop 4).exists
  exact absurd (hc t _) (not_le.2 ht)

end PermanentIncomeHandToMouth

end Acemoglu.StochasticDynamicProgramming
