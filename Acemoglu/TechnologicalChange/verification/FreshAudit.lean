import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TIOResearchDevelopment.ValueOfInnovation
import MWGMarketPower.BertrandCosts
import TIOProductDifferentiation.DixitStiglitz
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.Convex.Deriv
import TIOProductDifferentiation.CircularCity
set_option autoImplicit false

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Quality improvements as price reductions (Acemoglu, Example 12.1)

Acemoglu, *Introduction to Modern Economic Growth*, §12.1.1, Example 12.1, MS p. 446.

A household consumes `c` units of a good of quality `q > 0` at price `p` and a generic good `y`
(price `1`), with income `m`; utility depends on effective units `x = qc`. In effective units the
budget is `(p/q)x + y ≤ m`, so only the quality-adjusted price `p/q` matters:

* `example_12_1`: `(c, y)` is affordable iff `(qc, y)` is affordable in effective units, so the
  attainable utilities coincide (`example_12_1_welfare`); raising quality by the factor `1 + s`
  is the same as multiplying the price by `1/(1 + s)`.
* `example_12_1_first_order`: an `s%` rise in quality and an `s%` fall in price change the
  quality-adjusted price at the same rate `−p/q` at `s = 0` (the book's "same effect" holds
  exactly for the factors `1 + s` and `1/(1 + s)`, and to first order for `1 − s`).
-/

namespace Acemoglu.TechnologicalChange

open Set

/-- The budget set in physical units: `p c + y ≤ m` (Acemoglu, Example 12.1, p. 446). -/
def qualityBudget (p m : ℝ) : Set (ℝ × ℝ) := {cy | p * cy.1 + cy.2 ≤ m}

/-- The budget set in effective units `x = qc`: `(p/q)x + y ≤ m`. -/
def effectiveBudget (p q m : ℝ) : Set (ℝ × ℝ) := {xy | p / q * xy.1 + xy.2 ≤ m}

/-- Acemoglu, Example 12.1, MS p. 446: for `q > 0`, `(c, y)` satisfies `pc + y ≤ m` iff
`(qc, y)` satisfies `(p/q)x + y ≤ m`; and a quality `(1 + s)q` (`s > −1`) gives the same
effective budget as the price `p/(1 + s)` at quality `q`. -/
theorem example_12_1 {p q m : ℝ} (hq : 0 < q) :
    (∀ c y, (c, y) ∈ qualityBudget p m ↔ (q * c, y) ∈ effectiveBudget p q m) ∧
      ∀ s, -1 < s → effectiveBudget p ((1 + s) * q) m = effectiveBudget (p / (1 + s)) q m := by
  refine ⟨fun c y => ?_, fun s hs => ?_⟩
  · simp only [qualityBudget, effectiveBudget, mem_ofPred_eq]
    rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hq.ne']
  · ext xy
    simp only [effectiveBudget, mem_ofPred_eq]
    rw [div_div, mul_comm (1 + s) q]

/-- Acemoglu, Example 12.1, MS p. 446 (welfare): for any utility `U` of effective units and
the generic good, the utilities attainable in physical units equal those attainable in
effective units. -/
theorem example_12_1_welfare {p q m : ℝ} (hq : 0 < q) (U : ℝ → ℝ → ℝ) :
    (fun cy : ℝ × ℝ => U (q * cy.1) cy.2) '' qualityBudget p m =
      (fun xy : ℝ × ℝ => U xy.1 xy.2) '' effectiveBudget p q m := by
  ext v
  constructor
  · rintro ⟨⟨c, y⟩, hcy, rfl⟩
    exact ⟨(q * c, y), ((example_12_1 hq).1 c y).1 hcy, rfl⟩
  · rintro ⟨⟨x, y⟩, hxy, rfl⟩
    refine ⟨(x / q, y), ((example_12_1 hq).1 (x / q) y).2 ?_, ?_⟩
    · rwa [mul_div_cancel₀ _ hq.ne']
    · simp only [mul_div_cancel₀ _ hq.ne']

/-- Acemoglu, Example 12.1, MS p. 446 ("an `s%` increase in quality and an `s%` decline in the
price have the same effect"), to first order: at `s = 0` the quality-adjusted price
`p/((1 + s)q)` and `(1 − s)p/q` have the same derivative `−p/q`. -/
theorem example_12_1_first_order {p q : ℝ} (hq : 0 < q) :
    HasDerivAt (fun s => p / ((1 + s) * q)) (-(p / q)) 0 ∧
      HasDerivAt (fun s => (1 - s) * p / q) (-(p / q)) 0 := by
  refine ⟨?_, ?_⟩
  · have h1 : HasDerivAt (fun s : ℝ => (1 + s) * q) q 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const q
    have h2 := (hasDerivAt_const (0 : ℝ) p).div h1 (by simp [hq.ne'])
    convert h2 using 1
    field_simp
    ring
  · have h : HasDerivAt (fun s : ℝ => (1 - s) * p / q) (-1 * p / q) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_sub 1).mul_const p).div_const q
    convert h using 1
    ring

end Acemoglu.TechnologicalChange

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The value of innovation in partial equilibrium (Acemoglu §12.3.1–§12.3.3)

Acemoglu, *Introduction to Modern Economic Growth*, §12.3, MS pp. 452–457, with Exercises
12.1–12.4 (MS p. 470).

An industry with demand `D`, existing unit cost `ψ > 0`; an innovation costing `μ` lowers the
unit cost to `ψ/λ` (`λ > 1`; written `lam`, since `λ` is a Lean keyword). Most of the analysis
is Tirole's §10.1 (`TIO.ResearchDevelopment`) and MWG's Bertrand duopoly with different costs
(`MWG.MarketPower`, Exercise 12.C.4), which are imported and restated here.

* **Pure competition** (§12.3.1, p. 453): in every Nash equilibrium of the Bertrand game with
  a common unit cost every firm earns zero (`bertrand_common_cost_zero_profit`, from MWG's
  `exercise_12_C_1`), so `π₁ᴺ = 0` and a non-excludable innovation gives `π₁ᴵ = −μ < 0`
  (`claim_12_3_1`).
* **(12.1)** the social value `Sᴵ = ∫_{ψ/λ}^{ψ} D − μ` and its split into the consumer-surplus
  gain and the cost saving (`equation_12_1`); marginal-cost pricing maximises surplus
  (`equation_12_1_planner`, Tirole's `claim_10_1_a`).
* **(12.2)** the monopoly first-order condition and the Lerner form `pᴹ = λ⁻¹ψ/(1 − ε⁻¹)`
  (`equation_12_2`, Exercise 12.1 `exercise_12_1`); a sufficient condition for the first-order
  condition to give a global maximum (`equation_12_2_sufficient`); `ε_D ∈ (1, ∞)` alone does
  not give a monopoly price (`claim_12_3_monopoly_price_printed_false`); drastic iff
  `λ ≥ λ* = 1/(1 − ε(pᴹ)⁻¹)` (`equation_12_2_drastic_iff`).
* **Proposition 12.1** (asymmetric Bertrand duopoly, MWG): drastic case `proposition_12_1`,
  limit pricing `proposition_12_1_limit`; Exercise 12.2 (`exercise_12_2_1`, `exercise_12_2_2`,
  `exercise_12_2_3`).
* Both `π̂₁ᴵ` and `π₁ᴵ` can be positive, `Ŝ₁ᴵ` negative (`claim_12_3_3_signs`).
* **(12.5)** the equilibrium surplus (`equation_12_5`, Exercise 12.3 `exercise_12_3`);
  **Proposition 12.2** in the strictly drastic case (`proposition_12_2`), the nondrastic case
  (`proposition_12_2_nondrastic`), and the printed statement refuted
  (`proposition_12_2_printed_false`); **Exercise 12.4** (`exercise_12_4`,
  `exercise_12_4_needs_drastic`).
* The constant-elasticity instance `D(p) = p⁻²` (`ce2_*`): `pᴹ(c) = 2c` is the unique monopoly
  price, demand is positive and strictly decreasing on `(0, ∞)` with elasticity `2`.

Departures: Bertrand competition between firm 1 and "the other firms" is MWG's duopoly (the
other firms share the cost `ψ`, so one rival suffices); `π̂`, `π`, `Ŝ`, `S₁` are defined for
every `λ` and compared at the same `λ`; strict inequalities need `pᴹ < ψ` (at `pᴹ = ψ` the
monopoly and limit prices coincide).
-/

namespace Acemoglu.TechnologicalChange

open MeasureTheory Set Filter Topology

/-! ### Definitions -/

/-- The profit `(p − c)D(p)` of a firm serving the whole market at price `p` with unit cost
`c` (Acemoglu, p. 455). -/
def monoProfit (D : ℝ → ℝ) (c p : ℝ) : ℝ := (p - c) * D p

/-- `pᴹ` is a monopoly price at unit cost `c`: it maximises `(p − c)D(p)` over all prices. -/
def IsMonopolyPriceAt (D : ℝ → ℝ) (c pM : ℝ) : Prop := ∀ p, monoProfit D c p ≤ monoProfit D c pM

/-- `pᴹ` is the unique monopoly price at unit cost `c`. -/
def IsUniqueMonopolyPriceAt (D : ℝ → ℝ) (c pM : ℝ) : Prop :=
  ∀ p, p ≠ pM → monoProfit D c p < monoProfit D c pM

/-- The social value of the innovation (12.1): `Sᴵ = ∫_{λ⁻¹ψ}^{ψ} D(p) dp − μ` (Tirole's
flow gain `vˢ` minus the cost). -/
noncomputable def socialValue (D : ℝ → ℝ) (ψ lam μ : ℝ) : ℝ :=
  TIO.ResearchDevelopment.viSocialFlow D (ψ / lam) ψ - μ

/-- The unconstrained monopoly profit of the innovator, net of `μ`, (12.3):
`π̂₁ᴵ = D(pᴹ)(pᴹ − λ⁻¹ψ) − μ`. -/
noncomputable def drasticProfit (D : ℝ → ℝ) (ψ lam μ pM : ℝ) : ℝ := monoProfit D (ψ / lam) pM - μ

/-- The limit-pricing profit, net of `μ`, (12.4): `π₁ᴵ = D(ψ)(ψ − λ⁻¹ψ) − μ`. -/
noncomputable def limitProfit (D : ℝ → ℝ) (ψ lam μ : ℝ) : ℝ := monoProfit D (ψ / lam) ψ - μ

/-- The equilibrium social surplus gain when the innovator (unit cost `c`) charges `p` and
the price was `ψ` before: profit plus consumer-surplus gain `∫_p^ψ D` minus `μ` (12.5). -/
noncomputable def eqmSurplus (D : ℝ → ℝ) (ψ c p μ : ℝ) : ℝ :=
  monoProfit D c p + (∫ x in p..ψ, D x) - μ

/-- `Ŝ₁ᴵ = D(pᴹ)(pᴹ − λ⁻¹ψ) + ∫_{pᴹ}^{ψ} D − μ` (12.5). -/
noncomputable def monopolySurplus (D : ℝ → ℝ) (ψ lam μ pM : ℝ) : ℝ :=
  eqmSurplus D ψ (ψ / lam) pM μ

/-- `S₁ᴵ = D(ψ)λ⁻¹(λ − 1)ψ − μ` (12.5). -/
noncomputable def limitSurplus (D : ℝ → ℝ) (ψ lam μ : ℝ) : ℝ := eqmSurplus D ψ (ψ / lam) ψ μ

/-- The cost saving per unit: `ψ − λ⁻¹ψ = λ⁻¹(λ − 1)ψ`. -/
theorem innov_saving {ψ lam : ℝ} (hlam : lam ≠ 0) : ψ - ψ / lam = lam⁻¹ * (lam - 1) * ψ := by
  field_simp

/-- The innovation lowers the cost: `0 < ψ/λ < ψ` for `ψ > 0`, `λ > 1`. -/
theorem innov_cost_bounds {ψ lam : ℝ} (hψ : 0 < ψ) (hlam : 1 < lam) :
    0 < ψ / lam ∧ ψ / lam < ψ :=
  ⟨div_pos hψ (by linarith), div_lt_self hψ hlam⟩

/-- (12.4) in the printed form `π₁ᴵ = D(ψ)λ⁻¹(λ − 1)ψ − μ`. -/
theorem limitProfit_eq {D : ℝ → ℝ} {ψ lam μ : ℝ} (hlam : lam ≠ 0) :
    limitProfit D ψ lam μ = D ψ * (lam⁻¹ * (lam - 1) * ψ) - μ := by
  rw [limitProfit, monoProfit, innov_saving hlam]; ring

/-- Bridge to Tirole: the innovation is drastic in Tirole's sense (`IsDrastic`) iff
`pᴹ ≤ ψ` (Acemoglu, p. 455). -/
theorem isDrastic_iff {pM c ψ : ℝ} :
    TIO.ResearchDevelopment.IsDrastic (fun _ => pM) c ψ ↔ pM ≤ ψ := Iff.rfl

/-! ### §12.3.1 No innovation under pure competition (p. 453) -/

/-- In every Nash equilibrium of MWG's `ι`-firm Bertrand game with a common unit cost `c`
(at least two firms, `x(c) > 0`), every firm earns zero profit. -/
theorem bertrand_common_cost_zero_profit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ℝ → ℝ} {pbar c : ℝ} (hx : MWG.MarketPower.IsBertrandDemand x pbar) (hc : 0 < c)
    (hxc : 0 < x c) (h2 : 2 ≤ Fintype.card ι) {p : ι → ℝ}
    (hne : MWG.SimultaneousMoveGames.IsNashEquilibrium (MWG.MarketPower.bertrandGame ι x c) p)
    (j : ι) : MWG.MarketPower.bertrandProfit x c p j = 0 := by
  obtain ⟨j0, hmin, hj0⟩ := MWG.MarketPower.exercise_12_C_1 hx hc hxc h2 hne
  unfold MWG.MarketPower.bertrandProfit
  rcases (hmin j).lt_or_eq with h | h
  · rw [MWG.MarketPower.bertrandSales_of_gt h, mul_zero]
  · rw [← h, hj0, sub_self, zero_mul]

/-- Acemoglu, §12.3.1, MS p. 453: with `N ≥ 2` Bertrand competitors at unit cost `ψ`, firm 1
earns `π₁ᴺ = 0` in every equilibrium; if it pays `μ` for a non-excludable innovation that every
firm uses (unit cost `ψ/λ`), it earns `π₁ᴵ = −μ < 0` in every equilibrium. -/
theorem claim_12_3_1 {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ℝ → ℝ} {pbar ψ lam μ : ℝ}
    (hx : MWG.MarketPower.IsBertrandDemand x pbar) (hψ : 0 < ψ) (hlam : 1 < lam) (hμ : 0 < μ)
    (hxψ : 0 < x ψ) (h2 : 2 ≤ Fintype.card ι) (j : ι) :
    (∀ p, MWG.SimultaneousMoveGames.IsNashEquilibrium (MWG.MarketPower.bertrandGame ι x ψ) p →
        MWG.MarketPower.bertrandProfit x ψ p j = 0) ∧
      ∀ p, MWG.SimultaneousMoveGames.IsNashEquilibrium
          (MWG.MarketPower.bertrandGame ι x (ψ / lam)) p →
        MWG.MarketPower.bertrandProfit x (ψ / lam) p j - μ = -μ ∧
          MWG.MarketPower.bertrandProfit x (ψ / lam) p j - μ < 0 := by
  obtain ⟨hc0, hcψ⟩ := innov_cost_bounds hψ hlam
  have hxc : 0 < x (ψ / lam) := lt_of_lt_of_le hxψ (MWG.MarketPower.mb_x_anti hx hcψ.le)
  refine ⟨fun p hp => bertrand_common_cost_zero_profit hx hψ hxψ h2 hp j, fun p hp => ?_⟩
  rw [bertrand_common_cost_zero_profit hx hc0 hxc h2 hp j]
  exact ⟨by ring, by linarith⟩

/-! ### (12.1) The social value of innovation (p. 453) -/

/-- Acemoglu, equation (12.1), MS p. 453: `Sᴵ = ∫_{λ⁻¹ψ}^{ψ} D − μ
= ∫_{λ⁻¹ψ}^{ψ} [D(p) − D(ψ)] dp + D(ψ)λ⁻¹(λ − 1)ψ − μ` (consumer-surplus gain from the expansion
of output plus the cost saving on the `D(ψ)` units already produced). For `D` nonincreasing on
`[λ⁻¹ψ, ψ]` the first term is nonnegative, and the second is positive when `D(ψ) > 0`. -/
theorem equation_12_1 {D : ℝ → ℝ} {ψ lam μ : ℝ} (hψ : 0 < ψ) (hlam : 1 < lam)
    (hD : AntitoneOn D (Icc (ψ / lam) ψ)) (hDψ : 0 < D ψ) :
    socialValue D ψ lam μ =
        (∫ p in ψ / lam..ψ, (D p - D ψ)) + D ψ * (lam⁻¹ * (lam - 1) * ψ) - μ ∧
      0 ≤ ∫ p in ψ / lam..ψ, (D p - D ψ) ∧ 0 < D ψ * (lam⁻¹ * (lam - 1) * ψ) := by
  obtain ⟨hc0, hcψ⟩ := innov_cost_bounds hψ hlam
  have hint : IntervalIntegrable D volume (ψ / lam) ψ := by
    apply AntitoneOn.intervalIntegrable; rwa [uIcc_of_le hcψ.le]
  refine ⟨?_, ?_, ?_⟩
  · rw [socialValue, TIO.ResearchDevelopment.viSocialFlow,
      intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, ← innov_saving (by linarith : lam ≠ 0)]
    ring
  · exact intervalIntegral.integral_nonneg hcψ.le fun p hp =>
      sub_nonneg.2 (hD hp ⟨hcψ.le, le_rfl⟩ hp.2)
  · have : 0 < lam⁻¹ * (lam - 1) * ψ := by
      rw [← innov_saving (by linarith : lam ≠ 0)]; linarith
    positivity

/-- Acemoglu, §12.3.1, MS p. 453 ("presuming that after innovation the good will be priced at
marginal cost"), via Tirole's `claim_10_1_a`: for nonincreasing demand, the equilibrium surplus
gain at any price `p` is at most its value at the marginal-cost price `p = λ⁻¹ψ`, which is the
social value `Sᴵ`. -/
theorem equation_12_1_planner {D : ℝ → ℝ} (hD : Antitone D) (ψ lam μ p : ℝ) :
    eqmSurplus D ψ (ψ / lam) p μ ≤ eqmSurplus D ψ (ψ / lam) (ψ / lam) μ ∧
      eqmSurplus D ψ (ψ / lam) (ψ / lam) μ = socialValue D ψ lam μ := by
  have h := (TIO.ResearchDevelopment.claim_10_1_a hD ψ).1 (ψ / lam) p
  refine ⟨?_, ?_⟩
  · unfold eqmSurplus monoProfit; rw [sub_self, zero_mul, zero_add]; linarith
  · unfold eqmSurplus monoProfit socialValue TIO.ResearchDevelopment.viSocialFlow
    rw [sub_self, zero_mul, zero_add]

/-! ### (12.2) The monopoly price (pp. 452, 455; Exercise 12.1) -/

/-- The first-order condition at a monopoly price: `D′(pᴹ)(pᴹ − c) + D(pᴹ) = 0`. -/
theorem monoProfit_foc {D : ℝ → ℝ} {c pM D' : ℝ} (hm : IsMonopolyPriceAt D c pM)
    (hD : HasDerivAt D D' pM) : D' * (pM - c) + D pM = 0 := by
  have hmax : IsLocalMax (fun p => (p - c) * D p) pM :=
    Filter.Eventually.of_forall fun p => hm p
  have hd : HasDerivAt (fun p => (p - c) * D p) (1 * D pM + (pM - c) * D') pM :=
    ((hasDerivAt_id pM).sub_const c).mul hD
  have := hmax.hasDerivAt_eq_zero hd
  linarith

/-- Acemoglu, equation (12.2), MS p. 455: at a monopoly price `pᴹ > 0` for unit cost `c > 0`,
with `D` differentiable at `pᴹ`, `D′(pᴹ) < 0` and `D(pᴹ) > 0`, the first-order condition
`D′(p)(p − c) + D(p) = 0` holds, `pᴹ > c`, the elasticity `ε = −pᴹD′(pᴹ)/D(pᴹ)` exceeds `1`, and
`pᴹ = c/(1 − ε⁻¹)` (the elasticity is evaluated at `pᴹ`). -/
theorem equation_12_2 {D : ℝ → ℝ} {c pM D' : ℝ} (hc : 0 < c) (hm : IsMonopolyPriceAt D c pM)
    (hD : HasDerivAt D D' pM) (hD' : D' < 0) (hpos : 0 < D pM) :
    D' * (pM - c) + D pM = 0 ∧ c < pM ∧ 1 < -(pM * D') / D pM ∧
      pM = c / (1 - (-(pM * D') / D pM)⁻¹) := by
  have hfoc := monoProfit_foc hm hD
  have hgt : c < pM := by
    by_contra h
    push Not at h
    nlinarith
  have hε : -(pM * D') / D pM = pM / (pM - c) := by
    rw [div_eq_div_iff hpos.ne' (by linarith)]
    linear_combination (-pM) * hfoc
  refine ⟨hfoc, hgt, ?_, ?_⟩
  · rw [hε, lt_div_iff₀ (by linarith)]; linarith
  · rw [hε, inv_div, one_sub_div (by linarith), sub_sub_cancel, div_div_cancel₀ hc.ne']

/-- Acemoglu, Exercise 12.1, MS p. 470: derive (12.2), here with `c = λ⁻¹ψ`:
`pᴹ = λ⁻¹ψ/(1 − ε_D(pᴹ)⁻¹)`. -/
theorem exercise_12_1 {D : ℝ → ℝ} {ψ lam pM D' : ℝ} (hψ : 0 < ψ) (hlam : 1 < lam)
    (hm : IsMonopolyPriceAt D (ψ / lam) pM) (hD : HasDerivAt D D' pM) (hD' : D' < 0)
    (hpos : 0 < D pM) : pM = lam⁻¹ * ψ / (1 - (-(pM * D') / D pM)⁻¹) := by
  rw [inv_mul_eq_div]
  exact (equation_12_2 (innov_cost_bounds hψ hlam).1 hm hD hD' hpos).2.2.2

/-- Acemoglu, MS p. 455 (the drastic threshold): with `pᴹ = λ⁻¹ψ/(1 − ε⁻¹)` and `ε > 1`, the
innovation is drastic (`pᴹ ≤ ψ`) iff `λ ≥ λ* = 1/(1 − ε⁻¹)`; here `ε` is the elasticity at
`pᴹ`, so `λ*` depends on the price at which it is evaluated. -/
theorem equation_12_2_drastic_iff {ψ lam ε pM : ℝ} (hψ : 0 < ψ) (hlam : 0 < lam) (hε : 1 < ε)
    (hpM : pM = lam⁻¹ * ψ / (1 - ε⁻¹)) : pM ≤ ψ ↔ 1 / (1 - ε⁻¹) ≤ lam := by
  have hk : 0 < 1 - ε⁻¹ := by
    have : ε⁻¹ < 1 := inv_lt_one_of_one_lt₀ hε
    linarith
  rw [hpM, div_le_iff₀ hk, div_le_iff₀ hk, inv_mul_eq_div, div_le_iff₀ hlam]
  constructor <;> intro h <;> nlinarith

/-- Acemoglu, MS p. 452/455, a sufficient condition for the first-order condition to give the
monopoly price: if demand is nonnegative, `c < pᴹ`, the profit `f(p) = (p − c)D(p)` is
continuous on `[c, ∞)` and differentiable on `(c, ∞)`, with `f′ ≥ 0` on `(c, pᴹ)` and `f′ ≤ 0`
on `(pᴹ, ∞)` (single crossing of marginal revenue and marginal cost), then `pᴹ` is a monopoly
price over all prices. -/
theorem equation_12_2_sufficient {D : ℝ → ℝ} {c pM : ℝ} (hnn : ∀ p, 0 ≤ D p) (hcp : c < pM)
    (hcont : ContinuousOn (monoProfit D c) (Ici c))
    (hdiff : DifferentiableOn ℝ (monoProfit D c) (Ioi c))
    (hup : ∀ p ∈ Ioo c pM, 0 ≤ deriv (monoProfit D c) p)
    (hdown : ∀ p ∈ Ioi pM, deriv (monoProfit D c) p ≤ 0) : IsMonopolyPriceAt D c pM := by
  have hmono : MonotoneOn (monoProfit D c) (Icc c pM) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc c pM) (hcont.mono Icc_subset_Ici_self)
    · exact hdiff.mono (by rw [interior_Icc]; exact Ioo_subset_Ioi_self)
    · intro p hp; rw [interior_Icc] at hp; exact hup p hp
  have hanti : AntitoneOn (monoProfit D c) (Ici pM) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici pM)
      (hcont.mono (Ici_subset_Ici.2 hcp.le))
    · exact hdiff.mono (by rw [interior_Ici]; exact Ioi_subset_Ioi hcp.le)
    · intro p hp; rw [interior_Ici] at hp; exact hdown p hp
  intro p
  rcases le_or_gt p c with h1 | h1
  · have h0 : monoProfit D c p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (hnn p)
    have hc0 : monoProfit D c c = 0 := by simp [monoProfit]
    have := hmono ⟨le_rfl, hcp.le⟩ ⟨hcp.le, le_rfl⟩ hcp.le
    linarith
  rcases le_total p pM with h2 | h2
  · exact hmono ⟨h1.le, h2⟩ ⟨hcp.le, le_rfl⟩ h2
  · exact hanti (le_refl pM) h2 h2

/-- Acemoglu, MS p. 452, false as printed: "`ε_D(p) ∈ (1, ∞)` ensures a well-defined
profit-maximising price". The demand `D(p) = (p + 1)/p²` is positive, strictly decreasing and
differentiable on `(0, ∞)` with elasticity `(p + 2)/(p + 1) ∈ (1, ∞)`, yet at unit cost `c = 1`
(e.g. `ψ = λ = 2`) the profit `(p − 1)D(p) = 1 − p⁻²` has no maximiser. -/
theorem claim_12_3_monopoly_price_printed_false :
    (∀ p : ℝ, 0 < p →
        HasDerivAt (fun q : ℝ => (q + 1) / q ^ 2) (-(p + 2) / p ^ 3) p ∧
          0 < (p + 1) / p ^ 2 ∧
          -(p * (-(p + 2) / p ^ 3)) / ((p + 1) / p ^ 2) = (p + 2) / (p + 1) ∧
          1 < (p + 2) / (p + 1)) ∧
      StrictAntiOn (fun q : ℝ => (q + 1) / q ^ 2) (Ioi 0) ∧
      ¬ ∃ pM, IsMonopolyPriceAt (fun q : ℝ => (q + 1) / q ^ 2) (2 / 2) pM := by
  refine ⟨fun p hp => ⟨?_, by positivity, ?_, ?_⟩, ?_, ?_⟩
  · have h1 : HasDerivAt (fun q : ℝ => q + 1) 1 p := (hasDerivAt_id p).add_const 1
    have h2 : HasDerivAt (fun q : ℝ => q ^ 2) (2 * p) p := by
      simpa using hasDerivAt_pow 2 p
    convert h1.div h2 (by positivity) using 1
    field_simp; ring
  · field_simp
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · intro a ha b hb hab
    simp only [mem_Ioi] at ha hb
    simp only
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos ha hb, mul_pos (mul_pos ha hb) (sub_pos.2 hab)]
  · rintro ⟨pM, hm⟩
    have h := hm (|pM| + 2)
    unfold monoProfit at h
    have hq : 0 < |pM| + 2 := by positivity
    have e1 : (|pM| + 2 - 2 / 2) * ((|pM| + 2 + 1) / (|pM| + 2) ^ 2) =
        1 - 1 / (|pM| + 2) ^ 2 := by field_simp; ring
    rw [e1] at h
    rcases eq_or_ne pM 0 with h0 | h0
    · subst h0
      norm_num at h
    · have e2 : (pM - 2 / 2) * ((pM + 1) / pM ^ 2) = 1 - 1 / pM ^ 2 := by
        field_simp; ring
      rw [e2] at h
      have hsq : pM ^ 2 < (|pM| + 2) ^ 2 := by
        rw [← sq_abs pM]; nlinarith [abs_nonneg pM]
      have : 1 / (|pM| + 2) ^ 2 < 1 / pM ^ 2 :=
        one_div_lt_one_div_of_lt (by positivity) hsq
      linarith

/-! ### The constant-elasticity instance `D(p) = p⁻²` -/

/-- The constant-elasticity demand `D(p) = p⁻²` (elasticity `2`). -/
noncomputable def ce2 (p : ℝ) : ℝ := p ^ (-2 : ℤ)

theorem ce2_eq {p : ℝ} : ce2 p = 1 / p ^ 2 := by
  rw [ce2, zpow_neg, zpow_two, one_div, sq]

/-- For `D(p) = p⁻²` and unit cost `c > 0`, `pᴹ = 2c` is the unique monopoly price, with profit
`1/(4c)`. -/
theorem ce2_unique {c : ℝ} (hc : 0 < c) :
    IsUniqueMonopolyPriceAt ce2 c (2 * c) ∧ IsMonopolyPriceAt ce2 c (2 * c) ∧
      monoProfit ce2 c (2 * c) = 1 / (4 * c) := by
  have hval : monoProfit ce2 c (2 * c) = 1 / (4 * c) := by
    rw [monoProfit, ce2_eq]; field_simp; ring
  have hu : IsUniqueMonopolyPriceAt ce2 c (2 * c) := by
    intro p hp
    rw [hval, monoProfit, ce2_eq]
    rcases lt_trichotomy p 0 with h | h | h
    · have : (p - c) * (1 / p ^ 2) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (by have : p ≠ 0 := h.ne; positivity)
      have : 0 < 1 / (4 * c) := by positivity
      linarith
    · subst h; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
        mul_zero]; positivity
    · have hne : p - 2 * c ≠ 0 := sub_ne_zero.2 hp
      have hsq : 0 < (p - 2 * c) ^ 2 := by positivity
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  refine ⟨hu, fun p => ?_, hval⟩
  rcases eq_or_ne p (2 * c) with h | h
  · rw [h]
  · exact (hu p h).le

/-- `D(p) = p⁻²` is positive and strictly decreasing on `(0, ∞)`, with derivative `−2p⁻³` and
elasticity `2`. -/
theorem ce2_demand :
    (∀ p : ℝ, 0 < p → 0 < ce2 p ∧ HasDerivAt ce2 (-2 / p ^ 3) p ∧
      -(p * (-2 / p ^ 3)) / ce2 p = 2) ∧ StrictAntiOn ce2 (Ioi 0) := by
  refine ⟨fun p hp => ⟨by rw [ce2_eq]; positivity, ?_, ?_⟩, ?_⟩
  · have h := hasDerivAt_zpow (-2) p (Or.inl hp.ne')
    unfold ce2
    convert h using 1
    rw [show ((-2 : ℤ) - 1) = -3 by norm_num, zpow_neg]
    push_cast
    field_simp
  · rw [ce2_eq]; field_simp
  · intro a ha b hb hab
    simp only [mem_Ioi] at ha hb
    rw [ce2_eq, ce2_eq]
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)

/-- `∫_a^b p⁻² dp = 1/a − 1/b` for `0 < a`, `0 < b`. -/
theorem ce2_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ p in a..b, ce2 p = 1 / a - 1 / b := by
  unfold ce2
  rw [integral_zpow (Or.inr ⟨by norm_num, ?_⟩)]
  · norm_num [zpow_neg]; ring
  · intro h
    rcases le_total a b with hab | hab
    · rw [uIcc_of_le hab] at h; linarith [h.1]
    · rw [uIcc_of_ge hab] at h; linarith [h.1]

/-! ### Proposition 12.1 and Exercise 12.2: asymmetric-cost Bertrand (pp. 455–456) -/

/-- Acemoglu, Proposition 12.1, MS pp. 455–456, the drastic case, in MWG's Bertrand duopoly
(ties split equally) between the innovator (unit cost `λ⁻¹ψ`) and a rival at cost `ψ`: if the
monopoly price satisfies `pᴹ ≤ ψ`, then for every rival price `p₂ > pᴹ` the profile `(pᴹ, p₂)`
is a Nash equilibrium in which the innovator serves the whole market and earns
`π̂₁ᴵ = D(pᴹ)(pᴹ − λ⁻¹ψ) − μ` (12.3), and the rival earns zero. -/
theorem proposition_12_1 {x : ℝ → ℝ} {pbar ψ lam μ pM : ℝ}
    (hx : MWG.MarketPower.IsBertrandDemand x pbar) (hψ : 0 < ψ) (hlam : 1 < lam)
    (hxψ : 0 < x ψ) (hm : IsMonopolyPriceAt x (ψ / lam) pM) (hdr : pM ≤ ψ) (p₂ : ℝ)
    (hp₂ : pM < p₂) :
    MWG.SimultaneousMoveGames.IsNashEquilibrium
        (MWG.MarketPower.bcGame ℝ (MWG.MarketPower.mbProfit x (ψ / lam))
          (MWG.MarketPower.mbProfit x ψ)) ![pM, p₂] ∧
      MWG.MarketPower.mbProfit x (ψ / lam) pM p₂ - μ = drasticProfit x ψ lam μ pM ∧
      MWG.MarketPower.mbProfit x ψ p₂ pM = 0 := by
  obtain ⟨hc0, hcψ⟩ := innov_cost_bounds hψ hlam
  have hcp : ψ / lam < pM := by
    by_contra h
    push Not at h
    have h1 := hm ψ
    unfold monoProfit at h1
    have : 0 < (ψ - ψ / lam) * x ψ := mul_pos (by linarith) hxψ
    have : (pM - ψ / lam) * x pM ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (hx.nonneg _)
    linarith
  refine ⟨?_, ?_, MWG.MarketPower.mbProfit_of_gt x hp₂⟩
  · rw [MWG.MarketPower.exercise_12_C_4a hx hc0 hcψ hxψ]
    exact ⟨hp₂, hdr, by linarith, fun p _ => hm p⟩
  · rw [MWG.MarketPower.mbProfit_of_lt x hp₂, drasticProfit, monoProfit]

/-- Acemoglu, Exercise 12.2(1), MS p. 470: if `pᴹ ≤ ψ` (in particular `pᴹ = ψ`) is the unique
monopoly price and the profit `(p − λ⁻¹ψ)x(p)` is strictly increasing on `[λ⁻¹ψ, pᴹ]`, the Nash
equilibria of the duopoly (ties split equally) are exactly `(pᴹ, p₂)` with `p₂ > pᴹ`: in every
equilibrium the innovator sells `q₁ = x(pᴹ)` and the rival sells nothing (firm 2's sales are
zero because it charges more than firm 1). -/
theorem exercise_12_2_1 {x : ℝ → ℝ} {pbar ψ lam pM : ℝ}
    (hx : MWG.MarketPower.IsBertrandDemand x pbar) (hψ : 0 < ψ) (hlam : 1 < lam)
    (hxψ : 0 < x ψ) (hu : IsUniqueMonopolyPriceAt x (ψ / lam) pM) (hdr : pM ≤ ψ)
    (hmono : StrictMonoOn (monoProfit x (ψ / lam)) (Icc (ψ / lam) pM)) (p₁ p₂ : ℝ) :
    MWG.SimultaneousMoveGames.IsNashEquilibrium
        (MWG.MarketPower.bcGame ℝ (MWG.MarketPower.mbProfit x (ψ / lam))
          (MWG.MarketPower.mbProfit x ψ)) ![p₁, p₂] ↔ p₁ = pM ∧ pM < p₂ := by
  obtain ⟨hc0, hcψ⟩ := innov_cost_bounds hψ hlam
  have hm : IsMonopolyPriceAt x (ψ / lam) pM := fun p => by
    rcases eq_or_ne p pM with h | h
    · rw [h]
    · exact (hu p h).le
  have hcp : ψ / lam < pM := by
    by_contra h
    push Not at h
    have h1 := hm ψ
    unfold monoProfit at h1
    have : 0 < (ψ - ψ / lam) * x ψ := mul_pos (by linarith) hxψ
    have : (pM - ψ / lam) * x pM ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (hx.nonneg _)
    linarith
  rw [MWG.MarketPower.exercise_12_C_4a hx hc0 hcψ hxψ]
  constructor
  · rintro ⟨hlt, hle2, hc1, hmax⟩
    have hp1c : ψ / lam ≤ p₁ := by
      by_contra h
      push Not at h
      have h0 := hmax (ψ / lam) hc1
      have hxp : 0 < x p₁ := lt_of_lt_of_le hxψ (MWG.MarketPower.mb_x_anti hx hle2)
      have : (p₁ - ψ / lam) * x p₁ < 0 := mul_neg_of_neg_of_pos (by linarith) hxp
      simp only [sub_self, zero_mul] at h0
      linarith
    have hp2 : pM < p₂ := by
      by_contra h
      push Not at h
      set q := (p₁ + p₂) / 2 with hq
      have := hmono ⟨hp1c, by linarith⟩ ⟨by rw [hq]; linarith, by rw [hq]; linarith⟩
        (show p₁ < q by rw [hq]; linarith)
      have := hmax q (by rw [hq]; linarith)
      unfold monoProfit at *
      linarith
    refine ⟨?_, hp2⟩
    by_contra hne
    have := hu p₁ hne
    have := hmax pM hp2
    unfold monoProfit at *
    linarith
  · rintro ⟨rfl, hp2⟩
    exact ⟨hp2, hdr, by linarith, fun p _ => hm p⟩

/-- Acemoglu, Proposition 12.1, MS pp. 455–456, the limit-pricing case (`pᴹ > ψ`, the
innovator's profit strictly increasing on `[λ⁻¹ψ, pᴹ]`):
(i) with ties split equally there is no pure-strategy Nash equilibrium (MWG's
`exercise_12_C_4a_none`: the innovator wants to price just below `ψ`);
(ii) with ties resolved for the low-cost firm (MWG's `exercise_12_C_4a_tieRule`) `(ψ, ψ)` is an
equilibrium, every equilibrium has `p₁ = p₂ ∈ [λ⁻¹ψ, ψ]`, rival prices `≤ ψ` are weakly
dominated, and at `(ψ, ψ)` the innovator earns `π₁ᴵ = D(ψ)λ⁻¹(λ − 1)ψ − μ` (12.4);
(iii) `π₁ᴵ < π̂₁ᴵ`. -/
theorem proposition_12_1_limit {x : ℝ → ℝ} {pbar ψ lam μ pM : ℝ}
    (hx : MWG.MarketPower.IsBertrandDemand x pbar) (hψ : 0 < ψ) (hlam : 1 < lam)
    (hxψ : 0 < x ψ) (hnd : ψ < pM)
    (hmono : StrictMonoOn (monoProfit x (ψ / lam)) (Icc (ψ / lam) pM)) :
    (∀ p₁ p₂, ¬ MWG.SimultaneousMoveGames.IsNashEquilibrium
        (MWG.MarketPower.bcGame ℝ (MWG.MarketPower.mbProfit x (ψ / lam))
          (MWG.MarketPower.mbProfit x ψ)) ![p₁, p₂]) ∧
      (∀ p₁ p₂, MWG.SimultaneousMoveGames.IsNashEquilibrium
          (MWG.MarketPower.bcGame ℝ (MWG.MarketPower.bcTieProfit₁ x (ψ / lam))
            (MWG.MarketPower.bcTieProfit₂ x ψ)) ![p₁, p₂] ↔
        p₁ = p₂ ∧ ψ / lam ≤ p₁ ∧ p₁ ≤ ψ) ∧
      MWG.SimultaneousMoveGames.IsNashEquilibrium
          (MWG.MarketPower.bcGame ℝ (MWG.MarketPower.bcTieProfit₁ x (ψ / lam))
            (MWG.MarketPower.bcTieProfit₂ x ψ)) ![ψ, ψ] ∧
      (∀ p₂, p₂ ≤ ψ → MWG.SimultaneousMoveGames.WeaklyDominated
          (MWG.MarketPower.bcGame ℝ (MWG.MarketPower.bcTieProfit₁ x (ψ / lam))
            (MWG.MarketPower.bcTieProfit₂ x ψ)) 1 p₂) ∧
      MWG.MarketPower.bcTieProfit₁ x (ψ / lam) ψ ψ - μ = x ψ * (lam⁻¹ * (lam - 1) * ψ) - μ ∧
      limitProfit x ψ lam μ < drasticProfit x ψ lam μ pM := by
  obtain ⟨hc0, hcψ⟩ := innov_cost_bounds hψ hlam
  obtain ⟨t1, t2, t3⟩ :=
    MWG.MarketPower.exercise_12_C_4a_tieRule hx hc0 hcψ hxψ hnd hmono
  refine ⟨fun p₁ p₂ => MWG.MarketPower.exercise_12_C_4a_none hx hc0 hcψ hxψ hnd hmono p₁ p₂,
    t1, t2, t3, ?_, ?_⟩
  · unfold MWG.MarketPower.bcTieProfit₁
    simp only [le_refl, ↓reduceIte]
    rw [← innov_saving (by linarith : lam ≠ 0)]; ring
  · unfold limitProfit drasticProfit
    have := hmono ⟨hcψ.le, hnd.le⟩ ⟨by linarith, le_rfl⟩ hnd
    linarith

/-- Acemoglu, Exercise 12.2(2), MS p. 470: when `pᴹ > ψ`, against a rival at `ψ` (ties to the
low-cost firm) every price `p₁ ≠ ψ` earns strictly less than `p₁ = ψ`; with ties split
equally `(ψ, ψ)`, where the rival sells `x(ψ)/2 > 0`, is not an equilibrium. -/
theorem exercise_12_2_2 {x : ℝ → ℝ} {pbar ψ lam pM : ℝ}
    (hx : MWG.MarketPower.IsBertrandDemand x pbar) (hψ : 0 < ψ) (hlam : 1 < lam)
    (hxψ : 0 < x ψ) (hnd : ψ < pM)
    (hmono : StrictMonoOn (monoProfit x (ψ / lam)) (Icc (ψ / lam) pM)) :
    (∀ p₁, p₁ ≠ ψ → MWG.MarketPower.bcTieProfit₁ x (ψ / lam) p₁ ψ <
        MWG.MarketPower.bcTieProfit₁ x (ψ / lam) ψ ψ) ∧
      0 < x ψ / 2 ∧
      ¬ MWG.SimultaneousMoveGames.IsNashEquilibrium
        (MWG.MarketPower.bcGame ℝ (MWG.MarketPower.mbProfit x (ψ / lam))
          (MWG.MarketPower.mbProfit x ψ)) ![ψ, ψ] := by
  obtain ⟨hc0, hcψ⟩ := innov_cost_bounds hψ hlam
  have hψval : MWG.MarketPower.bcTieProfit₁ x (ψ / lam) ψ ψ = (ψ - ψ / lam) * x ψ := by
    unfold MWG.MarketPower.bcTieProfit₁; simp only [le_refl, ↓reduceIte]
  have hpos : 0 < (ψ - ψ / lam) * x ψ := mul_pos (by linarith) hxψ
  refine ⟨fun p₁ hp => ?_, by positivity,
    MWG.MarketPower.exercise_12_C_4a_none hx hc0 hcψ hxψ hnd hmono ψ ψ⟩
  rw [hψval]
  unfold MWG.MarketPower.bcTieProfit₁
  rcases lt_or_gt_of_ne hp with h | h
  · simp only [h.le, ↓reduceIte]
    rcases le_or_gt (ψ / lam) p₁ with h1 | h1
    · exact hmono ⟨h1, by linarith⟩ ⟨hcψ.le, hnd.le⟩ h
    · have : (p₁ - ψ / lam) * x p₁ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (hx.nonneg _)
      linarith
  · simp only [not_le.2 h, ↓reduceIte, mul_zero]; exact hpos

/-- Acemoglu, Exercise 12.2(3), MS p. 470: `π̂₁ᴵ > π₁ᴵ` whenever the unique monopoly price
differs from `ψ` (in particular in the limit-pricing case `pᴹ > ψ`). -/
theorem exercise_12_2_3 {D : ℝ → ℝ} {ψ lam μ pM : ℝ}
    (hu : IsUniqueMonopolyPriceAt D (ψ / lam) pM) (hne : ψ ≠ pM) :
    limitProfit D ψ lam μ < drasticProfit D ψ lam μ pM := by
  unfold limitProfit drasticProfit; linarith [hu ψ hne]

/-- Acemoglu, §12.3.3, MS pp. 456–457: both `π̂₁ᴵ` and `π₁ᴵ` can be strictly positive (ex post
monopoly makes innovation possible), and `Ŝ₁ᴵ` can be negative. With `D(p) = p⁻²`, `ψ = 1`:
`λ = 2` (`pᴹ = 1`, drastic) and `μ = 1/20` give `π̂₁ᴵ = 9/20`; `λ = 10/9` (limit pricing) and
`μ = 1/20` give `π₁ᴵ = 1/20`; `λ = 2` and `μ = 1` give `Ŝ₁ᴵ = −1/2`. -/
theorem claim_12_3_3_signs :
    0 < drasticProfit ce2 1 2 (1 / 20) 1 ∧ 0 < limitProfit ce2 1 (10 / 9) (1 / 20) ∧
      monopolySurplus ce2 1 2 1 1 < 0 := by
  unfold drasticProfit limitProfit monopolySurplus eqmSurplus monoProfit
  rw [intervalIntegral.integral_same, ce2_eq]
  norm_num

/-! ### (12.5) and Proposition 12.2 (pp. 456–457; Exercises 12.3–12.4) -/

/-- Acemoglu, equation (12.5), MS p. 456, derived (Exercise 12.3): with consumer surplus
`CS(p) = ∫_p^{P̄} D` (any reference price `P̄`, `D` integrable), the change in total surplus
(consumer surplus plus profits, minus `μ`) when the price moves from the competitive `ψ` (zero
profit) to `p` charged by the innovator at cost `λ⁻¹ψ` is `D(p)(p − λ⁻¹ψ) + ∫_p^ψ D − μ`; at
`p = pᴹ` this is `Ŝ₁ᴵ`, at `p = ψ` it is `S₁ᴵ = D(ψ)λ⁻¹(λ − 1)ψ − μ`, and at marginal cost it is
`Sᴵ`. -/
theorem equation_12_5 {D : ℝ → ℝ} {ψ lam μ pM Pbar : ℝ} (hlam : lam ≠ 0)
    (hint : ∀ a b, IntervalIntegrable D volume a b) :
    (∀ p, ((∫ x in p..Pbar, D x) + monoProfit D (ψ / lam) p) - (∫ x in ψ..Pbar, D x) - μ =
        eqmSurplus D ψ (ψ / lam) p μ) ∧
      monopolySurplus D ψ lam μ pM = D pM * (pM - lam⁻¹ * ψ) + (∫ x in pM..ψ, D x) - μ ∧
      limitSurplus D ψ lam μ = D ψ * (lam⁻¹ * (lam - 1) * ψ) - μ ∧
      eqmSurplus D ψ (ψ / lam) (ψ / lam) μ = socialValue D ψ lam μ := by
  refine ⟨fun p => ?_, ?_, ?_, ?_⟩
  · unfold eqmSurplus
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint p ψ) (hint ψ Pbar)]
    ring
  · unfold monopolySurplus eqmSurplus monoProfit; rw [inv_mul_eq_div]; ring
  · unfold limitSurplus eqmSurplus monoProfit
    rw [intervalIntegral.integral_same, innov_saving hlam]; ring
  · unfold eqmSurplus monoProfit socialValue TIO.ResearchDevelopment.viSocialFlow
    rw [sub_self, zero_mul, zero_add]

/-- Acemoglu, Proposition 12.2, MS p. 457, in the strictly drastic case `pᴹ < ψ`, demand
positive and strictly decreasing on `[λ⁻¹ψ, ψ]`, `pᴹ` the unique monopoly price:
`π₁ᴵ < π̂₁ᴵ < Sᴵ` and `S₁ᴵ < Ŝ₁ᴵ < Sᴵ` (appropriability; `π̂ < Sᴵ` is Tirole's
`vi_drastic_comp_lt_social`). -/
theorem proposition_12_2 {D : ℝ → ℝ} {ψ lam μ pM : ℝ} (hψ : 0 < ψ) (hlam : 1 < lam)
    (hnn : ∀ p, 0 ≤ D p) (hD : StrictAntiOn D (Icc (ψ / lam) ψ))
    (hpos : ∀ p ∈ Icc (ψ / lam) ψ, 0 < D p)
    (hu : IsUniqueMonopolyPriceAt D (ψ / lam) pM) (hdr : pM < ψ) :
    limitProfit D ψ lam μ < drasticProfit D ψ lam μ pM ∧
      drasticProfit D ψ lam μ pM < socialValue D ψ lam μ ∧
      limitSurplus D ψ lam μ < monopolySurplus D ψ lam μ pM ∧
      monopolySurplus D ψ lam μ pM < socialValue D ψ lam μ := by
  obtain ⟨hc0, hcψ⟩ := innov_cost_bounds hψ hlam
  have hcp : ψ / lam < pM := by
    by_contra h
    push Not at h
    have h1 := hu ψ hdr.ne'
    unfold monoProfit at h1
    have : 0 < (ψ - ψ / lam) * D ψ := mul_pos (by linarith) (hpos ψ ⟨hcψ.le, le_rfl⟩)
    have : (pM - ψ / lam) * D pM ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (hnn pM)
    linarith
  have hanti := hD.antitoneOn
  have hint : ∀ u v, ψ / lam ≤ u → u ≤ v → v ≤ ψ → IntervalIntegrable D volume u v :=
    fun u v hu' huv hv => by
      apply AntitoneOn.intervalIntegrable
      rw [uIcc_of_le huv]
      exact hanti.mono (Icc_subset_Icc hu' hv)
  have hrect := TIO.ResearchDevelopment.vi_rect_lt_integral hcp
    (hD.mono (Icc_subset_Icc le_rfl hdr.le))
  have hrest : 0 < ∫ x in pM..ψ, D x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hint pM ψ hcp.le hdr.le le_rfl)
      (fun x hx => hpos x ⟨by linarith [hx.1], hx.2.le⟩) hdr
  have hsplit : (∫ x in ψ / lam..ψ, D x) = (∫ x in ψ / lam..pM, D x) + ∫ x in pM..ψ, D x :=
    (intervalIntegral.integral_add_adjacent_intervals (hint _ _ le_rfl hcp.le hdr.le)
      (hint _ _ hcp.le hdr.le le_rfl)).symm
  have hlim := hu ψ hdr.ne'
  unfold limitProfit drasticProfit limitSurplus monopolySurplus eqmSurplus socialValue
    TIO.ResearchDevelopment.viSocialFlow
  unfold monoProfit at *
  rw [intervalIntegral.integral_same]
  refine ⟨by linarith, ?_, by linarith, ?_⟩ <;>
  · rw [hsplit]; linarith

/-- Acemoglu, Proposition 12.2, MS p. 457, the nondrastic case `pᴹ > ψ` (demand strictly
decreasing on `[λ⁻¹ψ, pᴹ]`, unique monopoly price): `π₁ᴵ < π̂₁ᴵ`, `S₁ᴵ < Sᴵ` and
`Ŝ₁ᴵ < Sᴵ` still hold, but the order of the equilibrium surpluses reverses: `Ŝ₁ᴵ < S₁ᴵ`. -/
theorem proposition_12_2_nondrastic {D : ℝ → ℝ} {ψ lam μ pM : ℝ} (hψ : 0 < ψ) (hlam : 1 < lam)
    (hD : StrictAntiOn D (Icc (ψ / lam) pM)) (hu : IsUniqueMonopolyPriceAt D (ψ / lam) pM)
    (hnd : ψ < pM) :
    limitProfit D ψ lam μ < drasticProfit D ψ lam μ pM ∧
      limitSurplus D ψ lam μ < socialValue D ψ lam μ ∧
      monopolySurplus D ψ lam μ pM < socialValue D ψ lam μ ∧
      monopolySurplus D ψ lam μ pM < limitSurplus D ψ lam μ := by
  obtain ⟨hc0, hcψ⟩ := innov_cost_bounds hψ hlam
  have hanti := hD.antitoneOn
  have hint : ∀ u v, ψ / lam ≤ u → u ≤ v → v ≤ pM → IntervalIntegrable D volume u v :=
    fun u v hu' huv hv => by
      apply AntitoneOn.intervalIntegrable
      rw [uIcc_of_le huv]
      exact hanti.mono (Icc_subset_Icc hu' hv)
  have hsplit : (∫ x in ψ / lam..pM, D x) = (∫ x in ψ / lam..ψ, D x) + ∫ x in ψ..pM, D x :=
    (intervalIntegral.integral_add_adjacent_intervals (hint _ _ le_rfl hcψ.le hnd.le)
      (hint _ _ hcψ.le hnd.le le_rfl)).symm
  have hr1 := TIO.ResearchDevelopment.vi_rect_lt_integral hcψ
    (hD.mono (Icc_subset_Icc le_rfl hnd.le))
  have hr2 := TIO.ResearchDevelopment.vi_rect_lt_integral (hcψ.trans hnd) hD
  have hr3 := TIO.ResearchDevelopment.vi_rect_lt_integral hnd
    (hD.mono (Icc_subset_Icc hcψ.le le_rfl))
  have hDlt : D pM < D ψ := hD ⟨hcψ.le, hnd.le⟩ ⟨by linarith, le_rfl⟩ hnd
  have hlim := hu ψ hnd.ne
  rw [intervalIntegral.integral_symm pM ψ] at *
  unfold limitProfit drasticProfit limitSurplus monopolySurplus eqmSurplus socialValue
    TIO.ResearchDevelopment.viSocialFlow
  unfold monoProfit at *
  rw [intervalIntegral.integral_same]
  have hm2 := mul_lt_mul_of_pos_left hDlt (sub_pos.2 hcψ)
  refine ⟨by linarith, by linarith, by linarith, by nlinarith⟩

/-- Acemoglu, Proposition 12.2, MS p. 457, false as printed (the drastic hypothesis is
missing, and strictness needs `pᴹ < ψ`). With `D(p) = p⁻²` and `ψ = 1`:
(i) `λ = 10/9` (nondrastic, `pᴹ = 9/5`): `π̂₁ᴵ > Sᴵ` and `Ŝ₁ᴵ < S₁ᴵ`, for every `μ`;
(ii) `λ = 2` (`pᴹ = 1 = ψ`, drastic in the book's sense): `π₁ᴵ = π̂₁ᴵ` and `S₁ᴵ = Ŝ₁ᴵ`. -/
theorem proposition_12_2_printed_false (μ : ℝ) :
    IsUniqueMonopolyPriceAt ce2 (1 / (10 / 9)) (9 / 5) ∧
      socialValue ce2 1 (10 / 9) μ < drasticProfit ce2 1 (10 / 9) μ (9 / 5) ∧
      monopolySurplus ce2 1 (10 / 9) μ (9 / 5) < limitSurplus ce2 1 (10 / 9) μ ∧
      IsUniqueMonopolyPriceAt ce2 (1 / 2) 1 ∧
      limitProfit ce2 1 2 μ = drasticProfit ce2 1 2 μ 1 ∧
      limitSurplus ce2 1 2 μ = monopolySurplus ce2 1 2 μ 1 := by
  have hu1 := (ce2_unique (c := 1 / (10 / 9)) (by norm_num)).1
  have hu2 := (ce2_unique (c := 1 / 2) (by norm_num)).1
  have e1 : 2 * (1 / (10 / 9) : ℝ) = 9 / 5 := by norm_num
  have e2 : 2 * (1 / 2 : ℝ) = 1 := by norm_num
  rw [e1] at hu1
  rw [e2] at hu2
  refine ⟨hu1, ?_, ?_, hu2, rfl, rfl⟩
  · unfold socialValue drasticProfit TIO.ResearchDevelopment.viSocialFlow monoProfit
    rw [ce2_integral (by norm_num) (by norm_num), ce2_eq]
    norm_num
  · unfold monopolySurplus limitSurplus eqmSurplus monoProfit
    rw [ce2_integral (by norm_num) (by norm_num), intervalIntegral.integral_same, ce2_eq,
      ce2_eq]
    norm_num

/-- Acemoglu, Exercise 12.4, MS p. 470: in the drastic case (`pᴹ ≤ ψ`, `D ≥ 0` on `[pᴹ, ψ]`)
`π̂₁ᴵ > 0` implies `Ŝ₁ᴵ ≥ π̂₁ᴵ > 0`; under limit pricing the equilibrium surplus equals the
innovator's profit, `S₁ᴵ = π₁ᴵ`. So no socially excessive innovation in this environment. -/
theorem exercise_12_4 {D : ℝ → ℝ} {ψ lam μ pM : ℝ} (hdr : pM ≤ ψ)
    (hnn : ∀ p ∈ Icc pM ψ, 0 ≤ D p) :
    drasticProfit D ψ lam μ pM ≤ monopolySurplus D ψ lam μ pM ∧
      (0 < drasticProfit D ψ lam μ pM → 0 < monopolySurplus D ψ lam μ pM) ∧
      limitSurplus D ψ lam μ = limitProfit D ψ lam μ := by
  have h : 0 ≤ ∫ x in pM..ψ, D x := intervalIntegral.integral_nonneg hdr fun p hp => hnn p hp
  have hle : drasticProfit D ψ lam μ pM ≤ monopolySurplus D ψ lam μ pM := by
    unfold drasticProfit monopolySurplus eqmSurplus; linarith
  refine ⟨hle, fun hp => lt_of_lt_of_le hp hle, ?_⟩
  unfold limitSurplus limitProfit eqmSurplus
  rw [intervalIntegral.integral_same, add_zero]

/-- Exercise 12.4 needs the drastic case: with `D(p) = p⁻²`, `ψ = 1`, `λ = 10/9` (`pᴹ = 9/5 > ψ`)
and `μ = 1/5`, `π̂₁ᴵ = 7/90 > 0` but `Ŝ₁ᴵ < 0`. -/
theorem exercise_12_4_needs_drastic :
    0 < drasticProfit ce2 1 (10 / 9) (1 / 5) (9 / 5) ∧
      monopolySurplus ce2 1 (10 / 9) (1 / 5) (9 / 5) < 0 := by
  unfold drasticProfit monopolySurplus eqmSurplus monoProfit
  rw [ce2_integral (by norm_num) (by norm_num), ce2_eq]
  norm_num

/-- Acemoglu, Exercise 12.3, MS p. 470: derive (12.5) and prove Proposition 12.2 — collected:
the surplus identities (`equation_12_5`) and both lines of Proposition 12.2 in the strictly
drastic case (`proposition_12_2`). -/
theorem exercise_12_3 {D : ℝ → ℝ} {ψ lam μ pM : ℝ} (hψ : 0 < ψ) (hlam : 1 < lam)
    (hint : ∀ a b, IntervalIntegrable D volume a b) (hnn : ∀ p, 0 ≤ D p)
    (hD : StrictAntiOn D (Icc (ψ / lam) ψ)) (hpos : ∀ p ∈ Icc (ψ / lam) ψ, 0 < D p)
    (hu : IsUniqueMonopolyPriceAt D (ψ / lam) pM) (hdr : pM < ψ) :
    monopolySurplus D ψ lam μ pM = D pM * (pM - lam⁻¹ * ψ) + (∫ x in pM..ψ, D x) - μ ∧
      limitSurplus D ψ lam μ = D ψ * (lam⁻¹ * (lam - 1) * ψ) - μ ∧
      limitProfit D ψ lam μ < drasticProfit D ψ lam μ pM ∧
      drasticProfit D ψ lam μ pM < socialValue D ψ lam μ ∧
      limitSurplus D ψ lam μ < monopolySurplus D ψ lam μ pM ∧
      monopolySurplus D ψ lam μ pM < socialValue D ψ lam μ := by
  obtain ⟨-, h2, h3, -⟩ := equation_12_5 (μ := μ) (pM := pM) (Pbar := 0)
    (by linarith : lam ≠ 0) hint
  exact ⟨h2, h3, proposition_12_2 hψ hlam hnn hD hpos hu hdr⟩

end Acemoglu.TechnologicalChange

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The replacement and business-stealing effects (Acemoglu §12.3.4)

Acemoglu, *Introduction to Modern Economic Growth*, §12.3.2 and §12.3.4, MS pp. 454, 457–459,
with Exercises 12.5–12.9 (MS pp. 470–471).

An incumbent monopolist with unit cost `ψ` charges `p̂ᴹ` and earns `π̂₁ᴺ` (12.6); innovating
lowers its cost to `λ⁻¹ψ`, and its gain is `Δπ̂₁ᴵ = π̂₁ᴵ − π̂₁ᴺ` (`incumbentGain`). A firm
without profits to replace (a competitive firm or an entrant facing rivals at cost `ψ`) earns
`competitiveProfit`, Tirole's `min(c̄, pᵐ(c̲))` pricing: `π̂₁ᴵ` if drastic, `π₁ᴵ` otherwise.

* (12.6) and `p̂ᴹ = ψ/(1 − ε⁻¹)` (`equation_12_6`).
* **Proposition 12.3** in the limit-pricing case `Δπ̂₁ᴵ < π₁ᴵ < π̂₁ᴵ` (`proposition_12_3`, Tirole's
  `claim_10_1_g` argument; Exercise 12.6 `exercise_12_6`); in the drastic case `Δπ̂₁ᴵ < π̂₁ᴵ`
  (`proposition_12_3_drastic`, Tirole's Exercise 10.1); the printed `Δπ̂₁ᴵ < π₁ᴵ` fails for
  drastic innovations (`proposition_12_3_printed_false`).
* **Corollary 12.1**: an entrant's incentive exceeds the incumbent's in both regimes
  (`corollary_12_1`, the analogue of Tirole's `claim_10_1_i`).
* **Proposition 12.4** is false in the model of the text: with Bertrand competition the
  equilibrium social value is never below the entrant's profit, neither with (12.5)
  (`proposition_12_4_printed_false`) nor with the correct surplus accounting starting from the
  monopolist (`proposition_12_4_bertrand_no_excess`). Excessive innovation does occur when the
  entrant and incumbent compete à la Cournot (`proposition_12_4`, Tirole's linear Cournot
  `eq_10_1_cournot`), which also answers Exercise 12.8(1) (`exercise_12_8_1`).
* **Exercise 12.5** (copyable versus firm-specific innovations, `exercise_12_5`,
  `exercise_12_5_instance`, `exercise_12_5_social`), **Exercise 12.7** (the threshold `χ̄`,
  `exercise_12_7_2`, `exercise_12_7_3`), **Exercise 12.9** (licensing under Bertrand never
  pays, `exercise_12_9_1`; with U-shaped average costs it does, `exercise_12_9_2`).
-/

namespace Acemoglu.TechnologicalChange

open MeasureTheory Set

/-! ### Definitions (p. 457) -/

/-- The incumbent monopolist's gain from innovating, `Δπ̂₁ᴵ = π̂₁ᴵ − π̂₁ᴺ`, with `π̂₁ᴺ` the
profit at cost `ψ` and price `p̂ᴹ` (12.6) (Acemoglu, p. 457). -/
noncomputable def incumbentGain (D : ℝ → ℝ) (ψ lam μ pM pMhat : ℝ) : ℝ :=
  monoProfit D (ψ / lam) pM - monoProfit D ψ pMhat - μ

/-- The value of the innovation to a firm with no profits to replace, facing rivals at cost
`ψ`: it prices at `min(ψ, pᴹ)` (Tirole's `viCompPrice`), net of `μ`. -/
noncomputable def competitiveProfit (D : ℝ → ℝ) (ψ lam μ pM : ℝ) : ℝ :=
  monoProfit D (ψ / lam) (min ψ pM) - μ

/-- In the drastic case the competitive value is `π̂₁ᴵ`, otherwise `π₁ᴵ`; it agrees with
Tirole's `viCompProfit` (net of `μ`). -/
theorem competitiveProfit_eq {D : ℝ → ℝ} {ψ lam μ pM : ℝ} :
    (pM ≤ ψ → competitiveProfit D ψ lam μ pM = drasticProfit D ψ lam μ pM) ∧
      (ψ ≤ pM → competitiveProfit D ψ lam μ pM = limitProfit D ψ lam μ) ∧
      competitiveProfit D ψ lam μ pM =
        TIO.ResearchDevelopment.viCompProfit D (fun _ => pM) (ψ / lam) ψ - μ := by
  refine ⟨fun h => ?_, fun h => ?_, rfl⟩
  · rw [competitiveProfit, min_eq_right h, drasticProfit]
  · rw [competitiveProfit, min_eq_left h, limitProfit]

/-- Acemoglu, equation (12.6), MS p. 457: the incumbent's profit before innovating is
`π̂₁ᴺ = D(p̂ᴹ)(p̂ᴹ − ψ)` at the monopoly price `p̂ᴹ = ψ/(1 − ε_D(p̂ᴹ)⁻¹)` (by (12.2) at cost `ψ`),
and `Δπ̂₁ᴵ = D(pᴹ)(pᴹ − λ⁻¹ψ) − D(p̂ᴹ)(p̂ᴹ − ψ) − μ`. -/
theorem equation_12_6 {D : ℝ → ℝ} {ψ lam μ pM pMhat D' : ℝ} (hψ : 0 < ψ)
    (hm : IsMonopolyPriceAt D ψ pMhat) (hD : HasDerivAt D D' pMhat) (hD' : D' < 0)
    (hpos : 0 < D pMhat) :
    pMhat = ψ / (1 - (-(pMhat * D') / D pMhat)⁻¹) ∧ ψ < pMhat ∧
      incumbentGain D ψ lam μ pM pMhat =
        D pM * (pM - lam⁻¹ * ψ) - D pMhat * (pMhat - ψ) - μ := by
  obtain ⟨-, h2, -, h4⟩ := equation_12_2 hψ hm hD hD' hpos
  refine ⟨h4, h2, ?_⟩
  unfold incumbentGain monoProfit; rw [inv_mul_eq_div]; ring

/-! ### Proposition 12.3: the replacement effect (pp. 457–458) -/

/-- Acemoglu, Proposition 12.3, MS p. 458, the limit-pricing case (`pᴹ > ψ`, demand strictly
decreasing on `[ψ, pᴹ]`, `pᴹ` the unique monopoly price at cost `λ⁻¹ψ`, `p̂ᴹ` a monopoly price
at cost `ψ`): `Δπ̂₁ᴵ < π₁ᴵ < π̂₁ᴵ`. The first inequality is Tirole's `claim_10_1_g` argument:
charging `pᴹ` at cost `ψ` shows `π̂₁ᴺ ≥ π̂₁ᴵ − (ψ − λ⁻¹ψ)D(pᴹ)`, and `D(pᴹ) < D(ψ)`. -/
theorem proposition_12_3 {D : ℝ → ℝ} {ψ lam μ pM pMhat : ℝ} (hψ : 0 < ψ) (hlam : 1 < lam)
    (hnd : ψ < pM) (hD : StrictAntiOn D (Icc ψ pM)) (hu : IsUniqueMonopolyPriceAt D (ψ / lam) pM)
    (hmhat : IsMonopolyPriceAt D ψ pMhat) :
    incumbentGain D ψ lam μ pM pMhat < limitProfit D ψ lam μ ∧
      limitProfit D ψ lam μ < drasticProfit D ψ lam μ pM := by
  obtain ⟨-, hcψ⟩ := innov_cost_bounds hψ hlam
  have hlow : D pM < D ψ := hD ⟨le_rfl, hnd.le⟩ ⟨hnd.le, le_rfl⟩ hnd
  have hdan := hmhat pM
  have hm2 := mul_lt_mul_of_pos_left hlow (sub_pos.2 hcψ)
  have hl := hu ψ hnd.ne
  unfold incumbentGain limitProfit drasticProfit
  unfold monoProfit at *
  constructor <;> nlinarith

/-- Acemoglu, Exercise 12.6, MS p. 470: Proposition 12.3 with limit pricing, `Δπ̂₁ᴵ < π₁ᴵ`. -/
theorem exercise_12_6 {D : ℝ → ℝ} {ψ lam μ pM pMhat : ℝ} (hψ : 0 < ψ) (hlam : 1 < lam)
    (hnd : ψ < pM) (hD : StrictAntiOn D (Icc ψ pM)) (hu : IsUniqueMonopolyPriceAt D (ψ / lam) pM)
    (hmhat : IsMonopolyPriceAt D ψ pMhat) :
    incumbentGain D ψ lam μ pM pMhat < limitProfit D ψ lam μ :=
  (proposition_12_3 hψ hlam hnd hD hu hmhat).1

/-- Acemoglu, Proposition 12.3, MS p. 458, the drastic case (Tirole's Exercise 10.1): if
`π̂₁ᴺ > 0`, the incumbent's gain is below the competitive firm's value `π̂₁ᴵ` by exactly
`π̂₁ᴺ`. -/
theorem proposition_12_3_drastic {D : ℝ → ℝ} {ψ lam μ pM pMhat : ℝ}
    (hpos : 0 < monoProfit D ψ pMhat) :
    drasticProfit D ψ lam μ pM - incumbentGain D ψ lam μ pM pMhat = monoProfit D ψ pMhat ∧
      incumbentGain D ψ lam μ pM pMhat < drasticProfit D ψ lam μ pM := by
  unfold drasticProfit incumbentGain
  exact ⟨by ring, by linarith⟩

/-- Acemoglu, Proposition 12.3, MS p. 458, false as printed for drastic innovations: with
`D(p) = p⁻²`, `ψ = 1`, `λ = 5` (`pᴹ = 2/5 ≤ ψ`, `p̂ᴹ = 2`), `Δπ̂₁ᴵ + μ = 1 > 4/5 = π₁ᴵ + μ`, so
`Δπ̂₁ᴵ < π₁ᴵ` fails (the competitive firm's value is then `π̂₁ᴵ`, not `π₁ᴵ`). -/
theorem proposition_12_3_printed_false (μ : ℝ) :
    IsUniqueMonopolyPriceAt ce2 (1 / 5) (2 / 5) ∧ IsUniqueMonopolyPriceAt ce2 1 2 ∧
      (2 / 5 : ℝ) ≤ 1 ∧ ¬ incumbentGain ce2 1 5 μ (2 / 5) 2 < limitProfit ce2 1 5 μ := by
  have h1 := (ce2_unique (c := 1 / 5) (by norm_num)).1
  have h2 := (ce2_unique (c := 1) (by norm_num)).1
  rw [show (2 : ℝ) * (1 / 5) = 2 / 5 by norm_num] at h1
  rw [mul_one] at h2
  refine ⟨h1, h2, by norm_num, ?_⟩
  unfold incumbentGain limitProfit monoProfit
  rw [ce2_eq, ce2_eq, ce2_eq]
  norm_num

/-! ### Corollary 12.1 (p. 458) -/

/-- Acemoglu, Corollary 12.1, MS p. 458: an entrant (no profits to replace, value
`competitiveProfit`, i.e. `π̂₁ᴵ` or `π₁ᴵ`) has a strictly stronger incentive to innovate than the
incumbent monopolist (`Δπ̂₁ᴵ`), in both regimes: drastic (`pᴹ ≤ ψ`, `π̂₁ᴺ > 0`) and nondrastic
(`pᴹ > ψ`, demand strictly decreasing on `[ψ, pᴹ]`). -/
theorem corollary_12_1 {D : ℝ → ℝ} {ψ lam μ pM pMhat : ℝ} (hψ : 0 < ψ) (hlam : 1 < lam)
    (hD : StrictAntiOn D (Icc ψ pM)) (hu : IsUniqueMonopolyPriceAt D (ψ / lam) pM)
    (hmhat : IsMonopolyPriceAt D ψ pMhat) (hpos : 0 < monoProfit D ψ pMhat) :
    incumbentGain D ψ lam μ pM pMhat < competitiveProfit D ψ lam μ pM := by
  rcases le_or_gt pM ψ with h | h
  · rw [competitiveProfit_eq.1 h]; exact (proposition_12_3_drastic hpos).2
  · rw [competitiveProfit_eq.2.1 h.le]; exact (proposition_12_3 hψ hlam h hD hu hmhat).1

/-! ### Proposition 12.4: business stealing (p. 459; Exercise 12.8) -/

/-- Acemoglu, Proposition 12.4, MS p. 459, false as printed: in the drastic case `pᴹ ≤ ψ` with
demand nonnegative, `Ŝ₁ᴵ` of (12.5) is `π̂₁ᴵ + ∫_{pᴹ}^{ψ} D ≥ π̂₁ᴵ`, so there is no demand
with `Ŝ₁ᴵ < π̂₁ᴵ`. -/
theorem proposition_12_4_printed_false :
    ¬ ∃ (D : ℝ → ℝ) (ψ lam μ pM : ℝ), (∀ p, 0 ≤ D p) ∧ pM ≤ ψ ∧
      monopolySurplus D ψ lam μ pM < drasticProfit D ψ lam μ pM := by
  rintro ⟨D, ψ, lam, μ, pM, hnn, hdr, hlt⟩
  have := (exercise_12_4 (lam := lam) (μ := μ) hdr fun p _ => hnn p).1
  linarith

/-- The social value of an innovation by an entrant who replaces an incumbent monopolist
(cost `ψ`, price `p̂ᴹ`) and then charges `p`: consumer-surplus gain `∫_p^{p̂ᴹ} D`, plus the
entrant's profit, minus the incumbent's lost profit `π̂₁ᴺ`, minus `μ` (Acemoglu, p. 459). -/
noncomputable def replacementSurplus (D : ℝ → ℝ) (ψ lam μ p pMhat : ℝ) : ℝ :=
  monoProfit D (ψ / lam) p + (∫ x in p..pMhat, D x) - monoProfit D ψ pMhat - μ

/-- Acemoglu, Proposition 12.4, MS p. 459, with the surplus accounted from the incumbent
monopoly (`replacementSurplus`): in the Bertrand model of the text the entrant, charging
`p ≤ ψ ≤ p̂ᴹ`, never has an excessive incentive — the consumers' gain `∫_p^{p̂ᴹ} D` covers the
incumbent's lost profit `(p̂ᴹ − ψ)D(p̂ᴹ)` when demand is nonincreasing and nonnegative on
`[p, p̂ᴹ]`. -/
theorem proposition_12_4_bertrand_no_excess {D : ℝ → ℝ} {ψ lam μ p pMhat : ℝ} (hp : p ≤ ψ)
    (hψ : ψ ≤ pMhat) (hD : AntitoneOn D (Icc p pMhat)) (hnn : ∀ x ∈ Icc p pMhat, 0 ≤ D x) :
    monoProfit D (ψ / lam) p - μ ≤ replacementSurplus D ψ lam μ p pMhat := by
  have hint : ∀ u v, p ≤ u → u ≤ v → v ≤ pMhat → IntervalIntegrable D volume u v :=
    fun u v hu huv hv => by
      apply AntitoneOn.intervalIntegrable
      rw [uIcc_of_le huv]
      exact hD.mono (Icc_subset_Icc hu hv)
  have h1 : 0 ≤ ∫ x in p..ψ, D x :=
    intervalIntegral.integral_nonneg hp fun x hx => hnn x ⟨hx.1, by linarith [hx.2]⟩
  have h2 : (pMhat - ψ) * D pMhat ≤ ∫ x in ψ..pMhat, D x := by
    have := intervalIntegral.integral_mono_on hψ intervalIntegrable_const
      (hint ψ pMhat hp hψ le_rfl) (fun x hx =>
        hD ⟨by linarith [hx.1], hx.2⟩ ⟨by linarith, le_rfl⟩ hx.2)
    rwa [intervalIntegral.integral_const, smul_eq_mul] at this
  rw [replacementSurplus, ← intervalIntegral.integral_add_adjacent_intervals
    (hint p ψ le_rfl hp hψ) (hint ψ pMhat hp hψ le_rfl)]
  unfold monoProfit at *
  linarith

/-- Linear Cournot with `P = 10 − Q`, incumbent cost `ψ = 2`, entrant cost `λ⁻¹ψ = 1`
(`λ = 2`): the monopoly output `4` is a best response to zero output. -/
theorem cournot_monopoly_br :
    TIO.ShortRunPriceCompetition.IsCourBR (fun Q => 10 - Q) (fun q => 2 * q) 0 4 ∧
      TIO.ShortRunPriceCompetition.courProfit (fun Q => 10 - Q) (fun q => 2 * q) 4 0 = 16 := by
  refine ⟨⟨by norm_num, fun y _ => ?_⟩, by norm_num [TIO.ShortRunPriceCompetition.courProfit]⟩
  unfold TIO.ShortRunPriceCompetition.courProfit
  nlinarith [sq_nonneg (y - 4)]

/-- Acemoglu, Proposition 12.4, MS p. 459, corrected: excessive innovation is possible when
the entrant and the incumbent compete in quantities after entry. With `P = 10 − Q`,
`ψ = 2`, `λ = 2` (entrant cost `1`), the incumbent monopoly (`q = 4`, profit `16`, consumer
surplus `8`) becomes the Cournot duopoly `(7/3, 10/3)` (Tirole's `eq_10_1_cournot`) with
profits `49/9`, `100/9` and consumer surplus `(17/3)²/2`; the social gain gross of `μ` is
`155/18`, below the entrant's profit `100/9`. For `μ = 10` the entrant innovates
(`100/9 − 10 > 0`) although the social value is negative (business stealing). -/
theorem proposition_12_4 :
    TIO.ShortRunPriceCompetition.IsCourEqm (fun Q => 10 - Q) (fun q => 2 * q) (fun q => 1 * q)
        (7 / 3) (10 / 3) ∧
      TIO.ShortRunPriceCompetition.IsCourBR (fun Q => 10 - Q) (fun q => 2 * q) 0 4 ∧
      (let Sgain : ℝ := ((17 / 3) ^ 2 / 2 +
          TIO.ShortRunPriceCompetition.courProfit (fun Q => 10 - Q) (fun q => 2 * q) (7 / 3)
            (10 / 3) +
          TIO.ShortRunPriceCompetition.courProfit (fun Q => 10 - Q) (fun q => 1 * q) (10 / 3)
            (7 / 3)) - (4 ^ 2 / 2 +
          TIO.ShortRunPriceCompetition.courProfit (fun Q => 10 - Q) (fun q => 2 * q) 4 0)
        let πE : ℝ :=
          TIO.ShortRunPriceCompetition.courProfit (fun Q => 10 - Q) (fun q => 1 * q) (10 / 3)
            (7 / 3)
        Sgain = 155 / 18 ∧ πE = 100 / 9 ∧ Sgain - 10 < 0 ∧ 0 < πE - 10) := by
  obtain ⟨heq, -⟩ := TIO.ResearchDevelopment.eq_10_1_cournot (a := 10) (cl := 1) (ch := 2)
    (by norm_num) (by norm_num)
  have e1 : ((10 : ℝ) - 2 * 2 + 1) / 3 = 7 / 3 := by norm_num
  have e2 : ((10 : ℝ) - 2 * 1 + 2) / 3 = 10 / 3 := by norm_num
  rw [e1, e2] at heq
  refine ⟨heq, cournot_monopoly_br.1, ?_⟩
  simp only [TIO.ShortRunPriceCompetition.courProfit]
  norm_num

/-- Acemoglu, Exercise 12.8(1), MS p. 470: an example with excessive innovation incentives is
`proposition_12_4` (Cournot after entry); in the Bertrand model of the text no such example
exists (`proposition_12_4_printed_false`, `proposition_12_4_bertrand_no_excess`). -/
theorem exercise_12_8_1 :
    ∃ Sgain πE μ : ℝ, Sgain - μ < 0 ∧ 0 < πE - μ ∧ Sgain = 155 / 18 ∧ πE = 100 / 9 := by
  obtain ⟨-, -, h1, h2, h3, h4⟩ := proposition_12_4
  exact ⟨_, _, 10, h3, h4, h1, h2⟩

/-! ### Exercise 12.5: copyable versus firm-specific innovations (pp. 454, 470) -/

/-- Acemoglu, Exercise 12.5, MS p. 470 (and §12.3.2, p. 454), the copyable technology: without
patents, a general innovation (cost `ψ/λ` for every firm, price `μ`) gives the innovator `−μ`
in every Bertrand equilibrium, less than the `0` it earns without innovating, so it is never
adopted; a firm-specific technology `λ′` (cost `ψ/λ′` for firm 1 only) acts like a patent and
yields `competitiveProfit`, positive iff `monoProfit (ψ/λ′) (min ψ pᴹ) > μ`. -/
theorem exercise_12_5 {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ℝ → ℝ} {pbar ψ lam μ : ℝ}
    (hx : MWG.MarketPower.IsBertrandDemand x pbar) (hψ : 0 < ψ) (hlam : 1 < lam) (hμ : 0 < μ)
    (hxψ : 0 < x ψ) (h2 : 2 ≤ Fintype.card ι) (j : ι) (lam' pM' : ℝ) :
    (∀ p, MWG.SimultaneousMoveGames.IsNashEquilibrium
        (MWG.MarketPower.bertrandGame ι x (ψ / lam)) p →
        MWG.MarketPower.bertrandProfit x (ψ / lam) p j - μ < 0) ∧
      (0 < competitiveProfit x ψ lam' μ pM' ↔ μ < monoProfit x (ψ / lam') (min ψ pM')) := by
  refine ⟨fun p hp => ((claim_12_3_1 hx hψ hlam hμ hxψ h2 j).2 p hp).2, ?_⟩
  unfold competitiveProfit
  constructor <;> intro h <;> linarith

/-- Exercise 12.5, an instance: with `D(p) = p⁻²`, `ψ = 1`, a firm-specific `λ′ = 2` (drastic,
`pᴹ = 1`) gives `π = 1/2 − μ > 0` for `μ < 1/2`. -/
theorem exercise_12_5_instance {μ : ℝ} (hμ : μ < 1 / 2) :
    IsUniqueMonopolyPriceAt ce2 (1 / 2) 1 ∧ 0 < competitiveProfit ce2 1 2 μ 1 := by
  have h := (ce2_unique (c := 1 / 2) (by norm_num)).1
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at h
  refine ⟨h, ?_⟩
  unfold competitiveProfit monoProfit
  rw [min_self, ce2_eq]
  norm_num
  linarith

/-- Acemoglu, Exercise 12.5, MS p. 470, the social values: the copyable technology `λ` is
priced at marginal cost, so its social value is `Sᴵ(λ)`; the firm-specific `λ′ < λ` gives the
equilibrium surplus at price `p` (e.g. `min(ψ, pᴹ)`). For demand nonincreasing on ℝ and
positive on `[ψ/λ, ψ/λ′]` the difference is positive and at least `∫_{ψ/λ}^{ψ/λ′} D`. -/
theorem exercise_12_5_social {D : ℝ → ℝ} {ψ lam lam' μ p : ℝ} (hψ : 0 < ψ) (hlam' : 1 < lam')
    (hll : lam' < lam) (hD : Antitone D) (hpos : ∀ x ∈ Icc (ψ / lam) (ψ / lam'), 0 < D x) :
    (∫ x in ψ / lam..ψ / lam', D x) ≤
        socialValue D ψ lam μ - eqmSurplus D ψ (ψ / lam') p μ ∧
      0 < socialValue D ψ lam μ - eqmSurplus D ψ (ψ / lam') p μ := by
  have hlt : ψ / lam < ψ / lam' := div_lt_div_of_pos_left hψ (by linarith) hll
  have hpl := equation_12_1_planner hD ψ lam' μ p
  have hpos' : 0 < ∫ x in ψ / lam..ψ / lam', D x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hD.intervalIntegrable
      (fun x hx => hpos x ⟨hx.1.le, hx.2.le⟩) hlt
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hD.intervalIntegrable (μ := volume) (a := ψ / lam) (b := ψ / lam'))
    (hD.intervalIntegrable (μ := volume) (a := ψ / lam') (b := ψ))
  have h3 : socialValue D ψ lam μ = socialValue D ψ lam' μ + ∫ x in ψ / lam..ψ / lam', D x := by
    unfold socialValue TIO.ResearchDevelopment.viSocialFlow
    rw [← hsplit]; ring
  have hle : (∫ x in ψ / lam..ψ / lam', D x) ≤
      socialValue D ψ lam μ - eqmSurplus D ψ (ψ / lam') p μ := by
    linarith [hpl.1, hpl.2]
  exact ⟨hle, lt_of_lt_of_le hpos' hle⟩

/-! ### Exercise 12.7: different innovation costs (p. 470) -/

/-- Acemoglu, Exercise 12.7(2), MS p. 470: the incumbent's innovation costs `μ > 0`, the
entrant's `χμ`. With the entrant's gross value `E` (`competitiveProfit + μ`) exceeding the
incumbent's gross gain `G = π̂₁ᴵ − π̂₁ᴺ` (the replacement effect, `corollary_12_1`), the
threshold `χ̄ = 1 + (E − G)/μ > 1` separates the regimes: the entrant has the greater incentive
iff `χ < χ̄`, the incumbent iff `χ > χ̄`. -/
theorem exercise_12_7_2 {E G μ : ℝ} (hμ : 0 < μ) (hrep : G < E) :
    ∃ chibar : ℝ, 1 < chibar ∧ chibar = 1 + (E - G) / μ ∧
      ∀ chi : ℝ, (G - μ < E - chi * μ ↔ chi < chibar) ∧ (E - chi * μ < G - μ ↔ chibar < chi) := by
  refine ⟨1 + (E - G) / μ, ?_, rfl, fun chi => ⟨?_, ?_⟩⟩
  · have : 0 < (E - G) / μ := div_pos (by linarith) hμ
    linarith
  · rw [← sub_lt_iff_lt_add', lt_div_iff₀ hμ]
    constructor <;> intro h <;> linarith
  · rw [← lt_sub_iff_add_lt', div_lt_iff₀ hμ]
    constructor <;> intro h <;> linarith

/-- Acemoglu, Exercise 12.7(2)–(3), MS p. 470, the threshold in the model: `E` and `G` from
the industry; for a drastic innovation `E − G = π̂₁ᴺ`, so `χ̄ = 1 + π̂₁ᴺ/μ`: the entrant's cost
disadvantage it can bear equals the incumbent's pre-innovation profit relative to `μ` (whatever
lowers that profit, e.g. more elastic demand, lowers `χ̄`). -/
theorem exercise_12_7_3 {D : ℝ → ℝ} {ψ lam μ pM pMhat : ℝ} (hdr : pM ≤ ψ) :
    (competitiveProfit D ψ lam μ pM + μ) - (incumbentGain D ψ lam μ pM pMhat + μ) =
      monoProfit D ψ pMhat := by
  rw [competitiveProfit_eq.1 hdr]
  unfold drasticProfit incumbentGain
  ring

/-! ### Exercise 12.9: licensing (pp. 470–471) -/

/-- Acemoglu, Exercise 12.9(1), MS p. 471: licensing under Bertrand never raises the
innovator's profit. If firm `j₁` licenses its technology to all other firms of `ι` (each paying
`ν` and accepting only if its equilibrium profit covers the fee), all firms have unit cost `c`,
every Bertrand equilibrium gives every firm zero operating profit, so accepted fees satisfy
`ν ≤ 0` and the innovator's total `0 + (|ι| − 1)ν ≤ 0`, which is at most the non-negative
operating profit `(min(ψ, pᴹ) − c)D(min(ψ, pᴹ))` it earns with the patent and no licensing. -/
theorem exercise_12_9_1 {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ℝ → ℝ} {pbar c ψ pM ν : ℝ}
    (hx : MWG.MarketPower.IsBertrandDemand x pbar) (hc : 0 < c) (hcψ : c ≤ ψ) (hcp : c ≤ pM)
    (hxc : 0 < x c) (h2 : 2 ≤ Fintype.card ι) {p : ι → ℝ}
    (hne : MWG.SimultaneousMoveGames.IsNashEquilibrium (MWG.MarketPower.bertrandGame ι x c) p)
    (j₁ k : ι) (hk : k ≠ j₁) (hacc : ν ≤ MWG.MarketPower.bertrandProfit x c p k) :
    MWG.MarketPower.bertrandProfit x c p j₁ + (Fintype.card ι - 1) * ν ≤ 0 ∧
      0 ≤ monoProfit x c (min ψ pM) := by
  have hzero := bertrand_common_cost_zero_profit hx hc hxc h2 hne
  rw [hzero k] at hacc
  rw [hzero j₁, zero_add]
  have : (1 : ℝ) ≤ Fintype.card ι := by
    have := Fintype.one_lt_card_iff_nontrivial.2 ⟨k, j₁, hk⟩
    exact_mod_cast this.le
  refine ⟨mul_nonpos_of_nonneg_of_nonpos (by linarith) hacc, ?_⟩
  exact mul_nonneg (by rw [sub_nonneg]; exact le_min hcψ hcp) (hx.nonneg _)

/-- Acemoglu, Exercise 12.9(2), MS p. 471, an instance with U-shaped average costs: price-taking
firms with cost `s² + q²` (fixed cost `ψ₀ = s²`, `s > 0`) have minimum average cost `2s`, the
long-run competitive price `p = 2s`; with the innovation the cost is `s² + q²/λ`, and a firm at
price `2s` earns at most `(λ − 1)s²`, attained at `q = λs`. Since each producer's scale is
limited by rising marginal cost, licensing to `k ≥ 1` further firms at the fee `(λ − 1)s²`
(accepted: the licensee keeps `0`) raises the innovator's income to `(k + 1)(λ − 1)s²`, while
the price stays `2s` as long as old-technology firms remain active. -/
theorem exercise_12_9_2 {s lam : ℝ} (hs : 0 < s) (hlam : 1 < lam) (k : ℕ) (hk : 1 ≤ k) :
    (∀ q, 0 < q → 2 * s ≤ (s ^ 2 + q ^ 2) / q) ∧ (s ^ 2 + s ^ 2) / s = 2 * s ∧
      (∀ q, 2 * s * q - (s ^ 2 + q ^ 2 / lam) ≤ (lam - 1) * s ^ 2) ∧
      2 * s * (lam * s) - (s ^ 2 + (lam * s) ^ 2 / lam) = (lam - 1) * s ^ 2 ∧
      (lam - 1) * s ^ 2 - (lam - 1) * s ^ 2 = 0 ∧
      (lam - 1) * s ^ 2 < (lam - 1) * s ^ 2 + k * ((lam - 1) * s ^ 2) := by
  have hl0 : 0 < lam := by linarith
  refine ⟨fun q hq => ?_, by field_simp; ring, fun q => ?_, by field_simp; ring, by ring, ?_⟩
  · rw [le_div_iff₀ hq]; nlinarith [sq_nonneg (q - s)]
  · have : 2 * s * q - (s ^ 2 + q ^ 2 / lam) = (lam - 1) * s ^ 2 - (q - lam * s) ^ 2 / lam := by
      field_simp; ring
    rw [this]
    have : 0 ≤ (q - lam * s) ^ 2 / lam := by positivity
    linarith
  · have : 0 < (lam - 1) * s ^ 2 := by have := sub_pos.2 hlam; positivity
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith

end Acemoglu.TechnologicalChange

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The Dixit–Stiglitz model with finitely many varieties (Acemoglu §12.4.1)

Acemoglu, *Introduction to Modern Economic Growth*, §12.4.1, MS pp. 460–463, with Exercises
12.10–12.12 (MS p. 471).

Utility `u(C, y)` with the CES index `C = (Σᵢ cᵢ^{(ε−1)/ε})^{ε/(ε−1)}` (12.8), `ε > 1`, which is
Tirole's `cesIndex` with `ρ = (ε − 1)/ε` (`dsIndex`); budget `Σ pᵢcᵢ + y ≤ m` (12.9); the ideal
price index `P = (Σ pᵢ^{1−ε})^{1/(1−ε)}` (12.11, `priceIndex`); demands
`cᵢ = (pᵢ/P)^{−ε}C` (12.10, `dsDemand`).

* Love of variety: `C(C̄/N, …, C̄/N) = N^{1/(ε−1)}C̄`, so `u` rises with `N`
  (`claim_12_4_1_love_of_variety`, Tirole's `ds_symmetric_point`).
* The first-order conditions: between varieties (`equation_12_9_foc`, from Tirole's
  `eq_7_18`) and between `C` and `y` (`equation_12_12_foc`).
* (12.10)–(12.11): the demand system reproduces `C`, its expenditure is `PC`, and it satisfies
  (12.10) (`equation_12_10`); conversely (12.10) and the definition of `C` force (12.11)
  (`exercise_12_10`, also `equation_12_11`).
* (12.13)–(12.14): ignoring its effect on `P` and `C`, a firm's unique optimal price is
  `εψ/(ε − 1)` (`equation_12_14`, from Tirole's `eq_7_19`), the Lerner rule (`claim_7_5_i`).
* (12.15) and profits: `P = N^{−1/(ε−1)}εψ/(ε − 1)` (`equation_12_15`),
  `π = N^{−ε/(ε−1)}Cψ/(ε − 1) = (m − g)/(εN)` and `C = N^{1/(ε−1)}(ε − 1)(m − g)/(εψ)`
  (`claim_12_4_1_profit`, from the symmetric identity `ds_symmetric_profit`).
* Exercise 12.12 (`g` for the printed `v`): `∂π/∂N > 0` iff `P g_P(P, m) > (ε − 1)(m − g)`
  (`exercise_12_12`), with instances where profits rise (`exercise_12_12_rising`) and fall
  (`exercise_12_12_falling`) with `N`.
* Exercise 12.11: with the own effect on `P` (and on spending `E(P) = m − g(P, m)`), the price
  index responds by `∂P/∂pᵢ = P sᵢ/pᵢ` (`exercise_12_11_index`), the first-order condition at
  a symmetric point gives `p = ψ(1 + B)/B` with `B = (ε − 1)(1 − 1/N) − ζ/N`, `ζ` the elasticity
  of `E` (`exercise_12_11_foc`), and `p → εψ/(ε − 1)` as `N → ∞` (`exercise_12_11_limit`).
-/

namespace Acemoglu.TechnologicalChange

open Set Filter Topology TIO.ProductSelection

/-! ### Definitions -/

/-- The Dixit–Stiglitz consumption index (12.8): Tirole's `cesIndex` with `ρ = (ε − 1)/ε`. -/
noncomputable def dsIndex {N : ℕ} (ε : ℝ) (c : Fin N → ℝ) : ℝ := cesIndex ((ε - 1) / ε) c

/-- The ideal price index (12.11): `P = (Σᵢ pᵢ^{1−ε})^{1/(1−ε)}`. -/
noncomputable def priceIndex {N : ℕ} (ε : ℝ) (p : Fin N → ℝ) : ℝ :=
  (∑ i, p i ^ (1 - ε)) ^ (1 / (1 - ε))

/-- The demand for a variety with price `pᵢ` (12.10): `cᵢ = (pᵢ/P)^{−ε}C`. -/
noncomputable def dsDemand (ε P C pi : ℝ) : ℝ := (pi / P) ^ (-ε) * C

/-- The monopoly price `εψ/(ε − 1)` (12.14). -/
noncomputable def dsMarkupPrice (ε ψ : ℝ) : ℝ := ε / (ε - 1) * ψ

theorem ds_rho_ne {ε : ℝ} (hε : 1 < ε) : (ε - 1) / ε ≠ 0 :=
  div_ne_zero (by linarith) (by linarith)

theorem ds_one_div_rho (ε : ℝ) : 1 / ((ε - 1) / ε) = ε / (ε - 1) := by
  rw [one_div_div]

/-! ### Love of variety (p. 460) -/

/-- Acemoglu, §12.4.1, MS p. 460 (love of variety): splitting `C̄ > 0` equally over `N ≥ 1`
varieties gives `C = N^{1/(ε−1)}C̄`, so for `u` strictly increasing in `C` the utility
`u(N^{1/(ε−1)}C̄, y)` is strictly increasing in `N`. -/
theorem claim_12_4_1_love_of_variety {ε Cbar : ℝ} (hε : 1 < ε) (hC : 0 < Cbar) :
    (∀ N : ℕ, 1 ≤ N → dsIndex ε (fun _ : Fin N => Cbar / N) = (N : ℝ) ^ (1 / (ε - 1)) * Cbar) ∧
      ∀ (u : ℝ → ℝ → ℝ), (∀ y, StrictMono fun C => u C y) → ∀ (y : ℝ) (N N' : ℕ), 1 ≤ N →
        N < N' → u ((N : ℝ) ^ (1 / (ε - 1)) * Cbar) y < u ((N' : ℝ) ^ (1 / (ε - 1)) * Cbar) y := by
  refine ⟨fun N hN => ?_, fun u hu y N N' hN hNN' => ?_⟩
  · have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have h := (Prod.ext_iff.1 (TIO.ProductDifferentiation.ds_symmetric_point (n := N) (I := 0)
      (c := 0) (ds_rho_ne hε) (div_pos hC hNr)).1).2
    simp only at h
    rw [dsIndex, h, ds_one_div_rho ε]
    have hε1 : ε - 1 ≠ 0 := by linarith
    have e : ε / (ε - 1) = 1 / (ε - 1) + 1 := by field_simp; ring
    rw [e, Real.rpow_add_one hNr.ne']
    field_simp
  · apply hu y
    have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hlt : (N : ℝ) < N' := by exact_mod_cast hNN'
    have := Real.rpow_lt_rpow hNr hlt (one_div_pos.2 (by linarith : (0 : ℝ) < ε - 1))
    exact mul_lt_mul_of_pos_right this hC

/-! ### First-order conditions (p. 461) -/

/-- Acemoglu, MS p. 461, the first-order condition between varieties: if the positive bundle
`c` maximises `U(m − Σ pⱼcⱼ, C)` (Tirole's `dsUtility`, with `U(y, C) = u(C, y)`), `U` is
differentiable there with `∂U/∂y > 0`, and prices are positive, then
`(cᵢ/cᵢ′)^{−1/ε} = pᵢ/pᵢ′` (from Tirole's `eq_7_18`). -/
theorem equation_12_9_foc {N : ℕ} {U : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {m ε : ℝ}
    {p c : Fin N → ℝ} (hε : 1 < ε) (hc : ∀ j, 0 < c j) (hp : ∀ j, 0 < p j)
    (hmax : ∀ c' : Fin N → ℝ, (∀ j, 0 < c' j) →
      TIO.ProductDifferentiation.dsUtility U m ((ε - 1) / ε) p c' ≤
        TIO.ProductDifferentiation.dsUtility U m ((ε - 1) / ε) p c)
    (hU : HasFDerivAt U L (m - ∑ j, p j * c j, cesIndex ((ε - 1) / ε) c)) (hU1 : 0 < L (1, 0))
    (i i' : Fin N) : (c i / c i') ^ (-1 / ε) = p i / p i' := by
  have h1 := TIO.ProductDifferentiation.eq_7_18 (ds_rho_ne hε) hc hmax hU i
  have h2 := TIO.ProductDifferentiation.eq_7_18 (ds_rho_ne hε) hc hmax hU i'
  set K := L (0, 1) * (∑ j, c j ^ ((ε - 1) / ε)) ^ (1 / ((ε - 1) / ε) - 1) with hK
  have he : (ε - 1) / ε - 1 = -1 / ε := by field_simp; ring
  rw [he] at h1 h2
  have hpos : 0 < c i' ^ (-1 / ε) := Real.rpow_pos_of_pos (hc i') _
  rw [Real.div_rpow (hc i).le (hc i').le, div_eq_div_iff hpos.ne' (hp i').ne']
  have : L (1, 0) * (p i * c i' ^ (-1 / ε)) = L (1, 0) * (c i ^ (-1 / ε) * p i') := by
    calc L (1, 0) * (p i * c i' ^ (-1 / ε)) = (L (1, 0) * p i) * c i' ^ (-1 / ε) := by ring
      _ = K * c i ^ (-1 / ε) * c i' ^ (-1 / ε) := by rw [h1]
      _ = (K * c i' ^ (-1 / ε)) * c i ^ (-1 / ε) := by ring
      _ = L (1, 0) * p i' * c i ^ (-1 / ε) := by rw [h2]
      _ = L (1, 0) * (c i ^ (-1 / ε) * p i') := by ring
  have := mul_left_cancel₀ hU1.ne' this
  linarith

/-- Acemoglu, MS p. 461, the first-order condition between `C` and `y`: if `C` maximises
`u(C, m − PC)` locally and `u` is differentiable at `(C, m − PC)` with `∂u/∂C > 0`, then
`(∂u/∂y)/(∂u/∂C) = 1/P`. -/
theorem equation_12_12_foc {u : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {m P C : ℝ} (hP : 0 < P)
    (hmax : IsLocalMax (fun C' => u (C', m - P * C')) C) (hu : HasFDerivAt u L (C, m - P * C))
    (hC : 0 < L (1, 0)) : L (0, 1) / L (1, 0) = 1 / P := by
  have hpath : HasDerivAt (fun C' : ℝ => (C', m - P * C')) ((1 : ℝ), -P) C := by
    have h2 : HasDerivAt (fun C' : ℝ => m - P * C') (-P) C := by
      simpa using ((hasDerivAt_id C).const_mul P).const_sub m
    exact (hasDerivAt_id C).prodMk h2
  have hd := hu.comp_hasDerivAt C hpath
  have h0 := hmax.hasDerivAt_eq_zero hd
  have hL : L ((1 : ℝ), -P) = L (1, 0) - P * L (0, 1) := by
    rw [TIO.ProductDifferentiation.ds_L_apply]; ring
  rw [hL] at h0
  rw [div_eq_div_iff hC.ne' hP.ne']
  linarith

/-! ### (12.10)–(12.11) (p. 461; Exercise 12.10) -/

/-- The sum `S = Σ pᵢ^{1−ε}` is positive for `N ≥ 1` positive prices, and `P^{1−ε} = S`. -/
theorem priceIndex_spec {N : ℕ} {ε : ℝ} {p : Fin N → ℝ} (hε : 1 < ε) (hN : 1 ≤ N)
    (hp : ∀ i, 0 < p i) :
    0 < ∑ i, p i ^ (1 - ε) ∧ 0 < priceIndex ε p ∧
      priceIndex ε p ^ (1 - ε) = ∑ i, p i ^ (1 - ε) := by
  have hS : 0 < ∑ i, p i ^ (1 - ε) := by
    have : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (hp i) _) this
  refine ⟨hS, Real.rpow_pos_of_pos hS _, ?_⟩
  rw [priceIndex, one_div, Real.rpow_inv_rpow hS.le (by linarith)]

/-- `Σᵢ (pᵢ/Q)^{1−ε} = S/Q^{1−ε}` for `Q > 0`. -/
theorem ds_sum_ratio {N : ℕ} {ε Q : ℝ} {p : Fin N → ℝ} (hp : ∀ i, 0 < p i) (hQ : 0 < Q) :
    ∑ i, (p i / Q) ^ (1 - ε) = (∑ i, p i ^ (1 - ε)) / Q ^ (1 - ε) := by
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => Real.div_rpow (hp i).le hQ.le _

/-- `((pᵢ/Q)^{−ε}C)^{(ε−1)/ε} = (pᵢ/Q)^{1−ε}C^{(ε−1)/ε}`. -/
theorem ds_demand_rpow {ε Q C pi : ℝ} (hε : 1 < ε) (hpi : 0 < pi) (hQ : 0 < Q) (hC : 0 ≤ C) :
    dsDemand ε Q C pi ^ ((ε - 1) / ε) = (pi / Q) ^ (1 - ε) * C ^ ((ε - 1) / ε) := by
  have hr : 0 ≤ pi / Q := (div_pos hpi hQ).le
  rw [dsDemand, Real.mul_rpow (Real.rpow_nonneg hr _) hC, ← Real.rpow_mul hr]
  congr 2
  field_simp
  ring

/-- Acemoglu, equations (12.10)–(12.11), MS p. 461: with `N ≥ 1` positive prices, `P` from
(12.11) and `C > 0`, the demands `cᵢ = (pᵢ/P)^{−ε}C` satisfy (12.10) `(cᵢ/C)^{−1/ε} = pᵢ/P`,
reproduce the index (`dsIndex ε c = C`) and cost `Σ pᵢcᵢ = PC`, so the budget becomes
`PC + y ≤ m`. -/
theorem equation_12_10 {N : ℕ} {ε C : ℝ} {p : Fin N → ℝ} (hε : 1 < ε) (hN : 1 ≤ N)
    (hp : ∀ i, 0 < p i) (hC : 0 < C) :
    (∀ i, (dsDemand ε (priceIndex ε p) C (p i) / C) ^ (-1 / ε) = p i / priceIndex ε p) ∧
      dsIndex ε (fun i => dsDemand ε (priceIndex ε p) C (p i)) = C ∧
      ∑ i, p i * dsDemand ε (priceIndex ε p) C (p i) = priceIndex ε p * C := by
  obtain ⟨hS, hP, hPS⟩ := priceIndex_spec hε hN hp
  set P := priceIndex ε p with hPdef
  refine ⟨fun i => ?_, ?_, ?_⟩
  · have hr : 0 ≤ p i / P := (div_pos (hp i) hP).le
    rw [dsDemand, mul_div_assoc, div_self hC.ne', mul_one, ← Real.rpow_mul hr]
    rw [show -ε * (-1 / ε) = 1 by field_simp, Real.rpow_one]
  · rw [dsIndex, cesIndex]
    have : ∑ i, dsDemand ε P C (p i) ^ ((ε - 1) / ε) = C ^ ((ε - 1) / ε) := by
      rw [Finset.sum_congr rfl fun i _ => ds_demand_rpow hε (hp i) hP hC.le, ← Finset.sum_mul,
        ds_sum_ratio hp hP, ← hPS, div_self (Real.rpow_pos_of_pos hP _).ne', one_mul]
    rw [this, one_div, Real.rpow_rpow_inv hC.le (ds_rho_ne hε)]
  · have hterm : ∀ i, p i * dsDemand ε P C (p i) = P * C * (p i / P) ^ (1 - ε) := by
      intro i
      have hr : 0 < p i / P := div_pos (hp i) hP
      rw [dsDemand, show (1 - ε) = -ε + 1 by ring, Real.rpow_add_one hr.ne']
      field_simp
    rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum, ds_sum_ratio hp hP, ← hPS,
      div_self (Real.rpow_pos_of_pos hP _).ne', mul_one]

/-- Acemoglu, Exercise 12.10, MS p. 471: (12.10) with some index `Q > 0` (that is,
`(cᵢ/C)^{−1/ε} = pᵢ/Q` for all `i`, `cᵢ > 0`) together with the definition of `C` (12.8)
forces `Q` to be the ideal price index (12.11). -/
theorem exercise_12_10 {N : ℕ} {ε C Q : ℝ} {p c : Fin N → ℝ} (hε : 1 < ε) (hN : 1 ≤ N)
    (hp : ∀ i, 0 < p i) (hc : ∀ i, 0 < c i) (hC : 0 < C) (hQ : 0 < Q)
    (hfoc : ∀ i, (c i / C) ^ (-1 / ε) = p i / Q) (hCdef : C = dsIndex ε c) :
    Q = priceIndex ε p := by
  obtain ⟨hS, -, -⟩ := priceIndex_spec hε hN hp
  have hci : ∀ i, c i = dsDemand ε Q C (p i) := by
    intro i
    have h := hfoc i
    have hr : 0 ≤ c i / C := (div_pos (hc i) hC).le
    have : c i / C = (p i / Q) ^ (-ε) := by
      rw [← h, ← Real.rpow_mul hr, show -1 / ε * -ε = 1 by field_simp, Real.rpow_one]
    rw [dsDemand, ← this]
    field_simp
  have hsum : ∑ i, c i ^ ((ε - 1) / ε) = C ^ ((ε - 1) / ε) := by
    have h := hCdef
    rw [dsIndex, cesIndex, one_div] at h
    have hs0 : 0 ≤ ∑ i, c i ^ ((ε - 1) / ε) :=
      Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hc i).le _
    rw [h, Real.rpow_inv_rpow hs0 (ds_rho_ne hε)]
  have hCr : 0 < C ^ ((ε - 1) / ε) := Real.rpow_pos_of_pos hC _
  rw [Finset.sum_congr rfl fun i _ => by rw [hci i, ds_demand_rpow hε (hp i) hQ hC.le],
    ← Finset.sum_mul, ds_sum_ratio hp hQ] at hsum
  have h1 : (∑ i, p i ^ (1 - ε)) / Q ^ (1 - ε) = 1 := by
    have := mul_right_cancel₀ hCr.ne' (hsum.trans (one_mul _).symm)
    exact this
  have hQS : Q ^ (1 - ε) = ∑ i, p i ^ (1 - ε) := by
    have hQe : 0 < Q ^ (1 - ε) := Real.rpow_pos_of_pos hQ _
    field_simp at h1
    linarith
  rw [priceIndex, ← hQS, one_div, Real.rpow_rpow_inv hQ.le (by linarith)]

/-- Acemoglu, equation (12.11), MS p. 461: the ideal price index is the unit cost of the
index — the demand system of (12.10) costs `P` per unit of `C` (`equation_12_10`), and it is
the only index consistent with (12.10) (`exercise_12_10`). -/
theorem equation_12_11 {N : ℕ} {ε : ℝ} {p : Fin N → ℝ} (hε : 1 < ε) (hN : 1 ≤ N)
    (hp : ∀ i, 0 < p i) :
    ∑ i, p i * dsDemand ε (priceIndex ε p) 1 (p i) = priceIndex ε p ∧
      dsIndex ε (fun i => dsDemand ε (priceIndex ε p) 1 (p i)) = 1 := by
  obtain ⟨-, h2, h3⟩ := equation_12_10 (C := 1) hε hN hp one_pos
  exact ⟨by rw [h3, mul_one], h2⟩

/-! ### (12.13)–(12.14): the monopoly price (p. 462) -/

/-- For `x > 0`: `(x/P)^{−ε}C = (P^εC)x^{−(1/(1−ρ))}` with `ρ = (ε − 1)/ε`, Tirole's
constant-elasticity form. -/
theorem ds_demand_tirole {ε P C x : ℝ} (hε : 1 < ε) (hP : 0 < P) (hx : 0 < x) :
    dsDemand ε P C x = P ^ ε * C * x ^ (-(1 / (1 - (ε - 1) / ε))) := by
  have e : -(1 / (1 - (ε - 1) / ε)) = -ε := by field_simp; ring
  rw [e, dsDemand, Real.div_rpow hx.le hP.le, Real.rpow_neg hP.le, Real.rpow_neg hx.le]
  field_simp

/-- Acemoglu, equations (12.13)–(12.14), MS p. 462: taking `P > 0` and `C > 0` as given, the
profit `(pᵢ − ψ)(pᵢ/P)^{−ε}C` of variety `i` is maximised over `pᵢ > 0` at the constant markup
`pᵢ = εψ/(ε − 1)` and only there (Tirole's `eq_7_19`); the Lerner rule
`p(1 − 1/ε) = ψ` holds (Tirole's `claim_7_5_i`). -/
theorem equation_12_14 {ε P C ψ : ℝ} (hε : 1 < ε) (hP : 0 < P) (hC : 0 < C) (hψ : 0 < ψ) :
    0 < dsMarkupPrice ε ψ ∧
      (∀ p, 0 < p → (p - ψ) * dsDemand ε P C p ≤
        (dsMarkupPrice ε ψ - ψ) * dsDemand ε P C (dsMarkupPrice ε ψ)) ∧
      (∀ p₀, 0 < p₀ → (∀ p, 0 < p → (p - ψ) * dsDemand ε P C p ≤ (p₀ - ψ) * dsDemand ε P C p₀) →
        p₀ = dsMarkupPrice ε ψ) ∧
      dsMarkupPrice ε ψ * (1 - 1 / ε) = ψ := by
  have hρ0 : 0 < (ε - 1) / ε := div_pos (by linarith) (by linarith)
  have hρ1 : (ε - 1) / ε < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hk : 0 < P ^ ε * C := mul_pos (Real.rpow_pos_of_pos hP _) hC
  have hmk : ψ / ((ε - 1) / ε) = dsMarkupPrice ε ψ := by
    rw [dsMarkupPrice]; field_simp
  obtain ⟨⟨h0, hmax⟩, huniq⟩ := TIO.ProductDifferentiation.eq_7_19 hk hψ hρ0 hρ1
  rw [hmk] at h0 hmax huniq
  have hprof : ∀ x, 0 < x → TIO.Monopoly.priceProfit
      (fun x => P ^ ε * C * x ^ (-(1 / (1 - (ε - 1) / ε)))) (fun q => ψ * q) x =
        (x - ψ) * dsDemand ε P C x := by
    intro x hx
    rw [TIO.Monopoly.priceProfit, ds_demand_tirole hε hP hx]; ring
  refine ⟨h0, fun p hp => ?_, fun p₀ hp₀ hall => ?_, ?_⟩
  · have := hmax p hp
    rwa [hprof p hp, hprof _ h0] at this
  · apply huniq
    refine ⟨hp₀, fun p hp => ?_⟩
    rw [hprof p hp, hprof p₀ hp₀]
    exact hall p hp
  · have : ε - 1 ≠ 0 := by linarith
    rw [dsMarkupPrice]; field_simp

/-! ### (12.15) and profits (pp. 462–463) -/

/-- The symmetric identity behind (12.15) and the profit formulas: with every variety priced
at `p > 0`, `N > 0` varieties, `P = N^{−1/(ε−1)}p`, spending `E` on the varieties and
`C = E/P`, each variety sells `(p/P)^{−ε}C = E/(pN)`. -/
theorem ds_symmetric_demand {ε N p E : ℝ} (hε : 1 < ε) (hN : 0 < N) (hp : 0 < p) :
    dsDemand ε (N ^ (-1 / (ε - 1)) * p) (E / (N ^ (-1 / (ε - 1)) * p)) p = E / (p * N) := by
  have hNa : 0 < N ^ (-1 / (ε - 1)) := Real.rpow_pos_of_pos hN _
  have hε1 : ε - 1 ≠ 0 := by linarith
  have hratio : p / (N ^ (-1 / (ε - 1)) * p) = N ^ (1 / (ε - 1)) := by
    rw [mul_comm, ← div_div, div_self hp.ne', one_div, ← Real.rpow_neg hN.le]
    congr 1; ring
  rw [dsDemand, hratio, ← Real.rpow_mul hN.le]
  have e1 : N ^ (1 / (ε - 1) * -ε) = N ^ (-1 / (ε - 1)) / N := by
    rw [← Real.rpow_sub_one hN.ne']; congr 1; field_simp; ring
  rw [e1]
  field_simp

/-- Acemoglu, equation (12.15), MS p. 462: with `N ≥ 1` varieties all priced at `p > 0`,
`P = N^{−1/(ε−1)}p`; at the markup price, `P = N^{−1/(ε−1)}εψ/(ε − 1)`. -/
theorem equation_12_15 {N : ℕ} {ε p : ℝ} (hε : 1 < ε) (hN : 1 ≤ N) (hp : 0 < p) :
    priceIndex ε (fun _ : Fin N => p) = (N : ℝ) ^ (-1 / (ε - 1)) * p := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hε1 : ε - 1 ≠ 0 := by linarith
  have hε2 : 1 - ε ≠ 0 := by linarith
  rw [priceIndex, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.mul_rpow hNr.le (Real.rpow_nonneg hp.le _), one_div,
    Real.rpow_rpow_inv hp.le (by linarith)]
  congr 2
  field_simp
  ring

/-- Acemoglu, §12.4.1, MS pp. 462–463, profits at the symmetric markup equilibrium, `N > 0`
varieties (`N` real), `P = N^{−1/(ε−1)}εψ/(ε − 1)`, spending `E = m − g(P, m)` and
`C = E/P` (12.12): `π = N^{−ε/(ε−1)}Cψ/(ε − 1) = E/(εN)` and
`C = N^{1/(ε−1)}(ε − 1)E/(εψ)`. -/
theorem claim_12_4_1_profit {ε ψ N E : ℝ} (hε : 1 < ε) (hψ : 0 < ψ) (hN : 0 < N) :
    let P := N ^ (-1 / (ε - 1)) * dsMarkupPrice ε ψ
    (dsMarkupPrice ε ψ - ψ) * dsDemand ε P (E / P) (dsMarkupPrice ε ψ) =
        N ^ (-ε / (ε - 1)) * (E / P) * ψ / (ε - 1) ∧
      (dsMarkupPrice ε ψ - ψ) * dsDemand ε P (E / P) (dsMarkupPrice ε ψ) = E / (ε * N) ∧
      E / P = N ^ (1 / (ε - 1)) * ((ε - 1) / (ε * ψ) * E) := by
  intro P
  have hpm : 0 < dsMarkupPrice ε ψ := by
    rw [dsMarkupPrice]; have : 0 < ε - 1 := by linarith
    positivity
  have hd := ds_symmetric_demand (E := E) hε hN hpm
  have hε1 : ε - 1 ≠ 0 := by linarith
  have hNa : 0 < N ^ (-1 / (ε - 1)) := Real.rpow_pos_of_pos hN _
  have e1 : N ^ (-ε / (ε - 1)) = N ^ (-1 / (ε - 1)) / N := by
    rw [← Real.rpow_sub_one hN.ne']; congr 1; field_simp; ring
  have e2 : N ^ (1 / (ε - 1)) = (N ^ (-1 / (ε - 1)))⁻¹ := by
    rw [← Real.rpow_neg hN.le]; congr 1; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hd, e1]; simp only [P, dsMarkupPrice]; field_simp; ring
  · rw [hd]; simp only [dsMarkupPrice]; field_simp; ring
  · rw [e2]; simp only [P, dsMarkupPrice]; field_simp

/-! ### Exercise 12.12: profits and the number of varieties (pp. 463, 471) -/

/-- Acemoglu, Exercise 12.12, MS p. 471 (the printed `v(·)` is the `g(·, m)` of (12.12)): with
`P(N) = N^{−1/(ε−1)}εψ/(ε − 1)` and `π(N) = (m − G(P(N)))/(εN)`, if `G = g(·, m)` is
differentiable at `P(N)` with derivative `G′`, then
`π′(N) = [G′P(N)/(ε − 1) − (m − G(P(N)))]/(εN²)`, so profits rise with `N` iff
`P g_P(P, m) > (ε − 1)(m − g(P, m))`. -/
theorem exercise_12_12 {ε ψ m N G' : ℝ} {G : ℝ → ℝ} (hε : 1 < ε) (hN : 0 < N)
    (hG : HasDerivAt G G' (N ^ (-1 / (ε - 1)) * dsMarkupPrice ε ψ)) :
    let P := N ^ (-1 / (ε - 1)) * dsMarkupPrice ε ψ
    HasDerivAt (fun N' => (m - G (N' ^ (-1 / (ε - 1)) * dsMarkupPrice ε ψ)) / (ε * N'))
        ((G' * P / (ε - 1) - (m - G P)) / (ε * N ^ 2)) N ∧
      (0 < (G' * P / (ε - 1) - (m - G P)) / (ε * N ^ 2) ↔ (ε - 1) * (m - G P) < P * G') := by
  intro P
  have hε1 : 0 < ε - 1 := by linarith
  have hPd : HasDerivAt (fun N' => N' ^ (-1 / (ε - 1)) * dsMarkupPrice ε ψ)
      (-P / ((ε - 1) * N)) N := by
    have h := (Real.hasDerivAt_rpow_const (p := -1 / (ε - 1)) (Or.inl hN.ne')).mul_const
      (dsMarkupPrice ε ψ)
    convert h using 1
    simp only [P]
    rw [Real.rpow_sub_one hN.ne']
    field_simp
  have hnum := (hG.comp N hPd).const_sub m
  have hden : HasDerivAt (fun N' => ε * N') ε N := by simpa using (hasDerivAt_id N).const_mul ε
  have hq := hnum.div hden (by positivity)
  refine ⟨hq.congr_deriv ?_, ?_⟩
  · simp only [Function.comp, P]
    field_simp
  · rw [div_pos_iff_of_pos_right (by positivity), sub_pos, lt_div_iff₀ hε1]
    constructor <;> intro h <;> linarith

/-- Exercise 12.12, profits rising with `N`: `ε = 2`, `ψ = 1/2`, `m = 2`, `g(P, m) = P²` (the
`U = C + v(y)` household of Exercise 12.13 with `α = 1/2`): at `N = 1`, `P = 1` and
`π′(1) = 1/2 > 0`. -/
theorem exercise_12_12_rising :
    HasDerivAt (fun N' : ℝ => (2 - (N' ^ (-1 / ((2 : ℝ) - 1)) * dsMarkupPrice 2 (1 / 2)) ^ 2) /
      (2 * N')) (1 / 2) 1 := by
  have hP : (1 : ℝ) ^ (-1 / ((2 : ℝ) - 1)) * dsMarkupPrice 2 (1 / 2) = 1 := by
    rw [Real.one_rpow, dsMarkupPrice]; norm_num
  have hG : HasDerivAt (fun P : ℝ => P ^ 2) 2 ((1 : ℝ) ^ (-1 / ((2 : ℝ) - 1)) *
      dsMarkupPrice 2 (1 / 2)) := by
    rw [hP]; simpa using hasDerivAt_pow 2 (1 : ℝ)
  have h := (exercise_12_12 (m := 2) (G := fun P => P ^ 2) (by norm_num) one_pos hG).1
  rw [hP] at h
  convert h using 1
  norm_num

/-- Exercise 12.12, profits falling with `N`: if `g` does not depend on `P` (`G′ = 0`) and
spending `m − g` is positive, `π′(N) < 0`. -/
theorem exercise_12_12_falling {ε ψ m N g0 : ℝ} (hε : 1 < ε) (hN : 0 < N) (hE : g0 < m) :
    HasDerivAt (fun N' => (m - g0) / (ε * N')) (-(m - g0) / (ε * N ^ 2)) N ∧
      -(m - g0) / (ε * N ^ 2) < 0 := by
  have hG : HasDerivAt (fun _ : ℝ => g0) 0 (N ^ (-1 / (ε - 1)) * dsMarkupPrice ε ψ) :=
    hasDerivAt_const _ _
  have h := (exercise_12_12 (m := m) hε hN hG).1
  refine ⟨?_, ?_⟩
  · convert h using 1; ring
  · apply div_neg_of_neg_of_pos (by linarith); have : 0 < ε := by linarith
    positivity

/-! ### Exercise 12.11: the own-price effect on the price index (pp. 462, 471) -/

/-- Variety `i`'s own-price version of the price index: `P(x) = (x^{1−ε} + K)^{1/(1−ε)}`, with
`K = Σ_{j≠i} pⱼ^{1−ε}`. -/
noncomputable def ownIndex (ε K x : ℝ) : ℝ := (x ^ (1 - ε) + K) ^ (1 / (1 - ε))

/-- Variety `i`'s expenditure share `s(x) = x^{1−ε}/(x^{1−ε} + K)`. -/
noncomputable def ownShare (ε K x : ℝ) : ℝ := x ^ (1 - ε) / (x ^ (1 - ε) + K)

/-- Acemoglu, Exercise 12.11, MS p. 471, the own effect on the index: `∂P/∂pᵢ = P sᵢ/pᵢ`
(equivalently `(pᵢ/P)^{−ε}`), and `∂sᵢ/∂pᵢ = (1 − ε)sᵢ(1 − sᵢ)/pᵢ`. -/
theorem exercise_12_11_index {ε K x : ℝ} (hε : 1 < ε) (hK : 0 ≤ K) (hx : 0 < x) :
    HasDerivAt (ownIndex ε K) (ownIndex ε K x * ownShare ε K x / x) x ∧
      HasDerivAt (ownShare ε K) ((1 - ε) * ownShare ε K x * (1 - ownShare ε K x) / x) x := by
  have hxe : 0 < x ^ (1 - ε) := Real.rpow_pos_of_pos hx _
  have hS : 0 < x ^ (1 - ε) + K := by linarith
  have hf : HasDerivAt (fun y => y ^ (1 - ε) + K) ((1 - ε) * x ^ (1 - ε - 1)) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).add_const K
  have hxm : x ^ (1 - ε - 1) = x ^ (1 - ε) / x := Real.rpow_sub_one hx.ne' _
  refine ⟨?_, ?_⟩
  · have h := hf.rpow_const (p := 1 / (1 - ε)) (Or.inl hS.ne')
    refine h.congr_deriv ?_
    rw [hxm, Real.rpow_sub_one hS.ne', ownIndex, ownShare]
    have : (1 : ℝ) - ε ≠ 0 := by linarith
    field_simp
  · have hg : HasDerivAt (fun y => y ^ (1 - ε)) ((1 - ε) * x ^ (1 - ε - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    have h := hg.div hf hS.ne'
    refine h.congr_deriv ?_
    rw [hxm, ownShare]
    field_simp

/-- Acemoglu, Exercise 12.11, MS p. 471, the first-order condition with the own effect on `P`
and on spending: variety `i` sells `sᵢE(P)/pᵢ` (its share of spending `E(P) = m − g(P, m)`),
so its profit is `π(x) = (x − ψ)s(x)E(P(x))/x`. If `x > 0` is a local maximum, `E(P(x)) > 0` and
`E` has derivative `E′` at `P(x)`, then with `s = s(x)` and `ζ = E′P(x)/E(P(x))`,
`x·B = ψ(1 + B)` where `B = (ε − 1)(1 − s) − ζs`. At a symmetric point with `N` varieties,
`s = 1/N`. -/
theorem exercise_12_11_foc {ε K x ψ E' : ℝ} {E : ℝ → ℝ} (hε : 1 < ε) (hK : 0 ≤ K) (hx : 0 < x)
    (hE : HasDerivAt E E' (ownIndex ε K x)) (hEpos : 0 < E (ownIndex ε K x))
    (hmax : IsLocalMax (fun y => (y - ψ) * (ownShare ε K y * E (ownIndex ε K y) / y)) x) :
    let s := ownShare ε K x
    let ζ := E' * ownIndex ε K x / E (ownIndex ε K x)
    x * ((ε - 1) * (1 - s) - ζ * s) = ψ * (1 + ((ε - 1) * (1 - s) - ζ * s)) := by
  intro s ζ
  obtain ⟨hP, hs⟩ := exercise_12_11_index hε hK hx
  have hxe : 0 < x ^ (1 - ε) := Real.rpow_pos_of_pos hx _
  have hPpos : 0 < ownIndex ε K x := Real.rpow_pos_of_pos (by linarith) _
  have hspos : 0 < ownShare ε K x := div_pos hxe (by linarith)
  have hEP := hE.comp x hP
  have hq := (hs.mul hEP).div (hasDerivAt_id x) hx.ne'
  have hπ := ((hasDerivAt_id x).sub_const ψ).mul hq
  have h0 := hmax.hasDerivAt_eq_zero hπ
  simp only [Pi.mul_apply, Pi.div_apply, Function.comp_apply, id] at h0
  simp only [s, ζ]
  generalize ownShare ε K x = S at h0 hspos ⊢
  generalize E (ownIndex ε K x) = e at h0 hEpos ⊢
  generalize ownIndex ε K x = Q at h0 hPpos ⊢
  have h0' : S * e * ψ - (x - ψ) * (ε - 1) * S * (1 - S) * e + (x - ψ) * S ^ 2 * E' * Q = 0 := by
    field_simp at h0
    linear_combination h0
  have hdiv : E' * Q / e * e = E' * Q := div_mul_cancel₀ _ hEpos.ne'
  have key : S * e * (x * ((ε - 1) * (1 - S) - E' * Q / e * S) -
      ψ * (1 + ((ε - 1) * (1 - S) - E' * Q / e * S))) = 0 := by
    linear_combination -h0' - (x - ψ) * S ^ 2 * hdiv
  have hse : S * e ≠ 0 := by positivity
  have := (mul_eq_zero.1 key).resolve_left hse
  linarith

/-- At a symmetric point (`N ≥ 1` varieties at the common price `p`, so
`K = (N − 1)p^{1−ε}`) the own share is `1/N`. -/
theorem exercise_12_11_symmetric_share {ε p : ℝ} {N : ℕ} (hp : 0 < p) (hN : 1 ≤ N) :
    ownShare ε ((N - 1 : ℝ) * p ^ (1 - ε)) p = 1 / N := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpe : 0 < p ^ (1 - ε) := Real.rpow_pos_of_pos hp _
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have e : p ^ (1 - ε) + (N - 1 : ℝ) * p ^ (1 - ε) = N * p ^ (1 - ε) := by ring
  rw [ownShare, e, div_mul_eq_div_div_swap, div_self hpe.ne']

/-- Acemoglu, Exercise 12.11, MS p. 471, the limit: at the symmetric point the first-order
condition gives `p_N = ψ(1 + B_N)/B_N` with `B_N = (ε − 1)(1 − 1/N) − ζ_N/N`; for bounded
spending elasticities `ζ_N`, `p_N → εψ/(ε − 1)`, the constant markup (12.14). -/
theorem exercise_12_11_limit {ε ψ M : ℝ} {ζ : ℕ → ℝ} (hε : 1 < ε) (hζ : ∀ n, |ζ n| ≤ M) :
    Tendsto (fun n : ℕ => ψ * (1 + ((ε - 1) * (1 - 1 / (n : ℝ)) - ζ n / n)) /
        ((ε - 1) * (1 - 1 / (n : ℝ)) - ζ n / n)) atTop (𝓝 (dsMarkupPrice ε ψ)) := by
  have h1 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have h2 : Tendsto (fun n : ℕ => ζ n / n) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n : ℕ => M * (1 / (n : ℝ)))
    · intro n
      rw [Real.norm_eq_abs, abs_div, Nat.abs_cast, mul_one_div]
      exact div_le_div_of_nonneg_right (hζ n) (Nat.cast_nonneg n)
    · simpa using h1.const_mul M
  have hB : Tendsto (fun n : ℕ => (ε - 1) * (1 - 1 / (n : ℝ)) - ζ n / n) atTop
      (𝓝 (ε - 1)) := by
    have := (((tendsto_const_nhds (x := (1 : ℝ))).sub h1).const_mul (ε - 1)).sub h2
    simpa using this
  have hlim := ((hB.const_add 1).const_mul ψ).div hB (by linarith)
  convert hlim using 2
  rw [dsMarkupPrice]
  have : ε - 1 ≠ 0 := by linarith
  field_simp
  ring

end Acemoglu.TechnologicalChange

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # A continuum of varieties, free entry and limit prices (Acemoglu §12.4.2, §12.4.4)

Acemoglu, *Introduction to Modern Economic Growth*, §12.4.2 and §12.4.4, MS pp. 463–466, with
Exercise 12.13 (MS p. 471).

* **Continuum** (p. 463): with a constant price on `[0, N]`,
  `P = (∫₀ᴺ p^{1−ε})^{1/(1−ε)} = N^{−1/(ε−1)}p` (`claim_12_4_2_index`); the CES index of an
  equal split of `C̄` is `N^{1/(ε−1)}C̄` (`claim_12_4_2_love_of_variety`); a single variety's price
  does not affect `P` (`claim_12_4_2_negligible`).
* **Profits and (12.16)** (p. 464): `π = (m − g)/(εN)` (`claim_12_4_2_profit`); the printed
  `π = ψ(m − g)/(εN)` is wrong (`claim_12_4_2_profit_printed_false`); the free-entry condition
  is `(m − g(N^{−1/(ε−1)}εψ/(ε − 1), m))/(εN) = μ` (`equation_12_16`), not the printed one with
  the extra `ψ` (`equation_12_16_printed_false`).
* **Limit prices** (pp. 465–466): against a fringe with unit cost `γψ`, `γ > 1`, the monopoly
  price is unconstrained iff `γ ≥ ε/(ε − 1)` (`claim_12_4_4_unconstrained`), otherwise the
  firm charges `γψ` (`claim_12_4_4_limit`); profits are `(γ − 1)(m − g)/(γN)` with
  `P = N^{−1/(ε−1)}γψ` and the corrected entry condition (`claim_12_4_4_entry`); the printed
  entry condition is wrong (`claim_12_4_4_entry_printed_false`).
* **Exercise 12.13** with `U = C + v(y)` (the printed `Cv + (y)`), `v(y) = y^{1−α}/(1 − α)`: the
  household's `g(P, m) = P^{1/α}` (`exercise_12_13_household`); the planner controlling prices
  chooses the equilibrium firm scale `ψc = (ε − 1)μ` and `N^{1/(ε−1)}(m − εμN)^α = ψ`
  (`exercise_12_13_1`); the free-entry equilibrium has the same scale and
  `N^{1/(ε−1)}(m − εμN)^α = εψ/(ε − 1)` (`exercise_12_13_3`).
-/

namespace Acemoglu.TechnologicalChange

open Set Filter Topology MeasureTheory

/-! ### A continuum of varieties (p. 463) -/

/-- The ideal price index over a continuum `[0, N]` of varieties with prices `p(i)`. -/
noncomputable def contPriceIndex (ε N : ℝ) (p : ℝ → ℝ) : ℝ :=
  (∫ i in (0 : ℝ)..N, p i ^ (1 - ε)) ^ (1 / (1 - ε))

/-- The CES index over a continuum `[0, N]` of varieties with consumption `c(i)`. -/
noncomputable def contIndex (ε N : ℝ) (c : ℝ → ℝ) : ℝ :=
  (∫ i in (0 : ℝ)..N, c i ^ ((ε - 1) / ε)) ^ (ε / (ε - 1))

/-- Acemoglu, §12.4.2, MS p. 463: with every variety in `[0, N]` priced at `p > 0`,
`P = N^{−1/(ε−1)}p`, as in (12.15). -/
theorem claim_12_4_2_index {ε N p : ℝ} (hε : 1 < ε) (hN : 0 < N) (hp : 0 < p) :
    contPriceIndex ε N (fun _ => p) = N ^ (-1 / (ε - 1)) * p := by
  have hε1 : ε - 1 ≠ 0 := by linarith
  have hε2 : 1 - ε ≠ 0 := by linarith
  rw [contPriceIndex, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    Real.mul_rpow hN.le (Real.rpow_nonneg hp.le _), one_div,
    Real.rpow_rpow_inv hp.le hε2]
  congr 2
  field_simp
  ring

/-- Acemoglu, §12.4.2, MS p. 463 (love of variety with a continuum): spreading `C̄ > 0` evenly
over `[0, N]` gives `C = N^{1/(ε−1)}C̄`. -/
theorem claim_12_4_2_love_of_variety {ε N Cbar : ℝ} (hε : 1 < ε) (hN : 0 < N) (hC : 0 < Cbar) :
    contIndex ε N (fun _ => Cbar / N) = N ^ (1 / (ε - 1)) * Cbar := by
  have hε1 : ε - 1 ≠ 0 := by linarith
  have hε0 : ε ≠ 0 := by linarith
  have hq : 0 < Cbar / N := div_pos hC hN
  rw [contIndex, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    Real.mul_rpow hN.le (Real.rpow_nonneg hq.le _), ← Real.rpow_mul hq.le]
  rw [show (ε - 1) / ε * (ε / (ε - 1)) = 1 by field_simp, Real.rpow_one]
  have e : ε / (ε - 1) = 1 / (ε - 1) + 1 := by field_simp; ring
  rw [e, Real.rpow_add_one hN.ne']
  field_simp

/-- Acemoglu, §12.4.2, MS p. 464: "the supplier of each variety is infinitesimal" — changing the
price of one variety `i` leaves the price index unchanged. -/
theorem claim_12_4_2_negligible (ε N : ℝ) (p : ℝ → ℝ) (i x : ℝ) :
    contPriceIndex ε N (Function.update p i x) = contPriceIndex ε N p := by
  unfold contPriceIndex
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [Measure.ae_ne volume i] with t ht _
  rw [Function.update_of_ne ht]

/-- Acemoglu, §12.4.2, MS p. 464: each firm's profit with a continuum of varieties at the
markup price, `C = (m − g)/P` and `P = N^{−1/(ε−1)}εψ/(ε − 1)`: `π = (m − g)/(εN)` (the same
algebra as `claim_12_4_1_profit`; `E = m − g(P, m)`). -/
theorem claim_12_4_2_profit {ε ψ N E : ℝ} (hε : 1 < ε) (hψ : 0 < ψ) (hN : 0 < N) :
    (dsMarkupPrice ε ψ - ψ) * dsDemand ε (N ^ (-1 / (ε - 1)) * dsMarkupPrice ε ψ)
        (E / (N ^ (-1 / (ε - 1)) * dsMarkupPrice ε ψ)) (dsMarkupPrice ε ψ) = E / (ε * N) :=
  (claim_12_4_1_profit (E := E) hε hψ hN).2.1

/-- Acemoglu, §12.4.2, MS p. 464, false as printed: the continuum profit is not
`ψ(m − g)/(εN)`. With `ε = 2`, `ψ = 2`, `N = 1`, `m − g = 1`: `π = 1/2`, the printed formula
gives `1`. -/
theorem claim_12_4_2_profit_printed_false :
    ¬ ∀ ε ψ N E : ℝ, 1 < ε → 0 < ψ → 0 < N →
      (dsMarkupPrice ε ψ - ψ) * dsDemand ε (N ^ (-1 / (ε - 1)) * dsMarkupPrice ε ψ)
        (E / (N ^ (-1 / (ε - 1)) * dsMarkupPrice ε ψ)) (dsMarkupPrice ε ψ) =
          ψ * E / (ε * N) := by
  intro h
  have h1 := h 2 2 1 1 (by norm_num) (by norm_num) one_pos
  rw [claim_12_4_2_profit (by norm_num) (by norm_num) one_pos] at h1
  norm_num at h1

/-- Acemoglu, equation (12.16), MS p. 464, corrected: with free entry at fixed cost `μ`, the
zero-profit condition is `(m − g(N^{−1/(ε−1)}εψ/(ε − 1), m))/(εN) = μ`. -/
theorem equation_12_16 {ε ψ N μ m : ℝ} {g : ℝ → ℝ → ℝ} (hε : 1 < ε) (hψ : 0 < ψ) (hN : 0 < N) :
    let P := N ^ (-1 / (ε - 1)) * dsMarkupPrice ε ψ
    ((dsMarkupPrice ε ψ - ψ) * dsDemand ε P ((m - g P m) / P) (dsMarkupPrice ε ψ) = μ ↔
      (m - g P m) / (ε * N) = μ) := by
  intro P
  rw [claim_12_4_2_profit hε hψ hN]

/-- Acemoglu, equation (12.16), MS p. 464, false as printed: the printed condition
`ψ(m − g)/(εN) = μ` differs from the zero-profit condition. With `g ≡ 0`, `m = 1`, `ε = 2`,
`ψ = 2`, `μ = 1/2`, profits are zero at `N = 1`, where the printed condition fails. -/
theorem equation_12_16_printed_false :
    (dsMarkupPrice 2 2 - 2) * dsDemand 2 ((1 : ℝ) ^ (-1 / ((2 : ℝ) - 1)) * dsMarkupPrice 2 2)
        ((1 - 0) / ((1 : ℝ) ^ (-1 / ((2 : ℝ) - 1)) * dsMarkupPrice 2 2)) (dsMarkupPrice 2 2) =
        1 / 2 ∧
      ¬ (2 * (1 - 0) / (2 * 1) : ℝ) = 1 / 2 := by
  refine ⟨?_, by norm_num⟩
  rw [claim_12_4_2_profit (by norm_num) (by norm_num) one_pos]
  norm_num

/-! ### Limit prices with a competitive fringe (pp. 465–466) -/

/-- A monopolist's profit when a fringe can supply the same variety at unit cost `γψ`
(Bertrand within the variety, ties to the monopolist): it sells the demand `(p/P)^{−ε}C` only if
`p ≤ γψ`. -/
noncomputable def fringeProfit (ε P C ψ γ p : ℝ) : ℝ :=
  (p - ψ) * (if p ≤ γ * ψ then dsDemand ε P C p else 0)

/-- The iso-elastic profit `(p − ψ)p^{−ε}` is strictly increasing on `[ψ, εψ/(ε − 1)]`. -/
theorem ds_profit_strictMonoOn {ε ψ : ℝ} (hε : 1 < ε) (hψ : 0 < ψ) :
    StrictMonoOn (fun p => (p - ψ) * p ^ (-ε)) (Icc ψ (dsMarkupPrice ε ψ)) := by
  have hd : ∀ x, 0 < x → HasDerivAt (fun p => (p - ψ) * p ^ (-ε))
      (1 * x ^ (-ε) + (x - ψ) * (-ε * x ^ (-ε - 1))) x := fun x hx =>
    ((hasDerivAt_id x).sub_const ψ).mul (Real.hasDerivAt_rpow_const (Or.inl hx.ne'))
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · intro x hx
    exact (hd x (by linarith [hx.1])).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    rw [(hd x hx0).deriv]
    have e : x ^ (-ε) = x ^ (-ε - 1) * x := by
      rw [← Real.rpow_add_one hx0.ne']; ring_nf
    rw [e]
    have hpos : 0 < x ^ (-ε - 1) := Real.rpow_pos_of_pos hx0 _
    have hlt : (ε - 1) * x < ε * ψ := by
      have := hx.2
      rw [dsMarkupPrice, div_mul_eq_mul_div, lt_div_iff₀ (by linarith)] at this
      linarith
    nlinarith

/-- `(p/P)^{−ε}C = P^εC·p^{−ε}` for `p, P > 0`. -/
theorem ds_demand_eq {ε P C p : ℝ} (hP : 0 < P) (hp : 0 < p) :
    dsDemand ε P C p = P ^ ε * C * p ^ (-ε) := by
  rw [dsDemand, Real.div_rpow hp.le hP.le, Real.rpow_neg hP.le, Real.rpow_neg hp.le]
  field_simp

/-- Acemoglu, §12.4.4, MS p. 465, the unconstrained case: if `γ ≥ ε/(ε − 1)`, the monopoly
price `εψ/(ε − 1)` is at most `γψ` (so the fringe cannot profitably produce, `pᴹ − γψ ≤ 0`) and
it maximises the monopolist's profit against the fringe over all `p > 0`. -/
theorem claim_12_4_4_unconstrained {ε P C ψ γ : ℝ} (hε : 1 < ε) (hP : 0 < P) (hC : 0 < C)
    (hψ : 0 < ψ) (hγ : ε / (ε - 1) ≤ γ) :
    dsMarkupPrice ε ψ - γ * ψ ≤ 0 ∧
      ∀ p, 0 < p → fringeProfit ε P C ψ γ p ≤ fringeProfit ε P C ψ γ (dsMarkupPrice ε ψ) := by
  have hle : dsMarkupPrice ε ψ ≤ γ * ψ := by
    rw [dsMarkupPrice]; exact mul_le_mul_of_nonneg_right hγ hψ.le
  obtain ⟨-, hmax, -, -⟩ := equation_12_14 hε hP hC hψ
  refine ⟨by linarith, fun p hp => ?_⟩
  unfold fringeProfit
  simp only [hle, ↓reduceIte]
  split_ifs
  · exact hmax p hp
  · rw [mul_zero]
    have := hmax ψ hψ
    rw [sub_self, zero_mul] at this
    exact this

/-- Acemoglu, §12.4.4, MS pp. 465–466, the limit price: if `1 < γ < ε/(ε − 1)`, then
`γψ < εψ/(ε − 1)` and `p = γψ` maximises the monopolist's profit against the fringe over all
`p > 0`. -/
theorem claim_12_4_4_limit {ε P C ψ γ : ℝ} (hε : 1 < ε) (hP : 0 < P) (hC : 0 < C) (hψ : 0 < ψ)
    (hγ1 : 1 < γ) (hγ : γ < ε / (ε - 1)) :
    γ * ψ < dsMarkupPrice ε ψ ∧
      ∀ p, 0 < p → fringeProfit ε P C ψ γ p ≤ fringeProfit ε P C ψ γ (γ * ψ) := by
  have hlt : γ * ψ < dsMarkupPrice ε ψ := by
    rw [dsMarkupPrice]; exact mul_lt_mul_of_pos_right hγ hψ
  have hk : 0 < P ^ ε * C := mul_pos (Real.rpow_pos_of_pos hP _) hC
  have hγψ : ψ < γ * ψ := by nlinarith
  have hv0 : fringeProfit ε P C ψ γ (γ * ψ) = (γ * ψ - ψ) * dsDemand ε P C (γ * ψ) := by
    unfold fringeProfit; simp only [le_refl, ↓reduceIte]
  have hγψ0 : 0 < γ * ψ := by linarith
  have hval : (γ * ψ - ψ) * dsDemand ε P C (γ * ψ) =
      P ^ ε * C * ((γ * ψ - ψ) * (γ * ψ) ^ (-ε)) := by
    rw [ds_demand_eq hP hγψ0]; ring
  have hposv : 0 < (γ * ψ - ψ) * dsDemand ε P C (γ * ψ) := by
    rw [hval]
    have : 0 < (γ * ψ) ^ (-ε) := Real.rpow_pos_of_pos hγψ0 _
    have : 0 < γ * ψ - ψ := by linarith
    positivity
  refine ⟨hlt, fun p hp => ?_⟩
  rw [hv0]
  unfold fringeProfit
  split_ifs with h
  · rcases le_or_gt p ψ with h1 | h1
    · have : (p - ψ) * dsDemand ε P C p ≤ 0 := by
        rw [ds_demand_eq hP hp]
        have : 0 ≤ P ^ ε * C * p ^ (-ε) := by
          have := Real.rpow_pos_of_pos hp (-ε); positivity
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) this
      linarith
    · rw [ds_demand_eq hP hp, hval]
      have hm := (ds_profit_strictMonoOn hε hψ).monotoneOn ⟨h1.le, by linarith⟩
        ⟨hγψ.le, hlt.le⟩ h
      have : (p - ψ) * (P ^ ε * C * p ^ (-ε)) = P ^ ε * C * ((p - ψ) * p ^ (-ε)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hm hk.le
  · rw [mul_zero]; exact hposv.le

/-- Acemoglu, §12.4.4, MS p. 466, profits and free entry under limit pricing: with every
variety priced at `γψ`, `P = N^{−1/(ε−1)}γψ`, spending `E = m − g(P, m)` and `C = E/P`, each firm
earns `π = (γ − 1)E/(γN)`; the entry condition is `(γ − 1)(m − g(N^{−1/(ε−1)}γψ, m))/(γN) = μ`. -/
theorem claim_12_4_4_entry {ε ψ γ N μ m : ℝ} {g : ℝ → ℝ → ℝ} (hε : 1 < ε) (hψ : 0 < ψ)
    (hγ : 1 < γ) (hN : 0 < N) :
    let P := N ^ (-1 / (ε - 1)) * (γ * ψ)
    (γ * ψ - ψ) * dsDemand ε P ((m - g P m) / P) (γ * ψ) = (γ - 1) * (m - g P m) / (γ * N) ∧
      ((γ * ψ - ψ) * dsDemand ε P ((m - g P m) / P) (γ * ψ) = μ ↔
        (γ - 1) * (m - g P m) / (γ * N) = μ) := by
  intro P
  have hp : 0 < γ * ψ := by nlinarith
  have h : (γ * ψ - ψ) * dsDemand ε P ((m - g P m) / P) (γ * ψ) =
      (γ - 1) * (m - g P m) / (γ * N) := by
    simp only [P]
    rw [ds_symmetric_demand hε hN hp]
    field_simp
  exact ⟨h, by rw [h]⟩

/-- Acemoglu, §12.4.4, MS p. 466, false as printed: the entry condition
`N^{−ε/(ε−1)}γψ(m − g(N^{−1/(ε−1)}εψ/(ε − 1))) = μ` is not the zero-profit condition. With
`g ≡ 0`, `m = 1`, `ε = 2`, `γ = 3/2`, `ψ = 1`, `μ = 1/3`, profits are zero at `N = 1`, where
the printed left side is `3/2`. -/
theorem claim_12_4_4_entry_printed_false :
    (3 / 2 * 1 - 1) * dsDemand 2 ((1 : ℝ) ^ (-1 / ((2 : ℝ) - 1)) * (3 / 2 * 1))
        ((1 - 0) / ((1 : ℝ) ^ (-1 / ((2 : ℝ) - 1)) * (3 / 2 * 1))) (3 / 2 * 1) = 1 / 3 ∧
      (1 : ℝ) ^ (-(2 : ℝ) / ((2 : ℝ) - 1)) * (3 / 2 * 1) * (1 - 0) ≠ 1 / 3 := by
  obtain ⟨h, -⟩ := claim_12_4_4_entry (ε := 2) (ψ := 1) (γ := 3 / 2) (N := 1) (μ := 1 / 3)
    (m := 1) (g := fun _ _ => 0) (by norm_num) one_pos (by norm_num) one_pos
  refine ⟨?_, ?_⟩
  · rw [h]; norm_num
  · rw [Real.one_rpow]; norm_num

/-! ### Exercise 12.13 (p. 471) -/

/-- The utility `v(y) = y^{1−α}/(1 − α)` of Exercise 12.13. -/
noncomputable def ex13v (α y : ℝ) : ℝ := y ^ (1 - α) / (1 - α)

/-- `v` lies below its tangent: `v(y) ≤ v(y*) + y*^{−α}(y − y*)` for `y ≥ 0`, `y* > 0`,
`0 < α < 1` (Bernoulli's inequality). -/
theorem ex13v_tangent {α y ys : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hy : 0 ≤ y) (hys : 0 < ys) :
    ex13v α y ≤ ex13v α ys + ys ^ (-α) * (y - ys) := by
  have hb := rpow_one_add_le_one_add_mul_self (s := y / ys - 1) (p := 1 - α)
    (by have := div_nonneg hy hys.le; linarith) (by linarith) (by linarith)
  rw [add_sub_cancel] at hb
  have hys' : 0 < ys ^ (1 - α) := Real.rpow_pos_of_pos hys _
  have hy' : y ^ (1 - α) = ys ^ (1 - α) * (y / ys) ^ (1 - α) := by
    rw [← Real.mul_rpow hys.le (div_nonneg hy hys.le), mul_div_cancel₀ _ hys.ne']
  have hm : ys ^ (-α) = ys ^ (1 - α) / ys := by
    rw [← Real.rpow_sub_one hys.ne']; ring_nf
  unfold ex13v
  rw [hy', hm]
  have h1α : 0 < 1 - α := by linarith
  rw [div_add' _ _ _ h1α.ne', div_le_div_iff_of_pos_right h1α]
  have := mul_le_mul_of_nonneg_left hb hys'.le
  have e : ys ^ (1 - α) * (1 + (1 - α) * (y / ys - 1)) =
      ys ^ (1 - α) + (1 - α) * (ys ^ (1 - α) / ys * (y - ys)) := by
    field_simp
  linarith

/-- Acemoglu, Exercise 12.13, MS p. 471, the household (with `U = C + v(y)`, the misprinted
`Cv + (y)`): for `P > 0`, `0 < α < 1`, the choice `y = P^{1/α}` maximises
`(m − y)/P + v(y)` over all `y ≥ 0`, so `g(P, m) = P^{1/α}` in (12.12) (when `P^{1/α} < m`), and
`v′(y) = y^{−α} = 1/P` there. -/
theorem exercise_12_13_household {α P m : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hP : 0 < P) :
    (P ^ (1 / α)) ^ (-α) = 1 / P ∧
      ∀ y, 0 ≤ y → (m - y) / P + ex13v α y ≤ (m - P ^ (1 / α)) / P + ex13v α (P ^ (1 / α)) := by
  have hys : 0 < P ^ (1 / α) := Real.rpow_pos_of_pos hP _
  have hd : (P ^ (1 / α)) ^ (-α) = 1 / P := by
    rw [← Real.rpow_mul hP.le, show 1 / α * -α = -1 by field_simp, Real.rpow_neg_one,
      one_div]
  refine ⟨hd, fun y hy => ?_⟩
  have := ex13v_tangent hα0 hα1 hy hys
  rw [hd] at this
  have e : (m - y) / P = (m - P ^ (1 / α)) / P - 1 / P * (y - P ^ (1 / α)) := by ring
  rw [e]
  linarith

/-- Acemoglu, Exercise 12.13(1), MS p. 471: the planner controlling prices chooses `N > 0`
varieties and total variety output `X > 0` (each variety `c = X/N`, costing `ψc + μ`) to
maximise `W = N^{1/(ε−1)}X + v(m − ψX − μN)`. At an interior maximum (`y = m − ψX − μN > 0`) the
first-order conditions give the equilibrium firm scale `ψc = (ε − 1)μ`, hence `y = m − εμN`, and
`N^{1/(ε−1)}y^α = ψ`. -/
theorem exercise_12_13_1 {ε ψ μ m α N X : ℝ} (hε : 1 < ε) (hψ : 0 < ψ) (hα1 : α < 1)
    (hN : 0 < N) (hX : 0 < X) (hy : 0 < m - ψ * X - μ * N)
    (hmax : ∀ N' X', 0 < N' → 0 < X' → 0 < m - ψ * X' - μ * N' →
      N' ^ (1 / (ε - 1)) * X' + ex13v α (m - ψ * X' - μ * N') ≤
        N ^ (1 / (ε - 1)) * X + ex13v α (m - ψ * X - μ * N)) :
    ψ * (X / N) = (ε - 1) * μ ∧ m - ψ * X - μ * N = m - ε * μ * N ∧
      N ^ (1 / (ε - 1)) * (m - ψ * X - μ * N) ^ α = ψ := by
  set y := m - ψ * X - μ * N with hydef
  have h1α : (1 : ℝ) - α ≠ 0 := by linarith
  have hε1 : ε - 1 ≠ 0 := by linarith
  have hv : ∀ z, 0 < z → HasDerivAt (ex13v α) (z ^ (-α)) z := by
    intro z hz
    have := (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hz.ne')).div_const (1 - α)
    unfold ex13v
    refine this.congr_deriv ?_
    rw [show (1 - α - 1) = -α by ring]
    field_simp
  -- the first-order condition in `X`
  have hX0 : N ^ (1 / (ε - 1)) - ψ * y ^ (-α) = 0 := by
    have hpath : HasDerivAt (fun X' => m - ψ * X' - μ * N) (-ψ) X := by
      simpa using ((hasDerivAt_id X).const_mul ψ).const_sub m |>.sub_const (μ * N)
    have hd := ((hasDerivAt_id X).const_mul (N ^ (1 / (ε - 1)))).add
      ((hv y hy).comp X hpath)
    have hloc : IsLocalMax (fun X' => N ^ (1 / (ε - 1)) * X' + ex13v α (m - ψ * X' - μ * N))
        X := by
      have hc : ContinuousAt (fun X' => m - ψ * X' - μ * N) X := hpath.continuousAt
      have hev : ∀ᶠ X' in 𝓝 X, 0 < X' ∧ 0 < m - ψ * X' - μ * N :=
        (lt_mem_nhds hX).and (hc.eventually (lt_mem_nhds hy))
      filter_upwards [hev] with X' hX'
      exact hmax N X' hN hX'.1 hX'.2
    have := hloc.hasDerivAt_eq_zero hd
    simp only [mul_one] at this
    linarith
  -- the first-order condition in `N`
  have hN0 : 1 / (ε - 1) * N ^ (1 / (ε - 1) - 1) * X - μ * y ^ (-α) = 0 := by
    have hpath : HasDerivAt (fun N' => m - ψ * X - μ * N') (-μ) N := by
      simpa using ((hasDerivAt_id N).const_mul μ).const_sub (m - ψ * X)
    have hd := ((Real.hasDerivAt_rpow_const (p := 1 / (ε - 1)) (Or.inl hN.ne')).mul_const X).add
      ((hv y hy).comp N hpath)
    have hloc : IsLocalMax (fun N' => N' ^ (1 / (ε - 1)) * X + ex13v α (m - ψ * X - μ * N'))
        N := by
      have hc : ContinuousAt (fun N' => m - ψ * X - μ * N') N := hpath.continuousAt
      have hev : ∀ᶠ N' in 𝓝 N, 0 < N' ∧ 0 < m - ψ * X - μ * N' :=
        (lt_mem_nhds hN).and (hc.eventually (lt_mem_nhds hy))
      filter_upwards [hev] with N' hN'
      exact hmax N' X hN'.1 hX hN'.2
    have := hloc.hasDerivAt_eq_zero hd
    linarith
  have hNa : 0 < N ^ (1 / (ε - 1)) := Real.rpow_pos_of_pos hN _
  have hya : 0 < y ^ (-α) := Real.rpow_pos_of_pos hy _
  rw [Real.rpow_sub_one hN.ne'] at hN0
  have hyv : y ^ (-α) = N ^ (1 / (ε - 1)) / ψ := by
    rw [eq_div_iff hψ.ne']; linarith
  have hscale : ψ * (X / N) = (ε - 1) * μ := by
    rw [hyv] at hN0
    have h1 : N ^ (1 / (ε - 1)) * (X / N) / (ε - 1) = N ^ (1 / (ε - 1)) * μ / ψ := by
      have e1 : 1 / (ε - 1) * (N ^ (1 / (ε - 1)) / N) * X =
          N ^ (1 / (ε - 1)) * (X / N) / (ε - 1) := by ring
      have e2 : μ * (N ^ (1 / (ε - 1)) / ψ) = N ^ (1 / (ε - 1)) * μ / ψ := by ring
      linarith
    rw [div_eq_div_iff hε1 hψ.ne'] at h1
    have h2 : N ^ (1 / (ε - 1)) * (X / N * ψ) = N ^ (1 / (ε - 1)) * (μ * (ε - 1)) := by
      linarith
    have := mul_left_cancel₀ hNa.ne' h2
    linarith
  refine ⟨hscale, ?_, ?_⟩
  · have : ψ * X = (ε - 1) * μ * N := by
      field_simp at hscale; linarith
    rw [hydef]; linarith
  · have hyy : y ^ α * y ^ (-α) = 1 := by
      rw [← Real.rpow_add hy, add_neg_cancel, Real.rpow_zero]
    rw [hyv] at hyy
    field_simp at hyy
    linarith

/-- Acemoglu, Exercise 12.13(3), MS p. 471: in the free-entry equilibrium with the markup price,
`P = N^{−1/(ε−1)}εψ/(ε − 1)`, zero profits `(p − ψ)c = μ` give the same firm scale
`ψc = (ε − 1)μ`; with the household's `y = g(P, m) = P^{1/α}` the condition (12.16)
`(m − y)/(εN) = μ` reads `y = m − εμN`, and `y^α = P` gives
`N^{1/(ε−1)}y^α = εψ/(ε − 1)` — compared with `ψ` for the planner (`exercise_12_13_1`), the
markup `ε/(ε − 1)` drives the difference. -/
theorem exercise_12_13_3 {ε ψ μ m α N c : ℝ} (hε : 1 < ε) (hψ : 0 < ψ) (hα0 : 0 < α)
    (hN : 0 < N) :
    ((dsMarkupPrice ε ψ - ψ) * c = μ ↔ ψ * c = (ε - 1) * μ) ∧
      ((m - (N ^ (-1 / (ε - 1)) * dsMarkupPrice ε ψ) ^ (1 / α)) / (ε * N) = μ ↔
        (N ^ (-1 / (ε - 1)) * dsMarkupPrice ε ψ) ^ (1 / α) = m - ε * μ * N) ∧
      N ^ (1 / (ε - 1)) * ((N ^ (-1 / (ε - 1)) * dsMarkupPrice ε ψ) ^ (1 / α)) ^ α =
        ε / (ε - 1) * ψ := by
  have hε1 : ε - 1 ≠ 0 := by linarith
  have hpm : 0 < dsMarkupPrice ε ψ := by
    rw [dsMarkupPrice]; have : 0 < ε - 1 := by linarith
    positivity
  have hP : 0 < N ^ (-1 / (ε - 1)) * dsMarkupPrice ε ψ :=
    mul_pos (Real.rpow_pos_of_pos hN _) hpm
  refine ⟨?_, ?_, ?_⟩
  · have e : dsMarkupPrice ε ψ - ψ = ψ / (ε - 1) := by
      rw [dsMarkupPrice]; field_simp; ring
    rw [e]
    constructor <;> intro h <;> field_simp at h ⊢ <;> linarith
  · have : 0 < ε * N := mul_pos (by linarith) hN
    rw [div_eq_iff this.ne']
    constructor <;> intro h <;> linarith
  · rw [← Real.rpow_mul hP.le, show 1 / α * α = 1 by field_simp, Real.rpow_one, ← mul_assoc,
      ← Real.rpow_add hN, show 1 / (ε - 1) + -1 / (ε - 1) = 0 by ring, Real.rpow_zero, one_mul,
      dsMarkupPrice]

end Acemoglu.TechnologicalChange

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Individual R&D uncertainty and the stock market (Acemoglu, Example 12.2)

Acemoglu, *Introduction to Modern Economic Growth*, §12.5, Example 12.2, MS pp. 466–467.

A household with endowment `y > 0` and utility `u` (strictly increasing, concave, `u′ → ∞` at
`0`) can invest `x ∈ [0, y]` in a project that returns `1 + R` per unit with probability `p` and
`0` otherwise, `1 + R > 1/p`.

* A single project: expected utility `W(x) = (1 − p)u(y − x) + pu(y + Rx)` (`rdObjective`); at an
  interior optimum `u′(y − x)/u′(y + Rx) = pR/(1 − p)` (`example_12_2_foc`); the Inada condition
  rules out investing everything: some `x < y` beats `x = y` (`example_12_2_not_all`), so every
  optimum on `[0, y]` has `x < y` (`example_12_2_lt`).
* Many independent projects: investing `x/N` in each of `N` projects with i.i.d. returns, the
  strong law of large numbers (Mathlib's `ProbabilityTheory.strong_law_ae`) gives consumption
  `→ y + (p(1 + R) − 1)x` almost surely and utility `→ u(y + (p(1 + R) − 1)x)`
  (`example_12_2_diversified`); this is strictly increasing in `x`, so `x = y` is the unique
  optimum (`example_12_2_risk_neutral`).
* The hypotheses of the diversified case hold for i.i.d. Bernoulli returns on the infinite
  product space `ℕ → Bool` (`example_12_2_instance`).
-/

namespace Acemoglu.TechnologicalChange

open MeasureTheory ProbabilityTheory Filter Topology Set

/-- Expected utility from investing `x` in one risky project (Acemoglu, p. 467):
`(1 − p)u(y − x) + pu(y + Rx)`. -/
noncomputable def rdObjective (u : ℝ → ℝ) (p R y x : ℝ) : ℝ :=
  (1 - p) * u (y - x) + p * u (y + R * x)

/-- Acemoglu, Example 12.2, MS p. 467, the first-order condition: if `x ∈ (0, y)` maximises
expected utility over `[0, y]`, `u` has derivative `u′` at positive consumption levels and
`u′(y + Rx) > 0`, then `u′(y − x)/u′(y + Rx) = pR/(1 − p)`. -/
theorem example_12_2_foc {u u' : ℝ → ℝ} {p R y x : ℝ} (hp1 : p < 1) (hR : 0 < R)
    (hu : ∀ c, 0 < c → HasDerivAt u (u' c) c) (hx : x ∈ Ioo 0 y)
    (hmax : ∀ x' ∈ Icc 0 y, rdObjective u p R y x' ≤ rdObjective u p R y x)
    (hpos : 0 < u' (y + R * x)) : u' (y - x) / u' (y + R * x) = p * R / (1 - p) := by
  have h1 : HasDerivAt (fun x' => y - x') (-1) x := by
    simpa using (hasDerivAt_id x).const_sub y
  have h2 : HasDerivAt (fun x' => y + R * x') R x := by
    simpa using ((hasDerivAt_id x).const_mul R).const_add y
  have hd1 := ((hu (y - x) (by linarith [hx.2])).comp x h1).const_mul (1 - p)
  have hd2 := ((hu (y + R * x) (by have := hx.1; have := hx.2; nlinarith)).comp x h2).const_mul p
  have hd := hd1.add hd2
  have hloc : IsLocalMax (rdObjective u p R y) x := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with x' hx'
    exact hmax x' hx'
  have h0 := hloc.hasDerivAt_eq_zero hd
  rw [div_eq_div_iff hpos.ne' (by linarith)]
  linarith

/-- Acemoglu, Example 12.2, MS p. 467 ("the assumption `lim_{c→0} u′(c) = ∞` implies `x < y`"):
with `u` concave on `[0, ∞)`, differentiable at positive consumption, `u′(c) → ∞` as `c → 0⁺`,
`0 < p < 1`, `R > 0`, `y > 0`, some `x ∈ (0, y)` gives strictly higher expected utility than
investing everything. -/
theorem example_12_2_not_all {u u' : ℝ → ℝ} {p R y : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hR : 0 < R)
    (hy : 0 < y) (hconc : ConcaveOn ℝ (Ici 0) u) (hu : ∀ c, 0 < c → HasDerivAt u (u' c) c)
    (hinada : Tendsto u' (𝓝[>] 0) atTop) :
    ∃ x ∈ Ioo 0 y, rdObjective u p R y y < rdObjective u p R y x := by
  set K := p * R * u' y / (1 - p) + 1 with hK
  obtain ⟨b, hbK, hb⟩ := ((hinada.eventually (eventually_gt_atTop K)).and
    (Ioo_mem_nhdsGT hy)).exists
  have hb0 : 0 < b := hb.1
  have hby : b < y := hb.2
  refine ⟨y - b, ⟨by linarith, by linarith⟩, ?_⟩
  -- consumption in the bad state: `u(0) ≤ u(b) − u′(b)b`
  have hA : u' b ≤ slope u 0 b :=
    hconc.le_slope_of_hasDerivAt (mem_Ici.2 le_rfl) (mem_Ici.2 hb0.le) hb0 (hu b hb0)
  rw [slope_def_field, sub_zero, le_div_iff₀ hb0] at hA
  -- the good state: `u(y + Ry) − u(a) ≤ u′(a)Rb` with `a = y + R(y − b)`
  set a := y + R * (y - b) with ha
  have hya : y < a := by rw [ha]; nlinarith
  have hac : a < y + R * y := by rw [ha]; nlinarith
  have hB : slope u a (y + R * y) ≤ u' a :=
    hconc.slope_le_of_hasDerivAt (mem_Ici.2 (by linarith)) (mem_Ici.2 (by nlinarith)) hac
      (hu a (by linarith))
  rw [slope_def_field, div_le_iff₀ (by linarith)] at hB
  -- `u′(a) ≤ u′(y)`
  have hC1 : u' a ≤ slope u y a :=
    hconc.le_slope_of_hasDerivAt (mem_Ici.2 hy.le) (mem_Ici.2 (by linarith)) hya
      (hu a (by linarith))
  have hC2 : slope u y a ≤ u' y :=
    hconc.slope_le_of_hasDerivAt (mem_Ici.2 hy.le) (mem_Ici.2 (by linarith)) hya (hu y hy)
  have hC : u' a ≤ u' y := hC1.trans hC2
  have hgap : y + R * y - a = R * b := by rw [ha]; ring
  rw [hgap] at hB
  have hKb : (1 - p) * u' b > p * R * u' y + (1 - p) := by
    have := mul_lt_mul_of_pos_left hbK (by linarith : (0 : ℝ) < 1 - p)
    rw [hK, mul_add, mul_div_cancel₀ _ (by linarith)] at this
    linarith
  have hRb : p * (u' a * (R * b)) ≤ p * (u' y * (R * b)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC (by positivity)) hp0.le
  unfold rdObjective
  rw [sub_self, sub_sub_cancel]
  nlinarith [mul_lt_mul_of_pos_right hKb hb0]

/-- Acemoglu, Example 12.2, MS p. 467: under the hypotheses of `example_12_2_not_all`, every
maximiser of expected utility over `[0, y]` invests strictly less than the endowment. -/
theorem example_12_2_lt {u u' : ℝ → ℝ} {p R y xs : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hR : 0 < R)
    (hy : 0 < y) (hconc : ConcaveOn ℝ (Ici 0) u) (hu : ∀ c, 0 < c → HasDerivAt u (u' c) c)
    (hinada : Tendsto u' (𝓝[>] 0) atTop) (hxs : xs ∈ Icc 0 y)
    (hmax : ∀ x ∈ Icc 0 y, rdObjective u p R y x ≤ rdObjective u p R y xs) : xs < y := by
  rcases hxs.2.lt_or_eq with h | h
  · exact h
  · obtain ⟨x, hx, hlt⟩ := example_12_2_not_all hp0 hp1 hR hy hconc hu hinada
    have := hmax x ⟨hx.1.le, hx.2.le⟩
    rw [h] at this
    linarith

/-- Acemoglu, Example 12.2, MS p. 467, the diversified portfolio: let `X i` be the gross return
per unit of project `i`, integrable, pairwise independent and identically distributed with mean
`p(1 + R)`. Investing `x/N` in each of the first `N` projects, consumption
`y − x + (x/N)Σ_{i<N} Xᵢ` converges almost surely to `y + (p(1 + R) − 1)x` (strong law of large
numbers), and for continuous `u` so does utility, to `u(y + (p(1 + R) − 1)x)`. -/
theorem example_12_2_diversified {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {u : ℝ → ℝ} {p R y x : ℝ} (hint : Integrable (X 0) P)
    (hindep : Pairwise fun i j => IndepFun (X i) (X j) P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hmean : ∫ ω, X 0 ω ∂P = p * (1 + R))
    (hu : Continuous u) :
    ∀ᵐ ω ∂P,
      Tendsto (fun N : ℕ => y - x + x * ((N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, X i ω)) atTop
          (𝓝 (y + (p * (1 + R) - 1) * x)) ∧
        Tendsto (fun N : ℕ => u (y - x + x * ((N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, X i ω))) atTop
          (𝓝 (u (y + (p * (1 + R) - 1) * x))) := by
  filter_upwards [strong_law_ae X hint hindep hident] with ω hω
  simp only [smul_eq_mul] at hω
  rw [hmean] at hω
  have hc : Tendsto (fun N : ℕ => y - x + x * ((N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, X i ω)) atTop
      (𝓝 (y + (p * (1 + R) - 1) * x)) := by
    have := (hω.const_mul x).const_add (y - x)
    convert this using 2
    ring
  exact ⟨hc, (hu.tendsto _).comp hc⟩

/-- Acemoglu, Example 12.2, MS p. 467: since `1 + R > 1/p`, the almost-sure utility
`u(y + (p(1 + R) − 1)x)` of the diversified portfolio is strictly increasing in `x` for strictly
increasing `u`, so `x = y` is its unique maximiser on `[0, y]`: the household acts
risk-neutrally. -/
theorem example_12_2_risk_neutral {u : ℝ → ℝ} {p R y : ℝ} (hp0 : 0 < p) (hR : 1 / p < 1 + R)
    (hu : StrictMono u) :
    0 < p * (1 + R) - 1 ∧ StrictMono (fun x => u (y + (p * (1 + R) - 1) * x)) ∧
      ∀ x ∈ Icc 0 y, x ≠ y → u (y + (p * (1 + R) - 1) * x) < u (y + (p * (1 + R) - 1) * y) := by
  have hk : 0 < p * (1 + R) - 1 := by
    rw [div_lt_iff₀ hp0] at hR; linarith
  have hmono : StrictMono (fun x => u (y + (p * (1 + R) - 1) * x)) := fun a b hab =>
    hu (by nlinarith)
  exact ⟨hk, hmono, fun x hx hne => hmono (lt_of_le_of_ne hx.2 hne)⟩

/-- The two-point law on `Bool`: `true` (success) with probability `p`. -/
noncomputable def rdCoin (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

/-- The gross return of a project: `1 + R` on success, `0` on failure. -/
noncomputable def rdReturn (R : ℝ) (b : Bool) : ℝ := if b then 1 + R else 0

theorem rdCoin_univ {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : rdCoin p univ = 1 := by
  simp only [rdCoin, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp0 (by linarith)]
  simp

/-- Acemoglu, Example 12.2, MS p. 467, non-vacuity of `example_12_2_diversified`: on the product
space `ℕ → Bool` with i.i.d. coordinates of law `rdCoin p` (`0 ≤ p ≤ 1`), the returns
`Xᵢ(ω) = rdReturn R (ωᵢ)` are integrable, pairwise independent, identically distributed, with
mean `p(1 + R)`. -/
theorem example_12_2_instance {p R : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    haveI : IsProbabilityMeasure (rdCoin p) := ⟨rdCoin_univ hp0 hp1⟩
    Integrable (fun ω : ℕ → Bool => rdReturn R (ω 0)) (Measure.infinitePi fun _ => rdCoin p) ∧
      (Pairwise fun i j => IndepFun (fun ω : ℕ → Bool => rdReturn R (ω i))
        (fun ω => rdReturn R (ω j)) (Measure.infinitePi fun _ => rdCoin p)) ∧
      (∀ i, IdentDistrib (fun ω : ℕ → Bool => rdReturn R (ω i)) (fun ω => rdReturn R (ω 0))
        (Measure.infinitePi fun _ => rdCoin p) (Measure.infinitePi fun _ => rdCoin p)) ∧
      ∫ ω, rdReturn R (ω 0) ∂(Measure.infinitePi fun _ => rdCoin p) = p * (1 + R) := by
  have : IsProbabilityMeasure (rdCoin p) := ⟨rdCoin_univ hp0 hp1⟩
  have hf : Measurable (rdReturn R) := measurable_of_countable _
  have hev : ∀ i, Measurable fun ω : ℕ → Bool => ω i := fun i => measurable_pi_apply i
  have hmap : ∀ i, (Measure.infinitePi fun _ => rdCoin p).map (fun ω : ℕ → Bool => ω i) =
      rdCoin p := fun i => Measure.infinitePi_map_eval _ i
  have hlaw : ∀ i, (Measure.infinitePi fun _ => rdCoin p).map
      (fun ω : ℕ → Bool => rdReturn R (ω i)) = (rdCoin p).map (rdReturn R) := by
    intro i
    rw [show (fun ω : ℕ → Bool => rdReturn R (ω i)) = rdReturn R ∘ (fun ω => ω i) from rfl,
      ← Measure.map_map hf (hev i), hmap i]
  refine ⟨?_, ?_, fun i => ?_, ?_⟩
  · refine Integrable.of_bound (C := |1 + R|) ((hf.comp (hev 0)).aestronglyMeasurable) ?_
    filter_upwards with ω
    unfold rdReturn
    split_ifs <;> simp
  · intro i j hij
    exact (iIndepFun_infinitePi (P := fun _ => rdCoin p) (X := fun _ => rdReturn R)
      (fun _ => hf)).indepFun hij
  · exact ⟨(hf.comp (hev i)).aemeasurable, (hf.comp (hev 0)).aemeasurable,
      by rw [hlaw i, hlaw 0]⟩
  · have h1 : ∫ ω, rdReturn R (ω 0) ∂(Measure.infinitePi fun _ => rdCoin p) =
        ∫ b, rdReturn R b ∂(rdCoin p) := by
      have := integral_map (μ := Measure.infinitePi fun _ => rdCoin p) (hev 0).aemeasurable
        (hf.aestronglyMeasurable (μ := (Measure.infinitePi fun _ => rdCoin p).map
          (fun ω : ℕ → Bool => ω 0)))
      rw [hmap 0] at this
      exact this.symm
    rw [h1, rdCoin, integral_add_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    · simp [rdReturn, ENNReal.toReal_ofReal hp0]
    · exact Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top
    · exact Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top

end Acemoglu.TechnologicalChange

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The Salop circular city (Acemoglu, Exercise 12.14)

Acemoglu, *Introduction to Modern Economic Growth*, §12.4.5 and Exercise 12.14,
MS pp. 466, 471–472.

Consumers are uniform on a circle of perimeter `1`; a consumer at `x` buying good `z` at price
`p` gets `R − t|z − x| − p`; firms have unit cost `ψ`.

* (1) the indifferent consumer between neighbours `z₂ < x < z₁`:
  `p₁ − p₂ = (2x − z₁ − z₂)t` (`exercise_12_14_1`);
* (2) consumers on either side strictly prefer the nearer firm (`exercise_12_14_2`);
* (3) firm 2's demand and profit with three firms, and its unique profit-maximising price
  (`exercise_12_14_3`, `exercise_12_14_3_price`);
* (4) with `p₁ = p₃` firm 2's profit does not depend on its location `z₂` (at fixed prices), so
  the midpoint is an optimal location but not a strictly preferred one
  (`exercise_12_14_4`, `exercise_12_14_4_printed_false`);
* (5) equal spacing means distance `1/N` (`exercise_12_14_5`);
* (6) the symmetric equilibrium price `p = ψ + t/N`, as the fixed point of (3)'s best response
  (`exercise_12_14_6`) and, via Tirole's `claim_7_1_k` and `claim_7_1_k_unique`, as the unique
  symmetric equilibrium of the full circular-city game (`exercise_12_14_6_salop`).
-/

namespace Acemoglu.TechnologicalChange

open Set

/-- Acemoglu, Exercise 12.14(1), MS p. 472: for neighbouring firms `z₂ < x < z₁`, the consumer
at `x` is indifferent between them iff `p₁ − p₂ = (2x − z₁ − z₂)t`; buying from firm 1 is then
worthwhile iff `t(z₁ − x) + p₁ ≤ R`. -/
theorem exercise_12_14_1 {R t x z₁ z₂ p₁ p₂ : ℝ} (h1 : x < z₁) (h2 : z₂ < x) :
    (R - t * |z₁ - x| - p₁ = R - t * |z₂ - x| - p₂ ↔ p₁ - p₂ = (2 * x - z₁ - z₂) * t) ∧
      (0 ≤ R - t * |z₁ - x| - p₁ ↔ t * (z₁ - x) + p₁ ≤ R) := by
  rw [abs_of_pos (by linarith : 0 < z₁ - x), abs_of_neg (by linarith : z₂ - x < 0)]
  constructor <;> constructor <;> intro h <;> linarith

/-- Acemoglu, Exercise 12.14(2), MS p. 472: if the consumer at `x` (with `z₂ ≤ x ≤ z₁`) is
indifferent and `t > 0`, every consumer in `[z₂, x)` strictly prefers firm 2 and every consumer
in `(x, z₁]` strictly prefers firm 1. -/
theorem exercise_12_14_2 {R t x z₁ z₂ p₁ p₂ : ℝ} (ht : 0 < t) (h1 : x ≤ z₁) (h2 : z₂ ≤ x)
    (hind : p₁ - p₂ = (2 * x - z₁ - z₂) * t) :
    (∀ x' ∈ Ico z₂ x, R - t * |z₁ - x'| - p₁ < R - t * |z₂ - x'| - p₂) ∧
      ∀ x' ∈ Ioc x z₁, R - t * |z₂ - x'| - p₂ < R - t * |z₁ - x'| - p₁ := by
  refine ⟨fun x' hx' => ?_, fun x' hx' => ?_⟩
  · have hxz : x' < z₁ := by
      by_contra h
      push Not at h
      linarith [hx'.2, hx'.1]
    rw [abs_of_pos (by linarith : 0 < z₁ - x'), abs_of_nonpos (by linarith [hx'.1] :
      z₂ - x' ≤ 0)]
    nlinarith [hx'.2]
  · have hxz : z₂ < x' := by
      by_contra h
      push Not at h
      linarith [hx'.2, hx'.1]
    rw [abs_of_nonneg (by linarith [hx'.2] : 0 ≤ z₁ - x'), abs_of_neg (by linarith :
      z₂ - x' < 0)]
    nlinarith [hx'.1]

/-- The consumer indifferent between firms at `zₐ > z_b` with prices `pₐ`, `p_b`:
`x = (zₐ + z_b)/2 + (pₐ − p_b)/(2t)`. -/
noncomputable def salopIndiff (t za zb pa pb : ℝ) : ℝ := (za + zb) / 2 + (pa - pb) / (2 * t)

/-- Acemoglu, Exercise 12.14(3), MS p. 472: with three firms `z₁ > z₂ > z₃`, firm 2 serves the
consumers between `x₂₃` and `x₁₂` (the indifferent consumers of part (1)), so its demand is
`(p₁ − p₂)/(2t) + (z₁ − z₂)/2 + (p₃ − p₂)/(2t) + (z₂ − z₃)/2` and its profit is `(p₂ − ψ)` times
that. -/
theorem exercise_12_14_3 {t z₁ z₂ z₃ p₁ p₂ p₃ : ℝ} (ht : 0 < t) :
    p₁ - p₂ = (2 * salopIndiff t z₁ z₂ p₁ p₂ - z₁ - z₂) * t ∧
      p₂ - p₃ = (2 * salopIndiff t z₂ z₃ p₂ p₃ - z₂ - z₃) * t ∧
      salopIndiff t z₁ z₂ p₁ p₂ - salopIndiff t z₂ z₃ p₂ p₃ =
        (p₁ - p₂) / (2 * t) + (z₁ - z₂) / 2 + (p₃ - p₂) / (2 * t) + (z₂ - z₃) / 2 := by
  unfold salopIndiff
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Acemoglu, Exercise 12.14(3), MS p. 472, the profit-maximising price: firm 2's profit
`π₂(p₂) = (p₂ − ψ)((p₁ − p₂)/(2t) + (z₁ − z₂)/2 + (p₃ − p₂)/(2t) + (z₂ − z₃)/2)` is uniquely
maximised at `p₂* = (ψ + (p₁ + p₃)/2 + t(z₁ − z₃)/2)/2`. -/
theorem exercise_12_14_3_price {t ψ z₁ z₂ z₃ p₁ p₃ : ℝ} (ht : 0 < t) :
    let π₂ := fun p₂ : ℝ =>
      (p₂ - ψ) * ((p₁ - p₂) / (2 * t) + (z₁ - z₂) / 2 + (p₃ - p₂) / (2 * t) + (z₂ - z₃) / 2)
    let ps := (ψ + (p₁ + p₃) / 2 + t * (z₁ - z₃) / 2) / 2
    ∀ p₂, p₂ ≠ ps → π₂ p₂ < π₂ ps := by
  intro π₂ ps p₂ hne
  have key : ∀ q, π₂ q = π₂ ps - (q - ps) ^ 2 / t := by
    intro q
    simp only [π₂, ps]
    field_simp
    ring
  rw [key p₂]
  have : 0 < (p₂ - ps) ^ 2 / t := div_pos (by positivity) ht
  linarith

/-- Acemoglu, Exercise 12.14(4), MS p. 472, at fixed prices `p₁ = p₃`: firm 2's profit from (3)
does not depend on its location `z₂`, so locating halfway between `z₁` and `z₃` is optimal (as
is every other location for which the formula applies). With `p₁ = p₂ = p₃` the formula applies
at every `z₂ ∈ (z₃, z₁)`: both indifferent consumers lie between the neighbours. -/
theorem exercise_12_14_4 {t ψ z₁ z₃ p p₂ : ℝ} :
    (∀ z₂ z₂' : ℝ,
      (p₂ - ψ) * ((p - p₂) / (2 * t) + (z₁ - z₂) / 2 + (p - p₂) / (2 * t) + (z₂ - z₃) / 2) =
        (p₂ - ψ) * ((p - p₂) / (2 * t) + (z₁ - z₂') / 2 + (p - p₂) / (2 * t) + (z₂' - z₃) / 2)) ∧
      ∀ z₂ ∈ Ioo z₃ z₁, z₂ ≤ salopIndiff t z₁ z₂ p p ∧ salopIndiff t z₁ z₂ p p ≤ z₁ ∧
        z₃ ≤ salopIndiff t z₂ z₃ p p ∧ salopIndiff t z₂ z₃ p p ≤ z₂ := by
  refine ⟨fun z₂ z₂' => by ring, fun z₂ hz => ?_⟩
  unfold salopIndiff
  simp only [sub_self, zero_div, add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hz.1, hz.2]

/-- Acemoglu, Exercise 12.14(4), MS p. 472, the strict reading is false: with `p₁ = p₃` the
midpoint is not strictly better than other locations (`t = 1`, `ψ = 0`, `z₁ = 1`, `z₃ = 0`,
`p₁ = p₂ = p₃ = 1`: the profit is `1/2` at `z₂ = 1/4` and at the midpoint `1/2`). -/
theorem exercise_12_14_4_printed_false :
    ¬ ∀ z₂ : ℝ, z₂ ≠ (1 + 0) / 2 →
      (1 - 0) * ((1 - 1) / (2 * 1) + (1 - z₂) / 2 + (1 - 1) / (2 * 1) + (z₂ - 0) / 2) <
        (1 - 0) * ((1 - 1) / (2 * 1) + (1 - (1 + 0) / 2) / 2 + (1 - 1) / (2 * 1) +
          ((1 + 0) / 2 - 0) / 2 : ℝ) := by
  intro h
  have := h (1 / 4) (by norm_num)
  norm_num at this

/-- Acemoglu, Exercise 12.14(5), MS p. 472: in a symmetric configuration of `N ≥ 1` firms the
`N` arcs between neighbours are equal and add up to the perimeter `1`, so each is `1/N`. -/
theorem exercise_12_14_5 {N : ℕ} (hN : 1 ≤ N) {d : Fin N → ℝ} {δ : ℝ} (heq : ∀ k, d k = δ)
    (hsum : ∑ k, d k = 1) : δ = 1 / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Finset.sum_congr rfl fun k _ => heq k, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [eq_div_iff hNr.ne']
  linarith

/-- Acemoglu, Exercise 12.14(6), MS p. 472: with neighbours at distance `1/N` on both sides
charging `p`, firm 2's best response from (3) is `(ψ + p + t/N)/2`; it equals `p` iff
`p = ψ + t/N`. -/
theorem exercise_12_14_6 {t ψ p : ℝ} {N : ℕ} (hN : 1 ≤ N) :
    let ps := (ψ + (p + p) / 2 + t * ((1 / N + 1 / N : ℝ)) / 2) / 2
    ps = (ψ + p + t / N) / 2 ∧ (ps = p ↔ p = ψ + t / N) := by
  intro ps
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h : ps = (ψ + p + t / N) / 2 := by simp only [ps]; field_simp; ring
  refine ⟨h, ?_⟩
  rw [h]
  constructor <;> intro h' <;> linarith

/-- Acemoglu, Exercise 12.14(6), MS p. 472, in the full Salop game (Tirole's circular city with
gross surplus `R`, `N ≥ 2` equally spaced firms, unit cost `ψ`, fixed cost `f`): when the market
is covered (`ψ + 3t/(2N) ≤ R`), `p = ψ + t/N` is a best response to all rivals charging it, with
demand `1/N` and profit `t/N² − f` (Tirole's `claim_7_1_k`), and it is the only symmetric
equilibrium price at which nearby consumers buy (`claim_7_1_k_unique`); the markup `t/N`
falls with `N`. -/
theorem exercise_12_14_6_salop {t ψ f R : ℝ} {N : ℕ} (ht : 0 < t) (hN : 2 ≤ N)
    (hR : ψ + 3 * t / (2 * N) ≤ R) :
    TIO.ShortRunPriceCompetition.IsBestResp
        (TIO.ProductDifferentiation.salopProfit (TIO.ProductDifferentiation.linT t) R N ψ f)
        (ψ + t / N) (ψ + t / N) ∧
      TIO.ProductDifferentiation.salopDemand (TIO.ProductDifferentiation.linT t) R N
          (ψ + t / N) (ψ + t / N) = 1 / N ∧
      (∀ p, p + t / N ≤ R → TIO.ShortRunPriceCompetition.IsBestResp
          (TIO.ProductDifferentiation.salopProfit (TIO.ProductDifferentiation.linT t) R N ψ f)
          p p → p = ψ + t / N) ∧
      ∀ N' : ℕ, N < N' → t / N' < t / N := by
  obtain ⟨h1, h2, -⟩ := TIO.ProductDifferentiation.claim_7_1_k (f := f) ht hN hR
  refine ⟨h1, h2, fun p hp hbr => TIO.ProductDifferentiation.claim_7_1_k_unique ht hN hp hbr,
    fun N' hN' => ?_⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  exact div_lt_div_of_pos_left ht hNr (by exact_mod_cast hN')

end Acemoglu.TechnologicalChange

set_option linter.style.longLine false
#print axioms Acemoglu.TechnologicalChange.qualityBudget
#print axioms Acemoglu.TechnologicalChange.effectiveBudget
#print axioms Acemoglu.TechnologicalChange.example_12_1
#print axioms Acemoglu.TechnologicalChange.example_12_1_welfare
#print axioms Acemoglu.TechnologicalChange.example_12_1_first_order
#print axioms Acemoglu.TechnologicalChange.monoProfit
#print axioms Acemoglu.TechnologicalChange.IsMonopolyPriceAt
#print axioms Acemoglu.TechnologicalChange.IsUniqueMonopolyPriceAt
#print axioms Acemoglu.TechnologicalChange.socialValue
#print axioms Acemoglu.TechnologicalChange.drasticProfit
#print axioms Acemoglu.TechnologicalChange.limitProfit
#print axioms Acemoglu.TechnologicalChange.eqmSurplus
#print axioms Acemoglu.TechnologicalChange.monopolySurplus
#print axioms Acemoglu.TechnologicalChange.limitSurplus
#print axioms Acemoglu.TechnologicalChange.innov_saving
#print axioms Acemoglu.TechnologicalChange.innov_cost_bounds
#print axioms Acemoglu.TechnologicalChange.limitProfit_eq
#print axioms Acemoglu.TechnologicalChange.isDrastic_iff
#print axioms Acemoglu.TechnologicalChange.bertrand_common_cost_zero_profit
#print axioms Acemoglu.TechnologicalChange.claim_12_3_1
#print axioms Acemoglu.TechnologicalChange.equation_12_1
#print axioms Acemoglu.TechnologicalChange.equation_12_1_planner
#print axioms Acemoglu.TechnologicalChange.monoProfit_foc
#print axioms Acemoglu.TechnologicalChange.equation_12_2
#print axioms Acemoglu.TechnologicalChange.exercise_12_1
#print axioms Acemoglu.TechnologicalChange.equation_12_2_drastic_iff
#print axioms Acemoglu.TechnologicalChange.equation_12_2_sufficient
#print axioms Acemoglu.TechnologicalChange.claim_12_3_monopoly_price_printed_false
#print axioms Acemoglu.TechnologicalChange.ce2
#print axioms Acemoglu.TechnologicalChange.ce2_eq
#print axioms Acemoglu.TechnologicalChange.ce2_unique
#print axioms Acemoglu.TechnologicalChange.ce2_demand
#print axioms Acemoglu.TechnologicalChange.ce2_integral
#print axioms Acemoglu.TechnologicalChange.proposition_12_1
#print axioms Acemoglu.TechnologicalChange.exercise_12_2_1
#print axioms Acemoglu.TechnologicalChange.proposition_12_1_limit
#print axioms Acemoglu.TechnologicalChange.exercise_12_2_2
#print axioms Acemoglu.TechnologicalChange.exercise_12_2_3
#print axioms Acemoglu.TechnologicalChange.claim_12_3_3_signs
#print axioms Acemoglu.TechnologicalChange.equation_12_5
#print axioms Acemoglu.TechnologicalChange.proposition_12_2
#print axioms Acemoglu.TechnologicalChange.proposition_12_2_nondrastic
#print axioms Acemoglu.TechnologicalChange.proposition_12_2_printed_false
#print axioms Acemoglu.TechnologicalChange.exercise_12_4
#print axioms Acemoglu.TechnologicalChange.exercise_12_4_needs_drastic
#print axioms Acemoglu.TechnologicalChange.exercise_12_3
#print axioms Acemoglu.TechnologicalChange.incumbentGain
#print axioms Acemoglu.TechnologicalChange.competitiveProfit
#print axioms Acemoglu.TechnologicalChange.competitiveProfit_eq
#print axioms Acemoglu.TechnologicalChange.equation_12_6
#print axioms Acemoglu.TechnologicalChange.proposition_12_3
#print axioms Acemoglu.TechnologicalChange.exercise_12_6
#print axioms Acemoglu.TechnologicalChange.proposition_12_3_drastic
#print axioms Acemoglu.TechnologicalChange.proposition_12_3_printed_false
#print axioms Acemoglu.TechnologicalChange.corollary_12_1
#print axioms Acemoglu.TechnologicalChange.proposition_12_4_printed_false
#print axioms Acemoglu.TechnologicalChange.replacementSurplus
#print axioms Acemoglu.TechnologicalChange.proposition_12_4_bertrand_no_excess
#print axioms Acemoglu.TechnologicalChange.cournot_monopoly_br
#print axioms Acemoglu.TechnologicalChange.proposition_12_4
#print axioms Acemoglu.TechnologicalChange.exercise_12_8_1
#print axioms Acemoglu.TechnologicalChange.exercise_12_5
#print axioms Acemoglu.TechnologicalChange.exercise_12_5_instance
#print axioms Acemoglu.TechnologicalChange.exercise_12_5_social
#print axioms Acemoglu.TechnologicalChange.exercise_12_7_2
#print axioms Acemoglu.TechnologicalChange.exercise_12_7_3
#print axioms Acemoglu.TechnologicalChange.exercise_12_9_1
#print axioms Acemoglu.TechnologicalChange.exercise_12_9_2
#print axioms Acemoglu.TechnologicalChange.dsIndex
#print axioms Acemoglu.TechnologicalChange.priceIndex
#print axioms Acemoglu.TechnologicalChange.dsDemand
#print axioms Acemoglu.TechnologicalChange.dsMarkupPrice
#print axioms Acemoglu.TechnologicalChange.ds_rho_ne
#print axioms Acemoglu.TechnologicalChange.ds_one_div_rho
#print axioms Acemoglu.TechnologicalChange.claim_12_4_1_love_of_variety
#print axioms Acemoglu.TechnologicalChange.equation_12_9_foc
#print axioms Acemoglu.TechnologicalChange.equation_12_12_foc
#print axioms Acemoglu.TechnologicalChange.priceIndex_spec
#print axioms Acemoglu.TechnologicalChange.ds_sum_ratio
#print axioms Acemoglu.TechnologicalChange.ds_demand_rpow
#print axioms Acemoglu.TechnologicalChange.equation_12_10
#print axioms Acemoglu.TechnologicalChange.exercise_12_10
#print axioms Acemoglu.TechnologicalChange.equation_12_11
#print axioms Acemoglu.TechnologicalChange.ds_demand_tirole
#print axioms Acemoglu.TechnologicalChange.equation_12_14
#print axioms Acemoglu.TechnologicalChange.ds_symmetric_demand
#print axioms Acemoglu.TechnologicalChange.equation_12_15
#print axioms Acemoglu.TechnologicalChange.claim_12_4_1_profit
#print axioms Acemoglu.TechnologicalChange.exercise_12_12
#print axioms Acemoglu.TechnologicalChange.exercise_12_12_rising
#print axioms Acemoglu.TechnologicalChange.exercise_12_12_falling
#print axioms Acemoglu.TechnologicalChange.ownIndex
#print axioms Acemoglu.TechnologicalChange.ownShare
#print axioms Acemoglu.TechnologicalChange.exercise_12_11_index
#print axioms Acemoglu.TechnologicalChange.exercise_12_11_foc
#print axioms Acemoglu.TechnologicalChange.exercise_12_11_symmetric_share
#print axioms Acemoglu.TechnologicalChange.exercise_12_11_limit
#print axioms Acemoglu.TechnologicalChange.contPriceIndex
#print axioms Acemoglu.TechnologicalChange.contIndex
#print axioms Acemoglu.TechnologicalChange.claim_12_4_2_index
#print axioms Acemoglu.TechnologicalChange.claim_12_4_2_love_of_variety
#print axioms Acemoglu.TechnologicalChange.claim_12_4_2_negligible
#print axioms Acemoglu.TechnologicalChange.claim_12_4_2_profit
#print axioms Acemoglu.TechnologicalChange.claim_12_4_2_profit_printed_false
#print axioms Acemoglu.TechnologicalChange.equation_12_16
#print axioms Acemoglu.TechnologicalChange.equation_12_16_printed_false
#print axioms Acemoglu.TechnologicalChange.fringeProfit
#print axioms Acemoglu.TechnologicalChange.ds_profit_strictMonoOn
#print axioms Acemoglu.TechnologicalChange.ds_demand_eq
#print axioms Acemoglu.TechnologicalChange.claim_12_4_4_unconstrained
#print axioms Acemoglu.TechnologicalChange.claim_12_4_4_limit
#print axioms Acemoglu.TechnologicalChange.claim_12_4_4_entry
#print axioms Acemoglu.TechnologicalChange.claim_12_4_4_entry_printed_false
#print axioms Acemoglu.TechnologicalChange.ex13v
#print axioms Acemoglu.TechnologicalChange.ex13v_tangent
#print axioms Acemoglu.TechnologicalChange.exercise_12_13_household
#print axioms Acemoglu.TechnologicalChange.exercise_12_13_1
#print axioms Acemoglu.TechnologicalChange.exercise_12_13_3
#print axioms Acemoglu.TechnologicalChange.rdObjective
#print axioms Acemoglu.TechnologicalChange.example_12_2_foc
#print axioms Acemoglu.TechnologicalChange.example_12_2_not_all
#print axioms Acemoglu.TechnologicalChange.example_12_2_lt
#print axioms Acemoglu.TechnologicalChange.example_12_2_diversified
#print axioms Acemoglu.TechnologicalChange.example_12_2_risk_neutral
#print axioms Acemoglu.TechnologicalChange.rdCoin
#print axioms Acemoglu.TechnologicalChange.rdReturn
#print axioms Acemoglu.TechnologicalChange.rdCoin_univ
#print axioms Acemoglu.TechnologicalChange.example_12_2_instance
#print axioms Acemoglu.TechnologicalChange.exercise_12_14_1
#print axioms Acemoglu.TechnologicalChange.exercise_12_14_2
#print axioms Acemoglu.TechnologicalChange.salopIndiff
#print axioms Acemoglu.TechnologicalChange.exercise_12_14_3
#print axioms Acemoglu.TechnologicalChange.exercise_12_14_3_price
#print axioms Acemoglu.TechnologicalChange.exercise_12_14_4
#print axioms Acemoglu.TechnologicalChange.exercise_12_14_4_printed_false
#print axioms Acemoglu.TechnologicalChange.exercise_12_14_5
#print axioms Acemoglu.TechnologicalChange.exercise_12_14_6
#print axioms Acemoglu.TechnologicalChange.exercise_12_14_6_salop
