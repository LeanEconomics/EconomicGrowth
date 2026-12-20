/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import TIOResearchDevelopment.ValueOfInnovation
import MWGMarketPower.BertrandCosts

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
