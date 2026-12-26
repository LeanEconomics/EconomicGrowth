/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluTechnologicalChange.InnovationIncentives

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
