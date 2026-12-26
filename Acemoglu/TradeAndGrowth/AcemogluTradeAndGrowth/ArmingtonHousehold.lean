/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluNeoclassicalGrowth.Household
import AcemogluEndogenousGrowth.InvestmentSpecific

/-! # The household of the Acemoglu–Ventura world economy (Acemoglu, §19.4)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 19, §19.4.1–§19.4.3, MS pp. 771–782.
A country's household has log utility (19.19) and the budget (19.20)
`p^I K̇ + p^C C = rK + w`, with time-varying prices of the investment and consumption goods.

* The ratio ODE behind every consumption rule of the section: if `ψ̇ = ρψ − b` on `[0, ∞)` and
  `e^{−ρt}ψ(t) → 0`, then `ψ ≡ b/ρ` (`armington_ratio_ode`).
* (19.30), the AK consumption rule `p^C C = ρ p^I K`, follows from the Euler equation (19.28)
  and the transversality condition (19.29) (`equation_19_30`); the wealth ratio
  `p^I K/(p^C C)` obeys `ψ̇ = ρψ − 1` (`armington_wealth_ratio_hasDerivAt`).
* Exercise 19.12: the budget in consumption units is the Chapter 8 budget
  `ȧ = R a − C`, `a = p^I K/p^C`, `R = (r + ṗ^I)/p^I − ṗ^C/p^C` (from Chapter 11's
  `equation_11_31`); the costate `μ = 1/C` satisfies `μ̇ = −(R − ρ)μ` iff (19.28) holds
  (`exercise_19_12_costate`, `exercise_19_12_euler_of_costate`); (19.29) is the Chapter 8
  transversality condition (`exercise_19_12_tvc`); (19.28) and (19.29) are sufficient
  (`exercise_19_12`, through Chapter 8's `household_sufficiency`), and the plan (19.30) is
  optimal (`equation_19_30_optimal`).
* §19.4.3, with labour income: (19.42) `p^C C = ρ(p^I K + H)`, `H` human wealth in numeraire
  units (`equation_19_42`, `exercise_19_16`); with the labour-market condition (19.43)
  `w = (1−γ)(1−τ) p^C C`, human wealth is `H = (1−γ)(1−τ)p^C C/ρ` (`armington_human_wealth`)
  and (19.44) `p^C C = ρ p^I K/(1 − (1−γ)(1−τ))` (`equation_19_44`); then the law of motion
  (19.34) holds in the general model (`armington_general_capital_growth`).
-/

namespace Acemoglu.TradeAndGrowth

open Filter Topology Set Real
open Acemoglu.NeoclassicalGrowth

section ArmingtonHousehold

/-- The ratio ODE behind (19.30), (19.42) and (19.44): if `ψ̇ = ρψ − b` on `[0, ∞)`, `ρ > 0`,
and `e^{−ρt}ψ(t) → 0`, then `ψ(t) = b/ρ` for every `t ≥ 0`. (The deviation `ψ − b/ρ` grows
like `e^{ρt}`, so the limit condition forces it to vanish.) -/
theorem armington_ratio_ode {ρ b : ℝ} {ψ : ℝ → ℝ} (hρ : 0 < ρ)
    (hψ : ∀ t, 0 ≤ t → HasDerivAt ψ (ρ * ψ t - b) t)
    (htvc : Tendsto (fun t => Real.exp (-ρ * t) * ψ t) atTop (𝓝 0)) :
    ∀ t, 0 ≤ t → ψ t = b / ρ := by
  set φ : ℝ → ℝ := fun t => Real.exp (-ρ * t) * (ψ t - b / ρ) with hφ
  have hd : ∀ t, 0 ≤ t → HasDerivAt φ 0 t := by
    intro t ht
    have hE : HasDerivAt (fun s => Real.exp (-ρ * s)) (Real.exp (-ρ * t) * (-ρ)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-ρ)).exp
    refine (hE.mul ((hψ t ht).sub_const (b / ρ))).congr_deriv ?_
    field_simp
    ring
  have hconst : ∀ t, 0 ≤ t → φ t = φ 0 := by
    intro T hT
    have hc : ContinuousOn φ (Icc 0 T) := fun x hx => (hd x hx.1).continuousAt.continuousWithinAt
    exact constant_of_has_deriv_right_zero hc
      (fun x hx => (hd x hx.1).hasDerivWithinAt) T ⟨hT, le_rfl⟩
  have hE0 : Tendsto (fun t => Real.exp (-ρ * t)) atTop (𝓝 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hρ)
    refine this.congr fun t => ?_
    simp [neg_mul]
  have hlim : Tendsto φ atTop (𝓝 0) := by
    have := htvc.sub (hE0.mul_const (b / ρ))
    simp only [zero_mul, sub_zero] at this
    refine this.congr fun t => ?_
    simp only [hφ]
    ring
  have hlim' : Tendsto φ atTop (𝓝 (φ 0)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 0] with t ht
      exact (hconst t ht).symm)
  have h00 : φ 0 = 0 := tendsto_nhds_unique hlim' hlim
  intro t ht
  have h := hconst t ht
  rw [h00] at h
  simp only [hφ] at h
  have hne := (Real.exp_pos (-ρ * t)).ne'
  have : ψ t - b / ρ = 0 := by
    rcases mul_eq_zero.mp h with h1 | h1
    · exact absurd h1 hne
    · exact h1
  linarith

/-- The wealth-to-spending ratio `ψ = p^I K/(p^C C)` under the budget (19.20) (no labour income,
`K̇ = (rK − p^C C)/p^I`) and the Euler equation (19.28) `Ċ/C = (r + ṗ^I)/p^I − ṗ^C/p^C − ρ`
satisfies `ψ̇ = ρψ − 1`. -/
theorem armington_wealth_ratio_hasDerivAt {ρ t rt pI' pC' : ℝ} {pI pC K C : ℝ → ℝ}
    (hpI : 0 < pI t) (hpC : 0 < pC t) (hK : 0 < K t) (hC : 0 < C t)
    (hdpI : HasDerivAt pI pI' t) (hdpC : HasDerivAt pC pC' t)
    (hdK : HasDerivAt K ((rt * K t - pC t * C t) / pI t) t)
    (hdC : HasDerivAt C (C t * ((rt + pI') / pI t - pC' / pC t - ρ)) t) :
    HasDerivAt (fun s => pI s * K s / (pC s * C s))
      (ρ * (pI t * K t / (pC t * C t)) - 1) t := by
  have hden : pC t * C t ≠ 0 := (mul_pos hpC hC).ne'
  refine ((hdpI.mul hdK).div (hdpC.mul hdC) hden).congr_deriv ?_
  simp only [Pi.mul_apply]
  have := hpI.ne'
  have := hpC.ne'
  have := hK.ne'
  have := hC.ne'
  field_simp
  ring

/-- Acemoglu, (19.30), MS p. 776: integrating the budget (19.20) (`w = 0`) and using the Euler
equation (19.28) and the transversality condition (19.29), consumption spending is the fraction
`ρ` of wealth, `p^C(t) C(t) = ρ p^I(t) K(t)`, at every `t ≥ 0`. -/
theorem equation_19_30 {ρ : ℝ} {pI pC r K C pI' pC' : ℝ → ℝ} (hρ : 0 < ρ)
    (hpI : ∀ t, 0 ≤ t → 0 < pI t) (hpC : ∀ t, 0 ≤ t → 0 < pC t)
    (hK : ∀ t, 0 ≤ t → 0 < K t) (hC : ∀ t, 0 ≤ t → 0 < C t)
    (hdpI : ∀ t, 0 ≤ t → HasDerivAt pI (pI' t) t) (hdpC : ∀ t, 0 ≤ t → HasDerivAt pC (pC' t) t)
    (h1920 : ∀ t, 0 ≤ t → HasDerivAt K ((r t * K t - pC t * C t) / pI t) t)
    (h1928 : ∀ t, 0 ≤ t →
      HasDerivAt C (C t * ((r t + pI' t) / pI t - pC' t / pC t - ρ)) t)
    (h1929 : Tendsto (fun t => Real.exp (-ρ * t) * (pI t * K t / (pC t * C t))) atTop (𝓝 0)) :
    ∀ t, 0 ≤ t → pC t * C t = ρ * pI t * K t := by
  have h := armington_ratio_ode (b := 1) hρ (fun t ht => armington_wealth_ratio_hasDerivAt
    (hpI t ht) (hpC t ht) (hK t ht) (hC t ht) (hdpI t ht) (hdpC t ht) (h1920 t ht)
    (h1928 t ht)) h1929
  intro t ht
  have e := h t ht
  have h1 := (mul_pos (hpC t ht) (hC t ht)).ne'
  rw [div_eq_div_iff h1 hρ.ne'] at e
  linarith

/-- Acemoglu, Exercise 19.12, MS p. 803 (the budget in consumption units): with
`a = p^I K/p^C` the budget (19.20) (`w = 0`) is the Chapter 8 budget
`ȧ = R a − C` with the consumption-denominated return
`R = (r + ṗ^I)/p^I − ṗ^C/p^C`. From Chapter 11's `equation_11_31`. -/
theorem exercise_19_12_budget {t rt pI' pC' : ℝ} {pI pC K C : ℝ → ℝ}
    (hpI : 0 < pI t) (hpC : 0 < pC t) (hdpI : HasDerivAt pI pI' t) (hdpC : HasDerivAt pC pC' t)
    (hdK : HasDerivAt K ((rt * K t - pC t * C t) / pI t) t) :
    HasDerivAt (fun s => pI s * K s / pC s)
      (((rt + pI') / pI t - pC' / pC t - 0) * (pI t * K t / pC t) + 0 - C t) t := by
  have h := Acemoglu.EndogenousGrowth.equation_11_31 (w := 0) (c := C t) (rI := rt) hpI hpC
    hdpI hdpC (by convert hdK using 2; ring)
  convert h using 1
  field_simp
  ring

/-- Acemoglu, Exercise 19.12, MS p. 803 (the Euler equation (19.28) as a costate equation):
with log utility the current-value costate of the consumption-units problem is `μ = 1/C`, and
(19.28) `Ċ = C(R − ρ)` gives `μ̇ = −(R − ρ)μ`, the Chapter 8 condition (8.12). -/
theorem exercise_19_12_costate {t ρ R : ℝ} {C : ℝ → ℝ} (hC : 0 < C t)
    (h1928 : HasDerivAt C (C t * (R - ρ)) t) :
    HasDerivAt (fun s => (C s)⁻¹) (-(R - ρ) * (C t)⁻¹) t := by
  refine (h1928.inv hC.ne').congr_deriv ?_
  field_simp

/-- Acemoglu, Exercise 19.12, MS p. 803 (conversely): if the costate `μ = 1/C` obeys
`μ̇ = −(R − ρ)μ`, consumption obeys the Euler equation (19.28) `Ċ = C(R − ρ)`. -/
theorem exercise_19_12_euler_of_costate {t ρ R : ℝ} {C : ℝ → ℝ} (hC : 0 < C t)
    (hμ : HasDerivAt (fun s => (C s)⁻¹) (-(R - ρ) * (C t)⁻¹) t) :
    HasDerivAt C (C t * (R - ρ)) t := by
  have hinv : (C t)⁻¹ ≠ 0 := inv_ne_zero hC.ne'
  have h : HasDerivAt (fun y => ((C y)⁻¹)⁻¹) _ t := hμ.inv hinv
  simp only [inv_inv] at h
  refine h.congr_deriv ?_
  field_simp

/-- Acemoglu, (19.29), MS p. 775: the transversality condition (19.29)
`e^{−ρt} p^I K/(p^C C) → 0` is the Chapter 8 condition `e^{−ρt} μ(t) a(t) → 0` for the costate
`μ = 1/C` and the consumption-units wealth `a = p^I K/p^C`. -/
theorem exercise_19_12_tvc {ρ : ℝ} {pI pC K C : ℝ → ℝ} :
    (fun t => Real.exp (-(ρ - 0) * t) * (C t)⁻¹ * (pI t * K t / pC t)) =
      fun t => Real.exp (-ρ * t) * (pI t * K t / (pC t * C t)) := by
  funext t
  rw [sub_zero]
  field_simp

/-- Acemoglu, Exercise 19.12, MS p. 803 (sufficiency of (19.28)–(19.29), MS p. 775): a plan
satisfying the budget (19.20) (`w = 0`), the Euler equation (19.28) and the transversality
condition (19.29) is optimal for log utility (19.19): in consumption units `a = p^I K/p^C`
it is optimal (catching-up) against every plan satisfying the budget `ȧ = R a − C` and the
no-Ponzi condition, `R = (r + ṗ^I)/p^I − ṗ^C/p^C`. From Chapter 8's `household_sufficiency`. -/
theorem exercise_19_12 {ρ : ℝ} {pI pC r K C pI' pC' : ℝ → ℝ}
    (hpI : ∀ t, 0 ≤ t → 0 < pI t) (hpC : ∀ t, 0 ≤ t → 0 < pC t)
    (hC : ∀ t, 0 ≤ t → 0 < C t) (hCc : ContinuousOn C (Ici 0))
    (hR : Continuous fun t => (r t + pI' t) / pI t - pC' t / pC t)
    (hdpI : ∀ t, 0 ≤ t → HasDerivAt pI (pI' t) t) (hdpC : ∀ t, 0 ≤ t → HasDerivAt pC (pC' t) t)
    (h1920 : ∀ t, 0 ≤ t → HasDerivAt K ((r t * K t - pC t * C t) / pI t) t)
    (h1928 : ∀ t, 0 ≤ t →
      HasDerivAt C (C t * ((r t + pI' t) / pI t - pC' t / pC t - ρ)) t)
    (h1929 : Tendsto (fun t => Real.exp (-ρ * t) * (pI t * K t / (pC t * C t))) atTop (𝓝 0)) :
    HouseholdOptimal ρ 0 Real.log (fun t => (r t + pI' t) / pI t - pC' t / pC t) (fun _ => 0)
      (pI 0 * K 0 / pC 0) (fun t => pI t * K t / pC t) C := by
  have hconc : ConcaveOn ℝ (Ioi 0) Real.log := strictConcaveOn_log_Ioi.concaveOn
  have hu : ∀ y : ℝ, 0 < y → HasDerivAt Real.log (y⁻¹) y := fun y hy =>
    Real.hasDerivAt_log hy.ne'
  refine (household_sufficiency (μ := fun t => (C t)⁻¹) hR hconc hu
    (fun y hy => inv_pos.mpr hy) rfl hC hCc (fun t ht => exercise_19_12_budget (hpI t ht)
    (hpC t ht) (hdpI t ht) (hdpC t ht) (h1920 t ht)) (fun _ _ => rfl)
    (fun t ht => exercise_19_12_costate (hC t ht) (h1928 t ht)) ?_).2
  rw [exercise_19_12_tvc]
  exact h1929

/-- Acemoglu, (19.30), MS p. 776 (the rule is optimal): with `ρ > 0`, the plan that spends
`p^C C = ρ p^I K` and accumulates according to (19.20) satisfies (19.28) and (19.29) and is
therefore optimal (`exercise_19_12`). -/
theorem equation_19_30_optimal {ρ : ℝ} {pI pC r K pI' pC' : ℝ → ℝ} (hρ : 0 < ρ)
    (hpI : ∀ t, 0 ≤ t → 0 < pI t) (hpC : ∀ t, 0 ≤ t → 0 < pC t)
    (hK : ∀ t, 0 ≤ t → 0 < K t)
    (hR : Continuous fun t => (r t + pI' t) / pI t - pC' t / pC t)
    (hdpI : ∀ t, 0 ≤ t → HasDerivAt pI (pI' t) t) (hdpC : ∀ t, 0 ≤ t → HasDerivAt pC (pC' t) t)
    (h1920 : ∀ t, 0 ≤ t →
      HasDerivAt K ((r t * K t - pC t * (ρ * pI t * K t / pC t)) / pI t) t) :
    HouseholdOptimal ρ 0 Real.log (fun t => (r t + pI' t) / pI t - pC' t / pC t) (fun _ => 0)
      (pI 0 * K 0 / pC 0) (fun t => pI t * K t / pC t) (fun t => ρ * pI t * K t / pC t) := by
  have hC : ∀ t, 0 ≤ t → 0 < ρ * pI t * K t / pC t := fun t ht => by
    have := hpI t ht; have := hK t ht; have := hpC t ht
    positivity
  have hCc : ContinuousOn (fun t => ρ * pI t * K t / pC t) (Ici 0) := fun t ht =>
    ((((hdpI t ht).continuousAt.const_mul ρ).mul (h1920 t ht).continuousAt).div
      (hdpC t ht).continuousAt (hpC t ht).ne').continuousWithinAt
  have hE0 : Tendsto (fun t => Real.exp (-ρ * t)) atTop (𝓝 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hρ)
    refine this.congr fun t => ?_
    simp [neg_mul]
  refine exercise_19_12 hpI hpC hC hCc hR hdpI hdpC h1920 ?_ ?_
  · intro t ht
    have hpIt := (hpI t ht).ne'
    have hpCt := (hpC t ht).ne'
    have hKt := (hK t ht).ne'
    refine ((((hdpI t ht).const_mul ρ).mul (h1920 t ht)).div (hdpC t ht) hpCt).congr_deriv ?_
    simp only [Pi.mul_apply]
    field_simp
    ring
  · have h := hE0.mul_const ρ⁻¹
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have hpIt := (hpI t ht).ne'
    have hpCt := (hpC t ht).ne'
    have hKt := (hK t ht).ne'
    field_simp

/-- Total wealth over spending, `ψ = (p^I K + H)/(p^C C)`, with labour income: under the budget
(19.20) `K̇ = (rK + w − p^C C)/p^I`, human wealth `Ḣ = iH − w` with `i = (r + ṗ^I)/p^I` (the
numeraire return on capital) and the Euler equation (19.28), `ψ̇ = ρψ − 1`. -/
theorem armington_total_wealth_ratio_hasDerivAt {ρ t rt wt pI' pC' : ℝ} {pI pC K C H : ℝ → ℝ}
    (hpI : 0 < pI t) (hpC : 0 < pC t) (hC : 0 < C t)
    (hdpI : HasDerivAt pI pI' t) (hdpC : HasDerivAt pC pC' t)
    (hdK : HasDerivAt K ((rt * K t + wt - pC t * C t) / pI t) t)
    (hdC : HasDerivAt C (C t * ((rt + pI') / pI t - pC' / pC t - ρ)) t)
    (hdH : HasDerivAt H ((rt + pI') / pI t * H t - wt) t) :
    HasDerivAt (fun s => (pI s * K s + H s) / (pC s * C s))
      (ρ * ((pI t * K t + H t) / (pC t * C t)) - 1) t := by
  have hden : pC t * C t ≠ 0 := (mul_pos hpC hC).ne'
  refine (((hdpI.mul hdK).add hdH).div (hdpC.mul hdC) hden).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.add_apply]
  have := hpI.ne'
  have := hpC.ne'
  have := hC.ne'
  field_simp
  ring

/-- Acemoglu, (19.42), MS p. 781: with labour income, the Euler equation (19.28), the
transversality condition (19.29) and the terminal condition on human wealth give
`p^C C = ρ(p^I K + H)`. Here human wealth `H` (numeraire units) is characterised by
`Ḣ = iH − w`, `i = (r + ṗ^I)/p^I`, together with `e^{−ρt} H/(p^C C) → 0`; this is the
differential form of the book's integral `∫_t^∞ exp(−∫_t^z i) w(z) dz`. -/
theorem equation_19_42 {ρ : ℝ} {pI pC r w K C H pI' pC' : ℝ → ℝ} (hρ : 0 < ρ)
    (hpI : ∀ t, 0 ≤ t → 0 < pI t) (hpC : ∀ t, 0 ≤ t → 0 < pC t)
    (hC : ∀ t, 0 ≤ t → 0 < C t)
    (hdpI : ∀ t, 0 ≤ t → HasDerivAt pI (pI' t) t) (hdpC : ∀ t, 0 ≤ t → HasDerivAt pC (pC' t) t)
    (h1920 : ∀ t, 0 ≤ t → HasDerivAt K ((r t * K t + w t - pC t * C t) / pI t) t)
    (h1928 : ∀ t, 0 ≤ t →
      HasDerivAt C (C t * ((r t + pI' t) / pI t - pC' t / pC t - ρ)) t)
    (hH : ∀ t, 0 ≤ t → HasDerivAt H ((r t + pI' t) / pI t * H t - w t) t)
    (h1929 : Tendsto (fun t => Real.exp (-ρ * t) * (pI t * K t / (pC t * C t))) atTop (𝓝 0))
    (hHT : Tendsto (fun t => Real.exp (-ρ * t) * (H t / (pC t * C t))) atTop (𝓝 0)) :
    ∀ t, 0 ≤ t → pC t * C t = ρ * (pI t * K t + H t) := by
  have hT : Tendsto (fun t => Real.exp (-ρ * t) * ((pI t * K t + H t) / (pC t * C t)))
      atTop (𝓝 0) := by
    have := h1929.add hHT
    rw [add_zero] at this
    refine this.congr fun t => ?_
    rw [add_div]; ring
  have h := armington_ratio_ode (b := 1) hρ (fun t ht => armington_total_wealth_ratio_hasDerivAt
    (hpI t ht) (hpC t ht) (hC t ht) (hdpI t ht) (hdpC t ht) (h1920 t ht) (h1928 t ht)
    (hH t ht)) hT
  intro t ht
  have e := h t ht
  have h1 := (mul_pos (hpC t ht) (hC t ht)).ne'
  rw [div_eq_div_iff h1 hρ.ne'] at e
  linarith

/-- Acemoglu, Exercise 19.16, MS p. 803: derive (19.42) (`equation_19_42`). -/
theorem exercise_19_16 {ρ : ℝ} {pI pC r w K C H pI' pC' : ℝ → ℝ} (hρ : 0 < ρ)
    (hpI : ∀ t, 0 ≤ t → 0 < pI t) (hpC : ∀ t, 0 ≤ t → 0 < pC t)
    (hC : ∀ t, 0 ≤ t → 0 < C t)
    (hdpI : ∀ t, 0 ≤ t → HasDerivAt pI (pI' t) t) (hdpC : ∀ t, 0 ≤ t → HasDerivAt pC (pC' t) t)
    (h1920 : ∀ t, 0 ≤ t → HasDerivAt K ((r t * K t + w t - pC t * C t) / pI t) t)
    (h1928 : ∀ t, 0 ≤ t →
      HasDerivAt C (C t * ((r t + pI' t) / pI t - pC' t / pC t - ρ)) t)
    (hH : ∀ t, 0 ≤ t → HasDerivAt H ((r t + pI' t) / pI t * H t - w t) t)
    (h1929 : Tendsto (fun t => Real.exp (-ρ * t) * (pI t * K t / (pC t * C t))) atTop (𝓝 0))
    (hHT : Tendsto (fun t => Real.exp (-ρ * t) * (H t / (pC t * C t))) atTop (𝓝 0)) :
    ∀ t, 0 ≤ t → pC t * C t = ρ * (pI t * K t + H t) :=
  equation_19_42 hρ hpI hpC hC hdpI hdpC h1920 h1928 hH h1929 hHT

/-- Acemoglu, MS pp. 781–782: when labour income is the fixed share `s = (1−γ)(1−τ)` of
consumption spending, (19.43) `w = s p^C C`, human wealth is `H = s p^C C/ρ` (its ratio to
spending obeys `φ̇ = ρφ − s`). -/
theorem armington_human_wealth {ρ s : ℝ} {pI pC r w C H pI' pC' : ℝ → ℝ} (hρ : 0 < ρ)
    (hpI : ∀ t, 0 ≤ t → 0 < pI t) (hpC : ∀ t, 0 ≤ t → 0 < pC t) (hC : ∀ t, 0 ≤ t → 0 < C t)
    (hdpC : ∀ t, 0 ≤ t → HasDerivAt pC (pC' t) t)
    (h1928 : ∀ t, 0 ≤ t →
      HasDerivAt C (C t * ((r t + pI' t) / pI t - pC' t / pC t - ρ)) t)
    (h1943 : ∀ t, 0 ≤ t → w t = s * (pC t * C t))
    (hH : ∀ t, 0 ≤ t → HasDerivAt H ((r t + pI' t) / pI t * H t - w t) t)
    (hHT : Tendsto (fun t => Real.exp (-ρ * t) * (H t / (pC t * C t))) atTop (𝓝 0)) :
    ∀ t, 0 ≤ t → H t = s * (pC t * C t) / ρ := by
  have hd : ∀ t, 0 ≤ t → HasDerivAt (fun u => H u / (pC u * C u))
      (ρ * (H t / (pC t * C t)) - s) t := by
    intro t ht
    have hden : pC t * C t ≠ 0 := (mul_pos (hpC t ht) (hC t ht)).ne'
    refine ((hH t ht).div ((hdpC t ht).mul (h1928 t ht)) hden).congr_deriv ?_
    simp only [Pi.mul_apply]
    rw [h1943 t ht]
    have := (hpI t ht).ne'
    have := (hpC t ht).ne'
    have := (hC t ht).ne'
    field_simp
    ring
  have h := armington_ratio_ode hρ hd hHT
  intro t ht
  have e := h t ht
  have h1 := (mul_pos (hpC t ht) (hC t ht)).ne'
  rw [div_eq_div_iff h1 hρ.ne'] at e
  rw [eq_div_iff hρ.ne']
  linarith

/-- Acemoglu, (19.44), MS p. 782: combining (19.42) with human wealth `H = s p^C C/ρ`
(`armington_human_wealth`), `s = (1−γ)(1−τ) < 1`, consumption spending is
`p^C C = ρ p^I K/(1 − (1−γ)(1−τ))`. -/
theorem equation_19_44 {ρ γ τ E pIK H : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (hτ : 0 < τ)
    (h1942 : E = ρ * (pIK + H)) (hH : H = (1 - γ) * (1 - τ) * E / ρ) (hρ : 0 < ρ) :
    E = ρ / (1 - (1 - γ) * (1 - τ)) * pIK := by
  have hs : 0 < 1 - (1 - γ) * (1 - τ) := by nlinarith [mul_pos (sub_pos.2 hγ1) hτ]
  rw [div_mul_eq_mul_div, eq_div_iff hs.ne']
  rw [hH] at h1942
  field_simp at h1942
  linarith

/-- The return on capital in units of the investment good, `r/p^I = r^τ/ζ` when
`p^I = ζ r^{1−τ}` (19.32). -/
theorem armington_return_investment_units {r ζ τ : ℝ} (hr : 0 < r) :
    r / (ζ * r ^ (1 - τ)) = r ^ τ / ζ := by
  rw [Real.rpow_sub hr, Real.rpow_one]
  have := (Real.rpow_pos_of_pos hr τ).ne'
  rcases eq_or_ne ζ 0 with hζ | hζ
  · simp [hζ]
  · field_simp

/-- Acemoglu, MS p. 782 (the law of motion (19.34) in the general model): with (19.43)
`w = s p^C C` and (19.44) `(1 − s) p^C C = ρ p^I K`, the budget (19.20) gives
`K̇ = K(r^τ/ζ − ρ)` when `p^I = ζ r^{1−τ}`. -/
theorem armington_general_capital_growth {r w E K ζ τ ρ s : ℝ} (hr : 0 < r)
    (hζ : 0 < ζ) (h1943 : w = s * E) (h1944 : (1 - s) * E = ρ * (ζ * r ^ (1 - τ) * K)) :
    (r * K + w - E) / (ζ * r ^ (1 - τ)) = K * (r ^ τ / ζ - ρ) := by
  have hp : 0 < ζ * r ^ (1 - τ) := mul_pos hζ (Real.rpow_pos_of_pos hr _)
  have e : r * K + w - E = r * K - ρ * (ζ * r ^ (1 - τ) * K) := by
    rw [h1943, ← h1944]; ring
  rw [e, ← armington_return_investment_units hr]
  field_simp

end ArmingtonHousehold

end Acemoglu.TradeAndGrowth
