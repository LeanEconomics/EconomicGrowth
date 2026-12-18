/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOverlappingGenerations.BlanchardDemographics
import AKMMContinuousTime.ContinuousBudget

/-! # The perpetual-youth household with annuities (Acemoglu §9.8.1–9.8.2)

Acemoglu, §9.8, MS pp. 368–370, and Exercise 9.24, MS p. 380. An individual with log utility,
discount rate `ρ` and death rate `ν` holds annuities paying `r + ν`.

* `equation_9_38`: survival-weighted discounting `e^{−ρt}e^{−νt} = e^{−(ρ+ν)t}`.
* `equation_9_41`: zero profits of the annuity firms give `z = νa`, hence (9.41)
  `ȧ = (r + ν)a − c + w`.
* `equation_9_44`: the Hamiltonian conditions (via AKMM `eq_9_26`, return `r + ν`, discount
  `ρ + ν`) give the Euler equation `ċ/c = r − ρ`: `ν` cancels.
* `blanchard_household_optimal`: sufficiency (AKMM `mangasarian_catching_up`): budget (9.41),
  Euler (9.44) and the corrected TVC (9.45) make the plan catching-up optimal for (9.38) against
  every plan with positive continuous consumption satisfying the no-Ponzi condition.
* `exercise_9_24`, `equation_9_46`: budget + Euler + TVC give the consumption function
  `c(t₀) = (ρ + ν)[a(t₀) + ω(t₀)]`, `ω(t₀) = ∫_{t₀}^∞ e^{−∫_{t₀}^s (r+ν)} w(s) ds`
  (via AKMM `appendix_9A3_continuous_npg_iff_lbc`); `equation_9_46_all`: at every date `t ≥ τ`.
* `blanchard_humanWealth_hasDerivAt`: `ω̇ = (r + ν)ω − w` (MS p. 371).
* `equation_9_45_printed_false`, `blanchard_humanWealth_printed_not_integrable`: the printed
  (9.45) and the printed `ω(t)` drop the elapsed time in the exponent; the printed TVC rejects
  the optimal plan of a stationary economy and the printed `ω` diverges.
-/

namespace Acemoglu.OverlappingGenerations

open MeasureTheory Filter Topology Set

section Household

/-- Discount factor from `t` to `s` at the annuity rate: `e^{−∫_t^s (r(u) + ν) du}`. -/
noncomputable def blanchard_discount (r : ℝ → ℝ) (ν t s : ℝ) : ℝ :=
  Real.exp (-∫ u in t..s, (r u + ν))

/-- Acemoglu, MS p. 370 (corrected): human wealth
`ω(t) = ∫_t^∞ e^{−∫_t^s (r + ν)} w(s) ds`. -/
noncomputable def blanchard_humanWealth (r : ℝ → ℝ) (ν : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ioi t, blanchard_discount r ν t s * w s

/-- Acemoglu, (9.38), MS p. 368: discounting at `ρ` and surviving with probability `e^{−νt}`
is discounting at `ρ + ν`. -/
theorem equation_9_38 (ρ ν t : ℝ) :
    Real.exp (-ρ * t) * Real.exp (-ν * t) = Real.exp (-(ρ + ν) * t) := by
  rw [← Real.exp_add]
  ring_nf

/-- Acemoglu, (9.41), MS p. 369: zero profits `νa − z = 0` of the annuity firms are `z = νa`, and
then the flow budget `ȧ = ra − c + w + z` is `ȧ = (r + ν)a − c + w`. -/
theorem equation_9_41 (r ν a c w z : ℝ) :
    (ν * a - z = 0 ↔ z = ν * a) ∧
      (ν * a - z = 0 → r * a - c + w + z = (r + ν) * a - c + w) := by
  refine ⟨⟨fun h => by linarith, fun h => by rw [h]; ring⟩, fun h => ?_⟩
  have : z = ν * a := by linarith
  rw [this]
  ring

/-- Acemoglu, (9.44), MS p. 370: with log utility, the Hamiltonian conditions with discount rate
`ρ + ν` and return `r + ν` (costate `μ = e^{−(ρ+ν)t}/c`, `(r + ν)μ + μ̇ = 0`) give
`ċ/c = r − ρ`. From AKMM `eq_9_26`. -/
theorem equation_9_44 {ρ ν r t cdot μdot : ℝ} {c μ : ℝ → ℝ} (hc : HasDerivAt c cdot t)
    (hpos : 0 < c t) (hμ : μ =ᶠ[𝓝 t] fun s => Real.exp (-(ρ + ν) * s) * (c s)⁻¹)
    (hμd : HasDerivAt μ μdot t) (hcost : (r + ν) * μ t + μdot = 0) :
    cdot / c t = r - ρ := by
  have h := (AKMM.ContinuousTime.eq_9_26 (u' := fun y => y⁻¹) (r := r + ν) (ρ := ρ + ν) hc
    (hasDerivAt_inv hpos.ne') hμ hμd hcost (inv_ne_zero hpos.ne') hpos.ne').2.2.2
  have e : -(-(c t ^ 2)⁻¹ * c t / (c t)⁻¹) = 1 := by
    field_simp
  rw [e, one_mul] at h
  linarith

/-- The cumulative annuity rate `∫_0^t (r + ν)` has derivative `r(t) + ν`. -/
theorem blanchard_hasDerivAt_cumulative {r : ℝ → ℝ} (hr : Continuous r) (ν t : ℝ) :
    HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, (r s + ν)) (r t + ν) t :=
  AKMM.ContinuousTime.continuousBudget_hasDerivAt_cumulative (hr.add continuous_const) t

/-- Along the Euler equation (9.44), discounted consumption decays at the rate `ρ + ν`:
`e^{−∫_0^t (r+ν)} c(t) = e^{−(ρ+ν)t} c(0)`. -/
theorem blanchard_discounted_consumption {ρ ν : ℝ} {r c : ℝ → ℝ} (hr : Continuous r)
    (heuler : ∀ t, 0 ≤ t → HasDerivAt c ((r t - ρ) * c t) t) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-∫ s in (0 : ℝ)..t, (r s + ν)) * c t = Real.exp (-(ρ + ν) * t) * c 0 := by
  have hg : ∀ x, 0 ≤ x → HasDerivAt (fun y => Real.exp (-∫ s in (0 : ℝ)..y, (r s + ν)) * c y)
      (-(ρ + ν) * (Real.exp (-∫ s in (0 : ℝ)..x, (r s + ν)) * c x)) x := by
    intro x hx
    have hE := (blanchard_hasDerivAt_cumulative hr ν x).neg.exp
    convert hE.mul (heuler x hx) using 1
    simp only [Pi.neg_apply]
    ring
  have h := SargentStachurski.ContinuousTime.eq_exp_of_hasDerivAt
    (y := fun y => Real.exp (-∫ s in (0 : ℝ)..y, (r s + ν)) * c y) rfl hg ht
  simpa using h

/-- `∫_0^T e^{−βt} dt → 1/β` for `β > 0`. -/
theorem blanchard_tendsto_integral_exp {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun T => ∫ t in (0 : ℝ)..T, Real.exp (-β * t)) atTop (𝓝 (1 / β)) := by
  have h : ∀ T, ∫ t in (0 : ℝ)..T, Real.exp (-β * t) = (Real.exp (-β * T) - 1) / (-β) :=
    fun T => cohort_integral_exp_mul (by linarith) T
  simp_rw [h]
  have hl := ((AKMM.ContinuousTime.mangasarian_exp_neg_tendsto hβ).sub_const 1).div_const (-β)
  convert hl using 2
  field_simp
  ring

/-- Acemoglu, Exercise 9.24, MS p. 380 (on the individual's clock, `t₀ = 0`): the budget (9.41),
the Euler equation (9.44) and the corrected TVC (9.45) `e^{−∫_0^T (r+ν)} a(T) → 0` give
`c(0) = (ρ + ν)[a(0) + ω₀]`, `ω₀ = lim_T ∫_0^T e^{−∫_0^t (r+ν)} w(t) dt`. -/
theorem exercise_9_24 {ρ ν : ℝ} {r w a c : ℝ → ℝ} (hρν : 0 < ρ + ν) (hr : Continuous r)
    (hw : Continuous w) (hc : Continuous c)
    (ha : ∀ t, 0 ≤ t → HasDerivAt a (w t + (r t + ν) * a t - c t) t)
    (heuler : ∀ t, 0 ≤ t → HasDerivAt c ((r t - ρ) * c t) t)
    (htvc : Tendsto (fun T => Real.exp (-∫ s in (0 : ℝ)..T, (r s + ν)) * a T) atTop (𝓝 0))
    {ω₀ : ℝ}
    (hω : Tendsto (fun T => ∫ t in (0 : ℝ)..T, Real.exp (-∫ s in (0 : ℝ)..t, (r s + ν)) * w t)
      atTop (𝓝 ω₀)) :
    c 0 = (ρ + ν) * (a 0 + ω₀) := by
  have hIc : Tendsto (fun T => ∫ t in (0 : ℝ)..T,
      Real.exp (-∫ s in (0 : ℝ)..t, (r s + ν)) * c t) atTop (𝓝 (c 0 * (1 / (ρ + ν)))) := by
    have hl := (blanchard_tendsto_integral_exp hρν).const_mul (c 0)
    refine hl.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hT] at ht
    rw [blanchard_discounted_consumption hr heuler ht.1]
    ring
  have h := (AKMM.ContinuousTime.appendix_9A3_continuous_npg_iff_lbc (r := fun s => r s + ν)
    (hr.add continuous_const) hw hc ha hω hIc).1
  have heq := tendsto_nhds_unique h htvc
  field_simp at heq
  linarith

/-- Acemoglu, (9.46), MS p. 370, at any date `t₀`: if from `t₀` on the budget (9.41), the Euler
equation (9.44) and the corrected TVC (9.45) hold, and the discounted wage is integrable, then
`c(t₀) = (ρ + ν)[a(t₀) + ω(t₀)]`. Obtained from `exercise_9_24` by a shift of time. -/
theorem equation_9_46 {ρ ν t₀ : ℝ} {r w a c : ℝ → ℝ} (hρν : 0 < ρ + ν) (hr : Continuous r)
    (hw : Continuous w) (hc : Continuous c)
    (ha : ∀ t, t₀ ≤ t → HasDerivAt a (w t + (r t + ν) * a t - c t) t)
    (heuler : ∀ t, t₀ ≤ t → HasDerivAt c ((r t - ρ) * c t) t)
    (htvc : Tendsto (fun T => blanchard_discount r ν t₀ T * a T) atTop (𝓝 0))
    (hint : IntegrableOn (fun s => blanchard_discount r ν t₀ s * w s) (Ioi t₀)) :
    c t₀ = (ρ + ν) * (a t₀ + blanchard_humanWealth r ν w t₀) := by
  have hshift : ∀ x, ∫ s in (0 : ℝ)..x, (r (s + t₀) + ν) = ∫ s in t₀..x + t₀, (r s + ν) := by
    intro x
    rw [intervalIntegral.integral_comp_add_right (fun s => r s + ν) t₀, zero_add]
  have hd : ∀ {f : ℝ → ℝ} {f' : ℝ → ℝ}, (∀ t, t₀ ≤ t → HasDerivAt f (f' t) t) →
      ∀ t, 0 ≤ t → HasDerivAt (fun x => f (x + t₀)) (f' (t + t₀)) t := by
    intro f f' hf t ht
    have := (hf (t + t₀) (by linarith)).comp t ((hasDerivAt_id' t).add_const t₀)
    simpa [Function.comp_def] using this
  have hT : Tendsto (fun T : ℝ => T + t₀) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have h := exercise_9_24 (r := fun s => r (s + t₀)) (w := fun s => w (s + t₀))
    (a := fun s => a (s + t₀)) (c := fun s => c (s + t₀)) hρν
    (hr.comp (continuous_id.add continuous_const)) (hw.comp (continuous_id.add continuous_const))
    (hc.comp (continuous_id.add continuous_const)) (hd ha) (hd heuler)
    (ω₀ := blanchard_humanWealth r ν w t₀)
    (by
      refine (htvc.comp hT).congr fun T => ?_
      simp only [Function.comp, blanchard_discount, hshift])
    (by
      have hl := (intervalIntegral_tendsto_integral_Ioi t₀ hint tendsto_id).comp hT
      refine hl.congr fun T => ?_
      simp only [Function.comp, id, hshift, blanchard_discount]
      rw [intervalIntegral.integral_comp_add_right
        (fun s => Real.exp (-∫ u in t₀..s, (r u + ν)) * w s) t₀, zero_add])
  simpa using h

/-- Acemoglu, (9.46), MS p. 370, at every date: the corrected TVC (9.45) from the birth date `τ`
implies the TVC from each later date, so `c(t) = (ρ + ν)[a(t) + ω(t)]` for all `t ≥ τ`. -/
theorem equation_9_46_all {ρ ν τ : ℝ} {r w a c : ℝ → ℝ} (hρν : 0 < ρ + ν) (hr : Continuous r)
    (hw : Continuous w) (hc : Continuous c)
    (ha : ∀ t, τ ≤ t → HasDerivAt a (w t + (r t + ν) * a t - c t) t)
    (heuler : ∀ t, τ ≤ t → HasDerivAt c ((r t - ρ) * c t) t)
    (htvc : Tendsto (fun T => blanchard_discount r ν τ T * a T) atTop (𝓝 0))
    (hint : ∀ t, IntegrableOn (fun s => blanchard_discount r ν t s * w s) (Ioi t))
    {t : ℝ} (ht : τ ≤ t) :
    c t = (ρ + ν) * (a t + blanchard_humanWealth r ν w t) := by
  have hrc : Continuous fun u => r u + ν := hr.add continuous_const
  refine equation_9_46 hρν hr hw hc (fun s hs => ha s (ht.trans hs))
    (fun s hs => heuler s (ht.trans hs)) ?_ (hint t)
  have hl := htvc.const_mul (Real.exp (∫ u in τ..t, (r u + ν)))
  rw [mul_zero] at hl
  refine hl.congr fun T => ?_
  simp only [blanchard_discount]
  rw [← mul_assoc, ← Real.exp_add, ← intervalIntegral.integral_add_adjacent_intervals
    (hrc.intervalIntegrable τ t) (hrc.intervalIntegrable t T)]
  congr 2
  ring

/-- Acemoglu, MS p. 371: human wealth satisfies `ω̇ = (r + ν)ω − w` (an asset paying the wage,
required return `r + ν`), when the discounted wage is integrable on every `(b, ∞)`. -/
theorem blanchard_humanWealth_hasDerivAt {ν : ℝ} {r w : ℝ → ℝ} (hr : Continuous r)
    (hw : Continuous w)
    (hint : ∀ b, IntegrableOn (fun s => blanchard_discount r ν 0 s * w s) (Ioi b)) (t : ℝ) :
    HasDerivAt (blanchard_humanWealth r ν w)
      ((r t + ν) * blanchard_humanWealth r ν w t - w t) t := by
  set P : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, (r s + ν) with hPdef
  have hrc : Continuous fun u => r u + ν := hr.add continuous_const
  have hP : ∀ x, HasDerivAt P (r x + ν) x := blanchard_hasDerivAt_cumulative hr ν
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun x => (hP x).continuousAt
  set h : ℝ → ℝ := fun s => blanchard_discount r ν 0 s * w s with hhdef
  have hh : Continuous h := (hPc.neg.rexp).mul hw
  have hdisc : ∀ x s, blanchard_discount r ν x s = Real.exp (P x) * Real.exp (-P s) := by
    intro x s
    simp only [blanchard_discount, hPdef]
    rw [← Real.exp_add]
    congr 1
    have h1 := intervalIntegral.integral_interval_sub_left
      (hrc.intervalIntegrable (μ := volume) 0 x)
      (hrc.intervalIntegrable (μ := volume) 0 s)
    have h2 := intervalIntegral.integral_symm (μ := volume) (f := fun u => r u + ν) x s
    linarith
  have hP0 : P 0 = 0 := by simp [hPdef]
  have hω : blanchard_humanWealth r ν w = fun x => Real.exp (P x) * ∫ s in Ioi x, h s := by
    funext x
    simp only [blanchard_humanWealth]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    simp only [hhdef]
    rw [hdisc x s, hdisc 0 s, hP0, Real.exp_zero]
    ring
  have hF : (fun x => ∫ s in Ioi x, h s) =
      fun x => (∫ s in Ioi 0, h s) - ∫ s in (0 : ℝ)..x, h s := by
    funext x
    rw [← intervalIntegral.integral_interval_add_Ioi (hint 0) (hint x)]
    ring
  have hFd : HasDerivAt (fun x => ∫ s in Ioi x, h s) (-h t) t := by
    rw [hF]
    exact (hh.integral_hasStrictDerivAt 0 t).hasDerivAt.const_sub _
  rw [hω]
  convert (hP t).exp.mul hFd using 1
  have e : Real.exp (P t) * h t = w t := by
    simp only [hhdef]
    rw [hdisc 0 t, hP0, Real.exp_zero, one_mul, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_mul]
  rw [← e]
  ring

/-- Acemoglu, §9.8.2, MS pp. 369–370: **sufficiency for the household problem** (9.38)–(9.41).
If the plan `(a, c)` with `c > 0` continuous satisfies the budget (9.41), the Euler equation
(9.44) and the corrected TVC (9.45), then it is catching-up optimal for
`∫ e^{−(ρ+ν)t} log c` against every plan from the same `a(0)` with positive continuous
consumption, the same budget and the no-Ponzi condition `liminf e^{−∫_0^T (r+ν)} a'(T) ≥ 0`.
From AKMM `mangasarian_catching_up`. -/
theorem blanchard_household_optimal {ρ ν : ℝ} {r w a c a' c' : ℝ → ℝ} (hr : Continuous r)
    (hcpos : ∀ t, 0 ≤ t → 0 < c t)
    (ha : ∀ t, 0 ≤ t → HasDerivAt a ((r t + ν) * a t + w t - c t) t)
    (heuler : ∀ t, 0 ≤ t → HasDerivAt c ((r t - ρ) * c t) t)
    (htvc : Tendsto (fun T => Real.exp (-∫ s in (0 : ℝ)..T, (r s + ν)) * a T) atTop (𝓝 0))
    (hc' : ∀ t, 0 ≤ t → 0 < c' t) (hcc' : ContinuousOn c' (Ici 0))
    (ha' : ∀ t, 0 ≤ t → HasDerivAt a' ((r t + ν) * a' t + w t - c' t) t) (h0 : a' 0 = a 0)
    (hnpg : ∀ η > 0, ∀ᶠ T in atTop, -η ≤ Real.exp (-∫ s in (0 : ℝ)..T, (r s + ν)) * a' T) :
    ∀ δ > 0, ∀ᶠ T in atTop, ∫ t in (0 : ℝ)..T, Real.exp (-(ρ + ν) * t) * Real.log (c' t) ≤
      (∫ t in (0 : ℝ)..T, Real.exp (-(ρ + ν) * t) * Real.log (c t)) + δ := by
  set μ : ℝ → ℝ := fun t => Real.exp (-(ρ + ν) * t) * (c t)⁻¹ with hμdef
  have hcc : ContinuousOn c (Ici 0) := fun t ht => (heuler t ht).continuousAt.continuousWithinAt
  have hc0 : 0 < c 0 := hcpos 0 le_rfl
  have hμ : ∀ t, 0 ≤ t → HasDerivAt μ (-(μ t * (r t + ν))) t := by
    intro t ht
    have hE : HasDerivAt (fun s => Real.exp (-(ρ + ν) * s))
        (Real.exp (-(ρ + ν) * t) * (-(ρ + ν))) t := by
      simpa using ((hasDerivAt_id' t).const_mul (-(ρ + ν))).exp
    have hI := (heuler t ht).inv (hcpos t ht).ne'
    convert hE.mul hI using 1
    simp only [hμdef, Pi.inv_apply]
    field_simp
    ring
  have hμa : ∀ T, 0 ≤ T → μ T = Real.exp (-∫ s in (0 : ℝ)..T, (r s + ν)) / c 0 := by
    intro T hT
    have h := blanchard_discounted_consumption (ν := ν) hr heuler hT
    have hcT := (hcpos T hT).ne'
    rw [eq_div_iff hc0.ne']
    simp only [hμdef]
    rw [mul_assoc, mul_comm _ (c 0), ← mul_assoc, ← h]
    field_simp
  refine (AKMM.ContinuousTime.mangasarian_catching_up (ρ := ρ + ν) (u := Real.log)
    (u' := fun y => y⁻¹) (G := fun t y => (r t + ν) * y + w t) (Gx := fun t _ => r t + ν)
    (μ := μ) strictConcaveOn_log_Ioi.concaveOn
    (fun y hy => Real.hasDerivAt_log hy.ne') hcpos hcc ha hμ (fun t _ => rfl)
    (fun t ht => (mul_pos (Real.exp_pos _) (inv_pos.mpr (hcpos t ht))).le) hc' hcc' ha' h0
    (fun t _ => le_of_eq (by ring)) ?_).1
  intro δ hδ
  have hη : 0 < δ * c 0 / 2 := by positivity
  filter_upwards [hnpg _ hη, htvc.eventually (gt_mem_nhds hη), eventually_ge_atTop (0 : ℝ)]
    with T h1 h2 hT
  rw [hμa T hT]
  have e : Real.exp (-∫ s in (0 : ℝ)..T, (r s + ν)) / c 0 * (a T - a' T) =
      (Real.exp (-∫ s in (0 : ℝ)..T, (r s + ν)) * a T -
        Real.exp (-∫ s in (0 : ℝ)..T, (r s + ν)) * a' T) / c 0 := by ring
  rw [e, div_le_iff₀ hc0]
  linarith

/-- Acemoglu, (9.45) as printed, MS p. 370, is a misprint: `lim e^{−(r̄(t, τ) + ν)} a(t | τ) = 0`
lacks the elapsed time in the exponent. In a stationary economy (`r ≡ ρ`, `w ≡ 1`) the plan
`a ≡ 1`, `c ≡ ρ + ν + 1` satisfies the budget (9.41), the Euler equation (9.44), the corrected TVC
and is optimal (`blanchard_household_optimal`), but violates the printed TVC. -/
theorem equation_9_45_printed_false {ρ ν : ℝ} (hρν : 0 < ρ + ν) :
    (∀ t, HasDerivAt (fun _ : ℝ => (1 : ℝ)) ((ρ + ν) * 1 + 1 - (ρ + ν + 1)) t) ∧
      (∀ t, HasDerivAt (fun _ : ℝ => ρ + ν + 1) ((ρ - ρ) * (ρ + ν + 1)) t) ∧
      Tendsto (fun T => Real.exp (-∫ _ in (0 : ℝ)..T, (ρ + ν)) * 1) atTop (𝓝 0) ∧
      ¬ Tendsto (fun _ : ℝ => Real.exp (-(ρ + ν)) * 1) atTop (𝓝 0) := by
  refine ⟨fun t => ?_, fun t => ?_, ?_, ?_⟩
  · convert hasDerivAt_const t (1 : ℝ) using 1
    ring
  · convert hasDerivAt_const t (ρ + ν + 1) using 1
    ring
  · have h := AKMM.ContinuousTime.mangasarian_exp_neg_tendsto hρν
    refine h.congr fun T => ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
    ring_nf
  · intro h
    have := tendsto_nhds_unique h tendsto_const_nhds
    rw [mul_one] at this
    exact (Real.exp_pos (-(ρ + ν))).ne' this.symm

/-- Acemoglu, MS p. 370, the printed `ω(t) = ∫_t^∞ e^{−(r̄(s, t) + ν)} w(s) ds` (elapsed time
missing) diverges: with `r ≡ ρ` and `w ≡ 1` its integrand is the positive constant
`e^{−(ρ+ν)}`, not integrable on `(t, ∞)`. -/
theorem blanchard_humanWealth_printed_not_integrable (ρ ν t : ℝ) :
    ¬ IntegrableOn (fun _ : ℝ => Real.exp (-(ρ + ν)) * 1) (Ioi t) := by
  rw [integrableOn_const_iff]
  simp [Real.exp_ne_zero]

end Household

end Acemoglu.OverlappingGenerations
