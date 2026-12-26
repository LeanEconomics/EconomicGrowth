/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.DiscountedExamples

/-! # Hotelling (Example 7.3) and Exercises 7.19, 7.22

Acemoglu, *Introduction to Modern Economic Growth*, Example 7.3 (MS pp. 288–290) and
Exercises 7.19, 7.22 (MS pp. 304–305).

* Example 7.3: `max ∫ e^{−ρt}u(y)` subject to `ẋ = −y`, `x(0) = 1`, `lim x ≥ 0`. If `u` is
  concave on `(0, ∞)` with derivative `u'`, `ŷ > 0` satisfies `u'(ŷ(t)) = μ₀e^{ρt}` (the
  Hotelling rule `μ̇ = ρμ` with (7.52)) and `x̂ → 0` (the whole resource is used), then the path
  is optimal against every admissible competitor with positive consumption: `example_7_3`.
  Consumption decreases (`example_7_3_decreasing`), `x̂(t) = 1 − ∫_0^t ŷ` and `∫_0^∞ ŷ = 1`
  (`example_7_3_resource`). Exercise 7.22 ((7.56) holds): `exercise_7_22`. Instance with
  `u = log`, `ρ = 1`: `ŷ = x̂ = e^{−t}`, `μ = eᵗ` (`example_7_3_log`).
* Exercise 7.19: `max ∫ e^{−ρt}[2y^{1/2} + x²/2]` subject to `ẋ = −ρxy`, `x(0) = 1`. The claimed
  solution `y = 1`, `x = e^{−ρt}`, `μ = e^{ρt}` violates (7.52) unless `ρ = 1`
  (`exercise_7_19_claimed_violates_7_52`); constant controls give payoffs at least `2√c/ρ`, so the
  problem has no optimum (`exercise_7_19_no_optimum`); part (4): `e^{−ρt}μ = 1 ↛ 0` while
  `e^{−ρt}μx = e^{−ρt} → 0` (`exercise_7_19_part4`).
-/

namespace Acemoglu.OptimalControl

open MeasureTheory Filter Topology Set

section Hotelling

variable {ρ μ0 : ℝ} {u u' : ℝ → ℝ}

/-- Acemoglu, Example 7.3 (Hotelling), MS pp. 288–290: the path with `u'(ŷ(t)) = μ₀e^{ρt}`,
`μ₀ > 0`, that uses up the resource is optimal against every admissible competitor with positive
consumption (the book's `u` is defined on nonnegative consumption). The costate `λ = e^{−ρt}μ`
is the constant `μ₀`. -/
theorem example_7_3 (hμ0 : 0 < μ0) (hu : ConcaveOn ℝ (Ioi 0) u)
    (hu' : ∀ v, 0 < v → HasDerivAt u (u' v) v) {xh yh : ℝ → ℝ}
    (hh : InfHorizonAdmissible (discountedF ρ fun _ v => u v) (autonomousG fun _ v => -v) 0 1 0
      xh yh)
    (hyh : ∀ t, 0 < t → 0 < yh t) (hfoc : ∀ t, 0 < t → u' (yh t) = μ0 * Real.exp (ρ * t))
    (hx0 : Tendsto xh atTop (𝓝 0)) {x y : ℝ → ℝ}
    (hc : InfHorizonAdmissible (discountedF ρ fun _ v => u v) (autonomousG fun _ v => -v) 0 1 0
      x y) (hy : ∀ t, 0 < t → 0 < y t) :
    infHorizonPayoff (discountedF ρ fun _ v => u v) 0 x y ≤
      infHorizonPayoff (discountedF ρ fun _ v => u v) 0 xh yh := by
  have key := infHorizon_payoff_le_of_remainder (c := 0) (lam := fun _ => μ0) (Hx := fun _ => 0)
    hh hc continuousOn_const ⟨∅, countable_empty, fun t _ _ => by simpa using hasDerivAt_const t μ0⟩
    (fun _ => intervalIntegrable_const) ?_ ?_
  · linarith
  · filter_upwards [eventually_ge_atTop 0] with T hT
    refine infHorizon_integral_nonpos hT countable_empty fun t ht _ => ?_
    have hs := RamseyCassKoopmans.concave_support hu (hyh t ht) (hy t ht) (hu' _ (hyh t ht))
    rw [hfoc t ht] at hs
    have he : Real.exp (-ρ * t) * Real.exp (ρ * t) = 1 := by rw [← Real.exp_add]; simp
    have hE := Real.exp_pos (-ρ * t)
    simp only [infHorizonRemainder, discountedF, autonomousG, zero_mul, sub_zero]
    have h2 := mul_le_mul_of_nonneg_left hs hE.le
    have h3 : Real.exp (-ρ * t) * (μ0 * Real.exp (ρ * t) * (y t - yh t)) = μ0 * (y t - yh t) := by
      linear_combination (μ0 * (y t - yh t)) * he
    nlinarith [h2, h3]
  · intro ε hε
    refine Eventually.frequently ?_
    have hδ : 0 < ε / (2 * μ0) := by positivity
    filter_upwards [hx0.eventually (gt_mem_nhds hδ), hc.limGe _ hδ] with t h1 h2
    have : μ0 * (xh t - x t) ≤ μ0 * (2 * (ε / (2 * μ0))) :=
      mul_le_mul_of_nonneg_left (by linarith) hμ0.le
    have h3 : μ0 * (2 * (ε / (2 * μ0))) = ε := by field_simp
    linarith

/-- Acemoglu, Example 7.3, MS p. 289: consumption decreases over time (`u'` strictly decreasing,
`ρ > 0`). -/
theorem example_7_3_decreasing (hρ : 0 < ρ) (hμ0 : 0 < μ0) (hanti : StrictAntiOn u' (Ioi 0))
    {yh : ℝ → ℝ} (hyh : ∀ t, 0 < t → 0 < yh t)
    (hfoc : ∀ t, 0 < t → u' (yh t) = μ0 * Real.exp (ρ * t)) {s t : ℝ} (hs : 0 < s)
    (hst : s < t) : yh t < yh s := by
  by_contra hle
  push Not at hle
  have := hanti.antitoneOn (hyh s hs) (hyh t (hs.trans hst)) hle
  rw [hfoc s hs, hfoc t (hs.trans hst)] at this
  have h1 : Real.exp (ρ * t) ≤ Real.exp (ρ * s) := le_of_mul_le_mul_left this hμ0
  rw [Real.exp_le_exp] at h1
  nlinarith

/-- Acemoglu, Example 7.3, MS pp. 289–290: `x̂(t) = 1 − ∫_0^t ŷ` and, since `x̂ → 0`,
`∫_0^∞ ŷ = 1` (the condition that pins down `μ₀`). -/
theorem example_7_3_resource {F : ℝ → ℝ → ℝ} {xh yh : ℝ → ℝ}
    (hh : InfHorizonAdmissible (discountedF ρ F) (autonomousG fun _ v => -v) 0 1 0 xh yh)
    (hx0 : Tendsto xh atTop (𝓝 0)) :
    (∀ t, 0 ≤ t → xh t = 1 - ∫ s in (0 : ℝ)..t, yh s) ∧
      Tendsto (fun t => ∫ s in (0 : ℝ)..t, yh s) atTop (𝓝 1) := by
  obtain ⟨S, hS, hd⟩ := hh.deriv
  have hx : ∀ t, 0 ≤ t → xh t = 1 - ∫ s in (0 : ℝ)..t, yh s := by
    intro t ht
    have hsub : uIcc 0 t ⊆ Ici 0 := by
      rw [uIcc_of_le ht]
      exact Icc_subset_Ici_self
    have := integral_eq_of_hasDerivAt_off_countable xh (fun s => -yh s) hS (hh.cont.mono hsub)
      (fun s hs => by
        rw [min_eq_left ht, max_eq_right ht] at hs
        exact hd s hs.1.1 hs.2) (hh.intg t)
    rw [intervalIntegral.integral_neg, hh.init] at this
    linarith
  refine ⟨hx, ?_⟩
  have : Tendsto (fun t => 1 - xh t) atTop (𝓝 (1 - 0)) := hx0.const_sub 1
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [hx t ht]
  ring

/-- Acemoglu, Exercise 7.22, MS p. 305: the Hotelling path satisfies the strong transversality
condition (7.56): `e^{−ρt}μ(t)x̂(t) = μ₀x̂(t) → 0`. -/
theorem exercise_7_22 {xh : ℝ → ℝ} (hx0 : Tendsto xh atTop (𝓝 0)) :
    Tendsto (fun t => Real.exp (-ρ * t) * (μ0 * Real.exp (ρ * t)) * xh t) atTop (𝓝 0) := by
  have := hx0.const_mul μ0
  rw [mul_zero] at this
  refine this.congr fun t => ?_
  have he : Real.exp (-ρ * t) * Real.exp (ρ * t) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (-(μ0 * xh t)) * he

/-- Acemoglu, Example 7.3 with `u = log`, `ρ = 1`: `ŷ = x̂ = e^{−t}`, `μ = eᵗ` is admissible
(payoff `−1`), optimal against admissible competitors with positive consumption, decreasing,
uses up the resource and satisfies (7.56). -/
theorem example_7_3_log :
    InfHorizonAdmissible (discountedF 1 fun _ v => Real.log v) (autonomousG fun _ v => -v) 0 1 0
        (fun t => Real.exp (-t)) (fun t => Real.exp (-t)) ∧
      (∀ x y, InfHorizonAdmissible (discountedF 1 fun _ v => Real.log v)
          (autonomousG fun _ v => -v) 0 1 0 x y → (∀ t, 0 < t → 0 < y t) →
        infHorizonPayoff (discountedF 1 fun _ v => Real.log v) 0 x y ≤
          infHorizonPayoff (discountedF 1 fun _ v => Real.log v) 0 (fun t => Real.exp (-t))
            (fun t => Real.exp (-t))) ∧
      Tendsto (fun t => Real.exp (-1 * t) * (1 * Real.exp (1 * t)) * Real.exp (-t)) atTop
        (𝓝 0) := by
  have hx0 : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have hlim : Tendsto (fun T => ∫ t in (0 : ℝ)..T,
      discountedF 1 (fun _ v => Real.log v) t (Real.exp (-t)) (Real.exp (-t))) atTop
      (𝓝 (0 - 1)) := by
    simpa [discountedF] using discounted_integral_lin_tendsto 0
  have hh : InfHorizonAdmissible (discountedF 1 fun _ v => Real.log v) (autonomousG fun _ v => -v)
      0 1 0 (fun t => Real.exp (-t)) (fun t => Real.exp (-t)) :=
    InfHorizonAdmissible.of_continuous (by simp) (by fun_prop)
      (fun t _ => by simpa [autonomousG] using (hasDerivAt_neg t).exp)
      (by simp only [discountedF, Real.log_exp]; fun_prop)
      (by simp only [autonomousG]; fun_prop)
      (fun ε hε => Eventually.of_forall fun t => by linarith [Real.exp_pos (-t)]) ⟨_, hlim⟩
  refine ⟨hh, fun x y hc hy => example_7_3 (μ0 := 1) (u' := fun v => v⁻¹) one_pos
    (strictConcaveOn_log_Ioi.concaveOn) (fun v hv => Real.hasDerivAt_log hv.ne') hh
    (fun t _ => Real.exp_pos _) (fun t _ => by simp [Real.exp_neg]) hx0 hc hy,
    exercise_7_22 hx0⟩

end Hotelling

section Exercise719

/-- Exercise 7.19's payoff flow `2y^{1/2} + x²/2`. -/
noncomputable def ex719F : ℝ → ℝ → ℝ := fun z v => 2 * Real.sqrt v + z ^ 2 / 2

/-- Exercise 7.19's law of motion `−ρxy`. -/
def ex719G (ρ : ℝ) : ℝ → ℝ → ℝ := fun z v => -ρ * z * v

/-- Acemoglu, Exercise 7.19(3), MS p. 304: at the claimed solution (`y = 1`, `x = e^{−ρt}`,
`μ = e^{ρt}`), `Ĥ_y = F_y + μG_y = 1 − ρ`, so (7.52) fails unless `ρ = 1`. -/
theorem exercise_7_19_claimed_violates_7_52 (ρ t : ℝ) :
    HasDerivAt (fun v => ex719F (Real.exp (-ρ * t)) v) 1 1 ∧
      HasDerivAt (fun v => ex719G ρ (Real.exp (-ρ * t)) v) (-ρ * Real.exp (-ρ * t)) 1 ∧
      1 + Real.exp (ρ * t) * (-ρ * Real.exp (-ρ * t)) = 1 - ρ := by
  refine ⟨?_, ?_, ?_⟩
  · change HasDerivAt (fun v => 2 * Real.sqrt v + Real.exp (-ρ * t) ^ 2 / 2) 1 1
    have h := ((Real.hasDerivAt_sqrt one_ne_zero).const_mul 2).add_const
      (Real.exp (-ρ * t) ^ 2 / 2)
    convert h using 1
    norm_num
  · simpa [ex719G] using (hasDerivAt_id' (1 : ℝ)).const_mul (-ρ * Real.exp (-ρ * t))
  · have : Real.exp (ρ * t) * Real.exp (-ρ * t) = 1 := by rw [← Real.exp_add]; simp
    linear_combination (-ρ) * this

/-- Acemoglu, Exercise 7.19(4), MS p. 305: `e^{−ρt}μ(t) = 1` does not tend to `0`, while
`e^{−ρt}μ(t)x(t) = e^{−ρt} → 0` (`ρ > 0`). -/
theorem exercise_7_19_part4 {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ Tendsto (fun t => Real.exp (-ρ * t) * Real.exp (ρ * t)) atTop (𝓝 0) ∧
      Tendsto (fun t => Real.exp (-ρ * t) * Real.exp (ρ * t) * Real.exp (-ρ * t)) atTop
        (𝓝 0) := by
  have he : ∀ t, Real.exp (-ρ * t) * Real.exp (ρ * t) = 1 := fun t => by
    rw [← Real.exp_add]; simp
  simp_rw [he, one_mul]
  refine ⟨fun h => ?_, ?_⟩
  · have := tendsto_nhds_unique h tendsto_const_nhds
    norm_num at this
  · have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hρ)
    simpa [Function.comp_def, neg_mul] using this

/-- `∫_0^T e^{−kt} = (1 − e^{−kT})/k` for `k ≠ 0`. -/
theorem ex719_integral_exp {k : ℝ} (hk : k ≠ 0) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, Real.exp (-k * t) = (1 - Real.exp (-k * T)) / k := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt (fun s => -Real.exp (-k * s) / k)
      (Real.exp (-k * t)) t := by
    intro t _
    have h0 : HasDerivAt (fun s => -k * s) (-k) t := by
      simpa using (hasDerivAt_id t).const_mul (-k)
    have h : HasDerivAt (fun s => -Real.exp (-k * s) / k) (-(Real.exp (-k * t) * (-k)) / k) t :=
      (h0.exp.neg).div_const k
    convert h using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  field_simp
  simp
  ring

/-- Acemoglu, Exercise 7.19, MS pp. 304–305: a constant control `c > 0` (with
`x(t) = e^{−ρct}`) is admissible with payoff `2√c/ρ + 1/(2ρ(1 + 2c))`. -/
theorem exercise_7_19_constant {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c) :
    InfHorizonAdmissible (discountedF ρ ex719F) (autonomousG (ex719G ρ)) 0 1 0
        (fun t => Real.exp (-(ρ * c) * t)) (fun _ => c) ∧
      infHorizonPayoff (discountedF ρ ex719F) 0 (fun t => Real.exp (-(ρ * c) * t)) (fun _ => c) =
        2 * Real.sqrt c / ρ + 1 / (2 * (ρ + 2 * ρ * c)) := by
  have hk : ρ + 2 * ρ * c ≠ 0 := by positivity
  have hflow : ∀ t, discountedF ρ ex719F t (Real.exp (-(ρ * c) * t)) c =
      2 * Real.sqrt c * Real.exp (-ρ * t) + 1 / 2 * Real.exp (-(ρ + 2 * ρ * c) * t) := by
    intro t
    simp only [discountedF, ex719F]
    rw [← Real.exp_nat_mul]
    push_cast
    rw [mul_add, ← mul_assoc, mul_comm (Real.exp (-ρ * t)) 2, mul_div_assoc', ← Real.exp_add]
    ring_nf
  have hint : ∀ T, ∫ t in (0 : ℝ)..T, discountedF ρ ex719F t (Real.exp (-(ρ * c) * t)) c =
      2 * Real.sqrt c * ((1 - Real.exp (-ρ * T)) / ρ) +
        1 / 2 * ((1 - Real.exp (-(ρ + 2 * ρ * c) * T)) / (ρ + 2 * ρ * c)) := by
    intro T
    simp_rw [hflow]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ex719_integral_exp hρ.ne', ex719_integral_exp hk]
  have he : ∀ k : ℝ, 0 < k → Tendsto (fun T : ℝ => Real.exp (-k * T)) atTop (𝓝 0) := by
    intro k hk
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hk)
    simpa [Function.comp_def, neg_mul] using this
  have hlim : Tendsto (fun T => ∫ t in (0 : ℝ)..T,
      discountedF ρ ex719F t (Real.exp (-(ρ * c) * t)) c) atTop
      (𝓝 (2 * Real.sqrt c / ρ + 1 / (2 * (ρ + 2 * ρ * c)))) := by
    simp_rw [hint]
    have h1 := ((((he ρ hρ).const_sub 1).div_const ρ).const_mul (2 * Real.sqrt c)).add
      ((((he (ρ + 2 * ρ * c) (by positivity)).const_sub 1).div_const (ρ + 2 * ρ * c)).const_mul
        (1 / 2))
    have hv : 2 * Real.sqrt c * ((1 - 0) / ρ) + 1 / 2 * ((1 - 0) / (ρ + 2 * ρ * c)) =
        2 * Real.sqrt c / ρ + 1 / (2 * (ρ + 2 * ρ * c)) := by
      simp only [sub_zero]
      field_simp
    rw [hv] at h1
    exact h1
  refine ⟨InfHorizonAdmissible.of_continuous (by simp) (by fun_prop) (fun t _ => ?_)
    (by simp only [discountedF, ex719F]; fun_prop) (by simp only [autonomousG, ex719G]; fun_prop)
    (fun ε hε => Eventually.of_forall fun t => by linarith [Real.exp_pos (-(ρ * c) * t)])
    ⟨_, hlim⟩, infHorizonPayoff_eq_of_tendsto hlim⟩
  have h0 : HasDerivAt (fun s => -(ρ * c) * s) (-(ρ * c)) t := by
    simpa using (hasDerivAt_id t).const_mul (-(ρ * c))
  have hval : autonomousG (ex719G ρ) t (Real.exp (-(ρ * c) * t)) c =
      Real.exp (-(ρ * c) * t) * (-(ρ * c)) := by
    simp only [autonomousG, ex719G]
    ring
  rw [hval]
  exact h0.exp

/-- Acemoglu, Exercise 7.19(3), MS p. 304: false as printed. The problem has no optimal pair at
all: constant controls give payoffs at least `2√c/ρ`, which is unbounded. -/
theorem exercise_7_19_no_optimum {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ ∃ x y, InfHorizonOptimal (discountedF ρ ex719F) (autonomousG (ex719G ρ)) 0 1 0 x y := by
  rintro ⟨x, y, hopt⟩
  set P := infHorizonPayoff (discountedF ρ ex719F) 0 x y
  set c := (ρ * (|P| + 1) / 2) ^ 2 with hcdef
  have hc : 0 < c := by positivity
  obtain ⟨hadm, hpay⟩ := exercise_7_19_constant hρ hc
  have := hopt.2 _ _ hadm
  rw [hpay] at this
  have hsq : Real.sqrt c = ρ * (|P| + 1) / 2 := Real.sqrt_sq (by positivity)
  rw [hsq] at this
  have h1 : 2 * (ρ * (|P| + 1) / 2) / ρ = |P| + 1 := by field_simp
  have h2 : 0 < 1 / (2 * (ρ + 2 * ρ * c)) := by positivity
  have h3 := le_abs_self P
  linarith

end Exercise719

end Acemoglu.OptimalControl
