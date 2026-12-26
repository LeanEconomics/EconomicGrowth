/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Bénabou: stratification and the dynamics of inequality (Acemoglu §21.6.3, Exercises 21.14–21.17)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 21, subsection 21.6.3
(MS pp. 902–906) and Exercises 21.14–21.17 (MS p. 921).

Human capital is log-normal, `ln h ~ N(m, Δ²)`, and aggregated by the power mean (21.57) with
exponent `ρ = (σ-1)/σ`. Everything is computed with Mathlib's `gaussianReal` and its
moment-generating function `mgf_gaussianReal`.

* `section_21_6_3_log_output`: `ln H = m + ((σ-1)/σ) Δ²/2`, hence `ln Y(t) = m_t + ((σ-1)/σ) Δ_t²/2`
  (MS p. 906); `section_21_6_3_mean_preserving_spread`: at a given mean of `h`,
  `ln H = ln E h - Δ²/(2σ)` (a spread lowers `H` iff `σ > 0`, MS p. 903).
* Limits in `σ` (MS pp. 902–903): `section_21_6_3_sigma_top` (`σ → ∞`: the mean),
  `section_21_6_3_sigma_zero_left` (`σ → 0⁻`: `ln H → ∞`, the maximum of an unbounded
  log-normal), and the printed claim "`σ → -∞` gives the maximum" refuted twice:
  `section_21_6_3_sigma_bot_printed_false` (log-normal: `ln H` stays bounded) and
  `section_21_6_3_two_point_printed_false` (two-point population `{1, 2}`: the limit is the mean
  `3/2`, not `2`) — survey error 4. `section_21_6_3_two_point_sigma_bot` gives the limit.
* Exercise 21.15 (log-normal closure): `benabou_gaussian_closure`, `exercise_21_15_segregation`,
  `exercise_21_15_integration`.
* Exercise 21.16, (21.63)–(21.64): `exercise_21_16_segregation`, `exercise_21_16_integration`.
* One-step comparison (MS p. 905): `section_21_6_3_one_step`.
* Stationary variances and means (MS pp. 905–906): `section_21_6_3_variance_limits`,
  `section_21_6_3_mean_limits` (with `m∞` and the corrected `m̂∞`, whose printed form has `s²` for
  `ω²` — survey misprint 12; it is on MS p. 906), `section_21_6_3_logY_limits`, helper
  `benabou_affine_forced_tendsto`.
* Exercise 21.17: `exercise_21_17` (exact condition for `ln Ŷ(∞) > ln Y(∞)`),
  `exercise_21_17_integration_wins`, `exercise_21_17_segregation_wins`.
* Exercise 21.14 (core only): `exercise_21_14_not_quasiconcave` — for `σ < 0` (`ρ > 1`) the
  aggregator is not quasi-concave, so it cannot serve as a production function with interior
  cost-minimising input demands.
-/

namespace Acemoglu.DevelopmentTraps

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

section Benabou

/-- The exponent of the power mean (21.57): `ρ = (σ-1)/σ`. -/
noncomputable def benabou_rho (σ : ℝ) : ℝ := (σ - 1) / σ

/-- A square as a nonnegative real (a variance factor). -/
def benabou_sqNN (a : ℝ) : ℝ≥0 := ⟨a ^ 2, sq_nonneg a⟩

/-- The log of the aggregate (21.57) for a log-normal population: `m + ρ Δ²/2`. -/
noncomputable def benabou_logH (m v σ : ℝ) : ℝ := m + benabou_rho σ * v / 2

/-- The aggregate (21.57) of a human-capital profile `h` on a population `P`:
`(∫ h^ρ dP)^{1/ρ}`. -/
noncomputable def benabou_H {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → ℝ)
    (σ : ℝ) : ℝ :=
  (∫ ω, h ω ^ benabou_rho σ ∂P) ^ (1 / benabou_rho σ)

/-- Acemoglu, §21.6.3, MS p. 906: if `ln h ~ N(m, Δ²)` then `ln H = m + ((σ-1)/σ) Δ²/2`
(`σ ≠ 0, 1`); with `Y = H` this is `ln Y(t) = m_t + ((σ-1)/σ) Δ_t²/2`. -/
theorem section_21_6_3_log_output {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {m : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal m v) P) {σ : ℝ} (hσ0 : σ ≠ 0)
    (hσ1 : σ ≠ 1) :
    Real.log (benabou_H P (fun ω => Real.exp (X ω)) σ) = benabou_logH m v σ := by
  have hρ : benabou_rho σ ≠ 0 := by
    unfold benabou_rho; exact div_ne_zero (sub_ne_zero.mpr hσ1) hσ0
  have hint : ∫ ω, Real.exp (X ω) ^ benabou_rho σ ∂P =
      Real.exp (m * benabou_rho σ + v * benabou_rho σ ^ 2 / 2) := by
    rw [← mgf_gaussianReal hX]
    unfold mgf
    congr 1
    funext ω
    rw [← Real.exp_mul, mul_comm]
  unfold benabou_H benabou_logH
  rw [hint, Real.log_rpow (Real.exp_pos _), Real.log_exp]
  field_simp

/-- Acemoglu, §21.6.3, MS p. 903: at a given mean `E h = exp(m + Δ²/2)`,
`ln H = ln E h - Δ²/(2σ)`; so a mean-preserving spread (larger `Δ²`) lowers `H` iff `σ > 0`. -/
theorem section_21_6_3_mean_preserving_spread {m v σ : ℝ} (hσ : σ ≠ 0) :
    benabou_logH m v σ = (m + v / 2) - v / (2 * σ) ∧
      (0 < σ → ∀ m' v', v < v' → m' + v' / 2 = m + v / 2 →
        benabou_logH m' v' σ < benabou_logH m v σ) ∧
      (σ < 0 → ∀ m' v', v < v' → m' + v' / 2 = m + v / 2 →
        benabou_logH m v σ < benabou_logH m' v' σ) := by
  have key : ∀ m v, benabou_logH m v σ = (m + v / 2) - v / (2 * σ) := by
    intro m v; unfold benabou_logH benabou_rho; field_simp; ring
  refine ⟨key m v, fun hs m' v' hv hmean => ?_, fun hs m' v' hv hmean => ?_⟩
  · rw [key, key, hmean, sub_lt_sub_iff_left, div_lt_div_iff_of_pos_right (by linarith)]
    exact hv
  · rw [key, key, hmean, sub_lt_sub_iff_left]
    have : v' / (2 * σ) - v / (2 * σ) < 0 := by
      rw [← sub_div]; exact div_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith

theorem benabou_rho_tendsto_atTop : Tendsto benabou_rho atTop (𝓝 1) := by
  have : Tendsto (fun σ : ℝ => 1 - σ⁻¹) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_inv_atTop_zero
  rw [sub_zero] at this
  apply this.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
  unfold benabou_rho; field_simp

theorem benabou_rho_tendsto_atBot : Tendsto benabou_rho atBot (𝓝 1) := by
  have : Tendsto (fun σ : ℝ => 1 - σ⁻¹) atBot (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_inv_atBot_zero
  rw [sub_zero] at this
  apply this.congr'
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with σ hσ
  have := hσ.ne
  unfold benabou_rho; field_simp

/-- Acemoglu, §21.6.3, MS p. 902: as `σ → ∞` (perfect substitutes) `ln H → m + Δ²/2 = ln E h`. -/
theorem section_21_6_3_sigma_top (m v : ℝ) :
    Tendsto (fun σ => benabou_logH m v σ) atTop (𝓝 (m + v / 2)) := by
  have := (tendsto_const_nhds (x := m)).add
    ((benabou_rho_tendsto_atTop.mul_const v).div_const 2)
  rw [one_mul] at this
  exact this

/-- Acemoglu, §21.6.3, MS p. 903 (corrected): as `σ → 0⁻` the exponent `ρ → +∞` and, for
`Δ² > 0`, `ln H → +∞`, the log of the (infinite) maximum of a log-normal population. -/
theorem section_21_6_3_sigma_zero_left (m : ℝ) {v : ℝ} (hv : 0 < v) :
    Tendsto (fun σ => benabou_logH m v σ) (𝓝[<] 0) atTop := by
  have hρ : Tendsto benabou_rho (𝓝[<] 0) atTop := by
    have : Tendsto (fun σ : ℝ => 1 + -σ⁻¹) (𝓝[<] 0) atTop :=
      tendsto_atTop_add_const_left _ 1 (tendsto_neg_atBot_atTop.comp tendsto_inv_nhdsLT_zero)
    apply this.congr'
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have : σ ≠ 0 := (mem_Iio.mp hσ).ne
    unfold benabou_rho; field_simp; ring
  have h2 : Tendsto (fun σ => benabou_rho σ * v / 2) (𝓝[<] 0) atTop :=
    (hρ.atTop_mul_const hv).atTop_div_const two_pos
  exact tendsto_atTop_add_const_left _ m h2

/-- Acemoglu, §21.6.3, MS p. 903: "in the extreme case `σ → -∞`, `H = max_i h_i`" is false. For a
log-normal population with `Δ² > 0` the maximum is unbounded, yet `ln H` converges to the finite
`m + Δ²/2` (the log mean): it does not tend to `+∞`. -/
theorem section_21_6_3_sigma_bot_printed_false (m : ℝ) {v : ℝ} :
    ¬ Tendsto (fun σ => benabou_logH m v σ) atBot atTop := by
  intro h
  have hlim : Tendsto (fun σ => benabou_logH m v σ) atBot (𝓝 (m + v / 2)) := by
    have := (tendsto_const_nhds (x := m)).add
      ((benabou_rho_tendsto_atBot.mul_const v).div_const 2)
    rw [one_mul] at this
    exact this
  exact not_tendsto_nhds_of_tendsto_atTop h _ hlim

/-- The power mean of the two-point population `{1, 2}` with equal weights. -/
noncomputable def benabou_twoPoint (σ : ℝ) : ℝ :=
  (1 / 2 * 1 ^ benabou_rho σ + 1 / 2 * 2 ^ benabou_rho σ) ^ (1 / benabou_rho σ)

/-- Two-point population `{1, 2}`: as `σ → -∞` the aggregate tends to the mean `3/2`. -/
theorem section_21_6_3_two_point_sigma_bot :
    Tendsto benabou_twoPoint atBot (𝓝 (3 / 2)) := by
  have hc : ContinuousAt
      (fun ρ : ℝ => (1 / 2 * (1 : ℝ) ^ ρ + 1 / 2 * (2 : ℝ) ^ ρ) ^ (1 / ρ)) 1 := by
    apply ContinuousAt.rpow
    · apply Continuous.continuousAt
      have h2 : Continuous (fun ρ : ℝ => (2 : ℝ) ^ ρ) :=
        continuous_const.rpow continuous_id (fun _ => Or.inl two_ne_zero)
      have h1 : Continuous (fun ρ : ℝ => (1 : ℝ) ^ ρ) :=
        continuous_const.rpow continuous_id (fun _ => Or.inl one_ne_zero)
      exact (h1.const_smul (1 / 2 : ℝ)).add (h2.const_smul (1 / 2 : ℝ))
    · exact (continuousAt_const.div continuousAt_id one_ne_zero)
    · left; norm_num
  have h := hc.tendsto.comp benabou_rho_tendsto_atBot
  have hv : ((1 / 2 * (1 : ℝ) ^ (1 : ℝ) + 1 / 2 * (2 : ℝ) ^ (1 : ℝ)) ^ (1 / (1 : ℝ))) = 3 / 2 := by
    norm_num
  rw [hv] at h
  exact h

/-- Acemoglu, §21.6.3, MS p. 903: refutation of "`σ → -∞` gives `H = max_i h_i`" on the two-point
population `{1, 2}`: the limit is `3/2`, not the maximum `2`. -/
theorem section_21_6_3_two_point_printed_false :
    ¬ Tendsto benabou_twoPoint atBot (𝓝 2) := by
  intro h
  have := tendsto_nhds_unique h section_21_6_3_two_point_sigma_bot
  norm_num at this

/-- Exercise 21.15, the closure step: if `X ~ N(m, v)` and `Z ~ N(μ_z, w)` are independent, then
`c + a X + Z ~ N(c + a m + μ_z, a² v + w)`. -/
theorem benabou_gaussian_closure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Z : Ω → ℝ} {m μz : ℝ} {v w : ℝ≥0} (hX : HasLaw X (gaussianReal m v) P)
    (hZ : HasLaw Z (gaussianReal μz w) P) (hXZ : IndepFun X Z P) (a c : ℝ) :
    HasLaw (fun ω => c + a * X ω + Z ω)
      (gaussianReal (c + a * m + μz) (benabou_sqNN a * v + w)) P := by
  have hY := gaussianReal_const_mul hX a
  have hYZ : IndepFun (fun ω => a * X ω) Z P :=
    hXZ.comp (φ := fun x => a * x) (ψ := id) (measurable_const_mul a) measurable_id
  have hsum := gaussianReal_add_gaussianReal_of_indepFun hYZ hY hZ
  have hlaw : HasLaw ((fun ω => a * X ω) + Z)
      (gaussianReal (a * m + μz) (benabou_sqNN a * v + w)) P :=
    ⟨hY.aemeasurable.add hZ.aemeasurable, hsum⟩
  have hc := gaussianReal_const_add hlaw c
  have hf : (fun ω => c + ((fun ω => a * X ω) + Z) ω) = fun ω => c + a * X ω + Z ω := by
    funext ω; simp only [Pi.add_apply]; ring
  rw [hf, show a * m + μz + c = c + a * m + μz by ring] at hc
  exact hc

/-- The shock `ln ξ ~ N(-ω²/2, ω²)` of (21.59), so that `E ξ = 1`. -/
noncomputable def benabou_shockLaw (ω : ℝ) : Measure ℝ :=
  gaussianReal (-(ω ^ 2) / 2) (benabou_sqNN ω)

/-- Acemoglu, Exercise 21.15 / (21.60) under full segregation (21.61), MS pp. 904, 921: if
`ln h(t) ~ N(m, Δ²)` and `ln ξ` is independent with law (21.59), then
`ln h(t+1) = ln B + (α+β) ln h(t) + γ ln H(t) + ln ξ` is again normal. -/
theorem exercise_21_15_segregation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Z : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal m v) P) {ω : ℝ}
    (hZ : HasLaw Z (benabou_shockLaw ω) P) (hXZ : IndepFun X Z P) (B α β γ lnH : ℝ) :
    HasLaw (fun s => Real.log B + γ * lnH + (α + β) * X s + Z s)
      (gaussianReal (Real.log B + γ * lnH + (α + β) * m + -(ω ^ 2) / 2)
        (benabou_sqNN (α + β) * v + benabou_sqNN ω)) P :=
  benabou_gaussian_closure hX hZ hXZ (α + β) (Real.log B + γ * lnH)

/-- Acemoglu, Exercise 21.15 / (21.60) under full integration (21.62), MS pp. 904, 921:
`ln h(t+1) = ln B + α ln h(t) + β ln N(t) + γ ln H(t) + ln ξ` is again normal. -/
theorem exercise_21_15_integration {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Z : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal m v) P) {ω : ℝ}
    (hZ : HasLaw Z (benabou_shockLaw ω) P) (hXZ : IndepFun X Z P) (B α β γ lnN lnH : ℝ) :
    HasLaw (fun s => Real.log B + β * lnN + γ * lnH + α * X s + Z s)
      (gaussianReal (Real.log B + β * lnN + γ * lnH + α * m + -(ω ^ 2) / 2)
        (benabou_sqNN α * v + benabou_sqNN ω)) P :=
  benabou_gaussian_closure hX hZ hXZ α (Real.log B + β * lnN + γ * lnH)

/-- (21.63), mean under segregation. -/
noncomputable def benabou_segMean (B ω α β γ σ m v : ℝ) : ℝ :=
  Real.log B - ω ^ 2 / 2 + (α + β + γ) * m + γ * benabou_rho σ * v / 2

/-- (21.63), variance under segregation. -/
def benabou_segVar (ω α β v : ℝ) : ℝ := (α + β) ^ 2 * v + ω ^ 2

/-- (21.64), mean under integration. -/
noncomputable def benabou_intMean (B ω α β γ σ ε m v : ℝ) : ℝ :=
  Real.log B - ω ^ 2 / 2 + (α + β + γ) * m + (γ * benabou_rho σ + β * benabou_rho ε) * v / 2

/-- (21.64), variance under integration. -/
def benabou_intVar (ω α v : ℝ) : ℝ := α ^ 2 * v + ω ^ 2

/-- Acemoglu, Exercise 21.16 / (21.63), MS pp. 905, 921: under full segregation, with
`ln H(t) = m + ρ_σ Δ²/2` (`section_21_6_3_log_output`), `ln h(t+1) ~ N(m_{t+1}, Δ²_{t+1})` with
`m_{t+1} = ln B - ω²/2 + (α+β+γ) m_t + γ ρ_σ Δ_t²/2` and `Δ²_{t+1} = (α+β)² Δ_t² + ω²`. -/
theorem exercise_21_16_segregation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Z : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal m v) P) {ω : ℝ}
    (hZ : HasLaw Z (benabou_shockLaw ω) P) (hXZ : IndepFun X Z P) (B α β γ σ : ℝ) :
    HasLaw (fun s => Real.log B + γ * benabou_logH m v σ + (α + β) * X s + Z s)
      (gaussianReal (benabou_segMean B ω α β γ σ m v)
        (benabou_sqNN (α + β) * v + benabou_sqNN ω)) P ∧
      ((benabou_sqNN (α + β) * v + benabou_sqNN ω : ℝ≥0) : ℝ) =
        benabou_segVar ω α β v := by
  have h := exercise_21_15_segregation hX hZ hXZ B α β γ (benabou_logH m v σ)
  refine ⟨?_, by
    rw [NNReal.coe_add, NNReal.coe_mul]; rfl⟩
  convert h using 2
  unfold benabou_segMean benabou_logH; ring

/-- Acemoglu, Exercise 21.16 / (21.64), MS pp. 905, 921: under full integration, with
`ln N(t) = m + ρ_ε Δ²/2` and `ln H(t) = m + ρ_σ Δ²/2`,
`m̂_{t+1} = ln B - ω²/2 + (α+β+γ) m̂_t + (γ ρ_σ + β ρ_ε) Δ̂_t²/2` and
`Δ̂²_{t+1} = α² Δ̂_t² + ω²`. -/
theorem exercise_21_16_integration {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Z : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal m v) P) {ω : ℝ}
    (hZ : HasLaw Z (benabou_shockLaw ω) P) (hXZ : IndepFun X Z P) (B α β γ σ ε : ℝ) :
    HasLaw (fun s => Real.log B + β * benabou_logH m v ε + γ * benabou_logH m v σ +
        α * X s + Z s)
      (gaussianReal (benabou_intMean B ω α β γ σ ε m v)
        (benabou_sqNN α * v + benabou_sqNN ω)) P ∧
      ((benabou_sqNN α * v + benabou_sqNN ω : ℝ≥0) : ℝ) =
        benabou_intVar ω α v := by
  have h := exercise_21_15_integration hX hZ hXZ B α β γ (benabou_logH m v ε)
    (benabou_logH m v σ)
  refine ⟨?_, by
    rw [NNReal.coe_add, NNReal.coe_mul]; rfl⟩
  convert h using 2
  unfold benabou_intMean benabou_logH; ring

/-- Acemoglu, §21.6.3, MS p. 905: starting from the same `(m_t, Δ_t²)` with `Δ_t² > 0`,
`0 < ε < 1`, `β > 0`, `α ≥ 0`: `m̂_{t+1} < m_{t+1}` and `Δ̂²_{t+1} < Δ²_{t+1}`. -/
theorem section_21_6_3_one_step {B ω α β γ σ ε m v : ℝ} (hv : 0 < v) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hα : 0 ≤ α) (hβ : 0 < β) :
    benabou_intMean B ω α β γ σ ε m v < benabou_segMean B ω α β γ σ m v ∧
      benabou_intVar ω α v < benabou_segVar ω α β v := by
  have hρε : benabou_rho ε < 0 := div_neg_of_neg_of_pos (by linarith) hε0
  constructor
  · unfold benabou_intMean benabou_segMean
    nlinarith [mul_pos hβ hv, mul_neg_of_pos_of_neg (mul_pos hβ hv) hρε]
  · unfold benabou_intVar benabou_segVar
    nlinarith [mul_pos (mul_pos hβ (by linarith : 0 < 2 * α + β)) hv]

/-- If `x_{t+1} = a x_t + u_t` with `0 ≤ a < 1` and `u_t → U`, then `x_t → U/(1-a)`. -/
theorem benabou_affine_forced_tendsto {a U : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {u x : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 U)) (hx : ∀ t, x (t + 1) = a * x t + u t) :
    Tendsto x atTop (𝓝 (U / (1 - a))) := by
  set L := U / (1 - a) with hL
  have hLfix : L = a * L + U := by rw [hL]; field_simp [show 1 - a ≠ 0 by linarith]; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1a : 0 < 1 - a := by linarith
  have hκ : 0 < ε * (1 - a) / 2 := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu _ hκ
  have hstep : ∀ k, |x (N + k) - L| ≤ a ^ k * |x N - L| + ε / 2 := by
    intro k
    induction k with
    | zero => simp; linarith
    | succ k ih =>
      have hd := hN (N + k) (by omega)
      rw [Real.dist_eq] at hd
      have heq : x (N + (k + 1)) - L = a * (x (N + k) - L) + (u (N + k) - U) := by
        rw [show N + (k + 1) = N + k + 1 by ring, hx]; linarith [hLfix]
      rw [heq]
      calc |a * (x (N + k) - L) + (u (N + k) - U)|
          ≤ |a * (x (N + k) - L)| + |u (N + k) - U| := abs_add_le _ _
        _ = a * |x (N + k) - L| + |u (N + k) - U| := by rw [abs_mul, abs_of_nonneg ha0]
        _ ≤ a * (a ^ k * |x N - L| + ε / 2) + ε * (1 - a) / 2 := by
          gcongr
        _ = a ^ (k + 1) * |x N - L| + ε / 2 := by ring
  have hpow : Tendsto (fun k => a ^ k * |x N - L|) atTop (𝓝 (0 * |x N - L|)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).mul_const _
  rw [zero_mul] at hpow
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hpow (ε / 2) (half_pos hε)
  refine ⟨N + K, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
  have h1 := hK k (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  rw [Real.dist_eq]
  linarith [hstep k]

/-- Acemoglu, §21.6.3, MS p. 905: stationary variances `Δ∞² = ω²/(1-(α+β)²)` and
`Δ̂∞² = ω²/(1-α²)`. -/
noncomputable def benabou_segVarInf (ω α β : ℝ) : ℝ := ω ^ 2 / (1 - (α + β) ^ 2)

noncomputable def benabou_intVarInf (ω α : ℝ) : ℝ := ω ^ 2 / (1 - α ^ 2)

/-- Acemoglu, §21.6.3, MS p. 905: `Δ∞² > Δ̂∞²` (segregation raises long-run inequality). -/
theorem benabou_varInf_lt {ω α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hαβ : α + β < 1)
    (hω : ω ≠ 0) : benabou_intVarInf ω α < benabou_segVarInf ω α β := by
  unfold benabou_intVarInf benabou_segVarInf
  have hω2 : 0 < ω ^ 2 := by positivity
  exact div_lt_div_of_pos_left hω2 (by nlinarith) (by nlinarith)

/-- Acemoglu, §21.6.3, MS p. 905: with `0 ≤ α`, `0 < β`, `α + β < 1`, both variance recursions
converge from any start, to `Δ∞²` and `Δ̂∞²`, and `Δ∞² > Δ̂∞²` when `ω ≠ 0`. -/
theorem section_21_6_3_variance_limits {ω α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hαβ : α + β < 1)
    (hω : ω ≠ 0) {v vh : ℕ → ℝ} (hv : ∀ t, v (t + 1) = benabou_segVar ω α β (v t))
    (hvh : ∀ t, vh (t + 1) = benabou_intVar ω α (vh t)) :
    Tendsto v atTop (𝓝 (benabou_segVarInf ω α β)) ∧
      Tendsto vh atTop (𝓝 (benabou_intVarInf ω α)) ∧
      benabou_intVarInf ω α < benabou_segVarInf ω α β := by
  have h1 : (α + β) ^ 2 < 1 := by nlinarith
  have h2 : α ^ 2 < 1 := by nlinarith
  refine ⟨benabou_affine_forced_tendsto (x := v) (u := fun _ => ω ^ 2) (sq_nonneg _) h1
      tendsto_const_nhds (fun t => by rw [hv]; rfl),
    benabou_affine_forced_tendsto (x := vh) (u := fun _ => ω ^ 2) (sq_nonneg _) h2
      tendsto_const_nhds (fun t => by rw [hvh]; rfl), benabou_varInf_lt hα hβ hαβ hω⟩

/-- Acemoglu, §21.6.3, MS p. 906: the stationary mean under segregation,
`m∞ = [ln B - ω²/2 + γ ρ_σ ω²/(2(1-(α+β)²))]/(1-(α+β+γ))`. -/
noncomputable def benabou_segMeanInf (B ω α β γ σ : ℝ) : ℝ :=
  (Real.log B - ω ^ 2 / 2 + γ * benabou_rho σ * benabou_segVarInf ω α β / 2) / (1 - (α + β + γ))

/-- Acemoglu, §21.6.3, MS p. 906, corrected (the book prints `s²` for `ω²`):
`m̂∞ = [ln B - ω²/2 + (γ ρ_σ + β ρ_ε) ω²/(2(1-α²))]/(1-(α+β+γ))`. -/
noncomputable def benabou_intMeanInf (B ω α β γ σ ε : ℝ) : ℝ :=
  (Real.log B - ω ^ 2 / 2 + (γ * benabou_rho σ + β * benabou_rho ε) * benabou_intVarInf ω α / 2) /
    (1 - (α + β + γ))

/-- Acemoglu, §21.6.3, MS p. 906: with `α, γ ≥ 0`, `β > 0`, `α + β + γ < 1`, the means converge
to `m∞` and (corrected) `m̂∞` from any start. -/
theorem section_21_6_3_mean_limits {B ω α β γ σ ε : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 ≤ γ)
    (habg : α + β + γ < 1) {m v mh vh : ℕ → ℝ}
    (hm : ∀ t, m (t + 1) = benabou_segMean B ω α β γ σ (m t) (v t))
    (hv : ∀ t, v (t + 1) = benabou_segVar ω α β (v t))
    (hmh : ∀ t, mh (t + 1) = benabou_intMean B ω α β γ σ ε (mh t) (vh t))
    (hvh : ∀ t, vh (t + 1) = benabou_intVar ω α (vh t)) :
    Tendsto m atTop (𝓝 (benabou_segMeanInf B ω α β γ σ)) ∧
      Tendsto mh atTop (𝓝 (benabou_intMeanInf B ω α β γ σ ε)) := by
  have h1 : (α + β) ^ 2 < 1 := by nlinarith
  have h2 : α ^ 2 < 1 := by nlinarith
  have hvl := benabou_affine_forced_tendsto (x := v) (u := fun _ => ω ^ 2) (sq_nonneg _) h1
    tendsto_const_nhds (fun t => by rw [hv]; rfl)
  have hvhl := benabou_affine_forced_tendsto (x := vh) (u := fun _ => ω ^ 2) (sq_nonneg _) h2
    tendsto_const_nhds (fun t => by rw [hvh]; rfl)
  constructor
  · refine benabou_affine_forced_tendsto (by linarith) habg
      (((tendsto_const_nhds (x := Real.log B - ω ^ 2 / 2)).add
        ((hvl.const_mul (γ * benabou_rho σ)).div_const 2))) (fun t => ?_)
    rw [hm]; unfold benabou_segMean; ring
  · refine benabou_affine_forced_tendsto (by linarith) habg
      (((tendsto_const_nhds (x := Real.log B - ω ^ 2 / 2)).add
        ((hvhl.const_mul (γ * benabou_rho σ + β * benabou_rho ε)).div_const 2))) (fun t => ?_)
    rw [hmh]; unfold benabou_intMean; ring

/-- Long-run log income under segregation: `ln Y(∞) = m∞ + ρ_σ Δ∞²/2`. -/
noncomputable def benabou_logYseg (B ω α β γ σ : ℝ) : ℝ :=
  benabou_logH (benabou_segMeanInf B ω α β γ σ) (benabou_segVarInf ω α β) σ

/-- Long-run log income under integration: `ln Ŷ(∞) = m̂∞ + ρ_σ Δ̂∞²/2`. -/
noncomputable def benabou_logYint (B ω α β γ σ ε : ℝ) : ℝ :=
  benabou_logH (benabou_intMeanInf B ω α β γ σ ε) (benabou_intVarInf ω α) σ

/-- Acemoglu, §21.6.3, MS p. 906: `ln Y(t) = m_t + ρ_σ Δ_t²/2` converges to `ln Y(∞)` and
`ln Ŷ(t)` to `ln Ŷ(∞)`. -/
theorem section_21_6_3_logY_limits {B ω α β γ σ ε : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 ≤ γ)
    (habg : α + β + γ < 1) {m v mh vh : ℕ → ℝ}
    (hm : ∀ t, m (t + 1) = benabou_segMean B ω α β γ σ (m t) (v t))
    (hv : ∀ t, v (t + 1) = benabou_segVar ω α β (v t))
    (hmh : ∀ t, mh (t + 1) = benabou_intMean B ω α β γ σ ε (mh t) (vh t))
    (hvh : ∀ t, vh (t + 1) = benabou_intVar ω α (vh t)) :
    Tendsto (fun t => benabou_logH (m t) (v t) σ) atTop (𝓝 (benabou_logYseg B ω α β γ σ)) ∧
      Tendsto (fun t => benabou_logH (mh t) (vh t) σ) atTop
        (𝓝 (benabou_logYint B ω α β γ σ ε)) := by
  have h1 : (α + β) ^ 2 < 1 := by nlinarith
  have h2 : α ^ 2 < 1 := by nlinarith
  have hvl := benabou_affine_forced_tendsto (x := v) (u := fun _ => ω ^ 2) (sq_nonneg _) h1
    tendsto_const_nhds (fun t => by rw [hv]; rfl)
  have hvhl := benabou_affine_forced_tendsto (x := vh) (u := fun _ => ω ^ 2) (sq_nonneg _) h2
    tendsto_const_nhds (fun t => by rw [hvh]; rfl)
  obtain ⟨hml, hmhl⟩ := section_21_6_3_mean_limits hα hβ hγ habg hm hv hmh hvh
  unfold benabou_logYseg benabou_logYint benabou_logH
  exact ⟨hml.add ((hvl.const_mul _).div_const 2), hmhl.add ((hvhl.const_mul _).div_const 2)⟩

/-- Acemoglu, Exercise 21.17, MS p. 921: long-run income is higher under full integration iff
`(1-α-β) ρ_σ (Δ̂∞² - Δ∞²) + β ρ_ε Δ̂∞² > 0`, where `ρ_σ = (σ-1)/σ`, `ρ_ε = (ε-1)/ε`. -/
theorem exercise_21_17 {B ω α β γ σ ε : ℝ} (habg : α + β + γ < 1) :
    benabou_logYseg B ω α β γ σ < benabou_logYint B ω α β γ σ ε ↔
      0 < (1 - α - β) * benabou_rho σ * (benabou_intVarInf ω α - benabou_segVarInf ω α β) +
        β * benabou_rho ε * benabou_intVarInf ω α := by
  have hd : 0 < 1 - (α + β + γ) := by linarith
  have key : benabou_logYint B ω α β γ σ ε - benabou_logYseg B ω α β γ σ =
      ((1 - α - β) * benabou_rho σ * (benabou_intVarInf ω α - benabou_segVarInf ω α β) +
        β * benabou_rho ε * benabou_intVarInf ω α) / (2 * (1 - (α + β + γ))) := by
    unfold benabou_logYint benabou_logYseg benabou_logH benabou_intMeanInf benabou_segMeanInf
    field_simp
    ring
  rw [← sub_pos, key]
  constructor
  · intro h; exact (div_pos_iff_of_pos_right (by linarith)).mp h
  · intro h; exact div_pos h (by linarith)

/-- Exercise 21.17, a sufficient condition: with strong aggregate complementarity `0 < σ < 1` and
no neighbourhood penalty (`ε ≥ 1`), integration gives higher long-run income. -/
theorem exercise_21_17_integration_wins {B ω α β γ σ ε : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hγ : 0 ≤ γ) (habg : α + β + γ < 1) (hω : ω ≠ 0) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hε : 1 ≤ ε) :
    benabou_logYseg B ω α β γ σ < benabou_logYint B ω α β γ σ ε := by
  rw [exercise_21_17 habg]
  have hvar := benabou_varInf_lt hα hβ (by linarith) hω
  have hρσ : benabou_rho σ < 0 := div_neg_of_neg_of_pos (by linarith) hσ0
  have hρε : 0 ≤ benabou_rho ε := div_nonneg (by linarith) (by linarith)
  have hvi : 0 ≤ benabou_intVarInf ω α := by
    unfold benabou_intVarInf; exact div_nonneg (sq_nonneg _) (by nlinarith)
  have h1 : 0 < (1 - α - β) * benabou_rho σ * (benabou_intVarInf ω α -
      benabou_segVarInf ω α β) :=
    mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) hρσ) (by linarith)
  nlinarith [mul_nonneg (mul_nonneg hβ.le hρε) hvi]

/-- Exercise 21.17, the opposite case: with `σ ≥ 1` and `0 < ε < 1`, segregation gives higher
long-run income. -/
theorem exercise_21_17_segregation_wins {B ω α β γ σ ε : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hγ : 0 ≤ γ) (habg : α + β + γ < 1) (hω : ω ≠ 0) (hσ : 1 ≤ σ) (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    ¬ benabou_logYseg B ω α β γ σ < benabou_logYint B ω α β γ σ ε := by
  rw [exercise_21_17 habg, not_lt]
  have hvar := benabou_varInf_lt hα hβ (by linarith) hω
  have hρσ : 0 ≤ benabou_rho σ := div_nonneg (by linarith) (by linarith)
  have hρε : benabou_rho ε < 0 := div_neg_of_neg_of_pos (by linarith) hε0
  have hvi : 0 < benabou_intVarInf ω α := by
    unfold benabou_intVarInf; exact div_pos (by positivity) (by nlinarith)
  have h1 : (1 - α - β) * benabou_rho σ * (benabou_intVarInf ω α -
      benabou_segVarInf ω α β) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) hρσ) (by linarith)
  nlinarith [mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hβ hρε) hvi]

/-- Acemoglu, Exercise 21.14, MS p. 921 (analytic core only; the exercise asks for an
explanation): for `σ < 0` the exponent `ρ = (σ-1)/σ` exceeds one and the aggregator
`(½ h₁^ρ + ½ h₂^ρ)^{1/ρ}` is not quasi-concave: the midpoint `(½, ½)` of `(1, 0)` and `(0, 1)`
yields strictly less than either endpoint. A cost-minimising producer would never use both
inputs, so (21.57) with `σ < 0` cannot be a production function over intermediates. -/
theorem exercise_21_14_not_quasiconcave {σ : ℝ} (hσ : σ < 0) :
    1 < benabou_rho σ ∧
      (1 / 2 * (1 / 2 : ℝ) ^ benabou_rho σ + 1 / 2 * (1 / 2 : ℝ) ^ benabou_rho σ) ^
          (1 / benabou_rho σ) <
        (1 / 2 * (1 : ℝ) ^ benabou_rho σ + 1 / 2 * (0 : ℝ) ^ benabou_rho σ) ^
          (1 / benabou_rho σ) := by
  have hρ : 1 < benabou_rho σ := by
    unfold benabou_rho; rw [lt_div_iff_of_neg hσ]; linarith
  refine ⟨hρ, ?_⟩
  have hρ0 : 0 < benabou_rho σ := by linarith
  rw [Real.zero_rpow hρ0.ne', Real.one_rpow, mul_zero, add_zero, mul_one,
    show 1 / 2 * (1 / 2 : ℝ) ^ benabou_rho σ + 1 / 2 * (1 / 2) ^ benabou_rho σ =
      (1 / 2) ^ benabou_rho σ by ring, ← Real.rpow_mul (by norm_num),
    mul_one_div_cancel hρ0.ne', Real.rpow_one]
  have : (1 / 2 : ℝ) ^ (1 : ℝ) < (1 / 2) ^ (1 / benabou_rho σ) :=
    Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num)
      ((div_lt_one hρ0).mpr hρ)
  simpa using this

end Benabou

end Acemoglu.DevelopmentTraps
