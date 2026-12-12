/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib

/-!
# Problem formulation and continuous compounding (Acemoglu §5.5)

* `equation_5_11`, `equation_5_11_summable`: the discrete-time objective `∑ βᵗ u(c(t))` (5.11)
  and its summability for bounded felicity and `β ∈ [0, 1)`.
* `equation_5_12`, `equation_5_12_integrable`: the continuous-time objective
  `∫₀^∞ e^{-ρt} u(c(t)) dt` (5.12) and its integrability for bounded measurable felicity, `ρ > 0`.
* `compound_exp_rate_eq_pow`: at integer dates `e^{-ρt} = βᵗ` with `β = e^{-ρ}`.
* `section_5_5_compounding_limit`: `(1 + Δ r)^{T/Δ} → e^{rT}` as `Δ ↓ 0` (real exponents, the
  book's limit); `section_5_5_log_limit`: the logarithmic step `(T/Δ) ln(1 + Δ r) → rT`;
  `section_5_5_compounding_limit_nat`: the version with `n = T/Δ` integer steps;
  `section_5_5_discount_limit`: `(1 + Δ ρ)^{-T/Δ} → e^{-ρT}`.
-/

namespace Acemoglu.Foundations

open Filter Topology MeasureTheory Set

section ContinuousCompounding

/-- Acemoglu, equation (5.11), MS p. 192: the representative household's discrete-time
objective `∑_{t ≥ 0} βᵗ u(c(t))`. -/
noncomputable def equation_5_11 (β : ℝ) (u : ℝ → ℝ) (c : ℕ → ℝ) : ℝ :=
  ∑' t, β ^ t * u (c t)

/-- Acemoglu, (5.11), MS p. 192: with `β ∈ [0, 1)` and a bounded felicity path the series is
(absolutely) summable, so the objective is a genuine infinite sum. -/
theorem equation_5_11_summable {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {u : ℝ → ℝ} {c : ℕ → ℝ}
    {M : ℝ} (hM : ∀ t, |u (c t)| ≤ M) : Summable fun t => β ^ t * u (c t) := by
  refine Summable.of_norm_bounded (g := fun t => M * β ^ t)
    ((summable_geometric_of_lt_one hβ0 hβ1).mul_left M) fun t => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 t), mul_comm]
  exact mul_le_mul_of_nonneg_right (hM t) (pow_nonneg hβ0 t)

/-- Acemoglu, equation (5.12), MS p. 193: the continuous-time objective
`∫₀^∞ e^{-ρt} u(c(t)) dt`. -/
noncomputable def equation_5_12 (ρ : ℝ) (u : ℝ → ℝ) (c : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi 0, Real.exp (-ρ * t) * u (c t)

/-- Acemoglu, (5.12), MS p. 193: for `ρ > 0` and a bounded, measurable felicity path the
integrand is integrable on `(0, ∞)`. -/
theorem equation_5_12_integrable {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0))) {M : ℝ} (hM : ∀ t, |f t| ≤ M) :
    IntegrableOn (fun t => Real.exp (-ρ * t) * f t) (Ioi 0) := by
  have hexp : IntegrableOn (fun t => Real.exp (-ρ * t)) (Ioi 0) :=
    exp_neg_integrableOn_Ioi 0 hρ
  refine Integrable.mono' (hexp.const_mul M) ((hexp.aestronglyMeasurable).mul hf) ?_
  refine Filter.Eventually.of_forall fun t => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hM t) (Real.exp_pos _).le

/-- Acemoglu, §5.5, MS p. 193: exponential discounting at rate `ρ` evaluated at integer dates
is geometric discounting with factor `β = e^{-ρ}`. -/
theorem compound_exp_rate_eq_pow (ρ : ℝ) (t : ℕ) :
    Real.exp (-ρ * t) = Real.exp (-ρ) ^ t := by
  rw [← Real.exp_nat_mul]; ring_nf

/-- Acemoglu, §5.5, MS p. 193: the value of one dollar after `T > 0` periods when each of the
`T/Δ` subintervals pays interest `Δ r` tends to `e^{rT}` as `Δ ↓ 0`:
`(1 + Δ r)^{T/Δ} → e^{rT}`. -/
theorem section_5_5_compounding_limit (r : ℝ) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun Δ : ℝ => (1 + Δ * r) ^ (T / Δ)) (𝓝[>] 0) (𝓝 (Real.exp (r * T))) := by
  have hlim : Tendsto (fun Δ : ℝ => T / Δ) (𝓝[>] 0) atTop := by
    have := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop hT
    simpa [div_eq_mul_inv] using this
  refine ((Real.tendsto_one_add_div_rpow_exp (r * T)).comp hlim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δ hΔ
  have hΔ0 : (Δ : ℝ) ≠ 0 := (ne_of_gt hΔ)
  simp only [Function.comp_apply]
  congr 2
  field_simp

/-- Acemoglu, §5.5, MS p. 193: with `T = 0` the compounded value is `1 = e^{r·0}` for every
`Δ`. -/
theorem section_5_5_compounding_zero (r Δ : ℝ) :
    (1 + Δ * r) ^ ((0 : ℝ) / Δ) = Real.exp (r * 0) := by
  simp

/-- Acemoglu, §5.5, MS p. 193 (the L'Hospital step): `(T/Δ) ln(1 + Δ r) → rT` as `Δ ↓ 0`. -/
theorem section_5_5_log_limit (r : ℝ) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun Δ : ℝ => T / Δ * Real.log (1 + Δ * r)) (𝓝[>] 0) (𝓝 (r * T)) := by
  have h := ((Real.continuousAt_log (Real.exp_pos (r * T)).ne').tendsto).comp
    (section_5_5_compounding_limit r hT)
  rw [Real.log_exp] at h
  refine h.congr' ?_
  have hev : ∀ᶠ Δ in 𝓝[>] (0 : ℝ), 0 < 1 + Δ * r := by
    have hc : Tendsto (fun Δ : ℝ => 1 + Δ * r) (𝓝[>] 0) (𝓝 1) := by
      have : Tendsto (fun Δ : ℝ => 1 + Δ * r) (𝓝 0) (𝓝 (1 + 0 * r)) :=
        (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    exact hc.eventually (eventually_gt_nhds one_pos)
  filter_upwards [hev] with Δ hΔ
  simp only [Function.comp_apply]
  rw [Real.log_rpow hΔ]

/-- Acemoglu, §5.5, MS p. 193, with an integer number `n = T/Δ` of compounding steps:
`(1 + rT/n)^n → e^{rT}` (Mathlib's `Real.tendsto_one_add_div_pow_exp`). -/
theorem section_5_5_compounding_limit_nat (r T : ℝ) :
    Tendsto (fun n : ℕ => (1 + r * T / n) ^ n) atTop (𝓝 (Real.exp (r * T))) :=
  Real.tendsto_one_add_div_pow_exp (r * T)

/-- Acemoglu, §5.5, MS p. 193: conversely one dollar `T` periods ahead is worth
`(1 + Δ ρ)^{-T/Δ} → e^{-ρT}` today. -/
theorem section_5_5_discount_limit (ρ : ℝ) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun Δ : ℝ => (1 + Δ * ρ) ^ (-(T / Δ))) (𝓝[>] 0) (𝓝 (Real.exp (-(ρ * T)))) := by
  have h := (section_5_5_compounding_limit ρ hT).inv₀ (Real.exp_pos _).ne'
  rw [← Real.exp_neg] at h
  refine h.congr' ?_
  have hev : ∀ᶠ Δ in 𝓝[>] (0 : ℝ), 0 ≤ 1 + Δ * ρ := by
    have hc : Tendsto (fun Δ : ℝ => 1 + Δ * ρ) (𝓝[>] 0) (𝓝 1) := by
      have : Tendsto (fun Δ : ℝ => 1 + Δ * ρ) (𝓝 0) (𝓝 (1 + 0 * ρ)) :=
        (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    exact (hc.eventually (eventually_gt_nhds one_pos)).mono fun _ h => h.le
  filter_upwards [hev] with Δ hΔ
  rw [Real.rpow_neg hΔ]

end ContinuousCompounding

end Acemoglu.Foundations
