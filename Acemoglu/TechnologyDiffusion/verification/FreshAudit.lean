import Solow1956
import AcemogluDifferentialEquations.LinearODE
import AcemogluNeoclassicalGrowth.Detrending
import AcemogluExpandingVariety.LabEquipmentBGP
import Mathlib
import AcemogluDirectedTechnicalChange
import AcemogluExpandingVariety
import MWGWelfareBargaining.Shapley
import AcemogluOptimalControl.LyapunovPerron
import AcemogluOptimalControl.StableManifoldForced
import AcemogluDifferentialEquations.ExistenceUniqueness
import Mathlib.Analysis.Calculus.DerivativeTest
set_option autoImplicit false

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# A benchmark model of technology diffusion (Acemoglu §18.2.1, §18.2.3)

Acemoglu, *Introduction to Modern Economic Growth*, §18.2.1 and §18.2.3, MS pp. 704–712, and
Exercises 18.1–18.7 and 18.10.

A world of countries, each a Solow economy `k̇ⱼ = sⱼ f(kⱼ) − (nⱼ + gⱼ(t) + δ)kⱼ` (18.1), whose
technology `Aⱼ` absorbs the frontier `A(t) = A(0)e^{gt}`: `Ȧⱼ = σⱼ(A − Aⱼ) + λⱼAⱼ` (18.3). The
gap `aⱼ = Aⱼ/A` obeys the linear equation `ȧⱼ = σⱼ − (σⱼ + g − λⱼ)aⱼ` (18.4), and
`gⱼ = Ȧⱼ/Aⱼ = σⱼ(1/aⱼ − 1) + λⱼ`. The system is block recursive.

* `equation_18_1` (= Exercise 18.1): (18.1) from `K̇ = sF(K, AL) − δK` and constant returns.
* `equation_18_4` (= Exercise 18.3), `equation_18_2_rate`: (18.4) and the growth rate `gⱼ`.
* Gap dynamics: closed form `diffusion_gap_closed_form`, existence `diffusionGapPath_solves`,
  positivity and bounds `diffusion_gap_bounds`, convergence `diffusion_gap_tendsto` and
  `diffusion_growth_tendsto` (`gⱼ(t) → g`), the frontier bound `diffusion_gap_le_one`
  (`Aⱼ ≤ A` is preserved), and backwardness raises growth `diffusion_growth_strictAnti`.
* **Asymptotically autonomous Solow equation** (new): `diffusion_capital_pos` (positivity with
  a bounded dilution rate), `diffusion_eventually_le`, `diffusion_eventually_ge` (comparison
  barriers), and `diffusion_nonautonomous_convergence`: if the dilution rate `m(t) → m̄ > 0`,
  every positive solution of `k̇ = s f(k) − m(t)k` converges to the Solow steady state of `m̄`.
* `proposition_18_1` (= Exercise 18.4): unique steady state `(aⱼ*, kⱼ*)` with (18.5),
  `sⱼ f(kⱼ*)/kⱼ* = nⱼ + g + δ`, and global convergence of `(aⱼ, kⱼ)`;
  `proposition_18_1_growth`: in steady state income per capita grows at `g`;
  `proposition_18_1_instance`: solutions exist (non-vacuity).
* `proposition_18_2` (= Exercise 18.7 (3)): `yⱼ*` strictly increasing in `σⱼ, λⱼ, sⱼ`,
  strictly decreasing in `nⱼ, δ`; `proposition_18_2_independent`: it depends only on country
  `j`'s parameters.
* Exercises: `exercise_18_2` (`λⱼ > g` lets `Aⱼ` overtake `A`), `exercise_18_5` (effects of
  `λⱼ` and `σⱼ` on the laws of motion), `exercise_18_6` (`g = 0`: common technology level, with
  `exercise_18_6_needs_lambda_zero`), `exercise_18_10` (the human-capital adoption premium in
  the wage rises with `g`).
* §18.2.3 (Nelson–Phelps): `section_18_2_3_nelson_phelps`, a strictly increasing absorption
  rate `σ(h)` makes `yⱼ*` strictly increasing in human capital `h`.
-/

namespace Acemoglu.TechnologyDiffusion

open Set Filter Topology
open Solow1956.Neoclassical

section DiffusionGap

/-- Acemoglu, (18.5), MS p. 707: the steady-state technology gap `a* = σ/(σ + g − λ)`. -/
noncomputable def diffusionGapStar (σ g lam : ℝ) : ℝ := σ / (σ + g - lam)

/-- The growth rate of country `j`'s technology as a function of the gap `a = Aⱼ/A`:
`gⱼ = Ȧⱼ/Aⱼ = σ(1/a − 1) + λ` (from (18.3)). -/
noncomputable def diffusionTechGrowth (σ lam a : ℝ) : ℝ := σ * (1 / a - 1) + lam

/-- The solution of (18.4) from `a(0) = a₀`: `a(t) = a* + (a₀ − a*)e^{−(σ+g−λ)t}`. -/
noncomputable def diffusionGapPath (σ g lam a0 : ℝ) (t : ℝ) : ℝ :=
  diffusionGapStar σ g lam + (a0 - diffusionGapStar σ g lam) * Real.exp (-(σ + g - lam) * t)

/-- Acemoglu, (18.1), MS p. 705 (= Exercise 18.1, p. 745): with `K̇ = sY − δK`,
`Y = F(K, AⱼL)` of constant returns (`F(K, E) = E F(K/E, 1)`), `Ȧⱼ = gⱼAⱼ` and `L̇ = nL`, the
effective capital-labour ratio `k = K/(AⱼL)` obeys `k̇ = s f(k) − (n + gⱼ + δ)k`,
`f(k) = F(k, 1)`. Reuses EconomicGrowth's `hasDerivAt_capitalPerEffectiveWorker`. -/
theorem equation_18_1 {F : ℝ → ℝ → ℝ} {K Aj L : ℝ → ℝ} {s δ n gj t : ℝ}
    (hA : 0 < Aj t) (hL : 0 < L t)
    (hCRS : F (K t) (Aj t * L t) = Aj t * L t * F (K t / (Aj t * L t)) 1)
    (hK : HasDerivAt K (s * F (K t) (Aj t * L t) - δ * K t) t)
    (hAd : HasDerivAt Aj (gj * Aj t) t) (hLd : HasDerivAt L (n * L t) t) :
    HasDerivAt (fun u => K u / (Aj u * L u))
      (s * F (K t / (Aj t * L t)) 1 - (n + gj + δ) * (K t / (Aj t * L t))) t := by
  have hE : HasDerivAt (fun u => Aj u * L u) ((n + gj) * (Aj t * L t)) t :=
    (hAd.mul hLd).congr_deriv (by ring)
  exact Solow1956.SolowSwan.hasDerivAt_capitalPerEffectiveWorker (f := fun k => F k 1)
    (mul_pos hA hL) (hCRS ▸ hK) hE rfl

/-- Acemoglu, (18.4), MS p. 706 (= Exercise 18.3, p. 745): with `Ȧ = gA` and (18.3)
`Ȧⱼ = σ(A − Aⱼ) + λAⱼ`, the gap `a = Aⱼ/A` obeys `ȧ = σ − (σ + g − λ)a`. -/
theorem equation_18_4 {A Aj : ℝ → ℝ} {σ g lam t : ℝ} (hA : 0 < A t)
    (hAd : HasDerivAt A (g * A t) t)
    (hAjd : HasDerivAt Aj (σ * (A t - Aj t) + lam * Aj t) t) :
    HasDerivAt (fun u => Aj u / A u) (σ - (σ + g - lam) * (Aj t / A t)) t := by
  refine (hAjd.div hAd hA.ne').congr_deriv ?_
  field_simp
  ring

/-- Acemoglu, (18.2) and MS p. 707: by (18.3) the technology growth rate is
`gⱼ = Ȧⱼ/Aⱼ = σ(1/a − 1) + λ`, and this equals `ȧ/a + g` with `ȧ` from (18.4). -/
theorem equation_18_2_rate {A Aj σ g lam : ℝ} (hA : 0 < A) (hAj : 0 < Aj) :
    (σ * (A - Aj) + lam * Aj) / Aj = diffusionTechGrowth σ lam (Aj / A) ∧
      diffusionTechGrowth σ lam (Aj / A) =
        (σ - (σ + g - lam) * (Aj / A)) / (Aj / A) + g := by
  unfold diffusionTechGrowth
  exact ⟨by field_simp, by field_simp; ring⟩

/-- `a* > 0`. -/
theorem diffusionGapStar_pos {σ g lam : ℝ} (hσ : 0 < σ) (hβ : 0 < σ + g - lam) :
    0 < diffusionGapStar σ g lam :=
  div_pos hσ hβ

/-- The steady-state gap is the unique root of the right side of (18.4). -/
theorem diffusionGapStar_spec {σ g lam : ℝ} (hβ : 0 < σ + g - lam) (x : ℝ) :
    σ - (σ + g - lam) * x = 0 ↔ x = diffusionGapStar σ g lam := by
  unfold diffusionGapStar
  rw [eq_div_iff hβ.ne']
  constructor <;> intro h <;> linarith

/-- At the steady-state gap, the technology of country `j` grows at the frontier rate `g`. -/
theorem diffusionTechGrowth_star {σ g lam : ℝ} (hσ : 0 < σ) :
    diffusionTechGrowth σ lam (diffusionGapStar σ g lam) = g := by
  unfold diffusionTechGrowth diffusionGapStar
  field_simp
  ring

/-- Acemoglu, Proposition 18.1 (gap part), MS p. 707: every solution of (18.4) is
`a(t) = a* + (a(0) − a*)e^{−(σ+g−λ)t}`. Reuses Appendix B's `equation_B_10`. -/
theorem diffusion_gap_closed_form {σ g lam : ℝ} (hβ : 0 < σ + g - lam) {a : ℝ → ℝ}
    (ha : ∀ t, HasDerivAt a (σ - (σ + g - lam) * a t) t) (t : ℝ) :
    a t = diffusionGapPath σ g lam (a 0) t := by
  have h' : ∀ t, HasDerivAt a (-(σ + g - lam) * a t + σ) t :=
    fun t => (ha t).congr_deriv (by ring)
  have := (Acemoglu.DifferentialEquations.equation_B_10 σ
    (neg_ne_zero.mpr hβ.ne') a).mp h' t
  rw [this, neg_div_neg_eq, div_neg]
  unfold diffusionGapPath diffusionGapStar
  ring

/-- The closed form solves (18.4) from any initial gap (existence). -/
theorem diffusionGapPath_solves {σ g lam : ℝ} (hβ : 0 < σ + g - lam) (a0 : ℝ) :
    diffusionGapPath σ g lam a0 0 = a0 ∧
      ∀ t, HasDerivAt (diffusionGapPath σ g lam a0)
        (σ - (σ + g - lam) * diffusionGapPath σ g lam a0 t) t := by
  refine ⟨by simp [diffusionGapPath], fun t => ?_⟩
  have := (((hasDerivAt_id t).const_mul (-(σ + g - lam))).exp.const_mul
    (a0 - diffusionGapStar σ g lam)).const_add (diffusionGapStar σ g lam)
  refine this.congr_deriv ?_
  simp only [diffusionGapPath, diffusionGapStar, id]
  field_simp
  ring

/-- Along (18.4) with `a(0) > 0`, for `t ≥ 0` the gap stays between `a(0)` and `a*`; in
particular it is positive. -/
theorem diffusion_gap_bounds {σ g lam : ℝ} (hσ : 0 < σ) (hβ : 0 < σ + g - lam) {a : ℝ → ℝ}
    (ha : ∀ t, HasDerivAt a (σ - (σ + g - lam) * a t) t) (ha0 : 0 < a 0) {t : ℝ}
    (ht : 0 ≤ t) :
    min (a 0) (diffusionGapStar σ g lam) ≤ a t ∧ a t ≤ max (a 0) (diffusionGapStar σ g lam) ∧
      0 < a t := by
  have hform := diffusion_gap_closed_form hβ ha t
  unfold diffusionGapPath at hform
  set e := Real.exp (-(σ + g - lam) * t)
  set as := diffusionGapStar σ g lam
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hmin1 := min_le_left (a 0) as
  have hmin2 := min_le_right (a 0) as
  have hmax1 := le_max_left (a 0) as
  have hmax2 := le_max_right (a 0) as
  have hmin0 : 0 < min (a 0) as := lt_min ha0 (diffusionGapStar_pos hσ hβ)
  refine ⟨?_, ?_, ?_⟩
  · rw [hform]
    nlinarith [mul_nonneg (sub_nonneg.mpr he1) (sub_nonneg.mpr hmin2),
      mul_nonneg he0.le (sub_nonneg.mpr hmin1)]
  · rw [hform]
    nlinarith [mul_nonneg (sub_nonneg.mpr he1) (sub_nonneg.mpr hmax2),
      mul_nonneg he0.le (sub_nonneg.mpr hmax1)]
  · rw [hform]
    nlinarith [mul_nonneg (sub_nonneg.mpr he1) (sub_nonneg.mpr hmin2),
      mul_nonneg he0.le (sub_nonneg.mpr hmin1)]

/-- Acemoglu, Proposition 18.1 (gap part), MS p. 708: `a(t) → a*` from every initial gap. -/
theorem diffusion_gap_tendsto {σ g lam : ℝ} (hβ : 0 < σ + g - lam) {a : ℝ → ℝ}
    (ha : ∀ t, HasDerivAt a (σ - (σ + g - lam) * a t) t) :
    Tendsto a atTop (𝓝 (diffusionGapStar σ g lam)) := by
  have he : Tendsto (fun t => Real.exp (-(σ + g - lam) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  have := (he.const_mul (a 0 - diffusionGapStar σ g lam)).const_add (diffusionGapStar σ g lam)
  simp only [mul_zero, add_zero] at this
  exact this.congr fun t => (diffusion_gap_closed_form hβ ha t).symm

/-- Acemoglu, MS p. 707 and Proposition 18.1: `gⱼ(t) = σ(1/a(t) − 1) + λ → g`. -/
theorem diffusion_growth_tendsto {σ g lam : ℝ} (hσ : 0 < σ) (hβ : 0 < σ + g - lam)
    {a : ℝ → ℝ} (ha : ∀ t, HasDerivAt a (σ - (σ + g - lam) * a t) t) :
    Tendsto (fun t => diffusionTechGrowth σ lam (a t)) atTop (𝓝 g) := by
  have hlim := diffusion_gap_tendsto hβ ha
  have hne := (diffusionGapStar_pos hσ hβ).ne'
  have := (((hlim.inv₀ hne).sub_const 1).const_mul σ).add_const lam
  rw [← diffusionTechGrowth_star (g := g) hσ]
  simpa only [diffusionTechGrowth, one_div] using this

/-- Acemoglu, MS p. 706: relatively backward countries (lower `a = Aⱼ/A`) grow faster:
`gⱼ = σ(1/a − 1) + λ` is strictly decreasing in `a > 0`. -/
theorem diffusion_growth_strictAnti {σ lam : ℝ} (hσ : 0 < σ) :
    StrictAntiOn (diffusionTechGrowth σ lam) (Ioi 0) := by
  intro x hx y _ hxy
  unfold diffusionTechGrowth
  have : 1 / y < 1 / x := one_div_lt_one_div_of_lt hx hxy
  nlinarith

/-- Acemoglu, MS p. 705: `λ < g` gives `a* < 1`; then `a(0) ≤ 1` implies `a(t) ≤ 1`, i.e.
`Aⱼ(t) ≤ A(t)`, for all `t ≥ 0`. -/
theorem diffusion_gap_le_one {σ g lam : ℝ} (hσ : 0 < σ) (hlam : lam < g) {a : ℝ → ℝ}
    (ha : ∀ t, HasDerivAt a (σ - (σ + g - lam) * a t) t) (ha0 : 0 < a 0) (ha1 : a 0 ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    diffusionGapStar σ g lam < 1 ∧ a t ≤ 1 := by
  have hβ : 0 < σ + g - lam := by linarith
  have hs : diffusionGapStar σ g lam < 1 := by
    unfold diffusionGapStar
    rw [div_lt_one hβ]
    linarith
  exact ⟨hs, (diffusion_gap_bounds hσ hβ ha ha0 ht).2.1.trans (max_le ha1 hs.le)⟩

/-- Acemoglu, Exercise 18.2, MS p. 745: if `λ ∈ [0, g)` is relaxed to `g < λ < σ + g`, then
`a* > 1` and from every initial gap `a(t) > 1` (so `Aⱼ(t) > A(t)`) for all large `t`. -/
theorem exercise_18_2 {σ g lam : ℝ} (hlam : g < lam) (hβ : 0 < σ + g - lam) {a : ℝ → ℝ}
    (ha : ∀ t, HasDerivAt a (σ - (σ + g - lam) * a t) t) :
    1 < diffusionGapStar σ g lam ∧ ∀ᶠ t in atTop, 1 < a t := by
  have hs : 1 < diffusionGapStar σ g lam := by
    unfold diffusionGapStar
    rw [one_lt_div hβ]
    linarith
  exact ⟨hs, (diffusion_gap_tendsto hβ ha).eventually (lt_mem_nhds hs)⟩

end DiffusionGap

section AsymptoticallyAutonomousSolow

variable {f : ℝ → ℝ}

/-- Positivity for `k̇ = s f(k) − m(t)k` with `m` bounded above on `[0, ∞)`: by the barrier
`k(0)/2 · e^{−(|M|+1)t}`, a solution with `k(0) > 0` stays positive. -/
theorem diffusion_capital_pos (h : Technology f) {s M : ℝ} (hs : 0 ≤ s) {m k : ℝ → ℝ}
    (hM : ∀ t, 0 ≤ t → m t ≤ M) (h0 : 0 < k 0)
    (hd : ∀ t, 0 ≤ t → HasDerivAt k (s * f (k t) - m t * k t) t) :
    ∀ t, 0 ≤ t → 0 < k t := by
  intro T hT
  set c := |M| + 1
  have hBd : ∀ t, HasDerivAt (fun u => -(k 0 / 2 * Real.exp (-c * u)))
      (-(-c * (k 0 / 2 * Real.exp (-c * t)))) t := by
    intro t
    have := (((hasDerivAt_id t).const_mul (-c)).exp.const_mul (k 0 / 2)).neg
    refine this.congr_deriv ?_
    simp only [id]
    ring
  have key := image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := T)
    (f := fun u => -k u) (f' := fun u => -(s * f (k u) - m u * k u))
    (fun u hu => (hd u hu.1).neg.continuousAt.continuousWithinAt)
    (fun u hu => (hd u hu.1).neg.hasDerivWithinAt)
    (by simp only [mul_zero, Real.exp_zero, mul_one]; linarith) hBd
    (by
      intro u hu he
      have hB : 0 < k 0 / 2 * Real.exp (-c * u) := mul_pos (half_pos h0) (Real.exp_pos _)
      have hku : k u = k 0 / 2 * Real.exp (-c * u) := by linarith
      have hf0 : 0 ≤ f (k u) := h.output_nonneg (by rw [hku]; exact hB.le)
      have hmu : m u * k u ≤ |M| * k u :=
        mul_le_mul_of_nonneg_right ((hM u hu.1).trans (le_abs_self M)) (by rw [hku]; exact hB.le)
      have : 0 ≤ s * f (k u) := mul_nonneg hs hf0
      simp only [c] at hku ⊢
      rw [← hku]
      nlinarith [hku ▸ hB])
    ⟨hT, le_rfl⟩
  have hB : 0 < k 0 / 2 * Real.exp (-c * T) := mul_pos (half_pos h0) (Real.exp_pos _)
  linarith

/-- Upper comparison barrier: if the dilution rate is at least `m₁ > 0` on `[T, ∞)`, then for
every `η > 0` the solution is eventually at most `k*(m₁) + η`. -/
theorem diffusion_eventually_le (h : Technology f) {s m₁ T η : ℝ} (hs : 0 < s)
    (hm₁ : 0 < m₁) (hη : 0 < η) {m k : ℝ → ℝ} (hT : 0 ≤ T) (hm : ∀ t, T ≤ t → m₁ ≤ m t)
    (hkpos : ∀ t, 0 ≤ t → 0 < k t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt k (s * f (k t) - m t * k t) t) :
    ∃ T₁, T ≤ T₁ ∧ ∀ t, T₁ ≤ t → k t ≤ steadyCapital h s m₁ + η := by
  obtain ⟨hK, hKe⟩ := steadyCapital_spec h hs hm₁
  set K := steadyCapital h s m₁
  set x := K + η
  have hx : 0 < x := by linarith
  have havg : f x / x < f K / K := h.average_strictAnti hK hx (by linarith)
  have hKr : s * (f K / K) = m₁ := by
    unfold rate at hKe
    field_simp
    linarith
  have hneg : s * (f x / x) - m₁ < 0 := by nlinarith
  set c := -(x * (s * (f x / x) - m₁))
  have hc : 0 < c := by nlinarith
  have hdrift : ∀ t, T ≤ t → x ≤ k t → s * f (k t) - m t * k t ≤ -c := by
    intro t ht hkt
    have hkt0 : 0 < k t := hx.trans_le hkt
    have hav : f (k t) / k t ≤ f x / x := h.average_strictAnti.antitoneOn hx hkt0 hkt
    have e : s * f (k t) = k t * (s * (f (k t) / k t)) := by field_simp
    have h1 : m₁ * k t ≤ m t * k t := mul_le_mul_of_nonneg_right (hm t ht) hkt0.le
    have h2 : s * (f (k t) / k t) - m₁ ≤ s * (f x / x) - m₁ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hkt0.le, mul_le_mul_of_nonpos_right hkt hneg.le]
  have hcont : ∀ a b, T ≤ a → ContinuousOn k (Icc a b) := fun a b ha u hu =>
    (hd u (by linarith [hu.1])).continuousAt.continuousWithinAt
  have hstep1 : ∃ t₁, T ≤ t₁ ∧ k t₁ < x := by
    by_contra hcon
    simp only [not_exists, not_and, not_lt] at hcon
    set t := T + (k T + 1) / c
    have hpos : 0 < (k T + 1) / c := div_pos (by linarith [hkpos T hT]) hc
    have htT : T < t := by linarith
    obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope (f := k)
      (f' := fun u => s * f (k u) - m u * k u) htT (hcont T t le_rfl)
      (fun u hu => hd u (by linarith [hu.1]))
    have hb := hdrift ξ hξ.1.le (hcon ξ hξ.1.le)
    rw [hξe, div_le_iff₀ (sub_pos.mpr htT)] at hb
    have hct : c * (t - T) = k T + 1 := by
      simp only [t, add_sub_cancel_left]
      field_simp
    have := hkpos t (by linarith)
    nlinarith
  obtain ⟨t₁, ht₁, hk₁⟩ := hstep1
  refine ⟨t₁, ht₁, fun t ht => ?_⟩
  exact image_le_of_deriv_right_lt_deriv_boundary (a := t₁) (b := t) (f := k)
    (f' := fun u => s * f (k u) - m u * k u) (B := fun _ => x) (B' := fun _ => 0)
    (hcont t₁ t ht₁) (fun u hu => (hd u (by linarith [hu.1])).hasDerivWithinAt) hk₁.le
    (fun _ => hasDerivAt_const _ _)
    (fun u hu he => by have := hdrift u (by linarith [hu.1]) he.ge; linarith)
    ⟨ht, le_rfl⟩

/-- Lower comparison barrier: if the dilution rate is at most `m₂` on `[T, ∞)`, then for every
`0 < η < k*(m₂)` the solution is eventually at least `k*(m₂) − η`. -/
theorem diffusion_eventually_ge (h : Technology f) {s m₂ T η : ℝ} (hs : 0 < s)
    (hm₂ : 0 < m₂) (hη : 0 < η) (hηK : η < steadyCapital h s m₂) {m k : ℝ → ℝ} (hT : 0 ≤ T)
    (hm : ∀ t, T ≤ t → m t ≤ m₂) (hkpos : ∀ t, 0 ≤ t → 0 < k t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt k (s * f (k t) - m t * k t) t) :
    ∃ T₁, T ≤ T₁ ∧ ∀ t, T₁ ≤ t → steadyCapital h s m₂ - η ≤ k t := by
  obtain ⟨hK, hKe⟩ := steadyCapital_spec h hs hm₂
  set K := steadyCapital h s m₂
  set x := K - η
  have hx : 0 < x := by linarith
  have havg : f K / K < f x / x := h.average_strictAnti hx hK (by linarith)
  have hKr : s * (f K / K) = m₂ := by
    unfold rate at hKe
    field_simp
    linarith
  set d := s * (f x / x) - m₂
  have hdpos : 0 < d := by nlinarith
  have hdrift : ∀ t, T ≤ t → k t ≤ x → d * k t ≤ s * f (k t) - m t * k t := by
    intro t ht hkt
    have hkt0 := hkpos t (hT.trans ht)
    have hav : f x / x ≤ f (k t) / k t := h.average_strictAnti.antitoneOn hkt0 hx hkt
    have e : s * f (k t) = k t * (s * (f (k t) / k t)) := by field_simp
    have h1 : m t * k t ≤ m₂ * k t := mul_le_mul_of_nonneg_right (hm t ht) hkt0.le
    have h2 : d ≤ s * (f (k t) / k t) - m₂ := by simp only [d]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hkt0.le]
  have hcont : ∀ a b, T ≤ a → ContinuousOn k (Icc a b) := fun a b ha u hu =>
    (hd u (by linarith [hu.1])).continuousAt.continuousWithinAt
  have hstep1 : ∃ t₁, T ≤ t₁ ∧ x < k t₁ := by
    by_contra hcon
    simp only [not_exists, not_and, not_lt] at hcon
    have hkT := hkpos T hT
    have hmono : ∀ t, T < t → k T ≤ k t := by
      intro t ht
      obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope (f := k)
        (f' := fun u => s * f (k u) - m u * k u) ht (hcont T t le_rfl)
        (fun u hu => hd u (by linarith [hu.1]))
      have hb := hdrift ξ hξ.1.le (hcon ξ hξ.1.le)
      have hkξ := hkpos ξ (by linarith [hξ.1])
      rw [hξe] at hb
      have : 0 ≤ (k t - k T) / (t - T) := le_trans (by positivity) hb
      have := (div_nonneg_iff.mp this)
      rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith
    set t := T + (x + 1) / (d * k T)
    have hpos : 0 < (x + 1) / (d * k T) := div_pos (by linarith) (mul_pos hdpos hkT)
    have htT : T < t := by linarith
    obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope (f := k)
      (f' := fun u => s * f (k u) - m u * k u) htT (hcont T t le_rfl)
      (fun u hu => hd u (by linarith [hu.1]))
    have hb := hdrift ξ hξ.1.le (hcon ξ hξ.1.le)
    have hkξ := hmono ξ hξ.1
    rw [hξe, le_div_iff₀ (sub_pos.mpr htT)] at hb
    have hct : d * k T * (t - T) = x + 1 := by
      simp only [t, add_sub_cancel_left]
      field_simp
    have hTt : d * k T * (t - T) ≤ d * k ξ * (t - T) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkξ hdpos.le) (by linarith)
    have := hcon t htT.le
    nlinarith
  obtain ⟨t₁, ht₁, hk₁⟩ := hstep1
  refine ⟨t₁, ht₁, fun t ht => ?_⟩
  have key := image_le_of_deriv_right_lt_deriv_boundary (a := t₁) (b := t)
    (f := fun u => -k u) (f' := fun u => -(s * f (k u) - m u * k u)) (B := fun _ => -x)
    (B' := fun _ => 0)
    (fun u hu => (hd u (by linarith [hu.1])).neg.continuousAt.continuousWithinAt)
    (fun u hu => (hd u (by linarith [hu.1])).neg.hasDerivWithinAt) (by linarith)
    (fun _ => hasDerivAt_const _ _)
    (fun u hu he => by
      have hku : k u = x := by linarith
      have := hdrift u (by linarith [hu.1]) hku.le
      rw [hku] at this ⊢
      nlinarith)
    ⟨ht, le_rfl⟩
  linarith

/-- **Asymptotically autonomous Solow equation** (new; the core of Acemoglu, Proposition 18.1,
MS p. 708, and Exercise 18.4). If `m(t) → m̄ > 0`, every positive solution of
`k̇ = s f(k) − m(t)k` converges to the Solow steady state `k*(m̄)` (`s f(k*)= m̄ k*`). This
extends EconomicGrowth's `effective_labour_convergence`, which needs a constant `m`. -/
theorem diffusion_nonautonomous_convergence (h : Technology f) {s mbar : ℝ} (hs : 0 < s)
    (hmbar : 0 < mbar) {m k : ℝ → ℝ} (hlim : Tendsto m atTop (𝓝 mbar))
    (hkpos : ∀ t, 0 ≤ t → 0 < k t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt k (s * f (k t) - m t * k t) t) :
    Tendsto k atTop (𝓝 (steadyCapital h s mbar)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcont : ContinuousAt (steadyCapital h s) mbar :=
    (steadyCapital_hasDerivAt_dilution h hs hmbar).continuousAt
  obtain ⟨δ, hδ, hδK⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  set e := min (δ / 2) (mbar / 2)
  have he : 0 < e := lt_min (half_pos hδ) (half_pos hmbar)
  have he1 : e ≤ δ / 2 := min_le_left _ _
  have he2 : e ≤ mbar / 2 := min_le_right _ _
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hlim e he
  set T := max T₀ 0
  have hmb : ∀ t, T ≤ t → mbar - e ≤ m t ∧ m t ≤ mbar + e := by
    intro t ht
    have := hT₀ t ((le_max_left _ _).trans ht)
    rw [Real.dist_eq, abs_lt] at this
    constructor <;> linarith
  have hKlo : dist (steadyCapital h s (mbar + e)) (steadyCapital h s mbar) < ε / 2 :=
    hδK (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos he]; linarith)
  have hKhi : dist (steadyCapital h s (mbar - e)) (steadyCapital h s mbar) < ε / 2 :=
    hδK (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos he]; linarith)
  obtain ⟨T₁, -, hup⟩ := diffusion_eventually_le h hs (m₁ := mbar - e) (by linarith)
    (half_pos hε) (le_max_right _ _) (fun t ht => (hmb t ht).1) hkpos hd
  have hK₂ := (steadyCapital_spec h hs (show 0 < mbar + e by linarith)).1
  set η := min (ε / 2) (steadyCapital h s (mbar + e) / 2)
  have hη : 0 < η := lt_min (half_pos hε) (half_pos hK₂)
  have hηK : η < steadyCapital h s (mbar + e) := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨T₂, -, hlow⟩ := diffusion_eventually_ge h hs (m₂ := mbar + e) (by linarith) hη hηK
    (le_max_right _ _) (fun t ht => (hmb t ht).2) hkpos hd
  refine ⟨max T₁ T₂, fun t ht => ?_⟩
  have h1 := hup t ((le_max_left _ _).trans ht)
  have h2 := hlow t ((le_max_right _ _).trans ht)
  have hη2 : η ≤ ε / 2 := min_le_left _ _
  rw [Real.dist_eq, abs_lt] at hKlo hKhi ⊢
  constructor <;> linarith [hKlo.1, hKhi.2]

end AsymptoticallyAutonomousSolow

section WorldEquilibrium

variable {f : ℝ → ℝ}

/-- Acemoglu, Proposition 18.1, MS pp. 707–708 (= Exercise 18.4, p. 745). For one country of
the world economy (the system is block recursive, so the country's own two equations suffice):
with `σ > 0`, `λ < g`, `g > 0`, `s > 0`, `n, δ ≥ 0`, the pair `(a, k)` solving (18.4) and (18.1)
(with `gⱼ(t) = σ(1/a(t) − 1) + λ`) from `a(0), k(0) > 0`
* has the unique steady state `(a*, k*)` with `a* = σ/(σ + g − λ)` (18.5) and
  `s f(k*)/k* = n + g + δ`, at which technology grows at the frontier rate `g`;
* stays positive and converges globally: `a(t) → a*`, `gⱼ(t) → g`, `k(t) → k*`.
The capital part is the asymptotically autonomous `diffusion_nonautonomous_convergence`. -/
theorem proposition_18_1 (h : Technology f) {σ g lam s n δ : ℝ} (hσ : 0 < σ) (hg : 0 < g)
    (hlam : lam < g) (hs : 0 < s) (hn : 0 ≤ n) (hδ : 0 ≤ δ)
    {a k : ℝ → ℝ} (ha0 : 0 < a 0) (hk0 : 0 < k 0)
    (ha : ∀ t, HasDerivAt a (σ - (σ + g - lam) * a t) t)
    (hk : ∀ t, 0 ≤ t → HasDerivAt k
      (s * f (k t) - (n + diffusionTechGrowth σ lam (a t) + δ) * k t) t) :
    (∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧ σ - (σ + g - lam) * p.1 = 0 ∧
        s * f p.2 - (n + diffusionTechGrowth σ lam p.1 + δ) * p.2 = 0) ∧
      diffusionGapStar σ g lam = σ / (σ + g - lam) ∧
      diffusionTechGrowth σ lam (diffusionGapStar σ g lam) = g ∧
      s * f (steadyCapital h s (n + g + δ)) / steadyCapital h s (n + g + δ) = n + g + δ ∧
      (∀ t, 0 ≤ t → 0 < a t ∧ 0 < k t) ∧
      Tendsto a atTop (𝓝 (diffusionGapStar σ g lam)) ∧
      Tendsto (fun t => diffusionTechGrowth σ lam (a t)) atTop (𝓝 g) ∧
      Tendsto k atTop (𝓝 (steadyCapital h s (n + g + δ))) := by
  have hβ : 0 < σ + g - lam := by linarith
  have hm : 0 < n + g + δ := by linarith
  obtain ⟨hK, hKe⟩ := steadyCapital_spec h hs hm
  have gstar := diffusionTechGrowth_star (g := g) (lam := lam) hσ
  have has := diffusionGapStar_pos hσ hβ
  have hmin0 : 0 < min (a 0) (diffusionGapStar σ g lam) := lt_min ha0 has
  have hkpos : ∀ t, 0 ≤ t → 0 < k t := by
    refine diffusion_capital_pos h hs.le (M := n + diffusionTechGrowth σ lam
      (min (a 0) (diffusionGapStar σ g lam)) + δ) (fun t ht => ?_) hk0 hk
    have hb := diffusion_gap_bounds hσ hβ ha ha0 ht
    have := (diffusion_growth_strictAnti (lam := lam) hσ).antitoneOn hmin0 hb.2.2 hb.1
    linarith
  refine ⟨⟨(diffusionGapStar σ g lam, steadyCapital h s (n + g + δ)),
      ⟨has, hK, (diffusionGapStar_spec hβ _).mpr rfl, by rw [gstar]; exact hKe⟩, ?_⟩,
    rfl, gstar, ?_, fun t ht => ⟨(diffusion_gap_bounds hσ hβ ha ha0 ht).2.2, hkpos t ht⟩,
    diffusion_gap_tendsto hβ ha, diffusion_growth_tendsto hσ hβ ha, ?_⟩
  · rintro ⟨x, y⟩ ⟨_, hy, hxe, hye⟩
    have hx' := (diffusionGapStar_spec hβ x).mp hxe
    simp only at hx' hy hye
    rw [hx', gstar] at hye
    exact Prod.ext hx' (steadyCapital_eq h hs hm hy hye).symm
  · rw [div_eq_iff hK.ne']
    unfold rate at hKe
    linarith
  · exact diffusion_nonautonomous_convergence h hs hm
      (((diffusion_growth_tendsto hσ hβ ha).const_add n).add_const δ) hkpos hk

/-- Non-vacuity of `proposition_18_1`: for `f(k) = k^α` and a country starting at its
steady-state gap `a(0) = a*`, solutions `(a, k)` of (18.4) and (18.1) exist from every
`k(0) > 0` (EconomicGrowth's `general_solow`). -/
theorem proposition_18_1_instance {α σ g lam s n δ k0 : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hσ : 0 < σ) (hβ : 0 < σ + g - lam) (hs : 0 < s) (hm : 0 < n + g + δ) (hk0 : 0 < k0) :
    ∃ a k : ℝ → ℝ, a 0 = diffusionGapStar σ g lam ∧ k 0 = k0 ∧
      (∀ t, HasDerivAt a (σ - (σ + g - lam) * a t) t) ∧
      ∀ t, 0 ≤ t → HasDerivAt k
        (s * k t ^ α - (n + diffusionTechGrowth σ lam (a t) + δ) * k t) t := by
  obtain ⟨_, _, _, _, k, hk0', hk, -⟩ := general_solow (technology_rpow hα0 hα1) hs hm hk0
  obtain ⟨ha0, ha⟩ := diffusionGapPath_solves hβ (diffusionGapStar σ g lam)
  have hconst : ∀ t, diffusionGapPath σ g lam (diffusionGapStar σ g lam) t =
      diffusionGapStar σ g lam := fun t => by simp [diffusionGapPath]
  refine ⟨_, k, ha0, hk0', ha, fun t ht => ?_⟩
  rw [hconst, diffusionTechGrowth_star hσ]
  exact (hk t ht).2

/-- Acemoglu, Proposition 18.1, MS p. 707: in the steady state `Aⱼ(t) = a* A(0)e^{gt}` solves
(18.3) with `A(t) = A(0)e^{gt}`, and income per capita `yⱼ(t) = Aⱼ(t) f(k*)` grows at the
frontier rate `g`. -/
theorem proposition_18_1_growth {f : ℝ → ℝ} {σ g lam A0 ks : ℝ} (hβ : 0 < σ + g - lam)
    (t : ℝ) :
    HasDerivAt (fun u => diffusionGapStar σ g lam * (A0 * Real.exp (g * u)))
      (σ * (A0 * Real.exp (g * t) - diffusionGapStar σ g lam * (A0 * Real.exp (g * t))) +
        lam * (diffusionGapStar σ g lam * (A0 * Real.exp (g * t)))) t ∧
    HasDerivAt (fun u => diffusionGapStar σ g lam * (A0 * Real.exp (g * u)) * f ks)
      (g * (diffusionGapStar σ g lam * (A0 * Real.exp (g * t)) * f ks)) t := by
  have hE : HasDerivAt (fun u => A0 * Real.exp (g * u)) (g * (A0 * Real.exp (g * t))) t := by
    have := ((hasDerivAt_id t).const_mul g).exp.const_mul A0
    refine this.congr_deriv ?_
    simp only [id]
    ring
  refine ⟨(hE.const_mul (diffusionGapStar σ g lam)).congr_deriv ?_,
    ((hE.const_mul (diffusionGapStar σ g lam)).mul_const (f ks)).congr_deriv (by ring)⟩
  unfold diffusionGapStar
  field_simp
  ring

/-- Acemoglu, MS p. 708: steady-state income per capita at time 0,
`yⱼ* = A(0) a* f(k*)`, with `yⱼ*(t) = e^{gt} yⱼ*`. -/
noncomputable def diffusionIncomeStar (h : Technology f) (A0 σ g lam s n δ : ℝ) : ℝ :=
  A0 * diffusionGapStar σ g lam * f (steadyCapital h s (n + g + δ))

/-- Strict monotonicity of `a* = σ/(σ + g − λ)` in `σ > 0` (for `λ < g`). -/
theorem diffusionGapStar_strictMono_sigma {g lam : ℝ} (hlam : lam < g) :
    StrictMonoOn (fun x => diffusionGapStar x g lam) (Ioi 0) := by
  intro x hx y hy hxy
  simp only [mem_Ioi] at hx hy
  unfold diffusionGapStar
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Strict monotonicity of `a* = σ/(σ + g − λ)` in `λ < g` (for `σ > 0`). -/
theorem diffusionGapStar_strictMono_lambda {σ g : ℝ} (hσ : 0 < σ) :
    StrictMonoOn (fun x => diffusionGapStar σ g x) (Iio g) := by
  intro x _ y hy hxy
  simp only [mem_Iio] at hy
  exact div_lt_div_of_pos_left hσ (by linarith) (by linarith)

/-- Acemoglu, Proposition 18.2, MS p. 708 (= Exercise 18.7 (3), p. 745): steady-state income
per capita `yⱼ* = A(0) a* f(k*)` is strictly increasing in `σⱼ`, `λⱼ` and `sⱼ` and strictly
decreasing in `nⱼ` and `δ`. Reuses EconomicGrowth's `steadyCapital_strictMono_saving` and
`steadyCapital_strictAnti_dilution`. -/
theorem proposition_18_2 (h : Technology f) {A0 σ g lam s n δ : ℝ} (hA0 : 0 < A0)
    (hσ : 0 < σ) (hg : 0 < g) (hlam : lam < g) (hs : 0 < s) (hn : 0 ≤ n) (hδ : 0 ≤ δ) :
    StrictMonoOn (fun x => diffusionIncomeStar h A0 x g lam s n δ) (Ioi 0) ∧
    StrictMonoOn (fun x => diffusionIncomeStar h A0 σ g x s n δ) (Iio g) ∧
    StrictMonoOn (fun x => diffusionIncomeStar h A0 σ g lam x n δ) (Ioi 0) ∧
    StrictAntiOn (fun x => diffusionIncomeStar h A0 σ g lam s x δ) (Ici 0) ∧
    StrictAntiOn (fun x => diffusionIncomeStar h A0 σ g lam s n x) (Ici 0) := by
  have hβ : 0 < σ + g - lam := by linarith
  have hm : 0 < n + g + δ := by linarith
  have has := diffusionGapStar_pos hσ hβ
  have hKf : 0 < f (steadyCapital h s (n + g + δ)) :=
    h.output_pos (steadyCapital_spec h hs hm).1
  have hAa : 0 < A0 * diffusionGapStar σ g lam := mul_pos hA0 has
  refine ⟨fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_,
    fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_⟩
  · exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
      (diffusionGapStar_strictMono_sigma hlam hx hy hxy) hA0) hKf
  · exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
      (diffusionGapStar_strictMono_lambda hσ hx hy hxy) hA0) hKf
  · have hK := steadyCapital_strictMono_saving h hm hx hy hxy
    have h1 := (steadyCapital_spec h hx hm).1
    have h2 := (steadyCapital_spec h hy hm).1
    exact mul_lt_mul_of_pos_left (h.output_strictMono (mem_Ici.mpr h1.le) (mem_Ici.mpr h2.le)
      hK) hAa
  · simp only [mem_Ici] at hx hy
    have hmx : 0 < x + g + δ := by linarith
    have hmy : 0 < y + g + δ := by linarith
    have hK := steadyCapital_strictAnti_dilution h hs (mem_Ioi.mpr hmx) (mem_Ioi.mpr hmy)
      (by linarith)
    have h1 := (steadyCapital_spec h hs hmx).1
    have h2 := (steadyCapital_spec h hs hmy).1
    exact mul_lt_mul_of_pos_left (h.output_strictMono (mem_Ici.mpr h2.le) (mem_Ici.mpr h1.le)
      hK) hAa
  · simp only [mem_Ici] at hx hy
    have hmx : 0 < n + g + x := by linarith
    have hmy : 0 < n + g + y := by linarith
    have hK := steadyCapital_strictAnti_dilution h hs (mem_Ioi.mpr hmx) (mem_Ioi.mpr hmy)
      (by linarith)
    have h1 := (steadyCapital_spec h hs hmx).1
    have h2 := (steadyCapital_spec h hs hmy).1
    exact mul_lt_mul_of_pos_left (h.output_strictMono (mem_Ici.mpr h2.le) (mem_Ici.mpr h1.le)
      hK) hAa

/-- Acemoglu, Proposition 18.2, MS p. 708: country `j`'s steady-state income does not depend on
`σⱼ', λⱼ', sⱼ', nⱼ'` for `j' ≠ j` (only on its own parameters and the world `A(0), g, δ`). -/
theorem proposition_18_2_independent (h : Technology f) {ι : Type*} (A0 g δ : ℝ)
    (σ lam s n σ' lam' s' n' : ι → ℝ) (j : ι) (hσ : σ' j = σ j) (hl : lam' j = lam j)
    (hs : s' j = s j) (hn : n' j = n j) :
    diffusionIncomeStar h A0 (σ' j) g (lam' j) (s' j) (n' j) δ =
      diffusionIncomeStar h A0 (σ j) g (lam j) (s j) (n j) δ := by
  rw [hσ, hl, hs, hn]

/-- Acemoglu, §18.2.3 (Nelson–Phelps), MS pp. 710–711: if the absorption rate is a strictly
increasing positive function `σ(h)` of human capital, steady-state income per capita is
strictly increasing in `h` (a corollary of Proposition 18.2). -/
theorem section_18_2_3_nelson_phelps (h : Technology f) {σh : ℝ → ℝ} {S : Set ℝ}
    (hσm : StrictMonoOn σh S) (hσpos : ∀ x ∈ S, 0 < σh x) {A0 g lam s n δ : ℝ}
    (hA0 : 0 < A0) (hg : 0 < g) (hlam : lam < g) (hs : 0 < s) (hn : 0 ≤ n) (hδ : 0 ≤ δ) :
    StrictMonoOn (fun x => diffusionIncomeStar h A0 (σh x) g lam s n δ) S := by
  intro x hx y hy hxy
  obtain ⟨hσx, -⟩ := proposition_18_2 h (σ := σh x) hA0 (hσpos x hx) hg hlam hs hn hδ
  exact hσx (hσpos x hx) (hσpos y hy) (hσm hx hy hxy)

end WorldEquilibrium

section DiffusionExercises

/-- Acemoglu, Exercise 18.5, MS p. 745. At a given state `(a, k)`: raising `λ` raises `ȧ` by `a`
(at every gap) and lowers `k̇` by `k` (faster technology growth dilutes effective capital);
raising `σ` raises `ȧ` by `1 − a` (only below the frontier) and lowers `k̇` by `(1/a − 1)k`.
Both raise `a* = σ/(σ + g − λ)` (derivatives `σ/(σ+g−λ)²` and `(g − λ)/(σ+g−λ)²`), and neither
enters `k*` (`s f(k*)/k* = n + g + δ`). -/
theorem exercise_18_5 {f : ℝ → ℝ} {σ g lam a k s n δ : ℝ} (hβ : 0 < σ + g - lam) :
    HasDerivAt (fun x => σ - (σ + g - x) * a) a lam ∧
    HasDerivAt (fun x => x - (x + g - lam) * a) (1 - a) σ ∧
    HasDerivAt (fun x => s * f k - (n + diffusionTechGrowth σ x a + δ) * k) (-k) lam ∧
    HasDerivAt (fun x => s * f k - (n + diffusionTechGrowth x lam a + δ) * k)
      (-((1 / a - 1) * k)) σ ∧
    HasDerivAt (fun x => diffusionGapStar σ g x) (σ / (σ + g - lam) ^ 2) lam ∧
    HasDerivAt (fun x => diffusionGapStar x g lam) ((g - lam) / (σ + g - lam) ^ 2) σ := by
  have hlin : ∀ (c d x0 : ℝ), HasDerivAt (fun x : ℝ => c * x + d) c x0 := fun c d x0 => by
    simpa using ((hasDerivAt_id x0).const_mul c).add_const d
  refine ⟨(hlin a (σ - (σ + g) * a) lam).congr_deriv rfl |>.congr_of_eventuallyEq ?_,
    (hlin (1 - a) (-(g - lam) * a) σ).congr_of_eventuallyEq ?_,
    (hlin (-k) (s * f k - (n + σ * (1 / a - 1) + δ) * k) lam).congr_of_eventuallyEq ?_,
    (hlin (-((1 / a - 1) * k)) (s * f k - (n + lam + δ) * k) σ).congr_of_eventuallyEq ?_,
    ?_, ?_⟩
  · exact Eventually.of_forall fun x => by ring
  · exact Eventually.of_forall fun x => by ring
  · exact Eventually.of_forall fun x => by simp only [diffusionTechGrowth]; ring
  · exact Eventually.of_forall fun x => by simp only [diffusionTechGrowth]; ring
  · have hd := (hasDerivAt_const lam σ).div ((hasDerivAt_id lam).const_sub (σ + g)) hβ.ne'
    refine hd.congr_deriv ?_
    simp only [id]
    ring
  · have hd := (hasDerivAt_id σ).div (((hasDerivAt_id σ).add_const g).sub_const lam) hβ.ne'
    refine hd.congr_deriv ?_
    simp only [id]
    ring

/-- Acemoglu, Exercise 18.6, MS p. 745: with no frontier growth, `g = 0` (and hence `λⱼ = 0`,
the only value with `λⱼ ≤ g`), every country's gap converges to `aⱼ* = 1`: all countries
converge to the common technology level `A(0)`. -/
theorem exercise_18_6 {ι : Type*} {A0 : ℝ} (σ : ι → ℝ) (hσ : ∀ j, 0 < σ j) {a : ι → ℝ → ℝ}
    (ha : ∀ j t, HasDerivAt (a j) (σ j - (σ j + 0 - 0) * a j t) t) (j : ι) :
    diffusionGapStar (σ j) 0 0 = 1 ∧ Tendsto (fun t => a j t * A0) atTop (𝓝 A0) := by
  have hβ : 0 < σ j + 0 - 0 := by simpa using hσ j
  have h1 : diffusionGapStar (σ j) 0 0 = 1 := by
    unfold diffusionGapStar
    simp [(hσ j).ne']
  refine ⟨h1, ?_⟩
  have := (diffusion_gap_tendsto hβ (ha j)).mul_const A0
  rwa [h1, one_mul] at this

/-- Exercise 18.6 needs `λⱼ = 0`: with `g = 0` and `0 < λ < σ`, the steady-state gap exceeds 1,
so countries do not converge to a common technology level. -/
theorem exercise_18_6_needs_lambda_zero {σ lam : ℝ} (hlam : 0 < lam) (hσ : lam < σ) :
    1 < diffusionGapStar σ 0 lam := by
  unfold diffusionGapStar
  rw [one_lt_div (by linarith)]
  linarith

/-- Acemoglu, Exercise 18.10 (2), MS p. 746, in the hint's terms: the human-capital part of the
wage of firm `j`'s worker is the induced technology improvement `σ'(h)(A(t) − Aⱼ(t))` (times
its unit value `v > 0`). With `A(t) = A(0)e^{gt}`, at any `t > 0` and given `Aⱼ(t)`, it is
strictly increasing in `g`; and in steady state the absorbed gap per unit of frontier
technology, `1 − a* = (g − λ)/(σ + g − λ)`, is strictly increasing in `g`. -/
theorem exercise_18_10 {dσ v A0 Aj t σ lam : ℝ} (hdσ : 0 < dσ) (hv : 0 < v) (hA0 : 0 < A0)
    (ht : 0 < t) (hσ : 0 < σ) :
    StrictMono (fun g => v * (dσ * (A0 * Real.exp (g * t) - Aj))) ∧
      StrictMonoOn (fun g => 1 - diffusionGapStar σ g lam) (Ioi (lam - σ)) := by
  refine ⟨fun g₁ g₂ hg => ?_, fun g₁ hg₁ g₂ hg₂ hg => ?_⟩
  · have he : Real.exp (g₁ * t) < Real.exp (g₂ * t) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hg ht)
    have := mul_lt_mul_of_pos_left he hA0
    have := mul_lt_mul_of_pos_left (show A0 * Real.exp (g₁ * t) - Aj <
      A0 * Real.exp (g₂ * t) - Aj by linarith) hdσ
    exact mul_lt_mul_of_pos_left this hv
  · simp only [mem_Ioi] at hg₁ hg₂
    simp only [diffusionGapStar, sub_lt_sub_iff_left]
    exact div_lt_div_of_pos_left hσ (by linarith) (by linarith)

end DiffusionExercises

end Acemoglu.TechnologyDiffusion

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Technology diffusion with consumer optimisation (Acemoglu §18.2.2)

Acemoglu, *Introduction to Modern Economic Growth*, §18.2.2, MS pp. 709–710, and
Exercises 18.8–18.9.

Each country has a CRRA household (18.6) with discount rate `ρ − nⱼ`. With `c = C/(AⱼL)`
(consumption per effective worker) and `gⱼ(t) = Ȧⱼ/Aⱼ` from §18.2.1, the normalised system is
`k̇ = f(k) − c − (nⱼ + gⱼ(t) + δ)k`, `ċ/c = (f'(k) − δ − ρ)/θ − gⱼ(t)`
(`diffusionRamseyPath`), which is non-autonomous until `gⱼ(t)` has converged to `g`.

* `section_18_2_2_resource`, `section_18_2_2_euler`: the two equations from the aggregate
  resource constraint and the per-capita Euler equation `c̃̇/c̃ = (f'(k) − δ − ρ)/θ`.
* `proposition_18_3_steady_state`: the unique steady state `(a*, k*, c*)` with (18.5),
  `f'(k*) = ρ + δ + θg`, `c* = f(k*) − (n + g + δ)k* > 0`, and per-capita consumption growing
  at `g`. Reuses Chapter 8's `proposition_8_6` (Cass model with `(d, m) = (ρ − n − (1 − θ)g,
  n + g + δ)`).
* `proposition_18_3_limit`: every equilibrium path that converges (to positive limits) with
  `gⱼ(t) → g` converges to `(k*, c*)` (via `diffusion_deriv_limit_zero`).
* `diffusionSaddleStatement`: existence of a convergent path from every `k(0) > 0` for a given
  technology growth path `gⱼ(·)`. Proved for every continuous
  `gⱼ → g` in `DiffusionSaddleGlobal` (`diffusionSaddleStatement_global`). Instances here:
  `diffusionSaddleStatement_const` (constant `gⱼ = g`, from Chapter 8's `proposition_8_7`) and
  `diffusionSaddleStatement_at_gap_star` (a country starting at `aⱼ(0) = aⱼ*`).
* `proposition_18_3` (= Exercise 18.8 (2), as far as proved): assembles the above, the gap
  convergence `aⱼ → aⱼ*`, and global saddle-path convergence under `diffusionSaddleStatement`;
  `proposition_18_3_instance`: Cobb–Douglas and CRRA satisfy its primitive hypotheses.
* `exercise_18_8_1`: the transversality condition at the steady state holds iff
  `ρ − nⱼ > (1 − θ)g` (Chapter 8's `equation_8_32`).
* `proposition_18_3_needs_rho_gt_n`: with `θ > 1` and `ρ ≤ nⱼ` (allowed by the printed
  condition) the objective (18.6) diverges (Chapter 8's `detrend_objective_diverges`), so
  `ρ > nⱼ` is also needed.
* `exercise_18_9`: heterogeneous discount rates `ρⱼ`: unique steady states, common growth rate
  `g`, and more patient countries have more effective capital per worker.
-/

namespace Acemoglu.TechnologyDiffusion

open Set Filter Topology
open RamseyCassKoopmans AKMM.ContinuousTime

section DiffusionRamsey

/-- The normalised equilibrium system of §18.2.2 (MS p. 709) for one country, given its
technology growth path `gⱼ(·)`: positive `k, c`, the resource constraint
`k̇ = f(k) − c − (n + gⱼ(t) + δ)k` and the normalised Euler equation
`ċ/c = (f'(k) − δ − ρ)/θ − gⱼ(t)` (for `t > 0`, as in Chapter 8). -/
def diffusionRamseyPath (f : ℝ → ℝ) (θ ρ n δ : ℝ) (gj k c : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ t → 0 < k t) ∧ (∀ t, 0 ≤ t → 0 < c t) ∧
    (∀ t, 0 ≤ t → HasDerivAt k (f (k t) - c t - (n + gj t + δ) * k t) t) ∧
    (∀ t, 0 < t → HasDerivAt c (c t * ((deriv f (k t) - δ - ρ) / θ - gj t)) t)

/-- Acemoglu, §18.2.2, MS p. 709: from `K̇ = F(K, AⱼL) − C − δK`, constant returns,
`Ȧⱼ = gⱼAⱼ` and `L̇ = nL`, `k = K/(AⱼL)` obeys `k̇ = f(k) − c − (n + gⱼ + δ)k` with
`c = C/(AⱼL)` and `f(k) = F(k, 1)`. -/
theorem section_18_2_2_resource {F : ℝ → ℝ → ℝ} {K C Aj L : ℝ → ℝ} {δ n gj t : ℝ}
    (hA : 0 < Aj t) (hL : 0 < L t)
    (hCRS : F (K t) (Aj t * L t) = Aj t * L t * F (K t / (Aj t * L t)) 1)
    (hK : HasDerivAt K (F (K t) (Aj t * L t) - C t - δ * K t) t)
    (hAd : HasDerivAt Aj (gj * Aj t) t) (hLd : HasDerivAt L (n * L t) t) :
    HasDerivAt (fun u => K u / (Aj u * L u))
      (F (K t / (Aj t * L t)) 1 - C t / (Aj t * L t) - (n + gj + δ) * (K t / (Aj t * L t)))
      t := by
  have hE : HasDerivAt (fun u => Aj u * L u) ((n + gj) * (Aj t * L t)) t :=
    (hAd.mul hLd).congr_deriv (by ring)
  refine (hK.div hE (mul_pos hA hL).ne').congr_deriv ?_
  rw [hCRS]
  field_simp
  ring

/-- Acemoglu, §18.2.2, MS pp. 709–710: the per-capita Euler equation
`c̃̇/c̃ = (r − ρ)/θ` and `Ȧⱼ = gⱼAⱼ` give `ċ/c = (r − ρ)/θ − gⱼ` for `c = c̃/Aⱼ`. -/
theorem section_18_2_2_euler {ct Aj : ℝ → ℝ} {r ρ θ gj t : ℝ} (hA : 0 < Aj t)
    (hc : HasDerivAt ct (ct t * ((r - ρ) / θ)) t) (hAd : HasDerivAt Aj (gj * Aj t) t) :
    HasDerivAt (fun u => ct u / Aj u) (ct t / Aj t * ((r - ρ) / θ - gj)) t := by
  refine (hc.div hAd hA.ne').congr_deriv ?_
  field_simp

/-- Acemoglu, Proposition 18.3 (steady state), MS p. 709. Under `P` (which contains
`ρ − n > (1 − θ)g` as `d > 0` and the neoclassical and CRRA assumptions): `f'(k) = ρ + δ + θg`
has a unique positive root `k*`; `c* = f(k*) − (n + g + δ)k* > 0`; the steady states of the
system ((18.4) with `diffusionRamseyPath`) are exactly `(a*, k*, c*)`; and per-capita
consumption `Aⱼ(t)c* = a* A(0)e^{gt} c*` grows at `g`. Reuses Chapter 8's `proposition_8_6`. -/
theorem proposition_18_3_steady_state {f : ℝ → ℝ} {θ ρ n δ σ g lam A0 : ℝ} (hσ : 0 < σ)
    (hβ : 0 < σ + g - lam) (hθ : 0 < θ)
    (P : CassPrimitives f (crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ)) :
    (∃! k : ℝ, 0 < k ∧ deriv f k = ρ + δ + θ * g) ∧
    deriv f (cassSteady P) = ρ + δ + θ * g ∧
    cassSteadyConsumption P = f (cassSteady P) - (n + g + δ) * cassSteady P ∧
    0 < cassSteadyConsumption P ∧
    (∀ x k c : ℝ, 0 < k → 0 < c →
      ((σ - (σ + g - lam) * x = 0 ∧ f k - c - (n + diffusionTechGrowth σ lam x + δ) * k = 0 ∧
          c * ((deriv f k - δ - ρ) / θ - diffusionTechGrowth σ lam x) = 0) ↔
        (x = diffusionGapStar σ g lam ∧ k = cassSteady P ∧ c = cassSteadyConsumption P))) ∧
    ∀ t, HasDerivAt (fun u => diffusionGapStar σ g lam * (A0 * Real.exp (g * u)) *
        cassSteadyConsumption P)
      (g * (diffusionGapStar σ g lam * (A0 * Real.exp (g * t)) * cassSteadyConsumption P)) t := by
  obtain ⟨hex, hks, hcs, hcpos, -⟩ :=
    Acemoglu.NeoclassicalGrowth.proposition_8_6 (A₀ := A0) P
  have gstar := diffusionTechGrowth_star (g := g) (lam := lam) hσ
  have hθ0 := hθ.ne'
  refine ⟨hex, hks, hcs, hcpos, fun x k c hk hc => ⟨?_, ?_⟩, fun t => ?_⟩
  · rintro ⟨hx, hke, hce⟩
    have hx' := (diffusionGapStar_spec hβ x).mp hx
    rw [hx', gstar] at hke hce
    have hr : (deriv f k - δ - ρ) / θ - g = 0 := by
      rcases mul_eq_zero.mp hce with h | h
      · exact absurd h hc.ne'
      · exact h
    have hd : deriv f k = ρ - n - (1 - θ) * g + (n + g + δ) := by
      field_simp at hr
      linarith
    have hkk := (cassSteady_eq P hk hd).symm
    refine ⟨hx', hkk, ?_⟩
    rw [hcs, ← hkk]
    linarith
  · rintro ⟨hx, hkk, hcc⟩
    have hx0 : σ - (σ + g - lam) * x = 0 := (diffusionGapStar_spec hβ x).mpr hx
    rw [hx, gstar, hkk, hcc, hks, hcs]
    refine ⟨hx ▸ hx0, by ring, ?_⟩
    field_simp
    ring
  · have hE : HasDerivAt (fun u => A0 * Real.exp (g * u)) (g * (A0 * Real.exp (g * t))) t := by
      have := ((hasDerivAt_id t).const_mul g).exp.const_mul A0
      refine this.congr_deriv ?_
      simp only [id]
      ring
    exact ((hE.const_mul (diffusionGapStar σ g lam)).mul_const
      (cassSteadyConsumption P)).congr_deriv (by ring)

/-- A differentiable function on `(0, ∞)` that converges cannot have a derivative converging to
a nonzero limit (mean value theorem; a `t > 0` version of EconomicGrowth's
`derivative_limit_zero`). -/
theorem diffusion_deriv_limit_zero {x dx : ℝ → ℝ} {l v : ℝ}
    (hd : ∀ t, 0 < t → HasDerivAt x (dx t) t) (hl : Tendsto x atTop (𝓝 l))
    (hv : Tendsto dx atTop (𝓝 v)) : v = 0 := by
  have key : ∀ {x dx : ℝ → ℝ} {l v : ℝ}, (∀ t, 0 < t → HasDerivAt x (dx t) t) →
      Tendsto x atTop (𝓝 l) → Tendsto dx atTop (𝓝 v) → 0 < v → False := by
    intro x dx l v hd hl hv hv0
    obtain ⟨A, hA⟩ := eventually_atTop.mp
      ((hl.eventually (Metric.ball_mem_nhds l one_pos)).and
        (hv.eventually (lt_mem_nhds (half_lt_self hv0))))
    set A0 := max A 1
    set B := A0 + 4 / v
    have hAB : A0 < B := by have := div_pos (by norm_num : (0 : ℝ) < 4) hv0; linarith
    have hA0 : A ≤ A0 := le_max_left _ _
    have hA1 : 1 ≤ A0 := le_max_right _ _
    obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope (f := x) (f' := dx) hAB
      (fun u hu => (hd u (by linarith [hu.1])).continuousAt.continuousWithinAt)
      (fun u hu => hd u (by linarith [hu.1]))
    have hdξ := (hA ξ (by linarith [hξ.1])).2
    rw [hξe, lt_div_iff₀ (sub_pos.mpr hAB)] at hdξ
    have hBA : B - A0 = 4 / v := by simp only [B]; ring
    rw [hBA] at hdξ
    have h4 : v / 2 * (4 / v) = 2 := by field_simp; norm_num
    have h1 := (hA B (by linarith)).1
    have h2 := (hA A0 hA0).1
    rw [Real.dist_eq, abs_lt] at h1 h2
    linarith
  rcases lt_trichotomy v 0 with h | h | h
  · exact (key (x := fun t => -x t) (dx := fun t => -dx t) (fun t ht => (hd t ht).neg) hl.neg
      hv.neg (by linarith)).elim
  · exact h
  · exact (key hd hl hv h).elim

/-- Acemoglu, Proposition 18.3, MS pp. 709–710: if an equilibrium path (`diffusionRamseyPath`)
with `gⱼ(t) → g` converges to positive limits `(k̄, c̄)`, then `(k̄, c̄) = (k*, c*)`: the
steady state is the only possible limit of the non-autonomous system. -/
theorem proposition_18_3_limit {f : ℝ → ℝ} {θ ρ n δ g : ℝ} (hθ : 0 < θ)
    (P : CassPrimitives f (crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ))
    {gj k c : ℝ → ℝ} {kbar cbar : ℝ} (hpath : diffusionRamseyPath f θ ρ n δ gj k c)
    (hg : Tendsto gj atTop (𝓝 g)) (hk : Tendsto k atTop (𝓝 kbar))
    (hc : Tendsto c atTop (𝓝 cbar)) (hkb : 0 < kbar) (hcb : 0 < cbar) :
    kbar = cassSteady P ∧ cbar = cassSteadyConsumption P := by
  obtain ⟨-, -, hkd, hcd⟩ := hpath
  have hθ0 := hθ.ne'
  have fcont : ContinuousAt f kbar := (P.f_diff kbar hkb).continuousAt
  have f'cont : ContinuousAt (deriv f) kbar := P.f_prime_cont.continuousAt (Ioi_mem_nhds hkb)
  have hv1 := diffusion_deriv_limit_zero (x := k)
    (dx := fun t => f (k t) - c t - (n + gj t + δ) * k t) (fun t ht => hkd t ht.le) hk
    (((fcont.tendsto.comp hk).sub hc).sub (((hg.const_add n).add_const δ).mul hk))
  have hv2 := diffusion_deriv_limit_zero (x := c)
    (dx := fun t => c t * ((deriv f (k t) - δ - ρ) / θ - gj t)) hcd hc
    (hc.mul (((((f'cont.tendsto.comp hk).sub_const δ).sub_const ρ).div_const θ).sub hg))
  have hr : (deriv f kbar - δ - ρ) / θ - g = 0 := by
    rcases mul_eq_zero.mp hv2 with h | h
    · exact absurd h hcb.ne'
    · exact h
  have hd : deriv f kbar = ρ - n - (1 - θ) * g + (n + g + δ) := by
    field_simp at hr
    linarith
  have hkk := (cassSteady_eq P hkb hd).symm
  refine ⟨hkk, ?_⟩
  change cbar = f (cassSteady P) - (n + g + δ) * cassSteady P
  rw [← hkk]
  linarith

/-- Global saddle-path stability for a given technology growth path `gⱼ(·)`: from every
`k(0) > 0` there is an equilibrium path (`diffusionRamseyPath`) converging to `(ks, cs)`. For a
non-constant `gⱼ` this is the stable manifold of an asymptotically autonomous planar flow, proved
in `DiffusionSaddleGlobal`; in this module it enters Proposition 18.3 as a hypothesis, with the
instances `diffusionSaddleStatement_const` and `diffusionSaddleStatement_at_gap_star`. -/
def diffusionSaddleStatement (f : ℝ → ℝ) (θ ρ n δ : ℝ) (gj : ℝ → ℝ) (ks cs : ℝ) : Prop :=
  ∀ k0 : ℝ, 0 < k0 → ∃ k c : ℝ → ℝ, k 0 = k0 ∧ diffusionRamseyPath f θ ρ n δ gj k c ∧
    Tendsto k atTop (𝓝 ks) ∧ Tendsto c atTop (𝓝 cs)

/-- Instance of `diffusionSaddleStatement`: with a constant technology growth rate `gⱼ ≡ g` the
system is Chapter 8's normalised Cass model, whose global saddle path is `proposition_8_7`. -/
theorem diffusionSaddleStatement_const {f : ℝ → ℝ} {θ ρ n δ g : ℝ} (hθ : 0 < θ)
    (hθ1 : θ ≠ 1) (P : CassPrimitives f (crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ)) :
    diffusionSaddleStatement f θ ρ n δ (fun _ => g) (cassSteady P)
      (cassSteadyConsumption P) := by
  intro k0 hk0
  obtain ⟨k, c, μ, h0, hsol, hk, heul, -, hlim, hclim, -⟩ :=
    Acemoglu.NeoclassicalGrowth.proposition_8_7 hθ hθ1 P hk0
  have hθ0 := hθ.ne'
  refine ⟨k, c, h0, ⟨hk, hsol.1, fun t ht => ?_, fun t ht => ?_⟩, hlim, hclim⟩
  · exact (hsol.2.2.1 t ht).congr_deriv (by ring)
  · refine (heul t ht).congr_deriv ?_
    field_simp

/-- A country starting at its steady-state gap, `a(0) = a*`, stays there, so `gⱼ(t) = g`. -/
theorem diffusion_gap_const {σ g lam : ℝ} (hσ : 0 < σ) (hβ : 0 < σ + g - lam) {a : ℝ → ℝ}
    (ha : ∀ t, HasDerivAt a (σ - (σ + g - lam) * a t) t)
    (ha0 : a 0 = diffusionGapStar σ g lam) (t : ℝ) :
    diffusionTechGrowth σ lam (a t) = g := by
  rw [diffusion_gap_closed_form hβ ha t]
  unfold diffusionGapPath
  rw [ha0, sub_self, zero_mul, add_zero]
  exact diffusionTechGrowth_star hσ

/-- Instance of the hypothesis of `proposition_18_3`: a country with `a(0) = a*`. -/
theorem diffusionSaddleStatement_at_gap_star {f : ℝ → ℝ} {θ ρ n δ σ g lam : ℝ} (hσ : 0 < σ)
    (hβ : 0 < σ + g - lam) (hθ : 0 < θ) (hθ1 : θ ≠ 1)
    (P : CassPrimitives f (crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ)) {a : ℝ → ℝ}
    (ha : ∀ t, HasDerivAt a (σ - (σ + g - lam) * a t) t)
    (ha0 : a 0 = diffusionGapStar σ g lam) :
    diffusionSaddleStatement f θ ρ n δ (fun t => diffusionTechGrowth σ lam (a t))
      (cassSteady P) (cassSteadyConsumption P) := by
  have : (fun t => diffusionTechGrowth σ lam (a t)) = fun _ => g :=
    funext (diffusion_gap_const hσ hβ ha ha0)
  rw [this]
  exact diffusionSaddleStatement_const hθ hθ1 P

/-- Acemoglu, Proposition 18.3, MS pp. 709–710 (= Exercise 18.8 (2), p. 745). With
`ρ − n > (1 − θ)g` (inside `P`), `σ > 0`, `λ < g`: the unique steady state has (18.5) and
`f'(k*) = ρ + δ + θg`; `a(t) → a*` and `gⱼ(t) → g` from every `a(0) > 0`; every convergent
equilibrium path converges to `(k*, c*)`; and, given `diffusionSaddleStatement` for the
country's own `gⱼ(·)` (proved when `a(0) = a*`), from every `k(0) > 0` there is an equilibrium
path converging to `(k*, c*)`. -/
theorem proposition_18_3 {f : ℝ → ℝ} {θ ρ n δ σ g lam : ℝ} (hσ : 0 < σ) (hlam : lam < g)
    (hθ : 0 < θ) (P : CassPrimitives f (crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ))
    {a : ℝ → ℝ} (ha : ∀ t, HasDerivAt a (σ - (σ + g - lam) * a t) t)
    (hsaddle : diffusionSaddleStatement f θ ρ n δ (fun t => diffusionTechGrowth σ lam (a t))
      (cassSteady P) (cassSteadyConsumption P)) :
    (∃! k : ℝ, 0 < k ∧ deriv f k = ρ + δ + θ * g) ∧
    deriv f (cassSteady P) = ρ + δ + θ * g ∧ 0 < cassSteadyConsumption P ∧
    Tendsto a atTop (𝓝 (diffusionGapStar σ g lam)) ∧
    Tendsto (fun t => diffusionTechGrowth σ lam (a t)) atTop (𝓝 g) ∧
    (∀ k c : ℝ → ℝ, ∀ kbar cbar : ℝ,
      diffusionRamseyPath f θ ρ n δ (fun t => diffusionTechGrowth σ lam (a t)) k c →
      Tendsto k atTop (𝓝 kbar) → Tendsto c atTop (𝓝 cbar) → 0 < kbar → 0 < cbar →
      kbar = cassSteady P ∧ cbar = cassSteadyConsumption P) ∧
    diffusionSaddleStatement f θ ρ n δ (fun t => diffusionTechGrowth σ lam (a t))
      (cassSteady P) (cassSteadyConsumption P) := by
  have hβ : 0 < σ + g - lam := by linarith
  obtain ⟨hex, hks, -, hcpos, -⟩ :=
    proposition_18_3_steady_state (lam := lam) (A0 := 1) hσ hβ hθ P
  exact ⟨hex, hks, hcpos, diffusion_gap_tendsto hβ ha, diffusion_growth_tendsto hσ hβ ha,
    fun k c kbar cbar hp hk hc hkb hcb =>
      proposition_18_3_limit hθ P hp (diffusion_growth_tendsto hσ hβ ha) hk hc hkb hcb,
    hsaddle⟩

/-- Non-vacuity of Proposition 18.3: Cobb–Douglas `f(k) = k^α` with CRRA utility satisfies its
primitive hypotheses whenever `ρ − n > (1 − θ)g` and `n + g + δ > 0`. -/
theorem proposition_18_3_instance {α θ ρ n δ g : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ)
    (hθ1 : θ ≠ 1) (hd : ρ - n > (1 - θ) * g) (hm : 0 < n + g + δ) :
    CassPrimitives (fun k : ℝ => k ^ α) (crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ) :=
  ramseySaddle_primitives hα0 hα1 hθ hθ1 (by linarith) hm

/-- Acemoglu, Exercise 18.8 (1), MS p. 745: the transversality condition at the steady state
(the steady capital stock valued at the shadow price decaying at rate `ρ − n − (1 − θ)g`)
holds iff `ρ − nⱼ > (1 − θ)g`. Chapter 8's `equation_8_32`. -/
theorem exercise_18_8_1 {ρ n θ g ks : ℝ} (hks : 0 < ks) :
    Tendsto (fun t => ks * Real.exp (-(ρ - (1 - θ) * g - n) * t)) atTop (𝓝 0) ↔
      ρ - n > (1 - θ) * g :=
  Acemoglu.NeoclassicalGrowth.equation_8_32 hks

/-- Correction to Proposition 18.3 (as to Props 8.6–8.7): the printed condition
`ρ − nⱼ > (1 − θ)g` allows `ρ ≤ nⱼ` when `θ > 1`; then (18.6) diverges to `+∞` along every
per-capita consumption path with `c̃^{1−θ} ≤ 1/2`, because of its constant term, so the
household problem is not well posed and `ρ > nⱼ` is also needed. Chapter 8's
`detrend_objective_diverges`; `proposition_18_3_needs_rho_gt_n_params` gives parameters. -/
theorem proposition_18_3_needs_rho_gt_n {θ ρ n : ℝ} (hθ : 1 < θ) (hρn : ρ ≤ n)
    {c : ℝ → ℝ} (hc : ∀ t, 0 ≤ t → 0 < c t) (hcc : ContinuousOn c (Ici 0))
    (hhalf : ∀ t, 0 ≤ t → c t ^ (1 - θ) ≤ 1 / 2) :
    Tendsto (fun T => ∫ t in (0 : ℝ)..T, Real.exp (-(ρ - n) * t) * crraUtility θ (c t)) atTop
      atTop :=
  Acemoglu.NeoclassicalGrowth.detrend_objective_diverges hθ hρn hc hcc hhalf

/-- Parameters for the correction: `θ = 2`, `g = 1`, `ρ = nⱼ = 0` satisfy the printed condition
`ρ − nⱼ > (1 − θ)g` but not `ρ > nⱼ`. -/
theorem proposition_18_3_needs_rho_gt_n_params :
    (0 : ℝ) - 0 > (1 - 2) * 1 ∧ ¬ ((0 : ℝ) > 0) :=
  Acemoglu.NeoclassicalGrowth.assumption_4_without_4'

/-- Acemoglu, Exercise 18.9 (1), MS p. 746: with country-specific `ρⱼ` (and `nⱼ`), each
country has a unique steady state with `f'(kⱼ*) = ρⱼ + δ + θg` and `cⱼ* > 0`; per-capita
consumption `aⱼ* A(0)e^{gt} cⱼ*` grows at the common rate `g`; and more patient countries
(`ρᵢ < ρⱼ`) have more capital per effective worker. Part (3) (saddle-path stability) is
`proposition_18_3` country by country; part (2) (intuition) is not formalised. -/
theorem exercise_18_9 {ι : Type*} {f : ℝ → ℝ} {θ δ g A0 : ℝ} (ρ n σ lam : ι → ℝ)
    (hσ : ∀ j, 0 < σ j) (hβ : ∀ j, 0 < σ j + g - lam j) (hθ : 0 < θ)
    (P : ∀ j, CassPrimitives f (crraUtility θ) (ρ j - n j - (1 - θ) * g) (n j + g + δ))
    (j : ι) :
    (∃! k : ℝ, 0 < k ∧ deriv f k = ρ j + δ + θ * g) ∧
    deriv f (cassSteady (P j)) = ρ j + δ + θ * g ∧ 0 < cassSteadyConsumption (P j) ∧
    (∀ t, HasDerivAt (fun u => diffusionGapStar (σ j) g (lam j) * (A0 * Real.exp (g * u)) *
        cassSteadyConsumption (P j))
      (g * (diffusionGapStar (σ j) g (lam j) * (A0 * Real.exp (g * t)) *
        cassSteadyConsumption (P j))) t) ∧
    ∀ i, ρ i < ρ j → cassSteady (P j) < cassSteady (P i) := by
  obtain ⟨hex, hks, -, hcpos, -, hgrow⟩ :=
    proposition_18_3_steady_state (lam := lam j) (A0 := A0) (hσ j) (hβ j) hθ (P j)
  refine ⟨hex, hks, hcpos, hgrow, fun i hi => ?_⟩
  have hanti : StrictAntiOn (deriv f) (Ioi 0) :=
    ((P j).f_conc.subset Ioi_subset_Ici_self (convex_Ioi 0)).strictAntiOn_deriv (P j).f_diff
  have hkis := (proposition_18_3_steady_state (lam := lam i) (A0 := A0) (hσ i) (hβ i) hθ
    (P i)).2.1
  have hki := (cassSteady_spec (P i)).1
  have hkj := (cassSteady_spec (P j)).1
  by_contra hle
  have := hanti.antitoneOn (mem_Ioi.mpr hki) (mem_Ioi.mpr hkj) (not_lt.mp hle)
  rw [hks, hkis] at this
  linarith

end DiffusionRamsey

end Acemoglu.TechnologyDiffusion

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Technology transfer with an exogenous world growth rate (§18.3.1)

Acemoglu, *Introduction to Modern Economic Growth*, §18.3.1 (MS pp. 713–715), equations
(18.7)–(18.11), Proposition 18.4 (steady-state part) and Exercises 18.12–18.13 (MS pp. 746–747).

Each country `j` is the Chapter 13 lab-equipment economy (`AcemogluExpandingVariety`), except that
the innovation possibilities frontier is (18.9) `Ṅ_j = η_j (N/N_j)^φ Z_j` and research costs `ζ_j`
per unit; the world frontier grows exogenously, (18.10) `N(t) = N(0)e^{gt}`.

* Statics (18.7)–(18.8) are Chapter 13's: `Y_j = N_jL_j/(1−β)`, `π_j = βL_j`, and the resource
  constraint is `C_j + ζ_jZ_j = κ_jN_j` (`equation_18_7`, `equation_18_8`).
* The equilibrium of one country given the world path: `TechTransferEquilibrium` (general
  profit flow `π̄` and net output per variety `κ`), `techTransferEquilibrium` (the book's
  `π̄ = βL_j`, `κ = β(2−β)L_j/(1−β)`). While the relative position `N/N_j` is constant, a country is
  a Chapter 13 economy with research productivity `η(N/N_j)^φ/ζ` (`techTransfer_toLabEquip`,
  `techTransfer_ofLabEquip`).
* (18.11): free entry with `V* = π̄/r*` holds iff `ν = ν* = (ηπ̄/(ζr*))^{1/φ}`
  (`equation_18_11`, `techTransfer_nu`, `techTransfer_nu_rpow`); `ν*` rises with `η` and `L`
  and falls with `ζ` (`equation_18_11_comparative`).
* Proposition 18.4, steady state: under `ρ > (1−θ)g` the path `N_j = ν*N(0)e^{gt}` with
  `r ≡ r* = ρ + θg` is an equilibrium, and every equilibrium in which `N_j/N` is constant has
  `N_j/N = ν*` and `r ≡ r*` (`proposition_18_4`, core `techTransfer_steady_core`). The condition
  `ρ > (1−θ)g` is necessary (`proposition_18_4_condition_necessary`). The stability half is in
  `TechTransferDynamics`.
* Exercise 18.12: relative incomes are `(ζ_k/ζ_i)^{1/φ}` (`exercise_18_12_1`); a fourfold
  difference in `ζ` gives a thirtyfold income difference iff `φ = ln 4/ln 30`
  (`exercise_18_12_2`), and `2/5 < ln 4/ln 30 < 1/2` (`exercise_18_12_2_bounds`).
* Exercise 18.13: with country-specific discount rates `ρ_j` each country has the unique steady
  state `ν_j* = (η_jπ̄_j/(ζ_j(ρ_j+θg)))^{1/φ}`, all growing at `g` (`exercise_18_13`).
-/

namespace Acemoglu.TechnologyDiffusion

open Filter Topology Set MeasureTheory
open Acemoglu.ExpandingVariety

section TechTransfer

/-- Acemoglu, (18.7), MS p. 713 (with Chapter 13's (13.10)–(13.12)): with every machine variety
used in quantity `x = L_j` (the monopoly price is `1` at `ψ = 1−β`), output is
`Y_j = N_jL_j/(1−β)` and each technology monopolist earns `π_j = βL_j`. -/
theorem equation_18_7 {β Nj Lj : ℝ} (hL : 0 < Lj) :
    1 / (1 - β) * (∫ _v in (0 : ℝ)..Nj, Lj ^ (1 - β)) * Lj ^ β = Nj * Lj / (1 - β) ∧
      (1 - (1 - β)) * ((1 : ℝ) ^ (-(1 / β)) * Lj) = β * Lj :=
  ⟨by rw [equation_13_2, equation_13_12 hL], equation_13_10_11.2⟩

/-- Acemoglu, (18.8), MS p. 714: with `X_j = (1−β)N_jL_j` and `Y_j = N_jL_j/(1−β)` the resource
constraint `C_j + X_j + ζ_jZ_j = Y_j` is `C_j + ζ_jZ_j = κ_jN_j`, `κ_j = β(2−β)L_j/(1−β)`. -/
theorem equation_18_8 {β L N C ζ Z : ℝ} (hβ1 : β < 1) :
    C + (1 - β) * N * L + ζ * Z = N * L / (1 - β) ↔ C + ζ * Z = labEquip_kappa β L * N :=
  labEquip_resource_iff hβ1

/-- Acemoglu, (18.10), MS p. 714: the world technology frontier `N(t) = N(0)e^{gt}`. -/
noncomputable def techTransfer_world (N0 g t : ℝ) : ℝ := N0 * Real.exp (g * t)

/-- Acemoglu, (18.10), MS p. 714: `Ṅ = gN`. -/
theorem equation_18_10 (N0 g t : ℝ) :
    HasDerivAt (techTransfer_world N0 g) (g * techTransfer_world N0 g t) t := by
  have h := (((hasDerivAt_id' t).const_mul g).exp).const_mul N0
  unfold techTransfer_world
  convert h using 1
  ring

theorem techTransfer_world_pos {N0 g : ℝ} (hN0 : 0 < N0) (t : ℝ) :
    0 < techTransfer_world N0 g t := by
  unfold techTransfer_world; positivity

/-- The common steady-state interest rate `r* = ρ + θg` (MS p. 715). -/
noncomputable def techTransfer_rstar (ρ θ g : ℝ) : ℝ := ρ + θ * g

/-- Acemoglu, (18.11), MS p. 715: the steady-state relative technology
`ν* = (ηπ̄/(ζr))^{1/φ}` (in the book `π̄ = βL_j`, `r = r*`). -/
noncomputable def techTransfer_nu (η ζ φ prof r : ℝ) : ℝ := (η * prof / (ζ * r)) ^ (1 / φ)

theorem techTransfer_nu_pos {η ζ φ prof r : ℝ} (hη : 0 < η) (hζ : 0 < ζ) (hprof : 0 < prof)
    (hr : 0 < r) : 0 < techTransfer_nu η ζ φ prof r := by
  unfold techTransfer_nu; positivity

/-- `(ν*)^φ = ηπ̄/(ζr)`. -/
theorem techTransfer_nu_rpow {η ζ φ prof r : ℝ} (hη : 0 < η) (hζ : 0 < ζ) (hφ : 0 < φ)
    (hprof : 0 < prof) (hr : 0 < r) :
    techTransfer_nu η ζ φ prof r ^ φ = η * prof / (ζ * r) := by
  unfold techTransfer_nu
  rw [one_div, Real.rpow_inv_rpow (by positivity) hφ.ne']

/-- Acemoglu, (18.11), MS pp. 714–715: **free entry pins down relative technology**. With
`N_j = νN` the benefit of a unit of research spending is `η(1/ν)^φV*`, `V* = π̄/r`; it equals the
cost `ζ` iff `ν = ν* = (ηπ̄/(ζr))^{1/φ}`. -/
theorem equation_18_11 {η ζ φ prof r ν : ℝ} (hη : 0 < η) (hζ : 0 < ζ) (hφ : 0 < φ)
    (hprof : 0 < prof) (hr : 0 < r) (hν : 0 < ν) :
    η * (1 / ν) ^ φ * (prof / r) = ζ ↔ ν = techTransfer_nu η ζ φ prof r := by
  have hνφ : 0 < ν ^ φ := Real.rpow_pos_of_pos hν φ
  rw [one_div, Real.inv_rpow hν.le]
  constructor
  · intro h
    have h' : ν ^ φ = η * prof / (ζ * r) := by
      field_simp at h ⊢
      linarith
    unfold techTransfer_nu
    rw [← h', one_div, Real.rpow_rpow_inv hν.le hφ.ne']
  · intro h
    rw [h, techTransfer_nu_rpow hη hζ hφ hprof hr]
    field_simp

/-- Acemoglu, MS p. 715 (after (18.11)): **countries with better innovation possibilities,
lower research costs or more workers are more advanced**: `ν*` is strictly increasing in `η` and
in `π̄ = βL`, strictly decreasing in `ζ`. -/
theorem equation_18_11_comparative {η ζ φ prof r : ℝ} (hη : 0 < η) (hζ : 0 < ζ) (hφ : 0 < φ)
    (hprof : 0 < prof) (hr : 0 < r) {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    techTransfer_nu x ζ φ prof r < techTransfer_nu y ζ φ prof r ∧
      techTransfer_nu η ζ φ x r < techTransfer_nu η ζ φ y r ∧
      techTransfer_nu η y φ prof r < techTransfer_nu η x φ prof r := by
  have hy : 0 < y := hx.trans hxy
  have hp : 0 < 1 / φ := by positivity
  unfold techTransfer_nu
  refine ⟨Real.rpow_lt_rpow (by positivity) ?_ hp, Real.rpow_lt_rpow (by positivity) ?_ hp,
    Real.rpow_lt_rpow (by positivity) ?_ hp⟩
  · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hxy hprof) (by positivity)
  · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hxy hη) (by positivity)
  · exact div_lt_div_of_pos_left (by positivity) (by positivity)
      (mul_lt_mul_of_pos_right hxy hr)

/-- `(1/ν*)^φ = ζr/(ηπ̄)`. -/
theorem techTransfer_inv_nu_rpow {η ζ φ prof r : ℝ} (hη : 0 < η) (hζ : 0 < ζ) (hφ : 0 < φ)
    (hprof : 0 < prof) (hr : 0 < r) :
    (1 / techTransfer_nu η ζ φ prof r) ^ φ = ζ * r / (η * prof) := by
  rw [one_div, Real.inv_rpow (techTransfer_nu_pos hη hζ hprof hr).le,
    techTransfer_nu_rpow hη hζ hφ hprof hr, inv_div]

/-- Acemoglu, §18.3.1, MS pp. 713–715: **an equilibrium of country `j` given the world path**
`N_w(t)`. As in Chapter 13 (`LabEquipEquilibrium`), with the static allocation substituted:
(18.9) `Ṅ_j = η(N_w/N_j)^φ Z_j`, `Z_j ≥ 0`; (18.8) `C_j + ζZ_j = κN_j`; the Euler equation with
`C_j > 0` (preferences (18.6) with `n_j = 0`); the value (13.7) of the profit flow `π̄`; free
entry `η(N_w/N_j)^φ V_j ≤ ζ` with complementary slackness; and the TVC. -/
structure TechTransferEquilibrium (η ζ φ prof κ ρ θ Nj0 : ℝ) (Nw Nj C Z r V : ℝ → ℝ) : Prop where
  init : Nj 0 = Nj0
  r_cont : Continuous r
  nj_pos : ∀ t, 0 ≤ t → 0 < Nj t
  ndot : ∀ t, 0 ≤ t → HasDerivAt Nj (η * (Nw t / Nj t) ^ φ * Z t) t
  z_nonneg : ∀ t, 0 ≤ t → 0 ≤ Z t
  resource : ∀ t, 0 ≤ t → C t + ζ * Z t = κ * Nj t
  c_pos : ∀ t, 0 ≤ t → 0 < C t
  euler : ∀ t, 0 ≤ t → HasDerivAt C (C t * ((r t - ρ) / θ)) t
  value : ∀ t, 0 ≤ t → Tendsto (labEquip_pv r (fun _ => prof) t) atTop (𝓝 (V t))
  free_entry : ∀ t, 0 ≤ t → η * (Nw t / Nj t) ^ φ * V t ≤ ζ
  slack : ∀ t, 0 ≤ t → (η * (Nw t / Nj t) ^ φ * V t - ζ) * Z t = 0
  tvc : Tendsto (fun t => Real.exp (-∫ s in (0 : ℝ)..t, r s) * (Nj t * V t)) atTop (𝓝 0)

/-- Acemoglu, §18.3.1, MS pp. 713–714: the book's country equilibrium, `π̄ = βL_j` and
`κ = β(2−β)L_j/(1−β)` (`equation_18_7`, `equation_18_8`). -/
def techTransferEquilibrium (β η ζ φ L ρ θ Nj0 : ℝ) (Nw Nj C Z r V : ℝ → ℝ) : Prop :=
  TechTransferEquilibrium η ζ φ (β * L) (labEquip_kappa β L) ρ θ Nj0 Nw Nj C Z r V

/-- While `(N_w/N_j)^φ ≡ q`, a country equilibrium is a Chapter 13 equilibrium with research
productivity `ηq/ζ`, unit entry cost and research spending `ζZ_j`. -/
theorem techTransfer_toLabEquip {η ζ φ prof κ ρ θ Nj0 q : ℝ} {Nw Nj C Z r V : ℝ → ℝ}
    (hE : TechTransferEquilibrium η ζ φ prof κ ρ θ Nj0 Nw Nj C Z r V) (hζ : 0 < ζ)
    (hq : ∀ t, 0 ≤ t → (Nw t / Nj t) ^ φ = q) :
    LabEquipEquilibrium (η * q / ζ) 1 prof κ ρ θ Nj0 Nj C (fun t => ζ * Z t) r V := by
  refine ⟨hE.init, hE.r_cont, fun t ht => ?_, fun t ht => mul_nonneg hζ.le (hE.z_nonneg t ht),
    hE.resource, hE.c_pos, hE.euler, hE.value, fun t ht => ?_, fun t ht => ?_, hE.tvc⟩
  · convert hE.ndot t ht using 1
    rw [hq t ht]; field_simp
  · have h := hE.free_entry t ht
    rw [hq t ht] at h
    rw [div_mul_eq_mul_div, div_le_one hζ]; exact h
  · have h := hE.slack t ht
    rw [hq t ht] at h
    rw [show (η * q / ζ * V t - 1) * (ζ * Z t) = (η * q * V t - ζ) * Z t by field_simp]
    exact h

/-- Conversely, a Chapter 13 equilibrium with research productivity `ηq/ζ` and positive `N_j`
with `(N_w/N_j)^φ ≡ q` is a country equilibrium (research spending `Z'/ζ`). -/
theorem techTransfer_ofLabEquip {η ζ φ prof κ ρ θ Nj0 q : ℝ} {Nw Nj C Z r V : ℝ → ℝ}
    (hE : LabEquipEquilibrium (η * q / ζ) 1 prof κ ρ θ Nj0 Nj C Z r V) (hζ : 0 < ζ)
    (hpos : ∀ t, 0 ≤ t → 0 < Nj t) (hq : ∀ t, 0 ≤ t → (Nw t / Nj t) ^ φ = q) :
    TechTransferEquilibrium η ζ φ prof κ ρ θ Nj0 Nw Nj C (fun t => Z t / ζ) r V := by
  refine ⟨hE.init, hE.r_cont, hpos, fun t ht => ?_, fun t ht => div_nonneg (hE.z_nonneg t ht)
    hζ.le, fun t ht => ?_, hE.c_pos, hE.euler, hE.value, fun t ht => ?_, fun t ht => ?_, hE.tvc⟩
  · convert hE.ndot t ht using 1
    rw [hq t ht]; field_simp
  · have h := hE.resource t ht
    rw [mul_div_cancel₀ _ hζ.ne']; exact h
  · have h := hE.free_entry t ht
    rw [hq t ht]
    rw [div_mul_eq_mul_div, div_le_one hζ] at h; exact h
  · have h := hE.slack t ht
    rw [hq t ht]
    rw [show (η * q * V t - ζ) * (Z t / ζ) = (η * q / ζ * V t - 1) * Z t by field_simp]
    exact h

/-- Acemoglu, §18.3.1, MS pp. 714–715: **the steady-state equations**. In an equilibrium with
`N_j = νN_w` (`ν > 0`) and `g > 0`, research is positive, so free entry binds,
`η(1/ν)^φ V_j ≡ ζ`; the value is constant, so (13.8) gives `r ≡ η(1/ν)^φπ̄/ζ`; and consumption
grows at `g`, so the Euler equation gives `r ≡ ρ + θg`. -/
theorem techTransfer_steady_core {η ζ φ prof κ ρ θ Nj0 N0 g ν : ℝ} {Nj C Z r V : ℝ → ℝ}
    (hE : TechTransferEquilibrium η ζ φ prof κ ρ θ Nj0 (techTransfer_world N0 g) Nj C Z r V)
    (hη : 0 < η) (hζ : 0 < ζ) (hθ : 0 < θ) (hN0 : 0 < N0) (hg : 0 < g) (hν : 0 < ν)
    (hss : ∀ t, 0 ≤ t → Nj t = ν * techTransfer_world N0 g t) :
    ∀ t, 0 ≤ t → η * (1 / ν) ^ φ * V t = ζ ∧ r t = η * (1 / ν) ^ φ * prof / ζ ∧
      r t = techTransfer_rstar ρ θ g := by
  set q := (1 / ν) ^ φ with hqdef
  have hqpos : 0 < q := Real.rpow_pos_of_pos (by positivity) φ
  have hq : ∀ t, 0 ≤ t → (techTransfer_world N0 g t / Nj t) ^ φ = q := fun t ht => by
    rw [hss t ht, div_mul_cancel_right₀ (techTransfer_world_pos hN0 t).ne']
    simp only [q, one_div]
  have hE' := techTransfer_toLabEquip hE hζ hq
  -- the derivative of `N_j` from the right, from `N_j = νN_w`
  have hNd : ∀ s, 0 ≤ s → HasDerivWithinAt Nj (g * Nj s) (Ici s) s := fun s hs => by
    rw [hss s hs]
    refine (((equation_18_10 N0 g s).const_mul ν).hasDerivWithinAt).congr_of_mem
      (fun y hy => hss y (hs.trans hy)) (Set.mem_Ici.mpr le_rfl) |>.congr_deriv ?_
    ring
  have hZ : ∀ s, 0 ≤ s → η * q * Z s = g * Nj s := fun s hs => by
    have h1 := (hE.ndot s hs).hasDerivWithinAt (s := Ici s)
    rw [hq s hs] at h1
    exact (uniqueDiffWithinAt_Ici s).eq_deriv _ h1 (hNd s hs)
  have hent : ∀ s, 0 ≤ s → η * q * V s = ζ := fun s hs => by
    have hZpos : 0 < Z s := by
      have h := hZ s hs
      have : 0 < g * Nj s := mul_pos hg (hE.nj_pos s hs)
      by_contra hc
      have hz0 : Z s = 0 := le_antisymm (not_lt.mp hc) (hE.z_nonneg s hs)
      rw [hz0, mul_zero] at h; linarith
    have h := hE.slack s hs
    rw [hq s hs] at h
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · linarith
  have hent' : ∀ s, 0 ≤ s → η * q / ζ * V s = 1 := fun s hs => by
    rw [div_mul_eq_mul_div, hent s hs, div_self hζ.ne']
  intro t ht
  have hr := labEquip_rate_of_entry hE' (by positivity) one_pos hent' ht
  unfold labEquip_rstar at hr
  rw [div_one] at hr
  refine ⟨hent t ht, by rw [hr, div_mul_eq_mul_div], ?_⟩
  -- consumption grows at `g`
  set c := κ - ζ * g / (η * q)
  have hCs : ∀ s, 0 ≤ s → C s = c * Nj s := fun s hs => by
    have h1 := hE.resource s hs
    have h2 := hZ s hs
    have hZs : Z s = g * Nj s / (η * q) := by
      rw [eq_div_iff (by positivity)]; linarith
    simp only [c]
    rw [hZs] at h1
    field_simp at h1 ⊢
    linarith
  have hCd : HasDerivWithinAt C (g * C t) (Ici t) t := by
    rw [hCs t ht]
    refine (((hNd t ht).const_mul c).congr_of_mem (fun y hy => hCs y (ht.trans hy))
      (Set.mem_Ici.mpr le_rfl)).congr_deriv ?_
    ring
  have h := (uniqueDiffWithinAt_Ici t).eq_deriv _ (hE.euler t ht).hasDerivWithinAt hCd
  have hC := hE.c_pos t ht
  have h' : (r t - ρ) / θ = g := by
    have := mul_left_cancel₀ hC.ne' (h.trans (mul_comm _ _))
    exact this
  unfold techTransfer_rstar
  field_simp at h'
  linarith

/-- Acemoglu, Proposition 18.4 (first part, uniqueness), MS p. 715: every equilibrium in which
`N_j/N` is a constant `ν > 0` (with `g > 0`) has `ν = ν*` and `r ≡ r* = ρ + θg`. No condition
on `ρ` is needed here (`proposition_18_4_condition_necessary` derives `ρ > (1−θ)g`). -/
theorem proposition_18_4_unique {η ζ φ prof κ ρ θ N0 g ν Nj0 : ℝ} {Nj C Z r V : ℝ → ℝ}
    (hη : 0 < η) (hζ : 0 < ζ) (hφ : 0 < φ) (hprof : 0 < prof) (hθ : 0 < θ) (hN0 : 0 < N0)
    (hg : 0 < g) (hν : 0 < ν)
    (hE : TechTransferEquilibrium η ζ φ prof κ ρ θ Nj0 (techTransfer_world N0 g) Nj C Z r V)
    (hss : ∀ t, 0 ≤ t → Nj t = ν * techTransfer_world N0 g t) :
    ν = techTransfer_nu η ζ φ prof (techTransfer_rstar ρ θ g) ∧
      ∀ t, 0 ≤ t → r t = techTransfer_rstar ρ θ g := by
  have hcore := techTransfer_steady_core hE hη hζ hθ hN0 hg hν hss
  refine ⟨?_, fun t ht => (hcore t ht).2.2⟩
  have h1 := (hcore 0 le_rfl).2.1
  rw [(hcore 0 le_rfl).2.2] at h1
  have hq : 0 < (1 / ν) ^ φ := Real.rpow_pos_of_pos (by positivity) φ
  have hrs : 0 < techTransfer_rstar ρ θ g := by rw [h1]; positivity
  rw [← equation_18_11 hη hζ hφ hprof hrs hν, h1]
  field_simp

/-- Acemoglu, Proposition 18.4 (first part), MS p. 715: **the steady state exists and is
unique**. Suppose `g > 0`, `ρ > (1−θ)g`, and `gπ̄ < r*κ` (automatic in the book, where
`κ/π̄ = (2−β)/(1−β) > 1 > g/r*`, see `techTransfer_book_kappa`). Then (1) the path
`N_j = ν*N(0)e^{gt}`, `r ≡ r* = ρ + θg`, with `ν*` from (18.11), is an equilibrium; (2) every
equilibrium in which `N_j/N` is a constant `ν > 0` has `ν = ν*` and `r ≡ r*`. -/
theorem proposition_18_4 {η ζ φ prof κ ρ θ N0 g : ℝ} (hη : 0 < η) (hζ : 0 < ζ) (hφ : 0 < φ)
    (hprof : 0 < prof) (hθ : 0 < θ) (hN0 : 0 < N0) (hg : 0 < g) (htvc : (1 - θ) * g < ρ)
    (hκ : g * prof < techTransfer_rstar ρ θ g * κ) :
    (∃ C Z r V : ℝ → ℝ, TechTransferEquilibrium η ζ φ prof κ ρ θ
        (techTransfer_nu η ζ φ prof (techTransfer_rstar ρ θ g) * N0) (techTransfer_world N0 g)
        (fun t => techTransfer_nu η ζ φ prof (techTransfer_rstar ρ θ g) * N0 *
          Real.exp (g * t)) C Z r V ∧ ∀ t, r t = techTransfer_rstar ρ θ g) ∧
      ∀ (ν Nj0 : ℝ) (Nj C Z r V : ℝ → ℝ), 0 < ν →
        TechTransferEquilibrium η ζ φ prof κ ρ θ Nj0 (techTransfer_world N0 g) Nj C Z r V →
        (∀ t, 0 ≤ t → Nj t = ν * techTransfer_world N0 g t) →
        ν = techTransfer_nu η ζ φ prof (techTransfer_rstar ρ θ g) ∧
          ∀ t, 0 ≤ t → r t = techTransfer_rstar ρ θ g := by
  set rs := techTransfer_rstar ρ θ g with hrsdef
  have hrs : 0 < rs := by simp only [hrsdef, techTransfer_rstar]; nlinarith
  set νs := techTransfer_nu η ζ φ prof rs with hνsdef
  have hνs : 0 < νs := techTransfer_nu_pos hη hζ hprof hrs
  refine ⟨?_, fun ν Nj0 Nj C Z r V hν hE hss => ?_⟩
  · set q := (1 / νs) ^ φ with hqdef
    have hqv : q = ζ * rs / (η * prof) := techTransfer_inv_nu_rpow hη hζ hφ hprof hrs
    have hη' : η * q / ζ = rs / prof := by rw [hqv]; field_simp
    have hrs' : labEquip_rstar (η * q / ζ) 1 prof = rs := by
      unfold labEquip_rstar; rw [hη']; field_simp
    have hg' : labEquip_g (η * q / ζ) 1 prof ρ θ = g := by
      unfold labEquip_g; rw [hrs']; simp only [hrsdef, techTransfer_rstar]; field_simp; ring
    have h := labEquip_bgp_equilibrium (η := η * q / ζ) (κ := κ) (ρ := ρ) (θ := θ) (N0 := νs * N0)
      (by rw [hη']; positivity) one_pos hprof (by positivity) (by rw [hg']; exact hg.le)
      (by rw [hg', hrs']; simp only [hrsdef, techTransfer_rstar]; nlinarith)
      (by rw [hg', hη', div_mul_eq_mul_div, lt_div_iff₀ hprof]; nlinarith)
    rw [hg', hrs'] at h
    refine ⟨_, _, _, _, techTransfer_ofLabEquip (Nw := techTransfer_world N0 g) (φ := φ) h hζ
      (fun t _ => by positivity) (fun t _ => ?_), fun _ => rfl⟩
    unfold techTransfer_world
    rw [show N0 * Real.exp (g * t) / (νs * N0 * Real.exp (g * t)) = 1 / νs by
      field_simp]
  · exact proposition_18_4_unique hη hζ hφ hprof hθ hN0 hg hν hE hss

/-- In the book's parametrisation the condition `gπ̄ < r*κ` of `proposition_18_4` follows from
`g < r*` (the TVC condition): `κ = β(2−β)L/(1−β) > βL = π̄`. -/
theorem techTransfer_book_kappa {β L ρ θ g : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hL : 0 < L)
    (hg : 0 < g) (htvc : (1 - θ) * g < ρ) :
    g * (β * L) < techTransfer_rstar ρ θ g * labEquip_kappa β L := by
  have hk := labEquip_profit_lt_kappa hβ0 hβ1 hL
  have hgr : g < techTransfer_rstar ρ θ g := by unfold techTransfer_rstar; nlinarith
  have hp : 0 < β * L := by positivity
  nlinarith

/-- Acemoglu, Proposition 18.4, MS p. 715: **the condition `ρ > (1−θ)g` is necessary**. Every
steady state (`N_j = νN`, `ν > 0`, `g > 0`) has `g < r* = ρ + θg`: the value is the constant
`ζ/(η(1/ν)^φ) > 0` and `r ≡ r*`, so the TVC term is a positive multiple of `e^{(g−r*)t}`. -/
theorem proposition_18_4_condition_necessary {η ζ φ prof κ ρ θ Nj0 N0 g ν : ℝ}
    {Nj C Z r V : ℝ → ℝ}
    (hE : TechTransferEquilibrium η ζ φ prof κ ρ θ Nj0 (techTransfer_world N0 g) Nj C Z r V)
    (hη : 0 < η) (hζ : 0 < ζ) (hθ : 0 < θ) (hN0 : 0 < N0) (hg : 0 < g) (hν : 0 < ν)
    (hss : ∀ t, 0 ≤ t → Nj t = ν * techTransfer_world N0 g t) : (1 - θ) * g < ρ := by
  have hcore := techTransfer_steady_core hE hη hζ hθ hN0 hg hν hss
  set q := (1 / ν) ^ φ
  have hqpos : 0 < q := Real.rpow_pos_of_pos (by positivity) φ
  set rs := techTransfer_rstar ρ θ g
  have hV : ∀ t, 0 ≤ t → V t = ζ / (η * q) := fun t ht => by
    rw [eq_div_iff (by positivity)]; linarith [(hcore t ht).1]
  have hint : ∀ t, 0 ≤ t → ∫ s in (0 : ℝ)..t, r s = rs * t := fun t ht => by
    rw [intervalIntegral.integral_congr (g := fun _ => rs) (fun s hs => by
      rw [uIcc_of_le ht] at hs; exact (hcore s hs.1).2.2), intervalIntegral.integral_const,
      smul_eq_mul, sub_zero, mul_comm]
  have h : Tendsto (fun t => ν * N0 * (ζ / (η * q)) * Real.exp ((g - rs) * t)) atTop (𝓝 0) := by
    refine hE.tvc.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [hint t ht, hss t ht, hV t ht]
    unfold techTransfer_world
    rw [show (g - rs) * t = -(rs * t) + g * t by ring, Real.exp_add]
    ring
  have hlt := (AKMM.Growth.istc_exp_tendsto_zero_iff (by positivity)).mp h
  simp only [rs, techTransfer_rstar] at hlt
  linarith

/-- Acemoglu, Exercise 18.12 (1), MS p. 746: with `L_j = 1` and a common `η`, income per capita
`y_j = N_j/(1−β)` is proportional to `ν_j*`, so relative incomes are
`ν_i*/ν_k* = (ζ_k/ζ_i)^{1/φ}`. -/
theorem exercise_18_12_1 {η ζi ζk φ prof r : ℝ} (hη : 0 < η) (hζi : 0 < ζi) (hζk : 0 < ζk)
    (hprof : 0 < prof) (hr : 0 < r) :
    techTransfer_nu η ζi φ prof r / techTransfer_nu η ζk φ prof r = (ζk / ζi) ^ (1 / φ) := by
  unfold techTransfer_nu
  rw [← Real.div_rpow (by positivity) (by positivity)]
  congr 1
  field_simp

/-- Acemoglu, Exercise 18.12 (2), MS p. 746: **a fourfold difference in `ζ` gives a thirtyfold
income difference iff `φ = ln 4/ln 30`**. -/
theorem exercise_18_12_2 {φ : ℝ} (hφ : 0 < φ) :
    (4 : ℝ) ^ (1 / φ) = 30 ↔ φ = Real.log 4 / Real.log 30 := by
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h30 : 0 < Real.log 30 := Real.log_pos (by norm_num)
  constructor
  · intro h
    have := congrArg Real.log h
    rw [Real.log_rpow (by norm_num)] at this
    field_simp at this ⊢
    linarith
  · intro h
    rw [Real.rpow_def_of_pos (by norm_num), h]
    field_simp
    exact Real.exp_log (by norm_num)

/-- Acemoglu, Exercise 18.12 (2), MS p. 746: `2/5 < ln 4/ln 30 < 1/2` (`4² = 16 < 30 < 32 =
4^{5/2}`): a small `φ`, i.e. a strong effect of the technology gap on adoption, is needed. -/
theorem exercise_18_12_2_bounds : 2 / 5 < Real.log 4 / Real.log 30 ∧
    Real.log 4 / Real.log 30 < 1 / 2 := by
  have h30 : 0 < Real.log 30 := Real.log_pos (by norm_num)
  have e16 : Real.log 16 = 2 * Real.log 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]; norm_num
  have e1024 : Real.log 1024 = 5 * Real.log 4 := by
    rw [show (1024 : ℝ) = 4 ^ 5 by norm_num, Real.log_pow]; norm_num
  have e900 : Real.log 900 = 2 * Real.log 30 := by
    rw [show (900 : ℝ) = 30 ^ 2 by norm_num, Real.log_pow]; norm_num
  have l1 : Real.log 16 < Real.log 30 := Real.log_lt_log (by norm_num) (by norm_num)
  have l2 : Real.log 900 < Real.log 1024 := Real.log_lt_log (by norm_num) (by norm_num)
  constructor
  · rw [lt_div_iff₀ h30]; linarith
  · rw [div_lt_iff₀ h30]; linarith

/-- Acemoglu, Exercise 18.13, MS p. 747 (steady-state part): **country-specific discount
rates**. With `ρ_j` differing, each country `j` with `ρ_j > (1−θ)g` has the steady state
`ν_j* = (η_jπ̄_j/(ζ_j(ρ_j+θg)))^{1/φ}` growing at the common rate `g`, and it is the only one
(interest rates `ρ_j + θg` differ across countries, as there is no capital mobility). -/
theorem exercise_18_13 {J : ℕ} {η ζ prof κ ρ : Fin J → ℝ} {φ θ N0 g : ℝ}
    (hη : ∀ j, 0 < η j) (hζ : ∀ j, 0 < ζ j) (hφ : 0 < φ) (hprof : ∀ j, 0 < prof j)
    (hθ : 0 < θ) (hN0 : 0 < N0) (hg : 0 < g) (htvc : ∀ j, (1 - θ) * g < ρ j)
    (hκ : ∀ j, g * prof j < techTransfer_rstar (ρ j) θ g * κ j) (j : Fin J) :
    (∃ C Z r V : ℝ → ℝ, TechTransferEquilibrium (η j) (ζ j) φ (prof j) (κ j) (ρ j) θ
        (techTransfer_nu (η j) (ζ j) φ (prof j) (techTransfer_rstar (ρ j) θ g) * N0)
        (techTransfer_world N0 g)
        (fun t => techTransfer_nu (η j) (ζ j) φ (prof j) (techTransfer_rstar (ρ j) θ g) * N0 *
          Real.exp (g * t)) C Z r V ∧ ∀ t, r t = techTransfer_rstar (ρ j) θ g) ∧
      ∀ (ν Nj0 : ℝ) (Nj C Z r V : ℝ → ℝ), 0 < ν →
        TechTransferEquilibrium (η j) (ζ j) φ (prof j) (κ j) (ρ j) θ Nj0
          (techTransfer_world N0 g) Nj C Z r V →
        (∀ t, 0 ≤ t → Nj t = ν * techTransfer_world N0 g t) →
        ν = techTransfer_nu (η j) (ζ j) φ (prof j) (techTransfer_rstar (ρ j) θ g) ∧
          ∀ t, 0 ≤ t → r t = techTransfer_rstar (ρ j) θ g :=
  proposition_18_4 (hη j) (hζ j) hφ (hprof j) hθ hN0 hg (htvc j) (hκ j)

end TechTransfer

end Acemoglu.TechnologyDiffusion

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Technology transfer: transitional dynamics and stability (Proposition 18.4, second part)

Acemoglu, *Introduction to Modern Economic Growth*, Proposition 18.4 (MS p. 715), stability
half, and Exercise 18.11 (MS p. 746).

Along an equilibrium in which free entry binds (positive research at every date), write
`m = (N_j/N)^φ` (the state, so `V_j = ζm/η`) and `c = C_j/N_j` (the jump variable).

* The equilibrium conditions reduce to the autonomous planar system
  `ṁ = φ(η(κ−c)/ζ − gm)`, `ċ = c([π̄η/(ζm) + φ(n−g) − ρ]/θ − n)`, `n = η(κ−c)/(ζm)`
  (`techTransfer_reduced_dynamics`, fields `techTransfer_F1`, `techTransfer_F2`; the growth
  rate of `m` is `techTransfer_m_hasDerivAt`). The interest rate is `r = π̄/V + V̇/V`.
* Its unique interior steady state is `m* = ηπ̄/(ζr*) = (ν*)^φ`, `c* = κ − gπ̄/r*`
  (`techTransfer_steady_FG`).
* **Local saddle-path stability** (`proposition_18_4_local`): the Jacobian at the steady state
  (`techTransfer_jacobian`, partial derivatives proved) has determinant `−φc*r*η/(θζm*) < 0`, so
  one negative and one positive eigenvalue (`techTransfer_saddle_eigen`) for one state and one
  jump variable — the saddle-path criterion of Theorem 7.18.
* **Global stability** (deferred): stated as `techTransfer_GlobalStability` — every equilibrium
  with binding free entry has `N_j/N → ν*`. The book gives only a sketch. Proved instance
  (`techTransfer_globalStability_instance`): logarithmic utility (`θ = 1`) and no labour income
  (`κ = π̄`); then the TVC gives `C = ρN_jV_j`, and `m` obeys the linear equation
  `ṁ = φ(ηπ̄/ζ − (ρ+g)m)`, so it converges for every initial condition; the hypothesis is not
  vacuous there (`techTransfer_globalStability_instance_nonvacuous`).
  `proposition_18_4_stability` and `exercise_18_11` apply the hypothesis.
-/

namespace Acemoglu.TechnologyDiffusion

open Filter Topology Set MeasureTheory
open Acemoglu.ExpandingVariety

section TechTransferDynamics

/-- `(a/b)^φ = 1/(b/a)^φ` for `a, b > 0`. -/
theorem techTransfer_rpow_div_flip {a b φ : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a / b) ^ φ = 1 / (b / a) ^ φ := by
  rw [one_div, ← Real.inv_rpow (by positivity), inv_div]

/-- The growth of `m = (N_j/N)^φ`: `ṁ = φm(Ṅ_j/N_j − g)`, with `Ṅ_j = η(N/N_j)^φZ_j` (18.9). -/
theorem techTransfer_m_hasDerivAt {η ζ φ prof κ ρ θ Nj0 N0 g : ℝ} {Nj C Z r V : ℝ → ℝ}
    (hE : TechTransferEquilibrium η ζ φ prof κ ρ θ Nj0 (techTransfer_world N0 g) Nj C Z r V)
    (hN0 : 0 < N0) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => (Nj s / techTransfer_world N0 g s) ^ φ)
      (φ * (Nj t / techTransfer_world N0 g t) ^ φ *
        (η * (techTransfer_world N0 g t / Nj t) ^ φ * Z t / Nj t - g)) t := by
  have hw := techTransfer_world_pos hN0 (g := g) t
  have hn := hE.nj_pos t ht
  have hf := (hE.ndot t ht).div (equation_18_10 N0 g t) hw.ne'
  have ha : 0 < Nj t / techTransfer_world N0 g t := by positivity
  have h := hf.rpow_const (p := φ) (Or.inl ha.ne')
  simp only [Pi.div_apply] at h
  convert h using 1
  rw [Real.rpow_sub_one ha.ne']
  generalize (Nj t / techTransfer_world N0 g t) ^ φ = P
  generalize (techTransfer_world N0 g t / Nj t) ^ φ = Q
  field_simp

/-- The first component of the reduced system: `ṁ = φ(η(κ−c)/ζ − gm)`. -/
noncomputable def techTransfer_F1 (η ζ φ κ g m c : ℝ) : ℝ := φ * (η * (κ - c) / ζ - g * m)

/-- The second component of the reduced system:
`ċ = c([π̄η/(ζm) + φ(η(κ−c)/(ζm) − g) − ρ]/θ − η(κ−c)/(ζm))`. -/
noncomputable def techTransfer_F2 (η ζ φ prof κ ρ θ g m c : ℝ) : ℝ :=
  c * ((prof * η / (ζ * m) + φ * (η * (κ - c) / (ζ * m) - g) - ρ) / θ -
    η * (κ - c) / (ζ * m))

/-- Acemoglu, Proposition 18.4 and Exercise 18.11, MS pp. 715, 746: **the reduced dynamics**.
Along an equilibrium in which free entry binds at every date, `m = (N_j/N)^φ` and
`c = C_j/N_j` solve `ṁ = F₁(m, c)`, `ċ = F₂(m, c)` at every `t > 0`. The interest rate is
recovered from (13.8) and `V_j = ζm/η`: `r = π̄η/(ζm) + ṁ/m`. -/
theorem techTransfer_reduced_dynamics {η ζ φ prof κ ρ θ Nj0 N0 g : ℝ} {Nj C Z r V : ℝ → ℝ}
    (hE : TechTransferEquilibrium η ζ φ prof κ ρ θ Nj0 (techTransfer_world N0 g) Nj C Z r V)
    (hη : 0 < η) (hζ : 0 < ζ) (hθ : 0 < θ) (hN0 : 0 < N0)
    (hbind : ∀ t, 0 ≤ t → η * (techTransfer_world N0 g t / Nj t) ^ φ * V t = ζ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => (Nj s / techTransfer_world N0 g s) ^ φ)
        (techTransfer_F1 η ζ φ κ g ((Nj t / techTransfer_world N0 g t) ^ φ) (C t / Nj t)) t ∧
      HasDerivAt (fun s => C s / Nj s)
        (techTransfer_F2 η ζ φ prof κ ρ θ g ((Nj t / techTransfer_world N0 g t) ^ φ)
          (C t / Nj t)) t := by
  have hmd0 := techTransfer_m_hasDerivAt hE hN0 ht.le
  set m : ℝ → ℝ := fun s => (Nj s / techTransfer_world N0 g s) ^ φ with hmdef
  clear_value m
  rw [show (Nj t / techTransfer_world N0 g t) ^ φ = m t by rw [hmdef]] at hmd0 ⊢
  have hw : ∀ s, 0 < techTransfer_world N0 g s := techTransfer_world_pos hN0
  have hmpos : ∀ s, 0 ≤ s → 0 < m s := fun s hs => by
    have := hE.nj_pos s hs; have := hw s; rw [hmdef]; positivity
  have hflip : ∀ s, 0 ≤ s → (techTransfer_world N0 g s / Nj s) ^ φ = 1 / m s := fun s hs => by
    rw [hmdef]; exact techTransfer_rpow_div_flip (hw s) (hE.nj_pos s hs)
  have hn := hE.nj_pos t ht.le
  have hmt := hmpos t ht.le
  have hC := hE.c_pos t ht.le
  have hZ : Z t = (κ * Nj t - C t) / ζ := by
    rw [eq_div_iff hζ.ne']; linarith [hE.resource t ht.le]
  -- the growth of `N_j`
  have hNj' : η * (techTransfer_world N0 g t / Nj t) ^ φ * Z t =
      Nj t * (η * (κ - C t / Nj t) / (ζ * m t)) := by
    rw [hflip t ht.le, hZ]; field_simp
  have hmd := hmd0
  rw [hNj'] at hmd
  have hF1 : φ * m t * (Nj t * (η * (κ - C t / Nj t) / (ζ * m t)) / Nj t - g) =
      techTransfer_F1 η ζ φ κ g (m t) (C t / Nj t) := by
    unfold techTransfer_F1; field_simp
  rw [hF1] at hmd
  refine ⟨hmd, ?_⟩
  -- the interest rate from the HJB equation
  have hVeq : ∀ s, 0 ≤ s → V s = ζ * m s / η := fun s hs => by
    have h := hbind s hs
    rw [hflip s hs] at h
    have := hmpos s hs
    field_simp at h ⊢
    linarith
  have hVm : HasDerivAt V (ζ * techTransfer_F1 η ζ φ κ g (m t) (C t / Nj t) / η) t := by
    have h1 := (hmd.const_mul ζ).div_const η
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with s hs using hVeq s hs.le
  have hhjb := (equation_13_8 hE.r_cont continuous_const hE.value ht.le).2 ht
  have hr := hhjb.unique hVm
  rw [hVeq t ht.le] at hr
  have hr' : r t = prof * η / (ζ * m t) +
      φ * (η * (κ - C t / Nj t) / (ζ * m t) - g) := by
    unfold techTransfer_F1 at hr
    field_simp at hr ⊢
    linarith
  have hc := (hE.euler t ht.le).div (hE.ndot t ht.le) hn.ne'
  rw [hNj', hr'] at hc
  convert hc using 1
  unfold techTransfer_F2
  field_simp

/-- The steady state of the reduced system: `m* = ηπ̄/(ζr*)` (`= (ν*)^φ`). -/
noncomputable def techTransfer_mstar (η ζ prof r : ℝ) : ℝ := η * prof / (ζ * r)

/-- The steady state of the reduced system: `c* = κ − gπ̄/r*`. -/
noncomputable def techTransfer_cstar (κ prof g r : ℝ) : ℝ := κ - g * prof / r

/-- Acemoglu, Proposition 18.4, MS p. 715: `(m*, c*)` is a steady state of the reduced system,
and `m* = (ν*)^φ`. -/
theorem techTransfer_steady_FG {η ζ φ prof κ ρ θ g : ℝ} (hη : 0 < η) (hζ : 0 < ζ) (hφ : 0 < φ)
    (hprof : 0 < prof) (hθ : 0 < θ) (hr : 0 < techTransfer_rstar ρ θ g) :
    techTransfer_F1 η ζ φ κ g (techTransfer_mstar η ζ prof (techTransfer_rstar ρ θ g))
        (techTransfer_cstar κ prof g (techTransfer_rstar ρ θ g)) = 0 ∧
      techTransfer_F2 η ζ φ prof κ ρ θ g (techTransfer_mstar η ζ prof (techTransfer_rstar ρ θ g))
        (techTransfer_cstar κ prof g (techTransfer_rstar ρ θ g)) = 0 ∧
      techTransfer_mstar η ζ prof (techTransfer_rstar ρ θ g) =
        techTransfer_nu η ζ φ prof (techTransfer_rstar ρ θ g) ^ φ := by
  set rs := techTransfer_rstar ρ θ g with hrs
  have hrs' : rs = ρ + θ * g := rfl
  refine ⟨?_, ?_, (techTransfer_nu_rpow hη hζ hφ hprof hr).symm⟩
  · unfold techTransfer_F1 techTransfer_mstar techTransfer_cstar
    field_simp; ring
  · unfold techTransfer_F2 techTransfer_mstar techTransfer_cstar
    have e1 : prof * η / (ζ * (η * prof / (ζ * rs))) = rs := by field_simp
    have e2 : η * (κ - (κ - g * prof / rs)) / (ζ * (η * prof / (ζ * rs))) = g := by
      field_simp; ring
    rw [e1, e2, hrs']
    field_simp
    ring

/-- A real `2 × 2` matrix `[[a, b], [c, d]]` with negative determinant has one negative and one
positive real eigenvalue: its characteristic polynomial factors as `(λ − λ₁)(λ − λ₂)` with
`λ₁ < 0 < λ₂`. -/
theorem techTransfer_saddle_eigen {a b c d : ℝ} (hdet : a * d - b * c < 0) :
    ∃ l1 l2 : ℝ, l1 < 0 ∧ 0 < l2 ∧ ∀ l, (a - l) * (d - l) - b * c = (l - l1) * (l - l2) := by
  set τ := a + d
  set D := a * d - b * c
  have hdisc : 0 ≤ τ ^ 2 - 4 * D := by nlinarith [sq_nonneg τ]
  set s := Real.sqrt (τ ^ 2 - 4 * D)
  have hs : s ^ 2 = τ ^ 2 - 4 * D := Real.sq_sqrt hdisc
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsτ : |τ| < s := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  refine ⟨(τ - s) / 2, (τ + s) / 2, ?_, ?_, fun l => ?_⟩
  · have := le_abs_self τ; linarith
  · have := neg_abs_le τ; linarith
  · have e : (l - (τ - s) / 2) * (l - (τ + s) / 2) = l ^ 2 - τ * l + (τ ^ 2 - s ^ 2) / 4 := by
      ring
    rw [e, hs]
    simp only [τ, D]
    ring

/-- Acemoglu, Proposition 18.4, MS p. 715: **the Jacobian of the reduced system at the steady
state**. The four partial derivatives at `(m*, c*)` are `∂F₁/∂m = −φg`, `∂F₁/∂c = −φη/ζ`,
`∂F₂/∂m = c*(g − (r* + φg)/θ)/m*`, `∂F₂/∂c = c*(η/(ζm*))(1 − φ/θ)`. -/
theorem techTransfer_jacobian {η ζ φ prof κ ρ θ g : ℝ} (hη : 0 < η) (hζ : 0 < ζ)
    (hprof : 0 < prof) (hθ : 0 < θ) (hr : 0 < techTransfer_rstar ρ θ g) :
    let rs := techTransfer_rstar ρ θ g
    let ms := techTransfer_mstar η ζ prof rs
    let cs := techTransfer_cstar κ prof g rs
    HasDerivAt (fun m => techTransfer_F1 η ζ φ κ g m cs) (-(φ * g)) ms ∧
      HasDerivAt (fun c => techTransfer_F1 η ζ φ κ g ms c) (-(φ * η / ζ)) cs ∧
      HasDerivAt (fun m => techTransfer_F2 η ζ φ prof κ ρ θ g m cs)
        (cs * (g - (rs + φ * g) / θ) / ms) ms ∧
      HasDerivAt (fun c => techTransfer_F2 η ζ φ prof κ ρ θ g ms c)
        (cs * (η / (ζ * ms)) * (1 - φ / θ)) cs := by
  intro rs ms cs
  have hrs0 : 0 < rs := hr
  have hms : 0 < ms := by simp only [ms, techTransfer_mstar]; positivity
  have e1 : prof * η / (ζ * ms) = rs := by simp only [ms, techTransfer_mstar]; field_simp
  have e2 : η * (κ - cs) / (ζ * ms) = g := by
    simp only [ms, cs, techTransfer_mstar, techTransfer_cstar]; field_simp; ring
  have hrs' : rs = ρ + θ * g := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold techTransfer_F1
    have h := (((hasDerivAt_id' ms).const_mul g).const_sub (η * (κ - cs) / ζ)).const_mul φ
    convert h using 1; ring
  · unfold techTransfer_F1
    have h := ((((hasDerivAt_id' cs).const_sub κ).const_mul η).div_const ζ |>.sub_const
      (g * ms)).const_mul φ
    convert h using 1; ring
  · unfold techTransfer_F2
    -- `F₂(m, c*) = c*((π̄η/ζ + φη(κ−c*)/ζ)/(θ m) − (φg + ρ)/θ − η(κ−c*)/(ζ m))`
    have hinv := (hasDerivAt_inv hms.ne')
    have h := ((hinv.const_mul ((prof * η / ζ + φ * (η * (κ - cs) / ζ)) / θ -
      η * (κ - cs) / ζ)).sub_const ((φ * g + ρ) / θ)).const_mul cs
    have heq : (fun m => cs * ((prof * η / (ζ * m) + φ * (η * (κ - cs) / (ζ * m) - g) - ρ) / θ -
        η * (κ - cs) / (ζ * m))) = fun m => cs * (((prof * η / ζ + φ * (η * (κ - cs) / ζ)) / θ -
        η * (κ - cs) / ζ) * m⁻¹ - (φ * g + ρ) / θ) := by
      funext m
      rcases eq_or_ne m 0 with hm | hm
      · subst hm; simp; ring
      · field_simp; ring
    rw [heq]
    convert h using 1
    have e1' : prof * η / ζ = rs * ms := by rw [← e1]; field_simp
    have e2' : η * (κ - cs) / ζ = g * ms := by rw [← e2]; field_simp
    rw [e1', e2']
    field_simp
    ring
  · unfold techTransfer_F2
    have hlin : HasDerivAt (fun c => (prof * η / (ζ * ms) + φ * (η * (κ - c) / (ζ * ms) - g) - ρ)
        / θ - η * (κ - c) / (ζ * ms)) ((φ * (η * (-1) / (ζ * ms))) / θ - η * (-1) / (ζ * ms))
        cs := by
      have hk := (((hasDerivAt_id' cs).const_sub κ).const_mul η).div_const (ζ * ms)
      have h := (((hk.sub_const g).const_mul φ).const_add (prof * η / (ζ * ms))).sub_const ρ
        |>.div_const θ |>.sub hk
      convert h using 1
    have h := (hasDerivAt_id' cs).mul hlin
    convert h using 1
    rw [e1, e2, hrs']
    field_simp
    ring

/-- Acemoglu, Proposition 18.4 and Exercise 18.11, MS pp. 715, 746: **local saddle-path
stability**. If `g > 0`, `r* = ρ + θg > 0` and `gπ̄ < r*κ` (so `c* > 0`), the Jacobian of the
reduced system at `(m*, c*)` has determinant `−φ c* (η/(ζm*)) r*/θ < 0`; hence it has one
negative and one positive eigenvalue, matching the one state variable `m` and the one jump
variable `c` (Theorem 7.18): the steady state is locally saddle-path stable. -/
theorem proposition_18_4_local {η ζ φ prof κ ρ θ g : ℝ} (hη : 0 < η) (hζ : 0 < ζ) (hφ : 0 < φ)
    (hprof : 0 < prof) (hθ : 0 < θ) (hr : 0 < techTransfer_rstar ρ θ g)
    (hκ : g * prof < techTransfer_rstar ρ θ g * κ) :
    let rs := techTransfer_rstar ρ θ g
    let ms := techTransfer_mstar η ζ prof rs
    let cs := techTransfer_cstar κ prof g rs
    (-(φ * g)) * (cs * (η / (ζ * ms)) * (1 - φ / θ)) -
        (-(φ * η / ζ)) * (cs * (g - (rs + φ * g) / θ) / ms) =
        -(φ * cs * (η / (ζ * ms)) * rs / θ) ∧
      (-(φ * g)) * (cs * (η / (ζ * ms)) * (1 - φ / θ)) -
        (-(φ * η / ζ)) * (cs * (g - (rs + φ * g) / θ) / ms) < 0 ∧
      ∃ l1 l2 : ℝ, l1 < 0 ∧ 0 < l2 ∧ ∀ l, (-(φ * g) - l) *
        (cs * (η / (ζ * ms)) * (1 - φ / θ) - l) - (-(φ * η / ζ)) *
        (cs * (g - (rs + φ * g) / θ) / ms) = (l - l1) * (l - l2) := by
  intro rs ms cs
  have hms : 0 < ms := by simp only [ms, techTransfer_mstar]; positivity
  have hcs : 0 < cs := by
    simp only [cs, techTransfer_cstar]; rw [sub_pos, div_lt_iff₀ hr]; linarith
  have hdet : (-(φ * g)) * (cs * (η / (ζ * ms)) * (1 - φ / θ)) -
      (-(φ * η / ζ)) * (cs * (g - (rs + φ * g) / θ) / ms) =
      -(φ * cs * (η / (ζ * ms)) * rs / θ) := by
    field_simp; ring
  have hneg : -(φ * cs * (η / (ζ * ms)) * rs / θ) < 0 := by
    have : 0 < φ * cs * (η / (ζ * ms)) * rs / θ := by positivity
    linarith
  exact ⟨hdet, hdet ▸ hneg, techTransfer_saddle_eigen (hdet ▸ hneg)⟩

/-- Acemoglu, Proposition 18.4 (second part), MS p. 715: **global stability, as a hypothesis**
(deferred: the book gives only a sketch, and the global phase-plane argument for the planar
system of `techTransfer_reduced_dynamics` is not formalised). For the world path
`N(t) = N(0)e^{gt}`, every country equilibrium in which free entry binds at every date (positive
research) has `N_j(t)/N(t) → ν*`. Instance: `techTransfer_globalStability_instance`. -/
def techTransfer_GlobalStability (η ζ φ prof κ ρ θ N0 g : ℝ) : Prop :=
  ∀ (Nj0 : ℝ) (Nj C Z r V : ℝ → ℝ),
    TechTransferEquilibrium η ζ φ prof κ ρ θ Nj0 (techTransfer_world N0 g) Nj C Z r V →
    (∀ t, 0 ≤ t → η * (techTransfer_world N0 g t / Nj t) ^ φ * V t = ζ) →
    Tendsto (fun t => Nj t / techTransfer_world N0 g t) atTop
      (𝓝 (techTransfer_nu η ζ φ prof (techTransfer_rstar ρ θ g)))

/-- **A proved instance of `techTransfer_GlobalStability`**: logarithmic utility (`θ = 1`) and
no labour income (`κ = π̄`). The Euler equation gives `C = C(0)e^{R(t)−ρt}`
(`R = ∫_0 r`); free entry gives `Ṅ_jV_j = ζZ_j`, so the discounted wealth `e^{−R}N_jV_j` falls at
rate `C(0)e^{−ρt}`; the TVC then forces `C = ρN_jV_j`, and `m = (N_j/N)^φ` solves the linear
equation `ṁ = φ(ηπ̄/ζ − (ρ+g)m)`, converging to `m* = (ν*)^φ` from any `m(0) > 0`. -/
theorem techTransfer_globalStability_instance {η ζ φ prof ρ N0 g : ℝ} (hη : 0 < η)
    (hζ : 0 < ζ) (hφ : 0 < φ) (hprof : 0 < prof) (hρ : 0 < ρ) (hN0 : 0 < N0) (hg : 0 < g) :
    techTransfer_GlobalStability η ζ φ prof prof ρ 1 N0 g := by
  intro Nj0 Nj C Z r V hE hbind
  have hw : ∀ s, 0 < techTransfer_world N0 g s := techTransfer_world_pos hN0
  set m : ℝ → ℝ := fun s => (Nj s / techTransfer_world N0 g s) ^ φ with hmdef
  have hmpos : ∀ s, 0 ≤ s → 0 < m s := fun s hs => by
    have := hE.nj_pos s hs; have := hw s; simp only [hmdef]; positivity
  have hflip : ∀ s, 0 ≤ s → (techTransfer_world N0 g s / Nj s) ^ φ = 1 / m s := fun s hs =>
    techTransfer_rpow_div_flip (hw s) (hE.nj_pos s hs)
  have hVeq : ∀ s, 0 ≤ s → V s = ζ * m s / η := fun s hs => by
    have h := hbind s hs
    rw [hflip s hs] at h
    have := hmpos s hs
    field_simp at h ⊢
    linarith
  set R : ℝ → ℝ := fun x => ∫ τ in (0 : ℝ)..x, r τ with hRdef
  have hRd : ∀ x, HasDerivAt R (r x) x := fun x => labEquip_cum_hasDerivAt hE.r_cont x
  -- (a) the Euler equation with `θ = 1`
  have hCsol : ∀ t, 0 ≤ t → C t = C 0 * Real.exp (R t - ρ * t) := fun t ht => by
    have h := Acemoglu.NeoclassicalGrowth.household_linear_ode (b := fun s => r s - ρ)
      (hE.r_cont.sub continuous_const) (y := C)
      (fun s hs => (hE.euler s hs).congr_deriv (by ring)) ht
    rw [h, intervalIntegral.integral_sub (hE.r_cont.intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      mul_comm t]
  -- the growth of `m`
  have hmd : ∀ t, 0 ≤ t → HasDerivAt m (φ * m t *
      (η * (techTransfer_world N0 g t / Nj t) ^ φ * Z t / Nj t - g)) t := fun t ht =>
    techTransfer_m_hasDerivAt hE hN0 ht
  -- (b) discounted wealth `D = e^{−R} N_j ζ m/η` (equal to `e^{−R} N_j V_j` on `[0, ∞)`)
  set A : ℝ → ℝ := fun s => Nj s * (ζ * m s / η) with hAdef
  set D : ℝ → ℝ := fun s => Real.exp (-R s) * A s with hDdef
  have hAd : ∀ t, 0 ≤ t → HasDerivAt A (r t * A t - prof * Nj t + ζ * Z t) t := fun t ht => by
    have hn := hE.nj_pos t ht
    have hmt := hmpos t ht
    have h1 := (hE.ndot t ht).mul (((hmd t ht).const_mul ζ).div_const η)
    -- the HJB equation identifies `ṁ`: `ζṁ/η = rV − π̄` from the right
    have hV1 : HasDerivWithinAt V (ζ * (φ * m t * (η * (techTransfer_world N0 g t / Nj t) ^ φ *
        Z t / Nj t - g)) / η) (Ici t) t :=
      (((hmd t ht).const_mul ζ).div_const η).hasDerivWithinAt.congr_of_mem
        (fun y hy => hVeq y (ht.trans hy)) (Set.mem_Ici.mpr le_rfl)
    have hV2 := (equation_13_8 hE.r_cont continuous_const hE.value ht).1
    have heq := (uniqueDiffWithinAt_Ici t).eq_deriv _ hV1 hV2
    rw [hVeq t ht] at heq
    convert h1 using 1
    rw [heq, hflip t ht]
    simp only [A]
    field_simp
    ring
  have hDd : ∀ t, 0 ≤ t → HasDerivAt D (-(C 0 * Real.exp (-(ρ * t)))) t := fun t ht => by
    have h := ((hRd t).neg.exp).mul (hAd t ht)
    convert h using 1
    have hres := hE.resource t ht
    have hC := hCsol t ht
    have hZ : ζ * Z t = prof * Nj t - C t := by linarith
    simp only [Pi.neg_apply]
    rw [hZ, hC, show R t - ρ * t = R t + -(ρ * t) by ring, Real.exp_add]
    have : Real.exp (-R t) * Real.exp (R t) = 1 := by rw [← Real.exp_add]; simp
    linear_combination (C 0 * Real.exp (-(ρ * t))) * this
  have hGd : ∀ t, 0 ≤ t → HasDerivAt (fun s => D s - C 0 * Real.exp (-(ρ * s)) / ρ) 0 t :=
    fun t ht => by
      have h := (hDd t ht).sub
        (((((hasDerivAt_id' t).const_mul ρ).neg).exp.const_mul (C 0)).div_const ρ)
      convert h using 1
      simp only [Pi.neg_apply]
      field_simp
      ring
  have hDsol : ∀ t, 0 ≤ t →
      D t = D 0 - C 0 / ρ + C 0 * Real.exp (-(ρ * t)) / ρ := fun t ht => by
    have hcont : ContinuousOn (fun s => D s - C 0 * Real.exp (-(ρ * s)) / ρ) (Icc 0 t) :=
      fun x hx => (hGd x hx.1).continuousAt.continuousWithinAt
    have h := constant_of_has_deriv_right_zero hcont
      (fun x hx => (hGd x hx.1).hasDerivWithinAt) t (Set.mem_Icc.mpr ⟨ht, le_rfl⟩)
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at h
    linarith
  -- (c) the TVC: `D → D(0) − C(0)/ρ`, so `C(0) = ρD(0)`
  have hlim : Tendsto D atTop (𝓝 (D 0 - C 0 / ρ)) := by
    have h : Tendsto (fun t => D 0 - C 0 / ρ + C 0 * Real.exp (-(ρ * t)) / ρ) atTop
        (𝓝 (D 0 - C 0 / ρ + C 0 * 0 / ρ)) := by
      refine (tendsto_const_nhds.add ((tendsto_const_nhds.mul ?_).div_const ρ))
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hρ)
    rw [mul_zero, zero_div, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using (hDsol t ht).symm
  have htvc : Tendsto D atTop (𝓝 0) := by
    refine hE.tvc.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp only [D, A, hRdef]
    rw [hVeq t ht]
  have hC0 : C 0 = ρ * D 0 := by
    have := tendsto_nhds_unique hlim htvc
    field_simp at this
    linarith
  -- (d) hence `C = ρA` on `[0, ∞)`
  have hCA : ∀ t, 0 ≤ t → C t = ρ * A t := fun t ht => by
    have h1 := hDsol t ht
    rw [hC0] at h1
    have h2 : D t = D 0 * Real.exp (-(ρ * t)) := by rw [h1]; field_simp; ring
    have h3 : A t = Real.exp (R t) * D t := by
      simp only [D]; rw [← mul_assoc, ← Real.exp_add]; simp
    rw [hCsol t ht, hC0, h3, h2]
    have hR0 : R 0 = 0 := by simp [hRdef]
    have hD0 : D 0 = A 0 := by simp [D, hR0]
    rw [show R t - ρ * t = R t + -(ρ * t) by ring, Real.exp_add]
    ring
  -- (e) `m` solves `ṁ = φ(ηπ̄/ζ − (ρ+g)m)`
  set ms := η * prof / (ζ * (ρ + g)) with hmsdef
  have hmlin : ∀ t, 0 ≤ t → HasDerivAt (fun s => m s - ms)
      ((-(φ * (ρ + g))) * (m t - ms)) t := fun t ht => by
    have hn := hE.nj_pos t ht
    have hmt := hmpos t ht
    have h := (hmd t ht).sub_const ms
    convert h using 1
    have hres := hE.resource t ht
    have hCt := hCA t ht
    have hZ : Z t = (prof * Nj t - ρ * (Nj t * (ζ * m t / η))) / ζ := by
      rw [eq_div_iff hζ.ne']; linarith
    rw [hflip t ht, hZ, hmsdef]
    field_simp
    ring
  have hmsol : ∀ t, 0 ≤ t → m t - ms = (m 0 - ms) * Real.exp (-(φ * (ρ + g)) * t) :=
    fun t ht => by
      have h := Acemoglu.NeoclassicalGrowth.household_linear_ode (b := fun _ => -(φ * (ρ + g)))
        continuous_const (y := fun s => m s - ms) hmlin ht
      rw [h, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm t]
  have hmlim : Tendsto m atTop (𝓝 ms) := by
    have h : Tendsto (fun t => ms + (m 0 - ms) * Real.exp (-(φ * (ρ + g)) * t)) atTop
        (𝓝 (ms + (m 0 - ms) * 0)) := by
      refine tendsto_const_nhds.add (tendsto_const_nhds.mul ?_)
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (show 0 < φ * (ρ + g) by positivity))
      refine this.congr fun t => ?_
      simp [neg_mul]
    rw [mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    linarith [hmsol t ht]
  -- (f) `N_j/N = m^{1/φ} → ms^{1/φ} = ν*`
  have hms : 0 < ms := by rw [hmsdef]; positivity
  have hlim2 := hmlim.rpow_const (p := 1 / φ) (Or.inl hms.ne')
  have hnu : techTransfer_nu η ζ φ prof (techTransfer_rstar ρ 1 g) = ms ^ (1 / φ) := by
    unfold techTransfer_nu techTransfer_rstar; rw [one_mul]
  rw [hnu]
  refine hlim2.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have := hE.nj_pos t ht
  have := hw t
  simp only [hmdef]
  rw [one_div, Real.rpow_rpow_inv (by positivity) hφ.ne']

/-- **The instance of `techTransfer_GlobalStability` is not vacuous**: for `θ = 1`, `κ = π̄`
the balanced path of `proposition_18_4` is an equilibrium in which free entry binds at every
date (by `techTransfer_steady_core`). -/
theorem techTransfer_globalStability_instance_nonvacuous {η ζ φ prof ρ N0 g : ℝ} (hη : 0 < η)
    (hζ : 0 < ζ) (hφ : 0 < φ) (hprof : 0 < prof) (hρ : 0 < ρ) (hN0 : 0 < N0) (hg : 0 < g) :
    ∃ (Nj0 : ℝ) (Nj C Z r V : ℝ → ℝ),
      TechTransferEquilibrium η ζ φ prof prof ρ 1 Nj0 (techTransfer_world N0 g) Nj C Z r V ∧
      ∀ t, 0 ≤ t → η * (techTransfer_world N0 g t / Nj t) ^ φ * V t = ζ := by
  have hrs : 0 < techTransfer_rstar ρ 1 g := by unfold techTransfer_rstar; linarith
  obtain ⟨C, Z, r, V, hE, -⟩ := (proposition_18_4 (κ := prof) (ρ := ρ) hη hζ hφ hprof one_pos hN0 hg
    (by linarith) (by unfold techTransfer_rstar; nlinarith)).1
  set νs := techTransfer_nu η ζ φ prof (techTransfer_rstar ρ 1 g)
  have hνs : 0 < νs := techTransfer_nu_pos hη hζ hprof hrs
  have hss : ∀ t, 0 ≤ t → νs * N0 * Real.exp (g * t) = νs * techTransfer_world N0 g t :=
    fun t _ => by unfold techTransfer_world; ring
  refine ⟨_, _, C, Z, r, V, hE, fun t ht => ?_⟩
  have h := (techTransfer_steady_core hE hη hζ one_pos hN0 hg hνs hss t ht).1
  have hw := techTransfer_world_pos hN0 (g := g) t
  rw [show techTransfer_world N0 g t / (νs * N0 * Real.exp (g * t)) = 1 / νs by
    unfold techTransfer_world; field_simp]
  exact h

/-- Acemoglu, Proposition 18.4 (second part), MS p. 715: **global saddle-path stability, given
the deferred hypothesis** `techTransfer_GlobalStability` (proved here for `θ = 1`, `κ = π̄`
by `techTransfer_globalStability_instance`; locally for all parameters by
`proposition_18_4_local`): every equilibrium with positive research has `N_j/N → ν*`. -/
theorem proposition_18_4_stability {η ζ φ prof κ ρ θ N0 g Nj0 : ℝ} {Nj C Z r V : ℝ → ℝ}
    (hH : techTransfer_GlobalStability η ζ φ prof κ ρ θ N0 g)
    (hE : TechTransferEquilibrium η ζ φ prof κ ρ θ Nj0 (techTransfer_world N0 g) Nj C Z r V)
    (hbind : ∀ t, 0 ≤ t → η * (techTransfer_world N0 g t / Nj t) ^ φ * V t = ζ) :
    Tendsto (fun t => Nj t / techTransfer_world N0 g t) atTop
      (𝓝 (techTransfer_nu η ζ φ prof (techTransfer_rstar ρ θ g))) :=
  hH Nj0 Nj C Z r V hE hbind

/-- Acemoglu, Exercise 18.11, MS p. 746: **complete the proof of Proposition 18.4**. The
steady state exists and is unique (`proposition_18_4`); it is locally saddle-path stable
(`proposition_18_4_local`); and in the log-utility, no-labour-income case every equilibrium with
positive research converges to it from any initial condition. -/
theorem exercise_18_11 {η ζ φ prof ρ N0 g Nj0 : ℝ} {Nj C Z r V : ℝ → ℝ} (hη : 0 < η)
    (hζ : 0 < ζ) (hφ : 0 < φ) (hprof : 0 < prof) (hρ : 0 < ρ) (hN0 : 0 < N0) (hg : 0 < g)
    (hE : TechTransferEquilibrium η ζ φ prof prof ρ 1 Nj0 (techTransfer_world N0 g) Nj C Z r V)
    (hbind : ∀ t, 0 ≤ t → η * (techTransfer_world N0 g t / Nj t) ^ φ * V t = ζ) :
    Tendsto (fun t => Nj t / techTransfer_world N0 g t) atTop
      (𝓝 (techTransfer_nu η ζ φ prof (techTransfer_rstar ρ 1 g))) :=
  proposition_18_4_stability (techTransfer_globalStability_instance hη hζ hφ hprof hρ hN0 hg)
    hE hbind

end TechTransferDynamics

end Acemoglu.TechnologyDiffusion

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Endogenous growth of the world economy (§18.3.2)

Acemoglu, *Introduction to Modern Economic Growth*, §18.3.2 (MS pp. 716–718), equations
(18.12)–(18.14), Proposition 18.5, and Exercises 18.14–18.19 (MS p. 747).

World technology is the average of national technologies, (18.12) `N = J⁻¹ΣN_j`; each country is
the economy of `TechTransfer` given the world path. Write `a_j = η_jπ̄_j/ζ_j` (`π̄_j = βL_j` in the
book, `worldGrowth_a`).

* (18.12) on a steady state: `J⁻¹Σν_j = 1` (`equation_18_12`).
* (18.13): the left side `Ψ(g) = J⁻¹Σ(a_j/(ρ_j+θg))^{1/φ}` (`worldGrowth_Psi`, equal to
  `J⁻¹Σν_j*(g)` by `worldGrowth_Psi_eq_nu`) is strictly decreasing (`equation_18_13`). With a
  common `ρ` it equals `S/(ρ+θg)^{1/φ}`, `S = J⁻¹Σa_j^{1/φ}`, so the root is explicit:
  `g* = (S^φ − ρ)/θ` (`equation_18_13_root`, `worldGrowth_gstar`).
* (18.14) iff `g* > 0` (`equation_18_14`); Exercise 18.14: (18.14) is necessary and sufficient
  for a positive world growth rate (`exercise_18_14`), and when it fails the zero-growth
  configuration with slack free entry exists iff `Ψ(0) ≤ 1` (`exercise_18_14_corner`,
  `worldGrowth_free_entry_iff`).
* World steady states for arbitrary `ρ_j` (`worldGrowth_steadyState`): a root of `Ψ = 1` gives a
  steady-state world equilibrium, and every one has `Ψ(g) = 1`, `ν_j = ν_j*(g)`.
* Proposition 18.5 (`proposition_18_5`, `exercise_18_15`): existence and uniqueness, with
  `g = g*`; comparative statics: `g*` strictly increasing in `η_k`, `π̄_k` (i.e. `L_k`), strictly
  decreasing in `ζ_k` (`proposition_18_5_comparative`).
* Exercise 18.16 (country block only): given the world growth rate, each country's reduced
  system is locally a saddle (`exercise_18_16`, from `proposition_18_4_local`); the coupled
  `2J`-dimensional world linearisation is not formalised.
* Exercise 18.17: with `ρ_j` differing, `Ψ(0) > 1` gives a unique `g > 0` with `Ψ(g) = 1`
  (intermediate value theorem; `exercise_18_17`), hence a unique world steady state
  (`exercise_18_17_world`).
* Exercise 18.18: an aggregator `G` homogeneous of degree one: steady states need `G(ν) = 1`
  (`exercise_18_18_steady`), so `g* = (G(a^{1/φ})^φ − ρ)/θ` (`exercise_18_18_1`); with
  `G = max`, `g* = (max_j a_j − ρ)/θ` (`exercise_18_18_2`).
* Exercise 18.19: with growing population no steady state exists (`exercise_18_19_1`); the
  semi-endogenous variant `Ṅ_j = η_jN^φN_j^{−φ̃}Z_j`: value `βL_j(t)/(r−n)`
  (`exercise_18_19_2`), steady-state growth `g = n/(φ̃−φ)` with explicit `ν_j`
  (`exercise_18_19_3`), and a unique level of world technology (`exercise_18_19_3_level`).
-/

namespace Acemoglu.TechnologyDiffusion

open Filter Topology Set MeasureTheory
open Acemoglu.ExpandingVariety

section WorldGrowth

/-- `a_j = η_jπ̄_j/ζ_j` (in the book `η_jβL_j/ζ_j`). -/
noncomputable def worldGrowth_a {J : ℕ} (η ζ prof : Fin J → ℝ) (j : Fin J) : ℝ :=
  η j * prof j / ζ j

/-- Acemoglu, (18.13), MS p. 717: the left-hand side `Ψ(g) = J⁻¹Σ_j(a_j/(ρ_j+θg))^{1/φ}`
(country-specific `ρ_j` for Exercise 18.17; the book has a common `ρ`). -/
noncomputable def worldGrowth_Psi {J : ℕ} (a ρ : Fin J → ℝ) (φ θ g : ℝ) : ℝ :=
  (∑ j, (a j / (ρ j + θ * g)) ^ (1 / φ)) / J

/-- `S = J⁻¹Σ_j a_j^{1/φ}`. -/
noncomputable def worldGrowth_S {J : ℕ} (a : Fin J → ℝ) (φ : ℝ) : ℝ :=
  (∑ j, a j ^ (1 / φ)) / J

/-- The world growth rate solving (18.13) with a common `ρ`: `g* = (S^φ − ρ)/θ`. -/
noncomputable def worldGrowth_gstar {J : ℕ} (a : Fin J → ℝ) (φ ρ θ : ℝ) : ℝ :=
  (worldGrowth_S a φ ^ φ - ρ) / θ

theorem worldGrowth_S_pos {J : ℕ} (hJ : 0 < J) {a : Fin J → ℝ} (ha : ∀ j, 0 < a j) (φ : ℝ) :
    0 < worldGrowth_S a φ := by
  unfold worldGrowth_S
  have : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
  have hs : 0 < ∑ j, a j ^ (1 / φ) :=
    Finset.sum_pos (fun j _ => Real.rpow_pos_of_pos (ha j) _) Finset.univ_nonempty
  have : (0 : ℝ) < J := by exact_mod_cast hJ
  positivity

/-- `ν_j*(g)` of (18.11) is `(a_j/(ρ_j+θg))^{1/φ}`, so `Ψ(g) = J⁻¹Σ_jν_j*(g)` (MS p. 717). -/
theorem worldGrowth_Psi_eq_nu {J : ℕ} (η ζ prof ρ : Fin J → ℝ) (φ θ g : ℝ) :
    worldGrowth_Psi (worldGrowth_a η ζ prof) ρ φ θ g =
      (∑ j, techTransfer_nu (η j) (ζ j) φ (prof j) (techTransfer_rstar (ρ j) θ g)) / J := by
  unfold worldGrowth_Psi worldGrowth_a techTransfer_nu techTransfer_rstar
  simp only [div_div]

/-- Acemoglu, (18.12), MS p. 717: **on a steady state relative technologies average to one**.
If `N = J⁻¹ΣN_j`, `N_j = ν_jN` and `N > 0`, then `J⁻¹Σν_j = 1`. -/
theorem equation_18_12 {J : ℕ} (hJ : 0 < J) {ν Nj : Fin J → ℝ} {N : ℝ} (hN : 0 < N)
    (havg : N = (∑ j, Nj j) / J) (hss : ∀ j, Nj j = ν j * N) : (∑ j, ν j) / J = 1 := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  simp only [hss, ← Finset.sum_mul] at havg
  field_simp at havg ⊢
  nlinarith

/-- Acemoglu, (18.13), MS p. 717: **the left-hand side is strictly decreasing in `g`** (on
`g ≥ 0`, with `a_j, ρ_j > 0`), so (18.13) has at most one solution. -/
theorem equation_18_13 {J : ℕ} (hJ : 0 < J) {a ρ : Fin J → ℝ} {φ θ : ℝ} (ha : ∀ j, 0 < a j)
    (hρ : ∀ j, 0 < ρ j) (hφ : 0 < φ) (hθ : 0 < θ) :
    StrictAntiOn (worldGrowth_Psi a ρ φ θ) (Ici 0) := by
  intro x hx y hy hxy
  have : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hx0 : (0 : ℝ) ≤ x := hx
  have hy0 : (0 : ℝ) ≤ y := hy
  unfold worldGrowth_Psi
  apply div_lt_div_of_pos_right _ hJ'
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => ?_
  have h1 : 0 < ρ j + θ * x := by have := hρ j; positivity
  have h2 : 0 < ρ j + θ * y := by have := hρ j; positivity
  refine Real.rpow_lt_rpow (by have := ha j; positivity) ?_ (by positivity)
  exact div_lt_div_of_pos_left (ha j) h1 (by nlinarith)

/-- With a common discount rate, `Ψ(g) = S/(ρ+θg)^{1/φ}`. -/
theorem worldGrowth_Psi_const {J : ℕ} {a : Fin J → ℝ} {φ ρ θ g : ℝ} (ha : ∀ j, 0 < a j)
    (hr : 0 < ρ + θ * g) :
    worldGrowth_Psi a (fun _ => ρ) φ θ g = worldGrowth_S a φ / (ρ + θ * g) ^ (1 / φ) := by
  unfold worldGrowth_Psi worldGrowth_S
  have e : ∀ j, (a j / (ρ + θ * g)) ^ (1 / φ) = a j ^ (1 / φ) / (ρ + θ * g) ^ (1 / φ) :=
    fun j => Real.div_rpow (ha j).le hr.le _
  simp only [e]
  rw [← Finset.sum_div, div_right_comm]

/-- Acemoglu, (18.13), MS p. 717: **the unique solution**. With a common `ρ` and `ρ + θg > 0`,
`Ψ(g) = 1` iff `g = g* = (S^φ − ρ)/θ`. -/
theorem equation_18_13_root {J : ℕ} (hJ : 0 < J) {a : Fin J → ℝ} {φ ρ θ g : ℝ}
    (ha : ∀ j, 0 < a j) (hφ : 0 < φ) (hθ : 0 < θ) (hr : 0 < ρ + θ * g) :
    worldGrowth_Psi a (fun _ => ρ) φ θ g = 1 ↔ g = worldGrowth_gstar a φ ρ θ := by
  have hS := worldGrowth_S_pos hJ ha φ
  rw [worldGrowth_Psi_const ha hr, div_eq_one_iff_eq (Real.rpow_pos_of_pos hr _).ne']
  unfold worldGrowth_gstar
  constructor
  · intro h
    have h' : ρ + θ * g = worldGrowth_S a φ ^ φ := by
      rw [h, one_div, Real.rpow_inv_rpow hr.le hφ.ne']
    rw [eq_div_iff hθ.ne']; linarith
  · intro h
    have h' : ρ + θ * g = worldGrowth_S a φ ^ φ := by rw [h]; field_simp; ring
    rw [h', one_div, Real.rpow_rpow_inv hS.le hφ.ne']

/-- Acemoglu, (18.14), MS p. 717: **condition (18.14) holds iff `g* > 0`**:
`J⁻¹Σ(a_j/ρ)^{1/φ} > 1 ⇔ S^φ > ρ`. -/
theorem equation_18_14 {J : ℕ} (hJ : 0 < J) {a : Fin J → ℝ} {φ ρ θ : ℝ} (ha : ∀ j, 0 < a j)
    (hφ : 0 < φ) (hρ : 0 < ρ) (hθ : 0 < θ) :
    1 < (∑ j, (a j / ρ) ^ (1 / φ)) / J ↔ 0 < worldGrowth_gstar a φ ρ θ := by
  have hS := worldGrowth_S_pos hJ ha φ
  have h0 := worldGrowth_Psi_const (a := a) (φ := φ) (θ := θ) (g := 0) ha (by simpa using hρ)
  simp only [mul_zero, add_zero] at h0
  have e : (∑ j, (a j / ρ) ^ (1 / φ)) / J = worldGrowth_Psi a (fun _ => ρ) φ θ 0 := by
    unfold worldGrowth_Psi; simp
  rw [e, h0, one_lt_div (Real.rpow_pos_of_pos hρ _)]
  unfold worldGrowth_gstar
  rw [div_pos_iff_of_pos_right hθ, sub_pos]
  have hρ' : ρ = (ρ ^ (1 / φ)) ^ φ := by rw [one_div, Real.rpow_inv_rpow hρ.le hφ.ne']
  conv_rhs => rw [hρ']
  exact (Real.rpow_lt_rpow_iff (Real.rpow_nonneg hρ.le _) hS.le hφ).symm

/-- Acemoglu, Exercise 18.14, MS p. 747: **(18.14) is necessary and sufficient for a positive
world growth rate**: some `g > 0` solves (18.13) iff (18.14) holds. -/
theorem exercise_18_14 {J : ℕ} (hJ : 0 < J) {a : Fin J → ℝ} {φ ρ θ : ℝ} (ha : ∀ j, 0 < a j)
    (hφ : 0 < φ) (hρ : 0 < ρ) (hθ : 0 < θ) :
    (∃ g, 0 < g ∧ worldGrowth_Psi a (fun _ => ρ) φ θ g = 1) ↔
      1 < (∑ j, (a j / ρ) ^ (1 / φ)) / J := by
  rw [equation_18_14 hJ ha hφ hρ hθ]
  constructor
  · rintro ⟨g, hg, h⟩
    rw [equation_18_13_root hJ ha hφ hθ (by positivity)] at h
    rwa [← h]
  · intro h
    refine ⟨_, h, (equation_18_13_root hJ ha hφ hθ (by positivity)).mpr rfl⟩

/-- Free entry at zero growth (`r = ρ`): for `ν > 0`, `η(1/ν)^φπ̄/ρ ≤ ζ` iff
`ν ≥ (ηπ̄/(ζρ))^{1/φ}`. -/
theorem worldGrowth_free_entry_iff {η ζ φ prof ρ ν : ℝ} (hη : 0 < η) (hζ : 0 < ζ) (hφ : 0 < φ)
    (hprof : 0 < prof) (hρ : 0 < ρ) (hν : 0 < ν) :
    η * (1 / ν) ^ φ * (prof / ρ) ≤ ζ ↔ (η * prof / (ζ * ρ)) ^ (1 / φ) ≤ ν := by
  have hνφ : 0 < ν ^ φ := Real.rpow_pos_of_pos hν φ
  rw [one_div ν, Real.inv_rpow hν.le]
  have e : η * (ν ^ φ)⁻¹ * (prof / ρ) ≤ ζ ↔ η * prof / (ζ * ρ) ≤ ν ^ φ := by
    rw [div_le_iff₀ (by positivity)]
    constructor <;> intro h
    · field_simp at h; nlinarith
    · field_simp; nlinarith
  rw [e]
  conv_rhs => rw [show ν = (ν ^ φ) ^ (1 / φ) by rw [one_div, Real.rpow_rpow_inv hν.le hφ.ne']]
  exact (Real.rpow_le_rpow_iff (by positivity) hνφ.le (by positivity)).symm

/-- Acemoglu, Exercise 18.14 (second part), MS p. 747: **the world equilibrium when (18.14)
fails**. With `g = 0` (`r = ρ`) free entry requires `ν_j ≥ (a_j/ρ)^{1/φ}` for every `j`
(`worldGrowth_free_entry_iff`); relative technologies with this property averaging to one exist
iff `J⁻¹Σ(a_j/ρ)^{1/φ} ≤ 1`, i.e. iff (18.14) fails. -/
theorem exercise_18_14_corner {J : ℕ} (hJ : 0 < J) {a : Fin J → ℝ} {φ ρ : ℝ} :
    (∑ j, (a j / ρ) ^ (1 / φ)) / J ≤ 1 ↔
      ∃ ν : Fin J → ℝ, (∀ j, (a j / ρ) ^ (1 / φ) ≤ ν j) ∧ (∑ j, ν j) / J = 1 := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  constructor
  · intro h
    set d := 1 - (∑ j, (a j / ρ) ^ (1 / φ)) / J
    refine ⟨fun j => (a j / ρ) ^ (1 / φ) + d, fun j => by simp only; linarith, ?_⟩
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hJ'.ne']
    simp only [d]; ring
  · rintro ⟨ν, hν, h⟩
    exact (div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => hν j) hJ'.le).trans h.le

/-- Acemoglu, §18.3.2, MS pp. 716–717: **world steady states** (country-specific `ρ_j`, as in
Exercise 18.17). Let `g > 0`. (1) If `Ψ(g) = 1`, `ρ_j > (1−θ)g` and `gπ̄_j < (ρ_j+θg)κ_j` for all
`j`, then the paths `N_j = ν_j*(g)N(0)e^{gt}` are country equilibria for the world path
`N(0)e^{gt}`, which is their average (18.12). (2) Conversely, in every steady-state world
equilibrium (`N_j = ν_jN`, `ν_j > 0`, (18.12)) `ν_j = ν_j*(g)` and `Ψ(g) = 1`. -/
theorem worldGrowth_steadyState {J : ℕ} (hJ : 0 < J) {η ζ prof κ ρ : Fin J → ℝ} {φ θ N0 g : ℝ}
    (hη : ∀ j, 0 < η j) (hζ : ∀ j, 0 < ζ j) (hφ : 0 < φ) (hprof : ∀ j, 0 < prof j)
    (hθ : 0 < θ) (hN0 : 0 < N0) (hg : 0 < g) :
    (worldGrowth_Psi (worldGrowth_a η ζ prof) ρ φ θ g = 1 → (∀ j, (1 - θ) * g < ρ j) →
      (∀ j, g * prof j < techTransfer_rstar (ρ j) θ g * κ j) →
      ∃ C Z r V : Fin J → ℝ → ℝ, (∀ j, TechTransferEquilibrium (η j) (ζ j) φ (prof j) (κ j)
          (ρ j) θ (techTransfer_nu (η j) (ζ j) φ (prof j) (techTransfer_rstar (ρ j) θ g) * N0)
          (techTransfer_world N0 g)
          (fun t => techTransfer_nu (η j) (ζ j) φ (prof j) (techTransfer_rstar (ρ j) θ g) * N0 *
            Real.exp (g * t)) (C j) (Z j) (r j) (V j)) ∧
        ∀ t, techTransfer_world N0 g t = (∑ j, techTransfer_nu (η j) (ζ j) φ (prof j)
          (techTransfer_rstar (ρ j) θ g) * N0 * Real.exp (g * t)) / J) ∧
      ∀ (ν Nj0 : Fin J → ℝ) (Nj C Z r V : Fin J → ℝ → ℝ), (∀ j, 0 < ν j) →
        (∀ j, TechTransferEquilibrium (η j) (ζ j) φ (prof j) (κ j) (ρ j) θ (Nj0 j)
          (techTransfer_world N0 g) (Nj j) (C j) (Z j) (r j) (V j)) →
        (∀ j t, 0 ≤ t → Nj j t = ν j * techTransfer_world N0 g t) →
        (∀ t, 0 ≤ t → techTransfer_world N0 g t = (∑ j, Nj j t) / J) →
        (∀ j, ν j = techTransfer_nu (η j) (ζ j) φ (prof j) (techTransfer_rstar (ρ j) θ g)) ∧
          worldGrowth_Psi (worldGrowth_a η ζ prof) ρ φ θ g = 1 := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  refine ⟨fun hΨ htvc hκ => ?_, fun ν Nj0 Nj C Z r V hν hE hss havg => ?_⟩
  · have h := fun j => (proposition_18_4 (hη j) (hζ j) hφ (hprof j) hθ hN0 hg (htvc j)
      (hκ j)).1
    choose C Z r V hEq _ using h
    refine ⟨C, Z, r, V, hEq, fun t => ?_⟩
    rw [worldGrowth_Psi_eq_nu] at hΨ
    simp only [← Finset.sum_mul] at ⊢
    unfold techTransfer_world
    rw [show (∑ j, techTransfer_nu (η j) (ζ j) φ (prof j) (techTransfer_rstar (ρ j) θ g)) *
      N0 * Real.exp (g * t) / J = ((∑ j, techTransfer_nu (η j) (ζ j) φ (prof j)
      (techTransfer_rstar (ρ j) θ g)) / J) * (N0 * Real.exp (g * t)) by ring, hΨ, one_mul]
  · have hνs : ∀ j, ν j = techTransfer_nu (η j) (ζ j) φ (prof j)
        (techTransfer_rstar (ρ j) θ g) := fun j =>
      (proposition_18_4_unique (hη j) (hζ j) hφ (hprof j) hθ hN0 hg (hν j) (hE j)
        (hss j)).1
    refine ⟨hνs, ?_⟩
    have h12 := equation_18_12 hJ (ν := ν) (Nj := fun j => Nj j 0)
      (techTransfer_world_pos hN0 (g := g) 0) (havg 0 le_rfl) (fun j => hss j 0 le_rfl)
    rw [worldGrowth_Psi_eq_nu, ← h12]
    congr 1
    exact Finset.sum_congr rfl fun j _ => (hνs j).symm

/-- Acemoglu, Proposition 18.5, MS p. 717: **the world growth rate**. Suppose (18.14) holds and
`ρ > (1−θ)g*` (and `g*π̄_j < r*κ_j`, automatic in the book by `techTransfer_book_kappa`). Then
there is a steady-state world equilibrium in which every country grows at `g*`, and every
steady-state world equilibrium with a positive common growth rate `g` has `g = g*` and
`ν_j = ν_j*(g*)`. -/
theorem proposition_18_5 {J : ℕ} (hJ : 0 < J) {η ζ prof κ : Fin J → ℝ} {φ ρ θ N0 : ℝ}
    (hη : ∀ j, 0 < η j) (hζ : ∀ j, 0 < ζ j) (hφ : 0 < φ) (hprof : ∀ j, 0 < prof j)
    (hρ : 0 < ρ) (hθ : 0 < θ) (hN0 : 0 < N0)
    (h14 : 1 < (∑ j, (worldGrowth_a η ζ prof j / ρ) ^ (1 / φ)) / J)
    (htvc : (1 - θ) * worldGrowth_gstar (worldGrowth_a η ζ prof) φ ρ θ < ρ)
    (hκ : ∀ j, worldGrowth_gstar (worldGrowth_a η ζ prof) φ ρ θ * prof j <
      techTransfer_rstar ρ θ (worldGrowth_gstar (worldGrowth_a η ζ prof) φ ρ θ) * κ j) :
    let gs := worldGrowth_gstar (worldGrowth_a η ζ prof) φ ρ θ
    0 < gs ∧
    (∃ C Z r V : Fin J → ℝ → ℝ, (∀ j, TechTransferEquilibrium (η j) (ζ j) φ (prof j) (κ j)
          ρ θ (techTransfer_nu (η j) (ζ j) φ (prof j) (techTransfer_rstar ρ θ gs) * N0)
          (techTransfer_world N0 gs)
          (fun t => techTransfer_nu (η j) (ζ j) φ (prof j) (techTransfer_rstar ρ θ gs) * N0 *
            Real.exp (gs * t)) (C j) (Z j) (r j) (V j)) ∧
        ∀ t, techTransfer_world N0 gs t = (∑ j, techTransfer_nu (η j) (ζ j) φ (prof j)
          (techTransfer_rstar ρ θ gs) * N0 * Real.exp (gs * t)) / J) ∧
      ∀ (g : ℝ) (ν Nj0 : Fin J → ℝ) (Nj C Z r V : Fin J → ℝ → ℝ), 0 < g → (∀ j, 0 < ν j) →
        (∀ j, TechTransferEquilibrium (η j) (ζ j) φ (prof j) (κ j) ρ θ (Nj0 j)
          (techTransfer_world N0 g) (Nj j) (C j) (Z j) (r j) (V j)) →
        (∀ j t, 0 ≤ t → Nj j t = ν j * techTransfer_world N0 g t) →
        (∀ t, 0 ≤ t → techTransfer_world N0 g t = (∑ j, Nj j t) / J) →
        g = gs ∧ ∀ j, ν j = techTransfer_nu (η j) (ζ j) φ (prof j) (techTransfer_rstar ρ θ gs) := by
  intro gs
  have ha : ∀ j, 0 < worldGrowth_a η ζ prof j := fun j => by
    unfold worldGrowth_a; have := hη j; have := hζ j; have := hprof j; positivity
  have hgs : 0 < gs := (equation_18_14 hJ ha hφ hρ hθ).mp h14
  refine ⟨hgs, ?_, fun g ν Nj0 Nj C Z r V hg hν hE hss havg => ?_⟩
  · exact (worldGrowth_steadyState (ρ := fun _ => ρ) (κ := κ) hJ hη hζ hφ hprof hθ hN0 hgs).1
      ((equation_18_13_root hJ ha hφ hθ (by positivity)).mpr rfl) (fun _ => htvc) hκ
  · obtain ⟨hνs, hΨ⟩ := (worldGrowth_steadyState (ρ := fun _ => ρ) hJ hη hζ hφ hprof hθ hN0
      hg).2 ν Nj0 Nj C Z r V hν hE hss havg
    have hgeq : g = gs := (equation_18_13_root hJ ha hφ hθ (by positivity)).mp hΨ
    subst hgeq
    exact ⟨rfl, hνs⟩

/-- Acemoglu, Exercise 18.15, MS p. 747: **prove Proposition 18.5** (`proposition_18_5`). -/
theorem exercise_18_15 {J : ℕ} (hJ : 0 < J) {η ζ prof : Fin J → ℝ} {φ ρ θ : ℝ}
    (hη : ∀ j, 0 < η j) (hζ : ∀ j, 0 < ζ j) (hφ : 0 < φ) (hprof : ∀ j, 0 < prof j)
    (hρ : 0 < ρ) (hθ : 0 < θ) :
    ∀ g, 0 < g → (worldGrowth_Psi (worldGrowth_a η ζ prof) (fun _ => ρ) φ θ g = 1 ↔
      g = worldGrowth_gstar (worldGrowth_a η ζ prof) φ ρ θ) := by
  intro g hg
  have ha : ∀ j, 0 < worldGrowth_a η ζ prof j := fun j => by
    unfold worldGrowth_a; have := hη j; have := hζ j; have := hprof j; positivity
  exact equation_18_13_root hJ ha hφ hθ (by positivity)

/-- `g*` is strictly increasing in each `a_k`. -/
theorem worldGrowth_gstar_strictMono {J : ℕ} (hJ : 0 < J) {a : Fin J → ℝ} {φ ρ θ : ℝ}
    (ha : ∀ j, 0 < a j) (hφ : 0 < φ) (hθ : 0 < θ) (k : Fin J) :
    StrictMonoOn (fun x => worldGrowth_gstar (Function.update a k x) φ ρ θ) (Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : (0 : ℝ) < x := hx
  have hupd : ∀ z : ℝ, 0 < z → ∀ j, 0 < Function.update a k z j := fun z hz j => by
    by_cases hj : j = k
    · subst hj; simpa using hz
    · rw [Function.update_of_ne hj]; exact ha j
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hS : worldGrowth_S (Function.update a k x) φ < worldGrowth_S (Function.update a k y) φ := by
    unfold worldGrowth_S
    apply div_lt_div_of_pos_right _ hJ'
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨k, Finset.mem_univ _, ?_⟩
    · by_cases hj : j = k
      · subst hj; simp only [Function.update_self]
        exact Real.rpow_le_rpow hx0.le hxy.le (by positivity)
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    · simp only [Function.update_self]
      exact Real.rpow_lt_rpow hx0.le hxy (by positivity)
  unfold worldGrowth_gstar
  apply div_lt_div_of_pos_right _ hθ
  have := Real.rpow_lt_rpow (worldGrowth_S_pos hJ (hupd x hx0) φ).le hS hφ
  linarith

/-- Acemoglu, Proposition 18.5 (comparative statics), MS p. 717: **a higher `η_k` or `L_k`, or a
lower `ζ_k`, raises the world growth rate**: `g*` is strictly increasing in `η_k` and in
`π̄_k = βL_k`, strictly decreasing in `ζ_k` (each on positive values, the others fixed). -/
theorem proposition_18_5_comparative {J : ℕ} (hJ : 0 < J) {η ζ prof : Fin J → ℝ} {φ ρ θ : ℝ}
    (hη : ∀ j, 0 < η j) (hζ : ∀ j, 0 < ζ j) (hφ : 0 < φ) (hprof : ∀ j, 0 < prof j)
    (hθ : 0 < θ) (k : Fin J) :
    StrictMonoOn (fun e => worldGrowth_gstar (worldGrowth_a (Function.update η k e) ζ prof)
        φ ρ θ) (Ioi 0) ∧
      StrictMonoOn (fun l => worldGrowth_gstar (worldGrowth_a η ζ (Function.update prof k l))
        φ ρ θ) (Ioi 0) ∧
      StrictAntiOn (fun z => worldGrowth_gstar (worldGrowth_a η (Function.update ζ k z) prof)
        φ ρ θ) (Ioi 0) := by
  have ha : ∀ j, 0 < worldGrowth_a η ζ prof j := fun j => by
    unfold worldGrowth_a; have := hη j; have := hζ j; have := hprof j; positivity
  have hM := worldGrowth_gstar_strictMono (ρ := ρ) hJ ha hφ hθ k
  have upd : ∀ (f : Fin J → ℝ) (v : ℝ) (j : Fin J), j ≠ k → Function.update f k v j = f j :=
    fun f v j hj => Function.update_of_ne hj v f
  have e1 : ∀ e, worldGrowth_a (Function.update η k e) ζ prof =
      Function.update (worldGrowth_a η ζ prof) k (e * prof k / ζ k) := fun e => by
    funext j; by_cases hj : j = k
    · subst hj; simp [worldGrowth_a]
    · simp only [worldGrowth_a]; rw [upd _ _ _ hj, upd _ _ _ hj]; rfl
  have e2 : ∀ l, worldGrowth_a η ζ (Function.update prof k l) =
      Function.update (worldGrowth_a η ζ prof) k (η k * l / ζ k) := fun l => by
    funext j; by_cases hj : j = k
    · subst hj; simp [worldGrowth_a]
    · simp only [worldGrowth_a]; rw [upd _ _ _ hj, upd _ _ _ hj]; rfl
  have e3 : ∀ z, worldGrowth_a η (Function.update ζ k z) prof =
      Function.update (worldGrowth_a η ζ prof) k (η k * prof k / z) := fun z => by
    funext j; by_cases hj : j = k
    · subst hj; simp [worldGrowth_a]
    · simp only [worldGrowth_a]; rw [upd _ _ _ hj, upd _ _ _ hj]; rfl
  have hηk := hη k
  have hζk := hζ k
  have hpk := hprof k
  refine ⟨fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_⟩
  · have hx0 : (0 : ℝ) < x := hx
    simp only [e1]
    exact hM (show (0 : ℝ) < x * prof k / ζ k by positivity)
      (show (0 : ℝ) < y * prof k / ζ k by have : (0 : ℝ) < y := hy; positivity)
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hxy hpk) hζk)
  · have hx0 : (0 : ℝ) < x := hx
    simp only [e2]
    exact hM (show (0 : ℝ) < η k * x / ζ k by positivity)
      (show (0 : ℝ) < η k * y / ζ k by have : (0 : ℝ) < y := hy; positivity)
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hxy hηk) hζk)
  · have hx0 : (0 : ℝ) < x := hx
    have hy0 : (0 : ℝ) < y := hy
    simp only [e3]
    exact hM (show (0 : ℝ) < η k * prof k / y by positivity)
      (show (0 : ℝ) < η k * prof k / x by positivity)
      (div_lt_div_of_pos_left (by positivity) hx0 hxy)

/-- Acemoglu, Exercise 18.16, MS p. 747 (country block): **local dynamics of the world steady
state, taking the world growth rate as given**. At `g = g*` each country's reduced system
(`techTransfer_reduced_dynamics`) has a Jacobian with negative determinant at its steady state,
so one stable and one unstable eigenvalue (from `proposition_18_4_local`). The coupled world
system (where `g` is the endogenous growth rate of the average) is not formalised. -/
theorem exercise_18_16 {J : ℕ} {η ζ prof κ : Fin J → ℝ} {φ ρ θ : ℝ} (hη : ∀ j, 0 < η j)
    (hζ : ∀ j, 0 < ζ j) (hφ : 0 < φ) (hprof : ∀ j, 0 < prof j) (hθ : 0 < θ)
    (hr : 0 < techTransfer_rstar ρ θ (worldGrowth_gstar (worldGrowth_a η ζ prof) φ ρ θ))
    (hκ : ∀ j, worldGrowth_gstar (worldGrowth_a η ζ prof) φ ρ θ * prof j <
      techTransfer_rstar ρ θ (worldGrowth_gstar (worldGrowth_a η ζ prof) φ ρ θ) * κ j)
    (j : Fin J) :
    let gs := worldGrowth_gstar (worldGrowth_a η ζ prof) φ ρ θ
    let rs := techTransfer_rstar ρ θ gs
    let ms := techTransfer_mstar (η j) (ζ j) (prof j) rs
    let cs := techTransfer_cstar (κ j) (prof j) gs rs
    ∃ l1 l2 : ℝ, l1 < 0 ∧ 0 < l2 ∧ ∀ l, (-(φ * gs) - l) *
        (cs * (η j / (ζ j * ms)) * (1 - φ / θ) - l) - (-(φ * η j / ζ j)) *
        (cs * (gs - (rs + φ * gs) / θ) / ms) = (l - l1) * (l - l2) :=
  (proposition_18_4_local (hη j) (hζ j) hφ (hprof j) hθ hr (hκ j)).2.2

/-- Acemoglu, Exercise 18.17, MS p. 747: **different discount rates**. If `ρ_j > 0` and
`Ψ(0) = J⁻¹Σ(a_j/ρ_j)^{1/φ} > 1`, there is exactly one `g > 0` with `Ψ(g) = 1` (the left side
of (18.13) is continuous, strictly decreasing and eventually below one). -/
theorem exercise_18_17 {J : ℕ} (hJ : 0 < J) {a ρ : Fin J → ℝ} {φ θ : ℝ} (ha : ∀ j, 0 < a j)
    (hρ : ∀ j, 0 < ρ j) (hφ : 0 < φ) (hθ : 0 < θ) (h0 : 1 < worldGrowth_Psi a ρ φ θ 0) :
    ∃! g, 0 < g ∧ worldGrowth_Psi a ρ φ θ g = 1 := by
  have : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  set S := worldGrowth_S a φ
  have hS := worldGrowth_S_pos hJ ha φ
  set G := S ^ φ / θ + 1 with hGdef
  have hG : 0 < G := by positivity
  -- `Ψ(G) < 1`
  have hθG : S < (θ * G) ^ (1 / φ) := by
    have h1 : S ^ φ < θ * G := by rw [hGdef]; field_simp; linarith
    have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg hS.le φ) h1 (show 0 < 1 / φ by positivity)
    rw [one_div, Real.rpow_rpow_inv hS.le hφ.ne'] at h2
    rw [one_div]; exact h2
  have hPG : worldGrowth_Psi a ρ φ θ G < 1 := by
    have hlt : worldGrowth_Psi a ρ φ θ G < S / (θ * G) ^ (1 / φ) := by
      unfold worldGrowth_Psi
      rw [show S / (θ * G) ^ (1 / φ) = (∑ j, (a j / (θ * G)) ^ (1 / φ)) / J by
        simp only [S, worldGrowth_S]
        have e : ∀ j, (a j / (θ * G)) ^ (1 / φ) = a j ^ (1 / φ) / (θ * G) ^ (1 / φ) :=
          fun j => Real.div_rpow (ha j).le (by positivity) _
        simp only [e]
        rw [← Finset.sum_div, div_right_comm]]
      apply div_lt_div_of_pos_right _ hJ'
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => ?_
      refine Real.rpow_lt_rpow (by have := ha j; have := hρ j; positivity) ?_ (by positivity)
      exact div_lt_div_of_pos_left (ha j) (by positivity) (by linarith [hρ j])
    have : S / (θ * G) ^ (1 / φ) < 1 := by
      rw [div_lt_one (by positivity)]; exact hθG
    linarith
  have hanti := equation_18_13 hJ ha hρ hφ hθ
  -- continuity on `[0, G]`
  have hcont : ContinuousOn (worldGrowth_Psi a ρ φ θ) (Icc 0 G) := by
    unfold worldGrowth_Psi
    refine ContinuousOn.div_const (continuousOn_finsetSum _ fun j _ => ?_) _
    refine ContinuousOn.rpow_const ?_ fun _ _ => Or.inr (by positivity)
    refine continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul
      continuousOn_id)) fun x hx => ?_
    have := hρ j; have : (0 : ℝ) ≤ x := hx.1; positivity
  obtain ⟨g, hgI, hgv⟩ := intermediate_value_Icc' hG.le hcont
    (show (1 : ℝ) ∈ Icc (worldGrowth_Psi a ρ φ θ G) (worldGrowth_Psi a ρ φ θ 0) from
      ⟨hPG.le, h0.le⟩)
  have hg : 0 < g := by
    rcases eq_or_lt_of_le hgI.1 with h | h
    · rw [← h] at hgv; linarith
    · exact h
  refine ⟨g, ⟨hg, hgv⟩, fun g' ⟨hg', hg'v⟩ => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := hanti (Set.mem_Ici.mpr hg'.le) (Set.mem_Ici.mpr hg.le) h; linarith
  · have := hanti (Set.mem_Ici.mpr hg.le) (Set.mem_Ici.mpr hg'.le) h; linarith

/-- Acemoglu, Exercise 18.17, MS p. 747: **a unique steady-state world equilibrium with
different discount rates**. Under the hypotheses of `exercise_18_17` let `g*` be the root; if
`ρ_j > (1−θ)g*` and `g*π̄_j < (ρ_j+θg*)κ_j`, a steady-state world equilibrium growing at `g*`
exists, and every steady-state world equilibrium with positive growth grows at `g*`. -/
theorem exercise_18_17_world {J : ℕ} (hJ : 0 < J) {η ζ prof κ ρ : Fin J → ℝ} {φ θ N0 gs : ℝ}
    (hη : ∀ j, 0 < η j) (hζ : ∀ j, 0 < ζ j) (hφ : 0 < φ) (hprof : ∀ j, 0 < prof j)
    (hρ : ∀ j, 0 < ρ j) (hθ : 0 < θ) (hN0 : 0 < N0) (hgs : 0 < gs)
    (hroot : worldGrowth_Psi (worldGrowth_a η ζ prof) ρ φ θ gs = 1)
    (htvc : ∀ j, (1 - θ) * gs < ρ j)
    (hκ : ∀ j, gs * prof j < techTransfer_rstar (ρ j) θ gs * κ j) :
    (∃ C Z r V : Fin J → ℝ → ℝ, (∀ j, TechTransferEquilibrium (η j) (ζ j) φ (prof j) (κ j)
          (ρ j) θ (techTransfer_nu (η j) (ζ j) φ (prof j) (techTransfer_rstar (ρ j) θ gs) * N0)
          (techTransfer_world N0 gs)
          (fun t => techTransfer_nu (η j) (ζ j) φ (prof j) (techTransfer_rstar (ρ j) θ gs) * N0 *
            Real.exp (gs * t)) (C j) (Z j) (r j) (V j)) ∧
        ∀ t, techTransfer_world N0 gs t = (∑ j, techTransfer_nu (η j) (ζ j) φ (prof j)
          (techTransfer_rstar (ρ j) θ gs) * N0 * Real.exp (gs * t)) / J) ∧
      ∀ (g : ℝ) (ν Nj0 : Fin J → ℝ) (Nj C Z r V : Fin J → ℝ → ℝ), 0 < g → (∀ j, 0 < ν j) →
        (∀ j, TechTransferEquilibrium (η j) (ζ j) φ (prof j) (κ j) (ρ j) θ (Nj0 j)
          (techTransfer_world N0 g) (Nj j) (C j) (Z j) (r j) (V j)) →
        (∀ j t, 0 ≤ t → Nj j t = ν j * techTransfer_world N0 g t) →
        (∀ t, 0 ≤ t → techTransfer_world N0 g t = (∑ j, Nj j t) / J) → g = gs := by
  have ha : ∀ j, 0 < worldGrowth_a η ζ prof j := fun j => by
    unfold worldGrowth_a; have := hη j; have := hζ j; have := hprof j; positivity
  refine ⟨(worldGrowth_steadyState hJ hη hζ hφ hprof hθ hN0 hgs).1 hroot htvc hκ,
    fun g ν Nj0 Nj C Z r V hg hν hE hss havg => ?_⟩
  have hΨ := ((worldGrowth_steadyState hJ hη hζ hφ hprof hθ hN0 hg).2 ν Nj0 Nj C Z r V hν hE
    hss havg).2
  by_contra hne
  have hanti := equation_18_13 hJ ha hρ hφ hθ
  rcases lt_or_gt_of_ne hne with h | h
  · have := hanti (Set.mem_Ici.mpr hg.le) (Set.mem_Ici.mpr hgs.le) h; linarith
  · have := hanti (Set.mem_Ici.mpr hgs.le) (Set.mem_Ici.mpr hg.le) h; linarith

/-- An aggregator homogeneous of degree one: `G(cv) = cG(v)` for `c > 0` (Exercise 18.18). -/
def worldGrowth_HD1 {J : ℕ} (G : (Fin J → ℝ) → ℝ) : Prop :=
  ∀ (c : ℝ) (v : Fin J → ℝ), 0 < c → G (c • v) = c * G v

/-- Acemoglu, Exercise 18.18 (1), MS p. 747: with `N = G(N_1, …, N_J)`, `G` homogeneous of
degree one, a steady state `N_j = ν_jN` (`N > 0`) requires `G(ν) = 1`. -/
theorem exercise_18_18_steady {J : ℕ} {G : (Fin J → ℝ) → ℝ} (hG : worldGrowth_HD1 G)
    {N : ℝ} {ν Nv : Fin J → ℝ} (hN : 0 < N) (hagg : N = G Nv) (hss : Nv = N • ν) : G ν = 1 := by
  rw [hss, hG N ν hN] at hagg
  have := mul_left_cancel₀ hN.ne' (hagg.symm.trans (mul_one N).symm)
  exact this

/-- Acemoglu, Exercise 18.18 (1), MS p. 747: **the world growth rate with a homogeneous
aggregator**. Since `ν_j*(g) = (ρ+θg)^{−1/φ}a_j^{1/φ}`, `G(ν*(g)) = 1` iff
`g = (G(a^{1/φ})^φ − ρ)/θ` (for `ρ + θg > 0`, `G(a^{1/φ}) > 0`). -/
theorem exercise_18_18_1 {J : ℕ} {G : (Fin J → ℝ) → ℝ} (hG : worldGrowth_HD1 G)
    {a : Fin J → ℝ} {φ ρ θ g : ℝ} (ha : ∀ j, 0 < a j) (hφ : 0 < φ) (hθ : 0 < θ)
    (hr : 0 < ρ + θ * g) (hGa : 0 < G (fun j => a j ^ (1 / φ))) :
    G (fun j => (a j / (ρ + θ * g)) ^ (1 / φ)) = 1 ↔
      g = (G (fun j => a j ^ (1 / φ)) ^ φ - ρ) / θ := by
  set x := ρ + θ * g
  have hx : 0 < x ^ (1 / φ) := Real.rpow_pos_of_pos hr _
  have hv : (fun j => (a j / x) ^ (1 / φ)) = (1 / x ^ (1 / φ)) • fun j => a j ^ (1 / φ) := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Real.div_rpow (ha j).le hr.le]; ring
  rw [hv, hG _ _ (by positivity), one_div_mul_eq_div, div_eq_one_iff_eq hx.ne']
  constructor
  · intro h
    have h' : x = G (fun j => a j ^ (1 / φ)) ^ φ := by
      rw [h, one_div, Real.rpow_inv_rpow hr.le hφ.ne']
    rw [eq_div_iff hθ.ne']; simp only [x] at h'; linarith
  · intro h
    have h' : x = G (fun j => a j ^ (1 / φ)) ^ φ := by
      simp only [x]; rw [h]; field_simp; ring
    rw [h']
    generalize G (fun j => a j ^ (1 / φ)) = y at hGa ⊢
    rw [one_div, Real.rpow_rpow_inv hGa.le hφ.ne']

/-- Acemoglu, Exercise 18.18 (2), MS p. 747: **`N = max_j N_j`**. The maximum is homogeneous of
degree one, and the world growth rate is explicit: `G(ν*(g)) = 1` iff
`g = (max_j a_j − ρ)/θ`. -/
theorem exercise_18_18_2 {J : ℕ} (hJ : 0 < J) {a : Fin J → ℝ} {φ ρ θ g : ℝ}
    (ha : ∀ j, 0 < a j) (hφ : 0 < φ) (hθ : 0 < θ) (hr : 0 < ρ + θ * g) :
    let hne : (Finset.univ : Finset (Fin J)).Nonempty := ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
    worldGrowth_HD1 (fun v : Fin J → ℝ => Finset.univ.sup' hne v) ∧
      (Finset.univ.sup' hne (fun j => (a j / (ρ + θ * g)) ^ (1 / φ)) = 1 ↔
        g = (Finset.univ.sup' hne a - ρ) / θ) := by
  intro hne
  -- the maximum of a function is attained
  have hmax : ∀ f : Fin J → ℝ, ∀ k, (∀ j, f j ≤ f k) → Finset.univ.sup' hne f = f k :=
    fun f k hk => le_antisymm (Finset.sup'_le _ _ fun j _ => hk j)
      (Finset.le_sup' f (Finset.mem_univ k))
  have hHD : worldGrowth_HD1 (fun v : Fin J → ℝ => Finset.univ.sup' hne v) := by
    intro c v hc
    obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ v hne
    simp only
    rw [hmax v k fun j => hk j (Finset.mem_univ j), hmax (c • v) k fun j => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hk j (Finset.mem_univ j)) hc.le]
    simp
  refine ⟨hHD, ?_⟩
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ a hne
  have hGa : Finset.univ.sup' hne (fun j => a j ^ (1 / φ)) = a k ^ (1 / φ) :=
    hmax _ k fun j => Real.rpow_le_rpow (ha j).le (hk j (Finset.mem_univ j)) (by positivity)
  have hpos : 0 < Finset.univ.sup' hne (fun j => a j ^ (1 / φ)) := by
    rw [hGa]; exact Real.rpow_pos_of_pos (ha k) _
  have h := exercise_18_18_1 hHD ha hφ hθ hr hpos
  beta_reduce at h
  rw [h, hGa, hmax a k fun j => hk j (Finset.mem_univ j), one_div,
    Real.rpow_inv_rpow (ha k).le hφ.ne']

/-- Acemoglu, Exercise 18.19 (1), MS p. 747: **no steady state with population growth**. If
labour grows, `L(t) = L(0)e^{nt}` with `n > 0`, profits `βL(t)` grow; with a constant interest
rate `r` and a constant relative position (`(N/N_j)^φ ≡ q`), binding free entry
`ηqV(t) = ζ` would make the value (13.7) constant, but then (13.8) gives `rV = βL(t)` for all
`t > 0`, impossible. -/
theorem exercise_18_19_1 {β L0 n r η ζ q : ℝ} (hn : 0 < n) (hβL : 0 < β * L0) (hη : 0 < η)
    (hq : 0 < q) {V : ℝ → ℝ}
    (hV : ∀ t, 0 ≤ t → Tendsto (labEquip_pv (fun _ => r) (fun s => β * L0 * Real.exp (n * s)) t)
      atTop (𝓝 (V t))) :
    ¬ ∀ t, 0 ≤ t → η * q * V t = ζ := by
  intro hent
  have hπc : Continuous fun s => β * L0 * Real.exp (n * s) := by fun_prop
  have hVc : ∀ t, 0 ≤ t → V t = ζ / (η * q) := fun t ht => by
    rw [eq_div_iff (by positivity)]; linarith [hent t ht]
  have hkey : ∀ t, 0 < t → r * V t - β * L0 * Real.exp (n * t) = 0 := fun t ht => by
    have h1 := (equation_13_8 continuous_const hπc hV ht.le).2 ht
    have h2 : HasDerivAt V 0 t := (hasDerivAt_const t (ζ / (η * q))).congr_of_eventuallyEq
      (by filter_upwards [lt_mem_nhds ht] with s hs using hVc s hs.le)
    exact h1.unique h2
  have k1 := hkey 1 one_pos
  have k2 := hkey 2 two_pos
  rw [hVc 1 zero_le_one] at k1
  rw [hVc 2 zero_le_two] at k2
  have : Real.exp (n * 1) < Real.exp (n * 2) := Real.exp_lt_exp.mpr (by linarith)
  nlinarith

/-- Acemoglu, Exercise 18.19 (2), MS p. 747: **the value of a variety with growing labour**.
If `r > n`, `V(t) = βL(0)e^{nt}/(r−n)` is the value (13.7) of the profit flow `βL(0)e^{ns}` at
the constant interest rate `r` (Chapter 13's (13.35)); via `equation_13_7_of_hjb`. -/
theorem exercise_18_19_2 {β L0 n r : ℝ} (hβL : 0 < β * L0) (hrn : n < r) :
    ∀ t, 0 ≤ t → Tendsto (labEquip_pv (fun _ => r) (fun s => β * L0 * Real.exp (n * s)) t)
      atTop (𝓝 (β * L0 * Real.exp (n * t) / (r - n))) := by
  have hrn' : 0 < r - n := by linarith
  intro t ht
  refine equation_13_7_of_hjb (V := fun s => β * L0 * Real.exp (n * s) / (r - n))
    continuous_const (by fun_prop) (fun s _ => ?_) (fun s _ => ?_) ht
  · have h := ((((hasDerivAt_id' s).const_mul n).exp).const_mul (β * L0)).div_const (r - n)
    convert h using 1
    field_simp
    ring
  · have h := (AKMM.Growth.istc_exp_tendsto_zero_iff
      (C := β * L0 / (r - n) * Real.exp (r * s)) (b := n - r) (by positivity)).mpr
      (by linarith)
    refine h.congr fun T => ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [show Real.exp (-((T - s) * r)) * (β * L0 * Real.exp (n * T) / (r - n)) =
      β * L0 / (r - n) * (Real.exp (-((T - s) * r)) * Real.exp (n * T)) by ring,
      ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    ring

/-- Acemoglu, Exercise 18.19 (2)–(3), MS p. 747: **the semi-endogenous variant**. With
`Ṅ_j = η N^φ N_j^{−φ̃} Z_j` (`φ̃ > φ`), world technology `N(0)e^{gt}`, `N_j = νN`, labour
`ℓe^{nt}` and the value `βℓe^{nt}/(r−n)` (`exercise_18_19_2`), free entry binds at every date
iff `g = n/(φ̃ − φ)` and `ν^{φ̃} = ηβℓN(0)^{φ−φ̃}/(ζ(r−n))`: the growth rate is pinned down by
population growth alone (no scale effect). -/
theorem exercise_18_19_3 {η ζ β ℓ n r φ φt N0 ν g : ℝ} (hη : 0 < η) (hζ : 0 < ζ)
    (hβℓ : 0 < β * ℓ) (hrn : n < r) (hφφ : φ < φt) (hN0 : 0 < N0) (hν : 0 < ν) :
    (∀ t, η * (N0 * Real.exp (g * t)) ^ φ * (ν * (N0 * Real.exp (g * t))) ^ (-φt) *
        (β * ℓ * Real.exp (n * t) / (r - n)) = ζ) ↔
      g = n / (φt - φ) ∧ ν ^ φt = η * β * ℓ * N0 ^ (φ - φt) / (ζ * (r - n)) := by
  have hrn' : 0 < r - n := by linarith
  have hφ' : 0 < φt - φ := by linarith
  -- the left side is `K e^{((φ−φ̃)g + n)t}` with `K = ηβℓ N0^{φ−φ̃} ν^{−φ̃}/(r−n)`
  have hform : ∀ t, η * (N0 * Real.exp (g * t)) ^ φ * (ν * (N0 * Real.exp (g * t))) ^ (-φt) *
      (β * ℓ * Real.exp (n * t) / (r - n)) =
      η * β * ℓ * N0 ^ (φ - φt) * ν ^ (-φt) / (r - n) *
        Real.exp (((φ - φt) * g + n) * t) := fun t => by
    rw [Real.mul_rpow hν.le (by positivity), Real.mul_rpow hN0.le (by positivity),
      Real.mul_rpow hN0.le (by positivity), ← Real.exp_mul, ← Real.exp_mul,
      Real.rpow_sub hN0, Real.rpow_neg hN0.le]
    rw [show ((φ - φt) * g + n) * t = g * t * φ + g * t * -φt + n * t by ring,
      Real.exp_add, Real.exp_add]
    have : 0 < N0 ^ φt := Real.rpow_pos_of_pos hN0 _
    field_simp
  have hK : 0 < η * β * ℓ * N0 ^ (φ - φt) * ν ^ (-φt) / (r - n) := by
    have := Real.rpow_pos_of_pos hN0 (φ - φt)
    have := Real.rpow_pos_of_pos hν (-φt)
    rw [show η * β * ℓ = η * (β * ℓ) by ring]
    positivity
  have hνφ : 0 < ν ^ φt := Real.rpow_pos_of_pos hν _
  have hνneg : ν ^ (-φt) = 1 / ν ^ φt := by rw [Real.rpow_neg hν.le, one_div]
  simp only [hform]
  constructor
  · intro h
    have h0 := h 0
    simp only [mul_zero, Real.exp_zero, mul_one] at h0
    have h1 := h 1
    rw [h0, mul_one] at h1
    have hexp : (φ - φt) * g + n = 0 := by
      have := Real.exp_eq_one_iff _ |>.mp (by
        have := mul_left_cancel₀ hζ.ne' (h1.trans (mul_one ζ).symm)
        exact this)
      exact this
    refine ⟨by field_simp; linarith, ?_⟩
    rw [hνneg] at h0
    field_simp at h0 ⊢
    linarith
  · rintro ⟨hg, hν'⟩ t
    have hexp : ((φ - φt) * g + n) * t = 0 := by rw [hg]; field_simp; ring
    rw [hexp, Real.exp_zero, mul_one, hνneg, hν']
    field_simp
    exact div_self hβℓ.ne'

/-- Acemoglu, Exercise 18.19 (3), MS p. 747: **the level of world technology**. If
`ν_j^{φ̃} = b_jN(0)^{φ−φ̃}` (`b_j > 0`, from `exercise_18_19_3`), the world-average condition
`J⁻¹Σν_j = 1` holds for exactly one `N(0) > 0`. -/
theorem exercise_18_19_3_level {J : ℕ} (hJ : 0 < J) {b : Fin J → ℝ} {φ φt : ℝ}
    (hb : ∀ j, 0 < b j) (hφφ : φ < φt) (hφt : 0 < φt) :
    ∃! N0 : ℝ, 0 < N0 ∧ (∑ j, (b j * N0 ^ (φ - φt)) ^ (1 / φt)) / J = 1 := by
  have : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  set T := worldGrowth_S b φt
  have hT := worldGrowth_S_pos hJ hb φt
  set e := (φt - φ) / φt with hedef
  have he : 0 < e := by rw [hedef]; exact div_pos (by linarith) hφt
  -- the average is `T N0^{−e}`
  have hform : ∀ N0, 0 < N0 →
      (∑ j, (b j * N0 ^ (φ - φt)) ^ (1 / φt)) / J = T / N0 ^ e := fun N0 hN0 => by
    simp only [T, worldGrowth_S]
    have e' : ∀ j, (b j * N0 ^ (φ - φt)) ^ (1 / φt) = b j ^ (1 / φt) / N0 ^ e := fun j => by
      rw [Real.mul_rpow (hb j).le (Real.rpow_nonneg hN0.le _), ← Real.rpow_mul hN0.le,
        div_eq_mul_inv (b j ^ (1 / φt)), ← Real.rpow_neg hN0.le]
      congr 2
      rw [hedef]; field_simp; ring
    simp only [e']
    rw [← Finset.sum_div, div_right_comm]
  refine ⟨T ^ (1 / e), ⟨Real.rpow_pos_of_pos hT _, ?_⟩, fun N0 ⟨hN0, h⟩ => ?_⟩
  · rw [hform _ (Real.rpow_pos_of_pos hT _), ← Real.rpow_mul hT.le,
      one_div_mul_cancel he.ne', Real.rpow_one, div_self hT.ne']
  · rw [hform N0 hN0, div_eq_one_iff_eq (Real.rpow_pos_of_pos hN0 _).ne'] at h
    rw [h, ← Real.rpow_mul hN0.le, mul_one_div_cancel he.ne', Real.rpow_one]

end WorldGrowth

end Acemoglu.TechnologyDiffusion

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Inappropriate technologies and capital–labour ratios (§§18.4.1–18.4.2)

Acemoglu, *Introduction to Modern Economic Growth*, §18.4.1–18.4.2 (MS pp. 719–721), equation
(18.15) and Exercise 18.20 (MS pp. 747–748).

* §18.4.1, the disease example: productivity is high where a cure for the local disease exists;
  a freely available cure for heart attacks raises productivity only where heart attacks are the
  problem, creating income differences (`inappropriate_disease_example`).
* §18.4.2, Basu–Weil: TFP `A·min{1, (k/k')^γ}` of a technology designed for `k'`
  (`basuWeil_A`, `basuWeil_y`); (18.15) `y = Ak^{1−α+γ}k'^{−γ}` for `k ≤ k'`
  (`equation_18_15`); a country with `λ` times the frontier's capital–labour ratio is
  `λ^{1−α+γ}` times poorer (`basuWeil_income_ratio`); with `α = 2/3` an eightfold capital gap
  means a twofold income gap without the effect and an eightfold one with `γ = 2/3`
  (`section_18_4_2_example`).
* Exercise 18.20, two Solow economies (no population growth) with `s₁ > s₂` and the frontier
  `k' = k₁`: unique steady states `k₁* = (s₁A/δ)^{1/α}`, `k₂* = (s₂/s₁)^{1/(α−γ)}k₁* < k₁*`
  (`exercise_18_20_1`), and the steady-state income ratio
  `y₁*/y₂* = (s₁/s₂)^{(1−α+γ)/(α−γ)}` is strictly increasing in `γ ∈ [0, α)`
  (`exercise_18_20_3`, `exercise_18_20_3_mono`).
-/

namespace Acemoglu.TechnologyDiffusion

open Set

section InappropriateTechnology

/-- Acemoglu, §18.4.1, MS p. 719: productivity of country `j` (countries `j < J'` suffer from
malaria, the others from heart attacks): `Ā` if the local disease has a cure, `A̲` otherwise. -/
def inappropriate_productivity {J : ℕ} (J' : ℕ) (Alow Ahigh : ℝ) (cureMalaria cureHeart : Bool)
    (j : Fin J) : ℝ :=
  if (if j.val < J' then cureMalaria else cureHeart) = true then Ahigh else Alow

/-- Acemoglu, §18.4.1, MS pp. 719–720: **a freely available technology creates income
differences**. Without cures all countries have `A̲`; a cure for heart attacks leaves the malaria
countries at `A̲` and raises the others to `Ā > A̲`. -/
theorem inappropriate_disease_example {J J' : ℕ} {Alow Ahigh : ℝ} (hA : Alow < Ahigh)
    (j k : Fin J) (hj : j.val < J') (hk : J' ≤ k.val) :
    inappropriate_productivity J' Alow Ahigh false false j =
        inappropriate_productivity J' Alow Ahigh false false k ∧
      inappropriate_productivity J' Alow Ahigh false true j = Alow ∧
      inappropriate_productivity J' Alow Ahigh false true k = Ahigh ∧
      inappropriate_productivity J' Alow Ahigh false true j <
        inappropriate_productivity J' Alow Ahigh false true k := by
  have hk' : ¬ k.val < J' := not_lt.mpr hk
  simp [inappropriate_productivity, hj, hk', hA]

/-- Acemoglu, §18.4.2, MS p. 721: TFP of a technology designed for the capital–labour ratio
`k'` used at `k`: `A(k | k') = A·min{1, (k/k')^γ}`. -/
noncomputable def basuWeil_A (A γ k k' : ℝ) : ℝ := A * min 1 ((k / k') ^ γ)

/-- Acemoglu, §18.4.2, MS p. 720: output per worker `y = A(k | k')k^{1−α}`. -/
noncomputable def basuWeil_y (A α γ k k' : ℝ) : ℝ := basuWeil_A A γ k k' * k ^ (1 - α)

/-- Acemoglu, (18.15), MS p. 721: for `0 < k ≤ k'` and `γ ≥ 0`, `y = Ak^{1−α+γ}k'^{−γ}`. -/
theorem equation_18_15 {A α γ k k' : ℝ} (hγ : 0 ≤ γ) (hk : 0 < k) (hkk : k ≤ k') :
    basuWeil_y A α γ k k' = A * k ^ (1 - α + γ) * k' ^ (-γ) := by
  have hk' : 0 < k' := hk.trans_le hkk
  have hle : (k / k') ^ γ ≤ 1 :=
    Real.rpow_le_one (by positivity) ((div_le_one hk').mpr hkk) hγ
  unfold basuWeil_y basuWeil_A
  rw [min_eq_right hle, Real.div_rpow hk.le hk'.le, Real.rpow_add hk, Real.rpow_neg hk'.le]
  ring

/-- At or above the design ratio there is no loss: `y = Ak^{1−α}` for `k ≥ k' > 0`. -/
theorem basuWeil_y_frontier {A α γ k k' : ℝ} (hγ : 0 ≤ γ) (hk' : 0 < k') (hkk : k' ≤ k) :
    basuWeil_y A α γ k k' = A * k ^ (1 - α) := by
  have hle : 1 ≤ (k / k') ^ γ :=
    Real.one_le_rpow ((one_le_div hk').mpr hkk) hγ
  unfold basuWeil_y basuWeil_A
  rw [min_eq_left hle, mul_one]

/-- Acemoglu, §18.4.2, MS p. 721: **income gaps with inappropriate technology**. If the frontier
has `k' = λk` (`λ ≥ 1`) and sets the design ratio, its income is `λ^{1−α+γ}` times that of the
country at `k`. -/
theorem basuWeil_income_ratio {A α γ k lam : ℝ} (hA : 0 < A) (hγ : 0 ≤ γ) (hk : 0 < k)
    (hlam : 1 ≤ lam) :
    basuWeil_y A α γ (lam * k) (lam * k) / basuWeil_y A α γ k (lam * k) = lam ^ (1 - α + γ) := by
  have hl : 0 < lam := lt_of_lt_of_le one_pos hlam
  rw [basuWeil_y_frontier hγ (by positivity) le_rfl,
    equation_18_15 hγ hk (le_mul_of_one_le_left hk.le hlam),
    Real.mul_rpow hl.le hk.le, Real.mul_rpow hl.le hk.le, Real.rpow_neg hl.le,
    Real.rpow_neg hk.le, Real.rpow_add hl, Real.rpow_add hk]
  have := Real.rpow_pos_of_pos hl (1 - α)
  have := Real.rpow_pos_of_pos hk (1 - α)
  have := Real.rpow_pos_of_pos hl γ
  have := Real.rpow_pos_of_pos hk γ
  field_simp

/-- Acemoglu, §18.4.2, MS p. 721: **the numerical example**. With `α = 2/3`, an eightfold
capital–labour ratio gives `8^{1/3} = 2` times the income with appropriate technology (`γ = 0`)
and `8^{1−α+γ} = 8` times with `γ = 2/3`. -/
theorem section_18_4_2_example {A k : ℝ} (hA : 0 < A) (hk : 0 < k) :
    basuWeil_y A (2 / 3) 0 (8 * k) (8 * k) / basuWeil_y A (2 / 3) 0 k (8 * k) = 2 ∧
      basuWeil_y A (2 / 3) (2 / 3) (8 * k) (8 * k) / basuWeil_y A (2 / 3) (2 / 3) k (8 * k) =
        8 := by
  rw [basuWeil_income_ratio hA le_rfl hk (by norm_num),
    basuWeil_income_ratio hA (by norm_num) hk (by norm_num)]
  constructor
  · rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  · norm_num

/-- The steady state of country 1 (the frontier, `k' = k₁`): `k₁* = (s₁A/δ)^{1/α}`. -/
noncomputable def basuWeil_k1 (A α s1 δ : ℝ) : ℝ := (s1 * A / δ) ^ (1 / α)

/-- The steady state of country 2: `k₂* = (s₂/s₁)^{1/(α−γ)}k₁*`. -/
noncomputable def basuWeil_k2 (A α γ s1 s2 δ : ℝ) : ℝ :=
  (s2 / s1) ^ (1 / (α - γ)) * basuWeil_k1 A α s1 δ

/-- Acemoglu, Exercise 18.20 (1), MS p. 748: **the steady-state world equilibrium**. Two
Solow economies `k̇ = s_jy_j − δk_j` (no population growth), `s₁ > s₂ > 0`, `0 ≤ γ < α < 1`,
with the design ratio `k'` the highest capital–labour ratio, i.e. `k₁` in steady state.
Country 1's unique positive steady state is `k₁*`; country 2's (with `k' = k₁*`) is
`k₂* = (s₂/s₁)^{1/(α−γ)}k₁*`, unique, and `k₂* < k₁*`. -/
theorem exercise_18_20_1 {A α γ s1 s2 δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) (hs2 : 0 < s2)
    (hs : s2 < s1) (hγ : 0 ≤ γ) (hγα : γ < α) :
    (∀ k, 0 < k → (s1 * basuWeil_y A α γ k k = δ * k ↔ k = basuWeil_k1 A α s1 δ)) ∧
      (∀ k, 0 < k → (s2 * basuWeil_y A α γ k (basuWeil_k1 A α s1 δ) = δ * k ↔
        k = basuWeil_k2 A α γ s1 s2 δ)) ∧
      basuWeil_k2 A α γ s1 s2 δ < basuWeil_k1 A α s1 δ := by
  have hα : 0 < α := lt_of_le_of_lt hγ hγα
  have hs1 : 0 < s1 := hs2.trans hs
  have hαγ : 0 < α - γ := by linarith
  set k1 := basuWeil_k1 A α s1 δ with hk1def
  have hk1 : 0 < k1 := by rw [hk1def, basuWeil_k1]; positivity
  have hk1α : k1 ^ α = s1 * A / δ := by
    rw [hk1def, basuWeil_k1, one_div, Real.rpow_inv_rpow (by positivity) hα.ne']
  -- `s A k^{1−α} = δk ⇔ k^α = sA/δ` for `k > 0`
  have hsolow : ∀ s k : ℝ, 0 < k → (s * (A * k ^ (1 - α)) = δ * k ↔ k ^ α = s * A / δ) :=
    fun s k hk => by
      have e : k ^ (1 - α) = k / k ^ α := by
        rw [Real.rpow_sub hk, Real.rpow_one]
      have := Real.rpow_pos_of_pos hk α
      rw [e, eq_div_iff hδ.ne']
      constructor <;> intro h
      · field_simp at h; linarith
      · field_simp; linarith
  have hroot : ∀ x y : ℝ, 0 < y → 0 < x → (x ^ α = y ^ α ↔ x = y) := fun x y hy hx => by
    constructor
    · intro h
      rw [← Real.rpow_rpow_inv hx.le hα.ne', h, Real.rpow_rpow_inv hy.le hα.ne']
    · intro h; rw [h]
  have hk2lt : basuWeil_k2 A α γ s1 s2 δ < k1 := by
    rw [basuWeil_k2, ← hk1def]
    have : (s2 / s1) ^ (1 / (α - γ)) < 1 :=
      Real.rpow_lt_one (by positivity) ((div_lt_one hs1).mpr hs) (by positivity)
    nlinarith
  refine ⟨fun k hk => ?_, fun k hk => ?_, hk2lt⟩
  · rw [basuWeil_y_frontier hγ hk le_rfl, hsolow s1 k hk, ← hk1α, hroot k k1 hk1 hk]
  · have hk2 : 0 < basuWeil_k2 A α γ s1 s2 δ := by
      rw [basuWeil_k2]; positivity
    -- the steady state must lie below `k₁*`: above it the economy is a plain Solow economy
    have hbelow : s2 * basuWeil_y A α γ k k1 = δ * k → k < k1 := by
      intro h
      by_contra hge'
      have hge : k1 ≤ k := not_lt.mp hge'
      rw [basuWeil_y_frontier hγ hk1 hge, hsolow s2 k hk] at h
      have h2 : k ^ α < k1 ^ α := by
        rw [h, hk1α]; exact div_lt_div_of_pos_right (by nlinarith) hδ
      have := Real.rpow_le_rpow hk1.le hge hα.le
      linarith
    -- below `k₁*`, (18.15) gives `k^{α−γ} = (s₂/s₁)k₁^{α−γ}`
    have hkey : ∀ x, 0 < x → x ≤ k1 →
        (s2 * basuWeil_y A α γ x k1 = δ * x ↔ x ^ (α - γ) = s2 / s1 * k1 ^ (α - γ)) := by
      intro x hx hxk
      rw [equation_18_15 hγ hx hxk]
      have e1 : x ^ (1 - α + γ) = x / x ^ (α - γ) := by
        rw [show 1 - α + γ = 1 - (α - γ) by ring, Real.rpow_sub hx, Real.rpow_one]
      have e2 : k1 ^ (-γ) = k1 ^ (α - γ) / k1 ^ α := by
        rw [Real.rpow_sub hk1, Real.rpow_neg hk1.le]; field_simp
      rw [e1, e2, hk1α]
      have := Real.rpow_pos_of_pos hx (α - γ)
      have := Real.rpow_pos_of_pos hk1 (α - γ)
      constructor <;> intro h
      · field_simp at h ⊢; nlinarith
      · rw [h]; field_simp
    have hk2pow : basuWeil_k2 A α γ s1 s2 δ ^ (α - γ) = s2 / s1 * k1 ^ (α - γ) := by
      rw [basuWeil_k2, ← hk1def, Real.mul_rpow (by positivity) hk1.le, one_div,
        Real.rpow_inv_rpow (by positivity) hαγ.ne']
    constructor
    · intro h
      have hlt := hbelow h
      rw [hkey k hk hlt.le, ← hk2pow] at h
      rw [← Real.rpow_rpow_inv hk.le hαγ.ne', h, Real.rpow_rpow_inv hk2.le hαγ.ne']
    · intro h
      rw [h, hkey _ hk2 hk2lt.le]
      exact hk2pow

/-- Acemoglu, Exercise 18.20 (3), MS p. 748: **the steady-state income ratio**:
`y₁*/y₂* = (s₁/s₂)^{(1−α+γ)/(α−γ)}`. -/
theorem exercise_18_20_3 {A α γ s1 s2 δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) (hs2 : 0 < s2)
    (hs : s2 < s1) (hγ : 0 ≤ γ) (hγα : γ < α) :
    basuWeil_y A α γ (basuWeil_k1 A α s1 δ) (basuWeil_k1 A α s1 δ) /
        basuWeil_y A α γ (basuWeil_k2 A α γ s1 s2 δ) (basuWeil_k1 A α s1 δ) =
      (s1 / s2) ^ ((1 - α + γ) / (α - γ)) := by
  have hs1 : 0 < s1 := hs2.trans hs
  have hαγ : 0 < α - γ := by linarith
  obtain ⟨h1, h2, -⟩ := exercise_18_20_1 hA hδ hs2 hs hγ hγα
  set k1 := basuWeil_k1 A α s1 δ with hk1def
  set k2 := basuWeil_k2 A α γ s1 s2 δ with hk2def
  have hk1 : 0 < k1 := by rw [hk1def, basuWeil_k1]; have := hγ.trans_lt hγα; positivity
  have hk2 : 0 < k2 := by rw [hk2def, basuWeil_k2]; positivity
  -- in steady state `y_j = δk_j/s_j`
  have hy1 : basuWeil_y A α γ k1 k1 = δ * k1 / s1 := by
    rw [eq_div_iff hs1.ne', mul_comm]; exact (h1 k1 hk1).mpr rfl
  have hy2 : basuWeil_y A α γ k2 k1 = δ * k2 / s2 := by
    rw [eq_div_iff hs2.ne', mul_comm]; exact (h2 k2 hk2).mpr rfl
  rw [hy1, hy2, hk2def, basuWeil_k2, ← hk1def]
  have e : (s1 / s2) ^ ((1 - α + γ) / (α - γ)) = (s1 / s2) ^ (1 / (α - γ)) * (s2 / s1) := by
    rw [show (1 - α + γ) / (α - γ) = 1 / (α - γ) - 1 by field_simp; ring,
      Real.rpow_sub (by positivity), Real.rpow_one]
    field_simp
  rw [e, show s2 / s1 = (s1 / s2)⁻¹ by rw [inv_div], Real.inv_rpow (by positivity)]
  have := Real.rpow_pos_of_pos (show 0 < s1 / s2 by positivity) (1 / (α - γ))
  field_simp

/-- Acemoglu, Exercise 18.20 (3), MS p. 748: **income differences increase with `γ`**: with
`s₁ > s₂`, the exponent `(1−α+γ)/(α−γ) = 1/(α−γ) − 1` and hence `(s₁/s₂)^{(1−α+γ)/(α−γ)}` are
strictly increasing in `γ ∈ [0, α)`. -/
theorem exercise_18_20_3_mono {α s1 s2 : ℝ} (hs2 : 0 < s2) (hs : s2 < s1) :
    StrictMonoOn (fun γ => (s1 / s2) ^ ((1 - α + γ) / (α - γ))) (Ico 0 α) := by
  intro x hx y hy hxy
  have h1 : 1 < s1 / s2 := (one_lt_div hs2).mpr hs
  have hx' : 0 < α - x := by linarith [hx.2]
  have hy' : 0 < α - y := by linarith [hy.2]
  refine Real.rpow_lt_rpow_of_exponent_lt h1 ?_
  rw [div_lt_div_iff₀ hx' hy']
  nlinarith

end InappropriateTechnology

end Acemoglu.TechnologyDiffusion

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Endogenous technology and appropriate technology (Acemoglu, §18.4.3)

The Acemoglu–Zilibotti North–South model of MS pp. 721–727: a continuum of intermediates
`i ∈ [0, 1]` aggregated Cobb–Douglas (18.16), each producible with unskilled labour (productivity
`1 − i`) or skilled labour (productivity `iω`) and the corresponding machines (18.17).

* Sector level: machine demands (from Ch 15's `equation_15_13`) and the misprint in `x_H`
  (`appropriateTech_xH_printed_false`), the monopoly price 1 (Ch 13's `exercise_13_2`), sector
  output (18.18) (`equation_18_18`) and value added per worker.
* **Proposition 18.6** (Exercise 18.21): the threshold structure (`proposition_18_6_threshold`,
  `proposition_18_6_unskilled`, `proposition_18_6_skilled`), prices `P_L(1−i)^{−β}`, `P_H i^{−β}`
  (`proposition_18_6_prices_L`, `_H`) and uniform labour allocations (`proposition_18_6_labour_L`,
  `_H`); the Cobb–Douglas final-good producer equalises expenditures
  (`appropriateTech_cobbDouglas_optimal`).
* The equilibrium in closed form: (18.19)–(18.21) (`equation_18_19`, `equation_18_20`,
  `equation_18_21`), the numeraire `∫₀¹ ln p = 0` (`appropriateTech_numeraire`), expenditure
  equalisation and market clearing, **(18.22) corrected**: `Y = e^{−1}/(1−β)·[(N_L L)^{1/2} +
  (N_H ωH)^{1/2}]²` (`equation_18_22`), refuting the printed constant `exp(−β)`
  (`equation_18_22_printed_false`), and the skill premium (18.23) (`equation_18_23`);
  Exercise 18.22.
* **Proposition 18.7** (Exercise 18.23): equal profits of the two machine types in the North iff
  `N_H/N_L = ωHⁿ/Lⁿ` (18.25), with the Northern relative price, threshold and skill premium
  (`proposition_18_7`).
* **Proposition 18.8** (Exercise 18.24): the steady-state technology uniquely maximises Northern net
  output for given `N_H + N_L` (`proposition_18_8_1`), and `yₙ > y_s`, `yₙ^{eff} > y_s^{eff}`
  (`proposition_18_8_2`).
* Exercise 18.25 (world market for technologies: `exercise_18_25_1`, `exercise_18_25_2`) and
  Exercise 18.26 (the CES version: `exercise_18_26_1`, `exercise_18_26_2`).
-/

namespace Acemoglu.TechnologyDiffusion

open Real Set Filter Topology MeasureTheory

section AppropriateSector

/-- Acemoglu, machine demand with unskilled labour, MS p. 723 (Ch 15's (15.13)): given the price
`p` of intermediate `i` and the price `p^x` of a machine, the producer's profit
`p/(1−β)·((1−i)l)^β x^{1−β} − p^x x` is maximised at `x = (p/p^x)^{1/β}(1−i)l`, which is the
book's `[p((1−i)l)^β/p^x]^{1/β}`. -/
theorem appropriateTech_xL {p px β i l x : ℝ} (hp : 0 < p) (hpx : 0 < px) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hi : i < 1) (hl : 0 < l) (hx : 0 ≤ x) :
    p / (1 - β) * ((1 - i) * l) ^ β * x ^ (1 - β) - px * x ≤
        p / (1 - β) * ((1 - i) * l) ^ β * ((p / px) ^ (1 / β) * ((1 - i) * l)) ^ (1 - β) -
          px * ((p / px) ^ (1 / β) * ((1 - i) * l)) ∧
      (p * ((1 - i) * l) ^ β / px) ^ (1 / β) = (p / px) ^ (1 / β) * ((1 - i) * l) := by
  have hil : 0 < (1 - i) * l := mul_pos (by linarith) hl
  refine ⟨Acemoglu.DirectedTechnicalChange.equation_15_13 hp hpx hβ0 hβ1 hil hx, ?_⟩
  rw [mul_div_right_comm, mul_rpow (by positivity) (by positivity), ← rpow_mul hil.le,
    mul_one_div_cancel hβ0.ne', rpow_one]

/-- Acemoglu, machine demand with skilled labour, MS p. 723 (corrected): the maximiser is
`x_H = [p(iωh)^β/p^x_H]^{1/β} = (p/p^x_H)^{1/β} iωh`. -/
theorem appropriateTech_xH {p px β i ω h x : ℝ} (hp : 0 < p) (hpx : 0 < px) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hi : 0 < i) (hω : 0 < ω) (hh : 0 < h) (hx : 0 ≤ x) :
    p / (1 - β) * (i * ω * h) ^ β * x ^ (1 - β) - px * x ≤
        p / (1 - β) * (i * ω * h) ^ β * ((p / px) ^ (1 / β) * (i * ω * h)) ^ (1 - β) -
          px * ((p / px) ^ (1 / β) * (i * ω * h)) ∧
      (p * (i * ω * h) ^ β / px) ^ (1 / β) = (p / px) ^ (1 / β) * (i * ω * h) := by
  have hil : 0 < i * ω * h := by positivity
  refine ⟨Acemoglu.DirectedTechnicalChange.equation_15_13 hp hpx hβ0 hβ1 hil hx, ?_⟩
  rw [mul_div_right_comm, mul_rpow (by positivity) (by positivity), ← rpow_mul hil.le,
    mul_one_div_cancel hβ0.ne', rpow_one]

/-- **Correction (misprint, MS p. 723).** The printed demand for skill-complementary machines,
`x_H = [p(iωh)^β/p^x_L]^{1/β}`, uses the price of the *unskilled* machines. When `p^x_L ≠ p^x_H` it
is not the producer's choice: with `β = 1/2`, `p = 1`, `iωh = 1`, `p^x_H = 2`, `p^x_L = 1` the
printed quantity `1` earns `0`, less than the `1/2` earned at the correct `x_H = 1/4`. -/
theorem appropriateTech_xH_printed_false :
    let profit : ℝ → ℝ := fun x => 1 / (1 - 1 / 2) * (1 : ℝ) ^ ((1 : ℝ) / 2) *
      x ^ (1 - (1 : ℝ) / 2) - 2 * x
    (1 * 1 ^ ((1 : ℝ) / 2) / 1 : ℝ) ^ (1 / ((1 : ℝ) / 2)) = 1 ∧
      (1 * 1 ^ ((1 : ℝ) / 2) / 2 : ℝ) ^ (1 / ((1 : ℝ) / 2)) = 1 / 4 ∧
        profit 1 < profit (1 / 4) := by
  intro profit
  have h2 : (1 : ℝ) / (1 / 2) = 2 := by norm_num
  have hs : ((1 : ℝ) / 4) ^ (1 - (1 : ℝ) / 2) = 1 / 2 := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨by simp, ?_, ?_⟩
  · rw [h2, one_rpow, mul_one, rpow_two]; norm_num
  · simp only [profit, one_rpow, mul_one, hs]
    norm_num

/-- Acemoglu, MS p. 724, with Ch 13's (13.9) (`exercise_13_2`): facing the isoelastic demand
`p^{−1/β}E`, a technology monopolist with marginal cost `ψ = 1 − β` charges the price 1. -/
theorem appropriateTech_monopolyPrice {β E p : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hE : 0 < E)
    (hp : 0 < p) :
    (p - (1 - β)) * (p ^ (-(1 / β)) * E) ≤ (1 - (1 - β)) * ((1 : ℝ) ^ (-(1 / β)) * E) := by
  have h := Acemoglu.ExpandingVariety.exercise_13_2 hβ0 hβ1 hE (by linarith : 0 < 1 - β) hp
  rwa [div_self (by linarith : (1 - β) ≠ 0)] at h

/-- Acemoglu, (18.18), MS p. 724: with machine price 1, the demands `x_L = p^{1/β}(1−i)l`,
`x_H = p^{1/β}iωh` give sector output `y = p^{(1−β)/β}[N_L(1−i)l + N_H iωh]/(1−β)`. -/
theorem equation_18_18 {β p NL NH i l h ω : ℝ} (hp : 0 < p) (hi0 : 0 ≤ i)
    (hi1 : i ≤ 1) (hl : 0 ≤ l) (hh : 0 ≤ h) (hω : 0 ≤ ω) :
    1 / (1 - β) * (NL * (p ^ (1 / β) * ((1 - i) * l)) ^ (1 - β) * ((1 - i) * l) ^ β +
        NH * (p ^ (1 / β) * (i * ω * h)) ^ (1 - β) * (i * ω * h) ^ β) =
      1 / (1 - β) * p ^ ((1 - β) / β) * (NL * (1 - i) * l + NH * i * ω * h) := by
  have e : ∀ E : ℝ, 0 ≤ E → (p ^ (1 / β) * E) ^ (1 - β) * E ^ β = p ^ ((1 - β) / β) * E := by
    intro E hE
    rw [mul_rpow (by positivity) hE, ← rpow_mul hp.le, mul_assoc, ← rpow_add' hE (by simp)]
    simp only [sub_add_cancel, rpow_one]
    congr 2; ring
  rw [mul_assoc NL, e _ (mul_nonneg (by linarith) hl), mul_assoc NH,
    e _ (by positivity)]
  ring

/-- Value added per worker, MS p. 724: revenue `p y` minus machine spending `p^{1/β}E` (machines at
price 1), per efficiency unit `E`, is `β/(1−β)·p^{1/β}`; under perfect competition this is the wage
per efficiency unit. -/
theorem appropriateTech_valueAdded {β p E : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hp : 0 < p) :
    p * (1 / (1 - β) * p ^ ((1 - β) / β) * E) - p ^ (1 / β) * E =
      β / (1 - β) * p ^ (1 / β) * E := by
  have h1β : 1 - β ≠ 0 := by linarith
  have e : p * p ^ ((1 - β) / β) = p ^ (1 / β) := by
    rw [← rpow_one_add' hp.le]
    · congr 1; field_simp; ring
    · rw [show 1 + (1 - β) / β = 1 / β by field_simp; ring]; positivity
  have e2 : p * (1 / (1 - β) * p ^ ((1 - β) / β) * E) =
      1 / (1 - β) * (p * p ^ ((1 - β) / β)) * E := by ring
  rw [e2, e]
  field_simp
  ring

end AppropriateSector

section AppropriateProp186

/-- Relative productivity of skilled to unskilled labour (with their technologies) in sector `i`,
`N_H ω i/(N_L(1−i))`, MS p. 726. -/
noncomputable def appropriateTech_relProd (NL NH ω i : ℝ) : ℝ := NH * ω * i / (NL * (1 - i))

/-- Acemoglu, MS p. 726 (sketch of Proposition 18.7, which is the argument of Proposition 18.6):
relative profitability of skilled workers is strictly increasing in `i ∈ [0, 1)`. -/
theorem appropriateTech_relProd_strictMono {NL NH ω : ℝ} (hNL : 0 < NL) (hNH : 0 < NH)
    (hω : 0 < ω) : StrictMonoOn (appropriateTech_relProd NL NH ω) (Ico 0 1) := by
  intro i hi j hj hij
  unfold appropriateTech_relProd
  have h1 : 0 < 1 - i := by linarith [hi.2]
  have h2 : 0 < 1 - j := by linarith [hj.2]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have : 0 < NH * ω * NL := by positivity
  nlinarith [hi.1]

/-- The threshold of Proposition 18.6 for given wages `w_L, w_H`:
`I = w_H N_L/(w_H N_L + w_L N_H ω)`, where an efficiency unit costs the same with either factor. -/
noncomputable def appropriateTech_threshold (NL NH ω wL wH : ℝ) : ℝ :=
  wH * NL / (wH * NL + wL * NH * ω)

/-- **Proposition 18.6, threshold (Exercise 18.21)**, MS p. 724: `I ∈ (0, 1)`, and unskilled labour
is strictly cheaper per efficiency unit, `w_L/(N_L(1−i)) < w_H/(N_H ωi)`, exactly for `i < I`. -/
theorem proposition_18_6_threshold {NL NH ω wL wH : ℝ} (hNL : 0 < NL) (hNH : 0 < NH)
    (hω : 0 < ω) (hwL : 0 < wL) (hwH : 0 < wH) :
    0 < appropriateTech_threshold NL NH ω wL wH ∧ appropriateTech_threshold NL NH ω wL wH < 1 ∧
      ∀ i, 0 < i → i < 1 →
        (wL * (NH * ω * i) < wH * (NL * (1 - i)) ↔
          i < appropriateTech_threshold NL NH ω wL wH) := by
  unfold appropriateTech_threshold
  have hpos : 0 < wL * NH * ω := by positivity
  refine ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith, fun i _ _ => ?_⟩
  rw [lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- **Proposition 18.6 (Exercise 18.21)**, MS p. 724: below the threshold no skilled worker is
employed. If `(l, h) ≥ 0` produces the efficiency units `E` at least cost, `w_L l + w_H h`, then
`h = 0` whenever unskilled labour is strictly cheaper per efficiency unit. -/
theorem proposition_18_6_unskilled {NL NH ω wL wH i l h : ℝ} (hNL : 0 < NL) (hNH : 0 < NH)
    (hω : 0 < ω) (hwL : 0 < wL) (hwH : 0 < wH) (hi0 : 0 < i) (hi1 : i < 1) (hl : 0 ≤ l)
    (hh : 0 ≤ h)
    (hmin : ∀ l' h', 0 ≤ l' → 0 ≤ h' →
      NL * (1 - i) * l' + NH * ω * i * h' = NL * (1 - i) * l + NH * ω * i * h →
        wL * l + wH * h ≤ wL * l' + wH * h')
    (hcheap : i < appropriateTech_threshold NL NH ω wL wH) : h = 0 := by
  have hc := ((proposition_18_6_threshold hNL hNH hω hwL hwH).2.2 i hi0 hi1).2 hcheap
  by_contra hne
  have hpos : 0 < h := lt_of_le_of_ne hh (Ne.symm hne)
  have h1i : 0 < 1 - i := by linarith
  have hk : 0 < NL * (1 - i) := by positivity
  have := hmin (l + NH * ω * i * h / (NL * (1 - i))) 0 (by positivity) le_rfl
    (by field_simp; ring)
  have e : wL * (l + NH * ω * i * h / (NL * (1 - i))) + wH * 0 =
      wL * l + wL * (NH * ω * i) * h / (NL * (1 - i)) := by ring
  rw [e] at this
  have h2 : wL * (NH * ω * i) * h / (NL * (1 - i)) < wH * h := by
    rw [div_lt_iff₀ hk]; nlinarith
  linarith

/-- **Proposition 18.6 (Exercise 18.21)**, MS p. 724: above the threshold no unskilled worker is
employed. -/
theorem proposition_18_6_skilled {NL NH ω wL wH i l h : ℝ} (hNL : 0 < NL) (hNH : 0 < NH)
    (hω : 0 < ω) (hwL : 0 < wL) (hwH : 0 < wH) (hi0 : 0 < i) (hi1 : i < 1) (hl : 0 ≤ l)
    (hh : 0 ≤ h)
    (hmin : ∀ l' h', 0 ≤ l' → 0 ≤ h' →
      NL * (1 - i) * l' + NH * ω * i * h' = NL * (1 - i) * l + NH * ω * i * h →
        wL * l + wH * h ≤ wL * l' + wH * h')
    (hdear : appropriateTech_threshold NL NH ω wL wH < i) : l = 0 := by
  have hc : wH * (NL * (1 - i)) < wL * (NH * ω * i) := by
    have h' := (proposition_18_6_threshold hNL hNH hω hwL hwH).2.2 i hi0 hi1
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have : appropriateTech_threshold NL NH ω wL wH = i := by
        unfold appropriateTech_threshold
        rw [div_eq_iff (by positivity)]; nlinarith
      linarith
    · linarith [h'.1 hlt]
  by_contra hne
  have hpos : 0 < l := lt_of_le_of_ne hl (Ne.symm hne)
  have h1i : 0 < 1 - i := by linarith
  have hk : 0 < NH * ω * i := by positivity
  have := hmin 0 (h + NL * (1 - i) * l / (NH * ω * i)) le_rfl (by positivity)
    (by field_simp; ring)
  have e : wL * 0 + wH * (h + NL * (1 - i) * l / (NH * ω * i)) =
      wH * h + wH * (NL * (1 - i)) * l / (NH * ω * i) := by ring
  rw [e] at this
  have h2 : wH * (NL * (1 - i)) * l / (NH * ω * i) < wL * l := by
    rw [div_lt_iff₀ hk]; nlinarith
  linarith

/-- **Proposition 18.6, prices (Exercise 18.21)**, MS p. 724: in a sector using unskilled labour,
zero profits (value added per worker `β/(1−β)·p^{1/β}N_L(1−i)` equal to `w_L`) hold iff
`p = P_L(1−i)^{−β}` with `P_L = ((1−β)w_L/(βN_L))^β`. -/
theorem proposition_18_6_prices_L {β NL wL i p : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hNL : 0 < NL) (hwL : 0 < wL) (hi : i < 1) (hp : 0 < p) :
    β / (1 - β) * p ^ (1 / β) * (NL * (1 - i)) = wL ↔
      p = ((1 - β) * wL / (β * NL)) ^ β * (1 - i) ^ (-β) := by
  have h1i : 0 < 1 - i := by linarith
  have h1β : 0 < 1 - β := by linarith
  have hiff : β / (1 - β) * p ^ (1 / β) * (NL * (1 - i)) = wL ↔
      p ^ (1 / β) = (1 - β) * wL / (β * NL) / (1 - i) := by
    constructor
    · intro h; rw [← h]; field_simp
    · intro h; rw [h]; field_simp
  rw [hiff]
  constructor
  · intro h
    have := congrArg (fun x => x ^ β) h
    rw [← rpow_mul hp.le, one_div_mul_cancel hβ0.ne', rpow_one,
      div_rpow (by positivity) h1i.le] at this
    rw [this, rpow_neg h1i.le, div_eq_mul_inv]
  · intro h
    rw [h, mul_rpow (by positivity) (by positivity), ← rpow_mul (by positivity),
      mul_one_div_cancel hβ0.ne', rpow_one, ← rpow_mul h1i.le, neg_mul,
      mul_one_div_cancel hβ0.ne', rpow_neg_one]
    ring

/-- **Proposition 18.6, prices (Exercise 18.21)**, MS p. 724: in a sector using skilled labour,
`β/(1−β)·p^{1/β}N_H ωi = w_H` iff `p = P_H i^{−β}` with `P_H = ((1−β)w_H/(βN_H ω))^β`. -/
theorem proposition_18_6_prices_H {β NH ω wH i p : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hNH : 0 < NH) (hω : 0 < ω) (hwH : 0 < wH) (hi : 0 < i) (hp : 0 < p) :
    β / (1 - β) * p ^ (1 / β) * (NH * ω * i) = wH ↔
      p = ((1 - β) * wH / (β * (NH * ω))) ^ β * i ^ (-β) := by
  have h1β : 0 < 1 - β := by linarith
  have hiff : β / (1 - β) * p ^ (1 / β) * (NH * ω * i) = wH ↔
      p ^ (1 / β) = (1 - β) * wH / (β * (NH * ω)) / i := by
    constructor
    · intro h; rw [← h]; field_simp
    · intro h; rw [h]; field_simp
  rw [hiff]
  constructor
  · intro h
    have := congrArg (fun x => x ^ β) h
    rw [← rpow_mul hp.le, one_div_mul_cancel hβ0.ne', rpow_one,
      div_rpow (by positivity) hi.le] at this
    rw [this, rpow_neg hi.le, div_eq_mul_inv]
  · intro h
    rw [h, mul_rpow (by positivity) (by positivity), ← rpow_mul (by positivity),
      mul_one_div_cancel hβ0.ne', rpow_one, ← rpow_mul hi.le, neg_mul,
      mul_one_div_cancel hβ0.ne', rpow_neg_one]
    ring

/-- **Proposition 18.6, labour allocation (Exercise 18.21)**, MS p. 724: if every unskilled sector
`i ∈ (0, I)` with price `P_L(1−i)^{−β}` has expenditure `p(i)y(i) = Y` (Cobb–Douglas), then
employment is the same in all of them, and labour-market clearing `∫₀^I l = L` gives `l = L/I`. -/
theorem proposition_18_6_labour_L {β NL PL Y L I : ℝ} {l : ℝ → ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hNL : 0 < NL) (hPL : 0 < PL) (hI0 : 0 < I) (hI1 : I ≤ 1)
    (hexp : ∀ i ∈ Ioo 0 I, PL * (1 - i) ^ (-β) *
      (1 / (1 - β) * (PL * (1 - i) ^ (-β)) ^ ((1 - β) / β) * (NL * (1 - i) * l i)) = Y)
    (hclear : ∫ i in (0 : ℝ)..I, l i = L) : ∀ i ∈ Ioo 0 I, l i = L / I := by
  have h1β : 0 < 1 - β := by linarith
  set c := (1 - β) * Y / (PL ^ (1 / β) * NL) with hc
  have hconst : ∀ i ∈ Ioo 0 I, l i = c := by
    intro i hi
    have h1i : 0 < 1 - i := by linarith [hi.2]
    have hpow : PL * (1 - i) ^ (-β) * (PL * (1 - i) ^ (-β)) ^ ((1 - β) / β) =
        PL ^ (1 / β) / (1 - i) := by
      have hq : 0 < PL * (1 - i) ^ (-β) := by positivity
      have he : (1 : ℝ) + (1 - β) / β = 1 / β := by field_simp; ring
      have hne : (1 : ℝ) + (1 - β) / β ≠ 0 := by rw [he]; positivity
      rw [← rpow_one_add' hq.le hne, he, mul_rpow hPL.le (by positivity), ← rpow_mul h1i.le,
        neg_mul, mul_one_div_cancel hβ0.ne', rpow_neg_one, ← div_eq_mul_inv]
    have h := hexp i hi
    have e : PL * (1 - i) ^ (-β) * (1 / (1 - β) * (PL * (1 - i) ^ (-β)) ^ ((1 - β) / β) *
        (NL * (1 - i) * l i)) = (PL * (1 - i) ^ (-β) * (PL * (1 - i) ^ (-β)) ^ ((1 - β) / β)) *
          (NL * (1 - i) * l i) / (1 - β) := by ring
    rw [e, hpow] at h
    rw [hc, eq_div_iff (by positivity), ← h]
    field_simp
  have hint : ∫ i in (0 : ℝ)..I, l i = c * I := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => c)]
    · simp [mul_comm]
    · filter_upwards [Measure.ae_ne volume I] with x hxI hx
      rw [uIoc_of_le hI0.le] at hx
      exact hconst x ⟨hx.1, lt_of_le_of_ne hx.2 hxI⟩
  intro i hi
  rw [hconst i hi, eq_div_iff hI0.ne', ← hclear, hint]

/-- **Proposition 18.6, labour allocation (Exercise 18.21)**, MS p. 724: in the skilled sectors
`i ∈ (I, 1)` with price `P_H i^{−β}` and `p y = Y`, employment is uniform and equals `H/(1−I)`. -/
theorem proposition_18_6_labour_H {β NH ω PH Y H I : ℝ} {h : ℝ → ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hNH : 0 < NH) (hω : 0 < ω) (hPH : 0 < PH) (hI0 : 0 ≤ I) (hI1 : I < 1)
    (hexp : ∀ i ∈ Ioo I 1, PH * i ^ (-β) *
      (1 / (1 - β) * (PH * i ^ (-β)) ^ ((1 - β) / β) * (NH * i * ω * h i)) = Y)
    (hclear : ∫ i in I..1, h i = H) : ∀ i ∈ Ioo I 1, h i = H / (1 - I) := by
  have h1β : 0 < 1 - β := by linarith
  set c := (1 - β) * Y / (PH ^ (1 / β) * (NH * ω)) with hc
  have hconst : ∀ i ∈ Ioo I 1, h i = c := by
    intro i hi
    have hi0 : 0 < i := lt_of_le_of_lt hI0 hi.1
    have hpow : PH * i ^ (-β) * (PH * i ^ (-β)) ^ ((1 - β) / β) = PH ^ (1 / β) / i := by
      have hq : 0 < PH * i ^ (-β) := by positivity
      have he : (1 : ℝ) + (1 - β) / β = 1 / β := by field_simp; ring
      have hne : (1 : ℝ) + (1 - β) / β ≠ 0 := by rw [he]; positivity
      rw [← rpow_one_add' hq.le hne, he, mul_rpow hPH.le (by positivity), ← rpow_mul hi0.le,
        neg_mul, mul_one_div_cancel hβ0.ne', rpow_neg_one, ← div_eq_mul_inv]
    have hh := hexp i hi
    have e : PH * i ^ (-β) * (1 / (1 - β) * (PH * i ^ (-β)) ^ ((1 - β) / β) *
        (NH * i * ω * h i)) = (PH * i ^ (-β) * (PH * i ^ (-β)) ^ ((1 - β) / β)) *
          (NH * i * ω * h i) / (1 - β) := by ring
    rw [e, hpow] at hh
    rw [hc, eq_div_iff (by positivity), ← hh]
    field_simp
  have hint : ∫ i in I..1, h i = c * (1 - I) := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => c)]
    · simp [mul_comm]
    · filter_upwards [Measure.ae_ne volume 1] with x hx1 hx
      rw [uIoc_of_le hI1.le] at hx
      exact hconst x ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
  intro i hi
  rw [hconst i hi, eq_div_iff (by linarith), ← hclear, hint]

/-- Acemoglu, (18.16), MS p. 722: the Cobb–Douglas final-good producer facing prices `p(i)` with
`∫₀¹ ln p = 0` (the numeraire) and spending `∫₀¹ p y ≤ E` obtains at most `exp ∫₀¹ ln y ≤ E`, with
equality when expenditures are equalised, `p(i)y(i) = E`: "Cobb–Douglas equalises expenditures"
(MS p. 726). -/
theorem appropriateTech_cobbDouglas_optimal {p y : ℝ → ℝ} {E : ℝ} (hE : 0 < E)
    (hp : ∀ i ∈ Icc (0 : ℝ) 1, 0 < p i) (hy : ∀ i ∈ Icc (0 : ℝ) 1, 0 < y i)
    (hnum : ∫ i in (0 : ℝ)..1, Real.log (p i) = 0)
    (hlp : IntervalIntegrable (fun i => Real.log (p i)) volume 0 1)
    (hly : IntervalIntegrable (fun i => Real.log (y i)) volume 0 1)
    (hpy : IntervalIntegrable (fun i => p i * y i) volume 0 1)
    (hbudget : ∫ i in (0 : ℝ)..1, p i * y i ≤ E) :
    Real.exp (∫ i in (0 : ℝ)..1, Real.log (y i)) ≤ E := by
  have hsplit : ∫ i in (0 : ℝ)..1, Real.log (y i) =
      ∫ i in (0 : ℝ)..1, Real.log (p i * y i) := by
    have : ∫ i in (0 : ℝ)..1, Real.log (p i * y i) =
        ∫ i in (0 : ℝ)..1, (Real.log (p i) + Real.log (y i)) := by
      apply intervalIntegral.integral_congr
      intro i hi
      rw [uIcc_of_le zero_le_one] at hi
      exact Real.log_mul (hp i hi).ne' (hy i hi).ne'
    rw [this, intervalIntegral.integral_add hlp hly, hnum, zero_add]
  have hbound : ∫ i in (0 : ℝ)..1, Real.log (p i * y i) ≤
      ∫ i in (0 : ℝ)..1, (p i * y i / E - 1 + Real.log E) := by
    apply intervalIntegral.integral_mono_on zero_le_one
    · refine (hlp.add hly).congr fun i hi => ?_
      rw [uIoc_of_le zero_le_one] at hi
      exact (Real.log_mul (hp i ⟨hi.1.le, hi.2⟩).ne' (hy i ⟨hi.1.le, hi.2⟩).ne').symm
    · exact ((hpy.div_const E).sub intervalIntegrable_const).add intervalIntegrable_const
    · intro i hi
      have hq : 0 < p i * y i / E := div_pos (mul_pos (hp i hi) (hy i hi)) hE
      have := Real.log_le_sub_one_of_pos hq
      rw [Real.log_div (mul_pos (hp i hi) (hy i hi)).ne' hE.ne'] at this
      linarith
  rw [intervalIntegral.integral_add ((hpy.div_const E).sub intervalIntegrable_const)
    intervalIntegrable_const, intervalIntegral.integral_sub (hpy.div_const E)
    intervalIntegrable_const, intervalIntegral.integral_div] at hbound
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hbound
  have h1 : (∫ i in (0 : ℝ)..1, p i * y i) / E ≤ 1 := by rw [div_le_one hE]; exact hbudget
  rw [hsplit, ← Real.exp_log hE]
  exact Real.exp_le_exp.2 (by linarith)

end AppropriateProp186

section AppropriateEquilibrium

/-- `(N_L L)^{1/2}`. -/
noncomputable def appropriateTech_aL (NL L : ℝ) : ℝ := Real.sqrt (NL * L)

/-- `(N_H ωH)^{1/2}`. -/
noncomputable def appropriateTech_bH (NH ω H : ℝ) : ℝ := Real.sqrt (NH * (ω * H))

/-- The equilibrium threshold, `I = (N_L L)^{1/2}/[(N_L L)^{1/2} + (N_H ωH)^{1/2}]` ((18.21)). -/
noncomputable def appropriateTech_I (NL NH ω L H : ℝ) : ℝ :=
  appropriateTech_aL NL L / (appropriateTech_aL NL L + appropriateTech_bH NH ω H)

/-- The price index `P_L` of labour-intensive intermediates, normalised by `∫₀¹ ln p = 0`:
`ln P_L = −β[1 + ln a − ln(a + b)]` with `a = (N_L L)^{1/2}`, `b = (N_H ωH)^{1/2}`. -/
noncomputable def appropriateTech_PL (β NL NH ω L H : ℝ) : ℝ :=
  Real.exp (-β * (1 + Real.log (appropriateTech_aL NL L) -
    Real.log (appropriateTech_aL NL L + appropriateTech_bH NH ω H)))

/-- The price index `P_H` of skill-intensive intermediates: `ln P_H = −β[1 + ln b − ln(a + b)]`. -/
noncomputable def appropriateTech_PH (β NL NH ω L H : ℝ) : ℝ :=
  Real.exp (-β * (1 + Real.log (appropriateTech_bH NH ω H) -
    Real.log (appropriateTech_aL NL L + appropriateTech_bH NH ω H)))

/-- Equilibrium prices of Proposition 18.6: `p(i) = P_L(1−i)^{−β}` for `i ≤ I`, `P_H i^{−β}`
above. -/
noncomputable def appropriateTech_price (β NL NH ω L H i : ℝ) : ℝ :=
  if i ≤ appropriateTech_I NL NH ω L H then appropriateTech_PL β NL NH ω L H * (1 - i) ^ (-β)
  else appropriateTech_PH β NL NH ω L H * i ^ (-β)

/-- Equilibrium unskilled employment: `L/I` in sectors `i ≤ I`, zero above. -/
noncomputable def appropriateTech_labL (NL NH ω L H i : ℝ) : ℝ :=
  if i ≤ appropriateTech_I NL NH ω L H then L / appropriateTech_I NL NH ω L H else 0

/-- Equilibrium skilled employment: zero for `i ≤ I`, `H/(1−I)` above. -/
noncomputable def appropriateTech_labH (NL NH ω L H i : ℝ) : ℝ :=
  if i ≤ appropriateTech_I NL NH ω L H then 0 else H / (1 - appropriateTech_I NL NH ω L H)

/-- Equilibrium sector output (18.18). -/
noncomputable def appropriateTech_sectorY (β NL NH ω L H i : ℝ) : ℝ :=
  1 / (1 - β) * appropriateTech_price β NL NH ω L H i ^ ((1 - β) / β) *
    (NL * (1 - i) * appropriateTech_labL NL NH ω L H i +
      NH * i * ω * appropriateTech_labH NL NH ω L H i)

/-- Aggregate output in the corrected form of (18.22):
`Y = e^{−1}/(1−β)·[(N_L L)^{1/2} + (N_H ωH)^{1/2}]²`. -/
noncomputable def appropriateTech_output (β NL NH ω L H : ℝ) : ℝ :=
  Real.exp (-1) / (1 - β) * (appropriateTech_aL NL L + appropriateTech_bH NH ω H) ^ 2

/-- Wages: value added per worker, `w_L = β/(1−β)·P_L^{1/β}N_L`, `w_H = β/(1−β)·P_H^{1/β}N_H ω`. -/
noncomputable def appropriateTech_wL (β NL NH ω L H : ℝ) : ℝ :=
  β / (1 - β) * appropriateTech_PL β NL NH ω L H ^ (1 / β) * NL

noncomputable def appropriateTech_wH (β NL NH ω L H : ℝ) : ℝ :=
  β / (1 - β) * appropriateTech_PH β NL NH ω L H ^ (1 / β) * (NH * ω)

/-- Standing positivity hypotheses for the equilibrium of §18.4.3. -/
structure appropriateTech_Pos (β NL NH ω L H : ℝ) : Prop where
  hβ0 : 0 < β
  hβ1 : β < 1
  hNL : 0 < NL
  hNH : 0 < NH
  hω : 0 < ω
  hL : 0 < L
  hH : 0 < H

theorem appropriateTech_Pos_instance : appropriateTech_Pos (1 / 2) 1 1 2 1 1 :=
  ⟨by norm_num, by norm_num, one_pos, one_pos, two_pos, one_pos, one_pos⟩

section AppropriateEquilibriumFacts

variable {β NL NH ω L H : ℝ}

theorem appropriateTech_aL_pos (P : appropriateTech_Pos β NL NH ω L H) :
    0 < appropriateTech_aL NL L := Real.sqrt_pos.2 (mul_pos P.hNL P.hL)

theorem appropriateTech_bH_pos (P : appropriateTech_Pos β NL NH ω L H) :
    0 < appropriateTech_bH NH ω H := Real.sqrt_pos.2 (mul_pos P.hNH (mul_pos P.hω P.hH))

theorem appropriateTech_aL_sq (P : appropriateTech_Pos β NL NH ω L H) :
    appropriateTech_aL NL L ^ 2 = NL * L := Real.sq_sqrt (mul_pos P.hNL P.hL).le

theorem appropriateTech_bH_sq (P : appropriateTech_Pos β NL NH ω L H) :
    appropriateTech_bH NH ω H ^ 2 = NH * (ω * H) :=
  Real.sq_sqrt (mul_pos P.hNH (mul_pos P.hω P.hH)).le

theorem appropriateTech_I_mem (P : appropriateTech_Pos β NL NH ω L H) :
    0 < appropriateTech_I NL NH ω L H ∧ appropriateTech_I NL NH ω L H < 1 := by
  have ha := appropriateTech_aL_pos P
  have hb := appropriateTech_bH_pos P
  unfold appropriateTech_I
  exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩

theorem appropriateTech_one_sub_I (P : appropriateTech_Pos β NL NH ω L H) :
    1 - appropriateTech_I NL NH ω L H =
      appropriateTech_bH NH ω H / (appropriateTech_aL NL L + appropriateTech_bH NH ω H) := by
  have ha := appropriateTech_aL_pos P
  have hb := appropriateTech_bH_pos P
  unfold appropriateTech_I; field_simp; ring

theorem appropriateTech_PL_pow (P : appropriateTech_Pos β NL NH ω L H) :
    appropriateTech_PL β NL NH ω L H ^ (1 / β) = Real.exp (-1) *
      (appropriateTech_aL NL L + appropriateTech_bH NH ω H) / appropriateTech_aL NL L := by
  have ha := appropriateTech_aL_pos P
  have hb := appropriateTech_bH_pos P
  have hβ := P.hβ0
  unfold appropriateTech_PL
  rw [← Real.exp_mul, show -β * (1 + Real.log (appropriateTech_aL NL L) -
      Real.log (appropriateTech_aL NL L + appropriateTech_bH NH ω H)) * (1 / β) =
      -1 + Real.log (appropriateTech_aL NL L + appropriateTech_bH NH ω H) -
        Real.log (appropriateTech_aL NL L) by field_simp; ring,
    Real.exp_sub, Real.exp_add, Real.exp_log (by positivity), Real.exp_log ha]

theorem appropriateTech_PH_pow (P : appropriateTech_Pos β NL NH ω L H) :
    appropriateTech_PH β NL NH ω L H ^ (1 / β) = Real.exp (-1) *
      (appropriateTech_aL NL L + appropriateTech_bH NH ω H) / appropriateTech_bH NH ω H := by
  have ha := appropriateTech_aL_pos P
  have hb := appropriateTech_bH_pos P
  have hβ := P.hβ0
  unfold appropriateTech_PH
  rw [← Real.exp_mul, show -β * (1 + Real.log (appropriateTech_bH NH ω H) -
      Real.log (appropriateTech_aL NL L + appropriateTech_bH NH ω H)) * (1 / β) =
      -1 + Real.log (appropriateTech_aL NL L + appropriateTech_bH NH ω H) -
        Real.log (appropriateTech_bH NH ω H) by field_simp; ring,
    Real.exp_sub, Real.exp_add, Real.exp_log (by positivity), Real.exp_log hb]

/-- `P_H/P_L = (a/b)^β`. -/
theorem appropriateTech_price_ratio (P : appropriateTech_Pos β NL NH ω L H) :
    appropriateTech_PH β NL NH ω L H / appropriateTech_PL β NL NH ω L H =
      (appropriateTech_aL NL L / appropriateTech_bH NH ω H) ^ β := by
  have ha := appropriateTech_aL_pos P
  have hb := appropriateTech_bH_pos P
  unfold appropriateTech_PH appropriateTech_PL
  rw [← Real.exp_sub, rpow_def_of_pos (by positivity), Real.log_div ha.ne' hb.ne']
  congr 1; ring

/-- Acemoglu, (18.21), MS p. 725: `I/(1−I) = (N_H ωH/(N_L L))^{−1/2}`. -/
theorem equation_18_21 (P : appropriateTech_Pos β NL NH ω L H) :
    appropriateTech_I NL NH ω L H / (1 - appropriateTech_I NL NH ω L H) =
      (NH * (ω * H) / (NL * L)) ^ (-(1 : ℝ) / 2) := by
  have ha := appropriateTech_aL_pos P
  have hb := appropriateTech_bH_pos P
  rw [appropriateTech_one_sub_I P, ← appropriateTech_aL_sq P, ← appropriateTech_bH_sq P,
    ← div_pow, ← rpow_natCast, ← rpow_mul (by positivity)]
  unfold appropriateTech_I
  rw [show ((2 : ℕ) : ℝ) * (-1 / 2) = -1 by norm_num, rpow_neg_one, inv_div]
  field_simp

/-- Acemoglu, (18.20), MS p. 724: `P_H/P_L = (N_H ωH/(N_L L))^{−β/2}`. -/
theorem equation_18_20 (P : appropriateTech_Pos β NL NH ω L H) :
    appropriateTech_PH β NL NH ω L H / appropriateTech_PL β NL NH ω L H =
      (NH * (ω * H) / (NL * L)) ^ (-β / 2) := by
  have ha := appropriateTech_aL_pos P
  have hb := appropriateTech_bH_pos P
  rw [appropriateTech_price_ratio P, ← appropriateTech_aL_sq P, ← appropriateTech_bH_sq P,
    ← div_pow, ← rpow_natCast, ← rpow_mul (by positivity),
    show ((2 : ℕ) : ℝ) * (-β / 2) = -β by ring, rpow_neg (by positivity), ← inv_rpow
      (by positivity), inv_div]

/-- Acemoglu, (18.19), MS p. 724: `P_H/P_L = ([N_H ωH/(1−I)]/[N_L L/I])^{−β}`. -/
theorem equation_18_19 (P : appropriateTech_Pos β NL NH ω L H) :
    appropriateTech_PH β NL NH ω L H / appropriateTech_PL β NL NH ω L H =
      ((NH * (ω * H) / (1 - appropriateTech_I NL NH ω L H)) /
        (NL * L / appropriateTech_I NL NH ω L H)) ^ (-β) := by
  have ha := appropriateTech_aL_pos P
  have hb := appropriateTech_bH_pos P
  rw [appropriateTech_price_ratio P, appropriateTech_one_sub_I P, ← appropriateTech_aL_sq P,
    ← appropriateTech_bH_sq P, rpow_neg (by unfold appropriateTech_I; positivity),
    ← inv_rpow (by unfold appropriateTech_I; positivity)]
  congr 1
  unfold appropriateTech_I
  field_simp

/-- The threshold sector is indifferent, MS p. 724: `P_L(1−I)^{−β} = P_H I^{−β}`. -/
theorem appropriateTech_threshold_indifferent (P : appropriateTech_Pos β NL NH ω L H) :
    appropriateTech_PL β NL NH ω L H * (1 - appropriateTech_I NL NH ω L H) ^ (-β) =
      appropriateTech_PH β NL NH ω L H * appropriateTech_I NL NH ω L H ^ (-β) := by
  have ha := appropriateTech_aL_pos P
  have hb := appropriateTech_bH_pos P
  have hI := appropriateTech_I_mem P
  have hPL : 0 < appropriateTech_PL β NL NH ω L H := Real.exp_pos _
  have hr := appropriateTech_price_ratio P
  rw [div_eq_iff hPL.ne'] at hr
  have h1I : 0 < 1 - appropriateTech_I NL NH ω L H := by linarith [hI.2]
  have hab : appropriateTech_aL NL L / appropriateTech_bH NH ω H =
      appropriateTech_I NL NH ω L H / (1 - appropriateTech_I NL NH ω L H) := by
    rw [appropriateTech_one_sub_I P]; unfold appropriateTech_I; field_simp
  rw [hr, hab, div_rpow hI.1.le h1I.le, rpow_neg hI.1.le, rpow_neg h1I.le]
  have : 0 < appropriateTech_I NL NH ω L H ^ β := rpow_pos_of_pos hI.1 β
  have : 0 < (1 - appropriateTech_I NL NH ω L H) ^ β := rpow_pos_of_pos h1I β
  field_simp

/-- The value of `p^{1/β}` in each sector: `P_L^{1/β}/(1−i)` below the threshold, `P_H^{1/β}/i`
above. -/
theorem appropriateTech_price_pow (P : appropriateTech_Pos β NL NH ω L H) (i : ℝ) :
    appropriateTech_price β NL NH ω L H i ^ (1 / β) =
      if i ≤ appropriateTech_I NL NH ω L H then
        appropriateTech_PL β NL NH ω L H ^ (1 / β) / (1 - i)
      else appropriateTech_PH β NL NH ω L H ^ (1 / β) / i := by
  have hI := appropriateTech_I_mem P
  have hβ := P.hβ0
  unfold appropriateTech_price
  split_ifs with h
  · have h1i : 0 < 1 - i := by linarith
    have hPL : 0 < appropriateTech_PL β NL NH ω L H := Real.exp_pos _
    rw [mul_rpow hPL.le (by positivity), ← rpow_mul h1i.le, neg_mul,
      mul_one_div_cancel hβ.ne', rpow_neg_one]
    ring
  · have hi : 0 < i := by linarith
    have hPH : 0 < appropriateTech_PH β NL NH ω L H := Real.exp_pos _
    rw [mul_rpow hPH.le (by positivity), ← rpow_mul hi.le, neg_mul,
      mul_one_div_cancel hβ.ne', rpow_neg_one]
    ring

theorem appropriateTech_price_pos (P : appropriateTech_Pos β NL NH ω L H) (i : ℝ) :
    0 < appropriateTech_price β NL NH ω L H i := by
  have hI := appropriateTech_I_mem P
  unfold appropriateTech_price
  split_ifs with h
  · have h1i : 0 < 1 - i := by linarith
    have := Real.exp_pos (-β * (1 + Real.log (appropriateTech_aL NL L) -
      Real.log (appropriateTech_aL NL L + appropriateTech_bH NH ω H)))
    unfold appropriateTech_PL; positivity
  · have hi : 0 < i := by linarith
    unfold appropriateTech_PH; positivity

/-- **Expenditure equalisation**, MS p. 726: in equilibrium `p(i)y(i) = Y` in every sector. -/
theorem appropriateTech_expenditure (P : appropriateTech_Pos β NL NH ω L H) (i : ℝ) :
    appropriateTech_price β NL NH ω L H i * appropriateTech_sectorY β NL NH ω L H i =
      appropriateTech_output β NL NH ω L H := by
  have ha := appropriateTech_aL_pos P
  have hb := appropriateTech_bH_pos P
  have hI := appropriateTech_I_mem P
  have hβ := P.hβ0
  have h1β : 0 < 1 - β := by linarith [P.hβ1]
  have hp := appropriateTech_price_pos P i
  have hpow := appropriateTech_price_pow P i
  have e : appropriateTech_price β NL NH ω L H i *
      appropriateTech_price β NL NH ω L H i ^ ((1 - β) / β) =
        appropriateTech_price β NL NH ω L H i ^ (1 / β) := by
    have he : (1 : ℝ) + (1 - β) / β = 1 / β := by field_simp; ring
    have hne : (1 : ℝ) + (1 - β) / β ≠ 0 := by rw [he]; positivity
    rw [← rpow_one_add' hp.le hne, he]
  have hsplit : appropriateTech_price β NL NH ω L H i * appropriateTech_sectorY β NL NH ω L H i =
      1 / (1 - β) * (appropriateTech_price β NL NH ω L H i *
        appropriateTech_price β NL NH ω L H i ^ ((1 - β) / β)) *
        (NL * (1 - i) * appropriateTech_labL NL NH ω L H i +
          NH * i * ω * appropriateTech_labH NL NH ω L H i) := by
    unfold appropriateTech_sectorY; ring
  rw [hsplit, e, hpow]
  unfold appropriateTech_labL appropriateTech_labH appropriateTech_output
  have hsqa := appropriateTech_aL_sq P
  have hsqb := appropriateTech_bH_sq P
  have h1I := appropriateTech_one_sub_I P
  rw [appropriateTech_PL_pow P, appropriateTech_PH_pow P]
  unfold appropriateTech_I
  rw [appropriateTech_I] at h1I
  rw [h1I]
  generalize appropriateTech_aL NL L = a at *
  generalize appropriateTech_bH NH ω H = b at *
  have hab : a + b ≠ 0 := by positivity
  have hIa : a / (a + b) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hIa0 : 0 < a / (a + b) := by positivity
  split_ifs
  · have h1i : 0 < 1 - i := by linarith
    calc 1 / (1 - β) * (Real.exp (-1) * (a + b) / a / (1 - i)) *
          (NL * (1 - i) * (L / (a / (a + b))) + NH * i * ω * 0)
        = Real.exp (-1) / (1 - β) * (a + b) ^ 2 * (NL * L / a ^ 2) := by
          field_simp; ring
      _ = _ := by rw [← hsqa]; field_simp
  · have hi : 0 < i := by linarith
    calc 1 / (1 - β) * (Real.exp (-1) * (a + b) / b / i) *
          (NL * (1 - i) * 0 + NH * i * ω * (H / (b / (a + b))))
        = Real.exp (-1) / (1 - β) * (a + b) ^ 2 * (NH * (ω * H) / b ^ 2) := by
          field_simp; ring
      _ = _ := by rw [← hsqb]; field_simp

/-- Labour-market clearing: `∫₀^I l = L` and `∫_I^1 h = H`. -/
theorem appropriateTech_clearing (P : appropriateTech_Pos β NL NH ω L H) :
    ∫ i in (0 : ℝ)..appropriateTech_I NL NH ω L H, appropriateTech_labL NL NH ω L H i = L ∧
      ∫ i in appropriateTech_I NL NH ω L H..1, appropriateTech_labH NL NH ω L H i = H := by
  have hI := appropriateTech_I_mem P
  constructor
  · rw [intervalIntegral.integral_congr (g := fun _ => L / appropriateTech_I NL NH ω L H)]
    · have := hI.1.ne'
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; field_simp
    · intro x hx
      rw [uIcc_of_le hI.1.le] at hx
      simp [appropriateTech_labL, hx.2]
  · rw [intervalIntegral.integral_congr_ae (g := fun _ => H / (1 - appropriateTech_I NL NH ω L H))]
    · simp only [intervalIntegral.integral_const, smul_eq_mul]
      have : 0 < 1 - appropriateTech_I NL NH ω L H := by linarith
      field_simp
    · refine Filter.Eventually.of_forall fun x hx => ?_
      rw [uIoc_of_le hI.2.le] at hx
      simp [appropriateTech_labH, not_le.2 hx.1]

/-- `∫₀^I ln(1 − i) di = −I − (1−I) ln(1−I)` and `∫_I^1 ln i di = −(1−I) − I ln I`. -/
theorem appropriateTech_log_integrals {I : ℝ} :
    (∫ i in (0 : ℝ)..I, Real.log (1 - i)) = -I - (1 - I) * Real.log (1 - I) ∧
      (∫ i in I..1, Real.log i) = -(1 - I) - I * Real.log I := by
  constructor
  · rw [intervalIntegral.integral_comp_sub_left (fun x => Real.log x) 1, integral_log]
    simp only [sub_zero, Real.log_one, mul_zero]
    ring
  · rw [integral_log]; simp only [Real.log_one, mul_zero]; ring

/-- `ln p` is integrable on `[0, I]` and on `[I, 1]` (logarithmic singularities only). -/
theorem appropriateTech_logPrice_integrable (P : appropriateTech_Pos β NL NH ω L H) :
    IntervalIntegrable (fun i => Real.log (appropriateTech_price β NL NH ω L H i)) volume 0
        (appropriateTech_I NL NH ω L H) ∧
      IntervalIntegrable (fun i => Real.log (appropriateTech_price β NL NH ω L H i)) volume
        (appropriateTech_I NL NH ω L H) 1 := by
  have hI := appropriateTech_I_mem P
  have hPL : 0 < appropriateTech_PL β NL NH ω L H := Real.exp_pos _
  have hPH : 0 < appropriateTech_PH β NL NH ω L H := Real.exp_pos _
  constructor
  · refine (intervalIntegrable_const.sub (IntervalIntegrable.const_mul ?_ β)).congr
      (f := fun i => Real.log (appropriateTech_PL β NL NH ω L H) - β * Real.log (1 - i))
      fun i hi => ?_
    · have := (intervalIntegral.intervalIntegrable_log' (a := 1)
        (b := 1 - appropriateTech_I NL NH ω L H)).comp_sub_left 1
      simpa using this
    · rw [uIoc_of_le hI.1.le] at hi
      have h1i : 0 < 1 - i := by linarith [hi.2]
      simp only [appropriateTech_price, hi.2, ite_true]
      rw [Real.log_mul hPL.ne' (by positivity), Real.log_rpow h1i]; ring
  · refine (intervalIntegrable_const.sub
      (intervalIntegral.intervalIntegrable_log'.const_mul β)).congr
      (f := fun i => Real.log (appropriateTech_PH β NL NH ω L H) - β * Real.log i)
      fun i hi => ?_
    rw [uIoc_of_le hI.2.le] at hi
    have hi0 : 0 < i := lt_trans hI.1 hi.1
    simp only [appropriateTech_price, not_le.2 hi.1, ite_false]
    rw [Real.log_mul hPH.ne' (by positivity), Real.log_rpow hi0]; ring

/-- **The numeraire** (MS p. 723): the equilibrium prices satisfy `∫₀¹ ln p(i) di = 0`. -/
theorem appropriateTech_numeraire (P : appropriateTech_Pos β NL NH ω L H) :
    ∫ i in (0 : ℝ)..1, Real.log (appropriateTech_price β NL NH ω L H i) = 0 := by
  have ha := appropriateTech_aL_pos P
  have hb := appropriateTech_bH_pos P
  have hI := appropriateTech_I_mem P
  set I := appropriateTech_I NL NH ω L H with hIdef
  set PL := appropriateTech_PL β NL NH ω L H with hPLdef
  set PH := appropriateTech_PH β NL NH ω L H with hPHdef
  have hPL : 0 < PL := Real.exp_pos _
  have hPH : 0 < PH := Real.exp_pos _
  have hL : ∀ i ∈ Icc (0 : ℝ) I, Real.log (appropriateTech_price β NL NH ω L H i) =
      Real.log PL - β * Real.log (1 - i) := by
    intro i hi
    have h1i : 0 < 1 - i := by linarith [hi.2]
    simp only [appropriateTech_price, ← hIdef, ← hPLdef, hi.2, ite_true]
    rw [Real.log_mul hPL.ne' (by positivity), Real.log_rpow h1i]; ring
  have hH : ∀ i ∈ Ioc I 1, Real.log (appropriateTech_price β NL NH ω L H i) =
      Real.log PH - β * Real.log i := by
    intro i hi
    have hi0 : 0 < i := lt_trans hI.1 hi.1
    simp only [appropriateTech_price, ← hIdef, ← hPHdef, not_le.2 hi.1, ite_false]
    rw [Real.log_mul hPH.ne' (by positivity), Real.log_rpow hi0]; ring
  have hintL : IntervalIntegrable (fun i => Real.log PL - β * Real.log (1 - i)) volume 0 I := by
    refine intervalIntegrable_const.sub (IntervalIntegrable.const_mul ?_ β)
    have := (intervalIntegral.intervalIntegrable_log' (a := 1) (b := 1 - I)).comp_sub_left 1
    simpa using this
  have hintH : IntervalIntegrable (fun i => Real.log PH - β * Real.log i) volume I 1 :=
    intervalIntegrable_const.sub (intervalIntegral.intervalIntegrable_log'.const_mul β)
  have hiL : IntervalIntegrable (fun i => Real.log (appropriateTech_price β NL NH ω L H i))
      volume 0 I := hintL.congr fun i hi => by
        rw [uIoc_of_le hI.1.le] at hi; exact (hL i ⟨hi.1.le, hi.2⟩).symm
  have hiH : IntervalIntegrable (fun i => Real.log (appropriateTech_price β NL NH ω L H i))
      volume I 1 := hintH.congr fun i hi => by
        rw [uIoc_of_le hI.2.le] at hi; exact (hH i hi).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hiL hiH]
  rw [intervalIntegral.integral_congr (g := fun i => Real.log PL - β * Real.log (1 - i))
    (fun i hi => by rw [uIcc_of_le hI.1.le] at hi; exact hL i hi)]
  rw [intervalIntegral.integral_congr_ae (a := I) (b := 1)
    (g := fun i => Real.log PH - β * Real.log i) (Filter.Eventually.of_forall fun i hi => by
      rw [uIoc_of_le hI.2.le] at hi; exact hH i hi)]
  have hlogL : (∫ i in (0 : ℝ)..I, Real.log (1 - i)) = -I - (1 - I) * Real.log (1 - I) :=
    appropriateTech_log_integrals.1
  have hlogH : (∫ i in I..1, Real.log i) = -(1 - I) - I * Real.log I :=
    appropriateTech_log_integrals.2
  rw [intervalIntegral.integral_sub intervalIntegrable_const
      (by have := (intervalIntegral.intervalIntegrable_log' (a := 1) (b := 1 - I)).comp_sub_left 1
          simpa using this.const_mul β),
    intervalIntegral.integral_sub intervalIntegrable_const
      (intervalIntegral.intervalIntegrable_log'.const_mul β),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hlogL, hlogH]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have h1I : 1 - I = appropriateTech_bH NH ω H /
      (appropriateTech_aL NL L + appropriateTech_bH NH ω H) := appropriateTech_one_sub_I P
  rw [h1I, hIdef]
  unfold appropriateTech_I
  rw [hPLdef, hPHdef]
  unfold appropriateTech_PL appropriateTech_PH
  rw [Real.log_exp, Real.log_exp, Real.log_div hb.ne' (by positivity),
    Real.log_div ha.ne' (by positivity)]
  field_simp
  ring

/-- **Acemoglu, (18.22), corrected (Exercise 18.22)**, MS p. 725: aggregate output (18.16) is
`exp ∫₀¹ ln y(i) di = e^{−1}/(1−β)·[(N_L L)^{1/2} + (N_H ωH)^{1/2}]²`. -/
theorem equation_18_22 (P : appropriateTech_Pos β NL NH ω L H) :
    Real.exp (∫ i in (0 : ℝ)..1, Real.log (appropriateTech_sectorY β NL NH ω L H i)) =
      appropriateTech_output β NL NH ω L H := by
  have ha := appropriateTech_aL_pos P
  have hb := appropriateTech_bH_pos P
  have h1β : 0 < 1 - β := by linarith [P.hβ1]
  have hY : 0 < appropriateTech_output β NL NH ω L H := by
    unfold appropriateTech_output; positivity
  have hI := appropriateTech_I_mem P
  have heq : ∀ i ∈ Icc (0 : ℝ) 1, Real.log (appropriateTech_sectorY β NL NH ω L H i) =
      Real.log (appropriateTech_output β NL NH ω L H) -
        Real.log (appropriateTech_price β NL NH ω L H i) := by
    intro i hi
    have hp := appropriateTech_price_pos P i
    have he := appropriateTech_expenditure P i
    have hy : appropriateTech_sectorY β NL NH ω L H i =
        appropriateTech_output β NL NH ω L H / appropriateTech_price β NL NH ω L H i := by
      rw [← he]; field_simp
    rw [hy, Real.log_div hY.ne' hp.ne']
  have hlp : IntervalIntegrable (fun i => Real.log (appropriateTech_price β NL NH ω L H i))
      volume 0 1 :=
    (appropriateTech_logPrice_integrable P).1.trans (appropriateTech_logPrice_integrable P).2
  rw [intervalIntegral.integral_congr (g := fun i => Real.log (appropriateTech_output β NL NH ω L H)
    - Real.log (appropriateTech_price β NL NH ω L H i))
    (fun i hi => by rw [uIcc_of_le zero_le_one] at hi; exact heq i hi),
    intervalIntegral.integral_sub intervalIntegrable_const hlp, appropriateTech_numeraire P]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  exact Real.exp_log hY

end AppropriateEquilibriumFacts

end AppropriateEquilibrium

section AppropriateWages

variable {β NL NH ω L H : ℝ}

/-- `P_H^{1/β}/P_L^{1/β} = a/b`. -/
theorem appropriateTech_pow_ratio (P : appropriateTech_Pos β NL NH ω L H) :
    appropriateTech_PH β NL NH ω L H ^ (1 / β) / appropriateTech_PL β NL NH ω L H ^ (1 / β) =
      appropriateTech_aL NL L / appropriateTech_bH NH ω H := by
  have ha := appropriateTech_aL_pos P
  have hb := appropriateTech_bH_pos P
  rw [appropriateTech_PL_pow P, appropriateTech_PH_pow P]
  have : 0 < Real.exp (-1) := Real.exp_pos _
  field_simp

/-- Wages are value added per worker in every active sector (MS p. 724): for `i ≤ I`,
`β/(1−β)·p(i)^{1/β}N_L(1−i) = w_L`; for `i > I`, `β/(1−β)·p(i)^{1/β}N_H ωi = w_H`. -/
theorem appropriateTech_wages_sectors (P : appropriateTech_Pos β NL NH ω L H) (i : ℝ) :
    (i ≤ appropriateTech_I NL NH ω L H →
      β / (1 - β) * appropriateTech_price β NL NH ω L H i ^ (1 / β) * (NL * (1 - i)) =
        appropriateTech_wL β NL NH ω L H) ∧
    (appropriateTech_I NL NH ω L H < i →
      β / (1 - β) * appropriateTech_price β NL NH ω L H i ^ (1 / β) * (NH * ω * i) =
        appropriateTech_wH β NL NH ω L H) := by
  have hI := appropriateTech_I_mem P
  rw [appropriateTech_price_pow P i]
  constructor
  · intro h
    have h1i : 0 < 1 - i := by linarith
    simp only [h, ite_true]; unfold appropriateTech_wL; field_simp
  · intro h
    have hi : 0 < i := by linarith
    simp only [not_le.2 h, ite_false]; unfold appropriateTech_wH; field_simp

/-- The threshold of Proposition 18.6 computed from the equilibrium wages is the equilibrium
threshold (18.21). -/
theorem appropriateTech_wages_threshold (P : appropriateTech_Pos β NL NH ω L H) :
    appropriateTech_threshold NL NH ω (appropriateTech_wL β NL NH ω L H)
      (appropriateTech_wH β NL NH ω L H) = appropriateTech_I NL NH ω L H := by
  have ha := appropriateTech_aL_pos P
  have hb := appropriateTech_bH_pos P
  have hNL := P.hNL
  have hNH := P.hNH
  have hω := P.hω
  have hβ := P.hβ0
  have h1β : 0 < 1 - β := by linarith [P.hβ1]
  unfold appropriateTech_threshold appropriateTech_wL appropriateTech_wH appropriateTech_I
  rw [appropriateTech_PL_pow P, appropriateTech_PH_pow P]
  have : 0 < Real.exp (-1) := Real.exp_pos _
  field_simp

/-- **Acemoglu, (18.23) (Exercise 18.22)**, MS p. 725: the skill premium
`w_H/w_L = ω(N_H/N_L)^{1/2}(ωH/L)^{−1/2}`. -/
theorem equation_18_23 (P : appropriateTech_Pos β NL NH ω L H) :
    appropriateTech_wH β NL NH ω L H / appropriateTech_wL β NL NH ω L H =
      ω * (NH / NL) ^ ((1 : ℝ) / 2) * (ω * H / L) ^ (-(1 : ℝ) / 2) := by
  have ha := appropriateTech_aL_pos P
  have hb := appropriateTech_bH_pos P
  have hNL := P.hNL
  have hNH := P.hNH
  have hω := P.hω
  have hL := P.hL
  have hH := P.hH
  have hβ := P.hβ0
  have h1β : 0 < 1 - β := by linarith [P.hβ1]
  have hlhs : appropriateTech_wH β NL NH ω L H / appropriateTech_wL β NL NH ω L H =
      appropriateTech_aL NL L / appropriateTech_bH NH ω H * (NH * ω / NL) := by
    rw [← appropriateTech_pow_ratio P]
    unfold appropriateTech_wH appropriateTech_wL
    have : 0 < appropriateTech_PL β NL NH ω L H ^ (1 / β) := by
      rw [appropriateTech_PL_pow P]; positivity
    field_simp
  rw [hlhs]
  have hpos1 : 0 < appropriateTech_aL NL L / appropriateTech_bH NH ω H * (NH * ω / NL) := by
    positivity
  have hpos2 : 0 < ω * (NH / NL) ^ ((1 : ℝ) / 2) * (ω * H / L) ^ (-(1 : ℝ) / 2) := by positivity
  rw [← sq_eq_sq₀ hpos1.le hpos2.le]
  have hR : (ω * (NH / NL) ^ ((1 : ℝ) / 2) * (ω * H / L) ^ (-(1 : ℝ) / 2)) ^ 2 =
      ω ^ 2 * (NH / NL) * (ω * H / L)⁻¹ := by
    rw [mul_pow, mul_pow, ← rpow_natCast ((NH / NL) ^ ((1 : ℝ) / 2)), ← rpow_mul (by positivity),
      ← rpow_natCast ((ω * H / L) ^ (-(1 : ℝ) / 2)), ← rpow_mul (by positivity),
      show ((1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = 1 by norm_num,
      show (-(1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = -1 by norm_num, rpow_one, rpow_neg_one]
  rw [hR, mul_pow, div_pow, appropriateTech_aL_sq P, appropriateTech_bH_sq P]
  field_simp

end AppropriateWages

section AppropriateProp187

variable {β NL NH ω L H : ℝ}

/-- Profit of a monopolist owning one unskilled-labour-complementary machine:
`π_L = βP_L^{1/β}L` (MS p. 726, as in Ch 15's (15.15)). -/
noncomputable def appropriateTech_piL (β NL NH ω L H : ℝ) : ℝ :=
  β * appropriateTech_PL β NL NH ω L H ^ (1 / β) * L

/-- Profit of a skill-complementary machine: `π_H = βP_H^{1/β}ωH`. -/
noncomputable def appropriateTech_piH (β NL NH ω L H : ℝ) : ℝ :=
  β * appropriateTech_PH β NL NH ω L H ^ (1 / β) * (ω * H)

/-- `π_L` aggregates the per-sector profits: `∫₀^I β p(i)^{1/β}(1−i)l(i) di = βP_L^{1/β}L`
(the monopolist sells `p^{1/β}(1−i)l` units at markup `β`). -/
theorem appropriateTech_piL_integral (P : appropriateTech_Pos β NL NH ω L H) :
    ∫ i in (0 : ℝ)..appropriateTech_I NL NH ω L H,
        β * appropriateTech_price β NL NH ω L H i ^ (1 / β) * ((1 - i) *
          appropriateTech_labL NL NH ω L H i) = appropriateTech_piL β NL NH ω L H := by
  have hI := appropriateTech_I_mem P
  rw [intervalIntegral.integral_congr (g := fun _ => β * appropriateTech_PL β NL NH ω L H ^
    (1 / β) * L / appropriateTech_I NL NH ω L H)]
  · simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    unfold appropriateTech_piL
    have := hI.1.ne'
    field_simp
  · intro i hi
    rw [uIcc_of_le hI.1.le] at hi
    have h1i : 0 < 1 - i := by linarith [hi.2, hI.2]
    simp only [appropriateTech_price_pow P i, appropriateTech_labL, hi.2, ite_true]
    field_simp

/-- `π_H` aggregates the per-sector profits: `∫_I^1 β p(i)^{1/β} iω h(i) di = βP_H^{1/β}ωH`. -/
theorem appropriateTech_piH_integral (P : appropriateTech_Pos β NL NH ω L H) :
    ∫ i in appropriateTech_I NL NH ω L H..1,
        β * appropriateTech_price β NL NH ω L H i ^ (1 / β) * (i * ω *
          appropriateTech_labH NL NH ω L H i) = appropriateTech_piH β NL NH ω L H := by
  have hI := appropriateTech_I_mem P
  have h1I : 0 < 1 - appropriateTech_I NL NH ω L H := by linarith [hI.2]
  rw [intervalIntegral.integral_congr_ae (g := fun _ => β * appropriateTech_PH β NL NH ω L H ^
    (1 / β) * (ω * H) / (1 - appropriateTech_I NL NH ω L H))]
  · simp only [intervalIntegral.integral_const, smul_eq_mul]
    unfold appropriateTech_piH
    field_simp
  · refine Filter.Eventually.of_forall fun i hi => ?_
    rw [uIoc_of_le hI.2.le] at hi
    have hi0 : 0 < i := lt_trans hI.1 hi.1
    simp only [appropriateTech_price_pow P i, appropriateTech_labH, not_le.2 hi.1, ite_false]
    field_simp

/-- **Proposition 18.7 (Exercise 18.23)**, MS p. 726: with the lab-equipment innovation
possibilities frontier (18.24) (`η_L = η_H`), both kinds of R&D are active in steady state only if
the two machine types are equally profitable in the North, `π_L = π_H` (the hint of
Exercise 18.23), which holds iff `N_H/N_L = ωHⁿ/Lⁿ` (18.25); then `P_H/P_L = (ωHⁿ/Lⁿ)^{−β}`,
`(1 − Iⁿ)/Iⁿ = ωHⁿ/Lⁿ` and `w_H/w_L = ω`. (Global saddle-path stability is not formalised.) -/
theorem proposition_18_7 (P : appropriateTech_Pos β NL NH ω L H) :
    (appropriateTech_piL β NL NH ω L H = appropriateTech_piH β NL NH ω L H ↔
      NH / NL = ω * H / L) ∧
    (NH / NL = ω * H / L →
      appropriateTech_PH β NL NH ω L H / appropriateTech_PL β NL NH ω L H =
          (ω * H / L) ^ (-β) ∧
        (1 - appropriateTech_I NL NH ω L H) / appropriateTech_I NL NH ω L H = ω * H / L ∧
        appropriateTech_wH β NL NH ω L H / appropriateTech_wL β NL NH ω L H = ω) := by
  have ha := appropriateTech_aL_pos P
  have hb := appropriateTech_bH_pos P
  have hsa := appropriateTech_aL_sq P
  have hsb := appropriateTech_bH_sq P
  have hNL := P.hNL
  have hNH := P.hNH
  have hω := P.hω
  have hL := P.hL
  have hH := P.hH
  have hβ := P.hβ0
  have h1β : 0 < 1 - β := by linarith [P.hβ1]
  -- `b/a = ωH/L` iff the ratio holds
  have hkey : appropriateTech_bH NH ω H / appropriateTech_aL NL L = ω * H / L ↔
      NH / NL = ω * H / L := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity), div_pow, hsa, hsb]
    constructor
    · intro h; field_simp at h ⊢; nlinarith [mul_pos hω hH]
    · intro h; field_simp at h ⊢; linarith
  refine ⟨?_, fun hr => ?_⟩
  · rw [← hkey]
    unfold appropriateTech_piL appropriateTech_piH
    rw [appropriateTech_PL_pow P, appropriateTech_PH_pow P]
    have : 0 < Real.exp (-1) := Real.exp_pos _
    constructor
    · intro h; field_simp at h ⊢; nlinarith [mul_pos ha hb]
    · intro h; field_simp at h ⊢; nlinarith [mul_pos ha hb]
  · have hba := hkey.2 hr
    refine ⟨?_, ?_, ?_⟩
    · have hab' : appropriateTech_aL NL L / appropriateTech_bH NH ω H = L / (ω * H) := by
        rw [← inv_div, hba, inv_div]
      rw [appropriateTech_price_ratio P, rpow_neg (by positivity), ← inv_rpow (by positivity),
        inv_div, hab']
    · rw [appropriateTech_one_sub_I P, ← hba]; unfold appropriateTech_I; field_simp
    · have hlhs : appropriateTech_wH β NL NH ω L H / appropriateTech_wL β NL NH ω L H =
          appropriateTech_aL NL L / appropriateTech_bH NH ω H * (NH * ω / NL) := by
        rw [← appropriateTech_pow_ratio P]
        unfold appropriateTech_wH appropriateTech_wL
        have : 0 < appropriateTech_PL β NL NH ω L H ^ (1 / β) := by
          rw [appropriateTech_PL_pow P]; positivity
        field_simp
      rw [hlhs]
      have : appropriateTech_aL NL L / appropriateTech_bH NH ω H = L / (ω * H) := by
        rw [← inv_div, hba, inv_div]
      rw [this]
      have : NH = NL * (ω * H / L) := by rw [← hr]; field_simp
      rw [this]; field_simp

end AppropriateProp187

section AppropriateProp188

/-- Two-term Cauchy–Schwarz with an exact remainder:
`(√(pr) + √(qt))² + (√(pt) − √(qr))² = (p + q)(r + t)` for `p, q, r, t ≥ 0`. -/
theorem appropriateTech_cs {p q r t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    (Real.sqrt (p * r) + Real.sqrt (q * t)) ^ 2 + (Real.sqrt (p * t) - Real.sqrt (q * r)) ^ 2 =
      (p + q) * (r + t) := by
  rw [Real.sqrt_mul hp, Real.sqrt_mul hq, Real.sqrt_mul hp, Real.sqrt_mul hq]
  have h1 := Real.sq_sqrt hp
  have h2 := Real.sq_sqrt hq
  have h3 := Real.sq_sqrt hr
  have h4 := Real.sq_sqrt ht
  nlinarith [h1, h2, h3, h4]

/-- Net output (MS p. 726): `NY = Y − X`, with spending on machines `X = ψ ∫ quantities`
`= (1−β)·(1−β)Y` (machines produced at marginal cost `ψ = 1 − β`; their quantity is `(1−β)Y`). -/
noncomputable def appropriateTech_netOutput (β NL NH ω L H : ℝ) : ℝ :=
  appropriateTech_output β NL NH ω L H - (1 - β) ^ 2 * appropriateTech_output β NL NH ω L H

/-- The machine quantity in equilibrium is `(1−β)Y`: `∫₀¹ p(i)^{1/β}[N_L(1−i)l + N_H iωh] di`. -/
theorem appropriateTech_machine_quantity {β NL NH ω L H : ℝ}
    (P : appropriateTech_Pos β NL NH ω L H) :
    ∫ i in (0 : ℝ)..1, appropriateTech_price β NL NH ω L H i ^ (1 / β) *
        (NL * (1 - i) * appropriateTech_labL NL NH ω L H i +
          NH * i * ω * appropriateTech_labH NL NH ω L H i) =
      (1 - β) * appropriateTech_output β NL NH ω L H := by
  have hβ := P.hβ0
  have h1β : 0 < 1 - β := by linarith [P.hβ1]
  rw [intervalIntegral.integral_congr
    (g := fun _ => (1 - β) * appropriateTech_output β NL NH ω L H)]
  · simp
  · intro i _
    have he := appropriateTech_expenditure P i
    have hp := appropriateTech_price_pos P i
    have e : appropriateTech_price β NL NH ω L H i * appropriateTech_price β NL NH ω L H i ^
        ((1 - β) / β) = appropriateTech_price β NL NH ω L H i ^ (1 / β) := by
      have he' : (1 : ℝ) + (1 - β) / β = 1 / β := by field_simp; ring
      have hne : (1 : ℝ) + (1 - β) / β ≠ 0 := by rw [he']; positivity
      rw [← rpow_one_add' hp.le hne, he']
    rw [← he]
    unfold appropriateTech_sectorY
    simp only
    rw [← e]
    field_simp

/-- **Proposition 18.8 (1) (Exercise 18.24)**, MS p. 727: for a given total `N_L + N_H`, the
steady-state relative technology `N_H/N_L = ωHⁿ/Lⁿ` gives the unique maximum of Northern net
output (Cauchy–Schwarz). -/
theorem proposition_18_8_1 {β NL NH NL' NH' ω L H : ℝ} (P : appropriateTech_Pos β NL NH ω L H)
    (P' : appropriateTech_Pos β NL' NH' ω L H) (hsum : NL + NH = NL' + NH')
    (hstar : NH' / NL' = ω * H / L) :
    appropriateTech_netOutput β NL NH ω L H ≤ appropriateTech_netOutput β NL' NH' ω L H ∧
      (appropriateTech_netOutput β NL NH ω L H = appropriateTech_netOutput β NL' NH' ω L H ↔
        NH / NL = ω * H / L) := by
  have hβ := P.hβ0
  have h1β : 0 < 1 - β := by linarith [P.hβ1]
  have hc : 0 < 1 - (1 - β) ^ 2 := by nlinarith [P.hβ1]
  have hnet : ∀ NL NH, appropriateTech_netOutput β NL NH ω L H =
      (1 - (1 - β) ^ 2) * (Real.exp (-1) / (1 - β)) *
        (appropriateTech_aL NL L + appropriateTech_bH NH ω H) ^ 2 := by
    intro NL NH; unfold appropriateTech_netOutput appropriateTech_output; ring
  have hK : 0 < (1 - (1 - β) ^ 2) * (Real.exp (-1) / (1 - β)) := by positivity
  have hcs := appropriateTech_cs P.hNL.le P.hNH.le P.hL.le (mul_pos P.hω P.hH).le
  have hcs' := appropriateTech_cs P'.hNL.le P'.hNH.le P'.hL.le (mul_pos P.hω P.hH).le
  have heq' : Real.sqrt (NL' * (ω * H)) = Real.sqrt (NH' * L) := by
    congr 1; have := P'.hNL; have := P.hL; field_simp at hstar; linarith
  rw [heq', sub_self, zero_pow two_ne_zero, add_zero] at hcs'
  have hle : (appropriateTech_aL NL L + appropriateTech_bH NH ω H) ^ 2 ≤
      (appropriateTech_aL NL' L + appropriateTech_bH NH' ω H) ^ 2 := by
    unfold appropriateTech_aL appropriateTech_bH
    rw [hcs', ← hsum]; nlinarith [sq_nonneg (Real.sqrt (NL * (ω * H)) - Real.sqrt (NH * L))]
  refine ⟨by rw [hnet, hnet]; exact mul_le_mul_of_nonneg_left hle hK.le, ?_⟩
  rw [hnet, hnet, mul_right_inj' hK.ne']
  unfold appropriateTech_aL appropriateTech_bH
  rw [hcs', ← hsum]
  constructor
  · intro h
    have h0 : (Real.sqrt (NL * (ω * H)) - Real.sqrt (NH * L)) ^ 2 = 0 := by linarith
    have h1 : Real.sqrt (NL * (ω * H)) = Real.sqrt (NH * L) :=
      sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0)
    have h2 := congrArg (fun x => x ^ 2) h1
    rw [Real.sq_sqrt (by have := P.hNL; have := P.hω; have := P.hH; positivity),
      Real.sq_sqrt (by have := P.hNH; have := P.hL; positivity)] at h2
    have := P.hNL; have := P.hL
    field_simp; linarith
  · intro h
    have h2 : NL * (ω * H) = NH * L := by have := P.hNL; have := P.hL; field_simp at h; linarith
    rw [← hcs, h2, sub_self, zero_pow two_ne_zero, add_zero]

/-- **Proposition 18.8 (2) (Exercise 18.24)**, MS p. 727: at the steady-state technology ratio
`N_H/N_L = ωHⁿ/Lⁿ`, if the North is more skill-abundant (`Hⁿ/Lⁿ > Hˢ/Lˢ`) and `ω > 1`, then output
per effective worker and output per worker are higher in the North. -/
theorem proposition_18_8_2 {β NL NH ω Ln Hn Ls Hs : ℝ} (Pn : appropriateTech_Pos β NL NH ω Ln Hn)
    (Ps : appropriateTech_Pos β NL NH ω Ls Hs) (hω1 : 1 < ω) (hstar : NH / NL = ω * Hn / Ln)
    (hskill : Hs / Ls < Hn / Ln) :
    appropriateTech_output β NL NH ω Ls Hs / (Ls + ω * Hs) <
        appropriateTech_output β NL NH ω Ln Hn / (Ln + ω * Hn) ∧
      appropriateTech_output β NL NH ω Ls Hs / (Ls + Hs) <
        appropriateTech_output β NL NH ω Ln Hn / (Ln + Hn) := by
  have hβ := Pn.hβ0
  have h1β : 0 < 1 - β := by linarith [Pn.hβ1]
  have hNL := Pn.hNL
  have hNH := Pn.hNH
  have hω := Pn.hω
  have hLn := Pn.hL
  have hHn := Pn.hH
  have hLs := Ps.hL
  have hHs := Ps.hH
  set K := Real.exp (-1) / (1 - β) with hK
  have hKpos : 0 < K := by positivity
  have hcsn := appropriateTech_cs hNL.le hNH.le hLn.le (mul_pos hω hHn).le
  have hcss := appropriateTech_cs hNL.le hNH.le hLs.le (mul_pos hω hHs).le
  have hstar' : NL * (ω * Hn) = NH * Ln := by field_simp at hstar; linarith
  rw [hstar', sub_self, zero_pow two_ne_zero, add_zero] at hcsn
  -- the South is strictly below the bound
  have hne : NL * (ω * Hs) ≠ NH * Ls := by
    intro h
    have : Hs / Ls = Hn / Ln := by
      field_simp
      have e1 : NH = NL * (ω * Hn) / Ln := by field_simp; linarith
      rw [e1] at h
      field_simp at h
      nlinarith [mul_pos hNL hω]
    linarith
  have hgap : 0 < (Real.sqrt (NL * (ω * Hs)) - Real.sqrt (NH * Ls)) ^ 2 := by
    have hx : Real.sqrt (NL * (ω * Hs)) - Real.sqrt (NH * Ls) ≠ 0 := by
      intro h0
      apply hne
      have h1 : Real.sqrt (NL * (ω * Hs)) = Real.sqrt (NH * Ls) := by linarith
      have h2 := congrArg (fun x => x ^ 2) h1
      rwa [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h2
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hx))
  have hYn : appropriateTech_output β NL NH ω Ln Hn = K * ((NL + NH) * (Ln + ω * Hn)) := by
    unfold appropriateTech_output appropriateTech_aL appropriateTech_bH; rw [← hcsn]
  have hYs : appropriateTech_output β NL NH ω Ls Hs < K * ((NL + NH) * (Ls + ω * Hs)) := by
    unfold appropriateTech_output appropriateTech_aL appropriateTech_bH
    rw [← hcss]; nlinarith
  have heffn : appropriateTech_output β NL NH ω Ln Hn / (Ln + ω * Hn) = K * (NL + NH) := by
    rw [hYn]; field_simp
  have heffs : appropriateTech_output β NL NH ω Ls Hs / (Ls + ω * Hs) < K * (NL + NH) := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  refine ⟨by rw [heffn]; exact heffs, ?_⟩
  -- output per worker: the factor `(L + ωH)/(L + H)` is larger in the North
  have hfac : (Ls + ω * Hs) / (Ls + Hs) < (Ln + ω * Hn) / (Ln + Hn) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : Hs * Ln < Hn * Ls := by rw [div_lt_div_iff₀ hLs hLn] at hskill; linarith
    nlinarith
  have hYs0 : 0 < appropriateTech_output β NL NH ω Ls Hs := by
    unfold appropriateTech_output
    have := appropriateTech_aL_pos Ps
    have := appropriateTech_bH_pos Ps
    positivity
  have e1 : appropriateTech_output β NL NH ω Ls Hs / (Ls + Hs) =
      appropriateTech_output β NL NH ω Ls Hs / (Ls + ω * Hs) * ((Ls + ω * Hs) / (Ls + Hs)) := by
    field_simp
  have e2 : appropriateTech_output β NL NH ω Ln Hn / (Ln + Hn) =
      appropriateTech_output β NL NH ω Ln Hn / (Ln + ω * Hn) * ((Ln + ω * Hn) / (Ln + Hn)) := by
    field_simp
  rw [e1, e2, heffn]
  have hpos : 0 < appropriateTech_output β NL NH ω Ls Hs / (Ls + ω * Hs) := by positivity
  have hfpos : 0 < (Ls + ω * Hs) / (Ls + Hs) := by positivity
  calc appropriateTech_output β NL NH ω Ls Hs / (Ls + ω * Hs) * ((Ls + ω * Hs) / (Ls + Hs))
      < K * (NL + NH) * ((Ls + ω * Hs) / (Ls + Hs)) := mul_lt_mul_of_pos_right heffs hfpos
    _ < K * (NL + NH) * ((Ln + ω * Hn) / (Ln + Hn)) :=
        mul_lt_mul_of_pos_left hfac (by positivity)

end AppropriateProp188

section AppropriatePrinted

/-- **Correction: (18.22) is false as printed** (MS p. 725): the constant is `e^{−1}/(1−β)`, not
`exp(−β)`. With `β = 1/2`, `N_L = N_H = L = H = 1`, `ω = 4`, aggregate output is `18e^{−1}`, while
the printed formula gives `9e^{−1/2}` (they agree only if `e = 4`). -/
theorem equation_18_22_printed_false :
    ¬ ∀ β NL NH ω L H : ℝ, appropriateTech_Pos β NL NH ω L H →
      Real.exp (∫ i in (0 : ℝ)..1, Real.log (appropriateTech_sectorY β NL NH ω L H i)) =
        Real.exp (-β) * (appropriateTech_aL NL L + appropriateTech_bH NH ω H) ^ 2 := by
  intro h
  have P : appropriateTech_Pos (1 / 2) 1 1 4 1 1 :=
    ⟨by norm_num, by norm_num, one_pos, one_pos, by norm_num, one_pos, one_pos⟩
  have h1 := h _ _ _ _ _ _ P
  rw [equation_18_22 P] at h1
  unfold appropriateTech_output appropriateTech_aL appropriateTech_bH at h1
  rw [show (1 : ℝ) * 1 = 1 by norm_num, Real.sqrt_one,
    show (1 : ℝ) * (4 * 1) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h1
  have hx : Real.exp (-1) = Real.exp (-(1 / 2)) ^ 2 := by
    rw [sq, ← Real.exp_add]; norm_num
  rw [hx] at h1
  set x := Real.exp (-(1 / 2)) with hxdef
  have hxpos : 0 < x := Real.exp_pos _
  have hx2 : x = 1 / 2 := by
    norm_num at h1
    have : x * (2 * x - 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · linarith
  have he : Real.exp (1 / 2) * x = 1 := by rw [hxdef, ← Real.exp_add]; norm_num
  rw [hx2] at he
  have he2 : Real.exp (1 / 2) = 2 := by linarith
  have he1 : Real.exp 1 = 4 := by
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add, he2]; norm_num
  have := Real.exp_one_lt_d9
  rw [he1] at this
  norm_num at this

end AppropriatePrinted

section AppropriateExercises

/-- The world free-entry gap of Exercise 18.25 for one country, in `s = (N_H/N_L)^{1/2}`,
`x = L^{1/2}`, `z = (ωH)^{1/2}`: `f(s) = (sx − z)(sz + x)`. -/
def appropriateTech_worldGap (x z s : ℝ) : ℝ := (s * x - z) * (s * z + x)

/-- **Exercise 18.25 (1), profits** (MS p. 748): in a country, the profit difference between an
unskilled- and a skill-complementary machine sold there is `βe^{−1}f(s)/s`, so with a world market
for technologies the steady state requires `∑_j f_j(s) = 0`. -/
theorem exercise_18_25_gap {β NL NH ω L H : ℝ} (P : appropriateTech_Pos β NL NH ω L H) :
    appropriateTech_piL β NL NH ω L H - appropriateTech_piH β NL NH ω L H =
      β * Real.exp (-1) * appropriateTech_worldGap (Real.sqrt L) (Real.sqrt (ω * H))
        (Real.sqrt (NH / NL)) / Real.sqrt (NH / NL) := by
  have hNL := P.hNL
  have hNH := P.hNH
  have hω := P.hω
  have hL := P.hL
  have hH := P.hH
  unfold appropriateTech_piL appropriateTech_piH
  rw [appropriateTech_PL_pow P, appropriateTech_PH_pow P]
  unfold appropriateTech_aL appropriateTech_bH appropriateTech_worldGap
  rw [Real.sqrt_mul hNL.le, Real.sqrt_mul hNH.le, Real.sqrt_div hNH.le]
  have hu : 0 < Real.sqrt NL := Real.sqrt_pos.2 hNL
  have hv : 0 < Real.sqrt NH := Real.sqrt_pos.2 hNH
  have hx : 0 < Real.sqrt L := Real.sqrt_pos.2 hL
  have hz : 0 < Real.sqrt (ω * H) := Real.sqrt_pos.2 (mul_pos hω hH)
  have hx2 : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL.le
  have hz2 : Real.sqrt (ω * H) ^ 2 = ω * H := Real.sq_sqrt (mul_pos hω hH).le
  generalize Real.sqrt NL = u at *
  generalize Real.sqrt NH = v at *
  generalize Real.sqrt L = x at *
  generalize Real.sqrt (ω * H) = z at *
  rw [← hx2, ← hz2]
  have : 0 < Real.exp (-1) := Real.exp_pos _
  field_simp
  ring

/-- **Exercise 18.25 (1)** (MS p. 748): with a world market for technologies (North and South), the
steady state `fₙ(s) + f_s(s) = 0` has a unique solution `s > 0`, and it lies strictly between the
two countries' own ratios `z_s/x_s < s < zₙ/xₙ`, i.e. `ωHˢ/Lˢ < N_H/N_L < ωHⁿ/Lⁿ`. -/
theorem exercise_18_25_1 {xn zn xs zs : ℝ} (hxn : 0 < xn) (hzn : 0 < zn) (hxs : 0 < xs)
    (hzs : 0 < zs) (hskill : zs / xs < zn / xn) :
    ∃ s, 0 < s ∧ appropriateTech_worldGap xn zn s + appropriateTech_worldGap xs zs s = 0 ∧
      zs / xs < s ∧ s < zn / xn ∧
      ∀ s', 0 < s' → appropriateTech_worldGap xn zn s' + appropriateTech_worldGap xs zs s' = 0 →
        s' = s := by
  set q : ℝ → ℝ := fun s => appropriateTech_worldGap xn zn s + appropriateTech_worldGap xs zs s
    with hq
  have hcont : Continuous q := by simp only [hq, appropriateTech_worldGap]; fun_prop
  have hlo : q (zs / xs) < 0 := by
    simp only [hq, appropriateTech_worldGap]
    have h1 : zs / xs * xs - zs = 0 := by field_simp; ring
    have h2 : zs / xs * xn - zn < 0 := by
      have := (div_lt_div_iff₀ hxs hxn).1 hskill
      rw [div_mul_eq_mul_div, div_sub' hxs.ne', div_neg_iff]; right; constructor <;> nlinarith
    rw [h1, zero_mul, add_zero]
    exact mul_neg_of_neg_of_pos h2 (by positivity)
  have hhi : 0 < q (zn / xn) := by
    simp only [hq, appropriateTech_worldGap]
    have h1 : zn / xn * xn - zn = 0 := by field_simp; ring
    have h2 : 0 < zn / xn * xs - zs := by
      have := (div_lt_div_iff₀ hxs hxn).1 hskill
      rw [div_mul_eq_mul_div, div_sub' hxn.ne', lt_div_iff₀ hxn]; nlinarith
    rw [h1, zero_mul, zero_add]
    exact mul_pos h2 (by positivity)
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Ioo hskill.le hcont.continuousOn ⟨hlo, hhi⟩
  have hspos : 0 < s := lt_trans (by positivity) hs.1
  refine ⟨s, hspos, hs0, hs.1, hs.2, fun s' hs' h' => ?_⟩
  simp only [hq, appropriateTech_worldGap] at hs0
  simp only [appropriateTech_worldGap] at h'
  by_contra hne
  have hA : 0 < xn * zn + xs * zs := by positivity
  have key : (s' - s) * ((xn * zn + xs * zs) * (s' + s) + (xn ^ 2 - zn ^ 2 + xs ^ 2 - zs ^ 2)) =
      0 := by linear_combination h' - hs0
  rcases mul_eq_zero.1 key with h0 | h0
  · exact hne (by linarith)
  · have : (xn * zn + xs * zs) * (s' * s + 1) = 0 := by linear_combination s * h0 - hs0
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · nlinarith [mul_pos hs' hspos]

/-- Output in terms of `s = (N_H/N_L)^{1/2}` and total technology `N_L + N_H`:
`Y = e^{−1}/(1−β)·(N_L + N_H)(L^{1/2} + s(ωH)^{1/2})²/(1 + s²)`. -/
theorem appropriateTech_output_ratio {β NL NH ω L H : ℝ} (P : appropriateTech_Pos β NL NH ω L H) :
    appropriateTech_output β NL NH ω L H = Real.exp (-1) / (1 - β) * (NL + NH) *
      ((Real.sqrt L + Real.sqrt (NH / NL) * Real.sqrt (ω * H)) ^ 2 /
        (1 + Real.sqrt (NH / NL) ^ 2)) := by
  have hNL := P.hNL
  have hNH := P.hNH
  have h1β : 0 < 1 - β := by linarith [P.hβ1]
  unfold appropriateTech_output appropriateTech_aL appropriateTech_bH
  rw [Real.sqrt_mul hNL.le, Real.sqrt_mul hNH.le, Real.sqrt_div hNH.le]
  have hu : 0 < Real.sqrt NL := Real.sqrt_pos.2 hNL
  have hu2 : Real.sqrt NL ^ 2 = NL := Real.sq_sqrt hNL.le
  have hv2 : Real.sqrt NH ^ 2 = NH := Real.sq_sqrt hNH.le
  generalize Real.sqrt NL = u at *
  generalize Real.sqrt NH = v at *
  rw [← hu2, ← hv2]
  field_simp

/-- `(x + sz)²/(1 + s²) = x² + z² − (sx − z)²/(1 + s²)`. -/
theorem appropriateTech_phi_identity (x z s : ℝ) :
    (x + s * z) ^ 2 / (1 + s ^ 2) = x ^ 2 + z ^ 2 - (s * x - z) ^ 2 / (1 + s ^ 2) := by
  have : 0 < 1 + s ^ 2 := by positivity
  field_simp; ring

/-- The loss `(sx − z)²/(1 + s²)` is strictly increasing in `s` above `z/x`:
`(s₂x−z)²(1+s₁²) − (s₁x−z)²(1+s₂²) = (s₂−s₁)[(s₁x−z)(x+s₂z) + (s₂x−z)(x+s₁z)]`. -/
theorem appropriateTech_loss_strictMono {x z s1 s2 : ℝ} (hx : 0 < x) (hz : 0 < z)
    (h1 : z / x ≤ s1) (h12 : s1 < s2) :
    (s1 * x - z) ^ 2 / (1 + s1 ^ 2) < (s2 * x - z) ^ 2 / (1 + s2 ^ 2) := by
  have hs1 : 0 ≤ s1 * x - z := by rw [div_le_iff₀ hx] at h1; linarith
  have hs2 : 0 < s2 * x - z := by nlinarith
  have hs1p : 0 < s1 := lt_of_lt_of_le (by positivity) h1
  have hs2p : 0 < s2 := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have e : (s2 * x - z) ^ 2 * (1 + s1 ^ 2) - (s1 * x - z) ^ 2 * (1 + s2 ^ 2) =
      (s2 - s1) * ((s1 * x - z) * (x + s2 * z) + (s2 * x - z) * (x + s1 * z)) := by ring
  have hpos : 0 < (s2 - s1) * ((s1 * x - z) * (x + s2 * z) + (s2 * x - z) * (x + s1 * z)) := by
    apply mul_pos (by linarith)
    have : 0 ≤ (s1 * x - z) * (x + s2 * z) := mul_nonneg hs1 (by positivity)
    have : 0 < (s2 * x - z) * (x + s1 * z) := mul_pos hs2 (by positivity)
    linarith
  linarith

/-- **Exercise 18.25 (2)** (MS p. 748): with intellectual property rights enforced in the South, the
equilibrium technology `s_w ∈ (z_s/x_s, zₙ/xₙ)` is less skill-biased than the North-designed
`zₙ/xₙ`. For a given total technology, output per unit `(x + sz)²/(1 + s²)` (the factor of
`appropriateTech_output_ratio`) is then strictly higher in the South and strictly lower in the North
than under the North-only market: the North–South income gap narrows. -/
theorem exercise_18_25_2 {xn zn xs zs sw : ℝ} (hxn : 0 < xn) (hxs : 0 < xs)
    (hzs : 0 < zs) (hlo : zs / xs < sw) (hhi : sw < zn / xn) :
    (xs + zn / xn * zs) ^ 2 / (1 + (zn / xn) ^ 2) < (xs + sw * zs) ^ 2 / (1 + sw ^ 2) ∧
      (xn + sw * zn) ^ 2 / (1 + sw ^ 2) < (xn + zn / xn * zn) ^ 2 / (1 + (zn / xn) ^ 2) := by
  rw [appropriateTech_phi_identity, appropriateTech_phi_identity xs zs sw,
    appropriateTech_phi_identity xn zn sw, appropriateTech_phi_identity xn zn (zn / xn)]
  constructor
  · have := appropriateTech_loss_strictMono hxs hzs hlo.le hhi
    linarith
  · have h0 : zn / xn * xn - zn = 0 := by field_simp; ring
    rw [h0]
    have hsw : 0 < sw := lt_trans (by positivity) hlo
    have hne : sw * xn - zn < 0 := by
      have := (lt_div_iff₀ hxn).1 hhi; linarith
    have : 0 < (sw * xn - zn) ^ 2 / (1 + sw ^ 2) := by
      apply div_pos (by nlinarith) (by positivity)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero]
    linarith

/-- **Exercise 18.26 (1)** (MS p. 748), from Ch 15's (15.27) (`equation_15_27`) with `η_L = η_H` and
the Northern factor supplies (new technologies are sold only in the North): the steady-state
relative technology is `N_H/N_L = γ^ε (Hⁿ/Lⁿ)^{σ−1}`. -/
theorem exercise_18_26_1 {γ ε σ NL NH Ln Hn : ℝ} (hγ : 0 < γ) (hσ0 : 0 < σ) (hNL : 0 < NL)
    (hNH : 0 < NH) (hLn : 0 < Ln) (hHn : 0 < Hn) :
    1 * (γ ^ (ε / σ) * (NH / NL) ^ (-σ⁻¹) * (Hn / Ln) ^ ((σ - 1) / σ)) = 1 ↔
      NH / NL = Acemoglu.DirectedTechnicalChange.bgpTechRatio 1 γ ε σ Ln Hn :=
  Acemoglu.DirectedTechnicalChange.equation_15_27 one_pos hγ hσ0 hNL hNH hLn hHn

/-- **Exercise 18.26 (2)** (MS p. 748): at `σ = 2` the CES steady state is linear in `Hⁿ/Lⁿ`,
`N_H/N_L = γ^ε Hⁿ/Lⁿ`, the form of (18.25) with `γ^ε` in the role of `ω`, and the exponents of the
relative-wage formula (15.19), `(σ−1)/σ` and `−1/σ`, are the `1/2` and `−1/2` of (18.23). -/
theorem exercise_18_26_2 {γ ε Ln Hn : ℝ} :
    Acemoglu.DirectedTechnicalChange.bgpTechRatio 1 γ ε 2 Ln Hn = γ ^ ε * (Hn / Ln) ∧
      ((2 : ℝ) - 1) / 2 = 1 / 2 ∧ -(2 : ℝ)⁻¹ = -1 / 2 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  unfold Acemoglu.DirectedTechnicalChange.bgpTechRatio
  norm_num

end AppropriateExercises

end Acemoglu.TechnologyDiffusion

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Contracting institutions and technology adoption (Acemoglu, §§18.5.1–18.5.3)

The Acemoglu–Antràs–Helpman model of MS pp. 728–739: a firm chooses a technology `N` (a range of
inputs, each from its own supplier), suppliers invest in a unit measure of activities, and only a
fraction `μ` of the activities is contractible.

* Generic tools: the strict maximum of `c x^p − d x` at its first-order point
  (`aah_power_strict_max`, `aah_power_foc_point`); existence, uniqueness and monotonicity of the
  root of `D N^e = Γ'(N) + w₀` for `e < 0` (`aah_root_existsUnique`, `aah_root_lt_of_const_lt`); the
  strict global maximum of `K N^q − Γ(N) − w₀N` (`aah_reduced_strict_max`).
* The restrictions (i)–(ii) on `Γ` (`aah_GammaRestrictions`), a concrete instance
  (`aah_GammaRestrictions_quadratic`), the fact that (ii) is automatic when `β(κ+1) ≤ 1`
  (`aah_restriction_ii_of_le`), and **the impossibility of (i)–(ii) when `β(κ+1) > 1` with
  `w₀ > 0`** (`aah_GammaRestrictions_impossible`).
* Revenue (18.27) (`equation_18_27`); (18.32) with equal investments is `A^{1−β}N^{β(κ+1)}x^β` for
  every `α` (`equation_18_35`); output `N^{κ+1}x` and productivity (18.38) (`equation_18_38`);
  binding participation turns (18.33) into (18.35) (`equation_18_34`).
* Complete contracts: (18.35)–(18.37), Proposition 18.9 under `β(κ+1) < 1` (`proposition_18_9`,
  `proposition_18_9_A`, `proposition_18_9_alpha`), and a counterexample to its existence claim at
  `β(κ+1) = 1` (`proposition_18_9_printed_false`); Exercise 18.27.
* Incomplete contracts: (18.43)–(18.47) (`equation_18_45`, `equation_18_46`, `equation_18_47`,
  `equation_18_44_mono_alpha`, `equation_18_44_anti_beta`, comparative statics of `x̄ₙ`), the firm's
  problem (18.41)/(18.48) (`equation_18_41`), Proposition 18.11 with (18.49)–(18.52)
  (`proposition_18_11`, comparative statics in `A`, `μ`, `α`; `∂Ñ/∂α > 0` fails at `μ = 1`:
  `proposition_18_11_printed_false`), and Proposition 18.12
  (`proposition_18_12`); Exercises 18.28–18.29, and 18.30 (2) (`exercise_18_30_2`).
-/

namespace Acemoglu.TechnologyDiffusion

open Real Set Filter Topology

section AAHTools

/-- The strict maximum of `x ↦ c x^p − d x` (`0 < p < 1`) at any point `xs > 0` with
`c p xs^{p−1} = d` (first-order condition): weighted AM–GM in the form of Bernoulli's inequality.
Used for every inner maximisation of Acemoglu, §18.5. -/
theorem aah_power_strict_max {c d p xs x : ℝ} (hc : 0 < c) (hp0 : 0 < p) (hp1 : p < 1)
    (hxs : 0 < xs) (hfoc : c * p * xs ^ (p - 1) = d) (hx : 0 ≤ x) (hne : x ≠ xs) :
    c * x ^ p - d * x < c * xs ^ p - d * xs := by
  have hq : 0 ≤ x / xs := div_nonneg hx hxs.le
  have hs : -1 ≤ x / xs - 1 := by linarith
  have hs' : x / xs - 1 ≠ 0 := by
    intro h
    apply hne
    have : x / xs = 1 := by linarith
    rwa [div_eq_one_iff_eq hxs.ne'] at this
  have hb := rpow_one_add_lt_one_add_mul_self hs hs' hp0 hp1
  rw [add_sub_cancel, div_rpow hx hxs.le] at hb
  have hxsp : 0 < xs ^ p := rpow_pos_of_pos hxs p
  have hrel : xs ^ (p - 1) * xs = xs ^ p := by
    rw [← rpow_add_one hxs.ne', sub_add_cancel]
  rw [div_lt_iff₀ hxsp] at hb
  have h1 : c * x ^ p < c * ((1 + p * (x / xs - 1)) * xs ^ p) := mul_lt_mul_of_pos_left hb hc
  have e : c * ((1 + p * (x / xs - 1)) * xs ^ p) = c * xs ^ p + d * (x - xs) := by
    rw [← hfoc, ← hrel]; field_simp
  linarith

/-- The weak form of `aah_power_strict_max`. -/
theorem aah_power_max {c d p xs x : ℝ} (hc : 0 < c) (hp0 : 0 < p) (hp1 : p < 1)
    (hxs : 0 < xs) (hfoc : c * p * xs ^ (p - 1) = d) (hx : 0 ≤ x) :
    c * x ^ p - d * x ≤ c * xs ^ p - d * xs := by
  rcases eq_or_ne x xs with h | h
  · rw [h]
  · exact (aah_power_strict_max hc hp0 hp1 hxs hfoc hx h).le

/-- The first-order point of `c x^p − d x` exists: `xs = (cp/d)^{1/(1−p)}`. -/
theorem aah_power_foc_point {c d p : ℝ} (hc : 0 < c) (hd : 0 < d) (hp1 : p < 1)
    (hp0 : 0 < p) : c * p * ((c * p / d) ^ (1 / (1 - p))) ^ (p - 1) = d := by
  have hq : 0 < c * p / d := by positivity
  have h1p : 1 - p ≠ 0 := by linarith
  rw [← rpow_mul hq.le]
  have : 1 / (1 - p) * (p - 1) = -1 := by field_simp; ring
  rw [this, rpow_neg_one]
  field_simp

/-- A function with positive derivative on `(0, ∞)` is strictly increasing there (used for
`Γ'` with `Γ'' > 0`). -/
theorem aah_strictMonoOn_of_deriv {G G' : ℝ → ℝ}
    (h : ∀ N, 0 < N → HasDerivAt G (G' N) N ∧ 0 < G' N) : StrictMonoOn G (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · exact fun N hN => (h N hN).1.continuousAt.continuousWithinAt
  · intro N hN
    rw [interior_Ioi] at hN
    rw [(h N hN).1.deriv]
    exact (h N hN).2

/-- The equation `D N^e = G(N)` (the form of (18.36) and (18.49)) has exactly one positive root
when `D > 0`, `e < 0` and `G` is continuous, strictly increasing and bounded below by `w₀ > 0`. -/
theorem aah_root_existsUnique {D e w0 : ℝ} {G : ℝ → ℝ} (hD : 0 < D) (he : e < 0) (hw0 : 0 < w0)
    (hG : ContinuousOn G (Ioi 0)) (hmono : StrictMonoOn G (Ioi 0))
    (hlow : ∀ N, 0 < N → w0 < G N) : ∃! N, 0 < N ∧ D * N ^ e = G N := by
  have hG1 : 0 < G 1 := hw0.trans (hlow 1 one_pos)
  set t1 := (G 1 / D) ^ (1 / e) with ht1
  set t2 := (w0 / D) ^ (1 / e) with ht2
  have ht1p : 0 < t1 := by positivity
  have ht2p : 0 < t2 := by positivity
  have hne : e ≠ 0 := he.ne
  have ht1e : D * t1 ^ e = G 1 := by
    rw [ht1, ← rpow_mul (by positivity), one_div_mul_cancel hne, rpow_one]; field_simp
  have ht2e : D * t2 ^ e = w0 := by
    rw [ht2, ← rpow_mul (by positivity), one_div_mul_cancel hne, rpow_one]; field_simp
  set lo := min 1 (t1 / 2)
  set hi := max 1 (2 * t2)
  have hlo : 0 < lo := lt_min one_pos (by positivity)
  have hlo1 : lo ≤ 1 := min_le_left _ _
  have hlot : lo < t1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hhi1 : 1 ≤ hi := le_max_left _ _
  have hhit : t2 < hi := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hhi : 0 < hi := by linarith
  have hφlo : 0 ≤ D * lo ^ e - G lo := by
    have h1 : t1 ^ e < lo ^ e := rpow_lt_rpow_of_neg hlo hlot he
    have h2 : G lo ≤ G 1 := hmono.monotoneOn hlo (mem_Ioi.2 one_pos) hlo1
    nlinarith
  have hφhi : D * hi ^ e - G hi ≤ 0 := by
    have h1 : hi ^ e < t2 ^ e := rpow_lt_rpow_of_neg ht2p hhit he
    have h2 := hlow hi hhi
    nlinarith
  have hcont : ContinuousOn (fun N => D * N ^ e - G N) (Icc lo hi) := by
    have hsub : Icc lo hi ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le hlo hx.1
    apply ContinuousOn.sub
    · exact continuousOn_const.mul
        (continuousOn_id.rpow_const fun x hx => Or.inl (hsub hx).ne')
    · exact hG.mono hsub
  have hlohi : lo ≤ hi := hlo1.trans hhi1
  obtain ⟨N, hN, hN0⟩ := intermediate_value_Icc' hlohi hcont ⟨hφhi, hφlo⟩
  have hNpos : 0 < N := lt_of_lt_of_le hlo hN.1
  refine ⟨N, ⟨hNpos, by simp only at hN0; linarith⟩, ?_⟩
  rintro M ⟨hM, hMe⟩
  by_contra hMN
  rcases lt_or_gt_of_ne hMN with h | h
  · have h1 : N ^ e < M ^ e := rpow_lt_rpow_of_neg hM h he
    have h2 : G M < G N := hmono hM hNpos h
    simp only at hN0
    nlinarith
  · have h1 : M ^ e < N ^ e := rpow_lt_rpow_of_neg hNpos h he
    have h2 : G N < G M := hmono hNpos hM h
    simp only at hN0
    nlinarith

/-- Uniqueness alone, for roots of `D N^e = G(N)` with `e < 0` and `G` increasing. -/
theorem aah_root_unique {D e : ℝ} {G : ℝ → ℝ} (hD : 0 < D) (he : e < 0)
    (hmono : StrictMonoOn G (Ioi 0)) {N M : ℝ} (hN : 0 < N) (hM : 0 < M)
    (hNe : D * N ^ e = G N) (hMe : D * M ^ e = G M) : N = M := by
  by_contra hMN
  rcases lt_or_gt_of_ne hMN with h | h
  · have h1 : M ^ e < N ^ e := rpow_lt_rpow_of_neg hN h he
    have h2 : G N < G M := hmono hN hM h
    nlinarith
  · have h1 : N ^ e < M ^ e := rpow_lt_rpow_of_neg hM h he
    have h2 : G M < G N := hmono hM hN h
    nlinarith

/-- Monotone comparative statics of the root: a larger constant `D` gives a larger root (the
argument behind `∂N*/∂A > 0`, `∂Ñ/∂μ > 0`, `∂Ñ/∂α > 0` and `Ñ < N*`). -/
theorem aah_root_lt_of_const_lt {D1 D2 e : ℝ} {G : ℝ → ℝ} (hD1 : 0 < D1) (he : e < 0)
    (hmono : StrictMonoOn G (Ioi 0)) (hD : D1 < D2) {N1 N2 : ℝ} (hN1 : 0 < N1) (hN2 : 0 < N2)
    (h1 : D1 * N1 ^ e = G N1) (h2 : D2 * N2 ^ e = G N2) : N1 < N2 := by
  by_contra hle
  replace hle := not_lt.mp hle
  have hp : 0 < N2 ^ e := rpow_pos_of_pos hN2 e
  have hx : N1 ^ e ≤ N2 ^ e := rpow_le_rpow_of_nonpos hN2 hle he.le
  have hG : G N2 ≤ G N1 := hmono.monotoneOn hN2 hN1 hle
  nlinarith

/-- The strict global maximum on `(0, ∞)` of the reduced profit `K N^q − Γ(N) − w₀N`
(`0 < q < 1`, `Γ'` increasing) at the root of `K q N^{q−1} = Γ'(N) + w₀`; mean value theorem. -/
theorem aah_reduced_strict_max {K q w0 Ns : ℝ} {Γ Γ' : ℝ → ℝ} (hK : 0 < K) (hq0 : 0 < q)
    (hq1 : q < 1) (hΓ : ∀ N, 0 < N → HasDerivAt Γ (Γ' N) N) (hmono : StrictMonoOn Γ' (Ioi 0))
    (hNs : 0 < Ns) (hroot : K * q * Ns ^ (q - 1) = Γ' Ns + w0) {N : ℝ} (hN : 0 < N)
    (hne : N ≠ Ns) : K * N ^ q - Γ N - w0 * N < K * Ns ^ q - Γ Ns - w0 * Ns := by
  set V : ℝ → ℝ := fun N => K * N ^ q - Γ N - w0 * N with hV
  set V' : ℝ → ℝ := fun N => K * (q * N ^ (q - 1)) - Γ' N - w0 * 1 with hV'
  have hder : ∀ x, 0 < x → HasDerivAt V (V' x) x := fun x hx =>
    (((hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul K).sub (hΓ x hx)).sub
      ((hasDerivAt_id x).const_mul w0)
  have hcont : ∀ a b, 0 < a → ContinuousOn V (Icc a b) := fun a b ha x hx =>
    (hder x (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
  have hq : q - 1 < 0 := by linarith
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope V V' h (hcont N Ns hN)
      (fun x hx => hder x (hN.trans hx.1))
    have hcpos : 0 < c := hN.trans hc.1
    have h1 : Ns ^ (q - 1) < c ^ (q - 1) := rpow_lt_rpow_of_neg hcpos hc.2 hq
    have h2 : Γ' c < Γ' Ns := hmono hcpos hNs hc.2
    have hpos : 0 < V' c := by
      simp only [hV']; nlinarith [mul_lt_mul_of_pos_left h1 (mul_pos hK hq0)]
    rw [eq_div_iff (by linarith)] at hcs
    have : 0 < V Ns - V N := by nlinarith
    simp only [hV] at this
    linarith
  · obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope V V' h (hcont Ns N hNs)
      (fun x hx => hder x (hNs.trans hx.1))
    have hcpos : 0 < c := hNs.trans hc.1
    have h1 : c ^ (q - 1) < Ns ^ (q - 1) := rpow_lt_rpow_of_neg hNs hc.1 hq
    have h2 : Γ' Ns < Γ' c := hmono hNs hcpos hc.1
    have hneg : V' c < 0 := by
      simp only [hV']; nlinarith [mul_lt_mul_of_pos_left h1 (mul_pos hK hq0)]
    rw [eq_div_iff (by linarith)] at hcs
    have : V N - V Ns < 0 := by nlinarith
    simp only [hV] at this
    linarith

end AAHTools

section AAHGamma

/-- Acemoglu, restrictions (i)–(ii) on the technology-adoption cost `Γ`, MS pp. 729–730. `Γ'` and
`Γ''` are the first and second derivatives, given as functions. (i): for `N > 0`, `Γ` is twice
continuously differentiable with `Γ' > 0`, `Γ'' > 0`; (ii): for `N > 0`,
`N Γ''(N)/(Γ'(N) + w₀) > (β(κ+1) − 1)/(1 − β)`. -/
def aah_GammaRestrictions (β κ w0 : ℝ) (Γ Γ' Γ'' : ℝ → ℝ) : Prop :=
  (∀ N, 0 < N → HasDerivAt Γ (Γ' N) N ∧ HasDerivAt Γ' (Γ'' N) N ∧ ContinuousAt Γ'' N ∧
    0 < Γ' N ∧ 0 < Γ'' N) ∧
  ∀ N, 0 < N → (β * (κ + 1) - 1) / (1 - β) < N * Γ'' N / (Γ' N + w0)

/-- Restriction (ii) is automatic when `β(κ+1) ≤ 1` (its right-hand side is then `≤ 0`). -/
theorem aah_restriction_ii_of_le {β κ w0 : ℝ} {Γ Γ' Γ'' : ℝ → ℝ} (hβ1 : β < 1) (hw0 : 0 ≤ w0)
    (hβκ : β * (κ + 1) ≤ 1)
    (hi : ∀ N, 0 < N → HasDerivAt Γ (Γ' N) N ∧ HasDerivAt Γ' (Γ'' N) N ∧ ContinuousAt Γ'' N ∧
      0 < Γ' N ∧ 0 < Γ'' N) :
    aah_GammaRestrictions β κ w0 Γ Γ' Γ'' := by
  refine ⟨hi, fun N hN => ?_⟩
  obtain ⟨-, -, -, h4, h5⟩ := hi N hN
  have h1 : (β * (κ + 1) - 1) / (1 - β) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by linarith)
  have h2 : 0 < N * Γ'' N / (Γ' N + w0) := by positivity
  linarith

/-- Non-vacuity: `Γ(N) = cN²/2` satisfies (i)–(ii) whenever `β(κ+1) ≤ 1` and `w₀ ≥ 0`. -/
theorem aah_GammaRestrictions_quadratic {β κ w0 c : ℝ} (hβ1 : β < 1) (hw0 : 0 ≤ w0)
    (hβκ : β * (κ + 1) ≤ 1) (hc : 0 < c) :
    aah_GammaRestrictions β κ w0 (fun N => c * N ^ 2 / 2) (fun N => c * N) (fun _ => c) := by
  refine aah_restriction_ii_of_le hβ1 hw0 hβκ fun N hN =>
    ⟨?_, ?_, continuousAt_const, by positivity, hc⟩
  · have := ((hasDerivAt_pow 2 N).const_mul c).div_const 2
    convert this using 1; push_cast; ring
  · simpa using (hasDerivAt_id N).const_mul c

/-- **Correction (MS p. 730).** If `β(κ+1) > 1` and `w₀ > 0`, no `Γ` satisfies restrictions
(i)–(ii):
(ii) makes `log(Γ'(N) + w₀) − e log N` strictly increasing (`e = (β(κ+1)−1)/(1−β) > 0`), which
forces `Γ'(N) + w₀ < w₀` for small `N`, contradicting `Γ' > 0`. So Propositions 18.9 and 18.11
(stated under these restrictions) concern only `β(κ+1) ≤ 1`, and the `β(κ+1) > 1` case discussed on
MS p. 736 is an empty parameter set. -/
theorem aah_GammaRestrictions_impossible {β κ w0 : ℝ} {Γ Γ' Γ'' : ℝ → ℝ} (hβ1 : β < 1)
    (hw0 : 0 < w0) (hβκ : 1 < β * (κ + 1)) : ¬ aah_GammaRestrictions β κ w0 Γ Γ' Γ'' := by
  rintro ⟨hi, hii⟩
  set e := (β * (κ + 1) - 1) / (1 - β) with he
  have hepos : 0 < e := div_pos (by linarith) (by linarith)
  set φ : ℝ → ℝ := fun N => Real.log (Γ' N + w0) - e * Real.log N with hφdef
  have hφ : StrictMonoOn φ (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    · intro N hN
      have hN' : (0 : ℝ) < N := hN
      obtain ⟨-, h2, -, h4, -⟩ := hi N hN'
      exact (((h2.continuousAt.add continuousAt_const).log
        (ne_of_gt (show 0 < Γ' N + w0 by linarith))).sub
        (continuousAt_const.mul (continuousAt_log hN'.ne'))).continuousWithinAt
    · intro N hN
      rw [interior_Ioi] at hN
      have hN' : (0 : ℝ) < N := hN
      obtain ⟨-, h2, -, h4, -⟩ := hi N hN'
      have hd : HasDerivAt φ (Γ'' N / (Γ' N + w0) - e * N⁻¹) N :=
        ((h2.add_const w0).log (by linarith)).sub ((hasDerivAt_log hN'.ne').const_mul e)
      rw [hd.deriv]
      have h := hii N hN'
      rw [lt_div_iff₀ (by linarith)] at h
      rw [sub_pos, ← div_eq_mul_inv, div_lt_div_iff₀ hN' (by linarith)]
      linarith
  obtain ⟨-, -, -, h14, -⟩ := hi 1 one_pos
  have hlog1 : Real.log w0 < Real.log (Γ' 1 + w0) := Real.log_lt_log hw0 (by linarith)
  set N0 := Real.exp ((Real.log w0 - Real.log (Γ' 1 + w0)) / e)
  have hN0 : 0 < N0 := Real.exp_pos _
  have hN01 : N0 < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (div_neg_of_neg_of_pos (by linarith) hepos)
  have hlt := hφ hN0 (mem_Ioi.2 one_pos) hN01
  simp only [hφdef, Real.log_one, mul_zero, sub_zero, N0, Real.log_exp] at hlt
  rw [mul_div_cancel₀ _ hepos.ne'] at hlt
  obtain ⟨-, -, -, h04, -⟩ := hi N0 hN0
  have : Real.log w0 < Real.log (Γ' N0 + w0) := Real.log_lt_log hw0 (by linarith)
  linarith

end AAHGamma

section AAHComplete

/-- Acemoglu, (18.32) with symmetric investments `x(i, j) = x` (MS p. 730): the revenue
`A^{1−β}N^{β(κ+1−1/α)}[∫₀^N (exp ∫₀¹ ln x di)^α dj]^{β/α}` equals `A^{1−β}N^{β(κ+1)}x^β` for every
`α`; this is the revenue in (18.35). -/
theorem equation_18_35 {A β κ α N x : ℝ} (hα : 0 < α) (hN : 0 < N) (hx : 0 < x) :
    A ^ (1 - β) * N ^ (β * (κ + 1 - 1 / α)) *
        (∫ _ in (0 : ℝ)..N, (Real.exp (∫ _ in (0 : ℝ)..1, Real.log x)) ^ α) ^ (β / α) =
      A ^ (1 - β) * N ^ (β * (κ + 1)) * x ^ β := by
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul, Real.exp_log hx]
  rw [mul_rpow hN.le (by positivity), ← rpow_mul hx.le]
  have h1 : N ^ (β * (κ + 1 - 1 / α)) * N ^ (β / α) = N ^ (β * (κ + 1)) := by
    rw [← rpow_add hN]; congr 1; field_simp; ring
  have h2 : α * (β / α) = β := by field_simp
  rw [h2, ← h1]; ring

/-- Acemoglu, (18.38) (MS p. 731): with symmetric investments output (18.28) is `N^{κ+1}x`, so
productivity, output per unit of input `N x`, is `N^κ`. -/
theorem equation_18_38 {κ α N x : ℝ} (hα : 0 < α) (hN : 0 < N) (hx : 0 < x) :
    N ^ (κ + 1 - 1 / α) * (∫ _ in (0 : ℝ)..N, x ^ α) ^ (1 / α) = N ^ (κ + 1) * x ∧
      N ^ (κ + 1) * x / (N * x) = N ^ κ := by
  constructor
  · simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [mul_rpow hN.le (by positivity), ← rpow_mul hx.le, mul_one_div_cancel hα.ne', rpow_one,
      ← mul_assoc, ← rpow_add hN]
    congr 2; ring
  · rw [rpow_add hN, rpow_one]; field_simp

/-- Acemoglu, (18.35), MS p. 731: the firm's profit under complete contracts. -/
noncomputable def aah_completeProfit (A β κ ψ w0 : ℝ) (Γ : ℝ → ℝ) (N x : ℝ) : ℝ :=
  A ^ (1 - β) * N ^ (β * (κ + 1)) * x ^ β - ψ * N * x - Γ N - w0 * N

/-- The constant `Aκβ^{1/(1−β)}ψ^{−β/(1−β)}` of (18.36). -/
noncomputable def aah_completeConst (A β κ ψ : ℝ) : ℝ :=
  A * κ * β ^ (1 / (1 - β)) * ψ ^ (-β / (1 - β))

/-- Acemoglu, the left-hand side of (18.36), MS p. 731:
`N^{(β(κ+1)−1)/(1−β)} A κ β^{1/(1−β)} ψ^{−β/(1−β)}`. -/
noncomputable def aah_completeLHS (A β κ ψ N : ℝ) : ℝ :=
  N ^ ((β * (κ + 1) - 1) / (1 - β)) * A * κ * β ^ (1 / (1 - β)) * ψ ^ (-β / (1 - β))

theorem aah_completeLHS_eq (A β κ ψ N : ℝ) :
    aah_completeLHS A β κ ψ N = aah_completeConst A β κ ψ * N ^ ((β * (κ + 1) - 1) / (1 - β)) := by
  unfold aah_completeLHS aah_completeConst; ring

theorem aah_completeConst_pos {A β κ ψ : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hκ : 0 < κ)
    (hψ : 0 < ψ) : 0 < aah_completeConst A β κ ψ := by
  unfold aah_completeConst; positivity

/-- The optimal investment for a given `N` under complete contracts,
`x̂(N) = (βA^{1−β}N^{β(κ+1)−1}/ψ)^{1/(1−β)}`. -/
noncomputable def aah_xhat (A β κ ψ N : ℝ) : ℝ :=
  (β * A ^ (1 - β) * N ^ (β * (κ + 1) - 1) / ψ) ^ (1 / (1 - β))

theorem aah_xhat_pos {A β κ ψ N : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hψ : 0 < ψ) (hN : 0 < N) :
    0 < aah_xhat A β κ ψ N := by
  unfold aah_xhat; positivity

/-- The first-order condition in `x` of (18.35): `βA^{1−β}N^{β(κ+1)}x̂^{β−1} = ψN`. -/
theorem aah_xhat_foc {A β κ ψ N : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1) (hψ : 0 < ψ)
    (hN : 0 < N) :
    A ^ (1 - β) * N ^ (β * (κ + 1)) * β * aah_xhat A β κ ψ N ^ (β - 1) = ψ * N := by
  have h := aah_power_foc_point (c := A ^ (1 - β) * N ^ (β * (κ + 1))) (d := ψ * N)
    (by positivity) (by positivity) hβ1 hβ0
  have e : A ^ (1 - β) * N ^ (β * (κ + 1)) * β / (ψ * N) =
      β * A ^ (1 - β) * N ^ (β * (κ + 1) - 1) / ψ := by
    rw [rpow_sub_one hN.ne']; field_simp
  rw [e] at h
  exact h

/-- Acemoglu, (18.36)–(18.37) at a given `N`: `κψx̂(N)` equals the left-hand side of (18.36). -/
theorem aah_xhat_eq {A β κ ψ N : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1) (hκ : 0 < κ)
    (hψ : 0 < ψ) (hN : 0 < N) : κ * ψ * aah_xhat A β κ ψ N = aah_completeLHS A β κ ψ N := by
  have h1β : 1 - β ≠ 0 := by linarith
  have hx := aah_xhat_pos (κ := κ) hA hβ0 hψ hN
  have hL : 0 < aah_completeLHS A β κ ψ N := by unfold aah_completeLHS; positivity
  apply Real.log_injOn_pos (mem_Ioi.2 (by positivity)) (mem_Ioi.2 hL)
  unfold aah_completeLHS aah_xhat
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hA, Real.log_rpow hN, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hN, Real.log_rpow hβ0,
    Real.log_rpow hψ]
  field_simp
  ring

/-- The value of the inner maximisation: `Π(N, x̂(N)) = K N^q − Γ(N) − w₀N` with
`q = βκ/(1−β)` and `K = (1−β)D/(βκ)`, `D` the constant of (18.36). -/
theorem aah_complete_value {A β κ ψ w0 N : ℝ} {Γ : ℝ → ℝ} (hA : 0 < A) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hκ : 0 < κ) (hψ : 0 < ψ) (hN : 0 < N) :
    aah_completeProfit A β κ ψ w0 Γ N (aah_xhat A β κ ψ N) =
      (1 - β) * aah_completeConst A β κ ψ / (β * κ) * N ^ (β * κ / (1 - β)) - Γ N - w0 * N := by
  have hx := aah_xhat_pos (κ := κ) hA hβ0 hψ hN
  have hfoc := aah_xhat_foc (κ := κ) hA hβ0 hβ1 hψ hN
  have heq := aah_xhat_eq hA hβ0 hβ1 hκ hψ hN
  rw [aah_completeLHS_eq] at heq
  have h1β : 1 - β ≠ 0 := by linarith
  have hxb : aah_xhat A β κ ψ N ^ β =
      aah_xhat A β κ ψ N ^ (β - 1) * aah_xhat A β κ ψ N := by
    rw [← rpow_add_one hx.ne', sub_add_cancel]
  have hNq : N ^ (β * κ / (1 - β)) = N * N ^ ((β * (κ + 1) - 1) / (1 - β)) := by
    rw [← rpow_one_add' hN.le]
    · congr 1; field_simp; ring
    · rw [show (1 : ℝ) + (β * (κ + 1) - 1) / (1 - β) = β * κ / (1 - β) by field_simp; ring]
      positivity
  unfold aah_completeProfit
  rw [hxb, hNq]
  have key : A ^ (1 - β) * N ^ (β * (κ + 1)) * aah_xhat A β κ ψ N ^ (β - 1) = ψ * N / β := by
    rw [eq_div_iff hβ0.ne', ← hfoc]; ring
  have key2 : aah_completeConst A β κ ψ * N ^ ((β * (κ + 1) - 1) / (1 - β)) =
      κ * ψ * aah_xhat A β κ ψ N := heq.symm
  calc A ^ (1 - β) * N ^ (β * (κ + 1)) *
          (aah_xhat A β κ ψ N ^ (β - 1) * aah_xhat A β κ ψ N) -
        ψ * N * aah_xhat A β κ ψ N - Γ N - w0 * N
      = (ψ * N / β) * aah_xhat A β κ ψ N - ψ * N * aah_xhat A β κ ψ N - Γ N - w0 * N := by
        rw [← key]; ring
    _ = (1 - β) / (β * κ) * N * (κ * ψ * aah_xhat A β κ ψ N) - Γ N - w0 * N := by
        field_simp
    _ = _ := by rw [← key2]; ring

/-- **Proposition 18.9 (corrected; Exercise 18.27)**, MS p. 731. Under `β(κ+1) < 1` (which the
restrictions on `Γ` need, see `aah_GammaRestrictions_impossible`), there is a unique `N* > 0`
solving (18.36); with `x* = (Γ'(N*) + w₀)/(κψ)` (18.37), `(N*, x*)` is the unique maximiser of the
complete-contracts profit (18.35) over `N > 0`, `x ≥ 0`. -/
theorem proposition_18_9 {A β κ ψ w0 : ℝ} {Γ Γ' Γ'' : ℝ → ℝ} (hA : 0 < A) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hκ : 0 < κ) (hψ : 0 < ψ) (hw0 : 0 < w0) (hβκ : β * (κ + 1) < 1)
    (hΓ : aah_GammaRestrictions β κ w0 Γ Γ' Γ'') :
    ∃ Ns xs : ℝ, 0 < Ns ∧ 0 < xs ∧ aah_completeLHS A β κ ψ Ns = Γ' Ns + w0 ∧
      xs = (Γ' Ns + w0) / (κ * ψ) ∧
      (∀ N, 0 < N → aah_completeLHS A β κ ψ N = Γ' N + w0 → N = Ns) ∧
      ∀ N x, 0 < N → 0 ≤ x → (N, x) ≠ (Ns, xs) →
        aah_completeProfit A β κ ψ w0 Γ N x < aah_completeProfit A β κ ψ w0 Γ Ns xs := by
  obtain ⟨hi, -⟩ := hΓ
  have h1β : 0 < 1 - β := by linarith
  set e := (β * (κ + 1) - 1) / (1 - β) with he
  have hen : e < 0 := div_neg_of_neg_of_pos (by linarith) h1β
  have hmono : StrictMonoOn Γ' (Ioi 0) :=
    aah_strictMonoOn_of_deriv fun N hN => ⟨(hi N hN).2.1, (hi N hN).2.2.2.2⟩
  have hGmono : StrictMonoOn (fun N => Γ' N + w0) (Ioi 0) :=
    fun a ha b hb hab => by simpa using hmono ha hb hab
  have hGcont : ContinuousOn (fun N => Γ' N + w0) (Ioi 0) := fun N hN =>
    ((hi N hN).2.1.continuousAt.add continuousAt_const).continuousWithinAt
  have hD := aah_completeConst_pos hA hβ0 hκ hψ
  obtain ⟨Ns, ⟨hNs, hroot⟩, huniq⟩ := aah_root_existsUnique hD hen hw0 hGcont hGmono
    (fun N hN => by have := (hi N hN).2.2.2.1; linarith)
  have hrootL : aah_completeLHS A β κ ψ Ns = Γ' Ns + w0 := by rw [aah_completeLHS_eq]; exact hroot
  have hxs : aah_xhat A β κ ψ Ns = (Γ' Ns + w0) / (κ * ψ) := by
    rw [eq_div_iff (by positivity), ← hrootL, ← aah_xhat_eq hA hβ0 hβ1 hκ hψ hNs]; ring
  have hΓ'pos := (hi Ns hNs).2.2.2.1
  refine ⟨Ns, (Γ' Ns + w0) / (κ * ψ), hNs, by positivity, hrootL, rfl, ?_, ?_⟩
  · intro N hN hNe
    rw [aah_completeLHS_eq] at hNe
    exact huniq N ⟨hN, hNe⟩
  · intro N x hN hx hne
    -- inner step
    have hinner : ∀ x', 0 ≤ x' → x' ≠ aah_xhat A β κ ψ N →
        aah_completeProfit A β κ ψ w0 Γ N x' <
          aah_completeProfit A β κ ψ w0 Γ N (aah_xhat A β κ ψ N) := by
      intro x' hx' hne'
      have := aah_power_strict_max (c := A ^ (1 - β) * N ^ (β * (κ + 1))) (d := ψ * N)
        (by positivity) hβ0 hβ1 (aah_xhat_pos hA hβ0 hψ hN) (aah_xhat_foc hA hβ0 hβ1 hψ hN) hx'
        hne'
      unfold aah_completeProfit
      linarith
    have hinner_le : aah_completeProfit A β κ ψ w0 Γ N x ≤
        aah_completeProfit A β κ ψ w0 Γ N (aah_xhat A β κ ψ N) := by
      rcases eq_or_ne x (aah_xhat A β κ ψ N) with h | h
      · rw [h]
      · exact (hinner x hx h).le
    have hq0 : 0 < β * κ / (1 - β) := by positivity
    have hq1 : β * κ / (1 - β) < 1 := by rw [div_lt_one h1β]; linarith
    have hK : 0 < (1 - β) * aah_completeConst A β κ ψ / (β * κ) := by positivity
    have hKq : (1 - β) * aah_completeConst A β κ ψ / (β * κ) * (β * κ / (1 - β)) *
        Ns ^ (β * κ / (1 - β) - 1) = Γ' Ns + w0 := by
      rw [← hroot]
      have : β * κ / (1 - β) - 1 = e := by rw [he]; field_simp; ring
      rw [this]; field_simp
    have hval : aah_completeProfit A β κ ψ w0 Γ Ns ((Γ' Ns + w0) / (κ * ψ)) =
        (1 - β) * aah_completeConst A β κ ψ / (β * κ) * Ns ^ (β * κ / (1 - β)) - Γ Ns -
          w0 * Ns := by
      rw [← hxs, aah_complete_value hA hβ0 hβ1 hκ hψ hNs]
    rcases eq_or_ne N Ns with hNN | hNN
    · subst hNN
      have hxne : x ≠ aah_xhat A β κ ψ N := by
        intro h; apply hne; rw [h, hxs]
      rw [← hxs]
      exact hinner x hx hxne
    · have hred := aah_reduced_strict_max hK hq0 hq1 (fun N hN => (hi N hN).1) hmono hNs hKq hN
        hNN
      rw [hval]
      rw [aah_complete_value hA hβ0 hβ1 hκ hψ hN] at hinner_le
      linarith

/-- **Proposition 18.9, `∂N*/∂A > 0` and `∂x*/∂A > 0`** (MS p. 731), as strict monotone
comparative statics of the roots of (18.36) (and of (18.37)). -/
theorem proposition_18_9_A {A1 A2 β κ ψ w0 : ℝ} {Γ Γ' Γ'' : ℝ → ℝ} (hA1 : 0 < A1)
    (hA : A1 < A2) (hβ0 : 0 < β) (hβ1 : β < 1) (hκ : 0 < κ) (hψ : 0 < ψ)
    (hβκ : β * (κ + 1) < 1) (hΓ : aah_GammaRestrictions β κ w0 Γ Γ' Γ'') {N1 N2 : ℝ}
    (hN1 : 0 < N1) (hN2 : 0 < N2) (h1 : aah_completeLHS A1 β κ ψ N1 = Γ' N1 + w0)
    (h2 : aah_completeLHS A2 β κ ψ N2 = Γ' N2 + w0) :
    N1 < N2 ∧ (Γ' N1 + w0) / (κ * ψ) < (Γ' N2 + w0) / (κ * ψ) := by
  obtain ⟨hi, -⟩ := hΓ
  have hmono : StrictMonoOn Γ' (Ioi 0) :=
    aah_strictMonoOn_of_deriv fun N hN => ⟨(hi N hN).2.1, (hi N hN).2.2.2.2⟩
  have hGmono : StrictMonoOn (fun N => Γ' N + w0) (Ioi 0) :=
    fun a ha b hb hab => by simpa using hmono ha hb hab
  have hen : (β * (κ + 1) - 1) / (1 - β) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hD : aah_completeConst A1 β κ ψ < aah_completeConst A2 β κ ψ := by
    unfold aah_completeConst
    have : 0 < κ * β ^ (1 / (1 - β)) * ψ ^ (-β / (1 - β)) := by positivity
    nlinarith
  rw [aah_completeLHS_eq] at h1 h2
  have hN := aah_root_lt_of_const_lt (aah_completeConst_pos hA1 hβ0 hκ hψ) hen hGmono hD hN1 hN2
    h1 h2
  refine ⟨hN, ?_⟩
  have := hmono hN1 hN2 hN
  apply div_lt_div_of_pos_right _ (by positivity)
  linarith

/-- **Proposition 18.9, `∂N*/∂α = ∂x*/∂α = 0`** (MS p. 731): the revenue (18.32) under symmetric
investments, hence the whole problem (18.35), is the same for every `α`. -/
theorem proposition_18_9_alpha {A β κ α1 α2 N x : ℝ} (hα1 : 0 < α1) (hα2 : 0 < α2)
    (hN : 0 < N) (hx : 0 < x) :
    A ^ (1 - β) * N ^ (β * (κ + 1 - 1 / α1)) *
        (∫ _ in (0 : ℝ)..N, (Real.exp (∫ _ in (0 : ℝ)..1, Real.log x)) ^ α1) ^ (β / α1) =
      A ^ (1 - β) * N ^ (β * (κ + 1 - 1 / α2)) *
        (∫ _ in (0 : ℝ)..N, (Real.exp (∫ _ in (0 : ℝ)..1, Real.log x)) ^ α2) ^ (β / α2) := by
  rw [equation_18_35 hα1 hN hx, equation_18_35 hα2 hN hx]

/-- **Correction: Proposition 18.9 is false as printed when `β(κ+1) = 1`** (MS p. 731). With
`β = 1/2`, `κ = 1`, `ψ = A = w₀ = 1` and `Γ(N) = N²/2`, the restrictions (i)–(ii) hold, but (18.36)
has no positive root (its left-hand side is the constant `1/4 < w₀`), and the profit (18.35) has no
maximiser: every `(N, x)` is beaten by `(N/2, 1/4)`. -/
theorem proposition_18_9_printed_false :
    aah_GammaRestrictions (1 / 2) 1 1 (fun N => 1 * N ^ 2 / 2) (fun N => 1 * N) (fun _ => 1) ∧
    (∀ N, 0 < N → aah_completeLHS 1 (1 / 2) 1 1 N ≠ 1 * N + 1) ∧
    ∀ N x, 0 < N → 0 ≤ x → ∃ N' x', 0 < N' ∧ 0 ≤ x' ∧
      aah_completeProfit 1 (1 / 2) 1 1 1 (fun N => 1 * N ^ 2 / 2) N x <
        aah_completeProfit 1 (1 / 2) 1 1 1 (fun N => 1 * N ^ 2 / 2) N' x' := by
  refine ⟨aah_GammaRestrictions_quadratic (by norm_num) (by norm_num) (by norm_num) one_pos,
    ?_, ?_⟩
  · intro N hN
    unfold aah_completeLHS
    rw [show ((1 : ℝ) / 2 * (1 + 1) - 1) / (1 - 1 / 2) = 0 by norm_num,
      show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num, rpow_zero, rpow_two, one_rpow]
    intro h; nlinarith
  · intro N x hN hx
    refine ⟨N / 2, 1 / 4, by positivity, by norm_num, ?_⟩
    unfold aah_completeProfit
    have hs : x ^ ((1 : ℝ) / 2) = Real.sqrt x := (Real.sqrt_eq_rpow x).symm
    have hs4 : ((1 : ℝ) / 4) ^ ((1 : ℝ) / 2) = 1 / 2 := by
      rw [← Real.sqrt_eq_rpow, show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hs, hs4, show (1 : ℝ) / 2 * (1 + 1) = 1 by norm_num, rpow_one, rpow_one, one_rpow]
    have hsx := Real.sq_sqrt hx
    have hsq : Real.sqrt x - x ≤ 1 / 4 := by nlinarith [sq_nonneg (Real.sqrt x - 1 / 2)]
    nlinarith

end AAHComplete

section AAHIncomplete

/-- Acemoglu, (18.44), MS p. 734: the firm's bargaining power `γ = α/(α+β)`. -/
noncomputable def aah_gamma (α β : ℝ) : ℝ := α / (α + β)

/-- The composite `α(1 − γ) = αβ/(α+β)` of (18.47)–(18.52). -/
noncomputable def aah_a (α β : ℝ) : ℝ := α * (1 - aah_gamma α β)

theorem aah_a_eq {α β : ℝ} (h : 0 < α + β) : aah_a α β = α * β / (α + β) := by
  unfold aah_a aah_gamma; field_simp; ring

theorem aah_a_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : 0 < aah_a α β := by
  rw [aah_a_eq (by linarith)]; positivity

/-- `α(1 − γ) < β` (MS p. 738, used for (18.52)). -/
theorem aah_a_lt_beta {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : aah_a α β < β := by
  rw [aah_a_eq (by linarith), div_lt_iff₀ (by linarith)]; nlinarith

/-- `α(1 − γ) = αβ/(α+β)` is strictly increasing in `α` (MS p. 736). -/
theorem aah_a_strictMono {β : ℝ} (hβ : 0 < β) : StrictMonoOn (fun α => aah_a α β) (Ioi 0) := by
  intro α1 h1 α2 h2 h
  have h1' : (0 : ℝ) < α1 := h1
  have h2' : (0 : ℝ) < α2 := h2
  simp only
  rw [aah_a_eq (by linarith), aah_a_eq (by linarith), div_lt_div_iff₀ (by linarith)
    (by linarith)]
  nlinarith [mul_lt_mul_of_pos_right h (mul_pos hβ hβ)]

/-- Acemoglu, MS p. 735: the firm's bargaining power `γ` is increasing in `α`. -/
theorem equation_18_44_mono_alpha {β : ℝ} (hβ : 0 < β) :
    StrictMonoOn (fun α => aah_gamma α β) (Ioi 0) := by
  intro α1 h1 α2 h2 h
  have h1' : (0 : ℝ) < α1 := h1
  simp only [aah_gamma]
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Acemoglu, MS p. 735: the firm's bargaining power `γ` is decreasing in `β`. -/
theorem equation_18_44_anti_beta {α : ℝ} (hα : 0 < α) :
    StrictAntiOn (fun β => aah_gamma α β) (Ioi 0) := by
  intro β1 h1 β2 h2 h
  have h1' : (0 : ℝ) < β1 := h1
  simp only [aah_gamma]
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Acemoglu, (18.43), MS p. 734: the asymptotic Shapley value of supplier `j` who invests `xj` in
each noncontractible activity while the others invest `xm` (`μ` contractible, `xc` in each). -/
noncomputable def aah_supplierShapley (A β κ α μ N xc xm xj : ℝ) : ℝ :=
  (1 - aah_gamma α β) * A ^ (1 - β) * (xj / xm) ^ ((1 - μ) * α) * xc ^ (β * μ) *
    xm ^ (β * (1 - μ)) * N ^ (β * (κ + 1) - 1)

/-- Acemoglu, MS p. 733: revenue `A^{1−β}(N^{κ+1}x_c^μ x_n^{1−μ})^β` in a symmetric outcome. -/
noncomputable def aah_revenue (A β κ μ N xc xn : ℝ) : ℝ :=
  A ^ (1 - β) * (N ^ (κ + 1) * (xc ^ μ * xn ^ (1 - μ))) ^ β

theorem aah_revenue_eq {A β κ μ N xc xn : ℝ} (hN : 0 < N) (hxc : 0 < xc) (hxn : 0 < xn) :
    aah_revenue A β κ μ N xc xn =
      A ^ (1 - β) * N ^ (β * (κ + 1)) * xc ^ (β * μ) * xn ^ (β * (1 - μ)) := by
  unfold aah_revenue
  rw [mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by positivity),
    ← rpow_mul hN.le, ← rpow_mul hxc.le, ← rpow_mul hxn.le]
  ring_nf

theorem aah_revenue_pos {A β κ μ N xc xn : ℝ} (hA : 0 < A) (hN : 0 < N) (hxc : 0 < xc)
    (hxn : 0 < xn) : 0 < aah_revenue A β κ μ N xc xn := by
  unfold aah_revenue; positivity

/-- Acemoglu, (18.45), MS p. 735: with symmetric investments the supplier's Shapley value is
`(1−γ)A^{1−β}x_c^{βμ}x_n^{β(1−μ)}N^{β(κ+1)−1} = (1−γ)R/N`. -/
theorem equation_18_45 {A β κ α μ N xc xn : ℝ} (hN : 0 < N) (hxc : 0 < xc) (hxn : 0 < xn) :
    aah_supplierShapley A β κ α μ N xc xn xn =
        (1 - aah_gamma α β) * A ^ (1 - β) * xc ^ (β * μ) * xn ^ (β * (1 - μ)) *
          N ^ (β * (κ + 1) - 1) ∧
      aah_supplierShapley A β κ α μ N xc xn xn =
        (1 - aah_gamma α β) * aah_revenue A β κ μ N xc xn / N := by
  have h1 : aah_supplierShapley A β κ α μ N xc xn xn =
      (1 - aah_gamma α β) * A ^ (1 - β) * xc ^ (β * μ) * xn ^ (β * (1 - μ)) *
        N ^ (β * (κ + 1) - 1) := by
    unfold aah_supplierShapley; rw [div_self hxn.ne', one_rpow]; ring
  refine ⟨h1, ?_⟩
  rw [h1, aah_revenue_eq hN hxc hxn, rpow_sub_one hN.ne']
  field_simp

/-- Acemoglu, (18.46), MS p. 735: the firm's Shapley value, the residual `R − N s_x`, is `γR`. -/
theorem equation_18_46 {A β κ α μ N xc xn : ℝ} (hN : 0 < N) (hxc : 0 < xc) (hxn : 0 < xn) :
    aah_revenue A β κ μ N xc xn - N * aah_supplierShapley A β κ α μ N xc xn xn =
      aah_gamma α β * aah_revenue A β κ μ N xc xn := by
  rw [(equation_18_45 hN hxc hxn).2]; field_simp; ring

/-- Acemoglu, (18.47), MS p. 736: the symmetric noncontractible investment
`x̄ₙ(N, x_c) = [α(1−γ)ψ^{−1}x_c^{βμ}A^{1−β}N^{β(κ+1)−1}]^{1/(1−β(1−μ))}`. -/
noncomputable def aah_xbar (A β κ ψ α μ N xc : ℝ) : ℝ :=
  (aah_a α β * ψ⁻¹ * xc ^ (β * μ) * A ^ (1 - β) * N ^ (β * (κ + 1) - 1)) ^
    (1 / (1 - β * (1 - μ)))

theorem aah_xbar_pos {A β κ ψ α μ N xc : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hψ : 0 < ψ)
    (hα : 0 < α) (hN : 0 < N) (hxc : 0 < xc) : 0 < aah_xbar A β κ ψ α μ N xc := by
  unfold aah_xbar; have := aah_a_pos hα hβ0; positivity

/-- The fixed-point form of (18.47): the supplier's first-order condition at `x_n(j) = x_n`,
`α(1−γ)A^{1−β}x_c^{βμ}x_n^{β(1−μ)}N^{β(κ+1)−1} = ψ x_n`, holds iff `x_n = x̄ₙ(N, x_c)`. -/
theorem aah_foc_iff_xbar {A β κ ψ α μ N xc xn : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hψ : 0 < ψ) (hα : 0 < α) (hμ0 : 0 ≤ μ) (hN : 0 < N) (hxc : 0 < xc) (hxn : 0 < xn) :
    aah_a α β * (A ^ (1 - β) * xc ^ (β * μ) * xn ^ (β * (1 - μ)) * N ^ (β * (κ + 1) - 1)) =
        ψ * xn ↔ xn = aah_xbar A β κ ψ α μ N xc := by
  have ha := aah_a_pos hα hβ0
  have hk : 0 < 1 - β * (1 - μ) := by nlinarith
  set Y := aah_a α β * ψ⁻¹ * xc ^ (β * μ) * A ^ (1 - β) * N ^ (β * (κ + 1) - 1) with hYdef
  have hY : 0 < Y := by positivity
  have hlogY : Real.log Y = Real.log (aah_a α β) - Real.log ψ + β * μ * Real.log xc +
      (1 - β) * Real.log A + (β * (κ + 1) - 1) * Real.log N := by
    rw [hYdef, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_rpow hxc,
      Real.log_rpow hA, Real.log_rpow hN]
    ring
  have hlogL : Real.log (aah_a α β * (A ^ (1 - β) * xc ^ (β * μ) * xn ^ (β * (1 - μ)) *
      N ^ (β * (κ + 1) - 1))) = Real.log (aah_a α β) + (1 - β) * Real.log A +
        β * μ * Real.log xc + β * (1 - μ) * Real.log xn + (β * (κ + 1) - 1) * Real.log N := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_rpow hxc, Real.log_rpow hA,
      Real.log_rpow hN, Real.log_rpow hxn]
    ring
  have hxb : 0 < aah_xbar A β κ ψ α μ N xc := aah_xbar_pos hA hβ0 hψ hα hN hxc
  have hlogxb : Real.log (aah_xbar A β κ ψ α μ N xc) = Real.log Y / (1 - β * (1 - μ)) := by
    unfold aah_xbar; rw [← hYdef, Real.log_rpow hY]; ring
  constructor
  · intro h
    apply Real.log_injOn_pos (mem_Ioi.2 hxn) (mem_Ioi.2 hxb)
    have h2 := congrArg Real.log h
    rw [hlogL, Real.log_mul hψ.ne' hxn.ne'] at h2
    rw [hlogxb, hlogY, eq_div_iff hk.ne']
    linear_combination (-1 : ℝ) * h2
  · intro h
    apply Real.log_injOn_pos (mem_Ioi.2 (by positivity)) (mem_Ioi.2 (by positivity))
    have h2 := congrArg Real.log h
    rw [hlogxb, hlogY, eq_div_iff hk.ne'] at h2
    rw [hlogL, Real.log_mul hψ.ne' hxn.ne']
    linear_combination (-1 : ℝ) * h2

/-- **Acemoglu, (18.47)** (MS p. 736), the incentive-compatibility fixed point (18.39): for
`0 ≤ μ < 1`, `x_n > 0` maximises supplier `j`'s payoff `s̄ₓ[N, x_c, x_n, x_n(j)] − (1−μ)ψx_n(j)`
over `x_n(j) ≥ 0` (all others investing `x_n`) iff `x_n = x̄ₙ(N, x_c)`. -/
theorem equation_18_47 {A β κ ψ α μ N xc xn : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hψ : 0 < ψ) (hα0 : 0 < α) (hα1 : α < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hN : 0 < N)
    (hxc : 0 < xc) (hxn : 0 < xn) :
    (∀ xj, 0 ≤ xj → aah_supplierShapley A β κ α μ N xc xn xj - (1 - μ) * ψ * xj ≤
        aah_supplierShapley A β κ α μ N xc xn xn - (1 - μ) * ψ * xn) ↔
      xn = aah_xbar A β κ ψ α μ N xc := by
  have h1μ : 0 < 1 - μ := by linarith
  set p := (1 - μ) * α with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := by nlinarith
  have hg : 0 < 1 - aah_gamma α β := by
    unfold aah_gamma; rw [sub_pos, div_lt_one (by linarith)]; linarith
  set K := A ^ (1 - β) * xc ^ (β * μ) * xn ^ (β * (1 - μ)) * N ^ (β * (κ + 1) - 1) with hK
  have hKpos : 0 < K := by positivity
  set c := (1 - aah_gamma α β) * K / xn ^ p with hc
  have hcpos : 0 < c := by positivity
  set d := (1 - μ) * ψ with hd
  have hdpos : 0 < d := by positivity
  have hobj : ∀ xj, 0 ≤ xj → aah_supplierShapley A β κ α μ N xc xn xj - (1 - μ) * ψ * xj =
      c * xj ^ p - d * xj := by
    intro xj hxj
    unfold aah_supplierShapley
    rw [div_rpow hxj hxn.le, hc, hK, hd]
    ring
  have hfoc : c * p * xn ^ (p - 1) = d ↔
      aah_a α β * K = ψ * xn := by
    have e : c * p * xn ^ (p - 1) = (1 - μ) * (aah_a α β * K) / xn := by
      rw [rpow_sub_one hxn.ne', hc, hp]; unfold aah_a; field_simp
    rw [e, div_eq_iff hxn.ne', hd, mul_assoc]
    exact mul_right_inj' h1μ.ne'
  rw [← aah_foc_iff_xbar hA hβ0 hβ1 hψ hα0 hμ0 hN hxc hxn, ← hK, ← hfoc]
  constructor
  · intro hmax
    set xs := (c * p / d) ^ (1 / (1 - p)) with hxs
    have hxspos : 0 < xs := by positivity
    have hfs := aah_power_foc_point hcpos hdpos hp1 hp0
    rw [← hxs] at hfs
    by_contra hne
    have hne' : xn ≠ xs := fun h => hne (by rw [h]; exact hfs)
    have hlt := aah_power_strict_max hcpos hp0 hp1 hxspos hfs hxn.le hne'
    have hle := hmax xs hxspos.le
    rw [hobj xs hxspos.le, hobj xn hxn.le] at hle
    linarith
  · intro hf xj hxj
    rw [hobj xj hxj, hobj xn hxn.le]
    exact aah_power_max hcpos hp0 hp1 hxn hf hxj

/-- Acemoglu, MS p. 736: `x̄ₙ` is increasing in `x_c` (for `μ > 0`): contractible and
noncontractible investments are complements. -/
theorem aah_xbar_strictMono_xc {A β κ ψ α μ N : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hψ : 0 < ψ) (hα : 0 < α) (hμ0 : 0 < μ) (hN : 0 < N) :
    StrictMonoOn (fun xc => aah_xbar A β κ ψ α μ N xc) (Ioi 0) := by
  intro x1 h1 x2 h2 h
  have h1' : (0 : ℝ) < x1 := h1
  have ha := aah_a_pos hα hβ0
  have hk : 0 < 1 / (1 - β * (1 - μ)) := by
    have : 0 < 1 - β * (1 - μ) := by nlinarith
    positivity
  unfold aah_xbar
  apply rpow_lt_rpow (by positivity) _ hk
  have := rpow_lt_rpow h1'.le h (by positivity : 0 < β * μ)
  have hpos : 0 < aah_a α β * ψ⁻¹ := by positivity
  have hpos2 : 0 < A ^ (1 - β) * N ^ (β * (κ + 1) - 1) := by positivity
  have := mul_lt_mul_of_pos_left this hpos
  nlinarith

/-- Acemoglu, MS p. 736: `x̄ₙ` is increasing in `α` (because `α(1−γ)` is). -/
theorem aah_xbar_strictMono_alpha {A β κ ψ μ N xc : ℝ} (hA : 0 < A) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hψ : 0 < ψ) (hμ0 : 0 ≤ μ) (hN : 0 < N) (hxc : 0 < xc) :
    StrictMonoOn (fun α => aah_xbar A β κ ψ α μ N xc) (Ioi 0) := by
  intro α1 h1 α2 h2 h
  have h1' : (0 : ℝ) < α1 := h1
  have hk : 0 < 1 / (1 - β * (1 - μ)) := by
    have : 0 < 1 - β * (1 - μ) := by nlinarith
    positivity
  have ha1 := aah_a_pos h1' hβ0
  have hlt := aah_a_strictMono hβ0 h1 h2 h
  unfold aah_xbar
  apply rpow_lt_rpow (by positivity) _ hk
  have hpos : 0 < ψ⁻¹ * xc ^ (β * μ) * A ^ (1 - β) * N ^ (β * (κ + 1) - 1) := by positivity
  simp only at hlt
  nlinarith

/-- Acemoglu, MS p. 736: `x̄ₙ` is decreasing in `N` when `β(κ+1) < 1`. -/
theorem aah_xbar_strictAnti_N {A β κ ψ α μ xc : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hψ : 0 < ψ) (hα : 0 < α) (hμ0 : 0 ≤ μ) (hxc : 0 < xc) (hβκ : β * (κ + 1) < 1) :
    StrictAntiOn (fun N => aah_xbar A β κ ψ α μ N xc) (Ioi 0) := by
  intro N1 h1 N2 h2 h
  have h1' : (0 : ℝ) < N1 := h1
  have h2' : (0 : ℝ) < N2 := h2
  have ha := aah_a_pos hα hβ0
  have hk : 0 < 1 / (1 - β * (1 - μ)) := by
    have : 0 < 1 - β * (1 - μ) := by nlinarith
    positivity
  unfold aah_xbar
  apply rpow_lt_rpow (by positivity) _ hk
  have := rpow_lt_rpow_of_neg h1' h (by linarith : β * (κ + 1) - 1 < 0)
  have hpos : 0 < aah_a α β * ψ⁻¹ * xc ^ (β * μ) * A ^ (1 - β) := by positivity
  nlinarith

/-- Acemoglu, MS p. 736: `x̄ₙ` is increasing in `N` when `β(κ+1) > 1` (as a function; in
equilibrium this case is excluded, see `aah_GammaRestrictions_impossible`). -/
theorem aah_xbar_strictMono_N {A β κ ψ α μ xc : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hψ : 0 < ψ) (hα : 0 < α) (hμ0 : 0 ≤ μ) (hxc : 0 < xc) (hβκ : 1 < β * (κ + 1)) :
    StrictMonoOn (fun N => aah_xbar A β κ ψ α μ N xc) (Ioi 0) := by
  intro N1 h1 N2 h2 h
  have h1' : (0 : ℝ) < N1 := h1
  have ha := aah_a_pos hα hβ0
  have hk : 0 < 1 / (1 - β * (1 - μ)) := by
    have : 0 < 1 - β * (1 - μ) := by nlinarith
    positivity
  unfold aah_xbar
  apply rpow_lt_rpow (by positivity) _ hk
  have := rpow_lt_rpow h1'.le h (by linarith : 0 < β * (κ + 1) - 1)
  have hpos : 0 < aah_a α β * ψ⁻¹ * xc ^ (β * μ) * A ^ (1 - β) := by positivity
  nlinarith

/-- The incentive constraint in revenue form: `x_n = x̄ₙ(N, x_c)` iff `ψ N x_n = α(1−γ) R`. -/
theorem aah_ic_iff_revenue {A β κ ψ α μ N xc xn : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hψ : 0 < ψ) (hα : 0 < α) (hμ0 : 0 ≤ μ) (hN : 0 < N) (hxc : 0 < xc) (hxn : 0 < xn) :
    xn = aah_xbar A β κ ψ α μ N xc ↔
      ψ * N * xn = aah_a α β * aah_revenue A β κ μ N xc xn := by
  rw [← aah_foc_iff_xbar hA hβ0 hβ1 hψ hα hμ0 hN hxc hxn, aah_revenue_eq hN hxc hxn,
    rpow_sub_one hN.ne']
  constructor
  · intro h; field_simp at h ⊢; linarith
  · intro h; field_simp at h ⊢; linarith

/-- Acemoglu, (18.41) with (18.45)–(18.46), MS p. 734: the firm's objective
`s_q + N[s̄ₓ − μψx_c − (1−μ)ψx_n] − Γ(N) − w₀N` in a symmetric outcome equals
`R − ψNμx_c − ψN(1−μ)x_n − Γ(N) − w₀N`, the objective (18.48). -/
noncomputable def aah_incompleteProfit (A β κ ψ μ w0 : ℝ) (Γ : ℝ → ℝ) (N xc xn : ℝ) : ℝ :=
  aah_revenue A β κ μ N xc xn - ψ * N * μ * xc - ψ * N * (1 - μ) * xn - Γ N - w0 * N

/-- Acemoglu, (18.41) and (18.48), MS pp. 734–736: with the firm's Shapley value the residual
`s_q = R − N s_x`, the firm's objective is `aah_incompleteProfit`. -/
theorem equation_18_41 {A β κ ψ α μ w0 N xc xn : ℝ} {Γ : ℝ → ℝ} :
    (aah_revenue A β κ μ N xc xn - N * aah_supplierShapley A β κ α μ N xc xn xn) +
        N * (aah_supplierShapley A β κ α μ N xc xn xn - μ * ψ * xc - (1 - μ) * ψ * xn) -
          Γ N - w0 * N = aah_incompleteProfit A β κ ψ μ w0 Γ N xc xn := by
  unfold aah_incompleteProfit; ring

/-- Acemoglu, (18.40) and (18.42), MS pp. 733–734: with the up-front payment
`τ̃ = μψx_c + (1−μ)ψx_n + w₀ − s̄ₓ` the participation constraint binds. -/
theorem equation_18_42 {ψ μ w0 xc xn sx : ℝ} :
    sx + (μ * ψ * xc + (1 - μ) * ψ * xn + w0 - sx) = μ * ψ * xc + (1 - μ) * ψ * xn + w0 := by
  ring

end AAHIncomplete

section AAHBracket

/-- The two bracketed distortion terms of (18.49), with `a = α(1−γ)` and `m = 1 − μ`:
`[(1 − a m)/(1 − β m)]^{(1−βm)/(1−β)} (a/β)^{βm/(1−β)}`. -/
noncomputable def aah_bracket (β a m : ℝ) : ℝ :=
  ((1 - a * m) / (1 - β * m)) ^ ((1 - β * m) / (1 - β)) * (a / β) ^ (β * m / (1 - β))

/-- Acemoglu, the left-hand side of (18.49), MS p. 736. -/
noncomputable def aah_incompleteLHS (A β κ ψ α μ N : ℝ) : ℝ :=
  aah_completeLHS A β κ ψ N * aah_bracket β (aah_a α β) (1 - μ)

theorem aah_incompleteLHS_eq (A β κ ψ α μ N : ℝ) :
    aah_incompleteLHS A β κ ψ α μ N =
      aah_completeConst A β κ ψ * aah_bracket β (aah_a α β) (1 - μ) *
        N ^ ((β * (κ + 1) - 1) / (1 - β)) := by
  unfold aah_incompleteLHS; rw [aah_completeLHS_eq]; ring

/-- Acemoglu, (18.52), MS p. 738: the ratio `x̃ₙ/x̃_c = α(1−γ)[1−β(1−μ)]/(β[1−α(1−γ)(1−μ)])`,
written with `a = α(1−γ)`, `m = 1 − μ`. -/
noncomputable def aah_ratio (β a m : ℝ) : ℝ := a * (1 - β * m) / (β * (1 - a * m))

theorem aah_bracket_pos {β a m : ℝ} (hβ0 : 0 < β) (ha : 0 < a) (hm1 : m ≤ 1) (haβ : a < β)
    (hβ1 : β < 1) : 0 < aah_bracket β a m := by
  have h1 : 0 < 1 - a * m := by nlinarith
  have h2 : 0 < 1 - β * m := by nlinarith
  unfold aah_bracket; positivity

theorem aah_bracket_zero (β a : ℝ) : aah_bracket β a 0 = 1 := by
  simp [aah_bracket]

/-- The exponent of the bracket:
`(1−β) log B = (1−βm)[log(1−am) − log(1−βm)] + βm[log a − log β]`. -/
noncomputable def aah_bracketLog (β a m : ℝ) : ℝ :=
  (1 - β * m) * (Real.log (1 - a * m) - Real.log (1 - β * m)) +
    β * m * (Real.log a - Real.log β)

theorem aah_bracket_eq_exp {β a m : ℝ} (hβ0 : 0 < β) (ha : 0 < a) (hm1 : m ≤ 1) (haβ : a < β)
    (hβ1 : β < 1) : aah_bracket β a m = Real.exp (aah_bracketLog β a m / (1 - β)) := by
  have h1 : 0 < 1 - a * m := by nlinarith
  have h2 : 0 < 1 - β * m := by nlinarith
  unfold aah_bracket aah_bracketLog
  rw [rpow_def_of_pos (by positivity), rpow_def_of_pos (by positivity), ← Real.exp_add,
    Real.log_div h1.ne' h2.ne', Real.log_div ha.ne' hβ0.ne']
  congr 1; ring

/-- The bracket's exponent is strictly decreasing in `m = 1 − μ` on `[0, 1]`: its derivative is
`β(log s + 1 − s) < 0` with `s = x̃ₙ/x̃_c < 1`. -/
theorem aah_bracketLog_strictAnti {β a : ℝ} (hβ0 : 0 < β) (ha : 0 < a) (haβ : a < β)
    (hβ1 : β < 1) : StrictAntiOn (fun m => aah_bracketLog β a m) (Icc 0 1) := by
  have hpos1 : ∀ m ∈ Icc (0 : ℝ) 1, 0 < 1 - a * m := fun m hm => by nlinarith [hm.1, hm.2]
  have hpos2 : ∀ m ∈ Icc (0 : ℝ) 1, 0 < 1 - β * m := fun m hm => by nlinarith [hm.1, hm.2]
  have hder : ∀ m ∈ Icc (0 : ℝ) 1, HasDerivAt (fun m => aah_bracketLog β a m)
      ((-β) * (Real.log (1 - a * m) - Real.log (1 - β * m)) +
        (1 - β * m) * ((-a) / (1 - a * m) - (-β) / (1 - β * m)) +
        β * (Real.log a - Real.log β)) m := by
    intro m hm
    have d1 : HasDerivAt (fun m : ℝ => 1 - a * m) (-a) m := by
      simpa using ((hasDerivAt_id m).const_mul a).const_sub 1
    have d2 : HasDerivAt (fun m : ℝ => 1 - β * m) (-β) m := by
      simpa using ((hasDerivAt_id m).const_mul β).const_sub 1
    have d3 := (d2.mul ((d1.log (hpos1 m hm).ne').sub (d2.log (hpos2 m hm).ne'))).add
      (((hasDerivAt_id m).const_mul β).mul_const (Real.log a - Real.log β))
    convert d3 using 1
    · funext y; simp only [aah_bracketLog, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, id]
    · simp only [Pi.sub_apply]; ring
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 1)
  · exact fun m hm => (hder m hm).continuousAt.continuousWithinAt
  · intro m hm
    rw [interior_Icc] at hm
    have hm' : m ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hm
    rw [(hder m hm').deriv]
    have h1 := hpos1 m hm'
    have h2 := hpos2 m hm'
    set s := a * (1 - β * m) / (β * (1 - a * m)) with hs
    have hs0 : 0 < s := by positivity
    have hs1 : s < 1 := by
      rw [hs, div_lt_one (by positivity)]; nlinarith [hm.1, hm.2]
    have hlogs : Real.log s = Real.log a + Real.log (1 - β * m) - Real.log β -
        Real.log (1 - a * m) := by
      rw [hs, Real.log_div (by positivity) (by positivity),
        Real.log_mul ha.ne' h2.ne', Real.log_mul hβ0.ne' h1.ne']; ring
    have hlt := Real.log_lt_sub_one_of_pos hs0 hs1.ne
    have e : (-β) * (Real.log (1 - a * m) - Real.log (1 - β * m)) +
        (1 - β * m) * ((-a) / (1 - a * m) - (-β) / (1 - β * m)) +
        β * (Real.log a - Real.log β) = β * (Real.log s + 1 - s) := by
      rw [hlogs, hs]; field_simp; ring
    rw [e]
    have : Real.log s + 1 - s < 0 := by linarith
    nlinarith

/-- **The bracket of (18.49) is strictly increasing in `μ`** (strictly decreasing in `m = 1 − μ`
on `[0, 1]`). -/
theorem aah_bracket_strictAnti {β a : ℝ} (hβ0 : 0 < β) (ha : 0 < a) (haβ : a < β)
    (hβ1 : β < 1) : StrictAntiOn (fun m => aah_bracket β a m) (Icc 0 1) := by
  intro m1 h1 m2 h2 h
  simp only
  rw [aah_bracket_eq_exp hβ0 ha h1.2 haβ hβ1, aah_bracket_eq_exp hβ0 ha h2.2 haβ hβ1]
  apply Real.exp_lt_exp.2
  exact div_lt_div_of_pos_right (aah_bracketLog_strictAnti hβ0 ha haβ hβ1 h1 h2 h)
    (by linarith)

/-- The bracket of (18.49) is `< 1` whenever `μ < 1` (both terms → 1 as `μ → 1`, MS p. 737). -/
theorem aah_bracket_lt_one {β a m : ℝ} (hβ0 : 0 < β) (ha : 0 < a) (haβ : a < β) (hβ1 : β < 1)
    (hm0 : 0 < m) (hm1 : m ≤ 1) : aah_bracket β a m < 1 := by
  have := aah_bracket_strictAnti hβ0 ha haβ hβ1 (left_mem_Icc.2 zero_le_one) ⟨hm0.le, hm1⟩ hm0
  simpa [aah_bracket_zero] using this

/-- The bracket's exponent is strictly increasing in `a = α(1−γ)` on `(0, β)` for `m > 0`: its
derivative is `m(β − a)/(a(1 − am))`. -/
theorem aah_bracketLog_strictMono_a {β m : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hm0 : 0 < m)
    (hm1 : m ≤ 1) : StrictMonoOn (fun a => aah_bracketLog β a m) (Ioo 0 β) := by
  have h2 : 0 < 1 - β * m := by nlinarith
  have hpos1 : ∀ a ∈ Ioo (0 : ℝ) β, 0 < 1 - a * m := fun a ha => by nlinarith [ha.1, ha.2]
  have hder : ∀ a ∈ Ioo (0 : ℝ) β, HasDerivAt (fun a => aah_bracketLog β a m)
      ((1 - β * m) * ((-m) / (1 - a * m)) + β * m * a⁻¹) a := by
    intro a ha
    have d1 : HasDerivAt (fun a : ℝ => 1 - a * m) (-m) a := by
      simpa using ((hasDerivAt_id a).mul_const m).const_sub 1
    have d3 := (((d1.log (hpos1 a ha).ne').sub_const (Real.log (1 - β * m))).const_mul
      (1 - β * m)).add (((Real.hasDerivAt_log ha.1.ne').sub_const (Real.log β)).const_mul
      (β * m))
    convert d3 using 1
    funext y; simp only [aah_bracketLog, Pi.add_apply]
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 β)
  · exact fun a ha => (hder a ha).continuousAt.continuousWithinAt
  · intro a ha
    rw [interior_Ioo] at ha
    rw [(hder a ha).deriv]
    have h1 := hpos1 a ha
    have ha0 := ha.1
    have e : (1 - β * m) * ((-m) / (1 - a * m)) + β * m * a⁻¹ =
        m * (β - a) / (a * (1 - a * m)) := by
      have h1' : 1 - m * a ≠ 0 := by nlinarith
      field_simp; ring
    rw [e]
    have : 0 < β - a := by linarith [ha.2]
    positivity

/-- **The bracket of (18.49) is strictly increasing in `a = α(1−γ)`** on `(0, β)` when `μ < 1`. -/
theorem aah_bracket_strictMono_a {β m : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hm0 : 0 < m)
    (hm1 : m ≤ 1) : StrictMonoOn (fun a => aah_bracket β a m) (Ioo 0 β) := by
  intro a1 h1 a2 h2 h
  simp only
  rw [aah_bracket_eq_exp hβ0 h1.1 hm1 h1.2 hβ1, aah_bracket_eq_exp hβ0 h2.1 hm1 h2.2 hβ1]
  apply Real.exp_lt_exp.2
  exact div_lt_div_of_pos_right (aah_bracketLog_strictMono_a hβ0 hβ1 hm0 hm1 h1 h2 h)
    (by linarith)

/-- (18.52): `x̃ₙ/x̃_c < 1`, because `α(1−γ) < β`. -/
theorem aah_ratio_lt_one {β a m : ℝ} (hβ0 : 0 < β) (ha : 0 < a) (haβ : a < β) (hβ1 : β < 1)
    (hm1 : m ≤ 1) : aah_ratio β a m < 1 := by
  have h1 : 0 < 1 - a * m := by nlinarith
  unfold aah_ratio
  rw [div_lt_one (by positivity)]; nlinarith

theorem aah_ratio_pos {β a m : ℝ} (hβ0 : 0 < β) (ha : 0 < a) (haβ : a < β) (hβ1 : β < 1)
    (hm1 : m ≤ 1) : 0 < aah_ratio β a m := by
  have h1 : 0 < 1 - a * m := by nlinarith
  have h2 : 0 < 1 - β * m := by nlinarith
  unfold aah_ratio; positivity

/-- `x̃ₙ/x̃_c` is strictly decreasing in `m = 1 − μ` (increasing in `μ`). -/
theorem aah_ratio_strictAnti_m {β a : ℝ} (hβ0 : 0 < β) (ha : 0 < a) (haβ : a < β)
    (hβ1 : β < 1) :
    StrictAntiOn (fun m => aah_ratio β a m) (Icc 0 1) := by
  intro m1 h1 m2 h2 h
  have hp1 : 0 < 1 - a * m1 := by nlinarith [h1.2, h1.1]
  have hp2 : 0 < 1 - a * m2 := by nlinarith [h2.2, h2.1]
  simp only [aah_ratio]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have : 0 < (β - a) * (m2 - m1) := mul_pos (by linarith) (by linarith)
  nlinarith [mul_pos ha hβ0]

/-- `x̃ₙ/x̃_c` is strictly increasing in `a = α(1−γ)`. -/
theorem aah_ratio_strictMono_a {β m : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hm0 : 0 ≤ m)
    (hm1 : m ≤ 1) : StrictMonoOn (fun a => aah_ratio β a m) (Ioo 0 β) := by
  intro a1 h1 a2 h2 h
  have h2' : 0 < 1 - β * m := by nlinarith
  have hp1 : 0 < 1 - a1 * m := by nlinarith [h1.2]
  have hp2 : 0 < 1 - a2 * m := by nlinarith [h2.2]
  simp only [aah_ratio]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos h2' hβ0]

end AAHBracket

section AAHProp1811

/-- The coefficient `b = (1 − am)β/(1 − βm)` with `ψ N x̃_c = b R` at the optimum. -/
noncomputable def aah_bcoef (β a m : ℝ) : ℝ := (1 - a * m) * β / (1 - β * m)

/-- The constant `R̂₁ = A (b/ψ)^{βμ/(1−β)} (a/ψ)^{β(1−μ)/(1−β)}` of the optimal revenue
`R̂(N) = R̂₁ N^{βκ/(1−β)}` under incomplete contracts. -/
noncomputable def aah_Rhat1 (A β ψ a μ : ℝ) : ℝ :=
  A * (aah_bcoef β a (1 - μ) / ψ) ^ (β * μ / (1 - β)) * (a / ψ) ^ (β * (1 - μ) / (1 - β))

/-- At `x_c = bR̂/(ψN)`, `x_n = aR̂/(ψN)` with `R̂ = R̂₁ N^{βκ/(1−β)}` the revenue is `R̂`. -/
theorem aah_revenue_hat {A β κ ψ a b μ N R : ℝ} (hA : 0 < A) (hβ1 : β < 1) (hψ : 0 < ψ)
    (ha : 0 < a) (hb : 0 < b) (hN : 0 < N)
    (hRdef : R = A * (b / ψ) ^ (β * μ / (1 - β)) * (a / ψ) ^ (β * (1 - μ) / (1 - β)) *
      N ^ (β * κ / (1 - β))) :
    aah_revenue A β κ μ N (b * R / (ψ * N)) (a * R / (ψ * N)) = R := by
  have hR : 0 < R := by rw [hRdef]; positivity
  have h1β : (1 - β) ≠ 0 := by linarith
  have hlR : Real.log R = Real.log A + β * μ / (1 - β) * (Real.log b - Real.log ψ) +
      β * (1 - μ) / (1 - β) * (Real.log a - Real.log ψ) + β * κ / (1 - β) * Real.log N := by
    rw [hRdef, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_rpow (by positivity), Real.log_rpow (by positivity), Real.log_rpow (by positivity),
      Real.log_div hb.ne' hψ.ne', Real.log_div ha.ne' hψ.ne']
  unfold aah_revenue
  apply Real.log_injOn_pos (mem_Ioi.2 (by positivity)) (mem_Ioi.2 hR)
  have e1 : Real.log (b * R / (ψ * N)) = Real.log b + Real.log R - Real.log ψ - Real.log N := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]; ring
  have e2 : Real.log (a * R / (ψ * N)) = Real.log a + Real.log R - Real.log ψ - Real.log N := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]; ring
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_rpow (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity), Real.log_rpow (by positivity), e1, e2, hlR]
  field_simp
  ring

/-- Along the incentive constraint `ψNx_n = aR`, revenue is proportional to `x_c^p`,
`p = βμ/(1 − β(1−μ))`: for two constrained points with the same `N`, `R = R'(x_c/x_c')^p`. -/
theorem aah_revenue_scaling {A β κ ψ a μ N xc xn xc' xn' : ℝ} (hA : 0 < A) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hψ : 0 < ψ) (ha : 0 < a) (hμ0 : 0 ≤ μ) (hN : 0 < N) (hxc : 0 < xc)
    (hxn : 0 < xn) (hxc' : 0 < xc') (hxn' : 0 < xn')
    (h1 : ψ * N * xn = a * aah_revenue A β κ μ N xc xn)
    (h2 : ψ * N * xn' = a * aah_revenue A β κ μ N xc' xn') :
    aah_revenue A β κ μ N xc xn =
      aah_revenue A β κ μ N xc' xn' * (xc / xc') ^ (β * μ / (1 - β * (1 - μ))) := by
  have hk : 0 < 1 - β * (1 - μ) := by nlinarith
  have hR := aah_revenue_pos (κ := κ) (μ := μ) (β := β) hA hN hxc hxn
  have hR' := aah_revenue_pos (κ := κ) (μ := μ) (β := β) hA hN hxc' hxn'
  have hlog : ∀ x y, 0 < x → 0 < y → Real.log (aah_revenue A β κ μ N x y) =
      (1 - β) * Real.log A + β * (κ + 1) * Real.log N + β * μ * Real.log x +
        β * (1 - μ) * Real.log y := by
    intro x y hx hy
    rw [aah_revenue_eq hN hx hy, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hA, Real.log_rpow hN, Real.log_rpow hx, Real.log_rpow hy]
  have hic : ∀ x y, 0 < x → 0 < y → ψ * N * y = a * aah_revenue A β κ μ N x y →
      Real.log ψ + Real.log N + Real.log y =
        Real.log a + Real.log (aah_revenue A β κ μ N x y) := by
    intro x y hx hy h
    have := congrArg Real.log h
    rwa [Real.log_mul (by positivity) hy.ne', Real.log_mul hψ.ne' hN.ne',
      Real.log_mul ha.ne' (aah_revenue_pos hA hN hx hy).ne'] at this
  have eR := hlog xc xn hxc hxn
  have eR' := hlog xc' xn' hxc' hxn'
  have ei := hic xc xn hxc hxn h1
  have ei' := hic xc' xn' hxc' hxn' h2
  apply Real.log_injOn_pos (mem_Ioi.2 hR) (mem_Ioi.2 (by positivity))
  rw [Real.log_mul hR'.ne' (by positivity), Real.log_rpow (by positivity),
    Real.log_div hxc.ne' hxc'.ne']
  have key : (1 - β * (1 - μ)) * (Real.log (aah_revenue A β κ μ N xc xn) -
      Real.log (aah_revenue A β κ μ N xc' xn')) =
        β * μ * (Real.log xc - Real.log xc') := by
    linear_combination eR - eR' + β * (1 - μ) * (ei - ei')
  field_simp
  linear_combination key

/-- The inner maximisation over `x_c` along the incentive constraint (MS p. 736): with
`R = R̂ (x_c/x̂_c)^p` and `ψ N x̂_c = bR̂`, `(1 − am)R − ψNμx_c` is uniquely maximised at `x̂_c`. -/
theorem aah_inner_incomplete {β ψ a μ N Rh xch xc : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hψ : 0 < ψ) (ha : 0 < a) (haβ : a < β) (hμ0 : 0 < μ) (hN : 0 < N)
    (hRh : 0 < Rh) (hxch : xch = aah_bcoef β a (1 - μ) * Rh / (ψ * N)) (hxc : 0 ≤ xc) :
    (1 - a * (1 - μ)) * (Rh * (xc / xch) ^ (β * μ / (1 - β * (1 - μ)))) - ψ * N * μ * xc ≤
        (1 - a * (1 - μ)) * Rh - ψ * N * μ * xch ∧
      (xc ≠ xch → (1 - a * (1 - μ)) * (Rh * (xc / xch) ^ (β * μ / (1 - β * (1 - μ)))) -
        ψ * N * μ * xc < (1 - a * (1 - μ)) * Rh - ψ * N * μ * xch) := by
  have hk : 0 < 1 - β * (1 - μ) := by nlinarith
  have h1a : 0 < 1 - a * (1 - μ) := by nlinarith
  have hb : 0 < aah_bcoef β a (1 - μ) := by unfold aah_bcoef; positivity
  have hxchp : 0 < xch := by rw [hxch]; positivity
  set p := β * μ / (1 - β * (1 - μ)) with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := by rw [hp, div_lt_one hk]; nlinarith
  set c := (1 - a * (1 - μ)) * Rh / xch ^ p with hc
  have hcpos : 0 < c := by positivity
  have hcx : ∀ x, 0 ≤ x → (1 - a * (1 - μ)) * (Rh * (x / xch) ^ p) = c * x ^ p := by
    intro x hx; rw [div_rpow hx hxchp.le, hc]; ring
  have hfoc : c * p * xch ^ (p - 1) = ψ * N * μ := by
    rw [rpow_sub_one hxchp.ne', hc]
    have e : (1 - a * (1 - μ)) * Rh / xch ^ p * p * (xch ^ p / xch) =
        (1 - a * (1 - μ)) * Rh * p / xch := by field_simp
    have hk' : 1 - (1 - μ) * β ≠ 0 := by nlinarith
    rw [e, hxch, hp]; unfold aah_bcoef; field_simp
  have hpp : (1 - a * (1 - μ)) * Rh = c * xch ^ p := by
    rw [← hcx xch hxchp.le, div_self hxchp.ne', one_rpow, mul_one]
  rw [hcx xc hxc, hpp]
  exact ⟨aah_power_max hcpos hp0 hp1 hxchp hfoc hxc,
    fun hne => aah_power_strict_max hcpos hp0 hp1 hxchp hfoc hxc hne⟩

/-- The constant of (18.49) in closed form: `κ b R̂₁ = Aκβ^{1/(1−β)}ψ^{−β/(1−β)} × bracket`. -/
theorem aah_const_identity {A β κ ψ a μ : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hκ : 0 < κ) (hψ : 0 < ψ) (ha : 0 < a) (haβ : a < β) (hμ0 : 0 ≤ μ) :
    κ * aah_bcoef β a (1 - μ) * aah_Rhat1 A β ψ a μ =
      aah_completeConst A β κ ψ * aah_bracket β a (1 - μ) := by
  have hk : 0 < 1 - β * (1 - μ) := by nlinarith
  have h1a : 0 < 1 - a * (1 - μ) := by nlinarith
  have h1β : 1 - β ≠ 0 := by linarith
  have hb : 0 < aah_bcoef β a (1 - μ) := by unfold aah_bcoef; positivity
  have hlb : Real.log (aah_bcoef β a (1 - μ)) =
      Real.log (1 - a * (1 - μ)) + Real.log β - Real.log (1 - β * (1 - μ)) := by
    unfold aah_bcoef
    rw [Real.log_div (by positivity) hk.ne', Real.log_mul h1a.ne' hβ0.ne']
  have hB := aah_bracket_pos hβ0 ha (by linarith : 1 - μ ≤ 1) haβ hβ1
  have hD := aah_completeConst_pos hA hβ0 hκ hψ
  apply Real.log_injOn_pos (mem_Ioi.2 (by unfold aah_Rhat1; positivity))
    (mem_Ioi.2 (by positivity))
  unfold aah_Rhat1 aah_completeConst aah_bracket
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_rpow (by positivity), Real.log_div hb.ne' hψ.ne', Real.log_div ha.ne' hψ.ne', hlb,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hβ0, Real.log_rpow hψ, Real.log_rpow (by positivity),
    Real.log_rpow (by positivity), Real.log_div h1a.ne' hk.ne', Real.log_div ha.ne' hβ0.ne']
  field_simp
  ring

/-- **Proposition 18.11 (Exercise 18.28)**, MS p. 737, for `0 < μ < 1` and `β(κ+1) < 1` (see
`aah_GammaRestrictions_impossible`): there is a unique `Ñ > 0` solving (18.49); with `x̃_c` from
(18.50) and `x̃ₙ` from (18.51), `x̃ₙ = x̄ₙ(Ñ, x̃_c)` (18.47), `x̃ₙ < x̃_c` (18.52), and
`(Ñ, x̃_c, x̃ₙ)` is the unique maximiser of the firm's objective (18.48) over all `(N, x_c, x_n)`
satisfying the incentive constraint (18.39). -/
theorem proposition_18_11 {A β κ ψ α μ w0 : ℝ} {Γ Γ' Γ'' : ℝ → ℝ} (hA : 0 < A) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hκ : 0 < κ) (hψ : 0 < ψ) (hα0 : 0 < α) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hw0 : 0 < w0) (hβκ : β * (κ + 1) < 1) (hΓ : aah_GammaRestrictions β κ w0 Γ Γ' Γ'') :
    ∃ Nt xct xnt : ℝ, 0 < Nt ∧ 0 < xct ∧ 0 < xnt ∧
      aah_incompleteLHS A β κ ψ α μ Nt = Γ' Nt + w0 ∧
      xct = (Γ' Nt + w0) / (κ * ψ) ∧
      xnt = aah_ratio β (aah_a α β) (1 - μ) * ((Γ' Nt + w0) / (κ * ψ)) ∧
      xnt = aah_xbar A β κ ψ α μ Nt xct ∧ xnt < xct ∧
      (∀ N, 0 < N → aah_incompleteLHS A β κ ψ α μ N = Γ' N + w0 → N = Nt) ∧
      ∀ N xc xn, 0 < N → 0 < xc → 0 < xn → xn = aah_xbar A β κ ψ α μ N xc →
        (N, xc, xn) ≠ (Nt, xct, xnt) →
        aah_incompleteProfit A β κ ψ μ w0 Γ N xc xn <
          aah_incompleteProfit A β κ ψ μ w0 Γ Nt xct xnt := by
  obtain ⟨hi, -⟩ := hΓ
  set a := aah_a α β with hadef
  have ha := aah_a_pos hα0 hβ0
  have haβ := aah_a_lt_beta hα0 hβ0
  set m := 1 - μ with hm
  have hm0 : 0 < m := by linarith
  have hm1 : m < 1 := by linarith
  have h1a : 0 < 1 - a * m := by nlinarith
  have hk : 0 < 1 - β * m := by nlinarith
  have hkne : 1 - β * m ≠ 0 := hk.ne'
  have hkne' : 1 - m * β ≠ 0 := by nlinarith
  have hμm : μ = 1 - m := by rw [hm]; ring
  have h1β : 0 < 1 - β := by linarith
  set b := aah_bcoef β a m with hbdef
  have hb : 0 < b := by rw [hbdef]; unfold aah_bcoef; positivity
  set R1 := aah_Rhat1 A β ψ a μ with hR1def
  have hR1 : 0 < R1 := by rw [hR1def]; unfold aah_Rhat1; positivity
  set q := β * κ / (1 - β) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by rw [hq, div_lt_one h1β]; linarith
  set e := (β * (κ + 1) - 1) / (1 - β) with he
  have hen : e < 0 := div_neg_of_neg_of_pos (by linarith) h1β
  have hqe : q - 1 = e := by rw [hq, he]; field_simp; ring
  -- hat objects
  have hRh : ∀ N, 0 < N → 0 < R1 * N ^ q := fun N hN => by positivity
  have hF1 : ∀ N, 0 < N → aah_revenue A β κ μ N (b * (R1 * N ^ q) / (ψ * N))
      (a * (R1 * N ^ q) / (ψ * N)) = R1 * N ^ q := by
    intro N hN
    exact aah_revenue_hat hA hβ1 hψ ha hb hN (by rw [hR1def]; unfold aah_Rhat1; ring)
  have hIC_hat : ∀ N, 0 < N → ψ * N * (a * (R1 * N ^ q) / (ψ * N)) =
      a * aah_revenue A β κ μ N (b * (R1 * N ^ q) / (ψ * N)) (a * (R1 * N ^ q) / (ψ * N)) := by
    intro N hN; rw [hF1 N hN]; field_simp
  -- the profit along the constraint
  have hF4 : ∀ N xc xn, ψ * N * xn = a * aah_revenue A β κ μ N xc xn →
      aah_incompleteProfit A β κ ψ μ w0 Γ N xc xn =
        (1 - a * m) * aah_revenue A β κ μ N xc xn - ψ * N * μ * xc - Γ N - w0 * N := by
    intro N xc xn h
    unfold aah_incompleteProfit
    rw [hm]
    linear_combination (-(1 - μ)) * h
  -- the reduced value
  set Kt := ((1 - a * m) - μ * b) * R1 with hKt
  have hKtpos : 0 < Kt := by
    have : (1 - a * m) - μ * b = (1 - a * m) * (1 - β) / (1 - β * m) := by
      rw [hbdef]; unfold aah_bcoef; rw [hμm]; field_simp; ring
    rw [hKt, this]; positivity
  have hV : ∀ N, 0 < N → (1 - a * m) * (R1 * N ^ q) - ψ * N * μ * (b * (R1 * N ^ q) / (ψ * N)) -
      Γ N - w0 * N = Kt * N ^ q - Γ N - w0 * N := by
    intro N hN; rw [hKt]; field_simp
  have hD := aah_const_identity hA hβ0 hβ1 hκ hψ ha haβ hμ0.le
  rw [← hm, ← hbdef, ← hR1def] at hD
  have hKtq : Kt * q = κ * b * R1 := by
    rw [hKt, hq, hbdef]; unfold aah_bcoef; rw [hμm]; field_simp; ring
  -- the root
  have hmono : StrictMonoOn Γ' (Ioi 0) :=
    aah_strictMonoOn_of_deriv fun N hN => ⟨(hi N hN).2.1, (hi N hN).2.2.2.2⟩
  have hGmono : StrictMonoOn (fun N => Γ' N + w0) (Ioi 0) :=
    fun a ha b hb hab => by simpa using hmono ha hb hab
  have hGcont : ContinuousOn (fun N => Γ' N + w0) (Ioi 0) := fun N hN =>
    ((hi N hN).2.1.continuousAt.add continuousAt_const).continuousWithinAt
  have hDpos : 0 < κ * b * R1 := by positivity
  obtain ⟨Nt, ⟨hNt, hroot⟩, huniq⟩ := aah_root_existsUnique hDpos hen hw0 hGcont hGmono
    (fun N hN => by have := (hi N hN).2.2.2.1; linarith)
  have hrootL : aah_incompleteLHS A β κ ψ α μ Nt = Γ' Nt + w0 := by
    rw [aah_incompleteLHS_eq, ← hadef, ← hm, ← hD]; exact hroot
  have hKroot : Kt * q * Nt ^ (q - 1) = Γ' Nt + w0 := by rw [hKtq, hqe]; exact hroot
  have hxct : b * (R1 * Nt ^ q) / (ψ * Nt) = (Γ' Nt + w0) / (κ * ψ) := by
    rw [← hroot, ← hqe, rpow_sub_one hNt.ne']; field_simp
  have hΓ'pos := (hi Nt hNt).2.2.2.1
  have hxnt : a * (R1 * Nt ^ q) / (ψ * Nt) =
      aah_ratio β a m * ((Γ' Nt + w0) / (κ * ψ)) := by
    rw [← hxct, hbdef]; unfold aah_bcoef aah_ratio; field_simp
  have hratio1 := aah_ratio_lt_one hβ0 ha haβ hβ1 hm1.le
  have hratio0 := aah_ratio_pos hβ0 ha haβ hβ1 hm1.le
  have hxcpos : 0 < (Γ' Nt + w0) / (κ * ψ) := by positivity
  refine ⟨Nt, b * (R1 * Nt ^ q) / (ψ * Nt), a * (R1 * Nt ^ q) / (ψ * Nt), hNt, by positivity,
    by positivity, hrootL, hxct, hxnt, ?_, ?_, ?_, ?_⟩
  · exact (aah_ic_iff_revenue hA hβ0 hβ1 hψ hα0 hμ0.le hNt (by positivity) (by positivity)).2
      (hIC_hat Nt hNt)
  · rw [hxnt, hxct]; nlinarith
  · intro N hN hNe
    rw [aah_incompleteLHS_eq, ← hadef, ← hm, ← hD] at hNe
    exact huniq N ⟨hN, hNe⟩
  · intro N xc xn hN hxc hxn hIC hne
    rw [aah_ic_iff_revenue hA hβ0 hβ1 hψ hα0 hμ0.le hN hxc hxn] at hIC
    have hxchN : 0 < b * (R1 * N ^ q) / (ψ * N) := by positivity
    have hxnhN : 0 < a * (R1 * N ^ q) / (ψ * N) := by positivity
    have hscale := aah_revenue_scaling hA hβ0 hβ1 hψ ha hμ0.le hN hxc hxn hxchN hxnhN hIC
      (hIC_hat N hN)
    rw [hF1 N hN] at hscale
    have hinner := aah_inner_incomplete (xc := xc) (xch := b * (R1 * N ^ q) / (ψ * N)) hβ0 hβ1
      hψ ha haβ hμ0 hN (hRh N hN) rfl hxc.le
    rw [← hm] at hinner
    have hP : aah_incompleteProfit A β κ ψ μ w0 Γ N xc xn =
        (1 - a * m) * ((R1 * N ^ q) * (xc / (b * (R1 * N ^ q) / (ψ * N))) ^
          (β * μ / (1 - β * m))) - ψ * N * μ * xc - Γ N - w0 * N := by
      rw [hF4 N xc xn hIC, hscale]
    have hPt : aah_incompleteProfit A β κ ψ μ w0 Γ Nt (b * (R1 * Nt ^ q) / (ψ * Nt))
        (a * (R1 * Nt ^ q) / (ψ * Nt)) = Kt * Nt ^ q - Γ Nt - w0 * Nt := by
      rw [hF4 _ _ _ (hIC_hat Nt hNt), hF1 Nt hNt, hV Nt hNt]
    rw [hP, hPt]
    rcases eq_or_ne N Nt with hNN | hNN
    · subst hNN
      have hxcne : xc ≠ b * (R1 * N ^ q) / (ψ * N) := by
        intro hxeq
        apply hne
        have hR : aah_revenue A β κ μ N xc xn = R1 * N ^ q := by
          rw [hscale, hxeq, div_self hxchN.ne', one_rpow, mul_one]
        have hxneq : xn = a * (R1 * N ^ q) / (ψ * N) := by
          rw [eq_div_iff (by positivity), ← hR]; linarith
        rw [hxeq, hxneq]
      have := hinner.2 hxcne
      rw [← hV N hN]
      linarith
    · have hred := aah_reduced_strict_max hKtpos hq0 hq1 (fun N hN => (hi N hN).1) hmono hNt
        hKroot hN hNN
      have := hinner.1
      have hVN := hV N hN
      linarith

end AAHProp1811

section AAHStatics

/-- Comparing the roots of `D_i N^e = Γ'(N) + w₀` for `D₁ < D₂` (and the implied investments
`(Γ'(N) + w₀)/(κψ)`). -/
theorem aah_roots_compare {D1 D2 e w0 c : ℝ} {Γ' Γ'' : ℝ → ℝ} (hD1 : 0 < D1) (he : e < 0)
    (hc : 0 < c) (hi : ∀ N, 0 < N → HasDerivAt Γ' (Γ'' N) N ∧ 0 < Γ'' N) (hD : D1 < D2)
    {N1 N2 : ℝ} (hN1 : 0 < N1) (hN2 : 0 < N2) (h1 : D1 * N1 ^ e = Γ' N1 + w0)
    (h2 : D2 * N2 ^ e = Γ' N2 + w0) :
    N1 < N2 ∧ (Γ' N1 + w0) / c < (Γ' N2 + w0) / c := by
  have hmono : StrictMonoOn Γ' (Ioi 0) := aah_strictMonoOn_of_deriv hi
  have hGmono : StrictMonoOn (fun N => Γ' N + w0) (Ioi 0) :=
    fun a ha b hb hab => by simpa using hmono ha hb hab
  have hN := aah_root_lt_of_const_lt hD1 he hGmono hD hN1 hN2 h1 h2
  refine ⟨hN, div_lt_div_of_pos_right ?_ hc⟩
  have := hmono hN1 hN2 hN
  linarith

/-- **Proposition 18.11, comparative statics in `A`** (MS p. 737): `∂Ñ/∂A > 0`, `∂x̃_c/∂A > 0`,
`∂x̃ₙ/∂A > 0`, as strict comparisons of the solutions of (18.49)–(18.51). -/
theorem proposition_18_11_A {A1 A2 β κ ψ α μ w0 : ℝ} {Γ Γ' Γ'' : ℝ → ℝ} (hA1 : 0 < A1)
    (hA : A1 < A2) (hβ0 : 0 < β) (hβ1 : β < 1) (hκ : 0 < κ) (hψ : 0 < ψ) (hα0 : 0 < α)
    (hμ0 : 0 ≤ μ) (hβκ : β * (κ + 1) < 1) (hΓ : aah_GammaRestrictions β κ w0 Γ Γ' Γ'')
    {N1 N2 : ℝ} (hN1 : 0 < N1) (hN2 : 0 < N2)
    (h1 : aah_incompleteLHS A1 β κ ψ α μ N1 = Γ' N1 + w0)
    (h2 : aah_incompleteLHS A2 β κ ψ α μ N2 = Γ' N2 + w0) :
    N1 < N2 ∧ (Γ' N1 + w0) / (κ * ψ) < (Γ' N2 + w0) / (κ * ψ) ∧
      aah_ratio β (aah_a α β) (1 - μ) * ((Γ' N1 + w0) / (κ * ψ)) <
        aah_ratio β (aah_a α β) (1 - μ) * ((Γ' N2 + w0) / (κ * ψ)) := by
  obtain ⟨hi, -⟩ := hΓ
  have ha := aah_a_pos hα0 hβ0
  have haβ := aah_a_lt_beta hα0 hβ0
  have hB := aah_bracket_pos hβ0 ha (by linarith : 1 - μ ≤ 1) haβ hβ1
  have hen : (β * (κ + 1) - 1) / (1 - β) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  rw [aah_incompleteLHS_eq] at h1 h2
  have hD : aah_completeConst A1 β κ ψ * aah_bracket β (aah_a α β) (1 - μ) <
      aah_completeConst A2 β κ ψ * aah_bracket β (aah_a α β) (1 - μ) := by
    apply mul_lt_mul_of_pos_right _ hB
    unfold aah_completeConst
    have : 0 < κ * β ^ (1 / (1 - β)) * ψ ^ (-β / (1 - β)) := by positivity
    nlinarith
  obtain ⟨hN, hx⟩ := aah_roots_compare (c := κ * ψ)
    (mul_pos (aah_completeConst_pos hA1 hβ0 hκ hψ) hB) hen
    (by positivity) (fun N hN => ⟨(hi N hN).2.1, (hi N hN).2.2.2.2⟩) hD hN1 hN2 h1 h2
  exact ⟨hN, hx, mul_lt_mul_of_pos_left hx (aah_ratio_pos hβ0 ha haβ hβ1 (by linarith))⟩

/-- **Proposition 18.11, comparative statics in `μ`** (MS p. 737): better contracting
institutions raise `Ñ` and `x̃_c` and the ratio `x̃ₙ/x̃_c`. -/
theorem proposition_18_11_mu {A β κ ψ α μ1 μ2 w0 : ℝ} {Γ Γ' Γ'' : ℝ → ℝ} (hA : 0 < A)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hκ : 0 < κ) (hψ : 0 < ψ) (hα0 : 0 < α) (hμ10 : 0 ≤ μ1)
    (hμ : μ1 < μ2) (hμ21 : μ2 ≤ 1) (hβκ : β * (κ + 1) < 1)
    (hΓ : aah_GammaRestrictions β κ w0 Γ Γ' Γ'') {N1 N2 : ℝ} (hN1 : 0 < N1) (hN2 : 0 < N2)
    (h1 : aah_incompleteLHS A β κ ψ α μ1 N1 = Γ' N1 + w0)
    (h2 : aah_incompleteLHS A β κ ψ α μ2 N2 = Γ' N2 + w0) :
    N1 < N2 ∧ (Γ' N1 + w0) / (κ * ψ) < (Γ' N2 + w0) / (κ * ψ) ∧
      aah_ratio β (aah_a α β) (1 - μ1) < aah_ratio β (aah_a α β) (1 - μ2) := by
  obtain ⟨hi, -⟩ := hΓ
  have ha := aah_a_pos hα0 hβ0
  have haβ := aah_a_lt_beta hα0 hβ0
  have hm1 : (1 - μ1) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hm2 : (1 - μ2) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hmm : 1 - μ2 < 1 - μ1 := by linarith
  have hB1 := aah_bracket_pos hβ0 ha hm1.2 haβ hβ1
  have hBlt := aah_bracket_strictAnti hβ0 ha haβ hβ1 hm2 hm1 hmm
  have hen : (β * (κ + 1) - 1) / (1 - β) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  rw [aah_incompleteLHS_eq] at h1 h2
  have hC := aah_completeConst_pos hA hβ0 hκ hψ
  obtain ⟨hN, hx⟩ := aah_roots_compare (c := κ * ψ) (mul_pos hC hB1) hen (by positivity)
    (fun N hN => ⟨(hi N hN).2.1, (hi N hN).2.2.2.2⟩) (mul_lt_mul_of_pos_left hBlt hC) hN1 hN2
    h1 h2
  exact ⟨hN, hx, aah_ratio_strictAnti_m hβ0 ha haβ hβ1 hm2 hm1 hmm⟩

/-- **Proposition 18.11, comparative statics in `α`** (MS p. 737), for `μ < 1`: a higher
elasticity of substitution raises `Ñ`, `x̃_c` and `x̃ₙ/x̃_c`. -/
theorem proposition_18_11_alpha {A β κ ψ α1 α2 μ w0 : ℝ} {Γ Γ' Γ'' : ℝ → ℝ} (hA : 0 < A)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hκ : 0 < κ) (hψ : 0 < ψ) (hα10 : 0 < α1) (hα : α1 < α2)
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hβκ : β * (κ + 1) < 1)
    (hΓ : aah_GammaRestrictions β κ w0 Γ Γ' Γ'') {N1 N2 : ℝ} (hN1 : 0 < N1) (hN2 : 0 < N2)
    (h1 : aah_incompleteLHS A β κ ψ α1 μ N1 = Γ' N1 + w0)
    (h2 : aah_incompleteLHS A β κ ψ α2 μ N2 = Γ' N2 + w0) :
    N1 < N2 ∧ (Γ' N1 + w0) / (κ * ψ) < (Γ' N2 + w0) / (κ * ψ) ∧
      aah_ratio β (aah_a α1 β) (1 - μ) < aah_ratio β (aah_a α2 β) (1 - μ) := by
  obtain ⟨hi, -⟩ := hΓ
  have hα20 : 0 < α2 := by linarith
  have ha1 := aah_a_pos hα10 hβ0
  have ha2 := aah_a_pos hα20 hβ0
  have haβ1 := aah_a_lt_beta hα10 hβ0
  have haβ2 := aah_a_lt_beta hα20 hβ0
  have hlt : aah_a α1 β < aah_a α2 β := aah_a_strictMono hβ0 hα10 hα20 hα
  have hB1 := aah_bracket_pos hβ0 ha1 (by linarith : 1 - μ ≤ 1) haβ1 hβ1
  have hBlt := aah_bracket_strictMono_a hβ0 hβ1 (by linarith : 0 < 1 - μ) (by linarith)
    ⟨ha1, haβ1⟩ ⟨ha2, haβ2⟩ hlt
  have hen : (β * (κ + 1) - 1) / (1 - β) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  rw [aah_incompleteLHS_eq] at h1 h2
  have hC := aah_completeConst_pos hA hβ0 hκ hψ
  obtain ⟨hN, hx⟩ := aah_roots_compare (c := κ * ψ) (mul_pos hC hB1) hen (by positivity)
    (fun N hN => ⟨(hi N hN).2.1, (hi N hN).2.2.2.2⟩) (mul_lt_mul_of_pos_left hBlt hC) hN1 hN2
    h1 h2
  exact ⟨hN, hx, aah_ratio_strictMono_a hβ0 hβ1 (by linarith) (by linarith) ⟨ha1, haβ1⟩
    ⟨ha2, haβ2⟩ hlt⟩

/-- **Correction: in Proposition 18.11 `∂Ñ/∂α > 0` fails at `μ = 1`** (MS p. 737 allows
`μ ∈ [0, 1]`): then both brackets of (18.49) equal 1, (18.49) is (18.36), and `Ñ = N*` does not
depend on `α`. Concretely (`β = 1/2`, `κ = 1/2`, `A = ψ = w₀ = 1`, `Γ = N²/2`) the strict
comparison `α₁ < α₂ ⇒ Ñ(α₁) < Ñ(α₂)` is false. -/
theorem proposition_18_11_printed_false :
    ¬ ∀ α1 α2 N1 N2 : ℝ, 0 < α1 → α1 < α2 → 0 < N1 → 0 < N2 →
      aah_incompleteLHS 1 (1 / 2) (1 / 2) 1 α1 1 N1 = 1 * N1 + 1 →
      aah_incompleteLHS 1 (1 / 2) (1 / 2) 1 α2 1 N2 = 1 * N2 + 1 → N1 < N2 := by
  intro h
  have hindep : ∀ α N, aah_incompleteLHS 1 (1 / 2) (1 / 2) 1 α 1 N =
      aah_completeConst 1 (1 / 2) (1 / 2) 1 *
        N ^ (((1 : ℝ) / 2 * (1 / 2 + 1) - 1) / (1 - 1 / 2)) := by
    intro α N
    rw [aah_incompleteLHS_eq, sub_self, aah_bracket_zero, mul_one]
  have hC := aah_completeConst_pos (κ := 1 / 2) (ψ := 1) one_pos (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) one_pos
  have hen : ((1 : ℝ) / 2 * (1 / 2 + 1) - 1) / (1 - 1 / 2) < 0 := by norm_num
  have hi := (aah_GammaRestrictions_quadratic (β := 1 / 2) (κ := 1 / 2) (w0 := 1) (c := 1)
    (by norm_num) (by norm_num) (by norm_num) one_pos).1
  have hmono : StrictMonoOn (fun N : ℝ => 1 * N + 1) (Ioi 0) := fun x _ y _ hxy => by
    simp only; linarith
  have hcont : ContinuousOn (fun N : ℝ => 1 * N + 1) (Ioi 0) := by fun_prop
  obtain ⟨N, ⟨hN, hNe⟩, -⟩ := aah_root_existsUnique hC hen one_pos hcont hmono
    (fun N hN => by linarith)
  have := h (1 / 4) (1 / 2) N N (by norm_num) (by norm_num) hN hN (by rw [hindep]; exact hNe)
    (by rw [hindep]; exact hNe)
  exact lt_irrefl N this

/-- **Proposition 18.12 (Exercise 18.29)**, MS p. 738, for `0 ≤ μ < 1`: `Ñ < N*` and
`x̃ₙ < x̃_c < x*`, comparing the roots of (18.49) and (18.36) and the investments
(18.37), (18.50), (18.51). -/
theorem proposition_18_12 {A β κ ψ α μ w0 : ℝ} {Γ Γ' Γ'' : ℝ → ℝ} (hA : 0 < A) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hκ : 0 < κ) (hψ : 0 < ψ) (hα0 : 0 < α) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hw0 : 0 < w0) (hβκ : β * (κ + 1) < 1) (hΓ : aah_GammaRestrictions β κ w0 Γ Γ' Γ'')
    {Ns Nt : ℝ} (hNs : 0 < Ns) (hNt : 0 < Nt) (hs : aah_completeLHS A β κ ψ Ns = Γ' Ns + w0)
    (ht : aah_incompleteLHS A β κ ψ α μ Nt = Γ' Nt + w0) :
    Nt < Ns ∧ aah_ratio β (aah_a α β) (1 - μ) * ((Γ' Nt + w0) / (κ * ψ)) <
        (Γ' Nt + w0) / (κ * ψ) ∧ (Γ' Nt + w0) / (κ * ψ) < (Γ' Ns + w0) / (κ * ψ) := by
  obtain ⟨hi, -⟩ := hΓ
  have ha := aah_a_pos hα0 hβ0
  have haβ := aah_a_lt_beta hα0 hβ0
  have hB := aah_bracket_pos hβ0 ha (by linarith : 1 - μ ≤ 1) haβ hβ1
  have hB1 := aah_bracket_lt_one hβ0 ha haβ hβ1 (by linarith : 0 < 1 - μ) (by linarith)
  have hen : (β * (κ + 1) - 1) / (1 - β) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  rw [aah_incompleteLHS_eq] at ht
  rw [aah_completeLHS_eq] at hs
  have hC := aah_completeConst_pos hA hβ0 hκ hψ
  obtain ⟨hN, hx⟩ := aah_roots_compare (c := κ * ψ) (mul_pos hC hB) hen (by positivity)
    (fun N hN => ⟨(hi N hN).2.1, (hi N hN).2.2.2.2⟩) (by nlinarith : aah_completeConst A β κ ψ *
      aah_bracket β (aah_a α β) (1 - μ) < aah_completeConst A β κ ψ) hNt hNs ht hs
  have hΓ'pos := (hi Nt hNt).2.2.2.1
  have hxpos : 0 < (Γ' Nt + w0) / (κ * ψ) := by positivity
  have hr := aah_ratio_lt_one hβ0 ha haβ hβ1 (by linarith : 1 - μ ≤ 1)
  exact ⟨hN, by nlinarith, hx⟩

/-- Acemoglu, MS p. 737: as `μ → 1` both brackets of (18.49) go to 1; at `μ = 1` (18.49) is
(18.36) and the incomplete-contract equilibrium coincides with the complete-contract one. -/
theorem aah_incompleteLHS_mu_one (A β κ ψ α N : ℝ) :
    aah_incompleteLHS A β κ ψ α 1 N = aah_completeLHS A β κ ψ N := by
  unfold aah_incompleteLHS; rw [sub_self, aah_bracket_zero, mul_one]

end AAHStatics

section AAHMisc

/-- Acemoglu, (18.27), MS p. 729: with the demand `q = A p^{−1/(1−β)}` (ideal price index 1), the
firm's revenue is `p q = A^{1−β} q^β`. -/
theorem equation_18_27 {A β p : ℝ} (hA : 0 < A) (hβ1 : β < 1) (hp : 0 < p) :
    p * (A * p ^ (-1 / (1 - β))) = A ^ (1 - β) * (A * p ^ (-1 / (1 - β))) ^ β := by
  have h1β : 1 - β ≠ 0 := by linarith
  apply Real.log_injOn_pos (mem_Ioi.2 (by positivity)) (mem_Ioi.2 (by positivity))
  rw [Real.log_mul hp.ne' (by positivity), Real.log_mul hA.ne' (by positivity),
    Real.log_rpow hp, Real.log_mul (by positivity) (by positivity), Real.log_rpow hA,
    Real.log_rpow (by positivity), Real.log_mul hA.ne' (by positivity), Real.log_rpow hp]
  field_simp
  ring

/-- Acemoglu, (18.33)–(18.35), MS pp. 730–731: when the participation constraints (18.34) bind,
`s(j) + τ(j) = w₀ + ψx`, the firm's objective (18.33) with symmetric investments is (18.35). -/
theorem equation_18_34 {A β κ ψ w0 N x : ℝ} {Γ : ℝ → ℝ} :
    A ^ (1 - β) * N ^ (β * (κ + 1)) * x ^ β - N * (w0 + ψ * x) - Γ N =
      aah_completeProfit A β κ ψ w0 Γ N x := by
  unfold aah_completeProfit; ring

/-- **Exercise 18.30 (2)** (MS p. 749): if labour-market clearing pins the technology through
`M Γ₀(N*) = L` with `Γ₀` strictly increasing, then `N*` is determined by `L/M` alone, so contracting
institutions `μ` (and `A`) cannot affect it; their effect is absorbed by the wage. -/
theorem exercise_18_30_2 {M L : ℝ} {Γ0 : ℝ → ℝ} (hM : 0 < M) (hmono : StrictMonoOn Γ0 (Ioi 0))
    {N1 N2 : ℝ} (hN1 : 0 < N1) (hN2 : 0 < N2) (h1 : M * Γ0 N1 = L) (h2 : M * Γ0 N2 = L) :
    N1 = N2 := by
  have : Γ0 N1 = Γ0 N2 := by
    have := h1.trans h2.symm
    exact mul_left_cancel₀ hM.ne' this
  exact hmono.injOn hN1 hN2 this

end AAHMisc

end Acemoglu.TechnologyDiffusion

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# The asymptotic Shapley value and the proof of Proposition 18.10 (Acemoglu, §18.5.4)

MS pp. 739–741. The Shapley value (18.53) is MWG's Definition 22.F.6
(`MWG.WelfareBargaining.shapley`, reused). For the game between the firm (player 0) and `T`
suppliers in which a coalition produces only if it contains the firm, `F_IN(n)` / `F_OUT(n)`
being the revenue of a coalition of the firm and `n` suppliers with / without supplier `j`:

* `shapley_position_formula`: the Shapley value of supplier `j` is
  `(1/((T+1)T)) ∑_{i=1}^T i [F_IN(i) − F_OUT(i−1)]` (the book's counting of the positions of `j` and
  of the firm in a random ordering), proved from MWG's permutation average.
* Riemann sums: `∑_{k<T} k^r / T^{r+1} → 1/(r+1)` (`shapley_powerSum_tendsto`, sum–integral
  comparison with `∫₀^T x^r dx`), the first-order Taylor step
  `(k+1)[(ku+v)^r − (ku)^r]/k^r → r v u^{r−1}` (`shapley_increment_tendsto`), and their combination
  (`shapley_weightedSum_tendsto`).
* `proposition_18_10`: with `T` suppliers each controlling a range `ξ = N/T` of inputs, the
  supplier's Shapley value per unit of range tends, as `T → ∞`, to (18.43),
  `aah_supplierShapley`.
-/

namespace Acemoglu.TechnologyDiffusion

open Real Set Filter Topology Finset

section ShapleyRiemann

/-- Riemann sums for `∫₀¹ z^r dz` (MS p. 741): `∑_{k<T} k^r / T^{r+1} → 1/(r+1)` for `r > 0`, from
`∑_{k<T} k^r ≤ ∫₀^T x^r dx ≤ ∑_{k<T} (k+1)^r`. -/
theorem shapley_powerSum_tendsto {r : ℝ} (hr : 0 < r) :
    Tendsto (fun T : ℕ => (∑ k ∈ range T, (k : ℝ) ^ r) / (T : ℝ) ^ (r + 1)) atTop
      (𝓝 (1 / (r + 1))) := by
  have hmono : ∀ T : ℕ, MonotoneOn (fun x : ℝ => x ^ r) (Icc 0 (0 + (T : ℝ))) :=
    fun T x hx y _ hxy => rpow_le_rpow hx.1 hxy hr.le
  have hint : ∀ T : ℕ, ∫ x in (0 : ℝ)..(T : ℝ), x ^ r = (T : ℝ) ^ (r + 1) / (r + 1) := by
    intro T
    rw [integral_rpow (Or.inl (by linarith)), zero_rpow (by linarith), sub_zero]
  have hup : ∀ T : ℕ, ∑ k ∈ range T, (k : ℝ) ^ r ≤ (T : ℝ) ^ (r + 1) / (r + 1) := by
    intro T
    have := (hmono T).sum_le_integral
    simp only [zero_add] at this
    rwa [hint T] at this
  have hlow : ∀ T : ℕ, (T : ℝ) ^ (r + 1) / (r + 1) ≤ ∑ k ∈ range T, (k : ℝ) ^ r + (T : ℝ) ^ r := by
    intro T
    have h1 := (hmono T).integral_le_sum
    simp only [zero_add] at h1
    rw [hint T] at h1
    have h2 : ∑ i ∈ range T, (((i + 1 : ℕ) : ℝ)) ^ r =
        ∑ k ∈ range T, (k : ℝ) ^ r + (T : ℝ) ^ r := by
      have := sum_range_succ' (fun k : ℕ => (k : ℝ) ^ r) T
      simp only [Nat.cast_zero, zero_rpow hr.ne', add_zero] at this
      rw [← this, sum_range_succ]
    linarith
  have hT : ∀ᶠ T : ℕ in atTop, 1 / (r + 1) - 1 / (T : ℝ) ≤
      (∑ k ∈ range T, (k : ℝ) ^ r) / (T : ℝ) ^ (r + 1) := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
    have hTr : (T : ℝ) ^ (r + 1) = (T : ℝ) ^ r * T := by rw [rpow_add_one hTpos.ne']
    have hpos : 0 < (T : ℝ) ^ (r + 1) := by positivity
    rw [le_div_iff₀ hpos]
    have := hlow T
    have e : (1 / (r + 1) - 1 / (T : ℝ)) * (T : ℝ) ^ (r + 1) =
        (T : ℝ) ^ (r + 1) / (r + 1) - (T : ℝ) ^ r := by
      rw [hTr]; field_simp
    linarith
  have hT2 : ∀ᶠ T : ℕ in atTop, (∑ k ∈ range T, (k : ℝ) ^ r) / (T : ℝ) ^ (r + 1) ≤
      1 / (r + 1) := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
    rw [div_le_iff₀ (by positivity)]
    have := hup T
    rw [div_eq_mul_one_div, mul_comm] at this
    linarith
  have hlim : Tendsto (fun T : ℕ => 1 / (r + 1) - 1 / (T : ℝ)) atTop (𝓝 (1 / (r + 1))) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds hT hT2

/-- The first-order Taylor step of MS p. 740: with `u, v > 0`,
`(k+1)[(ku + v)^r − (ku)^r]/k^r → r v u^{r−1}` as `k → ∞` (the derivative of `(1+h)^r` at 0). -/
theorem shapley_increment_tendsto {r u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Tendsto (fun k : ℕ => ((k : ℝ) + 1) * (((k : ℝ) * u + v) ^ r - ((k : ℝ) * u) ^ r) /
      (k : ℝ) ^ r) atTop (𝓝 (r * v * u ^ (r - 1))) := by
  set f : ℝ → ℝ := fun h => (1 + h) ^ r with hf
  have hd : HasDerivAt f r 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const (p := r) (Or.inl (by norm_num))
    simpa using this
  have hslope := hasDerivAt_iff_tendsto_slope.1 hd
  set h : ℕ → ℝ := fun k => v / (u * k) with hh
  have hh0 : Tendsto h atTop (𝓝 0) := by
    have : Tendsto (fun k : ℕ => (u * (k : ℝ))) atTop atTop :=
      Tendsto.const_mul_atTop hu tendsto_natCast_atTop_atTop
    exact this.const_div_atTop v
  have hhw : Tendsto h atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hh0, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with k hk
    have : (0 : ℝ) < k := by exact_mod_cast hk
    simp only [hh, mem_compl_iff, mem_singleton_iff]
    positivity
  have hs := hslope.comp hhw
  have hk1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1) / k) atTop (𝓝 1) := by
    have : Tendsto (fun k : ℕ => 1 + 1 / (k : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at this
    apply this.congr'
    filter_upwards [eventually_ge_atTop 1] with k hk
    have : (0 : ℝ) < k := by exact_mod_cast hk
    field_simp
  have hprod := (hk1.mul (tendsto_const_nhds (x := u ^ (r - 1) * v))).mul hs
  rw [one_mul, show u ^ (r - 1) * v * r = r * v * u ^ (r - 1) by ring] at hprod
  apply hprod.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  simp only [Function.comp, hh, hf, slope_def_field, sub_zero, add_zero, one_rpow]
  have hku : (k : ℝ) * u + v = (k * u) * (1 + v / (u * k)) := by field_simp
  rw [hku, mul_rpow (by positivity) (by positivity), mul_rpow hkpos.le hu.le]
  have hur : u ^ r = u ^ (r - 1) * u := by rw [← rpow_add_one hu.ne', sub_add_cancel]
  rw [hur]
  have hkr : 0 < (k : ℝ) ^ r := by positivity
  field_simp

/-- Combining the two limits (MS pp. 740–741): with `D_k = (ku + v)^r − (ku)^r`,
`∑_{k<T} (k+1) D_k / T^{r+1} → r v u^{r−1}/(r+1)`. -/
theorem shapley_weightedSum_tendsto {r u v : ℝ} (hr : 0 < r) (hu : 0 < u) (hv : 0 < v) :
    Tendsto (fun T : ℕ => (∑ k ∈ range T, ((k : ℝ) + 1) * (((k : ℝ) * u + v) ^ r -
      ((k : ℝ) * u) ^ r)) / (T : ℝ) ^ (r + 1)) atTop (𝓝 (r * v * u ^ (r - 1) / (r + 1))) := by
  set L := r * v * u ^ (r - 1) with hL
  set c : ℕ → ℝ := fun k => ((k : ℝ) + 1) * (((k : ℝ) * u + v) ^ r - ((k : ℝ) * u) ^ r)
    with hc
  set g : ℕ → ℝ := fun k => (k : ℝ) ^ r with hg
  have hinc := shapley_increment_tendsto (r := r) hu hv
  have ho : (fun k => c k - L * g k) =o[atTop] g := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · have : Tendsto (fun k : ℕ => c k / g k - L) atTop (𝓝 (L - L)) :=
        hinc.sub tendsto_const_nhds
      rw [sub_self] at this
      apply this.congr'
      filter_upwards [eventually_ge_atTop 1] with k hk
      have : (0 : ℝ) < k := by exact_mod_cast hk
      have : g k ≠ 0 := by simp only [hg]; positivity
      field_simp
    · filter_upwards [eventually_ge_atTop 1] with k hk h0
      have : (0 : ℝ) < k := by exact_mod_cast hk
      exact absurd h0 (by simp only [hg]; positivity)
  have hg0 : 0 ≤ g := fun k => by simp only [hg]; positivity
  have hsum_top : Tendsto (fun T => ∑ i ∈ range T, g i) atTop atTop := by
    have h1 : Tendsto (fun T : ℕ => ((T : ℝ) - 1) ^ r) atTop atTop := by
      have : Tendsto (fun T : ℕ => (T : ℝ) - 1) atTop atTop :=
        tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop
      exact (tendsto_rpow_atTop hr).comp this
    apply tendsto_atTop_mono' atTop _ h1
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hmem : T - 1 ∈ range T := mem_range.2 (by omega)
    have := single_le_sum (fun i _ => hg0 i) hmem
    simp only [hg] at this
    rwa [Nat.cast_sub hT, Nat.cast_one] at this
  have hos := (ho.sum_range hg0 hsum_top).tendsto_div_nhds_zero
  have hpow := shapley_powerSum_tendsto hr
  have hcomb := (hpow.const_mul L).add (hos.mul hpow)
  rw [zero_mul, add_zero, ← mul_div_assoc, mul_one] at hcomb
  apply hcomb.congr'
  filter_upwards [eventually_ge_atTop 2] with T hT
  have hpos : 0 < ∑ i ∈ range T, g i := by
    have hmem : 1 ∈ range T := mem_range.2 (by omega)
    have := single_le_sum (fun i _ => hg0 i) hmem
    simp only [hg, Nat.cast_one, one_rpow] at this
    linarith
  have hTpos : (0 : ℝ) < (T : ℝ) ^ (r + 1) := by
    have : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    positivity
  simp only [hg] at hpos ⊢
  rw [sum_sub_distrib, ← mul_sum]
  field_simp
  ring

end ShapleyRiemann

section ShapleyLimit

/-- MS p. 739: revenue `F_IN(n, N; ξ)` of the coalition of the firm and `n` suppliers, supplier `j`
among them, each supplier controlling a range `ξ` of inputs; `j` invests `xj`, the others `xm`, in
each noncontractible activity. -/
noncomputable def shapley_FIN (A β κ α μ N xc xm xj ξ n : ℝ) : ℝ :=
  A ^ (1 - β) * N ^ (β * (κ + 1 - 1 / α)) * xc ^ (β * μ) *
    ((n - 1) * ξ * xm ^ ((1 - μ) * α) + ξ * xj ^ ((1 - μ) * α)) ^ (β / α)

/-- MS p. 739: revenue `F_OUT(n, N; ξ)` of the coalition of the firm and `n` suppliers without
supplier `j`. -/
noncomputable def shapley_FOUT (A β κ α μ N xc xm ξ n : ℝ) : ℝ :=
  A ^ (1 - β) * N ^ (β * (κ + 1 - 1 / α)) * xc ^ (β * μ) * (n * ξ * xm ^ ((1 - μ) * α)) ^ (β / α)

/-- Acemoglu, MS p. 740: the Shapley value of supplier `j` with `T` suppliers, each of range
`ξ = N/T`: `s_j = (1/((T+1)T)) ∑_{i=1}^T i [F_IN(i) − F_OUT(i−1)]` (written with `i = k + 1`). -/
noncomputable def shapley_supplierValue (A β κ α μ N xc xm xj : ℝ) (T : ℕ) : ℝ :=
  1 / (((T : ℝ) + 1) * T) * ∑ k ∈ range T, ((k : ℝ) + 1) *
    (shapley_FIN A β κ α μ N xc xm xj (N / T) ((k : ℝ) + 1) -
      shapley_FOUT A β κ α μ N xc xm (N / T) k)

/-- The limit constant of the asymptotic Shapley value is (18.43); `(β/α)/(β/α + 1) = 1 − γ`. -/
theorem shapley_limit_constant {A β κ α μ N xc xm xj : ℝ} (hA : 0 < A) (hβ : 0 < β)
    (hα : 0 < α) (hN : 0 < N) (hxc : 0 < xc) (hxm : 0 < xm) (hxj : 0 < xj) :
    A ^ (1 - β) * N ^ (β * (κ + 1 - 1 / α)) * xc ^ (β * μ) * N ^ (β / α - 1) *
        (β / α / (β / α + 1) * xj ^ ((1 - μ) * α) * (xm ^ ((1 - μ) * α)) ^ (β / α - 1)) =
      aah_supplierShapley A β κ α μ N xc xm xj := by
  have hg : 1 - aah_gamma α β = β / α / (β / α + 1) := by
    unfold aah_gamma; field_simp; ring
  unfold aah_supplierShapley
  rw [hg]
  have hw : 0 < β / α / (β / α + 1) := by positivity
  generalize β / α / (β / α + 1) = w at hw ⊢
  apply Real.log_injOn_pos (mem_Ioi.2 (by positivity)) (mem_Ioi.2 (by positivity))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hA, Real.log_rpow hN, Real.log_rpow hxc, Real.log_rpow hN, Real.log_rpow hxj,
    Real.log_rpow (by positivity), Real.log_rpow hxm,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hA,
    Real.log_rpow (by positivity), Real.log_div hxj.ne' hxm.ne', Real.log_rpow hxc,
    Real.log_rpow hxm, Real.log_rpow hN]
  field_simp
  ring

/-- **Proposition 18.10 (proof in §18.5.4)**, MS pp. 739–741: as the number `T` of suppliers grows,
each controlling a range `ξ = N/T`, supplier `j`'s Shapley value per unit of range, `s_j/ξ`,
converges to (18.43), `(1−γ)A^{1−β}[x_n(j)/x_n(−j)]^{(1−μ)α}x_c^{βμ}x_n(−j)^{β(1−μ)}N^{β(κ+1)−1}`.
The proof is the book's: first-order Taylor expansion of `F_IN − F_OUT` and the Riemann sum for
`∫₀^N z^{β/α} dz`. -/
theorem proposition_18_10 {A β κ α μ N xc xm xj : ℝ} (hA : 0 < A) (hβ : 0 < β) (hα : 0 < α)
    (hN : 0 < N) (hxc : 0 < xc) (hxm : 0 < xm) (hxj : 0 < xj) :
    Tendsto (fun T : ℕ => shapley_supplierValue A β κ α μ N xc xm xj T / (N / T)) atTop
      (𝓝 (aah_supplierShapley A β κ α μ N xc xm xj)) := by
  set r := β / α with hr
  have hr0 : 0 < r := by positivity
  set u := xm ^ ((1 - μ) * α) with hu
  set v := xj ^ ((1 - μ) * α) with hv
  have hu0 : 0 < u := by positivity
  have hv0 : 0 < v := by positivity
  set C := A ^ (1 - β) * N ^ (β * (κ + 1 - 1 / α)) * xc ^ (β * μ) with hC
  have hW := shapley_weightedSum_tendsto hr0 hu0 hv0
  have hT1 : Tendsto (fun T : ℕ => (T : ℝ) / ((T : ℝ) + 1)) atTop (𝓝 1) := by
    have : Tendsto (fun T : ℕ => 1 - 1 / ((T : ℝ) + 1)) atTop (𝓝 (1 - 0)) := by
      apply tendsto_const_nhds.sub
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using this
    rw [sub_zero] at this
    apply this.congr'
    filter_upwards with T
    have : (0 : ℝ) < (T : ℝ) + 1 := by positivity
    field_simp; ring
  have hlim := (tendsto_const_nhds (x := C * N ^ (r - 1))).mul (hT1.mul hW)
  have hconst : C * N ^ (r - 1) * (1 * (r * v * u ^ (r - 1) / (r + 1))) =
      aah_supplierShapley A β κ α μ N xc xm xj := by
    rw [← shapley_limit_constant hA hβ hα hN hxc hxm hxj]
    simp only [hC, hr, hu, hv]
    ring
  rw [hconst] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hξ : 0 < N / T := by positivity
  have hterm : ∀ k : ℕ, shapley_FIN A β κ α μ N xc xm xj (N / T) ((k : ℝ) + 1) -
      shapley_FOUT A β κ α μ N xc xm (N / T) k =
        C * ((N / T) ^ r * (((k : ℝ) * u + v) ^ r - ((k : ℝ) * u) ^ r)) := by
    intro k
    unfold shapley_FIN shapley_FOUT
    rw [← hr, ← hu, ← hv, ← hC]
    have e1 : ((k : ℝ) + 1 - 1) * (N / T) * u + N / T * v = N / T * ((k : ℝ) * u + v) := by ring
    have e2 : (k : ℝ) * (N / T) * u = N / T * ((k : ℝ) * u) := by ring
    rw [e1, e2, mul_rpow hξ.le (by positivity), mul_rpow hξ.le (by positivity)]
    ring
  unfold shapley_supplierValue
  simp_rw [hterm]
  have hs : ∑ k ∈ range T, ((k : ℝ) + 1) * (C * ((N / T) ^ r * (((k : ℝ) * u + v) ^ r -
      ((k : ℝ) * u) ^ r))) = C * (N / T) ^ r * ∑ k ∈ range T, ((k : ℝ) + 1) *
        (((k : ℝ) * u + v) ^ r - ((k : ℝ) * u) ^ r) := by
    rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
  rw [hs]
  generalize ∑ k ∈ range T, ((k : ℝ) + 1) * (((k : ℝ) * u + v) ^ r - ((k : ℝ) * u) ^ r) = S
  have hTr : (T : ℝ) ^ (r + 1) = (T : ℝ) ^ r * T := by rw [rpow_add_one hTpos.ne']
  have hNr : N ^ (r - 1) = N ^ r / N := by rw [rpow_sub_one hN.ne']
  rw [div_rpow hN.le hTpos.le, hTr, hNr]
  have : (0 : ℝ) < (T : ℝ) ^ r := by positivity
  field_simp

end ShapleyLimit

section ShapleyPosition

open MWG.WelfareBargaining

/-- In an ordering `σ`, the number of predecessors of `i` is its position `σ i`. -/
theorem shapley_card_preds {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (preds σ i).card = (σ i : ℕ) := by
  have : preds σ i = (Finset.Iio (σ i)).map σ.symm.toEmbedding := by
    ext h
    simp [preds, Finset.mem_map_equiv]
  rw [this, card_map, Fin.card_Iio]

/-- Swapping two values `a, a' ≠ b` gives a bijection between the orderings with
`(σ i₀, σ j) = (a, b)` and those with `(σ i₀, σ j) = (a', b)`. -/
theorem shapley_card_pair_swap {n : ℕ} {i0 j a a' b : Fin n} (ha : a ≠ b) (ha' : a' ≠ b) :
    (univ.filter fun σ : Equiv.Perm (Fin n) => σ i0 = a ∧ σ j = b).card =
      (univ.filter fun σ : Equiv.Perm (Fin n) => σ i0 = a' ∧ σ j = b).card := by
  apply Finset.card_nbij' (fun σ => Equiv.swap a a' * σ) (fun σ => Equiv.swap a a' * σ)
  · intro σ hσ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hσ.1, hσ.2, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne ha.symm ha'.symm]
    exact ⟨rfl, rfl⟩
  · intro σ hσ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hσ.1, hσ.2, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne ha.symm ha'.symm]
    exact ⟨rfl, rfl⟩
  · intro σ _; exact Equiv.swap_mul_self_mul a a' σ
  · intro σ _; exact Equiv.swap_mul_self_mul a a' σ

/-- Every position `b` of `j` is equally likely: the orderings with `σ j = b` and with
`σ j = b'` are in bijection. -/
theorem shapley_card_fiber_swap {n : ℕ} {j b b' : Fin n} :
    (univ.filter fun σ : Equiv.Perm (Fin n) => σ j = b).card =
      (univ.filter fun σ : Equiv.Perm (Fin n) => σ j = b').card := by
  apply Finset.card_nbij' (fun σ => Equiv.swap b b' * σ) (fun σ => Equiv.swap b b' * σ)
  · intro σ hσ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
    rw [Equiv.Perm.mul_apply, hσ, Equiv.swap_apply_left]
  · intro σ hσ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
    rw [Equiv.Perm.mul_apply, hσ, Equiv.swap_apply_right]
  · intro σ _; exact Equiv.swap_mul_self_mul b b' σ
  · intro σ _; exact Equiv.swap_mul_self_mul b b' σ

/-- The counting behind MS p. 740: for players `i₀ ≠ j` and positions `a ≠ b`, the number `c` of
orderings with `σ i₀ = a`, `σ j = b` satisfies `c (n − 1) = (n − 1)!` (so `c = (n−2)!`). -/
theorem shapley_card_pair {n : ℕ} {i0 j : Fin n} (hij : i0 ≠ j) {a b : Fin n} (hab : a ≠ b) :
    (univ.filter fun σ : Equiv.Perm (Fin n) => σ i0 = a ∧ σ j = b).card * (n - 1) =
      (n - 1).factorial := by
  have hn : 1 ≤ n := by have := a.isLt; omega
  -- the fibre of `σ j = b`
  have hF : (univ.filter fun σ : Equiv.Perm (Fin n) => σ j = b).card =
      (univ.filter fun σ : Equiv.Perm (Fin n) => σ i0 = a ∧ σ j = b).card * (n - 1) := by
    rw [card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin n) => σ i0) (t := univ)
      (fun _ _ => mem_univ _)]
    rw [← sum_erase_add _ _ (mem_univ b)]
    have hbb : ((univ.filter fun σ : Equiv.Perm (Fin n) => σ j = b).filter fun σ => σ i0 = b).card =
        0 := by
      rw [card_eq_zero, filter_filter, filter_eq_empty_iff]
      rintro σ - ⟨h1, h2⟩
      exact hij (σ.injective (h2.trans h1.symm))
    rw [hbb, add_zero]
    have hconst : ∀ a' ∈ univ.erase b,
        ((univ.filter fun σ : Equiv.Perm (Fin n) => σ j = b).filter fun σ => σ i0 = a').card =
          (univ.filter fun σ : Equiv.Perm (Fin n) => σ i0 = a ∧ σ j = b).card := by
      intro a' ha'
      rw [filter_filter]
      have : (fun σ : Equiv.Perm (Fin n) => σ j = b ∧ σ i0 = a') =
          (fun σ : Equiv.Perm (Fin n) => σ i0 = a' ∧ σ j = b) := by
        funext σ; exact propext and_comm
      simp only [this]
      exact shapley_card_pair_swap (ne_of_mem_erase ha') hab
    rw [sum_congr rfl hconst, sum_const, card_erase_of_mem (mem_univ b), card_univ,
      Fintype.card_fin, smul_eq_mul, mul_comm]
  have hsum : ∑ b' : Fin n, (univ.filter fun σ : Equiv.Perm (Fin n) => σ j = b').card =
      n.factorial := by
    rw [← card_eq_sum_card_fiberwise (fun _ _ => mem_univ _), card_univ, Fintype.card_perm,
      Fintype.card_fin]
  have hall : ∀ b' : Fin n, (univ.filter fun σ : Equiv.Perm (Fin n) => σ j = b').card =
      (univ.filter fun σ : Equiv.Perm (Fin n) => σ j = b).card := fun b' => shapley_card_fiber_swap
  rw [sum_congr rfl fun b' _ => hall b', sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  rw [← hF]
  have h2 : n * (n - 1).factorial = n.factorial := Nat.mul_factorial_pred (by omega)
  have : n * (univ.filter fun σ : Equiv.Perm (Fin n) => σ j = b).card = n * (n - 1).factorial := by
    rw [hsum, h2]
  exact Nat.eq_of_mul_eq_mul_left (by omega) this

/-- Acemoglu, MS p. 739: the coalitional game between the firm (player 0) and `T` suppliers. A
coalition produces only if it contains the firm; with `n` suppliers it is worth `F_IN(n)` if
supplier `j` is among them and `F_OUT(n)` otherwise. -/
noncomputable def shapley_aahGame (T : ℕ) (j : Fin (T + 1)) (FIN FOUT : ℕ → ℝ) :
    Game (T + 1) :=
  fun S => if (0 : Fin (T + 1)) ∈ S then (if j ∈ S then FIN (S.card - 1) else FOUT (S.card - 1))
    else 0

/-- **Acemoglu, (18.53) and the position formula of MS p. 740**: in the game `shapley_aahGame`,
the Shapley value (MWG Definition 22.F.6) of supplier `j ≠ 0` is
`(1/((T+1)T)) ∑_{i=1}^T i [F_IN(i) − F_OUT(i−1)]`. -/
theorem shapley_position_formula (T : ℕ) (hT : 1 ≤ T) (j : Fin (T + 1)) (hj : j ≠ 0)
    (FIN FOUT : ℕ → ℝ) :
    shapley (shapley_aahGame T j FIN FOUT) j =
      1 / (((T : ℝ) + 1) * T) * ∑ k ∈ range T, ((k : ℝ) + 1) * (FIN (k + 1) - FOUT k) := by
  set g : ℕ → ℝ := fun k => FIN k - FOUT (k - 1) with hg
  -- the marginal contribution
  have hmarg : ∀ σ : Equiv.Perm (Fin (T + 1)), margContrib (shapley_aahGame T j FIN FOUT) σ j =
      if σ 0 < σ j then g (σ j) else 0 := by
    intro σ
    have hjP : j ∉ preds σ j := by simp [preds]
    have h0 : (0 : Fin (T + 1)) ∈ preds σ j ↔ σ 0 < σ j := by simp [preds]
    have h0' : (0 : Fin (T + 1)) ∈ insert j (preds σ j) ↔ σ 0 < σ j := by
      rw [Finset.mem_insert, h0]; exact ⟨fun h => h.resolve_left (Ne.symm hj), Or.inr⟩
    have hc : (insert j (preds σ j)).card = (σ j : ℕ) + 1 := by
      rw [card_insert_of_notMem hjP, shapley_card_preds]
    unfold margContrib shapley_aahGame
    simp only [h0, h0', Finset.mem_insert_self, ite_true, hjP, ite_false, hc, shapley_card_preds,
      Nat.add_sub_cancel, hg]
    split_ifs <;> simp
  -- the count of orderings
  have hcount : ∀ a b : Fin (T + 1), a < b →
      (univ.filter fun σ : Equiv.Perm (Fin (T + 1)) => (σ 0, σ j) = (a, b)).card * T =
        T.factorial := by
    intro a b hab
    have := shapley_card_pair (Ne.symm hj) (ne_of_lt hab)
    simpa [Prod.mk.injEq] using this
  have hsum : ∑ σ : Equiv.Perm (Fin (T + 1)), margContrib (shapley_aahGame T j FIN FOUT) σ j =
      ((T.factorial : ℕ) : ℝ) / (T : ℝ) * ∑ b : Fin (T + 1), (b : ℝ) * g b := by
    simp_rw [hmarg]
    rw [← sum_fiberwise univ (fun σ : Equiv.Perm (Fin (T + 1)) => (σ 0, σ j))]
    have hin : ∀ p : Fin (T + 1) × Fin (T + 1),
        ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin (T + 1)) => (σ 0, σ j) = p),
          (if σ 0 < σ j then g (σ j) else 0) =
          (univ.filter fun σ : Equiv.Perm (Fin (T + 1)) => (σ 0, σ j) = p).card *
            (if p.1 < p.2 then g p.2 else 0) := by
      intro p
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_congr rfl
      intro σ hσ
      rw [mem_filter] at hσ
      rw [← hσ.2]
    rw [sum_congr rfl fun p _ => hin p, Fintype.sum_prod_type]
    have hrow : ∀ b : Fin (T + 1), ∑ a : Fin (T + 1),
        ((univ.filter fun σ : Equiv.Perm (Fin (T + 1)) => (σ 0, σ j) = (a, b)).card : ℝ) *
          (if a < b then g b else 0) =
            ((T.factorial : ℕ) : ℝ) / (T : ℝ) * ((b : ℝ) * g b) := by
      intro b
      have hterm : ∀ a : Fin (T + 1),
          ((univ.filter fun σ : Equiv.Perm (Fin (T + 1)) => (σ 0, σ j) = (a, b)).card : ℝ) *
            (if a < b then g b else 0) =
              if a < b then ((T.factorial : ℕ) : ℝ) / (T : ℝ) * g b else 0 := by
        intro a
        split_ifs with hab
        · have h := hcount a b hab
          have hpos : (T : ℝ) ≠ 0 := by exact_mod_cast (by omega : T ≠ 0)
          have h' : ((univ.filter fun σ : Equiv.Perm (Fin (T + 1)) =>
              (σ 0, σ j) = (a, b)).card : ℝ) = ((T.factorial : ℕ) : ℝ) / (T : ℝ) := by
            rw [eq_div_iff hpos]; exact_mod_cast h
          rw [h']
        · ring
      rw [sum_congr rfl fun a _ => hterm a, ← sum_filter, sum_const]
      have hcard : (univ.filter fun a : Fin (T + 1) => a < b).card = (b : ℕ) := by
        have : (univ.filter fun a : Fin (T + 1) => a < b) = Finset.Iio b := by
          ext; simp
        rw [this, Fin.card_Iio]
      rw [hcard, nsmul_eq_mul]
      ring
    rw [sum_comm, sum_congr rfl fun b _ => hrow b, ← mul_sum]
  unfold shapley
  rw [hsum]
  -- reindex the sum over positions
  have hre : ∑ b : Fin (T + 1), (b : ℝ) * g b =
      ∑ k ∈ range T, ((k : ℝ) + 1) * (FIN (k + 1) - FOUT k) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (k : ℝ) * g k) (T + 1), sum_range_succ']
    simp [hg]
  rw [hre]
  have hfac : (((T + 1).factorial : ℕ) : ℝ) = ((T : ℝ) + 1) * (T.factorial : ℕ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hfac]
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hf : (0 : ℝ) < ((T.factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos _
  field_simp

/-- The Shapley value of §18.5.4 is MWG's: `shapley_supplierValue` is the Shapley value (18.53) of
supplier `j` in the game with the revenues `F_IN`, `F_OUT` of MS p. 739 and `ξ = N/T`. -/
theorem equation_18_53 (A β κ α μ N xc xm xj : ℝ) (T : ℕ) (hT : 1 ≤ T) (j : Fin (T + 1))
    (hj : j ≠ 0) :
    shapley (shapley_aahGame T j (fun n => shapley_FIN A β κ α μ N xc xm xj (N / T) n)
        (fun n => shapley_FOUT A β κ α μ N xc xm (N / T) n)) j =
      shapley_supplierValue A β κ α μ N xc xm xj T := by
  rw [shapley_position_formula T hT j hj]
  unfold shapley_supplierValue
  push_cast
  rfl

end ShapleyPosition

end Acemoglu.TechnologyDiffusion

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The saddle path of the non-autonomous diffusion Ramsey system, local part (Prop 18.3)

Acemoglu, *Introduction to Modern Economic Growth*, Proposition 18.3, MS pp. 709–710,
Exercise 18.8 (2), p. 745, Exercise 18.9 (3), p. 746.

The normalised system `k̇ = f(k) − c − (n + gⱼ(t) + δ)k`, `ċ/c = (f'(k) − δ − ρ)/θ − gⱼ(t)` is
non-autonomous through `gⱼ(t) = σ(1/a(t) − 1) + λ`. Since `a(t) − a* = (a(0) − a*)e^{−βt}`,
`β = σ + g − λ`, the perturbation `gⱼ(t) − g` is a smooth function `φ(q)` of
`q(t) = e^{−βt/2}` with `φ(0) = φ'(0) = 0` (`dslPhi`). So in deviations `x = k − k*`,
`y = c − c*` the triple `(q, x, y)` solves an **autonomous** system with linear part
`diag(−β/2) ⊕ [[d, −1], [b, 0]]` (`d = ρ − n − (1 − θ)g`, `b = c* f''(k*)/θ < 0`): a hyperbolic
point with a two-dimensional stable manifold, which is a graph over `(q, x)`.

* `dsl_exp_diagonal`, `dsl_dichotomy`: the exponential dichotomy of a diagonal `3 × 3` matrix,
  with coordinate projections and `K = 1`.
* `dslSmallLip`, `dslLocLip` and their calculus (`dsl_small1`, `dslSmallLip_mul`, ...):
  Lipschitz near the origin with an arbitrarily small (resp. some) constant.
* `dsl_planar_local`: asymptotically autonomous planar saddle, local stable manifold, from
  OptimalControl's `lyapunovPerron_stable` (in eigen-coordinates, with the nonlinearity clamped
  to a small box) and the intermediate value theorem along the stable directions.
* `diffusionSaddleStatement_local`: **the local saddle path of Proposition 18.3 for the
  country's own `gⱼ(·)`**: for `T ≥ T₀` and `|k(T) − k*| ≤ η`, a solution on `[T, ∞)`
  converging to `(k*, c*)` (`diffusionSaddleLocalStatement`). Needs `f''(k*) < 0` (the book's
  Assumption 1; not part of `CassPrimitives`), no condition on `a(0)`.
* `proposition_18_3_local` (= Exercise 18.8 (2), local), `exercise_18_9_3_local`;
  non-vacuity: `dsl_cobbDouglas_second_neg`, `proposition_18_3_local_instance`.

The global statement `diffusionSaddleStatement` (from every `k(0) > 0` at date 0) is proved in
`DiffusionSaddleGlobal` by a shooting argument.
-/

namespace Acemoglu.TechnologyDiffusion

open Set Filter Topology NormedSpace Matrix
open Acemoglu.DifferentialEquations Acemoglu.OptimalControl RamseyCassKoopmans AKMM.ContinuousTime
open scoped NNReal

section DiffusionSaddleLocal

/-- The exponential of a diagonal matrix acting on `ℝ³` is the diagonal of scalar
exponentials (both sides solve `ẋ = Lx`, `x(0) = v`). -/
theorem dsl_exp_diagonal (d : Fin 3 → ℝ) (t : ℝ) (v : Fin 3 → ℝ) :
    exp (t • matrixCLM (Matrix.diagonal d)) v = fun i => Real.exp (d i * t) * v i := by
  set L := matrixCLM (Matrix.diagonal d)
  have hL : ∀ w : Fin 3 → ℝ, L w = fun i => d i * w i := fun w => by
    funext i
    change (Matrix.diagonal d *ᵥ w) i = _
    rw [Matrix.mulVec_diagonal]
  have hf : ∀ s : ℝ, HasDerivAt (fun s => exp (s • L) v) (L (exp (s • L) v)) s := fun s =>
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) L s).clm_apply (hasDerivAt_const s v)
      |>.congr_deriv (by simp)
  have hg : ∀ s : ℝ, HasDerivAt (fun s => fun i => Real.exp (d i * s) * v i)
      (L (fun i => Real.exp (d i * s) * v i)) s := fun s => by
    rw [hL]
    refine hasDerivAt_pi.2 fun i => ?_
    have := (((hasDerivAt_id s).const_mul (d i)).exp).mul_const (v i)
    refine this.congr_deriv ?_
    simp only [id]
    ring
  have := ODE_solution_unique_univ (v := fun _ => L) (s := fun _ => univ) (K := ‖L‖₊)
    (f := fun s => exp (s • L) v) (g := fun s => fun i => Real.exp (d i * s) * v i) (t₀ := 0)
    (fun _ => L.lipschitzWith.lipschitzOnWith) (fun s => ⟨hf s, trivial⟩)
    (fun s => ⟨hg s, trivial⟩) (by
      simp only [zero_smul, NormedSpace.exp_zero, mul_zero, Real.exp_zero, one_mul]
      rfl)
  exact congrFun this t

theorem dsl_diag_apply (d v : Fin 3 → ℝ) :
    matrixCLM (Matrix.diagonal d) v = fun i => d i * v i := by
  funext i
  change (Matrix.diagonal d *ᵥ v) i = _
  rw [Matrix.mulVec_diagonal]

/-- A scalar bound `|c| ≤ B` on one coordinate, in the sup norm of `ℝ³`. -/
theorem dsl_coord_bound {c B : ℝ} (hc : |c| ≤ B) (v : Fin 3 → ℝ) (i : Fin 3) :
    ‖c * v i‖ ≤ B * ‖v‖ := by
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul hc (norm_le_pi_norm v i) (norm_nonneg _) ((abs_nonneg c).trans hc)

/-- The exponential dichotomy of `diag(l₀, l₁, l₂)` with `l₀, l₁ ≤ −α < 0 < α ≤ l₂`, with the
coordinate projections `P_s = diag(1, 1, 0)`, `P_u = diag(0, 0, 1)` and constant `K = 1`. -/
theorem dsl_dichotomy {l0 l1 l2 α : ℝ} (h0 : l0 ≤ -α) (h1 : l1 ≤ -α) (h2 : α ≤ l2) :
    let L := matrixCLM (Matrix.diagonal ![l0, l1, l2])
    let Ps := matrixCLM (Matrix.diagonal ![(1 : ℝ), 1, 0])
    let Pu := matrixCLM (Matrix.diagonal ![(0 : ℝ), 0, 1])
    (∀ v, Ps v + Pu v = v) ∧ (∀ v, Ps (Ps v) = Ps v) ∧ (∀ v, Pu (Pu v) = Pu v) ∧
    (∀ (t : ℝ) v, Pu (exp (t • L) v) = exp (t • L) (Pu v)) ∧
    (∀ τ, 0 ≤ τ → ∀ v, ‖exp (τ • L) (Ps v)‖ ≤ 1 * Real.exp (-α * τ) * ‖v‖) ∧
    (∀ τ, 0 ≤ τ → ∀ v, ‖exp ((-τ) • L) (Pu v)‖ ≤ 1 * Real.exp (-α * τ) * ‖v‖) := by
  intro L Ps Pu
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_, fun t v => ?_, fun τ hτ v => ?_,
    fun τ hτ v => ?_⟩
  · simp only [Ps, Pu, dsl_diag_apply]
    funext i
    fin_cases i <;> simp
  · simp only [Ps, dsl_diag_apply]
    funext i
    fin_cases i <;> simp
  · simp only [Pu, dsl_diag_apply]
    funext i
    fin_cases i <;> simp
  · simp only [L, Pu, dsl_diag_apply, dsl_exp_diagonal]
    funext i
    fin_cases i <;> simp
  · simp only [L, Ps, dsl_diag_apply, dsl_exp_diagonal]
    have hE : ∀ l, l ≤ -α → |Real.exp (l * τ)| ≤ Real.exp (-α * τ) := fun l hl => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (by nlinarith)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [one_mul]
    fin_cases i
    · simpa [mul_one] using dsl_coord_bound (hE l0 h0) v 0
    · simpa [mul_one] using dsl_coord_bound (hE l1 h1) v 1
    · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, mul_zero, zero_mul, norm_zero]
      positivity
  · simp only [L, Pu, dsl_diag_apply, dsl_exp_diagonal]
    have hE : |Real.exp (l2 * -τ)| ≤ Real.exp (-α * τ) := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (by nlinarith)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [one_mul]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, mul_zero, zero_mul,
        norm_zero]
      positivity
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero,
        zero_mul, norm_zero]
      positivity
    · simpa [mul_one] using dsl_coord_bound hE v 2

/-- Uniqueness for `q̇ = cq` forward in time: `q(t) = q(0)e^{ct}` for `t ≥ 0`. -/
theorem dsl_linear_unique {q : ℝ → ℝ} {c : ℝ} (hq : ∀ t, 0 ≤ t → HasDerivAt q (c * q t) t)
    {t : ℝ} (ht : 0 ≤ t) : q t = q 0 * Real.exp (c * t) := by
  set F := fun s => q s * Real.exp (-(c * s))
  have hF : ∀ s, 0 ≤ s → HasDerivAt F 0 s := fun s hs => by
    have := (hq s hs).mul ((((hasDerivAt_id s).const_mul c).neg).exp)
    refine this.congr_deriv ?_
    simp only [id]
    ring
  have hc := constant_of_has_deriv_right_zero (f := F) (a := 0) (b := t)
    (fun s hs => (hF s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hF s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  simp only [F, mul_zero, neg_zero, Real.exp_zero, mul_one] at hc
  rw [← hc, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- `F(q, x, y)` is Lipschitz near the origin with an arbitrarily small constant (on a small
enough box `|q|, |x|, |y| ≤ R`, sup distance). -/
def dslSmallLip (F : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ ε, 0 < ε → ∃ R, 0 < R ∧ ∀ q x y q' x' y' : ℝ, |q| ≤ R → |x| ≤ R → |y| ≤ R → |q'| ≤ R →
    |x'| ≤ R → |y'| ≤ R →
    |F q x y - F q' x' y'| ≤ ε * max (max |q - q'| |x - x'|) |y - y'|

/-- `F(q, x, y)` is Lipschitz on some box around the origin. -/
def dslLocLip (F : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ M R, 0 ≤ M ∧ 0 < R ∧ ∀ q x y q' x' y' : ℝ, |q| ≤ R → |x| ≤ R → |y| ≤ R → |q'| ≤ R →
    |x'| ≤ R → |y'| ≤ R →
    |F q x y - F q' x' y'| ≤ M * max (max |q - q'| |x - x'|) |y - y'|


/-- Eigen-coordinates of the planar saddle: `x = s + w/4`. -/
noncomputable def dslX (z : Fin 3 → ℝ) : ℝ := z 1 + z 2 / 4

/-- Eigen-coordinates of the planar saddle: `y = νs − μw/4`. -/
noncomputable def dslY (μ ν : ℝ) (z : Fin 3 → ℝ) : ℝ := ν * z 1 - μ * z 2 / 4

/-- The nonlinearity `(0, N_s, N_w)` in eigen-coordinates `z = (q, s, w)`. -/
noncomputable def dslN (F1 F2 : ℝ → ℝ → ℝ → ℝ) (μ ν : ℝ) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![0, (μ * F1 (z 0) (dslX z) (dslY μ ν z) + F2 (z 0) (dslX z) (dslY μ ν z)) / (μ + ν),
    4 * (ν * F1 (z 0) (dslX z) (dslY μ ν z) - F2 (z 0) (dslX z) (dslY μ ν z)) / (μ + ν)]

theorem dsl_comp_le (z : Fin 3 → ℝ) (i : Fin 3) : |z i| ≤ ‖z‖ := by
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm z i

theorem dsl_coords_le {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) (z : Fin 3 → ℝ) :
    |z 0| ≤ (2 + μ + ν) * ‖z‖ ∧ |dslX z| ≤ (2 + μ + ν) * ‖z‖ ∧
      |dslY μ ν z| ≤ (2 + μ + ν) * ‖z‖ := by
  have a0 := dsl_comp_le z 0
  have a1 := dsl_comp_le z 1
  have a2 := dsl_comp_le z 2
  have hz := norm_nonneg z
  refine ⟨by nlinarith, ?_, ?_⟩
  · unfold dslX
    calc |z 1 + z 2 / 4| ≤ |z 1| + |z 2 / 4| := abs_add_le _ _
      _ = |z 1| + |z 2| / 4 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      _ ≤ (2 + μ + ν) * ‖z‖ := by nlinarith
  · unfold dslY
    calc |ν * z 1 - μ * z 2 / 4| ≤ |ν * z 1| + |μ * z 2 / 4| := abs_sub _ _
      _ = ν * |z 1| + μ * |z 2| / 4 := by
          rw [abs_mul, abs_div, abs_mul, abs_of_pos hν, abs_of_pos hμ,
            abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      _ ≤ (2 + μ + ν) * ‖z‖ := by nlinarith [mul_le_mul_of_nonneg_left a1 hν.le,
          mul_le_mul_of_nonneg_left a2 hμ.le]

theorem dsl_combo {u v E p S : ℝ} (hS : 0 < S) (hp : 0 ≤ p) (hpm : p ≤ S) (hu : |u| ≤ E)
    (hv : |v| ≤ E) :
    |(p * u + v) / S| ≤ 4 * (S + 1) / S * E ∧ |4 * (p * u - v) / S| ≤ 4 * (S + 1) / S * E := by
  have hE : 0 ≤ E := (abs_nonneg u).trans hu
  have hpu : |p * u| ≤ S * E := by
    rw [abs_mul, abs_of_nonneg hp]
    exact mul_le_mul hpm hu (abs_nonneg _) hS.le
  have k1 : |p * u + v| ≤ (S + 1) * E := by
    have := abs_add_le (p * u) v
    nlinarith
  have k2 : |p * u - v| ≤ (S + 1) * E := by
    have := abs_sub (p * u) v
    nlinarith
  have e : 4 * (S + 1) / S * E = 4 * ((S + 1) * E) / S := by ring
  rw [e]
  constructor
  · rw [abs_div, abs_of_pos hS]
    exact div_le_div_of_nonneg_right (by nlinarith) hS.le
  · rw [abs_div, abs_of_pos hS, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact div_le_div_of_nonneg_right (by nlinarith) hS.le

/-- The nonlinearity `dslN` is Lipschitz with constant `C₃ε₀C₁` on the box where the coordinates
`(q, x, y)` stay within `R`, if `F₁, F₂` are `ε₀`-Lipschitz on the `R`-box. -/
theorem dsl_N_lipschitz {F1 F2 : ℝ → ℝ → ℝ → ℝ} {μ ν ε0 R : ℝ} (hμ : 0 < μ) (hν : 0 < ν)
    (hε0 : 0 ≤ ε0)
    (hF1 : ∀ q x y q' x' y' : ℝ, |q| ≤ R → |x| ≤ R → |y| ≤ R → |q'| ≤ R → |x'| ≤ R →
      |y'| ≤ R → |F1 q x y - F1 q' x' y'| ≤ ε0 * max (max |q - q'| |x - x'|) |y - y'|)
    (hF2 : ∀ q x y q' x' y' : ℝ, |q| ≤ R → |x| ≤ R → |y| ≤ R → |q'| ≤ R → |x'| ≤ R →
      |y'| ≤ R → |F2 q x y - F2 q' x' y'| ≤ ε0 * max (max |q - q'| |x - x'|) |y - y'|)
    {z z' : Fin 3 → ℝ} (hz : (2 + μ + ν) * ‖z‖ ≤ R) (hz' : (2 + μ + ν) * ‖z'‖ ≤ R) :
    ‖dslN F1 F2 μ ν z - dslN F1 F2 μ ν z'‖ ≤
      4 * (μ + ν + 1) / (μ + ν) * (ε0 * ((2 + μ + ν) * ‖z - z'‖)) := by
  obtain ⟨a0, a1, a2⟩ := dsl_coords_le hμ hν z
  obtain ⟨b0, b1, b2⟩ := dsl_coords_le hμ hν z'
  obtain ⟨d0, d1, d2⟩ := dsl_coords_le hμ hν (z - z')
  have eX : dslX z - dslX z' = dslX (z - z') := by simp only [dslX, Pi.sub_apply]; ring
  have eY : dslY μ ν z - dslY μ ν z' = dslY μ ν (z - z') := by
    simp only [dslY, Pi.sub_apply]; ring
  have hmax : max (max |z 0 - z' 0| |dslX z - dslX z'|) |dslY μ ν z - dslY μ ν z'| ≤
      (2 + μ + ν) * ‖z - z'‖ := by
    rw [eX, eY]
    simp only [Pi.sub_apply] at d0
    exact max_le (max_le d0 d1) d2
  have k1 := (hF1 _ _ _ _ _ _ (a0.trans hz) (a1.trans hz) (a2.trans hz) (b0.trans hz')
    (b1.trans hz') (b2.trans hz')).trans (mul_le_mul_of_nonneg_left hmax hε0)
  have k2 := (hF2 _ _ _ _ _ _ (a0.trans hz) (a1.trans hz) (a2.trans hz) (b0.trans hz')
    (b1.trans hz') (b2.trans hz')).trans (mul_le_mul_of_nonneg_left hmax hε0)
  have hS : 0 < μ + ν := by linarith
  have hs1 := (dsl_combo (p := μ) hS hμ.le (by linarith) k1 k2).1
  have hs2 := (dsl_combo (p := ν) hS hν.le (by linarith) k1 k2).2
  have hE : 0 ≤ 4 * (μ + ν + 1) / (μ + ν) * (ε0 * ((2 + μ + ν) * ‖z - z'‖)) := by positivity
  refine (pi_norm_le_iff_of_nonneg hE).2 fun i => ?_
  rw [Real.norm_eq_abs]
  fin_cases i
  · simp only [dslN, Fin.zero_eta, Fin.isValue, Pi.sub_apply, Matrix.cons_val_zero, sub_self,
      abs_zero]
    exact hE
  · simp only [dslN, Fin.mk_one, Fin.isValue, Pi.sub_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [show (μ * F1 (z 0) (dslX z) (dslY μ ν z) + F2 (z 0) (dslX z) (dslY μ ν z)) / (μ + ν) -
        (μ * F1 (z' 0) (dslX z') (dslY μ ν z') + F2 (z' 0) (dslX z') (dslY μ ν z')) / (μ + ν) =
        (μ * (F1 (z 0) (dslX z) (dslY μ ν z) - F1 (z' 0) (dslX z') (dslY μ ν z')) +
          (F2 (z 0) (dslX z) (dslY μ ν z) - F2 (z' 0) (dslX z') (dslY μ ν z'))) / (μ + ν) by
        ring]
    linarith
  · simp only [dslN, Fin.reduceFinMk, Fin.isValue, Pi.sub_apply, Matrix.cons_val]
    rw [show 4 * (ν * F1 (z 0) (dslX z) (dslY μ ν z) - F2 (z 0) (dslX z) (dslY μ ν z)) /
        (μ + ν) - 4 * (ν * F1 (z' 0) (dslX z') (dslY μ ν z') -
          F2 (z' 0) (dslX z') (dslY μ ν z')) / (μ + ν) =
        4 * (ν * (F1 (z 0) (dslX z) (dslY μ ν z) - F1 (z' 0) (dslX z') (dslY μ ν z')) -
          (F2 (z 0) (dslX z) (dslY μ ν z) - F2 (z' 0) (dslX z') (dslY μ ν z'))) / (μ + ν) by
        ring]
    linarith

/-- Mean value inequality on `[−R, R]`. -/
theorem dsl_lip1_of_deriv {h h' : ℝ → ℝ} {R M : ℝ}
    (hd : ∀ x, |x| ≤ R → HasDerivAt h (h' x) x) (hb : ∀ x, |x| ≤ R → |h' x| ≤ M)
    {x x' : ℝ} (hx : |x| ≤ R) (hx' : |x'| ≤ R) : |h x - h x'| ≤ M * |x - x'| := by
  have hmem : ∀ z, |z| ≤ R → z ∈ Icc (-R) R := fun z hz => abs_le.1 hz
  have k := (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := h) (f' := h') (C := M)
    (fun z hz => (hd z (abs_le.2 hz)).hasDerivWithinAt)
    (fun z hz => by rw [Real.norm_eq_abs]; exact hb z (abs_le.2 hz)) (hmem x' hx') (hmem x hx)
  simpa only [Real.norm_eq_abs] using k

/-- A function whose derivative is continuous at `0` and vanishes there is Lipschitz near `0`
with an arbitrarily small constant. -/
theorem dsl_small1 {h h' : ℝ → ℝ} {R1 : ℝ} (hR1 : 0 < R1)
    (hd : ∀ x, |x| < R1 → HasDerivAt h (h' x) x) (hc : ContinuousAt h' 0) (h0 : h' 0 = 0) :
    ∀ ε, 0 < ε → ∃ R, 0 < R ∧ ∀ x x', |x| ≤ R → |x'| ≤ R → |h x - h x'| ≤ ε * |x - x'| := by
  intro ε hε
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuousAt_iff.1 hc ε hε
  refine ⟨min (δ / 2) (R1 / 2), by positivity, fun x x' hx hx' => ?_⟩
  have hm1 : min (δ / 2) (R1 / 2) ≤ δ / 2 := min_le_left _ _
  have hm2 : min (δ / 2) (R1 / 2) ≤ R1 / 2 := min_le_right _ _
  refine dsl_lip1_of_deriv (R := min (δ / 2) (R1 / 2)) (fun z hz => hd z (by linarith))
    (fun z hz => ?_) hx hx'
  have := hδb (x := z) (by rw [Real.dist_eq, sub_zero]; linarith)
  rw [Real.dist_eq, h0, sub_zero] at this
  exact this.le

/-- A function whose derivative is continuous at `0` is Lipschitz near `0`. -/
theorem dsl_loc1 {h h' : ℝ → ℝ} {R1 : ℝ} (hR1 : 0 < R1)
    (hd : ∀ x, |x| < R1 → HasDerivAt h (h' x) x) (hc : ContinuousAt h' 0) :
    ∃ M R, 0 ≤ M ∧ 0 < R ∧ ∀ x x', |x| ≤ R → |x'| ≤ R → |h x - h x'| ≤ M * |x - x'| := by
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuousAt_iff.1 hc 1 one_pos
  refine ⟨|h' 0| + 1, min (δ / 2) (R1 / 2), by positivity, by positivity, fun x x' hx hx' => ?_⟩
  have hm1 : min (δ / 2) (R1 / 2) ≤ δ / 2 := min_le_left _ _
  have hm2 : min (δ / 2) (R1 / 2) ≤ R1 / 2 := min_le_right _ _
  refine dsl_lip1_of_deriv (R := min (δ / 2) (R1 / 2)) (fun z hz => hd z (by linarith))
    (fun z hz => ?_) hx hx'
  have := hδb (x := z) (by rw [Real.dist_eq, sub_zero]; linarith)
  rw [Real.dist_eq] at this
  have := abs_sub_abs_le_abs_sub (h' z) (h' 0)
  linarith

theorem dsl_max_ge1 (a b c : ℝ) : a ≤ max (max a b) c := (le_max_left _ _).trans (le_max_left _ _)
theorem dsl_max_ge2 (a b c : ℝ) : b ≤ max (max a b) c :=
  (le_max_right _ _).trans (le_max_left _ _)
theorem dsl_max_ge3 (a b c : ℝ) : c ≤ max (max a b) c := le_max_right _ _

theorem dslSmallLip_of_x {h : ℝ → ℝ}
    (hh : ∀ ε, 0 < ε → ∃ R, 0 < R ∧ ∀ x x', |x| ≤ R → |x'| ≤ R → |h x - h x'| ≤ ε * |x - x'|) :
    dslSmallLip fun _ x _ => h x := by
  intro ε hε
  obtain ⟨R, hR, hb⟩ := hh ε hε
  exact ⟨R, hR, fun q x y q' x' y' _ hx _ _ hx' _ => (hb x x' hx hx').trans
    (mul_le_mul_of_nonneg_left (dsl_max_ge2 _ _ _) hε.le)⟩

theorem dslSmallLip_of_q {h : ℝ → ℝ}
    (hh : ∀ ε, 0 < ε → ∃ R, 0 < R ∧ ∀ x x', |x| ≤ R → |x'| ≤ R → |h x - h x'| ≤ ε * |x - x'|) :
    dslSmallLip fun q _ _ => h q := by
  intro ε hε
  obtain ⟨R, hR, hb⟩ := hh ε hε
  exact ⟨R, hR, fun q x y q' x' y' hq _ _ hq' _ _ => (hb q q' hq hq').trans
    (mul_le_mul_of_nonneg_left (dsl_max_ge1 _ _ _) hε.le)⟩

theorem dslLocLip_of_x {h : ℝ → ℝ}
    (hh : ∃ M R, 0 ≤ M ∧ 0 < R ∧ ∀ x x', |x| ≤ R → |x'| ≤ R → |h x - h x'| ≤ M * |x - x'|) :
    dslLocLip fun _ x _ => h x := by
  obtain ⟨M, R, hM, hR, hb⟩ := hh
  exact ⟨M, R, hM, hR, fun q x y q' x' y' _ hx _ _ hx' _ => (hb x x' hx hx').trans
    (mul_le_mul_of_nonneg_left (dsl_max_ge2 _ _ _) hM)⟩

theorem dslLocLip_of_q {h : ℝ → ℝ}
    (hh : ∃ M R, 0 ≤ M ∧ 0 < R ∧ ∀ x x', |x| ≤ R → |x'| ≤ R → |h x - h x'| ≤ M * |x - x'|) :
    dslLocLip fun q _ _ => h q := by
  obtain ⟨M, R, hM, hR, hb⟩ := hh
  exact ⟨M, R, hM, hR, fun q x y q' x' y' hq _ _ hq' _ _ => (hb q q' hq hq').trans
    (mul_le_mul_of_nonneg_left (dsl_max_ge1 _ _ _) hM)⟩

theorem dslLocLip_x : dslLocLip fun _ x _ => x :=
  ⟨1, 1, zero_le_one, one_pos, fun q x y q' x' y' _ _ _ _ _ _ => by
    rw [one_mul]; exact dsl_max_ge2 _ _ _⟩

theorem dslLocLip_y : dslLocLip fun _ _ y => y :=
  ⟨1, 1, zero_le_one, one_pos, fun q x y q' x' y' _ _ _ _ _ _ => by
    rw [one_mul]; exact dsl_max_ge3 _ _ _⟩

theorem dslSmallLip.add {F G : ℝ → ℝ → ℝ → ℝ} (hF : dslSmallLip F) (hG : dslSmallLip G) :
    dslSmallLip fun q x y => F q x y + G q x y := by
  intro ε hε
  obtain ⟨R1, hR1, h1⟩ := hF (ε / 2) (by positivity)
  obtain ⟨R2, hR2, h2⟩ := hG (ε / 2) (by positivity)
  refine ⟨min R1 R2, lt_min hR1 hR2, fun q x y q' x' y' a b c d e f => ?_⟩
  have m1 := min_le_left R1 R2
  have m2 := min_le_right R1 R2
  have k1 := h1 q x y q' x' y' (a.trans m1) (b.trans m1) (c.trans m1) (d.trans m1) (e.trans m1)
    (f.trans m1)
  have k2 := h2 q x y q' x' y' (a.trans m2) (b.trans m2) (c.trans m2) (d.trans m2) (e.trans m2)
    (f.trans m2)
  have := abs_add_le (F q x y - F q' x' y') (G q x y - G q' x' y')
  rw [show F q x y + G q x y - (F q' x' y' + G q' x' y') =
    F q x y - F q' x' y' + (G q x y - G q' x' y') by ring]
  linarith

theorem dslSmallLip.neg {F : ℝ → ℝ → ℝ → ℝ} (hF : dslSmallLip F) :
    dslSmallLip fun q x y => -F q x y := by
  intro ε hε
  obtain ⟨R, hR, h1⟩ := hF ε hε
  refine ⟨R, hR, fun q x y q' x' y' a b c d e f => ?_⟩
  rw [show -F q x y - -F q' x' y' = -(F q x y - F q' x' y') by ring, abs_neg]
  exact h1 q x y q' x' y' a b c d e f

theorem dslSmallLip.const_mul {F : ℝ → ℝ → ℝ → ℝ} (hF : dslSmallLip F) (m : ℝ) :
    dslSmallLip fun q x y => m * F q x y := by
  intro ε hε
  obtain ⟨R, hR, h1⟩ := hF (ε / (|m| + 1)) (by positivity)
  refine ⟨R, hR, fun q x y q' x' y' a b c d e f => ?_⟩
  have k := h1 q x y q' x' y' a b c d e f
  rw [← mul_sub, abs_mul]
  have hD : 0 ≤ max (max |q - q'| |x - x'|) |y - y'| :=
    (abs_nonneg _).trans (dsl_max_ge1 _ _ _)
  have e1 : |m| * (ε / (|m| + 1) * max (max |q - q'| |x - x'|) |y - y'|) ≤
      ε * max (max |q - q'| |x - x'|) |y - y'| := by
    rw [← mul_assoc, ← mul_div_assoc, mul_comm |m| ε, mul_div_assoc]
    have : |m| / (|m| + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hε' : 0 ≤ ε * max (max |q - q'| |x - x'|) |y - y'| := by positivity
    nlinarith
  exact (mul_le_mul_of_nonneg_left k (abs_nonneg m)).trans e1

/-- The product of two functions that are Lipschitz near `0` and vanish there is Lipschitz near
`0` with an arbitrarily small constant. -/
theorem dslSmallLip_mul {F G : ℝ → ℝ → ℝ → ℝ} (hF : dslLocLip F) (hG : dslLocLip G)
    (hF0 : F 0 0 0 = 0) (hG0 : G 0 0 0 = 0) : dslSmallLip fun q x y => F q x y * G q x y := by
  obtain ⟨M1, R1, hM1, hR1, h1⟩ := hF
  obtain ⟨M2, R2, hM2, hR2, h2⟩ := hG
  intro ε hε
  set R := min (min R1 R2) (ε / (2 * (M1 + 1) * (M2 + 1)))
  have hR : 0 < R := lt_min (lt_min hR1 hR2) (by positivity)
  have m1 : R ≤ R1 := (min_le_left _ _).trans (min_le_left _ _)
  have m2 : R ≤ R2 := (min_le_left _ _).trans (min_le_right _ _)
  have m3 : R ≤ ε / (2 * (M1 + 1) * (M2 + 1)) := min_le_right _ _
  refine ⟨R, hR, fun q x y q' x' y' a b c d e f => ?_⟩
  have z0 : |(0 : ℝ)| ≤ R := by rw [abs_zero]; exact hR.le
  have hmax0 : ∀ u v w : ℝ, |u| ≤ R → |v| ≤ R → |w| ≤ R →
      max (max |u - 0| |v - 0|) |w - 0| ≤ R := fun u v w hu hv hw => by
    simp only [sub_zero]; exact max_le (max_le hu hv) hw
  have bF : |F q x y| ≤ M1 * R := by
    have := h1 q x y 0 0 0 (a.trans m1) (b.trans m1) (c.trans m1) (z0.trans m1) (z0.trans m1)
      (z0.trans m1)
    rw [hF0, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left (hmax0 q x y a b c) hM1)
  have bG : |G q' x' y'| ≤ M2 * R := by
    have := h2 q' x' y' 0 0 0 (d.trans m2) (e.trans m2) (f.trans m2) (z0.trans m2)
      (z0.trans m2) (z0.trans m2)
    rw [hG0, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left (hmax0 q' x' y' d e f) hM2)
  have dF := h1 q x y q' x' y' (a.trans m1) (b.trans m1) (c.trans m1) (d.trans m1)
    (e.trans m1) (f.trans m1)
  have dG := h2 q x y q' x' y' (a.trans m2) (b.trans m2) (c.trans m2) (d.trans m2)
    (e.trans m2) (f.trans m2)
  set D := max (max |q - q'| |x - x'|) |y - y'|
  have hD : 0 ≤ D := (abs_nonneg _).trans (dsl_max_ge1 _ _ _)
  rw [show F q x y * G q x y - F q' x' y' * G q' x' y' =
    F q x y * (G q x y - G q' x' y') + G q' x' y' * (F q x y - F q' x' y') by ring]
  have t1 : |F q x y * (G q x y - G q' x' y')| ≤ M1 * R * (M2 * D) := by
    rw [abs_mul]; exact mul_le_mul bF dG (abs_nonneg _) (by positivity)
  have t2 : |G q' x' y' * (F q x y - F q' x' y')| ≤ M2 * R * (M1 * D) := by
    rw [abs_mul]; exact mul_le_mul bG dF (abs_nonneg _) (by positivity)
  have hRe : R * (2 * (M1 + 1) * (M2 + 1)) ≤ ε := by
    have := mul_le_mul_of_nonneg_right m3 (by positivity : (0 : ℝ) ≤ 2 * (M1 + 1) * (M2 + 1))
    rwa [div_mul_cancel₀ _ (by positivity)] at this
  have key : M1 * R * (M2 * D) + M2 * R * (M1 * D) ≤ ε * D := by
    have : M1 * R * (M2 * D) + M2 * R * (M1 * D) ≤ R * (2 * (M1 + 1) * (M2 + 1)) * D := by
      have hRD : 0 ≤ R * D := by positivity
      nlinarith [mul_nonneg hM1 hM2, mul_nonneg hRD hM1, mul_nonneg hRD hM2]
    exact this.trans (mul_le_mul_of_nonneg_right hRe hD)
  exact (abs_add_le _ _).trans ((add_le_add t1 t2).trans key)

theorem dslSmallLip.locLip {F : ℝ → ℝ → ℝ → ℝ} (hF : dslSmallLip F) : dslLocLip F := by
  obtain ⟨R, hR, h1⟩ := hF 1 one_pos
  exact ⟨1, R, zero_le_one, hR, h1⟩

/-- The saddle roots: for `b < 0` there are `μ, ν > 0` with `ν − μ = dd` and `μν = −b`
(the eigenvalues `−μ, ν` of `[[dd, −1], [b, 0]]`). -/
theorem dsl_saddle_roots {dd b : ℝ} (hb : b < 0) :
    ∃ μ ν : ℝ, 0 < μ ∧ 0 < ν ∧ ν - μ = dd ∧ μ * ν = -b := by
  set sq := Real.sqrt (dd ^ 2 - 4 * b)
  have hsq2 : sq ^ 2 = dd ^ 2 - 4 * b := Real.sq_sqrt (by nlinarith [sq_nonneg dd])
  have hsq0 : 0 ≤ sq := Real.sqrt_nonneg _
  have hsqd : |dd| < sq := abs_lt_of_sq_lt_sq (by rw [hsq2]; nlinarith) hsq0
  obtain ⟨hsd1, hsd2⟩ := abs_lt.1 hsqd
  refine ⟨(sq - dd) / 2, (dd + sq) / 2, by linarith, by linarith, by ring, ?_⟩
  nlinarith [hsq2]

/-- The vector `(q₀, s, 0)` of the stable subspace, continuous in `s`. -/
theorem dsl_stable_vec_continuous (q0 : ℝ) :
    Continuous fun s : ℝ => (![q0, s, 0] : Fin 3 → ℝ) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_const
  · exact continuous_id
  · exact continuous_const

theorem dsl_stable_vec_norm {q0 s m : ℝ} (hq : |q0| ≤ m) (hs : |s| ≤ m) :
    ‖(![q0, s, 0] : Fin 3 → ℝ)‖ ≤ m := by
  refine (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans hq)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  fin_cases i
  · simpa using hq
  · simpa using hs
  · simpa using (abs_nonneg _).trans hq

/-- Asymptotically autonomous planar saddle, local part (Lyapunov–Perron with the decaying
perturbation carried as a third, linear, state `q̇ = −(β/2)q`): let `b < 0`, so that
`ẋ = dd·x − y`, `ẏ = b·x` is a saddle, and let `F₁, F₂` vanish at the origin with arbitrarily
small local Lipschitz constants. For every `κ > 0` there is `η > 0` such that for all
`|q₀|, |x₀| ≤ η` the system `q̇ = −(β/2)q`, `ẋ = dd·x − y + F₁(q, x, y)`,
`ẏ = b·x + F₂(q, x, y)` has a solution on `[0, ∞)` with `q(0) = q₀`, `x(0) = x₀`, staying in
the box of radius `κ`, with `(x, y) → 0`. Reuses OptimalControl's `lyapunovPerron_stable` in
eigen-coordinates `x = s + w/4`, `y = νs − μw/4`; `x(0) = x₀` by the intermediate value theorem
along the stable directions. -/
theorem dsl_planar_local {β dd b : ℝ} (hβ : 0 < β) (hb : b < 0) {F1 F2 : ℝ → ℝ → ℝ → ℝ}
    (h1 : dslSmallLip F1) (h2 : dslSmallLip F2) (h10 : F1 0 0 0 = 0) (h20 : F2 0 0 0 = 0)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ η, 0 < η ∧ ∀ q0 x0 : ℝ, |q0| ≤ η → |x0| ≤ η → ∃ q x y : ℝ → ℝ, q 0 = q0 ∧ x 0 = x0 ∧
      (∀ t, 0 ≤ t → HasDerivAt q (-(β / 2) * q t) t ∧
        HasDerivAt x (dd * x t - y t + F1 (q t) (x t) (y t)) t ∧
        HasDerivAt y (b * x t + F2 (q t) (x t) (y t)) t ∧
        |q t| ≤ κ ∧ |x t| ≤ κ ∧ |y t| ≤ κ) ∧
      Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0) := by
  obtain ⟨μ, ν, hμ, hν, hνμ, hμν⟩ := dsl_saddle_roots (dd := dd) hb
  have hS : 0 < μ + ν := by linarith
  obtain ⟨α, hα, hα1, hα2, hα3⟩ : ∃ α : ℝ, 0 < α ∧ α ≤ β / 2 ∧ α ≤ μ ∧ α ≤ ν :=
    ⟨min (min (β / 2) μ) ν, lt_min (lt_min (by linarith) hμ) hν,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  obtain ⟨hsum, hPs2, hPu2, hcomm, hs, hu⟩ :=
    dsl_dichotomy (l0 := -(β / 2)) (l1 := -μ) (l2 := ν) (α := α) (by linarith) (by linarith) hα3
  have hC1 : 0 < 2 + μ + ν := by linarith
  have hC3 : 0 < 4 * (μ + ν + 1) / (μ + ν) := by positivity
  set ε0 : ℝ := α / (6 * (4 * (μ + ν + 1) / (μ + ν) * (2 + μ + ν))) with hε0def
  have hε0 : 0 < ε0 := by positivity
  obtain ⟨R1, hR1, hF1⟩ := h1 ε0 hε0
  obtain ⟨R2, hR2, hF2⟩ := h2 ε0 hε0
  obtain ⟨R, hR, hRR1, hRR2, hRκ⟩ : ∃ R : ℝ, 0 < R ∧ R ≤ R1 ∧ R ≤ R2 ∧ R ≤ κ :=
    ⟨min (min R1 R2) κ, lt_min (lt_min hR1 hR2) hκ, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  have hF1R : ∀ q x y q' x' y' : ℝ, |q| ≤ R → |x| ≤ R → |y| ≤ R → |q'| ≤ R → |x'| ≤ R →
      |y'| ≤ R → |F1 q x y - F1 q' x' y'| ≤ ε0 * max (max |q - q'| |x - x'|) |y - y'| :=
    fun q x y q' x' y' a b c d e f => hF1 q x y q' x' y' (a.trans hRR1) (b.trans hRR1)
      (c.trans hRR1) (d.trans hRR1) (e.trans hRR1) (f.trans hRR1)
  have hF2R : ∀ q x y q' x' y' : ℝ, |q| ≤ R → |x| ≤ R → |y| ≤ R → |q'| ≤ R → |x'| ≤ R →
      |y'| ≤ R → |F2 q x y - F2 q' x' y'| ≤ ε0 * max (max |q - q'| |x - x'|) |y - y'| :=
    fun q x y q' x' y' a b c d e f => hF2 q x y q' x' y' (a.trans hRR2) (b.trans hRR2)
      (c.trans hRR2) (d.trans hRR2) (e.trans hRR2) (f.trans hRR2)
  set r := R / (2 + μ + ν) with hrdef
  have hr : 0 < r := by positivity
  have hrR : (2 + μ + ν) * r = R := by rw [hrdef]; field_simp
  have hball : ∀ z : Fin 3 → ℝ, ‖z‖ ≤ r → (2 + μ + ν) * ‖z‖ ≤ R := fun z hz =>
    hrR ▸ mul_le_mul_of_nonneg_left hz hC1.le
  -- the clamped nonlinearity
  obtain ⟨ρc, hρ, hρmem, hρid⟩ := existUniq_retract_pi (0 : Fin 3 → ℝ) r hr.le
  set Nt : (Fin 3 → ℝ) → Fin 3 → ℝ := fun u => dslN F1 F2 μ ν (ρc u) with hNtdef
  have hℓe : 4 * (μ + ν + 1) / (μ + ν) * (ε0 * (2 + μ + ν)) = α / 6 := by
    rw [hε0def]; field_simp
  have hNt : LipschitzWith (Real.toNNReal (α / 6)) Nt := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    rw [dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    have hu' := hball _ (mem_closedBall_zero_iff.1 (hρmem u))
    have hv' := hball _ (mem_closedBall_zero_iff.1 (hρmem v))
    have k := dsl_N_lipschitz hμ hν hε0.le hF1R hF2R hu' hv'
    have h2 := hρ.dist_le_mul u v
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at h2
    calc ‖Nt u - Nt v‖ ≤ 4 * (μ + ν + 1) / (μ + ν) * (ε0 * ((2 + μ + ν) * ‖ρc u - ρc v‖)) := k
      _ = α / 6 * ‖ρc u - ρc v‖ := by rw [← hℓe]; ring
      _ ≤ α / 6 * ‖u - v‖ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hNt0 : Nt 0 = 0 := by
    simp only [hNtdef]
    rw [hρid 0 (Metric.mem_closedBall_self hr.le)]
    have e1 : dslX 0 = 0 := by simp [dslX]
    have e2 : dslY μ ν 0 = 0 := by simp [dslY]
    funext i
    fin_cases i <;> simp [dslN, e1, e2, h10, h20]
  have hℓ : 3 * 1 * (Real.toNNReal (α / 6) : ℝ) / α ≤ 1 / 2 := by
    rw [Real.coe_toNNReal _ (by positivity)]
    field_simp
    norm_num
  obtain ⟨h, hcont, -, hPuh, hsol⟩ := lyapunovPerron_stable _ _ _ one_pos hα hsum hPs2 hPu2
    hcomm hs hu hNt hNt0 hℓ
  -- facts about `h` and the stable vectors
  have hh01 : ∀ v, h v 0 = 0 ∧ h v 1 = 0 := fun v => by
    have := hPuh v
    rw [dsl_diag_apply] at this
    exact ⟨by simpa using (congrFun this 0).symm, by simpa using (congrFun this 1).symm⟩
  have hPse : ∀ q0 s : ℝ, matrixCLM (Matrix.diagonal ![(1 : ℝ), 1, 0]) ![q0, s, 0] =
      ![q0, s, 0] := fun q0 s => by
    rw [dsl_diag_apply]
    funext i
    fin_cases i <;> simp
  have hbd : ∀ q0 s : ℝ, |q0| ≤ r / 2 → |s| ≤ r / 2 → |h ![q0, s, 0] 2| ≤ r := by
    intro q0 s hq hs'
    obtain ⟨u, hu0, -, -, hub⟩ := hsol _ (hPse q0 s)
    have k := hub 0 le_rfl
    rw [hu0] at k
    have hn := dsl_stable_vec_norm hq hs'
    have k2 := dsl_comp_le (![q0, s, 0] + h ![q0, s, 0]) 2
    simp only [Pi.add_apply] at k2
    simp only [Fin.isValue, Matrix.cons_val, zero_add] at k2
    linarith
  refine ⟨r / 4, by positivity, fun q0 x0 hq0 hx0 => ?_⟩
  have hq2 : |q0| ≤ r / 2 := by linarith
  -- shooting along the stable directions: `ψ(s) = s + h(q₀, s, 0)₂ / 4`
  set ψ : ℝ → ℝ := fun s => s + h ![q0, s, 0] 2 / 4 with hψdef
  have hψc : Continuous ψ :=
    continuous_id.add (((continuous_apply 2).comp (hcont.comp
      (dsl_stable_vec_continuous q0))).div_const 4)
  have hψ1 : ψ (-(r / 2)) ≤ x0 := by
    have := abs_le.1 (hbd q0 (-(r / 2)) hq2 (by rw [abs_neg, abs_of_pos (by positivity)]))
    have hx := abs_le.1 hx0
    simp only [hψdef]
    linarith
  have hψ2 : x0 ≤ ψ (r / 2) := by
    have := abs_le.1 (hbd q0 (r / 2) hq2 (by rw [abs_of_pos (by positivity)]))
    have hx := abs_le.1 hx0
    simp only [hψdef]
    linarith
  obtain ⟨s0, hs0, hψs0⟩ := intermediate_value_Icc (by linarith : -(r / 2) ≤ r / 2)
    hψc.continuousOn ⟨hψ1, hψ2⟩
  have hs0' : |s0| ≤ r / 2 := abs_le.2 hs0
  obtain ⟨u, hu0, hud, hulim, hub⟩ := hsol _ (hPse q0 s0)
  have hen := dsl_stable_vec_norm hq2 hs0'
  have hur : ∀ t, 0 ≤ t → ‖u t‖ ≤ r := fun t ht => by
    have := hub t ht
    have hn := norm_nonneg (![q0, s0, 0] : Fin 3 → ℝ)
    nlinarith
  have hNtu : ∀ t, 0 ≤ t → Nt (u t) = dslN F1 F2 μ ν (u t) := fun t ht => by
    simp only [hNtdef]
    rw [hρid _ (mem_closedBall_zero_iff.2 (hur t ht))]
  set L := matrixCLM (Matrix.diagonal ![-(β / 2), -μ, ν]) with hLdef
  have hv0 : ∀ v : Fin 3 → ℝ, (L v + dslN F1 F2 μ ν v) 0 = -(β / 2) * v 0 := fun v => by
    simp [hLdef, dsl_diag_apply, dslN]
  have hv1 : ∀ v : Fin 3 → ℝ, (L v + dslN F1 F2 μ ν v) 1 = -μ * v 1 +
      (μ * F1 (v 0) (dslX v) (dslY μ ν v) + F2 (v 0) (dslX v) (dslY μ ν v)) / (μ + ν) :=
    fun v => by simp [hLdef, dsl_diag_apply, dslN]
  have hv2 : ∀ v : Fin 3 → ℝ, (L v + dslN F1 F2 μ ν v) 2 = ν * v 2 +
      4 * (ν * F1 (v 0) (dslX v) (dslY μ ν v) - F2 (v 0) (dslX v) (dslY μ ν v)) / (μ + ν) :=
    fun v => by simp [hLdef, dsl_diag_apply, dslN]
  have hdi : ∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun t => u t i) ((L (u t) +
      dslN F1 F2 μ ν (u t)) i) t := fun t ht i => by
    have := hasDerivAt_pi.1 (hud t ht) i
    rwa [hNtu t ht] at this
  have hrR' : r ≤ R := by nlinarith
  refine ⟨fun t => u t 0, fun t => dslX (u t), fun t => dslY μ ν (u t), ?_, ?_,
    fun t ht => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [hu0, Pi.add_apply, (hh01 _).1]
    simp
  · rw [← hψs0]
    simp only [hu0, dslX, Pi.add_apply, (hh01 _).2, hψdef]
    simp
  · have := hdi t ht 0
    rwa [hv0] at this
  · have k := (hdi t ht 1).add ((hdi t ht 2).div_const 4)
    rw [hv1, hv2] at k
    refine k.congr_deriv ?_
    simp only [dslX, dslY]
    rw [← hνμ]
    field_simp
    ring
  · have k := ((hdi t ht 1).const_mul ν).sub (((hdi t ht 2).const_mul μ).div_const 4)
    rw [hv1, hv2] at k
    refine k.congr_deriv ?_
    simp only [dslX, dslY]
    rw [show b = -(μ * ν) by linarith]
    field_simp
    ring
  · exact ((dsl_comp_le _ 0).trans (hur t ht)).trans (hrR'.trans hRκ)
  · exact ((dsl_coords_le hμ hν (u t)).2.1.trans (hball _ (hur t ht))).trans hRκ
  · exact ((dsl_coords_le hμ hν (u t)).2.2.trans (hball _ (hur t ht))).trans hRκ
  · have := ((tendsto_pi_nhds.1 hulim 1).add ((tendsto_pi_nhds.1 hulim 2).div_const 4))
    simpa [dslX] using this
  · have := (((tendsto_pi_nhds.1 hulim 1).const_mul ν).sub
      (((tendsto_pi_nhds.1 hulim 2).const_mul μ).div_const 4))
    simpa [dslY] using this

/-- The technology-growth gap `gⱼ − g = σ(1/a − 1/a*)` with `a = a* + Dq²` (here
`q = e^{−βt/2}`, so `Dq² = (a(0) − a*)e^{−βt}`). -/
noncomputable def dslPhi (σ as D q : ℝ) : ℝ := σ * ((as + D * q ^ 2)⁻¹ - as⁻¹)

/-- The nonlinear part of `k̇` in deviations `x = k − k*`, `y = c − c*`. -/
noncomputable def dslF1 (f : ℝ → ℝ) (ks σ as D : ℝ) (q x _y : ℝ) : ℝ :=
  f (ks + x) - f ks - deriv f ks * x - ks * dslPhi σ as D q - x * dslPhi σ as D q

/-- The nonlinear part of `ċ` in deviations `x = k − k*`, `y = c − c*`. -/
noncomputable def dslF2 (f : ℝ → ℝ) (θ ks cs σ as D : ℝ) (q x y : ℝ) : ℝ :=
  cs / θ * (deriv f (ks + x) - deriv f ks - deriv (deriv f) ks * x) +
    1 / θ * (y * (deriv f (ks + x) - deriv f ks)) - cs * dslPhi σ as D q -
    y * dslPhi σ as D q

theorem dslPhi_small {σ as D : ℝ} (has : 0 < as) :
    ∀ ε, 0 < ε → ∃ R, 0 < R ∧ ∀ x x', |x| ≤ R → |x'| ≤ R →
      |dslPhi σ as D x - dslPhi σ as D x'| ≤ ε * |x - x'| := by
  set R1 := min 1 (as / (|D| + 1))
  have hR1 : 0 < R1 := lt_min one_pos (by positivity)
  have hpos : ∀ q, |q| < R1 → 0 < as + D * q ^ 2 := fun q hq => by
    have h1 : |q| < 1 := hq.trans_le (min_le_left _ _)
    have h2 : |q| < as / (|D| + 1) := hq.trans_le (min_le_right _ _)
    have hq2 : q ^ 2 ≤ |q| := by
      rw [← sq_abs]; nlinarith [abs_nonneg q]
    have h3 : |D| * |q| ≤ |D| * (as / (|D| + 1)) :=
      mul_le_mul_of_nonneg_left h2.le (abs_nonneg D)
    have h4 : |D| * (as / (|D| + 1)) < as := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    have h5 : -(D * q ^ 2) ≤ |D| * q ^ 2 := by
      have := neg_abs_le D; nlinarith [sq_nonneg q]
    nlinarith [mul_le_mul_of_nonneg_left hq2 (abs_nonneg D)]
  refine dsl_small1 (h' := fun q => σ * (-(D * (2 * q)) / (as + D * q ^ 2) ^ 2)) hR1
    (fun q hq => ?_) ?_ (by simp)
  · have h := ((((hasDerivAt_pow 2 q).const_mul D).const_add as).inv
      (hpos q hq).ne').sub_const as⁻¹ |>.const_mul σ
    refine h.congr_deriv ?_
    simp
  · refine continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
    simp [has.ne']

theorem dsl_r1_small {f : ℝ → ℝ} {ks : ℝ} (hks : 0 < ks)
    (hd : ∀ k, 0 < k → DifferentiableAt ℝ f k) (hc : ContinuousOn (deriv f) (Ioi 0)) :
    ∀ ε, 0 < ε → ∃ R, 0 < R ∧ ∀ x x', |x| ≤ R → |x'| ≤ R →
      |(f (ks + x) - f ks - deriv f ks * x) - (f (ks + x') - f ks - deriv f ks * x')| ≤
        ε * |x - x'| := by
  refine dsl_small1 (h := fun x => f (ks + x) - f ks - deriv f ks * x)
    (h' := fun x => deriv f (ks + x) - deriv f ks) hks (fun x hx => ?_) ?_ (by simp)
  · have hp : 0 < ks + x := by linarith [neg_abs_le x]
    have h := (((hd _ hp).hasDerivAt.comp_const_add ks x).sub_const (f ks)).sub
      ((hasDerivAt_id x).const_mul (deriv f ks))
    refine h.congr_deriv ?_
    simp
  · have h0 : ContinuousAt (deriv f) (ks + 0) := by
      rw [add_zero]; exact hc.continuousAt (Ioi_mem_nhds hks)
    exact (h0.comp (by fun_prop : Continuous fun x : ℝ => ks + x).continuousAt).sub
      continuousAt_const

theorem dsl_r2_small {f : ℝ → ℝ} {ks : ℝ} (hks : 0 < ks)
    (hd : ∀ k, 0 < k → DifferentiableAt ℝ (deriv f) k)
    (hc : ContinuousOn (deriv (deriv f)) (Ioi 0)) :
    ∀ ε, 0 < ε → ∃ R, 0 < R ∧ ∀ x x', |x| ≤ R → |x'| ≤ R →
      |(deriv f (ks + x) - deriv f ks - deriv (deriv f) ks * x) -
        (deriv f (ks + x') - deriv f ks - deriv (deriv f) ks * x')| ≤ ε * |x - x'| := by
  refine dsl_small1 (h := fun x => deriv f (ks + x) - deriv f ks - deriv (deriv f) ks * x)
    (h' := fun x => deriv (deriv f) (ks + x) - deriv (deriv f) ks) hks (fun x hx => ?_) ?_
    (by simp)
  · have hp : 0 < ks + x := by linarith [neg_abs_le x]
    have h := (((hd _ hp).hasDerivAt.comp_const_add ks x).sub_const (deriv f ks)).sub
      ((hasDerivAt_id x).const_mul (deriv (deriv f) ks))
    refine h.congr_deriv ?_
    simp
  · have h0 : ContinuousAt (deriv (deriv f)) (ks + 0) := by
      rw [add_zero]; exact hc.continuousAt (Ioi_mem_nhds hks)
    exact (h0.comp (by fun_prop : Continuous fun x : ℝ => ks + x).continuousAt).sub
      continuousAt_const

theorem dsl_r3_loc {f : ℝ → ℝ} {ks : ℝ} (hks : 0 < ks)
    (hd : ∀ k, 0 < k → DifferentiableAt ℝ (deriv f) k)
    (hc : ContinuousOn (deriv (deriv f)) (Ioi 0)) :
    ∃ M R, 0 ≤ M ∧ 0 < R ∧ ∀ x x', |x| ≤ R → |x'| ≤ R →
      |(deriv f (ks + x) - deriv f ks) - (deriv f (ks + x') - deriv f ks)| ≤ M * |x - x'| := by
  refine dsl_loc1 (h := fun x => deriv f (ks + x) - deriv f ks)
    (h' := fun x => deriv (deriv f) (ks + x)) hks (fun x hx => ?_) ?_
  · have hp : 0 < ks + x := by linarith [neg_abs_le x]
    exact ((hd _ hp).hasDerivAt.comp_const_add ks x).sub_const (deriv f ks)
  · have h0 : ContinuousAt (deriv (deriv f)) (ks + 0) := by
      rw [add_zero]; exact hc.continuousAt (Ioi_mem_nhds hks)
    exact h0.comp (by fun_prop : Continuous fun x : ℝ => ks + x).continuousAt

theorem dslF1_smallLip {f : ℝ → ℝ} {ks σ as D : ℝ} (hks : 0 < ks) (has : 0 < as)
    (hd : ∀ k, 0 < k → DifferentiableAt ℝ f k) (hc : ContinuousOn (deriv f) (Ioi 0)) :
    dslSmallLip (dslF1 f ks σ as D) := by
  have hφ := dslPhi_small (σ := σ) (D := D) has
  have hφ0 : dslPhi σ as D 0 = 0 := by simp [dslPhi]
  have h := ((dslSmallLip_of_x (dsl_r1_small hks hd hc)).add
    ((dslSmallLip_of_q hφ).const_mul ks).neg).add
    (dslSmallLip_mul dslLocLip_x (dslSmallLip_of_q hφ).locLip rfl hφ0).neg
  have e : dslF1 f ks σ as D = fun q x y => f (ks + x) - f ks - deriv f ks * x +
      -(ks * dslPhi σ as D q) + -(x * dslPhi σ as D q) := by
    funext q x y; simp only [dslF1]; ring
  rw [e]
  exact h

theorem dslF2_smallLip {f : ℝ → ℝ} {θ ks cs σ as D : ℝ} (hks : 0 < ks) (has : 0 < as)
    (hd : ∀ k, 0 < k → DifferentiableAt ℝ (deriv f) k)
    (hc : ContinuousOn (deriv (deriv f)) (Ioi 0)) :
    dslSmallLip (dslF2 f θ ks cs σ as D) := by
  have hφ := dslPhi_small (σ := σ) (D := D) has
  have hφ0 : dslPhi σ as D 0 = 0 := by simp [dslPhi]
  have h := ((((dslSmallLip_of_x (dsl_r2_small hks hd hc)).const_mul (cs / θ)).add
    ((dslSmallLip_mul dslLocLip_y (dslLocLip_of_x (dsl_r3_loc hks hd hc)) rfl
      (by simp)).const_mul (1 / θ))).add ((dslSmallLip_of_q hφ).const_mul cs).neg).add
    (dslSmallLip_mul dslLocLip_y (dslSmallLip_of_q hφ).locLip rfl hφ0).neg
  have e : dslF2 f θ ks cs σ as D = fun q x y =>
      cs / θ * (deriv f (ks + x) - deriv f ks - deriv (deriv f) ks * x) +
        1 / θ * (y * (deriv f (ks + x) - deriv f ks)) + -(cs * dslPhi σ as D q) +
        -(y * dslPhi σ as D q) := by
    funext q x y; simp only [dslF2]; ring
  rw [e]
  exact h

/-- Local saddle-path statement for a technology growth path `gⱼ(·)`: there are `T₀` and
`η > 0` such that from every date `T ≥ T₀` and every `k(T)` within `η` of `ks` a solution of the
normalised system on `[T, ∞)` (positive `k, c`, resource constraint, Euler equation) converges
to `(ks, cs)`. -/
def diffusionSaddleLocalStatement (f : ℝ → ℝ) (θ ρ n δ : ℝ) (gj : ℝ → ℝ) (ks cs : ℝ) : Prop :=
  ∃ T₀ η : ℝ, 0 < η ∧ ∀ T, T₀ ≤ T → ∀ kT, |kT - ks| ≤ η →
    ∃ k c : ℝ → ℝ, k T = kT ∧
      (∀ t, T ≤ t → 0 < k t ∧ 0 < c t ∧
        HasDerivAt k (f (k t) - c t - (n + gj t + δ) * k t) t ∧
        HasDerivAt c (c t * ((deriv f (k t) - δ - ρ) / θ - gj t)) t) ∧
      Tendsto k atTop (𝓝 ks) ∧ Tendsto c atTop (𝓝 cs)

/-- Acemoglu, Proposition 18.3, MS pp. 709–710, saddle path, **local part, proved**: under
the hypotheses of `proposition_18_3` and `f''(k*) < 0` (the book's Assumption 1), for the
country's own technology growth path `gⱼ(t) = σ(1/a(t) − 1) + λ` there are `T₀` and `η > 0`
such that from every date `T ≥ T₀` and every `k(T)` with `|k(T) − k*| ≤ η` there is a solution
of the non-autonomous normalised system on `[T, ∞)` (positive `k, c`, resource constraint and
Euler equation) converging to `(k*, c*)`. No condition on `a(0)` is needed: the gap
`a(t) − a* = (a(0) − a*)e^{−(σ+g−λ)t}` enters as the third state `q = e^{−(σ+g−λ)t/2}` of an
autonomous system with a hyperbolic linearisation (`dsl_planar_local`, by
`lyapunovPerron_stable`). -/
theorem diffusionSaddleStatement_local {f : ℝ → ℝ} {θ ρ n δ σ g lam : ℝ} (hσ : 0 < σ)
    (hlam : lam < g) (hθ : 0 < θ)
    (P : CassPrimitives f (crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ))
    (hf2 : deriv (deriv f) (cassSteady P) < 0) {a : ℝ → ℝ}
    (ha : ∀ t, HasDerivAt a (σ - (σ + g - lam) * a t) t) :
    diffusionSaddleLocalStatement f θ ρ n δ (fun t => diffusionTechGrowth σ lam (a t))
      (cassSteady P) (cassSteadyConsumption P) := by
  unfold diffusionSaddleLocalStatement
  set β := σ + g - lam with hβdef
  have hβ : 0 < β := by rw [hβdef]; linarith
  set as := diffusionGapStar σ g lam
  have has : 0 < as := diffusionGapStar_pos hσ hβ
  set D := a 0 - as
  set ks := cassSteady P
  set cs := cassSteadyConsumption P
  have hks : 0 < ks := (cassSteady_spec P).1
  have hks' : deriv f ks = ρ - n - (1 - θ) * g + (n + g + δ) := (cassSteady_spec P).2
  have hcs : 0 < cs := cassSteadyConsumption_pos P
  have hcsd : cs = f ks - (n + g + δ) * ks := rfl
  have hb : cs * deriv (deriv f) ks / θ < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hcs hf2) hθ
  obtain ⟨η, hη, hloc⟩ := dsl_planar_local (β := β) (dd := ρ - n - (1 - θ) * g) hβ hb
    (dslF1_smallLip (σ := σ) (D := D) hks has P.f_diff P.f_prime_cont)
    (dslF2_smallLip (θ := θ) (cs := cs) (σ := σ) (D := D) hks has P.f_second P.f_second_cont)
    (by simp [dslF1, dslPhi]) (by simp [dslF2, dslPhi])
    (κ := min ks cs / 2) (by positivity)
  refine ⟨-(2 / β) * Real.log η, η, hη, fun T hT kT hkT => ?_⟩
  set q0 := Real.exp (-(β / 2) * T)
  have hq0 : |q0| ≤ η := by
    rw [abs_of_pos (Real.exp_pos _)]
    calc q0 ≤ Real.exp (-(β / 2) * (-(2 / β) * Real.log η)) :=
          Real.exp_le_exp.2 (by nlinarith)
      _ = η := by
          rw [show -(β / 2) * (-(2 / β) * Real.log η) = Real.log η by field_simp,
            Real.exp_log hη]
  obtain ⟨q, x, y, hq0', hx0, hsol, hxl, hyl⟩ := hloc q0 (kT - ks) hq0 hkT
  have hqform : ∀ t, 0 ≤ t → q t = q0 * Real.exp (-(β / 2) * t) := fun t ht => by
    rw [dsl_linear_unique (fun s hs => (hsol s hs).1) ht, hq0']
  have hgj : ∀ t, T ≤ t → diffusionTechGrowth σ lam (a t) = g + dslPhi σ as D (q (t - T)) := by
    intro t ht
    have e : (q0 * Real.exp (-(β / 2) * (t - T))) ^ 2 = Real.exp (-β * t) := by
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    have hat : a t = as + D * q (t - T) ^ 2 := by
      rw [hqform _ (by linarith), e, diffusion_gap_closed_form hβ ha t]
      unfold diffusionGapPath
      rw [hβdef]
    have k : diffusionTechGrowth σ lam (a t) - diffusionTechGrowth σ lam as =
        σ * ((a t)⁻¹ - as⁻¹) := by
      unfold diffusionTechGrowth; simp only [one_div]; ring
    have hgs : diffusionTechGrowth σ lam as = g := diffusionTechGrowth_star hσ
    rw [hat] at k ⊢
    unfold dslPhi
    linarith
  refine ⟨fun t => ks + x (t - T), fun t => cs + y (t - T), by simp only [sub_self, hx0]; ring,
    fun t ht => ?_, ?_, ?_⟩
  · obtain ⟨-, hxd, hyd, -, hxb, hyb⟩ := hsol (t - T) (by linarith)
    have hmin1 : min ks cs ≤ ks := min_le_left _ _
    have hmin2 : min ks cs ≤ cs := min_le_right _ _
    have hxb' := abs_le.1 hxb
    have hyb' := abs_le.1 hyb
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · refine ((hxd.comp_sub_const t T).const_add ks).congr_deriv ?_
      beta_reduce
      rw [hgj t ht]
      simp only [dslF1]
      rw [hks', hcsd]
      ring
    · refine ((hyd.comp_sub_const t T).const_add cs).congr_deriv ?_
      beta_reduce
      rw [hgj t ht]
      simp only [dslF2]
      rw [hks']
      field_simp
      ring
  · have := (hxl.comp (tendsto_atTop_add_const_right atTop (-T) tendsto_id)).const_add ks
    simpa [sub_eq_add_neg] using this
  · have := (hyl.comp (tendsto_atTop_add_const_right atTop (-T) tendsto_id)).const_add cs
    simpa [sub_eq_add_neg] using this

/-- Acemoglu, Proposition 18.3, MS pp. 709–710 (= Exercise 18.8 (2), p. 745), with the saddle
path proved locally: the steady state, gap convergence `a → a*`, `gⱼ → g`, uniqueness of the
limit of a convergent path, and the local saddle path `diffusionSaddleLocalStatement` for the
country's own `gⱼ(·)` (under `f''(k*) < 0`). The global version from every `k(0) > 0`
is `proposition_18_3_unconditional`. -/
theorem proposition_18_3_local {f : ℝ → ℝ} {θ ρ n δ σ g lam : ℝ} (hσ : 0 < σ) (hlam : lam < g)
    (hθ : 0 < θ) (P : CassPrimitives f (crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ))
    (hf2 : deriv (deriv f) (cassSteady P) < 0) {a : ℝ → ℝ}
    (ha : ∀ t, HasDerivAt a (σ - (σ + g - lam) * a t) t) :
    (∃! k : ℝ, 0 < k ∧ deriv f k = ρ + δ + θ * g) ∧
    deriv f (cassSteady P) = ρ + δ + θ * g ∧ 0 < cassSteadyConsumption P ∧
    Tendsto a atTop (𝓝 (diffusionGapStar σ g lam)) ∧
    Tendsto (fun t => diffusionTechGrowth σ lam (a t)) atTop (𝓝 g) ∧
    (∀ k c : ℝ → ℝ, ∀ kbar cbar : ℝ,
      diffusionRamseyPath f θ ρ n δ (fun t => diffusionTechGrowth σ lam (a t)) k c →
      Tendsto k atTop (𝓝 kbar) → Tendsto c atTop (𝓝 cbar) → 0 < kbar → 0 < cbar →
      kbar = cassSteady P ∧ cbar = cassSteadyConsumption P) ∧
    diffusionSaddleLocalStatement f θ ρ n δ (fun t => diffusionTechGrowth σ lam (a t))
      (cassSteady P) (cassSteadyConsumption P) := by
  have hβ : 0 < σ + g - lam := by linarith
  obtain ⟨hex, hks, -, hcpos, -⟩ :=
    proposition_18_3_steady_state (lam := lam) (A0 := 1) hσ hβ hθ P
  exact ⟨hex, hks, hcpos, diffusion_gap_tendsto hβ ha, diffusion_growth_tendsto hσ hβ ha,
    fun k c kbar cbar hp hk hc hkb hcb =>
      proposition_18_3_limit hθ P hp (diffusion_growth_tendsto hσ hβ ha) hk hc hkb hcb,
    diffusionSaddleStatement_local hσ hlam hθ P hf2 ha⟩

/-- Acemoglu, Exercise 18.9 (3), MS p. 746, local part: with country-specific `ρⱼ, nⱼ, σⱼ, λⱼ`
and gaps `aⱼ(·)`, every country has a local saddle path to its own `(kⱼ*, cⱼ*)`
(`diffusionSaddleStatement_local` country by country). -/
theorem exercise_18_9_3_local {ι : Type*} {f : ℝ → ℝ} {θ δ g : ℝ} (ρ n σ lam : ι → ℝ)
    (hσ : ∀ j, 0 < σ j) (hlam : ∀ j, lam j < g) (hθ : 0 < θ)
    (P : ∀ j, CassPrimitives f (crraUtility θ) (ρ j - n j - (1 - θ) * g) (n j + g + δ))
    (hf2 : ∀ j, deriv (deriv f) (cassSteady (P j)) < 0) (a : ι → ℝ → ℝ)
    (ha : ∀ j t, HasDerivAt (a j) (σ j - (σ j + g - lam j) * a j t) t) (j : ι) :
    diffusionSaddleLocalStatement f θ (ρ j) (n j) δ
      (fun t => diffusionTechGrowth (σ j) (lam j) (a j t)) (cassSteady (P j))
      (cassSteadyConsumption (P j)) :=
  diffusionSaddleStatement_local (hσ j) (hlam j) hθ (P j) (hf2 j) (ha j)

/-- Non-vacuity of the extra hypothesis `f''(k*) < 0`: Cobb–Douglas `f(k) = k^α`, `0 < α < 1`,
has `f'' < 0` at every `k > 0`. -/
theorem dsl_cobbDouglas_second_neg {α k : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hk : 0 < k) :
    deriv (deriv fun x : ℝ => x ^ α) k < 0 := by
  have e : deriv (fun x : ℝ => x ^ α) = fun x => α * x ^ (α - 1) := by
    funext x; exact Real.deriv_rpow_const x α
  rw [e, deriv_const_mul _ (Real.differentiableAt_rpow_const_of_ne _ hk.ne'),
    Real.deriv_rpow_const]
  have := Real.rpow_pos_of_pos hk (α - 1 - 1)
  have h2 : α * (α - 1) < 0 := mul_neg_of_pos_of_neg hα0 (by linarith)
  nlinarith

/-- Non-vacuity of `proposition_18_3_local`: Cobb–Douglas with CRRA utility satisfies all its
hypotheses (for any solution `a` of the gap equation). -/
theorem proposition_18_3_local_instance {α θ ρ n δ σ g lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : 0 < θ) (hθ1 : θ ≠ 1) (hd : ρ - n > (1 - θ) * g) (hm : 0 < n + g + δ) (hσ : 0 < σ)
    (hlam : lam < g) {a : ℝ → ℝ} (ha : ∀ t, HasDerivAt a (σ - (σ + g - lam) * a t) t) :
    diffusionSaddleLocalStatement (fun k : ℝ => k ^ α) θ ρ n δ
      (fun t => diffusionTechGrowth σ lam (a t))
      (cassSteady (proposition_18_3_instance hα0 hα1 hθ hθ1 hd hm))
      (cassSteadyConsumption (proposition_18_3_instance hα0 hα1 hθ hθ1 hd hm)) :=
  diffusionSaddleStatement_local hσ hlam hθ _
    (dsl_cobbDouglas_second_neg hα0 hα1 (cassSteady_spec _).1) ha

end DiffusionSaddleLocal

end Acemoglu.TechnologyDiffusion

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Uniqueness of the local saddle path of the diffusion Ramsey system (Proposition 18.3)

Acemoglu, *Introduction to Modern Economic Growth*, Proposition 18.3, MS pp. 709–710. The local
saddle path of `diffusionSaddleStatement_local` is the only path of the country's non-autonomous
normalised system with the given `k(T)` that stays near `(k*, c*)`, whatever its `c(T)`
(`diffusionSaddleStatement_local_unique`). From `stableManifold_jump_planar_forced` (Ch 7: the
converse of the stable manifold theorem for a planar saddle with exponentially vanishing forcing).
-/

namespace Acemoglu.TechnologyDiffusion

open Filter Topology Set
open Acemoglu.OptimalControl RamseyCassKoopmans AKMM.ContinuousTime

section DiffusionSaddleUnique

/-- `dslSmallLip F` says that `(q, x, y) ↦ F q x y` has strict derivative `0` at the origin. -/
theorem dslSmallLip_hasStrictFDerivAt {F : ℝ → ℝ → ℝ → ℝ} (hF : dslSmallLip F) :
    HasStrictFDerivAt (fun v : Fin 3 → ℝ => F (v 0) (v 1) (v 2))
      (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) 0 := by
  refine HasStrictFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.2 fun c hc => ?_)
  obtain ⟨R, hR, H⟩ := hF c hc
  have h1 : Metric.closedBall (0 : Fin 3 → ℝ) R ×ˢ Metric.closedBall (0 : Fin 3 → ℝ) R ∈
      𝓝 ((0 : Fin 3 → ℝ), (0 : Fin 3 → ℝ)) :=
    prod_mem_nhds (Metric.closedBall_mem_nhds _ hR) (Metric.closedBall_mem_nhds _ hR)
  filter_upwards [h1] with p hp
  have ha : ∀ i, |p.1 i| ≤ R := fun i =>
    (norm_le_pi_norm p.1 i).trans (mem_closedBall_zero_iff.1 hp.1)
  have hb : ∀ i, |p.2 i| ≤ R := fun i =>
    (norm_le_pi_norm p.2 i).trans (mem_closedBall_zero_iff.1 hp.2)
  have hd : ∀ i, |p.1 i - p.2 i| ≤ ‖p.1 - p.2‖ := fun i => norm_le_pi_norm (p.1 - p.2) i
  rw [_root_.zero_apply, sub_zero, Real.norm_eq_abs]
  exact (H _ _ _ _ _ _ (ha 0) (ha 1) (ha 2) (hb 0) (hb 1) (hb 2)).trans
    (mul_le_mul_of_nonneg_left (max_le (max_le (hd 0) (hd 1)) (hd 2)) hc.le)

/-- Acemoglu, Proposition 18.3, MS pp. 709–710, saddle path, local part, with uniqueness among all
nearby paths: under the hypotheses of `diffusionSaddleStatement_local` there are `T₀` and
`η, r > 0` such that from every date `T ≥ T₀` and every `k(T)` with `|k(T) - k*| ≤ η` there is a
path of the non-autonomous normalised system on `[T, ∞)` that converges to `(k*, c*)` and stays
within `r` of it, and every path on `[T, ∞)` with the same `k(T)` that stays within `r` of
`(k*, c*)`, whatever its `c(T)`, equals it. -/
theorem diffusionSaddleStatement_local_unique {f : ℝ → ℝ} {θ ρ n δ σ g lam : ℝ} (hσ : 0 < σ)
    (hlam : lam < g) (hθ : 0 < θ)
    (P : CassPrimitives f (crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ))
    (hf2 : deriv (deriv f) (cassSteady P) < 0) {a : ℝ → ℝ}
    (ha : ∀ t, HasDerivAt a (σ - (σ + g - lam) * a t) t) :
    ∃ T₀ η r : ℝ, 0 < η ∧ 0 < r ∧ ∀ T, T₀ ≤ T → ∀ kT, |kT - cassSteady P| ≤ η →
      ∃ k c : ℝ → ℝ, k T = kT ∧
        (∀ t, T ≤ t → 0 < k t ∧ 0 < c t ∧
          HasDerivAt k (f (k t) - c t - (n + diffusionTechGrowth σ lam (a t) + δ) * k t) t ∧
          HasDerivAt c (c t * ((deriv f (k t) - δ - ρ) / θ - diffusionTechGrowth σ lam (a t))) t ∧
          |k t - cassSteady P| < r ∧ |c t - cassSteadyConsumption P| < r) ∧
        Tendsto k atTop (𝓝 (cassSteady P)) ∧ Tendsto c atTop (𝓝 (cassSteadyConsumption P)) ∧
        ∀ k' c' : ℝ → ℝ, k' T = kT →
          (∀ t, T ≤ t →
            HasDerivAt k' (f (k' t) - c' t - (n + diffusionTechGrowth σ lam (a t) + δ) * k' t) t ∧
            HasDerivAt c' (c' t * ((deriv f (k' t) - δ - ρ) / θ -
              diffusionTechGrowth σ lam (a t))) t ∧
            |k' t - cassSteady P| ≤ r ∧ |c' t - cassSteadyConsumption P| ≤ r) →
          ∀ t, T ≤ t → k' t = k t ∧ c' t = c t := by
  set β := σ + g - lam with hβdef
  have hβ : 0 < β := by rw [hβdef]; linarith
  set as := diffusionGapStar σ g lam
  have has : 0 < as := diffusionGapStar_pos hσ hβ
  set D := a 0 - as
  set ks := cassSteady P
  set cs := cassSteadyConsumption P
  have hks : 0 < ks := (cassSteady_spec P).1
  have hks' : deriv f ks = ρ - n - (1 - θ) * g + (n + g + δ) := (cassSteady_spec P).2
  have hcs : 0 < cs := cassSteadyConsumption_pos P
  have hcsd : cs = f ks - (n + g + δ) * ks := rfl
  have hb : cs * deriv (deriv f) ks / θ < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hcs hf2) hθ
  set F : (Fin 3 → ℝ) → Fin 2 → ℝ := fun v =>
    ![dslF1 f ks σ as D (v 0) (v 1) (v 2), dslF2 f θ ks cs σ as D (v 0) (v 1) (v 2)]
  have hF : HasStrictFDerivAt F (0 : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ)) 0 := by
    refine hasStrictFDerivAt_pi'.2 fun i => ?_
    fin_cases i
    · exact (dslSmallLip_hasStrictFDerivAt
        (dslF1_smallLip hks has P.f_diff P.f_prime_cont)).congr_fderiv (by ext; simp)
    · exact (dslSmallLip_hasStrictFDerivAt
        (dslF2_smallLip hks has P.f_second P.f_second_cont)).congr_fderiv (by ext; simp)
  have hF0 : F 0 = 0 := by
    funext i
    fin_cases i <;> simp [F, dslF1, dslF2, dslPhi]
  obtain ⟨r, η, hr, hrκ, hη, H⟩ := stableManifold_jump_planar_forced (β := β / 2) (by positivity)
    !![ρ - n - (1 - θ) * g, -1; cs * deriv (deriv f) ks / θ, 0]
    (by rw [Matrix.det_fin_two]; simpa using hb) (by simp) F hF0 hF
    (r₀ := min ks cs / 2) (by positivity)
  refine ⟨-(2 / β) * Real.log (η / 2), η / 2, r, by positivity, hr, fun T hT kT hkT => ?_⟩
  set q0 := Real.exp (-(β / 2) * T)
  have hq0 : |q0| < η := by
    rw [abs_of_pos (Real.exp_pos _)]
    calc q0 ≤ Real.exp (-(β / 2) * (-(2 / β) * Real.log (η / 2))) :=
          Real.exp_le_exp.2 (by nlinarith)
      _ = η / 2 := by
          rw [show -(β / 2) * (-(2 / β) * Real.log (η / 2)) = Real.log (η / 2) by field_simp,
            Real.exp_log (by positivity)]
      _ < η := by linarith
  obtain ⟨x, y, hx0, hsol, hxl, hyl, huniq⟩ := H q0 (kT - ks) hq0 (by linarith)
  -- the technology growth rate as a function of the forcing state
  have hgj : ∀ t, diffusionTechGrowth σ lam (a t) =
      g + dslPhi σ as D (q0 * Real.exp (-(β / 2) * (t - T))) := by
    intro t
    have e : (q0 * Real.exp (-(β / 2) * (t - T))) ^ 2 = Real.exp (-β * t) := by
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    have hat : a t = as + D * (q0 * Real.exp (-(β / 2) * (t - T))) ^ 2 := by
      rw [e, diffusion_gap_closed_form hβ ha t]
      unfold diffusionGapPath
      rw [hβdef]
    have k : diffusionTechGrowth σ lam (a t) - diffusionTechGrowth σ lam as =
        σ * ((a t)⁻¹ - as⁻¹) := by
      unfold diffusionTechGrowth; simp only [one_div]; ring
    have hgs : diffusionTechGrowth σ lam as = g := diffusionTechGrowth_star hσ
    rw [hat] at k ⊢
    unfold dslPhi
    linarith
  -- the right sides in levels and in deviations agree
  have e1 : ∀ t X Y : ℝ,
      f (ks + X) - (cs + Y) - (n + diffusionTechGrowth σ lam (a t) + δ) * (ks + X) =
      (!![ρ - n - (1 - θ) * g, -1; cs * deriv (deriv f) ks / θ, 0] : Matrix _ _ ℝ) 0 0 * X +
        (!![ρ - n - (1 - θ) * g, -1; cs * deriv (deriv f) ks / θ, 0] : Matrix _ _ ℝ) 0 1 * Y +
        F ![q0 * Real.exp (-(β / 2) * (t - T)), X, Y] 0 := by
    intro t X Y
    rw [hgj t]
    simp only [F, dslF1, neg_mul, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, one_mul]
    rw [hks', hcsd]
    ring
  have e2 : ∀ t X Y : ℝ,
      (cs + Y) * ((deriv f (ks + X) - δ - ρ) / θ - diffusionTechGrowth σ lam (a t)) =
      (!![ρ - n - (1 - θ) * g, -1; cs * deriv (deriv f) ks / θ, 0] : Matrix _ _ ℝ) 1 0 * X +
        (!![ρ - n - (1 - θ) * g, -1; cs * deriv (deriv f) ks / θ, 0] : Matrix _ _ ℝ) 1 1 * Y +
        F ![q0 * Real.exp (-(β / 2) * (t - T)), X, Y] 1 := by
    intro t X Y
    rw [hgj t]
    simp only [F, dslF2, neg_mul, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, zero_mul,
      add_zero, Matrix.cons_val]
    rw [hks']
    field_simp
    ring
  refine ⟨fun t => ks + x (t - T), fun t => cs + y (t - T), by simp only [sub_self, hx0]; ring,
    fun t ht => ?_, ?_, ?_, fun k' c' hk' hkc t ht => ?_⟩
  · obtain ⟨hxd, hyd, hxb, hyb⟩ := hsol (t - T) (by linarith)
    have hmin1 : min ks cs ≤ ks := min_le_left _ _
    have hmin2 : min ks cs ≤ cs := min_le_right _ _
    have hxb' := abs_lt.1 hxb
    have hyb' := abs_lt.1 hyb
    refine ⟨by linarith, by linarith, ?_, ?_, by simpa using hxb, by simpa using hyb⟩
    · exact ((hxd.comp_sub_const t T).const_add ks).congr_deriv (e1 t _ _).symm
    · exact ((hyd.comp_sub_const t T).const_add cs).congr_deriv (e2 t _ _).symm
  · have := (hxl.comp (tendsto_atTop_add_const_right atTop (-T) tendsto_id)).const_add ks
    simpa [sub_eq_add_neg] using this
  · have := (hyl.comp (tendsto_atTop_add_const_right atTop (-T) tendsto_id)).const_add cs
    simpa [sub_eq_add_neg] using this
  · have h := huniq (fun s => k' (s + T) - ks) (fun s => c' (s + T) - cs)
      (by simp only [zero_add, hk']) (fun s hs => by
        obtain ⟨h1, h2, h3, h4⟩ := hkc (s + T) (by linarith)
        have e3 := e1 (s + T) (k' (s + T) - ks) (c' (s + T) - cs)
        have e4 := e2 (s + T) (k' (s + T) - ks) (c' (s + T) - cs)
        rw [add_sub_cancel, add_sub_cancel, add_sub_cancel_right] at e3 e4
        exact ⟨((h1.comp_add_const s T).sub_const ks).congr_deriv e3,
          ((h2.comp_add_const s T).sub_const cs).congr_deriv e4, h3, h4⟩)
      (t - T) (by linarith)
    simp only [sub_add_cancel] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

end DiffusionSaddleUnique

end Acemoglu.TechnologyDiffusion

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Tools for the global saddle path of the diffusion Ramsey system

Elementary lemmas used by `DiffusionSaddleGlobal` (Acemoglu, Proposition 18.3, MS pp. 709–710):

* `gsp_first_zero`, `gsp_last_zero`, `gsp_deriv_nonneg_right`, `gsp_deriv_nonpos_left`,
  `gsp_barrier`: scalar crossing arguments;
* `gsp_persist`: a two-variable persistence (invariance) lemma for a quasi-monotone pair;
* `gsp_exists_global`: a non-autonomous field on `ℝ × ℝ`, globally Lipschitz in the state and
  continuous in time, has a solution defined on all of `ℝ`;
* `gsp_dep`, `gsp_dep_continuous`: Lipschitz dependence on the initial state;
* `gsp_omega_invariant`: the set of cluster points at `+∞` of a bounded solution of an
  asymptotically autonomous system is invariant under the limiting autonomous system;
* `gsp_no_interior_max`: a second-order condition at an interior extremum;
* `gsp_average`: a perturbation `μ(t) → 0` differs from a `C¹` function with vanishing derivative
  by the derivative of a function tending to `0` (moving averages).
-/

namespace Acemoglu.TechnologyDiffusion

open Set Filter Topology
open Acemoglu.DifferentialEquations
open scoped NNReal

section SaddleODETools

/-- First zero of a continuous function that starts positive. -/
theorem gsp_first_zero {w : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t) (hw : Continuous w)
    (h0 : 0 < w s) (h1 : w t ≤ 0) :
    ∃ u, s < u ∧ u ≤ t ∧ w u = 0 ∧ ∀ v, s ≤ v → v < u → 0 < w v := by
  set S := Icc s t ∩ {v | w v ≤ 0}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_le hw continuous_const)
  obtain ⟨u, ⟨⟨hsu, hut⟩, hu⟩, hmin⟩ := hS.exists_isLeast ⟨t, ⟨hst, le_rfl⟩, h1⟩
  have hsu' : s < u := lt_of_le_of_ne hsu fun h => by
    subst h; exact absurd h0 (not_lt.2 hu)
  have hpos : ∀ v, s ≤ v → v < u → 0 < w v := fun v hv hvu => by
    by_contra hn
    exact absurd (hmin ⟨⟨hv, hvu.le.trans hut⟩, not_lt.1 hn⟩) (not_le.2 hvu)
  refine ⟨u, hsu', hut, le_antisymm hu ?_, hpos⟩
  refine ge_of_tendsto (hw.continuousWithinAt (s := Iio u) (x := u)) ?_
  filter_upwards [Ioo_mem_nhdsLT hsu'] with v hv using (hpos v hv.1.le hv.2).le

/-- Last zero of a continuous function that ends positive. -/
theorem gsp_last_zero {w : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t) (hw : Continuous w)
    (h0 : w s ≤ 0) (h1 : 0 < w t) :
    ∃ u, s ≤ u ∧ u < t ∧ w u = 0 ∧ ∀ v, u < v → v ≤ t → 0 < w v := by
  obtain ⟨u, h1', h2, h3, h4⟩ := gsp_first_zero (w := fun x => w (-x)) (s := -t) (t := -s)
    (by linarith) (by fun_prop) (by simpa using h1) (by simpa using h0)
  refine ⟨-u, by linarith, by linarith, h3, fun v hv hvt => ?_⟩
  simpa using h4 (-v) (by linarith) (by linarith)

theorem gsp_deriv_nonneg_right {w : ℝ → ℝ} {w' s t : ℝ} (hst : s < t) (hd : HasDerivAt w w' s)
    (h0 : w s = 0) (h : ∀ v, s < v → v ≤ t → 0 < w v) : 0 ≤ w' := by
  have h2 := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsGT_le_nhdsNE s)
  refine ge_of_tendsto h2 ?_
  filter_upwards [Ioo_mem_nhdsGT hst] with v hv
  rw [slope_def_field, h0, sub_zero]
  exact div_nonneg (h v hv.1 hv.2.le).le (by linarith [hv.1])

theorem gsp_deriv_nonpos_left {w : ℝ → ℝ} {w' s t : ℝ} (hst : s < t) (hd : HasDerivAt w w' t)
    (h0 : w t = 0) (h : ∀ v, s ≤ v → v < t → 0 < w v) : w' ≤ 0 := by
  have h2 := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsLT_le_nhdsNE t)
  refine le_of_tendsto h2 ?_
  filter_upwards [Ioo_mem_nhdsLT hst] with v hv
  rw [slope_def_field, h0, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (h v hv.1.le hv.2).le (by linarith [hv.2])

/-- Barrier: a function that starts positive and has a positive derivative at each of its zeros
stays positive. -/
theorem gsp_barrier {w w' : ℝ → ℝ} {s t : ℝ} (hd : ∀ u, HasDerivAt w (w' u) u) (h0 : 0 < w s)
    (h : ∀ u, s ≤ u → u ≤ t → w u = 0 → 0 < w' u) (hst : s ≤ t) : 0 < w t := by
  by_contra hn
  obtain ⟨u, h1, h2, h3, h4⟩ := gsp_first_zero hst
    (continuous_iff_continuousAt.2 fun u => (hd u).continuousAt) h0 (not_lt.1 hn)
  exact absurd (h u h1.le h2 h3) (not_lt.2 (gsp_deriv_nonpos_left h1 (hd u) h3 h4))

/-- Growth from a derivative bound on an interval. -/
theorem gsp_growth_on {w w' : ℝ → ℝ} {s t C : ℝ}
    (hd : ∀ u, s ≤ u → u ≤ t → HasDerivAt w (w' u) u) (hst : s ≤ t)
    (h : ∀ u, s ≤ u → u ≤ t → C ≤ w' u) : w s + C * (t - s) ≤ w t := by
  have := (convex_Icc s t).mul_sub_le_image_sub_of_le_deriv (f := w) (C := C)
    (fun u hu => (hd u hu.1 hu.2).continuousAt.continuousWithinAt)
    (fun u hu => by
      rw [interior_Icc] at hu
      exact (hd u hu.1.le hu.2.le).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      rw [interior_Icc] at hu
      rw [(hd u hu.1.le hu.2.le).deriv]; exact h u hu.1.le hu.2.le)
    s ⟨le_rfl, hst⟩ t ⟨hst, le_rfl⟩ hst
  linarith

theorem gsp_growth {w w' : ℝ → ℝ} {s t C : ℝ} (hd : ∀ u, HasDerivAt w (w' u) u) (hst : s ≤ t)
    (h : ∀ u, s ≤ u → u ≤ t → C ≤ w' u) : w s + C * (t - s) ≤ w t :=
  gsp_growth_on (fun u _ _ => hd u) hst h

theorem gsp_growth_le {w w' : ℝ → ℝ} {s t C : ℝ} (hd : ∀ u, HasDerivAt w (w' u) u) (hst : s ≤ t)
    (h : ∀ u, s ≤ u → u ≤ t → w' u ≤ C) : w t ≤ w s + C * (t - s) := by
  have := gsp_growth (w := fun u => -w u) (C := -C) (fun u => (hd u).neg) hst
    fun u h1 h2 => neg_le_neg (h u h1 h2)
  linarith

/-- Persistence: if `ż ≥ 0` whenever `w ≥ 0`, and `ẇ ≥ −Mw` whenever `w, z ≥ 0`, then from
`w(s) > 0`, `z(s) ≥ 0` onwards `w` stays positive and `z` does not fall below `z(s)`. -/
theorem gsp_persist {w w' z z' : ℝ → ℝ} {s M : ℝ}
    (hw : ∀ u, s ≤ u → HasDerivAt w (w' u) u)
    (hz : ∀ u, s ≤ u → HasDerivAt z (z' u) u) (h1 : ∀ u, s ≤ u → 0 ≤ w u → 0 ≤ z' u)
    (h2 : ∀ u, s ≤ u → 0 ≤ w u → 0 ≤ z u → -M * w u ≤ w' u) (hs : 0 < w s) (hzs : 0 ≤ z s)
    {t : ℝ} (ht : s ≤ t) : 0 < w t ∧ z s ≤ z t := by
  have hzmono : ∀ t, s ≤ t → (∀ u, s ≤ u → u ≤ t → 0 ≤ w u) → z s ≤ z t := fun t ht h => by
    have := gsp_growth_on (C := 0) (fun u hu _ => hz u hu) ht fun u hu hut => h1 u hu (h u hu hut)
    linarith
  have hpos : ∀ t, s ≤ t → 0 < w t := by
    intro t ht
    by_contra hn
    have hcont : Continuous fun u => w (max s u) := continuous_iff_continuousAt.2 fun u =>
      ContinuousAt.comp (f := fun u => max s u) (hw _ (le_max_left _ _)).continuousAt
        (by fun_prop)
    obtain ⟨u, hsu, hut, hu0, hup'⟩ := gsp_first_zero ht hcont (by simpa using hs)
      (by rw [max_eq_right ht]; exact not_lt.1 hn)
    rw [max_eq_right hsu.le] at hu0
    have hup : ∀ v, s ≤ v → v < u → 0 < w v := fun v hv hvu => by
      have := hup' v hv hvu
      rwa [max_eq_right hv] at this
    have hnn : ∀ v, s ≤ v → v ≤ u → 0 ≤ w v := fun v hv hvu => by
      rcases hvu.lt_or_eq with h | h
      · exact (hup v hv h).le
      · rw [h, hu0]
    have hE : ∀ v, s ≤ v → HasDerivAt (fun v => w v * Real.exp (M * v))
        (w' v * Real.exp (M * v) + w v * (Real.exp (M * v) * M)) v := fun v hv => by
      have := ((hasDerivAt_id v).const_mul M).exp
      simp only [id, mul_one] at this
      exact (hw v hv).mul this
    have := gsp_growth_on (C := 0) (fun v hv _ => hE v hv) hsu.le fun v hv hvu => by
      have h3 := h2 v hv (hnn v hv hvu)
        (hzs.trans (hzmono v hv fun x hx hxv => hnn x hx (hxv.trans hvu)))
      have : 0 ≤ (w' v + M * w v) * Real.exp (M * v) :=
        mul_nonneg (by linarith) (Real.exp_pos _).le
      linarith
    rw [hu0] at this
    have := mul_pos hs (Real.exp_pos (M * s))
    linarith
  exact ⟨hpos t ht, hzmono t ht fun u hu _ => (hpos u hu).le⟩

/-- A field on `ℝ × ℝ` that is continuous in time and globally Lipschitz in the state (uniformly
in time) has a solution on all of `ℝ` through every initial state. -/
theorem gsp_exists_global (g : ℝ × ℝ → ℝ → ℝ × ℝ) {K : ℝ≥0} (hc : ∀ x, Continuous (g x))
    (hl : ∀ t, LipschitzWith K fun x => g x t) (x₀ : ℝ × ℝ) :
    ∃ X : ℝ → ℝ × ℝ, X 0 = x₀ ∧ ∀ t, HasDerivAt X (g (X t) t) t := by
  have hret : ∀ R : ℝ, 0 ≤ R → ∃ ρ : ℝ × ℝ → ℝ × ℝ, LipschitzWith 1 ρ ∧
      (∀ x, ρ x ∈ Metric.closedBall x₀ R) ∧ ∀ x ∈ Metric.closedBall x₀ R, ρ x = x := by
    intro R hR
    obtain ⟨p, hp1, hp2, hp3⟩ := existUniq_retract_real x₀.1 R hR
    obtain ⟨q, hq1, hq2, hq3⟩ := existUniq_retract_real x₀.2 R hR
    refine ⟨fun x => (p x.1, q x.2), ?_, fun x => ?_, fun x hx => ?_⟩
    · have := (hp1.comp LipschitzWith.prod_fst).prodMk (hq1.comp LipschitzWith.prod_snd)
      simpa using this
    · rw [← closedBall_prod_same]; exact ⟨hp2 _, hq2 _⟩
    · rw [← closedBall_prod_same] at hx
      simp only [hp3 _ hx.1, hq3 _ hx.2]
  have hN : ∀ N : ℕ, (0 : ℝ) ∈ Icc (-(N : ℝ)) N := fun N => by constructor <;> simp
  have hex : ∀ N : ℕ, ∃ x : ℝ → ℝ × ℝ, IsIVPSolutionOn g univ x₀ 0 (Icc (-(N : ℝ)) N) x :=
    fun N => existUniq_exists_global g x₀ (hN N) (fun x => (hc x).continuousOn)
      (fun t _ => hl t) hret
  choose x hx using hex
  have heq : ∀ M N : ℕ, M ≤ N → EqOn (x M) (x N) (Icc (-(M : ℝ)) M) := fun M N h => by
    have h' : (M : ℝ) ≤ N := Nat.cast_le.2 h
    refine existUniq_eqOn (X := univ) (hN M) (fun t _ => (hl t).lipschitzOnWith) (hx M)
      ⟨(hx N).1, fun t ht => ⟨(((hx N).2 t ⟨?_, ?_⟩).1).mono (Icc_subset_Icc ?_ h'), trivial⟩⟩
    · linarith [ht.1]
    · linarith [ht.2]
    · linarith
  have hval : ∀ (N : ℕ) (t : ℝ), |t| ≤ N → x ⌈|t|⌉₊ t = x N t := fun N t ht =>
    heq _ N (Nat.ceil_le.2 ht) (abs_le.1 (Nat.le_ceil _))
  refine ⟨fun t => x ⌈|t|⌉₊ t, by simpa using (hx 0).1, fun t => ?_⟩
  obtain ⟨N, hNt⟩ := exists_nat_gt |t|
  have hev : (fun s => x ⌈|s|⌉₊ s) =ᶠ[𝓝 t] x N := by
    filter_upwards [(continuous_abs.tendsto t).eventually (gt_mem_nhds hNt)] with s hs
      using hval N s hs.le
  have hd := ((hx N).2 t (abs_le.1 hNt.le)).1.hasDerivAt
    (Icc_mem_nhds (abs_lt.1 hNt).1 (abs_lt.1 hNt).2)
  have hvt := hval N t hNt.le
  beta_reduce
  rw [hvt]
  exact hd.congr_of_eventuallyEq hev

/-- Lipschitz dependence on the initial state. -/
theorem gsp_dep {g : ℝ × ℝ → ℝ → ℝ × ℝ} {K : ℝ≥0} (hl : ∀ t, LipschitzWith K fun x => g x t)
    {X Y : ℝ → ℝ × ℝ} (hX : ∀ t, HasDerivAt X (g (X t) t) t)
    (hY : ∀ t, HasDerivAt Y (g (Y t) t) t) {t : ℝ} (ht : 0 ≤ t) :
    dist (X t) (Y t) ≤ dist (X 0) (Y 0) * Real.exp (K * t) := by
  have := dist_le_of_trajectories_ODE (v := fun t x => g x t) hl
    (fun s _ => (hX s).continuousAt.continuousWithinAt) (fun s _ => (hX s).hasDerivWithinAt)
    (fun s _ => (hY s).continuousAt.continuousWithinAt) (fun s _ => (hY s).hasDerivWithinAt)
    (a := 0) (b := t) le_rfl t ⟨ht, le_rfl⟩
  simpa using this

/-- Continuity in the initial state at a fixed date. -/
theorem gsp_dep_continuous {g : ℝ × ℝ → ℝ → ℝ × ℝ} {K : ℝ≥0}
    (hl : ∀ t, LipschitzWith K fun x => g x t) {S : ℝ → ℝ → ℝ × ℝ} {x₀ : ℝ → ℝ × ℝ}
    (hx₀ : Continuous x₀) (hS0 : ∀ q, S q 0 = x₀ q)
    (hS : ∀ q t, HasDerivAt (S q) (g (S q t) t) t) {t : ℝ} (ht : 0 ≤ t) :
    Continuous fun q => S q t := by
  rw [continuous_iff_continuousAt]
  intro q
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  have h1 : Tendsto (fun p => dist (x₀ p) (x₀ q) * Real.exp (K * t)) (𝓝 q) (𝓝 0) := by
    have := (tendsto_iff_dist_tendsto_zero.1 (hx₀.tendsto q)).mul_const (Real.exp (K * t))
    simpa using this
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) h1
  rw [← hS0 p, ← hS0 q]
  exact gsp_dep hl (hS p) (hS q) ht

/-- Invariance of the set of cluster points at `+∞`: if `Ẋ = g(X, t)` stays in a compact set `S`
on which `g(·, t) → G` uniformly, `G` globally Lipschitz, then through every cluster point `p` of
`X` at `+∞` there is a solution `Y` of `Ẏ = G(Y)` with `Y(1) = p`, all of whose values on `[0, 2]`
are cluster points of `X`. -/
theorem gsp_omega_invariant {g : ℝ × ℝ → ℝ → ℝ × ℝ} {G : ℝ × ℝ → ℝ × ℝ} {K : ℝ≥0}
    (hG : LipschitzWith K G) {S : Set (ℝ × ℝ)} (hS : IsCompact S) {X : ℝ → ℝ × ℝ}
    (hX : ∀ t, HasDerivAt X (g (X t) t) t) (hXS : ∀ t, 0 ≤ t → X t ∈ S)
    (hg : ∀ ε, 0 < ε → ∃ T, ∀ t, T ≤ t → ∀ x ∈ S, dist (g x t) (G x) ≤ ε) {p : ℝ × ℝ}
    (hp : MapClusterPt p atTop X) :
    ∃ Y : ℝ → ℝ × ℝ, Y 1 = p ∧ (∀ t, HasDerivAt Y (G (Y t)) t) ∧
      ∀ t, 0 ≤ t → t ≤ 2 → MapClusterPt (Y t) atTop X := by
  -- times `u n → ∞` with `X (u n) → p`
  have hfreq : ∀ n : ℕ, ∃ u : ℝ, (n : ℝ) + 1 ≤ u ∧ dist (X u) p < 1 / ((n : ℝ) + 1) := fun n => by
    have h1 := mapClusterPt_iff_frequently.1 hp _
      (Metric.ball_mem_nhds p (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))
    obtain ⟨u, hu1, hu2⟩ := (h1.and_eventually (eventually_ge_atTop ((n : ℝ) + 1))).exists
    exact ⟨u, hu2, hu1⟩
  choose u hu1 hu2 using hfreq
  have hup : Tendsto (fun n => X (u n)) atTop (𝓝 p) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (hu2 n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨p0, -, φ, hφ, hlim⟩ := hS.tendsto_subseq (x := fun n => X (u n - 1))
    fun n => hXS _ (by linarith [hu1 n, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  obtain ⟨Y, hY0, hY⟩ := gsp_exists_global (fun x _ => G x) (fun x => continuous_const)
    (fun _ => hG) p0
  have hub : Tendsto (fun n => u (φ n) - 1) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
    simp only [Function.comp]
    linarith [hu1 (φ n)]
  -- convergence of the translates
  have hconv : ∀ t, 0 ≤ t → t ≤ 2 → Tendsto (fun n => X (u (φ n) - 1 + t)) atTop (𝓝 (Y t)) := by
    intro t ht0 ht2
    rw [tendsto_iff_dist_tendsto_zero]
    have hbound : ∀ ε, 0 < ε → ∀ᶠ n in atTop, dist (X (u (φ n) - 1 + t)) (Y t) ≤
        gronwallBound (dist (X (u (φ n) - 1)) p0) K ε t := by
      intro ε hε
      obtain ⟨T, hT⟩ := hg ε hε
      filter_upwards [hub.eventually (eventually_ge_atTop (max T 0))] with n hn
      have hn1 := (le_max_left _ _).trans hn
      have hn2 := (le_max_right _ _).trans hn
      have hZ : ∀ s, HasDerivAt (fun s => X (u (φ n) - 1 + s))
          (g (X (u (φ n) - 1 + s)) (u (φ n) - 1 + s)) s := fun s =>
        (hX _).comp_const_add (u (φ n) - 1) s
      have := dist_le_of_approx_trajectories_ODE (v := fun _ x => G x) (K := K) (a := 0) (b := t)
        (εf := ε) (εg := 0) (δ := dist (X (u (φ n) - 1)) p0) (fun _ => hG)
        (fun s _ => (hZ s).continuousAt.continuousWithinAt)
        (fun s _ => (hZ s).hasDerivWithinAt)
        (fun s hs => hT _ (by linarith [hs.1]) _ (hXS _ (by linarith [hs.1])))
        (fun s _ => (hY s).continuousAt.continuousWithinAt) (fun s _ => (hY s).hasDerivWithinAt)
        (fun s _ => by simp) (by simp [hY0]) t ⟨ht0, le_rfl⟩
      simpa using this
    have hd : Tendsto (fun n => dist (X (u (φ n) - 1)) p0) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.1 hlim
    rw [Metric.tendsto_atTop]
    intro η hη
    -- the Grönwall bound is `δ e^{Kt} + ε C`
    have hC : ∀ δ ε : ℝ, gronwallBound δ K ε t =
        δ * Real.exp (K * t) + ε * gronwallBound 0 K 1 t := by
      intro δ ε
      by_cases hK : (K : ℝ) = 0
      · simp [hK, gronwallBound_K0]
      · rw [gronwallBound_of_K_ne_0 hK, gronwallBound_of_K_ne_0 hK]; ring
    have hC0 : 0 ≤ gronwallBound 0 K 1 t := by
      have := gronwallBound_mono (δ := 0) (ε := 1) (K := K) le_rfl zero_le_one K.2 ht0
      simpa [gronwallBound_x0] using this
    set C := gronwallBound 0 K 1 t
    have h1 := hbound (η / (2 * (C + 1))) (by positivity)
    have h2 : ∀ᶠ n in atTop, dist (X (u (φ n) - 1)) p0 * Real.exp (K * t) < η / 2 := by
      have := hd.mul_const (Real.exp (K * t))
      rw [zero_mul] at this
      exact this.eventually (gt_mem_nhds (by positivity))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and h2)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h3, h4⟩ := hN n hn
    rw [hC] at h3
    have h5 : η / (2 * (C + 1)) * C ≤ η / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    linarith
  refine ⟨Y, ?_, hY, fun t h0 h2 => ?_⟩
  · refine tendsto_nhds_unique (hconv 1 zero_le_one one_le_two) ?_
    simpa [Function.comp_def] using hup.comp hφ.tendsto_atTop
  · refine MapClusterPt.of_comp (φ := fun n => u (φ n) - 1 + t)
      (tendsto_atTop_add_const_right _ t hub) ?_
    exact (hconv t h0 h2).mapClusterPt

/-- At an interior local maximum `y'` vanishes and `y''` is not positive. -/
theorem gsp_no_interior_max {y y' : ℝ → ℝ} {t y'' : ℝ} (hy : ∀ s, HasDerivAt y (y' s) s)
    (hy' : HasDerivAt y' y'' t) (hmax : IsLocalMax y t) : y' t = 0 ∧ y'' ≤ 0 := by
  have h0 : y' t = 0 := hmax.hasDerivAt_eq_zero (hy t)
  refine ⟨h0, ?_⟩
  by_contra hn
  have hde : deriv y = y' := funext fun s => (hy s).deriv
  have hmin := isLocalMin_of_deriv_deriv_pos (f := y) (x₀ := t)
    (by rw [hde, hy'.deriv]; exact not_le.1 hn) (by rw [hde, h0]) (hy t).continuousAt
  have hc : y =ᶠ[𝓝 t] fun _ => y t := by
    filter_upwards [hmin, hmax] with s h1 h2 using le_antisymm h2 h1
  have h2 := hc.deriv.deriv_eq
  rw [hde, hy'.deriv] at h2
  simp only [deriv_const'] at h2
  exact hn h2.le

/-- Moving averages: a continuous `μ` with `|μ| ≤ B` on `ℝ` and `μ(t) → 0` can be written as
`μ = ν − ḣ` with `h, ν → 0`, `|h|, |ν| ≤ B`, and `ν` differentiable with bounded derivative
tending to `0`. (`ν(t) = ∫_t^{t+1} μ`.) -/
theorem gsp_average {μ : ℝ → ℝ} {B : ℝ} (hμ : Continuous μ) (hB : ∀ t, |μ t| ≤ B)
    (hlim : Tendsto μ atTop (𝓝 0)) :
    ∃ h ν ν' : ℝ → ℝ, (∀ t, HasDerivAt h (ν t - μ t) t) ∧ (∀ t, HasDerivAt ν (ν' t) t) ∧
      (∀ t, |h t| ≤ B) ∧ (∀ t, |ν t| ≤ B) ∧ (∀ t, |ν' t| ≤ 2 * B) ∧
      Tendsto h atTop (𝓝 0) ∧ Tendsto ν atTop (𝓝 0) ∧ Tendsto ν' atTop (𝓝 0) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set M : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, μ s
  have hM : ∀ t, HasDerivAt M (μ t) t := fun t => hμ.integral_hasStrictDerivAt 0 t |>.hasDerivAt
  have hMc : Continuous M := continuous_iff_continuousAt.2 fun t => (hM t).continuousAt
  set J : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, M s
  have hJ : ∀ t, HasDerivAt J (M t) t := fun t => hMc.integral_hasStrictDerivAt 0 t |>.hasDerivAt
  have hJ1 : ∀ t, HasDerivAt (fun s => J (s + 1)) (M (t + 1)) t := fun t =>
    (hJ (t + 1)).comp_add_const t 1
  have hM1 : ∀ t, HasDerivAt (fun s => M (s + 1)) (μ (t + 1)) t := fun t =>
    (hM (t + 1)).comp_add_const t 1
  -- increments of `M` over at most one unit
  have hMd : ∀ (C t v : ℝ), 0 ≤ C → (∀ s, t ≤ s → |μ s| ≤ C) → t ≤ v → v ≤ t + 1 →
      |M v - M t| ≤ C := fun C t v hC0 hC h1 h2 => by
    have a1 := gsp_growth (C := -C) hM h1 fun s hs _ => (abs_le.1 (hC s hs)).1
    have a2 := gsp_growth_le (C := C) hM h1 fun s hs _ => (abs_le.1 (hC s hs)).2
    rw [abs_le]
    constructor <;> nlinarith
  have hJd : ∀ (C t : ℝ), 0 ≤ C → (∀ s, t ≤ s → |μ s| ≤ C) →
      |J (t + 1) - J t - M t| ≤ C := fun C t hC0 hC => by
    have a1 := gsp_growth (C := M t - C) hJ (by linarith : t ≤ t + 1) fun s h1 h2 => by
      linarith [(abs_le.1 (hMd C t s hC0 hC h1 h2)).1]
    have a2 := gsp_growth_le (C := M t + C) hJ (by linarith : t ≤ t + 1) fun s h1 h2 => by
      linarith [(abs_le.1 (hMd C t s hC0 hC h1 h2)).2]
    rw [abs_le]
    constructor <;> linarith
  have hev : ∀ ε, 0 < ε → ∃ T, ∀ t, T ≤ t → ∀ s, t ≤ s → |μ s| ≤ ε := fun ε hε => by
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually (Metric.ball_mem_nhds 0 hε))
    refine ⟨T, fun t ht s hs => ?_⟩
    have := hT s (ht.trans hs)
    rw [Real.dist_eq, sub_zero] at this
    exact this.le
  have hto : ∀ F : ℝ → ℝ, (∀ (C t : ℝ), 0 ≤ C → (∀ s, t ≤ s → |μ s| ≤ C) → |F t| ≤ C) →
      Tendsto F atTop (𝓝 0) := fun F hF => by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T, hT⟩ := hev (ε / 2) (by linarith)
    refine ⟨T, fun t ht => ?_⟩
    rw [Real.dist_eq, sub_zero]
    linarith [hF (ε / 2) t (by linarith) (hT t ht)]
  refine ⟨fun t => J (t + 1) - J t - M t, fun t => M (t + 1) - M t, fun t => μ (t + 1) - μ t,
    fun t => ((hJ1 t).sub (hJ t)).sub (hM t), fun t => (hM1 t).sub (hM t),
    fun t => hJd B t hB0 fun s _ => hB s,
    fun t => hMd B t _ hB0 (fun s _ => hB s) (by linarith) le_rfl, fun t => ?_, hto _ hJd,
    hto _ fun C t h0 hC => hMd C t _ h0 hC (by linarith) le_rfl, ?_⟩
  · have h1 := abs_le.1 (hB (t + 1))
    have h2 := abs_le.1 (hB t)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have := (hlim.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)).sub hlim
    simpa using this

end SaddleODETools

end Acemoglu.TechnologyDiffusion

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Global saddle path of the diffusion Ramsey system: truncation, barriers, persistence

Acemoglu, *Introduction to Modern Economic Growth*, Proposition 18.3, MS pp. 709–710.

With `μ(t) = gⱼ(t) − g → 0`, `m = n + g + δ`, `r = ρ + δ + θg` and `q = ln c` the normalised
system is `k̇ = f(k) − e^q − (m + μ(t))k`, `q̇ = (f'(k) − r)/θ − μ(t)`. This module contains

* `gspField`: the system with `k` clamped to `[a, b]` inside `f, f'` and `q` capped at `Q` inside
  the exponential, and `gspField_lipschitz` (globally Lipschitz);
* `gsp_low_curve`, `gsp_up_curve`: two moving barriers `κ(t) = x₀e^{h(t)}` with
  `γ = f(κ) − (m + μ)κ − κ̇`, one near `k = 0` (consumption `γ` grows more slowly than the Euler
  equation requires) and one slightly above `k*` (faster);
* `gsp_low_persist`, `gsp_up_persist`: below the low barrier with `c > γ`, or above the upper
  barrier with `c < γ`, a path stays there for ever; `gsp_low_cross`: a path that crosses the low
  barrier does so with `c > γ`;
* `gsp_over`: too low consumption leads above the upper barrier; `gsp_under`: too high consumption
  leads below the low one.
-/

namespace Acemoglu.TechnologyDiffusion

open Set Filter Topology
open RamseyCassKoopmans
open scoped NNReal

section DiffusionSaddleBarriers

/-- Clamp of `k` to `[a, b]`. -/
noncomputable def gspClamp (a b k : ℝ) : ℝ := max a (min b k)

/-- The normalised diffusion Ramsey system in `(k, ln c)`, truncated: `k` is clamped to `[a, b]`
inside `f, f'`, and `ln c` is capped at `Q` inside the exponential. -/
noncomputable def gspField (f : ℝ → ℝ) (θ m r a b Q : ℝ) (μ : ℝ → ℝ) (x : ℝ × ℝ) (t : ℝ) :
    ℝ × ℝ :=
  (f (gspClamp a b x.1) - Real.exp (min x.2 Q) - (m + μ t) * x.1,
    (deriv f (gspClamp a b x.1) - r) / θ - μ t)

theorem gspClamp_ge (a b k : ℝ) : a ≤ gspClamp a b k := le_max_left _ _

theorem gspClamp_le {a b : ℝ} (hab : a ≤ b) (k : ℝ) : gspClamp a b k ≤ b :=
  max_le hab (min_le_left _ _)

theorem gspClamp_of_mem {a b k : ℝ} (h1 : a ≤ k) (h2 : k ≤ b) : gspClamp a b k = k := by
  unfold gspClamp; rw [min_eq_right h2, max_eq_right h1]

theorem gspClamp_abs_sub_le (a b x y : ℝ) : |gspClamp a b x - gspClamp a b y| ≤ |x - y| := by
  have := ((LipschitzWith.id.const_min b).const_max a).dist_le_mul x y
  simpa [Real.dist_eq, gspClamp] using this

theorem gsp_lip_of_deriv {φ φ' : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s) {L : ℝ}
    (hd : ∀ x ∈ s, HasDerivAt φ (φ' x) x) (hL : ∀ x ∈ s, |φ' x| ≤ L) {x y : ℝ} (hx : x ∈ s)
    (hy : y ∈ s) : |φ x - φ y| ≤ L * |x - y| :=
  hs.norm_image_sub_le_of_norm_hasDerivWithin_le (fun z hz => (hd z hz).hasDerivWithinAt) hL hy hx

/-- The truncated field is Lipschitz in the state, uniformly in time. -/
theorem gspField_lipschitz {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m)
    {θ r a b Q B : ℝ} (hθ : 0 < θ) (ha : 0 < a) (hab : a ≤ b) {μ : ℝ → ℝ}
    (hB : ∀ t, |μ t| ≤ B) :
    ∃ K : ℝ≥0, ∀ t, LipschitzWith K fun x => gspField f θ m r a b Q μ x t := by
  have hsub : Icc a b ⊆ Ioi 0 := fun x hx => ha.trans_le hx.1
  obtain ⟨L1, hL1⟩ := isCompact_Icc.exists_bound_of_continuousOn (P.f_prime_cont.mono hsub)
  obtain ⟨L2, hL2⟩ := isCompact_Icc.exists_bound_of_continuousOn (P.f_second_cont.mono hsub)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hL10 : 0 ≤ L1 := (norm_nonneg _).trans (hL1 a ⟨le_rfl, hab⟩)
  have hL20 : 0 ≤ L2 := (norm_nonneg _).trans (hL2 a ⟨le_rfl, hab⟩)
  have hcl : ∀ x, gspClamp a b x ∈ Icc a b := fun x => ⟨gspClamp_ge _ _ _, gspClamp_le hab _⟩
  have h1 : ∀ x y, |f (gspClamp a b x) - f (gspClamp a b y)| ≤ L1 * |x - y| := fun x y =>
    (gsp_lip_of_deriv (convex_Icc a b) (fun z hz => (P.f_diff z (hsub hz)).hasDerivAt) hL1
      (hcl x) (hcl y)).trans (mul_le_mul_of_nonneg_left (gspClamp_abs_sub_le a b x y) hL10)
  have h2 : ∀ x y, |deriv f (gspClamp a b x) - deriv f (gspClamp a b y)| ≤ L2 * |x - y| :=
    fun x y =>
    (gsp_lip_of_deriv (convex_Icc a b) (fun z hz => (P.f_second z (hsub hz)).hasDerivAt) hL2
      (hcl x) (hcl y)).trans (mul_le_mul_of_nonneg_left (gspClamp_abs_sub_le a b x y) hL20)
  have h3 : ∀ x y, |Real.exp (min x Q) - Real.exp (min y Q)| ≤ Real.exp Q * |x - y| :=
    fun x y => by
    have a1 := gsp_lip_of_deriv (convex_Iic Q) (L := Real.exp Q)
      (fun z _ => Real.hasDerivAt_exp z)
      (fun z hz => by rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.2 hz)
      (mem_Iic.2 (min_le_right x Q)) (mem_Iic.2 (min_le_right y Q))
    refine a1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    have := (LipschitzWith.id.min_const Q).dist_le_mul x y
    simpa [Real.dist_eq] using this
  refine ⟨Real.toNNReal (L1 + Real.exp Q + (|m| + B) + L2 / θ), fun t => ?_⟩
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hx1 : |x.1 - y.1| ≤ dist x y := by rw [← Real.dist_eq]; exact le_max_left _ _
  have hx2 : |x.2 - y.2| ≤ dist x y := by rw [← Real.dist_eq]; exact le_max_right _ _
  have hD : 0 ≤ dist x y := dist_nonneg
  have hE := Real.exp_pos Q
  have hθ2 : 0 ≤ L2 / θ := by positivity
  rw [Real.coe_toNNReal _ (by positivity)]
  refine max_le ?_ ?_
  · rw [Real.dist_eq]
    simp only [gspField]
    have hmμ : |m + μ t| ≤ |m| + B := (abs_add_le _ _).trans (by linarith [hB t])
    have e : f (gspClamp a b x.1) - Real.exp (min x.2 Q) - (m + μ t) * x.1 -
        (f (gspClamp a b y.1) - Real.exp (min y.2 Q) - (m + μ t) * y.1) =
        (f (gspClamp a b x.1) - f (gspClamp a b y.1)) -
          (Real.exp (min x.2 Q) - Real.exp (min y.2 Q)) - (m + μ t) * (x.1 - y.1) := by ring
    rw [e]
    have a1 := (h1 x.1 y.1).trans (mul_le_mul_of_nonneg_left hx1 hL10)
    have a2 := (h3 x.2 y.2).trans (mul_le_mul_of_nonneg_left hx2 hE.le)
    have a3 : |(m + μ t) * (x.1 - y.1)| ≤ (|m| + B) * dist x y := by
      rw [abs_mul]; exact mul_le_mul hmμ hx1 (abs_nonneg _) (by positivity)
    have a4 := mul_nonneg hθ2 hD
    calc _ ≤ |f (gspClamp a b x.1) - f (gspClamp a b y.1)| +
          |Real.exp (min x.2 Q) - Real.exp (min y.2 Q)| + |(m + μ t) * (x.1 - y.1)| :=
          (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
      _ ≤ _ := by linarith
  · rw [Real.dist_eq]
    simp only [gspField]
    have e : (deriv f (gspClamp a b x.1) - r) / θ - μ t -
        ((deriv f (gspClamp a b y.1) - r) / θ - μ t) =
        (deriv f (gspClamp a b x.1) - deriv f (gspClamp a b y.1)) / θ := by ring
    rw [e, abs_div, abs_of_pos hθ]
    have a1 := (h2 x.1 y.1).trans (mul_le_mul_of_nonneg_left hx1 hL20)
    have a2 : |deriv f (gspClamp a b x.1) - deriv f (gspClamp a b y.1)| / θ ≤
        L2 / θ * dist x y := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right a1 hθ.le
    have a3 : 0 ≤ (L1 + Real.exp Q + (|m| + B)) * dist x y := by positivity
    linarith

theorem gspField_continuous (f : ℝ → ℝ) (θ m r a b Q : ℝ) {μ : ℝ → ℝ} (hμ : Continuous μ)
    (x : ℝ × ℝ) : Continuous (gspField f θ m r a b Q μ x) := by
  unfold gspField; fun_prop

/-! ### Concavity facts -/

theorem gsp_deriv_anti {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m) :
    StrictAntiOn (deriv f) (Ioi 0) :=
  (P.f_conc.subset Ioi_subset_Ici_self (convex_Ioi 0)).strictAntiOn_deriv P.f_diff

theorem gsp_deriv_anti_le {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m) {x y : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) : deriv f y ≤ deriv f x :=
  (gsp_deriv_anti P).antitoneOn (mem_Ioi.2 hx) (mem_Ioi.2 (hx.trans_le hxy)) hxy

theorem gsp_f_mono {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m) {x y : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) : f x ≤ f y := by
  have : MonotoneOn f (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun z hz => (P.f_diff z hz).continuousAt.continuousWithinAt)
      (fun z hz => ?_) fun z hz => ?_
    · rw [interior_Ioi] at hz; exact (P.f_diff z hz).differentiableWithinAt
    · rw [interior_Ioi] at hz; exact (P.f_prime_pos z hz).le
  exact this (mem_Ioi.2 hx) (mem_Ioi.2 (hx.trans_le hxy)) hxy

theorem gsp_tangent {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m) {k : ℝ} (hk : 0 < k) :
    deriv f k * k ≤ f k := by
  have := P.f_conc.concaveOn.deriv_le_slope (x := 0) (y := k) (mem_Ici.2 le_rfl)
    (mem_Ici.2 hk.le) hk (P.f_diff k hk)
  rwa [slope_def_field, P.f_zero, sub_zero, sub_zero, le_div_iff₀ hk] at this

theorem gsp_f_pos {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m) {k : ℝ} (hk : 0 < k) :
    0 < f k :=
  (mul_pos (P.f_prime_pos k hk) hk).trans_le (gsp_tangent P hk)

theorem gsp_chord {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m) {y K : ℝ} (hy : 0 < y)
    (hyK : y ≤ K) : y / K * f K ≤ f y := by
  have hK : 0 < K := hy.trans_le hyK
  have h1 : y / K ≤ 1 := (div_le_one hK).2 hyK
  have := P.f_conc.concaveOn.2 (mem_Ici.2 le_rfl : (0 : ℝ) ∈ Ici 0) (mem_Ici.2 hK.le)
    (sub_nonneg.2 h1) (by positivity : 0 ≤ y / K) (by ring)
  simpa [P.f_zero, div_mul_cancel₀ y hK.ne'] using this

/-! ### Barrier curves -/

/-- The derivatives along `κ = x₀e^h`, `ḣ = ν − μ`, and `γ = f(κ) − (m + ν)κ`. -/
theorem gsp_curve_deriv {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m)
    {μ h ν ν' : ℝ → ℝ} (hh : ∀ t, HasDerivAt h (ν t - μ t) t) (hν : ∀ t, HasDerivAt ν (ν' t) t)
    {x₀ : ℝ} (hx₀ : 0 < x₀) (t : ℝ) :
    HasDerivAt (fun s => x₀ * Real.exp (h s)) ((ν t - μ t) * (x₀ * Real.exp (h t))) t ∧
    HasDerivAt (fun s => f (x₀ * Real.exp (h s)) - (m + ν s) * (x₀ * Real.exp (h s)))
      (deriv f (x₀ * Real.exp (h t)) * ((ν t - μ t) * (x₀ * Real.exp (h t))) -
        (ν' t * (x₀ * Real.exp (h t)) +
          (m + ν t) * ((ν t - μ t) * (x₀ * Real.exp (h t))))) t := by
  have h1 : HasDerivAt (fun s => x₀ * Real.exp (h s)) ((ν t - μ t) * (x₀ * Real.exp (h t))) t :=
    ((hh t).exp.const_mul x₀).congr_deriv (by ring)
  refine ⟨h1, ?_⟩
  exact ((P.f_diff _ (mul_pos hx₀ (Real.exp_pos (h t)))).hasDerivAt.comp t h1).sub
    (((hν t).const_add m).mul h1)

/-- Near `k = 0` the marginal product is so high that `γ = f(κ) − (m + ν)κ` is positive and grows
more slowly than the Euler equation requires. -/
theorem gsp_low_curve {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m) {θ B : ℝ} (r : ℝ)
    (hθ : 0 < θ) (hB : 0 ≤ B) :
    ∃ κ₀, 0 < κ₀ ∧ ∀ κ, 0 < κ → κ ≤ κ₀ → ∀ μ ν ν' : ℝ, |μ| ≤ B → |ν| ≤ B → |ν'| ≤ 2 * B →
      0 < f κ - (m + ν) * κ ∧
      deriv f κ * ((ν - μ) * κ) - (ν' * κ + (m + ν) * ((ν - μ) * κ)) <
        (f κ - (m + ν) * κ) * ((deriv f κ - r) / θ - μ) := by
  have hm := P.m_pos
  obtain ⟨κ₀, hκ₀, hκ⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).1
    (P.f_inada0.eventually (eventually_ge_atTop (max (2 * (m + B) + 1) (r + θ * (11 * B + 1)))))
  refine ⟨κ₀, hκ₀, fun κ h0 h1 μ ν ν' hμ hν hν' => ?_⟩
  have hp := hκ ⟨h0, h1⟩
  simp only [mem_ofPred_eq, max_le_iff] at hp
  obtain ⟨hp1, hp2⟩ := hp
  have hD := gsp_tangent P h0
  set p := deriv f κ
  set D := f κ
  obtain ⟨hμ1, hμ2⟩ := abs_le.1 hμ
  obtain ⟨hν1, hν2⟩ := abs_le.1 hν
  obtain ⟨hν3, hν4⟩ := abs_le.1 hν'
  have hpκ : (2 * (m + B) + 1) * κ ≤ D := (mul_le_mul_of_nonneg_right hp1 h0.le).trans hD
  have hγ : D / 2 ≤ D - (m + ν) * κ := by
    have : (m + ν) * κ ≤ (m + B) * κ := mul_le_mul_of_nonneg_right (by linarith) h0.le
    nlinarith
  have hDpos : 0 < D := gsp_f_pos P h0
  refine ⟨by linarith, ?_⟩
  have hBκ : 0 ≤ B * κ := by positivity
  have t1 : p * ((ν - μ) * κ) ≤ 2 * B * D := by
    have : p * κ * (ν - μ) ≤ p * κ * (2 * B) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_pos (P.f_prime_pos κ h0) h0).le
    nlinarith
  have t2 : -(ν' * κ) ≤ 2 * B * D := by
    have a1 : -(ν' * κ) ≤ 2 * (B * κ) := by nlinarith
    have a2 : κ ≤ D := by nlinarith [mul_nonneg (add_nonneg hm.le hB) h0.le]
    nlinarith
  have t3 : -((m + ν) * ((ν - μ) * κ)) ≤ B * D := by
    have a0 : |(m + ν) * (ν - μ)| ≤ (m + B) * (2 * B) := by
      rw [abs_mul]
      refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_le]; constructor <;> linarith
    have a1 : -((m + ν) * ((ν - μ) * κ)) ≤ (m + B) * (2 * B) * κ := by
      nlinarith [neg_abs_le ((m + ν) * (ν - μ))]
    have a2 : 2 * (m + B) * κ ≤ D := by nlinarith
    nlinarith
  have hrate : 10 * B < (p - r) / θ - μ := by
    have : 11 * B + 1 ≤ (p - r) / θ := by rw [le_div_iff₀ hθ]; linarith
    linarith
  have hfin : D / 2 * (10 * B) < (D - (m + ν) * κ) * ((p - r) / θ - μ) :=
    mul_lt_mul' hγ hrate (by positivity) (by linarith)
  linarith

/-- Slightly above `k*` a moving barrier whose consumption eventually grows faster than the Euler
equation requires, together with the bounds used later. -/
theorem gsp_up_curve {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m) {θ : ℝ}
    (hθ : 0 < θ) {μ h ν ν' : ℝ → ℝ} (hμ : Tendsto μ atTop (𝓝 0)) (hh : Tendsto h atTop (𝓝 0))
    (hν : Tendsto ν atTop (𝓝 0)) (hν' : Tendsto ν' atTop (𝓝 0)) :
    ∃ K₁ K₂ Γ m₂ T : ℝ, 0 < K₁ ∧ 0 < Γ ∧ m₂ * K₂ < f K₂ ∧ 0 < K₂ ∧ 0 ≤ T ∧ ∀ t, T ≤ t →
      0 < m + μ t ∧ m + μ t < m₂ ∧ K₁ * Real.exp (h t) < K₂ ∧
      Γ < f (K₁ * Real.exp (h t)) - (m + ν t) * (K₁ * Real.exp (h t)) ∧
      (f (K₁ * Real.exp (h t)) - (m + ν t) * (K₁ * Real.exp (h t))) *
          ((deriv f (K₁ * Real.exp (h t)) - (d + m)) / θ - μ t) <
        deriv f (K₁ * Real.exp (h t)) * ((ν t - μ t) * (K₁ * Real.exp (h t))) -
          (ν' t * (K₁ * Real.exp (h t)) +
            (m + ν t) * ((ν t - μ t) * (K₁ * Real.exp (h t)))) := by
  obtain ⟨hks, hks'⟩ := cassSteady_spec P
  set ks := cassSteady P
  have hcs : 0 < f ks - m * ks := cassSteadyConsumption_pos P
  have hcont : ContinuousAt (fun k => f k - m * k) ks :=
    (P.f_diff ks hks).continuousAt.sub (continuousAt_const.mul continuousAt_id)
  obtain ⟨K₂, hK₂c, hK₂⟩ := (((hcont.eventually (lt_mem_nhds hcs)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Ioi ks ∈ 𝓝[>] ks)).exists
  have hK₂' : ks < K₂ := hK₂
  have hK₂0 : 0 < K₂ := hks.trans hK₂'
  set K₁ := (ks + K₂) / 2
  have hK₁ : ks < K₁ := by simp only [K₁]; linarith
  have hK₁2 : K₁ < K₂ := by simp only [K₁]; linarith
  have hK₁0 : 0 < K₁ := hks.trans hK₁
  have hΓ : 0 < f K₁ - m * K₁ := by
    have h1 := gsp_chord P hK₁0 hK₁2.le
    have h2 : m * K₁ < K₁ / K₂ * f K₂ := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hK₂0]; nlinarith
    linarith
  have hd1 : deriv f K₁ < d + m := by
    rw [← hks']; exact gsp_deriv_anti P (mem_Ioi.2 hks) (mem_Ioi.2 hK₁0) hK₁
  -- limits along the curve
  have hκ : Tendsto (fun t => K₁ * Real.exp (h t)) atTop (𝓝 K₁) := by
    have := ((Real.continuous_exp.tendsto 0).comp hh).const_mul K₁
    simpa [Function.comp_def] using this
  have hfκ : Tendsto (fun t => f (K₁ * Real.exp (h t))) atTop (𝓝 (f K₁)) :=
    (P.f_diff K₁ hK₁0).continuousAt.tendsto.comp hκ
  have hfκ' : Tendsto (fun t => deriv f (K₁ * Real.exp (h t))) atTop (𝓝 (deriv f K₁)) :=
    (P.f_second K₁ hK₁0).continuousAt.tendsto.comp hκ
  have hmν : Tendsto (fun t => m + ν t) atTop (𝓝 m) := by simpa using hν.const_add m
  have hmμ : Tendsto (fun t => m + μ t) atTop (𝓝 m) := by simpa using hμ.const_add m
  have hγ := hfκ.sub (hmν.mul hκ)
  have hdκ : Tendsto (fun t => (ν t - μ t) * (K₁ * Real.exp (h t))) atTop (𝓝 0) := by
    simpa using (hν.sub hμ).mul hκ
  have hdγ : Tendsto (fun t => deriv f (K₁ * Real.exp (h t)) * ((ν t - μ t) *
      (K₁ * Real.exp (h t))) - (ν' t * (K₁ * Real.exp (h t)) +
        (m + ν t) * ((ν t - μ t) * (K₁ * Real.exp (h t))))) atTop (𝓝 0) := by
    simpa using (hfκ'.mul hdκ).sub ((hν'.mul hκ).add (hmν.mul hdκ))
  have hrhs := hγ.mul (((hfκ'.sub_const (d + m)).div_const θ).sub hμ)
  have hneg : (f K₁ - m * K₁) * ((deriv f K₁ - (d + m)) / θ - 0) < 0 := by
    rw [sub_zero]
    exact mul_neg_of_pos_of_neg hΓ (div_neg_of_neg_of_pos (by linarith) hθ)
  have hm2 : m < (m + f K₂ / K₂) / 2 := by
    have : m < f K₂ / K₂ := by rw [lt_div_iff₀ hK₂0]; linarith
    linarith
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((hmμ.eventually (lt_mem_nhds P.m_pos)).and
    ((hmμ.eventually (gt_mem_nhds hm2)).and ((hκ.eventually (gt_mem_nhds hK₁2)).and
      ((hγ.eventually (lt_mem_nhds (half_lt_self hΓ))).and
        (hrhs.eventually_lt hdγ hneg)))))
  refine ⟨K₁, K₂, (f K₁ - m * K₁) / 2, (m + f K₂ / K₂) / 2, max T 0, hK₁0, by linarith, ?_, hK₂0,
    le_max_right _ _, fun t ht => hT t ((le_max_left _ _).trans ht)⟩
  have : f K₂ / K₂ * K₂ = f K₂ := div_mul_cancel₀ _ hK₂0.ne'
  nlinarith

/-! ### Persistence beyond the barriers -/

/-- Below the low barrier with consumption above `e^ℓ` a path stays there. -/
theorem gsp_low_persist {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m)
    {θ r a b Q B : ℝ} (hθ : 0 < θ) (ha : 0 < a) {μ k q κ ℓ ℓ' : ℝ → ℝ}
    (hB : ∀ t, |μ t| ≤ B)
    (hk : ∀ t, HasDerivAt k
      (f (gspClamp a b (k t)) - Real.exp (min (q t) Q) - (m + μ t) * k t) t)
    (hq : ∀ t, HasDerivAt q ((deriv f (gspClamp a b (k t)) - r) / θ - μ t) t)
    (hκ : ∀ t, HasDerivAt κ (f (κ t) - Real.exp (ℓ t) - (m + μ t) * κ t) t)
    (hℓ : ∀ t, HasDerivAt ℓ (ℓ' t) t)
    (hℓ' : ∀ t, ℓ' t < (deriv f (κ t) - r) / θ - μ t) (hκa : ∀ t, a ≤ κ t)
    (hℓQ : ∀ t, ℓ t ≤ Q) {s t : ℝ} (hst : s ≤ t) (h1 : k s < κ s) (h2 : ℓ s < q s) :
    k t < κ t ∧ ℓ t < q t := by
  have hcl : ∀ u, 0 ≤ κ u - k u → gspClamp a b (k u) ≤ κ u := fun u hu =>
    max_le (hκa u) ((min_le_right _ _).trans (by linarith))
  have hcl0 : ∀ u, 0 < gspClamp a b (k u) := fun u => ha.trans_le (gspClamp_ge _ _ _)
  have H1 : ∀ u, s ≤ u → 0 ≤ κ u - k u →
      0 ≤ (deriv f (gspClamp a b (k u)) - r) / θ - μ u - ℓ' u := fun u _ hu => by
    have a1 := gsp_deriv_anti_le P (hcl0 u) (hcl u hu)
    have a2 : (deriv f (κ u) - r) / θ ≤ (deriv f (gspClamp a b (k u)) - r) / θ :=
      div_le_div_of_nonneg_right (by linarith) hθ.le
    linarith [hℓ' u]
  have H2 : ∀ u, s ≤ u → 0 ≤ κ u - k u → 0 ≤ q u - ℓ u → -(m + B) * (κ u - k u) ≤
      f (κ u) - Real.exp (ℓ u) - (m + μ u) * κ u -
        (f (gspClamp a b (k u)) - Real.exp (min (q u) Q) - (m + μ u) * k u) :=
    fun u _ hu hzu => by
    have a1 := gsp_f_mono P (hcl0 u) (hcl u hu)
    have a2 : Real.exp (ℓ u) ≤ Real.exp (min (q u) Q) :=
      Real.exp_le_exp.2 (le_min (by linarith) (hℓQ u))
    have a3 : (m + μ u) * (κ u - k u) ≤ (m + B) * (κ u - k u) :=
      mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 (hB u)).2]) hu
    linarith
  have h3 := gsp_persist (w := fun u => κ u - k u) (z := fun u => q u - ℓ u)
    (fun u _ => (hκ u).sub (hk u)) (fun u _ => (hq u).sub (hℓ u)) H1 H2 (by linarith)
    (by linarith) hst
  exact ⟨by linarith [h3.1], by linarith [h3.2]⟩

/-- A path that is below the low barrier at some date, having started above it, has consumption
above `e^ℓ` there. -/
theorem gsp_low_cross {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m)
    {θ r a b Q : ℝ} (hθ : 0 < θ) (ha : 0 < a) {μ k q κ ℓ ℓ' : ℝ → ℝ}
    (hk : ∀ t, HasDerivAt k
      (f (gspClamp a b (k t)) - Real.exp (min (q t) Q) - (m + μ t) * k t) t)
    (hq : ∀ t, HasDerivAt q ((deriv f (gspClamp a b (k t)) - r) / θ - μ t) t)
    (hκ : ∀ t, HasDerivAt κ (f (κ t) - Real.exp (ℓ t) - (m + μ t) * κ t) t)
    (hℓ : ∀ t, HasDerivAt ℓ (ℓ' t) t)
    (hℓ' : ∀ t, ℓ' t < (deriv f (κ t) - r) / θ - μ t) (hκa : ∀ t, a ≤ κ t)
    (hκb : ∀ t, κ t ≤ b) {s t : ℝ} (hst : s ≤ t) (h1 : κ s ≤ k s) (h2 : k t < κ t) :
    ℓ t < q t := by
  have hcl0 : ∀ u, 0 < gspClamp a b (k u) := fun u => ha.trans_le (gspClamp_ge _ _ _)
  have hw : ∀ u, HasDerivAt (fun u => κ u - k u) _ u := fun u => (hκ u).sub (hk u)
  obtain ⟨u, hsu, hut, hu0, hup⟩ := gsp_last_zero (w := fun u => κ u - k u) hst
    (continuous_iff_continuousAt.2 fun u => (hw u).continuousAt) (by linarith) (by linarith)
  have hku : k u = κ u := by linarith
  have h3 := gsp_deriv_nonneg_right hut (hw u) hu0 hup
  rw [hku, gspClamp_of_mem (hκa u) (hκb u)] at h3
  have h4 : ℓ u ≤ q u := (Real.exp_le_exp.1 (by linarith : Real.exp (ℓ u) ≤ _)).trans
    (min_le_left _ _)
  obtain ⟨v, hv, hve⟩ := exists_hasDerivAt_eq_slope (fun u => q u - ℓ u) _ hut
    (fun v _ => ((hq v).sub (hℓ v)).continuousAt.continuousWithinAt)
    fun v _ => (hq v).sub (hℓ v)
  have a0 : gspClamp a b (k v) ≤ κ v :=
    max_le (hκa v) ((min_le_right _ _).trans (by linarith [hup v hv.1 hv.2.le]))
  have a1 := gsp_deriv_anti_le P (hcl0 v) a0
  have a2 : (deriv f (κ v) - r) / θ ≤ (deriv f (gspClamp a b (k v)) - r) / θ :=
    div_le_div_of_nonneg_right (by linarith) hθ.le
  have h5 : 0 < (q t - ℓ t - (q u - ℓ u)) / (t - u) := by rw [← hve]; linarith [hℓ' v]
  have := (div_pos_iff_of_pos_right (sub_pos.2 hut)).1 h5
  linarith

/-- Above the upper barrier with consumption below `e^ℓ` a path stays there (from `T` on). -/
theorem gsp_up_persist {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m)
    {θ r a b Q B T : ℝ} (hθ : 0 < θ) {μ k q κ ℓ ℓ' : ℝ → ℝ} (hB : ∀ t, |μ t| ≤ B)
    (hk : ∀ t, HasDerivAt k
      (f (gspClamp a b (k t)) - Real.exp (min (q t) Q) - (m + μ t) * k t) t)
    (hq : ∀ t, HasDerivAt q ((deriv f (gspClamp a b (k t)) - r) / θ - μ t) t)
    (hκ : ∀ t, T ≤ t → HasDerivAt κ (f (κ t) - Real.exp (ℓ t) - (m + μ t) * κ t) t)
    (hℓ : ∀ t, T ≤ t → HasDerivAt ℓ (ℓ' t) t)
    (hℓ' : ∀ t, T ≤ t → (deriv f (κ t) - r) / θ - μ t < ℓ' t) (hκ0 : ∀ t, 0 < κ t)
    (hκb : ∀ t, T ≤ t → κ t ≤ b) {s t : ℝ} (hTs : T ≤ s) (hst : s ≤ t) (h1 : κ s < k s)
    (h2 : q s < ℓ s) : κ t < k t ∧ q t < ℓ t := by
  have hcl : ∀ u, s ≤ u → 0 ≤ k u - κ u → κ u ≤ gspClamp a b (k u) := fun u hsu hu =>
    (le_min (hκb u (hTs.trans hsu)) (by linarith)).trans (le_max_right _ _)
  have H1 : ∀ u, s ≤ u → 0 ≤ k u - κ u →
      0 ≤ ℓ' u - ((deriv f (gspClamp a b (k u)) - r) / θ - μ u) := fun u hsu hu => by
    have a1 := gsp_deriv_anti_le P (hκ0 u) (hcl u hsu hu)
    have a2 : (deriv f (gspClamp a b (k u)) - r) / θ ≤ (deriv f (κ u) - r) / θ :=
      div_le_div_of_nonneg_right (by linarith) hθ.le
    linarith [hℓ' u (hTs.trans hsu)]
  have H2 : ∀ u, s ≤ u → 0 ≤ k u - κ u → 0 ≤ ℓ u - q u → -(m + B) * (k u - κ u) ≤
      f (gspClamp a b (k u)) - Real.exp (min (q u) Q) - (m + μ u) * k u -
        (f (κ u) - Real.exp (ℓ u) - (m + μ u) * κ u) := fun u hsu hu hzu => by
    have a1 := gsp_f_mono P (hκ0 u) (hcl u hsu hu)
    have a2 : Real.exp (min (q u) Q) ≤ Real.exp (ℓ u) :=
      Real.exp_le_exp.2 ((min_le_left _ _).trans (by linarith))
    have a3 : (m + μ u) * (k u - κ u) ≤ (m + B) * (k u - κ u) :=
      mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 (hB u)).2]) hu
    linarith
  have h3 := gsp_persist (w := fun u => k u - κ u) (z := fun u => ℓ u - q u)
    (fun u hu => (hk u).sub (hκ u (hTs.trans hu)))
    (fun u hu => (hℓ u (hTs.trans hu)).sub (hq u)) H1 H2 (by linarith)
    (by linarith) hst
  exact ⟨by linarith [h3.1], by linarith [h3.2]⟩

/-! ### Too low and too high consumption -/

/-- From `T` on, a path with consumption below some threshold is later found above the upper
barrier with consumption below `e^ℓ`. The threshold does not depend on the path. -/
theorem gsp_over {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m)
    {a b Q R T K₂ m₂ Λ : ℝ} (ha : 0 < a) (haK : a ≤ K₂) (hKb : K₂ ≤ b) (hm₂ : m₂ * K₂ < f K₂)
    {μ κ ℓ : ℝ → ℝ} (hμ : ∀ t, T ≤ t → 0 < m + μ t ∧ m + μ t < m₂)
    (hκ : ∀ t, T ≤ t → κ t < K₂) (hℓ : ∀ t, T ≤ t → Λ ≤ ℓ t) (hR : 0 ≤ R) :
    ∃ q₀ : ℝ, ∀ k q q' : ℝ → ℝ, (∀ t, HasDerivAt k
        (f (gspClamp a b (k t)) - Real.exp (min (q t) Q) - (m + μ t) * k t) t) →
      (∀ t, HasDerivAt q (q' t) t) → (∀ t, |q' t| ≤ R) → ∀ t, T ≤ t → 0 ≤ k t → q t ≤ q₀ →
      ∃ s, T ≤ s ∧ κ s < k s ∧ q s < ℓ s := by
  have hK₂ : 0 < K₂ := ha.trans_le haK
  set a₀ := a / K₂ * (f K₂ - m₂ * K₂) / 2
  have ha₀ : 0 < a₀ := by
    have : 0 < f K₂ - m₂ * K₂ := by linarith
    positivity
  set L := K₂ / a₀
  have hL : 0 < L := by positivity
  have haL : a₀ * L = K₂ := mul_div_cancel₀ _ ha₀.ne'
  refine ⟨min (Real.log a₀) (Λ - 1) - R * L, fun k q q' hk hq hq' t ht hk0 hqt => ?_⟩
  by_contra hcon
  have hqs : ∀ s, t ≤ s → s ≤ t + L → q s ≤ min (Real.log a₀) (Λ - 1) := fun s h1 h2 => by
    have := gsp_growth_le hq h1 fun u _ _ => (abs_le.1 (hq' u)).2
    have : R * (s - t) ≤ R * L := mul_le_mul_of_nonneg_left (by linarith) hR
    linarith
  have hks : ∀ s, t ≤ s → s ≤ t + L → k s < K₂ := fun s h1 h2 => by
    have hTs := ht.trans h1
    have a1 : q s < ℓ s := by linarith [(hqs s h1 h2).trans (min_le_right _ _), hℓ s hTs]
    by_contra hn
    exact hcon ⟨s, hTs, by linarith [hκ s hTs, not_lt.1 hn], a1⟩
  have hgrow := gsp_growth (C := a₀) hk (by linarith : t ≤ t + L) fun s h1 h2 => by
    have hTs := ht.trans h1
    obtain ⟨hm1, hm2⟩ := hμ s hTs
    have hkK := hks s h1 h2
    set y := gspClamp a b (k s)
    have hy1 : a ≤ y := gspClamp_ge _ _ _
    have hyk : k s ≤ y := (le_min (by linarith) le_rfl).trans (le_max_right _ _)
    have hyK : y ≤ K₂ := max_le haK ((min_le_right _ _).trans hkK.le)
    have hy0 : 0 < y := ha.trans_le hy1
    have b1 := gsp_chord P hy0 hyK
    have b2 : (m + μ s) * k s ≤ m₂ * y := by
      have c1 : (m + μ s) * k s ≤ (m + μ s) * y := mul_le_mul_of_nonneg_left hyk hm1.le
      have c2 : (m + μ s) * y ≤ m₂ * y := mul_le_mul_of_nonneg_right hm2.le hy0.le
      linarith
    have b3 : Real.exp (min (q s) Q) ≤ a₀ := by
      rw [← Real.exp_log ha₀]
      exact Real.exp_le_exp.2 ((min_le_left _ _).trans ((hqs s h1 h2).trans (min_le_left _ _)))
    have b4 : 2 * a₀ ≤ y / K₂ * (f K₂ - m₂ * K₂) := by
      have : a / K₂ ≤ y / K₂ := div_le_div_of_nonneg_right hy1 hK₂.le
      have := mul_le_mul_of_nonneg_right this (by linarith : 0 ≤ f K₂ - m₂ * K₂)
      simp only [a₀]
      linarith
    have b5 : y / K₂ * (m₂ * K₂) = m₂ * y := by field_simp
    linarith
  have := hks (t + L) (by linarith) le_rfl
  have e : a₀ * (t + L - t) = K₂ := by rw [← haL]; ring
  linarith

/-- A path whose log consumption reaches `Q₀` is within one unit of time found below the
low barrier with consumption above `e^ℓ`. -/
theorem gsp_under {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m)
    {a b Q Q₀ R B : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hQ : f b + B * b + b + 1 ≤ Real.exp (Q₀ - R)) (hQ₀ : Q₀ ≤ Q) (hR : 0 ≤ R)
    {μ κ ℓ k q q' : ℝ → ℝ} (hB : ∀ t, |μ t| ≤ B) (hκ : ∀ t, 0 < κ t)
    (hℓ : ∀ t, ℓ t < Q₀ - R) (hk : ∀ t, HasDerivAt k
        (f (gspClamp a b (k t)) - Real.exp (min (q t) Q) - (m + μ t) * k t) t)
    (hq : ∀ t, HasDerivAt q (q' t) t) (hq' : ∀ t, |q' t| ≤ R) {t : ℝ}
    (hkb : ∀ s, t ≤ s → k s ≤ b) (hqt : Q₀ ≤ q t) :
    ∃ s, t ≤ s ∧ k s < κ s ∧ ℓ s < q s := by
  by_contra hcon
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hm := P.m_pos
  have hqs : ∀ s, t ≤ s → s ≤ t + 1 → Q₀ - R ≤ q s := fun s h1 h2 => by
    have := gsp_growth hq h1 fun u _ _ => (abs_le.1 (hq' u)).1
    have : R * (s - t) ≤ R * 1 := mul_le_mul_of_nonneg_left (by linarith) hR
    linarith
  have hks : ∀ s, t ≤ s → s ≤ t + 1 → 0 < k s := fun s h1 h2 => by
    by_contra hn
    exact hcon ⟨s, h1, (not_lt.1 hn).trans_lt (hκ s), (hℓ s).trans_le (hqs s h1 h2)⟩
  have := gsp_growth_le (C := -b - 1) hk (by linarith : t ≤ t + 1) fun s h1 h2 => by
    have a1 : f (gspClamp a b (k s)) ≤ f b :=
      gsp_f_mono P (ha.trans_le (gspClamp_ge _ _ _)) (gspClamp_le hab _)
    have a2 : Real.exp (Q₀ - R) ≤ Real.exp (min (q s) Q) :=
      Real.exp_le_exp.2 (le_min (hqs s h1 h2) (by linarith))
    have a3 : -((m + μ s) * k s) ≤ B * b := by
      have c1 : -(m + μ s) * k s ≤ B * k s :=
        mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 (hB s)).1]) (hks s h1 h2).le
      have c2 := mul_le_mul_of_nonneg_left (hkb s h1) hB0
      linarith
    linarith
  have h1 := hks (t + 1) (by linarith) le_rfl
  have h2 := hkb t le_rfl
  linarith

end DiffusionSaddleBarriers

end Acemoglu.TechnologyDiffusion

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Global saddle path of the diffusion Ramsey system: shooting and convergence

Acemoglu, *Introduction to Modern Economic Growth*, Proposition 18.3, MS pp. 709–710.

* `gsp_bounded_path`: **shooting in `ln c(0)`**. For every `k(0) > 0` there is a path of the
  truncated system that stays, for all `t ≥ 0`, in a compact box strictly inside the region where
  the truncation is inactive. The initial values that lead below the low barrier (with high
  consumption) and those that lead above the upper barrier (with low consumption) form two
  disjoint nonempty open sets, so by connectedness of `ℝ` some value is in neither.
* `gsp_converges`: every such path converges to `(k*, ln c*)`: the set of its cluster points is
  invariant under the limiting autonomous system, and at a cluster point with the largest
  (smallest) `k` the second-order condition for `k(·)` gives `f'(k) ≥ r` (`f'(k) ≤ r`).
  No linearisation is used, so `f''(k*) = 0` is allowed.
-/

namespace Acemoglu.TechnologyDiffusion

open Set Filter Topology
open RamseyCassKoopmans
open scoped NNReal

section DiffusionSaddleBounded

/-- The barrier curves in the form used by the persistence lemmas: `κ = x₀e^h`,
`ℓ = ln(f(κ) − (m + ν)κ)`. -/
theorem gsp_log_curve {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m)
    {μ h ν ν' : ℝ → ℝ} (hh : ∀ t, HasDerivAt h (ν t - μ t) t) (hν : ∀ t, HasDerivAt ν (ν' t) t)
    {x₀ : ℝ} (hx₀ : 0 < x₀) {t : ℝ}
    (hγ : 0 < f (x₀ * Real.exp (h t)) - (m + ν t) * (x₀ * Real.exp (h t))) :
    HasDerivAt (fun s => x₀ * Real.exp (h s))
      (f (x₀ * Real.exp (h t)) -
        Real.exp (Real.log (f (x₀ * Real.exp (h t)) - (m + ν t) * (x₀ * Real.exp (h t)))) -
        (m + μ t) * (x₀ * Real.exp (h t))) t ∧
    HasDerivAt
      (fun s => Real.log (f (x₀ * Real.exp (h s)) - (m + ν s) * (x₀ * Real.exp (h s))))
      ((deriv f (x₀ * Real.exp (h t)) * ((ν t - μ t) * (x₀ * Real.exp (h t))) -
        (ν' t * (x₀ * Real.exp (h t)) +
          (m + ν t) * ((ν t - μ t) * (x₀ * Real.exp (h t))))) /
        (f (x₀ * Real.exp (h t)) - (m + ν t) * (x₀ * Real.exp (h t)))) t := by
  obtain ⟨h1, h2⟩ := gsp_curve_deriv P hh hν hx₀ t
  refine ⟨h1.congr_deriv ?_, h2.log hγ.ne'⟩
  rw [Real.exp_log hγ]
  ring

/-- A uniform bound for capital: every path of the truncated system from `k₀` stays below `C`,
whatever consumption does, provided the truncation level `b` is at least `C`. -/
theorem gsp_capital_bound {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m) {B : ℝ}
    {μ : ℝ → ℝ} (hB : ∀ t, |μ t| ≤ B) (hlim : Tendsto μ atTop (𝓝 0)) (k₀ : ℝ) :
    ∃ C, 0 < C ∧ k₀ < C ∧ ∀ a b Q : ℝ, 0 < a → a ≤ k₀ → C ≤ b → ∀ k q : ℝ → ℝ, k 0 = k₀ →
      (∀ t, HasDerivAt k
        (f (gspClamp a b (k t)) - Real.exp (min (q t) Q) - (m + μ t) * k t) t) →
      ∀ t, 0 ≤ t → k t < C := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hm := P.m_pos
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually (Metric.ball_mem_nhds 0 (half_pos hm)))
  have P' : CassPrimitives f U d (m / 2) := { P with m_pos := half_pos hm }
  obtain ⟨B₀, hB₀, hcap⟩ := P'.exists_capacity (max k₀ 0 + 1)
  have hB₀k : k₀ < B₀ := by linarith [le_max_left k₀ 0]
  have hB₀0 : 0 < B₀ := by linarith [le_max_right k₀ 0]
  set H : ℝ → ℝ := fun t => B * Real.exp T * (1 - Real.exp (-t))
  have hH : ∀ t, HasDerivAt H (B * Real.exp T * Real.exp (-t)) t := fun t => by
    have := ((hasDerivAt_neg t).exp.const_sub 1).const_mul (B * Real.exp T)
    exact this.congr_deriv (by ring)
  have hBT : 0 ≤ B * Real.exp T := by positivity
  have hH0 : ∀ t, 0 ≤ t → 0 ≤ H t := fun t ht =>
    mul_nonneg hBT (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith)))
  have hH1 : ∀ t, H t ≤ B * Real.exp T := fun t => by
    have := mul_nonneg hBT (Real.exp_pos (-t)).le
    simp only [H]; linarith
  have hE1 : 1 ≤ Real.exp (B * Real.exp T) := Real.one_le_exp hBT
  refine ⟨B₀ * Real.exp (B * Real.exp T), by positivity, by nlinarith,
    fun a b Q ha hak hCb k q hk0 hk t ht => ?_⟩
  have hκ : ∀ u, HasDerivAt (fun u => B₀ * Real.exp (H u))
      (B * Real.exp T * Real.exp (-u) * (B₀ * Real.exp (H u))) u := fun u =>
    ((hH u).exp.const_mul B₀).congr_deriv (by ring)
  have hκC : ∀ u, B₀ * Real.exp (H u) ≤ B₀ * Real.exp (B * Real.exp T) := fun u =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hH1 u)) hB₀0.le
  have := gsp_barrier (w := fun u => B₀ * Real.exp (H u) - k u) (s := 0) (t := t)
    (fun u => (hκ u).sub (hk u)) (by simp [H, hk0, hB₀k]) (fun u hu _ hw => ?_) ht
  · linarith [hκC t]
  · have hku : k u = B₀ * Real.exp (H u) := by linarith
    set κ := B₀ * Real.exp (H u)
    have hκB : B₀ ≤ κ := le_mul_of_one_le_right hB₀0.le (Real.one_le_exp (hH0 u hu))
    have hκ0 : 0 < κ := hB₀0.trans_le hκB
    rw [hku, gspClamp_of_mem (by linarith) ((hκC u).trans hCb)]
    have h1 := hcap κ hκB
    have h2 : -(m / 2) - μ u ≤ B * Real.exp T * Real.exp (-u) := by
      rcases le_total T u with h | h
      · have := hT u h
        rw [Real.dist_eq, sub_zero, abs_lt] at this
        have := mul_nonneg hBT (Real.exp_pos (-u)).le
        linarith
      · have h3 : 1 ≤ Real.exp T * Real.exp (-u) := by
          rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
        have := (abs_le.1 (hB u)).1
        nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 hκ0.le
    have := Real.exp_pos (min (q u) Q)
    linarith

/-- **Shooting.** From every `k₀ > 0` there is a path of the truncated system that stays, for all
`t ≥ 0`, in a compact box on which the truncation is inactive (`a < k₁ ≤ k ≤ k₂ < b`,
`q₁ ≤ ln c ≤ q₂ < Q`). -/
theorem gsp_bounded_path {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m) {θ B : ℝ}
    (hθ : 0 < θ) {μ : ℝ → ℝ} (hμ : Continuous μ) (hB : ∀ t, |μ t| ≤ B)
    (hlim : Tendsto μ atTop (𝓝 0)) {k₀ : ℝ} (hk₀ : 0 < k₀) :
    ∃ a b Q k₁ k₂ q₁ q₂ : ℝ, 0 < a ∧ a < k₁ ∧ k₂ < b ∧ q₂ < Q ∧ ∃ X : ℝ → ℝ × ℝ,
      (X 0).1 = k₀ ∧ (∀ t, HasDerivAt X (gspField f θ m (d + m) a b Q μ (X t) t) t) ∧
      ∀ t, 0 ≤ t → X t ∈ Icc k₁ k₂ ×ˢ Icc q₁ q₂ := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hm := P.m_pos
  have hr : 0 < d + m := add_pos P.d_pos P.m_pos
  obtain ⟨h, ν, ν', hh, hν, hhB, hνB, hν'B, hh0, hν0, hν'0⟩ := gsp_average hμ hB hlim
  obtain ⟨K₁, K₂, Γ, m₂, T, hK₁, hΓ, hm₂, hK₂, hT0, hup⟩ :=
    gsp_up_curve P hθ hlim hh0 hν0 hν'0
  obtain ⟨κ₀, hκ₀, hlow⟩ := gsp_low_curve P (d + m) hθ hB0
  obtain ⟨C, hC0, hkC, hcapb⟩ := gsp_capital_bound P hB hlim k₀
  -- the low barrier
  set ε := min (min κ₀ k₀) (K₁ / 2) * Real.exp (-B)
  have hmin0 : 0 < min (min κ₀ k₀) (K₁ / 2) := by positivity
  have hε : 0 < ε := mul_pos hmin0 (Real.exp_pos _)
  have hεB : ε * Real.exp B = min (min κ₀ k₀) (K₁ / 2) := by
    simp only [ε]; rw [mul_assoc, ← Real.exp_add]; simp
  have hεK : ε < K₁ := by
    have h1 : ε ≤ min (min κ₀ k₀) (K₁ / 2) :=
      mul_le_of_le_one_right hmin0.le (Real.exp_le_one_iff.2 (by linarith))
    linarith [h1.trans (min_le_right _ _)]
  set κl : ℝ → ℝ := fun t => ε * Real.exp (h t)
  have hκl0 : ∀ t, 0 < κl t := fun t => mul_pos hε (Real.exp_pos _)
  have hκl1 : ∀ t, ε * Real.exp (-B) ≤ κl t := fun t =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (abs_le.1 (hhB t)).1) hε.le
  have hκl2 : ∀ t, κl t ≤ min (min κ₀ k₀) (K₁ / 2) := fun t => by
    rw [← hεB]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (abs_le.1 (hhB t)).2) hε.le
  have hκl3 : ∀ t, κl t ≤ k₀ := fun t =>
    (hκl2 t).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hlow' := fun t => hlow (κl t) (hκl0 t)
    ((hκl2 t).trans ((min_le_left _ _).trans (min_le_left _ _))) (μ t) (ν t) (ν' t) (hB t)
    (hνB t) (hν'B t)
  set ℓl : ℝ → ℝ := fun t => Real.log (f (κl t) - (m + ν t) * κl t)
  have hlc := fun t => gsp_log_curve P hh hν hε (hlow' t).1
  -- the truncation levels
  set k₁ := ε * Real.exp (-B)
  have hk₁ : 0 < k₁ := mul_pos hε (Real.exp_pos _)
  have hk₁k : k₁ ≤ k₀ := (hκl1 0).trans (hκl3 0)
  set a := min k₁ K₂ / 2
  have ha : 0 < a := by positivity
  have hak₁ : a < k₁ := by
    have := min_le_left k₁ K₂
    simp only [a]; linarith
  have haK₂ : a ≤ K₂ := by
    have := min_le_right k₁ K₂
    simp only [a]; linarith
  set b := max C K₂ + 1
  have hCb : C < b := by have := le_max_left C K₂; simp only [b]; linarith
  have hK₂b : K₂ < b := by have := le_max_right C K₂; simp only [b]; linarith
  have hab : a ≤ b := haK₂.trans hK₂b.le
  have hb0 : 0 < b := hK₂.trans hK₂b
  set R := (deriv f a + (d + m)) / θ + B
  have hfa := P.f_prime_pos a ha
  have hR0 : 0 ≤ R := by positivity
  have hfb := gsp_f_pos P hb0
  set Q₀ := R + Real.log (f b + B * b + b + 1)
  have hM : 0 < f b + B * b + b + 1 := by positivity
  have hQ₀ : Real.exp (Q₀ - R) = f b + B * b + b + 1 := by
    simp only [Q₀]; rw [add_sub_cancel_left, Real.exp_log hM]
  set Q := Q₀ + 1
  have hℓlQ : ∀ t, ℓl t < Q₀ - R := fun t => by
    rw [← Real.exp_lt_exp, hQ₀]
    simp only [ℓl]
    rw [Real.exp_log (hlow' t).1]
    have h1 := gsp_f_mono P (hκl0 t) ((hκl3 t).trans (hkC.trans hCb).le)
    have h2 : -(m + ν t) * κl t ≤ B * κl t :=
      mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 (hνB t)).1]) (hκl0 t).le
    have h3 := mul_le_mul_of_nonneg_left ((hκl3 t).trans (hkC.trans hCb).le) hB0
    linarith
  -- the family of solutions
  obtain ⟨K, hK⟩ := gspField_lipschitz P (r := d + m) (Q := Q) hθ ha hab hB
  have hsol := fun p : ℝ => gsp_exists_global (gspField f θ m (d + m) a b Q μ)
    (gspField_continuous f θ m (d + m) a b Q hμ) hK (k₀, p)
  choose S hS0 hS using hsol
  have hk : ∀ p t, HasDerivAt (fun t => (S p t).1) (f (gspClamp a b (S p t).1) -
      Real.exp (min (S p t).2 Q) - (m + μ t) * (S p t).1) t := fun p t => (hS p t).fst
  have hq : ∀ p t, HasDerivAt (fun t => (S p t).2)
      ((deriv f (gspClamp a b (S p t).1) - (d + m)) / θ - μ t) t := fun p t => (hS p t).snd
  have hqR : ∀ p t, |(deriv f (gspClamp a b (S p t).1) - (d + m)) / θ - μ t| ≤ R := fun p t => by
    have h0 : 0 < gspClamp a b (S p t).1 := ha.trans_le (gspClamp_ge _ _ _)
    have h1 := P.f_prime_pos _ h0
    have h2 := gsp_deriv_anti_le P ha (gspClamp_ge a b (S p t).1)
    have h3 : (deriv f (gspClamp a b (S p t).1) - (d + m)) / θ ≤ (deriv f a + (d + m)) / θ :=
      div_le_div_of_nonneg_right (by linarith) hθ.le
    have h4 : -((deriv f a + (d + m)) / θ) ≤
        (deriv f (gspClamp a b (S p t).1) - (d + m)) / θ := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) hθ.le
    obtain ⟨h5, h6⟩ := abs_le.1 (hB t)
    rw [abs_le]
    constructor <;> simp only [R] <;> linarith
  have hkCp : ∀ p t, 0 ≤ t → (S p t).1 < C := fun p =>
    hcapb a b Q ha (hak₁.le.trans hk₁k) hCb.le _ _ (by simp [hS0]) (hk p)
  -- the upper barrier
  set κu : ℝ → ℝ := fun t => K₁ * Real.exp (h t)
  set ℓu : ℝ → ℝ := fun t => Real.log (f (κu t) - (m + ν t) * κu t)
  have hκu0 : ∀ t, 0 < κu t := fun t => mul_pos hK₁ (Real.exp_pos _)
  have huc := fun t (ht : T ≤ t) => gsp_log_curve P hh hν hK₁ (hΓ.trans (hup t ht).2.2.2.1)
  have hlu : ∀ t, κl t < κu t := fun t => mul_lt_mul_of_pos_right hεK (Real.exp_pos _)
  -- persistence, for every initial value
  have hUp : ∀ p s t, s ≤ t → (S p s).1 < κl s → ℓl s < (S p s).2 →
      (S p t).1 < κl t ∧ ℓl t < (S p t).2 := fun p s t hst h1 h2 =>
    gsp_low_persist P hθ ha hB (hk p) (hq p) (fun t => (hlc t).1) (fun t => (hlc t).2)
      (fun t => by
        rw [div_lt_iff₀ (hlow' t).1]
        exact (hlow' t).2.trans_eq (mul_comm _ _))
      (fun t => hak₁.le.trans (hκl1 t))
      (fun t => (hℓlQ t).le.trans (by simp only [Q]; linarith)) hst h1 h2
  have hVp : ∀ p s t, T ≤ s → s ≤ t → κu s < (S p s).1 → (S p s).2 < ℓu s →
      κu t < (S p t).1 ∧ (S p t).2 < ℓu t := fun p s t hs hst h1 h2 =>
    gsp_up_persist P hθ hB (hk p) (hq p) (fun t ht => (huc t ht).1) (fun t ht => (huc t ht).2)
      (fun t ht => by
        rw [lt_div_iff₀ (hΓ.trans (hup t ht).2.2.2.1)]
        exact (mul_comm _ _).trans_lt (hup t ht).2.2.2.2)
      hκu0 (fun t ht => (hup t ht).2.2.1.le.trans hK₂b.le) hs hst h1 h2
  -- the two bad sets
  set Ulow : Set ℝ := {p | ∃ t, 0 ≤ t ∧ (S p t).1 < κl t ∧ ℓl t < (S p t).2}
  set Vup : Set ℝ := {p | ∃ t, T ≤ t ∧ κu t < (S p t).1 ∧ (S p t).2 < ℓu t}
  have hcS : ∀ t, 0 ≤ t → Continuous fun p => S p t := fun t ht =>
    gsp_dep_continuous hK (x₀ := fun p => (k₀, p)) (by fun_prop) hS0 hS ht
  have hUo : IsOpen Ulow := by
    have : Ulow = ⋃ t, ⋃ (_ : 0 ≤ t), {p | (S p t).1 < κl t ∧ ℓl t < (S p t).2} := by
      ext p; simp only [Ulow, mem_iUnion, mem_ofPred_eq, exists_prop]
    rw [this]
    refine isOpen_iUnion fun t => isOpen_iUnion fun ht => ?_
    exact (isOpen_lt (hcS t ht).fst continuous_const).inter
      (isOpen_lt continuous_const (hcS t ht).snd)
  have hVo : IsOpen Vup := by
    have : Vup = ⋃ t, ⋃ (_ : T ≤ t), {p | κu t < (S p t).1 ∧ (S p t).2 < ℓu t} := by
      ext p; simp only [Vup, mem_iUnion, mem_ofPred_eq, exists_prop]
    rw [this]
    refine isOpen_iUnion fun t => isOpen_iUnion fun ht => ?_
    exact (isOpen_lt continuous_const (hcS t (hT0.trans ht)).fst).inter
      (isOpen_lt (hcS t (hT0.trans ht)).snd continuous_const)
  have hdisj : ∀ p, p ∈ Ulow → p ∈ Vup → False := by
    rintro p ⟨t, ht, h1, h2⟩ ⟨s, hs, h3, h4⟩
    rcases le_total t s with hts | hts
    · linarith [(hUp p t s hts h1 h2).1, hlu s]
    · linarith [(hVp p s t hs hts h3 h4).1, hlu t]
  -- high and low consumption
  have hhigh : ∀ p t, 0 ≤ t → Q₀ ≤ (S p t).2 → p ∈ Ulow := fun p t ht hqt => by
    obtain ⟨s, hs, h1, h2⟩ := gsp_under P (Q := Q) ha hab hQ₀.ge (by simp only [Q]; linarith) hR0
      hB hκl0 hℓlQ (hk p) (hq p) (hqR p) (fun s hs => ((hkCp p s (ht.trans hs)).trans hCb).le) hqt
    exact ⟨s, ht.trans hs, h1, h2⟩
  obtain ⟨q₀, hq₀⟩ := gsp_over P (a := a) (b := b) (Q := Q) (κ := κu) (ℓ := ℓu)
    (Λ := Real.log Γ) ha haK₂ hK₂b.le hm₂ (fun t ht => ⟨(hup t ht).1, (hup t ht).2.1⟩)
    (fun t ht => (hup t ht).2.2.1) (fun t ht => Real.log_le_log hΓ (hup t ht).2.2.2.1.le) hR0
  have hUn : Q₀ ∈ Ulow := hhigh Q₀ 0 le_rfl (by simp [hS0])
  have hfa0 := gsp_f_pos P ha
  have hVn : min q₀ (Real.log (f a) - 1) - R * T ∈ Vup := by
    set p := min q₀ (Real.log (f a) - 1) - R * T
    have hqp : ∀ t, 0 ≤ t → t ≤ T → (S p t).2 ≤ min q₀ (Real.log (f a) - 1) := fun t h0 h1 => by
      have h2 := gsp_growth_le (hq p) h0 fun u _ _ => (abs_le.1 (hqR p u)).2
      have h3 : R * (t - 0) ≤ R * T := mul_le_mul_of_nonneg_left (by linarith) hR0
      have h4 : (S p 0).2 = p := by simp [hS0]
      rw [h4] at h2
      simp only [p] at h2 ⊢
      linarith
    refine hq₀ _ _ _ (hk p) (hq p) (hqR p) T le_rfl ?_ ((hqp T hT0 le_rfl).trans (min_le_left _ _))
    refine (gsp_barrier (hk p) (by simp [hS0, hk₀]) (fun u hu huT hu0 => ?_) hT0).le
    have h1 : gspClamp a b 0 = a := max_eq_left ((min_le_right _ _).trans ha.le)
    rw [hu0, h1, mul_zero, sub_zero, sub_pos]
    calc _ ≤ Real.exp (Real.log (f a) - 1) := Real.exp_le_exp.2
          ((min_le_left _ _).trans ((hqp u hu huT).trans (min_le_right _ _)))
      _ < Real.exp (Real.log (f a)) := Real.exp_lt_exp.2 (by linarith)
      _ = f a := Real.exp_log hfa0
  -- an initial value in neither set
  obtain ⟨p, hpU, hpV⟩ : ∃ p, p ∉ Ulow ∧ p ∉ Vup := by
    by_contra hcon
    push Not at hcon
    obtain ⟨p, -, h1, h2⟩ := isPreconnected_univ Ulow Vup hUo hVo
      (fun p _ => or_iff_not_imp_left.2 (hcon p)) ⟨_, trivial, hUn⟩ ⟨_, trivial, hVn⟩
    exact hdisj p h1 h2
  have hkl : ∀ t, 0 ≤ t → κl t ≤ (S p t).1 := fun t ht => by
    by_contra hn
    refine hpU ⟨t, ht, not_le.1 hn, ?_⟩
    exact gsp_low_cross P hθ ha (hk p) (hq p) (fun t => (hlc t).1) (fun t => (hlc t).2)
      (fun t => by
        rw [div_lt_iff₀ (hlow' t).1]
        exact (hlow' t).2.trans_eq (mul_comm _ _))
      (fun t => hak₁.le.trans (hκl1 t)) (fun t => (hκl3 t).trans (hkC.trans hCb).le) ht
      (by simpa [hS0] using hκl3 0) (not_le.1 hn)
  have hqlow : ∀ t, T ≤ t → q₀ < (S p t).2 := fun t ht => by
    by_contra hn
    exact hpV (hq₀ _ _ _ (hk p) (hq p) (hqR p) t ht
      ((hκl0 t).le.trans (hkl t (hT0.trans ht))) (not_lt.1 hn))
  refine ⟨a, b, Q, k₁, C, q₀ - R * T, Q₀, ha, hak₁, hCb, by simp only [Q]; linarith, S p,
    by simp [hS0], hS p, fun t ht => ⟨⟨(hκl1 t).trans (hkl t ht), (hkCp p t ht).le⟩, ?_, ?_⟩⟩
  · have hRT : 0 ≤ R * T := mul_nonneg hR0 hT0
    rcases le_total T t with h1 | h1
    · linarith [hqlow t h1]
    · have h2 := gsp_growth_le (hq p) h1 fun u _ _ => (abs_le.1 (hqR p u)).2
      have h3 : R * (T - t) ≤ R * T := mul_le_mul_of_nonneg_left (by linarith) hR0
      linarith [hqlow T le_rfl]
  · by_contra hn
    exact hpU (hhigh p t ht (not_le.1 hn).le)

/-- The second derivative of `k` along a solution of the limiting autonomous system, at a point
where the truncation is inactive. -/
theorem gsp_second_deriv {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m)
    {θ r a b Q : ℝ} {Y : ℝ → ℝ × ℝ} {t : ℝ}
    (hY : HasDerivAt Y (gspField f θ m r a b Q (fun _ => 0) (Y t) 0) t) (ha : 0 < a)
    (h1 : a < (Y t).1) (h2 : (Y t).1 < b) (h3 : (Y t).2 < Q)
    (h0 : (gspField f θ m r a b Q (fun _ => 0) (Y t) 0).1 = 0) :
    HasDerivAt (fun s => (gspField f θ m r a b Q (fun _ => 0) (Y s) 0).1)
      (-(Real.exp (Y t).2 * ((deriv f (Y t).1 - r) / θ))) t := by
  have hk : HasDerivAt (fun s => (Y s).1) (gspField f θ m r a b Q (fun _ => 0) (Y t) 0).1 t :=
    hY.fst
  have hq : HasDerivAt (fun s => (Y s).2) (gspField f θ m r a b Q (fun _ => 0) (Y t) 0).2 t :=
    hY.snd
  rw [h0] at hk
  have hcl : (fun s => gspClamp a b (Y s).1) =ᶠ[𝓝 t] fun s => (Y s).1 := by
    filter_upwards [hk.continuousAt.eventually (lt_mem_nhds h1),
      hk.continuousAt.eventually (gt_mem_nhds h2)] with s h4 h5
      using gspClamp_of_mem h4.le h5.le
  have hmn : (fun s => min (Y s).2 Q) =ᶠ[𝓝 t] fun s => (Y s).2 := by
    filter_upwards [hq.continuousAt.eventually (gt_mem_nhds h3)] with s h4 using min_eq_left h4.le
  have hf := (P.f_diff (Y t).1 (ha.trans h1)).hasDerivAt.comp t hk
  have hall := (hf.sub hq.exp).sub (hk.const_mul (m + 0))
  have hev : (fun s => (gspField f θ m r a b Q (fun _ => 0) (Y s) 0).1) =ᶠ[𝓝 t]
      fun s => f (Y s).1 - Real.exp (Y s).2 - (m + 0) * (Y s).1 := by
    filter_upwards [hcl, hmn] with s h4 h5
    simp only [gspField, h4, h5]
  refine (hall.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [gspField, gspClamp_of_mem h1.le h2.le]
  ring

/-- **Convergence.** A path of the truncated system that stays, for `t ≥ 0`, in a compact box on
which the truncation is inactive converges to the steady state `(k*, ln c*)`. -/
theorem gsp_converges {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m) {θ : ℝ}
    (hθ : 0 < θ) {μ : ℝ → ℝ} (hlim : Tendsto μ atTop (𝓝 0)) {a b Q k₁ k₂ q₁ q₂ : ℝ}
    (ha : 0 < a) (hak : a < k₁) (hkb : k₂ < b) (hqQ : q₂ < Q) {X : ℝ → ℝ × ℝ}
    (hX : ∀ t, HasDerivAt X (gspField f θ m (d + m) a b Q μ (X t) t) t)
    (hXS : ∀ t, 0 ≤ t → X t ∈ Icc k₁ k₂ ×ˢ Icc q₁ q₂) :
    Tendsto X atTop (𝓝 (cassSteady P, Real.log (cassSteadyConsumption P))) := by
  obtain ⟨hks, hks'⟩ := cassSteady_spec P
  have hcs := cassSteadyConsumption_pos P
  set S := Icc k₁ k₂ ×ˢ Icc q₁ q₂
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hab : a ≤ b := (hak.le.trans (hXS 0 le_rfl).1.1).trans
    ((hXS 0 le_rfl).1.2.trans hkb.le)
  obtain ⟨K, hK⟩ := gspField_lipschitz P (θ := θ) (r := d + m) (a := a) (b := b) (Q := Q) (B := 0)
    (μ := fun _ => 0) hθ ha hab (by simp)
  have hev : ∀ᶠ t in atTop, X t ∈ S := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hXS t ht
  -- cluster points and their invariance
  set Ω : Set (ℝ × ℝ) := {p | MapClusterPt p atTop X}
  have hΩc : IsClosed Ω := isClosed_setOfPred_clusterPt
  have hΩS : Ω ⊆ S := fun p hp => by
    by_contra hn
    obtain ⟨t, h1, h2⟩ := ((mapClusterPt_iff_frequently.1 hp _
      (hS.isClosed.isOpen_compl.mem_nhds hn)).and_eventually hev).exists
    exact h1 h2
  have hΩk : IsCompact Ω := hS.of_isClosed_subset hΩc hΩS
  have hΩn : Ω.Nonempty := by
    obtain ⟨p, -, hp⟩ := hS.exists_mapClusterPt (f := atTop) (u := X) (tendsto_principal.2 hev)
    exact ⟨p, hp⟩
  have hinv := fun (p : ℝ × ℝ) (hp : p ∈ Ω) => gsp_omega_invariant (g := gspField f θ m (d + m)
    a b Q μ) (G := fun x => gspField f θ m (d + m) a b Q (fun _ => 0) x 0) (hK 0) hS hX hXS
    (fun ε hε => by
      set N := max |k₁| |k₂| + 1
      have hN : 0 < N := by positivity
      obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually (Metric.ball_mem_nhds 0
        (show 0 < ε / N by positivity)))
      refine ⟨T, fun t ht x hx => ?_⟩
      have hμt := hT t ht
      rw [Real.dist_eq, sub_zero] at hμt
      have hN1 : 1 ≤ N := by
        have : 0 ≤ max |k₁| |k₂| := by positivity
        simp only [N]; linarith
      have hx1 : |x.1| ≤ N := by
        have := abs_le_max_abs_abs hx.1.1 hx.1.2
        simp only [N]; linarith
      have h1 : |μ t| * N ≤ ε := by rw [lt_div_iff₀ hN] at hμt; exact hμt.le
      refine max_le ?_ ?_
      · rw [Real.dist_eq]
        simp only [gspField]
        rw [show f (gspClamp a b x.1) - Real.exp (min x.2 Q) - (m + μ t) * x.1 -
          (f (gspClamp a b x.1) - Real.exp (min x.2 Q) - (m + 0) * x.1) = -(μ t * x.1) by ring,
          abs_neg, abs_mul]
        exact (mul_le_mul_of_nonneg_left hx1 (abs_nonneg _)).trans h1
      · rw [Real.dist_eq]
        simp only [gspField]
        rw [show (deriv f (gspClamp a b x.1) - (d + m)) / θ - μ t -
          ((deriv f (gspClamp a b x.1) - (d + m)) / θ - 0) = -(μ t) by ring, abs_neg]
        exact (le_mul_of_one_le_right (abs_nonneg _) hN1).trans h1) hp
  have hbox : ∀ p ∈ Ω, a < p.1 ∧ p.1 < b ∧ p.2 < Q := fun p hp =>
    ⟨hak.trans_le (hΩS hp).1.1, (hΩS hp).1.2.trans_lt hkb, (hΩS hp).2.2.trans_lt hqQ⟩
  have hnhds : Icc (0 : ℝ) 2 ∈ 𝓝 (1 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hanti := gsp_deriv_anti P
  -- the largest `k` among the cluster points is at most `k*`
  have hmax : ∀ p ∈ Ω, p.1 ≤ cassSteady P := by
    obtain ⟨p, hp, hpm⟩ := hΩk.exists_isMaxOn hΩn continuous_fst.continuousOn
    suffices h : p.1 ≤ cassSteady P from fun q hq => (hpm hq).trans h
    obtain ⟨Y, hY1, hY, hYΩ⟩ := hinv p hp
    obtain ⟨h1, h2, h3⟩ := hbox p hp
    have hloc : IsLocalMax (fun s => (Y s).1) 1 := by
      filter_upwards [hnhds] with s hs
      rw [hY1]; exact hpm (hYΩ s hs.1 hs.2)
    have hd := fun s => (hY s).fst
    have h0 : (gspField f θ m (d + m) a b Q (fun _ => 0) (Y 1) 0).1 = 0 :=
      hloc.hasDerivAt_eq_zero (hd 1)
    rw [← hY1] at h1 h2 h3 ⊢
    have h4 := (gsp_no_interior_max
      (y' := fun s => (gspField f θ m (d + m) a b Q (fun _ => 0) (Y s) 0).1) hd
      (gsp_second_deriv P (hY 1) ha h1 h2 h3 h0) hloc).2
    by_contra hn
    have h5 := hanti (mem_Ioi.2 hks) (mem_Ioi.2 (ha.trans h1)) (not_le.1 hn)
    rw [hks'] at h5
    have := mul_neg_of_pos_of_neg (Real.exp_pos (Y 1).2)
      (div_neg_of_neg_of_pos (sub_neg.2 h5) hθ)
    linarith
  have hmin : ∀ p ∈ Ω, cassSteady P ≤ p.1 := by
    obtain ⟨p, hp, hpm⟩ := hΩk.exists_isMinOn hΩn continuous_fst.continuousOn
    suffices h : cassSteady P ≤ p.1 from fun q hq => h.trans (hpm hq)
    obtain ⟨Y, hY1, hY, hYΩ⟩ := hinv p hp
    obtain ⟨h1, h2, h3⟩ := hbox p hp
    have hloc : IsLocalMax (fun s => -(Y s).1) 1 := by
      filter_upwards [hnhds] with s hs
      rw [hY1]; exact neg_le_neg (hpm (hYΩ s hs.1 hs.2))
    have hd0 : ∀ s, HasDerivAt (fun s => (Y s).1)
        (gspField f θ m (d + m) a b Q (fun _ => 0) (Y s) 0).1 s := fun s => (hY s).fst
    have hd := fun s => (hd0 s).fun_neg
    have h0 : (gspField f θ m (d + m) a b Q (fun _ => 0) (Y 1) 0).1 = 0 :=
      neg_eq_zero.1 (hloc.hasDerivAt_eq_zero (hd 1))
    rw [← hY1] at h1 h2 h3 ⊢
    have h4 := (gsp_no_interior_max
      (y' := fun s => -(gspField f θ m (d + m) a b Q (fun _ => 0) (Y s) 0).1) hd
      (gsp_second_deriv P (hY 1) ha h1 h2 h3 h0).neg hloc).2
    by_contra hn
    have h5 := hanti (mem_Ioi.2 (ha.trans h1)) (mem_Ioi.2 hks) (not_le.1 hn)
    rw [hks'] at h5
    have := mul_pos (Real.exp_pos (Y 1).2) (div_pos (sub_pos.2 h5) hθ)
    linarith
  -- so there is a single cluster point
  refine hS.tendsto_nhds_of_unique_mapClusterPt hev fun p _ hp => ?_
  have hpk : p.1 = cassSteady P := le_antisymm (hmax p hp) (hmin p hp)
  obtain ⟨Y, hY1, hY, hYΩ⟩ := hinv p hp
  obtain ⟨h1, h2, h3⟩ := hbox p hp
  have hloc : IsLocalMax (fun s => (Y s).1) 1 := by
    filter_upwards [hnhds] with s hs
    rw [hY1, hpk]; exact hmax _ (hYΩ s hs.1 hs.2)
  have h0 : (gspField f θ m (d + m) a b Q (fun _ => 0) (Y 1) 0).1 = 0 :=
    hloc.hasDerivAt_eq_zero (hY 1).fst
  rw [hY1] at h0
  simp only [gspField, gspClamp_of_mem h1.le h2.le, min_eq_left h3.le, add_zero] at h0
  rw [hpk] at h0
  have hc : Real.exp p.2 = cassSteadyConsumption P := by
    change _ = f (cassSteady P) - m * cassSteady P
    linarith
  exact Prod.ext hpk (by rw [← hc, Real.log_exp])

end DiffusionSaddleBounded

end Acemoglu.TechnologyDiffusion

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Global saddle-path stability with technology diffusion (Proposition 18.3), proved

Acemoglu, *Introduction to Modern Economic Growth*, Proposition 18.3, MS pp. 709–710,
Exercise 18.8 (2), p. 745, Exercise 18.9 (3), p. 746.

* `diffusionSaddleStatement_global`: for **every** technology growth path `gⱼ(·)` that is
  continuous on `[0, ∞)` with `gⱼ(t) → g`, and from **every** `k(0) > 0`, the non-autonomous
  normalised system has a solution on `[0, ∞)` with `k, c > 0` converging to `(k*, c*)`. The
  primitives are `CassPrimitives` with any utility (only `f`, `ρ − n > (1 − θ)g` and `n + g + δ > 0`
  matter); in particular `f''(k*) = 0` and `θ = 1` are allowed.
* `diffusionSaddle_unique`: the converging path is unique; `diffusionSaddle_existsUnique_c0`:
  there is exactly one initial consumption level from which the path converges to the steady state.
* `diffusionSaddle_from_date`: the same from every date `T ≥ 0` and every `k(T) > 0`; hence
  `diffusionSaddleLocalStatement_general`, the local statement without `f''(k*) < 0`.
* `diffusionSaddleStatement_gap`: the country's own `gⱼ(t) = σ(1/a(t) − 1) + λ`, `a(0) > 0`.
* `proposition_18_3_unconditional` (= Exercise 18.8 (2)), `exercise_18_9_3_unconditional`.
* `diffusionSaddleStatement_false_of_gap_nonpos`: `a(0) > 0` cannot be dropped; for `a(0) ≤ 0`
  no path exists from any `k(0) > 0`.
* `proposition_18_3_unconditional_instance`: Cobb–Douglas and CRRA, with a genuinely
  non-constant `gⱼ(·)`.
-/

namespace Acemoglu.TechnologyDiffusion

open Set Filter Topology
open RamseyCassKoopmans AKMM.ContinuousTime
open scoped NNReal

section DiffusionSaddleGlobal

/-- A function continuous on `[0, ∞)` with a limit, extended by its value at `0`, minus the limit:
continuous, bounded and tending to `0`. -/
theorem gsp_extend {gj : ℝ → ℝ} {g : ℝ} (hc : ContinuousOn gj (Ici 0))
    (hg : Tendsto gj atTop (𝓝 g)) :
    Continuous (fun t => gj (max t 0) - g) ∧ (∃ B, ∀ t, |gj (max t 0) - g| ≤ B) ∧
      Tendsto (fun t => gj (max t 0) - g) atTop (𝓝 0) := by
  have h1 : Continuous fun t => gj (max t 0) - g :=
    (hc.comp_continuous (by fun_prop) fun t => mem_Ici.2 (le_max_right t 0)).sub continuous_const
  have h2 : Tendsto (fun t => gj (max t 0) - g) atTop (𝓝 0) := by
    have : Tendsto (fun t => gj t - g) atTop (𝓝 0) := by simpa using hg.sub_const g
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using by rw [max_eq_left ht]
  refine ⟨h1, ?_, h2⟩
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h2.eventually (Metric.ball_mem_nhds 0 one_pos))
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max T 0)).exists_bound_of_continuousOn
    h1.continuousOn
  refine ⟨max B 1, fun t => ?_⟩
  rcases le_total T t with h | h
  · have := hT t h
    rw [Real.dist_eq, sub_zero] at this
    exact this.le.trans (le_max_right _ _)
  · have := hB (max t 0) ⟨le_max_right _ _, max_le_max h le_rfl⟩
    rw [Real.norm_eq_abs, max_eq_left (le_max_right t 0)] at this
    exact this.trans (le_max_left _ _)

/-- **Global saddle path of the non-autonomous normalised Ramsey system** (Acemoglu,
Proposition 18.3, MS pp. 709–710): for every `gⱼ(·)` continuous on `[0, ∞)` with `gⱼ(t) → g`,
from every `k(0) > 0` there is an equilibrium path converging to `(k*, c*)`. -/
theorem diffusionSaddleStatement_global {f U : ℝ → ℝ} {θ ρ n δ g : ℝ} (hθ : 0 < θ)
    (P : CassPrimitives f U (ρ - n - (1 - θ) * g) (n + g + δ)) {gj : ℝ → ℝ}
    (hc : ContinuousOn gj (Ici 0)) (hg : Tendsto gj atTop (𝓝 g)) :
    diffusionSaddleStatement f θ ρ n δ gj (cassSteady P) (cassSteadyConsumption P) := by
  intro k₀ hk₀
  obtain ⟨h1, ⟨B, hB⟩, h2⟩ := gsp_extend hc hg
  obtain ⟨a, b, Q, k₁, k₂, q₁, q₂, ha, hak, hkb, hqQ, X, hX0, hX, hXS⟩ :=
    gsp_bounded_path P hθ h1 hB h2 hk₀
  have hlim := gsp_converges P hθ h2 ha hak hkb hqQ hX hXS
  have hk : ∀ t, HasDerivAt (fun t => (X t).1) _ t := fun t => (hX t).fst
  have hq : ∀ t, HasDerivAt (fun t => (X t).2) _ t := fun t => (hX t).snd
  refine ⟨fun t => (X t).1, fun t => Real.exp (X t).2, hX0,
    ⟨fun t ht => (ha.trans hak).trans_le (hXS t ht).1.1, fun t _ => Real.exp_pos _,
      fun t ht => ?_, fun t ht => ?_⟩, (continuous_fst.tendsto _).comp hlim, ?_⟩
  · refine (hk t).congr_deriv ?_
    have h3 := hXS t ht
    simp only [gspField]
    rw [gspClamp_of_mem (hak.le.trans h3.1.1) (h3.1.2.trans hkb.le),
      min_eq_left (h3.2.2.trans hqQ.le), max_eq_left ht]
    ring
  · refine (hq t).exp.congr_deriv ?_
    have h3 := hXS t ht.le
    simp only [gspField]
    rw [gspClamp_of_mem (hak.le.trans h3.1.1) (h3.1.2.trans hkb.le), max_eq_left ht.le]
    field_simp
    ring
  · have := (Real.continuous_exp.tendsto _).comp ((continuous_snd.tendsto _).comp hlim)
    rwa [Real.exp_log (cassSteadyConsumption_pos P)] at this

/-! ### Uniqueness of the converging path -/

/-- Along an equilibrium path `c = e^q` on `[0, ∞)` with `q` differentiable everywhere: the Euler
equation, required only for `t > 0`, and the resource constraint at `t = 0` also determine
`c(0)`. -/
theorem gsp_path_log {f U : ℝ → ℝ} {d m θ ρ n δ : ℝ} (P : CassPrimitives f U d m)
    {gj k c : ℝ → ℝ} (hgj : ContinuousOn gj (Ici 0))
    (hp : diffusionRamseyPath f θ ρ n δ gj k c) :
    ∃ q : ℝ → ℝ, (∀ t, 0 ≤ t → c t = Real.exp (q t)) ∧
      ∀ t, HasDerivAt q ((deriv f (k (max t 0)) - δ - ρ) / θ - gj (max t 0)) t := by
  obtain ⟨hk0, hc0, hk, hc⟩ := hp
  have hmx : ∀ t : ℝ, max t 0 ∈ Ici (0 : ℝ) := fun t => mem_Ici.2 (le_max_right t 0)
  have hkc : ContinuousOn k (Ici 0) := fun t ht => (hk t ht).continuousAt.continuousWithinAt
  have hkm : Continuous fun t => k (max t 0) := hkc.comp_continuous (by fun_prop) hmx
  have hgm : Continuous fun t => gj (max t 0) := hgj.comp_continuous (by fun_prop) hmx
  have hf'm : Continuous fun t => deriv f (k (max t 0)) :=
    P.f_prime_cont.comp_continuous hkm fun t => mem_Ioi.2 (hk0 _ (hmx t))
  have hAc : Continuous fun t => (deriv f (k (max t 0)) - δ - ρ) / θ - gj (max t 0) :=
    (((hf'm.sub continuous_const).sub continuous_const).div_const θ).sub hgm
  set A : ℝ → ℝ := fun t => (deriv f (k (max t 0)) - δ - ρ) / θ - gj (max t 0)
  set q : ℝ → ℝ := fun t => Real.log (c 1) + ∫ s in (1 : ℝ)..t, A s
  have hq : ∀ t, HasDerivAt q (A t) t := fun t =>
    (hAc.integral_hasStrictDerivAt 1 t).hasDerivAt.const_add _
  have hq1 : q 1 = Real.log (c 1) := by simp [q]
  -- the difference is constant for `t > 0`
  have hD : ∀ t, 0 < t → HasDerivAt (fun t => Real.log (c t) - q t) 0 t := fun t ht => by
    refine (((hc t ht).log (hc0 t ht.le).ne').sub (hq t)).congr_deriv ?_
    simp only [A]
    rw [max_eq_left ht.le, mul_div_cancel_left₀ _ (hc0 t ht.le).ne', sub_self]
  have hconst : ∀ s t, 0 < s → s ≤ t →
      Real.log (c t) - q t = Real.log (c s) - q s := fun s t hs hst => by
    have a1 := gsp_growth_on (C := 0) (fun u hu _ => hD u (hs.trans_le hu)) hst
      fun _ _ _ => le_rfl
    have a2 := gsp_growth_on (C := 0) (fun u hu _ => (hD u (hs.trans_le hu)).fun_neg) hst
      fun _ _ _ => by simp
    linarith
  have hpos : ∀ t, 0 < t → c t = Real.exp (q t) := fun t ht => by
    have : Real.log (c t) = q t := by
      rcases le_total t 1 with h | h
      · have := hconst t 1 ht h
        rw [hq1] at this; linarith
      · have := hconst 1 t one_pos h
        rw [hq1] at this; linarith
    rw [← this, Real.exp_log (hc0 t ht.le)]
  refine ⟨q, fun t ht => ?_, hq⟩
  rcases ht.lt_or_eq with h | h
  · exact hpos t h
  subst h
  -- at `0`: `k̇(0)` is the limit of `k̇(t)`
  have hfk : ContinuousWithinAt (fun t => f (k t)) (Ioi 0) 0 :=
    ((P.f_diff _ (hk0 0 le_rfl)).continuousAt.comp (hk 0 le_rfl).continuousAt).continuousWithinAt
  have hlim : Tendsto (fun t => f (k t) - Real.exp (q t) - (n + gj t + δ) * k t) (𝓝[>] 0)
      (𝓝 (f (k 0) - Real.exp (q 0) - (n + gj 0 + δ) * k 0)) := by
    have h1 : Tendsto (fun t => Real.exp (q t)) (𝓝[>] 0) (𝓝 (Real.exp (q 0))) :=
      (hq 0).continuousAt.rexp.continuousWithinAt
    have h2 : Tendsto gj (𝓝[>] 0) (𝓝 (gj 0)) :=
      (hgj 0 (mem_Ici.2 le_rfl)).mono Ioi_subset_Ici_self
    have h3 : Tendsto k (𝓝[>] 0) (𝓝 (k 0)) := (hk 0 le_rfl).continuousAt.continuousWithinAt
    exact (hfk.tendsto.sub h1).sub (((h2.const_add n).add_const δ).mul h3)
  have hder := hasDerivWithinAt_Ici_of_tendsto_deriv (f := k) (s := Ioi 0) (a := 0)
    (fun t ht => (hk t (mem_Ioi.1 ht).le).differentiableAt.differentiableWithinAt)
    (hk 0 le_rfl).continuousAt.continuousWithinAt self_mem_nhdsWithin
    (hlim.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [(hk t (mem_Ioi.1 ht).le).deriv, hpos t ht]))
  have := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hder (hk 0 le_rfl).hasDerivWithinAt
  linarith

/-- Two equilibrium paths from the same `k(0)`: the one with higher initial consumption keeps
consumption higher by at least a fixed factor, so they cannot both have the same positive
consumption limit. -/
theorem gsp_unique_aux {f U : ℝ → ℝ} {d m θ ρ n δ g cs : ℝ} (P : CassPrimitives f U d m)
    (hθ : 0 < θ) {gj k₁ c₁ k₂ c₂ q₁ q₂ : ℝ → ℝ} (hgj : ContinuousOn gj (Ici 0))
    (hg : Tendsto gj atTop (𝓝 g)) (hp₁ : diffusionRamseyPath f θ ρ n δ gj k₁ c₁)
    (hp₂ : diffusionRamseyPath f θ ρ n δ gj k₂ c₂)
    (hc₁ : ∀ t, 0 ≤ t → c₁ t = Real.exp (q₁ t)) (hc₂ : ∀ t, 0 ≤ t → c₂ t = Real.exp (q₂ t))
    (hq₁ : ∀ t, HasDerivAt q₁ ((deriv f (k₁ (max t 0)) - δ - ρ) / θ - gj (max t 0)) t)
    (hq₂ : ∀ t, HasDerivAt q₂ ((deriv f (k₂ (max t 0)) - δ - ρ) / θ - gj (max t 0)) t)
    (h0 : k₁ 0 = k₂ 0) (hcs : 0 < cs) (hl₁ : Tendsto c₁ atTop (𝓝 cs))
    (hl₂ : Tendsto c₂ atTop (𝓝 cs)) : q₁ 0 ≤ q₂ 0 := by
  by_contra hlt
  have hlt := not_le.1 hlt
  obtain ⟨-, ⟨B, hB⟩, -⟩ := gsp_extend hgj hg
  have hw0 := (hp₂.2.2.1 0 le_rfl).fun_sub (hp₁.2.2.1 0 le_rfl)
  have hw0pos : 0 < f (k₂ 0) - c₂ 0 - (n + gj 0 + δ) * k₂ 0 -
      (f (k₁ 0) - c₁ 0 - (n + gj 0 + δ) * k₁ 0) := by
    rw [h0, hc₁ 0 le_rfl, hc₂ 0 le_rfl]
    linarith [Real.exp_lt_exp.2 hlt]
  -- shortly after `0` capital is strictly lower and consumption strictly higher
  obtain ⟨s, ⟨hs1, hs2⟩, hs0⟩ : ∃ s, (0 < k₂ s - k₁ s ∧ 0 < q₁ s - q₂ s) ∧ 0 < s := by
    have e1 := ((hasDerivAt_iff_tendsto_slope.1 hw0).mono_left
      (nhdsGT_le_nhdsNE 0)).eventually (lt_mem_nhds hw0pos)
    have e2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < q₁ s - q₂ s :=
      (((hq₁ 0).continuousAt.sub (hq₂ 0).continuousAt).eventually
        (lt_mem_nhds (by simpa using hlt))).filter_mono nhdsWithin_le_nhds
    refine ((e1.and e2).and self_mem_nhdsWithin).exists.imp fun s hs => ?_
    have hs0 : 0 < s := hs.2
    refine ⟨⟨?_, hs.1.2⟩, hs0⟩
    have h3 := hs.1.1
    rw [slope_def_field, h0, sub_self, sub_zero, sub_zero] at h3
    exact (div_pos_iff_of_pos_right hs0).1 h3
  have hpers : ∀ t, s ≤ t → 0 < k₂ t - k₁ t ∧ q₁ s - q₂ s ≤ q₁ t - q₂ t := fun t ht =>
    gsp_persist (w := fun t => k₂ t - k₁ t) (z := fun t => q₁ t - q₂ t) (M := n + g + δ + B)
      (fun u hu => (hp₂.2.2.1 u (hs0.le.trans hu)).fun_sub (hp₁.2.2.1 u (hs0.le.trans hu)))
      (fun u _ => (hq₁ u).fun_sub (hq₂ u))
      (fun u hu hw => by
        have hu0 := hs0.le.trans hu
        rw [max_eq_left hu0]
        have := gsp_deriv_anti_le P (hp₁.1 u hu0) (by linarith : k₁ u ≤ k₂ u)
        have : (deriv f (k₂ u) - δ - ρ) / θ ≤ (deriv f (k₁ u) - δ - ρ) / θ :=
          div_le_div_of_nonneg_right (by linarith) hθ.le
        linarith)
      (fun u hu hw hz => by
        have hu0 := hs0.le.trans hu
        have a1 := gsp_f_mono P (hp₁.1 u hu0) (by linarith : k₁ u ≤ k₂ u)
        have a2 := Real.exp_le_exp.2 (by linarith : q₂ u ≤ q₁ u)
        have a3 := (abs_le.1 (hB u)).2
        rw [max_eq_left hu0] at a3
        have a4 := mul_le_mul_of_nonneg_right
          (by linarith : n + gj u + δ ≤ n + g + δ + B) hw
        rw [hc₁ u hu0, hc₂ u hu0]
        linarith) hs1 hs2.le ht
  -- so `c₁ ≥ e^{z(s)} c₂` for ever
  have hle : cs * Real.exp (q₁ s - q₂ s) ≤ cs := by
    refine le_of_tendsto_of_tendsto (hl₂.mul_const _) hl₁ ?_
    filter_upwards [eventually_ge_atTop s] with t ht
    rw [hc₁ t (hs0.le.trans ht), hc₂ t (hs0.le.trans ht), ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(hpers t ht).2])
  have := Real.one_lt_exp_iff.2 hs2
  nlinarith

/-- **Uniqueness of the saddle path** (Acemoglu, Proposition 18.3, MS pp. 709–710): two
equilibrium paths from the same `k(0)` whose consumption converges to the same positive limit
coincide for all `t ≥ 0`. -/
theorem diffusionSaddle_unique {f U : ℝ → ℝ} {d m θ ρ n δ g cs : ℝ} (P : CassPrimitives f U d m)
    (hθ : 0 < θ) {gj k₁ c₁ k₂ c₂ : ℝ → ℝ} (hgj : ContinuousOn gj (Ici 0))
    (hg : Tendsto gj atTop (𝓝 g)) (hp₁ : diffusionRamseyPath f θ ρ n δ gj k₁ c₁)
    (hp₂ : diffusionRamseyPath f θ ρ n δ gj k₂ c₂) (h0 : k₁ 0 = k₂ 0) (hcs : 0 < cs)
    (hl₁ : Tendsto c₁ atTop (𝓝 cs)) (hl₂ : Tendsto c₂ atTop (𝓝 cs)) :
    ∀ t, 0 ≤ t → k₁ t = k₂ t ∧ c₁ t = c₂ t := by
  obtain ⟨q₁, hc₁, hq₁⟩ := gsp_path_log P hgj hp₁
  obtain ⟨q₂, hc₂, hq₂⟩ := gsp_path_log P hgj hp₂
  have hq0 : q₁ 0 = q₂ 0 := le_antisymm
    (gsp_unique_aux P hθ hgj hg hp₁ hp₂ hc₁ hc₂ hq₁ hq₂ h0 hcs hl₁ hl₂)
    (gsp_unique_aux P hθ hgj hg hp₂ hp₁ hc₂ hc₁ hq₂ hq₁ h0.symm hcs hl₂ hl₁)
  intro T hT
  obtain ⟨-, ⟨B, hB⟩, -⟩ := gsp_extend hgj hg
  -- compact ranges on `[0, T]`
  have hkc : ∀ {k c : ℝ → ℝ}, diffusionRamseyPath f θ ρ n δ gj k c →
      ContinuousOn k (Icc 0 T) := fun hp t ht =>
    (hp.2.2.1 t ht.1).continuousAt.continuousWithinAt
  have hqc : ∀ {q q' : ℝ → ℝ}, (∀ t, HasDerivAt q (q' t) t) → ContinuousOn q (Icc 0 T) :=
    fun hq t _ => (hq t).continuousAt.continuousWithinAt
  have hne : (Icc 0 T).Nonempty := ⟨0, le_rfl, hT⟩
  obtain ⟨s₁, hs₁, hm₁⟩ := isCompact_Icc.exists_isMinOn hne (hkc hp₁)
  obtain ⟨s₂, hs₂, hm₂⟩ := isCompact_Icc.exists_isMinOn hne (hkc hp₂)
  obtain ⟨b₁, hb₁⟩ := isCompact_Icc.bddAbove_image (hkc hp₁)
  obtain ⟨b₂, hb₂⟩ := isCompact_Icc.bddAbove_image (hkc hp₂)
  obtain ⟨Q₁, hQ₁⟩ := isCompact_Icc.bddAbove_image (hqc hq₁)
  obtain ⟨Q₂, hQ₂⟩ := isCompact_Icc.bddAbove_image (hqc hq₂)
  set a := min (k₁ s₁) (k₂ s₂)
  set b := max b₁ b₂
  set Q := max Q₁ Q₂
  have ha : 0 < a := lt_min (hp₁.1 _ hs₁.1) (hp₂.1 _ hs₂.1)
  have hab : a ≤ b := (min_le_left _ _).trans
    ((hb₁ (mem_image_of_mem _ hs₁)).trans (le_max_left _ _))
  obtain ⟨K, hK⟩ := gspField_lipschitz P (θ := θ) (r := ρ + δ + θ * g) (a := a) (b := b)
    (Q := Q) hθ ha hab hB
  -- both paths solve the truncated system for the depreciation constant `n + g + δ`
  have hpair : ∀ {k c q : ℝ → ℝ}, diffusionRamseyPath f θ ρ n δ gj k c →
      (∀ t, 0 ≤ t → c t = Real.exp (q t)) →
      (∀ t, HasDerivAt q ((deriv f (k (max t 0)) - δ - ρ) / θ - gj (max t 0)) t) →
      (∀ t ∈ Icc 0 T, a ≤ k t ∧ k t ≤ b ∧ q t ≤ Q) → ∀ t ∈ Icc 0 T,
      HasDerivAt (fun t => (k t, q t)) (gspField f θ m (ρ + δ + θ * g) a b Q
        (fun t => gj (max t 0) - g) (k t, q t) t + ((m - (n + g + δ)) * k t, 0)) t := by
    intro k c q hp hc hq hbd t ht
    obtain ⟨h1, h2, h3⟩ := hbd t ht
    refine ((hp.2.2.1 t ht.1).prodMk (hq t)).congr_deriv ?_
    simp only [gspField, gspClamp_of_mem h1 h2, min_eq_left h3, max_eq_left ht.1, hc t ht.1]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add]; ring
    · simp only [Prod.snd_add]; field_simp; ring
  have hE : LipschitzWith (Real.toNNReal |m - (n + g + δ)|)
      fun x : ℝ × ℝ => ((m - (n + g + δ)) * x.1, (0 : ℝ)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.coe_toNNReal _ (abs_nonneg _)]
    refine max_le ?_ ?_
    · rw [Real.dist_eq, ← mul_sub, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [← Real.dist_eq]; exact le_max_left _ _
    · simp only [dist_self]
      exact mul_nonneg (abs_nonneg _) dist_nonneg
  have h1 := hpair hp₁ hc₁ hq₁ fun t ht => ⟨(min_le_left _ _).trans (hm₁ ht),
    (hb₁ (mem_image_of_mem _ ht)).trans (le_max_left _ _),
    (hQ₁ (mem_image_of_mem _ ht)).trans (le_max_left _ _)⟩
  have h2 := hpair hp₂ hc₂ hq₂ fun t ht => ⟨(min_le_right _ _).trans (hm₂ ht),
    (hb₂ (mem_image_of_mem _ ht)).trans (le_max_right _ _),
    (hQ₂ (mem_image_of_mem _ ht)).trans (le_max_right _ _)⟩
  have heq := ODE_solution_unique (v := fun t x => gspField f θ m (ρ + δ + θ * g) a b Q
      (fun t => gj (max t 0) - g) x t + ((m - (n + g + δ)) * x.1, 0))
    (fun t => (hK t).add hE) (a := 0) (b := T)
    (fun t ht => (h1 t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h1 t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (fun t ht => (h2 t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h2 t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (by rw [h0, hq0])
    ⟨hT, le_rfl⟩
  have e1 := congrArg Prod.fst heq
  have e2 := congrArg Prod.snd heq
  simp only at e1 e2
  exact ⟨e1, by rw [hc₁ T hT, hc₂ T hT, e2]⟩

/-- Saddle-path stability in the textbook form (Acemoglu, Proposition 18.3): for every
`k(0) > 0` there is exactly one initial consumption level `c(0)` from which an equilibrium path
converges to the steady state `(k*, c*)`. -/
theorem diffusionSaddle_existsUnique_c0 {f U : ℝ → ℝ} {θ ρ n δ g : ℝ} (hθ : 0 < θ)
    (P : CassPrimitives f U (ρ - n - (1 - θ) * g) (n + g + δ)) {gj : ℝ → ℝ}
    (hc : ContinuousOn gj (Ici 0)) (hg : Tendsto gj atTop (𝓝 g)) {k₀ : ℝ} (hk₀ : 0 < k₀) :
    ∃! c₀ : ℝ, ∃ k c : ℝ → ℝ, k 0 = k₀ ∧ c 0 = c₀ ∧ diffusionRamseyPath f θ ρ n δ gj k c ∧
      Tendsto k atTop (𝓝 (cassSteady P)) ∧ Tendsto c atTop (𝓝 (cassSteadyConsumption P)) := by
  obtain ⟨k, c, h0, hp, hk, hcl⟩ := diffusionSaddleStatement_global hθ P hc hg k₀ hk₀
  refine ⟨c 0, ⟨k, c, h0, rfl, hp, hk, hcl⟩, ?_⟩
  rintro c₀ ⟨k', c', h0', rfl, hp', -, hcl'⟩
  exact (diffusionSaddle_unique P hθ hc hg hp' hp (h0'.trans h0.symm)
    (cassSteadyConsumption_pos P) hcl' hcl 0 le_rfl).2

/-- The saddle path started at any date `T ≥ 0` from any `k(T) > 0`, with both equations holding
on all of `[T, ∞)`. -/
theorem diffusionSaddle_from_date {f U : ℝ → ℝ} {θ ρ n δ g : ℝ} (hθ : 0 < θ)
    (P : CassPrimitives f U (ρ - n - (1 - θ) * g) (n + g + δ)) {gj : ℝ → ℝ}
    (hc : ContinuousOn gj (Ici 0)) (hg : Tendsto gj atTop (𝓝 g)) {T kT : ℝ} (hT : 0 ≤ T)
    (hkT : 0 < kT) :
    ∃ k c : ℝ → ℝ, k T = kT ∧
      (∀ t, T ≤ t → 0 < k t ∧ 0 < c t ∧
        HasDerivAt k (f (k t) - c t - (n + gj t + δ) * k t) t ∧
        HasDerivAt c (c t * ((deriv f (k t) - δ - ρ) / θ - gj t)) t) ∧
      Tendsto k atTop (𝓝 (cassSteady P)) ∧
      Tendsto c atTop (𝓝 (cassSteadyConsumption P)) := by
  have hc' : ContinuousOn (fun t => gj (t + T)) (Ici 0) :=
    hc.comp (by fun_prop) fun t ht => mem_Ici.2 (by linarith [mem_Ici.1 ht])
  have hg' : Tendsto (fun t => gj (t + T)) atTop (𝓝 g) :=
    hg.comp (tendsto_atTop_add_const_right atTop T tendsto_id)
  obtain ⟨k, c, h0, hp, hk, hcl⟩ := diffusionSaddleStatement_global hθ P hc' hg' kT hkT
  obtain ⟨q, hq, hqd⟩ := gsp_path_log P hc' hp
  have hsh : Tendsto (fun t : ℝ => t - T) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-T) tendsto_id
  refine ⟨fun t => k (t - T), fun t => Real.exp (q (t - T)), by simpa using h0, fun t ht => ?_,
    hk.comp hsh, ?_⟩
  · have ht0 : 0 ≤ t - T := by linarith
    refine ⟨hp.1 _ ht0, Real.exp_pos _, ?_, ?_⟩
    · have h1 := (hp.2.2.1 _ ht0).comp_sub_const t T
      beta_reduce at h1
      rw [hq _ ht0, sub_add_cancel] at h1
      exact h1
    · have h1 := ((hqd (t - T)).comp_sub_const t T).exp
      rw [max_eq_left ht0, sub_add_cancel] at h1
      exact h1
  · refine (hcl.comp hsh).congr' ?_
    filter_upwards [eventually_ge_atTop T] with t ht using hq _ (by linarith)

/-- The local statement of `DiffusionSaddleLocal` for every `gⱼ(·)` continuous on `[0, ∞)` with
`gⱼ(t) → g`, and without the hypothesis `f''(k*) < 0` used there. -/
theorem diffusionSaddleLocalStatement_general {f U : ℝ → ℝ} {θ ρ n δ g : ℝ} (hθ : 0 < θ)
    (P : CassPrimitives f U (ρ - n - (1 - θ) * g) (n + g + δ)) {gj : ℝ → ℝ}
    (hc : ContinuousOn gj (Ici 0)) (hg : Tendsto gj atTop (𝓝 g)) :
    diffusionSaddleLocalStatement f θ ρ n δ gj (cassSteady P) (cassSteadyConsumption P) := by
  have hks := (cassSteady_spec P).1
  refine ⟨0, cassSteady P / 2, by positivity, fun T hT kT hkT => ?_⟩
  exact diffusionSaddle_from_date hθ P hc hg hT (by linarith [(abs_le.1 hkT).1])

/-! ### The country's own technology growth path -/

/-- `diffusionSaddleStatement` for the diffusion model's own `gⱼ(t) = σ(1/a(t) − 1) + λ` with
`a(0) > 0`. -/
theorem diffusionSaddleStatement_gap {f U : ℝ → ℝ} {θ ρ n δ σ g lam : ℝ} (hσ : 0 < σ)
    (hβ : 0 < σ + g - lam) (hθ : 0 < θ)
    (P : CassPrimitives f U (ρ - n - (1 - θ) * g) (n + g + δ)) {a : ℝ → ℝ}
    (ha : ∀ t, HasDerivAt a (σ - (σ + g - lam) * a t) t) (ha0 : 0 < a 0) :
    diffusionSaddleStatement f θ ρ n δ (fun t => diffusionTechGrowth σ lam (a t))
      (cassSteady P) (cassSteadyConsumption P) := by
  refine diffusionSaddleStatement_global hθ P (fun t ht => ?_) (diffusion_growth_tendsto hσ hβ ha)
  have hne : a t ≠ 0 := (diffusion_gap_bounds hσ hβ ha ha0 ht).2.2.ne'
  have : ContinuousAt (fun t => diffusionTechGrowth σ lam (a t)) t := by
    unfold diffusionTechGrowth
    exact (((continuousAt_const.div (ha t).continuousAt hne).sub continuousAt_const).const_mul
      σ).add continuousAt_const
  exact this.continuousWithinAt

/-- Acemoglu, Proposition 18.3, MS pp. 709–710 (= Exercise 18.8 (2), p. 745), **with no
saddle-path hypothesis**: `proposition_18_3` with `diffusionSaddleStatement` discharged. The only
addition to its hypotheses is `a(0) > 0` (the book's `Aⱼ(0) > 0`). -/
theorem proposition_18_3_unconditional {f : ℝ → ℝ} {θ ρ n δ σ g lam : ℝ} (hσ : 0 < σ)
    (hlam : lam < g) (hθ : 0 < θ)
    (P : CassPrimitives f (crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ)) {a : ℝ → ℝ}
    (ha : ∀ t, HasDerivAt a (σ - (σ + g - lam) * a t) t) (ha0 : 0 < a 0) :
    (∃! k : ℝ, 0 < k ∧ deriv f k = ρ + δ + θ * g) ∧
    deriv f (cassSteady P) = ρ + δ + θ * g ∧ 0 < cassSteadyConsumption P ∧
    Tendsto a atTop (𝓝 (diffusionGapStar σ g lam)) ∧
    Tendsto (fun t => diffusionTechGrowth σ lam (a t)) atTop (𝓝 g) ∧
    (∀ k c : ℝ → ℝ, ∀ kbar cbar : ℝ,
      diffusionRamseyPath f θ ρ n δ (fun t => diffusionTechGrowth σ lam (a t)) k c →
      Tendsto k atTop (𝓝 kbar) → Tendsto c atTop (𝓝 cbar) → 0 < kbar → 0 < cbar →
      kbar = cassSteady P ∧ cbar = cassSteadyConsumption P) ∧
    diffusionSaddleStatement f θ ρ n δ (fun t => diffusionTechGrowth σ lam (a t))
      (cassSteady P) (cassSteadyConsumption P) :=
  proposition_18_3 hσ hlam hθ P ha
    (diffusionSaddleStatement_gap hσ (by linarith) hθ P ha ha0)

/-- Acemoglu, Exercise 18.9 (3), MS p. 746, with no saddle-path hypothesis: with country-specific
`ρⱼ, nⱼ, σⱼ, λⱼ` and `aⱼ(0) > 0`, every country has a saddle path to its own `(kⱼ*, cⱼ*)` from
every `kⱼ(0) > 0`. -/
theorem exercise_18_9_3_unconditional {ι : Type*} {f : ℝ → ℝ} {θ δ g : ℝ} (ρ n σ lam : ι → ℝ)
    (hσ : ∀ j, 0 < σ j) (hβ : ∀ j, 0 < σ j + g - lam j) (hθ : 0 < θ)
    (P : ∀ j, CassPrimitives f (crraUtility θ) (ρ j - n j - (1 - θ) * g) (n j + g + δ))
    (a : ι → ℝ → ℝ) (ha : ∀ j t, HasDerivAt (a j) (σ j - (σ j + g - lam j) * a j t) t)
    (ha0 : ∀ j, 0 < a j 0) (j : ι) :
    diffusionSaddleStatement f θ (ρ j) (n j) δ
      (fun t => diffusionTechGrowth (σ j) (lam j) (a j t)) (cassSteady (P j))
      (cassSteadyConsumption (P j)) :=
  diffusionSaddleStatement_gap (hσ j) (hβ j) hθ (P j) (ha j) (ha0 j)

/-! ### `a(0) > 0` is needed -/

/-- With `a(0) ≤ 0` (excluded in the book, where `a = Aⱼ/A > 0`) the growth rate
`σ(1/a − 1) + λ` is singular at the date where `a = 0`, and there is no equilibrium path from any
`k(0) > 0`, so `diffusionSaddleStatement` is false whatever the target. -/
theorem diffusionSaddleStatement_false_of_gap_nonpos {f : ℝ → ℝ} {θ ρ n δ σ g lam : ℝ}
    (hσ : 0 < σ) (hβ : 0 < σ + g - lam) (hfd : ∀ k, 0 < k → DifferentiableAt ℝ f k)
    (hfd' : ContinuousOn (deriv f) (Ioi 0)) {a : ℝ → ℝ}
    (ha : ∀ t, HasDerivAt a (σ - (σ + g - lam) * a t) t) (ha0 : a 0 ≤ 0) (ks cs : ℝ) :
    ¬ diffusionSaddleStatement f θ ρ n δ (fun t => diffusionTechGrowth σ lam (a t)) ks cs := by
  intro hS
  obtain ⟨k, c, -, ⟨hk0, hc0, hk, hc⟩, -, -⟩ := hS 1 one_pos
  have hac : Continuous a := continuous_iff_continuousAt.2 fun t => (ha t).continuousAt
  have hkc : ContinuousOn k (Ici 0) := fun t ht => (hk t ht).continuousAt.continuousWithinAt
  -- while `a ≤ 0`, `a` grows at least at rate `σ`
  have hform := diffusion_gap_closed_form hβ ha
  have has : 0 < diffusionGapStar σ g lam := diffusionGapStar_pos hσ hβ
  have hasσ : (σ + g - lam) * diffusionGapStar σ g lam = σ := by
    unfold diffusionGapStar; field_simp
  have hmono : ∀ s t, s ≤ t → a s ≤ a t := fun s t hst => by
    rw [hform s, hform t]
    unfold diffusionGapPath
    have : Real.exp (-(σ + g - lam) * t) ≤ Real.exp (-(σ + g - lam) * s) :=
      Real.exp_le_exp.2 (by nlinarith)
    nlinarith
  rcases ha0.lt_or_eq with hneg | hzero
  · -- `a` crosses zero at some `t₀ > 0`, where `ca → 0`; but `ca` cannot vanish
    obtain ⟨T, hT1, hT2⟩ := ((diffusion_gap_tendsto hβ ha).eventually (lt_mem_nhds has)).and
      (eventually_ge_atTop 0) |>.exists
    obtain ⟨t₀, ht0, -, hat, hlt⟩ := gsp_first_zero (w := fun t => -a t) hT2 hac.neg
      (by linarith) (by linarith)
    have hat0 : a t₀ = 0 := by linarith
    have hsub : Icc (t₀ / 2) t₀ ⊆ Ici 0 := fun t ht => mem_Ici.2 (by linarith [ht.1])
    have hEc : ContinuousOn (fun t => (deriv f (k t) - δ - ρ) / θ - g) (Icc (t₀ / 2) t₀) := by
      have : ContinuousOn (fun t => deriv f (k t)) (Icc (t₀ / 2) t₀) :=
        hfd'.comp (hkc.mono hsub) fun t ht => mem_Ioi.2 (hk0 t (hsub ht))
      exact (((this.sub continuousOn_const).sub continuousOn_const).div_const θ).sub
        continuousOn_const
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hEc
    have hy : ∀ t, t₀ / 2 ≤ t → t < t₀ → HasDerivAt (fun t => -(a t * c t) * Real.exp (M * t))
        (-(a t * c t) * (((deriv f (k t) - δ - ρ) / θ - g) + M) * Real.exp (M * t)) t := by
      intro t h1 h2
      have hane : a t ≠ 0 := by have := hlt t (by linarith) h2; linarith [this] |> ne_of_lt
      have hE : HasDerivAt (fun t => Real.exp (M * t)) (Real.exp (M * t) * M) t := by
        simpa using ((hasDerivAt_id t).const_mul M).exp
      refine ((((ha t).mul (hc t (by linarith))).neg).mul hE).congr_deriv ?_
      simp only [Pi.neg_apply, Pi.mul_apply, diffusionTechGrowth]
      field_simp
      ring
    have hmonoOn : MonotoneOn (fun t => -(a t * c t) * Real.exp (M * t)) (Icc (t₀ / 2) t₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t ht => ?_) ?_ ?_
      · have h1 : ContinuousAt c t := (hc t (by linarith [ht.1])).continuousAt
        exact ((hac.continuousAt.mul h1).neg.mul (by fun_prop)).continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hy t ht.1.le ht.2).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hy t ht.1.le ht.2).deriv]
        have h1 := hlt t (by linarith [ht.1]) ht.2
        have h2 := hc0 t (by linarith [ht.1])
        have h3 := (abs_le.1 (hM t ⟨ht.1.le, ht.2.le⟩)).1
        have h4 : 0 ≤ -(a t * c t) := by nlinarith
        exact mul_nonneg (mul_nonneg h4 (by linarith)) (Real.exp_pos _).le
    have := hmonoOn ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : t₀ / 2 ≤ t₀)
    simp only [hat0, zero_mul, neg_zero] at this
    have h1 := hlt (t₀ / 2) (by linarith) (by linarith)
    have h2 := hc0 (t₀ / 2) (by linarith)
    have h3 : 0 < -(a (t₀ / 2) * c (t₀ / 2)) * Real.exp (M * (t₀ / 2)) := by
      refine mul_pos ?_ (Real.exp_pos _)
      nlinarith
    linarith
  · -- `a(0) = 0`: `(ak)˙ = a(f(k) − c − (n + g + δ)k) ≤ C a(t)`, so `k(t) ≤ Ct`
    have hapos : ∀ t, 0 < t → 0 < a t := fun t ht => by
      rw [hform t, hzero]
      unfold diffusionGapPath
      have : Real.exp (-(σ + g - lam) * t) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
      nlinarith
    have hsub : Icc (0 : ℝ) 1 ⊆ Ici 0 := fun t ht => ht.1
    have hfk : ContinuousOn (fun t => f (k t) - (n + g + δ) * k t) (Icc 0 1) := by
      have : ContinuousOn (fun t => f (k t)) (Icc (0 : ℝ) 1) := fun t ht =>
        ((hfd _ (hk0 t ht.1)).continuousAt.comp (hk t ht.1).continuousAt).continuousWithinAt
      exact this.sub (continuousOn_const.mul (hkc.mono hsub))
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hfk
    have hbd : ∀ t, 0 < t → t ≤ 1 → k t ≤ C * t := fun t ht ht1 => by
      have hd : ∀ s, 0 < s → HasDerivAt (fun s => a s * k s)
          (a s * (f (k s) - c s - (n + g + δ) * k s)) s := fun s hs => by
        have hane := (hapos s hs).ne'
        refine ((ha s).mul (hk s hs.le)).congr_deriv ?_
        simp only [diffusionTechGrowth]
        field_simp
        ring
      have := (convex_Icc 0 t).image_sub_le_mul_sub_of_deriv_le (f := fun s => a s * k s)
        (C := a t * C) (fun s hs => (hac.continuousAt.mul
          (hk s hs.1).continuousAt).continuousWithinAt)
        (fun s hs => by
          rw [interior_Icc] at hs
          exact (hd s hs.1).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [interior_Icc] at hs
          rw [(hd s hs.1).deriv]
          have h1 := (abs_le.1 (hC s ⟨hs.1.le, hs.2.le.trans ht1⟩)).2
          have h2 := hc0 s hs.1.le
          have h3 := hapos s hs.1
          have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
          calc _ ≤ a s * C := mul_le_mul_of_nonneg_left (by linarith) h3.le
            _ ≤ a t * C := mul_le_mul_of_nonneg_right (hmono s t hs.2.le) hC0)
        0 ⟨le_rfl, ht.le⟩ t ⟨ht.le, le_rfl⟩ ht.le
      simp only [hzero, zero_mul, sub_zero] at this
      rw [mul_assoc] at this
      exact le_of_mul_le_mul_left this (hapos t ht)
    have hl : k 0 ≤ C * 0 := by
      refine le_of_tendsto_of_tendsto (b := 𝓝[>] (0 : ℝ))
        ((hk 0 le_rfl).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        ((show Continuous fun t : ℝ => C * t by fun_prop).tendsto 0 |>.mono_left
          nhdsWithin_le_nhds) ?_
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using hbd t ht.1 ht.2
    linarith [hk0 0 le_rfl]

/-! ### Non-vacuity -/

/-- A country that does not start at its steady-state gap has a genuinely non-constant
technology growth rate `gⱼ(·)`: `gⱼ(0) ≠ g`, although `gⱼ(t) → g`. -/
theorem diffusionTechGrowth_gapPath_ne {σ g lam a0 : ℝ} (hσ : 0 < σ) (hβ : 0 < σ + g - lam)
    (ha0 : 0 < a0) (hne : a0 ≠ diffusionGapStar σ g lam) :
    diffusionTechGrowth σ lam (diffusionGapPath σ g lam a0 0) ≠ g := by
  rw [(diffusionGapPath_solves hβ a0).1]
  intro h
  rw [← diffusionTechGrowth_star (g := g) (lam := lam) hσ] at h
  exact hne ((diffusion_growth_strictAnti hσ).injOn (mem_Ioi.2 ha0)
    (mem_Ioi.2 (diffusionGapStar_pos hσ hβ)) h)

/-- Non-vacuity of the unconditional Proposition 18.3 with a non-constant `gⱼ(·)`: Cobb–Douglas
`f(k) = k^α`, CRRA utility and the gap path from any `a(0) > 0`, `a(0) ≠ a*`. The growth rate is
not constant, and from every `k(0) > 0` there is a path converging to `(k*, c*)`. -/
theorem proposition_18_3_unconditional_instance {α θ ρ n δ σ g lam a0 : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hθ : 0 < θ) (hθ1 : θ ≠ 1) (hd : ρ - n > (1 - θ) * g) (hm : 0 < n + g + δ)
    (hσ : 0 < σ) (hβ : 0 < σ + g - lam) (ha0 : 0 < a0) (hne : a0 ≠ diffusionGapStar σ g lam) :
    (∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧
      diffusionTechGrowth σ lam (diffusionGapPath σ g lam a0 s) ≠
        diffusionTechGrowth σ lam (diffusionGapPath σ g lam a0 t)) ∧
    diffusionSaddleStatement (fun k : ℝ => k ^ α) θ ρ n δ
      (fun t => diffusionTechGrowth σ lam (diffusionGapPath σ g lam a0 t))
      (cassSteady (proposition_18_3_instance hα0 hα1 hθ hθ1 hd hm))
      (cassSteadyConsumption (proposition_18_3_instance hα0 hα1 hθ hθ1 hd hm)) := by
  obtain ⟨h0, hsol⟩ := diffusionGapPath_solves hβ a0
  refine ⟨?_, diffusionSaddleStatement_gap hσ hβ hθ _ hsol (by rw [h0]; exact ha0)⟩
  by_contra hcon
  push Not at hcon
  refine diffusionTechGrowth_gapPath_ne hσ hβ ha0 hne ?_
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (diffusion_growth_tendsto hσ hβ hsol)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hcon 0 t le_rfl ht

/-- Concrete numbers satisfying every hypothesis of the instance: `α = 1/2`, `θ = 2`, `ρ = 1/20`,
`n = 0`, `δ = 1/20`, `σ = 1/10`, `g = 1/50`, `λ = 0`, `a(0) = 1/2`. -/
theorem proposition_18_3_unconditional_numbers :
    diffusionSaddleStatement (fun k : ℝ => k ^ (1 / 2 : ℝ)) 2 (1 / 20) 0 (1 / 20)
      (fun t => diffusionTechGrowth (1 / 10) 0 (diffusionGapPath (1 / 10) (1 / 50) 0 (1 / 2) t))
      (cassSteady (proposition_18_3_instance (α := 1 / 2) (θ := 2) (ρ := 1 / 20) (n := 0)
        (δ := 1 / 20) (g := 1 / 50) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)))
      (cassSteadyConsumption (proposition_18_3_instance (α := 1 / 2) (θ := 2) (ρ := 1 / 20)
        (n := 0) (δ := 1 / 20) (g := 1 / 50) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num))) :=
  (proposition_18_3_unconditional_instance (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold diffusionGapStar; norm_num)).2

end DiffusionSaddleGlobal

end Acemoglu.TechnologyDiffusion

set_option linter.style.longLine false
#print axioms Acemoglu.TechnologyDiffusion.diffusionGapStar
#print axioms Acemoglu.TechnologyDiffusion.diffusionTechGrowth
#print axioms Acemoglu.TechnologyDiffusion.diffusionGapPath
#print axioms Acemoglu.TechnologyDiffusion.equation_18_1
#print axioms Acemoglu.TechnologyDiffusion.equation_18_4
#print axioms Acemoglu.TechnologyDiffusion.equation_18_2_rate
#print axioms Acemoglu.TechnologyDiffusion.diffusionGapStar_pos
#print axioms Acemoglu.TechnologyDiffusion.diffusionGapStar_spec
#print axioms Acemoglu.TechnologyDiffusion.diffusionTechGrowth_star
#print axioms Acemoglu.TechnologyDiffusion.diffusion_gap_closed_form
#print axioms Acemoglu.TechnologyDiffusion.diffusionGapPath_solves
#print axioms Acemoglu.TechnologyDiffusion.diffusion_gap_bounds
#print axioms Acemoglu.TechnologyDiffusion.diffusion_gap_tendsto
#print axioms Acemoglu.TechnologyDiffusion.diffusion_growth_tendsto
#print axioms Acemoglu.TechnologyDiffusion.diffusion_growth_strictAnti
#print axioms Acemoglu.TechnologyDiffusion.diffusion_gap_le_one
#print axioms Acemoglu.TechnologyDiffusion.exercise_18_2
#print axioms Acemoglu.TechnologyDiffusion.diffusion_capital_pos
#print axioms Acemoglu.TechnologyDiffusion.diffusion_eventually_le
#print axioms Acemoglu.TechnologyDiffusion.diffusion_eventually_ge
#print axioms Acemoglu.TechnologyDiffusion.diffusion_nonautonomous_convergence
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_1
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_1_instance
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_1_growth
#print axioms Acemoglu.TechnologyDiffusion.diffusionIncomeStar
#print axioms Acemoglu.TechnologyDiffusion.diffusionGapStar_strictMono_sigma
#print axioms Acemoglu.TechnologyDiffusion.diffusionGapStar_strictMono_lambda
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_2
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_2_independent
#print axioms Acemoglu.TechnologyDiffusion.section_18_2_3_nelson_phelps
#print axioms Acemoglu.TechnologyDiffusion.exercise_18_5
#print axioms Acemoglu.TechnologyDiffusion.exercise_18_6
#print axioms Acemoglu.TechnologyDiffusion.exercise_18_6_needs_lambda_zero
#print axioms Acemoglu.TechnologyDiffusion.exercise_18_10
#print axioms Acemoglu.TechnologyDiffusion.diffusionRamseyPath
#print axioms Acemoglu.TechnologyDiffusion.section_18_2_2_resource
#print axioms Acemoglu.TechnologyDiffusion.section_18_2_2_euler
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_3_steady_state
#print axioms Acemoglu.TechnologyDiffusion.diffusion_deriv_limit_zero
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_3_limit
#print axioms Acemoglu.TechnologyDiffusion.diffusionSaddleStatement
#print axioms Acemoglu.TechnologyDiffusion.diffusionSaddleStatement_const
#print axioms Acemoglu.TechnologyDiffusion.diffusion_gap_const
#print axioms Acemoglu.TechnologyDiffusion.diffusionSaddleStatement_at_gap_star
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_3
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_3_instance
#print axioms Acemoglu.TechnologyDiffusion.exercise_18_8_1
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_3_needs_rho_gt_n
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_3_needs_rho_gt_n_params
#print axioms Acemoglu.TechnologyDiffusion.exercise_18_9
#print axioms Acemoglu.TechnologyDiffusion.equation_18_7
#print axioms Acemoglu.TechnologyDiffusion.equation_18_8
#print axioms Acemoglu.TechnologyDiffusion.techTransfer_world
#print axioms Acemoglu.TechnologyDiffusion.equation_18_10
#print axioms Acemoglu.TechnologyDiffusion.techTransfer_world_pos
#print axioms Acemoglu.TechnologyDiffusion.techTransfer_rstar
#print axioms Acemoglu.TechnologyDiffusion.techTransfer_nu
#print axioms Acemoglu.TechnologyDiffusion.techTransfer_nu_pos
#print axioms Acemoglu.TechnologyDiffusion.techTransfer_nu_rpow
#print axioms Acemoglu.TechnologyDiffusion.equation_18_11
#print axioms Acemoglu.TechnologyDiffusion.equation_18_11_comparative
#print axioms Acemoglu.TechnologyDiffusion.techTransfer_inv_nu_rpow
#print axioms Acemoglu.TechnologyDiffusion.TechTransferEquilibrium
#print axioms Acemoglu.TechnologyDiffusion.TechTransferEquilibrium.mk
#print axioms Acemoglu.TechnologyDiffusion.TechTransferEquilibrium.init
#print axioms Acemoglu.TechnologyDiffusion.TechTransferEquilibrium.r_cont
#print axioms Acemoglu.TechnologyDiffusion.TechTransferEquilibrium.nj_pos
#print axioms Acemoglu.TechnologyDiffusion.TechTransferEquilibrium.ndot
#print axioms Acemoglu.TechnologyDiffusion.TechTransferEquilibrium.z_nonneg
#print axioms Acemoglu.TechnologyDiffusion.TechTransferEquilibrium.resource
#print axioms Acemoglu.TechnologyDiffusion.TechTransferEquilibrium.c_pos
#print axioms Acemoglu.TechnologyDiffusion.TechTransferEquilibrium.euler
#print axioms Acemoglu.TechnologyDiffusion.TechTransferEquilibrium.value
#print axioms Acemoglu.TechnologyDiffusion.TechTransferEquilibrium.free_entry
#print axioms Acemoglu.TechnologyDiffusion.TechTransferEquilibrium.slack
#print axioms Acemoglu.TechnologyDiffusion.TechTransferEquilibrium.tvc
#print axioms Acemoglu.TechnologyDiffusion.techTransferEquilibrium
#print axioms Acemoglu.TechnologyDiffusion.techTransfer_toLabEquip
#print axioms Acemoglu.TechnologyDiffusion.techTransfer_ofLabEquip
#print axioms Acemoglu.TechnologyDiffusion.techTransfer_steady_core
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_4_unique
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_4
#print axioms Acemoglu.TechnologyDiffusion.techTransfer_book_kappa
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_4_condition_necessary
#print axioms Acemoglu.TechnologyDiffusion.exercise_18_12_1
#print axioms Acemoglu.TechnologyDiffusion.exercise_18_12_2
#print axioms Acemoglu.TechnologyDiffusion.exercise_18_12_2_bounds
#print axioms Acemoglu.TechnologyDiffusion.exercise_18_13
#print axioms Acemoglu.TechnologyDiffusion.techTransfer_rpow_div_flip
#print axioms Acemoglu.TechnologyDiffusion.techTransfer_m_hasDerivAt
#print axioms Acemoglu.TechnologyDiffusion.techTransfer_F1
#print axioms Acemoglu.TechnologyDiffusion.techTransfer_F2
#print axioms Acemoglu.TechnologyDiffusion.techTransfer_reduced_dynamics
#print axioms Acemoglu.TechnologyDiffusion.techTransfer_mstar
#print axioms Acemoglu.TechnologyDiffusion.techTransfer_cstar
#print axioms Acemoglu.TechnologyDiffusion.techTransfer_steady_FG
#print axioms Acemoglu.TechnologyDiffusion.techTransfer_saddle_eigen
#print axioms Acemoglu.TechnologyDiffusion.techTransfer_jacobian
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_4_local
#print axioms Acemoglu.TechnologyDiffusion.techTransfer_GlobalStability
#print axioms Acemoglu.TechnologyDiffusion.techTransfer_globalStability_instance
#print axioms Acemoglu.TechnologyDiffusion.techTransfer_globalStability_instance_nonvacuous
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_4_stability
#print axioms Acemoglu.TechnologyDiffusion.exercise_18_11
#print axioms Acemoglu.TechnologyDiffusion.worldGrowth_a
#print axioms Acemoglu.TechnologyDiffusion.worldGrowth_Psi
#print axioms Acemoglu.TechnologyDiffusion.worldGrowth_S
#print axioms Acemoglu.TechnologyDiffusion.worldGrowth_gstar
#print axioms Acemoglu.TechnologyDiffusion.worldGrowth_S_pos
#print axioms Acemoglu.TechnologyDiffusion.worldGrowth_Psi_eq_nu
#print axioms Acemoglu.TechnologyDiffusion.equation_18_12
#print axioms Acemoglu.TechnologyDiffusion.equation_18_13
#print axioms Acemoglu.TechnologyDiffusion.worldGrowth_Psi_const
#print axioms Acemoglu.TechnologyDiffusion.equation_18_13_root
#print axioms Acemoglu.TechnologyDiffusion.equation_18_14
#print axioms Acemoglu.TechnologyDiffusion.exercise_18_14
#print axioms Acemoglu.TechnologyDiffusion.worldGrowth_free_entry_iff
#print axioms Acemoglu.TechnologyDiffusion.exercise_18_14_corner
#print axioms Acemoglu.TechnologyDiffusion.worldGrowth_steadyState
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_5
#print axioms Acemoglu.TechnologyDiffusion.exercise_18_15
#print axioms Acemoglu.TechnologyDiffusion.worldGrowth_gstar_strictMono
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_5_comparative
#print axioms Acemoglu.TechnologyDiffusion.exercise_18_16
#print axioms Acemoglu.TechnologyDiffusion.exercise_18_17
#print axioms Acemoglu.TechnologyDiffusion.exercise_18_17_world
#print axioms Acemoglu.TechnologyDiffusion.worldGrowth_HD1
#print axioms Acemoglu.TechnologyDiffusion.exercise_18_18_steady
#print axioms Acemoglu.TechnologyDiffusion.exercise_18_18_1
#print axioms Acemoglu.TechnologyDiffusion.exercise_18_18_2
#print axioms Acemoglu.TechnologyDiffusion.exercise_18_19_1
#print axioms Acemoglu.TechnologyDiffusion.exercise_18_19_2
#print axioms Acemoglu.TechnologyDiffusion.exercise_18_19_3
#print axioms Acemoglu.TechnologyDiffusion.exercise_18_19_3_level
#print axioms Acemoglu.TechnologyDiffusion.inappropriate_productivity
#print axioms Acemoglu.TechnologyDiffusion.inappropriate_disease_example
#print axioms Acemoglu.TechnologyDiffusion.basuWeil_A
#print axioms Acemoglu.TechnologyDiffusion.basuWeil_y
#print axioms Acemoglu.TechnologyDiffusion.equation_18_15
#print axioms Acemoglu.TechnologyDiffusion.basuWeil_y_frontier
#print axioms Acemoglu.TechnologyDiffusion.basuWeil_income_ratio
#print axioms Acemoglu.TechnologyDiffusion.section_18_4_2_example
#print axioms Acemoglu.TechnologyDiffusion.basuWeil_k1
#print axioms Acemoglu.TechnologyDiffusion.basuWeil_k2
#print axioms Acemoglu.TechnologyDiffusion.exercise_18_20_1
#print axioms Acemoglu.TechnologyDiffusion.exercise_18_20_3
#print axioms Acemoglu.TechnologyDiffusion.exercise_18_20_3_mono
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_xL
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_xH
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_xH_printed_false
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_monopolyPrice
#print axioms Acemoglu.TechnologyDiffusion.equation_18_18
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_valueAdded
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_relProd
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_relProd_strictMono
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_threshold
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_6_threshold
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_6_unskilled
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_6_skilled
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_6_prices_L
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_6_prices_H
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_6_labour_L
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_6_labour_H
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_cobbDouglas_optimal
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_aL
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_bH
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_I
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_PL
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_PH
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_price
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_labL
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_labH
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_sectorY
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_output
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_wL
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_wH
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_Pos
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_Pos.mk
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_Pos.hβ0
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_Pos.hβ1
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_Pos.hNL
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_Pos.hNH
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_Pos.hω
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_Pos.hL
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_Pos.hH
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_Pos_instance
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_aL_pos
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_bH_pos
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_aL_sq
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_bH_sq
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_I_mem
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_one_sub_I
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_PL_pow
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_PH_pow
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_price_ratio
#print axioms Acemoglu.TechnologyDiffusion.equation_18_21
#print axioms Acemoglu.TechnologyDiffusion.equation_18_20
#print axioms Acemoglu.TechnologyDiffusion.equation_18_19
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_threshold_indifferent
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_price_pow
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_price_pos
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_expenditure
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_clearing
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_log_integrals
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_logPrice_integrable
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_numeraire
#print axioms Acemoglu.TechnologyDiffusion.equation_18_22
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_pow_ratio
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_wages_sectors
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_wages_threshold
#print axioms Acemoglu.TechnologyDiffusion.equation_18_23
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_piL
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_piH
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_piL_integral
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_piH_integral
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_7
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_cs
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_netOutput
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_machine_quantity
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_8_1
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_8_2
#print axioms Acemoglu.TechnologyDiffusion.equation_18_22_printed_false
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_worldGap
#print axioms Acemoglu.TechnologyDiffusion.exercise_18_25_gap
#print axioms Acemoglu.TechnologyDiffusion.exercise_18_25_1
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_output_ratio
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_phi_identity
#print axioms Acemoglu.TechnologyDiffusion.appropriateTech_loss_strictMono
#print axioms Acemoglu.TechnologyDiffusion.exercise_18_25_2
#print axioms Acemoglu.TechnologyDiffusion.exercise_18_26_1
#print axioms Acemoglu.TechnologyDiffusion.exercise_18_26_2
#print axioms Acemoglu.TechnologyDiffusion.aah_power_strict_max
#print axioms Acemoglu.TechnologyDiffusion.aah_power_max
#print axioms Acemoglu.TechnologyDiffusion.aah_power_foc_point
#print axioms Acemoglu.TechnologyDiffusion.aah_strictMonoOn_of_deriv
#print axioms Acemoglu.TechnologyDiffusion.aah_root_existsUnique
#print axioms Acemoglu.TechnologyDiffusion.aah_root_unique
#print axioms Acemoglu.TechnologyDiffusion.aah_root_lt_of_const_lt
#print axioms Acemoglu.TechnologyDiffusion.aah_reduced_strict_max
#print axioms Acemoglu.TechnologyDiffusion.aah_GammaRestrictions
#print axioms Acemoglu.TechnologyDiffusion.aah_restriction_ii_of_le
#print axioms Acemoglu.TechnologyDiffusion.aah_GammaRestrictions_quadratic
#print axioms Acemoglu.TechnologyDiffusion.aah_GammaRestrictions_impossible
#print axioms Acemoglu.TechnologyDiffusion.equation_18_35
#print axioms Acemoglu.TechnologyDiffusion.equation_18_38
#print axioms Acemoglu.TechnologyDiffusion.aah_completeProfit
#print axioms Acemoglu.TechnologyDiffusion.aah_completeConst
#print axioms Acemoglu.TechnologyDiffusion.aah_completeLHS
#print axioms Acemoglu.TechnologyDiffusion.aah_completeLHS_eq
#print axioms Acemoglu.TechnologyDiffusion.aah_completeConst_pos
#print axioms Acemoglu.TechnologyDiffusion.aah_xhat
#print axioms Acemoglu.TechnologyDiffusion.aah_xhat_pos
#print axioms Acemoglu.TechnologyDiffusion.aah_xhat_foc
#print axioms Acemoglu.TechnologyDiffusion.aah_xhat_eq
#print axioms Acemoglu.TechnologyDiffusion.aah_complete_value
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_9
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_9_A
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_9_alpha
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_9_printed_false
#print axioms Acemoglu.TechnologyDiffusion.aah_gamma
#print axioms Acemoglu.TechnologyDiffusion.aah_a
#print axioms Acemoglu.TechnologyDiffusion.aah_a_eq
#print axioms Acemoglu.TechnologyDiffusion.aah_a_pos
#print axioms Acemoglu.TechnologyDiffusion.aah_a_lt_beta
#print axioms Acemoglu.TechnologyDiffusion.aah_a_strictMono
#print axioms Acemoglu.TechnologyDiffusion.equation_18_44_mono_alpha
#print axioms Acemoglu.TechnologyDiffusion.equation_18_44_anti_beta
#print axioms Acemoglu.TechnologyDiffusion.aah_supplierShapley
#print axioms Acemoglu.TechnologyDiffusion.aah_revenue
#print axioms Acemoglu.TechnologyDiffusion.aah_revenue_eq
#print axioms Acemoglu.TechnologyDiffusion.aah_revenue_pos
#print axioms Acemoglu.TechnologyDiffusion.equation_18_45
#print axioms Acemoglu.TechnologyDiffusion.equation_18_46
#print axioms Acemoglu.TechnologyDiffusion.aah_xbar
#print axioms Acemoglu.TechnologyDiffusion.aah_xbar_pos
#print axioms Acemoglu.TechnologyDiffusion.aah_foc_iff_xbar
#print axioms Acemoglu.TechnologyDiffusion.equation_18_47
#print axioms Acemoglu.TechnologyDiffusion.aah_xbar_strictMono_xc
#print axioms Acemoglu.TechnologyDiffusion.aah_xbar_strictMono_alpha
#print axioms Acemoglu.TechnologyDiffusion.aah_xbar_strictAnti_N
#print axioms Acemoglu.TechnologyDiffusion.aah_xbar_strictMono_N
#print axioms Acemoglu.TechnologyDiffusion.aah_ic_iff_revenue
#print axioms Acemoglu.TechnologyDiffusion.aah_incompleteProfit
#print axioms Acemoglu.TechnologyDiffusion.equation_18_41
#print axioms Acemoglu.TechnologyDiffusion.equation_18_42
#print axioms Acemoglu.TechnologyDiffusion.aah_bracket
#print axioms Acemoglu.TechnologyDiffusion.aah_incompleteLHS
#print axioms Acemoglu.TechnologyDiffusion.aah_incompleteLHS_eq
#print axioms Acemoglu.TechnologyDiffusion.aah_ratio
#print axioms Acemoglu.TechnologyDiffusion.aah_bracket_pos
#print axioms Acemoglu.TechnologyDiffusion.aah_bracket_zero
#print axioms Acemoglu.TechnologyDiffusion.aah_bracketLog
#print axioms Acemoglu.TechnologyDiffusion.aah_bracket_eq_exp
#print axioms Acemoglu.TechnologyDiffusion.aah_bracketLog_strictAnti
#print axioms Acemoglu.TechnologyDiffusion.aah_bracket_strictAnti
#print axioms Acemoglu.TechnologyDiffusion.aah_bracket_lt_one
#print axioms Acemoglu.TechnologyDiffusion.aah_bracketLog_strictMono_a
#print axioms Acemoglu.TechnologyDiffusion.aah_bracket_strictMono_a
#print axioms Acemoglu.TechnologyDiffusion.aah_ratio_lt_one
#print axioms Acemoglu.TechnologyDiffusion.aah_ratio_pos
#print axioms Acemoglu.TechnologyDiffusion.aah_ratio_strictAnti_m
#print axioms Acemoglu.TechnologyDiffusion.aah_ratio_strictMono_a
#print axioms Acemoglu.TechnologyDiffusion.aah_bcoef
#print axioms Acemoglu.TechnologyDiffusion.aah_Rhat1
#print axioms Acemoglu.TechnologyDiffusion.aah_revenue_hat
#print axioms Acemoglu.TechnologyDiffusion.aah_revenue_scaling
#print axioms Acemoglu.TechnologyDiffusion.aah_inner_incomplete
#print axioms Acemoglu.TechnologyDiffusion.aah_const_identity
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_11
#print axioms Acemoglu.TechnologyDiffusion.aah_roots_compare
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_11_A
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_11_mu
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_11_alpha
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_11_printed_false
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_12
#print axioms Acemoglu.TechnologyDiffusion.aah_incompleteLHS_mu_one
#print axioms Acemoglu.TechnologyDiffusion.equation_18_27
#print axioms Acemoglu.TechnologyDiffusion.equation_18_34
#print axioms Acemoglu.TechnologyDiffusion.exercise_18_30_2
#print axioms Acemoglu.TechnologyDiffusion.shapley_powerSum_tendsto
#print axioms Acemoglu.TechnologyDiffusion.shapley_increment_tendsto
#print axioms Acemoglu.TechnologyDiffusion.shapley_weightedSum_tendsto
#print axioms Acemoglu.TechnologyDiffusion.shapley_FIN
#print axioms Acemoglu.TechnologyDiffusion.shapley_FOUT
#print axioms Acemoglu.TechnologyDiffusion.shapley_supplierValue
#print axioms Acemoglu.TechnologyDiffusion.shapley_limit_constant
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_10
#print axioms Acemoglu.TechnologyDiffusion.shapley_card_preds
#print axioms Acemoglu.TechnologyDiffusion.shapley_card_pair_swap
#print axioms Acemoglu.TechnologyDiffusion.shapley_card_fiber_swap
#print axioms Acemoglu.TechnologyDiffusion.shapley_card_pair
#print axioms Acemoglu.TechnologyDiffusion.shapley_aahGame
#print axioms Acemoglu.TechnologyDiffusion.shapley_position_formula
#print axioms Acemoglu.TechnologyDiffusion.equation_18_53
#print axioms Acemoglu.TechnologyDiffusion.dsl_exp_diagonal
#print axioms Acemoglu.TechnologyDiffusion.dsl_diag_apply
#print axioms Acemoglu.TechnologyDiffusion.dsl_coord_bound
#print axioms Acemoglu.TechnologyDiffusion.dsl_dichotomy
#print axioms Acemoglu.TechnologyDiffusion.dsl_linear_unique
#print axioms Acemoglu.TechnologyDiffusion.dslSmallLip
#print axioms Acemoglu.TechnologyDiffusion.dslLocLip
#print axioms Acemoglu.TechnologyDiffusion.dslX
#print axioms Acemoglu.TechnologyDiffusion.dslY
#print axioms Acemoglu.TechnologyDiffusion.dslN
#print axioms Acemoglu.TechnologyDiffusion.dsl_comp_le
#print axioms Acemoglu.TechnologyDiffusion.dsl_coords_le
#print axioms Acemoglu.TechnologyDiffusion.dsl_combo
#print axioms Acemoglu.TechnologyDiffusion.dsl_N_lipschitz
#print axioms Acemoglu.TechnologyDiffusion.dsl_lip1_of_deriv
#print axioms Acemoglu.TechnologyDiffusion.dsl_small1
#print axioms Acemoglu.TechnologyDiffusion.dsl_loc1
#print axioms Acemoglu.TechnologyDiffusion.dsl_max_ge1
#print axioms Acemoglu.TechnologyDiffusion.dsl_max_ge2
#print axioms Acemoglu.TechnologyDiffusion.dsl_max_ge3
#print axioms Acemoglu.TechnologyDiffusion.dslSmallLip_of_x
#print axioms Acemoglu.TechnologyDiffusion.dslSmallLip_of_q
#print axioms Acemoglu.TechnologyDiffusion.dslLocLip_of_x
#print axioms Acemoglu.TechnologyDiffusion.dslLocLip_of_q
#print axioms Acemoglu.TechnologyDiffusion.dslLocLip_x
#print axioms Acemoglu.TechnologyDiffusion.dslLocLip_y
#print axioms Acemoglu.TechnologyDiffusion.dslSmallLip.add
#print axioms Acemoglu.TechnologyDiffusion.dslSmallLip.neg
#print axioms Acemoglu.TechnologyDiffusion.dslSmallLip.const_mul
#print axioms Acemoglu.TechnologyDiffusion.dslSmallLip_mul
#print axioms Acemoglu.TechnologyDiffusion.dslSmallLip.locLip
#print axioms Acemoglu.TechnologyDiffusion.dsl_saddle_roots
#print axioms Acemoglu.TechnologyDiffusion.dsl_stable_vec_continuous
#print axioms Acemoglu.TechnologyDiffusion.dsl_stable_vec_norm
#print axioms Acemoglu.TechnologyDiffusion.dsl_planar_local
#print axioms Acemoglu.TechnologyDiffusion.dslPhi
#print axioms Acemoglu.TechnologyDiffusion.dslF1
#print axioms Acemoglu.TechnologyDiffusion.dslF2
#print axioms Acemoglu.TechnologyDiffusion.dslPhi_small
#print axioms Acemoglu.TechnologyDiffusion.dsl_r1_small
#print axioms Acemoglu.TechnologyDiffusion.dsl_r2_small
#print axioms Acemoglu.TechnologyDiffusion.dsl_r3_loc
#print axioms Acemoglu.TechnologyDiffusion.dslF1_smallLip
#print axioms Acemoglu.TechnologyDiffusion.dslF2_smallLip
#print axioms Acemoglu.TechnologyDiffusion.diffusionSaddleLocalStatement
#print axioms Acemoglu.TechnologyDiffusion.diffusionSaddleStatement_local
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_3_local
#print axioms Acemoglu.TechnologyDiffusion.exercise_18_9_3_local
#print axioms Acemoglu.TechnologyDiffusion.dsl_cobbDouglas_second_neg
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_3_local_instance
#print axioms Acemoglu.TechnologyDiffusion.dslSmallLip_hasStrictFDerivAt
#print axioms Acemoglu.TechnologyDiffusion.diffusionSaddleStatement_local_unique
#print axioms Acemoglu.TechnologyDiffusion.gsp_first_zero
#print axioms Acemoglu.TechnologyDiffusion.gsp_last_zero
#print axioms Acemoglu.TechnologyDiffusion.gsp_deriv_nonneg_right
#print axioms Acemoglu.TechnologyDiffusion.gsp_deriv_nonpos_left
#print axioms Acemoglu.TechnologyDiffusion.gsp_barrier
#print axioms Acemoglu.TechnologyDiffusion.gsp_growth_on
#print axioms Acemoglu.TechnologyDiffusion.gsp_growth
#print axioms Acemoglu.TechnologyDiffusion.gsp_growth_le
#print axioms Acemoglu.TechnologyDiffusion.gsp_persist
#print axioms Acemoglu.TechnologyDiffusion.gsp_exists_global
#print axioms Acemoglu.TechnologyDiffusion.gsp_dep
#print axioms Acemoglu.TechnologyDiffusion.gsp_dep_continuous
#print axioms Acemoglu.TechnologyDiffusion.gsp_omega_invariant
#print axioms Acemoglu.TechnologyDiffusion.gsp_no_interior_max
#print axioms Acemoglu.TechnologyDiffusion.gsp_average
#print axioms Acemoglu.TechnologyDiffusion.gspClamp
#print axioms Acemoglu.TechnologyDiffusion.gspField
#print axioms Acemoglu.TechnologyDiffusion.gspClamp_ge
#print axioms Acemoglu.TechnologyDiffusion.gspClamp_le
#print axioms Acemoglu.TechnologyDiffusion.gspClamp_of_mem
#print axioms Acemoglu.TechnologyDiffusion.gspClamp_abs_sub_le
#print axioms Acemoglu.TechnologyDiffusion.gsp_lip_of_deriv
#print axioms Acemoglu.TechnologyDiffusion.gspField_lipschitz
#print axioms Acemoglu.TechnologyDiffusion.gspField_continuous
#print axioms Acemoglu.TechnologyDiffusion.gsp_deriv_anti
#print axioms Acemoglu.TechnologyDiffusion.gsp_deriv_anti_le
#print axioms Acemoglu.TechnologyDiffusion.gsp_f_mono
#print axioms Acemoglu.TechnologyDiffusion.gsp_tangent
#print axioms Acemoglu.TechnologyDiffusion.gsp_f_pos
#print axioms Acemoglu.TechnologyDiffusion.gsp_chord
#print axioms Acemoglu.TechnologyDiffusion.gsp_curve_deriv
#print axioms Acemoglu.TechnologyDiffusion.gsp_low_curve
#print axioms Acemoglu.TechnologyDiffusion.gsp_up_curve
#print axioms Acemoglu.TechnologyDiffusion.gsp_low_persist
#print axioms Acemoglu.TechnologyDiffusion.gsp_low_cross
#print axioms Acemoglu.TechnologyDiffusion.gsp_up_persist
#print axioms Acemoglu.TechnologyDiffusion.gsp_over
#print axioms Acemoglu.TechnologyDiffusion.gsp_under
#print axioms Acemoglu.TechnologyDiffusion.gsp_log_curve
#print axioms Acemoglu.TechnologyDiffusion.gsp_capital_bound
#print axioms Acemoglu.TechnologyDiffusion.gsp_bounded_path
#print axioms Acemoglu.TechnologyDiffusion.gsp_second_deriv
#print axioms Acemoglu.TechnologyDiffusion.gsp_converges
#print axioms Acemoglu.TechnologyDiffusion.gsp_extend
#print axioms Acemoglu.TechnologyDiffusion.diffusionSaddleStatement_global
#print axioms Acemoglu.TechnologyDiffusion.gsp_path_log
#print axioms Acemoglu.TechnologyDiffusion.gsp_unique_aux
#print axioms Acemoglu.TechnologyDiffusion.diffusionSaddle_unique
#print axioms Acemoglu.TechnologyDiffusion.diffusionSaddle_existsUnique_c0
#print axioms Acemoglu.TechnologyDiffusion.diffusionSaddle_from_date
#print axioms Acemoglu.TechnologyDiffusion.diffusionSaddleLocalStatement_general
#print axioms Acemoglu.TechnologyDiffusion.diffusionSaddleStatement_gap
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_3_unconditional
#print axioms Acemoglu.TechnologyDiffusion.exercise_18_9_3_unconditional
#print axioms Acemoglu.TechnologyDiffusion.diffusionSaddleStatement_false_of_gap_nonpos
#print axioms Acemoglu.TechnologyDiffusion.diffusionTechGrowth_gapPath_ne
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_3_unconditional_instance
#print axioms Acemoglu.TechnologyDiffusion.proposition_18_3_unconditional_numbers
