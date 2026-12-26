/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Solow1956
import AcemogluDifferentialEquations.LinearODE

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
