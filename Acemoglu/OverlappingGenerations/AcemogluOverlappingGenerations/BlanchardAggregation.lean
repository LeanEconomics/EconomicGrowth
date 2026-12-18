/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOverlappingGenerations.BlanchardHousehold

/-! # Aggregation over cohorts and the aggregate system (9.49) (Acemoglu §9.8.2)

Acemoglu, §9.8.2, MS pp. 370–371. Cohort `τ` holds `a(t | τ)` and consumes `c(t | τ)`;
`L(t | τ)` is the corrected cohort density (`cohort_size`).

* `equation_9_47`: if every cohort alive at `t` follows (9.46), per-capita consumption is
  `c(t) = (ρ + ν)(a(t) + ω(t))` (uses the corrected (9.40), `equation_9_40`).
* `blanchard_aggregate_assets_hasDerivAt` (Leibniz rule for `∫_{−∞}^t`): if newborns hold no
  assets and every cohort follows (9.41), then
  `d/dt ∫_{−∞}^t a(t | τ)L(t | τ)dτ = ∫_{−∞}^t (r a − c + w)(t | τ) L(t | τ) dτ`. The proof writes
  each cohort's wealth as the integral of its saving since birth and exchanges the order of
  integration over `{τ < s ≤ t}` (Fubini); `blanchard_aggregate_assets_instance` shows the
  hypotheses hold for an explicit nontrivial family of cohorts.
* `blanchard_asset_law`: hence per-capita assets satisfy `ȧ = (r − (n − ν))a + w − c` (MS p. 371).
* `blanchard_asset_law_eq_9_43`: with `a = k` and competitive factor prices (9.42) this is (9.43).
* `equation_9_48`, `equation_9_49`: differentiating (9.47) and substituting `ȧ` and
  `ω̇ = (r + ν)ω − w` gives `ċ = (f'(k) − δ − ρ)c − (ρ + ν)nk`, i.e. (9.49).
-/

namespace Acemoglu.OverlappingGenerations

open MeasureTheory Filter Topology Set

section Aggregation

/-- Acemoglu, (9.47), MS p. 370: if every cohort alive at `t` consumes
`c(t | τ) = (ρ + ν)(a(t | τ) + ω(t))`, per-capita consumption
`c(t) = ∫ c(t|τ)L(t|τ)dτ / L(t)` equals `(ρ + ν)(a(t) + ω(t))`, `a(t) = ∫ a(t|τ)L(t|τ)dτ / L(t)`. -/
theorem equation_9_47 {n ν ρ t ω : ℝ} (hn : 0 < n) {a c : ℝ → ℝ}
    (hcons : ∀ τ ∈ Iic t, c τ = (ρ + ν) * (a τ + ω))
    (hai : IntegrableOn (fun τ => a τ * cohort_size n ν t τ) (Iic t)) :
    (∫ τ in Iic t, c τ * cohort_size n ν t τ) / cohort_population n ν t =
      (ρ + ν) * ((∫ τ in Iic t, a τ * cohort_size n ν t τ) / cohort_population n ν t + ω) := by
  have hL : cohort_population n ν t ≠ 0 := (Real.exp_pos _).ne'
  have hcongr : ∫ τ in Iic t, c τ * cohort_size n ν t τ =
      ∫ τ in Iic t, ((ρ + ν) * (a τ * cohort_size n ν t τ) +
        (ρ + ν) * ω * cohort_size n ν t τ) := by
    refine setIntegral_congr_fun measurableSet_Iic fun τ hτ => ?_
    rw [hcons τ hτ]
    ring
  rw [hcongr, integral_add (hai.const_mul _) ((cohort_size_integrableOn hn ν t).const_mul _),
    integral_const_mul, integral_const_mul, equation_9_40 hn]
  field_simp

/-- Acemoglu, MS p. 371, the aggregate budget by the **Leibniz rule for `∫_{−∞}^t`**. Write
`g(s, τ) = (r(s)a(s|τ) − c(s|τ) + w(s))L(s|τ)` and `G(s) = ∫_{−∞}^s g(s, τ)dτ`. If newborns hold
no assets (`a(τ|τ) = 0`), each cohort follows (9.41), `g(·, τ)` is continuous on `[τ, ∞)`, `g` is
integrable on `{τ < s ≤ t}` for every `t`, and `G` is continuous and integrable on each
`(−∞, t]`, then `A(t) = ∫_{−∞}^t a(t|τ)L(t|τ)dτ` has derivative `G(t)`. -/
theorem blanchard_aggregate_assets_hasDerivAt {n ν : ℝ} {r w : ℝ → ℝ} {a c : ℝ → ℝ → ℝ}
    (h0 : ∀ τ, a τ τ = 0)
    (hbud : ∀ τ s, τ ≤ s → HasDerivAt (fun x => a x τ) ((r s + ν) * a s τ - c s τ + w s) s)
    (hgc : ∀ τ, ContinuousOn (fun s => (r s * a s τ - c s τ + w s) * cohort_size n ν s τ)
      (Ici τ))
    (hF : ∀ t, Integrable (fun p : ℝ × ℝ => (Ioc p.1 t).indicator
      (fun s => (r s * a s p.1 - c s p.1 + w s) * cohort_size n ν s p.1) p.2) (volume.prod volume))
    (hG : Continuous fun s => ∫ τ in Iic s, (r s * a s τ - c s τ + w s) * cohort_size n ν s τ)
    (hGi : ∀ t, IntegrableOn
      (fun s => ∫ τ in Iic s, (r s * a s τ - c s τ + w s) * cohort_size n ν s τ) (Iic t))
    (t : ℝ) :
    HasDerivAt (fun t => ∫ τ in Iic t, a t τ * cohort_size n ν t τ)
      (∫ τ in Iic t, (r t * a t τ - c t τ + w t) * cohort_size n ν t τ) t := by
  set g : ℝ → ℝ → ℝ := fun s τ => (r s * a s τ - c s τ + w s) * cohort_size n ν s τ with hgdef
  set G : ℝ → ℝ := fun s => ∫ τ in Iic s, g s τ with hGdef
  -- each cohort's wealth is the integral of its saving since birth
  have hcoh : ∀ t τ, τ ≤ t → a t τ * cohort_size n ν t τ = ∫ s in Ioc τ t, g s τ := by
    intro t τ hτ
    have hd : ∀ x ∈ uIcc τ t, HasDerivAt (fun y => a y τ * cohort_size n ν y τ) (g x τ) x := by
      intro x hx
      rw [uIcc_of_le hτ] at hx
      have hℓ : HasDerivAt (fun y => cohort_size n ν y τ) (-ν * cohort_size n ν x τ) x := by
        have h := (((hasDerivAt_id' x).sub_const τ).const_mul (-ν)).add_const
          ((n - ν) * τ)
        have h2 := (h.exp).const_mul n
        simp only [cohort_size]
        convert h2 using 1
        ring
      convert (hbud τ x hx.1).mul hℓ using 1
      simp only [hgdef]
      ring
    have hint : IntervalIntegrable (fun s => g s τ) volume τ t :=
      ((hgc τ).mono (by rw [uIcc_of_le hτ]; exact Icc_subset_Ici_self)).intervalIntegrable
    rw [← intervalIntegral.integral_of_le hτ,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, h0 τ, zero_mul, sub_zero]
  -- Fubini on `{τ < s ≤ t}`
  have hA : ∀ t, ∫ τ in Iic t, a t τ * cohort_size n ν t τ = ∫ s in Iic t, G s := by
    intro t
    have h1 : ∫ τ in Iic t, a t τ * cohort_size n ν t τ = ∫ τ, ∫ s, (Ioc τ t).indicator
        (fun s => g s τ) s := by
      rw [setIntegral_congr_fun measurableSet_Iic (fun τ hτ => hcoh t τ hτ)]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · congr 1
        funext τ
        rw [integral_indicator measurableSet_Ioc]
      · intro τ hτ
        simp only [mem_Iic, not_le] at hτ
        rw [Ioc_eq_empty (not_lt.mpr hτ.le), Measure.restrict_empty, integral_zero_measure]
    have h2 : ∀ s, ∫ τ, (Ioc τ t).indicator (fun s => g s τ) s = (Iic t).indicator G s := by
      intro s
      by_cases hs : s ≤ t
      · rw [indicator_of_mem (mem_Iic.mpr hs)]
        simp only [hGdef]
        rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio]
        congr 1
        funext τ
        by_cases hτ : τ < s
        · rw [indicator_of_mem (mem_Ioc.mpr ⟨hτ, hs⟩), indicator_of_mem (mem_Iio.mpr hτ)]
        · rw [indicator_of_notMem (fun h => hτ (mem_Ioc.mp h).1),
            indicator_of_notMem (fun h => hτ (mem_Iio.mp h))]
      · rw [indicator_of_notMem (fun h => hs (mem_Iic.mp h))]
        have : (fun τ => (Ioc τ t).indicator (fun s => g s τ) s) = fun _ => 0 := by
          funext τ
          exact indicator_of_notMem (fun h => hs (mem_Ioc.mp h).2) _
        rw [this, integral_zero]
    rw [h1, integral_integral_swap (hF t)]
    simp_rw [h2]
    rw [integral_indicator measurableSet_Iic]
  have hfun : (fun t => ∫ τ in Iic t, a t τ * cohort_size n ν t τ) =
      fun t => (∫ s in Iic 0, G s) + ∫ s in (0 : ℝ)..t, G s := by
    funext t
    rw [hA t, ← intervalIntegral.integral_Iic_sub_Iic (hGi 0) (hGi t)]
    ring
  rw [hfun]
  exact (hG.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _

/-- Non-vacuity of `blanchard_aggregate_assets_hasDerivAt`: with `r ≡ w ≡ 0`, `φ(x) = e^{−x²}`,
`Ψ(s) = ∫_0^s φ`, the cohorts `a(s|τ) = φ(τ)(Ψ(s) − Ψ(τ))/L(s|τ)`,
`c(s|τ) = −φ(τ)φ(s)/L(s|τ)` satisfy all its hypotheses (here `g(s, τ) = φ(τ)φ(s)`), and the
aggregate wealth `A(t) = ∫_{−∞}^t a(t|τ)L(t|τ)dτ` is not identically zero. -/
theorem blanchard_aggregate_assets_instance {n : ℝ} (hn : 0 < n) (ν : ℝ) :
    let φ : ℝ → ℝ := fun x => Real.exp (-x ^ 2)
    let Ψ : ℝ → ℝ := fun s => ∫ x in (0 : ℝ)..s, φ x
    let a : ℝ → ℝ → ℝ := fun s τ => φ τ * (Ψ s - Ψ τ) * Real.exp (ν * s) / (n * Real.exp (n * τ))
    let c : ℝ → ℝ → ℝ := fun s τ => -(φ τ * φ s * Real.exp (ν * s) / (n * Real.exp (n * τ)))
    let r : ℝ → ℝ := fun _ => 0
    let w : ℝ → ℝ := fun _ => 0
    (∀ τ, a τ τ = 0) ∧
    (∀ τ s, τ ≤ s → HasDerivAt (fun x => a x τ) ((r s + ν) * a s τ - c s τ + w s) s) ∧
    (∀ τ, ContinuousOn (fun s => (r s * a s τ - c s τ + w s) * cohort_size n ν s τ) (Ici τ)) ∧
    (∀ t, Integrable (fun p : ℝ × ℝ => (Ioc p.1 t).indicator
      (fun s => (r s * a s p.1 - c s p.1 + w s) * cohort_size n ν s p.1) p.2)
        (volume.prod volume)) ∧
    (Continuous fun s => ∫ τ in Iic s, (r s * a s τ - c s τ + w s) * cohort_size n ν s τ) ∧
    (∀ t, IntegrableOn
      (fun s => ∫ τ in Iic s, (r s * a s τ - c s τ + w s) * cohort_size n ν s τ) (Iic t)) ∧
    a 1 0 * cohort_size n ν 1 0 ≠ 0 := by
  intro φ Ψ a c r w
  have hφc : Continuous φ := by fun_prop
  have hφi : Integrable φ := by simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  have hφpos : ∀ x, 0 < φ x := fun x => Real.exp_pos _
  have hΨ : ∀ x, HasDerivAt Ψ (φ x) x := fun x => (hφc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hD : ∀ τ, n * Real.exp (n * τ) ≠ 0 := fun τ => (mul_pos hn (Real.exp_pos _)).ne'
  have hg : ∀ s τ, (r s * a s τ - c s τ + w s) * cohort_size n ν s τ = φ τ * φ s := by
    intro s τ
    simp only [r, w, a, c, cohort_size_eq]
    have := hD τ
    have e : Real.exp (ν * s) * Real.exp (-(ν * s)) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    simp only [neg_mul]
    field_simp
    linear_combination (φ τ * φ s) * e
  have hIic : ∀ s, ∫ τ in Iic s, φ τ = (∫ τ in Iic 0, φ τ) + Ψ s := by
    intro s
    change _ = _ + ∫ x in (0 : ℝ)..s, φ x
    rw [← intervalIntegral.integral_Iic_sub_Iic hφi.integrableOn hφi.integrableOn]
    ring
  have hGf : (fun s => ∫ τ in Iic s, (r s * a s τ - c s τ + w s) * cohort_size n ν s τ) =
      fun s => φ s * ((∫ τ in Iic 0, φ τ) + Ψ s) := by
    funext s
    simp_rw [hg]
    rw [integral_mul_const, hIic, mul_comm]
  have hΨc : Continuous Ψ := continuous_iff_continuousAt.mpr fun x => (hΨ x).continuousAt
  refine ⟨fun τ => by simp [a], fun τ s _ => ?_, fun τ => ?_, fun t => ?_, ?_, fun t => ?_, ?_⟩
  · have hE : HasDerivAt (fun x => Real.exp (ν * x)) (Real.exp (ν * s) * ν) s := by
      simpa using ((hasDerivAt_id' s).const_mul ν).exp
    have h := (((hΨ s).sub_const (Ψ τ)).const_mul (φ τ)).mul hE
    have h2 := h.div_const (n * Real.exp (n * τ))
    convert h2 using 1
    simp only [r, w, a, c]
    field_simp
    ring
  · simp_rw [hg]
    exact (continuous_const.mul hφc).continuousOn
  · simp_rw [hg]
    have hS : MeasurableSet {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 ≤ t} :=
      (measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const)
    have e : (fun p : ℝ × ℝ => (Ioc p.1 t).indicator (fun s => φ p.1 * φ s) p.2) =
        {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 ≤ t}.indicator (fun p => φ p.1 * φ p.2) := by
      funext p
      by_cases h : p.1 < p.2 ∧ p.2 ≤ t
      · rw [indicator_of_mem (mem_Ioc.mpr h),
          indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 ≤ t} from h)]
      · rw [indicator_of_notMem (fun h' => h (mem_Ioc.mp h')),
          indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 ≤ t} from h)]
    rw [e]
    exact (hφi.mul_prod hφi).indicator hS
  · rw [hGf]
    exact hφc.mul (continuous_const.add hΨc)
  · rw [hGf]
    refine Integrable.mono' (hφi.integrableOn.const_mul (∫ τ, φ τ))
      ((hφc.mul (continuous_const.add hΨc)).aestronglyMeasurable) ?_
    refine Eventually.of_forall fun s => ?_
    have hle : ∫ τ in Iic s, φ τ ≤ ∫ τ, φ τ :=
      setIntegral_le_integral hφi (Eventually.of_forall fun x => (hφpos x).le)
    have hnn : 0 ≤ ∫ τ in Iic s, φ τ := setIntegral_nonneg measurableSet_Iic fun x _ => (hφpos x).le
    rw [← hIic s, Real.norm_eq_abs, abs_mul, abs_of_pos (hφpos s), abs_of_nonneg hnn, mul_comm]
    exact mul_le_mul_of_nonneg_right hle (hφpos s).le
  · have hΨ1 : 0 < Ψ 1 := intervalIntegral.intervalIntegral_pos_of_pos_on
      (hφc.intervalIntegrable 0 1) (fun x _ => hφpos x) one_pos
    have hΨ0 : Ψ 0 = 0 := by simp [Ψ]
    simp only [a, hΨ0, sub_zero]
    rw [cohort_size]
    have := hD 0
    have := hφpos 0
    positivity

/-- Acemoglu, MS p. 371: per-capita assets `a(t) = A(t)/L(t)` satisfy
`ȧ = (r − (n − ν))a + w − c`, under the hypotheses of `blanchard_aggregate_assets_hasDerivAt`
and integrability of the cohort assets and consumption at `t`. -/
theorem blanchard_asset_law {n ν : ℝ} (hn : 0 < n) {r w : ℝ → ℝ} {a c : ℝ → ℝ → ℝ}
    (h0 : ∀ τ, a τ τ = 0)
    (hbud : ∀ τ s, τ ≤ s → HasDerivAt (fun x => a x τ) ((r s + ν) * a s τ - c s τ + w s) s)
    (hgc : ∀ τ, ContinuousOn (fun s => (r s * a s τ - c s τ + w s) * cohort_size n ν s τ)
      (Ici τ))
    (hF : ∀ t, Integrable (fun p : ℝ × ℝ => (Ioc p.1 t).indicator
      (fun s => (r s * a s p.1 - c s p.1 + w s) * cohort_size n ν s p.1) p.2) (volume.prod volume))
    (hG : Continuous fun s => ∫ τ in Iic s, (r s * a s τ - c s τ + w s) * cohort_size n ν s τ)
    (hGi : ∀ t, IntegrableOn
      (fun s => ∫ τ in Iic s, (r s * a s τ - c s τ + w s) * cohort_size n ν s τ) (Iic t))
    (t : ℝ) (hai : IntegrableOn (fun τ => a t τ * cohort_size n ν t τ) (Iic t))
    (hci : IntegrableOn (fun τ => c t τ * cohort_size n ν t τ) (Iic t)) :
    HasDerivAt (fun t => (∫ τ in Iic t, a t τ * cohort_size n ν t τ) / cohort_population n ν t)
      ((r t - (n - ν)) * ((∫ τ in Iic t, a t τ * cohort_size n ν t τ) / cohort_population n ν t)
        + w t - (∫ τ in Iic t, c t τ * cohort_size n ν t τ) / cohort_population n ν t) t := by
  have hd := (blanchard_aggregate_assets_hasDerivAt h0 hbud hgc hF hG hGi t).div
    (equation_9_39 n ν t).1 (Real.exp_pos _).ne'
  have hℓ := cohort_size_integrableOn hn ν t
  have hsplit : ∫ τ in Iic t, (r t * a t τ - c t τ + w t) * cohort_size n ν t τ =
      r t * (∫ τ in Iic t, a t τ * cohort_size n ν t τ) -
        (∫ τ in Iic t, c t τ * cohort_size n ν t τ) + w t * cohort_population n ν t := by
    have e : (fun τ => (r t * a t τ - c t τ + w t) * cohort_size n ν t τ) =
        fun τ => r t * (a t τ * cohort_size n ν t τ) - c t τ * cohort_size n ν t τ +
          w t * cohort_size n ν t τ := by
      funext τ; ring
    have i1 : IntegrableOn (fun τ => r t * (a t τ * cohort_size n ν t τ) -
        c t τ * cohort_size n ν t τ) (Iic t) := (hai.const_mul _).sub hci
    have i2 : IntegrableOn (fun τ => r t * (a t τ * cohort_size n ν t τ)) (Iic t) :=
      hai.const_mul _
    have i3 : IntegrableOn (fun τ => w t * cohort_size n ν t τ) (Iic t) := hℓ.const_mul _
    rw [e, integral_add i1 i3, integral_sub i2 hci, integral_const_mul, integral_const_mul,
      equation_9_40 hn]
  convert hd using 1
  rw [hsplit]
  have hL := (Real.exp_pos ((n - ν) * t)).ne'
  simp only [cohort_population] at hL ⊢
  field_simp
  ring

/-- Acemoglu, MS p. 371: with `a = k`, `r = f'(k) − δ` and `w = f(k) − kf'(k)` (9.42), the asset
law `ȧ = (r − (n − ν))a + w − c` is the capital accumulation equation (9.43). -/
theorem blanchard_asset_law_eq_9_43 (n ν δ k c fk f'k : ℝ) :
    (f'k - δ - (n - ν)) * k + (fk - k * f'k) - c = fk - (n - ν + δ) * k - c := by
  ring

/-- Acemoglu, (9.48), MS p. 371: differentiating (9.47) `c = (ρ + ν)(a + ω)`. -/
theorem equation_9_48 {ρ ν t adot ωdot : ℝ} {a ω c : ℝ → ℝ}
    (h947 : ∀ s, c s = (ρ + ν) * (a s + ω s)) (ha : HasDerivAt a adot t)
    (hω : HasDerivAt ω ωdot t) : HasDerivAt c ((ρ + ν) * (adot + ωdot)) t := by
  have h := (ha.add hω).const_mul (ρ + ν)
  have e : c = fun s => (ρ + ν) * (a s + ω s) := funext h947
  rw [e]
  exact h

/-- Acemoglu, (9.49), MS p. 371: with (9.47) `c = (ρ + ν)(k + ω)` at all dates, the capital
accumulation (9.43) `k̇ = f(k) − (n − ν + δ)k − c`, human wealth `ω̇ = (r + ν)ω − w` and factor
prices (9.42), aggregate consumption satisfies `ċ = (f'(k) − δ − ρ)c − (ρ + ν)nk`, so for `c ≠ 0`
`ċ/c = f'(k) − δ − ρ − (ρ + ν)n k/c`. -/
theorem equation_9_49 {ρ ν n δ t : ℝ} {f f' k ω c : ℝ → ℝ}
    (h947 : ∀ s, c s = (ρ + ν) * (k s + ω s))
    (h943 : HasDerivAt k (f (k t) - (n - ν + δ) * k t - c t) t)
    (hω : HasDerivAt ω ((f' (k t) - δ + ν) * ω t - (f (k t) - k t * f' (k t))) t) :
    HasDerivAt c ((f' (k t) - δ - ρ) * c t - (ρ + ν) * n * k t) t ∧
      (c t ≠ 0 → (f' (k t) - δ - ρ) * c t - (ρ + ν) * n * k t =
        c t * (f' (k t) - δ - ρ - (ρ + ν) * n * (k t / c t))) := by
  refine ⟨?_, fun hc => by field_simp⟩
  convert equation_9_48 h947 h943 hω using 1
  rw [h947 t]
  ring

end Aggregation

end Acemoglu.OverlappingGenerations
