/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOverlappingGenerations.BlanchardAggregation
import AcemogluOverlappingGenerations.BlanchardExamples

/-! # Declining labour income: (9.52)–(9.53), Exercises 9.28 and 9.30 (Acemoglu §9.8)

Acemoglu, MS pp. 373–374 and Exercises 9.28, 9.30, MS p. 380. Labour efficiency declines at the
rate `ζ` with age: a member of cohort `τ` earns `e^{−ζ(t−τ)} w(t)`.

* `equation_9_52`: `ω(t | τ) = e^{−ζ(t−τ)} Ω(t)`, `Ω(t) = ∫_t^∞ e^{−∫_t^s (r+ν+ζ)} w(s) ds`, so
  `Ω̇ = (r + ν + ζ)Ω − w` (`blanchard_Omega_hasDerivAt`).
* `blanchard_effective_labour`: effective labour per head is `∫ e^{−ζ(t−τ)}L(t|τ)dτ / L(t) =
  n/(n + ζ)`. In units of effective labour, `k` follows (9.43).
* `equation_9_53` (corrected sign): `ċ = (f'(k) − δ − ρ + ζ)c − (ρ + ν)(n + ζ)k`;
  `equation_9_53_printed_false`: the printed `−ζ` contradicts the derived law, and
  `equation_9_53_printed_below_mgr`: with the printed sign every steady state has `k* < k_mgr`,
  contradicting the text's claim that `k*` can exceed `k_mgr`.
* `exercise_9_28_2`: if `f(k_gold)/k_gold − (n − ν + δ) > ρ + ν`, then for all large `ζ` a steady
  state with `k*, c* > 0` exists and every such steady state has `k* > k_gold`;
  `exercise_9_28_2_instance`: this holds in a square-root economy with `ρ ≥ n − ν`, where without
  the decline (`ζ = 0`) there is no overaccumulation (`blanchard_below_kgold`).
* `exercise_9_30_1`: with `n = 0` (no births) the model of §9.8 has no cohorts
  (`exercise_9_30_no_births`, conflicting with `n > ν`); all agents are alike, consumption per
  effective unit grows at `r − ρ + ζ`, the steady state has `f'(k*) = ρ + δ − ζ` while the golden
  rule (effective labour shrinking at `ν + ζ`) is `f'(k_gold) = δ − ν − ζ`; hence `k* < k_gold`.
* `exercise_9_30_2`: `n > 0`, `ν = 0`: overaccumulation for large `ζ` under
  `f(k_gold)/k_gold − (n + δ) > ρ`; `exercise_9_30_2_converse`: if instead this is `≤ ρ`, no `ζ`
  gives `k* ≥ k_gold`; `exercise_9_30_2_printed_false`: the unconditional claim is false.
-/

namespace Acemoglu.OverlappingGenerations

open MeasureTheory Filter Topology Set

section DecliningLabour

/-- Acemoglu, (9.52), MS p. 374 (corrected exponent): human wealth of cohort `τ` with labour
efficiency `e^{−ζ(s−τ)}`. -/
noncomputable def blanchard_humanWealthCohort (r : ℝ → ℝ) (ν ζ τ : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ioi t, blanchard_discount r ν t s * (Real.exp (-ζ * (s - τ)) * w s)

/-- Acemoglu, (9.52), MS p. 374: `ω(t | τ) = e^{−ζ(t−τ)} Ω(t)`, where
`Ω(t) = ∫_t^∞ e^{−∫_t^s (r + ν + ζ)} w(s) ds` is human wealth at the annuity rate `r + ζ + ν`. -/
theorem equation_9_52 {r w : ℝ → ℝ} (hr : Continuous r) (ν ζ τ t : ℝ) :
    blanchard_humanWealthCohort r ν ζ τ w t =
      Real.exp (-ζ * (t - τ)) * blanchard_humanWealth (fun u => r u + ζ) ν w t := by
  simp only [blanchard_humanWealthCohort, blanchard_humanWealth]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  have hrc : Continuous fun u => r u + ν := hr.add continuous_const
  have hi : ∫ u in t..s, (r u + ζ + ν) = (∫ u in t..s, (r u + ν)) + ζ * (s - t) := by
    have e : (fun u => r u + ζ + ν) = fun u => (r u + ν) + ζ := by funext u; ring
    rw [e, intervalIntegral.integral_add (hrc.intervalIntegrable t s) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  simp only [blanchard_discount]
  rw [hi]
  have e2 : Real.exp (-∫ u in t..s, (r u + ν)) * Real.exp (-ζ * (s - τ)) =
      Real.exp (-ζ * (t - τ)) * Real.exp (-((∫ u in t..s, (r u + ν)) + ζ * (s - t))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [← mul_assoc, e2]
  ring

/-- Acemoglu, MS p. 374: `Ω̇ = (r + ν + ζ)Ω − w` (from `blanchard_humanWealth_hasDerivAt` at the
rate `r + ζ`). -/
theorem blanchard_Omega_hasDerivAt {ν ζ : ℝ} {r w : ℝ → ℝ} (hr : Continuous r)
    (hw : Continuous w)
    (hint : ∀ b, IntegrableOn (fun s => blanchard_discount (fun u => r u + ζ) ν 0 s * w s)
      (Ioi b)) (t : ℝ) :
    HasDerivAt (blanchard_humanWealth (fun u => r u + ζ) ν w)
      ((r t + ν + ζ) * blanchard_humanWealth (fun u => r u + ζ) ν w t - w t) t := by
  have h := blanchard_humanWealth_hasDerivAt (r := fun u => r u + ζ)
    (hr.add continuous_const) hw hint t
  convert h using 2
  ring

/-- Acemoglu, MS pp. 373–374: effective labour per head,
`∫_{−∞}^t e^{−ζ(t−τ)} L(t | τ) dτ = n/(n + ζ) · L(t)` (`n + ζ > 0`). -/
theorem blanchard_effective_labour {n ν ζ : ℝ} (hnζ : 0 < n + ζ) (t : ℝ) :
    ∫ τ in Iic t, Real.exp (-ζ * (t - τ)) * cohort_size n ν t τ =
      n / (n + ζ) * cohort_population n ν t := by
  have h : ∀ τ, Real.exp (-ζ * (t - τ)) * cohort_size n ν t τ =
      n * Real.exp (-(ν + ζ) * t) * Real.exp ((n + ζ) * τ) := by
    intro τ
    rw [cohort_size_eq]
    have : Real.exp (-ζ * (t - τ)) * (n * Real.exp (-ν * t) * Real.exp (n * τ)) =
        n * (Real.exp (-ζ * (t - τ)) * Real.exp (-ν * t) * Real.exp (n * τ)) := by ring
    rw [this, ← Real.exp_add, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    ring_nf
  simp_rw [h]
  rw [integral_const_mul, integral_exp_mul_Iic hnζ, cohort_population]
  have e : (n - ν) * t = -(ν + ζ) * t + (n + ζ) * t := by ring
  rw [e, Real.exp_add]
  field_simp

/-- Acemoglu, (9.53) corrected, MS p. 374. In units of effective labour, with (9.47)
`c = (ρ + ν)(k + Ω)` at all dates, (9.43) and `Ω̇ = (r + ν + ζ)Ω − w`, factor prices (9.42):
`ċ = (f'(k) − δ − ρ + ζ)c − (ρ + ν)(n + ζ)k`. -/
theorem equation_9_53 {ρ ν n δ ζ t : ℝ} {f f' k Ω c : ℝ → ℝ}
    (h947 : ∀ s, c s = (ρ + ν) * (k s + Ω s))
    (h943 : HasDerivAt k (f (k t) - (n - ν + δ) * k t - c t) t)
    (hΩ : HasDerivAt Ω ((f' (k t) - δ + ν + ζ) * Ω t - (f (k t) - k t * f' (k t))) t) :
    HasDerivAt c ((f' (k t) - δ - ρ + ζ) * c t - (ρ + ν) * (n + ζ) * k t) t := by
  convert equation_9_48 h947 h943 hΩ using 1
  rw [h947 t]
  ring

/-- Acemoglu, (9.53) as printed, MS p. 374, is false: along any path satisfying the hypotheses of
`equation_9_53` with `ζ > 0` and `c(t) > 0`, consumption does not follow the printed
`ċ = (f'(k) − δ − ρ − ζ)c − (ρ + ν)(n + ζ)k`. -/
theorem equation_9_53_printed_false {ρ ν n δ ζ t : ℝ} {f f' k Ω c : ℝ → ℝ} (hζ : 0 < ζ)
    (h947 : ∀ s, c s = (ρ + ν) * (k s + Ω s))
    (h943 : HasDerivAt k (f (k t) - (n - ν + δ) * k t - c t) t)
    (hΩ : HasDerivAt Ω ((f' (k t) - δ + ν + ζ) * Ω t - (f (k t) - k t * f' (k t))) t)
    (hc : 0 < c t) :
    ¬ HasDerivAt c ((f' (k t) - δ - ρ - ζ) * c t - (ρ + ν) * (n + ζ) * k t) t := by
  intro h
  have := (equation_9_53 h947 h943 hΩ).unique h
  nlinarith

/-- Non-vacuity of `equation_9_53_printed_false`: linear paths through `k = Ω = 1` at `t = 0` in
the square-root economy (`ρ = ν = 1/100`, `n = 1/20`, `δ = 1/10`, `ζ = 1`) satisfy its
hypotheses, with `c(0) = 1/50 > 0`. -/
theorem equation_9_53_printed_false_instance :
    let T := blanchard_sqrtTechnology
    let ρ : ℝ := 1 / 100
    let ν : ℝ := 1 / 100
    let n : ℝ := 1 / 20
    let δ : ℝ := 1 / 10
    let ζ : ℝ := 1
    let vk : ℝ := T.f 1 - (n - ν + δ) * 1 - (ρ + ν) * (1 + 1)
    let vΩ : ℝ := (T.df 1 - δ + ν + ζ) * 1 - (T.f 1 - 1 * T.df 1)
    let k : ℝ → ℝ := fun s => 1 + vk * s
    let Ω : ℝ → ℝ := fun s => 1 + vΩ * s
    let c : ℝ → ℝ := fun s => (ρ + ν) * (k s + Ω s)
    (∀ s, c s = (ρ + ν) * (k s + Ω s)) ∧
      HasDerivAt k (T.f (k 0) - (n - ν + δ) * k 0 - c 0) 0 ∧
      HasDerivAt Ω ((T.df (k 0) - δ + ν + ζ) * Ω 0 - (T.f (k 0) - k 0 * T.df (k 0))) 0 ∧
      0 < c 0 := by
  intro T ρ ν n δ ζ vk vΩ k Ω c
  have hk : HasDerivAt k vk 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).const_mul vk).const_add 1 using 1; ring
  have hΩ : HasDerivAt Ω vΩ 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).const_mul vΩ).const_add 1 using 1; ring
  refine ⟨fun _ => rfl, ?_, ?_, ?_⟩
  · convert hk using 1
    simp [k, c, Ω, vk]
  · convert hΩ using 1
    simp [k, Ω, vΩ]
  · simp only [c, k, Ω, ρ, ν]
    norm_num

/-- Acemoglu, MS p. 374, consequence of the printed sign: a steady state of (9.43) and the
printed (9.53), `(f'(k) − δ − ρ − ζ)c = (ρ + ν)(n + ζ)k` with `k, c > 0`, `ζ ≥ 0`, has
`f'(k) > ρ + δ + ζ ≥ ρ + δ`, i.e. `k < k_mgr`: the printed equation cannot deliver the text's
`k* > k_mgr`. -/
theorem equation_9_53_printed_below_mgr (T : BlanchardTechnology) {ρ ν n δ ζ k c kmgr : ℝ}
    (hρ : 0 < ρ) (hν : 0 ≤ ν) (hn : 0 < n) (hζ : 0 ≤ ζ) (hk : 0 < k) (hc : 0 < c)
    (hkmgr : 0 < kmgr) (hmgr : T.df kmgr = ρ + δ)
    (hss : (T.df k - δ - ρ - ζ) * c - (ρ + ν) * (n + ζ) * k = 0) : k < kmgr := by
  have hA : 0 < (ρ + ν) * (n + ζ) * k := mul_pos (mul_pos (by linarith) (by linarith)) hk
  have hdk : ρ + δ < T.df k := by
    by_contra hcon
    push Not at hcon
    have : (T.df k - δ - ρ - ζ) * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hc.le
    linarith
  by_contra hcon
  push Not at hcon
  rcases hcon.eq_or_lt with h | h
  · rw [← h, hmgr] at hdk; exact lt_irrefl _ hdk
  · have := T.df_anti hkmgr hk h
    linarith

/-- The corrected steady state with declining labour income, divided by `k`. -/
theorem blanchard_zeta_steady_iff {ρ ν n δ ζ k c fk dfk : ℝ} (hk : 0 < k)
    (h943 : fk - (n - ν + δ) * k - c = 0) :
    (dfk - δ - ρ + ζ) * c - (ρ + ν) * (n + ζ) * k = 0 ↔
      (dfk - δ - ρ + ζ) * (fk / k - (n - ν + δ)) = (ρ + ν) * (n + ζ) := by
  have hc : c = k * (fk / k - (n - ν + δ)) := by
    field_simp; linarith
  rw [hc]
  constructor
  · intro h
    have : k * ((dfk - δ - ρ + ζ) * (fk / k - (n - ν + δ)) - (ρ + ν) * (n + ζ)) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hk.ne'
    · linarith
  · intro h
    linear_combination k * h

/-- Acemoglu, Exercise 9.28 (2), MS p. 380, in the form that holds: let `f'(k_gold) = n − ν + δ`
and suppose the golden-rule wage–capital ratio `f(k_gold)/k_gold − (n − ν + δ)` exceeds `ρ + ν`.
Then there is `ζ₀` such that for every `ζ ≥ ζ₀` the corrected system (9.43), (9.53) has a steady
state with `k*, c* > 0`, and every such steady state has `k* > k_gold` (overaccumulation). -/
theorem exercise_9_28_2 (T : BlanchardTechnology) {ρ ν n δ kgold : ℝ} (hρ : 0 < ρ)
    (hν : 0 ≤ ν) (hn : ν < n) (hδ : 0 ≤ δ) (hkgold : 0 < kgold)
    (hgold : T.df kgold = n - ν + δ) (hgap : ρ + ν < T.f kgold / kgold - (n - ν + δ)) :
    ∃ ζ₀, 0 < ζ₀ ∧ ∀ ζ, ζ₀ ≤ ζ →
      (∃ k c, 0 < k ∧ 0 < c ∧ T.f k - (n - ν + δ) * k - c = 0 ∧
        (T.df k - δ - ρ + ζ) * c - (ρ + ν) * (n + ζ) * k = 0) ∧
      ∀ k c, 0 < k → 0 < c → T.f k - (n - ν + δ) * k - c = 0 →
        (T.df k - δ - ρ + ζ) * c - (ρ + ν) * (n + ζ) * k = 0 → kgold < k := by
  set m := n - ν + δ with hmdef
  set d := δ + ρ with hddef
  set G := T.f kgold / kgold - m with hGdef
  set B := (ρ + ν) * n with hBdef
  have hG : 0 < G := by linarith
  have hB : 0 ≤ B := mul_nonneg (by linarith) (by linarith)
  set X := (B - (m - d) * G) / (G - (ρ + ν)) with hXdef
  set ζ₀ := max (max (d - m) X) 0 + 1 with hζ₀
  have hζ₀1 : d - m + 1 ≤ ζ₀ := by
    simp only [hζ₀]; linarith [le_max_left (d - m) X, le_max_left (max (d - m) X) 0]
  have hζ₀2 : X + 1 ≤ ζ₀ := by
    simp only [hζ₀]; linarith [le_max_right (d - m) X, le_max_left (max (d - m) X) 0]
  have hζ₀pos : 0 < ζ₀ := by
    simp only [hζ₀]; linarith [le_max_right (max (d - m) X) 0]
  -- the key inequality at `k_gold` for `ζ ≥ ζ₀`
  have hkey : ∀ ζ, ζ₀ ≤ ζ → (ρ + ν) * (n + ζ) < (m - d + ζ) * G := by
    intro ζ hζ
    have h1 : X < ζ := by linarith
    rw [div_lt_iff₀ (by linarith)] at h1
    simp only [hBdef] at h1
    nlinarith
  refine ⟨ζ₀, hζ₀pos, fun ζ hζ => ⟨?_, ?_⟩⟩
  · -- existence: intermediate value theorem on `[k_gold, k̄]`, `f(k̄)/k̄ = m`
    have hm : 0 < m := by simp only [hmdef]; linarith
    obtain ⟨kb, hkb, hkbg⟩ := ((T.avg_top.eventually (gt_mem_nhds hm)).and
      (eventually_gt_atTop kgold)).exists
    have hsub : Icc kgold kb ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le hkgold hx.1
    have havgc : ContinuousOn (fun k => T.f k / k) (Icc kgold kb) :=
      ((blanchard_f_continuousOn T).mono hsub).div continuousOn_id fun x hx => (hsub hx).ne'
    obtain ⟨kbar, hkbar, hkbarm⟩ := intermediate_value_Icc' hkbg.le havgc
      ⟨hkb.le, by simp only [hGdef] at hG; linarith⟩
    simp only at hkbarm
    have hkbar0 : 0 < kbar := hsub hkbar
    set Ψ : ℝ → ℝ := fun k => (T.df k - δ - ρ + ζ) * (T.f k / k - m) - (ρ + ν) * (n + ζ)
      with hΨdef
    have hΨg : 0 < Ψ kgold := by
      simp only [hΨdef, hgold]
      have := hkey ζ hζ
      simp only [hGdef, hddef] at this
      linarith
    have hΨb : Ψ kbar < 0 := by
      simp only [hΨdef, hkbarm, sub_self, mul_zero, zero_sub, neg_neg_iff_pos]
      exact mul_pos (by linarith) (by linarith)
    have hkgb : kgold < kbar := by
      rcases hkbar.1.eq_or_lt with h | h
      · rw [← h] at hΨb; linarith
      · exact h
    have hsub' : Icc kgold kbar ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le hkgold hx.1
    have hΨc : ContinuousOn Ψ (Icc kgold kbar) :=
      ((((T.df_cont.mono hsub').sub continuousOn_const).sub continuousOn_const).add
        continuousOn_const).mul
        ((((blanchard_f_continuousOn T).mono hsub').div continuousOn_id
          fun x hx => (hsub' hx).ne').sub continuousOn_const) |>.sub continuousOn_const
    obtain ⟨k, hk, hk0⟩ := intermediate_value_Icc' hkgb.le hΨc ⟨hΨb.le, hΨg.le⟩
    have hk0' : 0 < k := hsub' hk
    have hkb' : k < kbar := by
      rcases hk.2.eq_or_lt with h | h
      · rw [h] at hk0; linarith
      · exact h
    have havg : m < T.f k / k := by
      rw [← hkbarm]; exact blanchard_avg_strictAnti T hk0' hkbar0 hkb'
    have h943 : T.f k - m * k - (T.f k - m * k) = 0 := by ring
    refine ⟨k, T.f k - m * k, hk0', ?_, h943, ?_⟩
    · have : 0 < k * (T.f k / k - m) := mul_pos hk0' (by linarith)
      have h2 : k * (T.f k / k) = T.f k := by field_simp
      rw [mul_sub, h2] at this
      linarith
    · rw [blanchard_zeta_steady_iff hk0' h943]
      simp only [hΨdef] at hk0
      linarith
  · intro k c hk hc h943 h953
    rw [blanchard_zeta_steady_iff hk h943] at h953
    by_contra hcon
    push Not at hcon
    have havg : G ≤ T.f k / k - m := by
      have := (blanchard_avg_strictAnti T).antitoneOn hk hkgold hcon
      simp only [hGdef]
      linarith
    have hdf : m ≤ T.df k := by
      rw [← hgold]; exact T.df_anti.antitoneOn hk hkgold hcon
    have hpos1 : 0 ≤ m - d + ζ := by linarith
    have hprod : (m - d + ζ) * G ≤ (T.df k - δ - ρ + ζ) * (T.f k / k - m) := by
      apply mul_le_mul _ havg hG.le (by linarith)
      simp only [hddef]; linarith
    have := hkey ζ hζ
    linarith

/-- Acemoglu, Exercise 9.28 (2), MS p. 380, non-vacuity: in the square-root economy with
`ρ = 1/20`, `ν = 1/100`, `n = 1/20`, `δ = 1/10` (so `ρ ≥ n − ν`, no overaccumulation at
`ζ = 0`), `k_gold = 625/49` and `f(k_gold)/k_gold − (n − ν + δ) = 7/50 > ρ + ν`. -/
theorem exercise_9_28_2_instance :
    blanchard_sqrtTechnology.df (625 / 49) = 1 / 20 - 1 / 100 + 1 / 10 ∧
      (1 / 20 : ℝ) + 1 / 100 <
        blanchard_sqrtTechnology.f (625 / 49) / (625 / 49) - (1 / 20 - 1 / 100 + 1 / 10) ∧
      (1 / 20 : ℝ) - 1 / 100 ≤ 1 / 20 := by
  simp only [blanchard_sqrtTechnology, blanchard_sqrt_625_49]
  norm_num

/-- Acemoglu, Exercise 9.30, MS p. 380: with `n = 0` there are no births, so the cohorts of (9.40)
vanish and their total is `0 ≠ L(t)`: `n = 0` is outside the model of §9.8 (which assumes
`n > ν`). -/
theorem exercise_9_30_no_births (ν t : ℝ) :
    (∀ τ, cohort_size 0 ν t τ = 0) ∧
      ∫ τ in Iic t, cohort_size 0 ν t τ ≠ cohort_population 0 ν t := by
  have h : ∀ τ, cohort_size 0 ν t τ = 0 := fun τ => by simp [cohort_size]
  refine ⟨h, ?_⟩
  simp_rw [h]
  rw [integral_zero, cohort_population]
  exact (Real.exp_pos _).ne

/-- Acemoglu, Exercise 9.30 (1), MS p. 380, under the consistent reading of `n = 0`: without births
all agents are alike (born at `0`, efficiency `e^{−ζt}`), so consumption per effective unit
`c̃ = e^{ζt}c` grows at `r − ρ + ζ` (from the Euler equation (9.44)); a steady state has
`f'(k*) = ρ + δ − ζ`; effective labour shrinks at `ν + ζ`, so the golden rule is
`f'(k_gold) = δ − ν − ζ`. Hence `k* < k_gold` for every `ζ`. -/
theorem exercise_9_30_1 (T : BlanchardTechnology) {ρ ν δ ζ t kstar kgold : ℝ} {r c : ℝ → ℝ}
    (hρ : 0 < ρ) (hν : 0 < ν) (heuler : HasDerivAt c ((r t - ρ) * c t) t)
    (hk : 0 < kstar) (hkg : 0 < kgold) (hstar : T.df kstar = ρ + δ - ζ)
    (hgold : T.df kgold = δ - ν - ζ) :
    HasDerivAt (fun s => Real.exp (ζ * s) * c s)
      ((r t - ρ + ζ) * (Real.exp (ζ * t) * c t)) t ∧ kstar < kgold := by
  refine ⟨?_, ?_⟩
  · have hE : HasDerivAt (fun s => Real.exp (ζ * s)) (Real.exp (ζ * t) * ζ) t := by
      simpa using ((hasDerivAt_id' t).const_mul ζ).exp
    convert hE.mul heuler using 1
    ring
  · by_contra hcon
    push Not at hcon
    have := T.df_anti.antitoneOn hkg hk hcon
    linarith

/-- Acemoglu, Exercise 9.30 (2), MS p. 380, in the form that holds: with `ν = 0` and `n > 0`, if
`f(k_gold)/k_gold − (n + δ) > ρ`, then for all large `ζ` there is a steady state, and every steady
state has `k* > k_gold`. A special case of `exercise_9_28_2`. -/
theorem exercise_9_30_2 (T : BlanchardTechnology) {ρ n δ kgold : ℝ} (hρ : 0 < ρ) (hn : 0 < n)
    (hδ : 0 ≤ δ) (hkgold : 0 < kgold) (hgold : T.df kgold = n - 0 + δ)
    (hgap : ρ + 0 < T.f kgold / kgold - (n - 0 + δ)) :
    ∃ ζ₀, 0 < ζ₀ ∧ ∀ ζ, ζ₀ ≤ ζ →
      (∃ k c, 0 < k ∧ 0 < c ∧ T.f k - (n - 0 + δ) * k - c = 0 ∧
        (T.df k - δ - ρ + ζ) * c - (ρ + 0) * (n + ζ) * k = 0) ∧
      ∀ k c, 0 < k → 0 < c → T.f k - (n - 0 + δ) * k - c = 0 →
        (T.df k - δ - ρ + ζ) * c - (ρ + 0) * (n + ζ) * k = 0 → kgold < k :=
  exercise_9_28_2 T hρ le_rfl hn hδ hkgold hgold hgap

/-- Acemoglu, Exercise 9.30 (2), MS p. 380, the converse: with `ν = 0`, `n > 0`, if
`f(k_gold)/k_gold − (n + δ) ≤ ρ`, then for every `ζ ≥ 0` every steady state has `k* < k_gold`. -/
theorem exercise_9_30_2_converse (T : BlanchardTechnology) {ρ n δ ζ kgold k c : ℝ}
    (hρ : 0 < ρ) (hn : 0 < n) (hζ : 0 ≤ ζ) (hkgold : 0 < kgold)
    (hgold : T.df kgold = n + δ) (hgap : T.f kgold / kgold - (n + δ) ≤ ρ) (hk : 0 < k)
    (hc : 0 < c) (h943 : T.f k - (n - 0 + δ) * k - c = 0)
    (h953 : (T.df k - δ - ρ + ζ) * c - (ρ + 0) * (n + ζ) * k = 0) : k < kgold := by
  rw [blanchard_zeta_steady_iff hk h943] at h953
  have hc' : c = k * (T.f k / k - (n - 0 + δ)) := by field_simp; linarith
  have hpos2 : 0 < T.f k / k - (n - 0 + δ) := by
    rw [hc'] at hc; exact pos_of_mul_pos_right hc hk.le
  have hpos1 : 0 < T.df k - δ - ρ + ζ := by
    have : 0 < (ρ + 0) * (n + ζ) := mul_pos (by linarith) (by linarith)
    rw [← h953] at this
    exact pos_of_mul_pos_left this hpos2.le
  by_contra hcon
  push Not at hcon
  have havg : T.f k / k ≤ T.f kgold / kgold :=
    (blanchard_avg_strictAnti T).antitoneOn hkgold hk hcon
  have hdf : T.df k ≤ n + δ := by rw [← hgold]; exact T.df_anti.antitoneOn hkgold hk hcon
  have h1 : (T.df k - δ - ρ + ζ) * (T.f k / k - (n - 0 + δ)) ≤ (n - ρ + ζ) * ρ := by
    apply mul_le_mul (by linarith) (by linarith) hpos2.le (by linarith)
  nlinarith

/-- Acemoglu, Exercise 9.30 (2), MS p. 380, as printed ("there exists `ζ > 0` sufficiently high
such that if `n > 0` and `ν = 0`, `k* > k_gold`") is false for some economies: in the square-root
economy with `ρ = 1/5`, `n = δ = 1/20` (`k_gold = 25`, `f(k_gold)/k_gold − (n + δ) = 1/10 ≤ ρ`) no
`ζ > 0` gives a steady state with `k* > k_gold`. -/
theorem exercise_9_30_2_printed_false :
    ¬ ∀ (T : BlanchardTechnology) (ρ n δ kgold : ℝ), 0 < ρ → 0 < n → 0 ≤ δ → 0 < kgold →
      T.df kgold = n + δ → ∃ ζ, 0 < ζ ∧ ∃ k c, 0 < k ∧ 0 < c ∧
        T.f k - (n - 0 + δ) * k - c = 0 ∧
        (T.df k - δ - ρ + ζ) * c - (ρ + 0) * (n + ζ) * k = 0 ∧ kgold < k := by
  intro h
  have h25 : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hg : blanchard_sqrtTechnology.df 25 = 1 / 20 + 1 / 20 := by
    simp only [blanchard_sqrtTechnology, h25]; norm_num
  obtain ⟨ζ, hζ, k, c, hk, hc, h1, h2, hlt⟩ :=
    h blanchard_sqrtTechnology (1 / 5) (1 / 20) (1 / 20) 25 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hg
  have hgap : blanchard_sqrtTechnology.f 25 / 25 - (1 / 20 + 1 / 20) ≤ 1 / 5 := by
    simp only [blanchard_sqrtTechnology, h25]; norm_num
  have := exercise_9_30_2_converse blanchard_sqrtTechnology (by norm_num) (by norm_num) hζ.le
    (by norm_num) hg hgap hk hc h1 h2
  linarith

end DecliningLabour

end Acemoglu.OverlappingGenerations
