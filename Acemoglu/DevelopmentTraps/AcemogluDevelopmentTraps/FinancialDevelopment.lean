/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib
import DiscreteTime.SolowSwanDynamics

/-!
# Financial development (Acemoglu §21.1, Exercises 21.1–21.2)

Acemoglu, *Introduction to Modern Economic Growth*, §21.1, MS pp. 851–857, and Exercises 21.1–21.2
(MS p. 916). Two-period OLG with log utility, wage `w(K) = (1 − α)K^α` (21.2), a safe saving
technology with return `q` and a risky one with mean `Q > q` whose idiosyncratic risk can be pooled
only by paying a fixed monitoring cost `ξ`. The labour-endowment distribution `G` is a probability
measure `μ` on `ℝ` with mean `1`.

* (21.3): joining the financial market is optimal iff earnings `W ≥ W* = ξ/(1 − (q/Q)^{β/(1+β)})`
  (`equation_21_3`); the value gap does not depend on `R(t+1)` (`section_21_1_threshold_indep_R`);
  `ξ < W*` (`finDev_threshold_gt`).
* (21.4): the participation fraction is `1 − G(W*/w(K))` (`equation_21_4`), nondecreasing in `K`
  (`section_21_1_participation_mono`) and nonincreasing in `ξ`
  (`section_21_1_participation_anti_xi`,
  point (2)).
* (21.5): the law of motion in the book's split-integral form (`equation_21_5`); `K(t+1)` is
  strictly
  increasing in `K(t)` (`section_21_1_next_strictMono`, Exercise 21.2(1) first half). The book's
  threshold `W*/q(1−α)K^α` on p. 855 has a stray `q` (`section_21_1_cutoff_printed_false`).
* Point (5): once `l̲ ≥ W*/w(K)` everybody participates (`section_21_1_full_participation`).
* Exercise 21.2: capital grows for all small `K` (`exercise_21_2_1`); the printed "grows when
  `K(t) > K̄`" is false (`exercise_21_2_1_printed_false`); two steady states can coexist
  (`exercise_21_2_2`); a sufficient condition for a unique steady state and the correct direction of
  the dynamics (`exercise_21_2_3`); the printed direction "grows whenever `K(t) > K*`" is false
  (`exercise_21_2_3_printed_false`).
* Exercise 21.1 (partial): with a two-point risky return (zero with probability `p`) an
  autarkic saver who may split her portfolio holds the interior share `θ*`
  (`exercise_21_1_optimal_share`), her certainty-equivalent return lies in `(q, Q)`
  (`exercise_21_1_certainty_equivalent`), and the threshold rule (21.3) carries over with `q`
  replaced by that return, at a strictly higher threshold (`exercise_21_1`).
-/

namespace Acemoglu.DevelopmentTraps

open MeasureTheory Set Filter Topology

section FinancialDevelopment

/-- Acemoglu, (21.2), MS p. 854: the competitive wage `w = (1 − α)K^α` (labour supply `1`). -/
noncomputable def finDev_wage (α K : ℝ) : ℝ := (1 - α) * K ^ α

/-- Acemoglu, §21.1, MS p. 854: the value `V^N` of not joining the financial market, with
earnings `W`, next-period rental rate `R` and safe return `q`. -/
noncomputable def finDev_valueN (β R q W : ℝ) : ℝ :=
  Real.log (W / (1 + β)) + β * Real.log (β * R * q * W / (1 + β))

/-- Acemoglu, §21.1, MS p. 854: the value `V^F` of joining the financial market at cost `ξ`, which
pools idiosyncratic risk and earns the mean return `Q`. -/
noncomputable def finDev_valueF (β R Q ξ W : ℝ) : ℝ :=
  Real.log ((W - ξ) / (1 + β)) + β * Real.log (β * R * Q * (W - ξ) / (1 + β))

/-- Acemoglu, (21.3), MS p. 854: the participation threshold `W* = ξ/(1 − (q/Q)^{β/(1+β)})`. -/
noncomputable def finDev_threshold (β q Q ξ : ℝ) : ℝ := ξ / (1 - (q / Q) ^ (β / (1 + β)))

theorem finDev_ratio_bounds {β q Q : ℝ} (hβ : 0 < β) (hq : 0 < q) (hqQ : q < Q) :
    0 < (q / Q) ^ (β / (1 + β)) ∧ (q / Q) ^ (β / (1 + β)) < 1 ∧
      q / Q ≤ (q / Q) ^ (β / (1 + β)) := by
  have hQ : 0 < Q := hq.trans hqQ
  have h0 : 0 < q / Q := div_pos hq hQ
  have h1 : q / Q < 1 := (div_lt_one hQ).mpr hqQ
  have hb : 0 < β / (1 + β) := div_pos hβ (by linarith)
  have hb1 : β / (1 + β) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  refine ⟨Real.rpow_pos_of_pos h0 _, Real.rpow_lt_one h0.le h1 hb, ?_⟩
  have := Real.rpow_le_rpow_of_exponent_ge h0 h1.le hb1
  rwa [Real.rpow_one] at this

theorem finDev_threshold_pos {β q Q ξ : ℝ} (hβ : 0 < β) (hq : 0 < q) (hqQ : q < Q)
    (hξ : 0 < ξ) : 0 < finDev_threshold β q Q ξ := by
  obtain ⟨_, h1, _⟩ := finDev_ratio_bounds hβ hq hqQ
  exact div_pos hξ (by linarith)

/-- Acemoglu, (21.3), MS p. 854: `W* > ξ`, so whoever clears the threshold can pay the cost. -/
theorem finDev_threshold_gt {β q Q ξ : ℝ} (hβ : 0 < β) (hq : 0 < q) (hqQ : q < Q)
    (hξ : 0 < ξ) : ξ < finDev_threshold β q Q ξ := by
  obtain ⟨h0, h1, _⟩ := finDev_ratio_bounds hβ hq hqQ
  unfold finDev_threshold
  rw [lt_div_iff₀ (by linarith)]
  nlinarith

/-- The defining identity `W* − ξ = W* (q/Q)^{β/(1+β)}`. -/
theorem finDev_threshold_sub {β q Q ξ : ℝ} (hβ : 0 < β) (hq : 0 < q) (hqQ : q < Q) :
    finDev_threshold β q Q ξ - ξ = finDev_threshold β q Q ξ * (q / Q) ^ (β / (1 + β)) := by
  obtain ⟨_, h1, _⟩ := finDev_ratio_bounds hβ hq hqQ
  unfold finDev_threshold
  field_simp [show (1 - (q / Q) ^ (β / (1 + β))) ≠ 0 by linarith]
  ring

/-- At the threshold the risky pooled return beats the safe one: `q W* ≤ Q (W* − ξ)`. -/
theorem finDev_threshold_join {β q Q ξ : ℝ} (hβ : 0 < β) (hq : 0 < q) (hqQ : q < Q)
    (hξ : 0 < ξ) : q * finDev_threshold β q Q ξ ≤ Q * (finDev_threshold β q Q ξ - ξ) := by
  have hQ : 0 < Q := hq.trans hqQ
  obtain ⟨_, _, h2⟩ := finDev_ratio_bounds hβ hq hqQ
  have hT := finDev_threshold_pos hβ hq hqQ hξ
  rw [finDev_threshold_sub hβ hq hqQ]
  have : q ≤ Q * (q / Q) ^ (β / (1 + β)) := by
    have := mul_le_mul_of_nonneg_left h2 hQ.le
    rwa [mul_div_cancel₀ _ hQ.ne'] at this
  nlinarith

/-- The value gap `V^F − V^N = (1+β)(log((W−ξ)/W) − log (q/Q)^{β/(1+β)})`; it does not involve
the rental rate `R`. -/
theorem finDev_value_diff {β R q Q ξ W : ℝ} (hβ : 0 < β) (hR : 0 < R) (hq : 0 < q)
    (hqQ : q < Q) (hξW : ξ < W) (hξ : 0 < ξ) :
    finDev_valueF β R Q ξ W - finDev_valueN β R q W =
      (1 + β) * (Real.log ((W - ξ) / W) - Real.log ((q / Q) ^ (β / (1 + β)))) := by
  have hQ : 0 < Q := hq.trans hqQ
  have hW : 0 < W := hξ.trans hξW
  have hWξ : 0 < W - ξ := by linarith
  have h1β : 0 < 1 + β := by linarith
  unfold finDev_valueF finDev_valueN
  rw [Real.log_rpow (div_pos hq hQ), Real.log_div hWξ.ne' hW.ne', Real.log_div hq.ne' hQ.ne',
    Real.log_div hWξ.ne' h1β.ne', Real.log_div hW.ne' h1β.ne',
    Real.log_div (by positivity) h1β.ne', Real.log_div (by positivity) h1β.ne',
    Real.log_mul (by positivity) hWξ.ne', Real.log_mul (by positivity) hW.ne',
    Real.log_mul (by positivity) hQ.ne', Real.log_mul (by positivity) hq.ne',
    Real.log_mul hβ.ne' hR.ne']
  field_simp
  ring

/-- Acemoglu, (21.3), MS p. 854: with log utility, an individual with earnings `W > ξ` weakly
prefers joining the financial market iff `W ≥ W*`. -/
theorem equation_21_3 {β R q Q ξ W : ℝ} (hβ : 0 < β) (hR : 0 < R) (hq : 0 < q) (hqQ : q < Q)
    (hξ : 0 < ξ) (hξW : ξ < W) :
    finDev_valueN β R q W ≤ finDev_valueF β R Q ξ W ↔ finDev_threshold β q Q ξ ≤ W := by
  have hW : 0 < W := hξ.trans hξW
  obtain ⟨h0, h1, _⟩ := finDev_ratio_bounds hβ hq hqQ
  have hd := finDev_value_diff hβ hR hq hqQ hξW hξ
  have h1β : 0 < 1 + β := by linarith
  rw [← sub_nonneg, hd, mul_nonneg_iff_of_pos_left h1β, sub_nonneg,
    Real.log_le_log_iff h0 (div_pos (by linarith) hW), le_div_iff₀ hW]
  unfold finDev_threshold
  rw [div_le_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- Acemoglu, §21.1, MS pp. 854–855: by log utility the threshold is independent of the rental rate
`R(t+1)`: the value gap is the same for every `R, R' > 0`. -/
theorem section_21_1_threshold_indep_R {β R R' q Q ξ W : ℝ} (hβ : 0 < β) (hR : 0 < R)
    (hR' : 0 < R') (hq : 0 < q) (hqQ : q < Q) (hξ : 0 < ξ) (hξW : ξ < W) :
    finDev_valueF β R Q ξ W - finDev_valueN β R q W =
      finDev_valueF β R' Q ξ W - finDev_valueN β R' q W := by
  rw [finDev_value_diff hβ hR hq hqQ hξW hξ, finDev_value_diff hβ hR' hq hqQ hξW hξ]

theorem finDev_wage_pos {α K : ℝ} (hα1 : α < 1) (hK : 0 < K) : 0 < finDev_wage α K :=
  mul_pos (by linarith) (Real.rpow_pos_of_pos hK α)

theorem finDev_wage_strictMono {α K₁ K₂ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hK₁ : 0 ≤ K₁)
    (h : K₁ < K₂) : finDev_wage α K₁ < finDev_wage α K₂ :=
  mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hK₁ h hα) (by linarith)

/-- Acemoglu, (21.4), MS p. 855: the fraction of individuals with `l ≥ W*/w(K)`, i.e. those who
join the financial market. -/
noncomputable def finDev_participation (μ : Measure ℝ) (α Wstar K : ℝ) : ℝ :=
  μ.real (Ici (Wstar / finDev_wage α K))

/-- Acemoglu, (21.4), MS p. 855: participation is `1 − G(W*/w(K))`, with `G(x) = μ(l < x)` (the
book's cdf, up to the mass of an atom at the threshold, where individuals are indifferent). -/
theorem equation_21_4 (μ : Measure ℝ) [IsProbabilityMeasure μ] (α Wstar K : ℝ) :
    finDev_participation μ α Wstar K = 1 - μ.real (Iio (Wstar / finDev_wage α K)) := by
  unfold finDev_participation
  rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]

/-- Acemoglu, §21.1 point (1), MS p. 855: participation in the financial market is nondecreasing
in the capital stock. -/
theorem section_21_1_participation_mono (μ : Measure ℝ) [IsFiniteMeasure μ] {α Wstar K₁ K₂ : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hW : 0 ≤ Wstar) (hK₁ : 0 < K₁) (h : K₁ ≤ K₂) :
    finDev_participation μ α Wstar K₁ ≤ finDev_participation μ α Wstar K₂ := by
  unfold finDev_participation
  apply measureReal_mono _ (measure_ne_top μ _)
  apply Ici_subset_Ici.mpr
  have hw₁ := finDev_wage_pos hα1 hK₁
  have hw : finDev_wage α K₁ ≤ finDev_wage α K₂ := by
    rcases h.lt_or_eq with h | h
    · exact (finDev_wage_strictMono hα hα1 hK₁.le h).le
    · rw [h]
  exact div_le_div_of_nonneg_left hW hw₁ hw

/-- Acemoglu, §21.1 point (2), MS p. 856: a higher monitoring cost `ξ` lowers participation. -/
theorem section_21_1_participation_anti_xi (μ : Measure ℝ) [IsFiniteMeasure μ]
    {α β q Q ξ₁ ξ₂ K : ℝ} (hα1 : α < 1) (hβ : 0 < β) (hq : 0 < q) (hqQ : q < Q)
    (hK : 0 < K) (h : ξ₁ ≤ ξ₂) :
    finDev_participation μ α (finDev_threshold β q Q ξ₂) K ≤
      finDev_participation μ α (finDev_threshold β q Q ξ₁) K := by
  unfold finDev_participation
  apply measureReal_mono _ (measure_ne_top μ _)
  apply Ici_subset_Ici.mpr
  obtain ⟨_, h1, _⟩ := finDev_ratio_bounds hβ hq hqQ
  apply div_le_div_of_nonneg_right _ (finDev_wage_pos hα1 hK).le
  exact div_le_div_of_nonneg_right h (by linarith)

/-- The gross return on an individual's earnings `W` given a participation threshold `T`: `Q(W − ξ)`
when joining (`W ≥ T`), `qW` otherwise. -/
noncomputable def finDev_return (q Q ξ T W : ℝ) : ℝ := if T ≤ W then Q * (W - ξ) else q * W

/-- The individual return rises at least at rate `q`: `q (W' − W) ≤ ρ(W') − ρ(W)`, provided joining
is (weakly) better than the safe asset at the threshold. -/
theorem finDev_return_sub_ge {q Q ξ T W W' : ℝ} (hqQ : q ≤ Q) (hT : q * T ≤ Q * (T - ξ))
    (hW : W ≤ W') : q * (W' - W) ≤ finDev_return q Q ξ T W' - finDev_return q Q ξ T W := by
  unfold finDev_return
  split_ifs with h1 h2 h2
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left (show T ≤ W' by linarith) (sub_nonneg.mpr hqQ)]
  · linarith
  · linarith

theorem finDev_return_le {q Q ξ T W : ℝ} (hqQ : q ≤ Q) (hξ : 0 ≤ ξ) (hQ : 0 ≤ Q) (hW : 0 ≤ W) :
    finDev_return q Q ξ T W ≤ Q * W := by
  unfold finDev_return
  split_ifs
  · nlinarith
  · nlinarith

theorem finDev_return_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] {q Q ξ T c : ℝ}
    (hq : 0 ≤ q) (hQ : 0 ≤ Q) (hint : Integrable (fun l : ℝ => l) μ) :
    Integrable (fun l => finDev_return q Q ξ T (c * l)) μ := by
  have hmeas : Measurable (fun l : ℝ => finDev_return q Q ξ T (c * l)) := by
    unfold finDev_return
    refine Measurable.ite ?_ (by fun_prop) (by fun_prop)
    exact measurableSet_le measurable_const (by fun_prop)
  have hg : Integrable (fun l : ℝ => (Q + q) * |c * l| + Q * |ξ|) μ :=
    ((hint.const_mul c).abs.const_mul _).add (integrable_const _)
  refine hg.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun l => ?_)
  rw [Real.norm_eq_abs]
  have h1 := abs_nonneg (c * l)
  have h2 := abs_nonneg ξ
  unfold finDev_return
  split_ifs
  · rw [abs_mul, abs_of_nonneg hQ]
    have := abs_sub (c * l) ξ
    nlinarith
  · rw [abs_mul, abs_of_nonneg hq]
    nlinarith

/-- Acemoglu, (21.5), MS p. 855: next period's capital stock, `K(t+1) = (β/(1+β)) ∫ ρ(w(K) l) dG(l)`
with the participation threshold `W*`. -/
noncomputable def finDev_next (μ : Measure ℝ) (α β q Q ξ K : ℝ) : ℝ :=
  β / (1 + β) * ∫ l, finDev_return q Q ξ (finDev_threshold β q Q ξ) (finDev_wage α K * l) ∂μ

/-- Acemoglu, (21.5), MS p. 855, in the book's form: those with `l < W*/w(K)` save at `q`, the rest
pay `ξ` and earn `Q`. -/
theorem equation_21_5 (μ : Measure ℝ) [IsFiniteMeasure μ] {α β q Q ξ K : ℝ} (hα1 : α < 1)
    (hq : 0 ≤ q) (hQ : 0 ≤ Q) (hK : 0 < K) (hint : Integrable (fun l : ℝ => l) μ) :
    finDev_next μ α β q Q ξ K = β / (1 + β) *
      (q * ((∫ l in Iio (finDev_threshold β q Q ξ / finDev_wage α K), l ∂μ) * finDev_wage α K) +
        Q * ∫ l in Ici (finDev_threshold β q Q ξ / finDev_wage α K),
          (finDev_wage α K * l - ξ) ∂μ) := by
  set w := finDev_wage α K
  set T := finDev_threshold β q Q ξ
  have hw : 0 < w := finDev_wage_pos hα1 hK
  unfold finDev_next
  rw [← integral_add_compl (measurableSet_Ici (a := T / w))
    (finDev_return_integrable μ hq hQ hint (T := T) (ξ := ξ) (c := w)), compl_Ici]
  rw [setIntegral_congr_fun measurableSet_Ici (g := fun l => Q * (w * l - ξ)),
    setIntegral_congr_fun measurableSet_Iio (g := fun l => q * (l * w)),
    integral_const_mul, integral_const_mul, integral_mul_const]
  · ring
  · intro l hl
    have : ¬ T ≤ w * l := by
      rw [mem_Iio, lt_div_iff₀ hw] at hl
      linarith
    simp only [finDev_return, this, ↓reduceIte]
    ring
  · intro l hl
    have : T ≤ w * l := by
      rw [mem_Ici, div_le_iff₀ hw] at hl
      linarith
    simp only [finDev_return, this, ↓reduceIte]

/-- Acemoglu, §21.1, MS p. 855, and Exercise 21.2(1) (first half): `K(t+1)` is strictly increasing
in
`K(t)`. Indeed `K(t+1)` rises at least by `(β/(1+β)) q (w(K₂) − w(K₁))`, because joining jumps the
individual return up at the threshold. -/
theorem section_21_1_next_strictMono (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α β q Q ξ K₁ K₂ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hq : 0 < q)
    (hqQ : q < Q) (hξ : 0 < ξ) (hint : Integrable (fun l : ℝ => l) μ)
    (hmean : ∫ l, l ∂μ = 1) (hpos : ∀ᵐ l ∂μ, 0 ≤ l) (hK₁ : 0 < K₁) (h : K₁ < K₂) :
    finDev_next μ α β q Q ξ K₁ < finDev_next μ α β q Q ξ K₂ := by
  have hQ : 0 < Q := hq.trans hqQ
  set T := finDev_threshold β q Q ξ
  have hT := finDev_threshold_join hβ hq hqQ hξ
  have hw := finDev_wage_strictMono hα hα1 hK₁.le h
  set w₁ := finDev_wage α K₁
  set w₂ := finDev_wage α K₂
  have i₁ := finDev_return_integrable μ hq.le hQ.le hint (ξ := ξ) (T := T) (c := w₁)
  have i₂ := finDev_return_integrable μ hq.le hQ.le hint (ξ := ξ) (T := T) (c := w₂)
  have key : q * (w₂ - w₁) ≤ ∫ l, (finDev_return q Q ξ T (w₂ * l) -
      finDev_return q Q ξ T (w₁ * l)) ∂μ := by
    have := integral_mono_ae (hint.const_mul (q * (w₂ - w₁))) (i₂.sub i₁) (by
      filter_upwards [hpos] with l hl
      have := finDev_return_sub_ge (ξ := ξ) hqQ.le hT
        (mul_le_mul_of_nonneg_right hw.le hl)
      simp only [Pi.sub_apply]
      nlinarith)
    rwa [integral_const_mul, hmean, mul_one] at this
  rw [integral_sub i₂ i₁] at key
  unfold finDev_next
  have : 0 < q * (w₂ - w₁) := mul_pos hq (by linarith)
  have hb : 0 < β / (1 + β) := div_pos hβ (by linarith)
  nlinarith

/-- Acemoglu, §21.1, MS p. 855: the printed cutoff "`W*/q(1−α)K(t)^α`" for the safe project has a
stray `q`. For `0 < q < 1` the endowment `l = W*/w` is below the printed cutoff, yet that individual
earns exactly `W*` and joins the market by (21.3). -/
theorem section_21_1_cutoff_printed_false {α β q Q ξ K : ℝ} (hα1 : α < 1) (hβ : 0 < β)
    (hq : 0 < q) (hq1 : q < 1) (hqQ : q < Q) (hξ : 0 < ξ) (hK : 0 < K) :
    ∃ l : ℝ, l < finDev_threshold β q Q ξ / (q * finDev_wage α K) ∧
      finDev_threshold β q Q ξ ≤ finDev_wage α K * l := by
  have hw := finDev_wage_pos hα1 hK
  have hT := finDev_threshold_pos hβ hq hqQ hξ
  refine ⟨finDev_threshold β q Q ξ / finDev_wage α K, ?_, by rw [mul_div_cancel₀ _ hw.ne']⟩
  rw [div_lt_div_iff₀ hw (mul_pos hq hw)]
  nlinarith [mul_pos hT hw]

/-- Acemoglu, §21.1 point (5), MS p. 856: if every endowment is at least `l̲ ≥ W*/w(K)`, everybody
joins the financial market and `K(t+1) = (β/(1+β)) Q (w(K) − ξ)`. -/
theorem section_21_1_full_participation (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α β q Q ξ K lmin : ℝ} (hα1 : α < 1) (hK : 0 < K)
    (hint : Integrable (fun l : ℝ => l) μ) (hmean : ∫ l, l ∂μ = 1)
    (hmin : ∀ᵐ l ∂μ, lmin ≤ l) (hfull : finDev_threshold β q Q ξ / finDev_wage α K ≤ lmin) :
    finDev_participation μ α (finDev_threshold β q Q ξ) K = 1 ∧
      finDev_next μ α β q Q ξ K = β / (1 + β) * (Q * (finDev_wage α K - ξ)) := by
  have hw := finDev_wage_pos hα1 hK
  have hae : ∀ᵐ l ∂μ, l ∈ Ici (finDev_threshold β q Q ξ / finDev_wage α K) := by
    filter_upwards [hmin] with l hl
    exact hfull.trans hl
  constructor
  · unfold finDev_participation
    rw [measureReal_def, measure_congr (ae_eq_univ.mpr (ae_iff.mp hae)), measure_univ,
      ENNReal.toReal_one]
  · unfold finDev_next
    rw [integral_congr_ae (g := fun l => Q * (finDev_wage α K * l - ξ)) (by
      filter_upwards [hae] with l hl
      rw [mem_Ici, div_le_iff₀ hw] at hl
      simp only [finDev_return,
        show finDev_threshold β q Q ξ ≤ finDev_wage α K * l by linarith, ↓reduceIte])]
    rw [integral_const_mul, integral_sub (hint.const_mul _) (integrable_const _),
      integral_const_mul, hmean, integral_const]
    simp

/-- With full depreciation and no growth the Solow map is `K ↦ b K^α`; this is how the regimes of
(21.5) reduce to the discrete Solow model. -/
theorem finDev_solow_next (b α K : ℝ) :
    Solow1956.DiscreteTime.next (fun k : ℝ => k ^ α) b 1 1 K = b * K ^ α := by
  rw [Solow1956.DiscreteTime.CobbDouglas.next_full_depreciation, div_one]

/-- Below the cutoff `W* > w(K) l̄` nobody joins, and (21.5) is the Solow map with saving
`(β/(1+β)) q (1−α)`. -/
theorem finDev_next_autarky (μ : Measure ℝ) [IsProbabilityMeasure μ] {α β q Q ξ K lmax : ℝ}
    (hα1 : α < 1) (hK : 0 < K) (hmean : ∫ l, l ∂μ = 1)
    (hmax : ∀ᵐ l ∂μ, l ≤ lmax) (hcut : finDev_wage α K * lmax < finDev_threshold β q Q ξ) :
    finDev_next μ α β q Q ξ K = β / (1 + β) * q * (1 - α) * K ^ α := by
  have hw := finDev_wage_pos hα1 hK
  unfold finDev_next
  rw [integral_congr_ae (g := fun l => q * finDev_wage α K * l) (by
    filter_upwards [hmax] with l hl
    have : ¬ finDev_threshold β q Q ξ ≤ finDev_wage α K * l := by
      nlinarith [mul_le_mul_of_nonneg_left hl hw.le]
    simp only [finDev_return, this, ↓reduceIte]
    ring)]
  rw [integral_const_mul, hmean]
  unfold finDev_wage
  ring

/-- `K(t+1) ≤ (β/(1+β)) Q w(K)`: nobody earns more than `Q` per unit of earnings. -/
theorem finDev_next_le (μ : Measure ℝ) [IsProbabilityMeasure μ] {α β q Q ξ K : ℝ}
    (hα1 : α < 1) (hβ : 0 < β) (hq : 0 ≤ q) (hqQ : q ≤ Q) (hξ : 0 ≤ ξ) (hK : 0 < K)
    (hint : Integrable (fun l : ℝ => l) μ) (hmean : ∫ l, l ∂μ = 1) (hpos : ∀ᵐ l ∂μ, 0 ≤ l) :
    finDev_next μ α β q Q ξ K ≤ β / (1 + β) * Q * (1 - α) * K ^ α := by
  have hQ : 0 ≤ Q := hq.trans hqQ
  have hw := finDev_wage_pos hα1 hK
  have h := integral_mono_ae (finDev_return_integrable μ hq hQ hint (ξ := ξ)
    (T := finDev_threshold β q Q ξ) (c := finDev_wage α K))
    (hint.const_mul (Q * finDev_wage α K)) (by
      filter_upwards [hpos] with l hl
      have := finDev_return_le (T := finDev_threshold β q Q ξ) hqQ hξ hQ
        (mul_nonneg hw.le hl)
      linarith)
  rw [integral_const_mul, hmean] at h
  unfold finDev_next
  have hb : 0 ≤ β / (1 + β) := (div_pos hβ (by linarith)).le
  calc β / (1 + β) * ∫ l, finDev_return q Q ξ (finDev_threshold β q Q ξ)
        (finDev_wage α K * l) ∂μ ≤ β / (1 + β) * (Q * finDev_wage α K * 1) :=
        mul_le_mul_of_nonneg_left h hb
    _ = β / (1 + β) * Q * (1 - α) * K ^ α := by unfold finDev_wage; ring

/-- Exercise 21.2(1), MS p. 916, corrected: there is `K̄ > 0` such that capital grows whenever
`0 < K(t) < K̄` (for small `K` nobody joins and (21.5) is a Solow map). -/
theorem exercise_21_2_1 (μ : Measure ℝ) [IsProbabilityMeasure μ] {α β q Q ξ lmax : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hq : 0 < q) (hqQ : q < Q) (hξ : 0 < ξ)
    (hlmax : 0 < lmax) (hmean : ∫ l, l ∂μ = 1)
    (hmax : ∀ᵐ l ∂μ, l ≤ lmax) :
    ∃ Kbar > 0, ∀ K, 0 < K → K < Kbar → K < finDev_next μ α β q Q ξ K := by
  set T := finDev_threshold β q Q ξ
  have hT := finDev_threshold_pos hβ hq hqQ hξ
  set A := T / (lmax * (1 - α))
  have hA : 0 < A := div_pos hT (mul_pos hlmax (by linarith))
  set b := β / (1 + β) * q * (1 - α)
  have hb : 0 < b := by
    have : 0 < β / (1 + β) := div_pos hβ (by linarith)
    have : 0 < 1 - α := by linarith
    positivity
  have P : Solow1956.DiscreteTime.Params b 1 1 := ⟨hb, le_rfl, one_pos, by norm_num⟩
  set Ks := Solow1956.SolowSwan.CobbDouglas.steadyState b (1 - 1 + 1) α
  have hKs : 0 < Ks := Solow1956.SolowSwan.CobbDouglas.steadyState_pos hb (by norm_num)
  refine ⟨min (A ^ α⁻¹) Ks, lt_min (Real.rpow_pos_of_pos hA _) hKs, fun K hK hlt => ?_⟩
  have hcut : finDev_wage α K * lmax < T := by
    have h1 : K ^ α < (A ^ α⁻¹) ^ α :=
      Real.rpow_lt_rpow hK.le (lt_of_lt_of_le hlt (min_le_left _ _)) hα
    rw [Real.rpow_inv_rpow hA.le hα.ne'] at h1
    unfold finDev_wage
    have : (1 - α) * K ^ α * lmax < (1 - α) * A * lmax := by
      have : 0 < 1 - α := by linarith
      gcongr
    calc (1 - α) * K ^ α * lmax < (1 - α) * A * lmax := this
      _ = T := by
        simp only [A]
        field_simp [show (1 - α) ≠ 0 by linarith]
  rw [finDev_next_autarky μ hα1 hK hmean hmax hcut]
  have := (Solow1956.DiscreteTime.CobbDouglas.lt_next_iff hα hα1 P hK).1
    (lt_of_lt_of_le hlt (min_le_right _ _))
  rw [finDev_solow_next] at this
  simpa [b] using this

/-- Exercise 21.2(1), MS p. 916, as printed ("capital grows when `K(t) > K̄`") is false: for
`μ = δ₁`, `α = 1/2`, `β = 1`, `q = 1`, `Q = 4`, `ξ = 1`, capital shrinks for every `K > 1`. -/
theorem exercise_21_2_1_printed_false :
    ¬ ∃ Kbar : ℝ, ∀ K, Kbar < K → K < finDev_next (Measure.dirac 1) (1 / 2) 1 1 4 1 K := by
  rintro ⟨Kbar, h⟩
  set K := max Kbar 1 + 1
  have hK1 : 1 < K := by have := le_max_right Kbar 1; linarith
  have hK := h K (by have := le_max_left Kbar 1; linarith)
  have hle := finDev_next_le (Measure.dirac (1 : ℝ)) (α := 1 / 2) (β := 1) (q := 1) (Q := 4)
    (ξ := 1) (K := K) (by norm_num) one_pos zero_le_one (by norm_num) zero_le_one (by linarith)
    (by simp [integrable_dirac]) (by simp) (by simp)
  have : K ^ (1 / 2 : ℝ) < K ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hK1 (by norm_num)
  rw [Real.rpow_one] at this
  norm_num at hle
  linarith

theorem finDev_rpow_half {a b : ℝ} (hb : 0 ≤ b) (h : a = b ^ 2) : a ^ (1 / 2 : ℝ) = b := by
  rw [← Real.sqrt_eq_rpow, h, Real.sqrt_sq hb]

/-- Exercise 21.2(2), MS p. 916: yes, (21.5) can have several steady states. With `μ = δ₁`,
`α = 1/2`, `β = 1`, `q = 1`, `Q = 16`, `ξ = 1/2` (so `W* = 2/3`) both `K = 1/16` (nobody joins) and
`K = 4` (everybody joins) are steady states: financial deepening raises the return on saving,
which supports a richer steady state. -/
theorem exercise_21_2_2 :
    finDev_next (Measure.dirac 1) (1 / 2) 1 1 16 (1 / 2) (1 / 16) = 1 / 16 ∧
      finDev_next (Measure.dirac 1) (1 / 2) 1 1 16 (1 / 2) 4 = 4 := by
  have hT : finDev_threshold 1 1 16 (1 / 2) = 2 / 3 := by
    unfold finDev_threshold
    rw [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num,
      finDev_rpow_half (b := 1 / 4) (by norm_num) (by norm_num)]
    norm_num
  have w1 : finDev_wage (1 / 2) (1 / 16) = 1 / 8 := by
    unfold finDev_wage
    rw [finDev_rpow_half (b := 1 / 4) (by norm_num) (by norm_num)]
    norm_num
  have w2 : finDev_wage (1 / 2) 4 = 1 := by
    unfold finDev_wage
    rw [finDev_rpow_half (b := 2) (by norm_num) (by norm_num)]
    norm_num
  unfold finDev_next
  rw [integral_dirac, integral_dirac, hT, w1, w2]
  unfold finDev_return
  norm_num

/-- Exercise 21.2(3), MS p. 916: a sufficient condition for a unique steady state. Let
`K_Q = (sQ(1−α))^{1/(1−α)}` (`s = β/(1+β)`) be the Solow steady state if everybody earned `Q`. If
even at `K_Q` the richest individual stays out (`w(K_Q) l̄ < W*`), the unique positive steady state
is the autarkic `K_q = (sq(1−α))^{1/(1−α)}`, and capital grows iff `K(t) < K_q` and falls iff
`K(t) > K_q` (the book's direction "grows whenever `K(t) > K*`" is reversed). -/
theorem exercise_21_2_3 (μ : Measure ℝ) [IsProbabilityMeasure μ] {α β q Q ξ lmax : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hq : 0 < q) (hqQ : q < Q) (hξ : 0 < ξ)
    (hint : Integrable (fun l : ℝ => l) μ) (hmean : ∫ l, l ∂μ = 1) (hpos : ∀ᵐ l ∂μ, 0 ≤ l)
    (hmax : ∀ᵐ l ∂μ, l ≤ lmax)
    (hcut : finDev_wage α (Solow1956.SolowSwan.CobbDouglas.steadyState
      (β / (1 + β) * Q * (1 - α)) 1 α) * lmax < finDev_threshold β q Q ξ) :
    ∀ K, 0 < K →
      (K < finDev_next μ α β q Q ξ K ↔
        K < Solow1956.SolowSwan.CobbDouglas.steadyState (β / (1 + β) * q * (1 - α)) 1 α) ∧
      (finDev_next μ α β q Q ξ K < K ↔
        Solow1956.SolowSwan.CobbDouglas.steadyState (β / (1 + β) * q * (1 - α)) 1 α < K) ∧
      (finDev_next μ α β q Q ξ K = K ↔
        K = Solow1956.SolowSwan.CobbDouglas.steadyState (β / (1 + β) * q * (1 - α)) 1 α) := by
  intro K hK
  have hQ : 0 < Q := hq.trans hqQ
  have hs : 0 < β / (1 + β) := div_pos hβ (by linarith)
  have h1α : 0 < 1 - α := by linarith
  set bq := β / (1 + β) * q * (1 - α)
  set bQ := β / (1 + β) * Q * (1 - α)
  have hbq : 0 < bq := by positivity
  have hbQ : 0 < bQ := by positivity
  have Pq : Solow1956.DiscreteTime.Params bq 1 1 := ⟨hbq, le_rfl, one_pos, by norm_num⟩
  have PQ : Solow1956.DiscreteTime.Params bQ 1 1 := ⟨hbQ, le_rfl, one_pos, by norm_num⟩
  have e1 : (1 : ℝ) - 1 + 1 = 1 := by norm_num
  set Kq := Solow1956.SolowSwan.CobbDouglas.steadyState bq 1 α
  set KQ := Solow1956.SolowSwan.CobbDouglas.steadyState bQ 1 α
  have hKq : 0 < Kq := Solow1956.SolowSwan.CobbDouglas.steadyState_pos hbq one_pos
  have hKQ : 0 < KQ := Solow1956.SolowSwan.CobbDouglas.steadyState_pos hbQ one_pos
  have hqlt : Kq < KQ := by
    simp only [Kq, KQ]
    unfold Solow1956.SolowSwan.CobbDouglas.steadyState
    apply Real.rpow_lt_rpow (div_pos hbq one_pos).le _ (inv_pos.mpr h1α)
    simp only [div_one, bq, bQ]
    gcongr
  have lq := Solow1956.DiscreteTime.CobbDouglas.lt_next_iff hα hα1 Pq hK
  have lQ := Solow1956.DiscreteTime.CobbDouglas.lt_next_iff hα hα1 PQ hK
  rw [finDev_solow_next, e1] at lq lQ
  -- below `K_Q` the map is the autarkic Solow map
  by_cases hKle : K ≤ KQ
  · have hc : finDev_wage α K * lmax < finDev_threshold β q Q ξ := by
      have hl : 0 ≤ lmax := by
        have := hpos.and hmax
        obtain ⟨l, hl1, hl2⟩ := this.exists
        linarith
      have : finDev_wage α K ≤ finDev_wage α KQ := by
        rcases hKle.lt_or_eq with h | h
        · exact (finDev_wage_strictMono hα hα1 hK.le h).le
        · rw [h]
      nlinarith [mul_le_mul_of_nonneg_right this hl]
    rw [finDev_next_autarky μ hα1 hK hmean hmax hc]
    have hb : β / (1 + β) * q * (1 - α) * K ^ α = bq * K ^ α := rfl
    rw [hb]
    rcases lt_trichotomy K Kq with h | h | h
    · have := lq.1 h
      exact ⟨⟨fun _ => h, fun _ => this⟩, ⟨fun h' => by linarith, fun h' => by linarith⟩,
        ⟨fun h' => by linarith, fun h' => by linarith⟩⟩
    · have hfix : bq * K ^ α = K := by
        have := Solow1956.SolowSwan.CobbDouglas.steadyState_power (α := α) hbq one_pos hα1
        rw [div_one] at this
        rw [h, ← this, ← Real.rpow_add hKq]
        norm_num
      refine ⟨⟨fun h' => by linarith, fun h' => by linarith⟩,
        ⟨fun h' => by linarith, fun h' => by linarith⟩, ⟨fun _ => h, fun _ => hfix⟩⟩
    · have := lq.2 h
      exact ⟨⟨fun h' => by linarith, fun h' => by linarith⟩, ⟨fun _ => h, fun _ => this⟩,
        ⟨fun h' => by linarith, fun h' => by linarith⟩⟩
  · replace hKle := not_le.mp hKle
    have hle := finDev_next_le μ hα1 hβ hq.le hqQ.le hξ.le hK hint hmean hpos
    have hlt : bQ * K ^ α < K := lQ.2 hKle
    have hlt' : finDev_next μ α β q Q ξ K < K := by
      have : β / (1 + β) * Q * (1 - α) * K ^ α = bQ * K ^ α := rfl
      linarith
    have hgt : Kq < K := hqlt.trans hKle
    exact ⟨⟨fun h' => by linarith, fun h' => by linarith⟩, ⟨fun _ => hgt, fun _ => hlt'⟩,
      ⟨fun h' => by linarith, fun h' => by linarith⟩⟩

/-- Exercise 21.2(3), MS p. 916, as printed ("`K(t+1) > K(t)` whenever `K(t) > K*`" at a unique
steady state) is false: in the economy `μ = δ₁`, `α = 1/2`, `β = 1`, `q = 1`, `Q = 4`, `ξ = 1`,
whatever positive steady state `K*` is meant, capital shrinks at `K = max K* 1 + 1 > K*`. -/
theorem exercise_21_2_3_printed_false :
    ¬ ∃ Kstar : ℝ, 0 < Kstar ∧
      ∀ K, Kstar < K → K < finDev_next (Measure.dirac 1) (1 / 2) 1 1 4 1 K :=
  fun ⟨Kstar, _, h⟩ => exercise_21_2_1_printed_false ⟨Kstar, h⟩

end FinancialDevelopment

section FinancialDevelopmentPortfolio

/-- Exercise 21.1, MS p. 916 (two-point instance): expected log gross return of an autarkic saver
who puts the share `θ` of savings in the risky technology, whose gross return is `0` with
probability
`p` and `Q/(1−p)` otherwise (mean `Q`, positive probability of total loss, as in §21.1). -/
noncomputable def finDev_portfolioValue (p q Q θ : ℝ) : ℝ :=
  p * Real.log (q * (1 - θ)) + (1 - p) * Real.log (q * (1 - θ) + θ * (Q / (1 - p)))

/-- The optimal risky share `θ* = (1−p)(Q−q)/(Q−(1−p)q)`. -/
noncomputable def finDev_optimalShare (p q Q : ℝ) : ℝ := (1 - p) * (Q - q) / (Q - (1 - p) * q)

theorem finDev_optimalShare_bounds {p q Q : ℝ} (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q)
    (hqQ : q < Q) :
    0 < finDev_optimalShare p q Q ∧ finDev_optimalShare p q Q < 1 ∧
      1 - finDev_optimalShare p q Q = p * Q / (Q - (1 - p) * q) ∧
      q * (1 - finDev_optimalShare p q Q) + finDev_optimalShare p q Q * (Q / (1 - p)) = Q := by
  have hD : 0 < Q - (1 - p) * q := by nlinarith
  have h1p : (1 - p) ≠ 0 := by linarith
  have hc0 : 1 - (1 - p) * (Q - q) / (Q - (1 - p) * q) = p * Q / (Q - (1 - p) * q) := by
    rw [eq_div_iff hD.ne', sub_mul, div_mul_cancel₀ _ hD.ne']
    ring
  unfold finDev_optimalShare
  refine ⟨div_pos (mul_pos (by linarith) (by linarith)) hD, (div_lt_one hD).mpr (by nlinarith),
    hc0, ?_⟩
  have e2 : (1 - p) * (Q - q) / (Q - (1 - p) * q) * (Q / (1 - p)) =
      (Q - q) * Q / (Q - (1 - p) * q) := by
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hD.ne' h1p) hD.ne']
    ring
  rw [hc0, e2, mul_div_assoc', ← add_div, div_eq_iff hD.ne']
  ring

/-- Exercise 21.1, MS p. 916 (two-point instance): the autarkic saver's optimal portfolio is the
interior share `θ*`; it beats every `θ ∈ [0,1)` and strictly beats the all-safe portfolio. In the
good state the portfolio earns exactly `Q`. -/
theorem exercise_21_1_optimal_share {p q Q θ : ℝ} (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q)
    (hqQ : q < Q) (hθ : 0 ≤ θ) (hθ1 : θ < 1) :
    finDev_portfolioValue p q Q θ ≤ finDev_portfolioValue p q Q (finDev_optimalShare p q Q) ∧
      finDev_portfolioValue p q Q 0 < finDev_portfolioValue p q Q (finDev_optimalShare p q Q) := by
  obtain ⟨h0, h1, hc, hg⟩ := finDev_optimalShare_bounds hp hp1 hq hqQ
  have hQ : 0 < Q := hq.trans hqQ
  have hD : 0 < Q - (1 - p) * q := by nlinarith
  have h1p : 0 < 1 - p := by linarith
  set t := finDev_optimalShare p q Q
  have hb : 0 < Q / (1 - p) := div_pos hQ h1p
  -- `log x - log y ≤ x / y - 1`, summed with weights `p`, `1 - p`, is zero by the FOC
  have hy1 : 0 < q * (1 - t) := mul_pos hq (by linarith)
  have hfoc : ∀ s : ℝ, p * (q * (1 - s) / (q * (1 - t)) - 1) +
      (1 - p) * ((q * (1 - s) + s * (Q / (1 - p))) / Q - 1) = 0 := by
    intro s
    rw [hc]
    field_simp
    ring
  have hlog : ∀ x y : ℝ, 0 < x → 0 < y → Real.log x - Real.log y ≤ x / y - 1 := by
    intro x y hx hy
    rw [← Real.log_div hx.ne' hy.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hx hy)
  have hx1 : ∀ s, s < 1 → 0 < q * (1 - s) := fun s hs => mul_pos hq (by linarith)
  have hx2 : ∀ s, 0 ≤ s → s < 1 → 0 < q * (1 - s) + s * (Q / (1 - p)) := fun s hs hs1 =>
    add_pos_of_pos_of_nonneg (hx1 s hs1) (mul_nonneg hs hb.le)
  unfold finDev_portfolioValue
  rw [hg]
  constructor
  · have a := hlog _ _ (hx1 θ hθ1) hy1
    have b := hlog _ _ (hx2 θ hθ hθ1) hQ
    have := hfoc θ
    nlinarith [mul_le_mul_of_nonneg_left a hp.le, mul_le_mul_of_nonneg_left b h1p.le]
  · have a : Real.log (q * (1 - 0)) - Real.log (q * (1 - t)) <
        q * (1 - 0) / (q * (1 - t)) - 1 := by
      rw [← Real.log_div (hx1 0 one_pos).ne' hy1.ne']
      refine Real.log_lt_sub_one_of_pos (div_pos (hx1 0 one_pos) hy1) ?_
      refine div_ne_one_of_ne ?_
      intro h
      have : q * t = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h <;> linarith
    have b := hlog _ _ (hx2 0 le_rfl one_pos) hQ
    have := hfoc 0
    nlinarith [mul_lt_mul_of_pos_left a hp, mul_le_mul_of_nonneg_left b h1p.le]

/-- Exercise 21.1, MS p. 916 (two-point instance): the certainty-equivalent gross return
`R_N = exp(E log(portfolio return))` of an autarkic saver at the optimal share lies strictly between
`q` and `Q`. -/
theorem exercise_21_1_certainty_equivalent {p q Q : ℝ} (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q)
    (hqQ : q < Q) :
    q < Real.exp (finDev_portfolioValue p q Q (finDev_optimalShare p q Q)) ∧
      Real.exp (finDev_portfolioValue p q Q (finDev_optimalShare p q Q)) < Q := by
  obtain ⟨_, _, hc, hg⟩ := finDev_optimalShare_bounds hp hp1 hq hqQ
  have hQ : 0 < Q := hq.trans hqQ
  have hD : 0 < Q - (1 - p) * q := by nlinarith
  constructor
  · have := (exercise_21_1_optimal_share hp hp1 hq hqQ le_rfl one_pos).2
    unfold finDev_portfolioValue at this ⊢
    simp only [sub_zero, mul_one, zero_mul, add_zero] at this
    rw [← Real.log_lt_iff_lt_exp hq]
    linarith
  · unfold finDev_portfolioValue
    rw [hg, hc, ← Real.lt_log_iff_exp_lt hQ]
    have hlt : q * (p * Q / (Q - (1 - p) * q)) < Q := by
      rw [mul_div_assoc', div_lt_iff₀ hD]
      nlinarith [mul_pos hp hQ]
    have := Real.log_lt_log (by positivity) hlt
    nlinarith

/-- Strictly increasing in the outside return: `W*(q₁) < W*(q₂)` for `0 < q₁ < q₂ < Q`. -/
theorem finDev_threshold_strictMono {β q₁ q₂ Q ξ : ℝ} (hβ : 0 < β) (hq₁ : 0 < q₁)
    (h : q₁ < q₂) (hq₂Q : q₂ < Q) (hξ : 0 < ξ) :
    finDev_threshold β q₁ Q ξ < finDev_threshold β q₂ Q ξ := by
  have hQ : 0 < Q := hq₁.trans (h.trans hq₂Q)
  obtain ⟨_, h1, _⟩ := finDev_ratio_bounds hβ (hq₁.trans h) hq₂Q
  have hlt : (q₁ / Q) ^ (β / (1 + β)) < (q₂ / Q) ^ (β / (1 + β)) :=
    Real.rpow_lt_rpow (div_pos hq₁ hQ).le (div_lt_div_of_pos_right h hQ)
      (div_pos hβ (by linarith))
  unfold finDev_threshold
  exact div_lt_div_of_pos_left hξ (by linarith) (by linarith)

/-- Exercise 21.1, MS p. 916 (two-point instance): letting autarkic savers split their portfolio
leaves the threshold rule (21.3) intact with `q` replaced by their certainty-equivalent return
`R_N`:
for `W > ξ`, the expected-log value `V^N` of the optimal portfolio is at most `V^F` iff `W` clears
`W*(R_N)`, a strictly higher threshold than `W*(q)` (participation falls but the qualitative
picture — a fixed threshold independent of `R(t+1)` — is unchanged). -/
theorem exercise_21_1 {p β R q Q ξ W : ℝ} (hp : 0 < p) (hp1 : p < 1) (hβ : 0 < β) (hR : 0 < R)
    (hq : 0 < q) (hqQ : q < Q) (hξ : 0 < ξ) (hξW : ξ < W) :
    (Real.log (W / (1 + β)) + β * (Real.log (β * R * W / (1 + β)) +
        finDev_portfolioValue p q Q (finDev_optimalShare p q Q)) ≤ finDev_valueF β R Q ξ W ↔
      finDev_threshold β (Real.exp (finDev_portfolioValue p q Q (finDev_optimalShare p q Q)))
        Q ξ ≤ W) ∧
      finDev_threshold β q Q ξ <
        finDev_threshold β (Real.exp (finDev_portfolioValue p q Q (finDev_optimalShare p q Q)))
          Q ξ := by
  obtain ⟨hl, hu⟩ := exercise_21_1_certainty_equivalent hp hp1 hq hqQ
  set RN := Real.exp (finDev_portfolioValue p q Q (finDev_optimalShare p q Q))
  have hRN : 0 < RN := Real.exp_pos _
  have hW : 0 < W := hξ.trans hξW
  refine ⟨?_, finDev_threshold_strictMono hβ hq hl hu hξ⟩
  have heq : Real.log (W / (1 + β)) + β * (Real.log (β * R * W / (1 + β)) +
      finDev_portfolioValue p q Q (finDev_optimalShare p q Q)) = finDev_valueN β R RN W := by
    unfold finDev_valueN
    have h1 : β * R * RN * W / (1 + β) = (β * R * W / (1 + β)) * RN := by ring
    rw [h1, Real.log_mul (ne_of_gt (div_pos (mul_pos (mul_pos hβ hR) hW) (by linarith))) hRN.ne',
      Real.log_exp]
  rw [heq]
  exact equation_21_3 hβ hR hRN hu hξ hξW

end FinancialDevelopmentPortfolio

end Acemoglu.DevelopmentTraps
